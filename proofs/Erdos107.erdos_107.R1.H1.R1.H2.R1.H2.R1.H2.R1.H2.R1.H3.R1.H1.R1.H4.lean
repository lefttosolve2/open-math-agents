import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (2986 original clauses, 610
learned clauses, 21819 unit-propagation hints, max 108 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [P F G I], [P L M O], [P G J K], [P B D E], [P D J K], [N G K M,N L O R], [N G K M], [N O Q R]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m1F A B D F, .m3F A B D F, .m2F A B D G, .m3F A B D G, .m3T A B D G, .m1F A B D J,
  .m1F A B D M, .m2F A B E J, .m1F A B G J, .m1F A B J M, .m2F A D E F, .m1F A D E G, .m3F A D E G, .m1F A D F G,
  .m1T A D F G, .m3T A D F G, .m2F A D F J, .m3T A D F J, .m2F A D F M, .m1T A D G I, .m2F A D J M, .m3F A D J M,
  .m1F A D J O, .m3F A D J O, .m3F A D M O, .m3T A E F I, .m3T A E F L, .m3T A E G I, .m3T A F G I, .m2F A G J O
]
private def sp1 : List (OrigSpec) := [
  .m3F A G J O, .m3F A J K M, .m3F A J K O, .m3F A J M O, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m2F B D E G,
  .m3T B D E G, .m3T B D E I, .m1T B D E J, .m3T B D E J, .m1T B D E M, .m1F B D F G, .m1T B D F G, .m3F B D F G,
  .m3T B D F G, .m1F B D F I, .m1T B D F I, .m3T B D F J, .m1F B D F L, .m2T B D F Q, .m1T B D G I, .m3T B D G I,
  .m3T B D G L, .m1F B D G M, .m3F B D G O, .m1F B D J M, .m3F B D J M, .m1F B D J O, .m3F B D J O, .m3F B D J R
]
private def sp2 : List (OrigSpec) := [
  .m3T B D K L, .m1F B D K M, .m2F B D K M, .m3F B D K M, .m1F B D K O, .m3F B D K O, .m3T B D L Q, .m3T B E F K,
  .m3T B E F L, .m1F B E I M, .m2T B F G I, .m3T B F G I, .m3F B F I Q, .m3F B G I K, .m2F B G J M, .m3F B G J M,
  .m2F B G J O, .m3F B G J O, .m2F B G J T, .m3F B G J T, .m3T B G K O, .m1F B J K M, .m3F B J K M, .m3F B J K O,
  .m3F B J M O, .m3T B J M T, .m3F B J Q R, .m3T B K O Q, .m3F B M O R, .m1F D E F G, .m2F D E F G, .m2T D E F G
]
private def sp3 : List (OrigSpec) := [
  .m3F D E F G, .m1F D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I, .m1T D E F J, .m1F D E F K, .m1F D E G K,
  .m2F D E G K, .m2T D E G K, .m1F D E G M, .m2F D E G M, .m2F D E G O, .m3F D E G O, .m3T D E I L, .m2F D E I M,
  .m1F D E I O, .m2F D E J K, .m3F D E J K, .m1F D E J M, .m2F D E J M, .m2F D E J O, .m3F D E J O, .m2F D E J R,
  .m3F D E J R, .m1T D E K L, .m1F D E K M, .m2F D E K M, .m3F D E K M, .m1F D E K O, .m3F D E K O, .m3F D E L M
]
private def sp4 : List (OrigSpec) := [
  .m2F D E M O, .m3F D E M O, .m1F D E M R, .m1T D F G I, .m2T D F G I, .m3T D F G I, .m1F D F G J, .m1F D F G K,
  .m1T D F G K, .m2F D F G K, .m2T D F G K, .m3F D F G K, .m3T D F G K, .m1F D F G L, .m1T D F G M, .m2F D F G M,
  .m2T D F G M, .m3F D F G M, .m2F D F I K, .m3F D F I K, .m2T D F I L, .m3T D F I L, .m1F D F I O, .m1T D F J K,
  .m2F D F J K, .m2F D F J R, .m3F D F J R, .m1T D F K L, .m1F D F K M, .m1T D F L Q, .m2F D F M R, .m1T D G I K
]
private def sp5 : List (OrigSpec) := [
  .m2F D G I K, .m3F D G I K, .m2T D G I L, .m3T D G I L, .m3T D G I M, .m2F D G I O, .m3F D G I O, .m3T D G J K,
  .m1F D G J M, .m2F D G J M, .m3F D G J M, .m2F D G J O, .m3F D G J O, .m2F D G J R, .m3F D G J R, .m2F D G J T,
  .m3F D G J T, .m1T D G K L, .m3T D G K L, .m1F D G K M, .m2F D G K M, .m3F D G K M, .m1F D G K O, .m2F D G K O,
  .m3F D G K O, .m3T D G K O, .m3F D G M O, .m2F D I J O, .m3T D I K Q, .m2T D I L Q, .m3T D I O Q, .m2T D J K L
]
private def sp6 : List (OrigSpec) := [
  .m3T D J K L, .m1T D J K M, .m3T D J K M, .m1T D J K O, .m1F D J M O, .m3F D J M O, .m2T D J M Q, .m1T D J M R,
  .m3F D J M R, .m3T D J M R, .m3T D J M T, .m3F D J O Q, .m3F D J O R, .m3F D J O S, .m3T D J Q T, .m3T D K M O,
  .m3F D K M R, .m3T D K M T, .m3F D M O Q, .m3F D M O R, .m3F D M O S, .m3F D M Q S, .m3F D O R S, .m1F E F G I,
  .m1T E F G I, .m2T E F G I, .m3T E F G I, .m1F E F G J, .m1T E F G K, .m2F E F G K, .m3F E F G K, .m3T E F G K
]
private def sp7 : List (OrigSpec) := [
  .m1F E F G L, .m2T E F G L, .m1T E F G O, .m1F E F I L, .m2T E F I L, .m3T E F I L, .m2T E F I R, .m1T E F O Q,
  .m2T E G I L, .m1T E G I O, .m2T E G J K, .m3F E G J M, .m1F E G J Q, .m3F E G J R, .m3F E G J T, .m2T E G K L,
  .m2F E G K M, .m3F E G K M, .m1T E G K O, .m3T E G K O, .m3T E G K Q, .m2T E G L O, .m2T E G L Q, .m2T E G M O,
  .m2T E G M Q, .m3T E G M Q, .m2T E G O Q, .m2F E G O R, .m2F E G O T, .m2T E I K L, .m2F E I K O, .m3F E I K O
]
private def sp8 : List (OrigSpec) := [
  .m3T E I K Q, .m3T E I L O, .m1T E I L Q, .m3T E I L Q, .m2T E I L R, .m3T E I L R, .m1T E I M O, .m2T E J K L,
  .m1F E J L M, .m3F E J L M, .m2T E J M O, .m2T E J M R, .m2T E J O Q, .m2F E K L O, .m2F E K L Q, .m1T E K M O,
  .m2T E K M O, .m3T E K M O, .m2T E K M Q, .m3T E K M Q, .m3T E K O Q, .m3T E K O R, .m3T E L M Q, .m1T E L O Q,
  .m3T E L O Q, .m1F E L Q R, .m3T E L Q R, .m3F E M Q R, .m3F E O Q R, .m3T E O Q T, .m1T F G I K, .m2T F G I K
]
private def sp9 : List (OrigSpec) := [
  .m3T F G I K, .m1T F G I L, .m2T F G I L, .m3T F G I L, .m2T F G I O, .m3T F G I O, .m2T F G I Q, .m1T F G I T,
  .m2T F G J K, .m3T F G J K, .m2F F G J M, .m3F F G J M, .m1F F G J O, .m2F F G J O, .m3F F G J O, .m1F F G J R,
  .m2F F G J R, .m3F F G J R, .m2F F G J S, .m3F F G J S, .m2F F G J T, .m3F F G J T, .m2T F G K L, .m3T F G K L,
  .m1F F G K M, .m1T F G K M, .m2F F G K M, .m3F F G K M, .m1F F G K O, .m1T F G K O, .m2F F G K O, .m2T F G K O
]
private def sp10 : List (OrigSpec) := [
  .m3F F G K O, .m3T F G K O, .m1F F G K Q, .m2T F G L O, .m2T F G L Q, .m3T F G L Q, .m2T F G L R, .m2F F G L T,
  .m2F F G M O, .m2T F G M O, .m3F F G M O, .m3T F G M O, .m2F F G M R, .m2T F G O Q, .m2F F G O R, .m3F F G O R,
  .m2T F I J L, .m3F F I J Q, .m1F F I J R, .m2T F I K L, .m3T F I K L, .m2F F I K M, .m3F F I K M, .m3T F I K O,
  .m3T F I K Q, .m1F F I L O, .m2F F I L Q, .m2T F I L Q, .m3T F I L Q, .m3T F I L T, .m3T F I M O, .m2T F I O Q
]
private def sp11 : List (OrigSpec) := [
  .m3T F I O Q, .m3T F I Q R, .m2T F J K L, .m3T F J K L, .m1F F J K M, .m3F F J K M, .m1F F J K O, .m3F F J K O,
  .m3F F J K R, .m3F F J K T, .m1F F J L M, .m3F F J L M, .m1F F J L O, .m3F F J L O, .m3F F J M O, .m2F F J M T,
  .m3T F J M T, .m3F F J O R, .m3T F J O S, .m3T F J R S, .m3T F J R T, .m3F F K L O, .m1T F K L Q, .m3T F K M O,
  .m3T F K M Q, .m1F F K M S, .m2F F K R S, .m1T F L O Q, .m3T F L O Q, .m3T F L Q R, .m3T F L S T, .m2F F M R T
]
private def sp12 : List (OrigSpec) := [
  .m2F F M S T, .m3F F M S T, .m2F G I J M, .m2F G I J O, .m2F G I J R, .m3F G I J R, .m2F G I J S, .m3F G I J S,
  .m2F G I J T, .m3F G I J T, .m1T G I K L, .m3T G I K L, .m1F G I K M, .m2T G I K M, .m1F G I K O, .m2F G I K O,
  .m3F G I K O, .m2F G I K Q, .m1F G I K R, .m1F G I K S, .m1F G I L M, .m3F G I L M, .m1F G I L O, .m3F G I L O,
  .m1F G I L Q, .m3F G I L Q, .m3T G I L Q, .m2T G J K L, .m3T G J K L, .m2T G J K M, .m1T G J K O, .m2F G J K O
]
private def sp13 : List (OrigSpec) := [
  .m2T G J K O, .m3T G J K O, .m1T G J K R, .m2T G J K R, .m3T G J K R, .m1T G J K S, .m3T G J K S, .m1T G J K T,
  .m3T G J K T, .m1T G J L T, .m1F G J M O, .m2T G J M O, .m3F G J M O, .m3T G J M O, .m1T G J M Q, .m3T G J M Q,
  .m2F G J M R, .m2T G J M R, .m3F G J M R, .m3T G J M R, .m1F G J M S, .m1T G J M S, .m3T G J M S, .m1F G J M T,
  .m1T G J M T, .m2T G J M T, .m3F G J M T, .m3T G J M T, .m1T G J O Q, .m2T G J O Q, .m3T G J O Q, .m1T G J O R
]
private def sp14 : List (OrigSpec) := [
  .m1T G J O T, .m3F G J O T, .m3T G J O T, .m2T G J Q R, .m3T G J Q T, .m3T G J R S, .m1F G J R T, .m2T G J R T,
  .m3F G J R T, .m3T G J R T, .m2F G K L M, .m2F G K L O, .m3F G K L O, .m1F G K M O, .m2F G K M O, .m3F G K M O,
  .m2F G K M R, .m3F G K M R, .m2F G K M S, .m3F G K M S, .m2F G K M T, .m3F G K M T, .m1T G K O Q, .m2T G K O Q,
  .m3T G K O Q, .m1T G K O R, .m2F G K O R, .m3F G K O R, .m3T G K O S, .m2T G K O T, .m3T G K O T, .m1F G K Q R
]
private def sp15 : List (OrigSpec) := [
  .m2T G K Q S, .m3T G K Q S, .m3T G K Q T, .m2F G K R S, .m3F G K R S, .m3T G K R S, .m2F G K R T, .m2T G K R T,
  .m3T G K R T, .m2F G L O R, .m2F G L Q R, .m2T G M O Q, .m3F G M O Q, .m1F G M O R, .m3F G M O R, .m2F G M O S,
  .m3F G M O S, .m2F G M O T, .m3F G M O T, .m3F G M Q R, .m3F G M R T, .m3F G O Q R, .m3T G O R T, .m2T I J K L,
  .m3T I J K L, .m1T I J K M, .m1T I J K O, .m1T I J K Q, .m2T I J L O, .m2T I J L Q, .m2T I J L R, .m1T I J M S
]
private def sp16 : List (OrigSpec) := [
  .m1T I J O Q, .m2T I J O Q, .m2T I J O R, .m1T I J O S, .m2T I J Q R, .m2T I J Q S, .m2T I J R S, .m2F I K L M,
  .m1T I K L O, .m2F I K L O, .m1T I K L Q, .m2F I K L Q, .m1F I K M O, .m1T I K M O, .m3F I K M O, .m3T I K M O,
  .m1T I K M Q, .m2T I K M Q, .m3T I K M Q, .m1T I K M R, .m3T I K M R, .m1T I K O Q, .m2T I K O Q, .m3T I K O Q,
  .m3T I K O R, .m2T I K Q S, .m2T I K R S, .m3T I K R S, .m3T I L M O, .m1T I L O Q, .m3F I L O Q, .m3T I L O Q
]
private def sp17 : List (OrigSpec) := [
  .m1T I L Q R, .m3F I L Q R, .m3T I L Q R, .m3T I L S T, .m2T I M Q S, .m2F I M R S, .m1T J K L M, .m1T J K L O,
  .m3T J K L O, .m1T J K L Q, .m3T J K L R, .m1F J K M O, .m2F J K M O, .m2T J K M O, .m1F J K M Q, .m2T J K M Q,
  .m1F J K M R, .m2F J K M R, .m1F J K M S, .m2F J K M S, .m1F J K M T, .m2F J K M T, .m1F J K O Q, .m2F J K O Q,
  .m3F J K O Q, .m1F J K O R, .m2F J K O R, .m3F J K O S, .m1F J K Q R, .m2F J K Q R, .m1F J K Q S, .m1F J K Q T
]
private def sp18 : List (OrigSpec) := [
  .m3T J K Q T, .m1F J K R S, .m2F J K R S, .m3F J K R S, .m2F J K R T, .m2T J L M O, .m2F J L Q R, .m1F J M O Q,
  .m1T J M O Q, .m2F J M O Q, .m2T J M O Q, .m3F J M O Q, .m3T J M O Q, .m1F J M O R, .m1T J M O R, .m2F J M O R,
  .m3F J M O R, .m3T J M O R, .m2F J M O S, .m3F J M O S, .m3F J M O T, .m1F J M Q R, .m2F J M Q R, .m3F J M Q R,
  .m1F J M Q S, .m2F J M Q S, .m3F J M Q S, .m2F J M Q T, .m3F J M Q T, .m2F J M R S, .m2T J M R S, .m3F J M R S
]
private def sp19 : List (OrigSpec) := [
  .m2F J M R T, .m2F J M S T, .m3F J M S T, .m1F J O Q R, .m2F J O Q R, .m3F J O Q R, .m1F J O Q S, .m3F J O Q S,
  .m3F J O Q T, .m1F J O R S, .m2F J O R S, .m3F J O R S, .m2F J O R T, .m2T J O R T, .m2F J O S T, .m1F J Q R S,
  .m2T J Q R S, .m3F J Q R T, .m2F J Q S T, .m3F J Q S T, .m1F J R S T, .m3F J R S T, .m2F K L M Q, .m2F K L O Q,
  .m2F K L O R, .m2F K L O S, .m2F K L Q R, .m2F K L Q S, .m2F K L R S, .m1F K M O Q, .m1T K M O Q, .m2F K M O Q
]
private def sp20 : List (OrigSpec) := [
  .m2T K M O Q, .m3T K M O Q, .m2F K M O R, .m3F K M O R, .m3T K M O R, .m1T K M O T, .m1F K M Q R, .m2T K M Q R,
  .m3F K M Q R, .m2T K M Q S, .m2T K M Q T, .m1T K M R S, .m3T K M R S, .m1T K M R T, .m2F K O Q R, .m3F K O Q R,
  .m2F K O Q S, .m2T K O Q S, .m3F K O Q S, .m3T K O Q S, .m2T K O Q T, .m3T K O Q T, .m1F K O R S, .m2F K O R S,
  .m2T K O R S, .m2T K Q R S, .m3T K Q R S, .m2T K Q S T, .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R
]
private def sp21 : List (OrigSpec) := [
  .m3T L M O R, .m2T L M O S, .m3T L M O S, .m1T L M Q R, .m2T L M Q R, .m2F L O Q R, .m3F L O Q R, .m2F L O Q S,
  .m2T L O Q S, .m3F L O Q S, .m2T L O Q T, .m3T L O Q T, .m3F L O R S, .m2F L Q R S, .m2T L Q R S, .m3F L Q R S,
  .m3T L Q R S, .m3T L Q R T, .m2F L Q S T, .m2T L Q S T, .m3T L Q S T, .m2T L R S T, .m3T L R S T, .m1F M O Q R,
  .m1T M O Q R, .m2F M O Q R, .m3F M O Q R, .m2F M O Q S, .m1F M O R S, .m2F M O R S, .m2T M O R S, .m3F M O R S
]
private def sp22 : List (OrigSpec) := [
  .m2F M O S T, .m2T M Q R S, .m2F M Q R T, .m2T M Q R T, .m3F M Q R T, .m3T M Q R T, .m2F M Q S T, .m3F M Q S T,
  .m2F M R S T, .m2T M R S T, .m3T M R S T, .m1F O Q R S, .m2F O Q R S, .m3F O Q R S, .m1F O Q R T, .m2F O Q R T,
  .m3F O Q R T, .m2F O Q S T, .m3F O Q S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m2F Q R S T, .m2T Q R S T,
  .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D E O
]
private def sp23 : List (OrigSpec) := [
  .k5 A B D E Q, .k5 A B D F I, .k5 A B D F K, .k5 A B D F L, .k5 A B D F O, .k5 A B D G I, .k5 A B D G K, .k5 A B D G L,
  .k5 A B D G M, .k5 A B D I L, .k5 A B D J K, .k5 A B D K L, .k5 A B E F I, .k5 A B E F L, .k5 A B E F O, .k5 A B E F Q,
  .k5 A B E G I, .k5 A B E G L, .k5 A B E I L, .k5 A B E K L, .k5 A B E L Q, .k5 A B F G I, .k5 A B F I L, .k5 A B F K L,
  .k5 A B G I L, .k5 A B J K L, .k5 A D E F I, .k5 A D E F L, .k5 A D E F Q, .k5 A D E G I, .k5 A D E I L, .k5 A D E I Q
]
private def sp24 : List (OrigSpec) := [
  .k5 A D E K L, .k5 A D F G I, .k5 A D F I L, .k5 A D F I Q, .k5 A D F K L, .k5 A D G I L, .k5 A D G I Q, .k5 A D G K L,
  .k5 A D G L O, .k5 A D G L Q, .k5 A D G L R, .k5 A D I K L, .k5 A D I O Q, .k5 A D J K L, .k5 A D J M O, .k5 A E F G I,
  .k5 A E F I L, .k5 A E F K L, .k5 A E F L Q, .k5 A E F O Q, .k5 A E G I L, .k5 A E G K L, .k5 A E G K O, .k5 A E G L Q,
  .k5 A E I K L, .k5 A E I L Q, .k5 A E I L S, .k5 A E L O Q, .k5 A E L Q S, .k5 A E L R S, .k5 A F G I L, .k5 A F G K L
]
private def sp25 : List (OrigSpec) := [
  .k5 A F G M O, .k5 A F I L Q, .k5 A F J K L, .k5 A G J K L, .k5 A I J K L, .k5 B D E F G, .k5 B D E F I, .k5 B D E F K,
  .k5 B D E F L, .k5 B D E F O, .k5 B D E F Q, .k5 B D E G I, .k5 B D E G K, .k5 B D E G L, .k5 B D E G M, .k5 B D E G O,
  .k5 B D E I K, .k5 B D E I L, .k5 B D E I O, .k5 B D E I Q, .k5 B D E I R, .k5 B D E J M, .k5 B D E K L, .k5 B D E L O,
  .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q, .k5 B D E M R, .k5 B D E O Q, .k5 B D F G I, .k5 B D F G R, .k5 B D F I L
]
private def sp26 : List (OrigSpec) := [
  .k5 B D F I O, .k5 B D F I Q, .k5 B D F K L, .k5 B D F L O, .k5 B D F L Q, .k5 B D F L R, .k5 B D F M O, .k5 B D F O Q,
  .k5 B D G I K, .k5 B D G I L, .k5 B D G I O, .k5 B D G I Q, .k5 B D G K L, .k5 B D G K O, .k5 B D G L O, .k5 B D G L Q,
  .k5 B D G L R, .k5 B D G O Q, .k5 B D I K L, .k5 B D I L Q, .k5 B D I L R, .k5 B D I L T, .k5 B D I O Q, .k5 B D I Q S,
  .k5 B D J K L, .k5 B D J M O, .k5 B D J O Q, .k5 B D K O Q, .k5 B D L O Q, .k5 B D L Q S, .k5 B E F I L, .k5 B E F K L
]
private def sp27 : List (OrigSpec) := [
  .k5 B E F O Q, .k5 B E G K L, .k5 B E I K L, .k5 B E I O Q, .k5 B E L Q S, .k5 B E O Q S, .k5 B F G I L, .k5 B F G I O,
  .k5 B F G I Q, .k5 B F G K L, .k5 B F G L R, .k5 B F G M O, .k5 B F G M Q, .k5 B F I K L, .k5 B F I L Q, .k5 B F J K L,
  .k5 B F K Q R, .k5 B F L O Q, .k5 B G I L O, .k5 B G I L Q, .k5 B G J K L, .k5 B G K O Q, .k5 B G L O R, .k5 B G M O Q,
  .k5 B G O Q S, .k5 B I L Q R, .k5 B I M O Q, .k5 B J K O Q, .k5 B K M O Q, .k5 B K Q R T, .k5 D E F G I, .k5 D F G I K
]
private def sp28 : List (OrigSpec) := [
  .k5 D F G I L, .k5 D F G I O, .k5 D F G I Q, .k5 D F G K L, .k5 D F G K O, .k5 D F G L Q, .k5 D F G M O, .k5 D F G O Q,
  .k5 D F I K L, .k5 D F I L O, .k5 D F I L Q, .k5 D F I L S, .k5 D F J K L, .k5 D F J M O, .k5 D F J M Q, .k5 D F J O Q,
  .k5 D F K M O, .k5 D F K M Q, .k5 D F L M O, .k5 D F L O Q, .k5 D F L Q R, .k5 D F M O Q, .k5 D F M S T, .k5 D G I K L,
  .k5 D G I L O, .k5 D G I M Q, .k5 D G I O Q, .k5 D G J K L, .k5 D G J M O, .k5 D G J O Q, .k5 D G K O Q, .k5 D G K O R
]
private def sp29 : List (OrigSpec) := [
  .k5 D G K O S, .k5 D G K O T, .k5 D G K Q S, .k5 D G L O Q, .k5 D G L O T, .k5 D G L Q S, .k5 D G L R S, .k5 D G M O Q,
  .k5 D G O Q S, .k5 D I K M O, .k5 D I K M Q, .k5 D I K M R, .k5 D I K O Q, .k5 D I K Q R, .k5 D I L Q R, .k5 D I L Q T,
  .k5 D I M O Q, .k5 D I O Q S, .k5 D J K M O, .k5 D J K M Q, .k5 D J K M R, .k5 D J K O Q, .k5 D J K O R, .k5 D J K Q S,
  .k5 D J K R S, .k5 D J L O Q, .k5 D J L Q S, .k5 D J L Q T, .k5 D J L R S, .k5 D J M O Q, .k5 D J M O R, .k5 D J M O S
]
private def sp30 : List (OrigSpec) := [
  .k5 D J M S T, .k5 D J R S T, .k5 D K M O Q, .k5 D K M O S, .k5 D K M Q S, .k5 D K O Q S, .k5 D M R S T, .k5 E F G I K,
  .k5 E F G I L, .k5 E F G I O, .k5 E F G I Q, .k5 E F G J K, .k5 E F G K L, .k5 E F G K O, .k5 E F G K R, .k5 E F G L Q,
  .k5 E F G L R, .k5 E F G O Q, .k5 E F G O T, .k5 E F G Q R, .k5 E F G Q S, .k5 E F G R T, .k5 E F I K L, .k5 E F I K O,
  .k5 E F I K R, .k5 E F I L O, .k5 E F I L Q, .k5 E F I L R, .k5 E F I L S, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M S
]
private def sp31 : List (OrigSpec) := [
  .k5 E F I O Q, .k5 E F I Q R, .k5 E F I Q S, .k5 E F I R S, .k5 E F J K L, .k5 E F J M O, .k5 E F K M O, .k5 E F K M R,
  .k5 E F K O Q, .k5 E F K Q R, .k5 E F K Q S, .k5 E F K R S, .k5 E F L M O, .k5 E F L O Q, .k5 E F L O S, .k5 E F L Q R,
  .k5 E F L Q S, .k5 E F L Q T, .k5 E F L R S, .k5 E F L R T, .k5 E F O Q S, .k5 E F O R S, .k5 E F Q R S, .k5 E G I J K,
  .k5 E G I K L, .k5 E G I L O, .k5 E G I L Q, .k5 E G I L R, .k5 E G I O Q, .k5 E G I Q S, .k5 E G I R S, .k5 E G J K L
]
private def sp32 : List (OrigSpec) := [
  .k5 E G J M O, .k5 E G K O Q, .k5 E G K O R, .k5 E G K O S, .k5 E G K O T, .k5 E G K Q R, .k5 E G K Q S, .k5 E G K Q T,
  .k5 E G K R S, .k5 E G K R T, .k5 E G L O Q, .k5 E G L O R, .k5 E G L O S, .k5 E G L Q R, .k5 E G L Q S, .k5 E G L Q T,
  .k5 E G L R S, .k5 E G M O Q, .k5 E G M Q S, .k5 E G O Q S, .k5 E G Q R S, .k5 E I J K L, .k5 E I K M O, .k5 E I K M Q,
  .k5 E I K M R, .k5 E I K O Q, .k5 E I K Q R, .k5 E I K Q S, .k5 E I K R S, .k5 E I K S T, .k5 E I L M O, .k5 E I L O Q
]
private def sp33 : List (OrigSpec) := [
  .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L Q T, .k5 E I L R S, .k5 E I L R T,
  .k5 E I L S T, .k5 E I O Q S, .k5 E I O R S, .k5 E I Q R S, .k5 E I Q R T, .k5 E I Q S T, .k5 E J M O Q, .k5 E J Q R S,
  .k5 E K M O Q, .k5 E K M O R, .k5 E K M O S, .k5 E K M Q R, .k5 E K M Q S, .k5 E K O Q S, .k5 E K O R S, .k5 E K Q R S,
  .k5 E K Q R T, .k5 E K Q S T, .k5 E K R S T, .k5 E L M O Q, .k5 E L M O R, .k5 E L O Q S, .k5 E L O Q T, .k5 E L O R S
]
private def sp34 : List (OrigSpec) := [
  .k5 E L Q R S, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 E O Q S T, .k5 E Q R S T, .k5 F G I K L, .k5 F G I K M,
  .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L O, .k5 F G I L Q, .k5 F G I L R, .k5 F G I M O, .k5 F G I M R,
  .k5 F G I O Q, .k5 F G I O R, .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G J K L, .k5 F G J M O, .k5 F G J M Q,
  .k5 F G J M R, .k5 F G K O Q, .k5 F G K Q R, .k5 F G K Q S, .k5 F G K R S, .k5 F G L O Q, .k5 F G L Q R, .k5 F G L Q S
]
private def sp35 : List (OrigSpec) := [
  .k5 F G M O Q, .k5 F G M O R, .k5 F G O Q S, .k5 F G O R S, .k5 F G Q R S, .k5 F G R S T, .k5 F I J K L, .k5 F I K M O,
  .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I K O R, .k5 F I K O S, .k5 F I K O T, .k5 F I K Q R, .k5 F I K Q S,
  .k5 F I K R S, .k5 F I L M O, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R, .k5 F I L Q S,
  .k5 F I L Q T, .k5 F I L R S, .k5 F I L R T, .k5 F I L S T, .k5 F I M O Q, .k5 F I M Q S, .k5 F I M R S, .k5 F I O Q S
]
private def sp36 : List (OrigSpec) := [
  .k5 F I O R S, .k5 F I Q R S, .k5 F I Q R T, .k5 F I Q S T, .k5 F J M O Q, .k5 F J R S T, .k5 F K M O Q, .k5 F K M O R,
  .k5 F K M O S, .k5 F K M R S, .k5 F K O Q S, .k5 F K O R S, .k5 F K Q R S, .k5 F K Q R T, .k5 F L M O Q, .k5 F L M R S,
  .k5 F L O Q S, .k5 F L O Q T, .k5 F L O R S, .k5 F L O R T, .k5 F L Q R S, .k5 F L Q R T, .k5 F L Q S T, .k5 F L R S T,
  .k5 F O Q S T, .k5 F Q R S T, .k5 G I J K L, .k5 G I L Q R, .k5 G J M O Q, .k5 G J M O R, .k5 G J M O T, .k5 G J M R S
]
private def sp37 : List (OrigSpec) := [
  .k5 G J M R T, .k5 G J M S T, .k5 G J O Q S, .k5 G J O R S, .k5 G J Q R S, .k5 G J Q S T, .k5 G J R S T, .k5 G K O Q S,
  .k5 G K O R S, .k5 G K O R T, .k5 G K Q R S, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O S, .k5 G L Q R T, .k5 G M Q R S,
  .k5 G M Q R T, .k5 G M Q S T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S,
  .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K O Q, .k5 I J K Q S, .k5 I J L M O, .k5 I J L Q R, .k5 I J M O Q
]
private def sp38 : List (OrigSpec) := [
  .k5 I J M R S, .k5 I J O Q S, .k5 I J Q S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M O T, .k5 I K M Q R,
  .k5 I K M Q S, .k5 I K M Q T, .k5 I K M R S, .k5 I K M R T, .k5 I K M S T, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S,
  .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R,
  .k5 I L M O T, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T
]
private def sp39 : List (OrigSpec) := [
  .k5 I L Q S T, .k5 I L R S T, .k5 I M Q R T, .k5 I M R S T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 J K M O Q,
  .k5 J M O Q S, .k5 J M O R S, .k5 J M Q R S, .k5 J M R S T, .k5 J Q R S T, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S,
  .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T,
  .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T
]
private def sp40 : List (OrigSpec) := [
  .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M Q R S T, .k6 A B D F G J, .k6 A B D F G M, .k6 A B D F G O,
  .k6 A B D F I J, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J R, .k6 A B D F J S, .k6 A B D F J T, .k6 A B D F K M, .k6 A B D F L M,
  .k6 A B D F M O, .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F O R, .k6 A B D F O S, .k6 A B D F O T,
  .k6 A B D F R S, .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G I J, .k6 A B D G J M, .k6 A B D G J O, .k6 A B D G J Q, .k6 A B D G J R
]
private def sp41 : List (OrigSpec) := [
  .k6 A B D G J S, .k6 A B D G J T, .k6 A B D G K M, .k6 A B D G K O, .k6 A B D G L M, .k6 A B D G M O, .k6 A B D G M R, .k6 A B D G M T,
  .k6 A B D G O S, .k6 A B D G R S, .k6 A B D G R T, .k6 A B D I K M, .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S,
  .k6 A B D J M T, .k6 A B D J O Q, .k6 A B D J O R, .k6 A B D J O S, .k6 A B D J O T, .k6 A B D J Q R, .k6 A B D J Q S, .k6 A B D J Q T,
  .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T, .k6 A B D K M O, .k6 A B D M O Q, .k6 A B D M O R, .k6 A B D M O S, .k6 A B D M O T
]
private def sp42 : List (OrigSpec) := [
  .k6 A B D M Q R, .k6 A B D M Q S, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D O R S, .k6 A B D O R T, .k6 A B D O S T,
  .k6 A B D R S T, .k6 A B E F G J, .k6 A B E G J O, .k6 A B E G J R, .k6 A B E G J T, .k6 A B F G J T, .k6 A B F G K M, .k6 A B F J M R,
  .k6 A B F J O T, .k6 A B F J R S, .k6 A B F J R T, .k6 A B F J S T, .k6 A B F M R S, .k6 A B F M R T, .k6 A B F O S T, .k6 A B F R S T,
  .k6 A B G J M O, .k6 A B G K M R, .k6 A B G M R S, .k6 A B J K R S, .k6 A B J M O R, .k6 A B J M O S, .k6 A B J M O T, .k6 A B J M Q R
]
private def sp43 : List (OrigSpec) := [
  .k6 A B J M R S, .k6 A B J M R T, .k6 A B J M S T, .k6 A B J O Q R, .k6 A B J O R T, .k6 A B J O S T, .k6 A B J Q R T, .k6 A B J R S T,
  .k6 A B M O Q R, .k6 A B M O R S, .k6 A B M R S T, .k6 A B O Q R S, .k6 A B O Q S T, .k6 A B O R S T, .k6 A D E F G J, .k6 A D E G J M,
  .k6 A D E G J T, .k6 A D E K M R, .k6 A D F G J S, .k6 A D F G J T, .k6 A D F G M O, .k6 A D F G O S, .k6 A D F J R S, .k6 A D F J S T,
  .k6 A D F M R S, .k6 A D F M R T, .k6 A D F O S T, .k6 A D F R S T, .k6 A D G J O R, .k6 A D G J O S, .k6 A D G J O T, .k6 A D G J Q R
]
private def sp44 : List (OrigSpec) := [
  .k6 A D G J R S, .k6 A D G J R T, .k6 A D G J S T, .k6 A D G K M O, .k6 A D G K M R, .k6 A D G K M T, .k6 A D G K Q R, .k6 A D G M O R,
  .k6 A D G M O S, .k6 A D G M Q R, .k6 A D G O R T, .k6 A D G O S T, .k6 A D J M O R, .k6 A D J M O S, .k6 A D J M O T, .k6 A D J M Q R,
  .k6 A D J M R S, .k6 A D J M R T, .k6 A D J O Q R, .k6 A D J O R S, .k6 A D J O S T, .k6 A D J Q S T, .k6 A D J R S T, .k6 A D M O Q R,
  .k6 A D M R S T, .k6 A D O Q R S, .k6 A D O Q S T, .k6 A D O R S T, .k6 A E F G J O, .k6 A E F G J Q, .k6 A E F G J R, .k6 A E F G J S
]
private def sp45 : List (OrigSpec) := [
  .k6 A E F G J T, .k6 A E F G K M, .k6 A E F J M O, .k6 A E F M R T, .k6 A E G J M O, .k6 A E G J M R, .k6 A E G J M S, .k6 A E G J M T,
  .k6 A E G J O R, .k6 A E G J O S, .k6 A E G J O T, .k6 A E G J Q R, .k6 A E G J R S, .k6 A E G J R T, .k6 A E G J S T, .k6 A E G K M O,
  .k6 A E G M Q R, .k6 A E G R S T, .k6 A E J K M O, .k6 A E J K M R, .k6 A E J M O S, .k6 A E J R S T, .k6 A F G J M O, .k6 A F G J M R,
  .k6 A F G J M S, .k6 A F G J M T, .k6 A F G J Q R, .k6 A F G J R S, .k6 A F G J S T, .k6 A F G K M O, .k6 A F G K M Q, .k6 A F G K M T
]
private def sp46 : List (OrigSpec) := [
  .k6 A F G R S T, .k6 A F J K M O, .k6 A F J K M R, .k6 A F J K M S, .k6 A F J K M T, .k6 A F J K O Q, .k6 A F J K O R, .k6 A F J K Q R,
  .k6 A F J K R S, .k6 A F J M O Q, .k6 A F J M O R, .k6 A F J M O S, .k6 A F J M Q R, .k6 A F J O Q R, .k6 A F J O R S, .k6 A F J O R T,
  .k6 A F J Q S T, .k6 A F J R S T, .k6 A F M O Q R, .k6 A F M R S T, .k6 A F O Q R S, .k6 A F O R S T, .k6 A G J M O R, .k6 A G J M R T,
  .k6 A G J R S T, .k6 A G O R S T, .k6 A I J O Q R, .k6 A I J R S T, .k6 A J K O Q R, .k6 A J M O Q R, .k6 A J M O R S, .k6 A J M O R T
]
private def sp47 : List (OrigSpec) := [
  .k6 A J M O S T, .k6 A J M Q R T, .k6 A J M Q S T, .k6 A J M R S T, .k6 A J O Q R S, .k6 A J O Q R T, .k6 A J O Q S T, .k6 A J O R S T,
  .k6 A M O Q R S, .k6 A M O Q R T, .k6 A M O Q S T, .k6 A M O R S T, .k6 B D F G J O, .k6 B D F G J R, .k6 B D F G J T, .k6 B D F G K S,
  .k6 B D F G M O, .k6 B D F J M R, .k6 B D F J R T, .k6 B D F M S T, .k6 B D F O R T, .k6 B D F O S T, .k6 B D F R S T, .k6 B D G I K M,
  .k6 B D G J M O, .k6 B D G J M R, .k6 B D G J M S, .k6 B D G J M T, .k6 B D G J O R, .k6 B D G J O S, .k6 B D G J O T, .k6 B D G J Q R
]
private def sp48 : List (OrigSpec) := [
  .k6 B D G J R S, .k6 B D G J R T, .k6 B D G J S T, .k6 B D G K M O, .k6 B D G K M Q, .k6 B D G K M R, .k6 B D G K M T, .k6 B D G K O R,
  .k6 B D G K O S, .k6 B D G K Q R, .k6 B D G M O R, .k6 B D G M O S, .k6 B D G M O T, .k6 B D G M Q R, .k6 B D G M R S, .k6 B D G M R T,
  .k6 B D G O R T, .k6 B D G R S T, .k6 B D I K O S, .k6 B D J M O R, .k6 B D J M O S, .k6 B D J M R T, .k6 B D J R S T, .k6 B D K M O R,
  .k6 B D K M Q R, .k6 B D K R S T, .k6 B D M O Q R, .k6 B D M O R S, .k6 B D M R S T, .k6 B D O Q R S, .k6 B D O Q R T, .k6 B D O Q S T
]
private def sp49 : List (OrigSpec) := [
  .k6 B D O R S T, .k6 B E F G J M, .k6 B E F G J O, .k6 B E F G J R, .k6 B E F G J S, .k6 B E F G J T, .k6 B E F G K M, .k6 B E F G M O,
  .k6 B E F I K M, .k6 B E F J M R, .k6 B E G J O R, .k6 B E G K M O, .k6 B E G K M R, .k6 B E G K M T, .k6 B E G O Q R, .k6 B E I J R S,
  .k6 B E I K M R, .k6 B E J K M O, .k6 B E J K M R, .k6 B E J K Q R, .k6 B E J L Q S, .k6 B E J M O R, .k6 B E J M Q S, .k6 B E J M R S,
  .k6 B E J M R T, .k6 B E J O Q R, .k6 B E K M O R, .k6 B E M O Q R, .k6 B F G K M O, .k6 B F G K M R, .k6 B F G K Q R, .k6 B F G M O R
]
private def sp50 : List (OrigSpec) := [
  .k6 B F G M O S, .k6 B F G O Q R, .k6 B F G R S T, .k6 B F J R S T, .k6 B F K O Q R, .k6 B G I K M O, .k6 B G I K M R, .k6 B J K O Q R,
  .k6 B J K Q R T, .k6 B J K Q S T, .k6 B J M O Q R, .k6 B J M O R S, .k6 B J M Q R S, .k6 B J M Q R T, .k6 B J O Q R S, .k6 B J O Q S T,
  .k6 B J O R S T, .k6 B M O Q R S, .k6 B M O Q R T, .k6 B M O Q S T, .k6 D E F G J M, .k6 D E F G J O, .k6 D E F G J Q, .k6 D E F G J R,
  .k6 D E F G J S, .k6 D E F G J T, .k6 D E F G K M, .k6 D E F G K S, .k6 D E F I J M, .k6 D E F I J R, .k6 D E F I L Q, .k6 D E F J M O
]
private def sp51 : List (OrigSpec) := [
  .k6 D E F J M T, .k6 D E F J O T, .k6 D E F J R S, .k6 D E G I J M, .k6 D E G I L M, .k6 D E G J M O, .k6 D E G J M Q, .k6 D E G J M R,
  .k6 D E G J M S, .k6 D E G J M T, .k6 D E G J O R, .k6 D E G J O T, .k6 D E G J Q R, .k6 D E G J R S, .k6 D E G K M O, .k6 D E G K M R,
  .k6 D E G K M S, .k6 D E G K M T, .k6 D E G K Q R, .k6 D E G L M R, .k6 D E G M O R, .k6 D E G M Q R, .k6 D E G M R S, .k6 D E G M R T,
  .k6 D E G Q R T, .k6 D E G R S T, .k6 D E I J M O, .k6 D E I J M R, .k6 D E I J M T, .k6 D E I J O T, .k6 D E I J R S, .k6 D E I J S T
]
private def sp52 : List (OrigSpec) := [
  .k6 D E I L Q R, .k6 D E I O Q R, .k6 D E J M O R, .k6 D E K M O R, .k6 D E K M Q R, .k6 D E K M S T, .k6 D E K O Q R, .k6 D E L O Q R,
  .k6 D E M O Q R, .k6 D E M Q R T, .k6 D E M R S T, .k6 D E O Q R S, .k6 D E O Q R T, .k6 D E O Q S T, .k6 D E O R S T, .k6 D F G J M R,
  .k6 D F G J M T, .k6 D F G J R S, .k6 D F G K M O, .k6 D F G K M R, .k6 D F G K M S, .k6 D F G K M T, .k6 D F G K Q R, .k6 D F I J Q S,
  .k6 D F I K M R, .k6 D F K L Q R, .k6 D F K O Q R, .k6 D F M R S T, .k6 D F O R S T, .k6 D G I K M O, .k6 D G I K M R, .k6 D G I K M S
]
private def sp53 : List (OrigSpec) := [
  .k6 D G I K M T, .k6 D G I M S T, .k6 D G I O S T, .k6 D G J O S T, .k6 D G J R S T, .k6 D G K M O Q, .k6 D G K M O R, .k6 D G K M O S,
  .k6 D G K M O T, .k6 D G K M Q R, .k6 D G K M Q S, .k6 D G K M R S, .k6 D G K M R T, .k6 D G K M S T, .k6 D G K O Q R, .k6 D G K O R S,
  .k6 D G K O R T, .k6 D G K O S T, .k6 D G K R S T, .k6 D G M O Q R, .k6 D G M O R T, .k6 D G M O S T, .k6 D G M Q R S, .k6 D G M Q R T,
  .k6 D G M R S T, .k6 D G O Q R S, .k6 D G O R S T, .k6 D J M O Q R, .k6 D J M R S T, .k6 D J O Q R S, .k6 D J O R S T, .k6 D K L O Q R
]
private def sp54 : List (OrigSpec) := [
  .k6 D K O Q S T, .k6 D M O R S T, .k6 E F G J M O, .k6 E F G J M R, .k6 E F G J M T, .k6 E F G K M R, .k6 E F I J M S, .k6 E F I J M T,
  .k6 E F I J R S, .k6 E F I K M R, .k6 E F O Q R T, .k6 E F O R S T, .k6 E G I K M O, .k6 E G I K M R, .k6 E G I L M R, .k6 E G I L Q R,
  .k6 E G I O Q R, .k6 E I K M Q R, .k6 E J K O Q R, .k6 E J M O Q R, .k6 E J M Q S T, .k6 E J M R S T, .k6 E K L O Q R, .k6 E K L Q R T,
  .k6 E K O Q S T, .k6 E M O Q R S, .k6 E M O Q R T, .k6 F G J M O R, .k6 F G K L Q R, .k6 F G K L Q S, .k6 F G K M O R, .k6 F G K M O S
]
private def sp55 : List (OrigSpec) := [
  .k6 F G K M O T, .k6 F G K M Q R, .k6 F G K M R S, .k6 F G K M R T, .k6 F G K M S T, .k6 F G K O Q R, .k6 F G K O R T, .k6 F G K O S T,
  .k6 F G K Q S T, .k6 F G K R S T, .k6 F G M O Q R, .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S, .k6 F G M Q R T, .k6 F G M R S T,
  .k6 F G O Q S T, .k6 F I K O Q R, .k6 F I L O S T, .k6 F J K O Q R, .k6 F J K Q R S, .k6 F J K Q S T, .k6 F J M O Q R, .k6 F J M O R S,
  .k6 F J M O R T, .k6 F J M O S T, .k6 F J M Q R T, .k6 F J M Q S T, .k6 F J M R S T, .k6 F J O Q R S, .k6 F J O Q S T, .k6 F J O R S T
]
private def sp56 : List (OrigSpec) := [
  .k6 F K L O Q R, .k6 F K O Q R S, .k6 F M O Q R S, .k6 G I K M O R, .k6 G I K M O S, .k6 G I K M Q R, .k6 G I K M R S, .k6 G I K O Q R,
  .k6 G I K O R S, .k6 G I K Q R S, .k6 G I K R S T, .k6 G I L O Q R, .k6 G I L Q R S, .k6 G I L Q R T, .k6 G I L Q S T, .k6 G I M O Q R,
  .k6 G I M O R S, .k6 G I M Q R T, .k6 G I M R S T, .k6 G I O Q R S, .k6 G I O Q S T, .k6 G J M O Q R, .k6 G J O Q S T, .k6 G J O R S T,
  .k6 G K L O Q R, .k6 G K L Q R S, .k6 G K L R S T, .k6 G K M O Q R, .k6 G K M O R S, .k6 G K M O S T, .k6 G K M Q R S, .k6 G K M Q R T
]
private def sp57 : List (OrigSpec) := [
  .k6 G K M R S T, .k6 G K O Q R S, .k6 G K O Q S T, .k6 G K O R S T, .k6 G M O Q R T, .k6 G M O Q S T, .k6 I K O Q S T, .k6 J K O Q R S,
  .k6 J K O Q R T, .k6 J K O Q S T, .k6 J K O R S T, .k6 J M O Q R S, .k6 J M O Q R T, .k6 J M O Q S T, .k6 J M O R S T, .k6 J O Q R S T,
  .k6 K L O Q R S, .k6 K L O Q R T, .k6 K L O Q S T, .k6 K L O R S T, .k6 K M O R S T, .k6 M O Q R S T, .j44 A G B D E F, .j44 A G D E B F,
  .j44 A I B D D F, .j44 A I B D E F, .j44 A I D G B E, .j44 A I D G E F, .j44 A I F G B D, .j35 A J B E F G, .j35 A J E B D G, .j35 A J F B D G
]
private def sp58 : List (OrigSpec) := [
  .j35 A K G B D I, .j35 A K J B D I, .j35 A K J B E I, .j44 A L J K B D, .j44 A L J K D E, .j44 A L J K D F, .j44 A L J K G I, .j35 A M B B D J,
  .j35 A M B E G J, .j35 A M F B D J, .j35 A M J B D F, .j35 A M J B D G, .j35 A M J B D I, .j35 A M J B D K, .j35 A M J B E G, .j35 A M J B F G,
  .j35 A M J B F K, .j35 A M J B G K, .j35 A M J B G L, .j35 A M J D E K, .j35 A M J D F G, .j35 A M J D F I, .j35 A M J D G K, .j35 A M J E F I,
  .j35 A M J F G K, .j44 A O B D G J, .j44 A O D G B E, .j35 A O B B D J, .j35 A O B D G K, .j35 A O B D J M, .j35 A O B E G J, .j35 A O D E G J
]
private def sp59 : List (OrigSpec) := [
  .j35 A O D F G J, .j35 A O F B D J, .j35 A O F D G J, .j35 A O F E G J, .j35 A O J B D F, .j35 A O J B D G, .j35 A O J D F K, .j35 A O J D G K,
  .j35 A O J D G M, .j35 A O J D I M, .j35 A O J D J M, .j35 A O J E F G, .j35 A O J F G K, .j35 A O J G K M, .j35 A O M B D F, .j35 A O M B D G,
  .j35 A O M B D J, .j35 A O M B J K, .j35 A O M D G K, .j35 A O M F G J, .j35 A O M F J K, .j44 B I D G E F, .j44 B I F G E F, .j44 B J D E D G,
  .j44 B J D E F I, .j35 B K J E F I, .j44 B L J K D F, .j44 B M D E D J, .j44 B M D E E J, .j44 B M D E G J, .j44 B M D E I L, .j44 B M F J D K
]
private def sp60 : List (OrigSpec) := [
  .j35 B M D F G J, .j35 B M D F G K, .j35 B M F D G J, .j35 B M F E G J, .j35 B M J D F G, .j35 B M J D F K, .j35 B M J D G K, .j35 B M J D I K,
  .j35 B M J E F G, .j35 B M J E F I, .j35 B M J E F K, .j35 B M J E I K, .j35 B M J F G K, .j35 B M J G I K, .j44 B O D E G J, .j44 B O D G F I,
  .j44 B O D K E I, .j44 B O D K F I, .j44 B O F J D G, .j44 B O G M E L, .j44 B O J M D K, .j35 B O D D K M, .j35 B O D E G J, .j35 B O D F G J,
  .j35 B O F D K M, .j35 B O F E G J, .j35 B O J D F G, .j35 B O J D G K, .j35 B O J D G M, .j35 B O J D I K, .j35 B O J D I M, .j35 B O J D K M
]
private def sp61 : List (OrigSpec) := [
  .j35 B O J E F G, .j35 B O J E G M, .j35 B O J E I K, .j35 B O J F G K, .j35 B O J F G M, .j35 B O M D G J, .j35 B O M D G K, .j35 B O M E G J,
  .j35 B O M F G J, .j35 B Q J E F G, .j35 B Q O D G K, .j35 B Q O D G M, .j35 B Q O D J M, .j35 B Q O F G K, .j35 B R D E G J, .j35 B R D F G J,
  .j35 B R D F K M, .j35 B R F D M O, .j35 B R F E G J, .j35 B R J D G M, .j35 B R J D G O, .j35 B R J D I K, .j35 B R J D I O, .j35 B R J D K M,
  .j35 B R J D K O, .j35 B R J D M O, .j35 B R J E M O, .j35 B R J G K M, .j35 B R M D G O, .j35 B R M F G K, .j35 B R O D G K, .j35 B R O D G M
]
private def sp62 : List (OrigSpec) := [
  .j35 B R O D J M, .j35 B R O E G J, .j44 B T J M G J, .j44 D I F G E F, .j35 D J F E F I, .j35 D K G E F I, .j35 D K J E F G, .j35 D K J E F I,
  .j35 D K J E G I, .j44 D L F K E I, .j44 D L G I E F, .j44 D L G K E F, .j44 D L G K E I, .j44 D L G K E J, .j44 D L G K F G, .j44 D L G K F I,
  .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K F J, .j44 D L J K G I,
  .j44 D L J K G K, .j44 D L J K I K, .j35 D L J E F G, .j35 D L J E F I, .j35 D L J E G I, .j44 D M F G E K, .j44 D M F G E L, .j44 D M F G G K
]
private def sp63 : List (OrigSpec) := [
  .j44 D M F J E G, .j44 D M F J E I, .j44 D M F J E K, .j44 D M F J E L, .j44 D M F J G K, .j44 D M G I E K, .j44 D M G I F K, .j44 D M J K E L,
  .j44 D M J K G K, .j35 D M E F G K, .j35 D M F E G J, .j35 D M F E G K, .j35 D M F E I K, .j35 D M G E F I, .j35 D M G E F K, .j35 D M G E G K,
  .j35 D M G E I K, .j35 D M G F I K, .j35 D M J E F G, .j35 D M J E F I, .j35 D M J E F J, .j35 D M J E F K, .j35 D M J E G J, .j35 D M J E G K,
  .j35 D M J E I K, .j35 D M J E J K, .j35 D M J F G J, .j35 D M J F G K, .j35 D M J F I K, .j35 D M J G I J, .j35 D M J G I K, .j44 D O F G E I
]
private def sp64 : List (OrigSpec) := [
  .j44 D O F G E L, .j44 D O F G G K, .j44 D O F J E K, .j44 D O F J E L, .j44 D O F J G K, .j44 D O F J G L, .j44 D O F J G M, .j44 D O F J I L,
  .j44 D O F K E G, .j44 D O F K E I, .j44 D O F K G L, .j44 D O F K I L, .j44 D O F M E K, .j44 D O F M G K, .j44 D O F M I K, .j44 D O G I E L,
  .j44 D O G K E F, .j44 D O G K E I, .j44 D O G K E L, .j44 D O G K F I, .j44 D O G K F L, .j44 D O G K I L, .j44 D O G M E F, .j44 D O G M E G,
  .j44 D O G M E I, .j44 D O G M E K, .j44 D O G M E L, .j44 D O G M F G, .j44 D O G M F I, .j44 D O G M F K, .j44 D O G M F L, .j44 D O G M I K
]
private def sp65 : List (OrigSpec) := [
  .j44 D O G M I L, .j44 D O I K E L, .j44 D O I M E K, .j44 D O J K E F, .j44 D O J K E G, .j44 D O J K E I, .j44 D O J K E L, .j44 D O J K F G,
  .j44 D O J K F I, .j44 D O J K G I, .j44 D O J K G K, .j44 D O J K G L, .j44 D O J K I L, .j44 D O J M E F, .j44 D O J M E G, .j44 D O J M E I,
  .j44 D O J M E J, .j44 D O J M E K, .j44 D O J M E L, .j44 D O J M F G, .j44 D O J M F I, .j44 D O J M F K, .j44 D O J M F L, .j44 D O J M G I,
  .j44 D O J M G K, .j44 D O J M G L, .j44 D O J M I L, .j44 D O K M E L, .j35 D O F E G J, .j35 D O F G K M, .j35 D O G E F G, .j35 D O G E K M
]
private def sp66 : List (OrigSpec) := [
  .j35 D O G F I K, .j35 D O G G K M, .j35 D O J E F G, .j35 D O J E F I, .j35 D O J E F J, .j35 D O J E F K, .j35 D O J E G J, .j35 D O J E G K,
  .j35 D O J E G M, .j35 D O J E I K, .j35 D O J E K M, .j35 D O J F G K, .j35 D O J F G M, .j35 D O J F I K, .j35 D O J F I M, .j35 D O J F K M,
  .j35 D O J G I K, .j35 D O J G K M, .j35 D O M E F G, .j35 D O M E F I, .j35 D O M E F J, .j35 D O M E G J, .j35 D O M E G K, .j35 D O M E I K,
  .j35 D O M F G J, .j35 D O M F G K, .j35 D O M F I J, .j35 D O M G I K, .j44 D Q F J E K, .j44 D Q F K G L, .j44 D Q F O E K, .j44 D Q F O G K
]
private def sp67 : List (OrigSpec) := [
  .j44 D Q F O G L, .j44 D Q G I E L, .j44 D Q G I E O, .j44 D Q G I F K, .j44 D Q G K E I, .j44 D Q G K E L, .j44 D Q G K E O, .j44 D Q G L E O,
  .j44 D Q G M E G, .j44 D Q G M E I, .j44 D Q G M E K, .j44 D Q G M E L, .j44 D Q G M F I, .j44 D Q G M F K, .j44 D Q G M F L, .j44 D Q G O E K,
  .j44 D Q G O E L, .j44 D Q G O F I, .j44 D Q G O F K, .j44 D Q G O F L, .j44 D Q G O I K, .j44 D Q G O I L, .j44 D Q I K E L, .j44 D Q I M E L,
  .j44 D Q I O E L, .j44 D Q J K E I, .j44 D Q J K E L, .j44 D Q J K F L, .j44 D Q J K G L, .j44 D Q J M E I, .j44 D Q J M E K, .j44 D Q J M E L
]
private def sp68 : List (OrigSpec) := [
  .j44 D Q J M G I, .j44 D Q J M G K, .j44 D Q J M G L, .j44 D Q J M I L, .j44 D Q J M M O, .j44 D Q J O E J, .j44 D Q J O E K, .j44 D Q J O E L,
  .j44 D Q J O F G, .j44 D Q J O F I, .j44 D Q J O F K, .j44 D Q J O F L, .j44 D Q J O G I, .j44 D Q J O G K, .j44 D Q J O G L, .j44 D Q K M E L,
  .j44 D Q K M E O, .j44 D Q K O E L, .j44 D Q M O E K, .j44 D Q M O E L, .j44 D Q M O F G, .j44 D Q M O G I, .j44 D Q M O G L, .j35 D Q J E F G,
  .j35 D Q J E F I, .j35 D Q J E G K, .j35 D Q J E G M, .j35 D Q J E J K, .j35 D Q J F G K, .j35 D Q J G I K, .j35 D Q J G J M, .j35 D Q J G K M
]
private def sp69 : List (OrigSpec) := [
  .j35 D Q M E G J, .j35 D Q M E G K, .j35 D Q M E I J, .j35 D Q M F G J, .j35 D Q M F G K, .j35 D Q M F I J, .j35 D Q M G I K, .j35 D Q O E G J,
  .j35 D Q O E G K, .j35 D Q O F G K, .j35 D Q O G I K, .j35 D Q O G K M, .j44 D R F J L O, .j44 D R F M I O, .j44 D R F M L O, .j44 D R F O G K,
  .j44 D R G K E L, .j44 D R G K E Q, .j44 D R G K F O, .j44 D R G K L O, .j44 D R G M E L, .j44 D R G M F I, .j44 D R G M F L, .j44 D R G M F O,
  .j44 D R G M I O, .j44 D R G M L O, .j44 D R G O F I, .j44 D R G O F K, .j44 D R G O F L, .j44 D R G O I K, .j44 D R G O I L, .j44 D R I K E Q
]
private def sp70 : List (OrigSpec) := [
  .j44 D R I M E L, .j44 D R I M E Q, .j44 D R J K E F, .j44 D R J K E M, .j44 D R J K E Q, .j44 D R J K F G, .j44 D R J K G M, .j44 D R J K J M,
  .j44 D R J M E J, .j44 D R J M E L, .j44 D R J M F I, .j44 D R J M G K, .j44 D R J M G L, .j44 D R J M L Q, .j44 D R J O F G, .j44 D R J O F I,
  .j44 D R J O F L, .j44 D R J O G I, .j44 D R J O G L, .j44 D R K M E L, .j44 D R K M E Q, .j44 D R K M G J, .j44 D R K O E L, .j35 D R F E G J,
  .j35 D R F E K M, .j35 D R F E O Q, .j35 D R F G K M, .j35 D R F G K O, .j35 D R F G K Q, .j35 D R F G M O, .j35 D R G E F J, .j35 D R G F K O
]
private def sp71 : List (OrigSpec) := [
  .j35 D R G F L M, .j35 D R J E F G, .j35 D R J E F K, .j35 D R J E G J, .j35 D R J E G K, .j35 D R J E G O, .j35 D R J E I J, .j35 D R J E I K,
  .j35 D R J E J M, .j35 D R J E K M, .j35 D R J E K Q, .j35 D R J E M O, .j35 D R J E O Q, .j35 D R J F G K, .j35 D R J F G O, .j35 D R J F I K,
  .j35 D R J F I M, .j35 D R J F I O, .j35 D R J F K M, .j35 D R J F K O, .j35 D R J F K Q, .j35 D R J F L M, .j35 D R J F L O, .j35 D R J F M O,
  .j35 D R J G I K, .j35 D R J G K M, .j35 D R J G K O, .j35 D R J G K Q, .j35 D R J G M O, .j35 D R J G M Q, .j35 D R J G O Q, .j35 D R J I K Q
]
private def sp72 : List (OrigSpec) := [
  .j35 D R J I L O, .j35 D R J K O Q, .j35 D R M E F G, .j35 D R M E F I, .j35 D R M E F J, .j35 D R M E G J, .j35 D R M E G K, .j35 D R M E G O,
  .j35 D R M E K O, .j35 D R M E O Q, .j35 D R M F G J, .j35 D R M F G K, .j35 D R M F G O, .j35 D R M F G Q, .j35 D R M F I J, .j35 D R M F J K,
  .j35 D R M F M O, .j35 D R M F O Q, .j35 D R M G I K, .j35 D R M G I O, .j35 D R M G K O, .j35 D R M G K Q, .j35 D R M G O Q, .j35 D R M I L O,
  .j35 D R O E G J, .j35 D R O E G M, .j35 D R O G K M, .j35 D R O G K Q, .j35 D R O G M Q, .j44 D S F G G J, .j44 D S J M M R, .j44 D S J Q G K
]
private def sp73 : List (OrigSpec) := [
  .j35 D S F E G J, .j35 D S F E K O, .j35 D S F G K M, .j35 D S F G K O, .j35 D S F G K R, .j35 D S J E K M, .j35 D S J F K O, .j35 D S J F K R,
  .j35 D S J G I M, .j35 D S J G K M, .j35 D S J G K O, .j35 D S J G K Q, .j35 D S J G K R, .j35 D S J G M O, .j35 D S J G M Q, .j35 D S J G M R,
  .j35 D S M E G J, .j35 D S M F G J, .j35 D S M F G O, .j35 D S M F G R, .j35 D S M G I O, .j35 D S M G I R, .j35 D S M G K R, .j35 D S O E G J,
  .j35 D S O G I K, .j35 D S O G K M, .j35 D S O G K Q, .j35 D S O G K R, .j35 D S O G M Q, .j35 D S Q E G J, .j35 D S R E K M, .j35 D S R F G J
]
private def sp74 : List (OrigSpec) := [
  .j35 D S R G K M, .j35 D S R G K O, .j35 D S R G K Q, .j35 D S R G M Q, .j44 D T J K O S, .j44 D T J K Q S, .j44 D T J M G J, .j44 D T J R G J,
  .j35 D T K E G J, .j44 E L F I G I, .j44 E L G K F I, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K G I, .j35 E M J F G K, .j35 E M J F I K,
  .j35 E M J F K L, .j35 E M J G I K, .j35 E M J G I L, .j44 E O F G I L, .j44 E O F K I L, .j44 E O F M I L, .j44 E O G K F L, .j44 E O G K I L,
  .j44 E O G M F K, .j44 E O G M F L, .j44 E O I K F L, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J M F L, .j44 E O J M G I, .j44 E O J M G L
]
private def sp75 : List (OrigSpec) := [
  .j44 E O J M I L, .j44 E O K M F L, .j35 E O J G I L, .j35 E O M F G J, .j35 E O M F I J, .j35 E O M F I K, .j35 E O M G I K, .j44 E Q G I F L,
  .j44 E Q G I F O, .j44 E Q G K F L, .j44 E Q G K F O, .j44 E Q G M F L, .j44 E Q G M I L, .j44 E Q G O F L, .j44 E Q I K F L, .j44 E Q I L F G,
  .j44 E Q I L K L, .j44 E Q J K F L, .j44 E Q J K G L, .j44 E Q J M F L, .j44 E Q J M F O, .j44 E Q J M G L, .j44 E Q J M G O, .j44 E Q J O F L,
  .j44 E Q J O G L, .j44 E Q J O I L, .j44 E Q K M F L, .j44 E Q K M F O, .j44 E Q K O F L, .j44 E Q K O I L, .j44 E Q M O F L, .j35 E Q M F G J
]
private def sp76 : List (OrigSpec) := [
  .j35 E Q M F G K, .j35 E Q M F I L, .j35 E Q O F G J, .j35 E Q O F I L, .j35 E Q O G I L, .j44 E R F G I Q, .j44 E R F K I L, .j44 E R F K I Q,
  .j44 E R G I F Q, .j44 E R G K F Q, .j44 E R G K I Q, .j44 E R G M F L, .j44 E R G M I L, .j44 E R G M I Q, .j44 E R G M L Q, .j44 E R I K F Q,
  .j44 E R I M F Q, .j44 E R I O F L, .j44 E R I O F Q, .j44 E R J K F L, .j44 E R J K F Q, .j44 E R J K I Q, .j44 E R J M F Q, .j44 E R K M F L,
  .j44 E R K M F Q, .j44 E R K M I Q, .j44 E R K Q F L, .j35 E R G F K M, .j35 E R J F L O, .j35 E R J F O Q, .j35 E R J G I O, .j35 E R J G O Q
]
private def sp77 : List (OrigSpec) := [
  .j35 E R M F G J, .j35 E R M G O Q, .j44 E S G K F L, .j44 E S L O O Q, .j44 E T I L G J, .j44 E T M R G J, .j44 E T Q R G J, .j44 F O G I I L,
  .j44 F O G K I L, .j44 F O G M I K, .j44 F O G M I L, .j44 F O J K G L, .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I L, .j44 F O K M G K,
  .j44 F O K M I L, .j35 F O J G K M, .j35 F O J I K M, .j44 F Q G M I L, .j44 F Q G O I K, .j44 F Q G O I L, .j44 F Q J M G K, .j44 F Q J M I L,
  .j44 F Q J O G K, .j44 F Q J O I L, .j44 F Q M O I L, .j35 F Q O G K M, .j44 F R G I L Q, .j44 F R G I O Q, .j44 F R G K L O, .j44 F R G K L Q
]
private def sp78 : List (OrigSpec) := [
  .j44 F R G K O Q, .j44 F R G L I Q, .j44 F R G M I Q, .j44 F R G M L O, .j44 F R G M L Q, .j44 F R G M O Q, .j44 F R G O I K, .j44 F R G O I L,
  .j44 F R G O I Q, .j44 F R G O L Q, .j44 F R I M L Q, .j44 F R I M O Q, .j44 F R I O L Q, .j44 F R J K O Q, .j44 F R J M G L, .j44 F R J M I L,
  .j44 F R J M L Q, .j44 F R J O G L, .j44 F R K M I L, .j44 F R K M I Q, .j44 F R K M L Q, .j35 F R J G K M, .j35 F R J G K O, .j35 F R J G K Q,
  .j35 F R J G M O, .j35 F R J G M Q, .j35 F R J G O Q, .j35 F R J I K M, .j35 F R J I K O, .j35 F R J I O Q, .j35 F R J K O Q, .j35 F R J L O Q
]
private def sp79 : List (OrigSpec) := [
  .j35 F R J M O Q, .j35 F R M G K M, .j35 F R M G K O, .j35 F R M G K Q, .j35 F R M G O Q, .j35 F R M J K O, .j35 F R M J O Q, .j35 F R O G K M,
  .j35 F R O G K Q, .j35 F R O G M Q, .j35 F R O J K Q, .j35 F R O J M Q, .j44 F S I M O Q, .j44 F S J M L R, .j44 F S J O L Q, .j44 F S J O L R,
  .j44 F S K M L R, .j44 F S K O L R, .j44 F S K R L Q, .j44 F S M O G K, .j35 F S J G K M, .j35 F S J G K O, .j35 F S J G K Q, .j35 F S J G K R,
  .j35 F S J G M O, .j35 F S J G M R, .j35 F S J I K O, .j35 F S J M O R, .j35 F S J O Q R, .j35 F S M G K M, .j35 F S M G K O, .j35 F S M G K Q
]
private def sp80 : List (OrigSpec) := [
  .j35 F S M G K R, .j35 F S M J K O, .j35 F S M J K R, .j35 F S M J O R, .j35 F S M K Q R, .j35 F S M L Q R, .j35 F S M O Q R, .j35 F S O G K M,
  .j35 F S O G K O, .j35 F S O G K Q, .j35 F S O G K R, .j35 F S O G M R, .j35 F S O J M Q, .j35 F S O J M R, .j35 F S O J O R, .j35 F S R G K M,
  .j35 F S R G K Q, .j35 F S R G M Q, .j35 F S R I K O, .j35 F S R J K Q, .j35 F S R J M O, .j35 F S R J M Q, .j35 F S R J O Q, .j44 F T G I Q R,
  .j44 F T I L G J, .j44 F T J M G J, .j44 F T M R G J, .j44 F T M S J K, .j44 F T Q R G J, .j35 F T J G K M, .j35 F T J G M O, .j35 F T J G O S
]
private def sp81 : List (OrigSpec) := [
  .j35 F T J G Q R, .j35 F T J M O R, .j35 F T J M O S, .j35 F T J M R S, .j35 F T J O Q S, .j35 F T J O R S, .j35 F T M J O R, .j35 F T M J O S,
  .j35 F T M J R S, .j35 F T O J M R, .j35 F T O J M S, .j35 F T R J M O, .j35 F T R J M Q, .j35 F T R J M S, .j35 F T R O Q S, .j35 F T S G K M,
  .j35 F T S G M S, .j35 F T S J M O, .j35 F T S J M R, .j35 F T S O Q R, .j44 G L J K I K, .j44 G M J K I L, .j44 G O J K I L, .j44 G O J K K M,
  .j44 G O J M I K, .j44 G O J M I L, .j44 G O J M K L, .j44 G O J M K M, .j35 G O J I J M, .j35 G O J I K M, .j44 G Q J K I L, .j44 G Q J K I O
]
private def sp82 : List (OrigSpec) := [
  .j44 G Q J K L O, .j44 G Q J M I J, .j44 G Q J M I K, .j44 G Q J M I L, .j44 G Q J M I O, .j44 G Q J M K O, .j44 G Q J M L O, .j44 G Q J O I J,
  .j44 G Q J O I K, .j44 G Q J O I L, .j44 G Q J O K L, .j44 G Q J O K M, .j44 G Q K O I L, .j44 G Q M O I K, .j44 G Q M O I L, .j35 G Q J I L M,
  .j35 G Q L K M O, .j35 G Q O I K M, .j44 G R J K I L, .j44 G R J K I Q, .j44 G R J K K L, .j44 G R J K K M, .j44 G R J K L Q, .j44 G R J K O Q,
  .j44 G R J M I K, .j44 G R J M I L, .j44 G R J M I O, .j44 G R J M I Q, .j44 G R J M K M, .j44 G R J M K O, .j44 G R J M K Q, .j44 G R J M L O
]
private def sp83 : List (OrigSpec) := [
  .j44 G R J M L Q, .j44 G R J M O Q, .j44 G R J O I J, .j44 G R J O I K, .j44 G R J O I L, .j44 G R J O I Q, .j44 G R J O K M, .j44 G R J O K Q,
  .j44 G R J O L Q, .j44 G R J Q I L, .j44 G R K O I L, .j44 G R K O I Q, .j44 G R K O L Q, .j44 G R M O I L, .j44 G R M O I Q, .j44 G R M Q I L,
  .j35 G R J I K M, .j35 G R J I K O, .j35 G R J I K Q, .j35 G R J I L M, .j35 G R J I L O, .j35 G R J I L Q, .j35 G R J I M O, .j35 G R J I M Q,
  .j35 G R J I O Q, .j35 G R J K L Q, .j35 G R J K M O, .j35 G R J K M Q, .j35 G R J K O Q, .j35 G R J L O Q, .j35 G R J M O Q, .j35 G R M I K Q
]
private def sp84 : List (OrigSpec) := [
  .j35 G R M I L O, .j35 G R M I L Q, .j35 G R M I O Q, .j35 G R M K L Q, .j35 G R O I K M, .j35 G R O I K Q, .j35 G R O I L Q, .j44 G S J K I Q,
  .j44 G S J K K M, .j44 G S J M I Q, .j44 G S J M K M, .j44 G S J M K R, .j44 G S J M L Q, .j44 G S J M L R, .j44 G S J M O R, .j44 G S J O K R,
  .j44 G S J O L Q, .j44 G S J O L R, .j44 G S J Q I L, .j44 G S J R I J, .j44 G S J R I K, .j44 G S J R I L, .j44 G S J R I Q, .j44 G S J R K M,
  .j44 G S J R K Q, .j44 G S J R L Q, .j44 G S J R M Q, .j44 G S K O L R, .j44 G S K Q I L, .j44 G S K R I Q, .j44 G S K R L Q, .j44 G S M Q I L
]
private def sp85 : List (OrigSpec) := [
  .j44 G S M R I L, .j44 G S O Q I L, .j44 G S O R I L, .j44 G S O R K L, .j44 G S Q R I L, .j35 G S J I J R, .j35 G S J I K M, .j35 G S J I K O,
  .j35 G S J I K Q, .j35 G S J I K R, .j35 G S J I L Q, .j35 G S J I L R, .j35 G S J I M O, .j35 G S J I M Q, .j35 G S J I M R, .j35 G S J I O R,
  .j35 G S J I Q R, .j35 G S J K M O, .j35 G S J K M Q, .j35 G S J K M R, .j35 G S J K O R, .j35 G S J L Q R, .j35 G S J M O R, .j35 G S J M Q R,
  .j35 G S J O Q R, .j35 G S O I K Q, .j35 G S O I L R, .j35 G S O I Q R, .j35 G S R I L Q, .j44 G T J K K M, .j44 G T J M K M, .j44 G T J M L Q
]
private def sp86 : List (OrigSpec) := [
  .j44 G T J M L R, .j44 G T J M Q R, .j44 G T J O Q R, .j44 G T J R M R, .j44 G T J S M O, .j44 G T J S M R, .j44 G T K R I L, .j44 G T K R O Q,
  .j44 G T M R I L, .j44 G T O R Q S, .j44 G T O S Q R, .j44 G T R S O Q, .j35 G T J I K M, .j35 G T J I K Q, .j35 G T J I L Q, .j35 G T J I L S,
  .j35 G T J I M O, .j35 G T J I M R, .j35 G T J I M S, .j35 G T J I Q R, .j35 G T J I Q S, .j35 G T J I R S, .j35 G T J K M O, .j35 G T J K M Q,
  .j35 G T J K M R, .j35 G T J K M S, .j35 G T J K O S, .j35 G T J K Q R, .j35 G T J K Q S, .j35 G T J K R S, .j35 G T J L Q R, .j35 G T J M O R
]
private def sp87 : List (OrigSpec) := [
  .j35 G T J M O S, .j35 G T J M Q R, .j35 G T J M Q S, .j35 G T J M R S, .j35 G T J O Q R, .j35 G T J O Q S, .j35 G T J O R S, .j44 I Q J M L O,
  .j44 I Q K M L O, .j44 I R J K L Q, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M O Q,
  .j44 I R K O L Q, .j44 I R L Q K O, .j35 I R J K O Q, .j35 I R J L O Q, .j44 I S J K L R, .j44 I S J M L R, .j44 I S J M Q R, .j44 I S J O L R,
  .j44 I S J O Q R, .j44 I S J R L Q, .j44 I S J R O Q, .j44 I S K M L Q, .j44 I S K M L R, .j44 I S K M O Q, .j44 I S K M O R, .j44 I S K M Q R
]
private def sp88 : List (OrigSpec) := [
  .j44 I S K O L R, .j44 I S K O Q R, .j44 I S K R L Q, .j44 I S K R O Q, .j44 I S L Q K M, .j35 I S J L Q R, .j35 I S J O Q R, .j44 I T J M L Q,
  .j44 I T J M Q S, .j44 I T J M R S, .j44 I T J O Q S, .j44 I T J O R S, .j44 I T J R Q S, .j44 I T M O Q R, .j44 I T M O Q S, .j44 I T M O R S,
  .j44 I T M R Q S, .j44 I T O R Q S, .j44 I T O S Q R, .j44 I T R S O Q, .j35 I T J L Q R, .j35 I T J O Q R, .j44 J R K M L Q, .j44 J R M O K Q,
  .j44 J R M O L Q, .j35 J R M K M O, .j35 J R M K O Q, .j35 J R M L O Q, .j35 J R M M O Q, .j35 J R O M O Q, .j44 J S M O K R, .j44 J S M O L R
]
private def sp89 : List (OrigSpec) := [
  .j44 J S M O Q R, .j44 J S M Q K R, .j44 J S M Q L R, .j44 J S M R K Q, .j44 J S M R L Q, .j44 J S M R O Q, .j35 J S M K O R, .j35 J S M O Q R,
  .j35 J S O K Q R, .j35 J S O M Q R, .j35 J S R K O Q, .j35 J S R M O Q, .j35 J S R M O R, .j35 J S R O Q R, .j44 J T M O K Q, .j44 J T M O Q R,
  .j44 J T M O Q S, .j44 J T M O R S, .j44 J T M R K O, .j44 J T M R K Q, .j44 J T M R Q S, .j44 J T M S K O, .j44 J T M S K R, .j44 J T M S O Q,
  .j44 J T M S O R, .j44 J T M S Q R, .j44 J T O R Q S, .j44 J T Q R K M, .j44 J T R S K M, .j44 J T R S K O, .j44 J T R S M O, .j44 J T R S M Q
]
private def sp90 : List (OrigSpec) := [
  .j44 J T R S M R, .j44 J T R S M S, .j44 J T R S O Q, .j35 J T M K O R, .j35 J T M K O S, .j35 J T M K Q R, .j35 J T M K Q S, .j35 J T M K R S,
  .j35 J T M O Q R, .j35 J T M O Q S, .j35 J T M O R S, .j35 J T M Q R S, .j35 J T O K Q S, .j35 J T O K R S, .j35 J T O M Q R, .j35 J T O M Q S,
  .j35 J T O M R S, .j35 J T O O R S, .j35 J T R K O S, .j35 J T R K Q S, .j35 J T R L Q S, .j35 J T R M O Q, .j35 J T R M O S, .j35 J T R M Q S,
  .j35 J T R M R S, .j35 J T R O Q S, .j35 J T R O R S, .j35 J T S M O Q, .j35 J T S M O R, .j35 J T S M Q R, .j35 J T S O Q R, .j44 K R M O L Q
]
private def sp91 : List (OrigSpec) := [
  .j44 K R M O O Q, .j35 K R M L O Q, .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M O Q R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M R L Q,
  .j44 K S M R O Q, .j44 K S O Q L Q, .j44 K S O R L Q, .j44 K S Q R L Q, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j35 K S R L O Q,
  .j44 K T M O L Q, .j44 K T M O L S, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q O S, .j44 K T M R L S, .j44 K T M R O Q,
  .j44 K T M R Q S, .j44 K T M R R S, .j44 K T M S L Q, .j44 K T M S L R, .j44 K T M S O Q, .j44 K T M S Q R, .j44 K T O Q L S, .j44 K T O R L Q
]
private def sp92 : List (OrigSpec) := [
  .j44 K T O R L S, .j44 K T O R Q S, .j44 K T O S L Q, .j44 K T O S Q R, .j44 K T Q R L S, .j44 K T Q R Q S, .j44 K T Q S L O, .j44 K T Q S L R,
  .j44 K T Q S L S, .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S O Q, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q R,
  .j35 K T M O Q S, .j35 K T M O R S, .j35 K T R L Q S, .j44 L R M O O Q, .j44 L S M O Q R, .j44 L S M R O Q, .j44 L S Q R O Q, .j44 L T M O Q R,
  .j44 L T M O Q S, .j44 L T M O R S, .j44 L T M R Q S, .j44 L T O R Q S, .j44 L T Q R M Q, .j44 L T Q R Q S, .j44 M S Q R O Q, .j35 M S R O Q R
]
private def sp93 : List (OrigSpec) := [
  .j44 M T Q R R S, .j44 M T R S O Q, .j35 M T Q O Q S, .j35 M T R O Q R, .j35 M T R O Q S, .j35 M T R O R S, .j35 M T S O Q R, .j35 M T S O Q S,
  .j44 O T R S Q R, .j44 O T R S Q S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13))) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))) (.node (.node (.leaf sp17) (.node (.leaf sp18) (.leaf sp19))) (.node (.leaf sp20) (.node (.leaf sp21) (.leaf sp22)))))) (.node (.node (.node (.node (.leaf sp23) (.node (.leaf sp24) (.leaf sp25))) (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28)))) (.node (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31))) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34))))) (.node (.node (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37))) (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))) (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))))))) (.node (.node (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.leaf sp52) (.node (.leaf sp53) (.leaf sp54))) (.node (.leaf sp55) (.node (.leaf sp56) (.leaf sp57))))) (.node (.node (.node (.leaf sp58) (.node (.leaf sp59) (.leaf sp60))) (.node (.leaf sp61) (.node (.leaf sp62) (.leaf sp63)))) (.node (.node (.leaf sp64) (.node (.leaf sp65) (.leaf sp66))) (.node (.leaf sp67) (.node (.leaf sp68) (.leaf sp69)))))) (.node (.node (.node (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72))) (.node (.leaf sp73) (.node (.leaf sp74) (.leaf sp75)))) (.node (.node (.leaf sp76) (.node (.leaf sp77) (.leaf sp78))) (.node (.leaf sp79) (.node (.leaf sp80) (.leaf sp81))))) (.node (.node (.node (.leaf sp82) (.node (.leaf sp83) (.leaf sp84))) (.node (.leaf sp85) (.node (.leaf sp86) (.leaf sp87)))) (.node (.node (.leaf sp88) (.node (.leaf sp89) (.leaf sp90))) (.node (.leaf sp91) (.node (.leaf sp92) (.leaf sp93)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P L R S,N J M O,N B D G,P I L O,N K M R,P E F G,P J K T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k D A G,k F Q E,k F I D,k A A E,k D A F,k J D J,k O L O,k D O O,k F G E,k E G L,k D F D,k D O R,k G L D,k I R B,k M F I,k E B D,k F G L,k I M R,k M T O]), ([P D G I,P I K M,P Q R T,N Q R S,P A B D,N D J Q,P E F L],[k A A A,k A A B,k A A G,k A A K,k A A L,k D A G,k F Q D,k E I G,k D A F,k A E K,k F G E,k J S A,k I M R,k K A O,k K M M,k B B F,k O L L,k G E R,k F R T,k E F E,k F M B,k O G D,k A J S,k L J S]),
  ([P G I L,N G J O,P Q R T,P E F L,P J K T,P A F G,N Q R S,P I L R,P I L O,N J M O],[k A A A,k A A B,k A A J,k A A Q,k M F I,k F Q D,k F I D,k G Q I,k D F D,k O G G,k O L L,k M G I,k D D T]), ([P M O Q,N B D G,P Q R T,P E F L,P A B D,P J K T,P A F G,N F I L,P E F G,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k D A G,k F Q B,k B M L,k F I D,k E I G,k D Q J,k G T I,k I S J,k J E L,k J F D,k O O A,k D A F,k J E S,k B M K,k A E K,k D Q I,k J K A,k E F I,k F G E,k F J T,k E G L,k J S A,k I L I,k I O L,k B B F,k L K Q,k O O J,k E F E,k F O B,k F K I,k A J S,k G F D,k O O L,k E G I,k F G L,k K M M,k O O K,k F R T,k M T O,k M T Q,k F M B,k F G R,k L J S,k K F F,k O G D,k G E R]),
  ([N L Q R,N E J M,N B D G,P Q R T,N Q R S,P A B D,N D J Q,P E F L,N M O Q,N F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k F M B,k F S O,k F E O,k D A G,k D M O,k F F K,k B M L,k E I G,k L K A,k D A F,k G A M,k B B G,k B M K,k G E L,k F G E,k G S S,k J D Q,k O G O,k B B F,k E G L,k L K J,k G F B,k E F E,k A Q D,k J I E,k K G S,k J I A,k I Q F,k F R A,k L J K,k K A O,k L G S,k E B D,k E A M,k M G O,k K G G]), ([P J M T,N M O Q,N F I L,N K O R,N B D G,P R S T,P Q R T,P A B D,P E F L,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A T D,k D A G,k F J E,k F Q D,k D M O,k B M L,k E I G,k A A E,k D A F,k I R F,k B M K,k A E K,k G E R,k G A M,k F G E,k F Q Q,k E G L,k J S A,k D R B,k A Q D,k B B F,k D I K,k A Q B,k E F E,k G F F,k A K J,k A K B,k O O O,k O L L,k O M F,k G L D,k I O G,k F R A,k O I Q,k I M R,k J E O,k E B D,k O J J,k J B M,k F K F]),
  ([P G J T,N F G K,P A B D,P Q R T,N F I L,P R S T,P E F G,P E F L],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k F Q B,k F Q D,k B M L,k B O G,k E K B,k E M K,k F I D,k E I G,k D R R,k A A E,k J E S,k B M K,k A I A,k A O R,k G D S,k A E K,k D R Q,k D M L,k E D Q,k A G T,k A O Q,k E G L,k J S A,k G A M,k O O M,k A Q D,k B B F,k I O I,k A Q B,k I Q F,k E F E,k D K R,k B T K,k A K J,k F I I,k E G S,k I L I,k I O R,k A Q F,k L K Q,k O O Q,k A K M,k F O B,k A I I,k A R J,k D F D,k A F K,k G E L,k O L L,k O E Q,k F M B,k G F Q,k L K O,k A K R]), ([N B D G,P D E O,P A B D,P Q R T,P E F L,N L Q R,N F I L,P A F G,P E F G,P R S T],[k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k B M L,k F I D,k E I G,k I L L,k A A E,k B M K,k A E K,k L K T,k F M B,k E G L,k J S A,k F O B,k A Q D,k B B F,k D J S,k G F D,k A Q B,k E F E,k A J S,k A K J,k L J S,k D F Q,k O O M,k L K O,k O O O,k A K R,k A K B,k A F L,k G E L,k G F Q,k O E Q]),
  ([N L Q R,P A F G,P Q R T,P A B D,N F I L,P E F L,P E F G,P R S T,N G O Q,N G M Q,N F O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k D A G,k E M K,k E I G,k A A E,k D A F,k A E K,k F M B,k F O Q,k F G E,k J S A,k B K K,k L J K,k B B F,k A T R,k E F E,k A J S,k A K L,k L I K,k A J K,k J E G,k L K L,k A K O,k O O S,k G D L,k G D S,k G D T,k J G K,k A J G,k G S S,k L J I,k M F T,k M S K,k F R T]), ([N F G K,P E F G,P Q R T,P A B D,N F I L,P E F L,P R S T,N F O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k O O R,k D A G,k F Q B,k F Q D,k B M L,k A A E,k M T B,k D A F,k J E S,k B M K,k F G E,k D M L,k F J T,k E D Q,k G A M,k D R B,k M S S,k D Q T,k O O T,k M S G,k O L L,k O M F,k B S D,k M R L,k M S E,k B S B,k M T O,k F R A,k B Q F,k F G L,k J E L,k M F I]),
  ([N D E F,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k F Q B,k F Q D,k E K O,k A E D,k D S I,k E E E,k E E G,k E E I,k E I G,k A A E,k J E S,k E F M,k I R J,k A E K,k D M L,k J S A,k G A M,k B B F,k E F E,k A J S,k L G L,k O Q A,k I M D,k J T I,k K A K,k O L L,k I L I,k G E R,k F M B,k L K R,k L J S,k F O J,k O G D]), ([N J M O,N G J T,P Q R T,P D E F,N Q R S,N E O Q,N D J M,P D F I,N G J M],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k K E M,k K F B,k D A G,k M F K,k A T F,k D A F,k F A E,k F G E,k M D F,k M F G,k B L G,k O D D,k E S R,k J R F,k F J F,k F J J,k M R L,k O L Q]),
  ([P I K M,N G J T,P A B D,P Q S T,P Q R T,N M O Q,N Q R S,N F K L,P D E F,N D J M,N D J Q,P D F I,N G J O],[k A A A,k A A B,k A A G,k A A O,k K A L,k D A G,k F J E,k D A F,k G B G,k E S E,k F G E,k E F T,k K A A,k K M G,k B L L,k K A O,k M F M,k F K L,k F K S,k F L E,k M R R,k M S A,k K A D,k O J T,k K J A,k E T I]), ([P E F G,N F I L,N Q R S,P D E F,P A B D,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k A I R,k D A G,k F Q B,k F I D,k E I G,k J R R,k A I O,k B G R,k D A F,k J E S,k G J O,k I I B,k I I D,k I I E,k I I I,k A T B,k G B D,k B I T,k F G E,k D M L,k F O B,k M T B,k E A O,k E F Q,k B L L,k G A M,k G F D,k J B S,k J D Q,k K M F,k F J B,k I K G,k M Q S,k M Q T,k B A J,k G E R,k G F B,k O Q D,k J E L,k O Q E,k D B R,k F J G,k F R A,k F R T,k J R F,k K G S,k M S E,k M S K,k E S O,k K J B,k K G O,k F E K,k O B M]),
  ([P J M O,P F G K,P Q S T,P G Q R,P Q R T,P A B D,P D E F,P M Q R,P I L Q,P G I L,P D E G],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k F A Q,k E I G,k B F K,k J E L,k I J D,k G E L,k B F J,k M G O,k M G A,k K A K,k G S S,k J A J,k O G O,k E A S,k E F M,k B J B,k A A T,k E J Q,k E L L,k J G R,k G G R,k G B M,k L O S,k M D O,k M D R,k O J T,k B F T,k E J R]), ([N F I L,P A B D,P Q R T,P Q S T,P I L Q,P D E F,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k O Q F,k F Q B,k B D S,k B M L,k F A Q,k E I G,k J R R,k A S J,k E R G,k J E S,k B M K,k A S S,k E S I,k E S L,k D M L,k E R L,k E E M,k M O B,k G A M,k I K G,k O Q G,k A T L,k M F I,k F E Q,k I J I,k K A E,k O E Q,k O G G,k A F L,k M G I,k G F Q,k K I D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P D J M,N J M O,P D E F,P A B D,P I L Q,P Q R T,P F I L,N Q R S],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k I I O,k F A Q,k F I D,k E I G,k A S I,k A F L,k G E M,k G E R,k E E K,k F T J,k O G G,k G F R,k L Q I,k K M R,k B E L,k F O B,k O E Q,k G F Q,k K G T,k K I D,k E R G,k M G I]), ([N J M O,P A B D,P D E F,P I L Q,P Q R T,P F I L,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k I I O,k O Q J,k F Q B,k F A Q,k A S I,k J E S,k E E K,k D D Q,k K A E,k M F I,k B D T,k B E A]),
  ([N E F G,P A B D,N Q R S,P Q R T,P Q S T,P D E F,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O Q I,k F Q B,k A S J,k E R G,k B M L,k F A Q,k E I G,k O Q K,k J E S,k A S I,k B M K,k J E L,k D M L,k E E K,k E R L,k M G O,k G A M,k I J D,k B F K,k O Q G,k M G A,k I T O,k F D B,k O G O,k B A I,k G F B,k K G G]), ([P A B D,P I L Q,P Q R T,P D E F,N Q R S,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A Q,k O Q I,k O Q L,k F Q B,k F I D,k E I G,k O Q K,k J E S,k I I I,k G E L,k D M L,k J T T,k G A M,k L Q A,k M S S]),
  ([P G I L,P G M O,P D G M,P A B J,P O R T,N A B D,P I L R,N G J O],[k A A B,k A A L,k M J B,k J S F,k G J B,k D T D,k J M L]), ([P B D G,N B J Q,N G J O,N G J T,P Q R T,N Q R S,P D E L,P E L Q,P G M O,N B J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D A G,k B M L,k A Q R,k J L E,k J E B,k D A F,k B M K,k A Q Q,k K J D,k D M O,k F G E,k E B F,k A K I,k M S K,k G A M,k F F F,k F R T,k M S S,k M G G,k K J J,k G T D,k J J G]),
  ([N D J M,P E F G,N A B D,P D E F,P Q R T,N Q R S,P E L Q,N M O Q,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k J T T,k D A G,k D M O,k F F K,k F I D,k A A S,k D S M,k J R R,k F I R,k D A F,k G A M,k I I D,k I I E,k I I I,k J T F,k K K Q,k D T M,k F G E,k J D Q,k F O B,k M S S,k I G M,k L Q A,k A I E,k E A I,k G J E,k O Q Q,k D T D,k J F E,k K A O,k E B R,k F J G,k J K I]), ([P E F G,P J M O,N A B D,P E L Q,P Q R T,N Q R S,P I L Q,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A I R,k D A G,k F A Q,k F I D,k A A S,k D S M,k E B M,k J R R,k J E L,k D A F,k A S K,k I J D,k I I D,k K K J,k D T M,k D M O,k O Q R,k F G E,k I I Q,k G A M,k G L O,k D R B,k G L Q,k J D Q,k D Q T,k L Q F,k M F T,k G L S,k F R T,k I G G,k M I O,k O J T,k K J D,k M F M,k I B A,k F J G,k J F E,k J K I,k E B R]),
  ([P J M O,N A B D,P I L R,P E L Q,P Q R T,P I L Q,N Q R S,P D E F],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O Q S,k B M L,k E M K,k F A Q,k D S J,k D S M,k D R R,k J E L,k E R G,k B M K,k I J D,k D R Q,k D M O,k J S F,k M G O,k E R L,k B M M,k M G A,k G A M,k D T D,k B F K,k I G M,k O G O,k I T O,k A I E,k I A O,k K J K,k E A I,k O Q O]), ([P G I L,N G J O,P D E G,P Q R T,P I L Q,N J M O],[k A A A,k A A B,k A A J,k A A Q,k M G I,k F Q B,k F A Q,k O G G,k J E S,k I J I,k D D Q,k M F I]),
  ([N G I L,N A B D,P E L Q,P Q R T,P D E F,N Q R S,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k D A G,k F Q B,k B E A,k E R G,k F I D,k D S M,k E B M,k D A F,k J E S,k B D T,k I I J,k I I B,k F G E,k B D G,k F M L,k M F G,k K E E,k K E T,k I G T,k O O A,k J E G,k G L S,k D D F,k F I I,k F J J,k F R T,k J R F,k M I O,k E B R,k K J D,k J F E,k J O E]), ([N L Q R,P Q R T,P D E F,N Q R S,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k D O R,k F F R,k F S O,k F Q B,k E M K,k F A Q,k A Q R,k D O O,k O Q M,k J E S,k A Q Q,k A A S,k D S J,k D S K,k D S M,k B D G,k D T K,k J R S,k J R T,k K E E,k D T S,k F E E,k J E G,k O Q T,k K L S,k K E T,k O R B,k A G D,k A O G,k J S F,k O R A,k I D O,k D T D,k J O F,k K O F,k I G T,k F O B,k M G O,k O E Q,k I B L]),
  ([P G J O,P J O T],[k A A B,k A A J,k A A K,k A A L,k E M K,k F A Q,k E I G,k A O L,k I J K,k A O K,k D S J,k G F B]), ([N B D G,N J M O,P A B D,P R S T,P O Q S,N E G K,P L Q R,N G J M,P Q R T,N D G L],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k F I E,k F M L,k O Q B,k E G Q,k F Q B,k F Q D,k E I G,k O O A,k M I R,k M S O,k M F J,k O L L,k G E O,k B F D,k I I I,k E G L,k B F B,k E R L,k I O L,k K F G,k I M D,k F A S,k E F M,k O J G,k G B M,k J A L,k E L M]),
  ([N J M O,P A B D,P L Q R,P Q R T,P R S T,P G I L],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O Q B,k F Q B,k F Q D,k E M K,k F A Q,k F I D,k E I G,k A A E,k J R R,k J E S,k I S F,k O L L,k D M L,k E T M,k E F E,k M Q M,k G A M,k A J S,k D F D,k J D Q,k L G M,k G E R,k E Q A,k E E K,k K F E,k I J I,k I J S,k J R S,k M F I,k F B J,k F S I,k K F I,k O R F,k G D S,k J F Q,k M S O,k G R B,k E T B,k I I R,k L O M,k B G D,k E L D,k B G B,k G B D,k E G B]), ([P B D G,N M O Q,P O R T,P M O T,P L Q R,P A B D,P G M T],[k A A A,k A A B,k A A J,k A A O,k G E F,k F Q D,k E M K,k E O F,k G D S,k M S E,k M S Q,k O I Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P A B D,P Q R T,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k O Q B,k D A G,k F Q D,k B M L,k F I D,k D R R,k A A E,k D A F,k B M K,k D R Q,k O Q M,k O R D,k F G E,k F G L,k I S F,k O L L,k O M F,k O R G,k E F E,k B S D,k J E L,k B S B,k O R I,k E G L,k I O G,k F E R,k F R A,k O I Q,k M R L,k J A G,k B F D,k I I I,k J S T,k B F B,k E R L,k G B M,k I M D,k E F M]), ([N G I L,P D E F,P L Q R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k F M J,k E R G,k F G L,k F I D,k O D B,k I I I,k B L I,k B L G]),
  ([N G J T,N M O Q,P K M T,P M O T],[k A A A,k A A B,k A A G,k A A O,k D A G,k M S E,k D A F,k F R A,k F G E,k M R L]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O Q B,k O R J,k F Q B,k F Q D,k B M L,k F A Q,k F I D,k D R R,k A A E,k J R R,k A A S,k D S J,k D S K,k J E S,k B M K,k D R Q,k O R D,k D T M,k J R T,k O L L,k O M F,k O R K,k F D Q,k I J S,k M Q M,k J B M,k M F E,k E D D,k D F D,k F E B,k J E G,k G O F,k F A S,k M F I,k J E L,k O R L,k I E D,k E R L,k I S R,k I T E,k O I Q,k O J J,k J E O]),
  ([P L Q S,N E G K,P F G K,P R S T,P Q S T,P G I L,N G J M,N E I L,P G J T,P D E O,N D G K,P L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k J B O,k B Q G,k A L I,k F Q B,k F Q D,k F Q F,k B D O,k F D O,k O M G,k B O G,k E M K,k F A Q,k I S L,k O L T,k D K K,k A M A,k B T S,k I S R,k A T O,k E B F,k D G B,k I T G,k E L J,k O I Q,k B A L,k G K S,k K J E,k M K A,k B D M,k O M J,k D R S,k I T A,k O I S,k F D Q,k I T T,k M F E,k M F I,k M K B,k D O G,k J E O,k O M K,k J E I,k O J J,k E M O,k I T E]), ([P K M T,P F G K,P D E L,P Q S T,P B D G,P G I L,N E I L,P B E I,P D E O,P R S T,P L Q R,P G J T,P D E Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k F Q B,k F Q D,k B D R,k F D O,k B O G,k E M K,k F A Q,k A E E,k A Q R,k I B E,k A A E,k I S L,k M F D,k D F D,k G D S,k I E M,k A Q Q,k A O T,k E B F,k O F K,k I A K,k D T K,k G K Q,k O R O,k M G Q,k E O D,k F E B,k G A M,k M I R,k M F O,k M G A,k M K D,k M L E,k I S S,k A T M,k G K S,k B A K,k D G B,k O I A,k O I F,k I L O,k D L M,k E R B,k F R G,k O J D,k G A J,k I E R,k F D S,k D G Q,k I D F,k F D K,k J B K,k M F I,k G K L,k D L D,k M G G,k O I I,k F F M,k F T M,k K B T,k O I D,k I T D,k D M D]),
  ([P J M O,N E I L,P G I L,P F G K,P B D G,P M Q R,P D E L,N J R T,P Q S T,P I L Q,P K Q R,P M O R],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k D G R,k F Q B,k F Q F,k B E I,k B M L,k E M K,k M F O,k A E G,k E B M,k B F K,k I S O,k I S S,k D G Q,k I S K,k B M K,k O I A,k G L L,k I A L,k M G A,k K A F,k M G I,k O I F,k F B E,k O I I,k O J D,k I B I,k F T M,k F D S,k E B F,k I T J,k O I D,k J B K,k F F M,k K B T,k K D J,k I T D,k G L I,k O K O,k M M Q,k F E G]), ([N G J M,N K M Q,N E I L,N J R T,P Q S T,P G I L,N J M O,P I L Q],[k A A A,k A A B,k M F I,k M G A,k F Q B,k F D S,k O I F,k O J D]),
  ([N A B D,P L Q R,P Q S T,P R S T,P G I L,P G J T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A Q,k O R M,k F Q D,k F Q E,k F Q F,k B M L,k E M K,k F A Q,k F I D,k A A S,k D S I,k D S J,k D S K,k D S M,k D S Q,k D S R,k A Q R,k J S F,k A A E,k D K J,k B M K,k L O E,k I I I,k L G G,k J R T,k A Q Q,k D T D,k K R B,k E R L,k D T T,k F D O,k L O B,k D T K,k D F M,k O R Q,k I A Q,k A R S,k O L M,k M G Q,k F E B,k G A M,k M K D,k M K S,k M L E,k I D G,k A T M,k I A S,k B A K,k I L O,k G A J,k O R R,k O R S,k A O J,k I A I,k I B Q,k D E S,k O F B,k O K E,k M L T,k D E A]), ([P I L Q,N D J O,P G J T,P G I L,N D J Q,N J M R,N K M R,P Q S T,P A B D,P D F M,P E G M,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k D D S,k I R Q,k M K D,k M K S,k F Q E,k F Q F,k B M L,k B O F,k E M K,k F A Q,k F I D,k M F O,k M I I,k E E K,k D K J,k B M K,k B O I,k G D Q,k B E S,k B F D,k G J Q,k I K F,k E G L,k B G L,k B G F,k O F A,k O F B,k O K E,k G B S,k B S T,k L D Q,k B K O,k E F M,k I J T,k I M E,k L M T,k E R L,k E A K,k I I B]),
  ([N M R T,P J K O,P F G K,P A B D,P D F M,N D M O,N J M R,P G J T],[k A A G,k A A J,k O E T,k B E I,k B O F,k M D J,k B S O,k G B S,k K I I,k E F M]), ([P G K O,P J K O,P J O R,P A B D,P D F M,P F J T,P Q S T,N J M T,N G K Q,P D G K,N D M R,N D M O,P F G K,N D J O,P D E G],[k A A G,k B J R,k L D B,k K I I,k K G F,k E F M,k F B E,k G B I,k G D A,k O K S,k K B B,k M E E]),
  ([P I L O,N J M T,P A B D,P L Q R,P D F M,P Q S T,P D E F,P E I L,P G J T,P M O R,P B D M,N J M R,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B Q K,k G F M,k F Q D,k F Q E,k B M L,k B O G,k E M K,k F A Q,k F I D,k M F E,k E I G,k J R R,k D K J,k B M K,k D F D,k G D L,k B F D,k I I B,k M D I,k A T A,k O L L,k O L M,k E G L,k B F B,k E B Q,k E R L,k L I A,k A S I,k D S F,k O S B,k E E K,k G G A,k J R S,k K I D,k L B D,k L B R,k L D D,k F B O,k B Q R,k B Q T,k B R I,k L I D,k M J G,k G F B,k G F I,k G O A,k O G J,k O S D,k F O G,k L T D,k O G A,k E L L,k D A E,k G B I,k K T O,k E F M]), ([P G J M,N J M O,P Q S T,P L Q R,P G I L,P R S T,P G J T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k O R T,k D A G,k F Q B,k F Q D,k F Q E,k B M L,k B O G,k E K B,k E M K,k F A Q,k F I D,k A Q R,k E I G,k D A F,k B M K,k A G Q,k A O J,k A T K,k B E K,k A E K,k A G O,k A O I,k B E J,k J S A,k A F K,k G E O,k G E R,k B B F,k D F D,k E F E,k O L M,k O L O,k A J S,k E Q J,k E Q L,k L G M,k O D G,k D G E,k E E K,k G F M,k G F D,k G J Q,k I J L,k J R S,k J T J,k K I D,k F B O,k F B R,k B Q T,k M I E,k M J G,k G F B,k D E S,k O G J,k O I S,k O S A,k F E B,k F K F,k L G L,k E A J,k I I B,k O S E,k E R L,k D B G,k F S I,k F S K,k F R Q,k O G I,k O L R,k B T I,k B Q M,k E Q D,k E R S,k O S B,k G G A,k L B L,k E A S,k E F M,k G K I,k G B I,k L T D,k E L L]),
  ([N K M R,N J M O,P A B D,P R S T,P G J T,P L Q R,N G J M,P K O Q,N I L O,N E G L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k B Q K,k E M L,k F A R,k F I E,k F Q B,k E E M,k E I G,k G D S,k B F D,k M F J,k O I S,k G J R,k G E R,k B F B,k F B J,k F J T,k F S I,k K A F,k K F I,k O J G,k L G J,k E G Q,k E A J,k M I R,k I I I,k J A L,k E R L,k E L M,k K A K,k G B M,k E F M]), ([N J K Q,N A D G,P G L Q,P L O Q],[k A A J,k A A L,k M F R,k K K L,k E B G])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N J M O,P L Q R,P Q S T,P R S T,P G J T,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R T,k O S F,k F Q B,k F Q D,k B O G,k E M K,k F A Q,k F I D,k E I G,k B M M,k B Q K,k F M L,k F M M,k M F I,k M F J,k G D S,k B F D,k A E K,k G E R,k D Q I,k E G L,k B F B,k K A I,k I O I,k K F G,k L G M,k E E K,k J R S,k K A F,k E I S,k F A S,k F B A,k G G L,k O S G,k G L B,k I O L,k K S J,k L A I,k O O B,k G F I,k F S I,k B K B,k B R I,k D G B,k O L T,k F B O,k O S I,k O I A,k F B E,k K K S,k O I F,k O J D,k F K B,k F S M,k L G J,k O K D,k D T L,k I E A,k E R L,k I M A,k E F M,k G B K,k G D I,k E L M,k M E L]), ([P J K Q,P B D F,P A B D,P O Q S,P Q S T,P D G K,P K Q R,N E G K,P F J K],[k J A D,k L T J,k F B E,k G D D,k K S L,k K I Q,k G D I,k M E O]),
  ([P K M R,P K Q S,P Q S T,P D G K,P J M O,P F J M,P A B D,P F G K],[k A A G,k A A O,k I M A,k K S J,k L T F,k E F M,k G D D,k G D I,k K F M,k M E K,k O K A]), ([P F G K,P L Q R,N G J M,N E G L,P A B D,P Q S T,P D G K,P J M O,P J M T,N E G K,P F J T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k B J Q,k F Q D,k F Q E,k A Q R,k E I G,k A Q D,k B M M,k D K J,k A Q Q,k G E L,k A Q B,k D E K,k K A K,k E F M,k G B M,k E L L,k J T B,k J A A,k J A E,k F A S,k G A G,k O S K,k E Q F,k O S L,k O K G,k B K Q,k G D I,k K S K,k O K S,k J A G,k O I Q,k G F K,k I O G,k K F M,k A F R,k O M G,k G D F,k E I M,k M E I,k K R M]),
  ([N J K Q,P D G K,P J M O,P R S T,P A B D,P L Q R,P J K T,P Q S T,N F I L,P G I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k F Q D,k M F O,k E I G,k J S F,k J T G,k E L J,k F K F,k G E L,k D E K,k A L A,k O L T,k O M G,k D F G,k K A K,k D G B,k I O G,k F I I,k G F I,k O I Q,k L A J,k J E O,k O J J]), ([P J R T,N O R S,N F I L,P D G K,P G K O,P G I L,P L Q R,P A B D],[k A A A,k A A B,k A A J,k A A L,k F Q D,k A O F,k E I G,k G F I,k L A J,k O J J,k F K F,k M K D,k A O M,k A O O]),
  ([P M O R,N K O Q,P E F K,P G I L,P M Q R,P Q S T,N F I L,N K M R,P J L Q,P J M T,P D G K,P L Q R,P A B D,P J M R,P J M O,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k D L A,k O D E,k D G Q,k J E O,k F Q F,k F J S,k E B M,k E I G,k J S G,k A Q D,k D F B,k G L L,k A E J,k G E T,k O S O,k I F D,k L G T,k E E K,k K A F,k E D D,k F A S,k O S Q,k D I R,k O I A,k O K E,k F B E,k F K K,k K K S,k K L M,k O I F,k O I I,k M M Q,k F L J,k F T M,k G O R,k I Q A,k L I G]), ([N K O Q,N K M R,P Q S T,P L Q R,P G I L,P D G K,P R S T,P E F K,P M Q R,N F I L,P J L Q,P J M T,P A B D,P J M R,P J M O],[k A A A,k A A B,k A A I,k A A O,k O S R,k F Q D,k G A J,k O I Q,k I O G,k K F S,k O M G,k I Q J,k F K F,k M L E]),
  ([N K M R,P E F L,P Q S T,P D G K,P L Q R,P G I L,P R S T,P E F K,P M Q R,N F I L,P J L Q,P J M T,P A B D,P J M R,P J M O],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k O D E,k O S S,k F Q B,k E I G,k D E K,k I O O,k O I S,k G E L,k I R T,k J E I,k L G M,k F L R,k E E K,k L I E,k K A F]), ([P L Q R,P G I L,P Q S T,P R S T,P G J T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k O R T,k O S J,k F Q B,k F Q D,k F Q E,k F Q F,k B M L,k B O G,k E M K,k F A Q,k F I D,k E I G,k A A E,k D K J,k B M K,k G D S,k B F D,k M D L,k A E K,k G E L,k E G L,k B E F,k B F B,k J S A,k L G E,k A Q D,k J T G,k B B F,k A O I,k A Q B,k K A I,k E F E,k L G M,k A K J,k E E K,k A K B,k J R S,k K A F,k E D D,k E I S,k O S M,k G G L,k A L J,k E R L,k E A A,k I M I,k G M R,k I E D,k E B S,k D T L,k D T M,k D T O,k D T Q,k L G J,k L M B,k L M E,k B I M,k O S O,k D F M,k D E I,k G F D,k K M Q,k F T S,k O S T,k L A I,k G F I,k B K B,k O I A,k O I B,k B E Q,k F B E,k F K F,k K K S,k M L E,k O I F,k B G O,k F F B,k O J D,k I R K,k F K B,k G A J,k J B K,k D G Q,k I F J,k G E T,k K L M,k O I I,k F L R,k F T M,k L I E,k I Q A,k O I D,k I O O,k L I I,k O K O,k G O R,k D E A,k M M Q]),
  ([P K M R,P J M O,P G J T,P A B D,N K O Q,P G I L,P Q S T,P D G O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k O T A,k D A G,k F Q D,k F Q F,k B M L,k E M K,k F A Q,k F I D,k E B M,k E I G,k J D R,k M I D,k A A E,k D O D,k F S Q,k D A F,k D K F,k B M K,k G D S,k B F D,k A B F,k A E J,k A E K,k G E L,k D E S,k D M Q,k M F O,k B L K,k D M L,k E G L,k B F B,k A B I,k J S A,k F L Q,k G A M,k A Q D,k J T G,k L A I,k B B F,k I O I,k A O I,k G Q A,k G F I,k E F E,k M G A,k L G M,k B K B,k B R I,k O I A,k O I F,k E E K,k F F B,k F R G,k I J Q,k M L B,k E D D,k E I S,k F B E,k I Q J,k G G K,k G A J,k D G Q,k I L A,k G E T,k K L M,k O I I,k F L J,k F T M,k I Q A,k J A E,k O I D,k B J J,k J S T,k O K O,k B I T,k G B K,k E F M,k I M A,k E R L,k G M O,k I E A,k E B S,k D T L,k L I G,k L G J,k G O R,k F K K,k M M Q]), ([N O Q S,N E G M,P A B D,N F K L,P G J T,P J M O,N K O Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k E R D,k F L J,k G A G,k B M L,k E M K,k F A Q,k F I D,k E E O,k A T S,k I Q K,k J A E,k J D K,k B M K,k G D S,k B F D,k J R S,k A R Q,k E I S,k E G L,k B F B,k A T Q,k G G L,k A Q A,k J T B,k E A A,k I Q A,k G B M,k L I G,k E F M,k A G F,k K A K,k I E D,k E R L]),
  ([N J R T,N F I L,P Q S T,P I L Q,P G I L,P G J T,P J M O,N K O Q,P M Q R,P A B D,N K M R],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k B R I,k F Q J,k D A G,k F Q F,k B M L,k E M K,k F A Q,k F I D,k M F O,k E I G,k B G R,k B M K,k G D Q,k K S D,k L G F,k M D G,k O I A,k A E K,k G E L,k B I T,k E G L,k A R I,k K A I,k L G E,k A Q A,k D I E,k L G M,k D I R,k A O I,k E E K,k O K E,k M G A,k I J L,k K A F,k L D G,k D E A,k O I F,k E D D,k F B E,k M L T,k M M Q,k G O R,k O T D,k O I I,k K L M,k A F O,k G E T,k G G E,k O F J]), ([N E G M,N G M Q,P A B D,P G J T,P J M Q,P Q S T,N D J M,P F L Q],[k A A B,k A A G,k A A J,k A A K,k A A O,k F B T,k L J K,k B M L,k E M K,k F I D,k J A K,k E E G,k B M K,k G D S,k B F D,k I I I,k E G L,k B F B,k E R L,k J T B,k K A K,k G B M,k E F M]),
  ([P G M O,N F I L,P D G K,N G M Q,P G I L,N E G K,P J M Q,P Q S T,P J K Q,P A B D,P R S T,P E G M,N D J R],[k A A A,k A A B,k A A K,k A A L,k O R J,k F Q F,k E E L,k E I G,k K G G,k G F B,k O G L,k O G Q,k F B E,k M M Q,k L A K,k F K K,k O L B]), ([N F I L,N K O S,P G I L,P J M O,P Q S T,P A B D,P R S T,P G J T,P D G O,N K O Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k O T A,k O T B,k F Q B,k F Q F,k B M L,k E M K,k F I D,k E I G,k A A E,k F K E,k F M D,k E Q B,k O I S,k B M K,k G D S,k M D G,k A E K,k G E L,k M F O,k D M L,k E G L,k K A I,k G A M,k A Q D,k L G M,k O T E,k A O I,k E E K,k G F I,k M G A,k K A F,k L A M,k L A O,k O T F,k O T G,k M G O,k J E M,k D L S,k M M S,k F B E,k D E A,k L A K,k O L B])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P J M O,P G K O,P Q S T,P A B D,P G I L,P G J T,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k O T A,k B M L,k E M K,k F A Q,k F I D,k E I G,k A A E,k D O D,k F S Q,k B M K,k A O R,k G D S,k B F D,k A E K,k G E L,k D O E,k A O Q,k E G L,k B F B,k D M L,k A Q D,k A Q G,k I O O,k J T G,k G A M,k A O I,k K A I,k M G A,k L G M,k D I F,k E E K,k D I E,k K A F,k G F D,k E I S,k A R O,k G G L,k D J T,k G F J,k L E J,k O T I,k L G J,k D T L,k I E D,k E R L,k K A K,k E F M,k G B M,k J T B,k K B B,k J A E,k L T K,k G A G,k G D D,k J A O,k K F L,k M G I]), ([P O Q S,P F G K,N D J Q,P G K T,P A B D,P D F M,N J M O,P Q S T,P J K R,P I L Q,P F I L,P B D M,P G I L,N J M T],[k A A B,k A A G,k A A J,k A A K,k A A L,k O G I,k E M K,k F A Q,k M F O,k E I G,k M G I,k A E K,k A O L,k K M K,k A O K,k L G M,k J J R,k E E K,k G T J,k K I D,k L Q J,k G F Q,k G B R,k O E O,k E F M,k B S T,k K M L]),
  ([P F I L,P G K O,P A B D,P D F M,P I L Q,P G I L,P J K O,N J M R,P G J T,N D J Q,N J M O,P Q S T,P J K R,N J M T],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k B Q K,k B M L,k B O F,k E K B,k E M K,k F A Q,k F I D,k M F O,k E I G,k O D J,k B M K,k J Q T,k K M O,k M D I,k A E K,k A F K,k A R E,k J S A,k K M K,k B B F,k L G L,k L G M,k E F E,k E E E,k E E K,k I I B,k E R L,k O T K,k F F D,k F T G,k A R T,k K I D,k K I I,k O S B,k F M T,k E A S,k E F M,k G K I,k G B I,k L T E,k K A T]), ([N M R T,N G J Q,P G I L,N F I L,N J M R,P Q S T,N K M R],[k A A A,k A A B,k O F B,k F Q F,k M L T,k O K E,k F K K]),
  ([N O Q S,N G J R,N K Q S,N Q R T,N F I L,P D E M,P G I L,N G O Q,N K O Q],[k A A A,k A A B,k A A I,k A A Q,k M M S,k F R M,k D A G,k F Q F,k G A G,k E S L,k F K K,k D A F,k I L G,k O L B,k B L K,k L J D,k M J T,k F J Q]), ([P G K O,P A B D,P Q S T,P G I L,P G J T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k O R J,k O T A,k O T J,k F Q F,k B M L,k E M K,k F A Q,k F I D,k E I G,k A A E,k D O D,k F S Q,k B M K,k G D S,k B F D,k A E K,k D O E,k M F O,k E G L,k B E F,k J S A,k D D Q,k D M L,k A Q G,k I O O,k K E J,k K F G,k B B F,k M F I,k G A M,k D E L,k A F L,k A K A,k G E O,k G E R,k E F E,k G F R,k O G E,k A J S,k D M I,k L G M,k E Q G,k E E K,k D E S,k J T J,k K M R,k B R B,k G F F,k O T L,k B I M,k O T M,k G G A,k L B D,k L D E,k O T O,k O G I,k M G I,k K I D,k G F Q,k O E R,k O J S,k M L T,k D E A]),
  ([P A B D,P G I L,P G J T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k O T A,k O T Q,k F Q B,k F A Q,k F I D,k E I G,k D O D,k F M D,k F S Q,k B M O,k B R L,k B F D,k A E J,k D O E,k M G L,k M G I,k B F B,k B K L,k D D Q,k I F I,k M F E,k L I T,k J A A,k O D J,k E E K,k E L L,k G E O,k G J R,k G B M,k K A F,k E F M,k L I E,k K A K,k E A K,k E R L,k I I I]), ([N F I L,P D I O,P I L O,P E L M,P R S T,P E L O,P G J T,N A B D,P G I L,N O Q S,P B D M,N G M R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A Q,k B M F,k D D L,k G A G,k F A Q,k F I D,k A A S,k A E L,k D S I,k D S J,k D S K,k M K T,k I F K,k I I I,k I J B,k F E I,k A S J,k D T R,k B B E,k E S L,k M M R,k M M S,k I D L,k I E O,k L B D,k A S T,k M M D,k F A B,k L B S,k A M E,k D T B,k E A T,k G T O,k K A Q,k L S J,k L T B,k G K E,k G K G,k J S S,k J T J,k J A E,k M F I]),
  ([P I L S,P F G O,P E L M,P D E L,P G I L,P I L Q,P R S T,P B D M,P Q S T,N G M R,N O Q S,N G M Q],[k A A B,k A A I,k A A J,k A A K,k A A Q,k A K Q,k M K S,k M M R,k M M S,k G A G,k F A Q,k D R K,k D O D,k I D L,k I L J,k L S J,k L T B,k F S K,k L M S,k A M O,k I M K,k E E Q,k A M J,k J T J,k J T A,k M F I,k J A E]), ([N K O Q,N I K Q,N O Q S,P D E I,N D M O],[k D M A,k F R M,k D L S,k K I F,k F D K]),
  ([P M R T,N O Q S,P G I L,P R S T,P Q S T,P G J T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k O T A,k O T R,k D A G,k F Q F,k G A G,k B M L,k F A Q,k F I D,k A Q R,k J S F,k D R K,k D R A,k D O D,k F F S,k F S Q,k D S I,k D S K,k D S M,k D A F,k J D K,k B M K,k A Q Q,k D T D,k D R D,k O M L,k F F Q,k F S K,k I I I,k J R T,k B L K,k D T K,k B D E,k K B Q,k K E E,k K F K,k E R L,k L O B,k A G A,k B F K,k I D J,k I T J,k K D J,k I B M,k I B Q,k M K T,k E O S,k F E I,k O T S,k J S D,k D S S,k G T O,k K A Q,k O T T,k D E A,k O L B,k M K Q,k Q A A,k I G F,k I T D,k O D J,k E A I,k K B S,k G I S,k J L E]), ([P K O Q,P M Q R,P G I L,P I L Q,P B D G,P E L O,P D E L,P J K O,P F G K],[k A A B,k A A J,k A A O,k A A Q,k D F G,k E M K,k I G F,k I L F,k I T D,k O D J,k D F F,k E A I,k D D Q,k K B T,k I A I,k G J A,k J L E,k M F I,k A I G]),
  ([P K Q R,P J M O,P B D G,P F G K,P M Q R,P D E L,N E I L,P Q S T,P I L Q,P G I L,P M O R,P I K Q],[k A A B,k A A G,k A A J,k O R R,k B D R,k E M K,k M J T,k I A S]), ([N G J M,N G M Q,P G I L,P Q S T,P I L T,P B D G,P F G K,P M Q R,P D E L,N E I L,P I L Q,P M O R,P I K Q,P B J R,P R S T,P J K M,P M O Q,P I L O],[k A A A,k A A B,k A A J,k A A O,k A A Q,k M G A,k O R M,k M F I,k F Q F,k B M L,k E M K,k I G J,k Q A E,k B M K,k A I E,k J L E,k O L B,k E A I,k E B F,k D E A,k G J F,k M M Q,k M M D,k O I F,k G K S]),
  ([N O Q S,P G I L,P Q S T,P R S T,P G J T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k O T A,k O T R,k Q A B,k F Q F,k G A G,k B M L,k F A Q,k F I D,k A Q R,k J S F,k D R K,k D O D,k F S Q,k D S I,k D S J,k D S K,k D S M,k D S O,k D Q J,k J D K,k B M K,k L O D,k A Q Q,k D T D,k F F Q,k F S K,k I I I,k J R T,k D Q I,k E O T,k K R A,k D T K,k K E E,k K F K,k E R L,k L O B,k A G A,k B F K,k Q A D,k M R G,k I D J,k I T J,k F O F,k K I D,k Q A A,k K D J,k K I E,k F O A,k I B M,k J Q A,k E D D,k D J B,k Q A F,k G O K,k G O D,k D E S,k O F B,k O K E,k M L T,k D E A]), ([P L S T,P I K Q,P J K R,P I L Q,P G I L,P O Q S,P Q S T,P D G O,P B D G,N Q R T],[k A A A,k A A B,k A A J,k A A K,k B M I,k A F J,k D A G,k F Q F,k B M L,k E M K,k F A Q,k A E G,k B L S,k I D Q,k D A F,k O L B,k B M K,k K O G,k B L K,k I B I,k E D D,k M J T,k M L D,k E B F,k G O M,k I B R,k O I I,k O K R,k M G G,k D F J,k G K L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P K Q R,P J Q S,P G I L,P I L Q,P Q S T,P O Q S,P B D G,P D G O,P I K Q],[k A A A,k A A B,k A A J,k B M I,k D A G,k B M L,k E M K,k B L S,k D A F,k B M K,k I B I,k B L K,k E B F,k M J T,k M L D,k G K S,k G L J,k O I I,k O F J,k M G G,k G K L]), ([P G J R,P I L S,P B D G,P D G O,P Q S T,P G I L,P I L Q,P B D O,P R S T,P O Q S],[k A A B,k A A J,k A A K,k I D Q,k E M K,k F A Q,k A E G,k I A S,k K O F,k L D G,k O I I,k M L T,k I D R,k M G I,k M M T,k I A L,k I B R,k O F J]),
  ([P G J O,P J Q S,P I L Q,P G I L,P Q S T,P B D G,P I L S,P E L Q,P D E L,P F G M,P M Q R,P B D F,P O Q S,P J R T],[k A A B,k A A J,k A A K,k A A L,k O R E,k B M L,k E M K,k F A Q,k M F O,k A E G,k E B M,k D J M,k B M K,k J O D,k O G L,k K F L,k G M D,k I I A,k M M L,k I A B,k M G O,k K M I,k L T I,k E D D,k K J K,k M M Q,k I B L,k O G Q,k O E R,k M G A,k G O B]), ([P I K Q,P G I L,P Q S T,P G J T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k O T A,k O T R,k Q A G,k D A G,k F Q B,k B M L,k F A Q,k F I D,k A Q R,k J S F,k A A E,k F F S,k F O O,k F S Q,k D S I,k D S J,k D S K,k D S L,k D S M,k D S R,k D A F,k J E T,k B M K,k L O E,k A Q Q,k D T D,k B M G,k I I I,k J R T,k B L K,k B D G,k D M L,k K R B,k D T K,k B L S,k E R I,k E R L,k L O B,k K E E,k G A M,k J D B,k B F K,k J E I,k D D D,k B S G,k K L S,k B F R,k A G D,k I T R,k I D Q,k K J R,k K O F,k K O G,k K O I,k Q A I,k E D D,k A E R,k D E A,k M L T,k Q A K,k Q A J,k B R I,k M M D,k F F F,k Q A L,k M G G,k G T E,k I G Q,k J A O,k O G I,k J M K,k J L T,k G O F,k E B F,k I G A,k M F G,k L S I,k J E M,k K J J,k M G M,k J J G]),
  ([P J O Q,P K Q R,P F G K,P E L Q,P D E L,P B D G,P G K O,P E L O,P O Q S,P Q S T],[k I G Q,k J A O,k O I I,k J M K,k J O A,k K B A,k K J D,k A E O,k L S F,k G T T]), ([N M O R,P M Q R,N K Q S,P G I L,P I L Q,P F G K,P K Q R,P D F O,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k F Q L,k G A J,k F A Q,k E B M,k E I G,k O D F,k I M L,k A E J,k L T G,k I F A,k F B E,k L G M,k E E K,k I J D,k K A F,k M G A,k G L Q]),
  ([P G I L,P G J T,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A Q,k O R M,k O T A,k O T R,k Q A G,k Q A M,k F Q B,k B M L,k E M K,k F A Q,k F I D,k J S F,k A A E,k F F S,k F S Q,k D S I,k D S J,k D S M,k F S A,k J E T,k B M K,k L O E,k D T D,k M F O,k I I I,k B D G,k D M L,k B D I,k E R L,k K E E,k G A M,k J E I,k M G L,k Q A O,k M G I,k I A L,k I A O,k J O D,k K F L,k O G L,k I I A,k Q A Q,k M G O,k D G Q,k I B J,k K R I,k A O G]), ([N M O T,N K M O,P Q S T,N J M O,P K Q T],[k A A L,k O K A,k O E O,k E Q F]),
  ([P F G K,P O Q S,P R S T,N J O Q,P G J T,P D E G,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k Q A R,k F D D,k B D R,k B E I,k B O F,k E M K,k F A Q,k E I G,k J R S,k B F K,k A A E,k E D O,k E J E,k E K R,k E R G,k J R G,k M D L,k G J R,k A T G,k G Q M,k G Q O,k G Q Q,k J K S,k A L S,k K A K,k A S O,k I I I,k E A O,k F T S,k O L R,k A S M,k D S I,k E A L,k E Q D,k G D S,k G E L,k G E O,k G E R,k G F R,k L L G,k E G I,k K M S,k K M T,k B S T,k D A S,k Q A S,k F A L,k G F Q,k K I D,k K I E,k O S B,k B Q T,k G G A,k G F B,k L D A,k K L L,k K R S,k F A M,k O G J,k O B S,k F O G,k O G A]), ([P D J M,P J Q S,P Q S T,P A B D,P D M R],[k A A B,k A A L,k E I G,k A F L,k G E O,k G G A,k O F B]),
  ([N G J O,N F G K,P Q S T,P A B D,P D F I,P I L Q,P O Q S,N Q R S,P D G I,P E F L,N E G I,N J O Q,P D E I,P G J T],[k A A A,k A A B,k A A L,k A A O,k D R T,k E M M,k B Q T,k F A F,k D A G,k F D D,k F Q D,k E I G,k D R S,k G D S,k M G F,k D A F,k M G J,k G F B,k D J O,k D A S,k F A G,k E G L,k K L L,k G F J,k I K Q,k F A L,k B L L,k K G R,k K G S,k F A M,k L J F,k K E I,k L E G,k D B D,k F M B,k J E I,k D E B,k M T R,k F D I,k F I I,k L A J,k L D B,k G F I,k Q B A,k O I F,k K A G,k K F F,k F R A,k D G K]), ([N D J M,P A D O,P R S T,P D G K,N J O T,N J O R,P D G I,P G K R],[k A A A,k A A B,k A A G,k A A I,k A A O,k K R K,k D A G,k D G Q,k O G R,k D A F,k G A J,k F G E,k G M K,k K A O,k L D J,k F R J]),
  ([P O Q S,N J O Q,P R S T,P D E G,P Q S T,P G J T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k O R M,k Q A R,k Q A T,k D A G,k B M L,k B O G,k E M K,k F A Q,k F I D,k E I G,k J R S,k A A E,k B E A,k E K R,k E R G,k F G L,k D A F,k B M K,k G J R,k M D L,k A T G,k B D T,k G K A,k I I I,k F G E,k A T Q,k E A O,k E A T,k D S I,k E A K,k E A L,k J R G,k E A R,k G D S,k E D B,k A J S,k E G I,k E G L,k L M B,k Q B B,k B M S,k G O G,k G O J,k J I Q,k K I D,k O G M,k G M J,k F I L,k K O J,k Q B D,k F R T,k A F L,k G E L,k G F M,k G F Q,k D E L,k O D F,k Q A S,k D F R]), ([N J O Q,P D E G,P R S T,P Q S T,P G J T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k Q A R,k Q B E,k F A Q,k F I D,k E I G,k E J E,k E R G,k F M T,k G A G,k I I I,k J O G,k K I D,k D G I,k D S I,k G J G,k K L B,k J G F]),
  ([P D J M,P D E I,P E F L,N I K Q,P J O Q,P Q S T,P J L O,P A B D],[k A A A,k A A B,k A A K,k A A L,k A A Q,k D A G,k E B M,k E I G,k J R T,k D A F,k G L T,k G E O,k G E R,k B A M,k A R B,k O D K,k O G I,k E F E,k F L R,k Q A A,k A J S,k O D J,k L I K]), ([N O Q S,N E G K,P E F L,P D G K,N L O Q,N I K O],[k A A Q,k F L R,k F R M,k L I E,k I O O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D E G,P G J T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q A R,k Q B F,k D A G,k E E B,k B M L,k E M K,k F A Q,k F I D,k E B M,k E I G,k J R S,k E D O,k E R G,k F G K,k D J D,k D A F,k G S J,k B M K,k G J R,k G L T,k A T G,k I I I,k D J B,k F G E,k D A L,k E A O,k D S I,k E A K,k G Q J,k J R G,k G D S,k G F D,k B R B,k E G I,k E G L,k D J T,k K G R,k K M M,k K G S,k K M Q,k G F J,k Q B G,k L E I,k K A F,k K A O,k F R A,k M T G,k Q B I,k J E M,k O A M,k K F F,k F A L]), ([N D J M,P O Q S,P Q S T,N F G L,P A B D,P I L Q,P D G K,P E K M,P E G L,N K M Q,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k F Q I,k D A G,k F Q B,k A L B,k E I G,k A Q D,k D A F,k J E T,k A L D,k A E K,k A Q B,k F G E,k F I M,k K A K,k J S A,k K A I,k K A O,k B B F,k L I L,k F R G,k F R I,k E F E,k J E I,k D R E,k A K J,k F I I,k I L D,k A K B,k K F G,k O A K,k J E M,k F I Q,k F R A,k L K D,k K G J,k O G Q,k G F B]),
  ([P O Q S,P G J T,P D F G,P A B D,P E G L,N F G L,N Q R S,P Q S T,P D G I,P I L Q,P E K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k D A G,k F M J,k F Q B,k F Q D,k B M L,k B O G,k F I D,k E I G,k D A F,k G D K,k J E T,k B M K,k A E K,k F G E,k D M L,k E G L,k J S A,k G A M,k B B F,k I O I,k E F E,k Q B K,k A J S,k A F L,k G E L,k G E R,k G F R,k D F D,k O G I,k K O E,k O L M,k F R T,k F I Q,k L J T,k L K G,k O D F,k A K E,k G F M,k A K D,k K I G,k G F B,k B Q T]), ([N J M R,P E G L,N F G L,P K O Q,P J L O],[k A A B,k A A K,k A A L,k A A Q,k E I G,k O D J,k O D K,k A E K,k F I M,k L I L,k A J S,k A J T]),
  ([P G J T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q A R,k Q B J,k D A G,k F J E,k B M L,k F I D,k E I G,k A A E,k B E A,k E J E,k E K R,k E R G,k F G K,k F G L,k A E G,k D S J,k E E K,k E E M,k E E O,k E E Q,k D A F,k B M K,k A E K,k G G M,k E G I,k A S F,k A T R,k F G E,k B F E,k E G L,k J S A,k Q B L,k E A F,k A Q D,k B B F,k D R K,k G A G,k A Q B,k E F E,k G A J,k A K J,k D Q I,k I L G,k I L B,k L J B,k L J E,k D A L,k F R M,k I G B,k Q B M,k G E O,k A K B,k K A K,k K A O,k B F M,k F R G,k F I T,k L K E,k L M Q,k O I F,k A K G,k G F I,k A K F]), ([N D J R,P D G I,N I K M,P G O Q,P D G K],[k A A G,k A A O,k A A Q,k L A I,k L A O,k M T Q,k A O E,k F G R]),
  ([P D G I,P A B D,P Q S T,N D J M,P D G K,N O Q S,N I K O,P D E M,N G K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A K B,k D A J,k F M J,k A L B,k F G G,k G A G,k F I D,k E I G,k J S F,k F Q S,k K A M,k A L D,k B L L,k K A O,k D Q J,k E R G,k F G K,k K A K,k D Q I,k B F S,k I O I,k F I T,k F R G,k F R I,k M T G,k Q B Q,k D R E,k F L R,k G F G,k G F I,k I M S,k O I F,k D A Q,k D G F,k K K R,k D B E,k L I M,k F I A,k F I B,k E E G,k O B L,k I I F,k B L B]), ([P L Q S,N G R T,P Q S T],[k A A A,k A A B,k A A O,k F Q D,k O L M,k O L T,k B S D,k B T E]),
  ([N J M Q,P G L Q,N O Q S,N B D G,P G I L,N D J M,N G J M,P J O Q],[k K K T,k D G F,k E G O,k M F I,k M G E,k F S I]), ([P L O Q,P J M Q,P E K M,P A B D,P D F R,N D J M,N K M Q,P K O S,N L O S,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k F Q I,k F Q B,k F I D,k E I G,k J B K,k I S E,k J D G,k O I S,k A E J,k F K B,k F S M,k E F E,k I E T,k O K D,k G J S,k K T I,k L G L,k L G M,k G F I,k E A J,k E A M,k O G T,k J R R,k J R S,k D E K,k E T O,k F B L,k L S Q,k M K M,k I I F,k E R L,k I M A,k E F M,k G B K,k G D I,k E L M,k M E L]),
  ([P D J R,P A B D,N D J M,P K O Q,N O Q S,P D G K,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k D A G,k F Q B,k G A G,k F I D,k E I G,k J S G,k A Q D,k G D T,k J T G,k D L Q,k I O O,k D A F,k D Q J,k A E K,k G F I,k A O I,k A Q B,k D L O,k B M O,k F G E,k D Q I,k J S A,k K A I,k B R F,k F M T,k J B F,k I O I,k B B F,k Q B S,k E F E,k A K J,k Q B R,k E G I,k L G M,k E E K,k J R S,k K A F,k F B O,k E D D,k F B A,k Q B T,k D E O,k O I F,k O I A,k F F B,k F R G,k O J D,k F B E,k G L E,k K S L,k A B M,k Q D A,k F S I,k Q B I,k L I F,k M F E,k E A K,k E A O,k J A A,k K A G,k E L L,k F D K,k M J T,k B E S,k I I F,k B E R,k E R L,k G B K,k I M E,k E F M]), ([P A B D,P D G K,N O Q S,N D J M,P K O Q,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q D B,k D A G,k F Q B,k G A G,k F A Q,k E I G,k A Q D,k G D T,k J T G,k I O O,k L A I,k L A S,k D A F,k A E K,k A O I,k A Q B,k O I S,k F G E,k J S A,k K A I,k F S I,k J B F,k B B F,k E F E,k A K J,k I L E,k Q B R,k A F F,k E G I,k E G J,k E G K,k L G M,k M F I,k M S B,k E E K,k G S M,k E I F,k K A F,k K T A,k J G M,k J I E,k A T T,k L I F,k M K G,k F D A,k E E S,k A Q O,k F E I,k L A O,k A J R,k J L R,k K T L,k D T T,k E J D,k J I J]),
  ([N B D G,N A B D,N K M Q,N D J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k D T D,k D A G,k D S I,k A L B,k J S F,k D A F,k J S D,k E R G,k F G E,k J F E,k K A O,k E B R,k F J G,k J R F]), ([P D G K,P K O Q,N D J M,N O Q S,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k Q D D,k F Q B,k G A G,k D S M,k D Q J,k D Q I,k I O I,k Q D E,k I B D,k J L E,k O I S,k I G J,k F F M,k K E T]),
  ([P G K O,P D E F,P K O Q],[k A A B,k A A J,k A A Q,k B M L,k F I D,k I T D,k M K L,k B M K,k I I F,k E R L]), ([N E F G,N E I L,N G J T,P Q S T,P M Q R,N G J M,P I O Q,P L O Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k F Q B,k E R G,k E R I,k J D G,k J B K,k M G B,k M K G,k E R L,k F D S,k B R G,k I S S,k O I F,k O J D])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N A B D,N G J M,N G J T,P Q S T,N O Q S,N D G K,P K O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k D A G,k F Q B,k G A G,k F I D,k A A S,k D S I,k D S K,k D S M,k D R K,k D A F,k D Q J,k J R R,k Q D G,k J R T,k F G E,k D Q I,k D T M,k K B R,k K B S,k K B T,k F D O,k A M S,k F A B,k F E I,k F F M,k F F Q,k L Q M,k O I S,k Q D I,k D O D,k M S G,k I E A,k B L B,k O A A,k E M G,k M K A,k M K D,k O M J,k F E B]), ([N F I L,N M R T,P Q S T,P G I L,N G J R,N I L Q],[k A A I,k F K F,k F J S,k O M J,k M K A]),
  ([P L Q S,P L O Q,P A B D,P E F J,P D E F,P B D G,P Q S T,N M R T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k Q B S,k O M J,k F Q B,k F I D,k J R R,k G E J,k J D G,k O I S,k E T L,k K S O,k K S R,k L S D,k L S Q,k E L A,k E G A,k G B D]), ([N F J R,N D F L,P A B D,P L O Q],[k A A A,k A A B,k A A J,k A A O,k A A Q,k F Q B,k F I D,k L S Q,k J D G,k O I S,k E G A,k L S D,k G B D,k E L A]),
  ([P L O Q,P A B D,P Q S T,P B D G,N G J T,N K M Q,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A B D,k D A G,k F Q B,k F Q D,k E M K,k A E E,k G D T,k D O E,k D A F,k J D G,k J E T,k O I S,k D K F,k G D Q,k J F Q,k D O D,k F G E,k B R S,k G I I,k I E L,k M S G,k M K L,k M K M,k G Q T,k M J R,k B R R,k A G M,k A I B,k E L L,k E T B,k F R G,k M T G,k G E E,k E K G,k M S T,k E J T,k M K D,k Q D K,k L G J,k E E E,k J R K,k Q D L,k E T R,k K J O,k Q D M,k G B K,k A E O,k E G A,k I F S,k B G A]), ([N I K M,N I Q S,N D G M,P D F I,N G J T,P Q S T,P D E F,N K M Q],[k A A L,k F J G,k F R G,k J R F,k M S T,k E S T,k K J L]),
  ([N J R T,N I K Q,P Q S T,N G J R,P D E I,N D G M,P D F I,N G J T,P D E F,N K M Q,N I J R,P G M R],[k A A G,k O B L,k M R A,k F G I,k Q D Q,k J T R,k M J R,k F D K,k O K G]), ([N K M R,N M R S,N G J T,P D E F,N D G M,P Q S T,N F K Q,P D F I,N D J M,P I O Q],[k A A A,k A A B,k A A G,k A A O,k F L I,k F R J,k D A G,k J T O,k J T S,k D A F,k E T J,k E S E,k F G E,k O K G,k J T M,k B L L,k F K O,k M R S]),
  ([P K O Q,N D J M,P Q S T,P R S T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q D F,k D A G,k G A G,k B M L,k E M K,k F A Q,k F I D,k A Q R,k E I G,k D L Q,k D A F,k D Q J,k J D K,k B M K,k D L O,k F G E,k D Q I,k E O T,k E G L,k B L L,k J B F,k A E G,k J B Q,k D A J,k K A E,k K A F,k F Q S,k Q D J,k G D Q,k J F Q,k M J T,k M K K,k M K L,k G R M,k Q D O,k E Q I,k F L R,k F S I,k B J M,k L I E,k L I F,k B I T,k E E G,k E E S,k K B R,k K B S,k F A B,k F E I,k L Q M,k M K G,k B L B,k E K S,k E R I,k L O F,k G B D,k J T T,k E F Q,k E F T,k L R D,k G E E,k M T A,k Q D R,k G F I,k L A B,k Q D S,k M J R,k M S G,k F J F,k Q D Q,k J R D,k O B R,k E S M,k K T R]), ([N D E F,P G I L,N M Q S,N L S T,P D E G,P M Q R,P F K O,N G M O],[k A A B,k A A J,k A A K,k A A L,k B M L,k E E E,k E E F,k J R S,k B M K,k L I G,k A T Q,k I K D,k E F E,k M M Q,k A J S,k F K K,k L G L]),
  ([P B D F,P D I K,P I K O,P M O Q,P A B D,N A J M,P D F J],[k A A Q,k J G J,k G B K,k K B O,k L S R]), ([P D E F,P E F G,N O Q S,P I K O,N D J O,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A Q,k J T T,k D A G,k G A G,k F I D,k D A F,k I I F,k F G E,k M K O,k B L R,k L O I,k M K G,k E S E,k F K Q,k K G A]),
  ([N G J R,N F I L,N O Q S,N D G I,P R S T,P B F I,N A J M,P A B D,N Q R T,P E K O,P I K Q,P G I O],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k D A G,k F J E,k F Q F,k G A G,k E I G,k M K G,k D A F,k J K G,k M K O,k F K Q,k E M F,k J S A,k M J T,k B B F,k O L B,k E F E,k F K K,k K D I,k J G K,k E G I,k J L Q,k M M D,k M M S,k G F G,k L A O]), ([P A B D,N D J M,N O Q S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k Q B O,k Q D T,k D A G,k F Q F,k G A G,k B M L,k E M K,k E I G,k D R M,k D M A,k E R D,k F F D,k F L J,k F O F,k F R M,k D A F,k D K Q,k J D K,k B M K,k A E K,k D L S,k F G E,k F T S,k A R Q,k B B S,k D B Q,k J S A,k B L L,k B L O,k K A O,k B B F,k J B Q,k E F E,k A K J,k K D T,k K E S,k A K B,k D G K,k G S M,k J A E,k O D M,k L G S,k J G L,k J I A,k J S T,k G E T,k E E K,k E G T,k K A F,k Q E B,k E F M,k K A K,k E R L,k Q E D,k E A J,k L G J,k L G Q,k E J M,k F J Q,k Q E E,k B R G,k G D Q,k O I D,k O I F,k E G I,k E G L,k O K O,k A Q A,k Q E A,k I Q A]),
  ([N D J M,N O Q S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k Q D T,k Q E F,k F Q D,k F Q F,k G A G,k B M L,k A Q R,k E B M,k D R M,k D M A,k E R D,k F F D,k F L J,k F R M,k D S I,k D S K,k D S L,k D S M,k O J I,k D K Q,k D Q J,k J D K,k B M K,k A Q Q,k D L S,k J R T,k K E S,k F T S,k Q D E,k A R Q,k B K F,k D B Q,k D T K,k F E B,k D G K,k I G J,k J A E,k K A G,k D G I,k J L E,k J K Q,k F D K,k G L T,k E B F,k Q E D,k E R G,k E R L,k B F G,k B F L,k J L L,k Q A E,k I T J,k E A D,k O L B,k K D I,k F E G,k G L I,k M M S,k M M Q,k L S J,k O I F,k G G T]), ([N K Q R,P D E L,P D E G,N O Q S,P Q S T,P R S T,P G I L,N G M Q,N G J Q,P F G K,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k O R M,k Q B J,k Q E G,k F Q D,k F Q F,k B D R,k F D O,k G A G,k F A Q,k E I G,k D L O,k D R K,k F F G,k F S A,k O L B,k M G Q,k I Q K,k A F L,k F L K,k F R Q,k B B O,k D B K,k F E G,k B F L,k M F G,k B D E,k M L T,k B Q F,k I J F,k O T T,k O F B,k D A B])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N L S T,P K Q R,P G I L,P F G K,P R S T,P B D G,P D G M,P Q S T,N J M Q,N G J Q,N E I L],[k A A B,k A A G,k A A J,k D O T,k Q A R,k F E G,k E M K,k F E D,k M L T,k M F O,k M G A,k B Q J,k I A I,k J K T,k O G E,k O F B,k M M L,k I F O,k L T A,k E A D,k G I D]), ([N G M R,P D E I,N J M O,P G I L,P D E G,N O Q S,N D M O,P K Q R,P G I O],[k A A A,k A A B,k A A J,k A A L,k A A Q,k D A G,k F A Q,k J R T,k M K T,k D A F,k F E I,k B L K,k B A S,k K E D,k M K Q,k M F I,k Q A A,k I J F,k O D J]),
  ([N A B D,P G I L,P Q S T,P B D G,N O Q S,P G I O,P F G K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q A G,k Q E G,k F Q F,k B D R,k G A G,k E M K,k F A Q,k A E G,k D S K,k D S M,k D T J,k E B M,k D R K,k D Q J,k I Q K,k A O G,k J R G,k J R T,k A F L,k D Q I,k I D J,k G L Q,k I B M,k K I D,k F O A,k D J B,k I A Q,k Q E I,k Q E J,k Q E K,k M R Q,k I B Q,k K R E,k E D J,k O K E,k A D M,k D E S,k I B D,k G O D,k M F G,k Q D J,k F R M]), ([N E F G,P B D G,P Q S T,N O Q S,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k Q B O,k Q E G,k E R G,k E R I,k G A G,k B M L,k E M K,k A Q T,k D Q J,k I Q K,k B M K,k D Q I,k E R L,k I S S,k Q E L,k G D L,k Q D O,k M F I,k F S I]),
  ([P G J M,P E F G,P B D G],[k A A B,k A A J,k A A K,k E M K,k F I D,k G D L,k I I B,k D S I]), ([N A B D,P B D G,P D J M,P Q S T,P K Q R,P E F G,N G J T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q E O,k D A G,k G A G,k D S I,k D T J,k E B M,k D A F,k I Q K,k I I J,k A F L,k F G E,k I D J,k M F G,k K G T,k F R M,k F I T,k Q D J,k M I S,k I B D,k I B I,k G L S,k F I K,k O K G]),
  ([P B D G,N O Q S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k Q B O,k Q E G,k Q E M,k D A G,k G A G,k E B M,k E I G,k D R K,k Q E O,k D A F,k D Q J,k I Q K,k F G E,k D Q I,k M F G,k G L Q,k F R M,k F R Q,k M G D,k D L O,k Q E Q,k G D T,k G E O,k A Q I,k M I S,k E O G]), ([N J M R,P K O Q,N O Q S,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k F Q B,k M I L,k M I S,k O D J,k O I S,k F I T,k F S I,k K E F,k M F E,k E K R]),
  ([N G J M,N B D G,P Q S T,P D J M,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k D A G,k G A G,k E B M,k E I G,k D A F,k D Q J,k I Q K,k J D K,k F G E,k D Q I,k M F G,k G L Q,k F R M,k M F T,k Q E S,k G E O,k G L S,k A B E,k D S I,k D T D,k A L B,k J S F,k J S D,k E A G,k E R G,k J F E,k E B R,k J R F,k F J F,k F J Q,k I G E,k O K G]), ([N A B D,P G J M,N B D G],[k A A B,k A A G,k A A J,k A A K,k A A L,k D T D,k F I D,k D S I,k J S F,k I I B,k E R G]),
  ([N J K O,P G I L,N O Q S,N J M R,P D E G],[k A A A,k A A B,k A A J,k A A L,k A A Q,k F Q B,k M F E,k K E B,k F S I,k F D A,k O I S,k M I F,k D E S]), ([N E F G,P A B D,N O Q S,N J M R,P G J M,N D M O],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k A S J,k E R G,k B M L,k E M K,k E R K,k F A Q,k E I G,k A S I,k B M K,k G D L,k B E K,k E E K,k E R L,k E G L,k B E J,k J T J,k K I D,k Q F B,k A J F,k F M T,k O D J,k G E S,k F F D,k F O F,k K G K,k E F M,k G B I,k G B S,k K A T,k L T E]),
  ([P G I L,N O Q S,N Q R T,P D E M,N F I L,P B D M,P A B D,P D G K,N G J Q,N J M R,P Q S T,N J M T,P J O Q,P J O R],[k A A B,k A A J,k A A K,k A A L,k A A Q,k F A Q,k E I G,k A E K,k J S A,k B B F,k E F E,k A J S,k L G M,k E E K,k Q F B,k D F E,k D F I,k O D J,k O G E,k D E S,k E R D,k O T M,k A Q E,k G G A,k L B D,k L D E,k O T O]), ([N O Q S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k O R M,k Q B O,k Q E G,k Q E R,k D A G,k F J E,k G A G,k B M L,k F I D,k E B M,k E I G,k D R K,k Q E T,k D A F,k D Q J,k B M K,k A D F,k A E K,k A F L,k J K K,k B Q J,k Q F A,k F G E,k D Q I,k E G L,k G M F,k J S A,k I L G,k G E O,k G F R,k B B F,k Q F D,k E F E,k I D S,k I I B,k L J A,k A J S,k A E B,k E E E,k E E G,k F M T,k F O A,k E F M,k L G L,k L J B,k G E S,k K O A,k Q F E,k E G I,k F G K,k K G R,k D A L,k F R M,k O D K,k O D J,k F L R,k L I K]),
  ([P K O Q,P I L Q,N J M R,N Q R S,P A B D,N G J T,P D F I,P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k I S G,k J D T,k J E E,k J E I,k M T D,k O L R,k E I G,k B M O,k B R Q,k F G G,k K E G,k M Q M,k B Q L,k B B R,k M R L,k D F D,k F O B,k E F I,k D A I,k F J F,k G E R,k D I D,k M T J,k M T K,k A K B,k F M B,k E S R,k L K A,k J R F,k E E G]), ([P E F L,P F L Q,P A B D,P O Q S,P Q S T,N G J M,N K O Q,N J M Q],[k A A B,k A A K,k A A L,k L K L,k L K A,k E I G,k A E J,k A E K,k J K L,k J S A,k A K B,k B B F,k G E L,k G E R,k E F E,k F M L,k O G I,k A K O,k G T J,k L K F,k J J R,k A K D])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N J M T,N G J M,N J M R,N Q R S,P D E I,P K Q S,P Q S T],[k A A A,k A A B,k A A G,k A A L,k A A O,k O G E,k D A G,k K K I,k D A F,k F E K,k F G E,k M I K,k B L L,k F I A,k B K T,k O B G]), ([P E F I,N M O Q,P R S T,N G J O,N G J T,N I K R,N K M Q,P D E F,N D J M],[k A A G,k A A L,k A A O,k K A A,k F G J,k J R F,k F K L,k B L L,k F J G,k F J R,k M R R,k M F M,k O K B]),
  ([N M O Q,N D J O,P R S T,P D F I,N G J T,N D J M,N F I R,N I M S,N G J O,N I K R,N K M Q,P D E F],[k A A O,k Q F K,k E S G,k E S Q,k E T A,k K A L,k K G O,k F R A,k O B Q,k M S E]), ([N G J M,P D F I,P Q S T,P R S T,P A B D,N J M R,P E F G,P I L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k O R M,k Q B O,k Q F F,k B Q A,k F I G,k F M Q,k F M R,k D A G,k E B M,k E I G,k J S D,k M I L,k M I S,k A A E,k B O S,k O M R,k D R G,k D A F,k A B F,k Q F G,k D A A,k D I F,k D L G,k F G E,k E Q D,k B O O,k B L L,k M F T,k M I G,k F O B,k B K T,k M R T,k D D E,k F R T,k G F D,k M T J,k F G R,k M I O,k F M B,k Q F I,k A S R,k A T B,k E E G,k E E M,k E E S,k I I D,k I I J,k K M F,k J R G,k B L A,k F I K,k B G M,k Q F J,k G E R,k K K M,k K R J,k F E K,k M I K,k F A M,k O B J,k G F B,k Q F L,k D G K,k G T J,k K E M,k K F B,k M F G,k J J S,k E I R,k E S R,k F J J,k J K I]),
  ([P M O Q,P I L Q,N Q R S,P E F L,P J K O,N J M T,P Q S T,P D G I,P G I O,P B D M,P A B D,P O Q S],[k A A A,k A A B,k A A G,k A A K,k A A L,k G T J,k O G I,k O O B,k D A G,k E I G,k G G A,k D A F,k A E K,k J J R,k L D A,k F G E,k K L D,k K L L,k K G R,k B B L,k F I A,k E F L,k O B S,k A K D,k O G A,k L K F,k M T R,k F M B]), ([N D J O,P I L Q,P J K O,N J M T,N Q R S,P Q S T,P E F L,P D G I,P G I O,P D J M,P A B D,N I O S,N J O Q,P D I O],[k A A A,k A A B,k A A G,k A A K,k E I J,k K L L,k A Q K,k D A G,k A E K,k F I A,k D B A,k D A F,k K L D,k D B D,k F G E,k B B L,k Q B A,k K G R,k E F L,k L D A,k A K D,k O B S,k L K F,k O G A,k F M B,k M T R]),
  ([P K Q S,N J O R,P I L Q,P D F I,N Q R S,P A B D,P B D M,P E F L,N K M O,P Q S T,N J M T],[k A A A,k A A B,k A A K,k A A L,k O K A,k O G E,k F J E,k E I G,k G F Q,k A E K,k K I J,k J S A,k M T L,k B B F,k F M B,k E F E,k L J S,k A J S]), ([N G I L,N J M R,P Q S T,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k Q B O,k Q F F,k D A G,k F J E,k F Q B,k B E A,k E D O,k E J E,k E K R,k E R G,k F G L,k E M K,k F I D,k E I G,k A A E,k D R T,k M T D,k D A F,k J E T,k B D T,k G B D,k D R S,k F G E,k D M L,k E F Q,k G A M,k Q F G,k Q F M,k E Q D,k B Q J,k G D L,k G Q E,k I I B,k J K R,k K A J,k O G I,k E G I,k E G S,k D E L,k E E G,k G F R,k K O D,k K O E,k D A S,k F R T,k F G R,k A O D,k I M T,k Q F O,k Q F Q,k A F O,k G E T,k G G F,k Q F R,k L F G,k E Q F,k D D I,k O D F,k F I A,k G F M,k K M D]),
  ([P K M T,N J M T],[k A A J,k A A O,k D F D,k M Q M]), ([P D F G,N D M R,N J M T,P Q S T,N O R S,N E F G,P J K O,P F G O,N D M O,P G Q R],[k A A A,k A A B,k L B L,k L B M,k F Q F,k E S B,k M O A,k M R I,k E R L,k O G A,k K I I,k F O G]),
  ([P K Q S,P J O R,P J K O,P Q S T,N J O Q,P A B D,P D F M,P F J M,N J M T,N O R S,N E F G,P F G O,N D M O,P G Q R,P B D M,N K M R],[k A A B,k A A G,k O K G,k G G A,k Q G A,k E A S,k E F M,k G K I,k G B I,k G D A,k E L L,k E L Q,k L T D,k M E E,k O K S]), ([N I L Q,N J M T,P Q S T,P A B D,P R S T,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k Q F T,k O R J,k Q B O,k Q F F,k Q F S,k F Q D,k F Q E,k B M L,k E M K,k F A Q,k F I D,k A Q R,k E I G,k F S Q,k M T D,k O G I,k O L R,k O L M,k O L O,k B M K,k A E K,k E Q D,k E Q J,k F K F,k J S A,k B B F,k E F E,k A J S,k L G L,k L G M,k E E E,k E E K,k J R R,k J R S,k E T R,k F B O,k F B R,k L R R,k M I E,k M I R,k B T J,k D E S,k G D L,k I I B,k I J D,k J T J,k K A E,k E G L,k E R S,k O D G,k A F L,k G F M,k K I D,k M J G,k G E T,k O G J,k K L M,k Q G B,k B S S,k F B E,k B S R,k K G F,k E S B,k F O G,k K L G,k E F M,k G B I,k G B S,k E L L,k L T D]),
  ([N J M T,N J M R,P Q S T,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k Q F T,k Q B O,k Q F F,k Q F S,k Q G D,k F Q B,k F Q F,k B M L,k E E A,k E K B,k E M K,k F A Q,k F I D,k E B M,k E I G,k A A E,k B Q I,k O G I,k O L R,k M F O,k J E T,k B M K,k A E K,k M G I,k E Q D,k D M L,k J S A,k A D R,k A O L,k B E O,k J L O,k G A M,k B B F,k A D Q,k A O K,k I L M,k D I F,k E F E,k A D G,k J J R,k L L B,k M G A,k A J S,k G M J,k G T J,k E E K,k A T K,k M G O,k G J Q,k I J D,k J T J,k K O F,k B G G,k B T T,k I K B,k D E L,k F O B,k G B R,k O E R,k O D F,k O J S,k G F D,k E F M,k M L T,k F O J,k F K K,k K M L,k L G L,k E R L,k E A J,k I I B]), ([N J M R,P A B D,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k Q B O,k Q F F,k Q F S,k Q G E,k F Q B,k F Q D,k B M L,k E M K,k F I D,k E I G,k A A E,k B Q J,k J E T,k B M K,k A E K,k G E R,k B M M,k F M Q,k K A I,k D Q S,k O M R,k L G M,k M S T,k D I F,k E E K,k M G A,k J R S,k K A F,k F S O,k F B J,k M I R,k F B O,k O L M,k O M G,k B S D,k O R L,k B S B,k B T L,k D G K,k K F I,k M F I,k E B I,k E G Q,k F J T,k G L D,k G E F,k J F Q,k L G J,k G R B,k E E E,k E T B,k J R K,k I I R,k E T M,k L O M,k L R R,k K D O,k E L D,k E G B,k G B D]),
  ([N I L Q,N K M R,P O Q S,N F K O,N G J T,P R S T,N D J M,N B D F,N J M O,N L O Q,P E F G,N G J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k E I I,k F Q J,k F G L,k A A E,k A E K,k M F I,k F S O,k K A I,k F J T,k L G L,k E E E,k J R R,k J T T,k E T M,k K F E,k E G B,k L R B,k L S B,k M T A,k K A D,k O J G,k E T G]), ([N E F I,N K M S,P O Q S,N D J M,P D F I,N F I O],[k A A A,k A A B,k E S R,k D A G,k O A M,k D A F,k K A L,k E S E])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N F I K,N I K O,P Q S T,N G J T,P O Q S,N K M Q],[k A A G,k F J J,k F J G,k F G G,k O L R,k M R L]), ([P M O Q,N B D F,P Q S T,N D J M,P R S T,N G J M,P J M R,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q E G,k D A G,k F Q B,k B M L,k E I G,k J S B,k K A K,k J F D,k J E M,k M T D,k O M T,k O O B,k O O F,k D A F,k J E T,k B M K,k A E J,k K F A,k M S F,k M S G,k M S I,k F G E,k F I M,k B F E,k E R L,k I F G,k M F G,k E F T,k L I Q,k Q G J,k K F D,k E E M,k Q G G,k K E O,k L Q D,k E F Q,k K A L,k K F B,k M T O,k Q G I,k F M B,k J R F,k L J M,k E E G]),
  ([N K M R,P F L Q,P K M O,P J M R,P R S T,P E F L,P A B D,N I K M,P K Q R],[k A A B,k A A I,k A A K,k A A L,k D L A,k F R J,k D L E,k E I G,k F F L,k I S D,k O G R,k L K J,k B B G,k G F B,k B B F,k K G J,k E F E]), ([N K M Q,P K M R,P A B D,P J M Q,P Q S T,P E F L,P F L Q,N I K M],[k A A A,k A A B,k A A K,k A A L,k L K J,k F R G,k F Q I,k E I G,k I S B,k O I F,k D E E,k G F I,k B B I,k K T I,k B B F,k E F E]),
  ([P K M Q,P A B D,P M Q R],[k A A B,k A A J,k A A O,k B M L,k E M K,k I O I,k M K K,k B M K,k G D Q,k E G L]), ([P F L Q,P E F L,P Q S T,P A B D,N I K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k Q F F,k Q G F,k F Q B,k F I D,k E I G,k J R R,k A A E,k J E T,k G E O,k A E D,k E E D,k D M L,k E F M,k I R A,k G A M,k Q G K,k Q G O,k F R A,k D B T,k D K R,k F R T,k Q F I,k Q G L,k Q G M]),
  ([N D J O,P K M O,P A B D,P J K O,P R S T,P I L Q,P L Q R,P D F I,P F I K],[k A A B,k A A I,k A A J,k A A O,k K G M,k B M L,k E M K,k B R Q,k K G S,k M T R,k B M K,k J E A,k E G L,k G A J,k G D Q,k M K J]), ([P E F L,N I K M,P A B D,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k Q B O,k Q F F,k Q G F,k Q G Q,k F Q B,k B M L,k E M K,k F I D,k E I G,k J R R,k A A E,k D R T,k F M D,k J E T,k B M K,k A E K,k G E O,k A E D,k E E D,k E E E,k D R S,k D M L,k E F M,k E G B,k I R A,k G A M,k B M M,k Q G K,k Q G O,k K A I,k E Q M,k F R A,k F J G,k L G L,k D E K,k M S E,k A M D,k O M G,k F K F,k M T O,k Q G R,k A F O,k G E T,k G G F,k D G Q,k M J E,k G A J,k G D M,k A S E,k E G L,k L D J]),
  ([N D J O,P I L Q,P F I M,N E F I,P Q S T,N G M Q,P D E F,P A B D,P K M O,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k Q B O,k A S I,k B M L,k E M K,k F I D,k B R Q,k K G S,k A A E,k F O R,k M S E,k E E K,k B M K,k B R O,k Q G O,k E G L,k K G G,k E Q A,k G D Q,k G E D,k J F Q,k L J L,k M K J,k G Q S,k E E S,k G A J,k E T B,k K J I,k M T E,k K G B,k F E K,k L O S,k E L A,k E R L,k G B D,k K G L,k K F T,k L Q A,k L R G,k E F Q,k E S T,k K G O,k O B O]), ([P I L Q,P K M O,P Q S T,P R S T,P A B D,N I K M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q G F,k Q G S,k F A Q,k F I D,k E I G,k M F F,k J D K,k A A E,k E E G,k D E L,k D M O,k G A M,k Q G O,k D B T,k F J G,k F R G,k D B S,k J R F,k M S T,k A S I,k E S O,k E E K,k Q G T,k I J D,k G E T,k G F B,k O G Q,k O G R,k M G A,k F R J,k E R G,k M J E,k I I D]),
  ([P D J O,P G L Q,N I K M,P A B D,P J M R,P R S T,P L Q R],[k A A B,k A A I,k A A J,k A A L,k A A O,k B M L,k E M K,k E I G,k B M K,k A F O,k G E T,k G F B,k D G Q,k M J G,k O G R,k G A J,k G D M,k F R J,k G G D,k E G L,k L D J]), ([P K M O,N I K M,P R S T,P A B D,P Q S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R J,k Q B O,k Q G F,k Q G S,k Q I A,k B M L,k E M K,k F A Q,k E B M,k E I G,k J D K,k M S E,k E E G,k F G L,k F S Q,k B M K,k A B F,k A E J,k F S E,k O M G,k A B I,k M F D,k E T R,k G O T,k L G M,k E E K,k J R S,k F B O,k Q I B,k K G E,k K G S,k M J G,k E G L,k G D Q,k J F Q,k M K J,k G A J,k G R O,k G T F,k M T E,k L O S,k J J D,k L R I,k E R L,k K F O]),
  ([N G L Q,N D F L,P A B D,N F G L],[k A A B,k A A J,k B G D,k E L D,k F I D,k B G B,k G B D,k E G B]), ([P F G K,N E G K,P O Q S,P Q S T,P A B D,N D J M,N J M O,N F J M],[k A A G,k A A O,k E L M,k L O L,k K A K,k F A S,k E F M,k O L R,k G B M,k M D M]),
  ([N I K M,P A B D,P R S T,P Q S T],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k Q B O,k Q F F,k Q G F,k Q G S,k Q I D,k B M L,k E E A,k F I D,k E I G,k E E G,k F J F,k F R A,k B M K,k G E O,k J R F,k J E M,k O O B,k A S I,k G S F,k M S G,k E E K,k F R J,k K A F,k J A L,k Q I F,k E L A,k G B D,k Q G K]), ([N J R T,P G M R,N K M R,P Q S T,P D F K,N D J O,N E F K,N G J R,P O Q S],[k M R A,k O I I,k O K G,k K L J,k E T J])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N I L Q,N D J O,N E F K,P F K O,P D F K,P A B D,N K M R,P Q S T,N G J R,P O Q S,N G J T,P G M O,N F G M,P F L Q,N K M O,N Q R S],[k A A A,k A A B,k A A L,k F S O,k F Q D,k F Q E,k E I G,k L R B,k O I Q,k D K J,k Q I I,k M S Q,k G F I,k L A A,k L A B,k O K S,k E T J]), ([P E F I,P G M O,P Q S T,P D F K,N G J T,N K M O,P A B D,N I M Q,N M O Q,N D G I,P B E F,P D E F,N D J M],[k F L E,k E M I,k J K D,k K A A,k K A D,k G E D,k F K L,k F K M,k M R R,k M S T,k O K A,k K J M,k E T J]),
  ([N D J O,P F I L,N E F K,P F K O,P D F K,P A B D,N K M R,P Q S T,P O Q S,N G J T,P G M O,N F G M,P F L Q,N K M O,N Q R S,P E F G,P D E F],[k A A B,k A A J,k M T D,k K F T,k F I D,k L Q D,k I I F,k Q I J]), ([P D E F,N K M O,P A B D,N D J Q,P Q S T,P O Q S,N G J T,N Q R S,N B D F,N D J M,P I K M,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D K S,k F L E,k D A G,k F Q D,k E F M,k B M L,k F I D,k E I G,k J R R,k D K R,k F T S,k K A D,k D A F,k A I M,k J S B,k K A K,k B M K,k E T G,k F G E,k J R S,k B F E,k E R L,k B L L,k K A O,k M R L,k E F T,k E I Q,k I I D,k I I F,k J T T,k O L M,k M J R,k M K F,k F I R,k E T R,k F B O,k Q I K,k E S E,k K A L,k E F Q,k B D T,k Q I L,k A R K,k G E T,k M G I,k M J G,k F S O]),
  ([P D J O,N F I L,P Q S T,P A B D,P E F L,N E G K,N G J M,P R S T,N F I K,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k O R J,k Q F F,k Q G F,k Q G S,k F Q G,k D A G,k F Q B,k F Q D,k F Q F,k B M L,k E M K,k A R A,k E I G,k A A E,k D R T,k D E R,k D A F,k J E T,k B M K,k A R Q,k I Q R,k A F O,k G E O,k G E T,k G F B,k D R S,k F G E,k D M L,k D G Q,k O G M,k G G F,k K A O,k G A M,k F T Q,k O I Q,k F J R,k A S E,k F M B,k M J A,k L J I,k Q F I,k G D M,k O G Q,k E G I,k E G L,k A Q A,k L D K,k L D L,k O L B,k M M Q,k F K K]), ([P F L Q,P E F L,P M Q R,P A B D,N D J O,P D E G,P O Q S,P Q S T,N M O Q,N F I K,N G J T,P D E M,N E G K],[k A A A,k A A B,k A A G,k A A J,k A A L,k Q G O,k L K O,k M T D,k L J I,k D A G,k B M L,k E I G,k L K J,k A K S,k L J M,k M S L,k D A F,k B M K,k A K K,k A K D,k A J L,k F J Q,k F G E,k L K F,k M G M,k G T E,k O I I,k K G G,k J J D,k G F I,k L J K,k E G L,k L A M,k A Q A]),
  ([N B D G,P I L Q,P Q S T,P O Q S,N G J O,P G K O,N F I L,P L Q R,N O R S,P A B D,N D G I],[k O O I,k E G I,k Q B O,k M G I,k M K D,k O I I,k B R G]), ([N K M O,N B D F,P Q S T,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q F F,k Q G F,k Q I G,k F Q G,k D A G,k F Q B,k F Q D,k E F M,k B M L,k E M K,k F A Q,k F I D,k E I G,k A A E,k M T D,k D A F,k J E T,k J S B,k B M K,k I L Q,k A E K,k G E O,k F G E,k D M L,k B F E,k J S A,k K A I,k K A K,k Q G K,k K A O,k M G S,k M R L,k G A M,k B B F,k E Q M,k E Q T,k D K R,k O L M,k D I E,k E F E,k F I I,k G F D,k A K J,k Q I M,k A K B,k E E E,k E E G,k L G S,k L G L,k L G Q,k E E K,k F K F,k F J J,k K A F,k Q I O,k K G E,k Q I Q,k B K E,k F M B,k F L L,k O I Q,k J E O,k Q I R,k G D Q,k M J S,k M J T,k F J Q,k O K S,k G S Q,k M S Q,k J G K,k E O F]),
  ([N B D F,P A B D,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k O R J,k Q B O,k Q G F,k Q I G,k Q I S,k D A G,k F Q F,k E F M,k B M L,k E M K,k F I D,k A A E,k J D K,k M S E,k D A F,k I L T,k B M K,k I L Q,k D M O,k O M G,k F G E,k E D Q,k E R L,k G A M,k I M M,k I R L,k J B A,k M F M,k E E K,k G A J,k B Q S,k G D M,k I I D,k J I R,k I J O,k E G I,k E G L,k E E E,k G M K,k A Q D,k L G J,k L D L,k F K F,k M F O,k M G A,k O G L,k O G Q,k F B E,k M M Q,k L D K,k F K K,k O L B]), ([P K M O,P J M Q,P M Q R,P I K M,P A B D,P B D F,P D G K],[k A A A,k A A B,k A A O,k D A G,k F J E,k K F M,k D A F,k G B G,k G D D,k E L G,k L T K,k L O T,k J T B,k G B J]),
  ([P G J O,P I L S,P M Q R,P A B D,P B D F,P J M Q,P Q S T],[k A A B,k A A G,k A A J,k A A L,k O R E,k Q G O,k D I F,k B M L,k E K B,k E M K,k F I D,k E I G,k O G Q,k B M K,k A G S,k A O L,k G D M,k G B D,k E R B,k F R G,k A G R,k A O K,k E G L,k E K R,k A F M,k G E T,k A Q A,k Q J A,k M M Q,k D G Q,k L D L,k F T Q,k G G D]), ([N F I L,N D F M,P D G K,P Q S T,P G M O,P A B D,P B D F,P M Q R,P O Q S,P I L Q,P J M Q,N K O S,N D J M,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k Q J A,k F J E,k B D S,k F I D,k A E D,k A Q D,k B R M,k G B G,k G B D,k J R R,k A L R,k E L K,k E K R,k A S S,k Q J B,k E E M,k M G I,k J T K,k G T E,k J A O,k J J B,k K B B,k G B M,k M D O,k M E B,k O K A,k K I Q,k F B E]),
  ([P J O Q,N D F M,P D G K,N E G K,N K M O,P Q S T,P G M O,P A B D,P B D F,P M Q R,P G K O,P O Q S],[k A A O,k G T E,k J A O,k A Q D,k J J B,k K B B,k A L R,k G B M,k M D O,k M E B,k O K A,k K I Q,k F B E]), ([P I L Q,P D G K,P I K M,P A B D,P B D F,P M Q R,P Q S T,P G K O,P O Q S,N K O S,N D J M,P F G O,N G J M],[k A A B,k A A G,k A A J,k A A K,k A A O,k K F G,k G B F,k F A Q,k A E D,k J E M,k E K R,k J R A,k M G A,k M G O,k A S I,k Q J A,k B G G,k E E K,k F E R,k G B R,k A J F,k K A F,k Q J D,k Q J E,k L Q I,k M G I,k G B J,k K F L,k J S T,k G D D,k L T K]),
  ([P J M Q,P M O R,P A B D,P B D F,N M O Q,P Q S T,N K M S,N E G K,P K Q R,P G K O,P O Q S,P D G K,N K M Q],[k A A B,k A A L,k G E A,k D E Q,k J S G,k A E M,k O S K,k E J I,k E L L,k G B K,k G B M,k L S E,k L S F,k F B E,k D L I,k O K S,k G S T,k M D S,k J G J,k E M D]), ([N K M O,P D G K,P B D F,P Q S T,P G K O,N G J M,P A B D,P L Q R,N D J M,N K M S,P K Q R,P O Q S,N K M Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k G E A,k K F G,k F Q G,k F Q D,k A E B,k J S G,k A E M,k J E M,k O I Q,k E J I,k J K E,k A S I,k E E K,k J R S,k K A F,k Q J G,k K K S,k F B E,k O K A,k D I B,k D F B,k O S M,k B J I,k E L L,k G B K,k L S E,k O K S,k G S Q,k M D S,k J G J,k E M D])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D G K,P J M R,P Q S T,P I K M,P A B D,P B D F,P G K O,P O Q S,N Q R S,N L Q S,N K O S,P F G O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k D O F,k G B F,k I T R,k D A G,k A E D,k E I G,k J S G,k A Q D,k D O I,k E K Q,k D A F,k J R A,k G E O,k E L A,k D M L,k M G S,k A S I,k A O I,k G A M,k E E K,k Q J F,k K A F,k D B J,k F S O,k O B B,k F R T,k Q J I,k K F M,k L O S,k Q J A,k G D D,k G D F,k G B J,k K K S,k L T F,k E L O,k F B E,k M E I,k O K G]), ([P F J K,P J O R,P Q S T,P A F J,P J K O,P K Q R],[k A A L,k B J F,k G R E,k G R F,k G R Q,k E Q F,k O K S]),
  ([N J M Q,P A B D,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q F F,k Q G F,k Q I G,k Q I T,k D A G,k F Q D,k B M L,k E M K,k F A Q,k F I D,k E I G,k A A E,k D R T,k M T D,k A B A,k A E D,k D A F,k B M K,k G B D,k A E K,k G E O,k D R S,k F G E,k E K R,k E L A,k E L F,k J R A,k J S A,k M R L,k B F K,k A S I,k B B F,k O L M,k O L R,k E E K,k E F E,k E Q D,k I J F,k J R S,k K A F,k K K O,k M G A,k F B O,k F A S,k F F F,k F S O,k I T F,k Q J J,k E G L,k G D M,k J F Q,k M F M,k M J G,k O I Q,k Q J K,k E J Q,k E L L,k G G Q,k G B K,k L O L,k L Q E,k L S E,k L S G,k D G K,k E M T,k E O F,k O K S,k J G K,k G S Q]), ([P K Q S,N M O Q,P A B D,P B D G,N F J T,P F G M,P J M Q,P Q S T,N K M O,N K M S],[k O K A,k D L I,k M D O,k G S T,k E O F,k J G K]),
  ([P A B D,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q F F,k Q G F,k Q I G,k Q I T,k Q J L,k D A G,k F J E,k F Q B,k F Q D,k B M L,k E M K,k F I D,k E I G,k A A E,k D R T,k M T D,k A E D,k D A F,k G B G,k J E T,k B M K,k G B D,k A E K,k G E M,k D R S,k F G E,k E L G,k D M L,k E L A,k E L F,k J R A,k J S A,k M R L,k B I E,k G A M,k B F K,k A S I,k B B F,k O L M,k O L R,k B I D,k E E K,k E F E,k K A F,k F A S,k I T F,k Q J J,k E G L,k G D M,k G D R,k J F Q,k M F M,k M O E,k G R L,k B J B,k L O L,k E L L,k J E M,k G B J,k G B K,k G B M,k M E B,k Q J M,k E M T,k L Q G,k L S F,k G T E,k F F F,k J J B,k K I O]), ([P F G M,P A F J,P G M O,P Q S T,P E K Q,P I L Q,P I L S,P E L Q,P B D F,P B D G,P R S T,N G J Q,P B D O,N D J M],[k A A G,k A A I,k A A K,k A A Q,k B G J,k G T R,k Q E R,k Q J O,k I T J,k A A E,k E A S,k E K R,k I T R,k D S L,k D S M,k D M O,k M L T,k K J Q,k G A M,k D K A,k G R R,k Q A K,k D J T,k K I L,k M M D,k D K B,k G K E,k Q A L,k L S I,k M G I,k K J J,k I G Q,k J M L]),
  ([P D F J,P E K Q,P Q S T,P B D F,P I K Q,P B D G,P G M O,P J M Q,P F K M,P I L Q,P I L S,P E L Q,P R S T,P B D O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q E R,k Q J O,k D A G,k B M L,k F A Q,k F I D,k A E D,k A E G,k E B M,k J S E,k A A E,k I D Q,k J E D,k M T D,k D S L,k D S M,k D A F,k B M K,k A B T,k B I T,k K O F,k D G L,k D M O,k F F K,k F G E,k G A M,k B L L,k G L Q,k K A D,k Q J Q,k E B S,k B F G,k J S O,k E R L,k G T L,k G T M,k J F M,k M G G,k M K F,k G I Q,k G J A,k G T E,k J L D,k J M J,k J M L,k A E A,k E B B,k L Q B,k K J J,k E L G,k M S T,k J I D,k F K M]), ([N K Q R,P B D F,P Q S T,P I L Q,P R S T,P J M Q,N K M Q,N K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k O R M,k Q B O,k Q F F,k Q J O,k D A G,k F Q D,k F Q F,k E M K,k F A Q,k A Q R,k E B M,k E K M,k F F G,k F L M,k F S A,k F T T,k M T D,k D S J,k D S K,k D S L,k D S M,k D A F,k O L B,k A Q Q,k A I K,k B B O,k B D A,k B D B,k B K G,k D I F,k G L Q,k J R T,k K J Q,k F G E,k D T K,k D I E,k K E S,k Q D E,k F E G,k A G B,k I J L,k J E M,k M G M,k Q J R,k A L E,k K A T,k E K R,k J S M,k J A O,k M L T,k Q A K,k M G G,k M M D,k Q A L,k D K D]),
  ([P G J O,P K Q R,P I L Q,P M Q R,N K Q S,P R S T,P J M R,P D E F,P D E G],[k A A B,k A A G,k A A J,k B M L,k F A Q,k F I D,k B M K,k I J J,k K F L,k I I D,k D G Q,k E R G,k E R L,k Q A Q]), ([N I K M,N K M O,P I L Q,P D E L,N K O Q,N G J T,P B D K,P O Q S,P Q S T,P J M Q,N Q R S],[k A A A,k A A B,k A A L,k A A O,k F R A,k F Q B,k E B M,k J E M,k O M O,k O O B,k J E T,k G L Q,k M S G,k K E T,k M T O,k B D G,k F F R]),
  ([P J O Q,P I K M,P Q S T,P I L Q,P R S T,P J M Q,N K M Q,N K O Q,P I K Q,P G M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k O R M,k Q B O,k Q F F,k Q J O,k F Q K,k D A G,k E B M,k J E Q,k F T T,k G T E,k I G Q,k J A O,k J D E,k J E D,k O I I,k A A S,k D S I,k D S L,k D E F,k D A F,k G L Q,k B O K,k B R G,k J R R,k B J M,k F G E,k Q D E,k A E A,k A I G,k D T M,k B I T,k B L L,k M F M,k M J T,k J M L,k M K F,k F L E,k F F F,k Q J S,k J L J,k K J J,k D S S,k E B S,k M S T,k J T S,k F K M,k E S E,k J I F]), ([N K M O,N K Q S,P R S T,P J M Q,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q F F,k Q J O,k D A G,k F Q B,k F Q F,k B M L,k F A Q,k F I D,k A Q R,k E B M,k A A E,k D L R,k A A S,k D S I,k D S J,k D S K,k D S M,k D A F,k J E T,k D K K,k B M K,k A Q Q,k D L T,k J R R,k I J E,k J R T,k F G E,k D M L,k D T K,k D K O,k D T M,k F E B,k G A M,k Q K A,k D I F,k G L Q,k K A F,k K A G,k Q D E,k E D D,k F B E,k F D I,k F D K,k M F G,k J E M,k M G M,k Q K B,k M G G,k I D T,k J I O,k Q J T,k E R L,k G J L,k Q J S,k J O M,k A E O]),
  ([P K M Q,P D E F,P M Q R],[k A A B,k A A J,k A A O,k B M L,k F I D,k I S S,k M K K,k B M K,k I I F,k E R L]), ([P G J R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k Q B O,k Q F F,k Q J O,k F Q F,k B M L,k B O B,k E E A,k E M K,k F A Q,k F I D,k B R E,k B R G,k A A S,k D S I,k D S J,k D S K,k B M K,k Q B S,k O I I,k I I F,k J R S,k L D G,k J R T,k E R G,k E R L,k D T S,k F E B,k J S F,k B F K,k M G I,k D T D,k A O L,k I E J,k J I I,k J O F,k D F J,k I D R,k Q A K,k I I A,k G A J,k F E G,k M G O,k O K R,k I T K]),
  ([P K Q R,P I L Q,N G J R,P M Q R,P G M O,P G I L,P F G K,N K Q S,P R S T,P G J O,P D E F,P D E G],[k A A B,k A A J,k Q J T,k F A Q,k B O S,k K F L,k B T O,k Q A Q]), ([P I L Q,P G J O,P Q S T,P R S T,P G I L,P F G K,P G M O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R E,k O R M,k Q F F,k Q J O,k Q K F,k F Q F,k E E A,k F A Q,k M F O,k J S F,k B F K,k A A E,k J E D,k D S I,k D S J,k D S K,k D S M,k M K D,k J I I,k O G L,k D T D,k D M O,k J R T,k F F R,k I D Q,k G A M,k K O F,k Q K G,k F O J,k O L B,k K O I,k F E G,k A E R,k M L T,k M M D,k Q A L,k D K D])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P L Q S,N M O S,N G J T,P Q S T],[k A A A,k A A B,k A A I,k A A O,k F Q D,k O M G,k O I T,k M S E]), ([P G M O,P F G K,P R S T,P Q S T,P G I L],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q F F,k Q J O,k Q K F,k E B M,k J S F,k B F K,k B R M,k A A E,k D R T,k J E D,k D S K,k D S M,k D S Q,k D T D,k I T D,k D R S,k D M O,k J R T,k I L M,k I T L,k G A M,k Q K J,k I S S,k F E B,k M K D,k Q K I,k F F R,k B O J,k M G I,k B D F,k M G A,k G L T,k Q A O,k K G K,k Q J S,k A E R]),
  ([N K Q R,P G I L,P Q S T,N G J T,P O Q S,P D E G,N G M O,N K O Q,N Q R S],[k A A A,k A A B,k A A J,k A A L,k M T D,k D M J,k F O J,k F R T,k G A F,k D A G,k F Q D,k E M K,k J S F,k B S E,k Q J O,k D A F,k D B K,k B R O,k D T D,k B L K,k M G O,k Q K D,k I I A,k M F T,k J O D,k B Q J,k M G G,k O G I]), ([P I L Q,N G J O,P F G K,P B D G,P K Q R,P D E L,P Q S T,N Q R S,P G I L,P O Q S,N K O Q,N G J R],[k M G I,k M G L,k M K D,k F F R,k O M E,k Q A O,k B D G]),
  ([P L Q S,P G I L,P I L O,P O Q S,P Q S T,N G J T],[k A A A,k A A B,k A A I,k F Q D,k O M G,k O L M,k O R L,k Q F T,k J E M,k B Q J,k M F I]), ([N E F G,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k Q B O,k Q F F,k Q J O,k Q K F,k F Q B,k E R G,k B M L,k E M K,k A A E,k D S J,k D S K,k D S M,k J E T,k J S F,k B M K,k J R T,k D T D,k E R L,k F D Q,k Q K K,k M F E,k Q K O,k J E I,k F E B,k Q K L,k M G O,k Q K M,k I I A,k J O D]),
  ([P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q A R,k Q F F,k Q J O,k Q K F,k Q K Q,k F Q B,k F I D,k A Q R,k J S F,k A A E,k D S I,k D S K,k D S M,k J E T,k A Q Q,k D T D,k I I B,k I I D,k I I J,k J R T,k D M L,k D T K,k F D Q,k G A M,k M F E,k Q K O,k M K K,k J E I,k F E B,k F I I,k M G A,k M G I,k M K D,k I G Q,k F F R,k J M K,k K L Q,k K J D,k J M Q,k M S L,k Q K D]), ([P J O Q,P E L Q,P R S T,P Q S T,P G K O,P B D G,N M O Q],[k A A B,k A A I,k A A K,k A A L,k A A O,k O R M,k Q B O,k Q F F,k Q J O,k Q K F,k D G J,k D M O,k A Q R,k I G Q,k D S M,k G A O,k A Q Q,k J M K,k M K K,k D T K,k K J D,k K L Q,k M S L,k J M Q,k Q K D]),
  ([P K Q S,P E L Q,P J M O,P B D G,P D E L,P Q S T,N G J T],[k A A B,k A A L,k A A O,k M S L,k K K J,k K J D,k I G I,k I B A,k J L E,k E A I,k O K A,k G I O]), ([P E L Q,N M O Q,P K Q R,P B D G,P Q S T,P R S T,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k O R M,k Q B O,k Q J O,k Q K F,k Q K Q,k Q K S,k D A G,k D M O,k G A I,k F I D,k A Q R,k E B M,k D S I,k D S K,k D S M,k Q E O,k D A F,k G A O,k D R S,k A Q Q,k I I D,k I I J,k K L F,k F M L,k F G E,k M K K,k D T K,k G M B,k Q K T,k M G G,k K L Q,k F I K,k F D K,k M J F,k D J K,k G A J,k G L L,k I D F,k K A G,k F R A]),
  ([N K M O,P E I K,P D E I,P J M O,P L Q R,N M O Q],[k A A A,k A A B,k A A L,k F R A,k F Q D,k E B M,k K A G,k O I Q,k G L L]), ([P O R S,P A E F,P E F G,P F L Q,P L Q R,P J O R,P R S T,N G J T],[k G T F,k M T E,k J J K,k L R I]),
  ([N M O Q,P K Q R,P R S T,N L Q S,P Q S T,P B D G,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k O R M,k Q B O,k Q F F,k Q J O,k Q K F,k Q K Q,k Q K R,k Q L A,k D A G,k F I D,k J D T,k D S I,k D S K,k Q E O,k B E A,k E D L,k E J B,k F F S,k D A F,k I I D,k J R R,k F M L,k F I Q,k F G E,k A D L,k A G G,k E T R,k M J G,k M J T,k J F M,k Q L D,k G A J,k G I L,k M K J,k J L G,k Q L B,k F I R,k F D I,k F D K,k M S Q,k M J S,k O K S]), ([P L Q R,P E I K,P D E I,P M R T,P I L Q,N K M R,P G L Q,N G J M],[k A A B,k A A L,k M T O,k M I R,k E B M,k K A G,k G L S]),
  ([P K Q R,N K O Q,P B D G,P Q S T,P R S T,N L Q S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k Q B O,k Q E R,k Q J O,k Q K Q,k Q K R,k D A G,k E B M,k A A E,k D S I,k D S K,k D S M,k D S Q,k Q E O,k B E A,k F G L,k D A F,k I I J,k I L M,k F I Q,k F G E,k F I I,k Q L E,k I I A,k J E M,k O O B,k J O E,k M F G,k M S G,k F D I,k Q L F,k F F R,k B D F,k K J D,k K E T,k M I O,k G L S]), ([N K Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k O R M,k Q F F,k Q J O,k Q K F,k Q K Q,k D A G,k F Q B,k F I D,k A A E,k F S A,k O L D,k D S I,k D A F,k J E T,k I I B,k I I D,k F G E,k D M L,k B L L,k M F T,k G A M,k Q K D,k M K F,k M F M,k D B R])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N L Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R M,k Q F F,k Q J O,k Q K F,k Q K Q,k Q K R,k Q L I,k D A G,k F Q B,k F I D,k E B M,k A A E,k F F S,k O M M,k D S I,k D S M,k B E A,k D A F,k J E T,k I I B,k B D T,k F G E,k B D G,k D M L,k M J T,k K E E,k G A M,k J E I,k M K K,k Q L G,k A B E,k J F E,k Q D E,k E A G,k E B R,k J R F,k F J G,k F J J,k F J Q,k I G D,k M F G,k O K A,k G L O]), ([P D J M,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k Q F F,k Q J O,k Q K Q,k Q K R,k Q L J,k D A G,k F A Q,k F I D,k E B M,k E I G,k A A S,k D S I,k F G L,k D A F,k A S K,k I I B,k J R R,k F G E,k D T M,k B L L,k B K T,k M T J,k G L S,k I E I,k J Q R,k O O B,k F L B,k G L L,k J I M,k G A J,k G J M]),
  ([P J M O,P Q S T,P R S T],[k A A I,k A A K,k A A O,k A A Q,k Q B O,k Q F F,k Q J O,k Q K F,k Q K Q,k Q L I,k Q L K,k A A E,k D R T,k J E M,k D S I,k D R S,k D M O,k J T T,k G A M,k F I R,k M K K,k B R M,k M S R,k Q D E,k Q K J,k Q L E]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k Q B O,k Q F F,k Q J O,k Q K Q,k Q K R,k Q L J,k Q L K,k Q L L,k D A G,k F I D,k D S I,k D S K,k F G L,k E Q M,k D A F,k I I B,k O O B,k F G E,k M S G,k M F G,k M T O,k K A G,k M R L,k F D I,k O L R]),
  ([P E F G,N D F K,P A B D,P D E G],[k A A B,k A A J,k A A L,k A I O,k B M L,k F I D,k J S B,k B M K,k G B D,k B F E,k E F T]), ([P I K M,N K O Q,N G J M,N D J M,N J M O,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k E I I,k E M L,k E Q O,k F Q K,k D A G,k F Q B,k A E K,k D A F,k M F J,k J S A,k K E R,k F G E,k B B F,k B B J,k M F G,k E F E,k E F I,k F D I,k F J J,k K E S,k A K B,k K A G,k B I E,k L G Q,k L G S,k D S K,k B I D,k E E E,k E E K,k K A D,k K A F,k E T G,k F A S,k K F D,k K F G,k Q L O,k E G L,k E R L,k J F Q,k L O L,k K A B,k E T B,k G R E,k J K B,k F F E,k G T K]),
  ([N E F G,P J K O,P R S T,N D J M,N L O Q,N J M O,P G K O,N G J M],[k A A B,k A A G,k A A K,k A A L,k E I I,k E Q O,k K F G,k E M L,k D E G,k E K O,k E R G,k A E K,k M F J,k M F I,k J S A,k E G L,k E R L,k F D Q,k B B F,k L O L,k J R L,k E F E,k K A B,k D S K,k K E S,k E T B,k J F Q,k G R E,k J K B,k F F E,k G T K]), ([N I L Q,P L Q S,P R S T,P E F K,N G J R,N B D F,P A B D,N J M O,N D J M,N L O Q,N G J T,N G J M,P O Q S,N F K O,P E F G],[k A A B,k A A G,k A A K,k A A L,k A A O,k E I I,k Q G G,k E F M,k F G L,k B M M,k A E J,k B R S,k J S B,k M F I,k I E T,k M S M,k F J T,k L G L,k E E E,k J R R,k E T M,k K F E,k E G B,k Q I E,k L T T,k M M I,k K S T,k G F G]),
  ([P L Q S,P A B D,N G J T,N K O Q,P L Q R,P R S T,N J M O,N D J M,N G J M,P O Q S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k E I I,k E Q M,k E M L,k F I E,k Q L Q,k F Q K,k F Q B,k F Q D,k M F K,k A E K,k D K Q,k M F J,k D K F,k F D E,k J S A,k K E R,k D B T,k B B F,k B B J,k D D E,k E F E,k E F I,k F G R,k K E S,k A K B,k L I O,k E E K,k K A F,k F A S,k K F G,k Q L R,k E G L,k A I O,k Q L O,k G D Q,k G B D,k K F D,k E T G,k Q L S,k L K M,k M T O,k O A K,k E E S,k B R S,k M M F,k M S M,k G F G,k O A T,k K T F]), ([P A B D,N K O Q,N J M O,N D J M,N G J T,P L Q R,P R S T,N G J M,P O Q S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k E I I,k E Q M,k Q J O,k F I E,k Q L Q,k Q L T,k F Q D,k M F K,k A E K,k D K Q,k F M E,k F S R,k D K F,k F J F,k J S A,k D B T,k D D Q,k B B F,k D D E,k M F I,k E F E,k B E A,k E K R,k K E S,k B D T,k G B D,k L K L,k E F Q,k E E G,k K F B,k J R F,k E S R]),
  ([N K O Q,N G J T,P R S T,P L Q R,N J M O,N G J M,N D J M,P O Q S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k Q L M,k F I E,k Q L Q,k Q M A,k F Q K,k F Q D,k M F K,k F G F,k A A S,k D S I,k D S J,k D S K,k D S M,k D K F,k E O I,k J R R,k J R G,k K A F,k J R T,k K E T,k D T M,k F A S,k F D Q,k B D G,k E D K,k Q L R,k K F J,k M F I,k F F T,k A D L,k I E A,k D T I,k F A J,k J F M,k M T O,k O A K,k B R S,k M M F,k M S M,k G J F,k O A T,k J Q D]), ([N G K R,P F L O,P R S T,N G J T,N E L O,P I L Q,P L Q R,N F G K,P K O R],[k A A A,k A A B,k A A G,k A A O,k L Q O,k D A G,k B R S,k F F Q,k D A F,k M T O,k O L S,k F G E,k M R L]),
  ([P F L O,P I L Q,N K M O,P O Q S,P K O Q,P D E I,N G J T,P R S T,N F G M,N G J R,P L Q S,N E L O,P L Q R,N F G K],[k A A A,k A A B,k A A G,k A A L,k A A Q,k D A G,k F Q D,k E B M,k D L Q,k M K L,k D A F,k Q M D,k F G E,k B S I,k M S M,k B L T,k M T E,k O A T,k B L B,k F F Q,k O A I,k L R A,k G M E,k M T A,k K T F,k O J F,k F D E,k M J R]), ([P I L Q,P L Q S,N K M Q,N E F L,N K M O,P O Q S,P K O Q,P D E I,N G J T,P R S T,N F G M,N G J R,N E L O,P L Q R,N F G K],[k A A A,k A A B,k A A G,k A A Q,k M K D,k Q M E,k F M J,k F G K,k E T M,k O A A,k B L B,k B L D]),
  ([P G I L,N E I L,P O Q S,P R S T,N G J R,N J M O,N G J M],[k A A A,k A A B,k A A I,k A A O,k A A Q,k M F I,k F Q B,k F D O,k F D Q,k M K A,k O I S,k O M D,k J D R]), ([N A B D,P E F G,N G J T,P R S T,P L Q R,N J M O,N G J M,N D J M,P O Q S],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k Q L M,k F I E,k F M M,k Q M B,k D S I,k D S K,k D S M,k M F K,k D Q I,k I I F,k I I J,k J R R,k J T T,k J R T,k K E T,k Q K E,k Q M G,k F G L,k Q M F,k D O F,k F F T,k L O A,k B D F])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N L Q S,N K M Q,P O Q S,P R S T,P K O Q,N G J T,P L Q R,N D J M,P E F G,N J M O,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k D O F,k Q L M,k D K M,k E I I,k D A G,k E F M,k F I D,k D O I,k F M E,k F S R,k A E K,k D A F,k J S B,k K A K,k K A J,k B K L,k L Q L,k D D Q,k K E R,k F G E,k L Q Q,k Q M I,k M F I,k B B J,k M S M,k B D T,k E F I,k E F Q,k A K B,k K F B,k L I M,k L I R,k E E G,k E E S,k I I F,k J T T,k B L B,k L R B,k M T A,k O J G,k M J R,k F D E,k F J F,k J R F,k E S R,k O A J,k O B A,k G F G,k K T F]), ([P K M R,P D F I,P R S T,N G J R,P L Q S,P I L Q,N K M Q,N G J T],[k A A A,k A A B,k A A G,k A A L,k A A O,k D A G,k E B M,k B R S,k D A F,k M S M,k F G E,k O A T,k B L T,k M J R,k B L B,k F J G,k O A I,k K T Q,k G M E]),
  ([N G J R,P J M R,N D J M,P L Q R,P A B D,P K O R,P R S T,N J M O,N G J T,P L Q S,P I L Q,N B D F,N F G L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k B O T,k D G S,k E I I,k M K D,k D A G,k F Q B,k F Q D,k B M M,k D Q I,k A E K,k B D T,k D A F,k M K K,k K E R,k E F Q,k F G E,k B B J,k Q M K,k E F I,k M T O,k O I S,k O J F,k K A O,k M R L,k Q L Q,k G T A,k M T A,k E B D,k E G I,k O L S,k M K L,k A D S,k J I E,k J G K,k J G A,k A J K,k E I L,k L L O,k K Q I,k E F G,k F F Q,k K B T]), ([P I L Q,P L Q S,N D J M,P A B D,P R S T,P B F G,N G J T,P L Q R,P K O R,N J M O,N B D F,N F G L,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A O,k M T J,k D A G,k F Q D,k B M L,k E M K,k F I D,k Q M L,k D A F,k B M K,k B E S,k B O R,k G D Q,k J O Q,k F G E,k I F T,k M T A,k E G L,k G G G,k M Q L,k O J F,k L F R,k E G I,k O A K,k I M O]),
  ([P G J R,N I L O,P O Q S,N G J T,P R S T,P E F G],[k A A A,k A A B,k A A J,k A A K,k A A L,k F Q B,k B M T,k F I D,k E I G,k M S M,k I I F,k A E K,k O J Q,k E E E,k J S A,k F J T,k B B F,k L G L,k E F E,k A J S]), ([P K M R,P L Q S,P A B D,P R S T,N J M O,N D J M,N I L Q,N G J T,N G J M,P O Q S,P E F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k E I I,k F I E,k F Q B,k F G L,k B M M,k B R S,k I R D,k M F K,k A A E,k A E J,k M F J,k M F I,k M S M,k D O R,k I E T,k B F F,k E L A,k Q M O,k O J Q,k Q L T,k B F E,k G B D,k K F A,k F J T,k M K L,k E F T,k L G L,k B F Q,k E E E,k Q L S,k J R R,k E T E,k E T M,k K T T,k K F E,k G F G,k Q I E,k M M I]),
  ([P E F G,N G J T,P O Q S,P R S T,N D J M,N J M O,N G J M,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k E I I,k E Q O,k F I E,k Q M B,k Q M I,k D A G,k F Q B,k B M M,k A E K,k D Q I,k D L Q,k D A F,k M F J,k K A I,k K E R,k Q G O,k F G E,k L G K,k B B J,k B L L,k B F E,k E F I,k B K T,k A K B,k L G O,k E J I,k E L A,k G B D,k E F T,k Q M J,k I M J,k Q M M,k Q M Q,k O I S,k Q G G]), ([P J M R,N L O Q,P K O R,P R S T,N I L O,P M R S,P F G K,P B D F,P J K M,N J M O],[k A A B,k A A K,k A A L,k A A O,k F D Q,k G T A,k J A L,k J R T,k A D S,k E L M,k D S K,k G B M,k J G A,k J G J,k M D M,k M E A,k E I L,k O L S,k K O O,k F S K]),
  ([N K M R,P L Q S,N E F G,P K O Q,P L Q R,N G J M,N J M O,N D J M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k E M L,k F Q J,k F Q B,k F Q D,k A S J,k E R G,k D L Q,k M F J,k O I S,k O J F,k A S I,k M F I,k E R L,k E E K,k F D Q,k K A K,k J R S,k J R T,k E F M,k F B J,k D S K,k Q M S,k K F I,k M I Q,k M I R,k O D J,k F S K,k E G Q,k E L D,k O L S,k J F Q,k L O K,k G R B]), ([P L Q S,N G J T,N G J M,N J M O,N D J M,P O Q S,P R S T,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k E M L,k Q M B,k Q M R,k F Q B,k B M M,k A S J,k E R G,k Q M T,k M F J,k A S I,k M F I,k B R S,k E R L,k E E K,k M S M,k I M A,k L S D,k J R S,k O J Q,k E F M,k F B J,k F D Q,k F S J,k K F I,k J R T,k D S K,k G B K,k E L L,k E L M,k G Q T,k J F Q,k E G L,k E G Q,k K S J,k M L L,k G D G,k G D I,k M B Q,k M E M,k O K L]),
  ([N G J T,P L Q R,N G J M,N J M O,N D J M,P R S T,P O Q S],[k A A G,k Q L M,k Q M R,k Q O A,k E R G,k D O F,k F S R,k M F I,k D O I,k D D Q]), ([N L Q S,N L O Q,N J M O,N G J M,N E J M,P G J T,N Q S T],[k A A G,k A A K,k F I E,k F M E,k F S R,k B K L,k D D Q,k L I M,k M F I,k E E G,k E R G,k I I I]),
  ([P E F G,N L O Q,N D J M,N J M O,N G J M,P R S T,P G J T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k E I I,k E M L,k F I E,k Q L M,k D A G,k F Q B,k B M M,k A A E,k A E K,k I I I,k D A F,k M F J,k K A I,k K E R,k D S I,k E E E,k F G E,k B B J,k G D S,k L G L,k E F I,k E G L,k F J T,k A K B,k M F I,k Q O D,k E G I,k F G L,k D O R,k K A O,k M T O,k O A K,k L A I,k L F R,k A F Q,k G G G]), ([N L O Q,P L Q R,P O Q S,N G J M,P R S T,N D J M,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k Q L M,k E M L,k F I E,k Q O B,k F Q B,k B F D,k Q O E,k M F J,k B F B,k A S J,k E R G,k E R L,k A S I,k M F I,k K A K,k E E K,k D D Q,k F D Q,k F S J,k E F M,k J R S,k K A F,k F S R,k J R T,k F B J,k D S K,k K F I,k G B M,k G D S,k E L M,k E G L,k E G Q,k K F G,k M L L,k F A S,k O S G,k K S J,k G D G,k G D I,k M B Q,k M E M,k O K L]),
  ([P L Q R,N G J M,P O Q S,P R S T,N D J M,N J M O],[k A A A,k A A B,k A A K,k A A O,k A A Q,k E M L,k F I E,k Q O B,k Q O F,k F Q B,k J D G,k O I S,k O J Q,k B R S,k I O T,k I T I,k E G L,k E R L,k G D S,k I I I,k D S I]), ([P K M R,P D F I,P R S T,P O Q S,N F I O,P D E F,N G J R,N K M O,N G J T],[k A A A,k A A B,k A A G,k A A L,k A A O,k A I S,k D A G,k E B M,k B R S,k D A F,k M S M,k F G E,k B L T,k M J R,k B L B,k F D E,k F J F,k J R F,k E S R,k O A J,k O B A,k G M E,k K T F])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N K R S,P A B D,N E F O,P R S T,N G J T,N G I L,N G J M,P O Q S,N K M R,N D J M,N I K O,N K M Q,P D E F,N F I O],[k A A B,k A A G,k A A J,k A A L,k A A O,k D L K,k B E A,k E K R,k F G G,k F I D,k B D T,k K A K,k G B D,k F I L,k E F Q,k B L T,k Q G I,k M S D,k J R F,k K A A,k F J G,k F J J,k F J L,k F J R,k K A O,k O J G,k D M F,k M I G,k E G I,k D E D,k M T A,k F A D,k G T A,k L T L,k J G K,k E G F,k K Q F]), ([N G J M,P O Q S,N D J M,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k E I I,k E Q O,k F I E,k Q O G,k D A G,k M F K,k A A E,k A E K,k D Q I,k D A F,k F F R,k F M B,k F S O,k O M E,k K E R,k F G E,k B D G,k B K L,k D D Q,k B B J,k M F G,k K E T,k M F I,k E F I,k D S M,k B E A,k E K R,k E R G,k A K B,k Q G O,k B D T,k G B D,k K A K,k Q O E,k L I M,k E F Q,k E E G,k K F B,k I I F,k K E M,k Q O I,k Q O J,k M S M,k O K I,k L Q R,k D R G,k E G F,k M S I,k Q G I,k J R F,k F J F,k F J K,k K A O,k M R L,k E G I,k O L S,k G D T,k F A D,k K O T]),
  ([P G J M,N D J M],[k A A B,k A A J,k A O I,k E M K,k A O J]), ([P D E F,N K M Q,P K M R,P E F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k D A G,k A S J,k F I D,k J R F,k D A F,k I I F,k F J G,k F G E,k M J R]),
  ([P I K M,N D R S,N F I L,N Q S T,N J M O,P F O Q,P E F O,N D J M,P A B D,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k Q O L,k D A G,k F Q B,k E M K,k D A F,k M F J,k F G E,k I M O,k I R M,k M J R,k E E K,k G D Q,k I J Q,k E G I,k E G L,k L J J,k M F I,k L F T,k F K D,k O L E]), ([P A B D,P E F I,N J M O,P R S T,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q J O,k E B O,k E I I,k E Q O,k Q O L,k F Q B,k E M K,k A B F,k A E J,k A E K,k D Q I,k B M M,k Q O K,k M F J,k A B I,k J S A,k K E R,k Q G O,k K A I,k F M G,k G A S,k B B F,k B B J,k L G L,k O I S,k E F E,k E F I,k Q O M,k A K B,k E E I,k L K B,k L K K,k L M M,k G J S,k K T I,k G Q D,k A F Q,k G G G,k L F O,k Q O O,k D B T,k F R I,k F R L,k M T G,k F S B,k D I L,k F G K,k D I S,k L G M,k G F J,k E A M,k I J Q,k L J J,k L E K,k M M G,k E G L,k G D Q]),
  ([P E F I,N D J M,P R S T,N J M O],[k A A A,k A A B,k A A K,k A A Q,k Q O L,k Q L M,k E Q O,k Q O Q,k F Q B,k Q O K,k D Q I,k D S I,k G A S,k Q K E,k O I S,k Q O M]), ([N I K M,P G K Q,P D F R,P R S T,N A B D,N J R S,N E F I,P L O Q,N K M Q],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k Q L M,k D B T,k M T G,k F Q B,k F I D,k A A S,k F S B,k E S I,k J D G,k D T L,k M M G,k J S D,k I E A,k D S S,k E R L,k I A E,k M B R]),
  ([N A B D,N D J M,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q O L,k Q L M,k E B O,k E Q O,k Q O R,k D A G,k F Q B,k F I D,k A A S,k D S I,k D S K,k D S Q,k Q O K,k D Q I,k A S I,k D A F,k M F J,k D T L,k J R T,k F G B,k G A S,k Q K E,k E S E,k F A G,k K S I,k K T L,k O I S,k Q D E,k G M E,k I B D,k K J E,k Q O S,k I M G,k M J R,k D S S,k I E A,k I A E,k E R G,k E R L,k J B K,k M B R,k F D T,k O L E]), ([P I K M,N D J M,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k Q O L,k Q L M,k E Q O,k Q O R,k Q O T,k D A G,k F Q B,k E M K,k F A Q,k F I D,k Q O K,k D Q I,k A S I,k E E E,k D A F,k M F J,k F T B,k G A S,k Q G O,k E E K,k E S E,k F A G,k O I S,k G A A,k K A F,k K A O,k L S K,k M J R,k E I S,k G D Q,k I I F,k J O T,k E G J,k E R L,k M G B,k I F M,k I M A,k E A D,k E F M,k G I F,k G B K,k M D D,k E L M]),
  ([N B D G,P K Q S,P A B D,P R S T,N D J M,P D E F,P I O Q,P K M R,N D G I],[k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k E G J,k B M L,k F A Q,k F I D,k I R R,k M F Q,k M K G,k B M K,k E E K,k B E S,k I I F,k I J Q,k B E R,k E R L,k E I S,k I F M,k I M A,k J O T,k E A D,k E F M,k G I F,k G B K,k M D A,k E L L]), ([N D J M,N J M O,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k Q O L,k E Q O,k Q L M,k Q O R,k Q O T,k Q Q A,k E M K,k F I D,k Q O K,k D Q I,k A S I,k E E E,k F T B,k G A S,k Q G O,k M T Q,k D B T,k M T G,k F S B,k E S I,k F A I,k J S D,k J S F,k Q Q B,k G D Q,k M K G,k B E D,k E K S,k B E B,k G B D,k E F R]),
  ([P K M R,N J M R],[k A A J,k A A O,k D E S,k M I D]), ([N E F I,P D F I,P B D G,P A B D,P R S T,P M O R,N I K O,N J M R,N I R S],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D G R,k E T A,k F G G,k E M K,k E I G,k G D T,k Q Q D,k B L L,k G D L,k G E Q,k B K T,k M T K,k E S R,k K D A,k M I M,k F R Q,k G T K,k M L O,k J J Q,k K Q J]),
  ([P E F I,N I K O,P R S T,N K M T,N I O R,P D E F,N D M O],[k A A L,k K I A,k J R F,k F K R,k F J K,k O L S]), ([P O R S,N D F I,P A B D,N J M Q,N G J M,N J M R,P G L R,N D M O,P D E F,P A F J,P J Q R,N J M T,P R S T,P M O R],[k A A B,k A A G,k A A L,k F I F,k M Q R,k Q F T,k O G J,k O G K,k G T K,k E I G,k J R R,k O L S,k D J A,k J J R,k F A A,k E Q E,k K R R,k J K B,k E T B,k K G B,k L R S,k Q I E,k M I R,k F S O,k L Q I,k M G A,k E F Q,k E K R,k G B D])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P B D G,P A B D,N J M Q,P D E F,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q Q D,k D A G,k F M J,k F Q A,k F Q B,k F Q E,k B M L,k E M K,k A E G,k E I G,k G D T,k A A E,k D A F,k G D K,k B R J,k B M K,k A O G,k G D L,k G D O,k J F Q,k J R S,k A F L,k G E O,k G E R,k F G E,k G E B,k A O B,k F M L,k F M M,k F O B,k A T Q,k M I L,k M Q O,k M F G,k B K T,k G F L,k E F E,k O I S,k O L O,k M T K,k O B I,k A J G,k E O A,k E O E,k E M J,k M I Q,k M I J,k Q Q G,k Q Q F,k Q Q I,k F E J,k F R Q,k F S K,k M I M,k K B S,k L I F,k E E S]), ([N G J M,P G I L,P G L R,P A B D,P R S T,N J M Q,N B D G,N J M O,P G L O],[k A A B,k A A L,k Q J O,k M G A,k F M M,k M F I,k Q Q D,k E I G,k F S R,k G E O,k G E Q,k G E R,k M I Q,k M L L,k F S K,k E G Q,k G T K,k O G J,k J J R,k K R T]),
  ([P M O R,N J O R,N B D G,P G L R,P G I L,N J O Q,P A B D,P D E G,P O R S,P R S T,P B D M],[k A A B,k A A J,k A A L,k A A Q,k G T K,k I Q S,k F A Q,k E I G,k A A E,k K I D,k J J R,k M G I,k K R T,k F S O,k E G Q,k M J G]), ([P O R S,P G I L,N J M O,P A B D,P M Q R,N B D G,P D E G,P R S T,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k Q Q D,k F Q B,k F Q D,k F Q E,k B M L,k F A Q,k E B M,k E I G,k J R S,k A A E,k J F A,k B M K,k G L Q,k A F L,k G E R,k F B K,k E R L,k G F R,k O G J,k Q F T,k K M R,k D J D,k O L O,k O L S,k F O B,k B Q M,k F B R,k E Q E,k G F D,k E R S,k Q Q K,k Q Q L,k D E L,k J T J,k D Q F,k O I Q,k F S O,k M F O,k M G O,k O D F,k B G G,k F O J,k G B R,k K M L,k E F M]),
  ([N L Q R,P F J M,P A B D,P D G K,P F G K,N D M O,P G I L,P A F M,P R S T,N J M R,N G J O,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k Q J O,k Q Q E,k F O A,k F Q B,k E I G,k D O D,k A A E,k O I S,k G E T,k F S K,k F S O,k G A S,k M F E,k M G I,k O D J,k O E D,k M G L,k G S A,k K G K,k L T E,k E F M,k K B B,k G B I]), ([P I L Q,P E G M,P O Q S,N J M R,P D E G,P G I L,N G J O,P L Q R],[k M G I,k M K S,k O E D,k I K E]),
  ([P B D F,N F J O,P L Q S,N G J R,P G L O,N B D G,N O R S,P R S T,P D I L,P A B D,P D F M,P F J M],[k A A Q,k G D A,k G B I,k M K M,k K B D,k K B F,k A F G,k E G Q,k F S K,k E I L,k M M I,k K O L,k M E G]), ([P D F G,P L Q R,P R S T,N J M T,P L Q S,N E F G,N D M R],[k A A B,k A A J,k A A L,k B M L,k J S B,k B M K,k E R Q,k E R L,k M I E,k L B K,k O G F,k M M O]),
  ([N D G I,P D E G,P A B D,P R S T,N J M O,P M Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k Q J O,k Q Q D,k F Q B,k F Q D,k F Q E,k B M L,k F A Q,k F I D,k E B M,k E I G,k J R S,k B M K,k G L Q,k A F L,k G E O,k G E R,k J G I,k Q Q J,k Q Q E,k Q F T,k A F F,k E G I,k E G L,k O I S,k O L O,k F B J,k G A S,k F B R,k Q Q K,k A T K,k B E K,k I I B,k J T J,k B E J,k E R L,k Q Q M,k F T I,k G F M,k K I D,k F O A,k Q Q O,k Q Q Q,k E I A,k F S R,k O J F,k O J J,k G F T,k G S A,k L B D,k Q Q S,k E F M,k G B I,k G D A,k Q Q R,k E L L,k B J S,k L T D,k M E G,k K E K,k M M I,k E G Q]), ([N E F I,P A B D,P R S T,N J M O,P M Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q Q D,k D A G,k A S I,k F I D,k E I G,k D A F,k E E K,k A F L,k G E O,k G E R,k F A G,k Q Q T,k B L L,k A L B,k A M S,k J S F,k E R G,k I I B,k I I J,k B K T,k F M M,k F M Q,k M F G,k M T K,k O B I,k G F T,k E S R,k E T A,k K E G,k O D J,k F I I,k L D B,k F R Q,k G T K,k O G J,k J J R,k K R Q]),
  ([P A B D,P M Q R,P D E F,N J M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k Q Q D,k Q R A,k D A G,k F J E,k F I D,k E I G,k A S J,k D A F,k I I L,k A F L,k G E O,k G E R,k A I R,k I I B,k F G E,k F Q Q,k F Q R,k M T K,k Q F T,k Q Q T,k M F G,k G F L,k G F T,k F G R,k Q Q G,k L D A]), ([P E F G,N J M R,N A B D,P R S T,N K M T,P D E F,N J M O,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q Q E,k Q L M,k A I R,k Q O T,k D A G,k F Q B,k F I D,k D S K,k D S M,k D S Q,k A Q R,k E B M,k J R E,k A A E,k D A F,k O I S,k I I B,k I I F,k J R T,k J S J,k A D F,k F G E,k G A S,k F M L,k F M Q,k A D E,k B L L,k J R G,k M F G,k M F T,k Q M G,k G M F,k G M G,k B K T,k F R T,k B D T,k F A J,k L B I,k M T K,k M I O,k M T J,k F A L,k F F R,k M I J,k B D F,k K J D,k Q Q G,k K E E,k E B R,k O D J,k J F E,k J F M,k F I I,k A B K,k J O E,k G J G]),
  ([N D M O,P E L Q,P D E L,P B D G,P F G O,P R S T,P A F M,P G I L,P I L S,P G J M,N J M R,N J M T,P I L Q,P I L R,P G K O,P D E G],[k A A A,k A A B,k A A J,k A A Q,k Q L M,k Q Q E,k K I E,k F Q B,k B M L,k F A Q,k O I S,k B M K,k K I D,k G A S,k E D D,k M G I,k M J B,k J G G,k O E D,k O G J,k G J J,k G S A,k M M T,k L T B,k J Q L,k K J R]), ([N L Q R,P G I L,P D E G,P R S T,N J M O,P B D G,P D E L,N J M R,N J M T,N E I L,P F G K,P B D K],[k A A A,k A A B,k A A J,k A A L,k A A Q,k Q K R,k Q Q D,k Q F T,k F E A,k F Q E,k E M K,k F A Q,k E B M,k D O D,k A A E,k D S E,k O L O,k A O G,k A D F,k F D R,k F F R,k D O S,k F E E,k M F E,k M F I,k D Q A,k O D J,k J T J,k F E G,k M G L,k A D B,k B F R,k Q R E,k A D J,k G M F,k M G O,k I B J,k I B L,k F T I,k O E S,k G M K,k M M D,k L D G]),
  ([P I L Q,P G I L,P D E G,P A D M,N G M O,P O Q S,N J M R,P E G M,P L Q R],[k A A B,k A A J,k A A Q,k M G O,k Q Q Q,k F A Q,k G M F,k K I D]), ([N J M R,N J M T,P R S T,N J M O,N A B D,P D E F,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k Q Q E,k Q F T,k Q L M,k Q Q D,k F Q B,k F Q D,k F Q E,k B M L,k E M K,k F A Q,k D S J,k D S K,k D S M,k A Q R,k E B M,k Q R D,k O I S,k O L O,k B M K,k A O G,k J R T,k A Q Q,k A D F,k E R G,k E R J,k G A S,k E R L,k F D Q,k F E E,k D T K,k J S F,k M F E,k M F I,k M G T,k D T D,k D E L,k O D J,k A T K,k J T J,k O G F,k Q R F,k A D B,k O I Q,k I B J,k Q R G,k B B A,k F E B,k F E M,k O J F,k M M M,k G M G,k G S A,k A S A,k L B E,k K I D,k F A S,k M J B,k L S T,k O G J,k O J J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N I L Q,N K R S,N Q S T,N J M T,N G J M,N A B D,N J M O,N M R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k F S R,k F Q B,k F Q D,k F G L,k D S K,k D S Q,k A Q R,k O J F,k J S F,k M F I,k J R T,k A Q Q,k D T D,k F D Q,k F E D,k I B D,k O J Q,k M Q Q,k A O S,k F G B,k K J F]), ([N J M T,N A B D,P D E F,N J M Q,N J M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k Q L M,k Q O T,k Q R I,k D A G,k F D D,k F A Q,k F I D,k A A S,k D S J,k D S K,k D S M,k E B M,k J R R,k A R G,k D G O,k I Q L,k K R F,k D A F,k I J F,k J R S,k I K K,k D T M,k G M E,k O G J,k O G F,k F G E,k Q R J,k J R G,k M F G,k M F T,k M G A,k O B F,k F R Q,k F S B,k B E A,k E R G,k F A I,k F B Q,k B D T,k I E A,k I E E,k M T F,k M M G,k M M I,k G A S,k F F T,k B D G,k K J D,k K E E,k O E J,k F I I,k F J J,k I B F,k J R F,k J F E,k E B R]),
  ([P J M R,P E F G,N A B D,N F I L,P D E F,N I K O,N L O Q,P I L Q,P K Q S,P R S T,P M O R,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A I R,k Q L M,k A R G,k F M J,k F G G,k F I D,k D S M,k D T J,k J R E,k G A S,k J R G,k I I F,k I D D,k I D E,k O O D,k M M A,k M M G,k F R Q,k D B E,k F A O,k B L B,k O A I,k F F T,k B D G,k K J D,k K E E,k O E J,k F I I,k F J J,k I B F,k J R F,k J F E,k E B R]), ([P I L Q,N A B D,P D E F,P R S T,N J M O,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q O T,k Q R K,k D A G,k F D D,k F A Q,k F I D,k A A S,k D S J,k D S K,k D S M,k J R R,k A A E,k D A F,k I J I,k I K L,k D T M,k F G E,k F M M,k M F K,k M G A,k M F G,k M F T,k B E A,k E R G,k F G K,k F R T,k F S B,k B D T,k I E D,k M T F,k Q R L,k M I O,k M T J,k Q R D,k F F R,k M R L,k K J D,k F J F,k I B E,k J R F,k J F E,k E B R]),
  ([P M Q R,P D E F,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q K E,k Q L M,k Q Q D,k Q R B,k F Q B,k B M L,k F A Q,k F I D,k A Q R,k E B M,k A Q S,k D S J,k D S K,k D S Q,k B M K,k A Q Q,k G L Q,k J R T,k D T K,k Q R K,k Q R M,k I J I,k B B A,k F G L,k F E M,k J S F,k M F I,k D T D,k B A S,k F D Q,k O I S,k A R R,k I B D,k M I L,k Q O M,k I D I,k A R G,k E S I,k O J Q,k G M E,k J R Q,k F E I,k F G B,k D S S,k M G B,k K I T,k E K S,k M M E,k G T M]), ([N M Q R,N J M O,N Q R S],[k A A Q,k F T J,k D Q I,k D G L,k D Q J]),
  ([P B D G,P I L Q,N J M R,N Q R S,P E F L,N J M Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k D A G,k B M L,k E M K,k A E G,k G D T,k D A F,k B M K,k G D L,k J R S,k F G E,k A T Q,k B L L,k M F T,k E F E,k B K T,k F R T,k A J G,k M T J,k M I O,k F M B,k L J I]), ([N G J M,P I L Q,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k F M M,k Q Q D,k D A G,k E B M,k E I G,k A A E,k D Q I,k D A F,k A E K,k A F L,k G L Q,k Q R O,k F G E,k J S A,k M G A,k D S I,k E E G,k B L L,k M F G,k B B F,k G E O,k G E R,k B K T,k E F E,k F M Q,k Q R R,k M T J,k M T K,k O B I,k G F T,k E G I,k F M B,k F G R,k F I B,k K E I,k O D J,k L K L,k L B G,k F R Q,k G T K,k O G J,k J J R,k K R S]),
  ([P F L Q,P D G I,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k Q L M,k Q Q D,k D A G,k F Q B,k A L B,k F I D,k E I G,k J S F,k A A E,k D A F,k A L D,k A E K,k A F L,k E D O,k F G L,k Q R Q,k F G E,k J S A,k Q R S,k Q R O,k B B F,k G Q F,k G Q I,k D S I,k E E G,k E F E,k Q Q E,k G F R,k A J S,k O I S,k K O A,k K O E,k L J S,k B K L,k F O B,k F R T,k F S B,k L I K,k D F L,k O D F,k O E A,k O D J,k O G F,k G F M,k G F T,k L K L,k K I K,k L B T,k L B G,k D D K,k F R Q,k D D J,k G T K,k O G J,k F I B,k J J R,k K R S]), ([P D G I,P I L Q,P R S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k Q L M,k Q Q D,k Q R S,k Q R T,k D A G,k F J E,k A L B,k F I D,k E I G,k J S F,k A A E,k B I J,k F M E,k D A F,k A L D,k A F L,k E R G,k F M B,k B G S,k F G E,k I L Q,k I L R,k I I B,k M T I,k D A M,k D S I,k O G F,k O E B,k O A T,k G F T,k L B T]),
  ([P M R S,P I L Q,P R S T,N J M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q Q D,k Q R S,k Q S A,k F Q B,k F Q E,k B M L,k E K B,k E M K,k F A Q,k F I D,k E B M,k E I G,k J D R,k A A E,k D S E,k I Q L,k B M K,k J K M,k A D F,k A E K,k A F L,k O I S,k Q R Q,k I L J,k G M G,k J S A,k D D Q,k Q R O,k B D K,k B B F,k D S I,k E E D,k E E E,k E E G,k E F E,k G D L,k G E R,k L M R,k L K S,k A J S,k E G I,k E G L,k Q F T,k L G M,k M F E,k M K D,k O L O,k E E K,k O D J,k D O S,k F M B,k F K I,k M G L,k D Q A,k A Q G,k F K K,k L D E,k M M D,k L J M,k O E S,k L B F,k G F Q,k M M T,k K I D,k O G J,k M J B]), ([P I L Q,N J M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k Q L M,k Q Q D,k Q R S,k Q S A,k Q S B,k D A G,k F Q B,k F Q F,k B M L,k E M K,k F A Q,k F I D,k E I G,k A A E,k D A F,k B M K,k A E K,k A F L,k Q R Q,k E M F,k J S A,k Q R O,k B B F,k A E D,k D S I,k E E E,k E F E,k E F M,k G D L,k G E O,k G E Q,k G F R,k A J S,k E G I,k Q Q E,k D I O,k K O A,k L G L,k L G M,k M F O,k O I S,k F O B,k E E K,k O E A,k G A S,k G F D,k F F I,k F O K,k F S B,k O L G,k O E D,k K M I,k F K K,k K L E,k M G G,k E I S,k M M D,k J I K,k K I D,k J Q S,k G F M,k G J M,k F T I]),
  ([N J M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k Q L M,k Q Q D,k Q S D,k F Q B,k F Q D,k F Q E,k B M L,k E M K,k F A Q,k F I D,k E B M,k E I G,k A A E,k F G L,k F S R,k B M K,k A D F,k A E K,k A F L,k F S O,k Q R Q,k J S F,k J S A,k Q R O,k B B F,k D S I,k E E E,k E F E,k A B G,k G E O,k G E R,k A J S,k Q Q E,k Q F T,k L G L,k L G M,k O I S,k O J F,k O L O,k B I L,k E J O,k E E K,k F J T,k G F T,k G J J,k F K I,k F L A,k A G K,k M F E,k M F I,k L B D,k M G T,k D E L,k O D J,k G D L,k O G F,k O I Q,k E G K,k E G L,k A I L,k M M E,k M M M,k J O G,k D K D,k J Q M,k M J B,k F I I,k O G J,k O S Q]), ([N L R S,P A B D,N J M R,N G L Q,P J M O,P K M O,P J K M,N G M R,N E L R,N E G L,N I L R],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k E D M,k E D F,k F B M,k F B R,k F K I,k F Q D,k E M K,k E I G,k B R Q,k G O Q,k M L A,k G E L,k B R O,k L G J,k K R L,k E E E,k E G Q,k J R R,k G E D,k J F Q,k A D L,k E T T,k G Q S,k K Q E,k E T B,k Q I E,k G M T,k L R O]),
  ([P A B D,N J M R,P R S T,P K M O,N G L Q,P J K M,N G M R,N E G L,N I L R,P D E L],[k A A A,k A A B,k A A I,k A A L,k A A O,k Q S E,k O D I,k F B M,k F Q D,k E I G,k B R Q,k M G R,k G A K,k M L A,k G E L,k B R O,k K R I,k Q S F,k O M I,k B T T,k I O G,k O R I,k E G L]), ([N J M R,P K M O,P R S T,P J K M,P L Q R,P K Q R,P G I L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q S E,k F A Q,k F I D,k E I G,k A A E,k A E J,k I E S,k L G M,k E E K,k I J D,k I J O,k J R S,k B Q A,k M I I,k M I O,k M I R,k B O S,k B A B,k B A E,k E F G,k Q S G,k A A S,k D S I,k D S K,k E A B,k J R R,k J R T,k A G G,k B A T,k F E E,k F E K,k O M I,k M I K,k M S E,k E R J,k I E D])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P M O T,P D E F,P K M O],[k A A B,k A A J,k A A O,k B M L,k F I D,k I S R,k M S E,k B M K,k I I I,k E R L]), ([P F G K,N A B D,P J M R,P R S T,P G I L,P O R S,P L Q S,P K M O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k F Q D,k E M K,k D S K,k J S F,k I S R,k L O S,k I S M,k J R T,k D T D,k O M I,k J A Q,k I B A,k F E E,k E B F,k M J B,k G K O,k J I T,k O G R,k G S D,k O J F,k L T F]),
  ([N A B D,N I L Q,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k D A G,k F Q D,k F G L,k B M L,k F A Q,k F I D,k A A S,k D S I,k D S J,k D S K,k E B M,k A A E,k F S R,k J E O,k D A F,k J S F,k B M K,k J R R,k I J D,k J R T,k F S O,k O J K,k D M R,k B L K,k D T D,k D T M,k B M M,k O I Q,k D O B,k I B A,k Q S I,k Q S J,k Q K E,k Q S K,k O M I,k E R L,k F E E,k I D T,k I E D,k M F M,k M J B,k M T E,k F J G,k G M A,k J R D,k K F T,k E S J,k L R F]), ([N G J O,N G O R,P I L R,N I L Q,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k B Q Q,k D D T,k Q S E,k Q S L,k D A G,k F Q D,k F G L,k E I G,k J E O,k D A F,k M K I,k M J B,k D M R,k O I Q,k B L K,k G E T,k G T F,k D O B,k M F M,k K G S,k J J M,k M K K,k E G L,k E O J,k J J D,k J F R,k K Q O,k E I A]),
  ([P G J O,P B F G,P O R S,P R S T,P J M R,P L Q S,P A B D],[k A A A,k A A B,k A A J,k A A O,k O R E,k F Q D,k B M L,k E M K,k F I D,k O G R,k B M K,k G D M,k J M F,k O J F,k E G L,k G G D,k L D J]), ([N G J O,P I L R,P R S T,P O R S,N I L Q],[k A A A,k A A B,k A A J,k A A O,k Q S E,k D D T,k Q S L,k Q S M,k F Q D,k B M L,k E M K,k J E O,k I Q J,k M T E,k B M K,k O I Q,k G D S,k K F S,k E G L]),
  ([P G J O,P L Q S,P O R S,P R S T,P J M R,P A E G,P A B D],[k A A A,k A A B,k A A J,k A A O,k O R E,k Q S O,k F Q D,k B M L,k F A Q,k O G R,k B M K,k J J A,k O J F,k E J I,k G S D,k L T F]), ([P D J O,P L Q S,P J M R,P R S T,N G J O,P A B D],[k A A A,k A A B,k A A L,k A A O,k F Q D,k E I G,k G E T,k G F B,k M J E,k O G R,k O J F]),
  ([N I L Q,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k Q S L,k F Q D,k F G L,k B M L,k E M K,k F I D,k E B M,k E I G,k A A E,k F S R,k J E O,k B M K,k A B F,k A E J,k F S O,k O J K,k F S F,k A B I,k O I Q,k M F D,k G O T,k Q S I,k L G M,k E E K,k I J O,k E D D,k Q S R,k Q S Q,k Q S S,k K G S,k E G L,k G D S,k J F Q,k M S E,k M T E,k G Q S,k O M I,k E T B,k F K I,k L G J,k E E E,k J R K,k K G B,k E T T,k L O S,k E L A,k E R L,k G B D,k K F T,k L R I,k E G B,k K Q L,k K R R,k J J D,k G T F]), ([P L Q S,N G J R,P R S T,P I L Q,N K M Q,N G J T,P A B D,N G J O,N M O R,N G J S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A Q,k Q S E,k M O J,k F Q I,k D A G,k F M J,k F Q D,k G A J,k F I D,k A A E,k B E A,k E K R,k D E K,k D A F,k M F L,k D O R,k B D T,k G B D,k J E J,k F G E,k M T J,k O I Q,k E F Q,k M T R,k Q S S,k M F M,k K G M,k F J G]),
  ([P K M R,P D F I,P A B D,P B D G,P K M O,P R S T,P O R S,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q J O,k Q S T,k D A G,k B M L,k E M K,k A E G,k B R S,k G D T,k M J E,k J D K,k A A E,k D A F,k B M K,k G D Q,k G D S,k J R S,k G T F,k D M O,k F G E,k M T E,k A T Q,k J J D,k G A M,k B L T,k M F M,k E F E,k K Q J,k M K K,k M S D,k K F Q,k F J G,k Q M K,k E T A,k F M E,k J R D,k L K J,k E E G]), ([P D F I,N D G M,N G J O,P R S T,P A B D,P J M R,P K M O,P B D G,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q S T,k Q T B,k D A G,k E M K,k E I G,k J D K,k A A E,k D A F,k A O G,k G D S,k D M O,k F G E,k G A M,k B L L,k M F M,k D L G,k D D B,k F R J,k F R K,k M T O,k D B T,k M T A,k O G R,k D R G,k F M B,k F R T,k K Q D,k G F B,k M R T,k Q G L,k Q F L,k E E G]),
  ([N K M R,N D F I,P G M O,P A B D,N L R S,P I L Q,N D G M,P K M O,P M Q R,P E F J,N G J T,P R S T,P J M R,P F L Q,N I K M],[k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k D L G,k F R J,k B M L,k F I D,k E I G,k A A E,k D B T,k M T A,k O G R,k B M K,k F R T,k D A A,k G F B,k Q G L,k E E G,k I I S,k L O S,k E L A,k G B D,k K G L,k E F Q,k L Q A]), ([P K M O,P D E G,P A B D,P B D G,P O R S,P R S T,N G J O,P J M R,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k J F B,k Q J O,k Q S E,k Q S T,k B R O,k D A G,k B M L,k E M K,k F I D,k E I G,k J R S,k J D K,k A A E,k B O L,k G E D,k D A F,k B M K,k G D Q,k G D R,k G D S,k J F Q,k D M O,k B M M,k Q T D,k F G E,k A T Q,k M S E,k M T E,k G A M,k G Q S,k M F M,k E F E,k O M I,k D A D,k M K K,k E T B,k Q T A,k F M E,k Q T E,k M J E,k G E T,k G R O,k G T F,k K G J,k L O S,k J J D,k L K J,k E L A,k E R L,k E E G,k G B D,k K F O,k E F Q,k L Q D]),
  ([N E F G,N D J O,P R S T,P A B D,P B D G,P G K O,P O R S,N K M O,P D E G,N G J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q S E,k A B D,k J E A,k Q S T,k A E F,k K G F,k D A G,k E R G,k B M L,k E E A,k E M K,k J R S,k D R K,k A A E,k A R D,k J E O,k D L Q,k A S L,k D A F,k M G I,k B M K,k A B J,k G D S,k J F Q,k D Q J,k F E S,k F L F,k F R B,k D K O,k E T G,k D J D,k D J F,k A T Q,k E R L,k G J A,k M T E,k G R M,k M G O,k F T S,k G T F,k D J J,k E F E,k B F G,k K A K,k B J E,k G E D,k J M S,k A E A,k J J D,k J J L,k G R S,k A E R,k E L L,k A L O,k J I A,k J F L,k L S I,k G B M,k E G T,k L J L,k M D O,k K Q M,k E A O,k O K B,k J T L,k F D L]), ([N D J O,N D F I,P A B D,P D E F,P D E G,P R S T,P B D G,P G K O,P O R S,N K M O,N G J O],[k A A B,k A A J,k A A Q,k Q S T,k Q T G,k E M K,k F I D,k A I O,k K F T,k G D S,k G B D,k M T E,k E F Q,k D A D,k L Q D])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N D F I,P D E F,N G J O,P A B D,P D E G,P R S T,P B D G,P G K O,P O R S,N K M O],[k A A B,k A A G,k A A J,k A A L,k A A Q,k Q S T,k Q T I,k F I D,k E B M,k G L T,k M G I,k B E A,k E K R,k B D T,k G B D,k E F Q]), ([P D E F,P B D G,P A B D,P O R S,P R S T,N G J O,P D E G,P G K O,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k Q S E,k Q D G,k Q T J,k D A G,k F J E,k E M K,k E I G,k J E O,k D K O,k J S D,k D A F,k G B G,k G D S,k G E L,k D Q J,k F L F,k F R B,k B I A,k F G E,k M T E,k K A D,k K A L,k E F T,k E S E,k Q F K,k J B J,k M J A,k E T K,k G T F,k K Q K,k J J D]),
  ([N D G K,P J M R,P O R S,P R S T,P A B D,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k Q S T,k D A G,k B M L,k E M K,k E I G,k A A E,k B O L,k J E O,k D A F,k B M K,k A E K,k G E L,k B M M,k D Q J,k F G E,k E G L,k J R M,k D E K,k D M O,k A E G,k G D O,k G D Q,k G D R,k G D S,k B B F,k J E J,k G A M,k K A F,k F O B,k M T E,k E F E,k E M Q,k M K K,k D A D,k Q T F,k Q T A,k E Q T,k F R A,k Q T K,k F M E,k A K J,k E E E,k E E G,k A K B,k L J I,k L J M,k L G Q,k A J M,k A J L,k J J D,k G T F,k D J A,k M J F,k M G G,k F J O]), ([N B D F,N G M Q,P I L Q,P G M O,N D J O,N D F I],[k A A G,k E F Q,k E F M,k L Q A,k K G L]),
  ([N K M O,P D I K,P R S T,P O R S,P A B D,N B D G,P D G M,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q S E,k Q S T,k F Q G,k F Q D,k B M L,k E I G,k J S I,k A A E,k J E O,k B M K,k A E K,k G E L,k F G E,k D Q J,k F E S,k F L F,k F R B,k O I Q,k O I R,k O M A,k E G L,k J S A,k K A I,k D K S,k K A O,k F M B,k B B F,k F T S,k E G I,k B K L,k E F E,k L G M,k M G I,k M G L,k M G O,k E E K,k D J D,k G E S,k K A F,k G T F,k J A Q,k O I J,k K G G,k A E A,k J J F,k B J L,k K B B,k G F I,k J I A,k B I T,k L A M,k L J K,k E A K,k K A D,k E B S,k J F K,k E S E,k K A L,k Q T M,k A E M,k G B M,k J J B,k E J L,k M E D,k M D O,k K O Q,k O K B,k F B G]), ([P J M R,N G J O,P R S T,P A B D,P O R S],[k A A A,k A A B,k A A G,k A A L,k A A O,k Q T L,k D A G,k E I G,k A Q D,k G D T,k D A F,k F G E,k A M R,k Q T O,k K G S,k M F M,k G E T,k G F B,k M J E,k O G R,k F R J]),
  ([N G J O,P A B D,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q J O,k Q S E,k Q S T,k Q T Q,k D A G,k F M J,k F I D,k E I G,k A A E,k D S E,k B O L,k D G M,k O D L,k D A F,k M F L,k A E K,k G E L,k F M Q,k F M R,k D J D,k F G E,k M T J,k M T K,k K R G,k O M R,k D R G,k M G I,k M G K,k B L L,k M I G,k F M B,k F G R,k B B K,k D I F,k B E A,k E K R,k E R G,k B L A,k E F K,k B D T,k G B D,k A K B,k E F Q,k L K A,k K R J,k E E G,k I I I,k M R T,k Q F K,k Q F L,k E T A,k G F B,k O B K]), ([N J M R,P E F L,N E J M,N Q R S,P I L Q,N I J M,P M Q R],[k M T J,k D I F,k F M B,k L K A]),
  ([N F G K,P A B D,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q J O,k Q S E,k Q S T,k Q T R,k D A G,k B M L,k E K B,k E M K,k F I D,k E I G,k A A E,k J E O,k O R E,k D A F,k B M K,k J L O,k G D M,k A E K,k G E L,k D Q J,k F G E,k E D Q,k E J I,k E R L,k I L O,k E G L,k J S A,k Q O L,k D M O,k B L L,k J I R,k I I D,k B D L,k A Q D,k B B F,k G A M,k B K T,k G M K,k E E E,k E E G,k A Q B,k E F E,k L D J,k L D L,k L L A,k A K J,k A K B,k Q T S,k O G R,k Q S O,k F R J,k D Q B,k F M E,k K A O,k L G S,k D Q A,k L J K,k E G I,k E E K,k F K K,k L D I,k M M R]), ([P A B D,P O R S,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k Q S E,k Q S T,k Q T R,k Q T T,k B M L,k E M K,k F I D,k E I G,k A A E,k J E O,k B M K,k A O L,k G D M,k B E O,k G E L,k D Q J,k A O K,k E G L,k B E M,k K A K,k Q O L,k D M O,k J I S,k E F M,k E K R,k G A M,k G S D,k G B J,k M G A,k J T B,k L T K]),
  ([P G J O,P O R S,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k O R E,k J D F,k Q L M,k Q S E,k Q S T,k R A A,k B M L,k E E A,k F A Q,k F I D,k E B M,k A A E,k D S E,k O D M,k D S I,k D S J,k D S K,k D S M,k B M K,k A D R,k D M O,k I I D,k I J D,k K F L,k J R T,k G S I,k G A M,k E R G,k E R L,k I M L,k J S F,k M G A,k M L E,k B F K,k D T D,k D I F,k G L Q,k D O S,k F F R,k L T I,k O G R,k K A F,k D Q A,k K J K,k E D D,k F E G,k J I O,k M M R,k G J M,k J Q Q]), ([N J O T,P B D G,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k Q S E,k O G S,k Q S T,k R A A,k R A B,k D A G,k F M J,k A A E,k D J D,k O D M,k D S I,k D S M,k D A F,k M I T,k B Q O,k M G I,k M G K,k F G E,k D A T,k F O B,k E R G,k D K R,k M G G,k F G S,k I I J,k F R T,k B L A,k F I I,k M J F,k M T L,k F F R,k K J D,k K K J,k I B A,k D F L,k F R A,k O G M,k I A F,k F I L,k E B D,k J Q O,k J I L,k G J M]),
  ([P D J M,N F G K,P R S T,P B D G,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k Q S E,k Q S T,k Q T T,k R A B,k R A D,k D A G,k F D D,k E B M,k E I G,k A A E,k A R D,k D S K,k D S M,k B O L,k D A F,k G L O,k J I M,k G L T,k G M A,k I K M,k F G E,k G J M,k M T L,k M G G,k J Q R,k F F R,k F R T,k M I O,k K J D,k I B A,k J Q O,k O K B,k F I L]), ([P L Q R,N I J O,N K M Q,P O R T,N G J O,P I L Q,N K O R,P D E I,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k M T L,k M T R,k D A G,k F Q D,k G A J,k E B M,k D A F,k O I Q,k G M A,k F G E,k K G I,k M F M,k F D F]),
  ([P K M O,P B D G,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k D S B,k J F B,k Q S T,k R A A,k R A B,k R A D,k D A G,k F D D,k E M K,k A Q R,k B R Q,k I B A,k J D K,k A A E,k D S K,k D S M,k D J L,k D A F,k A Q Q,k J E A,k D M O,k I K M,k I A S,k F G E,k D T K,k G A M,k M F M,k M K K,k D B T,k R A F,k F R T,k F F R,k K J D,k K L Q,k M J F,k J M Q,k I G R]), ([N J O R,P B D G,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k Q S E,k Q S T,k R A A,k R A B,k R A G,k D A G,k F Q D,k D J D,k A A E,k J E O,k D S I,k D S K,k D S M,k D A F,k M G I,k F R B,k O I Q,k F G E,k E R G,k F F R,k I A F,k M G G,k I I J,k K I S,k R A E,k M J D,k K A G,k F E K,k B A R])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P E F G,P D I M,N B J R,P A E F,P R S T,N E I K,P E L Q,N A J O,P A D G,P G K Q,P O R S,N D J O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k Q S E,k J J K,k R A A,k D A G,k F I D,k A A E,k A E A,k J E O,k A A S,k D S I,k D S M,k D A F,k G M M,k G M R,k J F M,k D Q J,k J R R,k K L F,k F O B,k M T E,k D T M,k G J A,k A I J,k J O I,k F J B,k B S Q,k M S M,k F D L,k L R E,k E S E,k J F I,k J I F,k J M O,k F K L]), ([P B D G,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k D S B,k Q S E,k Q S T,k R A A,k R A D,k R A G,k R A I,k D A G,k F Q D,k B M L,k E M K,k E B M,k A A E,k D G D,k J E O,k D S I,k D S K,k D S M,k D J L,k D E M,k D J K,k G T F,k I G R,k I Q O,k J A Q,k D A F,k B M K,k D Q J,k F L F,k F R B,k O I Q,k I A S,k D J J,k J J J,k A I F,k A I G,k B J F,k B J M,k F G E,k D K S,k F F R,k K A D,k K A G,k E A I,k J L E,k E D T,k B I T,k B L L,k F T S,k G J F,k E B F,k K J D,k G R S,k E B S,k M K F,k K K F,k R A J,k E R G,k E R L,k M G O,k B F G,k J J G,k L S I,k K J K]),
  ([P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q S E,k R A A,k R A B,k R A K,k D A G,k A Q R,k E B M,k A A E,k J E O,k D S I,k A B E,k D T D,k D T G,k D A F,k A Q Q,k D Q J,k A L B,k J S F,k A Q B,k F G E,k D T K,k D M O,k J S D,k E A G,k E R G,k G A M,k J F E,k I D G,k E B R,k Q D E,k J R F,k A R D,k G L O,k F J G,k G M A,k I G D,k M J A,k O K B,k F J R]), ([N A E F,P B E I,N D G I,P J M O,N K M O,N B D G,N D J M,P D E F,P A E I,N F K L],[k A A B,k A A J,k A A L,k A A O,k A A Q,k A D K,k E B S,k B M L,k J R R,k J K D,k K A D,k B M K,k D T M,k F L E,k E G L,k J F J,k G S M,k J I E]),
  ([P E F I,P A E F,N I M O,P D G K,N D J M,P D E F,P J M O,N D G I],[k A A O,k A A Q,k K A A,k J F K,k F K L,k J I E,k G S M]), ([N E I K,P I K M,N G J R,P R S T,N G J T,N F G M,N B D F,P D E F,N B D G,N F K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q S E,k R A L,k D A G,k F Q B,k F Q F,k B M L,k E E R,k E B M,k E I G,k B F K,k G A J,k D A F,k B M K,k J R T,k D Q I,k G L L,k M K J,k E D G,k E I T,k F G E,k E G L,k M K K,k B L L,k K A O,k M J R,k A Q D,k Q D E,k M K E,k E G I,k R A M,k O I S,k R A O,k F D Q,k E S E,k K A L,k E F Q,k L O G,k L O J,k I O O,k I Q B,k L A L,k F D I,k G F G,k M J S,k M M D,k O K R,k F E G]),
  ([P G M O,P F I L,N F G M,P M Q S,N G J R,N K M R,P R S T,N G J T,P D G M],[k A A A,k A A B,k A A I,k A A L,k Q L M,k R A L,k F Q D,k E B M,k G A J,k B T O,k L A L,k I Q G,k G M E,k O J F,k M M J,k F S R,k L Q A]), ([P I K M,N G J T,P R S T,N F G M,N G J R,N B D F,P D E F,N B D G,N F K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k R A Q,k D A G,k F Q B,k F Q D,k B M L,k E B M,k J R R,k G A J,k D A F,k B M K,k D Q I,k G L L,k F G E,k E G L,k I R S,k K A G,k K A O,k M J R,k A Q D,k G A A,k A I S,k E G J,k O I S,k E F Q,k M K G,k E T M,k R A R,k L O J,k D D M,k F S K,k F S R,k L R A,k O J F,k I Q G]),
  ([N I L Q,N F G M,N G J T,P R S T,N E F L,N I K M,N G J R,N B D G,N E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k Q S T,k E S J,k F Q B,k F G L,k B M L,k E I G,k G A J,k J S F,k B M K,k M K J,k D T D,k E G J,k E G L,k F R A,k M K G,k A Q D,k M K O,k F T B,k L O J,k O E K,k F S K,k G F G,k L A I,k F R J,k O I S,k I Q G,k E T M,k L R A]), ([P F I L,P I L Q,N O R S,N G J R,N F G M,N G M O,N F G L],[k A A Q,k L O J,k B D T,k F S K,k M K D,k D O D]),
  ([P D E F,P E F G,P R S T,N B D G],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k A I R,k Q L M,k Q S E,k R A L,k B M L,k F I D,k A Q R,k E B M,k E I G,k J R R,k A I O,k G A J,k B M K,k I I F,k I I I,k J S J,k A E Q,k D Q I,k G L L,k E G L,k M K J,k B F E,k M K K,k J T T,k K A F,k A Q D,k Q D E,k R A S,k A Q B,k D B Q,k F J F,k F R A,k F R Q,k J R F,k G S M,k I Q A,k R A T,k J G M,k R B A,k A T B,k E F Q,k E I O,k E S I,k G G I,k M T G,k D T T,k G A S,k O E K,k G F G,k L A I,k L A J,k M T Q,k F A S,k E S R,k L A S,k K T S,k J L R,k F E J]), ([N I K M,P I L O,P E F L,N F G K,N F I L,P A B D,P D G K,P R S T,P M O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q G S,k Q S E,k Q T T,k D A G,k E B M,k E I G,k J S G,k A Q D,k I O D,k D Q J,k G S M,k I Q K,k I S A,k F Q M,k A B F,k A E J,k E J I,k A Q B,k D B Q,k D Q I,k B B I,k A B I,k J G M,k F R Q,k I O I,k B B F,k M T G,k E F E,k G A S,k O E K,k G F G,k G Q D,k L A I,k L A J,k M T M,k M T Q,k F I I,k F L T,k F G R,k L A S,k L I E,k L I S,k K A F,k J I A,k E E K,k J F F,k L M O,k E A E,k F K R,k J L S]),
  ([P I L O,N G J R,P G O R,P R S T,P M O Q,P E F L,P I L Q,N B D G,N F G K,N F I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k D A G,k F Q B,k B M L,k E I G,k J R R,k J F D,k G S M,k I Q K,k I S A,k D A F,k B M K,k D S I,k F G E,k E G L,k J I E,k R B D,k K A O,k L G S,k M J R,k E B D,k E E K,k O I S,k M K B,k M K D,k K A F,k G A S,k F L T,k F M B,k O E K,k L I E,k G F G,k A Q G,k K T D,k L A O,k L J M]), ([N G J R,P G O R,N F I L,P I L Q,P R S T,P M O Q,P E F L,N B D G,N F G K],[k A A G,k A A Q,k R B E,k F G K,k F K A,k M K D,k D O D]),
  ([N I L O,N D R S,N D J M,P E F L,P D G K,N Q S T,P I L Q,N G R S,N F I L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k D D Q,k F K A,k F K D,k F Q B,k F G K,k D O D,k O I S,k O L E,k M Q L,k I R Q,k L F T,k F M E,k E E K,k L J I,k I J Q]), ([N G M O,N F G M,P E F L,N F G K,N F I L,P R S T,P I L Q,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k B G K,k E D R,k E J K,k F I R,k F I S,k Q L M,k Q S E,k R A L,k D A G,k F Q B,k B M L,k F I D,k J R R,k D Q I,k G S M,k I Q K,k F J A,k D A F,k B M K,k D S I,k R B F,k F G E,k E G L,k Q G O,k B E S,k G Q K,k J O Q,k J I E,k G Q R,k O E K,k G G G,k G A S,k R B G,k O I S,k J B K,k M T G,k E B D,k I M O])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P G M O,P I L Q,P E F L,P D F G,N B D G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S D,k R A L,k D A G,k B M L,k F I D,k E B M,k E I G,k J R R,k G A J,k D A F,k B M K,k A E J,k D S I,k D Q I,k G L L,k F G E,k E G L,k I F D,k Q G O,k A Q D,k I O E,k G A A,k G L F,k I Q A,k L A L,k F R A,k A F Q,k K A O,k L G S,k G G G,k E B D,k E E K,k L F Q,k L G A,k I K B,k M O J,k L J K,k F M E]), ([P I L O,P G I L,N F I L,P I L Q,P R S T,P E F L,N B D G,N F G K],[k A A B,k A A J,k A A Q,k Q K R,k Q S D,k R A L,k B M L,k F I D,k J B K,k D S E,k B M K,k G A S,k E D Q,k E L A,k R B J,k M G O,k O E K,k G Q K,k M K D,k R B E,k D O S,k M M T,k D Q A,k F K K]),
  ([P I K M,P I L Q,P E F L,N F I L,P R S T,P E F K,N B D G,N F G K,N F K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S D,k R A L,k D A G,k B M L,k F A Q,k E B M,k E I G,k J R R,k G A J,k D A F,k B M K,k A E J,k D S I,k G L L,k F G E,k E G L,k I F D,k K A O,k L G S,k E G I,k E G J,k E E K,k R B K,k K A F,k D D M,k E D D,k E I S,k M K G,k A T M,k J O O,k G O S,k G G G,k R B G]), ([P I L Q,P E F L,N F I L,P R S T,P E F K,N F G K,N B D G,N F K L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S D,k R A L,k A S Q,k R B L,k B M L,k F I D,k E B M,k E I G,k J R R,k G A J,k B M K,k I Q T,k A E K,k D S I,k G L L,k E G L,k E J I,k E L A,k B M M,k I O E,k R B J,k K A I,k F R A,k R B I,k G S M,k R B D,k B F I,k J G Q,k D D M,k F G K,k E A F,k M T Q,k L G M,k J O R,k L M K,k E E K,k G G G,k I K I,k R B G]),
  ([P L O Q,P E F O,N E G K,P K Q S,P D G K,P A B D,P R S T],[k A A A,k A A B,k A A L,k A A O,k A A Q,k Q J O,k F Q B,k E I G,k O I S,k B R S,k L A I,k I O T,k A F Q,k O J Q,k G G G,k F M G,k L F T,k L J J]), ([P J R S,P E F L,P I L O,P G I L,N F I L,P D G K,P L Q R,P A B D,P R S T],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k D K D,k Q S E,k R A A,k D D L,k A O F,k E I G,k G A J,k O S Q,k I O B,k A E J,k G E L,k M K B,k I F D,k F L T,k L G T,k L I E,k E E K,k K A F]),
  ([P E F G,N B D G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k Q L M,k Q S E,k R A L,k R B B,k D A G,k F Q A,k F Q D,k B M L,k F A Q,k F I D,k E B M,k E I G,k G A J,k A E D,k D S I,k E E E,k E E F,k E E G,k E E I,k D A F,k B M K,k I Q T,k A E J,k A E K,k G L L,k E F M,k E G L,k B M M,k I F D,k K A K,k I O E,k D E K,k K A I,k L G R,k L G L,k R B M,k B I L,k D B J,k F G L,k F K E,k F K F,k F K G,k F L A,k F S B,k J S F,k L G M,k O I T,k E G K,k E E K,k K A F,k E D D,k E I S,k R B O,k F J T,k G A S,k R B Q,k M M E,k O E J,k G O M,k J O O,k F A S,k O I E,k G G G,k O K T,k L F S]), ([P G J R,P G K O,P J O Q,P O Q S,P D G K,P A D F,P R S T,P A B D,P B D F,P D E G,P F G R],[k A A B,k A A J,k B E R,k F A Q,k G B K,k K S F,k K B B,k G D G,k M D E]),
  ([P G K O,P I L Q,P G I L,P A B D,P D G K,P R S T,P I L S,P J O Q,P O Q S,P D E G,N D F G],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k Q S D,k R A A,k A J F,k K A S,k E A S,k E F M,k E K Q,k E I G,k A Q D,k G A J,k M M T,k A M R,k A J J,k B G Q,k R B S,k M M D,k G F G,k K T K,k L A J,k L A L,k F F E,k F R Q,k M G O,k B B Q,k G S M,k J A E,k Q E B,k J S T]), ([N F I L,N B D I,P R S T,P D G K,P G I O,P A B D,P G I L,N D F G,N G J O,N E F L,N E F I],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k A T B,k E S I,k E S J,k E S L,k L G I,k E F M,k F A Q,k E I G,k J S G,k J S Q,k E E S,k J B K,k M F E,k M G I,k E E K,k G E L,k B F J,k G A S,k K A F,k G B O,k R B T,k E D D,k B R M,k F A S,k M G O,k J A A,k O E J,k G S M,k E D T,k E L L,k G F G,k G O L,k J G J,k G R S,k G B M,k L A I,k M K G,k L S O,k O J G,k E I E,k K B I,k M E A,k F E J,k K O M]),
  ([N G K O,N E F K,N B D I,P R S T,P F I L,N E F L,P F G K,P A B D,P D G K,N E G K],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k A S O,k E D E,k F A S,k E I G,k B F K,k B R Q,k G A J,k E R G,k G E L,k B F J,k D E M,k D Q I,k K A K,k G S L,k J A A,k I O I,k E A S,k E F M,k J G A,k J G E,k E L L,k D K R,k J G D,k G B O,k A F B,k G B K,k G B M,k G S M,k L S D,k L S O,k Q D M,k J G J,k J I E,k E I L,k E J S,k G A S,k A B M,k A D D,k B I I,k O J G,k L S M,k M E A,k E B L,k K O O,k K O M,k F S K,k F E J,k L I B,k K B I,k E A O]), ([P D F J,P A B D,P D I K,P J M O,P G I L,N Q S T,N O R S,P F G K,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k F Q D,k G A J,k E B M,k B F K,k G L L,k K A K,k E F M,k G B K,k L S E,k L S G,k F R Q,k O J J,k F S R,k M G O,k G S M,k Q E B]),
  ([P I L Q,P A D F,P R S T,P D G M,P M Q S,P F J M,P G I L],[k A A B,k A A I,k A A J,k A A Q,k Q S D,k R A L,k E E A,k J A E,k G A J,k M G O,k G S E,k K S M,k M G A,k G K K,k M D D]), ([N B D G,N G J O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k R B R,k F Q D,k B M L,k E B M,k F O A,k G A J,k A S J,k E E D,k E R G,k E R I,k B M K,k D G M,k D Q I,k G L L,k A S I,k J R R,k J S F,k E G L,k E R L,k Q K E,k E E K,k A F F,k D T D,k A M Q,k A Q D,k I O E,k K A K,k G A A,k A J F,k K A F,k E A S,k E F M,k R D A,k A S L,k R D B,k R D D,k J T B,k J A E,k J A L,k R D E,k F E R,k F S R,k O I T,k O J F,k M D B,k K S G,k G D G]),
  ([N M O Q,P G O R,N G J T,P R S T,P E F G,P L Q S,N G J R,P F I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k M T E,k Q S E,k R B R,k D A G,k F Q D,k E M K,k E B M,k G A J,k D A F,k J K F,k G L L,k M K J,k F G E,k I K T,k F R A,k L G Q,k M J R,k E E E,k O J F,k J T T,k M T A,k F I R,k B T M]), ([P G K O,N I L Q,P A B D,P R S T,P B D G,P G I L],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q J O,k Q S E,k Q S T,k A B D,k G E A,k D A G,k F Q B,k F Q D,k B M L,k E K B,k E M K,k F I D,k A E G,k E I G,k F S R,k D A F,k B R K,k B M K,k G I G,k G D M,k G D Q,k G D S,k J F Q,k G E L,k O J J,k B L K,k B M M,k B M R,k M K L,k M K M,k K A F,k B S K,k M J S,k G R E,k G A D,k B S J,k M S M,k E O L,k F J J,k E L L,k R D D,k E L A,k E R L,k G B D,k Q L O,k R D G,k G S M,k M K O,k O E K,k A D S,k J G K,k G F G,k J F S,k K D M,k E I A,k E T G,k K D R,k F J T,k L G J,k E E E,k J R K,k K S T,k E T M,k L T T,k K D O,k E G B])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N L O Q,N F K R,P L Q S,N B D F,N G J T,P R S T,P L O R,N D J R,N D G K,N E F L,N B D L],[k E T M,k E I L,k L A E,k K Q A,k E G B,k M S M,k L T T]), ([P L O Q,P O Q S,P R S T,N G J T],[k A A A,k A A B,k A A O,k A A Q,k F Q B,k O I S,k O J Q,k B R S,k M S M]),
  ([N E F I,P D F K,P K O Q,N K M Q,N G J T,P R S T,N D G M,N B D F,N D G K,N B D L,N G J R,N F G O,N G M O,N I L Q],[k A A A,k A A B,k A A K,k A A L,k A A Q,k D K M,k Q L M,k Q S E,k R A L,k A L I,k E S J,k F Q D,k E E E,k E I G,k M K L,k F S R,k D E M,k J S D,k J R R,k L O G,k D S S,k E F R,k F S K,k B E B,k M K G,k F T B,k O E J,k R D K,k G F G,k E I L,k R D J,k K Q I,k K S T,k M T A,k E T E,k O J F,k K T T]), ([N F G K,N D G M,N G J R,N G J T,P G I L,P R S T,N I L Q,N D G K,P A B D,P D E G,N G K O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q K R,k Q S E,k R A L,k B F S,k E G M,k E L B,k E M O,k E R M,k F Q B,k E M K,k F I D,k A Q R,k B R M,k B R Q,k J T Q,k G A J,k Q L O,k B R L,k J F O,k G B D,k J S L,k D E M,k D Q I,k G S L,k M K K,k J G A,k R D L,k L G J,k B I L,k B I K,k F L A,k E G B,k K D B,k F L T,k M K B,k F J T,k O I S,k R D K,k Q O M,k F M G,k E E I,k L J G,k L M M,k M M E,k G Q D]),
  ([N I L Q,P G I L,P A B D,P B D G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q J O,k Q S E,k Q S T,k R D I,k D A G,k F Q D,k E M K,k A E G,k A Q R,k G D T,k F S R,k G A J,k B R Q,k F Q M,k G D Q,k G D S,k J F Q,k A Q Q,k E M O,k D Q I,k D E M,k G R J,k M K K,k G R D,k G S L,k B J K,k D K R,k E L L,k J G A,k B I T,k G S M,k J G K,k R D M,k A L I,k B F K,k J I G,k A M K,k E F T,k A L Q,k J F L,k G B K,k G B M,k E I A,k L S D,k Q D M,k K D D,k O J F,k E I L,k F S K,k M E A,k K O O]), ([P B D F,P G I L,P A B D,P B D G,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A B D,k Q J O,k Q S E,k R A A,k R D O,k B M L,k E K B,k E M K,k F I D,k A E G,k E I G,k G D T,k G A J,k B M K,k G I G,k G D Q,k J F Q,k G B D,k J R S,k G E L,k B M M,k M K D,k G R J,k A L G,k E K S,k E L A,k A T Q,k K A F,k D O D,k B J D,k M K G,k B F K,k E F E,k F S K,k E L L,k F T B,k G B K,k L S D,k L S G,k M G O,k G S M,k L S R,k J G J,k J G K,k J G S,k J I G,k K B L,k J F L,k F F E,k E I E,k L S E,k E K D,k L I F,k L S O,k O J G,k E E S,k I T Q,k K B I,k K Q G,k F E J]),
  ([N G M O,P G I L,P B D G,P A B D,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k A B D,k Q J O,k Q S E,k R A A,k R D O,k R D Q,k D A G,k F Q A,k B M L,k E M K,k A E G,k G D T,k M G O,k A E R,k D A F,k B R J,k B M K,k G D Q,k G D S,k J R S,k G S M,k J D K,k B L K,k M K D,k A T Q,k J G K,k J G T,k D O D,k E F E,k K D F,k K D K,k D O E,k E K E,k F L T,k F S K,k K D I,k B A F,k B G I,k G A S,k B M E,k F F E,k E F I,k E G E,k M K G,k M J S,k A J K,k A L Q,k L I I,k L O J,k E E G,k E F Q,k K D E,k K D L,k F A D,k B I R,k E S R,k Q O I,k B I Q,k J R D,k E G F,k F J J,k K Q F,k O J G,k M T A]), ([N F I L,P F L Q,N M O Q,P R S T,N G J R,P G I L,N L S T,N B D F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k Q S E,k R A L,k F K K,k E F Q,k D A G,k F J S,k E B M,k E I G,k G A J,k M M D,k D A F,k B M D,k A E K,k G L L,k M K J,k G M E,k M K E,k J S A,k E Q T,k F R A,k F K L,k B B F,k K A L,k E F E,k E S E,k A K J,k K A A,k K T K,k E E G,k L K O]),
  ([P G I L,P A B D,P B D G,P R S T],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k Q J O,k R A A,k R D O,k R D Q,k R D R,k B M L,k E M K,k E I G,k A A E,k G A J,k A E O,k A E R,k B M K,k G D Q,k G D S,k D Q I,k I F Q,k J S B,k M K D,k M K J,k M K O,k M R O,k M K K,k B F E,k F M B,k E Q T,k D Q A,k G A A,k E F T,k R D S,k A M L,k L Q A,k L Q J,k M M J,k L A F,k G F G]), ([N M O Q,N G J R,P R S T,N G J T,P D E I,P D F I,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k Q L M,k Q S E,k R A L,k D K R,k D A G,k F Q D,k E B M,k G A J,k D A F,k G L L,k M K J,k F G E,k F R A,k B L L,k K A G,k K A L,k M K E,k E I T,k F D I,k E S E,k E K J,k F K L,k M J S,k A G I,k K A A,k O J J,k D S I,k E E G,k F M E,k A B F,k L J O,k L K O,k M R M,k J Q J,k D M K,k G J F,k F D M,k M M B]),
  ([N J R S,N G J R,P I L O,N Q S T,N E G K,P J M O,P M O Q,P J K S],[k A A G,k A A Q,k O E K,k F M G,k G A S,k L Q M,k O A A,k B L B]), ([P D E F,P E F I,N G J T,P R S T,P A B D,N G I L,N I K O,P O Q S,N D G K,N G J R,N D G M,N G M O],[k A A B,k A A G,k A A J,k A A O,k A A Q,k A J B,k R A L,k J R D,k J T M,k E O F,k K D E,k E K R,k F G G,k F I D,k A I T,k B I F,k F J J,k J D K,k F A D,k B L L,k G B D,k Q O I,k O J G,k J B T,k M T A,k L R K,k K Q F,k E G F]),
  ([N F L O,N G J R,P R S T,P I L Q,P D F I,N K M Q,N G J T,N D G M,P D L O,N L O Q],[k A A A,k A A B,k Q L M,k R A L,k B K L,k F Q D,k F L T,k F M E,k K Q I,k Q M K,k M T A,k O J F]), ([P A B D,P B D G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A B D,k Q J O,k Q S E,k R A A,k R D T,k D A G,k E E B,k B M L,k E K B,k E M K,k F I D,k A E G,k E I G,k G D T,k G A J,k B E A,k E K R,k F G K,k F G L,k D A F,k B M K,k G I G,k G D O,k G D Q,k G D S,k J R S,k G E L,k D Q I,k B D T,k G B D,k F G E,k B M M,k F O D,k M K J,k A T G,k A T Q,k K A F,k M K K,k E F Q,k E E S,k E F E,k R E A,k D G K,k G S M,k M K O,k D E O,k A D S,k J G K,k D F O,k J G A,k K D F,k K D I,k K D L,k R E B,k B A F,k F F E,k G S K,k E F I,k M J S,k O A A,k A J K,k E I L,k G A S,k R E E,k L I I,k E E G,k Q O I,k R E D,k E S E,k E S R,k J T S,k M T Q]),
  ([P D F I,N K M R,P R S T,P B D G,N G J R,N E F I,N G J T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k R E F,k A J A,k D A G,k F Q B,k A L D,k B M L,k F I D,k A Q R,k E B M,k J S D,k A A E,k G A J,k D S M,k D A F,k O I S,k B M K,k A Q Q,k E B R,k E S I,k E S J,k D L A,k D Q I,k G L L,k E S E,k G A S,k D T K,k D L G,k K A K,k K A L,k R E A,k E R L,k D B Q,k M T M,k M T O,k I G J,k O E K,k J F M,k F R Q,k F F Q,k F F R,k J L E,k G J F,k K B T,k J Q G,k M K L,k K L S]), ([N F G M,N G M R,P D E L,N D K O,N D G K,N Q R S,N O R S,P F L Q,N G J R,P F L O],[k A A Q,k L R B,k L R A,k F F R,k F F Q,k K L S,k K B T,k M K L])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N E F G,P K O R,N D G K,N O R S,N F J R,P D E L,N G J R,P I L O],[k A A B,k A A G,k A A J,k E R G,k B M L,k M K B,k B M K,k F F Q,k E R L,k K B T,k L S E]), ([P E L O,N D K O,P I L Q,N K M R,P D E L,N Q R S,N O R S,N F G M,N G J R,P F L O,P B D I,N B J M,P B D G,N B J R,N I K O,N G M O],[k A A O,k K D S,k K D J,k J L E,k J L F,k J Q A,k M T O,k R E I,k F M B]),
  ([N I K O,P I L Q,P R S T,N K M R,N G J T,N G J R,N B J M,P B D G,N B J R,N G M O,N D F L,N F J R],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S D,k R A L,k R E F,k F Q B,k F Q D,k A Q R,k E B M,k J L E,k A A E,k F R Q,k D S M,k D S Q,k D T A,k O I S,k A Q Q,k A E B,k D D Q,k E M A,k G A S,k D T K,k R E J,k J Q G,k J L G,k F I R,k L O J,k O E K,k A M B,k G M E,k D T I,k K T L,k R E K,k B D F,k F F Q,k F F T,k L R A,k O J F,k M T A]), ([P I K O,N B J R,P B D G,N O R S,P D E L,N E I L,N F J R,N Q S T,P B D F,N B J M,N D J M,P D E F,N G J R,N G M O,P F I K],[k A A A,k A A B,k A A G,k A A Q,k L O I,k L S L,k F Q B,k F Q D,k J L B,k F F E,k O J J,k E K R,k B B M,k D Q B,k F F T,k K A R,k D Q A,k L S J,k F E G,k K J R,k M M T,k J Q B]),
  ([P M O Q,N D F I,N G J R,P R S T,N K M R,N G J T,P B D G,P F I K],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k R E F,k F Q J,k F Q B,k M K O,k I G J,k I Q K,k J A E,k D S I,k D S K,k D S M,k D S S,k O I S,k A I E,k J L E,k B J D,k J R T,k A E B,k G A S,k E A I,k J K J,k E D T,k F D Q,k O E K,k G J F,k G R S,k R E M,k F R Q,k R E L,k R E J,k E L J,k J L G,k L O J]), ([P E F G,P B J R,P B D G,N G J R,P R S T,P I K O,P F I K,P A E F],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A K,k R E F,k F Q D,k F I D,k E B M,k G M S,k I T S,k G A J,k D S I,k D S M,k J F M,k B D Q,k D K F,k G L L,k G J F,k M J S,k D M L,k J T T,k O J J,k G A Q,k L O I,k F F T,k M M J,k I B J,k K J K]),
  ([N M O Q,N E F I,P B D G,N G J R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A K,k R E F,k D A G,k F Q D,k A S I,k D M O,k B M L,k A Q R,k E B M,k A A E,k G A J,k D S K,k D S M,k D A F,k G A Q,k B M K,k A Q Q,k G A M,k G L L,k M K J,k J R T,k E S E,k F A G,k D T K,k M K K,k E K L,k F L E,k F R A,k D K R,k A F S,k K A G,k E D G,k F D I,k A D K,k M J S,k O J J,k F E B,k F F T,k K M A,k J O S,k J Q I,k R E Q,k E R G,k E R L,k M G O,k B F G,k I B J,k I F Q,k K J K,k E A D,k M B S,k G I F]), ([P K M R,P I L Q,P D E I,N D J R,P D E L,N K M Q,N G J T,P R S T,P B D K,N B J R,N G J R],[k A A A,k A A B,k A A G,k A A I,k A A O,k Q L M,k R A L,k J Q F,k D A G,k B R S,k G A J,k K L Q,k D A F,k M S M,k M K J,k F F T,k F G E,k O A T,k M J R,k K T F,k F D E]),
  ([N K M R,N E F I,P R S T,N G J T,P B D G,N G J R],[k A A A,k A A B,k R E G,k R E R,k D A G,k R E O,k D A F,k E L G]), ([N B J R,P K M R,N E I L,P R S T,N G J T,P D E L,P D E O,N K M Q,P B E I,P B D K,N G J R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k Q L M,k Q S E,k R A L,k A J O,k J Q F,k D A G,k F Q B,k E B M,k B R S,k J Q K,k G A J,k K L R,k D A F,k M S M,k M K J,k F G B,k F G E,k E Q T,k K F K,k O J Q,k A G M,k O E K,k F F Q,k F D Q,k G M E,k M K B,k R E S,k E K A]),
  ([N E F I,N G J T,P R S T,N G J R,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k R E F,k R E R,k R E T,k D A G,k A S I,k A Q R,k G A J,k A A S,k D S K,k D S M,k D S Q,k I G J,k J D D,k I B D,k D A F,k A Q Q,k D K T,k D Q I,k J R T,k B M M,k F A G,k D T K,k D L O,k M K K,k D T T,k A I E,k M J T,k R F A,k E A I,k F S B,k G J F,k M M G,k O E K,k K J E,k F G B]), ([N I L Q,N B J M,N A B D,P E F I,N O R S,N G J R,N F I Q,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k B I K,k F S R,k D A G,k F Q B,k F Q D,k F G L,k G A J,k D S I,k D S K,k D S M,k D A F,k O J J,k D Q I,k M K J,k J R F,k J R R,k J R T,k B L K,k M K K,k F J F,k E B T,k M J S,k Q O M,k J F I,k O I S,k J L F,k F D Q,k K D S,k M K B,k F F Q]),
  ([N I K O,N G J T,P R S T,N G J R,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k R E F,k R F B,k F J E,k F Q B,k F G G,k A E G,k E B M,k F R Q,k G A J,k D S I,k D S K,k D L O,k D Q I,k G L L,k M K J,k J R B,k J R F,k J R R,k A I T,k J R T,k M J T,k M K K,k K A F,k D E M,k A B T,k F J J,k F J L,k B I G,k Q O M,k R E A,k I G F,k M K L,k D F K,k O I S,k I G J,k M K O,k E A I,k E T M,k F D Q,k J L E,k R F D,k R E B,k K D B,k G J F,k G R S,k R E L]), ([N G J T,N G J R,P R S T,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A L,k R E F,k R F B,k R F E,k D A G,k F J E,k F Q D,k E M K,k A Q R,k E B M,k G A J,k A A S,k D S I,k D S K,k D S M,k D A F,k I A G,k D Q I,k G L L,k M K J,k I I M,k J R R,k J S K,k A I T,k F G E,k B M M,k M K K,k K A A,k M T T,k D T M,k B I A,k B L L,k B L R,k M J S,k R E A,k G A D,k M K E,k M K G,k F L K,k O J J,k I G J,k O E K,k B I O,k B K F,k F F T,k A I E,k F K R,k J L J,k K K G,k E A I,k E B S,k G J F,k J F I,k J Q E]),
  ([N G J R,P B D G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A K,k R E F,k R F F,k D A G,k F Q B,k B M L,k E M K,k F A Q,k F I D,k A E G,k E B M,k D S E,k G A J,k D S I,k D S K,k D S M,k D S R,k D A F,k B M K,k I A G,k L O E,k G L L,k M K J,k I I I,k J R T,k B M M,k K A F,k A S J,k E R I,k E R L,k A S L,k E S E,k R E R,k M K G,k K A K,k E T E,k I G J,k J A E,k M K O,k F T B,k A E R,k A I E,k J L E,k B J B,k O E K,k E A I,k K O S,k E D T,k G J F,k I T I,k G R S,k O J Q,k R E M,k F D Q,k F R Q,k R E J]), ([N K M R,N I K O,N J R S,P J K O,N D J M,P D E I,N Q S T,N M R S],[k A A B,k A A Q,k F R J,k D E G,k K A G,k O I S,k F D I,k G A S,k O E J])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P O Q S,N I K O,P D E I,N D J M,N K M O,N J R S,P J K O,P J M O],[k O E J,k O E K,k F D I,k F R A,k K A G]), ([N I K O,P F G K,N Q S T,N F R S,P G I L,P D E O,P D E I,N D J M,N K M O,N J R S,P J K O,P J M O,P B D G,N M R S],[k A A B,k A A L,k A A O,k A A Q,k R F J,k R F I,k D E G,k J R T,k F G B,k G A S,k I B D,k J B K,k K J E,k F D T,k M B R,k O L E]),
  ([N I L Q,N J R T,P J M O,N K O S,N K M O,N E I L,N Q S T],[k A A A,k A A B,k F E B,k F E D,k F Q D,k O I T,k O K T,k O I E]), ([P B D G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q L M,k Q S E,k R A K,k R E F,k R F G,k D A G,k B M L,k E E A,k E M K,k F A Q,k F I D,k A E G,k E B M,k G A J,k D S I,k D S K,k D S M,k D S Q,k D A F,k B M K,k G S G,k A O O,k I A G,k I A S,k K S F,k D G R,k D Q I,k G L L,k I I F,k J R T,k I B S,k B M M,k O I G,k Q K E,k A S J,k E R G,k E R L,k D E K,k G A A,k E S E,k B F K,k I S O,k K A K,k A E R,k I A E,k M B S,k R F K,k I T S,k M B T,k G A D,k R F L,k O E K,k M Q L,k M G O,k F F T,k I B J,k K J K]),
  ([P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k Q S E,k R A L,k R F M,k F A Q,k G A J,k R B R,k R D F,k D G R,k A S J,k D G Q,k A S I,k I J J,k E E K]), ([N J R S,P G I L,P A B D,P D G K,N Q S T,P J M O,P G K O,N D J M,P D E G,P M O R,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k R F O,k D G R,k O E L,k F Q D,k F A Q,k F I D,k E I G,k J S F,k J S G,k I O E,k J T G,k K A F,k F O E,k O F O,k O F T,k D G Q,k O F R,k D S D,k A M Q,k O F L,k E I S,k K S F,k O J R,k G E T,k I J J,k D R I,k D S A,k G G K,k K L M,k M G I,k E Q R,k F T R,k F B F,k F K G,k D I M,k D L J,k L G J,k G A B,k O F Q,k D T L,k I E A,k E R L,k I M A,k R D D,k E F M,k E L O,k G D G,k M D B]),
  ([P B D F,P M O R,P O R S,P D G K,P G K O,P A B D,P D F J,N A J M],[k G B L,k J G J,k M A K,k K B M]), ([P M O R,N M O Q,P J M O,N D J M,P I K O,N Q S T,N B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k R F O,k D Q G,k D A G,k F Q D,k G A I,k B M L,k E B M,k E I G,k D A F,k B M K,k A E J,k A E K,k F G E,k E G L,k I F D,k J S A,k B L R,k A Q D,k I O E,k I O I,k B B F,k B L Q,k D B Q,k F E R,k Q D E,k E F E,k K A O,k L G S,k A B F,k E G I,k E E K,k G I L,k K A F,k R F Q,k E I S,k G F G,k L A J,k L A L,k G A E,k F B S,k F I R,k M G O,k G S O,k J A F,k J G O,k J S R,k R F R,k E F M,k K A K,k E R L,k J L G,k D T L,k D T Q,k L G J,k F K E,k F K G,k O K Q,k O L J,k O I L,k G F J,k L E D,k L E L,k O J L,k L L I,k F M I]),
  ([N I L Q,P G L Q,P A B D,P I K O,P E F G,N D J M,P D G K,N K M O,N L Q R,N Q S T],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k Q O L,k D B Q,k E K I,k E O O,k F K E,k F M K,k F S O,k F S Q,k F S R,k F Q G,k F Q A,k F Q B,k F Q D,k F I D,k E I G,k J S G,k A Q D,k M L L,k D B F,k D B I,k O I T,k A E K,k B L J,k J K O,k K F J,k L O R,k D G T,k K A I,k A K B,k J E K,k G F A,k L G L,k L G O,k E E E,k A L J,k I I G,k J T T,k K A D,k M O F,k F I R,k I Q D,k L E M,k O L A,k G F J,k E T I,k O I O,k K L J]), ([P D E F,P I L Q,N B D F,N G O Q,P I K O,N B D G,N D G I,N D J M,P F K M],[k A A B,k A A G,k A A J,k A A L,k A A O,k D T D,k E G G,k E G I,k K A D,k E F M,k B M L,k F I D,k E I G,k M F B,k J S B,k K A K,k B M K,k B F E,k E R L,k E I Q,k I I D,k J K D,k M G I,k E S E,k G E S,k K F T,k K G M,k L Q D,k E F Q]),
  ([N G J S,P J O Q,P A B D,P D G M,P M Q S,P Q R S,N E G M,P E F L,N Q S T,P G I L,P I L Q],[k A A B,k A A L,k A A Q,k M O J,k E I G,k J S F,k F M E,k A O B,k L J K,k M O M,k I Q E,k L E O,k F S T,k G F J,k O I O]), ([N D J O,P E F L,P D G M,N D J R,N L Q R,N L M Q,P A E G,P A B D,N Q S T,P G I L,P I L Q,P G M O,P D E G,P D G O],[k A A B,k A A J,k A A O,k A A Q,k R F O,k G A Q,k G E D,k K G G,k A O K,k B M L,k F A Q,k G B A,k M G I,k B M K,k R G B,k E G L,k G O O,k I O J,k O I O,k F M D,k F T T,k L J K,k I Q E]),
  ([N K M O,N D J R,N Q S T,N B D F,P I K O,N B D G,N D J M,N M O Q,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k D B Q,k Q O L,k D K S,k E Q T,k F L E,k F T F,k D A G,k F Q D,k F Q E,k E F M,k D M O,k B M L,k E I G,k O I R,k G A A,k Q D E,k D A F,k O I Q,k J S B,k K A K,k B M K,k A E K,k F G E,k G B A,k F I O,k F I I,k E G L,k E R L,k K A I,k K A O,k A Q A,k A Q G,k R F T,k E G I,k I Q I,k L G M,k M G A,k M G O,k R G A,k E E K,k D I J,k E E E,k E E G,k K A F,k L G L,k E D D,k R G D,k A F O,k G F A,k D G T,k O E I,k F T R,k O J A,k G G F,k F K I,k L F L,k M J Q]), ([P G I L,P I L Q,P D G K,N D O S,N G M Q,N J O S,N D J M,P E F G,N J O Q,N Q S T,N G J R],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k M G I,k F O S,k M K D,k F Q E,k E K B,k F I D,k M F O,k E I G,k M G A,k G B A,k J L O,k I I D,k A E J,k O E G,k O E I,k I L K,k E E E,k I F E,k M J Q,k L L A,k L G O,k F K J,k F I J,k O L F,k L F J]),
  ([P I L Q,N J O S,N D J M,N K M R,N K M Q,N B D G,N D O S,N G M Q,P E F G,N J O Q,N Q S T,N G J R],[k A A A,k A A B,k A A G,k A A J,k A A O,k R F O,k D A G,k B M L,k D A F,k B M K,k F G E,k E G L,k L F I,k R G F,k E G I,k K A O,k F R F,k M T O,k G B A,k O A Q,k O E I,k F G T,k K K R]), ([N L Q R,P L Q S,P E F G,N J O S,N I L Q,N F G L],[k A A A,k A A B,k A A J,k A A K,k A A L,k F K E,k F I O,k D A G,k F I D,k E I G,k M L R,k F Q O,k A E J,k I I D,k I F B,k E E E,k B B F,k L G L,k E F E,k A J S])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P J R S,N B D F,N B D G,N Q S T,N D J M,P I K O,N M O Q,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k R F O,k Q O L,k F Q D,k E F M,k D M O,k D M R,k B M L,k F A Q,k F I D,k E I G,k B M M,k J S B,k K A K,k G A Q,k G A R,k B M K,k I L S,k A E K,k E G L,k E R L,k K A I,k A Q D,k I O J,k I O K,k Q D E,k G F G,k R G E,k G L A,k I O F,k K G S,k G A L,k A F O,k A R L,k G E S,k G F A,k G G F,k L F I,k L F L,k R G G,k F G L,k F S R,k J S F,k L G M,k R G I,k E B E,k E E K,k O J L,k I J O,k F M I,k F T E,k E I S,k M J D,k G G J,k I D T,k D T L,k D T Q,k L G J,k L L I,k F K G,k L F K,k O L J]), ([N J R S,P M R S,N D J M],[k R F O,k D I M,k E Q S,k L D O,k A R F]),
  ([P L Q R,P B D F,P D G K,P A B D,N G J M,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k R F O,k F Q D,k D M R,k F I D,k J S G,k O I Q,k G A R,k G B D,k I O F,k K F M,k E K T,k E L A,k O M B,k G D E,k L O S,k F T E,k G B J,k M I K,k J T B,k M B M]), ([N J O S,P Q R T,N E G K,P J M S,P D G K,P K Q S,P A B D,P B D F,P G L Q,P L Q S,P F L Q],[k A A B,k A A J,k A A K,k A A L,k A A O,k M L R,k L T O,k F A Q,k F I D,k E E L,k J S G,k G B J,k G B D,k K F L,k J T B,k E L A,k G D E,k G D F,k M B F,k M B I,k M E J,k F B D,k O K M]),
  ([P O S T,P M O S,P D G K,P G K O,P A B D,P B D F,P E K M,P J M O],[k A A O,k G S R,k J A I,k J G J,k J T B,k K B M,k G B M,k M D T]), ([N F J S,P Q R T,N O S T,N E G K,P F I K,P I K O,P F G K,P K Q S],[k M A J,k M A E,k O L A,k F B D]),
  ([N I L Q,P B D F,P A B D,P J M O,N E G K,P D G K,P I K O,N M O Q,N G J M,N Q S T,N L Q R],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k A J I,k F S R,k F E A,k F K E,k F S O,k F S Q,k M T S,k D A G,k F Q D,k F Q F,k F L O,k F I D,k E E L,k E I G,k J S G,k J R T,k F A T,k D A F,k D K K,k G B Q,k G B D,k J R S,k E E T,k B I B,k E M B,k E L A,k F B M,k B A O,k M L L,k R G M,k G F A,k K G S,k B B S,k O I T,k R G O,k R G Q,k G B L,k J S T,k K A T,k J A M,k K L M,k F B D,k O J T,k O L A,k M E S,k L D S,k G D J]), ([P M O S,P Q R S,P G M O,P D G M,P I L Q,P A B D,P B D F,P F G M,P J M S],[k A A B,k A A G,k A A L,k A A Q,k A Q J,k G B E,k M A G,k D G T,k E I G,k E K R,k G B L,k G F A,k K B E,k A O K,k J A M,k M G I]),
  ([P J O S,P Q R S,P A B D,P B D F,P D G K,P G K O,N E G K,N M O S,P I L Q],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k G E A,k G A L,k A O F,k E B M,k A E M,k I O A,k G M B,k E J E,k K G S,k M G I,k O J B,k G T B,k J A M,k F B D,k J J B,k K B B,k K I Q,k G B L,k M A L]), ([N M O Q,P I K O,P J M O,N Q S T,N D J M,N B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k R F O,k Q O L,k R F S,k D A G,k D M O,k B M L,k F A Q,k E I G,k B M M,k D M R,k D A F,k G A Q,k B M K,k A E K,k G A R,k F G E,k E G L,k J S A,k K A I,k R G K,k B L R,k A Q D,k I O J,k B B F,k R G J,k B L Q,k Q D E,k E F E,k A E M,k A E Q,k A B A,k R G L,k E J E,k J S Q,k K A S,k G B A,k L G M,k E E K,k K A F,k E I S,k R G R,k M G A,k M G O,k D I J,k D I I,k R G S,k G A L,k R G T,k D J E,k O E I,k M G I,k F F A,k B E M,k J M I,k G B J,k G I E,k J S T,k M B L]),
  ([N D E F,N D J S,P D G K,N I L Q,P F Q R,N E G K],[k A A A,k A A B,k A A J,k A A K,k R F O,k F Q D,k A T J,k E E E,k E E J,k L G L,k L L I,k F K G,k L E L,k O L J]), ([N D J S,N I M O,N D J M,P D G K,P J M O,N D G I,P L Q R,P I K O,N G M O,P E F G,N I L Q,P F Q R,N E G K,P M R S],[k A A B,k A A L,k A A O,k A M Q,k R I B,k A Q D,k J S I,k J R R,k J T T,k L E Q,k L O I,k L R B,k E S E,k E B T,k R A O]),
  ([P I K O,N Q S T,N D J M,N B D G,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k R I A,k D A G,k B M L,k F A Q,k E I G,k B M M,k D Q J,k G S M,k I S A,k J A E,k J D K,k J E K,k D A F,k B M K,k D Q I,k B J D,k D B Q,k F M I,k G A F,k G B A,k F G E,k E G L,k E L L,k B L L,k J B D,k J B F,k K A O,k L G S,k A M R,k A Q D,k J B Q,k Q D E,k G A D,k E G I,k E E K,k I Q A,k Q E B,k O E K,k K A F,k E F M,k G F G,k I J M,k K A K,k L A I,k L A K,k M K D,k E R L,k G A B,k F B F,k R I D,k G F J,k O I K,k D M B,k D M D]), ([N J S T,N F G M,N I L Q,N G M O,N L O Q,N G J S,P J M O],[k F I R,k O I K,k D O K,k F S J,k D O J,k L O J,k F K G]),
  ([P D E F,P M R S,N B D F,P I Q R,P L Q R,N I L Q,P A B D,N G M O,P J M O,P D G K,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k F Q B,k E F M,k F G L,k F I D,k E I G,k J R R,k J S G,k A Q D,k I O K,k K A K,k J S F,k O I S,k E D Q,k E R L,k I I G,k J T T,k F I R,k R I F,k G S M,k G F J,k J I E,k L E Q,k A B Q,k L Q T,k L R B,k E B A,k E B T,k J S D,k J F K,k E S J]), ([P M R S,P M O R,P D I L,P J M O,P D G K,N I L Q,P A B D,P F Q R,N B D F,P I Q R,P L Q R,N G M O,N D J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k R F O,k R G K,k R I G,k F Q B,k F Q D,k F G L,k E I G,k I O K,k J T G,k E E E,k E E G,k A E K,k G F G,k O I S,k K A I,k L G L,k L G M,k F J T,k F K G,k E E K,k L A R,k K A F,k G A T,k R I B,k G F J,k O I L,k F M A,k O K Q,k L I E,k I O Q])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N G M O,P F Q R,P J M O,P A B D,P D G K,P D I L,N I L Q,N I K O,N B D F,P I Q R,P L Q R,N D J M,P G I Q],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k R F O,k B M J,k M J O,k E F M,k F I D,k E I G,k J S G,k J T G,k I O E,k R I I,k K A K,k A E K,k D E K,k G A B,k E R L,k K A I,k G L B,k L A I,k L G M,k G F G,k E E K,k F O E,k O F M,k O F O,k A B O,k I I F,k F J M,k F R E,k E A J,k I R I]), ([N J R S,P G K O,P G I L,P D G K,N Q S T,P J M O,P A B D,N D J M,N I K O,P O Q T],[k A A I,k A A K,k R F O,k R G K,k O F O,k G A R,k F S G,k D M R,k I R O,k R F Q,k E E K]),
  ([N Q R S,P L Q R,P G I Q,P A B D,P D G K,N I K O,N Q S T,P J M O,N D J M,P D I L,N I L Q,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k B M J,k F Q D,k E F M,k F A Q,k F I D,k E I G,k J S G,k A Q D,k J T G,k F M I,k F T E,k K A K,k A E K,k R I J,k E R L,k K A I,k B R M,k I Q A,k L G M,k G A I,k E E K,k R I K,k K A F,k G F G,k E I S,k L A J,k L A L,k D D G,k O I Q,k F S D,k I O F,k K G S,k G A L,k A F O,k A R L,k G G F,k M J D,k L F K,k G G J,k I D T,k L L I,k D T Q]), ([P L Q R,P A B D,N I K O,P J M O,P D G K,P G I Q,N Q S T,N D J M,P D I L,N I L Q,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k R I L,k F Q D,k E F M,k E I G,k J T G,k D R M,k O M B,k O J L,k K A K,k D E K,k D R L,k I O F,k L E I,k J E F,k O I Q,k G F J,k F I I,k O I L,k I O Q,k F R R]),
  ([N I L Q,N B D F,P J M O,N Q S T,N D J M,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k F S R,k Q O L,k R I E,k F Q D,k E F M,k F G L,k B M L,k F I D,k E I G,k B M M,k J S B,k K A K,k J S F,k B M K,k A E K,k A F F,k D T D,k E G K,k B F E,k E G L,k E R L,k K A I,k E I A,k E F T,k A Q D,k R I M,k D O R,k F K E,k F S Q,k R G I,k J E K,k L G L,k G F A,k E E E,k K G S,k I I G,k J T T,k F L E,k O I T,k F I R,k K A D,k L E M,k G F J,k M R B,k O I O,k O J T,k K L J,k E T I]), ([P I K M,P K Q S,P A B D,P I L Q,N G O Q,N B D F,N E J M,P F I K,N D J M],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k L G Q,k K A L,k E F M,k B M L,k F I D,k E I G,k E E E,k E F Q,k J S B,k K A K,k B M K,k L Q D,k B D T,k E R L,k I I D,k K F T,k M G I,k G E S]),
  ([N L Q R,P A B D,N B D G,N Q S T,N D J M,N B D F,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k R I E,k R I O,k E F M,k B M L,k F I D,k E I G,k D O D,k G B A,k B M M,k K A K,k B M K,k A E K,k D M Q,k D O E,k J E K,k D E K,k E D Q,k E G L,k E R L,k J S A,k G A R,k D M L,k J E F,k A Q D,k B B F,k I O K,k R G K,k G A Q,k D D F,k F I I,k F J J,k A Q B,k E F E,k G Q K,k I O J,k D A K,k F S B,k A Q G,k A K J,k F Q T,k I Q I,k A K B,k G F E,k R I Q,k F R A,k F R F,k I O F,k K G S,k I Q E,k G A L,k A F O,k A R K,k G F A,k G G F,k R G G]), ([P J R S,P L Q R,N B D G,P I L Q,N D J M,P D F G,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D A G,k B M L,k F I D,k E I G,k D A F,k B M K,k I L S,k G F G,k F G E,k E G L,k M K D,k L A I,k E G I,k M T O,k K A O]),
  ([P A B D,N B D F,N B D G,N D J M,N Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k R F O,k Q O L,k R I E,k R I O,k R I R,k E F M,k B M L,k F I D,k E I G,k B M M,k D A J,k K A K,k R I S,k B M K,k D E K,k M T L,k F O E,k O F O,k R G K,k E G L,k E R L,k O F M,k G E T,k G A B,k I I F,k F J M,k K G S,k E E E,k F R E,k I R I]), ([N B D F,N Q S T,N B D G,N D J M,P J M O],[k A A I,k A A O,k A A Q,k R I T,k D T E,k Q D E,k I O I,k I O J,k D Q I,k G A Q,k O M A,k D M L]),
  ([P I L Q,P K Q S,P F G K,P B D F,N E G K,P G I L,P J Q S,P A B D,P D G K,P F G M,P J M O,P M Q S,N G J R,N G J M],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k R F O,k M K D,k M G A,k F A Q,k M F O,k J S G,k A Q D,k B M M,k G B A,k D I G,k E I S,k D E K,k J E K,k J E F,k M G O,k F A S,k R G S,k G A L,k R G T,k D J E,k O E G,k M G I,k F B D,k J M E,k L F J,k G G F]), ([N L Q R,P L Q S,P D G K,P J M O,P B D F,P A B D,P F G K,N I K O,N E G K,P K Q S,N G J M,N I L Q,N E G L],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k D O R,k A J I,k F S Q,k F B M,k F Q D,k A E D,k E I G,k B M M,k J E K,k M L L,k J R R,k D E K,k E T Q,k J E F,k R G M,k F A S,k G F A,k K G S,k F E R,k O I T,k R G O,k F R S,k L E A,k M A D,k M B G,k G D J,k G B L,k G D E,k M F A,k J S T,k K I Q,k M E S,k F B D,k O J T]),
  ([P Q R S,P M O R,P D G K,P B D F,P A B D,N E G K,P J M O,P O Q S],[k A A O,k A A Q,k D R L,k I O E,k G S O,k J A F,k D E M,k J T B,k J E F,k R F R,k F A S]), ([P G K O,P M O R,P B D F,P D G K,P A B D,P J M O,N D J R],[k A A O,k R F O,k L A J,k G A E,k G S O,k J A F,k R F R,k J T B]),
  ([P J R S,N E G K,P F G K,P B D F,P A B D,P A B F,P D G K,P J M O,N G J M,N I K O,N B D I,N Q S T,P G I L,P F G M,P G I O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k D A J,k F Q B,k F A Q,k E E L,k E I G,k J S G,k B F J,k B M M,k I J M,k J R S,k G F G,k E D D,k G B O,k D E K,k M K G,k L A I,k D A R,k D D D,k F T B,k O I S,k F Q T,k F S B,k D M L,k G F E,k G A Q,k K M Q,k R J B,k E I A,k F S R,k R J D,k R G L,k R J E,k R J F,k F T E,k F A S,k D K R,k J A A,k G S M,k B J A,k E J Q,k E L L,k J I E,k B I T,k G G S,k G B L,k A B M,k L S O,k K B K,k F D Q,k F S J,k J R I,k O L K,k E A Q,k M A F,k L L J]), ([N Q S T,N D J M,P J M O,N B D G],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k R I E,k R J A,k B M L,k B M M,k A E B,k A E M,k A E Q,k B M K,k D E K,k A G K,k E A D,k E J E,k E J F,k J K E,k E G L,k E J I,k A G J,k J S F,k A S I,k J S Q,k A F E,k D T D,k E E K,k K A F,k R J G,k O F M,k F B B,k I O O,k R I K,k F R O])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P I L R,N J O Q,P O S T,P G I L,P B D F,P M R S,P F J M,N L Q R,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k D D T,k M I I,k F J E,k F A Q,k A E D,k M G I,k G T S,k M B M,k J R B,k I A D,k A S I,k K F L,k E E K]), ([N D F J,P B D F,N D J M,N B D G,P A B D,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k A E M,k R J I,k E L L,k F Q E,k B M L,k A E B,k B M M,k E J E,k D S F,k B E G,k B M K,k J K E,k B J D,k D R R,k D S G,k O O G,k E G L,k A S I,k B J O,k D R S,k J A F,k E E K,k J A M,k J A I,k D M R,k R G L,k J R S,k G A R,k F B M,k R J J,k F S S,k O J A,k G L A,k K F M,k G D B,k G D F,k L Q K,k O J E,k D R F,k J A K,k D R E,k K K T,k M E J,k E B J,k M L M]),
  ([P B D F,P A B D,P J M O,N D J M,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k R F O,k Q O L,k A E M,k R J I,k R J K,k F Q E,k B M L,k A E B,k B M M,k E J E,k E J G,k D S F,k G B J,k G B K,k G B M,k B M K,k J K E,k D E K,k D R R,k D S G,k J E L,k F L D,k E G L,k E J I,k A S I,k J E G,k D R S,k L O S,k E E K,k F E R,k K A F,k F A S,k B F R,k R G O,k B E M,k M D Q,k O J A,k M Q K,k F S S,k D D R,k M J B,k R G T,k D J I]), ([N J O S,N G M R,P F L R,N D J Q,P E F G,P I L R,P G I L,P I L Q,P J M Q,P Q R S,P J Q S],[k A A B,k A A J,k A A K,k A A L,k O E I,k D J E,k F I D,k M F O,k E I G,k M J Q,k M G I,k A E K,k I I D,k K M K,k E E G,k L G M,k L L K,k E E K,k K M J]),
  ([P I L R,P G I L,N B D F,N G O Q,N B D G,N D J M,N M O Q,N M O R,P A B D,P Q S T,P M R S,N G J Q,N L Q R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k M J M,k R G K,k M J I,k D D T,k E F M,k F S E,k B M L,k F I D,k E I G,k J S F,k D S F,k G B A,k M I I,k B R M,k D J Q,k M G A,k K A K,k B M K,k A E J,k G F D,k D J S,k J D S,k E D Q,k E G L,k E R L,k I F F,k D J T,k A Q D,k L G T,k G F J,k G Q L,k E E K,k L E Q,k M O K,k F M F,k R J M,k A R M,k K G G,k K G S,k L L K,k L L L,k F L E,k F R A,k E E G,k E E S,k R G A,k K A G,k F D I]), ([P G I L,N M O S,N L Q R,N D J M,P Q S T,P A B D,N B D G,N B D F,N G O Q,N M O Q,P M R S,N G J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k D Q L,k F Q E,k E F M,k B M L,k F I D,k E B M,k E I G,k J S F,k G B A,k B M M,k R J O,k J S B,k K A K,k B M K,k A E K,k A F F,k F S S,k F I O,k E G L,k E R L,k K A I,k E I B,k O J A,k L G M,k G L A,k K G S,k E E K,k A D I,k G F A,k G F B,k A B O,k I J O,k G M I,k K O K,k O J E,k O G Q,k K K T,k K L A,k E B J,k F K E,k M L S,k L G J,k I I D,k E A J]),
  ([P D G I,P A B D,P Q S T,P D G K,N D J M,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k R F O,k D A G,k G A I,k E B M,k E I G,k D S F,k D A F,k D R S,k D S G,k F G E,k K A O,k F R A,k K G S,k A D I,k A F O,k G F A,k G M I,k G G F,k K O K,k L F I,k F R F,k O A Q,k O E I,k F G T,k K K R]), ([P A B D,N D J M,N B D G,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q O L,k R J I,k R J L,k F Q D,k F Q E,k B M L,k F I D,k E B M,k E I G,k B M M,k D S F,k E F M,k B M K,k A B F,k A E K,k D E K,k D R R,k D S G,k J E L,k O O G,k K A K,k E G L,k J S A,k K A I,k J E G,k D R S,k E R L,k A Q D,k R J R,k B B F,k F I I,k E G I,k E F E,k A Q G,k I O Q,k I O S,k L G M,k A Q F,k I Q I,k D K G,k O J O,k E E K,k A K M,k D M Q,k K A F,k I L K,k G A R,k E I S,k L K T,k R J Q,k G I M,k G S R,k I Q D,k F B S,k F I R,k M G O,k J G O,k J L G,k F K E,k D T L,k L G J]),
  ([N D J M,N B D G,P J M O],[k A A B,k A A L,k A A O,k A A Q,k R F O,k R J I,k R J S,k A Q R,k D S F,k D T E,k D T G,k Q D E,k A Q Q,k D S G,k J E L,k A Q B,k K O K,k D T K,k D K S,k I D M,k J M D]), ([N B D G,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k R F O,k R J T,k D A G,k F D D,k F I D,k E B M,k E I G,k A R D,k D A F,k G L L,k G L M,k G E L,k G L T,k F G E,k D M R,k G A L,k A A S,k D S I,k D S J,k D S K,k D T D,k D T F,k G A R,k G M B,k J R R,k J R G,k I K J,k A L B,k J S F,k G L R,k D T M,k A L D,k J S D,k E R G,k F A J,k A L M,k I D T,k J F E,k M T J,k M G G,k E B R,k E B T,k G B A,k J R F,k K K K,k F J O,k O E G]),
  ([P Q R S,N J O S,P B D G,P D E L,P G I O,P K R S,P D E F,P B E F,N G J M,P D J M,N E I L,P A B O,N M O S],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k R F O,k O M B,k F I D,k E I G,k G J K,k F E A,k J O L,k M G A,k E R G,k F G M,k I D T,k I E E,k B L A,k M L Q,k O A F,k F G A,k B D J,k K O R,k K K J,k J O J,k O E G,k F I J]), ([P D J M,P D E Q,P D E F,P D E L,P B E F,N E I L,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k A J O,k A R D,k R K A,k D A G,k F D D,k F Q D,k E M K,k F I D,k E B M,k A E G,k D A F,k I K J,k I A G,k G L L,k G L M,k J I M,k F G E,k D M R,k G A L,k J R G,k G A R,k G M B,k G L R,k M I G,k M T K,k F S D,k F A L,k R K B,k F G D,k F T E,k G B A,k M I K,k O I Q,k E R J,k I B A,k I D T,k K O S,k M L Q]),
  ([P G J O,P O S T,P G K R,N E I L,N D J M,P L Q R,N G J R,P D E G,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A O,k R F O,k Q O L,k F Q D,k F A Q,k F I D,k B O M,k M K I,k K F L,k I I D,k R J T,k E R G,k E R L,k M K D,k K A K,k F E D,k A E R,k O L J,k I A D,k M B J]), ([N E F G,P K M O,P B D K,P O S T,P E Q R,P D E Q,P M R S,P I Q R,N G J O],[k A A B,k A A G,k A A J,k A A O,k E R J,k B M L,k J D M,k M J D,k B M K,k D Q O,k E R L,k I F L,k I S T,k L O S,k E A D,k K S B,k M B O,k J M G,k G I E]),
  ([N M O S,P G K R,P B D K,P E Q R,P D E Q,P L Q R,N K M Q,P D E I,P D E F,P I Q R,N D J M,P D E G,P M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k R F O,k E Q Q,k D A G,k F Q D,k D M T,k G A L,k B M L,k F A Q,k F I D,k J R T,k K A F,k R J T,k D A F,k D M S,k D S A,k B M K,k F G E,k D S D,k E D D,k B L L,k D O L,k D Q Q,k D M Q,k O I Q,k G A R,k I B A,k R G K,k G O L,k R K E,k M F M,k R K F,k F J G,k I I G,k J R D,k M O O,k M Q A,k D D A,k K S B,k M T O,k F S D,k J M Q,k E D I,k M L Q,k A D K,k G J D,k J F M]), ([N I L Q,N F G M,N K M Q,N A B D,N G J S,P M O R,P J M O,N G J R,P E Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k R F O,k D A G,k F Q B,k F Q D,k F G L,k A A S,k D S I,k D S K,k D S R,k A Q R,k M K J,k D A F,k J R R,k J R T,k A Q Q,k B L K,k D T M,k F D O,k F E D,k D T K,k M K A,k O L J,k G A R,k M O I,k M Q A,k K Q Q,k K S B,k O I S,k A G A,k F D Q,k A F T,k M K B,k G A T,k I G K,k M Q E,k A I D,k L O J,k B I L,k E S J,k B I K,k J K I,k E B T,k F J F,k J F I,k J L F])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N I K R,N E I K,N G J T,N K M Q,P J M O,P M O R,P B D I,P I K M,P E Q R,P D E Q],[k A A Q,k F D L,k K Q Q,k J L F,k I G J,k I G K,k D K R,k D M G,k F D I,k I B T]), ([N M O Q,N E I K,N G J S,P M O R,N G J R,N F G M,N K M Q],[k A A A,k A A B,k A A G,k R F O,k F I R,k D K R,k D A G,k M Q E,k F D I,k D A F,k G A E,k F G E,k M J S]),
  ([P M R S,N L O Q,P D E L,P M O R,N K M Q,P B D I,P E F G,N D J M,P D E F,P A D G,P L Q R,P J M O,P E Q R,P D E Q,P D E I,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k R F O,k R G K,k J T T,k D A G,k F Q D,k F Q E,k E M K,k F I D,k J R R,k D A F,k D K J,k G K R,k G J O,k I I G,k I I I,k F G E,k M K D,k M Q A,k B L L,k M J T,k M T O,k M O O,k K A G,k K Q S,k R K J,k R K K,k M O I,k G S M,k I G J,k M K O,k O L J,k J G L,k J L F,k J L M,k E T S,k A A R,k K K E,k E A G,k L R B,k L R J,k E A B,k G I J,k K A A,k J M A,k E S E,k F F O,k L O I,k O L K,k E O L]), ([P E F G,N D G K,N K M Q,P L Q R,P J M O,P E Q R,N A B D,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k D A G,k F D D,k F Q D,k B M L,k F I D,k D S I,k D S K,k D S M,k D S R,k D T J,k D A F,k B M K,k I I F,k I I G,k I D B,k F G E,k A O T,k E B F,k F O E,k M O S,k J T T,k A M S,k I K O,k O I Q,k R K I,k M K D,k A M T,k E M G,k D T I,k O A A,k R K L,k D Q M,k G A B,k G A E,k M J R,k M J S,k F R A,k O M S,k F F O,k F R O,k K B T,k M K L]),
  ([N J R S,P M O Q,N Q S T,N E G K,P J M O,P D E F],[k A A O,k A A Q,k R F O,k O E K,k R K A,k I G J,k J D K,k G A D,k J L E,k D E M,k Q D G,k O F M,k E M S]), ([P M O Q,P M O R,P J M O,P A D F,P G I L,P G K R,P F G K,N E I L,P L Q R,P D E F,N Q S T,N E G K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k R F O,k R K A,k R K O,k F Q B,k F Q D,k F D O,k E M K,k I G J,k J A E,k M F D,k I A R,k J L L,k B J D,k M K A,k M K D,k E A D,k E J Q,k G A R,k F E D,k I S T,k O L J,k O I S,k M A F,k G I A,k O I K,k D O J,k D O K]),
  ([P L Q T,P A D F,P D E L,P E L M,P J M O,P M O R,P I K O,P G I L,P I L O,P G K R,P F G K,P J K S],[k A A A,k A A B,k A A G,k A A J,k R F O,k R K A,k F Q D,k B D R,k E M K,k O L J,k D F T,k M A F,k I A R,k M J S,k G A E,k O K Q,k J A F,k O I L,k J T A,k G K F]), ([N D G K,P L Q R,P J M O,N K M Q,N Q S T,P E Q R,N A B D,P I Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k R F O,k G A A,k F Q I,k F Q D,k B M L,k E M K,k A A S,k D S I,k D S J,k D S K,k D S L,k D S M,k D S R,k A Q R,k D K E,k B M K,k J R R,k J R T,k A J G,k K O S,k A Q Q,k E B F,k D T M,k D T K,k R K D,k R K G,k D I A,k R K M,k D E T,k D G T,k E R G,k E R L,k G K M,k I S Q,k K A K,k O I Q,k A B S,k R K Q,k D K R,k D M M,k F F K,k F T O,k Q L B,k F D Q,k F D I,k R K R,k F E D,k M G I,k M K D,k O F T,k G K R]),
  ([N Q R S,N A B D,P J M O],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k F Q D,k A A S,k D S I,k D S J,k D S K,k D S M,k D S R,k D S G,k F G D,k F T E,k G B A,k G B B,k J R R,k J R T,k D S F,k Q K E,k D T M,k R K S,k R K D,k I B A,k J L E,k K A F,k O I Q,k I G J,k I G K,k D K R,k G A E,k F A S,k I B F]), ([P L Q R,P M O R,P Q R S,P J M O,N E I L,P A D F,P I K O],[k A A A,k A A B,k A A G,k A A J,k A A Q,k R K A,k D A G,k F Q D,k E M K,k F I D,k D R M,k D A F,k O J O,k D R L,k F G E,k J B G,k M O F,k G J T,k I A T,k E K R,k O I L,k J B L,k O K Q,k F E D]),
  ([P M O R,N A B D,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R K A,k R K T,k D A G,k B M L,k E M K,k A A S,k D S I,k D S K,k D S M,k A Q R,k D T J,k D Q I,k D R M,k J E K,k D A F,k B M K,k J R R,k J R T,k A Q Q,k I D A,k J D O,k D R L,k F L O,k G A I,k F G E,k D T M,k D T T,k D T K,k D K R,k G S O,k I G K,k J A F,k J D L,k O E L,k B L L,k J L E,k B J J,k E K L,k F L E,k F R A,k I A R,k J B R,k E B F,k B I T,k A F S,k J L K,k F K L,k I D K,k F D I,k J L I,k K M A,k E S E,k K A L,k D S S,k J L D,k E B B,k R L A,k F E A,k F F S,k D R Q,k O I L,k G K T,k M Q E,k R K K,k M G O,k J I B,k E K R]), ([P K Q R,P Q R T,N G J T,P Q R S,N K M O,P G M O,N K O S],[k O J B,k O L A,k M S R]),
  ([N I K Q,N D I K,N G J T,P Q R S,N K M O,P G M O,N K O S,P D E L,N L Q R,N E I K],[k E O M,k K K E,k R L D,k F F S]), ([P I K Q,P A D F,N I M R,N K M O,P B D I,P D E L,P J M O,P D E F,P E F G,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k R F O,k D E M,k A B L,k D A G,k F Q E,k F G Q,k F I D,k E B M,k J E K,k J E F,k D A F,k G M L,k G M Q,k J F M,k D D F,k F G E,k M Q G,k M G G,k G J A,k G L T,k G T B,k J M M,k K F T,k A E A,k E B K,k L Q B,k E L G,k J I D,k F K L,k J J I,k M O L,k K Q R,k O J A,k F G A]),
  ([N I K Q,P A B J,P J M O,P B D I,P I K M,P Q R S,N K M O,N G J T,P G M O,N K O S,P D E L,N L Q R,N E I K],[k F D J,k R L E,k O J B,k J L F,k G I M]), ([N G I L,P I K M,P J M O,P I K O,N L Q R,N E I K,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R K T,k R L B,k D A G,k F Q E,k B E A,k E R G,k F I D,k A A S,k D S I,k D S K,k D S M,k D S R,k J E K,k D M R,k D A F,k B D T,k I I D,k I I G,k I I I,k J R R,k J R T,k G A R,k F G E,k B I A,k D T M,k B L L,k I A F,k M F M,k M O F,k R K D,k M O O,k A O A,k F L E,k J T T,k A M T,k K A D,k F I R,k D T I,k E B S,k J F M,k R L G,k M G G,k R L F,k G J A,k G T B,k E A T,k J M M,k A E A,k K A L,k E B K,k E S E,k J I F,k F K L,k J J I,k M O L,k K Q R,k O J A,k F G A])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N A D F,N K M O,N A B D,P I K Q,P J M O,P G I L,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K T,k R L B,k D A G,k F Q E,k E A S,k B M L,k F I D,k A A S,k D S I,k D S K,k D S L,k D S M,k D S R,k J S F,k J E K,k D L B,k F E S,k F L F,k D A F,k J S B,k B M K,k J R R,k J R T,k G A B,k J T D,k B L K,k B F E,k D T M,k R K D,k K A D,k K A K,k E B S,k E R L,k G M L,k G M Q,k J F M,k M G G,k M O O,k M Q G,k G J A,k G T B,k J M R,k A E A,k L Q B,k E S E,k J F I,k J I F,k F K L,k J M O,k M O L,k K Q R,k O J A,k F G A]), ([P E F G,N G O Q,P I K Q,N A B D,P O S T,P G I L,P I L S,N K M O,P A D F,P J M O,N I M R],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k R K T,k D A G,k F Q D,k F I D,k A A S,k D S I,k D S M,k D A F,k D B K,k A B L,k I I D,k J R R,k R L F,k J F M,k M G I,k D T M,k J F G,k G J A,k E L G,k J M R,k L Q B]),
  ([P J O Q,P F G M,P M R S,P D E F,P D E L,P E L R,P O S T,P B D G,P G M O,P J K O,P O Q T,P Q R S],[k A A B,k A A G,k A A Q,k D J G,k I G O,k J A M,k D J O,k J M L,k J O B,k B J F,k K Q B,k E A D,k E J Q,k M A I,k G I A]), ([P F G M,P E L R,P D E L,P B D G,P M R S,P I L R,P G I L,P Q R S,P A D F,P O S T,P J M Q,P A E G,P I K Q,P D E F,P G M O,P J K O,P O Q T],[k A A B,k A A G,k A A J,k A A K,k A A Q,k G K B,k R L L,k F A Q,k A E G,k E K Q,k M G G,k G O I,k J I O,k K F L,k O E I,k G J K,k G K J,k M J Q,k M B K,k J O K,k K Q B]),
  ([N M O S,N K M O,N A B D,P G I L,P I K Q,P A D F,P J M O,P J M Q,P G M O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k F E T,k F L G,k F T R,k D E M,k R K A,k R K T,k R L B,k F Q E,k F O M,k B M L,k F I D,k A A S,k D S I,k D S J,k D S K,k D S L,k D S M,k D S R,k D S A,k D L B,k O J A,k B M B,k B M K,k J R R,k J R T,k D R O,k G A B,k D Q E,k F G A,k F S S,k D T M,k D Q D,k R K D,k F E G,k K A F,k E D D,k R L M,k B F G,k J S M,k E R L,k G J T,k M O O,k M Q G,k R L K]), ([N F G M,N D F K,N A B D,P I K Q,N K M O,P A D F,P J M O,P G O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k R F O,k D S T,k R K T,k R L B,k D A G,k B M L,k F I D,k D S I,k D S L,k D S M,k B F K,k D L B,k F E S,k D A F,k B M K,k G A B,k J S M,k F G E,k E R L,k G J T,k G K D,k B L L,k M Q G,k M O O,k L Q B,k R L F,k E J M,k A E S]),
  ([N K M O,P I K Q,N A B D,P J M O,P G I L,P I L Q],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k D E M,k R K A,k R K T,k R L B,k R L J,k D A G,k E M K,k A A S,k D S I,k D S K,k D S L,k D S M,k D S R,k J E F,k J E K,k F L F,k D A F,k I A G,k J R R,k J R T,k D K O,k M G O,k B L K,k M G A,k D T M,k J B I,k R L O,k R K D,k B T R,k D I A,k I B K,k K A D,k B T Q,k D G T,k E T G,k I A M,k M G G,k G T B,k J A M,k J J E,k B J E,k R L Q,k E L L,k M A G,k G K F,k O I O,k F F G,k F T T,k K J J,k I T M]), ([P E L R,P F G M,P D E L,P B D G,P M R S,N E I L,P G I L,P Q R S,P A D F,P O S T,P J M Q,P A E G,P I K Q,P D E F,P G M O,P J K O,P O Q T],[k R L M,k B B B,k B B D]),
  ([P I K Q,P G I L,N K M Q,P I K M,N A B D,P J M O,P I L Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R K T,k R L B,k R L R,k D A G,k F Q E,k B M L,k E M K,k F I D,k A A S,k D S I,k D S J,k D S K,k D S M,k J E K,k D M R,k I B A,k M F F,k D A F,k B M K,k I A G,k J R R,k I J O,k J R T,k G A I,k M G O,k G A R,k B L K,k E B F,k M G A,k D T M,k E D D,k J B B,k M F M,k G A L,k A O L,k G K O,k I D T,k G L K,k E R L,k M Q I,k B F K,k G Q M,k A B R,k R L S,k F G A,k M Q J,k O J E,k F E F,k O G Q,k O L F]), ([P F G M,P J O Q,N L Q R,P B F J,P D E L,N D G M,P G M O,P M O S,P Q R S,P M Q R],[k A A G,k A A Q,k I F R,k M A G,k I T M,k I T J,k E A D,k K J K,k D G J,k G I A,k F F S,k O I M]),
  ([N E I K,N L Q R,P I K O,N K M Q,N A B D,P J M O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k F D F,k R K A,k R K T,k R L B,k D A G,k B M L,k E M K,k F A Q,k F I D,k A A S,k D S I,k D S J,k D S K,k D S M,k A Q R,k R L I,k J E K,k D M R,k D A F,k B M K,k I A G,k J R R,k J R S,k J R T,k J S L,k G A R,k B L K,k E D G,k D T M,k F B M,k F E A,k J B E,k A D M,k B M G,k M F O,k M G A,k M G O,k R L T,k B A R,k F D J,k D L F,k J A B,k O E G,k I G L,k B J A,k E J Q,k G O I,k J L E,k B I T,k M F M,k M G I,k E B F,k F L E,k O J B,k J L J,k G L G,k E B S,k R M A,k B F G,k E R L,k G M Q,k G M R,k M O F,k M O R,k R L D,k F E L]), ([P E F G,N D G K,P D E L,N J O R,P D J O,P I L Q,P G I O,P I M O,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k R F O,k D A G,k F I D,k E B M,k D J D,k D A F,k I I D,k I I G,k F G E,k B L A,k M G I,k B L L,k M J A,k F G M,k M O L,k F S D,k G A L,k G M B,k M L Q,k O A F,k K O R,k F G A]),
  ([N L Q R,P I K O,N K M Q,N A B D,P J M O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R K A,k R K T,k R L B,k R M B,k B M L,k E M K,k A A S,k D S I,k D S K,k D S M,k D S R,k E B M,k G A J,k B A Q,k B M K,k I A G,k J R R,k J R T,k K G I,k I K S,k D T M,k F E A,k G L T,k G M A,k F G R,k R K D,k K A G,k D B M,k D B Q,k F R F,k I B A,k E B F,k R M D,k E R G,k M G A,k M G I,k O E I,k G K M]), ([P I K O,N K M Q,N A B D,P J M O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A O,k R K T,k R L B,k R M E,k F Q D,k F I D,k D S I,k O M B,k J D I,k O I Q,k I S Q,k M O S,k E R L,k I I G]),
  ([N E F G,P M Q R,P Q R S,P D E G,N G J M,N E I L,P K M O],[k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k E R G,k B M L,k E M K,k M F K,k B M K,k R K A,k E R L,k I B A,k I S Q,k L O S,k E B F,k O M B,k J A M,k F E A,k M G A,k M G I,k O E I,k G K M]), ([N K M Q,N A B D,P J M O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R K T,k R L B,k R M F,k E M K,k F I D,k A A S,k D S I,k D S J,k D S K,k D S M,k D S R,k A Q R,k J E K,k D M R,k F G G,k I A G,k J R R,k J R T,k A Q Q,k D K R,k G A R,k B L L,k D T M,k D T K,k F D I,k F J J,k R K D,k J R F,k K A F,k K A G,k F A S,k F R A,k F R F,k B R O,k I B A,k R M G,k I D T,k I E B,k I E D,k I E F,k M O O,k M O S,k M Q A,k M Q F,k D D A,k G A L,k O M B,k F S D,k M S J,k F E A,k L Q A,k E B R,k E S K,k J F M,k O A R,k F G A,k K O R,k K S A,k M L Q,k J M Q,k G J D])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P E F G,P D E L,P I L Q,P D E F,P B D K,P K M O,P D E I,P G K O,P Q R S,P K M Q,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k R F O,k D A G,k F I D,k E B M,k M F F,k D A F,k I I D,k I I G,k I I I,k D E L,k F G E,k M G K,k M O S,k M Q A,k M Q G,k R K A,k M F M,k G L T,k I G O,k G A L,k I B A,k F D G,k F J I,k K F T,k J M Q,k M S J,k K G I,k J R D,k L Q D,k K S A,k E S K,k F G A,k O A R]), ([N A B D,P J M O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R K T,k R L B,k R M I,k B M L,k E M K,k D S I,k D S K,k D S M,k A Q R,k J E K,k D M R,k I B B,k J D O,k B M K,k J R T,k A Q Q,k D K S,k G A R,k D O B,k E B F,k D T K,k B R Q,k F E A,k R M J,k E R G,k E R L,k L O S,k L Q K,k J A M,k G S B,k M G I,k J I T]),
  ([P K M O,P B D F,P A B D,P F G K,P A F J,P J K M],[k A A B,k A A O,k G Q S,k L O S,k E L L,k G B J]), ([P I L Q,N K M O,P Q R S,N D J M,P A B D,P F G K,P B D G,P J K O,P G I L,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k J B L,k E Q M,k F E R,k F R A,k M G O,k D A G,k D M O,k B M L,k E M K,k A E G,k E I G,k B F K,k K A K,k B R M,k G E D,k D A F,k D O A,k B M K,k G D M,k G D R,k J F Q,k J R S,k B G J,k A E R,k A L O,k G A R,k M G I,k M Q G,k A T Q,k B F O,k G E S,k G R M,k G T B,k E F E,k K G G,k B J E,k A E A,k J J D,k J J L,k E L L,k J I A,k K K D,k J F L,k G B L,k E G T,k E I B,k M A G,k M A I,k K K B,k O J B,k L L L,k F D J,k E A O,k J T L]),
  ([N E F G,P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R M K,k D A G,k F Q D,k F Q E,k A S J,k E R F,k E R G,k E R J,k B M L,k E M K,k E I G,k J E K,k A E G,k G D T,k D A F,k B M K,k G D L,k G D R,k J F Q,k G E L,k G A I,k J R S,k E S E,k E R L,k B M M,k M O R,k K A F,k A T Q,k B F K,k K A K,k D E K,k E F E,k A E R,k J E F,k R M L,k E M O,k F E R,k F R A,k R M M,k M O E,k D D R,k O J L,k F S S,k F S Q,k O J A,k G R K,k J S T,k G B L,k M A D,k M A G,k E K F,k E O F,k A F I,k J G K,k G F O,k G S R,k K L T,k D R S,k F R S,k F F I,k R G Q]), ([N I L Q,N K M O,N G O Q,P E F G,N K O Q,N M O Q,P J M O,N L Q R],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k R F O,k F L E,k F R A,k R K A,k R M K,k D D T,k E K I,k F K E,k F S Q,k D A G,k F Q E,k F S E,k E M K,k E I G,k A E G,k F S S,k D A F,k J K O,k G D R,k G D S,k G E L,k Q L O,k O J A,k B I B,k A K B,k L G Q,k E E E,k J T T,k K A D,k F I R,k E T G,k B T R,k M S R,k B T Q,k G E G,k K J T,k E T I,k O J T,k O L A,k M R B,k L E E,k G F J]),
  ([P G I L,P M O S,N E J M,P I L Q,P D K M,P J M O,P Q R S,P I K M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R K A,k R M K,k R M O,k D A G,k F Q A,k E M K,k F I D,k E F D,k E B M,k D R M,k J E K,k A E G,k D A F,k B R J,k G D M,k G D R,k G D S,k J S A,k G L M,k D Q K,k G A I,k M G O,k A I O,k B M B,k M G I,k M O J,k M O S,k M Q G,k B B F,k M O T,k G E D,k M S R,k G B D,k M O L,k G T B,k F E R,k E F E,k D K R,k D R S,k F K L,k A E A,k J J D,k F M E,k J G M,k J I A,k K J Q,k E I K,k F F I,k A K M,k R I Q,k A J L,k E S E,k L J M,k J T M,k E A K]), ([N A J O,N E I K,N K M O,P Q R S,P E F L,N F I K,P D I M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A Q,k A E A,k D E M,k R K A,k R M K,k D A G,k F Q D,k E M K,k D R M,k J E K,k J E F,k J G K,k J G L,k J J D,k D A F,k G D R,k G D S,k D R L,k F D I,k E O F,k E G T,k F G E,k M Q G,k M Q E,k M O F,k K K B,k O I Q,k F D J,k L J O,k R L D,k F M D]),
  ([P M O S,N K M O,P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k D E M,k R K A,k R M K,k R M O,k D A G,k F M J,k F Q D,k B M L,k E M K,k F I D,k E B M,k J E K,k J E F,k A E G,k G D T,k D A F,k G D K,k B M K,k G D M,k G D R,k G D S,k J F O,k G L M,k E Q T,k F L E,k F R A,k A I O,k J R S,k Q L O,k F G E,k M Q G,k G Q B,k G B D,k J R O,k J T E,k M O E,k M O L,k O J L,k E O R,k F K L,k R M Q,k R M R,k A T G,k B D T,k E E S,k E F Q,k K A G,k K A L,k F D I,k E S E,k M O F,k K A A,k E E G,k R M S,k G T B,k M G G,k F D J,k L J O,k F M D,k O L A,k R L D,k G S R,k E O F,k J G K]), ([N G M O,N E J M,P I K M,N K Q R,N D J M,P E F G,N M O Q,N M O S],[k A A A,k A A B,k A A G,k A A K,k F I R,k D A G,k J T T,k D A F,k E E E,k F G E,k L G Q,k M G M,k F J O]),
  ([P F I K,P I L Q,N G J O,P E F G,N G O Q,N B D F,P I K M,N D J M,N E J M],[k A A B,k A A G,k A A K,k A A L,k K A L,k L G Q,k E F M,k E I G,k D S S,k E F Q,k E E E,k J S B,k L Q D,k B D T,k K F T,k M G I,k G E S]), ([N K M O,P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k R F O,k R K A,k R M K,k R M O,k R M T,k D A G,k F Q E,k B M L,k E M K,k F I D,k E I G,k J E K,k A E G,k E R A,k F E T,k F L G,k F R D,k O J B,k O M B,k D A F,k O J A,k B M K,k G D M,k G D R,k G E L,k A I O,k J R S,k Q L O,k F G E,k F M F,k F S S,k M Q G,k G B D,k A T Q,k D D T,k E F E,k A K J,k A K B,k R O A,k R O B,k G E D,k F J O,k M G G,k G T B,k A E A,k J J D,k J I A,k K J Q,k K J T,k L M J,k E T I,k E A K,k J T O]),
  ([P J O Q,P I L Q,N K O S,P F I O,P D E F,P Q R S,P B D G,P A B D,P E F G,P K M O],[k A A A,k A A B,k A A J,k A A Q,k A I R,k D A G,k E M K,k F I D,k G T B,k I Q M,k A I O,k D A F,k G D R,k J J D,k K F T,k K G A,k G B D,k M Q G,k E S E,k L Q D,k E F Q,k K F R,k K J S,k O A S,k E S S]), ([P I L Q,P F I O,P Q R S,N I J O,N K O S,N D G M,P A B D,P D E F,P B D G,P E F G,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A B D,k A I R,k R O E,k D A G,k E E A,k E M K,k F I D,k A Q R,k A Q D,k A I O,k J R S,k D A F,k A B J,k G D M,k G D R,k J S J,k G B D,k F G E,k M G I,k M G K,k M O S,k M F M,k A T G,k B D T,k G A L,k F D F,k F J G,k F R F,k E F Q,k J R D,k M Q F,k E I O,k K J L,k G G I,k E S S,k D T T,k O A G,k O A S,k G J D,k J M T]),
  ([P F L R,P D E F,N K M R,P D F K,P K M O,P A B D,N G J O,P L R S,N K O S,N F G R],[k A A B,k A A L,k L T S,k B G E,k E I G,k M L S,k G F A,k K G D,k K G Q,k E T F]), ([P D E F,P Q R S,P B D G,P A B D,N D G M,P K M O,N K O S,N I J O,P E F G,N I O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k R F O,k A I R,k D A G,k F Q D,k E M K,k F I D,k E I G,k J R R,k A Q D,k J D K,k A I O,k Q L O,k D A F,k O J O,k G D M,k G D Q,k G D R,k D M O,k G B D,k F G E,k E T Q,k F O E,k M Q G,k D O A,k M F M,k G F G,k G A R,k K S S,k M Q A,k F J I,k J R D,k E S R,k R O F,k D D T,k F S S,k R O G,k E G D,k K J O,k K K A,k M Q F,k J J D,k F R F,k G T B,k M G K])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N J O Q,N I J O,P A B D,N K O S,N L Q R,P E F L,N D G M,P D E G,N G J S,P Q R S,N I K M,N G J O,P I L Q],[k A A B,k A A G,k A A K,k A A L,k A A O,k R F O,k M G I,k E I G,k J R S,k M G K,k F G M,k A T G,k F D F,k F R F,k E E S,k M Q F,k K J G,k B A G,k E F J,k A J K,k L J K,k B K M,k F M F,k O A F,k O A R,k G F A,k K G I]), ([P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R M K,k R M O,k R O D,k D A G,k B M L,k E M K,k F I D,k E I G,k A E E,k A E G,k B R Q,k M F F,k D A F,k B M K,k G D M,k G D Q,k G D R,k G D S,k I E K,k A I O,k J R S,k B R O,k F G E,k M K J,k M O S,k M Q G,k G B D,k A T Q,k G E D,k B L O,k M F M,k D M R,k G A L,k O M B,k E F E,k B L A,k J D A,k G A R,k M S J,k M Q A,k R O I,k E O K,k F J I,k E E E,k E E G,k L G J,k E F Q,k F K E,k R O J,k G E S,k G T B,k K G J,k K G M,k A D T,k J J D,k L M F,k J F S,k K K D,k F M F,k E I B,k O A R]),
  ([P E I K,N K O S,P L Q R,P I L Q,N D J O,P D E I,N D J R],[k R F O,k K G I,k K T F,k M T R,k F S D,k D M E]), ([N K O S,P I L Q,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R M K,k R O K,k D A G,k F M J,k F Q D,k F Q F,k E M K,k F I D,k E I G,k A E G,k G D T,k F M I,k G B A,k G B B,k D A F,k G D K,k D K I,k G D M,k G D Q,k G D R,k J R S,k E M R,k Q G O,k F G E,k F O E,k M K D,k F B L,k M K L,k B L O,k G F G,k A T G,k B E A,k E K R,k M K M,k B L A,k E E S,k B D T,k G B D,k M T L,k E F Q,k A R L,k R O L,k F D F,k F D I,k M F M,k M J S,k O I Q,k G A E,k G S O,k M O Q,k M Q E,k J G K,k K D G,k K D L,k L L T,k L R L,k E E J,k E G B,k J R J,k K D O,k E T M]),
  ([P I K M,P F L O,P L Q R,N D G K,N B D F,N D J M,P D E F,N G J S,N I K O,P D F I,P D E I,N G J R],[k A A G,k A A Q,k R F O,k D B L,k K A L,k F G G,k F G O,k E S F,k F J J,k M J R,k K A A,k M K L,k G A B,k K D B,k M O O,k E G B,k L R J]), ([P D E F,P I L Q,N I M Q,N G J S,P L Q R,N D J R,N K M Q,N D G K,N B D F,N D J M,N I K O,P D E I,N G J R],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k R F O,k M K D,k F D D,k J R R,k B E A,k F G K,k K T E,k B D T,k O A A,k E F Q,k E T M,k R O O,k F J G,k M T O,k J R D,k M Q A,k E S O,k F T A,k K T R]),
  ([N I K M,P E F L,N G J R,N D J R,P D E M,N G J S,P L Q R,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k R F O,k M K D,k M T O,k F M J,k J R R,k B L M,k E Q S,k B E A,k F G K,k M Q A,k A E D,k M O D,k B D T,k E R E,k F T A,k G A R,k O A A,k E F Q,k A K T,k D M Q,k D M R,k K T R,k A K F,k M K E,k L M L,k F K L,k F L S,k O M S]), ([P I L Q,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R M K,k R O K,k R O M,k D A G,k F M J,k B M L,k E M K,k F I D,k E I G,k A E G,k G D T,k F M I,k G A F,k G B A,k G B B,k D A F,k G D K,k B M K,k G D Q,k G D R,k G E L,k J R S,k Q G O,k F G E,k F O E,k M K D,k A T Q,k B L L,k M O F,k G F G,k M O D,k A T G,k E K R,k E M G,k E F E,k M K F,k E E S,k G B D,k O A A,k K T J,k R O Q,k B B T,k E E G,k E E J,k E F J,k R O R,k K A G,k F D I,k L I J,k L L Q,k F L S,k M O I,k O L K]),
  ([N D E F,P M O R,P J M O,N L O Q,N I M R],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k R F O,k R K A,k R L B,k R O K,k R O S,k B M L,k E M K,k E E E,k E E J,k E B M,k F T A,k A E G,k F M I,k F G L,k B M K,k G D Q,k G D R,k G L L,k J R S,k L L R,k M Q A,k K A F,k A T Q,k L M G,k L G J,k E F E,k F J T,k A K L,k M K B,k A J Q,k G A T,k G S O,k M Q E,k J G K,k J G L,k K D R,k E I A]), ([P K O Q,P F K R,P D F K,N L O Q,N F G M,P J M O,P D I L],[k A A B,k A A J,k A A L,k A A O,k A A Q,k R F O,k R K A,k R M K,k R O S,k E M K,k E I G,k G D T,k G D Q,k G D R,k M K L,k B R M,k K D D,k R I F,k F S J,k G F J,k O L K,k L E F]),
  ([N D E I,P D F K,P M O R,N F G M,P J M O,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R L B,k R O K,k R O S,k F Q A,k F Q B,k B M L,k E M K,k F I D,k A E I,k E F A,k E B M,k E I G,k B F K,k G A B,k F T E,k F G L,k B R J,k O I S,k B M K,k G D Q,k G D R,k E I A,k G L L,k A L L,k B M B,k E R L,k F O E,k G B D,k M O O,k G F G,k R O T,k A I S,k K S S,k E F S,k F J D,k L Q T,k L S A,k G E I,k G E E,k K A D,k L L F,k R Q A,k E T G,k K D M,k K S Q,k M Q E,k G A E]), ([N B D F,N I K O,P I K M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k R F O,k D B L,k D B O,k R K A,k R M K,k R O K,k F Q B,k F Q D,k E F M,k F G G,k B M L,k E M K,k E I G,k F G O,k G D T,k G B A,k J S B,k B M K,k G D Q,k G D R,k G E L,k O I Q,k B F E,k M J R,k K A K,k E F T,k G A B,k O I S,k E R L,k M O O,k R O T,k J R K,k J T T,k E T M,k R Q B,k J R L,k K A G,k R O O,k F D Q,k F D I,k E F Q,k M K L,k L O G]),
  ([P K O Q,N D F K,N L O Q,N G M R,P F G K,P J M O,N F J R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k R F O,k R K A,k R M K,k R O K,k R O S,k F Q B,k L S D,k I T D,k L S O,k A E G,k F T E,k G A F,k B R M,k B K D,k K B G,k D L E,k B A F,k D K R,k E F I,k G S M,k J G K,k J I G,k A J K,k J F L,k L L M,k E I A,k E F A,k K B K,k J R I,k F D Q]), ([N I K O,P I K M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k D B O,k R K A,k R M K,k R O K,k R Q D,k F Q B,k F Q D,k F G G,k B M L,k E M K,k F I D,k E I G,k E O T,k A E G,k G D T,k F T E,k G B A,k A B A,k B M K,k G D Q,k J F Q,k G B D,k G E L,k O I Q,k F O E,k M J R,k A L G,k E L A,k K A F,k G R J,k G A B,k O I S,k B F K,k B J D,k E J Q,k E L L,k G G S,k G B L,k M A I,k R Q E,k E M O,k F D I,k L S E,k K A G,k D D G,k E F A,k F S D,k L L J,k M A F]),
  ([P I K M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A O,k R F O,k R K A,k R M K,k R O K,k R O S,k R Q F,k D A G,k F Q A,k F Q B,k F Q D,k B M L,k E M K,k F I D,k G D T,k G B A,k F G L,k D A F,k B R J,k D B F,k D B I,k D B K,k B M K,k G D M,k G D Q,k G D R,k B L K,k B M B,k M F D,k D D O,k M K A,k M K B,k M F M,k G A R,k G A T,k O I Q,k M O O,k G S O,k M Q E,k R O T,k A D S,k J G K,k J R K,k J G A,k K D Q,k E T M,k A Q L,k E G T,k K D O,k A Q M,k J F L,k A G E,k A M M,k J I G,k A F D,k E L A,k G B D,k A E T,k E G B,k A G L,k B I K]), ([P M R S,N D E I,P D F K,P J M O,N L O Q],[k A A B,k A A J,k A A K,k A A L,k A A O,k R F O,k R K A,k R M K,k R O K,k R Q G,k B M L,k E M K,k E F A,k E I G,k A E G,k G D T,k F T E,k B L M,k B M K,k G D M,k G D R,k G E L,k J R S,k A L I,k M O O,k M Q A,k K A F,k A T Q,k E R L,k D D A,k L M I,k L L J,k E F E,k F S D,k M L Q,k G F A,k K G J,k F R B,k R O T,k R Q B,k J T T])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N D E I,P D F K,N L O Q,P J M O],[k A A B,k A A G,k A A I,k A A J,k R F O,k R K A,k R M K,k R O S,k R Q I,k E M K,k F G L,k G A R,k G D Q,k D M Q,k M K A,k M K B,k F S E,k F S J,k O M S]), ([P D E F,P D F K,P A B D,N G J O,P I Q R,N I K M,N K M R,N F G Q,N G J R,N B D F,P I L O,N I L Q,N D J M,P E F G,P F I K],[k A A B,k A A L,k A A Q,k R F O,k J T T,k E I G,k J R F,k F O E,k E S J,k G F G,k J S D,k L O J,k E F S,k M K O,k B E E,k L S A,k F R A,k M J D,k K G Q,k A R L]),
  ([P D F K,N L O Q,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k R F O,k R K A,k R M K,k R O K,k R O S,k R Q G,k R Q J,k F Q D,k B M L,k E M K,k F I D,k E I G,k A E G,k G D T,k F M I,k F T E,k G B B,k F G L,k B L M,k J R T,k B M K,k G D M,k G D Q,k G D R,k G E L,k A L G,k A L I,k Q G O,k F D O,k F D Q,k F E D,k L J R,k K A F,k G B D,k E R L,k F J G,k M K A,k O L J,k E F E,k L J Q,k G A R,k M O O,k M Q A,k R Q K,k E E J,k R O T,k L L I,k L M G,k F R B,k M L Q,k K G J,k G F A]), ([N L O Q,P J M O],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R K A,k R M K,k R O K,k R O S,k R Q G,k R Q L,k B M L,k E M K,k A Q R,k E I G,k A E G,k A B D,k F T E,k G A F,k G B B,k B M K,k G D L,k G D Q,k J F Q,k A Q Q,k J R S,k Q L O,k A B B,k Q G O,k B M M,k F O E,k A M K,k A T Q,k E R L,k E L S,k E O J,k G F G,k E L T,k E F E,k A L K,k B F K,k K T J,k A B S,k A E R,k B B T,k A A T,k R M L,k E F J,k F R A,k G R I,k G S M,k I T J,k B J B,k B J J,k A D S,k J G K,k E J Q,k E L L,k B I T,k J F S,k A J K,k G G S,k G B L,k E I A,k L S D,k K D R,k F R J,k F D Q,k M A I,k J R I,k L L M,k E F A]),
  ([P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k R F O,k R K A,k R M K,k R O S,k R Q M,k F Q A,k F Q B,k F Q D,k E M K,k A E E,k G D T,k F G L,k B R J,k J D G,k O I S,k D K F,k G D L,k G D Q,k G D R,k J F Q,k G E B,k B R S,k I E L,k B M M,k F O E,k M K L,k M K M,k M Q A,k D E K,k G Q T,k B A A,k E O B,k G A R,k G S L,k E T B,k B A D,k O L I,k M K A,k E F F,k B T B,k F J S,k J G B,k B T A,k L G J,k G E I,k E A J,k I I T,k J R K,k Q D M,k E T L,k K S R]), ([N D F K,P J K S,P L O Q,N G J M,N E G L,P A B D,P K M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A O,k A A Q,k R F O,k R Q O,k F Q B,k E M K,k E E M,k B M M,k O M A,k M F K,k I Q Q,k J A R,k J D G,k J E S,k Q L O,k D Q I,k E L R,k A M K,k E F T,k D S F,k E R I,k E R L,k Q G O,k Q D M,k I T A,k L S S,k G A A,k G B K,k D R I,k G B S,k E L L,k E L M,k E M E,k G Q T,k B K I,k J F Q,k E G L,k K S J,k G D G,k B K J,k M D D,k O J Q,k M G B,k F T B]),
  ([P F J R,P J K S,N I L O,P A B D,N D J M,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k R F O,k R Q O,k Q O L,k A M J,k G B K,k F Q B,k F I D,k E I G,k B M M,k A M I,k E F M,k M F J,k A E K,k G F G,k K A K,k K A I,k D F T,k F O E,k E R L,k O L I,k I I F,k F K D,k E E E,k L G L]), ([N M R S,P A B D,P G I L,P L O Q,P K M R],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k Q Q E,k F Q A,k F Q B,k F A Q,k E I G,k J B K,k D R J,k G A R,k B R J,k I S E,k J D G,k G E O,k D R I,k E F E,k Q O L,k E Q R,k A J S,k B M M,k L G M,k D E T,k E E K,k I J Q,k I K A,k E D D,k R Q Q,k A M F,k R Q R,k F L D,k Q D M,k G F G,k G O L,k L A D,k L A I,k M K A,k E T L,k F J S,k J R K,k L G J,k E E E]),
  ([P A B D,P L O Q,P G I L,P K M R],[k A A A,k A A B,k A A J,k A A O,k A A Q,k R Q S,k F Q B,k E M K,k I O K,k M Q A,k J D G,k G D R,k E G L]), ([N A B D,P K M R,N I L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k Q Q E,k F Q D,k F G L,k B M L,k E M K,k F I D,k D S I,k D S K,k M I D,k D G S,k J S F,k B M K,k J R T,k D Q I,k D T D,k E D I,k F D O,k F E D,k Q K E,k I B D,k O L J,k Q O M,k E B F,k D G A,k A D K,k D F T,k G K R,k M K A,k G A R,k I S T,k M Q A,k E R L,k G M Q]),
  ([P K M R,N I L Q],[k A A B,k A A G,k A A J,k A A L,k A A O,k R F O,k R Q O,k Q Q E,k R R A,k F G L,k B M L,k E M K,k E I G,k R Q T,k B M K,k G E O,k E Q M,k Q O L,k M F I,k F S J,k O M S,k I O K,k M Q A,k E G L,k G D R]), ([N G J M,N J K R,N I L Q,P A B D,P F G M,N F S T,P G J S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R Q O,k R R B,k B Q D,k B Q E,k F Q B,k F G L,k E M K,k E I G,k B M M,k F M L,k M E R,k O I S,k G D R,k A E K,k G E Q,k O O E,k K A I,k F S Q,k L G M,k M I E,k E E K,k E G Q,k J R S,k K F I,k F B J]),
  ([P B D F,N F J R,P O Q T,P A B D,N I L Q,P F G M,P G J S,N I K O],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k G B E,k B M L,k B O E,k E M K,k F A Q,k A E D,k E I G,k E K T,k B M K,k G D R,k L D M,k J R A,k E G L,k B E T,k A S I,k A Q D,k G B L,k E E K,k E L L,k L D R,k L E R,k L F F,k B J G,k G D J,k M I A,k R R D,k F T E,k A O I,k I J G,k J T J,k A F L,k D F A,k G B T,k G G B,k O J M,k M D K,k E Q D,k L G B,k M A S,k F R S]), ([N J K R,N G J R,N E F G,P D F G,P A B D,N M S T,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k R F O,k B O A,k F Q E,k E R G,k E I G,k J S B,k E R O,k M G T,k E R Q,k I L T,k K A K,k F S S,k M I E,k A F L,k G E Q,k O J A,k F S Q,k G F O,k O F I,k O O E,k B R A,k K M B,k E S A]),
  ([N F J R,N I L O,P A B D,P G J S,N E F G,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R R B,k F Q B,k A S J,k E K O,k B M L,k B O D,k E M K,k E R K,k F A Q,k E I G,k F L D,k D B I,k O I S,k A S I,k B M K,k G D R,k B F A,k G F G,k F S J,k E E K,k E R L,k E G L,k B E T,k I J M,k L E R,k B F K,k R R E,k E F M,k A L F,k J S B,k K A K,k K T M,k A M G,k E R R,k A F L,k G E Q,k B T D,k E T B,k G G B,k R R F,k O D O,k O F E,k G F O,k B T G,k M R F,k K I B,k B T F,k E R S,k B J T,k E S D,k K T O,k G F A,k B T I,k K R O,k F S L,k O F G]), ([P D J M,N I K O,P A B D,P D E G,P O Q T,P F J R,P D E F,P G J S,P M R S],[k A A B,k A A G,k A A J,k A A L,k B M L,k B O E,k E M K,k F A Q,k E I G,k B M K,k G D R,k L E R,k L F F,k A F L,k G E Q,k E G L,k G F T,k G G B,k B Q E,k D F A,k L B B,k J T J,k O K L,k E T B,k E Q D,k A M G,k A L F,k E F M,k G B T,k M A S,k M D K,k F R S,k L G B])
]
private def rs34 : List (List Lit × List Cid) := [
  ([N I L O,P G J S,P A B D,N I L Q,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R R B,k F Q B,k B M L,k B O E,k E M K,k F A Q,k F I D,k G A B,k D B I,k O I S,k B M K,k G D R,k I I G,k F S J,k E G L,k A S J,k E R L,k R R G,k A Q D,k A S I,k E E K,k J R S,k L D R,k R R I,k F B J,k A O I,k K A F,k K A K,k K F G,k R Q R,k K F I,k E F M,k F A S,k E L M,k E G Q,k G D J,k O K F,k M E Q,k M E T,k O L Q,k M I R,k F S Q]), ([P F J R,N M S T,N I L Q,P F G K,P G K S,P D Q S,P A B D,P B D M,P J K S,P I L O,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k R F O,k R Q O,k R R B,k I I K,k F Q D,k F G L,k B M L,k E M K,k F A Q,k E I G,k G A B,k A S J,k D B K,k M F E,k M F I,k B M K,k G F T,k A S I,k A T K,k G D L,k Q O L,k L B B,k E E K,k E G L,k G E Q,k E T B,k I K E,k J R S,k J T J,k D F A,k A M G,k B J F,k M K R,k O K J,k A L F,k G A T,k F B Q,k E F M,k G B R,k G B T,k M A A,k M A S,k M B A,k M D K,k G F O,k B S L,k L G D,k K I D,k K I E,k F S B,k M J G,k M A Q,k F S Q,k F B D,k O K M]),
  ([P B D F,N M S T,N K M S,P F G K,N I L Q,P G K S,P D Q S,P A B D,P B D M,N F J R,P J K O,P J K S,P D F M,P F J S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k R F O,k F R L,k G T Q,k G B R,k G B T,k G B L,k F Q D,k B D O,k A E B,k A E D,k E K T,k M A A,k E L L,k D B K,k O K J,k I E G,k J R R,k G F O,k B J G,k M A S,k M D K,k A S I,k E T S,k M I A,k B S L,k L G D,k E E K,k F T E,k F S B,k K I E,k M B D,k M A Q,k F S Q,k F B D,k O K M]), ([P G J S,P D E F,P A B D,N I L Q],[k A A B,k A A G,k A A J,k A A K,k A A L,k R F O,k R Q O,k R R B,k R R J,k F G L,k B M L,k B O D,k B O E,k E M K,k F A Q,k F I D,k E I G,k G A B,k J S F,k M F E,k M F I,k B M K,k G D R,k B F A,k I I G,k Q O L,k A F F,k E G L,k B E T,k A S J,k E R L,k A F L,k G E Q,k E I A,k A S I,k G F T,k D F A,k E E K,k L D F,k J T J,k L B D,k L E R,k L F M,k G A T,k B R D,k G G B,k O E E,k G F G,k R R K,k R R L,k E F M,k A L F,k K T M,k R R F,k A M G,k B T D,k O F E,k E T B,k O D O,k B T G,k F B I,k G F O,k B T F,k K I B,k K I E,k E S D,k B J T,k F O I,k G F A,k O F G,k K R O]),
  ([N K O R,P F L R,P A B D,N F J O,P D F G,P F G R,N J M S,N M S T,P G I L,N G K O],[k A A B,k A A L,k R F O,k F O I,k M J J,k E I G,k O F G,k F S S,k K R O,k L T Q,k G F A]), ([P J K O,N E F G,P D F G,N D J R,N G K T,P K O R,N J M S,N M S T],[k R F O,k O E E,k O F D,k F O T,k B S M,k K T O,k E R T]),
  ([P F G K,P B D M,N M S T,P G I L,P D F G,N D J R,P A B D,P E F J,P D E F,N L O Q,P J K R],[k A A B,k A A G,k A A L,k A A O,k R F O,k R Q O,k A L K,k K T M,k D E J,k B D O,k E B M,k E I G,k J R E,k J R R,k I M B,k K A K,k F O L,k A L T,k A B F,k F R L,k O K K,k G E Q,k O D O,k G I K,k G E K,k F A A,k O F E,k G F O,k B T G,k M R E,k K I B,k K I I,k B T F,k E I D,k E S D,k R R O,k R R Q,k E K K,k K E L,k O K L,k F S J]), ([P E F G,N M S T,P D F K,P D E F,N B D F,N I L Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k R F O,k R Q O,k A J E,k R R B,k R R M,k F Q B,k E F M,k F G L,k F I D,k E I G,k J R R,k O I S,k J S B,k G J O,k I I B,k E T M,k F M L,k F M S,k M F I,k O O E,k G E Q,k F D Q,k F S J,k F S Q,k J T T,k K F D,k K F E,k J R T,k E G B,k Q I E,k E A Q,k L R B,k L S B,k M Q D,k K A D,k F T E,k E T G,k L M I,k O K F,k O K L,k M R D,k L E D,k G F J]),
  ([N M S T,P D F K,P A B D,P E F J,P D E F,P J K R,N D J R,N B D F,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k R R B,k R R S,k F Q B,k E F M,k F G L,k B M L,k E I G,k O I S,k B M K,k E R L,k K A K,k R R R,k A F L]), ([N J K O,N E F G,N D M S,P D F G,N L O Q,P G I L],[k A A B,k A A J,k A A K,k A A L,k A A Q,k R F O,k E R K,k M F E,k K E F,k L E S,k F D Q,k F S J,k E R S,k J R T,k M Q G,k M R K,k E F A,k F T E,k L F A,k L L D]),
  ([N E F G,P D F G,P A B D,N I L Q,N D J R,P J K R,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k R F O,k R Q O,k A I Q,k R R B,k F Q B,k E R G,k E R J,k B M L,k F A Q,k E I G,k J S B,k O I S,k B M K,k E R Q,k E R R,k E R L,k K A K,k K T M,k A F L,k A R G,k G E M,k G E Q,k G E R,k F O L,k G G B,k O D O,k O D S,k R S A,k A S B,k A S D,k O D J,k K I D,k K I I,k K O B,k B S F,k E R S,k K T O,k L E T,k F O T,k O E E,k M J J,k M J K,k M J L,k F S S,k F T E,k F S Q,k M L S,k M M K,k O E F,k G F A,k O G B,k K L G,k M R J,k E S A]), ([P D J M,N K M S,P A B D,N B D F,N F G R,P F I Q,P E F G,P D E F,P G I L],[k A A A,k A A B,k A A J,k A A L,k A A Q,k R F O,k R Q O,k E F O,k F Q D,k F I D,k E I G,k J R R,k J S B,k I I B,k G E O,k G E Q,k F M L,k M I I,k F S S,k M L M,k B G E,k L Q S,k E G D,k F T E,k G T G,k O E F,k O J L,k J J R,k E T Q,k K L K]),
  ([N J M S,N G J M,P G I L,N F J M,P F L R,P M R S],[k R F O,k L T M,k D I Q,k F S S,k M I I]), ([N I L R,N K M S,P E I Q,P D E F,N D J M,P D F K,N D J S,P F L R],[k A A A,k A A B,k A A Q,k R F O,k R Q O,k F Q F,k F S S,k K F D,k D K L,k L T R,k L E F,k K A D,k E T G,k L L F,k O J M,k F T E]),
  ([N B D F,N D J R,P F I L,N I L Q,P A B D,P D E F,P J K R,P E F J,N F K L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R R B,k E F T,k F Q B,k E F M,k F G L,k F I D,k E I G,k J R R,k J S D,k G A B,k R R T,k O I S,k E F S,k R S B,k E T M,k G J O,k I I B,k I I I,k K S S,k M F I,k M S I,k F D Q,k F S J,k R S D,k J R T,k K A B,k K F D,k K F E,k E A Q,k E G D,k R S E,k D I T,k D I S,k G F J,k R S F,k L R T,k K A D,k E T G,k L L E,k O L K,k L E F]), ([N E G K,P E I Q,N F J S,P F G K,P O Q T,N G K O],[k A A O,k A A Q,k R F O,k F A S,k M A B,k O L K,k O J M,k M A F,k F T E,k L L J])
]
private def rs35 : List (List Lit × List Cid) := [
  ([N F J R,P J K R,P F I L,N I L Q,P D E F,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k B J G,k R R B,k F Q B,k B M L,k F I D,k A Q R,k E I G,k F L D,k B J A,k E L L,k E T B,k O I S,k B M K,k J S K,k G F G,k B I T,k A S I,k R S G,k E E K,k A B A,k G B D,k G B I,k G B L,k J R S,k E L A,k L O O,k F B J,k B F K,k G G O,k L O L,k F D Q,k F S J,k L O M,k B E J,k J R T,k E J J,k E F A,k R S I,k K A F,k A R G,k G E Q,k L R Q,k M L M,k F S S]), ([P E G K,P F J K,P J K R,P A B D,P B D F,P D E G,N D J R],[k A A O,k R F O,k K T B,k J T K,k F O L,k G B T,k M A T]),
  ([P K R S,N E G K,N K M S,P A F M,N J M R,P G I Q,P D E G,P A B D,P B D F,P J K R,P F J K],[k A A B,k A A J,k A A Q,k R F O,k R Q O,k G R G,k M A T,k B M L,k E M K,k F A Q,k G B T,k B M K,k J F Q,k J T J,k E G L,k F M L,k M I K,k G R T,k F T E,k K B M,k O J M,k F A S]), ([P J K O,N F M S,P J O R,P F J K,N F M R],[k R F O,k B J F,k L T D,k M B A,k G A E]),
  ([P D J M,P J K R,N I L Q,P A B D,P D E F,P F J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k R R B,k D A G,k F J E,k F Q B,k F Q D,k F Q F,k F G L,k B M L,k F A Q,k F I D,k A Q R,k E B M,k E I G,k G A B,k D A F,k B G T,k O I S,k B M K,k B E Q,k A F L,k G E O,k G E Q,k J G I,k B L K,k G F T,k L A T,k L B A,k L B B,k E R J,k A S I,k E T B,k E E K,k L B Q,k L B D,k A D A,k A F A,k F O E,k A A T,k D F S,k G F G,k D F A,k R S K,k E I S,k R S L,k D K L,k F S D,k O L J,k F S S,k M I G,k E O Q,k E Q K,k D D T,k J L A,k J T J,k O D G,k G I B,k G B T,k A S A,k K I D,k M J A,k R S M,k E Q D,k K E L,k O L K,k F S J]), ([N K M S,P D G K,P A B D,P B D F,N E G K,P E I Q,P F M S,P K O Q,P O Q T],[k A A Q,k R F O,k O K L,k O J M,k O L K,k B K S,k F T E,k B K R,k L L J,k G D J,k L E B]),
  ([P K O Q,N G J M,P F J M,N I L Q,P A B D,P B D F,P M O Q,N E G K,N D G L,P J K R,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R R B,k F Q B,k F G L,k E M K,k M F J,k O I S,k M F I,k F D Q,k F S J,k J R T,k O K F,k O L K,k E F A,k G R G,k M A T,k J F Q,k E G L,k E G Q,k R S Q,k I O M,k L D T,k O O E,k G D J,k F S Q,k M E T,k M I R]), ([P J K R,P D E F,N I L Q,P A B D,P F I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R R B,k R S J,k F Q B,k F G L,k B M L,k E M K,k A Q R,k E I G,k G A B,k R S O,k O I S,k B M K,k J S K,k A E K,k E Q M,k Q O L,k R G K,k A S I,k J S A,k M F I,k D F S,k I I T,k E E K,k B B F,k R Q R,k E T B,k E T D,k J R S,k K A F,k E F E,k A F A,k F B J,k K E S,k K F I,k R S R,k E Q D,k F A S,k K F G,k E G L,k J F Q,k G R E,k G R G,k B D D,k F F J]),
  ([N K O Q,P B D F,P Q R S,P L R S,N G J M,P A B D,N E G L,N E G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R Q O,k F A S,k F Q K,k F J E,k F Q B,k F Q D,k E M K,k F I D,k A E D,k E I G,k F M L,k M F K,k G B G,k J E R,k M F J,k G B D,k G T G,k J A T,k E K R,k E L A,k J J R,k M F I,k L O L,k L O Q,k D D Q,k E L I,k G B I,k G B O,k R S S,k E L L,k D F I,k J K B,k D J D,k J F Q,k E G L,k J J T,k K B M,k K F G,k K L M,k G B T,k G E Q,k F B D,k M A M,k M L M,k M B B,k O J L,k E B J,k F B M,k K I M]), ([P B D F,N E G K,N J K R,N I L Q,P A B D,N G J S,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R R B,k F Q B,k F G L,k E M K,k F I D,k E E L,k B M M,k B O M,k F M L,k M F J,k O I S,k M F I,k M G T,k G B D,k J R S,k B O K,k F D Q,k F S J,k F S S,k E K T,k E L A,k F B J,k E L E,k J R T,k M I A,k B F J,k E F A,k F T E,k G B O,k R S T,k I T D,k J A S,k O J M,k R S I,k K B J,k I T B,k G B L,k O O E,k E L L,k F S Q,k G R A,k M I E,k J F Q,k E G Q]),
  ([P K O Q,P D F K,P D E F,N B D F,N I L Q,P A B D,P Q R S,N J K R],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k E F M,k F I D,k A M G,k J E F,k M I F,k O J M,k L R M,k K E A,k K E F,k E D A,k E R S,k G M R,k R R S,k M S I]), ([N E G K,N G J M,P D E F,P A B D,P F I Q,N I L Q,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R R B,k R R M,k F Q B,k F G L,k B O B,k F I D,k E I G,k J R R,k F M L,k R T A,k M F J,k O I S,k M F I,k M G T,k B O A,k A F A,k E F M,k E T M,k F D Q,k F S S,k J S E,k K R D,k J R T,k B I T,k E F A,k E F T,k L L J,k F T E,k G T G,k R T B,k J J R,k F A S,k K G K,k E R L,k I I I,k R R S,k M S I,k R S D,k K F D,k K F E,k E T G,k E G D,k K A D,k L T R]),
  ([N G J M,N E F I,N I L Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k E S J,k R R B,k F Q B,k F Q D,k A S I,k F G L,k E E E,k E I G,k F M L,k M F J,k O I S,k E E K,k M F I,k R S S,k J R S,k F D Q,k K Q T,k M G T,k A T Q,k J R T,k F S S,k E F E,k E F A,k E F B,k A J S,k A T E,k L M D,k B I S,k F T E,k R T D,k G T G,k A J G,k I J R,k K A F,k J J R,k G D T,k O J L,k G E Q,k F B M,k M L M,k O E F,k E G R,k K L O]), ([P D F G,N G K O,N J O Q,P Q R T,P J K O,N J M T,P A B D,N E F G,P B D M,N J K R,N I L Q],[k A A B,k A A G,k A A J,k A A L,k A A Q,k R F O,k B M Q,k E R G,k B O B,k E I G,k J S B,k M I F,k M G T,k R R F,k E R R,k E R S,k F S S,k G G B,k M L S,k M M K,k L E T,k G F A,k O G B,k K L G,k M R J,k E S A]),
  ([N G K O,P G L Q,P A B D,N I L Q,N B D G,P J K O,P Q R T,P F J M,P D F M,N J O Q,N J M T,N E F G,P B D M,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k R F O,k R T F,k F Q E,k E R G,k B R Q,k D S G,k E F M,k M G T,k G B I,k G B T,k F S S,k E L L,k M B E,k O J A,k M A S,k G F O,k M M K,k E G R,k K I R,k K M E,k J J O,k G T G]), ([P D G L,P B D F,P A B D,P Q R S,P G L Q,N F O Q,N D M O],[k A A Q,k K I R,k K M E,k J J O,k G T G])
]
private def rs36 : List (List Lit × List Cid) := [
  ([N K M S,N J O Q,P A B D,N B D G,P F J M,P D F M,N I L Q,N J M T,N E F G,P B D M,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k F Q D,k F Q E,k A S J,k E R G,k E R J,k F A Q,k E I G,k M I B,k A S I,k M G T,k M I A,k E G L,k E R L,k E E K,k F S S,k F T E,k J R S,k O J L,k O J M,k F B M,k F S Q,k E Q D,k D E L,k R T G,k O J A,k G F O,k K I D,k K I E,k K I I,k E F M,k G B I,k G B T,k G D A,k E L Q,k M A O,k M B E,k R T I,k E G R,k M L S,k G F A,k M E F,k K L M,k O L A,k F B D]), ([N E F I,P A B D,N I L Q],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k E S J,k R T E,k A S I,k F G L,k E M K,k F A Q,k F I D,k E E E,k E I G,k Q O L,k E E K,k J S F,k G D L,k B E K,k I I B,k R R M,k R S S,k A F L,k G E Q,k G E R,k J T J,k E G K,k B E J,k B Q B,k M I A,k F T E,k O E F,k R T J,k B R T,k B S A]),
  ([P A B D,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k R R B,k R T K,k F Q B,k F Q D,k F G L,k B M L,k E M K,k F A Q,k F I D,k E I G,k G A B,k A S J,k O I S,k J S F,k B M K,k A E K,k J S A,k B B F,k E F E,k A J S,k L G L,k L G M,k B I L,k E D S,k E J O,k F J T,k F K E,k F K F,k F K G,k E E K,k A D O,k A G K,k M F E,k M F I,k O L J,k D E L,k A T K,k G D L,k G J Q,k G Q G,k G Q I,k I I B,k J K R,k O I Q,k I K E,k E G K,k E G L,k Q F T,k E A L,k G F M,k M K R,k O L L,k O L M,k K I D,k G A T,k F K T,k F L A,k O E E,k M J D,k M L F,k M J K,k O K Q,k D F A,k K I E,k O F G,k O J L,k G G B,k F M I,k L F E,k L L I]), ([N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k R R B,k R T L,k F Q B,k F Q D,k F G L,k B M L,k E M K,k F A Q,k F I D,k A Q R,k G A B,k A A S,k D S I,k D S J,k D S K,k D S R,k O I S,k J S F,k B M K,k J R R,k J S L,k J R T,k D T D,k D T M,k B B A,k E D I,k F D Q,k F E A,k F E B,k F E D,k A D M,k M F E,k M F I,k O L J,k D E L,k A O J,k G O E,k G O F,k I D S,k J G G,k J T J,k O I Q,k I B O,k Q F T,k A S G,k E R J,k E R L,k M K R,k O L L,k O L M,k E S J,k G A T,k F E L,k F E M,k J S D,k G J I,k O E E,k M L F,k D S S,k M J K,k D F A,k J O E,k O J L,k O K J,k F G D,k I A A,k K O S,k M A R]),
  ([P G I L,P J Q S,N A B D,P L Q R],[k A A A,k A A B,k A A J,k A A K,k A A L,k R F O,k R Q O,k R T M,k F Q B,k E M K,k F A Q,k D S J,k D S K,k J S F,k M F O,k M K D,k M K S,k I K R,k D T D,k D F O,k I J M,k D F T,k O L I,k F D T,k M F I,k A O J,k I A I,k I B O,k F T K]), ([N M S T,N K M S,N I K O,N L O Q,P D E I,P D E L,P J M R,N G J R],[k A A B,k A A G,k A A L,k R F O,k R Q O,k F R L,k F G G,k E B M,k M J R,k G A B,k G L R,k K A G,k K E T,k F D I,k F F O,k O K L]),
  ([P M S T,P E Q R,P E F G,N A B D,P L Q R,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R T M,k D A G,k F Q B,k F I D,k D S I,k D S K,k D S M,k D S R,k E B M,k D R I,k D A F,k I I B,k I I G,k I I I,k J R R,k D R J,k F G E,k M S G,k B L L,k M F G,k M T O,k O I S,k B K T,k M T J,k G L R,k K A G,k K E T,k K F J,k F D I,k E D K,k F F O,k D T I,k A D L,k O L K,k J F M,k M O I,k G I R,k K Q Q,k J L F]), ([N Q R S,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R T M,k D A G,k F D D,k F A Q,k F I D,k A A S,k D S I,k D S J,k D S K,k D S M,k D S G,k F G D,k F T L,k G B A,k D A F,k J R R,k J R T,k D S F,k I J L,k F G E,k D T M,k D T T,k F O D,k B L L,k J R G,k R T O,k B E A,k E R G,k F A I,k B D T,k I D S,k I E A,k I E B,k R T R,k B K T,k F M L,k M F G,k M F K,k F O E,k M T J,k I E Q,k O A A,k R T Q,k M O E,k F J F,k M T O,k J R F,k M Q A,k E B R,k O M S,k J F E,k F F O,k F R O,k I B D,k M K L,k K B T]),
  ([P L Q R,P D E F,P Q R S],[k A A A,k A A B,k A A G,k A A J,k R T M,k F M J,k F I D,k J B L,k O B D,k E R G,k B L F,k I I G,k B L E]), ([N M S T,P E F G,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R Q O,k R T M,k R T S,k D A G,k F Q B,k F I D,k D S I,k D S M,k D S Q,k A Q R,k E B M,k D R M,k D A F,k J E R,k I I B,k I I G,k I I J,k R T T,k I L K,k J S J,k F G E,k D D Q,k F M L,k F M O,k M F G,k M F I,k O M Q,k O O E,k D Q R,k B D T,k F F S,k F R S,k B D F,k D L R,k K E E,k K E T,k M O G,k J E F,k G L R,k F S A,k F I I,k F J J,k M I O,k J R F,k K J D,k E B R,k I B G,k J F E]),
  ([N J M S,N D G K,P D E L,P I L R,N G J M,P K R S],[k A A A,k A A B,k A A G,k A A O,k R F O,k M L K,k D A G,k K O R,k D A F,k F G A,k F G E,k O A D,k B L L,k B K T]), ([P E F G,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R T M,k R T S,k S A A,k D A G,k F Q B,k F I D,k A A S,k D S I,k D S J,k D S K,k D S M,k A Q R,k D R M,k D A F,k J E R,k I I B,k I I G,k I I I,k I I J,k J R T,k A Q Q,k J S J,k D R L,k F G E,k D D Q,k F M L,k M S I,k D T T,k D T K,k J R G,k M F G,k M F I,k I G S,k O J M,k B D T,k F A K,k F D I,k F I I,k F J J,k M Q B,k J R F,k D D G,k E B R,k F S D,k J F E,k J F M,k J O E,k S A B,k G I T,k J L K,k J M B,k O A L,k K S E,k F G A]),
  ([N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R Q O,k R T M,k R T S,k S A D,k F Q B,k F Q E,k E E A,k E M K,k F A Q,k D S J,k D S K,k E R G,k J E R,k J R T,k J S F,k D D Q,k D T D,k M F E,k M F I,k D E L,k A O J,k I A J,k O E F,k M G I,k J I I,k J O D,k I D M,k I G S,k K O F,k M G O,k I B K,k O D R,k O J A,k M J I,k F E E]), ([N E F G,P B D M,N J M S,P D G K,P E G M,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k R T M,k S A E,k Q Q E,k F Q B,k F Q E,k A S J,k E R G,k F A Q,k E B M,k F T K,k O I S,k A S I,k D D Q,k E E K,k M F E,k I K E,k D E L,k O D J,k M K S,k M G L,k G B A,k A Q G,k O E F,k M G I,k A O K,k K I D,k A D I,k G F O,k G M I,k O D R,k O J A,k K O F,k F S S,k M J I]),
  ([P G I L,P Q R S,P B D M,N J M Q,N J O Q,P E F G,N F I L,P I L O],[k A A A,k A A B,k A A J,k A A K,k A A Q,k R Q O,k R T M,k S A E,k F Q E,k E K B,k F I D,k M F E,k M G I,k D E L,k J L O,k L J A,k I L K,k A K R,k L K T,k G F O,k O D R,k O J A,k M J I,k F K I]), ([N L R S,P Q R S,N J M S,P E F L,P D G I,P B D M,P K R S,N J M Q],[k A A B,k A A K,k A A L,k A A Q,k R F O,k R Q O,k S A E,k D O M,k E I G,k O E F,k F M F,k D O Q,k A E K,k B K M,k J S A,k L K F,k B B F,k A K E,k E F E,k A K D,k A J S,k J J R,k L M A,k G T G,k O D O,k L K O,k G F O,k A K R])
]
private def rs37 : List (List Lit × List Cid) := [
  ([P Q R S,P B D M,N J M S,P E F L,N I J R,N J M T,P D F I,N J M Q,N D J R,N B D G,P E F G,N F I L,P I L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k R F O,k R Q O,k S A E,k D A G,k F J E,k F Q D,k E I G,k O E F,k D A F,k A E K,k S A G,k F G E,k E G I,k F G M,k L A G,k D A O,k F S D,k S A I,k O A B,k O D Q,k O D T,k D F A,k G F O,k G F S,k O J L,k O J M,k K I J,k K I K,k K O D,k E Q D,k O A F,k O A R,k D A S,k G F A,k O G B,k F G R,k K L D,k K L L,k B B L,k F G T,k E F L,k D B B,k A K D,k L K F,k F M D,k O B T,k O F I,k L F B,k G G B]), ([P G I O,N J M S,P K O R,P D G I,N D M R],[k A A L,k R F O,k L D A,k K E I,k F T D,k O E E]),
  ([P G J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k R T M,k S A E,k Q O L,k D A G,k F J E,k F M J,k F Q B,k B M L,k E M K,k F A Q,k F I D,k A Q R,k E I G,k D A F,k B M K,k G D L,k A T K,k A E K,k A F L,k G E M,k G E O,k G E Q,k G E R,k F G E,k E G L,k J S A,k F T K,k Q Q E,k A M R,k S A F,k B B F,k G F T,k O I S,k I D S,k I I B,k E F E,k D D Q,k E Q I,k A E B,k E E E,k E E G,k E E J,k A J S,k E F M,k L G K,k L G L,k L B J,k E F Q,k F O E,k L B O,k G F G,k S A J,k D J R,k F M I,k G A F,k G B A,k I M F,k L A Q,k M K D,k M T J,k D A M,k E G I,k O D G,k A S A,k K I K,k M T R,k S A K,k F G R,k D A S,k D D E,k O D J,k Q B M,k L I K,k E E M,k F L S,k I J A,k O D A,k O F F,k L L G,k G G B,k L F D]), ([N J M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R T M,k S A E,k S A L,k D A G,k F I D,k E I G,k F M L,k F M M,k F M S,k M L J,k D A F,k D Q I,k D R I,k F G E,k D R J,k B L L,k M F G,k D I Q,k B K T,k D I F,k M T J,k M G A,k G B A,k B E A,k E K R,k F G M,k D R M,k G T G,k O A E,k O E F,k O J M,k B D T,k G B D,k O A D,k J J R,k F G T,k F J J,k E F Q,k F M F,k M L I,k K L I,k B K M,k E S S,k F L A,k J R F,k Q F I,k E E G]),
  ([N F I K,N G J S,P Q R S],[k A A A,k A A B,k A A G,k A A O,k A A Q,k R Q O,k S A L,k D A G,k M F K,k D A F,k F J F,k F G E,k M F G,k M O E,k F J J,k O J M]), ([N J O Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R F O,k R Q O,k R T M,k S A E,k S A L,k S A M,k F M J,k E M K,k F I D,k E I G,k D R M,k D G G,k F M L,k A E K,k G E Q,k D R L,k B O Q,k M F S,k M G A,k I S I,k O M Q,k K E R,k B Q M,k D A S,k B E A,k E K R,k F G M,k E F I,k L K I,k F G R,k B D T,k G B D,k A K B,k E E S,k K F F,k E F Q,k L I O,k K E Q,k E G I,k K F B,k A T I,k G D R,k G D S,k G D T,k E S R,k M O Q,k M Q A,k S A O,k J R D,k K A L,k E E G,k M T O,k L J M,k L L S,k F M D,k F M F,k O O E,k O A L,k M S I]),
  ([P M S T,P K M S],[k A A A,k A A B,k A A J,k A A O,k R Q O,k S A E,k S A L,k F Q B,k E M K,k I O M,k M S I,k M F J,k G D S,k E G L]), ([P K M S,N L Q R,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A A Q,k R Q O,k R T M,k S A E,k S A L,k S A M,k S A R,k D A G,k F Q B,k F I D,k E I G,k B S A,k F M L,k D A F,k J E R,k G E Q,k I S I,k O O E,k F G E,k D D Q,k E F I,k F M D,k B M A,k M F I,k A K B,k B K L,k B E A,k E K R,k E R G,k L I M,k B D T,k G B D,k E E G,k E F Q,k I I G,k K F B,k B L E,k S A O,k O B E,k J R F,k E S R]),
  ([N K M S,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k R T M,k S A E,k S A L,k S A M,k S A Q,k D A G,k F Q B,k F I D,k E I G,k D R M,k O J M,k F M L,k G T B,k I G O,k D A F,k J E R,k G E Q,k D R L,k E Q D,k I S I,k F G E,k D D Q,k A D T,k A I F,k E F I,k M F G,k M F I,k A K B,k D D F,k F D I,k F J J,k B E A,k E K R,k F G M,k L I R,k D D E,k B D T,k G B D,k E E S,k E F Q,k K A G,k K E Q,k K F B,k O A L,k O A O,k E J A,k E S R,k F M F,k J F T,k J K I,k L L S,k D T M]), ([P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k R T M,k S A E,k S A M,k S A Q,k S A T,k F M J,k E M K,k E I G,k O E M,k S A S,k G E Q,k J B L,k O B D,k E K R,k B L F,k R I S,k B L E,k G D R]),
  ([N B D G,P M Q T,P D F J,N F L O,P K M R,P D F G],[k A A A,k A A B,k A A G,k A A L,k A A O,k R F O,k R Q O,k R T M,k S A E,k S A L,k S A M,k S B A,k Q Q E,k D A G,k F Q B,k E I G,k B M M,k F M L,k G B A,k D A F,k M F J,k G E O,k D E T,k F G E,k E G L,k R I S,k B L L,k I O K,k F L D,k O F Q,k B K T,k O M S,k R Q R,k F L S,k M T F]), ([N I K M,P E F L],[k A A B,k A A G,k A A J,k A A K,k A A L,k R F O,k R Q O,k R T M,k S A E,k S A M,k S B A,k E M K,k E I G,k J R R,k G B A,k G B B,k A E K,k G E Q,k A E D,k M T O,k Q G O,k A J D,k K E R,k E F M,k F R I,k B B J,k E F I,k A K B,k L I M,k S B B,k G D Q,k G D R,k F O E,k R O R,k G F G]),
  ([P E F L,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k R F O,k R Q O,k R T M,k S A E,k S A L,k S A M,k S B A,k S B D,k D A G,k E M K,k F I D,k E I G,k J R R,k M L G,k G B A,k D A F,k A E K,k G E Q,k A E D,k F G E,k A J D,k E F M,k I M Q,k M O E,k B F A,k G D R,k B E T,k E G I,k R I S,k M F I,k B K A,k R Q R]), ([N J R S,P K M S],[k A A B,k A A G,k A A J,k A A K,k A A O,k R Q O,k R T M,k S A E,k S A L,k S A M,k S B E,k F I D,k M M F,k D I M,k E E G,k D L L,k I I F,k E R G,k M F I,k R Q S,k D D Q]),
  ([P I L O,P D E F,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k R F O,k R Q O,k R T M,k S A E,k S A L,k S A M,k S B A,k D A G,k F I D,k E I G,k J R R,k M F I,k G B A,k G B B,k D A F,k G E Q,k G F G,k B E A,k E D O,k E K R,k E R G,k Q G O,k F G E,k A S S,k G Q K,k G B D,k R I S,k G J O,k I I G,k B L L,k M F G,k A T G,k G D T,k M K F,k E A O,k R O Q]), ([N I L O],[k A A A,k A A B,k A A G,k A A Q,k R T M,k S A E,k F Q B,k F G K,k D D Q,k O I S,k R Q T])
]
private def rs38 : List (List Lit × List Cid) := [
  ([P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k R F O,k R Q O,k R T M,k S A E,k S A L,k S A M,k S B A,k S B I,k D A G,k F J E,k E M K,k E I G,k F M I,k G B A,k M F I,k S B G,k D A F,k A E K,k G E Q,k G F G,k B E A,k E K R,k A E D,k E E E,k E E G,k E E J,k F G E,k B D T,k R I S,k I R E,k I R G,k S B D,k M F G,k E F Q,k A E G,k G D R,k M T J,k O A A,k K A L,k J R S,k K T G,k F J J,k A T G,k L I M,k E E S,k F L S,k K A G,k O L K,k L L Q,k M O I]), ([],[k A A A,k A A B,k A A G,k A A J,k R F O,k R Q O,k S A E,k S A L,k S A M,k S B I,k S B J,k D A G,k E M K,k M F I,k D I M,k F O E,k O F S,k S B F,k D A F,k G A B,k G D Q,k F R L,k F G E,k E G I,k I M O])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13)))) (.node (.node (.leaf rs14) (.leaf rs15)) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))))) (.node (.node (.node (.node (.leaf rs19) (.leaf rs20)) (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23)))) (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.node (.leaf rs27) (.leaf rs28))))) (.node (.node (.node (.leaf rs29) (.leaf rs30)) (.node (.leaf rs31) (.node (.leaf rs32) (.leaf rs33)))) (.node (.node (.leaf rs34) (.leaf rs35)) (.node (.leaf rs36) (.node (.leaf rs37) (.leaf rs38))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 9 10 11 <;> first | rfl | exact absurd hv p6⟩
  have he7 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p8.1⟩
  have he9 : EvalCl fn [P D J K] := ⟨P D J K, List.Mem.head _, p8.2⟩
  have he10 : EvalCl fn [N G K M,N L O R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 5 8 10 <;> first | rfl | exact absurd ⟨N G K M, by simp, hv⟩ hne), (by cases hv : fn 9 11 13 <;> first | rfl | exact absurd ⟨N L O R, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N G K M] := ⟨N G K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 8 10 <;> first | rfl | exact absurd hv p10⟩
  have he12 : EvalCl fn [N O Q R] := ⟨N O Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 12 13 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4.main
