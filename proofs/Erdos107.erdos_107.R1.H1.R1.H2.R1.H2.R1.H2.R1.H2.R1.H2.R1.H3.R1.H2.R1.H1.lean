import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1839 original clauses, 313
learned clauses, 10949 unit-propagation hints, max 84 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [N Q R S,N K M R], [P Q R S], [P E J R], [P D E F]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m2F A B D E, .m3F A B D E, .m3F A B D F, .m1F A B E J, .m3F A B E J, .m1F A B I J, .m1F A B J K,
  .m3F A B J K, .m3F A B J O, .m1T A D E F, .m3T A D E F, .m1F A D E I, .m1F A D E K, .m1T A D F G, .m3T A D F G,
  .m3F A D F I, .m2F A E J K, .m3F A E J K, .m2T A E K M, .m3T A E K M, .m2T A I J K, .m2F A J K M, .m3F A J K M,
  .m3F A J K O, .m1F B D E F, .m1F B D E I, .m3F B D E I, .m1F B D E J, .m3F B D E J, .m3T B D F G, .m3F B D F I
]
private def sp1 : List (OrigSpec) := [
  .m3T B D F I, .m3T B D I M, .m1F B E F I, .m3F B E F I, .m2F B E J K, .m3F B E J K, .m3T B G I L, .m2F B J K M,
  .m3F B J K M, .m3F B J K O, .m3F B J O R, .m3F B K O Q, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F I,
  .m2T D E F I, .m3T D E F I, .m2T D E F K, .m2T D E F L, .m3T D E F L, .m1T D E F M, .m2T D E F O, .m3T D E F O,
  .m1F D E G I, .m1F D E G L, .m2T D E G L, .m3T D E G L, .m1F D E I J, .m2T D E I L, .m1T D E I M, .m2T D E I M
]
private def sp2 : List (OrigSpec) := [
  .m3T D E I M, .m3F D E J L, .m1T D F G I, .m2F D F G I, .m3F D F G I, .m2F D F G L, .m2T D F G L, .m3F D F G L,
  .m3T D F G L, .m2F D F I K, .m3F D F I K, .m2T D F I L, .m1T D F I M, .m3T D F I M, .m3F D F I Q, .m3T D F K M,
  .m2F D F K O, .m3F D F K O, .m2T D F L Q, .m3T D F L Q, .m2T D G I L, .m3T D G I L, .m1T D G I M, .m2F D G I M,
  .m3T D G I M, .m1T D G K M, .m2T D G L O, .m3T D G L O, .m2T D G L Q, .m3T D G L Q, .m2T D J K L, .m3T D J K L
]
private def sp3 : List (OrigSpec) := [
  .m3F D J L M, .m2F E F G I, .m3F E F G I, .m2F E F G J, .m2F E F G K, .m2F E F G L, .m2T E F G L, .m3T E F G L,
  .m1F E F G M, .m3F E F G M, .m2F E F I K, .m2T E F I K, .m3F E F I K, .m2F E F I M, .m1F E F J K, .m2F E F J O,
  .m2F E F J R, .m3F E F J R, .m3T E F K L, .m1F E F K O, .m2F E F K O, .m3F E F L M, .m3F E F M O, .m2T E G I K,
  .m3T E G I K, .m2F E G I L, .m2T E G I L, .m3T E G I L, .m1F E G I M, .m1T E G I M, .m1F E G I O, .m2F E G L M
]
private def sp4 : List (OrigSpec) := [
  .m3F E G L M, .m2F E G L O, .m2T E G L O, .m2T E I J K, .m1T E I K L, .m3F E I K M, .m1F E I K O, .m2F E I K O,
  .m3F E I K O, .m2F E I K R, .m3F E I K R, .m2F E I L M, .m1F E I L R, .m1F E I M R, .m2T E J K L, .m3T E J K L,
  .m1T E J K M, .m3F E J K O, .m3F E J K Q, .m1F E J K R, .m3F E J K R, .m3F E J M R, .m3F E J O R, .m3F E J Q R,
  .m2F E K M O, .m3F E K M R, .m3F E K O Q, .m3F E K Q R, .m3T E L M O, .m1F E L M R, .m1F F G I J, .m1F F G I K
]
private def sp5 : List (OrigSpec) := [
  .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m3F F G I M, .m2F F G J K, .m1T F G K L,
  .m2T F G K L, .m2F F G K M, .m2F F G L M, .m3F F G L M, .m2T F G L O, .m3T F G L O, .m1F F G L Q, .m2T F G L Q,
  .m1T F G M O, .m3T F G M O, .m3T F G M R, .m3T F I J K, .m1F F I K L, .m3T F I K L, .m1T F I K M, .m2T F I L O,
  .m2T F I L Q, .m2T F I M O, .m3T F I M O, .m3F F I M Q, .m2T F J K L, .m3T F J K L, .m1T F J K M, .m3T F J K M
]
private def sp6 : List (OrigSpec) := [
  .m1T F J K Q, .m1T F J O R, .m2T F K M O, .m2T F K O Q, .m1T F L M O, .m3T F L M O, .m3T F L M Q, .m2T F L O Q,
  .m3T F L O Q, .m3T F L Q R, .m2F F M O Q, .m2T F M O Q, .m1F G I J K, .m2T G I J K, .m1F G I J L, .m1F G I J M,
  .m3F G I J O, .m3F G I J R, .m2T G I K L, .m1T G I K M, .m2T G I K M, .m3T G I K M, .m1T G I K Q, .m2T G I K Q,
  .m3T G I K Q, .m1F G I L M, .m1T G I L M, .m1T G I L O, .m2F G I L O, .m2T G I L O, .m3T G I L O, .m1T G I L Q
]
private def sp7 : List (OrigSpec) := [
  .m2T G I L Q, .m3T G I L Q, .m2T G I L R, .m2T G I M O, .m3T G I M O, .m2T G I M Q, .m2F G I M R, .m3T G I M S,
  .m2T G I O Q, .m1F G I Q R, .m2T G I Q S, .m3T G J K Q, .m1T G J L Q, .m2T G J M Q, .m1F G K L M, .m2F G K L M,
  .m2F G K L O, .m2T G K M O, .m2F G K M R, .m3F G K M R, .m2T G K O Q, .m2T G K Q S, .m3T G K Q S, .m2T G K R S,
  .m1T G L M O, .m2T G L M O, .m3T G L M O, .m1F G L M Q, .m1T G L M Q, .m3F G L M Q, .m3T G L M Q, .m1T G L O Q
]
private def sp8 : List (OrigSpec) := [
  .m2F G L O Q, .m3T G L O Q, .m2T G L O S, .m3T G L O S, .m2F G M O Q, .m3F G M O Q, .m2F G M O R, .m1F G M O S,
  .m2F G M Q R, .m2T G M Q S, .m2F G M R S, .m2T G M R S, .m3F G M R S, .m2F G O Q R, .m3T G O Q R, .m2T I J K L,
  .m3T I J K L, .m2T I J K M, .m3T I J K M, .m1T I J K O, .m1T I J K Q, .m2T I J K Q, .m3T I J K Q, .m1T I J K R,
  .m1T I J K T, .m2T I J M O, .m2T I J M Q, .m2T I J O R, .m1T I K L Q, .m2F I K L Q, .m1T I K M O, .m2F I K M O
]
private def sp9 : List (OrigSpec) := [
  .m2T I K M O, .m2T I K M Q, .m3F I K M Q, .m1F I K M R, .m1T I K M R, .m2F I K M R, .m3F I K M R, .m2T I K O Q,
  .m2F I K O R, .m2T I K O R, .m3F I K O R, .m1F I K Q R, .m3F I K Q R, .m2T I L M O, .m3T I L M O, .m1F I L M Q,
  .m2F I L M Q, .m1F I L M R, .m2F I L O R, .m2T I M O Q, .m3F I M O Q, .m3T I M O Q, .m1T I M O R, .m2F I M O R,
  .m3F I M O R, .m1F I M Q R, .m2F I M Q R, .m3F I M Q R, .m2F I M Q S, .m2T I M Q S, .m3T I M Q S, .m2F I M R S
]
private def sp10 : List (OrigSpec) := [
  .m1F I O Q R, .m2F I O Q R, .m3F I O Q R, .m1T J K L O, .m1F J K M O, .m2F J K M O, .m3F J K M O, .m1F J K M Q,
  .m2F J K M Q, .m3F J K M Q, .m3T J K M Q, .m2F J K M R, .m3F J K M R, .m3F J K O Q, .m1F J K O R, .m2T J K O R,
  .m2F J K Q R, .m3F J K Q R, .m2F J M O Q, .m2F J M Q R, .m1F J O Q R, .m2F J O R S, .m3F J O R S, .m2F K L O Q,
  .m2F K L Q R, .m2F K L R S, .m2F K M O Q, .m2T K M O Q, .m3F K M O Q, .m1T K M O R, .m2F K M O R, .m3F K M O R
]
private def sp11 : List (OrigSpec) := [
  .m3T K M O R, .m2F K M O S, .m3F K M O S, .m2F K M Q R, .m3F K M Q R, .m2F K M Q S, .m3F K M Q S, .m2F K M R S,
  .m3F K M R S, .m2F K M R T, .m3F K O Q R, .m3F K O R S, .m1F K Q R S, .m2T K Q R S, .m2F K Q S T, .m2F K R S T,
  .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R, .m3T L M O R, .m2T L M O S, .m3T L M O S, .m3T L M O T,
  .m2F L M Q R, .m2T L M Q S, .m3T L M Q S, .m2T L M Q T, .m2T L M R S, .m3T L M R S, .m3T L O Q R, .m3F L O Q S
]
private def sp12 : List (OrigSpec) := [
  .m1T L O R S, .m1T L Q R S, .m3T L Q R S, .m1F M O Q R, .m1T M O Q R, .m2F M O Q R, .m2T M O Q R, .m1F M O Q S,
  .m3F M O Q S, .m2F M O R S, .m2T M O R S, .m2T M Q R S, .m3T M Q R S, .m2F M Q R T, .m3F M Q R T, .m2T M Q S T,
  .m3T M Q S T, .m2F M R S T, .m2T O Q R S, .m3T O Q R S, .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m2T O Q S T,
  .m3F O Q S T, .m3T O Q S T, .m2T O R S T, .m3T O R S T, .m1T Q R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D F G
]
private def sp13 : List (OrigSpec) := [
  .k5 A B D F I, .k5 A B D F L, .k5 A B D F M, .k5 A B D F O, .k5 A B D F Q, .k5 A B D G I, .k5 A B D G L, .k5 A B D G M,
  .k5 A B D G O, .k5 A B D G Q, .k5 A B D I L, .k5 A B D K L, .k5 A B D L O, .k5 A B D L Q, .k5 A B E F G, .k5 A B E F L,
  .k5 A B E I L, .k5 A B E I M, .k5 A B E I O, .k5 A B I O Q, .k5 A B J K L, .k5 A B J M O, .k5 A D E F G, .k5 A D E F I,
  .k5 A D E F L, .k5 A D E G L, .k5 A D F G L, .k5 A D F G O, .k5 A D F G Q, .k5 A D F I L, .k5 A D F K L, .k5 A D F L O
]
private def sp14 : List (OrigSpec) := [
  .k5 A D F L Q, .k5 A D G I L, .k5 A D G L O, .k5 A D G L Q, .k5 A D G M O, .k5 A D G O S, .k5 A D I K L, .k5 A D L O Q,
  .k5 A E F G Q, .k5 A E F I M, .k5 A E F I O, .k5 A E F K L, .k5 A E I L Q, .k5 A E J K L, .k5 A F G L O, .k5 A F G L Q,
  .k5 A F G M O, .k5 A F G M Q, .k5 A F G O Q, .k5 A F G Q S, .k5 A F J K L, .k5 A I J K Q, .k5 B D F G L, .k5 B D F G M,
  .k5 B D F G O, .k5 B D F G Q, .k5 B D F I L, .k5 B D F I M, .k5 B D F K L, .k5 B D F L M, .k5 B D F L O, .k5 B D G I L
]
private def sp15 : List (OrigSpec) := [
  .k5 B D G L O, .k5 B D G L Q, .k5 B D G M O, .k5 B D G M Q, .k5 B D G O Q, .k5 B D I L Q, .k5 B D I M Q, .k5 B D I O Q,
  .k5 B D L M O, .k5 B D M O Q, .k5 B D M Q S, .k5 B E F G L, .k5 B E F G Q, .k5 B E F I L, .k5 B E F I M, .k5 B E F K L,
  .k5 B E G O Q, .k5 B E I K L, .k5 B E I L O, .k5 B E I L Q, .k5 B E I M Q, .k5 B E J K L, .k5 B E J L O, .k5 B E L O S,
  .k5 B F I L O, .k5 B F I M Q, .k5 B G I R S, .k5 B G L M O, .k5 B J K L O, .k5 B J K L Q, .k5 B J K L S, .k5 D E F G K
]
private def sp16 : List (OrigSpec) := [
  .k5 D E F G L, .k5 D E F G M, .k5 D E F G O, .k5 D E F G Q, .k5 D E F I K, .k5 D E F I L, .k5 D E F I M, .k5 D E F I O,
  .k5 D E F I Q, .k5 D E F K L, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F M O, .k5 D E F M Q, .k5 D E F O Q,
  .k5 D E F O R, .k5 D E G I L, .k5 D E G K L, .k5 D E G K M, .k5 D E G K Q, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O,
  .k5 D E G M Q, .k5 D E G O Q, .k5 D E G Q S, .k5 D E I K L, .k5 D E I K M, .k5 D E I K Q, .k5 D E I L O, .k5 D E I L Q
]
private def sp17 : List (OrigSpec) := [
  .k5 D E I M O, .k5 D E I M Q, .k5 D E I M R, .k5 D E I O Q, .k5 D E I O R, .k5 D E J K L, .k5 D E J K M, .k5 D E J L O,
  .k5 D E K M O, .k5 D E K M Q, .k5 D E K O R, .k5 D E L M O, .k5 D E L O Q, .k5 D E L O S, .k5 D E L Q S, .k5 D E L R S,
  .k5 D E M O Q, .k5 D E M R S, .k5 D F G K L, .k5 D F G K M, .k5 D F G K O, .k5 D F G K Q, .k5 D F G L M, .k5 D F G L O,
  .k5 D F G L Q, .k5 D F G L R, .k5 D F G M O, .k5 D F G M Q, .k5 D F G M R, .k5 D F G O Q, .k5 D F G O S, .k5 D F G Q S
]
private def sp18 : List (OrigSpec) := [
  .k5 D F G R S, .k5 D F I K L, .k5 D F I K Q, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O Q,
  .k5 D F I O S, .k5 D F I Q S, .k5 D F J K L, .k5 D F K M O, .k5 D F K M Q, .k5 D F K O R, .k5 D F L M O, .k5 D F L O Q,
  .k5 D F L O S, .k5 D F L Q R, .k5 D F L Q S, .k5 D F L Q T, .k5 D F L R S, .k5 D F M O Q, .k5 D F M Q S, .k5 D F O R S,
  .k5 D G I K L, .k5 D G I L O, .k5 D G I L Q, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R, .k5 D G I O Q, .k5 D G L M O
]
private def sp19 : List (OrigSpec) := [
  .k5 D G L M Q, .k5 D G L O Q, .k5 D G L O R, .k5 D G L O S, .k5 D G L Q S, .k5 D G L Q T, .k5 D G L R S, .k5 D G M O Q,
  .k5 D G M Q S, .k5 D G O Q S, .k5 D I J K L, .k5 D I K M Q, .k5 D I K R S, .k5 D I L O Q, .k5 D I L Q S, .k5 D I M O Q,
  .k5 D J K M O, .k5 D J Q R S, .k5 D L M O Q, .k5 D L M R S, .k5 E F J K L, .k5 E G I K L, .k5 E G I L O, .k5 E G L M O,
  .k5 E I J K L, .k5 E I J K M, .k5 E I J K Q, .k5 E I J K R, .k5 E I K M O, .k5 E I K M Q, .k5 E I K R S, .k5 E I L O Q
]
private def sp20 : List (OrigSpec) := [
  .k5 E I L R S, .k5 E I M R S, .k5 E J K L O, .k5 E J K L Q, .k5 E J K L S, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M R,
  .k5 E J K Q S, .k5 E J L M O, .k5 E J M O Q, .k5 E J Q R S, .k5 E J R S T, .k5 E K M O Q, .k5 E L M O Q, .k5 E L M O R,
  .k5 F G K M O, .k5 F G K O S, .k5 F G K Q S, .k5 F G L M O, .k5 F G L O Q, .k5 F G L O S, .k5 F G L Q S, .k5 F G L R S,
  .k5 F G M O Q, .k5 F G M Q S, .k5 F G M R S, .k5 F G O Q S, .k5 F G O Q T, .k5 F G O R S, .k5 F G O S T, .k5 F G Q R S
]
private def sp21 : List (OrigSpec) := [
  .k5 F I J K L, .k5 F I J K M, .k5 F I J K Q, .k5 F I K M O, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I K O R,
  .k5 F I K Q S, .k5 F I L M O, .k5 F I L M Q, .k5 F I L O Q, .k5 F I L Q S, .k5 F I L R S, .k5 F I M O Q, .k5 F I M O R,
  .k5 F I M O S, .k5 F I M Q S, .k5 F I M Q T, .k5 F I M R S, .k5 F J K M O, .k5 F J K M Q, .k5 F J K O Q, .k5 F J K O R,
  .k5 F J K R S, .k5 F J K R T, .k5 F J M O Q, .k5 F J M O R, .k5 F J M O S, .k5 F J M R S, .k5 F J Q R S, .k5 F K M O Q
]
private def sp22 : List (OrigSpec) := [
  .k5 F K M O S, .k5 F K M Q S, .k5 F K M S T, .k5 F K O Q S, .k5 F K Q R S, .k5 F K Q S T, .k5 F L M O Q, .k5 F L M O R,
  .k5 F L M O S, .k5 F L M Q S, .k5 F L M R S, .k5 F L M R T, .k5 F L M S T, .k5 F L O Q S, .k5 F L O Q T, .k5 F L O R S,
  .k5 F L O S T, .k5 F L Q R S, .k5 F L Q S T, .k5 F M Q R S, .k5 F O Q R S, .k5 F O Q S T, .k5 F Q R S T, .k5 G I J K L,
  .k5 G I J K M, .k5 G I J K O, .k5 G I J K Q, .k5 G I J K R, .k5 G I K M O, .k5 G I K M Q, .k5 G I K M T, .k5 G I K O Q
]
private def sp23 : List (OrigSpec) := [
  .k5 G I K O R, .k5 G I K O S, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O, .k5 G I L O Q, .k5 G I L O S, .k5 G I L Q R,
  .k5 G I L Q S, .k5 G I L R S, .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q S, .k5 G I M R S, .k5 G I O Q S, .k5 G I O Q T,
  .k5 G I O R S, .k5 G I O S T, .k5 G I Q R S, .k5 G I Q S T, .k5 G I R S T, .k5 G J M O Q, .k5 G J Q R S, .k5 G K M O Q,
  .k5 G K M Q S, .k5 G K Q R S, .k5 G L M O Q, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q S
]
private def sp24 : List (OrigSpec) := [
  .k5 G L M R S, .k5 G L M R T, .k5 G L M S T, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T, .k5 G L Q R S,
  .k5 G L Q S T, .k5 G L R S T, .k5 G M O Q S, .k5 G M O R S, .k5 G M Q R S, .k5 G M Q R T, .k5 G M R S T, .k5 G O Q R S,
  .k5 G O Q S T, .k5 G O R S T, .k5 G Q R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K M O,
  .k5 I J K M Q, .k5 I J K M S, .k5 I J K O Q, .k5 I J K Q T, .k5 I J K R S, .k5 I J L M O, .k5 I J L M S, .k5 I J M O Q
]
private def sp25 : List (OrigSpec) := [
  .k5 I J M R S, .k5 I J O R S, .k5 I J Q R S, .k5 I K M O Q, .k5 I K M O S, .k5 I K M Q S, .k5 I K Q R S, .k5 I L Q R S,
  .k5 I M O R S, .k5 I M Q R S, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R S, .k5 I O R S T, .k5 I Q R S T, .k5 J M Q R S,
  .k5 K M Q R S, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T,
  .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q S T, .k5 L O R S T
]
private def sp26 : List (OrigSpec) := [
  .k5 L Q R S T, .k5 M O Q R S, .k5 M O R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E G J, .k6 A B D E I J, .k6 A B D E I R,
  .k6 A B D E J K, .k6 A B D E J O, .k6 A B D E J Q, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E K O, .k6 A B D E K R, .k6 A B D E M O,
  .k6 A B D F I J, .k6 A B D F J O, .k6 A B D F J Q, .k6 A B D F J R, .k6 A B D F J T, .k6 A B D G I J, .k6 A B D J K R, .k6 A B D J R S,
  .k6 A B E G I J, .k6 A B E I J S, .k6 A B E I M R, .k6 A B E J K O, .k6 A B E J K T, .k6 A B E J S T, .k6 A B J K M O, .k6 A B J K M Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A B J K M R, .k6 A B J K O T, .k6 A B J K Q R, .k6 A B J K R S, .k6 A B J K R T, .k6 A B J M O Q, .k6 A B J O Q R, .k6 A B J O R S,
  .k6 A B J Q R T, .k6 A B J R S T, .k6 A B K O Q R, .k6 A B K Q S T, .k6 A B K R S T, .k6 A B O R S T, .k6 A D E G I J, .k6 A D E I J M,
  .k6 A D E I J O, .k6 A D E I J Q, .k6 A D E I J T, .k6 A D E I K O, .k6 A D E I Q R, .k6 A D E I R S, .k6 A D E J M Q, .k6 A D E J O S,
  .k6 A D E J O T, .k6 A D E J Q T, .k6 A D E J S T, .k6 A D F G I J, .k6 A D F I J M, .k6 A D F I J R, .k6 A D F I J T, .k6 A D F I M O
]
private def sp28 : List (OrigSpec) := [
  .k6 A D F J R S, .k6 A D J K O T, .k6 A D K M O R, .k6 A E F G I J, .k6 A E J K M O, .k6 A E J K O T, .k6 A E J K S T, .k6 A F G I J R,
  .k6 A F G I J T, .k6 A F J Q R T, .k6 A F J R S T, .k6 A I K M O R, .k6 A J K M O Q, .k6 A J K M O R, .k6 A J K M O T, .k6 A J K M Q R,
  .k6 A J K M R S, .k6 A J K M R T, .k6 A J K O R S, .k6 A J K Q R T, .k6 A J K Q S T, .k6 A J K R S T, .k6 A J O Q S T, .k6 A J O R S T,
  .k6 A K M O Q R, .k6 A K M R S T, .k6 A K O R S T, .k6 B D E G I J, .k6 B D E I J Q, .k6 B D E I J R, .k6 B D E I J S, .k6 B D E I J T
]
private def sp29 : List (OrigSpec) := [
  .k6 B D E I K O, .k6 B D E I K Q, .k6 B D E I K R, .k6 B D E I L M, .k6 B D E I M R, .k6 B D E I Q R, .k6 B D E J K M, .k6 B D E J K O,
  .k6 B D E J K Q, .k6 B D E J K R, .k6 B D E J K S, .k6 B D E J K T, .k6 B D E J L M, .k6 B D E J O S, .k6 B D E J O T, .k6 B D E J Q T,
  .k6 B D E J S T, .k6 B D E K O R, .k6 B D E K R S, .k6 B D E L M R, .k6 B D F G I J, .k6 B D F I J O, .k6 B D F I J Q, .k6 B D F I J R,
  .k6 B D F I J S, .k6 B D F I J T, .k6 B D F I K Q, .k6 B D F I K R, .k6 B D F I L M, .k6 B D F I Q R, .k6 B D F J O R, .k6 B D F J O S
]
private def sp30 : List (OrigSpec) := [
  .k6 B D F J R S, .k6 B D F J R T, .k6 B D F J S T, .k6 B D F K M O, .k6 B D F K M R, .k6 B D F K O T, .k6 B D F K Q R, .k6 B D F M O R,
  .k6 B D G I J T, .k6 B D I K M O, .k6 B D I K M Q, .k6 B D I K M R, .k6 B D I K O R, .k6 B D I K Q R, .k6 B D J K M R, .k6 B D J K O T,
  .k6 B D J K Q R, .k6 B D J K R S, .k6 B D J M O R, .k6 B D J M R T, .k6 B D J Q R T, .k6 B D J R S T, .k6 B D K M Q R, .k6 B E F G I J,
  .k6 B E F I K R, .k6 B E F I L M, .k6 B E I K M R, .k6 B E I K Q R, .k6 B E I L M R, .k6 B E I L Q R, .k6 B E I M O Q, .k6 B E J K O T
]
private def sp31 : List (OrigSpec) := [
  .k6 B E J K S T, .k6 B J K M O Q, .k6 B J K M O R, .k6 B J K M O T, .k6 B J K M Q R, .k6 B J K M R S, .k6 B J K M R T, .k6 B J K Q R T,
  .k6 B J K Q S T, .k6 B J K R S T, .k6 B J M Q S T, .k6 B J M R S T, .k6 B J O Q S T, .k6 B J O R S T, .k6 B K M O Q R, .k6 B K M Q R T,
  .k6 B K M Q S T, .k6 B K M R S T, .k6 B K O Q R T, .k6 B K O R S T, .k6 D E J K S T, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q,
  .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I J T, .k6 D F G I K O, .k6 D F G I M O, .k6 D G L M Q R, .k6 D J K M O Q, .k6 D J K M R T
]
private def sp32 : List (OrigSpec) := [
  .k6 D J O R S T, .k6 D K M R S T, .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T,
  .k6 E F G I K O, .k6 E F G I M O, .k6 E F G I Q R, .k6 E F G L M Q, .k6 E F I K M O, .k6 E F I K M R, .k6 E F I K Q S, .k6 E F I K R T,
  .k6 E F I M R S, .k6 E F I M R T, .k6 E F I O R T, .k6 E F I Q R T, .k6 E F I R S T, .k6 E F K M R S, .k6 E F K M R T, .k6 E F K Q R T,
  .k6 E F K Q S T, .k6 E F L M R S, .k6 E F O R S T, .k6 E G I K O R, .k6 E G I K O T, .k6 E G K Q R T, .k6 E I K M O T, .k6 E I K M R S
]
private def sp33 : List (OrigSpec) := [
  .k6 E I K R S T, .k6 E I L M S T, .k6 E I O R S T, .k6 E J K M O R, .k6 E J K M R T, .k6 E J K Q R T, .k6 E J K Q S T, .k6 E J O R S T,
  .k6 F G I J M Q, .k6 F G I J O Q, .k6 F G I J R S, .k6 F G I K M Q, .k6 F G K M R S, .k6 F G L M Q R, .k6 F G L O Q R, .k6 F G L Q R T,
  .k6 F I L Q R T, .k6 G K M R S T, .k6 I K M Q R T, .k6 I K M R S T, .k6 I K O R S T, .k6 I M O Q R T, .k6 I M O R S T, .k6 J K M O Q R,
  .k6 J K M O R S, .k6 J K M O R T, .k6 J K M O S T, .k6 J K M Q R T, .k6 J K M Q S T, .k6 J K M R S T, .k6 J K O Q R T, .k6 J K O Q S T
]
private def sp34 : List (OrigSpec) := [
  .k6 J K O R S T, .k6 J L O Q S T, .k6 J L O R S T, .k6 J M O Q S T, .k6 K L O Q R T, .k6 K L O Q S T, .k6 K L O R S T, .k6 K M O Q R T,
  .k6 K M O Q S T, .k6 K M O R S T, .j44 A G E F B D, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G, .j44 A I E F B D, .j44 A I E F D G,
  .j35 A J B B D E, .j35 A J B D E I, .j35 A J B D F I, .j35 A J B F G I, .j35 A J D F G I, .j35 A J E B D F, .j35 A J E B D I, .j35 A J E D F I,
  .j35 A J E F G I, .j35 A K E B D F, .j35 A K J B D E, .j35 A K J B D F, .j35 A K J B D G, .j35 A K J B D I, .j35 A K J B E F, .j35 A K J B E I
]
private def sp35 : List (OrigSpec) := [
  .j35 A K J B F I, .j35 A K J D E I, .j35 A K J D F I, .j35 A K J D G I, .j35 A K J E F I, .j35 A K J F G I, .j44 A L J K B D, .j44 A L J K B E,
  .j44 A L J K D E, .j44 A L J K D G, .j44 A L J K E F, .j44 A L J K F G, .j44 A M B E D F, .j44 A M B E D G, .j44 A M E F B D, .j44 A M E I D F,
  .j44 A M J K D L, .j35 A M J B D E, .j35 A M J D E I, .j35 A M K B D E, .j35 A M K B D F, .j35 A M K B D G, .j35 A M K B E I, .j35 A M K B E J,
  .j35 A M K B J L, .j35 A M K D E I, .j35 A M K D F I, .j35 A M K D I L, .j35 A M K E J L, .j35 A M K F G L, .j35 A O B D E J, .j35 A O B J K M
]
private def sp36 : List (OrigSpec) := [
  .j35 A O J B D E, .j35 A O J B D F, .j35 A O J B D K, .j35 A O J B E I, .j35 A O J B E K, .j35 A O J D E I, .j35 A O J D E K, .j35 A O J D I K,
  .j35 A O J D I M, .j35 A O J E F K, .j35 A O J E I K, .j35 A O J E K M, .j35 A O K B E J, .j44 A R E J K M, .j44 A R J K K M, .j44 B G D F D E,
  .j44 B I E F D G, .j35 B I E D F G, .j35 B J E D F I, .j35 B J E D G I, .j35 B K D D E J, .j35 B K J D E I, .j35 B K J D F I, .j35 B K J D G I,
  .j35 B K J E F I, .j44 B L J K D E, .j44 B L J K D F, .j44 B L J K D G, .j44 B L J K E F, .j44 B L J K E I, .j44 B M D K G I, .j44 B M E F D G
]
private def sp37 : List (OrigSpec) := [
  .j44 B M E F D L, .j44 B M E G D L, .j44 B M E I D F, .j44 B M E I D L, .j44 B M E K D G, .j44 B M E K D I, .j44 B M J K D F, .j44 B M J K D G,
  .j35 B M J D G I, .j35 B M K D E I, .j35 B M K D E J, .j35 B M K D E L, .j35 B M K D F L, .j35 B M K D I L, .j35 B M K D J L, .j35 B M K E I L,
  .j35 B M K E J L, .j44 B O J L D F, .j35 B O J D E I, .j35 B O J D E J, .j35 B O J D E K, .j35 B O J D F I, .j35 B O J D F J, .j35 B O J D F K,
  .j35 B O J D F M, .j35 B O J D I M, .j35 B O J E F K, .j35 B O J E F M, .j35 B O J E I K, .j35 B O J E I M, .j35 B O J J K M, .j35 B O K D E I
]
private def sp38 : List (OrigSpec) := [
  .j35 B O K D E J, .j35 B O K D I M, .j35 B O K E I M, .j35 B O K E J M, .j44 B Q J K D F, .j35 B Q J D F K, .j44 B R E J I O, .j44 B R E J K M,
  .j35 B R J D E I, .j35 B R J D F K, .j35 B R J D F M, .j35 B R J D G K, .j35 B R J D I M, .j35 B R J D I Q, .j35 B R J D K M, .j35 B R J E M O,
  .j35 B R J G I K, .j35 B R K D I M, .j35 B R K E I M, .j35 B R K E I O, .j35 B R O D F K, .j35 B R O E I M, .j35 B R O J K M, .j44 D I E F F G,
  .j35 D J E F G I, .j44 D K E F F I, .j44 D K E I F I, .j35 D K J F G I, .j44 D L E I F G, .j44 D L I K F G, .j44 D L J K F G, .j44 D M E F G I
]
private def sp39 : List (OrigSpec) := [
  .j44 D M E F G L, .j44 D M E I F G, .j44 D M E I F L, .j44 D M E I G L, .j44 D M E K F G, .j44 D M E K F I, .j44 D M E K F L, .j44 D M E K G I,
  .j44 D M E K G L, .j44 D M E K I L, .j44 D M F I G L, .j44 D M F K G I, .j44 D M F K G L, .j44 D M F K I L, .j44 D M I K F L, .j44 D M J K F G,
  .j44 D M J K F L, .j44 D M J K G L, .j35 D M J F G L, .j35 D M K F G L, .j35 D M K F I L, .j44 D O E G F L, .j44 D O E M F G, .j44 D O F M G I,
  .j35 D O J F G I, .j44 D Q E G F L, .j44 D Q E I F K, .j44 D Q E I F O, .j44 D Q E I G L, .j44 D Q E J G L, .j44 D Q E K G M, .j44 D Q F I G L
]
private def sp40 : List (OrigSpec) := [
  .j44 D Q F I G M, .j44 D Q F I G O, .j44 D Q F K G M, .j44 D Q F K G O, .j44 D Q F M G O, .j44 D Q G K F M, .j44 D Q G K F O, .j44 D Q I K F L,
  .j44 D Q I K F O, .j44 D Q I M F L, .j44 D Q I M F O, .j44 D Q J L F O, .j44 D Q K M F O, .j35 D Q I F L M, .j35 D Q J F L M, .j44 D R E F F J,
  .j44 D R E F L M, .j44 D R E I F Q, .j44 D R E J I O, .j44 D R E K G O, .j44 D R E K L M, .j44 D R E K L O, .j44 D R E K M O, .j44 D R E O G I,
  .j44 D R E O G M, .j44 D R E O I L, .j44 D R E O I M, .j44 D R E O K M, .j44 D R F G L M, .j44 D R F G L O, .j44 D R F G L Q, .j44 D R F I G Q
]
private def sp41 : List (OrigSpec) := [
  .j44 D R F L G Q, .j44 D R F M G Q, .j44 D R F M L Q, .j44 D R F O M Q, .j44 D R G M F Q, .j44 D R I L F Q, .j44 D R I M F Q, .j35 D R J I M O,
  .j35 D R J I M Q, .j44 E K I J F I, .j35 E K J F G I, .j44 E L I K F G, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K G I, .j44 E M G I F L,
  .j44 E M I K F G, .j44 E M I K F L, .j44 E M I K G L, .j44 E M J K F G, .j44 E M J K F I, .j44 E M J K F L, .j44 E M J K G L, .j44 E M J K I L,
  .j35 E M J F G I, .j35 E M K F G L, .j44 E O I K F L, .j44 E O I L F G, .j44 E O I L F I, .j44 E O I M F G, .j44 E O I M F L, .j44 E O I M G L
]
private def sp42 : List (OrigSpec) := [
  .j44 E O J K F G, .j44 E O J K F L, .j44 E O J K G M, .j44 E O J K I L, .j44 E O J L F G, .j44 E O J M F G, .j44 E O J M F I, .j44 E O J M F L,
  .j44 E O J M G L, .j44 E O K M F I, .j35 E O I F G I, .j35 E O J F G I, .j35 E O J F G K, .j35 E O J F G M, .j35 E O J F I K, .j35 E O J F I M,
  .j35 E O J F K M, .j35 E O J G I J, .j35 E O J G I M, .j35 E O J I K M, .j35 E O K F I M, .j35 E O M F G I, .j44 E Q I K F G, .j44 E Q I K G L,
  .j44 E Q I K L M, .j44 E Q I M F G, .j44 E Q I M F L, .j44 E Q I M F O, .j44 E Q I M G L, .j44 E Q I O F G, .j44 E Q I O F L, .j44 E Q J K F G
]
private def sp43 : List (OrigSpec) := [
  .j44 E Q J K G L, .j44 E Q J K G M, .j44 E Q J K I L, .j44 E Q J L F G, .j44 E Q J M F G, .j44 E Q J M F L, .j44 E Q J M I O, .j44 E Q J O F G,
  .j44 E Q J O F I, .j44 E Q J O F L, .j44 E Q K O F I, .j44 E Q K O I K, .j35 E Q I F G M, .j35 E Q I F L O, .j35 E Q I G L M, .j35 E Q J F G I,
  .j35 E Q J F G K, .j35 E Q J F G M, .j35 E Q J F G O, .j35 E Q J F I K, .j35 E Q J F I M, .j35 E Q J F I O, .j35 E Q J F L M, .j35 E Q J F L O,
  .j35 E Q J G I K, .j35 E Q J G I O, .j35 E Q J G K M, .j35 E Q J G K O, .j35 E Q J G L M, .j35 E Q J G L O, .j35 E Q J I K O, .j35 E Q J I L M
]
private def sp44 : List (OrigSpec) := [
  .j35 E Q J I L O, .j35 E Q K F G I, .j44 E R I J L M, .j44 E R I K L M, .j44 E R I M F G, .j44 E R I M F O, .j44 E R I O F G, .j44 E R I O F L,
  .j44 E R I O G L, .j44 E R I O G Q, .j44 E R I O L Q, .j44 E R J K F O, .j44 E R J K G O, .j44 E R J M F G, .j44 E R J M G O, .j44 E R J M G Q,
  .j44 E R J M I O, .j44 E R J M I Q, .j44 E R J O F G, .j44 E R J O F M, .j44 E R J O G L, .j44 E R J O I L, .j44 E R J O I M, .j44 E R J O K M,
  .j44 E R K O F G, .j44 E R K O I K, .j44 E R K O I L, .j44 E R L M I O, .j35 E R I F L O, .j35 E R I G M O, .j35 E R J F G I, .j35 E R J F G J
]
private def sp45 : List (OrigSpec) := [
  .j35 E R J F G K, .j35 E R J F G L, .j35 E R J F G M, .j35 E R J F G O, .j35 E R J F G Q, .j35 E R J F I J, .j35 E R J F I K, .j35 E R J F I L,
  .j35 E R J F I M, .j35 E R J F I O, .j35 E R J F I Q, .j35 E R J F J Q, .j35 E R J F K M, .j35 E R J F K O, .j35 E R J F K Q, .j35 E R J F L M,
  .j35 E R J F L O, .j35 E R J F L Q, .j35 E R J F M O, .j35 E R J F M Q, .j35 E R J G I J, .j35 E R J G I K, .j35 E R J G I M, .j35 E R J G I O,
  .j35 E R J G I Q, .j35 E R J G K M, .j35 E R J G K O, .j35 E R J G K Q, .j35 E R J G L M, .j35 E R J G L O, .j35 E R J G L Q, .j35 E R J G M O
]
private def sp46 : List (OrigSpec) := [
  .j35 E R J G M Q, .j35 E R J G O Q, .j35 E R J I K M, .j35 E R J I K O, .j35 E R J I K Q, .j35 E R J I L M, .j35 E R J I L O, .j35 E R J I L Q,
  .j35 E R J I M O, .j35 E R J I M Q, .j35 E R J J K M, .j35 E R J J K Q, .j35 E R J K M O, .j35 E R J K M Q, .j35 E R J L O Q, .j35 E R J M O Q,
  .j44 E S J R I Q, .j35 E S J F G M, .j35 E S J F G R, .j35 E S J F I R, .j35 E S J F J R, .j35 E S J F L R, .j35 E S J F M R, .j35 E S J G J R,
  .j35 E S J G L M, .j35 E S J G M R, .j35 E S J I K R, .j35 E S J I L M, .j35 E S J I M R, .j35 E S J K M R, .j35 E T J F I J, .j35 E T J F I K
]
private def sp47 : List (OrigSpec) := [
  .j35 E T J G I J, .j35 E T J G M R, .j35 E T J G O Q, .j35 E T J I K O, .j35 E T J I K R, .j35 E T J I O R, .j35 E T J I Q R, .j35 E T J I R S,
  .j35 E T J K M O, .j35 E T J K M R, .j35 E T J K Q R, .j35 E T J K Q S, .j35 E T J K R S, .j35 E T J L O R, .j35 E T J L R S, .j35 E T J O R S,
  .j44 F L J K G I, .j44 F L J K G K, .j44 F L J K I K, .j44 F M I K G L, .j44 F M J K G I, .j44 F M J K G L, .j44 F M J K I L, .j44 F O I M G L,
  .j44 F O J K G I, .j44 F O J K G L, .j44 F O J K I M, .j44 F O K M G I, .j44 F O K M G L, .j44 F O K M I L, .j44 F O L M G L, .j44 F Q I K G I
]
private def sp48 : List (OrigSpec) := [
  .j44 F Q I K G L, .j44 F Q I K G M, .j44 F Q I K G O, .j44 F Q I K L M, .j44 F Q I K L O, .j44 F Q I K M O, .j44 F Q I L G O, .j44 F Q I M G L,
  .j44 F Q I M G O, .j44 F Q I O G L, .j44 F Q J K G I, .j44 F Q J K G L, .j44 F Q J K G M, .j44 F Q J K G O, .j44 F Q J K I L, .j44 F Q J K K L,
  .j44 F Q J K L M, .j44 F Q J O G L, .j44 F Q J O I L, .j44 F Q K M G I, .j44 F Q K M G L, .j44 F Q K M G M, .j44 F Q K M G O, .j44 F Q K M I L,
  .j44 F Q K M I O, .j44 F Q K O G L, .j44 F Q K O I L, .j44 F Q M O G L, .j35 F Q I G L O, .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J G M O
]
private def sp49 : List (OrigSpec) := [
  .j35 F Q J I L M, .j35 F Q J I L O, .j35 F Q J I M O, .j35 F Q K G I M, .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q K G M O, .j35 F Q K I L M,
  .j35 F Q M G I J, .j44 F R G M L Q, .j44 F R I K L O, .j44 F R I K L Q, .j44 F R I M G Q, .j44 F R I M L O, .j44 F R I M O Q, .j44 F R I O L Q,
  .j44 F R J K G I, .j44 F R J K G Q, .j44 F R J K I M, .j44 F R J K L M, .j44 F R J K L Q, .j44 F R J K M Q, .j44 F R J K O Q, .j44 F R J O G L,
  .j44 F R J O G Q, .j44 F R J O I L, .j44 F R K O G L, .j44 F R K O G Q, .j44 F R K O I L, .j44 F R K O I M, .j44 F R K O I Q, .j44 F R M O G Q
]
private def sp50 : List (OrigSpec) := [
  .j35 F R J G I K, .j35 F R J G I Q, .j35 F R J G L M, .j35 F R J G L O, .j35 F R J G L Q, .j35 F R J G M O, .j35 F R J G M Q, .j35 F R J G O Q,
  .j35 F R J I L M, .j35 F R J I L O, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I M Q, .j35 F R J I O Q, .j35 F R J L O Q, .j35 F R J M O Q,
  .j35 F R O G I L, .j35 F R O G M Q, .j35 F R O I L Q, .j35 F R O I M Q, .j44 F S I M L Q, .j44 F S J K G I, .j44 F S J K G M, .j44 F S K M L Q,
  .j44 F S K Q L O, .j44 F S K R I Q, .j44 F S K R L M, .j44 F S K R L Q, .j44 F S M O I Q, .j44 F S M Q I M, .j44 F S M Q I O, .j44 F S M R I O
]
private def sp51 : List (OrigSpec) := [
  .j44 F S M R I Q, .j35 F S J G L M, .j35 F T J G I J, .j35 F T J O R S, .j44 G Q I K L M, .j44 G Q I K L O, .j44 G Q I K M O, .j44 G Q I M L O,
  .j44 G Q J K K M, .j44 G Q J K L O, .j44 G Q K M L O, .j35 G Q I K L M, .j44 G R I K L M, .j44 G R I K L O, .j44 G R I K L Q, .j44 G R I K M O,
  .j44 G R I K M Q, .j44 G R I K O Q, .j44 G R I M L Q, .j44 G R I M O Q, .j44 G R I O L Q, .j44 G R I O M Q, .j44 G R J K L Q, .j44 G R J K M Q,
  .j44 G R J K O Q, .j44 G R K O L Q, .j44 G R K O M Q, .j44 G R L M O Q, .j44 G R M O L Q, .j35 G R I K M Q, .j35 G R I L M Q, .j35 G R I L O Q
]
private def sp52 : List (OrigSpec) := [
  .j35 G R I M O Q, .j35 G R J M O Q, .j44 G S I R M Q, .j44 G S J R L Q, .j44 G S K Q L O, .j44 G S K Q M O, .j44 G S K R L M, .j44 G S K R L O,
  .j44 G S K R L Q, .j44 G S K R M O, .j44 G S K R M Q, .j44 G S K R O Q, .j44 G S L M O Q, .j44 G S M R L O, .j44 G S M R O Q, .j44 G T J K Q S,
  .j44 G T J K R S, .j44 G T M O Q S, .j44 G T M R Q S, .j44 G T O R Q S, .j44 G T Q R I J, .j44 G T Q R O S, .j44 G T R S O Q, .j44 I O J K K M,
  .j44 I Q J K K M, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q K M L O, .j35 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O
]
private def sp53 : List (OrigSpec) := [
  .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J O K M, .j44 I R J O K Q, .j44 I R J O L Q, .j44 I R J O M Q,
  .j44 I R K O L Q, .j44 I R K O M Q, .j44 I R M O L Q, .j35 I R J K M O, .j35 I R J K M Q, .j35 I R J K O Q, .j35 I R J L M Q, .j35 I R J L O Q,
  .j35 I R J M O Q, .j35 I R K L O Q, .j44 I S J K L R, .j44 I S J K M R, .j44 I S J K O Q, .j44 I S J K O R, .j44 I S J R K M, .j44 I S J R K Q,
  .j44 I S J R L M, .j44 I S J R L O, .j44 I S J R L Q, .j44 I S J R M Q, .j44 I S J R O Q, .j44 I S K Q L O, .j44 I S K R L M, .j44 I S K R L O
]
private def sp54 : List (OrigSpec) := [
  .j44 I S K R L Q, .j44 I S K R M Q, .j44 I S M Q L O, .j44 I S M R L O, .j44 I S M R L Q, .j44 I S M R O Q, .j44 I S O R M Q, .j44 I S Q R K M,
  .j44 I S Q R L M, .j44 I S Q R L O, .j44 I S Q R M O, .j35 I S J K M R, .j35 I S J L M R, .j35 I S J L O R, .j35 I S J M O R, .j44 I T J K M O,
  .j44 I T J K M R, .j44 I T J K Q R, .j44 I T J K Q S, .j44 I T J S K R, .j44 I T J S L Q, .j44 I T J S M R, .j44 I T J S O Q, .j44 I T J S O R,
  .j44 I T M R O Q, .j44 I T M R O S, .j44 I T M R Q S, .j44 I T O R Q S, .j44 I T Q R O S, .j44 I T R S O Q, .j35 I T J K M O, .j35 I T J K M R
]
private def sp55 : List (OrigSpec) := [
  .j35 I T J K O R, .j35 I T J K O S, .j35 I T J K Q R, .j35 I T J K Q S, .j35 I T J K R S, .j35 I T J L O R, .j35 I T J L Q R, .j35 I T J L Q S,
  .j35 I T J L R S, .j35 I T J M O S, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O Q S, .j35 I T J O R S, .j35 J Q K K M O,
  .j35 J R K L O Q, .j35 J R K M O Q, .j35 J R O K M Q, .j35 J R Q K M O, .j44 J S M O O R, .j44 J S Q R M O, .j35 J S K L O Q, .j35 J S O K M R,
  .j35 J S R K M O, .j35 J S R K M Q, .j35 J T K L Q S, .j35 J T K M Q S, .j35 J T K M R S, .j35 J T K O R S, .j35 J T O K M R, .j35 J T O K Q S
]
private def sp56 : List (OrigSpec) := [
  .j35 J T O K R S, .j35 J T Q K M R, .j35 J T Q K Q R, .j35 J T R O Q S, .j35 J T S K M O, .j35 J T S K M Q, .j35 J T S K M R, .j35 J T S K O Q,
  .j35 J T S K O R, .j35 J T S K Q S, .j35 J T S M O Q, .j35 J T S O R S, .j35 K R O M O Q, .j44 K S M Q L O, .j44 K S Q R L O, .j44 K S Q R L Q,
  .j44 K S Q R M O, .j35 K S R L O Q, .j35 K S R M O Q, .j44 K T O R Q S, .j44 K T Q R O S, .j44 K T R S M O, .j44 K T R S O Q, .j35 K T O L Q R,
  .j35 K T O L Q S, .j35 K T O M Q R, .j35 K T O M Q S, .j35 K T O M R S, .j35 K T R M O Q, .j35 K T R M Q S, .j35 K T R O Q S, .j44 L S M R O Q
]
private def sp57 : List (OrigSpec) := [
  .j44 L T M O Q R, .j44 L T M O Q S, .j44 L T M O R S, .j44 L T M R O Q, .j44 L T M R Q S, .j44 L T M R R S, .j44 L T O R Q S, .j44 L T Q R O S,
  .j44 L T R S O Q, .j44 M S Q R O Q, .j44 M T Q R O Q, .j44 M T Q R O S, .j44 M T Q R R S, .j44 M T R S O Q, .j35 M T R O Q S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28)))))) (.node (.node (.node (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35)))) (.node (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))) (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))))) (.node (.node (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))) (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49)))) (.node (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.leaf sp53))) (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N G L Q,P J K T,P G L M,N J K M],[k A A A,k A A G,k A A J,k A A K,k A A Q,k D S G,k I A D,k A M T,k D F G,k D B D,k F S G,k A I S,k E O K,k E M K,k G F E,k D D E]), ([P B E J,P A D F,P I M O,N I M Q,P O Q R,P Q R T,P E J K,P K O T,P J K T],[k A A A,k A A B,k A A J,k A A K,k E S Q,k E I L,k D J J,k E O K,k D Q E,k I A J,k A F L,k E T T,k D G E,k D D S,k F G L,k F Q T]),
  ([P E J K,P K O T,P I M O,N I M Q,P D G I,P O Q R,P Q R T,N F G L,N E J Q,P G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A L T,k D M R,k D S F,k D G J,k I B J,k D T T,k I R S,k E O K,k F S G,k G A M,k B Q J,k B S E,k J E R,k F L T,k F M A,k D G E,k B O E,k I A J,k F I D,k E L D]), ([P M R S,P O Q R,P Q R T,P M Q R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B R,k D K G,k D S F,k A A F,k A Q M,k G T R,k A A L,k B B Q,k A Q L,k D T B,k B J A,k E T S,k F F M,k J D K,k D B I,k D Q B,k I A B,k I A E,k F D F,k F G F,k D B D,k A Q R,k D L O,k D R E,k D T J,k E A J,k A I S,k D Q O,k F O K,k I A D,k E M K,k A M F,k D A R,k F B F,k G J Q,k I T J,k D T T,k A T D,k D I L,k I R S,k D D G,k J E Q,k J E S,k D E D,k G E J,k G F A,k G F D,k D F K,k D M G,k A F A,k E Q B,k G F T,k B M S,k F F O,k E G E,k E G L,k D S Q,k D D K,k G T A]),
  ([P D F G,N B D F,P D E J,N M R S,P E G M,N D J K,P F L M,P M Q R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A M,k B L O,k D S F,k F S K,k A A L,k B L M,k F A J,k I S Q,k D S M,k F F K,k F T Q,k F T R,k D M J,k B M S,k G S S,k E G L]), ([P F G L,P G L Q,P Q R T,P M Q R,P G L M],[k A A B,k A A K,k A A M,k A A Q,k B L O,k A Q M,k I A D,k A A L,k B L M,k A Q L,k F F K,k D B I,k I D B,k F D E]),
  ([N F G L,N E J K,P F L M,P M Q R,P Q R T,N M R S,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k B L O,k D E D,k D S F,k A M T,k A A L,k D A R,k B L M,k D B D,k B J A,k F B F,k G E J,k A I S,k I S Q,k I S T,k I T J,k E M K,k D S M,k A S G,k F F K,k J D I,k A T D,k G F A,k D D G,k B R S,k D F K,k D M G,k F I B,k E Q B,k G F T,k J F A,k E K S]), ([P A B D,N K M Q,P K M O,P M O T,N A J K,P D E J],[k A A J,k E G L,k F I J,k G T G,k D E I]),
  ([P I K M,P M O T,P K M O],[k A A A,k A A B,k A A J,k F D O,k I S O,k B B R,k D K G,k B B Q,k E M Q,k D D K]), ([N E J K,P O R S,P Q R T,P R S T,P M Q R],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B L O,k D A D,k D E D,k D K T,k D L A,k A A F,k A Q M,k G T R,k B L T,k A A L,k B L M,k A D L,k F G E,k A Q L,k B M A,k B K A,k D B I,k J E T,k F D E,k B K M,k B L I,k D R J,k E A R,k A Q O,k B K L,k B L G,k D Q R,k D Q L,k D Q M,k D T I,k J F D,k E S A,k G E L,k I A D,k J F B,k F T T,k A E O,k B G B,k E L S,k E T E,k F F K,k E B F,k D B S,k F F R,k D G L,k J D F,k J D R,k J F E,k J F F,k B M Q,k D O B,k D S M,k E R D,k F M E,k F D L,k I F L,k I O G,k D G B]),
  ([P O R S,P Q R T,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k E D B,k A A F,k A Q M,k B L T,k A A L,k F G E,k A Q L,k B M A,k F G D,k B K A,k D B I,k B J R,k G O L,k E F I,k A Q O,k B J A,k J E T,k J F G,k B L I,k D Q M,k E A R,k A M B,k F E D,k G R J,k B L G,k B I A,k I M T,k I B J,k D Q D,k I A B,k I A D,k A M F,k D T T,k J D I,k D I L,k D T J,k I R S,k J E S,k J E Q]), ([P E J K,N B K M,P J K T,N F I L,P G O Q,P L O Q,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A L T,k D J J,k D M R,k D S F,k A A F,k E O K,k I B M,k I M J,k D O I,k A F L,k F S G,k D G A,k D D O,k B Q K,k B S G,k F O Q,k F L T,k F G L,k E I L]),
  ([N E J K,N F I Q,P G O Q,P D G I,P L Q R,P Q R T,N F I L,N D E G,P F G L],[k A A A,k A A B,k A A J,k A A Q,k D E D,k D M R,k D S F,k G E L,k D B D,k A E M,k D A T,k I B E,k I T E,k E R G,k G S O,k E G L,k B M Q,k B O G,k E Q I,k G A S]), ([N J K M,P K M Q,P Q R T,N O R S,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D S G,k E D F,k A A F,k G T R,k E B F,k A R O,k A S Q,k D T B,k A T L,k D T T,k I A E,k E A E,k I R S,k D B D,k A M F,k J E Q,k A I S,k F D A,k B A J,k D I Q,k D M A,k E A J,k E M K,k E B D,k A I D,k F G F,k B K O,k E B Q,k J F K,k A L T,k J F J,k I M I,k E T Q,k E A O]),
  ([P K M Q,N G L Q,P Q R T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J F L,k E D E,k A A F,k G T R,k E B F,k A A L,k B G I,k F F K,k E F E,k A S Q,k D T B,k B I G,k G R J,k E B L,k E E I,k B L B,k D T T,k E T F,k B A K,k B E Q,k B B B,k F M I,k D I Q,k D M A,k F E R,k A F I,k A I D,k D B D,k J F K,k F D A]), ([P F G L,N M R S,P M R T,N O R S,P Q R T,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E D G,k D M R,k E D B,k A A F,k A Q M,k G T R,k A A L,k E F E,k A Q L,k E T E,k F A Q,k F E B,k D B I,k F M I,k F S O,k D E D,k G E L,k F D E,k D A T,k I D E,k E B Q,k B M D,k F G B,k B M B,k D E L,k D T D,k F F I,k D Q Q,k I A K,k I A L,k I A M,k F F D,k D T R,k E B A,k E B D,k D B D,k G T M,k I T D,k F B T,k E G L,k B M Q,k E Q I,k D G D,k D G F,k F B S,k I R D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N G L Q,N O R S,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k J F M,k D S F,k A A L,k D Q D,k E E R,k F F M,k B L O,k B L M,k E L S,k J F O,k B R Q,k E L G,k F J D,k I S Q,k D S M]), ([N K M Q,N I J T,P Q R T,N G I K],[k A A M,k D S M,k E E R,k A A L,k B L O,k I S Q,k B L M]),
  ([P L M Q,N D J Q,P D E J,P Q R T,N G K M,P E F G,P G L M,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A T O,k F B K,k I J B,k D K G,k D S F,k A A F,k D J S,k A O G,k F B F,k A M F,k I S T,k G J Q,k D R B,k E A I,k D T T,k G J R,k D E T,k D L R,k E K K,k E Q B,k J B R,k B Q O,k D R G,k G B O,k B M S,k E G E,k E G L,k G A J,k G T E]), ([N F G L,N E J K,P M O R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B B R,k D A D,k D E D,k D S F,k A M T,k A O B,k A A F,k A A L,k D A R,k B B Q,k A D L,k D B D,k D M A,k F B B,k F B F,k G E J,k A R T,k A I S,k E D T,k J F R,k E M K,k A M F,k E S B,k D B T,k G J Q,k G K J,k J F S,k E F I,k B J A,k F E T,k F F K,k I T J,k I S T,k D S L,k G F A,k G F E,k A T D,k D D D,k D D G,k I J D,k G Q Q,k E F M,k D M G,k F G F]),
  ([P G L M,N G I K,P M O R,P Q R T,P F G L,P G L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k J F B,k B B R,k D K G,k B S B,k I A D,k A A L,k E F I,k B B Q,k F B K,k I D M,k B Q E,k E L I,k E D T,k J A A,k E J S,k D S L,k D D K,k G Q T]), ([N K M O,N G I K,N D F G,P A D E,N I J T,P K M Q,P Q R T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D S L,k B B R,k D K G,k A Q M,k A A L,k B D T,k B B Q,k A Q L,k G Q T,k I S T,k D B I,k D D K,k D R B,k G O L,k E G E,k E J S,k F G S,k D G K,k B M Q,k E D T,k F R D,k E J G]),
  ([N G I K,N I J T,P D E J,P Q R T,P G L Q,P F G L,N D F G,P A D E,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J F R,k J G A,k E D A,k A A F,k A Q M,k G T R,k I B K,k A E L,k J G B,k B A O,k A T Q,k D I Q,k D K F,k E A L,k A Q L,k D T B,k D D A,k J B R,k D B I,k E M A,k E T F,k F D M,k I S T,k F D F,k A S E,k G I F,k I A R,k I E F,k D T T,k F I S,k D B D,k G A L,k F D A,k G T E,k G A Q,k E G L,k F M E,k B M Q]), ([P A B D,P G M Q,P D G M,P K Q R,P Q R T,N A J K,P D E J],[k A A J,k E G L,k F I J,k G T J,k G A O]),
  ([N G L M,P K M O,P G L Q,P F I K,N D F G,P D E J,P J K Q,P Q R T,P I L Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B A L,k B A O,k D F E,k A A F,k E O G,k A Q M,k G T R,k B E R,k B A J,k D I Q,k E A L,k G E L,k A Q L,k D T B,k B A I,k J B R,k B Q E,k D B I,k E M A,k E T F,k J A T,k F D F,k F J I,k E K I,k I E F,k B R B,k D B D,k J G E,k G K B,k B M Q,k F M E,k D G D,k G A Q,k I R J,k F D A]), ([P K M O,P F I K,P Q R T,P M O R,P G L Q,P F G L,N D F G,P D E J],[k A A B,k A A K,k A A M,k F E Q,k B S B,k I B K,k E E F,k J G F,k I A D,k J F B,k J A A,k E F I,k E L I,k I D M]),
  ([P G L M,P B D F,N K M O,N I M O,P I O R,P Q R T,P D E J,P F G L,P L M Q,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A M,k F B K,k F E M,k G K L,k E D F,k D M R,k E D B,k A Q M,k G T R,k A A L,k I B K,k B Q E,k E E Q,k A M F,k E O Q,k A Q L,k E K E,k E D T,k J A S,k J A T,k D B I,k E Q E,k J B O,k G O L,k D G D,k D T E,k D Q R,k I A L,k I A M,k J A D,k E B E,k D B D,k G G E,k G O G,k D G G,k I S I]), ([N K Q R,P I M R,N K M O,N I M O,P F I K,P B D F,P G I K,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k E D B,k A Q M,k G T R,k E E E,k A A L,k J B O,k A Q L,k E Q J,k D T E,k D B I,k D G D,k G O L,k G O G,k I A M,k D B D]),
  ([P B D F,N I M O,P I M Q,P D E J,P L M Q,P J K Q,P Q R T,N K M O,P G I K,P E G I,N M R S,P I O R,P F G L,P E G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J G I,k E D F,k A M S,k A A F,k A Q M,k G T R,k A A L,k A M R,k A Q L,k A S J,k D T B,k B G L,k D B I,k D T M,k J G J,k B G R,k E T F,k F D F,k A M F,k F M E,k I E F,k D G D,k D B D,k G K B]), ([P G I K,P D E J,P Q R T,N D F G,P F G L,N D E G,N O R S,P R S T,P F G M],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J F Q,k A M S,k A A F,k A Q M,k G T R,k A A L,k I B K,k A M R,k G T S,k E F E,k A Q L,k D B S,k E O G,k D B T,k B I O,k J G G,k D B I,k F D K,k G Q J,k D L D,k G O L,k B D R,k A T S,k F F M,k I A K,k I A L,k I D B,k D T R,k D D D,k F F K,k E B L,k E E I,k E F I,k J G K,k A D O,k B M Q,k B S T,k E G J,k G K G,k E E E,k E M A,k J G E]),
  ([N E J K,P Q R T,N O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J F Q,k B B R,k D E D,k D K G,k D M R,k D S F,k A A F,k G T R,k A A L,k B B Q,k E F E,k J F T,k F E Q,k G E L,k I B K,k D T F,k A E O,k B Q E,k D A S,k A E M,k D B S,k J G L,k J G A,k J G D,k E J T,k G S R,k D D K,k E G L,k G Q T,k B M Q,k D S L,k E Q I,k J G F,k D F S]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J F I,k A A F,k D K B,k G T R,k A A L,k J G M,k E F E,k D T B,k A J O,k A M B,k G R J,k D Q G,k I M S,k D Q B,k D Q D,k I A B,k I A E,k B J M,k D T J,k F D G,k F E E,k F G F,k A Q R,k I B J,k I M I,k E B Q,k E F M,k D Q O,k D T T,k E F I,k A M F,k I R S,k E T Q,k J F J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N I M O,N G I K,N D F G,P G L M,P K M O,N J K Q,P Q S T,N G I M],[k A A A,k A A K,k A A M,k A A O,k A A Q,k A T B,k D T J,k B D E,k A T A,k F G G,k I T Q,k B D D,k D F J,k D T O,k I A D,k D A R,k D F F,k G F A,k I J D,k A M B,k E F M,k I O A]), ([N J K T,N E J M,P E F G,N D F G,P Q S T,P M Q S],[k A A A,k A A G,k J A K,k I R T,k G F G,k G J B,k B F L,k D F Q,k A T F,k A T J]),
  ([P E J K,P K M Q,P A D F,P D F I,P B E J,P E F G,N D F G,P Q S T,P J M O,P O Q S,P I M O,N G I M,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A E D,k F G A,k E K Q,k B J B,k D M R,k D S F,k A A F,k A M B,k G M O,k G R M,k A E B,k B J A,k F G T,k E S F,k E A J,k D Q G,k I M T,k I K M,k A B G,k G F I,k B J L,k D O S,k D F A,k A G G,k D F G,k E J K,k J D J,k A O E,k E I S,k I K E,k D Q E,k D G S,k A E K,k F R A,k J G R,k E I L,k B O Q,k F G L,k G I J,k F Q T]), ([N J K M,P E F G,P R S T,N I J O,P Q S T,N G I K,N D F G,P F G O,N J K Q,P A D F,P D F I,P B E J,P I M O,N G I M],[k A A A,k A A G,k A A K,k A A M,k A A O,k B D I,k A R M,k D M S,k E D G,k I M K,k A A F,k I B J,k G O A,k E K O,k I J G,k B J T,k E F B,k D F A,k E F I,k J G S,k G F A,k G F R,k G I Q,k D F K,k B G M,k D F Q,k A T D,k D S Q,k I M A,k I O F,k I S R,k A M E,k I K J,k G G L]),
  ([N F G L,N I J T,P Q S T,N D F G,N G I K,N J K Q,P R S T,N I J O,P D F I,P B E J,P I M O,N G I M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B Q J,k A R M,k D M T,k I M K,k E D D,k A A F,k I B J,k A A L,k D A R,k A T K,k F I F,k I B Q,k E F B,k D B I,k I T M,k G O L,k A T G,k D Q Q,k D F M,k J G T,k B G F,k B G I,k E L B,k A T M,k D S M,k G I Q,k D F K,k I S Q,k D F Q,k G M T,k I L T]), ([P B D F,P G L M,P Q S T,P K M O,N F I K,P R S T,N J K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B D E,k D M T,k D S J,k B B R,k A A F,k I B J,k A A L,k D B B,k B D D,k E Q B,k B B Q,k G O D,k A S F,k D F T,k A E L,k D F D,k E Q D,k E Q I,k F L T,k D D B,k A M R,k G Q I,k A S A,k J G Q,k J I A,k I A A,k I A R,k G Q T,k I M F,k I O B,k I O K,k I S O,k E B F,k D D K,k G E K,k E F E,k J D S,k B Q E,k E M F,k I T O,k A D G,k F L D,k F J G,k G L J,k D E O]),
  ([N D F G,P G L M,N F I K,N B D F],[k A A A,k A A B,k A A J,k A A M,k A A O,k B M Q,k B S E,k B B R,k D K G,k A A L,k I A A,k B B Q,k E G E,k G Q T,k D D K]), ([P F G L,P E F G,P G L M],[k A A B,k A A K,k A A M,k A A O,k G E L,k I A D,k A A L,k G R J]),
  ([P E J K,P E F G,N F I L,P R S T,P Q S T,P G L M,N D E G,P D E J,N G I Q,N B D F,P M Q R,P K S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k F A B,k A A F,k E G G,k E O E,k E O I,k E O K,k I I D,k D O I,k B M S,k D Q D,k I A B,k I M T,k I R T,k I M O,k A T D,k D T L,k A T J,k D D G,k E T R,k J A K,k D D J,k A K Q,k F O J,k F O K,k G J B,k A F A,k B S A,k D M Q,k G J D,k F G K,k G L Q,k D R S,k F O M,k J A L,k I M R,k D T M,k D J O,k I R R,k J E B]), ([N G M Q,P E I K,N G I K,N E J T,P O Q S,P Q S T,P K M Q,N E J K,P G M O,N F G M,N D E G],[k D M I,k D D G,k J D J,k G F T,k G T A,k F F Q,k D S Q]),
  ([N M O Q,N D E L,P Q S T,P M Q R,N E J K,N D E G,P E F G,P D E J,N B D F,P K Q S,N J K M,N I J T],[k A A A,k A A B,k A A G,k A A J,k A A O,k D L E,k G F A,k D K I,k B B R,k A I T,k G E J,k A A F,k D M G,k B B Q,k D R E,k E F B,k G F D,k I T M,k A F A,k B M S,k E G E,k E G I,k E G L,k D D K,k D E A,k G G K,k J I G,k I J R,k I K D,k G O E,k G T B,k G T D,k J D O,k J D A,k D O E,k G R A]), ([N J K M,N B D F,P Q S T,N E J K,N J K Q,N F I K,P K M O,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D E E,k D L E,k D L G,k G F E,k J I D,k B D E,k D K I,k D S G,k B B R,k A A F,k A D I,k G T R,k I A D,k D B B,k B D D,k F A J,k B B Q,k D T B,k B T K,k A I S,k I M I,k G E J,k G F A,k E M K,k E F I,k A F K,k D D D,k J I I,k I J D,k B I J,k F G G,k I B D,k I J E,k E F M,k B G M,k D R M,k A O R,k D D F,k G F S,k D M K,k G I S,k A F A,k I J S,k D M I,k B M S,k J D M,k E G E,k E G L,k D D K,k G T B]),
  ([P G L M,N J K Q,P Q S T,P K M O,P R S T,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J I B,k B D E,k D K J,k D M T,k D S J,k E D K,k B B R,k A A F,k G T R,k I B J,k A A L,k D B B,k J I D,k B D D,k B J O,k B B Q,k D T B,k A I S,k G O D,k F A E,k F A J,k F S G,k A Q D,k I M I,k E M K,k E F I,k A E M,k J I E,k J I F,k J I J,k B G I,k D O B,k G Q T,k I O B,k I O K,k I S O,k B T S,k D D K,k A M E,k E F E,k J D S,k A D J,k E G E,k G G K,k I T O,k D M E,k E R I,k B M S,k I K B,k G B F,k D R S]), ([N E J K,P K R T,P I O Q,N F I K,N I K Q,N I L O,N J K M,P E F L,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k G F D,k D K I,k G E L,k A A F,k G T R,k A E O,k B Q E,k D A T,k D G O,k D T B,k A E M,k I A T,k G F F,k E B Q,k D D O,k I O A,k E G E,k F G S,k B M Q,k E J B,k F M J]),
  ([P B D F,P E F G,N J L Q,N B K M,N G Q S,P D F I],[k A A A,k A A B,k A A G,k B B R,k D M R,k D S F,k A A F,k F L T,k E Q B,k E D M,k D F Q,k F O R,k G J A]), ([N J K Q,N F I K,P R S T,P Q S T,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J I K,k B D E,k D S J,k B B R,k E D D,k A A F,k G T R,k B D D,k E D T,k B B Q,k I B Q,k B A J,k D M A,k E A J,k E D M,k D T B,k D F T,k A M F,k A Q D,k A S K,k A O F,k I A R,k B I L,k F G G,k I T Q,k I M I,k A O E,k E B F,k D T O,k E B A,k E A Q,k I B B,k I M J,k E T R,k J D M,k D B K,k J I L,k A M B,k I M R,k I O A,k D O L,k D S B,k E B Q,k I A T,k J F J,k D A T,k I L Q,k J A J,k J I M,k B S G,k F S G,k A D M,k E G G,k F O O,k B O A,k G B K])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P E J K,P J K Q,P Q S T],[k A A K,k A A M,k A A O,k F E E,k A M B,k B J M,k D Q G]), ([N F L M,P G L O,N I J R,N Q R T,N I J T,P Q S T,N G I K,P E G K,P K M O],[k A A G,k A A M,k A A O,k A A Q,k A A F,k A A L,k D B J,k A R D,k B A J,k D R E,k D R G,k I A O,k G Q I,k F G G,k J B R,k A J F,k A S A,k D R M,k G Q K,k G M O,k I J D,k I J F,k I T A,k I T K,k I L B,k D R I,k D R R,k I K O,k J E K]),
  ([N K Q R,P K O S,N Q R T,P K M O],[k A A G,k A A M,k J D B,k A A F,k J B R,k E F G]), ([P M O Q,N E J T,P E I K,P K M Q,P Q S T,N G I K,N F G M,N D E G,P G L O,P G L M,N Q R T,P K M O,N E J Q],[k A A M,k A A O,k B I J,k F G G,k G K O,k D S S,k J I S,k G R B,k I J B,k I J D,k I J E,k E F I,k E F M,k A O S,k D D F,k D M K,k G Q R,k I J S,k D M I,k G T B,k J D M]),
  ([N J K M,P E F G,N E J K,N D E G,P Q S T,N B D F,N Q R T,P K M O,N I J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D E E,k D L E,k D L F,k G F A,k B B T,k D K I,k D S G,k B B R,k G E L,k G E J,k A A F,k I A B,k B B S,k F B B,k F B F,k B B Q,k D M A,k A S B,k E D T,k G F E,k D D A,k A M F,k A F K,k D D D,k J I R,k G F D,k A F A,k B M S,k E G E,k E G L,k D D K,k J I T,k B J T,k E F I,k B J A,k J I I,k G R B,k D S T]), ([P E I K,N M Q S,P R S T,P M Q R,N G I O,N I J T,P D F G,N E I M,P I K O,N B J K],[k A A G,k A A J,k A A M,k A A O,k A L G,k A A F,k E M R,k A A L,k G R A,k F S S,k B I O,k D M I,k E F E,k I K D,k F D T]),
  ([P K M Q,N G I O,P F L M,P R S T,P M Q R,N B D F,N I J T,P D F G,P I K O,N B J K,N G I M,P J K M,P Q S T,N I K Q],[k A A A,k A A B,k A A J,k A A O,k F F L,k B D T,k B B R,k D K G,k F M I,k D T L,k B B Q,k G R I,k J J B,k D D K,k G E S,k E G E,k A F A,k B M S]), ([N I K Q,P I M O,N B D F,P R S T,P Q S T,P K M O,N I J R,P F L M,P M Q R,P I K O,N G I M,P J K M,P E F G,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k J I Q,k B B R,k D K G,k D S F,k A I T,k F B G,k A A F,k D E D,k G E L,k B B Q,k F B F,k D S T,k B S E,k E T G,k J A Q,k E O O,k G G K,k G G O,k J J D,k D O B,k G I A,k I O K,k I S O,k B T S,k D D K,k E F E,k J D S,k A D J,k E G E,k I T O,k D M E,k E R I,k B M S,k I K B,k G B F,k D R S]),
  ([N M O Q,P K Q R,P R S T,N I J R,P K M O,N B D F,P Q S T,P E F G,N G I M,P J K M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D T J,k B G E,k J I Q,k B B R,k D K G,k D S F,k A I T,k A A F,k A Q M,k G T R,k A A L,k G E J,k G E L,k B B Q,k E L A,k F B A,k F B F,k A I S,k B J T,k D R E,k E F B,k E F D,k A Q L,k A R T,k E M K,k E F I,k F F Q,k B M E,k B R K,k D B T,k D S Q,k G O L,k G Q K,k I S S,k J J E,k B D L,k G R B,k I O D,k I T A,k I T F,k B T S,k D D K,k A M E,k D L T,k D M E,k A D J,k E G E,k G G L,k E R M,k B M S,k B R E,k F T O,k I O K,k I O L,k E F E,k D Q S,k B J K,k E M F,k I T K,k I K I,k F L G,k D R S,k G B I]), ([N E I K,N I K M,N D E L,N I J R,N Q R T,N I J T,P Q S T,N G I K,P K M O,N B D F,N D E G,P G L M],[k A A A,k A A B,k A A J,k D D L,k A S D,k G E T,k D K G,k A S B,k D D D,k E G E,k D D A,k B M S,k J I R,k A F A,k G E S]),
  ([P K Q R,P E F G,N F I K,P Q S T,P K M O,P R S T,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J G O,k J I O,k D S F,k A I T,k A A F,k A Q M,k A A L,k B G S,k G R K,k E L A,k F B B,k F B D,k F B F,k A I S,k A Q L,k B G K,k G E J,k G E L,k E M K,k B R K,k A M D,k B S E,k D M A,k J J A,k G O L,k G F G,k E K K,k A Q E,k J J F,k B I L,k E S S,k F F F,k I M M,k F F L,k F M I,k E F M,k D O S,k J J G,k F M D,k G R B,k I B B,k I J B,k B Q Q,k D R I,k E F I,k F S T,k G R I]), ([P E F G,N B D F,N F I K,P Q S T,P R S T,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J G O,k J J I,k B B R,k D S F,k E D D,k A I T,k A A F,k G T R,k A A L,k E A I,k J I S,k B B Q,k F B B,k A I S,k B J A,k A R T,k E D T,k E M K,k E F I,k A M F,k D B T,k B J R,k G J R,k B I F,k D L S,k G K K]),
  ([N B D F,N F I K,P K M O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J I O,k J J J,k B B R,k D K G,k D M R,k A A F,k A D I,k G T R,k D B B,k J I Q,k A E O,k D A T,k B B Q,k B O O,k D T B,k G O D,k A E M,k B M Q,k J I D,k E G E,k B A J,k E A J,k E A L,k D D K,k F G G,k J B R,k E B A,k G R B,k D O G,k I A T,k E M B,k E B Q,k F I Q,k F F F,k I O Q,k G F F,k B T T]), ([N G L M,N D E I,N E J K,P K M O,N F I K,P E I K,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k D M R,k A A F,k G T R,k D B B,k B A J,k D M A,k E A J,k E A L,k D T B,k G O D,k G E L,k F G G,k J B R,k D A T,k E B A,k G R B,k I A T,k E B Q,k F F F,k I O Q,k G F F,k D D O]),
  ([N F G M,P E F G,N D F G,N I J T,P R S T,N I K Q,N G I K,P M Q R,N G I O],[k A A G,k A A O,k D F J,k D F K,k D F L,k A S G,k A A F,k I J E,k I J R,k I K D,k A S F,k E F B,k I T B,k I T O,k D F D,k E F E,k G M R,k B B E,k I L K,k G O A,k D F M]), ([P G L M,P E I K,P Q S T,P K M O,P R S T,N F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A J K,k J I K,k J J K,k B B R,k D M R,k D S F,k A A F,k G T R,k A A L,k J I Q,k B B Q,k E Q B,k G O L,k G Q T,k D E D,k A R T,k D F S,k A Q E,k D O B,k I A A,k D E T,k E Q E,k E Q I,k A G G,k B Q J,k D A R,k D F F,k A M R,k E D T,k D G O,k A B K,k A M F,k G J R,k E A I,k G R B,k D O G,k I B A,k I J D,k J A Q,k J B I,k E F I,k E F M,k E K G,k E K J,k G G K,k J J M,k A J I,k G F A,k G G M,k G R S,k G Q A,k B G E,k F F F,k F F L,k E B J,k B B I,k D I E,k D O S,k F F Q,k D F Q,k G R I,k D O E,k G J F,k F J Q,k E M E,k F L J])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E I K,N F I K,P K M O,P Q S T,P R S T],[k A A J,k J I O,k J J O,k J I Q,k J J L,k E M S,k F M D,k D O G,k E T G]), ([N G L M,N I K Q,N F I K,N A J K,N E I K,P F L M,P Q S T,P K M O,N I J Q,N L M Q],[k A A G,k A A Q,k A A F,k B A J,k E A J,k F G G,k I M M,k E B A,k G E S,k I B B,k D B K]),
  ([P E F G,N E J O,P Q S T,N E I K,P K M O,N D F G,N I J T,P R S T,N I K Q,N G I K,P M Q R],[k A A G,k G I E,k G G K,k D F Q,k J J M,k G E R,k G G M,k I S O,k I L S]), ([N I K Q,N F I K,P Q S T,P K M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k D F T,k D O G,k J I O,k J J K,k J J Q,k B D B,k D M R,k D S F,k I A Q,k A A F,k A A L,k E M B,k E T G,k F E E,k J A Q,k D D M,k E Q D,k E Q F,k E Q I,k E Q B,k A S F,k B Q B,k F M I,k F M J,k D E D,k D F D,k D E K,k D G O,k E O O,k A M R,k G I G,k E F I,k J J R,k J J S,k D A R,k I A A,k I A R,k I O B,k I O K,k I S O,k E B F,k E F E,k J D S,k E J F,k I T O,k D E O,k F O T,k G L J]),
  ([P G L M,P A B J,P B D F,P R S T,N L Q S,P F G L,P K M O,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A A,k B B R,k D M R,k A A F,k I A D,k A A L,k D B B,k B B Q,k E I O,k G Q T,k G O D,k D F S,k F M I,k D D K,k I O K,k E Q D,k E Q E,k E Q I,k D E O,k E F E,k I O B,k I M M,k I T O,k E J F,k E F A,k F O T,k F Q D,k B F T,k G L J,k I B I,k E B F]), ([N E F G,N K Q S,N Q R T,P B D F,P J K Q,P K M O,P R S T,N L Q S,N F I K,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D O G,k D K G,k A A F,k A Q M,k G T R,k B Q E,k D A R,k E M S,k E M L,k E M M,k A Q L,k D T B,k F G S,k D B I,k J K A,k B A J,k E A J,k E A L,k I M M,k B I T,k J B R,k B J D,k E I T,k G O O,k E A Q,k F M J,k I O O,k D G O,k J E K,k G E S,k E B E,k D B K,k I I G]),
  ([N M Q R,N D F G,N Q R T,P E F G,N E J Q,N K Q S,P G L Q],[k A A A,k A A B,k A A G,k A A O,k E B M,k E F J,k E D A,k G J Q,k A A F,k G J S,k I J K,k B J R,k D F J,k D E T,k B A R,k G J R,k G J T,k B A E,k I L D,k D F O,k B A D,k E F G,k D F Q,k I M D,k G O B]), ([N F I K,P K M O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G O,k J I O,k J J K,k J J Q,k J J T,k B B R,k D K G,k D M R,k D S F,k E D D,k A Q M,k G T R,k A A L,k D B B,k B B Q,k E Q B,k B D M,k A Q L,k G O D,k A R T,k D D K,k D B I,k D E T,k E M L,k E M Q,k G O L,k E D T,k I T A,k I T F,k A M F,k B J M,k J K B,k D K O,k G E K,k G J R,k B E D,k D F G,k B A E,k E O B,k J K D,k B A D,k B A F,k D F Q,k D F R,k G I I,k G O B,k I T K,k B B G,k D Q S,k A O T,k I O L,k G E R]),
  ([N D F G,P K O Q,P K M O,P Q S T,N E J K,P E F G,P R S T,N G I O,P M Q R],[k A A B,k A A G,k A A M,k A A O,k J K E,k G E L,k A I T,k G E J,k A A F,k A A L,k D F F,k G O E,k B J A,k I J R,k B E L,k D F K,k I J D,k G F A,k E F M,k B G E,k F F F,k F F Q,k E F B]), ([P J K Q,N E J K,P Q S T,P M Q R,P E F G,P K M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J G O,k J K E,k D E D,k D S F,k A I T,k G E J,k A A L,k F B D,k A I S,k A J L,k F B L,k G O E,k B J A,k E M K,k A J J,k A S D,k D S M,k D T A,k I J R,k B G S,k E T I,k J A R,k F M D,k E O O,k G G K,k G G O,k D S Q,k J K F,k E Q B,k J J A,k F F L,k D M I,k D T L,k F S S,k G R I]),
  ([N E J K,P E F G,P Q S T,P K M O,P M Q R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A O,k J G O,k J K E,k J K G,k D S F,k A I T,k G E J,k F B D,k A I S,k F B L,k G O E,k E M K,k D S M,k I J R,k B G I,k G F A,k J J A,k D F K,k E Q B]), ([P D E J,N B D F,P E F G,P Q S T,N G J K,P E J K,P R S T,P M Q R,P K S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J I Q,k D S F,k A I T,k A A F,k E O E,k E O I,k E O K,k G T R,k I B J,k A I S,k D Q D,k I A B,k I M T,k I L Q,k D T B,k E M K,k D T L,k I A E,k I M O,k D D J,k E T R,k J A K,k J I F,k F O J,k E A R,k G J B,k J A L,k D M Q,k G L Q]),
  ([N B D F,P E F G,P Q S T,P K M O,P R S T,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J J J,k J K I,k D S F,k A A F,k G T R,k A A L,k A M Q,k A M A,k A M B,k F B B,k A O E,k A M I,k D Q I,k E D T,k B J Q,k A M F,k J K J,k F S G,k B S E,k B S G,k G F I,k G J T,k B A J,k E A J,k E B Q,k A S K,k F G G,k I O A,k D T O]), ([N G L M,P E F G,N B K M,P B D F,P Q S T,N G J K,P E J K,N E J Q,P K M O,N G M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B A L,k A A F,k G T R,k A A L,k A M B,k E B F,k B A J,k E A J,k D T B,k G R J,k I M R,k A S K,k F G G,k I A E,k D T G,k D T O,k E B A,k D G B,k I O A,k E B Q,k J F J,k I L Q,k J A J,k J I M]),
  ([P D F I,P J M O,P E J K,P E F G,P Q S T,P I M O,P A D F,P O Q S,P M Q R,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D M R,k D S F,k F B I,k A A L,k F L T,k E K K,k G R J,k J G S,k D Q D]), ([P J K O,N D G L,P D G I,P B D F,P E J K,P K O T],[k A A A,k A A B,k A A K,k E L D,k E S Q,k D S F,k D G J,k F M A,k F I D,k B O E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P E F G,P M Q R,P Q S T,P K M O,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J K E,k J K I,k J K K,k D S F,k A I T,k A A L,k A M Q,k A M A,k A M B,k E Q B,k F B B,k B J A,k G R J,k A O E,k A M I,k I M T,k E D T,k A M K,k A Q Q,k D Q D,k I A B,k I K F,k A M F,k D I L,k D T L,k D F K,k E T R,k J D J,k J K L,k A O J,k G F I,k F O L,k B Q J,k D F F,k A G E,k I J F,k J K O,k E F M,k D Q E,k I A G,k I O A,k A M J,k D T O,k F G G,k D Q J,k D T J,k G I B,k J K M,k D G E]), ([P E J K,P F G O,P Q S T,P K M O,P F G L,P K Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J I Q,k A A F,k G T R,k A A L,k A M B,k I B M,k G R J,k E B Q,k I A D,k I O A,k B A J,k E A J,k A S K,k F G G,k D T O]),
  ([N D F I,N F I Q,P B D F,P D G I,P M Q S,P Q S T,P L O Q,N I K R,N F I M,N F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k D G E,k D G A,k D S F,k D G J,k I T K,k I O S,k E R G,k I I T,k E B Q,k E I B,k G A S,k B O G]), ([N G L M,N O Q S,P F G O,P Q S T,P F I K,P B D F,N E J K,P A D E,P K M O,N G M Q,N G M O,N L M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B A L,k B A G,k E B J,k D I R,k E A Q,k A Q A,k D K G,k A A F,k G T R,k E B A,k B I L,k A I D,k A S K,k A S Q,k D T B,k B J E,k F F L,k J D M,k D T O,k D T T,k B J D,k G F F,k I A E,k D B D,k F B Q,k G F B,k G O J,k J K S,k E Q I,k F M E,k I T K,k E T G,k I B G,k I M J,k E B Q,k D D O,k I O A,k F G S,k E J B]),
  ([N F I M,P D G M,P M Q R,N M Q S,N G L O,P F I K,N B J K,N D F I,P G L M],[k A A O,k A A Q,k A G M,k F T J,k D B E,k D I E,k B S R,k F M G,k G Q A,k F M Q]), ([N D G L,N B J M,N M Q S,N I M Q,N G L O],[k A A B,k A A G,k A A K,k D T L,k B S R,k D J A,k G T R,k F O G,k I Q T,k D I I]),
  ([N I L O,N F M Q,N M Q S,N G I O,P K M O,P J K M,P I L R,N L M S,N D F I],[k A A B,k A A G,k A A K,k A A O,k A A Q,k D G A,k G T R,k G O F,k D T E,k D B F,k B K D,k I I O,k F F J,k D T S]), ([N O Q S,P B D F,P M Q R,P K M O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J G O,k J K E,k J K Q,k D S F,k A A F,k A Q M,k G T R,k A A L,k A E O,k B Q E,k D A R,k D A S,k D A T,k E F B,k A Q L,k D T B,k B J A,k D B S,k B I L,k D B I,k J K R,k G Q B,k A J J,k G O O,k I O O,k A Q R,k I E E,k D Q O,k D D F,k A M F,k G Q R,k J K T,k I A D,k B G E,k E L L,k E S S,k F F F,k F F L,k F F M,k B G D,k F I S,k B Q B,k F M E,k E E L,k E F M,k B K J,k D J G,k E J D,k G K I,k I D O,k B K L,k J L A,k D T I,k I D T,k D D R,k G R I,k B F O,k J L B,k B F M,k F S R,k D G I,k G Q A,k J L D,k I D S,k I Q T,k D B D,k E B E,k G K D,k G O J,k D G G,k I S L]),
  ([P F I L,P D F K,P B D F,P O Q S,P Q S T,N K O Q,P I L Q,N F J O],[k I D J,k I B T,k F Q F,k E T L]), ([P D G L,N E J O,P Q S T,N K O Q,P O Q S,P B D F,P I L Q,N F J O,N D F I,N M Q S,P M Q R,P G L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k F T J,k E D J,k B B R,k A Q M,k G T R,k A A L,k A E Q,k F S R,k A L S,k B B Q,k A Q L,k A I D,k F T A,k G Q A,k D D K,k D B I,k G R I,k D I E,k I I M,k G Q T,k G O L,k D T L,k B F M,k E E D,k A G Q,k A S D,k D G I,k G R M,k J L F,k G E J,k F T F,k D B D,k B Q E,k G J G,k G J J,k E M E,k F L E]),
  ([N M Q S,N D F I,P R S T,P D E J,P F G M,P B D F,P O Q S,P Q S T,P F G L,N M O Q,N K O Q,P M Q R,N L M S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B K I,k B B R,k A A F,k A Q M,k D G J,k G T R,k B M A,k A A L,k A E Q,k B B Q,k E A J,k A Q L,k D T G,k B J A,k D D K,k I A D,k D B I,k G Q T,k G O O,k E E D,k A R A,k E T B,k I T T,k D B Q,k B Q B,k A M E,k E Q O,k J L G,k D J B,k I B S,k I D I,k I D K,k E J E,k E M E,k J B A,k G O M,k F Q G,k F Q J,k F L I,k E Q S,k B I O,k D I E,k I G E,k E F E,k G Q A,k D J G,k F D J,k F M Q,k B O E,k F J O,k F K S,k B T J,k G E A]), ([N F I L,P L Q R,P B D F,P J K M,P K M O,P Q S T,N D F I,N M R S,P I Q R,P F I M,P F I O],[k A A B,k A A M,k A A O,k A A Q,k B Q M,k D G B,k A A L,k D B D,k A B K,k G R J,k G O G,k G O I,k G O J,k D E D,k D G I,k I S J,k I S K,k J A O,k F F I,k E K G,k I O J,k G G Q]),
  ([N D F I,P B D F,P K M O,P Q S T,P R S T,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J K E,k J K Q,k J L E,k E D B,k E D D,k A A F,k A Q M,k G T R,k A A L,k A E Q,k G T T,k D A R,k D A S,k D A T,k B M G,k F G G,k F G D,k A Q L,k B J A,k D D K,k B M E,k E A J,k D T D,k D B I,k J K R,k G R B,k I A D,k G O L,k D E D,k B G E,k F F J,k F F M,k F F Q,k B K E,k B E F,k B K L,k J L I,k D G F,k D T I,k F F L,k B D S,k D G L,k I D A,k I D B,k D G E,k D T T,k E B F,k J L J,k I D F,k D D Q,k D T G,k G R E,k J D G,k J E E,k E R D,k F F I,k I F L,k E F E,k F F R]), ([P B D F,P M Q R,P Q S T,P K M O,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k J K E,k J K Q,k J L E,k J L K,k D M R,k A A F,k G T R,k D A R,k F G G,k A G J,k F M E,k E Q D,k D T B,k E A J,k E R A,k E Q L,k I A D,k E S T,k E T A,k E T B,k F Q O,k E F E,k J D S,k I D B,k E T M,k D O L,k E B F,k I O E]),
  ([N K O R,P J K M,P D F I,P A B D,P M Q R,P F G L,N I K O,P I L Q],[k A A J,k A A M,k A A O,k A A Q,k D O F,k I O I,k I O G,k A A L,k F S I,k E B F,k G O L,k I B F,k I D B,k E L Q,k G R M,k F I J,k F T D]), ([P J K M,P I L Q,P Q S T,P D F I,P R S T,P M Q R,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G E,k J K E,k J K Q,k J L L,k D K G,k D S F,k A A F,k G T R,k A A L,k A E O,k D A R,k D T B,k F F M,k G R J,k A E M,k D B S,k D E D,k B M Q,k G Q B,k E G E,k E G I,k E G L,k I O O,k A E R,k G S R,k G G O,k J L M,k F F R,k E F E,k E L M,k G R L,k F I J,k F I T,k D E I,k F T D,k A B Q,k F F L,k D Q A,k E A Q,k B F F,k B F J,k F T G,k G O I,k G O J,k B Q T,k B R A,k I D L,k I B I,k E F M,k I T M,k F F F,k E F B])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N J K M,N I K T,P F G O,N I J R,P Q S T,P K M O,N D E I,N L M Q,N E J K,P E F I,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k G F B,k B D G,k G E M,k A A F,k I A D,k D O J,k B A J,k E A J,k E A Q,k G F F,k F G G,k I T K,k D D O,k E B A,k I B G,k I O Q,k E B Q]), ([P D F I,P M Q R,P Q S T,P R S T,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K E,k J K Q,k J L L,k D K G,k D S F,k A A F,k G T R,k A A L,k A E O,k D A R,k D A T,k D T B,k B J A,k A E M,k D B S,k J K R,k B M Q,k G Q B,k D E D,k E G E,k I O O,k E G K,k E G L,k A E R,k G E M,k G S Q,k J L Q,k J L O,k D D Q,k D O L,k G S K,k J D S,k B K I,k E L O,k F F L,k J F E]),
  ([N I L Q,P A B D,P K M O,P J K M,N E J T,P Q S T,N B D I],[k A A B,k A A G,k A A J,k A A K,k B T D,k A A F,k G T R,k D T B,k D T G,k J D S,k E L O,k G T G,k F I J,k F T I]), ([P M Q R,P K M O,P Q S T,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J K Q,k J L L,k J L R,k A A F,k A Q M,k D K B,k G T R,k A A L,k D A R,k D A T,k A D I,k A D R,k A G B,k B M R,k B S J,k B S K,k A Q L,k D T B,k B J A,k A D O,k B T Q,k I A E,k J K R,k B S Q,k G O L,k D E D,k E G L,k J L S,k I D F,k E L Q,k F F L,k G R M,k F I J,k F T F,k D T L,k I G L,k A J R,k A J S]),
  ([P F G L,P J K M,P Q S T,P F I K,P G M Q,P K M O,P L M Q],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G E,k A A F,k A Q M,k D K B,k G T R,k A A L,k B G A,k B J R,k B J T,k A Q L,k D T B,k G R J,k F F S,k E L L,k E S S,k F A O,k D B I,k D E D,k G E L,k B L T,k F S O,k A J J,k D A S,k E F E,k F M D,k J A A,k A M F,k G O K,k G K Q,k I D M,k I D O,k I D Q,k I D R,k D D O,k D I Q,k E A L,k D B D,k F J I,k F F J,k G K A,k B R B,k E B E,k I Q M,k I R I,k G O J,k G A R,k F M E,k B M Q,k E G L,k F I J,k G T K,k G A O]), ([P J K M,P L M Q,P Q S T,P F I K,P G M Q,P K M O],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k J M A,k D S F,k A A F,k A A L,k A M T,k D A R,k D M A,k G R J,k D B D,k F B B,k G E J,k E D T,k I J B,k A M F,k G K A]),
  ([N F G L,P F I K,P E F I,P L M Q,N E J K],[k A A G,k A A M,k A A O,k A A Q,k A A F,k G O E,k D A R,k D M A,k G E J,k D T A,k I J B,k B J M,k F B O]), ([P A B D,P G M Q,P Q S T,P J K R,P R S T,P L O S,N I K Q,N I K R,N G M O,N E I L,P D E J,P D G I],[k A A A,k A A B,k A A J,k D K G,k D S F,k E G L,k E G E,k E I D,k D D O,k B S T,k I Q M,k I Q Q,k G T K,k E M D,k G A O,k F I J]),
  ([P I L O,N G M O,P G M Q,P D G L,P F I K,P B D F,P E F I,P J K R,P R S T,P L O S],[k A A B,k A A M,k A A O,k I R I,k G O E,k G O J,k I Q Q,k E M D,k E T I,k F J I,k F M E,k B R B,k G A R]), ([P K M O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G O,k J K E,k J L T,k D K G,k D S F,k A A F,k A Q M,k G T R,k E B L,k E F I,k J E L,k A Q L,k D T B,k J M B,k D B I,k I M I,k I A E,k A J J,k J I Q,k D B D,k D E D,k G F F,k A I S,k G O E,k J M D,k E M K,k G E L,k I A D,k A E M,k B Q E,k B A J,k D I Q,k E A L,k E A R,k B A I,k A I D,k J B R,k J E K,k I M O,k B E L,k E B E,k J M E,k B M Q,k J M F,k D D O,k F G S,k F M D,k E I T]),
  ([P G M Q,P F I K,P E F I,P R S T,P Q S T,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A J L,k J G O,k J M G,k G E I,k D S F,k E D B,k A I S,k A M Q,k A A F,k G T R,k A A L,k G O E,k D Q B,k E M K,k A J B,k D T B,k B I M,k F B M,k G O L,k B G L,k G R J,k B E J,k G Q J,k E E B,k I A L,k D E D,k G E L,k B D R,k A T S,k A E M,k B Q E,k D A S,k D D F,k I D D,k G Q R,k E E I,k E F I,k J E K,k E B E,k J B O,k B E L,k B G R,k G O O,k A M F,k I E A,k I E B,k G K B,k G K Q,k D I K,k D I Q,k D G D,k J M E,k B M Q,k F M E,k J M F,k E I Q,k D D O,k F G S]), ([P B J K,N I L O,P Q S T,P F G L,P J K M,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A E G,k E T B,k D K G,k E D B,k A A F,k A Q M,k G T R,k A A L,k A E F,k A Q L,k A S O,k D T B,k D T D,k D T E,k B G L,k E I R,k E T E,k G R J,k F R F,k D B I,k F G D,k J B M,k B G K,k G E L,k A B D,k G O L,k D T O,k E T J,k A M D,k B Q E,k B O O,k I D B,k I D G,k G J E,k F G S,k E B F,k D B F,k B O T,k D D O,k E S I,k E S L,k E S M,k J E B,k D O L]),
  ([P M R T,P A B D,N K M O],[k A A A,k A A B,k A A J,k A A M,k E D F,k A A L,k E L S,k F E B,k F I J,k D E D,k D E G,k E G L,k G T I]), ([N I L O,P M Q R,P F G L,P Q S T,N K M O,P F I K,N F I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A O A,k A Q B,k D G A,k E D F,k D S F,k A A F,k A A L,k D K E,k D B I,k J M J,k D O I,k G R J,k E M K,k A J J,k G O L,k F M E,k G E L,k F M D,k A E M,k D D O,k B M Q,k G R D,k J M K,k J E B,k D O L,k G R F,k E B F,k I D B,k E L Q,k G R M,k F I J,k D E G]),
  ([P A B D,P M Q R,N K M O,P I L O,N I K M,N G L O,P Q S T],[k A A A,k A A J,k A A O,k J M K,k E E A,k E D F,k J E O,k E B A,k I M L,k E L Q,k G R M,k F I J,k D E G]), ([N M R T,P I L O,N G L O,P E F I,P M Q R,N I M O,N F I O,P F I K,P B D F,P J K M,P Q S T,P M O Q],[k A A J,k A A M,k A A O,k A J L,k J E O,k A A L,k A J J,k E B A,k F B M,k I M L,k E T B,k F F L,k F M D,k F M E,k D D R,k D G D,k D G G,k G R I,k G O G,k I Q T,k I S I,k E B E])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P F I K,P E F I,P Q S T,P R S T,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A J L,k J G O,k J M G,k J M I,k D S F,k A I S,k A A L,k G O E,k D Q B,k E B L,k E M K,k B I M,k F B M,k G O L,k F F M,k G R J,k B E J,k E E A,k E E B,k I A K,k I A L,k G E L,k G E M,k B D R,k B L I,k A E M,k J M L,k D T R,k J M M,k G O I,k B M Q,k J M O,k E L S,k E T E,k F M E,k F M G,k D G D,k D G F,k D G G,k B O O,k F B S,k F J F,k I R A,k I R D,k B B A,k D A F,k D J A,k E B E,k E B A,k B A T,k F J I,k I S L,k G R O,k B R D,k G O J,k E B Q,k G A S]), ([P G O Q,P F L M,N G L O,N E J Q,N Q R T,P M O S,N I J T,P Q S T,N I J R,P I K M,N F I K,P F G O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B M M,k G J T,k I A T,k B B R,k D K G,k E D B,k A Q M,k A A L,k J K E,k A E O,k I T A,k B B Q,k A Q L,k G Q T,k A E M,k D B I,k D D K,k G O L,k E G E,k D G K,k I D E,k B M Q,k I O L,k E F I,k J E K,k G K E,k E B E,k D B K,k J B O,k I I G,k E R E]),
  ([P E F I,P F G L,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G O,k J M G,k J M Q,k B B R,k D K G,k D M R,k D S F,k A I S,k A A F,k A Q M,k A A L,k D Q B,k D O A,k B B Q,k G O D,k E M K,k A Q L,k B I M,k G R J,k B E E,k G Q T,k D B I,k G E L,k B E G,k D D K,k G O L,k A E M,k B Q E,k D A T,k G O I,k E G E,k E M L,k E M Q,k D Q Q,k D Q R,k I A L,k F G S,k B M Q,k E D T,k I S Q,k E I R,k A M F,k J E O,k F M J,k E B A,k D G O,k J M R,k B A Q,k E B Q,k E B F,k I O Q,k A Q F,k D B K,k G O Q,k G O S,k J E B,k D G T]), ([N E F I,N Q R T,P Q S T,N M R S,N K M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k E D F,k E D B,k A I T,k A A F,k A Q M,k G T R,k A A L,k A E S,k D B D,k D B F,k D A R,k A Q L,k D T B,k B I M,k D B I,k G O L,k G O M,k I A K,k I A M,k A Q T,k D D O,k D T D,k D T E,k D B M,k G R D,k F G D,k J B O,k B K M,k E A R,k D T O,k G O O,k I D G,k I E B,k F F L,k E F I,k B K I,k G Q A,k D T G,k I I O,k G R F,k D T S,k J E F]),
  ([P E G L,P Q S T,N E I M,N F G L,N I J R,P I K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A J E,k D S F,k A A F,k A Q M,k A A L,k D A R,k D M A,k A Q L,k F B B,k F B F,k G Q L,k A J T,k E D T,k I S Q,k G O L,k A M F,k J E B,k G K L,k D M E,k E F I,k G I L,k I O L,k I T K,k D Q S]), ([P M Q R,P Q S T,P E F G,N I J R,P K O Q,N E I M,N O Q S,P G L O,N G K M,P E G M,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A K M,k A L D,k I O L,k B B R,k D K G,k D S F,k A A L,k G Q R,k A L A,k B I K,k E A G,k I J J,k B B Q,k E M K,k F B F,k G E L,k B B D,k D R M,k E F M,k D D K,k I S Q,k I T K,k J O A,k I O M,k E G E,k G I I,k A F K,k G F J,k A F A,k B M S,k E Q B,k D F J,k D F Q,k G M T,k I L T]),
  ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J G O,k J M G,k B B R,k D K G,k D M R,k D S F,k A Q M,k G T R,k A A L,k D Q B,k B B Q,k A Q L,k B I M,k B I R,k B G L,k F F M,k G R J,k A R T,k D B I,k B G K,k J M T,k G O L,k G O M,k A M D,k A I S,k G O D,k J M S,k D Q Q,k D Q R,k E M K,k D A R,k D B T,k F B B,k F B F,k G E J,k G F G,k G Q I,k G Q J,k E D T,k D S L,k D T M,k D L R,k A T S,k A M F,k B E E,k G Q T,k I S Q,k G M R,k D D F,k G J Q,k I T B,k D D K,k J E O,k D T T,k E G E,k E O B,k D R A,k E O D,k J O A,k A F K,k D D D,k I L F,k J O B,k B L D,k E B L,k J E K,k E F M,k G J L,k D R R,k D F J,k G J M,k E Q B,k A F A,k B M S]), ([P G L O,P J R S,N M S T,P L M Q,P R S T,N K R S,N G M O,P D E I,P F G K,P G M Q,N E J Q,N D E G,N F J Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B A G,k D K G,k D S F,k A D K,k G K L,k I D M,k E G E,k B Q I,k D A R,k F G S,k G J Q,k G J S,k G M R,k E J I,k D T T,k D F J,k I L E,k F R M,k E Q B,k D R L,k B M S,k G B M]),
  ([P I K M,N M S T,P R S T,P L M Q,P G M Q,P K O R,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I M G,k B B R,k D K G,k D S F,k F E K,k A A F,k A Q M,k D K B,k G T R,k A A L,k B G G,k B B Q,k B J T,k A Q L,k B E E,k G Q T,k F E G,k A R T,k D K D,k D B I,k B T S,k D D K,k B B S,k E M K,k G Q B,k G O L,k A D J,k E G E,k E M L,k E M Q,k D B T,k D Q T,k E R J,k E D T,k I M M,k I T B,k G Q I,k G Q J,k I Q E,k I R F,k A M F,k G O K,k D G K,k D L R,k A T S,k E O D,k J O E,k D D D,k G J O,k D M A,k E A T,k F S M,k G E K,k B M Q,k B Q E,k F G S,k E I Q,k E J I,k F M J,k F R I,k D G O,k I I J]), ([P D E I,P B D F,P L M S,P G M Q,P R S T,N G M O,P L M R,P D G L,P J R S,P J K Q,P K Q R,P A D E],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K G,k D S F,k A A F,k A Q M,k G T R,k A E Q,k E G E,k E J T,k F G S,k E Q B,k A Q L,k D T B,k E I T,k E J I,k D F J,k D B I,k I R G,k F M E,k F M J,k F M K,k G O O,k I A S,k D G O,k B O F,k B E K,k G A T,k I T B,k F R I,k I I J]),
  ([N G L O,N A B D,P R S T,P G M Q,N M S T,N M R S,P L M Q,N O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E B E,k B B R,k D M R,k D S F,k E D B,k A A F,k A Q M,k G T R,k B B Q,k J B O,k B A I,k A Q L,k D T B,k D B I,k I M I,k G O O,k B G S,k G R K,k I E F,k B G R,k D A D,k D B D,k A M F,k A D L,k A I S,k G O D,k G K Q,k E R R,k E M K,k D D D,k G K L,k D I Q,k D M A,k E A R,k E A T,k F S O,k G E L,k I Q G,k B M Q,k D F J,k B Q E,k J O G,k D D K,k D D O,k G R B,k J M F,k I A S]), ([P F G L,P G L O,P L M Q,P M O R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A F,k A Q M,k D K B,k A A L,k B A J,k A Q L,k I A D,k I D M,k D B I,k G O K,k G O L,k J A A,k I A L]),
  ([N D F G,N K R S,P M O S,P E F G,N F G M],[k A A A,k A A B,k A A G,k A A K,k A A O,k D F J,k B B R,k G T R,k I L I,k B B Q,k G M R,k A R T,k D E T]), ([N A B D,N M S T,N I K M,P F O Q,P R S T,P G M Q,N E J O,P L M Q,P M O R,N M R S,N O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O I,k B B R,k D K G,k D S F,k A A F,k A Q M,k G T R,k J O J,k B B Q,k B A J,k E F G,k A Q L,k D T B,k A M T,k D A R,k A R T,k D B I,k I M I,k D B D,k F B B,k F B D,k F B F,k A I S,k E D T,k I O O,k E M K,k A M F,k D S A,k D B T,k A L T,k G J Q,k G J S,k G K L,k G K Q,k G E J,k D T T,k A F K,k B Q I,k D S L,k I J B,k A F J,k A F M,k J B R,k B E K,k B O E,k B O J,k G O O,k G Q K,k G R B,k I T B,k E R M,k D R D,k D D K,k J O K,k I Q F,k F G S,k E Q B,k E J I,k B M S,k B M T,k F T O,k G B D,k D R L,k F R K,k I L E]),
  ([P D F G,P E I K,P L M Q,P M O S,N I K M,N D E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A E M,k D S F,k A A F,k G T R,k F S G,k D T B,k I M I,k E O G,k G E J,k G E L,k D S L,k D M A,k J B R,k I J B,k G R B]), ([N F G L,P L M Q,P A B D,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A G G,k B S E,k B B R,k D M R,k A M T,k A A F,k D G J,k B B Q,k E G R,k D B D,k D G O,k E G T,k D F S,k I B R,k D Q O,k J M D,k A M F,k A L T])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N M Q R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k B B R,k D K G,k D M R,k D S F,k E D B,k A A F,k A Q M,k D K B,k G T R,k B L L,k D S A,k E B L,k E E Q,k E E R,k E F I,k A A L,k B M L,k B B Q,k A M O,k A Q L,k D T B,k B L K,k B L R,k B J T,k A J A,k D B I,k I M I,k B L Q,k A R J,k B G T,k J E I,k J E J,k F E I,k B L T,k B M F,k E D S,k E F E,k E F G,k A M E,k B I O,k J O F,k J O L,k E G D,k E G E,k D D K,k J O M,k J O O,k J O J,k B A I,k E B E,k D F J,k J B O,k B G S,k G O O,k G R B,k G R K,k I E B,k I E F,k I A S,k D E D,k D I Q,k E A T,k D B D,k E G L,k A I D,k G O E,k E I D,k I Q O,k B S T,k E M D,k G T L,k F I J,k A M K,k G A O]), ([P K R S,P E F I,P I Q R,N E J K,P F G O,N I J T,P R S T,N G L M,N G L O,P A B D,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A M,k I T B,k E M D,k B B R,k D E D,k D K G,k G E M,k A A F,k A A T,k A A L,k B D F,k F I J,k F J E,k B B Q,k E G L,k E G E,k D O I,k E A K,k B T G,k G T L,k D D K,k A M I,k G D B,k F I Q,k D E G,k E A R,k F G I,k F F M,k I T L,k E B D,k F J R,k G F B,k G F F,k B F I,k G D D,k B T T,k I B G,k B R F,k E B Q,k I O Q]),
  ([P E I L,N G L M,P R S T,N E J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A F,k G T R,k A A L,k D T B,k G F F,k G R D,k F F M,k E A R]), ([N G L M,N I J T,N E J K,P F G O,P R S T,N G L O,P A B D,P J K R,N I J R,N G M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J O S,k B A L,k B B R,k D E D,k D K G,k A A F,k B S B,k G T R,k A A L,k E B F,k E B G,k B B Q,k F G R,k E G E,k D A K,k E A J,k A S Q,k B J A,k D D K,k D D Q,k A E E,k D T T,k G Q T,k G R B,k I Q J,k E J I,k E L J,k I G J,k D B D,k J O R,k I Q R,k F R R,k G O E,k D S L,k I A T,k J B T,k E B R]),
  ([N I K R,P I L O,N E J T,N G L O,N D E L,N Q S T,N K R S,P I L Q],[k I Q Q,k I Q R,k D E M,k E B E,k E B G,k A K T,k B M F,k B A Q,k G S T]), ([N E I L,N K R S,N G L O,P A B D,P M Q R,P E G I,P F I K,N E J T,N D E L,N Q S T,P G L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k E D L,k D K G,k D K B,k G T T,k A A L,k E G E,k B G K,k D D K,k D D O,k D D Q,k B I A,k G Q T,k J Q A,k G O K,k A L J,k G O E,k G Q D,k A L I,k D B D,k D S M,k E G O,k I D S,k G R M,k D I S,k F T G]),
  ([P I K R,P E I R,N G L O,P M Q R,P A B D,P G L M,P E G I],[k A A A,k A A B,k A A J,k A A M,k A A O,k A L I,k B B R,k D S F,k E G F,k A A L,k G Q D,k E G O,k B B Q,k D D K,k D I G,k G Q T,k E I D,k D S M,k B S R,k G R M,k F T G]), ([N D G L,P E I L,N E J T,P G I K,N B J K,N G L O],[k A A B,k A A G,k A A K,k A A O,k B S R,k D I T,k G T R,k F M F,k G R E,k D I I]),
  ([P K M Q,P D G L,P G L M,P A B D,P M Q R,P J K M],[k A A J,k A A O,k E L Q,k G R M,k F I J,k F T G]), ([N K R S,P I L R,P A B D,P R S T,N G L O,N E J K,N L M R,P F G L,P G L M,N B J K,P E G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J I E,k B B R,k D A L,k D A O,k D E D,k D K G,k G E O,k F M I,k A Q M,k I A D,k A A L,k D A T,k B B Q,k B I I,k E G I,k E G L,k E G E,k A Q L,k D E Q,k D D K,k D B I,k G Q T,k G O L,k I A A,k J Q B,k A L L,k G M D,k J Q D,k D J L,k D T A,k J Q E,k J Q F,k I D B,k I D E,k E B F,k E B R,k G R F,k J B S,k D T D,k G G A,k G R E,k E B D,k E M F,k G T Q,k A D G,k F K R,k F I M,k G D I,k B T D]),
  ([P A B D,P J K Q,P R S T,N E J K,P F G L,P E G I,P E G L,N G M Q,N G L O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k B B R,k D E D,k D K G,k D S F,k G E L,k G E O,k A A T,k A Q M,k D K B,k A A L,k B B Q,k E G J,k E G K,k E G L,k F G R,k E G E,k G Q B,k D A T,k A Q L,k B J A,k D L K,k G S R,k D D K,k D B I,k B G S,k E I T,k G O K,k G Q T,k J O T,k G F E,k G Q L,k G S G,k I A A,k F F M,k B K L,k D T I,k J Q G,k E M D,k G T L,k F I J,k F I O,k A M I,k F T G,k B S R,k D I S,k E I D,k F G J,k D I I,k F J B,k I D S,k B T M]), ([P I L O,P D L M,P B D L,P M O R,N A J K,P E I K,N D F I,N E F G,N B J K,P F I K,P L O S,N M R S,P L O Q,N F J Q],[k A A O,k A A Q,k I R A,k I D S,k D B D,k F M G,k G O G,k B O O,k D G D,k F I Q,k G R G,k F O A]),
  ([N D G L,P B D F,N E J K,P F G L,P E G L,N I J R,N A B D,P R S T,N G L O],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A G D,k B O E,k J O Q,k A I K,k B Q T,k D I S,k D I T,k D J A,k D K T,k G E L,k A A F,k A Q M,k G T R,k A A L,k A G F,k A I J,k F G E,k J B O,k B Q E,k D A T,k D I Q,k A Q L,k A B Q,k B O L,k E F E,k G F E,k G Q L,k D B I,k F F M,k G O L,k G O O,k D K A,k J D Q,k A Q R,k D J I,k I D E,k E L Q,k E T B,k I O L,k G E T,k I A A,k F I S,k F I T,k J Q J,k D D O,k D G A,k D I I,k F M M,k G E M,k F G M,k F L R,k F I O]), ([P G L M,N I L O,P B D F,N E J K,N A B D,P R S T,P F G L,P D G L,N G I O,N I J R,P E G L],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J I E,k G F E,k A Q M,k G T R,k A A L,k G Q L,k F S R,k F A M,k D A T,k A Q L,k D T D,k F F M,k G Q A,k E F K,k D B I,k J D Q,k G O L,k B M I,k E B R,k B M F,k I D E,k D T S,k E T B,k I O L,k J A I,k B Q B,k F M K,k I A A,k E J I,k B O G,k F M E,k G B B,k D G A,k F R J,k G E M,k I I Q,k D B F]),
  ([N I L O,P B D F,P R S T,P J K Q,N E J K,N A B D,P F G L,P D G L,N G I O,N I J R,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k J O Q,k J Q L,k D K G,k G E L,k A A F,k A A L,k J O S,k B Q E,k B J A,k D D O,k A E S,k F G S,k G F L,k E I T,k A Q F,k F M D,k F M J,k D B K,k D G O,k G E S,k G O Q,k F F A,k E A R]), ([P I K M,P F L Q,P L Q S,P R S T,P B D F,P A B J,N I J R,P M O Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k J O Q,k B B R,k D K G,k A Q M,k B K T,k A A L,k B L A,k B B Q,k A Q L,k G O S,k B E E,k G Q T,k I O K,k D B I,k B Q G,k D D K,k G O L,k E J T,k D G K,k I I F,k I T B,k I Q E,k I I K,k E J I,k F R I])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N E I K,P D G O,P B D F,P A B J,P R S T,P M O Q,P L Q S,P F L Q,N I J R,P L M R,P E L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J Q O,k G K T,k G L A,k E D D,k A Q M,k D D L,k D K L,k B E B,k J B Q,k A Q L,k A E Q,k E M Q,k B F J,k D B I,k I T B,k E Q M,k G O O,k I I K,k J B T,k A Q G,k E B R,k I Q J,k G B A,k E J I,k F R I]), ([N F I K,P E I K,P M O Q,P R S T,P F G O,N I K M,P F L O,P L O R],[k A A O,k J O D,k J O Q,k D O A,k D O D,k I E J,k B J A,k F D R,k G R B,k J B T,k I A T,k E B R]),
  ([N B J K,P I M R,P M O Q,P B D F,P R S T,P F G O,N I J R,P I Q R,P I L O,P L Q S,N E I L,P L M R,N A B D,P D G L],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B Q B,k F M J,k F M K,k A A F,k F M I,k B S B,k B O G,k B E O,k B K A,k D G O,k D E K,k G O Q,k D B K,k D B L,k J Q O,k J Q Q,k F M D,k J Q R,k D D Q,k F M E,k I Q J,k E L J,k I G G,k D B D,k G O G,k G O J,k D G D,k G A S,k I O R,k E B Q]), ([N M R S,N E I L,P E G I,P R S T,P I L O,N E F G,P A E J,P J K Q,P B D F,P I Q R,N A B D,P D G L,N G L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k E A R,k B B R,k D K G,k D S F,k A A F,k B S B,k G T R,k A A L,k B Q E,k D A T,k B K G,k B B Q,k G Q B,k B E O,k D K F,k E A J,k A S J,k B J A,k I M O,k G Q O,k D T M,k E B G,k J Q S,k E I T,k E T I,k A B B,k F G S,k B O O,k B O R,k D D K,k D D Q,k E S J,k E S K,k I Q J,k I Q R,k E L J,k G Q D,k I G G,k D S L,k D B D,k J B T,k E S G,k E B R,k I A T]),
  ([N G L M,P B D F,P R S T,N E J K,N A B D,N G L O,P D G L,P E G I,P I L O,N E F G,P J K Q,N G M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J O D,k J O Q,k J O S,k B A L,k B R M,k D A D,k D M R,k D S F,k G E O,k A A F,k A A L,k B M L,k E B G,k A D L,k A S Q,k B E O,k E A K,k B J A,k D T T,k B G S,k E R R,k J Q T,k B J G,k F F M,k B J F,k D J R,k I A E,k E T I,k F G I,k D B D,k F M J,k F M K,k E B D,k G F B,k D G O,k B O I,k G F D,k D B K,k D B L,k I E M,k I I B,k I T L,k B F Q,k E Q I,k I M B,k F D B,k G D Q]), ([P E F I,N D F I,N G L O,N M R S,P I L O,N Q S T,P F I M,P I O R],[k A A O,k G O G,k G O I,k I R A,k D G F,k E B E,k I R D,k B M F,k B M I]),
  ([P F I L,P L O R,P I L O],[k A A B,k A A K,k A A O,k A A Q,k I G I,k D G J,k A J R,k G B Q]), ([N I M R,P E F I,N Q S T,N E I L,P F G L,P A D E,P M Q R,P J K M,P J K Q,P B D F,P F I K,N G L O,P I L O,N M R S,P I O R],[k A A A,k A A M,k A A O,k A J L,k D Q A,k E E K,k G E I,k A A L,k G O E,k J R B,k B G L,k G O L,k F M E,k E I R,k E T B,k E T I,k F G S,k I D B,k D D Q,k E B G,k I Q R]),
  ([P L O R,P F I K,P F G L,P A D E,P J K Q,P R S T,P B D F,N E I L,P D G L,P G L M,N G L O,P I L O,P I L R],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J R D,k B E T,k I M Q,k D K G,k I A D,k A A L,k A Q B,k D B D,k F F M,k D B I,k G O E,k J R E,k G O L,k G O G,k F T J,k F M E,k E I R,k E T B,k E T I,k F G S,k I D B,k D D Q,k E B G,k I Q R]), ([P D F I,P L Q S,P A D E,N E I L,P J K Q,P R S T,P B D F,P F I K],[k A A A,k A A B,k A A M,k E Q J,k E Q K,k F M E,k D K G,k E E E,k B G S,k E I T,k E T I,k F G S,k I Q R,k D D Q]),
  ([N I K M,N E I L,N A B D,P R S T,P A D E,P J K Q,P B D F,N G L O,N L R S,P F G L,P D G L,P G L M,P I L O],[k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k D K R,k I A A,k I A D,k A A L,k F S R,k F A M,k J R F,k F F M,k G Q A,k E F K,k B K R,k E B D,k B L I,k B L T,k B L F,k B K Q,k A R K,k B A S,k D B Q,k E B F,k E B G,k F D J,k J R G,k A E Q,k F T J,k D D Q,k I G T,k I R B,k D B D,k G O G]), ([N B J R,P F L R,N G L O,P R S T,P F L O,P L Q S,N K R S,P D E I,P B D F,P D F K,P J O R],[k A A A,k A A B,k A A J,k A A Q,k F R I,k A E J,k D K G,k F R G,k I I K,k F O T,k E M Q,k D B L,k G L F,k G M L,k I T O,k E B D]),
  ([P I K M,P B D F,N I J R,P R S T,N G L O,P D F K,N L R S,P I L O,P J K Q,P A D E,P F G L,P F G O,N F M Q],[k A A A,k A A B,k A A M,k A A O,k A A Q,k J O D,k J O Q,k A S L,k B B R,k D K G,k D S F,k A A L,k I O L,k B B Q,k A R R,k B E E,k E R B,k G Q T,k B G J,k I O B,k I D B,k I D E,k D D K,k E B G,k E B Q,k E J T,k F G S,k I O Q,k I T B,k E I R,k F M J,k D G Q,k D I B,k J R J,k E J I,k I Q E,k I I F,k D B L,k G O R,k E B D,k B I D,k B I E]), ([P B J K,P E I L,P I L R,P D E J,P A D E,P O R S,P R S T,P J K M,P K M O,P J K Q],[k A A M,k F Q O,k A A L,k E T M,k F S E,k G M D,k E J M,k F K O]),
  ([P J K Q,N E J K,P R S T,N G L O,P F G L,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k D A D,k D E D,k D S F,k G E L,k A A F,k A Q M,k G T R,k A A L,k A E L,k A D L,k B Q E,k D A T,k B A I,k A Q L,k A S K,k B J A,k D B S,k D D D,k D D F,k D B I,k B G S,k E R R,k G Q B,k G Q R,k G O L,k B G R,k J Q I,k A M F,k B M Q,k J Q K,k J Q M,k J R A,k F S R,k F T L,k F T S,k G Q L,k G Q A,k F F M,k B K M,k B K L,k D T I,k J R K,k I A A,k J R I,k G G A,k G K R,k G R E,k B A S,k E B D,k A S Q,k E B F,k B L I,k F F R,k E A A,k G R F,k D Q R,k J R L,k B Q B,k F M E,k D G B,k G E M,k I F L,k D B G,k F Q F,k I I R,k A B I,k E J F,k E J M,k G M A,k F S B,k E K G,k I I I,k J A R]), ([P B D F,P J K R,P I Q S,P R S T,P D F K,P O R S,P I L R,N K O R,N E J K,N I L Q,N B J K,P F I K],[k A A B,k A A Q,k F M E,k B Q B,k D E D,k A E Q,k D G B,k D D Q,k G E M,k I F L,k B Q F,k D B G,k F Q F,k A B I,k E J F,k E J M,k G M D,k F S B,k E K G,k I I I,k J A R])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P E I L,N B J K,N G L O,N E J K,P F G L,P R S T,N D F G],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O S,k J R M,k A L Q,k D A M,k D E D,k G E L,k G T R,k A A L,k A E L,k I A D,k G I T,k I B J,k A L O,k I B Q,k D A T,k A K J,k D B S,k B G I,k B G L,k F F M,k E A A,k A L B,k D B I,k I B M,k G Q L,k G Q T,k G O L,k E B R,k B K M,k D O B,k D G L,k J D Q,k B K L,k D T D,k D T I,k G G A,k G R E,k E B D,k F F R,k G M J,k J R O,k B M Q,k E G L,k E G M,k J Q G,k D E I,k G T L,k A M I]), ([N B D F,N E I L,N G L O,P R S T,N D E L,P F G L,N E J K,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J O D,k J O Q,k A D O,k B M Q,k B S F,k B S G,k J R M,k B B R,k D A D,k D E D,k D K G,k D S F,k F L Q,k G T R,k A A L,k B S R,k I B K,k I B L,k B B Q,k A D L,k E G L,k E G E,k D B S,k E B F,k D D K,k D D Q,k G Q B,k G S R,k G Q T,k I M R,k E I E,k J O T,k F T S,k I A A,k B G I,k J Q B,k E M D,k G T L,k F I J,k A M I,k D E I]),
  ([P I L Q,P G L M,P F G L,P K R S,P R S T,N B J K,P B D F,P D G L,N J K Q],[k A A A,k A A K,k A A M,k A A O,k A A Q,k J O D,k B D E,k D M T,k I A D,k I B K,k I B O,k A A L,k B G F,k B G I,k E B G,k D B D,k F F M,k B D J,k I R B,k G O G,k D G E,k E Q I,k F M E,k I T B,k D O B,k B E A]), ([P G L M,P K R S,P E G L,P R S T,N B J K,N E I L,P F G L,P B D F,N J K Q,N G L O,P O Q S],[k A A A,k A A K,k A A M,k A A O,k A A Q,k J I E,k D K J,k I A D,k A A L,k G Q L,k B Q E,k B G I,k B G L,k F F M,k E M D,k J D Q,k D I S,k J R S,k D D Q,k E J T,k F I S,k I T B,k D K M,k B E E]),
  ([N I L Q,P K R S,P R S T,P B D F,P I Q R,N B J K,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k D D Q,k D K G,k F M J,k A A F,k A A L,k A E Q,k F M D,k E M Q,k D G O,k E Q M,k I T B,k A Q G,k B E E,k D B L,k G E S]), ([P F I M,N G I M,P R S T,P E F I,N E J K],[k A A M,k A A O,k G F B,k A A L,k G O G,k F F M,k D T M]),
  ([P K R S,N B J K,N J K Q,P F G K,P R S T,N E J K,P B D F,N E I L,N I J R,P E G L,P F G L,N G L O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k J O D,k A K I,k G I R,k D M T,k F M J,k G E L,k A A F,k I B J,k A A L,k E B F,k D A T,k D G O,k D T T,k I B M,k J S A,k E B Q,k E B R,k I B O,k J R T,k D B D,k A S J,k E A J,k J S B,k I M K,k D G D,k E Q I,k F M E,k I T B,k B E E,k I E K,k D O A,k D B L,k F F F,k G F D]), ([N I K M,N F I K,N K R S,P O Q S,P F G L],[k A A G,k D O A,k I A A,k A A F,k J B T,k E A J]),
  ([P I L Q,N K R S,P R S T,N G L O,P F L R,P F L O,P B D F,N J K Q,P O Q S,P F G L,P A B J,N I J R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k B D E,k D S J,k B B R,k E D D,k G T R,k I B K,k I B O,k A A L,k B D D,k B B Q,k I B Q,k A S K,k E B F,k E B G,k D B D,k D B I,k A R R,k I Q J,k I Q R,k G O L,k I O E,k E J I,k G O E,k J S E,k B D T,k G Q T,k D G L,k D D K,k J R J]), ([N B J K,N E J K,N G L O,P F G L,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J R M,k J R Q,k B Q B,k D A L,k D A M,k D A O,k D S F,k G E L,k F M I,k G T R,k A A L,k A E L,k B D E,k I B K,k I B Q,k D A Q,k D A T,k J R R,k A S K,k D B S,k D D D,k B D D,k E B G,k D B I,k I B M,k F M J,k F R B,k A R R,k G Q B,k G O L,k E B R,k J S D,k B I I,k J B S,k D I B,k D G Q,k J S F,k D D Q,k A E Q,k A G O,k F M E,k A Q G,k J S E,k D B L,k B D T,k I O B,k G O R,k D G L,k E B D,k J R J,k B I E,k E J I,k B I D]),
  ([P I K M,P A D E,P B J K],[k A A A,k A A B,k A A M,k A A O,k B B R,k D K G,k A A L,k B B Q,k G Q T,k D D K,k E J Q,k F G S,k B B S,k E I R]), ([N J K R,N E J K,N D F G,P R S T,N G L O,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J R M,k D K K,k A L Q,k G E L,k A A F,k G T R,k A A L,k I B K,k B Q E,k D A T,k D L I,k D T B,k B G L,k E B F,k I B M,k D L D,k G F F,k I A D,k I M R,k E B Q,k E A J,k E A K,k B R L,k D D Q,k I F E,k E M G,k F G I,k A B L,k E G E,k F G S,k D B Q,k E B D,k F K K,k B M Q,k F K G,k G L K,k I M Q,k D I F,k D J M,k F O S,k I T R]),
  ([P A B J,P O Q T,P F G L,P B J K,P J K R],[k A A G,k A A K,k A A M,k A A O,k E J B,k A A F,k A A L,k A M B,k E I R,k D L D,k I A D,k J D L,k E A J]), ([N G L M,P L Q S,P E G I,N K R S,N I K M,N D E I,P O Q S,P R S T,N E J K],[k A A G,k A A O,k J O S,k A A F,k D D Q,k E A J,k I Q R,k J B T,k G Q D,k D S L]),
  ([N E J K,N G L O,P R S T,P F G L,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J R M,k J S G,k J S J,k D E D,k D K G,k D K T,k D L B,k G E L,k G T R,k A A L,k A E L,k I B K,k E T I,k B Q E,k D A T,k D B S,k D D D,k E B G,k B I I,k J S I,k I B M,k D T I,k E B R,k J B S,k D T D,k E B B,k J S K,k F G S,k J S L,k G F E,k B G I,k F S E,k D S M,k G Q D,k I Q R,k D D Q,k G G A,k G R E,k A E I,k E B D,k E J M,k E T M,k F K O,k G M D]), ([N A B J,N I L O,N B K M,P E F I,P I O R,N J K R,N J K Q,N D F G,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S D,k D K J,k D M T,k B B R,k A A F,k G T R,k A A L,k A B E,k F G T,k E D M,k D T B,k D T D,k B G L,k B Q J,k B Q K,k B Q L,k I M I,k I M O,k I A D,k I B M,k I E S,k B J S,k E A R,k E B Q,k E B T,k I O A,k I T R,k I T S,k B Q A,k B Q D,k F R E,k E T K,k F O R,k D E F,k G G B,k F O J,k B Q E,k G L R,k F G S,k D E A])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P B E J,P A B E,P R S T,P E I O,P I O R,P E J K,P M R S],[k A A M,k E I L,k A A L,k J A L,k E M I,k G L R,k F K F]), ([N B E J,N I O Q,N D E L,P I O R,N D F G,N A K M,P D F I,N J L O],[k A A A,k A A B,k A A G,k A A O,k D A E,k B B R,k D J J,k D M R,k A A F,k A F S,k F L T,k E D M,k G B T,k B M Q,k F K L,k B T F,k F I E]),
  ([P O Q S,N J K S,P R S T,P I O R,P E J K,N D F G,P D F I,N D E I,N B E F,P L O Q,N L M S,N G L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J A E,k I L L,k I Q B,k B B R,k A A F,k G T R,k B M A,k A A L,k A M B,k D F M,k D E A,k E D O,k E A J,k D T B,k G R J,k I M O,k D Q B,k E A R,k G M K,k E M G,k E T O,k F O K,k J S R,k F O R,k J S Q,k G G B,k B O O]), ([P G O Q,N B E I,P D F I,N D F G,P M R S,P R S T,P E J K,P L O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O Q,k D M R,k D S F,k A A F,k G T R,k A A L,k A M B,k D T B,k B J A,k E M I,k E T S,k F A S,k F E S,k I F D,k B G S,k G A B,k D F A,k I E G,k I B M,k A O E,k E D T,k B Q K,k B S G,k D A T,k A M F,k F G L,k F L T,k J F J,k F K F,k I L R,k J A L,k D F R,k G L M]),
  ([N D E I,P E J K,P I O R,N D F G,P D F I,P R S T,N G L M,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J O D,k D D O,k A A F,k G T R,k A A L,k A M B,k B E M,k D T B,k D T D,k G R J,k D Q I,k D D R,k G R D,k I A E,k B J Q,k A L K,k E A R,k E A S,k D A G,k E M I,k E T S,k B L S,k F O K,k F O Q,k F D S,k A D T,k J S T,k E B Q,k E B R,k I O A,k I T R,k J S S,k J S R,k E S R]), ([N G L O,P F G L,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k J S M,k B B R,k D J J,k D K G,k E D B,k A A F,k G T R,k A A L,k A M B,k A T R,k E D M,k A S K,k D T B,k B J A,k G R J,k I F D,k D F B,k I M O,k B G S,k D Q B,k I A D,k I A E,k D B O,k A O E,k I B K,k E A K,k E A R,k D B D,k E B F,k F G I,k E M I,k E T S,k I M R,k D T R,k E B D,k D G B,k I M Q,k D O K,k J S O,k J T A,k F K G,k A F L,k E G E,k E M Q,k F O I,k E O K,k B M Q,k I T L,k A J M,k I L R,k D F R,k G L B,k D A T,k I B E,k E B Q,k I E O,k I T R,k D B Q,k F O S,k G L D,k D I F]),
  ([P D E I,P I O R,N I J R,P G L M,P F G L,P K M O,P R S T,N A J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k J I E,k D K G,k A A F,k A Q M,k B Q E,k E M Q,k A Q L,k F I S,k I T O,k D B I,k E F E,k A J J,k I O K,k I A A]), ([P I O R,P D F I,P F G L,P R S T,N A J K,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T B,k B B R,k D S F,k F J K,k A A F,k A Q M,k G T R,k A A L,k A E L,k I A I,k B B Q,k B A J,k A Q L,k B J A,k D B S,k F E M,k I A D,k D B I,k G Q B,k E F K,k G R J,k G O L,k G O O,k B D K,k D A D,k D E D,k I A L,k I E D,k A M E,k A D L,k J T D,k E F M,k A E R,k D D K,k F F F,k G I A,k I A A,k A G J,k F I T,k G O E,k A G I,k A B O,k B E I,k F F R,k E F E,k E S T,k G R L,k F M E,k B M Q,k E G L,k F I J,k F I M,k D E I,k F T D,k F T G,k J A I,k D O O,k B R A,k E I F,k I B F,k G E F,k I Q S,k A D S,k G T L,k B T I,k G D E]),
  ([P M O R,P F I K,N D F G,N M R S,P D F I,N A J K,N I O R,P K M O,P J K M],[k A A J,k A A O,k B F F,k E S T,k G R L,k D Q A,k F M E,k F T D,k B M Q,k F I J]), ([P A B D,P O R S,P R S T,P I L R,N D E I,P D F I,N K O R,P F G L,P J K M,P F I K,P E F I,N A J K],[k A A B,k A A J,k A A M,k A A O,k J O Q,k A G J,k F S J,k A A T,k A A L,k A G I,k F I Q,k G R J,k F I M,k D E D,k E G I,k E G L,k G G O,k G T Q,k J L M,k B T D,k D A A,k G D I,k G M D,k F K R,k E M F]),
  ([N D E I,P D F I,P F G L,P R S T,N D F G,N A J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A E R,k J O Q,k J T B,k J T E,k B B R,k D M R,k A A F,k A Q M,k A A L,k I A I,k B B Q,k B A J,k A Q L,k D D K,k I A D,k J I E,k D B I,k G Q T,k F F M,k G R J,k B Q E,k G O L,k I A A,k D E D,k G E M,k I A L,k J T F,k B K B,k E F E,k B K M,k F F R,k B K L,k D O M,k J T G,k B M Q,k E Q D,k F M E,k A E I,k E T B,k F S E,k E T M,k I D B,k E J M,k E B F,k F K O,k I O E,k G M D,k D D Q]), ([P D F I,N A K M,P F G L,N D F G,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J T B,k D K G,k A A F,k A Q M,k G T R,k A A L,k B A J,k A Q L,k D T B,k I A D,k J I E,k D B I,k A D E,k F F M,k B Q E,k G O L,k A D F,k I A L,k J T E,k J T I,k E G E,k E J R,k E J T,k F G S,k F I S,k F J T,k B M Q,k E I O,k A J J,k D K S,k F M J,k I A A,k J K A,k B E S,k B F F,k I O B,k B K T,k I T G,k E F E,k D I B,k E J F,k F O T,k F Q D,k G L F,k I E Q,k D B L]),
  ([N I L Q,N B J K,P R S T,P J K M,P G L M,N K O R,P O R S,P B D F,N D F I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k D G B,k B B R,k B Q B,k D A L,k A A F,k A Q M,k G T R,k A A L,k B B Q,k F G E,k A Q L,k A S S,k D I J,k B G L,k F F M,k G R J,k A Q D,k B K A,k D B I,k A S R,k D T T,k E A A,k G E M,k B K M,k G O L,k D B G,k B K L,k I F O,k D T I,k J R O,k D G L,k F T L,k I T T,k B S S,k E J F,k F L R,k F Q J]), ([N E F I,N A J O,N M R S,P E G I,N A B D,N E F G,P G L M,P M Q R,N B J O,P B D F,N F O R,P I L Q,N K O R,P I L R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k I G R,k A A F,k A Q M,k D G J,k A A L,k D B D,k D B E,k D B R,k D T B,k A Q L,k F Q E,k B I O,k I F L,k I I A,k D B I,k I F I,k B L A,k A K B,k F Q F,k F Q J,k G O L,k A M E,k B O O,k D G L,k F T L,k F T M,k F L B,k G R M,k B O E,k B O J,k F L R,k F O D,k D I L,k D J Q,k G G T]),
  ([P J O R,N B J K,N D F I,N A B D,N K O R,P F G L,P E G I,P G L M,P B D F,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B G Q,k J I E,k E M F,k E T M,k F E F,k J B K,k J O Q,k B B R,k F M J,k A Q M,k D G J,k G T R,k I A D,k B L T,k A A L,k A M B,k B B Q,k A Q L,k E Q T,k J T K,k B M A,k B I M,k B J A,k F F M,k D F S,k D B I,k I I S,k B J J,k F F F,k G G R,k G O O,k B K L,k A R A,k D T I,k D B Q,k F D J,k J T L,k F M G,k G E M,k G G O,k B O O,k A G K,k I O G,k I O I,k B O J,k E B F,k D G E,k I D B,k I D I,k G G Q,k G R M,k A K B,k D J Q,k F L B,k F O D]), ([N B J K,N K O R,P F G L,N A B D,N D F I,P E G I,P G L M,P B D F,P O R S,P R S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T M,k B B R,k A Q M,k I A D,k A A L,k A E Q,k B B Q,k A Q L,k I T T,k J T K,k B J A,k F F M,k D D K,k D B I,k G R B,k G O L,k B D S,k I D B,k I D F,k D G E,k E B G,k D B D,k I R B,k G O G])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P O R S,N A B D,P R S T,P F G L,P J K O,P E G I,N D F I,P G L M,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O Q,k F F R,k J I E,k B G A,k D S F,k A A F,k A Q M,k G T R,k I A D,k A A L,k A E Q,k J T O,k B Q E,k F F T,k A Q L,k G R J,k A E I,k E T B,k E T E,k F S E,k B K A,k D B I,k D E D,k E T M,k E J M,k J E D,k G O L,k F K O,k D T I,k I D B,k G G S,k G M D,k E B F,k D D Q,k I O E]), ([N I L Q,P B D F,P R S T,P K M O,P J K M,P G I O,P M O R,P G I M,N D F I],[k A A B,k A A G,k A A K,k A A O,k A A Q,k J O D,k B I Q,k E S T,k F E A,k D G B,k G T R,k F F M,k B Q B,k G E M,k A S S,k D I J,k D B G,k E A A,k F S Q,k I I R,k G O T,k G A F,k I I L,k F R J,k J A G,k E J I]),
  ([N A B D,N I O R,P R S T,P F G L,N D F I,N A J K,N D F G],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k B M R,k J T B,k A A F,k A Q M,k G T R,k A A L,k A E L,k A E Q,k I A I,k B A J,k A Q L,k B J A,k D B S,k F E M,k I A D,k D B I,k J T Q,k E F K,k F F M,k G O L,k G O O,k D T R,k E F E,k I R E,k I A L,k I E D,k B F F,k D D S,k E S T,k E F M,k D T M,k A K L,k B Q B,k F F F,k J T R,k G Q Q,k I R B,k D J F,k E B G,k I D B,k I D K,k J A I,k E R F,k G O T,k E J I,k A F D,k F S Q,k D E R,k B O D,k B Q S,k F R Q,k F M Q,k F J M,k F I O]), ([P M O R,P F M O,P A B D,N M O Q,N M R S,N A K M,P F G M,N F J R,N I O R],[k A A B,k A A G,k A A K,k A A O,k A A Q,k I G D,k B F F,k G T R,k G O T,k D J F,k D T M,k F K D,k F S Q,k B S Q]),
  ([N E F I,N D I M,P M Q R,N F O R,P A B D,N A E F],[k B R I,k F G O,k I I A,k B T E]), ([P B D F,P A B D,N D F I,P F G L,P R S T,P J K O,N M O Q,N A K M,N I O R,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A B A,k J O Q,k F K B,k A O K,k J I E,k B B R,k A A F,k A Q M,k D G J,k G T R,k I A D,k A A L,k D I D,k B B Q,k A Q L,k E I A,k E I B,k A D E,k F F M,k G R J,k D F S,k D B I,k A D F,k J T T,k D E D,k G O L,k F I J,k F I K,k F I R,k E F E,k E G I,k E G L,k D G L,k F F R,k I J A,k G T Q,k G R M,k I T T,k D G M,k E M F,k F K R,k F L I,k F G J,k B S Q,k F T F,k D T J,k D T M,k G D J,k K A A,k G G O,k G G Q,k I O I,k D A I]),
  ([P O R S,N I R S,N M R S,P D I M,P D G I,P A B D,P R S T,P F I L,P I L R,N E J O,P D F K,N D E K,N E J T,P J K O],[k A A J,k A A M,k A E T,k G T Q,k F F R,k A A L,k D E J,k I F L,k A K A,k A G S,k A J Q,k A G R,k I F I,k E M F,k F K R,k F K T,k G D F,k G D J,k G D K,k D A J,k D T M,k F M O]), ([P M O R,N D E K,N M R S,P D G I,N I O R,P K M O],[k A A O,k B F F,k G R L,k D T M,k F T F]),
  ([N I O R,N A K M,N D F G,P F G L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k J T B,k J T J,k B B R,k A A F,k A Q M,k G T R,k A A L,k A E L,k I A I,k A E Q,k B B Q,k B A J,k A Q L,k B J A,k D B S,k D E B,k D D K,k I A D,k J I E,k D B I,k A K O,k A D E,k F F M,k G R J,k B Q E,k G O L,k G O O,k A K S,k A D F,k D E D,k I A L,k I E D,k A M L,k J T S,k E F M,k A A R,k E G I,k E G L,k F I J,k F J S,k F F F,k F I Q,k D E S,k K A B,k A M M,k A D O,k A D R,k B S J,k B S K,k B S L,k G T O,k B S Q,k D T I,k K A E,k E F E,k F F R,k D E J,k A K A,k F D J,k I I A,k B T E,k D A B,k K A D,k A L M,k G T F]), ([P O R S,N I K Q,N D E I,P I O R,P R S T,P J K O],[k D D M,k F D T,k F F R,k A L E,k B E I,k G M I]),
  ([P A B D,P D G I,N M O Q,P R S T,N A J K,P M Q S,N D F I,P F G L,N E K M,P M O R,P G L M],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k D L M,k B B R,k D S F,k A A T,k F I J,k A Q M,k B S B,k I A D,k A E Q,k B B Q,k E I D,k D E I,k F T F,k F T G,k A Q L,k F E A,k D D K,k D F S,k J A I,k D T J,k B S S,k D B I,k D E D,k F I Q,k E L J,k G R G,k I D K,k F I O,k E G L,k I G K,k D A B,k G O T,k B T O,k F J B,k G O E,k F J O,k I Q S,k B T I,k G T L,k G D E]), ([P I M O,N A B D,N M O Q,P M O R,P F G M,P R S T,N D F I,N I J R,N B J K,P G L M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k J O D,k B B R,k A A F,k B S B,k G R G,k A E Q,k B B Q,k B J T,k A F R,k D D S,k F T A,k D F S,k E F K,k A F Q,k B O E,k I Q K,k A G L,k E L J,k D I D,k I G D,k I G K,k G O T,k D J F,k D B E,k F M Q,k F M G]),
  ([P D G I,P I O R,P R S T,N D F I,N D F G,N A J K,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T B,k B B R,k D S F,k A A F,k A Q M,k G T R,k A A L,k A E L,k A E Q,k I A I,k B B Q,k B A J,k A Q L,k B J A,k D B S,k D D K,k A O K,k F E M,k I A D,k D B I,k G Q B,k G R B,k E F K,k F F M,k G O L,k G O O,k K A G,k I A L,k I E D,k E F E,k E F M,k E S T,k G R L,k B F S,k F F F,k B Q B,k G Q G,k K A I,k E A A,k B M Q,k K A J,k B F D,k D T J,k B F A,k F S Q,k D G F,k G O T,k G O I,k D I D,k D B G,k I I L,k I I R,k J A G,k F R J,k E J I]), ([N A K M,P F G L,N D F G,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T B,k J T J,k K A F,k B B R,k D S F,k A A F,k A Q M,k D G J,k G T R,k A A L,k A E L,k I A I,k A E Q,k B B Q,k B A J,k A Q L,k B J A,k D B S,k D D K,k A O K,k F K M,k I A D,k D B I,k G Q B,k G Q F,k G R B,k A D E,k F F M,k G O L,k G O O,k K A G,k A D F,k I A L,k I E D,k E F E,k K A K,k E F M,k E F O,k B Q S,k D I O,k F F F,k A B O,k I Q L,k I R D,k E K R,k G Q E,k I G D,k A I G,k D J F]),
  ([P I M Q,P M O R,P R S T,N D F G,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T B,k K A L,k D S F,k A A F,k A Q M,k B S B,k G T R,k A A L,k A E L,k B F K,k I M T,k J O J,k B A J,k A Q L,k B J A,k D B S,k B F F,k A M B,k E F K,k A O K,k I A D,k D B I,k G Q B,k D A D,k G O L,k G O O,k I Q K,k A D L,k I A L,k I E D,k E L J,k E S D,k E L M,k E F M,k I G D,k G E G,k J T E,k E M G,k K A K,k D J F,k A I E]), ([N D G I,N D F I,P F G L,P R S T,N A J K,N D F G,P D G K,N I O Q],[k A A B,k A A G,k A A K,k A A O,k A A Q,k D I O,k G T R,k A E L,k B S Q,k D B S,k F I L,k G Q F,k J T S])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P M O R,P F G L,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T B,k K A L,k K A M,k D S F,k A A F,k A Q M,k G T R,k A A L,k A E L,k E E J,k B A J,k A Q L,k B J A,k D B S,k I A D,k J I E,k D B I,k G Q B,k B Q E,k G O L,k G O O,k I A L,k I E D,k E L M,k G R L,k I O K,k E F M,k A D A,k I A A,k E M G,k A D B,k A J J,k B F A,k A B M,k F I S,k E K T,k D D S,k J T I,k A K L,k G Q Q,k D J F,k A I I,k K A O,k K A I,k K A K,k J T S]), ([P G I M,N I R S,P A B D,N A J K,N M R S,P O R S,P D G I,P R S T,N D F I,P I L R,N E J O,N E J T,P J K O,P D G M],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k F F R,k A I F,k F I J,k A Q M,k A A L,k F T F,k A Q L,k B I M,k G M F,k G R M,k D B I,k E M F,k G G R,k F L K,k D G L,k F I I,k K A D,k B S J]),
  ([N I M Q,P A B D,N F O R,P O R S,P R S T,N E J K,N M R S,N A J K,P D G I,N D F I,P I L R,P J K O,P D G M,P E M R],[k A A B,k A A J,k A A K,k A A Q,k J O Q,k D G E,k F F R,k D E D,k A Q M,k A E Q,k E G I,k E G L,k A Q L,k D D S,k G T Q,k D B I,k A L M,k G T F,k K A R,k D T M,k J S B,k G M E,k I F M,k E M F,k F K R,k F L I,k G D J,k K A A]), ([N A J K,P D G I,P R S T,N D F I,P F G L,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k J T B,k K A K,k K A L,k K A Q,k B B R,k D S F,k A A F,k A Q M,k G T R,k A A L,k I A I,k J T S,k B B Q,k B A J,k B K B,k E F E,k A Q L,k B I R,k E M I,k F L O,k A A T,k E I D,k F I J,k D F S,k A O K,k F F R,k D B I,k B K M,k A M B,k D E J,k F I O,k B K L,k D E D,k A K A,k A M G,k D T I,k E G I,k F D J,k E G Q,k A J Q,k I G S,k D E S,k A Q S,k B T A,k K A S,k I G L,k I O I,k B T O,k G G O]),
  ([P A J K,N D F I,P R S T,N D F G,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T B,k K A L,k K A Q,k B B R,k A A F,k A Q M,k G T R,k A A L,k A E L,k A E Q,k I A I,k B B Q,k B A J,k B K B,k E F E,k A Q L,k B I R,k E M I,k F L M,k D B S,k A D G,k D D K,k D F S,k I A D,k E L T,k D B I,k B K M,k E M F,k G Q T,k B G L,k E L B,k E L Q,k F K Q,k G O L,k B K L,k E M D,k D E D,k D S M,k E J M,k D G L,k I D A,k I D B,k D T I,k G Q D,k F S E,k E A A,k E B G,k I Q R,k D D Q,k J R O,k G M D,k B M Q,k E G I]), ([N D F I,P F G L,P R S T,N D F G],[k A A B,k A A G,k A A K,k A A M,k A A Q,k J T B,k K A L,k K A Q,k K B A,k A A F,k A Q M,k D G J,k G T R,k A A L,k A E L,k I A I,k K A T,k B A J,k B K B,k E F E,k A Q L,k E M I,k D B S,k A I D,k B S Q,k J I E,k F F R,k D B I,k B K M,k A D O,k B K L,k J T Q,k D J E,k E G S,k F G J,k I F J,k I F F,k F L I,k E M F]),
  ([P A B D,P F G L,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k J T B,k K A L,k K A Q,k K B B,k D K G,k D M R,k A A F,k A Q M,k G T R,k A A L,k I A I,k E G E,k E G R,k B A J,k B K B,k E F E,k A Q L,k B I R,k E M I,k F L M,k A E R,k J T I,k I A D,k J I D,k D B I,k B K M,k A D G,k B G L,k E L B,k E L Q,k G O E,k G O L,k B K L,k E M F,k E M D,k D E D,k I D B,k D T I,k E G I,k E B G,k G M D,k I Q R,k D D Q]), ([P A J K,P D F I,P B D F,P G L M,P F G L,P O R S,P R S T,P K M O,P J K O],[k A A A,k A A B,k A A K,k A A M,k J O Q,k A D G,k D M R,k I A D,k A A L,k E M F,k E Q D,k E L Q,k F K Q,k I O B,k E J M,k D O B,k F S E,k F M E]),
  ([P F G L,N D F G,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J T B,k K A L,k K A Q,k K B B,k K B D,k D K G,k D M R,k A A F,k A Q M,k A A L,k I A I,k B M Q,k B A J,k B K B,k E F E,k A Q L,k B I R,k E M I,k E Q D,k E Q I,k I A D,k J I E,k D B I,k K B E,k B K M,k I T O,k B Q E,k J T I,k B K L,k F G S,k F I S,k E I O,k A J J,k F M J,k I A A,k J K A,k D I B,k I O B,k B K S,k E J F,k F O T,k F Q D,k G L F,k I E Q,k D B L]), ([P J O R,P J K O,N F I K,N D F G,P R S T,P D F I,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B G O,k J O Q,k K B F,k E M F,k E T M,k F E F,k F F R,k J B K,k B B R,k D M R,k B L T,k A A L,k A M B,k A G G,k B Q J,k B S E,k D A R,k D O F,k B B Q,k B M A,k B I M,k D E D,k A G E,k A B K,k A B R,k E K O,k E G R,k G G K,k J B L,k E O R,k F L F,k I T O,k B O E,k I K D,k D F K,k G F A,k G G M,k G R S,k F F M,k D J F,k B B K,k D F R,k G L E,k G M G,k F L D,k D D K,k F Q L,k G I A,k F G L,k D J K,k F L B,k G R M,k F O B]),
  ([P E J K,N A J K,P A E J],[k A B S,k A B T]), ([N J O R,N E J K,P E F G,N D F G,P M Q R,N F I K],[k A A A,k A A B,k A A G,k A A M,k D S F,k G E J,k A A L,k F B A,k B J A,k I O B,k I O F,k I O D,k D O B,k A S G,k I T T,k A T D,k G F A,k D F K]),
  ([P G M Q,N G I K,P R S T,N I J T,P M Q S,N G K R],[k J O Q,k I L J,k I J R,k I T B]), ([P O R S,P J K M,N F I K,N D F G,P R S T,P D F I,P J O R],[k A A M,k K B G,k A A L,k B G B,k F F M,k J A B,k B L I]),
  ([N J K O,N G M R,P G L O,N Q S T,N M R S,P M Q R,N D F G,N G I K,P E F G,N E J K,P J K M],[k A A A,k A A G,k A A M,k G F R,k B G E,k D S I,k A A L,k D F M,k D S L,k F B D,k A T T,k I L O,k I O L,k B A A,k E F O,k I J J]), ([N K M O,N G M R,P E F G,N D F G,N M R S,N Q S T,P I M R,P G L O,P M Q R,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E B O,k A T E,k D S L,k B B R,k D S F,k A A L,k B E A,k B B Q,k A R S,k F B F,k A T T,k G Q T,k I O L,k I T B,k B A A,k D D K,k E A F,k I J J,k E O B,k E F M,k E F O,k I O R,k I L K,k G F M,k D F M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N A J K,P D F I,N D F G,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k K B F,k B B R,k D M R,k A A F,k A Q M,k G T R,k A A L,k A E L,k A G G,k B Q J,k B S E,k D A R,k D F F,k B B Q,k A Q L,k D T B,k B J A,k A B K,k E K M,k E K O,k F G T,k F I F,k F I T,k A D Q,k A R T,k D B I,k I O O,k K B I,k D E T,k G O L,k E F K,k G E J,k K B J,k G M R,k A Q E,k A M E,k K B K,k D D G,k D F K,k A J G,k G F A,k G G M,k G M T,k F F M,k K B L,k D Q A,k I L M,k E B K,k K B O,k D G R,k G O T,k I O K,k D O B,k G E R,k J A I,k F I S,k G R B,k E J I,k I B B,k F R L,k E F M,k A F O,k F F F,k D E R,k D I D,k D J Q,k F R Q,k G R G,k F J L,k F M T,k F I Q]), ([N E J K,P D F I,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k K B F,k K B Q,k B B R,k D M R,k A A F,k G T R,k A A L,k A E L,k A M T,k B Q J,k B S E,k D A R,k D F F,k A D D,k B B Q,k D T B,k D B D,k E K M,k E K O,k F G T,k G E J,k A R T,k I O O,k D B T,k D E T,k E F K,k G Q I,k G M R,k A S A,k K B K,k J S B,k D F K,k G F A,k G M T,k E I R,k E L Q,k E L R,k F M E,k D S M,k D Q A,k K B M,k K B J,k K B O,k K B G,k E L K,k E F E]),
  ([P J O R,P I M O,P A D F,P D F I,P E J K,P B E J,P A D E,P E I O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A E D,k J O Q,k D M R,k A A F,k A M B,k A E B,k F G T,k B G O,k I M S,k I M T,k A B G,k D Q E,k B L E,k E F E,k E J J,k E J F,k J A M,k F Q Q,k E I L,k D D S,k F G L,k F Q M]), ([P A B E,P O R S,P R S T,P B E J,P E J O,P E J K],[k A A K,k F L L,k E I K,k E M J,k D Q F]),
  ([N M R S,P D F I,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O Q,k K B F,k K B Q,k K B R,k B B R,k D M R,k D S F,k A A F,k G T R,k A A L,k A G G,k B Q J,k B S E,k D A R,k D F F,k D F G,k D F I,k A M A,k A M B,k B B Q,k B J A,k G R J,k A B K,k E K L,k E K O,k F G T,k F I F,k A D Q,k F L T,k E S F,k G M O,k D Q G,k D Q I,k I M T,k A R T,k A M K,k I A B,k E D R,k A B F,k A S T,k B J Q,k D E T,k G K S,k D T M,k I J F,k A M D,k E J L,k I T G,k E L E,k A O E,k A T D,k E F M,k F R S,k D I B,k I K E,k D F K,k I K G,k A R I,k I I E,k D F M,k B B K,k G G D,k D F R,k I T S,k D J Q,k I M S,k E F E,k I Q D,k G L E,k K B S,k G L T,k K B T,k B O Q,k F G L,k G I J,k F R T]), ([N A B E,P I M O,N B K O,N I M Q,P F L Q,P A D F,P D F I,N B E F],[k F G L,k B O Q,k F Q T,k G I J]),
  ([P O R S,P D F I,P R S T,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O Q,k A F T,k K B F,k K B Q,k K B R,k K D A,k D M R,k D S F,k B L T,k A A L,k A G G,k B Q J,k B S E,k D A R,k D F G,k A M B,k B M A,k E L R,k E M I,k F E S,k J D K,k A G E,k E K O,k F G T,k F L T,k E S F,k I M T,k A Q Q,k D Q B,k I A B,k F K J,k D F A,k J K O,k I T L,k A B F,k F G I,k A O E,k D Q E,k I J T,k D O Q,k D Q K,k E J J,k D G S,k F R A,k K D B,k E I L,k I L R,k J A L,k D F R,k G L M]), ([P D F I,N D F G,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O Q,k K B F,k K B Q,k K B R,k K D A,k K D D,k D M R,k A A F,k A A L,k B Q J,k B S E,k D A R,k D F F,k A M B,k E F E,k E L R,k E M I,k A B K,k E K O,k F G T,k F L T,k D Q G,k I M T,k I M S,k I A B,k I T L,k A B F,k A T B,k D T J,k I J F,k E J L,k D T R,k E F M,k I K A,k I O A,k I T S,k D F M,k G F M,k G G D,k F K I,k F K F,k D E A,k F G L,k F S A]),
  ([P E J K,N D G L,P R S T,P B D F,N D F I,P G L O,N G J K],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O Q,k A G B,k A A L,k A M B,k K B B,k B J A,k G R J,k I M T,k A M T,k B G S,k D Q B,k I A B,k D G E,k D B D,k I J I,k D I L,k I E T,k E F M,k D T M,k I O A,k J D K,k D G F,k J K O,k G O I,k I A G,k I A J,k D T R,k D T K,k F G I]), ([N D F G,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k J O Q,k K B F,k K D E,k B B R,k D S F,k A A F,k G T R,k A A L,k A E L,k A G G,k A M T,k B S E,k D A R,k D F F,k A E Q,k B B Q,k B J A,k A G E,k D B D,k F B A,k F B D,k A R T,k D D K,k D F S,k D B T,k D E T,k G Q T,k G R B,k G O E,k G Q I,k A O E,k K D F,k G E J,k A S A,k D S L,k I J D,k I J R,k J S B,k E F M,k D D G,k D F K,k A G M,k D G D,k D G E,k A J G,k G F A,k I O R,k I O F,k B G E,k D I D,k A M E,k G O T,k G G O,k E F E,k D S R,k F F R]),
  ([N A B E,N B J O,P G L R,N I O R,N I O Q,P R S T,P F L M,N E I M,P I K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k K D G,k B O S,k B B R,k D S F,k F S F,k F Q L,k B B Q,k E Q B,k A I S,k D D K,k A D I,k E M K,k F O T,k B O O,k B O Q,k G L G,k G G J,k G I O,k D D E,k D R S,k I K B]), ([P B E I,N G I O,N I O R,N D E G,N B D F,P G L R,P E F G,N I O Q,P A B E,N A J O,N A J K],[k A A A,k A A B,k A A J,k A A M,k F L A,k D K G,k D E A,k G I M,k G L G,k E G E,k D M Q,k D D E,k B M S,k G L I,k I K B,k G A I,k D R S]),
  ([P I M Q,N M R S,P R S T,P O R S,P F L M,P I K O,P G L R,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k J O Q,k K D G,k B B R,k D S F,k B F K,k G R I,k A G B,k F S F,k B B Q,k E Q B,k F A E,k F A J,k F S G,k B F J,k A G A,k A I S,k I O F,k I T O,k E M K,k E M F,k E T M,k F A R,k B F R,k A E M,k A D G,k G A G,k K D I,k I K D,k A A S,k K D J,k B T S,k E K A,k F S S,k F S T,k D M J,k B M S,k E G L,k E I D,k F K R,k G T Q,k B T A,k G D G]), ([P A B D,N E K M,P O R S,P R S T,N M R S,N G M Q,P I M R,P E I M,P E K O],[k A A A,k A A B,k A A G,k A A J,k K D G,k D S F,k E G M,k A G B,k F S G,k F T B,k A G A,k E G I,k E G L,k D M J,k E I D,k G M E,k G T Q,k B T A,k E M F,k G D G,k F K R]),
  ([N B E I,N M R S,P F L M,P O R S,P R S T,N E J K,P I K O,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k J O Q,k K D G,k F F B,k D A B,k B B R,k A A L,k F A K,k F L S,k F S F,k B B Q,k B I M,k A I S,k B T S,k B D Q,k A K L,k A L G,k G Q T,k F A L,k G Q R,k A L F,k D S M,k D T M,k G R M,k K D L,k B M S,k F T E,k F Q B,k E T M,k I T T,k G F D,k A F A,k A F B]), ([P E I M,P B E I,P O R S,P R S T,N E J K,P I M R,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k J O Q,k K D G,k E I J,k F S D,k E S O,k F Q M,k D S F,k A A F,k A A L,k E J M,k E T M,k E Q B,k F A E,k D R E,k A B I,k A D I,k I O B,k B Q B,k B O O,k B O Q,k G E J,k G F D,k D S M,k E T B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N A B E,N E I K,P R S T,P F L M,P O R S,P G L R,N E I M,P I K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k K D G,k D S F,k B L T,k A A L,k E Q B,k F A E,k F A J,k B M A,k A D I,k I T O,k B O Q,k B F T,k G E S,k K D I,k I O B,k E T M]), ([N E F L,P D F L],[k A A Q,k A F A,k A F B]),
  ([N M R S,P J K O,P O R S,P R S T,N E J K,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B L I,k F F R,k J O Q,k K D G,k F F E,k D K G,k D S F,k A A F,k A A L,k F A L,k F S F,k B L E,k E Q B,k F A E,k F A J,k B K E,k D R F,k D T M,k A I S,k B J J,k I T O,k B K L,k E M K,k B F T,k A E M,k G E J,k G E L,k D S Q,k D M F,k K D K,k K D M,k K D O,k D D S,k E G E,k E M R,k B M S,k K D Q,k K D R,k G E S,k I O B,k A M E,k E M F,k G G K,k A D G,k K D J]), ([P J K O,P I M O,P R S T,P O R S,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k J O Q,k K D G,k F F E,k F F R,k K D S,k B B R,k D A D,k D E D,k D K G,k D S F,k A A F,k A A L,k B L E,k B B Q,k A D L,k E Q B,k D L Q,k D R F,k E T S,k F F M,k J D K,k B J J,k F O K,k G F D,k E R Q,k A F A,k F S K,k B M S,k D S Q,k E G E,k E G L,k D D K,k G T A]),
  ([P I M O,P O R S,P R S T,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k F F E,k J O Q,k K D G,k K D T,k D S F,k A A L,k B L A,k F S F,k I A G,k F A J,k B I R,k A I S,k I T O,k B G E,k E M K,k I K D,k A E M,k D D G,k G F A,k G F T,k D M G]), ([P O R S,N E J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D G,k K E A,k B B R,k D S F,k G T R,k A A L,k F S F,k B B Q,k F A J,k A I S,k A R T,k I T O,k E M K,k B F E,k A E M,k D B T,k B E D,k G E J,k G Q I,k B E E,k A S A,k D S L,k D T K,k F G I]),
  ([N E F L,N G M O,N E J K,P R S T,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K D R,k J O D,k J O Q,k K D G,k K E B,k B B R,k D E D,k D K G,k D S F,k A A L,k B Q G,k A G B,k A G F,k F S F,k B B Q,k E Q B,k B J A,k A G A,k A J E,k D A R,k A I S,k A D I,k B M S,k G E J,k E J O,k B O Q,k E G E,k E G L,k E I D,k D D D,k E I G,k D D K,k G Q T,k G R B,k D S L,k I J D,k E F M,k E F O,k E M G,k G R Q,k J B T,k F K A,k F D R,k G T L,k G A E,k I J S,k D M M,k B T B,k B T R,k G D A,k G L L,k F I J,k E M D]), ([N D F L,P M O Q,N G I K,P E F L,N E J Q,N E J K,N B D F,N A D F],[k A A A,k A A B,k A A J,k A A M,k A A O,k B M S,k B S M,k B S O,k B B R,k D K G,k A A L,k G F D,k G K F,k B B Q,k E G E,k E F M,k D D K,k F F F,k G Q T,k D S L]),
  ([P J K M,P E I K,N F G L,N G I K,N I M O,P R S T,P D F L,N F I M,P K M O,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A K F,k J O Q,k K D G,k D O O,k D O R,k D S F,k A A F,k A A L,k A K G,k E L Q,k E T B,k G R M,k F F F,k J A G,k J B R,k E Q B,k D M A,k F F M,k E M K,k B Q B,k F M D,k D S B,k E F M,k G R B,k D Q A,k E J I,k D D R,k I J D,k G R I,k B R O,k D D D,k G Q L,k D R J,k F T E,k F I J,k B O A,k F G K,k G B J,k F R L]), ([P E I K,P K M O,P R S T,N E J K,N I M O,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k J O Q,k K D G,k K E B,k B D Q,k D S F,k A A F,k A A L,k G R M,k F S F,k B D A,k E K K,k E Q B,k F A F,k B J A,k A L R,k A I S,k E D S,k E D T,k G R B,k E M K,k A M E,k A M F,k A E M,k G E J,k G E L,k G F G,k G G K,k D M A,k D T J,k J S B,k A T A,k A Q J,k K E D,k A Q I,k K E E,k K E F,k G F D,k G F E,k A R B,k D D D,k D R Q,k I J D,k I J M,k D R M,k F D R,k J B T]),
  ([N I K M,N I M O,N E J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B D O,k J O D,k J O Q,k K D G,k K E B,k B B R,k D K G,k D M R,k D S F,k A A F,k G T R,k A A L,k B D A,k F S F,k B B Q,k A M O,k E Q B,k F A G,k F A J,k D T B,k B J A,k E D S,k A I S,k A R T,k I O O,k A M E,k E M K,k A E M,k D B T,k G E J,k G E L,k G G K,k G M Q,k G Q K,k A S D,k D S L,k D S M,k D M A,k A T A,k D T J,k K E G,k K E D,k D D K,k G E R,k G E T,k G E S,k G F J,k E G E,k B R R,k A F K,k D D D,k D D E,k A R E,k D R Q,k B O A,k F I A,k A F J,k D R T,k I J M,k B O E,k I L A,k I T B,k E J I,k I L G,k J B T,k F R K,k D S D,k G B E]), ([N E G L,N F L O,N Q S T,N K R S,N G K R,N K M Q,N D E G],[k A A M,k D D D,k D D E,k A A L,k I L G,k B A A,k D R T,k I J J,k A R G]),
  ([N I M O,N E J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k K D G,k K E B,k K E I,k B B R,k D A D,k D K G,k D K T,k D S F,k A Q M,k G T R,k A A L,k F S F,k E E G,k B B Q,k A D L,k E Q B,k F A D,k F A G,k F A J,k A Q L,k B E E,k B J A,k G Q T,k A I S,k A R T,k B B S,k I O K,k I O L,k D B I,k B E D,k I T B,k B T S,k D D K,k E M K,k E R O,k G O O,k A D J,k E G E,k E O B,k A E M,k D B T,k A I Q,k F S O,k D R D,k E R K,k B M S,k B O A,k G Q I,k A I O,k K D R,k D L R,k B O K,k G F O,k G M R,k K E J,k G F Q,k B R O,k D M B,k F I A,k J B S,k D S D,k G B G,k G B L,k I Q F,k F R O,k E J I]), ([N G L O,P E G L,N D K L,N E I M,P R S T,P J K M,P I L O,N M R S,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J O Q,k K D G,k A J E,k A O M,k B R O,k D M B,k D M D,k D K G,k D S F,k A A F,k A A L,k A O L,k E K K,k E L F,k E Q B,k F I A,k D M A,k B Q Q,k I O Q,k I Q I,k E I R,k G Q L,k D S B,k E J I,k D R J,k F S T,k E G E,k F M D,k B O A,k B O K,k G E S,k F R O,k I O L,k G B L]),
  ([P E G L,N E J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D G,k K E B,k K E K,k A L Q,k D A D,k D S F,k A A F,k A Q M,k G T R,k A A L,k A D L,k F A E,k F A F,k F A G,k F A J,k B E M,k D L I,k E F E,k A Q L,k A K K,k B D I,k E D T,k B F G,k G R G,k D B I,k E M K,k E R T,k A M F,k I T L,k G O L,k A E M,k A I R,k G E L,k A I O,k D M A,k A K R,k G F E,k G Q Q,k K E L,k G K M,k E F M,k I O R,k D M G,k D Q Q,k F S S,k E S T,k I O K,k F M D,k G E R]), ([P D E I,P E I K,P J K R,P R S T,N G I K],[k A A J,k E M T,k F M D,k D T A,k E T I])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P E I K,P M O R,P R S T,N G I K,P I M O,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J O D,k J O Q,k K D G,k A K F,k I M S,k D S F,k A A F,k G T R,k A A L,k G R G,k A K G,k K E O,k E Q B,k F A G,k F S G,k D T B,k B J A,k E M K,k F S S,k I O O,k G R B,k A E M,k E F K,k I J D,k G M O,k E F M,k I O R,k D M G,k D R E,k G Q Q,k I J Q,k F S T,k D D G,k A L J,k B M S,k I K T,k E G L,k G T F]), ([N M O Q,P M O R,N I J R,N E I K,P E F L],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A F,k A Q M,k A A L,k D R E,k A Q L,k G E S,k A J T,k I O K,k G O L,k D Q Q]),
  ([N E J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O D,k J O Q,k K D G,k K E B,k K E K,k K E M,k B B R,k D K G,k D S F,k A A F,k G T R,k A A L,k F S F,k B B Q,k E Q B,k F A G,k F A J,k E F E,k D T B,k B J A,k A I S,k A R T,k B F G,k I O O,k E M K,k B F J,k E F K,k A E M,k A F K,k B Q I,k D B T,k D D D,k G E J,k A F J,k G Q K,k K E Q,k D D K,k E G E,k E K B,k F G S,k B M S,k B O A,k B O E,k A F A,k K E R,k B F B,k B L F,k I O R,k I Q K,k I T I,k D S B,k E F M,k E J I,k G B E,k G J M,k I J D,k F R K,k D R R,k B E K,k I L F,k I T B]), ([P G L O,P D E I,N I M O,P E F L,P M O Q,P K M O,N O R S,N J K R,N I M Q,N G I M,N G I O],[k A A A,k A A J,k A A M,k I J F,k A S M,k E F M,k I M Q,k E T O,k D R Q,k F O I,k G F O]),
  ([P O Q R,P G O R,P R S T,P L O Q,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B M,k J O D,k K D G,k K E S,k D S F,k A A F,k G T R,k A A L,k F S F,k A M B,k F S G,k D T B,k G R J,k A I S,k I E R,k I F E,k I O A,k E O K,k I M O,k D Q B,k E M K,k A T I,k D S D,k E T O,k A T G,k J D Q,k F O J,k D D I,k J A L,k G L O]), ([N E I M,P F O Q,N D E G,N I M Q,P D F O,P G O Q],[k A A Q,k G I K,k A F E,k A F F]),
  ([P D E I,P M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k K D G,k K E S,k D J J,k D K G,k D S F,k A A F,k G T R,k A A L,k A E S,k B L A,k A M B,k A F L,k E G E,k E Q B,k D T B,k G R J,k A I S,k I M S,k I M T,k E O F,k B M S,k B O A,k E O A,k D Q B,k I A B,k E M K,k I A G,k K D R,k F G I,k A E M,k K E T,k E B D,k I M Q,k D K Q,k G F K,k D M M,k K F A,k B B O,k D S B,k K F B,k E O B,k F O I,k D T M,k E T S]), ([P M R S,P E I Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K D G,k K E S,k D S F,k A A L,k F S G,k E T S,k E O G,k E O K,k F O J,k I B J,k J A L,k D T T,k G L S]),
  ([P F O Q,N G L O,P R S T,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J O D,k J O Q,k K D G,k K E S,k D S F,k A A F,k G T R,k A A L,k A M B,k E Q B,k F S G,k D T B,k G R J,k I M T,k E G G,k E O G,k F M B,k I M O,k D Q D,k I A B,k B O A,k I B J,k E S E,k G A K,k G B J,k E A A,k K F E,k G R R,k D T M,k E A R,k G A A,k B R O,k F G K,k F I A,k F R L,k E J I]), ([P L O Q,P M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J O Q,k K D G,k K E S,k K F D,k B B R,k D S F,k A A F,k A A L,k B L A,k A G B,k A M B,k F S G,k E D M,k G R J,k A G A,k I M T,k E O L,k D Q B,k I A B,k A F G,k F G I,k I J F,k A E M,k K F F,k D S B,k I T R,k K F A,k G G B,k D M M]),
  ([P M O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J O Q,k K D G,k K E S,k K F G,k D S F,k G T R,k A A L,k B L A,k A M B,k E F M,k E Q B,k F S G,k D T D,k G R J,k I T S,k E G G,k I M Q,k D Q B,k B M S,k E T O,k F G I,k K D R,k F O J,k D R Q,k G G F]), ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D G,k K E S,k K F I,k D S F,k A A F,k A A L,k F S F,k A M B,k E Q B,k F A F,k F S G,k E A J,k G R J,k A I S,k E D T,k E G G,k E O F,k E O J,k E O K,k I A B,k I A D,k E M K,k B M S,k D Q F,k I A G,k D T J,k K D R,k I M S,k I R Q,k E F E,k J D T,k F A A,k I Q D,k J A M,k D M F,k F Q R,k B I B,k G M B,k G J I,k D D E,k D R S,k I K B]),
  ([N J K R,N M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k K F J,k D S K,k A A F,k I E R,k E F S,k A A L,k D S E,k E B T,k E F R,k D R E,k E A J,k B G L,k A T I,k I F B,k I M R,k I F A,k I A B,k I A D,k D B L,k A S R,k E F L,k D T J,k G F D,k B R Q,k D F G,k F I A,k F I G,k E Q B,k F S G,k K B I,k E G G,k E O F,k E O J,k A B F,k B O B,k F G K,k D Q E,k I Q A,k E J J,k G E E,k F Q S]), ([P D F G,N B J O,P I M O,P M R S,N A B D,P D E J,N F G L,P J K M,N G I K,N G I M,N D E I,P F L M,N F L Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K F J,k D S F,k F Q A,k D R S,k A A L,k F S F,k D S E,k E G A,k E K K,k E Q B,k F A I,k B J G,k G G Q,k B Q R,k B O B,k I R K,k B J F,k F S T,k G B S,k D S M,k G R I,k G R M,k D O T,k F T E,k J B D,k E O T,k E O R,k A L I,k G S L,k I J O,k G E E,k B R Q,k F Q I,k F G K]),
  ([N F G L,N A B D,P I M O,N G I M,P F L M,P O R S,P E F L,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K F J,k A J F,k G F D,k D E D,k D S F,k A A L,k G O Q,k E E O,k E F R,k E G A,k G E J,k E L A,k F B E,k E F L,k F B J,k G O S,k B J G,k E T D,k I R K,k B J F,k B Q B,k D S M,k G E S,k I T T,k F M D,k E J F,k K F L,k A G G,k B Q J,k D F G,k D I A,k A B J,k A S R,k I J O,k I S B,k G S J,k E K J]), ([P E I K,N B J O,P O R T,P D E J,P E F M,P M R S,P J K O,P B D F,N D F M,P G L M,N A B D,N G L Q,N B E F,N A E F,N E J O,P I M O,N G I M,N B J K,P B D L,P D L M,P F G L,N A J K],[k A A B,k A A K,k A A M,k A A O,k K F J,k A L S,k J I E,k A Q M,k A A L,k E B T,k E G A,k D A D,k B O O,k B R G,k A Q L,k F D Q,k F I Q,k B R K,k I A A,k F O A,k F D D,k F M E,k G R I,k D G E,k D I L,k G G Q,k F G Q,k F L R,k B R A,k B O I,k F T L,k G D S,k F Q F,k G S E,k I F K,k E I M,k J B G])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N A B D,P E F L,P F L M,P E F M,P J K O,P G L M,P I M O,N G I M,P D L M,P O R S,N M O R,N F J O,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K F J,k G E Q,k G F D,k K F M,k B B R,k D E D,k D K G,k D S F,k A A F,k A A L,k G O Q,k E B T,k E F R,k A J D,k G E L,k B B Q,k E M K,k E F F,k E F L,k G O S,k G Q O,k B Q E,k D B A,k A E M,k E L R,k E T D,k J A F,k I F G,k I F Q,k B M Q,k F J J,k B Q B,k F M L,k E K F,k F M J,k E J F,k B O O,k A I A,k F Q G,k A G T,k B O M,k K F O,k B T S,k G E S,k E I I,k I R K]), ([P F G L,N D G L,N A E F,P A B D,N F J R,P G L M],[k A A M,k K F J,k J I E,k E F R,k F G J,k I G B,k B S S]),
  ([P E F L,P I M O,P G L M,P F L M,N E J K,N G I M,P D L M,P O R S,P K M O,P J M O,N L O Q,P E L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k A K D,k G F D,k B B R,k D E D,k D K G,k D S F,k D K B,k A A L,k G O Q,k D L L,k E F R,k B G B,k F F G,k B B Q,k E F L,k G O S,k B J G,k E L R,k J A F,k A R F,k B J F,k F J J,k E O M,k D B Q,k A J Q,k K F Q,k E G E,k E G K,k F I J,k D D K,k G S B,k G S M,k G S J,k F T E,k F T G,k B Q R,k K F R,k E K K,k A J F,k D F G,k G E J,k I J O]), ([N F G L,P I M O,P O R S,P D L M,P I L O,N E F L,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K F J,k K D R,k B B R,k D A D,k D K G,k D S F,k A M T,k A A F,k A A L,k D A R,k D B L,k E B T,k E E O,k E F R,k B B Q,k D B D,k E S F,k F B A,k F B E,k G E J,k G O B,k A I S,k G O J,k B O Q,k I R M,k I R O,k A O Q,k A Q G,k E I G,k B K A,k E F F,k I J O,k I K L,k I O E,k E F L,k A M E,k B J G,k G G K,k G G M,k B J F,k I K B,k I E I,k I S F,k B B L,k E I M,k B B J,k G S I,k G S J,k G R T,k F M S,k D D K,k E G E,k B M S,k B O M,k E Q B,k G D O]),
  ([N E I K,P E G L,P M R S,P G L M],[k A A A,k A A B,k A A J,k A A M,k G E T,k B B R,k D K G,k A A L,k B B Q,k I R K,k D D K,k E M O]), ([P D L Q,N E J S,P G L M,P M R S,N G L Q,N D F M],[k A A M,k A A Q,k A I L,k E B F,k A I M,k G D T,k F S R,k G S E]),
  ([P D G L,N E J S,N A B D,N D F M,P M R S,N B J K,P G L M],[k A A B,k A A M,k A A Q,k K F J,k F M K,k F S R,k E B T,k B O I,k G S E,k G D S]), ([P E F M,P B D G,P O R T,P D E J,N A B D,P M R S,P J K O,P B D F,P G L M,N B J O,P E I K,P B D L,P I M O,N G I M,P D L M,P F G L,P F M O],[k A A B,k A A J,k A A K,k A A M,k A A O,k K F J,k A E I,k J I E,k F Q G,k F Q K,k F Q A,k D G J,k I A D,k A A L,k D L L,k E F R,k E G A,k B O O,k E L R,k F D Q,k E Q R,k F I Q,k I A A,k I G B,k F O A,k K F O,k G R I,k F J B,k D I L,k F L R]),
  ([N E J S,N A B D,P O R T,P D E J,P D L M,P M R S,P J K O,P B D F,P G L M,N B J O,P E I K,P I M O,N G I M,P F G L,P F M O],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k A E I,k A S I,k F Q G,k A Q M,k D G J,k I A D,k A A L,k D L L,k E F R,k F M D,k K G D,k A Q L,k E L R,k F D Q,k E Q R,k B O E,k D B I,k I A A,k I G B,k B R A,k K G B,k B O M,k K G E,k F M R,k F I O,k F M G,k D B D,k I G J,k D D Q,k D I J,k F M M,k F G M]), ([N A B D,P F L Q,P G L M,P J K O,P K M O,P D E J,P D L M,P I M O,N G I M,P F G L,P O R S,N D E G,N D F L],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k A O O,k J I E,k B M S,k A A F,k A Q M,k D G J,k I A D,k A A L,k D L L,k E B T,k E F R,k B Q E,k A Q L,k F F G,k E Q R,k D B I,k B K B,k E F F,k I F Q,k I G B,k G O L,k E F L,k D D E,k E T D,k J A F,k K G A,k B Q B,k E Q Q,k I F G,k E J F,k K G F,k E K J,k J B B,k J B G,k B K F,k I F K,k F Q F,k D G L,k F T L,k J B D,k D J D,k B K K]),
  ([N G I M,P O R S,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k D T J,k K F K,k B B R,k D K G,k D S F,k A A F,k A Q M,k D K B,k G T R,k A A L,k D L L,k E F R,k A M B,k B B Q,k A R Q,k B E M,k B J T,k D J T,k D L O,k D R E,k E A J,k A Q L,k D E D,k E A D,k B J S,k D B I,k G O L,k D Q Q,k K F S,k B Q G,k D B L,k K D R,k K F T,k A G F,k I A D,k A E L,k B G B,k F F G,k K G G,k B K B,k A A R,k E G E,k E G K,k E F L,k D D K,k G S B,k E L R,k G S M,k F D Q,k I G B,k F I J,k F I O,k I A A,k F T G,k B S S,k K F R,k E I D,k F J B,k D I J,k B T M,k I G J]), ([P A B D,P M R S,P G L M,P D G L,P J K M,P D E J],[k A A J,k A A M,k E G K,k A A L,k E L R,k G S M,k F I J,k F T G]),
  ([P O R S,N M O Q],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k K F K,k K G I,k A A F,k A Q M,k G T R,k A A L,k E B T,k E E O,k E F R,k A M B,k A O D,k I A B,k E A J,k A Q L,k B G K,k D E D,k D B I,k A M D,k G O L,k D L J,k G F G,k A O I,k D Q Q,k B G B,k A E O,k B Q E,k D B A,k A S A,k F F G,k A E M,k D B S,k B K B,k E F F,k I F Q,k G Q G,k E F L,k E L R,k E T D,k J A F,k B Q B,k E K F,k G G T,k I O J,k A S R,k D I J,k F J A,k F S Q,k F T K,k B R A,k A K E,k K G J,k A J Q,k B M Q,k I F G,k E J F,k F Q F,k F Q G,k I F K,k K G D,k J B G,k E K J]), ([P D G L,N J S T,N F I O,N L O Q,P K O S,P M R S,P G L M,P L O R,N A B D,P O Q T,P M O R,P K M O,P J M O,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B I Q,k F T S,k D M R,k G T R,k G R L,k D B F,k B I O,k B G B,k E S T,k D T D,k F T G,k G O D,k J B F,k F M I,k G R E,k E O S,k I O K,k A F J,k G E T,k G Q M,k F M D,k G J K,k G R A,k D M B,k B E F,k D O E,k F S L,k D G F,k B M Q,k F M E]),
  ([N K O Q,N I K O,N E J K,N F K O,P G L Q],[k A A G,k A A Q,k D S Q,k I D I,k G E J,k D A R]), ([N J K O,N J S T,P O Q T,N G I Q,P G O R,N A B D,P F L M,N D J K,P G L O,P K M O],[k A A A,k A A G,k A A K,k A A O,k A A Q,k B G E,k D S I,k I A I,k F T R,k D A R,k B M S,k F B E,k G O A,k E Q B,k I S E,k D F M,k A T G])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N J S T,N A B D,P F L M,P G O R,P K O S,N E J K,N F K O,P O Q T,N D J K,P K M O,P L O R,N L O Q,N F I O,P M R S,P G L M,P M O R,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k B I Q,k K G L,k B B R,k D M R,k D S F,k G T R,k D B F,k E E O,k E E T,k B I O,k D I S,k B B Q,k A I B,k A I S,k G O D,k G Q M,k A R T,k B O J,k E M K,k G Q G,k I O K,k D B T,k D D E,k K G O,k G Q K,k J B F,k B A B,k I D I,k K G M,k D A R,k E R L,k G O A,k F T O,k D F M,k B M S,k E Q B]), ([N F G L,N A B D,P M R S,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k K F K,k K G K,k B B R,k D S F,k A M T,k A A F,k A Q M,k A A L,k D A R,k A M B,k B L J,k B M K,k E B S,k E E M,k E E S,k E F Q,k E F T,k B B Q,k D B D,k B J T,k D J T,k D M A,k D R E,k E F D,k A Q L,k B J G,k E S F,k F A T,k F B E,k G M O,k D A D,k D E D,k G E J,k B M J,k G O A,k A I S,k G O I,k B J S,k D B I,k B I S,k B J F,k E D Q,k I R K,k E A B,k A D L,k D M O,k E M K,k D M B,k G O M,k D S L,k E R S,k G Q M,k I J M,k K G Q,k A F K,k B Q I,k E O R,k G S J,k D D K,k G E R,k G E S,k E K D,k D M G,k A F A,k B O Q,k B B F,k G M M,k B M S,k E I G,k B B J,k E Q B,k F M S,k G R T,k B O L,k G D M]),
  ([N A B D,P M R S,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k K F K,k K G K,k K G R,k D S F,k A A F,k A Q M,k D G J,k G T R,k A A L,k D L L,k E E O,k A M B,k E E M,k E F Q,k E F T,k B J T,k E A J,k A Q L,k F E J,k G E L,k B J S,k I A D,k A O F,k A E O,k D T D,k E T D,k F E L,k A E M,k J R D,k E A F,k B M Q,k D B D,k I O K,k E Q R,k G O I,k G O J,k I A A,k I G A,k F M E,k D I S,k D G F,k F T J,k B F A,k A Q K]), ([P F G L,P M R S,P G L M,N L O Q,P A B D,P D E J,P L O R],[k A A B,k A A J,k A A K,k A A O,k K F J,k E G K,k D K B,k I A D,k D L L,k K G J,k G S B,k D I S,k I G A]),
  ([P M R S,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K F J,k K F K,k K G K,k K G S,k B B R,k D K G,k A A F,k A A L,k A M B,k E F Q,k B B Q,k E G E,k B J T,k E A J,k B J G,k D E D,k D D K,k B J S,k B J F,k E G K,k K G T,k G S J,k D A R,k D M B,k G E J,k I J M]), ([P A B D,P O Q T,N E J K,P G L Q,P I K R,P K O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K F J,k B B R,k D E D,k D K G,k D K B,k D L L,k B B Q,k E G K,k E G E,k G S B,k D D K,k I F R,k G R A,k G S J,k D S Q,k J D E]),
  ([N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K F J,k K F K,k K G K,k K I A,k D S F,k A A F,k E B T,k E E O,k A M B,k E B S,k E E S,k E F L,k D J T,k D L O,k D R E,k E A J,k E F D,k D A D,k G B R,k E Q A,k G O Q,k A J R,k A F A,k D B L,k I F S,k I F T,k D A R,k E S F,k F B E,k G E J,k G O A,k G O B,k B O Q,k I J L,k A O Q,k K I B,k B M S,k E Q B,k D F M,k G D L,k A T G,k I M E,k I S E,k G R T,k E I M]), ([N M R S,N D E G,N A B D,P E F G,P G L M],[k A A A,k A A B,k A A G,k A A M,k A A O,k K F J,k K I D,k D S F,k G M O,k E B O,k E F L,k E G B,k J E M,k G M T,k G Q L,k I K R,k D D D,k A O S,k D F J,k I K Q,k D M L,k E Q B,k D R O,k G Q S,k B M S,k G A D]),
  ([N D F G,N I K M,N F G L],[k A A A,k A A G,k A A M,k A A O,k A A Q,k K F J,k K I D,k D F G,k D A R,k E E O,k E F R,k E G B,k G M O,k F B J,k I K R,k A S R,k D F J,k I M R,k A M B,k G E J,k G F A,k D S L,k F F F]), ([N E J K,P D F Q,P D E J,N A B D,N D E G,P E F G,P G L M,P E F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K F J,k K I D,k K I E,k D S F,k G E J,k A A F,k G T R,k A A L,k G M O,k D S E,k E F R,k E G B,k F B E,k A R L,k D T B,k B J G,k I K R,k I R K,k I R L,k B J F,k D D F,k D S L,k D S O,k A K Q,k E T O,k F F F,k F O K,k G F A,k G F D,k G F E,k B R R,k D R K,k A F J,k B Q I,k D D E,k F I A,k B J I,k B O E,k I J O,k I K E,k I S A,k E J A,k E K J,k F O F,k G S I,k G E B]),
  ([N F G L,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k K I D,k D S F,k A M T,k A A F,k A A L,k D A R,k D S E,k E E O,k E F R,k E G B,k D B D,k D M A,k D O I,k F B E,k F B J,k G R Q,k A I S,k G I D,k E M K,k K I E,k I R K,k K I F,k E Q B,k F S G,k B M S,k B O B,k K D R,k K I G,k A M B,k E O E,k E O J,k I M R,k I O A,k I T S,k D Q B,k A S R,k D T Q,k E T O,k B R Q,k D D E,k F O J,k F G K,k G G G,k F O M,k D M B,k G E D,k J E G,k I O T]), ([P D F G,P E F G,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K F J,k K I D,k K I I,k D S F,k A A F,k G T R,k A A L,k D S E,k E G B,k G E L,k G M S,k J I E,k E Q B,k F S G,k D T B,k A M B,k G R J,k E B I,k B O B,k E O J,k I M O,k I T S,k D Q B,k I O T,k I K K,k E T O,k G E D,k F O J,k F O M,k G G D,k F G K,k B R T]),
  ([P E F G,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K F J,k K I D,k K I I,k K I J,k D M R,k D S F,k A A F,k G T R,k A A L,k E B T,k E F R,k E G B,k G E L,k J I E,k B M Q,k E L A,k F B D,k D T B,k G O B,k A M B,k G R J,k I O R,k B Q L,k I M O,k I M R,k I T S,k D Q B,k I A E,k A B J,k I K K,k E M G,k E T O,k D G B,k D F M,k F L T,k G F M,k G G D,k F K I,k F K F,k D D Q,k F G L,k F O Q]), ([P M R S,N J K M,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k K I D,k K I I,k K I K,k D K I,k D M S,k D S G,k E D I,k A A F,k D G J,k G T R,k D L L,k E B T,k E G B,k I A D,k A E O,k B Q E,k D B A,k B J F,k D T B,k F E J,k D I Q,k A E M,k I E S,k I A E,k I O R,k B M Q,k A M B,k D B D,k E Q R,k D E D,k G F B,k I G Q,k D G D,k I E L,k D B M,k E Q G,k I R L,k E A S,k I S D,k E K J,k G S E,k G S L,k D D R,k F G S,k E J A,k F M K,k F O E,k B O I,k G D S]),
  ([N J K M,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k K I D,k K I I,k K I K,k K I L,k D K I,k D S G,k E D F,k A A F,k D G J,k G T R,k D L L,k E B T,k E G B,k I A D,k A E O,k B Q E,k D B A,k E F L,k J E M,k D T B,k F E J,k B A J,k E A M,k A E M,k I E S,k G R D,k E B B,k J D D,k B M Q,k A M B,k I O Q,k E Q R,k D D O,k I G O,k F G S,k D B K,k E J A,k G F D,k F M J,k D G O]), ([N M R S,P B D F,P J K R,P A D E,P O Q S,N G L O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k K I D,k D K G,k D S F,k E D B,k A A F,k D G J,k G T R,k B M A,k D L L,k E F L,k J E M,k D T B,k E Q R,k F E J,k E B B,k G R D,k I G O,k I O Q,k J B S,k D B K,k D D O,k G O Q,k F G S,k D G O,k E J A,k F M J])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P D E I,N K M O,P M R S,N B J K],[k A A A,k A A B,k A A J,k A A M,k D K G,k F M D,k A A L,k E M O,k D K L,k I R K]), ([P L O Q,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k K I D,k K I I,k K I K,k K I M,k B B R,k D S F,k A A F,k D G J,k G T R,k A A L,k B M O,k D L L,k E B T,k E G B,k A E O,k B Q E,k D A T,k B B Q,k B G L,k G R J,k B M M,k F E J,k F E O,k F F F,k A E M,k D A D,k I O Q,k A S K,k B M Q,k D I I,k E Q R,k I G F,k I G O,k E B R,k D B K,k K I O,k E L R,k E T D,k F J J,k F M J,k F M L,k K I Q,k B Q Q,k D G O,k B O O,k D D K,k F D I,k F D Q,k D O A,k D S L,k F I T,k F M F,k D G A,k B O I,k G E M,k G D R,k B R J,k I G M,k D T Q,k J E A,k J E G,k J B E,k G S D,k E I M]),
  ([N J S T,N D F I,N I M R,P O Q T,N E J M,P E F I,P J K M],[k A A M,k K I D,k A A L,k J B J,k J B E,k G G E,k I S G,k D G F]), ([N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K F J,k K I D,k K I I,k K I K,k K I M,k K I R,k B B R,k D S F,k A Q M,k G T R,k A A L,k B M O,k D L L,k E B T,k E G B,k A E O,k B Q E,k B B Q,k A Q L,k D T D,k B G L,k G R J,k B M M,k F E J,k F F F,k A E M,k D B I,k B G K,k D A D,k E F O,k I O R,k B M Q,k G O L,k A M D,k I A L,k I A M,k D I S,k E B B,k K I O,k D B D,k E T D,k F M K,k K I Q,k B O I,k D D K,k F D Q,k D O A,k F M E,k F M G,k D G D,k G D Q,k B O O,k F B R,k K I S,k E I M,k G S A,k G S M,k I S M,k G G I,k D G F]),
  ([N E J K,N I M R,N J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K F J,k K I D,k K I T,k D L D,k D K I,k A A F,k G T R,k I A B,k E B T,k E F R,k E G B,k A A T,k E G E,k D T B,k D I M,k I J T,k E M G,k D D T,k I A E,k A F G,k F K E,k D B D,k D D E,k A E A,k G F B,k G F E,k I E L,k D M A,k B T L,k G E L]), ([P E J K,N F I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K F J,k K I T,k D M R,k D S F,k A M B,k E B T,k E F R,k E G G,k I E S,k I M R,k F S G,k D G B,k B S I,k E G R]),
  ([N E J K,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K F J,k K I D,k K I T,k D E D,k D K G,k D S F,k A A L,k D L L,k E G B,k E G K,k E G E,k F E J,k G S M,k I O R,k D D R,k G S L,k K J A,k E L R,k F F F,k F I J,k D E G]), ([P E J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k K J B,k A A F,k G T R,k A A L,k D T B,k G R J,k I A E]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F J,k K I D,k K I T,k K J E,k B B R,k D K G,k D M R,k D S F,k A A F,k D K B,k G T R,k A A L,k B M O,k D L L,k E G B,k A A T,k D E D,k K J D,k B B Q,k E G E,k A M O,k D T B,k B M M,k F E J,k E G K,k E E K,k E F L,k J E M,k D D K,k A J A,k I O R,k G S B,k G R D,k G Q T,k G S F,k D D R,k I G G,k D D O,k I K S,k E I J,k D B D,k I O Q,k A E A,k G O G,k E B B,k E F O,k B A G,k I A F,k B T K,k G E J,k D S L,k I J L,k J B T,k G S J])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N Q R S,N K M R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 8 10 13 <;> first | rfl | exact absurd ⟨N K M R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P Q R S] := ⟨P Q R S, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [P E J R] := ⟨P E J R, List.Mem.head _, p11.1⟩
  have he12 : EvalCl fn [P D E F] := ⟨P D E F, List.Mem.head _, p11.2⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.main
