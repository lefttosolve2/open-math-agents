import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (905 original clauses, 104
learned clauses, 4092 unit-propagation hints, max 102 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4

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

private abbrev a (y z : H) : Cid := .k .A y z
private abbrev b (y z : H) : Cid := .k .B y z
private abbrev c (y z : H) : Cid := .k .D y z
private abbrev d (y z : H) : Cid := .k .E y z
private abbrev e (y z : H) : Cid := .k .F y z
private abbrev f (y z : H) : Cid := .k .G y z
private abbrev g (y z : H) : Cid := .k .I y z
private abbrev h (y z : H) : Cid := .k .J y z
private abbrev i (y z : H) : Cid := .k .K y z
private abbrev j (y z : H) : Cid := .k .L y z
private abbrev l (y z : H) : Cid := .k .M y z
private abbrev m (y z : H) : Cid := .k .O y z
private abbrev n (y z : H) : Cid := .k .Q y z
private abbrev o (y z : H) : Cid := .k .R y z
private abbrev q (y z : H) : Cid := .k .S y z
private abbrev w (y z : H) : Cid := .k .T y z
private abbrev a0 : Cid := a A A
private abbrev a1 : Cid := a A K
private abbrev a2 : Cid := a A Q
private abbrev a3 : Cid := a A G
private abbrev a4 : Cid := a A L
private abbrev a5 : Cid := a A R
private abbrev a6 : Cid := a A O
private abbrev a7 : Cid := a A I
private abbrev a8 : Cid := a A D
private abbrev a9 : Cid := a A S
private abbrev b0 : Cid := j M R
private abbrev b1 : Cid := n A R
private abbrev b2 : Cid := a A E
private abbrev b3 : Cid := a A B
private abbrev b4 : Cid := c G M
private abbrev b5 : Cid := n A O
private abbrev b6 : Cid := o O K
private abbrev b7 : Cid := j M T
private abbrev b8 : Cid := f F A
private abbrev b9 : Cid := l S Q
private abbrev c0 : Cid := n B G
private abbrev c1 : Cid := d Q M
private abbrev c2 : Cid := c O S
private abbrev c3 : Cid := q J M
private abbrev c4 : Cid := d Q A
private abbrev c5 : Cid := b M L
private abbrev c6 : Cid := m B B
private abbrev c7 : Cid := c G Q
private abbrev c8 : Cid := c O D
private abbrev c9 : Cid := d A L
private abbrev d0 : Cid := d A D
private abbrev d1 : Cid := b M M
private abbrev d2 : Cid := i T R
private abbrev d3 : Cid := q Q Q
private abbrev d4 : Cid := n B B
private abbrev d5 : Cid := n B I
private abbrev d6 : Cid := c B G
private abbrev d7 : Cid := f F K
private abbrev d8 : Cid := d T D
private abbrev d9 : Cid := b O R
private abbrev e0 : Cid := q Q O
private abbrev e1 : Cid := c F F
private abbrev e2 : Cid := b I J
private abbrev e3 : Cid := n D B
private abbrev e4 : Cid := m L L
private abbrev e5 : Cid := m G L
private abbrev e6 : Cid := d D O
private abbrev e7 : Cid := m F R
private abbrev e8 : Cid := e R Q
private abbrev e9 : Cid := m E R
private abbrev f0 : Cid := o E Q
private abbrev f1 : Cid := j M Q
private abbrev f2 : Cid := f F O
private abbrev f3 : Cid := d S I
private abbrev f4 : Cid := c T O
private abbrev f5 : Cid := m F Q
private abbrev f6 : Cid := e R M
private abbrev f7 : Cid := c J S
private abbrev f8 : Cid := c S E
private abbrev f9 : Cid := n B F
private abbrev g0 : Cid := c F B
private abbrev g1 : Cid := i A S
private abbrev g2 : Cid := j O G
private abbrev g3 : Cid := b O T
private abbrev g4 : Cid := d O S
private abbrev g5 : Cid := j L D
private abbrev g6 : Cid := m F S
private abbrev g7 : Cid := e T M
private abbrev g8 : Cid := f F F
private abbrev g9 : Cid := j Q B
private abbrev h0 : Cid := d A B
private abbrev h1 : Cid := m F L
private abbrev h2 : Cid := i T Q
private abbrev h3 : Cid := b O Q
private abbrev h4 : Cid := l D J
private abbrev h5 : Cid := m G G
private abbrev h6 : Cid := b R E
private abbrev h7 : Cid := c G K
private abbrev h8 : Cid := j O S
private abbrev h9 : Cid := d T O
private abbrev i0 : Cid := i L J
private abbrev i1 : Cid := d S G
private abbrev i2 : Cid := d T F
private abbrev i3 : Cid := f E L
private abbrev i4 : Cid := h B T
private abbrev i5 : Cid := c R A
private abbrev i6 : Cid := c B F
private abbrev i7 : Cid := h R J
private abbrev i8 : Cid := f D E
private abbrev i9 : Cid := e Q O
private abbrev j0 : Cid := l B J
private abbrev j1 : Cid := e R E
private abbrev j2 : Cid := c A G
private abbrev j3 : Cid := d D F
private abbrev j4 : Cid := g F F
private abbrev j5 : Cid := a K K
private abbrev j6 : Cid := d A K
private abbrev j7 : Cid := g T K
private abbrev j8 : Cid := c B D
private abbrev j9 : Cid := d D A
private abbrev l0 : Cid := a L M
private abbrev l1 : Cid := a S O
private abbrev l2 : Cid := e B J
private abbrev l3 : Cid := d A J
private abbrev l4 : Cid := n F E
private abbrev l5 : Cid := b A O
private abbrev l6 : Cid := h L L
private abbrev l7 : Cid := i T M
private abbrev l8 : Cid := g F D
private abbrev l9 : Cid := a G G
private abbrev m0 : Cid := e R F
private abbrev m1 : Cid := l Q F
private abbrev m2 : Cid := c G L
private abbrev m3 : Cid := e G J
private abbrev m4 : Cid := h R G
private abbrev m5 : Cid := e T B
private abbrev m6 : Cid := d T I
private abbrev m7 : Cid := d I F
private abbrev m8 : Cid := d D R
private abbrev m9 : Cid := e R O
private abbrev n0 : Cid := n D R
private abbrev n1 : Cid := i L I
private abbrev n2 : Cid := d B S
private abbrev n3 : Cid := n M I
private abbrev n4 : Cid := n D L
private abbrev n5 : Cid := f F L
private abbrev n6 : Cid := g E L
private abbrev n7 : Cid := d B O
private abbrev n8 : Cid := b L Q
private abbrev n9 : Cid := i K S
private abbrev o0 : Cid := e B O
private abbrev o1 : Cid := w E I
private abbrev o2 : Cid := n K A
private abbrev o3 : Cid := g G R
private abbrev o4 : Cid := b F Q
private abbrev o5 : Cid := j O D
private abbrev o6 : Cid := n F G
private abbrev o7 : Cid := j O B
private abbrev o8 : Cid := e S D
private abbrev o9 : Cid := d F B
private abbrev q0 : Cid := b M I
private abbrev q1 : Cid := a T Q
private abbrev q2 : Cid := i Q M
private abbrev q3 : Cid := i D E
private abbrev q4 : Cid := d O O
private abbrev q5 : Cid := j I T
private abbrev q6 : Cid := d D E
private abbrev q7 : Cid := g F O
private abbrev q8 : Cid := b F O
private abbrev q9 : Cid := b R D
private abbrev t0 : Cid := f F G
private abbrev t1 : Cid := h D B
private abbrev t2 : Cid := b L I
private abbrev t3 : Cid := j Q F
private abbrev t4 : Cid := a O K
private abbrev t5 : Cid := d K J
private abbrev t6 : Cid := c S O
private abbrev t7 : Cid := b J Q
private abbrev t8 : Cid := n E R
private abbrev t9 : Cid := d T M
private abbrev u0 : Cid := g T F
private abbrev u1 : Cid := b L J
private abbrev u2 : Cid := n I K
private abbrev u3 : Cid := f I G
private abbrev u4 : Cid := i B A
private abbrev u5 : Cid := c F I
private abbrev u6 : Cid := d T G
private abbrev u7 : Cid := i D A
private abbrev u8 : Cid := o S L
private abbrev u9 : Cid := f G O
private abbrev v0 : Cid := e R L
private abbrev v1 : Cid := d B T
private abbrev v2 : Cid := d E B
private abbrev v3 : Cid := h O D
private abbrev v4 : Cid := c J D
private abbrev v5 : Cid := d R J
private abbrev v6 : Cid := n D F
private abbrev v7 : Cid := e A T
private abbrev v8 : Cid := a E Q
private abbrev v9 : Cid := b A S
private abbrev w0 : Cid := d L R
private abbrev w1 : Cid := l Q S
private abbrev w2 : Cid := m O K
private abbrev w3 : Cid := h J J
private abbrev w4 : Cid := j R S
private abbrev w5 : Cid := j J S
private abbrev w6 : Cid := d B I
private abbrev w7 : Cid := a L O
private abbrev w8 : Cid := d O T
private abbrev w9 : Cid := f E A
private abbrev x0 : Cid := c E O
private abbrev x1 : Cid := h B I
private abbrev x2 : Cid := h B R
private abbrev x3 : Cid := n K T
private abbrev x4 : Cid := n A L
private abbrev x5 : Cid := a K J
private abbrev x6 : Cid := g J J
private abbrev x7 : Cid := b D Q
private abbrev x8 : Cid := n B R
private abbrev x9 : Cid := d I S
private abbrev y0 : Cid := e R A
private abbrev y1 : Cid := j J R
private abbrev y2 : Cid := d Q Q
private abbrev y3 : Cid := l E A
private abbrev y4 : Cid := e B R
private abbrev y5 : Cid := b R R
private abbrev y6 : Cid := e G A
private abbrev y7 : Cid := c R B
private abbrev y8 : Cid := g J O
private abbrev y9 : Cid := e T E
private abbrev z0 : Cid := h M I
private abbrev z1 : Cid := e A M
private abbrev z2 : Cid := g R J
private abbrev z3 : Cid := c Q K
private abbrev z4 : Cid := h K A
private abbrev z5 : Cid := d T K
private abbrev z6 : Cid := c A S
private abbrev z7 : Cid := q K S
private abbrev z8 : Cid := e Q G
private abbrev z9 : Cid := g G A

private def initClausesA : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [N J K O], [N G I L,N O R S], [N G I L], [N J K M], [P F I M]]

private def spA0 : List (OrigSpec) := [
  .m1F A B D E, .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D G, .m1T A B D G,
  .m3F A B D G, .m1F A B D J, .m2T A B D J, .m3T A B D J, .m1F A B E F, .m1T A B E F, .m3F A B E F, .m1F A B E G,
  .m1T A B E G, .m3F A B E G, .m3F A B E I, .m3F A B E L, .m1F A B F G, .m3F A B F I, .m1T A B G I, .m2F A B G I,
  .m3F A B G I, .m1T A B G J, .m3T A B G J, .m3F A B G L, .m3F A B G M, .m3F A B L O, .m1T A D E F, .m3T A D E F
]
private def spA1 : List (OrigSpec) := [
  .m1T A D E G, .m3F A D E G, .m3T A D E G, .m3T A D E I, .m1F A D E J, .m3T A D E J, .m1F A D F G, .m3F A D F G,
  .m3T A D F G, .m1F A D F I, .m3F A D F I, .m3T A D F J, .m3T A D F M, .m3F A D G J, .m3T A D G J, .m1F A D G L,
  .m1F A E F G, .m3F A E F I, .m3F A E F L, .m2F A E G I, .m1F A E G J, .m3F A E G L, .m3T A E I J, .m3F A E I L,
  .m3F A E L O, .m3F A F G J, .m3T A F G J, .m3T A F I J, .m3F A F I L, .m1T A G I J, .m3T A G I J, .m3F A G I L
]
private def spA2 : List (OrigSpec) := [
  .m3F A G I M, .m3F A G I Q, .m3F A G L O, .m3F A I J M, .m3F A L M O, .m3F A L M Q, .m3F A L O Q, .m1F B D E F,
  .m3F B D E F, .m1F B D E G, .m2F B D E G, .m3F B D E G, .m1F B D E I, .m2F B D E I, .m3F B D E I, .m1F B D E J,
  .m2F B D E J, .m2T B D E J, .m3F B D E J, .m2F B D E L, .m3F B D E L, .m1F B D E M, .m3F B D E Q, .m1F B D F G,
  .m2F B D F G, .m2T B D F G, .m3T B D F G, .m1F B D F I, .m3F B D F I, .m1F B D F J, .m2T B D F J, .m3F B D F J
]
private def spA3 : List (OrigSpec) := [
  .m3T B D F J, .m3T B D F K, .m3T B D F M, .m1F B D G I, .m1T B D G I, .m2F B D G I, .m1T B D G J, .m3T B D G J,
  .m3T B D G K, .m2F B D G L, .m1F B D G M, .m1T B D I J, .m3T B D I J, .m1F B D I L, .m3F B D I L, .m1T B D I M,
  .m3T B D I M, .m2T B D J K, .m1F B D J L, .m1F B D J M, .m3F B D J M, .m2F B E F G, .m3T B E F G, .m2T B E F J,
  .m3F B E F L, .m2F B E G I, .m2T B E G I, .m3F B E G I, .m3T B E G I, .m2T B E G J, .m3F B E G L, .m3T B E I J
]
private def spA4 : List (OrigSpec) := [
  .m1F B E I M, .m1F B E J M, .m3F B E L O, .m2F B F G I, .m3T B F G I, .m3T B F G L, .m3T B F I J, .m3F B F I L,
  .m2T B F I M, .m3T B F I M, .m3F B F I Q, .m2T B G I J, .m3T B G I J, .m3F B G I L, .m2F B G I M, .m3F B G I M,
  .m3T B G I M, .m3F B G I O, .m3F B G I Q, .m3F B G L M, .m2F B G L O, .m3F B G L O, .m1F B G L Q, .m3F B G M O,
  .m2F B I J L, .m3F B I J M, .m1F B I L Q, .m3F B L M O, .m3F B L M Q, .m3F B L O Q, .m3F B M O Q, .m1F D E F G
]
private def spA5 : List (OrigSpec) := [
  .m2F D E F G, .m2T D E F G, .m3F D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m3F D E F I, .m1F D E F J,
  .m1T D E F J, .m2F D E F J, .m2T D E F J, .m3F D E F J, .m2T D E F K, .m3T D E F K, .m3F D E F L, .m1T D E F M,
  .m1F D E G I, .m1T D E G I, .m2F D E G I, .m3F D E G I, .m3T D E G I, .m1F D E G J, .m1T D E G J, .m2T D E G J,
  .m3T D E G J, .m1T D E G K, .m2T D E G K, .m3F D E G L, .m1T D E G M, .m3F D E G M, .m3F D E G Q, .m1T D E I J
]
private def spA6 : List (OrigSpec) := [
  .m2T D E I J, .m3T D E I J, .m1F D E I L, .m2F D E I L, .m3F D E I L, .m3T D E I L, .m1T D E I M, .m2T D E I M,
  .m3T D E I M, .m2F D E I Q, .m1T D E J K, .m2T D E J K, .m3T D E J K, .m1F D E J L, .m3F D E J L, .m1T D E J M,
  .m2T D E J M, .m1F D E K L, .m3T D E L M, .m3T D E L Q, .m3F D E Q R, .m1T D F G I, .m2F D F G I, .m3F D F G I,
  .m3T D F G I, .m1T D F G J, .m2F D F G J, .m2T D F G J, .m3F D F G J, .m3T D F G J, .m1F D F G K, .m2T D F G K
]
private def spA7 : List (OrigSpec) := [
  .m3T D F G K, .m1T D F G M, .m3T D F G M, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m2F D F I L, .m3F D F I L,
  .m1T D F I M, .m2T D F I M, .m3T D F I M, .m2F D F I O, .m1F D F J K, .m1T D F J K, .m2T D F J K, .m3F D F J K,
  .m3T D F J K, .m3F D F J L, .m1F D F J M, .m2F D F J M, .m2T D F J M, .m3F D F J M, .m2T D F L M, .m1T D G I J,
  .m2T D G I J, .m3T D G I J, .m2F D G I L, .m1T D G I M, .m2F D G I M, .m2T D G J K, .m3T D G J K, .m2F D G J L
]
private def spA8 : List (OrigSpec) := [
  .m3F D G J L, .m2F D G J M, .m3F D G J M, .m1F D G J O, .m1T D G L M, .m2F D I J K, .m1F D I J M, .m2F D I J M,
  .m3F D I J M, .m1F D I L Q, .m3F D J K M, .m3T D J M O, .m3F D L M Q, .m3F D L O Q, .m1T E F G I, .m2F E F G I,
  .m3F E F G I, .m3T E F G I, .m1F E F G J, .m1T E F G J, .m3F E F G J, .m3T E F G J, .m1T E F G L, .m2F E F G L,
  .m3F E F G L, .m1F E F G M, .m2F E F G Q, .m3F E F G Q, .m1T E F I J, .m3T E F I J, .m2F E F I L, .m3F E F I L
]
private def spA9 : List (OrigSpec) := [
  .m1F E F I M, .m1T E F I M, .m2T E F I M, .m3T E F I M, .m1F E F I O, .m2F E F I Q, .m3F E F I Q, .m2T E F J K,
  .m3T E F J K, .m2F E F J L, .m3F E F J L, .m1F E F J M, .m3F E F J M, .m1F E F J Q, .m1F E F K M, .m3F E F K M,
  .m1T E F L M, .m2T E F L M, .m3T E F L M, .m2F E F L Q, .m2T E F L Q, .m2F E F L S, .m2F E F M S, .m2F E F R S,
  .m1F E G I J, .m1T E G I J, .m2T E G I J, .m3T E G I J, .m1F E G I L, .m2F E G I L, .m3F E G I L, .m1F E G I M
]
private def spA10 : List (OrigSpec) := [
  .m1T E G I M, .m2F E G I M, .m3F E G I M, .m2F E G I O, .m3F E G I O, .m1T E G I Q, .m3F E G I Q, .m3T E G I S,
  .m2T E G J K, .m3T E G J K, .m3F E G J L, .m1F E G J M, .m2F E G J M, .m3F E G J Q, .m2F E G K M, .m3F E G K M,
  .m2F E G K O, .m1T E G L M, .m1F E G L O, .m2T E G L O, .m3F E G L O, .m3T E G L O, .m1F E G L Q, .m1T E G M Q,
  .m2F E G M Q, .m3F E G M Q, .m3F E G M S, .m2F E G O Q, .m3F E G O Q, .m3F E G Q S, .m3T E G Q S, .m2F E I J K
]
private def spA11 : List (OrigSpec) := [
  .m3F E I J K, .m2F E I J L, .m1T E I J M, .m2T E I J M, .m3F E I J M, .m2F E I J Q, .m2F E I K L, .m3F E I K M,
  .m1F E I L M, .m2F E I L M, .m2T E I L M, .m3F E I L M, .m2F E I L Q, .m2T E I L Q, .m3F E I L Q, .m3T E I L Q,
  .m2F E I L S, .m3F E I L S, .m2F E I L T, .m3F E I L T, .m2F E I M O, .m2T E I M O, .m3F E I M O, .m2F E I M Q,
  .m3F E I M Q, .m3T E I O Q, .m2F E I Q R, .m3F E I Q R, .m2F E J K M, .m2F E J K O, .m3T E J K Q, .m1F E J L Q
]
private def spA12 : List (OrigSpec) := [
  .m1T E J M O, .m3T E J M O, .m2T E K L M, .m3T E K L M, .m3T E K L O, .m1F E K L Q, .m2F E K L Q, .m3T E K M O,
  .m1F E L M O, .m2T E L M O, .m3F E L M O, .m1F E L M Q, .m3F E L M Q, .m1F E L O Q, .m3F E L O Q, .m3T E L O Q,
  .m2F E L O S, .m3F E L O S, .m2F E L Q S, .m3F E L Q S, .m3T E M O Q, .m1F F G I J, .m1T F G I J, .m2T F G I J,
  .m3T F G I J, .m1F F G I K, .m1T F G I L, .m2F F G I L, .m3F F G I L, .m1T F G I M, .m2F F G I M, .m3F F G I M
]
private def spA13 : List (OrigSpec) := [
  .m1T F G I O, .m1T F G I Q, .m2F F G I Q, .m1F F G J K, .m1T F G J K, .m2F F G J K, .m2T F G J K, .m3F F G J K,
  .m3T F G J K, .m2F F G J L, .m3F F G J L, .m1F F G J M, .m3F F G J M, .m2T F G J Q, .m1F F G K M, .m2F F G K M,
  .m3F F G K M, .m2F F G L M, .m3F F G L M, .m1T F G L O, .m2F F G L Q, .m3F F G L Q, .m1T F G M O, .m2F F I J K,
  .m1T F I J L, .m2F F I J L, .m1F F I J M, .m1T F I J Q, .m2T F I J Q, .m2T F I J R, .m2F F I K L, .m1F F I K M
]
private def spA14 : List (OrigSpec) := [
  .m3F F I K M, .m3T F I K Q, .m2T F I K R, .m1F F I L M, .m2T F I L M, .m3F F I L M, .m2T F I L O, .m3T F I L O,
  .m1T F I L Q, .m2F F I L Q, .m3F F I L Q, .m2F F I L T, .m3F F I L T, .m1T F I M O, .m2T F I M O, .m3T F I M O,
  .m1T F I M Q, .m3T F I M Q, .m1T F I M R, .m3T F I M R, .m2T F I Q R, .m1F F J K M, .m2F F J K M, .m3F F J K M,
  .m2F F J K O, .m3F F J K O, .m2T F J K Q, .m3T F J K Q, .m2T F J K R, .m3T F J K R, .m1T F J L M, .m3T F J L M
]
private def spA15 : List (OrigSpec) := [
  .m2T F J L R, .m1T F J M O, .m2T F J M O, .m3T F J M O, .m3T F J M Q, .m2T F J O Q, .m3T F J O Q, .m3T F J O R,
  .m1T F K L O, .m3T F K L O, .m1T F K M O, .m3T F K M O, .m1T F K O Q, .m3T F K O Q, .m3T F K O R, .m3T F K Q R,
  .m2T F L M Q, .m3F F L O Q, .m2T F L Q R, .m3F F L Q R, .m2F F L Q S, .m2F F L S T, .m3F F M O Q, .m1T G I J L,
  .m1T G I J M, .m3T G I J M, .m1T G I J Q, .m2T G I J Q, .m3T G I J Q, .m1T G I J R, .m2T G I J R, .m2T G I K Q
]
private def spA16 : List (OrigSpec) := [
  .m2T G I K R, .m3T G I K R, .m1F G I L M, .m2F G I L M, .m3F G I L M, .m1F G I L Q, .m2F G I L Q, .m3F G I L Q,
  .m3F G I L R, .m2F G I L S, .m3F G I L S, .m2F G I L T, .m3F G I L T, .m1F G I M O, .m2F G I M O, .m3F G I M O,
  .m1F G I M Q, .m2F G I M Q, .m3F G I M Q, .m1T G I M R, .m3T G I M R, .m2F G I M S, .m2F G I O Q, .m3F G I O Q,
  .m2F G I O S, .m2F G I O T, .m2F G I Q R, .m2T G I Q R, .m2F G I Q S, .m2F G I S T, .m2F G J K M, .m2F G J K O
]
private def spA17 : List (OrigSpec) := [
  .m3F G J K O, .m1F G J K Q, .m2T G J K Q, .m3T G J K Q, .m2T G J K R, .m3T G J K R, .m1F G J L Q, .m2F G J M O,
  .m3T G J M O, .m3T G J M R, .m3T G J M S, .m2T G J O R, .m2T G J O S, .m3T G J O S, .m2T G J Q R, .m3T G J Q R,
  .m3T G J Q S, .m2T G J R S, .m3T G K M O, .m3T G K Q R, .m2F G K Q S, .m2T G L M O, .m3F G L M O, .m1F G L M Q,
  .m3F G L M Q, .m3F G L M R, .m1F G L O Q, .m3F G L O Q, .m2F G L O R, .m2F G L Q R, .m3F G L Q R, .m2F G L Q T
]
private def spA18 : List (OrigSpec) := [
  .m2F G M O Q, .m3F G M O Q, .m2F G M O R, .m3T G M Q S, .m2T G M R S, .m3T G O Q T, .m3T G O R T, .m2F G Q S T,
  .m2T G Q S T, .m3F G Q S T, .m3F I J K L, .m2F I J K M, .m3F I J K M, .m2F I J K O, .m3F I J K O, .m1F I J K Q,
  .m3F I J K Q, .m1F I J K R, .m3F I J K R, .m2F I J L M, .m2F I J L O, .m2F I J M O, .m1F I J M Q, .m2F I J M Q,
  .m3F I J M Q, .m3F I J M R, .m2F I J O Q, .m2F I J Q R, .m3T I J Q R, .m1F I K L Q, .m1F I K M Q, .m2T I K M Q
]
private def spA19 : List (OrigSpec) := [
  .m3T I K M Q, .m2T I K M R, .m2F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m1T I L M Q,
  .m2T I L M Q, .m3F I L M Q, .m2T I L M R, .m3F I L M S, .m1F I L M T, .m3F I L M T, .m1T I L O Q, .m2T I L O Q,
  .m3T I L O Q, .m3T I L O R, .m1T I L O S, .m3T I L O S, .m1T I L O T, .m3T I L O T, .m3T I L Q R, .m1F I L Q T,
  .m1T I L Q T, .m2T I L Q T, .m3F I L Q T, .m3F I L R S, .m3F I L S T, .m1F I M O Q, .m2F I M O Q, .m3F I M O Q
]
private def spA20 : List (OrigSpec) := [
  .m1F I M O R, .m2F I M O R, .m3F I M O R, .m2F I M O S, .m3F I M O S, .m3F I M Q R, .m3F I M S T, .m2T I O Q R,
  .m3T I O Q R, .m3F I Q R S, .m3F I Q S T, .m1F J K L R, .m2F J K M O, .m1F J K M Q, .m2F J K M Q, .m1F J K M R,
  .m1F J K O Q, .m1F J K O R, .m1T J K Q R, .m2F J K Q R, .m3T J K Q R, .m2T J L M O, .m1T J L M Q, .m2T J L Q R,
  .m2F J M O Q, .m3F J M O Q, .m3T J M O Q, .m1F J M O R, .m1T J M O R, .m3F J M O R, .m3T J M O R, .m3T J M O S
]
private def spA21 : List (OrigSpec) := [
  .m3T J M Q R, .m2T J M R S, .m2F J O Q R, .m2T J O Q R, .m3F J O Q R, .m3T J O Q R, .m3T K L M Q, .m1T K L O R,
  .m2T K L Q R, .m3T K L Q R, .m1T K M O Q, .m3T K M O Q, .m1T K M O R, .m3T K M O R, .m1T K M O S, .m3T K M O T,
  .m1T K M Q R, .m2T K M Q R, .m3T K M Q R, .m1T K M Q S, .m2T K M R S, .m2T K M R T, .m1T K O Q R, .m2F K O Q R,
  .m2T K O Q R, .m3T K O Q R, .m3T K O Q T, .m2T K O R S, .m3F K O R S, .m2T K O R T, .m3T K O R T, .m2T K O S T
]
private def spA22 : List (OrigSpec) := [
  .m2F K Q R S, .m3F K Q R S, .m1F L M O Q, .m2F L M O Q, .m3F L M O Q, .m1F L M O R, .m2F L M O R, .m2T L M O R,
  .m3F L M O R, .m2F L M Q R, .m2F L M S T, .m1F L O Q R, .m2F L O Q R, .m2T L O Q R, .m3F L O Q R, .m3T L O Q R,
  .m2F L O Q S, .m3F L O Q T, .m3F L O R S, .m2F L O S T, .m3F L O S T, .m2F L Q R S, .m3F L Q R S, .m3F L Q R T,
  .m2F L Q S T, .m1F M O Q R, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m1F M O Q S, .m1F M O R S, .m2F M O R S
]
private def spA23 : List (OrigSpec) := [
  .m2T M O R S, .m2F M Q R S, .m3F M Q R S, .m2F M Q S T, .m2F M R S T, .m2F O Q R S, .m3F O Q R S, .m1F O Q R T,
  .m2F O Q R T, .m2F O Q S T, .m2T O Q S T, .m3F O Q S T, .m1F O R S T, .m2F O R S T, .m3F O R S T, .m2F Q R S T,
  .m3F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F L, .k5 A B D F M, .k5 A B D F O,
  .k5 A B D G J, .k5 A B D G K, .k5 A B D I J, .k5 A B D J K, .k5 A B E F G, .k5 A B E F J, .k5 A B E F K, .k5 A B E G I
]
private def spA24 : List (OrigSpec) := [
  .k5 A B E G J, .k5 A B E G K, .k5 A B E I J, .k5 A B E J K, .k5 A B E J M, .k5 A B E L M, .k5 A B E M O, .k5 A B F G J,
  .k5 A B F G K, .k5 A B F G M, .k5 A B F I M, .k5 A B F J K, .k5 A B F K R, .k5 A B G I J, .k5 A B G J K, .k5 A B J O R,
  .k5 A D E F G, .k5 A D E F J, .k5 A D E F K, .k5 A D E G J, .k5 A D E G K, .k5 A D E I J, .k5 A D E J K, .k5 A D E L M,
  .k5 A D E L O, .k5 A D E L Q, .k5 A D E M Q, .k5 A D F G J, .k5 A D F G K, .k5 A D F I J, .k5 A D F I M, .k5 A D F J K
]
private def spA25 : List (OrigSpec) := [
  .k5 A D F K Q, .k5 A D F K R, .k5 A D F Q R, .k5 A D G I J, .k5 A D G J K, .k5 A D G L O, .k5 A D J K Q, .k5 A D J K R,
  .k5 A D J K S, .k5 A D J M O, .k5 A D J M Q, .k5 A D J M R, .k5 A D M O R, .k5 A E F G J, .k5 A E F G K, .k5 A E F I J,
  .k5 A E F J K, .k5 A E F K R, .k5 A E F M O, .k5 A E G I J, .k5 A E G I M, .k5 A E G J K, .k5 A E G K R, .k5 A E G L O,
  .k5 A E G L Q, .k5 A E I L O, .k5 A E I M O, .k5 A E J K R, .k5 A E J M O, .k5 A E J O Q, .k5 A F G I J, .k5 A F G J K
]
private def spA26 : List (OrigSpec) := [
  .k5 A F G J M, .k5 A F G L M, .k5 A F I L O, .k5 A F J K R, .k5 A F J Q R, .k5 A F K Q R, .k5 A G I J O, .k5 A G I J Q,
  .k5 A G I J R, .k5 A G I O R, .k5 A G I Q R, .k5 A G J M R, .k5 A G J O Q, .k5 A G J O R, .k5 A G L O Q, .k5 A J K Q R,
  .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G T, .k5 B D F I J, .k5 B D F I M, .k5 B D F J K, .k5 B D F J M,
  .k5 B D F J Q, .k5 B D F K Q, .k5 B D F K R, .k5 B D F L M, .k5 B D F L R, .k5 B D F O Q, .k5 B D G I J, .k5 B D G I M
]
private def spA27 : List (OrigSpec) := [
  .k5 B D G J K, .k5 B D G K Q, .k5 B D G K R, .k5 B D G L M, .k5 B D I J Q, .k5 B D I J R, .k5 B D I K R, .k5 B D I M Q,
  .k5 B D I M R, .k5 B D J K Q, .k5 B D J K R, .k5 B D J K S, .k5 B D J M O, .k5 B D J M Q, .k5 B D J M R, .k5 B D J O R,
  .k5 B D M O R, .k5 B D M O S, .k5 B E F G J, .k5 B E F G K, .k5 B E F G M, .k5 B E F I J, .k5 B E F I M, .k5 B E F J K,
  .k5 B E F L M, .k5 B E G I J, .k5 B E G I M, .k5 B E G K R, .k5 B E G L M, .k5 B E G L Q, .k5 B E G M R, .k5 B E I K R
]
private def spA28 : List (OrigSpec) := [
  .k5 B E I L M, .k5 B E I L O, .k5 B E I M Q, .k5 B E J K R, .k5 B E J L M, .k5 B E J M O, .k5 B E J M Q, .k5 B E J M R,
  .k5 B E J O R, .k5 B E M O S, .k5 B F G I J, .k5 B F G J K, .k5 B F G J M, .k5 B F G K O, .k5 B F G K Q, .k5 B F G K R,
  .k5 B F G L Q, .k5 B F I K Q, .k5 B F I L O, .k5 B F I M O, .k5 B F I M Q, .k5 B F J K R, .k5 B F J M O, .k5 B F J M R,
  .k5 B F J Q R, .k5 B F M O R, .k5 B G I J M, .k5 B G I J O, .k5 B G I J Q, .k5 B G I M O, .k5 B G I M Q, .k5 B G I M R
]
private def spA29 : List (OrigSpec) := [
  .k5 B G I Q R, .k5 B G J K R, .k5 B G J M O, .k5 B G J M Q, .k5 B G J Q R, .k5 B G M O R, .k5 B I L Q R, .k5 B J K Q R,
  .k5 B J K R S, .k5 B J M O R, .k5 B J M O S, .k5 B L M Q R, .k5 D E F G I, .k5 D E F G J, .k5 D E F G K, .k5 D E F G M,
  .k5 D E F I J, .k5 D E F I M, .k5 D E F J K, .k5 D E F J M, .k5 D E F J Q, .k5 D E F J R, .k5 D E F K O, .k5 D E F K R,
  .k5 D E F L M, .k5 D E F L O, .k5 D E F M Q, .k5 D E F Q R, .k5 D E G I J, .k5 D E G I M, .k5 D E G J K, .k5 D E G J Q
]
private def spA30 : List (OrigSpec) := [
  .k5 D E G J R, .k5 D E G K R, .k5 D E G L Q, .k5 D E G M O, .k5 D E G Q R, .k5 D E I J Q, .k5 D E I J R, .k5 D E I K Q,
  .k5 D E I K R, .k5 D E I L M, .k5 D E I L O, .k5 D E I L T, .k5 D E I M O, .k5 D E I M Q, .k5 D E I M R, .k5 D E I O Q,
  .k5 D E I Q R, .k5 D E I Q T, .k5 D E J K Q, .k5 D E J K R, .k5 D E J K S, .k5 D E J K T, .k5 D E J L O, .k5 D E J M O,
  .k5 D E J M Q, .k5 D E J M R, .k5 D E J O Q, .k5 D E J O R, .k5 D E J Q R, .k5 D E K M O, .k5 D E K Q R, .k5 D E L M O
]
private def spA31 : List (OrigSpec) := [
  .k5 D E L M Q, .k5 D E L O Q, .k5 D E L Q R, .k5 D E L Q S, .k5 D E L Q T, .k5 D E M O Q, .k5 D E M O R, .k5 D E M O S,
  .k5 D F G I J, .k5 D F G J K, .k5 D F G J M, .k5 D F G J O, .k5 D F G J Q, .k5 D F G K Q, .k5 D F G K R, .k5 D F G K S,
  .k5 D F G L M, .k5 D F G L O, .k5 D F G L Q, .k5 D F G M Q, .k5 D F G O R, .k5 D F G O S, .k5 D F G Q R, .k5 D F G R S,
  .k5 D F I J Q, .k5 D F I K Q, .k5 D F I K R, .k5 D F I L M, .k5 D F I L O, .k5 D F I L Q, .k5 D F I L T, .k5 D F I M O
]
private def spA32 : List (OrigSpec) := [
  .k5 D F I M Q, .k5 D F I M R, .k5 D F I O Q, .k5 D F I Q R, .k5 D F J K Q, .k5 D F J K R, .k5 D F J K T, .k5 D F J L M,
  .k5 D F J L O, .k5 D F J M O, .k5 D F J M Q, .k5 D F J M R, .k5 D F J O Q, .k5 D F J O R, .k5 D F J O S, .k5 D F J Q R,
  .k5 D F J R S, .k5 D F K M O, .k5 D F K O R, .k5 D F K O T, .k5 D F K Q R, .k5 D F K R S, .k5 D F L O Q, .k5 D F M O R,
  .k5 D F M O S, .k5 D F O R S, .k5 D G I J M, .k5 D G I J O, .k5 D G I J Q, .k5 D G I K R, .k5 D G I M O, .k5 D G I O Q
]
private def spA33 : List (OrigSpec) := [
  .k5 D G I O R, .k5 D G J K Q, .k5 D G J K R, .k5 D G J K T, .k5 D G J M O, .k5 D G J M Q, .k5 D G J M R, .k5 D G J O Q,
  .k5 D G J O R, .k5 D G J O S, .k5 D G J Q R, .k5 D G K M O, .k5 D G K O Q, .k5 D G K O R, .k5 D G K Q R, .k5 D G K R S,
  .k5 D G L O Q, .k5 D G M O Q, .k5 D G M O R, .k5 D G M O S, .k5 D I K R S, .k5 D I L M O, .k5 D I L O Q, .k5 D I M O Q,
  .k5 D I M O S, .k5 D I M Q R, .k5 D J K Q R, .k5 D J K Q S, .k5 D J K R S, .k5 D J K S T, .k5 D J L M O, .k5 D J M O Q
]
private def spA34 : List (OrigSpec) := [
  .k5 D J M O R, .k5 D J M O S, .k5 D J M Q R, .k5 D J M R S, .k5 D J M R T, .k5 D J M S T, .k5 D J O Q R, .k5 D J O R S,
  .k5 D K L M O, .k5 E F G I J, .k5 E F G J K, .k5 E F G L M, .k5 E F G L Q, .k5 E F I K Q, .k5 E F I L M, .k5 E F I L O,
  .k5 E F I L Q, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q, .k5 E F I O R, .k5 E F I Q R, .k5 E F J K Q,
  .k5 E F J K R, .k5 E F J M O, .k5 E F J M R, .k5 E F J O Q, .k5 E F J O R, .k5 E F J Q R, .k5 E F K M O, .k5 E F K O Q
]
private def spA35 : List (OrigSpec) := [
  .k5 E F K O R, .k5 E F K Q R, .k5 E F M O R, .k5 E F M O S, .k5 E F M Q R, .k5 E G I J M, .k5 E G I J O, .k5 E G I J Q,
  .k5 E G I K R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G J K Q,
  .k5 E G J K R, .k5 E G J M O, .k5 E G J M R, .k5 E G L M O, .k5 E G L M Q, .k5 E G L O Q, .k5 E G M O R, .k5 E G M O S,
  .k5 E I J M R, .k5 E I K Q R, .k5 E I L M O, .k5 E I L M Q, .k5 E I L M R, .k5 E I L O Q, .k5 E I L O R, .k5 E I L O T
]
private def spA36 : List (OrigSpec) := [
  .k5 E I L Q R, .k5 E I M O S, .k5 E J K Q R, .k5 E J K R S, .k5 E J K S T, .k5 E J L Q S, .k5 E J M O Q, .k5 E J M O R,
  .k5 E J M O S, .k5 E J M O T, .k5 E J M Q R, .k5 E J M R S, .k5 E J O Q R, .k5 E K L M O, .k5 E K L Q R, .k5 E K M O Q,
  .k5 E K M O R, .k5 E K M O S, .k5 E K M Q R, .k5 E K O Q R, .k5 E K O R S, .k5 E K O R T, .k5 E L M O R, .k5 E L M Q R,
  .k5 E L O Q R, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 F G I J M, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K Q
]
private def spA37 : List (OrigSpec) := [
  .k5 F G I K R, .k5 F G I M O, .k5 F G I M Q, .k5 F G I M R, .k5 F G I O Q, .k5 F G I O R, .k5 F G I Q R, .k5 F G J K Q,
  .k5 F G J K R, .k5 F G J K T, .k5 F G J M O, .k5 F G J M Q, .k5 F G J M R, .k5 F G J O R, .k5 F G J O S, .k5 F G J Q R,
  .k5 F G J R S, .k5 F G K M O, .k5 F G K O Q, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G L M Q, .k5 F G L M R,
  .k5 F G L O R, .k5 F G L Q R, .k5 F G M O Q, .k5 F G M O R, .k5 F G M O S, .k5 F G M Q R, .k5 F G O Q R, .k5 F G O R S
]
private def spA38 : List (OrigSpec) := [
  .k5 F I K Q R, .k5 F I K R S, .k5 F I L M O, .k5 F I L M Q, .k5 F I L M R, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S,
  .k5 F I L O T, .k5 F I L Q R, .k5 F I L Q T, .k5 F I M O Q, .k5 F I M O R, .k5 F I M O S, .k5 F I M Q R, .k5 F I M Q S,
  .k5 F I M Q T, .k5 F I M R S, .k5 F I O Q R, .k5 F I O R S, .k5 F J K Q R, .k5 F J K R S, .k5 F J K R T, .k5 F J K S T,
  .k5 F J L M O, .k5 F J M O Q, .k5 F J M O R, .k5 F J M O S, .k5 F J M O T, .k5 F J M Q R, .k5 F J M R S, .k5 F J M R T
]
private def spA39 : List (OrigSpec) := [
  .k5 F J O Q R, .k5 F J O R S, .k5 F J O R T, .k5 F J Q R T, .k5 F J R S T, .k5 F K L Q R, .k5 F K M O Q, .k5 F K M O R,
  .k5 F K M O S, .k5 F K M O T, .k5 F K M Q R, .k5 F K M R S, .k5 F K O Q R, .k5 F K O R S, .k5 F K O R T, .k5 F K Q R T,
  .k5 F K R S T, .k5 F L M Q R, .k5 F L M Q S, .k5 F M O Q R, .k5 F M O R S, .k5 F M O R T, .k5 F O R S T, .k5 G I J M O,
  .k5 G I J M R, .k5 G I J O R, .k5 G I K Q R, .k5 G I M O R, .k5 G I M O S, .k5 G I M Q R, .k5 G I O Q R, .k5 G I R S T
]
private def spA40 : List (OrigSpec) := [
  .k5 G J K Q R, .k5 G J K R S, .k5 G J K S T, .k5 G J M O Q, .k5 G J M O R, .k5 G J M O S, .k5 G J M Q R, .k5 G J M R S,
  .k5 G J O Q R, .k5 G J Q R T, .k5 G J R S T, .k5 G K M O Q, .k5 G K M O R, .k5 G K M O S, .k5 G K M Q R, .k5 G K O Q R,
  .k5 G K O R S, .k5 G K O R T, .k5 G K R S T, .k5 G L M Q R, .k5 I K R S T, .k5 I L O Q R, .k5 I L O R T, .k5 I L O S T,
  .k5 I L Q S T, .k5 I L R S T, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J L M Q R, .k5 J L M R S, .k5 J L M S T
]
private def spA41 : List (OrigSpec) := [
  .k5 J L Q S T, .k5 J L R S T, .k5 J M O Q R, .k5 J M O R S, .k5 J M O R T, .k5 J M O S T, .k5 J M Q S T, .k5 J M R S T,
  .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M R S, .k5 K L M S T, .k5 K L Q R T,
  .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O R T, .k5 K M O S T,
  .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R T, .k5 K O Q S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D E F G
]
private def spA42 : List (OrigSpec) := [
  .k6 A B D E F I, .k6 A B D E F J, .k6 A B D E F L, .k6 A B D E F M, .k6 A B D E F Q, .k6 A B D E F S, .k6 A B D E F T, .k6 A B D E G L,
  .k6 A B D E G M, .k6 A B D E G O, .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E I Q, .k6 A B D E J L,
  .k6 A B D E J Q, .k6 A B D E K L, .k6 A B D E L M, .k6 A B D E L O, .k6 A B D E L Q, .k6 A B D E L R, .k6 A B D E L S, .k6 A B D E L T,
  .k6 A B D E M O, .k6 A B D E M S, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E R S, .k6 A B D E S T, .k6 A B D F G I
]
private def spA43 : List (OrigSpec) := [
  .k6 A B D F G Q, .k6 A B D F I L, .k6 A B D F I Q, .k6 A B D F J L, .k6 A B D F J S, .k6 A B D F L Q, .k6 A B D F L S, .k6 A B D F L T,
  .k6 A B D G I L, .k6 A B D G J L, .k6 A B D G L Q, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I M O, .k6 A B D L M O,
  .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B E F I L, .k6 A B E F L S, .k6 A B E F S T, .k6 A B E G I L, .k6 A B E G L Q, .k6 A B E G M Q,
  .k6 A B E G M T, .k6 A B E G Q R, .k6 A B E G Q S, .k6 A B E G Q T, .k6 A B E G S T, .k6 A B E I L M, .k6 A B E I L Q, .k6 A B E I L S
]
private def spA44 : List (OrigSpec) := [
  .k6 A B E I L T, .k6 A B E I M O, .k6 A B E I M Q, .k6 A B E I M S, .k6 A B E I Q S, .k6 A B E I S T, .k6 A B E L M O, .k6 A B E L O S,
  .k6 A B E L O T, .k6 A B E L Q R, .k6 A B E L Q S, .k6 A B E L Q T, .k6 A B E L S T, .k6 A B E M Q R, .k6 A B E M S T, .k6 A B E Q R S,
  .k6 A B E Q S T, .k6 A B F G I L, .k6 A B F I L Q, .k6 A B F I L S, .k6 A B F I L T, .k6 A B F M O Q, .k6 A B G I L M, .k6 A B G I L Q,
  .k6 A B G I L S, .k6 A B G I L T, .k6 A B G L M O, .k6 A B G L M Q, .k6 A B G L O Q, .k6 A B G L O S, .k6 A B G L Q S, .k6 A B G L Q T
]
private def spA45 : List (OrigSpec) := [
  .k6 A B G L S T, .k6 A B G M O Q, .k6 A B G M O T, .k6 A B G M S T, .k6 A B G O R S, .k6 A B G Q R S, .k6 A B G Q S T, .k6 A B I O R S,
  .k6 A B L M O Q, .k6 A B L M O S, .k6 A B L M O T, .k6 A B L M R S, .k6 A B L O Q R, .k6 A B L O S T, .k6 A B L Q R S, .k6 A B L Q S T,
  .k6 A B M O R S, .k6 A B M Q R S, .k6 A B O Q R S, .k6 A B Q R S T, .k6 A D E F G Q, .k6 A D E F G T, .k6 A D E F I L, .k6 A D E F Q S,
  .k6 A D E F Q T, .k6 A D E F S T, .k6 A D E G I L, .k6 A D E G L M, .k6 A D E G L O, .k6 A D E G L Q, .k6 A D E G L S, .k6 A D E G L T
]
private def spA46 : List (OrigSpec) := [
  .k6 A D E G M Q, .k6 A D E G M S, .k6 A D E G M T, .k6 A D E G Q R, .k6 A D E G Q S, .k6 A D E G Q T, .k6 A D E G S T, .k6 A D E I L S,
  .k6 A D E I L T, .k6 A D E I M O, .k6 A D E I Q S, .k6 A D E J M Q, .k6 A D E L M T, .k6 A D E L O Q, .k6 A D E L O S, .k6 A D E L Q S,
  .k6 A D E L Q T, .k6 A D E L S T, .k6 A D E M Q R, .k6 A D E M S T, .k6 A D F G I L, .k6 A D F G L Q, .k6 A D F G L S, .k6 A D F G L T,
  .k6 A D F I L M, .k6 A D F I L Q, .k6 A D F I L S, .k6 A D F I L T, .k6 A D F L Q S, .k6 A D F M O Q, .k6 A D G I L M, .k6 A D G I L Q
]
private def spA47 : List (OrigSpec) := [
  .k6 A D G I L T, .k6 A D G L M Q, .k6 A D G L M S, .k6 A D G L O S, .k6 A D I L Q S, .k6 A D J M O S, .k6 A D L O S T, .k6 A D L Q R S,
  .k6 A E F G I L, .k6 A E F I L Q, .k6 A E F I L S, .k6 A E F I L T, .k6 A E G I L M, .k6 A E G I L Q, .k6 A E G I L S, .k6 A E G I L T,
  .k6 A E G I M Q, .k6 A E G L M Q, .k6 A E G L M S, .k6 A E G L M T, .k6 A E G L Q S, .k6 A E G L Q T, .k6 A E G L S T, .k6 A E G M S T,
  .k6 A E G Q R S, .k6 A E G Q S T, .k6 A E I L M Q, .k6 A E I M R S, .k6 A E I Q R S, .k6 A E I Q S T, .k6 A E L M O Q, .k6 A E L M O S
]
private def spA48 : List (OrigSpec) := [
  .k6 A E L O R S, .k6 A E L O S T, .k6 A E L Q R S, .k6 A E L Q S T, .k6 A E M O R S, .k6 A E M Q R S, .k6 A E O Q R S, .k6 A E Q R S T,
  .k6 A F G I L Q, .k6 A F G I L S, .k6 A F G I L T, .k6 A F G J M O, .k6 A F G M O Q, .k6 A F G Q S T, .k6 A F J M O Q, .k6 A F L Q R S,
  .k6 A F Q R S T, .k6 A G I L M Q, .k6 A G I L M S, .k6 A G I L M T, .k6 A G I L Q S, .k6 A G I L Q T, .k6 A G I L S T, .k6 A G I M O Q,
  .k6 A G I M O S, .k6 A G I M Q R, .k6 A G I M Q S, .k6 A G I M S T, .k6 A G I Q R S, .k6 A G I Q S T, .k6 A G L M O Q, .k6 A G L M O S
]
private def spA49 : List (OrigSpec) := [
  .k6 A G L O R S, .k6 A G L O S T, .k6 A G L Q R S, .k6 A G L Q S T, .k6 A G M O R S, .k6 A G M Q R S, .k6 A G O Q R S, .k6 A G Q R S T,
  .k6 A I M O R S, .k6 A L M O R S, .k6 A L M O S T, .k6 A L O Q R S, .k6 A L Q R S T, .k6 A M Q R S T, .k6 A O Q R S T, .k6 B D E F G I,
  .k6 B D E F G L, .k6 B D E F G Q, .k6 B D E F G S, .k6 B D E F G T, .k6 B D E F I L, .k6 B D E F I Q, .k6 B D E F J L, .k6 B D E F J M,
  .k6 B D E F K L, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T, .k6 B D E F Q T, .k6 B D E G I L, .k6 B D E G J L, .k6 B D E G J M
]
private def spA50 : List (OrigSpec) := [
  .k6 B D E G L M, .k6 B D E G L Q, .k6 B D E G L S, .k6 B D E G L T, .k6 B D E G M O, .k6 B D E G M Q, .k6 B D E G M S, .k6 B D E G M T,
  .k6 B D E G O Q, .k6 B D E G O S, .k6 B D E G O T, .k6 B D E G Q S, .k6 B D E G Q T, .k6 B D E G S T, .k6 B D E I L M, .k6 B D E I L Q,
  .k6 B D E I L S, .k6 B D E I L T, .k6 B D E I M O, .k6 B D E I M Q, .k6 B D E I O Q, .k6 B D E I R S, .k6 B D E J K L, .k6 B D E J L M,
  .k6 B D E L M O, .k6 B D E L M T, .k6 B D E L O Q, .k6 B D E L O S, .k6 B D E L O T, .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L Q T
]
private def spA51 : List (OrigSpec) := [
  .k6 B D E L R S, .k6 B D E L S T, .k6 B D E M O Q, .k6 B D E M O T, .k6 B D E M Q R, .k6 B D E M S T, .k6 B D E O S T, .k6 B D E Q R S,
  .k6 B D E Q S T, .k6 B D F G I L, .k6 B D F G L O, .k6 B D F G L Q, .k6 B D F G Q S, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T,
  .k6 B D F I O Q, .k6 B D F I R S, .k6 B D F J K L, .k6 B D F J M O, .k6 B D F J M Q, .k6 B D F J M R, .k6 B D F J O Q, .k6 B D F L Q S,
  .k6 B D F L R S, .k6 B D F M O Q, .k6 B D G I L M, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I M O, .k6 B D G J K L
]
private def spA52 : List (OrigSpec) := [
  .k6 B D G J K R, .k6 B D G J M O, .k6 B D G M O Q, .k6 B D G M O T, .k6 B D G Q R S, .k6 B D I J K L, .k6 B D I L M Q, .k6 B D I L M T,
  .k6 B D I L Q S, .k6 B D I L Q T, .k6 B D I M O Q, .k6 B D I M O T, .k6 B D I Q R S, .k6 B D I Q S T, .k6 B D J M O Q, .k6 B D L M O Q,
  .k6 B D L M O T, .k6 B D L M R S, .k6 B D L O R S, .k6 B D L O R T, .k6 B D L Q R S, .k6 B D Q R S T, .k6 B E F G I L, .k6 B E F I L Q,
  .k6 B E F I L S, .k6 B E F I L T, .k6 B E G I L M, .k6 B E G I L Q, .k6 B E G I L S, .k6 B E G I L T, .k6 B E G Q S T, .k6 B E I J K L
]
private def spA53 : List (OrigSpec) := [
  .k6 B E I L M Q, .k6 B E I L M S, .k6 B E I L Q S, .k6 B E I L Q T, .k6 B E I L S T, .k6 B E I M O Q, .k6 B E I M O T, .k6 B E I Q R S,
  .k6 B E I Q S T, .k6 B E L M O Q, .k6 B E L M O R, .k6 B E L M O S, .k6 B E L M O T, .k6 B E L O R S, .k6 B E L O S T, .k6 B E L Q R S,
  .k6 B E L Q S T, .k6 B E M O R S, .k6 B E M Q R S, .k6 B E O Q R S, .k6 B E Q R S T, .k6 B F G I L Q, .k6 B F G I L S, .k6 B F G I L T,
  .k6 B F G I M O, .k6 B F G M R S, .k6 B F I L Q S, .k6 B F I L R S, .k6 B F I Q S T, .k6 B F J M O Q, .k6 B F L O R S, .k6 B F L Q R S
]
private def spA54 : List (OrigSpec) := [
  .k6 B F L Q S T, .k6 B F M O Q T, .k6 B F Q R S T, .k6 B G I L M Q, .k6 B G I L M S, .k6 B G I L M T, .k6 B G I L Q S, .k6 B G I L Q T,
  .k6 B G I L S T, .k6 B G I M O Q, .k6 B G I M O R, .k6 B G I M O S, .k6 B G I M O T, .k6 B G I M Q R, .k6 B G I M Q S, .k6 B G I M R S,
  .k6 B G I M S T, .k6 B G I Q R S, .k6 B G I Q S T, .k6 B G J M O Q, .k6 B G J M O S, .k6 B G J M Q S, .k6 B G L M O Q, .k6 B G L M O S,
  .k6 B G L M O T, .k6 B G L O Q R, .k6 B G L O R S, .k6 B G L O S T, .k6 B G L Q R S, .k6 B G L Q S T, .k6 B G M O R S, .k6 B G M Q R S
]
private def spA55 : List (OrigSpec) := [
  .k6 B G O Q R S, .k6 B G Q R S T, .k6 B I J M O Q, .k6 B I M O R S, .k6 B I M Q R S, .k6 B I Q R S T, .k6 B L M O R S, .k6 B L M O S T,
  .k6 B L M R S T, .k6 B L O Q R S, .k6 B L Q R S T, .k6 B M O Q R S, .k6 B M Q R S T, .k6 B O Q R S T, .k6 D E F I L T, .k6 D E F Q R S,
  .k6 D E G L Q R, .k6 D E Q R S T, .k6 D F G I K L, .k6 D F G I L M, .k6 D F G I L Q, .k6 D F G I L R, .k6 D F G I L S, .k6 D F G I L T,
  .k6 D F I J K R, .k6 D F I L Q S, .k6 D F I L Q T, .k6 D F I L R S, .k6 D F I L S T, .k6 D F I Q S T, .k6 D F J M O Q, .k6 D F L O R S
]
private def spA56 : List (OrigSpec) := [
  .k6 D F M O R S, .k6 D G I L M Q, .k6 D G I L M S, .k6 D G I L Q S, .k6 D G I L Q T, .k6 D I J K O Q, .k6 D I J M O Q, .k6 D I M O S T,
  .k6 D I Q R S T, .k6 D J M O S T, .k6 D J M R S T, .k6 D L M O S T, .k6 D L O Q R S, .k6 D L Q R S T, .k6 D O Q R S T, .k6 E F G I K L,
  .k6 E F G I L M, .k6 E F G I L Q, .k6 E F G I L R, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G I M O, .k6 E F G I M Q, .k6 E F G I O S,
  .k6 E F G I R S, .k6 E F G J K L, .k6 E F G L M O, .k6 E F G M O Q, .k6 E F G M O T, .k6 E F G M R S, .k6 E F I L Q S, .k6 E F I L Q T
]
private def spA57 : List (OrigSpec) := [
  .k6 E F I L S T, .k6 E F I O S T, .k6 E F I Q R S, .k6 E F I Q S T, .k6 E F J K O Q, .k6 E F J L M Q, .k6 E F J L M S, .k6 E F J L Q S,
  .k6 E F J L R S, .k6 E F J M O S, .k6 E F L O R S, .k6 E F L Q R S, .k6 E F L Q S T, .k6 E F L R S T, .k6 E F M O Q S, .k6 E F M O S T,
  .k6 E F M R S T, .k6 E F O Q R S, .k6 E F Q R S T, .k6 E G I K L Q, .k6 E G I L M Q, .k6 E G I L M S, .k6 E G I L M T, .k6 E G I L Q S,
  .k6 E G I L Q T, .k6 E G I L R S, .k6 E G I L S T, .k6 E G I M O Q, .k6 E G I M O S, .k6 E G I M O T, .k6 E G I M Q S, .k6 E G I M R S
]
private def spA58 : List (OrigSpec) := [
  .k6 E G I M S T, .k6 E G I Q R S, .k6 E G I Q S T, .k6 E G J M O Q, .k6 E G J M O S, .k6 E G J M Q S, .k6 E G J O Q S, .k6 E G L M O Q,
  .k6 E G L M O S, .k6 E G L O R S, .k6 E G L O S T, .k6 E G L Q R S, .k6 E G L Q S T, .k6 E G M O Q S, .k6 E G M Q R S, .k6 E G O Q R S,
  .k6 E G Q R S T, .k6 E I J K O Q, .k6 E I J K O R, .k6 E I J M O Q, .k6 E I L M O R, .k6 E I L Q R S, .k6 E I M O Q R, .k6 E I M O Q S,
  .k6 E I M O Q T, .k6 E I M O R S, .k6 E I M O S T, .k6 E I M Q R S, .k6 E I M R S T, .k6 E I O Q R S, .k6 E I Q R S T, .k6 E J K M O Q
]
private def spA59 : List (OrigSpec) := [
  .k6 E J M Q R S, .k6 E L M O Q R, .k6 E L M O Q S, .k6 E L M O Q T, .k6 E L M O R S, .k6 E L M O S T, .k6 E L M Q R S, .k6 E L O Q R S,
  .k6 E L O R S T, .k6 E L Q R S T, .k6 E M O Q R S, .k6 E M Q R S T, .k6 E O Q R S T, .k6 F G I L M Q, .k6 F G I L Q R, .k6 F G I L Q S,
  .k6 F G I L Q T, .k6 F G I L R S, .k6 F G I L S T, .k6 F G I M O Q, .k6 F G I M R S, .k6 F G I Q R S, .k6 F G I Q S T, .k6 F G J M O Q,
  .k6 F G J M O S, .k6 F G J M Q S, .k6 F G K Q R S, .k6 F G L M O Q, .k6 F G L Q R S, .k6 F G Q R S T, .k6 F I L Q R S, .k6 F I L Q S T
]
private def spA60 : List (OrigSpec) := [
  .k6 F I L R S T, .k6 F I Q R S T, .k6 F J K M O Q, .k6 F J K O R S, .k6 F J K Q R S, .k6 F J M O R S, .k6 F J M Q R S, .k6 F J M R S T,
  .k6 F L O Q R S, .k6 F L Q R S T, .k6 F M Q R S T, .k6 G I L M Q S, .k6 G I L M Q T, .k6 G I L M R S, .k6 G I L M S T, .k6 G I L Q R S,
  .k6 G I L Q S T, .k6 G I L R S T, .k6 G I M O Q S, .k6 G I M O R S, .k6 G I M O S T, .k6 G I M Q R S, .k6 G I M R S T, .k6 G I O Q R S,
  .k6 G I Q R S T, .k6 G J K M O Q, .k6 G J M O Q T, .k6 G J M O R S, .k6 G J M Q R S, .k6 G J Q R S T, .k6 G L M O Q S, .k6 G L M O R S
]
private def spA61 : List (OrigSpec) := [
  .k6 G L M O R T, .k6 G L M O S T, .k6 G L O Q R S, .k6 G L O R S T, .k6 G L Q R S T, .k6 G M Q R S T, .k6 G O Q R S T, .k6 I J K L Q S,
  .k6 I J K L Q T, .k6 I J K M O Q, .k6 I J K M O R, .k6 I J K M O S, .k6 I J K M Q S, .k6 I J K M R S, .k6 I J K O Q R, .k6 I J K O R S,
  .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K R S T, .k6 I J L M O Q, .k6 I J L O R S, .k6 I J L O S T, .k6 I J M O Q S,
  .k6 I J M O R T, .k6 I J M O S T, .k6 I J M Q R S, .k6 I J M R S T, .k6 I J O Q R S, .k6 I J O R S T, .k6 I J Q R S T, .k6 I K Q R S T
]
private def spA62 : List (OrigSpec) := [
  .k6 I L Q R S T, .k6 I M O Q R S, .k6 I M Q R S T, .k6 I O Q R S T, .k6 J L O Q R S, .k6 J M O Q R S, .k6 J M Q R S T, .k6 L M O Q R S,
  .k6 L M O R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F,
  .j35 A G E B D F, .j35 A G F B D E, .j44 A I B E D F, .j44 A I B G D F, .j44 A I D E D F, .j35 A I E B D F, .j35 A I G B D E, .j35 A I G B D F,
  .j35 A I G B E F, .j35 A I G D E F, .j44 A J B E D F, .j44 A J B F D E, .j44 A J B G D E, .j44 A J B I D E, .j44 A J E F B D, .j44 A J E G B D
]
private def spA63 : List (OrigSpec) := [
  .j44 A J E I B D, .j44 A J F G D E, .j44 A J F I B D, .j44 A J G I B D, .j44 A J G I B E, .j44 A J G I B F, .j44 A J G I D E, .j44 A J G I E F,
  .j35 A J G B D E, .j35 A J I B D E, .j35 A J I B D F, .j44 A L B D F I, .j44 A L B D J K, .j44 A L B E F I, .j44 A L B E F J, .j35 A L B B F I,
  .j35 A L B D E F, .j35 A L B D E G, .j35 A L B D E I, .j35 A L B D F I, .j35 A L B D G I, .j35 A L B E G I, .j35 A L B F G I, .j35 A L D F G I,
  .j35 A L E B D F, .j35 A L E B D G, .j35 A L E B D I, .j35 A L E B D J, .j35 A L E B F I, .j35 A L E B G I, .j35 A L E D F I, .j35 A L E D G I
]
private def spA64 : List (OrigSpec) := [
  .j35 A L E F G I, .j35 A L F B D E, .j35 A L G B D E, .j35 A L G B D I, .j35 A L G B E I, .j35 A L G B F I, .j35 A L G E F I, .j44 A M B D F G,
  .j44 A M B E D F, .j44 A M B E D G, .j44 A M B F D E, .j44 A M B F D J, .j44 A M B G D F, .j44 A M B L G I, .j44 A M D E F J, .j44 A M D F E G,
  .j44 A M D G B F, .j44 A M D G E F, .j44 A M E F B D, .j44 A M E G D F, .j44 A M E I D F, .j44 A M E L G I, .j44 A M F G B D, .j44 A M F G D E,
  .j44 A M F I J K, .j44 A M F L B D, .j35 A M B D E G, .j35 A M B D G L, .j35 A M B G I L, .j35 A M E B D G, .j35 A M E B G L, .j35 A M E D G L
]
private def spA65 : List (OrigSpec) := [
  .j35 A M E G I L, .j35 A M G B D E, .j35 A M G B E L, .j35 A M G D E I, .j35 A M I B D E, .j35 A M I B D F, .j35 A M I B D J, .j35 A M I F G J,
  .j35 A M L B D E, .j35 A M L B D F, .j35 A M L B D J, .j35 A M L B E I, .j35 A M L B E J, .j35 A M L B G I, .j35 A M L D E G, .j35 A M L D E I,
  .j35 A M L D G I, .j35 A M L E G I, .j35 A M L F G J, .j35 A M L F G K, .j35 A M L G I K, .j44 A O G I F J, .j44 A O G I F K, .j35 A O B D E G,
  .j35 A O B E L M, .j35 A O E B D G, .j35 A O G B D E, .j35 A O L B D E, .j35 A O L B D I, .j35 A O L B E I, .j35 A O L B E J, .j35 A O L B F I
]
private def spA66 : List (OrigSpec) := [
  .j35 A O L B F J, .j35 A O L B G I, .j35 A O L D E F, .j35 A O L D E I, .j35 A O L D F I, .j35 A O L D F J, .j35 A O L D J M, .j35 A O L E F I,
  .j35 A O L E G I, .j35 A O L E I M, .j35 A O L E J M, .j35 A O L F G I, .j35 A O L F G J, .j35 A O L F G K, .j35 A O L G I M, .j35 A O L G J M,
  .j35 A O L I J K, .j44 A Q G I E I, .j35 A Q B D E G, .j35 A Q B D G L, .j35 A Q B D J M, .j35 A Q B E G L, .j35 A Q B G I L, .j35 A Q E B D G,
  .j35 A Q E B G L, .j35 A Q E D F G, .j35 A Q E D G L, .j35 A Q E G I L, .j35 A Q F D E G, .j35 A Q G B D E, .j35 A Q G B E L, .j35 A Q G D E I
]
private def spA67 : List (OrigSpec) := [
  .j35 A Q G D E L, .j35 A Q G D F I, .j35 A Q G E I L, .j35 A Q L B D E, .j35 A Q L B D F, .j35 A Q L B E I, .j35 A Q L B F I, .j35 A Q L B G I,
  .j35 A Q L D E G, .j35 A Q L D E I, .j35 A Q L D E J, .j35 A Q L D F M, .j35 A Q L E F I, .j35 A Q L E F J, .j35 A Q L E G I, .j35 A Q L E I O,
  .j35 A Q L F G I, .j35 A Q L F J K, .j35 A Q L G I L, .j35 A Q L G I M, .j35 A Q L G J M, .j35 A Q L I J K, .j35 A Q L I M O, .j35 A Q M B E G,
  .j35 A Q M B G L, .j35 A Q M D E G, .j35 A Q M E G L, .j35 A Q M G I L, .j35 A Q O D G M, .j44 B G E F D E, .j35 B G D D E F, .j35 B I E D F G
]
private def spA68 : List (OrigSpec) := [
  .j35 B I G D E F, .j44 B J E F D G, .j44 B J E G D F, .j44 B J E I D F, .j44 B J E I D G, .j44 B J F G D E, .j44 B J F I D E, .j44 B J F I D G,
  .j44 B J G I D E, .j44 B J G I D F, .j44 B J G I D G, .j44 B J G I E F, .j35 B J I D E F, .j44 B K D F I J, .j44 B K E F D E, .j44 B K E J D E,
  .j44 B K F G D F, .j44 B K F G D J, .j44 B K G I D E, .j44 B L E F D E, .j44 B L E G D J, .j44 B L F G G I, .j35 B L D D E I, .j35 B L D D E J,
  .j35 B L D F G I, .j35 B L E D F G, .j35 B L E D F I, .j35 B L E D F J, .j35 B L E D F K, .j35 B L E D G I, .j35 B L E D G J, .j35 B L E F G I
]
private def spA69 : List (OrigSpec) := [
  .j35 B L F D E I, .j35 B L F D F I, .j35 B L F D F J, .j35 B L G D E F, .j35 B L G D E I, .j35 B L G D E K, .j35 B L G D F I, .j35 B L G D F J,
  .j35 B L G D F K, .j35 B L G D I K, .j35 B L G E F I, .j44 B M D G F J, .j44 B M D I G J, .j44 B M E F D G, .j44 B M E F D J, .j44 B M E G D F,
  .j44 B M E G D J, .j44 B M E I D F, .j44 B M E I D J, .j44 B M E I F J, .j44 B M E I G J, .j44 B M E I J K, .j44 B M E L D J, .j44 B M E L F J,
  .j44 B M E L G I, .j44 B M F G D E, .j44 B M F G D J, .j44 B M F I D E, .j44 B M F I D J, .j44 B M F I E J, .j44 B M F I G I, .j44 B M F I G J
]
private def spA70 : List (OrigSpec) := [
  .j44 B M F I J K, .j44 B M F L D J, .j44 B M G I D J, .j44 B M G L D F, .j44 B M G L D J, .j44 B M G L F K, .j44 B M I L D F, .j44 B M I L D J,
  .j35 B M E D I L, .j35 B M E G I L, .j35 B M F D E G, .j35 B M G D I L, .j35 B M G E I L, .j35 B M G I J K, .j35 B M I D E J, .j35 B M I D F J,
  .j35 B M I D F K, .j35 B M I F G J, .j35 B M I F G K, .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E J, .j35 B M L D E K,
  .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D G I, .j35 B M L D G J, .j35 B M L D J K, .j35 B M L E F K, .j35 B M L E G I, .j35 B M L F G J
]
private def spA71 : List (OrigSpec) := [
  .j35 B M L F G K, .j35 B M L G I L, .j35 B M L I J K, .j44 B O E I F J, .j44 B O E L D J, .j44 B O E M F J, .j44 B O G I D J, .j44 B O G I F K,
  .j44 B O G L D F, .j44 B O G L D J, .j44 B O G M D J, .j35 B O E D F K, .j35 B O I E J K, .j35 B O L D E F, .j35 B O L D E G, .j35 B O L D E I,
  .j35 B O L D E J, .j35 B O L D E K, .j35 B O L D F G, .j35 B O L D F I, .j35 B O L D F J, .j35 B O L D F K, .j35 B O L D G I, .j35 B O L D G J,
  .j35 B O L D I M, .j35 B O L D J K, .j35 B O L D J M, .j35 B O L E F I, .j35 B O L E G I, .j35 B O L E J M, .j35 B O L E L M, .j35 B O L F G I
]
private def spA72 : List (OrigSpec) := [
  .j35 B O L F G K, .j35 B O L F J M, .j35 B O L G I M, .j35 B O L G J M, .j35 B O L I J K, .j35 B O M D E J, .j35 B O M D E K, .j35 B O M D E L,
  .j35 B O M D F J, .j35 B O M I J K, .j44 B Q E I J O, .j44 B Q L M D F, .j44 B Q L O E L, .j35 B Q D G I L, .j35 B Q E D F J, .j35 B Q E D J M,
  .j35 B Q E F I L, .j35 B Q E G I L, .j35 B Q E G M O, .j35 B Q F G I L, .j35 B Q G D E F, .j35 B Q G D E L, .j35 B Q G D F J, .j35 B Q G D J L,
  .j35 B Q G E I L, .j35 B Q G E J L, .j35 B Q G E M O, .j35 B Q G F I L, .j35 B Q G F M O, .j35 B Q G G I L, .j35 B Q L D E F, .j35 B Q L D E G
]
private def spA73 : List (OrigSpec) := [
  .j35 B Q L D E I, .j35 B Q L D E K, .j35 B Q L D E L, .j35 B Q L D E M, .j35 B Q L D F I, .j35 B Q L D F J, .j35 B Q L D F K, .j35 B Q L D F M,
  .j35 B Q L D G J, .j35 B Q L D G L, .j35 B Q L D G M, .j35 B Q L D I M, .j35 B Q L D I O, .j35 B Q L D J M, .j35 B Q L D M O, .j35 B Q L E F I,
  .j35 B Q L E F J, .j35 B Q L E G I, .j35 B Q L E G M, .j35 B Q L E I K, .j35 B Q L E I M, .j35 B Q L E I O, .j35 B Q L E J M, .j35 B Q L E J O,
  .j35 B Q L E M O, .j35 B Q L F G I, .j35 B Q L F I O, .j35 B Q L F J M, .j35 B Q L F M O, .j35 B Q L G I M, .j35 B Q L G I O, .j35 B Q L G J M
]
private def spA74 : List (OrigSpec) := [
  .j35 B Q L G J O, .j35 B Q L G M O, .j35 B Q L I J K, .j35 B Q L I M O, .j35 B Q L L M O, .j35 B Q M D E G, .j35 B Q M D E L, .j35 B Q M D G L,
  .j35 B Q M D I L, .j35 B Q M E I L, .j35 B Q M G I L, .j35 B Q M G I O, .j35 B Q M G J O, .j35 B Q O D E L, .j35 B Q O D F I, .j35 B Q O D I M,
  .j35 B Q O D L M, .j35 B Q O E I K, .j35 B Q O E L M, .j35 B Q O G I K, .j35 B Q O G L M, .j35 B R Q D J M, .j35 B R Q E J M, .j35 B R Q G I M,
  .j35 B R Q G J M, .j35 B R Q L M O, .j44 D J E I F G, .j44 D J G I E F, .j44 D K F I I J, .j44 D K F J I J, .j44 D K G J F G, .j44 D L E F F I
]
private def spA75 : List (OrigSpec) := [
  .j44 D L E G F K, .j35 D L E F G I, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L G F J K, .j44 D M E F F K,
  .j44 D M E F G J, .j44 D M E F G K, .j44 D M E F J K, .j44 D M E G F J, .j44 D M E G F K, .j44 D M E G G K, .j44 D M E G J K, .j44 D M E I F J,
  .j44 D M E I F K, .j44 D M E I G J, .j44 D M E I G K, .j44 D M E I J K, .j44 D M E J F K, .j44 D M E L E J, .j44 D M E L F J, .j44 D M E L F K,
  .j44 D M E L G I, .j44 D M E L G J, .j44 D M E L G K, .j44 D M E L J K, .j44 D M F G E J, .j44 D M F G J K, .j44 D M F I E G, .j44 D M F I E J
]
private def spA76 : List (OrigSpec) := [
  .j44 D M F I F J, .j44 D M F I G J, .j44 D M F I G K, .j44 D M F I I J, .j44 D M F I J K, .j44 D M G I E F, .j44 D M G I E J, .j44 D M G I E K,
  .j44 D M G I F J, .j44 D M G I F K, .j44 D M G I J K, .j44 D M G L E J, .j44 D M G L F J, .j44 D M G L F K, .j44 D M G L J K, .j44 D M I L F K,
  .j44 D M J L F K, .j35 D M E F G K, .j35 D M E F J K, .j35 D M E G I L, .j35 D M E I J K, .j35 D M G F J K, .j35 D M I F G J, .j35 D M I F J K,
  .j35 D M J G I L, .j35 D M J I J K, .j35 D M L F G J, .j35 D M L F G K, .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O E G F K
]
private def spA77 : List (OrigSpec) := [
  .j44 D O E G G K, .j44 D O E I F J, .j44 D O E I F K, .j44 D O E J J K, .j44 D O E L F I, .j44 D O E L F J, .j44 D O E L F K, .j44 D O E L G J,
  .j44 D O E L G K, .j44 D O E L J K, .j44 D O E L J M, .j44 D O E M F J, .j44 D O E M F K, .j44 D O E M G J, .j44 D O F G J K, .j44 D O F J J K,
  .j44 D O G I F J, .j44 D O G I F K, .j44 D O G L E J, .j44 D O G L F J, .j44 D O G L F K, .j44 D O G L J K, .j44 D O G L J M, .j44 D O G M F K,
  .j44 D O I L F K, .j44 D O I L J K, .j44 D O I M E K, .j44 D O I M F K, .j44 D O J M F K, .j44 D O J M G K, .j35 D O E G I M, .j35 D O L E G I
]
private def spA78 : List (OrigSpec) := [
  .j35 D O L F G I, .j35 D O L F G K, .j35 D O L F J K, .j35 D O L F J M, .j35 D O L I J K, .j44 D Q E F J K, .j44 D Q E G J M, .j44 D Q E I F J,
  .j44 D Q E I F K, .j44 D Q E I J O, .j44 D Q E I M O, .j44 D Q E L F J, .j44 D Q E L G I, .j44 D Q E L G J, .j44 D Q E L G O, .j44 D Q E L I M,
  .j44 D Q E L J M, .j44 D Q E L J O, .j44 D Q E L M O, .j44 D Q E M G I, .j44 D Q E M J O, .j44 D Q E O F J, .j44 D Q E O G J, .j44 D Q E O G K,
  .j44 D Q E O I K, .j44 D Q E O I M, .j44 D Q E O J K, .j44 D Q E O J M, .j44 D Q F I M O, .j44 D Q F L J M, .j44 D Q F L M O, .j44 D Q G I J O
]
private def spA79 : List (OrigSpec) := [
  .j44 D Q G L J O, .j44 D Q G M J O, .j44 D Q G O I K, .j44 D Q I K F J, .j44 D Q J M F J, .j35 D Q E F G I, .j35 D Q E F I L, .j35 D Q E F K O,
  .j35 D Q E F M O, .j35 D Q E G I L, .j35 D Q E G I M, .j35 D Q E G M O, .j35 D Q E I M O, .j35 D Q E J K O, .j35 D Q G F I L, .j35 D Q I J M O,
  .j35 D Q L F G I, .j35 D Q L F I O, .j35 D Q L F M O, .j35 D Q L G I O, .j35 D Q L G J O, .j35 D Q L I J K, .j35 D Q L I M O, .j35 D Q O G I M,
  .j44 D R E L J M, .j44 D R E L M O, .j44 D R E Q G J, .j44 D R E Q J M, .j44 D R E Q M O, .j44 D R F L J M, .j44 D R F Q J M, .j44 D R G Q J M
]
private def spA80 : List (OrigSpec) := [
  .j44 D R I M E L, .j44 D R I M F K, .j44 D R I M J K, .j44 D R I O F K, .j44 D R J L F O, .j44 D R J M F K, .j44 D R M O F K, .j35 D R E F I L,
  .j35 D R Q I M O, .j44 D S L Q E G, .j44 D S M O G M, .j35 D S E F I L, .j35 D S E G I L, .j35 D S E G O R, .j35 D S E I M O, .j35 D S E J M Q,
  .j44 E K F J I J, .j35 E L F F G I, .j35 E L G F J K, .j35 E L G I J K, .j35 E L I F G I, .j35 E L J F G I, .j44 E M F I G J, .j44 E M F I G K,
  .j44 E M F I I L, .j44 E M F I J K, .j44 E M F L J K, .j44 E M G I F J, .j44 E M G I F K, .j44 E M G I J K, .j44 E M G I J L, .j44 E M G L F J
]
private def spA81 : List (OrigSpec) := [
  .j44 E M G L F K, .j44 E M G L J K, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G J, .j44 E M I L J K, .j35 E M G F J K, .j35 E M G F J L,
  .j35 E M G G I L, .j35 E M G I J K, .j35 E M I F G J, .j35 E M I F G K, .j35 E M I F J K, .j35 E M I F J L, .j35 E M I G J K, .j35 E M I I J K,
  .j35 E M J I J K, .j35 E M L F G I, .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F G L, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G I L,
  .j35 E M L G J K, .j35 E M L I J K, .j44 E O F L G I, .j44 E O F L J M, .j44 E O G I F J, .j44 E O G I F K, .j44 E O G L F I, .j44 E O G L F J
]
private def spA82 : List (OrigSpec) := [
  .j44 E O G L F K, .j44 E O G L I M, .j44 E O G L J K, .j44 E O G L J M, .j44 E O G M F J, .j44 E O G M F K, .j44 E O G M J K, .j44 E O I L F J,
  .j44 E O I L F K, .j44 E O I L J K, .j44 E O I L J M, .j44 E O I M F G, .j44 E O I M F J, .j44 E O I M F K, .j44 E O I M G J, .j44 E O I M G K,
  .j44 E O I M J K, .j44 E O J M F K, .j44 E O L M J K, .j35 E O G F J K, .j35 E O G F J M, .j35 E O G J K M, .j35 E O J I J K, .j35 E O L F G I,
  .j35 E O L F G J, .j35 E O L F G K, .j35 E O L F G M, .j35 E O L F I K, .j35 E O L F J K, .j35 E O L F J M, .j35 E O L G I K, .j35 E O L G I M
]
private def spA83 : List (OrigSpec) := [
  .j35 E O L G J K, .j35 E O L G J M, .j35 E O L I J K, .j35 E O M G J K, .j35 E O M I J K, .j44 E Q F L G I, .j44 E Q F L I M, .j44 E Q F L J M,
  .j44 E Q F L M O, .j44 E Q F O J M, .j44 E Q G I F J, .j44 E Q G I J M, .j44 E Q G I J O, .j44 E Q G L F J, .j44 E Q G L J M, .j44 E Q G L J O,
  .j44 E Q G L M O, .j44 E Q G M F J, .j44 E Q G M I L, .j44 E Q G M J O, .j44 E Q G O F J, .j44 E Q G O F K, .j44 E Q G O I K, .j44 E Q G O I M,
  .j44 E Q G O J K, .j44 E Q G O J M, .j44 E Q G O L M, .j44 E Q I L F J, .j44 E Q I L G I, .j44 E Q I L G O, .j44 E Q I L I M, .j44 E Q I L J M
]
private def spA84 : List (OrigSpec) := [
  .j44 E Q I L J O, .j44 E Q I L K O, .j44 E Q I L M O, .j44 E Q I M F G, .j44 E Q I M F J, .j44 E Q I O F G, .j44 E Q I O F K, .j44 E Q I O G J,
  .j44 E Q I O G K, .j44 E Q J O F G, .j44 E Q J O G K, .j44 E Q L M F G, .j44 E Q L M G O, .j44 E Q L O F G, .j44 E Q L O G I, .j44 E Q L O G K,
  .j44 E Q L O I L, .j44 E Q L O I M, .j35 E Q F F I L, .j35 E Q F G I L, .j35 E Q F J M O, .j35 E Q G F I L, .j35 E Q G F J L, .j35 E Q G F J M,
  .j35 E Q G F J O, .j35 E Q G F K O, .j35 E Q G F M O, .j35 E Q G G I L, .j35 E Q G I L M, .j35 E Q G I M O, .j35 E Q G J L M, .j35 E Q G J M O
]
private def spA85 : List (OrigSpec) := [
  .j35 E Q G L M O, .j35 E Q I F G O, .j35 E Q I F J L, .j35 E Q I G J O, .j35 E Q I J L M, .j35 E Q I J M O, .j35 E Q L F G I, .j35 E Q L F G J,
  .j35 E Q L F G M, .j35 E Q L F G O, .j35 E Q L F I L, .j35 E Q L F I O, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L F M O, .j35 E Q L G I L,
  .j35 E Q L G I M, .j35 E Q L G I O, .j35 E Q L G J M, .j35 E Q L G J O, .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I M O, .j35 E Q L J M O,
  .j35 E Q L L M O, .j35 E Q M F J L, .j35 E Q M F J O, .j35 E Q M G I L, .j35 E Q M G I O, .j35 E Q M G J O, .j35 E Q O F G I, .j35 E Q O G I K
]
private def spA86 : List (OrigSpec) := [
  .j35 E Q O G I M, .j35 E Q O L M O, .j44 E R F L J M, .j44 E R F Q J M, .j44 E R G M F J, .j44 E R G Q F J, .j44 E R G Q J M, .j44 E R I L M O,
  .j44 E R I M F G, .j44 E R I M F J, .j44 E R I O F G, .j44 E R I O F J, .j44 E R I O G J, .j44 E R I Q F G, .j44 E R I Q F J, .j44 E R I Q F K,
  .j44 E R I Q G J, .j44 E R I Q G K, .j44 E R I Q G O, .j44 E R I Q J K, .j44 E R I Q J M, .j44 E R I Q M O, .j44 E R J M G J, .j44 E R J O G J,
  .j44 E R J Q F G, .j44 E R K Q G O, .j44 E R L M F G, .j44 E R L O F G, .j44 E R L Q F G, .j44 E R L Q G O, .j44 E R L Q K M, .j44 E R M Q G I
]
private def spA87 : List (OrigSpec) := [
  .j35 E R L F G I, .j35 E R L G I L, .j35 E R Q F G J, .j35 E R Q F I L, .j35 E R Q F J M, .j35 E R Q F M O, .j35 E R Q G I L, .j35 E R Q G I M,
  .j35 E R Q G J M, .j35 E R Q G M O, .j35 E R Q I J K, .j35 E R Q I M O, .j35 E R Q L M O, .j44 E S F L L Q, .j44 E S L Q J M, .j35 E S F G I L,
  .j35 E S F J M Q, .j35 E S F L Q R, .j35 E S G F I L, .j35 E S G F J Q, .j35 E S G I L M, .j35 E S G I L Q, .j35 E S G I M O, .j35 E S G I M Q,
  .j35 E S G I Q R, .j35 E S G J L Q, .j35 E S G J L R, .j35 E S G J M Q, .j35 E S G L O R, .j35 E S G L Q R, .j35 E S G M Q R, .j35 E S G O Q R
]
private def spA88 : List (OrigSpec) := [
  .j35 E S I F J M, .j35 E S L F G O, .j35 E S L F G Q, .j35 E S L F I L, .j35 E S L F J R, .j35 E S L G I L, .j35 E S L I M O, .j35 E S L I M R,
  .j35 E S L I O R, .j35 E S L I Q R, .j35 E S L M O R, .j35 E S L M Q R, .j35 E S L O Q R, .j35 E S M I O R, .j35 E S M I Q R, .j35 E S M L Q R,
  .j35 E S M M Q R, .j35 E S Q F I L, .j35 E S Q I M O, .j35 E S Q I M R, .j35 E S Q L M O, .j35 E S Q L M R, .j35 E S Q L O R, .j35 E S Q L Q R,
  .j44 E T F L L Q, .j44 E T G S I L, .j44 E T L Q I L, .j44 E T R S F G, .j35 E T F G I L, .j35 E T G I L M, .j35 E T G I L Q, .j35 E T G I L S
]
private def spA89 : List (OrigSpec) := [
  .j35 E T G I M O, .j35 E T G I M S, .j35 E T G I Q S, .j35 E T G L O S, .j35 E T G Q R S, .j35 E T L F I L, .j35 E T L G I L, .j35 E T L I L M,
  .j35 E T L I L Q, .j35 E T L I M O, .j35 E T L I M Q, .j35 E T L I O S, .j35 E T L M O R, .j35 E T L M O S, .j35 E T L Q R S, .j35 E T Q I M O,
  .j35 E T Q L O R, .j35 E T Q L O S, .j35 E T Q L Q S, .j35 E T Q L R S, .j35 E T S G I L, .j35 E T S I M O, .j35 E T S K Q R, .j35 E T S L M O,
  .j35 E T S L O R, .j35 E T S L Q R, .j35 F L G I J K, .j44 F M G I J K, .j44 F M G L J K, .j44 F M I L J K, .j35 F M I G I L, .j35 F M I G J K
]
private def spA90 : List (OrigSpec) := [
  .j35 F M I I J K, .j35 F M J I J K, .j35 F M L I J K, .j44 F O G I J K, .j44 F O G L J K, .j44 F O G L J M, .j44 F O G M J K, .j44 F O I L J K,
  .j44 F O I L J M, .j44 F O I M G J, .j44 F O I M G K, .j44 F O I M J K, .j44 F O I M J M, .j44 F O J M G K, .j44 F O J M J K, .j44 F O K M J K,
  .j35 F O L G J M, .j35 F O L G K M, .j44 F Q G I J O, .j44 F Q G I M O, .j44 F Q G L J M, .j44 F Q G L J O, .j44 F Q G L M O, .j44 F Q G M J O,
  .j44 F Q G O J K, .j44 F Q I K G J, .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L M O, .j44 F Q I M G J, .j44 F Q I M G K, .j44 F Q I M G L
]
private def spA91 : List (OrigSpec) := [
  .j44 F Q I M I L, .j44 F Q I M J K, .j44 F Q I M J L, .j44 F Q I M J O, .j44 F Q I O G K, .j44 F Q I O J K, .j44 F Q J K G K, .j44 F Q J O G K,
  .j44 F Q L M G I, .j44 F Q L M I L, .j44 F Q L M J K, .j35 F Q G G I L, .j35 F Q G J M O, .j35 F Q I G I L, .j35 F Q L G I L, .j35 F Q L G I O,
  .j35 F Q L G J M, .j35 F Q L G M O, .j44 F R G I K O, .j44 F R G Q J M, .j44 F R G Q M O, .j44 F R I M G J, .j44 F R I M G K, .j44 F R I M J K,
  .j44 F R I O J K, .j44 F R I Q G I, .j44 F R I Q G O, .j44 F R I Q J K, .j44 F R I Q J M, .j44 F R I Q M O, .j44 F R J K I L, .j44 F R J Q G K
]
private def spA92 : List (OrigSpec) := [
  .j44 F R M O G J, .j44 F R M O G K, .j44 F R M O J K, .j44 F R M Q J K, .j35 F R Q G I L, .j35 F R Q G J M, .j35 F R Q G M O, .j35 F R Q J M O,
  .j44 F S I M M O, .j44 F S I O K R, .j44 F S L Q J R, .j44 F S M O J K, .j44 F S M Q J R, .j35 F S G I L Q, .j35 F S G I Q R, .j35 F S G J M Q,
  .j35 F S J G I L, .j35 F S L G I L, .j35 F S L O Q R, .j35 F S M G I L, .j35 F S Q L O R, .j35 F S R G I L, .j44 F T G M O R, .j35 F T G I L Q,
  .j35 F T G I L S, .j35 F T G I Q S, .j35 F T G L Q S, .j35 F T G Q R S, .j35 F T L G I L, .j35 F T L Q R S, .j35 F T Q L R S, .j35 F T S L Q R
]
private def spA93 : List (OrigSpec) := [
  .j44 G O I M J K, .j44 G O K M J K, .j44 G Q I J I L, .j44 G Q I O J K, .j44 G Q I O J M, .j44 G Q J M I L, .j44 G Q L M I O, .j44 G Q L O I K,
  .j44 G Q L O I M, .j35 G Q I J M O, .j35 G Q L I M O, .j35 G Q L J K O, .j35 G Q L J M O, .j35 G Q L L M O, .j44 G R I M J K, .j44 G R I O J K,
  .j44 G R I Q J K, .j44 G R I Q J M, .j44 G R L Q I M, .j44 G R L Q J K, .j44 G R L Q M O, .j44 G R M O J K, .j44 G R M Q J K, .j44 G R M Q J M,
  .j44 G R O Q J K, .j35 G R Q I L M, .j35 G R Q I M O, .j35 G R Q L M O, .j44 G S I K J R, .j44 G S I K K R, .j44 G S I O K R, .j44 G S I Q M R
]
private def spA94 : List (OrigSpec) := [
  .j44 G S J O K R, .j44 G S M O K R, .j44 G S M O Q R, .j44 G S M Q J R, .j44 G S M Q K R, .j44 G S M R J K, .j44 G S O Q K R, .j35 G S L I M O,
  .j35 G S L I M Q, .j35 G S L I M R, .j35 G S L J Q R, .j35 G S L M O R, .j35 G S L M Q R, .j35 G S L O Q R, .j35 G S M I L Q, .j35 G S M J Q R,
  .j35 G S M L O R, .j35 G S M L Q R, .j35 G S O I M O, .j35 G S O I M R, .j35 G S Q I L M, .j35 G S Q I L Q, .j35 G S Q I M O, .j35 G S Q I M R,
  .j35 G S Q I Q R, .j35 G S Q J M O, .j35 G S Q L M O, .j35 G S Q L M R, .j35 G S Q L O R, .j35 G S Q L Q R, .j35 G S Q M Q R, .j44 G T M O R S
]
private def spA95 : List (OrigSpec) := [
  .j44 G T M Q R S, .j44 G T O Q R S, .j44 G T O R R S, .j44 G T O S Q R, .j35 G T L I M O, .j35 G T L I M Q, .j35 G T L I O S, .j35 G T L Q R S,
  .j35 G T M I L M, .j35 G T M I L Q, .j35 G T M L O R, .j35 G T M L O S, .j35 G T M Q R S, .j35 G T Q I L M, .j35 G T Q I L Q, .j35 G T Q I M O,
  .j35 G T Q I M S, .j35 G T Q I O R, .j35 G T Q L O S, .j35 G T Q L Q S, .j35 G T Q M R S, .j35 G T S I L Q, .j35 G T S I M O, .j35 G T S I Q R,
  .j35 G T S J Q R, .j35 G T S L O R, .j35 G T S L Q R, .j35 G T S M Q R, .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M
]
private def spA96 : List (OrigSpec) := [
  .j35 I O L J L M, .j44 I Q L M J K, .j44 I Q L M M O, .j44 I Q L O J K, .j44 I Q L O J M, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O,
  .j35 I Q L J M O, .j35 I Q M J K L, .j35 I Q M J K O, .j35 I Q M J L O, .j44 I R J M J K, .j44 I R L M J K, .j44 I R L M M O, .j44 I R L O J K,
  .j44 I R L O J Q, .j44 I R L O K Q, .j44 I R L O M Q, .j44 I R L Q J K, .j44 I R L Q J M, .j44 I R L Q J O, .j44 I R L Q M O, .j44 I R M O J K,
  .j44 I R O Q J K, .j35 I R L J K L, .j35 I R L J K M, .j35 I R L J K O, .j35 I R L J M O, .j35 I R Q J K L, .j35 I R Q J K M, .j35 I R Q J K O
]
private def spA97 : List (OrigSpec) := [
  .j35 I R Q J M O, .j44 I S L O J R, .j44 I S L O K R, .j44 I S L O M R, .j44 I S L O Q R, .j44 I S L Q J K, .j44 I S L Q J R, .j44 I S L Q K R,
  .j44 I S L Q M O, .j44 I S L Q M R, .j44 I S L R J K, .j44 I S L R M O, .j35 I S L J K O, .j35 I S L J K R, .j35 I S L J M O, .j35 I S L J M R,
  .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K Q R, .j35 I S L M O Q, .j35 I S L M O R, .j35 I S L M Q R, .j35 I S L O Q R,
  .j35 I S M J K R, .j35 I S M J O R, .j35 I S M J Q R, .j35 I S Q J K R, .j35 I S Q J M O, .j35 I S Q J M R, .j35 I S Q J O R, .j35 I S Q M O R
]
private def spA98 : List (OrigSpec) := [
  .j44 I T L M J K, .j44 I T L O J K, .j44 I T L O M Q, .j44 I T L Q J K, .j44 I T L Q K S, .j44 I T L Q M O, .j44 I T L Q Q R, .j44 I T L S J K,
  .j44 I T L S Q R, .j44 I T R S J K, .j35 I T L J K O, .j35 I T L J M S, .j35 I T L J O R, .j35 I T L J O S, .j35 I T L J Q R, .j35 I T L J Q S,
  .j35 I T L J R S, .j35 I T L K R S, .j35 I T L M O Q, .j35 I T L M O R, .j35 I T L M O S, .j35 I T L M Q R, .j35 I T L M Q S, .j35 I T L M R S,
  .j35 I T L O Q R, .j35 I T L O R S, .j35 I T L Q R S, .j35 I T S J K O, .j35 I T S J Q R, .j44 J R L Q K M, .j44 J R L Q K O, .j44 J R L Q M O
]
private def spA99 : List (OrigSpec) := [
  .j44 J S L M O R, .j44 J S L M Q R, .j44 J S L Q K R, .j44 J S L Q M R, .j44 J S L Q O R, .j44 J S M Q O R, .j44 J T L M O R, .j44 J T L M O S,
  .j44 J T L M R S, .j44 J T L Q O R, .j44 J T L Q O S, .j44 J T L Q R S, .j44 J T M Q O R, .j44 J T M Q O S, .j44 J T M Q R S, .j44 J T M S Q R,
  .j44 J T Q S O R, .j44 K S L O Q R, .j44 K S M O Q R, .j44 K S M R Q R, .j44 K S O Q Q R, .j44 K T L M R S, .j44 K T L Q R S, .j44 K T M O Q R,
  .j44 K T M O R S, .j44 K T M Q R S, .j44 K T O Q Q R, .j44 K T O Q Q S, .j44 K T O Q R S, .j44 K T O R R S, .j44 K T O S Q R, .j35 L S M O Q R
]
private def spA100 : List (OrigSpec) := [
  .j35 L S Q M O R, .j35 L S Q O Q R, .j44 L T Q R M O, .j44 L T Q S M O, .j44 L T Q S M R, .j44 L T Q S O R, .j44 L T R S M O, .j35 L T M O R S,
  .j35 L T M Q R S, .j35 L T O M R S, .j35 L T O Q R S, .j35 L T Q M O R, .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T Q O R S, .j35 L T Q Q R S,
  .j35 L T S M O R, .j35 L T S M Q R, .j35 L T S O Q R, .j44 M T Q S O R, .j35 M T O Q R S, .j35 M T Q O R S, .j35 M T S O Q R, .j35 O T R Q R S,
  .j35 O T S Q R S
]

private def origSpecsA : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spA0) (.node (.leaf spA1) (.leaf spA2))) (.node (.leaf spA3) (.node (.leaf spA4) (.leaf spA5)))) (.node (.node (.leaf spA6) (.node (.leaf spA7) (.leaf spA8))) (.node (.leaf spA9) (.node (.leaf spA10) (.leaf spA11))))) (.node (.node (.node (.leaf spA12) (.node (.leaf spA13) (.leaf spA14))) (.node (.leaf spA15) (.node (.leaf spA16) (.leaf spA17)))) (.node (.node (.leaf spA18) (.node (.leaf spA19) (.leaf spA20))) (.node (.node (.leaf spA21) (.leaf spA22)) (.node (.leaf spA23) (.leaf spA24)))))) (.node (.node (.node (.node (.leaf spA25) (.node (.leaf spA26) (.leaf spA27))) (.node (.leaf spA28) (.node (.leaf spA29) (.leaf spA30)))) (.node (.node (.leaf spA31) (.node (.leaf spA32) (.leaf spA33))) (.node (.leaf spA34) (.node (.leaf spA35) (.leaf spA36))))) (.node (.node (.node (.leaf spA37) (.node (.leaf spA38) (.leaf spA39))) (.node (.leaf spA40) (.node (.leaf spA41) (.leaf spA42)))) (.node (.node (.leaf spA43) (.node (.leaf spA44) (.leaf spA45))) (.node (.node (.leaf spA46) (.leaf spA47)) (.node (.leaf spA48) (.leaf spA49))))))) (.node (.node (.node (.node (.node (.leaf spA50) (.node (.leaf spA51) (.leaf spA52))) (.node (.leaf spA53) (.node (.leaf spA54) (.leaf spA55)))) (.node (.node (.leaf spA56) (.node (.leaf spA57) (.leaf spA58))) (.node (.leaf spA59) (.node (.leaf spA60) (.leaf spA61))))) (.node (.node (.node (.leaf spA62) (.node (.leaf spA63) (.leaf spA64))) (.node (.leaf spA65) (.node (.leaf spA66) (.leaf spA67)))) (.node (.node (.leaf spA68) (.node (.leaf spA69) (.leaf spA70))) (.node (.node (.leaf spA71) (.leaf spA72)) (.node (.leaf spA73) (.leaf spA74)))))) (.node (.node (.node (.node (.leaf spA75) (.node (.leaf spA76) (.leaf spA77))) (.node (.leaf spA78) (.node (.leaf spA79) (.leaf spA80)))) (.node (.node (.leaf spA81) (.node (.leaf spA82) (.leaf spA83))) (.node (.node (.leaf spA84) (.leaf spA85)) (.node (.leaf spA86) (.leaf spA87))))) (.node (.node (.node (.leaf spA88) (.node (.leaf spA89) (.leaf spA90))) (.node (.leaf spA91) (.node (.leaf spA92) (.leaf spA93)))) (.node (.node (.leaf spA94) (.node (.leaf spA95) (.leaf spA96))) (.node (.node (.leaf spA97) (.leaf spA98)) (.node (.leaf spA99) (.leaf spA100)))))))

private def rsA0 : List (List Lit × List Cid) := [
  ([P M O S,N I M Q,P E I L,P I M O,P O S T],[a1,h I K,n I D,d R O,g G T]), ([P D G M,N F G Q,P B D F,N M O S,N I M Q,P B D G,P M O T,N D I M],[a3,a6,g L B,b A M,m R A,e O A,e A F,x6]),
  ([P D E I,P M O T,N I M Q,N G M Q,N M O Q,N M O S,N L M Q,P E I L,N D E J,N D E F,N F I R,P G J K,P F J K,P R S T],[b2,a3,a1,a6,a2,a5,a R D,f E I,a G Q,u9,g G T,i M F,i O D,v0,e7,g I I,u2,g L S,g S I,g I A,g L L,q4,l F E,b S D,j M M,j M O,e Q F,l L B,v1,h0,d A I,i A A,n M K,f O K,e E T,j B L,h D M,d E A,e A B,f S D,f S G,e O A,m T D]), ([P G I M,P D F I,P F I L,P L M O,P M O T,N D F J,N L M Q,P E G T,P A D E,P I M O],[a8,a1,c B R,g R M,h F O,m T D,c B Q,n7,c1,f O A,f G M,f Q R,h0,e K D,i O F,a M B]),
  ([P B D F,P E F G,N L M Q,P L M O,P M O T,N G Q R,P D F I,P F I L,N B E I,P F G I],[i M K,i K R,g O M,e A F,l L L]), ([P M Q R,P M R S,P R S T,P F I L,N I O Q,N M O Q,P E I L,N J K Q,P O S T],[a0,b3,b2,a3,a7,a1,a6,a2,a5,f E I,h J L,h L K,h O E,h R A,i7,n M D,b1,v0,e A S,e I A,n M J,l8,o2,d Q K,e L A,o8,f A S,h E S,g I F,e7,b S A,q4,n M L,d R O,d R R,g O F,h I M,m D S,m E J,b K D,g J B,d D K,j M A,n M M,c D D,e O A,h D D,u2,c D L,n M O,h0,d G S,u3,q5]),
  ([P F G I,N B D F,N L O Q,P I M Q,N D E J,P F J K,P L M O,P M R S,P R S T,P D F G,P E F G],[b2,a3,a7,a1,a6,a2,h R A,e K O,i8,h A G,q5,i3,g T O,n I G,a I D,j G S,j M M,h0,u9,f I B,d R Q,l L T]), ([N B D F,P F J K,N G O Q,N A O Q,N E O Q,N D O Q,P M R S,P R S T,N M Q R,N L O Q,N D E J,P L M O,P E F G,N F G J],[a8,a7,a1,a2,a5,d G S,e K O,e8,n M R,b M O,h1,i9,h M F,l A G,w1,v2,c1,i K M,j M E,h0,f G J,u9,l K G,d R Q]),
  ([N F G I,P I M Q,N L O Q,P B D F,P F G L,P F J K],[a8,a2,m6,h1,g J K,m O I]), ([P M R S,N L O Q,P R S T,N E O Q,N B O Q,N G O Q,N A O Q,N D O Q,N K M R,N I O Q,N M O Q,P O S T],[a0,b3,b2,a3,a7,a1,a6,a2,a5,f E I,e K O,j1,d4,b R B,n M Q,c O T,e8,e T T,d O G,e F K,e L A,o8,f A S,i Q S,g5,g I F,h4,e7,l8,q4,n M S,a I L,g J R,i M K,i O F,j G R,n I G,u2,j I A,j I D,j K L,l F E,m F M,j G O,l A S,n M T,x6,g M F,l S S,j K O,d A O,c D L,l O I,e A F,l L O,f L I,n G A,n L J,m S S,l S K,e A G]),
  ([P B D F,P E F G,P R S T,N M R S,N L O Q,P D J K,P F J K,N B O Q],[b2,a3,a7,a1,a6,a2,a5,c S T,j1,g5,e R R,f E M,g J R,i M K,i O F,j G Q,u2,j I A,j I D,j K L,l F E,m F M,j G O,n M T,x6,g M F,m K J,j K O,d A O,c D L,l O I,e A F,c G B,l L O,c G D,f L I,e A G,n L K,l S M]), ([P D E L,P I M Q,N L O Q,P D J K,N B D F,N D E J,P F J K,P L M O],[a7,a1,a2,e K O,g I I,l F E,t4,h0,u9,f I B,j K B,l L T]),
  ([P O Q R,N K M R,P R S T,P O S T],[a0,b3,a8,b2,a3,a7,a1,a6,a2,a5,g E Q,g T O,h B Q,h J M,h O F,h R B,h R K,h R L,j1,d4,f E I,n O A,b R B,c S T,n K B,e R R,f A A,e F K,e L A,o8,f A S,g I F,h4,e7,l8,q4,n O B,d G S,n O D,q5,j J A,j K L,h1,h0,l K K,w1,f G J,c1]), ([N F G I,P F J K,P R S T,P I O Q,P M O Q,P E F I,P E F L,P A B D,N D E L,P O R T],[a0,a8,a3,a7,a1,a4,a2,a5,h5,h1,e5,x7,g D G,h F L,w2,a R D,h T B,c1,v3,f G K,l M E,l M O,e3,j K B,d J K]),
  ([P E L O,P J K R,P D F I,P F I L,P A B D,P R S T,P O R T,P E O Q],[a0,a3,a7,a1,b L O,x8,w3,m E S,e3,f I M,j T F]), ([N L Q T,P L O R,P R S T,P L M O,P O R T],[a0,a7,a2,n L Q,n L L,b1,f F E])
]
private def rsA1 : List (List Lit × List Cid) := [
  ([N E L M,N B D J,P R S T,N D E L,P M O Q,P D F I,P F I L,P L M O,P O R T,N M Q R,P D G J],[a0,a3,a7,a2,j K J,b4,j K L,f B F,d J K,x8,n O I,h A K,d5,e3,d J M,w3,w4]), ([P F J K,N M Q R,P O R T,P M O Q,N D E L,P R S T,N B D F,P I O Q],[b3,a7,a1,a4,a6,a2,a5,j J A,l9,a G I,h5,h L A,d I E,e5,a I S,h0,d K F,j I R,v4,x7,n O F,a S F,q5,f J I,d G S,e7,x9,n O J,b J I,b L K,h J B,l Q T,n O G,d J K,f A T,n K I,n K M,e9,j T O,f I M]),
  ([P F I L,P K R S,N D E L,N B D F,P M O Q,P R S T,P A F I,P M R S,P D F K,P O R S,P D F L],[a0,a8,a1,a4,a6,a2,a5,a T F,h O J,h6,d I E,a R A,n K I,b5,h R I,f6,e T G,w5,j K G,h I I,h I M,l M O,e9,g O J,n K M,h T O,c0,j T F,f I M,c T T,h A D,e O B,h F L,m T R,t5,f K L]), ([N J K R,N F J K,N D E L,P R S T,N B D F,N K O S,N O Q R],[a0,b3,a8,a7,a4,a6,a2,a5,b S O,d G B,e S E,c L L,j2,b1,g6,b S M,c Q L,b S S,c O Q,b8,a F L,d I K,d I M,c Q D,n O L,c5,m0,b O K,h J I,h O B,n L Q,e O I,d D I,j O F,g7,m O L,c0,g D E,h F I,h T F,o9,d S B,g A E,l G A]),
  ([N A B D,P I L Q,P R S T,N K O R,P L Q T,P L M O,N B D F,N D I J],[a0,a7,a2,d0,j6,c J E,b1,g L J,j L R,j Q I,e T G,e T O,h R I]), ([P I L Q,P L Q T,P R S T,N K O R,P L M O,N B D F,N D I J],[a8,a7,a1,a6,n O O,c J E,g D E,h F I,h S F,c1,v5,f G M,m D Q]),
  ([P L M O,N F I L,P O R T,P R S T,N M Q R,N B D F,P D F J,P L O Q,P J K Q,P M O Q,N D E L,P L O R],[a0,b3,a8,a3,a1,a4,a6,a2,i5,n O I,j J E,c7,h O S,c5,j2,b4,n O Q,b O K,e R J,f9,d5,g E M,w3,v3,e T K,e O K,i K E,b L M,n8,j K F,j K G,j O E,e S K,e S O,d0,h R I,w4,l Q A,h T J,e S T,d J M,i1,n G M,h S R,l J Q,f T R,a Q L,c1]), ([N E I L,N D E K,N B D F,N A G I,P F K O],[a7,a1,d R K,l G I,h S F,a O M,d0]),
  ([N F I L,N M Q R,P O R T,P R S T,N D E L,N B D F,P D F J,P L O Q,P J K Q,P M O Q,P L O R],[a0,a8,b2,a7,a1,a4,a6,n O R,i3,b R G,h O S,e G I,y0,f E J,a R T,g B T,h A T,h F D,h L M,c1,n M E,e S B,e T O,n O S,l M M,f G K,g G M,d0,m T T,j O T]), ([P I M Q,N D E L,P R S T,P O R T,N B D F,N K O S,N O Q R],[a0,b2,a3,a7,a4,a2,a5,h R A,i8,c7,h O S,b4,b1,d I E,i3,c Q I,b8,c K Q,n O K,m7,o8,n O M,x8,n O T,a T G,h6,a T F,b5,n O I,h A K,f9,d5,e3,e T K,j7,w3,j G A,b L M,n8,j K F,j K G,j O E,e S K,e S O,d0,h R I,w4,e S T,d J M,n G M,a J L,f J O]),
  ([P L M T,P A B D,P I L M,N B D F,N D E K,P F K O],[a8,a1,a6,g D B,h F F,n O S,c1,m D O,f G M]), ([P A B D,P L Q T,N B D F,N D E K,P F K O,N G M Q,P R S T,P I L M],[a8,a3,a1,a6,a5,n Q B,a B A,h6,n L I,e R J,g D E,h F I,m T J,n O S,t5,l K A,f K I]),
  ([N A B D,P J K R,P R S T,N B M Q,P L O Q,P F K O,N D E L,N B D F],[a0,b3,a3,a7,d0,j J E,j O F,j Q I,j6,n8,j G I,w3,e3]), ([N D E L,N B D F,P R S T,N K O S,N O Q R,P O R T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,n Q A,i8,b1,e8,n B K,b8,g E O,g T M,h J L,h O E,i7,e M B,g7,c K R,a M Q,i5,e5,j B F,b5,n O M,h6,n Q E,n Q D,e R K,i K L,l Q L,n O S,c1,l K A,f G I]),
  ([N L Q T,N E L Q,P M O Q,N D E I,P R S T,P E I L,N K L Q],[a0,a3,a4,a2,a5,m D K,n K F,n L R,c K J,d R T,b J M,e3,e F M,e S E,j K B,e5,m1]), ([P K R S,P I M Q,N E L T,N D E I,N I L T,P R S T,N K M Q,N K M S],[n G T,c I R,n K J,d R I,c I S,m E K,b J G])
]
private def rsA2 : List (List Lit × List Cid) := [
  ([N J K R,N E L Q,P M O Q,N D E I,N E L T,P R S T,N K M Q,N K M S,P A B D,P A G L,P L O Q,N E L M,N D E J],[a8,a3,a1,a4,a6,a2,a5,d S B,l I A,i5,g D Q,i7,l D T,e8,f G G,c1,m E F,n Q I,e F M,e S E,j K B,e5,m1]), ([P E I M,N J O R,N D E M,N B D F,N E L T,P O R T,P R S T,P I M Q,P M O Q,N E L Q],[a4,a5,m E K,m1,f6,e5,m E M,n M E,m7,e S T,j O L]),
  ([N I L T,P J K R,N F I O,N B D F,P R S T,N D E I,P O R T,N D E M,N E L T,P I M Q,P M O Q,N E L Q,N J M O],[a0,a4,c7,n G M,n Q K,d R M,n I B,e S K,f E B,y1,n I J,m7,m K I]), ([P A B D,P E I L,N B D F,P R S T,P O R T,N O Q R,N K M S,P D E L],[a0,b3,b2,a3,a7,a1,a4,a2,a5,h7,i8,a I D,u9,f I A,f I D,u3,u4,h O S,b4,n A M,b1,d I E,b I T,l F J,c Q I,b J F,b8,f G R,d R E,f G T,h Q Q,d S Q,b L F,n Q G,f J T,m E I,f9,d5,n Q J,c M A,e3,n D I,g E M,n L I,j T T,a G F,m E G,b5,n A T,a G D,i7,i E I,e8,n Q L,b K A,b K B]),
  ([P I M Q,P J K R,P B D I,N D E I,P R S T,N O Q R,P D F K,P D I L,P D E L,P O R T],[a0,b2,a3,a7,a1,a4,a2,h R A,i8,x8,b1,i3,g I K,b8,g L F,l J A,b5,q6,n O I,f R S,g L J,f9,c0,e3,e T K,g7,j7,w5,j E L,m1,j Q L]), ([P J K R,P B D I,P D I L,P R S T,P J K Q,N D E I,N O Q R,P D F K,P D E L,P O R T],[a0,a3,a5,n Q O,e8,g T M,i7,j G I,n A T,e3,g L G,n L I]),
  ([P I L T,P D F K,P R S T,N A B D,N K O S,N O Q R,P D E L,P O R T,P D F J,P D F G,P E I L],[a0,a8,b2,a7,a1,a4,a6,a2,a5,a R B,c K E,g G T,h O S,h A G,b1,g I M,c Q I,q0,b8,l J A,a Q T,q6,t4,a Q S,l I M,j6,o8,n Q Q,d S B,e O I,e S E,l I S,c Q L,n K E,n K I,a Q G,f R M,d A I,l I A,g K O,h R I,f6,e T G,w5,j L J,l M O,h F L,m T R,c1,f R E]), ([N D E I,N J K R,P D E L,P M O Q,P D I L,N I L T,N K O S,P R S T,N E L O,N A B D,N D E F,P D F J,P D F G],[a0,a8,b2,a4,a6,a2,a5,l J A,h O J,n A M,a Q T,q6,j I K,c O Q,t4,l I M,d G B,e S E,a F K,c Q D,c Q L,n G T,n K E,n K I,n I G,c J O,d R Q,b5,h R I,f6,g O E,h I I,l M O,m1,d B A,n K M,f R S,c0,n K F,g B I,e M S,e O B,h F B,m T R,t5,f K L]),
  ([N J K R,N I L T,P M O Q,P R S T,N K O S,P D F J,P E I L,P D E L,N E L O,N A B D,N D E F,P D F G],[a0,a3,a1,a4,a2,a5,a R B,h R L,a I D,n Q S,e M I,g G Q,o3,b5,c0,i5,g L R,g7,i7,j M M,e8,b S O,e S E,g I B,b S M,n K M,d Q G,n I A,l G O]), ([P E I L,N B D F,P O R T,N O Q R,N K O S,P R S T],[a0,a3,a7,a1,a4,a6,a2,a5,n Q F,i8,l9,a G I,c7,h O S,b4,b1,a I D,a R B,g I K,d K F,c G O,c Q I,c O Q,b8,l I L,n Q M,e Q S,a B E,c T T,h0,d0,d A F,c G R,n Q R,h Q Q,n Q T,c I A,c M A,x8,n D I,n G S,g M B,j R D,j6,n Q Q,g G Q,o3,g I D,i O D,n A T,f9,c0,d5,e3,i7,g7,f B R,g M D,g S M,j7,e M A,e8,e T K,j Q T,l A A,a M M,j E L,w6,i S G,j Q L,a O M,j G B,w2,n I B,j L J,l D M,f A D,f B D,l A B,q7,n I J,i R T,m O R,e O S,y2,l R M]),
  ([N I L M,N B D F,N E I L,P R S T,P M O Q,P O R T,P E F J],[a0,b3,a3,a7,a1,a4,a2,d K S,e K K,e K L,y3,h R L,e K Q,l G G,h O S,b4,a G M,i7,n O I,e S S,g L E,e S O,c L S,n O Q,e K S,l K R,f9,d5,g E M,j7,e M A,e T K,i1,i K E,a M M,l E B,h T J,i S G,d0,a O M]), ([N I L Q,N B D F,N E I L,P I L M,P R S T,N O Q R],[a0,a3,a7,a1,a4,a6,e K S,e K O,c0,j7,n L I,e M B,g7,a M O,g D B,i T T,n O S]),
  ([P L Q T,N A B D,P R S T,P L O R,P D E L,P I L M,N K O R,N O Q R,P D F K,P I L Q,P B D I],[a0,b2,a3,a7,a4,a6,a5,g L J,c J B,j8,j Q I,f6,g7,e T O,n B K,n M E,h M E,h L M,i3]), ([N A B D,N E I L,N K O R,P R S T,P D E L,P I L M,N O Q R,N B D F],[a7,a1,a R E,d0,n R D,e K Q,a G I,a G Q,n R E,n L Q,e T O,l G I,a O M,a O O]),
  ([N B D F,N O Q R,P R S T,P O R T,N K O S],[a0,a3,a7,a1,a4,a6,a2,n Q F,n R A,l9,h O S,b1,a R E,i M B,b8,x7,h5,d K G,n R B,n R D,n R F,f I A,h S F,g B T,i K L,e M G,g E O]), ([P A G I,P I L Q,P R S T,P I L M],[b2,a3,a6,g B T,i K L,i3,g E O])
]
private def rsA3 : List (List Lit × List Cid) := [
  ([P M Q R,P I L Q,P R S T,P O R T,P I L M,N J Q R,P B D F],[a8,a3,a7,a1,a4,a6,a5,g E O,g T M,h J L,h O E,h R A,c J B,j8,d6,h6,j G K,l Q L,e I A,e5,b M Q,i6,m0,n7,i0,c1,n9,i K I,m8,y4,c4,a D R,l J T,f R A,m M F,m T I,m T K,n L G,i T I,e D J]), ([N E G Q,N D F J,P O R T,P I L M,P L M Q],[a0,a7,a1,a4,a6,a5,l M M,c J B,c7,g R B,h L M,e G T,e5,c I E,n9,l2,c4,l G G,l M G,o0,n J M]),
  ([P L M Q,P I L M,P O R T,P B D F,P R S T],[a0,a8,a7,a1,a4,a6,a5,c J B,c7,g R B,h F D,h L M,y5,e G T,f6,e5,c I D,i0,c1,n9,n M E,e B I,n R K,c4,e S B,g G M,h E E,m T O,m T T,n J F,l F M,o0]), ([P I L M,N J Q R,P B D F,P R S T,P O R T],[a8,b2,a3,a7,a1,a4,a6,a5,n R L,c J B,j8,h6,i3,e G T,e5,c B B,n R J,e R J,v3,n L I,g R E,h F F,n9,i0,o9,c4,y4,g A B,l J O]),
  ([N E G I,N J M Q,N D F J,P R S T,P E F J,P I M Q,N A L Q,P A D E,P E G L,P F J M],[a8,a3,l D L,c1,f Q R,i J I,m T E,m T G,n J Q,l R E,e B S]), ([N I M O,P G J O,P B D F,N G I M],[a4,a6,a5,e M T,m M S,m G J,x6,d T J]),
  ([N I L T,P F J R,P I O Q,P E F J,N A L Q,P A D F,N E I M,P R S T,N F M O,P I M O,P O R T],[n I B,e D G,f A D,i D D,n I J,i J R,l R L]), ([P D F G,N E I M,P D J M,N D J K,P E I L,P I L T,P B D F,N A E G,N B E G,P A D F],[h R S,h R M,c9,f K S,i Q A]),
  ([P I L T,P F I L,N A E F,P D J M,P M O Q,N E L Q,P E I L,N E L O,P G J M,N B E F,P E F J,P B D F,N D J K,P F G I],[a4,a6,a5,g J R,h D D,e A R,j K T,b D B,d A M,m1,l I S,f K S,x9,i Q A,h R Q,c9]), ([N I L T,N A L Q,P E F J,P A D F,P R S T,N F M O,P O R T,N E L Q,P B D F,N G I M,N O Q R,N D F J,P I J R],[a0,a4,a5,f A B,n G S,c7,b R O,e B S,n G M,e S A,b T G,l O O,f B I,n R Q,m1,n R R]),
  ([N D F G,N A E F,P D J M,P M O Q,N E L Q,P E I L,N E L O,P G J M,N B E F,P E F J,P B D F,N D J K,P I L T,N G L M],[a8,a6,d T S,m6,c5,n R T]), ([N F J K,N D F J,P E F J,P R S T,P O R T,N O Q R,P B D F,N I L Q,N D E F],[a0,a3,a7,a4,a6,a2,a5,a T S,m8,e B D,e B E,a O J,i8,b4,b1,q1,a D R,c G S,c I A,e3,b8,h Q Q,g E M,j7,w3,v3,d5,y4,n R M,n8,c F L,i1,l2,i J O,j E S,l J O,l K L,b5,n A T,b E L,l O M,e1,i7,l O Q,y6,e8,f B F,n R O,l O S,n S A,f T R,g M O,n S B,f S D,n R S,e M T,m1]),
  ([P F J K,N I L Q,P R S T,P B D F,P M O Q,P L M O,P L M Q,P E F J],[a0,a3,a7,a4,a2,a5,y7,h E D,l I M,h5,l F E,n8,g O J,h J B,w3,i M K,n K M,e3,g5,e F M]), ([P I L T,P D F J,P B D F,N D E F,N M Q R,P L M O,P M O Q,P R S T,N I L Q],[a0,a8,a3,a1,a6,a2,a5,c R D,i0,j2,c B M,b4,f9,e8,g6,w7,f M J,c B L,d5,e T K,a T E,g J R,c5,e R J,b O K,g S M,j7,w3,e O K,a M M,j F O,i S I,e S O,j F R,l Q A,i L A,g M O,c1,l D M,g G B,j9,l J Q,h S M,i1]),
  ([N B L Q,N J M O,P R S T,P L M O,N J O R,P B D F,P D F J,P M O Q,P L O Q],[j G D,a M O,i S I,j A D,e S K,e S T,h R I]), ([N I L Q,N D E F,N K O S,P O R T,P R S T,P E F J,N O Q R],[a0,a3,a7,a4,a2,a5,n R G,i8,c7,h O S,c0,b4,b1,c Q I,m2,b8,b Q S,d5,e Q S,c G R,h Q Q,n R M,b5,i5,i7,n S E,n S D,n S F,n G M,n S G,j7,e3,e S E,c Q L,n K M,h R I,n I A,f6])
]
private def rsA4 : List (List Lit × List Cid) := [
  ([N I L T,P I L Q,P B D F,P R S T,P L M O,P O R T],[a0,a7,a2,a5,c K K,b4,n O I,m2,m0,x8,b Q S,y8,e A K,g5,n G T,e F M]), ([N J K R,N D F J,P M O Q,P L M O,P B D F,P I L Q,P E F J,P R S T],[a7,a4,a2,a5,e B E,h E D,l F E,h5,h J B,y8,n K M,g5,e F M]),
  ([P G L M,P L O R,P R S T,P L M O,P O R T],[a0,a7,a2,e1,h M S,b1,h O B,f F E]), ([N D F J,P I L Q,P E F J,P O R T,P M O Q,N M Q R,P B D F,N I L M,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,c7,b5,d6,m O A,b4,h O J,n S J,n S K,i6,h Q Q,c B M,x8,y4,c B L,n O I,n S L,c F R,h F I,o9,c1,g A E,g G M,l D R,b T D,l2,c M I,h Q I,l M I,f F E,o0,h Q O]),
  ([P I L Q,P E F J,P O R T,P B D F,P R S T,P M O Q,N M Q R,N I L M],[a0,a8,a7,a4,a6,a2,a5,n S M,b5,g6,i0,a T E,g R G,y8,n O I,m0]), ([P E F J,P O R T,N K O S,P R S T,N O Q R],[a0,a3,a7,a1,a4,a2,a5,n R G,i8,h O S,b4,b1,g6,c Q I,m2,b8,b D O,b Q S,e Q S,c G R,h Q Q,n R M,b5,i5,i7,n S O,n S E,n S I,o8,l8,i L M,e R J,j G A,j7]),
  ([N F I L,P D E F,P O R T,N E J K,N B L Q,N M Q R,N G L M,N I L Q,P F J M,P M O Q,N I L M],[a1,a6,a5,f D B,e G S,m I K,m I M,c5,e8,a M M,n9,e L K,d1,e G L,i S B,j F O,i S F,e J A,e M T,j3,n I B,h R R,f M J]), ([N E G I,P E J M,P F I L,P I L T,N E J K,P A D E,N B F G,N A B G],[a8,a5,o9,c1,a B R,h R O,d B B,f M D,i Q O]),
  ([N J M Q,N A B G,N D J K,P D E F,P F I L,N E J K,P I L T,N B L M,N M Q R],[a8,a1,a6,a5,g T Q,y6,e L K,f B F,i S B,i S F,l D F,b E A,j3,h R R,m3,g Q G,n S S,o4,g M O,m D M,q8,d A S,f G F,f K S,c9,i Q A]), ([P J M Q,P I L T,P F I L,N J M O,N F J K,N F L Q,N E F L,P F J M,N B L Q],[a1,a5,l J G,j F L,b Q K,i1,d B L,i L F,f M D]),
  ([P I L T,P D E F,N D J K,N G I M,P F I L,N E J K,N B L M,N M Q R,N J M O,N F J K,N F L Q,P F J M,N B L Q],[a8,a1,a6,b R M,b R L,g F L,n T A,y6,n S T,f M J,i R A,c9,f F R,f G F,m3,m D M,g B K,c1,h R T]), ([N F J K,N I L Q,P O S T,P O R T,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,b Q G,h O S,h O T,b4,b1,c O M,n O E,c Q I,i8,b8,n R G,n S Q,e Q S,o8,d5,b E I,c4,e I I,c G R,e I J,b E G,e I T,e3,n D I,h Q Q,g E M,j7,h L J,v3,e I O,n R M,a M O,j E F,c F L,j E E,b5,n A T,q1,m8,a M L,e1,i7,i S B,n S R,e J D,l8,i J L,e G T,j G B,w2,n T B,n I B,e D G,e L G,f B D,f E B,m I F,i R Q,l D F,n I J,g E S,j3,m3,m J R,e J O,m O R,f Q K,y2]),
  ([P D E F,N B L Q,N M O S,P R S T,P D J M,N I L Q,P M O Q,P I O Q,N D E K,N K R S,N I O R,P F I L],[a0,a3,a1,a2,a5,l8,e I B,e I E,h4,c K T,j F K,a R L,e L B,i Q L,q2,e3,i2,c9,h L J,f G A,l J I]), ([P J K R,P E F I,P I O Q,P R S T,P F J K,N I O R,N I L Q],[a0,a3,m K I,e3,l O L,w3]),
  ([N B L Q,N O Q T,P R S T,N I O R,P B D F,P F J K,P M O Q,P L M O,P L O Q,N I L Q,N M O S,P D J M,P E K O],[a0,b3,a7,a1,a4,a6,a2,a5,a M O,t6,g K A,h5,c0,m9,g6,i T T,e R R,n K M,c K Q,n T E,g4,n T F,d O I,e F M,f A T,g5,e7,f I T,i M K,i O F,a S L,q4,g O J,g S F,d A I,j K L,j L Q,j E A,j E J,m1,w2,i Q E,j K B,h1,j F E,j D S,x6,l R K,j O Q,e A G,l M T,m S T]), ([N E L Q,N D F G,P R S T,N O Q T,P E F G,P F G O,N L Q R],[l O J,l S M,m S T,e A G])
]
private def rsA5 : List (List Lit × List Cid) := [
  ([N D F G,P E F G,P R S T,N E L O,N I L Q,P I M O,P L M O,P O R T,P D E L,N O Q T,N L Q R,P M O Q],[a0,a8,a1,a4,a6,a2,a M S,f4,c T G,v6,e3,m6,a I D,c0,h O J,a O A,h O T,g M F,a I B,n K M,f F E,n S I,e F M,d A O,j K O,j O Q,h D L,n T I,f L L,n G E,n L Q,m S R,l S L,e A G]), ([N I L T,N I L Q,P R S T,P O R T,P O S T],[a0,a3,a7,a1,a4,a6,a2,a5,n T D,u2,h O T,c0,b4,b1,h5,e5,n D Q,v4,n I B,n I D,n O E,f F E,e M B,i8,b8,n R G,n S Q,n I J,d5,n I A,e F S,n K M,n T G,j7,e3,e F M,e L B,f A T,g5,h4,e7,i M K,i O F,l8,g O J,g S F,v1,q4,j K L,m F M,f R O,n T J,x6,g J L,h1,w2]),
  ([N L Q R,P I Q T,P M O Q,P R S T,N D F I,N I L Q,P I M O],[a0,a4,a2,a5,c K F,e A O,v6,e3,c0,b4,a T K,v7,g5,n D K,d5,e D G,d E G,d J K,e F M,c I T,e F S,n K M,n G T,q2,g Q T,f M D,i B L]), ([N E F I,N J M Q,N D J K,P F I L,N A B G,P I L T,N B L M,N M Q R],[a2,a5,w8,h4,n S T]),
  ([P B D J,P D J M,N E F J,P F I L,N D J K,N B L M,N M Q R,N G I M,P I L T,N E I M,N B L Q],[a6,i R A,i Q A,j E O,f M J,n T M,b D R,g M J,x7,d A O,f K S]), ([P D J M,N E F G,P I L T,P F I L,N M Q R,N F L Q,N A F G,P B D F,N E F J,N B L M,N G I M,N E I M,N B L Q],[a0,a8,a1,a6,a2,a5,b R M,g J R,g6,b R L,g5,n T O,c9,f J G,h R T,j S O,c1,f B F,m D M,j K T,f G F,q4,g4,e7,f T L,x9,h R Q]),
  ([P E F I,N J M O,N D G K,P I L T,P J M Q,N F L Q,N E F J,P B D J,P F I L,N E F G],[f T L,g M J,d E O,h S Q,m J S,l3,e E D,i K T]), ([N I L Q,P O R T,P R S T,P O S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,n T D,n T K,h O S,h O T,c0,j2,b4,b1,g6,h5,e5,c K I,m2,c O M,b R M,v4,b Q S,n O E,b R L,f B R,i8,b8,n R G,n S Q,c F A,i5,d5,g J R,i7,j I M,j L A,n T L,j7,w3,h L J,v3,a M M,m1,w2,h1,g B K,g Q G,h D D,n T Q,d J M,y6,n T R,g4,g F L,l J G,i1,a Q R,i L E,g G T,m J S,q8,e J T,b G K]),
  ([P L Q T,P D E F,P I L Q,P F I L],[a8,a1,a6,m M G,h J S,g F B,m3]), ([N E F I,P O R T,P R S T,N K M S,P I L Q,P B D F,N I L M],[a0,a7,a1,a4,a2,a5,e G Q,b5,b4,w8,h4,y8,n T T,j L B,n O I,e K Q,x8,o3,d S B,a Q R]),
  ([P F I L,P L M O,P R S T,N K M S,P O R T,P E F I,P I L Q,P B D F],[a0,a7,a2,a5,h D R,y8,n O I,v7,g5,c J T,x8,c J K,e F M,n L O,c Q D]), ([P O R T,P O S T,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,n T S,h O T,b1,c J Q,m O A,c O Q,h R B,h Q Q,n R G,n S Q,n R M,b5,o A A,o A B,m0,m F O,n O I,c4,g R G,n9]),
  ([P L M O,P I L Q,P L Q T,P E F J,N F J K,P D F I,P R S T,P M O R,P L O Q],[a0,b3,a8,a3,a7,a1,a4,a6,a2,h A K,i5,h O I,h Q S,h R K,c J E,d6,g D E,g R G,h B D,h F I,m T Q,b4,d M A,i7,y9,c S M,i6,z0,n7,b A J,b F L,c1,n0,n D S,f M R,b A I,b F K,g G M,n O Q,l M S,a I L,h S G,i0,i O I,g L J,l2,q1,y3,l M G,c9,a R B,g O B,y6,d T A,d B A,i Q F,f L L]), ([N D F J,P E F J,P O S T,N E G Q,P I L M,P R S T,N E G M,N J M O],[a0,a8,a3,a7,a4,a6,l2,c7,l E I,l M G,c I D,e J G,e B I,h Q Q,l E G,y4,l J T,h O E,f D O,h L M,l M M,n J O,l G G,e B Q]),
  ([P I L Q,P L Q T,P O S T,P R S T,N F J K,P D F I,P E F I],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,o A D,h A K,h O I,h Q S,f7,d6,g D E,g R G,h F I,m T J,m T Q,b4,b1,c T M,e L Q,i6,z0,n7,n9,c1,g8,n0,f M R,c4,g G G,g G M,n D S,e T O,i O E,o A E,y0,o A F,i0,n O S,l K A,l M M,h O E,i3]), ([P I L M,N B D F,P L M T,P F K O,N D I J,N D E K],[a7,n Q B,d0,j6,j Q I,g L G])
]
private def rsA6 : List (List Lit × List Cid) := [
  ([N A B D,N E G O,N G L Q,P F K O,P M O Q,N D E K,N B L Q,P I M Q,N B D F,N D I J],[a0,a1,a6,a2,d0,j6,h O J,a O M,b0,j E L,b T L,q7,j Q L,l D M,w2]), ([N E G L,P E J M,P E F J,N G L M,N G L Q,N M Q R],[l D R,l J Q,e S O]),
  ([N E G Q,P E I L,P O S T,N F G I,N M Q R,N E L Q,P D F J,P E F J,N G L M,N G L Q,N J M O,N A I J,P F K O,P M O Q,N D E K,N B L Q,N B D F,N D I J,P G O Q,P G J Q],[a0,b3,a8,a1,a6,a5,b I M,b G O,h7,b M O,e8,b I T,i9,o A J,e2,u9,f G R,i1,o A K,f G G,c1,j J L,b F R,e S L,e S O,d R M,j R F,n I D,d J M,f T R,h S R]), ([P A B D,P E G I,N E L Q,N J M O,P I M O,P O S T,P G J M,N M Q R,P D F J,N E I M,P E I L],[a1,a6,u9,y1,e S L,e S O,n I D,l Q A,f T R,m E F,h S R,u3,d J M,w4]),
  ([P E I L,N B D F,P G O R,N B L Q,N G L Q,P F K O,N D E K,P R S T,N D I J,N E L Q,N J M O,P O S T,P G J M,N M Q R,P D F J,N F G I,P E F J,N G L M,N A I J,P G O Q,P G J Q],[a8,a3,a1,a4,a5,h O F,c L M,b M O,e8,w9,b T L,o A L,j D R,c1,l O S,e M T,m1,o A M,d0,j J M,w5,l Q D,g G T,e Q M,n I D]), ([N B D F,N I L Q,P R S T,P O S T,N F I L],[a0,a8,a3,a7,a1,a4,a6,a2,a5,n T S,e R J,b R G,j1,l9,h5,c0,c5,j2,b4,b1,c T M,n M G,g E M,j7,h B O,w3,v3,n L I,b R F,m7,d K G,d1,b O K,e M B,g7,b8,a G F,a M O,b B O,c F L,b Q B,e M O,d5,i G S,i T T,j R D,e Q Q,e Q R,h Q Q,e O K,o A I,e O R,y0,e R B,e1,i7,e8,o A O,q8,l K O,o A K,o A J,i1,h T J]),
  ([P A B D,N F M O,P O S T,N E L Q,P B D F,P R S T,N A L Q,N F I L,N G L Q,P L M T],[a0,a3,a7,a1,a4,a6,a2,a5,o A D,z1,e G R,j1,a B A,h5,c5,b4,f A E,n M G,h S G,f F S,a G F,c F L,a A T,d L S,e A A,c S M,g D B,i K A,c4,i G S,a I G,h R S,y0,e R B,d5,h T J,h T K,f J I,a G D,e1,i7,i1,l2,i E J,e8,o A K,l O M,e D I,i K B,n R O,e D Q,f T R,n I D]), ([N I L T,P B G I,N B L Q,P A D F,N A L Q,N F M O,N F G I,P I M O,P O S T,P R S T],[a3,a5,n I D,o A D,u2,b M O,e D I,f A E,n M G,e O F,e Q M,c S M,i J G,j F T,i B M]),
  ([P E F J,P D J M,N D J K,P B D F,P A D F,N B L Q,N A L Q,N F M O,N F G I,P O S T,P R S T,N E L Q,P B D J,P I M Q,N D F J,N J M Q,N I L Q,N G L Q],[a8,a3,a6,o A D,a O J,e B K,c J F,c J I,m6,h R A,f A E,a O L,y3,u5,c S K,a D R,l D R,n R O,l O S,e M T,i R A,m1,o A S,f T R,g M O,n R S]), ([N D F J,N M Q R,P R S T,N I L Q,P O S T,N F I L],[a0,b2,a3,a7,a1,a4,a6,a2,a5,n T S,e G S,e R J,o A Q,i3,h5,c5,b4,b1,e8,n M G,g E M,j7,w3,v3,n L I,a T S,m8,d1,b8,a M M,e A A,e G M,q1,m I F,d5,o A R,l2,c9,m I D,y6,e L K,o A T,i S F,b E I,c4,b E G,a M R,n9,i S B,j3,q7,j F O,e J B,h R R,e J J,f M J,n I D]),
  ([N M Q R,N I L Q,P R S T,P O S T,N F I L],[a0,a8,b2,a3,a7,a1,a6,a2,a5,n T S,e R J,o A Q,o B A,i3,c5,b4,b1,e8,n M G,j7,i0,c J J,d1,c I F,b8,a M M,j E E,j F O,y0,h Q Q,d5,i S I,i T A,e M T,e I O,e S L,i L M,n I D,n S F]), ([N I L Q,N F I L,P R S T,P O S T],[a8,a3,a7,a1,a4,a6,e G S,e R J,o A Q,o B B,h5,c5,v3,n L I,i7,d1,e Q F,e R B,e M O,g R E,h F F,h Q Q,n9,i0,o9,c4,y4,g A B,l J O]),
  ([P M Q R,P E F J,P O S T,P L O S,N D F J,N L Q T,P I L Q,P R S T],[a0,b3,a8,a3,a1,a6,h7,g E O,h J L,h O E,d6,m O A,h Q F,l Q L,i6,h Q Q,e B I,o9,c1,y4,l Q J,i K K,l J T,n J K,g G G,e B Q,m T L,l F R]), ([P I L M,N E G L,N D F J,P E F J,N J L M,P O S T,P L O S,P D E G,N E G M,P R S T,N J M O],[a1,a6,o A F,g G M,m T O,n A A,n J G,l F R,e B Q]),
  ([P D E G,P E F J,P I L Q,P B D F,P D F I,P R S T,P L O S,P O S T,N D J K,N D F J,N J L M,P G M Q,P A D E],[a0,a3,a7,a4,a6,a2,a5,y8,o A D,a O J,f Q S,d6,b4,b1,h5,n M G,i6,z0,g8,m8,b8,f Q O,n D S,i1,l2,o B F,b E L,l D R,y0,y3,h M T,m Q L,m9,f R B,g E G,l M K,l M O,i J A,e D I,i D D]), ([P E F J,N D J K,P R S T,P I L Q,N L Q T,P O S T,P D F G,P B D F,P A D F,N D G I,P D F I,P L O S,N D F J,N F G M],[a0,b3,a8,b2,a3,a7,a6,a2,a5,o A D,f S J,o B E,h7,e D K,j I L,d6,b1,n M G,i9,i3,h Q F,a D R,z0,g8,b8,e B I,n D S,h E E,o B G,c1,f T O,g M L,h F D,h R S,h R M,y0,c9,n L M,e F T,e Q M,m9,i O S,h F L,l T J,i R A,f L R,j B T])
]
private def rsA7 : List (List Lit × List Cid) := [
  ([N D F J,P E F G,P R S T,P O S T,P I L Q,N F J K,P E F I,P D F G,P D F I,P L O S,N F G M,P B F G],[a0,b2,a3,a7,a1,a6,a2,a5,o A D,a T S,m8,m7,o A G,d6,b1,n M G,q1,a E G,z0,g8,b8,f S R,o B I,c4,a O B,g F E,n9,o3,m K O,j G K,g T M,e8,i3,g I B,g R B,e K K,n L M,e J B,e K T,j L E,z2]), ([N E F J,P D F J,P R S T,N L Q T,P O S T,P L O S,P I L Q,P E F G,N F J K],[a0,a8,b2,a3,a7,a1,a6,a2,a5,t4,o A D,d K G,c4,l B S,d6,b4,b1,n1,n M G,l9,i K Q,a Q T,z0,g8,j G K,b8,g K L,o3,n D S,g T M,e I J,e8,i3,i S I,j L I,g I B,g R B,z2,e K K,e K T,g T G]),
  ([P B D F,P D F J,N L Q T,P O S T,P R S T,P I L Q,P B F G],[a0,a8,b2,a3,a7,a6,a2,a5,o A D,a I G,i0,d6,b4,b1,g6,n M G,g K L,j G K,g R T,g8,a T E,b8,g T M,n D S,y8,i3,g R B,y0,n L M,m9,e S L,z2,j L I]), ([N I L M,P D F J,P I L Q,P R S T,P E F J,N L Q T,P O S T],[a0,a3,a7,a1,a4,a6,a2,a5,o A D,b5,d6,b4,b1,n M G,n L M,z0,g8,b8,m9,n D S,e S L,y3,o3,y1,l M O,l T L,h G S,g J G,m Q K,j T J,j L I]),
  ([P L M Q,P A D G,N B D F,P L O S,P O S T,P I L M,N A G I,P E K L,P F K O],[a8,a1,a6,j8,g R B,h F D,c B B,n7,c1,f S T,f M L,i O E,n O S,l M M,f G K,g G M,d0,n A A,j Q D]), ([N L M Q,N B D F,P R S T,P L O Q,P F K O,P J K R,P I L Q,P M O Q,N L Q T,N A G I,P E K O,P J K Q],[a8,b2,a3,a1,a6,i3,g T M,h J L,h O E,a M Q,l Q L,j B F,c1,n O S,t7,l K A,b J M,f G I,j G F,n Q E]),
  ([N F I L,P O S T,P R S T],[a0,b3,a8,b2,a3,a7,a4,a6,a2,a5,o A D,o B D,d M A,z1,e G R,j1,e R G,n A Q,h O T,h5,c5,n A M,b1,c T M,n M G,d6,o A G,d1,c I O,c Q L,b8,z0,a L D,a S I,b B T,b M O,h Q R,e S E,n0,o B J,o8,e M D,e T O,o B K,o B L,b L D,o B M,n R I,o B Q,h A T,o B O,v2]), ([P I L Q,N B D F,P R S T,P O S T],[a0,a3,a7,a1,a4,a6,a2,a5,o A D,o B R,l9,a G I,d6,b4,b1,d I E,h6,d K F,z0,g8,a T G,f S J,h A K,j I R,j T F,b5,l O K,n D S,a T F,x7,a I F,g J G,n L M,o3,g M E,l T B,m9,e S L,l B I,l T L,y1,j K B,a E L,h0,d E I,f I D,f I M,f J L,n E K,a J S,m F B,d J T,l A J]),
  ([P D M O,P A B D,P R S T,P M O R,N D E Q,N E L Q,P M O Q],[a3,a1,l A M,j S A,m E Q,u3]), ([N M O S,N D L Q,P M O Q,N B D F,N D M O,P J K S,P F J K],[d J T,e4,a J A,l A A]),
  ([N D F J,N B D F,P O S T,P R S T],[a0,a3,a7,a1,a4,a6,a2,a5,a I S,h0,m7,o A D,o B R,o B S,l9,a G I,b4,b1,d I E,e5,f D F,n M G,d K F,g8,j I R,v4,c R R,b8,v6,x7,i5,d5,g E M,h B O,w3,v3,u9,i7,d J M,i J B,m1,w2,o B T,j K B,h1,d J L,a S F,o D A,n I D,f S L,f S S,h A G,m E E,d D L,u3,e7,w4,d E D,f B F,j J T]), ([P I M O,P A B D,N B D F,N J M O,P G K O,P E G I,P D F J,N E L Q,P O S T,N M Q R,P E I L,P M O S],[a0,a1,a2,h I K,u9,l E R,o A M,y1,e O K,m G O,j I K,d G T]),
  ([P A B D,P M O S,N B D F,P O S T,P R S T],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,o A D,o B R,o B S,o D B,h7,a G I,c7,h O T,b4,d I E,c T M,f D F,n M G,h6,c0,b Q J,h Q J,j I R,c Q L,c R R,b5,f B R,x7,b E J,i5,g E K,h B L,h J E,h M T,u9,f G R,i7,i E I,j M M,l F J,t4,i1,e8,e S E,e3,w3,v3,o A K,f G G,c1,l O S,o D D,e D Q,e M T,m G K,m M S,f J I,d G T,x9,h A G,j I K,q5,n G O,u3,e O Q,m E O,j O O]), ([P M O S,N B D F,P O S T,P R S T],[a0,a3,a7,a1,a4,a2,a5,o A D,o B R,o B S,o D B,o D E,a G I,h O T,h O L,d I E,c T M,f D F,n M G,h6,c0,d0,j I R,c Q L,c R R,b5,g7,x7,i5,h B L,b T L,i7,j M M,f1,e8,e S E,j6,e3,j7,j E L,j Q L,h I K,n I D,w5,g G T]),
  ([N B D F,P O S T,P R S T],[a0,b2,a3,a7,a1,a4,a6,a2,a5,o A D,o B R,o B S,o D B,o D F,a G I,h O T,b4,b1,d I E,c T M,f D F,n M G,c0,m9,f E K,e L T,g8,j I R,c Q L,c S S,c R R,b8,g7,v6,x7,i5,c K R,d5,j7,h B O,w3,v3,c M R,e L I,e S L,f B E,a M M,b B M,l A F,m1,w2,c M T,i S F,i S G,j M M,f1,y1,t4,e S E,u9,g G T,j D S,l D L,c T T,o A J,u2,q7,j M F,l S A,l S B,e O S,c G A,d S D,l R S,m R E,y2]), ([P D F J,N M O S,P B D F,P R S T,P L M Q,P M O R,P M O Q,P F I L],[a0,a3,a2,a5,b4,m9,g6,a T E,y8,d5,v6,e S L,j7,i S I,a M M])
]
private def rsA8 : List (List Lit × List Cid) := [
  ([N F J K,P D E M,N B L Q,P M O Q,N A L Q,N M O S,N I Q R,N D E J,N B L M,P F I L,N E F K,N E F J],[a1,a5,b E G,c4,i Q L,j3,l8,i S B,e I F,e J B,i J F,j F M,i B K]), ([N F G J,N G M Q,N M Q R,N K R S,P F I L,N E F G],[a1,a2,a5,q4,e G K,l8,m Q F,h4,e L B]),
  ([P E G I,N E M Q,P G J M,N I Q R,P F J K,N M Q R,N K R S,P F I L,N D F G,N M R S,N M O S,N D M O,P D E M,N E I Q],[a1,a6,a2,a5,l S R,q7,c D L,a Q M,d R D,l B K,b I I,c G D,e A G,l R O,o D K,e7,y2,f A T,l D F,m K L,b E E,b E F]), ([P D E I,P E I L,N B L Q,N D E J,N G I M,P G J M,N M Q R,N K R S,P F I L,N M O S,P B D F,P M O Q,N B L M,P F K R,P M O R,P F J R,P R S T,N A L Q],[a3,a1,a6,a2,f A M,c S Q,o3,g G T,i M S,i S E,j D S,v6,u2,g Q R,l R Q,l R R,l S E,d L J,u6,a I E,j E B,o D J,j E Q,h1,x6,o D L,b F S,e J Q,e K G,j F J,m J T,i Q J]),
  ([P F J K,N B E J,N B L Q,P B D J,P D J M,N A L Q,P M O Q,N E L Q,P J K R,N D E I,N M O S,P R S T,P B D F,P F I L,N B L M,N M Q R,N G I M,N E L M],[a3,a2,a5,m L B,f A M,i S M,l F E,j E G,m1,e D I,i Q A,n T O,l O Q,u2,i O Q,d R S,m K L,i J E,j E R,d B B,h4]), ([N A B E,N F J K,N E L Q,N M O S,P M O Q,N B E M,P A D F,N B E J],[a2,i B I,d B B,d B D,e D I,b E G,b K M,l O Q,b E Q]),
  ([P E I L,N A B D,N A L Q,N E L Q,N M O S,P M O Q,N D F J,N B L Q,P D J M,P B D F,P F I L,N B L M,N M Q R,N G I M,N E L M,P E J M,P R S T,N K R S,N D I M,P G J M,P F K R,P M O R,P F J R],[a3,a1,a2,f A M,l Q G,i S F,m1,d O K,o D M,a R F,j K B,u6,c9,e F M,j F I,i Q A,a K T,o D O,m8,o D Q,f K S,i J E,u2,d R S]), ([N A B D,P D J M,P M O Q,N F L Q,N B L Q,N G L Q,N M O S,N D E K,N G L M,N E L M,N I L R,P M O R,P F I L,N A L Q,N E L Q,N D F J,P B D F,N B L M,N M Q R,P E J M,P R S T,N K R S,N D I M,P G J M,P F K R,P F J R],[a8,a1,a6,a2,a5,e F I,i S F,h6,w2,o D R,x7,q8,l E E,l R G,b E S,b G T,j3,u6,e J B,e K G,j F M,m I F,m J T,i B K,b D I,i Q J,m3,f L T]),
  ([N I L Q,N M O S,P F I L,P R S T,P M O Q,N K R S,P M O R,P B D F,P L O Q,N O Q R],[a0,b2,a3,a1,a2,a5,t6,c S Q,b4,h O J,m9,g6,c T A,f E M,d5,e L T,e T I,v6,o D I,c M R,e F T,e L I,f B E,c S F,g E M,j7,h B O,w3,h L J,v3,c M T,f8,i K F,a M M,l A F,b L M,u5,e B S,h K S,i S G,i S J,e D E,o D S,f I T,i E D,i E E,i J B,u6,e D I,o B T,l J I,l O Q,d J T,f G A,u7,g4,f T L,i J M,u2,e B B]), ([N A B F,P A D E,P I L Q,P F I L,P M O R,N M O S,P R S T,P B D F],[a0,a8,a3,a6,a2,a5,b R K,a B D,y8,b4,h O K,d B K,g6,h K T,a T K,g5,f B O,a L K,j B S,j D L,n D S,a T J,e D I,c9,j L A,g R A,g Q D,g S T,e F T,l3,l T E,m K D,g K L,i O Q,b A L,g M G,e F B,g4,m L F,f Q D,d B J,m3,g Q E]),
  ([P D E F,P A B D,P I L Q],[a8,a1,a6,f F R,f G D,m3,l M B,g B I,c1,h R T]), ([P A B D,N D G J,P I L Q,P B D F,P M O R,P F M O,P R S T,P F I L],[a8,a3,a6,a2,a5,o E B,w8,f T J,l M E,h G S,m K D,f I S,m6,i4,d E O,h R Q,e7,x9]),
  ([N M O S,P F I L,P M O R,P R S T,P B D F,P M O Q,N K R S,P L O Q,N O Q R],[a0,a3,a2,a5,o D T,b4,g6,b R K,y8,h K T,a T K,e6,g5,n D S,e D I,e F T,e L I,f B E,j K R,j K T,o E D,c9,q2,f M A,o E A,a D Q,j3,f T J,h4]), ([P I L Q,P F I L,P L Q T],[a5,h D R,n T T,w8]),
  ([P F M O,N D E F,P O S T,P R S T],[a0,a3,a7,a4,a6,a2,a5,o A D,o B R,o D G,h O T,b4,b1,w8,c T M,f D F,n M G,h6,g8,b D R,c Q L,c R R,b8,b5,c A F,o E E,h L K,g T G,h E R,h Q J,m L I,n L M,b D S,j J K,b T A,c L B,h D R,e F M,b T B,h D T,f9,e3,b E M,b R Q,f B Q,j7,h E L,c4,h M D,n I D,j J J,h1,g B K,h D D,n T Q,d J M,y6,n T R]), ([N E F G,P J M Q,N D G K,P B D J,N F L Q,P F I L,N E L Q,P M O S,P O S T,P G K O,N D E F],[a0,a2,a5,d O Q,b4,w8,m G K,h Q J,n I D,m G O,n T R,l O M])
]
private def rsA9 : List (List Lit × List Cid) := [
  ([P I M O,P J M Q,N E L Q,N D E F,P R S T,P E F G,P O S T],[a0,a3,a7,a4,a6,a2,a5,o A D,o B R,o D G,o E G,h R F,v4,h O T,b4,w8,c T M,n M G,f A E,n B D,l O K,c Q L,f A B,d5,o D T,h M D,n I D,f T L,h D D,n S F,h1,l2,d E S,l O M]), ([N D J M,N D E F,P O S T,P R S T],[a0,a8,a3,a7,a4,a6,a2,a5,o A D,o B R,o D G,o E G,c7,h O T,b B K,b4,w8,c T M,f D F,n M G,h6,f A E,b B G,b D R,c Q L,c R R,f A B,b5,e F M,o E E,i5,h J E,h Q J,n L M,i7,l F J,d J M,h D R,e F J,y6,c0,e3,f B R,j7,h E L,w3,j Q O,o E I,o E J,e A R,e5,g J R,c4,n G O,l O M,l2,i L B,i0,j F D,j F O,l G L,e M T,n R Q,x6,x0,e A E,c E M]),
  ([N I M O,P E F G,P R S T,P O S T,N D E F],[a0,a3,a7,a4,a5,o A D,o B R,o D G,o E G,o E K,c7,h O T,e A R,m9,e5,c T M,f D F,n M G,h6,f I T,y8,g J R,i M K,i O F,c4,c Q L,c R R,b5,c0,n G O,e S E,i5,g T G,g7,f B R,e3,i7,b T K,m G K,g E M,g O R,g S M,j7,e8,i S J,a S R,q1,l3,c9,j E O,e S O,f B F,i S I,i S L,m8,e E J,o A T,n R Q,h D F]), ([P E F G,N D E F,P R S T,P O S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,o A D,o B R,o D G,o E G,o E K,o E L,h O T,w8,g6,c T M,f D F,n M G,f A E,b D R,c Q L,c R R,f A B,x7,o E E,h B G,h B J,h I K,h M D,n I D,b B F,f T L,g G T,g J R,h D D,j K B,a T B,e6,m6,h1,l2,d E S,l D L,f T R,g M O,n R S]),
  ([N D E F,P O S T,P R S T],[a0,a3,a7,a4,a2,a5,o A D,o B R,o D G,o E G,o E K,o E M,h O T,w8,c T M,f D F,n M G,h6,f A E,n2,d O M,q4,d O Q,d O R,b D R,c Q L,c R R,f A B,b5,e7,b M Q,x7,o E E,i5,f A T,g E K,g T G,h B J,n L M,i7,h D R,f9,c0,e3,f B Q,f B R,j7,h E L,w3,i F B,m G K,m G O,n8,h I K,n I D,f R I,f T L,g M J,n T Q,j K B,l O M,n R T,f B F]), ([P O S T,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,o A D,o B R,o D G,o E O,h O T,j2,b4,b1,g6,c T M,f D F,n M G,h6,l8,g8,c Q L,c R R,b8,b5,b D O,b E B,e G T,e I A,h4,o E E,b E A,h R A,e L B,g T G,h B G,h M D,h Q J,n I D,n L M,b B I,e I J,b R M,g J R,n T T,b R L,g5,e3,g F L,j7,h L J,n T B,h1,b B S,g B K,g Q G,n T Q,y6,l J G,i1,a Q R,i L E,g G T,m J S,q8,e J T,b G K]),
  ([P I L T,P J M Q,N J M O,N F L Q,N D I J,P D E F,P F G I],[a8,a1,a6,j2,g Q G,m M M,g F L,l J G,i1,a Q R,i L E,g G T,m J S,q8,e J T,b G K]), ([P E J M,P J M R,P D E F,N E F Q,P R S T,P J M Q,N F L Q],[a3,a1,l R B,l J G,m M O,g F L]),
  ([P J M Q,N I L Q,P R S T,N D J M,P D E F],[a0,a8,a3,a7,a1,a4,a6,a2,a5,f0,c T S,h R F,c0,j2,b B K,b4,c L O,j M J,b1,f9,g6,f4,n3,f B Q,c T I,b8,n K M,d5,e F M,e3,g E M,j7,h L J,v3,j D Q,j G A,i L M,e I J,j F L,m I D,m I K,g E S,l8,m3,e I B,l D G,o E R,n I G,u2,e G B,e I F,o E S,i1,i L F,i J F,h S L,d D D,q7,g F Q,e J Q,e J T,j F J,m J S,d B G]), ([N I L Q,P D E F,P R S T,N D J M],[a0,a3,a7,a1,a4,a6,a2,a5,f0,o E T,c T S,c0,b B K,f4,n3,y6,c T I,i8,h R A,i7,n K M,e I A,i5,e F M,n9,b5,e3,g R E,n L I]),
  ([P M Q R,P D E F,P I L Q,P R S T],[a3,a1,a6,a5,g T M,h R A,j G K,e I A,n9]), ([P E F I,P D E F,N D J M,P R S T],[a0,a8,b2,a3,a7,a1,a6,a2,a O F,f0,o F A,a G I,l8,g F E,n9,b4,b1,f4,d6,o3,o F B,c5,g R G,j D O,g8,b O A,g R T,i3,i M E,g S T,n D S,g R B,a I G,e K M,g K L,n L O,j I L,e G B,e I J,m K B]),
  ([P B G I,P D E F,P R S T,P J M R,N E F L,P I M O,P I L Q,P G J M,P F J M],[a0,a8,a3,a7,a1,a4,a6,a2,a5,f0,c J B,d6,j D B,j D O,b1,f4,q9,g R T,g R A,g S T,g8,l D K,n0,m L E,m K B,m L G,c Q Q,g E T,c Q R,m3,e L D,g Q E,m L D,i L E,n E K,j3,i1,l R A,l R B,m M Q,f Q I]), ([P E F Q,P F G I,P F L R,P R S T,P I M O,P D E F],[a0,a3,a7,a1,a6,a2,f0,g T R,g F M,b1,m L D,m M Q,t0,n E L]),
  ([P F G I,P J M R,P R S T,P I L Q,P F L R,P I M O,P D E F,N E J K,N B G I],[a0,a8,a3,a7,a1,a6,a2,f0,o F F,d M K,n1,d6,m J L,b1,f4,l M B,j3,h K E,h K O,g8,c1,n D S,i1,l R B,l R F,g B S,i I M]), ([P D E F,N D J M,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,f0,o F A,o F D,b4,j M J,b1,g6,f4,d6,o E B,e G R,e G T,h4,b D O,c T Q,g8,z0,h6,b R K,n T T,n0,n D S,n B Q,b R J,f B S,d E J,e I J,n L O,g F J,j Q O,e G B,l3,g K L,b A G,e E D,o F E,n7,n1,a E E,i1,l R A,o F G,m3,f Q D,f Q E,m K B,m M L,f O E,l R B,j D D])
]
private def rsA10 : List (List Lit × List Cid) := [
  ([P G Q R,P F I Q,P E F I,P I L Q,N I L M,P A D F,P R S T],[a3,g E G,h G S,i I T,l M E,e A L]), ([P F J M,P J M R,P R S T,P D F G,P L M O,P I L Q,N I L M,N D J M],[a0,a3,a7,a6,a2,a5,f0,b A B,o F I,d6,b4,b1,f4,b A E,w8,i6,z0,g8,m K M,n D S,d E J,a E L,f S E,o F J,m K B,m Q L,i I J,m F M,g B G,c4,l T D]),
  ([P J M R,P L M O,P G J M,P R S T,N B G I,P D F G,P I L Q,N I L M,N D J M],[a0,a8,a3,a7,a1,a4,a6,a2,f0,o F K,d M K,n1,d6,b1,f4,z0,c T Q,g8,n0,n D S,e T O,d J M,i1,l2,j Q M,i0,d0,h T B,a F T,i I L,g E G,g B G,l R F,l T I,f G K,h S R,c1,f T O]), ([P I M O,N B G I,P R S T,N F G I,N D J M,P I L Q],[a0,a8,a3,a7,a6,a2,a5,f0,o F I,l0,d M K,m6,c J B,v4,f7,d6,b1,f4,w8,z0,f D F,g8,c R E,c L A,n D S,d O A,o F L,e G B,h M F,n L O,h1,h D R,c4,e A L,o A E]),
  ([N I L M,P M R S,P R S T,P I L Q,P D F I,N F J K,P E F J,P J K R],[a0,a7,a4,a2,f0,n B O,f7,b5,b1,f4,n L O,g8,o A E]), ([P D E G,P E G Q,P E F J,P R S T,P M R S,P I L M,N D F J,P A D E,N D E M],[a0,b2,a3,a7,a4,a6,f R E,i K J,a Q O,c7,m T O,n A D,g E O,c I D,l R D,i3,e B I,e B S,h E E,n J I]),
  ([P E G I,P I L M,P I L Q,P R S T],[b2,a3,a6,h F D,l Q L,i3,h J L]), ([P M R S,N B G I,P R S T,P I L Q,N D J M,P D F I,N F J K],[a0,a8,a3,a7,a1,a4,a6,a2,f0,o F I,d M K,d M M,n1,d6,b B K,b1,f4,c4,h Q L,h Q Q,a R R,z0,c T Q,g8,d E L,d J Q,n0,c M O,a E E,e T O,n K O,j Q M,e F M,o F O,n R I,o F R,h T B,c1,d0,a Q O,i0,l2,y4,o F Q,l J T,l M G,h O E,y6]),
  ([P I L M,P L M Q,P E I Q,P A D E,P R S T,P L M R],[a3,a7,a6,m Q J,g E G,h G S,i I R,l M M,d R K]), ([N B G I,N F G I,P I L Q,N D J M,P R S T],[a0,a8,b2,a3,a1,a4,a6,a5,o F M,d M L,m6,n1,d6,d M O,e A R,e5,c I E,z0,c A I,o F S,d E J,i1,c S T,e G B,f E O,a E E,f E M,l S D,o F T,b5,o F L]),
  ([P D E J,P J M R,P R S T,P G J M,P I L Q,N A B G,P A D E],[a8,a3,a6,h S M,h T F,j I I,i I F,f Q B]), ([N F G I,P I L Q,P R S T,N D J M],[a0,a8,b2,a3,a7,a1,a4,a6,a2,f0,o F I,o G A,q0,m6,e M M,d6,b B K,b1,f4,n3,w7,f M G,g R G,j B T,j D O,j G K,i6,g R T,c T Q,g8,b8,g Q D,g S T,g T M,n0,n D S,i3,e T O,n K O,d E J,e O K,g R B,b T L,j Q M,e F M,b A T,b5,n B O,b B A,g S F,n L O,v8,e G B,a B F,l T I,o F K,d0,l2,i L A,a B T,g M L,c1,g F T,l D S,l D T,j9,d B B,o G B,i1,j I F,l R F,f Q B,i I A]),
  ([P I L Q,N D J M,P R S T],[a0,a8,a3,a7,a4,a6,a2,a5,f0,o F I,o G D,j2,d6,b4,j M J,b1,f4,w8,i4,h J S,f5,m J O,h K E,c T Q,f D F,g8,q4,b5,b E F,n0,n D S,c R E,h F A,f B S,d J M,n L O,j Q O,a J M,e G B,m L E,e E D,b A G,v9,g K L,b A K,l3,f J L]), ([N F J M,N D F G,P A B D,P F J L,P G K O,N J M O],[l2,m G O,f J B,d G T]),
  ([P A B D,P F G J,P E F I,N A L Q,N E L Q,P J M Q,P J M R,P G K O,N J M O,P R S T,P B D J,N E I J,P B D I,P D I L,P E I L],[a8,a3,a1,a6,f J O,q0,u9,j2,u2,d1,j I K,b O J,o G F,l O M,m K M,h S Q,i J M]), ([P F J M,P B D G,P D G J,P E F I,N B L Q,N E L Q,P J M Q,P J M R,N I Q R],[l O M,m K M,i K T,j E R])
]
private def rsA11 : List (List Lit × List Cid) := [
  ([N G J M,P J M R,P J M Q,N J M O,N A L Q,N D E F,N J Q R,P G K O,N E L Q,N B L Q,P I J R,P R S T,N E I J,N D G K,N D F K,P B D J,N D I J],[a8,a3,a6,a5,e E D,e J T,e O K,c I M,a J M,c T S,j2,w8,b A G,q0,c T R,v9,b G K,b A K,q8,o G G,d0,l3,x6,g K O,i L D,j E I,n G R,n G S,u2,c E S,o G I,c E T,l2,m G O,e A G,d D M,d O Q,a D R,l R O,l S I,i J E,i J K,h S K,i1,j F F]), ([P B D F,P G I Q,N B G J,P J M R,N D E F,N B L Q,P R S T,P F K M,N J M O,N A L Q,P I M Q,P D F J,N E G J],[a8,a3,a1,i L A,i0,j E T,a M A,i J G,j F O,c1,g S T,l D M,j D R,j9,l R F,h S M,i1]),
  ([P G I Q,P E F J,N G L Q,N G L M,N M Q R,N A L Q,N J M O,P B D J,N E G J,N A I J,N D F K,N B G J,P J M R,N D E F,N B L Q,P R S T,P F K M,P D F J],[a8,a1,a5,e J T,c M S,e8,i K D,o G K,d0,h S R,h T I,i J Q,i1,c1,l J Q,f G G]), ([N F J M,P J M R,P R S T,P B D J,N E G J,N A I J,N D F K,N I L Q,N M Q R,P L M O,N D E F,P G J M,N G L Q,N A L Q,N B G J,N B L Q],[a0,a3,a7,a1,a6,a2,f0,c M S,d Q B,m Q G,b1,n3,i K D,c F G,e B T,b8,m O M,l2,o G L,m O T,u2,n S F,d0,h S R,h T I,f T R,i1,l J L]),
  ([P J M R,P J M Q,N E L Q,P L R S,N D E F,N G L Q,P R S T,P B D J,N A I J,N D F K,N I L Q,N M Q R,P L M O,N A L Q,N B L Q,N F L R,N E I J,N D G K,N D I J],[a0,b2,a3,a7,a4,a6,a2,a5,o E O,i3,c0,h L T,b4,c L R,b1,f4,n3,b L M,e E M,c I I,c I J,n D D,e E L,g8,b8,h Q Q,c A B,n D M,o G J,j F R,l Q A,m J S,o G M,q4,l O M,l F B,c4,b O F,e5,w2,h1,h D D,l O F,u2,m O S]), ([P F J M,P J M Q,N F L Q,N D G K,P B D J,P M R S,P R S T,P J O R,P L R S,N D E F,N I L Q,N G L Q,N E L Q],[a4,a6,a2,a5,h L G,m I K,l O M,c L T,w8,c M L,c4,c M K,e5,m K G,w2,n I G,h1,n T R,h D D]),
  ([P I L T,P E F J,N G L Q,P B D J,N M Q R,N E L Q,P J M Q,N A I J,N D F K,P E F G,N I L Q,P D F J,P L M O,P R S T,N D E F],[a0,a8,a3,a7,a1,a6,a2,f0,h D D,b4,b1,n3,q0,b8,d5,n S F,e O K,d0,l Q A,h T J,h S R,i1,f T R,l J Q,c1,f G G]), ([P G I M,P D F J,P B D J,N D F K,N A L Q,P I M Q,N B L Q],[a8,i K B,j F O,h T B,i0,d0]),
  ([N B D F,P F G J,N E I J,P E I L,N F G K,N D F K],[a1,d G T,d0,j I K,u9]), ([N I L M,N D J M,P R S T],[a0,a3,a7,a1,a4,a6,a2,a5,f0,o F I,o G E,c T S,b5,b B K,b4,j M J,b1,q9,f4,n3,c0,b B E,b B G,d Q I,c T I,c T Q,i8,b8,g7,f B R,z3,n K K,n K M,i5,d5,c Q R,e F K,e F D,e F M,i7,b B L,d J M,j Q M,j Q O,e F O,c G T,e3,e F J,y6,e G G,n E E,g E M,j7,h E L,w3,v3,f8,i K E,l Q E,h E O,o G O,e G B,e G D,o G Q,c T D,d Q B,l2,m G O,o G S,d O Q,o G R,n G L,n G S,n I G,e J L,e O B,m O Q,q7,l D D,y2,l Q A,c E K,e O K,c E T,o G T,x6,i L B,e A G,j F D,l R I]),
  ([N D J M,P R S T],[a0,a8,a3,a7,a4,a6,a2,a5,f0,o F I,o G E,o I A,b4,j M J,n3,c0,h6,j8,c J B,j M I,b B G,e M B,g7,e R J,h5,c B B,e D M,j Q K,v3,n L I,c4,h Q Q,g R E,h F F,o A I,o9,i0,g A B,y4,l J O]), ([N E G I,P J K Q,P R S T,P G I M,P E G L,P L M T,N D F J,P E F J,N A L Q,P A D E,N J M Q,P F J M],[a0,a8,a3,a5,n R O,o9,e8,g A B,i7,c B B,n A T]),
  ([P G I M,N I L Q,N D F J,P E F J,P F J M,N D E F,P R S T,N G L Q],[a0,a8,a3,a7,a4,a6,a2,a5,o E O,b1,b M Q,n3,b M R,b8,e M O,w2,h Q Q,e5,y4,m8,e B D,e B E,l J O,a D R,e3,g E M,w3,n L I,l O M,o I D,h F F,l O S,n A T,e8,i7]), ([N I M O,P G J M,N E L M,P B D F,N D E F,N G I M,P G K O],[a4,a6,a5,e M T,m M S,m G K,x6,d O Q,d T J,l F A]),
  ([P F G I,N F G J,P J K R,P R S T,P B D F,P E F G,N E L Q],[a3,a6,l O F,x6,h D D,d T J,u2,m O S]), ([N I L T,N F G I,N A L Q,N D J K,P A D F,P B D F,P E F J,N B L Q,P E G I,N D F J,N E I M,P I J R,P R S T],[a8,a3,n G S,o I B,m6,u2,e B S,e O F,l R Q,i J Q,j E T,h R S,h R M,c9,i J E,i Q A])
]
private def rsA12 : List (List Lit × List Cid) := [
  ([N F G I,N E I M,P B D F,P E I L,N D J K,P A D F,P E G I,N A L Q,P E F J,N B L Q,N D F J,P I J R,P R S T],[a8,a6,o I B,o I I,m6,f T R,g M O,n R S]), ([N F G J,P J K R,P R S T,P B D F,P F G I,N E L Q,N D E F],[o I G,q4]),
  ([N I L Q,N G L Q,P B D F,N D E F,P E F J,N D F J,P F J M,P R S T],[a0,a3,a7,a4,a6,a2,a5,o E O,o I B,o I E,c T S,c0,b S F,b1,f4,n3,c B A,j8,l D L,b Q R,c T I,f B R,i8,b8,y3,b5,n K K,n K M,i5,e Q S,e Q T,i7,n S E,c G R,c G T,a T S,m8,e B E,h Q Q,q1,a D R,e3,y4,g E M,j7,w3,i J O,j E S,b L M,n8,l O M,f B F,o I F,m1,o I J,f S D,o I K,n S B,l E K,e7,n G S,u2,d A M,e B S,l R Q,i J E,i J J,i Q A,j J T,c9,x9,h R Q]), ([N G L Q,P E F J,N D E F,P B D F,N D F J,P F J M,P R S T],[a6,o I L,i6,d6]),
  ([P B D J,P I M O,P R S T,P I L Q,P F I L,N B E I],[a0,a3,a7,a2,a5,f0,o I B,b1,f4,i Q A,q2,g8,j B S,l T L,g Q D]), ([N G J K,P F L Q,P B D F,P R S T,P E I L,P E F L,P E F I,P F G I,N I L R,N L Q R,N K S T,N K R S],[a0,a6,a2,a5,o I B,b B R,f B A,f A T,d1,f5,n E K,e3,c5,n B O,h E O,i4,h F I,f T J,y8,g M G,n L O,e A R,g5,d A M,f K Q,o I O,c9,f J E,h R Q,l A O,x9,f B G,j K T]),
  ([P F G I,P E F L,P B D F,P R S T,N D E F,P G L Q,P E F J,P F J M,N F Q R],[a0,a3,a7,a4,a6,a2,a5,f0,v3,d1,m L D,b1,w8,f5,f4,b Q E,m I R,n4,y3,g8,b Q D,c Q Q,n K O,c Q R,o I Q,e7,b D E,i4,h D F,v6,m M S]), ([N I L Q,N L Q R,N D F J,P M O R],[a0,a4,a5,v6,e3,e5,e B E]),
  ([P A B D,P D F I,P E F J,P G L Q,P I L Q,P R S T,P B D F,P D F G,P F J M],[a0,a8,a3,a7,a1,a6,a2,f0,a I M,h S G,h R S,a B A,b1,n3,f J L,a F R,n R I,f T O,b8,e F E,t5,g D Q,f K F,l D R]), ([N E G I,P A B E,P E L Q,P B D J,P L M O,P R S T,P F J M,P E F J,P G L Q],[a0,a8,a3,a7,a2,f0,o I B,t5,b1,f4,n3,f K F,g8,b8,l D R,m Q L,f K J,g E G,l M S,i I Q,i Q F]),
  ([P E G I,P L M O,P I L Q,P B D J,P R S T,P G L Q,P G I M,P I M R],[a0,a8,a3,a7,a6,a2,f0,o G E,l T G,o4,b1,g B G,g Q D,t0,j B T,h G I,n7,i R D,i I I]), ([N I L M,P B D J,P F J M,P E F J,P G L Q,P R S T,P I L Q,P G I M,N I M O],[a0,a8,a3,a7,a1,a4,a5,y3,f7,b5,e A R,f6,e5,t7,c R I,o A E,b J M,n L O,e R T,o J B,b F L,c1,o J A,b F K,g F T,d B A,l D R,j D I,m Q L,g S T]),
  ([P B G I,P I L M,P R S T,P I L Q],[b2,a3,a6,g R B,j G K,i3,g T M]), ([N A B E,P I L M,P I L Q,P R S T,P F K O,N B E F],[a8,b2,a3,a7,o F R,d A Q,b F L,l G I,b F K,d B A,g M S,j G J,i3,g T M]),
  ([P M Q R,P D E G,P E F J,P R S T,P I L Q,N D F J,P F J Q,P B E G,P A B E],[a0,b3,a3,a7,a6,h7,g E O,h O E,h R A,f7,i K G,l J T,n B L,f K I,e B I,m T J,m T M,l M F,l R E,n J L,e B S]), ([P F J R,P M R S,P L M Q,P A B E,P B E G,P I L M,P R S T,P I M Q,N E G M,P E F J,N I M R],[a7,l R D,l R J,n A D,f L A,f K L,d K T,l M M])
]
private def rsA13 : List (List Lit × List Cid) := [
  ([P J R S,P A B E,P B E G,P F J M,P E F J,P I L M,N M Q T,P R S T,N J L M],[a6,n J Q,n J I,l M G,m T O,f K L]), ([N I M O,P E F J,P R S T,N D F J,P F J M,P B D F,N D E F],[a0,a8,b2,a3,a7,a4,a6,a5,o I M,c7,j2,e A R,f6,e5,c B E,v3,c I D,c E F,a T S,m8,z0,o I S,e B I,h M O,q1,a D R,n0,f S J,y4,e D A,c5,d1,a S I,b M O,e M T,o I T,c9,o J D,o F R,o J E,t5,c1,i L L,o J F,o J G,i9,e8,i3,f K G,h E E,h L M,o J J,e B S,l R Q,o F T,f D Q,h M F,o J I]),
  ([P B E G,P A B E,P E F I,P R S T,N D F J,P I M O,P E F J,P B D F,P F J M,P G L Q],[a0,b3,a3,a7,a6,a2,f0,o I B,f K F,v3,c J B,v4,c B E,f K E,b1,f4,n3,l D A,l D R,y3,z0,l D L,t0,g8,b8,a T S,m8,g D R,m S F,m Q K,v6,q1,i B D,f K K,g E G,o F J,l M O,i J A,e B B,i Q A,h S E,c9]), ([P A B E,P I M O,P R S T,N D G I,P B D F,P D F G,P E F I,N D F J,P E F J,P F J M,P G L Q],[a0,a8,a3,a7,a6,a2,f0,o I B,o J L,v3,c J B,b1,f4,t5,y3,t0,g8,h F M,v6,j L K,f K Q,f T O,h R S,c9,i Q A,i R A,l T L,j B T,f L R]),
  ([N B E G,N F G I,N D F J,P M O Q,P I M O,N A B E],[a8,a2,d A R,m6,h F L,h R M,h1,m8]), ([P E F J,P F J M,P R S T,N D F J,P B D F,N D E F],[a0,a8,a3,a7,a6,a2,a5,b E M,f0,a O J,o I M,o J K,j2,b1,w8,f4,n3,v3,c J B,c E F,g8,b8,q9,y3,h M O,v6,b F A,d S M,b E O,h F A,o I R,d L K,m6,a I G,g K L,o J M,o J O,g M L,b F L,l D L,b F K,m Q K,d B A,g S T,j D I]),
  ([P B E F,P F J K,N D E F,P R S T],[a0,a3,a7,a4,a6,a2,a5,o E O,c T S,h5,b1,w8,e5,f4,n3,c T R,t0,g M G,g M J,i O K,c T I,g8,b8,c0,n E I,u2,v6,n K M,g S O,j7,w2,j E R,h1,m K L,g M F,f A T,q4,e7]), ([N F I Q,N I Q R,N D F G,N D E F,N B L Q,P B D F,N E I M,P R S T,N K R T,N K R S,P F J K],[a1,a4,a2,a5,o E O,m K L,o J R,f4,e F M,f A T,j K B,j O Q,e7,j D S,m K K,d K A,m T A,l R O,e A G]),
  ([P F I Q,N F L Q,P B D F,N E F J,P R S T,N G I M,N B L Q,N A L Q,N E L Q,N D E F,N K R S],[a0,a3,a7,a2,a5,b R I,f0,o I B,j E D,c4,c Q S,h K T,b1,b R S,w8,n3,a O D,e A R,v7,g5,h1,o J R,b T S,h L K,b E F,i J M,b8,d R S,e F L,e F M,d A O,a M M,h F A,m1,i J T,o I K,i J E,a F J,b D D,e7,i Q A,n T Q,c9,n I G,h R Q,i J D,x9,l A Q,j J T,f B G]), ([N I L Q,N E F J,P B D F,P R S T,N D E F],[a0,a3,a7,a4,a6,a2,a5,f0,o I B,c4,c T S,c0,b1,w8,f4,n3,h5,e5,c T R,t0,c T I,g8,b8,b D R,h6,n E I,z3,n K M,v6,c K R,n B A,h E M,c Q O,g E M,j7,w3,v3,h R A,a M M,m1,w2,h1,o J T,x6,o J S,u2,g B K,h D D,n T Q]),
  ([N E F J,N D E F,P B D F,P R S T],[a0,a3,a7,a4,a6,a2,a5,c4,o E O,o K A,b1,w8,h5,e5,f4,d6,h L R,b D R,b R K,f T J,l M A,l M E,g8,z0,x7,b R J,h F A,h G S,n0,m Q K,c Q Q,n K O,h1,c Q R,i4,m L D,d E O,o I Q,e7]), ([P F G I,P I L Q,P G K O,N J M O,N D E F,P B D F,P R S T,P E F L,N F Q R],[a6,o K B,d6,i4,i6,d O Q,o I R,m G O]),
  ([N F J M,P I L Q,P R S T,N J M O,P G J M,N D E F,N G I M,P F K M,P B D F,N F J K,P J K R,P F J Q],[a0,a8,a3,a6,a2,o G E,d M F,l2,e I J,b T D,j8,m F T,a I O,j B Q,j D F,a T E,g Q D,g S T,o F O,e S Q,j I E,l T I,f Q B,i L A,i I D,g M L,c1,l D M,j9,a E D,i I A,d F M,l R F]), ([P I L Q,P F K M,P B D F,N D E F,N G I M,N J M O,P R S T,P F J Q,N K R S,P G K O,N F Q R],[a0,a8,a6,a2,a5,o K B,j8,g6,q9,d Q I,o K D,b M F,d L K,h1,e O K,a I G,e S E,g K L,o K E,j L I,o J Q]),
  ([P F I Q,N G I M,P B D F,P R S T,N J M O,N D E F],[a0,a3,a4,a6,a2,a5,f0,o K B,h K T,c L M,j8,b R S,w8,g6,f4,n3,n0,q9,b5,h L K,b E F,b Q L,w9,e T Q,f B T,n K O,e T T,h F A,b T L,o K F,n S E,e S E,e3,j7,v3,j E E,l2,o I L]), ([P F J M,N B L M,P B D F,P R S T,N D E F],[i S I,o K B,o J Q])
]
private def rsA14 : List (List Lit × List Cid) := [
  ([N B L Q,P L M O,N J M O,P R S T,N D E F,P B D F],[a3,a7,f0,o I B,n3,i8,w9,i5,j G D,i7,o K I,d M F,e S O,a I O,j E O]), ([N F J M,N G I M,P R S T,N D E F,N J M O,P B D F],[a0,a8,a3,a4,a6,a2,f0,o I B,d Q B,b T B,d M F,l2,e S J,o K G,m G Q,c B A,j8,m F T,f4,b A D,a I O,b5,a T E,e T A,i R B,i R F,c R D,o K J,c L T,i7,a M F,a M K,j7,e S O,g S T,g T E,e3,j B R,n D Q,m J O,o F O,g Q D,b M F,e S Q,e T L,e O K,j I E,l T I,f Q B,i L A,i I D,g M L,c1,l D M,j9,a E D,i I A,d F M,l R F]),
  ([N G I M,N D E F,P B D F,P R S T,N J M O],[a0,a8,a3,a7,a1,a4,a6,a2,a5,o E O,o K B,o K K,f A G,j8,f4,f E E,n3,o J Q,o K I,q9,c I B,y3,b5,c T Q,f D F,f E D,w9,g K D,g K E,b S Q,f O J,o K J,c R E,c M F,i M L,j7,g T I,a D B,g O J,n I Q,f B G,l F J,f B S,d B A,o I F,g O E,v6,y1,o3]), ([P I L Q,P F J M,P E F J,P B D J,P R S T,P G I M,P B G I],[a0,a7,a6,a2,f0,o J E,d6,b1,i6,t0,o J D,g R L]),
  ([P F J M,P G I M,P R S T,P B D F,N D E F],[a0,b3,a8,a3,a4,a6,f0,o K B,o K I,c T S,f4,o J Q,c T R,c T I,a I R,g K A,i0,c T L,o K M,c0,n K D,n K M,o8,e S E,e3,j7,n L I,a M M,g R E,n A T]), ([P L Q R,N D E F,P R S T,N J M O,P B D F],[a0,a8,a3,a4,a6,o K L,j7,n L I,o K O,o K J,l2,b5,i0,g R E]),
  ([N D E F,N J M O,P R S T,P B D F],[a0,a8,a3,a4,a6,a2,a5,o E O,o I B,o K B,o K L,o K Q,c7,f4,n3,o K O,c T Q,w9,b A D,b S G,b T B,l2,a T K,e S T,i0,c L T,n D E,w7,d6,y8,j B T,j D O,j G K,o J E,i6,g R T,g Q D,g S T,g T M,y0,o F O,n D Q,e S O,g S F,e R T,e S Q,e T L,j I G,l T G,f Q B,o9,c1,i I D,i I E,l D S,j9,a E D,i I A,d F M,l R F]), ([N F J M,N M Q R,P R S T,P B D F,N J M O],[a0,a8,a3,a1,a6,a2,e S O,o I B,d M F,l2,e I J,o K R,j2,m F T,a I O,i0,j4,j I L,j E O,b O J,b Q I,j7,i M E,e R J,a I G,g K L]),
  ([P D F J,P I L Q,P B D F,P F J M,P R S T,P L M O,P F J L],[a8,a3,a6,a5,g K B,i S I,f0,i O A,i O G,d6,j K S,f4,f E E,i6,y8,f E D,g S G,c5,j I J,j L M,a L E,f Q B,a I G,i I B,g K L,v2]), ([N F I L,P B G I,P R S T,N G L M,N M R S,P I L Q,P F J M,P D E F,P B D F,N D F J],[a3,a7,a1,a4,a6,o B R,o J E,h Q S,e G R,m G I,g F G,h5,c5,d6,f M G,f4,y0,g F E,b E I,m8,d F T,e G L,e Q J,g R T,f E D,b E G,a E F,h R R,m K M,j3,e L L,i S F,j L L,j I J,i I B,f Q B]),
  ([P B G I,P I L Q,P R S T,N J M O,P B D F,N D F J,P L M O],[a0,a8,a3,a7,a1,a4,a6,a2,a5,f0,o G E,o K R,l2,c L M,w7,d6,f M G,g R G,g6,f4,f E E,o E B,g R T,a T D,c T Q,f D F,g S G,n0,c R E,f B S,n L O,c F A,o L A,b R K,l8,y8,b R J,d E R,e G T,l D G,h4,j L A,g5,g F J,l3,c9,g K L,q2,b A G,f M A,e E D,a B M,o F E,d A T,e L L,g M L,j K R,c1,j3,h R O,h R R,g Q E,m3]), ([P I L Q,P L M O,N J M O,P B D F,P R S T,P F J L],[a8,a3,a7,a1,a2,a5,f0,o G E,o K R,c J E,f4,j4,o E B,f E D,e I J,o K T,o L B,n7,n9,e G Q,e G T,y8,g5,c9,q2,i R A,j D L,m Q K,f O E]),
  ([P G I Q,P A B D,N F L Q,N E F L,N A L Q,P F G I],[a8,a1,l J E,i J S,c1,h R T]), ([N B G I,N F L Q,N E F J,P B D F,N M Q R,N B L M,N B L Q,P R S T,N A L Q,P D E F,N D E K,N G L Q],[a0,a8,a3,a7,a1,a6,a2,a5,f0,o I B,n9,i S B,b1,n3,e G R,e G T,h4,b E A,b8,a R L,w2,i R A,c9,f F R,f G A,m3,o L E,d M S,u2,g B K,n T Q]),
  ([N A F G,P J K R,N G I Q,P R S T,N E G J,P B D F,N E F J,N F L Q,N M Q R,P F I L,N E F G,N B L M,N G I M,N E I M,N B L Q,P A B D],[a3,a1,o I B,h R T,n T Q,y2,u2,m O S]), ([P A B D,N F L Q,P B D F,P R S T,N M Q R,N B L M,N G I M,N B L Q,N A L Q,N K R S,N F L M,N J M O],[a8,a3,a1,a6,a2,a5,a B D,f0,o I B,d O L,f A O,o K L,j8,n3,a G E,f F R,f F S,f F T,f G A,w9,i E I,m3,e G Q,e G T,h4,l J F,a R S,f L T,o L E,i K F,e L B,l J G,f B F,l D F,o L G,g B K,i E G,u2,d L L,m O S])
]
private def rsA15 : List (List Lit × List Cid) := [
  ([P F I L,N G I Q,P R S T,N M Q R,N E F J,N B L M,N G I M,N B L Q,N A B D,N D E K,N K R S,P D E F],[a3,a1,a6,a2,a5,o I B,l8,i S B,h4,b E A,a R L,e L B,c9,j E O,n T O,f B F,u2,l D F,e J Q,m O S,q7,y2]), ([N G I Q,P B G I,P D E F,P R S T,N B L M,N M Q R,N G L M,P F J M,N I L Q,N B L Q,N A B D],[a0,a3,a1,a4,a6,a2,a5,f0,c T S,g F G,i S B,c0,i S T,b S F,f9,e8,f4,b E R,e M A,c D A,c T I,i S G,n K M,o L J,c5,m F O,m I K,d1,e G L,b E G,e L K,e O F,i S F,u2,j3,f M J,h R R]),
  ([N F I L,N B L M,P D E F,N A B G,N M Q R,N G L M,P F J M,N I L Q],[a7,a1,a4,a6,m I K,g F G,h5,c5,e L K,b E I,e G L,i S F,b E G,h R R,j3]), ([P L Q R,N I L Q,P R S T,P B D F,N F L M,N J M O,P L M O],[a0,a8,a3,a7,a1,a4,a2,a5,f0,o I B,o K Q,c T S,g E M,j7,h L J,v3,c L M,c0,m G A,f4,n3,c T I,e M B,f B R,i8,w9,n K M,c F A,a M O,i5,j G D,m O O,i T T,j B D,i7,i L M,e8,o K S,o L F,j F O,o L I,o L K,c A K,g R T,i J G,o L L,l8,d E R,e G T,e I F,l D G,h4,j G B,a Q K,a R L,l3,c9,j E I,q2,j E O,e E D,i J F,e L K,l D F,a B M,i R Q,d A S,j3,j E T,h R R,c1,m3,h R O,j F J]),
  ([N I L M,N J M O,P R S T,P B D F],[a0,a3,a7,a1,a4,a5,f0,o K R,b5,q9,f4,n3,f E D,i8,i5,i7,o K S,b S Q,o L D,o L M,e R J,v6,l8,e G T]), ([N J M O,P B D F,P R S T],[a3,a7,a1,a6,a5,o K R,o L O,h6,z1,e G R,a O B,n9,g G Q,g R E,o J E,n L I,e K S]),
  ([P J M O,P R S T],[a0,a3,a7,a2,f0,o I B,b4,b1,f4,n3,g8,b8,n D S,j T R,x1]), ([P B G I,P F J M,N F G I,P I L Q,P R S T,N F J K],[a0,a8,a3,a7,a1,a4,a6,a5,f0,o J E,o L R,w7,d6,g R G,j B T,f4,b5,f E E,o L O,i6,g Q D,f D F,f E D,g S G,l9,m7,c R E,d K G,n L O,l D R,y3,e R T,g F T,o3,c1,y1,l T G,l T L,e M T]),
  ([N G L M,P G I M,P R S T,P I L Q,P I M R,P D F J,P F J M,P E F J],[a8,a3,a1,a6,j L M,l D R,h Q S,m Q A,g F T,c1,l T G,g B G,g J G,i I K,j T J,v2]), ([P G L M,P L M O,P F J M,P D F J,P E L Q,P R S T,P A B G],[a3,a1,f0,o L R,c T S,f4,n3,f E E,c T R,f E D,w9,m S K,m Q L,f O F,h G S,j D E,l M S,j K F]),
  ([N I L M,N B G I,P I L Q,P F J M,P R S T,N F J K],[a0,a8,a3,a7,a1,a4,a6,a5,f0,o L R,n7,f7,b5,b Q K,f4,o L O,f D F,f E D,l9,d I D,m7,c R E,d K G,y3,o A E,t7,o3,n L O,b J M,y1,e R T,o M A,o L T,d M O,j L I,l T L,j T J,g J G]), ([P F J M,P L M Q,P I L Q,P R S T,N F J K,N F G I],[a0,a8,b2,a3,a7,a1,a4,a6,f0,o L R,o L S,d6,f4,o L Q,n7,o M B,z0,c T Q,j8,c J E,g B T,h A T,h F D,n0,c B B,e L O,b A J,c1,e T O,f M L,b A I,i O E,n O S,l M M,f G K,d0,j6,j Q I,g L F]),
  ([P I L M,N D I J,P F K O,P L M Q,N B D F,P D E G,P E I L],[a7,a1,l M M,f G K,d0,j6,j Q I,g L F]), ([N E G I,P E I L,P J M Q,N F J M,P G L M,P I L Q,N F J K,P L M Q,P R S T],[a0,a8,a3,a1,a4,a5,t7,f0,o G E,o L R,b F L,c1,o3,b J M,h I Q,f4,b A D,b T B,c M K,e I J,e S K,o L Q,b F K,n0,a T K,b T A,e T A,a Q T,q6,e T Q,c L T,a Q S,b T K,o M E,b5,o F O,m Q L,e S Q,f R B,g E G,l M S,i I S,j K G,d0,f G M,i I O,m E D,l A L]),
  ([P E G I,P G L M,P I L Q,P R S T],[a0,a3,a4,a6,f0,o F R,o L R,o4,n3,b5,w9,h G G]), ([P G L M,P J M Q,P I L Q,P R S T,N F J M,N F J K,P L M Q],[a0,a3,a7,a1,a4,a6,f0,o L R,o M G,d6,f4,c M K,o L Q,o M F,z0,c T Q,a G I,n0,e T O,l G I,a O O,n O S,a F R,g B T,g D Q,e K K])
]
private def rsA16 : List (List Lit × List Cid) := [
  ([N E G I,P J M R,P R S T,P I L Q,N G L M],[a0,a8,a3,a1,a6,a2,o I B,o L R,o9,c1,d6,h B K,o L Q,i6,z0,l9,a G I,g F T,n D Q,e T L,l D S,a O O,d A Q,a O M,a B R,d0,f M G,f G K,f G M,n1,m E D,i1,l A L,l R F,i I O,g E G]), ([N E Q R,P E L R,P R S T,P A B D,N F G I,P E G I,P J M R,P I M R],[a1,a6,f0,o I B,o L R,l T G,l T F,l A L,f E E,e M T,f I M,n E L,m F B]),
  ([P A B D,P E G I,P R S T,N F G I,P I L Q,P J M R,P I M R],[a8,a3,a1,a6,o I B,l M L,l O R,h G S,f I D,l A R,l A I,o M K,f I K,g B G,j T J,i I G,d I Q]), ([P E Q R,P D G L,P I L Q,P R S T],[a8,a3,a6,g B G,g T T,d6,j T J,i6,v2,i I K]),
  ([N M Q R,N F J K,P R S T,P I L Q,N F G L],[a0,b3,b2,a3,a7,a1,a4,a6,a5,f0,o L R,m F K,i3,d1,d6,f4,o L Q,o M D,z0,c T Q,f E D,d I D,b T B,e I J,e S O,n0,b T A,e S T,o M I,e T O,c L T,e Q E,b T K,c J E,o F O,e R T,e S Q,o M J,o4,o M L,q8,d0,o3,j L O,w5,o M M,l T G,l T L,e M T]), ([N F I L,P I L Q,P R S T],[a0,a8,b2,a3,a7,a1,a4,a6,a2,o B R,o L R,h Q S,f7,h5,c5,d6,n A M,f4,n3,o L Q,o M O,z0,c I O,c T Q,w9,l9,c R J,g E O,g T M,h J L,h O E,i7,n0,h Q R,e R D,i K L,a M Q,l Q L,e M D,e T O,n K O,o8,t5,j B F,o J F,e S E,n O S,o B Q,l K A,m T J,f K I]),
  ([N E G I,P I L Q,P R S T],[a0,a8,a3,a1,a4,a6,a2,a5,f0,o L R,o M Q,t5,c1,d6,g6,f4,o L Q,b R B,h6,m I S,a G J,i6,f E D,l9,d I D,b5,h R A,g F T,d K I,j T Q,b D G,g L D,o M O,m Q L,m F M]), ([P F J K,P I L Q,P R S T],[a0,a3,a7,a1,a4,a6,a2,a5,f0,o G E,o L R,o M Q,o M R,g6,e5,f4,f E E,o L Q,o E F,o4,l M B,l O R,v4,f D F,f E D,h F M,d I D,q8,h F A,c R E,h1,f S J,j T F,o3,n L O,a S F,h A D,m L D,g J G,f S R,c T T,d D L,n E L,l T L,f I D,f I M,e7,m F B,d E D,l A I,j J T,f B G]),
  ([P F J M,P I L Q,P R S T],[a0,a3,a1,a4,a6,a5,f0,o L R,o M Q,o M R,o M S,b Q K,f4,o L Q,b R B,h6,l O R,f E D,d I D,m7,m J J,b5,j T F,o M D,g J G,h A D,l T M,c T T,j K F,f I D]), ([P I L Q,P R S T],[a0,a3,a7,a1,a4,a6,a2,a5,f0,o L R,o M Q,o M R,o M T,d6,g6,f4,o L Q,h6,o E F,o4,b T B,d M F,e S K,h F T,c T Q,f D F,d I D,b5,q8,b T A,a L F,n0,j T F,c R E,o3,f M A,e T O,f B S,g J G,n L O,b T K,m G O,e R T,e S Q,w6,l T G,g Q E,e M T,o M L,l T L,d0,w5]),
  ([N E L Q,P E G I,N F G I,N A B D,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,f0,o L R,o O A,q0,m6,c T S,o4,q7,b1,b M O,f4,n3,o L Q,c0,e O K,q8,a M R,c T I,c T Q,i8,w9,d0,g7,c D Q,n K K,n K M,n8,b T L,b0,b O S,j O F,j J G,j J M,e Q D,a I D,l O Q,l Q D,b Q F,j Q G,m G F,e Q Q,e Q R,o8,l S J,l S O,g M D,j7,n L I,l A E,j D T,g I J,j6,l L M,i7,i9,e8,j E K,j E L,l3,j Q L,a Q K,m1,w5,g G T,j D S,u2,l R T]), ([N L Q R,N K R S,N I L Q,P M O R],[a0,a4,a5,v6,e3,e5,e S E]),
  ([N A B D,P J K R,P R S T],[a0,a8,a3,a7,a1,a4,a2,a5,f0,o L R,o O A,c I A,h Q B,x8,b1,f4,n3,o L Q,c0,e3,c Q S,c T Q,c R R,w9,n D I,a B E,c T T,d A A,d0,e M B,g7,f B R,j7,h B O,w3,v3,n L I,c Q T,b T L,a M O,b B O,j T T,c M D,i T T,j Q T,j R D,e S B,a O M,w6,j6,o A I,l G I,l G T,n A T,i7,e8,j E L,o A J,j Q L,h2,c K S,j G B,m1,c1,w5,o O B,g G T,j D S,j F J,n G S,n I G,u2,l S D,m O S,f B G,y2,i R T,l R S,e O S]), ([N E I M,P F G I,P J K R,P R S T,N D E G,P E I L,P D F J],[a0,a8,a3,a1,a4,a6,a2,f0,o L R,o O A,o O E,d1,j2,l E R,n3,c0,e3,u9,b O J,f B R,g E M,d R Q,y1,i J B,o G F,h A G,j I K,j T E,n I G,u2,e O K,e S Q,m O T]),
  ([P F G I,P J K R,P R S T,N D E G,P E I L,P D F J],[a0,a3,a7,a1,a4,a6,a2,a5,f0,o L R,o O A,o O E,o O F,c I A,x8,f5,g6,n3,o L Q,c0,e3,u9,b5,a T E,c R R,w9,f B R,g E M,w3,a S F,i5,i J B,n8,m1,f J I,i7,l J A,m G K,e8,d G T,j T K,h A G,j I K,q5,m M S,n G S,u3,x9,e O S,m E Q,l A K]), ([N F J K,P R S T],[a0,b3,a8,a3,a7,a1,a4,a6,a5,f0,o I B,o L R,o O A,c T S,n A Q,f4,n3,o L Q,c0,c T I,f E D,i8,w9,l9,m7,e M B,g7,n K K,n K M,d K G,b L D,o8,e S E,o O D,o O E,g E M,w3,v3,n L I,f G T,i J B,i K E,c F L,n Q B,h T J,b5,n A T,i1,e1,i7,e8,o A K,q8,f G G,u9,c1,o O G,l O S,e M T,e O B,m1,y1,e S O,w4,u3,m E F,m E Q,n I G,l A L,e S Q])
]
private def rsA17 : List (List Lit × List Cid) := [
  ([N F G J,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,f0,o L R,o O A,o O I,b M G,c T S,f4,n3,e O K,o L Q,f9,c0,h5,e5,c T R,c T I,f E D,i8,w9,c D Q,a G I,d G S,d I D,h6,n K L,v6,j I R,n B A,c Q B,h B O,w3,v3,x7,b B M,b L M,w2,j M L,j M M,h1,b O F,a O I,h0,h A G,q5,j T S,u9,u2,u3,u4,m O S,n Q J]), ([P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,f0,o I B,o L R,o O A,o O I,o O J,c T S,g6,f4,n3,o L Q,c0,h5,e5,q0,e7,c T I,f E D,w9,l9,a G I,d I D,n K M,c L A,v6,c K R,d K E,a S F,j I R,f A T,g E M,w3,h R A,x7,o O E,m1,u9,f J I,i J B,x9,j J T,f B F,w4,u3,m E E,m E Q,n I G,l A L,f B G]),
  ([P M O Q,N G J M,N E L Q,P E F I,P F I L,P A B D,P I M O,P O R S,N I L T,P I M Q,N B D J,P L M O],[a0,a3,a1,a4,a2,l O K,h Q T,b4,c0,d5,n5,d J M,f B D,n I E,l4,f B F,c6,w4,f I F]), ([N M Q R,P O Q R,P A B D,N B D J,P D F I,N E L O,P J K Q,P F J K,P F G I,N I L T,N G J M,N K M Q],[a0,a3,a7,a1,a2,b6,f B F,c Q A,f F I,d4,b4,d7,n I I,n6,n M A,m J E,i F L,c K M,o5,t8,f I F,d J Q,m B M,j S L]),
  ([N E I M,P E F I,P A B D,N B D J,P D F I,P F J K,P F G I,N I L T,N E L Q,N D E I,P D G J],[a0,a3,a7,a1,a4,a6,a2,b6,b B R,d R M,d R O,j J T,h5,b S G,j K B,b1,l O R,v4,d J J,f9,c0,h L D,d4,c Q F,n8,f2,o O L,f B B,b8,o O M,h L F,n F F,d J O,c6,j O K,f I F]), ([N I M Q,P O R T,P E I M,P A B D,P D I L,P L M O,P G K M,N B D G,N B D J,P F J Q,P F G J,P F G K,P F J K],[a0,a3,a7,a1,a4,a2,a5,b1,b R T,e7,e5,m I O,m I Q,m I T,b Q M,d I T,d J J,f A S,o2,m B F,f I F,j K K,j O J,g A R,i A K,d J G,l B Q,f I Q,m F E,m F I,n K G,n B S,f B J]),
  ([N B D F,N D E I,N E L Q,P F G J,P F G I,N I L T,P A B D,N D F J],[a0,a3,a7,a1,a4,a6,a2,a5,b6,a I S,a S M,m7,d I I,l9,b1,d I E,f5,e7,a I K,d G T,h5,e5,d K F,b5,x9,a T G,o O O,a T F,b K F,m1,b E D,f B L,b8,f F B,h E T,h I O,c T E,d I O,h I J,c O O,g8,d7,o O Q,h I L,c O T,f A S,m J E,d4,a T L,n8,n6,o5,i F L,i F M,f I F,m B G,m B M,d J I,j S J]), ([P E I M,P I M R,P F G J,P F G I,N E L Q,P A B D,P I M Q,P I M O],[a0,a3,a7,a1,a6,a2,a5,b6,b K I,m1,h I L,d1,b4,b1,b E A,e7,b K G,c S K,c5,c O L,b8,b E B,b L L,c O O,f F I,l F J,c O T,d7,f A S,g A L,m B G,d4,a E T,h S S,f I F,n8,n M A,h D S,t8,d J Q,j O K,f B B,j K J,l F A,x9,h R Q]),
  ([N M O Q,N B D J,P F G J,N D E I,N E I M,N E L O,N D E L,P A B D,P M R S,P F G I,N D F I,P Q R T,P L O Q,N I L T],[a0,b2,a3,a7,a1,a2,a5,f E I,b4,b1,e7,b8,n6,n I I,n M A,a G D,e B A,c K M,t8,d J Q,j O K,f B B,i F A,j J T,l E K,h R T,x9,y2,h R Q,l D F,i G G]), ([P D E G,P G J M,P I M O,N D E M,P F G J,P O R S,P M O Q,N G L Q,P A B D],[a8,a1,a6,q0,f G G,h R T,l J S,g B J,i2,l4]),
  ([N B D J,N M Q R,P F G J,P A B D,N D E I,N E L Q,N D E L,N D E J,P F G I,N D F I,N I L T],[a0,b2,a3,a7,a4,a6,a2,a5,b6,d T A,d T B,a G T,e A Q,i3,d1,b4,a T K,e A R,e A S,v7,g5,e7,h J Q,f8,b L M,h K M,a T J,o O S,d J J,f9,h J T,a S A,d4,c Q A,f F I,n4,n8,d7,f2,o O T,d5,d J M,d L E,w4,f B F,j J T,l E K,o Q A,x9,y2,f J I,h R Q,b G L,l D F,b A L,l Q D,f T K,e F A,l4]), ([P G J M,N G M O,N G I M,P O R S,P L M O,P A B D,P B D J,N M Q R,N D E I,N E I M,N F L Q,P F G J],[a6,a R I,d R M,j J T,m J S,a R G,a J G,y6,f J I,i E F,b A L,g E I,e F A]),
  ([P M O Q,P B D J,P I M O,P O R S,N G I M,P L M O,P A B D,N M Q R,N D E I,N E I M,N F L Q,P F G J,N D F J,N I L Q],[a0,a8,a6,a2,a R I,j2,b4,j M D,d5,a J M,l2,b O L,m J T,o Q D,e E D,f B D,v9,l4,b A K,f J M]), ([N M Q R,N D E L,N D F J,P F G I,N D E I,N I L T,P F G J,N E L Q,P A B D],[a0,b3,b2,a3,a7,a1,a4,a6,a2,a5,b6,d R L,d T A,d T B,o O R,j J E,i3,a B A,d1,b4,b1,e8,f5,g6,h I E,f8,a B D,a Q R,b L M,c5,c I F,b5,f9,h J T,j K L,f I T,c Q A,f F I,n4,e A R,v7,o Q B,c O T,d7,n G Q,f2,o O S,h T A,e F K,h K D,a F M,d4,g B R,n8,b T T,o Q E,b8,c O A,n6,n I I,n M A,d S L,o0,a G D,e B A,c K M,i F Q,i F S,i E K,t8,e F R,d L G,d M G,l F L,l I O,a O Q,h S Q,g4,i G G]),
  ([N D E L,N D E I,N E L Q,P F G I,N I L T,N D F J,P A B D,P F G J],[a0,a8,a3,a7,a1,a4,a6,a2,a5,b6,d T A,d T B,o O R,o Q F,d1,b4,f5,e7,g6,h J Q,f8,c5,h Q K,q9,c0,h J T,f I T,e B K,n4,e A R,e A S,b O L,f2,g T D,h I L,n D A,n F F,n I E,g3,a M J,g B J,t1,m L T,n5,h R T,f J F,h Q T,c1,l T R,f G E,g4,d Q I,f T K,h E K,h R Q,e D F,x9,d J B,n8,j J T,b A K,f B B,f J M,j O K,a J L,d J O]), ([P I L S,N E L S,P E I L],[b J S,b J T])
]
private def rsA18 : List (List Lit × List Cid) := [
  ([P G J M,N A L O,P F I O,P A B D,P F G J,N A L M,N D E I,N E I M,N E L M],[a1,a2,a5,i F A,j J T,l E K,e7,h R T,x9,y2,h R Q,l D F,i G G]), ([N M O Q,N J M R,P A B D,P F J M,N E L O,P E J M,P F G J,N D E I,N E I M,N E L M,P L M O,N D F I,N E L S],[a0,a3,a7,a1,a2,a5,b J B,d R O,d R K,j K B,b1,b Q K,m2,o Q I,b8,c I Q,n F F,m B M,o6,n F B,e B A,e F K,d4,n6,h L I,a G D,i F L,o Q J,f B B,f B F,l F L,l I O,j S L,f G A,d J Q,g4,h S Q,i G G]),
  ([N D E I,N I L T,N E L Q,P F G J,N D F J,P F G I,P A B D],[a0,b3,a1,a4,a6,a2,a5,b6,d R L,o O R,o Q G,h7,d1,b4,f5,e7,f I A,f I B,f I E,f I F,b I T,c5,b5,e M L,o Q I,f G R,f I T,h J T,a T K,e A R,e A S,v7,n D K,n4,a T J,o O S,d7,f2,t8,l4,d S J,e B L,b O L,o Q K,l Q G,f B D,j J T,x9,f J I,b A L,e F A,g B M,l Q D,h R T,b G L,y2]), ([P D E I,P F G J,N D F J,P F G I,P A B D],[a0,a8,a3,a7,a1,a4,a6,a2,a5,b6,a G Q,u9,c7,d1,j2,b4,f5,e7,a G O,q8,e K O,c5,q9,b D G,o4,b G K,b D R,d Q I,a K M,a Q D,e J R,e G T,o E B,a G J,h R T,h Q A,f J Q,f9,c0,f J I,f J J,g B J,c2,c Q F,b A L,d7,f2,t8,n E T,l4,e B L,e E F,e E I,e F A,b O L,g B L,i G M,g B M,n6,w9]),
  ([N E I M,N J M Q,N I L S,N B E I,P B G J,N D E I],[a3,d L A,i Q D,n F F,f B F]), ([P J M O,N G J K,N E L Q,N I L S,N D E L,P D J M],[a0,a3,a7,a2,j O K,b4,b1,n8,n E Q,d4,o2,f A S]),
  ([N M O Q,P O R T,P A B D,P D I L,P L M O,P E I M,N B D G,P F J Q,P F G J,P F G K,N D F J,N D E L,N E L Q,P F I L,N B D I,P B G J,N J M O],[a0,b3,a2,a5,f B B,j J E,c D Q,i O M,i Q R,a J M,j R R,a I L,o O Q,m7]), ([P F G J,N D F J,P A B D,N E L Q,P F G I],[a0,a8,a3,a7,a1,a4,a6,a2,a5,b6,o Q M,a B A,c7,d1,b4,f5,e7,g6,d R K,o Q L,c5,q9,b5,a T D,b K B,c B M,c K D,f K S,g B K,h D D,b K A,c D J,h R T,u3,c1,d T B,m D M,m F D,f8,f G F,f I Q,h F J,d O Q,d O R,g4,n D K,n4,g3,f T L,d7,f2,h R Q,d I Q,x9,d J B,l B M,j R O,b A K,t8,n E T,f J O,a J M,d J D,a I Q,d J Q,d J R,n F A,w4,o Q Q,b B B,j R T,d M I,d O D,j R Q,l B O,o Q O,c G E,c G F,o Q R,h I I,m4,m G J,f B I]),
  ([P M O Q,P G J M,N D F J,N D E F,P G K O,P F G I,P E F G,P E I M,N E L Q],[a0,a4,a6,a5,m1,h B S,e5,b5,m7,l Q I,l E T,o I F]), ([N B D F,P O Q R,P A B D,P E I M,P I M O,P F G I,N F G J,N D F J],[a0,a3,a7,a1,a6,a2,a5,b6,b K F,h I F,b M E,d G S,a S L,c T F,a B A,l9,b1,d I E,b K D,q5,c T E,f K T,d K A,d K E,f B L,a S F,f I I,f I B,f I F,u3,b B R,f J I,j L T,l I G,m B F,m B I,m B M,a K L,x9,t0,o2,m O R,m E L,e Q B,f D M,m Q Q,d J A,d K L,j S G,l L R,i F L,n6]),
  ([P E I M,N D F J,N E L Q,P A B D,P F G I],[a0,a3,a7,a1,a4,a6,a2,a5,b6,o Q S,c7,d1,b4,b1,b E A,a S L,c5,m2,f G B,b Q S,q4,h D A,t1,n D K,n4,d7,f2,t8,n E T,e E F,e E I,c D R,o Q T,v0,b8,o6,o R A,f I R,f I T,d T J,e A J,g5,n F B,e F K,m O B,d4,l I G,n8]), ([P E F G,P O Q R,N E L Q,P G J K,N D J K,P F G I,P I K Q],[a0,a3,a7,a6,t1,n F B,o6,e F K,m O B,d4,l I G,n8]),
  ([P G I O,N E F L,P A B D,N F L O,P F G I,N A L O],[a8,a1,l F K,i G L,c1,h R T]), ([P O Q R,P G J K,P F G I,P A B D,N D E J,N F G J,N E L Q,N D J K,P I K Q],[a0,a8,a3,a7,a1,a6,a2,a5,o R D,q4,f F S,f G A,f G E,h4,d S A,d4,n6,h L I,o R E,m O B,o6,g B J,l T R,h R T,c1]),
  ([P I L S,N E F S,P A B D,P F G I],[a8,a1,a6,g B J,l T R,h R T,c1]), ([N A F L,N M O R,N E L Q,P M O Q,P A B D,N F L M],[a1,i D J,i A T,d J S,j S A])
]
private def rsA19 : List (List Lit × List Cid) := [
  ([N E F G,N B F G,N E L Q,P A B D,P G J K,P I M O,P F G I,N O Q R,N F G J],[a0,a3,a7,a1,a4,a2,a5,b6,q4,c J B,i L E,b1,f F S,f G A,f G E,o E B,q9,b8,h4,o R G,c0,d S B,c Q J,e3,f2,l4,m Q E,o R I,g B R,l J I,m J T,i2,i Q J]), ([P B D F,N F G J,N E L Q,P F G I,P A B D],[a0,a7,a1,a4,a6,a2,a5,b6,a B D,f I R,d1,b4,b1,f L T,d T J,c5,m2,i L E,f I T,b Q S,a T K,e A R,g5,e A J,o R F,b8,o R J,a K E,b B S,f T I,i4,h D A,t1,l O F,c0,n D K,n4,n F D,d7,f2,f F M,l4,e D G,l O Q,b D J,u7,d K Q,d J S,m Q R,j S M,h E B]),
  ([N D F J,P A B D,P F G I,N E L Q],[a0,a3,a7,a1,a4,a6,a2,a5,b6,o Q S,o R B,b4,b1,g6,a S L,o R K,m2,l9,d G S,d I D,m7,b J G,d K A,f S D,h A D,h A E,h A F,q5,a S F,e5,l D D,l O F,a E L,n D K,n4,a I D,f I F,f J I,u9,d7,f2,x9,d R G,d R Q,j K B,l4,n E J,d E G,o R D,f J S,m L A,m O S,b8,m B J,l A A,j R K,a E M,d E M]), ([P I M O,N J M O,N D E I,P D F J,P M O Q,N E L Q,P O R S,N I L S],[m1,l4,y1,e S K]),
  ([P M O Q,P E F G,N E L Q,N I L S,P F G I,P A B D],[a0,a8,a3,a1,a4,a6,a2,a5,b6,o R L,c7,d1,j2,h B S,i4,h D A,l D D,b4,g6,b O J,b5,c0,n4,u9,d5,a T E,f J B,m4,l Q I,f2,a S F,f B R,l E T,l F J,n E T,o R M,f J I,f6,m G K,m M S,g E J,d G T,x9,i E I,j I K,q5,e O O,f I F,j O O,m B K]), ([N F G J,N G J K,P O Q R,N I L S,P F G I,P A B D,P D F J],[a0,a3,a7,a1,a6,d T J,e O G,a S G,q5,c G S,d4,a S F,f I F,n F A,n6,f J I,m B M,e O R,i F L,x9,j S F]),
  ([P D F G,P F G J,P F G I,N D E I,P A B D],[a0,a1,a6,a2,j I K,q5,l F J,f I A]), ([P F G J,P E F G,P A B D,N E L Q,N I L S,P F G I],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a5,o Q S,o R O,h D J,n E M,d1,j2,h B S,l D D,b1,a S K,v0,f E I,b O J,u9,f B L,v9,f J B,o R R,b A K,d G T,l E L,l F B,b L M,f I A,n A T,j J E,j R L,f A S,o2,g A R,h I K,i A K,n K Q,d J D,m5,n F A]),
  ([P E F G,N I L S,P A B D,P F G I,N E L Q],[a0,b2,a3,a7,a1,a6,a2,a5,o R L,o R O,o R S,l D D,l D E,b1,g6,v0,f E I,l1,u9,f G R,b8,a T E,q5,t4,o6,o R Q,a S F,a I D,f I A,f I B,f I F,f J I,f J R,l F E,l I G,j M O,m O B,a J G,o8,d J J,o2,j K B,m B F]), ([N J K Q,P I M O,N I L T,N K O S,N J Q R,N G J K,N F J K],[a0,a3,a7,a2,c E B,f A S,b1,f B J,o2,n K Q,n I D]),
  ([P O Q R,N E I J,P A B D,N D E I,N I L S,N B D G,P F G K,P D F J,N I L T,N G J K,N F J K,N E L S,P L M O],[a0,a3,a7,a1,a4,a2,a5,b6,d R E,m4,m B M,n E M,b1,n F A,v0,f B L,o S A,d4,n6,i F L,j S E,j S K,m K R,d J A,f D A,j K A,n E O,i G J,d J K,h S S]), ([P D E L,N I L S,P D F J,N E L Q,N D E I,P F G K,N I L Q,P A B D,N B D G,N G J K,P L M O,P E G I,P E F J],[a0,a7,a1,a4,a6,a2,a5,b6,f I A,f I E,f I F,u3,c0,b4,b1,l F E,l F J,l S T,m E F,n4,o S B,f2,f B R,b8,m G K,d5,o R M]),
  ([P J K Q,P G K M,N D E L,N B D G,P F G K,N F J Q,N E L Q,N I L S,N I L M],[a0,a3,c G S,n A T,n F A,b L M,m K R,j K K,d J A]), ([P I M O,N I L S,P A B D,P D I L,N G J Q,N D E L,P E I L,N B D G,N K M R,P F G K,N F J K,N F J Q,N E L Q,N I L M,P O R S],[a0,b3,a8,a3,a7,a4,a6,a2,a R A,b O D,l4,j J E,v4,n E M,j2,b1,q0,b O K,e T G,f B M,o Q S,b O J,o S E,f J B,b S K,o8,d I J,o2,w5,j K G,h I K,g A R,n K Q,i A K,m5,d J D,n F A]),
  ([N I L S,P A B D,N E L Q,P F G I],[a0,b3,a8,a3,a1,a4,a6,a2,a5,b6,o R L,o R T,d1,j2,f5,g6,c5,b O J,q9,b5,a T E,a T T,f J B,a S F,a T F,l9,f J I,a K F,d K A,d K B,d K E,d K I,t5,a S K,e7,l O K,x7,b E J,c0,u9,f G R,t4,o S D,d T B,j J A,j R L,j R O,f8,c K L,n D K,n4,f2,o S F,v0,m G K,m4,f B R]), ([N I M O,N K O Q,P L M O,P F G K],[a3,a5,v0,m G K,m4,f B R])
]
private def rsA20 : List (List Lit × List Cid) := [
  ([N O Q R,P D F J,N D E L,P F G K,N I L Q,P L M O,N E L Q],[a0,a7,a4,a2,i8,c0,b4,b1,n8,f B R,b8,b L K,d5,j K F,m G O]), ([N E L M,P D F J,N D E L,N E L Q,N J O Q,P F G K,N B D G,N B D J,P G K M],[a0,a7,a2,j K K,j K L,d I T,d J J,m J G,d4,j O E,n8]),
  ([P A B D,N E L Q,P F G I],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,b6,o R L,o S G,c7,d1,j2,b1,f5,g6,g B J,h A F,m L S,m L T,m M B,m M E,o R G,c5,b O J,b5,a T E,h R T,a S J,f J D,b F E,b F F,b F G,a T T,l B L,c1,f J J,d G T,f I F,f I J,f I O,a T F,f I Q,l O R,j J A,j J E,j R L,l B G,f J M,o S J,n4,a J M,d J D,h Q M,m4,f2,d T E,f B L,o S K,t2,b L M,h J D,m F G,n A T,g8,o8,m F I,n K G,n B S,m5]), ([P E L M,N F J K,N I L M,P B E L,N E L Q],[a0,a3,a7,a4,a2,b L M,b5,b1,n A T,g O L,o8,o2]),
  ([P D F J,N D E L,P F G K,P B D F,N I L M,N E L Q,P M R S,P F I L,P F J L,N D F G],[a0,b3,a3,a7,a4,a2,d T A,a T T,i M L,a S J,g K A,j J E,b5,b4,b1,h K Q,a T F,j J D,o S M,a T B,c0,o S J,a R A,j K F,l F J,g J Q,g J R,o S I,m4,d R E,n E M,o6,e S J,f B L,n F A,n E Q,j K K,o S A,o2,d4,e E Q,n8,m J D,o5]), ([P D G J,P F J M,N F J K,N B L O,P F I O,N A L O,N M O Q,P B D G,N D F I],[a5,b Q K,j K T,i L G,f B B,i F R,j A T,d B L]),
  ([N I L S,N B F G,P M R S,P B D J,P A D E,N E L M,N M O Q,N F J K,P B D G,P F G K,P B D F,P G K Q,N D F J,P O Q R],[a0,a3,a7,a2,a5,b6,b O D,b O E,m J F,m8,e B E,e B F,o6,b4,b1,c G S,d4,n E O,n G G,m J D,t8,f B L,n F A,n6,g T J,h L I,f D A,e B L,l F B,i G D,m K F,o S Q,e E F,e E K,m G S,e F R,i Q F,q2,i F R,h R O,y2,l D F,l L G,j A L,d A M,f L M,i F O,m B G,i Q A]), ([P O Q R,N F J K,N K M Q,P F G I,P M R S,N E L M,P A D E,P F G K,N D F J,N A B D,N D E L],[a0,a3,a7,a6,a2,a5,b O D,b O E,m7,e B D,e B F,d S R,j I O,d1,b4,j K L,b1,f5,h Q A,d4,n F T,m4,c5,c9,g T J,f B L,a M L,j K K,l F B,i S S,l3,e E Q,m I Q,o S R,g K M,z4,b A G,c S B,n M A,t0,f F I,h I L,h Q K,e E E,h K I,e F R,i Q A,q2,f M B,h R O,a O T,y2,v5,l D F,f K R,g M I,d A M]),
  ([P I L S,N E F G,N G J K,N G L M,P A D E,P B D J,N E I M,P F G J,N J M O,N K M Q,P Q R T,P L M Q,P L Q T,P B D G,P F G I],[a8,a6,a5,e G L,g K M,g Q F,h J O,z4,c5,b A J,c S I,n L T,e E D,f F J,h K J,y6,i Q A,q2,f M B,h R O,a O T,y2,v5,l D F,f K R,g M I,d A M]), ([N F J K,N E L M,N E L Q,P F G K,P F G I,N D E L],[a0,a8,a3,a7,a4,a6,a2,a5,b6,b O D,b O E,u8,a S A,d D G,d S R,d S S,d T A,d T B,d8,d1,j2,q5,b4,j K L,b1,f5,h J Q,f8,c5,h K M,b O J,c T T,c9,q9,f9,c0,h J T,u5,o S I,n D K,n4,d7,f2,o S O,e B D,e B E,o S S,d4,f B R,b8,n5,n8,m1,d5,j O I,l I J,l3,o S T,n E O,l4,e E R,i2,e F S,e L G,m K T,i Q T,l O Q,g Q R,b E L,l J I,c4,a O Q]),
  ([P M O Q,P D J M,P B D J,P F I L,P E M O,N E L Q,P F J K,N M O R,N D G J,N E F G,N D E L,N F L Q,P F G M,P I M O],[a0,a3,a6,a2,a5,a J G,a S B,d T A,l J I,m J T,g6,j T M,a O Q,e F A,q4,g4,b A L,e7,d E D,e E A,i A D,m L A,f O Q,l O Q,j F I,i O O,i B J,f K A]), ([N G J K,P D J M,P B D J,P M R S,P B E L,N E F G,P G J M,P A D E,P F G K,P G K O,N D G J,P O Q R,N I L S,P F J K],[a0,a3,a7,a5,e D T,e E A,e E B,o6,q2,c G S,d4,m K G,n G G,m J E,n F A,n6,g T J,e E K,i F R,j A S,h R O,y2,l D F,l L G,j A L,d A M,f L M,i F O,m B G,i Q A]),
  ([N J M O,P G K O,P F I L,P B D J,P M R S,P F G K,P F G M,N I L S,P F J K,N E L Q,N M O R,N D E L,P I M O,N E L M,N F L M],[a0,a3,a7,a2,a5,e F S,e L G,f B D,d D J,d T A,a S A,b M O,i Q F,q2,i Q T,j K E,c D Q,j K J,i2,g Q R,l F B,o T B,w9,o6,o T D,e7,q4,a O Q,f Q F,l D K,e I D,d S A,m O B,d4,n6,g T J,i F R,j A R,d B G]), ([N F G J,P J M O,N F L O,N J M R,N D E L,N A F G,P A D E,N E F G],[h S T,q4,d S J,a O Q,l F L]),
  ([N I L S,P F J K,P F G K,N E L Q,N D E L,P F I L,P M R S,P F G M,P I M O,N E L M,N F L M,N A B D,N K O R],[a0,a8,a3,a7,a4,a6,a2,a5,b6,d D J,d T A,j2,b4,j K L,l F E,m G A,b1,f2,h K Q,t8,c9,l4,c0,f B M,j K K,l F B,l3,e E M,o T E,d5,n E Q,b8,o2,o6,e E Q,e F K,m J D,d4,n6,g T J,h L I,i G O,o T F,m G S,e E F,v9,i K T,i L G,b A R,j A L,i F R,a R O,h4,a B Q,d S J,d B B,j A O]), ([N G K M,N K O Q,P L M O],[a0,a3,a7,a2,b1,c F A,f B L,f B R,m4])
]
private def rsA21 : List (List Lit × List Cid) := [
  ([P I L S,N E F G,P A D E,P F G J,N K M Q,P O Q R,P F G M,P O R S,N A B D,P G K M,P F G I,P B D F],[a0,a3,a7,a4,a6,a2,a5,d9,d1,g Q F,z4,b4,b1,f5,e7,b Q R,c5,b5,g J Q,m4,e A S,j I M,j L A,g5,l3,c9,g K M,b A G,e D T,e E B,d4,n F T,n M A,c S B,f F I,t0,h I L,h Q K,e E E,h K I,e F R,i Q A,q2,f M B,h R O,a O T,y2,v5,l D F,f K R,g M I,d A M]), ([N E L M,N I L S,N E L Q,N D E L,P F G K,P F G I],[a0,a3,a7,a4,a6,a2,a5,b6,d T B,o S G,o T A,b1,f5,f8,h5,e5,m G R,q9,c K L,h3,n D K,n4,d7,o T G]),
  ([P E L M,N G J K,P F I L,P B D F,N I L Q,N I L M,N E L Q],[a0,a3,a7,a4,a2,a5,b L M,b5,b1,c J I,n A T,e A S,f A S,i M K,o2,g O L]), ([P F G J,N D E L,N E L Q,P F G I,P F G K],[a0,a3,a7,a4,a6,a2,a5,b6,d D J,d T A,d T B,d8,u8,d1,q5,b4,b1,f5,e7,h J Q,f8,c5,h K M,c T T,b5,f9,c0,h J T,o T L,o S I,o T I,n4,d S S,j K L,o T K,b O S,j K K,l F B,f2,u5,c9,l3,o T J,b8,n5,m1,d5,o S T]),
  ([N O Q R,N D E L,P F G I,N E L Q,P F G K],[a0,a3,a7,a4,a6,a2,a5,d D J,d T A,d8,u8,o T M,i8,d1,q5,b1,f5,h J Q,n8,c5,h K M,z5,d T L,b8,b5,f9,c0,j O J,c D R,m O M,b L K,i5,n5,c9,l I J,o T K,d E O,d K A,q4,g B J,g Q F,z4,f T K,a O Q,h S T,d B G,c S I,n L T,h4,i1,f M B,f F J,q2,i Q O,y6,d B B,l J G,l T S,m M R,f K D]), ([P I L S,N K M Q,P O Q R,N D E L,N A B D,N F G J,P A D E,P F G I],[a0,a3,a7,a4,a6,a2,a5,d1,g B J,g Q F,h A F,t1,z4,f5,c5,d F S,h S T,d B G,c T T,d E O,q4,b5,f M B,g J Q,f T K,a O Q,m4,g5,h4,c9,d S A,q2,d4,e F R,h L I,n M A,l F L,f F I,f3,h M M]),
  ([N D E L,P F G K,N E L Q,P F G I],[a0,a3,a7,a4,a6,a2,a5,b6,d D J,d T A,u8,o T M,o T O,d1,q5,b4,b1,f5,h J Q,b O D,c5,c T T,d D L,t9,m2,q9,b5,f9,e5,b Q S,o T Q,o T K,b J K,b L M,f R J,c J I,m J I,m J K,e A S,c A L,i A B,i A Q,i M K,n F A,f O Q,g A R,f L F,j A Q,c M A,t0,o2,h S A,f D M,f O O,e Q S,n E A,j F B,d R I]), ([N F G J,N I L S,N A B D,P F G K,P O Q R,P F G I,N E F G],[a0,a3,a7,a1,a4,a6,a2,a5,b6,b O D,b O I,d K A,q4,c T F,o6,n E M,b4,b1,h5,e5,l9,c T E,m2,l8,h Q T,x6,c Q M,b Q S,e I A,e I D,h4,d D L,c O M,e G O,n F F,d7,n F B,t8,e L A,m O B,d4,n6,g T J,h L I,i G D,i T O,j A R,g5,d B G,i L E,c9,i F R,d S J,q2,i Q O,e F R,y6,d B B,l F L,l J J,f K B,m M A]),
  ([N D F I,P A D E,N B L O,N J M R,P J M O,N A L O,P D G J,N E L O,N A B D,N I O Q,P G K M],[a0,a2,a5,e B A,j L A,g6,l3,a T E,i L G,e B L,i F R,j A T,l I O,h S L,i K T,d S J,a B Q,j A L,j A O,h4,d B B]), ([P A D E,P J R S,P G K M,N I O Q,P F K Q,P I M O,N B L O,P B D F,N E I J,N A L O,N E L S,N I L S,P F I L,P F G K,P J K Q,N J M R,P J M O,P D G J,N E L O,N A B D],[a0,a3,a7,b6,b O S,o T T,h Q A,v4,d9,j A B,a M L,b L K,e I D,m J D,m J E,l F B,f Q F,g0,c4,f D A,l I O,m B D,n E O,e B L,b S M,i L B,d Q G,i S O,l L F,d A M,i F O]),
  ([P J M O,P F K Q,P F I L,N E F G,N I O Q,P G K M,P I M O,N B L O,P B D F,N E I J,N A L O,N I L S,P F G K,P J K Q,N J M R,N E L O,N A B D,P D E L,P L O T,P F G J,N F L O],[a8,a1,a6,a5,b6,e K I,m G S,m G T,j2,n E Q,c E J,e E F,e K A,t0,f B K,g F Q,c S B,g I T,q A A,n2,d D D,l8,l D G]), ([N A D E,N D E J,P F I L,N E F G],[a1,a2,a5,j3,n2,h4,l8]),
  ([N D G J,P B D J,N B F G,N E L M,N I L S,N M O Q,P A D E,P F G K,P B D F,N D F J,P O Q R,P B E L,N E F G,N G J K,P G J M,P D J M,N K Q R,N A B D],[a0,a7,a2,b6,a J G,b A Q,c Q G,b1,e E Q,e E O,c O M,d7,o S R,o T D]), ([N F I O,N D F J,N I L S,P F G K,N I O Q,P J K Q],[a0,a3,b6,m J D,m J E,h Q A,e B E,g0,n E O,f D A]),
  ([P J K Q,P B D F,P F G K,N I L S,P O Q R,N A B D,P F I L,P D E L,P F G J,P L M O,N E L Q],[a0,a3,a7,a1,a4,a2,a5,b6,l Q E,h Q A,m4,o6,d4,a I D,g I I,h O Q,b4,b1,e7,c Q G,v0,n8,n6,g T J,h L I,a I B,o T I,e T F,f F D,c O M,a M L,l F B,c R T,d7,i S J,i S S,t8,e D D,q A B,e F R,e L F,e S J,f B B,i S F,i S I,q A D,q A F,j A B,j K T,g5,q A E,c9]), ([P B D F,N I L S,P L M O,P F I L,P F G K,P O Q R,N A B D,P D E L,P F G J,N E L Q],[a0,a8,a3,a7,a1,a4,a6,a2,a5,q A G,m4,g I I,h O Q,n E M,j2,b4,b1,e7,v0,l F J,o T I,m2,c E B,e J R,f A S,l F B,b Q S,b G K,n F B,o2,q8,b Q T,c I Q,e G O,n E Q,n M J,l8,e S J,n K Q,n2,f B J,n F A,b Q M,d R E,d Q D,i A A,l F E,f O J,e B D,i S I])
]
private def rsA22 : List (List Lit × List Cid) := [
  ([N B D F,N E F G,N A B D],[a1,c T T,l9,a M T,i K O]), ([N I L S,P O Q R,P F G K,N E L Q,P F G I],[a0,a1,a4,a6,a5,o S G,o T R,h O Q,d1,f5,c5,b5,g I I,o T I,l F B,o T S,q A J,q A I]),
  ([N F G J,P O Q R,N L S T,N M O Q,P B D J,P I L S,P F I L,P F L S,N B F G,N E F G],[a0,a3,a7,a1,a4,a2,a5,d B G,d L M,d E O,q4,i L E,h O Q,b1,f M B,f T K,g F K,c O K,q2,h4,e F R,d S A,d4,h L I,n M A,l F L,f F I,f3,h M M]), ([P O Q R,P F G K,P F G I,N E L Q],[a0,a3,a7,a4,a6,a2,a5,u8,q A K,c T F,h O Q,d1,b4,b1,f5,g Q F,h A F,t1,z4,m L T,c T E,c5,m2,c O K,b5,c T T,b Q S,m4,o T I,g J Q,b O S,j I M,j L A,g5,l3,c9,g K M,q A L,b A G,e7,o T J,e D T,q A D,d4,j K R,h L I,n M A,e L F,f F I,m G S,h Q K,e E E]),
  ([P J M O,P B G I,N E L Q,P F G I,P M O S,P M O Q],[a0,a6,a2,b4,d5,n F M,d6,g R F,g S A,e M K]), ([P D E J,P I L S,N O Q R,P F G I,N E L Q,P F G J,N D F I,N D I J],[a0,a8,a3,a7,a1,a4,a6,a2,a5,b6,a Q R,z1,n1,j2,z4,b1,e A R,j K R,f5,g6,g G S,b8,v4,i L F,q8,e K L,e K R,a L G,b G K,c S B,t0,q A O,e J T,e L G,e L J,n L S,n L F,g Q L,n4,e M E,f2,n K S,g Q K,e K S,l K T,g Q R,n5,m J S,n L T,e L K]),
  ([N J M Q,P Q R T,P I L S,N G L M,P F G J,N E F G,P A D E,N J M O,N E I M,P L M Q,N E L Q,P F G I,N D F I,N M Q R],[a0,a8,a7,a6,a2,a5,u8,y6,f B F,z1,g Q F,g5,e7,j K T,c9,d A I,e D T,e E B,q2,c L Q,f M B,o S T,h R O,n G B,c1,l O R]), ([N D G J,P J M Q,N J M O,P B D J,P I L S,P E J M,P F G I,P A D E,N G J K,N E L Q],[a0,a3,a6,a5,e E D,e E A,e E B,d1,c B K,g Q F,z4,f5,l Q A,c5,c B J,n F S,y2,c R K,f Q Q,h R O,l J Q,f M B,h K M,q2,e3,e G E,h J R,l T Q]),
  ([P J M Q,N J M O,N D F I,P I L S,P E J M,P F G I,P A D E,N G J K,N E L Q],[a0,a8,a3,a6,a2,a5,f R L,u8,f A G,h I S,g5,j L B,c9,q A S,a Q E,b A G,c1,g K M,l O R,l3,f9,j L A,f B Q]), ([N G J M,N J M Q,N L S T,P L M Q,N O Q R],[a0,a4,a6,f B F,m O E,n L T,c0,n5]),
  ([N I L Q,N J M O,P B D J,P F G J,N E F G,P A D E,P I L S,N E I M,N K M Q,P B D G,P F G I,N O Q R,P J K T],[a0,a7,a4,a6,a2,a5,w9,n G B,i8,c0,d1,f5,e7,n5,b5,i5,h K L,o S T]), ([N J M O,P I L S,P F G J,N E F G,N E L Q,P F G I,N D F I,N O Q R,N D E J],[a0,a7,a6,a2,a5,u8,w9,i1,z1,d1,z4,e A R,g5,f5,e7,q A D,v4,m1,c9,n B A,q A T,h K L,q B A,j K T,a J G,e D T,e E A,e E B,c L Q,n B O,q B B,h J Q,c R J,e M J,q A R]),
  ([P I L S,P F G J,N E L Q,P F G I,N E F G,N O Q R,N D I J,P B D F],[a0,a7,a6,a2,a5,b6,d1,b4,b1,c5,b8,g J Q,g5,q A Q,a R K,q B D,d S O,l Q G,d5,d S J,d6,h J Q,h J R,b9,e M K,d7,h K F,n F O]), ([P J M O,N I L S,N E L Q,P M O Q,P F G J],[a0,a8,a6,a2,b6,l Q G,h K G,q0,b4,h O J,l E S,d5,n E Q,h J Q,l O R,e L T,b F J,b9,e K A,d7,t8]),
  ([P I L Q,N J M O,N E F G,P F G I,P B D F,N E L Q],[a0,a8,a3,a4,a6,a2,a5,b6,b J M,u8,d1,d6,g Q E,h J R,l O R,f5,t7,c5,h K E,e M K,b B Q,c1,l E E,y8,n0,h K F,e G T,g5,f2,c9,n F R,e F S,e L G,q2,j K R,f M A,j3,h R O]), ([N D F I,N M O R,P M O Q,P F I L,P G J M,N G J K,N D I M,P F G M,P Q S T,P D J M,N I L Q,N F L M,N E L Q,N A B D,P M R S],[a0,a3,a6,a2,a5,a T I,j K T,g5,e D G,d E D,e E A,c9,l O Q,e3,i Q T,i O Q,g Q R,m J T,e F A,e K F,b A L,j K Q,i A D,y2,f O Q,l D F,a O E,f K A,a R F,i B J,i2,j F I])
]
private def rsA23 : List (List Lit × List Cid) := [
  ([N D G J,P D G M,P M O Q,P F I L,P E F I,N M O R,P B D J,P D J M,N E L Q,P B D F,P F G K,N M Q R,P L Q R,N I L S,P D G I,N G J K],[a0,a3,a1,a6,a J G,b A Q,d E D,e E A,j I Q,l8,i A D,n E O,a E I,f O Q,e E R,m K T,f S O,l O Q,a O R,i O O,i2,f K A,j F I,i B J]), ([P L Q R,P A D E,N I L S,N M Q S,P B D F,P F J M,P M R S,P F G J,N M O R,P F G K,N E L M,P M O Q,N E L Q,N E I M,P F I L,P B D J,N M Q R,P D G I,N G L M,N G I M,P F G M,P B F L,P L M Q],[a0,a3,a6,a2,a5,b6,e M F,q B F,g Q R,e7,e F S,f B D,m J T,e F A,e K F,b F S,b G T,f Q K,q8,y2,l D F,f Q F,q B J,j J I,j J T,l O Q,i A A,e D G,m K S,m K T,f O I,f O Q,f B K,f D A,i S I,j E G,n E O,m L M,e B E,d Q E,l E M]),
  ([P A D E,P B D J,N M Q S,N E L M,N M O R,P M O Q,N E L Q,P F J M,P L M O,P F I L,N F L R,N I L Q,N I L S,P M R S,P F G J,P F G K,P B D F,P D G I,N G L M,N G I M,P B F L,P L M Q],[a0,a2,a5,b6,c S J,b O L,q B F,f A L,f9,e7,f B D,m1,f F J,q B K,c A A,e K S,e3,c E E,e E A,e J S,f B K,j J T,l D F,i A A,f Q F,f O I,d Q L,j J I,i S I,b F B,l O Q,e B E,e D G,l E M,d Q E,m L K,m L M,f O R,j E G]), ([N A D E,N M O R,P M O Q,P F G M,P B D F,P D F I,P F I L,N G J K,N I L Q,P M R S,P L M O,P G J M,P E J M,N E F G],[a1,a5,a T G,n2,q A D,l8,i S F,b E B,e I B,l D F,f O I,e J A,n E J,d F E,i A B,g K J,g K G,i B R,m J T,e K F]),
  ([P F G J,N E F G,N E L Q,P F G K,P B D F,P F G I],[a0,b3,a7,a1,a4,a6,a2,a5,b6,u8,o T M,q A M,n A Q,d1,x6,b1,f5,e7,a I D,i8,c5,b8,q9,b5,i5,g I I,g L R,h K L,f1,j6,q B E,q B F,q B G,c0,c Q J,g7,f B R,o S I,o T I,c O G,c O M,c Q I,f2,b T L,m G O,c K R,g L K,h K B,m1,n F D,b O S,f E T,d7,f A S,l4,f F M,e F S,e L G,f B D,q B I,a S E,a T G,g J R,i M T,q B M,g K I,n I F,q B L,a I A,c9,l5,j K B,b A Q,a Q G,l D F,l E D,f Q F,i A A,j J I,j R E,f O I,l O Q,b F B,i S J,e D G,m K S,q1,f B K,l E M,d Q E,m L K,m L M,f O R,j E G]), ([N B D J,N E J K,N A B D],[a1,c9,a G R,a R L,i L R]),
  ([P D F I,P E J M,P G J K,N M O R,N E J K,P M O Q,P F G M,P L M O,P A D F,P L Q S,P F I L],[a1,a T G,i A B,f S M,f O I,m J T,i S F,m Q E,d S B]), ([N I L Q,N M O R,P F G M,P G J K,P M O Q,N E J K,P L M O,P A D F,P F I L,P B D J,N F L M,P I M R],[a0,a3,a2,a5,b6,b4,h M J,d5,c O O,e F S,e L G,d7,i Q T,n E J,q B R,j K R,d S B,m Q E,e3,m J T,g Q R]),
  ([N M O R,N F G J,P M O Q,N E L Q,P F G I,N E F G,P B D F,P F G M,P G J K],[a0,b2,a1,a6,a2,a5,b6,u8,q4,f E J,d1,x6,b4,h M J,f5,c5,d D L,c O O,q9,l8,d7,e I B,h4,q B Q,q B S,b J M,d6,g Q E,h J R,q B G,i L E,e M K,l O E,h K F,d S J,n F O]), ([P I L Q,P M O R,P F G I,N E F G,P B D F,N E L Q],[a0,a3,a6,a2,q B G,d6,b4,h K E,n D S]),
  ([N E F G,P B D F,P F G I,N E L Q,P F G K],[a0,a7,a1,a4,a6,a2,a5,b6,u8,q A M,q B O,d1,b4,b1,f5,i8,b O D,b O I,d K A,q4,c5,b8,b5,e5,m G R,m M T,l8,i5,h3,h4,q B T,q B Q,q D A,f9,c0,d5,v6,c Q J,n5,f2,c S G,g T B,l4,i S A,z4,m L T,d B G,i L E,c S I,n L T,g F K,f M B,i1,f F J,q2,i Q O,y6,d B B,l J G,l T S,m M R,f K D]), ([P E F G,N O Q R,P F G K,N E L O,P F G I],[a0,a4,a6,l I J,i4,f B R,c0]),
  ([P F G K,N E L Q,P F G I],[a7,u8,q A M,i8,n8,q D D,q A J,q D B]), ([P M O R,N I L Q,P B E F,P B D J,N F G K,P D E F,P F G I],[a0,a3,a1,a4,a6,a2,a5,b6,c0,d1,b4,f9,g6,c5,l8,e G T,e I A,h4,v6,c J I,c S F,f8,h J T,n4,n D M,f2,l4,g Q F,z4,m L T,w6,g F K,f M B,i L F,q2,d S E,i1,e F R,n G B,i Q O,h Q T,c S I,d B B,n5,f F J,n L T,y6,l J G,l T S,m M R,f K D]),
  ([P I L S,P B F I,N F G K,P F G I],[a6,d1,g Q F,c5,w6,f M B]), ([N B F G,N E G J,N M O R,N F L M,P M O Q,N F L Q,N I L Q,N E J K,P L M O,P A D F,P F I L,P B D J,P I M R,P F M O,N F G K],[a0,a1,a2,w6,b4,f M E,d5,e F S,i Q K,m J T,q B S,e K F,y2,i R K])
]
private def rsA24 : List (List Lit × List Cid) := [
  ([N G J K,P M O Q,N E I M,N M O R,N F L Q,P G J M,N E G J,N E F G],[a1,a6,y2,e G K,q7,b O M,b F S,m J T,e K F]), ([N B L Q,N A B F,N M O R,P A D E,P M O Q,P B E M,P F M O],[j F I,j F M,i2,i B K]),
  ([P M O Q,N I L Q,N E F G,N D F G,P F G I,P B D J,N F G K],[a0,a3,a1,a4,a6,a2,a5,b6,d D M,d E Q,d K B,d O Q,c0,d1,b4,h O J,f5,q D F,c5,d5,q9,b5,c O O,f6,l8,d O J,e F S,e L G,f B D,h K L,d7,b E B,e I B,h4,q2,i Q T,l D F,i R D,b E A,e J A,n E J,q D G,n F D,f F M,g Q S,g S O,q D I,q D J,f L T,q B S,a B M,j K M,d B B,j3,d S B,a K T,m Q B,q D K,f O Q,h T S,i A F,l J I,i D G,i2]), ([N A B F,P G J K,P F G I,P O Q R,N E J K,P I K Q,N F G K],[a0,a3,a7,a6,w6,g Q F,n F B,o6,e L A,m O B,d4,j A R,g T J]),
  ([N I L S,N E F O,P B E F,N M O Q,P B D J,P A B F,N E F I,N D E J,N K M Q,P M R S],[a0,a3,a7,a2,a5,b4,b1,e I A,h4,t8,b8,n F F,d S A,d S J,o6,d4,e I D,n6,h L I,i F R,q2,i Q O,e F R,y6,d B B,l F L,l J J,f K B,m M A]), ([P G J K,N M O Q,P B D J,N E F G,P F G I,N K M Q,P M R S,N F G K],[a0,a3,a7,a1,a6,a2,a5,b M J,b O G,d K B,d O Q,d1,b1,c5,b8,l8,e G O,h4,q D M,f L T,i L E,j3,d S A,d4,n6,i G A,q D O,z4,m L T,q A L]),
  ([P I L S,N M O Q,N K M Q,P B D J,P D E F,P L O Q,N F G K,P F G I],[a0,a3,a7,a1,a6,a2,a5,q D G,z4,m L T,b4,b1,g6,q2,g F K,b8,i L F,e F R,h L I,n M A,l F L,f F I,f3,h Q K]), ([N I L Q,P B D J,N F G K,P B D G,P F G I,N E F G,N D F G],[a0,a8,b2,a3,a7,a1,a4,a6,a2,a5,b6,d K B,d O Q,d D M,q D L,c7,d1,j2,b4,b1,f9,q D F,f E I,c5,b O J,b8,c O O,l8,j4,h Q M,d7,e I L,q D Q,b O F,d T J,e I G,d4,n6,g T J,h L I,q D R,i G E,a M L,t8,o6,e B L,e I D,i G D,o S Q,e E F,i S R,m G S,w6,e F R,i F R,q2]),
  ([N E F G,N E L Q,P F G I],[a0,a7,a1,a6,a2,a5,b6,u8,q D E,d1,b4,b1,g6,q A J,d O Q,c5,x6,l8,a S S,h4,a S R,q B Q,l3,q D S,b J M,d6,g Q E,h J R,q B G,q D A,t7,w6,e M K,c O O,l G K,f M A,h K F,d7,i L F,n F O,d S J]), ([N B F I,N G I O,N I L T,N I L Q,N J M R,N I L S,P O R S,P B D G,P B D J],[a0,a8,a3,a7,a2,a5,f A I,b1,d M B,d M D,q2,g6,l4,n F F,i L G,e F S,y6,e E F,d5,m O D,b8,o6]),
  ([P O Q R,N D F G,P A B E,P B D G,N E L Q,P I K Q,P F G I,N D J K],[a0,a3,a7,a6,a2,a5,a I K,q D T,c G R,d1,f5,i4,t1,o R D,c5,n F A,n F B,o6,d T J,o T L,e F K,l O G,l F J,d4,c E R,e E K,n6,c E Q,i L D,e A F,i F O,l L E]), ([P D G J,N D F G,P E F G,P A B E,P O R S,P L M O,N I L S,N J M R,N J M O,P B D G,N B L M,N E I J],[a0,a4,i S L,i L D,c7,c E J,f B D,n E T,g E J,l4,c E L,i E L,e A D,l G L]),
  ([P A B F,P B D J,N E L Q,P F G I],[a0,a3,a7,a1,a4,a6,a2,a5,b6,u8,q D E,q D T,d1,f L T,b4,b1,f5,a B B,a B E,f T I,g E R,i4,h D A,t1,h D D,l O F,c5,a K E,d L O,d L Q,w0,i L T,b5,f S D,i L S,a B O,c0,n D K,n4,c A R,a S R,d7,f2,n F B,l3,t8,e F K,q E B,l Q E,n A T,d4,b8,b L M,n8,d5,l E T,l I G,f A Q,q E A,h T R,f O I,q E D,e E D,l F A,o I F,d L L,c K O,n F D,l4,f F M,e F S,n I F,i O S,i Q K,l Q D,l O I,m Q E,m R D,e F M]), ([N D F G,N M Q S,N M O R,N E L Q,P E F G,P B F G,P M O Q,P D F M,N F G J,N F G K],[b6,a I J,a S T,a T A,d T J,d T Q,g L A,l O I,m Q E,m R D,f D M]),
  ([P G J K,N G M Q,N M Q S,N F J K,N D E G,N M O R,N G M O,N E L M],[a2,b6,m Q E,l F I,b S O,d Q S,e T D,m R B]), ([N O Q R,N M O R,P B D M,P F G I,N D G J,N E L Q,P B F G,P E F M,P B D I],[a0,b2,a3,a7,a1,a4,a6,a2,a5,b6,c S L,u8,q D E,q D T,i8,c7,g Q E,g Q F,g Q G,b4,b1,b E B,f6,f F Q,e8,i3,n8,c0,b8,b B R,n E T,b L M,g L K,l O Q,d5,n F D,q7,e E I,e D G,e S K,f F M,l I I,a T I,n I F,a S F,q E F,x6,h0,d0,j J L,j M G,l Q D,e Q L,l O I,q E G,d E D,e E A,i A D,e3,n E O,f O Q,e T S,j E Q,l B F])
]
private def rsA25 : List (List Lit × List Cid) := [
  ([N G J K,P F K M,P F G I,P B D I,P I M O,P O Q R,P B E L,N E L Q,N D G J],[a0,a3,a7,a1,a4,a6,a2,b6,u8,q D T,d E D,e D T,e E A,e E B,c7,b B S,h D A,t1,c G S,d4,h Q M,b B R,n D K,n E O,o6,n G G,n F A,n8,n6,g T J,e E G,q7,d7,e T S,e E K,j A I,l I I,a E A,y2,d T J,l L G,x6,q5,i G B,d0,f R T,w5,l A T,m B G]), ([P J K R,P D F G,P F G I,N I O Q,P G J K,P O R S,P B D L,N J Q R],[a0,a7,c M A,x8,m O B,g M A,j Q S]),
  ([P D F G,P I M O,N I O Q,P G J K,P F G I,P E F G,P B D L,N G I Q,N D E J,N A B D],[a0,a3,a7,a1,a4,a6,a2,b6,b B S,v4,x6,h A E,h A F,h A G,q5,b1,b B R,h0,f D J,n4,n E M,g I I,q7,t4,g I S,f2,l F I,l F E,l S S,d D B,d Q R,d Q S,c A L,c A Q,n F A,q E K,b S O,e T D,n D T,f R Q,l I G,m O B,b S L,o8,m5,o2,n K Q,n I D]), ([N M O R,N D G J,N E L Q,P F G I,N D E J,P B D I,P B D J,N J M O],[a0,b2,a3,a7,a4,a6,a2,a5,b6,u8,q D E,q D T,q E E,c M Q,d O J,e F S,e S K,f E J,d1,f6,g M F,t1,l O F,w6,f E G,a K B,b S F,c5,h D E,i O Q,i M I,i M R,q E I,o6,q E J,b O G,q E L,d D L,t9,h9,d T Q,c A L,c A R,n F A,o R D,i S M,j A J,j K O,g5,g T J,g Q J,i A B,d4,c D B,f O J,c M A,z6,f E E,f D M,f O O,n E A]),
  ([N D G J,N J M O,P F G I,N E L Q,N D E J,P B D J,P B D I],[a0,a3,a1,a4,a6,a5,b6,e E D,u8,q D E,q D T,q E E,q E M,c7,f5,b B S,g E R,i4,h D A,t1,w6,b5,b B R,c0,n4,i M R,q7,e Q A,f2,g O K,g E J,n E T,l4,l E T,l F A,e E I,y5,v0,e D Q,m M S,o I F,m4,d E D,y2,d T J,e E A,e E B,d0,e S A,g7,a E A,i A D,l G Q,q5,e3,n E O,n G G,i E R,f O Q,e T S,f R T,j O A,j E M,m B I,l B B]), ([N I M O,P F K O,P D F G,N E I J,N J M O,P D F K,P B D G,P D G J,P E K M,P O R S,P L M O],[a1,a5,f6,u0,i S G,i S L,a O M,e O K,l G O,j I K,i S E]),
  ([P J K R,P D F G,P E F G,N E L M,P B D G,P D G J,N J M O,P F G I,P D F K,P E K M],[a0,a4,a6,a2,b6,a I I,g K S,h A B,h A E,h A F,l F J,i M I,b5,n B O,n D K,n4,n E O,d7,f2,e T S,g L T,b T Q,q E Q,l4,f B D,i S L,j M K,f O L,d F R,i A F]), ([P D F G,N J M O,P B D G,P D G J,P E K M,P E F G,N E L M,P F G I,N A B D],[a0,b3,a1,a4,a6,a2,b6,b B S,g K R,x6,h A B,h A D,h A E,h A F,l F J,b B R,d0,b5,c0,n4,q7,q E R,o T I,f2,c E E,e O I,l F B,c E D,j I K,l F A,e Q A,d Q T,f B D,u0,l4,i S E,l G R]),
  ([N J M O,P B D G,N E L Q,P F G I,N D E J,P B D J],[a0,b3,a8,a3,a4,a6,a2,a5,b6,u8,q D E,q D T,i1,q E E,f A G,c7,d1,f5,g M F,i4,h D A,t1,b K M,w6,d B K,c5,b5,n D K,n4,i M R,a L B,d7,f2,a J B,t8,n E T,q E O,d S L,g K R,i K T,b O F,o S M,l F J,q E S,d D M,d T J,d T Q,l F A,c E I,c E J,f B B,f B D,c E D,m4,u0,l4,e3,f B I,q E D,e A R,l O O,i A B,o0,f O Q,h S K,j F G]), ([N G J K,N D F G,P J M O,N E L Q,P B D G,P E J M,P F G I],[a0,a3,a7,a6,a2,b6,d T J,l Q G,q D E,q D T,b4,b1,a S S,b O B,d D M,h9,b D D,h D A,t1,l O F,l O G,b8,q1,n D K,c A R,c E A,d7,q E B,d4,t8,n8,g T J,l I O,j A O,e B L,h S K]),
  ([N D F G,P J M O,N E L Q,P F G I,P B D J,P B D G,P E J M],[a0,a3,a7,a4,a6,a2,a5,b6,q D E,q D T,q E E,l Q G,q F A,b4,b1,h9,d T Q,h D A,t1,l O F,w6,v0,c D S,b8,c D T,n D K,n E Q,c A R,i M R,g Q I,c E G,c A L,d7,t0,o R D,n F A,j A J,j K O,g T J,g Q J,l I K,d4,c D B,g O Q,c M A,z6,f D M,n E A]), ([P B D G,P B D J,N D E J,P F G I,N E L Q],[a0,a3,a7,a1,a4,a6,a2,a5,b6,u8,q D E,q D T,q E E,q E T,c7,b4,b1,f5,i4,h D A,t1,h D D,l O F,w6,d B K,c I E,b5,d5,n D K,n E Q,i M I,i M R,a L B,e T F,b8,d7,t0,o2,a J B,o6,t8,n G O,e Q B,d S J,q F B,x6,q5,q E L,d0,g I I,f A S,q E J,l F J,d4,g K T,n6,g T J,d G L,e O M,i G K,j A G,j A K,j I K,a F D,l B E,d2,e T S,l L I,m Q S,d F F]),
  ([P J M O,P D F G,N E I J,P D G K,N J M R,P E K O,P E G J,N E L Q,N F J K,N F G K,N I L S,N I L Q],[a0,a3,a7,a1,a2,e K I,b1,d5,n E Q,b8,o2,o6,e Q B,o8,d4,n8,g T J,l I T,i T T,e O M,a Q K,j I K,l L I,d2]), ([P O Q R,P E G J,P D G K,P B D I,P D E L,N F G K,P F G I,P E F G,N J M O],[a0,a3,a7,a1,a4,a6,a2,a5,b6,a S R,b D A,h B S,h D A,t1,b5,n D K,o6,g I I,m4,d7,l F E,l F I,v0,e S J,f B B,a T S,l F A,d F R,e O G,e O I,e O J,i A F,c G S,d4,n E O,n G G,n F A,f O M,e T S,g I T,e O R,j A I,l L G,l A T,d2,m B G,y1]),
  ([N F G J,P F K O,P O R S,N I L S,P D G K,P B D I,P I O Q,P M O Q,P B D M,P E K O,P M R S,P D E L,N F G K,P F G I,N I L T,N I L Q,N G J K],[a0,a3,a1,a4,a6,a5,b6,a S R,b A Q,b O F,d F R,e G K,e O I,e O J,o6,c7,f5,a S L,i A F,i A G,f T I,e3,n E O,n G G,n E T,b5,d E S,f O Q,f T G,e T S,g I T,e O O,f O I,j E M,j E Q,l A D,l B B,l B F,e S S,m B I,l4,b7,l G M,i S E]), ([P B D J,N D E J,N E L Q,P F G I],[a0,a7,a1,a4,a6,a2,a5,b6,u8,q D E,q D T,q E E,q F D,b4,b1,f5,i4,h D A,t1,h D D,w6,a G L,a J G,l3,e O T,b5,c0,n D K,n4,a I J,i M I,a Q G,a S R,j J O,e Q A,d7,f2,q5,b D A,b G Q,j M S,t8,g I I,b G S,l F E,l F I,l F J,a Q S,q F E,a J M,j Q O,q F F,a K D,g7,i8,w9,n8,g L R,l I G,f A Q,q F G,j I K,j M K,f B D,u0,l4,i S E,i S G,l G O,a O M])
]
private def rsA26 : List (List Lit × List Cid) := [
  ([P F G J,N J M O,P O R S,P L M O,N I L S,P E F G,N A B D,N B D J,P D F G,N E L R,N E L M],[a0,a1,a4,a2,q B Q,l F A,l F J,f B D,j I K,u0,l4,i S E,l G S]), ([N G J K,N D E J,N E L Q,P F G I],[a0,a7,a1,a4,a6,a2,a5,b6,u8,q D E,q D T,q F I,c7,b4,b1,f5,b O F,i4,h D A,t1,h D D,c9,q B Q,e O T,b5,c0,f D J,n D K,n4,q1,l5,o7,b G I,d7,f2,a S S,b K O,b G J,b G R,t8,n E T,f S D,q5,a B B,g I I,g I S,d B L,l F J,a Q S,q F E,j6,q F J,q F F,d F R,e O I,e O J,e O O,g7,w9,n D I,n G G,l Q B,l Q D,q F G,g I T,e S S,a I E,i B G,i T E,e Q L,m B K]),
  ([P D F G,N D E J,P F G I,N E L Q],[a0,a3,a7,a1,a4,a6,a2,b6,u8,q D E,q D T,q F I,q F K,f S D,h A B,h A E,h A F,q5,b1,b B S,g E R,l O F,c9,b O G,a B B,b5,n4,a I D,b B R,j J K,d B G,g I I,f2,q7,l E T,l F I,l F J,j J Q,m M S,a Q G,a Q S,l4,q E L,d A I,j6,o6,b8,q E I,l Q D,a J K,d O E]), ([P M O Q,P G K R,N G O Q,P G J K,N I L S,P I M O,P L M O],[a3,b6,n F D,h Q T,m R F,m Q I,f D M]),
  ([P G Q R,P Q R T,P E F G,P F G O,N I L S,P D E L,N O S T,N G I R],[a1,m T B,c D L,m A T,n G I,g I T]), ([P K R S,P D E L,P O Q R,P E F G,N D F G,P F G O,P G K S,P O Q T,P I M O,N K Q R,P G K R,P G J K,P F G M,P F G I],[a0,b3,a3,a7,a1,a6,a2,b6,h D J,v4,a I D,g M F,h D A,t1,h D D,l1,g I I,a I B,f D J,n E O,o6,g I S,e B E,l S S,l F E,z6,d A O,n E A,f L G,l I G,l I K,m O B,m Q T,f D K,n I D,c T J,q F O,f D L,e A F,c F D,l L O,m B A,n M A,f L M]),
  ([P J K R,P F G M,P E F G,P B E L,P O R S,N M O R,P G J K],[a0,a7,m Q E,x8,l I K,g O O]), ([N D E J,N E L Q,P F G I],[a0,a3,a7,a4,a6,a2,a5,b6,u8,q D E,q D T,q F I,q F K,q F L,d1,b1,f5,h D A,t1,l O F,c9,a S S,c T T,d D M,h9,d T Q,d T R,c5,b5,n D K,n4,j K O,g5,j O Q,q1,c A R,d7,f2,b M Q,i A Q,i M K,l O J,e5,n F B,h D O,l4,q F M,c D B,q F R,b8,f F D,z6,f D M,n E A,q F Q,j K L,j O J,g A R,g A T,t0]),
  ([P O Q R,N J Q R,P F G I,N A B D,P E F G,P G K Q,P D E J,P L O Q],[a0,a3,a1,a4,a6,a2,b6,c O A,b B S,n6,g T J,h B S,h D A,t1,b4,c8,b B R,i T S,b5,n D K,q7,d F O,l L J,l L K,a M L,m4,d7,a Q I,d D D,d Q T,i S F,t8,l S G,a E D,e L F,c E D,c E Q,i G F,n E O,e A F,e T S,x6,l B E,d0]), ([N M O R,P M O Q,P F G I,P E F G,P D E J],[a0,b2,a1,a6,a2,b B S,f E J,i4,l D E,b4,b B R,a R Q,i M G,d5,q7,g I I,g L R,e L G,f B D,a Q F,i S F,l F A,j M O,f O I,d F R,i A F]),
  ([N O Q R,N A B D,P F G I,P E F G,P D E J],[a0,b3,a7,a1,a4,a6,a2,b6,b B S,g I F,c7,h B S,i4,h D A,t1,b4,b1,b B R,b I R,b5,c0,n D K,n4,b8,q7,b I S,e M B,g7,d7,f2,q G A,a Q I,a Q T,b L G,t8,n E T,u0,l4,i S E,i S F,i S G,l G L,l G O,l S F,a O M,c E L,d0,e A D,x6]), ([N J M O,P D F J,P D G J,P E F G,P F G I,N A B D,P B D I,P E G J,P D E L,N F G K,P O Q R],[a0,a8,a3,a1,a4,a6,q F F,b F L,c L M,h B S,l3,q7,b5,a Q J,g I I,m4,d S O,f B B,q E S,l F A,l1]),
  ([N E L Q,P F G I],[a0,b3,a3,a7,a1,a6,a2,u8,q D E,q D T,q F S,b4,b1,b B S,g E R,t1,l D E,a I A,g I F,q G B,b B R,a O I,a R Q,a G S,b I R,q7,b I S,a Q F,a Q I,a K R,a G M,q G D,n E Q,o2,e K J,e L A,e Q B,c G R,d4,n F A,q F T]), ([P E G J,P D F I,P O Q R,P I K Q,P K R S,P O S T,P E L O,N A B D,P F G I,P G J K],[a0,a3,a7,a1,a4,a6,a2,a5,h J G,l J B,l E Q,l F I,f5,e7,j1,h J K,b5,v0,g I I,g I A,q5,c T T,d D L,i M K,i A Q,f L F,g O Q,i F I,h S A,n E A,f Q A,d R I,j G T]),
  ([N L O Q,N A B D,P E F G,P F G I,P O Q R,P O S T,N K Q R],[a0,b3,b2,a3,a7,a1,a4,a6,a2,a5,b6,b B S,q G E,f7,j1,d4,h B S,n A M,b1,b B R,b L R,c J R,c M D,d G R,e F K,e L A,o8,f A S,b5,x2,q7,f D M,h T M,g5,g I F,e5,h D J,m M T,f A K,a S F,q G F,a Q G,b F I,d D B,d A I,i M O,a L A,g O Q,j B M,g Q B,n E A,l Q Q,c A T,q E L,z6,d D L,d T Q,i A B,l E L,l F B,a D O,f R J,f L F,f Q A,d R I,d B A,j G T]), ([N A B D,P O S T,P F G I,P E F G,P O Q R,N K Q R],[a0,a3,a1,a4,a6,q G E,q G G,h O Q,h B S,t1,c R Q,h J G,x3,b5,o6,c R M,l I G,g I Q,b L K,o T I,g O R,e D R,j K K,i M O,l3])
]
private def rsA27 : List (List Lit × List Cid) := [
  ([N E L M,P A B D,N J M R,N A E F,P J M O,N D E L,P O Q R,P F J L,N K Q R,N D F G,P E F G,P G K M],[a0,a3,a7,a2,l F B,j K L,d G T,e F K,f J B,d4,e B L,h J G,j O K,l I O,d J Q,h S Q]), ([P J M O,P O Q R,P E F G,P F G I],[a0,b3,a8,a3,a7,a1,a6,a2,a5,b6,q G E,h R E,d1,j2,f T I,i4,h D A,t1,b4,b1,v0,c5,b O J,b J O,n D K,o6,n E Q,f B L,d7,b K J,t0,o2,t8,b K D,q G I,f I D,q5,q G J,t2,h J G,d4,e F K,f A S,g5,h D J,f I T,d G S]),
  ([N K Q R,N J K Q,P A B D,N D F G,P F I L],[a2,a5,e F K,f A S,g5,e7,f I T,d G S]), ([P E L M,N D I J,N I L S,P A B D,N I L T,N K L R,P F G I,P O Q R],[a0,a3,a7,a1,a4,a6,a2,a5,o S G,a B A,f I A,n E M,d1,b4,b1,f5,q5,c5,m2,b J K,b5,b Q S,b L K,f L F,h I T,h J G,i M R,v0,e F F,d4,q G L,c O I,n F B,o2,g B A,d L T,h I K,i A K,i A M,n K Q,d J D,d B G,n F A,m I J,f B J]),
  ([P A B D,P O Q R,P E F G,P F G I],[a0,b3,a3,a7,a1,a4,a6,a2,a5,u8,q G K,h O Q,d1,h B S,h D A,t1,h D D,b4,f I D,c5,b5,n D J,o6,m2,q5,j J E,m4,o T I,b Q S,q G M,f B B,j K L,l F B,l F A,d G T,d T J,f I T,e A J,n F B,e F K,m O B,d4,l I G,h J G]), ([P J K Q,N D F G,P G J M,P L M O,P E F G,P O Q R,N G I O,N I O Q],[a0,a3,a7,m O B,d4,d T J,h J G,l F A,b L K]),
  ([N K Q R,P O Q R,P E F G,P F G I],[a0,a3,a7,a1,a4,a6,a2,a5,q G E,q G K,q G O,c T F,d1,h B S,t1,q G I,c5,b5,o6,f D G,f E E,m4,c R S,v0,f B B,g I Q,c L D,q5,c L B,c T T,h D G,q G Q,e F K,j K L,g5,g O L,i M K]), ([P O Q R,P E F G,P F G I],[a0,b3,a3,a7,a1,a6,a2,a5,q G E,q G O,q G R,c T F,n A Q,d1,i4,h D A,t1,n J T,c5,f9,n D J,n F B,c R S,c O I,c I R,g I Q,g O R,e A S,q5,i M K,c T T]),
  ([P B E L,P G K R,P E F G,P F G I,N E L M,P B D F],[a0,b2,a3,a7,a4,a6,a2,b6,q G E,q G S,l E T,i4,t1,n A M,b1,g O R,c0,x2,b8,e3,c E D,f D M,c E E,m Q O,m M S,c J A,n F D,h D I,f F M,z6,g O S,n E G]), ([N E L M,N A B D,P E F G,P F G I,N D F G],[a0,a7,a4,a6,a2,a5,b6,q G S,c T T,d1,h B S,i4,h D A,t1,b4,b1,c5,b5,c0,n4,b8,o T I,f2,d5,l F B,d T Q,q G T,i M K,e A R,g5,l4,c9,e F S,i Q F]),
  ([N A B D,N D F G,P F G I,P E F G],[a0,b3,a7,a1,a4,a6,a2,a5,b6,c T T,q G S,q I A,d1,h B S,i4,h D A,b4,b1,c5,b5,c0,n4,b8,g I I,o T I,f2,g O J,d5,j J E,h J D,i M K,i M R,j6,e F S,f6,j L A,g5,g L K,l3,c9,i M O,i Q K,b A L,h D L,e F A]), ([P B D F,N M O R,N G L M,P E F G,P M O Q,P A B D,N A E L,N A F G,P Q S T,P E F L,N I L Q,P M R S,P F I L],[a6,a5,a B D,i A I,f I T,b R B,i A M,a T K,v7,a L J,b A F,n E J,a L I,h E M,j S Q,d J S,a J R,i D F,i A K,h D L,b A K,e F A,b B D]),
  ([P E L M,N D F G,P E F G,P F G I],[a0,b3,a3,a7,a1,a4,a6,a2,a5,b6,q G E,q G S,q I B,d1,h B S,i4,h D A,l B T,b4,b1,i8,f I A,c5,q9,b5,c0,n D K,n4,b8,j J E,i5,h D K,d7,f2,g A Q,h J A,d5,h J F,h J D,g1,f F M,e8,f6,f B D,q I D,h D F,d G S,d I A,d I B,d I L,h D J,h D L,m D L,a T F,d O E,f I O,i A K,a L S,d J E,i A O,d B Q,i O M,j T M,a S D,f I M,l T A,m F A,f B K,n E F]), ([N D F G,P E F G,P F G I],[a0,a7,a4,a6,a2,a5,b6,q G E,q G S,q I B,q I E,d1,h B S,i4,h D A,t1,l B T,b1,c5,l F D,b5,c0,n D K,n4,b8,o T I,d7,f2,l F B,d G T,f I T,e A R,v7,n F D,l4,n E J,f F M,g B B,g1,q I D]),
  ([P E F G,P F G I],[a0,b2,a7,a1,a4,a6,a2,b6,b B S,q G E,q G S,q I F,h B S,i4,h D A,b4,n A M,b1,b B R,x6,q5,b5,n4,h A A,b8,q7,a I D,f I D,g I O,g I Q,g I R,g I I,f2,d5,g L R,h0,e3,n E E,n K S,j M M,f B D,b S O,e S G,j M K,e T D,n G D,e O I,m Q M,l F I,d Q S]), ([N M O R,P M O Q,P E F I,P F I L,N D J K,P A B D,P D G I,P D I L,N D E L,N G J M],[a0,a7,a1,a6,a2,b6,f B D,b4,h O J,f F Q,g T A,d5,c O O,f J L,j T J,d7,a J L,f I L,d J K,m B T,x8,t8,m D F,d J Q,j O K])
]
private def rsA28 : List (List Lit × List Cid) := [
  ([P I L Q,P M O R,P F G I],[a0,a3,a4,a6,a5,b6,d6,h J R,f5,h K E,b5,n0,n K S,f2]), ([P M O Q,N D J K,P A B D,P F G K,P F G I,P E F I,P D G I,P D I L,N G J M],[a0,a3,a1,a4,a6,a5,b6,u8,d1,f5,f I D,c5,b5,q I I,m4,q I J,c0,c Q J,n5,o S I,f2,v6,l4,m F J,l B M,f I Q]),
  ([N E L M,N B D F,P F G I],[a0,a3,a7,a1,a4,a6,a2,a5,q G E,q I G,l9,c7,d1,b1,d I E,q A J,d K A,d K B,d K F,c5,a S F,f I D,e7,a T G,f J I,j K L,a T F,x9,j K J,q I K,c O L,e T F,f B B,f B L,b8,j K G,j K K,h Q M,a I T,d I T,a J T,h K K,m J G,d O G,d4,h J G,o5,j O E,j O K,m J D,a I S,d I G,o6,d J O,h A M,h L F,n M A,f F I]), ([N M O Q,P I M O,P A B D,P E L Q,P D I L,P L M O,P E L M,P E I M,N G J K,N D F G,P F I L],[a0,b3,b2,a3,a7,a1,a2,b L K,b L A,f I A,b1,b L B,j J E,b8,f F B,b L E,h J G,c T E,d4,h I J,c E B,f A S,c O O,g8,o2,c O T,g A R,h I L,i A K,d J D,d J G,l B Q,f I Q,m F F,m F I,f B J,n B S]),
  ([P L Q R,N A E L,N G J K,P G J M,N B D I,P M O Q,P I M O,N M O R,P A B D,P F G M,P E L Q,P E F L],[a3,a1,a6,a5,h E L,m D G,b M Q,m J T,f I L,d O E,j T M,a L S,i O M,i A O,d B Q]), ([N I L Q,P A B D,P E L Q,N G J K,P F G M,P E F L,P L M O,P E L M,P D I L,P E I M,N D F G,P F I L,P F G K],[a0,b3,a1,a4,a2,b6,f I A,c0,b4,j J E,o S I,q I M,g A Q,h I F,h I G,d5,i A K,c Q J,f F M,d J E,f2,h I J,f B D,q I O,e3,c E E,d M T,f B K,i O M,n E F,j T M,m F A,f I M]),
  ([N B D F,P F G I],[a0,b3,a7,a1,a4,a6,a2,a5,b6,q G E,q I G,q I L,l9,d1,b1,d I E,f5,q A J,d K A,d K B,d K D,d K F,i K O,c5,b J K,b5,f I A,e7,a M T,a T G,b D R,b L K,j J E,a T F,q I Q,f J L,j T F,q I J,d J E,f I L,f I M,c O O,m D D,d7,t0,m D B,m E T,m K E,n D T,f B K]), ([P I L Q,N G L M,P F G I,P A B D],[a0,a8,a3,a7,a1,a6,a2,a5,q G E,q I G,q I J,q I R,o E B,f7,d1,h J R,m J O,b1,f I D,q4,w8,c5,x3,f J A,e7,f T J,b8,g5,h R Q,d I Q,x9,d J B,j K T,b A K,q I I]),
  ([N G J K,N D G J,P A B D,P E L Q,N I L Q,N E F G,N F L M],[a0,a3,a1,x9,e E A,h R Q,e3,g B A,l T T,a F A,f G E,d Q I]), ([N F G J,N I L Q,N D E J,P E L Q,P A B D,P F I L,N B E L,N E F G],[a0,a3,a1,a2,a5,d K A,q4,b R B,a K I,f G E,l D K,l T T,d S B,e3]),
  ([P D E F,N I L Q,N D E J,P E L Q,P A B D,P F I L],[a0,a3,a1,a2,a5,f F S,f G E,h4,l T T,d S B,e3]), ([N M O R,P A B D,P F G I],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,b6,u8,q I G,q I R,a B A,c7,d1,j2,b4,b1,f5,g6,f I D,c5,c O O,f B M,q9,j J E,f I T,d7,e A I,v7,j L A,g5,h K D,c B A,q I S,b J O,f9,n E J,b J E,f L K,f G S,q J A,q J B,e7,d O Q,g4,q I T,b A G,v9,f J J,j K T,b A K,b A R,a J I,d I T,f B D,q I I,a J T,h K K,b8,d O G,h Q M,d4,c R Q,n6,h J G,c R M,i G S,g2,j O K,g B A,d G M,i A L,a F O,d J O,d J Q,h Q K,t8,f F I,g D F,n M A]),
  ([P A B D,P F G I],[a0,b3,a8,a3,a1,a6,a2,a5,u8,q I G,q I R,q J D,a B A,d1,j2,b4,f5,g6,f I D,q I J,c5,b O J,q9,j J E,b J O,f I T,f J B,f G Q,g5,o I S,a Q R,c S F,f L J,q J B,f8,q J A,d O Q,g4,h J T,e7,n D M,q I T,b A G,v9,j K T,b A K,f B B,q I K]), ([P M O Q,P B D J,P F G J,N I L Q,P B D G,P F G I,P A D E,P J K T,P O R S,P I M O,N D G M,P F G M,N F L Q],[a0,a3,a4,a6,a2,a5,q I G,c K R,h K B,m J T,n G B,h Q T,c0,b4,f9,e7,c J I,c B A,e F A,n5,d5,h I J,l4,o S T]),
  ([P L Q R,P F G J,P F G M,P A D E,P F G I,N I L Q,P I M O,P E F L],[a0,a8,a3,a7,a4,a6,a2,a5,b6,q G E,q I G,q I R,q J E,c S F,h E L,v4,c0,d1,j2,b4,b1,f9,e7,b J O,g B A,g O R,b D F,f8,o T I,c5,a F E,h J T,i M K,d F E,n D K,n4,a T K,e A S,j L A,g5,d7,f2,a T J,b K G,l3,c9,i M O,i M Q,b A L,e D T,e E B,d4,q J F,b M D,b8,h J G,o T J,t2,t8,i Q F,e E F,e F R,l I T]), ([P O Q R,P L O Q,N L Q R],[c R Q,c R M])
]
private def rsA29 : List (List Lit × List Cid) := [
  ([N D E F,N I L Q,P F G I],[a0,b3,a8,a7,a4,a6,a2,a5,b6,q G E,q I G,q I R,n B E,c0,d1,b4,b1,w8,f5,b J O,n2,q4,d O Q,d O R,c5,b5,b J R,e7,b D R,o S I,q J G,c O J,e3,v6,c O I,c E E,e E A,f A S,c A O,f B K,d4,f A R,q J I,b8,d5,e S K,f B D,j K T,g J Q,g J T,i M K,n F D,g O J,f F M,l F J,g O S,n E F,b Q O,d R F,d Q E,i A A,l F E,f O I,e B E,i S I]), ([N I L Q,P F G I],[a0,b3,b2,a3,a7,a1,a4,a6,a2,a5,b6,q G E,q I G,q I R,q J E,q J J,h7,c0,d1,n A M,b1,f9,f5,b J O,x6,c5,q9,b5,b J R,b Q Q,l8,o T I,b I T,g F I,b E B,e I B,h4,b K R,e I Q,b E T,q B Q,b K Q,h Q A,c2,c Q F,d7,f2,n E J,g I Q,a O Q,a R Q,d D G,j K K,l T O,d S B,d S E,l3,c A D,e3,n G B,q D S,f Q G,l T T,m D I,h3,b F D,f Q J,c A E,m M R,n G G,n5,o T J,o T Q]),
  ([N F G J,P F G I],[a0,a7,a1,a6,a2,a5,b6,q I G,q J E,q J K,d1,b4,b1,q4,d6,f7,g Q E,h J Q,h J R,m J O,m J Q,q I J,c5,d B G,i L E,q J I,g F E,g F J,c O O,f F E,g8,f M A,q A D,b8,h4,d7,d S B,q B Q,x8,q2,n L E,e F S,h K F,n F O,d S J,l F L,l M D,m M D,f Q G]), ([P F G I],[a0,a7,a6,a2,a5,b6,q I G,q I R,q J E,q J K,q J L,d1,b4,b1,f5,d6,f7,g Q E,h J Q,h J R,q I J,e7,c5,q J I,c O O,f B M,g8,y8,b8,d7,v7,j L A,j L B,g5,l3,c9,g K L,b A G,e E A,x8,n L E,h K F,n F O,e E F,h K G,e F S,e L G,q2,j K R,f M A,j B S,q A D,h R O,a O T,y2,v5,l D F,g M G,d A M,f K Q,f L S,i Q A,m D B]),
  ([P A B E,P I M R,P M R S,P B D J,P D J M,P Q S T,P B E Q,P I L Q,P E I L],[f L S,f K Q,m D B,i Q A]), ([N D F I,P E G Q,P M R S,P I L Q,P F K M,P Q S T,N B E F,P B D J,P D J M,P B E Q,P E I L],[a8,a6,a5,c3,a T K,d D Q,v7,m6,b A D,q J O,d A O,h R M,g M L,g M Q,l D L,m S G]),
  ([P E F I,P F K R,N D I M,P M R S,P F J M,P I L Q,P B D I,P Q S T,P B D J,P F I L,P F K M,P D J M],[a1,a5,b D R,g M G,l M E,q2,x7,j B S,o3,q J Q,a T G,y8,j T F,a T F,a I S,g J I,f J L,y1,d0,m D B,l A T]), ([P B D J,P D J M,P M R S,P I L Q,P Q S T,P E J M,P F I L,P F J M,P F K M,P I M O,P J K R],[a0,b3,a8,a3,a7,a1,a6,a2,a5,b6,c3,b R K,h K R,h7,c J B,v4,f7,b1,b Q K,q2,m3,i R G,x3,g Q M,j D L,a M I,b8,n F L,a K A,e T S,g L R,f1,a J M,g L K,q J R,d K E,g4,e I B,h4,l9,y8,j K R,j3,h R R,f M G,f O F,i R A,m S G]),
  ([N D F I,N B D J,P F I L,P I L Q],[a0,a8,a1,a6,a2,a5,c3,d I E,g5,g6,m6,m3,c9,f F R,h R S,g4,f T O,l M E,c1,f G K]), ([N D F J,P E G Q,P M O Q,P I M O,N B D F],[a8,a1,a2,c3,h0,m7,f G K,h1,c1,h F L]),
  ([N J M O,P J K R,P I L Q,P F I L,P Q S T,N M O R],[a0,b2,a3,a7,a1,a2,a5,b6,b R K,h K R,c M Q,e F S,e L G,e S K,n D G,f E J,f7,x8,b R B,g6,f E G,b S F,x3,c R E,q J S,w9,a I A,q J T,y8,h A O,j T F,l9,n F L,g J G,g J I,d K E,d K I,e T S,l T K,m D E,l M E,l O K,x7,a Q S,q K A,o3,j K F,y1,f I D,m D B,d0,j6,l A T,g L K]), ([N B D J,N E Q S,P M R S,P J K R,N D E I,P M O Q,P I M O,P E L Q,P J M O,N E L O,N J M R],[a0,a1,a2,d J Q,n B M,j O K,h B F,f I D,j6,c9,g L K,j K B,l B A,m D B]),
  ([P D F I,P J M O,P I L Q,P M R S,P J K R,P I M O,P F I L,P O R S,P Q S T],[a0,a3,a7,a1,a2,a5,b6,a T G,b R K,y8,h A J,j T F,h A I,f7,x8,b4,b1,b R B,a T F,h A O,l9,g J I,x3,n F L,n F O,d K E,d K I,m D F,b8,e T S,l O K,x7,g T A,o3,q K D,a J L,g L Q,f J L,l B E,d0]), ([P F J M,P Q S T,P L O R,P O R S,P M O Q,P J M O,N F G L],[a8,c3,m J M,m G E,d F Q,m S M,g B O]),
  ([P J K R,N M O R,P F I L,P I L Q,N L Q S],[a0,a8,a3,a7,a1,a6,a2,a5,b6,c3,b R K,n D G,f7,x8,d6,b4,b1,g6,f F Q,m6,m3,x3,i6,c O O,g8,b8,d7,n L E,q K B,h B F,q K E,a T B,e6,f S E,q K F,e B L,n F O,h E B,m M J,g4,g F B]), ([P Q S T,P L O S,P E J K,P E G Q,P G L Q,P I M O,P M O Q,P E I M,P M R S,P J M O,P D E Q,P F I Q,P D F I],[a0,a8,a1,a2,c3,g O E,g J I,b4,h I R,m D A,m D B,h I B,t0,e O B,d B A,h F L,t5,f K F,f K L,l F T,n A A])
]
private def rsA30 : List (List Lit × List Cid) := [
  ([N F J M,P J M O,P I M O,N L Q S,P M R S,N J K R,P F K M,P I L Q,P F I L],[a0,b3,a8,a3,a7,a1,a6,a2,b6,c3,b S E,b R K,h7,f7,d6,b4,c L R,m F T,b1,q0,e M Q,b S O,e B E,e I I,m K Q,b Q J,x3,i6,e S R,e O M,b S M,e T D,a T E,b D O,b E K,b8,n D T,f S J,j T F,l M E,x7,h B F,h I B,h M K,d D T,o3,a Q R,w5,d S B,g O E,q K I,d B A,c T K,n L D,t0,c J K,m S J,e O B,f K K,h F L,t5]), ([P J M O,P M R S,P I L Q,P F I L,P I M O,N J K R,N L Q S,P F K M],[a0,a8,a3,a7,a2,a5,c3,q K J,f7,b1,m6,m3,x3,b8,g B Q,h A Q,m J M,d G B,b D L,h1,b D K,q K A,g J M,y8,m S G,v7]),
  ([N D F I,P M R S,P F I L,P I L Q,P I M O,N J K R,P E J M],[a0,a8,a3,a7,a2,a5,c3,h K Q,f7,b1,v7,j K R,g5,g6,q J I,d S B,d E G,a T E,b8,h4,a E E,e B E,l M E,h1,h F L,m S G,c1,f R D]), ([P I M R,P K R T,N L Q S,P L M O,P D E Q,P E I M,P M R S,N I L R],[a0,a7,a1,a2,m D B,c J K,b1,g J I,n L B,n L D,c O R,c Q E]),
  ([N M O R,N L Q S,P I L Q,P F I L],[a0,b3,a8,b2,a3,a7,a1,a6,a2,a5,b6,c3,q K G,f E J,f7,d6,b1,b R B,f6,g6,e M Q,c L L,c L R,x3,i6,e T G,f D T,f E G,b8,q K K,e L G,e S K,q K L,y8,h A L,j T F,l9,d K E,d K I,l M E,x7,q K A,o3,y1,b K F,b K D,g J A,j M A,b S O,d G B,e S F,e T D,i B Q,q K M,n D T,e O B,h F L,c1,f Q O,f R D,f R E,l F T,m S F,n A A,f E E]), ([P I Q R,P F I Q],[a8,a3,a1,a5,c3,h E A,m L Q,m3,w8,g F A]),
  ([N L Q S,P F I L,P I L Q],[a0,a4,a5,b6,b R K,q K O,h6,q K Q,b5,n0,n K S,f2]), ([P F I L,P I L Q],[a0,a8,a1,a2,a5,c3,q K R,g6,m3,h D Q,m L O,g4,g F A]),
  ([N J M O,P I M O,P I L Q,P L Q S,N D F J],[a8,a3,a7,a1,a4,a6,z7,l2,c J B,f7,g D D,g R F,h F G,h L R,m S E,z1,e G R,h5,e R D,c1,q J I,n9,a T S,m7,c R J,g G L,w9,c4,q1,h S G,l M O,y3,l M G,c9,g O A,y6,i Q A]), ([P J M O,P F J Q,P D E G,P E F J,P I L Q,N Q S T,N D F J,N E G Q],[a0,a8,a3,a7,a1,a4,a6,a2,z7,f7,a G L,c7,h L R,b4,b1,h5,m G I,a G K,c I D,q J I,a T S,b T D,e B I,b8,l M F,c M I,h Q G,f D S,n I Q,n I R,l M I,f F M,g R F,e D A,g8,o0,i L L,l M J,n J J,n J S,d A Q,n A E,m A B,f K M]),
  ([N D F J,P L Q S,P I L Q],[a0,b3,a8,a3,a7,a1,a4,a6,a5,b6,z7,h O G,f8,c7,d6,g R F,h F G,h L R,h L S,m R Q,m S E,d G A,e G R,h5,c I D,i6,o9,c1,f E R,n9,m8,e B I,g A D,g G F,g G L,c4,a D R,a E J,h E G,h E I,l E G,f T D,n I Q,c M G,f2,y4,l J T,q L A,l2,q K T,l D L,l D R,l M G,f6,f E F,h M R,e F E,l6,f D O,g E E,h M E,x4,l L D,f R F,i E B,m A E,d R K]), ([P M Q R,P G I M,P L Q S,P I L Q],[a0,b3,a8,a3,a7,a1,a4,a6,q L B,h O G,h M E,f7,d6,g D D,g R F,h F G,h L R,m R Q,n B K,i6,n7,i0,c1,e L Q,f E R,q J I,f M Q,g G F,g7,i O E,n O S,l K A,m A E,x4,g G O]),
  ([P E I L,P L M Q,P I L Q,P L Q S,P M O R,N K O R],[a8,a7,a1,a6,z7,m A E,q L B,g R F,h B B,h F G,m S E,i0,b A J,c1,b A I,f G L,g G L,g G O,d0,j6,l M M,n A E,g L I,y0,j Q I,n L L,e T Q]), ([N M Q R,N K O R,P M O R,P I L Q,P L Q S],[a0,a8,b2,a7,a1,a4,a6,a2,q L B,i3,g D D,g R F,h L S,q L E,n1,i0,d K T,d R K,l G J,a G M,h S F,a R M,g L I,d0,n O S,e T Q,n M B,l6,h O M,j L R,e T K]),
  ([P M Q R,P L Q S,P I L Q],[a3,a6,c3,z7,q L D,h L R,b M K,c B A,c R J,z8]), ([P K O R,P D E G,P G I Q,P L Q S,P E J L,N L Q R],[a0,b3,a1,a4,h O G,n0,n I Q,f E R,m A J,n A G,g G O])
]
private def rsA31 : List (List Lit × List Cid) := [
  ([N E I L,N D E F,P F K M,N I L M,N A G I,N D E K,N B D F],[l E B,n O S,d Q F]), ([P L Q S,P I L Q],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,b6,z7,q L B,q L G,h O G,f7,c7,d6,g D D,g R F,h F G,h L R,m S E,b1,e G R,m0,c I D,i6,n7,n1,i0,c1,e L Q,q J I,n9,f M Q,d S F,g G L,b8,i O E,q L I,c O M,q L F,d7,c R G,f6,e T G,h L O,l M O,q L J,o3,m A E,w5,f G L,d0]),
  ([N K O R,N G S T,P D F K,N E G L,P L O R,N D E I,N L Q S,P L M O,N F K O],[a0,a7,a2,a5,e T O,e T Q,b1,n K S,n A J,f6,e T G,l F T,w5]), ([P E G S,P D E G,N I L M,P I L Q,N D E I,N F K O,P D F K],[a0,a8,a3,a7,a1,a4,a6,a2,z7,q L K,a O S,f G L,g G O,b5,d6,h L R,b1,m0,j0,b A J,i6,b A I,g F T,j6,q L L,n0,g L M,n A G,b B J,n L A,j L R,e T J]),
  ([P D E G,N I L M,P D F K,P E I Q,N D E I,P I L Q,N F K O],[a0,a3,a7,a1,a4,a6,a2,a5,b6,z7,q L K,q L M,f7,b5,d6,b1,e A L,e R D,m A I,x3,i6,a O B,n D Q,n0,b8,g F T,d Q F,d7,e T O,n K S,f6,e T G,w5,l D S,l M O,m S L,b I O]), ([N I L M,P D F K,P I L Q,N D E I,N F K O,P E I Q],[a0,b3,a8,a3,a7,a4,a6,a2,a5,b6,c3,z7,q L K,q L O,f7,b5,d6,b1,m0,m F O,c1,x3,h F T,b8,n D O,n D Q,n0,f E T,d7,b T Q,e T O,e T Q,h F J,e T S,n K S,n L E,f6,e T G,h G A,h F L,w5,n F L,e O B,j L J,e S F,j T J,q K M]),
  ([P I L M,N D E J,N F K O,P G I Q,N E I J,P E I L,P I M Q],[a0,a8,b2,a3,a7,a4,a6,a5,b6,b J L,j8,h6,h I L,c B B,m0,i3,g A K,g M S,h F D,l M M,a F F,d B A,o9,t5,f T T,f K K,f K L,m S D,m S I,f E Q,n0,m T S,b T Q,e T O,e T S,m S M,n F I,l G A,d F L]), ([N F K O,P E I L,P I L Q],[a0,a8,a3,a7,a1,a4,a6,t7,q L K,f7,o3,d6,x3,g7,h B E,h G T,n B K,a Q R,q L R,q L Q,e D A,e D B,n0,n G K,n I L,g O G,h F T,m A I,c B M,d B A,t5,c D O,f K M]),
  ([P K O R,P F K O,P E F J,P E I Q,P G I Q,N L Q R,N O Q R],[a0,a8,a3,a7,a1,a4,c3,c Q J,c7,h I A,n0,n I Q,m K A,c I D,b K L,g O G,h F T,m A I,c D K,b K K,o9,c1,g J G,g A I,f G L,j T G,l M F,d0,e B I,i L B]), ([P Q S T,P G Q S,N G S T],[c G J,c G G]),
  ([N E G Q,N G S T,P O R S,P E I L,P L O R,N L Q S,P E G S],[a0,b2,a7,a2,b I Q,b1,q M A,f D I,f E S,n L E,q K R,c O F,g8,l M M,n K S,y0]), ([P L M O,N J M O,P E F J,N E G L,N G L O,N L Q S,P O R S],[e1,n K S,l D R,e S K]),
  ([P E G S,N D F K,P E I L,P I L Q,P D E G],[a0,a8,b2,a3,a7,a1,a4,a6,a2,b6,t7,z7,q L K,q L S,h I E,c J Q,f7,f G L,g G O,o3,c7,j2,d6,q7,b4,b1,z1,m0,h5,x3,d0,g F Q,i6,c D F,b G G,a O B,b F K,g F T,g G I,c4,a Q T,q6,q L T,c O M,f2,d7,q M B,f R D,j G E,c D M,m S M,n F O,n F Q,b I B,l F R,d S J,o0,l G B,i L B,q M D,f K Q,u1,y0,d B F,g M S,i3,f O T,g Q A,i D K,b I G]), ([P M Q R,P B M Q,P E I L,P I L Q,P D E G,N G Q S],[a8,a3,a1,a6,f O T,m S Q,o3,j2,l K A,g F Q,i D K,b F K,q6]),
  ([P I L M,N I L T,P O R S,P B D F,P L M Q,N F J O,N E G S,P E I L],[a0,a8,b2,a4,a6,c J M,m A D,c7,g R B,f E Q,i0,c L F,o0,n F J]), ([N G S T,N G L O,P G I Q,N D E J,N L Q S,P L O R,N E G L,P M R S,P E F J,P O R S,P B D F,P L M Q,N E G S,P E I L],[a0,a3,a7,a4,a2,l F R,m D J,c S F,l G A,b4,b1,q M G,d S B,b5,e3,n K S,q M D,c K G,g8,l G B,n L E,d S J,c L K,n F O])
]
private def rsA32 : List (List Lit × List Cid) := [
  ([P E G Q,N D F K,P I L Q,P D E G,P E I L],[a0,a8,b2,a3,a7,a1,a4,a6,a2,b6,z7,q L K,a Q Q,t7,q M E,f G K,g G L,g G M,o3,j G E,c7,j2,d6,b4,d M A,z1,m0,h5,a R J,m A I,d0,q M F,g F Q,i6,a O B,n D Q,n0,a I L,i3,b F K,g F T,c4,d7,f2,a Q T,m S M,l F R,q M I,c G I,g L O,n F O,n F Q,d S J,o0,l G B,i L B,q M D,g M S,y0]), ([N J M O,P L M O,P I L Q,N E G Q,N E G L,P E I L,N D E J],[a8,a3,a7,a1,a4,a6,a5,b6,z7,q L K,t7,q L S,i1,h I E,f7,o3,d6,z1,m0,h5,x3,a O B,w9,c4,b E L,q L T,l M K,f2,n K S,q M D,e D G,f6,e S K,f A E,g S K,m S M,l M O,n L E,w7,y1,n7,m7,f O F,i O T,j D I]),
  ([P L M O,N D F K,P D E G,P I L Q,P E I L],[a0,b3,a8,a3,a7,a1,a4,a6,a2,b6,z7,q L K,t7,q M E,q M J,h7,f7,o3,j2,b4,b1,z1,m0,h5,b J M,m A I,n A S,x3,g F Q,a O B,b I F,n D Q,n0,b8,b F K,c4,d7,f2,a Q T,n K S,q M K,g8,l M R,n L E,d S J,n F O,n J B,g O I,m E A,l M F,f G M,e B G,d0,i L B]), ([P B G I,P M Q R,P I L Q,P D E G,P E I L,P G I M],[a8,a3,a1,a6,a L R,c A I,o3,j G K,g S R,g F R,f O T,l K A,b F K,i D K,q6]),
  ([P B D F,P E L M,N E L O,N D J K,P E I L,P I L M,P I L Q,P M S T,P D E G,N E G Q,N B G I],[a0,a8,b2,a3,a7,a1,a4,a6,a5,b6,b L K,b J I,t7,l L S,z7,q L K,q L S,l M M,n7,d M L,i0,h I E,g G Q,l J A,d6,l D I,f E J,b J M,z1,m0,h5,x3,i3,c I D,a T O,a O F,b I F,h I L,e B I,q M E,c4,m J A,q L T,f2,n J D,o0,l F R,l M I,g D S,m R S,e G F,a F R,b I K,f O B,h S G,l G D,i R M,c9,g E D,d B A,i T D,i E A]), ([N D F K,P D E G,P I L Q,P E I L],[a0,a8,b2,a3,a7,a1,a4,a6,b6,z7,q L K,t7,q M E,q M J,q M L,f7,o3,c7,q7,m0,h5,m A I,v4,y0,x3,q1,n0,d R M,e J J,l M M,m A D,f2,b J J,i3,f E Q,m A M,m A Q,q M M,q M O,d0,m7,f G I,f G M,f I A,l K A,m D T,j O E,g E E,n F J,e S S,a F S,i D T,h T B,j S D,d J R]),
  ([P A B D,P D F K,P O R S,P F K O,P L O R,P D E G,P E L Q],[a1,f G L,f I D,m A M,j O F]), ([N E G Q,P A B G,P I L Q,P D E G,P E I L],[a0,a8,b2,a3,a7,a1,a4,a6,a2,b6,z7,q L K,t7,q L S,q M Q,h I E,f7,a G L,o3,d6,f M G,b1,z1,m0,h5,b J M,j Q I,x3,n1,i L K,b T L,a O B,b I F,b8,b A I,j K D,c4,l M R,q L T,q M K,f2,y0,q M R,l M M,j6,i3,i R L,j G I,a D M,f O T]),
  ([N E F K,P D F K,N D E F],[a O M,a O O]), ([P D E G,P E I L,P I L Q],[a8,a3,a7,a1,a4,a6,b6,t7,z7,q L K,q L S,q M Q,h I E,f7,o3,j2,d6,z1,m0,h5,x3,g F Q,i6,a O B,b F K,g F T,c4,q M T,q6,q L T,l F S,f2,g S K,m S M,w7,f R D,n7,q M S]),
  ([N L M O,P A D E,P E M Q,P D G L,P E G I,N F G L],[a0,a8,b2,a3,a4,a6,e Q E,b5,h F D,i3,f S A,g B E,j M B,i D R,v2]), ([N M O R,P E I M,P I L Q,P M R S,P D F K,P F K M,P E G I],[a0,a3,a7,a1,a6,a2,a5,c3,z7,q L K,f7,b1,f6,m0,x3,g8,b8,n L E,h F L,e O B,j L J,m D B,j T J,g J I]),
  ([P D F K,N D E G,P O R S,P I L Q,P M R S,P F K O,N D E I],[a0,a8,b2,a7,a1,a6,a2,c3,z7,q L K,c1,b1,b M K,m0,o4,f T O,l Q L,b T L,h G J,w5,j Q D,q O D,n K S,y0,q O B,h F D,a D S,i3,v2,g J D,j M B]), ([N A B D,N I M Q,N O Q R,N J O R,N G L O,N B G L,N B G I,N D J K,N D F K],[a8,a5,c9,d0,i T J,i0,e G F,o0,m J B]),
  ([N L M O,N G L O,N F J K,P D F I,N O Q R,N D F K,P O R S,P E G I,P E M Q,N D E I,N F G L],[a0,a8,b2,a3,a1,a4,a6,c F E,q1,a Q B,d T T,e Q E,f E K,c7,b5,d R B,c B A,c S R,f T M,h F D,h F E,h F R,i3,f E Q,c L E,g B E,g J D,g Q A,h G Q,h F S,i D S,j M B,i R J,n F J,v2,d I Q,n7,i D R,i D Q,q O F,h R S,h T B,i D O,m7,d J R,g9,j S T,e S S]), ([P A B D,N D G I,N A E G,N G L O,P M O Q,N M O R,N G I M,N J M R,N F J K,P G L Q],[a8,c3,d I R,b A J,m6,f J K,e E F,h R S,m7,j L I,e S K,h G B,t3,h S R,d J Q])
]
private def rsA33 : List (List Lit × List Cid) := [
  ([N A B D,N B G I,P O R S,P M O Q,P Q S T,N F G L,N M O R,N J M R,N G I M,P L O R,N D J K,N D F K],[a8,c9,d0,i R A,i0,e F S,e B L,q K F]), ([N B G I,N D E I,N M O R,P M R S,P E L Q,N J M R,P O R S,P I L Q,N A E G,N G L O,N G I M,N D F K],[a0,a8,a3,a7,a1,a6,a2,c3,z7,q L K,a L S,d M R,f7,d6,b1,m6,h1,b M K,m0,i R O,x3,i6,g8,q1,b8,n L E,q O J,f I D,h R S,q O I,m7,a J E,j T J,a J L,f I L,d J Q,m D B,m D F,y1,j O K,e S K]),
  ([P A B D,P M R S,N D E I,P M O Q,P E L Q,N J M R,N M O R,P G J O,N F I L,P O R S,N D F K,P B E Q,P Q S T,P B D Q,N A E G,N G L O,N G I M,P G L Q,N A B G],[a0,a8,a3,a7,a1,a4,a6,c3,d F G,a B F,a B I,m0,a B A,f I D,h5,d F Q,d L K,e O B,h G L,d E E,f L S,a E F,a I G,e R J,b A K,m D B,m D F,m8,i L O,f J L,y1,a J L,e S K,d J Q,j O K]), ([P D F J,N M O R,P G J M,P M O Q,N G I M,N D G I,N B E G,P B D F],[j L I,i L A,e S K,h G B]),
  ([P E I L,P I L Q],[a0,a8,a3,a7,a1,a4,a6,a2,a5,b6,c3,t7,z7,q L K,q L S,q O A,f7,o3,c7,d6,b4,b1,q0,d F Q,m6,b J M,b M K,z1,m0,h5,c1,x3,i6,b F M,f T O,g M L,h F T,l Q L,b8,n D Q,n0,d7,f2,h G J,q O E,a S Q,q1,q O G,n K S,f6,g8,h F L,n L E,e O B,h G A,n F O,n F Q,e O M,q O K,e O O,f M G,j B O,j B T,a D D,q O L,d B L,d0,l3,c9,g K L,q O M,e B L,o J O,g Q O,q J O,e F S]), ([N J M O,N M O R,N G I M,P I L Q],[a8,a7,a1,a4,a6,a2,c3,e L G,e S K,z7,q O O,c B A,j8,m3,h1,e G R,q8,l G J,y3,d K M,c4,a G J,n9,g K L,f M G,j L F,h R R,j3]),
  ([N M O R,N G I M,N D F J,P I L Q],[a0,b3,b2,a7,a1,a6,a2,b6,c3,z7,q L B,q O O,q O Q,h7,f E J,d6,b4,b1,h1,e G R,m0,d F J,m G I,n A S,c O O,g8,e B L,e B G,d7,n L E,n F O,n J B,g A O,g S A,l O A,n9,c4]), ([P K O R,P F J L,N F J K,P E F I,N E I R,P G I Q,N L Q R],[a0,a3,a1,a4,n0,n I Q,b K L,g R T,l O A,n9,c4]),
  ([N B G I,P O R S,N L Q S,N E F K,N D F J,N E I L,N F J K,P E F I],[a8,a7,a1,d M L,d K T,n9,c I D,c4,e B I,i L L,l G G,d A Q,o0,n F Q,n J D,f L D,l O A]), ([N G I M,N I Q S,N D F J,P I L Q],[a0,a3,a4,b6,c3,q O R,c L J,e M T,n0,n F R,f2]),
  ([N J L Q,N D F J,P I L Q],[a0,a8,a3,a7,a1,a4,a6,a2,a5,b6,c3,z7,q L B,q O O,f7,d6,h L R,b1,d F Q,m3,e G R,m0,h5,e L E,f D S,q8,l G J,x3,n I O,n I Q,a T S,m8,b8,d7,f2,e D A,a E F,n J D,l G I,o0,q O T,l G G,w7,f M G,g S A,j G K,c4,g S K,q Q A,h R R,z2,g R R,j3,f6,g I G,n K S,e K B,e K K,g R B,f D O,c L E,f O T,m J B,i D L,e L M,j Q A]), ([P G I M,P B G I,N L Q S,P O R S,P I M Q,P M O Q],[a0,b2,a4,a6,a5,g R O,z2,i3,f6,g R B,n K S,b5]),
  ([N D F J,P I L Q],[a0,a3,a7,a1,a4,a6,a2,a5,b6,z7,q L B,q O O,q Q B,f7,c7,d6,h L R,b1,e G R,h5,q8,d R K,x3,c I D,a T S,e B F,b8,e B I,n G J,m J A,g I E,q O S,e D A,f2,l G I,q O T,q Q D,c B A,q O R,e K B,n K S]), ([P B G I,N E F K,P J M O,N F J M,P M R S,P Q S T,P I L Q],[a0,a8,a3,a7,a1,a6,a2,q L K,q O O,f7,j2,d6,f M G,b4,b1,q8,l G K,x3,g S A,b G K,b8,n F O,g T A,d S J,e I K,e K A,i L M,g S B,j9,h S M]),
  ([N G I M,P O R S,P I L Q],[a0,a8,a3,a7,a1,a4,a6,a2,b6,z7,q L K,q O O,q Q E,f7,h O R,c B A,j8,d6,b4,b1,m0,q8,x3,e K K,c O M,o4,d K M,b8,n K S,d7,a G J,e L S,e T G,g8,q O Q,g K L,l D M,n L E,h A Q,l G K,j L G,e I S,q Q F,n1,i0,d S J,n O S,n F O,g D O]), ([N M O R,N B D F,P G I M,N E I L,P M O Q,N D E K,N D E F],[a0,b2,a7,a2,a5,f E J,h O J,f6,c J E,e T G,g D G,q L J])
]
private def rsA34 : List (List Lit × List Cid) := [
  ([P A G I,P J O Q,P D E I,N B D F,N D E J,N O Q R,P O R S,P B D G,P G L Q,P G I M,P L O R,P I L M],[a0,b2,a3,a1,a4,a6,a F S,c7,a F R,g B T,g D A,g K K,i D M,g D S,i3,f E Q,a O T,f O T,g D J,g E E,g D L,j G G,n B K,n F J,g7,d S L,j Q D,l K B,d0,f G I]), ([N B G I,P G I M,N L Q S,N O Q R,N E I L,P O R S,P G L Q,P L O R,P D F J,P E F I],[a0,b3,a8,b2,a3,a7,a1,a4,a2,b6,h7,i0,d K T,d R K,n9,n1,h O R,l G J,b1,h Q E,a G M,t4,a R M,j3,d S B,b8,d S F,a J D,l G G,q Q I,e S S,n K S,e K K,q Q J,n O S,b T Q,g7,e T S,n B K,n F L,n J A,h M E,f R K,i3,l O A,l O D,e S I]),
  ([P O R S,P I L Q],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,z7,q L K,q O O,q Q E,q Q G,f7,c7,d6,b1,e G R,m0,q8,d K T,d R K,x3,i6,o4,b8,q Q K,a K M,a Q D,w7,a L R,j G K,q Q D,a G J,g S K,c J G,e8,n B J,n B K,g K L,c B B,f O T,g S R,f E S,g7,v2,i D M,g S A,l F S,i D L,n F Q,g9,e I M,e S S,j I L,j9,h T F,i D K,d S L,l K B]), ([N J L M,P B E G,P A B E,P G I Q,P I Q R,P J L R,N L Q R,P D F K,N D J L],[a0,a8,a3,a7,a2,b6,e F Q,j L S,g D M,b1,h T D,e T J,d L D,n L A,n L F,n A G,m A K,f K M]),
  ([P I L Q],[a0,a8,b2,a3,a7,a1,a4,a6,b6,q L K,q O O,q Q E,q Q L,f7,c7,d6,h L R,q8,d F J,d K T,d R K,l G J,f A F,f2,x3,c I D,o4,n4,n0,n I Q,c Q J,a K M,c B I,g A M,g D M,g R T,n B K,c D K,b G E,h S F,n7,n1,i0,q B Q,f O E,d S F,d0,d A G,j D G,j D J,l B D,d B B,q Q M,l D Q,l M Q,h M E,i3]), ([N O R S],[a0,a3,a4,b6,e0,c T E,f2,c0,c T F,c Q J]),
  ([N D E F,N E F J,N E I L,N F L O],[a7,a4,c4,d Q J,h5,x7]), ([P I M Q,N E I L,P G I M,N B G I,P M O Q,P B D J,P F J M],[a0,a8,a3,a7,a1,a4,a2,a5,b6,e0,d3,c A J,n7,h M E,e K Q,n1,l G J,c J F,e K S,l K Q,l L A,f9,c0,d5,j3,q9,y3,c Q A,i1,d7,l K R,y6,q2,i Q T,g Q Q,q Q R,n9,b D T,e G Q,e G T,e I B,h M A,h M B,w2,m S G,f F M,i2,e J A,g E A,f O F,i B E,j D M,i B K]),
  ([N E I L,N B G I,P Q R T,P G I M,P M O Q,P F K O,N A G I,N K Q R],[a8,a7,a1,a4,a6,a5,e0,d3,c A J,d G F,d G G,d K T,d R K,l G I,n1,l G J,d5,c I D,h S F,a R M,j3,d S A,q B Q,n O S,i0,e B I,l2,q Q S,e I A,m I T,h S J,c4,i L L,y3,l G G,l K L,d A Q,o0,y4,n F J,n I M,f L B,f L E,l E O,m A S,n I S,n J R,h L Q]), ([P L M S,P A B E,P E F J,P G J Q,P Q R T,P L Q R,N D F J,P G L M,P A B G,P I L M,P E I L],[a8,a6,m A D,h F E,o9,t5,g A A,f K M,n A I,n A K,y4,l J O]),
  ([N G L Q,P G I O,P I O Q,P M Q R,P A B G,P G L M,P D J O,P B D J,P F J Q,P E F J,P L O Q],[a8,a3,a1,l J O,c F L,g F S,i T J,c1,i D Q,l Q M,g B E]), ([P A B E,N J L M,P M O R,P I O Q,P M Q R,P G L M,P E F J,N B G I,N O Q R,N D F J,P B D J,P G J Q,P I L M,P E I L],[a0,a8,a3,a7,a4,a5,e0,d3,b J L,h I D,n7,i8,h6,c0,o I S,b J J,e F Q,m0,n5,q R A,f D R,n I S,n I T,o0,y4,m I L,e G F,i T F,q R B,h G L,m R T,n A K,i M D,f O B,f K M,i T K,m A M,g E D,i T D,i E A]),
  ([N J L M,P G L M,N D F J,P E F J,P E I L,P I L M,P D F I,P A D F,P M O R,P I O Q,P M Q R,N B G I,N O Q R,P B D J,P G J Q],[a0,a8,a7,a1,a4,a6,e0,d3,a E K,f S I,h S B,q R D,i L L,g G Q,c0,m0,a B S,h S A,d A Q,a E B,g7,f T M,g M T,i R M,c1,f D R,f Q L,f O B,l F S,m R S]), ([P G L Q,P E G M,P M S T,P L Q R],[a8,a3,a6,h G L,m R T,o4,g A G,o9]),
  ([N E G L,P E G M,P Q R T,P G J Q,N D F J,N G L Q,P E F J],[a3,a1,d R A,l J O,g G F,y4,m R R]), ([P I L M,P I O Q,N D F J,P B D J,N B G I,N O Q R,P G I M,N F J K,P D F I,P G J Q,P E F J,P E I L,P M O R,P M Q R],[a0,a8,b2,a7,a1,a4,a5,c3,e0,d3,a I S,c B B,a T S,m8,h I D,d M L,g G Q,b M Q,c0,o I S,g J S,q R E,c I D,h S D,b Q A,n5,b M S,e B I,e Q Q,h E F,l E G,f E Q,q R F,c F K,q R G,f Q L,c1,h F S,q O G,n F J,l Q M,o0,i T F,l Q K,e G F])
]
private def rsA35 : List (List Lit × List Cid) := [
  ([P E G I,N E L M,P B D J,N B G I,N O Q R,N I M Q,N D F J,P L S T],[a0,a8,a3,a7,a6,a2,a5,c3,e0,d3,x5,d M Q,d M L,d M M,h F K,l F J,b1,e8,b M O,b G A,c I G,n E T,d B A,b8,c S L,h G Q,o0,c K R,c M J,o I S,m I G,y5,e G F,e S A,b B L,i T F,i Q F,l O T,f L J]), ([N I M Q,N D F J,P E F J,P G J Q,P B D J,N B G I,N O Q R,P G I M,P E I L],[a0,a8,a3,a7,a4,a2,a5,d3,a O J,d M M,n B K,b1,e A S,e8,a O L,c I G,n5,b8,c S L,e B K,c K R,y5,e5,e S A,m8,e B D,q R I,a D R,b5,n A T,g E J,h J D,h M R,n L T,l D R,q R J,o9,c1,g A F,i E Q,m R K,m R M,y4,l J T]),
  ([P E G L,N E G M,P E F J,N D F J,P I M Q,P G I M,P L Q R,P M O Q,P D E G,P A E G],[a8,a1,a5,d3,a Q L,g T S,c A I,z9,g I O,w2,m O M,m R I,f6,l2,m R L,l O M,l G D,n J E,o0]), ([N E G I,N D F J,P E I L,P B D J,P E F M,P B D I,P A B G,P E F J,P M O Q,P I M Q,P G I M,P G M Q],[a0,a8,a3,a1,a4,a2,a5,b6,e0,d3,a O J,c A J,o9,c1,h M E,c J F,f9,a O L,d5,g G E,b5,c Q A,l2,l E F,d7,m8,e B E,a D R,n B O,e3,q R L,l D R,c F J,f M K,g D Q,h M R,m S L,c F O,i O D,e F S,f6,f R D,f O E,g L K,l M K,l M O,a R F,e D G,i Q A,i2,i B D,j D K,i B I]),
  ([P B D F,P E F J,P G I M,P E I L,P B D J,P G I Q,N B G I,N O Q R],[a0,a8,a3,a7,a1,a4,a2,a5,c3,e0,d3,l0,c A J,c A K,n7,i0,n1,b1,m6,f9,a L L,q R K,b8,a J L,c B T,c J F,h M E,d5,b5,i1,l2,b E L,q R M,b F M,f T S,h F L,h F Q,l O S,a B S,f6,f F J,h J D,n K S,f L K,h G M,i M J,i Q F,m I D,y6]), ([P E G I,P M O R,P D I L,P B D I,P F K M,P D F K,P M Q R,P L Q R,P G I O,P I O Q],[a0,a3,a1,a4,d3,l O T,l Q M,g I O,g Q A,j K G,i R I,h J D,b5]),
  ([P L Q R,P E G L,P G I O,P E F K,P B D I,P D F K,P A B G,N O Q R,P G I M],[a0,a8,a3,a7,a1,a4,a2,a5,e0,d3,c R O,h G L,b1,c0,h G J,b8,g7,w2,b T L,j Q D,j Q I,y5,f6,j Q L,a J Q,e S A,a J J,a D L,f O Q,j E L,e8,q R Q,c1,g F S,z9,m O F,m R L,a M M,l G E,i S D]), ([P E G L,P G I O,P E F K,P D F K,N O Q R,N D E J,P G I M,P B D G,P B D J,P A B G,P D F J,P B D I],[a0,a8,a7,a4,a2,a5,b6,c3,e0,d3,q R R,c A J,b1,e M Q,c0,d O F,e R J,e3,b8,g7,a J O,h6,d5,b T L,b5,j Q M,g L R,h G G,j M M,i R D,b S O,a D L,e T D,f O I,n E F,i S M,f M Q,d E G,w2,a E E,f6,c R I,g E J,h J D,m Q D,c R J,j K G,l G E,e8,f R R,i E Q,l O S,c1]),
  ([N L Q R,P D E G,P M O Q,P E I M,P G L Q,P G L M,N F J K],[a0,b3,a8,a1,a4,a5,b6,c3,e0,d3,g F S,e M Q,e K S,e R J,c0,e3,l D B,h6,b S O,b5,e T D,g S F,h M Q,h M R,n E F,i O D,f F M,f6,q6,n A B,l M O,f R E]), ([P E F J,P B D J,N O Q R,P G I M,P E I L,N D E F,N A B D,P G I Q,N B G I],[a0,b3,a8,a3,a7,a1,a4,a2,a5,e0,d3,q R O,l0,n7,i8,n A Q,n1,b1,c0,a I S,d0,a J F,a L L,b8,g7,q M T,a J L,b T J,b T L,j Q I,a J E,j O T,q R S,j I S,l D A,l D B,l D S,l F S,c F L,f M M,i O D,q6,w5,q R T,c F Q,c R L,m R T,m S O,c F M,f Q T,f R D,f O D,l G E,l M O,a M G,f6,i R L,h M R,b5]),
  ([P B D J,N D E F,P G I M,N O Q R,P G I Q,N B G I,N A G I],[a0,a8,a7,a1,a4,a2,a5,b6,c3,e0,d3,l0,c A J,n7,h T B,n1,b1,b M Q,w8,m6,c0,h O R,a L L,b8,g7,n5,c O M,c Q I,a J L,d5,d7,q Q T,q S A,t4,c4,a I S,m G F,h5,e5,f M T,g L K,h F L,h M B,w2,t5,e F S,g J L,m F M,a M B,i O F,i O K,a T I,v7,d A O,i O Q,e D G,m S G,l M K,f K K]), ([P F J K,P A B D,P B D M,N E G Q,P M O Q,P E F I,N A G L,P J K R,N M O R],[a7,a4,m L A,h5,l M K,i B F,u7]),
  ([N M O R,P L Q R,P E J M,N D E F,P E I L,N B D J,P M O Q,P Q R T,P G I M],[a0,a8,a3,a1,a4,a2,a5,e0,c A J,w8,f6,c0,d5,g D G,h F L,h M A,w2,e S K,b F L,o9,c1,f F M,g E A,g S M,m S O,n A K,b F K,i O D,g A J,g G O,q6,l M O,m A O,y1,j K B,c9,d J K,a9,u4,h S I,i B D,j S A,d J S,q S D,m7,d K G,i O T,b E L,e D G,l M K]), ([N D F J,N F J K,N B D J,N A G I,P D F I],[a T S,m7,q1,h S G,c9]),
  ([N A B D,P L Q R,P M O R,N O Q R,P G I M,N B G I,N B D F,N B D J],[a0,a8,a7,a1,a4,e0,d3,c R O,c S M,d0,d A E,d A F,a B L,c9,n7,a G I,c0,h A R,h A S,a B K,j Q J,a B G,q M T,g7,a E O,b T I,b T K,b A I,j6,a J E,j O T,q R R,j I S,l D S,l F S,h M R,m R S,b5,g G F,i R L,l G E,f M T]), ([N D E L,N E G S,P E I L,P J K Q,P E I M,N E G T,N B D J,N E L Q,N O Q R,P D F J,N E L O],[a0,b2,a7,a4,a2,a5,e0,d3,j O E,l Q E,c7,b1,b E A,c0,e S S,b J A,b8,b E B,n5,j R T,l Q G,d J R,d J M,n E T,n F J,w4,m A A,m D R,m D T,n J E,f E Q,m A G,m A D,e8,e R B,n L T])
]
private def rsA36 : List (List Lit × List Cid) := [
  ([N E G L,P E F J,N D E J,N O Q R,P L Q R,P E I L,P A B D,P J K Q,P E I M,N B D J,P D F J],[a0,a8,a3,a1,a4,d3,c R O,b F M,a G T,c7,c1,f G L,f G M,m A M,m A O,q S I,f I F,u4,o Q I,g D S,g E A,n E T,l F R,d L I,e S S,l J R]), ([P D E L,N D E I,N O Q R,P D F J,N B D J,P A B D,P E I L,P G I Q,P E G I,P G I M,P I O Q],[a0,a3,a1,a4,a6,a5,c3,d3,f I A,f I B,f I D,f I F,c7,l F G,l I R,l O S,l O T,m B E,b5,f6,e8,e O E,n E T,g E J,m B L,m B I,d J R,i E I,b7,j S D,e S S]),
  ([N E L Q,P D J O,P D F J,N D E L,N O Q R,P E O Q],[j R T,b L O,e S S,j O E]), ([P D G I,N D E M,P G I M,N D E L,P M O R],[a0,a4,a6,d3,j K I,j M B,h J D,b5]),
  ([P D J O,N G L Q,N O Q R,P D F J,N G L O,P A B D,P G I M,N D E L,P M O R,P L Q R,P E O Q],[a8,a3,a1,q S L,g B A,m B R,f I J,q S M,d I Q,i A J,g9,j S S,e S S]), ([P L Q R,N D E F,P G I Q,N O Q R,N A G I,N B G I,P G I M],[a0,a8,b2,a3,a7,a1,a4,a6,a2,a5,c3,e0,d3,c R O,q S B,c A J,d G F,n1,b1,f9,c0,h O R,a G R,b8,g7,n5,c Q I,d5,q Q T,d L E,q S E,h M B,y5,e A R,e5,b M S,e S A,c4,o8,q S F,e Q Q,a I R,q S G,u9,d R M,q S J,f G G,h G J,h G L,c1,b G F,q S K,b I L,q S O,d J R,n E T,n F J,n F Q,h F K,h F S,h G A,f E Q,f F J,h F E,h F Q,n A T,e8,n L T]),
  ([N D E L,P D F J,P G I M,P F J L,N J K R,P L M O,P M O Q,P D J K],[a0,b3,a8,a4,a2,a5,b6,c3,e0,d3,j J A,j K L,e M Q,c0,b S O,d G B,g O J,h J A,h J D,l M S,e T D,h T Q,f F M,f6,n E F,h F L,w2,t5,n A B,f K L]), ([P I M O,P D F K,P E I L,P F K M,P L Q S,P A B G,P M O Q,N E L Q,P G I M],[a1,m1,w2,w5,f M Q,i O D]),
  ([P D F J,N L Q R,P G I M,N O Q R,P E F M,N B G I,N A G I,P D J K],[a0,a8,a7,a1,a4,a2,a5,b6,e0,d3,a T M,n7,d G I,i0,n1,b1,g6,e K S,e R J,c0,e3,a G I,t4,b8,b Q I,h6,g7,q M T,b5,b T L,q S R,g I I,l F E,b S O,d M E,b S M,e T D,h T E,n E F,d B M,g I Q,i T G,l O Q,q S S,b R O,f6,e S A,u0,h M R,l O T,i R E,c1,f M Q,i S D,m Q D,l G E]), ([N D E F,N B G I,N O Q R,P G I M,N A G I,P G I Q],[a0,a8,a7,a1,a4,a2,a5,e0,q S B,q S Q,n7,b1,b M Q,a G R,e K S,e R J,e3,b8,d J K,d L B,j J K,g5,q S T,e B E,m G F,e5,f M T,h F L,w2,c1,g F T,l D T,a M B,i O D,i O F,j K B,q K A,l M O]),
  ([N B G I,P G I Q,N O Q R,N A G I,P G I M],[a0,a8,a7,a1,a4,a2,a5,b6,c3,e0,d3,q T A,n7,n1,b1,g6,m3,c0,h O R,n9,a O G,b8,f F R,g F B,g7,n5,c O M,c Q I,e G T,e I B,a T D,d7,q Q T,h M A,h M B,w2,j6,n E J,f F M,g L K,f M Q,m M K,i O B,i O D,l J I,a R F,i2]), ([N E G I,P E F J,P F K O,P F J Q,P B G I,P I O Q,P L Q R,P A D E,N A B G],[a8,a3,a6,o9,c1,w7,a B R,g S M,l J O,h T T,f O Q,j E S,j F Q,d A Q,l F O]),
  ([P B E G,P E G I,P G I M,P M O R],[a0,a4,a6,d3,i S Q,g M K,u0,b5]), ([N D E I,N E G I,P F J Q,P B G I,P I O Q,P L Q R,P F K O,N A B G,N F J K,N E I J,P D F I],[q6,a O B,q T D,c4]),
  ([P D E I,P E I L,N G L Q,N A B G,N I M O,N D F J,N O Q R],[a0,a8,a1,a4,a5,c3,d3,g G Q,g G S,c7,y5,f6,e5,m3,b5,n E T,e S A,u0,o0,g I D,i S E,b K E,l G M,l G S,c4,g E S,h R R,m I E,j3,e L M,i S F,b K S]), ([N I L M,N B E I,P B F J,N D F J,P A B E,P B G I,P Q R T,P E G I,P G I M,P I O Q,P F J M,P M O R,P J K Q],[a0,a8,a4,a6,a5,c3,e0,d3,a I Q,n A T,c7,b5,d L K,o I S,a I S,u0,h J D,a I G,i Q G,i S K,f L J,l O S,l O T,e8,e D S,n L T,f L M,g R I,m B I,n E T,i T B,o0])
]
private def rsA37 : List (List Lit × List Cid) := [
  ([P E G I,N D F J,P B F J,P I O Q,P G I M,P B G I,P Q R T,P F J M,P M O R,P J K Q,N A B I,P A D F],[a0,a8,b2,a4,a6,a5,c3,e0,d3,q T E,c7,d F Q,m6,a E F,h R M,a D A,q T I,c J F,f S Q,g R D,i R J,e8,f E Q,f L O,f L Q,g R S,l Q M,n F J,e D S,o0,m B O,i T B]), ([P I L M,P D E J,N O Q R,N D F J,P G I M,P B G I],[a0,a8,b2,a3,a7,a1,a4,a6,a5,c3,e0,d3,c B B,c J B,c7,w7,g R D,b M Q,h6,d F Q,f6,e5,f E Q,b Q A,m0,e R J,m8,g R S,g S K,g S M,a E F,n F J,o0,m I E,e L M,j B E,j Q A,f O S,i D L]),
  ([N D F J,P B G I,N O Q R,P G I M,N A B I,N J Q R],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,c3,e0,d3,a L R,a D I,y4,c A J,i8,c7,w7,b1,i Q Q,m3,c0,a L Q,b8,a D E,g7,n5,z2,d5,y5,e A R,e G T,f6,e5,l2,e S A,o I S,b S L,d B L,m8,c R L,g S M,q T J,g S K,j5,a K S,g M R,g O T,q T F,q T G,l G J,l K L,c4,g E S,l8,h R R,j3,q T K,e K K,e K L,e1,u0,i S F,o L L,b K S,n L T,e L M,g R I,m I E,n E T,o0]), ([N E G I,N G L Q,P J O Q,N J O R,N A G I,N F J R,N D E F,N A E F,P F K O,N G M O,N B L M,N A B G],[a0,a8,a3,a1,a4,a2,e0,a D F,o9,c1,i T A,a B R,i S D,l G E,l G F,j9,d E T,d B B,h S O,b S M,d S L,e3,j F G,l J R,f O Q,h T T]),
  ([N J O R,P J O Q,N A G I,P F K O,P D F J,P G I Q,P G I M,P I O Q,P M O R,P B G I,P L M O,N F J O],[a0,a8,a3,a1,a4,a6,a2,a5,e0,d3,a D G,a L R,g R K,b T G,e I M,e T A,a F Q,d G F,w7,c0,g E J,u0,h J D,n K S,a D I,g S Q,h T G,n L S,d G O,i T A,i Q I,g R I,i L M,n E S,f F M,g O S,g S O,l Q B,q T M,a F B,i S Q,l O S,l O T,d F K,d A S,i L A,e8,d G J,i S E,f L M,m B I,m B L,j O A,d0,a B F,i E I,v2,j S B]), ([P J O R,P L M Q,P G I M,P B G I,P Q R T,P G I Q],[a0,a4,a6,a2,a5,e0,d3,c7,f9,n E T,n F Q,g R I,g S A,n L T,f F J,e8,g R Q]),
  ([N F J O,P L M O,P G I Q,P G I M,N A G I,N J O R,N O Q R],[a0,a8,a7,a4,a2,a5,e0,o0,e S S,q T B,c A M,b1,c0,c I K,b8,g7,z2,q T O,f6]), ([N I L M,P G I Q,P G I M,N A G I,N O Q R],[a0,a8,a3,a7,a1,a4,a2,a5,e0,d3,q T B,c A J,d G I,i8,b5,b1,c0,a D G,a L R,g R T,i5,b8,n5,c I L,z2,d5,q T Q,q T L,y5,f6,e5,q T R,e S A,g S Q,u0,h J D,n K S,b T B,l F J,i S I,j K F,l9,g I Q,d K G,l G D,l G M,i S D,i S E,c1,q6,b7,l O S,l O T,e8,d G J,n L T,m B I,f R T]),
  ([P E G I,N E M S,P D F J,P F J O,P I L M,P I O Q,P G I Q],[b2,a3,a1,a6,c3,e0,d3,h F D,l K M,i3,g G Q,m B S,b7,l Q M,m B O,e O E]), ([P F J O,P M O R,P G L M,P D F J,N G L O,P I L M,P I O Q,P G I Q,P M S T,N O Q R,N E M O],[a8,a1,a6,a5,e0,d3,g9,j O L,h6,g J E,m I L,q T T,e L M,t5,c1,a G J,g F S,g K K,l F R,v2,t4,i D L,j B E,f O S]),
  ([N E G I,N J O R,N A G I,P E F J,P J O Q,N G L Q,P F K O,N G L O,P I L M,P G L M],[a8,a1,a6,t5,c1,a G J,g F S,g K K,l F S,l J R,j I L,d S L,j9,h T F]), ([P G I Q,N A G I,P G I M,N O Q R],[a0,a8,b2,a3,a7,a1,a4,a6,a5,e0,d3,q T B,q T S,a F Q,d G F,d G I,c0,a D G,w7,g R T,h6,c B B,c J B,c J F,f M F,g R D,i R J,g7,c I L,b R G,m0,e R J,f6,e8,f E Q,q T L,e S A,g S K,g S M,g O T,g Q A,g R S,w A A,n F J,e S S,d G O,e I M,l Q O,w A B,g M K,l F G,l K M,l Q M,d A S,i L A,g G Q,d G J,f L Q,m B O,m B R,j O A,d0,a B F,f I A,v2,j R M]),
  ([P B G I,P M S T,P J O Q,P I Q R,N B E G,N J O R,P M Q R,P I L M,N A G I],[a8,a3,a6,a D G,a F Q,f M F,i R J,d G O,a D J,g Q A,d B R,l Q O,d A S,a D A,f L Q,j B K,m B Q]), ([N E I Q,N B D F,N A G I,N J O R,P F K Q,N D E I,P J O Q],[a8,j R I,j R J,d0,d J R,h T B]),
  ([P I L M,P E G I,N G I Q,P J O Q,P F K Q,P G I M,P M O R,P L Q T,N F J O,N A G I],[a0,a8,b2,a3,a7,a1,a4,a6,a5,e0,d3,c D A,q T E,a F B,d G K,d G F,d G G,f T M,h F E,c0,e8,d F J,c I K,f E Q,b T O,g G Q,c D G,h F S,n F J,o0,w A E,n7,i0,a B S,w A F,a A T,m B Q,f S B,j M B,j O T,j S R,d0,d J R,h T B]), ([P E I Q,N J O R,N A G I,N G I Q,P J O Q,P F K M,N E L M,P G I M,P M O R,P M S T,P L S T,P D F J],[a0,a3,a1,a2,d G K,i G T,l F J,g O G,m B J,i L B,g I T,j K G,j K I,d0,j S R,h S S,d J R])
]
private def rsA38 : List (List Lit × List Cid) := [
  ([P E G I,P J O Q,P F K Q,N A G I,N G I Q,P F K M,P G I M,N F J O,P Q R T,P J K Q,N I M O],[a0,a8,a1,a4,a6,a5,e0,d3,a F B,d G K,c D A,a F Q,d G F,f6,c0,d F K,n G F,e8,e R S,q T E,w A G,b5,n A T,u0,h J D,n L T,i S E,h F K,n E S,n E T,f F M,d G O,o0,c T B,w A I,l O B,w A F,i L A]), ([N J O R,P B D G,P M O R,N E F K,N F M O,N A G I,N E J O,N F J O],[a0,a8,a1,a4,a6,d3,d S L,e I M,l I F,h T F,h T G,b D M,j9,d F A,l8,j I L,i S B,g K K,u0,y0]),
  ([N I L M,N D F K,N E G L,P D E G,N F J K,P I L S,P E F I,P Q R T,P G I M,P M O Q,P F K O,N A G I,N K Q R,P M Q R,P M O R],[a0,b3,a8,a1,a4,a6,d3,o8,l D B,c A I,b5,n A T,h M L,h M R,n L T,g R I,n9,q Q T,c4,g O D,m D R,l D R,f G M,l2,d0,i L B]), ([P B G I,P I L M,P G I M,P I M S],[b2,a6,g R S,g R D,f E Q]),
  ([N D F J,P D E G,P I L M,P E I L,P Q R T,N E G M,P E F J,N F J Q],[a0,a8,a3,a7,a1,a4,a6,a2,c3,y4,g G Q,c7,l E J,e M O,c I D,q6,n G Q,n I M,e B I,c B M,l E G,c D O,n I T,f R F,m A D]), ([N F J O,N A G I,N O Q R,P G I M],[a0,a8,a7,a1,a4,a6,a2,a5,c3,e0,d3,e S S,w A D,d G F,d G G,b S J,b1,b M Q,c0,h O R,c L S,c B S,c D A,c I K,b8,g7,n5,c Q I,i9,e I A,c D G,c K O,m I B,b T L,c S J,i F F,d G E,w A J,t5,c1,l F O,l J M,a G J,w A K,n D E,n E T,n F J,c B K,g K M,c B J,c D E,j O T,z9,g G F,w A L,w A M,n9,n1,q Q T,c4,b J L,l J K,w A O,i0,d0,h T B,q S J]),
  ([P I L M,P D F J,P F J Q,P I Q R,N G L Q,P D G I],[b2,a3,a1,a6,g K K,h B A,j M B,a G J,f E Q,d K O,g J E,q8,m B Q,g G Q,j R G]), ([P D F J,P F J O,N I M O,P I O R,P E J M,P F J M,P M Q R,P Q R T,P J K Q,P F J Q,P I Q R,N G L Q,N G I O],[a0,a1,a4,a5,d3,h8,f6,w A R,b5,n A T,u0,h J D,n L T,i S F,j K F,t4,g I T,l G M,m B I,i S E,b7]),
  ([N A G I,P G I M,N O Q R],[a0,a8,a7,a4,a6,a2,a5,c3,e0,d3,w A D,w A Q,c A I,b1,b M Q,c0,h O R,c B E,c B S,c D A,d G K,m I A,b8,n5,c Q I,i9,e A S,c L G,c O E,e G F,e L M,c F T,c K R,m I B,m O J,c L I,c O B,m G F,b S T,b K T,c D G,o8,i F E,d G D,w A S,q S F,i T F,a D G,q T L]), ([P E F J,P B G I,N D F J,N I L M,P Q R T,P G I M,P I O Q,P F J M,P J K Q,N I M O,P F J O,N G I O],[a0,a8,a4,a5,c3,d3,l G M,l F M,b5,f6,e5,d F Q,m6,g E J,q T E,m8,i E O,h R M,a D D,i E L,d B L,q T I]),
  ([P B G I,N D E J,N D F J,N I L M,P Q R T,P G I M,P I O Q,P F J M,P J K Q,N I M O,P F J O,N B L Q],[a0,a8,a4,a5,c3,d3,j F Q,b5,f6,e5,m3,w B A,g E J,b E I,c4,i E O,b E G,h R R,j3]), ([P M Q R,P F J O,N D F J,N O Q R,N I L M,P F J Q,P G I M],[a0,a8,a3,a1,a4,a5,c3,e0,d3,c S L,w A T,c A I,h M E,b5,m6,c0,h M B,o I S,a F S,h M L,b R T,e I A,m J B,g E J,u0,n5,y5,e5,g E D,b T B,b M T,e L M,i B O,e S A,a T S,b S L,m8,m7,b O O,b K T,f O Q,q1,i S F,w B B,n9,a D R,c4,y3,l G D,q R K,i E Q,c9,c1,h R S,i E T]),
  ([P F J O,P F J Q,N D F J,N O Q R,N I L M,P G I M],[a0,a8,a3,a7,a1,a4,a2,a5,e0,d3,w A T,w B D,b5,b1,b M Q,a F S,e8,b8,i9,g D G,e G T,f6,e5,g E D,u0,h J D,o I S,i B O,q3,f O Q,g B A,j F O,l O S,n9,t5,c4,j F A,l G D]), ([P J O R,P L M Q,P G I M,P A G I,P Q R T,P F J M,P B D F],[a0,a4,a6,a2,a5,e0,d3,c7,f9,n D E,n E T,c S G,g D F,c S I,n L T,f F J,e8,g D K]),
  ([N I L M,N D F J,N O Q R,P G I M],[a0,a8,a7,a4,a2,a5,e0,w A T,c A J,i8,b5,b1,c0,i5,b8,n5,g D G,d5,e5,l2,m7,w B F,c O B,o0,y4,w B E]), ([N B G I,N D F J,N O Q R,P G I M],[a8,b2,a3,a7,a1,a4,a6,a5,c3,e0,d3,w A T,w B G,l0,d M L,d M M,m6,a F R,h6,c B B,c J B,c J F,g D A,b R G,z1,e G R,m0,h5,f6,e8,f E Q,e S A,n9,g D S,a T S,m8,m7,g D L,c4,q1,a D R,n F J,n F K,o0,d O D,l F R,l G G,f Q L,q R I,c1,c9,f T M,h R S])
]
private def rsA39 : List (List Lit × List Cid) := [
  ([P E F J,P F J O,P B F J,P M S T,P B E M,P I L M,P A D F,P G I M,P M O R,N G I O],[a8,a7,a6,c3,d3,l F M,l G G,m6,e O E,g M K,h R M,f K O,f L Q,i T B,m B O]), ([N D F J,P G I M,N O Q R],[a0,a8,b2,a3,a7,a4,a6,a5,c3,e0,d3,w A T,w B G,w B I,c7,d F Q,m3,e M O,h6,c J B,c J F,g D A,i D M,f M F,i R J,q T K,w A M,b R G,h5,f6,e8,f E Q,a D D,n F J,n F K,e S A,m8,f O T,d B L,o0,q T L,j G L,e O E,w B J,f O G,a K G,c4,l7,h R R,j3]),
  ([P F J O,P I L M,P D F J,N O Q R,N F J K,P M S T,P M O R,P G L M,N G L O,P I O Q,N E M O,N B M O],[a7,a1,c3,d3,j O L,w A A,j B I,g J E,c D G,l9,e O E,d K G,m B O,l G G,b7,g G Q]), ([N E M S,N A E G,P J O Q,N E G J,N J O R,P E L M,N B D F,N D E I,P F K O,P I O R,P L Q R],[a3,a1,d3,m B R,m B O,j O A,d0,f I A,h S R,j R T,d J R]),
  ([P E I L,N B D F,N J O R,N E M Q,P J O Q,N E M O,P F K O,P M S T,P I O Q,P I L M,P G L M,N G L Q],[a0,a8,a1,a4,a6,a5,c3,e0,b J L,g G Q,l J D,h6,q0,b J J,a Q T,q6,e R J,e O O,d S L,l Q O,l J R,f Q L,c1,f T M,l Q M,e O E,w B M,f S B,j O M,j S D,d0,d J R,h S R]), ([N B D F,P I L M,N J O R,N G L Q,P J O Q,P F K O,N E M Q,N E M O,P M S T,P I O Q,P G L M],[a8,a7,a1,a6,e0,w B O,l9,q8,l G I,l K S,d F I,d A Q,d S L,a B R,n1,f M F]),
  ([P I L M,P G I M,N O Q R],[a0,a8,b2,a3,a7,a1,a4,a6,a5,c3,e0,d3,c B B,w A T,w B K,c J B,c7,h6,q0,c J F,c0,a F R,g D A,i D M,i D S,y5,f6,e5,m0,e R J,e8,g7,f E Q,e S A,f O S,g B D,g D S,g E A,f O T,g B E,g D L,j B J,w B L,n F J,e S S,e I M,e O O,w B Q,i L M,j G M,l Q O,i0,i L A,f M F,j G L,g M K,c1,l F O,g F S,j9,l J R,h S M,d S L]), ([N J O R,P J O Q,N D E F,P F K O,P G I M,P M O R,P D F J,P B D F,P I O Q,P A G I,P L M O],[a0,a8,a3,a1,a4,a6,a5,c3,e0,d3,g K F,a F S,f A J,i0,q0,c0,g E J,u0,h J D,n K S,e T A,e O O,i E O,i B O,q3,n L S,g D F,n E S,f F M,f O R,g B B,j F O,j F Q,j F S,l Q B,e8,i L A,g E E,i S Q,c1,l F O,i S D,j9,l K B,h S M,d S L]),
  ([P B D F,P G I M,N O Q R],[a0,a8,a7,a1,a4,a6,a2,a5,e0,d3,w A T,w B K,w B R,c A J,i8,c7,b1,b M Q,c0,i0,b5,b8,g7,n5,i5,g D G,d5,y5,f6,b R Q,e S A,u0,i S I,i T A,b S T,e I J,e S S,i L M,w B S,n E T,q T Q,g D F,c B S,n L T,i9]), ([P J O R,P A G I,P G I M,P L M Q,P Q R T],[a0,a4,a6,a2,a5,e0,d3,c7,f9,n D E,n E T,c S G,g D F,c S I,n L T,f F J,e8,g D K]),
  ([N E G I,N A B G,N G M O,N B E F,N B L M,P F K O],[a8,a1,o9,c1,a B R,i S D,d A Q,l G E]), ([N A B E,N B E G,P F K M,N E L M,P G J O,P J O Q,N B D F,P L Q S],[a0,a4,e0,d A S,d B E,c0,h G F,l Q B,f F M,g O S]),
  ([P B G I,P J O Q,N J O R,N B D F,P F K O,P L M O,P M O R,P I O Q,P G I M,P E F J,P G J M,N G M O],[a0,a8,a3,a1,a2,a5,c3,d3,l9,h O K,q0,g E J,u0,h J D,n K S,b T L,e O O,i E O,i Q I,w D B,b G A,i S Q,b F T,b G M,w D D,i S E,f L K,i E L,i E M,l O O,l O S,l O T,l Q B,e T A,e8,e O E,a K O,n L S,a D K,f L M,d B R,m B I,m B L,j B K,j O A,m B J,d0,e O F,a B F,i E I,v2,j S B]), ([P A B D,P L S T,P M Q R,N E L Q,P J O Q,N J O R,N A L M,N A E G,N E G J],[a3,a1,h S R,i E I,d J R,j R T,j S D,f I F,m B L]),
  ([N E L Q,N E G J,N B G I,N B D F,P J O Q,N J O R,P F K O,P L M O,P M O R,P I O Q,P E G I,P G I M,P E F J],[a8,a5,d3,l O T,l O S,l O O,n7,g E J,e8,e T A,i E T,n L S,w D F,a B G,d0,i E S,j O T]), ([P E L Q,N B D F,N J M R,P F K M,N E L M,P D F J,P A E L,P L Q S],[a0,b3,a3,a1,e0,g B A,g I Q,e3,j J A,j K G,b S O,d I K,b S M])
]
private def rsA40 : List (List Lit × List Cid) := [
  ([P J O Q,N B D F,P F K O,P A G I,P L M O,P M O R,N J O R,N E L Q,P I O Q,P G I M,P E F J,P G J M],[a0,a8,a1,a4,a6,a2,c3,e0,d3,a F S,l O O,c A J,f A J,a F R,q0,c0,g E J,u0,n K S,g E D,e T A,m2,e O O,w D E,n L S,i F D,l Q B,n1,g D F,i M A,w D G,d S L,n E S,c1,f F M,i S D,g E B,l G E,l J R,a O M,f G G,d0]), ([P G I M,N O Q R],[a0,a8,a7,a1,a4,a2,a5,c3,e0,d3,w A T,w B K,w B R,w B T,c A I,c A J,i8,b1,c0,a F S,b5,l9,b8,g7,n5,i5,g D G,d5,b T L,w D A,y5,f6,e5,c M M,e S A,c R I,g E D,u0,h J D,n K S,d K G,c R F,q3,l F J,g A S,w D I,w D J,e S S,j O E,l G D,l G M,i S D,i S E,c1,q6,b7,l O S,l O T,e8,e O E,n L T,m B I,f R T]),
  ([N M O R,N D E G,P D F J,P M O Q,N E L Q],[a0,a2,a5,c3,e0,b4,b M O,d5,e Q L,e S K,l Q D,j J L]), ([P E G I,N E L Q,N B D F,P F K M,P D F J,P L M Q,P Q R T,P I M O,P M O Q],[a0,a8,a1,a6,a2,c3,e0,d3,m1,o4,q7,b4,q0,f9,q8,w D L,d5,v6,l4,e O K,c S G,f T Q,g G S,h F K,m B E,y1,w5,c S I,n L T,d0,f F J,e S O,f I F,h G E,w4,h S R,d J M]),
  ([N L S T,N E G S,P E J M,N F J M,P L M Q,P Q R T,P L Q T],[a0,a2,e0,n L T,c S I,f9,e S O,f F J,m A L]), ([N E G I,N B D F,P F K O,P L M Q,P Q R T,N J M O,N G I M],[a8,a1,a4,a6,a2,c3,e0,d3,d Q O,e J J,e J E,l9,a G I,c L M,h1,b T L,d K G,l D M,l D L,a O O,q M T,e S K,e S M,d0,g E I,l4,n G E,f G L,f G M,a G B,h T J,i1,w D O,g D F,m D R,n O S]),
  ([N F J M,N B D F,P L M Q,P Q R T,N J M O,P E G I,N D E I,P F K M,P E L Q,P I M O],[a0,a8,a3,a7,a1,a6,a2,e0,d3,e S K,e S M,f A G,d R K,f9,h I J,v6,l4,n G E,b J D,w5,g B A,m F J,h F K,d0,a F G,c S I,n L T,f I Q,h S S,f F J,e S O,d J M,l B R]), ([N B D F,P M O Q,N G I M,P Q R T,P F K O],[a0,a1,a4,a6,a2,a5,b6,c3,e0,d3,j8,b4,h O J,b M O,e M T,e O B,h1,c0,h O R,b5,d5,b T L,n B A,m7,c O M,w D Q,d7,o4,w D M,n E J,q8,b M B,g I Q,b M A,a R D,w D R,b A E,y1,j K F,j L I,h I G,h I J,g A Q,g O J,f F M,e Q L,i A R,i M O,g J I,j T I,j T L,d M J,i O L,i B S,d B L]),
  ([P Q S T,P E L Q,N M O R,N G I M,P B D F,P L O Q,P F K L,P F J L,P E G L,P M O Q],[a0,a8,a6,a2,a5,b6,c3,e0,d3,f A L,c S J,b4,h O J,b M O,m6,e O B,h1,d5,c O O,e Q L,i9,c M Q,d7,c F S,n E J,b M B,g B B,g O S,h G M,b M A,a F E,a K Q,i M J,i M L,i M M,c F K,h R S,m I F,m8,o J O,q1,e Q I,e D G,f L S,q O J,j D A,i A O,i B M]), ([P O Q S,P E G I,N M O R,P B D F,P M O Q,P E F M,P I M O],[a6,a5,c3,h E Q,n F D,b M O,e D G,g M M,e Q L,i O R,h G O]),
  ([P E G I,N M O R,P B D F,P M O Q,N G I M,P L O Q,P F K L,P F J M],[a0,b3,a8,b2,a3,a1,a4,a6,a2,a5,c3,e0,f A L,h7,f E J,o4,q7,b4,b M O,d L K,m6,h1,c0,h Q D,d5,e Q L,a I G,a M R,b S R,e L G,g L A,c4,a Q M,b E L,i2,w E A,f F M,w D T,l O Q,l Q D,w D L,e D G,m8,e B E,i O R,i D B,e3,f K E,i A E,i B I,f O Q,j F I]), ([N M O R,P F J M,N G I M,P M O Q,P B D F,P L O Q,P F K L],[a0,a8,b2,a3,a1,a6,a2,a5,c3,e0,w E B,f E J,c B A,b4,b M O,d L K,m3,h1,l D L,l D O,d5,e Q L,a I G,d E S,c4,e I I,e F S,g L A,f F R,g E S,e3,q B Q,i R D,g S M,m I F,e J A,i B T,i S B,j L E,f O I,i A D]),
  ([P L S T,P D E F,P I L S],[a8,a7,a1,a6,c3,g R I,m3,n9,g F B,e G R,m M I]), ([N E G I,P I L S,N G I M,N B I M,P F J M,P L M Q,P Q R T,P L Q T],[a0,a8,a1,a6,a2,c3,e0,l D L,l D O,m3,h1,f9,c4,f F R,g F A,w E E,q B Q,c S I,n L T,f F J,m L R,y6,e L K,i R A,i R Q,f M I,j3,h R R]),
  ([P F J M,P Q R T,P M O Q,P B D F,N G I M,P F K M,P L O Q,P F K L],[a8,a3,a6,a2,c3,e0,d3,w E D,j8,d L K,m6,e M T,h1,a I G,g T B,h I J,n B A,v6,l4,i R R,i R S,c S G,c B K,g K M,m8,q1,w E F,c B J,a Q A,o4,f T Q,g M M,h F K,f S F,v5,h G L,h R S,h R M,n L T,m I D,c9,f K R,y6,i Q A]), ([N O Q R],[a0,b3,a8,a3,a7,a1,a4,a6,a2,c3,e0,d3,w D K,i8,n A Q,b4,b1,q0,f9,c0,e M T,e O A,b8,g7,n5,c J I,d5,b T J,b T L,w D S,e O K,w E G,l2,e I J,e S K,e S M,i0,g T B,v6,l4,n G E,w7,a M J,c B K,f M I,g R I,g S M,i L M,c B J,c S I,n L T,f F J,e S O,g S E,h G E,i L A,g M M,c1,l D M,z9,j9,l J Q,h S M,i1])
]
private def rsA41 : List (List Lit × List Cid) := [
  ([P D F J,N L S T,N E F K,N D G I,P B D F,N E G L,P J M O,P I L S],[a0,a8,a3,a7,a1,a4,a6,a2,a5,e0,o1,b A J,e D K,e D L,i0,b1,g6,f9,h Q M,w7,f M I,a T E,g J Q,j1,e R I,g S J,g T J,n M A,c S B,l G B,j A D,j B D,f F I,t0,e I L,h Q K,i L M,f3,e E E,j9,g S D,h S M]), ([N L S T,N D G I,N E F K,N F J M,P B D F,N E G L,P J M O,P I L S],[a0,a8,a3,a7,a2,e0,o1,w E J,e D K,f9,e B K,h Q K,n B D,f F I,n M A]),
  ([P I L S,P B D F,N E J K,N E F K,N F J M,P J M O,P D E G,P B D G],[a0,a8,a3,a7,a1,a4,a6,a2,o1,c7,c B K,g K M,b S G,h Q M,c B J,z9,w E K,g R I,w E E,n1,i0,c4,d S A,e B M,d4,l F R,h O A]), ([P B D F,N E F K,P J M O,N F J M,N E G I,P I M Q,P I K Q,N E J K],[a0,a8,a3,a7,a1,a4,a2,b6,d3,o1,b F L,t5,c1,e J E,b1,h O R,a G J,c O M,w E L,d7,n F B,n F F,o6,t8,e L A,e S O,e J M,e B L,e I K,e K A,d4,i0,n6,g T J,a L T,i F T,h2,j A F,j B B,g S S,j I L,l K J,j9,d S J,h S M]),
  ([N I L S,P A B D,P J M O,N E G L,N F J K,P I K Q],[a0,a8,a3,a7,a1,a6,a2,b6,e0,o1,n F B,a B A,o4,b4,f9,o6,o8,o9,c2,e J M,d4,a B R,d7,n6,h O A,t8,i F T,l G B,n1,d S J]), ([N G I M,N F J M,N E G I],[a0,a8,a3,a7,a1,a4,a6,a2,e0,o1,d F D,d Q O,e J J,e J K,e J E,e J F,b S G,l D O,m F T,b1,f9,c0,h Q T,h Q M,c I R,e S J,e T F,l D M,e I R,w E M,l9,a G I,d A Q,d K E,i L Q,q M T,a B R,d0,f G G,f G L,f G M,w E O,f M I,m A A,n1,j1,d S K,n6,h O A,i F Q,l G B,d L F,h Q K,f F I,n M A,g D F,m D R,n O S]),
  ([P J M O,P L O Q,P I L S,P D E G,N F J M,P B D G,P G I M],[a0,a8,a3,a7,a1,a4,a6,a2,e0,o1,c A I,c7,c B K,b1,f9,c0,n6,g T J,h O A,h R D,h R E,c I E,c B J,c M E,e L R,e T F,i G Q,j B A,z9,a M L,e1,n1,l G A,l G B,i S G,l D S,f3,j K D,e I R,w E L,h M M,d0,n O S,f F I,f G M,n M A,m D R]), ([P L O Q,P I L S,P B D G,N F J M,P D E G,P G I M],[a0,a8,a3,a1,a4,a6,o1,w E R,c7,c B K,g K M,h O A,n K R,b T B,l2,e S J,h Q M,c B J,v2,m4,b T F,z9,b5,b T E,e K B,l G A,g D A,g R D,h L Q,f T A,n1,i0,n M F,a R M,d S A,h Q A,e T R,b T M,j Q D,n O S,d0,m A D,f G L]),
  ([P I L S,N F J M,P D E G,N E I J,P B D G,P G I M],[a0,a8,a3,a7,a1,a4,a6,a2,a5,c3,d3,o1,w E S,c B K,b S G,b1,e M O,e K O,j1,d4,c B J,g G S,h6,b S L,e I G,o8,z9,a Q T,q6,b5,b D M,e K E,d S A,m4,m A A,l D T,v0,f R F,h M R,n A F,g8,n K G,n A J,m5,n B S]), ([N L O Q,N F J M,N I L S],[a0,a3,a7,a4,a2,a5,o1,j1,d4,b S G,b4,b1,h6,o8,b5,o2,m4,n E Q,e S J]),
  ([N F J M,N E G I],[a0,a8,a3,a7,a1,a4,a2,a5,b6,d3,o1,w E Q,b F L,o9,t5,c1,e J E,b S G,b1,h O R,b F K,a G J,c O M,w E T,d7,w F A,t8,n6,g T J,h B M,h O A,n K R,e B L,h2,j R D,c J L,b5,m4,v0,e S J,f F D,j B A,n E Q,c R T,n1,i0,t0,o2,d S J,c S B,o8,i G K,l G B,f G G,g A F,d0,j6,m R J,m R O,j A I,l K I,l A T,d F L,e T S,n E O]), ([P J M O,N B L O,P G I O,P D E G,N I L S,P F J M,N G L O,N D L O],[a0,a8,a3,a7,a1,a2,a5,b6,c3,d3,o1,m G E,j R B,h2,b S F,b4,b1,m G M,m3,h L E,l I D,n E Q,v4,b D I,g E S,c O O,t0,o2,a M L,b D G,c4,d7,f G G,z9,g G B,h1,h0,m R O,m T F,m R J,i S J,v7,m K G,e D D,j A B,f D M,l K E,m L J,d Q G]),
  ([P F J K,N G L T,N E G O,P G I O,N B L O,N G L S,P I M O,N A B D,N G L O,N D L O],[a0,a8,a3,a7,a1,a4,a2,a5,b6,c3,d3,o1,b S J,j R A,m G D,b1,m6,m3,h1,h L B,m R O,b S I,h0,g E S,m R G,c O M,j A A,j A E,t0,o2,d7,m I I,m T F,e D D,m R J,c M D,l K E,v7,f D M,d Q G,j A B,m L J]), ([N K Q R,N G L S,P D J M,N A L O,P G I O,N F J K,N E G O,P F J M,N B L M,N A B D,N D E K,N I L S,N D E J],[a0,a8,a3,a1,a2,a5,b6,c3,e0,o1,o8,m3,e M O,f9,m R O,n F A,c2,l K I,d7,j3,d S B,q B Q,n E O,e T S,b T R,l K E,a O M,d0,i S I,y4,l K D,c4,h R R,i F T,n9,i R A,e I B,m R J]),
  ([P E G L,N D G I,P I M O,N I L S,P D J M,N A L O,P G I O,P F J M,N B L M,N D E K,N D E J,N B L O,N G L O,N D L O,P D E G],[a0,a8,a3,a7,a1,a2,j Q R,e D M,f G G,z9,g G B,h2,b1,n F A,w F E,w F F,c M B,o2,d S B,m R G,l D O]), ([N F J K,P D J M,N G L M,N A L O,P G I O,N E G O,P F J M,N B L M,N D E K,N I L S,N D E J,N E J K,N E F J],[a0,a8,a3,a1,c3,a R L,j3,d S A,d S E,c4,m3,h Q A,n G G,f F R,h R R,c9,w F F,i R D,f M S])
]
private def rsA42 : List (List Lit × List Cid) := [
  ([P L O Q,P G I O,P F J M,N I L S,P D E G,P B D G],[a0,a8,a3,a7,a1,a4,a2,a5,c3,o1,b1,m3,n6,g T J,h B M,h O A,n K R,h2,j A F,w F D,c J L,b5,a M L,e1,m4,e F R,e L F,e L R,v0,i S F,i S G,w F G,l D R,l D T,w F I,m F M,b D G,b D I]), ([N G L O,N A B D,P G I O,P F J K,N E G O,P B D L,P K R S,P D E G,P A D E,P B D F,N L O Q,P I K Q],[a0,a7,a4,a2,a5,c3,b G D,a D T,d G Q,e K E,m O G,b1,e5,h1,a E R,f Q Q,f Q R,h T T,e J I,m R G,n E A,t0,f O O,f T F,w F E]),
  ([N A B D,P I K Q,N E G I,P K R S,N E G O,P E J K,P G I O,P F J K,N L O Q,P D F I,P A F I,N D F J],[a8,a3,a7,a1,a4,a2,a5,o1,h0,t5,c1,e K O,j1,l I B,l D O,l I E,h4,e5,a G J,h T L,i O F,l8,v4,g K Q,v1,w F K,a M E,b I D,a M D,g S S,l D T,l K F,f M K,g S G,n7,t0,g S L,n E A,d R I,e D O,i A A,j I B,a D O,f Q A]), ([P L O S,P A B D,N L O Q,P O S T,N E G T,P G L O],[a1,m E B,g D T,d S T,u4]),
  ([N K Q R,P E J K,P K R S,N L O Q,N E G O,N E G I,P G I O,P F J K,N D F J],[a0,a8,a3,a7,a1,a4,a2,a5,o1,w F B,c1,e F F,e K O,j1,d4,l I B,l I E,h4,e5,b S F,d G R,e F K,l8,b Q R,i D I,g5,v1,e Q S,w F L,a9,f G G,f G L,f G M,u9,e K E,m A R,j K B,f K T,m A F,t0,w F M,n E A,d K R,l K F,g E F,a G A,i F K,i B B,j S I,d J F]), ([N D E J,N E G O,N I L S,N E G I,P F J K],[a0,b3,a8,a3,a7,a1,a4,a2,a5,b6,c3,d3,w F B,t5,c1,e J G,n A Q,l I B,h5,b1,e5,h1,m G B,h L B,b S F,a G J,n F A,t4,c O M,b Q R,w F J,d S M,e K O,d4,b K Q,c M A,h4,f D M,l8,w F O,v1,c O T,n F B,n J T,o2,h M E,e A J,g R L,m R G,n7,f Q Q,e K E,f M O,i O D,i O F,d R O,h0,m A F,f G L]),
  ([P D E J,P G I M,P I M O,N J K Q],[a0,b3,a8,a3,a7,a1,a2,g I F,n1,b1,e L A,g R L,o2]), ([P G L O,N B O Q,P I K Q,N E G I,P L M O,P B G L,P K R S,P E J K,N G O T,P O S T,P A D E],[a8,a7,a2,g S L,c1,n E A,f Q M,e J I,l D T,j I B,f M K,n7]),
  ([P F J K,N I L S,N E G I],[a0,a8,a3,a7,a1,a4,a2,a5,b6,c3,d3,o1,w F B,t5,c1,e J G,h5,b1,e5,b M O,h1,m G B,h L B,b S F,a G J,n F A,v4,m G F,c O M,b Q R,g K Q,w F J,g G D,d7,d4,l E F,c M A,w F R,f D M,t4,d S A,w F Q,h4,f G J,g G J,g G K,h2,l8,h0,m S A,m S B,v1,t0,o2,v7,i F G,e Q S,i O F,f Q A,w F S,b I E,m O G,h T T,e D O,f O O,n E A]), ([N I L S,N E G I],[a0,a8,a3,a7,a1,a4,a2,a5,o1,w F B,w F T,t5,c1,e J G,n E M,b1,o6,a G J,n F A,e J M,w F J,j1,d4,h6,b S L,e I G,o8,b5,m5,l D L,o2,m4,n K Q,v0,h M D]),
  ([N L O Q,P K Q R,P I M O,P M O S,N E G I],[a0,b3,a8,b2,a3,a7,a1,a6,a2,a5,d3,w G A,b F L,t5,c1,e J G,h Q A,v4,e K O,j1,h O L,n A M,c S R,c B K,b F K,a G J,e J R,g G S,h O O,c B J,g K R,a Q T,q6,c O T,z9,b A I,d S A,e K E,h4,l D O,l D T,m A A,h M B,h M E,g S G,f G L,f R F,g8,e A S,j6,n A F,n A J,g J Q,i O J,n K G,n B S,n B T,h0,m5,j T B]), ([P K Q R,P I M O,P M O S,N E G I],[a0,a8,a3,a7,a1,a6,a2,c3,o1,w F B,w G A,w G B,c1,h Q A,v4,c B K,h O A,c B J,e1,z9,l D R,l D T,e I G,d S A,h1,w F R]),
  ([N G I M,N M O Q,P L M O,N K Q R,N E G I],[a0,a8,a3,a7,a1,a6,a2,c3,o1,d K K,w E Q,w G A,l D O,m3,h1,a G J,l D L,e L A,g K M,c4,d4,j L K,f F R,g E S,g T J,h O A,c9,a M L,m G E,e F R,e L F,i R A,i S F,f M I,j3,h R R]), ([P D E F,P L O Q,P G I M,N A G I,P A D E,P I L S],[a0,a3,a2,a5,e0,o1,h S J,w E E,f9,e I A,n M A,h M E,f F I]),
  ([P L O Q,P G I M,N E G L,N A G I,P I L S,N D E J,P F J M,P L M O],[a3,a4,a5,o1,b M Q,b Q K,h O A,m4,e1,l G A,e Q K,l D R,j3,d S A,c B O,w G F,h M G,g4,c4,l F Q,m J E]), ([P I M O,N O S T,N E G I],[a0,b3,a8,a3,a7,a1,a6,a2,a5,b6,c3,o1,w F B,w G A,t5,c1,v4,f D G,b1,b M O,h Q T,c B K,c K A,a G J,t0,e Q K,c B J,c D I,g K M,w G D,z9,g G J,v2,w G E,c B O,g D I,g R L,n1,w G G,e K E,d4,f T B,c M D,d S A,o8,f D M,j J F,w F O])
]
private def rsA43 : List (List Lit × List Cid) := [
  ([N I M O,P D E G,N E G L,P B D G],[a0,a8,a3,a7,a1,a4,a6,a5,e0,o1,c7,o4,e G T,v0,e5,c0,h Q M,w G A,m4,g K M,e K B,b5,v2,h6,j1,h O A,n K R,l G A,f T A,g D A,g R D,h L Q,j Q E,n9,n1,n M F,c4,a R K,d S A,l F R,h Q A,e B M,e T R,i0,b T O,j Q D,n O S,d0,m A D,f G L]), ([N E G I],[a0,a8,a7,a1,a6,a2,a5,w F B,w G A,t5,c1,g6,c B K,c K B,a G J,c B J,z9,w G J,c J B,v4,w G I,c S D,c S B,g D F,g R I,w E E,n1,g4,h D S,j1,m F O,w G G,c4,l D L]),
  ([P F J M,N B G I,N G I M,N A E G,N M O Q,N D E I,N E I M,P M O S],[a8,a2,c3,w G K,y1,j K B,d F Q,m6,h1,x5,a E S,m7,d E S,h R S,h E J,c9,e F R,i Q A]), ([N B G I,N J M Q,N E L O,P E L S,N A E G,N M O Q,N D E I,N E I M,P M O S],[a0,a8,a1,a4,a2,w G K,d R M,l0,l J A,h O L,x5,h F M,d O B,e T F,w G L,w5,e B K,e S J,i L B,h G D,d0,f I F,h S R,j O K,d J O]),
  ([N F J M,N J M Q,N E L O,P E L S,N D F K,N A B G,N B E G,N A L O,N M O Q],[a8,a1,c3,e B K,e S J,q0,e O L,i G R,l I T,a D J,i L A,d0,a B J,f I F,d E K,j O K]), ([P I L S,P L O Q],[a0,a8,a3,a7,a1,a4,a6,a2,a5,c3,e0,o1,w G K,b4,b1,d F Q,m6,f9,n6,h J G,n K R,o4,f T Q,g M M,h F K,m B E,h F E,q8,n M A,b5,g G S,f F I,m4,h Q K,v0,e T F,f F D,l I R,c R T,e O A,h1,c S B,h I L,t0,w5,w G M,f M I,a D D,w G O,d B L,y1,i Q B,m8,f K R,h R M]),
  ([N D F J,P D J M,P L S T,P I M R,N E L M,N A L O,P E I O,N B E G,N A E G,N F J K],[a0,a8,a7,a4,a2,b6,c3,d3,a T S,m8,m7,b1,m6,h O R,q1,h R M,h R S,c O M,i F O,c9,d7,i Q A,i Q F,m B G,f L M]), ([P F J M,P L S T,N E L M,N D E I,N A L O,P E I O,N B E G,N A E G,N M O Q,N E L O],[a0,a8,a7,a4,a2,a5,b6,c3,d3,w G K,l J A,b1,v0,d F Q,h O R,q6,l I R,a E S,c O M,e O B,h1,d7,d E S,l I O,e F R,w G R,y1,j K F,m B G,f R T]),
  ([N D E L,N A E G,N J M R,N B D F,N E L O,P J M O,P F K M,N E L M],[a8,c3,j O K,j K G,q0,d J Q,d0,e O M,h S R,l I T]), ([P L O Q],[a0,a8,a3,a7,a1,a4,a2,a5,b6,c3,e0,d3,o1,w G K,w G Q,b4,b1,q0,f9,h O R,n6,g T J,h J G,n K R,o6,c O M,l J A,c J L,e O D,d7,b5,b G D,i G I,j A M,t8,b L K,m4,b G B,e O M,v0,e T F,d2,l I R,q6,e O A,e O B,n F F,f F I,n M A,w G S,e B L,e S J,e S O,l I T,i L A,w G T,f R T,m B G,m B M,w5,d0,h S R,i F L,d J Q,j S L]),
  ([N D F K,P D F J,P D J M],[a0,a3,a7,a4,a2,a5,o1,w I A,a T M,a T R,b A A,b1,j1,d4,a T K,h6,b S L,d E F,e F K,b5,b S K,o2,m4,d D S,d I J,f T E,i A B,e S J,f O J,i S I]), ([N E L O,P D F K],[a0,a8,a3,a7,a1,a4,a6,a2,a5,c3,o1,w G K,w I A,c7,b1,q0,q7,e K O,j1,d4,c G O,h6,e O G,l I Q,b5,l I S,e M R,m4,d D B,v0,e T F,l I R,e O A,h1,l L T,o8,w5,n F B,f R G]),
  ([N G I M,P D F K],[a0,a3,a7,a1,a4,a2,c3,e0,d3,o1,w I A,b1,e M T,e O A,h1,f9,h O R,e K O,d4,h Q T,c I R,c O M,o8,e T F,c O T,n F B,h I L,g G S,w5]), ([P D F J,P D J M],[a0,b3,a3,a7,a1,a4,a2,a5,o1,w G K,w I A,w I B,b1,j1,d4,w I E,h6,b5,m4,v0,h F M,w F R,o2,t4,o8,j J A,l F E,g I I]),
  ([P D E L,P K R S,P E L O],[a0,b2,a3,a7,a1,a2,c3,o1,w G K,g I L,j B G,b4,n E A,g T L,m2,e M S,f E I,l F F,g I I]), ([N I K R,P D F K,N D F J],[a0,a8,b2,a3,a7,a4,a6,a2,a5,b6,c3,o1,w G K,w I A,w I D,w I E,a T O,a T S,b4,n A M,b1,f D D,e M S,o4,e F F,j O R,e5,m2,w I G,b I A,b S I,h F M,b Q S,j J B,h G R,o2,d I Q,e Q S,l Q R,g B F,g Q B,a F I,i T L,h0,i A K,i F J,d J F,j T A])
]
private def rsA44 : List (List Lit × List Cid) := [
  ([P L O S,N D F J],[a0,a8,a7,a1,a4,a6,a2,a5,b6,c3,d3,w G K,w I A,b1,h O R,o4,j1,d4,c O M,e B D,d7,h1,e5,h F R,h F M,l I R,v7,t0,b L T,g A T,g O Q,h G K,b L S,i M K,e E S,g J F,h0,j Q Q,i A J,d I Q]), ([N D F J],[a0,b3,a3,a7,a4,a2,a5,b6,c3,d3,o1,w G K,w I A,w I J,n A Q,b4,b1,h O R,j1,d4,c S A,n E D,n J T,m2,c O M,x8,e O F,e F K,b Q S,d7,f D M,l L Q,g5,e Q S,n E B,n E A,b S B,e M S,w I I,b R A,l Q R,d D T,g B F,i A Q,a F I]),
  ([],[a0,a3,a7,a4,a2,a5,o1,w G K,w I A,w I K,b4,b1,g6,j1,d4,w I F,n B D,a T E,h6,b B G,b B K,j T D,b5,e F K,b S K,m4,o2,e F G,e F R,h F M,n E Q,w I E,f S K,d D S])
]

private def rupStepsA : StepTree := .node (.node (.node (.node (.node (.leaf rsA0) (.leaf rsA1)) (.node (.leaf rsA2) (.node (.leaf rsA3) (.leaf rsA4)))) (.node (.node (.leaf rsA5) (.node (.leaf rsA6) (.leaf rsA7))) (.node (.leaf rsA8) (.node (.leaf rsA9) (.leaf rsA10))))) (.node (.node (.node (.leaf rsA11) (.leaf rsA12)) (.node (.leaf rsA13) (.node (.leaf rsA14) (.leaf rsA15)))) (.node (.node (.leaf rsA16) (.node (.leaf rsA17) (.leaf rsA18))) (.node (.leaf rsA19) (.node (.leaf rsA20) (.leaf rsA21)))))) (.node (.node (.node (.node (.leaf rsA22) (.leaf rsA23)) (.node (.leaf rsA24) (.node (.leaf rsA25) (.leaf rsA26)))) (.node (.node (.leaf rsA27) (.node (.leaf rsA28) (.leaf rsA29))) (.node (.leaf rsA30) (.node (.leaf rsA31) (.leaf rsA32))))) (.node (.node (.node (.leaf rsA33) (.node (.leaf rsA34) (.leaf rsA35))) (.node (.leaf rsA36) (.node (.leaf rsA37) (.leaf rsA38)))) (.node (.node (.leaf rsA39) (.node (.leaf rsA40) (.leaf rsA41))) (.node (.leaf rsA42) (.node (.leaf rsA43) (.leaf rsA44))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_A : checkProof initClausesA origSpecsA rupStepsA = true := rfl

private def initClausesB : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [N J K O], [N G I L,N O R S], [N G I L], [N J K M], [N F I M], [P I L M]]

private def spB0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1T A B D F, .m1F A B E F, .m3F A B E F, .m1T A B E G, .m3F A B E G, .m1F A B E L,
  .m3F A B E L, .m3F A B E M, .m1F A B F L, .m3F A B G L, .m2F A B L M, .m3F A B L O, .m1F A D E F, .m2F A D E F,
  .m3F A D E F, .m3T A D E F, .m1T A D E G, .m3F A D F G, .m2F A D F L, .m3F A D F L, .m3F A E F L, .m3F A E F Q,
  .m3F A E G I, .m1F A E G L, .m1F A E I L, .m3F A E J L, .m3F A E L O, .m3F A E L Q, .m3F A F G I, .m3F A F G Q
]
private def spB1 : List (OrigSpec) := [
  .m3F A F I L, .m2T A F L M, .m3T A F L M, .m3F A F L O, .m3T A G I J, .m3F A G L O, .m3T A I L M, .m3T A J K R,
  .m3F A L M O, .m3F A L M Q, .m1F B D E F, .m2F B D E F, .m2T B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G,
  .m1F B D E L, .m2F B D E L, .m3F B D E L, .m1T B D F G, .m3F B D F G, .m1T B D F I, .m2T B D F I, .m2T B D F J,
  .m3T B D F J, .m1T B D G J, .m3T B D G J, .m1F B D G M, .m1T B D I J, .m3T B D I J, .m1F B D I L, .m1T B E F G
]
private def spB2 : List (OrigSpec) := [
  .m2T B E F I, .m3T B E F I, .m3F B E F L, .m1F B E G L, .m1T B E G L, .m3F B E G M, .m3F B E I L, .m1F B E L M,
  .m2T B E L M, .m3T B E L M, .m3F B E L O, .m3F B E L Q, .m2F B E M Q, .m3F B F G I, .m3F B F G J, .m3F B F G Q,
  .m1T B F I J, .m3T B F I J, .m3F B F I L, .m3F B F I Q, .m3F B F L Q, .m2F B F M Q, .m3F B F M Q, .m2F B F O Q,
  .m3F B G I L, .m2F B G I Q, .m3F B G I Q, .m2T B G L M, .m3T B G L M, .m1F B G L O, .m3F B G L O, .m2F B G M Q
]
private def spB3 : List (OrigSpec) := [
  .m3F B G M Q, .m3T B I L M, .m2F B I M Q, .m3F B I M Q, .m3F B L M O, .m2F B L M Q, .m3F B L M Q, .m3F B L O Q,
  .m2F B M O Q, .m3F B M O Q, .m1F D E F G, .m1T D E F G, .m2T D E F G, .m3F D E F G, .m3T D E F G, .m1T D E F I,
  .m2F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2T D E F J, .m3T D E F J, .m2T D E F K, .m1T D E F L,
  .m2F D E F L, .m3F D E F L, .m3T D E F L, .m1F D E F M, .m3F D E F M, .m1T D E G I, .m2T D E G I, .m2T D E G J
]
private def spB4 : List (OrigSpec) := [
  .m2T D E G K, .m3T D E G K, .m1F D E G L, .m1T D E G L, .m2F D E G L, .m3F D E G L, .m3T D E G L, .m3F D E G O,
  .m3F D E G Q, .m1T D E I J, .m2T D E I J, .m3T D E I J, .m1F D E I L, .m3F D E I L, .m1F D E I M, .m1T D E I O,
  .m2T D E J K, .m3T D E J K, .m1F D E J L, .m3F D E J L, .m2F D E L M, .m3F D E L M, .m3T D E L M, .m1T D E L O,
  .m3F D E L Q, .m3T D E M O, .m1F D F G I, .m2T D F G I, .m3T D F G I, .m1F D F G J, .m2T D F G J, .m3F D F G J
]
private def spB5 : List (OrigSpec) := [
  .m1F D F G L, .m2F D F G L, .m3F D F G L, .m2F D F G M, .m3F D F G Q, .m1T D F I J, .m2T D F I J, .m3T D F I J,
  .m3T D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m2F D F I M, .m3F D F I M, .m3T D F I O, .m2T D F J K,
  .m2F D F J M, .m3F D F J M, .m3F D F L M, .m3F D F L Q, .m1T D G I J, .m2T D G I J, .m3T D G I J, .m2F D G I L,
  .m3F D G I L, .m2F D G I M, .m3T D G I M, .m2T D G J K, .m2F D G J L, .m2F D G J M, .m1T D G L M, .m3T D G L M
]
private def spB6 : List (OrigSpec) := [
  .m2F D I J L, .m1T D I J M, .m2F D I J M, .m3T D I L M, .m3F D I M Q, .m3T D J K R, .m1T D J L M, .m3T D J L M,
  .m3T D J M O, .m2F E F G I, .m2T E F G I, .m3F E F G I, .m2T E F G J, .m3F E F G J, .m1F E F G L, .m2F E F G L,
  .m3F E F G L, .m2F E F G M, .m1F E F G Q, .m3F E F G Q, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m1F E F I K,
  .m2T E F I K, .m1F E F I L, .m2F E F I L, .m3F E F I L, .m2F E F I M, .m3F E F I M, .m1F E F I Q, .m3F E F I Q
]
private def spB7 : List (OrigSpec) := [
  .m2T E F J K, .m1F E F J L, .m2F E F J M, .m1F E F K L, .m2F E F K M, .m2T E F K Q, .m1T E F L M, .m2F E F L M,
  .m2T E F L M, .m3F E F L M, .m1F E F L O, .m2F E F L Q, .m2T E F L Q, .m3F E F L Q, .m3T E F L Q, .m1T E F M O,
  .m2T E F M O, .m3T E F M O, .m3F E F M Q, .m2F E F Q R, .m3F E F Q R, .m2T E G I J, .m3T E G I J, .m2T E G I K,
  .m3T E G I K, .m1F E G I L, .m1T E G I L, .m2F E G I L, .m3F E G I L, .m1F E G I M, .m2F E G I M, .m3F E G I M
]
private def spB8 : List (OrigSpec) := [
  .m1F E G I Q, .m2F E G J L, .m2F E G J M, .m2F E G L M, .m2T E G L M, .m3T E G L M, .m1F E G L O, .m1T E G M O,
  .m2T E G M O, .m3T E G M O, .m1T E G M Q, .m1F E G Q T, .m1T E I J K, .m2F E I J K, .m3F E I J K, .m2F E I J L,
  .m1T E I J M, .m1F E I K M, .m2F E I K M, .m1T E I L M, .m2T E I L M, .m3T E I L M, .m2F E I L Q, .m3F E I M Q,
  .m2F E J K L, .m2F E J K O, .m3T E J K Q, .m3T E J K R, .m1T E J L M, .m3T E J L M, .m1T E J M O, .m3T E J M O
]
private def spB9 : List (OrigSpec) := [
  .m3T E K L M, .m3T E K L O, .m3T E K M O, .m2F E L M O, .m3F E L M O, .m3T E L M Q, .m3F E L M S, .m2F E L M T,
  .m3F E L M T, .m3F E L O Q, .m2F E L O S, .m3F E L O S, .m2F E L Q S, .m2F E L Q T, .m3F E L Q T, .m3F E L R S,
  .m2F E L S T, .m3F E L S T, .m3F E M O Q, .m2F E M O S, .m3F E M O S, .m3F E Q S T, .m1T F G I J, .m2T F G I J,
  .m3T F G I J, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M, .m2T F G I M
]
private def spB10 : List (OrigSpec) := [
  .m3F F G I M, .m3T F G I M, .m1F F G I Q, .m3T F G J K, .m2F F G J L, .m1F F G K L, .m1T F G L M, .m2F F G L O,
  .m1T F G M O, .m1F F G M Q, .m2F F I J K, .m3F F I J K, .m1T F I J L, .m2F F I J L, .m1T F I J M, .m2F F I J M,
  .m3F F I J Q, .m2T F I J R, .m2F F I K L, .m1T F I K M, .m3T F I K M, .m2T F I K R, .m3T F I K R, .m1T F I L M,
  .m3T F I L M, .m3T F I L O, .m2F F I L Q, .m3F F I L Q, .m2F F I L T, .m3F F I L T, .m1F F I M O, .m2F F I M O
]
private def spB11 : List (OrigSpec) := [
  .m3F F I M O, .m1F F I M Q, .m2F F I M Q, .m3F F I M Q, .m1F F I M R, .m3F F I M R, .m2F F I M T, .m2F F J K M,
  .m3T F J K Q, .m3T F J K R, .m1F F J L R, .m1F F L M O, .m2F F L M O, .m3F F L M O, .m1F F L M Q, .m3F F L M Q,
  .m1T F L M R, .m3T F L M R, .m3F F L O Q, .m2F F L O S, .m3F F L O S, .m2T F L Q R, .m2F F L Q S, .m3F F L Q S,
  .m3F F M O R, .m3T F M O R, .m3F F M O S, .m2F F M Q S, .m1T G I J K, .m1T G I J L, .m1T G I J M, .m3T G I J M
]
private def spB12 : List (OrigSpec) := [
  .m2T G I J R, .m2F G I K L, .m3F G I K M, .m3F G I K O, .m2T G I K R, .m3T G I K R, .m1F G I K S, .m2F G I L Q,
  .m3F G I L Q, .m2F G I L S, .m3F G I L S, .m2F G I L T, .m3F G I L T, .m2T G I M O, .m3T G I M O, .m1F G I M Q,
  .m3F G I M Q, .m1F G I M S, .m1F G I O R, .m2T G I Q R, .m3T G I Q R, .m2F G J K O, .m3F G J K O, .m3T G J K Q,
  .m1T G J K R, .m2T G J K R, .m3T G J K R, .m1T G J M O, .m3T G J M O, .m3T G J O R, .m1T G K M O, .m3T G K M O
]
private def spB13 : List (OrigSpec) := [
  .m2F G L M O, .m3F G L M O, .m1T G L M Q, .m3F G L M Q, .m2F G L O Q, .m3F G L O Q, .m2F G L Q S, .m2F G L Q T,
  .m2F G M O Q, .m3F G M O Q, .m2F G M O S, .m3F G M O S, .m3F I J K L, .m2F I J K M, .m3F I J K M, .m2F I J K O,
  .m3F I J K O, .m1F I J K Q, .m3F I J K Q, .m1F I J K R, .m2F I J K R, .m2T I J K R, .m2F I J L M, .m2F I J L O,
  .m2F I J M O, .m2F I J M R, .m2T I K M Q, .m1T I K M R, .m3T I K Q R, .m2F I K Q S, .m3F I K Q S, .m3F I K R S
]
private def spB14 : List (OrigSpec) := [
  .m2T I L M O, .m1T I L M Q, .m1T I L M T, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m3T I L O S, .m3F I L R S,
  .m2F I M O Q, .m2T I M O Q, .m3F I M O Q, .m3T I M O Q, .m1F I M O R, .m1T I M O R, .m2T I M O R, .m3T I M O R,
  .m1T I M O S, .m2T I M O S, .m3T I M O S, .m2T I M Q R, .m3T I M Q R, .m3T I M Q S, .m2T I M R S, .m3T I M R S,
  .m2T I O Q R, .m3F I O Q R, .m2F I Q R S, .m3F I Q R S, .m2F J K M O, .m3F J K M Q, .m3F J K M R, .m1F J K O R
]
private def spB15 : List (OrigSpec) := [
  .m3F J K O R, .m3F J K O S, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m2T J K R S, .m2F J M O R, .m1T J M Q R,
  .m3F J O Q R, .m1T K L M R, .m3T K M O Q, .m1T K M O R, .m3T K M O R, .m1T K M O S, .m3T K M O S, .m1T K M Q R,
  .m2T K M Q R, .m3T K M Q R, .m2T K M R S, .m1T K O Q R, .m2T K O Q R, .m3T K O Q R, .m3T K O Q T, .m2T K O R S,
  .m2T K O R T, .m3T K O R T, .m2T K O S T, .m3T K O S T, .m2F K Q R S, .m3F K Q R S, .m2T K Q R T, .m1F L M O Q
]
private def spB16 : List (OrigSpec) := [
  .m1T L M O Q, .m2F L M O Q, .m2T L M O Q, .m3F L M O Q, .m3T L M O Q, .m1F L M O R, .m2F L M O R, .m3F L M O R,
  .m2F L M O S, .m3F L M O S, .m3F L M O T, .m1F L M Q S, .m3F L O Q R, .m3T L O Q R, .m1F L O Q S, .m2F L O Q S,
  .m2F L Q R S, .m3F L Q R S, .m2F L Q S T, .m3F L Q S T, .m2T L R S T, .m1F M O Q R, .m2T M O Q R, .m3F M O Q R,
  .m3T M O Q R, .m1F M O Q S, .m2T M O Q S, .m3F M O Q S, .m1F M O R S, .m2T M O R S, .m2F M O R T, .m1F M Q R S
]
private def spB17 : List (OrigSpec) := [
  .m2F M Q R S, .m3F M Q R S, .m2F M R S T, .m1F O Q R S, .m1T O Q R S, .m2F O Q R S, .m3F O Q R S, .m1F O Q R T,
  .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m1F O R S T, .m2F O R S T, .m3F O R S T, .m2F Q R S T, .m3F Q R S T,
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D I J,
  .k5 A B D J K, .k5 A B D L M, .k5 A B E F G, .k5 A B E F J, .k5 A B E G J, .k5 A B E G K, .k5 A B E I J, .k5 A B E J K
]
private def spB18 : List (OrigSpec) := [
  .k5 A B F G J, .k5 A B F I J, .k5 A B G I J, .k5 A B G K R, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E G J,
  .k5 A D E G K, .k5 A D E I J, .k5 A D E J K, .k5 A D E K Q, .k5 A D F G J, .k5 A D F I J, .k5 A D F I O, .k5 A D F I Q,
  .k5 A D F J K, .k5 A D G I J, .k5 A D G J K, .k5 A D G K R, .k5 A D I K R, .k5 A D J K R, .k5 A E F G J, .k5 A E F I J,
  .k5 A E G I J, .k5 A E G J K, .k5 A E I K Q, .k5 A E J K R, .k5 A F G I J, .k5 A F G K R, .k5 A F I J R, .k5 A F I K R
]
private def spB19 : List (OrigSpec) := [
  .k5 A F I O R, .k5 A F L O Q, .k5 A G I J R, .k5 A G I K R, .k5 A G I M O, .k5 A G J K Q, .k5 A G J K S, .k5 A G L M R,
  .k5 A I K Q R, .k5 A I L O R, .k5 A I M O R, .k5 A J K Q R, .k5 A J K R S, .k5 A J K S T, .k5 A J R S T, .k5 B D F G J,
  .k5 B D F I J, .k5 B D F J R, .k5 B D F K R, .k5 B D F L Q, .k5 B D F M O, .k5 B D F M Q, .k5 B D G I J, .k5 B D G J K,
  .k5 B D G J R, .k5 B D G K R, .k5 B D G M Q, .k5 B D I J Q, .k5 B D I J R, .k5 B D I K Q, .k5 B D I K R, .k5 B D I M O
]
private def spB20 : List (OrigSpec) := [
  .k5 B D I O R, .k5 B D J K R, .k5 B D J K S, .k5 B D J O R, .k5 B D M O R, .k5 B E F G J, .k5 B E F I J, .k5 B E G I J,
  .k5 B E I J Q, .k5 B E I J R, .k5 B E I K R, .k5 B E J K R, .k5 B E J O R, .k5 B E L M O, .k5 B E L M Q, .k5 B E L Q R,
  .k5 B F G I J, .k5 B F G J K, .k5 B F G K R, .k5 B F I J R, .k5 B F I K Q, .k5 B F I L O, .k5 B F I O R, .k5 B F J K R,
  .k5 B G I K R, .k5 B G J K R, .k5 B G M O R, .k5 B I L O Q, .k5 B I M O R, .k5 B I M O T, .k5 B I M R S, .k5 B J K R S
]
private def spB21 : List (OrigSpec) := [
  .k5 B L M O R, .k5 B M O R S, .k5 D E F G J, .k5 D E F I J, .k5 D E F I K, .k5 D E F I O, .k5 D E F J K, .k5 D E F J R,
  .k5 D E F K R, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F L S, .k5 D E F M Q, .k5 D E F Q R, .k5 D E G I J,
  .k5 D E G I M, .k5 D E G J K, .k5 D E G J R, .k5 D E G K R, .k5 D E G M Q, .k5 D E G Q R, .k5 D E I J Q, .k5 D E I J R,
  .k5 D E I K Q, .k5 D E I K R, .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I M Q, .k5 D E I M R, .k5 D E I O R
]
private def spB22 : List (OrigSpec) := [
  .k5 D E I Q R, .k5 D E J K Q, .k5 D E J K R, .k5 D E J K S, .k5 D E J K T, .k5 D E J L M, .k5 D E J M O, .k5 D E J M R,
  .k5 D E J O R, .k5 D E J O S, .k5 D E L M Q, .k5 D E L M R, .k5 D E L O Q, .k5 D E L Q R, .k5 D E M O Q, .k5 D E M O R,
  .k5 D E M O S, .k5 D E M Q R, .k5 D E O Q R, .k5 D E O R S, .k5 D F G I J, .k5 D F G J K, .k5 D F G K R, .k5 D F G Q R,
  .k5 D F I J O, .k5 D F I J Q, .k5 D F I J R, .k5 D F I K Q, .k5 D F I K R, .k5 D F I K S, .k5 D F I L O, .k5 D F I O Q
]
private def spB23 : List (OrigSpec) := [
  .k5 D F I O R, .k5 D F I O S, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K Q, .k5 D F J K R, .k5 D F J K S, .k5 D F J K T,
  .k5 D F J O R, .k5 D F J Q R, .k5 D F J R S, .k5 D F K Q R, .k5 D F L M Q, .k5 D F M Q R, .k5 D F O Q R, .k5 D G I J M,
  .k5 D G I J R, .k5 D G I K Q, .k5 D G I K R, .k5 D G I K S, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R, .k5 D G I O Q,
  .k5 D G I O R, .k5 D G I Q R, .k5 D G I R S, .k5 D G J K Q, .k5 D G J K R, .k5 D G J K S, .k5 D G J M R, .k5 D G J O Q
]
private def spB24 : List (OrigSpec) := [
  .k5 D G J O R, .k5 D G J Q R, .k5 D G J R S, .k5 D G K Q R, .k5 D G L M Q, .k5 D G L M R, .k5 D G L O Q, .k5 D G M O R,
  .k5 D I K Q R, .k5 D I L O Q, .k5 D I L O R, .k5 D I L Q S, .k5 D I M O Q, .k5 D I M O R, .k5 D I M O S, .k5 D J K Q R,
  .k5 D J K R S, .k5 D J K R T, .k5 D J K S T, .k5 D J M O Q, .k5 D J M O R, .k5 D J M R S, .k5 D J O Q R, .k5 D J O R S,
  .k5 D J O R T, .k5 D J R S T, .k5 D L M O R, .k5 D M O Q R, .k5 E F G I J, .k5 E F I J Q, .k5 E F I J R, .k5 E F I K Q
]
private def spB25 : List (OrigSpec) := [
  .k5 E F I K R, .k5 E F I L O, .k5 E F I O Q, .k5 E F I Q R, .k5 E F I Q S, .k5 E F J K Q, .k5 E F J K R, .k5 E F J O R,
  .k5 E F L M O, .k5 E F L M Q, .k5 E F L M R, .k5 E F L O Q, .k5 E F L O R, .k5 E F L Q R, .k5 E F L S T, .k5 E F M O Q,
  .k5 E F M O R, .k5 E F M O S, .k5 E F M Q R, .k5 E F M R S, .k5 E F O Q R, .k5 E G I J M, .k5 E G I J Q, .k5 E G I J R,
  .k5 E G I K Q, .k5 E G I K R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R
]
private def spB26 : List (OrigSpec) := [
  .k5 E G I R S, .k5 E G J K Q, .k5 E G J K S, .k5 E G J O R, .k5 E G K Q R, .k5 E G K S T, .k5 E G L M Q, .k5 E G L M R,
  .k5 E G L O Q, .k5 E G M O Q, .k5 E G M O R, .k5 E G M O S, .k5 E G M Q R, .k5 E G O Q R, .k5 E G O R S, .k5 E I J Q R,
  .k5 E I K Q R, .k5 E I K R S, .k5 E I L M Q, .k5 E I L O Q, .k5 E I L O R, .k5 E I L Q S, .k5 E I M O Q, .k5 E I M O R,
  .k5 E I M O S, .k5 E I M Q R, .k5 E J K Q R, .k5 E J K Q S, .k5 E J K R S, .k5 E J K R T, .k5 E J K S T, .k5 E J L O Q
]
private def spB27 : List (OrigSpec) := [
  .k5 E J L O R, .k5 E J M O Q, .k5 E J M O R, .k5 E J M O S, .k5 E J O Q R, .k5 E J Q R T, .k5 E J R S T, .k5 E K L Q R,
  .k5 E K M O Q, .k5 E K M O R, .k5 E K M Q R, .k5 E K O Q R, .k5 E L M O Q, .k5 E L M O R, .k5 F G I J M, .k5 F G I J Q,
  .k5 F G I J R, .k5 F G I K Q, .k5 F G I K R, .k5 F G I K S, .k5 F G I M O, .k5 F G I M Q, .k5 F G I O Q, .k5 F G I O R,
  .k5 F G I O S, .k5 F G I Q R, .k5 F G I R S, .k5 F G J K Q, .k5 F G J K R, .k5 F G J K S, .k5 F G K Q R, .k5 F G L M Q
]
private def spB28 : List (OrigSpec) := [
  .k5 F G L O Q, .k5 F G L Q R, .k5 F G M O Q, .k5 F G M O S, .k5 F G O R S, .k5 F I J R S, .k5 F I K L M, .k5 F I K Q R,
  .k5 F I K R T, .k5 F I L O Q, .k5 F I L O R, .k5 F I O Q R, .k5 F I O Q T, .k5 F I O S T, .k5 F J K Q R, .k5 F J K Q T,
  .k5 F J K R S, .k5 F J K R T, .k5 F J K S T, .k5 F J O Q R, .k5 F J Q R T, .k5 F J R S T, .k5 F K L M Q, .k5 F K O Q R,
  .k5 F K O R T, .k5 F K R S T, .k5 F L M O Q, .k5 F L M O R, .k5 F L M O S, .k5 F L O Q R, .k5 F M O Q R, .k5 F M O R S
]
private def spB29 : List (OrigSpec) := [
  .k5 G I J M R, .k5 G I J Q R, .k5 G I J R S, .k5 G I K L M, .k5 G I K Q R, .k5 G I K R S, .k5 G I M O Q, .k5 G I M O R,
  .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G J K Q R,
  .k5 G J K Q T, .k5 G J K R S, .k5 G J K R T, .k5 G J K S T, .k5 G J M O Q, .k5 G J M O R, .k5 G J M Q R, .k5 G J O Q R,
  .k5 G J O R S, .k5 G J Q R T, .k5 G J R S T, .k5 G K L M Q, .k5 G K L O R, .k5 G K M O Q, .k5 G K M O R, .k5 G K M Q R
]
private def spB30 : List (OrigSpec) := [
  .k5 G K O Q R, .k5 G K R S T, .k5 G L M O S, .k5 G L M R S, .k5 I K R S T, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M R S,
  .k5 I L O Q R, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R T, .k5 I L Q R T, .k5 I L Q S T, .k5 I M O Q R, .k5 I M O Q S,
  .k5 I M O Q T, .k5 I M O R S, .k5 I M O S T, .k5 I M R S T, .k5 I O R S T, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T,
  .k5 J M O Q R, .k5 J O Q R T, .k5 J O R S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q S
]
private def spB31 : List (OrigSpec) := [
  .k5 K L M R S, .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O R S, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R T,
  .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R T, .k5 K O Q S T, .k5 K O R S T, .k5 M O R S T, .k6 A B D E F G, .k6 A B D E F L,
  .k6 A B D E F M, .k6 A B D E F O, .k6 A B D E F Q, .k6 A B D E F S, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G O,
  .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E J K, .k6 A B D E J L, .k6 A B D E J M
]
private def spB32 : List (OrigSpec) := [
  .k6 A B D E L M, .k6 A B D E L O, .k6 A B D E L Q, .k6 A B D E L R, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E M O, .k6 A B D E M Q,
  .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E O S, .k6 A B D E O T, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E S T, .k6 A B D F G L,
  .k6 A B D F I L, .k6 A B D F I M, .k6 A B D F L O, .k6 A B D F L S, .k6 A B D F M O, .k6 A B D G I L, .k6 A B D G I M, .k6 A B D G J L,
  .k6 A B D G L Q, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I M O, .k6 A B D J K L, .k6 A B D L M O, .k6 A B D L O Q, .k6 A B D L Q T
]
private def spB33 : List (OrigSpec) := [
  .k6 A B D M O S, .k6 A B E F G O, .k6 A B E F G Q, .k6 A B E F L T, .k6 A B E F O Q, .k6 A B E F Q T, .k6 A B E F S T, .k6 A B E G I L,
  .k6 A B E G L Q, .k6 A B E G L T, .k6 A B E G M O, .k6 A B E G O Q, .k6 A B E G O S, .k6 A B E G O T, .k6 A B E G Q T, .k6 A B E I K L,
  .k6 A B E I M O, .k6 A B E L M O, .k6 A B E L O Q, .k6 A B E L O S, .k6 A B E L Q S, .k6 A B E L Q T, .k6 A B E L S T, .k6 A B E M O Q,
  .k6 A B E M O S, .k6 A B E O S T, .k6 A B E Q S T, .k6 A B F G L Q, .k6 A B F I L Q, .k6 A B F L M O, .k6 A B F L R S, .k6 A B F L S T
]
private def spB34 : List (OrigSpec) := [
  .k6 A B F M O Q, .k6 A B F O Q R, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B G L M O, .k6 A B G L Q R, .k6 A B G L S T, .k6 A B G M O Q,
  .k6 A B G O Q R, .k6 A B L M O Q, .k6 A B L M O R, .k6 A B L M O S, .k6 A B L M O T, .k6 A B L O S T, .k6 A B L Q R S, .k6 A B L Q S T,
  .k6 A B O Q R S, .k6 A B Q R S T, .k6 A D E F G L, .k6 A D E F G O, .k6 A D E F G Q, .k6 A D E F G S, .k6 A D E F G T, .k6 A D E F I M,
  .k6 A D E F L M, .k6 A D E F L O, .k6 A D E F L Q, .k6 A D E F L S, .k6 A D E F L T, .k6 A D E F M O, .k6 A D E F M T, .k6 A D E F O T
]
private def spB35 : List (OrigSpec) := [
  .k6 A D E F Q S, .k6 A D E F Q T, .k6 A D E F S T, .k6 A D E G I L, .k6 A D E G L O, .k6 A D E G L Q, .k6 A D E G L S, .k6 A D E G L T,
  .k6 A D E G O S, .k6 A D E G Q R, .k6 A D E G Q T, .k6 A D E G S T, .k6 A D E L M O, .k6 A D E L O S, .k6 A D E L O T, .k6 A D E L Q R,
  .k6 A D E L Q S, .k6 A D E L S T, .k6 A D F G L Q, .k6 A D F G L S, .k6 A D F G L T, .k6 A D F I L Q, .k6 A D F I M O, .k6 A D F L M O,
  .k6 A D F L O Q, .k6 A D F L O S, .k6 A D F L R S, .k6 A D F L S T, .k6 A D F Q R S, .k6 A D F Q S T, .k6 A D G L M O, .k6 A D G L S T
]
private def spB36 : List (OrigSpec) := [
  .k6 A E F I K L, .k6 A E F I L Q, .k6 A E F I M O, .k6 A E F I M Q, .k6 A E F I O Q, .k6 A E F L M O, .k6 A E F L R S, .k6 A E F M O Q,
  .k6 A E F Q R S, .k6 A E F Q S T, .k6 A E G I K L, .k6 A E G I L T, .k6 A E G I M O, .k6 A E G M O T, .k6 A E G O S T, .k6 A E G Q R S,
  .k6 A E L M O Q, .k6 A E L M O S, .k6 A E L M O T, .k6 A E L O S T, .k6 A E L Q R S, .k6 A E L Q S T, .k6 A E O Q R S, .k6 A E Q R S T,
  .k6 A F G I K L, .k6 A F G I M O, .k6 A F I J K L, .k6 A F I M O Q, .k6 A F L M O Q, .k6 A F L M O R, .k6 A F L M O S, .k6 A F L M O T
]
private def spB37 : List (OrigSpec) := [
  .k6 A F L O S T, .k6 A F L Q R S, .k6 A F O Q R S, .k6 A F Q R S T, .k6 A G I L S T, .k6 A G L M O Q, .k6 A G L M O R, .k6 A G L M O S,
  .k6 A G L M O T, .k6 A G O Q R S, .k6 A G Q R S T, .k6 A L M O Q S, .k6 A L M O Q T, .k6 A L M O R S, .k6 A L M O S T, .k6 A L M Q S T,
  .k6 A L O Q R S, .k6 A L Q R S T, .k6 A M Q R S T, .k6 A O Q R S T, .k6 B D E F G I, .k6 B D E F G J, .k6 B D E F G L, .k6 B D E F G O,
  .k6 B D E F G Q, .k6 B D E F G R, .k6 B D E F G S, .k6 B D E F G T, .k6 B D E F I M, .k6 B D E F J L, .k6 B D E F J M, .k6 B D E F K L
]
private def spB38 : List (OrigSpec) := [
  .k6 B D E F L M, .k6 B D E F L O, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T, .k6 B D E F M O, .k6 B D E F O S, .k6 B D E F O T,
  .k6 B D E F Q R, .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E F S T, .k6 B D E G I L, .k6 B D E G I Q, .k6 B D E G J L, .k6 B D E G J M,
  .k6 B D E G K L, .k6 B D E G L O, .k6 B D E G L Q, .k6 B D E G L R, .k6 B D E G L S, .k6 B D E G L T, .k6 B D E G M O, .k6 B D E G M T,
  .k6 B D E G O Q, .k6 B D E G O T, .k6 B D E G Q S, .k6 B D E G S T, .k6 B D E I K L, .k6 B D E I K Q, .k6 B D E I L Q, .k6 B D E I L S
]
private def spB39 : List (OrigSpec) := [
  .k6 B D E I M O, .k6 B D E I M Q, .k6 B D E J K L, .k6 B D E K L T, .k6 B D E L M O, .k6 B D E L M Q, .k6 B D E L M S, .k6 B D E L O Q,
  .k6 B D E L O S, .k6 B D E L O T, .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L Q T, .k6 B D E L R T, .k6 B D E L S T, .k6 B D E M O Q,
  .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D F G I K, .k6 B D F G I L, .k6 B D F G J K, .k6 B D F G L Q, .k6 B D F G L S, .k6 B D F G L T,
  .k6 B D F I K L, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I M O, .k6 B D F I M Q, .k6 B D F I M S, .k6 B D F I M T
]
private def spB40 : List (OrigSpec) := [
  .k6 B D F J K L, .k6 B D F L M O, .k6 B D F L M S, .k6 B D F L O Q, .k6 B D F L O S, .k6 B D F L Q S, .k6 B D F L Q T, .k6 B D F L S T,
  .k6 B D F M O Q, .k6 B D F M O S, .k6 B D F Q S T, .k6 B D G I K L, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I M O,
  .k6 B D G I O S, .k6 B D G J K L, .k6 B D G L M O, .k6 B D G L S T, .k6 B D I J K L, .k6 B D I L S T, .k6 B D I M Q S, .k6 B D I O Q S,
  .k6 B D J O Q S, .k6 B D L M O Q, .k6 B D L M O S, .k6 B D L M O T, .k6 B D L O S T, .k6 B D L Q R S, .k6 B E F I K L, .k6 B E F I M O
]
private def spB41 : List (OrigSpec) := [
  .k6 B E F I M Q, .k6 B E F L M O, .k6 B E F M O Q, .k6 B E F Q R S, .k6 B E F Q S T, .k6 B E G I K L, .k6 B E G I O Q, .k6 B E G I O S,
  .k6 B E G M O S, .k6 B E I K O Q, .k6 B E I O Q T, .k6 B E L M O Q, .k6 B E L M O S, .k6 B E L M O T, .k6 B E L O R S, .k6 B E L O S T,
  .k6 B E L Q R S, .k6 B E L Q S T, .k6 B E O Q R S, .k6 B E Q R S T, .k6 B F G I K L, .k6 B F G I L Q, .k6 B F G I O Q, .k6 B F G J K L,
  .k6 B F I J K L, .k6 B F I L Q S, .k6 B F I M O Q, .k6 B F I M O S, .k6 B F I Q R S, .k6 B F L M O Q, .k6 B F L M O R, .k6 B F L M O S
]
private def spB42 : List (OrigSpec) := [
  .k6 B F L M O T, .k6 B F L M R S, .k6 B F L O Q S, .k6 B F L O R S, .k6 B F L O S T, .k6 B F L Q R S, .k6 B F L Q S T, .k6 B F O Q R S,
  .k6 B F Q R S T, .k6 B G L M O Q, .k6 B G L M O R, .k6 B G L M O S, .k6 B G L M O T, .k6 B G L O Q S, .k6 B G L O S T, .k6 B G L Q R S,
  .k6 B G O Q R S, .k6 B G Q R S T, .k6 B I Q R S T, .k6 B L M O Q R, .k6 B L M O Q S, .k6 B L M O Q T, .k6 B L M O R S, .k6 B L M O R T,
  .k6 B L M O S T, .k6 B L M Q S T, .k6 B L M R S T, .k6 B L O Q R S, .k6 B L O R S T, .k6 B L Q R S T, .k6 B M Q R S T, .k6 B O Q R S T
]
private def spB43 : List (OrigSpec) := [
  .k6 D E F J K L, .k6 D E F L M Q, .k6 D E G I M Q, .k6 D E G L M Q, .k6 D E L Q R S, .k6 D F G I K L, .k6 D F G I L Q, .k6 D F G I L S,
  .k6 D F G I L T, .k6 D F G J K L, .k6 D F I M O Q, .k6 D F I M O S, .k6 D F I O Q S, .k6 D F J K O Q, .k6 D F L M O Q, .k6 D F L M O R,
  .k6 D F Q R S T, .k6 D G I L R S, .k6 D G L M O R, .k6 D G L M O S, .k6 D I Q R S T, .k6 D J K M R S, .k6 D L M O Q S, .k6 D L M O Q T,
  .k6 D L M O R S, .k6 D L M O S T, .k6 D L M Q S T, .k6 D L O Q R S, .k6 D L Q R S T, .k6 E F G I K L, .k6 E F G I L Q, .k6 E F G I M O
]
private def spB44 : List (OrigSpec) := [
  .k6 E F G I M Q, .k6 E F G I O Q, .k6 E F G I O S, .k6 E F G I Q S, .k6 E F I J K L, .k6 E F I J K R, .k6 E F I K L Q, .k6 E F I K L T,
  .k6 E F I K O Q, .k6 E F I K O S, .k6 E F I K R S, .k6 E F I L Q S, .k6 E F I L Q T, .k6 E F I L R S, .k6 E F I L S T, .k6 E F I M O Q,
  .k6 E F I M O R, .k6 E F I M O S, .k6 E F I M O T, .k6 E F I M Q S, .k6 E F I M R S, .k6 E F I M R T, .k6 E F I M S T, .k6 E F I O Q S,
  .k6 E F I O R S, .k6 E F I O S T, .k6 E F I Q R S, .k6 E F I Q S T, .k6 E F I R S T, .k6 E F L M O Q, .k6 E F L M O R, .k6 E F L M O S
]
private def spB45 : List (OrigSpec) := [
  .k6 E F L M O T, .k6 E F L M R S, .k6 E F L O Q R, .k6 E F L O S T, .k6 E F L Q R S, .k6 E F L Q S T, .k6 E F M O R S, .k6 E F M Q R S,
  .k6 E F O Q R S, .k6 E F Q R S T, .k6 E G I K L Q, .k6 E G I K L T, .k6 E G I K O R, .k6 E G I K O S, .k6 E G I K R S, .k6 E G I L Q R,
  .k6 E G I L Q S, .k6 E G I L Q T, .k6 E G I L R S, .k6 E G I L S T, .k6 E G I M O Q, .k6 E G I M O S, .k6 E G I M O T, .k6 E G I O Q S,
  .k6 E G I O Q T, .k6 E G I O R S, .k6 E G I O R T, .k6 E G I Q R S, .k6 E G L M O Q, .k6 E G L M O R, .k6 E G L M O S, .k6 E G L M O T
]
private def spB46 : List (OrigSpec) := [
  .k6 E G L O S T, .k6 E G L Q R S, .k6 E G L Q S T, .k6 E G M O Q T, .k6 E G M O R S, .k6 E G M O R T, .k6 E G M O S T, .k6 E G M Q R S,
  .k6 E G O Q R S, .k6 E G Q R S T, .k6 E I Q R S T, .k6 E J K M O Q, .k6 E J K O R T, .k6 E J K O S T, .k6 E J K Q R S, .k6 E K Q R S T,
  .k6 E L M O Q S, .k6 E L M O Q T, .k6 E L M O R S, .k6 E L M O R T, .k6 E L M O S T, .k6 E L M Q R S, .k6 E L M Q S T, .k6 E L M R S T,
  .k6 E L O Q R S, .k6 E L O R S T, .k6 E L Q R S T, .k6 E M Q R S T, .k6 E O Q R S T, .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I L R S
]
private def spB47 : List (OrigSpec) := [
  .k6 F G I L S T, .k6 F G I M O Q, .k6 F G I M O S, .k6 F G I M O T, .k6 F G I M Q S, .k6 F G I M R T, .k6 F G I Q R S, .k6 F G I Q S T,
  .k6 F G L M O Q, .k6 F G L M O S, .k6 F G L M O T, .k6 F G L O R S, .k6 F G L O S T, .k6 F G L Q S T, .k6 F G M O R S, .k6 F G M Q R S,
  .k6 F G O Q R S, .k6 F G Q R S T, .k6 F I J K L Q, .k6 F I J K M O, .k6 F I J K O Q, .k6 F I J K O R, .k6 F I J L M O, .k6 F I J M O Q,
  .k6 F I J M O S, .k6 F I K Q R S, .k6 F I M O Q R, .k6 F I M O Q S, .k6 F I M O Q T, .k6 F I M O R S, .k6 F I M O R T, .k6 F I M O S T
]
private def spB48 : List (OrigSpec) := [
  .k6 F I M Q R S, .k6 F I M Q S T, .k6 F I M R S T, .k6 F I O Q R S, .k6 F I Q R S T, .k6 F L M O Q S, .k6 F L M O Q T, .k6 F L M O R S,
  .k6 F L M O R T, .k6 F L M O S T, .k6 F L M Q R S, .k6 F L M Q S T, .k6 F L M R S T, .k6 F L O Q R S, .k6 F L O R S T, .k6 F L Q R S T,
  .k6 F M Q R S T, .k6 F O Q R S T, .k6 G I K Q R S, .k6 G I L Q R S, .k6 G I Q R S T, .k6 G J K M R S, .k6 G L M O Q R, .k6 G L M O Q S,
  .k6 G L M O Q T, .k6 G L M O R S, .k6 G L M O S T, .k6 G L M Q S T, .k6 G L M R S T, .k6 G L O Q R S, .k6 G L Q R S T, .k6 G M O Q R S
]
private def spB49 : List (OrigSpec) := [
  .k6 G M Q R S T, .k6 G O Q R S T, .k6 I J K L O Q, .k6 I J K M O Q, .k6 I J K M O S, .k6 I J K M O T, .k6 I J K M R S, .k6 I J K O R S,
  .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J L M O Q, .k6 I J M O Q T, .k6 I J M O R S, .k6 I J M O R T, .k6 I J M O S T,
  .k6 I J M R S T, .k6 I J O Q R S, .k6 I J Q R S T, .k6 I K Q R S T, .k6 I M O Q R S, .k6 L M O Q R S, .k6 L M O Q S T, .k6 L M O R S T,
  .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j35 A F B B D E, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F
]
private def spB50 : List (OrigSpec) := [
  .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B F D E, .j44 A I E F B D, .j44 A J B F D E, .j44 A J E F B D,
  .j44 A J E F B G, .j44 A J E F D G, .j44 A J E I B D, .j44 A J F I B D, .j35 A J I B D E, .j44 A L B D F I, .j44 A L B D G I, .j44 A L B D I K,
  .j44 A L B D J K, .j44 A L B E D F, .j44 A L B E D I, .j44 A L B E J K, .j44 A L B F D E, .j44 A L D E J K, .j44 A L E F D J, .j44 A L E F J K,
  .j35 A L B B D E, .j35 A L B B E G, .j35 A L B D E F, .j35 A L B D E G, .j35 A L B D E I, .j35 A L B D E J, .j35 A L B D F G, .j35 A L B D F I
]
private def spB51 : List (OrigSpec) := [
  .j35 A L B G I K, .j35 A L E B D F, .j35 A L E B D G, .j35 A L E B D I, .j35 A L E B D J, .j35 A L E B F G, .j35 A L E B F I, .j35 A L E D F G,
  .j35 A L E D G I, .j35 A L E E F I, .j35 A L E F I K, .j35 A L F B D E, .j35 A L F B D G, .j35 A L F B D I, .j35 A L F B D J, .j35 A L F B E G,
  .j35 A L F B F I, .j35 A L F B G I, .j35 A L F D E G, .j35 A L F E G I, .j35 A L F E I K, .j35 A L G B D E, .j35 A L G B D I, .j35 A L G D E F,
  .j35 A L G E F I, .j44 A M B G D E, .j44 A M B L F I, .j44 A M B L J K, .j44 A M E F J K, .j44 A M E G B D, .j44 A M E L J K, .j44 A M F L J K
]
private def spB52 : List (OrigSpec) := [
  .j35 A M L B D E, .j35 A M L B D F, .j35 A M L B D G, .j35 A M L B D I, .j35 A M L B D J, .j35 A M L B E F, .j35 A M L B E I, .j35 A M L B E J,
  .j35 A M L B F I, .j35 A M L B G I, .j35 A M L D E F, .j35 A M L D E G, .j35 A M L D E I, .j35 A M L D F G, .j35 A M L D F I, .j35 A M L D G I,
  .j35 A M L E F I, .j35 A M L E G I, .j35 A M L F G I, .j35 A M L F G L, .j35 A M L I J K, .j35 A O B D E F, .j35 A O B D E G, .j35 A O B D E L,
  .j35 A O B F I M, .j35 A O E B D F, .j35 A O E B D G, .j35 A O E B F G, .j35 A O E D F L, .j35 A O F B D E, .j35 A O F D E L, .j35 A O G B D E
]
private def spB53 : List (OrigSpec) := [
  .j35 A O G D E L, .j35 A O G G L M, .j35 A O L B F M, .j35 A O L F I M, .j35 A O L I J K, .j35 A Q B D E L, .j35 A Q B F G M, .j35 A Q B G I L,
  .j35 A Q E B D L, .j35 A Q E B F G, .j35 A Q E B F L, .j35 A Q E D F L, .j35 A Q E D G L, .j35 A Q E G I L, .j35 A Q E L M O, .j35 A Q F B E L,
  .j35 A Q F B G L, .j35 A Q F D E G, .j35 A Q F F I L, .j35 A Q G B F L, .j35 A Q G D E L, .j35 A Q G D F L, .j35 A Q G E F L, .j35 A Q L B D E,
  .j35 A Q M D E G, .j35 A Q O B D E, .j35 A Q O B L M, .j35 A Q O D E G, .j35 A Q O D F L, .j35 A Q O E L M, .j35 A Q O F L M, .j35 A Q O G L M
]
private def spB54 : List (OrigSpec) := [
  .j35 B G D D E F, .j44 B I E F D G, .j44 B I E F F G, .j35 B I F D E F, .j35 B I F D E G, .j44 B J E F D G, .j44 B J E I D G, .j44 B J F G D E,
  .j44 B J F I D E, .j44 B J F I D G, .j44 B J G I D E, .j44 B L D F G I, .j44 B L E F D I, .j44 B L E F D J, .j44 B L E F J K, .j44 B L E G D F,
  .j44 B L E G J K, .j44 B L F G D E, .j35 B L D D E F, .j35 B L D D E G, .j35 B L D F I K, .j35 B L E D F G, .j35 B L E D F I, .j35 B L E D F J,
  .j35 B L E D F K, .j35 B L E D G I, .j35 B L E D I K, .j35 B L E F G I, .j35 B L E F I K, .j35 B L E G I K, .j35 B L E I J K, .j35 B L F D E F
]
private def spB55 : List (OrigSpec) := [
  .j35 B L F D E G, .j35 B L F D E I, .j35 B L F D E J, .j35 B L F D E K, .j35 B L F D G I, .j35 B L F D I K, .j35 B L F E G I, .j35 B L F E I K,
  .j35 B L F F G I, .j35 B L F G I K, .j35 B L G D E F, .j35 B L G D E I, .j35 B L G D E K, .j35 B L G D F I, .j35 B L G D I K, .j35 B L G E F I,
  .j44 B M D L J K, .j44 B M E G D F, .j44 B M E G D J, .j44 B M E G J K, .j44 B M E L D J, .j44 B M E L F I, .j44 B M E L G J, .j44 B M E L G K,
  .j44 B M E L J K, .j44 B M F L D J, .j44 B M F L J K, .j44 B M G I D J, .j44 B M G L D E, .j44 B M G L D J, .j44 B M G L F I, .j35 B M E D F I
]
private def spB56 : List (OrigSpec) := [
  .j35 B M F D E G, .j35 B M F D E I, .j35 B M F D E J, .j35 B M F D G I, .j35 B M F D G K, .j35 B M G D E I, .j35 B M G D F I, .j35 B M L D E F,
  .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E J, .j35 B M L D E K, .j35 B M L D E L, .j35 B M L D F G, .j35 B M L D F I, .j35 B M L D F J,
  .j35 B M L D G I, .j35 B M L D G L, .j35 B M L D I K, .j35 B M L D J K, .j35 B M L E F I, .j35 B M L E G I, .j35 B M L E G J, .j35 B M L E I K,
  .j35 B M L F G I, .j35 B M L F I K, .j35 B M L G I K, .j35 B M L G J K, .j35 B M L I J K, .j44 B O E F D J, .j44 B O E I D J, .j44 B O E L D J
]
private def spB57 : List (OrigSpec) := [
  .j44 B O F G D J, .j44 B O F I D E, .j44 B O F I D J, .j44 B O G I D J, .j44 B O I M D E, .j44 B O I M D J, .j44 B O L M J K, .j35 B O E E L M,
  .j35 B O E F I M, .j35 B O F D E G, .j35 B O F E L M, .j35 B O F F L M, .j35 B O G D E F, .j35 B O G F L M, .j35 B O L D E F, .j35 B O L D F M,
  .j35 B O L D G I, .j35 B O L D G K, .j35 B O L D I M, .j35 B O L F I M, .j35 B O L F L M, .j35 B O M D E F, .j35 B Q E D I L, .j35 B Q E D I M,
  .j35 B Q E F I L, .j35 B Q E F I M, .j35 B Q E L M O, .j35 B Q F D E F, .j35 B Q F D E G, .j35 B Q F D E L, .j35 B Q F D F L, .j35 B Q F D I L
]
private def spB58 : List (OrigSpec) := [
  .j35 B Q F D I M, .j35 B Q F E G L, .j35 B Q F F I L, .j35 B Q F G I L, .j35 B Q F G M O, .j35 B Q F L M O, .j35 B Q G D E F, .j35 B Q G F I L,
  .j35 B Q I D E F, .j35 B Q I D E L, .j35 B Q L D E F, .j35 B Q L D E G, .j35 B Q L D F M, .j35 B Q L D G I, .j35 B Q L D I M, .j35 B Q L D I O,
  .j35 B Q L E J O, .j35 B Q L F I M, .j35 B Q L F J O, .j35 B Q L F M O, .j35 B Q L L M O, .j35 B Q M D E F, .j35 B Q M D E G, .j35 B Q M L M O,
  .j35 B Q O D E F, .j35 B Q O D E G, .j35 B Q O D E L, .j35 B Q O D G I, .j35 B Q O D I M, .j35 B Q O D L M, .j35 B Q O E I K, .j35 B Q O E L M
]
private def spB59 : List (OrigSpec) := [
  .j35 B Q O F I K, .j35 B Q O F L M, .j35 B Q O G I K, .j35 B Q O G L M, .j35 B Q O L M O, .j44 B R M Q F M, .j35 B R Q D E L, .j35 B R Q L M O,
  .j44 B T G L E G, .j44 D I E F F G, .j44 D J E I F G, .j44 D J F G E F, .j44 D K E I F J, .j44 D K F I G J, .j44 D L E F F G, .j44 D L E F F J,
  .j44 D L E F G I, .j44 D L E F J K, .j44 D L E G F I, .j44 D L E G J K, .j35 D L E F G I, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K,
  .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G F I K, .j35 D L G F J K, .j44 D M E F G I, .j44 D M E F G K
]
private def spB60 : List (OrigSpec) := [
  .j44 D M E F J K, .j44 D M E G J K, .j44 D M E I G J, .j44 D M E I J K, .j44 D M E L F G, .j44 D M E L F I, .j44 D M E L F J, .j44 D M E L G I,
  .j44 D M E L G J, .j44 D M E L G K, .j44 D M E L J K, .j44 D M F L G I, .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I E J, .j44 D M G I J K,
  .j44 D M G L E G, .j44 D M G L F I, .j44 D M G L J K, .j44 D M I L F I, .j35 D M E F G I, .j35 D M E F J K, .j35 D M E I J K, .j35 D M F G J K,
  .j35 D M F I J K, .j35 D M L F G I, .j35 D M L F I K, .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O E F J K, .j44 D O E G J K
]
private def spB61 : List (OrigSpec) := [
  .j44 D O E I F J, .j44 D O E I F K, .j44 D O E I G J, .j44 D O E I J K, .j44 D O E L J K, .j44 D O E M F I, .j44 D O E M F J, .j44 D O E M F K,
  .j44 D O E M G I, .j44 D O E M G J, .j44 D O E M G K, .j44 D O E M J K, .j44 D O F I E J, .j44 D O F I G K, .j44 D O F I J K, .j44 D O F M G J,
  .j44 D O F M J K, .j44 D O G I F K, .j44 D O G I J K, .j44 D O G L E J, .j44 D O G M F I, .j44 D O I M G K, .j44 D O J M G K, .j44 D O L M J K,
  .j35 D O E F I M, .j35 D O E F L M, .j35 D O L G J K, .j35 D O L I J K, .j44 D Q E K F J, .j44 D Q E K G J, .j44 D Q E L I K, .j44 D Q E L J K
]
private def spB62 : List (OrigSpec) := [
  .j44 D Q E L J O, .j44 D Q E L L M, .j44 D Q E L M O, .j44 D Q E M G I, .j44 D Q E M I K, .j44 D Q E M I O, .j44 D Q E M J K, .j44 D Q E M J O,
  .j44 D Q E O G I, .j44 D Q E O I K, .j44 D Q F L I K, .j44 D Q F L I M, .j44 D Q F L J O, .j44 D Q F M I K, .j44 D Q F O I K, .j44 D Q G L I O,
  .j44 D Q G L M O, .j44 D Q G O I K, .j44 D Q I K F J, .j44 D Q I K G J, .j44 D Q L M G I, .j35 D Q E F I L, .j35 D Q E F I M, .j35 D Q E G I L,
  .j35 D Q E G I M, .j35 D Q E G I O, .j35 D Q E G K L, .j35 D Q E L M O, .j35 D Q F L M O, .j35 D Q L F I M, .j35 D Q L F I O, .j35 D Q L I J K
]
private def spB63 : List (OrigSpec) := [
  .j44 D R E M G I, .j44 D R E O G I, .j44 D R E Q G I, .j44 D R F Q J K, .j44 D R I K F J, .j44 D R I K G J, .j44 D R I M G K, .j44 D R I O F K,
  .j44 D R J K G J, .j44 D R L O G I, .j44 D R L Q G I, .j35 D S E F L O, .j35 D S E G I O, .j35 D S E G I Q, .j35 D S E I K O, .j35 D S E I K R,
  .j44 E J G I F G, .j44 E L F G I K, .j44 E L F G J K, .j35 E L F F G I, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K,
  .j35 E L G F J K, .j35 E L G I J K, .j44 E M F G J K, .j44 E M F L G I, .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L I K, .j44 E M F L J K
]
private def spB64 : List (OrigSpec) := [
  .j44 E M G I J K, .j44 E M G L F I, .j44 E M G L F K, .j44 E M G L I K, .j44 E M G L J K, .j44 E M I L F I, .j44 E M I L F L, .j44 E M I L G J,
  .j44 E M I L J K, .j44 E M K L F I, .j44 E M K L J K, .j35 E M F G J K, .j35 E M F I J K, .j35 E M L F G I, .j35 E M L F G J, .j35 E M L F G K,
  .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F G J K, .j44 E O F I G J, .j44 E O F I J K,
  .j44 E O F L G I, .j44 E O F L G J, .j44 E O F L J K, .j44 E O F L J M, .j44 E O F M G I, .j44 E O F M G J, .j44 E O F M G K, .j44 E O F M J K
]
private def spB65 : List (OrigSpec) := [
  .j44 E O G I J K, .j44 E O G L F I, .j44 E O G L J K, .j44 E O G L J M, .j44 E O G L L M, .j44 E O G M F I, .j44 E O G M F K, .j44 E O G M J K,
  .j44 E O I L J K, .j44 E O I L L M, .j44 E O I M J K, .j44 E O J L L M, .j44 E O L M J K, .j35 E O F F I M, .j35 E O F F L M, .j35 E O F G I K,
  .j35 E O F G I M, .j35 E O G F I M, .j35 E O L F G J, .j35 E O L F G K, .j35 E O L F I M, .j35 E O L F J K, .j35 E O L F L M, .j35 E O L G I M,
  .j35 E O L I J K, .j35 E O M F L M, .j35 E O M I J K, .j44 E Q F L I K, .j44 E Q F L J K, .j44 E Q F L J M, .j44 E Q F L J O, .j44 E Q F L M O
]
private def spB66 : List (OrigSpec) := [
  .j44 E Q F M G I, .j44 E Q F M G K, .j44 E Q F M I K, .j44 E Q F M I O, .j44 E Q F M J O, .j44 E Q F O G I, .j44 E Q F O G J, .j44 E Q F O G K,
  .j44 E Q F O I K, .j44 E Q F O J K, .j44 E Q F O L M, .j44 E Q G L F I, .j44 E Q G L J K, .j44 E Q G L J O, .j44 E Q G L M O, .j44 E Q G M F I,
  .j44 E Q G M F J, .j44 E Q G M F O, .j44 E Q G M J O, .j44 E Q G O F I, .j44 E Q G O I K, .j44 E Q G O L M, .j44 E Q L M F G, .j44 E Q L M F I,
  .j44 E Q L M G I, .j44 E Q L M G K, .j44 E Q L O F I, .j44 E Q L O G I, .j44 E Q L O G J, .j44 E Q L O G M, .j44 E Q L O I K, .j44 E Q M O G I
]
private def spB67 : List (OrigSpec) := [
  .j35 E Q F F I M, .j35 E Q F G I L, .j35 E Q F G I M, .j35 E Q F G I O, .j35 E Q F G M O, .j35 E Q F I M O, .j35 E Q F J K O, .j35 E Q F J M O,
  .j35 E Q F L M O, .j35 E Q G F I L, .j35 E Q G F I M, .j35 E Q G L M O, .j35 E Q L F G L, .j35 E Q L F I L, .j35 E Q L F I M, .j35 E Q L F I O,
  .j35 E Q L F J O, .j35 E Q L F M O, .j35 E Q L G I L, .j35 E Q L G I M, .j35 E Q L G I O, .j35 E Q L G J O, .j35 E Q L G M O, .j35 E Q L L M O,
  .j35 E Q M G I L, .j35 E Q O F G I, .j35 E Q O F I K, .j35 E Q O F I M, .j35 E Q O F L M, .j35 E Q O G I K, .j35 E Q O G L M, .j35 E Q O L M O
]
private def spB68 : List (OrigSpec) := [
  .j44 E R F I J K, .j44 E R F L I M, .j44 E R F M G I, .j44 E R F O G I, .j44 E R F O I M, .j44 E R F O L M, .j44 E R F Q G I, .j44 E R F Q G J,
  .j44 E R F Q J K, .j44 E R F Q J M, .j44 E R F Q J O, .j44 E R F Q L M, .j44 E R G M F I, .j44 E R G O F I, .j44 E R G Q F I, .j44 E R G Q F J,
  .j44 E R G Q J K, .j44 E R G Q J M, .j44 E R G Q L M, .j44 E R G Q M O, .j44 E R I K G J, .j44 E R I Q J K, .j44 E R L M G I, .j44 E R L O F I,
  .j44 E R L O G I, .j44 E R L Q F I, .j44 E R L Q G I, .j44 E R L Q I M, .j44 E R L Q I O, .j44 E R L Q J K, .j35 E R L F I M, .j35 E R L F I O
]
private def spB69 : List (OrigSpec) := [
  .j35 E R Q F I K, .j35 E R Q F I M, .j35 E R Q G I K, .j35 E R Q G I O, .j35 E R Q G M O, .j35 E R Q L M O, .j44 E S F L M O, .j44 E S F L O Q,
  .j44 E S G L L M, .j35 E S F G I L, .j35 E S F G I O, .j35 E S F G I Q, .j35 E S F I K R, .j35 E S F I M O, .j35 E S F J K O, .j35 E S F L M O,
  .j35 E S F L Q R, .j35 E S F O Q R, .j35 E S G F I L, .j35 E S G I L R, .j35 E S G K Q R, .j35 E S G L M O, .j35 E S G O Q R, .j35 E S L F I L,
  .j35 E S L F I M, .j35 E S L F I O, .j35 E S L F I Q, .j35 E S L F K R, .j35 E S L F M O, .j35 E S L G I L, .j35 E S L G I O, .j35 E S L G I Q
]
private def spB70 : List (OrigSpec) := [
  .j35 E S L G M O, .j35 E S L I K R, .j35 E S L I O R, .j35 E S L J K O, .j35 E S L J K R, .j35 E S L M O Q, .j35 E S L M O R, .j35 E S L M Q R,
  .j35 E S L O Q R, .j35 E S O L M O, .j35 E S O L Q R, .j35 E S O M Q R, .j35 E S Q F I O, .j35 E S Q G I O, .j35 E S Q L M O, .j44 E T F I O R,
  .j35 E T F L M O, .j35 E T F L O S, .j35 E T F L Q S, .j35 E T G I K Q, .j35 E T G L M O, .j35 E T L F I M, .j35 E T L F K O, .j35 E T L F M O,
  .j35 E T L I M O, .j35 E T L J K L, .j35 E T L L M O, .j35 E T L M O Q, .j35 E T L M O S, .j35 E T L M Q S, .j35 E T L Q R S, .j35 E T O L M Q
]
private def spB71 : List (OrigSpec) := [
  .j35 E T O L O S, .j35 E T O M R S, .j35 E T O Q R S, .j35 E T Q L M O, .j35 E T Q O R S, .j35 E T S I K R, .j35 E T S L M O, .j35 E T S O Q R,
  .j44 F K G I I J, .j35 F L G I J K, .j44 F M G L I K, .j44 F M G L J K, .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O G I J K,
  .j44 F O G L I M, .j44 F O G L J K, .j44 F O G M J K, .j44 F O I L I M, .j44 F O I L J K, .j44 F O L M J K, .j35 F O I I J K, .j35 F O L G I K,
  .j35 F O L G I M, .j35 F O L I J K, .j35 F O M I J K, .j44 F Q G L I M, .j44 F Q G L I O, .j44 F Q G L J O, .j44 F Q G M I O, .j44 F Q G M J O
]
private def spB72 : List (OrigSpec) := [
  .j44 F Q G O I K, .j44 F Q G O L M, .j44 F Q L M G I, .j44 F Q L O G I, .j44 F Q L O G J, .j44 F Q L O I K, .j44 F Q L O I M, .j44 F Q M O J K,
  .j44 F Q M O L M, .j35 F Q G I M O, .j35 F Q G L M O, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J O, .j35 F Q L G M O, .j35 F Q L I J K,
  .j35 F Q L I M O, .j35 F Q L J K O, .j35 F Q L L M O, .j35 F Q O G I K, .j35 F Q O G L M, .j35 F Q O L M O, .j44 F R G Q I M, .j44 F R I K G J,
  .j44 F R L O G I, .j44 F R L Q G I, .j44 F R L Q G J, .j44 F R L Q I M, .j44 F R L Q M O, .j44 F R M O J K, .j35 F R G J M O, .j35 F R Q G I L
]
private def spB73 : List (OrigSpec) := [
  .j35 F R Q G I M, .j35 F R Q G M O, .j35 F R Q I J K, .j35 F R Q I M O, .j35 F R Q J M O, .j35 F R Q L M O, .j44 F S G L O Q, .j44 F S L Q J R,
  .j44 F S M O J R, .j35 F S G I L Q, .j35 F S G I M Q, .j35 F S G I O Q, .j35 F S G I Q R, .j35 F S G J M O, .j35 F S G L M O, .j35 F S G L Q R,
  .j35 F S G M O R, .j35 F S G O Q R, .j35 F S L G I L, .j35 F S L G I M, .j35 F S L G I O, .j35 F S L G M O, .j35 F S L G O Q, .j35 F S L I K R,
  .j35 F S L I M O, .j35 F S L I M Q, .j35 F S L I M R, .j35 F S L I O Q, .j35 F S L I O R, .j35 F S L J K O, .j35 F S L K Q R, .j35 F S L L O Q
]
private def spB74 : List (OrigSpec) := [
  .j35 F S L M O Q, .j35 F S L M O R, .j35 F S L M Q R, .j35 F S L O Q R, .j35 F S O L M O, .j35 F S Q I J R, .j35 F S Q I K R, .j35 F S Q I M R,
  .j35 F S Q L M O, .j35 F S Q L M R, .j35 F T G I L Q, .j35 F T G I L S, .j35 F T G I M O, .j35 F T G I M R, .j35 F T G L M O, .j35 F T G L O S,
  .j35 F T G Q R S, .j35 F T L G I L, .j35 F T L I M O, .j35 F T L I M R, .j35 F T L I O R, .j35 F T L I O S, .j35 F T L I R S, .j35 F T L M O Q,
  .j35 F T L M O R, .j35 F T L M O S, .j35 F T L M Q S, .j35 F T L M R S, .j35 F T L O R S, .j35 F T L Q R S, .j35 F T O L M Q, .j35 F T O M R S
]
private def spB75 : List (OrigSpec) := [
  .j35 F T O Q R S, .j35 F T Q I L Q, .j35 F T Q I M O, .j35 F T Q L M O, .j35 F T Q L O S, .j35 F T Q L R S, .j35 F T Q M R S, .j35 F T Q O R S,
  .j35 F T S I M O, .j35 F T S L M O, .j35 F T S L O R, .j35 F T S L Q S, .j35 F T S O Q R, .j44 G O I M J K, .j44 G O K M J K, .j44 G Q I O J K,
  .j44 G Q L O I K, .j44 G Q L O I M, .j44 G Q M O J K, .j35 G Q L L M O, .j35 G Q M L M O, .j44 G R I M J K, .j44 G R J K M O, .j44 G R L Q J K,
  .j44 G R L Q M O, .j44 G R M O J K, .j35 G R L J K O, .j35 G R Q L M O, .j44 G S I O K R, .j44 G S M O I M, .j44 G S M O Q R, .j35 G S L I K R
]
private def spB76 : List (OrigSpec) := [
  .j35 G S L I O Q, .j35 G S L I O R, .j35 G S L J K O, .j35 G S L M O Q, .j35 G S L M O R, .j35 G S L M Q R, .j35 G S L O Q R, .j35 G S O I K R,
  .j35 G S O L M O, .j35 G S Q L M O, .j35 G S Q L M R, .j35 G T L I M O, .j35 G T L I R S, .j35 G T L J K O, .j35 G T L M O Q, .j35 G T L M O S,
  .j35 G T L M Q S, .j35 G T L Q R S, .j35 G T M L M O, .j35 G T O L M Q, .j35 G T O L O S, .j35 G T O M R S, .j35 G T O Q R S, .j35 G T Q L M O,
  .j35 G T Q L Q S, .j35 G T Q O R S, .j35 G T S L M O, .j35 G T S L O R, .j35 G T S O Q R, .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L
]
private def spB77 : List (OrigSpec) := [
  .j35 I O L J K M, .j44 I Q L M J K, .j44 I Q L O J K, .j44 I Q M O J K, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J L M,
  .j35 I Q L J M O, .j35 I Q M J K O, .j35 I Q O J K L, .j44 I R L M J K, .j44 I R L O J K, .j44 I R L O J Q, .j44 I R L O K Q, .j44 I R L Q J K,
  .j44 I R L Q J O, .j44 I R L Q M O, .j44 I R M O J K, .j44 I R M O J Q, .j44 I R M O K Q, .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R O Q J K,
  .j35 I R K J K M, .j35 I R K J K O, .j35 I R L J K M, .j35 I R L J K O, .j35 I R M J K M, .j35 I R M J K O, .j35 I R Q J K L, .j35 I R Q J K M
]
private def spB78 : List (OrigSpec) := [
  .j35 I R Q J K O, .j35 I R Q J M O, .j44 I S L M K R, .j44 I S L O J R, .j44 I S L O K Q, .j44 I S L O K R, .j44 I S L O Q R, .j44 I S L Q J K,
  .j44 I S L Q J R, .j44 I S L Q K R, .j44 I S L Q Q R, .j44 I S L R J K, .j44 I S M O J K, .j44 I S M O J R, .j44 I S M O K Q, .j44 I S M O K R,
  .j44 I S M O O R, .j44 I S M O Q R, .j44 I S M Q J K, .j44 I S M Q J R, .j44 I S M Q K R, .j44 I S M Q Q R, .j44 I S M R J K, .j44 I S O Q J R,
  .j44 I S O Q K R, .j35 I S L J K O, .j35 I S L J K R, .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K Q R
]
private def spB79 : List (OrigSpec) := [
  .j35 I S L O Q R, .j35 I S M J O Q, .j35 I S M J Q R, .j35 I S M K Q R, .j35 I S O J Q R, .j35 I S Q J K R, .j35 I S Q J M R, .j35 I S R J K O,
  .j44 I T L O R S, .j44 I T L Q K R, .j44 I T L Q R S, .j44 I T L S Q R, .j44 I T M O J K, .j44 I T M O K R, .j44 I T M O Q R, .j44 I T M O R S,
  .j44 I T M Q R S, .j44 I T M R R S, .j44 I T O Q K R, .j44 I T O Q R S, .j44 I T O R J K, .j44 I T O R K Q, .j44 I T O R K R, .j44 I T O R K S,
  .j44 I T O R R S, .j44 I T O S K R, .j44 I T O S Q R, .j44 I T Q S K R, .j35 I T L J K L, .j35 I T L J O R, .j35 I T L J O S, .j35 I T L J R S
]
private def spB80 : List (OrigSpec) := [
  .j35 I T L K R S, .j35 I T L Q R S, .j35 I T M J K O, .j35 I T M K R S, .j44 J R O Q M O, .j44 K S L M Q R, .j44 K S L O Q R, .j44 K S L Q Q R,
  .j44 K S M O Q R, .j44 K S M Q Q R, .j44 K S M R Q R, .j44 K S O Q Q R, .j44 K T L Q R S, .j44 K T M O Q R, .j44 K T M O R S, .j44 K T M R R S,
  .j44 K T O Q Q R, .j44 K T O Q R S, .j44 K T O R R S, .j44 K T O S Q R, .j35 K T L Q R S, .j35 L S Q M O Q, .j35 L S Q M O R, .j35 L S Q M Q R,
  .j35 L S Q O Q R, .j44 L T Q S M O, .j44 L T Q S O R, .j44 L T R S O R, .j35 L T O M Q S, .j35 L T O M R S, .j35 L T O Q R S, .j35 L T Q M O Q
]
private def spB81 : List (OrigSpec) := [
  .j35 L T Q M O R, .j35 L T Q M O S, .j35 L T Q M R S, .j35 L T Q O R S, .j35 L T S M O Q, .j35 L T S M O R, .j35 L T S M O S, .j35 L T S M Q R,
  .j35 L T S M Q S, .j35 L T S O Q R, .j35 M S Q O Q R, .j35 M T O Q R S, .j35 O T R Q R S, .j35 O T S Q R S
]

private def origSpecsB : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spB0) (.leaf spB1)) (.node (.leaf spB2) (.node (.leaf spB3) (.leaf spB4)))) (.node (.node (.leaf spB5) (.leaf spB6)) (.node (.leaf spB7) (.node (.leaf spB8) (.leaf spB9))))) (.node (.node (.node (.leaf spB10) (.leaf spB11)) (.node (.leaf spB12) (.node (.leaf spB13) (.leaf spB14)))) (.node (.node (.leaf spB15) (.leaf spB16)) (.node (.leaf spB17) (.node (.leaf spB18) (.leaf spB19)))))) (.node (.node (.node (.node (.leaf spB20) (.leaf spB21)) (.node (.leaf spB22) (.node (.leaf spB23) (.leaf spB24)))) (.node (.node (.leaf spB25) (.leaf spB26)) (.node (.leaf spB27) (.node (.leaf spB28) (.leaf spB29))))) (.node (.node (.node (.leaf spB30) (.leaf spB31)) (.node (.leaf spB32) (.node (.leaf spB33) (.leaf spB34)))) (.node (.node (.leaf spB35) (.node (.leaf spB36) (.leaf spB37))) (.node (.leaf spB38) (.node (.leaf spB39) (.leaf spB40))))))) (.node (.node (.node (.node (.node (.leaf spB41) (.leaf spB42)) (.node (.leaf spB43) (.node (.leaf spB44) (.leaf spB45)))) (.node (.node (.leaf spB46) (.leaf spB47)) (.node (.leaf spB48) (.node (.leaf spB49) (.leaf spB50))))) (.node (.node (.node (.leaf spB51) (.leaf spB52)) (.node (.leaf spB53) (.node (.leaf spB54) (.leaf spB55)))) (.node (.node (.leaf spB56) (.leaf spB57)) (.node (.leaf spB58) (.node (.leaf spB59) (.leaf spB60)))))) (.node (.node (.node (.node (.leaf spB61) (.leaf spB62)) (.node (.leaf spB63) (.node (.leaf spB64) (.leaf spB65)))) (.node (.node (.leaf spB66) (.leaf spB67)) (.node (.leaf spB68) (.node (.leaf spB69) (.leaf spB70))))) (.node (.node (.node (.leaf spB71) (.leaf spB72)) (.node (.leaf spB73) (.node (.leaf spB74) (.leaf spB75)))) (.node (.node (.leaf spB76) (.node (.leaf spB77) (.leaf spB78))) (.node (.leaf spB79) (.node (.leaf spB80) (.leaf spB81)))))))

private def rsB0 : List (List Lit × List Cid) := [
  ([P K Q R,N F I J,P E F L,P E G L,P D E L,P E J K,P R S T],[a0,b3,a8,b2,a3,a1,a6,a2,a5,a9,f R S,l8,l D E,i B L,f1,e2,i S K,l A O,e T D,e B F,b I Q,b L O,b4,b I O,b L M,e I O,e J I,c8,c2,f L I,f O M,c S M,d K A,f A M,f J J,c E T]), ([P A B D,P M O S,N M O Q,P O S T,P D E L],[b2,a1,d S M,e B F,e O R,i S O,g K T,c R R]),
  ([P D E G,P M O S,N M O Q,P O S T,P E G L],[b2,a1,d S M,e S F,f I J,j L S,h B J,d G K]), ([P M O S,N L M Q,N M O Q,P O S T,P R S T,N G M Q],[a0,a8,b2,a3,a1,a6,a2,a5,a9,d S M,d9,g A S,j O A,f I J,f K K,f S E,g B K,g D L,g E S,d O G,c R L,d E K,d2,d G G,d J A,l E S,l E T,h B L,c2,c Q E,i5,h D F,i I J,f R G,l E R,d L B,w0,g4,h M M,h M O,i D D,h2,g0,e1,c F O,h B Q,i4,f8,j6,i B Q,l B A,c L F,j I A,e E D]),
  ([P I L T,P B D F,P M O T,N F M Q,P E G I,N M O Q,N L M Q,N M O S,P F G L,P D J K,N I M Q,P B D G],[b3,a8,b2,a3,a6,a9,d S M,q8,b L O,e L M,f B R,b R B,b I Q,b L M,c I A,d A F,b J G,f A I,a D B,f Q G,f8,j S A,j6,i F T,j B B,e I R,f M T,z4]), ([P G I Q,P B D F,N L M Q,P D J K,P M O T,P F G L,N D L M,N F M Q,P E G I],[b3,a8,a4,i F T,i I J,h Q I,a M E,f E Q,a K O,g S F,z4,f8,f M T,j B B]),
  ([N A B D,N D E G,P M O T,N M O Q,N L M Q,N F M Q,P R S T,N M O S,N I M Q],[a0,b3,a8,b2,a3,a6,a2,a5,a9,c2,d S M,g E F,j O A,l5,j0,f Q S,c J M,n2,w0,g4,d K S,g G T,f D M,h M M,h M O,g0,e1,l F D,l F B,l B A,b M E,j6,d K K,b M D,g S K,g T E,f A D,f E Q,f F T,c S I,i D D,d E K,h2,i I G,c G I,c O B,e I O,g I L,j I B,e G O,d O G,i4]), ([N D E G,P E L T,P M O T,N L M Q,N E M Q,N M O S,N M O Q,N F M Q,P R S T,N I M Q],[a0,b3,a8,b2,a3,a1,a6,a2,a5,a9,l F E,c2,d S M,g E F,j O A,e B F,l5,c B L,j0,c R L,f Q S,b E I,n2,g4,e M B,i R T,d B E,l2,e A E,g J B,z4,c K G,a D G,f M T,h R D,f4,h2,d2,g J A,c I I,f7,f M B,h K E,j S A,d K K]),
  ([N G I Q,P G I M,P E I L,P M O T,P I J Q,P R S T,N M O S,P G K Q,N E G Q,N E G I],[a8,a3,a1,a5,d F S,g B E,j S A,b G T,f M B,f T D,j G O,c8,e6,e Q M]), ([P D E F,P E F G,P M O T,N L M Q],[a0,a1,a4,a9,z8,e Q M,b0,d K S,j G R,u9,d E K,g T L]),
  ([N F G L,P B D F,P E F I,N G M Q,N I Q R,P A E G,P M O T,N M O Q,N L M Q,N F L M],[a5,d K S,b G G,d M L,b I I,d L B,u9,e L Q,g T Q,i G S,c T B]), ([P B D F,N D E F,P D E G,N I Q R,P M O T,P E F I,N L M Q,N E G Q,P R S T,P E F L,P D F G,N G M Q,N M O Q,N J R S,P F J K],[b3,a8,b2,a3,a1,a6,a5,f A T,d S M,m9,c T L,f M T,c I J,l F J,a R S,f A I,g S F,j M A,f E Q,i L S,i I I,c G G,c T B,g I M,x2,e G O]),
  ([P F G L,N B D F,P F J K,P M O T,P D E G,P A D G,P E F L,P A F L],[a0,a1,a4,a2,a9,a R S,b0,e A G,g S D,g0,f D M,h M M]), ([P A B D,P E L T,P M O T,N L M Q,P D E G],[a0,a1,a4,a9,e A L,e B F,b0,c R L,i S E]),
  ([N F G L,N I Q R,N G M Q,P D E G,P B D F,P M O T,N L M Q,P E J K],[a0,b3,a1,a4,a5,a9,d K S,i A B,i T K,e2,b0,l F I,u9,j M B,c8,g T Q,e S I,c T B,i G S]), ([P E L T,P M O T,N L M Q,P R S T,N G M Q,N M O Q,N M O S,N I M Q,N B M Q,N E M Q,N F M Q],[a0,b3,a8,b2,a3,a1,a6,a2,a9,l F F,c1,d S M,g E F,d I B,j O A,m9,h I G,l F M,e R T,j0,d F G,d F I,d F M,c J M,d G E,d I L,w0,g G T,l F G,f D M,g D E,h M M,g0,l F O,f T L,d G G,e S F,g S T,j L M,f F T,j R Q,d E K,d2,j B B,f8,e6,z8,c8,l F K])
]
private def rsB1 : List (List Lit × List Cid) := [
  ([N D E F,P F G L,N L M Q,P R S T,N G M Q,N M O Q,P M O T,N B M Q,N M O S,N E L T,N F M Q],[a0,a8,b2,a3,a1,a4,a2,a5,a9,c B B,c O Q,d S M,d S R,g E F,j O A,l1,i S I,i S L,e Q B,j0,i S J,b J O,j A L,a T G,a T I,c L R,w0,g4,d O G,j S A,c J A,c8,a E T,u7,h2,i I I,f D M,c G G,c O I,c O B,c T B,j E J,i B Q,a M O,d K K,h S E,i I J,c I A,c2,g Q J,l F L,l F K]), ([P D E G,P F G I,N L M Q,P E I L,P M O T,P I J Q,P R S T,N M O S,N I M Q,P E G L,N B M Q],[a0,b2,a3,a1,a6,a2,c1,d S Q,g S T,h I G,m9,g E F,e R T,f F T,d F M,j0,j B B,d G E,l F G]),
  ([P F G L,N L M Q,P M O T,N M O Q,N F M Q,P R S T,N M O S,N I M Q,N B M Q,N G M Q,N E L T],[a0,a8,b2,a3,a1,a2,a9,l F R,d S M,g E F,d I B,j O A,z8,f T L,i S L,j0,e6,d G G,c R L,q3,b T E,b T D,d G S,l F S,l F E,d T S,g J M,d E K,e M S]), ([P M Q R,N I M Q,N M O Q,P R S T,P O S T],[a0,b3,a8,b2,a3,a7,a1,a2,a5,a9,d S M,f I R,f S M,g B T,g D T,g F J,l E M,b7,e2,d I B,d M G,j O A,l F A,c B L,j0,l F Q,b T E,d I L,w0,b E J,l F T,b T D,m5,c R L,u7,b F M,b G F,d K S,d O A,a K E,d K F,d K R,b B D,e O J,v9,b B L,c Q E,g K F,l F G,g0,g D E,l F O]),
  ([N D E F,P E G L,N D F J,N E L O,N L O Q,N B L M,N I Q R,N E L M,P G I M,N F G J,N F I J],[a8,a1,a5,c O B,c8,i B Q,i I L,d K K,c T B,i I M,x2,c2,g0,e A G]), ([P M Q S,N I M R,N K M R,N M O Q,P R S T,P O S T],[a0,a3,a7,a1,a2,a5,a9,c E S,b7,c E R,d8,g B A,g F K,l G A,o7,b S D,b T T,d I K,d O L,d R F,n2,d I L,w0,g4,e O S,f I K,f K L,f S G,g B M,g D M,l D O,h B K,h M M,l6,q3,g1,h2,d2,i B E,e T K,h7,l G B,e I O,g L L,j I L,o9]),
  ([P E G L,P G I Q,N L O Q,P D E F,P E J K,N B O Q,P L M Q,P F J K,P D E G,N E O Q],[a8,a1,a2,f J D,g S T,l7,h J A,z8,g1,e6,y0,j B D]), ([P G L M,P D E F,P L M Q,N G O Q,P E J K,N F O Q,N B O Q,P M R S,P R S T],[b3,a1,j D E,h J D,g D O,i A B,g T L,e Q I,d E L,j B A]),
  ([P G I Q,N E F M,P F G I,P R S T,N B O Q,N F O Q,P E G I,N D G J,P M R S,P L M Q,P F L M,P D E F,P A D E],[a1,a6,a5,i G F,h J A,h I J,g B B,e A A,e I S,e1,j I R,j I S,g T E,i L B,d A G,c9,i J B,j T T]), ([P F L M,P D E F,P L M Q,N I Q R,P F G I,P R S T,P M R S,P G J K,P E G L,N M O Q],[a0,b3,a8,a3,a7,a1,a6,a2,f J A,g B O,c B E,j B J,v8,b7,i A F,m0,f B A,d8,h K L,e Q D,f I S,g D A,g Q R,h J A,g S T,c G I,c2,l G G,j6,g T E,e1,e A A,g J M,i G L,c R M]),
  ([P D E F,N M Q S,P G J K,P E J K,P R S T,P M R S,N M O Q,P F J K],[a0,b3,a8,b2,a3,a7,a1,a6,a2,a5,c D S,f I T,d S S,v8,b7,g B B,f A T,d8,b S D,e Q D,f I S,g D A,g E A,g F K,l G F,i B E,l7,z8,e6,l G I,g1,h2,d T S,y0,a M R,a R O,j B D,j B G,e1,j6,d F S,d O L,m9,i4,c G I,g Q L,g I L]), ([P F G I,P D F L,N F G J,P G J K,N B O Q,P L M Q,N A O Q,N I Q R,P E F G,P G I M,N E O Q],[b3,a1,a6,i B Q,i K K,e T F,g Q Q,h I S,j6,h K E,h K J,g S K,f7,e1,g J A]),
  ([P D G I,P A B D,P R S T,N F G I,P L M Q,P G I M,P M R S,N I M Q,P G I Q,N M O Q],[a0,a8,a3,a7,a1,a2,a5,a M M,e D G,b7,a E R,d8,c L I,f S O,g F K,i I S,i7,i I M,e B G,e B M,e B A,i T A,h L F,h S T,i S S,d K L,j T T]), ([P E L M,P A B D,P L M Q,P D J K,N E O Q,P B D G,N A O Q,N G O Q,P M R S,P R S T],[b3,a1,g Q Q,i I F,f S I,g J B,e A I,d B F,h K D,i K R]),
  ([P A B D,P E J K,N D E F,N I Q R,P G I M,N F G J,P L M Q,P F J K,P D J K,P A J K,P M R S,P R S T,N F G I,N M O Q],[a0,a8,a3,a7,a1,a2,a5,d K K,b F I,a B A,e A Q,b7,c8,d8,e Q D,f S O,g E A,g F K,i K M,l G L,c K G,l G M,g K R,l6,u7,a B I,e B A,g K F,a K E,g Q L,g Q S,l G B,u4]), ([N E G L,P E F I,N I M Q,P R S T,P M R S,P L M Q,N G O Q,N I Q R,P B D F,N B O Q,P D J K,P E J K,N L O Q],[a0,b3,a8,a3,a7,a1,a6,a2,c A T,d G J,h K D,g F J,d L K,o7,l5,f K F,i B E,b M T,c L I,b T T,h J D,e S G,w0,g T Q,g T S,i A J,c T B,c F M,i I D,e E Q,j M D,j M F,j T T,i L O,c T D])
]
private def rsB2 : List (List Lit × List Cid) := [
  ([P D E G,P D E L,P R S T,N D E F,N D F J,N L O Q,P E G L,N I Q R,N E L M,P G I M,N F G J,N F I J,P B D F,N A O Q,P L M Q,N G Q R,P A D E,N B O Q],[a7,a5,c8,g I M,g Q M,g Q L,i L R,x2,l G B,c T D,e J R,j T J]), ([P M R S,N M O Q,P R S T,N K M R,P O S T],[a0,b3,a8,a3,a7,a2,a5,a9,b7,g B B,b T L,d8,l G D,e Q D,f I S,f S O,g E A,g F K,c D S,d R G,l B K,o7,b S D,c J M,n2,d I L,w0,g4,l G J,z4,i K O,h L Q,h2,d2,c O B,c8,i K M,d O L,l G K,f8,d K K,l G O,g G T,h I Q,h M M,h M O,g0,e1,l G Q,h I M,i K R,l7,f A I,g S F,j M A,h I S,l6,u7,c G G,l G R,c2,i I M,e J R,j T J,l D Q,c9,i M G]),
  ([P D E L,P G I R,P R S T,P E G I,P E L O,N B O Q],[a3,a1,e T K,h I L,l D R,i M L]), ([N D E F,P E G I,N E O Q,P D G L,N A O Q,P F G L,N B O Q,P D J K,P R S T,P F J K,N L O Q,P G J K,N M R S],[a0,b3,a8,a3,a1,a2,a5,a9,z4,c D T,c E A,d R G,i K O,h L Q,h2,d2,c O B,c8,i K M,b S F,d O L,j S F,b S G,l G K,f8,d K K,d K L,i I M,l G T,h K G,l6,g Q Q,h I S,g S F,g0,g J B,g Q K,c K G,i7,h T B,e B M,i T B]),
  ([P E L M,P D E F,P R S T,N F O Q,P L M Q,P L M R,N E F Q],[a3,a1,i G L,i L M,e R I,q5]), ([P E L O,P D E F,N A O Q,N M R S,P A D E,N B O Q,P E J K,P D J K,P R S T,N D G J,P E G I,P D E L],[a3,a7,a1,a6,a2,a5,a9,a B T,e J R,l G T,c D T,e B A,j T J,l D R,d R G,e1,c9,g T E,h J A,h L Q,g1,g Q O,g I L,j D M,g Q L,q4,i4]),
  ([P G I M,P B D G,P A D E,P E J K,N A O Q,N B O Q,P D E F,N G I Q,N M R S,N G M Q],[a3,a6,a9,b L T,c D T,d R G,j S F,j6,d F S,g T E,i4,h J A,g Q L,i A M,g I L]), ([P B D G,P D E F,N B O Q,P E J K,N L O Q,P D J K,P A D E,N A O Q,N G I Q,N M R S,N G M Q],[a3,a6,a2,a5,a9,l I E,c D T,h L S,d O M,d R G,g T E,j B G,h J A,e I K,g1]),
  ([N D E G,P D G L,P E J K,N B O Q,N L O Q,P D J K,N M R S,P R S T,P G J K,N F O Q,N E O Q,N A O Q,P F G L,P F J K],[b3,a8,b2,a3,a1,a2,a9,c2,d S T,c D T,m5,h L A,l I A,d R G,h I J,l I B,l6,i D D,a K S,c G I,l I D,i I M,i I Q,l I F,e1,d T S,g J M,g1,g Q R]), ([P E G L,N L O Q,P R S T,N A O Q,N B O Q,P E J K,P F J K,N E O Q,P G J K,P D J K,N M R S,N F O Q],[a0,a3,a1,a4,a6,a2,a9,c D T,b0,d R G,i K R,h M B,l7,l I G,a L B,e A G,m9,e S A,e S F,g S D,g S T,y9,i A T,j M A,h I Q,h J A,u7,j K A,h M M,h2,d2,j S F,g0,d F S,l G E,c G G,l G R]),
  ([P D E L,N I R S,N B G L,N D F J,P E F I,N L Q R,N A G L,N B O Q],[a1,a5,a9,g K F,h I L,e2,g0,i M K,g T Q,c T D]), ([P E L M,P D E G,P R S T,P L M R,N E G Q,N G O Q,P L M Q],[a3,a1,i M B,i I F,j M G,e S K]),
  ([N M O Q,N K M R,P R S T,P O S T],[a0,b3,a3,a7,a1,a2,a9,l G S,b7,c D T,d R I,l B L,d8,d R G,e Q D,f I S,f S O,g D A,g E A,g F K,d I D,o7,n2,d I L,w0,g4,m5,l I I,h K D,i A J,i A K,i B E,h I K,a K E,b O D,g Q S,h J D,j D E,l I K,g D R,g T M,i A B,i T K,l6,h7,h L D,h I L,i M M,b S I,b S G,l I J,c8,e I D,g K I,j B A,g1]), ([P J M O,P L O R,P R S T,P F G I,P M O Q,P O R T],[a0,a6,a2,d9,g E D,g E R,j O J,d T E,f S R,l E D]),
  ([N E J K,N F G T,P O R T,N I M O,N M R S,N D E J],[a0,a5,c R D,c R E,j S G,j T O,j G Q,c D R]), ([P E J K,N F L Q,P M O Q,P D E F,N G L M,N E G M],[a0,b2,a1,a4,a2,a5,a9,i E I,f1,e2,j B R,b I B,i A L,e Q S,z8,a S T,l7])
]
private def rsB3 : List (List Lit × List Cid) := [
  ([N E J K,N D E G,P D E F,P O R T,N B F I,P M O Q,N M R S,P R S T,N B M Q,N E L Q,N K R S],[a0,a8,a3,a7,a1,a4,a6,a5,a9,a J L,d I O,c2,c A O,c D T,h I F,f8,j O O,i K B,d I M,c E A,d R G,l I M,h8,t3,g B S,i J B,b J S,j B S,j B T,q4,z2,d O K,j J Q,m2,c R G,c D R,c Q A,j I D,e I O,i A O,i F Q,d Q G]), ([P F L M,P E J K,P M O Q,N D F M,N M R S,P D E L,P R S T,N E F Q,N B O Q,P O S T],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a9,a Q B,h I L,f R Q,i E J,f R M,b0,x5,b T Q,e M O,f F Q,g B K,j B L,j D B,i A G,c A B,g J M,g T A,a S D,g B S,h7,i A B,i M Q,f T J,v1,c4,i B E,h L D,h K L,g K B,i J F,e1,c2,b S B,g T E,i M L,b S G,c9]),
  ([P E J K,N M R S,P R S T,P D E F,P O R T,P D E L,N B O Q,P O S T],[a0,a8,a3,a7,a1,a4,a2,a5,a9,c D T,v8,h I J,f R O,f R Q,b7,b0,c E A,d R G,b T M,b T Q,l I L,c A B,a J J,h J E,a J F,a J K,x1,h F F,o9,d F D,i D S,h G O,b J E,h J F,l I S,g1,q1,d T S,j1,g T L,j B T,j I G,j I J,f G K,c O A,d O I,g9,l I Q,j I O,c4,h A T,z0,c2,e1,i L D,h B D,c9]), ([N I M O,N B I M,P D E F,P O R T,N E G I,N E J K,N M R S,N D E J],[a8,c M Q,d F L,c M R,m2,l I O,c D R,e I G,f T F,e6]),
  ([N M R S,P D E L,P O R T,P D E F,P R S T,N B O Q,P O S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,l I T,c D T,h I L,g E J,g E K,b7,b0,c E A,d R G,b T M,b T Q,l I L,c A B,a J J,h J E,d I O,a J F,a J K,x1,j O O,t3,o9,a J B,b J D,h I A,a I F,a J D,g B E,l I R,m9,d F S,a I K,a I L,g R L,l J A,g A R,j B K,j B T,c O A,a G S,g B S,l E D,c L T,h8,f S R]), ([P I M O,N I M R,P M O Q,N B L Q,P B D F,N B F Q,N E F Q],[a8,a1,a6,a5,i J F,j B K,j B T,c Q R,a G S,a I E,c L T,g T A,f T A,b A M,d F O,l5]),
  ([P F L Q,P E J L,N E J K,N I L Q,N B F Q,P R S T],[a0,a3,a1,a I E,g B S,g T B,h8,y7]), ([N E F L,N F L M,N M Q R,P E G J,N F L Q,P E J M],[i A O,i F Q,d Q G]),
  ([P E G I,N E J K,P D E F,N I M O,P R S T,N E L Q,N B O Q,N O Q S,P O R T,N J M R,N B F I,P J K Q,P L M Q,N B F Q],[a0,a8,a3,a1,a4,a6,a2,a9,d R S,g F J,g R D,g R E,h F M,g3,l5,b K Q,i K B,b0,a J J,b Q J,b B A,j O F,h G F,l J E,d J L,b J S,j B S,h B M,z2,a L T,m2,y7,c R G,g9,t3,g F I,a J B,i J B,a J D,j J Q,h E E,c Q A,c S D,l J F,i R S,d T S,e I O,c F J,b I O,h E F,l A Q,d D I]), ([N F L Q,P I M Q,P D E F,P R S T,P J K R,P G I M,P F I Q],[a0,a8,a3,a1,a5,j B M,b I L,e6,h8,z8,g D R,j A M]),
  ([N E J K,N I M R,P R S T,P O S T,P D E F,N E L Q,N B O Q,P O R T,N J M R],[a0,a8,a3,a1,a4,a6,a2,a5,a9,d M T,c E S,v8,h I J,g E J,j Q O,e2,b0,b Q G,c E R,l I L,a J J,j8,j4,g F G,h J E,a J F,g F J,c A E,x1,x2,b S D,d I L,o9,c T B,a I F,a I D,a I G,l J D,l J G,c2,d F L,d F S,h A T,d G O,a I S,a I L,g R L,m2,y7,c R F,g9,t3,l D T,l J I,l J E,f S R,j G L,e6,e I G]), ([P F L Q,N E L Q,P R S T,P E J K,P M O Q,N D F M,P D E L,N E F Q,N I M R,P O R T,N I L Q,N B F Q,P B E F,N B L Q],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a9,q1,a I E,g B S,g F L,a E L,i E J,i J G,b0,i A G,g1,i D L,i M Q,v5,h F R,l J D,g T A,e M O,g B G,g B J,j B L,b E K,h7,g J M,l D A,y5,d S A,a G S,c4,g B R,g S A,h K L,f T J,e1,i B E,g T E,g K B,l3,c2,i J D,i M J,l A D,c9]),
  ([P D E L,N B O Q,P D E F,P O R T,P O S T,P R S T],[a0,a8,a3,a1,a4,a2,a5,a9,l J B,v8,h I J,h I L,d9,i9,b0,g B B,g E G,a E M,g E T,y9,l G S,l J J,q3,a J J,j8,h J E,i D I,i J G,a J F,g F J,x1,b S D,o9,i D S,a I F,h G O,h I D,l J D,i E L,h B A,h7,c Q T,b D G,l J K,b J R,g1,d T S,e I O,g K I,j I E,j I I,j I J,j I M,e O F,l D A,d O I,g9,l I Q,c4,h A T,z0,c2,e1,i L B,h B D,l3,c9,i J D,l A D]), ([N F L Q,N B O Q,P R S T,P D E F,P O R T,P J K Q,N E F L,P M O Q],[a0,a3,a1,a4,a5,a9,x0,a T R,i F O,a J J,i F S,b Q B,j B S,c E S,g F L,g3,j B T,b0,j O A,g E K,l J L,a T O,a J K,g F B,c E R,b Q J,h I I,i J J,g F J,h Q S,h F F,g F G,x1,a M G,d F E,o9,c R S,a I I,b J A,g F I,a I D,c A I,z2,v1,c R G,t3,i F Q,l J I,b T I,d F L,l J G]),
  ([P J K R,N I M O,P O R T,N L Q R,P D E F],[a0,a8,a1,a4,a6,a5,a9,h8,g9,e2,b0,l D T,f S R,j G L,e6,e Q M]), ([N I M O,N B E L,P R S T,N E L M,N K O S,N D J K,P O R T,N L Q R,P D E F],[a0,a4,c L Q,l J O,g3,c L A,v1,b Q J,h A E,c A I,q6,g F I])
]
private def rsB4 : List (List Lit × List Cid) := [
  ([N B O Q,P D E F,P O R T,N E L M,P R S T,P O S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,l J L,v8,h I J,g E J,g E K,b7,j5,a M G,c R L,l6,b T M,b T Q,a K M,g F J,l I L,b T T,c S A,c T Q,a J J,n2,a G O,a I F,a J F,a J K,l J M,g B S,c R Q,a G M,h A J,l J Q,g A R,j B K,l J D,c O A,a G S,g B B,c L T,c A B,c M S,j O O,h8,l E D,f S R]), ([N L Q R,P J K R,P D E F,P M O Q,P O R T,P R S T],[a0,a8,a7,a1,a6,a2,a5,l J O,h8,j O O,g E D,g A R,j B K,d T E,e Q J,l E D,e6,f S R]),
  ([P J K R,P D E F,P O R T,P R S T,P M O Q],[a0,a3,a1,a4,a6,a2,a5,a9,l J S,g3,d9,i9,b0,f I Q,g B S,g D D,j8,j B T,j D B,j O J,g F J,g9,d2,t3,g F I,b J D,h I A,l J I,z2,b L R,d F L,d K E,j J Q,c R G,d O R,m9,c Q A,l J F,j1,j I A,j I E,l A Q,i D G,d Q J]), ([P M O R,N F L M,P O R T,P D E F,N J K R,N K O S,P R S T],[a0,a1,a4,a2,a9,b0,f I I,g F I,x1,c A I,d I O,g1,i D S,j1,j I J]),
  ([N B L Q,P F G I,P R S T,N F L Q,N I O R,P G I M,N A B D,N D L M,N J K R,P M O Q,N F L T,N M O R,P D E F],[a0,a8,a7,a1,a4,a2,b F T,j B M,f T A,c D I,d D L,v8,h G L,j B R,j O K,d S A,v5,h I E,d G L,j I O,a J I,x1,h B J,h E R,d E T,c2,f B J,h I D,j I I,i L D,l D A,c4,z0,e1,h B D,l3,c9,i J D,l A D]), ([N B L M,P B D G,P F G I,N F L Q,P M O Q,N F L T,N G I R,N I O R,N M O R,P R S T,P G I M,P D E F],[a1,i4,x1,l3,c9,d E T,j B O,j I I,l A D]),
  ([P G J K,P F G I,P R S T,N G I R,N I O R,P D E F,P E F L,P M O Q,N F L Q,N M O R,P G I M,N E L M],[a1,a6,a2,j5,d J Q,v8,d T S,e Q T,j1,g S B,i D D,x5,f A D,h2,f D K,c G O,h M O,a D F,e1,a D E,l K D,e G K,f I F,a B L,g I L,c F T,c G I,m9,d F R,d F T,t0,l A D]), ([P E F L,N M O R,P D E F,P M O Q,P R S T,N J K R,N I O R,N F L Q,P G I M,N E L M],[a0,a8,a3,a1,a4,a2,a5,d J Q,d T S,j1,g S B,g T L,q3,i9,f D K,f G K,a S E,d E G,l7,j D A,z8,e6,l K B,f I Q,j D K,l K E,c4,l D A,f I F,j I I,x1,d E T]),
  ([N F L Q,N I M O,P D E F,P M O Q,N E L M,P R S T,P O R T,N K O S],[a0,a3,a1,a4,a2,a9,l J T,g3,b0,b Q J,j D B,l K A,b R S,d J B,d O I,y5,l K F,a T G,d E Q,g1,d E T,f I Q,y7,h I D,h B B]), ([N K R S,N G L M,P M O Q,N E L M,N A B E,N D F L,N J K R],[a0,a8,a1,a4,a6,a2,a9,v1,d I O,c4,b0,h L Q,i B E,i D D,f F Q,c F O,g S T,g T G,c2]),
  ([P K R S,P B E I,P E I L,N I M O,N M O S,N O Q T,P R S T],[a0,a1,a4,w4,l D A,g3,g2,b O S,e S R,f E K,z3]), ([P B L M,P E I L,P M O Q,N E L M,N J K R,P D E F,N I M O,P R S T,N E F L,P O R S,P O S T],[a0,b3,a3,a7,a1,a4,a2,a9,a G J,i A G,g F L,v8,b0,a G K,v5,a J E,e G K,f I F,f I J,f I O,a B J,d E O,c F R,f B D,l K J,v1,d I O,l K I,h L Q,f T J,j B L,i A B,e Q J]),
  ([N K R S,P A D E,P D E F,P E G I,P F L M,P R S T,N I M O,N I O R,N L O R,N D F L,N E L M,P M O Q,N G L M,N J K R],[a0,b3,a3,a7,a1,a4,a6,a2,a9,e I J,c M S,v1,c4,l K I,g F L,b0,g R R,h A J,l6,h K L,v5,e M O,f F Q,g B G,e F B,g J M,i M J,e1,g T E,l3,c9,j T S,l A D,j J D,i J D,e E F]), ([N M O R,N I M O,P R S T,P D E F,N E L M,P M O Q,N J K R,N E F L,P O S T],[a0,b3,a8,a1,a4,a2,b R S,d I I,d S A,d J Q,a T G,i A G,v8,g E D,y5,b D D,d E T,b B T,l K K,f B J,h B K,h B L,h7,y7,g1,i D L,a Q B,e M O,g B G,j B L,g B R,e I E,i A B,f T J,i B E,g K B,c2,l K L,l B R,l D A,j J D,i J G,e J A]),
  ([P M O R,P D E F,P O R T,N J K R,N K O S,P R S T],[a0,a4,a9,l K A,b0,g B J]), ([N I M O,P D E F,P R S T,N E L M,P O S T,P O R T],[a0,a3,a1,a4,l J R,g E K,f I S,d R R,l J T,l K G,l K O,e R B,l K M])
]
private def rsB5 : List (List Lit × List Cid) := [
  ([N F L M,N J K R,N B F I,N E F L],[a0,a1,a2,g1,d2,y7,z2]), ([P K R S,P A D E,P D E F,P E J K,P I M O,N O Q T,P R S T],[a0,a7,a4,a2,a5,l D A,b7,i J G,l B R,e J A,j J B]),
  ([P D E F,N E L M,P R S T,P O S T,P O R T],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,a9,l J R,l K Q,v8,g3,q3,b7,b0,f I S,b I T,g A R,b Q I,d8,b I S,d T E,n5,g A O,j B K,j B T,l J T,f B J,e Q J,e R B,e6,l K R,f T A,a Q B,b J M,e M O,f F Q,g B R,d I E,d I T,g T A,g T B,h7,y7,l K S,v1,c4,l6,h L S,h K L,g J M,g T E,e1]), ([P F L M,N J K R,P R S T,N D E F,N E L M,P M O Q],[a0,a4,a2,a5,a9,a T I,b0,a S Q,h K T,g B G,c8,v1,g A E,l D A]),
  ([N O Q T,P K R S,N E L M,P E I L,P M O Q,P R S T,P O S T,P E F I],[a0,a8,b2,a1,a4,a6,a2,a5,a9,l D A,g3,g E K,g E D,q3,f1,f L S,e2,b0,g2,b O S,b T Q,l B R,u1,f L O,i J K,i J Q,f L J,c A B,t2,l B O,y3,l E B,w4,l K J,c R M,t6,c F R,e B B,f A K,c E T,f J G,d K B,f O L,c L I,e E J,e E R,d G I,j M I]), ([P B E G,P A B E,P M O Q,P O Q T,P E J K,P E G L],[a0,a8,a1,a4,a6,a9,e E K,g I K,e E I,b0,j L R,c2,e G K,i E I,h B J]),
  ([N F G I,P E G I,P K R S,P O Q T,N O Q S,N G I K,N I O R],[d K B,d K I,j S J,f Q J]), ([P I K R,N D F G,N B L M,N I O R,P D E L,P E F I,N E L Q,N O Q S,P K R S,P R S T],[a1,a5,a9,j S J,l A T,l B D,e2,i J S,i S F,c S T,e B F,f A M,c E T]),
  ([P A B E,N M O R,P M O Q,P O Q T,N I O R,P E F I,P K R S,P R S T,N E L M,N J K R,N F L M],[a0,b3,a8,a3,a1,a2,a5,d J Q,f L E,c E S,d9,a S Q,f L S,e O O,f I F,f K I,g D J,l D S,b G R,c E R,h3,g E O,d O I,g L T,u4,a T B,g F G,i B T,d Q F,g L I,c L M,l L D,c L I,i D B,l L E,h M K,i B Q,c I G,h2,c M K,d A O,h A G,h L J,e F F,l L F,t6,x2,c E T,e B F,g K T,i S M,c R S]), ([P K R S,P E F I,P M O Q,P R S T,N E L M,N J K R,N F L M,P E I L,P O S T],[a0,a3,a1,a4,a2,a5,a9,l L B,c E S,g E K,d9,b S R,q3,a S Q,b0,c E R,c A I,h3,l B S,l1,f I F,g F G,g F I,f M F,h B K,y5,c Q S,l L G,c F R,i3,h D I,j S J,z3]),
  ([P O Q T,P D E L,P M O Q,N F I J,P D F G,P F J K,P G I O,P B J K,P E J K,N E F J,P E F I],[a0,b3,a8,a3,a1,a4,a2,a5,a9,m5,b0,a K E,e O O,f I F,g D J,j4,h D E,u4,c F M,l L D,c L I,h A D,f Q J,f R D,d L M,j A B,g L Q,h B Q,c7,g0,e B F,g K T,i S M,h O F]), ([P A B D,P G I R,P R S T,P F I O,P E G I,P M O Q,P E G M,N F I J,P D E L,P D F G,P F G L],[a0,a8,a3,a1,a4,a9,e B S,e B B,e B F,b0,c J T,i K G,i M L,i S R,j8,h Q E,e Q A,a E K,g Q I,g L B,h T B,c K G]),
  ([N I O Q,P E G M,P D E L,P M O Q,P R S T,P O R T,P F J K,N B L M,N D F J,P E G I,N F I J,P F G L,N F G I,N O Q T],[a8,a7,a1,a4,a2,a5,b R J,a R L,d L O,l A D,f8,d R L,a F B,h B O,b R L,h D E,d K L,e T I,a F A,u7,l L K,i M J,c F M,g0,h B Q,j A B,f R F,i K G,d S A,e F F,l E D]), ([N B E G,N B L M,P E F I,P R S T,N D F J,P O R T,P D E L,P M O Q,P F J K,N F I J,N F G I,N O Q T,P B J K,P B E L],[a8,a7,a1,a4,a2,a5,c E I,a G E,c L I,f8,d R L,h B O,h E G,i T S,h A D,f L S,h D E,e T I,u7,f G K,f Q L,c F M,l7,b S J,l L L,d K K,i K E,e B B,e F F,g0,l D T,f A F,x2,d S A,t2,l E D,j T L,i M I,c T D]),
  ([N L Q T,P F I O,P B E G,P A B E,P E F I,P E J K,P G M O,N O Q T,P R S T,N I M O,N D F I,N E L O,P O R T],[a0,a7,a4,a9,n8,d R T,x0,b I K,b0,b L R,b O K,f M K,l D T,b L S,b R T,d S A,l E D,i M I,c T D,b S G,j T L,j T S,l E B,t2,i J K,e E J,e E R,d G I,j M I]), ([N D F I,P B E G,P R S T,P A B E,P E F I,N O Q T,P D E L,P E J K,P G M O,N I M O,N E L O,P O R T,P D J K,N I Q R],[a3,a1,a4,a2,e E L,c T B,a F B,h O R,h L A,a F A,l L O,a B J,e F F,i J S,l A D,c T D,i M K,e G R,g D R,h G M,i G M,i L R,e E K,j M A])
]
private def rsB6 : List (List Lit × List Cid) := [
  ([P A B E,P E J K,P M O Q,P D E L,N D F J,P R S T,P E F I,N O Q T,P O R T,P D J K,P G I M,P F J K,N F I J,N F G I,P B J K,P B E L],[a0,a8,a3,a7,a1,a4,a6,a5,a9,a B J,d R L,f L S,b0,e F B,z6,e G K,g F J,l L M,a B G,e E I,c2,h B J,d G O,i E I,b L S,e G I,g D E,l L Q,h B G,g0,e A G,g K F,u4,e O F]), ([N J K R,N E L M,P O R T,P R S T,P O S T],[a0,b3,a8,a1,a4,a2,a5,a9,l K T,b S R,e2,b0,l I L,j8,l L A,c B A,c O K,d2,a S L,c8,a S Q,f L S,l L I,c M S,v1,d I O,d L T,c4,h A J,l6,m5,u7,i D D,h2,j J Q,e T I,a K E,c G G,c O B,i B Q,f8,i T S,l L J,l L R,c F M,c F O,f E B,g T S,h D E,f G K,a J E,e G K,f I I,u4,d M S,g I M,f I O,c2,f E G,i M J,l A D,d K L]),
  ([P F I J,P L O R,P R S T,P O R T],[a0,a4,a2,a9,j A K,g A D,d2,b0,g B R,g B J,d T E]), ([N E L M,P O R T,P R S T,P O S T],[a0,a3,a7,a4,a2,a5,a9,l K T,l L S,g E J,b7,e2,b0,j O O,b T M,l L T,l I L,c8,j8,f L S,g F J,g9,t3,l D T,i J R,f L O,f S L,h8]),
  ([P B E G,P L Q T,P E G T,P A B E,P E G Q,N B E L],[e E R,a G D,b O I,w3]), ([P I M Q,P E Q T,N D F J,N F I J,N B E L,P F G L,P G I M,P E F G],[a8,a1,a5,f K T,f8,g S F,g0,c J T,e B Q,h S G]),
  ([N B D F,P L Q T,N O Q T,P R S T,N L Q R,P B J K,P F J K,P M O Q,N D E M,P G I M,N A E L,P D G L,P E Q T,N F G J],[a0,a8,a1,a4,a2,a9,f7,h M F,b0,h M E,g0,i T S,e B Q,g J B,h S M,c K G,g T T,h S K,e D S,l A D,h T L,d K L]), ([P L Q T,P G I M,P R S T,N I O R,N B E L,N A E L,P M O Q,N D E M,N O Q T,P E G Q,N D E L,N J K R,P E L Q,P E F I],[a0,b3,a8,a3,a4,a6,a2,a5,a9,b E R,f S L,e2,b0,b E Q,a S M,f L O,g J K,b B M,f M Q,g2,l D A,c J O,c M S,v1,d L T,c4,g I D,h L Q,h K J,h2,l M B,c I G,g R T,f Q O,h M B,l7,l M E,f B G,g J A,g S F,e1,f8,g S K,j D K,l3,c9,f L A,l A D]),
  ([N I O Q,N A B D,N L O R,P F G I,N B E L,P L O Q,P B D F,N D E L,N F L M,N L Q T,P R S T,N O Q T],[a0,b3,a7,a6,a2,l A D,j O L,d L L,j O O,d2,l B O,g S G,v1,c4,c7,h L Q,h K J,e K J,e1,j D J,g S K,c9]), ([P K R S,N D F I,P E F I,N O Q T,P R S T,N M O S,N I M O],[a0,a4,l D A,w4,g3,t6,b O S,f L J]),
  ([N A B D,P F G I,N B E L,N I O R,N D E L,N F L M,P E F I,N O Q T,P R S T,N M O S,N I M O,N L O R,P L O Q,N L Q T,N D F G],[a0,b3,a7,a6,a2,c E T,d L L,j O O,l M G,g S G,c S T,l M I,e L E,c4,h K J,h2,e1,c I G,g S K,f L A,l3]), ([P F G I,N F L M,N O Q T,P R S T,P E L M,N A E L,N B E L,N I O R,P E F I,N M O S,N I M O,N L O R,P L O Q,N L Q T,N D E M,P G I M],[a0,b3,a7,a1,a2,d M O,a M F,h M E,b O O,g E B,d B L,j O O,b7,l M J,d Q O,a Q T,g J E,c L A,h L Q,g J A,f7,h2,a Q M,c4,l B O,l B R,h S L,i T D,e B Q]),
  ([N E Q T,P D G I,N F G I,N D E O,N I M O,P R S T,P O R S,P E L M],[a0,a4,a9,i T E,b0,h T A,i T D,d K L,j T S]), ([P A B D,N F G I,N L Q T,P R S T,P M O Q,N I M O,P O R S,P E L M,N M O S],[a0,b3,a8,b2,a7,a1,a2,a5,a9,l E D,c D M,b O O,b F J,f8,d S Q,v7,f1,e2,c J K,d B L,d I E,j O O,d R K,b F I,e L T,i J M,n9,a Q T,a D L,e A J,e B K,g J E,c2,c L A,a D J,b A K,g F T,f Q O,c J T,h M B,g J B,c K G,h K I,l M L,d K B,e B Q,w4,h S F,h S M,c M S,j T L,g T T,d K L,e D R,h T K]),
  ([N K R S,P E F I,P R S T,P O R S,P E G Q,P M O Q,N B E L,P D F G,N A B D,N D E M,N D E L,N J K R],[a0,b3,a3,a7,a1,a4,a2,a5,a9,c J O,c M S,v1,d L T,g F L,i9,f L S,e2,b0,g I D,h A J,h K G,v5,z4,i K I,g0,f M Q,f S L,g S F,g S G,h L Q,d L A,l7,b O E,f Q O,g R S,e E M,e E R,j M I,j M K,j T S,i L Q,c T D]), ([P E F I,N M O S,P R S T,P M O Q,P E L M,N M O R],[a0,b3,a8,b2,a7,a1,a2,a5,a9,c D M,d S O,g E D,f1,f L S,e2,d R K,b E E,e L T,y9,f E M,f S A,i J M,i K I,b T R,d T E,d B Q,d O I,g9,a S M,b E D,h K K,f S K,j R T,a R D,f M Q,e T S,l M F,l M K,f8,l M M,u5,l M O,g S L,c A B,w4,l B O,l B R,f S I,c I E,d K B,g I B,f O L,c I J,c L I,a D K,e E R,c J I,j M I])
]
private def rsB7 : List (List Lit × List Cid) := [
  ([P F L M,P M O T,P E F Q,P D I L,P B D I,P A B E,P M O Q],[a0,a4,a9,b0,f M Q,j J D,g R O,e E F]), ([N F L M,N D E M,N E F I,P E L M],[a0,a2,a T J,d2,a K O,c8]),
  ([P M O T,N J K R,P E F Q,N B I J,P F L M,P D I L,P A B E,P M O Q],[a0,b3,a1,a4,a9,l M R,a A T,b0,a F O,f M Q,j J D,c L A,e J A,z4]), ([P O R T,P O S T,P R S T],[a0,b3,a8,a7,a1,a4,a6,a2,a9,l M A,g3,g E J,b7,b0,b D E,b Q I,b T M,b E E,y9,f S D,f S E,i E K,i E M,l I L,b E D,d T E,e L T,f E M,i J J,l M Q,e T S,f S K,a D M,l9,g S R,l M S,d B L,j O O,t7,f M Q,j B L,j D F,c I M,b J O,i A G,c F R,e F I,l M T,l B R,c J O,c M S,v1,c4,g I I,g R R,z4,h K J,e L I,e E B,e E E,e E F,e A B,e6,i A B,j J I,e1,f T J,i L E,i L F,g S K,b B E,d R D,d A G,a G F,j J G,f T A,c L I,j T S,i L B,c9]),
  ([P I L Q,N M O S,N G Q R,P M O R,N A F Q,N B F Q,N E F Q],[a8,b2,a1,a6,d S Q,u1,h G D,i J A,j K M,t2,c G B,c2,g O T,h F O,h A O,i M D,c R T]), ([P F L M,P O S T,P R S T],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a9,l O A,g E K,b7,b0,c E M,d R M,l E O,i2,t7,g B K,c A I,c B Q,d8,e M Q,f F R,f J S,j E F,c D O,b K B,j B L,e O D,f G J,f O K,g B S,g A A,i J J,j K M,l O B,h8,j Q A,c M S,v1,d I O,c4,l K I,b S B,h A J,l6,i B E,h K L,b S G,g O S,g J M,g J S,e1,c L I,g T E,i M L,c9]),
  ([N M O S,P G I M,N E F Q,N D G J,P R S T,P M O Q,P E F L,P A D E,N F G J,N D E G,N G M O,P M O R],[a8,b2,a3,a1,j K Q,c D O,c2,d S Q,j K R,b S G,c Q F,a S B,c O B,d T S,e I O,g I L,e1,j I Q,e G K,i L G,i4,c9]), ([N J K R,N E F Q,P O S T,P R S T,N D E G],[a0,b3,a8,a3,a7,a1,a4,a2,a5,a9,l O A,l O D,c2,b S T,b S R,b7,b0,d2,l D B,l I L,i2,v1,d I O,c4,j8,i J J,h L A,m5,g1,h2,g F J,i D D,i J E,q1,a K S,c G I,j B T,i E L,j J Q,i J B,l O E,b S E,e O R,f I J,b S D,g L O,h D F,c Q T,c F O,a S R,c L G,e E D,g L F,j I K,i D S]),
  ([N E F Q,N D E G,P O S T,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,l O A,l O D,l O F,c2,g3,d9,b7,b0,c E M,d R M,l E O,d2,i J A,c B Q,d8,h8,z6,j O J,f I Q,g B S,g F J,j B T,t3,b J D,h I A,i I T,i J B,b J B,z2,a R L,c8,d O J,j J Q,b A B,c R G,c Q A,l J F,j1,j I A,j I K,j I Q,l A R,i D Q,c R K,d Q J,i L L]), ([P J K R,N I L Q,P E F Q,P R S T,N F I J,N M Q R],[a0,a3,a1,a5,h8,t3,f I Q,f S L,h G L,i J R,c8]),
  ([N F G I,P D E L,P R S T,P E G I,P E G M,N F I J,P F G L,N O Q T,N O Q R,N D F J,N E L Q,N B L M,P F J K],[a0,a8,a7,a4,a2,f8,i T S,b7,i K E,d8,d L M,l A D,i K G,d K L,j A B,l L K,h B Q,g0]), ([P M O S,N D E G,P R S T,P O S T,N G L M],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,l O A,l O D,l O G,c2,c E S,g E K,g A S,b0,c E M,d R M,l E O,d2,c E J,e O R,f I J,f K K,f S E,y3,c A I,c B Q,f Q A,z6,g F J,l O I,v1,d I O,d L T,c4,h L A,l6,g1,h M M,l7,i D D,h2,j J Q,e T O,h D F,l O J,c F O,i B Q,c L F,e E D,g L F,j I K,i D S]),
  ([P D E F,N F G J,N M O S,P E F L,P M O R,N D E G,P R S T,P M O Q,P E F Q],[b2,a3,a1,a J L,d S Q,e R B,h G L,h J M,f I Q,a R O,j D O,c G I,d F A,g I L,x1,e G K]), ([N E L Q,N B L M,P E G I,P E G M,N F I J,P F G L,N O Q T,N O Q R,P R S T,P F J K,N D E J,P E F G,P G I M,P D J K],[a0,a7,a4,a9,v5,b0,b E K,b E E,h O E,i F F,i B Q,a K E,l O J]),
  ([N E L M,N B L M,P F J K,P M O R,P E G M,N D E J,P E L Q,P E F G,P G I M,P D J K],[a8,a3,a1,a4,a2,i B Q,l6,u7,f8,a M J,e B B,a K E,e T T,g0,i O E,h B Q,j A B]), ([N F G I,N L Q R,N A E Q,P B D L,N A L M,P D J K,N D F J,P M O R,P F G L,N B E L,N I R S],[a8,a2,c L S,d K L,c I O,f8,a D Q,g M D,g S F,h M B,g0,g J B,g O J,c K G,h T L])
]
private def rsB8 : List (List Lit × List Cid) := [
  ([N B L M,P D F L,N I R S,N F G J,P G I M,P D J K,P M O R,P F G L,P B J K,P R S T,P F J K,P G J K,P E G M,N D E J,P E F G,P E G I,N F I J,N O Q T,N O Q R],[b3,a3,a1,a4,a6,a2,c D J,l O M,h E G,f S L,l O O,f J R,e L T,y9,f E M,i O F,h A L,h K G,h K J,e M I,e T T,g O R,h S M,g T T,l O Q,g S M,h K E,c F T,f7,g O L,g J A,j D K,e1,c9,g S K]), ([N J K R,N D E G,P M O R,P R S T,N O Q T,N O Q R,N M O S,P E F Q,N G L M,N F L M,N K R S,N K R T],[a0,b3,a8,a3,a1,a2,a5,c D J,c D O,d R B,c M S,v1,d I O,d L T,c4,c2,f O K,d2,j8,h L A,h L Q,m5,g1,l7,h2,j E D,l O L,b S B,d O J,c O B,b S G,l O R,a J G,h F L,h J I,f I Q,f F D,e I A,i O F,l6,i B Q,u7,d K L,c G G,i M L,g O F]),
  ([P B L M,P A F G,P G M Q,N M O S,P M O R,P E G M,P R S T,P M O Q],[b2,a3,d S Q,h F L,h J I,f F D,e I A,i O E,g O G,d L D]), ([N E Q R,P D J K,N J K S,N F G I,N B L M,P E G M,N D E J,P E L Q,P G I M,N O R T,P E G I,P G I O,P I K R],[a0,a8,a7,a4,a2,a9,i O D,i O B,e6,b7,b0,d K D,i2,l A I,i O F,d M B,l O O]),
  ([P D J K,N F G I,P I M Q,P G L Q,P R S T,N J K S,P G I M,N B L M,P E G M,N D E J,N O R T,P E G I,P G I O,P I K R,N G L M],[a8,a3,a1,a2,i K D,h M B,l Q A,e M I,e T T,g O O,h S J,c I A]), ([N F G I,P E G I,N O R T,P I K R,P R S T,P D I M,P I M Q,N J K S,P G L Q,P G I M,P E G M,N G L M,P E J M,N M O S,N I O S],[a0,a8,a3,a7,a1,a4,a6,a2,a9,c E Q,a R E,f J B,i J B,b B F,b O B,d R B,t5,b F J,c I O,e6,c E S,g D R,l E O,b T A,b7,a R D,f K E,d K Q,a R R,c E J,c A I,d8,d T E,j Q T,f M Q,l O T,c A K,h B L,h D M,h D O,c A J,l Q B,l O S,c L B,d D B,h8,a F K,a F O,f B O,h F G,f F D,i O B,i O D,d0,l A I]),
  ([N D E G,N G L M,P R S T,P O S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,l O A,l O D,l O G,l O K,c2,c E S,g E K,d9,b7,e2,b0,c E M,l E O,d2,f O K,c E J,b G S,i2,c A I,c D Q,j E D,j E E,c D T,b S B,d B R,d I J,d O J,j R O,j S A,d J D,c E A,b S A,b A Q,i A M,b T F,j Q T,d L F,c A K,c A J,l O S,b Q E,t3,l O I,b J D,b L T,i K D,b I L,t2,e R B,l Q D,c8,f J G,f K R,c O B,h2,c J G,d A Q,d Q D,a E E,a Q G,g O I,g O Q,e I A,e M I,i M T,i O F,h L I,e B B,h J G,c E T,f A K,c S Q,c T A,l A I,i M S]), ([P E J K,P D E F,P M O Q,N E G M,N G L M,N F L M],[a1,a2,l I Q,g1,e R B]),
  ([N L Q R,N G Q R,P R S T,P O S T,N E G I,P J K R,P F G I,N B L M,P F I Q],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,l O A,l O D,a R K,h8,c2,b7,b F R,b0,d2,f S R,h B J,i2,c I I,y3,d G M,j E A,e L J,e O D,f G J,l O B]), ([P F G I,N B L M,P O S T,P R S T,N G L M],[a0,a3,a7,a1,a4,a6,a2,a5,a9,l O A,l O D,l Q E,g E K,b7,b F R,b0,c E M,d R M,l E O,d2,a E S,m9,h B J,c A I,c B Q,d8,a R K,a S A,z6,c8,g F J,m1,o9,d I O,b G K,b J A,t3,g A A,g B E,l Q G,d F S,f I Q,g B S,h G Q,j B M,j B T,d A E]),
  ([N G I M,N F G I],[a5,b G A,b F S]), ([P D E F,N F L Q,P R S T,P G I M,N M Q R,N K R S,P M O Q,N E G M,N G L M,N F L M],[a0,a3,a1,a5,d G O,l I Q,i9,b L S,d I O,g D E,t3,d E D,l J I]),
  ([P E F I,N B L M,P R S T,P M O R,P G O R,N E L M,N K R S,N K R T,N F I J,N M Q R,P M O Q,P G I Q,P D E G,N G L M],[a0,a3,a1,a4,a2,a5,a9,g D E,e8,h B J,q3,a S Q,b G R,u4,b0,l1,a T B,e A G,e S B,e S F,g S D,h B K,h B L,t2,j M A,f D K,h7,c Q T,g I M,a S R,l O I,y7,d L T,i D T,i E I,h M M,b M B,j K J,g0,j L O,e G R,x2,h G M,c T D,i L R]), ([N B L M,N E L M,P R S T,N G L M,P O S T],[a0,a8,a3,a7,a1,a4,a2,a5,a9,l M A,l O D,l Q E,l Q I,g E K,d9,b7,e2,b0,c E M,d R M,l E O,d2,h B J,e6,l Q J,b G S,i2,c A I,c B Q,d8,z6,g F J,d G O,b L S,b O J,g D E,e S J,j Q T,d G R,c A K,c A J,l Q L,c L G,c8,a E L,z8,e Q J,e Q M,m1,l Q K,h B S,l7,j B K,d I O,g B S,c T G,h8,j R O,j G L,y3]),
  ([N E J K,P E I M,N D I J,N M Q R,N J K S,N K R S],[a0,a1,c R D,d I O,a L K,t3,e T A]), ([N E L M,N G L M,P R S T,P O S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,l M A,l O D,l Q E,l Q M,g E K,b K Q,b7,b0,c E M,d R M,l E O,m9,a G J,e R R,i2,a J E,f I J,c A I,c E F,c B Q,d8,a G K,e G L,c D O,c D L,a J I,h G F,a E T,c E A,f I Q,f G J,f D K,j E D,h M Q,b S B,d I J,j R O,b S G,d G B,l Q O,d F T,g1,i B E,e S B,g I M,d L A,j K I,d L T,u7,c G G,z8,e R B,e6,j D K])
]
private def rsB9 : List (List Lit × List Cid) := [
  ([N G L M,P O S T,P R S T],[a0,a1,a4,a9,l Q E,l Q Q,b0,b B E,y9,h L T,a L B]), ([P O S T,P R S T],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,a9,l O A,l O D,l Q R,g E K,b7,e2,b0,c E M,d R M,l E O,d2,i2,b O A,g D L,c A I,c B Q,d8,e O G,f G L,f K B,f Q Q,j K M,c D O,b O F,j K E,a I J,i A K,e O L,f I A,f R K,g A A,g D R,g R L,a I T,i J M,j B K,b S B,d I J,j R O,b S G,h B F,c R D,h7,g1,g K I,c8,i J K,h8,v1,d L T,l6,h K Q,g K F,g Q E,g0,i M K,g T Q,c T D]),
  ([P G L M,P D J K,P E J K,P R S T,P F J K],[a0,b3,a3,a7,a1,a4,a2,a9,w1,i E J,j A E,b7,b0,x0,l E Q,u6,b O A,i2,v5,d8,e O I,f G M,f K D,f Q R,f T K,j K M,b O F,g T M,h K Q,i A K,i T K,e O L,f R K,g A A,g D R,v3,h7,i J M,j B L,l6,g1,g K F,g Q E,g K I,g0,i M O,c8,g T Q,l A J,i M K,c T D]), ([P G L Q,P E F G,N D F J,P F G L,P D E L,P D F G],[a1,i J O,f A F,e B B,g0]),
  ([P A B D,N F I J,P F G L,P R S T,P F J K,N D E J,P E F G,P G I M,P D J K,P E G L,P D E L],[a0,a8,a3,a7,a1,a4,a2,a9,w1,c E S,e A G,e B B,g I J,b7,b0,x0,l E Q,c2,h L A,u6,c E J,e G M,l O M]), ([P E G I,N E L Q,P R S T,N F G I,N F I J,P F G L,P F J K,N D E J,P E F G,P G I M,P D J K],[a0,a3,a7,a4,a2,a9,w1,v9,c E S,i T S,b7,b0,x0,l E Q,i K E,c E J,d8,l A D,l O M,d K L,h I E,i M L,f I Q]),
  ([N E L Q,P E F I,N G L M,N E L M,N K R S,P R S T,N F I J,N K R T,P E G L,P A D E,P F J K,N D E J,P E F G,P G I M,P D J K,P E F M],[a0,a8,a3,a7,a4,a2,a5,a9,l Q Q,i B Q,l6,u7,l7,b7,i J R,b0,x0,l E Q,f8,a K E,l R B,l R D,c E Q,i2,v5,d8,a M Q,g0,c2,z6,i K A,e1,g I M,g F J,e G K,b S E,h B Q,i4,b S D,b G J,j6,d L E,l Q L]), ([N D E F,N E L M,P E J K,P R S T,N J K R],[a0,b3,a8,a3,a7,a1,a4,a2,a5,w1,m5,b S T,i E O,b7,x0,l E Q,c A K,i2,l D B,d8,c A J,v1,d L T,c4,l L A,h K T,l6,u7,l Q T,h2,d2,a K E,c G G,i B E,l7,c O B,c8,f L S,j J Q,i B Q,l R B,l R E,f8,g0,e J S,g O F,l R A,e I A,j K J,h J I,j A B,h B Q]),
  ([P E L Q,P D E F,N E G J,P E J K,P R S T,P F G I,P D E L],[a0,a3,a7,a1,a4,a6,a2,a5,a9,w1,f J E,e T O,h F Q,h G K,b7,i9,b0,x0,l E Q,f G J,f I B,i2,d8,d E D,j E F,g1,e R B,b I L,j D K,j D O,j T L,i D S,d F T,x1,m9,e G K,c G I,g I L]), ([P B L M,N E G J,P F G I,P D E F,P G J K,P E J K,P R S T],[a0,a3,a7,a1,a4,a6,a2,a5,a9,w1,b7,b0,x0,l E Q,u6,a J E,d R M,i2,v5,d8,e G M,i6,a J I,h G F,f I L,f I Q,f G J,j E D,j E F,j J Q,g1,j D T,e R B,g I L,b S I,j D K,c G I,b S G,m9,d F T]),
  ([N L Q R,N E L Q,P R S T,P D J K,N D G J,P E G L,P D E L,P E J K,P D E F,P F M O],[a0,a8,a3,a7,a1,a4,a6,a2,a9,w1,i E J,b7,b0,x0,l E Q,i2,d8,j D O,e R B,g1,e M O,f F Q,g J M,g S T,g T A,e1,c2,v3,g T E,i M L,i M O,c9,l A J]), ([N E L M,N J K R,P E J K,P R S T],[a0,b3,a8,a3,a7,a1,a4,a2,a5,w1,l R F,m5,b S T,i E O,b7,x0,l E Q,a K B,i2,l D B,v5,d8,c T F,c J O,v1,c4,z6,l6,l Q T,i D D,g F J,i B E,l7,a K S,z8,e6,l R G,l R I,g K M,x1,o9,i D S,b K J,l R J,b J E,e G R,g B S,h G L,h I D,b J R,j B T,l I Q,g1,j J Q,h A T,d T S,j1,c2,e1,j I G,j I Q,h B D,i L G,c9]),
  ([N J K R,P E J K,P R S T],[a0,b3,a8,a3,a7,a1,a4,a2,a5,a9,w1,l R K,c E S,m5,b S T,b7,b0,x0,l E Q,c E R,u6,y9,c E J,d R M,i2,l D B,v5,d8,f E O,i R R,i6,i O F,c M S,v1,d L T,c4,z6,i J J,i J M,b F F,f A A,f S I,e M I,f F D,h K G,l Q T,f S G,f O K,a L J,a D I,h F L,b B E,l7,j E D,j E F,c2,j J Q,h L Q,h2,d2,c I G,l M D,l O R,b S F,b S G]), ([P E F I,P I R S,P R S T,P J K R,N F I J,P E I Q],[a0,a3,a7,a4,a5,a9,f M O,w1,a S R,j O O,e2,b0,j O M,b J F,l E Q,l A A,c B Q,c E B,z6,f M G,g F J,b S G,l O I,l E B,f L O]),
  ([P I R S,P E F L,P R S T,P E J K,N F I J],[a0,a3,a7,a1,a4,a5,a9,w1,l R L,b0,l E Q,v5,z6,g F J,t3,b J D,g B E,i M F,l R M,c8,i K T,j1,j I G]), ([P D E F,N F I J,P R S T,P E J K,P E F L],[a0,a3,a1,a4,a5,a9,w1,l R L,l R O,y0,e R B,j1,i9,b0,l E Q,b S L,j I Q,d M Q,d E E,i0,z6,b I L,g F J,l O I])
]
private def rsB10 : List (List Lit × List Cid) := [
  ([P D E L,N B L M,P J K R,N F Q R,P E G M,N D E J,N D E F,N M R S,P E F I,P R S T],[a0,a3,a7,a1,a4,a2,a5,w1,c D T,a F B,h B O,b7,a S Q,x0,c E A,a F A,l1,a T I,i2,t3,b D I,e L D,i J R,f R L,a G M,j Q T,f F D,c A K,i O A,c A L,q4,j S G,d D B,d M B,d Q D,l O O,h2,c I G]), ([P D J K,N D E L,P F L Q,P R S T,P I M Q,N F L M],[a0,a3,a7,a1,a4,a2,a5,a9,w1,c E S,l6,h L Q,d2,b7,b0,x0,c E R,u6,i2,i R R,i O F,f A A,e M I,h S G,g O M,c7]),
  ([P I M R,N F Q R,N F I J,P I M Q,P I L Q,P R S T,N G Q R,P E F I],[a0,a8,a3,a7,a6,a2,a5,a9,w1,b7,i O A,j D G,e2,u6,e M I,f F D,f M A,g O Q,h F J,c J E,c G A,j D T,g O K,c L T]), ([N F L M,P E G I,P R S T,P E J K],[a0,b3,a3,a7,a1,a4,a2,a5,a9,w1,l R L,m5,g1,d2,b7,b I I,b0,l E Q,j O M,l R O,l R Q,v5,d8,b S L,j T I,c8,z6,b S M,c A M,a S Q,g F J,i M F,c A L,l1,t3,a S R,b A T,b A Q,b J D,f D T,f O K,l O I,f R K,b I L,f L O,l R T,l E B,j S G,c J Q,d D B,d M B,l R S,y9,l R R,g K R,u7,e G K,c F M,a B I]),
  ([P E G I,P E J K,P R S T],[a0,a3,a7,a4,a6,a2,a9,w1,l R L,l S A,b7,b0,x0,l E Q,t7,i2,v5,j E F,b K B,f O K,g B S,i J A,h8]), ([P I L Q,P E J K,P R S T],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,a9,w1,l S B,i E J,u1,b7,e2,b0,x0,l E Q,b A G,c2,e S R,t2,b I M,i2,d8,b A F,e S B,b I L,h7,i B E,f T J,j K M,i T K,e J K,e O L,g A A,i J K,j B L,c I I,g1,g Q G]),
  ([P E J K,P R S T],[a0,a8,a3,a1,l R L,l S B,l S D,c2,d F G,h8,g F B,f I Q,g D R,b T B,h G M,i G O,i L T,e S F,j M A]), ([N I L Q,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,w1,l S E,c E S,g2,d9,b7,b0,x0,l E Q,b B Q,c E J,d Q T,v5,d8,l B T,l D A,z6,j O J,d I L,d I A,d I O,g F J,b Q D,h8,t3,f I Q,f K O,f S L,g B S,g D R,b J D,h I A,h S S,i J R,b J S,j B S,j B T,j A M,c8,z2,l O I,z8,l J I,m2,c R G,e6,d F L,j J Q,e J D,c Q A,l J F,d T S,e I O,u5,j I A,j I Q,h G R,l A S,n1,h Q F,d B B,c F G,g R K]),
  ([P E G I,N F L M,P R S T,P D E F],[a0,a7,a1,a4,a6,a2,a5,a9,w1,l S A,l S F,l5,b7,b I I,i9,b0,x0,b B Q,f Q A,i J A,b A M,b I M,a R L,d R M,i2,b B R,e R J,v0,e S R,b I L,i6,j D S,j E D,l0,e R B,l E B,c Q O,c R D,j R M,j S G,j J F,i L A]), ([P E F Q,P G I M,P D E F,N F Q R,P R S T],[a0,a8,a3,a7,a1,a4,a5,a9,w1,l S E,l S F,v0,h G G,h G J,e2,b0,x0,f I A,f I B,j J A,d R M,j Q T,i6,c A K,l E B,c A L,d I R,j S G,j D G,j D T,e Q J,e6]),
  ([P E F G,N F Q R,N F L M,N F I J,P R S T,P D E F],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,w1,l S E,l S F,v8,d T R,e Q E,e Q J,e Q L,e Q M,b7,b G R,b I I,b0,x0,u1,l Q J,u6,b I M,f A K,j G L,d R M,g D E,l S I,j E Q,b I L,c7,i6,j Q T,l E B,c A K,c A L,d I R,j S G,j D G,e O L,f I A,g Q F,a I L,h G I,h L Q,g R L,c G A,c F J,c R G,g Q D,i L K,h A K,j3]), ([N F Q R,N F L M,P R S T,N F I J,P D E F],[a0,a8,a3,a7,a4,a6,a2,a5,a9,w1,l S E,l S F,l S G,l S J,b7,b0,x0,u1,e6,d R M,i2,g D E,f S R,i6,j E D,j Q T,l E B,d F L,c A K,j D T,c A L,j S G,d I R]),
  ([N F L M,P D E F,N F I J,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,w1,l S F,l S G,l S K,d9,b7,b I I,b0,x0,u1,c2,e O D,f G J,f J T,j G T,b I M,d R M,i2,g D E,g Q B,h F O,h G B,e Q M,b I L,i6,j R A,z2,e6,a I E,a Q D,c R G,a D R,b G B,f S R,h L Q,z9,g A A,l E B,c F J,i M A,h A K,j3]), ([P F L M,N F I J,P R S T],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,l O D,l S E,l S F,d9,b7,e2,b0,x0,l E Q,u1,u6,d R M,i2,d8,t2,g D E,f F S,i6,j E F,j B L,j R A,a I B,g B O,e O D,f G J,f O K,g A A,z2,a D S,h G D,i J A,j K M,a M A,m2,c R G,c G B,c2,a L T,g O T,z9,g Q A,c F J,i M A,h A Q,j3]),
  ([N F I J,P R S T],[a0,a3,a7,a4,a6,a5,a9,w1,l S E,l S F,l S M,e2,b0,x0,u1,b R A,l S L,b I M,d R M,g D E,c8,i6,j Q T,a S S,f L O,i J K,c A K,f O K,l E B,f R K,c A L,l R T,d I R,j S G]), ([P R S T],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a9,w1,l S E,l S F,l S O,d9,b7,b0,x0,l E Q,u1,g D D,b F I,e M L,g A B,i T K,d2,u6,d R M,i2,d8,t2,b F J,d J I,f F S,f T K,g A J,i6,j E F,j B L,a D R,g T D,g B O,e O D,f G J,f O K,g A A,a L T,h G D,i J A,c G B,g R L,c2,g O T,c R G,z9,h F O,c F J,i M A,h A Q,j3])
]
private def rsB11 : List (List Lit × List Cid) := [
  ([P D E G,P D J M,P I L Q,P F Q R,P M O Q,P F G I,N B F G,N M O R,N D E J,N D E K,N G L M,N A F G],[a0,a3,a1,a6,a2,z9,u1,t2,e S B,i B E,a L T,m2,y7,c F J,g F Q,g9,e G B,f T A,h G D,h A M]), ([P F I J,P F L M,P I L Q,P F Q R],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a9,b9,e M L,f F J,f L E,g A B,i T K,b F I,q9,g A F,j A G,g D D,d9,g A D,b0,b F J,h9,g B D,d J I,b Q G,a D R,a G Q,a R M,g B I,d8,f F Q,f M Q,f T J,g A I,g T D,q6,d J B,a R I,x7,g T B,l S R,c2,i J A,e L J,e R J,f E D,h J T,z4,g R Q,c K G,c F J,g F R]),
  ([P F L M,P F Q R,P I L Q],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,a9,b9,l S S,b R F,u1,d9,b7,e2,b0,t2,b Q G,t7,g B Q,d8,e M O,f F Q,f J R,f M Q,j B L,a D T,a I B,h K M,a S M,c G A,z2,c I I,c8,e G B,c R F,e L J,e Q J,a G S,b D J,i J A,e6,g T D,c L I,c2,a D R,b F M,f S Q,f T G,h G A,z9,f T J,j Q S,j Q T,u5,z5,h9,h F S,g B I,d B L,i2,l S R,f T M,l D L,q6,f T I,i E D,j T G,c R I]), ([N D J M,N M O R,P I L Q,P F Q R,N D E J],[a0,a8,b2,a3,a7,a4,a6,a2,a5,b9,q6,l S T,q9,g3,u1,g D D,d9,b7,d2,b Q J,b K F,a R B,b T O,i2,b I T,a O O,b T K,z5,g B D,a O Q,d T B,d8,c7,n5,f L S,j B K,e K O,c I I,a O E,e L G,e L J,f8,l K R,i J I,f S Q,j O O,c R I,l D L,j T G,f T I]),
  ([P J K R,P D J M,P I L Q,N F L M,P D E G,P F L R,P M O Q,N M O R],[a0,a8,a7,a1,a2,a5,b9,g9,j O O,g E D,d2,e M M,n5,f J L,f L S,j B K,i2,c G A,c7,c8,l D M,e Q J,e F R,e K L,e6,h A K,h L Q,a D R,c F J,z9]), ([N M O R,P D E G,N D E J,P I L Q,P F Q R],[a0,b2,a3,a7,a1,a6,a2,a5,a9,b9,l S T,l T A,q9,u1,g D D,b7,e2,d2,t2,b K F,b T O,e S B,b J T,b K A,b T K,z5,b K K,d T B,b I R,g B D,d8,l T B,y7,g1,i B E,e L G,j L L,c I I,e S L,i J K]),
  ([P E F I,P M O R,P A E G,N E G L,P I M Q],[a0,a3,a4,a5,a9,u4,i J L,b0,e L S,j K M]), ([N F G S,P M O R,P I L Q],[a0,a3,a4,a5,a9,b9,e2,b0,b I M,j E K,j E O,l D G,j Q T,h9]),
  ([P D E G,N D E J,P I L Q,P F Q R],[a0,a8,a3,a1,a4,a6,a2,a9,b9,l S T,l T D,u1,m9,b R A,b0,d2,l T F,t2,c I J,e S B,l T E,c8,e Q L,e6,f S Q,f T G,l D G,j Q T,h9]), ([P E G I,P F Q R,P I L Q],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,a9,b9,l S T,b O O,b R F,l5,u1,f O S,f O T,i J A,b7,e2,b0,d2,f Q M,b K F,h4,b A E,e L J,b G Q,j Q R,j Q T,d8,b A D,c I I,b J L,d T B,h9,f Q O,e T T,f L S,l D G,h S F,h S I,g9,c7,a Q G,b J K,e K L,d A O,l7,h2,a O B,c I G,f8,f K R]),
  ([P F Q R,P I L Q],[a0,a8,a3,a7,a1,a4,a2,a5,a9,b9,l S T,l T I,b R F,b7,e2,b R A,b0,d2,b A G,c2,b I M,b A F,l T G,l0,z2,e T A,d7,f2,h4,j Q T,d8,h9,n5,l D G,d I I]), ([P D E J,N E I J,P M O Q,P I M Q,N F I J,N M O R],[a1,a5,l0,z2,e T A,n5,d I I]),
  ([N E G I,N G I M,P I L Q,N M O R,P A B F,P Q S T,N D J K,N G L O,P E J M,N A F G],[a0,a7,a1,a6,a2,a5,b9,c O T,d F O,u1,b7,z9,t2,b T O,c F J,e S B,z5,i E D,j G I,q6,e G D,h A M,h G D]), ([N E F I,N L Q S,N M O R,P I L Q,N F L M],[a0,a8,a3,a7,a1,a6,a2,a5,a9,b9,b R F,d E A,u1,d9,d2,b7,b R A,d T Q,h4,b I M,a S G,c8,b T O,d Q R,i2,d8,b I L,a S F,z5,e R B,l T K,i A Q,g1,a M A,m2,y7,a K T,a L T,j O O,g9,l D L,e M M,n5,j B K,c G A,e I E,e6,a D R,b F M,f T A,f T I,f T M,j T G,c R I,l T L,i J A,e A B,e I T,c F G,j G I,f B O,d A G]),
  ([N E Q S,N D F I,P K R T,N O S T,P E F I,P F I O,P M O S],[a0,a4,a2,a9,i R O,d9,b0,l A K,h3,i R R,t6,i B T]), ([N D F I,P K R T,N I M O,P E F I,N L Q S,N O Q S,P D E Q,N O S T,P F I O,P M O S],[a0,b2,a1,a4,a2,a9,l T O,f1,b0,f A A,d T A,l D K,f L G,j T Q,t6])
]
private def rsB12 : List (List Lit × List Cid) := [
  ([N B F I,N G L M,P E F I,N L Q S,P I L Q,N F L M,P G J M,N J K R,P G I M,N I O R],[a0,b3,a8,a7,a1,a4,a6,a2,a5,a9,b9,c M G,f L E,q9,c M F,u1,b7,b0,a I A,c G A,c M D,b S K,e L E,f M I,i J S,f L O,t2,c M I,d8,l7,f L S,e F M,c L T,f K R,c I G,h2,c5,d A O,d Q B,d Q L,a Q G,j R Q,h S I,y3,l T Q,e K F,a B B,e B B,o0,h L F,i R R]), ([N E Q S,P K R T,P I L Q,P D F I,P E G I,P E F I,P F I O,P M O S],[a0,a7,a1,a4,a6,a2,a5,a9,i R O,b I K,f Q A,i K B,d9,b0,f A K,h3,i R R,y3,h L F,i D B,l A K,e B B,d K B,c E T,f J G]),
  ([P K R T,P M O S,P E G I,N L Q S,P I L Q,P D F I,P E F I,P F I O,P G I M],[a0,b2,a7,a1,a4,a6,a2,a9,l T S,f Q F,b I K,f1,b0,f A K,h S F,o0,f A A,c E T,d T A,l D K,f J G,f O L,j T Q,d K B]), ([P E Q S,P F J K,N B D F,N O Q S,P D E Q],[a1,a4,o0,f A A,g0,t9,f J Q]),
  ([P M O S,P F I O,N F L M,N J K R,P E G I,N L Q S,P I L Q,P E F I,P D F I,P G I M],[a0,b3,a7,a1,a4,a6,a2,a5,a9,l T T,b I K,q9,l5,u1,b0,d I Q,d M A,d Q B,e K F,e L A,f A K,h S F,f J O,t2,f Q R,m5,h2,m A A,l7,c G O,c I G,i R R,h L F,u7,l R A,a K E]), ([P F I K,P D F I,P B F I,P M O Q],[a0,b2,a4,a2,a9,d9,f1,b0,h3,g S E,h M L,f D K]),
  ([N F G I,P D F J,N J K R,P E G I,N I M O,N M O S],[b3,a8,b2,a1,a2,b9,d J R,d J T,d S Q,f3,h3,j R Q,w4,d M F,d K B,b J K,i D B,h K G,y9]), ([P F G I,N M O S,N I M O,P I L Q,P D I L,P E M Q,N I K R,N F I K,N B D F,N D E F,P G I M],[a0,a1,a6,a2,b9,f J G,c E T,f7,e B I,e D K,j D I,h M G,d Q L,c K O,j R Q]),
  ([N M O S,P D G L,N B D F,P E G I,N J K R,N I M O,P I L Q,P D I L,P E M Q,N F I K,N D E F,P G I M],[a8,b2,a1,a6,a5,b9,d L G,d S Q,u1,b I E,f3,t2,w4,m A F,d K B,m A E,i D B,g0,y9,e D J,h K I,c K G]), ([P A B D,P M O S,P G I M,P D E Q,P E L Q,P D G L,P G L Q],[a0,a8,a1,a4,a9,e D J,e B B,o0,b0,c K G,i R R,h L I]),
  ([P D F I,P E G I,P I L Q,N L Q S,N J K R,N I O R,P G I M,N F L M,P E F I,P D I L,P B F I],[a0,b3,b2,a7,a1,a4,a6,a2,a5,a9,f F J,q9,l5,u1,f Q A,i K B,i K J,f1,b7,b I I,i9,b0,b S K,t2,f A K,h S F,d8,n5,f Q O,m A D,h M A,m A G,y3,m A B,m A I,c I T,d L Q,c E T,g0,g G Q,f J G,f D K,b F G,d K I,h M M,d K O,i R Q,d M A,h M O,f A A,e1,d T A,l D K,f B O,f O L,j T Q,h0]), ([P E G I,P E F I,N L Q S,P I L Q,N J K R,N F L M,P G I M,N I O R,P D I L,P G J M],[a0,b3,a8,a7,a4,a6,a2,a5,a9,b9,f L E,q9,l5,u1,f Q A,b7,b I I,b0,b S K,t2,d8,f L S,f Q O,l D F,l T R,e F O,m A J,a F G,a O I,c7,c S L,c S T,i8,c T F,l7,e K B,f8,g8,c F T,h2,c5,d A O,d Q B,d Q L,a Q E,j R Q,h S I,y3,l T Q]),
  ([N L Q S,N F L M,P I L Q,N M O R],[a0,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,b9,d M M,l T M,b R F,g3,u1,f1,b7,b I I,i B F,h4,t2,b T O,i J K,e S R,d8,z5,f L S,f M E,b Q J,d B Q,d O I,g9,y5,d Q F,a R D,f3,m A K,a K R,c2,d F I,a Q G,e A J,e S B,e S L,a Q F,i A I,u4,u5,f G K,j L K,g T R,j R Q,w4,d M F,t6,h T E,f A K,g0]), ([N F L M,N M O R,P I L Q],[a0,a8,a1,a6,a2,a5,m A L,d2,b I I,f S Q,f L M,j E K,e6,c8,e Q L]),
  ([N F G I,N E F I,P F G Q],[a8,a1,b F J,e6,b F I,e Q J,c8]), ([N D E F,N E F L,N M O R,N L Q S,N F Q R,P M O Q],[a0,b3,a8,b2,a6,a2,a5,a9,b9,c O R,b O O,z4,d S O,h J T,d9,e2,g E M,c T T,a S M,c8,g A B,g A I,j E B,d T A,q6,a R F,c I F,a R I,d D K,g I G,j G F,e L K])
]
private def rsB13 : List (List Lit × List Cid) := [
  ([P F I J,N M O R,P I L Q],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a9,b9,l T J,m A M,b G M,b O O,i T K,b F I,d S O,q9,j A G,u1,d9,g A D,f1,j E B,b F J,g A G,g B D,t2,f3,f S Q,d8,f F Q,f J R,f M Q,f T J,g A I,h K M,i A G,m A Q,d J B,x7,g T B,y7,i B E,i B J,e S B,e S R,c2,h7,c Q I,i A E,i J A,e A B,e I T,u5,j G F,j G G,u0,d Q L,h0,h T F,f B O,e1]), ([N J K R,P I J R,P I L Q,P F L M,P D E F,N D E J],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a9,b9,y7,b R F,e Q T,u1,f1,b7,b0,f3,i B J,i A G,i D L,t2,e S R,a L L,g B Q,h7,d8,f F Q,j B L,e I E,i A B,f T J,i B E,e J F,c2,i A E,i J A,e A B,e I T,e J A,u5,j G J,u0,u6,j J E,j R D,j R F,d Q L,h0,h T F,f B O,e1]),
  ([N M O R,P I L Q],[a0,b2,a3,a7,a1,a6,a2,a5,a9,b9,l T J,m A M,m A R,d S O,b R F,u1,d9,b7,e2,d T Q,t7,b T O,i2,g B Q,z5,d8,e M O,f F Q,f J R,f M Q,j B L,a D T,a I B,a O M,a S M,c I R,c G A,z2,c7,c8,m A O,m A S,a D R,b F M,f S Q,j O M,j O O,g9,j G K,f T M,l D L,f T A,e R K,e K Q,f T I,i J A,h T D,j T G,l T L,c R I]), ([P F G I,P I L Q],[a0,a4,a6,a9,b9,l T J,m A T,f S Q,b0,j D S,l D G,j Q M,h9]),
  ([P I L Q],[a0,a8,a3,a1,a4,a5,a9,b9,m A T,m B A,e2,b0,l T F,b F J,e6,b I M,b F I,e Q L,c8,f L M,f M L,l D G,j Q T,h9]), ([P D F J,P F J K,N D E J],[a0,b3,a1,a4,a2,a9,a K E,h K G,b0,u7,y9]),
  ([P M O Q,P B G L,P D E G,P A D E,P E F K,P B L M],[a0,a4,a2,a5,a9,d9,b0,b G S,e G K,f G K,b J I,g I M,i B B]), ([P B D F,P I K Q,N I K R,P E I L,P A D E,P D E G,P G I K,P E F I,P E F K,P D F I],[a0,a8,a3,a4,a5,a9,f A O,x2,e2,b0,g T Q,a J E,m B E,a I Q,d R R,f G T,f I M,j J T,e J E,u4,e G E,c G B,h J B,e G T,a B Q,g M G,g I O,i I E,z3]),
  ([P D E L,P E F I,N I K R,P E I L,N D F J,P G I K,N D E F,N K Q R,P F J K],[a0,a8,a3,a1,a4,a2,a5,a9,d9,b0,h3,y9,i B T,u7,i D B,b I G,t6,d L I,c G G,c2,b I F,c O J,m B F,g0,e A G,e A I,z1,g K F,u4,i F A,z3,e O F,g O A,i I E,d R R,e O K]), ([P D E G,P O Q R,N I K R,P Q R T,N D F J,P E I L,P A D E,P G I K,P E F I,N K Q R,P E J K,N D E L],[a0,b2,a3,a7,a1,a4,a2,a L F,a L Q,f1,i E B,z3,i A I,g D Q,a S I,t6,d L I,d B K,m B F,g0,e A I,e A K,i I E,i Q G,e O K,a E F,g M S,g K G,h R K,c K R]),
  ([N B D F,N G O Q,N I K R,P D I L,P E L O,P O Q R,P G I K,P E G I,N K Q R,N D E L,N D F J,N F I J],[a0,a8,b2,a3,a2,g0,c J T,f1,h K F,h K I,d L I,c K G,i K Q,e M G,a D O,g M L,g J D,h S A,c K R]), ([P D F I,P O Q R,P G I K,P E G I,P E L M,N K Q R,P B D F,N D E L],[a0,b2,a3,a4,a2,a5,a9,f1,e2,b0,f A J,g S G,d L I,h E I,i K Q,f F B]),
  ([P O Q R,P B F G,P G I K,N K Q R,N F I J,P D F G,N I K R,N D E L,P D I L,N D F J,P D J K,P Q R T,P E I L,P A D E,P E F I,P E J K],[a0,a8,b2,a3,a4,a2,a9,a O G,m B I,h O E,l6,f1,b0,c2,h M S,e L L,f E F,f R J,m B J,g F T,m B K,u5,c7,t6,q7,e F A,g S L,g S O,d B J,c G A,i K L,j A T,e M G,g M M]), ([P B D F,P E F I,P M O Q,N I K R,P F J K,N B E L,P D F G],[a0,b2,a7,a4,a2,a9,g S F,j A E,f1,b0,l7,g S G,f Q O,t6,i A I]),
  ([N F G I,N D E F,N L Q S],[a0,b3,a8,b2,a3,a7,a1,a4,a2,a5,a9,b9,c6,b F J,c L T,f8,d J T,c D A,f1,b7,e2,b0,d B M,m7,j O E,b F I,j R J,d R O,h8,l B I,c8,c J R,d D K,d J G,d M F,f3,a E I,a R F,b D M,b J K,j R K,m5,d K B,m B D,m B G,g I F,h K I,l6,m B L,c K G,d8,e L T,f E M,i J M,m B M,g0,c J T,e A J,g J B,h K B,h M A,f Q O]), ([N D E L,P D F I,P F J R,N B D F,N L Q S,P F G I],[a0,b2,a3,a6,a2,b9,c6,c D A,h K E,f1,h8,f7,h K F,f3,j R K,b I G,j D I,b I A,d Q L,j R J])
]
private def rsB14 : List (List Lit × List Cid) := [
  ([P E F I,N D F J,N L Q S,N B D F,N D E F],[a0,b3,a3,a1,a4,a2,a5,a9,b9,c6,g0,c K A,m B O,f L E,c D A,g3,d9,i B F,b0,j R L,c J T,h8,j O T,h3,z1,m B Q,f3,d S L,c Q T,a F B,v7,e B A,e B B,j R K,l D G,a S R,e D Q,i B T,i F E,a T M,d O I,j E I,h M K,d Q L,f7,j D I]), ([N D F J,N B D F,N D E F,N L Q S],[a0,b3,a8,b2,a3,a1,a4,a6,a2,a9,b9,c6,a F J,g0,a E O,m B O,m B R,c D A,f1,b0,j O E,j R I,a G A,c L G,g R B,h8,l B I,c L B,a F T,d2,a F D,f3,z4,a F F,c K G,j R K,i F G,i F K,c K R,e B A,e B G,h K I,c M J,d O E,g R M,h R E,h Q K,e B K,e B L,i K O,i R M,d R F]),
  ([N D E L,N B D F,N L Q S,P F G I,P D F J],[a0,b3,a3,a7,a4,a6,a2,a5,a9,b9,c6,h K G,h K K,h K E,b7,b0,d B M,j O E,a O F,c E T,l B I,h L F,m B Q,w0,b E E,d M F,o7,j R J,f S J,c K O,d8,g J D,e L T]), ([P A B D,P D F J,N L Q S,P D E L],[a0,a3,a1,a4,a2,a9,b9,c6,c D A,a F B,v7,b0,m7,h8,q3,e D Q,z1,h M M,c Q I,b J K,j R J,d M F]),
  ([N B D F,N D E F,N L Q S],[a0,b3,b2,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,m B O,m B S,c D A,g3,d9,f1,b7,b0,j O E,m B T,h8,j O T,b G S,h3,l B I,y9,m D A,f3,d S L,a Q A,c E T,j R K,l D G,a O O,f J F,h J K,d Q R,b L F,d F K,i B T,b L E,m9,c I S,a J O,c Q D,i B Q,i B S,d O I,c I Q,d K R,e M M,g M J,g G B,i I K,d8,l D I,e G T,d O L,h I O]), ([P D E L,N D E F,N L Q S],[a0,b3,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,a K I,m B O,m D B,c D A,g3,d9,b7,b0,m7,j O E,f A D,h8,j O T,h3,y9,f B A,l B I,f3,d S L,q3,i T O,d2,j R K,l D G,c8,b L F,d Q R,i B T,b L E,t6,c S G,f A O,x2,i B S,c G E,c O B,h2,j D I,g4,d Q L,o5,j R J,e G K,c Q I,g I O]),
  ([P D F I,P E I K,N D F G,N K Q R,P B D F,N D E L,P D I L],[a0,b2,a3,a4,a2,a5,a9,t4,f1,f A O,x2,h L F,e2,b0,f A J,g S G,a J E,f B A,d L I,e F A,f E M,d R R,o5,g4,h2,c G O,g G D,g I S,h I R,a B Q,e G T]), ([N F L M,P O Q R,P F I K,N L O Q,N K Q R,N D F I,N D E F,P F G I],[a0,a3,a7,a2,o7,d9,d2,n2,h3,c7,c8,h L Q,i T O,d O E,i K L,j B F,e M G,g M O]),
  ([N G I K,P E F I,N F O Q,P D I L,P B D F,N D G J,P E L M,P O Q R,P F I K,N I K R,N K Q R],[a0,a3,a4,a6,a9,h0,d O E,b0,i K L,b E E,e M G,f F B,a D O,a G L,g S K,e1,g J D,g M K,c K R,h R R]), ([P G I K,N A E F,P E L M,N K Q R,N B E F,P F G I,N F O Q,N D E L],[a0,b3,a8,b2,a4,a2,a9,j D D,h K K,f1,b0,d B J,f K Q,h K I,c F L,c K G,e F A,g F R,g S L,u5]),
  ([P O Q R,P E L M,N D E F,N L Q S],[a0,b3,a3,a7,a4,a6,a2,a9,b9,c6,m B O,m D B,m D D,c D A,c E G,h4,b0,d B M,j O E,f A D,h8,c B S,o7,w7,l B I,f3,n2,g4,j R F,z4,h K T,h M R,h K J,z3,f O J,m D E,t6,m D F,t7,e L F,w9,b J O,m D I,h0,d O E,m D G,g R A,e1,e D E,g G F,c K R,h R Q,h R R,f O I,g M K,d R F,e M G,i K O]), ([N G I K,N B E L,N L Q S,N A E L,P M O Q,N D E F],[a0,b3,b2,a3,a4,a6,a2,a5,a9,b9,c6,m D B,m D D,d O D,c D A,e2,b0,j O F,h8,g S G,j8,f3,l D I,j R K,d Q S,b L F,t6,h0,b L E,g J L,x6,g S K,h J T,c I D,f M Q,h L O,d2,g J A,c I R,e1,j R J,h K J,d Q L,b M J]),
  ([P E L M,N D E F,N L Q S],[a0,a8,b2,a7,a4,a6,a2,a9,m B O,m D B,m D J,d9,f1,b7,b0,f A D,h3,d8,a J M,e L T,f E M,c2,m D K,i A E,i T O,f M Q]), ([N D E F,N L Q S],[a0,a3,a2,b9,c6,m D D,m D L,c D A,d B M,l6,q3,h8,w7,a R F,c Q I,d D K,j R J]),
  ([N D E L,N E L M,N L Q S],[a0,a3,a2,b9,c6,c D A,l6,q3,d B M,h8,w7,a R F,c Q I,d D K,j R J]), ([P M O Q,P F L M,P D E L,P D G I,N D G J],[a0,a1,a4,a6,a9,b0,e M O,f F Q,g J M,g T E,e1])
]
private def rsB15 : List (List Lit × List Cid) := [
  ([P E I K,P B E I,P D E L,P A D E,P O Q R,P I K Q,N L O Q],[a3,h I R,i I R,e G T,g M I]), ([N A B F,P O Q R,P F I K,P I K Q,P F L M,P A D E,P E I L,N I K R,P D E L,N L O Q,N E I J,P A E F],[a0,a3,a4,a9,g I E,a B D,b0,c F R,h F E,m D R,z3,g G E,g I O,h I T,a B Q,e G T]),
  ([P F L M,N D G J,P I K Q,P D E L,P D G I,P A D E,N E I J,N L Q S],[a0,a3,a7,a1,a4,a6,a2,a9,b9,c6,m D Q,m D D,c D A,b7,b0,d B M,m7,a B T,h8,d8,a B S,e K I,f3,h4,t4,j R K,t6,m D S,e F Q,g T A,g T E,z3,e1,i I R,e B A]), ([N J R S,P D G I,N L Q S,P I K Q,N D E G,N E L M],[a0,b3,a3,a7,a1,a4,a2,a5,a9,b9,c6,m D M,m D O,c D A,g3,q3,b7,b0,d J G,d Q L,i9,h8,j O T,b D M,c5,f3,d S L,m5,i D D,j R K,l D G,a K S,c G I,d D T,m D T,g1,d T S,e I K,e I L,g I L,e1,j B F,h4,d8,e G K,j B T,i4,d O I]),
  ([N G I K,N E L M,N L Q S],[a0,b3,b2,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,m D M,d O D,c D A,g3,q3,b7,b0,m7,j O E,v8,i9,h8,j O T,l B I,f3,d S L,d O E,j R K,b L F,h0,d D T,d F K,f A J,m9,m E A,j R J,b K T,c Q I,c S L,c Q B,g T A,d2,j A K,i D D,f F Q,f G D,g4,d8,o7,c B O]), ([P B F L,P I K Q,P G I K,P D E F,P F I K,P O Q R,P F L M],[a0,a8,a3,a1,a4,a9,b0,h E M,h E Q,f G I,f G T,j D D,j A T,e6,e Q I]),
  ([P I K Q,P F L M,P G I K,P O Q R,P D E L,N L O Q,N E I J,N I K R,P E I L,P D E F],[a0,a8,b2,a3,a1,a2,a5,v8,f1,i9,a E M,d D T,m E D,g T A,h7,z3,g T I,i I R,c F R,g M R,g M T,e O B,e O K,j D D,j A T,e6,e E A]), ([P A B D,P G I K,P D E G,P D E F],[a0,a8,b2,a1,a2,d T R,z9,f1,e6,e M J]),
  ([P F L M,P O Q R,P D E F,P G I K,P D E G,N E I J,P B D I,N K Q R,P F J K,P D E L,N L O Q,N I K R,P E I L],[a0,a8,b2,a1,a4,a2,a9,b9,m E E,v8,f1,j Q J,b0,d B J,d G T,z5,f B A,u0,g T R,e S O,e F Q,f G A,h7,g F Q,f F E,f8,e6,a M T,g F S,d B F,e G E]), ([P O Q R,N E I J,P E J K,P G I K,P D E G,P B D I,P D E L,N L Q S],[a0,b3,a8,b2,a3,a7,a1,a4,a2,a5,a9,b9,c6,m D D,c D A,c E G,h4,m5,i E J,d9,f1,b0,j O E,i9,h8,c B S,o7,a K B,h3,l B I,f3,c T E,j R F,d D T,m E G,g1,i T O,y0,g T L,e6,j B F,z8,d G T,i T L,e S O,e G E,h7,g F S]),
  ([N F L M,P M O Q,P F J K,P D E F,P E J K,P G I K],[a0,a8,a1,a4,a2,j A F,d9,g1,h3,g T L,i T O,f G K,e6,l7,z8]), ([N E L M,N L Q S],[a0,b3,a8,a3,a7,a1,a4,a2,a5,a9,b9,c6,m D M,m D O,m E B,c D A,d9,q3,b7,b0,i9,b K O,h8,h3,a S E,i D B,d E G,c L I,c2,d F I,a E R,m E F,j R J,f D A,d J G,a Q F,b D M,u5,m E I,d8,m E J,f F Q,j B L,g S T,e Q J,i B E,i A B,f T J]),
  ([N E F G,P D E G,P G I K,P E I K,N K Q R,P B D I,P F L M,P A D E,P G L M,P E J K],[a0,b3,a8,b2,a3,a7,a1,a4,a2,a9,i A B,e6,i D F,f1,b7,b0,f F E,f T J,g F Q,d8,e F Q,f T T,u0,d B J,i I E,j D D,h E K,y6]), ([P G I K,P D E F,P F I K,P E I K,N K Q R,P A D E,P E J K,N D E L],[a0,b3,a8,b2,a3,a7,a1,a4,a2,a9,j5,h K K,d9,f1,b7,b0,g1,h3,i A E,c2,a L F,m E F,i B D,u5,m E L,e I D,e I E,e I F,g F S,j B L,e G E,d8,g T R,j F A,d B J,i G J,j A T,h E O,m3]),
  ([P A B D,P O Q R,P I K Q,P D I L,P E L M,N I K R,P O Q S,P Q S T,P E I K,P D E F],[a0,a3,a1,a4,b B Q,d T S,e A A,e A D,i D L,i G J,i Q A,e O B,a E D,g M Q,g J Q,h R K,c K R]), ([P O Q R,P D E F,P A D E,P E I K,P I K Q,P E L M,P F L M,P D G I,N D G J,P D I L,N I K R,P Q S T,P O R S],[a0,b3,a3,a4,a6,a9,e I J,c E D,b0,i A G,m E O,e1,g S K,e F A,h E L,c F R,f G I,h I R,i G J,e G T,g M F])
]
private def rsB16 : List (List Lit × List Cid) := [
  ([N L Q S],[a0,b3,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,m D M,m E K,b O O,c D A,g3,b7,b0,d B M,d R Q,j O E,i9,h8,j O T,y9,a Q T,l B I,f3,d S L,j5,w7,a M B,j R K,i A G,y7,z3,d D T,h7,c Q I,g1,m E M,j R J,h0,d O E,d Q L,c5,h K J,m E Q,d8,f E M,i J J,g S K,e A B,e1]), ([P F L M,P I K Q,P E I K,P M O Q,P E I M,P D E F,P L M Q,N A B D,P O R S],[a0,b3,a8,b2,a1,a4,a6,a2,a9,b9,c6,e9,b J S,f J A,b B Q,v8,e S Q,d9,f1,b0,g2,b K I,i A G,m5,a E M,h3,e M O,f F Q,g B F,g B I,j B L,b K G,c Q I,a L L,g T I,t9,e Q J,e R K,u5,c F R,g B M,j J M,i A A,i J F,u0,a B E,e E G,f T J,d B Q,g9,e G D,i B D,f3,h F T,g J S,i O O,j S D,c L I,d Q L,i A E,h T F,h0,e1,g T E]),
  ([P I K Q,N A B D,P M O Q,P O R S,P E I K,P D E F,P E I M,P L M Q],[a0,b3,b2,a3,a1,a4,a2,a5,a9,b9,c6,e9,m E S,b B Q,e S Q,d9,f1,i9,e2,b0,g2,d2,m5,g1,h3,b I B,j4,a S G,m8,a K B,j5,e R B,e R D,j1,e Q S,d Q T,a S F,a O G,g7,j B T,a S J,a S T,h7,u5,m E J,g I L,b A I,e G K,b A J,x1,t1,h D K,i D R,i G B,c G A,j F T,j G A,e F T,t9,d O I,g9,j I L,i K D,f3,j S D,j F I,d Q L,h0,h T F,h B D,e1]), ([N A B D,P E I K,P D E F,N K Q R,P O R S,P M O Q,P E I M,P L M Q],[a0,b2,a4,a2,a9,m E T,b B Q,f1,b0,c J J,d B J,d L I,d O E,g G S,b G L,f D K,m E J,h M Q,f F Q,u5,u0]),
  ([P E I K,P M O Q,P O R S,P D E F,N K Q R,P L M Q,P E K M],[a0,b3,b2,a1,a4,a2,a9,b D A,d9,f1,b0,m F A,h3,d T S,e A B,i A G,i A R,i J F,i J J,e M O,g B I,g J M,g K E,g9,l6,g G L,c L A]), ([P A B D,N M O R,P M O Q,N E F Q,N A F L,P Q S T,N A F G,P D E F],[a0,a8,b2,a1,a6,a2,a9,c6,e9,c D F,d S O,e A E,z9,g J M,d9,d R F,i J J,i S B,c2,j O J,l6,h R A,h R B,g K D,q6,d Q F,c L E,a R G,h L J,g K Q,g J R,i J E,c L A,w6,j K K,a Q R,c K I,y8]),
  ([N D E L,N G I M,P M O Q,N M O R,N B F L,P Q S T,N G L Q,N E L M,N A B D,P G K M],[a0,a8,a6,a2,c6,e9,a M G,h L K,d9,l6,c R S,c F G,j O J,c F J,i G R,g T E,q6,a L F,a Q L,h A E,c2,w6,b8,g T G,i K G,h A B]), ([N D G I,P D E L,P F Q S,P Q S T,N M O R,N B F L,P M O Q,N G L Q,N G I M,N A F L,N A B D],[a8,a1,a6,a2,c6,e9,a Q L,l Q J,c T S,h L S,g7,w6,g T J,j O J,c F J,i K G,q6,d J B,h A B,h A M,h L R,g T G,g K A,c2,i A T,g S T,m2,i G R,g F Q,c R S,e G D,g K K,h G E]),
  ([N E I M,P F L M,P M O Q,P F Q S,N M O R,N A B D,N E L M,P G K M,P F G I],[a0,a1,a4,a6,a2,a5,a9,c6,e9,d I I,d J Q,o4,d9,g2,f T A,g A M,e M O,f F Q,j O J,t9,d J B,d Q F,f T Q,b D O,m F E,g T B,m F F,m D Q,a K S,h L B,i B I,g T A]), ([P F L M,N E I K,P M O Q,P G K M,P D E F,P L M Q,P O R S],[a0,b3,a8,a1,a4,a2,a5,a9,b9,c6,e9,b J S,b B R,b O O,d9,i9,e2,b0,g2,b K I,j O I,j O J,e M O,f F Q,g B F,g B I,j B L,b K G,a D T,t9,d J B,m A O,e R K,g B M,x7,a D R,b F M,i J J,g T B,m F D,f T J,m F G,b D D,i J F,g T A,d O I,g9,h7,z3,y7,f3,i B E,j S E,g K B,i J B,c2]),
  ([N B F L,P D J M,N F L M,N A B D,P E K L,P D E F],[a1,a2,h A K,g S S,g T D,c F J,g1,a L T]), ([N E J K,P Q S T,P L M Q,P I J R,N M O R,P M O Q,N F I J,N E I J,N J K R],[a1,b9,c D F,b D M,y7,d J G,l0,l T K,d I K,j S D,h B K,f I K]),
  ([P B L M,N D E G,N E I K,P I J R,N I M Q,P K R S,P D E F,P E F L,P L M Q,P Q S T,P M O Q],[b9,e9,a J G,f I K,e G S,j S D,j S E,g I L,d Q L,c G I,i M E]), ([N B L M,P K R S,N I M Q,P Q S T,N F L T,N E I K,N M Q R,P E I M,P D E F],[a1,x1,h B K,o9,z3,j I L,j S E]),
  ([P Q S T,N M Q R,P D E F,P L M Q,P M O Q,N E I K,N F L M,N M O R,P B F L],[a0,a8,a1,a6,a2,a5,b9,e9,d M M,b B R,d2,i9,f G G,a S E,m8,j B T,d I I,d O I,g9,d E G,f3,m F K,g1,m E J,j1,g T L,f G K,l7,z8,e6,j B M,m F M,f I K,h1,j S E,m9,d F K]), ([N M O R,N A B D,P D E F,N O Q R],[a0,b2,a7,a1,a4,a2,a5,a9,b9,c6,c D G,d S O,d9,b7,d T Q,g2,d R F,b T O,d J K,d Q R,d8,b T T,b D T,j O J,m F B,q6,d J B,m F I,m F J,m F O,t9,f I E,g A M,x1,h B L,g9,d E T,y7,j F T,g1,e R D])
]
private def rsB17 : List (List Lit × List Cid) := [
  ([P E J K,P M O R,P O R S,P D E F,N F L M],[a0,a1,a4,a2,a9,g1,b0,e R D,u3,j G A,x1,i D S]), ([N D E G,N F L S,N I M O,N A L M,N B L M,P B D J,N D J K,N E F I,N O Q R,N Q S T,P J K Q,N F L T,N E F M],[a0,a8,a4,a6,a2,a5,a9,c6,e9,d R R,c2,g3,j O A,g2,b K I,a R L,t9,b J S,j F B,j F T,j S O,i D O,d D G,d Q I,d O Q,i D Q,j F M,c Q A,h E B,h2,j J Q,g L J,h D J,c F T]),
  ([P F G I,N F G O,P B D J,N O Q R,P O Q S,N B L M,P G I M,N F L S],[a0,a4,h D J,j F D,g3,h D T,j T A,d D G]), ([P E F L,N Q S T,N O Q R,P D E F,P B D I,P B D J,N B L M,N I M O,N A L M,N E J K],[a0,b3,a8,a7,a1,a4,a6,a2,a5,a9,c6,j5,d R R,i8,v5,v8,e R D,j1,g T L,x1,g3,h D D,i9,e2,b0,j O F,g2,x5,x2,z6,f G K,d T J,c A F,d T L,t9,a O L,a O F,j F K,c A E,j F T,n2,b A A,g6,a T T,d F E,m9,h B J,d F L,b B I,d G Q,j F G,m F T,e6,z8,e Q L,l7,j E G,c T F,t3,j Q I,l E I,j E M,e G G,f D F,g F S,j S O,m2,d J E,h O O]),
  ([P E F G,N F L S,N E J K,P O Q S,N D F I,N O Q R,P D E F,P L S T,P B G L,N D F J,P F O Q],[a0,a7,a1,a4,c S R,v5,z8,e Q M,g Q T,g3,f G Q,j E G,j G M,e G G,f D D,j S O,g F S,d J E,m2,h Q D]), ([P G I M,P A D E,N A B F,P D E I,N B L M,P F G I,P B D G],[h D J,i4,g F Q,a K Q]),
  ([N F L S,P B D G,N B L M,N I M O,N A L M,P O Q S,P B D I,N O Q R,N E J K,P D E F,N G L M,N E F L,P M O S],[a0,b3,a8,a7,a1,a4,a6,a5,d E R,i O I,i O G,i8,v5,v8,x1,g3,c S B,j F S,x2,a T S,a M K,a O F,d F E,h A O,m G B,e6,f S T,j S O,d J E,d Q I,b D R,i D K,h B L,m2,y7,j Q I,f D I,j F M,a L S,h E A,g L J,m G D,d F L,j J Q,e J D,c Q A]), ([N G I M,N E F L,N O Q R,P L O R,P O Q S,P B D G,N I M O],[a0,a1,a4,a6,c B Q,d A E,d F L,g3,j J Q,f B Q,g T E,m9,j S O,f G B,c Q A,d Q I,i D K]),
  ([P L S T,P B G L,P O Q S,P F O Q,P D E F,P A D E,N B L M,P G I M,P D E G,P F L S,P B F L],[a8,a B T,e F S,e K M,g F Q,h D J,f8,e6,a O B,g F S,j E G,e G G]), ([N J O Q,P G I M,P D E F,P M Q S,P O Q S,P D E G,P F L S,N A B D,N O Q R],[a0,b3,a8,a3,a7,a1,a4,a2,a5,a9,c6,e9,c E E,d D G,d J E,d S K,f5,v5,j M S,e R D,b7,b0,b D K,l B E,c B R,z6,u3,g B I,g D K,b E A,b E B,a R J,b D S,b K D,g1,h B M,m F J,h B L,e R G,a L T,m2,y7,d F E,c F J,h8,h A Q,f G S,h5,l E I,t3,f T E,j A M,e6,a R T]),
  ([N F G I,P I L S,P Q R T,N D F J,P L M Q,P M Q S,N G L M,P D E F],[a0,a8,a1,a2,a5,a9,e6,e2,z8,e Q L,e Q M,l7,j E L,j G M,c T F,l E I,t3]), ([N Q S T,N A B D,P D E F,N O Q R],[a0,a8,a7,a1,a4,a6,a2,a5,a9,b9,c6,f5,v5,v8,g3,d9,b7,b0,j O F,g2,c D J,b G S,z6,c B I,d T J,c A F,d J M,d Q T,d T L,t9,d6,c D K,h9,b E B,b M S,e O M,f I E,f K G,g A M,g B F,g D I,h B M,h B S,h M Q,e7,u5,a L T,c F J,m G A,i A Q,a K T,c F G,m G E,m G F,i A M,c2,m G I,f D J,j S O,m G J,f S T,f T E,l E F,l E I,d D J,j Q G]),
  ([P D E J,P J O Q,P Q S T,P G J O,N B F G,N F I J],[a1,a5,a9,e9,g R I,z2,e2,j B Q,a I B,f G G]), ([P J O Q,N E F L,P D E G,P Q S T,N G L Q,N J O R,N B F G,N F I J],[a8,a1,a6,e9,b K Q,e R R,d G D,e5,c R J,i F R,i G Q,f G G,g S T]),
  ([P F L S,P D E G,N B F G,N A B D,P D E F,N O Q R,N G L Q,N J O R],[a0,a8,a1,a4,a2,a5,a9,b9,e9,f5,m G K,c L T,v8,e R D,d9,b0,d S L,c D D,b F R,u3,g B I,g E Q,c D B,f T R,h B J,g1,d2,f B I,b B K,m G M,h L Q,b B J,d D G,d J E,c F J,a R J,b D R,h A K,h B L,e F S,m2,g F Q]), ([N D E J,N F L S,N O Q R,P B D J,N E G M,N D G I,N A L M,P F G I,P D E G,N B F G,N I M Q,N E J K,N J O R],[a0,a3,a5,b9,e9,m2,y7,c R J,b F R,d S L,b K I,g F Q,t3,j Q I,g L J,f T S,j B O,i I B,l3,d D G,j F O,h E B])
]
private def rsB18 : List (List Lit × List Cid) := [
  ([P D E G,P G I M,P F G I,N O Q R,N A B D,P D E F],[a0,a8,a7,a1,a4,a6,a2,a9,b9,c6,e9,b F T,f5,m G K,b K R,a E S,g3,o4,b7,b0,g2,c D D,e R S,f T Q,c A F,d J M,c D B,h9,b E B,f S T,e O Q,u3,f T R,g B I,j S Q,h B J,h B M,i4,h D J,d2,e7,d G D,b B K,m G O,a L T,b B J,b K I,c F J,j B M,m G Q,h B L,e5,b D R,d J E]), ([P G I M,P F G I,N O Q R,P D E F,N A B D],[a0,a8,a3,a7,a1,a4,a6,a2,a9,b9,c6,e9,f5,m G K,m G R,b K R,g3,b7,b0,g2,c D D,c2,c A F,d J M,d Q T,c D B,v9,h9,b E B,f Q D,b A R,b B B,e O Q,u3,g B I,j S Q,x1,h B L,h B M,h D F,i A M,e7,c R J,e R B,e R D,a L T,y7,j B M,j G A,c F J,j Q I,t3,i D R,j G B,c F Q,i G D,i G E,g L G,d D G,h D R]),
  ([P G J O,P E G J,P O R S,P M O R,N F L M,P D E F,N J M O],[a0,a1,a4,a9,b M O,b0,i A O,u3,e R D,x1,j G A,i D Q]), ([P F L S,P J O Q,P E J L,N J O R,P Q S T,P D G I,N G J R,N A B D,N D E G,N F L M,P G K M,P D E F],[a0,a3,a1,a4,a6,a2,a5,a9,b9,c6,b T J,c Q B,e R D,d2,b0,d S L,f5,a T A,i A O,i A Q,b T G,e O Q,d E I,a L A,c G J,c Q D,d A R,a K T,b M K,c F G,h8,g R K,g T E,g L J,f G F,i F R,c R J,g G G,g I Q,h I B,e G R]),
  ([P D E J,P L Q R,P F J O,P J O Q,P A D E,P E J L,N A B F],[a3,g I Q,g G G,e G R,h I B]), ([P F G I,N A B D,P D E F,N O Q R],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,e9,f5,m G K,m G S,g3,o4,b K Q,d9,b7,i9,b0,g2,c D J,c D D,b G E,c A F,d J M,d Q T,j O J,c D B,e Q Q,h9,b E B,b M S,f S T,e O Q,u3,g A Q,g B I,j S Q,x1,h B M,d A E,d F L,j J Q,d2,e7,d E I,l5,m9,c I I,b B A,c Q A,m G T,b M Q,d A T,d Q I,m I A,b K I,j G A,i D R,a K T,c G J,c Q D,c F G,b M K,g R K,h8,g L J,a B D,m I B,c F S,c R J,h G T,i F R,e G R,g I L]),
  ([P J O Q,P A B G,P L Q R,P D E F,P E J O,N F L Q,N F G L,P F J O],[a1,i F R,j A Q,g T L,e G F]), ([N D E J,N D F I,P I O Q,P Q S T,P B D J,N G L M,N O Q R,P L Q R,P D E F,N A L M,P G I M,P E F G,N E J K],[a0,a8,a3,a7,a1,a4,a5,b9,c6,e9,a K B,m2,b K S,c S R,d T R,z8,e Q K,e Q L,e Q M,g3,g2,c D D,g F S,b G S,f5,j E S,c A F,c D B,g L K,j D R,h9,j G M,j S Q,c R J,c T J,m I E,d D G,a R J,h E D,h A Q,e G F,e G G,j A O,j L A,c S T]),
  ([N A B D,N O Q R,P D E F],[a0,a8,a3,a7,a1,a4,a2,a5,a9,b9,c6,e9,f5,m G K,m I D,v8,g3,d9,b7,i9,e2,b0,g2,c D J,c D D,b F J,e6,l Q J,b G S,m A O,c A F,d J M,c D B,b F I,z8,e Q L,e Q M,e Q R,j B L,h9,b E B,j G M,e O Q,u3,g D K,j E T,e7,j S Q,x1,h B M,x2,h B S,l7,d E I,b A A,a L T,c T F,a T T,c F J,h8,j Q I,m I F,z2,h B L,h A R,b D R,f G S,d J E,j A Q]), ([P D E J,P O R S,N J M O,P A B F,P A B D,N F I J],[a0,a1,a4,a2,a9,e A S,g G O,b0,d J B,g M E,e O Q]),
  ([P A L M,P M O Q,P J K R,N F L M,P O R S],[a0,a3,a4,a5,a9,c6,a E A,b0,h8,a E B,e O Q,e O A,g9,j B T]), ([N M O R,P M O Q,P A B D,P D E F,P J K R],[a0,a8,a3,a1,a4,a5,c6,g9,d T R,e A B,g2,h8,e M M,g A M,j B T,e6,t9,e O A,a D R,m F D]),
  ([N A F L,N J O R,N O Q R,P D E F],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,m I G,v5,d9,b7,e2,b0,d S L,g2,d T R,d T S,e A D,g F M,g J M,d8,a D T,z6,g E I,d J M,d Q T,e6,g J T,j O J,c A E,b E B,b M S,a D R,m F B,z9,m F I,c2,d2,l K R,g K D,i A M,g G M,h8,m I K,c L D,i O T,g A Q,h Q T,j J Q,d Q I,c I K,m G T]), ([N G I M,N E G J,N I M O],[a1,a4,a6,d F L,j J Q,m9,c Q A]),
  ([P G I M,P A B D,P F G I,N A L M,N F L M,N E F L],[a8,a1,g M B,i A M,z9,c2]), ([N O Q R,P D E F],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,m I G,v5,g3,d9,b7,b0,g2,a B A,d T R,d T S,e A D,g F M,d8,z6,c A F,d J M,d Q T,e6,j O J,c A E,h9,b E B,b M S,m F B,m F I,g1,d2,m I I,y7,c R G,h8,m I J,m I K,g L I,m I O,g A Q,d F L,m I M,i O K,m G T,j S Q,d Q I,c L O,m I L,i F R,e O A])
]
private def rsB19 : List (List Lit × List Cid) := [
  ([N F L M,P E J M,P O Q R,N E F L,N D E J,P E G J],[a0,a3,a7,a2,d E J,i A O,g1,j4,i5,d Q E,o7,i D M,g B Q]), ([P E G J,N E F L,P O Q R,P I M O,P A B D,N E F S,N E F T,N E F M],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,b9,e9,i A F,i A G,b A G,g F E,b K Q,d9,b7,c B T,l5,i O K,d E S,f Q B,b A M,b B A,j S K,j Q L,z1,e A R,z5,c Q G,j S M,j S R,c R I,m I R,b J M,g B Q,o7,q0,g4,d Q K,j0,l D D,g A S]),
  ([N D E L,P I K Q,P A B D,P D E F,P K R S,P O S T,P D J K,N L O Q],[a0,a7,a1,a2,m I Q,c R O,d B K,d R K,o7,e A E,l6,w7,i S A,j R E,j R F,i1,z3,m E O]), ([N K Q R,P K R S,P F L O,P A B D,P D E F,P I M O,N G I K],[a0,a3,a7,a1,a2,m I Q,d O E,a B A,e A D,b7,g B Q,d I D,o7,z1,n2,h L D,e E T,i O Q,u6,m I T,e B A,g J M,i I R,e M T,c L L,j R F]),
  ([P F L O,P A B D,P D E F,N G I M],[a0,b3,a3,a7,a1,a4,a6,a2,a5,a9,b9,e9,m I Q,l Q J,d T S,e A D,g3,d9,b7,b0,c B T,g B Q,i A G,b Q I,h3,j4,f S S,d I D,o7,x9,b L B,d O G,j Q L,z1,e A R,c Q G,i5,i A T,i O K,j S R,b T B,f3,m J A,b T T,j0,g A T,i O Q,c Q Q]), ([P A B D,N G I M,P D E F],[a0,a8,a3,a1,a4,a5,a9,l Q J,m I Q,m J B,d T S,d T T,e A D,e A E,b0,d E M,i D L,j4,e O T,d E S,d O G,g O E,b I R,g O D,m I S,g G O,g B D,a D R,i5,z9,c2,c Q A,i D J,w5]),
  ([N E G I,P L O Q,P D E F,N G I M],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,m I Q,d F L,d F M,d F O,l Q J,m J D,d F F,i A T,b7,b0,j O F,f I M,g B Q,g A L,g A T,a J E,h F D,t7,j A K,d J J,c A A,m6,c G A,z2,h B M,z5,l E K,m2,a L T,j F L,f S T,c F J,e F S,e I M,j S M,h A K,c R I,d D D,i D M]), ([N E F L,N F L O,P O R S,N B F I,N A B D,N I O Q,N D E K,P E G I,N F L M,P G K M],[a0,a3,a1,a4,c O L,i D J,i A Q,g R E,g3,i D L,j A K,m I G,a K T,z2,g F A,c F G,i5,g R K,w5,d A S,c Q A,i D K]),
  ([N G J K,N D I M,N I M R,N A B D,N I L S,N B F I,N F I J,N J Q R,N F O Q,N E F O,N K Q R,N D E G],[a0,a1,b9,g4,c Q A,z2,i G K,i G G,y7,d B A,j S L,g R K,d R A,c F G,h T G]), ([P L O Q,N G I M,P D E F],[a0,a3,a7,a1,a4,a6,a2,a5,a9,b9,e9,l Q J,m I Q,m J D,m J E,v8,b7,i9,b0,c B T,c E G,e O T,f I M,f K M,g B Q,m9,j4,f Q B,c E F,a J E,h E R,h Q M,t7,j A K,d J J,d O G,y2,j Q L,x1,u5,d D Q,h B M,b I T,h F D,z5,d E S,h F B,g B D,c G A,h E S,m J F,g O B,e R D,j1,j F B,j F J,j F L,j G D,j S R,u6,j0,d A G,j I F,m J G,z0,j K F,e1,f3,h B E,h E T,d B D,j K O,i G I,c Q D]),
  ([P E F L,P K R S,N D E G,P B D G,P G K O,N G I M,P D E F,P A D E],[a0,a3,a7,a4,a2,a5,a9,c6,l Q J,m I Q,m J I,a B T,e I K,e I M,e I O,g I L,g3,b7,e I I,b0,h6,j B G,b O S,j4,v2,d A F,d O L,j A I,d O G,j G B,b I S,e K G,j F J,e I Q,u6,j0,j I F,d O E,j B F,t6,j R F,e G Q,h E T,h F A,j K O,d B D,c Q D,i G A]), ([P B F L,N E F L,P F L M,P A D E,P O Q R,N L O Q,N E I J,P A E F,N E F I,P K R S,N G I K,P F L O],[a0,a3,a7,a4,a2,a9,e9,a B R,d B K,d I D,o7,b7,b0,e F Q,e K I,f F S,t4,u6,j0,f G E,d O E,j R F,j R E,t6,i1,m D S,f G G,w7,i F M,z3]),
  ([N D G I,N I L S,N J K Q,N G I M],[a3,a2,d A F,b S Q,h L S,b Q L,n2,j S S]), ([P K Q R,N I L S,N A B D,P E I L,P D G I,P D E F,P I M O],[a0,b2,a3,a7,a1,a4,a6,a2,a5,c A Q,j S S,b Q T,v8,j S K,f1,b7,b I T,c A O,j0,b I S,j S L,f F M,g A S,j F J,m0,f B K,l D D,e R D,i B O,h M J,l K R,u5,f F S,g T A,g T E,u0,c Q G,e1,j S R,h S D,d Q K]),
  ([N I L S,N D E G,N G I M,P D E F],[a0,b3,a3,a7,a1,a4,a6,a2,a5,a9,b9,m I Q,m J D,m J I,d9,i9,b0,j S T,d I D,o7,h3,j4,v2,m J L,b L B,d O G,b I S,m J M,m0,b T E,c J M,d I L,g4,i B O,f3,g K O,m5,b M G,i B M,b M F,a K S,c G I,e1,g T E,m J J,d E M,g1,m J K]), ([N G J K,N J Q R,N M O T,N J K Q],[a0,a7,a2,q0,g4,b7,d Q K,l B Q])
]
private def rsB20 : List (List Lit × List Cid) := [
  ([N D E G,N G I M,P D E F],[a0,b3,a3,a7,a1,a4,a6,a2,a5,a9,c O T,l Q J,m I Q,m J D,m J I,m J O,v8,d9,b7,b0,c E G,d I D,o7,b R G,i O K,j F B,h3,j4,c E F,e S S,f6,e R D,b L B,d O G,d E M,i A G,g A Q,j J J,f B E,c Q G,i2,j J L,j O Q,m J Q,h K L,e1,f B Q,d A A,h L S,j O R,n2]), ([N G I M,P D E F],[a0,a3,a7,a1,a6,a2,a5,e9,l Q J,m J I,m J R,c B T,o7,m9,f S S,d F M,i A T,j Q L,g A T,d I L,b T T]),
  ([P F L M,P D E G,N J K Q,P D E F,P M O S,P E J L,P M Q R],[a0,b3,a3,a1,a4,a9,g B L,b0,f F S,j E R,g S T,g T B,e Q L,d G G,i5,f T K,i A B]), ([P E J K,N F L M,P D E F,N E G I,P K Q R],[a0,b3,a8,a3,a7,a1,a4,a2,a5,a9,m I Q,d F F,f R R,m5,g1,b7,b0,c E G,h3,a K B,e R D,g T L,j0,c E F,c T E,f G M,j F J,e7,l7,j Q E,z8,d F J,e6,i T O]),
  ([P D E G,P E I L,P K Q R,P D E F,P E J L],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,a9,c6,m I Q,n6,a E S,b K Q,m9,b7,b0,j O F,e R R,d F G,j0,j4,l B K,d G A,c D T,f D A,g D F,a Q F,b T T,m J T,d2,m K A,b D L,i5,a L K,z2,e S S,f F M,j S K,j S R,d I G,d J F,h B K,l D D,f I J]), ([N Q R T,P D G I,P M O S,P D E F,P E F L,N D E G,N D F I,N L O Q,N E L O,N J Q R],[a0,a7,a1,a4,a2,a9,m J S,d Q K,o7,d T S,g S B,b0,i I O,q0,f D L,c G I,h M O,g I L,e1,e G M,i4]),
  ([N F L M,N L O Q,P K Q R,P D E F],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,m I Q,m J S,b O O,n6,d I D,j M S,v8,d9,d2,f1,b7,i9,b0,b B S,l B G,h3,j0,a S G,d D Q,j4,m K B,d E F,a J L,c2,f8,i A M,i T O,j5,e R D,j1,e T J,j F B,j F Q,j S R,j S S,d A A,d D S,f A J,m K D,l D D,f I J,j I K,x1,d E S]), ([P Q R T,P E J K,P D E F,P F L M,P K Q R],[a0,a3,a7,a1,a4,a2,a9,b7,b0,j0,l B Q,g B K,j J K,l D D,f6,i O R]),
  ([N L O Q,P K Q R,P D E F],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a9,m J S,m K E,b O O,n6,l B F,d I D,d R K,v8,f1,b7,b0,e Q T,b B S,c E F,f B B,j0,i A G,m K B,g B I,e M R,f F S,c2,b T O,g T A,g T B,f Q F,i A E,b T T,c Q G,i5,j Q E,g B L,j Q D,m K F,d A A,d Q K,g T E,q0,h K L,e1,e A D,g J M,i O S,c R L]), ([P K Q R,P D E F],[a0,a8,a3,a7,a1,a4,a2,a5,a9,c6,m I Q,m J S,m K G,n6,g3,d9,b7,i9,b0,j O F,c E G,f I M,f S J,g B Q,g D Q,b G S,h3,j0,j4,l B K,c E F,a J E,i F J,t7,j A K,b O A,e Q R,d J J,x1,d D Q,d E F,h B M,d E S,l7,b K L,z8,b K M,e6,e R K,f T B,i T O,b Q J,d I G,d J A,h B K,h B L,h7,i5,g1,e7,d T S,e I M,e I O,j Q D,j Q E,j F Q,j F R,j I K,d A A,a T F,l D D,i4,d Q K,e1,h Q Q]),
  ([P J K Q,P D E F],[a0,a8,a3,a7,a1,a4,a5,a9,m I Q,m J S,o7,b0,g B Q,g D Q,j4,o5,i T T,j A J,z8,e6]), ([P L O Q,P D E F],[a0,a8,a3,a1,a4,a2,a5,a9,b9,m I Q,m J I,m K I,m K J,d9,i9,b0,e O T,f I M,f K M,f S J,g B Q,g D Q,b T E,d I L,w0,g4,d S F,h3,j4,a E J,a J E,h E R,i F J,t7,f3,i D I,i D L,j A A,h Q L,x1,g B D,d T S,e R D,j1,z8,d E S,e1,j G D,e6,i A L,i4,i T O,j A J,d A I,h0,d I G,j F E,w4,h B K,j F F,j I K,h7,d G K,l A L,g L M,j6,c2,i G F]),
  ([P O S T,N F L T,P M O S,P D E F],[a0,a1,a4,a9,j I K,m K I,m K J,b0,d I L,f I J,i D S,x1]), ([N D G I,N O S T,P Q R T,P F G I,N F L S,N G I Q,P D J K],[a4,j6,h Q B,l A L,j F E]),
  ([P E F L,P M O S,P D E F],[a0,a8,a1,a4,a6,a2,a9,c6,j5,m J S,m K I,m K J,m K K,d T S,y0,e R D,j1,g S B,g T L,b0,n2,w0,g4,d S F,h6,m K L,y9,f D L,f G M,i D D,h M O,l7,e1,z8,e6,j B D,m K M,i4,e G M,g I L,c G I,m9,d F Q,d F S,f B T,l A L]), ([P A B D,P M O S,P D E F],[a0,a1,a4,a2,a9,m K I,m K J,m K O,e A D,b0,n2,d I L,i O S,g1,l6,e M R,g J M])
]
private def rsB21 : List (List Lit × List Cid) := [
  ([N F S T,N D G I,P E G I,N E F O,P Q R T,N I M O,P O Q R,P F L M],[a0,a4,a9,j J O,b0,i G F,j J K,j6,j T R]), ([P M O S,P D E F],[a0,b3,a8,b2,a7,a1,a4,a6,a2,a9,c6,m I Q,m J S,m K I,m K J,m K K,m K O,m K Q,f1,b0,d I L,g4,d S F,h6,d I D,d R L,i A G,m5,g1,i A F,a L L,e M R,f F S,g B K,j E R,j G E,a K S,u5,g T A,c E L,e Q L,e R G,e1,u0,h7,i1,e6,i A B,g T E,d B J,f T B,f T K,d A I,b Q R,i B E,b Q Q,g K B,c2,m K R,e J B,i O L,i O M,l A L,j6]),
  ([P F L O,P L O S,P I M O,P D E F],[a0,b3,a8,a7,a1,a2,b K E,m J S,m K I,m K J,m K K,m K S,b7,b K D,d I L,u6,e R G,f G E,j G S,i E T,e Q M,c2,i A B,g S T,f T O,d G J]), ([N F L O,P E F G,P D E F,N E I J,P G L O],[a0,b2,a3,a7,a1,a4,a2,a5,a9,b9,a J Q,m I Q,m K I,m K J,m K K,m K S,b G I,f1,b7,i9,b0,e S A,b T E,d I L,d E M,u6,f3,i B E,g T L,a I R,e G E,f G R,f G T,g F S,j R F,h7,d D T,e S O,j A T,d G T]),
  ([P E F G,P I M O,P D E F],[a0,b3,a8,a7,a1,a6,a2,a5,b9,a J Q,m I Q,m J S,m K I,m K J,m K K,m K S,v8,d T R,e Q F,z8,e Q M,g Q T,b K Q,b7,b T E,c J M,d I L,w0,d B K,d I D,f A O,b F I,d K T,f B S,e R R,u6,f3,f A T,b A F,a O G,m L A,u5,y0,j G S,g1,j R F,t6,h0,m E G,w7,g I F,z3,m E M]), ([N E I K,P I M O,P D E F],[a0,b3,a8,a7,a1,a2,a5,b9,m I Q,m J S,m K I,m K J,m K K,m L B,b B R,b I T,d G T,b T E,d I L,g4,d B K,d I D,e6,b I S,f3,m5,j A J,m0,y0,m K T,i B M,g1,j R F,a K S,z3,w7,z1,m E E,e1,h0,f B S]),
  ([P G I K,N E I J,P D E F,N I K R,N A F G,P E I K,N E F L],[a0,b3,a8,b2,a7,a1,a2,a5,m I Q,m K I,m K J,m K K,b B O,f1,i9,w0,d I D,m5,g1,e S O,i A E,d D T,a L L,h7,c2,m E M,z9,m E G,u5]), ([P I M O,P D E F],[a0,b3,a8,a7,a1,a2,a5,b9,m J S,m K I,m K J,m L B,m L D,b I T,b T E,d I L,g4,e6,b I S,f3,m5,e M K,j A J,m0,y0,m K T,i B M,i B O,j R F,a K S,m L E,h0,m J A,f B S,e1]),
  ([N G I K,P B D G,N E F L,P F L M,P O Q R,N L O Q,N E F I,P K R S,P A D E,P A E F,N I K R],[a0,b3,a6,d E M,h0,i A G,g T E,m J K]), ([N E F L,N A B D,P E I K,P D E F],[a0,b3,a8,b2,a7,a1,a2,a5,b9,m I G,m K I,m K J,m K K,m K S,m L F,b B Q,i A G,f1,i9,b T E,c J M,w0,g4,d I D,m5,g1,i B L,e S O,f3,g I I,i A F,a L L,a T D,h7,w4,a K S,u5,a S J,e1,m L G,i A E,m E M,c2,m E G]),
  ([P E F L,P D E F],[a0,a8,b2,a1,a4,a2,a5,a9,b9,j5,m K I,m K J,m K K,m K O,m L F,e Q T,y0,d9,f1,i9,b0,b T E,h3,y9,f3,q3,w4,d D T,j B F,d G T,d O E,e S O,i T O,h7,e6,e I B,m L A,d K T]), ([P G I K,P D E F],[a0,b3,a8,b2,a7,a1,a2,b9,m I Q,m K I,m K J,m K K,m K S,m L F,m L J,f1,b T E,d I L,w0,d B K,d I D,i A G,i A E,f3,m5,g1,c2,w4,a L L,m E F,u5,m L I,m E G,z3,w7]),
  ([P D E F],[a0,b3,a7,a1,a6,a2,a5,b9,m I Q,m K I,m K J,m K K,m K S,m L F,m L J,m L K,i9,b T E,c J M,n2,d I L,g4,d I D,d S B,d E M,i A G,d O E,f3,g I I,m5,g1,i A F,w4,a K S,d F K,m9,c G I,m J K,m L G,g T A,e1,z3,m I T,i I R,e B A]), ([P A B D,P E G M,P M O Q,N M O R,N G L M,P F Q S,P Q S T,P B D G,N A F L,N E F G],[y8,g F R,a Q S,e L K,w6,i J E]),
  ([N A B D,P I K R,N M Q S,P M O Q,P F G I,N E F L],[a0,b3,a8,a3,a4,a6,a2,a9,b9,c6,e9,e4,c E A,l E L,o4,i A D,d9,b0,j O F,g2,a K L,c O K,c O O,z4,h J R,a J R,j O J,d Q S,d T J,c A F,f F Q,b K G,c F J,c E T,c2,f T Q,h9,f B L,g B I,h S O,q6,a R G,g R Q,f E E,i J J,m F E,f Q E,i J B,g9,j S E,v1]), ([N E F L,N G I K],[a0,b3,a8,a3,a7,a4,a6,a2,a5,a9,b9,c6,e9,e4,b O O,i A G,b7,e2,b0,g2,c O K,c O L,c O O,h J T,z4,a S M,b G Q,b K G,c K G,d A A,h0,a K A,a S E,c8,c O E,h J S,c Q L,b F I,g A F,i T J,g A K,a M S,a R Q,h9,n2,a J M,g B I,j O A,o7,c2,g B Q,b A K,d8,e M O,f Q O,g B F,g K D,t9,f R B,g B M,m L O,y8,m L M,h R T,g K Q,c L E])
]
private def rsB22 : List (List Lit × List Cid) := [
  ([N E G M,N D G I,P E F L,P E G I],[a0,a2,a5,e4,b A Q,l1,a S Q,a T K,c8,d2]), ([N M O R,N G L M,P A B D,P B D G,P Q S T,P E G I,P I K R,N O Q S,N I M O,N J M O,N I M R],[a0,a6,a9,b9,e9,d B Q,y5,g9,l5,e D F,a R D,f3,f R B,l3,j S J,i K E,e M F,g J B,g J D,h R S,c K T]),
  ([P M O R,N F I J,P B D G,P A B D,P E G I,N D E L],[a0,a8,a3,a4,a6,a5,a9,b9,e9,e4,e D F,b0,c B T,c8,f Q B,f L T,j Q M,d A E,h9,e O Q,f S B,g L T,g M A,h L F,g F R,c J T,i B Q,g F T,f8]), ([N I M O,P J K Q,P A B D,P B D G,N M O R,P E G I,P I K R,N I M R,P Q S T],[a0,b2,a4,a6,o5,d S O,g3,l5,g F G,b Q J,f Q O,m L S]),
  ([P J K Q,P Q S T,P E F I,P A B D,P B D G,N M O R,P E G I,P I K R],[a0,a3,a7,a2,a5,b9,o7,b7,b T O,z5,f M E,m M A,f L S,i F E,d8,f S J]), ([P I M O,N D E O,P A B D,N F I J,P G I M,P E G I,N F L O],[a8,a5,e L O,j A J,h Q J,f8,c J T,g F T]),
  ([P Q S T,N F L M,P A B D,P I K R,P E G I,P B D G,N D E L,P I K Q],[a0,a3,a7,a1,a4,a6,a2,a5,a9,b9,e9,e4,b Q A,l5,e D F,d2,b I I,b0,c D D,c8,m L T,c D B,m M B,f L R,j S R,j S S,m J L,b T B,n2,f3,l6,h L Q,j R B,j R F,b E G,b E L,b F A,e B L,b E T,y4,h T M,m M D,w4,e M A,f Q R,g J B,h M B]), ([P D J K,P M O S,P A B D,P B D G,N G L M,N D E L],[a0,a4,a2,a9,l6,h M B,b0,g J B,e M A]),
  ([N I M O,P O Q S,P A B D,P B D G,N D E L,P E G L,P I K R,N M O R,P I K Q],[a0,b3,b2,b9,d B Q,j Q E,g9,h K K,d S O,f3,a R A,w4,f Q R,m M F,c L A,n2,g L E,o5,e O M]), ([N F L M,P B D G,P A B D,P I K Q,P E G I,N D E L,P I K R],[a0,a3,a7,a4,a6,a2,a5,c6,e4,m M E,l5,d2,b7,j O F,g2,c8,m L T,d T J,t9,f M D,m M G,b R L,f M A,i F E,d8,u6,f S J,o7,i1,j R E,e M D,f Q T,g J B,d B G]),
  ([P F L M,P M R S,P E F L,P I K R],[a0,a7,a4,a2,a9,b9,f O A,b7,b0,j O M,t7,f M S,f3,u6,j R F,f O D]), ([N M O S,N I M O,P I K R,P M R S],[a0,b9,w4,c D O,f3,g9]),
  ([N M O R,N E L O,N B L M,N E L M,N K Q R,N D E J,P I K R,N F L M,P E G I,N E L S,N E L Q,P B D G,P A B D],[a0,a8,a3,a7,a1,a6,a2,a5,b9,e9,e4,c M T,e A F,l5,b K Q,e D F,d2,b7,c B T,c O K,e D I,a K Q,c8,b T O,b E S,m L R,i F E,z5,i M R,d A E,g9,m M K,y5,d A O,f3,i Q T,l3,h2,i R A,c M L,w6,i K E,i Q R,a F M,g L B,j S J,e D T,a E J,e O R,e O M,l A K,d D M,j K B,d M A,e O T,d S F,h J O,l A L,l G B]), ([P B D G,P E G I,P A B D,P I K R,N G I K],[a0,a8,a3,a1,a4,a6,a2,a5,a9,b9,e9,e4,m L Q,g3,l5,b K Q,e D F,d9,e2,b0,c B T,b B A,d A A,m L R,b G S,f Q B,e A R,j Q L,j Q M,z5,h9,m M J,d2,m M I,c8,v7,e B A,e B B,e B E,g I J,a S Q,f M E,i F E,i J R,i Q I,d A G,m M K,j S Q,j S S,e G M,i Q O,i Q T,m M L,e O Q,i R G,g K T,g L B,g L T,g M A,c R R,h O M,g F R,j4,i B Q,f8,g F T,c J T,c K E,g L R,a O D,a O T,j A B,g L E,c G T,c L A,c L D,h O G,t3,d M D,i R I,h R I]),
  ([P G I M,N E M O,N E L M,N B D G,P J K R,P E G I,N E L S,P E F I,N E M Q,N A L M,P A B D,P D G M],[a0,a8,a3,a1,a4,a6,a2,a5,a9,b9,e9,a Q K,b K R,c K G,g K T,g3,i Q Q,a S Q,g L T,b0,c B T,g L D,a Q Q,g L S,a L R,c R R,h O J,a T I,b R I,g L E,j4,j Q M,d O Q,h9,h R F,j S Q,c K T,c L D,i R B,h R I,d M D,d Q I,h M T,h O B,c I B,h2,c I G,i B Q,a M M,i T S,g L R,c G T]), ([P D E L,P J K R,N B D G,P A B D,P E G I,P E F I,P I J Q,P M O R],[a0,a3,a1,a4,a6,a5,a9,b9,f L F,v7,e B B,e B D,e B E,g3,a S Q,f L T,b0,b G R,i J R,i M R,i Q J,i Q Q,l1,t3,j Q Q,j T B,b A Q,i R I,h9,b T B,f R I,e O Q,i R G,j S Q,o5,c K L,g K T,g L T,j4,m M O,j J Q,c K I,h O K,d Q I,h R I,c L D,g G I,g L E,i J T,a O T,c T J,a Q A])
]
private def rsB23 : List (List Lit × List Cid) := [
  ([P B D J,N D F J,P O R S,P J O Q,P L Q R,P A B D,P D I L,N A E F,P D J L,N D I J],[a0,a3,a4,g G I,g J E,a F Q,g3,e M E,e D L,i J T,j S Q,c T J]), ([P D J O,P B D F,P A B D,P L Q R,N F L Q,P J O Q,N D E L],[a3,h R O,h Q T,g J A,e M E]),
  ([P J K R,P M O R,P E G I,N J M R,N B D G,N I M O,N F I J,P A B D,P E F L],[a0,a8,a3,a1,a4,a6,a2,a5,a9,b9,c6,e9,e4,c K G,a B A,g3,b K Q,b G R,b0,g2,h8,c B T,c8,a Q J,f O E,f K A,a S Q,a Q I,a Q O,j Q M,l1,h9,e O Q,f K J,f O G,f S B,g L G,g L T,h M Q,q3,c L J,m M Q,c R L,h L F,h L G,h L I,a M M,c J T,c J E,d O G,j J Q,g L A,j4,c K I,d T L,h O S,d Q I,m M R,m M S,c L D,j S Q,e D L,e O E,j F B,c K S,l E I,e D D,d O L,h R M]), ([N D E L,N E L M,P A B D,N A E F,N J K R],[a0,b3,a2,a5,h K K,l6,h L F,c L A,a O F,g G I,c T F,u7]),
  ([P M O R,N I M O,P A B D,P I K R,P E G I,N B D G,P E F L],[a0,a8,a3,a1,a4,a6,a2,a5,a9,b9,c6,e9,e4,b Q D,c K G,b0,g2,c B T,f M R,f K A,d2,j Q L,j Q M,c8,z5,h9,f M E,e O Q,f S B,b Q K,g K T,g L T,m M T,m O A,e B E,i R G,c R R,h O M,j4,c L A,d Q T,a F L,h O L,h T J,c K K,b M K]), ([P B D J,P M Q S,N I M O,N K Q R,P D J M,P A B D],[a0,b3,a4,a9,c6,g L E,e D O,b0,g2,n2,j O A,o5,e O S,e O M,t9]),
  ([P M O Q,P A L M,P M Q S],[a0,a4,a9,c6,b0,g2,j8,e O M,e O S,t9]), ([P A L M,N E L S,P E G I,P G I M,N E L M,N E L O,N B L M,N F L M,N D E J,N K Q R,N I M Q,P M Q S,P M O S],[a0,a3,a4,a6,a2,a5,a9,e4,i F I,m O E,l5,d2,b0,b R K,d R R,o5,c8,a E J,e O R,w0,g4,d S F,h D E,e O T,m B D,h2,c L F,l G B,i B Q,l A L,d K G,i Q R]),
  ([N M O Q,N O S T,P E G I,N E L S,P G I M,N E L M,N F L M,P D G I,N D E O,N K Q R,N I M O,N I M Q],[a0,a3,a2,e4,d R R,b R K,o5,i R J,g4,d S F,i7,h2,c O B,i B Q,d K G,d K K,i Q R,l A L]), ([P D E L,P M O S,N F L M,P D G I,P A B D,P E G I,N M O R,N D E J,N D E I,P I K R],[a0,a1,a4,a2,a5,b9,c6,e4,d M M,v7,e B A,e B B,e B E,e B F,g I J,d2,g2,e G M,c8,f M A,i J R,d O I,g9,f3,i R A,j S E,c Q J,j Q E,m O F,g K T,c R S,b F E,i S O,b F D,e B L,m O G,b F B,i R F,i S Q,t9]),
  ([P M O Q,P E L M,P M Q S],[a0,a4,a9,c6,b0,g2,j8,f R T,f S G,t9]), ([P G I Q,P Q R T,P O Q R,P A B D,P I Q S,P D G I,N D E O],[a1,h T Q,i7,y4,i T I]),
  ([N K Q R,P E L M,P D G I,P A B D,N O S T,N I M O,P O Q R,P I Q S,N D E O,N I O Q,N D E L,N B D F,N F L M,N J K Q],[a0,a1,a4,a6,a2,a9,g4,d S F,b0,h2,w2,f7,h K E,d K G,d K K,j T R,l A L,i T G,h T O,y4]), ([P M O S,P E G I,P A B D,N G I K,P I K R],[a0,a8,a1,a4,a6,a2,a5,a9,b9,e4,m L Q,m M M,a B A,l5,b K Q,e2,b0,c K G,b A M,b B A,f M S,a Q J,z1,e A R,d2,a Q I,c8,f M A,m O B,c J L,d O I,g9,m O I,a E G,h L M,f3,h L I,b Q S,f L L,e F A,e M A,f S E,i R K,i R R,a D L,g J A,g J D,e B L,o0,h S J,j S E,m O J,b R K,d R R,d R T,o5,c E L,i1,b Q Q,m O L,j Q E,c I L,c K Q,c M E,d K A,h T S,g J G,g S M,y4,c F T,i T F,h2,d Q B]),
  ([P E G I,P I K R,P A B D,N G I K],[a0,a3,a7,a1,a2,a5,b9,c6,e4,m L Q,m O M,b7,j O F,u6,j0,b Q O,b T S,b Q A,z5,m M J,m M K,d2,b I T,c8,f L S,f M K,i F E,d8,j T E,f S J,o7,b T B,n2,f3,h L Q,j R F,e M D,i S T,g J A,e B M,c J T,h Q J]), ([P I K R,P A B D,N G I K],[a0,a8,a3,a1,a4,a2,a5,a9,b9,e9,e4,m L Q,m O O,e2,b0,c B T,c2,a S L,a J R,e A G,e A I,e A K,h T T,i Q D,b F I,j Q L,j Q M,c8,z5,h9,u4,i F A,g D K,m M K,g9,e O I,i Q F,g K F,g K J,m O A])
]
private def rsB24 : List (List Lit × List Cid) := [
  ([N E L M,N J K Q,N M O Q,N F L M,P E J K,P M O S,P E G I,P A B D,N D E I,P F G I,P G I M,P D G I],[a0,a3,a1,a4,a6,a2,e4,i B Q,h L I,q3,c O B,e B E,l E S,c Q G,h2,i Q Q,i R D,q0,g4,j S R,l D D,d Q K]), ([N M O Q,N F L M,N I M O,P A B D,P F G I,P M O S,P O R S,P E J K,P E G I,N D E I,P D G I,P D G K],[a0,b3,a1,a4,a6,a2,a9,d M L,n7,d O G,o5,g3,d9,a R D,h L M,m O R,b O S,h3,v7,e M A,f S B,f S E,i T O,h K E,h K K,g J A,g J D,m O M,f7,c K M,c K R,h2,j Q D,q0,g4,m J Q,d Q K,i T G,l D D,y4,h T R]),
  ([P E L M,N F L M,P D G I,P A B D,P D F L,N I M O,P F G I,P M O Q,P M O S,P O R S],[a0,a1,a4,a6,a2,a9,c6,m O J,v7,b0,g2,h K E,e L T,f S A,f S B,f S E,i R R,g J A,j2,d O I,o0,f7,c A L,h S J,h2,j S B,d Q D]), ([N G J K,N K S T,P M O Q,N E L S,N J K R,P A B D,N I M O,N K Q R,P D J M,N I M Q,N E L T],[a0,a8,a3,a1,a4,a6,a9,d Q D,c5,d A O,g4,j O K,b K Q,b0,j S B,b M K,e D I,j4,m O D,m O E,c K K,d Q T,c L A,g K T,h O L,m4,i R F,i S Q,t9]),
  ([P G J K,N E L M,P F G I,N I M O,N F L M],[a4,a2,e4,j J Q,h2,i B Q,c O B]), ([P M O S,N I M O,P A B D,P F G I,N I K R,P D G K,P D G I,P E G I,P E F L],[a0,b2,a3,a1,a4,a6,a2,a5,a9,b9,c6,e4,a B A,g3,j Q K,l5,d9,g E E,f1,e2,b0,d R E,g2,b Q J,h9,b A M,h3,f M S,z1,i T O,d2,z3,b L F,c8,b B Q,e E S,b L E,a S I,m O S,j4,c A E,d M I,d Q T,b M S,h Q G,h L O,m O T,h L K,i B T,q3,m Q B,e B B,e B E,e B F,t6,c L K,b M J,i J R,q2,i R E,i S G,e B T,d Q L,m Q A,c K B,j S D,c A L,m O E,i S O,g K T,h O I]),
  ([N G J K,N M O S,P D I L,N D E I,P A B D,N I M O,N J K R],[a0,b3,b2,a3,a7,a1,a2,b9,c5,d S Q,b7,d Q L,j0,j R Q,g4,c Q I,o5,q3,v7,e L T,h K K,g J D,c K O]), ([P M O Q,N D F G,P A B D,P G J K,P D G K,P G K M,P E L M,P E F L],[a0,a4,a2,a9,b0,e L T,f M Q,h L O,h2,g J A,f7]),
  ([N F L M,P O Q R,N G I K,P E L M,N K Q R,P A B D,P G J K],[a0,b3,a3,a1,a4,a6,a2,a5,a9,e4,m L Q,m O Q,v7,h2,d2,b I I,b0,h0,d K B,h K J,c8,b E E,a Q J,h K E,a T L,a Q I,f7,f O J,e B T,m D G,t6]), ([P B D F,N A E F,P A B D,N G I K,N D G J,N F O Q,P O Q R,P E L M,N K Q R,N F L Q,P F L O],[a7,a5,m O Q,d O E,b K B,e D B,e D A,d B K,h R L,t6,c K R,m D G,g G F]),
  ([P E L M,N I M O,N G I K,P A B D],[a0,b3,b2,a3,a7,a1,a4,a6,a2,a9,b9,e9,m L Q,m O Q,d O D,a B A,v7,b7,b D E,b0,b L F,h0,d F K,d K B,j Q K,e A O,b E E,e F A,b L E,a Q J,e D F,h K E,h9,a T L,a Q I,c K K,f S B,m Q D,d Q R,g9,j0,m Q E,d O E,h K J,m Q F,j R R,c K J,d R R,o5,f O J,m Q G,i1,t7,e L F,f O F,m Q I,f7,c K D,j D I,j D L,h Q K,g S O,e B L,a F F,i R L,c K R,h Q R]), ([N I M O,P A B D,N G I K],[a0,a1,a6,a2,a5,a9,e4,m L Q,m O Q,m Q J,e2,b L F,h0,d F K,d K B,q3,a S L,b L E,a Q J,e D F,z1,a Q I,c K K,c Q I,m Q D,b Q E,d O J,m Q E,h K R,m Q B,a T I]),
  ([N E L M,P I M O,P A B D,P D G K,P G K M],[a0,a1,a2,a5,e4,h L K,h K S,e B A,a T I,i F E,d2,c8]), ([N F L M,P A B D,N G I K],[a0,a3,a7,a6,a2,a5,e4,m O Q,m Q K,d2,b7,b L F,h0,c8,b L E,e D F,f L S,f M A,i F E,c K K,y2,d8,j0,m Q L,f S J,m Q G,o7,g4]),
  ([P A B D,N G I K],[a0,b3,a3,a7,a1,a4,a6,a2,a5,a9,e9,m L Q,m O Q,m Q K,m Q M,b7,b0,h0,d K B,a T K,t7,e L F,f M Q,f M S,i E R,i F G,e D F,a T I,d8,u6,j0,e B A,f O B,f O J,f O D,d O E,h K E,o7,j R E,g4,i1,h K J,f O F,c K J,b J R,m Q I,f7,c K D,c K F,j D L,h Q K,a O O,e B L,e D M,i R L,c K R,h Q R]), ([P F L M,N D E L,N G I K,P E L O],[a0,b3,a3,a7,a4,a6,a2,a9,b9,m L Q,m Q O,b7,b0,a T K,a T L,i B G,t7,w9,f M Q,f M R,f M S,a T I,a L Q,d8,b T O,j0,f O B,f O J,z5,d B K,o7,m M J,w0,g4,z3,h0,d K B,h K G,h K J,h K E,g0,e1,m D E,g R A,t6,m D G])
]
private def rsB25 : List (List Lit × List Cid) := [
  ([P B E L,N I K R,N G I K,P E L M],[a0,a3,a7,a1,a4,a6,a2,a9,b9,e4,h0,d K B,m Q O,j Q K,b7,b D E,b0,a Q J,h9,b D F,b E E,y9,f E M,f E O,a Q I,f E R,a L Q,h K E,m Q Q,d8,j0,z3,c E T,c B O,m D E,t6,m D F]), ([P M O Q,P F G I,N F L Q,P I J R,P J R S,N M O R,P E L M],[a5,m O J,j B T,j S D,d O I,j B M]),
  ([N I K R,P E L M,N G I K],[a0,b3,a3,a7,a1,a4,a6,a2,a5,a9,b9,e9,e4,b L F,h0,d K B,m L Q,m Q O,m Q R,g3,j Q K,b7,e2,b0,b L E,a G B,g S K,g S M,b O S,h9,b E E,y9,e1,c F G,c M B,f S B,h K E,m Q Q,h K J,d Q R,c E T,d2,b G D,b M J,h L O,g S G,c L G,d Q L,f B F,c7,c S K,c S L,t6,j R D,m Q S,f L K,e K K,d8,f S J,j B E,m D F,j0,f M A,f S E,j Q D,l D D,d Q K]), ([P K Q R,P E L M,N G I K],[a0,b2,a3,a7,a1,a4,a6,a2,a5,a9,c6,m L Q,m Q O,m Q T,c A Q,l B F,b7,e2,b0,g2,c A O,e T G,j0,l B M,e M A,f E O,f M S,c E F,a D G,d2,f S B,c I I,f L L,f M A,j Q E,c S M,d K A,g S G,h K E,c E T]),
  ([N B D F,P E Q S,P I K R,P K R S,P E L M,N I M O,N K Q R,N D L M,N A B D],[a0,a1,a4,a2,a5,a9,c6,a M E,c F A,g0,b0,g2,h M F,w0,o5,f R T,m O J,t9,j S E,f A A,h S G]), ([N M Q S,P E Q S,N B E L,P A D F,P B D I,P D I M,P E F L,P I K R,P K R S],[a0,a2,c6,e9,j S E,j O F,h F I,d T J,e F L,f O F,g I A,h R M]),
  ([P D F G,P Q R T,P E F I,P O Q R,P E G S,P D J K,P M O S,P F J K,P K Q S,P F K Q,N B E L,P B D F,N B E M],[a0,b3,a4,a2,a5,a9,e4,g S F,f L E,f M A,h A S,b0,l7,c7,f Q R,j L J,a D A,h K D,e J J,e J M,j M L,j M O,j T R,i I D,c T B]), ([P M O S,N F L M,N A B D,N K Q R,P E L M,P E F L,P I K R],[a0,b3,a8,b2,a1,a4,a6,a2,a5,a9,b9,c6,e4,d2,f1,b I I,b0,g2,c8,b G O,b I B,b E E,e M A,y9,f E O,f S E,i Q F,i R R,c A D,f M A,b E D,a D G,h K K,h9,u5,f S B,c M O,d B Q,g9,a J A,f3,a F R,b Q S,f L L,f D L,m R B,g S G,g S I,g S J,c7,c T F,c T M,m R D,f D G,m O J,b R K,d R R,d R T,o5,c E L,c J M,n2,g4,d S F,i1,g I D,h J Q,h2,b Q Q,e F J,e1,c I G,m R E,g S K,f8,d A I,f L D,f L B,j6,l A L]),
  ([P E L M,N G I K],[a0,b3,a8,a3,a7,a1,a4,a6,a2,a5,a9,b9,c6,e4,m L Q,m Q O,m Q T,m R A,b7,b0,j O F,b Q O,b E E,y9,b T S,b Q A,h K K,m Q Q,z5,u5,d2,m R F,c8,u6,m M K,b I T,e L B,f L S,i F A,f M K,d8,j T E,f S J,c M M,o7,a F R,b T B,c J M,n2,g4,f3,g K S,h K J,h2,j R B,j R F,e1,c I G,b E G,e M D,e M T,f D O,f E S,b E L,j B G,a M I,g I D,g S K,a L I,e F K,d A F,h K D,h E J,f K S,f Q T,c G A,c L T,d K T,g J F]), ([P I K R,P I M O,P O Q R,N E L M,P E F L,P M R S],[a0,a3,a7,a2,a5,b9,e4,m M J,b7,d2,c8,f M A,i F E,u6,j0,f S J,o7,b T E,c J M,f3,g K R,j R F,e M D]),
  ([P E F I,P I M O,N A B D,N I K R,P O Q R,N E L M],[a0,a3,a7,a1,a2,a5,d9,q3,b7,a S Q,f M A,i F E,h3,l1,j0,f S J,i B T,e S T,o7,t6,l0,w0,f A O,m B D,g0]), ([P F L M,N E L M,P E F L],[a T I,a T K]),
  ([P I M O,N A B D,N E L M,P E F L],[a0,a3,a7,a2,a5,b9,e9,e4,m R K,b7,j A D,c B T,d2,c8,f L Q,f L S,j Q L,d8,z5,m R J,m R I]), ([N M O Q,P D F I,P E I L,P O R S,N I M O,N A B D,N D E G,N G J K,N E L M,P F G I],[a0,a3,a7,a4,a2,a5,a9,e4,d O G,d J O,o5,q3,b7,e2,i B Q,q0,g4,a J O,c G E,j0,c E T,f A L,x2,j S K,e G M,u3,f I J,g I O,l D D,c Q G,d Q K,j Q D]),
  ([P B D F,P M O S,N G J K,N I M Q,P M O Q,P D F I],[a0,a4,a5,a9,j O K,f A S,x2,b0,l B B,j8,f I E,f I J,t9,c A L,f I K,d Q D,j S B]), ([P D F G,N G J K,P E I M,N E I J,P O R S,P K R S,N I M O,P F G I,N D L M],[a0,a1,a4,a6,a9,h M K,f J I,b0,d O I,j S L,u3,d K O,h B K,h J L])
]
private def rsB26 : List (List Lit × List Cid) := [
  ([N I K R,N G I K],[a0,a3,a1,a4,a6,a2,a5,a9,b9,c6,e9,e4,b L F,v4,d F K,d K B,d O F,m L Q,m Q O,m Q T,j Q K,d9,e2,b0,g2,b L E,m9,o3,q3,m R K,m R L,h9,h3,a S L,d2,m Q B,c8,b M J,a S Q,i B T,d Q L,l1,t6,h L F,m R M,g7,j8,f D K,j4,i J R,c B A,m R Q,d Q T,b E K,c E T,c S G,x2,m R O,i F D,e G K,j R Q,c G E,c Q I,g I O]), ([P B L M,P M O Q,P E F I,N E L M,N G J K,N I M O,P I K R],[a0,a4,a5,a9,b9,c6,e9,a G J,b0,g2,a G K,j8,f I D,f I E,c A F,t9,h9,b8,f I K,u3,i J R,g9,j S E,c4]),
  ([N M O R,N D F I,P I K R,P M O Q,P K R S,P E F I,N E L M,N G J K,N I M O],[a0,a8,a2,a5,b9,e9,c D F,a J T,d J Q,b R S,d O I,m R S,b Q D,g9,q3,y5,b S D,b K R,h D E,c5,c M K,d A O,d K O,d Q B,h7,c S T,c T B,d Q L,h A G,h L J,i B R,e J T,c F L,i J S,j S I,l A B,g F G,l E E,l A M,e F G,i Q L]), ([N J K R,N D F I,P I K R,P M O Q,P E F I,P M O R,P K R S,N E L M,N B E F,N A E F,N D F J,N G J K],[a0,a3,a4,a2,a9,b9,c6,e9,b Q F,c T F,c5,c M K,d A O,d Q B,j K G,b S S,b0,g2,u7,b M K,d Q L,d S L,j4,c F M,g G J,g G K,d Q T,c G D,c I D,b M R,h O Q,h A I,f M J,e F E,b S J,l A G,i J S,c T B,l E F,j S I,e F G,g F G,i Q L,l A M]),
  ([P J K R,N I M Q,P Q R T,P L M Q,P K R S,P E F I],[a0,a5,a9,t3,j S L,e2,l E I,f L R]), ([N I M Q,P K R S,P M O Q,P E F I,P I K R,N E L M,N G J K,N I M O,N A B D],[a0,b3,a3,a1,a4,a2,a5,a9,j S E,m R S,f L E,j O K,q3,a S Q,b0,m O E,h D E,b G R,l1,j8,j4,g L T,h B K,d T L,m S B,d K O,h J L,c E T,x2,h B S,m R T,m S A]),
  ([P K R S,P M O Q,P I K R,P E F I,N E L M,N G J K,N I M O,N A B D],[a0,b3,a1,a2,a5,c6,e9,m R S,m S D,f L E,j O F,h D E,b J D,e L D,f M D,i J R,b G R,d T J,g7,f M M,h L F,h L G,j T F,m R T,m S A]), ([P I M Q,P A D F,N A B D,N E L M,P G K M,N F L Q,P L Q R,N G L Q,P E F I],[a8,a3,a1,a6,a5,e4,i J R,j A M,c O M,e M E,e T L,f E T,m R L,g J I,h L K,f8,c F G,j B M,g S K,d A E]),
  ([P E L Q,P A D F,N G J K,N G L Q,P F J O,N F L Q,N O Q R,N J M O,N J O R,N E L M,N A B D,P E I L,P L Q R],[a0,a3,a4,a2,a5,c6,b E F,e M E,f E T,f J E,b S O,q3,g2,b J S,l9,h A F,l6,d Q T,d2,c F J,b M S,c G A,h A E,h L K,a R J,c F G,d D G,g R G,j A Q,d A T,g J F,j B Q,c M A]), ([P D F G,P E G I,P O R S,P B D J,P L S T,N A L M,P E I M,N E L O,P A D F,N O Q R,N B L M,P I O R,P F J O,N G M Q,N D E L,N E L M],[a5,g L Q,b F S,j A S,h D F,d D G,q7,h D S,g L G,e F G,h D R,i R B]),
  ([P G I M,P E G J,P O R S,P L S T,P B D J,N E L O,N O Q R,N E L Q,P I O R,N A L M,P E I M,N J O R,N B E F,N E L M,N D E L,P F G I],[a8,h L I,i B Q,a Q G,c F L,d A T,g L G,i K F,d D G,h D R,h D S,i R B,e F G]), ([P D J O,P B E L,P O R S,P B D J,P L S T,P I O R,N A L M,P E I M,N B E F,N E L O,P F G J,N O Q R,N E L Q,N D E L],[h Q T,d Q I,i F B,c F L,e F G,g L G,i R B,h D R]),
  ([N D E L,P B D G,N B E F,N J O R,P F J O,N E L Q,N O Q R,P O R S,P B D J,P L S T,P I O R,N A L M,P E I M,N E L O,N I M R,N E L M,N G J K,P A D F,N B L M,P M Q R,P E G L],[a8,a3,a6,b R O,a L F,c2,c Q A,b A Q,f R I,m S I,f8,c S F,m S J,d A E,g S K,m S K,d D G,i J T,i K F,g R F,d A T]), ([P J O Q,N E L Q,N J O R,N G J K,P B D G,N B E F,N B L M,P F J O,N G M Q,P E J O],[a1,i J T,i I B,g R F,h B J,d A T,c Q A,i K F]),
  ([N D F I,N B L M,N G J K,N E L M,N A L M,N J M O,N O Q R,P E G L,N A B D,P L O Q,N F L Q,P E I L,P L M Q,P J K R,N F I J],[a0,a3,a7,a4,a5,b9,c6,e4,d S J,a O I,c7,c S J,j Q I,c S R,b S O,g2,h8,a J S,c8,j B T,a K D,a D A,c A F,d Q T,d T L,f R A,h D E,c Q O,g9,b T M,h9,b M S,z5,m S F,f M E,t3,l E I,f L R,j S Q,c R J,c T J,m S G,b E K,i J S,a O R,c S T,h O Q,h O R,c T R,c F G,c F J,m S L,a L E,e K A,f D D,i R B,j L E,j L F,m S M,d D G,d Q I,h D Q,h D R,d1,i I A,g L G,g L M,c F L,c Q A,i B R,h D G,c S F,q7]), ([P M O Q,N G J K,N E L M,N A B D,P E F L,P I K R],[a0,a3,a1,a4,a2,a5,a9,b9,c6,e4,m R K,m R L,g3,d9,q3,e2,b0,g2,d2,b Q J,b G S,a S L,j8,j4,c8,c B A,c A F,d M I,d T L,a S Q,m R S,m S E,h9,l1,a T B,d M K,c4,h B K,h B L,h8,g9,j Q I,m I J,h7,a L L,f O E,f K J,g D K,u5,c F K,u4,f D Q,m S O,x2,h L F,h S Q,h S R,c F D,t3,h O A,l E I,e K A,i R B,c I T,h T I,g K L,h G S,e G R])
]
private def rsB27 : List (List Lit × List Cid) := [
  ([N G J K,N A B D,N E L M,P E F L,P I K R],[a0,a8,a3,a1,a4,a6,a2,a5,a9,e4,m R K,m R L,m S Q,b K Q,d9,e2,b0,d2,b R M,d R S,o5,h3,a S L,c8,b R K,c E F,c J F,d G A,d K M,g4,w8,i B T,a E E,e R R,b F G,m R M,c S M,c S S,j Q E,j S S,f M J,e O E,l A F,l E F]), ([N D E G,N B L M,N D F J,N E L M,P G I M,N F G J,N F I J,N L S T,P O Q R,P D F G,P B D F,N I M O,P I K Q,P G M O,P M O S,P D E L],[a0,a8,a3,a1,a4,a2,a5,a9,e4,a F E,b O M,a L D,a L G,c2,c E G,g D S,a F B,x2,b0,b M A,h D A,v9,h D F,c E F,o5,a F A,c7,c B K,f R E,c T E,q7,c B J,j Q E,l7,e F D,d S F,e K D,l E K,b L K,l G B,j T M]),
  ([P Q R T,P D E G,P F J K,P D F G,P B D F,P E F I,P G I S,N I M O,N L S T,N D F I,N E L O,P O Q R],[a0,a7,a4,a9,e4,c E K,l E K,c S R,i F F,b0,c E J,i I L,c G G,l E F,c T B,b R S,j T M,j T R,b S D,b L K,i Q B,l E I,e J G,e J M,d G G,j M L]), ([P M O R,P B D F,P D F G,P F J K,P O R S,P G M O],[a0,a4,a2,a9,j L E,b0,f A G,g D K,l7]),
  ([N D F I,P O Q R,P M O S,N E L M,P G I M,N F G J,N F I J,N L S T,P D F G,N I M O,P I K Q,P D E L,N A L M,N A B D],[a0,a3,a1,a4,a2,a9,e4,a O I,c7,c J T,c E G,a F B,b0,c8,a M Q,a D A,g L Q,c E F,a F A,c B K,j4,c B J,d L B,o5,e J Q,b O M,c T E,d A M,b M A,m T A,i D D,j Q E,n2,d S F,m S T,h L A,m S S,f E J,a B O,a G I,c F O,a B K]), ([N K Q R,P E G I,P D F I,N F G I,N A B D,N E L O,N L S T,N D E J,P O Q R,N J K Q],[a5,a9,w0,d S F,e2,m B D,l E K,g0,i I M,f A L,d K K,j T M]),
  ([P K Q R,N J K Q,N D L M,N A B D,N I O R,P I K Q,P D F I,N L S T,N I M O],[a0,a3,a4,a2,a5,a9,j Q E,j T D,b0,f A R,l E F,g0,l A F,h M M,d L S]), ([P O Q R,P D E L,N A B D,N F G I,N L S T,N E L M,N I O R,P I K Q,N I M O,P G I M,N F G J,N F I J,P M O S,N A L M],[a0,b3,a8,a3,a1,a4,a2,a5,a9,e4,f8,a F B,e2,b0,c8,m T B,c B K,f D L,j4,c B J,o5,e T J,m T E,d I L,w0,m5,h M M,u7,m T D,g0,c G G,c2,g T Q,x2,f G M,e G M,u4,g I M]),
  ([N D F J,P M O Q,P O Q S,P D F G,N J K R,N A B D],[a0,a4,a2,a9,c T F,g0,b0,f I E,g D I,h B Q,l7,j A B,f A G,g5]), ([P D E L,N A L M,N L S T,N A B D,N F G I,N E L M,N I O R,P I K Q,N I M O,P G I M,N F G J,N F I J,P I K R],[a0,a8,a7,a1,a4,a2,a5,a9,b9,c6,e9,e4,d K I,b R Q,f8,a F B,q3,b0,g2,g7,c8,d S D,a S Q,i J R,m M K,l1,f D L,m T F,v5,d R R,d T L,z6,l E E,l E I,t3,f3,j S E,l E J,t9,f I E,g D I,m T G,h B K,u4,h M M,h7,d M A,l A B,f Q I,j K T,c2,e J G]),
  ([N F J K,N D F J,N I O R,N I M O,N L S T],[a0,a4,a9,c T F,c T I,b0,g9,l A E,l E F]), ([N D E L,N I O R,N A B D,N L S T,N I M O,P I K R,P I K Q,P O R S,P D F G,N E L M],[a0,b3,a4,a2,a5,c6,h L E,h K K,l6,h L F,g2,a O F,c F A,m T J,j A B,m T A,g9,j Q E,j9,n2,j T K,o5,c D B,m T G,t9]),
  ([N D F I,P F J K,P M O S,P D E L,P B D F,P Q R T,P E F I,N I M O,N L S T,P O Q R,P K Q S,N F G I,N K Q R,N F I Q,N F I K],[a0,a8,a3,a7,a4,a6,a2,a9,e4,a M M,c G S,c T B,f8,b0,c I A,a D A,j R G,j T M,e J Q,b L L,b L K,m S T,e K D,a L D,l7,e K R]), ([N I O R,N L S T,N A B D,N F G I,N I M O,N E L M,P I K R,P I K Q,P G I M,N F G J,N F I J],[a0,b3,a8,a3,a1,a4,a2,a5,a9,b9,e9,e4,b R Q,f8,e2,b0,d S E,c8,b Q M,d S D,m T K,i B T,m M K,a F B,g7,m T I,c B K,l E G,f D L,i J R,a E J,e O Q,c B J,g9,j Q E,e T J,f3,j S E,m O E,d R R,d R T,o5,e O T,c E L,d I L,w0,d S F,i I L,i1,m5,h M M,u7,g0,c G G,m T L,g T Q,x2,m T D,f G M,e G M,c2,u4,g I M]),
  ([N D F I,N L S T,N A B D,N E L M,P G K M,P E G L,P E F L,N K R T,N F I O],[a0,a3,a4,a9,c6,e4,c G R,c S S,h O R,b0,g2,c O F,h6,j9,z6,h8,f O E,f R A,m S F,b R K,t3,j4,l E I,d T L]), ([N L S T,N A B D,N E L M,P E F L,P I K R,P I K Q],[a0,a8,a3,a7,a1,a4,a2,a5,a9,b9,e9,e4,m R K,m R L,m S R,q3,b7,e2,b0,c B T,d2,h2,j J Q,m Q B,y1,c8,m T M,a S Q,f L Q,l1,j Q L,j Q M,z5,h9,f M E,f M J,y5,u3,f K J,g D K,l E F,h B K,h M O,u4,c A K,d M J,h7,e1,c A J,i4,m T O,x2,c F D,h Q A,f Q K,j L A,c2,e J G])
]
private def rsB28 : List (List Lit × List Cid) := [
  ([P M O R,P D F K,P I K R,N F J K,N E L S,N E L Q,N F G I,P O R S,P M O Q,P G I M,P B D G,P E I M,P E K M,N G L S],[a0,a8,a3,a1,a4,a9,c6,i R G,j L E,b0,g2,i F L,e O Q,u3,j4,h B K,h B M,i4,d M I,h7,a K G,h O A,h Q A,i E G,i R B,g L M,b S J,c2,j6,i K E,i Q S,j Q I,d L T,d M A,j S J,l A M,g F G]), ([P E G I,P K R T,P I K R,P M O Q,P K R S,N E L S,P G I Q,P G I O,N E L Q],[a0,a4,a9,i Q S,i K E,b0,l A M,j S J,g F G]),
  ([P Q S T,N M Q R,P D E G,N G L T,P M Q S,P L M Q],[a1,j L T,f I K,d G O,h B J]), ([N M O R,N G L S,P M O Q,P L M Q,P E G L,P I K R,N E L S,N E L Q,N I M Q,N F G I,N F J K,N I M O,N I M R],[a0,a8,b2,a1,a4,c D F,y5,g9,d S O,j O K,b S D,d K I,d L T,d M A,d K K,j S E,m T S,c2,e S F,m T T,t9,f I E,g5,h B J,d G L]),
  ([P E G L,N F J K,P D F I,P I K R,N A B D,N F G I,P O R S,P M O Q,P G I M,P B D G,P E I M,P E K M,P L M Q,N I M Q,N I M O,N I M R,P L S T,P D E L],[a0,a1,a4,a5,a9,e9,a L E,e T R,b0,g7,f D D,n A A,u3,m T R,x2,c F D]), ([N F J K,N I M Q,P I K R,N I M O,P O R S,P D F I,N A B D,N F G I,P G I M,P B D G,P E I M,P E K M,N I M R,P L S T,P D E L,N K Q R],[a0,a4,a5,a9,e4,w0,b G L,j O K,b0,j O A,o5,c O E,n A B,u4,g D I,g D K,t9,g9,g D M,d L T,j S E]),
  ([P D F I,N F G I,N K Q R,N I M O,N A B D,P I K R,P E F I,N E L M,P L S T,P G J K],[a0,a8,a3,a1,a4,a2,a5,a9,b9,c6,e9,e4,l Q J,d J R,i D D,a S Q,h L F,e2,b0,c D E,j O F,g2,h3,l1,a F B,g7,e T R,e T Q,b T S,c A D,b D B,a F A,i J R,i M R,z5,h9,m M K,c B K,f D L,i Q O,c B J,h M O,b E M,e1,n A D,h M M,u7,i T S,g0,c G G,g T Q,x2,f G M,a J E,e G M,u3,f I J,u4,a B J,j D Q,g I M,c F O,f3,c2,f E G,f E I,j S J,f I E,d M R,j B I,f I M,d S F,i I M,l A L,d K K]), ([P E G L,P Q R T,N D F I,P E F I,N I O S,P D J K,P M O S,P F J K,P D F G,P B D F,P O Q R,P A D F,P L S T,P B D G,P D E L],[a0,a3,a1,a4,a2,a5,a9,a D D,a L E,e T R,a S Q,b0,e K S,i Q O,e K R,y9,j4,j L G,h O T,l7,u7,e K E,g I R,e G M,h B Q,h D E,d L B,c F M,b O M,i Q T,j L S,b O L,h A A,l A L,e E O,c T B,i I D]),
  ([N M O Q,N D F I,P E F I,P M O S,P D F G,P B D F,P A D F,P L S T,P B D G,N E L M,N K Q R,N I M O],[a0,a3,a2,a5,e4,d J O,b R M,d R R,o5,a D A,c B K,b R K,n2,w0,d S F,c B J,c S S,l6,e J Q,e K A,i Q K,n A F,u4,i E A,g D L,g D Q,l A L,i I L,c T B]), ([N E G L,P I K R,P E F I,N I M O,P M O Q],[a0,b3,a8,a1,a4,a6,a5,a9,b9,c6,e9,i A K,l5,u4,i B F,b0,g2,c2,j8,f G K,g D G,g D I,j K D,g T M,c A F,t9,h7,h9,g D M,j M J,g D K,e J L,g9,i J L,f3,j S E]),
  ([P F J K,P I K R,N I M O,P E F I,P M O Q,P B D F,N D F I,P A D F,N F G I,N E L M],[a0,a8,a3,a4,a2,a5,a9,b9,c6,e9,n A I,f8,i T S,u7,b0,g2,f Q O,j4,l7,c A F,e K D,g I R,g S F,h9,e G K,j L A,h B Q,h D E,c S T,j A B,c F M,g5,j L E,e F E,g9,i J S,f3,j S J]), ([P D E G,P M Q R,P Q R T,P F J Q,P E F J,P E G L,N B L M],[a3,a1,e S E,h B J,j L F,i G T]),
  ([N G I K],[a0,a8,a3,a7,a4,a2,a5,a9,b9,c6,e9,e4,m L Q,m Q O,m R G,m R R,g3,d9,b7,e2,b0,g2,c B T,m R K,m R L,m S R,h3,d2,b Q J,i D D,j J Q,y1,m Q B,c8,f8,d J S,d K A,a S Q,f L Q,i B T,m T Q,l1,j Q L,j Q M,f L R,z5,h9,j S R,j S S,m M K,j S Q,n A E,a M L,a O I,a O J,c F A,c7,c F E,c T J,c T K,n A G,j4,n A I,n A J,d T L,a O S,c O G,c T F,c F J,h8,g9,j Q I,m I J,f O E,f R A,u3,g L Q,m S F,t3,n A K,c2,b A Q,h D F,f R I,c F O,j A R,j A S,g L G,c S T,d D G,a R J,h D R,h A E,i R B,e F G]), ([P E G I,N F J K,P I J R,N I M O,P M O Q],[a0,b3,a8,b2,a4,a2,a5,a9,b9,c6,e9,x4,b G L,g3,f1,b0,g2,b I E,b O S,e L L,j8,i D B,f O O,c B M,f E M,f R T,m O J,h9,b E G,g S Q,g S R,t9,f S B,b E O,c G B,g9,a B F,b J K,c M I,e F L,d M F,a G T,j S D,h F K]),
  ([P G M O,N I M Q,P I J R,N F J K,N G L T,N I M O,P M O Q,N G L S],[a0,a3,a4,b9,b O K,g5,j O K,j L F,t9,t3,j L T,b J K,j S D,d M F]), ([N F J K,N I M O,P M O Q,P E G L,N B L M],[a0,a8,a3,a1,a4,a5,a9,b9,c6,e9,e4,x4,b G L,g3,b0,g2,b F K,b I D,c O E,b O S,j4,b F L,a S Q,b L D,c A F,d M I,d J T,a T E,h9,n A M,h B M,c2,a L F,e A G,e S E,e S F,h B J,g7,j L A,i J R,b5,i E F,i E G,c S T,a K G,x2,c F D])
]
private def rsB29 : List (List Lit × List Cid) := [
  ([P M O R,P F J K,P O R S,P E G L,N B L M],[a0,a8,a4,a2,a5,a9,e4,x4,d9,b0,h3,e O Q,f S B,g B I,u7,i D B,d2,c G G,c2,c8,e J G,g L M,a S Q,j L E,a S A,j A B]), ([N E G I,N D F J,P F J K,P K R S,P M O Q,P E G L],[a0,a8,a3,a1,a4,a9,e4,x4,b A L,c2,b0,b K O,a J M,a L F,o8,e S E,j4,a M S,j K L,j K S,b F I,c A E,c8,m B G]),
  ([N I M O,N B L M,P E G L,P M O Q],[a0,a8,b2,a3,a1,a4,a2,a9,b9,c6,x4,n A Q,d9,f1,b0,g2,h3,f Q O,j4,h D L,l7,c A F,g R L,h9,m B D,b1,g9,f3,n A S,i A E,i D B,f M Q,e L T,y9,f E M,i T O,h K I,f8,c K G,a O B,g S F,a O A,g0,g J B]), ([P I M O,P M O Q],[a0,a2,a5,x4,d9,f L S,j B K,h3,m A O,b L B,f T A]),
  ([P M O Q,P E G L],[a0,a8,b2,a3,a4,a2,a5,a9,b9,c6,e9,e4,x4,n B A,d9,f1,b0,g2,n A T,h3,j8,f Q O,j4,e G K,f I E,a I M,c A F,g I T,t9,a I O,h9,c J B,f I K,a B M,u3,c G B,g9,g S Q,j7,f E M,b8,f F Q,i D B,d2,c2,c8,g I M,i J R,c G G,j S D,u7,d M F,b J K]), ([P D E G,N F J Q,P I J Q,N F I K,P K Q R,P E G L],[a0,a8,b2,a3,a7,a1,a4,a6,a2,x4,d4,d L G,e S E,e S F,b7,b K O,b L A,j0,j L B,j L Q,e R T,l E T,c A L,l D D,d G F,d M E,b L G,j S R,b L K]),
  ([N I M O,N F J K,P E G L],[a0,a8,a3,a7,a4,a2,a5,a9,x4,d4,b G L,g3,b7,b0,d R S,o5,b F K,b I E,b O S,c E F,b J J,w0,b F L,j0,d J S,n B D,c2,f O Q,i D B,f S B,f S E,j Q D,l D D,d M E]), ([N F J K,P E F I,P E G L],[a0,a3,a7,a2,a5,d4,n B E,b7,f M A,i F E,d8,j0,f S J,w0,o7]),
  ([P E G I,N K Q R,P E F I,P O Q R,P D I L,N D F J,P D J K,P Q R T,P E I L,P E J K,P A J K,N A E F,N B E F,N F O Q,P K R S],[a0,b3,a8,a2,e4,x4,b A K,f L E,d9,f O R,f9,h3,m B G,i D B,g I F,m D I,c L T,f8,m B L]), ([P I M O,P E F I,P E G L],[a0,b3,a8,a3,a7,a1,a6,a2,a5,b9,e4,x4,n B A,f9,b A M,b7,e L B,f D S,f M A,i E Q,i F A,i F E,d8,u6,j0,f O J,f S J,d B K,o7,b T E,c J M,n2,d I L,d S F,f3,m5,m B D,c0,c I J,c2,e L R,a L F,j L I,m B G]),
  ([N K Q R,N D F J,P O Q R,P D I L,P E F I,P E G I,P E I L,P E J K,P K R S,P E L M,N G O Q,N J K Q],[a0,b3,b2,a3,a1,a4,a2,a9,e4,x4,c J M,n2,d S F,f L E,f1,b0,f O R,h M R,b E E,y9,f O J,m B J,m B K,t6,e K T,f D R,c0]), ([P E L M,P E F I,P E G L],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,b9,e9,x4,d4,f9,d5,b O O,b A M,d9,f1,b7,e2,b0,c B T,n7,d R R,d R S,o5,a S K,b B S,h3,b E E,y9,f L Q,a R D,c E F,b B G,a L F,a M D,h K G,h K I,j Q L,f S B,f R J,c2,i5,c K G,g9,f3,n B J,b T T,j0,f S F,e M A,f E O,f M S,f Q R,i T O,d B E,d K S,f8,g J B,g S F,g0]),
  ([P K Q R,P B D F,N F I K,P A B L],[a0,a3,a7,a4,a2,a5,a9,x4,b7,b0,g D B,j0,c S M,e G M,x2]), ([P E F I,P E G L],[a0,a8,a1,a6,a2,b9,e4,x4,d4,f9,d5,n B K,b A M,d9,o5,u7,h3,a K F,c G G,i B T,i D B,a K E,c2,a L F,e A G,e J G,g I M,g0,n B L,b T E,m B G,f3,j K S]),
  ([P E G L],[a0,b3,a8,b2,a3,a7,a4,a2,a9,e4,x4,d4,n B M,g3,d9,f1,b7,b0,b K O,c G F,c8,b O S,h3,d8,b F I,d2,b F J,f J K,a J M,c2,i A E,i D B,i E S,e L F,w9,f M S,e J O,f O J,j0,m D I]), ([P E G S,P K Q R],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,c6,e4,x4,n B O,f1,b7,e2,b0,g2,b K O,g D B,l5,j0,l B M,c L I,c2,d F G,c E F,a E R,a J M,e A K,e S M,f D A,f J K,a Q F,b F I,u5,c8,f M A,i A I,u4,c S M,f G M,g D K,j M L,g T Q,g T R,j Q D,l B Q,g0,d M E,h S B])
]
private def rsB30 : List (List Lit × List Cid) := [
  ([P K Q R],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,e4,x4,n B O,n B Q,f1,b7,e2,b0,b K O,g D B,l5,i Q E,j0,c2,d F G,i Q F,a J M,f J K,b F I,c8,i A I,u4,i B K,i Q B,c S M,e O I,f G M,g D L,j S K,j S R,h L F,g T O,g T Q,l D D,g K F,d M E,g0,h Q O]), ([N B D F,N D F J,N E L M,N A G L],[a8,a1,a6,a5,n B O,a F J,g0,a E L,l5,a F I,g K F,c L I,h L F,a F S,c J T,a G R,b F I]),
  ([P B D F,N E L M,P M O S],[a0,a8,b2,a1,a4,a6,a2,a5,a9,b9,c6,e4,x4,n B O,x8,d9,f1,e2,b0,j O F,g2,b K O,l5,h3,b T S,c A D,c L I,c2,b L B,z5,h9,a E R,a J M,f A B,f A E,b F I,c8,f M A,f M E,i A I,u4,d L I,e O I,f G M,g D K,g T Q,y5,c7,t6,n A I,o5,n A G,n2,m T M,l6,g K F]), ([N F J K,N I M Q,N I M O],[a0,a8,a4,a6,a5,a9,b9,e4,n B O,x8,b G L,j O K,b0,l5,w0,c O E,d F I,j O A,o5,u4,n A I,g D I,b Q E,t9,b J K,g D M,d M F,j S D]),
  ([N E L M,P M O S],[a0,b3,a8,b2,a1,a4,a6,a2,a5,a9,e9,x4,n B O,n B T,f1,b0,b K O,l5,a E L,c L I,a E R,a F S,f B M,f F I,c I A,b F I,c J T,c L G,f J M,h L F,u4,g7,e K R,e O I,i J R,n B S,n D A,h K Q]), ([P M O S],[a0,b3,a8,a7,a1,a4,a6,a2,a5,a9,b9,c6,e9,e4,x4,n B O,x8,e3,g3,g E E,b0,g2,b K O,l5,i A K,b Q I,c B K,e M A,y9,i E E,i E K,i Q F,c A D,c2,i E M,i O J,a L Q,h9,a J M,e A K,e S M,a D M,b O G,h7,f S B,f J K,e S L,i2,b F I,i J M,j M M,c8,d8,j O O,a S K,f M A,i J L,c I M,f M S,o5,n D A,m R F,d S F,h K G,m B I]),
  ([N I K R,P B D F,N D E I],[a0,b3,a8,b2,a7,a6,a2,e4,x4,n B O,x8,z3,c Q M,f1,b K O,l5,i A K,c2,h7,a J M,f A E,b F I,c8,a S I,i A I,t6,d L I,m B F]), ([P I K R],[a0,b3,a8,a3,a7,a6,a2,a5,b9,c6,e4,x4,n B O,x8,n D D,b7,j O F,b K O,l5,u6,b T S,c I J,c2,d F G,z5,a J M,m M K,f J K,b I T,n B A,b F I,d8,c8,f M K,i E A,i F A,j T E,g D Q,e L R,o7,j L I,b T B,f3]),
  ([P B D F],[b3,a5,a9,e4,x4,x8,v6,n D E,a J S,a K A,f A O,f A Q,h M D,i B F,n D A,w7,f A T,m B G]), ([N J R S],[a0,b3,a8,b2,a1,a4,a6,a2,a5,a9,b9,e4,x4,n B O,x8,v6,n D G,d O B,f1,b0,d J G,d M F,b K O,l5,a E L,b Q E,c L I,c2,b D M,b J K,a E R,a F S,m5,i B E,i B J,i A J,f F I,m B D,f D B,c G G,b F I,g0,c J T,c L G,e A I,e A J,e A L,z1,h K O,m B G,i F A,z3,d L I,d L J,h L F,i S D,i J M,c A R,d R R,m B I]),
  ([],[a0,b3,a8,a7,a1,a6,a2,a5,x4,n B O,n D D,n D G,n D I,b7,b K O,l5,a E L,u6,c L I,c2,d F I,a F S,j R D,j R Q,f F I,b I T,b F I,c L G,i E A,i F A,j M E,e S K])
]

private def rupStepsB : StepTree := .node (.node (.node (.node (.leaf rsB0) (.node (.leaf rsB1) (.leaf rsB2))) (.node (.node (.leaf rsB3) (.leaf rsB4)) (.node (.leaf rsB5) (.leaf rsB6)))) (.node (.node (.node (.leaf rsB7) (.leaf rsB8)) (.node (.leaf rsB9) (.leaf rsB10))) (.node (.node (.leaf rsB11) (.leaf rsB12)) (.node (.leaf rsB13) (.leaf rsB14))))) (.node (.node (.node (.node (.leaf rsB15) (.leaf rsB16)) (.node (.leaf rsB17) (.leaf rsB18))) (.node (.node (.leaf rsB19) (.leaf rsB20)) (.node (.leaf rsB21) (.leaf rsB22)))) (.node (.node (.node (.leaf rsB23) (.leaf rsB24)) (.node (.leaf rsB25) (.leaf rsB26))) (.node (.node (.leaf rsB27) (.leaf rsB28)) (.node (.leaf rsB29) (.leaf rsB30)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_B : checkProof initClausesB origSpecsB rupStepsB = true := rfl

private def initClausesC : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [N J K O], [N G I L,N O R S], [N G I L], [N J K M], [N F I M], [N I L M]]

private def spC0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m3F A B D F, .m3T A B D G, .m1F A B E G, .m1T A D E F, .m3F A D E F, .m3F A D E M,
  .m3T A D F I, .m3F A E F M, .m3F A E G M, .m3T A G I J, .m3F A G I L, .m3F A G I M, .m1F B D E F, .m3F B D E F,
  .m1F B D E G, .m3F B D E G, .m1F B D E M, .m3F B D E M, .m3F B D F G, .m3T B D F G, .m3T B D F J, .m1T B D I J,
  .m3T B D I J, .m3F B D I L, .m1F B E F G, .m3T B E F G, .m3F B E F M, .m2T B F I J, .m3T B F I J, .m1T B G I J
]
private def spC1 : List (OrigSpec) := [
  .m3T B G I J, .m3F B G I L, .m3F B G I M, .m1T D E F G, .m1T D E F I, .m2T D E F K, .m3T D E F K, .m1F D E F M,
  .m3F D E F M, .m2F D E G I, .m1F D E G M, .m3F D E G M, .m1T D E I J, .m3T D E I J, .m2T D E J K, .m3T D E J K,
  .m1F D E J M, .m1F D E L M, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m2F D F I L, .m3F D F I L, .m3F D F I M,
  .m2T D F J K, .m3T D F J K, .m2F D F J M, .m2F D F L M, .m1T D G I J, .m2T D G I J, .m3T D G I J, .m2F D G I L
]
private def spC2 : List (OrigSpec) := [
  .m3F D G I L, .m3T D I L O, .m3F D M O Q, .m1T E F G I, .m2T E F G I, .m1F E F G L, .m2F E F G L, .m3F E F G L,
  .m1T E F I J, .m1F E F I L, .m2F E F I L, .m3F E F I L, .m2F E F I M, .m3F E F I M, .m2T E F J K, .m1F E F J M,
  .m2F E F J M, .m2F E F L M, .m2T E G I J, .m3T E G I J, .m2F E G I L, .m3F E G I L, .m2T E G L Q, .m2T E G M Q,
  .m2F E I J K, .m3F E I J K, .m2T E I L O, .m3T E I L Q, .m2T E I M Q, .m2T E L M Q, .m3F E L O Q, .m3F E M O Q
]
private def spC3 : List (OrigSpec) := [
  .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I L, .m1T F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M,
  .m1T F G L O, .m2F F I J K, .m3F F I J K, .m2F F I J L, .m1T F I J M, .m2F F I J M, .m2F F I L M, .m1T F I L O,
  .m3F F I M Q, .m3F F J K O, .m3T F J O R, .m1T F K O Q, .m3T F K O R, .m3F F M O Q, .m1T G I J L, .m3F G I K R,
  .m2F G I L M, .m3F G I L M, .m1F G I L Q, .m2T G J K R, .m3T G J K R, .m1T G J O R, .m3T G K O R, .m2T G L M O
]
private def spC4 : List (OrigSpec) := [
  .m1F G L O Q, .m1F G M O Q, .m3F G M O Q, .m2F G M Q R, .m2F G M S T, .m3F I J K L, .m3F I J K M, .m2F I J K O,
  .m3F I J K O, .m2F I J L O, .m2F I K R S, .m3F I L M O, .m2F I L M Q, .m3F I L M Q, .m2F I L M S, .m3F I L M S,
  .m2F I L M T, .m3F I L M T, .m1T I L O Q, .m3T I L O Q, .m2T I M O Q, .m2T I O Q R, .m1T J K Q R, .m3T J K Q R,
  .m1T K L M Q, .m3T K L M Q, .m1T K L M R, .m1T K O Q R, .m2T K O Q R, .m2F L O Q R, .m2T M O Q R, .m2F M Q R S
]
private def spC5 : List (OrigSpec) := [
  .m2F O Q R S, .m2F O Q S T, .k5 A B D F G, .k5 A B D F J, .k5 A B D F K, .k5 A B D F L, .k5 A B D F O, .k5 A B D G J,
  .k5 A B D G K, .k5 A B D I J, .k5 A B D J K, .k5 A B D L O, .k5 A B E F G, .k5 A B E G J, .k5 A B E G K, .k5 A B E I J,
  .k5 A B E J K, .k5 A B F I J, .k5 A B G I J, .k5 A B G K R, .k5 A D E F K, .k5 A D E I J, .k5 A D E J K, .k5 A D E M Q,
  .k5 A D F G J, .k5 A D F I O, .k5 A D F J K, .k5 A D G I J, .k5 A D G J K, .k5 A D G K R, .k5 A D I L O, .k5 A E F G J
]
private def spC6 : List (OrigSpec) := [
  .k5 A E F I J, .k5 A E G I J, .k5 A E G J K, .k5 A F I L O, .k5 A G J K R, .k5 B D F G I, .k5 B D F G J, .k5 B D F G O,
  .k5 B D F I J, .k5 B D F J K, .k5 B D F M O, .k5 B D F M Q, .k5 B D G I J, .k5 B D G J K, .k5 B D I J R, .k5 B D I K R,
  .k5 B D J O R, .k5 B E F G J, .k5 B E F I J, .k5 B E F J K, .k5 B E G I J, .k5 B E G M Q, .k5 B F G I J, .k5 B G J K R,
  .k5 B G J O R, .k5 D E F G J, .k5 D E F I J, .k5 D E F J K, .k5 D E G I J, .k5 D E I K R, .k5 D E I L O, .k5 D E J K Q
]
private def spC7 : List (OrigSpec) := [
  .k5 D E J K R, .k5 D E J K T, .k5 D E J L O, .k5 D E J O R, .k5 D E L O Q, .k5 D F G I J, .k5 D F I J R, .k5 D F I K R,
  .k5 D F I L O, .k5 D F I O R, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K R, .k5 D F J O R, .k5 D F J Q R, .k5 D F J R S,
  .k5 D G I J O, .k5 D G I K R, .k5 D G I O R, .k5 D G I Q R, .k5 D G I R S, .k5 D G J K R, .k5 D G J O R, .k5 D I K Q R,
  .k5 D I L O Q, .k5 D I L O R, .k5 D I L Q R, .k5 D I O Q R, .k5 D J K Q R, .k5 D J K R S, .k5 D J O Q R, .k5 E F G I J
]
private def spC8 : List (OrigSpec) := [
  .k5 E F G I O, .k5 E F I L O, .k5 E F J K Q, .k5 E F J K R, .k5 E F L Q R, .k5 E G I J M, .k5 E G I J O, .k5 E G I J Q,
  .k5 E G I J R, .k5 E G J O R, .k5 E G L O Q, .k5 E G L Q R, .k5 E I L O Q, .k5 E I L Q R, .k5 E J K Q R, .k5 E J K R S,
  .k5 E J O Q R, .k5 E K L M O, .k5 E K O Q R, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K R, .k5 F G I K S,
  .k5 F G I O Q, .k5 F G I O R, .k5 F G I Q R, .k5 F G I R S, .k5 F G J K R, .k5 F G J O R, .k5 F G L O Q, .k5 F G O Q R
]
private def spC9 : List (OrigSpec) := [
  .k5 F I K Q R, .k5 F I K R S, .k5 F I L O Q, .k5 F I L O R, .k5 F I L Q R, .k5 F I O Q R, .k5 F I Q S T, .k5 F J K Q R,
  .k5 F J K R S, .k5 F J K R T, .k5 F J O Q R, .k5 F J R S T, .k5 F K L M S, .k5 F K O Q R, .k5 F K O R S, .k5 F K Q R T,
  .k5 F K R S T, .k5 G J K Q R, .k5 G J K R S, .k5 G J K R T, .k5 G J O Q R, .k5 G J R S T, .k5 G K O Q R, .k5 G K R S T,
  .k5 G L O Q R, .k5 I K O Q R, .k5 I L O Q R, .k5 I L O Q T, .k5 J K Q R T, .k5 J K R S T, .k5 J O Q S T, .k5 K L M O Q
]
private def spC10 : List (OrigSpec) := [
  .k5 K L M O R, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M S T, .k5 K L Q R T, .k5 K L R S T, .k5 K M O Q R,
  .k5 K O Q S T, .k5 K O R S T, .k6 A B D E F G, .k6 A B D E F M, .k6 A B D E G M, .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E G T,
  .k6 A B D E I M, .k6 A B D E J M, .k6 A B D E L M, .k6 A B D E M Q, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D F I M, .k6 A B D F L M,
  .k6 A B D G L M, .k6 A B D G M S, .k6 A B D I L M, .k6 A B E F G S, .k6 A B E I L M, .k6 A B E M S T, .k6 A B F I L M, .k6 A B F M Q R
]
private def spC11 : List (OrigSpec) := [
  .k6 A B F M S T, .k6 A B G I L M, .k6 A B G L M Q, .k6 A B G M Q R, .k6 A B G M S T, .k6 A B M O R S, .k6 A B M Q R S, .k6 A D E F G M,
  .k6 A D E F G S, .k6 A D E F G T, .k6 A D E F L M, .k6 A D E F M T, .k6 A D E G L M, .k6 A D E G M S, .k6 A D E G M T, .k6 A D E M S T,
  .k6 A D F G L M, .k6 A D F G S T, .k6 A D F I L M, .k6 A D F M S T, .k6 A D G I L M, .k6 A D M Q R S, .k6 A E F I L M, .k6 A E F M S T,
  .k6 A E G I L M, .k6 A E G L M Q, .k6 A E G M S T, .k6 A E M Q R S, .k6 A F G I L M, .k6 A F I M S T, .k6 A F M Q R S, .k6 A G L O R S
]
private def spC12 : List (OrigSpec) := [
  .k6 A G M O R S, .k6 A G M Q R S, .k6 A M O Q R S, .k6 A M Q R S T, .k6 B D E F G M, .k6 B D E F G O, .k6 B D E F G Q, .k6 B D E F G S,
  .k6 B D E F G T, .k6 B D E F I L, .k6 B D E F I M, .k6 B D E F J L, .k6 B D E F K L, .k6 B D E F L M, .k6 B D E G L M, .k6 B D E G M Q,
  .k6 B D E G M S, .k6 B D E G M T, .k6 B D E G Q R, .k6 B D E G Q S, .k6 B D E G Q T, .k6 B D E G S T, .k6 B D E I L M, .k6 B D E M Q R,
  .k6 B D E M S T, .k6 B D F G I L, .k6 B D F G L M, .k6 B D F I L M, .k6 B D F I L Q, .k6 B D F I M Q, .k6 B D F I M S, .k6 B D F I M T
]
private def spC13 : List (OrigSpec) := [
  .k6 B D G I L M, .k6 B D G J O Q, .k6 B D I J K L, .k6 B D I L M Q, .k6 B D I L M S, .k6 B D I L M T, .k6 B D L M S T, .k6 B D M O R S,
  .k6 B D M Q R S, .k6 B E F I L M, .k6 B E G I L M, .k6 B E M O R S, .k6 B E M Q R S, .k6 B F G I L M, .k6 B F M O R S, .k6 B F M Q R S,
  .k6 B G I L M Q, .k6 B G I L M S, .k6 B G L O R S, .k6 B G M O R S, .k6 B G M Q R S, .k6 B M O Q R S, .k6 B M Q R S T, .k6 D E M Q R S,
  .k6 D F G I L M, .k6 D F I J K L, .k6 D F I L M Q, .k6 D F I L M S, .k6 D F I M Q R, .k6 D F I M S T, .k6 D F L M S T, .k6 D F O Q R S
]
private def spC14 : List (OrigSpec) := [
  .k6 D G I L M Q, .k6 D G I L M T, .k6 D G I M S T, .k6 D M O Q R S, .k6 D M Q R S T, .k6 E F G I L M, .k6 E F I J K L, .k6 E F I L M Q,
  .k6 E F I L M S, .k6 E F I L M T, .k6 E F I M Q R, .k6 E F I M S T, .k6 E F I Q R S, .k6 E F M O R S, .k6 E F M Q R S, .k6 E G I L M Q,
  .k6 E G I L M S, .k6 E G I L M T, .k6 E G I M R S, .k6 E G I M S T, .k6 E G L O R S, .k6 E G L Q R S, .k6 E G L Q S T, .k6 E G M Q R S,
  .k6 E M Q R S T, .k6 F G I L M Q, .k6 F G I L M S, .k6 F G I L M T, .k6 F G I M S T, .k6 F G L O R S, .k6 F G L Q R S, .k6 F G M Q R S
]
private def spC15 : List (OrigSpec) := [
  .k6 F I M Q R S, .k6 F M O Q R S, .k6 F M Q R S T, .k6 G I L Q R S, .k6 G I Q R S T, .k6 G M O Q R S, .k6 G M Q R S T, .k6 I J K M Q R,
  .k6 I J K M R S, .k6 I J K O R S, .k6 I J K Q R S, .k6 I J Q R S T, .k6 M O Q R S T, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D,
  .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A J B G D E, .j44 A J E F B G, .j44 A J E F D G, .j44 A J E G B D, .j44 A J F G D E,
  .j44 A J G I B D, .j44 A J G I D E, .j44 A J G I E F, .j44 A M B D E F, .j35 A M B D E F, .j35 A M B D E G, .j35 A M B D E I, .j35 A M E B D G
]
private def spC16 : List (OrigSpec) := [
  .j35 A M E B D J, .j35 A M E D F I, .j35 A M E D G L, .j35 A M E G I L, .j35 A M F B G L, .j35 A M F D E G, .j35 A M F G I L, .j35 A M G B D E,
  .j35 A M G B D J, .j35 A M G B F L, .j35 A M G E F L, .j35 A O M B D E, .j35 A O M D E F, .j35 A Q M B D E, .j35 A Q M G I L, .j44 B J E G D F,
  .j44 B J E I D G, .j44 B J F G D E, .j44 B J G I D E, .j44 B J G I D F, .j35 B L G D E K, .j35 B M E D E L, .j35 B M E D F G, .j35 B M E D F I,
  .j35 B M E D G L, .j35 B M E D I L, .j35 B M E E I L, .j35 B M E F G L, .j35 B M E F I L, .j35 B M E G I L, .j35 B M E I J K, .j35 B M F D I L
]
private def spC17 : List (OrigSpec) := [
  .j35 B M F G I L, .j35 B M G D E F, .j35 B M G D F I, .j35 B M G D I L, .j35 B M G F I L, .j35 B M G G I L, .j44 B O E I D J, .j44 B O E I G K,
  .j44 B O F I D J, .j44 B O F L D J, .j44 B O G I D J, .j44 B O G L D J, .j44 B O G M D J, .j35 B O M D E F, .j35 B O M D E G, .j35 B O M D E K,
  .j35 B O M D I K, .j35 B Q M D E F, .j35 B Q M D E G, .j35 B Q M D F L, .j35 B Q M D I L, .j35 B Q M D L O, .j35 B Q M E J O, .j35 B Q M G I L,
  .j35 B Q M G J O, .j44 D J G I F G, .j44 D K E I F J, .j44 D K G I F J, .j44 D L E F G I, .j44 D L E G F I, .j35 D L E F G I, .j35 D L E F G J
]
private def spC18 : List (OrigSpec) := [
  .j35 D L E F I K, .j35 D L E I J K, .j35 D L F G J K, .j35 D M E F G L, .j35 D M E F I L, .j35 D M E G I L, .j35 D M E I J K, .j44 D O E I F K,
  .j44 D O E I J K, .j44 D O E L F I, .j44 D O E L F J, .j44 D O E L G J, .j44 D O E L J K, .j44 D O E M E J, .j44 D O E M F J, .j44 D O E M F K,
  .j44 D O E M J K, .j44 D O F I E J, .j44 D O F I G K, .j44 D O F I J K, .j44 D O F L G J, .j44 D O F L J K, .j44 D O F M J K, .j44 D O G I E J,
  .j44 D O G I F J, .j44 D O G I F K, .j44 D O G I J K, .j44 D O G L F J, .j44 D O G L F K, .j44 D O G L J K, .j44 D O I L F K, .j44 D O I L J K
]
private def spC19 : List (OrigSpec) := [
  .j35 D O M F J K, .j35 D O M G J K, .j35 D O M I J K, .j44 D Q E L J O, .j44 D Q E M I L, .j44 D Q E M J O, .j44 D Q E M L O, .j44 D Q E O F I,
  .j44 D Q E O I K, .j44 D Q G L J O, .j44 D Q G M J O, .j44 D Q I L E G, .j35 D Q M G J O, .j44 D R E Q G I, .j44 D R G I F J, .j44 D R L O F J,
  .j44 E J G I F G, .j44 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G I J K, .j44 E M G I F I, .j44 E M K L F I, .j35 E M F G I L,
  .j35 E M G F I L, .j35 E M G G I L, .j35 E M L G I L, .j44 E O F I J K, .j44 E O F L G K, .j44 E O F L J K, .j44 E O F M J K, .j44 E O G L F J
]
private def spC20 : List (OrigSpec) := [
  .j44 E O G L F K, .j44 E O G L J K, .j44 E O G M F J, .j44 E O G M F K, .j44 E O G M J K, .j44 E O L M J K, .j35 E O M F I K, .j35 E O M F J K,
  .j35 E O M G I K, .j35 E O M G J K, .j35 E O M I J K, .j44 E Q F L I O, .j44 E Q F L J K, .j44 E Q F L J O, .j44 E Q F M J L, .j44 E Q F M J O,
  .j44 E Q F O G I, .j44 E Q F O I K, .j44 E Q G L F J, .j44 E Q G L J O, .j44 E Q G M F J, .j44 E Q G M I L, .j44 E Q G M J K, .j44 E Q G M J O,
  .j44 E Q G O F I, .j35 E Q F G I O, .j35 E Q G F I M, .j35 E Q G F I O, .j35 E Q G F L M, .j35 E Q L G J O, .j35 E Q M F I L, .j35 E Q M F I O
]
private def spC21 : List (OrigSpec) := [
  .j35 E Q M F J O, .j35 E Q M F L O, .j35 E Q M G I K, .j35 E Q M G I L, .j35 E Q M G I O, .j35 E Q M G J O, .j35 E Q M G L O, .j35 E Q M I J K,
  .j44 E R F Q G I, .j44 E R G M M Q, .j44 E R G Q F I, .j44 E R G Q F J, .j44 E R G Q I K, .j44 E R G Q I O, .j35 E S G F I M, .j35 E S G L O R,
  .j35 E S G M Q R, .j35 E S M F I O, .j35 E S M F I Q, .j35 E S M G I L, .j35 E S M G I O, .j35 E S M G I Q, .j35 E S M G I R, .j35 E S M G L O,
  .j35 E S M I O R, .j35 E S M L O Q, .j35 E S M L O R, .j35 E S M L Q R, .j35 E S M O Q R, .j44 E T G M M Q, .j35 E T G F I M, .j35 E T M F M S
]
private def spC22 : List (OrigSpec) := [
  .j35 E T M L O Q, .j35 E T M L O S, .j35 E T M L Q S, .j35 E T M Q R S, .j35 F L G I J K, .j35 F L I I J K, .j35 F M G I J K, .j44 F O G I J K,
  .j44 F O G L J K, .j44 F O G M J K, .j44 F O I L J K, .j35 F O I G J K, .j35 F O M G I K, .j35 F O M G J K, .j35 F O M I J K, .j44 F Q G L I O,
  .j44 F Q G L J O, .j44 F Q G M I L, .j44 F Q G M I O, .j44 F Q G M J O, .j35 F Q G I L M, .j35 F Q M G I L, .j35 F Q M G I O, .j35 F Q M G J O,
  .j35 F Q M G L O, .j44 F R L O G J, .j35 F S G I L M, .j35 F S G I L Q, .j35 F S G I Q R, .j35 F S G J O R, .j35 F S G L O R, .j35 F S G L Q R
]
private def spC23 : List (OrigSpec) := [
  .j35 F S G M O R, .j35 F S G M Q R, .j35 F S M G L O, .j35 F S M G O R, .j35 F S M I O R, .j35 F S M L O Q, .j35 F S M L O R, .j35 F S M L Q R,
  .j35 F S M O Q R, .j35 F T G I L M, .j35 F T G I M S, .j35 F T M L O Q, .j35 F T M L O S, .j35 F T M L Q S, .j35 F T M Q R S, .j44 G Q L O J K,
  .j35 G Q M I L M, .j35 G S M I L M, .j35 G S M I O R, .j35 G S M L O Q, .j35 G S M L O R, .j35 G S M L Q R, .j35 G S M O Q R, .j35 G S Q I L M,
  .j35 G S Q L O R, .j35 G T M L O Q, .j35 G T M L O S, .j35 G T M L Q S, .j35 G T M Q R S, .j35 G T Q I L M, .j35 G T S M Q R, .j44 I M K L J K
]
private def spC24 : List (OrigSpec) := [
  .j35 I O L J K M, .j44 I Q L O J K, .j35 I Q L J K O, .j35 I Q M J K O, .j44 I R L O J K, .j44 I R L Q J K, .j44 I R M Q J K, .j44 I R O Q J K,
  .j35 I R M J K O, .j35 I R Q J K O, .j44 I S L O K R, .j44 I S L Q J R, .j44 I S O Q J R, .j44 I S O Q K R, .j35 I S L J O Q, .j35 I S M J K R,
  .j35 I S M J O Q, .j35 I S M J O R, .j35 I S M J Q R, .j35 I S M O Q R, .j44 I T M S J K, .j44 I T O Q R S, .j44 I T O S Q R, .j44 I T Q S K R,
  .j35 I T M J R S, .j44 J S L Q O R, .j44 K S L M Q R, .j44 K S O Q Q R, .j44 K T L M R S, .j35 L S M O Q R, .j35 L T M O Q S, .j35 L T M O R S
]
private def spC25 : List (OrigSpec) := [
  .j35 L T M Q R S, .j35 M T S O Q R
]

private def origSpecsC : SpecTree := .node (.node (.node (.node (.leaf spC0) (.node (.leaf spC1) (.leaf spC2))) (.node (.leaf spC3) (.node (.leaf spC4) (.leaf spC5)))) (.node (.node (.leaf spC6) (.node (.leaf spC7) (.leaf spC8))) (.node (.node (.leaf spC9) (.leaf spC10)) (.node (.leaf spC11) (.leaf spC12))))) (.node (.node (.node (.leaf spC13) (.node (.leaf spC14) (.leaf spC15))) (.node (.leaf spC16) (.node (.leaf spC17) (.leaf spC18)))) (.node (.node (.leaf spC19) (.node (.leaf spC20) (.leaf spC21))) (.node (.node (.leaf spC22) (.leaf spC23)) (.node (.leaf spC24) (.leaf spC25)))))

private def rsC0 : List (List Lit × List Cid) := [
  ([P A B D,P D E F],[a8,a1,a6,a9,b G L,b G M,v9,c K I,b K O,l1,c A B]), ([P F G I,P D E F,P R S T],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a5,a9,v2,a B S,a J G,a J R,j5,l0,b S K,b S M,n8,x5,b F S,b G A,e6,d D T,c K B,b T O,b Q G,b T B,b B E,b F L,c F A,a K F,c S F,c F D,c S J,b B Q,d B F,b M G,b A Q,b B S,b F B,a Q F,c I F,c K R,c L A,c G B,b J M,b J O,a O I,c T M,c T R,l1,b M T,c O J,c I L,b A E,c M K,j3]),
  ([P D E F,P R S T],[a0,a8,b2,a3,a7,a1,a4,a5,a9,d E D,a B S,b L L,l0,a J B,v9,b B A,b F S,a J A,b L E,b L F,b L G,u1,d1,b T O,f8,c T K,a F E,b D S,b G A,d D T,b T G,a L A,c S A,c R K,d B F,a T O]), ([P F I L,N D I J,P R S T,N A B D,N K R S,N L Q R,P E F I,P D E G],[a0,b2,a3,a7,a1,a4,a6,a2,a9,a G M,d A S,j5,l0,b R I,c K J,a G L,x5,b F S,b G A,b M A,b M G,b L R,b T O,b Q G,b S J,d A O,a E O,c K D,b F L,g0,c M R,b E A,c O L,d B F,c O O,a S T,b A Q,b E J,c L A,c G J,c F L,j6,c O Q,a O D,d1,a T K,a T M,c M M,j3]),
  ([P B D F,P D E G,P R S T,P E F J,N J Q R,P I L Q,P I J R,P J K R,P D F I],[a0,a8,a3,a7,a1,a4,a6,a5,b M O,b M Q,b M S,c E B,c R L,d B G,d D J,b L D,b Q E,b Q G,c B R,g0,u5,c A L,c D D,a Q L,a T R,a T S,a B F,c M E,c O M,b J R,d A O]), ([N E G I,N A B D,P R S T,N J Q R,P I J R,N L M T,P E F I],[a0,a8,b2,a3,a7,a1,a4,a6,a5,a9,d E E,a S E,l1,e6,d D T,c K F,a B T,x5,b M T,b L R,a F R,b B M,a F Q,a K L,t4,d E F,b T E,a T J,b E D,b E E,c R L,d B K,d D S,a S M,b E J,b E R,d E G,a O E,c I R,b O D,c F E,b G A,b Q G]),
  ([N A B D,N L M T,P R S T,N J Q R,P I J R,P D F G,P E F I],[a0,b2,a3,a7,a4,a6,a9,d E I,e6,d D T,j5,l0,a I F,b R S,x5,b F S,b G A,b T O,h6,b S J,b F L,a G B,c8,c O G,d B F,b E J,c I T,c R J,a O D,c5]), ([N J K R,P D F I,P R S T,P A B D,N F G I,N K R S],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a9,d E E,b A Q,b B S,b E J,b Q K,j5,l0,c R I,c R L,a S L,x5,b F S,c L F,b Q L,c G E,c K J,b T O,b I B,b G A,b I D,b I F,b G O,b F L,c G O,b L D,c R D,l1,c F Q,c Q T,c B Q,c O E,c O G,j3,c I Q,b D M,e2,c J Q,a R O]),
  ([P M Q R,P I L Q,P E I L,P A B D,P R S T],[a8,a3,a1,a6,b S J,b T G,c8,c M F,l1,b G O]), ([P L M Q,P A B D,P E F L],[a8,a1,a6,a5,a9,a J R,b R S,c M O,l1,b G Q]),
  ([N L M T,N F G I,P R S T],[a0,a8,b2,a3,a7,a1,a4,a5,a9,d E E,a J B,a T F,b D E,b D F,e6,d D T,a J R,l0,a J A,b T M,b F S,a S L,b T O,a G Q,d E J,b F L,a G O,b G T,a S R,a G K,d E M,b G A,b S J,d E L,c O A,d B F,b A Q,d E K,c I F,a R J,b I I]), ([N F G I,P R S T],[a0,a8,b2,a3,a7,a1,a4,a6,a5,a9,d E E,d E O,a J B,l0,a M A,b R A,b S A,d A Q,a J A,b F S,a L T,a F R,l1,a S L,b T O,a F Q,b M E,b R K,c Q R,c M L,a T J,b G S,d B D,b M S,t4,b E Q,a O E,b O F,c I R]),
  ([P R S T],[a0,a8,b2,a3,a7,a4,a6,a9,d E E,d E Q,l0,b Q J,b R F,b S K,b S M,b F S,a E D,a S K,b G A,e6,d D T,l1,b S J,b T B,c8,a K F,d B F,c R Q,b F B]), ([P E F I,N E M Q,N D F I,N L M T,P O R S,N K O Q,N L M S,N J K R,P E I L,N F M O,N E F G,P F I L],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a9,d E R,b R G,b G E,d D L,b L K,a L J,l0,b K G,b O K,a F E,a T G,a S K,a L I,b F S,a O O,a T O,c R Q,a I S,b I O,a K O,a S I,b A F,b F A,b F D,c L G,c L I,a K M,b F F,a D T,d B A,a T I,c A E,c A F,c D Q,d D Q,a Q D,a Q Q,b I Q,b F G,c E I,c I B,c Q J,c M S,a M F,n7,a T L,m8,c Q B,d D I]),
  ([N G J K,N F M T,N K O Q,N F M S,N I L Q,P I J R,P E J K,N E F L,N K Q R,N J K R],[a0,a7,a4,d E R,b F A,a K O,c K Q,c L O,d B A,b F F,c T F,d B M,b G J,c T Q]), ([N E M Q,N J K R,P F G I,N A B D,N K O Q,N I L Q,P E G I,P O R S,N F M O],[a0,b2,a3,a7,a1,a4,a6,a5,a9,d E R,a L J,c R R,a I F,a J G,a J R,l0,a L Q,b Q J,b R F,b R T,b S A,c K I,o4,a L I,a I E,a J F,b F S,b F T,b G A,a O B,b G E,d D L,c R O,b M G,a I S,d1,c L L,a T G,d E S,v8,a Q F,a Q T,a S L,a S T,b K I,c A M,a E J,b J L,b J M,c A O,c K M,b O I,b J S,c K Q,d E T,b J F,b J G,c T E,c J A,c E Q,c F A,a O I,b M T,b A A,b A B,d B L,c M K,c Q E,c Q I,f4,d B Q,c T F,b F J,c T S,c T J,q8,c L T,d D G,b A D])
]
private def rsC1 : List (List Lit × List Cid) := [
  ([N J K R,P F G I,P M Q R,N A B D,N I L Q,P E G I,P O R S],[a0,a8,b2,a3,a7,a4,a6,a9,d B B,l0,b R F,c K I,b F T,b R Q,d F A,b K M,a B K,j8,a Q S,a B M,c R Q,a R E]), ([N B E M,N O Q R,N G I O,P L Q R,N J O R,N A B D,P F I L,N F I J,N E F G,P B D I,P E F M],[a0,b2,a3,a7,a4,a6,a2,a9,b A T,a D O,c D R,c D K,c D Q,b S K,a S A,c I S,a D S,b G A,a O L,a S J,y5,c E L,c S I,b A R]),
  ([P E F I,N O Q R,N J O R,N E I J,P O R S,N A B D,P B E M,P M S T,P E I L,N D F I,P G K O,N E F G,P L Q R,P I O Q,N E M Q,P F I L],[a3,a1,a4,a6,a9,a G D,c M S,b L K,b O K,b K J,a T K,c I B,c I D,a S K,a O O,a O J,a O L,c R M,b I O,b I Q,a R B,c B T,c Q J,c Q M,b A G,c E G,c M Q,b A R]), ([P F G I,N A B D,P M Q R,N K O R,N I L Q,P E G I],[a0,b2,a3,a7,a1,a4,a6,a5,a9,d E R,a L J,a I F,a J G,a J R,j5,l0,b O L,b Q J,b R F,b R T,c K I,b G K,a I E,a J F,b F T,a O B,b G E,d D L,y5,o9,b M G,b R Q,d1,b S D,a M I,d B E,d B F,c R R,n2,j9,d B A,a F E,b F I,d D Q,a F D,a K R,w6,a E O,t4,c S G,a T D,d F D,b O M,b O O,c L L,a Q F,d F E,a Q T,a S L,b K I,b J L,c T G,c T I,c K O,c L M,c L Q,a O R,c G J,b A R,b I O,a O L,c E G]),
  ([N D F I,P I O R,P O R S,N O Q R,P B E M,P M S T,P E I L,N G L Q,N A B D,N B E G,P D F G,N J O R,N F I O,N F I J],[a4,a6,a9,a Q K,a F E,c I D,j5,b T Q,q1,a O L,x5,b I O,b I Q,b J T,c Q J,c R T,c E G,b A R]), ([P J K R,P F K O,P O R S,N A B D,P F I L,N O Q R,P B E M,N F I J,N F G I,N E M Q,P E G I,N I L Q],[a0,a8,b2,a3,a1,a4,a6,a5,a9,a G E,d B F,w6,a T F,b D D,b T K,a I F,b O L,b R T,c M S,c O E,a M O,a I E,b S F,b G E,b D K,a M I,b M G,b R M,c O I,j9,a Q F,d F G,d1,c G E,a O E,b J S,c G I,c Q J]),
  ([N B D F,N E M S,P E G I,P I K R,N D G I,N O Q R,P I J R,P O R S,N E M Q,N J K R,P F K O,N G I R,N A B D],[a7,a6,a9,d E R,a E K,a K I,a O D,a O E,b F L,b S A,c F M,c J R,c G I,c I K,b E K,b E M,c Q J,c O E,a M F,n7,b A D,m8,c Q F,d D I]), ([N O Q R,P F I L,P O R S,N E M Q,N A B D,P B E M,P E G I,N F I J,N F G I,N I L Q,N K O Q],[a0,a8,b2,a7,a1,a4,a6,a2,a9,d E R,a I T,b E Q,b F K,a T F,b D F,b F L,a D B,a I F,d A T,j5,l0,b O L,b R T,d F I,c O G,b G I,x5,b F T,b G E,b D O,o4,a I S,b O I,c L J,c L K,c J A,b D G,b D I,a O Q,a O I,a L L,b I Q,b M T,c Q G,d F J,c5,c B S,c R J,a T O]),
  ([N L O Q,P I K R,P E G L,N A B D,P M S T,P D F G,N D M O,N E M O,N K Q R,N J Q R],[a0,a7,a1,a4,a6,a9,d E R,b B O,d B A,c L L,j5,b M G,a M G,l5,b E I,x5,a Q F,o4,c G T,c I T,d B L,b J S,a O D,c Q I,c5,b D R]), ([P D F J,N D G I,P G J O,N E M Q,N G I O,N O Q R,N B E G,P B D F],[c I J,c B S,b E L,c O F]),
  ([P B D F,P I O R,P O R S,P B E M,P M S T,P E I L,N O Q R,N B E G,P D F G,N G L Q,N F G L,N F J K,N J O R,P G J O,N E M Q,N G I O,N A B D,P B F G],[a4,a6,a9,a D E,a D L,b M T,a S D,c I L,d F M,a O L,a Q L,q1,b T Q,c M T,b I O,b I Q,b A R,c Q J,c E G]), ([P B E M,N A B D,P O R S,N F G I,P E G I,N I L Q,P M Q R],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a5,a9,a G E,a J B,a S G,a T F,v9,b D D,b D E,b O O,a D B,d B B,a I F,l0,b O L,b R T,b R G,a L I,b O J,a G F,a I E,b F S,b G E,d D L,b M G,a G B,a I S,b R M,c L J,c L L,j9,d D B,b D G,a Q F,x7,d F L,c O A,d D Q,b E Q,d F K,a J E,a J S,b E E,c R L,b E F,b S F,c O E,b D K,d F O,a O E,c G I,c G S,c Q J,b J S]),
  ([N A B D,N I L Q,P E G I,P M Q R,N K O R],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a5,a9,d E R,d F F,a L J,d B B,a I F,j5,b R T,c K L,b G K,a G E,a S G,x5,b G E,d F Q,b R M,c D F,c D M,c D Q,j9,c G A,a Q B,t4,a B D,c D K,c D J,a G A,b A J,b A K,b A L,c I S,d D Q,b S E,b S F,a O L,b A M,b E Q,c R S,c I O,a O E,c D D,c D I,q1,a T J,c R T,c D O,b A R,c E J]), ([P B D F,N I L Q,N J O R,P L R S,N L M T,P O R S,N L M S,P E I L,N F M O,P A B D,P M Q R,N A E G],[a0,a8,b2,a3,a7,a1,a4,a6,a5,a9,a B B,v2,c A A,a R A,d D L,c R R,d B B,b I G,a J R,a T F,c K L,a S L,a T J,b I I,b R F,b I B,a G K,b I R,b K G,a S K,a D R,b T S,c R Q,a D Q,a R O,a R Q,b F A,a F T,c G F,d B A,a F S,b I D,b I E,d D Q,b I L,c O A,d E S,a D I,c I E,d B F,a R T,b F E,c Q M,v4]),
  ([P J O Q,P I J R,N I L Q,N E M T,N G O R,N K O Q,N D E L,P D J O,P D G J,N D M Q,N I L S],[a0,a4,d E R,v4,c J O,a L J,a K Q,d B R,b F F,b G J,d B M,y7]), ([N D F G,N O Q R,P O R S,N I L Q,P M Q R,P E G I,P A B D,N B D F],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a9,d E R,a M R,v2,a D F,a R G,a R I,b F L,a B A,a L J,d B B,j5,b R T,c K I,c K L,a R O,a A T,b G E,b R Q,b I B,a F T,b K E,c F O,c G F,b R B,c R Q,c G A,a F S,a B I,b I D,b I E,b I F,j9,a Q O,b I L,b K F,c O A,c Q D,c Q S,a D J,a R R,c T D,a R T,d F T,b F E,b4,a I R,z3,c Q L,b F R,c S K,y7,b F F,d B M])
]
private def rsC2 : List (List Lit × List Cid) := [
  ([N E L O,N E M Q,P E G I,N F G I,N B D F,N O Q R,N D E L,P F J O,P D F I],[a4,m2,h7,a R K,b E F,c R I,c O E]), ([N E M S,P I K R,P E G I,N E M Q,N F G I,P O R S,P E L O,P L O Q],[a0,a7,d E R,c Q L,z3,a I L,d B E,c Q J,o4,b D K,d B Q,c O E]),
  ([N E M Q,P F J O,N B D F,P D F G,P E G I,P O R S,N O Q R,N D E L,P D F I],[a0,b2,a7,a1,a4,a6,a2,a9,b F L,b T K,a I F,c F R,c8,d A S,d A T,j5,b R S,a M O,c O G,d G B,c F T,b G I,x5,b G A,b D T,a I S,d F R,c O B,b D G,d G D,b I E,c G D,c G R,c R J,a R K]), ([P F J O,P D F G,P O R S,P M Q R,N B D F,P E G I,N O Q R,N D E L],[a8,a3,a7,a1,a4,a6,a5,a9,a I F,a K G,j5,c F S,x5,a J A,a R J,d G E,b K M,q0,c B A,c G E,c G F,b E D,c R L,a Q M,b S E,a Q L,c B B,c I M]),
  ([P E M Q,P J O Q,N G L Q,N J O R,P A B D,P D J M,P M Q R],[a8,a3,a6,a9,b K M,b Q I,j5,c A T,c G F,x5,a R T,a Q M,c J K,c B B]), ([N O Q R,P A B D,P M Q R,N I L Q,P O R S,N B D F,P E G I],[a0,a8,b2,a1,a4,a6,a2,a5,a9,d E R,a M R,d G A,a L J,d B B,a I F,a L G,j5,b K J,b R T,c K I,c K L,b Q J,a J Q,b G E,b R Q,b I B,a J B,b D F,b S D,a R L,d G F,j9,a F L,b E L,a K B,x7,v1,b E M,b G J,d B M,b S G,d G G,c O F,j2,a R T,v4,c J F,y7,b I F]),
  ([N I L Q,P E G I,P M Q R,P L R S,N K O R],[a0,b2,a3,a7,a1,a4,a6,a2,a9,d E R,d F R,a L J,a I F,d A S,j5,l0,b K J,b R T,b S A,c K I,c K L,b G K,a I E,b F S,b F T,b G E,d D L,b I B,b R Q,b S D,c R R,j9,d F S,a R J,d G I,c F T,b L B,d D D,d D Q,b D T,c B M,a T E,b A J,b E B,b F M,d B A,b I L,b K B,c G E,a M I,b F A,q8,b I E,b I F,o4,c R Q,c Q O,a Q J,c J I,c J J,b Q J,a R S,b D J,d B L,c Q E,i5,a O A,d D G,b E G,b D L,c Q F]), ([N B D F,P I L Q,N G M Q,N A E M,P F K O,P E G L,P O R S,N D E M,N F M Q],[a0,a8,b2,a3,a7,a4,a6,a5,a9,a R M,a M D,a L J,a I E,c S F,a J R,j5,j8,c G F,c T T,c M F,a J B,a R F,a F M,x5,a Q M,a R O,b G A,a B L,a J A,a F A,c B B,a R A,a R J,b R T,c G E,b G E,d D Q,b E D,b Q Q,d G F,b S E,j9,b E L,c I O,a O E,c A J,z6,a R T,c J L]),
  ([P E G I,P M Q R,P M R S],[a0,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,d E R,a I F,b T J,b S T,j5,b R T,c K I,c K K,a M L,d B D,b S B,b G E,y5,b S I,b G G,d B J,b S D,b G K,d G J,a M B,c8,c S F,d D D,b K M,q0,b O O,a T F,b E Q,d G K,c D G,c D I,c S A,a T J]), ([P E M Q,P I L Q,N E G M,P M Q R,P Q R T,P D E G],[a3,a1,c O K,c O T,a L D,b M F,b M B,d A R,a I I]),
  ([N G M Q,P A D E,N E G M,P O R S,P M Q R,P L O R,P I L Q,N D J K,N D F I,N D G M],[a0,a8,b2,a3,a7,a4,a6,a9,c M F,a T J,a L J,b T D,j5,a S R,c S A,a M Q,x5,a E E,b J I,v2,v9,a O L,a J D,b S L,c S F,b S Q,b G E,b K R,b O S,b S O,d6,c D T,j9,c A K,a Q B,a T D,c B E,c M I,c E M,b A R]), ([P I L Q,N D F I,P M Q R,N D E M,P O R S,P D E G,N K L Q],[a0,a8,a3,a7,a1,a4,a6,a2,a5,a9,a E L,a E M,a M B,a T J,a L J,b T D,b S T,a J R,j5,c K J,a L K,b G F,a M E,d G M,a I S,a Q I,c J E,c G T,a Q R,b A K,a B J,a M Q,d G O,b L A,b Q E,b S S,d A R,a B Q,c E E,a J I,c R G,c A K,a T F,v9,a Q A,a S L,a T B,b K A,c B K,a E J,b G L,c S M,c S R,c T A,a O L,c L R,c E K,d D K,b A R,a T D,c L S]),
  ([P G M Q,N O Q R,P O R S,P B D J,P M Q R,P F I L,N D E M,N E F I,P B D I],[a0,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,b L A,b Q E,b S I,b S S,a L J,b T I,a J R,c G E,c E D,c E E,c E F,c K K,a J I,c R G,a M J,b A K,c D B,l1,v9,a Q A,a Q T,a S L,d G Q,c B K,c B L,t2,u1,b A L,c S L,c S R,c S S,b G E,c E K,c T L,b A R,j9,c L Q,a T D]), ([N F G I,N O Q R,P B D J,P O R S,N G M Q,N D F J,N E F I,N E F J,P F I L,P J K Q,P A D E],[a0,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,a D G,a J B,v9,b D D,d A T,a J R,d1,a J A,b G I,a S L,a L B,b J I,b J J,b J K,b J L,b T T,c R K,c S A,c S L,b J A,a T O,b G E,c D B,d B F,w6,c T L,c S S,c S B,j9,a T K,a T D,c L Q,b A R,c E L,x0,h0,b J E]),
  ([N B G I,P I O Q,P F G I,P M Q R,P B G L,P B D J,P D J O],[a8,a3,a6,a9,c E L,a Q B,j5,c S G,x5,b K R,c B E]), ([N J O Q,P F G I,P O R S,N E G I,P A B F,P M Q R,P B D J,N O Q R,N E J K,N B F I,N D E M,N E M O],[a0,b2,a7,a6,a9,b A R,b B T,a J G,b S L,c G F,c E J,c7,b G E,a S T,d B E,w6,b S Q,c E M,d G T,c D T,b I S,b I T,c S G,c T E,b A B])
]
private def rsC3 : List (List Lit × List Cid) := [
  ([N O Q R,P A D E,P M Q R,P O R S,N E G I,P B D J,N D E M,N E M O,P F I L,N D F J,P B D I],[a0,b3,a8,b2,a1,a4,a6,a9,b O B,l1,b B G,b T K,c G T,c L L,j5,c G F,a E M,a M O,a F O,c K J,l5,a G J,d G R,c M G,d G S,b K O,h3,b S L,b T R,b G E,b I R,b S O,d I A,j9,c M I,b A G,a T D,c A I,c D B,c S I,c D T,b I S]), ([N L M S,N D J K,P O Q R],[a0,b2,a3,a7,d D L,d D Q,l5,d B A]),
  ([N E M Q,N A B D,P M Q R,P O R S,N E G I,N D E M,N D F J,P F I L],[a0,a8,b2,a3,a7,a4,a6,a2,a9,a Q I,l1,c G G,l0,a E M,t4,b F S,c K J,a I S,c G T,a O L,d I B,b T A,d I D,c R R,b S L,c S L,a S L,v9,b J J]), ([N A B D,P F I L,P M Q R,N I L Q,P M Q T,P O R S,N E G I,N D E M,N D F J],[a0,b3,a8,b2,a3,a1,a6,a2,a5,a9,d I E,a I D,l1,c G G,b S T,a L Q,b O O,c O T,a I B,a E M,t4,a I O,a I Q,b M F,c K J,c Q Q,c D K,a I M,a L E,b A L,c J M,c D L,b G E,a I G,a O S,b S L,c S L,b S R,v9,c R E,b I M,a S B]),
  ([N D F I,N D E M,P M Q R,P M Q T,P O R S,N E G I,P B D F,N K L Q],[a0,a8,a7,a1,a6,a2,a9,l1,a T J,c G G,a E M,d G Q,a F B,c K J,m7,c A B,v2,b K O,a S L,a J B,a J A]), ([N D E M,P B D F,P M Q R,P O R S,P M Q T,N E G I,N K L Q],[a0,a8,b2,a3,a7,a4,a5,a9,d I G,l1,b B F,b B G,a J R,l0,a F I,b I G,d1,b M R,c D I,c E B,a E M,a J Q,b F T,a E I,a F M,b E B,c R L,j9,b O O,b Q E,a F L,b Q D,a S M,c J G,a E T,c L E,c L B,a O M,a T D,a T A,c M I,q6,b E L,b O G,d D Q]),
  ([P L M S,N I M S],[a9,a L R,a L S]), ([N E G M,P G J O,P M Q R,P E J M,N J O R,N G M Q,P B D F,N D E F,N O Q R,N J Q R,N G M O,P E F J],[a0,a8,a3,a1,a4,a6,a5,a9,a S F,a G S,c L B,b S T,a B T,a G O,q1,b E L,d B D,c D D,b O A,c M I,b E Q,b J A,a F Q,a T D,c L D,a E O,a Q E,c A D,c A R,c F J,b J G]),
  ([N F I L,P B D F,P M Q R,P A E G,P D E G,P O R S,N E G J,P I J Q],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a5,a9,c R F,a T J,b B A,b E B,b E D,a L J,c R L,b S T,j5,l0,a J O,b M R,c E B,a G Q,b L L,d B D,x5,b F T,j9,d D B,d I J,b Q E,a G T,a S M,b L R,b Q D,b B K,b G E,d D Q,b E Q,d I K,b K L,d A E,c K S,c K T,c L A,q1,b E L,a Q E,c D D,c A Q,b J A,b J G,a B E,c F J,a O T,c A D,c F G,a T D]), ([P F J K,P L O Q,P E F I,N E M Q,N D F I,P O R S,N G M S,P I K R,N F G L,N F G I],[a0,a7,a4,d E R,c R I,c R J,h0,d0,d A E,a T K,d B E,c M S,o4,d B Q]),
  ([N F J K,N G M S,N I L Q,N E G L,P F J Q,N D F J,N D E F],[a0,a3,a T O,a S M,d B F,c M B,d A F]), ([N D E F,N E M S,N K Q R,P O R S,N E M Q,P D E G,P I J Q,P A E G,P M S T,P F I L,N E I J,P B D F,N D G I],[a0,a8,b2,a3,a7,a1,a4,a6,a2,a5,a9,d E R,a E D,a F R,d A S,j5,l0,d1,b M K,c F K,a F Q,x5,b F T,a E E,a J A,a F B,b L R,c5,a Q F,a S L,b R M,c K D,c K J,c M R,d D B,a T I,t7,b J R,c A Q,a T R,b J F,d I O,c E R,c R I,c R J,d I M,h0,d A E,b F L,d B A,a T K,d B E,d A G,q8,c Q A,o4,c M J,d B L,a T L,c9,d D G]),
  ([N L O Q,P F J K,P B D F,P D E F,N D G I,N L M S,N E G L],[a0,b3,a8,b2,a3,a7,a1,a4,a9,d E R,v2,b B L,c K E,a F R,a T T,b G E,d D L,b B O,b F L,d B A,l0,a F Q,a L I,b M G,d I D,a M I,b B R,b F S,t4,a Q F,o4,b L B,b Q F,b T A,b T F,a B G,c B O,c E T,c I G,c R K,b A I,b K D,b J I,c T J,c K A,c M A,c T B,a S Q,d B L]), ([P G L O,P F G L,P M Q R,P B D I,P O R S,P L O Q],[a3,a7,a9,b S Q,c S J,b A K,b O S,c D S]),
  ([P F G L,P G J K,P O R S,N J K R,N E G L,P M Q R,P B D I,P L O Q,P B D F],[a8,b2,a7,a1,a4,a6,a9,l9,x9,l0,a G I,c L A,b F T,v9,a S T,h3,c D B,c D A,c D T,c R Q,d9]), ([N J K R,P F J K,P O R S,P D E F,N E G L,P M Q R,P L O Q,P B D F,N D G J],[a8,b2,a7,a1,a4,a6,a9,v2,b A F,a F Q,c R L,j5,l0,t4,b F T,d I T,a J D,v9,b L E,t2,c R K,c S T,b Q D,a E B,c E A,c D B,c K R,a S T])
]
private def rsC4 : List (List Lit × List Cid) := [
  ([N F G L,N O Q R,P D E F,P F I L,P O R S,P F J K,P L O R,P M Q R],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a5,a9,v2,a J D,a M R,c R E,a K A,c R J,a J R,l0,v9,b Q B,n8,b D A,b L E,t2,a E A,c D E,c R K,c S Q,c S R,c T A,c D B,b K T,b Q D,c K Q,a T D,c E A,c E E,a E R,c L S,a Q A,a O L,b A R,c B K,c E K]), ([P D J O,P A B F,P O R S,P I O Q,P F G I,N E G I,P M S T,P M Q R,P B D J,N G L O,N B F I],[a8,a1,a6,a9,c E M,c E J,a S E,d G T,a B T,c D T,b M T,b I S,b I T,c S G,c T E,b A B]),
  ([N D E J,P F G I,P M Q R,P J K R,P F G L,N O Q R,P O R S,N E G I,P M S T,N G L O,N A B D,P F I L],[a0,a8,a3,a1,a4,a6,a5,a9,w6,l1,b B G,a J I,j5,h3,b S S,x5,b S O,b L R,j9,c L A,a T D,a E S,a Q G,a E R,b T R,a O L,b I R,d J D,b A R,c M D,c M I,b S R,i6,d B F,b K R,c S F]), ([P F J K,P D E F,P O R S,N E G I,P B D F,P M Q R,N L M S],[a0,a8,b2,a3,a7,a1,a4,a6,a5,a9,v2,a S E,l1,b B G,b G E,c R L,a J R,j5,a B T,n8,x5,b M T,b L R,a F R,d I R,d D Q,d J A,d B E,w6,d J B,a G I,b S Q,v9,h3,b S O,d J E,j9,c D A,c D B,b A G,c D T,b O S,c S G,c S I,c I I,b B T]),
  ([P F G I,N G L O,P M Q R,P O R S,P J K R,N E G I,P M S T,N O Q R,N A B D,P F I L],[a0,a8,a3,a1,a6,a9,a J D,w6,a I D,a S E,b B G,j5,h3,d J E,a B T,b S O,c D A,c D B,b M T,j9,c D T,b B K,b O S,c S G,c S I,c I I,b B T]), ([P B G I,P F J O,N D F I,N E J K,N O Q R,P I O Q,P D E F,P E F G,P M Q R],[a3,a1,a6,a9,b L E,b J A,c E F,b T T,b Q E,a Q G,c S B,c S D,c I A,b B T]),
  ([N G L O,N O Q R,P B D J,P D E F,P M Q R,P O R S,P F I L,P J K Q,N E J K,N D F I,P M S T,P J K R,N E G I],[a0,a8,a3,a7,a1,a5,a9,v2,a I J,w6,b B G,b L K,l0,d J G,a I K,a K S,a J B,v9,a G J,a J A,t2,u1,a F E,c T A,c T L,j9,q1,d J I,a Q B,c D B,a Q G,a T D,d G S,b J D,c E A,x0,c L S,b A R]), ([N L M S,P B D F,P O R S,N E G I,P M Q R,P D E M],[a0,b3,a8,b2,a3,a7,a1,a4,a6,a5,a9,a L F,a I D,a R A,a S E,l1,b B G,b B I,b E O,b G E,b Q I,d D L,a D D,a J R,l0,a I B,a B T,d I L,b M J,b O J,b F S,b M T,a J M,d1,a G B,d I Q,c J B,b L K,b L M,b L O,v2,d J F,a F B,a G R,a J K,b B B,b B D,a F K,a J L,d B A,d B E,a F J,d D Q,a O L,d J J,b Q B,b S Q,d A E,a E A,a J D,a Q B,c D B,v9,b J E,a Q G,t2,u1,c E A,c E E,d G S,c S R,c T A,c T L,a Q A,b L A,j9,c B K,a T D,c E K,c L S,b A R]),
  ([P B D F,P O R S,N E G I,P M Q R,P M Q T,N K L Q],[a8,a1,a6,a9,d I I,a I D,a R A,l1,b B I,d J K,d I L,b S L,b R J,c S L,a J B,v9,a J A,t2,a S L]), ([P F I L,P L O Q,P I J R,P O R S,P F K O,P M Q R,P D E G,N K Q R,N E I J,P I J Q,N B D F,N D I J,P E F I,P D F I],[a0,b2,a3,a7,a1,a4,a6,a5,a9,d E R,a G M,a F G,b Q O,j5,l0,b Q M,c G E,c K J,a G L,a F F,d B D,x5,b F T,d D Q,q0,b G O,b L T,b M A,b M G,b L R,b D B,c M R,c O A,a O D,a O E,t4,a Q F,l9,a D K,c A Q,a J J,b J F,b J G,b D S,c E S,e1,a E F,c K T,a K T,d0,d A E,b G J,f7,d A M,b E M,d B M]),
  ([N A B D,N E G M,P F K O,P O R S,N D E K,N B D F,N D I J],[b2,a7,a9,a O E,t4,l0,a E F,c I R,b F T,c L D,c E D,b Q D]), ([P G L O,N O Q R,P M Q R,P O R S,P D F J,P L O R,P E F I,P D E G,N B D F,N D I J],[a0,a8,b2,a3,a1,a4,a6,a5,a9,b K S,b Q B,d A E,a D A,a L J,a G Q,b R L,c K G,a J R,a B O,b L T,d B D,c D E,a I A,b E Q,d J O,b G R,b I B,b I K,c A J,c O R,c2,c O T,j9,m2,a R T,b E L,c J F,c J L,c B I,b L A]),
  ([N O Q R,P O R S,P M Q R,P E F I,P D E G,N B D F,N D I J,P I J R,N E I J,P I J Q,P D F I],[a0,b3,a3,a7,a1,a4,a6,a5,a9,b Q K,b F L,a B R,a B S,a L J,b T K,a F I,a G Q,b Q O,j5,a J O,a M O,d B D,x5,a F L,a G T,b E Q,b L R,d J M,b E D,c R L,a R K,a S D,d J Q,c K S,c K T,b E L,a E G,a E F,a O E,b G O,b G R,b I A,c O R,c O T,j9,a T D,c M I,b L A,c B I,c B J,c J F,a R T]), ([P A B D,P O Q R,P E F I,P D E G],[a3,a7,a1,a5,a9,b G O,b G R,c K J,c O R,b E B,d I J,d D Q]),
  ([N L M S,N F J K,P O Q R],[a0,b2,a3,a7,d D L,d D Q,b E I,d B A]), ([P O R S,P M Q R,N E G I,P M Q T,N K L Q],[a0,a8,b2,a3,a7,a1,a4,a6,a5,a9,d J L,a I D,a S E,l1,b B I,b B J,a J R,l0,a B R,a I B,a B T,b F S,a D M,b M T,c J T,a F R,a J A,a F Q,a R J,a S B,d J R,q9,b T F,d J S,a O D,a O E,a O F,a O G,t4,c I T,b Q S,d J T,b O E,b Q A,b Q R,d A A,c I R,c D B,d E A,b L T,a K D,c L E,b E S,a S S,b T L])
]
private def rsC5 : List (List Lit × List Cid) := [
  ([N L M Q],[a0,b2,a3,a4,a5,d E R,a M K,b G A,b G B,b G D,b S T,a M S,d B D,d G L,d K A,a M T,b G K,d D M,a M M]), ([P I Q R],[a8,a3,a1,a6,a5,a9,d K B,a L Q,b S K,w7,a J B,v9,a J T,a J A,b R O,t6,a S L,t2]),
  ([N E F I],[a8,a7,a1,a6,a9,d K B,b B A,b S K,f8,a J B,v9,a J A,b L G,a S L]), ([],[a0,a8,b2,a7,a1,a4,a6,a5,a9,d E R,d K B,d K D,d K E,j5,a L Q,g3,b Q T,b R S,c T T,d B K,b R I,c K G,x5,w7,a Q B,c D B,a F R,a R A,l1,b G K,a R D,a T J,b E D,c M L,b J B,a F Q,b K K,b L S,b M Q,b G Q,b M D,c D E,d A I,l3,d J O,b G E,c L A,a K E,b K Q,a S T,b E T,n2])
]

private def rupStepsC : StepTree := .node (.node (.leaf rsC0) (.node (.leaf rsC1) (.leaf rsC2))) (.node (.leaf rsC3) (.node (.leaf rsC4) (.leaf rsC5)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_C : checkProof initClausesC origSpecsC rupStepsC = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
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
  have he10 : EvalCl fn [N G I L,N O R S] := by by_contra hne; exact p10 ⟨(by cases hv : fn 5 6 9 <;> first | rfl | exact absurd ⟨N G I L, by simp, hv⟩ hne), (by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N G I L] := ⟨N G I L, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 6 9 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p12⟩
  cases hsp1 : fn 4 6 10 with
  | true =>
    have hsp1E : EvalCl fn [P F I M] := ⟨P F I M, List.Mem.head _, hsp1⟩
    have hinitA : ∀ cl ∈ initClausesA, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesA, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact hsp1E
    exact checkProof_sound (mono_of_packet hp) hnc hinitA cert_ok_A
  | false =>
    have hsp1E : EvalCl fn [N F I M] := ⟨N F I M, List.Mem.head _, hsp1⟩
    cases hsp2 : fn 6 9 10 with
    | true =>
      have hsp2E : EvalCl fn [P I L M] := ⟨P I L M, List.Mem.head _, hsp2⟩
      have hinitB : ∀ cl ∈ initClausesB, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesB, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact hsp1E
        · exact hsp2E
      exact checkProof_sound (mono_of_packet hp) hnc hinitB cert_ok_B
    | false =>
      have hsp2E : EvalCl fn [N I L M] := ⟨N I L M, List.Mem.head _, hsp2⟩
      have hinitC : ∀ cl ∈ initClausesC, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesC, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
        · exact hsp1E
        · exact hsp2E
      exact checkProof_sound (mono_of_packet hp) hnc hinitC cert_ok_C

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4.main
