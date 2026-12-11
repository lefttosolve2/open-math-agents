import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (905 original clauses, 104
learned clauses, 4092 unit-propagation hints, max 102 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4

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
private abbrev a0 : Cid := a A B
private abbrev a1 : Cid := a A J
private abbrev a2 : Cid := a A M
private abbrev a3 : Cid := a A G
private abbrev a4 : Cid := a A A
private abbrev a5 : Cid := a A L
private abbrev a6 : Cid := a A O
private abbrev a7 : Cid := a A I
private abbrev a8 : Cid := a A Q
private abbrev a9 : Cid := j S K
private abbrev b0 : Cid := c T B
private abbrev b1 : Cid := d T I
private abbrev b2 : Cid := c M K
private abbrev b3 : Cid := a R F
private abbrev b4 : Cid := b G E
private abbrev b5 : Cid := d J E
private abbrev b6 : Cid := b G D
private abbrev b7 : Cid := a O O
private abbrev b8 : Cid := b K T
private abbrev b9 : Cid := d I K
private abbrev c0 : Cid := c S A
private abbrev c1 : Cid := a T O
private abbrev c2 : Cid := d T J
private abbrev c3 : Cid := e Q G
private abbrev c4 : Cid := c F L
private abbrev c5 : Cid := c G D
private abbrev c6 : Cid := n J K
private abbrev c7 : Cid := n B L
private abbrev c8 : Cid := b J G
private abbrev c9 : Cid := b J I
private abbrev d0 : Cid := c R G
private abbrev d1 : Cid := b F A
private abbrev d2 : Cid := a A D
private abbrev d3 : Cid := d D B
private abbrev d4 : Cid := b F B
private abbrev d5 : Cid := j O J
private abbrev d6 : Cid := e E I
private abbrev d7 : Cid := d A D
private abbrev d8 : Cid := c K T
private abbrev d9 : Cid := g S S
private abbrev e0 : Cid := e A K
private abbrev e1 : Cid := b K I
private abbrev e2 : Cid := m E K
private abbrev e3 : Cid := c K B
private abbrev e4 : Cid := i M O
private abbrev e5 : Cid := d B B
private abbrev e6 : Cid := d G J
private abbrev e7 : Cid := c D J
private abbrev e8 : Cid := a T R
private abbrev e9 : Cid := a R M
private abbrev f0 : Cid := j Q Q
private abbrev f1 : Cid := c F S
private abbrev f2 : Cid := a O K
private abbrev f3 : Cid := d O O
private abbrev f4 : Cid := a R I
private abbrev f5 : Cid := a T M
private abbrev f6 : Cid := c Q Q
private abbrev f7 : Cid := c J T
private abbrev f8 : Cid := c I O
private abbrev f9 : Cid := d T K
private abbrev g0 : Cid := g F G
private abbrev g1 : Cid := b G K
private abbrev g2 : Cid := c J G
private abbrev g3 : Cid := d L R
private abbrev g4 : Cid := b B F
private abbrev g5 : Cid := b F O
private abbrev g6 : Cid := c L D
private abbrev g7 : Cid := b S Q
private abbrev g8 : Cid := d J A
private abbrev g9 : Cid := a I A
private abbrev h0 : Cid := b E J
private abbrev h1 : Cid := e D L
private abbrev h2 : Cid := c L A
private abbrev h3 : Cid := d T G
private abbrev h4 : Cid := b M E
private abbrev h5 : Cid := c D E
private abbrev h6 : Cid := d K M
private abbrev h7 : Cid := a A E
private abbrev h8 : Cid := b A L
private abbrev h9 : Cid := m K M
private abbrev i0 : Cid := b L E
private abbrev i1 : Cid := a S Q
private abbrev i2 : Cid := c G T
private abbrev i3 : Cid := g Q F
private abbrev i4 : Cid := a M J
private abbrev i5 : Cid := f B R
private abbrev i6 : Cid := b A F
private abbrev i7 : Cid := g K K
private abbrev i8 : Cid := d J B
private abbrev i9 : Cid := a K L
private abbrev j0 : Cid := b O M
private abbrev j1 : Cid := i M R
private abbrev j2 : Cid := c G O
private abbrev j3 : Cid := a O L
private abbrev j4 : Cid := g A L
private abbrev j5 : Cid := h K I
private abbrev j6 : Cid := a T S
private abbrev j7 : Cid := d Q T
private abbrev j8 : Cid := d F T
private abbrev j9 : Cid := m Q M
private abbrev l0 : Cid := e E T
private abbrev l1 : Cid := c M L
private abbrev l2 : Cid := d D M
private abbrev l3 : Cid := c S I
private abbrev l4 : Cid := d D E
private abbrev l5 : Cid := d Q G
private abbrev l6 : Cid := c R K
private abbrev l7 : Cid := e G J
private abbrev l8 : Cid := a K K
private abbrev l9 : Cid := n O G
private abbrev m0 : Cid := a Q K
private abbrev m1 : Cid := e D A
private abbrev m2 : Cid := a M I
private abbrev m3 : Cid := d O K
private abbrev m4 : Cid := e D Q
private abbrev m5 : Cid := j R D
private abbrev m6 : Cid := e M D
private abbrev m7 : Cid := e E D
private abbrev m8 : Cid := n Q M
private abbrev m9 : Cid := g J O
private abbrev n0 : Cid := b E T
private abbrev n1 : Cid := b D G
private abbrev n2 : Cid := d Q I
private abbrev n3 : Cid := g K J
private abbrev n4 : Cid := c I J
private abbrev n5 : Cid := g T T
private abbrev n6 : Cid := a I F
private abbrev n7 : Cid := h Q E
private abbrev n8 : Cid := d J Q
private abbrev n9 : Cid := c S Q
private abbrev o0 : Cid := c D B
private abbrev o1 : Cid := c L L
private abbrev o2 : Cid := e D S
private abbrev o3 : Cid := c D S
private abbrev o4 : Cid := e E A
private abbrev o5 : Cid := f G J
private abbrev o6 : Cid := a F L
private abbrev o7 : Cid := d Q D
private abbrev o8 : Cid := d A E
private abbrev o9 : Cid := b S T
private abbrev q0 : Cid := d F R
private abbrev q1 : Cid := n S A
private abbrev q2 : Cid := e A L
private abbrev q3 : Cid := a J S
private abbrev q4 : Cid := c S K
private abbrev q5 : Cid := f E B
private abbrev q6 : Cid := a I J
private abbrev q7 : Cid := g A E
private abbrev q8 : Cid := l S E
private abbrev q9 : Cid := h K E
private abbrev t0 : Cid := e E Q
private abbrev t1 : Cid := c G A
private abbrev t2 : Cid := b G I
private abbrev t3 : Cid := m M K
private abbrev t4 : Cid := e M E
private abbrev t5 : Cid := h K Q
private abbrev t6 : Cid := a D S
private abbrev t7 : Cid := e D M
private abbrev t8 : Cid := c T S
private abbrev t9 : Cid := a L Q
private abbrev u0 : Cid := d F M
private abbrev u1 : Cid := g T O
private abbrev u2 : Cid := d O R
private abbrev u3 : Cid := b L T
private abbrev u4 : Cid := l F G
private abbrev u5 : Cid := f A A
private abbrev u6 : Cid := d F D
private abbrev u7 : Cid := e D B
private abbrev u8 : Cid := g E E
private abbrev u9 : Cid := a I D
private abbrev v0 : Cid := b J O
private abbrev v1 : Cid := c G F
private abbrev v2 : Cid := c G L
private abbrev v3 : Cid := b O O
private abbrev v4 : Cid := b J J
private abbrev v5 : Cid := f O Q
private abbrev v6 : Cid := b I R
private abbrev v7 : Cid := a R K
private abbrev v8 : Cid := d R E
private abbrev v9 : Cid := a G D
private abbrev w0 : Cid := b M G
private abbrev w1 : Cid := g F D
private abbrev w2 : Cid := e D I
private abbrev w3 : Cid := d G K
private abbrev w4 : Cid := f T T
private abbrev w5 : Cid := a R S
private abbrev w6 : Cid := b K A
private abbrev w7 : Cid := g G K
private abbrev w8 : Cid := d T M
private abbrev w9 : Cid := l M D
private abbrev x0 : Cid := d Q B
private abbrev x1 : Cid := h L T
private abbrev x2 : Cid := g Q Q
private abbrev x3 : Cid := d L Q
private abbrev x4 : Cid := b G M
private abbrev x5 : Cid := c I M
private abbrev x6 : Cid := d I D
private abbrev x7 : Cid := a I B
private abbrev x8 : Cid := a M O
private abbrev x9 : Cid := l E I
private abbrev y0 : Cid := d D Q
private abbrev y1 : Cid := i O R
private abbrev y2 : Cid := b T S
private abbrev y3 : Cid := d R A
private abbrev y4 : Cid := a R L
private abbrev y5 : Cid := e D F
private abbrev y6 : Cid := a G I
private abbrev y7 : Cid := a S G
private abbrev y8 : Cid := e D T
private abbrev y9 : Cid := d K Q
private abbrev z0 : Cid := b G J
private abbrev z1 : Cid := a B T
private abbrev z2 : Cid := e O K
private abbrev z3 : Cid := j G M
private abbrev z4 : Cid := a R T
private abbrev z5 : Cid := c O T
private abbrev z6 : Cid := c L M
private abbrev z7 : Cid := h K G
private abbrev z8 : Cid := b A B
private abbrev z9 : Cid := a L I
private abbrev A0 : Lit := P R S T
private abbrev A1 : Lit := P Q R S
private abbrev A2 : Lit := P A B D
private abbrev A3 : Lit := P M Q R
private abbrev A4 : Lit := P O R S
private abbrev A5 : Lit := N A B D
private abbrev A6 : Lit := P J K O
private abbrev A7 : Lit := P B D G
private abbrev A8 : Lit := P D F G
private abbrev A9 : Lit := P Q S T
private abbrev B0 : Lit := P O Q R
private abbrev B1 : Lit := P M O R
private abbrev B2 : Lit := N R S T
private abbrev B3 : Lit := P M O Q
private abbrev B4 : Lit := N B E J
private abbrev B5 : Lit := P L O Q
private abbrev B6 : Lit := N D J K
private abbrev B7 : Lit := N Q R S
private abbrev B8 : Lit := P M R S
private abbrev B9 : Lit := P B D F
private abbrev D0 : Lit := P E F G
private abbrev D1 : Lit := P A B E
private abbrev D2 : Lit := N D E M
private abbrev D3 : Lit := P J K M
private abbrev D4 : Lit := P G I L
private abbrev D5 : Lit := P J K Q
private abbrev D6 : Lit := P L Q R
private abbrev D7 : Lit := N M O R
private abbrev D8 : Lit := P E G I
private abbrev D9 : Lit := P E J M
private abbrev E0 : Lit := P L O R
private abbrev E1 : Lit := P K M O
private abbrev E2 : Lit := P D G I
private abbrev E3 : Lit := P D F I
private abbrev E4 : Lit := N L Q R
private abbrev E5 : Lit := P G I O
private abbrev E6 : Lit := N J K M
private abbrev E7 : Lit := P D F L
private abbrev E8 : Lit := P B E J
private abbrev E9 : Lit := P B D J
private abbrev F0 : Lit := P D J K
private abbrev F1 : Lit := N B D G
private abbrev F2 : Lit := N O Q R
private abbrev F3 : Lit := N E M O
private abbrev F4 : Lit := N D G I
private abbrev F5 : Lit := N B D F
private abbrev F6 : Lit := P K R S
private abbrev F7 : Lit := N E J L
private abbrev F8 : Lit := P K O Q
private abbrev F9 : Lit := P K M Q
private abbrev G0 : Lit := N I L M
private abbrev G1 : Lit := P E M O
private abbrev G2 : Lit := N K M Q
private abbrev G3 : Lit := P L R S
private abbrev G4 : Lit := N L O Q
private abbrev G5 : Lit := P F I L
private abbrev G6 : Lit := N D E K
private abbrev G7 : Lit := N O R S
private abbrev G8 : Lit := N K M O
private abbrev G9 : Lit := N G I L
private abbrev I0 : Lit := P A D E
private abbrev I1 : Lit := P K Q R
private abbrev I2 : Lit := P I L Q
private abbrev I3 : Lit := P D E M
private abbrev I4 : Lit := P E J L
private abbrev I5 : Lit := N G J M
private abbrev I6 : Lit := N D F G
private abbrev I7 : Lit := P O Q S
private abbrev I8 : Lit := P Q R T
private abbrev I9 : Lit := N D E J
private abbrev J0 : Lit := N A E J
private abbrev J1 : Lit := N J K R
private abbrev J2 : Lit := P D G L
private abbrev J3 : Lit := P M O S
private abbrev J4 : Lit := P G J M
private abbrev J5 : Lit := P L M Q
private abbrev J6 : Lit := P G I M
private abbrev J7 : Lit := P E J O
private abbrev J8 : Lit := P M Q S
private abbrev J9 : Lit := P K M R
private abbrev K0 : Lit := N B K M
private abbrev K1 : Lit := P A F G
private abbrev K2 : Lit := P D E K
private abbrev K3 : Lit := P F L O
private abbrev K4 : Lit := P J M O
private abbrev K5 : Lit := P D G K
private abbrev K6 : Lit := N K M R
private abbrev K7 : Lit := N M O Q
private abbrev K8 : Lit := N K M S
private abbrev K9 : Lit := P K O R
private abbrev L0 : Lit := N E K L
private abbrev L1 : Lit := P D F J
private abbrev L2 : Lit := P J L O
private abbrev L3 : Lit := N L M Q
private abbrev L4 : Lit := P E F M
private abbrev L5 : Lit := N J K Q
private abbrev L6 : Lit := N K Q R
private abbrev L7 : Lit := N L O R
private abbrev L8 : Lit := P G K M
private abbrev L9 : Lit := P F G K
private abbrev M0 : Lit := N G L O
private abbrev M1 : Lit := N L Q S
private abbrev M2 : Lit := N I K Q
private abbrev M3 : Lit := P A D F
private abbrev M4 : Lit := N K R S
private abbrev M5 : Lit := N J M O
private abbrev M6 : Lit := P G L O
private abbrev M7 : Lit := P J K R
private abbrev M8 : Lit := N M R S
private abbrev M9 : Lit := N D F I
private abbrev O0 : Lit := P I O R
private abbrev O1 : Lit := P G L M
private abbrev O2 : Lit := N A B E
private abbrev O3 : Lit := P I Q R
private abbrev O4 : Lit := N M Q R
private abbrev O5 : Lit := N L O S
private abbrev O6 : Lit := N J K O
private abbrev O7 : Lit := N L R S
private abbrev O8 : Lit := N E M Q
private abbrev O9 : Lit := P D E F
private abbrev Q0 : Lit := P O S T
private abbrev Q1 : Lit := P I K M
private abbrev Q2 : Lit := N K O R
private abbrev Q3 : Lit := P L O S
private abbrev Q4 : Lit := N K O Q
private abbrev Q5 : Lit := N A K M
private abbrev Q6 : Lit := N I L Q
private abbrev Q7 : Lit := P O Q T
private abbrev Q8 : Lit := N E F G
private abbrev Q9 : Lit := P F J K
private abbrev R0 : Lit := P G L Q
private abbrev R1 : Lit := N I K M
private abbrev R2 : Lit := P F G L
private abbrev R3 : Lit := N D G L
private abbrev R4 : Lit := N E K M
private abbrev R5 : Lit := P G K O
private abbrev R6 : Lit := N I K O
private abbrev R7 : Lit := P D I L
private abbrev R8 : Lit := N F J K
private abbrev R9 : Lit := P F O Q
private abbrev S0 : Lit := P O R T
private abbrev S1 : Lit := N K O S
private abbrev S2 : Lit := N G J O
private abbrev S3 : Lit := N M Q S
private abbrev S4 : Lit := P I L R
private abbrev S5 : Lit := P E K Q
private abbrev S6 : Lit := P K Q S
private abbrev S7 : Lit := N E M R
private abbrev S8 : Lit := P K R T
private abbrev S9 : Lit := N O Q S
private abbrev Y0 : Lit := N G I O
private abbrev Y1 : Lit := P J M R
private abbrev Y2 : Lit := N B E G
private abbrev Y3 : Lit := N J M Q
private abbrev Y4 : Lit := P D F O
private abbrev Y5 : Lit := P K O S
private abbrev Y6 : Lit := P I L M
private abbrev Y7 : Lit := N D E Q
private abbrev Y8 : Lit := P J M Q
private abbrev Y9 : Lit := N G J Q
private abbrev U0 : Lit := N G K M
private abbrev U1 : Lit := N F G L
private abbrev U2 : Lit := P E M R
private abbrev U3 : Lit := N J L O
private abbrev U4 : Lit := P B F I
private abbrev U5 : Lit := N G M O
private abbrev U6 : Lit := P F I K
private abbrev U7 : Lit := P E G L
private abbrev U8 : Lit := P E Q R
private abbrev U9 : Lit := N E Q R
private abbrev V0 : Lit := P F L M
private abbrev V1 : Lit := P E F J
private abbrev V2 : Lit := P L Q S
private abbrev V3 : Lit := P I O Q
private abbrev V4 : Lit := N E G I
private abbrev V5 : Lit := P G L R
private abbrev V6 : Lit := P E K M
private abbrev V7 : Lit := N J M R
private abbrev V8 : Lit := N F I L
private abbrev V9 : Lit := P D E Q
private abbrev W0 : Lit := N G L Q
private abbrev W1 : Lit := N B M O
private abbrev W2 : Lit := P A E J
private abbrev W3 : Lit := P G I Q
private abbrev W4 : Lit := N J O Q
private abbrev W5 : Lit := P K M S
private abbrev W6 : Lit := P M R T
private abbrev W7 : Lit := N F I O
private abbrev W8 : Lit := P F J M
private abbrev W9 : Lit := N L M R
private abbrev X0 : Lit := P B D I
private abbrev X1 : Lit := N O Q T
private abbrev X2 : Lit := N J Q R
private abbrev X3 : Lit := P E J Q
private abbrev X4 : Lit := P E M Q
private abbrev X5 : Lit := N J O R
private abbrev X6 : Lit := N A M O
private abbrev X7 : Lit := P F I O
private abbrev X8 : Lit := N E O Q
private abbrev X9 : Lit := P I M O

private def initClausesA : List (List Lit) := [[P I J K], [P J K L], [A2,P B D E,O9], [B0,A1,A0], [P F G I,P L M O], [P F G I], [P L M O], [P G J K], [N B D E,B6], [N B D E], [N E J K], [P I L O], [J4]]

private def spA0 : List (OrigSpec) := [
  .m1F A B D E, .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3T A B D F, .m1T A B D J, .m3F A B D K, .m1F A B E F,
  .m1F A B E J, .m1T A B E J, .m3F A B E K, .m3F A B E M, .m1F A B F J, .m3F A B F J, .m3F A B G M, .m1F A B J K,
  .m3F A B J K, .m3F A B J M, .m3F A B K M, .m3T A D E F, .m1T A D E G, .m3T A D E G, .m1T A D E J, .m3T A D E J,
  .m3F A D F J, .m1F A D G J, .m1T A D G L, .m3T A D J L, .m1F A E F J, .m3F A E F J, .m3F A E F K, .m3F A E F O
]
private def spA1 : List (OrigSpec) := [
  .m3F A E F Q, .m1F A E G J, .m3F A E G J, .m2F A E J K, .m3F A E J K, .m3F A E J M, .m3F A E J Q, .m3F A E K M,
  .m3F A E K Q, .m2F A E M O, .m3T A F G I, .m1F A F G J, .m3T A I K L, .m3F A K L M, .m1F B D E F, .m1F B D E G,
  .m3F B D E G, .m1F B D E J, .m2F B D E J, .m3F B D E J, .m1F B D E K, .m2F B D E K, .m3F B D E K, .m2F B D E M,
  .m3F B D E M, .m2F B D E Q, .m3F B D E Q, .m2T B D F G, .m3F B D F G, .m3T B D F G, .m3T B D F I, .m1F B D F J
]
private def spA2 : List (OrigSpec) := [
  .m3F B D F J, .m3T B D F J, .m1F B D F L, .m3T B D F L, .m3T B D G I, .m1F B D G J, .m3F B D G K, .m1F B D G L,
  .m2F B D G L, .m3F B D G L, .m3T B D G L, .m2F B D J K, .m3F B D J K, .m3T B D J L, .m1F B D J M, .m3F B D J M,
  .m1F B E F G, .m2T B E F G, .m3F B E F G, .m1F B E F J, .m3F B E F J, .m3F B E F K, .m3F B E F Q, .m1F B E G J,
  .m1F B E G K, .m3F B E G K, .m1F B E G L, .m3F B E G L, .m1F B E J K, .m2F B E J K, .m3F B E J K, .m3T B E J L
]
private def spA3 : List (OrigSpec) := [
  .m2F B E J M, .m3F B E J M, .m3F B E J Q, .m3F B E K M, .m3F B E L Q, .m3F B E M O, .m3F B E Q R, .m1F B F G J,
  .m1F B F G L, .m3F B F J L, .m1F B F J M, .m3T B G I O, .m2T B G M O, .m2T B G M R, .m3T B G M R, .m3T B J K L,
  .m3F B J K M, .m3F B K L M, .m3F B K L Q, .m2F B K M O, .m3F B K M O, .m2T B K M R, .m3T B K M R, .m3F B M O Q,
  .m2T D E F G, .m2T D E F I, .m3F D E F I, .m1F D E F J, .m2T D E F J, .m3F D E F J, .m3F D E F K, .m1F D E F L
]
private def spA4 : List (OrigSpec) := [
  .m3F D E F L, .m1T D E F M, .m3F D E F M, .m2T D E F O, .m2T D E F Q, .m3F D E F Q, .m3T D E F Q, .m3F D E F R,
  .m2T D E G I, .m1F D E G J, .m3F D E G K, .m2F D E G L, .m2T D E G L, .m3F D E G L, .m3F D E G M, .m1T D E G O,
  .m1F D E I J, .m3T D E I M, .m1T D E J K, .m2F D E J K, .m3F D E J K, .m1T D E J L, .m2T D E J L, .m3T D E J L,
  .m1T D E J M, .m3F D E J M, .m1T D E J Q, .m3F D E J R, .m3T D E K L, .m3F D E K M, .m2F D E K Q, .m3F D E K Q
]
private def spA5 : List (OrigSpec) := [
  .m3F D E K R, .m3F D E L M, .m3F D E L R, .m1F D E M O, .m3F D E M O, .m1T D E M R, .m2F D E M R, .m3F D E M R,
  .m3F D E Q R, .m3F D E Q S, .m1F D F G I, .m2T D F G I, .m3T D F G I, .m1F D F G J, .m1F D F G L, .m1T D F G L,
  .m2F D F G L, .m2T D F G L, .m3F D F G L, .m3T D F G L, .m1F D F I J, .m1F D F I L, .m2F D F J K, .m1T D F J L,
  .m2T D F J L, .m3T D F J L, .m1T D F K L, .m3T D F K L, .m3F D G I L, .m3T D G I O, .m2T D G J K, .m1F D G J L
]
private def spA6 : List (OrigSpec) := [
  .m2T D G J L, .m3T D G K L, .m3F D G K M, .m2F D G L M, .m3T D G L O, .m2T D G M O, .m3T D I K L, .m2T D J K L,
  .m3T D J K L, .m2F D J K M, .m3F D J K M, .m2T E F G I, .m3T E F G I, .m1F E F G J, .m3F E F G J, .m1F E F G K,
  .m3F E F G K, .m1F E F G L, .m3F E F G L, .m1F E F G M, .m2F E F G M, .m1F E F G O, .m1F E F G Q, .m1F E F I J,
  .m1F E F I L, .m2T E F J K, .m2T E F J L, .m1F E F J R, .m3T E F J T, .m2T E F K L, .m3T E F L O, .m2T E G J K
]
private def spA7 : List (OrigSpec) := [
  .m1F E G J L, .m2T E G J L, .m1F E G J M, .m2T E G J M, .m1F E G J O, .m1F E G K Q, .m2F E G K R, .m3F E G K R,
  .m2F E G L M, .m3T E G L M, .m1F E J K L, .m2T E J K L, .m1F E J K M, .m2F E J K M, .m3F E J K M, .m1F E J K O,
  .m2F E J K O, .m3F E J K O, .m1F E J K Q, .m2F E J K Q, .m3F E J K Q, .m2F E J K R, .m3F E J K R, .m2F E J K S,
  .m3F E J K S, .m2F E J K T, .m3F E J K T, .m1T E J L M, .m2F E J L M, .m3F E J L M, .m2T E J L O, .m3F E J L O
]
private def spA8 : List (OrigSpec) := [
  .m2F E J L Q, .m3F E J L Q, .m2F E J M O, .m3F E J M O, .m3T E J M O, .m2F E J M Q, .m3F E J M Q, .m2F E J M R,
  .m3F E J M R, .m2F E J M S, .m2F E J O S, .m2T E J Q R, .m1F E K L M, .m3F E K L M, .m1F E K L O, .m2F E K L O,
  .m3F E K L O, .m2F E K L Q, .m3F E K L R, .m3F E K M Q, .m2F E K M R, .m2T E K M R, .m1F E K M S, .m3T E K O Q,
  .m3T E K O R, .m3F E K Q R, .m2F E K R S, .m3F E K R S, .m2T E L Q R, .m3T E L Q R, .m3T E M O Q, .m3T E M O R
]
private def spA9 : List (OrigSpec) := [
  .m2F E M Q R, .m3F E M Q R, .m2F E M Q S, .m2F E M R S, .m3F E M R S, .m2F E Q R S, .m3F E Q R S, .m3T F G I K,
  .m1T F G I L, .m3T F G I L, .m2T F G I O, .m3T F G I O, .m2T F G I Q, .m3T F G I Q, .m1F F G J K, .m2T F G J K,
  .m3T F G J K, .m1F F G J M, .m1T F G K L, .m2T F G K L, .m3T F G K L, .m2F F G K M, .m3F F G K M, .m2F F G L M,
  .m3F F G L M, .m2T F G L O, .m3T F G L O, .m3T F G L Q, .m3T F G L R, .m2F F G M O, .m2T F G M O, .m1T F G O Q
]
private def spA10 : List (OrigSpec) := [
  .m2T F G O Q, .m2T F G O R, .m3T F G O R, .m1T F I K L, .m3T F I K L, .m3T F I L O, .m3T F I L Q, .m3T F I O R,
  .m3T F J K L, .m2F F J K M, .m3F F J K M, .m2F F J K O, .m3F F J K O, .m2F F J K R, .m3F F J K R, .m2F F J L M,
  .m2F F J M O, .m2F F J M Q, .m2F F J M R, .m3F F J M R, .m2F F J M S, .m2F F J M T, .m3F F J M T, .m1F F J O S,
  .m2F F J Q R, .m2F F J R S, .m2F F J S T, .m3F F K L M, .m3F F K L O, .m2F F K Q R, .m3T F O Q R, .m3F F O Q S
]
private def spA11 : List (OrigSpec) := [
  .m3T G I K L, .m2F G I K M, .m2F G I L M, .m1F G I L O, .m1T G I L O, .m2T G I L O, .m3T G I L O, .m3T G I M O,
  .m2T G J K L, .m3T G J K L, .m2T G J K M, .m1T G J K Q, .m3T G J K Q, .m1T G J K R, .m2T G J L M, .m2T G J L O,
  .m3T G J L O, .m3T G J M O, .m1T G K L M, .m2F G K L M, .m2F G K L Q, .m2F G K M O, .m3F G K M O, .m3T G K M Q,
  .m2T G K M R, .m3F G K M R, .m2T G L M O, .m3T G L M O, .m2F G L M R, .m3F G L M R, .m2T G L Q S, .m3F G M Q R
]
private def spA12 : List (OrigSpec) := [
  .m3F G O Q R, .m2T I J K L, .m3T I J K L, .m1T I J L O, .m1T I J L R, .m2F I K L M, .m2F I K L O, .m1T I K L Q,
  .m2F I K L Q, .m2F I K L R, .m3F I K M O, .m3T I K M Q, .m3T I K M R, .m1T I K O Q, .m3T I K O Q, .m2T I K O R,
  .m3T I K O R, .m1F I L M O, .m2T I L M O, .m3T I L M Q, .m3T I L M R, .m2T I L O Q, .m3T I L O Q, .m1T I L O R,
  .m2T I L O R, .m3T I L O R, .m2T I L O S, .m3T I L O S, .m2T I L Q R, .m3T I L Q R, .m2T I L Q S, .m2F I M O Q
]
private def spA13 : List (OrigSpec) := [
  .m3T I M O Q, .m1T I M O R, .m2T I M O R, .m3T I M O R, .m1T I M Q R, .m3T I O Q R, .m1T J K L M, .m3T J K L O,
  .m1T J K L Q, .m3T J K L Q, .m3T J K L R, .m1F J K M O, .m2F J K M O, .m3F J K M O, .m1F J K M Q, .m1T J K M Q,
  .m2F J K M Q, .m2T J K M Q, .m3F J K M Q, .m1F J K M R, .m2F J K M R, .m3F J K M R, .m3T J K M R, .m1F J K M S,
  .m2F J K M S, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m2T J K O Q, .m3T J K O Q, .m2F J K Q R, .m3F J K Q R
]
private def spA14 : List (OrigSpec) := [
  .m2F J K Q S, .m3F J K Q S, .m3F J K Q T, .m2F J K R S, .m3F J K R S, .m2F J K R T, .m3F J K R T, .m2F J K S T,
  .m1F J L M O, .m2T J L M O, .m3T J L M O, .m1F J L M Q, .m2F J L M Q, .m3F J L M Q, .m3T J L M Q, .m3F J L O Q,
  .m2F J L Q R, .m3F J L Q R, .m2F J M O R, .m3F J M O R, .m2F J M O S, .m1F J M Q R, .m2F J M Q R, .m3F J M Q R,
  .m2F J M R S, .m3F J M R S, .m2F J O R S, .m3F J O R S, .m2F J Q R S, .m3F J Q R S, .m2F K L M Q, .m2F K L M R
]
private def spA15 : List (OrigSpec) := [
  .m2F K L M S, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L Q S, .m2F K L R S, .m2T K M O Q, .m2T K M O R,
  .m3T K M O R, .m3F K M O S, .m1F K M Q R, .m2F K M Q R, .m2T K M Q R, .m3F K M Q R, .m3T K M Q R, .m2F K M Q S,
  .m3F K M Q S, .m3T K M Q S, .m1F K M R S, .m1T K M R S, .m2F K M R S, .m2T K M R S, .m1F K M R T, .m2F K M R T,
  .m2F K M S T, .m2F K O Q S, .m2F K O R S, .m3F K O R S, .m1F K Q R S, .m2T K Q R S, .m2F K Q S T, .m2F K R S T
]
private def spA16 : List (OrigSpec) := [
  .m3T K R S T, .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R, .m2F L M O R, .m2T L M O R, .m3T L M Q R,
  .m2T L M R S, .m3T L M R S, .m1F L O Q R, .m1T L O Q R, .m2F L O Q R, .m3F L O Q R, .m3T L O Q R, .m1F L O Q S,
  .m1T L O Q S, .m2F L O Q S, .m2T L O Q S, .m3F L O Q S, .m3T L O Q S, .m3T L O Q T, .m1F L O S T, .m2F L Q R S,
  .m3F L Q R S, .m3T L Q R S, .m2F L Q S T, .m3F L Q S T, .m2F M O Q R, .m3F M O Q R, .m1T M O Q S, .m2F M O Q S
]
private def spA17 : List (OrigSpec) := [
  .m3F M O Q S, .m2F M O R S, .m3F M O R S, .m2F M O R T, .m3F M O R T, .m2F M O S T, .m2F M Q R S, .m2T M Q R S,
  .m3F M Q R S, .m3T M Q R S, .m2F M Q S T, .m2T M Q S T, .m2T M R S T, .m3F M R S T, .m3T M R S T, .m1F O Q R S,
  .m1T O Q R S, .m2F O Q R S, .m2T O Q R S, .m3F O Q R S, .m2T O Q R T, .m2F O Q S T, .m2T O Q S T, .m3T O Q S T,
  .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T
]
private def spA18 : List (OrigSpec) := [
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F L, .k5 A B D F O, .k5 A B D F Q, .k5 A B D G I, .k5 A B D G L, .k5 A B D G O,
  .k5 A B D I O, .k5 A B D I Q, .k5 A B D J L, .k5 A B D K L, .k5 A B D M O, .k5 A B E F O, .k5 A B E G I, .k5 A B E G L,
  .k5 A B E J L, .k5 A B F G I, .k5 A B F I O, .k5 A B F I Q, .k5 A B G I O, .k5 A B J K L, .k5 A B J L O, .k5 A D E F I,
  .k5 A D E F O, .k5 A D E G I, .k5 A D E G L, .k5 A D E J L, .k5 A D E K L, .k5 A D E M O, .k5 A D F G I, .k5 A D F I O
]
private def spA19 : List (OrigSpec) := [
  .k5 A D F I Q, .k5 A D G I O, .k5 A D G I Q, .k5 A D G K L, .k5 A D G L O, .k5 A D G L Q, .k5 A D G O R, .k5 A D J K L,
  .k5 A D J L O, .k5 A D L M O, .k5 A D L O Q, .k5 A D L O R, .k5 A E F G I, .k5 A E G I O, .k5 A E G L O, .k5 A E G L Q,
  .k5 A E G L R, .k5 A E G O Q, .k5 A E G O R, .k5 A E J M O, .k5 A E J O Q, .k5 A F G I O, .k5 A F G I Q, .k5 A F G I R,
  .k5 A F G K L, .k5 A F G O Q, .k5 A F G R S, .k5 A F I L O, .k5 A F I O R, .k5 A F I Q R, .k5 A F J K L, .k5 A F J M O
]
private def spA20 : List (OrigSpec) := [
  .k5 A G J K L, .k5 A I L O R, .k5 A I L O S, .k5 B D F G I, .k5 B D F I L, .k5 B D F I O, .k5 B D F I Q, .k5 B D F J L,
  .k5 B D F K L, .k5 B D F L O, .k5 B D G I O, .k5 B D G I Q, .k5 B D G J K, .k5 B D G K L, .k5 B D G K M, .k5 B D G L O,
  .k5 B D G L Q, .k5 B D G L R, .k5 B D G M O, .k5 B D G O Q, .k5 B D G O R, .k5 B D I L O, .k5 B D J K L, .k5 B D J L O,
  .k5 B D L M O, .k5 B D L O Q, .k5 B D L O R, .k5 B D L Q S, .k5 B E F G I, .k5 B E F J L, .k5 B E F L O, .k5 B E F O R
]
private def spA21 : List (OrigSpec) := [
  .k5 B E G I O, .k5 B E G I Q, .k5 B E G J K, .k5 B E G L O, .k5 B E G L Q, .k5 B E G L R, .k5 B E G M O, .k5 B E G O Q,
  .k5 B E G O R, .k5 B E J L O, .k5 B E J L Q, .k5 B E J M O, .k5 B E J M Q, .k5 B E K O Q, .k5 B E L M O, .k5 B E L O S,
  .k5 B F G I O, .k5 B F G I Q, .k5 B F G K L, .k5 B F G L O, .k5 B F G O Q, .k5 B F I O Q, .k5 B F J K L, .k5 B F J K M,
  .k5 B F J L O, .k5 B F J L Q, .k5 B F J M O, .k5 B F J M Q, .k5 B F L M O, .k5 B F L O Q, .k5 B F L O R, .k5 B G J K L
]
private def spA22 : List (OrigSpec) := [
  .k5 B G K M S, .k5 B G L M O, .k5 B G L O Q, .k5 B J K L Q, .k5 B J K L R, .k5 B J K M O, .k5 B J K R S, .k5 B J L O Q,
  .k5 D E F G I, .k5 D E F G L, .k5 D E F G R, .k5 D E F I O, .k5 D E F I Q, .k5 D E F J L, .k5 D E F J O, .k5 D E F K M,
  .k5 D E F M O, .k5 D E F O Q, .k5 D E F O R, .k5 D E G I O, .k5 D E G I Q, .k5 D E G I R, .k5 D E G J Q, .k5 D E G L O,
  .k5 D E G L Q, .k5 D E G M O, .k5 D E G M Q, .k5 D E G O Q, .k5 D E G O R, .k5 D E J L O, .k5 D E J L Q, .k5 D E J M O
]
private def spA23 : List (OrigSpec) := [
  .k5 D E J M Q, .k5 D E J M R, .k5 D E J Q R, .k5 D E K M O, .k5 D E K M Q, .k5 D E K M S, .k5 D E K O R, .k5 D E K O S,
  .k5 D E K R T, .k5 D E L M O, .k5 D E L O Q, .k5 D E L O R, .k5 D E L O S, .k5 D E M R S, .k5 D E Q R S, .k5 D F G I L,
  .k5 D F G I M, .k5 D F G I O, .k5 D F G I Q, .k5 D F G I R, .k5 D F G J K, .k5 D F G K L, .k5 D F G L O, .k5 D F G L Q,
  .k5 D F G L R, .k5 D F G M O, .k5 D F G O Q, .k5 D F G O R, .k5 D F G Q R, .k5 D F G Q S, .k5 D F G R S, .k5 D F I L O
]
private def spA24 : List (OrigSpec) := [
  .k5 D F I O Q, .k5 D F I Q R, .k5 D F I Q S, .k5 D F I R S, .k5 D F J K L, .k5 D F J K M, .k5 D F J L O, .k5 D F J M R,
  .k5 D F L M O, .k5 D F L O Q, .k5 D F L O R, .k5 D F L O S, .k5 D F L Q S, .k5 D F O Q R, .k5 D F O Q S, .k5 D F O R S,
  .k5 D G I L O, .k5 D G I L Q, .k5 D G I O Q, .k5 D G I O S, .k5 D G J K L, .k5 D G K M O, .k5 D G K M R, .k5 D G K O Q,
  .k5 D G K O R, .k5 D G K O S, .k5 D G K Q R, .k5 D G K Q S, .k5 D G K R S, .k5 D G L M O, .k5 D G L M S, .k5 D G L O Q
]
private def spA25 : List (OrigSpec) := [
  .k5 D G L O R, .k5 D G L O S, .k5 D G L O T, .k5 D G L Q R, .k5 D G L Q S, .k5 D G L R S, .k5 D G O Q R, .k5 D G O Q S,
  .k5 D G O R S, .k5 D I J K L, .k5 D I J K R, .k5 D I L M O, .k5 D I L O Q, .k5 D I L O R, .k5 D I L O S, .k5 D J K L M,
  .k5 D J K L R, .k5 D J K M O, .k5 D J K M Q, .k5 D J K M R, .k5 D J K O Q, .k5 D J K O R, .k5 D J K O S, .k5 D J K Q R,
  .k5 D J L M O, .k5 D J L O S, .k5 D J M O Q, .k5 E F G I L, .k5 E F G I M, .k5 E F G I O, .k5 E F G I Q, .k5 E F G L O
]
private def spA26 : List (OrigSpec) := [
  .k5 E F G M O, .k5 E F J K L, .k5 E F J L O, .k5 E F J M O, .k5 E F J Q R, .k5 E F L M O, .k5 E F L O Q, .k5 E F L O R,
  .k5 E F L Q S, .k5 E F O Q S, .k5 E G J K L, .k5 E G L M O, .k5 E G L O Q, .k5 E G L O R, .k5 E G L Q S, .k5 E I J K L,
  .k5 E I J K M, .k5 E I L M O, .k5 E I L O Q, .k5 E I L O R, .k5 E J L M O, .k5 E J M O R, .k5 E J M Q R, .k5 E K Q R S,
  .k5 E K Q S T, .k5 E M R S T, .k5 F G I L M, .k5 F G I L O, .k5 F G I L Q, .k5 F G I L S, .k5 F G I M O, .k5 F G I M R
]
private def spA27 : List (OrigSpec) := [
  .k5 F G I O Q, .k5 F G I O R, .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G J K L, .k5 F G K M O,
  .k5 F G K M Q, .k5 F G K O Q, .k5 F G K O R, .k5 F G K O S, .k5 F G K Q R, .k5 F G K Q S, .k5 F G K R S, .k5 F G L M O,
  .k5 F G L O Q, .k5 F G L O R, .k5 F G L O S, .k5 F G L O T, .k5 F G L Q R, .k5 F G L Q S, .k5 F G L R S, .k5 F G O Q R,
  .k5 F G O Q S, .k5 F G O R S, .k5 F I J K L, .k5 F I J K M, .k5 F I J K R, .k5 F I L M O, .k5 F I L M S, .k5 F I L O Q
]
private def spA28 : List (OrigSpec) := [
  .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L R S, .k5 F I O Q R, .k5 F I O Q S,
  .k5 F I O Q T, .k5 F I O R S, .k5 F I Q R S, .k5 F I Q R T, .k5 F I Q S T, .k5 F I R S T, .k5 F J K L M, .k5 F J K L O,
  .k5 F J K L Q, .k5 F J K L R, .k5 F J K M O, .k5 F J K M Q, .k5 F J K O Q, .k5 F J K O R, .k5 F J K O S, .k5 F J K Q R,
  .k5 F J K Q S, .k5 F J K Q T, .k5 F J L M O, .k5 F J L O Q, .k5 F J L O S, .k5 F J L O T, .k5 F J L Q S, .k5 F J M O Q
]
private def spA29 : List (OrigSpec) := [
  .k5 F J M O R, .k5 F K M O S, .k5 F K M R S, .k5 F K Q R S, .k5 F L M O S, .k5 F L O Q R, .k5 F L O S T, .k5 F L Q R T,
  .k5 F O Q R S, .k5 F O Q R T, .k5 F O Q S T, .k5 F O R S T, .k5 F Q R S T, .k5 G I J K L, .k5 G J K M O, .k5 G J K M Q,
  .k5 G J K M R, .k5 G J K M S, .k5 G J K O Q, .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K Q T,
  .k5 G J K R S, .k5 G J K R T, .k5 G J K S T, .k5 G J L O Q, .k5 G J L O R, .k5 G J L O S, .k5 G J L Q R, .k5 G J L Q S
]
private def spA30 : List (OrigSpec) := [
  .k5 G J L R S, .k5 G J L S T, .k5 G J M O Q, .k5 G J M O R, .k5 G J M O S, .k5 G J M O T, .k5 G J M Q R, .k5 G J M Q S,
  .k5 G J M Q T, .k5 G J M R S, .k5 G J M R T, .k5 G J M S T, .k5 G J Q R T, .k5 G K M O Q, .k5 G K M O R, .k5 G K M O S,
  .k5 G K M Q R, .k5 G K M Q S, .k5 G K M R S, .k5 G K M S T, .k5 G K O Q S, .k5 G K Q R S, .k5 G K Q R T, .k5 G L M O Q,
  .k5 G L M O R, .k5 G L M O S, .k5 G L M Q R, .k5 G L M Q S, .k5 G L M R S, .k5 G L O Q R, .k5 G L O Q S, .k5 G L O Q T
]
private def spA31 : List (OrigSpec) := [
  .k5 G L O R T, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G M Q S T, .k5 G O Q R S, .k5 G Q R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R,
  .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T,
  .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L O Q, .k5 I J L O R, .k5 I J L O S, .k5 I J L O T
]
private def spA32 : List (OrigSpec) := [
  .k5 I J L Q R, .k5 I J L Q S, .k5 I J O Q S, .k5 I J R S T, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M R S,
  .k5 I K M R T, .k5 I K M S T, .k5 I K O Q R, .k5 I K O Q S, .k5 I K O R S, .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S,
  .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q R,
  .k5 I L M Q S, .k5 I L M R S, .k5 I L M R T, .k5 I L M S T, .k5 I L O Q R, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S
]
private def spA33 : List (OrigSpec) := [
  .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q R, .k5 I M O Q S,
  .k5 I M O Q T, .k5 I M O R S, .k5 I M O S T, .k5 I M Q R S, .k5 I M Q R T, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R S,
  .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T,
  .k5 K Q R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T
]
private def spA34 : List (OrigSpec) := [
  .k5 L M R S T, .k5 L Q R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E F K, .k6 A B D E F L, .k6 A B D E F R, .k6 A B D E F T,
  .k6 A B D E G J, .k6 A B D E J K, .k6 A B D E K M, .k6 A B D E K O, .k6 A B D E K Q, .k6 A B D E K R, .k6 A B D E K S, .k6 A B D E K T,
  .k6 A B D E L M, .k6 A B D E L Q, .k6 A B D E M O, .k6 A B D E M Q, .k6 A B D E M R, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O Q,
  .k6 A B D E O R, .k6 A B D E O S, .k6 A B D E O T, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E R S, .k6 A B D E R T
]
private def spA35 : List (OrigSpec) := [
  .k6 A B D E S T, .k6 A B D F G J, .k6 A B D F I J, .k6 A B D F J K, .k6 A B D F J M, .k6 A B D F J Q, .k6 A B D F K M, .k6 A B D F L M,
  .k6 A B D F L Q, .k6 A B D G L M, .k6 A B D J K M, .k6 A B D J K Q, .k6 A B D J K S, .k6 A B D J M O, .k6 A B D J Q R, .k6 A B D Q R S,
  .k6 A B E F J K, .k6 A B E F K M, .k6 A B E F K Q, .k6 A B E F K R, .k6 A B E F K S, .k6 A B E F K T, .k6 A B E F M O, .k6 A B E F M Q,
  .k6 A B E F M R, .k6 A B E F M S, .k6 A B E F M T, .k6 A B E F O Q, .k6 A B E F O R, .k6 A B E F O S, .k6 A B E F O T, .k6 A B E F Q R
]
private def spA36 : List (OrigSpec) := [
  .k6 A B E F Q S, .k6 A B E F Q T, .k6 A B E F R S, .k6 A B E F R T, .k6 A B E F S T, .k6 A B E G K M, .k6 A B E J K M, .k6 A B E J K Q,
  .k6 A B E J K R, .k6 A B E J K S, .k6 A B E J K T, .k6 A B E J L M, .k6 A B E K M O, .k6 A B E K M Q, .k6 A B E K M R, .k6 A B E K M S,
  .k6 A B E K M T, .k6 A B E K Q R, .k6 A B E K Q S, .k6 A B E K Q T, .k6 A B E K R S, .k6 A B E K R T, .k6 A B E K S T, .k6 A B E M O Q,
  .k6 A B E M O R, .k6 A B E M O S, .k6 A B E M Q R, .k6 A B E M Q S, .k6 A B E M Q T, .k6 A B E M R S, .k6 A B E M R T, .k6 A B E M S T
]
private def spA37 : List (OrigSpec) := [
  .k6 A B E O S T, .k6 A B E Q R S, .k6 A B E Q R T, .k6 A B E Q S T, .k6 A B E R S T, .k6 A B F J M Q, .k6 A B F K M O, .k6 A B F K S T,
  .k6 A B F Q R S, .k6 A B J K M T, .k6 A B J L M R, .k6 A B J L O Q, .k6 A B J M R S, .k6 A B K L O Q, .k6 A B K L Q R, .k6 A B K M O Q,
  .k6 A B K M Q R, .k6 A B K Q R S, .k6 A B K R S T, .k6 A B M O Q R, .k6 A B M O Q S, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B M Q S T,
  .k6 A B M R S T, .k6 A B Q R S T, .k6 A D E F J K, .k6 A D E F K T, .k6 A D E F M R, .k6 A D E F M T, .k6 A D E F O R, .k6 A D E F O S
]
private def spA38 : List (OrigSpec) := [
  .k6 A D E F Q R, .k6 A D E F Q S, .k6 A D E F Q T, .k6 A D E F R T, .k6 A D E J K M, .k6 A D E J K S, .k6 A D E J K T, .k6 A D E K R S,
  .k6 A D E K R T, .k6 A D E M Q R, .k6 A D E M S T, .k6 A D E O R S, .k6 A D E Q S T, .k6 A D E R S T, .k6 A D F J K Q, .k6 A D F J M O,
  .k6 A D F J M S, .k6 A D F J Q R, .k6 A D F L O Q, .k6 A D J K M R, .k6 A D J K M T, .k6 A D J K R S, .k6 A D J K R T, .k6 A D J K S T,
  .k6 A D J M R S, .k6 A E F K M O, .k6 A E F M R S, .k6 A E F Q R S, .k6 A E F R S T, .k6 A E G K M O, .k6 A E G K M S, .k6 A E J K M O
]
private def spA39 : List (OrigSpec) := [
  .k6 A E J K M Q, .k6 A E J K M R, .k6 A E J K M S, .k6 A E J K M T, .k6 A E J K O Q, .k6 A E J K Q R, .k6 A E J K Q S, .k6 A E J K Q T,
  .k6 A E J K R S, .k6 A E J K R T, .k6 A E J K S T, .k6 A E J L M Q, .k6 A E J L M S, .k6 A E J L O Q, .k6 A E J L Q R, .k6 A E J M O Q,
  .k6 A E J M O R, .k6 A E J M O S, .k6 A E J M Q R, .k6 A E J M Q S, .k6 A E J M R S, .k6 A E K L M Q, .k6 A E K L O Q, .k6 A E K L O R,
  .k6 A E K L Q R, .k6 A E K L R S, .k6 A E K Q R S, .k6 A E K R S T, .k6 A E M O Q R, .k6 A E M Q R S, .k6 A E M Q S T, .k6 A E M R S T
]
private def spA40 : List (OrigSpec) := [
  .k6 A E O Q R S, .k6 A E O R S T, .k6 A E Q R S T, .k6 A F G J Q S, .k6 A F G J R S, .k6 A F J K M T, .k6 A F J K R T, .k6 A F J K S T,
  .k6 A F K R S T, .k6 A J K Q R T, .k6 A K L O Q R, .k6 A K L O R S, .k6 A K M O Q R, .k6 A K M O R S, .k6 A K M Q R S, .k6 A K M Q S T,
  .k6 A K M R S T, .k6 A K Q R S T, .k6 A M O Q R S, .k6 A M O Q S T, .k6 A M O R S T, .k6 A M Q R S T, .k6 B D E F G J, .k6 B D E F G K,
  .k6 B D E F I J, .k6 B D E F J K, .k6 B D E F K M, .k6 B D E F K T, .k6 B D E F M R, .k6 B D E F O R, .k6 B D E F Q R, .k6 B D E F Q S
]
private def spA41 : List (OrigSpec) := [
  .k6 B D E F Q T, .k6 B D E F R S, .k6 B D E F R T, .k6 B D E F S T, .k6 B D E J K M, .k6 B D E J K Q, .k6 B D E J K R, .k6 B D E J K S,
  .k6 B D E J K T, .k6 B D E J L M, .k6 B D E K M O, .k6 B D E K M Q, .k6 B D E K M R, .k6 B D E K M S, .k6 B D E K M T, .k6 B D E K Q R,
  .k6 B D E K Q S, .k6 B D E K Q T, .k6 B D E K R S, .k6 B D E K R T, .k6 B D E K S T, .k6 B D E L M Q, .k6 B D E L M R, .k6 B D E L O Q,
  .k6 B D E L Q R, .k6 B D E M O Q, .k6 B D E M O R, .k6 B D E M O S, .k6 B D E M O T, .k6 B D E M Q R, .k6 B D E M Q S, .k6 B D E M Q T
]
private def spA42 : List (OrigSpec) := [
  .k6 B D E M R S, .k6 B D E M R T, .k6 B D E M S T, .k6 B D E O R S, .k6 B D E O S T, .k6 B D E Q R S, .k6 B D E Q R T, .k6 B D E Q S T,
  .k6 B D E R S T, .k6 B D F G J Q, .k6 B D F G O Q, .k6 B D F G Q R, .k6 B D F I L M, .k6 B D F I L R, .k6 B D F J K T, .k6 B D F J M O,
  .k6 B D F J M T, .k6 B D F J Q R, .k6 B D F K R T, .k6 B D G J Q R, .k6 B D G J Q S, .k6 B D G J R T, .k6 B D G J S T, .k6 B D G K M O,
  .k6 B D G K M Q, .k6 B D G K M R, .k6 B D G K M S, .k6 B D G L M Q, .k6 B D J K M O, .k6 B D J K M Q, .k6 B D J K M R, .k6 B D J K M S
]
private def spA43 : List (OrigSpec) := [
  .k6 B D J K M T, .k6 B D J K O Q, .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J L M Q, .k6 B D J L M R,
  .k6 B D J L O Q, .k6 B D J L O R, .k6 B D J L Q R, .k6 B D J M O R, .k6 B D J M O S, .k6 B D J M Q S, .k6 B D J M R S, .k6 B D J M S T,
  .k6 B D J Q S T, .k6 B D K M O Q, .k6 B D K M O R, .k6 B D K Q R T, .k6 B D K Q S T, .k6 B D K R S T, .k6 B D M Q R S, .k6 B D M R S T,
  .k6 B E G I L M, .k6 B E J K M O, .k6 B E J K M Q, .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K O Q, .k6 B E J K O R
]
private def spA44 : List (OrigSpec) := [
  .k6 B E J K Q R, .k6 B E J K Q S, .k6 B E J K Q T, .k6 B E J K R S, .k6 B E J K R T, .k6 B E J K S T, .k6 B E J L M Q, .k6 B E J L M R,
  .k6 B E J L O Q, .k6 B E J L O R, .k6 B E J L Q R, .k6 B E J M O Q, .k6 B E J M O R, .k6 B E J M O S, .k6 B E J M Q R, .k6 B E J M Q S,
  .k6 B E J M R S, .k6 B E K L O Q, .k6 B E K L O R, .k6 B E K L Q R, .k6 B E K Q R S, .k6 B E K R S T, .k6 B E L M Q R, .k6 B E L M Q S,
  .k6 B E M Q R S, .k6 B E M R S T, .k6 B E O R S T, .k6 B E Q R S T, .k6 B F G K M S, .k6 B F K Q R S, .k6 B F K R S T, .k6 B F M Q R S
]
private def spA45 : List (OrigSpec) := [
  .k6 B F M R S T, .k6 B F Q R S T, .k6 B J K M Q S, .k6 B J K M R S, .k6 B J K Q R S, .k6 B J K Q S T, .k6 B J K R S T, .k6 B J M Q R S,
  .k6 B J M R S T, .k6 B K L O Q R, .k6 B K L Q S T, .k6 B K M O Q R, .k6 B K M O R S, .k6 B K M Q R S, .k6 B K M Q S T, .k6 B K M R S T,
  .k6 B K Q R S T, .k6 B M O Q R S, .k6 B M O Q S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E J L Q R, .k6 D E K R S T, .k6 D E M R S T,
  .k6 D E Q R S T, .k6 D F G J Q R, .k6 D F G J R S, .k6 D F G J R T, .k6 D F G K M Q, .k6 D F G L M R, .k6 D F G L Q R, .k6 D F I K M Q
]
private def spA46 : List (OrigSpec) := [
  .k6 D F I L M Q, .k6 D F I L M S, .k6 D F I L Q R, .k6 D F J K M Q, .k6 D F J K M R, .k6 D F J K Q R, .k6 D F J K R T, .k6 D G I Q R S,
  .k6 D G K L R S, .k6 D G K M O T, .k6 D G K Q R S, .k6 D J K M Q R, .k6 D J K Q R T, .k6 D J L M Q R, .k6 D J M R S T, .k6 D L M Q S T,
  .k6 D M O R S T, .k6 E F G J Q R, .k6 E F G J Q S, .k6 E F G J R S, .k6 E F G J R T, .k6 E F G K M O, .k6 E F G K M Q, .k6 E F G K M R,
  .k6 E F G K M S, .k6 E F G K M T, .k6 E F G K O Q, .k6 E F G K O R, .k6 E F G K O S, .k6 E F G K Q R, .k6 E F G K Q S, .k6 E F G K R S
]
private def spA47 : List (OrigSpec) := [
  .k6 E F G L M Q, .k6 E F G L M R, .k6 E F G L M S, .k6 E F G L O Q, .k6 E F G L O R, .k6 E F G L O S, .k6 E F G L Q R, .k6 E F G M R S,
  .k6 E F I L M R, .k6 E F J K M O, .k6 E F J K M Q, .k6 E F J K M R, .k6 E F J K M S, .k6 E F J K M T, .k6 E F J K O Q, .k6 E F J K O S,
  .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J K Q T, .k6 E F J K R S, .k6 E F J K R T, .k6 E F J K S T, .k6 E F J L M Q, .k6 E F J L M S,
  .k6 E F J L O Q, .k6 E F J L O R, .k6 E F J L Q R, .k6 E F J M O S, .k6 E F J M Q S, .k6 E F J M R S, .k6 E F J M R T, .k6 E F K L M Q
]
private def spA48 : List (OrigSpec) := [
  .k6 E F K Q R S, .k6 E F K R S T, .k6 E F L M Q R, .k6 E F L M Q S, .k6 E F L O S T, .k6 E F M Q R S, .k6 E F M R S T, .k6 E F O R S T,
  .k6 E F Q R S T, .k6 E G I L M Q, .k6 E G I L M R, .k6 E G I L M S, .k6 E G K M Q T, .k6 E G K M R S, .k6 E G K Q R S, .k6 E G K R S T,
  .k6 E G L O S T, .k6 E G L Q S T, .k6 E G M O R S, .k6 E G O Q S T, .k6 E G O R S T, .k6 E J K M O Q, .k6 E J K M O R, .k6 E J K M O S,
  .k6 E J K M O T, .k6 E J K M Q R, .k6 E J K M Q S, .k6 E J K M Q T, .k6 E J K M R S, .k6 E J K M R T, .k6 E J K M S T, .k6 E J K O Q R
]
private def spA49 : List (OrigSpec) := [
  .k6 E J K O Q S, .k6 E J K O R S, .k6 E J K O S T, .k6 E J K Q R S, .k6 E J K Q R T, .k6 E J K Q S T, .k6 E J K R S T, .k6 E J L M Q R,
  .k6 E J L M Q S, .k6 E J L M R S, .k6 E J L O Q R, .k6 E J L O R S, .k6 E J L O S T, .k6 E J L Q R S, .k6 E J L Q S T, .k6 E J M O Q R,
  .k6 E J M O R S, .k6 E J M O S T, .k6 E J M Q R S, .k6 E J M Q R T, .k6 E J M Q S T, .k6 E J M R S T, .k6 E J O Q R S, .k6 E J O R S T,
  .k6 E J Q R S T, .k6 E K L M Q R, .k6 E K L O Q R, .k6 E K L O R S, .k6 E K L Q R S, .k6 E K L Q S T, .k6 E K L R S T, .k6 E K M O Q R
]
private def spA50 : List (OrigSpec) := [
  .k6 E K M O R S, .k6 E K M O S T, .k6 E K M Q R S, .k6 E K M Q S T, .k6 E K M R S T, .k6 E K O Q S T, .k6 E K O R S T, .k6 E K Q R S T,
  .k6 E M O Q R S, .k6 E M O Q S T, .k6 E M O R S T, .k6 E M Q R S T, .k6 F J L O Q R, .k6 F J L Q S T, .k6 F K L O Q R, .k6 F K M O Q R,
  .k6 F K M O R S, .k6 F K M Q S T, .k6 F K M R S T, .k6 F K O R S T, .k6 F K Q R S T, .k6 F M O Q R S, .k6 F M O Q S T, .k6 F M O R S T,
  .k6 F M Q R S T, .k6 G I L Q S T, .k6 G L M Q S T, .k6 J K M R S T, .k6 J K O R S T, .k6 J L O Q S T, .k6 J M O Q R S, .k6 J M O Q S T
]
private def spA51 : List (OrigSpec) := [
  .k6 J M Q R S T, .k6 K L M Q S T, .k6 K L M R S T, .k6 K L O Q R S, .k6 K L O Q S T, .k6 K L O R S T, .k6 K L Q R S T, .k6 K M O Q R S,
  .k6 K M O Q S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G B E D F, .j44 A J B D F G, .j44 A J B D F I, .j44 A J B E D F, .j44 A J B E D G,
  .j44 A J B E F G, .j44 A J B E F I, .j44 A J B F D E, .j44 A J D E F G, .j44 A J D E F I, .j44 A J E F D G, .j35 A J B D E F, .j35 A J B D E G,
  .j35 A J B D F G, .j35 A J D B F G, .j35 A J E B D F, .j35 A J E B D G, .j35 A J E B D I, .j35 A J E B F G, .j35 A J E D F G, .j44 A K B E D F
]
private def spA52 : List (OrigSpec) := [
  .j35 A K B B D E, .j35 A K B D E F, .j35 A K B D E J, .j35 A K E B D F, .j35 A K E B D J, .j35 A K E D F J, .j35 A K F D E J, .j44 A L B D F G,
  .j44 A L B E D F, .j44 A L B F D E, .j44 A L B J D F, .j44 A L B K D F, .j44 A L B K F G, .j44 A L D E F G, .j44 A L D J B F, .j44 A L D J F G,
  .j44 A L E J B D, .j44 A L E J B F, .j44 A L E J D F, .j44 A L E K B D, .j44 A L E K D F, .j44 A L F J B D, .j44 A L J K D F, .j35 A L E B D F,
  .j35 A L J D E F, .j35 A L K B D E, .j35 A L K B D F, .j35 A L K B D G, .j35 A L K B E F, .j35 A L K D E G, .j44 A M B K D E, .j44 A M B K D F
]
private def spA53 : List (OrigSpec) := [
  .j44 A M D E I K, .j44 A M E K D F, .j44 A M E K D L, .j44 A M F J I K, .j35 A M B D E F, .j35 A M B D E K, .j35 A M B E J K, .j35 A M E B D F,
  .j35 A M E B D K, .j35 A M E B D L, .j35 A M E B J K, .j35 A M E D F J, .j35 A M E D F K, .j35 A M E D J K, .j35 A M E F J K, .j35 A M K B D E,
  .j35 A M K B D J, .j35 A M K B E F, .j35 A M K B E J, .j35 A M K B E L, .j35 A M K B F J, .j35 A M K B F L, .j35 A M K B J L, .j35 A M K D E F,
  .j35 A M K D E J, .j35 A M K D F J, .j35 A M K D J L, .j35 A M K E G L, .j35 A M K E J L, .j35 A O E B D J, .j35 A O E B E M, .j35 A O E D F J
]
private def spA54 : List (OrigSpec) := [
  .j35 A O M B D E, .j35 A O M B E F, .j35 A O M B E K, .j35 A O M B F K, .j35 A O M D E F, .j35 A O M E F K, .j35 A O M E J K, .j35 A O M E J L,
  .j44 A Q F J E F, .j35 A Q B D E F, .j35 A Q B E J K, .j35 A Q E B D F, .j35 A Q E B D J, .j35 A Q E B J K, .j35 A Q E D F J, .j35 A Q E D G J,
  .j35 A Q E D J K, .j35 A Q E E J K, .j35 A Q E F J K, .j35 A Q E G L M, .j35 A Q K B E J, .j35 A Q K B F J, .j35 A Q K E L M, .j35 A Q K J L M,
  .j35 A Q M B D E, .j35 A Q M B E K, .j35 A Q M D E F, .j35 A Q M E J K, .j44 A S F J E F, .j44 A T F J E F, .j44 B J E F D G, .j35 B J E D E G
]
private def spA55 : List (OrigSpec) := [
  .j35 B J E D E I, .j35 B J E D F G, .j35 B J E D F I, .j35 B J E D G I, .j35 B J F D E G, .j35 B K E D F I, .j35 B K F D E J, .j44 B L D J E F,
  .j44 B L D J F G, .j44 B L D J F I, .j44 B L D K F G, .j44 B L D K F I, .j44 B L E J D E, .j44 B L E J D F, .j44 B L E J D G, .j44 B L E J D I,
  .j44 B L E J F G, .j44 B L E K D F, .j44 B L E K D G, .j44 B L E K D I, .j44 B L E K F I, .j44 B L E K G I, .j44 B L F G D I, .j44 B L F J D E,
  .j44 B L F J D G, .j44 B L F K D G, .j44 B L J K D E, .j44 B L J K D F, .j44 B L J K D G, .j44 B L J K D I, .j44 B L J K F I, .j35 B L J D E F
]
private def spA56 : List (OrigSpec) := [
  .j35 B L J D F G, .j35 B L J E G I, .j35 B L K D E F, .j35 B L K D E G, .j35 B L K D E I, .j35 B L K D F G, .j35 B L K D F I, .j35 B L K E F I,
  .j35 B L K E G I, .j44 B M E K D G, .j44 B M E K F G, .j44 B M F K D E, .j44 B M F K E J, .j35 B M E D F J, .j35 B M E D F K, .j35 B M E D G K,
  .j35 B M E D G L, .j35 B M E D J K, .j35 B M E F G K, .j35 B M E F J K, .j35 B M E G I L, .j35 B M F E J K, .j35 B M J D J K, .j35 B M K D E F,
  .j35 B M K D E G, .j35 B M K D E I, .j35 B M K D E J, .j35 B M K D E L, .j35 B M K D F G, .j35 B M K D G L, .j35 B M K D J L, .j35 B M K E G I
]
private def spA57 : List (OrigSpec) := [
  .j35 B M K E G L, .j35 B M K E J L, .j35 B M K F G L, .j35 B M K F J L, .j44 B O E J D F, .j44 B O E J D G, .j44 B O E L D F, .j44 B O E L D G,
  .j44 B O E M D G, .j44 B O E M F G, .j44 B O E M J K, .j44 B O F J D G, .j44 B O F L D G, .j44 B O F L E G, .j44 B O J L D F, .j44 B O J L D G,
  .j35 B O E D F J, .j35 B O E D G J, .j35 B O E D G K, .j35 B O M D E K, .j35 B O M D G I, .j35 B O M D G L, .j35 B O M D J K, .j35 B O M D J L,
  .j35 B O M E G I, .j35 B O M E J K, .j35 B O M E J L, .j35 B O M F J K, .j35 B Q E D F J, .j35 B Q E D F K, .j35 B Q E D G J, .j35 B Q E D G K
]
private def spA58 : List (OrigSpec) := [
  .j35 B Q E D G L, .j35 B Q E D J K, .j35 B Q E D K M, .j35 B Q E D L M, .j35 B Q E E J K, .j35 B Q E F G K, .j35 B Q E F L M, .j35 B Q E J K M,
  .j35 B Q E J L M, .j35 B Q E J L O, .j35 B Q F D G J, .j35 B Q F E J K, .j35 B Q K D E J, .j35 B Q K D L M, .j35 B Q K E L M, .j35 B Q K E L O,
  .j35 B Q K F J M, .j35 B Q K F L M, .j35 B Q K F L O, .j35 B Q M D E K, .j35 B Q M D J K, .j35 B Q M D J L, .j35 B Q M E J K, .j35 B Q M E L O,
  .j35 B Q M K L O, .j44 B R J K D E, .j44 B R J M J K, .j35 B R E D G K, .j35 B R E D J K, .j35 B R E D K M, .j35 B R E D L M, .j35 B R E J K M
]
private def spA59 : List (OrigSpec) := [
  .j35 B R E J K Q, .j35 B R E J L O, .j35 B R K D L M, .j35 B R K D L O, .j35 B R K E J M, .j35 B R K E L O, .j35 B R K F J M, .j35 B R K F L O,
  .j35 B R K J L O, .j35 B R K K L O, .j35 B R M D E K, .j35 B R M D J L, .j35 B R M E J K, .j35 B R M E L O, .j35 B R M K L O, .j35 B R M K L Q,
  .j35 B R Q D G J, .j35 B R Q E L M, .j44 B T F J E F, .j44 D J E F F G, .j44 D L E G F I, .j44 D L E J F G, .j44 D L E J F I, .j44 D L E J G I,
  .j44 D L E K F G, .j44 D L E K F I, .j44 D L E K F J, .j44 D L E K G I, .j44 D L F G G I, .j44 D L G K F I, .j44 D L J K F G, .j44 D L J K F I
]
private def spA60 : List (OrigSpec) := [
  .j44 D L J K G I, .j44 D M E J I L, .j44 D M E K F G, .j44 D M E K G L, .j44 D M E K I L, .j44 D M E K J L, .j44 D M F J G K, .j44 D M F J I L,
  .j44 D M F K J L, .j44 D M J K F G, .j44 D M J K G L, .j44 D M J K I L, .j35 D M E F G K, .j35 D M E F G L, .j35 D M E F I K, .j35 D M E F I L,
  .j35 D M E F J K, .j35 D M E G I K, .j35 D M E G I L, .j35 D M K F G L, .j44 D O E J F G, .j44 D O E J G I, .j44 D O E J G L, .j44 D O E K G L,
  .j44 D O E L F G, .j44 D O E L F I, .j44 D O E L G I, .j44 D O E M F G, .j44 D O E M F I, .j44 D O E M G I, .j44 D O E M G K, .j44 D O E M G L
]
private def spA61 : List (OrigSpec) := [
  .j44 D O E M J K, .j44 D O E M J L, .j44 D O F G E F, .j44 D O G L F I, .j44 D O J L F G, .j44 D O J L F I, .j44 D O J M F G, .j44 D O J M G I,
  .j44 D O K M G I, .j44 D O L M F I, .j35 D O E F G J, .j35 D O E F G K, .j35 D O E G K M, .j35 D O E J K M, .j35 D O M F J K, .j44 D Q E F G J,
  .j44 D Q E I F O, .j44 D Q E K F L, .j44 D Q E K I L, .j44 D Q E M F O, .j44 D Q E M G I, .j44 D Q E M G K, .j44 D Q E M G L, .j44 D Q E M G O,
  .j44 D Q E M L O, .j44 D Q E O G K, .j44 D Q E O G L, .j44 D Q F K L M, .j44 D Q F K L O, .j44 D Q F M L O, .j44 D Q G I F O, .j44 D Q G K I O
]
private def spA62 : List (OrigSpec) := [
  .j44 D Q G L F O, .j44 D Q J K F G, .j44 D Q J K F O, .j44 D Q J K G M, .j44 D Q J K L O, .j44 D Q J L F I, .j44 D Q J L F O, .j44 D Q J L G O,
  .j44 D Q J M F O, .j44 D Q J M G O, .j44 D Q J O G L, .j44 D Q K M F L, .j44 D Q K M F O, .j44 D Q L M F O, .j44 D Q M O F I, .j35 D Q E F G J,
  .j35 D Q E F G K, .j35 D Q E F G L, .j35 D Q E F G O, .j35 D Q E F I L, .j35 D Q E F K M, .j35 D Q E F L M, .j35 D Q E F L O, .j35 D Q E G I L,
  .j35 D Q E G I O, .j35 D Q E G K M, .j35 D Q E G K O, .j35 D Q E G L M, .j35 D Q E G L O, .j35 D Q E I L M, .j35 D Q E J K M, .j35 D Q E J L M
]
private def spA63 : List (OrigSpec) := [
  .j35 D Q E J L O, .j35 D Q E K L O, .j35 D Q K G I O, .j35 D Q M F J L, .j44 D R E J F Q, .j44 D R E K G L, .j44 D R E M G I, .j44 D R E M G L,
  .j44 D R E M G O, .j44 D R E M L Q, .j44 D R E O G K, .j44 D R E O G L, .j44 D R E Q F O, .j44 D R E Q G L, .j44 D R F K L M, .j44 D R F K L O,
  .j44 D R F K L Q, .j44 D R F M L O, .j44 D R F Q L M, .j44 D R G K I O, .j44 D R G K I Q, .j44 D R G L F O, .j44 D R G L F Q, .j44 D R G M I Q,
  .j44 D R J K F O, .j44 D R J K G L, .j44 D R J L F O, .j44 D R J L F Q, .j44 D R J M G L, .j44 D R J O G L, .j44 D R J Q G L, .j44 D R K M F O
]
private def spA64 : List (OrigSpec) := [
  .j44 D R K M J K, .j44 D R L M F O, .j44 D R M O J K, .j35 D R E F G J, .j35 D R E F G K, .j35 D R E F I O, .j35 D R E F J K, .j35 D R E F K Q,
  .j35 D R E F L O, .j35 D R E G I O, .j35 D R E G K M, .j35 D R E G K O, .j35 D R E G K Q, .j35 D R E G L M, .j35 D R E G L O, .j35 D R E G L Q,
  .j35 D R E I L M, .j35 D R E I L Q, .j35 D R E J K M, .j35 D R E J K Q, .j35 D R E J L M, .j35 D R E J L O, .j35 D R E J L Q, .j35 D R E K L O,
  .j35 D R E K L Q, .j35 D R E L M Q, .j35 D R K J L O, .j35 D R Q G L O, .j35 D S E F G J, .j35 D S E G K M, .j35 D S E G K O, .j35 D S E G K Q
]
private def spA65 : List (OrigSpec) := [
  .j35 D S E G K R, .j35 D S E G L M, .j35 D S E G L Q, .j35 D S E G M R, .j35 D S E J K Q, .j35 D S E J K R, .j35 D S E L M Q, .j44 E M F G J K,
  .j44 E M F J G K, .j44 E M F J J K, .j44 E M F K G L, .j44 E M F K J L, .j35 E M K F G L, .j35 E M K F I L, .j35 E M K F J L, .j35 E M K G I L,
  .j44 E O F J J M, .j44 E O F K J L, .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M J K, .j44 E O F M J L, .j44 E O G M F I, .j44 E O J L F G,
  .j44 E O J L F I, .j44 E O J L G I, .j44 E O J M F G, .j44 E O J M F I, .j44 E O J M G I, .j44 E O J M G L, .j44 E O K M J L, .j44 E O L M F G
]
private def spA66 : List (OrigSpec) := [
  .j44 E O L M F I, .j44 E O L M J L, .j35 E O F G K M, .j35 E O F J K M, .j35 E O J J K M, .j35 E O K F G L, .j35 E O K J K M, .j35 E O M F G J,
  .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F J K, .j35 E O M J K M, .j44 E Q F J G K, .j44 E Q F J J K, .j44 E Q F J L M, .j44 E Q F K G L,
  .j44 E Q F K L O, .j44 E Q F M G L, .j44 E Q F M G O, .j44 E Q F M J K, .j44 E Q F M J L, .j44 E Q F M L O, .j44 E Q F O G K, .j44 E Q F O G L,
  .j44 E Q F O J K, .j44 E Q F O J L, .j44 E Q G L F O, .j44 E Q G M F I, .j44 E Q G M F O, .j44 E Q G M J K, .j44 E Q J L F I, .j44 E Q J M F G
]
private def spA67 : List (OrigSpec) := [
  .j44 E Q J M F I, .j44 E Q J M F O, .j44 E Q J M G I, .j44 E Q J M L O, .j44 E Q K M F O, .j44 E Q K O F I, .j44 E Q L M F O, .j44 E Q M O K L,
  .j35 E Q F G K M, .j35 E Q F G K O, .j35 E Q F J K M, .j35 E Q F J K O, .j35 E Q F J L M, .j35 E Q F J L O, .j35 E Q F J M O, .j35 E Q F K L O,
  .j35 E Q J J K M, .j35 E Q J K L O, .j35 E Q K F G J, .j35 E Q K F G O, .j35 E Q K F L M, .j35 E Q K F L O, .j35 E Q K G I L, .j35 E Q K J L M,
  .j35 E Q K J L O, .j35 E Q M F G L, .j35 E Q M F J K, .j35 E Q M F L O, .j35 E Q M G L O, .j35 E Q M J K M, .j35 E Q M J K O, .j35 E Q M J L O
]
private def spA68 : List (OrigSpec) := [
  .j35 E Q M K L O, .j35 E Q O J K M, .j35 E Q O J K O, .j44 E R F J J K, .j44 E R F K G L, .j44 E R F K J L, .j44 E R F K J M, .j44 E R F K L O,
  .j44 E R F M G L, .j44 E R F M G O, .j44 E R F M J K, .j44 E R F M L O, .j44 E R F O G K, .j44 E R F O G L, .j44 E R F Q G L, .j44 E R F Q J K,
  .j44 E R F Q L M, .j44 E R G L F Q, .j44 E R G M F O, .j44 E R J M F I, .j44 E R J M F O, .j44 E R J M G O, .j44 E R J M I Q, .j44 E R J M L O,
  .j44 E R J Q F G, .j44 E R J Q G I, .j44 E R K O J L, .j44 E R L M F O, .j44 E R M O J K, .j35 E R F G L M, .j35 E R F J K M, .j35 E R F J K O
]
private def spA69 : List (OrigSpec) := [
  .j35 E R F J K Q, .j35 E R F J L O, .j35 E R F J L Q, .j35 E R F J M O, .j35 E R K F L M, .j35 E R K F L O, .j35 E R K F L Q, .j35 E R K F O Q,
  .j35 E R K G L Q, .j35 E R K J K Q, .j35 E R K J L M, .j35 E R K J L O, .j35 E R K J L Q, .j35 E R K J M Q, .j35 E R K J O Q, .j35 E R K L O Q,
  .j35 E R K M O Q, .j35 E R M F J K, .j35 E R M F L O, .j35 E R M F L Q, .j35 E R M J K O, .j35 E R M J K Q, .j35 E R M J L O, .j35 E R M J L Q,
  .j35 E R M K L O, .j35 E R M K L Q, .j35 E R O G K M, .j35 E R O J K M, .j35 E R O J K Q, .j35 E R O J L Q, .j35 E R O K L Q, .j35 E R Q F G J
]
private def spA70 : List (OrigSpec) := [
  .j35 E R Q F G K, .j35 E R Q F G L, .j35 E R Q F G M, .j35 E R Q F I L, .j35 E R Q F J K, .j35 E R Q F L M, .j35 E R Q G L M, .j35 E R Q G L O,
  .j35 E R Q J K M, .j35 E R Q J K O, .j35 E R Q J K Q, .j35 E R Q J L M, .j35 E R Q J L O, .j35 E R Q J M O, .j35 E R Q J M Q, .j35 E R Q K L O,
  .j35 E R Q K L Q, .j35 E R Q K M O, .j44 E S F O J K, .j44 E S K Q J L, .j44 E S Q R K Q, .j35 E S F J K M, .j35 E S F J K Q, .j35 E S F J K R,
  .j35 E S F J M O, .j35 E S F J M Q, .j35 E S F J M R, .j35 E S K G L O, .j35 E S K J K Q, .j35 E S K J L M, .j35 E S K J L O, .j35 E S K J L R
]
private def spA71 : List (OrigSpec) := [
  .j35 E S K L O R, .j35 E S K M Q R, .j35 E S M J K M, .j35 E S M J K O, .j35 E S M J K R, .j35 E S M J L R, .j35 E S M J M R, .j35 E S M K L R,
  .j35 E S M O Q R, .j35 E S O J K M, .j35 E S O J M O, .j35 E S O J M R, .j35 E S O K L R, .j35 E S O M Q R, .j35 E S Q F J M, .j35 E S Q G L O,
  .j35 E S Q J K M, .j35 E S Q J K R, .j35 E S Q J L M, .j35 E S Q J L O, .j35 E S Q J M O, .j35 E S Q J M R, .j35 E S Q K L O, .j35 E S Q K L R,
  .j35 E S Q K M O, .j35 E S Q M O R, .j35 E S R G L O, .j35 E S R J K M, .j35 E S R J K O, .j35 E S R J K Q, .j35 E S R J L Q, .j35 E S R J M Q
]
private def spA72 : List (OrigSpec) := [
  .j35 E S R J M R, .j35 E S R K L O, .j35 E S R K L Q, .j35 E S R K L R, .j35 E S R K O Q, .j35 E T F J K M, .j35 E T F J K R, .j35 E T F Q R S,
  .j35 E T K J K R, .j35 E T K J K S, .j35 E T K J L M, .j35 E T K J M S, .j35 E T K M Q S, .j35 E T K M R S, .j35 E T K Q R S, .j35 E T M G K M,
  .j35 E T M J K M, .j35 E T M J K O, .j35 E T M J M S, .j35 E T M J O S, .j35 E T M O R S, .j35 E T M Q R S, .j35 E T O J M S, .j35 E T O K R S,
  .j35 E T O M R S, .j35 E T Q G K Q, .j35 E T Q J K M, .j35 E T Q J K Q, .j35 E T Q J M O, .j35 E T Q J M R, .j35 E T Q J M S, .j35 E T Q J R S
]
private def spA73 : List (OrigSpec) := [
  .j35 E T Q M R S, .j35 E T Q O R S, .j35 E T R J K M, .j35 E T R J K Q, .j35 E T R J K R, .j35 E T R J M O, .j35 E T R J M Q, .j35 E T R J M S,
  .j35 E T R J O S, .j35 E T R J Q S, .j35 E T R M O S, .j35 E T R M Q S, .j35 E T R O Q S, .j35 E T R O R S, .j35 E T S J K M, .j35 E T S J K Q,
  .j35 E T S J K R, .j35 E T S J M O, .j35 E T S J M Q, .j35 E T S J M R, .j35 E T S J M S, .j35 E T S J Q R, .j35 E T S K M O, .j35 E T S M Q R,
  .j35 E T S O Q R, .j44 F M G K I L, .j44 F M J K G L, .j44 F M J K I L, .j44 F O J M G L, .j44 F Q G K I L, .j44 F Q G K I O, .j44 F Q G L I O
]
private def spA74 : List (OrigSpec) := [
  .j44 F Q G M I O, .j44 F Q J K G O, .j44 F Q J K I L, .j44 F Q J K I O, .j44 F Q J K L M, .j44 F Q J K L O, .j44 F Q J M G L, .j44 F Q J M I O,
  .j44 F Q J M L O, .j44 F Q J O G L, .j35 F Q J G K M, .j35 F Q J G K O, .j35 F Q K J L M, .j35 F Q K J L O, .j35 F Q L J L M, .j35 F Q M J K M,
  .j35 F Q O J K M, .j35 F Q O J K O, .j44 F R G K I O, .j44 F R G K I Q, .j44 F R G L I Q, .j44 F R G L O Q, .j44 F R G M I O, .j44 F R G M I Q,
  .j44 F R J K G L, .j44 F R J K I O, .j44 F R J K L M, .j44 F R J K L O, .j44 F R J K L Q, .j44 F R J K O Q, .j44 F R J M G L, .j44 F R J M G O
]
private def spA75 : List (OrigSpec) := [
  .j44 F R J M L O, .j44 F R J O G L, .j44 F R J O L Q, .j44 F R J Q G L, .j44 F R J Q L M, .j44 F R K M G L, .j44 F R K O G L, .j44 F R M O G L,
  .j35 F R K J L M, .j35 F R K J L O, .j35 F R K J O Q, .j35 F R K L O Q, .j35 F R M J K M, .j35 F R M K L O, .j35 F R M K L Q, .j35 F R O J K M,
  .j35 F R O J K Q, .j35 F R O J L Q, .j35 F R O K L Q, .j35 F R Q G K M, .j35 F R Q G K O, .j35 F R Q G L M, .j35 F R Q G L O, .j35 F R Q J K O,
  .j35 F R Q J K Q, .j35 F R Q J L O, .j35 F R Q K L O, .j44 F S J K G L, .j44 F S J K L O, .j44 F S K Q L O, .j35 F S K J K Q, .j35 F S K J K R
]
private def spA76 : List (OrigSpec) := [
  .j35 F S K L O R, .j35 F S K M Q R, .j35 F S M J K M, .j35 F S O J K M, .j35 F S O J M O, .j35 F S O J M Q, .j35 F S O J M R, .j35 F S O K L R,
  .j35 F S O M Q R, .j35 F S Q J K M, .j35 F S Q J K R, .j35 F S Q J M O, .j35 F S Q J M Q, .j35 F S Q J M R, .j35 F S Q K L R, .j35 F S Q M O R,
  .j35 F S R G K O, .j35 F S R J K M, .j35 F S R J K R, .j35 F S R J M O, .j35 F S R J M Q, .j35 F S R K M O, .j35 F S R M O Q, .j35 F T K J K S,
  .j35 F T K M R S, .j35 F T M J K M, .j35 F T M K R S, .j35 F T M O Q R, .j35 F T M O R S, .j35 F T M Q R S, .j35 F T O J M S, .j35 F T O K R S
]
private def spA77 : List (OrigSpec) := [
  .j35 F T O M R S, .j35 F T Q G K Q, .j35 F T Q J K M, .j35 F T Q J M O, .j35 F T Q J M R, .j35 F T Q J M S, .j35 F T Q J R S, .j35 F T Q M R S,
  .j35 F T Q O R S, .j35 F T R J K M, .j35 F T R J K R, .j35 F T R J M O, .j35 F T R J M Q, .j35 F T R J M R, .j35 F T R J M S, .j35 F T R J Q S,
  .j35 F T R K Q S, .j35 F T R M Q S, .j35 F T R O Q S, .j35 F T S G K M, .j35 F T S J K M, .j35 F T S J K R, .j35 F T S J M O, .j35 F T S J M Q,
  .j35 F T S J M R, .j35 F T S J M S, .j35 F T S J Q R, .j35 F T S K M O, .j35 F T S M O Q, .j35 F T S M Q R, .j35 F T S O Q R, .j44 G M J K I L
]
private def spA78 : List (OrigSpec) := [
  .j44 G M J K K L, .j44 G O J M K L, .j44 G O L M K L, .j44 G Q J K I L, .j44 G Q J K I M, .j44 G Q J K I O, .j44 G Q J K L M, .j44 G Q J K L O,
  .j44 G Q J K M O, .j44 G Q J M I K, .j44 G Q J M I L, .j44 G Q J M I O, .j44 G Q J M K L, .j44 G Q J M L O, .j44 G Q K M I L, .j44 G Q K M I O,
  .j44 G Q K M L O, .j35 G Q J I K M, .j35 G Q J I L M, .j35 G Q J K L M, .j35 G Q K I L M, .j44 G R J K I L, .j44 G R J K I M, .j44 G R J K I O,
  .j44 G R J K I Q, .j44 G R J K K L, .j44 G R J K L M, .j44 G R J K L O, .j44 G R J K L Q, .j44 G R J K M O, .j44 G R J K M Q, .j44 G R J K O Q
]
private def spA79 : List (OrigSpec) := [
  .j44 G R J M I K, .j44 G R J M I L, .j44 G R J M I O, .j44 G R J M I Q, .j44 G R J M L O, .j44 G R J M L Q, .j44 G R J M O Q, .j44 G R J O L Q,
  .j44 G R J Q I L, .j44 G R J Q I O, .j44 G R J Q L M, .j44 G R J Q L O, .j44 G R K M I L, .j44 G R K M I O, .j44 G R K M I Q, .j44 G R K M L O,
  .j44 G R K M L Q, .j44 G R K Q I M, .j44 G R K Q I O, .j44 G R K Q L O, .j44 G R L M O Q, .j35 G R J I L M, .j35 G R J I L Q, .j35 G R J L M Q,
  .j35 G R J L O Q, .j35 G R J M O Q, .j35 G R K I L Q, .j44 G S J K I L, .j44 G S J K I R, .j44 G S J K L M, .j44 G S J K L O, .j44 G S J K L R
]
private def spA80 : List (OrigSpec) := [
  .j44 G S J K M R, .j44 G S J K O R, .j44 G S J K Q R, .j44 G S J M L Q, .j44 G S J M L R, .j44 G S J M O R, .j44 G S J O L Q, .j44 G S J Q L O,
  .j44 G S J R L O, .j44 G S K M L Q, .j44 G S K M L R, .j44 G S K O L Q, .j44 G S K O L R, .j44 G S K Q L O, .j44 G S K Q L R, .j44 G S K R I Q,
  .j44 G S K R L M, .j44 G S K R L O, .j44 G S K R L Q, .j44 G S K R M O, .j44 G S L M O R, .j44 G S L Q I L, .j35 G S J L M Q, .j35 G S J L O R,
  .j44 G T J K R S, .j44 I R J K O Q, .j44 I R K M L Q, .j44 I R K M O Q, .j44 I R L M O Q, .j44 I S J K M R, .j44 I S J K O R, .j44 I S J K Q R
]
private def spA81 : List (OrigSpec) := [
  .j44 I S K O O R, .j44 I S L M O R, .j44 I S L M Q R, .j44 I S L O O Q, .j44 I T J K Q S, .j44 I T J K R S, .j44 I T L M Q S, .j44 I T L M R S,
  .j35 J R K L M Q, .j35 J R K L O Q, .j35 J R K M O Q, .j35 J R M L O Q, .j44 J S Q R L O, .j35 J S K L M R, .j35 J S K L O R, .j35 J S K M O R,
  .j35 J S K M Q R, .j44 J T Q S M R, .j35 J T K L Q S, .j35 J T K M Q S, .j35 J T K M R S, .j35 J T K Q R S, .j44 K Q M O L O, .j44 K R M O L O,
  .j44 K R M O L Q, .j44 K R M Q L O, .j44 K R M Q L Q, .j35 K R M L O Q, .j35 K R Q M O Q, .j44 K S M O L O, .j44 K S M O L Q, .j44 K S M O L R
]
private def spA82 : List (OrigSpec) := [
  .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S Q R L O, .j44 K S Q R M O,
  .j35 K S M L O Q, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j35 K S Q L O R, .j35 K S Q M O R, .j35 K S R L O Q,
  .j35 K S R M O Q, .j35 K S R M O R, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q L O, .j44 K T M Q O R, .j44 K T M Q O S,
  .j44 K T M R L O, .j44 K T M R L S, .j44 K T M R O Q, .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S O Q, .j44 K T M S O R
]
private def spA83 : List (OrigSpec) := [
  .j44 K T M S Q R, .j44 K T Q R M O, .j44 K T Q R M R, .j44 K T Q R O S, .j44 K T Q R R S, .j44 K T Q S M O, .j44 K T Q S O R, .j44 K T R S L O,
  .j44 K T R S M O, .j44 K T R S O Q, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S,
  .j35 K T O L Q S, .j35 K T Q M O R, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T R L Q S, .j35 K T R M O Q, .j35 K T R M O R, .j35 K T R M O S,
  .j35 K T R M Q S, .j35 K T S L Q R, .j35 K T S L Q S, .j35 K T S M O Q, .j35 K T S M O R, .j35 K T S M Q R, .j44 L S M O Q R, .j44 L S M Q O R
]
private def spA84 : List (OrigSpec) := [
  .j44 L T M O Q S, .j44 L T M O R S, .j44 L T M Q R S, .j44 L T M R Q S, .j44 L T M S Q R, .j44 L T Q R M Q, .j44 L T Q R O Q, .j35 M S R O Q R,
  .j44 M T Q R O Q, .j44 M T Q R O S, .j44 M T Q S O Q, .j44 M T Q S O R, .j44 M T Q S R S, .j44 M T R S O Q, .j44 M T R S O R, .j44 M T R S Q S,
  .j35 M T Q O R S, .j35 M T R O Q S, .j35 M T R O R S, .j35 M T S O Q R
]

private def origSpecsA : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spA0) (.leaf spA1)) (.node (.leaf spA2) (.node (.leaf spA3) (.leaf spA4)))) (.node (.node (.leaf spA5) (.leaf spA6)) (.node (.leaf spA7) (.node (.leaf spA8) (.leaf spA9))))) (.node (.node (.node (.leaf spA10) (.leaf spA11)) (.node (.leaf spA12) (.node (.leaf spA13) (.leaf spA14)))) (.node (.node (.leaf spA15) (.node (.leaf spA16) (.leaf spA17))) (.node (.leaf spA18) (.node (.leaf spA19) (.leaf spA20)))))) (.node (.node (.node (.node (.leaf spA21) (.leaf spA22)) (.node (.leaf spA23) (.node (.leaf spA24) (.leaf spA25)))) (.node (.node (.leaf spA26) (.leaf spA27)) (.node (.leaf spA28) (.node (.leaf spA29) (.leaf spA30))))) (.node (.node (.node (.leaf spA31) (.leaf spA32)) (.node (.leaf spA33) (.node (.leaf spA34) (.leaf spA35)))) (.node (.node (.leaf spA36) (.node (.leaf spA37) (.leaf spA38))) (.node (.leaf spA39) (.node (.leaf spA40) (.leaf spA41))))))) (.node (.node (.node (.node (.node (.leaf spA42) (.leaf spA43)) (.node (.leaf spA44) (.node (.leaf spA45) (.leaf spA46)))) (.node (.node (.leaf spA47) (.leaf spA48)) (.node (.leaf spA49) (.node (.leaf spA50) (.leaf spA51))))) (.node (.node (.node (.leaf spA52) (.leaf spA53)) (.node (.leaf spA54) (.node (.leaf spA55) (.leaf spA56)))) (.node (.node (.leaf spA57) (.node (.leaf spA58) (.leaf spA59))) (.node (.leaf spA60) (.node (.leaf spA61) (.leaf spA62)))))) (.node (.node (.node (.node (.leaf spA63) (.leaf spA64)) (.node (.leaf spA65) (.node (.leaf spA66) (.leaf spA67)))) (.node (.node (.leaf spA68) (.node (.leaf spA69) (.leaf spA70))) (.node (.leaf spA71) (.node (.leaf spA72) (.leaf spA73))))) (.node (.node (.node (.leaf spA74) (.leaf spA75)) (.node (.leaf spA76) (.node (.leaf spA77) (.leaf spA78)))) (.node (.node (.leaf spA79) (.node (.leaf spA80) (.leaf spA81))) (.node (.leaf spA82) (.node (.leaf spA83) (.leaf spA84)))))))

private def rsA0 : List (List Lit × List Cid) := [
  ([A3,F7,L7,P E M T,F4,P K M T,A1,A0],[a1,a5,a2,a6,a8,w7,g I R,g J J,h7,d O Q,h1,e T A,f K M,j R M,d D R,u1,c5,e I E,g L R,h Q G,c M J]), ([E6,A4,A0],[a4,a3,a7,a1,a6,w8,b9,g J I,f0,u7]),
  ([A2,K4,A4,A0,F8,Q2,L8,Y6,B3],[a4,a0,a3,a1,a5,a2,w9,e A A,c9,d3,e6,d2,c1,g D D,e T B,i K O,i K T,c8,d0,i7,e I A,e I F,e9,z6,f T O,e5,n3,h2,h L L,d J J,h S J,e I M,j D L,j D S,l I B,h T J,d J O]), ([D0,G1,B3,B4,M3,A7,L8,R7,Y6,Q2,K4,L9,F8],[a4,a0,a1,f S J,e A A,b E R,d D G,a R O,h B Q,f T O,e M F,e5,m9]),
  ([D7,A4,F8,A0,B3],[a4,a0,a3,a7,a1,a5,a2,a6,a8,w9,b8,b1,u7,c9,f6,b5,i1,b9,y3,c1,g D D,b K S,g J D,c8,b O K,b B A,e T Q,f L K,i J O,d R O,e B B,v6,c K S,d E M,d K R,g D S,b A T,n6,a E L,b G B,l M E,f F I,g M R,h L O,h L S,f1,c5,d9,f8,d7,l M F,y4,c J L,l1,d0,v7,a D L,e Q T,j2,c K O,g O A,j O G,e M F,j G S,j O A,h B Q,e K K,l I B,i L L,d D L]), ([A6,O9,P M Q T,N F M O,F8],[a5,a2,i F B,i K O,a K T,f F Q]),
  ([Q8,L8,A1,A0,A9,A4,F4],[a4,a0,a3,a7,a1,a5,a2,a6,a8,h7,w9,b1,c2,d0,c9,i1,h1,e F I,c1,i E F,g J D,b S S,b F D,d Q L,l M G,f D J,g I F,l L R,g B L,l M I,d Q A,g I A,l F T,l J O,i E S,g F B,j B Q,v8,l M B]), ([K9,L8,A9,B5,D0,G2,A4,A0],[a4,a0,a2,a8,l F T,g I A,l J O,w9,b1,f S I,c1,b I L,g J D,g F B,n0,j R M,d J S]),
  ([L8,A7,A9,A4,A0,A1],[a4,a0,a3,a7,a1,a2,a6,h7,b1,c2,c9,f6,d3,e6,b5,i1,h1,e F I,g J D,c8,v9,b S S,b M I,d K R,l M G,w0,f Q A,l L R,d I S,g B L,h F B,l M J,e9,l M K,d Q A,e T B,f I S,f K O,f T O,i K O,i7,t5,e5,f1,d9,f8,d7,m9,f S J,e M L,d D G,h B Q]), ([A7,A4,A0,A1,A9],[a4,a0,a7,a1,a2,a6,w9,h7,l M L,b1,c2,c9,h1,e F I,g J D,b S S,d Q L,l M G,l L R,g D K,d R R,j R R,w7,d D R,i K O,i K Q,d Q A,u1,l J O,f K M]),
  ([K9,A4,A0,A9,A1],[a4,a0,a3,a1,a5,a2,a6,a8,g G E,g I L,l J O,w9,h7,b1,c9,b9,c1,b O K,j B R,h1,b B R,g J D,f5,y3,d Q L,f E O,l L R,h K K,g D K,l F T,g F B,v8,w7,l M B,i K Q]), ([A4,A1,A0,A9],[a4,a0,a3,a7,a1,a5,a2,a6,c F J,h7,w9,l M M,l M O,b1,c2,c9,e6,c F G,h1,e F I,d Q A,i0,c8,b S S,g D T,z6,e T B,i K O,l M G,l D R,w7,g G J,g I F,l L R,d I S,f F Q,g D K,l M I,h M M,h M O,d R R,d0,c5,d J J,e9,h L L,f T O,h2,e5,n3]),
  ([D5,A8,G5,A7,N B M Q,N A M Q],[a0,a1,a2,f6,d3,b5,g S K,h I E,v9,i7,d9,h I B,f1,t5]), ([A8,A7,G5,L0,D3,A1,A0,N B M Q,N A M Q],[a0,a1,a5,a2,l M R,d3,b5,c1,o7,f5,l J Q,e T A,f E O,f K M,i7,j5,d9,f1]),
  ([E2,N B M Q,A0,A1,V6,L0,I9],[a4,a0,a3,a1,a5,a6,c2,c9,b9,g J E,h K F,h K K,d Q O,f E O,h I A,b A S,l J Q,b A A,o7]), ([A8,O7,A0,O8,N A M Q,A1,M0,G6,G5,D3,N B M Q],[a4,a0,a3,a5,a6,c D F,h7,b1,b9,c D G,d S M,i K R,z7,h K K,l M S,d K B,d K E,c5,c L Q,g S G,n7,h T M,e I E,j D D])
]
private def rsA1 : List (List Lit × List Cid) := [
  ([A2,D5,O8,B9,J0],[a0,a3,a1,a5,n3,e6,d2,e5,d0,i K J,e9]), ([D0,M3,N A M Q,B4,L0,A7,E4,O8,D5,R2],[a0,a1,a2,i K I,e6,z8,d E A,e9,b A A,n5,i K J,g S I,e5,m9]),
  ([N K M T,N A M Q,A1,A0,N B M Q,O8,M0,G5,D3,N F M Q],[a4,a0,a3,a1,a5,a2,l J Q,h7,b1,c2,f9,f6,d3,c1,q5,o7,d S M,g J E,l J L,f5,z9,z8,g S K,h I E,i I A,i K R,c S F,b A A,n6,l M T,h I A,c I L,l O A,f8,h2,o8,l O B,c5,l O D,y4,d0,v7,e Q M,g S J,j2,j M M,g S I,i L O,n5,d E D]), ([Q8,N F M Q,E4,U7,L0,V6,P K M T,F4,P J M T,Y2,P E F T,J0],[a3,a5,y4,c J L,l1,d0,v7,a D L,e G F,j2,g S M,c5,e L R,b I D,n5,e K J,d E A,i G S]),
  ([A5,L0,V6,P K M T,E4,L1,B4,Y3,M0,P J M T,F4],[a0,a3,a1,a5,a6,a8,c5,b5,f E O,d B R,j R J,d L A,j5,f1,f G R,d9,f8,o8,m9,j G E,e L R,d E A,n5]), ([A3,D3,A1,A0],[a4,a0,a3,a1,a5,a2,a6,a8,f D D,f Q B,w7,g I G,g I R,h7,b1,c2,f6,d3,e6,c1,q5,b9,h1,g J E,f5,z9,j R J,i K R,j R M,d L A,l M T,c S F,l O E,b Q K,e T A,f E O,f K M,j B D,j B R,b Q J,n6,l O F,e9,f T M,e5,l O G,e I E,n3,i7,h2,c L Q,z7,n7,d K B]),
  ([Y7,J2,A0,A2,A1,U1,D3,F9],[a0,a7,a2,h S O,n8,g D K,i J R,c M E,h S K,g0,l K T,d K E,h T M,i A O,f A T,g R L]), ([J2,U1,A0,D3,E0,A2,A1],[a4,a0,a5,a2,l O I,b O E,b1,f9,c1,l F I,h8,i K M,l O J,e G R,e I A,e I K,e I M,a L L,i R G,j D J,i R F,l J L,d J T,d K E,l G A,h T F,j D R]),
  ([M6,A2,D3,K9,A1,A0,E0],[a4,a0,a3,a1,a5,a2,a6,a8,l O I,b1,e6,b5,d2,c1,j T B,v8,l F I,d0,w1,b B E,e S R,e9,g0,f T J,j T K,e5,n3,h2,h R Q,e I K,e I M,i R G,i R I,j D M,l G A,d M E,o2,l I K]), ([A2,D3,A0,A1,E0,K9],[a4,a0,a3,a1,a5,a2,l O I,l O L,b1,d3,e6,d2,c1,l F I,d0,f5,e S R,e9,l7,i7,f T J,c L Q,e5,l O K,n3,h2,z7,h K O,i R Q,h S O,e I K]),
  ([A8,R2,A0,D3,E0,A1],[a4,a0,a5,a2,l O I,b1,h K O,c1,l F I,f5,h S O,f E K,f G D,z7,i R Q]), ([I6,J2,D3,E0,A1,A0,A5],[a4,a0,a3,a1,a2,l O I,d G Q,b1,j3,f8,f6,c1,l F I,f2,f5,f K J,c5,n6,h A L,h G F,f M K,i R Q,n5,e L M,j2,m9,v7,e5,a S F,f T J]),
  ([L0,J2,F9,B4,V6,A5,E3],[a4,a0,a3,a5,a6,d K J,f E K,b9,j5,h K K,c K K,c5,g J S,n5,e L M]), ([J2,A5,D3,A1,A0,E0],[a4,a0,a3,a1,a5,a2,a6,l O I,l O Q,b1,c2,b5,c1,b9,l O O,l F I,g J E,f5,f K J,d K B,d9,f1,l O R,i R Q,f G D,f M K,h S O,h F R,h K R,c5]),
  ([P E K L,A5,E0,D3,A1,A0],[a4,a0,a3,a1,a2,a6,h7,l O I,l O S,b1,f9,f6,d3,b5,b9,c B O,c G E,f L T,i R Q,l F I,g F O,i J Q,i J S,v9,a I O,f M K,d E D,g0,f I M,a I E,h F O,g S O,j T G,j T K,f T J,d L D,e5,t5,f1,d9,h F L,o8,j J A]), ([U8,I6,A0,R3,D3,E0,A7,A1],[a4,a0,a3,a7,a1,a2,a8,f A T,f M K,l O I,b1,f8,l2,d3,c1,v8,l F I,h F O,b B E,g D K,i J J,g0,a D R,a I E,j T K,c J L,g S O,o8,f T J,f S R,e5,l K T,g R O,d E D,j J A])
]
private def rsA2 : List (List Lit × List Cid) := [
  ([D0,R2,A0,R3,N M Q T,U9],[a7,i Q S,l2,d E D,f S R,l K T]), ([R2,U9,A0,D3,Y8,P E F Q,J0,N M Q T,R3,B4,N F Q R,E0],[a4,a0,a3,a1,a5,a2,l Q B,j K E,b1,f9,c K R,d3,i R G,c J L,l1,d0,c J B,d D S,d D T,t6,a D L,f D R,g J Q,l G A,l I D,c J O,c K O,j O F,j G Q,j M T,e K F,l J L,i L G,d E D]),
  ([I6,D3,E0,A0,B1,K9,A1],[a4,a0,a3,a1,a2,a6,a8,l O I,l O M,b1,c9,f6,d3,c1,v8,l O Q,l F I,c8,a Q Q,c G E,e S R,f K J,g D K,i J J,d7,c G J,l Q A,n6,g B G,f I M,i R G,i R I,i R M,l Q D,d F E,o8,i R F,j T B,j T Q,c G Q,w1,f S E,l G A,c J L,l1,o2,a D L,e K S,l I K,c K Q,j O B]), ([V7,N M Q T,A0,N D E G,V8,O0],[a3,a7,a6,a8,h6,b9,j S T,j S S,c0,d L D,g B I,l K T]),
  ([D3,A1,A0,G7],[a4,a0,a3,a7,a1,a5,a2,a6,a8,l O I,d K J,b1,f9,d T L,e F L,d3,b5,c1,q5,b9,m4,v8,f5,z9,o9,l F I,b B E,l O M,l Q E,f E K,f K J,g D K,g0,l O S,l O T,d9,c G E,f1,j5,b6,c K K,d K S,d L I,g J S,l Q F,b Q A,w1,u8,l G A,b T D,i R G,d L D,e M S,j T G,h F O]), ([A8,G6,P E L M,J0,J9,A0,R3,G0,E0,X2,Y7,B4],[a0,a7,a1,l2,h6,d3,b5,d9,h R Q,j T J,j T K,w2,c L Q,g G B,i7,b B L,f1,j5]),
  ([B8,N A E Q,O1,J5,I6,E0,A0,W5,J9],[a0,a3,a1,a2,c A B,g G T,l K A,c K R,j R E,u8,z8,e T F,a9,b A A,t6,o8,a E G,c J O,f S R,i E J,c J L,a D O]), ([U8,R3,A0,A1,G0,J5,E0,W5,J9],[a4,a0,a3,a7,a1,a5,a2,b E E,f A T,f M K,f Q G,j B F,c2,d I J,l2,d3,b E D,g J E,a Q L,g S A,j R E,f G G,b D L,z8,g R S,h G B,a M T,b A A,g0,c T I,a M Q,l Q I,h2,l Q J,w2,j T J,g R Q,h F O,a D J,c5,c J I,e G F,g R K,h O Q,h T T,g B G]),
  ([A2,M7,U9,P F J Q,B9],[a0,a3,a1,a5,e J D,e6,d2,e5,d0,i R B,e9]), ([D0,M4,I6,J3,U9,P G M R],[a0,a1,i Q T,c9,d A I,c8,l D A,d7,i Q R]),
  ([P L M R,I6,J3,A1,A0,I9,E1,U9,R3,X2],[a0,a3,a7,a1,a2,a6,a O Q,j3,h2,l2,c9,d3,d B G,f2,b K M,i R E,j S J,j T J,c8,z9,j J B,b K L,u8,b J K,d7,n4,c S F,l Q L,l Q M,c5,d0,h G J,a K M,f M S,i L A,i L Q,e Q T,g R I,j M S,j O E,e Q I,l J T,h J R,o2,l B G]), ([I6,R4,J5,R3,E0,A0,W5,J9,G0,A1,E1],[a0,a3,a7,a1,a5,a2,l Q K,l2,e D D,d3,j R E,z8,f E D,b A A,g0,z9,l Q O,w2,c A B,g G T,l K A,u8,f E S,a9,c S F,o8,i E J,f S R,a K O,d0]),
  ([P K Q T,A5,G5,L0,A8,D5],[a0,a1,a5,a2,b5,z8,f K T,b A A,d9,f E S,f1,j5]), ([A5,A8,O1,U9,X2,G0,J9,A0,L0,D5],[a0,a7,a1,a5,a2,h6,d3,b5,f E D,l Q R,z9,l K A,w2,i R E,j T J,h K B,f G I,f1]),
  ([P L M R,D5,J3,A0,E1,A2,A8,O1,U9,X2],[a0,a3,a1,a5,a2,a6,i R E,j T J,e6,b5,j S J,d2,i1,b J K,e G G,h R Q,b A E,d0,c S F,e I M,i Q Q,j D I,j D Q,l J T,l B G,o2]), ([R3,J9,A0,G0,E0,E1,J5,W5,A1,B1],[a4,a0,a7,a1,a5,a2,l Q K,b1,l2,e D D,c9,i R S,i R Q,j R E,a Q R,l Q Q,z8,f E D,b A A,g0,a M D,l Q S,c T I,a A T,e G L,l Q T,e L F,w2,l K A,e T F,j D K,l Q I,e I M])
]
private def rsA3 : List (List Lit × List Cid) := [
  ([O1,R4,J2,A2,J5],[a1,a5,a2,h L A,j R E,e G L,z8,b A A]), ([U9,A2,J5,A8,J2,E0,E1,B1],[a4,a0,a7,a5,a2,i R S,b8,h3,e G I,l R B,e0,b B M,n8,h K D,z7,i K F,e G L]),
  ([A2,A8,A0,A1,J5,J2,E0,E1,B1],[a4,a0,a3,a7,a1,a5,a2,b7,l R D,b8,h3,e G I,e I K,f A T,j B O,e0,h S D,h S K,e G Q,h S Q,c Q L,n8,h K D,z7,h K O,i K F,f A D,g G F,g L B,o7,g T G,g R R,c G S,g L O]), ([U8,R2,A0,A8,A1,J5,A5],[a4,a0,a7,a1,a5,a2,b E E,f M K,f Q G,b8,h K O,b E D,e0,f G G,h S Q,c G J,h F S,o7,g G F,i K F,h K D,a M K,f E G,b B K,l F D]),
  ([L5,R2,G7,A0,A1,A8,U7],[a4,a0,a3,a7,a1,a5,a2,a6,h7,l Q G,a O T,e A D,b8,c2,b E I,e F L,m4,f3,d O Q,a O R,f O R,g G F,e0,f0,g J J,a J T,y5,h B A,h B D,i K F,l R E,a K G,h K D,f1,f E G,h G L,l D G,l E D,l F D,d J D,i M G,i M I,c K J,c0,g L F,m5,h G M,d L E,h O I]), ([N G L M,A8,A0,G7,A1],[a4,a0,a3,a7,a1,a5,a2,a6,l Q G,b8,b1,l2,w3,n8,d S G,m4,f3,d O Q,u2,e0,b E G,l R G,g J J,f E D,d S J,h K D,l R E,l R F,i R K,i R Q,d S L,l Q R,l K A]),
  ([A8,A1,A0,G7],[a4,a0,a3,a7,a1,a5,a2,a6,l Q G,l R I,b1,e F L,b9,m4,f3,d O Q,u2,d O S,f0,g J J,y5,j R E,l R A,z8,h S K,l R E,g0,f G D,i R Q,l Q S]), ([I4,P B E K,M3,D5,J9,A0,E1,B1,G0,N D J L,A1,U9,E0,J5],[a4,a0,a3,a7,a1,d G Q,d F G,f6,f L E,i K F,i R K,n6,w2,l K A,e M A,j2,m9,v7,e5,a S F,w4]),
  ([E7,P L M R,A0,D5,P E L M,A1,M3,F7,O2],[a2,g L T,g L G,g R J,h J S,e Q I]), ([U9,D5,A0,A1,M3,J9,J2,A7,E1,B1,G0,E0,J5],[a4,a0,a3,a7,a1,a5,a2,y6,i R S,f I K,b8,h3,d G S,f6,f E D,a G G,w3,e0,b B M,v9,n5,f J E,a M D,l R K,c T I,c I K,u1,e L F,f K T,h G K,l K A,f M S,d S L,i L R,l R L,d B G,i R D,w5,y7,d0,v7,g R I,j2,e Q I,q6,h J S]),
  ([D5,A7,J2,E0,A1,A0,J9,J5,M3,E1,B1,G0],[a4,a0,a3,a7,a2,y6,l R M,b8,h A L,z8,a G G,f A T,f M K,e0,g R M,a I T,h G G,u1,c I E,g L J,i J L,d B G,g B G,h G E,j K I,a J G,h A G,c G S,a B M]), ([V0,P E L M,J5,N A K Q,P B F J,I9,P B G L,U7,N B K Q,N E K Q],[a3,h G S,i K B,a J G,w5,c G S,d0,g S D,a K M,i G O]),
  ([I9,E8,A0,A1,N A K Q,M3,J5,P B F J,P B G L,U7,N B K Q,N E K Q,N D J L],[a7,a2,a M D,c T I,h G O,l R Q,d B G,g L G,e L J,g S B,l F D,c S T]), ([A7,J5,I6,A0,A1,J2,E0,J9,E1,B1,G0],[a4,a0,a3,a7,a1,a5,a2,y6,f I K,b8,c2,f8,d A A,f6,a G G,w3,e0,l R O,v9,o7,f J E,f B S,f O R,g G F,g I B,g S F,a J T,i K F,j G L,h B A,u1,h A G,l R R,f E G,h G L,l D G,l F D,d A O,i M I,i M G,c I I,d0,g M G,d G D,h G S,j G B,a J G,e Q J,c G S,d G B,g S D]),
  ([N E K Q,A1,A0,J5,B9,A2,J2,F9],[a4,a0,a3,a7,a5,a2,b D A,b8,a A T,d2,e G I,l R B,e0,d0,w3,i K F,w5,a M F,i K B,a M E,c T I,d B G,a Q F,g M F,g T M,e J A,g S E,e L F,f B S,d M F]), ([E7,J5,B9,A2,B4],[a4,a0,a7,e J G,g T M,b8,e0,e T K,j G O,n3,a Q I])
]
private def rsA4 : List (List Lit × List Cid) := [
  ([I4,A2,N F Q R,D5,B9,N G L M,A1,A0,J9,E0,J5],[a4,a0,a3,a7,a1,a5,b8,e6,d2,e0,d0,e T K,e9,n3,q7,e5,d B E,w4,i R L,l K A,f A T,d S L,g R K,g R T,h T T,g M D,c M G]), ([N A E Q,G0,J9,A0,N F Q R,D5,A2,F7,B9,X3],[a0,a3,a7,a1,a5,g R K,a E E,e6,d2,n3,g L R,d0,e5,c M G,e9,h T T,w4,w2,l K A]),
  ([A1,A9,A0],[a4,a0,a3,a7,a1,a5,a2,a6,l M Q,c2,e6,i1,b9,m4,e F L,l Q G,l R J,f3,d O Q,u2,d O S,f0,j3,h2,g J J,f2,y5,l R A,l R S,c5,a A T,d2,l R T,d0,a T D,a T T,b B S,g G F,e9,a S E,e G S,o7,g B G,a L L,e L F,w5,l S A,a O S,d B G,f S R,l S B,l S D,f A T,i R D,d S L,l K A,e T F,w4,n3,e5]), ([Q9,J3,B7,D5,V1,J9],[a1,f T R,f T K,l G F,f3]),
  ([J3,B9,D5,F9,B7,A2,J9],[a0,a3,a1,a5,a2,e6,d2,d0,e9,l S F,c Q E,e5,a F Q,n3,e J K,e S R,e T D,d E S,l G F]), ([B9,A2,D5,F9,B7,B3,M8],[a0,a3,a7,a1,a5,a2,a6,c9,b5,d2,b9,c8,e I S,d0,d7,f S E,d R T,l S G,d R Q,e D D,g D D,f0]),
  ([Q3,I1,P D F K,A2,X3,A9,N K Q S,K3,Y9,M6],[a5,j K M,l B F,i B F,j E I,e I Q]), ([E1,A2,J5,P D L M,D5,A9,K3,R3,B7],[a4,a0,a3,a7,a1,a5,a2,a6,f R Q,b O I,h3,c B A,d3,b5,d2,i1,z8,g E D,b9,c E F,b S O,g D D,d0,c A M,l S I,f0,a R Q,l5,h2,e D D,g A Q,l G F,c L G,b Q O,e T D,g E B,f Q I,i7,c L Q,l S J,o2,l J T,l L I,j E A,i D I,e I Q]),
  ([I1,G8,P D F K,A2,A9,K3,M6,F9,M7,D5],[a4,a0,a3,a1,a5,a2,a6,b Q O,w8,b5,d2,z8,g E B,g E D,i R J,g D I,d0,e I K,f R S,h S B,l S J,d M S,o2,l L I]), ([Y7,G8,A8,P G K Q,F9,K5],[h R R,h S I,d J F]),
  ([A2,N D F L,A9,D5,J5,B7],[a4,a0,a3,a7,a1,a5,a2,a6,a8,b8,b O I,h3,b1,c A S,c B A,c9,d3,e6,d2,i1,z8,g E D,e0,b S O,g I S,i0,g J B,c8,d0,b A A,c A M,c E F,c E T,e9,a R Q,e G L,l5,d R I,l S I,e B L,q7,g A Q,a G A,h2,c L I,c L F,c L G,c M G,b7,l S K,c T A,f3,a T L,e S R,f R A,i7,z6,c L Q,l S L,d S D,l G E,l S M,o2,e I K,e I M,i R G,i R I,j D M,d M E,l I K]), ([U0,Q0,O4,V9,G8,M8],[a4,a5,a2,d R Q,d R T,w8,l L I,i R G,f G E]),
  ([Q0,V9,K9,D1,F9,A7,L9,G8,M8],[a4,a3,a1,a2,a8,w8,i1,d R I,e S R,g D I,i J J,l S Q,f I G,f S E,c J L,l1,a D M,e K Q,e K S,i E G,j K A,j K B,j O B,d D I,l I K]), ([V9,O1,J5,I6,A7,B7,L2,D1,G8,E9,A9,I9],[a4,a0,a3,a7,a1,a2,a6,g I J,i4,w8,b1,c2,c T Q,c A S,c9,d3,c E F,f J R,i0,b S O,g I M,c8,i J J,c E T,d7,e B L,l S R,o2,l E L,f I A,j R T,l B F,w2,o8,f S R,j K D,l1,e K Q]),
  ([Q3,L9,D0,N K Q S,M6,B7],[a4,a0,l B M,b1,f S M,l G E]), ([G8,A7,B7,D5,J5,E9,A9,B9,F7],[a4,a0,a3,a7,a1,a5,a2,a6,w8,b O I,c9,b5,f E D,g E D,b S O,c8,c S M,f K J,g D I,i J J,c G R,d9,u1,d7,l2,l S S,a L D,c T O,d0,f S E,f S R,d D D,d R Q,o8,l S T,o2,l L I,e M T,g E B,h F Q,d S D])
]
private def rsA5 : List (List Lit × List Cid) := [
  ([Q0,A7,D5,J5,O1,E1,N Q R T],[a0,a3,a7,a1,a2,a6,c B A,d3,b9,g D D,f0,e D D,l J T,l K F,l L I,b Q T,l A F,b R D,f I D]), ([Q8,Y9,Q3,O1,A9,E1,J3,D5,D1,A0],[a0,a3,a1,a2,q8,l1,c K R,z8,e L F,l G F,b A A,x7,e T D,j1,e L S,i G M,t6,e K T,e L A,u9,j M D,j O Q,i E J,l B F,c J O]),
  ([N D F L,D5,A9,J5,A0,F7],[a0,a3,a7,a1,a5,a2,a6,q8,c B A,c9,d3,b5,f E D,g E D,b9,l S O,c8,a M F,c A M,h K F,c F T,a M E,l5,c5,c G J,l T A,g D D,f0,e D D,l G F,b Q O,f K R,g E B,f I A,c G R,d9,u1,d7,l2,l T B,o2,l T D,f S R,l S T,o8]), ([Q3,E7,J5,F7,A9,D5,B7],[a4,a0,a3,a7,a1,a5,a2,a6,b1,c9,d3,b5,z8,f E D,g E D,b9,l G E,c8,a M F,c S M,e T D,f K R,i R J,a K Q,l E L,g L T,g T M,d0,f8,f R S,h K D,j R T,n8,h6,q9,f1,e I K,i7,h S K,z6,c L Q,l B F,l B M,j E I,i B L,e I Q]),
  ([E1,A8,J5,O1,Q0,D5,B7],[a0,a3,a7,a1,a2,a6,c B A,b5,b9,g D D,f0,e D D,l G F,l J T,l K F,g E B,b Q T,l L I,b R D,l A F,f Q K]), ([I1,A2,E7,J5,Q0,O4,D5],[a7,a5,a2,g E B,i R J,l L I,e I K,d O B,h S D]),
  ([M6,Q0,K9,M8,B7,E7,J5,D5,M9,F7],[a0,a3,a7,a1,a5,a2,a8,b O I,b K K,c9,d3,b5,f E D,d R I,b S O,c8,a M F,a K Q,a M E,d0,a Q F,f S R,a Q A,l T G,f3,c1,e S R,f K J,f R A,g D I,d9,f1,i7,l T I,z6,d S D,l S M,e I K,e I M,i R G,i R I,j D M,d M E,l I K]), ([D5,F7,J5,A9,A0],[a4,a0,a3,a7,a5,a2,a6,q8,l T E,b O I,h3,b1,c A S,f E D,l T F,b S O,g I S,i0,g J B,a M F,d K S,o2,c E F,c E T,a K Q,a M E,q9,e B L,d0,a Q F,l T J,d J T,f S R,h K D,d S I,f8,e R O,g L T,e S R,e T D,d L T,l G F]),
  ([Q8,J2,F7,M7,Y2],[a3,a5,a2,y4,d0,d F K,f E E,v7,d2,h K F,j2,c5,e L G,u1]), ([F7,J5,A9,A0],[a3,a7,a1,a5,a2,a6,q8,l T K,d I B,u3,j R E,d I O,c Q S,l2,w3,n8,j R B,e E K,f R M,l E G,f E E,a M D,h K D,c T I,f8,h2,f M E,q6,l T L,w5,g A T,d B G,g L G,g T M,e L G]),
  ([Q3,D1,A0,E7,B9,D5,S5,B7],[a4,a0,b1,h A K,l G E,e L S,h I R,g T S,e O B,j A S]), ([I6,U8,B7,P D F K,O4,J3,A0,E7,S5,B4,L1],[a0,a3,a7,a1,e E K,e F M,f8,h2,c T R,c A S,m9,g M E,j R B,e R T,l T O,d O E,l L I,e M T,f B I,h F M,d O A]),
  ([L6,U0,O4,M8,A8,F9,K5,B7,J3],[a4,a0,a6,d S D,l G F,b1,l S M,l G E,l S Q,o2]), ([N G L M,P D F K,O4,S5,M8,F9,B7,A0,E7,B4,L1,I4],[a4,a0,a3,a7,a1,a5,a6,d S L,e E K,b8,h3,b1,b K K,l2,n8,d S I,u3,e0,w6,j Q T,d I O,i R K,a Q S,j R B,l T Q,h K O,l T R,f E Q,f R L,i D A,z7,l L I,f G G,d S S,j A S]),
  ([V9,G5,G6,F5,Q3,U8,A9],[a4,a0,a5,b1,e I K,f G F,f1,j A E,j5]), ([F1,I1,A0,N K Q S,Q3,U7,R3],[a0,a1,a5,c G E,c L Q,c9,j A J,l B M,c8,e I O,z6,i B L])
]
private def rsA6 : List (List Lit × List Cid) := [
  ([I1,F5,A0,J5,O1,A9,D0],[a0,a3,a7,a1,a5,a2,a6,a8,l T M,h2,c9,f6,d3,b5,j R E,b9,v0,a S S,b Q Q,e T D,g E B,g E D,i R J,g E F,i K F,b Q O,f E Q,f Q I,j R T,h6,e D D,l L I,o2,l T T,h S K,m A A,v9,i7,f I T,f1,t5]), ([Y7,F5,J0,G5,I2,A8,P G K Q,F9,G8],[a0,a1,h S A,l S M,c9,d3,f1,c8,i7,z6]),
  ([E7,D0,A0,A9,J5],[a4,a0,a3,a7,a1,a5,a2,a6,q8,l T M,b8,h3,b1,c2,f9,c A S,c9,e6,b5,i1,u3,e0,g I S,b S O,g J B,a S S,e9,a R Q,d I O,e T K,f L E,g E F,i K F,c E F,c E T,q7,g A Q,e E K,m4,a Q I,m0,j R B,l T S,f S R,a Q A,d9,m A B,b T A,d S D,l G E,y8,d J T,d K S,o2,i R F,b G A,l T G,m A D,e I K,f G E,f1,l L I,f Q Q,e B D]), ([L6,V9,B3,O4,U0,B7,M8],[a4,a0,a3,a7,a1,a2,a6,b1,b9,l G E,o2,l S Q,g D D,l G F,f0,e D D]),
  ([V9,D0,J5,A7,I6,O4,S5,B4,B7,E9,A9,I9],[a4,a0,a3,a7,a1,a5,a6,a F M,x8,c E I,e E K,e F B,e F T,b8,b1,f8,c T Q,c T R,c B A,c9,d A B,e6,f G F,c E F,l T M,e0,j R B,c8,a R O,a S R,f J E,l S I,d7,b3,f S E,c G K,m A F,f K A,f S M,f T R,j S B,e5,e D D,m9,l L I,e L S,o2,i T Q,j A E,o8,n5,f S R,l2]), ([I1,A7,A0,J5,D0,I6,N K Q S,B7,O4,S5,B4],[a4,a0,a3,a7,a1,a2,a6,c A L,e A E,b1,f8,c T Q,c9,d A B,d3,l5,g E B,c8,a R O,b Q O,d7,f T R,f I A,f S M,e5,j R T,m9,e D D,e L S,l L I,o2,l B M,o8,f S R,l2,n5,h A L,j A S,h I R,e O B]),
  ([D0,J5,A0,A9],[a4,a0,a3,a7,a1,a5,a2,a6,q8,l T M,m A E,b8,d K J,h3,b1,c2,c9,e6,b5,u3,e0,g I S,b S O,c8,e9,d I O,f E I,f L E,g E F,i K F,c E F,q7,e E K,a Q G,j R B,g E D,l S O,c F T,c G J,d9,g S T,f8,d7,f2,f S E,c5,d R T,m A G,m A I,c T O,d S D,l G E,d E O,o2,h S M,e D D,l G F,l L I,l S F,d D D,e5,h F Q,m9,e M T]), ([J5,A9,A0],[a4,a0,a3,a7,a1,a5,a6,q8,l T M,m A J,b8,b1,c A S,c9,c J L,d0,d F L,e0,g J B,b A M,e T K,g E F,i J L,c E T,h8,a D L,e E K,f D O,m4,f F D,c K O,j R B,a K R,j K G,a S J,l G E,j K I,d Q M]),
  ([Q9,I0,A6,F8,K9],[a0,a3,a1,a2,f T O,j K F,e6,i J K,e9,e Q R,d0]), ([A5,L8,A3,X4,S1,B4,L1,F8,P J Q R,M9,F4],[a0,a3,a1,f1,c5,c9,b5,f G S,c8,d9,f8,d7,m9,j G K,e M J,d D I,h B Q]),
  ([L6,A3,B7],[a4,a0,a3,a1,a5,a2,a6,a8,b T K,d I F,d S D,e B Q,b8,b1,c2,c9,d3,b9,b T M,u2,a T T,b K S,i0,l G E,b L G,c8,b K F,b L K,c1,v6,b L M,b L O,d8,d K S,o2,j R J,l E A,a E L,b G B,b B D,b S F,e T T,f L O,g F A,i R O,c E T,f F M,b S E,l J A,e B L,g M R,h L O,h L S,x0,m A L,e5,m A M,e I K,n3,i7,h2,z6,h L L,h S J,d J K]), ([N F G K,Y7,A3,K5,Q0,R7,L3,A9,A2,N D E O,D2,I1,N K Q S],[a4,a0,a3,a1,a5,a2,a6,a8,d J M,b1,e G I,b9,h Q D,h Q I,i B L,i0,e I Q,j E K,j E L,d R F,e D G,e B K,h K S,f0,h S J,j E E,g D I,d J K,l I F]),
  ([G2,F8,G6,O5,N K Q S,A8,A9,B7,U0],[a4,a0,a3,a1,a2,a6,a8,b0,e F B,d R S,e A E,b8,d3,a M B,b M K,a T L,m A O,e A O,a O M,b M J,g F B,f R D,d I T,j R K,t0,g D Q,d M E,c A I,t7,g E J,j R M,h K D,d J T]), ([E6,N K Q S,L3],[a4,a3,a1,a6,d T R,b9,b T Q,f0,e D G]),
  ([B3,M1,D6,U0,A8,D3,A6,D2,I7,A9],[a0,a2,g G I,l L S,h M R,g D M,h K O,j T R,d K D]), ([D5,A2,A9,B7,O5,L3,K5,A8],[a4,a0,a3,a7,a1,a5,a2,a6,e F M,d T L,b5,z8,g E D,u3,d E O,b9,o2,m A O,b A A,b T B,m A S,g E B,i Q D,i Q L,i R J,e G L,g D I,c F M,e I B,e I G,e I K,h O J,m A Q,h L L,h O K,j R O,m A R,y8,b D F,b Q M,d S B,a T Q,m A T,d R M,d S F,g D E,h L M,d6,d K D,g F F,j T F])
]
private def rsA7 : List (List Lit × List Cid) := [
  ([K7,U0,A8,D3,D6,A2,J7,A0,A9],[a0,a7,a1,a5,a2,a6,d R M,d S F,b5,u3,g D E,g D G,i G K,d6,l K R,e G T,g F F,h L M,d K D,j T F,j T R,h O J,i Q K,e I G]), ([U1,F3,D3,A2,J2,A9,O5,W0],[a4,a0,a5,a2,d J T,d K D,c2,h M Q,l J K,e I E,j B R]),
  ([U0,A6,A8,D3,A2,A9,O5,F1,I7,A0],[a4,a0,a5,a2,a6,c D A,q8,c2,c1,j6,h4,f5,y8,l7,m B B,g G I,l L S,g D M,j T R,c L R,m B D,z7,h K O,i Q I,h M R,e I B]), ([R2,O1,D6,A8,A2,G6],[a4,a0,a5,h L M,z7,c2,e I B,i Q I]),
  ([I3,U1,D6,A9,Q0,L8,A6,D0,A2],[a4,a0,a1,a5,a2,a6,b O F,c2,b5,e G T,e I B,e I E,j6,i0,i G F,i Q B,j B S,j D A,e B L,l J R,b S K,d K D,j T F]), ([A4,M8,I0,D3,L8,K5,D6,N M O S],[a4,a0,a1,a2,a6,c D T,b1,c2,i1,i0,u4,b L J,h O L,e B F,e R K,i Q J]),
  ([G7,K4,A2,S6,A9,K5,R5,D3],[a4,a0,a7,a5,a2,a6,f9,e F L,c1,m4,g D E,o9,l I A,i B K,j E D,e I Q]), ([Q4,D3,A9,A0,A2,A8,O5,F1],[a4,a0,a7,a1,a5,a2,a6,a8,q8,m A K,d T T,b1,c2,c9,a A T,a E R,c1,o2,i0,b S S,c8,a A S,a K G,f5,e B K,h4,z6,l7,m B E,y8,m B A,b J T,d Q E,m B F,m B G,h L L,d J I,h M O,g G I,j7,g E S,m B J,c D T,m B I,u4,w1,f R I,j T D,l K R,d K D]),
  ([M6,F8,A0,F1,D3,G6,A9,L5],[a1,a2,a6,a8,q8,b O T,j R F,c1,b T E,h4,t7,y8,g G D,l L S,h M F,g D M,c L R,l G D,j T D,w1]), ([D3,A2,A8,O5,A0,F1,A9],[a4,a0,a3,a1,a5,a2,a6,q8,m A K,m B K,b8,b O E,c9,c1,e G I,b M K,e A O,c8,f5,h8,b M J,z6,l7,e G R,d I T,m B A,c T L,m5,m B L,t0,d J T,h K D,z7,g E J,b B O,d S O,g G D]),
  ([E6,E2,L2,B7,E5,A9,L3],[a4,a3,a7,a1,a5,a2,a6,m A S,w8,f2,b J E,g E D,f0,m5,h6,m1,t0,g J G,t7,g E J,x9,q9,f E E]), ([B5,G2,D9,A9,E2,E5,A3,B7,L2,I4],[a4,a0,a5,a6,a8,g E J,i K Q,c2,b J E,t0,f F M,b S O,j R K,x1,g F B,e D G]),
  ([S7,V6,A9,N F J L,E2,I4,D6],[a4,a0,a3,a5,a6,i Q F,c2,b9,d M O,i Q I,l J K,h K K,f E O]), ([K2,I7,A9,I4,U2,D6,V6],[a4,a0,a1,a5,a M M,f9,d T L,c9,f E L,f F S,b T A,l I I,l I L,f E Q,d Q S,i S A]),
  ([B3,U2,E2,E5,I7,A9],[a5,g G I,l L S,h M M,f F S]), ([E2,E5,A9,N I L S,N F J L,B7,L2,L3],[a4,a0,a3,a7,a5,a2,a6,e F M,m B O,c2,f2,d I M,u3,c1,q5,g D I,f5,h K F,m B Q,h4,y9,t7,y8,m B R,m B S,m B T,j5,m1,i J F,i Q O,h L Q,a O B,f F J,f G A,d6])
]
private def rsA8 : List (List Lit × List Cid) := [
  ([I3,D3,D6,A0,F4,A9,G1,I9],[a4,a0,a7,a1,a5,a2,a6,a8,a O B,a M G,b1,c2,c9,f6,e G T,f F J,f F L,i0,c5,e F L,u4,l K R,v9,f G A,b L J,f K I,d Q Q,f I L,i Q K,i Q M,c J F,e B F,u1,e S G,d E B,j T D]), ([S7,N B E K,F4,M1,J0,F7,D6,D9,A0,D2],[a2,a8,c T M,h T I,a I O,w1,b2,j T D,g L R,d E B,c5,u1]),
  ([A5,A4,D3,A0,D6,E1,D0,X5,M1,F7,M9,F4],[a0,a3,a1,a2,f1,c5,c9,e6,b5,f K I,c8,e9,d9,g T M,u1,f T I,f8,d7,d B L,d E B,e5,f S D,j I T,j T R,x2,i Q K,f A S]), ([D7,M1,O5,A0,A9,L1,D6,D0,D3,F7,M9,F4,J7],[a4,a0,a3,a7,a1,a2,a8,q8,c2,e F L,d3,y3,u4,c E T,g F F,b O K,e S Q,m D E,g D R,n3,i7,h2,m B K]),
  ([A2,J0,O5,A0,A9,D3,L1],[a0,a3,a1,n3,d3,h2,i7,m B M]), ([B1,F7,Q4,M9,F4,O5,A0,A9,L1,D0,K7,D9],[a4,a0,a7,a1,a2,a6,a8,d T T,b1,m1,c9,b5,d B R,j7,j6,i0,c8,f0,e T R,f L L,g E R,b A T,g D E,m D G,c G R,e B L,d R M,f1,c5,e M G,d9,h B Q,d7,d D F,f S K]),
  ([F7,M9,O5,A0,L1,D6,D0,A9,F4,Q4,K7,D9],[a4,a0,a7,a1,a2,a6,m D I,d T T,c2,m1,d B R,j6,u4,f0,g D G,m D F,l K R]), ([E1,A7,O1,D6,G1,A0,I4,J7,A9,D3],[a0,a7,a1,a2,c9,d3,g D E,g D G,e F L,l K R,g F F,d Q Q,i Q M,f M J,a J D,h E S,h B R,j T F,d E B]),
  ([A5,S1,D0,L1,D9,K7,D6,A0,I4,A9,M9,F4],[a4,a0,a3,a7,a1,a2,a6,a8,f1,c5,e A B,b1,c2,d S F,m1,e F I,e F K,c9,b5,d B R,j7,j6,i0,g D Q,c F D,c8,f0,b A T,g E S,m D K,d R M,u4,c D T,f L L,e B L,d9,f8,d7,m9,f S K,e M G,d D F,h B Q]), ([K7,D6,A9,N F J L,O5,A0,L1,D0,I9,B0],[a4,a0,a3,a7,a1,a2,a6,a8,d M L,q8,m A K,c2,m1,e F J,b M K,d E O,b9,d K S,o2,j7,l E A,h K S,f0,d I R,b B A,b O K,m D A,b A T,g D Q,g D T,m D B,h L Q,m D J,m D L,m D G,e S Q,e T R,u4]),
  ([A4,P A B J,D3,A7,M1,U2,A0,D6,S2,J3,J7],[a0,o3,g F F,f A Q,j T F,g O J,d E B,h A L]), ([M1,N G K O,A7,I7,W6,D9,A0,P F G O,D3,D6,S2,J3,J7,P A F J,F3,L1,B9,D1,I4],[a4,a0,a3,a2,b8,g D M,e A S,i Q F,e M O,h B M,h E G,h E I,c G S,a B L,m D O,d E G,j I Q,w1,d R T,l G D,h B Q,d D F]),
  ([B9,A7,D0,F3,V6,A9,I7,W6,D9,A0,D3,J3,J7,P A F J,L1,I4,B4],[a4,a0,a3,a1,a6,a8,q8,c D Q,b A T,b1,c2,c9,e6,b5,b9,g F B,b J S,g J B,j Q S,a S S,a T B,d9,j R J,g D A,f8,d7,y8,d A J,m9,i G G,m D Q,g B S,g F M,l J K,d A F,e L R,i G I,n5,y0]), ([I4,I7,A9,D3,W1,D0,F3,V6,W6,D9,A0,J3,P A F J,L1,F4,O5,X6],[a4,a0,a1,a6,c D A,b8,f6,d K S,q2,b A Q,g R F,h F J,m D G,c5,v9,m D R,f1,t5,f I R,h F E,l J M,d O T]),
  ([F8,E0,F7,A7,D9,A0,D3,K6,I7,A9],[a4,a0,a2,a8,l G D,l J M,b1,w1,f K M,g J B,j T B,u1,y0]), ([G7,B9,F3,D0,W6,A7,F7,W1,D9,A0,D3,I7,A9],[a4,a0,a1,a2,a6,b1,f9,c9,b5,g D M,m4,g J B,c8,o9,m D T,d O T,f K Q,i Q B,c G R,d9,u1,e M O,d7,y0,f S K,j T Q,d D F,h B Q])
]
private def rsA9 : List (List Lit × List Cid) := [
  ([E8,I7,A9,W1,D3],[a1,a2,f K M,h F I,l J M,d O T]), ([A6,F3,D0,A0,W6,F7,W1,D9,D3,I7,A9,M9,F4,O5,L1,X6],[a0,a1,a2,a6,q8,m E B,c D A,b5,j6,g R E,h4,i G F,m D G,y8,f1,c5,d9,u1,m E A,y0,g F F,i G I,j T F,d A F]),
  ([I7,D0,O5,A0,A9,L1,P A F J,G6,N F J L],[a0,a3,a1,a2,a6,a8,c D A,q8,m A J,d M L,b5,a M B,b M K,d K S,l E A,h4,h1,d I R,y8,m D A,m D M,c D R,f D A,f O T,g G I,g I Q,g J G,l L S,n9,c T A,f3,g D M,m D S,m E B,q9,m E D,d O T,g G D,l G D,l J M,w1,e T A,j T D,m D G,f1,c5,d9,u1,d A F,y0,i G D]), ([F7,A7,A3,I1,D0,A9,B5,G2,B4,O5,A5,I9],[a0,a1,a2,a6,a8,c G R,u1,c9,b5,d K S,d D S,c8,q9,j R F,j R M,j R R,f1,z8,g E D,d9,b B D,d7,e M J,f S M,h B Q,d D K]),
  ([A5,G2,D0,B4,L1,A9,A3,B7,B5,O5,I9,F4],[a4,a0,a3,a1,a2,a6,m A O,c5,b8,c9,f6,b5,b M K,d K S,m E F,e A O,c8,v9,b M J,g E J,i K Q,d D A,t0,m5,j R Q,f I T,g E D,t5,f1,d9,f8,d7,m9,f S M,e M J,d D K,h B Q]), ([D3,B4,O5,A0,A9,L1,D0,B5,I9,F4],[a4,a0,a1,a2,a6,q8,m A K,b1,b M K,e F M,b M J,g D I,m A O,d D A,m E G,m D G,e S S,e T D,l F K,m5,t0]),
  ([B4,G6,O5,R8,A9,A0],[a0,a3,a7,a1,a2,a6,q8,m A K,b G G,c K O,c Q E,e5,d L O,a M B,b M K,d K S,o2,d M L,g9,b M J,l1,d I T,m E E,m D A,t7,m E I,d L T,j F K,m A S,e D D,g E D,g F S,j G D,m5,j R F,b B M,d B K,t0,d J T,g E J,z7,g T M,h2]), ([G6,O5,R8,A9,A0],[a0,a3,a7,a1,a2,a6,q8,m A K,m E J,b G G,c K O,e5,x3,a M B,b M K,o2,e F M,d M L,l8,b M J,m A O,d0,d I T,f K R,m E E,m5,t7,t0,j R F,x9,l F K,d J T,f L B,f K K,d L T,j F J,l K F,d S I]),
  ([B5,E8,Q0,B0,L2],[a4,a0,a3,a7,a1,a2,a6,x9,b1,b9,f L B,l F K,f K K,f3,f0,l K F,e D D]), ([E6,I7,A9],[a4,a3,a7,a1,a6,w8,b9,g J G,f0,m1]),
  ([E8,F0,A9,Q0,L2,B7,E5,I1],[a4,a0,a1,a5,a2,a6,a8,c2,a E S,f K R,b J E,m5,j R A,t0,y8,m E L,t7,m E M,a R J,f I L,m E B,u4,f O T,f J K,j7]), ([D3,O5,N F J L,A9,A0,L1,D0,K2],[a0,a3,a1,a5,a2,a6,d M L,q8,m A K,f6,a M A,c1,q5,b M K,o2,e F M,f5,b M J,f R K,m A O,l7,f E O,d I T,m D A,m E O,c5,m E G,v9,h4,h1,t7,y8,l J M,m D M,d O T,f O T,h F E]),
  ([O5,R8,A0,A9],[a0,a3,a7,a1,a5,a2,a6,q8,m A K,e2,b G G,c Q E,e5,b M K,d K S,o2,e F M,a F E,a M A,d M L,b M J,m A O,a G K,d I T,f E Q,m E O,g9,l1,m E Q,d L T,j F K,m A S,m E M,e D D,f O D,t7,l K F,m5,i K G,f F A,t0,a I Q,i O Q,c O Q]), ([N B D J,G6,R4,I9,F7,M0,P B F J],[a0,a3,a7,a1,a F Q,f6,h2,v9,h K D,c L Q,n8,h L A]),
  ([F1,I9,F7,R4,G6,L1,J0,M0],[a3,a7,a6,c L Q,b9,h L A,h K F,n8,c5,h K D,n3,h2]), ([L2,B0,B4,E6,R8,R4,S8,B5,M0],[a0,a3,a7,a1,a5,a2,a6,c Q F,d B D,g E J,x9,d3,b5,b9,g9,c G R,b A E,e T I,f E E,f0,l1,a A S,b A D,h6,e R G,q9,m E T,i7,u1,f1,l2,d9,i E L,o8])
]
private def rsA10 : List (List Lit × List Cid) := [
  ([I6,A7,B4,S9,B0,I4,S8,L0,E6,R8,M0],[a4,a0,a3,a7,a6,d B D,o8,b G G,b8,f8,j F J,d M J,b L A,m9,l2,e A T,n5,m6,i O J,i O O,l A B,h E D,d E F]), ([A7,B0,S8,S9,U3,B4,L0,E6,R8,M0,K0,J0],[a0,a3,a7,a1,a6,c O I,b G G,f6,d3,b5,b9,m F B,d M J,v9,i7,f0,d9,h D O,h6,f1,g2,h O B,t5,d K G,e S E,j S Q]),
  ([E2,B0,G0,S9,I4,S8,R4],[a4,a0,a3,a7,a5,a6,b8,h3,f2,h6,b L A,e0,b B M,e A T,f E I,j5,f F A,i O J,i O O,l D L,h M D,d I R]), ([K2,B0,S9,A8,I9,S8,A2],[a4,a0,a1,a5,a2,a6,b1,e G M,e G Q,t7,j B G,f B J,i O Q,j S Q,g M I,d K G,h M G]),
  ([B0,R4,S9,S8,M0,B4,E6,R8,K0,Q5],[a0,a3,a7,a1,a5,a6,d S O,d B D,b G G,d L O,b9,m F A,d M J,b B M,f0,c O I,f E I,g Q L,m F E,m F D,c5,c L Q,n3,h2,m F F,z7,h L A,n8]), ([A2,E2,G0,A9,J8,I4,K2,Q5],[a4,a0,a3,a7,a5,b8,e G Q,g O Q,e0,j B L,j B J,h Q B,l E E,i8]),
  ([F1,N J L Q,P G O Q,K0,G0,A9,J8,I4,K2,Q5,Y0],[a4,a0,a3,a7,a1,c L J,b8,c K D,b5,m F I,e0,v1,g J L,h R F,h D O]), ([I4,R9,F5,K0,P G O Q,G0,A9,J8,K2,Q5,Y0,N E K R,D6],[a4,a0,a7,a1,i O L,b8,f6,d3,m F J,e0,v9,g Q L,h D O,i7,h R E,t1]),
  ([P D E J,B4],[a5,a E T,a F A]), ([G0,M0,R8,B7,F0,L5,B4,A5,F7],[a0,a3,a7,a1,m F L,x3,d I J,h6,c K R,b5,h K F,q9,c5,f1,u1,d9,c J B,l2,y0,t8,o8,a D I,m5,j F J,t0,e S A,l F K]),
  ([A5,F7,A9,F0,R8,B4,A0],[a0,a3,a1,a5,a6,a8,m F L,q8,m E R,x3,g3,c K R,g T L,b9,l G E,a M E,h K F,c G J,c5,f I T,u1,d M I,j R A,c A O,y8,f J D,l A O,c J B,m F M,a D I,f0,b Q F,e S A,e S B,l G A,l J K,b S I,d E B,j T D]), ([M1,F7,B4,N F L Q,W0],[a3,m F L,d B L,d K D,g T M,h K D,h2]),
  ([F7,K2,B4,R8,A9,A0],[a0,a3,a1,a5,a2,a6,c O J,q8,m E R,c Q E,x3,f6,a M A,b9,g9,l G E,n6,m F O,e G M,e G Q,i O I,d M I,j R A,c A O,y8,j B I,j K L,l A O,c M O,c O A,i O E,i O G,m F Q,l E T,b A I,b A J]), ([A2,K2,A9,B4,R8,A0],[a0,a3,a7,a1,a5,a2,a6,a8,q8,m A K,m E R,m F R,b G G,x3,c9,d3,l7,e G M,e G O,g K R,b9,e F M,d M J,l G E,a S S,i S O,b A M,i O I,i S K,b R G,d M K,f5,i O M,j7,g J B,d L T,d M A,f0,d R F,e O Q,f B Q,l K G,g Q L,m F I,m F G,i7,t0,c L J,m5]),
  ([V2,P A B K,A3,E9,P E F O,R9,Y4,K2,I4,A9],[a4,a0,a7,a5,g E O,b8,c2,h R E,e0,l J K,h D O,f E O,e O R,i J B]), ([F2,F4,Q3,A0,K2,I4,A5,B4,A9],[a4,a0,a3,a7,a1,a5,a2,a6,c5,m F L,q8,m A K,b1,e F I,c9,f6,d3,b5,a F E,a M A,d B R,d O G,t0,e F M,l G E,v9,n6,z9,a F D,f I T,j R A,m5,j R G,y8,a Q M,c I S,c M R,t8,t9,a R D,g J Q,v7,d9,v2,a B J,t1,a L A,m F T,d L B,d Q Q,i O L,i Q F,a M R,m6,a O E,f K F,l G A,e L O,i E M,i J B,e D G,l K G])
]
private def rsA11 : List (List Lit × List Cid) := [
  ([F4,K2,B4,R8,A9,A0],[a0,a7,a1,a5,a2,a6,a8,q8,m A K,m E R,m F R,m F S,b G G,x3,c9,f6,a M A,d B R,c5,m G A,d M J,l G E,a S S,v9,f I T,d M I,c A O,f F B,i S K,i S O,b R G,d M K,j7,g J B,l F K,f E L,f I O,d L T,d M A,f0,f B L,f O K,e D G,m F G,l K G]), ([E6,N K R T,L3,A9],[a4,a3,a1,a6,d T O,b9,l K G,f0,e D G]),
  ([P J L Q,K2,A0,Q3,A9,I4,D6],[a4,a0,a5,m A K,i O L,i Q F,b1,a F E,b R O,f F A,a F D,b A M,m G D,f5,a J A,f E L,f M I,l G A]), ([K2,B4,A0,A9,R8],[a4,a0,a3,a7,a5,a6,a8,m F L,q8,m E R,m F R,m G B,b G G,d E I,x3,g3,d O M,a F E,b9,d M J,a L R,l G E,g T A,b A M,a L G,f E Q,i K E,y8,m G E,b O G,b R K,d M O,d M G,d R F,l J K,l K B,f K B,f E O,f5,i E Q,d M A,m E M,f B Q,f O O,m F E,d T E,t0,m F J,h S T]),
  ([E6,B4,R8,B7,G6,A9,L3],[a0,a3,a7,a1,a2,a6,d M A,m E M,m A S,m G D,d L O,b5,b9,t7,g E D,f0,j R F,h6,e D G,f B Q,f O O,g G A,b B M,m F G,j5,t0,j G A,m5,g6,t8,d9]), ([G5,W7,D3,P B F G,D1,A0,B5,Q3,A9,G6,E3],[a4,a0,a1,a5,a2,q8,m A K,j5,b1,c2,t5,c9,b5,a A S,e F M,f A E,i K R,j A E,j A S,g F M,a E B,e M J,e R L,e R M,d Q Q,g K M,h B S,h S A,i2,y8,g T I,i D E]),
  ([F2,D3,G6,A9,A0,Q3,B4],[a4,a0,a3,a1,a2,a6,a8,q8,m A K,b1,c2,f6,d3,b5,c1,b9,h1,d O G,t0,e F M,n6,f5,g D I,l F R,g F B,j R J,j R K,j R M,b E K,c K D,c O R,t8,c O A,h0,g J R,d9,g6,m G I,d L B,g B S,g F M,l J K,h K K,e L R,e T A,c L J,i7,n5,t1,h Q R]), ([Y0,N G J R,V2,A9,D3,S8,B0,B4,Q6,F4],[a4,a0,a3,a7,a1,a2,c I S,d B S,d B T,b1,c2,b E K,t8,c K R,f6,b5,b M D,l J K,h0,a D I,n6,d9,l F K,e S B,c M R,g6,g D M,t5,l L A,h6,g B J]),
  ([A7,P L M R,V6,P K M T,L0,B4,L1,M0,P J R T,M9,J0],[a4,a0,a3,a7,a1,m F L,f9,d3,b5,l8,g7,i7,d0,f1,d9,f8,o8,m9,f S S,e L O,l2,n5]), ([B5,P J R T,L1,B4,G6,V2,A9,D3,N I O Q,B0,Y3],[a4,a0,a3,a7,a5,a2,a6,a8,c O L,b1,c2,b9,j R M,f5,g F J,g J B,l F K,l J K,h K K,d L F,e S S,g D M,j D T,b6,l L A,j5,m G L,c5,c L Q,e I Q,n3,i B M,h2,n8,z7]),
  ([V2,S8,D0,A0,D3,A9,L1,B4,G6,Q3],[a4,a0,a3,a7,a1,a2,a6,a8,c D K,q8,m G J,b1,c2,d T L,l K R,c K R,b5,c1,b9,e7,c D I,g F M,l J K,b T B,g D G,g I I,h5,h K J,h K K,b Q K,e T A,g E D,l F M,b R D,t6,v3,f S B,m G K,m5,m G M,o0,c D D,d M K,c F D,g E L,g E S,j7,l L S,g D M,l G A,w1,j T D,c J Q,w5,g B R,g B B,d J R,c Q M,g T R,g L S,c G S]), ([I6,L0,M1,F4,V6,P K M T,D0,D6,L1,J0,B4,M0],[a3,o8,f8,h2,f T E,m9,n3,d E B,e L R,c5,n5]),
  ([S8,G6,B4,D0,L1,D3,Q3,A0,A9],[a4,a0,a3,a1,a5,a2,a6,a8,q8,m A J,m G J,m G O,b1,d3,b5,c1,b9,e F M,c B R,f5,g D I,c B M,g F J,l F K,l F R,c B L,h K K,b Q D,c A E,e S S,g F B,j E B,j R J,j R M,d L B,m G Q,j5,d9,z7,f1,d K D,e I Q,i7,i B Q,c L Q]), ([A8,J8,A9,D6,M0,U2,J0,M1,M9,G6,L0,B4],[a0,a1,a5,z7,d3,b5,d K D,d9,f1,e I B,i7,c L Q,n7,i B Q,j E K,e I Q]),
  ([B4,R8,A0,A9],[a0,a3,a2,a6,a8,q8,m A K,m E R,m G F,c Q E,e5,x3,g3,b9,e F M,m G G,g9,c1,g D I,m G J,l1,f5,l F R,m G R,g F B,c T G,l K B,j R J,c B R,d L B,y8,g F J,j R M,l F K,j5,h K K,b D B,e S S,m G S,f8,h2,o8,m9,n3,f T E,e L O,c5,d E B,n5]), ([M1,B0,R8,D6,E8,L3,A9,I6,N G L S,Q3],[a0,a3,a5,a2,b K O,c B R,b G G,x3,d A M,d M O,f O I,l F K,f L J,f K K,m G D,f L B,j I L,j I M,x9,d G G,b F Q,h A T,i F F,d0])
]
private def rsA12 : List (List Lit × List Cid) := [
  ([I6,E8,R8,A9,L3,Q3,B7],[a0,a3,a7,a1,a5,a2,a6,e F M,b G G,g3,j3,t8,m A O,d M J,d A Q,f K R,d M I,j F T,m5,c A O,y8,t0,f L D,j K L,l A O,o8,j K K,m I A,f O J,l J K,l K B,f K M,f L B,d L T,j F J,m E M,j I M,j S Q,d S F,o0,d G I,d A J,f O K,x9,a S O,h D S,h A T,i F F,d0]), ([B0,N D J L,A8,S9,J1],[a1,a6,j S Q,t7,d K G,x9,h O B]),
  ([R2,N D J L,R9,V2,A9,A8,F7],[a4,a0,a5,a2,h K D,c2,e G I,f E G,f O J,l E T,h B D,h R E,t1]), ([F5,N D J L,R9,V2,A9,F7,G5,W7],[a5,a2,g6,q9,e G I,f E G,t1,l E T,h R E]),
  ([N J L Q,M9,A9,F7,P E F I],[a4,a5,a2,c S O,i I O,f E G,d A T,l E B]), ([V2,A8,E8,A9,R8,B7,L3],[a0,a3,a7,a1,a5,a2,a6,c D I,e F M,b G G,g3,b5,a E S,b9,m A O,d M J,f O J,l J K,l K B,l K J,f K R,f K M,f L B,f L D,d M A,f0,m E M,j S L,h6,e D G,c B T,f O O,l A O,h D O,h D S,m I D,d O G,t0,m I E,j G A,d F Q,n8,m I F,f D E,h B E,l6,c I Q,h B F,m I G,l E T,e L J,c G M,g J K,i I J,h D R]),
  ([R0,Q3,A0,E8,A9],[a4,a0,a3,a1,a2,a6,a8,q8,m A K,b1,a I O,b9,l G E,a I M,f K R,j R A,y8,j S L,j T D,f L B,m G D,a J R,f K K,f O G,l G A]), ([R8,A9,A0],[a0,a3,a1,a5,a2,a6,q8,m A K,m E R,m G T,b G G,d L O,x3,b9,a E S,m I B,m I J,l G E,m I I,d S T,f K R,c B S,d K D,d M O,l D D,f J J,f L J,b M O,h K D,i8,q5,f E E,f E G,d M A,j F J,j I L,j S G,m I D,d S K,d G G,d L J,t0,f O O,l F A,j G A,q3,h D J,h A T,i I R,l6]),
  ([M1,F7,A9,K0,Y0,J8,W0,N I L S],[a4,a0,a3,a5,a2,d G O,d K D,b M O,h3,t8,i8,q3,h K D,h B A,f E G,h D J,c0,l F A,i I T]), ([E8,R9,Q9,G5,A9,K0,Y0,J8,W0,N I L S],[a4,a0,a3,a7,a1,a5,b8,h3,b E K,t8,u0,b E Q,d3,a E S,e0,q3,h0,f D F,a O M,h D O,h D S,l6,m I L,m I F,f G O,h B E,l E T,m I G]),
  ([F2,K0,Q5,A9,J8,G0,D6,S8,L0,Q9,P K S T,L5,B7],[a0,a3,a7,a1,a5,d O G,d T E,t0,d I J,h6,c K R,b5,m5,b E K,c K D,t8,h0,a E K,f B E,f B F,l5,j S L,l A K,m I M,g J R,d9,m F L,a A S,g6,q9,j5,e R F,m F K]), ([F5,I9,B0,S8,S9,R4,Q9],[a4,a0,a3,a7,a1,a5,a6,b8,h2,d3,b L A,e0,a O M,e A T,f R E,l5,j S Q,m I D,d K G,h L D,h M B,f E T,i O O]),
  ([P D J L,F4,R4,P J O Q,B0,B9,S8,A0,I4,A9,Q3,D6,K0,Q5,N F K M],[a4,a0,a7,a1,a5,b8,f6,e0,h D O,h L D,h L G,i E K,a F Q,v9,m G E,f G T,c5,c Q I,j J J,e G B,i E O,c R O]), ([K2,F4,B0,B4,S9,B9,S8,P A D J],[a4,a0,a3,a1,a5,a2,a6,b8,f6,f F A,a M A,b L A,n6,e S E,e A T,j S Q,i O O,c O F,d E F,h E B,h E D,d B O,c5,i O F,d2,a S D,d0]),
  ([I4,B0,A0,S9,S8,R4,A9,K0,Q5,N F K M,G0],[a4,a0,a3,a7,a1,a5,a6,c E Q,m I K,m F E,b8,c9,e6,b5,t7,m4,b L A,e0,g E J,c B L,e A T,f E I,h D S,i E K,d Q M,m I Q,d9,m I R,f8,g2,m I S,a K O,d0,e9,g A B,i E O,l5,j S Q,d B E,d E F,e J A,g L D,c5,f A K,h E D,i O O]), ([G6,F7,G0,W5,Q9,S8,A0,B0,B5,M0],[a0,a7,a1,a2,f6,d3,e6,a M B,z9,c S M,c S F,g G L,x9,f L B,g A B,u8,d5,n6,c G R,e9,c M M,c A B,l T L,e L A,w2,l2,i M M])
]
private def rsA13 : List (List Lit × List Cid) := [
  ([M7,N E K R],[a2,b A D,b A E]), ([E6,A9,A0],[a4,a0,a3,a7,a1,a5,a2,a6,m E M,q8,m A K,m I K,d T O,d T R,b8,h3,b9,t7,m A S,m G D,b L A,e0,f0,g E D,c A Q,e A T,b M A,d G S,e D G,j R F,y8,f B Q,f O O,g G A,g G S,q3,b B M,h B B,m I O,m I T,m J A,f F A,m J B,l5,j S Q,l D I,x9,d E F,d K G,d I R,c S M,i F F,i F I,e G I,g T E,d0,a L G,f M O,f D I,c5,j J J,j8,h E K,h E A]),
  ([K2,K6,A9,D3,B7,L5,J8,W0,S8],[a4,a0,a3,a1,a5,a2,a6,a8,d S T,c2,c9,f F A,c1,q5,b9,m J B,f5,b Q A,l7,f E J,f E O,u4,l J K,b S A,d E B,d K D,d Q Q,j7,i O L,c I K,c S M,h K D,h K F,g O D,t8,c5,e Q F,m5,u1,a K F,t0,h F D,m E B,x9,d S O]), ([E8,I7,A9,B8,A0,D6],[a4,a0,a2,a8,m E M,c2,c1,f K I,m E B,f L R,u4,f O T,b S A,j7]),
  ([K4,S7,F7,D6,A0,A9,D1,V7],[a4,a0,a3,a7,a5,a2,a6,m J D,b S A,c2,b9,c1,q5,u4,f5,h K F,e S Q,g D G,i G K,e L L,l K R,m D B,m D D]), ([M1,N D F L,F4,D6,S7,B4,F7,U7,W0],[a3,a5,d B L,d E B,i Q A,u1,w5,c5,d0,d2]),
  ([V2,N F M O,F7,G4,B4,U7,Q9,D3,A9],[a4,a0,a3,a5,a2,a6,c G R,c O J,m F L,c2,b9,g G M,l J K,h K F,f T M,j B D,j M I,c M M,c R M,e K J,e G F,i F A,c5,y0,u1]), ([N E K R,F7,D6,W0,G4,A9,A0,V7,G6],[a4,a0,a3,a1,a2,a6,a8,m J B,m I K,m J D,f9,d3,a M B,b9,t7,d R I,b Q D,b T A,z9,h K F,m J F,b D D,b D I,c S G,c G R,m J G,j7,g I E,m J J,m F Q,m J I,h O S]),
  ([M1,F7,A0,D6,P F K M,F6,J0,F4,G6,B4,W0],[a3,a1,a5,a2,m F L,d E B,d K D,i1,u1,h K D,c5,h2,g L R,d2,e J E,b2,d0,h T R,a R Q,g A S]), ([F7,G4,D6,A9,V7,A0,F6,G6,W0],[a4,a0,a3,a7,a1,a2,a6,a8,m I K,m J D,m J K,c2,d3,a M B,b9,t7,d R I,z0,f A K,z9,h K F,m J F,t2,a E B,c S G,m J L,l K R,m J J,g D G,g I E,u4,j7,b S A]),
  ([V2,I4,L2,I7,A9,V7,D6,Q9,D3],[a4,a0,a3,a7,a1,a5,a2,a8,c2,l K R,e6,c1,g F M,l J K,g D G,f5,f T M,j M I,u4,f E O,e9,b S A,c I L,d0,j7,e Q M,g I E,i F D]), ([G4,D6,F6,A0,W6,W0,A9,V7,G6],[a4,a0,a3,a1,a5,a2,a6,a8,m I K,m J D,m J M,b8,d E I,c9,d3,e6,i1,t7,d R I,z0,q2,t2,m J O,d E B,d Q Q,i M T,i O L,i Q F,b D K,f A Q,f F R,f M I,b D J,g O O,h L R,h D A,f G G,a O M,a Q B,a L F,f8,f2,d0,g O L,e9,a R Q,g A J,g A S,h A G,h T R,c5,b2,g M D]),
  ([J1,A9,A0],[a4,a0,a3,a1,a2,a6,a8,q8,m A K,m I K,m J D,e A G,e A I,b1,c2,c K R,b9,e F M,b Q A,b Q D,c A M,b S F,d R J,g E D,d R F,j R J,y8,j S L,m J E,m J Q,l F K,t0,m5,c K D,t8,a E K,f B D,g O O,l J K,f A O,d K D,i K R,z7]), ([V7,P E F R,D6,A0,A9,U2],[a4,a0,a3,a1,a5,a6,a8,q8,m A K,m I K,m J D,m J R,b1,c2,c K R,e6,d R I,e F M,b Q B,b E B,f A Q,b S F,b E A,g O O,f G G,a E K,a L F,c K D,d0,j R K,e9,t0,f T I,f T M,l F K,u4,t7,b S A,l J M,j7,d O T,g G I,i G J]),
  ([V1,Y1,A9,I1,Q9,D3],[a1,f T R,z0,f T K,d Q E,g A O,l I L]), ([I4,P J L Q,A9,D6,A0],[a4,a0,a3,a1,a5,a2,a6,b A S,b R S,f L J,f Q D,g E M,i M T,i Q F,m A K,m I K,m J D,m J R,d E I,d G Q,b1,f9,f6,e6,b A R,b R R,m J S,e F M,b G O,b T A,n6,f F G,g D I,b G T,b I G,m J T,i9,e9,a S F,a Q B,l1,d0,v7,f2,a K R,e G E,f D L,f D O,f D T,j2,a S J,c5,i I B,j J S,v9,j O S,e K L,f J J,l F R,i I I,d F I,j O T,i J M,t7])
]
private def rsA14 : List (List Lit × List Cid) := [
  ([D5,N F O Q,I1,Q9,O9],[a5,a2,j J R,i I G,f D M]), ([N F R T,I7,I0,D3,Q9,A9,I1,O9,Y1],[a1,a2,a8,z0,j O T,j O M,m K B,l L S,d Q E,j7,l I L,j O K,j J Q,l I A,e Q O,i G A]),
  ([I7,Y1,D6,O9,I0,A9,A0],[a4,a0,a1,a2,a6,m E M,m I K,m J R,b1,c2,f9,c1,b G O,i0,b T A,w1,b G T,m K D,e Q L,e R A,e4,e B F,l G D,b L J,d O T,u4,i F B,i M Q,g I F,e B L]), ([N E F R,B5,E5,B7,I1,D3],[a4,a0,a1,a2,b1,e4,j1,l F K,m5,t0]),
  ([L5,N F R T,F7,A7,N E F K,D3,M1,A9,N M R T,B5],[a4,a0,a1,a5,a2,e A E,d3,j R F,q5,j O R,l I L,z9,f K K,c S F,u1,i G Q,d E B]), ([Y1,O9,M1,A9,E5,D6,A0],[a4,a0,a1,a5,a2,a6,a8,c D G,m A K,m I K,m J D,m J R,b8,b1,f9,d2,b J E,e F M,z0,q5,b G O,e A S,i0,b T A,b S E,g D I,t2,b G T,m K A,b I G,f D J,f D L,c I K,h K F,f D O,m K E,c5,e B K,t7,i J K,m K F,x0,e R A,j O M,m K G,i I A,j O S,d R F,l F R,j O L,o2,l I F]),
  ([Q8,M1,A0,D6,A9],[a4,a0,a3,a5,a2,a6,a8,c D G,m A K,m J D,b8,d E I,y4,d0,u0,e F M,q5,e A S,v7,d2,m K I,a L R,m K A,b S F,d R I,j T D,a L G,c S M,j R K,d E B,c5,t0,u1,l E K,m J F,t7]), ([D0,D6,A0,A9],[a4,a0,a1,a2,m I K,m J D,m J R,f9,e6,b A E,b T A,e9,a S K,i O S,m J T,m J S]),
  ([D6,A9,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,q8,m I K,m J D,m K K,d E I,c2,f9,c K R,f6,d3,c1,q5,y4,d0,u0,m K J,b T A,f5,z9,a L R,v7,d2,g F M,l J K,l K R,a L G,c I I,e T A,f K M,j M I,j O I,g D G,c5,t6,n6,e Q M,e R A,u4,j2,e4,m K F,i O A,e L R,l G B,t7,j7,n5,w1,g I E,y0,j T D,i F A,c J Q]), ([A9,A0],[a4,a0,a3,a1,a5,a2,a6,a8,q8,m A K,m I K,m J D,m J R,m K L,b1,c2,e6,b9,e F M,c1,z0,b G O,y8,g D I,m A O,x4,h4,j R A,j R J,b I M,b S S,f T R,j1,g F B,e9,l F R,d0,o2,f D O,f D T,i J K,j O L,x0,l I F]),
  ([Q9,Q3,D3,Y8,A0,D5,J3],[a4,a0,a3,a1,a5,a2,z0,h9,b1,e6,c4,c F O,l G E,f T R,j1,j K G,e9,c J L,d0,e S L,f D O,j M B,i J J,e F E]), ([A8,P G K R,I2,J0,G5,Y7,F9,G8,N D E R,M9,B4],[a0,a1,i B B,b5,j F M,d9,m A D]),
  ([P G K R,N B E R,I2,R7,F4,I1,D0,L1,G5,F9,G8,N D E R,M9],[a4,a0,a3,a1,a2,b T J,w8,c9,e S R,f K J,i R G,c8,a O G,m K Q,h2,d7,n3,f S E,c5,d D D,h I K]), ([G2,P F L Q,J9,J0,A0,B4,E0,D0,D9,I2],[a4,a0,a3,a1,a5,a6,a8,h9,b1,c9,d3,b5,b9,e F E,c8,j R J,j R O,j A Q,f S F,f G G,c K G,d7,i B J,i D F,g J R,d9,z6,e O B,i7,c F T,c G K,h R K,h I M]),
  ([A8,P L M S,M4,I2,J0,F9,G5,Y7,G8,N D E R,B4,R0],[a7,h S A,h R S,m K Q,n8,l B R]), ([E4,D3,A0,B5],[a4,a0,a3,a7,a1,a5,a2,a6,a8,h9,b8,b1,b5,c1,u3,b9,c4,b K S,c F O,d O F,d T A,o4,l L E,v6,j R A,j R J,c F B,c F E,e E G,z8,e D R,o2,e E J,g D D,b A A,l G E,m K O,b Q Q,e T D,f E Q,f K R,i R J,a S I,e5,b Q O,u8,a K O,b S D,d0,w1,f R S,l G A,m K S,g D I,g D K,j R S,e F M,c E K,j R T,e B I,d E K,h6,e D K,j A K,f G G,a O G,h S A,h S F,m K T,f8,h2,m9,n3,e O B,c5,a J E,m K R,h F R,l B R,l2])
]
private def rsA15 : List (List Lit × List Cid) := [
  ([F9,L9,G8,A0,I1,D3,M3,F4,B9,B3],[a0,a3,a7,a1,a2,a6,h9,b T J,b O T,b E F,d3,f K J,g D J,g D K,u3,d B R,b Q D,g D L,b O R,g E A,e F Q,l L J,c E K,b Q O,u8,l S I,c F E,c5,o2,e E J,f I A,m K O,j R S,j R T,e5,e B I,e D K,e R S,m9,j A K,j G J,e O B,d D D,h I Q,h I K,h A L,l B R,l2]), ([J9,N G K R,G2,E5,A0,B5,D3],[a4,a0,a2,e1,h9,b Q D,b1,j R Q,u8,e E S,l G Q]),
  ([N G K R,E5,A0,B5,G2,D3],[a4,a0,a1,a2,a6,a8,h9,m L A,m L D,b1,c2,b J M,c1,b J E,c4,l F K,l F J,l A E,e E R,e E B,j R K,l G B,b S F,w1]), ([I6,D3,B5,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,h9,m L A,b1,c2,f9,j3,f8,h2,t8,c9,i1,c1,u3,c B J,g J E,b T A,f2,c8,g J D,m K F,d7,d6,g D E,l F E,m L B,e F E,m L E,g B Q,l5,l G Q,b Q O,c F F,e E S,c F E,j R K,j R Q,o2,b S D,j A Q,w1,f G G,l G A,a L F,f S F,d0]),
  ([P E R S,J9,R9,G2,J0,A0,B4,A8,P G K R,E0],[a4,a0,a1,a5,b1,c9,d3,b5,f G G,c8,d9,i B B,i D F,c K G,d J G,g J R,i B J,e O B,z6,i7,t1,c G K,h R L,h I M]), ([J9,R9,D3,V3,Q3,G2,A0,A8,P G K R,E0],[a4,a0,a3,a1,a5,a2,a6,a8,h9,b8,b1,c K R,d3,b5,c1,e S S,f K K,b9,e F E,b K S,f5,d9,m L G,v6,f E L,j A Q,j A S,j R I,j R K,h K K,e B S,c I S,c L J,j A M,a D I,i7,e S A,t1,h Q T]),
  ([K2,B8,A0,P E K R,V6,I0],[a5,g O D,h J J,c3]), ([E3,G5,W7,K1,P B F G,E0,D3,A0,D6,Q3,M7,K6,G6],[a4,a0,a1,a5,a2,j5,b1,t5,b5,f A F,i Q G,j A S,l G A,i A R,a E B,f G G,f A Q,f M I,g K M,i D F,h B S,i2,g J L,g T K,g O G]),
  ([P G K R,G2,D3,A0,B5],[a4,a0,a3,a1,a5,a2,a6,a8,h9,m L A,m L F,b1,f9,d T L,b5,i1,c1,q5,b9,c B J,b T A,a T F,g B Q,f5,a T E,b T D,l5,l G Q,b Q O,c F F,d O J,e E S,c F E,o2,m L I,l G A,w1,b S D,j S S,j R K,d L D,b E K,c K D,c O R,h0,g K A,m L J,m L K,c I Q,g6,g K O,d9,g O E,h J L,c3]), ([M9,B8,D8,D6,A0,A8,D3,W7],[a4,a0,a3,a1,a2,a6,c I Q,g6,c2,b5,b9,g K O,d9,g O E,e L E,c3,g J K,h J Q,h B G]),
  ([W2,R9,K1,V2,E3,B8,A0,B5,D3],[a4,a0,a3,a1,a5,a2,a6,a8,m L A,b1,f9,c9,b5,a E B,c1,e T A,q5,g O E,b9,c B J,f A E,f5,f A B,l J L,c3,j S S,d Q R,h J O,d L D,h B E,q9,j5,e T O,l7,t1,g J L,h R E,h J K]), ([K2,F5,R9,I9,E3,N I L R,B8,A0,D6,K1,V6],[a4,a0,a1,a5,f9,c9,b5,l7,f E O,g K A,t1,g J L,l J L,g O D,m L J,d L D,d Q R,c3,q9,h J K,i O L,h R E]),
  ([G5,E9,A0,D6,D3,B8,E3,G6],[a4,a0,j5,c2,t5,i Q I,h B S,f M I]), ([A5,N B M R,Q6,D6,D3,B8,E3,A0,R9,F5,K1],[a4,a0,a3,a1,a5,a2,a8,t1,c2,f9,d I L,b5,c1,q5,g J E,g J L,f5,w1,j S S,m L Q,m L R,b4,d L D,d L J,g F O,j T A,h K K,h Q O]),
  ([N B M R,F5,B8,A0,D3,Y0,Q6,R9,B5],[a4,a0,a3,a1,a5,a2,a8,h9,m L A,b1,f9,b E K,c K D,c O R,d I L,d3,b5,c1,q5,e E B,c B J,h0,f5,w1,g6,j S S,m L O,m L S,m L Q,g K M,i7,i2,c L J,h K K,h K R,g F O,i Q G,i R Q,a R J,d L D,f A Q,e I K,f4,h S S,g O G,g T K]), ([G5,N A B K,B5,U4,K1,A0,D3,B8,E3,G6],[a4,a0,a1,a5,m L A,j5,b1,c2,b5,m L R,i R R,g J L,a B E,e I K,g T K,h S S])
]
private def rsA16 : List (List Lit × List Cid) := [
  ([F5,B8,A0,B5,D3,Y0,N G M R,Q6,R9],[a4,a0,a3,a7,a1,a5,a2,a8,g I K,m L T,f9,b E K,c K D,c O R,d I L,b5,c1,q5,a J M,a K D,c3,h0,f5,w1,g K A,a J O,a K E,g O E,g6,j S S,g O D,a B O,z1,g K M,c I B,i2,m M A,h6,d L D,h D B,l J L,a B K,f K M,g J R]), ([K6,Y0,D3,B5,A0,N G K R],[a4,a0,a3,a1,a5,a2,a6,a8,h9,m L A,m L F,b K G,b1,c2,f9,b E K,c K D,b J M,d3,b5,c1,q5,b9,c4,c B J,l F K,h0,f5,z9,g K A,l A E,d O I,c0,e E B,l G B,w1,m L M,m M B,j S S,d9,a I O,f K M,f L S,l J L,d L D,h B E,j5,h J O,g O D,c3]),
  ([G5,Q3,A0,D3,J9,E3],[a4,a0,a5,a2,b1,t5,c1,i B T,f5,f G G,f E L,j A S,j5]), ([F4,F5,J0,R9,N G I Q,Y0],[a0,a1,c L K,h Q O,d3,t1,i7]),
  ([G2,D3,A0,B5],[a4,a0,a3,a7,a1,a5,a2,a6,h9,m L A,m L F,m L L,b1,c2,b5,c1,q5,b9,m L E,l F J,f5,l A J,b E K,c K D,m M D,e E B,h0,g K A,b Q D,e S S,f E L,f K K,c B Q,u8,g K O,d9,l G Q,c I Q,d O J,m M E,b4,h6,d L L,l B Q,m M F,h K K,x1,i K R,e R I]), ([D3,B5,A0],[a4,a0,a3,a7,a1,a5,a2,a6,h9,m L A,m L F,m M G,b8,b1,f9,c9,d3,b5,u3,b9,c4,c B J,b O T,e S R,f K J,g D I,g D K,b K S,b T A,c8,g J D,d9,e E L,e F O,c E K,v6,b Q Q,b T J,i R J,d6,b M R,b Q O,u8,g D E,l L G,f Q I,c F E,j R S,j R T,o2,e B I,h6,e D K,j A K,m M E,f G G,f1,a O G,i B T,i7,h K O,z6,n8,h S I,l B R,d J F,i B B]),
  ([P E K L,Q3,X7,A0,K5,D6,E5,A8,B5],[a4,a0,a7,a1,a5,a2,a6,h9,m M I,b1,f9,b J E,c4,g F J,j A S,b T A,f0,e E R,f G G,d E K,m5,i B L,i B S,b Q Q,i D A,j F O,e E B,u8,h K O,i B B,j F Q,l B T]), ([J1,O1,A0,G6,J9,G0,F1,D6],[a1,j S J,j S L,w2,c L R,g G B,h L A]),
  ([U1,E5,X7,B5,D6,A0,A8,G6,F1],[a4,a0,a7,a1,a5,a2,a6,a8,m K L,m M I,b1,f9,n8,b J E,v4,f3,u2,d O S,b T A,f0,c L O,e D E,t3,l J D,u8,c A B,l G Q,w2,c F F,e E S,c F E,m5,o2,j A M,f G G,i B L,i B M,j F O,c L Q,i B B,l B S]), ([F1,G6,X7,A0,D6,A8,B5,D0,F4],[a8,h9,m M I,c L J,v4,m M L,c L O,f Q O,z7,d T B,m M J,c B Q]),
  ([G6,D6,A0,X7,A8,A2,B5,D0,F4],[a4,a0,a7,a1,a2,a6,m K L,m M I,m M M,b8,b1,c2,f9,d3,a M B,d B R,f3,e0,g J E,b T A,i7,f0,a E B,e T D,m1,f A E,j R F,z7,b F J,h0,m5,t0,e E S,f B L,l G Q,g Q L,e T G,c S M,x9]), ([B0,W2,I9,B5,J1,E1,B3],[a4,a0,a7,x9,f B L,b8,c S M,e0,g Q L]),
  ([A7,L5,X7,A8,B7,B5,J1,E1,B3,A2,P J Q R],[a0,a1,a5,a2,f6,d3,e G I,v9,i7,e J O,m M Q,i4,d T E,t0,h R T,m5,h0]), ([K2,A8,A0,A2,B5,F4,X7,D0],[a4,a0,a7,a1,a5,a2,a6,h9,m M I,b8,b1,b5,e G L,e G M,e G O,e G Q,e G I,d B R,c4,f3,w9,e0,d I G,i J T,m J B,f0,c F O,i S L,d R L,m1,m M R,c L J,m5,t0,f B J,f B L,i O Q,j S Q,x9,g M I,g O Q,c M A,c S M,h M G,i O J,d K I,w2,h T G,j B M]),
  ([F5,M9,B5,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a F O,f1,c L B,g6,h9,m M I,h3,f2,h2,d3,a E O,b9,c M D,c4,f3,j Q R,l1,f0,c F O,m M S,e D D,e D E,m M O,l G F,l J D,d S T,y8,b M A,h O T,j R A,l L D,i S B,b Q Q,e T D,j A M,c E K,e I K,u8,i7,e I O,e D K,h R S,z6,n8,i B L,l B R,j F M,i B B]), ([F1,V3,F9,B9,B7,B3,M8,F4],[a1,c5,c L J,l S I,m5])
]
private def rsA17 : List (List Lit × List Cid) := [
  ([L5,P L M R,M7,M9,B9,B7,V3],[a4,a0,a3,a7,a1,a5,a2,a6,b8,d3,b5,m5,f E E,b9,e0,b E K,t8,z9,h0,d9,c0,c I Q,e L G,g K G,g J K,e O J,h A S]), ([M7,M9,A0,B5],[a4,a0,a3,a7,a1,a5,a2,a6,h9,m M I,m M T,h3,b1,f2,e6,b5,u8,u3,b9,c4,b Q E,f3,d O Q,d O S,j Q R,l G Q,f0,c F O,c A B,c F F,e E F,e E S,d E K,e D D,e D E,w2,c F E,m O A,l G F,l J D,m O B,o2,f K R,j1,j A M,l S G,d9,f G G,f8,d7,a L F,d0,e9,f S M,f T R,e5,m9,e O B,h I R,h A L,h A M,l2,c G G,f S S,h Q Q,o8,h I K,l B S]),
  ([P L M R,A7,N B K L,U3,E5,P F G O,A0,J1,N F K L,L0],[a4,a0,a3,a7,a1,a5,e A G,b8,j S J,e0,l2,n5,h A I,f M D,f M O,i O J,j J G,i F F,j8,d0,f D I,h A T,j I J,d G D]), ([P D E J,I0,K0,O9,U3,Q5,V0,A7,N F L O,G7,P E G O,B8,A0],[a4,a0,a7,a2,g Q G,b8,e R E,e0,l F B,i M D,d E G,h E L,h E Q,g Q D,g Q E,g J T,g K E,h E A,j8]),
  ([N G L M,V4,B8,A0,A7,O9,M5,U3,B5,B0,N G O Q,F6],[a4,a0,a7,a1,a5,m M I,b8,b1,l2,w3,d S F,f6,f3,w9,e0,f O I,g F J,g G O,v9,f B L,f O K,g G Q,h A T,h B A,n5,h A I,h D F,h D O,d G D,c I I,q4,f M D,f M O,i O Q,j J K,m O F,a M D,c S M,c T I,h D S,i E K,n6,e Q K,j2,j M G,g Q A,i L I,h E F,d E G]), ([Q8,B8,A0,N G O Q,M0,M5,R2,A7,U3,B5,B0,F6],[a4,a0,a3,a7,a1,a5,a8,m M I,b1,y4,d0,e6,j7,f3,w9,f O I,v7,f B L,f O K,g G Q,h A T,m O G,h D F,d G D,h D M,h D T,j F J,a R B,c J B,c G S,f D I,d E G,g Q D,j8,a J I,g T B,a D D,c S F,q4,i E J,i L I,e Q K,j M G]),
  ([A7,P F G O,B5,A0,M3,B9,R2,E5,J1],[a4,a0,a3,a7,a1,a6,h9,m M I,e A G,b8,b1,b E I,e6,c4,f3,w9,e0,f0,c F O,l J B,m4,m1,b Q Q,a9,m5,t0,f B L,f O I,f O K,g F J,g F Q,g G O,j S Q,x9,l E J,m O E,w2,m O I,e9,i E L,i F F,i F J,i F Q,i E O,l2,h D S,w1,d B E,n5,m9,g Q I,f M D,g Q A,j I Q,i O Q,d E G,h E F]), ([I6,B9,J1,B5,F4,A0],[a4,a0,a3,a7,a1,a5,a2,a6,m J R,m L F,e A G,b8,f8,c T Q,t8,e6,c4,f3,w9,e0,f0,c F O,l J B,m4,m1,b Q Q,a9,m5,o8,t0,g F Q,j S Q,x9,d A J,m O J,c5,e G I,d2,m M Q,d0,n3,e9,d B E,i E O]),
  ([B0,N D E F,A0,U3,M9,B5],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c B M,m M I,m M T,m O D,b8,b1,f2,b R I,e6,b5,b9,c B L,f3,w9,a9,j S Q,l D I,e0,f O I,m O K,j7,f0,j S L,d A R,d9,h B D,f B L,f O K,b F J,b F K,n8,h D S,d K I,b F R,j S J,c S M,i F G,c R S,w2,f E G,h D J,c I F,l F B,i M B,i M D,d B Q,q4,h E O,g K F,g Q E]), ([D0,U3,A0,M9,B5],[a4,a0,a3,a7,a1,a5,a2,a6,a8,h9,m M I,m M T,m O D,b8,b1,f2,b R I,b5,b9,c4,f3,l5,e0,m O K,j7,f D E,f0,c F O,l J B,d9,m O L,b Q Q,a I O,d T E,t0,a I M,o5,m5,h0,c I Q,l6,a D A,g K G,a B R,e O M,e O Q,h B D,h D S,n8,c S M,j S J,e R E,h D J,w2,l E D,l F B,d B A,i M A]),
  ([Q8,B9,B3,B7,E1,A8,L5,U5],[a3,a1,q0,u0,h D L,m5,f O K,t0]), ([P D E J,P E F I,M9,B8,A0,K0],[a4,a5,a2,h D J,f E G,l E D,l F B,d B A,i M A]),
  ([M9,B5,A0],[a0,a3,a7,a1,a5,a2,a6,h9,m M I,m M T,m O D,f2,d3,b5,u3,b9,c4,f3,u2,w9,l5,m O K,f0,c F O,d6,l J B,d9,m1,j S M,b Q Q,a I O,m O O,a I M,f D E,m O M,x9,d T E,t0,o5,m5,h0,c I Q,l6,g K G,a B R,z2,e O Q,h A R,n8,j S J,w2,i5,m O Q,z9,c0,h A S,g J K,e L J,g O T,l F B,c S S]), ([A5,N J L Q,R9,K0,F5,K1],[a4,a0,a7,a1,t1,b8,b5,h R E,e0,g J L,h D O]),
  ([I4,Y0,A0,B8,K2,Q5,G0,R9,K0,F5,N E K R],[a4,a0,a3,a7,a1,a5,h9,b8,c K D,d3,c4,l L L,e0,c F O,g E G,g Q L,b M A,y8,i O L,m O S,e G Q,i7,g O Q,j B J,j B M,c L J,l E F,h T E,d J D]), ([F2,B8,A0,K0,E3,K2,Q5,G0,N E K R,L5],[a4,a0,a7,a1,a5,a2,h9,h3,d G S,h6,b J L,c4,q3,c F O,d O I,d R L,e E R,h B B,h B E,m5,a K I,m O T,q9,e G I,f E G,h D J,t1,l F B,h O R,b S D,i M E,i I R,d L J])
]
private def rsA18 : List (List Lit × List Cid) := [
  ([B8,K0,B5,A0],[a4,a0,a3,a7,a1,a5,a2,a6,c E M,h9,m M I,m O R,h3,b9,c4,u2,d O S,w9,q3,f0,i5,g G B,l I T,c A B,d G S,h6,b B M,u8,h B B,j5,b Q Q,a K I,f E T,m Q A,i O Q,l D I,d I R,j S F,d L I,h M I,i F R,h D K]), ([N E K R,B0,P E F I,B5,G7,E5,P L M R],[a4,a0,a7,a1,m J B,b8,j S F,x9,e0,d L I,i O J,i F G]),
  ([B0,E5,A0,B5,P E F I,P L M R],[a4,a0,a7,a1,a5,a2,a6,h9,m M I,m O R,b1,b J E,f3,w9,g F J,f0,m Q D,h6,e D E,j5,l J D,a M R,f E T,f G G,l G Q,j A M,e E S,m5]), ([D5,F0,A0,I1,S6],[a5,a2,i D A,j A M,f G G]),
  ([E5,B5,A0],[a4,a0,a7,a1,a5,a6,h9,m M I,m O R,b1,b J E,c4,f3,f0,c F O,d G S,h6,m1,e D D,e D E,t5,l G F,l J D,m Q F,m5,t0,f O I,f O K,h B B,m Q B,a K I,w2,m Q E]), ([B0,B5,A0],[a4,a0,a3,a7,a1,a5,a2,a6,c B M,h9,m M I,m O R,m Q G,b1,b5,b9,c B L,f3,c K D,d I R,f O I,g F J,f0,l D I,h6,m1,f E E,u8,m J B,f Q T,h B E,j5,f O K,g K A,q9,l G Q,e E B,a M R,e G M,d O J,e R M,m O S,j A O]),
  ([K2,P E K R,R9,K1,E3,G0,A0,W5,E1],[a4,a0,a3,a7,a1,a5,a2,a M R,f Q E,h9,b8,j3,d I J,h6,e D E,b5,e G M,f G G,c A B,l5,e0,l J D,g J L,w2,f E E,j A M,f J F,q9,j R A,f L F,e E B,d9,j A O,t1,h R E]), ([P E K L,K1,R9,A0,W7,P B F G,G0,E3,J9,A3,V2,D6],[a4,a0,a7,a1,a5,a2,b8,h3,c2,h6,b5,b K S,e0,b B M,g F I,f A G,f M A,j A T,t5,b G B,g G B,a E B,a I O,f G G,g T D,w2,g K M,g J R,i D B,i2,e O B,g T I,g L B,h I L,t1,j S J,h R M,n8,h I O,g L F]),
  ([K0,B5,A0],[a4,a0,a3,a7,a1,a5,a2,a6,h9,m M I,m O R,m Q B,m Q G,m Q I,b8,h3,u3,b9,c4,f3,u2,d O S,b E K,c K D,c O R,e0,q3,d I O,f0,c F O,d O I,h0,h6,e D D,e D E,w2,h B E,t5,l G F,l J D,m Q F,j R A,j R B,y8,e E B,e E K,m Q K,j5,m Q J,i O J,m J B,q9,l5,j S J,l E G,e G I,n8,t1,g L F,g L L,h R M,e O T,h I T]), ([B5,A0],[a4,a0,a3,a7,a1,a5,a2,a6,h9,m M I,m O R,m Q G,m Q I,m Q L,b8,b5,u3,b9,c4,f3,u2,d O S,b E K,c K D,c O R,u0,e F I,e0,d I O,f0,c F O,d O I,v5,h0,f D E,e O Q,h6,e D D,e D E,w2,t5,l G F,l J D,m Q F,j R A,j R B,y8,e E B,e E K,m Q K,j5,m Q J,i O J,m J B,q9,j S J,l E G,g K T,n8,c I G,g L M,i J E,f F E]),
  ([E6,P B K M,B0],[a4,a3,a7,a1,a6,w8,b9,f O K,f0,m1]), ([D3,N E K R,A0,E3],[a4,a0,a1,a5,a2,a6,h9,m M I,b8,c2,f9,c9,c1,q5,c4,h4,y9,q2,b B T,f5,o4,q9,j5,i O K,f E J,f E O,m4,u4,l J L,l J O,f Q A,d Q R,h F A,i M J]),
  ([N E K R,E3,A0],[a4,a0,a3,a7,a1,a5,a6,m J B,j9,m Q Q,b8,h3,b9,h4,d G T,y9,h1,w9,q2,f0,b M D,m Q O,m4,m1,d I R,q3,i O K,l E J,j S F,h B B,q9,d L I,a K I,h D J,i F K]), ([N B J K,J1,A0,E3],[a0,a3,a7,a1,a5,a6,c R E,m J R,j9,m Q R,a J Q,c R A,c R B,h A J,h I I,c4,h4,d E L,y9,h1,f E T,c R F,j S I,c T I,b M D,o4,a Q D,h A O,t5,j5,h K M,j S L,c Q D,a G K,b B L,i Q I,a G E,a G L,a O F,c L R,h L Q,h M L,m1,u7,f A L,g F Q,g G J,c R D,m4,g O M,i B G,i B O,i D D,c Q M,d J R,g L O,g T G,c G S]),
  ([E0,N B D J,P B F G,G4,N D E R,J1],[a4,a0,a1,b8,a9,q2,d J R,i D D,g T G]), ([J1,E3,A0],[a4,a0,a3,a7,a1,a5,a6,a8,m J R,j9,m Q R,m Q S,d E J,e A G,h3,b1,c2,c4,h4,y9,h1,a Q B,b D K,f E T,o4,b D J,j5,f G G,b B M,b B R,i Q I,a O F,h L Q,m1,u7,g F Q,f3,b Q A,h L R,d R I,c K O,f A Q,f M I,m L R,g O J,a B L,c G S,m Q T,m4,g G E,g G J,d M D,h E J])
]
private def rsA19 : List (List Lit × List Cid) := [
  ([D2,A4,A0,E3],[a0,a7,a1,a2,a6,j9,m R A,y9,u8,t5,h L Q,c A J,u7,x0,g G J,h M R]), ([B1,A4,E3,A0],[a4,a0,a5,a2,a6,f Q A,l L T,h9,j9,m Q R,m R A,m R B,c2,c4,h4,y9,u8,f F S,o4,c A J,i Q I,c A K,j5,n1,h F A]),
  ([L7,E3,A0],[a4,a0,a5,a2,a6,h9,j9,m R A,c2,d K R,m4,c4,h4,t5,w9,m R B,m R D,o4,c1,i A T,u4,f5,a O A,f E J,f G A,j5,i Q O]), ([G6,E3,A0],[a4,a0,a3,a7,a5,a2,a6,a8,h9,j9,m R A,m R E,b8,d E I,h3,c2,a M B,h4,d E L,y9,h1,c B K,b K S,q2,a Q B,e E B,a Q D,q9,j5,t5,b G B,i Q E,b B M,j A T,f G G,a O F,i B E,i B G,i D D,h L O,h L Q,c Q M,m1,g F Q,d L T,a R J,i B T,e B F,f A Q,f R O,m L R,g O M,j T B,g L O,d J R,c G S,g T G]),
  ([D2,M4,I7,L2,I4,K2,G5,E3],[a7,a M M,h L Q,i F O,m1,l G R]), ([E3,A0],[a4,a0,a7,a5,a2,a6,a8,h9,j9,m R A,m R E,m R F,b8,b1,c2,u3,h4,y9,t7,f E E,u8,q2,g J D,e E B,q9,d6,b A Q,i Q E,m R G,f F J,f F R,b A T,l G B,j7,f E L,l G R,i F O]),
  ([N A B K,N D E G,M3,K0,P E I M,I3],[a3,a5,g M Q,g M O,h D I,a K S,c I I,a K J,v7]), ([M8,J1,N B J L,M5,P F G O,N B K R,P B F J,E8,G0],[a3,a7,a5,a8,w2,d R I,h J B,h J E,i F J,d G A,d0,f D I,h A Q,j I J,d G D]),
  ([N E J M,P B F J,Q5,N B K R,E0,B8,A0,N D E G,M5,P F G O],[a4,a0,a3,a5,a2,j9,n9,i F J,b1,b E K,f E G,d0,h J I,i F L,l F B,h A T,c I I,i M F,d G E,c T J,h J F,j I R,g L I,g Q B]), ([G7,E1,I3,K2,A0],[a4,a0,a3,a7,a1,a5,a2,a6,j9,m R I,b8,h3,e F L,a F E,a F G,a M A,b9,m4,d G T,h1,t7,f2,q2,g D E,a F F,a G K,f0,m Q O,m1,q3,f B L,g G Q,l G R,h B B,g O Q,h B K,f E T,f K D,f O E,a L S,f1,c5,f M O,i O K,i D J,a9,j S Q,l E J,j J I,c Q T,y0,d G L,d J R,a G F,u1,h A G,h B A,h B D,f8,d A J,m R J,e O T,h J A,h J G,c J J,m R K,a D K,m R L,a I R,b A K,g O T,h D J,a J J,h D K,a D F,f M R,c T J,h J D,i L K,g L G,i3,d B I,d0,i O D,w5]),
  ([E1,I3,A0,K2],[a5,a2,m R M,f E J,w9,f5,c1]), ([A4,E9,F0,N K M T,A0,B1],[a1,l J O,f Q A,d Q A,h F E]),
  ([I3,K2,A0],[a4,a0,a3,a1,a5,a2,a6,a8,h9,j9,m R I,m R O,b8,c2,f6,a F E,a M A,c4,h4,d G T,f2,f3,q2,a G K,o4,e E B,c1,q5,a J R,u4,f5,l7,f E L,f E O,c5,l G B,v9,f F R,f O G,m R Q,m4,f J I,i Q E,j T B,a M D,c I K,c Q T,y0,d J R,c T J,g O D,m L J,u1,h K D,c3,e L E,f8,h J M,q6,g L G,j2,d B I,v7,i O D,y7]), ([O9,B8,E0,F6,A0,P E L O,N F K L,K0],[a3,a1,a5,a2,j9,m R I,h D F,d2,u8,f2,i L K,a9,c5,j M G,y0,f D K,h A I,i L F,f M O]),
  ([E7,P E L O,E0,M3,F6,A0,D9,Q5,N B K L,F7,B9],[g L K,g T M,e O T,g O T,h J D,g L G]), ([D9,K2,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,j9,m R I,m R R,b8,h3,a F E,a M A,b9,a T A,h1,t7,f2,m2,a M M,e0,q2,a G K,a L O,f5,h8,f3,f0,w9,m Q O,a M S,m1,m4,q3,c T J,f B L,g G Q,l G R,b I K,f E T,f O E,i O K,a9,c I K,c S F,y0,d J R,h K D,f8,h2,m R T,d B I,i O D,w5,d0,d2,m R S,c5,d R I,u1,h A I,h J B,f M O,e O T,i L E,g K S])
]
private def rsA20 : List (List Lit × List Cid) := [
  ([K2,A0],[a4,a0,a3,a7,a1,a5,a2,a6,j9,m R I,m R R,m S A,b8,h3,a F E,a M A,b9,h1,t7,f2,c1,q2,a G K,f3,f0,w9,m Q O,m1,m4,q3,f B L,l G R,a E M,f E T,f O E,y1,a9,j S Q,l E J,x5,y0,d G L,d J R,c O K,n9,g M M,e G I,g K T,g L E,f1,c5,e O T,f B G,h B D,h J G,j J I,d A J,h A G,m R K,m R L]), ([N E J M,B8,A0],[a3,a7,a1,a2,a6,j9,m S B,a T L,c1,b9,h1,a M B,c T D,f0,n9,c A B,m1,u8,l E J]),
  ([E6,N E K R,E0,B8,F6,A0,F7],[a4,a0,a3,a1,a2,m J B,j9,m S B,m S D,d T Q,a T K,h3,a9,a M B,i5,v5,g G T,a M L,d G L,d J R,q3,b I K,c T J,h K D,m R S,f8,h2,d0,m R T,w5,d B I,i O D]), ([E8,E0,A0,B8,F6],[a4,a0,a3,a1,a2,j9,m R I,m S B,b8,b1,a I O,i1,f L A,f2,a M B,q2,f L T,f M D,a L J,a9,f L I,a M L,c I L,c S F,y0,d J R,m S E,c T J,h K D,e L E,h D D,f8,a A R,f M R,c5,j J M,h A I,f M O,i L F,a K O,d0,w5,i O D,d B I,g L G,g L T,h J M,g O E,c3]),
  ([N E K R,E7,B4,G6,R2,L2,E0],[a3,m F L,i O K,g T M,h K D,h2]), ([F7,E7,J0,I9,R2],[a3,g L T,h K D,f8]),
  ([I6,N A E M,E7,B3,E0,P E R S,A0,N A E K,B4],[a4,a0,a3,a1,a5,j9,b8,h3,b1,f8,h2,f G G,c B O,q2,g M B,h A K,i D F,b B M,f L T,a Q J,g F Q,g K Q,f3,e O B,g O J,h I S,g L J]), ([E7,E0,A0,B8,F6],[a4,a0,a3,a7,a1,a5,a2,a8,j9,m R I,m S B,m S D,m S F,b8,h3,b5,u8,c B O,a M B,w1,e0,q2,g I T,a9,h8,c B E,d J R,b S A,m S G,j7,b D K,f A K,b D J,a E B,f G G,m S I,i B G,i D D,i Q E,c Q M,f A Q,m S J,d9,z7,h K O,f1,b B L,g L B,g F Q,g T G,f3,c G S,g O M,g L O]),
  ([D3,N F J L,G4,N F K R,E0,F4,B9,N B E M,J2,W8,Q9,N A E M],[t2,h D A,g O O,h B O,h A G,h T Q,c5,c M I,g M D]), ([I4,E0,B8,A0,F6],[a4,a0,a3,a7,a1,a5,a2,a8,j9,m R I,m S D,m S K,b8,h3,e6,i1,u8,c B O,f2,a T A,w1,d B I,e0,q2,g I T,a9,j I K,j I R,h8,i M S,i O K,i Q E,c B E,y0,b D K,f A K,f M D,f A Q,f M I,b S A,b7,b D J,j7,f8,h2,f G G,a L F,d0,e9,a R Q,a S A,g A I,g A S,g B E,m S L,f3,g F Q,b B L,g M S,n5,h T S,c5,c M I,g M A]),
  ([E0,F6,A0,B8],[a0,a3,a1,a5,a2,j9,m R I,m S F,m S K,m S M,f6,i1,u8,f2,d B I,a T J,n6,a9,c O A,y0,b7,u1,h2,c5,d2,d0,a R Q,w5,g A S,i O D,f A K,g L A,g M A,h T Q,c M I]), ([A2,J0,A0,B9,A4],[a4,a0,a3,a1,a5,a6,h9,j9,n3,w9,c2,e6,d2,c4,h4,e5,d0,o4,e9,f T I,f T M,u4,l J O,g G J,d Q A,i G J]),
  ([D0,R3,J1,R2,A0,A4],[a4,a0,a7,a1,a2,a6,m J R,j9,w9,c2,e6,c4,h4,y0,e9,o4,i G I,g G J,u4,f T I,g D G,j I G,l K S,d E D]), ([R3,N F M O,U7,A0,F6,D3,Q9,P B E F,V4,N E F K,W1],[a4,a0,a3,a1,a L K,j9,f9,b E Q,a L M,y0,a R R,c I I,i F A,d0,e Q M,j M I,j M J,l J L,i L B,d E D]),
  ([E8,A4,A0],[a4,a0,a1,a2,a6,w9,h9,j9,c2,f K I,f K M,c4,h4,l J O,o4,d Q A,u4,h F I,f Q A]), ([W2,X6,A0,A4],[a1,a2,w9,g R E,e T A,d Q A,l J O])
]
private def rsA21 : List (List Lit × List Cid) := [
  ([R3,Q2,F6,D3,N F M O,W1,X6,A0,F3,W0,B4,J0,O7],[a0,a3,a1,a2,m M I,m R I,c L R,d E D,c K R,d3,b5,u8,y0,t6,i7,c J Q,f1,d9,d A F,i G I,j I G,j J E,y4,c J L,l1,v7,g R D,m S S]), ([Q9,N F K L,J2,A0,A4,X6,A6,W1,N D M O],[a0,a3,a1,m R I,m T A,b G L,h F K,h O O,f6,d3,f2,g1,a J F,a O M,c G S,h2,g R A,m S Q,h A I,c5]),
  ([A5,J2,P E K O,X6,B8,A0,B4,L1,A6,F3],[a4,a0,a3,a1,a6,h9,j9,m R I,c2,b5,c4,h4,f2,f1,o4,c5,d9,h A L,f8,h E J,m9,f M I,g Q T,i Q I,n5]), ([I3,O7,J2,N D E O,A8,A4,A0,A2,B8],[a4,a0,a5,a6,h9,j9,m R R,f Q F,c2,e I E,c4,h4,j D B,o4,h T K,i Q I,d K E,z7]),
  ([N K M T,F3,A0,B8,X6,W1,N D M O,F6,N F M O],[a4,a0,a3,a1,a5,a2,a6,h9,j9,m S B,m S O,d T S,c2,f9,u8,c4,h4,m4,l J L,o4,l J O,m S T,m T A,j S L,c T E,d Q A,m T B,i F B,g B E,j J O,m T D,e5,m T E,n3,g Q R,h2,m T F,h M Q,h M R,d J R,h K O]), ([A2,J2,N G O R,F3,P K M T,A0,J0,A4],[a4,a0,a3,a5,a2,a6,j9,w9,m S Q,b8,h1,j B R,h2,q2,b K R,e I E,h M K,h M Q,h M S,c K I,d J R,g L Q,h K O,e S B]),
  ([V1,J2,A0,B8,A7,F3,P F G O,P K M T,B4,M3,D3],[a4,a0,a3,a6,h9,j9,m S D,f T M,c2,h A L,c4,h4,f5,c K O,e5,e O I,o4,m9,a B L,e L R,c G S,n5,h E I,i Q I,e M M]), ([J2,P K M T,A0,B8,F3,N F M O,J0,A4],[a4,a0,a3,a1,a2,a6,a8,j9,m R I,m S D,w9,m S T,b8,c K R,f6,e6,b5,h1,f2,w1,b Q K,j B D,q2,t6,j T E,b Q J,c J S,g D B,m T I,f1,c5,d9,v9,u1,f8,d A J,f I R,i F D,m T J,c J F,e9,a S L,a D E,d0,b I D,e Q M]),
  ([B1,F6,B8,A0],[a0,a3,a1,a2,a6,h9,j9,m R I,m S B,m S D,m S O,d3,b5,i1,u8,c4,h4,w1,m4,a L J,o4,b S A,f D B,f Q A,f R R,g G J,g I F,w9,m S T,j S L,m T A,m T G,c S G,b Q K,m T K,b Q J,c J D,c L R,y0,g J Q,i7,i F A,f1,d9,d A F,i G I,j F L,l1,b I E,e K J,b I D]), ([R3,F6,A0,E1,A4,W0],[a0,a3,a7,a1,a2,m R I,w9,m S T,c J D,c L R,f6,d3,b5,u8,e S Q,g D G,i G A,n6,g J Q,b Q D,i7,l K S,c O B,f1,d E D,d9,d A F,j J D,m S R,c J L,l1,e S I,e K O,i L B,j M Q]),
  ([A5,F6,A0,B8],[a4,a0,a3,a7,a1,a2,a6,h9,j9,m R I,m S B,m S O,m T L,c2,c9,e6,b5,u8,c4,h4,d E L,f2,f1,m4,d S G,u7,o4,c5,w9,m S T,h L B,j S L,u4,d9,g D G,i G A,m T M,f8,l K S,g B F,u1,h B R,d Q R,j J T,f M I,h A I,i Q I,f M O,n5,i L D,e L L,a K O,m9,d0,e5,e9,f T I]), ([F6,B8,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,h9,j9,m S B,m S D,m S O,m T L,m T O,c2,u8,c4,h4,m4,y3,d S G,o4,w9,b B A,j S L,u4,b A T,e S Q,g D G,m T M,e G T,m S Q,l K S,h2,h L M,d K E,h T D,i A I,j D F,h O M,e I J]),
  ([E1,A6,B8,A0,J2,A8,A2],[a4,a0,a7,a1,a5,a2,a6,b O L,j9,m S D,m T Q,d T L,j6,h1,w1,c A B,b T D,b A T,g E Q,d O S,e G T,d S F,h L M,d K E,h T F,i A L,j D G,e J M,e I J,c M E,h O M]), ([A4,J2,A8,A0,A2,B8],[a4,a0,a1,a5,a6,h9,j9,m T Q,c2,d T L,c4,h4,c A J,b T D,o4,x0,m T R,u4,f D B,g G J,g Q R,m T F,h M Q,h M R,d J R,h K O]),
  ([J2,A2,A0,B8,A8],[a4,a0,a3,a1,a5,a2,a6,a8,h9,j9,m S B,m S D,m T Q,b7,m T S,b8,c2,e G I,h4,w1,c A B,m4,q2,e E B,d O S,j T B,d J R,h K D,z7,h K O,i Q E,j A T,e J J,f A Q,e I O,g O M,i B G,i D D,c Q M,g T G,g L O,c G S]), ([F5,B8,A0],[a4,a0,a3,a1,a2,a6,a8,h9,j9,m R I,m S D,m T Q,c2,h2,d3,c4,h4,f1,w1,c A B,o4,m T T,d O S,j T D,y0,c L R,j T B,i7,m4,e S Q,m T A,u4,f D B])
]
private def rsA22 : List (List Lit × List Cid) := [
  ([W2,A4,A0,D3],[a4,a0,a2,a6,h9,j9,m T A,c2,e S Q,c4,h4,f D B,o4,u4]), ([D7,D1,A0,B8,A7,R2,V5],[a4,a0,a3,a7,a1,a2,a6,a8,h9,j9,m S D,n A A,j J F,c2,b E I,u7,e F L,f6,d3,y3,c4,h4,w1,f0,m S T,o4,j I O,n6,j T D,u4,f G Q,c O B,i G A,e5,f T I,g S O,e K E,e K O,i L G,j M R]),
  ([R3,B8,A0],[a4,a0,a3,a1,a2,a6,a8,h9,j9,m S B,m S D,m T Q,n A A,d T L,d3,b5,i1,c4,h4,y0,w1,b T D,a L J,o4,j T B,d E D,j T D,m4,c J D,c L R,c S G,m S T,g J Q,d9,d A F,n A D,f D B,g G J,g I F,i G I,i F A,l1,e K J,g Q S,j M L,i L M]), ([B1,X6,A4,A0,B8],[a4,a0,a1,a2,a6,f Q A,f R R,g G J,g I F,h9,j9,m S B,m S T,m T A,m T L,n A A,n A E,c2,c4,h4,c A J,m S Q,o4,c T F,x0,i F B,m T E,g B E,e5,j J O,m T D]),
  ([X6,A4,A0,B8],[a4,a0,a3,a7,a1,a2,a6,w9,h9,j9,m R I,m S T,m T A,m T Q,n A A,n A E,n A F,c2,e6,b5,c4,h4,f2,l5,m S Q,d S G,d9,o4,i M L,c5,f8,u4,a E I,h B R,i G A,g Q O,a D Q,m9,c J L,e5,e9,f T I]), ([A4,B8,A0],[a4,a0,a3,a7,a1,a6,w9,h9,j9,m R I,m S D,m S T,n A A,n A E,n A G,d G Q,c2,f6,b5,n A B,c4,h4,f2,f5,f D B,n6,d9,m S Q,o4,d S G,f8,c5,u4,h B R,f M I,i Q I,n5,e L L,j2,m9,v7,e5,a S F,f T I]),
  ([B4,A7,A0,B8],[a4,a0,a3,a7,a1,a5,a6,a8,j9,m S B,m S D,m T Q,n A A,n A E,n A I,b8,f6,e6,b5,w1,c A B,l5,u1,h A L,m4,e F L,q2,v9,d9,c T D,d O S,h I J,b S A,i M S,i Q E,f8,a G O,j7,b E B,f A Q,f F R,f M I,f K F,b E A,a E F,a O D,m S J,a L F,d B I,d0,j I R,e9,g O K,g A I,e5,h A G,h D A]), ([E8,B8,A0],[a4,a0,a3,a1,a2,a6,a8,j9,m S B,m S D,m S T,m T Q,b8,b1,a I O,i1,a M B,a I S,f L R,m4,c A B,l5,q2,a L J,f M I,f L T,j T B,d O S,h J L,f L I,c I L,c S F,d J R,h D D,c3,f M R,g O E,i L J,m S I,g O B,d B I,d0,i O T,w5]),
  ([S7,B9,G4,B4,P E F L,E0],[a4,a0,i O T,b8,d B I,q2,g T M,i Q E]), ([B8,A0],[a4,a0,a3,a1,a5,a6,a8,j9,m R I,m S D,m T Q,n A A,n A I,n A K,b8,f6,e6,f2,a T A,w1,c A B,m4,n A J,q2,n6,d O S,j T B,c5,c O A,d2,d0,e9,w5,a S A,g A I,n A L,g B E,f A Q,a E D,g O F,n3,h T S,e5,c M I,g O O,g M D]),
  ([J2,D1,A0,D3,A7],[a4,a0,a2,a6,h9,j9,n A M,c2,h A L,c1,h4,f5,e E B,l G B,e L O,h I Q,n5,e O B,j A T]), ([D0,E0,D3,A0,B9,B4],[a4,a0,a3,a7,a1,a2,a6,a8,h9,m M I,m R I,n A M,b1,c2,c9,e6,b5,u3,h4,f2,d R I,g J D,c8,e9,d9,e E B,b Q A,d6,f8,d7,l G B,u8,g D E,e S S,f S F,f T K,d D D,e5,m9,n3,c5,n A O,y0,f T B,d A F,l B I,l B T,j A K,h I K,e O B]),
  ([E0,B9,A0,B4,D3],[a4,a0,a3,a7,a1,a5,a2,a6,a8,h9,j9,m R I,n A M,n A Q,b1,c2,c K R,f6,u3,h4,t7,e D O,f2,y4,l1,d0,g J D,n6,e E B,v7,g9,x7,d2,d6,l G B,j2,c Q E,i E I,c5,g D E,e S S,e4,j J L,v9,n A O,l F O,t6,e K T,e L A,e K G,f I O,y0,j L S,j M A,j7,j M E,i F A,i F B,c J Q,d F B,l B A,l I O,j O O]), ([B9,D3,A0,B4],[a4,a0,a3,a7,a1,a2,a6,a8,h9,m M I,m R I,n A M,n A R,c2,d3,b5,c1,c4,h4,f2,d R I,c B B,m4,d9,o4,e E B,b B G,c B I,d S L,o3,n A B,f8,l G B,g4,c B G,c D T,d R B,l F O,m S Q,i Q K,b D Q,b B A,i G A,c5,f A S,f M J,g F F,g B F,a J D,h E S,j J Q,h B R,j T F,e5,d E D,d A F,x2,j I S]),
  ([A4,P J O R,A0,P E O R,M4],[a2,g F F,m S B,c A J,a T Q,c T F]), ([S1,J7,K9,K5,P J O S,A2,V2,R0],[a4,a0,a5,a6,l B K,b1,i B K,i0,e I Q,e B O,j E G])
]
private def rsA23 : List (List Lit × List Cid) := [
  ([N E R S,Y5,P E K O,I7],[a1,a2,j B B,j A L,d O T]), ([N D E R,P G K R,J9,K5,A8,G2],[i B J,i B B,d J G]),
  ([R0,D2,A8,D3,A2,A0],[a4,a0,a7,a1,a5,a2,a6,a8,h9,m M I,n A M,b1,c2,c9,d3,b5,a A T,c1,c4,h4,c A S,t7,e D O,d R I,i0,c8,f5,b L G,o4,e E B,e F O,b Q A,e B S,l B A,l G B,g D I,u8,e L O,e S S,i Q K,l B T,i7,e I G,z6,h O J,n B D,j T F,l B E,e I O,e I Q,n A T,j A K,j A M,j E F,e B L,l I O,b Q L,c O M,e3,n B B,n B A]), ([P D E R,D2,D3,A8,A0,A2],[a4,a0,a7,a1,a5,a2,a6,h9,m M I,m S B,n A M,n B E,c2,d3,e6,e I O,e I Q,u3,d T B,e G G,j A T,l G B,c S G,z7,e S S,i Q K,d J R,i7,j E M,j A J,c L R,d6,o2,h M Q,g D E,j E J,l F O]),
  ([D3,U2,A0,B4],[a4,a0,a3,a1,a5,a2,a6,a8,h9,m M I,m R I,n A M,m F L,n A S,c2,d T L,d3,h4,d R I,f1,h2,e E B,b Q A,e I B,l G B,u8,n B E,n B F,e S S,i Q K,b T D,i B T,i7,c M E,h K O,c L R,d J R,d K E,h M E,i B O,m4,f A S,g F F,g Q M,i A M]), ([A2,E0,L0,F6,A0,N F K M,N A K L],[a0,a3,a7,a1,a5,a2,a6,j9,m S B,m S O,e6,d2,u8,b9,d M T,e G G,d0,c R Q,a9,b Q D,g A S,c S F,d J R,f0,w5,z7,w2,h2,g M J,d B G,i O B,f A K,g L A,g M A,h T O,c M G]),
  ([E6,B4,A0],[a4,a0,a3,a7,a1,a2,a6,w9,j9,m R I,n A M,w8,b8,h3,b9,m4,h1,t7,f2,e0,f0,m1,w2,f B L,g F Q,g G Q,l G R,a E M,b B M,u8,n B I,j S J,c5,l2,u1,n5,i O J,f M D]), ([B4,A0],[a2,a8,n A M,n B J,d R I,c1,n B G,b B G,g4]),
  ([A0],[a4,a0,a3,a7,a1,a2,a6,a8,h9,j9,m R I,m S B,n A M,n B K,b8,h3,c2,i1,b9,c4,h4,h1,t7,f2,a M B,d R I,a I O,m S T,q2,a L J,c F O,b L G,o4,e E B,m4,e B Q,f M A,l G B,f L I,f K R,a M L,f K K,c T J,f3,f0,m Q O,m1,w2,q3,f B L,g G Q,j R G,l G R,a E M,b I K,l3,f L A,f M D,n B I,j S J,l E J,f1,c5,a T I,l2,n8,n9,h A I,h B D,f M O,f8,i L E,m R T,a K O,d B G,d0,i O B,w5]), ([M0,M5,N G I Q,K0,F7,G4],[a4,a0,a3,a5,a6,d G L,d J R,h3,c T T,h4,q3,h K D,b M D,h B A,h D J,d I R,c S B,i F L]),
  ([U7,N F I Q,A8,G5,E8,Q5,K0,M6,M5],[a4,a0,a7,a5,i F M,b8,b K K,g O T,h D J,e0,h D R,h D S,g J K,q9,c I R]), ([G4,E8,A5,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,w8,b8,h3,c A S,b5,h4,b9,y9,h1,t7,e D O,e0,m A S,b M D,f0,m Q O,m E M,f K S,m1,q3,h D S,e E B,f B L,g J F,j R G,l G R,l K K,c D I,d O L,e F A,f L A,f L D,j S D,j S G,j S L,l E J,m7,b E M,c T T,d F O,n B M,l A Q,b E L,f D E,n B O,c R L,c S G,i L S,h D G,a L E,i F E,a L B,d A R,c G B,h B E]),
  ([M6,E8,B1,E1,J1,B5],[a1,a2,a6,j R F,a9,f K S,m4,l G O]), ([M9,N F O Q,U3,B5,Q5,P D E G,U1,N G L R,N D E F,N E J M,M5,A5,N I O Q],[a4,a0,a7,a1,c7,f1,d A R,b8,b1,e6,i F K,e0,c I F,c R L,g K F,j I B,g Q E,e F A,h E O,g J A,d B M]),
  ([A4,M5,N G L R,E1,A5,N B K L,M0,B5,P D E G,U1,N E J M,R3,N E G M,N G M Q,N F G M,E0,G0,N L M S],[a4,a0,a3,a1,a5,a2,c7,b F L,d F Q,n9,x6,d K O,l D S,b1,b5,i I M,f E F,f B M,d I S,f D E,l A S,l E O,m5,b F S,c R T,i I L,n B S,h B E,h O A,c G B,d L E,i A E,g J A,d O L]), ([G7,N L M S,G0,N E G M,N G M Q,N B K L,N F G M,N G M R,N D E F,A5,N G L R,R3],[a4,a0,a1,a5,a2,c7,d K O,c S J,d D O,d3,m3,l0,b F G,z9,i A D,i L T,j I E,f E F,t1,c R S,l6,h B E,j I D,i I K,e G A,d A S,l D Q])
]
private def rsA24 : List (List Lit × List Cid) := [
  ([N E G L,A8,A5,M0,B5,G0,U5,B8,G3,K0,N D K M,E1],[a4,a0,a7,a1,a5,a2,c O A,c S F,d G M,h3,w3,u7,d3,e6,b5,a E Q,h D G,q3,h M A,z9,h D M,a S T,b F J,d F Q,f E D,f E F,g5,f D E,j R E,l A M,l A Q,l A R,c R R,y5,a S B,b K Q,n D A,l E Q,n B T]), ([N E J M,M5,B5,B9,Q5,P E L M,J1,Y2,N D E G,N D E F,F7,N F G R,A4,E0,A3],[a4,a0,a3,a1,a5,a2,c7,b B B,n9,c R J,b1,f E F,a G T,l A S,l D O,l E O,b F S,d I S,b A O,c M Q,i F I,j2,c M S,g Q A,j S G,h E E,e F A,g J A,l E R,d B M,i I S]),
  ([D9,A3,F9,N F J M,E8,M9,A4,E0,B5,J1,A8,Y2,Q5,J8,K0],[a4,a0,a7,a5,a2,f L O,g O T,b8,h D J,g J K,e0,c I Q,h D S,j G F,c S M,x9,l E O,e E R,f L D,l K M]), ([N J K S,B9,B5,Q5,J1,Y2,N D E G,N D E F,F7,N E J M,A4,E0,A3,U1,B1],[a7,a1,l E O,c R I,l E Q,n8,j S M,l A S,i F F,c O E,b F T,a T G,n D D]),
  ([M9,Q5,B5,A8,F9,E8,J1,A4,K0,G0,L5,U7,M0,A5],[a4,a0,a7,a1,a5,a2,a O J,f1,b8,h3,b K J,u7,b5,c5,h D L,e0,q3,b E S,q0,h D S,h B A,h B D,f D E,n8,d J S,g Q K,h D M,h D R,j R E,c J B,y5,e D G,a D B,j S O,n D E,n D F,e L I,e R D,f L D,g J K,c S M,l K M,c I Q,x9,j F R,e E R]), ([A4,A8,K0,E6,E8,A5],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n B Q,w8,d T O,b8,h3,a I O,b9,e0,q3,a F B,f0,h D S,d G S,h6,m1,u7,e D D,h B B,f J S,f B M,l G O,l G S,o3,f K S,f L A,j R F,j R G,j S D,m7,n D B,h B A,n D G,a K I,q9,f E F,h D J,l D O,l E Q,d I S,i F K,i F L,b G F,c S D,d L M,l A L]),
  ([E3,J5,A1,N B K L,K1,A5,P F O R,W9,F7,G5],[a7,a1,a5,a2,h B E,q9,t1,f E D,i A S,o7,j R E,n8,g L F,g L L,h G M,e O S]), ([J5,W9,A8,Y2,N B K L,W7,A5,A1,K1,P F O R,E8,F7,G5],[a7,a1,a2,n D J,f1,c I Q,h B D,g J K,n8,e L F,j R E]),
  ([N J K S,W7,A8,E8,K0,D8,A1,F9,G0,A5,K1,P F O R,B8],[a4,a0,a3,a7,a5,l D M,l D Q,b8,h3,h6,d I Q,g8,e0,q3,h D Q,h D S,l E M,n D K,y5,f B O,l E R,i I T,g O T,h D J,g J K,q9,c I Q]), ([A8,K0,E8,A5,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n B Q,n D I,w8,d T O,b8,h3,a I O,u3,b9,m3,m4,l0,e F L,e0,q3,a F B,d I O,f0,h D S,f J T,h6,e D E,l J G,f L A,j S D,j S E,j S F,a9,j S M,m7,e E O,b E K,c K D,d I R,n D B,h0,l D I,h B A,e G A,c0,h B G,n D L,e L I,f E F,g J K,q9,c I Q]),
  ([P J K S,N E K Q,M3,M0,G0,N I M Q,F7,I8,F9,P K Q T,E8],[a0,a3,a7,a1,a5,a2,d G S,d3,e L I,f E F,f L D,z9,a M F,c A O,l K M,c S F,c T I,e E M,y5,f M F,a I K,g L G,j2,d B G,v7,g B A,y7]), ([I9,Y2,I1,B5,M3,N B K L,P E I L,A1,E8,Q5,A4,N J K S,M5,F7],[a3,a2,n9,a M F,c S M,a I O,g O T,l E O,f M B,j2,c T K,v7,y7,i K D,d B J,g L G,g L K,h G Q,e O S]),
  ([J5,P A B F,Q5,M5,A7,D1,P B E F,L5,N F K Q],[a4,a0,a7,a1,b8,h3,j R E,e0,a E M,l2,b R M,j G L,g M L,b R L,h A G,d G D,e O D,j G B,d G A,e J R]), ([Y2,Q5,B5,A7,M0,A1,N J K S,G0,L5,E8,P F G O,E5,K0,M3,A4],[a4,a0,a3,a7,a1,a5,a2,e A D,e A J,b8,h3,b1,d G S,u7,l A S,e0,q3,g J A,l E Q,c O G,h D S,n D Q,g T E,h D J,f M M,c K A,i F J,i F L,a G S,l1,d0,j2,c G S,h A T,h D F,a B G,e O F,n D R,d G D,g Q E,y5,g Q D,j K S,l E R,i G T,d E E,a R B,h E L,h E Q,j G G,z3,g Q B,h A G]),
  ([V1,U3,Q5,V4,A7,O9,N B K L,F2,L5,P F G O,E6,R2],[a4,a0,a7,a5,b8,f D I,e0,j F J,j F S,w3,d E E,h B A,h E Q,c I I,g Q E,g K E]), ([U3,P B F K,A4,P B E G,P K S T,N G O R,K0,A7,O9,F2,L5,P F G O,E6,R2],[a4,a0,a3,a7,a1,a5,a8,d K K,w8,b8,h3,b R I,f6,e6,f D G,e0,e A M,q3,y3,v7,h A T,f B M,d G D,n D T,j8,h E A,a J F,g T B,c G S,c S L,e O F,g Q D,j K R,h E M])
]
private def rsA25 : List (List Lit × List Cid) := [
  ([N E J M,Y3,A1,B5,P B E G,M0,A4,N J K S,K0,A7,L5,P F G O,E6,R2],[a4,a0,a3,a1,a5,a2,c O L,c S R,d I E,i J A,d T O,e A D,e A J,l D Q,h3,b1,l A S,l A T,e G I,g T E,f B O,g8,q3,g J A,n D I,f M M,i I T,d A L,i I Q,d0,h A T,n E A,z3,l E O,c T K,d G F,d G M,h A F,j G G,h B A,g Q B,c I I,g K T,g L I,e O S,h G T]), ([D9,M3,B5,S6,N I O Q,P B E G,N J K S,A4,M0,A1,K0,E8,N F K M],[a4,a0,a3,a7,a1,a5,a2,b Q S,h B L,b8,h3,d3,h D J,a I O,o7,e0,q3,z9,f M B,f M M,h8,h D S,c S F,h D K,c I K,c S M,a I K,l E O,c T K,h G Q,i G R,e O S,g K S,g L K,d0,d B J,w5,i K D]),
  ([K0,E8,E6,A5],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n B Q,n D M,w8,d T O,b8,h3,b1,a I O,b9,j3,f8,c T R,t8,c T T,e0,q3,f0,f2,h D S,u7,e D E,c5,l J G,f L A,j S F,j S G,n B R,l0,e F A,o8,f B M,g G R,l G O,g J A,f K S,o7,d Q F,j R B,m5,f M B,e E R,n D O,d Q J,l A S,l E Q,d A K,n D S,h B G,n E D,n9,i F J,n E B,g T E,d0,l E R,f M M,h A T,n E A,y5,d G D,z3,l E O,j G B,d D R,d G M,f D I,h A G,h B A,d G A,c I I,h G R,g K T,e O S]), ([E8,A5,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n E E,w8,d T O,b8,b5,a I O,u3,b9,m Q O,e0,a I M,d I O,f0,e E E,e G A,h6,u7,e D E,e O Q,f O M,f O L,l J G,a B R,y5,m3,l0,f L A,f L E,j S E,j S F,e E O,b E K,c K D,t8,u0,h0,g K G,f D E,c I Q,q9,f E D,f E F,g K T,j R E,l E M,c I G,n8,i M K,g L M,f F D]),
  ([I4,M7,F6,B4,P G K Q,P B E Q,A1,B5,L2,E0],[a0,a3,a1,a5,i J M,i R L,c9,e6,b5,e M S,f G D,c8,g J R,a L D,c K G,d0,h R R,e9,f8,g A A,m9,e5]), ([D0,D1,P E Q S,P G K Q,A7,P M O T,E1,P D I O,O0,L9],[c7,f S O,l J G,l J D,f S Q,e O A,i A A,h F Q]),
  ([F7,O0,A1,P M O T,E1,V3,B4,A5,G5,R7],[a0,a3,a1,a2,a6,c7,c G R,m F L,g T Q,c9,f6,d3,b5,i1,b9,l J G,q9,c G G,c8,n6,h K F,f1,c5,d9,t8,d7,m5,j S F,g E A,e T G,i S F,i T S,j T T,l I S,n E I,a G S,c J L,l1,c G S,a D L,a D M,e L B,c K O,i G L,j L J,j Q J,e K R,j T I,i L Q,h G J,e O G]), ([P G K Q,D1,P E Q S,D0,A5,E1,O0,N B E Q,B4,G0,E9,J9,A1],[a4,a0,a3,a7,a1,a2,c2,d I J,d E K,h6,e D E,c9,b5,i1,b K B,c8,g B O,b T K,o7,y5,h F S,t5,h K R,f1,c5,d9,h F R,d7,l2,h G D,n E I,f S R,c G G,h A E]),
  ([D5,N G K Q,A5,G5,O0,B4,E9,N B E Q,A1],[a0,a3,a1,a2,h F S,b5,g E A,t5,j T T,f1,t8,d9]), ([D1,P F O R,G0,F9,A1,A5,B4,J0,E4,V3,O0,E9,P E Q S,D0,E1,J9,U8,P E K R],[a4,a0,a3,a7,a1,a6,c7,b D L,e M S,b8,d I J,d E K,h6,e D E,b5,u3,b D M,n E K,e0,l J G,n E J,d I O,a J B,n E L,e M B,c O O,j R A,j R B,m5,b M M,b E K,c K D,c O R,t8,b M L,h0,g K M,d9,b O B,i2,t1,e E O,h A B,g E I,b B L,i A S,g F T,y5,h G A,j R E,g L F,n8]),
  ([G7,F2,L2,G0,F9,A5,E1,J9,B4],[a0,a3,a7,a1,a5,a6,c7,d E K,h6,e D E,c9,d3,b5,h1,m4,c F K,m3,l0,e G A,l J G,c8,b R Q,c F I,b O D,o2,n E J,e T M,g E M,i J M,i O K,i R L,j A A,f G D,a L D,h S R,d0,c G J,n E M,a B I,g J Q,g J R,c I D,c J A,c K D,h S G,m5,j S F,c5,f O B,j T T,h F Q,n E G]), ([O0,A4,L2,P M O T,E1,B4,A5,G5,R7,F2],[a6,c7,b O D,e G A,n E J,g E K,w0,b M I]),
  ([D5,I4,S0,A1,S6,E6],[a4,a0,a3,a7,a1,a2,a6,d T Q,b8,g E A,g E D,b9,e0,b T K,f0,u7,y5,l L K,g E G]), ([I4,A1,B5,E6,A5,L2,A4],[a4,a3,a7,a1,a5,a6,i K G,g E K,w8,i F S,b9,e D R,f0,u7,g F R,l G O,b B L,f E R,n E R,h K K,o7,j R F,c5,f M B,d D R,n5]),
  ([L5,D1,F9,R4,L2,A4,N F K M,G0,F2,I6,R3,Y2,E5],[a3,a7,a1,a6,b O T,l2,m5,h1,j R E,e E R,j R F,y5,c O A,o8,d D R,l K M,i E J,i E L,j F J,l E O,l1,j M F,e K D]), ([Q8,E0,Y9,N D E G,I8,O1,N F K M,D5,P E F S,D1,N B E K,J0],[a3,a2,c S E,c J L,l1,a D T,a D M,u9,e L B,i G M,i E J,j Q J,c J O,j T K])
]
private def rsA26 : List (List Lit × List Cid) := [
  ([E0,I6,L6,O1,J5,S6,Y9,N D E G,I8,N F K M,D5,D1],[a4,a0,a2,h3,z8,e T E,i S E,j S A,b A A,d7,e L T,n F A,f S O,f S R,l A A,o8]), ([F2,L2,A5,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n E F,w8,d T O,d T Q,f6,d3,e6,b5,b9,h1,e G A,m F L,n6,g S Q,f0,d E K,h6,u7,e D E,n E O,g F R,g G R,l G O,n E Q,n E S,d I S,c G R,q9,h K F,f1,c5,d9,u1,l2,n E T,b Q S,g E A,g E D,b Q R,b T K,l I S,f I B,y5,n F B,e D R,l J S,l K L,l L K,b Q T,l D E,b R F,f I E]),
  ([Q8,P E F R,P J R S,P E F S,J0],[a3,a5,c J L,d0,a D L,f D S,g S L,b I I]), ([D5,P J R S,O3,R7,R4,S6,B4,A5,B8,B3,B0,I1,P K Q T,G5],[a4,a0,a3,a1,a5,a2,a6,h3,e6,b5,z8,e T D,j1,i S E,b9,b B M,b A A,n F E,l Q R,f E Q,e9,f S A,f8,h K K,f T R,l A I,c5,e5,d A I,m9,f T F,e L S,h A A,h B I,c G I,i A F]),
  ([I6,D0,O3,R7,R4,P K S T,B4,S8,F6,B8,A5,U5],[a4,a0,a3,a1,d A I,h3,j3,f8,c T T,d A B,f T F,b B M,f2,j S G,a R O,c5,m J B,g A A,e5,m9,e M B,h A A,h B I,c G I,i A F]), ([F5,G3,K0,P F Q R,O3,A5,P K S T,S8,L0,G5,I9],[a4,a0,a3,a7,a1,a5,c7,f1,c G B,b8,b5,c A R,q9,j5,h T B,e0,f E T,f F B,b A D,i S Q,j S G,i A K,c K E,h D O,g J L]),
  ([L7,K0,R7,B4,A5,F6,G5,B3,B0,B1,E1,J3],[a4,a0,a3,a1,a5,a2,a6,c7,m F L,c B D,g F Q,g J F,l F L,b8,h3,b5,b M I,e D R,e F R,c A M,d O L,e F A,b B M,b L B,m7,l J S,l K E,l K L,e B A,n F I,n F F,d9,j R G,c T T,n F G,j S G,l1,d0,b R E,i S F,j B E,g9,b R F,f E A,h J T,b I J]), ([Q8,I1,B3,E1,N F K M,L0,F6,A5,O3,B4],[a4,a0,a3,a7,a1,a5,a2,a6,m F L,d E I,y4,l1,d0,d F O,c K R,f6,a L R,v7,g9,j S G,n6,a L G,c Q E,e T G,i S F,m J B,j2,c5,j K Q,j L T,t6,f E A,e M B,e K B,e K T,j Q D,n5,j1,l K D,l2,e D O,i E J,j R F,c J O]),
  ([M7,B0,B3,D0,R4,O3,A5,R7,F6,B4,G5],[a4,a0,a3,a7,a1,a5,a6,c7,m J B,b R B,h3,e6,b5,b9,f E T,b R A,b B M,e9,f S A,j5,h K K,g A A,l A I,f1,c5,e5,d9,f8,d A I,m9,e M B,n5,h A A,h B I,h B J,l2,c G I,i E L,i A F,c Q A,f T F,l A G,l L M,e D O]), ([L2,A5,E6],[a4,a0,a3,a7,a1,a6,c7,n E F,n F D,w8,h3,b5,b9,m F L,m Q O,f0,d E K,h6,m1,u7,e D D,e D E,g F Q,g G Q,g J F,l F L,l J G,b B M,d O L,e F A,n F J,n F K,n F L,n2,j S D,j S G,a9,x9,m7,c T T,d S Q,d9,l K K,n F I]),
  ([B0,F5,E1,B3,K0,O3,A5,L0,G5,I9,W7,J1],[a4,a3,a1,a6,c7,g J F,e A I,l D I,b9,d O L,d L G,j S D,l K K,m7,n F I]), ([O3,L0,E1,B3,A5,F9,G5,J1,U3,J3,B4],[a4,a0,a3,a7,a1,a6,c O I,m F L,e A G,b8,c2,b5,j S G,b9,e0,b E M,c K E,c T T,j S D,b E L,g J L,g J R,g K A,d9,b M L,a B B,f1,c I A,j5,t5,h A B,e R F,a B J,i O L,e O Q,h D O,m O S,g2,h O D,n F O,d O G,d O I,l D Q,l K I,e S F]),
  ([Y0,Y4,N J L R,K0,A5,G0,N L M S],[a4,a0,a3,a7,a1,c7,b8,c K D,d I S,b5,e0,l D S,g J L,m3,h D O,i A J]), ([F5,N D E L,F2,E0,E1,J1,K0,A5,G0,I4,P K S T,L0],[a4,a0,a3,a7,a1,a5,a2,c7,f1,t1,b8,b1,d I J,h6,e0,j S D,j5,m7,f F B,i S M,i S Q,n F R,j S F,l0,i S R,l G M,h M I,i S L,d L E,m5]),
  ([K0,P K S T,G0,A1,L0,B4,U3,D0,E1,J1,A5],[a4,a0,a3,a7,a1,a5,c7,c O I,d K L,b8,b1,b R I,m1,u7,e6,b5,e0,e A M,c O K,g J F,e9,a9,h8,h D K,n F S,d9,g S T,f8,t8,o8,f2,j S F,c5,l0,f B M,g F R,l G M,i E L,i E O,l2,d B E,n5,m9,e L T,t4,g Q A,i S M,i S R,l D B,h E F,d A K,d E E,i K A]), ([P B K M,L0,B4,E1,J1,B3,B1],[a0,a3,a1,a6,c7,a K B,e O Q,f O L,b5,j S M,b9,a K A,l0,a J L,j S F,a J K,c K D,h A D,g J R,a B J])
]
private def rsA27 : List (List Lit × List Cid) := [
  ([L5,E4,N K S T,F9,I4,G0,A1,P B E K],[a4,a0,a3,a7,a1,e A D,b8,d I J,f M B,e0,j R A,i K F,o4,y5,l K M]), ([D5,D1,P E Q S,P M O T,E1,F0,E9],[f J A,h F S,l J D,e O A]),
  ([Y0,N I Q R,N K S T,I4,F9,G0,P E Q S,E1,L0,A5,K0,B4,J0],[a4,a0,a3,a7,a1,c7,b8,c2,b E K,c K D,c O R,t8,h6,e D E,b5,e F A,e0,h0,g J L,g J R,g K M,g K O,h D O,i2,c I Q,h A B,t5,n G D,n G B,g E M,l K I,h R D,d L K]), ([L5,N K S T,I4,G0,F9,F2,E5],[a4,a0,a7,a1,e A F,b8,m1,m5,c A O,e0,b M Q,e E R,e E M,l K M,g E G,y5]),
  ([L0,J1,E6,A5,D0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c7,n E F,n F M,w8,d T O,d T S,b8,b1,e6,b5,b9,b R I,c O I,e0,q2,e A M,e9,f0,c O K,j7,y3,d R B,a9,h6,n G A,n F Q,e F A,g J A,n F T,c A G,e D K,e T L,g A F,i T T,d B E,n G E,j S F,n G F,l0,z8,b O Q,l G M,b A A,g E T,f E R,y5,j5,h K K,f1,c5,d9,f8,o8,m9,f S R,e L T,l2,n5]), ([J1,D0,A5,E6],[a4,a0,a3,a1,a2,a6,c7,n E F,n F M,n G G,w8,d T O,d T Q,b8,b1,c2,f9,b5,b9,q2,e A M,e A O,b B T,f0,f A E,g F J,g F K,i R Q,j A E,a E B,e G A,m3,l0,g F L,b O D,j S F,c K D,g J L,g J R,n E M]),
  ([P E K L,D0,A5,G0,F9,B4,E1,J9,M7,E0,B5],[a4,a0,a3,a7,a1,a5,a2,c7,m J B,b8,h3,b1,c2,h6,e D D,e D E,e6,b5,e0,b B M,f A E,g F J,g F K,i R Q,l J G,e9,j A G,a E B,e G A,m3,l0,g A A,f G D,g F L,g F T,b O D,e5,y5,h S Q,c G J,f J B,n E M,t5,m9,f1,f8,d9]), ([D0,A5,E6],[a4,a0,a3,a7,a1,a5,a6,c7,n E F,n F M,n G I,w8,d T O,d T Q,b8,b1,c9,e6,b5,b9,m J B,q2,e A M,e A Q,b J R,e9,f0,l J F,b J Q,h6,n G J,f E T,g A A,j5,h K K,e5,f1,c5,d9,f8,o8,m9,j F J,e M B,l2,n5]),
  ([M7,I4,E1,P M O T,P B E F,D1,Q9],[a4,a0,a7,a2,c7,b G O,b8,l J G,x4,e0,i S F,e K A,e L B,i E K,j Q K]), ([A5,E6],[a4,a0,a3,a7,a1,a5,a6,a8,c7,n E F,n F M,n G K,d G R,w8,d T O,b8,b1,c K R,f6,b9,m F L,b R I,c O I,y4,l1,d0,u0,d F O,g S R,e0,q2,e A M,n6,f0,y3,d R D,v7,g9,a G R,a L G,j2,c Q E,c Q G,c Q J,c G S,c5,n G L,b G Q,v9,j S F,j S G,l0,e F A,f B M,f O L,g G R,l G M,g J A,g O S,g Q D,g Q L,h D O,i E K,t6,g2,a K O,e J T,e K B,a L T,j G L,j K O,j K R,y5,n G F,h E L,j K S,e S F,d E E,l A S,i G T,f7]),
  ([F0,I1,G0,N D J M,P G O Q,I4,F1,A1,A4,A2,E9],[a4,a0,a7,a1,e J L,g L B,b8,l A S,f A J,e0,c M B,b A M,i K F,h R I,y5,g E T]), ([B6,A8,E6,J2],[a0,a7,h L J,h K O,n8]),
  ([E9,F0,G0,I4,A2,B5,J1,U3,A8,E5,Q5],[a4,a0,a7,a1,c7,e J K,g O R,b8,b1,b R I,d3,j S F,o7,e0,h O E,h O F,l0,g Q L,i7,c L K,j S G,e F A,g J A,n G O,d K F]), ([E0,I4,J1,E5,B5,E6],[a4,a0,a3,a7,a1,a5,a6,a8,c7,n G M,w8,b8,b1,c K R,d3,e6,j S F,a9,b J E,d2,e0,l0,f0,d0,b A M,f B K,g E K,u7,e9,g M I,f B M,g F R,g O Q,g Q L,i E O,i7,d B E,c L Q,n3,h2,n G Q,n G R,c M F,g Q J,h L D,a D I,e G L,e G O,e G Q,i K F,i S M,i S R,y5,e D K,h M G,h M J,j B K,c I T,l B D,j S G,c J E,e F A,g J A,i S S,d K F,h Q F]),
  ([I4,B5,E6,J1,E5],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n G M,n G S,w8,b8,i1,b J E,d2,c B J,m4,e D R,e A M,f0,d0,e F S,i F S,i K G,u7,a R Q,e G L,g F R,l G O,b B L,n E R,o7,j R F,f A J,g A R,d J S,g M A,z7,c M J,h2,h Q L,g L A]), ([N A E K,Q9,A4,L2,I8,F9,G0,B5,N F K Q,P D L M,R4,A2,B9],[a5,z3,g M T,g L A,d2,h Q K,h Q L,c R M,y5,c J K,l K M,l E O,g A D])
]
private def rsA28 : List (List Lit × List Cid) := [
  ([N B D J,N D F L,L2,I8,F9,A4,G0,B5,P E F L,A1,I1,R4,A2,B9,N D J L],[a0,a3,a7,a1,a2,a F Q,a G M,g T F,d B G,f6,e6,i1,g E A,c Q E,a F T,c M G,l1,a J F,j R F,e9,a R Q,c Q A,g A R,i E L,n I A,f A J,i K B,i K D,d S J,c Q O,l K M,l E O,g A D]), ([B9,P E F L,B5,A1,I1,A4,L2,A2,F0,I8,F9,G0,R4,N D J L,N A K L],[g M J,n I B,e J L,g L B,l E O,f A J,d B J,i K D]),
  ([L5,F0,F7,A2,R4,A4,L2,B5,F9,G0,N A K L,Y2,F2,E5],[a4,a0,a3,a1,a5,a2,c7,e A D,f6,m5,j R F,g M I,d2,e G I,e G A,e E R,c O A,a M E,d0,w5,n I D,h2,h K D,c Q A,d J S,a J F,l E O,b A G,e J L,i6,m E S,e G O]), ([F0,F7,J1,E1,A2,L2,B5,F9,G0,Y2,E5],[a4,a0,a3,a7,a1,a5,a2,a6,c7,x9,h3,u7,c M T,j S F,d2,e G I,l0,d0,f B M,g F R,l G O,e9,a E M,n I E,e J K,f T S,i E B,i S L,c Q E,e I R,e G O,j E Q,m E S,l J S,a9,e D R]),
  ([D5,S0,A2,G0,J9,F7,P K Q T,S6,J1],[a7,a5,a2,b Q Q,u7,e T E,g E D,j E Q,b T K,g L R,l L K,e I R,y5,c M G,i E E]), ([L7,B5,N A K L,A1,L0,E6,B6,Y2,F7,S6,J1],[a3,a7,a1,a5,a6,n G M,d E S,d F A,d E M,e D R,d2,h L K,d0,u7,l J S,n I G,d F F,h R B,j R F,c M J,c O A,d D R,g M A,w5,n G Q,f A J,h2,i K D,g M J,d B J]),
  ([P K S T,F1,F7,I9,G6,M0,R4,P J K S,V1],[a0,a2,g A D,e T J,e5,m E T]), ([I6,L5,F9,F7,G6,M0,R4,P J K S,B4,A2,N A K L,A4,N F K M,F2,G0,E5],[a4,a0,a3,a7,a1,a5,o8,c G R,c O I,m F L,d S M,e A F,h2,b K J,f6,e6,m5,d2,g M J,n6,e E R,d0,d B G,n E T,n I E,e9,z4,i E L,g M K,c L T,n I J,h R A,c A O,l K M,d T D,d S J,g B A]),
  ([L5,P J K S,M0,E6,B6,F7,B4,A4,F2,E5],[a0,a7,a1,a2,n G M,d E S,d E T,m F L,b J B,d E Q,d3,m5,a M A,f0,e E R,u7,f B M,g F R,g G R,a E M,n I K,h K D,n G Q,n8,c L Q,j R E,i7,y5,e T J,l K M]), ([B5,E5,B4,E6,J1],[a4,a0,a3,a7,a1,a5,a2,a6,c7,m F L,n G M,n G T,w8,d T O,h3,f6,d3,e6,j S F,b J E,d2,a T J,c O I,n6,l0,f0,d0,x9,u7,n I F,e9,e G A,f B M,g F R,l G O,a L T,a E M,n I I,a9,l E O,n I L,e T E,f T S,i7,e5,m E T]),
  ([E5,B4,J1,E6],[a4,a0,a3,a7,a1,a5,a6,c7,m F L,n G M,n I M,w8,b8,h3,d3,b5,b J E,y9,h1,e0,f0,m1,f B L,g F Q,g J F,g O Q,b B M,e F A,j S G,b E M,c T T,b E L,e I S,c L E,q9,j5,g Q L,e G M,i7,y1,c L K,h M M]), ([K2,Y0,A2,I4,A1,F9,G0],[a4,a0,a3,a7,a1,a5,b8,d3,e G L,e G O,e0,i K F,i S M,y5,l D T,f B O,i S S,g8,g O Q,g Q L,h Q B,i7,c L J]),
  ([B4,J1,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,m F L,n G M,n I O,d T O,b8,b1,b5,b9,b E K,b J D,c O R,t8,d I R,d I S,e0,f0,j S D,h0,b F I,e I S,l D I,h6,w0,g6,d O D,e G A,q9,t5,b A M,n I Q,h8,j5,b B L,f A E,i R Q,g F T,a E B,g L B,e I K,y5,g K M,h S Q,i2,g T I]), ([Y0,M9,A2],[a0,a3,a1,b E K,t8,b5,h0,e I S,g6]),
  ([J1,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n G M,n I R,w8,b8,b9,a A T,e G I,e0,f0,e L I,e L K,h6,u7,q9,n I S,j S F,l0,f B M,l E Q,g O T,n9]), ([N E S T,I8,Y9,B1,E1,M6,D5],[a2,a6,z8,j E Q,j F D,l J S,j T K,e D R])
]
private def rsA29 : List (List Lit × List Cid) := [
  ([A1,A4,M6,P D L M,A8,A2,Y9,E1,G0,J9],[a0,a7,a1,a5,a2,a6,m1,u7,e D E,b5,g J F,l G O,h1,j R F,g E A,g E D,b T K,l I S,y5,n J A,e I R,i D L,i E E,l D F,l L K,e D R]), ([A4,F7,A2,E1,G0,J9,M7],[a0,a3,a7,a1,a5,a2,a6,c7,b Q B,m J B,h6,m1,u7,e D D,d3,e6,b5,d2,e G I,e G M,b R T,g F R,l G O,l G S,o3,d0,q9,b S K,b R B,e T G,e9,b S J,b Q R,i7,g L R,g A A,f S A,f R T,c M G,e5,n3,m E T,h2,c L E,h K T,n J B,e F A,e G A,j I F,l A G,l A I,e D O,c L T,l K D,i E A,j E R,e I R]),
  ([B0,M6,M7,B3,E1,X7,O0,F1,A8,G6,A2,N G J R],[a5,a2,a6,c7,g F Q,l A G,l A I,h K T,e D O,c L T,j I E,l K D,l L M,j E R,i E A,e I R]), ([M6,X7,O0,A2,B1,E1,E5,P M O T,M7,B3],[a0,a3,a1,a5,a2,c7,m J B,c9,d3,e6,b5,d2,l J G,e G M,c8,d0,b R B,e T G,i T S,e9,b R A,i7,e I L,g A A,f S A,z6,e5,n3,h2,h R Q,n J E,j T I,b O D,e G A,j G A,z8,g E A,j T T,l I S,h R R,j F D,j G T,e I R,i D R]),
  ([F7,E5,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n G M,n I T,w8,d T Q,d3,e6,b J E,e G I,d2,m J B,f0,d0,e G M,h6,m1,u7,e D E,n J D,e9,q9,l J G,l0,e T G,g A A,i7,e5,n3,h2,g6,h K D,n J F,n8,c L Q,m E T,h L J,j F E,i E D,e I R]), ([N D E S,E5,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n G M,n I T,n J G,w8,d T Q,b8,d3,e6,b5,b J E,u3,d2,e0,f0,d0,b A M,h6,m1,u7,e D E,e9,a S T,l J G,e T G,g A A,i E D,i T S,i7,e5,t5,a O I,n3,h2,g6,c L E,h L I,h R Q,n G Q,a G J,c L Q,c M G,n J F,b M S,l0,e E O,g B T,n J B,c L T,e F A,i E A,j I F]),
  ([E5,E6],[a4,a0,a3,a7,a1,a5,a2,a6,c7,n G M,n I T,n J G,n J I,w8,d T S,b8,d3,e6,b J E,d2,m J B,e I R,e0,f0,d0,e G M,j E R,b A M,h6,m1,u7,e D D,e D E,e9,c A F,h8,j F E,l J G,e D J,b B L,e T G,g A A,g E I,j5,i7,e5,o3,n3,l0,h2,g6,z7,n J F,n8,c L Q,h L A]), ([E6],[a4,a0,a3,a7,a1,a5,a6,c7,n G M,n I T,n J J,w8,h3,b9,m J B,n I S,f0,e G M,h6,e D E,j5,t5,l J G,b B M,i E D,j F E,e I R]),
  ([N D E O,E1,A2],[a4,a0,a3,a7,a1,a5,a2,a6,c7,c6,c2,c9,d3,e6,d2,u3,b9,j0,e S Q,g D D,g D E,g D F,h O M,i G B,c8,d0,i7,c B A,m1,e E E,b O A,e E J,c M E,h K R,e9,z6,c A T,b M T,e E O,g D T,c L K,f T I,h O L,y9,b M F,g D L,e5,j F I,m7,j T O,n3,e F A,h2,g F E,l G L,h K O,h O K,d K B,l B L,c L S,h Q J,h R J,f A R,g Q M]), ([E1,A2],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c7,c6,n J L,b1,c2,f9,d3,e6,d2,u3,b9,c1,e S Q,g D D,g D E,i G E,i G K,e I F,e I I,e I J,i0,d0,i7,m1,b O A,e G K,e G T,i K S,i T I,b L J,e9,b M T,e E O,x1,e B E,e B I,f T I,b M F,i T K,c L K,j D E,e5,m7,j T A,n3,i T L,l B B,e F A,h2,c L S,i T M,l G J,z7,n7,d K B]),
  ([D7,J2,A2,A8,O1],[a4,a0,a1,a5,a2,a6,a8,c7,c6,n J M,b1,c2,f9,c9,y3,c1,b T G,d R O,i0,l F F,u4,c8,b B A,b T F,b M I,a Q S,b A T,m7,e G T,l F Q,h L L,h L M,g E S,i T J,j A B,d J J,d J S,d K B,e B O,e I I,e I L,i D O,h Q J,h S J,h S L,e I R,e B J,h4,j F G,o4]), ([U1,N D E O,J2,A1,B0,A2,F3],[a4,a0,a5,a2,c6,b1,c2,g J A,d J R,h M Q,e I D,i S T,i T G,l G J,h Q J,d K B]),
  ([B0,J2,O1,A8,A2,A1],[a4,a0,a5,a2,a6,a8,c7,c6,n J O,c F A,b1,f9,c1,c E S,g J A,f5,g E R,h4,l7,j7,f B T,g G G,g Q R,n J Q,z7,h L M,m B F,e I D,b M M,i T F,m7]), ([R2,B5,A2,A8,O1],[a4,a0,a5,a2,c6,h L M,b1,c1,e I A,f5,i K R,l7,z7]),
  ([I3,U1,F1,B5,U7,A2],[a4,a0,a3,a5,a2,a6,a8,c7,c6,b1,e I A,e I B,e I D,b9,c1,i K L,i K R,d I I,i S T,f5,d J S,i T E,l7,l G I,h K K,l0,c L J,j S T]), ([N E M S,E0,E5,F6],[a4,a0,a1,a2,c7,c6,b1,i T B,i S T,j S F,l G I,l0])
]
private def rsA30 : List (List Lit × List Cid) := [
  ([O0,E0,K5,A1,A2,E5,F6,F2,K6],[a4,a0,a1,a5,a2,a8,c6,b O D,j T M,b1,j S F,c1,j R K,i T S,g E T,e I L,l F I,h S I]), ([M0,X4,J2,A2,E4,A1,K5,E5,F2,Y6,U1],[a4,a0,a7,a5,a2,a8,c7,c6,b J B,d J S,d K A,d K B,b1,n8,c1,l J F,f5,n K A,b D E,b D J,e I O,i B M,e F R,g D L,n K B,l0,l G I,g D O,i T R,e I L,h S K,l K Q,g D J,l F I,l I D,g E T,c E J,j R J,o4,e E B,j F F,i D T,e I R]),
  ([M6,B1,A2,A1,J2,B5,D2],[a5,a6,h S L,h M Q,a F J,e I L,e J Q,j A I,i D K,m4]), ([E4,J2,D2,A2,M0,A1,K5,E5,F2,Y6,U1],[d K B,n K D,n7]),
  ([J2,A1,Y6,A2,F1,A8],[a4,a0,a3,a1,a5,a2,a6,c6,c2,f9,c9,b L S,b9,c1,b O E,c8,d I O,h8,a Q S,b I T,e G R,n J O,n J R,a L L,h1,n J S,n J T,x1,n K E,c L J,n K F,b T A,l G J,g E A,g D O,m5,e E R,l J J,l L B,j E O,i D S,e I R]), ([E0,B8,A1,K5,A2,M6,A4],[a4,a0,a1,a5,a2,a6,a8,c6,b1,f9,j T B,c1,g D L,l G I,o9,j A D,j T Q,g D S,e I L,i D M,d O T,h S I,e I R,l F I,j F A,g E T,l I J,j R M,e D O]),
  ([F9,D5,V5,G3,L3,G8,K5,A8,Y7],[a2,c6,l S M,g D J,l B O,e F Q,g E D]), ([B5,L3,K5,S0,A8,D2,M6,G3,V5,A2,Y7,A1],[a4,a0,a1,a5,a2,a8,c6,n J M,c2,f9,j R F,j R M,c1,b S S,g E A,n K J,h S J,j R R,l F S,h L L,g F B,d J J,d J L,l I E,l J E,j E T,i D Q,e I R]),
  ([Y8,B0,A2,K5,N D E O,J3,A8,D2,G2,L3,A1],[a4,a0,a5,a2,a6,c6,b O S,c F A,b8,b1,c1,g E A,c D Q,b K S,g J A,g E T,g F B,h4,d R R,e F D,b L F,h L L,e B S,d J L,h Q I,i D Q,j F G,e I R]), ([P G K Q,N E S T,A3,M2,D2,K5,A1],[h Q D,f R J,j F F,e B R]),
  ([L6,N M S T,A8,D2,B0,G8,N G K Q,M2],[d J L,d S E,h L L,l M A,d R M]), ([U0,N M S T,B0,Q6,R0,K6,G8],[j T R,d R M,o4,l M A]),
  ([D6,N E S T,S0,R0,G8],[a4,a0,a2,a8,c6,c2,j T D,c1,u4,j F A,c E B,c E A]), ([N E S T,B0,G8,Q6,S0,R0,A8,D2,A3,K5,A1,P J M S],[a4,a0,a2,a8,c6,n K R,c2,c1,o4,b L G,j F B,n K M,l M A,n K O,j7,l G T,j E S]),
  ([R5,B0,A1,J3,N D E S,K5,D2],[a4,a0,a2,a6,a8,c6,i D O,h M O,b1,c1,g G G,i0,j7,e B O,g E S]), ([K8,N G K O,D2,A8,V5,G3,A1,B0],[l B J,l G K,h L L,d J I])
]
private def rsA31 : List (List Lit × List Cid) := [
  ([Y7,K6,R0,K5,D2,A8,V5,G3,A1,A2,S0,M6,Y6,R7],[a4,a0,a1,a5,a2,a6,a8,c6,n J M,h S M,f9,l A Q,l B B,n K K,l F Q,b A G,h4,h1,t7,b S B,c D Q,b B J,g D J,e I I,n K L,v8,n K S,e I R,n K T,n L A,g D O,i D M,n K Q]), ([N I O R,D2,K5,A8,V5,A2,R0,A1,M6,Y6,R7],[a4,a0,a1,a5,a2,a6,a8,c7,c6,n J M,f9,b5,d2,b L S,b M F,l0,c1,h K A,b M S,m7,e E O,l A Q,l B B,l F Q,g D L,n K I,b A G,e D R,b B I,n L B,e I L,e I M,b D T,i T O,i T R,j A B,j D O,l F S,l B J,d M R,l I Q,f Q L,j A I,d J J,h M O]),
  ([V9,Y1,A2,A1],[a5,a2,c7,c6,e I K,e I L,c1,i R G,j A D,e F F]), ([Q2,O0],[a4,a0,a6,b L Q,b1,b L R,i0]),
  ([L7,O0],[a6,w0,b M I]), ([O0,M6,A1,K5,A2,E5,Y6,A8],[a4,a0,a1,a2,a6,a8,c7,c6,n L G,b1,b5,b J E,j S T,c1,n L E,h R Q,j T I,b S M,b S L,f Q J,l A D,e F R,g D L,n K I,j T M,c E S,h S I,t7,l F I,j R M,g E T]),
  ([A1,Y6,A8,A2,F1],[a0,a3,a1,a5,a2,a6,a8,c7,n K G,c9,b9,c L Q,c L R,c L S,c8,a Q L,b J A,z6,a G B,n L I,c M D,b M F,n L D,m7,e I D,l A Q,l B B,b A G,b B I]), ([I3,W6,O3,D6,F1,A2],[a4,a0,a3,a5,a2,a6,a8,c7,c6,c2,e I B,e I D,b9,c E O,c1,i Q I,f5,i T E,l7,j T A,h K K,c L K]),
  ([W6,F6,A2,A8,K6,F1,Y6],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,o6,n L J,b1,c9,b9,c1,e F A,e F S,e G A,c8,n L K,l F K,z6,x1,y9,c L K,h L Q,j T A,j T O,c L E,j F A,h L L,e I R,j I A,i D R]), ([N I O R,Y6,A8,F1,A2],[a4,a0,a1,a2,a6,a8,c7,c6,n J M,n L J,b1,c2,f9,b L S,b M F,l0,c1,e F S,e G A,i0,b M S,b L I,u4,e E O,e B T,g E R,g D L,d R D,l F K,n L L,e D O,c E A,l I J,e B M,d O T,g D S]),
  ([K6,D2,A8,F1,Y6,A2],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,n L J,n L M,b1,c9,b9,e F F,c1,e G A,n L F,c8,x1,l F K,z6,c L J,e D O,j S T,j T M,j A R,h L L,e I O,i B K,d J I,l I J,l J I,n L L]), ([D2,Y6,A2,A8,F1],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,n J M,n L J,n L O,d E I,b1,o1,b5,b L S,b9,c1,c F Q,e F T,b T G,e S S,g D L,g D M,i0,a O M,d I O,c F M,g D I,g K L,e F R,l L O,c E L,f R B,b I T,e F E,c M D,l A D,c F I,d R K,f Q M,i B R,f Q J,e B O,b Q F,e I O,b R A,j A K,j A L,j A Q,l J F,d M B,d K A,l I O,j R M,e D O]),
  ([Y6,A8,A2,F1],[a5,a2,a8,c7,c6,n L J,n L Q,c1,e F A,e F S,e I B,e I D,n L K,d I I,d R J,i T E]), ([I3,A8,A2,F1],[a4,a0,a3,a7,a5,a2,a6,a8,c7,c6,o6,n L R,h3,f9,a E Q,e I B,e I D,e I E,b9,c1,h6,b L D,d I I,i S T,f5,i T E,e B I,l7,j S S,j B T,m7,i T F,l B B,z7,j5,c L S,c O D,n8,c L E,n J T,j I B,h1,e F A,n J R]),
  ([W3,O3,G5,F6,K5,A2,A8,D2,W6,K6],[a0,a1,a5,a2,a8,c6,j T O,b5,j S G,j T A,c1,h L L,e T G,j F A,g K O,e I R,i D R,i E D,j I A,t5,c I R]), ([B7,K6,F1,A8,A2],[a4,a0,a3,a7,a1,a5,a2,a6,c7,c6,n J M,n L R,n L S,h3,c2,c9,b5,b9,c F Q,e F A,e F S,e G A,c1,h6,m1,b L D,c8,c F M,f5,b L L,e B G,l D J,l D K,z6,a M M,e B T,e E B,d I R,n L T,b E M,c L K,c O S,b E L,h K K,h M M,h O G,f A G,j A T,f A L,a E B,e I O,g O G,g K M,i D G,c I A,g T K])
]
private def rsA32 : List (List Lit × List Cid) := [
  ([O3,K6,A2,A8,F1],[a4,a0,a3,a7,a1,a2,a6,c6,n L R,n L S,n M A,h3,c2,f9,d T L,c9,b9,c1,h6,l D T,b L D,g7,c8,f5,b S R,e B G,b M B,z6,a M M,c A A,b M L,n L T,g F L,c L K,h K K]), ([B0,E2,D2,A1,G0,W9],[a3,a7,l D L,m1,d I R,g G G,h M M]),
  ([L7,N A D J,N B D K,N D K L,B5,Y7,N F L O,M0],[a4,a0,a3,c Q O,d J S,b8,g T J,e A M,c G S,h S R,g L O]), ([E2,A1,K5,R8,A2,K6,D2,G0,W3],[a0,a3,a7,a1,a5,a2,a6,c7,c6,h Q B,d L O,x3,d L S,f2,d I J,d E K,h6,u7,b5,c1,b L D,g7,a Q L,h K R,a Q D,f5,b M B,n M D,a R J,a M M,m7,h1,f4,j5,n K E,j A F,j B A,e I L,e I O,h S E,h S O,h S S,e B E,f A M,g O G,g O M,g T K,n M E,g F K,l0,i B D,i B I,i2,c O R,g K I]),
  ([E0,F2,A2,F1,A8,B8],[a4,a0,a3,a7,a1,a5,a2,a8,c7,c6,n L R,n L S,h3,b1,c2,c9,o1,e G A,c1,g D L,b L D,c8,a O M,f5,n M B,b L L,z6,h L R,a M M,g8,e B T,n M F,c L J,n K B,l0,g F K,l G I,n K I,z7,g D O,i T R,c L Q,n8,e D K,e I L,i D S,h S K,e I R,y5,j E O,g E T,j R K,e E R,j F F,l J J,n7,d K B]), ([M0,L7,A1,B5,A2,G3,A8,F1],[a4,a0,a3,a5,a2,c6,d D R,d J S,n L S,b8,h3,f9,e G I,c1,b7,h K O,n J S,e A M,h K D,f5,e J J,w6,i K Q,a M M,z7,j A F,e I L,h S E,h S O,h S R,c Q O,d R R,g T G,f A M,c G S,g O M,g L O]),
  ([F2,B8,A8,F1,A2],[a4,a0,a7,a1,a5,a2,a6,a8,c7,c6,n J M,n L R,n L S,n M G,h3,c9,h1,e G A,c1,u7,b M I,e D R,b L D,c8,m7,z6,n M I,j R F,j R M,n K E,g E T,c L S,e B E,l B B,g D J,l L K,g E D,l B O,l S M,e I L,e I M,i T R,j D O,e B I]), ([J2,N D J L,A2,N F G O,A8,B0,W9,A1,F3,N D E O],[a0,c6,n J R,n J Q,l A B,h K O,c Q B,e J J,g T G]),
  ([B8,A8,A2,F1],[a4,a0,a7,a1,a5,a2,a6,a8,c7,c6,n J M,n L R,n L S,n M J,b1,f9,c9,g D L,m1,u7,c8,g7,l F K,n M A,c D L,z6,b M B,h4,d Q K,t7,f B T,g G G,m7,c E S,g Q R,h M K,h M O,h M S,n M K,c L Q,c L R,c L S,n K I,l B B,n L A,e D R,g D O,n K S,n K Q,e I R,i D M]), ([A8,F1,A2],[a4,a0,a3,a7,a1,a5,a2,a6,c7,c6,n J M,n L R,n M L,h3,c9,b5,u3,m1,c E O,w2,e E O,e F F,b L D,c8,d I O,l L M,c E L,i R G,z6,e D O,e B I,e I K,j A K,e I O,i B A,i B J,i B T,d J F,h K O,h R R,n8,j T S,i B M,c L Q,j R F,l A G,g E A,e G A]),
  ([W5,B9,A2],[a0,a3,a1,a5,a2,c6,e6,d2,e S T,d0,n3,e9,e5,f T L]), ([L8,Y1,B9,K5,A2,L9],[a0,a3,a1,a5,a2,c7,c6,e6,d2,c1,d0,e9,f S F,e F F,f A B,g A M,n3,h L E]),
  ([O3,W3,B9,K5,A2,L9],[a2,a8,c7,c6,n M O,j T A,n M Q,d S A,j T O,c E L,g D M]), ([B0,B3,B9,A1,A2],[a0,a3,a1,a5,a2,f B T,g G G,n M O,e6,d2,l G K,d0,d O T,e9,g R E,i G J,n3,e5]),
  ([N D F J,L7,A2,B5,B9,A1,P E F L,R1],[a4,a0,a3,a1,a5,a2,c6,b8,e5,e6,e G D,c1,b O E,e A M,z0,d0,a S T,b G Q,e9,a S A,e J F,f T J,g A G,d B J,e B E,i K K,g B D,f A M,g O F,g O O,h Q M,g M D,c M J]), ([U0,B9,A2,A1,E5],[a4,a0,a3,a7,a1,a5,a2,a6,c7,c6,n J M,n M O,b1,c9,f6,a A T,d2,b J E,u3,c1,d R M,d S A,e L E,d0,b J F,n M S,c E L,n6,b I S,h1,c E O,g D M,j T L,j T M,m7,l0,l B J,l G I,c O D,d Q L,w5,n M T,e J B,n3,e S R,e T M,f A B,d R R,g T M,b S F,d B J,j G G])
]
private def rsA33 : List (List Lit × List Cid) := [
  ([L1,B9,A1,A2,K3,J8,J3],[a2,a6,c6,e J B,n3,c1,e T S,u5,d M Q,j G G,n M S,h1]), ([F1,A2],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,n J M,n M M,b1,f9,c9,e6,a E Q,d2,b9,c1,a F K,h2,t8,c T T,c8,d0,a S T,n M O,z6,z5,e9,a S A,n M R,e F A,n O A,a Q T,b F E,b J T,f S E,n M Q,a R A,b F F,j S S,j S T,e J F,m7,l0,l F Q,l F S,l G I,d B J,n O B,d B F,g A K,j4,j7,v8,n M S,g B D,h1,j R M,c O A,w5,i K K,f A M,g O F,g O I,h Q M,c M J]),
  ([B9,A2],[a4,a0,a3,a1,a2,a6,a8,c7,c6,n J M,n M O,n O D,d K J,b1,f9,c9,d3,b5,b9,c1,e I T,c8,i7,e I S,n I S,e S R,e S S,c T T,e F F,f A B,j S S,j S T,j T A,m7,l0,e F A,l F Q,l F S,l G I,n O A,e T S,u5,b J T,j7,e J I,n M S,d D R,h1,j R M]), ([A1,A2],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c7,c6,n J M,n O D,n O E,b8,b1,c2,f9,c9,f6,d3,b9,c1,a F M,b K S,c8,v9,i7,f5,v6,e J J,a E B,e S R,e S S,e S T,l7,h K O,e F F,l G J,d1,n8,f A B,c L G,e J I,j S R,j S S,a Q E,e B T,m7,e T G,f A I,l F Q,l F S,e T S,u5,j7,j R J,d L A,j5,g6,j I I,l0,l G I,d D R,j R M,h1,f B T,l G K,g R E,d F B]),
  ([A2],[a4,a0,a1,a5,a2,a6,a8,c7,c6,n O D,n O E,n O F,b1,c2,f6,d3,c1,a F M,e F A,e F G,e F S,e G A,v9,i7,f5,e J J,a E B,e S S,e T D,l7,f A G,e F F,l F K,h Q S,f A B,y9,j T A,j5,b E L,c L E]), ([W1,G3,I4,Q7,P D F Q,P F Q R,K1,L2,F0],[a0,a1,c6,l9,h F J,b5,g J L,g J R,f I Q,h B S,h F E,h F F,d O T,i A K,l I O,i T D,e M Q]),
  ([V7,E3,G5,Q7,P D F Q,P F Q R,L2,D6,E5,O3],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,l9,c2,t5,b5,b J E,j S T,j T A,c1,q5,j S S,l0,c K E,f5,q9,m7,g J L,g K A,n O I,a G L,f I L,h B S,a G K,u4,e Q D,a B K,g O D,g J R,j5,a I L,f M A]), ([K8,L9,A8,W3,O3,U2,F6],[a5,b T T,c A D,j T O,f F R,h L L]),
  ([G3,D0,O3,Q7,A8,U2,F0,M7,G5,P E F I],[a4,a0,a3,a7,a1,c7,c6,l9,b O J,d T L,a Q O,d3,b5,b T D,f R G,a O M,e S D,f J B,a B D,a D G,a F R,g J L,c I D,a B A,f1,c K E,c K G,c G S,n O K,f M L,j T O,f O A,c B G,l L M,f Q S,m1]), ([M8,P E F I,G5,Q7],[a7,c7,e F R,l L M,f T G,m1]),
  ([F5,G5,Q7,O3,P F Q R,L2,D6,E5],[a4,a0,a3,a7,a5,a2,c7,c6,l9,d E I,h2,b R J,a E O,q5,f1,c G B,l1,a L R,q9,t5,h T B,n O J,a K I,g4,b Q A,n O M,n O L,f F R,g E I,m7,h L Q,b M B]), ([Y6,P D J M,O3,B8,B9,G5],[a0,a3,a1,a5,a2,a6,a8,c6,l9,f G L,f6,d3,b5,b9,q5,f2,z9,c5,v9,f J O,j T A,b E M,c S B,c T T,b E L,f K G,d9,c I R,e L E,g J K]),
  ([M3,D8,B3,E5,I7,P B J M,A8,O2],[a0,a1,g J K,b5,h F G,g K G,e Q B,a B S]), ([E9,G3,L2,G5,E5,I7,B9,O3,B8,F0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c6,a G L,b1,c2,d3,b5,b J E,a R J,c1,q5,f I Q,h D E,a G K,f J O,n O Q,f5,z9,l G G,j S S,j T A,m1,h1,b M L,b E M,c K E,c S B,c T T,b E L,g K A,d9,a I L,e L E,f M A,n O R,c I R,q9,j5,h F J,g O D,e Q A]),
  ([N B D J,B9],[a4,a0,a3,a1,l9,a F R,d E I,f6,a Q B,v9,f2,c5]), ([O2,Y1,B8,L8,M3],[a4,a0,a3,a1,a2,c6,d G Q,f6,c1,f L R,n6,m9,j2,e5,v7,z0,a S F,g A M])
]
private def rsA34 : List (List Lit × List Cid) := [
  ([N F J M,L9,N D G K,Q7,O3,R7,Y1,B8,P A B F],[a4,a0,a3,a5,a2,a6,c7,c6,l9,b1,z0,q5,i E I,i0,c K O,a K M,a B L,d0,e O L,a J R,h A M,c G I,i A B,f S Q,e B T,l J I,b L R,d D F,f S K]), ([I6,M3,D6,A7,B8,O3,R7,Q7],[a4,a0,a3,a1,a2,a8,c6,a F M,c2,c T T,c9,d3,e6,i1,c1,g D L,n O T,j S G,j T A,c8,j T O,b A E,b S I,f A B,f J O,i S J,d7,n Q A,g4,b S G,e M M,h B Q,h B T,c J A,c G S,n Q B,b I A,g A M,j L E,b G T,e9,g K D,g S O,n F E,e S J,e K M,e L B,i F T,j Q G,u4,l I J,i O A,d D F,d F J,i E T,j Q L]),
  ([M3,B8,O3,D6,B9,A7,R7,Q7],[a4,a0,a3,a1,a5,a2,a6,a8,c6,n Q D,c2,d3,b5,b9,c1,q5,g K G,g K O,d9,z9,a E B,f A B,e L E,a E A,j T A,g J K,a B Q,c S B,e O O,h B G]), ([B8,M9,B9,P G Q R,O3,D6,R7,Q7],[a0,a3,a1,a2,a8,c6,l9,f2,b5,c1,c5,n Q E,f8,c I R,f G K,d9,b E L,f L R,j T A]),
  ([M9,B9,G2,G5,Q7,P G Q R,O3,D6,R7],[a4,a0,a3,a7,a1,a2,a6,c7,c6,l9,n Q F,b1,f2,c9,f6,b5,u3,e E O,e F F,l L M,n O M,i0,c5,c8,b O A,f K K,e4,b T E,v7,g D E,l L O,n6,d9,d R M,c F I,j2,d7,f I I,e B O,f S F,d D F,l1,j L R,e K T]), ([G4,O3,G2,P G Q R,D6,P F Q R],[a4,a0,a3,a5,a2,a6,c7,c6,b8,d E I,h4,d E L,y9,t7,e D O,q5,q2,b M D,a L R,d I R,n O O,n O T,n Q G,a K I,f G M,t5,n O M,m7,n O S]),
  ([O2,M3,J9],[a4,a0,a3,a1,a2,c6,d G Q,f6,f K K,n6,m9,j2,e5,v7,f T K,a S F]), ([D0,I6,G2,B5,O1,J9],[a0,a1,a2,c7,c6,c9,g D L,c8,e F R,d7,f S S,f S F,o8,j R R]),
  ([I6,B5,J8,G2,J9,L0],[a4,a0,a3,a7,a2,a8,c7,c6,l9,b1,c2,j3,f8,t8,c1,e S S,g D L,e4,b S O,f2,n Q J,f5,c E E,l L Q,c A T,c5,e L O,e G A,n5,g E Q,l2,n Q K,c J L,l1,a D L,e K T,c K O,c K Q,j L S,j M B,l G G,j R K,e E S]), ([B7],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c7,c6,l9,b1,b5,b9,c F Q,d O L,d T F,e F A,e F S,e F T,e G A,c1,c F M,g D I,f5,e F E,n Q I,g F J,l F K,f E L,f K K,g D L,g D M,n Q L,e F R,c E L,d9,d R K,f1,b Q F,j5,c K K,h6,d K T,a E J,l A D,l J F,f B B,b R A]),
  ([J9,A8],[a0,a3,a7,a1,a5,a2,a6,c7,c6,l9,m8,b5,b9,f K K,g D L,i R G,d9,c E E,e F R,f G D,f1,c E G,h R Q,b T O,c B F,h S O,j R T,t5,h6]), ([G5,F9,E3],[a4,a0,a7,a5,a2,a6,c7,c6,m8,d E I,b1,f9,t5,c1,q5,g D J,h S O,f5,a L R,f G D,f E K,a K I,j5,i R A,i R Q,m7,e D R,j A F,f G F,e F Q,l L K,f Q R,u7]),
  ([U8,F9,A8],[a4,a0,a3,a7,a1,a5,a2,a6,c7,c6,l9,m8,n Q O,d K J,b5,b9,f K J,g D J,f G D,d9,h R Q,h S O,f1,t1,a R G,t5,b3,c K K,h6,d K R,c G K,g J S,j R T,e M S,l K Q,h F T,m3,i A Q]), ([Y7,S3,E0,Y6,Y4,U9,A8],[a0,a3,a1,a6,c7,h T L,b5,b9,m3,h R Q,l K Q,j R T]),
  ([L3,F6,Y4,B6,D1,P B E Q,S3,E0],[a2,c7,e F Q,l K Q,e O A,m3,i T S,i A G]), ([G7,I0,V9,W6,N J Q S,F6,E5,Y4,B6],[a2,a8,c7,m3,l0,i A G,j S T,i T S,l E S,e R L])
]
private def rsA35 : List (List Lit × List Cid) := [
  ([F9,A8],[a4,a0,a3,a7,a1,a5,a2,a6,c7,c6,l9,n Q O,n Q R,d K J,b1,c K R,b5,b9,e S R,q5,f K J,g D J,t6,d9,f1,t1,n Q Q,c K K,h6,d K R,d K T,a E J,g J M,g J S,g K B,n Q S,l I G,l J F,f I M,a F J,a F I,n Q T,g B I,j R T,c J M,f B A,n R A,l G I,l G M,b Q I,b Q R]), ([E0,Y4,A8,A4],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c6,l9,m8,n R B,b1,f9,c K R,f6,b5,b9,c1,g F K,l F I,l G I,f5,g E T,e S T,f K L,g D O,f E M,j R J,t6,d9,h K K,f1,c5,j5,v9,b6,h6,y9,d L A,f I Q,g J A,b T A,d L E,g E A,j R K,h Q T,c J M,d O I,g B K,l L B]),
  ([B6,L7,A8],[a0,a1,a2,a6,a8,c7,c6,l9,m8,n R B,d E R,h K O,b5,b M I,d K R,c1,d J S,m7,t5,l F S,f1,d9,f K I,f K L,f L Q,l F Q,j R M,f L M,h1,j7,l G K,f O S,d F B,h F I]), ([B0,E9,F0,B3],[a1,c6,m8,f I Q,f O S,l G K,h F E,d O T]),
  ([B9,L7,A8],[a4,a0,a1,a5,a2,a6,a8,c7,c6,n O T,n R B,n R E,b8,f9,b5,b M I,q5,a R J,f I L,e A M,d9,m7,l F Q,l F S,f J L,f J M,j7,n R F,h1,f L G,j R M,h K D,d J S]), ([E9,F0,L2,I4,G3,J8],[a4,a0,a6,a8,c6,m8,f9,a R J,f I L,h B S,f J M,l F Q,v8,f J L,f M G,j7,i K Q,n R F,h1]),
  ([B5,E2,L3,P G I R,J8,L2,P D J L,I4],[a3,a5,a6,m8,h S R,i K Q,b9,f G D,f F O,x1,h T E,y5,b D R]), ([P M S T,W1,E2,P E F I,P F I Q,G3,B0,I3],[a4,a0,a3,a5,a2,a6,c6,m8,f9,f F T,b9,g D O,i T F,l G K,h K K,i J D,h F A]),
  ([D6,E2],[a4,a0,a3,a5,a2,a6,c6,m8,c2,b9,c1,g F L,l G J,f5,h K K,f E M]), ([K7,G5,E3,G3,P F I Q],[a4,a0,a7,a5,a2,a6,a8,c6,h R O,f9,m1,u3,j7,c1,h L Q,f5,b B A,a O A,b A T,f F K,e E J,l F Q,f G B,f E J,i T L,j5]),
  ([L7,A8],[a4,a0,a3,a1,a5,a2,a6,c7,c6,l9,m8,n L G,n R B,n R E,n R G,b8,d E I,d K J,c2,f9,f6,b5,b M I,d K R,q5,f1,e A M,b S O,m7,a L R,q9,l F S,a K I,n R I,v9,c G J,g J L,g J M,c5,c K E,c K F,c K L,n R L,f R F,n R J,c K M,h4,h1,n R M,o4,f O S,g G G,l M A,h M L,n R K]), ([B0,A8],[a4,a0,a1,a2,c6,l9,m8,n R O,c2,b5,c F A,c B L,c E S,l G J,n R D,f K L,t1,d9]),
  ([W5,A8],[a4,a0,a3,a1,a2,a6,a8,c6,l9,m8,n R B,n R O,n R Q,b1,f9,b5,b9,c1,f K L,g D O,l F I,d9,g E T,f1,t1,d R G,j R J,n R D,c E J,c E R,d O J,e E S,j R K,c K D,g J L,f I Q,t5,h Q T,d L A,g E A,b T A]), ([F5,E9,A3,P F O R,I0,B5,R9,K8],[a4,a0,a3,a1,a2,a6,a8,c7,c6,l9,m8,a F S,b1,c2,c9,b9,c1,e R B,f1,t1,c E G,l G J,f5,g E T,d Q O,h R G,j R J,a G Q,b M M,d L A,f K E,m7,q9,t5,h T A,h B S,n R I,f M G,d M M,h Q A,i K R,l I M,j5,e R J,g O D,i T D,e Q E,i A J,h I D]),
  ([E3,A3,I0,B5,G5,L0,B9],[a4,a0,a2,c6,m8,j5,h B E,b1,c1,h I G,f5,e Q E,g O D]), ([A8],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,l9,m8,n R B,n R O,n R Q,n R R,b1,c2,d3,b5,b9,c1,q5,c B O,l F I,l G I,l G J,z9,g E T,m3,l0,j R J,b I O,b O D,d L A,j R K,b E K,c K D,c0,h0,g J L,g K A,n R S,d9,a I O,e L E,a I M,f L S,n R T,c I Q,g J K,g K G,h B G,a B R,e O M])
]
private def rsA36 : List (List Lit × List Cid) := [
  ([N B E L,O8,B5,L7,O2,U7],[a3,a6,q1,a I K,d I A,f8,j2,g L G,v7,d B J,y7,i K K]), ([A3,L0,B5,K8],[a4,a0,a3,a1,a5,a2,a8,c7,c6,l9,m8,q1,b1,c9,d3,c1,q5,j3,c F R,f8,t8,g J A,f5,g E T,z9,f2,n O T,j R K,j R M,c5,b O D,c S F,l0,l G I,d D R,d Q L,n5,f J G,a J A,a M D,f M G,c T K,i K Q,c I K,u1,e L E,h D D,n S B,f M Q,h I F,i I D,e Q E,g O B,g O E,d0,g L T,w5,d B J,i K K]),
  ([E8,G3,Y8],[a4,a0,a2,c6,f9,c1,f K J,f L Q,l F S]), ([O2,G3,Y8],[a4,a0,a3,a1,c6,q1,n S E,d G Q,f9,f6,f8,n6,m9,j2,e5,v7,z0,a S F,f T J,j4,l F S]),
  ([D0,N Q S T,S0,N D G K,P G K Q,F8],[a0,a1,q1,c9,c8,d7,f S J,f S O,d D G,l J E]), ([G2,S0,F8,K8,G3,O4],[a4,a0,a3,a1,a2,a6,a8,c6,l9,q1,b T O,d R R,e B E,b8,b1,f9,i1,v8,c1,j3,b T L,b K S,l F I,l F S,n S F,b B E,f2,c K S,u5,g F B,i S I,b B D,c5,a E L,e M K,h B Q,d D J,n S G,c J L,l1,a D L,e L B,g O A,j L L,j Q F,e K R,l I E,i J I,d D G]),
  ([Q8,S0,K8,G3,M6,A4,J3,Y8,P E F Q,J0],[a4,a0,a3,a1,a2,a8,c6,l9,q1,n S F,f9,c J L,l1,c K R,c F R,a D L,a D M,e K R,e K S,t6,n O T,g R G,i E I,b G S,j L K,j L L,e K F,y3,l F S,j L Q,f I M,i F A,i F B,c J R,u6,l B B,l I Q,j O D]), ([L7,L0,B5,K8],[a4,a0,a3,a7,a1,a2,a6,a8,c7,c6,l9,q1,c B M,n S D,c2,f9,c9,b M I,m4,e D R,c1,j3,e F I,v8,b S S,c8,m7,f5,f2,g D D,d7,n S F,n S I,c5,l F Q,e L M,e S R,i J J,n5,d D R,n S J,f S E,f T A,l B J,d A G]),
  ([U0,O0,K8],[a3,a2,c7,c6,q1,d S A,t8,c E L,j T M,g D M]), ([L0,B5,K8],[a4,a0,a3,a1,a5,a2,a8,c7,c6,m8,q1,n S D,n S K,b1,c9,i1,c1,t8,l F I,l G I,c8,f5,e S R,i J J,l0,d7,f E K,j S T,n S L,c I L,f S E,c J L,d0,a D M,e S K,e Q S,i E G,j K A,j L M,e F F]),
  ([Q8,P E K L,Y2,P E F Q,N D E L],[a4,a0,a3,a5,a6,c7,m8,b1,f9,c J L,d0,e S K,a K R,f D Q,a S M,j K J,j L O,b M I,m7]), ([S4,D0,K8],[a4,a0,a3,a1,a2,a6,a8,c6,m8,q1,b1,c2,c9,b M F,b M I,b9,c1,l G J,c8,n S L,b M M,d7,j R J,f S E,g E T,l F I]),
  ([E0,D0,K8,F2],[a4,a0,a3,a1,a2,a8,c7,c6,m8,q1,b1,c9,c1,t8,l G I,c8,l0,d7,b O D,n S L,j R K,f S E,g E T,l F I]), ([L8,B5,K8],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,l9,m8,q1,n S M,h3,b1,c2,c9,i1,c1,j3,w6,b B R,f L S,g F J,i J Q,i K R,b S S,c8,f2,b B Q,a I I,d7,c5,f F F,n S O,f S E,n S Q,n S R,m7,e D R,n S I,f M G,g E T,h B R,j R M,d D R]),
  ([A3,L7,B5,B4,P B J K,P B F J,X4],[a4,a0,a3,c6,m8,q1,b D S,b8,a J R,f A M,f M G,f8,b D R,e A M,f O F,g O J,h D A,e5,m9,g O K,e M S,j G G,h G I,d B J,g L J]), ([B5,K8],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c7,c6,l9,q1,n S M,n S S,b1,f9,c9,e6,u3,j3,c Q R,n S L,b B R,f L S,g F J,i J Q,i K R,f2,b M F,l0,b B Q,a I G,a I O,e E E,c5,m7,g F K,f F F,g D D,j A F,l B J,d Q L,e D R,n S O,d R O,d A G,e9,f T A,g A G,d D R,h A G,h A L,n S T,v8,d R R,n S F,b T R,h G F,l L K,e O A])
]
private def rsA37 : List (List Lit × List Cid) := [
  ([U0,V1,O4,K8],[a4,a0,a3,a7,a2,a6,a8,c7,c6,l9,m8,q1,d R R,d S A,n S L,n T A,c2,c1,j3,f8,f K J,f T J,i K S,b M F,c A S,h1,l G J,f2,e5,m7,d S J,c D L,f A R,i T G,c5,m9,l B J,y3,x2,e M Q,d A G,b B A,h B R,g F E,d E A,j G I]), ([D0,O4,K8],[a4,a0,a3,a1,a2,a6,a8,c7,c6,l9,m8,q1,n S Q,n T A,b1,f9,c9,e6,v8,c1,j3,m7,h1,i0,c8,e9,b B E,f2,n S F,c D L,l G K,d7,n T B,b B D,c5,c D M,y3,f S D,b D O,l F Q,e M I,g E S,h B Q,e B O,d D F,f S L]),
  ([J8,Y8,B0,I8,P B E F,D1,W8],[a2,c6,j L D,c1,v3,e K M,i S I,i I G,e L B,j Q O]), ([O4,K8],[a4,a0,a3,a7,a5,a2,a6,a8,c7,c6,m8,n T A,n T D,c2,f9,v8,q5,h4,c A S,d E L,h1,l1,d0,l G J,y5,e F O,c D L,l8,b M M,c D M,e5,h L F,m7,n S F,n T E,c D O,l F S,l F Q,j G R,i G A,e K K]),
  ([E1,L8,D1,O9,K8,P B E F],[a4,a0,a3,a7,a1,a2,a6,a8,c7,c6,l9,m8,q1,b K E,b T I,n S S,n T F,b1,c9,i1,c1,e L E,i G A,j3,b K D,l K O,h4,i0,c8,e S M,g E T,g9,e K M,e K O,h M T,f2,b M M,b L J,c Q K,j L G,b F M,c5,m7,e B I,e K E,f I F,j M O,a Q S,l B B,d E A,c J R,i G S]), ([P E F O,J3,W8,B0,O9,I0],[a8,m8,e Q Q,g R B,j L B,f B T,j7]),
  ([N F O S,N E F O,E4,B4,G3,N E F K,J3,I7],[a4,a0,a3,a1,a2,l9,q1,b I Q,b8,f6,i R T,j3,e A R,n6,l A Q,f2,i I I,c O D,c5,i I F,u1,d E A]), ([R9,J3,B0,A6,O9,P B E F,D1,I8],[a2,a8,c6,m8,j M K,j Q O,c1,e K J,e L B,i F B,i S G,g I D,j7]),
  ([J3,O9,K8,P B E F,D1],[a4,a0,a3,a1,a5,a2,a6,a8,c7,c6,l9,m8,q1,n T A,n T F,c2,c9,f6,a A S,a E O,c1,e L E,j3,h4,h1,t7,l G J,n O T,g E T,g9,n6,f2,l G K,b M M,d Q O,o4,c Q E,c Q K,c5,d O T,m7,t2,n T I,b G L,n T K,e J S,i I G,i I I,n T J,o7,u1,b I F,l I R,d E A,i I F,c O D,l B B,b I B,f J Q,j Q I,e K I,e L B,i F B,i S G,g I D,d F J]), ([Q8,D1,K8],[a4,a0,a3,a1,a2,a6,a8,c7,c6,l9,m8,q1,n T A,n T F,c2,f9,c J L,l1,d0,c K R,c1,e L E,j3,h4,l G J,a B F,n T L,g E T,g9,x7,f2,b M M,d R B,c Q K,c5,m7,i E R,t2,l F Q,b G R,e O E,e S Q,i G A,n T G,e K E,t6,e K M,l B J,j L F,j L G,c J R,h A I,i G S,d E A]),
  ([N M O S,D1,K8],[a4,a0,a3,a7,a1,a2,a6,a8,c7,c6,l9,m8,q1,n T F,n T M,b1,f9,d S I,c9,e6,d R B,c1,l K O,j3,f8,n S Q,i0,c8,e9,f5,g E T,f2,m7,d7,c5,l F Q,b L J,e L L,f S D,f T I,e B I,l B J,e5,d A G,e R Q,j G E,d E A,n5,h B R,i T F,e M Q]), ([K4,J2,J3,D1,J7,S0],[a0,a3,a1,a2,c7,c6,l9,q1,b A T,c9,c F K,c1,g D F,j3,e M I,c8,g E R,f2,a Q S,d R O,c5,h B Q]),
  ([J2,D1,G3,A6,B0,I8,J3,S0],[a4,a0,a3,a2,a8,l9,m8,q1,f9,j6,j3,e8,n T Q,f2,j7,c5,f B T,g G G,l M A,h A L,g Q T,h E J,n5,e M Q,i T F]), ([B3,D1,K8],[a4,a0,a3,a1,a2,a6,c7,l9,m8,q1,n T A,n T M,n T O,c2,c9,j3,h4,h1,n S Q,l G J,c8,f2,g G G,l G K,m7,c B K,o4,d7,c5,d O T,e D R,l M A,i G G,n T R,d D F,y0,i G I,d A G,l B J,l B L,h B Q,i T A,e M Q]),
  ([D1,K8],[a4,a0,a3,a1,a2,a6,a8,c6,l9,m8,q1,n T A,n T M,n T O,n T S,b1,c9,c1,j3,h1,b T I,j7,i0,c8,f2,l G K,d R M,b B A,g E S,d7,c5,b A T,e B O,e M I,f S L,h B Q,d D F]), ([B3,A6,O2,B0],[a4,a0,a3,a1,a2,m8,q1,d G Q,f6,f O S,g G G,f8,h F I,n6,m9,j2,e5,v7,i G J,a S F])
]
private def rsA38 : List (List Lit × List Cid) := [
  ([J3,O2,P D I K,K7],[a4,a0,a3,a1,a2,a6,a8,c6,q1,d G Q,b1,f6,j7,c1,f8,i0,b O K,f L M,g E S,n6,m9,e B O,j2,e5,v7,f T Q,a S F]), ([K8],[a4,a0,a3,a1,a2,a6,c7,c6,m8,q1,n T A,n T T,b8,d G Q,c2,f9,f6,f8,h4,d E L,h1,b K S,l G J,l G K,a R E,b M M,d O T,m7,o A A,o A B,l F Q,f K I,n6,m9,j2,e5,v7,f T I,a S F]),
  ([O2],[a4,a0,a3,a1,a2,c6,q1,o A D,d G Q,f6,f8,f K L,n6,m9,j2,e5,v7,f T L,a S F]), ([N E F J,B0,Q6,D7,K4],[a4,a0,a3,a1,a2,c6,l9,q1,o A D,o A E,c D M,d F S,c2,e6,i1,i E I,j3,i S D,j L A,e9,f2,l1,c5,e K M,e L B,i G A,j Q E,d R M,u4,f I J,o4,j Q O,l G T,i I E,d D J]),
  ([K7],[a4,a0,a3,a7,a1,a2,a6,a8,c7,c6,l9,m8,q1,o A D,o A E,f9,c B A,d S F,e F I,e F J,c9,u3,j7,c1,j3,c F R,e S T,i T I,c A T,c E S,c8,b O K,b B A,f2,h4,g E R,d7,g D S,b A T,g F E,c5,b O A,o A F,o9,e E O,a D M,f T L,b M I,g D L,c J L,e5,m7,f S G,l4,d R M,g D F,e E J,l K O,e M R,g D T,a J D,h E R,h E T,h B R,l B L,d E A,d A G,j G I]), ([B0,D0],[a4,a0,a3,a1,a2,a6,a8,c6,l9,m8,q1,o A D,o A E,o A G,b1,c2,c9,c1,j3,g D O,g I O,l L F,g J A,c8,f5,f2,l M A,d R D,g D L,h4,d7,e L Q,c5,c E D,o4,f S G,o2,g F L,j T R,n5,d A F,y0,f T D]),
  ([D6,D0],[a4,a0,a3,a7,a1,a2,a6,c6,l9,m8,q1,o A D,o A E,n R L,o A I,c2,f9,c1,t8,g D O,c5,h1,g F L,b T A,f5,g E A,e L Q,m5,j R F,n5,e E R,o8,l2,l L B,f S T]), ([R2,R3,D0,N F J M],[a4,a0,a3,a7,a1,a2,a6,c7,c6,m8,q1,o A D,o A I,o A J,b1,l2,c9,c1,t8,h1,d E A,f S R,f S S,c8,f T A,j G E,e F R,d4,d D R,g E T,g D L,f S G,l F I,j T M,g D J,l0,l K Q]),
  ([K6,V5,D5,S3,M6,U0],[a3,a2,a6,c7,c6,l9,q1,o A D,o A E,o A G,l4,j T Q,j3,i T R,g D D,b M I,e D R,f2,d R O,m7,c5,l L K,e O A,g E D,h F Q,l B O]), ([U1,U0,B5],[a3,a1,a2,a6,c7,c6,l9,m8,q1,o A E,o A G,b9,c T R,o8,d A G,g D D,h K L,j R F,j R R,d D D,c5,g E A,g D J,o A L,g D L,i R G,e E O,e M S,j T S,h F Q]),
  ([J9,P B J K],[a2,c6,m8,o A D,o A E,f O A,i R G,c E E,e M S,y2,h G F]), ([V1],[a4,a0,a3,a1,a5,a2,a6,c7,c6,l9,q1,o A D,o A E,o A G,b1,c9,c1,q5,j3,f8,t8,b Q I,f K L,f T L,i T R,g D D,c8,f5,a K M,f2,b Q G,c Q E,e5,d7,e L Q,d0,c5,e R R,f S G,o A I,d R O,h1,o A M,f T A,o A K,n5,h A L,i K R,o A O,j T M,l0,g F K,d S R,n S T,d R R,f M T,h G F,l L K,e O A]),
  ([B5,U0],[a4,a0,a3,a1,a2,c6,l9,m8,q1,o A D,o A E,o A Q,b1,c2,c K R,e6,c1,j3,t8,e S T,i S D,d F S,g J A,e9,f5,f2,t6,j K T,j L I,l1,e L Q,c5,e K I,e K R,e L B,i J J,i J Q,j Q B,d R R,j R Q,j R R,n5,e E R,c J O,j Q M,l J J,i G S,d E A]), ([U0],[a4,a0,a3,a1,a2,a6,c6,l9,m8,q1,o A D,o A E,o A G,o A Q,o A R,c2,c K R,e6,c1,j3,e S T,g D O,g D D,d F S,h4,h1,e9,f5,f2,t6,j K T,g I D,l L F,l M A,l1,e L Q,c5,g D L,o4,e K I,n K Q,g F L,c J Q,n5,i F A,y0]),
  ([G4],[a0,a3,a1,a2,a6,a8,c6,l9,m8,q1,o A D,o A E,o A G,o A Q,o A S,c9,e6,i1,h4,h1,e D O,j3,g D O,i S D,d F S,i E I,c8,e9,e S O,g I D,l L F,f2,l M A,j K T,l1,g B M,c5,o4,e K I,e L B,f I J,i E T,a Q S,d D F,y0,l I J,i F A,j Q G,c J Q,j T D]), ([Y8],[a4,a0,a3,a1,a2,a6,c6,l9,m8,q1,o A D,o A E,o A Q,o A S,o A T,b1,c2,e6,i1,c1,j3,i S D,d F S,i E I,b S S,e9,g E T,f2,j L I,l1,c5,e K R,e L B,f I J,i J G,i J I,j Q F,l F I,d D G,e D R,l I E])
]
private def rsA39 : List (List Lit × List Cid) := [
  ([],[a4,a0,a3,a1,a2,a8,c6,l9,m8,q1,o A D,o A E,o A Q,o A S,o A T,o B A,b1,c2,e6,b5,i1,j3,t8,i S D,d F S,v8,j R M,g J A,j R L,e9,e L D,f2,j R K,b E O,j K T,l1,c O A,c5,e E R,e K I,e L B,f I J,j Q A,j Q M,a Q S,l J J,i G S,d E A])
]

private def rupStepsA : StepTree := .node (.node (.node (.node (.node (.leaf rsA0) (.leaf rsA1)) (.node (.leaf rsA2) (.node (.leaf rsA3) (.leaf rsA4)))) (.node (.node (.leaf rsA5) (.leaf rsA6)) (.node (.leaf rsA7) (.node (.leaf rsA8) (.leaf rsA9))))) (.node (.node (.node (.leaf rsA10) (.leaf rsA11)) (.node (.leaf rsA12) (.node (.leaf rsA13) (.leaf rsA14)))) (.node (.node (.leaf rsA15) (.leaf rsA16)) (.node (.leaf rsA17) (.node (.leaf rsA18) (.leaf rsA19)))))) (.node (.node (.node (.node (.leaf rsA20) (.leaf rsA21)) (.node (.leaf rsA22) (.node (.leaf rsA23) (.leaf rsA24)))) (.node (.node (.leaf rsA25) (.leaf rsA26)) (.node (.leaf rsA27) (.node (.leaf rsA28) (.leaf rsA29))))) (.node (.node (.node (.leaf rsA30) (.leaf rsA31)) (.node (.leaf rsA32) (.node (.leaf rsA33) (.leaf rsA34)))) (.node (.node (.leaf rsA35) (.leaf rsA36)) (.node (.leaf rsA37) (.node (.leaf rsA38) (.leaf rsA39))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_A : checkProof initClausesA origSpecsA rupStepsA = true := rfl

private def initClausesB : List (List Lit) := [[P I J K], [P J K L], [A2,P B D E,O9], [B0,A1,A0], [P F G I,P L M O], [P F G I], [P L M O], [P G J K], [N B D E,B6], [N B D E], [N E J K], [P I L O], [I5]]

private def spB0 : List (OrigSpec) := [
  .m1T A B D E, .m3F A B D E, .m1T A B D F, .m1T A B D M, .m3T A B D M, .m3T A B E F, .m3T A B E J, .m3F A B E K,
  .m3F A B E M, .m2F A B F M, .m3F A B F M, .m1F A E F J, .m3F A E F J, .m3T A F G I, .m3T A I K L, .m3F B D E F,
  .m1F B D E J, .m2F B D E K, .m3F B D E K, .m2F B D E M, .m3F B D E M, .m1F B D G J, .m1F B E F G, .m2T B E F G,
  .m1F B E F J, .m3F B E F J, .m1F B E G J, .m1F B F G J, .m3F B M O R, .m3F B M Q R, .m2T D E F G, .m2T D E F I
]
private def spB1 : List (OrigSpec) := [
  .m1F D E F J, .m2T D E G I, .m1F D E I J, .m1T D E J L, .m2T D E K L, .m2T D F G I, .m3T D F G I, .m1F D F G O,
  .m1F D F I J, .m3F D G I L, .m2T D G I O, .m3T D G I O, .m2T D G I Q, .m3T D G I Q, .m3F D G J M, .m2F D G L M,
  .m3F D J K Q, .m2T E F G I, .m3T E F G I, .m1F E F G J, .m1F E F G L, .m3T E F G M, .m1F E F I J, .m2T E G J K,
  .m2T E G J L, .m3F E G J M, .m2F E G K M, .m2F E J K O, .m3F E J K O, .m2F E J K Q, .m3F E J K Q, .m3F E J K R
]
private def spB2 : List (OrigSpec) := [
  .m2F E J L O, .m3F E J L O, .m2F E J L R, .m3F E J L R, .m3F E M O R, .m3F E M O S, .m3F E M Q R, .m3F E M Q S,
  .m2T F G I O, .m3T F G I O, .m2T F G I Q, .m3T F G I Q, .m2F F G J M, .m3F F G J M, .m2F F G K M, .m2F F G L M,
  .m3T F O Q R, .m3T G I K L, .m2T G J K L, .m3T G J K L, .m1T G J K M, .m3T G J K M, .m1T G J L M, .m2T G K Q R,
  .m2T G L R S, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m2F I K L O, .m3F I K M O, .m1T I K O Q, .m3T I K O Q
]
private def spB3 : List (OrigSpec) := [
  .m3T I K O R, .m2T I K Q R, .m2T I L M O, .m2T I L O Q, .m3T I L O Q, .m3T I L O R, .m2T I L O S, .m3T I L O S,
  .m2T I L Q R, .m3T I L Q R, .m2T I L Q S, .m2T I L R S, .m3T I L R S, .m3T I O Q R, .m1T J K L O, .m3T J K L O,
  .m3T J K L Q, .m2F J K M O, .m2F J K M Q, .m2F J K M R, .m3F J K M R, .m2F J K M S, .m3F J K M S, .m2F J K M T,
  .m3F J K M T, .m3T J K O Q, .m1F J K Q S, .m3F J K R S, .m2F K L O Q, .m2F K L O R, .m2T K L O S, .m2F K L Q R
]
private def spB4 : List (OrigSpec) := [
  .m2F K L R S, .m2T K M O Q, .m2T K M O R, .m2T K M Q R, .m2T K M R S, .m2F K O Q R, .m3F K O Q R, .m2F K O R S,
  .m1F L O Q R, .m1T L O Q R, .m2F L O Q R, .m2T L O Q R, .m3F L O Q R, .m3T L O Q R, .m3F L O Q S, .m2F M O Q R,
  .m3F M O Q R, .m2F M O R S, .m3F M O R S, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m3T M Q R S, .m2F O Q R S,
  .m2T O Q R S, .m3F O Q R S, .m3T O Q R S, .m2F O R S T, .m2T O R S T, .m3T O R S T, .k5 A B D F I, .k5 A B D F O
]
private def spB5 : List (OrigSpec) := [
  .k5 A B D F Q, .k5 A B D G I, .k5 A B D G O, .k5 A B D I O, .k5 A B D I Q, .k5 A B D K L, .k5 A B E F I, .k5 A B E F J,
  .k5 A B E F L, .k5 A B E G I, .k5 A B E J L, .k5 A B F G I, .k5 A B F J L, .k5 A B J L Q, .k5 A D E G I, .k5 A D E J L,
  .k5 A D F G I, .k5 A D F I O, .k5 A D F I Q, .k5 A D G I O, .k5 A D G I Q, .k5 A D G K L, .k5 A D J L Q, .k5 A E F G I,
  .k5 A F G I O, .k5 A F G I Q, .k5 A F G I R, .k5 A F G J K, .k5 A F G K L, .k5 A F G L Q, .k5 A F G Q R, .k5 A F G R S
]
private def spB6 : List (OrigSpec) := [
  .k5 A F I L O, .k5 A F I Q R, .k5 A F I R S, .k5 A F J Q R, .k5 A G J K L, .k5 A I L O S, .k5 B D F G I, .k5 B D G I O,
  .k5 B D G I Q, .k5 B D G K L, .k5 B D G L O, .k5 B D G L Q, .k5 B D G L R, .k5 B D L O Q, .k5 B D L O R, .k5 B E F G I,
  .k5 B E G I O, .k5 B E G L O, .k5 B E G L Q, .k5 B E G L R, .k5 B E J L R, .k5 B E J O Q, .k5 B F J O Q, .k5 B F J Q S,
  .k5 B G J K L, .k5 D E F G I, .k5 D E G I O, .k5 D E G L R, .k5 D E J L O, .k5 D E K O R, .k5 D E L O Q, .k5 D E L O R
]
private def spB7 : List (OrigSpec) := [
  .k5 D E L O S, .k5 D E L Q R, .k5 D F G I O, .k5 D F G I Q, .k5 D F G K L, .k5 D F G L O, .k5 D F G L Q, .k5 D F G L R,
  .k5 D F I O S, .k5 D F J K L, .k5 D F L O Q, .k5 D F L O R, .k5 D F M O Q, .k5 D F M Q R, .k5 D G I L O, .k5 D G I Q R,
  .k5 D G J K L, .k5 D G L O Q, .k5 D G L O R, .k5 D G L O S, .k5 D G L Q R, .k5 D G L R S, .k5 D I J K L, .k5 D I L O R,
  .k5 D J K R S, .k5 E F G I O, .k5 E F M O Q, .k5 E F M Q R, .k5 E G J K L, .k5 E I J K L, .k5 E I J K O, .k5 E K Q R S
]
private def spB8 : List (OrigSpec) := [
  .k5 F G I L O, .k5 F G I L R, .k5 F G I O Q, .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G J K L,
  .k5 F G K O Q, .k5 F G L O Q, .k5 F G L O R, .k5 F G L O S, .k5 F G L Q R, .k5 F G L R S, .k5 F I J K L, .k5 F I J K O,
  .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R, .k5 F I L R S, .k5 F I O S T, .k5 F J K O R,
  .k5 F J L O Q, .k5 F J M Q R, .k5 F O Q R S, .k5 F O R S T, .k5 F Q R S T, .k5 G I J K L, .k5 G I J K O, .k5 G J K O Q
]
private def spB9 : List (OrigSpec) := [
  .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S, .k5 G J L O Q, .k5 G J L O R, .k5 G J L O S,
  .k5 G J L O T, .k5 G J L Q R, .k5 G J L Q S, .k5 G J L Q T, .k5 G J L R S, .k5 G J Q R S, .k5 G K O Q R, .k5 G K Q R S,
  .k5 G K R S T, .k5 G L O R S, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M R, .k5 I J K M S,
  .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J L O Q, .k5 I J L O R, .k5 I J L O S, .k5 I J M O Q, .k5 I J M Q R
]
private def spB10 : List (OrigSpec) := [
  .k5 I J M R S, .k5 I K M R S, .k5 I K O Q R, .k5 I K O Q S, .k5 I K O R S, .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S,
  .k5 I K R S T, .k5 I L O Q R, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S,
  .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q R, .k5 I O Q R S, .k5 I O R S T, .k5 I Q R S T, .k5 J M Q R S,
  .k5 J M Q R T, .k5 J M R S T, .k5 K M R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L Q R S T, .k5 O Q R S T, .k6 A B D E F T
]
private def spB11 : List (OrigSpec) := [
  .k6 A B D E G J, .k6 A B D E J K, .k6 A B D E K M, .k6 A B D E M O, .k6 A B D E M Q, .k6 A B D E M R, .k6 A B D E M S, .k6 A B D E M T,
  .k6 A B D F G J, .k6 A B D F J M, .k6 A B D F L M, .k6 A B D G J M, .k6 A B D M O S, .k6 A B D M R S, .k6 A B E F K M, .k6 A B E F M S,
  .k6 A B E F M T, .k6 A B E G J M, .k6 A B E J K M, .k6 A B E J K O, .k6 A B E J K Q, .k6 A B E K M S, .k6 A B E M O Q, .k6 A B E M O R,
  .k6 A B E M O S, .k6 A B E M Q R, .k6 A B E M Q S, .k6 A B E M Q T, .k6 A B E M R S, .k6 A B E M R T, .k6 A B E M S T, .k6 A B F M O Q
]
private def spB12 : List (OrigSpec) := [
  .k6 A B F M Q S, .k6 A B F M S T, .k6 A B K O R S, .k6 A B M O Q R, .k6 A B M O R S, .k6 A B M O S T, .k6 A B M Q R S, .k6 A B M Q R T,
  .k6 A B M Q S T, .k6 A B M R S T, .k6 A D E F K M, .k6 A D E F M Q, .k6 A D E F M T, .k6 A D E J K M, .k6 A D E J K O, .k6 A D E K M Q,
  .k6 A D E K R S, .k6 A D E M R S, .k6 A D F G J M, .k6 A D M R S T, .k6 A E F G J M, .k6 A E F M S T, .k6 A E J Q R T, .k6 A E J Q S T,
  .k6 A E J R S T, .k6 A E M O S T, .k6 A E M Q R S, .k6 A E M Q R T, .k6 A E M Q S T, .k6 A E M R S T, .k6 A F G J M R, .k6 A F G J M S
]
private def spB13 : List (OrigSpec) := [
  .k6 A F M O S T, .k6 A F M Q R T, .k6 A G J M Q R, .k6 A G J M Q S, .k6 A M O Q R S, .k6 A M O R S T, .k6 A M Q R S T, .k6 B D E F I J,
  .k6 B D E G J M, .k6 B D E I J M, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J K Q, .k6 B D E K M O, .k6 B D E K Q R, .k6 B D E M O Q,
  .k6 B D E M O R, .k6 B D E M O S, .k6 B D E M Q R, .k6 B D E M Q S, .k6 B D E M Q T, .k6 B D E M R S, .k6 B D E M R T, .k6 B D E M S T,
  .k6 B D F G J M, .k6 B D G J M O, .k6 B D G J M Q, .k6 B D G J M R, .k6 B D G J M S, .k6 B D G J M T, .k6 B D G K M O, .k6 B D G K R S
]
private def spB14 : List (OrigSpec) := [
  .k6 B D G M R S, .k6 B D J K M Q, .k6 B D J K M S, .k6 B D J K O Q, .k6 B D J K O R, .k6 B D J K Q R, .k6 B D J L O Q, .k6 B D J L O R,
  .k6 B D J Q R S, .k6 B D M Q R S, .k6 B D M R S T, .k6 B E F G J M, .k6 B E J K M O, .k6 B E J K M Q, .k6 B E J K M S, .k6 B E J K O Q,
  .k6 B E J K O R, .k6 B E J K O S, .k6 B E J K Q R, .k6 B E J K Q S, .k6 B E J K R S, .k6 B E J L O Q, .k6 B E J L O R, .k6 B E J Q R S,
  .k6 B E M O R S, .k6 B E M O S T, .k6 B E M Q R S, .k6 B E M Q R T, .k6 B E M Q S T, .k6 B E M R S T, .k6 B F J K O Q, .k6 B F J K Q S
]
private def spB15 : List (OrigSpec) := [
  .k6 B F M O R S, .k6 B F M O S T, .k6 B F M Q R S, .k6 B F M Q R T, .k6 B F M Q S T, .k6 B F M R S T, .k6 B M O Q R S, .k6 B M O R S T,
  .k6 B M Q R S T, .k6 D E M Q R S, .k6 D F G J M O, .k6 D F G J M Q, .k6 D F G J M R, .k6 D F G J M S, .k6 D F G J M T, .k6 D F G K M O,
  .k6 D F G K M Q, .k6 D F G K M R, .k6 E F G J M Q, .k6 E F G J M R, .k6 E F G J M S, .k6 E F G J M T, .k6 E F G K M O, .k6 E F G K M Q,
  .k6 E F G K M R, .k6 E F G K M S, .k6 E F J K O Q, .k6 E F J K O R, .k6 E F J K O S, .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J K R S
]
private def spB16 : List (OrigSpec) := [
  .k6 E F J L O Q, .k6 E F M O S T, .k6 E F M Q R S, .k6 E F M Q R T, .k6 E F M Q S T, .k6 E F M R S T, .k6 E G I L Q R, .k6 E G K M Q R,
  .k6 E G K M R S, .k6 E G K M S T, .k6 E J K O R S, .k6 E J K Q R S, .k6 E J K R S T, .k6 E J O R S T, .k6 E J Q R S T, .k6 E K O Q R S,
  .k6 E M O Q R S, .k6 E M O R S T, .k6 E M Q R S T, .k6 F M Q R S T, .k6 K L O Q R S, .k6 K L O R S T, .k6 K L Q R S T, .k6 K M Q R S T,
  .j44 A J B D F G, .j44 A J B D F I, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B E F G, .j44 A J B E F I, .j44 A L B E D F, .j44 A L E F B D
]
private def spB17 : List (OrigSpec) := [
  .j44 A M B D G J, .j35 A M B D E F, .j35 A M B D F J, .j35 A M B D F L, .j35 A M B D G J, .j35 A M B D J K, .j35 A M B F G J, .j35 A M B F I J,
  .j35 A M E B D F, .j35 A M E B D L, .j35 A O M B D E, .j35 A O M B E F, .j35 A O M B E K, .j35 A O M E F K, .j44 A Q F J I K, .j35 A Q M B D E,
  .j35 A Q M B E F, .j35 A Q M B E K, .j35 A Q M B E M, .j35 B J E D E I, .j35 B J E D F I, .j35 B J E D G I, .j44 B L E J D G, .j44 B L E J D I,
  .j44 B L E K D G, .j44 B L E K D I, .j44 B L E K F G, .j35 B M E D G J, .j35 B M F D G J, .j35 B O K D J L, .j35 B O M D E K, .j35 B O M D E L
]
private def spB18 : List (OrigSpec) := [
  .j35 B O M D G J, .j35 B O M D J K, .j35 B O M D J L, .j35 B O M E J K, .j35 B O M E J L, .j35 B O M F G L, .j35 B Q M D E K, .j35 B Q M D G J,
  .j35 B Q M D J K, .j35 B Q M D J L, .j35 B Q M E J K, .j35 B Q M E J L, .j35 B Q M E L O, .j35 B R M D E K, .j35 B R M D E L, .j35 B R M D G J,
  .j35 B R M D J L, .j35 B R M D K Q, .j35 B R M D M Q, .j35 B R M E J K, .j35 B R M E J L, .j35 B R M E L O, .j35 B R M J L O, .j44 D L E G G I,
  .j44 D L E J F G, .j44 D L E J F I, .j44 D L E J G I, .j44 D L E K F G, .j44 D L E K F I, .j44 D L E K G I, .j44 D L J K F G, .j44 D L J K F I
]
private def spB19 : List (OrigSpec) := [
  .j44 D L J K G I, .j44 D M E F G J, .j35 D M E F G J, .j35 D M E G I J, .j44 D O E K G L, .j44 D O E L G I, .j44 D Q E J F O, .j44 D Q E M G I,
  .j44 D Q E M L O, .j44 D Q E O G L, .j44 D Q F M G K, .j44 D Q F M L O, .j44 D Q I L F O, .j44 D Q J L F O, .j44 D Q M O G L, .j35 D Q K G I O,
  .j35 D Q M F G J, .j35 D Q M F I O, .j35 D Q M G I L, .j44 D R E O G L, .j44 D R E Q G L, .j44 D R F M L O, .j44 D R J L F O, .j44 D R J L F Q,
  .j35 D R M F G K, .j35 D R M F J L, .j35 D R M G K O, .j35 D R M G L Q, .j35 D R M J L O, .j35 E M F F G J, .j35 E M K F G J, .j44 E O F M J K
]
private def spB20 : List (OrigSpec) := [
  .j35 E O M F G J, .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F J K, .j35 E O M G K M, .j44 E Q F J G K, .j44 E Q F K G L, .j44 E Q F K L O,
  .j44 E Q F M G K, .j44 E Q F M J K, .j44 E Q F M L O, .j44 E Q F O J K, .j44 E Q K O G I, .j44 E Q K O J L, .j44 E Q M O F G, .j44 E Q M O F I,
  .j44 E Q M O G I, .j44 E Q M O J K, .j44 E Q M O J L, .j35 E Q K G I O, .j35 E Q M F G J, .j35 E Q M F G K, .j35 E Q M F G L, .j35 E Q M F I L,
  .j35 E Q M F I O, .j35 E Q M F J K, .j35 E Q M F L O, .j35 E Q M G I K, .j35 E Q M G I L, .j35 E Q M G I O, .j35 E Q M G J M, .j35 E Q M G L O
]
private def spB21 : List (OrigSpec) := [
  .j35 E Q M J K O, .j35 E Q M J L O, .j35 E Q M K L O, .j35 E Q O F G L, .j44 E R F J G K, .j44 E R F K L O, .j44 E R F M L O, .j44 E R F O G L,
  .j44 E R F Q G L, .j44 E R K O F G, .j44 E R K O F I, .j44 E R K Q F I, .j44 E R K Q G I, .j44 E R K Q J L, .j44 E R M O G I, .j44 E R M O J K,
  .j35 E R K G I Q, .j35 E R K J L Q, .j35 E R K L O Q, .j35 E R M F G J, .j35 E R M F G K, .j35 E R M F G L, .j35 E R M F J K, .j35 E R M F L O,
  .j35 E R M G I K, .j35 E R M G I L, .j35 E R M G I O, .j35 E R M G I Q, .j35 E R M G K M, .j35 E R M G L O, .j35 E R M G L Q, .j35 E R M J K O
]
private def spB22 : List (OrigSpec) := [
  .j35 E R M J K Q, .j35 E R M J L O, .j35 E R M J L Q, .j35 E R M K L O, .j35 E R M K L Q, .j35 E R M K O Q, .j44 E S M R J K, .j35 E S M F G L,
  .j35 E S M G I R, .j35 E S M G J M, .j35 E S M G K M, .j35 E S M G L R, .j35 E S M J K O, .j35 E S M J K Q, .j35 E S M J K R, .j35 E S M J L R,
  .j35 E S M J Q R, .j35 E S M K L R, .j35 E S M O Q R, .j35 E T F G J M, .j35 E T M J O S, .j35 E T M J Q R, .j35 E T M J Q S, .j35 E T M J R S,
  .j35 E T M O R S, .j35 E T M Q R S, .j44 F Q K O G L, .j35 F Q M J K O, .j35 F S M J K Q, .j35 F S M J Q R, .j35 F S M K Q R, .j35 F S M O Q R
]
private def spB23 : List (OrigSpec) := [
  .j35 F T M J O S, .j35 F T M J Q R, .j35 F T M J Q S, .j35 F T M J R S, .j35 F T M K R S, .j35 F T M O R S, .j35 F T M Q R S, .j44 G O J K K M,
  .j44 G Q J K I L, .j44 G Q J K I O, .j44 G Q J K L O, .j44 G R J K I O, .j44 G R J K I Q, .j44 G R J K L O, .j44 G R J K L Q, .j44 G R J O I Q,
  .j44 G R J O L Q, .j44 G R J Q I L, .j44 G R J Q I O, .j44 G R J Q L O, .j44 G R K O I Q, .j44 G R K O L Q, .j44 G R K Q I O, .j35 G R M I L Q,
  .j44 G S J K I O, .j44 G S J O L R, .j44 G S J Q L R, .j44 G S J R L O, .j44 G S J R L Q, .j44 G S K O L R, .j44 G S K Q L R, .j44 G S K R L O
]
private def spB24 : List (OrigSpec) := [
  .j44 G S K R L Q, .j44 I S L O K L, .j44 I S L O O Q, .j44 I S L R Q R, .j44 J R M Q K M, .j44 J R M Q L O, .j35 J R M L O Q, .j44 J S M R K M,
  .j44 J S M R L O, .j35 J S M L O Q, .j35 J S M O Q R, .j44 J T M S O R, .j35 J T M L O S, .j35 J T M L R S, .j35 J T M O R S, .j35 J T M Q R S,
  .j44 K R M O L Q, .j44 K R M Q L O, .j35 K R M L O Q, .j44 K S M O L R, .j44 K S M O O R, .j44 K S M Q L R, .j44 K S M R L O, .j44 K S M R L Q,
  .j44 K S M R O Q, .j44 K S M R O R, .j44 K S Q R L O, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S M O Q R, .j44 K T M Q R S, .j44 K T M R L Q
]
private def spB25 : List (OrigSpec) := [
  .j44 K T M R O Q, .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S L Q, .j44 K T M S O Q, .j44 K T M S O R, .j44 K T M S Q R,
  .j44 K T Q R O S, .j44 K T Q S O R, .j44 K T R S O Q, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L R S, .j35 K T M O Q R, .j35 K T M O Q S,
  .j35 K T M O R S, .j35 K T M Q R S, .j35 M T Q O R S, .j35 M T R O Q S, .j35 M T S O Q R
]

private def origSpecsB : SpecTree := .node (.node (.node (.node (.leaf spB0) (.node (.leaf spB1) (.leaf spB2))) (.node (.leaf spB3) (.node (.leaf spB4) (.leaf spB5)))) (.node (.node (.leaf spB6) (.node (.leaf spB7) (.leaf spB8))) (.node (.node (.leaf spB9) (.leaf spB10)) (.node (.leaf spB11) (.leaf spB12))))) (.node (.node (.node (.leaf spB13) (.node (.leaf spB14) (.leaf spB15))) (.node (.leaf spB16) (.node (.leaf spB17) (.leaf spB18)))) (.node (.node (.leaf spB19) (.node (.leaf spB20) (.leaf spB21))) (.node (.node (.leaf spB22) (.leaf spB23)) (.node (.leaf spB24) (.leaf spB25)))))

private def rsB0 : List (List Lit × List Cid) := [
  ([P K M T,N J M T],[a1,a8,a K F,u9,a K G]), ([O9,A4,F8,B3,A0],[a4,a0,a3,a1,a5,a2,a8,b B O,y7,e8,h8,g4,a B Q,d2,u9,b O F,b O G,b Q G,b O J,a E S,a E E,a D R,b7,a E D,a T I,a M S,b Q M,c4,u6,d E R,b D R,b S O,q4,a D K,b L K,f2,c K Q,b K Q]),
  ([A7,G2,A0,A4,B3,F8],[a4,a0,a3,a1,a2,a6,a8,d F E,n0,y7,e8,h8,g4,a S I,c D D,a D D,b J K,b Q M,c F K,a F A,b B S,u6,d E R,b D R,b R A,b R Q,c A J,c M R,c I Q,a T I,x8,b Q G,a O R,e7,b K E,b K K,d D O,d E T,b A G,c O Q]), ([E2,A4,A0,P G I R,X4,B3,P I J M],[a4,a0,a5,b A M,b D M,b O I,c J A,t6,b O Q,b Q B,c O O,d E T]),
  ([A4,Q0,A1,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,h7,n0,d1,d4,g9,h8,g4,t2,b I K,c D D,a G M,i9,b E E,a G L,d F E,a S I,a F A,b T T,c A D,d B L,u6,a J F,d E M,d E R,d E S,a J K,b D R,b D T,b B E,c A J,c M R,a J T,a T I,c B T,d F F,b F Q,d F G,a M S,b J B,c9,c I T,a R E]), ([A2,O5,E0,D5,A1,A0],[a4,a0,a3,a1,a5,a2,a8,h7,q6,h8,g4,d2,a F O,b I S,a L M,b F M,a G M,a S I,c B O,a G L,a F A,b T T,d B D,c B T,c M B,c M I,c M S,d A A,a T I,b B K,c9,c I G,a R E]),
  ([O8,O5,E0,D5,A1,A0],[a4,a0,a3,a1,a5,a2,a6,a8,h7,d F J,q6,e8,h8,a F O,b O L,b A R,a L M,b F M,c M O,c B O,c M S,d B D,n4,b T G,a M S,c G J,v1,c F E,d A A,b A A]), ([N K M T,Q0,A0,A1],[a4,a0,a3,a1,a6,a8,d E S,d F I,n0,g9,e8,g4,b D T,b G L,d E K,b E F,d F J,d F K,c B T,d B D,b Q J,b T K,a M S,a E E,a E D]),
  ([P J M T],[a0,a3,a1,a5,a8,e8,h8,g4,b Q M,c0,b T O,c A D,a E E,a S I,a E D,b I Q,a M S]), ([O4,L2,Y3,A0],[a6,u0,b I F,d B D,u6,x4,d F L,a M K]),
  ([A4,B7,G8,O5,M8],[a4,a0,a6,a M G,a L S,d1,a L O,a L T,a J B,d B R,b G Q]), ([A6,K9,O2,M3],[a4,a0,a3,a1,a2,b A M,y7,b R R,a D J,e7,a O I,a T I,a E S,c A K,a F E]),
  ([L2,X4,E5,V7,P B E M,A0,M3,Y3],[a4,a0,a3,a1,a2,a6,a8,d F O,b A M,n0,y7,u9,a G E,e1,b S J,b S K,a I L,b S M,b F R,d B F,d B G,a I K,a L B,b G O,a I M,b E B,d F Q,a K A,b G B,q0,b D Q,b D S,d D G,d E G,z0,d B E,b I B,c T I,b R T,a D J,e7,a O I,a T I,a E S,c A M,a F E]), ([J9,V7],[a1,a8,a K A,u9,a K B]),
  ([U3,B8,A5,E9,A0,L5,B7,S7,K6],[a4,a0,a3,a1,a5,a2,a6,a8,u0,b F E,q6,n0,d4,g9,g4,b A R,u6,b O J,b F K,c T G,d E M,a S L,d B T,b G Q,b E L,b D J,b I B,c Q T,c T I,a Q G,a S T,c E E,b Q G,b L I,a M Q,c G R,c J M]), ([Y0,F7,O7,S7],[a0,a3,a1,a5,a2,a6,a8,y6,a S T,h8,g4,b A R,u9,a G G,b O G,u3,b O J,a S J,a O S,c Q I,c I I,b D D])
]
private def rsB1 : List (List Lit × List Cid) := [
  ([E7,O2,E0,B8,A0,M3,P E L O],[a0,a1,a8,c D O,g9,g4,c I D,a I E,a G M,b L I,a G Q,c E A]), ([E8,B8,A0,E0,P E L O,L4,I0,S7,G4,M3],[a0,a3,a1,a2,a8,g4,x7,u9,a G M,b J T,a G O,d G D,a T J,c Q F,a O G,b R K,a S I,b L J,b L L,o3,c O D,b L I,b0,c I A,b E B]),
  ([Q3,A0,A7,E0,A5,B7],[a4,a0,a3,a1,a5,a2,a6,a8,u0,n0,d4,g9,y7,e8,g4,a F F,u9,u6,d D J,a G T,a D D,b Q K,c F K,c4,b O J,d E M,j8,l4,b S M,b T D,c Q R,d G A,b R F,c Q S,a E A,a O Q,d G B,c T I,b I B,d B E,a S O,b B R,c O E,c I I,x8,b Q G,a O R,a T B,d G E,a O J,c F E,a B G,j6,b L I,c T M,c G Q,a F Q,c B L,d A K,d A Q,w0,c Q B,a Q F,a R Q,a B L,b J R,c O B,c T A]), ([V2,P E J R,A0,L4,D1,S7,L9,E9,M4,R0,N G J R],[a3,a1,a2,d A R,d A L,a F F,c Q B,w0,a Q F,a R Q,a B L,b J R,c O B,c T A]),
  ([G4,M1,F8],[a6,u0,a J B,z0,u6,b G S,d E Q]), ([B8,O8,B7,Y5,F8,A0,A7,I6,A3,E0,O5,B4],[a4,a0,a3,a1,a5,a2,a6,a8,a K O,q6,g9,y7,e8,a R D,b G O,u9,d A S,b F M,a G T,a D D,a D J,c F K,c4,b O J,a B O,a T B,b R F,b S M,b T D,a E A,c Q S,a S R,a O J,c F E,c O E,a B G,b A A,b L I,c Q M,c T M,a D M,c G Q,z4,a F Q,c B L,v1,d G G,b E M,d G I,c T J,a F O,c Q R,b E Q,b G F,d E G,c M D,h4,a Q F,a R Q,a B K,b J R,c E O,c S S]),
  ([M3,B4,B7,A7,A3,Y5,F8,A0,E0,O5],[a4,a0,a3,a1,a2,a6,a8,q6,d1,g9,a R B,e8,g4,a F F,b G O,b F M,a G T,b M T,b Q K,c F K,c4,u3,j8,a S T,a T B,d D S,d F S,e6,d D F,d G I,c M S,d B E,a O J,b I B,a B G,b K M,c T I,a B I,c R E,c Q R,a K J,b E Q,d E G,c M D,b L F,b M S,a R Q,v1,c L G,a D G,b E M,b J R,a S F,c S S]), ([A8,L2,E0,G5,W6,A5],[a0,a1,a5,a2,a8,g4,u9,b Q G,c I T,b O J,x8,b Q E,c I I,c Q S]),
  ([V3,I0,A3,P B F M,B7,Y5,Q0,E8,O8,X7,E5],[a0,a3,a1,a2,a8,c M G,g4,c T I,a F F,b K B,b R T,c G J,a O E,b E Q,d E G,b R K,b L F,b T A,a S I,c L G,o3]), ([A0,B7,F8,E0,A3,Y5,A7,A5],[a4,a0,a3,a1,a5,a2,a6,a8,d G F,q6,a R B,y7,e8,u9,a J F,b B T,b G O,b F M,b M T,a D D,b Q K,c F K,c4,b O J,a J E,b R F,j8,b B A,a E A,d D S,a S R,d G L,a E E,a O R,a T G,d F S,w3,b S E,a O Q,d G M,b I B,d B E,z0,d D G,b S M,b T D,d G E,c O E]),
  ([B7,G7,A5,A7,F8,A3,Y5],[a4,a0,a3,a1,a2,a6,a8,b A M,n0,g9,y7,e8,b A R,b G L,a E O,b Q K,b Q L,c F K,d G O,j8,b I D,b I I,b I M,b I O,b Q R,d B T,d A F,b B R,b E D,g1,a J A,d D R,d E J,b A T,d G L,c T K,a O R,l8,b S B,c R O,a K D,a D J,d E D,b K O,a O I,e7,a E S,a T I,a F E,c A Q]), ([F7,U7,A1,A0,N A M Q,L4,S7,R2,A7,B4],[a3,u0,a O J,a S B,c F E,d B M,b A D,c Q D,a R Q,b J R,c E R,c T E,c O G]),
  ([D1,U7,A1,A0,N A M Q,L4,S7,R2,A7,L0],[a4,a0,a3,a1,a2,a8,u0,d1,d4,g9,e8,u9,u6,h5,c F K,b J T,d E M,d E S,c E T,d G R,b E L,c O M,c E S,c F G,z8,b A D,c M E,a R Q,b J R,c E R,c T E,c O G]), ([A0,B4,A1,A7,L0,I6,E0,A3],[a4,a0,a3,a1,a2,a8,u0,a M D,b O E,b T G,c B T,c D A,b A M,a O R,y7,e8,d B Q,u6,a M A,a D J,c F K,v1,d E S,b S M,d A A,b D T,w5,a T D,c L I,d G S,a O I,e7,a E S,a T I,a F E,c M I]),
  ([B4,I6,A7,A3,G7,A1],[a4,a0,a3,a1,a2,a6,a8,a M F,n0,a S T,g9,y7,e8,a F F,b G L,m2,z0,a G T,a D J,c F K,c4,a T B,b S J,o9,c M T,d G T,b I D,a J M,c M M,c T I,a O I,c B K,c L I,a B G,o8,i0,c M D,v1,a R Q,c T T,a D I,b J Q,g6,c S M]), ([O0,L4,L9,O8,A1,A3,E5,E8,F2],[a0,a3,a1,a5,a2,a8,a J M,h8,c M M,c T I,b O G,b R T,c G J,b7,o8,i0,c M D,o3,a S I])
]
private def rsB2 : List (List Lit × List Cid) := [
  ([A0,E8,A3,A1],[a1,a2,u0,b T G,u6,c G J,d E S,b D T]), ([I6,A1,A3,G7,A7],[a0,a3,a1,a2,a8,a M F,d I A,a S T,g9,e8,m2,x6,a G T,c F K,c4,b I D,a T B,b S J,o9,a J M,d I B,c T I,c L I]),
  ([E8,E3,A1,A3,O8,Y9,Y4,G7],[a4,a0,a3,a1,a5,a2,a6,a8,x6,a M F,d1,g9,h8,g4,b A R,u9,b D K,b I D,m2,b O G,b O J,b R O,a G R,d D L,c J E,b E I,b S F,c T T,a Q G,a S J,c E E,l1,i0,b D B,c G K,c I I]), ([Y0,P F O R,Y4,I3,A1,B5,B4,A5,B2,R9,A3,F4],[a4,a0,a3,a1,a5,a6,a8,a M D,b T I,a E K,a M S,a Q A,n0,d1,b A I,g9,y7,e8,g4,c1,a M A,a E J,c M T,a D D,a D J,c D K,c E B,c F K,c K O,b Q D,a O A,a R R,i0,l1,c Q I,c J L,b G T,c F F,c F I,c M S,b K D,b E G,d D L,d E A,b E I,b K O,c G I,c R Q,c K E]),
  ([B2,A1,A5,A3,F4,G7],[a4,a0,a1,a5,a2,a6,a8,a M S,a M F,a M M,b D K,b I D,n0,a R B,y7,e8,g4,u9,d I E,m2,z0,a M L,c D R,a D D,b Q L,c F K,b O J,b Q G,c I T,a G R,a J M,b R I,b S J,x8,a M Q,c J R,c J S,c J E,d I F,b D E,a D J,d I G,c M M,c T I,c T T,d A G,a O I,b R G,c R R,a K D,a E R,b K O,c I Q,d E A,b D A]), ([G7,F8,A5,F4,A3,Y5],[a4,a0,a1,a6,a8,u0,a M S,d4,a R B,y7,g4,c1,u6,d G Q,c D R,a D D,d I E,d I I,b R I,b Q G,b T G,d B Q,d E M,d E S,c J R,x8,b D T,t8,c G G,b D D,c I Q]),
  ([W5,N J M S],[a1,a8,a K D,u9,a K E]), ([F2,L9,L4,D5,O8,G3,Y9,L7,A7,B4],[a4,a0,a3,a1,a2,a6,a8,u0,a L K,q6,a J R,d4,y7,e8,a F O,a J D,t2,x4,u6,b F L,a D J,b Q L,c F K,a J G,i9,d E M,c M S,b9,c M R,b I E,a O J,c F E,b D R,a T T,d E E,c M Q,b K O,a S A,c R M,c R R,d A J,d A O,d E I,c M D,b M F,a Q F,a R Q,a B K,b J R,a R A,c S T]),
  ([Q8,X6,A1,B0,D5,D1,L4,P M S T],[a3,a2,a Q F,a R Q,b M D,c E K,n9,c L K]), ([D1,I6,G3,A1,B0,D5,L4,A7,P E K O],[a4,a0,a1,a2,a6,a8,c B Q,a J R,d4,g9,e8,c B K,a K I,i9,a G T,b Q I,c F K,a K Q,a J B,a T B,q3,b G R,d D A,b K G,c L S,b O B,d F B,c E L,b K O,d I M,c R L,c R S,c K S,c F G,d A M,j6,a T F,d8]),
  ([N B M Q,D5,O8,B4,G3,A1,L4,A7,L7,A5],[a4,a0,a3,a1,a5,a2,a6,a8,b A M,g9,y7,e8,g4,a F O,c B K,b B S,a G T,a D D,a D J,v1,a F M,c G G,c G E,c I Q,x8,b Q G,a O R,a T B,d I L,a L D,a S M,d I O,a O I,e7,a E S,a T I,a F E,c M I]), ([D5,B4,A5,A1,G3,A3,A7,L7],[a4,a0,a3,a1,a5,a2,a6,a8,q6,b A M,d4,b F D,g9,y7,e8,g4,c B K,b B S,x7,b F L,a K R,a G T,a D D,a D J,c F K,c4,b S J,o9,c L I,d I Q,i0,a B G,a B J,c E B,c E E,a O I,a O J,f2,a Q D,a E S,c M S,a D F,b Q O,b Q Q,a F E,t2,d D A,n6,c M I,a L D,a Q O,a T I,b D F,e7,a O R,b Q G,c I T,x8,b O S,c I Q,c L O,f1,b T E]),
  ([A8,I4,A1,A6,E9,P J L Q,B0,G5,J3,A5],[a0,a1,a5,a8,g4,b Q G,c I T,x8,b O S,c I Q,c L T,f1,b T E]), ([O2,J3,P B E M,A6,B4,A1,E9,P J L Q,B0,G5,A5],[a4,a0,a3,a1,a6,a O J,a J Q,b A M,y7,d I S,a I L,a D J,a O R,a O I,e7,a E S,a T I,a F E,c A L,h2,b4,b S I]),
  ([I4,I6,I1,P M S T,L7,A7,A1,D1,B0,G3,P E L Q],[a4,a0,a3,a1,a2,a8,a L L,d1,d4,g9,e8,a F F,x7,a F G,b Q I,c F K,c4,c B I,b K O,d D L,l2,l6,c R S,b E I,b D Q,a T F,z6,q3,d D A,v9,c L T,b O B,c E L,c F G,c F J,j6,z8,f2,d8,c S J,b K S,a Q F,c S O,c E M,c L E]), ([D0,S1,G3,I6,F3,X8,R0],[a0,a1,c O A,g9,a T F,a G T,d A M,a T B,c K S])
]
private def rsB3 : List (List Lit × List Cid) := [
  ([B0,B4,A1,G3,A7,L7,A5,A3],[a4,a0,a3,a1,a5,a2,a6,a8,a L L,d I R,n0,d1,d4,g9,y7,e8,g4,b B S,x7,u9,a J B,b D T,a I L,a D D,a D J,b Q I,b Q L,c F K,c4,a G M,b O J,d B J,b9,a G O,a S D,d D L,l2,b E I,b G R,b D Q,d E F,a F K,q3,d D A,d I T,a B G,b K G,b K O,a B I,i0,c R L,c R S,c R T,c G I,b4,a E A,b L D,b M R,a S S,c F O,c F R,c K Q,c I L,x8,b Q G,g8,c F E,z8,i8,a Q F,a R Q,b M D,a D G,v0,b J R,c S O,a S E,c L E,c S R,a S A,d A I]), ([B4,L7,A7,A1,G3,A5,A3],[a4,a0,a1,a6,a8,d I R,d J D,q6,e8,t2,b F L,c F K,c T J,b S J,a T T,c M S,c F E]),
  ([Q8,B5,A1,A3,E8,P E L O,I0,L4,P M S T],[a3,a1,a2,a8,a F D,a Q F,a S I,x7,b M D,o3,a G O,i0,b L J,c G J,c L F,b D T,c S O]), ([F2,L7,A3,A1,O8,E8,N F M Q,K8,A5,E9],[a4,a0,a3,a1,a5,a2,a6,a8,b F F,q6,d1,g9,g4,b B S,t2,x4,b J T,b O J,b F L,a I E,a G M,i9,b R E,b S D,a G Q,b R Q,a E A,a O Q,c I I,b D R,i1,x8,d E E,c L J,b Q G,d J F,a O R,b R K,a O G,c M J,a T K,c D O,c E A,v2,i0]),
  ([B2,A3,A1,A5,F4],[a4,a0,a3,a1,a5,a2,a6,a8,a M S,d I I,b B O,n0,d1,d4,y7,e8,h8,g4,u9,a I L,a D D,b Q I,b Q L,c F K,c4,b O G,b9,b S J,o9,d D K,d D L,a J D,a J G,b G T,a T Q,b5,b J T,b R L,d J G,d D A,l2,b D Q,b R S,t1,b4,b T E,b L D,b S I,b S S,g5,c L R,b A J,c E F,b7,a Q S,o3,c L Q,a S I,a O E,b R K]), ([A3,A1,F4,A5],[a4,a0,a7,a6,u0,a M S,d J I,n0,a I T,u6,c D F,h7,a I L,d F L,b I A,b F T,b4,d F F,d I J]),
  ([O2,B4,D5,V1,S0,J8,P B E M,L2,B5],[a0,a3,a1,a5,a8,a O J,a D I,c A R,a J R,g4,c M S,a B D,i9,b Q A,b S L,j3,c I T,a O R,e7,a T I,b S O,g7,b D R,d E I]), ([B4,D0,D5,F2,G3,L7,A7,A5],[a4,a0,a1,a5,a2,a6,a8,q6,d4,g9,e8,h8,g4,b O L,b B S,t2,x4,b F L,a G T,b Q J,c F K,a F A,c K M,a J T,d D D,d J K,b K J,c M B,c M S,d I L,c I I,a T B,x8,b Q G]),
  ([D0,F2,A5,D5,G3,L7,A7],[a4,a0,a3,a1,a5,a2,a6,a8,d J L,q6,a J R,d4,e8,h8,g4,b O L,b B S,t2,x4,u9,b S A,c G J,b F L,c F K,a F A,a G M,i9,b R M,b S D,a G L,b R Q,d D D,c I I,b D R,x8,d E I,b Q G,b L G,b S L,a O R,c M I,c D T,a T I]), ([E8,O9,I0,O4,J8,P B F M,S0,F8,D5],[a1,a2,b R Q,b S A,c G J,b D R,d E I,b L G,b T B,o3,b A K]),
  ([F2,A1,A7,A5,O4],[a4,a0,a3,a1,a5,a2,a6,a8,n0,d1,d4,g9,y7,e8,h8,t2,u9,b Q J,c F K,c4,b O G,i9,b O J,e5,a L A,b D T,a J T,d B S,a J D,b E E,x4,d F O,b G T,d D D,d J M,a E T,a R Q,a S I,a E S,a D R,b7,a T I,d J O,a D G,a D J,a D K,a O I,f2,a B G,b K J,b K R,c M R,b A K,b D R,b J Q,d I Q,c S L,b L G,d E I]), ([A1,F4,A5],[a4,a0,a1,a2,a6,a8,u0,a M S,d J J,n0,d1,d4,g9,y7,e8,u9,u6,n8,a I L,a D D,b Q J,c F K,t9,o0,h7,b F Q,b I G,e5,a L R,a J B,b B R,a I K,d E L,d E O,a L A,a I M,a J I,b E I,b D Q,b D T,b G T,c L S,d D A,b K G,b S I,d I T,b4,b R S]),
  ([L6,E8,A7,B7,A5],[a4,a0,a1,a2,a6,a8,b G F,n0,e8,a I L,d D J,b Q J,a I O,a I Q,b I F,d A T,b R Q,a M G,b D S,d G Q]), ([O6,E8,A5,F4],[a4,a0,a3,a1,a5,a2,a6,a8,u0,a M S,d J R,b F G,b F I,b F J,n0,g9,e8,g4,u9,u6,b Q J,b O J,b R M,b R O,b I F,a K S,d G Q,a L F,a M G,d D K,d E R,b S B,i4,b B S,b E E,b I E,c T L,a G K,a Q B,a T A,a G J,c E B,u3,b L A,a O T,c G B,c I I]),
  ([E8,F4,A5],[a4,a0,a1,a2,a6,a8,a M S,d J R,d J T,n0,d1,e8,c1,u9,d J S,b R R,t1,a I L,b R L,b R T,a I R,b G B,c T G,b G Q,d B R,b L B,b T F,c E B,b G G,b I E,a Q B,b S B,c T L]), ([N A B M,B1,E9,A6,A4,B7,D6,Y2,F4,P B F M,P B E M],[a0,a3,a1,a5,a2,a8,a B J,a B G,b S G,g9,e8,g4,c B J,f2,a A S,a G T,c E B,c E E,a D E,a D F,d K A,a Q B,a Q L,a O F,c K S,h2,d A B,d7,a T I,b I E,a Q M,e7,b T F,a O R,f1,f8])
]
private def rsB4 : List (List Lit × List Cid) := [
  ([O2,F3,A6,B4,M3],[a4,a0,a3,a1,e7,b A M,y7,a T I,a D J,h2,a O I,a F E,a E S]), ([A0,A4,D1,L4,I6,A7,D6,S2,P E K O,B1],[a4,a0,a3,a1,a8,u0,a L T,b O D,c B S,n0,d1,d4,e8,h8,d B O,u6,a L S,c E L,c D D,c F K,b J S,c T R,d E M,a L G,b K L,z4,a T E,c R B,c F G,j6,b A D,d8,a R Q,b J R,c E K,c T D,c O F]),
  ([A4,A6,A5,F4],[a4,a0,a3,a1,a2,a6,a8,a M S,d J R,d K A,a J O,a J Q,d1,d4,y7,e8,g4,o6,c B J,a M G,a I L,a D D,a D J,b Q I,b Q L,c F K,c4,a F K,a K M,a I R,b6,q3,d B I,b B S,a J B,b G Q,d B R,b S G,b S R,d K B,c K Q,b L B,c F R,f1,c I Q,x8,b Q G,a O R,a T A,d K D,d K E,b G G,b I E,c T L,c T Q,c R O,d B K,b K O]), ([D1,A6,K6,P B E M,B1,A3,U2],[a4,a0,a1,a2,a6,b K F,e1,b K L,b K M,a J Q,d1,c M R,a I L,d D F,i9,b G A,a J B,b G S,d D T,d F A,b E A,c L S]),
  ([A6,F4,A5],[a4,a0,a3,a7,a1,a2,a6,a8,a M S,d J R,d K A,d K F,b B O,d4,y7,e8,g4,b G L,b I L,a D D,b Q J,b Q K,c F K,a K M,b I F,j8,b R B,f6,d K G,c D M,q0,a Q R,a O R,c I Q,b Q G,x8]), ([O2,B4,F6,B8,O3],[a4,a0,a3,a1,a5,a8,b A M,y7,g4,a D J,c D L,a O I,a Q I,a E S,c Q K,c T L,a F E,b Q D,c A Q,c I T,a T I,a O R,e7]),
  ([F4,A5],[a4,a0,a3,a1,a2,a6,a8,u0,a M S,d J R,d K A,d K I,n0,g9,y7,e8,g4,a F F,x7,u6,b D Q,b D R,b D S,a D D,b Q J,b Q K,b Q L,c F K,b I F,j8,b9,c B F,d G Q,a K S,a L F,a M G,d D I,d D K,d E R,i4,a J D,i6,b E E,x4,b D L,b I E,b G T,d E E,d K J,a B G,b K O,b L A,c R O,c F T,c T L,a E M,a T A,a E L,b Q G,a O B,a M R,c F F,c K F,c R Q]), ([A4,F8,A5,K9,D1,Y5],[a4,a0,a3,a1,a5,a2,a6,a8,u0,d K K,a A R,a L F,b A M,b B O,n0,d4,g9,a R B,h8,g4,c B J,b A R,x7,u9,u6,a E D,c D R,a F I,c T F,b J T,b L M,d E R,a E E,a F J,d3,c F A,c F B,n4,b T L,b T M,c I T,a L S,t6,a M R,j8,b9,a D A,b L S,a K T,d D K,a B G,c Q I,b B S,b E E,x4,b L B,b G T,a F S,d E E,a F R,b K O,c F Q,c R Q,c R S,a E B,c I L,a O D,b L Q,b L R,a B S,d D D,a B F,a G F,b8,c M S,t2,l2,b D L,b I E,c K F,c O R,c F M,a Q I,c D G]),
  ([B2,O3,K6,K8,D8,E0,I4,I3],[a4,a0,a3,a1,a5,a6,b I J,n0,d1,g9,b A R,b Q D,c Q I,c Q S,a J G,b E D,d D L,d B T,b I O]), ([B8,E9,A5,O3,A3,E0,P A B M],[a4,a0,a3,a1,a5,a2,a6,a8,u0,d K K,q6,b A E,d4,g4,a F F,b A R,x7,u9,u6,a E D,a I I,c I R,c B G,b O J,a E E,a G S,b Q T,a D T,n4,c I T,t6,b Q D,h6,c Q G,c Q I,c Q S,d E M,a I S,d B A,b R D,d G A]),
  ([N G I Q,E0,A5,P A B M],[a4,a0,a3,a1,a6,a8,d K K,n0,d1,a Q I,b B B,b B D,g4,b A R,u9,b M O,c D G,c I R,j8,b Q S,d B S,d K O,l4,d D F,a J F,a J J]), ([U2,Y5,K6,I3],[a4,a0,a5,a6,n0,b Q D,b Q E,l4,d D S,b G O]),
  ([A0,E9,A5,U3,S7,A3,P A B M],[a4,a0,a3,a1,a5,a2,a6,a8,u0,d K K,a G E,q6,n0,d4,g9,a F F,b A R,x7,u9,u6,b F K,b F M,c I R,c Q L,b O J,d E M,c M T,l4,a S L,b E L,x5,b L I,a D M,c G E,c G G,c O M,d G A,d E S]), ([E9,A3,P A B M,P D G O,G7,A5,S7],[a4,a0,a3,a1,a5,a2,a6,a8,d K K,a G E,b A E,n0,d1,g9,b A R,b G L,u9,a E D,c I R,y9,b O J,a E E,b Q T,c J F,a D T,n4,a E F,t6,c Q S,c Q I,c Q K,b E G,d K S,d E A,b D K,b G T,b I E,b Q F,i0,d D L,c R Q,b E I,c K E,c G I]),
  ([O6,D1,A5],[a4,a0,a3,a1,a5,a2,a6,a8,u0,a A R,d K K,b A O,b B Q,b D O,b F G,b F I,b F J,n0,g9,a R B,h8,g4,b A R,x7,u9,u6,a E D,d K L,c D R,a F I,b J T,b L M,a E E,b G L,a F J,c F A,c F D,n4,b T L,b T M,c I T,a D Q,t6,a M T,j8,b9,a D A,d K R,a B G,c Q S,c R A,b E D,b E G,x5,d B T,d E A,b L Q,b K O,d B S,a G E,d K T,c D G,c D I,a Q G,a Q J,c M M,c Q J,d0,b I B,b I D,a Q T,i0,d E S,c G E,c O K]), ([A0,S0,A1],[u0,a M K,u6,d F L])
]
private def rsB5 : List (List Lit × List Cid) := [
  ([N A F G,B3,E4,G3,D8,A6,E3,G5,P A B M,A4],[a4,a0,a3,a1,a5,a2,a8,d4,a E E,a E S,a Q J,g9,m0,o6,x7,a E T,a G T,c I T,a F K,a Q L,b O Q,b T R,c K S,c O O,d D D,b L B,b Q A,c F O,c M F,c M R,c I L,b G R,b E O,c R S,d F B,b Q F]), ([S7,A1,A6,A5,P A B M],[a4,a0,a3,a1,a5,a2,a6,a8,d J R,a J Q,b A E,d1,d4,g9,g4,b O K,f6,b A R,a E D,a I L,a D T,a K M,n4,c I R,a E E,b G B,b6,t6,a J D,b B S,b T J,b T M,c I T,d L B,q3,b9,b G T,d D L,d D A,b E I,b O S,c L T,d L D,c D G,b R A,d I S,b F T]),
  ([A1,A6,A5,P A B M],[a0,a3,a1,a5,a6,a8,u0,d J R,d L E,a J Q,g4,u6,a E D,a I L,a E E,b T L,c I T,j8,b Q D,d K R,b I I,b4,d F L]), ([D1,A5],[a4,a0,a3,a1,a5,a2,a6,a8,a A R,d K K,d L A,b A M,n0,d1,a R B,g4,b A R,a E D,o6,a J O,w6,b L O,a I L,c D R,a E E,a F K,c F A,n4,b T J,b T K,b T L,c I T,t6,q3,j8,a D A,a B G,d L F,b I F,e1,l1,c M S,b G Q,b B R,d B R,d K G,f6,c R B,b G B,c I L,b L B,c F O]),
  ([A0,W6,A5,B7,K2,N I L R,B8,P A B M],[a4,a0,a3,a1,a5,a2,a8,u0,d K K,d L G,a M B,a B A,a B B,b L I,b A E,b B O,d1,d4,b A S,g9,h8,g4,z1,x7,u9,u6,a E D,a M E,b M A,c G M,a E I,a F I,b O J,d E M,a E E,a E G,a D M,i2,a F J,a D T,n4,a J L,b E L,u3,c G E,f7,j0,a D Q,a J K,a G A,c I B,c K I,a A T,b A Q,b G Q,a F T,a B E,c D L,c D M,f2,c G S,c K K,c O S,d B R,j2,a Q G,a Q T,a Q M,a O M,a D L,c J D,c J Q,c F O,c5,b I B,c O J,z5,d E R,n1,b E S,c I E]), ([S7,P A B M,B7,A5],[a4,a0,a3,a1,a5,a2,a6,a8,d K K,d L G,q6,b A E,d1,g9,h8,g4,a F F,b A R,x7,u9,a E D,a I I,a F I,c Q L,b O J,a E E,a G S,a F J,a D T,n4,b Q G,b T K,b T M,c I T,t6,a M R,b I F,b9,c Q G,c Q I,a G E,l1,b G Q,c Q T,c R B,h0,b E K,x5,d D F,y0,d E B,j0,d L I,b Q F,d B R,b D L,b G G,b G T,b I E,c R Q,d K J,h6,c K F,a B R,b E E,b G L,c F T,b L B]),
  ([U2,D6,I3,D8,O8,K6],[a4,a0,a3,a1,a5,a2,a6,d K R,b F E,n0,d1,g9,b J D,b Q D,b Q E,b A R,b D S,b O J,a I L,d K K,b F S,d D F,c B E,c M R,n4,a I M,h0,b G S,b G A,d B R,d F A,b O R,c L T]), ([B7,A5],[a4,a0,a3,a1,a5,a2,a6,a8,u0,d K K,q6,b A E,n0,d1,d4,g9,a R B,h8,g4,b A R,x7,u9,u6,a E D,a I I,c D R,a F I,b O G,c I R,b O J,a E E,a G S,a F J,c I F,a D T,n4,a D O,b T K,b T L,b T M,c I T,t6,b I F,j8,b9,b O T,b2,l1,b G F,b G Q,d L K,c Q O,c Q T,c R B,d L J,h0,b E K,x5,c E D,c E E,d D F,d E B,j0,v3,a Q E,a Q G,a Q I,a Q M,b Q F,d B R,c M A,c Q K,c R F,a G B,b I B,b I E,d8,d B T,b R J,d E M,b E D,a I G,c K L,a Q Q,b E S,b T F,d E R,c F O,c O I]),
  ([L2,G5,E3,I4,D8,G2,G8,A1,S7],[a4,a0,a3,a1,a5,a6,a8,c Q S,d1,d4,a E E,a E S,g9,g4,a J D,x4,b T M,c I T,d L B,b9,b G T,d D L,d D A,d D D,a J G,b E I,b O S,b Q A,b B B,c L T,c M F,c M S,b G R,t2,b T E,l2,d F B,o1,b Q F,c F O,c R S,c I L]), ([N A F G,S7,E2,A1],[a4,a0,a3,a1,a5,a2,a6,a8,u0,b A E,n0,a B M,a E D,a Q G,a Q J,g9,m0,x7,u9,u6,a Q R,a E E,a G T,b O J,b T M,a Q L,a D T,c I I,b9,b T Q,b T R,t6,c Q J,d L M,b E E,c R A,d B S,d D K,c I L,b I D,b T G,d E S,c G E,c O L]),
  ([K1,A5],[a4,a0,a3,a1,a5,a2,a6,a8,d K K,d L G,d L L,n0,d1,g9,g4,b A R,u9,b M Q,c D L,c E E,b O J,b9,b R M,d L F,n4,d D L,b D Q,b E I,l2,c G K,t2,i0,b S D,d B S,b E E]), ([A5],[a4,a0,a3,a1,a5,a6,a8,u0,d K K,d L L,x3,n0,g9,g4,x7,u6,a E D,d L O,a I L,a G T,a E E,a Q L,b T L,c I T,y2,b Q D,d K R,b I I,b4,d F L]),
  ([A0,A1],[a4,a0,a3,a1,a5,a6,a8,u0,g3,h7,d L B,n0,d4,e8,h8,g4,x7,d B Q,u6,d2,t2,x4,b J K,a F I,a G M,d E M,d E S,a S I,a F J,a G L,b D T,a F A,b T T,b I T,a J T,d B S,b O E,c B T,c E Q,c M B,c M I,c M T,d A A,a T I,a R J,c9,a R E,c I K,c I T,b B M,b J F,e3,l3]), ([I3,V3,A1,O0,B5],[a4,a0,a3,a1,a5,a2,a6,a8,g3,n0,e8,h8,g4,b A R,x7,b J B,b J E,d2,b J K,a F I,c M T,a S I,a F J,c M B,b I T,x5,b3,c T I,c T T,a F O,c R R]),
  ([E0,A1],[a4,a0,a3,a1,a5,a2,a8,g3,d L S,n0,d1,g9,e8,h8,g4,x7,d2,a G T,b J K,a G M,a S I,c I S,f4,a G L,a F A,c A B,b9,d D K,d D L,b I D,z9,a L J,a J M,d L T,c I T,a R E,a S T,a T B,c9,c T I,c A F,a T I,c B K,d B S,c M I,o8,c A T,b M J,c J J,c E G]), ([A3,X4,B9,B5,A1],[a0,a1,a5,a8,g3,b M J,d M A,g9,e8,d2,c E G,a I E,a E O,c I S,a E Q,c A T,c E I,c J K,a R O])
]
private def rsB6 : List (List Lit × List Cid) := [
  ([X4,B5,J8,B9,A1],[a4,a0,a3,a1,a5,a2,a6,a8,g3,a M A,d M A,d M B,d1,a R B,e8,h8,a F F,x7,d2,x4,i9,b O A,c B G,a S I,c I S,b D I,a L A,a F A,c9,b D T,a T I,c A J,c A O,b D R,d E I,b M L,c B B,c E G,f5]), ([B5,D2,A1],[a4,a0,a3,a1,a5,a6,a8,g3,d L S,d M A,d4,g9,g4,x7,d2,a J D,a G T,a I E,a G M,c I T,a S I,b G T,a G Q,a R E,a T B,b M B,v4,c A F,a T K,d D D,d M D,g2,c M J,a R O,c D Q]),
  ([D2,A1],[a4,a0,a3,a1,a5,a6,a8,g3,d L S,d M A,d M E,n0,d4,g9,e8,h8,g4,x7,d2,a J D,t2,a I L,a G T,a G M,c I T,a S I,c I S,b G T,a G L,a R E,a T B,a F A,c9,c A E,c A I,a T I,d D A,l2,b D Q,c A L,h2,b4,c B R,b M I,c A S,c E G,a T L]), ([B0,A1],[a4,a0,a3,a1,a5,a2,a6,a8,g3,h7,d M A,d M F,n0,d1,d4,e8,h8,g4,a F F,x7,u9,a A S,d2,a J D,a D B,b J A,b J E,b J F,a I L,b J K,a F I,a G M,b J T,a S I,b G T,c L B,c R I,c R J,c R T,a F J,a G L,a F A,c K R,c R S,d D A,d B J,d D L,l2,b I T,b J L,a S D,b D Q,h2,c R L,a T I,b4,c9,c S B,a R E,d A I,c I K,y4,b B L,c J I,c J O,c E J,b O B]),
  ([M6,N E M T,G3,S0,K9,N E M S,B5,O8],[a0,a3,a1,a5,a2,g3,c M Q,h8,g4,c T J,d2,v6,a F O,c R M,a S I,a S K,d E I,c M B,c S E,d A J]), ([A1],[a4,a0,a3,a1,a5,a2,a6,a8,g3,d L S,d M A,d M F,d M G,q6,d1,g9,h8,g4,a A S,b I S,d2,a J D,x4,b J B,b J E,b J F,t2,b F L,a I E,a G M,b J S,a S I,b G T,i9,c M S,a G Q,c M R,b D R,d M I,w5,b B J,a F B,c I G,c M J,a R E,a T K,v4]),
  ([O8,B5],[a4,a0,a3,a1,a5,a2,a6,a8,g3,d M J,n0,d1,e8,h8,g4,b A R,x7,d2,c M T,i9,b J K,a F I,a G M,a S I,c M R,a F J,a G L,a F A,c A A,c M B,b D S,b I T,j8,b E M,x5,d B T,b3,b I B,c T I,a F O,c M I,a T I,c9,a R E,c I T,b J D,b J F,c Q R,c S D,d D J,d E G,b G O]), ([B5],[a4,a0,a3,a1,a5,a6,a8,g3,d M J,d M K,n0,d1,g9,e8,h8,g4,d2,b J B,i9,a G T,b J K,a G M,a S I,c I S,c I T,f4,a G L,a F A,b T T,c A A,a R E,a S T,b I F,j8,c9,d B T,a T I,b I B,c A J,c T I,b D S,c A M,b E Q,d D J,b G O,d E G,b M K,c B A,c E G,c J J]),
  ([A0,K9,B9,B8,U2],[a0,a1,a5,a6,a8,u0,g3,d M L,b M M,g9,e8,u6,d2,c E G,a I E,a E O,d E R,c I S,a E Q,b G L,c B D,c E I,c K D,e9]), ([F8,W3,B9,U2],[a4,a0,a3,a1,a5,a6,a8,g3,d M J,d M L,d1,g9,h8,g4,x7,d2,t2,g1,d G I,a G T,a G M,c8,a S I,a L E,a G L,a T B,a F A,c9,c A G,a T I,d D F,d M M,b I E,d E J,c T L,c A Q]),
  ([B2,Q9,W3],[a4,a0,a3,a1,a5,a6,g3,d M J,d M L,n0,h8,d2,b I E,g1,a I L,a S I,c T L,a F A,c A Q,b G G,d E J,a I R,b D Q,c A K]), ([A6,A0,B1,Q9],[a0,a3,a1,a5,a6,g3,a J Q,h8,d2,a I L,a S I,a F A,c A K,h2,b G B,c B S]),
  ([B9],[a4,a0,a3,a1,a5,a6,a8,u0,g3,d M J,d M L,d1,g9,h8,g4,x7,u6,a A S,d2,a J B,a G T,a I E,a G M,c8,b J S,a S I,b G Q,a G L,a G Q,a T A,a T B,a F A,c9,v4,c A E,a T I,a T J,d B R,d M Q,d M R,b D Q,b D R,d M O,d E R,c Q E,b G L,c T O,c Q F,z4,a F B]), ([K9,A0],[a4,a0,a3,a1,a5,a2,a6,a8,u0,g3,d M L,d M S,q6,e8,h8,g4,x7,u6,b I S,d2,t2,a R E,b F K,b J K,a F I,d E R,a S I,c I T,a F J,b G L,b J D,b J F,b I T,c Q A,f6,c Q S,b D Q,c I G,c R D,d G I,b B I,c J B,c T M,v7,a F Q,d A L,c S F]),
  ([A0],[a4,a0,a3,a1,a5,a2,a6,a8,u0,g3,d M J,d M L,d M S,d M T,n0,d1,d4,e8,h8,g4,x7,u6,d2,a J B,a R E,b D R,a I L,b J K,a F I,d E M,a S I,b G Q,b T J,c I T,o6,b G B,a F J,q3,b J A,b J D,b J F,c B M,b I T,d B R,c K R,c R B,c S G,b O D,c T R,c I K,c E J,v7,b B M,c K A]), ([],[a4,a0,a3,a1,a5,a2,a6,a8,g3,d M J,d M L,d M S,d O A,n0,d1,g9,e8,h8,g4,b A R,x7,g1,a R E,b I E,b I M,a I L,a G T,b J K,a F I,b T L,c I T,f4,a F J,b I I,a D B,b J D,b J E,b I T,b J M,c R B,x5,a R G,c T L,c R O,b E R,b G G,d E J,c K G,a I R,b B G,c K J])
]

private def rupStepsB : StepTree := .node (.node (.leaf rsB0) (.node (.leaf rsB1) (.leaf rsB2))) (.node (.node (.leaf rsB3) (.leaf rsB4)) (.node (.leaf rsB5) (.leaf rsB6)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_B : checkProof initClausesB origSpecsB rupStepsB = true := rfl

private def initClausesC : List (List Lit) := [[P I J K], [P J K L], [A2,P B D E,O9], [B0,A1,A0], [P F G I,P L M O], [P F G I], [P L M O], [P G J K], [N B D E,B6], [N B D E], [N E J K], [N I L O], [V6]]

private def spC0 : List (OrigSpec) := [
  .m1T A B D E, .m2F A B D E, .m3F A B D E, .m1F A B D G, .m1T A B E G, .m1F A B E K, .m3F A B E K, .m1F A B E O,
  .m3F A B J K, .m3F A B J O, .m3F A B J Q, .m1T A D E F, .m3T A D E G, .m1T A D E J, .m3T A D E J, .m2F A D E K,
  .m3F A D E K, .m1F A D G J, .m1F A E G J, .m1F A E I J, .m3F A E J K, .m3F A E J M, .m3F A E J O, .m3F A E J Q,
  .m1F A F G J, .m3T A F I L, .m3F A K M O, .m1F B D E F, .m1F B D E G, .m2F B D E J, .m3F B D E J, .m2F B D E K
]
private def spC1 : List (OrigSpec) := [
  .m3F B D E K, .m1F B D F G, .m1F B D G J, .m1F B D I J, .m1F B E G J, .m1F B E I J, .m2F B E J K, .m3F B E J K,
  .m2F B E J M, .m3F B E J M, .m3T B E J M, .m3F B E J O, .m3F B E J Q, .m3F B E K O, .m3F B E K Q, .m3F B E M O,
  .m3F B J M O, .m3F B K M O, .m3F B K O Q, .m3F B K Q R, .m2T D E F I, .m2T D E F L, .m3T D E F L, .m2T D E G I,
  .m1F D E G J, .m3F D E G K, .m1F D E I J, .m1T D E J K, .m2F D E J K, .m3F D E J K, .m2T D E J M, .m3T D E J M
]
private def spC2 : List (OrigSpec) := [
  .m2T D E K M, .m3T D E K M, .m1F D E K O, .m3F D E K O, .m3F D E K Q, .m3F D E K R, .m2T D F G I, .m3T D F G I,
  .m1F D F G J, .m1F D F G L, .m3T D F L O, .m1T D G I L, .m2T D G I L, .m3T D G I L, .m2T D G K L, .m2F D J K O,
  .m1F D K L M, .m2T E F G I, .m1F E F G L, .m1F E F G M, .m1F E F I J, .m1F E G I M, .m3T E G I M, .m2T E G J K,
  .m1F E G J M, .m2T E I J K, .m1F E I J M, .m1F E I J O, .m1F E I K Q, .m3F E I M Q, .m1F E I M R, .m2F E J K M
]
private def spC3 : List (OrigSpec) := [
  .m3F E J K M, .m2F E J K O, .m3F E J K O, .m1F E J K Q, .m2F E J K Q, .m3F E J K Q, .m2F E J K R, .m3F E J K R,
  .m2F E J K S, .m3F E J K S, .m2F E J M O, .m3F E J M O, .m3F E J M Q, .m1T E J O Q, .m2F E J O Q, .m2T E J O Q,
  .m3F E K L M, .m1T E K M Q, .m1T E K M R, .m1T E K M S, .m3F E K Q R, .m3F E K Q S, .m3T E L O R, .m2F E M O Q,
  .m2F E M O R, .m2F E M R S, .m2F E O R S, .m2T F G I L, .m3T F G I L, .m1T F G I M, .m3T F G I M, .m3T F G M O
]
private def spC4 : List (OrigSpec) := [
  .m1T F I M O, .m3T F I M Q, .m1T F L M O, .m3T F L M O, .m3T F L M Q, .m3T F L Q R, .m2F G I J O, .m2F G I J Q,
  .m3F G I J Q, .m2F G I J R, .m2F G I L M, .m3F G I L M, .m3F G I L O, .m1T G I M O, .m1F G I O R, .m3T G J K M,
  .m3T G J K O, .m1T G J M O, .m2T G J M O, .m3T G J M O, .m2T G J O R, .m1F G L O Q, .m2F G M O R, .m3F G M O R,
  .m3F G Q R S, .m2T I J K L, .m3T I J K L, .m3T I J K M, .m2T I J K O, .m3T I J K O, .m3T I J K Q, .m1T I J K R
]
private def spC5 : List (OrigSpec) := [
  .m3T I J K R, .m1T I J K S, .m2T I J M O, .m3T I J M O, .m2T I J M Q, .m2T I J M R, .m2T I J O R, .m2T I J Q R,
  .m2T I K O Q, .m2T I K O R, .m3T I K O R, .m2T I K Q R, .m2T I K Q S, .m1T I L M O, .m3T I L M O, .m1F I L M Q,
  .m2F I L O R, .m3F I L O R, .m2F I M O Q, .m3F I M O Q, .m2F I M O R, .m3F I M O R, .m2F I M O S, .m2F I M Q R,
  .m2F I O Q R, .m1T J K M O, .m1T J K M Q, .m1T J K M R, .m1T J K O Q, .m2F J K Q R, .m3F J K Q R, .m2F J K R S
]
private def spC6 : List (OrigSpec) := [
  .m3F J K R S, .m2F J K S T, .m3F J K S T, .m2F J M O Q, .m3F J M O Q, .m3F J M O R, .m2F J M Q R, .m2F J O Q R,
  .m3F J O Q R, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K M O Q, .m2F K M O R, .m2F K M O S, .m2F K M Q R,
  .m2F K M Q S, .m2F K M R S, .m1F K O Q R, .m3F K O Q R, .m3F K O Q T, .m2F K O R S, .m2F K O S T, .m2F K Q R S,
  .m2T K Q R S, .m3F K Q R S, .m3T K Q R S, .m2F K Q S T, .m2T K R S T, .m3T K R S T, .m1T L M O Q, .m3T L M O Q
]
private def spC7 : List (OrigSpec) := [
  .m1T L M O R, .m3T L M O R, .m2T L M O S, .m3T L M O S, .m1T L M Q R, .m3T L M Q R, .m3T L O Q R, .m3F L O R T,
  .m1F M O Q R, .m1T M O Q R, .m3F M O Q R, .m3T M O Q S, .m2F M O R S, .m3F M Q R S, .m1F O Q R S, .m2F O Q R S,
  .m2T O Q R S, .m2T O Q S T, .m3T O Q S T, .m2F O R S T, .m2T O R S T, .m2F Q R S T, .k5 A B D F I, .k5 A B D F L,
  .k5 A B D F O, .k5 A B D F Q, .k5 A B D G I, .k5 A B D G L, .k5 A B D I L, .k5 A B D J M, .k5 A B D K L, .k5 A B E F L
]
private def spC8 : List (OrigSpec) := [
  .k5 A B E G L, .k5 A B E G M, .k5 A B E J M, .k5 A B F I L, .k5 A B F L O, .k5 A B F L Q, .k5 A B G I L, .k5 A D E F L,
  .k5 A D E J M, .k5 A D F I L, .k5 A D F L Q, .k5 A D G I L, .k5 A D G I M, .k5 A D J M Q, .k5 A D J M R, .k5 A D J O Q,
  .k5 A E G I L, .k5 A E I R S, .k5 A F G I L, .k5 A F G I M, .k5 A F L M O, .k5 A G J K L, .k5 A I J K L, .k5 B D F I L,
  .k5 B D G I L, .k5 B D G I M, .k5 B D M O S, .k5 B E G I L, .k5 B E G M R, .k5 B E I R S, .k5 B E J M O, .k5 B E M Q R
]
private def spC9 : List (OrigSpec) := [
  .k5 B E M R S, .k5 B F G I L, .k5 B F G I M, .k5 B G I O R, .k5 B G J K L, .k5 B I J K L, .k5 B I J K O, .k5 D E F G I,
  .k5 D E F I L, .k5 D E F I M, .k5 D E G I L, .k5 D E G I M, .k5 D E G M O, .k5 D E G M Q, .k5 D E G M R, .k5 D E I M O,
  .k5 D E J M O, .k5 D E J M Q, .k5 D E J M R, .k5 D E J O Q, .k5 D E J O R, .k5 D E J Q R, .k5 D E K M O, .k5 D E K M Q,
  .k5 D E K M R, .k5 D E K M S, .k5 D E K O Q, .k5 D E K Q S, .k5 D E M O R, .k5 D E M R S, .k5 D F G I L, .k5 D F G I M
]
private def spC10 : List (OrigSpec) := [
  .k5 D F G I O, .k5 D F I Q R, .k5 D F I Q S, .k5 D F I R S, .k5 D F L O S, .k5 D G I J K, .k5 D G I L Q, .k5 D G I M O,
  .k5 D G I M Q, .k5 D G I M R, .k5 D G I O R, .k5 D G J K L, .k5 D G L O Q, .k5 D G L O R, .k5 D G M O T, .k5 D I J K L,
  .k5 D I M O R, .k5 D I M Q R, .k5 D I M Q S, .k5 D I M R S, .k5 D J K O R, .k5 D J K Q R, .k5 D L M O R, .k5 D L O R S,
  .k5 E F G I L, .k5 E G I L Q, .k5 E G I L R, .k5 E G I M R, .k5 E G I O Q, .k5 E G I Q S, .k5 E G J K L, .k5 E G M Q S
]
private def spC11 : List (OrigSpec) := [
  .k5 E I J K L, .k5 E I J K Q, .k5 E J M O R, .k5 E K M Q R, .k5 E K Q R S, .k5 E K R S T, .k5 E L M O Q, .k5 E L R S T,
  .k5 F G I K L, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R, .k5 F G I L Q, .k5 F G I L R, .k5 F G I M O, .k5 F G I M Q,
  .k5 F G I M R, .k5 F G I M S, .k5 F G I M T, .k5 F G I O Q, .k5 F G I O R, .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q S,
  .k5 F G I R S, .k5 F G J K L, .k5 F G L M O, .k5 F G L O R, .k5 F G L R S, .k5 F G M O Q, .k5 F G M O R, .k5 F G M O S
]
private def spC12 : List (OrigSpec) := [
  .k5 F G M Q R, .k5 F G M R S, .k5 F G O Q R, .k5 F G O Q S, .k5 F G O Q T, .k5 F G O R S, .k5 F I J K L, .k5 F I J K O,
  .k5 F I K O R, .k5 F I M O Q, .k5 F I M O R, .k5 F I M O S, .k5 F I M Q R, .k5 F I M Q S, .k5 F I M R S, .k5 F I O Q R,
  .k5 F I O R S, .k5 F I Q R S, .k5 F I Q R T, .k5 F J K Q R, .k5 F J M O Q, .k5 F J M Q R, .k5 F J M Q S, .k5 F J M R S,
  .k5 F L M O Q, .k5 F L M O R, .k5 F L M O S, .k5 F L M O T, .k5 F L M Q R, .k5 F L M R S, .k5 F L O Q R, .k5 F L O Q S
]
private def spC13 : List (OrigSpec) := [
  .k5 F L O Q T, .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L Q R S, .k5 F L Q R T, .k5 F L Q S T, .k5 F L R S T,
  .k5 F M O Q R, .k5 F O Q S T, .k5 F O R S T, .k5 F Q R S T, .k5 G I J K L, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R,
  .k5 G J K M S, .k5 G J K O Q, .k5 G J K O R, .k5 G J K O S, .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S,
  .k5 G J M O Q, .k5 G J M O R, .k5 G J M O S, .k5 G J M O T, .k5 G J M Q R, .k5 G J M Q S, .k5 G J M R S, .k5 G J O Q R
]
private def spC14 : List (OrigSpec) := [
  .k5 G J O R S, .k5 G J Q R S, .k5 G J R S T, .k5 G L M O Q, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R,
  .k5 I J K O Q, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S, .k5 I J K S T, .k5 I J Q R T, .k5 I K O S T,
  .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I M O Q T, .k5 I M O R T,
  .k5 I M O S T, .k5 I M Q R S, .k5 I M Q R T, .k5 I M R S T, .k5 I O Q R S, .k5 J Q R S T, .k5 K Q R S T, .k5 L M O Q R
]
private def spC15 : List (OrigSpec) := [
  .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T,
  .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O R S T, .k5 M Q R S T,
  .k5 O Q R S T, .k6 A B D E G J, .k6 A B D E I J, .k6 A B D E J K, .k6 A B D E K O, .k6 A B D E K Q, .k6 A B D E K R, .k6 A B D E K S,
  .k6 A B D E K T, .k6 A B D E O Q, .k6 A B D E O R, .k6 A B D E O S, .k6 A B D E O T, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T
]
private def spC16 : List (OrigSpec) := [
  .k6 A B D E R S, .k6 A B D E R T, .k6 A B D E S T, .k6 A B D F G J, .k6 A B D G I J, .k6 A B D G I O, .k6 A B D G J O, .k6 A B D G J Q,
  .k6 A B D G J R, .k6 A B D J K O, .k6 A B D J K Q, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T, .k6 A B E J K O, .k6 A B E J K Q,
  .k6 A B E J K R, .k6 A B E J K S, .k6 A B E J K T, .k6 A B E J M O, .k6 A B E K O Q, .k6 A B E K Q R, .k6 A B E K Q S, .k6 A B E K Q T,
  .k6 A B E K R S, .k6 A B E K S T, .k6 A B E M O Q, .k6 A B E O R S, .k6 A B E Q R S, .k6 A B E Q R T, .k6 A B E Q S T, .k6 A B E R S T
]
private def spC17 : List (OrigSpec) := [
  .k6 A B J M Q R, .k6 A B J M R S, .k6 A B K M O Q, .k6 A B K M O R, .k6 A B K Q R S, .k6 A B K Q S T, .k6 A B K R S T, .k6 A B O Q R S,
  .k6 A B O R S T, .k6 A B Q R S T, .k6 A D E J K S, .k6 A D E J K T, .k6 A D E K Q R, .k6 A D E K Q S, .k6 A D E K R S, .k6 A D E K S T,
  .k6 A D E M O Q, .k6 A D E O S T, .k6 A D E Q R S, .k6 A D E R S T, .k6 A D J K O Q, .k6 A D J K O R, .k6 A D J K O S, .k6 A D J K Q S,
  .k6 A D J K R S, .k6 A D J K R T, .k6 A D J K S T, .k6 A D J M O Q, .k6 A E J K O Q, .k6 A E J K O R, .k6 A E J K O S, .k6 A E J K O T
]
private def spC18 : List (OrigSpec) := [
  .k6 A E J K Q R, .k6 A E J K Q S, .k6 A E J K Q T, .k6 A E J K R S, .k6 A E J K R T, .k6 A E J K S T, .k6 A E J M O Q, .k6 A E J M O R,
  .k6 A E J M O S, .k6 A E J M Q R, .k6 A E J M R S, .k6 A E J O Q R, .k6 A E J O R S, .k6 A E J O S T, .k6 A E J Q R S, .k6 A E J Q R T,
  .k6 A E J Q S T, .k6 A E J R S T, .k6 A E K O Q R, .k6 A E K Q R S, .k6 A E K Q S T, .k6 A E K R S T, .k6 A E M O Q R, .k6 A E M R S T,
  .k6 A E O Q R S, .k6 A E O R S T, .k6 A E Q R S T, .k6 A F I J R S, .k6 A F J M O Q, .k6 A K M O Q R, .k6 A K M O R S, .k6 A K O Q R S
]
private def spC19 : List (OrigSpec) := [
  .k6 A K O Q R T, .k6 A K O R S T, .k6 A K Q R S T, .k6 B D E F G J, .k6 B D E G I J, .k6 B D E G J O, .k6 B D E G J R, .k6 B D E G M R,
  .k6 B D E J K O, .k6 B D E J K Q, .k6 B D E J K R, .k6 B D E J K S, .k6 B D E J K T, .k6 B D E J M O, .k6 B D E J M Q, .k6 B D E J M R,
  .k6 B D E K O Q, .k6 B D E K O R, .k6 B D E K Q S, .k6 B D E K Q T, .k6 B D E K R S, .k6 B D E K R T, .k6 B D E K S T, .k6 B D E M O Q,
  .k6 B D E M O R, .k6 B D E Q R S, .k6 B D E R S T, .k6 B D F G J O, .k6 B D F G J Q, .k6 B D F G J R, .k6 B D F I J Q, .k6 B D F J M O
]
private def spC20 : List (OrigSpec) := [
  .k6 B D G I O Q, .k6 B D J K O R, .k6 B D J K O S, .k6 B D J K O T, .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K Q T, .k6 B D J K R S,
  .k6 B D J K R T, .k6 B D J K S T, .k6 B D J M O Q, .k6 B D J M O R, .k6 B D J M Q R, .k6 B E G I J Q, .k6 B E G I K Q, .k6 B E G I M Q,
  .k6 B E G M O Q, .k6 B E G M O R, .k6 B E J K O Q, .k6 B E J K O R, .k6 B E J K O S, .k6 B E J K O T, .k6 B E J K Q R, .k6 B E J K Q S,
  .k6 B E J K Q T, .k6 B E J K R S, .k6 B E J K R T, .k6 B E J K S T, .k6 B E J M O Q, .k6 B E J M O R, .k6 B E J M O S, .k6 B E J M Q R
]
private def spC21 : List (OrigSpec) := [
  .k6 B E J M R S, .k6 B E J O Q S, .k6 B E J O R S, .k6 B E J O S T, .k6 B E J Q R S, .k6 B E J Q R T, .k6 B E J Q S T, .k6 B E J R S T,
  .k6 B E K O Q R, .k6 B E K O S T, .k6 B E K Q R S, .k6 B E M O R S, .k6 B E O Q R S, .k6 B E O R S T, .k6 B E Q R S T, .k6 B J M O Q R,
  .k6 B J M O Q S, .k6 B J M Q R S, .k6 B K M O Q R, .k6 B K M O Q S, .k6 B K M O R S, .k6 B K O Q R S, .k6 B K O Q R T, .k6 B K O R S T,
  .k6 B K Q R S T, .k6 D F I J R S, .k6 D G I M O Q, .k6 E F I J R S, .k6 E F I J S T, .k6 E F M O Q R, .k6 E F M O R S, .k6 E G I J Q R
]
private def spC22 : List (OrigSpec) := [
  .k6 E G I K O Q, .k6 E G I K O R, .k6 E G I K Q R, .k6 E G I K Q S, .k6 E G I K Q T, .k6 E G I K R S, .k6 E G I K S T, .k6 E G I L O Q,
  .k6 E G I L O R, .k6 E G I M O Q, .k6 E G I M O R, .k6 E G I M O S, .k6 E G I M Q R, .k6 E G I M Q S, .k6 E G I M R S, .k6 E I M O Q R,
  .k6 E I M O R S, .k6 E I M Q R S, .k6 E I M R S T, .k6 E I O Q R S, .k6 E I O R S T, .k6 E I Q R S T, .k6 E J K O Q R, .k6 E J K O R S,
  .k6 E J K O S T, .k6 E J K Q R S, .k6 E J K Q R T, .k6 E J K Q S T, .k6 E J K R S T, .k6 E J M O Q R, .k6 E J M O R S, .k6 E J M O S T
]
private def spC23 : List (OrigSpec) := [
  .k6 E J M Q R S, .k6 E J M Q S T, .k6 E J M R S T, .k6 E J O Q R S, .k6 E J O R S T, .k6 E J Q R S T, .k6 E K O Q R S, .k6 E K Q R S T,
  .k6 E M Q R S T, .k6 J M O Q R S, .k6 J M O R S T, .k6 J M Q R S T, .k6 K M O Q R S, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G B E D F,
  .j44 A J B D F G, .j44 A J B E D G, .j44 A J B E F G, .j44 A J D E F G, .j35 A J B D F G, .j35 A J E B D G, .j35 A J E B F G, .j35 A J E D F G,
  .j35 A K B D E G, .j35 A K B D E J, .j44 A M B D F G, .j44 A M B K D E, .j44 A M B K D G, .j44 A M D E F G, .j44 A M E J B D, .j44 A M E K F G
]
private def spC24 : List (OrigSpec) := [
  .j35 A M K B D E, .j35 A M K B D G, .j35 A M K B E J, .j35 A M K B G I, .j35 A M K E F I, .j35 A O B D E K, .j35 A O B D J K, .j35 A O E D J K,
  .j35 A O K B D E, .j35 A O K B E J, .j35 A O K D E J, .j35 A O K D J M, .j35 A O K E G I, .j35 A O K E J M, .j35 A Q B D E K, .j35 A Q B E J K,
  .j35 A Q E F G J, .j35 A Q K B D E, .j35 A Q K B E J, .j35 A Q K E J M, .j35 A R O D E K, .j44 A S E O O R, .j35 B J E D F G, .j35 B J E D G I,
  .j44 B M E J D E, .j44 B M E J D G, .j44 B M E J D I, .j44 B M E J F G, .j44 B M E J F L, .j44 B M E K D I, .j44 B M E K F G, .j44 B M E K F I
]
private def spC25 : List (OrigSpec) := [
  .j44 B M E K F L, .j35 B M J D E G, .j35 B M J D F I, .j35 B M J E G I, .j35 B M K D E G, .j35 B M K D E J, .j35 B M K D E L, .j35 B M K D F G,
  .j35 B M K D F I, .j35 B M K D F J, .j35 B M K D G I, .j35 B M K E G I, .j35 B O E E J K, .j35 B O E F I J, .j35 B O E F I K, .j35 B O J E J M,
  .j35 B O K D E G, .j35 B O K D E J, .j35 B O K D E L, .j35 B O K D G I, .j35 B O K D J M, .j35 B O K E G I, .j35 B O K E J M, .j35 B O K G I M,
  .j44 B Q J O E J, .j35 B Q E D E K, .j35 B Q E D G J, .j35 B Q E D I K, .j35 B Q E E J K, .j35 B Q J E J K, .j35 B Q K D E G, .j35 B Q K D E J
]
private def spC26 : List (OrigSpec) := [
  .j35 B Q K D J M, .j35 B Q K D J O, .j35 B Q K D M O, .j35 B Q K E J M, .j35 B Q K E J O, .j35 B Q K J M O, .j35 B Q O D J M, .j35 B Q O E J K,
  .j35 B Q O E J M, .j35 B R E D I K, .j35 B R K D J M, .j35 B R K D J O, .j35 B R K D M O, .j35 B R O D E K, .j35 B R O E J M, .j35 B R Q D J M,
  .j35 B R Q E G M, .j35 B R Q E J M, .j44 D L E K F G, .j44 D M E J F G, .j44 D M E J F I, .j44 D M E J F L, .j44 D M E J G I, .j44 D M E J G L,
  .j44 D M E J I L, .j44 D M E K F G, .j44 D M E K F I, .j44 D M E K F J, .j44 D M E K F L, .j44 D M E K G I, .j44 D M E K G L, .j44 D M E K I L
]
private def spC27 : List (OrigSpec) := [
  .j44 D M J K F I, .j44 D M J K F L, .j44 D M J K G I, .j44 D M J K I L, .j44 D O E I G I, .j44 D O E J F I, .j44 D O E J F L, .j44 D O E J G I,
  .j44 D O E J G L, .j44 D O E K F I, .j44 D O E K G I, .j44 D O E M F I, .j44 D O E M F L, .j44 D O E M G I, .j44 D O E M G L, .j44 D O G M F I,
  .j44 D O G M F L, .j44 D O J K F G, .j44 D O J K F L, .j44 D O J K G I, .j44 D O J M F L, .j44 D O J M G L, .j35 D O E F I J, .j35 D O E F I K,
  .j35 D O E G I J, .j35 D O E G I K, .j44 D Q E J F I, .j44 D Q E K F L, .j44 D Q E K F O, .j44 D Q E K G I, .j44 D Q E K I J, .j44 D Q E O G I
]
private def spC28 : List (OrigSpec) := [
  .j44 D Q I K F O, .j44 D Q I M F O, .j44 D Q J K L O, .j44 D Q J M F L, .j44 D Q J O F L, .j44 D Q M O F L, .j35 D Q E F G J, .j35 D Q E F I J,
  .j35 D Q E F I K, .j35 D Q E G I K, .j35 D Q E G I O, .j44 D R E O G I, .j44 D R E Q G I, .j44 D R I K F O, .j44 D R I M F O, .j44 D R I M F Q,
  .j44 D R J M F L, .j44 D R J M G L, .j44 D R J O F L, .j44 D R J O G L, .j44 D R M O F L, .j35 D R E F I J, .j35 D R E G I K, .j35 D R E G I O,
  .j35 D R E G I Q, .j35 D R E M O Q, .j35 D S E F I J, .j35 D S E G I K, .j35 D S E G I O, .j35 D S E G I Q, .j35 D S E G I R, .j35 D S E J K R
]
private def spC29 : List (OrigSpec) := [
  .j35 E M J F G L, .j35 E M J F I L, .j35 E M J G I L, .j35 E M K F G L, .j35 E M K F I L, .j35 E M K G I L, .j44 E O G I F L, .j44 E O G M F L,
  .j44 E O J M F I, .j44 E O J M F L, .j44 E O J M G I, .j44 E O K M F L, .j44 E O K M G I, .j35 E O K F I J, .j35 E O K G I L, .j35 E O K G I M,
  .j44 E Q G O F I, .j44 E Q G O F L, .j44 E Q J M F I, .j44 E Q J O F L, .j44 E Q J O G I, .j44 E Q K O G M, .j44 E Q K O I M, .j44 E Q M O F L,
  .j35 E Q J G I M, .j35 E Q K G I M, .j35 E Q K G I O, .j35 E Q K G M O, .j35 E Q K I M O, .j35 E Q K J M O, .j35 E Q O G I J, .j35 E Q O G I K
]
private def spC30 : List (OrigSpec) := [
  .j35 E Q O G I M, .j44 E R G O F L, .j44 E R G Q F I, .j44 E R J M G I, .j44 E R J O F I, .j44 E R J O G I, .j44 E R J Q F I, .j44 E R J Q G I,
  .j44 E R K M J K, .j44 E R K O I M, .j44 E R K O J M, .j44 E R M O F L, .j35 E R K I M Q, .j35 E R K J K Q, .j35 E R K J M O, .j35 E R K J M Q,
  .j35 E R K J O Q, .j35 E R K M O Q, .j35 E R O G I K, .j35 E R O G I M, .j35 E R O G I Q, .j35 E R O I M Q, .j35 E R O J K Q, .j35 E R Q F I J,
  .j35 E R Q F M O, .j35 E R Q G I K, .j35 E R Q G I M, .j35 E R Q G I O, .j35 E R Q G L M, .j35 E R Q G M O, .j35 E R Q I M O, .j35 E R Q J K Q
]
private def spC31 : List (OrigSpec) := [
  .j35 E R Q J M O, .j35 E S K I M R, .j35 E S K I O R, .j35 E S K J K Q, .j35 E S K J K R, .j35 E S K J M O, .j35 E S K J M R, .j35 E S K J O R,
  .j35 E S K M O R, .j35 E S K O Q R, .j35 E S O F J K, .j35 E S O G I K, .j35 E S O I M R, .j35 E S O J K O, .j35 E S O J K Q, .j35 E S O J K R,
  .j35 E S O J M Q, .j35 E S O J M R, .j35 E S O K Q R, .j35 E S Q G I K, .j35 E S Q I M R, .j35 E S Q J K O, .j35 E S Q J K R, .j35 E S Q J M O,
  .j35 E S Q J M R, .j35 E S Q K O R, .j35 E S R G I K, .j35 E S R I M Q, .j35 E S R J K O, .j35 E S R J K Q, .j35 E S R J K R, .j35 E S R J M O
]
private def spC32 : List (OrigSpec) := [
  .j35 E S R J M Q, .j35 E S R K O Q, .j44 E T R S I M, .j35 E T K J M O, .j35 E T K J M Q, .j35 E T K J O S, .j35 E T K O R S, .j35 E T K Q R S,
  .j35 E T O J K R, .j35 E T O J K S, .j35 E T Q I R S, .j35 E T Q J K O, .j35 E T Q J K Q, .j35 E T Q J K R, .j35 E T Q J K S, .j35 E T Q J R S,
  .j35 E T Q O R S, .j35 E T R I O S, .j35 E T R I Q S, .j35 E T R J K O, .j35 E T R J K Q, .j35 E T R J K S, .j35 E T R J R S, .j35 E T R K Q S,
  .j35 E T R O Q S, .j35 E T R O R S, .j35 E T S I O Q, .j35 E T S I O R, .j35 E T S I Q R, .j35 E T S J K O, .j35 E T S J K Q, .j35 E T S J K R
]
private def spC33 : List (OrigSpec) := [
  .j35 E T S J K S, .j35 E T S K O Q, .j35 E T S O Q R, .j44 F M G I I L, .j44 F O G I I L, .j44 F O G M I L, .j44 F Q G I L O, .j44 F R G I L Q,
  .j44 F R I K L Q, .j44 G M J K I L, .j44 G M J K K L, .j44 G O J K I L, .j44 G O J K I M, .j44 G O J M I J, .j44 G Q J K I M, .j44 G Q J K I O,
  .j44 G Q J K L M, .j44 G Q J K L O, .j44 G Q J K M O, .j44 G Q J O I M, .j44 G R J K I M, .j44 G R J K I O, .j44 G R J K I Q, .j44 G R J K L M,
  .j44 G R J K L Q, .j44 G R J K M O, .j44 G R J K M Q, .j44 G R J K O Q, .j44 G R J O I M, .j44 G R J O L M, .j44 G R J O O Q, .j44 G R J Q I K
]
private def spC34 : List (OrigSpec) := [
  .j44 G R J Q I M, .j44 G R J Q L M, .j35 G R J I J Q, .j44 G S J K M R, .j44 G S J K O Q, .j44 G S J Q M R, .j44 G S J R I K, .j44 G S J R M Q,
  .j44 G T J K Q S, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q J M L O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q,
  .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J O M Q, .j44 I R J Q L O, .j44 I R J Q M O,
  .j44 I R K O L Q, .j44 I R K O M Q, .j44 I R K Q L M, .j44 I R K Q L O, .j44 I R K Q M O, .j44 I R M O L Q, .j35 I R J L O Q, .j35 I R J M O Q
]
private def spC35 : List (OrigSpec) := [
  .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J K M R, .j44 I S J K O Q, .j44 I S J K O R, .j44 I S J K Q R, .j44 I S J O M R, .j44 I S J O Q R,
  .j44 I S J Q M R, .j44 I S J R M O, .j44 I S J R M Q, .j44 I S J R O Q, .j44 I S K O M Q, .j44 I S K O M R, .j44 I S K Q L O, .j44 I S K Q M O,
  .j44 I S K Q M R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S K R M O, .j44 I S K R M Q, .j44 I S K R O Q, .j44 I S M O L R, .j44 I S M Q L R,
  .j44 I S M R L O, .j35 I S J L M Q, .j35 I S J M Q R, .j35 I S J O Q R, .j44 I T J K Q S, .j44 I T J K R S, .j44 I T K O Q R, .j44 I T K O Q S
]
private def spC36 : List (OrigSpec) := [
  .j44 I T K O R S, .j44 I T K Q O R, .j44 I T K Q O S, .j44 I T K Q R S, .j44 I T K R O Q, .j44 I T K R O S, .j44 I T K R Q S, .j44 I T K S O Q,
  .j44 I T K S O R, .j44 I T K S Q R, .j44 I T M O R S, .j44 I T M Q R S, .j44 I T Q R O S, .j44 I T Q S O R, .j44 I T R S O Q, .j35 J R K M O Q,
  .j44 J S Q R M R, .j35 J S K M O Q, .j35 J S K M O R, .j35 J S K M Q R, .j35 J S K O Q R, .j44 J T R S M O, .j35 J T K M Q S, .j35 J T K M R S,
  .j35 J T K O R S, .j35 J T K Q R S, .j44 K S O R M Q, .j44 K S Q R M O, .j35 K S O M Q R, .j35 K S Q L O R, .j35 K S Q M O R, .j35 K S R L O Q
]
private def spC37 : List (OrigSpec) := [
  .j35 K S R M O Q, .j35 K S R O Q R, .j44 K T O S Q R, .j44 K T Q R O S, .j44 K T Q S M O, .j44 K T Q S O R, .j44 K T R S L O, .j44 K T R S M O,
  .j44 K T R S O Q, .j44 K T R S Q S, .j35 K T O M R S, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T Q O R S, .j35 K T R M Q S, .j35 K T R O Q S,
  .j35 K T S M O Q, .j35 K T S M O R, .j35 K T S M Q R, .j35 K T S O Q R, .j44 M T Q R O S, .j44 M T Q S O R, .j44 M T R S O Q, .j44 O T Q R R S
]

private def origSpecsC : SpecTree := .node (.node (.node (.node (.node (.leaf spC0) (.leaf spC1)) (.node (.leaf spC2) (.leaf spC3))) (.node (.node (.leaf spC4) (.leaf spC5)) (.node (.leaf spC6) (.node (.leaf spC7) (.leaf spC8))))) (.node (.node (.node (.leaf spC9) (.leaf spC10)) (.node (.leaf spC11) (.node (.leaf spC12) (.leaf spC13)))) (.node (.node (.leaf spC14) (.leaf spC15)) (.node (.leaf spC16) (.node (.leaf spC17) (.leaf spC18)))))) (.node (.node (.node (.node (.leaf spC19) (.leaf spC20)) (.node (.leaf spC21) (.leaf spC22))) (.node (.node (.leaf spC23) (.leaf spC24)) (.node (.leaf spC25) (.node (.leaf spC26) (.leaf spC27))))) (.node (.node (.node (.leaf spC28) (.leaf spC29)) (.node (.leaf spC30) (.node (.leaf spC31) (.leaf spC32)))) (.node (.node (.leaf spC33) (.leaf spC34)) (.node (.leaf spC35) (.node (.leaf spC36) (.leaf spC37))))))

private def rsC0 : List (List Lit × List Cid) := [
  ([D3],[a2,a8,a I R,a I Q]), ([B8,D7,D8,B3,E3,S5,P E I M,A0],[a3,a1,a5,a8,c3,c R T,b O Q,b J R,e O L,c R I,c K A,b L J,d I J]),
  ([P B E K,A4,A0,D9,Y1,S5,D1,F8],[c D F,o0,e O M,d R J]), ([A2,A4,A0,P E I R,E5,V3,J0,P E O Q],[a0,a3,a7,a1,a5,a6,c3,g1,c A I,b7,d7,d6,n1,d L J,c A Q,e B J,e B R,b K G,d L K]),
  ([A4,B3,A0,O4,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,v6,b D D,g1,e1,b7,b J A,t9,j0,q6,d6,y4,b Q L,c T M,i9,b B T,b D S,g5,a J L,a R A,c J O,b I E,b M I,b Q I,l8,a D G,a J O,a F G,d A A,a J K,c G E,l1,d Q M,c I L,h0,a I K,a J J,o8,d A F,c T T,l4,c S B,c E R,b B A,b B I,e7,b K B,a F R,e Q I,a G R,b D R,b M F,a I O,e Q J,y0,b L L,a O T,e Q K,i6,b A O,d I L,a D Q]), ([Y1,A5,M5,D9,A1,A0,S5,E3,N I M R],[a0,a3,a7,a1,a5,a6,a8,c3,c S T,a G F,e1,c J Q,b7,t9,j0,b L O,e K G,d6,b Q J,d I J,b B T,c K A,c T R,d A A,z2,d B O,b O A,c E I,d G Q,d G S,d K B,l4,i6]),
  ([A5,N F M O,S5,A0,M5,D9,A1,E3,N I M R],[a4,a0,a3,a7,a1,a2,a6,a8,c3,c T F,h7,e Q M,a G F,e1,b7,q3,t9,a M K,a Q I,b O Q,b Q D,b O G,d6,c T G,b Q O,e I A,b B T,e Q L,e O L,c T R,b M S,c M G,c L E,l4,d J T,i6]), ([U9,J0,S5,A0,D9,A1],[a4,a0,a3,a7,a1,a5,a6,a8,c3,h7,v6,b D D,g1,b I O,e1,b7,q3,g7,q6,z1,a I G,d6,c T G,i9,b B R,g5,b I G,e Q L,l8,d A F,g9,o9,b B I,d S G,d S O,d S R,v0,d S J,e Q O,c A D,d7,d I M,n1]),
  ([J0,S5,A1,A0,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,h7,e Q Q,g1,e1,a I I,a J A,b7,q3,g7,n4,c K I,c O O,a I L,c T D,d6,c T G,a G B,a E L,c S D,b B T,g5,e Q L,b K E,d B R,l4,o9,a L F,e I E,e I F,b M S,v0,a L A,d I M,d I L,n1,i6,d7]), ([S5,A1,D9,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,c T F,h7,e Q R,g1,e1,a J A,b7,t9,a M K,b O Q,b Q D,g7,a D F,d6,c F T,c J I,d B Q,c G E,n4,i9,g5,e O L,a F G,c E I,a O A,l8,b Q O,h0,a M T,d G S,v0,l4,d S J,b D F,b L O,e Q M,d I J,c A D]),
  ([A2,A1,A0,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,h7,e Q S,v6,g1,b I O,e1,b7,t9,v3,g7,q6,y2,d6,c T O,d Q L,i9,h0,g5,b Q L,v0,l8,c B A,a J L,n2,b D F,a J B,b L L,b Q D,d I J,c I T,c A G,d B S,d D A,e B B,e B F,d7,e L K,n1,b K G,d L L]), ([A1,A0,D9],[a4,a0,a3,a7,a1,a6,c3,h7,e Q S,e Q T,e1,b7,t9,v3,g7,d6,c T O,d Q M,b B T,g5,b Q L,c T R,a J L,a J B,b Q D,l7,c Q G,b M O,q0,d G A,d K B,l4,i6]),
  ([M4,E7,E9,A3,M5,F0,G4],[a4,a1,c3,b R L,t9,j0,v3,c L G,b Q G,e M R,b M Q,b T K,d K B,e O O,o1,b Q M]), ([E7,I9,A0,E9,B7,K2,A3,M5,G4],[a4,a0,a3,a7,a1,a5,a6,c3,a F K,b T I,e1,b7,t9,j0,e R B,d6,a M A,b Q G,b Q I,e3,c L F,b B T,b J L,z5,c T M,d R S,e G O,d A A,e G Q,b Q R,b M S,b O B,b5,d J L,d R R,d A K,d L B,c E E,w3]),
  ([J1,O0,B0],[a4,a3,a1,e G T,e F D,w6]), ([M5,G4,A0,D9,A3,A5,K2],[a4,a0,a3,a7,a1,a5,a2,a6,c3,e R A,v6,b D D,g1,b I O,e1,o6,b7,t9,j0,v3,b T I,q6,a I G,d6,b Q G,b Q I,i9,b B T,g5,b I G,x5,z5,c R Q,c T M,l8,c T R,a G G,g9,d E B,d E D,v0,c Q M,h0,e R D,d E K,y6,i6,b A K,l4,d E I,d E J,c M Q,d A T,b B K,h4,c T Q,a B S,b B I,d E G,a K R,b L R,e R E,c F G,c F I,e M R,e O O,b T K])
]
private def rsC1 : List (List Lit × List Cid) := [
  ([E8,Y1,D9,K2,P B O R,A0,K4],[a0,a3,a7,a1,a5,a6,c3,c M M,d F E,e1,c J M,b7,o9,d6,c E G,c Q F,b B T,d R J,d A A,d B D]), ([A4,D1,P A O R,P B O R,A0,N E R S],[c E G,a K J,a B F,d D D]),
  ([M7,K2,D9,L3,I7,K4,A0,A5],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,e1,c J M,o6,a J F,b7,d R G,m0,a J E,d6,v9,c K D,d G M,b B T,g5,b J L,c K J,e R G,c T R,d A A,e A Q,c T T,l4,d3,b T B,i6,e R I,o9,e9,c L K,c K S,b O S,b Q B,e O Q,a S E,b T F,c L I,e A R,e I R,d L A,b O E]), ([B4,F0,A0,K4,F6,P F L Q,Y3,P B E K,A5],[a0,a3,a7,a1,a6,c3,e1,b7,t9,a Q J,b O Q,d6,b Q D,b B T,g5,c T R,c T T,l4,a B E,i6,c E E,d L A,a F A,d F B,e6,a E T,b Q O,b O S,e O J,h2]),
  ([K2,I1,A0,A5,D9],[a4,a0,a3,a7,a1,a5,a2,a6,c3,e R A,e1,a D R,o6,b7,t9,b O Q,a D Q,d6,i9,b B T,b J L,b K J,c T R,c L B,e E R,l7,b T D,b T I,e R F,a J K,c J M,c S M,d A A,b S R,e R J,b Q F,e G Q,c E O,b O B,d R O,d R Q,o9,e R K,d F E,c Q F,b O T,a I S,h2,d B D,e O J,c E G,b Q O,d G O]), ([A4,E8,G6,D9,A0,J6,A5],[a0,a3,a7,a1,a2,a6,a8,c3,a E I,g1,e1,a F M,b7,a F S,b F E,b F G,t9,a E G,a F G,d6,c T M,i9,h0,g5,b F L,b Q I,l8,a G G,a E Q,a E R,d F E,b9,c O M,c Q F,d S A,b O T,c M D,e O J,b L O,b M F,d I J,d G O,b B I,c E G,d A B,a B I]),
  ([E8,N I J Q,D9,A5,A0,I1],[a4,a0,a3,a7,a1,a2,a6,a8,c3,e R A,e R L,g1,a E F,n6,c M E,b7,t9,j0,v3,a F I,l7,d6,e G I,b T I,i9,h0,g5,b T D,l8,a G G,c M Q,b9,a O B,b Q M,b J Q,e R M,o9,e M J,c M M,c M A,b M B,b O S,x5,z5,c O G,d A T,d E K,c T Q,b B I,d J I,b L R,e R E,c M I,c M J,e M R,e O O,b T K]), ([N E K Q,A5,A0,D9],[a4,a0,a3,a7,a1,a2,a6,a8,c3,e R A,b G Q,e1,b7,j0,b J B,d6,e R L,g5,b J L,b F K,d K O,e R O,l4,i6,b A G,d I L,d K K,d K L,a L A,w0,b O B,e G Q,c S L,e M R,b M Q,b O I,l7,q4]),
  ([N I M Q,S9,D9,Y8,N D I M,Y4,N F I M],[b G T,d K S,c S S,b O I]), ([N Q S T,X0,M4,D1,A0,N F L O,Y4,M2,S9],[a4,a2,a6,b R S,a T T,b M Q,b O I,j6,l7,d K R,b O A,e A M,e J T,c D Q,d G I]),
  ([G6,M4,D8,D1,A0,Y4,D9,A5,E7,E3],[a4,a0,a3,a7,a2,a6,a8,c3,e R A,e R Q,b R L,i4,b O L,b R B,a G F,b7,b F E,d I J,d I L,a M K,c B R,m2,a J R,d I Q,a L A,w0,b M J,c8,d G T,h8,e M R,e M K,b K J,b M Q,c D D,c Q T,d I O,l7,e G L,l2,e R S,b A K,c S J,e R R,q4,d D F,e J O,e J Q,b O A,b G F,e Q B,c R L]), ([M7,D1,D9,A0,D8,Y4,A5,E7,E3],[a0,a3,a7,a1,a5,a2,a6,a8,c3,e R A,a A R,e R Q,e1,a J F,c J J,c S L,b7,d R G,t9,j0,a J E,e R T,d O D,a F K,v9,c E L,d3,d F I,d G M,b B T,c F A,e M K,c T R,e R I,b Q J,b T B,o9,e9,d S R,c K S,c D M,b Q A,e O A]),
  ([B4,A5,A0,D9],[a4,a0,a3,a7,a1,a6,a8,c3,e R A,e R Q,b E B,e1,b7,a E B,d6,i9,b B T,b D K,g5,b J L,b K J,c T T,l4,a A R,b A E,i6,b A G,e S A,b Q F,e G Q,y7,b O B,a S J,c E M,a Q O,d I L,e E R,a L B]), ([I1,A5,D9,A0],[a4,a2,e S B,c M E,e R O,x8]),
  ([A5,A0,D9],[a7,a1,c3,e R A,e S B,e S D,t9,j0,b O Q,e M K,a R Q,b Q J,b T D,l1,i1]), ([L6,A0,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,e R A,e S E,i4,g1,b I O,b7,t9,j0,b O Q,b J B,b R R,m2,a I G,d6,e M K,a R Q,c A D,c8,g5,b Q J,b T D,d I I,i1,b K Q,c G E,e Q L,d7,o9,n1,d S M,d L I,c A M])
]
private def rsC2 : List (List Lit × List Cid) := [
  ([B3,Q0,A2,K3,I1,B7,P G M O,D9,K4],[a4,a0,a3,a7,a1,a5,a2,a6,c3,a J K,c G E,c S M,v6,g1,l0,b7,b S L,b T I,a I K,d7,c S J,d S Q,d6,e E E,c A M,n1,d L J,b K D,e B S,e L L,c A S,d M G]), ([N D E R,M4,I7,O0,E2],[a4,a0,a3,d M F,i4,w6,m2,e K D,c8,d M E]),
  ([D5,I7,A0,J7,A3,G6,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,e S E,e S F,i4,v6,b O L,b R D,g1,b I O,b7,a Q O,c F R,d S E,m2,q6,y2,d6,c S L,d7,c A J,c8,h0,e M Q,n1,a S O,d I M,d K G,b J Q,b J R,e I D,b0,o9,a Q B,e S I,c A R,c A S,e A J,e0,e A M,b T F,j3,e D G,b K F,y9]), ([P D E R,X9,A0,P E I M,L3,S5,S6,A2],[a0,a3,a7,a1,a5,a6,a8,c3,a K D,b I O,e1,c A D,c A R,c A S,b7,a K A,y2,y5,d6,a K I,b T F,i9,h0,g5,e0,l8,c B A,b J Q,b D F,c R J,d I J,o9,b L O,w2,d S A]),
  ([B1,I7,N D E R,A0,X9,D9,K4],[a4,a0,a7,a1,a2,a6,c3,a Q D,e S E,v1,e G R,g1,b7,a Q B,c S L,d7,d6,e S I,n1]), ([W2,A4,N F I M,A0,U2,J7,D9,A3],[a4,a0,a3,a7,a1,a5,a6,c3,a D E,a D D,e S E,v6,b I O,b7,c I I,c I F,q6,y2,d6,b L O,d S D,h0,b J Q,d S A]),
  ([N M O S,K4,D9,A0,S5],[a4,a0,a3,a7,a1,a5,a8,c3,a J K,e R A,e S E,e S F,v6,i0,a T A,b M J,b S D,b T B,g1,e1,a A T,c A D,a K B,q6,a S T,d6,c D D,d I L,a J T,i9,b D S,g5,b G B,l8,d D O,c B A,b K Q,b D F,e S G,d I J,i1,b S R,b L I,b T D,e S J,b Q E,e S K,e S L,o9,b0,e S M,d7,o8,n1,b B A,d I M,b J Q,d S D,e I D,c D K,d E M]), ([K4,S5,D9,A0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,e S E,e S O,i4,g1,b7,c A D,c G G,n9,e A Q,m2,d6,d7,b A A,c A R,c8,n1,b T A,d I M,d M E,v0,e G R,e K A,c S L]),
  ([S5,A0,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,e S E,e S F,e S Q,b O L,g1,b7,t9,j0,c A D,a K B,d6,b Q G,e E M,a M T,v0,d I M,n1,d7,a D B,c F R,c I D,b Q E,l7,e M R,c I B,b T K]), ([M5,G4,J8,W2,A0,B0,A2,P A E M],[a0,a3,a7,a1,a5,a2,a6,c3,e1,b7,t9,j0,v3,d6,b Q G,b Q I,i9,g5,c I E,x5,c T M,l8,c B A,d A R,b D F,d J K,b L R,e R E,t1,c G B,e M R,e O O,b T K]),
  ([A7,A0,D9],[a4,a0,a3,a7,a1,a2,a6,c3,e R A,e S E,e S F,b O L,b E B,g1,e1,b7,t9,b O Q,c B B,a D T,c B E,c B F,c B G,d7,d6,b Q S,a D D,c F R,i9,g5,e F T,e G I,l7,l8,c B A,b T D,b T I,b D F,c G I,a O B,b Q M,b G G,e S S,a J K,v1,d B M,o9,v2,c I S,e F L,b O T,c B I,c F Q,d I R,e O J,b L O]), ([W2,A0,D9],[a4,a3,a7,a1,a5,a2,a6,a8,c3,a D D,e R A,e S E,e S F,e S T,b7,t9,c F R,d6,x8,e G I,l7,n1,b T D,b T I,c G I,a O B,b Q M,b J Q,e S S,d I M,a J K,v1,d B M,c A B,o9,a I S,c I S,b O T]),
  ([J6,A4,A0,D9,K4],[a0,a3,a7,a1,a5,a6,a8,c3,e S E,e S T,e T A,a J K,b D D,b7,z1,d6,b B R,n1,d I M,c A B,c A G,a I S,d O Q,e B A,e B E,b O T,e L J,c I S,b K G,d B G,d L K]), ([A4,K4,D9,A0],[a4,a0,a3,a7,a1,a5,a6,a J K,e R A,e S E,e S Q,e T A,e T B,v6,i0,e1,b7,b0,a A T,d Q M,b D T,b J Q,q6,o4,i1,o8,b T D,b B A,d S D,e I D,c D K,d E M]),
  ([K4,A0,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,e S E,e S Q,e S T,e T D,v6,b7,d Q M,o9,q6,d6,i1,b S R,d R O,n1,c A E,d I M,h6,v0,b J Q,b K F,e S L,a I M,c A R,c A S,e0,e B T,b T F]), ([A0,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,e R A,e S E,e S F,e S R,e S T,e T E,v6,b7,t9,j0,q6,d6,b Q G,b Q I,n1,d Q L,c T M,a G E,v0,d I M,c A E,d R M,l7,b T I,x5,d R S,d A R,d J K,b L R,e R E,a J E,a J F])
]
private def rsC3 : List (List Lit × List Cid) := [
  ([G7,B3,B2,J6,O6,F6],[a4,a0,a3,a7,a1,a5,a2,a6,a8,b O J,b T L,a M M,b L F,b D D,g1,e1,b7,e E K,e G O,a M L,i9,b B T,g5,b I G,a J F,a Q R,t1,c M I,c9,l8,c J A,a J E,a Q Q,z1,c T T,l4,b E G,e3,b B R,c D G,c Q K,d I M,d I Q,c R D,b B K,n1,a B S,d7,c F G,i6,b A G,h8,d I L,d J T,d L M,l2,d L O,c R O,d S J,b M M,e Q E,b M R,l7,e I O,b T R,c D L,l3,d F K,e I J]), ([M7,X0,J6,D9,B3,O6,N I M R,B1,A5,F6],[a4,a0,a3,a1,a2,a6,a8,c3,e T F,a M M,b E E,b D D,e1,a J F,t1,c M I,e E K,a M K,j0,e T G,a M L,a E A,a J E,z1,b B T,g5,e M O,c9,c L F,b B R,c T T,l4,c R A,c D G,i6,b A I,l2,d J T,x3,b O K,c T L,b M O,l7,e G L,l3,q4,c S R,e I K,b G S,b M T,c R M,e Q D]),
  ([L6,L7,D8,J6,B1,O6,A5,S6,P A D J],[a4,a0,a3,a7,a1,a2,a6,a8,c3,b R I,e1,b7,e E K,b O Q,a J D,c F F,c M F,q4,b B T,g5,a R Q,a J B,g8,c T T,l4,h8,h5,i6,l2,d J T,b G S,b M T,c R M,e Q D]), ([E7,A1,E9,B2,I1,P A D G,P B D K,I9,M5,V0],[a4,a0,a3,a7,a1,a2,a6,a8,c3,a S I,b D D,g1,l3,b7,d I L,t9,j0,v3,d I S,a S F,a B S,l7,d6,a D Q,a M A,b Q G,b Q I,c L F,b J M,a L T,c T L,e G O,b M O,b Q Q,b T J,b T L,b5,d J R,d K B,c Q B,d A L,c E B,q0,d F S,d G B,b Q L,t8,e O T,c D I,c F J,d T F,e I S,d L T,b O F]),
  ([F4,A5,D9,M5],[a4,a0,a3,a7,a1,a5,a2,a6,c3,b A J,e S E,b6,b R B,b D D,b E B,b I O,e1,b7,t9,a Q I,j0,v3,e E J,a D T,a I G,d6,b Q G,b Q I,b Q J,b Q K,e E M,a G M,i9,b B K,g5,b4,b I G,e O F,a M T,a G L,a G O,l8,a B S,g9,b G F,h8,b A O,e T G,a T L,f8,c Q B,c Q O,e M O,d E B,d E D,h0,c R O,d E K,e T I,e G O,e G Q,x4,e T J,b T M,a Q O,c T L,e E O,e E S,b M O,b T J,a K T,e T K,i6,l4,a E F,d A T,c O J,c T Q,b B I,d E G,a K R,b L L,b L Q,e O T,d Q J,b2,z0,e J B]), ([E8,J2,M6,A1,I1,B1,A4,P J O Q,D9],[a0,a3,a7,a1,a5,a6,c3,a E I,e1,b7,j0,c O K,d6,c Q B,d J O,b B T,d E D,d A A,d J G,d A K,d G B,c E B]),
  ([A5,M5,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,e S E,e T L,b O L,e1,b7,t9,a Q I,j0,v3,d6,a M A,b Q G,b Q I,b Q K,e E M,i9,b B T,b J L,b J M,e O F,a M T,c T R,v0,d I M,d I T,e T G,a D R,c L F,c Q B,e M O,a D Q,e G O,e G Q,d E D,d E J,g6,b K K,b T M,d A A,b A K,b Q D,l7,c T L,a B R,d J G,d K D,b Q Q,b T J,a B Q,e T M,c T T,a B D,c E B,q0,d F S,b Q L,e O T,c D I,c L I,d T F,e I S,d M A,b K L]), ([E2,P E I O,A4,B1,A2,J6],[a3,a1,a5,a8,c3,d I M,j0,c A F,f8,d S T,h3,d A R,b K B,d J M]),
  ([J7,L5,F2,N I J R,U5,A4,A2,B1,J6],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,b I S,b R I,g1,b I O,e1,d2,b7,l7,j0,a I K,y2,b E F,a L J,d6,b T I,f8,e T Q,d O A,h0,g5,b B K,n1,l8,c B A,a B A,d7,d A S,b D F,d B A,a D B,v2,n8,c I A,a O E,b L Q,b E A,d Q J]), ([A1,I1,J6,A4,I9,N I J R,U5,B1,A2,B3],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,g1,e1,d2,l3,b7,j0,v3,b E F,e E O,l7,a L J,d6,c T L,d O A,g5,b T J,e T R,l8,c B A,b D F,d J D,b L Q,t0,b K B,e J B,a J I,a J G,c A F,d I J,d I M,b L L,n1,e O T,d7,c5]),
  ([M7,J6,A2,F6],[a0,a7,a1,a5,a2,a6,a8,c3,g1,t1,d T B,b7,d7,c A F,d6,d I M,n1]), ([M5,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,e T F,e T O,i4,b O L,g1,b I O,b7,t9,a Q I,j0,c A A,m2,y2,d6,a M A,b Q G,b Q I,b Q K,e E M,c8,h0,b J L,a L T,e O F,a M T,c R D,v0,a M Q,e T G,e T T,e M O,e G Q,b T M,e T S,b Q D,f1,d T A,d7,c A F,n1,d I M]),
  ([E2,A2,J6,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,e T F,u5,v6,i0,a G E,b7,d I M,a J K,b T T,d6,c A B,c A D,c A E,c A F,c A G,a F B,a F F,b J L,a I S,d Q M,d R O,d T D,d O M,d O Q,b O S,g7,b T B,e I M,e B D,b T M,c I Q,b1,e J F,d B G,b K E,y9]), ([A2,J6,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,c3,e T F,u5,f A B,b E B,g1,e1,d2,b7,a M K,v3,a J K,b E F,a L J,d6,d O A,n1,g5,b4,l8,a D T,c B E,d7,c B A,c G E,v1,d B M,b D F,g7,a S S,c G K,b T G,e F A,c G J,e I B,b T M,c I Q,b O S,c B I,c F O,d I R,e M L,b L L]),
  ([G6,B0,D9,L3,A1,J6,V0],[a0,a3,a7,a1,a2,a6,a8,c3,u5,f A D,g1,e1,b7,b F F,d I L,a J K,d6,i6,c T A,i9,g5,l8,a G G,c K K,l4,c K Q,e F A,a E F,c M O,d E Q,d F E,b T B,c Q D,b F J,c O I,e M L,b L L,b M D,d I J,d G G,b B I,c E F,d A B,a B I]), ([A6,B0,B8,J6,A1,D9,K2,P A D J],[a0,a3,a7,a1,a5,a2,a6,c3,h7,f A D,g1,e1,o6,a I T,g2,b7,t9,v3,b O R,c F E,d B E,d B F,a I S,a B O,a F G,d6,a R O,e M L,c E F,c I G,a G A,b B T,h0,g5,b J M,b T B,b Q L,c T R,d Q R,c E S,d G G,d G E,d T R,d T S,l4,e K F,i6,b O F,g3])
]
private def rsC4 : List (List Lit × List Cid) := [
  ([P K S T,N D J M,E7,D9,B8,P A D J,F0,P B E K,D1],[a4,a3,a7,a1,a6,c3,e T F,c F J,c D I,b7,d T E,d6,g3,b J M,b O F,e I S]), ([K7,A1,D9,B8,P A D J,J6,P B D K,V0],[a4,a0,a3,a7,a1,a5,c3,u5,f A D,i1,b S A,g7,e1,b O R,a J K,c J M,d6,f A E,w5,c T A,b B T,g5,b J L,a D Q,a F K,f A F,c F G,a L R,b O S,e G Q,e F A,c I Q,c Q D,d B K,d F E,c T T,l4,i6,f A G,e Q A,b O D,b S J,d L A,c S R]),
  ([B3,D7,P A D J,X0,D9,J6],[a0,a3,a7,a1,a5,a8,c3,e T F,u5,f A D,a S S,b M I,b S B,b T A,b D D,e1,v3,c F K,c G E,l1,d Q M,b T G,d6,y4,a B M,z1,b B T,g5,b B R,c T T,l4,c R I,i6,b G R,d I L,d I S,l2,c E M,d F I,c F B,f A G,b O T,b Q B,e O D,a S E,c D O,b S G,e A F]), ([D7,P A D J,D9,J6,P B D K,X0],[a4,a0,a3,a7,a1,a2,c3,e T F,f A D,f A J,a S S,b M I,b S B,e1,b O R,b T G,d6,w5,f A I,g5,b J L,b T M,e G Q,c F G,c M I,d I S,l4,i6]),
  ([N F L M,E0,X0,Y4,P F O R,U8,D1,D9],[a4,a0,a3,a7,a1,a2,a6,c3,e T F,u5,i4,w0,b M K,b E B,b7,j0,c D A,m2,c S M,d6,e O F,a E B,c8,a T E,b T R,b D K,l7,c D L,c R D,l3,d L M,e I K,d F K]), ([F4,J6,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,e T F,u5,f A D,b R B,b D D,g1,e1,b7,b O Q,c J M,e E J,d6,a F G,a G M,b B K,g5,h0,a G L,a G O,a B L,a B S,h8,b A O,f A K,e9,c M M,c R J,c S O,d R O,d S R,t8,l4,b O J,b T L,i6,b A G,f A L,d I L,d I S,a D Q,c E O,c F D,b O S,e O G,b S E,c S M,d Q M,b T R,a E O,c D L]),
  ([B3,A1,J6,D9],[a4,a0,a3,a7,a1,a5,a6,a8,c3,e R A,u5,f A D,f A M,b O L,b D D,e1,b7,v3,a J K,c G E,l1,d Q M,c Q J,d I M,d6,y4,z1,d D F,a G B,f7,d F I,i9,b B T,b J M,c J R,b B R,b A K,c K I,c T R,c T T,a I S,d S J,d S R,c L J,b O T,b S K,b S F,e O D,c D O,e A F,e A G,e K E,d L S,b K L]), ([F8,B0,K2,L3,D9,B8,A1,N A D J,E9],[a5,u5,c Q D,d F B,b B M,b B O,c S R,d T E,b T E,c K E,e Q A]),
  ([A1,J6,D9],[a0,a3,a7,a1,a5,a6,a8,c3,e R A,u5,f A D,f A M,f A O,e1,b7,t9,v3,b O R,a J K,c J M,d I M,d I T,i1,w0,g7,b S R,d6,a D R,c T A,a T Q,b B T,c S O,c T R,d A A,a S S,b T G,f A I,b B Q,f A Q,b O S,a G Q,a I S,d8,a F T,d B D,a R O,e M L,c E F,b T B,b Q L,c E S,d G E,d T S,b B O]), ([J6,D9],[a4,a0,a3,a7,a1,a6,c3,e T F,u5,f A D,f A M,f A R,b R F,e1,b7,b O R,d I T,b T M,b T R,d6,c S M,b B T,b J L,b S S,c T R,e G Q,c L F,w5,e O G,b T G,b O S,a S R,c K S,a R J]),
  ([E0,E5,P E R S,J0,F5,V0,P E K O],[a4,a0,a7,a1,a5,a6,a8,c3,b R F,g1,b7,a O S,a R J,d6,a O R,c J S,d I L,i6,c A R,d7,d M F,n1]), ([Q4,D6,F5,D8,V0,B2,P E O R,D1,P E R S,J0,P E I M,P I M Q,M2],[a4,a0,a3,a7,a1,a2,a6,a8,c3,d Q E,a O G,b R G,a G S,v4,e1,b7,b O R,w6,a O Q,d O B,d O D,f A T,b D S,a S R,b T L,o8,b T G,c D K,c S F,b B A,w5,a E M,e I G,c R D,d D R,d E O,b B D,e E G]),
  ([N E S T,G6,E2,Q7,F8,P E I O],[a3,o2,e D J,d J J,w6]), ([B7,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,e T F,u5,f A S,i4,v6,b O L,g1,b I O,e1,b7,b S M,b S O,b T M,b T Q,b T R,a J K,c J M,b D A,b D T,b F Q,b J Q,b J T,m2,q6,a I G,a L K,c S M,a I K,d A A,e G S,c8,d R L,d S D,e A T,a I E,w0,b S S,f6,c Q T,a O B,c G I,c M Q,o8,c T T,l4,f B A,c S E,e O G,c D G,c E O,d D R,d I L,b B D,i6,e E F,d7,n1,f B B,c A T,d M O,d M Q,e L O,d K A,w6]),
  ([P L M R,L6,D9,E2],[a4,a0,a3,a7,a5,a6,u5,f B D,i4,a S R,a S S,m2,e I K,d S R,c8,c K I,d L I]), ([Y0,N D F L,D9,E2],[a4,a0,a3,a7,a1,a5,a2,e T F,u5,f A S,f B D,i4,v6,b F R,w6,b K B,e1,a J K,v0,b J R,b J T,m2,q6,a I K,c8,e A T,c0,g7,l1,e G K,l4,l3,i6,f B E,c A R,b T G,d M E,e A B,f2,c A O,b K E,d L I,e I L,e J R,b T A,q4,e D K,e L M,c A T,d M M])
]
private def rsC5 : List (List Lit × List Cid) := [
  ([V0,K9,E2,D9,F8,G6],[a4,a0,a3,a7,a1,a5,a2,a8,e T F,f A S,f B D,v6,d I L,b F Q,b J Q,b J R,q6,f B F,y6,a L M,d J J,c T E,g7,a O T,l0,c K R,d L J,l3,b A K,f B E,c A O,b T G,e A B]), ([N F L M,E2,D9],[a4,a0,a3,a7,a5,a2,a6,u5,f A S,f B D,i4,a L A,w0,b M I,v0,m2,c S O,d S R,e G K,c8,b M S,c K I,l3,d L I,e I K]),
  ([E2,F8,D9,G6],[a4,a0,a3,a7,a1,a5,a2,a8,e T F,f A S,f B I,v6,b R F,e1,b F Q,b J Q,b J R,d I L,f B G,q6,f B F,a R J,a S A,b O T,a S R,g7,c L T,b T G,a O T,l4,e A B,d L J,i6,c A O]), ([B3,N D F L,A7,D9],[a0,a3,a1,u5,f A S,g1,e1,c G E,l1,b F Q,d7,l4,i6]),
  ([N D F L,A7,D9,F8],[a0,a3,a7,a1,u5,f A S,f B D,f B K,g1,e1,b F Q,g7,c I Q,c Q D,d B M,d F E,d7,l4,i6]), ([F8,G6,D9],[a4,a0,a3,a7,a1,a6,a8,e T F,u5,f A S,f B J,v6,g1,e1,b7,b F Q,v0,b B L,b D I,q6,d I Q,f B L,d I L,a L A,w0,b M I,c G E,l1,c R R,d S O,d7,t8,l4,b M S,b O J,h8,b A G,f A L]),
  ([G6,D9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,e T F,u5,f A S,f B D,f B M,i4,v6,b R E,g1,b I O,e1,b7,b F F,b F I,a J K,b F Q,b J Q,b J R,b J S,b O S,m2,q6,f4,a I G,a L K,y4,a I K,c8,a I M,c R S,a S O,a I E,w0,g7,a T D,b T E,d I L,c0,b T G,w6,w5,d T L,c R D,a M Q,a O D,c G J,c M R,l4,i6,c A K,d7,n1,d K I,e J M,c S G,b T B,a Q E,d M L,c A T,h1,y8,b K E,y9]), ([K7,D9],[a4,a0,a3,a7,a1,a5,a2,c3,e T F,u5,f A S,f B D,f B O,v6,i1,g7,b I O,e1,b O R,c J M,a K O,b D A,b J Q,b J R,o6,q6,a I G,d A A,c R S,a T D,b K R,b T E,b T G,d S S,d T L,c A F,c E Q,c T R,e Q A,b O S,o7,d8,a G A,a R O,c E S,b T B]),
  ([D9],[a4,a0,a3,a7,a1,a5,c3,e T F,u5,f A S,f B D,f B O,f B Q,v6,e1,v3,c J M,b D A,v0,b J R,l1,d Q M,q6,y4,d A A,c T T,a G B,f7,d F I,c J R,c E T,d R I,d S O,a S S,b T A,b T G,e O D,e A B,c D O]), ([A5,F0,B2,B4],[a4,a0,a3,a7,a1,a5,a6,c3,i5,b O L,b D D,e1,b7,j0,b D O,d D G,d6,a F O,i9,g5,b A M,b K J,l4,a D M,i6,d I F,x6,b A K,a L A,b M I,b M K,d D F,e O F,b B K,c L F,a B S,e G O,b M S,b M T,e L T,e O S,c F J]),
  ([P J K S,N E K S],[a2,a J G,a J I]), ([K2,B2,B3,B4],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,b E B,o6,b7,b D O,a E B,f B S,d6,c A D,c A E,c A F,i9,b D S,b J D,f B T,b K J,d D K,d T B,e F F,e G O,b T G,b T L,e G A,e L T,b D L,b K O,d Q K]),
  ([N J K S,N F I M,D8,B3,K4,B2],[a4,a3,a7,a6,b R M,b7,a S L,a S M,a Q R,e G M,e G O,b T G,b T L,e I T,e L T,b J R,b L J,c R I]), ([P K S T,D5,S0,P I M R,B8,W3,V3,A2,P J K S],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i4,g1,c5,e B O,e D R,b7,m2,d7,c A Q,c A T,d6,c8,n1,d L I,d L J,d M M,e J R,b K B,q4,e L M]),
  ([Y7,E2,E3,D5,N K S T,S0,L6,A2,V3],[a4,a0,a3,a5,a2,d L J,i4,b K B,m2,e L G,c8,d L I,d M K,e K S,c A T,e D O]), ([E2,A4,G6,N K S T,S0,Y5,D8,A2,E3,D5,L6,V3],[a4,a0,a3,a1,a5,a2,f D E,i4,c A O,m2,e A D,c8,b O T,e A A,e A I,e L G,d J J,b K B])
]
private def rsC6 : List (List Lit × List Cid) := [
  ([D7,G6,D8,P J K S,B3,F5,B2,N F G M],[a4,a0,a3,a7,a1,a2,a8,i5,a T G,b T O,b K O,i4,a G S,a S S,b M I,b S B,b T A,b E B,g1,a F M,b F F,b F I,b T Q,l0,m2,b T G,d I L,d M S,d M T,y4,a J D,l3,c8,w5,i6,b D F,c Q R,c R D,d I B,f2,b L J,b L L,b K E,c R I,a O T,b J R,e J M,f D D,f D F,n1,a D T,c B F,d7,c B J,a L F,c4,f1,e J G,b I B,c G R,e O D]), ([D5,W2,B2,Y9,B1],[a4,a0,a3,a1,a2,a6,c3,i4,a J D,c F R,f1,j0,m2,b S O,e M O,c8,j2,b T L,e F Q,e G O,b R T,t1]),
  ([A7,A2,B3,N K S T,N F I M,B2,B1,K4],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,b R M,i0,b O L,b E B,g1,a A T,d2,c A A,b7,j0,v3,c B B,a D T,c B F,c B G,d7,c B S,b E I,d I G,d6,e O R,y4,c B L,b Q T,f D I,d D I,a G K,g5,c4,c Q K,b I D,l0,l7,e G K,d J S,b G O,b G L,b G F,b L B,e O F,a M D,t1,e T G,e F G,e T S,b T M]), ([F6,X9,B1,E2,B2,A2,B3,D8],[a4,a0,a3,a5,a2,e G K,e G R,i4,i0,a G E,a Q R,e A E,m2,a Q Q,c A O,c8,c Q I,d L I,e I Q,e I L,b T R,l3]),
  ([A2,N K S T,B2,B1,B3,I9,D8,N F I M,K4],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,f D J,i4,b7,j0,m2,d M T,e O S,c8,n1,z8,d I E,b T B,v0,e G K,f D K,b R T,d M E,d S I,c A R,c A M,e A M,d L I,e J Q]), ([N K S T,B2,D1,B1,D8,K4,G6,F5,B3],[a4,a0,a3,a7,a2,a6,a8,i5,i4,i0,b R D,a G S,a F M,b7,b F E,m2,d I G,d M S,e O R,e O S,c8,b D F,d I B,f D L,i6,b A G,h8,x6,a L A,b D B,b M K,b M R,b M T,a D I,m6,e O F,l7,e G O,c I K,c R D,e A E,e I O,b T R,l3,e I K,c R A,e M M,e O B,b O J,c D O,d L M,d F K]),
  ([P I K Q,P E Q S,Y4,N I K R,D1,X0,B2,P M O T,B1,D8],[a3,a1,c3,b J K,j0,c R A,e M O,e O B,b O J,c D O,d L M,d F K]), ([L7,S3,B1,D5,N F L O,B2],[a1,a2,c3,b M S,b M T,j0,e Q D,e M O,q4]),
  ([L6,Y4,N I K R,D1,X0,B2,B1,D8,F6,D5,N I K S,N F L M],[a4,a7,a1,a2,a6,c3,a M S,a L A,b M K,b7,b O Q,a R Q,b M L,e K I,f D Q,e G O,e I K,e A E,f D O]), ([A5,D5,B2,B3,B4],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,f D A,i4,i0,b O L,b E B,e1,c J I,b7,j0,b A T,b D O,m2,a E B,d I G,d6,c8,h8,i9,b D K,g5,d D J,l8,b K J,l4,d I F,i6,b A G,b A I,b A K,x6,d D F,a L A,b D B,b M I,b M K,a D I,f D M,m6,e O F,c R E,c I K,c R D,f D R,l3,b O K,b T R,x3,e I O,e I Q,b M R,b G F,e Q E,c R O]),
  ([A2,B1,F6,B2,B3,D8,I9,J0],[a0,a3,a7,a1,a6,i5,g1,b7,d7,d M T,n1,d I E,f D K,v0]), ([B2,B4,B3],[a4,a0,a3,a7,a1,a2,a6,a8,c3,i5,f D A,b O L,b E B,e1,b7,b A T,b D O,a F M,a E B,d I Q,d6,i9,b D K,b D S,g5,l8,b K J,d D K,l4,d I F,b D F,d I B,f D B,f D G,f D M,a S L,c5,a S M,f D T,i6,b A I,b A K,h8,f D S,x6,d D F,d D J,l7,e G K,a L A,b G F,b M O,b M R,c T I,e Q E,b O K,c R O,x3]),
  ([P D E J,B4],[a5,a D M,a D O]), ([J1,B1,F5,I9,N F G M,A0,K4,B3],[a4,a0,a3,a7,a1,a2,a6,c3,i5,a R D,c T J,a R B,e L Q,e G R,b E B,g1,e F I,b7,e G O,b O Q,v0,m7,d6,b I F,b M S,d I E,e F B,b D F,a L A,n1,d I B,x6,a D T,b L O,i6,e M F,e O L,d7,c B M,c F T,d K T,e E O,b T I,b L L,c T K]),
  ([L5,M7,F5,I9,N F G M,S9,B3],[a4,a0,a3,a7,a1,a2,a6,c3,i5,e G K,g1,l0,b7,l7,v3,v0,m7,d6,b M Q,b T K,d I E,e E O,b D F,a L A,n1,d I B,x6,b L M,i6,e O O,d7,c G B]), ([N I M O,A2,P I M R,D5,A0,I9,N F I M],[a0,a3,a1,a2,a6,c3,i5,b L K,v0,g1,a J D,a O M,j0,d I E,d6,n1,c B F,d7,e F R,c F R,j2,e M K])
]
private def rsC7 : List (List Lit × List Cid) := [
  ([P J Q R,Y5,L6,W2,X3],[a7,a1,c3,j2,c G Q,j0,e O A,e M K,b T B]), ([W2,X9,D8,O0,A2,E3,B1,D5,A0,M7,F8],[a4,a0,a3,a7,a1,a5,a2,i4,i0,a G S,a J D,a J F,c4,c F R,c G B,m2,c G S,b Q A,c8,f E G,e I F,d L F,c A M,d S F,d S I,d S K,e J I,b K D,b T B,e L D]),
  ([V9,X9,M7,A0,D8,O0,A2],[a4,a0,a3,a7,a5,a2,i4,i0,a G S,c A M,c A Q,a J F,m2,d S F,d S K,e B M,e B Q,c8,b K D,e J I,d S I,b T B,e L D]), ([N M O S,B7,E2,B3,A2,N A B F,D5,B4,P I O S,N Q R T,M2,N B D M],[a3,a7,a5,a2,i5,b D J,b M J,b T B,d D L,e K T,e L L,b B B,u7,c A S,d M G,d M I,e E E,b T I]),
  ([A2,B1,B4,B3],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,q5,f E A,i4,i0,b E B,g1,e1,b7,j0,v3,b O R,b D O,m2,a E B,d6,y4,c8,i9,b D K,b D S,g5,l8,d D K,c B A,b D F,f E D,d I B,c S L,w5,e M R,b L O,f E E,a Q B,a J D,f E F,a Q A,f E I,f E J,a O T,d7,o8,d A O,d L F,n1,e I F,d L I,d L J,c T D,e I L,b K D,c S J,f E K,e J Q,e K A,e A M,d M E,c A R]), ([M2,X9,J3,D5,A0,D1,M4,X0,Y4,N F L O,S9],[a2,e J Q,e R S,q4]),
  ([X9,J3,A0,D8,D5,D1,M4,X0,Y4,N F L O,S9],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,e K A,a G J,a T K,b M Q,f E M,i4,g1,a J D,c B Q,c J I,j0,c R F,m2,x6,i9,c8,b M I,b K J,c Q T,d S I,f E L,d I F,e M K,b A K,c D L,c T D,d F J,e F Q]), ([A1,P I M R,J6,A0,U8,X3],[a0,a3,a7,a1,a6,c3,n4,c T D,e1,b7,e F R,d6,d B R,b B T]),
  ([B1,B4,B3],[a4,a0,a3,a7,a1,a2,a6,c3,i5,q5,f E A,f E L,i4,b O L,b E B,e1,b7,j0,b O R,b A T,b D O,m2,a E B,d I G,d6,c8,h8,i9,b D K,b D S,g5,d D J,b K J,d D K,l4,d I F,i6,b A G,f E D,b A K,x6,c S L,d D F,a L A,b M J,w5,e M R,b I A,f E E,a J D,f E O,b G F,d S J,f E Q,e M K,c Q T,c S J,e R S,q4,a R R,e J O,b G T,b O A,c R L,e Q B]), ([P I K Q,A0,A4,A2,V3,P E O Q,E3,F8,D8],[a4,a0,a3,a1,a5,a2,i4,b D E,m2,c8,c Q R,c R B,e O M,a O J,b L G,b O T,a O I,d L G,c4,b K B,c A Q,a D A,e Q K,e B K,b B S,e K R]),
  ([P K Q T,E5,V3,A2,D5],[a0,a7,a1,a5,a2,a6,c3,g1,c F T,e B L,b7,d7,c A Q,d6,d L J,n1]), ([B4,B3],[a4,a0,a3,a7,a1,a2,a6,c3,i5,q5,f E A,f E R,b E D,b E B,e1,b7,v3,a E J,a T G,a T J,b M I,o9,a E D,a E B,d6,y4,b D Q,x6,e Q F,i9,b D K,b D S,g5,a K F,b A D,l8,d D K,l4,b K O,i6,b D F,l0,d I B,q4,b L L,a O T,f E S,e J S,b K B,f E T,e L A,e O M,b D M,b O T,e Q K,c4]),
  ([A2,B3],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,f F A,b I O,e1,a A T,c A A,b7,a E F,y2,c B Q,c B R,c B S,b E R,b E S,d6,b Q D,l7,e G K,e L Q,i9,h0,g5,c D D,v0,b T I,l8,c B A,n2,e M A,b D F,b L L,d I B]), ([I9,E3,B3,A0,N I M Q,G4],[a1,a2,c3,i5,f F A,j0,v3,b E R,b E S,d I B,b L L,b L M,c T K,b T I,e L Q,c M I,c M J,e M R,e O O,b T K]),
  ([I7,N J K S,D8,B3],[a4,a3,i5,e L S,e J A,d O J,w6]), ([N E F L,E3,P F I M,B3,P D E J],[a0,a3,a1,a5,a2,a6,c3,f F B,e1,g2,j0,e E K,b I G,c J A,a F E,g4,a F D,d A I,i6,c D T,d E G])
]
private def rsC8 : List (List Lit × List Cid) := [
  ([E3,G7,A0,I1,G4,B3,D8,J6,N I M Q],[a4,a3,a1,a5,a2,a6,i5,f F D,c J J,c J L,e F B,e G O,e K M,b M S,b K G,y3,e M F,b L O,f F F,d O I,e L Q,b T I,c Q G,e M I,d F Q,d R F]), ([M9,D8,A0,I1,G4,B3,U5,J6],[a4,a0,a3,a7,a1,a2,a6,c3,i5,f F A,f F B,a G S,e1,b7,j0,a E F,b A E,d M S,d M T,a E E,b B I,g5,d A B,a B G,c D T,d E F,d E K,a K Q,c T Q,c B R,c B S,c B T,f F E,e K M,b L A,b G A,e F K,b T I,c I T,e M I,d B T,v8]),
  ([D8,A0,I1,G4,B3,J6,N I M Q,U5],[a4,a3,a1,a5,a2,c3,f F I,v3,f F D,f F G,y4,c J L,z4,e K M,e M G,c Q F,b K G,d E S,d R D]), ([P E F L,K3,B3,L5,A0],[a4,a3,a7,a1,a5,a6,c3,i5,b R I,e G K,l0,b7,l7,d O I,v0,d O F,d6,e E O,f F J,h0,d O E,d D S,t0,c O Q,d G D,b S L,c Q G]),
  ([S9,E3,A0,B3,L5],[a4,a3,a1,a5,a2,a6,c3,b R I,e G K,l0,l7,v3,v0,b M Q,b T K,e E O,f F K,f F D,f F J,c J J,c J L,f F F,e K L,a K S,b L L,b I M,c T O,e F E,b L S]), ([I7,J1,A0,N J K S,B3],[a4,a0,a3,a7,a1,a5,a6,c3,i5,e L S,f F E,e J A,e1,b7,j0,b I T,b I L,d6,c T M,e F D,i9,b I G,b L R,l8,c J A,d O G,b E G]),
  ([A0,L5,B3],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,b R I,b R J,e G K,g1,e1,l0,n6,b7,l7,j0,v0,d6,e E O,i9,b I G,f F J,l8,c J A,h0,b E G,a F G,c J J,c J K,c J L,f F M,e K M,b M Q,b T K,f F L,f F K,e G G,e K L,b G A,g4,b F T,d A G,d O T,c D T,c E D,t4,d E B,d F O,b I Q,j7,e F J,a M G,b S I]), ([N E F L,P F G M,B3],[a0,a3,a7,a1,a5,a2,a6,c3,i5,f F B,a K M,e1,b7,j0,d6,g5,b I G,d I A,c J A,f F F,g4,b A E,d A I,d E F,c D T]),
  ([S9,A4,B3,L5],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,c1,e8,f F A,f F B,f F O,b R I,b R K,e1,l0,b7,l7,j0,d6,b T K,i9,b B T,g5,b I G,b J M,a S K,l8,c J A,b2,b E G,e I S,e J B,b O F,b K B,t0,b L Q,d O G,e L T,b K O,d A J,d I A,f F Q,d R K,c K F,d A M,d A I,c D T,c E B,d E F,j8,i6,d M B]), ([P E F L,I8,N I M Q,K3,N E J O,J6,I7,B3,U5],[a3,a7,a1,a5,a2,a6,a8,c3,i5,f F A,f F B,d O F,a L A,a I T,m3,v3,d O I,e E K,c Q A,c O R,e L S,i9,g5,d E B,c B S,c J K,b2,l8,h0,x6,e O T,d E A,i6,b L L,c T Q,d D T,b B I]),
  ([J1,L5,B3],[a4,a0,a3,a7,a1,a5,a2,a6,c3,f F A,f F O,e G K,g1,e1,l0,b7,l7,e G O,t9,j0,v0,d6,b T L,a L S,e E O,b I G,b J L,f F R,c J A,e G Q,c Q A,b T M,c T L,b M O,b Q Q,b T J,c M S,f F S,a G T,g4,f F Q,a K Q,b8,e G B,c B S,c E J,b A R,a F G,d E K,h0]), ([L5,B3],[a4,a1,a2,a6,c3,f F A,f F O,f F T,b R J,l7,j0,c M I,e M R,e O I,b T K]),
  ([B2,P B E G,B3,Y9],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,f E A,f G A,i4,b O L,g1,b7,j0,a J D,c J I,c M E,c M F,m2,d6,a F G,b S O,c8,i9,g5,h0,c O B,b K J,d I A,z6,c L O,e F S,e I E,b R S,b T G,b T L,c O E,e M O,e G D,b K O,b E O,c L R]), ([P B E G,A1,S3,P B J Q,A0,I9,B1,X2,P G M R,P E G M],[a4,a0,a3,a7,a1,a5,a6,c3,i5,f5,d G R,b O L,e1,c J F,b7,c E I,d6,a B J,i9,h0,g5,l8,z6,d A B,e I F,b B I,v0,d I B,c L Q,b L L]),
  ([U5,B1,A5,M8,I9,O2,S3,P B J Q,A0,P B E Q,E8,X3,L6],[a4,a0,a3,a7,a1,a6,c3,i5,i0,g1,b7,j0,a F G,d6,b E L,i9,h0,g5,l8,b K J,d I A,b K Q,b K S,e M K,c O B,c O O,f G D,b A R,c T Q,d S L,b B I,b M M,d I B,x6,b L O,i6,d S J,c K O,v0,e I F]), ([U8,A0,X3,Y5,L6,P B E Q,E8],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,c O O,b R I,e1,c M B,j0,c B Q,c J I,e E K,e M K,a A T,g5,b M J,b T B,x6,e O A,i6,c O D,c K L,b Q S])
]
private def rsC9 : List (List Lit × List Cid) := [
  ([A0,A5,X3,Y5,L6,P B E Q,E8,I9,O2,S3,P B J Q,N K Q T,K9],[a4,a0,a3,a7,a1,a2,a6,c3,f G F,e O M,i4,b G Q,g1,c M A,b O Q,o9,m2,a F J,a F G,e E K,e O L,c8,h0,f G E,d S M,u9,b A S,b E Q,c L O,e I L]), ([E0,I0,D8,B2,E8,X2,L6],[a4,a0,a3,a1,a2,a6,b S M,i4,b O L,e1,d0,e G O,e I E,m2,g5,c M I,a L G,c8,b R T,a L F,d S I,d L E,c E T]),
  ([B3],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,f F A,f F B,f G A,i4,g1,e1,b7,j0,v3,b O R,a J D,c B Q,c J I,c M E,c M F,c M G,d F L,u0,m2,d6,y4,a F G,b B G,a R R,c8,i9,g5,c L T,h0,l8,b O T,b Q A,f G G,b S O,c O B,f G I,a S R,b T L,b T G,a S D,e M O,c R D,b M I,b T A,f2,x6,e O D,b K E,i6,c O E,c K L,a L F,f G B,e J G,c T Q,b J R,b B I,c R I,d I B,b L J]), ([L6,D8,E8,A1,B2,W4],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,b R I,i4,b R F,a G S,e1,b7,b O Q,i1,g7,a J D,a Q L,c J I,c M F,d G F,m2,v7,d M S,d M T,a R Q,d F G,d E L,c E F,c8,a T B,g5,c O L,a B I,b T G,d Q Q,d A B,e J R,b B I,b J R,d I B,d Q R,b L L]),
  ([D1,J7,E8,A1],[a7,a1,a2,o5,d B I,c B O,g7,b O S,c I Q]), ([F8,I9,X8,D8,O2,P G M Q,B8,E5,E8,I8],[a4,a3,a7,a1,a5,a2,a6,a8,i5,o5,a G S,a A T,c L T,b7,d O L,w0,b R A,g7,e E K,d M S,x6,d I F,c I R,c Q E,e Q A,g5,i6,b A K,d B L,a E S,u6,b2,d F A,a B B,c T Q,e I T,b B E,b B I,t2,d E G,d F F,b L I]),
  ([I9,D8,B8,O2,X8,E8,I1,X2],[a4,a0,a3,a7,a1,a5,a2,a6,i5,o5,a Q M,b F D,b O L,a G S,e1,a A T,a E F,b7,n0,w0,g7,a J M,d Q O,d M S,d M T,a R E,e L R,x6,e G T,b R O,g5,c O J,i6,w6,d I A,c K K,b K R,a L E,f G M,b O S,c M B,e M T,c O A,e J E,b J R,n2,b L L,d I B,b B I,c T Q,d A B,d E A,o3]), ([D8,X2,E8,B2],[a4,a3,a7,a1,a5,a2,o5,b S M,b R A,g7,b3,a R G,f G K,a Q M,a M R,e F F,a O F,b T G,b K E,x0,a E K,f G L,c O L,f G O,g2,d E S,b O S,c Q D]),
  ([X2,E8,B2],[a4,a0,a3,a7,a1,a5,a2,a6,c3,o5,b S M,f G Q,g1,b I O,e1,b7,j0,b J E,b R A,g7,d6,b3,i9,h0,b I G,b I J,l8,a F G,y2,c J D,c J E,c J A,g2,c J K,e F M,e F O,a M B,b E G,b O S,e I S,e J D,b T G,c Q D,b O F,e I T,a E S,d E R,b I K,d E E,u2,d Q S,e E L,b F S,a F D,b L I,i6,d E G]), ([P D E G,B2],[a4,a0,a3,a7,a1,a5,a2,a6,c3,o5,b O L,g1,b I O,e1,b7,j0,b R A,g7,c J B,a F G,y2,d6,g2,c J J,c J K,i9,b I G,b I I,b I J,b O S,e F F,e F K,e G O,l8,c J A,e G Q,e I S,b T G,b E G,b T M,b J F,b O F,e I T,c Q D,e J D,a K E,a L D,b I K,a E S,d E R,d E T,e E L,u2,d O S,b L I,b F S,a F D,d E G,i6]),
  ([P D E J,B2],[a4,a3,a7,a1,a5,a2,a6,o5,f G S,g2,c J J,c J K,g7,b O S,e E K,h0,b J L,e G Q,b T M,c Q D,e J D,e M B,d E S,b K E,x0]), ([N J K S,E8,A1,I9,D8,F8,B8,E5,W3,N E J Q],[a3,a7,a1,a2,a6,i5,o5,c L T,b E S,i1,g7,e E K,e M A,c I Q,e M B,g5,b T E,a J Q,d1,d I A,d B I,b K R,f G M]),
  ([E8,N I Q R,F8,A1,B8,B2],[a3,a7,a1,a2,a6,o5,f G R,f G S,f G T,b K E,c L T,g7,c O B,e E K,a Q G,c Q D,i9,h0,g5,b K B,l8,u6,f I A,c B S,b2,c T Q,e Q A,b B I,u3,d K J]), ([N I Q R,B8,F8,A1,B2],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,f G T,f I B,b E B,g1,e1,b7,i1,w0,g7,a E B,d6,x6,a Q G,c T E,i9,b D K,g5,b K B,l8,l4,i6,b D F,d I B,b L I,d O Q,b J R,a Q F,e I T,b T E,f B T,e Q A,c A F,c5,d J J,d7,n1]),
  ([P K S T,A2,A1,N E K O,D8,P J K S],[a4,a0,a3,a7,a1,a5,a2,a6,o5,a Q T,f B T,i0,a G S,g1,c5,f3,g7,a Q S,c A F,d7,c Q L,n1,e K K,d J J,w6]), ([F5,P J K S,A1,F8,D8,F6,I9],[a4,a0,a3,a7,a1,a5,a2,a6,i5,o5,f B T,i4,i0,a G S,g1,b7,i1,w0,g7,b S S,m2,d M S,d M T,x6,c T E,c8,b D F,i6,c R D,d I B,c A F,f I E,b L I,e Q A,d O Q,b T E,b J Q,e G S,e K J,t1,d M J,d7,c A T,n1,m4,d J J,e L B,w6])
]
private def rsC10 : List (List Lit × List Cid) := [
  ([P J K S,A1,D8,F8,F6,I9],[a4,a0,a3,a7,a1,a2,a6,i5,o5,f I F,a G S,e1,b7,b E S,i1,g7,b S S,d M S,d M T,c Q D,a S B,b D S,g5,t6,l4,c B S,c M I,b2,e G T,a S E,e Q A,w6,b T B,b T E,d F A,u6,c O S,e G S,c T Q,b G G,b B I,l6,d D T,b L I]), ([A1,F8,B2],[a4,a7,a1,a6,c3,o5,f G S,f G T,b7,b R A,g7,d6,e M S,h0,f I G,a Q R,e J D,e F F,f I D,b T G]),
  ([E5,A2,F6,M7,F8,N D E I],[a0,a7,a1,a5,a2,o5,e T T,g1,t1,d T B,g7,b S S,d7,c A F,c S E,b D I,i8,d K A,f B B,d M Q,c A T]), ([F8,B2],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,f G S,f G T,f I I,i4,b G Q,g1,e1,b7,w0,b S S,b T M,m2,a F J,d6,x6,e O G,c8,h0,g5,b J L,c R D,e G Q,t1,c M I,d A F,l4,b B J,i6,e E F,d7,f I J,n1,w6,e L B,e L O,m4,d M O,c A T]),
  ([F6,D6,B2,E5],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,f G S,f G T,f I K,i4,e1,b7,w0,b O S,m2,d6,x6,a I T,c8,i9,h0,g5,b J L,a I S,l8,c R D,e G Q,t1,c M I,d T Q,e A O,d A F,l4,b B I,b B J,i6,f A T,e E G,c A K,b T L,d K F,c S F,e I G]), ([B7,B2],[a4,a0,a3,a7,a1,a2,a6,c3,o5,b S O,b T M,f G S,f I K,i4,b R D,b R F,e1,b7,b O R,w0,b O S,m2,d6,a I T,c8,h0,g5,a I S,c Q T,a O G,w6,f I L,w5,e O E,b T G,a S R,a R J,a T F,c F M,c M A,c Q S,z8,l4,b R Q,f A T,q2]),
  ([M7,A2,A6,E5,B8,Q2],[a4,a0,a3,a7,a1,a5,a2,a6,c3,o5,i4,g1,b7,b O R,i1,g7,m2,d6,w5,c8,t1,d T Q,e T T,d7,c A K,b J Q,b J R,b J S,n1,d K I,e I I,e J M,b T E,c S G,b T B,a Q E,d M L,c A T,t7,y8,e K O,y9,b K E]), ([R6,E2,I8,A6,A2,E5,P I M S,B8,P I M R],[a3,a7,a5,a2,o5,e J M,g7,c S G,w8,b T B,c A K,a Q E,d M L,c A T,t7,y8,e K O,y9,b K E]),
  ([E2,A2,B8,D8,A1,A6,I9],[a4,a0,a3,a7,a5,a2,i5,o5,i4,v6,a G S,a I T,d I E,i1,g7,b S R,m2,x7,a I K,a I S,b J Q,b J R,b J S,a T Q,c8,c0,c A B,e I T,c S F,w6,f I O,e G S,b T E,f I Q,d K I,c A I,c A K,c A L,d Q Q,c2,f9,e B I,e J R,e L I,d T O,b K E,b M A,h6,d T T]), ([F5,B8,A1,A6,D8,I9],[a4,a0,a3,a7,a1,a2,a6,c3,i5,o5,v6,a G S,g1,a I T,b7,v3,b O R,w0,g7,a I K,d M S,d M T,x6,c0,b D F,i6,w6,d I B,f I R,n1,c B E,d7,a L E,a D E,c F O,c I G,a R O,e M L,b T B,b L L,c G M,d Q R,e J E,t2]),
  ([B2],[a4,a0,a3,a7,a1,a2,a6,c3,i5,o5,f G S,f G T,f I K,f I M,v6,b R F,e1,b7,v3,b O R,g7,b S R,n0,b O S,d6,a T Q,a I T,i9,h0,g5,c S F,a I K,l8,a R J,c0,a S R,w6,b T G,f I S,c K K,l4,a L E,c B O,c M B,f G Q,a R O,e M L,c O B,b T B,c O A,e J E,b J R,l5,b L L,d I B,b B I,c T Q,d A B,d E A,o3]), ([B8,A6],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,f I T,g1,e1,g2,b7,b O Q,b O R,i1,w0,g7,d6,e O J,w5,x6,h7,g5,c F Q,c M D,c S L,b T D,l4,e G S,i6,b J Q,d7,d I E,n1]),
  ([A2,J6,A6],[a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,f I T,f J A,g1,b I O,e1,d2,a I T,c A A,b7,b O Q,b R A,y2,b E F,d I E,d6,d M R,n1,h0,g5,l8,d7,c B A,a D E,c F M,b D F,e9,d I B,o9,b L O,c I I,d S A]), ([J6,A6],[a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,f I T,f J A,f J B,g1,e1,a I T,g2,b7,b O Q,i1,w0,g7,a F G,b E S,d6,x6,h7,i9,h0,g5,i6,b T D,l8,c K K,l4,c B O,c M A,e9,o9,c M T,e F L,b L O,d I B,b B I,c T Q,d A B,d E A,c D R]),
  ([B9,A6,E5],[a0,a3,a7,a1,a2,c3,o5,f I T,f J D,e1,a I T,b O Q,i1,g7,b F Q,b J Q,h7,c K K,l4,b T D,a L E,c M A,e I D,e9,c M T,o9]), ([A4,P I M Q,O3,D8,A2,I0,E3,J7],[a4,a0,a3,a7,a5,a2,o5,f I T,i4,i0,i1,g7,b0,m2,h7,c8,b T D,e G S,e I D,c S L,d K E,c A J,c A L,d R T,d S B,e B G,e K B,b K F,b T F,e L E])
]
private def rsC11 : List (List Lit × List Cid) := [
  ([A6,E5],[a4,a0,a3,a7,a1,a5,a2,a6,c3,i5,o5,f I T,f J A,f J D,f J E,i4,g1,a I T,g2,b7,b O Q,i1,w0,g7,b S R,b J Q,b J R,m2,a F G,a F Q,b B G,a L K,o4,x6,h7,c8,b E K,b F M,b D F,i6,b T D,a Q F,f J F,o9,a K G,a Q B,e9,c A J,c F M,c Q S,d7,n1,d M F,c A R,c A S,q2,m1,e J L,b T F,e D G,e K Q,y9,b K F]), ([E2,A2,E5],[a4,a3,a7,a1,a5,a2,a6,i5,o5,f I T,c B D,f J G,a G E,a A T,c A A,i1,g7,b S R,a D L,b O S,e E K,a A S,d I E,d J F,h7,b D K,b J Q,b J R,b T D,a Q F,e G S,f J F,a J F,o9,a J E,a Q B,c A E,d M F,d J J,c A R,e A S]),
  ([A2,E5],[a4,a0,a3,a7,a1,a5,a2,a6,i5,o5,f I T,f J G,f J I,b E B,g1,b I O,e1,c A A,i1,g7,b S R,b O S,b Q A,e E K,y2,h7,i9,n1,g5,h0,b T D,l8,a D T,c B G,d7,c B A,a D B,b D F,i2,d I B,b L I,d O Q,b G G,e G S,a J F,c B K,t1,c G B,c G S,d J S,a S D,e O Q,b L D,b T F,a L O,e J J,z9]), ([F5,B1,A5],[a4,a3,a7,a1,a5,a2,a6,a8,c3,i5,o5,f I T,i6,a D K,b7,v3,a T I,w0,d6,c T O,x6,b B T,b J L,c J J,b Q F,e F I,e G Q,b K M,b O B,d A J,d A Q,d L D,d G L,c E E,a B D,d A I,b A Q,d A M,d Q F,c K G]),
  ([P D E J,B1,B9],[a4,a0,a3,a1,a5,a2,a6,c3,o5,f I T,e1,g2,c J J,j0,v3,a T I,e E K,e F I,c T O,b B T,g5,b I G,b J L,b K M,c J A,e G Q,d E F,b O B,c E A,d A I,g4,d A M,d Q F,c K G]), ([B1,E5],[a0,a3,a7,a1,a2,a6,i5,o5,f I T,f J G,f J J,g1,e1,i1,b S R,b O S,e E K,f J K,i9,g5,f J L,l8,c K M,l4,a F G,d I A,h0,b K M,a M F,e F I,a M E,a J F,c B R,c M J,a L O,c O F,e O Q,z9,b T F,e G F,e J J,b E M,b J Q,c L S,c R J,c T Q,b L I,b B I,d I B]),
  ([I9,E8,M3,E5],[a0,a3,a7,a1,a2,a6,f I T,f J G,f J M,g1,b O T,e E K,o9,a F G,g5,c I S,c Q F,h0,u6,c T Q,c B T,d B I,e M G,d4]), ([B9,E5],[a4,a0,a3,a7,a1,a5,a2,a6,c3,o5,f I T,f J E,f J M,e1,j0,i1,g7,b O T,b Q A,e E K,o9,h7,i9,b D S,g5,b I G,a S D,c I S,c Q F,b T D,l8,t6,l4,c J A,c S L,a D J,a E S,d F A,b E G,e G S,b G G,e E L,b L I,e5,d E G,b B I,a B K,f J O,c E K,d B J,e K M,e M G,b G A,d R B]),
  ([E5],[a4,a3,a7,a1,a5,a2,a6,c3,i5,o5,f I T,f J G,f J J,f J M,f J Q,j0,b J E,w0,g7,b O T,b Q A,e E K,o9,i6,h7,b J L,a S D,c Q F,x6,c S L,a E S,c J L,d E S,e G Q,d E E,e M G,b O B,a F D,a R G,d Q A]), ([P J R S,A2],[a4,a0,a3,a7,a1,a5,a2,a6,o5,f I T,f J R,i4,g1,g7,b S R,a L L,w6,m2,e G T,c8,a J F,c S L,c G S,e D E,e K D,d7,c A S,n1,d M E]),
  ([F5],[a4,a0,a3,a7,a1,a5,a2,a6,i5,o5,f J R,i4,i0,g1,w0,g7,b S R,b S S,a L L,w6,e E B,m2,e G T,e J A,b D F,c8,c J J,a F G,x6,h0,i6,f J S,e J K,d M D,c A R,c A S,e A J,e D D,e L F]), ([],[a4,a0,a3,a7,a1,a2,o5,f I T,f J R,f J T,i4,e1,g7,b S R,b S S,b F R,w6,m2,c K M,l4,e G T,e J A,c8,a J F,b2,c O F,e L F,e G E])
]

private def rupStepsC : StepTree := .node (.node (.node (.leaf rsC0) (.node (.leaf rsC1) (.leaf rsC2))) (.node (.leaf rsC3) (.node (.leaf rsC4) (.leaf rsC5)))) (.node (.node (.leaf rsC6) (.node (.leaf rsC7) (.leaf rsC8))) (.node (.leaf rsC9) (.node (.leaf rsC10) (.leaf rsC11))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_C : checkProof initClausesC origSpecsC rupStepsC = true := rfl

private def initClausesD : List (List Lit) := [[P I J K], [P J K L], [A2,P B D E,O9], [B0,A1,A0], [P F G I,P L M O], [P F G I], [P L M O], [P G J K], [N B D E,B6], [N B D E], [N E J K], [N I L O], [R4]]

private def spD0 : List (OrigSpec) := [
  .m1T A B D E, .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3T A B D F, .m1F A B D J, .m1T A B E F, .m3F A B E F,
  .m1F A B E M, .m3F A B E M, .m3F A B E O, .m3F A B J M, .m3F A B M O, .m3F A B M Q, .m1T A D E F, .m2F A D E F,
  .m3F A D E F, .m1T A D E J, .m3T A D E J, .m2F A D E M, .m3F A D E M, .m1F A D F J, .m3T A D G I, .m1F A D G J,
  .m1F A D G M, .m1F A D J M, .m3F A D J M, .m1F A E F J, .m3F A E F J, .m3F A E F M, .m3F A E F O, .m3F A E F Q
]
private def spD1 : List (OrigSpec) := [
  .m1F A E G J, .m3F A E J K, .m3F A E J M, .m3F A E J O, .m3F A E M O, .m3F A E M Q, .m3T A F G I, .m1F A F G J,
  .m3T A F I L, .m3T A F J O, .m2F A G J M, .m3F A G J M, .m3T A I K L, .m1F B D E F, .m3F B D E F, .m2F B D E M,
  .m3F B D E M, .m3F B D E O, .m2F B D E Q, .m3F B D E Q, .m1F B D F G, .m3F B D F G, .m3T B D F G, .m3T B D F I,
  .m1F B D F J, .m3F B D F J, .m3F B D F K, .m3T B D G I, .m1F B D G J, .m3F B D G K, .m1F B D I J, .m2F B D J K
]
private def spD2 : List (OrigSpec) := [
  .m3F B D J K, .m3F B D J M, .m1F B D K M, .m3F B D K O, .m2T B E F G, .m1F B E F J, .m1F B E F K, .m3F B E F K,
  .m3F B E F M, .m1F B E G J, .m1F B E J K, .m3F B E J K, .m3F B E J M, .m3F B E J O, .m3F B E J Q, .m2F B E M O,
  .m3F B E M O, .m2F B E M Q, .m2T B E M Q, .m3F B E M Q, .m3T B E M Q, .m3F B E M R, .m3F B E Q R, .m3T B F G I,
  .m1F B F G J, .m3T B F I L, .m3F B F M O, .m1F B F M Q, .m3F B J K M, .m3F B M O Q, .m3F B O Q R, .m2T D E F G
]
private def spD3 : List (OrigSpec) := [
  .m1F D E F I, .m2T D E F I, .m1F D E F J, .m3F D E F J, .m2T D E F L, .m3F D E F L, .m2F D E F M, .m3F D E F M,
  .m3F D E F O, .m2T D E G I, .m3T D E G I, .m1F D E G J, .m3F D E G K, .m1T D E G M, .m1F D E I J, .m3T D E I L,
  .m2F D E J K, .m1T D E J L, .m2T D E J L, .m2F D E J M, .m1T D E J O, .m2F D E J O, .m3F D E K M, .m3F D E L Q,
  .m3F D E M O, .m3T D E M O, .m1T D E M Q, .m3F D E M Q, .m3F D E M R, .m3F D E Q R, .m2T D F G I, .m3T D F G I
]
private def spD4 : List (OrigSpec) := [
  .m1F D F G J, .m3T D F G L, .m3T D F I L, .m2T D F J K, .m1T D F J L, .m1F D F J M, .m3F D F J M, .m1T D F K L,
  .m1F D F L M, .m2T D G I L, .m3T D G I L, .m3T D G I M, .m1F D G J K, .m2T D G J K, .m1F D G J M, .m2F D G J M,
  .m3F D G J M, .m2F D G J O, .m3F D G J O, .m3F D G J Q, .m1T D G K L, .m1F D G K M, .m3F D G K M, .m2T D I J K,
  .m3T D I K L, .m3T D I L Q, .m2T D J K L, .m3T D J K L, .m1F D J K M, .m2F D J K M, .m3F D J K M, .m2F D J K O
]
private def spD5 : List (OrigSpec) := [
  .m3F D J K O, .m2F D J K Q, .m3F D J K Q, .m1F D J L M, .m2T D J M O, .m3T D J M O, .m2F D K L M, .m3T D K L M,
  .m3T D K M O, .m2T D M O Q, .m3F D M Q R, .m3F D O Q R, .m2T E F G I, .m3T E F G I, .m1F E F G J, .m3F E F G J,
  .m1F E F G K, .m3F E F G K, .m1F E F G M, .m1F E F G O, .m1F E F I J, .m1F E F I O, .m1F E F J M, .m1F E F J Q,
  .m1F E F K O, .m1F E F M O, .m3T E G I K, .m2T E G J K, .m1F E G J O, .m1F E G K M, .m1F E G K O, .m2F E G M O
]
private def spD6 : List (OrigSpec) := [
  .m2T E I J K, .m1F E I J L, .m1F E I J O, .m1F E I K M, .m1F E I K O, .m1F E I K Q, .m1F E I K R, .m1F E J K M,
  .m1F E J K O, .m3F E J K O, .m1F E J K Q, .m2F E J K Q, .m3F E J K Q, .m2F E J K R, .m3F E J K R, .m2F E J L Q,
  .m1F E J M O, .m1T E J M O, .m2F E J M O, .m1F E J M Q, .m2F E J M Q, .m3F E J M Q, .m2F E J M R, .m1F E J O Q,
  .m2F E J O Q, .m2F E J O R, .m1F E K M O, .m3F E K M O, .m2F E K M Q, .m3F E K M Q, .m3F E K M R, .m2F E K Q R
]
private def spD7 : List (OrigSpec) := [
  .m2F E M O Q, .m3F E M O Q, .m2F E M O R, .m3F E M O R, .m2F E M O S, .m3F E M O S, .m2F E M Q R, .m3F E M Q R,
  .m2F E M Q S, .m3F E M Q S, .m3F E O Q R, .m3F E O R S, .m2F E O S T, .m3F E O S T, .m1T F G I K, .m3T F G I K,
  .m2T F G I L, .m3T F G I L, .m1T F G I O, .m2T F G J K, .m3T F G J K, .m2F F G J M, .m3F F G J M, .m2F F G J O,
  .m3F F G J O, .m2F F G J Q, .m3F F G J Q, .m3T F G K L, .m1F F G K M, .m2F F G K M, .m3F F G K M, .m2F F G K O
]
private def spD8 : List (OrigSpec) := [
  .m2F F G M O, .m3F F G M O, .m2F F G M Q, .m3T F I J K, .m2T F I J L, .m2T F I K L, .m3T F I K L, .m2F F I K M,
  .m3F F I K M, .m3T F I K Q, .m2F F I L O, .m3F F I L O, .m2T F J K L, .m3T F J K L, .m1F F J K M, .m3F F J K O,
  .m2F F J M O, .m3F F J M O, .m2F F J O R, .m3T F K M O, .m3F F K M T, .m2T F K O Q, .m3T F K O Q, .m2F F K Q T,
  .m1T F L M O, .m2T F L M O, .m3T F L M O, .m1T F L O Q, .m3T F L O Q, .m3T F L O R, .m3T F L Q R, .m2F F M O Q
]
private def spD9 : List (OrigSpec) := [
  .m3F F M O R, .m2F F M Q R, .m2F F M Q T, .m3F F M Q T, .m3F F O Q R, .m2F G I J M, .m2F G I J O, .m1T G I K L,
  .m3T G I K L, .m1F G I K M, .m2F G I K M, .m3F G I K M, .m1F G I K O, .m2F G I K O, .m2F G I K Q, .m2F G I L O,
  .m3F G I L O, .m1T G I M O, .m2F G I M O, .m2T G J K L, .m3T G J K L, .m1T G J K M, .m3T G J K M, .m2T G J K O,
  .m3T G J K O, .m1F G J L M, .m2T G J M O, .m1F G J M Q, .m1T G J M Q, .m2F G K L O, .m3F G K L O, .m2T G K M O
]
private def spD10 : List (OrigSpec) := [
  .m3T G K M Q, .m3F G K O R, .m3T G L Q R, .m2F G M Q S, .m3F G M Q S, .m2T I J K L, .m3T I J K L, .m1T I J K M,
  .m2F I J K M, .m2T I J K M, .m3T I J K M, .m2F I J K O, .m2T I J K O, .m3T I J K O, .m2T I J L O, .m2T I J L R,
  .m1T I J M O, .m2T I J M O, .m1T I J O Q, .m2T I J O Q, .m1T I K L Q, .m2F I K L Q, .m1T I K M O, .m2F I K M O,
  .m2T I K M O, .m3T I K M O, .m3T I K M Q, .m1F I K M R, .m1T I K M R, .m3T I K M R, .m3T I K M S, .m2T I K O Q
]
private def spD11 : List (OrigSpec) := [
  .m2T I K O R, .m3T I K O R, .m2T I K O S, .m1T I K Q R, .m2T I K Q R, .m3T I K Q R, .m2T I K Q S, .m1T I K R S,
  .m2T I K R S, .m3T I K R S, .m3T I L M O, .m2F I L M Q, .m1F I L O Q, .m2F I L O Q, .m3F I L O Q, .m1F I L O R,
  .m2F I L O R, .m1T I L Q R, .m2F I L Q R, .m3T I L Q R, .m2F I M O Q, .m2T I M O Q, .m2F I M O R, .m3F I M O R,
  .m3T I M O R, .m2F I M O S, .m3F I M O S, .m2T I M Q R, .m2F I O Q R, .m2T I O Q R, .m2F I O Q S, .m3T J K L O
]
private def spD12 : List (OrigSpec) := [
  .m1T J K L Q, .m3T J K L Q, .m1F J K M O, .m1T J K M O, .m2F J K M O, .m2T J K M O, .m3F J K M O, .m1F J K M Q,
  .m1T J K M Q, .m2F J K M Q, .m3F J K M Q, .m3T J K M Q, .m1F J K M R, .m2F J K M R, .m3F J K M R, .m1F J K M S,
  .m2F J K M S, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m1F J K O Q, .m1T J K O Q, .m1F J K O R, .m2F J K O R,
  .m3F J K O R, .m1F J K O S, .m3F J K O S, .m1F J K Q R, .m2F J K Q R, .m3F J K Q R, .m2F J K Q S, .m3F J K Q S
]
private def spD13 : List (OrigSpec) := [
  .m2F J K Q T, .m3F J K R S, .m2F J L M Q, .m2F J L O Q, .m2F J L Q S, .m2F J M O Q, .m3F J M O Q, .m2F J M O R,
  .m2T J M O R, .m3F J M O R, .m2F J M O S, .m3F J M O S, .m2F J M Q R, .m2T J M Q R, .m3F J M Q R, .m2F J M Q S,
  .m3F J M Q S, .m2F J O Q R, .m3F J O Q R, .m3F J O Q S, .m3F J O R S, .m2F K L M Q, .m2F K L M S, .m2F K L O Q,
  .m2F K L O R, .m2F K L Q R, .m2T K L Q R, .m2F K L R S, .m2F K M O Q, .m2T K M O Q, .m3T K M O Q, .m2F K M O R
]
private def spD14 : List (OrigSpec) := [
  .m2T K M O R, .m3T K M O R, .m2F K M O S, .m2T K M O S, .m1T K M Q R, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R,
  .m1T K M R S, .m2F K M R S, .m2T K M R S, .m3F K M R S, .m2F K O Q R, .m2T K O Q R, .m3F K O Q R, .m3T K O Q R,
  .m2T K O Q S, .m3T K O Q S, .m2F K O R S, .m2T K O R S, .m3F K O R S, .m3T K O R S, .m1F K Q R S, .m2F K Q R S,
  .m2T K Q R S, .m3F K Q R S, .m2F K Q S T, .m2F K R S T, .m1T L M O Q, .m3T L M O Q, .m1T L M O R, .m3T L M O R
]
private def spD15 : List (OrigSpec) := [
  .m2F L M Q R, .m2T L M Q R, .m3T L M Q R, .m2T L M R S, .m1T L O Q R, .m2F L O Q R, .m3F L O Q R, .m3T L O Q R,
  .m3T L O Q S, .m2F L O R S, .m2T L O R S, .m3F L O R S, .m1F L Q R S, .m2T L Q R S, .m3T L Q R S, .m1F M O Q R,
  .m1T M O Q R, .m2F M O Q R, .m2T M O Q R, .m3F M O Q R, .m3T M O Q R, .m1T M O Q S, .m3F M O Q T, .m2F M O R S,
  .m3F M O R S, .m2F M O R T, .m3F M O R T, .m2F M O S T, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m3F M Q R T
]
private def spD16 : List (OrigSpec) := [
  .m2F M Q S T, .m2F M R S T, .m2T M R S T, .m3F M R S T, .m3T M R S T, .m1T O Q R S, .m2F O Q R S, .m2T O Q R S,
  .m3F O Q R S, .m2F O Q R T, .m2F O Q S T, .m2T O Q S T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T,
  .m2F Q R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F K, .k5 A B D F L, .k5 A B D F M,
  .k5 A B D F O, .k5 A B D F Q, .k5 A B D G I, .k5 A B D G L, .k5 A B D I L, .k5 A B D J K, .k5 A B D J L, .k5 A B D K L
]
private def spD17 : List (OrigSpec) := [
  .k5 A B E F I, .k5 A B E G I, .k5 A B E G L, .k5 A B E J L, .k5 A B F G I, .k5 A B F I L, .k5 A B F J L, .k5 A B F K L,
  .k5 A B F L Q, .k5 A D E G I, .k5 A D F G I, .k5 A D F I L, .k5 A D F K L, .k5 A D F L Q, .k5 A D G I L, .k5 A D G K L,
  .k5 A D G L Q, .k5 A D G L R, .k5 A D G M Q, .k5 A D G O R, .k5 A D I L Q, .k5 A D J K L, .k5 A D J L R, .k5 A D J M Q,
  .k5 A E F G I, .k5 A E G I L, .k5 A E G L Q, .k5 A E G L R, .k5 A F G I L, .k5 A F G I O, .k5 A F G I Q, .k5 A F G K L
]
private def spD18 : List (OrigSpec) := [
  .k5 A F I K L, .k5 A F I L Q, .k5 A F J K L, .k5 A F J M Q, .k5 A F J O Q, .k5 A F J O R, .k5 A F L O R, .k5 A G J K L,
  .k5 A G J M Q, .k5 A G M O Q, .k5 A I L R T, .k5 A I L S T, .k5 B D F G I, .k5 B D F G K, .k5 B D F I L, .k5 B D F I Q,
  .k5 B D F L R, .k5 B D G I K, .k5 B D G I L, .k5 B D G I Q, .k5 B D G J K, .k5 B D G K L, .k5 B D G L Q, .k5 B D G L R,
  .k5 B D I L Q, .k5 B D I L S, .k5 B D J K L, .k5 B D J K M, .k5 B D J Q R, .k5 B E F G I, .k5 B E G I L, .k5 B E G L Q
]
private def spD19 : List (OrigSpec) := [
  .k5 B E G L R, .k5 B E J O R, .k5 B E M O Q, .k5 B F G I L, .k5 B F G K L, .k5 B F J K L, .k5 B F J O Q, .k5 B F L O R,
  .k5 B G J K L, .k5 B G J O R, .k5 B I J K M, .k5 B I L Q S, .k5 B J K Q R, .k5 B J K Q S, .k5 B K M O Q, .k5 B K M O R,
  .k5 B K M Q S, .k5 B K M R S, .k5 D E F G I, .k5 D E G I K, .k5 D E G I L, .k5 D E G I M, .k5 D E G I Q, .k5 D E G M O,
  .k5 D E I O R, .k5 D E J O R, .k5 D E J Q R, .k5 D E K Q R, .k5 D E M O Q, .k5 D E M O R, .k5 D E M Q R, .k5 D E M R S
]
private def spD20 : List (OrigSpec) := [
  .k5 D E O Q S, .k5 D F G I K, .k5 D F G I L, .k5 D F G I O, .k5 D F G I Q, .k5 D F G K L, .k5 D F G L Q, .k5 D F G L R,
  .k5 D F G M O, .k5 D F G O Q, .k5 D F I K L, .k5 D F I L Q, .k5 D F J K L, .k5 D F J M Q, .k5 D F J O Q, .k5 D F J O R,
  .k5 D F K M R, .k5 D F L O R, .k5 D F M O Q, .k5 D F M O R, .k5 D F M Q R, .k5 D G I K L, .k5 D G I K M, .k5 D G I L Q,
  .k5 D G I M O, .k5 D G I O Q, .k5 D G I O R, .k5 D G J K L, .k5 D G J O R, .k5 D G K M Q, .k5 D G K O Q, .k5 D G K O R
]
private def spD21 : List (OrigSpec) := [
  .k5 D G K Q R, .k5 D G K Q S, .k5 D G K R S, .k5 D G K R T, .k5 D G L Q R, .k5 D G L R S, .k5 D G M O Q, .k5 D I J K L,
  .k5 D I K M O, .k5 D I K O Q, .k5 D I K O R, .k5 D I K O S, .k5 D I K Q R, .k5 D I L Q R, .k5 D I L Q S, .k5 D I L R S,
  .k5 D I O Q R, .k5 D I Q R S, .k5 D J K L Q, .k5 D J K L R, .k5 D J K L S, .k5 D J K M O, .k5 D J K M Q, .k5 D J K M R,
  .k5 D J K O R, .k5 D J K Q R, .k5 D J K Q S, .k5 D J K R S, .k5 D J L Q R, .k5 D J L Q S, .k5 D J M O Q, .k5 D J M O R
]
private def spD22 : List (OrigSpec) := [
  .k5 D J M Q R, .k5 D K M O Q, .k5 D K M O R, .k5 D K M Q R, .k5 D K O R S, .k5 D L M O R, .k5 E F G I L, .k5 E F G K L,
  .k5 E F M O Q, .k5 E F M O R, .k5 E F M Q R, .k5 E G J K L, .k5 E I J K L, .k5 E I L R S, .k5 E K O Q T, .k5 E K O R S,
  .k5 E M O Q R, .k5 E M O Q S, .k5 E M O R S, .k5 F G I K L, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q, .k5 F G I K R,
  .k5 F G I K S, .k5 F G I L Q, .k5 F G I L R, .k5 F G I M O, .k5 F G I M Q, .k5 F G I M R, .k5 F G I O Q, .k5 F G I O R
]
private def spD23 : List (OrigSpec) := [
  .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G J K L, .k5 F G J M O, .k5 F G J O R, .k5 F G K M O,
  .k5 F G K M Q, .k5 F G K M R, .k5 F G K O Q, .k5 F G K O R, .k5 F G K Q R, .k5 F G K Q S, .k5 F G K R S, .k5 F G L M O,
  .k5 F G L O R, .k5 F G L O S, .k5 F G L O T, .k5 F G L Q R, .k5 F G L Q S, .k5 F G L R S, .k5 F G M O Q, .k5 F G M O R,
  .k5 F G O Q R, .k5 F I J K L, .k5 F I J K M, .k5 F I K M O, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I K O R
]
private def spD24 : List (OrigSpec) := [
  .k5 F I K O S, .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R S, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L Q T, .k5 F I L R S,
  .k5 F I L R T, .k5 F I L S T, .k5 F I M O Q, .k5 F I M O R, .k5 F I M Q R, .k5 F I M R S, .k5 F I O Q R, .k5 F I O R S,
  .k5 F I O R T, .k5 F I Q R S, .k5 F J K O R, .k5 F J K Q R, .k5 F J K Q S, .k5 F J L O R, .k5 F J M O Q, .k5 F J M O R,
  .k5 F J M Q R, .k5 F K M O Q, .k5 F K M O R, .k5 F K M Q R, .k5 F K O Q S, .k5 F K O Q T, .k5 F K O R S, .k5 F L M O Q
]
private def spD25 : List (OrigSpec) := [
  .k5 F L M O R, .k5 F L M O S, .k5 F L M O T, .k5 F L M Q R, .k5 F L M R S, .k5 F L O Q R, .k5 F L O Q S, .k5 F L O Q T,
  .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L Q R S, .k5 F L Q R T, .k5 F L Q S T, .k5 F L R S T, .k5 F M O Q R,
  .k5 F M O Q T, .k5 F M O R S, .k5 F M O R T, .k5 F M Q R S, .k5 F O Q R S, .k5 F O R S T, .k5 F Q R S T, .k5 G I J K L,
  .k5 G I J K M, .k5 G I J K O, .k5 G I L Q R, .k5 G I M O R, .k5 G J K M O, .k5 G J K M R, .k5 G J K M T, .k5 G J K O Q
]
private def spD26 : List (OrigSpec) := [
  .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K Q T, .k5 G J K R S, .k5 G J L Q R, .k5 G J M O Q,
  .k5 G J M O R, .k5 G J M O S, .k5 G J M O T, .k5 G J M Q R, .k5 G J M R S, .k5 G J O Q R, .k5 G J O Q S, .k5 G J O Q T,
  .k5 G J O R S, .k5 G J O R T, .k5 G J Q R S, .k5 G K M O Q, .k5 G K M O R, .k5 G K M Q R, .k5 G K M Q S, .k5 G K O Q R,
  .k5 G K O Q S, .k5 G K O Q T, .k5 G K O R S, .k5 G K Q R S, .k5 G L M O R, .k5 G L M Q R, .k5 G L R S T, .k5 G M O Q R
]
private def spD27 : List (OrigSpec) := [
  .k5 G M R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q,
  .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K R S,
  .k5 I J L Q R, .k5 I J L Q S, .k5 I J M O Q, .k5 I J M Q R, .k5 I J O Q R, .k5 I J O Q S, .k5 I J O R S, .k5 I J O S T,
  .k5 I J Q R S, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M Q T, .k5 I K M R S
]
private def spD28 : List (OrigSpec) := [
  .k5 I K M R T, .k5 I K M S T, .k5 I K O Q R, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S, .k5 I K O R T, .k5 I K O S T,
  .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O R, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T,
  .k5 I L R S T, .k5 I M O Q R, .k5 I M R S T, .k5 I O Q R S, .k5 I O R S T, .k5 I Q R S T, .k5 J K M O R, .k5 J K M Q R,
  .k5 J K O Q T, .k5 J K O R S, .k5 J M O Q R, .k5 J M O R S, .k5 J M R S T, .k5 J O R S T, .k5 K M O Q S, .k5 K M O Q T
]
private def spD29 : List (OrigSpec) := [
  .k5 K M O R S, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T,
  .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T,
  .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T,
  .k5 L O R S T, .k5 L Q R S T, .k5 M O Q R S, .k5 M O R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E F M, .k6 A B D E F R
]
private def spD30 : List (OrigSpec) := [
  .k6 A B D E J K, .k6 A B D E K M, .k6 A B D E M O, .k6 A B D E M Q, .k6 A B D E M R, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O Q,
  .k6 A B D E O R, .k6 A B D E O S, .k6 A B D E O T, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E R S, .k6 A B D E R T,
  .k6 A B D E S T, .k6 A B D F G J, .k6 A B D F I J, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J Q, .k6 A B D F M O, .k6 A B D F M Q,
  .k6 A B D F O Q, .k6 A B D G I J, .k6 A B D G J M, .k6 A B D G J O, .k6 A B D G J Q, .k6 A B D G K M, .k6 A B D J K M, .k6 A B D J K O
]
private def spD31 : List (OrigSpec) := [
  .k6 A B D J K Q, .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J O Q, .k6 A B D J O R, .k6 A B D J O T,
  .k6 A B D K M O, .k6 A B D M O R, .k6 A B D M Q R, .k6 A B D M R S, .k6 A B D O R S, .k6 A B D O S T, .k6 A B E F M O, .k6 A B E F M Q,
  .k6 A B E F M R, .k6 A B E F M S, .k6 A B E F M T, .k6 A B E F O R, .k6 A B E F O S, .k6 A B E F O T, .k6 A B E F Q R, .k6 A B E F Q S,
  .k6 A B E F Q T, .k6 A B E F R S, .k6 A B E F R T, .k6 A B E F S T, .k6 A B E J K M, .k6 A B E J K O, .k6 A B E J K Q, .k6 A B E K M O
]
private def spD32 : List (OrigSpec) := [
  .k6 A B E K R S, .k6 A B E M O Q, .k6 A B E M O R, .k6 A B E M O S, .k6 A B E M Q R, .k6 A B E M Q S, .k6 A B E M Q T, .k6 A B E M R S,
  .k6 A B E M R T, .k6 A B E M S T, .k6 A B E O Q R, .k6 A B E O R S, .k6 A B E O S T, .k6 A B E Q R S, .k6 A B E Q R T, .k6 A B E Q S T,
  .k6 A B E R S T, .k6 A B F M O Q, .k6 A B F M O R, .k6 A B F M O S, .k6 A B F M Q S, .k6 A B J K M O, .k6 A B M O Q R, .k6 A B M O Q S,
  .k6 A B M O Q T, .k6 A B M O R S, .k6 A B M O R T, .k6 A B M O S T, .k6 A B M Q R S, .k6 A B M Q S T, .k6 A B M R S T, .k6 A B O Q R S
]
private def spD33 : List (OrigSpec) := [
  .k6 A B O R S T, .k6 A B Q R S T, .k6 A D E F M O, .k6 A D E F M Q, .k6 A D E F M R, .k6 A D E F M S, .k6 A D E F M T, .k6 A D E F O R,
  .k6 A D E F O S, .k6 A D E F O T, .k6 A D E F Q R, .k6 A D E F R S, .k6 A D E J K M, .k6 A D E J K O, .k6 A D E K Q T, .k6 A D E M O Q,
  .k6 A D E M O R, .k6 A D E M O S, .k6 A D E M Q R, .k6 A D E M Q S, .k6 A D E M Q T, .k6 A D E M R S, .k6 A D E M R T, .k6 A D E M S T,
  .k6 A D E O Q R, .k6 A D E O R S, .k6 A D E O S T, .k6 A D E Q S T, .k6 A D E R S T, .k6 A D F J M O, .k6 A D F M O Q, .k6 A D G J M S
]
private def spD34 : List (OrigSpec) := [
  .k6 A D G J O Q, .k6 A D G J O S, .k6 A D G J Q R, .k6 A D G J R S, .k6 A D J K M O, .k6 A D J K O R, .k6 A D J K O S, .k6 A D J M O R,
  .k6 A D J M O S, .k6 A D J M Q S, .k6 A D M O R S, .k6 A D M Q R S, .k6 A D M R S T, .k6 A E F G J M, .k6 A E F I J M, .k6 A E F M O S,
  .k6 A E F O S T, .k6 A E F Q S T, .k6 A E F R S T, .k6 A E G K O R, .k6 A E J K M O, .k6 A E J K M Q, .k6 A E J K M R, .k6 A E J K M S,
  .k6 A E J K M T, .k6 A E J K O Q, .k6 A E J K O R, .k6 A E J K O S, .k6 A E J K Q S, .k6 A E J K R S, .k6 A E J M O Q, .k6 A E J M O R
]
private def spD35 : List (OrigSpec) := [
  .k6 A E J M O S, .k6 A E J M O T, .k6 A E J M Q R, .k6 A E J M Q S, .k6 A E J M Q T, .k6 A E J M R S, .k6 A E J M R T, .k6 A E J M S T,
  .k6 A E J O Q T, .k6 A E J O R S, .k6 A E J O S T, .k6 A E K M O Q, .k6 A E K M O R, .k6 A E K M Q R, .k6 A E K M R S, .k6 A E K O Q R,
  .k6 A E K O R S, .k6 A E K Q R S, .k6 A E K R S T, .k6 A E M O Q R, .k6 A E M O Q S, .k6 A E M O Q T, .k6 A E M O R S, .k6 A E M O R T,
  .k6 A E M O S T, .k6 A E M Q R S, .k6 A E M R S T, .k6 A E O Q R S, .k6 A E O R S T, .k6 A E Q R S T, .k6 A F G J M O, .k6 A F G J M Q
]
private def spD36 : List (OrigSpec) := [
  .k6 A F G J M T, .k6 A F G J O Q, .k6 A F G J R S, .k6 A F G M Q S, .k6 A F I K M O, .k6 A F I K M S, .k6 A F J K M Q, .k6 A F M O R S,
  .k6 A F O Q R S, .k6 A G J M R S, .k6 A G J O Q T, .k6 A M O Q R S, .k6 A M O R S T, .k6 A M Q R S T, .k6 A O Q R S T, .k6 B D E F M Q,
  .k6 B D E F O Q, .k6 B D E F Q T, .k6 B D E F R T, .k6 B D E I K M, .k6 B D E I L O, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J K Q,
  .k6 B D E K M O, .k6 B D E K M Q, .k6 B D E K M T, .k6 B D E M O Q, .k6 B D E M O R, .k6 B D E M O S, .k6 B D E M O T, .k6 B D E M Q R
]
private def spD37 : List (OrigSpec) := [
  .k6 B D E M Q S, .k6 B D E M Q T, .k6 B D E M R S, .k6 B D E M R T, .k6 B D E M S T, .k6 B D E O Q R, .k6 B D E O R S, .k6 B D E O S T,
  .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D E R S T, .k6 B D F G J M, .k6 B D F G J O, .k6 B D F G J Q, .k6 B D F G K M, .k6 B D F I J M,
  .k6 B D F I K M, .k6 B D F J K M, .k6 B D F J O Q, .k6 B D F M O Q, .k6 B D F M O S, .k6 B D F M S T, .k6 B D G I J M, .k6 B D G I K M,
  .k6 B D G I L O, .k6 B D G J M O, .k6 B D G J M Q, .k6 B D G J M R, .k6 B D G J M S, .k6 B D G J M T, .k6 B D G J O Q, .k6 B D G J O R
]
private def spD38 : List (OrigSpec) := [
  .k6 B D G J O S, .k6 B D G J Q R, .k6 B D G J Q S, .k6 B D G K M O, .k6 B D G K M R, .k6 B D G K M S, .k6 B D G K O R, .k6 B D G M O Q,
  .k6 B D G M O R, .k6 B D G M O S, .k6 B D G M O T, .k6 B D G M Q R, .k6 B D G M Q S, .k6 B D G M R S, .k6 B D G O R S, .k6 B D G Q R S,
  .k6 B D J K M O, .k6 B D J K M Q, .k6 B D J K M R, .k6 B D J K M S, .k6 B D J K M T, .k6 B D J K O Q, .k6 B D J K O R, .k6 B D J K O S,
  .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J L O Q, .k6 B D J M O Q, .k6 B D J M O R, .k6 B D J M O S
]
private def spD39 : List (OrigSpec) := [
  .k6 B D J M O T, .k6 B D J M Q R, .k6 B D J M Q S, .k6 B D J M Q T, .k6 B D J M R S, .k6 B D J M S T, .k6 B D J O Q R, .k6 B D J O Q T,
  .k6 B D J O R S, .k6 B D J O R T, .k6 B D J Q S T, .k6 B D M Q R S, .k6 B D O R S T, .k6 B E F G J M, .k6 B E F O S T, .k6 B E G I K M,
  .k6 B E G K M O, .k6 B E G M O Q, .k6 B E G M Q S, .k6 B E J K M O, .k6 B E J K M Q, .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T,
  .k6 B E J K O Q, .k6 B E J K O R, .k6 B E J K O S, .k6 B E J K Q R, .k6 B E J K Q S, .k6 B E J K R S, .k6 B E J M O Q, .k6 B E J M O R
]
private def spD40 : List (OrigSpec) := [
  .k6 B E J M O S, .k6 B E J M O T, .k6 B E J M Q R, .k6 B E J M Q S, .k6 B E J M Q T, .k6 B E J M R S, .k6 B E J M R T, .k6 B E J M S T,
  .k6 B E J O Q R, .k6 B E J O Q T, .k6 B E J O R S, .k6 B E K M O Q, .k6 B E K M O R, .k6 B E K M Q R, .k6 B E K M R S, .k6 B E K O Q R,
  .k6 B E K O R S, .k6 B E M O Q R, .k6 B E M O Q S, .k6 B E M O Q T, .k6 B E M O R S, .k6 B E M O R T, .k6 B E M O S T, .k6 B E M Q R S,
  .k6 B E M Q S T, .k6 B E M R S T, .k6 B E O Q R S, .k6 B E O R S T, .k6 B E Q R S T, .k6 B F G M O R, .k6 B F I J M R, .k6 B F I J M S
]
private def spD41 : List (OrigSpec) := [
  .k6 B F I K M S, .k6 B F I L M Q, .k6 B F J K O Q, .k6 B F J K O S, .k6 B F J K Q R, .k6 B F J M O Q, .k6 B F M O Q R, .k6 B F M O Q S,
  .k6 B F M O Q T, .k6 B F M O R S, .k6 B F M O R T, .k6 B F M O S T, .k6 B F M Q R S, .k6 B F M R S T, .k6 B F O Q R S, .k6 B F O R S T,
  .k6 B F Q R S T, .k6 B M O Q R S, .k6 B M O Q S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E M Q R S, .k6 D E M Q R T, .k6 D F G J M O,
  .k6 D F G J M Q, .k6 D F G J M R, .k6 D F G J M S, .k6 D F G J O Q, .k6 D F G J O R, .k6 D F G J Q R, .k6 D F G K M O, .k6 D F G M O R
]
private def spD42 : List (OrigSpec) := [
  .k6 D F G M Q S, .k6 D F G O S T, .k6 D F I J M S, .k6 D F I J O R, .k6 D F I J Q R, .k6 D F I K M O, .k6 D F I L O Q, .k6 D F I L Q S,
  .k6 D F I L R S, .k6 D F M O Q T, .k6 D G I K M Q, .k6 D G I K Q R, .k6 D G I K Q S, .k6 D G I K S T, .k6 D G I L M Q, .k6 D G I L O Q,
  .k6 D G I M O Q, .k6 D G I M O R, .k6 D G I M R S, .k6 D G I Q R S, .k6 D I K M O Q, .k6 D J K M O R, .k6 D J K M O S, .k6 D J K M Q R,
  .k6 D J K M R S, .k6 D J K Q R S, .k6 D J K R S T, .k6 D J M O R S, .k6 D M O Q R S, .k6 D M O R S T, .k6 E F G J M O, .k6 E F G J M Q
]
private def spD43 : List (OrigSpec) := [
  .k6 E F G J O R, .k6 E F G J Q R, .k6 E F G J Q T, .k6 E F G K M O, .k6 E F G K M Q, .k6 E F G K M R, .k6 E F G K M S, .k6 E F G K O Q,
  .k6 E F G K O R, .k6 E F G K O S, .k6 E F G K Q R, .k6 E F G K Q S, .k6 E F G K R S, .k6 E F G M O Q, .k6 E F G M O R, .k6 E F G M O S,
  .k6 E F G M Q R, .k6 E F G M Q S, .k6 E F G M Q T, .k6 E F G M R S, .k6 E F I L O Q, .k6 E F I Q R S, .k6 E F J K M O, .k6 E F J K O Q,
  .k6 E F J K O R, .k6 E F J K O S, .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J L Q R, .k6 E F J M O Q, .k6 E F J M O R, .k6 E F J M O S
]
private def spD44 : List (OrigSpec) := [
  .k6 E F J M Q S, .k6 E F J O R S, .k6 E F M O Q R, .k6 E F M O Q S, .k6 E F M O Q T, .k6 E F M O R S, .k6 E F M O R T, .k6 E F M O S T,
  .k6 E F M Q R S, .k6 E F M Q S T, .k6 E F O Q R S, .k6 E F O R S T, .k6 E F Q R S T, .k6 E G I K M O, .k6 E G I K M Q, .k6 E G I K M R,
  .k6 E G I K M S, .k6 E G I K M T, .k6 E G I K O Q, .k6 E G I K O R, .k6 E G I K O S, .k6 E G I K Q R, .k6 E G I K Q S, .k6 E G I K R S,
  .k6 E G I L O Q, .k6 E G I L O R, .k6 E G I L R S, .k6 E G I M Q R, .k6 E G I M Q S, .k6 E G I M Q T, .k6 E G I O Q T, .k6 E G I Q R S
]
private def spD45 : List (OrigSpec) := [
  .k6 E G K M R S, .k6 E G K R S T, .k6 E G M O Q S, .k6 E G M O R S, .k6 E G M Q R S, .k6 E G M Q S T, .k6 E G O Q R S, .k6 E G O R S T,
  .k6 E I K M O S, .k6 E I M O Q T, .k6 E I M O R S, .k6 E I M Q R S, .k6 E I O Q R S, .k6 E I O R S T, .k6 E J K M O Q, .k6 E J K M O R,
  .k6 E J K M O S, .k6 E J K M O T, .k6 E J K M Q R, .k6 E J K M Q S, .k6 E J K M Q T, .k6 E J K M R S, .k6 E J K M R T, .k6 E J K M S T,
  .k6 E J K O Q R, .k6 E J K O Q S, .k6 E J K O Q T, .k6 E J K O R S, .k6 E J K O S T, .k6 E J K Q R S, .k6 E J K Q R T, .k6 E J K Q S T
]
private def spD46 : List (OrigSpec) := [
  .k6 E J K R S T, .k6 E J M O Q R, .k6 E J M O Q S, .k6 E J M O Q T, .k6 E J M O R S, .k6 E J M O R T, .k6 E J M O S T, .k6 E J M Q R S,
  .k6 E J M Q R T, .k6 E J M Q S T, .k6 E J M R S T, .k6 E J O Q R S, .k6 E J O Q S T, .k6 E J O R S T, .k6 E J Q R S T, .k6 E K M O Q R,
  .k6 E K M O Q S, .k6 E K M O Q T, .k6 E K M O R S, .k6 E K M O S T, .k6 E K M Q R S, .k6 E K M R S T, .k6 E K O Q R S, .k6 E K O Q S T,
  .k6 E K O R S T, .k6 E K Q R S T, .k6 E M O Q R S, .k6 E M O Q S T, .k6 E M O R S T, .k6 E M Q R S T, .k6 E O Q R S T, .k6 F G K L O R
]
private def spD47 : List (OrigSpec) := [
  .k6 F G K M Q S, .k6 F G M O Q S, .k6 F J M R S T, .k6 F M O Q R S, .k6 F M O Q S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 G I L O Q R,
  .k6 G I L O Q S, .k6 G I L O Q T, .k6 I L O Q R S, .k6 I L O Q R T, .k6 I M O R S T, .k6 J K O Q R S, .k6 J K O R S T, .k6 J M O R S T,
  .k6 J M Q R S T, .j44 A G B E D F, .j44 A J B D F G, .j44 A J B D F I, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B E F G, .j44 A J B E F I,
  .j44 A J D E F G, .j44 A J E F D G, .j35 A J B D F G, .j35 A J E B D F, .j35 A J E B D G, .j35 A J E B F G, .j35 A J E D F G, .j35 A K E B D G
]
private def spD48 : List (OrigSpec) := [
  .j35 A K E B D J, .j44 A M B D F G, .j44 A M B D G J, .j44 A M B E D J, .j44 A M D E G J, .j44 A M F J D G, .j44 A M F J I K, .j35 A M B D E F,
  .j35 A M B D E K, .j35 A M B D F J, .j35 A M B D G J, .j35 A M B D G K, .j35 A M B D J K, .j35 A M B E J K, .j35 A M B F G J, .j35 A M E B D F,
  .j35 A M E B D J, .j35 A M E B D K, .j35 A M E F G J, .j35 A M F D G J, .j44 A O B D G J, .j44 A O B E G J, .j35 A O B D E F, .j35 A O B D E M,
  .j35 A O B F G J, .j35 A O E B D F, .j35 A O E B D J, .j35 A O E B D K, .j35 A O E D G J, .j35 A O E F G J, .j35 A O F B E M, .j35 A O M B D E
]
private def spD49 : List (OrigSpec) := [
  .j35 A O M B D J, .j35 A O M B E F, .j35 A O M E J K, .j35 A Q B D E F, .j35 A Q B D E M, .j35 A Q E B D F, .j35 A Q E B D J, .j35 A Q E B D K,
  .j35 A Q E B F J, .j35 A Q E D G J, .j35 A Q E F G J, .j35 A Q M B D E, .j35 A Q M B D J, .j35 A Q M B E F, .j35 A Q M E F O, .j35 A Q M E J K,
  .j35 A Q M F G J, .j35 A Q O E K M, .j44 A R F J E F, .j44 B I F G D E, .j44 B I F G D F, .j44 B J E F D G, .j35 B J D D F G, .j35 B J E D E I,
  .j35 B J E D F G, .j35 B J E D F I, .j35 B J E D G I, .j35 B K E D G I, .j44 B L E J D F, .j44 B L E K D F, .j44 B L E K D G, .j44 B L F K D G
]
private def spD50 : List (OrigSpec) := [
  .j44 B L J K D G, .j44 B L J K F I, .j44 B M D G G J, .j44 B M D J F G, .j44 B M D J F I, .j44 B M D J F K, .j44 B M D K F I, .j44 B M F J D G,
  .j35 B M D D G J, .j35 B M E D F K, .j35 B M E D F L, .j35 B M E D G J, .j35 B M E D G K, .j35 B M E D G L, .j35 B M E D I J, .j35 B M E D I K,
  .j35 B M E D J K, .j35 B M E E J K, .j35 B M E F G J, .j35 B M E F G K, .j35 B M E F I J, .j35 B M E F I K, .j35 B M E F I L, .j35 B M F D G J,
  .j35 B M F D G K, .j35 B M F E J K, .j35 B M J E J K, .j44 B O D K F I, .j44 B O E J D I, .j44 B O E K F I, .j44 B O F J I L, .j35 B O E D E M
]
private def spD51 : List (OrigSpec) := [
  .j35 B O E D F J, .j35 B O E D F K, .j35 B O E D F L, .j35 B O E D G J, .j35 B O E D G K, .j35 B O E D G L, .j35 B O E D J K, .j35 B O E D K M,
  .j35 B O E E J K, .j35 B O E F G J, .j35 B O E F I K, .j35 B O E J K M, .j35 B O F D G J, .j35 B O F D J K, .j35 B O M D E F, .j35 B O M D F I,
  .j35 B O M D G J, .j35 B O M D G K, .j35 B O M D G L, .j35 B O M D I K, .j35 B O M D J K, .j35 B O M E G I, .j35 B O M E G K, .j35 B O M E J K,
  .j35 B O M F G J, .j44 B Q M O F L, .j35 B Q E D G J, .j35 B Q E D I K, .j35 B Q E D I O, .j35 B Q E D J K, .j35 B Q E D K M, .j35 B Q E D K O
]
private def spD52 : List (OrigSpec) := [
  .j35 B Q E D M O, .j35 B Q E F I K, .j35 B Q E F M O, .j35 B Q E J M O, .j35 B Q M D E O, .j35 B Q M D G J, .j35 B Q M D J K, .j35 B Q M D J O,
  .j35 B Q M E J K, .j35 B Q O D E L, .j35 B Q O D E M, .j35 B Q O D G J, .j35 B Q O D J K, .j35 B Q O E J K, .j35 B R E D G J, .j35 B R E D I K,
  .j35 B R E D J K, .j35 B R E D K M, .j35 B R E D K O, .j35 B R E D M O, .j35 B R E F I K, .j35 B R M D E K, .j35 B R M D J O, .j35 B R M E J K,
  .j35 B R M E J Q, .j35 B R O D J K, .j35 B R O E J K, .j35 B R O F M Q, .j35 B R Q D G J, .j35 B R Q D J K, .j35 B R Q E J K, .j35 B R Q E M O
]
private def spD53 : List (OrigSpec) := [
  .j35 B R Q F M O, .j44 D J E F F G, .j44 D L E G F I, .j44 D L E J F G, .j44 D L E J F I, .j44 D L E K F G, .j44 D L E K F I, .j44 D L E K G I,
  .j44 D L G K F I, .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K G I, .j44 D M E F G J, .j44 D M E F G K, .j44 D M E F J K, .j44 D M F J G K,
  .j44 D M F J I K, .j44 D M F J I L, .j44 D M J K F I, .j44 D M J K F L, .j44 D M J K G I, .j44 D M J K G L, .j44 D M J K I L, .j35 D M E F G J,
  .j35 D M E F G K, .j35 D M E F G L, .j35 D M E F I J, .j35 D M E F I K, .j35 D M E F I L, .j35 D M E F J K, .j35 D M E G I J, .j35 D M E G I K
]
private def spD54 : List (OrigSpec) := [
  .j35 D M E G I L, .j35 D M F G I L, .j35 D M J F G K, .j35 D M J G I K, .j44 D O E F J K, .j44 D O E G J K, .j44 D O E I F L, .j44 D O E J F I,
  .j44 D O E J F L, .j44 D O E J G I, .j44 D O E J G L, .j44 D O E J I L, .j44 D O E K F G, .j44 D O E K F I, .j44 D O E K F L, .j44 D O E K G I,
  .j44 D O E K G L, .j44 D O E M F G, .j44 D O E M F K, .j44 D O E M F L, .j44 D O E M G I, .j44 D O E M G J, .j44 D O E M G K, .j44 D O E M I J,
  .j44 D O E M I L, .j44 D O E M J K, .j44 D O F M G J, .j44 D O F M G K, .j44 D O F M I L, .j44 D O G I F L, .j44 D O G K F L, .j44 D O G K I L
]
private def spD55 : List (OrigSpec) := [
  .j44 D O G M I L, .j44 D O I K F L, .j44 D O J K F I, .j44 D O J K F L, .j44 D O J K G I, .j44 D O J K G L, .j44 D O J K I L, .j44 D O J M F L,
  .j44 D O J M G I, .j44 D O J M I L, .j44 D O K M F L, .j44 D O K M G I, .j35 D O E F G J, .j35 D O E F G K, .j35 D O E F I J, .j35 D O E F I K,
  .j35 D O E G I K, .j35 D O E G I L, .j35 D O E G I M, .j35 D O E G K M, .j35 D O E J K M, .j35 D O J G I M, .j35 D O M F G J, .j35 D O M F G K,
  .j35 D O M F G L, .j35 D O M F J K, .j35 D O M G I K, .j35 D O M G I L, .j44 D Q E J F L, .j44 D Q E J G L, .j44 D Q E K G I, .j44 D Q E K G L
]
private def spD56 : List (OrigSpec) := [
  .j44 D Q E K G O, .j44 D Q E M G I, .j44 D Q E M G J, .j44 D Q E M G K, .j44 D Q E M G L, .j44 D Q E M G O, .j44 D Q E M J K, .j44 D Q E M J L,
  .j44 D Q E O F L, .j44 D Q E O G I, .j44 D Q E O G K, .j44 D Q E O G L, .j44 D Q E O J K, .j44 D Q F M J K, .j44 D Q F O G K, .j44 D Q F O J K,
  .j44 D Q G I F L, .j44 D Q I K F L, .j44 D Q I K F M, .j44 D Q I K F O, .j44 D Q J K F L, .j44 D Q J K G L, .j44 D Q J M F L, .j44 D Q J M G I,
  .j44 D Q J M G K, .j44 D Q J M G L, .j44 D Q J O F L, .j44 D Q J O G I, .j44 D Q J O G K, .j44 D Q J O G L, .j44 D Q K M F L, .j44 D Q K O F L
]
private def spD57 : List (OrigSpec) := [
  .j44 D Q M O F L, .j44 D Q M O G I, .j44 D Q M O G L, .j44 D Q M O J K, .j35 D Q E F G J, .j35 D Q E F I J, .j35 D Q E F I K, .j35 D Q E F J M,
  .j35 D Q E F K M, .j35 D Q E F L M, .j35 D Q E G I K, .j35 D Q E G I M, .j35 D Q E G I O, .j35 D Q E G K M, .j35 D Q E G K O, .j35 D Q E G M O,
  .j35 D Q E I L O, .j35 D Q E J K M, .j35 D Q E J K O, .j35 D Q E J M O, .j35 D Q E K M O, .j35 D Q M F G J, .j35 D Q M F I J, .j35 D Q M F I K,
  .j35 D Q M G I K, .j35 D Q M G L O, .j35 D Q O F G J, .j35 D Q O F I K, .j35 D Q O F I L, .j44 D R E K G I, .j44 D R E M G I, .j44 D R E M G L
]
private def spD58 : List (OrigSpec) := [
  .j44 D R E M J K, .j44 D R E O G I, .j44 D R E O G K, .j44 D R E O G L, .j44 D R E Q G I, .j44 D R E Q G K, .j44 D R E Q G L, .j44 D R E Q J K,
  .j44 D R F O J K, .j44 D R F Q J K, .j44 D R I K F O, .j44 D R I K F Q, .j44 D R I O F L, .j44 D R J K F L, .j44 D R J K F Q, .j44 D R J K G I,
  .j44 D R J K G L, .j44 D R J M F L, .j44 D R J M G I, .j44 D R J M G L, .j44 D R J O F L, .j44 D R J O G I, .j44 D R J O G K, .j44 D R J O G L,
  .j44 D R J Q G I, .j44 D R J Q G K, .j44 D R K M F L, .j44 D R K M F Q, .j44 D R K O F L, .j44 D R K O G L, .j44 D R M O F L, .j35 D R E F I K
]
private def spD59 : List (OrigSpec) := [
  .j35 D R E G I K, .j35 D R E G I M, .j35 D R E G I O, .j35 D R E G I Q, .j35 D R E G K O, .j35 D R E G M O, .j35 D R E J K M, .j35 D R E J K O,
  .j35 D R E J K Q, .j35 D R E J M O, .j35 D R E J M Q, .j35 D R E K M Q, .j35 D R E K O Q, .j35 D R M G I K, .j35 D R M G I Q, .j35 D R O F G J,
  .j35 D R O J K Q, .j44 D S J M G Q, .j35 D S E G I M, .j35 D S E G I O, .j35 D S E G I Q, .j35 D S E G I R, .j35 D S E G K O, .j35 D S E G K Q,
  .j35 D S E J K M, .j35 D S E J K O, .j35 D S E J K Q, .j35 D S E J K R, .j35 D S E J M O, .j35 D S E K M R, .j35 D S E K O R, .j35 D S O J M R
]
private def spD60 : List (OrigSpec) := [
  .j44 E M F J G K, .j44 E M F J J K, .j44 E O F G J K, .j44 E O F J G K, .j44 E O F J J K, .j44 E O F M G J, .j44 E O F M G K, .j44 E O F M J K,
  .j35 E O F F G J, .j35 E O F J K M, .j35 E O G J K M, .j35 E O J J K M, .j35 E O K G I L, .j35 E O M F G J, .j35 E O M F G K, .j35 E O M F G L,
  .j35 E O M F I L, .j35 E O M F J K, .j35 E O M G I K, .j35 E O M G I L, .j35 E O M J K M, .j44 E Q F J G K, .j44 E Q F K G L, .j44 E Q F M G K,
  .j44 E Q F M J K, .j44 E Q F O G K, .j44 E Q F O G L, .j44 E Q F O J K, .j44 E Q K O J K, .j44 E Q M O F L, .j44 E Q M O G I, .j44 E Q M O G J
]
private def spD61 : List (OrigSpec) := [
  .j44 E Q M O G L, .j44 E Q M O I L, .j44 E Q M O J K, .j44 E Q M O J L, .j44 E Q M O J O, .j44 E Q M O K L, .j35 E Q F G M O, .j35 E Q F J K M,
  .j35 E Q F J K O, .j35 E Q F J M O, .j35 E Q J K M O, .j35 E Q K G I O, .j35 E Q M F G J, .j35 E Q M F G L, .j35 E Q M F J K, .j35 E Q M F L O,
  .j35 E Q M G I J, .j35 E Q M G I K, .j35 E Q M G I L, .j35 E Q M G I O, .j35 E Q M G K O, .j35 E Q M J K M, .j35 E Q M J K O, .j35 E Q O F G J,
  .j35 E Q O F G K, .j35 E Q O F I L, .j35 E Q O F J K, .j35 E Q O G I K, .j35 E Q O G I L, .j35 E Q O J K M, .j35 E Q O J M O, .j44 E R F M G L
]
private def spD62 : List (OrigSpec) := [
  .j44 E R F M M O, .j44 E R F O G K, .j44 E R F O G L, .j44 E R F O J K, .j44 E R F Q J K, .j44 E R K O O Q, .j44 E R M O G I, .j44 E R M O G K,
  .j44 E R M O G L, .j44 E R M O I K, .j44 E R M O J K, .j44 E R M O J M, .j44 E R M O J Q, .j44 E R M O K Q, .j44 E R M O O Q, .j44 E R M Q F L,
  .j44 E R M Q G I, .j44 E R M Q J K, .j44 E R M Q K M, .j44 E R M Q K O, .j35 E R F J K O, .j35 E R F J M O, .j35 E R K G I O, .j35 E R M F G L,
  .j35 E R M F I J, .j35 E R M G I K, .j35 E R M G I L, .j35 E R M G I O, .j35 E R M G I Q, .j35 E R M G K O, .j35 E R M I O Q, .j35 E R M J K M
]
private def spD63 : List (OrigSpec) := [
  .j35 E R M J K O, .j35 E R M J K Q, .j35 E R M J L Q, .j35 E R M J M Q, .j35 E R M J O Q, .j35 E R M K L Q, .j35 E R M K O Q, .j35 E R O F G J,
  .j35 E R O F G L, .j35 E R O F J K, .j35 E R O F M Q, .j35 E R O G I K, .j35 E R O G I L, .j35 E R O I M Q, .j35 E R O J K M, .j35 E R O J K Q,
  .j35 E R O J M Q, .j35 E R O K L Q, .j35 E R O K M Q, .j35 E R Q F G K, .j35 E R Q F J K, .j35 E R Q G I K, .j35 E R Q J K M, .j35 E R Q J K O,
  .j35 E R Q J M O, .j35 E R Q K M O, .j35 E R Q K M Q, .j44 E S M R K M, .j35 E S F J K O, .j35 E S F J M O, .j35 E S F J M Q, .j35 E S F O Q R
]
private def spD64 : List (OrigSpec) := [
  .j35 E S M F K M, .j35 E S M G I K, .j35 E S M G K M, .j35 E S M G K O, .j35 E S M I O R, .j35 E S M J K M, .j35 E S M J K O, .j35 E S M J K Q,
  .j35 E S M J K R, .j35 E S M J M R, .j35 E S M J O Q, .j35 E S M J O R, .j35 E S M J Q R, .j35 E S M K M R, .j35 E S M K O R, .j35 E S M K Q R,
  .j35 E S M O Q R, .j35 E S O J K M, .j35 E S O J K Q, .j35 E S O J K R, .j35 E S O J L R, .j35 E S O J M Q, .j35 E S O J M R, .j35 E S O J Q R,
  .j35 E S O K L Q, .j35 E S O K L R, .j35 E S O K M R, .j35 E S O K Q R, .j35 E S O M Q R, .j35 E S Q G K M, .j35 E S Q I O R, .j35 E S Q J K M
]
private def spD65 : List (OrigSpec) := [
  .j35 E S Q J K O, .j35 E S Q J K Q, .j35 E S Q J K R, .j35 E S Q J M O, .j35 E S Q J M R, .j35 E S Q J O R, .j35 E S Q K M R, .j35 E S Q K O R,
  .j35 E S Q M O R, .j35 E S R G K O, .j35 E S R J K M, .j35 E S R J K O, .j35 E S R J K Q, .j35 E S R J M O, .j35 E S R J M Q, .j35 E S R J O Q,
  .j35 E S R K M O, .j35 E S R K M Q, .j35 E S R K O Q, .j35 E S R M O Q, .j44 E T M O K M, .j44 E T R S K M, .j35 E T M J K M, .j35 E T M J K O,
  .j35 E T M J K Q, .j35 E T M J K R, .j35 E T M J K S, .j35 E T M J O Q, .j35 E T M J O R, .j35 E T M J O S, .j35 E T M K Q R, .j35 E T M O R S
]
private def spD66 : List (OrigSpec) := [
  .j35 E T M Q R S, .j35 E T O J K M, .j35 E T O J M R, .j35 E T O J M S, .j35 E T O M R S, .j35 E T Q I R S, .j35 E T Q J K M, .j35 E T Q J M O,
  .j35 E T Q K R S, .j35 E T Q M R S, .j35 E T Q O R S, .j35 E T R I O S, .j35 E T R I Q S, .j35 E T R J K M, .j35 E T R J M O, .j35 E T R M Q S,
  .j35 E T R M R S, .j35 E T R O Q S, .j35 E T R O R S, .j35 E T R Q R S, .j35 E T S I O R, .j35 E T S I Q R, .j35 E T S J K M, .j35 E T S J M O,
  .j35 E T S K O Q, .j35 E T S K O R, .j35 E T S M Q R, .j35 E T S O Q R, .j44 F M G K I L, .j44 F O G I I L, .j44 F O G I J K, .j44 F O G M I L
]
private def spD67 : List (OrigSpec) := [
  .j35 F O M J K M, .j44 F Q J K G L, .j44 F Q J M G K, .j44 F Q J M G L, .j44 F Q J O G L, .j44 F Q J O K M, .j44 F Q M O G K, .j44 F Q M O I L,
  .j44 F Q M O J K, .j35 F Q M J K O, .j35 F Q O G M O, .j35 F Q O J K M, .j44 F R G I L Q, .j44 F R J O G K, .j44 F R J O G L, .j44 F R J Q G K,
  .j44 F R L O I L, .j44 F R M O J K, .j44 F R M Q J K, .j44 F R O Q G K, .j44 F R O Q J K, .j35 F R M G K O, .j35 F R M G K Q, .j35 F R M J O Q,
  .j35 F R O G M O, .j35 F R O J K M, .j35 F R O J K Q, .j35 F R Q J M O, .j35 F S M G K O, .j35 F S M G K R, .j35 F S M J K O, .j35 F S M J O Q
]
private def spD68 : List (OrigSpec) := [
  .j35 F S M J O R, .j35 F S M O Q R, .j35 F S O J K M, .j35 F S O J M Q, .j35 F S O J Q R, .j35 F S O K L R, .j35 F S O K Q R, .j35 F S O M Q R,
  .j35 F S Q J M O, .j35 F S Q J M R, .j35 F S R G M O, .j35 F S R J M O, .j35 F S R J O Q, .j35 F T M J O Q, .j35 F T M J O R, .j35 F T M J O S,
  .j35 F T M O R S, .j35 F T M Q R S, .j35 F T O J M R, .j35 F T O J M S, .j35 F T O M R S, .j35 F T Q J M O, .j35 F T Q O R S, .j35 F T R G M O,
  .j35 F T R J M O, .j35 F T R O Q S, .j35 F T S J M O, .j35 F T S M Q R, .j35 F T S O Q R, .j44 G M J K I L, .j44 G O J K I L, .j44 G O J M I K
]
private def spD69 : List (OrigSpec) := [
  .j44 G O J M I L, .j44 G O K M I L, .j44 G O L M I L, .j35 G O J I K M, .j44 G Q J K I L, .j44 G Q J K I M, .j44 G Q J K K L, .j44 G Q J K K M,
  .j44 G Q J K L M, .j44 G Q J K M O, .j44 G Q J M I K, .j44 G Q J M I L, .j44 G Q J M I O, .j44 G Q J M K O, .j44 G Q J M L O, .j44 G Q J O I K,
  .j44 G Q J O I L, .j44 G Q J O K L, .j44 G Q J O K M, .j44 G Q K M I K, .j44 G Q K O I L, .j44 G Q M O I K, .j44 G Q M O I L, .j35 G Q J I K O,
  .j35 G Q J I L M, .j35 G Q J I L O, .j35 G Q M I K O, .j35 G Q M I L O, .j35 G Q O I K M, .j44 G R J K I L, .j44 G R J K I Q, .j44 G R J K L M
]
private def spD70 : List (OrigSpec) := [
  .j44 G R J K M O, .j44 G R J M I K, .j44 G R J M I L, .j44 G R J M I O, .j44 G R J M I Q, .j44 G R J M K O, .j44 G R J M L Q, .j44 G R J O I K,
  .j44 G R J O I L, .j44 G R J O I Q, .j44 G R J O L Q, .j44 G R J Q I K, .j44 G R J Q I L, .j44 G R J Q K O, .j44 G R J Q M O, .j44 G R K M I L,
  .j44 G R K M I Q, .j44 G R K M L Q, .j44 G R K O I L, .j44 G R K O I Q, .j44 G R K O L Q, .j44 G R K Q I K, .j44 G R K Q I L, .j44 G R M O I L,
  .j44 G R M Q I K, .j44 G R M Q I L, .j35 G R J I K M, .j35 G R J I K O, .j35 G R M I L O, .j35 G R M I L Q, .j35 G R M K L Q, .j35 G R O I K M
]
private def spD71 : List (OrigSpec) := [
  .j35 G R O I K Q, .j35 G R O I L Q, .j35 G R Q I L O, .j44 G S J M L R, .j44 G S J M O R, .j44 G S J O I L, .j44 G S J O L R, .j44 G S J Q I L,
  .j44 G S J R I L, .j44 G S K M L R, .j44 G S K O I L, .j44 G S K O L R, .j44 G S K Q L R, .j35 G S O I L R, .j44 I O J K K M, .j44 I Q J K L O,
  .j44 I Q J K M O, .j44 I Q J L L O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I Q K O L O, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K M O,
  .j44 I R J K O Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R J O M Q, .j44 I R J Q L O, .j44 I R J Q M O
]
private def spD72 : List (OrigSpec) := [
  .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M O Q, .j44 I R K O L Q, .j44 I R K O M Q, .j44 I R K Q L O, .j44 I R K Q M O, .j44 I R M Q L O,
  .j35 I R L L O Q, .j35 I R O K M Q, .j35 I R O L O Q, .j44 I S J K L R, .j44 I S J K O R, .j44 I S J L L Q, .j44 I S J M L R, .j44 I S J M O R,
  .j44 I S J Q O R, .j44 I S K M L O, .j44 I S K M L Q, .j44 I S K M L R, .j44 I S K M O Q, .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K O L Q,
  .j44 I S K O L R, .j44 I S K O M R, .j44 I S K O Q R, .j44 I S K Q L R, .j44 I S K Q M R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S K R L Q
]
private def spD73 : List (OrigSpec) := [
  .j44 I S K R M O, .j44 I S K R M Q, .j44 I S K R O Q, .j44 I S M Q L R, .j44 I S O Q L R, .j44 I S O Q M O, .j44 I S O R L Q, .j44 I S Q R L R,
  .j44 I T J O R S, .j44 I T K M Q R, .j44 I T K M Q S, .j44 I T K M R S, .j44 I T K O R S, .j44 I T K Q R S, .j44 I T K R Q S, .j44 I T K R R S,
  .j44 I T K S Q R, .j44 I T M O R S, .j44 I T M Q R S, .j44 I T M R Q S, .j44 I T M S Q R, .j44 I T Q R O S, .j44 I T Q S O R, .j44 I T R S O Q,
  .j44 J R M O K Q, .j44 J S M O Q R, .j44 J S M Q K R, .j44 J S M Q L R, .j44 J S M Q O R, .j44 J S M R K M, .j44 J S M R K O, .j44 J S M R L O
]
private def spD74 : List (OrigSpec) := [
  .j44 J S M R O Q, .j44 J S Q R M O, .j44 J T M O R S, .j44 J T M Q R S, .j44 J T M R Q S, .j44 J T M S K R, .j44 J T M S O Q, .j44 J T M S O R,
  .j44 J T M S Q R, .j44 J T Q R O S, .j44 J T Q S O R, .j44 J T R S M O, .j44 J T R S O Q, .j44 K R M O L Q, .j44 K R M Q L O, .j44 K R M Q L Q,
  .j44 K R M Q O Q, .j35 K R M L M Q, .j35 K R M L O Q, .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M O O R, .j44 K S M O Q R, .j44 K S M Q L R,
  .j44 K S M Q O R, .j44 K S M R L O, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S M R O R, .j44 K S O Q L R, .j44 K S O Q Q R, .j44 K S O R L Q
]
private def spD75 : List (OrigSpec) := [
  .j44 K S Q R L O, .j44 K S Q R L R, .j44 K S Q R M O, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j44 K T M O L Q, .j44 K T M O L S,
  .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q L S, .j44 K T M Q R S, .j44 K T M R L S, .j44 K T M R O S, .j44 K T M R Q S,
  .j44 K T M S L O, .j44 K T M S L Q, .j44 K T M S L R, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q R S, .j44 K T O R Q S,
  .j44 K T O R R S, .j44 K T O S Q R, .j44 K T Q R L S, .j44 K T Q R O S, .j44 K T Q R R S, .j44 K T Q S L R, .j44 K T Q S O R, .j44 K T R S M O
]
private def spD76 : List (OrigSpec) := [
  .j44 K T R S O Q, .j35 K T M L R S, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S, .j35 K T Q L R S, .j44 L R M O O Q, .j44 L R M Q O Q,
  .j44 L S M O Q R, .j44 L S Q R O Q, .j44 L T M O R S, .j44 L T O Q R S, .j44 M T Q R O S, .j44 M T Q S O R, .j44 M T R S O Q, .j35 M T O Q R S,
  .j35 M T Q O R S, .j35 M T R O Q S, .j35 M T R O R S, .j35 M T S O Q R, .j35 M T S O R S, .j44 O T Q R R S, .j44 O T Q S R S, .j35 O T Q Q R S
]

private def origSpecsD : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spD0) (.leaf spD1)) (.node (.leaf spD2) (.leaf spD3))) (.node (.node (.leaf spD4) (.leaf spD5)) (.node (.leaf spD6) (.node (.leaf spD7) (.leaf spD8))))) (.node (.node (.node (.leaf spD9) (.leaf spD10)) (.node (.leaf spD11) (.node (.leaf spD12) (.leaf spD13)))) (.node (.node (.leaf spD14) (.leaf spD15)) (.node (.leaf spD16) (.node (.leaf spD17) (.leaf spD18)))))) (.node (.node (.node (.node (.leaf spD19) (.leaf spD20)) (.node (.leaf spD21) (.leaf spD22))) (.node (.node (.leaf spD23) (.leaf spD24)) (.node (.leaf spD25) (.node (.leaf spD26) (.leaf spD27))))) (.node (.node (.node (.leaf spD28) (.leaf spD29)) (.node (.leaf spD30) (.node (.leaf spD31) (.leaf spD32)))) (.node (.node (.leaf spD33) (.leaf spD34)) (.node (.leaf spD35) (.node (.leaf spD36) (.leaf spD37))))))) (.node (.node (.node (.node (.node (.leaf spD38) (.leaf spD39)) (.node (.leaf spD40) (.leaf spD41))) (.node (.node (.leaf spD42) (.leaf spD43)) (.node (.leaf spD44) (.node (.leaf spD45) (.leaf spD46))))) (.node (.node (.node (.leaf spD47) (.leaf spD48)) (.node (.leaf spD49) (.node (.leaf spD50) (.leaf spD51)))) (.node (.node (.leaf spD52) (.leaf spD53)) (.node (.leaf spD54) (.node (.leaf spD55) (.leaf spD56)))))) (.node (.node (.node (.node (.leaf spD57) (.leaf spD58)) (.node (.leaf spD59) (.node (.leaf spD60) (.leaf spD61)))) (.node (.node (.leaf spD62) (.leaf spD63)) (.node (.leaf spD64) (.node (.leaf spD65) (.leaf spD66))))) (.node (.node (.node (.leaf spD67) (.leaf spD68)) (.node (.leaf spD69) (.node (.leaf spD70) (.leaf spD71)))) (.node (.node (.leaf spD72) (.leaf spD73)) (.node (.leaf spD74) (.node (.leaf spD75) (.leaf spD76)))))))

private def rsD0 : List (List Lit × List Cid) := [
  ([R1,I7,D3,A9,F2,N I M O,K8],[a0,a3,a1,a5,a2,a6,b G G,b I E,j D B,b2,m6,b G R,d K T,c O R,c S O,d K B,f Q I,j K T,f R L,e4,e I G,f A F,g R I,g R K,g I L,i2,c D L,j4]), ([D8,I7,F2,A9,Q1],[a4,a0,a3,a7,b4,m3,b6,f S K,c0,f L S,x1,j K T,d K T]),
  ([I7,D3,A9,F2,N I M O,K8],[a4,a0,a3,a1,a5,a2,a6,d L S,j M G,b2,b0,a Q R,m6,f E T,f S K,f T B,j M I,e M A,a J K,a J I,e3,e4,f4,h L F,f R L,d G M,g J R,h L M,e7,f7,d Q O]), ([A2,F3,Q7,F2,J7,R5,J4,L4],[a0,a3,a1,a5,d4,b2,b0,d Q O,d1,d S J,f7,c I D,h L M,g S E,d G M,v8,i F K]),
  ([P J O Q,F3,X5,L4,Q7,R5,J4,A5,V4,O7,A6,D4,E9],[a0,a3,a1,a2,e T F,d4,v1,g2,b0,f4,a M R,d1,e L J,e J G,f B I,i R G,y6,d B F,o3,g O J,o0,z2,g6,h L O,c F G,x5,a D K,d T T,c5,i L M]), ([F3,L4,Q7,F2,X5,V4,O7,A6,D4],[a4,a0,a3,a1,a5,a2,a6,c R R,c O F,g2,b2,b0,f4,t4,f Q J,z4,a J K,a J O,d I F,j1,c E I,a J I,j M K,e7,o6,j M L,d G M,g J R,h L M,e D G,f7,g B F]),
  ([N F M O,V4,A0,Q7,F2,A4,O7,A6,D4],[a4,a0,a3,a1,a5,a2,a8,d E Q,c O F,b2,b0,m0,f4,t4,f Q J,h L F,b3,a Q J,f R M,a J O,d K T,f R A,j M M,a J I,i M Q,e K D,e M K,f D A,f S L,i3,w7,c M A,v2,e7,g B Q]), ([V4,D4,A0,F2,A4,O7,A6,Q7],[a0,a3,a7,a1,a5,a2,a6,a8,j M O,m3,b2,m0,v4,b3,f T D,f E G,f G I,f L B,a Q M,f R A,g Q S,a O T,d G G,f7,g I F,d2,e7]),
  ([D8,P I K O,A4,A0,B3,Q7,Q1],[a4,a0,a3,a1,a5,a2,a8,b4,c R L,j3,b2,b0,b3,b6,a Q B,f R A,c0,a Q E,x1,i M Q,f L B,e K D,e M K,f D A,f S L,i3,x2,w7,c M A,v2,e7,g B Q]), ([A6,Q1,F2,A4,Q7,A0,S9],[a4,a0,a7,a1,a5,a2,i8,m3,b2,t4,f Q J,a J K,d K T,j I M,j M R,e3,j M Q]),
  ([Q1,Q7,A0,F2,A4,S9],[a4,a0,a3,a1,a2,a6,j M S,b4,v1,q0,e4,i T O,b6,j L A,d F L,c0,e I G,f L S,a D R,c F I]), ([Q7,A4,F2,A0,A9,Q0],[a4,a0,a3,a7,a1,a5,a2,a6,a8,m3,b2,b0,a Q R,c A E,f R S,a R A,c A K,d F L,f O I,m6,f Q F,a J K,j M J,j M T,b I E,j D D,d K T,n9,f Q J,q0,e4,f S G,j L A,j6,e3,d8,e I G,e M J,e8,f M O,g A O,d B O,c E K,g R M]),
  ([K9,V8,A1,A0,R1,D8,K1,P B F G,A4,Q0],[a0,a3,a1,a5,a2,a6,a8,h7,b S B,f S G,j L A,b0,b R T,a S J,a S K,h L L,e M J,f Q R,i F B,d F L,d K J,d8,c A K,b L L,b M A,e I G,j L R,f Q F,u3,g A O,f Q B,j D D,e K R,c E K,d K L,n9,g R M,v3,d B O,i O L]), ([D3,A6,A1,A0,R1,A4],[a7,a2,h7,m3,f O O,b I I,d K J,d K T,j L R,n7,f Q B,f S M,d K L]),
  ([A5,E6,V0,A6,F8,F5,K1],[a0,a1,h5,b0,g Q A,w4,e S D]), ([B6,A2,A0,E5,E2,B3,X5,O4,P J O Q,E3,E6],[a4,a3,a5,a2,a8,c I K,c Q F,g O T,a Q R,d T D,a S O,d B L,h I D,a R E,b K B,c T A,h E L,i G D,d R M])
]
private def rsD1 : List (List Lit × List Cid) := [
  ([G9,D8,A0,A1,R1,A4,Q0],[a4,a0,a3,a7,a1,a5,a2,a8,h7,c R L,j6,c4,c J A,d8,b2,b0,a Q R,b3,m3,e8,j O B,b R M,q0,j8,f4,j O D,a Q T,f R M,b L A,b L G,b L K,u0,f O M,e I O,f A O,f R B,h Q O,b O D,f R F,b Q L,a S O,n9,g A O,g0,d D R,a R E,c E K,j O E,d R F,j4,i2,j O F,h E T,d R M,i G D,i G J,c T A,h F S]), ([D4,R1,A0,A1,A4],[a7,a1,a6,v4,e4,i M M,j O D]),
  ([P D E G],[a0,a1,a5,a2,a8,b2,m0,a J K,a J L,m6,e M G,d F L]), ([A1,F0,E9,U8,A0,S5],[a1,f D L,f S I,g K M,j8]),
  ([D5,B7,U8,D1,E1,Y5,E9,F0],[a7,e S G,g K M,j I T,e B O,u2,j K K]), ([F0,B1,E7,K1,A5,I2,A0,F8,E1,Y5,S5],[a4,a0,a7,a1,a2,a6,a8,b0,a S K,f B L,i A I,w4,a G K,j O K,q7,j O L,i T Q,o7,f R Q,d O L,i E T,e B R,g L R,i Q R,j A E,o8,d E K,g A S,h D R,g M A]),
  ([A0,A5,O6,E6],[a4,a0,a3,a7,a1,a2,a6,a8,d5,z0,b5,d J F,d J G,d J K,d J L,d J M,d I T,b2,b0,v4,e4,t2,a S K,a S M,f S D,j6,c4,e3,d8,l3,c S B,f S G,a R J,c T Q,f3,f B L,i A I,a G K,q7,g0,h5,c D G,j O M,g Q A,g Q D,g Q E,g T A,y0,d D S,d E B,c D K,c D L,f R Q,f S A,i E R,i Q Q,d E J,e B R,f Q R,a I E,j D O,n3,g L Q,i R K,f R O,d F B,j I R,h D A,f M D]), ([B0,B6,E6,A5,F8],[a0,a3,a7,a1,a2,a6,a8,c Q D,b0,f Q G,a S K,f R Q,e4,f B Q,y0,d8,a G K,g Q A,g0,h5]),
  ([B6,B2,E6,A5,F8],[a4,a0,a3,a7,a1,a2,a6,a8,d5,c Q D,c Q E,j O Q,z0,b0,v4,m3,d Q M,t2,g Q E,i M M,f B K,f S B,c S B,c D L,j6,c4,e3,d8,a G K,c T Q,q7,g0,h5,c D G,g Q A,b D J,d D R,d D T,d E A,f R T,i A I,j K Q,i O G,d E G,u6,e B M,f M F,f Q M,h G J,j B D,i7]), ([N B E Q,E7,K1,A5,B2,S4,E1,F9,F2,F0],[a4,a0,a3,a7,a1,a2,a6,a8,d Q M,a M F,m3,b0,b3,f S B,f I B,f R R,w4,b G F,g K M,d K A,i O I,i T Q,i T R,b T F,d Q F,q4,l5,f R I,i O D,f R T,j E A,d A F,d E O,g A S,h I O,g K R]),
  ([F2,F0,K9,E1,P E K R,K1,A5,B2,S4,F9,A8],[a0,a7,a1,a2,a8,d Q M,m3,b0,a S K,f B K,w4,a G K,q7,g0,h5,j O S,e B M,i1,i A I,j8,f3,d O Q,e S I,i E F,j K O,e B Q]), ([A5,O6,E6],[a4,a0,a3,a7,a1,a6,a8,j O O,b5,d J F,d J G,d J K,d J L,b0,e4,a S K,a S O,j O R,c4,d8,l3,c S J,w4,j O T,f R Q,f S E,d O M,n2,j K R,j A E,e S J]),
  ([B2,N D E S,F0,I2,Q7,F8,B7],[a4,j K R,n2,h K K,j A E]), ([B0,F0,O6,A2,G9,I5,E1],[a4,a0,a3,a7,a1,a5,a2,a8,d J K,d J L,i T O,j6,c J A,l3,a L M,b0,a S K,f R Q,c S B,e8,e J Q,f S E,b S M,d G F,d O L,d O M,t6,g A Q,g A R,f S F,i E T,i I G,g A M,i2,d Q A,d R O,d R R,c E D,h I R,j Q B,f S G,f3,h J I,g G A,g G B,o8,d B J,i Q R,f G S,f I J,c S L,j D S]),
  ([B7,A0,A2,I0,E1,F0,E2,Y7,F2],[a4,a3,a7,a5,a2,a6,a8,d M A,o7,d Q J,a M F,a Q R,a S K,h E L,i T Q,f I B,a R B,c S R,c S B,h E J,d L G,h J G,d R O,d R Q,i E R,i G K,u2]), ([A0,U4,A2,E2,F9,I0,E1,F0,F2,K9],[a4,a0,a3,a7,a1,a5,a8,d A I,a K O,m3,a S K,a S M,e J K,h O J,f S G,g A R,f3,i A I,d R K,h E D,h F B,j Q E,e K M,f R O,f S B,f S I,c I L,j A Q,j8,q4,a M S,h E K,g E F,d B L,g G E])
]
private def rsD2 : List (List Lit × List Cid) := [
  ([B1,L6,E2,A2,B2,E1],[a4,a0,a3,a5,a6,a8,b4,f R T,i A I,b6,l5,d R K,c0,j B D,h E J]), ([D5,U4,O6,F0,B3,E2,A2,B2,I5,E1,A1],[a4,a3,a7,a5,a8,d S R,f I I,d J L,i T O,a S K,j Q G,c S B,g7,d G G,f3,d O Q,x0,i E F,i I I,d R L,d R R,h E J,h F A,h K J,g G B,j D L,d B K,c S M,f G R]),
  ([F0,A2,E1,I5,P E K R,O6,F9,G9],[a4,a0,a3,a7,a1,a5,a2,a6,a8,i0,j Q D,d J L,j6,c J A,d8,a L M,b2,b0,a A T,d F O,m3,e8,a K R,a A S,e J K,t6,g A Q,g A R,g A M,i2,c E D,j Q F,d Q M,i F D,f S B,j Q I,d R O,w3,j8,i T Q,i T R,i1,b T F,q4,a K M,l5,i O D,h E F,f R T,d B L,d D F,g G B,h F A]), ([A1,B2,O6,E6],[a4,a0,a3,a7,a1,a5,a2,a6,a8,j Q A,z0,b5,d J F,d J G,d J J,d J K,b F E,b2,a Q R,e4,t2,a S K,a S O,i F D,c S B,a R B,f S E,j Q J,d R O,m3,e J K,t6,j4,i2,g Q B,g T B,h I R,q4,c S M,n9,i T R,f Q M,b J B,j Q G,c S S,g7,f3,d O Q,x0,i D O,i I B,d R L,d R R,h E J,h K B,j D L,j F E,f Q Q]),
  ([B2,O6,E6],[a4,a0,a3,a7,a1,a5,a2,a6,a8,j Q A,j Q K,b5,d J F,d J K,b F E,b2,b0,e4,n2,d Q L,d Q M,a S K,d8,e J M,f R Q,j Q D,t6,y0,d O M,j4,g A O,g Q A,i I G,i2,c E M,d R R,g T B,i J L,c S O,h K D,j F F]), ([I7,E2,A2,V3,M4,P E K O,F8],[a4,a0,a3,a5,j D T,i E T,b4,d R O,b6,h I R,c0]),
  ([N D E R,N I K S,E2,D5,P I O S,N Q R T,X1,M4,X9],[a3,a7,a2,c S G,h I R,j D R,u2,c B K,j F D,f Q Q,h J A,b J E,c S T]), ([P D E R,P I O S,E1,A2,I0,A0],[a4,a7,a5,a2,a8,e F L,d R Q,a Q R,a S K,i E R,a R B,u2,i G K]),
  ([O6,E6],[a4,a0,a3,a7,a1,a5,a2,a6,a8,j Q A,j Q L,z0,b5,d J F,d J G,d J K,d J L,b F E,b2,a Q R,e4,a A T,t2,a S K,a S O,a R A,a A S,c S B,f S G,j Q J,f3,e J L,i A I,t6,d R K,j4,i2,g Q B,g T B,h E J,q4,c S O,c S R,j A F,j B E,f0,f Q R,h I R,j Q M,c9,d O L,f O I,i T R,f Q O,j Q O]), ([P I K S,N I K R,A0,E2],[a3,b J F,c S F,j E Q,f G M,b S K]),
  ([N O S T,X9,A0,N I K R],[a4,a7,a2,c B L,u2,d O Q,j D R,j A F,f Q R]), ([A3,S1,N I O R,E2,X9,A2,F9],[a3,a7,a5,a8,j B I,h T T,c S B,d R G,g T R,n5,c S L,c S M,j B B,b K E,b S B,f3]),
  ([A4,E4,O4,G9,R1,A0,Q0],[a7,d5,e3,j O G,c B F,d O S,j L I,b S L]), ([X9,N D E R,R1,A0,E2,A2,F9,G9,A6],[a3,a7,a2,c S B,c S J,h I R,j Q S,j Q T,f Q L,b I T,c S R,h I T,b J R,j R A,b S O,b S S,j R B,f3,b K E,b K F]),
  ([N D E R,A0,A2,E2,E6],[a4,a0,a3,a7,a1,a2,a6,a8,j Q R,z0,d J F,d J G,b0,v4,t2,f S D,i M M,j6,c J A,l3,m5,e8,b I E,q4,g Q B,h I S,a M R,h J F,d B M,a M Q,d L D,d L E,j B A,c B L,j R B,e J M,h J K,h T T,t6,e K L,g A M,g D K,c E D,g G E]), ([A3,N E R T,E2,S3,E1,I2,E5,A2,F9,A0],[a4,a0,a3,a7,a5,a2,a8,c A O,b4,a Q R,f O T,a S M,h T T,i A J,b6,j Q R,a R D,d R G,d R K,c0,h E L,g T R,b J M,d M A,b S L,f Q G,d Q A,d L A,i G L,i G S,c S T,h B I])
]
private def rsD3 : List (List Lit × List Cid) := [
  ([B1,E5,E2,A0,N E R T,A2,O4,E1],[a5,a8,y2,i A I,d R K,i I A,h E L,d M A]), ([A0,E2,A2,E6],[a4,a3,a7,a1,a5,a2,a6,a8,j Q R,j R E,z0,b5,d J F,a A T,v4,b3,b L A,d R O,d R Q,t2,a A S,i M M,i E M,i E S,f0,l3,u2,c S R,j R F,j R G,g7,f3,b S S,j R B]),
  ([Q0,B8,A2,A1,E2,E6],[a4,a0,a3,a7,a1,a5,a2,a6,a8,j Q R,j R I,z0,d J G,a K O,b0,v4,b3,b L A,f Q L,c B M,t2,e J O,i B M,i D J,i E E,i M M,f R D,c S B,t6,d R D,f5,d R I,d R L,c J A,g Q L,a T L,g T R,g A M,d R R,j D I,j D J,c E D,h K M,c S M,c S S,g Q B,n5,h B I,a M R,h E T,d B K,a M Q,d K T,g G E,e K K,g D K]), ([N I M O,I8,E2,A2,O4,E6,D7],[a4,a3,a5,a8,j Q R,j R I,b K G,d F K,d M E,d J G,c B T,b K K,d L T,g Q B,b I F,c S S,i D J,i E E,j R J,d R I,d R L,d L F,h B I,h E T,j5,d K T,d R R,i I K]),
  ([A4,O4,A2,E2,E6],[a4,a3,a7,a1,a5,a2,a6,a8,d M F,j Q R,j R I,z0,b5,d J G,d J J,m0,a Q R,v4,a S M,f Q K,d Q L,t2,f R T,i F D,a Q M,i M M,a R D,c S B,g7,d R O,l3,x0,h I R,i D J,i E E,j R J,v6,d R I,d R L,u2,n9,h E L,b J M,b S L,d O T,j R K,n0,b K J,j E D,e1,f M T,h K A,m3,d R R,i I D,i I K,c S S,h B I]), ([O4,E2,A2,E6],[a4,a3,a7,a2,j Q R,j R I,j R L,d A J,b5,a K O,d Q L,d M M,f3,c B E,f G A,j Q G,d K D,f Q M,b M B]),
  ([E2,A2,E6],[a4,a3,a7,a1,a5,a2,a6,a8,j Q R,j R I,j R M,z0,d J F,d J G,d J J,v4,t2,f S B,h T T,b R D,i F D,i M M,c S B,n2,d Q M,d R G,d R O,l3,f G K,f Q G,g T R,b I Q,j B A,c S O,f Q K,h I T,d M B]), ([W2,G9,R1,J9,F9,K4],[a7,a2,a8,t6,b3,e J M,e J O,g E S,e I O,e I Q,b S M,m3,g7,d O S,x0,e L O]),
  ([A7,P E O S,D1,E6,V0,F5],[a4,a0,a7,a1,a2,a6,j Q R,z0,d F G,d J F,d J G,d J I,v1,g2,b2,v4,b L A,e A M,t2,o6,i M M,g F J,j R Q,c E O,j4,a D F,h5,g Q A,e G E,g J E,b Q T,e B L,u2]), ([D7,B2,O4,E6],[a4,a0,a3,a7,a1,a2,a8,d Q K,j Q L,d J G,d J I,g7,d D R,d L L,b0,x0,i M M,f B O,i D J,c4,d8,a G K,q7,g0,j R R,i2,j R L,h5,w4,g Q A,e S F,g J E,b Q T,e B L,u2]),
  ([A2,E6],[a4,a0,a7,a1,a6,j Q R,j R O,z0,d J F,d J G,b2,v4,b L A,t2,i M M,i2,j R Q,j4]), ([B2,O4,E6],[a4,a5,a8,d Q L,d M F,j Q L,j R S,j R T,b5,b T R,i A I,b Q L,e O G,j O R,h E T]),
  ([B1,O4,X0,E6],[a4,a0,a3,a7,a1,a2,a6,a8,d5,b T R,d M F,j Q R,j R T,j S A,z0,c J J,b5,d J G,d I T,b2,b0,v4,b3,b Q L,b L A,t2,a F O,h O J,i A I,b Q Q,i M M,f A G,c S B,e S D,w0,j6,c4,e3,d8,f Q R,c T Q,q7,g0,g Q D,c D F,j O E,c D K,b D J,d D S,f R E,i E M,d E J,e B R,j D O,a I E,g L Q,n3,i R K,f R O,d F A,j I R,h B T,f M D]), ([O4,X0,E6],[a4,a7,a1,a6,j S A,j S B,z0,v4,g7,f3,d O Q,t2,i M M,b S S,c B L,j R B]),
  ([D7,A7,E6,D1,F5,P E O R],[a7,d D R,f3,j R R,a T K]), ([F4,E6],[a4,a0,a3,a7,a1,a2,a6,a8,d5,j Q R,j R T,z0,d J F,d J G,v1,b2,b0,v4,b3,b L A,e7,t2,i M M,c M E,a L J,c E O,e3,d8,z9,a D F,c D L,j S D,b R D,f B M,f S B,h T T,f M D,a G K,g A D,g0,h5,c D G,j S E,b Q Q,w0,e G D,g Q A,b D J,y0,d D S,b Q L,f Q S,f R E,i E M,j O R,d F B,d E J,e B R,f Q R,h D A,j D O,g L Q])
]
private def rsD4 : List (List Lit × List Cid) := [
  ([B1,E6],[a4,a0,a3,a7,a1,a2,a6,a8,j Q R,j R T,j S F,d F G,d J G,b0,v4,b3,b L A,b Q Q,i M M,f A Q,j6,c4,g F J,c T Q,w4,c D K,e S E,g Q D]), ([A3,P B E O,A4,K1,F9],[a0,a1,a2,a8,b0,f B M,h T T,a G K,e B K,q7]),
  ([F0,E6],[a4,a0,a3,a7,a1,a6,j Q R,j R T,j S G,z0,d J F,d J I,b0,v4,g7,f3,t2,i M M,c4,w4,e S F,g J E,b Q T,j S I,u2,b S S,j R S,j R B]), ([E6],[a4,a3,a7,a6,a8,j R T,j S F,j S G,j S J,z0,d J F,v4,d I L,t2,g Q E,g Q D,c S B,c D L,c D K,j S D,g F K,f B M]),
  ([E2,A7,D7],[a4,a0,a3,a2,a9,b4,d F F,b6,g F J,c0,u5,e Q F,d K J]), ([N E O R,B7,B6,E7,R1,I2,I1],[a2,a9,h T Q,h T O,h D B,j A S,d E K]),
  ([A0,E7,G2,I2,E1,P B D K,E3,A4,D1,B6,R1,B0,J7],[a4,a0,a5,b I J,h7,f R M,d A I,a A S,d L G,j S M,e B K,e F I,g J F,u1,h D O,j A L,d E K]), ([N B E O,B2,E7,K6,S4,S1,E1,P B D K,U6,U4],[g J F,g J J,h I J,j D G,d E O]),
  ([E1,S4,B6,D8,G2,I2,A4,B0,A5,V8,A6,A8,K1,P B F G],[a4,a0,a3,a7,a1,a2,a8,a9,a M K,b4,b0,f4,f R T,e I B,u5,f O R,i4,b6,g7,g A M,g A O,q7,g0,u2,c D Q,c0,c E D,c E K,h5,f Q L,f L M,d A L,j S O,x0,f Q D,b I M,j S Q,d L K,e B L,i B S,i D A,j D A,h G M,d E O]), ([P F L R,D1,E3,M2,P B E O,Q1,N E O R,F6,B6,E7,D7,E4],[a7,a5,a2,h G M,b D O,a A S,h R J,i D A,h D B,e B L,h T Q,u2,d A S,e E S,g Q K]),
  ([D1,S1,Y3,E7,M2,D7,P B E O,E3,A8,D8,S4,G8,B2,B6,A4],[a0,a3,a1,a5,d K J,e B K,c F D,z5,c Q A,c S E,b0,a A S,h T L,z3,h T K,c J A,d L K,j S S,d E O,j D G,j I B,x1,a T D,e B A,e E S,a T B,g G T,g Q K,e B L,d G G,d A S,e G G,j K I,h D E,d E L]), ([J3,G1,D7,A8,E8],[a0,a1,a5,a2,a8,b0,e M M,b3,i3,f A R,d G G]),
  ([O2,E7,B6,B2,M2,G8,D7,A8,K7,R0,K1,Y2],[a0,a1,a2,c D T,z5,c Q A,b0,h M R,z3,q7,n2,j T A,j I B,j I E,d E O,b J D,h G M,d L K,f A M]), ([E7,Y3,V8,A5,A6,D8,A8,K7,M2,D7,P B E O,S4,G8,B2,B6,A4,R0,K1],[a0,a3,a5,a2,a K T,b Q O,d K I,a M K,c F D,z5,c S E,t4,b Q M,z3,e T Q,f L R,z1,q3,j T B,a J B,j S T,b R A,f M B,i B E,d A O,g Q K,e E S,e F F,h M M,h M T,d E L,c Q I,j K B]),
  ([B2,P B E O,G8,A8,D7,A5,A6,D8,V8,S4,B6,A4,R0,K1,A3],[a4,a0,a3,a1,a2,a8,a9,d K J,b T Q,b T T,b4,z5,b0,b3,b6,z3,c0,n2,e T Q,f D J,f R F,h Q K,j T D,h5,z2,g0,d G F,q2,f A R,f T S,j I E,c E K,d A S,e O R]), ([P B E O,V8,G8,A8,D7,A5,B6,D8,A4,A6,S4,R0,K1,A3],[a4,a0,a3,a1,a2,a8,a9,d K J,b T Q,b T T,j T E,b4,z5,b0,b3,f D K,h7,b6,z3,a T J,c0,d E K,e T Q,h Q K,h T K,d L G,h T Q,h D B,h5,z2,g0,d G F,q2,f A S,f T S,j J J,c E K,d B A,e O R])
]
private def rsD5 : List (List Lit × List Cid) := [
  ([A0,Q1,U4,N B E O,K7,B6,E7,N I J Q,E4,S2,B0,J7,A4],[a4,a0,a3,a2,h7,f R M,b4,d E K,d K G,b6,h D B,c0,b M K,h M T,i R F,f Q R,a G R,d B A,g I D]), ([N F I K,P B F G,D7,B6,E7,D1,G8,A1,D8,M2,Q4],[a0,a3,a1,a2,a8,b Q S,d A S,d A O,z5,c S E,b0,b3,b R E,f Q M,j I E,z3,f M B,x1,b T Q,h D B,e B A,d E L,g G T,j K I,d G F,f R E]),
  ([G9,A5,D7,B6,A4,A6,A3],[a4,a0,a3,a1,a5,a2,d5,a9,b T Q,b T T,a M K,b4,z5,j6,c4,c J A,d8,l3,c S J,b0,f4,t4,e3,f O T,f Q G,b6,e8,q3,c0,j S R,d I A,d K I,z3,b E I,f L R,d A A,f M K,j T F,b K D,a G M,g J I,c S O,q7,g0,b E E,a B B,h5,b G T,c E D,a J B,j T G,n2,f R K,i O Q,j T I,g I D,g J J,a G R,h M M,h M O,h M T,d E L,c S S,c Q I,j D J,j K B,i B E,e B I]), ([I1,G8,D1,E7,V0,A5,B6,E4,D4,K7,A1],[a0,a1,a2,a9,d D I,j I E,a M K,f Q M,q2,i4,c Q L,i O B,a L F,e5,g O J,o0,g F L,g G I,h O A,e B A]),
  ([B9,G8,D0,B2,D1,B8,G1,E7,V0],[a4,a0,a1,a2,a9,g G J,i8,b0,q2,e B A,e B F,g0,j I B,a K S,d I O,h S F]), ([G8,E4,B6,E7,D7,D1,B2,A4,U6,A5,B8,D4,A3],[a0,a3,a7,a5,a2,a9,c J Q,d K J,n2,a A R,b T Q,a M K,c Q A,d D R,m6,a L B,i4,j T K,a I T,c D Q,c Q I,f7,a F T,h M T,e T K,j T L,o0,g Q K,h F F,a K G,e E S,g I Q,b J D,e F I,j I B,d L K,d E O,j S S]),
  ([E4,D1,E7,A5,B6,B2,A6,D7,A4,U6,A3],[a0,a7,a1,a2,a6,a8,a9,n2,b S R,j T J,c Q A,b2,b3,x0,g O K,f R F,j T M,e7,b L B,e A Q,f O R,e Q I,u2,i O K,w6,e5,g3,b B K,g O J,b B J,o0,g F M,g I T,i D I,e B L]), ([B9,D6,D1,B8,E7,N B E K,V0],[a4,a0,g F M,g G J,g8,e B F,h T D]),
  ([D1,E7,U6,B6,A5,B2,D7,A6,A4,A3],[a0,a7,a2,a8,a9,j T O,a M K,z5,g7,d D R,i4,z3,x0,c D Q,e A Q,f O R,f Q D,j T Q,u2,j L G,o0,c D I,d F E,f G D,h G O,h I K,b I M,g J F,d L K,e B L,i D A]), ([D6,V8,K6,O2,U6,E3,D7],[a4,a0,a2,a9,b B A,g8,z3,u5,f G D,g A F,j A S,f1]),
  ([E3,D0,D4,B2,A6,A7,A3,K6,O2,U6,D7,B6],[a0,a3,a1,a5,a2,a8,b T Q,c Q A,g O J,a K Q,v1,b2,b0,a A T,b3,j T S,e5,n2,i Q E,f R F,i O K,a L R,e Q I,g A T,e R I,b L B,e T K,j F I,j I B,h F D,d B F,i R L]), ([N M O S,G8,E7,X8,D4,Y9,E4,B2,I0],[a4,a0,a1,a2,d M S,n2,i8,j I E,j I B,j8,d E O,g3,y4,b D O,i R L,h B G,i D F,e F J]),
  ([B4,B9,O2,L1],[a0,a3,a1,g A B,b0,c E J,g0]), ([E7,B2,D7,A3,A6,A5,U6,B6,A4],[a0,a3,a7,a1,a5,a2,a6,a8,a9,b T Q,b T T,j T J,j T R,a M K,c F D,z5,g7,c R D,d D R,b0,f4,t4,b3,b E R,g O K,a L B,x0,a L G,z1,b E Q,e7,a I T,f Q D,f7,j T T,a K T,o0,g G J,l A B,a G M,u5,f A J,z3,n2,f D F,f D J,h O L,l A A,e Q B,f A R,i J F,l4,d G F,d L O,z2,a K S,c E J,h L Q,g B I,f D E,h1,j K I,g L G,c Q I]),
  ([D5,M2,J3,E8,K7],[a7,a2,a9,d O M,f A L,h M T,g G S,d L J,f D E,c B J]), ([E8,O2,I0,K7,A6,J3,E4,D4,A7,B9,D7],[a4,a0,a3,a1,a2,a6,a8,a9,b4,d A I,b2,b0,f A J,g K F,b3,g G S,g I I,b6,f A R,b E G,c Q O,d G F,d J T,a L O,e O Q,e R I,i Q D,i Q E,l A E,c L K,d L O,j8,j K I,e D K,f D E,f E K,h L R,d0,c D R,g B F,e T M,f7])
]
private def rsD6 : List (List Lit × List Cid) := [
  ([O2,J3,A6,D4,E4,A1,A3,A7,B9,I0,D7],[a4,a0,a3,a1,a2,a8,a9,b T Q,b4,c R L,d4,g2,b2,m0,f O R,l A F,d J R,d1,a Q M,d I A,y6,c E A,g A D,l A B,f O B,o3,h O A,c E Q,o1,c E T,j3,g G L,e R I,a Q B,f D E,f D F,i Q E,f K I,h O O,d L O,j8,j K I]), ([Y5,W8,D7,J3,A7,P M O T,K7,D1,A6,Q9],[a0,a3,a1,a2,f E A,f K I,i K O,g2,b2,i A L,a I G,w1,c E B,d T S,e0,d0,i M J,m1,d G F,g I F]),
  ([N D F J,G3,K7,E4,D1,A7,A6,J3,D7,I1,I8,W4,Y3],[a0,a3,a1,a2,a6,a8,a9,c L O,z6,o1,g2,b2,e A M,b3,f O R,i I O,y6,j J G,b E Q,l A I,j K I,f R E,d G F,w7,g I F,a B I,e B A,f E K,e D K,h L S,d0,g J R,g J T,w1,c O B,d T T,h M R,i L Q,c I R,i T E]), ([S1,G3,I6,D0,M6,J3,D1,A7,D7,I1,I8],[a0,a1,a2,a8,j K I,d4,b2,b3,d1,f R E,g6,d G G,w7,e B A,h L O,h L Q,i T K,c L F]),
  ([L5,D1,Q4,A7,A6,I6,J3,D7,K7,E4,W4,Y3,B2,D4],[a4,a0,a3,a1,a5,a2,a6,a9,d J O,g8,h2,i O B,t4,f O R,i O E,b E Q,w6,d L O,d I A,g6,g3,l A J,a I T,f7,f J E,l A K,j K B,f J I,i B E,c M O,e B I,g G L]), ([J3,E4,A7,D4,A6,D7,B2,B9,A3,I0],[a4,a0,a1,a2,a8,a9,n2,b T Q,b T T,b4,d4,b2,b0,m0,f4,b3,f O R,l A G,f Q G,b6,d1,f R K,f R F,d I A,q2,b E G,g0,g6,l A L,f Q M,h M T,e B A,w7,g G L,d G F,i O J,c E Q,c M R,i A M,d L I,i I T,i J E,f K Q,g A I,w1,e G Q,e0,h M F,i M K]),
  ([P B E F,P E F O,A3,D5,Q0,A1,N B E M],[a2,e T O,a G G,i L F,h M G]), ([N B E M,D5,D1,A7,S1,B9,A3,N M O S,B2,E4,D4,O1],[a4,a0,a3,a7,a1,a2,a8,a9,n2,g G M,i8,u2,d4,b2,b0,e A O,b3,f O T,c O B,d1,w7,g0,f R F,d G I,c E J,g6,i O K,w6,g3,j I B,h L I,l A O,x5,w1,f J A,f K E,c M M,o1,e F M,i J A,c L F,i T I,i T K,i B S,g J B,e B L]),
  ([D0,K8,I6,G3,O8,R0,E1],[a0,a1,h O M,d4,c L F,d1,i T I,g6,f J A]), ([D5,D1,A3,E4,A7,A6,N M O S,B2,D4,B0,B9,O1,K7],[a4,a0,a3,a7,a1,a2,a8,a9,n2,i8,u2,b2,b0,y4,e A M,h M T,f Q L,g0,l A Q,a B I,a G R,e B B,g D O,h1,e B L,e L G,g L D,i B S,i D F,h M K,i R L,g3,i D I,j I B,b L B,e A Q,e I B,g F O,c O B,l A R,c F G,x5,a D K,e G R,a E I,i L F,b B R,h M G,d T O]),
  ([Q8,I5,G3,I1,I8,E4,A7,A1,Y3,P E F O,D1,N B E K,Q0,J0],[a0,a3,a9,b Q J,c G G,c F G,x5,a D R,a D K,e G R,a G E,a G F,e A D,c F T,t1,i L D,i L E,i K T,g F Q,j K B,c O B,i M A,h M E,i T A,c F K]), ([V5,D1,Q0,K5,A7,U0,G3,S1],[a2,a9,i T I,i T K,i B S,g J B,e B L]),
  ([D1,E4,A7,B9,B2,A6,N M O S,D4,A3,B0,O1,K7],[a4,a0,a7,a1,a2,a6,a8,a9,n2,l A S,g8,i8,u2,b2,l6,b0,e A M,b E R,f O T,b L F,j8,i O B,i O E,f Q L,g0,b E Q,j I E,w6,d L O,g6,b L B,e A Q,e I B,h L I,g3,e Q I,l A T,b7,f J A,f K E,c M M,l B A,c L F,i I S,c O B,g F O,g J D,i D I,e B L]), ([E1,V1,O2,B9],[a0,a2,a9,u5,f K E,l A B,o1]),
  ([D0,W4,B9,A7,D4,B0,E4,B2,N M O S,O2],[a4,a0,a1,n2,i8,d4,v1,l6,b0,d1,b7,l B D,j I B,j I E,g3,w6,i S E,y1,e O L,g D D,g6,f D J,h Q G]), ([E4,B9,A3,A7,D4,B2,A6,D7,I0],[a0,a3,a7,a1,a2,a9,n2,b T Q,b T T,l A M,d I L,g2,f4,e E M,l B B,f R K,l B E,a O M,f7,j3,a I T,o3,o1,y6,u5,g I I,j I E,f E L,j8,h M G,i J G,y8])
]
private def rsD7 : List (List Lit × List Cid) := [
  ([B2,U6,D7,A3,A5,A6,B6,A4],[a0,a3,a7,a1,a5,a2,a8,a9,j T J,l A D,c F D,z5,g7,d4,b2,b0,t4,b3,g O K,h5,x0,d1,z1,e7,f Q D,l B F,z3,b L B,u5,f O R,h L I,e Q I,g0,u2,j L G,c L B,g6,d M D,i R B,i R R,i D E,f J A,e F J,f7,a J G]), ([Y1,Q6,K6,S6,W8,N F O T,A0],[a4,a0,i L T,f S T,g8,j J Q,j I J,x3]),
  ([D6,N E F L,A7,A0,V4,I0,O9,A4,A6,D4,D7],[a4,a0,a7,a1,a2,a8,a9,a B R,g8,i8,v1,g2,b2,l6,f4,e E M,a B Q,z3,b Q I,o6,a Q L,a I T,a J A,b L B,e I B,u5,f O S,h L I,e R R,f O F,o1,h K S,e Q I,a D R,y6,j L J,a D O,e E F,d6,i S S,i I R,o3,e K L,i K I,i K J,y8,e A Q,h T S,c Q J,g F O,l B I,c O D,d G L,i R E,i M B,c F J,h Q Q]), ([Q8,A0,A4,A3,I0,A7,D4,A6,D7,N D E L],[a0,a3,a1,a2,a8,b T Q,b T T,a O M,f7,b2,f4,e E M,b3,h7,j3,a J D,f R M,a I T,l B J,b O T,o1,d L M,i O B,y1,i J G,g J A,g J L,y8,f D K,f E Q,h M G,h T R,b E B,i O K,h M K,g I F,g D E,g M K,e D R]),
  ([I2,D0,A5,U6,B0,A0,A4,A7,D4,W4],[a0,a7,a1,a2,a6,a8,h7,y1,d4,v1,b2,b0,i O B,f T F,b3,d1,g D B,g J A,b S L,e T L,f D K,d O S,f2,a T J,h T Q,h T R,b9,d L G,i O K,h Q G,h F K,g6,o0,z2]), ([N B E O,X5,L1,B4,A5,B6,O7,D6,D4],[a0,a1,a6,g O K,b2,b0,b E R,e7,b E Q,g J A,g J D,i R G,i R J,c O D,d B F,g O J,o0,g0,g I R,c L E,i J O]),
  ([B9,D0,N E O R,D6,O7,E1,A7],[a4,a0,a1,a2,a8,a9,g8,d4,l6,b0,u5,h T O,h T S,d1,b7,g0,l B D,g6,e A Q,f J A,g F O,i R S,c O D,c L E,h T G]), ([U6,A5,B6,A4,A6,D7,A3],[a0,a7,a1,a5,a2,a8,a9,b T T,j T J,l B G,a M K,c F D,z5,b2,l6,a J R,f4,t4,b3,g O K,h7,f R M,z1,q3,e7,b O T,l B K,b7,l B L,d L M,z3,b L B,u5,f K E,f O S,e Q I,o1,j L J,l B M,f D K,h T O,h T S,l B O,o0,f G D,g O E,y9,d B F,f R J,i Q T]),
  ([D6,V8,E3,B6,D4,A4,A7,P A F I,Q1,A6,D7],[a4,a0,a3,a7,a1,a2,a8,d5,a9,b4,z5,c Q A,a E E,b2,b0,a Q R,b3,b6,z3,b Q I,b E G,b L B,e L B,u5,f O G,f L M,i O A,e K O,q7,u2,j L G,c K E,a L T,g J A,e R O,e B L,i S Q,i S R,i S S,b B I,d B D,d B S,j I J,i R B,i D E]), ([D1,E7,V8,E4,D4,I0,A6,P G M O,A7,D0,A3,P B E O,B0,A4],[a4,a0,a1,a2,a8,e5,e B J,e B K,d J D,b2,b0,b3,h Q F,h T F,h T R,i O K,a L R,e Q I,e R I,e R J,b L B,j J F,l A A,d B I,j F T,i T G]),
  ([E8,E4,A3,A4,K1,B0,D4,I2,J7],[a0,a1,a2,f B G,b0,i O B,y1,f A K,g L M,g D G,a I O,m4,e D R,d O J]), ([A5,D7,A6,A3,B6,A4],[a4,a0,a3,a1,a5,a2,a9,b T Q,b T T,j T J,l B Q,b4,c F D,d4,b2,b0,f4,t4,f O T,g O K,c1,b6,d1,z1,d A L,e7,b B E,c F R,c L J,c F Q,g6,c R F,l B R,e5,i Q E,l B T,q7,g0,h5,l B S,g J A,y1,b O T,f R K,f R M,n2]),
  ([B2,D4,A3,A6,E9,A2,P G M O,I2,E4],[a0,a3,a1,a5,a2,a8,n2,b2,l6,b0,i O B,d2,f4,b3,f7,a Q L,f R F,b7,a Q Q,i O K,j7,a L R,b A E,i3,t9,b A D,v2,g B R,d S A,e K I,o1,h O O]), ([D4,I2,A2,A3,B0,A4,E9,A6,E4,K7],[a0,a3,a1,a5,a2,a8,i Q E,d4,b2,b0,i O B,d2,f4,b3,l D B,d1,h M T,f7,f R M,h7,j7,b O T,y1,a L T,a L S,g D J,e K L,a T J,h T Q,h T R,b9,i O K,h Q G,i3,g6]),
  ([I3,A0,A6,D8,D7,A2],[a4,a0,a3,a5,a2,b4,j7,v8,b6,h R E,i F F,c0,c T A,x1,j E L]), ([E2,N I M O,A0,A2,E9,X5,N D J M,A4,D7,D2],[a4,a0,a3,a2,a8,a9,b4,b3,b6,c0,x2,d K J,f O S,j E S,c T A,h G T,h I D,f R J,g D J,y9,e K L,h T O])
]
private def rsD8 : List (List Lit × List Cid) := [
  ([W2,N I K R,D2,E3,A0,D7,K4],[a2,a8,a9,b3,e I B,e I S,d K J,j J J,g Q K,d B A]), ([S2,A0,A2,E9,I0,A4,X5,D7,D2,G9,A3,E5],[a4,a0,a3,a5,a2,a9,l1,c T E,b T Q,b E E,b4,j6,d8,j A M,b6,e8,d R S,i3,c S L,c0,j2,d G F,i R F,d S S,l D G,j4,i2,x2,l D F,n5,h A D,d R G,d R J,d T F,h T O,j E G,y9,c T A,i G B,h F O]),
  ([A0,G9,A4,A2,E9,I0,D7,A3,A6],[a4,a0,a3,a1,a5,a2,a8,d5,a9,b T Q,b4,c R L,c4,d8,b2,b0,f4,b3,e3,b6,a Q T,f R M,l D E,c0,f O M,i3,n9,d G F,l D I,d S S,d S K,g D M,g T L,i2,e K L,d R J,x2,h T O,i F S,y9,j E K,f R J,c T A,h G T]), ([R1,N D J M,J6,A1,Y3,A2,G9,D7],[a0,a3,a7,a1,a5,a2,a9,c Q R,f6,d K J,j6,d8,b2,b0,f O T,b8,e I B,f O R,e8,d R S,d A L,j4,u2,j2,i2,f Q L,h D F,c S S,j D E,j D J,i B S,g T Q,d R I]),
  ([D2,A1,A2,G9,J6,Y3,D7,E9],[a4,a0,a3,a1,a2,a8,d5,b4,j6,d8,b2,b0,b3,e3,b6,e8,d R S,i3,c0,j2,d G G,i O J,d S S,l D K,f L M,g Q K,x2,d A S,i2,j I E,j4,e I R]), ([G9,E4,A2,D7,E9,A3,A6,A4,I0],[a4,a0,a3,a5,a2,a8,d5,b T Q,l D J,b4,a Q R,b3,e3,n2,b6,a R A,f R F,c0,f O K,c S L,l D L,j7,d R D,x1,h M O,i B E,c S S,j D J]),
  ([I3,G3,B6,A2,I8,E4,D7,A6,M6,K7],[a0,a3,a1,a5,a2,b2,b0,j7,d R D,v8,d2,a J R,f4,h M T,i B E,f7,z4,c Q I,h L M,h L Q,d G F,h R M,j K I,d A A,d S J,i F M,h A Q,i T E,c I F]), ([P D J M,I8,A6,M2,A2,Q7,G1,D2,G3,D7,E9],[a4,a0,a3,a1,a5,d S Q,d S S,g B R,i8,l6,b0,d2,b L B,d D F,d G G,f7,j I B,i3,b7,e K G,v2,c B J,d S A,d L J,o1,f K I,f K K,j K I,c Q I]),
  ([G8,K5,A2,K4,I8,N G K Q,Q4,D2,Y3,G3,D7],[a4,a0,a3,a1,a5,a2,a8,d I B,i8,l6,d2,b3,j I B,f7,e I R,f R E,b7,f K Q,z6,g A K,v2,g Q G,c T J,c T L,j J G,j K I,i I F,q9,d R R]), ([P D E O,I1,I8,P J M S,A2],[a5,a2,a8,a9,d R I,d R J,b3,i B S,i G A,j K B]),
  ([N D E O,A8,G5,R5,E1,K5],[a7,a6,g T M,h A A,v4,i I L]), ([F1,I8,A2,G5,G3,Y3,N D J M,E4,B6,A6,Q4,D2,D7],[a0,a3,a7,a1,a5,a2,a9,c F F,f6,d4,l6,b0,d2,a B D,d1,f7,c I D,b7,f I O,h D G,l D R,e D D,e I B,f K E,f O R,o1,u2,g A K,f Q L,v2,g O I,d A A,h D I,c I F,i T A,i T K,i T L,l D T,d R I,l D S,i B T,c J L]),
  ([E4,D7,A6,B6,A3,A4],[a4,a0,a7,a1,a5,a2,a6,a8,a9,b T Q,b T T,l D A,b4,c F D,n4,c Q A,b2,t4,b3,d O M,f Q G,b6,z1,l D M,b E R,l D D,b E Q,b I B,w6,e5,d L M,d L O,f R F,h7,g3,l D O,c K L,l D Q,c Q O,l E A,j4,e I B,e I R,j I B]), ([G3,N I J M,F1,D6,B6,N E O S,B7,N M O T,N L M S],[a0,a3,a7,a1,a2,a8,b T L,b T A,z5,c Q B,j L J,a J R,b3,i D G,b Q K,d M D,i D E,i D A,j A J,i Q O,l3,c I A,g O F]),
  ([B2,D4,I5,N E O S,O7,W9],[a2,a8,g3,x0,b3,i Q T,i D E]), ([V7,V5,N D J M,F1,D6,I5],[h I A,i R E,c I E])
]
private def rsD9 : List (List Lit × List Cid) := [
  ([P D E O,D7,A4,A3,A6,B6],[a4,a0,a3,a1,a5,a2,a8,a9,l D A,l E B,c F D,n4,z5,c Q A,c Q B,b2,l6,b0,e O E,a J R,a Q R,t4,b3,d R I,d R J,d2,a B D,z3,b Q I,h T O,h T S,a R A,z1,i B S,f7,b L B,e D D,e I B,f O S,h T Q,h T M,b Q E,j J A,b7,d S S,f I O,j4,c J M,c S L,f K E,b E D,o1,l E D,g A K,v2,g O D,d7,l E F,i D E,i F T,d O D,j I J,j J Q,l D J,x3,i O B]), ([D7,A4,B6,A3,A6],[a4,a0,a3,a7,a1,a5,a2,a9,b T T,l D A,l E B,l E G,b4,n4,z5,d4,b2,l6,f4,f Q K,f O T,f Q G,d2,b6,z3,d1,f7,c0,e I B,f O R,f O S,b7,j4,j L G,f K E,c I D,o1,h A A,g A K,c T G,i Q A,v2,b I Q,g O I,g T M,c S O,i S B,b E M,c I E,j B A,l3,g O K,c I A,i S A,d M D,f R M,j L J,d7,h G A,h I F,e K L,g D J]),
  ([D4,D6,B1,F1,A4,J7,O7,B6],[a0,a3,a1,a5,a2,a6,a8,c A G,n4,g O K,d4,b0,b E R,b3,f R T,c A F,a F K,e7,d1,b E Q,f R B,i M S,d2,c I D,j1,f7,a M E,b A E,t9,f K A,g B R,i S M,e K E,c I G,h L M,h L Q,g S G,d7,d R D,i B K,i R G,i R J,g3,c I E,e L L,h I F,g D R]), ([D6,F1,B1,Q2,A4,J7,O7,B6],[a4,a0,a3,a5,a2,d5,a9,b Q Q,l E J,b4,c F D,m6,i2,e3,l3,b6,z1,j A S,j B A,c0,x2,x1,e E R]),
  ([A2,A1,E2,A6,A3,A4,B1,E9,P D J M],[a4,a0,a3,a5,a2,a F S,g B R,b4,b1,c2,e K E,e K I,b6,n7,c0,h A J,h F G,d K T,b I Q,c S O,g S B,d R D,i B E,i B R,j D J,c S S,h B I,h D S,g D Q,e L K]), ([I3,B3,R6,I8,A6,P E M S,A3],[a5,a2,f F E,e O B,n7,j M A,d K T]),
  ([B2,P D J M,V5,E2,A6,K1,B6,R0,F1,A4,A3,E4],[a4,a0,a3,a1,a2,x9,n2,a M K,b4,c F D,n4,b0,f Q K,i4,b6,a D J,l E L,c0,l7,e G K,c D K,c D Q,h A J,h F G,h D D,h D T,h G R,h I M,b I S,f Q M,v6,d L K,d L I,n9,f A M,i B G,q7,l E M,a K J,g S B,h G E,f S J,e B M,d K T,g K Q]), ([P D J M,E2,A6,F1,B6,R0,A3,A4,V5,K1,E4],[a4,a0,a3,a5,a2,x9,l E O,b4,c F D,n4,c R L,g O K,f4,t4,c A G,e L L,f I M,f S L,b6,a D J,c J A,a Q T,f R M,z1,c A F,c0,a F B,f O M,e G L,h A J,n9,a O J,g S B,h F G,l0,e F D,n7,d K T,h7,d E K,d L G,h S S,h D B,h5,v8,g D R,i F F,h I D,j E L,c T A]),
  ([G9,F1,A6,B6,A3,A4,O7],[a4,a0,a3,a2,a8,i2,x9,b4,j6,c4,a Q R,f4,f Q K,b3,c A G,b6,d7,a R A,l E K,f R B,c A F,c0,f O J,b F T,q4,l E Q,f G T,g R A,g T G,b I L,n9,v6]), ([B0,E4,D4,S2,A0,X5],[h7,b O T,d L M,y1]),
  ([F1,O7,A4,A6,A3,B6],[a0,a3,a1,a5,a2,a6,a8,a9,x9,l E R,n4,d4,c I B,l6,b0,f4,b3,v5,g O K,d1,l E J,f R B,i M S,e7,c I D,j1,d2,a M E,b A E,f7,g O L,t9,b A D,b7,g B R,e K E,h L M,h L S,h M A,o1,d S A,v2,i3,y3,d R D,v8,n7,i B K,i R G,g3,e L L,i F Q,l E S,g D Q,d I F,j M M,h F T,g T M,j K E,c T O]), ([A0,N D M O,F2,A4,A7,A6,A3,B1],[a4,a0,a3,a1,a5,a2,a9,c B O,j M D,f T O,e L L,f F A,f S L,f T D,f T L,f T Q,j M B,b4,d4,g2,b2,b0,m0,f4,c B L,c B R,b R M,g D T,g K F,h L F,f Q F,b6,d1,g J R,f R M,j O A,j8,j4,y6,j M J,c0,d G M,y4,c B F,i R F,y7,e L M,f F B,f S M,g L B,n7,d I F,d K T,j K E,g J S,x1,i M Q,d B A,c M T,o3,g T Q,o0,z2,g6,h L O,i K A,c F G,x5,g E O,d T T,h Q S,i L R]),
  ([P G J O,L4,I0,B1,A4,A7,F3],[a0,a3,a1,b2,b0,g J R,h L M,w2,f7,g B F]), ([Q4,S4,A7,A3,A4,I0,B1,A6,F2],[a4,a0,a3,a1,a2,a8,d5,d I F,d K T,d O E,d O F,b4,g2,b2,m0,f4,b3,b6,f R B,c0,i M Q,e Q L,w7,g I F,f D B,f E I,x1,h L E,e3,l F B,i R G,f B J,i B K,y6,o3,a B I,e B I,h1,j G G,g L D,i R L]),
  ([P D J M,F2,P A D J,A7,A3,A6,A4,B1,N D K L,O7,E9],[a0,a3,a1,a5,a2,a6,a D J,e G F,b2,b0,t4,f Q K,l7,z1,b R M,l F A,d E O,g3,d O J,l F D,e I I,f A G,n7,j4,a T F,f D F,c D Q,a T E,g B A,w7,e B M,j1,g K Q,d8,h I L,g0,h5]), ([F2,A7,A3,A6,O7,A4,B1,P A D J,N D K L,E9],[a0,a3,a1,a5,a2,a6,a8,b T I,l F E,b2,b0,t4,f Q K,b3,b T K,z1,b R M,f R B,a O D,g T I,a O B,c O Q,l F A,l F D,d E O,d O J,e I I,f A G,n7,b D M,j4,f D F,g T F,w7,h5,j1,g0,d8])
]
private def rsD10 : List (List Lit × List Cid) := [
  ([B4,N D M O,A6,A3,K3,A1,B0,A5,B6,P F L R,P F L Q,B2,G9,A7],[a4,a0,a3,a1,a2,d5,b4,d F F,d8,b0,f4,e3,b6,g F J,g0,h A E,f R K,c0,a L J,h5,i O Q,z9,h B R,h D B,h D R,h G M,h B S,c D L,f M Q,f Q M,f E S,f S J,b J A,d L I,g K A,g S A,d L K,l E M,i B G]), ([P B M O,A1,B0,K1,B1,A4],[a0,a1,a2,a8,f E S,w2,b0,b3,g B O,f R B,d G F]),
  ([B3,A1,A6,A3,K3,A7,B0,B4,B6,P F L R,P F L Q,B2,G9],[a0,a1,a2,e L K,f I L,b2,g D T,u4,j4]), ([E4,G9,A6,A3,B0,B6,P F L R,B2,A4,A7],[a4,a0,a3,a1,a2,a8,b T D,b D O,n2,l E B,d F F,c4,b2,m0,b3,b D M,l F I,a Q M,f R B,g K F,f O A,g F J,l F J,c E O,c G I,d G F,a D G,d S J,l7,u4]),
  ([G9,P F L R,A6,A3,B0,B6,A4,B2,A7],[a4,a0,a3,a1,a2,a8,d5,x9,l F K,b4,c4,l3,b0,f Q K,b3,e3,b6,j B A,f R B,c0,x1,i M Q,e K E,g B T]), ([B2,O7,B6,A6,A3,A4],[a0,a3,a1,a5,a2,a6,a8,d E O,g3,x9,l E T,a M K,c F D,n4,z5,d4,g2,b2,b0,m0,f4,t4,f Q K,b3,c A G,i4,d1,z1,f R B,c A F,l F F,l F L,j1,i Q M,i R T,d S J,e Q L,w7,g I F,a R O,f D B,f E I,h M A,h L E,l F B,i R G,a S I,b Q B,e J I,f B J,i B K,b M I,y6,b L R,o3,e B F,e B I,e B K,h T B,j J S,g J B,y1,d B E,g O G,o0,z2,g6,h L O,c F G,x5,a D K,d T S,c G B,i K R]),
  ([D4,V5,A4,A0,X6,L4,F3,M6,B4,A5,B6,O7,X5,S2,B0],[a0,a3,a6,c I S,c J I,c T E,i R G,l E S,h M A,z4,y6,d B F,i R J,j1,o3,g O J,c I Q,o0,z2,c L E,h L Q,x5,d T T,g D S,i L R,h Q T]), ([O7,A4,B6,A6,A3],[a4,a0,a3,a1,a5,a2,a6,b T I,x9,l E T,l F M,b4,c F D,c R L,d F F,b2,b0,f4,t4,b T K,c A G,e L L,f F A,f I M,f S L,f T D,b6,a Q T,f R M,z1,c A F,g D T,g J R,g K F,l F A,h L F,c0,f O M,j4,g F J,b O T,b T E,h7,n9,i O Q,b E E,b E Q,d L G,g J T,c O D,l F O,d8,c M F,g0,j A L,h5,d E K,b D L,h D B,g S A,h S S,e F D]),
  ([A0,B0,G3,D8,I2,A4,B1],[a4,a0,a2,h7,d J D,b T M,b Q K,b T O,f Q R,j A E]), ([P F L Q,B3,P E M S,M2,A6,R6,A3,A1,E7,F3,B6,G4],[a2,h D B,b D L,f Q M,g S A,d L I,l E M]),
  ([B3,U6,S4,E3,G3,A6,R6,A3,B0,E4,M2,A1,E7,F3,B6,G4],[a2,a9,j D G,w6,f T M,f Q L,i B E,d L B,l F S,c B J,d E L,d E M,j M A,l E M,f Q F,g Q K,j B T]), ([F3,P B F L,D8,E4,W1,G8,S4,E3,G3,A6,A3,B0,M2,A1,E7,B6,Q2],[a0,a3,a1,a2,a6,f G G,f M J,f T M,c S E,b0,g K F,f T J,a I I,c4,x1,q7,d A O,j D G,l F T,i B E,c I T,d K I,g K I,h M T,e B I,f D R,d E L,c Q I,j K B]),
  ([G1,E3,M5,B0,A1,B1],[a0,a3,a1,a5,f S J,a K Q,b0,e M L,d G F,i3]), ([D2,F5,G3,A6,A3,B0,E4,M2,A1,U6,F3,B6,G4,G9,E5],[a3,d5,c B G,h7,c K L,g S B,j6,c S E,c S J,e3,c B E,i2,e8,x1,l F K,j2,c G R,l F T]),
  ([E4,B0,A3,A6,B6,G9,A4],[a4,a0,a3,a1,a5,a2,a8,d5,a9,b T D,d F J,l E B,l F Q,b4,c F D,c R L,j6,c4,c J A,d8,c S J,b0,f4,t4,f Q G,f Q K,b3,e3,b T E,v5,b6,e8,a Q T,z1,f R B,l F R,c0,n2,f O L,f R K,l F I,c S O,g K F,g K G,g0,i O Q,j2,l G B,x1,d A O,j D G,l G D,e I K,i B E,a D B,g A M,d R D,l7,h5,l F T,l G A,h D R,c E G]), ([P I K O,K1,B1,A4,D8],[a4,a0,a3,a1,a2,a8,b4,b0,b3,b6,f R B,c0,x1,i M Q,e K E,g B T])
]
private def rsD11 : List (List Lit × List Cid) := [
  ([G9,A4,A6,B6,A3],[a0,a3,a1,a2,a8,d5,x9,l F Q,c4,c J A,l3,c S J,b0,f Q K,b3,e3,l G F,b I S,j B A,j D G,v6,l G E,f A J,n9,b K M,d K T,q7,j E F,f Q I,n7,f R F,j E B,e B B,i O L,g G T]), ([G1,F4,J4,E9,B1,A4],[a0,a1,e K E,f D B,b2,a L R,w7,t9,e7,g B R]),
  ([F2,R6,J4,F3,M6,A3,I0,A6,G3,E9,Q2],[a4,a0,a1,a2,d K T,b R M,d L D,i8,b2,e S D,n7,j I S,a L R,l G G,e K I,f D F,t9,g O K,w7,g B R,e7]), ([D2,A1,A6,J4,D4,B0,F3],[a4,a0,a3,a1,a2,a6,c K L,g8,d4,b F D,b2,b0,f4,g S G,f T A,d1,g S D,i3,f R K,h L F,g6,y1,a J F,c O M,f7,j J A,f J E]),
  ([D6,I3,J4,F4,A6,A1],[a4,a0,a1,a5,a2,a9,g8,b F D,b2,m0,j J A,b L S,i A T,b L R,d R D,e Q L,e7]), ([Y5,I8,F3,N J M S,I3,A6,R6,A3],[a1,a5,a2,b M J,i B E,b L R,e O B,l E M,j K B,h M T,j8]),
  ([N A B M,N E F I,J4,I0,L4,P A E M],[a0,a3,a1,g B F,a B G,b0,f7,c D R,e T M]), ([V5,Q0,W4,L4,D1,J7,F3,L9,G3,S2,S1],[a3,i T E,i T K,e J J,h L O,c F G,x5,a D K,d T T,c G B,i L Q]),
  ([A5,A1,A6,A4,R6,A3,B6],[a0,a3,a1,a5,a2,a6,a8,c D M,l D A,l F Q,l G G,c F D,d4,v1,g2,b2,b0,f4,t4,f Q K,b3,b E R,g O K,d1,z1,d L E,f R B,b E Q,e7,c A J,j1,a E K,e Q L,g I F,l G I,a E J,f E I,h M A,l G J,a D I,h L F,f R K,l G K,l F B,a D A,a J E,l G L,y1,e5,d L O,g O J,h L R,l G M,o0,l G O,d L F,z2,w2,c A K,g6,g J T,g K F,e Q D,c O B,y6,i K S,o3,l G Q,c I R,c L F,h M J,h L Q,m9,f7]), ([A1,R6,A6,A4,A3,B6],[a0,a3,a1,a5,a2,a6,a8,x9,l F Q,l G G,l G R,c F D,n4,v1,b2,b0,f4,t4,f Q K,b3,b E R,g O K,d2,z1,f R B,b E Q,f7,j1,a E K,d S J,l G I,a E J,h L M,h L Q,l G J,a D I,l G K,l7,d R D,v8,l G L,i B E,i B R,d A A,d L F,i F M,i T E,c I F,h B K,h D T,g D Q,e L K]),
  ([P K M T,I3,J4,F4],[a0,a1,a5,a2,a9,b2,b M A,i F E,u3,v8,e Q M,e7]), ([I3,S0,W3,J4,N I J O,F4,P M O T,B7,G3],[a4,a0,a1,a5,a2,d5,l G T,c A I,i8,d J D,b2,e O A,j K S,b Q K,d M D,h S L,i Q O,c E I,i B G,d R D,e F F,e7,c A K,e Q L,d K F,j G F,e Q R,i R I]),
  ([R6,A4,A6,A3,B6],[a0,a1,a2,a6,a8,d5,g1,x9,l F Q,l G G,l G S,n4,c Q B,b2,f Q K,b3,g O K,b T M,b Q K,d L E,f R B,b T O,c A J,j1,j B A,l G I,h M A,c K E,l I A,g S D,g S G,m2,c F B,c I G,c O S,a D E,a F K,i Q O,i R I,e F Q,w7,f A M,i B G,j G F,g A D,e B I]), ([D2,B1,A6,A4,J4,F3,R5],[a0,a3,a1,a2,g S E,d4,b2,b0,m0,d1,i3,c E Q,g6,g D A,h L O,e L F,f7,h L E,a J F]),
  ([B7,L4,F6,F3,R5,J4,B6,A7,A4,I3,S2,D4,N G M R,B2],[a0,a3,a1,a5,a2,a6,d5,d I R,d M D,n2,z5,g2,b2,b0,a J R,h M A,e M T,i S M,i S O,d S J,e Q L,c E I,c K E,h T D,i Q O,i R I,a R O,b M S,f A M,i B G,a S I,b L R,y6,e F F,o3,j G D,j J S,e B K,d B E,g J B,g O E,c O A,o0,z2,g6,f J L,i K M,x5,d T S]), ([Q8,L4,J7,F3,G3,E4,A1,D4,A7,R5,I7,B1,A4,I0,P A E M],[a4,a0,a3,a1,a5,a2,a6,d5,a9,l F B,d I T,f7,d4,m0,h M A,a I Q,e E L,b F M,m7,g B F,d1,a J A,w2,g6,h L A,m9,g J S,g J T,g K E,i K L,i K Q,c O B,o3,d G M,y1,i K S,d L O,h M I,h M J,c M R,c I R,j K I,l G Q])
]
private def rsD12 : List (List Lit × List Cid) := [
  ([A7,A4,A3,B6,A6],[a4,a0,a1,a5,a2,a6,a8,x9,l F Q,l G G,l I B,b4,c F D,n4,c Q A,c Q B,d4,v1,b2,b0,m0,f4,t4,b3,c A G,b E R,c3,b6,b Q K,d1,z1,f R B,c A F,b E M,b E G,j1,a E K,a L R,d S J,e Q L,w7,g I F,l G I,a E J,e R K,e R M,f E I,x1,l I D,a D I,i Q J,h L E,l G T,a D A,j I M,l F B,j K S,l I E,l G L,l I F,h L O,c F Q,g6,g B O,z2,w2,o0,g K E,g O J,o3,e5,y1,b Q A,f R K,i B J,b M I,l F D,e B I,b L R,d B G,j J T]), ([L6,A2,A1,B0,X8,K5,F3,N F G K],[a4,a5,a2,c T L,d J O,h B J,h M T,g D Q,e L K]),
  ([A4,B6,A6,A3],[a0,a3,a1,a5,a2,a6,a8,a9,x9,l F Q,l G G,l I B,l I G,n4,z5,c Q A,c Q B,d4,b0,m0,f4,b3,v5,b E R,g O K,b Q K,d1,f R B,i M S,b E M,b E Q,e7,c G S,c I A,c I D,j1,d2,b A E,l G I,f7,b A M,g S E,a O R,f J R,h L M,h L O,h L Q,d R D,v8,l G T,i Q J,i A R,i B A,i B G,j K S,j I M,i Q O,i B J,d M D,d G M,y1,j J A,i B R,d A A,d L O,l I I,b M M,j K I,h D D,i F M,c I F,i T E]), ([N F G K,X2,N A M Q,J4,B6,O7,D4,M4],[a0,a1,c T O,n4,d4,b2,b0,d1,c F Q,g6,g E R,z2,i R L,d B F,g O J,o0,d S J,g E L,c I D,h I I]),
  ([I3,A1,F3,B6,A3,A6],[a4,a0,a3,a1,a5,a2,d5,c A O,f F D,l I J,b4,c Q A,a J R,m0,f4,c A L,n7,c B E,b6,z4,e M T,b R S,c R S,d I G,d L A,j I M,j I O,c0,h S R,b S A,c K K,c Q I,x1,i M Q,d O I,c Q K,a R J,e3,e L M,f F B,f T E,f R O,a I M,h M G,l I K,g K E,h L O,o3,x5,d T T,g E M,i L S,h R B]), ([D4,D2,N D I L,A1,X3,A3,G7],[a0,a1,a2,a6,a8,c B E,b2,m0,c B G,a Q M,f O B,i Q K,b T F,b T G,l5,b T J,f R O,f S M,c O Q,h A T,i R L]),
  ([A1,F3,A6,A3,B6],[a4,a0,a3,a1,a2,a6,a8,d5,l I J,l I L,b4,c O F,b0,f4,b3,c B E,a K I,g S G,b6,g S F,f R F,c B G,c K R,c0,d K D,a S F,b M B,l I M,f Q M,e3,d8,x1,i3,d K T,i O J,n7,j B D,f S M,l5]), ([F2,D2,F3,F5,A6,J0,G9,A3,B7],[a4,a0,a3,a1,a2,a6,a8,d5,a9,d O E,o7,d Q M,b4,b K Q,d A I,j6,b2,b3,e3,f O T,b6,e8,j A A,c0,j2,f L Q,f L T,x2,g Q J,g Q K,i2,i T T,d A R,j4,v3,f Q L,h5,f R J,g S A,j I I,d E J]),
  ([D2,G9,G7,F3,A6,A3,B7],[a4,a0,a3,a1,a2,a6,d5,a9,c K L,b4,c O F,j6,c4,d8,l3,b2,b0,g S G,e3,b6,g S F,e8,c0,d K E,b B D,x1,h4,d L D,e I J,f A I,g A O,q7,g0,c E K,c E L,l I Q,g R T,b R L,f Q G,f M D,b D E,c O I,d A O,d D L,l2,b I Q,b D D,g Q K,c S O,g S B,i2,j4,h5,c D L,g S A,b D K,d E G,j A R,f Q D,f Q E,j L O,j L S,f Q R,d E M,j B T,j D Q,i E J,g L Q,e B R]), ([N Q S T,N E R S,E7,B6,M1,M2],[a2,d E M,d L J,h D B,i E L]),
  ([A9,N M R T,D8,F3,G8,I7],[a4,a0,a3,a1,a2,j L S,b4,d K I,h M T,b6,d G A,c0,j J Q,f L Q]), ([V2,M8,Q7,P D E R,G8,A6,D8,I2,R6],[a4,a0,a3,a5,a2,j D F,g8,c S D,i E K,j I J,e O J,f L Q,j L O,d K I]),
  ([G9,F3,B6,A6,A3],[a4,a0,a3,a1,a5,a2,d5,a9,l G G,l I O,a M K,b4,c F D,c4,d8,l3,b0,t4,e3,h M B,l I R,b6,z1,q3,a E R,e M Q,c0,a E Q,n7,x1,h O S,d L A,d L B,d L D,f A I,h S R,q7,g0,u9,i9,d R B,e F D,e F E,h5,l J A,l I T,a J B,d E M,l I S,h M M,e B R,j L O]), ([Y1,F4,E9,J4],[a0,a1,b2,a L R,e Q K,t9,e7,d T A]),
  ([F1,D2,S1,D4,F3,F4],[a0,a1,a6,a F K,d4,g S G,d1,c I I,c I D,i T J,g S E]), ([D2,S1,A6,D4,B7,A3,F3,F4,M1],[a0,a3,a1,a2,a6,c K L,l J E,d4,b2,b0,f4,g S G,d1,z4,c O O,j1,a L R,g I F,i3,e R K,g6,i Q K,o7,f E E,f Q G,h L F,i Q B,a J F,h L O,f7])
]
private def rsD13 : List (List Lit × List Cid) := [
  ([Q8,I2,D4,B0,A7,R5,B3,L4,J4,I0,P A E M],[a0,a3,a1,a2,a9,a O M,f7,b2,m0,e E L,l G O,e E B,a J A,e D E,h L A,g J R,i K F,y1]), ([I2,B3,B6,K6,Q4,I3,M8,J7,B0,O8,F3,R5,A7,D4,L4],[a0,a1,a6,d5,w5,z4,h O T,c F D,c Q B,d4,b2,b0,a K A,j1,c E I,d1,a D J,d S J,e Q K,a D A,l J G,h L M,h L O,h O L,y1,g6,h T B,j F R,z2,e F E,d O G,o0,j J M,j G B,g O J,i T F,d B I]),
  ([B3,R5,G7,F3,A7,A6,B6,B7,I3,M8,O8,D4],[a4,a0,a3,a1,a5,a2,a6,a9,b4,c F D,z5,d4,b2,b0,m0,f4,t4,n7,h M A,b6,d1,z4,z1,d O E,j1,a D B,d S J,e Q K,g I F,a D A,j F M,f E E,b R J,h L E,c Q K,b L M,j I J,l J I,b I B,c J K,d B D,x3,d L G,g O J,h L R,o0,l G O,z2,e D E,g6,g J R,g J S,g K E,g K F,h L O,d G R,o3,x5,v9,d T R,d T T,g I O,i K D,i K E,i L O,c M S,j K F]), ([R5,A7,G7,A6,F3,I3,D4,B6,B7,M8,O8],[a0,a3,a1,a5,a2,a9,c R T,l J J,c F D,z5,d4,b2,b0,a J R,m0,f4,t4,h M T,h O D,d1,z4,h O B,z1,c Q J,i O B,d G F,d S J,e Q K,g I F,j F M,b R J,c Q K,b L M,j I J,d B D,x3,g O E,j J Q,o0,e F E,z2,h S M,g6,j K F,h L O,f E J,f7,d0,a I T,e E E,g B F,c L O,e D J,i L O,g J R,d G R]),
  ([N G K O,K6,F3,I3,A6,M1,G7,Q4,D4],[a1,a5,a2,d I J,d I G,i Q B,h S R,x3,e O A,j J Q,j L S,d G A,h M T]), ([M8,F3,A6,B6,A3],[a0,a3,a1,a5,a2,a6,a9,l I J,l I O,l J B,c F D,n4,z5,d4,b0,m0,f4,t4,g O K,d1,z4,z1,j1,l J D,j F M,j F O,b R J,c Q K,b L M,j I J,l J F,l0,n7,d O E,l J L,l J K,e7,c I D,d R B,v8,d2,h S M,h T B,f7,h L M,h L O,d G R,y1,d T E,i F L,x3,h D L,j K F,c T M]),
  ([F1,F3,D4,G7,A6,B8,E9,B7,A3,F4],[a4,a0,a3,a1,a5,a2,a6,a9,e7,g8,d4,l6,b0,f4,t4,h M B,d2,d1,z4,i M S,f7,c I D,j1,b7,h L M,a M E,b A E,h L S,d G R,t9,b A D,f J R,f K A,o1,d T E,g B R,i Q K,i S L,d S A,a K B,o7,l5,v2,e K J,i3,h S R,h T B,v8,d I J,j I Q,h D L,y1,i F L,g T M,x3,c T M,j K F]), ([Q6,L4,G7,A7,F3,Q2,B8,A0,J4,P A E M,B6,B7],[a0,a3,a1,a5,a2,a6,a9,c R T,b S D,c R Q,d I J,e K J,d L M,a M K,c F D,z5,c Q A,d4,b2,b0,a J R,b J L,m6,b S A,a R G,h T D,j I Q,b Q I,d1,d S J,d M A,z1,c Q K,c Q M,d B D,x3,h S S,h T B,h S T,g O E,h L R,c Q J,o0,l G O,j K F,z2,e D O,e D J,g6,g M F,g J R,h L O,c E A,d G R,x5,v9,d T T,c J E,i L O]),
  ([F3,B6,A6,A3],[a0,a1,a5,a2,a6,l I J,l I O,l J B,l J M,c F D,n4,z5,v1,b2,l6,b0,f4,t4,c R T,g O K,a Q L,z4,z1,l J O,a Q Q,j1,a E K,a L R,w7,g I F,a E J,e R K,e R M,a D I,i Q K,i S L,o7,l5,f D I,f E M,h S R,h T B,b D R,b S D,d I J,j I Q,h L F,l J F,a D A,l J Q,y1,i Q E,h L M,l J G]), ([B8,P I K O,B1,A7,A0,U2],[a4,a0,a3,a1,a2,a8,f D I,b4,b2,b3,b6,w7,f R J,c0,b O I,i M Q]),
  ([D4,P B D M,B1,A5,A0,P F K M,M1,D0,J7,I2,K4,Q4,A3,S2,I5],[a0,a7,a1,a5,a2,a6,a8,a9,z4,y1,i O K,d4,b2,b0,v4,b3,v5,e M L,f T R,d1,f A Q,g Q R,d O E,e7,f Q S,c Q S,d M O,i Q E,f R L,i E Q,e R G,f J O,d E M,a M D,h8,c E Q,g6,g A D,g0,e B R,h5,g M A,h D R]), ([N Q S T,K7,D1,B1,P B D M,E7,A0,N D J M,M1,L3],[a2,a8,d E M,d Q A,b3,h D E,h D R,i E O,g M A,e B R]),
  ([K7,S2,N F I K,J7,Q2,N O R T,D1,B1,P B D M,E7,A0,N D J M,M1,L3],[a4,a0,a3,a7,l K A,b4,d O L,j K F,b6,f R L,d A T,c0,i O Q]), ([I5,Q2,J7,A3,B1,A0,M1,G1,P F K M,D0,I2,P D K M,P I K O,N D K L,A7,E9],[a4,a0,a3,a1,a2,a8,a9,b Q Q,a T A,a O F,b4,b2,b0,b3,v5,l J S,j G S,b6,b I I,c J S,d G L,c0,b O F,b O L,e Q F,i M Q,e Q Q,e Q S,e I Q,e S O,f A Q,f R D,i Q F,j4,c D Q,a F T,l J T,j6,c E O,c J A,d8,e8,g A D,g A M,g0,e A T,c E D,h5,g I D,l K B,a S S,f Q S,f S M,d O E]),
  ([Q2,M1,G1,I2,A7,J7,A3,D0,N D K L,E9,G7],[a4,a0,a3,a7,a1,a5,a2,a9,c R B,d D O,d L D,d O I,b4,f3,b2,b0,b6,e M L,v5,c0,a O G,b D A,l K D,a L R,w7,i3,e R G,e R K,a G R,d8,i Q J,a G Q,i Q E,a I M,f B S,f F B,d O E]), ([D4,B7,B3,Y9,I5],[a2,a6,a8,j1,i Q I,b3,o7,f Q S])
]
private def rsD14 : List (List Lit × List Cid) := [
  ([Q1,R6,E7,A6,M8,X0,N B E M,D8,U4],[a0,a3,a2,g G Q,b K Q,c S D,c O K,d9,f L Q,f Q L,j I I,d E J]), ([A0,B3,P B D K,E7,D1,M1,G1,K9,A6,G2,N B E M,U4,A5,R3,Y9,I5,P J Q R,Y1],[a4,a0,a3,a1,a2,a6,a8,a S S,b4,v1,e I J,b3,b6,a D R,a S A,f R J,c0,f R O,l K F,z9,c F I,c D L,f M A,l K G,y9,j A A,o7,f Q G,d L A,f S K,i F A,d E M,e B R,h D O,g L S]),
  ([B7,R6,B2,B3,D2,E3,I2,A6],[a2,a6,a9,n2,d Q M,j B A,f Q G,f Q K,d A O,d L B,l5,g Q K,j L O,j A R,f Q D]), ([R6,B2,I5,G7,A3,R5,B3,D2,E3,I2,A6],[a2,a8,l K J,b3,c B E,f R F,d L A,i O M]),
  ([B3,K9,Y9,I5,G7,A3,R5,E3,I2,A6,P B D K,E7,D1,M1,G1,U4,A5,R3],[a4,a0,a3,a5,a2,a8,a9,i R D,i R M,e A S,b4,e M K,b3,f O T,b6,l K I,c0,l K K,i M Q,i Q F,f Q S,b R Q]), ([M1,R5,I2,A3,D0,A6,A7,B6],[a4,a0,a3,a7,a1,a5,a2,a9,l I G,l J R,a M K,b4,n4,d4,b2,b0,m0,f4,f O T,f3,i4,b6,d1,e M L,v5,l K E,c0,w0,e I A,e I J,e R E,f A I,f J G,b M F,j4,a M B,c E Q,c J B,g6,e Q Q,c D Q,g A D,g A M,g0,i3,e A T,o0,h5,i R D,g O G,b O L,c E D,e F T,l K L,b Q M,c J O,d D I,d G F,d K I,d M Q,a F T,g I D,d A O,f M A,i S K,c F I,e G A,y1,l J T,j G L]),
  ([K7,B2,S2,I2,D0,K9,N B E M,U4,G8,G2],[a4,a0,a3,a1,a2,d I A,d K I,d M Q,b Q M,b4,n6,d4,v1,b0,g I D,d F Q,b6,g I A,d1,d A O,e I J,c0,c F Q,a D R,f M A,i S K,c F I,e K T,y1,j G L]), ([B2,K9,Y9,G7,A3,R5,D2,E3,I2,A6,S2,D0,N B E M,U4],[a4,a0,a3,a1,a2,a8,a9,d Q K,b4,n6,b0,b3,f O T,v5,b6,g G T,l K O,c0,l K K,i M Q,i Q F,f Q S,b R Q]),
  ([P I K O,D1,A0,J3,A7,I5,K9],[a4,a0,a3,a1,a2,a8,b4,b2,b3,b6,c0,i M Q,i S K,i E M,g L O,e B R]), ([R5,A7,I2,A6,A3,D0,B6],[a4,a0,a3,a7,a1,a5,a2,a8,a9,l I G,l J R,l K M,b4,z5,d4,b2,b0,m0,b3,f3,j E E,b6,j B M,j I Q,d1,e M L,v5,c0,b O B,b F S,w0,e I J,e R E,f A I,f J G,j I A,b E L,e Q T,b M F,j4,c E Q,c J B,g6,e Q Q,g A D,g A M,g0,i3,e A T,o0,i R A,f G F,c E D,l K Q,f M S,f R J,l K R,j D Q,j I J,j D F,i E I,e B R,g L O,g M B,i S J,d A K]),
  ([Q4,E7,I2,M4,U4,K9,P B D K,D1,A0,G1,B3,R6],[d A O,d L A,f S K,i F A,e B R,g L T,g M B,h D Q,j D Q,d E M]), ([F5,D1,P B D K,A0,A6,N G K O,R6,A7,N B E M,A3,U4,J6,N I J M,I2,K9,G1,B3],[a0,a1,a2,a6,a8,a9,w0,a S S,v1,b2,e I J,b3,f O T,f Q R,f S M,a D R,j4,h5,l K T,f Q G,o7,i T T,j A A,v3,h0,b O L,f R J,g G L,e Q S,g S Q,i Q I,c D L,c F I,l K G]),
  ([I6,P B F G,N B E M,G8],[a0,a3,a1,a6,d8,d4,i M S,d1,g I A,g6]), ([U4,N B E M,G8,P B D K,A0,A6,N G K O,R6,A7,A3,N I J M,I2,K9,G1,B3],[a4,a0,a3,a1,a2,a6,b I G,b K Q,d F F,n6,b2,b0,f A I,q4,g5,l L B,g F J,g0,l L A,g A D,c E O,c E Q,i M S,g G L]),
  ([A8,N B F I,B6,A5,B4,J0],[a0,a1,b0,g A O,g0,a B A,o0,c E D,g O J]), ([I6,B3,A3,D0,I5,B7,U5],[a3,c L G,d8,f J R,l K F,b F L])
]
private def rsD15 : List (List Lit × List Cid) := [
  ([B3,I5,A6,R6,A7,A3,I2,B6,D0,A0],[a4,a0,a3,a1,a2,a6,a9,l I B,l J R,l K S,a M K,d F F,g2,b2,f O O,d L D,a S S,i4,b F Q,b I G,e I J,f A I,f S M,q4,j4,y6,g F J,l L F,b E D,c D Q,l L E,l L D,e A S,f B S,o3,g A D,o7,c E O,f M G]), ([J4,B4,L1,B1,G1,A7],[a0,a3,a1,a5,b2,b0,e M L,w7,i3,e A T,c E J,g A B]),
  ([I6,I5,D0,A3,U5,I2],[a3,a2,a8,d8,b3,i O K,i Q E,f R F,l L F]), ([D4,B3,I2,A6,A7,A3,B6,D0],[a0,a1,a2,a6,a8,b T Q,l I G,l J R,l K S,l6,b E R,b3,d I J,i Q B,b7,b E M,f A I,f Q G,f K F,o1,l L I,i O K,l L G,f R F,d Q M]),
  ([B3,A7,I2,A6,A3,B6,D0],[a4,a0,a3,a1,a5,a2,a6,a8,d5,l I G,l J R,l K S,l L K,b4,d A I,b0,b3,e M K,d I J,j6,e3,d8,b6,e I J,e8,i3,c0,g A O,f M A,c E K,l L G,g Q J,l5,l K J,f R F,f S J,i T T,b T F]), ([A7,D0,A6,A3,B6,I2],[a3,a7,a5,a2,a9,l I G,l J R,l K S,l L L,f O T,f3,b Q M,e M L,v5,c T J,i Q B,d I A,d8,g Q G]),
  ([K7,A8,I2,B1,F1,D2,J7,I5],[a4,a0,a3,a7,a1,a5,a2,a9,d G F,b4,d O L,d4,b0,v5,b O I,b6,d1,c Q S,d K I,b O F,c0,c I D,f F L,x2,a M D,e7,i2,y1,i Q E,i E Q,h J D,d R O]), ([D4,A8,B3,I5,U8,A3,F1,I2,B6],[a0,a1,a2,a8,i O K,b0,b3,v3,f R F,b O L,l K F,f F M]),
  ([B7,D1,I2,U4,K9,G1,B3,R6,F5,N D K L,E9,E2,M2,A6,G4,E3,D2],[a3,a2,a8,w0,o7,l K J,b3,e K A,f Q G,f Q R,f Q S,b I Q,c S O,g T G,g B R,h5,c D Q,l K T]), ([A8,I5,I2,A6,F1,A3,B6],[a4,a0,a3,a7,a1,a5,a2,a6,a9,a F D,l I J,l J R,a M K,b4,n4,g O I,b0,f4,f O T,f3,i4,b6,a T A,e M L,v5,c0,a T E,l L O,a S S,l L Q,e8,c4,i2,c J A,j2,x2,b I I,b I J,j A A,d L D,e I J,f A I,g A M,q7,c E D,l L R,f S J,f S M,b T F,l5]),
  ([I5,D0,A3,I2,A6,B6],[a0,a3,a7,a1,a2,a6,a9,l I J,l L M,d4,f3,l L S,d1,v5,d8,l L J,g6,i M S,f J O,b A O]), ([D0,I2,A3,A6,B6],[a0,a3,a7,a1,a5,a6,l I J,l J R,l L M,l L T,n4,g2,b0,f3,g F T,b A E,e M L,t9,f J O,f J R,i3,a K Q,d8,a K O,i Q E,i Q K,e7,a S S,g B R,e K A,e K I,o7]),
  ([J4,P F M O,Q4,I2,D4,A3,P F M Q,B1,A7],[a0,a1,b2,a L R,g I F,e R G,f E L,i Q E,d O E,f E E]), ([I2,B6,A6,A3],[a0,a3,a7,a1,a5,a2,a6,a8,a9,l I J,l J R,l M A,c F D,b2,t4,b3,f3,f7,c R E,z1,e M L,v5,a J A,d2,g O K,i O B,a J F,h L B,e7,h L F,h M G,h Q R,b D S,e E J,h O G,l M B,j1,b O I,h O I,h S D,b O F,d M O,e E K,e Q Q,i L L,y1]),
  ([P F G M,P G M O,Q6,I7,D1,P E F R,I0,B1],[a4,a0,a3,a1,a5,a2,a9,b A S,f S S,f D M,f F Q,f J O,i K G,g8,m0,v5,b A R,c E B,a K Q,x5,f7,d I A,e B T,a K O,e A A,e A I,e A J,d Q Q,i L J,i M F,e7,j I A,g I G,x3,i M I,j J I,h M I,c M S]), ([P G M O,Q4,I5,G7,A7,Q6,Q1,B6,P D K M,I7,G1],[a4,a0,a3,a7,a1,a5,a2,a6,a8,a9,c B D,b4,c F D,z5,l3,f3,d4,b2,v4,b3,m6,b6,j1,e R G,v5,d1,z1,b E G,e I Q,f A Q,f Q S,h S D,a M D,j4,d D I,c E Q,g A D,e A T,l M E,h8,g6,l L E,g I D,g I E,d A O,d B D,d B E,j I A,j I Q,j J E,i S K,l K R,e G A,j G K])
]
private def rsD16 : List (List Lit × List Cid) := [
  ([A8,Q4,I5,G7,A7,Q6,Q1,B6,D2],[a4,a0,a3,a7,a1,a2,a6,a8,a9,b4,z5,l3,f3,d4,b2,b0,b3,b6,j1,v5,d1,b E G,e I Q,f A Q,i M S,j4,g0,g Q G,o0,c F Q,g O J,g Q K,q7,d B D,d B E,d A O,j I A,j I Q,j J E,i S K,l K R,e K T,j G K]), ([B2,L9,K4,A7,P D G M,Q6,N Q R T,G7],[a4,a0,a3,a7,a1,a2,a6,a8,a9,c B Q,l5,d Q K,d I T,l3,g2,b3,c B M,v5,f S Q,f M I,i S L,e I Q,f A Q,h S D,u2,i M S,e R M,y6,d O D,o3,e R B,f J D,c E Q,c F G,x5,a D K,e A I,g B D,i L K]),
  ([Q8,I7,G8,Q6,K4,P J O R,Y2,P E F R,A0,J0],[a4,a0,a3,a1,a5,a2,a6,a9,b L D,a G B,g8,a O M,c F G,x5,f7,c R E,m0,f4,g F A,j3,a D K,a D L,e G T,d Q Q,e L T,i M S,z4,f R M,a J I,o3,g E T,h K S,d M R,e7,b B T,i L K,i M G,e A T,e A A,j I A,g G L,x3,i M I,j J I,h M I,c M S]), ([K7,A7,G1,Q6,G7,I5,B6,G2],[a0,a3,a7,a1,a5,a2,a8,a9,d G F,b Q M,z5,d O L,d O M,f3,d4,g2,l6,b3,b I D,c B E,b O I,e M L,v5,d1,e I Q,f A Q,f R D,h S D,d L G,b O F,c Q S,d D I,d I A,d K I,y6,c B I,l M F,l M G,c O E,c E J,g6,l M I,f R J,l M J,b7,f J D,f J J,f K O,j I J,b B O,x3,o1,g A B,e A T,g G L,c M O,c M S,f J G,j K F]),
  ([A7,I5,A3,G1,Q6,G7,B6],[a3,a2,a6,a8,a9,l3,b J L,b3,f O T,j1,l M K,b O E,f Q S,f R F,d M A]), ([A9,R5,K4,K5,A2,G8,N O R T,N F G K,N D J O,J7,I7],[a5,a2,a8,f R L,b3,h D L,c T M,j J I,j K F,i G O,h J B,d R Q]),
  ([K7,A2,K5,K4,G7,Q6,N F G K,N D J O,J7,G2],[a4,a0,a7,a5,a2,a8,a K D,b Q M,c T G,g8,d O L,f3,b3,c T J,h A A,f R D,l M M,x3,j I A,j I Q,i E M,h J B,d R O]), ([I5,G7,A3,Q6,J7,G1,B6],[a0,a3,a7,a1,a5,a2,a6,a8,a9,l M L,n4,l3,f3,d4,l6,b0,b3,f O T,g O K,j1,e M L,v5,d1,e7,b O I,e I Q,i M S,c I D,d2,b O F,b O L,f7,d T E,b7,f I S,f K O,g O Q,g A K,v2,g Q G,l M O,b O E,l K F,f R F]),
  ([A1,G7,A3,G1,G4],[a7,c B E,c B G,d O L,b T F,a S S,l5,f S M]), ([K9,V1,B1,G1,A7,A6,J4],[a0,a2,f K G,f A I,o1,l L I]),
  ([D0,A9,B1,G1,A7,I1,J4,A6,D6,P J L Q,L8],[a0,a3,a1,a5,a2,b2,l6,b0,e M L,w7,b7,e G M,i3,e A T,f D D,f K L,l M S,c E J,a B E,j K F,c E E,d G A,f A K,q5,g A B,o1]), ([M1,A7,A6,B1,G1,I1,J4,D6,Q6],[a4,a0,a3,a1,a2,x3,b4,b F D,g2,b2,d J S,w7,l M T,e A T,f D D,a O M,j3,o3,y6,f A I,f A K,j K F,d G A]),
  ([A7,G1,A6,J4,G7,I1,D6,Q6],[a4,a0,a3,a7,a1,a2,c R L,g8,f3,g2,b2,l O A,w7,j I Q,e A T,f A I,l M S,y6,a Q B,o3,j3]), ([B6,A6,A3],[a0,a3,a7,a1,a5,a2,a6,l I J,l J R,w9,n4,z5,b2,l6,b0,f4,f3,v0,l3,b I D,l M Q,e M L,l M R,g O K,a L R,b A E,i3,d L G,d L M,t9,b A D,v2,l O B,e7,d S A,g B R,d2,o1,e K F,f7,b7,f K G,f K J,j I Q,c Q J,x3,j K F]),
  ([A9,I7,A2,B1,G1,L4,B9,Q2,S6],[f S K,j K F,e K F,f L E,g B Q,c L T]), ([A4,R7,A2,B9,G1,B1,L4],[a6,e K E,f L D,g B Q,g S L])
]
private def rsD17 : List (List Lit × List Cid) := [
  ([Q6,A2,B1,G1,L4,B9,Q2,S1,Q9,A3,G4,N B D I],[a4,a0,a3,a1,a5,c I G,g8,l6,d Q O,l O F,b I D,f7,j I Q,l M R,b7,x3,d L G,f K J,d G A,b R R,l O E]), ([G7,B9,P D I K,A2,L4,B3,G1,G4,Q2,A3],[a0,a1,d I J,d M I,l M R,b2,l O D,o7,a L L,e K A,f K T,g B Q,g S K]),
  ([B1,Q2,G1,A6,A3,F1,J4],[a4,a0,a3,a1,a5,a T A,l O D,g8,c I B,l6,b0,e M L,a T E,a L M,a M F,b A E,i3,b A D,a K Q,v2,d8,a K O,a F K,e7,d R K,d S A,d2,h E T,o1,f7,g O L,b Q F,b7,f J O,f K I,l O G,i Q B,i Q E,l O I,e K E,f L D,g B Q,g S K]), ([D5,B9,F0,A2,P E F O,L4,A3,Q9,D7,M5],[a0,a3,a1,a5,b T Q,d M K,j F G,l6,d Q O,i J G,f7,d S E,b7,h B M,f K K,f L G,h T J,b S G,d O J,d G D,e K L,f L K,g D I,h G G]),
  ([A2,D7,G1,A3,A6,J4],[a4,a0,a3,a1,a5,a9,b T Q,l O D,g8,d4,b F D,b2,l6,b0,j7,d2,d S O,d1,i3,f7,g O L,g R B,v2,d8,g6,b7,f I O,a F G,f J A,c J D,z3,f K I,l O K,j8,i O B,d L M,d L O,j I E,j K I,e K G,f L F,g B Q,c L T]), ([A1,A5,A3,F0,J4,Y9,B0,M5,N M O S,G8],[a4,a0,a3,a1,h7,j F I,j I E,i8,b0,j8,j I B,g3,i R L,c4,w4,g B O,g L E,h1]),
  ([D7,F1,A3,J4,A6,G1],[a4,a0,a3,a7,a1,a5,a2,b T T,l O D,l O L,c O F,g8,f3,b0,t4,e7,a J O,a K O,a J I,a I R,a K Q,f7,f F F,i3,b L B,e M M,e M O,e M Q,z3,h O L,l O M,d L M,n2,h O T,j J J,c4,d G D,w4,g A G,g M I,g D F,e D R]), ([F1,J4,A6,G1,A3],[a0,a3,a1,a5,a2,l O D,l O O,l6,b0,e M L,l O J,i3,e G D,h S B,a K Q,c E J,a K O,a D D,e7,c F T,d Q Q,f K G,f7,b7]),
  ([B1,B7,A6,G1,J4,A7,K7,F4,P D G M],[a4,a0,a3,a1,a5,b T R,e R G,b4,g8,g2,b0,e M L,l O D,b6,o6,i3,c M D,e S E,l G I,d8,i Q D,j I Q,i Q E,d L G,d L M,l O A]), ([I6,A4,A0,B0,F0,N F O Q,A7,A5,I2,W4,X8],[a4,a0,a3,a1,a2,d5,b4,a K Q,d8,g2,b6,h Q L,i O B,o6,c L J,c E I,h M K,g L L,l B L,a I O,f7,e D R,g D E]),
  ([B7,J4,F0,G1,A7,A6],[a4,a0,a1,a5,a M R,d F F,g8,d J D,a L M,b F D,g2,b2,b0,a M Q,a F M,a M E,d S M,e R A,g G L,o6,e Q I,a G A,a G R,e S D,g J M,g K B,d O E,e T E,f B S,d J T,e Q E,l O R,d M K,z3,d L M,n2,e T L,f D K,f E Q,f2,a T J,b E B,l O S,z2,i3,h J Q,o0,e M O,h F L,j F T,j J F,j J J,d B I,d G D,i T G,g M I,c E O,e D R,g B J,a B L]), ([A8,J4,F0,A3,A5,A1,M5,B0,G8,G1,N D O Q],[a0,a1,a5,b0,i3,h F J,e M M,l O M]),
  ([J4,G1,A6,A3],[a4,a0,a3,a1,d5,l O D,l O Q,d A I,g8,b F D,g2,b2,a L M,l O T,o6,d S J,e Q I,g G G,w7,e R A,e R D,e S D,e T K,f D F,j J A,b Q F,a S S,l M R,a O I,d J T,d M J,f D B,h7,l Q A,a F E,c E J,d8,l B F,a B O,c E I,e G O,j3]), ([I6,A5,A3,F0,A4,I5],[a4,a0,a3,a1,a6,a9,g8,i8,a K Q,d8,g2,x8,a K O,j1,e7,f I K,o6,e R R,e S Q,e S R,e S S,z3,j I B,i O K,w6,d L M,g3,j L Q]),
  ([A7,B2,A3,F0,I5,A1,D7,K4],[a4,a0,a1,a9,c A O,b T Q,j S L,i8,a L M,g2,x8,c A L,o6,e R R,e S Q,e T B,d I A,j I B,j I E,g3,j8,i Q T,g L E,c E O,h1,g B K]), ([K1,B0,F0,G1,M2,E2,A1,D7,K4,A5],[a0,a3,a1,a5,a2,a9,f S J,c S E,b0,x8,m6,w4,g A G,e R R,e S Q,d K I,j I E,x2,j8,g D F,g L L,m4])
]
private def rsD18 : List (List Lit × List Cid) := [
  ([B0,A1,G1,I5,F0,A5,A3,A4],[a4,a0,a3,a7,a5,a2,a6,a8,a9,h7,f S J,l Q D,b4,i8,v4,b3,x8,d G F,b6,f R F,f I K,c0,l Q E,i O J,a F D,e7,o0,l Q F,a E E,c4,c F O,g Q R,g T S,i O K,f I A,e M M,f1,b J S,u2,g3,e O F,j I B,i D I,e M G,g O E]), ([A1,A5,F0,I5,A4,G1,A3],[a0,a3,a1,a6,a9,l Q G,b0,x8,b T T,f D B,f I K,g G R,j1,w4,c4]),
  ([B1,B7,Q2,I5,G1,A4],[a4,a0,a3,a2,a6,a8,f S L,b4,b3,n2,b6,f R B,c0,j1,i M Q,l3,j B A]), ([G9,A8,G1,A4,F0,B7,D7,K4,A6,A5],[a4,a0,a3,a1,a5,a2,a8,d5,a9,c B F,b4,g8,j6,c4,b0,t4,b3,e3,x8,b6,e8,w4,g A G,f Q T,c0,e R R,e S R,g J E,d K I,z3,e T Q,n2,f D K,j J J,h T K,d G D,d B A,g M I,e D R,a B J,g D F,f T S,g Q K,c E K]),
  ([E9,B7,I5,D4,D7,A3,F0],[a4,a0,a9,g8,x8,e R R,e S S,z3,i O K,d L M]), ([A5,A4,A3,G1,A6],[a4,a0,a7,a1,a5,a2,a6,a8,l I J,l Q B,c O F,d A I,g8,g2,b2,t4,f Q K,v4,l Q D,l Q I,a J O,a K R,l Q J,d G G,l Q K,l Q L,a F I,o6,g A A,o0,e7,a J I,g Q R,g T S,e M Q,e O E,h O T,f1,d L M,h T S,z3,g O E,e M G]),
  ([W0,A0,N E O T,D2,V5,K6,N A D G,U1],[a4,a0,c E R,d A B,g8,h F Q,j I J,i G B]), ([Y1,Q6,S6,K6,N E O T,P D J M,N D O S],[a4,a0,a2,a8,t5,g8,b3,j I J,i F T,x3,j J Q]),
  ([E1,W3,B7,I5,D2,O1,D4,A2,A3,A4,F0],[a4,a0,a3,a7,a1,a5,a2,a8,a9,b F I,g8,i8,v1,l6,d2,a K E,b3,x8,e G B,f I E,h A B,d1,f7,a M M,a D F,u2,a E S,d R G,d R J,b E F,b7,h3,d T L,w8,h T O,h T R,i F S,f K E,i O J,i O K,a L A,d L G,d L M,a F J,h J R,h T S,v2,d3,g O D,l Q Q,i R B,i R E,d M D,j K S,l Q O,d7]), ([D4,B7,A4,A3,I5,A2,D7,D2,F0,F1],[a4,a0,a7,a5,a2,a8,a9,g8,d I L,d L L,b3,x8,g Q R,c I A,l Q R,z3,d L M,n2,i O K,h J J,h T R,d R Q,i G T]),
  ([B7,D7,A2,A4,F0,D2,F1,A3,I5],[a4,a0,a3,a5,a2,a9,b T Q,l Q S,b4,i2,l3,b6,c0,x2,d K I,h A B,d R G,d R J,h T O,i F S,y9,j A S,n2,i G B,j E K,h F O,c T A]), ([E2,A1,D2,A3,A2,F0,D7],[a4,a0,a3,a5,a2,a9,b T Q,b4,b6,c0,x2,d K I,h A B,d R I,i B S,i D L,j D E,h A S,c S S]),
  ([E1,O1,I5,D2,A2,F1,F0,W9,B2,D4,A1,A3],[a0,a3,a7,a1,a5,a2,a8,a9,b F I,v1,l6,d2,d Q R,a K E,b3,x8,e G B,f I E,h A B,f7,f R F,a M M,a D F,j L G,d R I,b7,i O K,h3,d G E,i D L,l E E,f K E,d L O,h B E,h B F,a L A,d D A,c F E,a F J,i D K,l D S,i D B,v2,i T A,g O A,c E S,d A A,h A Q]), ([D7,A2,A3,D2,I5,F1,F0,W9,A4],[a4,a0,a7,a1,a5,a2,a8,a9,b T Q,b T T,d G G,l Q T,g8,i8,d I L,a L M,b3,x8,f I F,h7,l R A,f R F,b Q M,i2,i O K,l R B,z3,w6,d L O,g3,j I B,l D R,h K L,h B A,d R R,i I J]),
  ([A4,G1,A6,A3],[a4,a0,a3,a7,a1,a5,a2,a9,l I J,l Q B,l Q M,b4,i8,g2,f Q K,x8,j7,d S O,b6,b Q G,o6,c0,b S O,l R D,f I K,i E G,l Q J,d G F,i M Q,d R L,f S J,h E T,d K T]), ([A1,G1,A3,A6],[a4,a0,a3,a2,a6,a8,l Q B,l R E,b4,b3,f S B,l M R,b6,f R F,j A A,c0,i T T,b E K,b E D])
]
private def rsD19 : List (List Lit × List Cid) := [
  ([G9,A0,G1,A6,F0,Q4,G7,N D E O,I2,F1,I5],[a4,a0,a3,a7,a1,a5,a2,a K G,i2,b4,c4,d8,f3,b0,f4,t4,b6,l L O,g A G,c0,g T R,d L A,d L D,i F A,h J F,e F L]), ([D4,N D E O,F0,B1,F1,D2,J7,I5,A2,B0],[a4,a0,a3,a1,a5,a2,a6,a8,a9,g8,l6,b0,d2,j1,b3,x8,f I D,f7,b O I,f Q S,h J I,b7,b O F,d D I,d M O,d R O,d R Q,f K O,f I R,i E M,i E Q,i G O,b B O,j I A,y1,x3,i G S,j J I,h B L,d3]),
  ([A2,B7,A6,I5,G1,F0,G7,U8],[a4,a0,a3,a7,a1,a5,a2,d S Q,b4,f3,g2,j7,d R K,f4,b6,a T A,o6,h E T,c0,a S T,d O E,d R G,l R I,i2,d8,l3,a K O,g T R,l L O,l R G,l K J]), ([E2,G1,F0,B7,A5,G8,G2,D2],[a4,a0,a3,a7,a1,a6,a9,b4,b0,v4,b6,g Q R,c0,c4,x2,w4,d K I,j A A,g G R,o7,f B S]),
  ([G1,A6,A3],[a4,a0,a3,a7,a1,a5,a2,a9,l O D,l Q B,l R E,l R F,b4,g2,f O T,x8,f3,b6,a T A,e M L,f I D,c0,a T E,l R J,l R K,e7,o6,e S E,e S O,d L D,i M Q]), ([I5,A5,A6,F0,B7,M5],[a4,a0,a3,a6,c T D,d G G,b4,j1,b6,c4,l3,c0,w4,i M Q,e S E,g K B,d L D,j B A,f F A,n2]),
  ([G9,B1,A6,F0,F3,A5,J4],[a4,a0,a3,a1,d5,b4,c4,b0,e3,b6,w4,g B O,c0,e S E,g K B,x1,w2,d L D]), ([A4,W3,A7,B1,I0,F3,B7,A6,P D J O,P B M O,P B F M],[a0,a1,a2,f F A,f E I,g2,d M D,h L F,o6,l F B,e T G,i R I]),
  ([S2,Q2,F0,E9,P D J O,B7,G7,D4,W4],[a4,a0,a1,d G R,y1,g8,i8,e T I,d L M,j I Q,b Q I,x3,e S G,j K F,d G A]), ([S0,O9,A6,I0,B1,P B F M,P B M O],[a2,f E J,e D J,h L F,g B F]),
  ([Q6,E9,F0,Q2,N O R T,B7,M1],[a4,a0,a1,d L M,x3,i8,j K F,b Q I,d G A,e S G]), ([B1,A5,B0,F0,B7,F3,A6],[a4,a0,a3,a1,a5,a2,a6,d5,a M R,g S I,c O F,g8,g2,b2,l6,b0,f4,t4,g R D,z4,a J O,a Q Q,l R M,l R O,h M A,a J I,c E I,c K E,e7,a D B,o6,g I F,a D A,e S E,e T E,g K B,l R Q,d I J,j I Q,l R R,h L M,f7,l R S,l R T,i Q E,f E E,l J G,h L D]),
  ([A5,B7,A3,A6],[a4,a0,a3,a1,a5,a2,a9,l O D,l R L,g8,l6,b0,f4,t4,g S I,h M B,z4,e M Q,l R M,n7,d O E,l S A,b T Q,z3,h M Q,h M T,d E K,d L M,d G T,i O B,h R L,d8,h A L,z2,h5]), ([D7,A2,I3,A6,B0,B7,F3],[a4,a0,a1,a5,a2,a9,c A A,g8,g2,a A T,h M B,h M T,q2,z3,y6,d L M,n2,i O B,l D E,f8]),
  ([G9,A2,N E M T,N K O T,B1,B7,Q2,F3,F1],[a4,a0,a3,a5,d5,i2,b4,l3,e3,b6,c0,x1,d L D,j B A,n2,e L L,i F Q,j E L,g D Q,c T A,h F S]), ([A4,A2,U1,B1,B7,I3,J4,F4,W3,N I J O,F1,S2,D6,J7],[a5,d R D,v8,i B K,d G S,i R I,i R J,c A J,d M D,c I E,l I A,e L L,i F Q,d7,g D Q,h G A])
]
private def rsD20 : List (List Lit × List Cid) := [
  ([B7,A6,A3],[a4,a0,a3,a1,a5,a2,a6,a9,l O D,l R L,l S B,b4,c R L,g8,g2,l6,b0,f4,g S I,d S O,d2,b6,a Q T,z4,a E R,y3,d R B,v8,o6,f7,c0,n7,h S R,i F F,b7,h L M,d O E,h L S,h S O,h T B,l S D,c S O,i O Q,b1,q8,b E E,b E Q,d L G,h A K,j1,y1,h L Q,h S S,c I A,d L M,d3,l S F,d G R,j I Q,i F L,x3,j K F]), ([G7,A2,F0,A1,N E M T,A3,S1,Q2],[a1,a5,b S A,d O I,d G D,e L M,i F R,g E K,h G F]),
  ([A0,J4,A8,N D M O,K5,A2,J7,F3,Q4,L4,A1,N E M T,A3],[a5,h7,i F R,e L M,d I F,g E K,h A F,j M K,h G D,j K E,c T O]), ([I1,G3,S2,F1,J7,N E M T,G6,R0,S1,I8,A1,N E M S],[i F O,j K I,h A Q,i F M,c I F,i T E]),
  ([D4,A2,A1,F0,N D M O,F1,J7,N E M T,R0,S1,N E M S,Q4,A8,F3,A3,X5],[a4,a0,a1,a5,a6,a8,a9,z4,d J K,g8,i8,a L M,c I B,b0,d2,d Q S,j1,j J D,a K R,h A E,g O O,h A I,i R G,l S J,g3,j I M,i B J,d G M,y1,i B R,d L O,l S K,d D A,h B L,h E A,g D Q,e L K]), ([A2,B1,A6,A3],[a4,a0,a3,a1,a5,a2,a6,a9,l O D,l R L,l S G,b4,c R L,g8,g2,l6,d2,f4,d S O,g S I,b6,f7,a Q T,o6,a E R,y3,d R B,d R D,v8,c0,b7,b1,n7,h S R,i B D,i B E,h L S,j J A,l S I,c J D,i B B,i B K,a F G,n9,v2,b E Q,h A G,d A A,l S L,i2,h A J,d K T,j D J,i B R,c S S,h B I,h D S,g D Q,e L K]),
  ([D8,B1,F0,A1,A6,A5,Q2,Q4,F3],[a4,a0,a3,a1,a2,a6,b4,b0,f4,h M A,b6,z4,c4,l R O,c0,w4,d G F,x1,g K B,d K T,f E S]), ([B0,I0,P A E M,F3,A6,E4,B1,P B F M,P B M O,D4,A1],[a1,a2,a6,c B G,f E S,f4,c B E,h M T,z4,w2,f E I,i O B,d G F,d0,e5,l G O,h L R]),
  ([B1,A6,A3],[a4,a0,a3,a1,a5,a2,a6,d5,l O D,l R L,l S G,l S M,c O F,d4,g2,b2,b0,f4,t4,g S I,c A O,d1,z4,a J O,e M Q,c A L,n7,e M T,h S R,l S O,a J I,c E I,e3,e7,a D B,j1,o6,a D A,g I F,l G L,g K B,f E L,l S Q,b R M,c A B,d I F,j8,a I M,h M G,h1,g B F,g B O,f7,c F Q,h L O]), ([A5,D4,A3,A6],[a4,a0,a1,a5,a2,a6,d5,a9,l O D,l R L,l S B,l S R,c O F,g8,d4,l6,f4,t4,g R D,h M A,h M B,b T Q,b T T,z4,a J O,a Q Q,c E I,z3,h M Q,h7,d G F,a J I,i Q E,d G E,l O M,e7,e5,h O A,l A M,g O B,o0]),
  ([D4,A6,A3],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l O D,l R L,l S G,l S R,l S S,g8,g2,b0,f4,b E R,g R D,g S I,h M B,b T Q,b T T,h R J,d Q S,d S O,d2,b E Q,a Q Q,d R D,v8,z3,h M T,h7,i Q M,o6,f7,i Q E,i B E,j8,g3,h L M,h L Q,d L O,d A A,l S K]), ([A6,A3],[a4,a0,a3,a5,a2,d5,l O D,l R L,l S G,l S R,l S T,b4,c O F,c R L,t4,g S I,b T Q,e3,l3,b6,a J O,h M O,h M S,c0,c S S,a J Q,a Q S,x1,a J T,j D J,e S F,i B E,c D O,d R D]),
  ([N M S T,F0,E9,M2,A3,F2,J2,N D M Q],[a4,a0,a3,a1,a6,a9,l T A,d I T,e S A,e4,j J R,j6,c T T,h F I,d Q E,c A Q,j K B,c A R,j8,d L J,e S I]), ([P B M Q,N E M S,J2,L7,A3,A1],[a0,a3,a1,a5,a2,a6,a8,a9,l T A,h1,f F B,b0,m6,q0,e4,l5,j6,c4,i B O,c T R,g A G,g R R,g B G]),
  ([F0,I3,E9,A1,A3,N D M Q,N I J Q,X3,J2,M2],[a4,a3,a1,a5,a2,a6,a9,l T A,m6,e S A,e S B,b F G,d F Q,e4,j J B,j6,c S J,d G M,l T B,e O B,i B L,j A O,c T R,l T D,g R J,h F I,g L E,g L F,i B J,j8,d G B,d Q F,j L B,b S J,l5,e S K,i B K,j B K,h I F,d7]), ([B6,M2,A1,O6,J2,R0],[a3,a1,a2,a6,g T D,h D D,e4,f Q M,j6,j B D,c T R])
]
private def rsD21 : List (List Lit × List Cid) := [
  ([F1,A1,R0,A3,A5],[a4,a0,a3,a1,a5,a2,a6,a8,a9,l T A,e7,c D K,b4,d A I,b0,b3,m6,e4,a K O,b6,f R F,h A M,c4,c0,h D I,w4,a F S,e T K,h F E,h F G,l T F,g G R,l T E,f D F,h B B]), ([D2,F0,A1,A3,A5],[a4,a0,a3,a1,a2,a6,a8,d5,a9,c A O,l T A,v1,b2,b0,a K E,b3,f S B,x8,c A L,x4,b8,d F Q,q0,e4,f R F,f I G,b G S,b Q M,j6,c4,e3,d8,b Q R,q4,e8,w4,a K R,i3,a F R,e S A,e S B,e T B,g G R,g Q M,b E D,a F Q,j J B,f D F,i T T,j A I,a S S,h B E,d E D,d Q E,g R S,d D A,g S A,d A G,j K B,j L B,h5,h B D,e T D,l5,g0,i T B,j B Q,a G J,q2,c F A,n9,i5,a D F,h Q A,g B L,d B O,w2,g R M,g K D,c E K,f T S]),
  ([B9,Y2,A8,V8,W1,X7],[a0,a1,a2,a9,g J Q,b0,c E K,g0,f T S,q2]), ([N I J M,N D J O,N E M S,A4,A5,A8,V8,W1,F2,D8,O8,B2,S4,N J M S],[a3,a5,a2,a9,j B O,j B Q,m6,d E O,n9,g K D,h Q A,d B O,l T J,o0,h5,g R F,h I B,i B K]),
  ([N B M Q,B2,S4,D8,O8,A4,N E M S,P J O Q,K3,A5,A8,A7,J6,V8,F2,N J M S,B3,E9],[a4,a0,a1,a5,a2,a9,a I M,g L F,d F F,b0,m6,l T K,b E D,e Q E,z2,h5,g R G,g S M,i B J,i B K,h Q A,h I B,j E B,d E O]), ([I1,F0,A3,A1,A5,E4],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l T A,f I I,l T I,v1,b0,f S B,x8,m6,b F G,x4,b8,d F Q,q0,e4,i T Q,e M Q,b G S,b Q M,j6,c4,e3,d8,c S J,b T B,q4,e8,d A A,w4,g A G,l T G,e S A,e S B,j J B,j L B,d E D,d G M,d Q E,l5,j K B,e F F,e T D,i B O,i B Q,l T L,h1,g B G,g B L,g B O,g R L,a D F,i T B,d A G,c F A,h A R]),
  ([F0,A1,A3,A5,E4],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l T A,l T I,l T M,b4,d F F,v1,b0,m6,q0,e4,e M Q,j8,b6,c4,e3,a M T,c0,w4,g A G,h O R,h O S,e S I,g L E,d L I,j B D,d L J,h1,f F B,c A Q,e T J,g B G,g B L,l5,c A R,a D F,j B R,e F F,c E O,n9,i B O,g R Q]), ([P B M Q,O8,A4,G6,A1,A3],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,a G T,h1,l T A,b4,b0,b3,x7,g B M,x4,b8,d F Q,q0,e4,b6,f R F,a B I,b G S,j6,c4,e3,d8,c0,a A T,q4,e8,q7,g B O,g A O,h O S,a G K,f A E,b E D,c E K,i5,j J B,i T T,g R M,d E D,d Q E,d B O,g R O,h Q A,h5,n9,j B Q,j D D,f B F,e O R,j K B,d A S]),
  ([I1,O0,A4,A5,O6,B6,F2,A1],[a4,a0,a3,a7,a1,a2,a6,a8,a9,m3,b0,f Q M,e4,b3,i T Q,i T R,d8,d E D,d Q E,q4,g T A,h5,z2,g0,b E D,f A E,j B Q,j K B,f B F]), ([Y0,F2,G2,A5,B6,A7,N B M Q,M2,A4,O6,A1],[a4,a0,a3,a1,a2,a6,c Q G,d F I,c F M,h2,n9,b0,g T E,i I M,j D M,l T R,c D L,c O L,c Q I,d A S,j B D,f A L,i B F,q7,g0,g F J,h5,g S M,c G E,d E D,d E I,a E G,j A A,e L D,g G Q,j K A,e B I]),
  ([F2,O8,B6,O6,G2,A5,A7,N B M Q,A4,A1],[a4,a3,a7,a1,a6,d5,x4,m3,g T E,e4,b G L,a I M,c D L,j6,e3,d8,c S D,e8,h O S,l T S,g K D,h Q A,d B O,g S T,l T J,a F F]), ([B0,B6,A5,E4,A8,B3,A1,K9,F8],[a0,a1,a2,a9,b R L,j J B,b0,f Q M,f A E,f Q F,g0,j M A,h5,d E L,h D B]),
  ([F5,B6,A5,A7,F2,A1,A3],[a4,a0,a3,a1,a2,a6,a8,d5,a9,h5,l O D,b4,c O F,b0,b3,f S B,x4,b8,g T A,g T E,e4,b6,f R F,b G S,d E D,c D L,c4,e3,c0,q4,i T Q,i T T,f Q M,b E D,g G O,g B O,f D F,h1,h O S,l T T,j B D,d E G]), ([A0,E8,A3,A1],[a1,a2,a9,f F B,f A F,g L G,j L B,j8]),
  ([A1,A5,A3,E4],[a4,a0,a3,a1,a2,a6,a8,a9,c A O,l T A,l T O,b0,b3,f S B,c A L,x4,b8,d F Q,q0,e4,a J R,b G S,b Q M,j6,d8,q4,d A A,m A A,l T G,m A B,z2,g0,b E D,a G L,f B D,m A D,f D F,j A I,l5,l T Q,l T T]), ([Y1,G4,S6,F8,E8],[a2,a8,a9,b3,f A D,f B D,f B E,j I K,j J Q,d Q F])
]
private def rsD22 : List (List Lit × List Cid) := [
  ([N A B M,N E K O,V8,X7,A8,I0,P B J M],[a0,a1,a8,a B K,b0,g B G,g A J,g R M,c E K]), ([B9,A0,B7,A3],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l S G,b4,b2,b0,b3,m6,f O T,x4,b8,d F Q,q0,e4,b6,b G S,b Q M,j6,c4,e3,d8,c0,q4,e8,g A G,a K R,z2,g0,e O S,b E D,a G K,a G L,f A F,f A T,g I J,j L A,i O J,i T T,d L G,o7,f A K,f B Q,d3,m A F,d G L,j A K,f D I,c S O,h S K,d B Q,m A G,e D E,g K D,l T J]),
  ([B0,E8,S2,A0,F8,I0,E7,P F L Q,P J O R],[a4,a0,a2,a8,a9,b O S,d I T,a G K,e E L,f A D,f B Q,h A L,j G T,g M G,b D L,g R G,g R O,f B G,g B G,d G O,e D O,j I K]), ([E8,B7,A3,E3,A0,E7,P F L Q],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l S G,b4,d A I,b0,b3,m6,f A F,b F G,d F Q,q0,e4,b6,f A T,j L A,c4,e3,c0,d G R,g A G,m A J,o7,i T Q,i T T,f A K,g Q J,d L G,l0,h O S]),
  ([P I J M,B5,B7,D1,P E F L,A3,U4,E3],[a4,a0,a3,a1,a2,a6,d5,l S G,b G F,b4,d A I,i T Q,x4,d F S,e4,b6,f D O,g I B,b G O,e3,c0,e B B,f L Q,h O Q,h O S,d L G,h S S,e B F,e B G,j F Q,j J O,d E J]), ([F2,A5,A0,D1,A3,X3,B7],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l T A,d F B,o7,m A I,b4,d I T,b0,b3,m6,f O T,x4,b8,d F S,e4,a B B,o0,h5,c D G,b6,j A A,b G O,c4,e3,f G E,c0,w4,c E D,f L Q,e S L,q3,a J B,m A L,i T T,a S B,v3,e S S,f R G,e B B,f R J,g T F,g T I,j I I,c D L,d E J,g G Q,j K K,h D A,f M D]),
  ([B8,P F L Q,E7,P J O R,E9,B0,J7,P A B M,A0,P B E M],[e D O,f D I,g M E,h T B,h D J]), ([A5,E4,A3],[a0,a3,a1,a5,a2,a6,a9,l T A,m A E,b0,m6,b F G,d F Q,q0,e4,d E K,n2,c4,m A I,w4,o0,h5,h A L,m A K,q7,m A M,b R L,b T D,b T E,b D L,g R G,g T A,e R T,e S B,e S G,g G R,j L A,d G A,a B I,d G R,m A O,j I K,d G O,d Q F,h T B,j J Q,e B G]),
  ([K6,N M R T,M2,G4,D2,E3,F8,M8],[d K R,j I K,g Q K,d Q F,d A T,j J Q]), ([S7,B0,D8,G4,M8,A2,E3,F8,K9],[a4,a0,a3,a1,a5,a2,a8,a9,c K Q,h T E,b4,d Q S,i A K,h S Q,v8,b6,g R M,b R J,j I K,j I L,c0,d G D,d Q F,d B Q,h S I,i F I,b K L,j E O,h S L,c S T]),
  ([K6,D2,G9,A2,M2,G4,F8,M8],[a0,a3,a1,a2,a8,y9,j6,d8,c S E,b2,b0,b3,e8,x2,d R S,i3,i2,j2,d G L,j4,m A R,e J E]), ([P I Q S,A9,E2,J6,N M R T,A2,R1],[a5,a2,a9,j F A,j E J,h I S,i G M,d R Q]),
  ([A9,J9,A2,Y1,J8,E2,D2,J6,R1],[a0,a3,a5,a2,a8,a9,b3,f Q E,f R I,m B A,c S T,h A S,h D F,i G Q,d T A,d R Q,n4,h J E]), ([E5,I7,A2,B3,J9,D2,O6],[a4,a0,a1,a5,a2,a6,a8,a9,d J K,b2,e4,a K E,e I E,j4,i2,g R Q,g T B,i E T,h J E,d R O]),
  ([B0,G4,M8,A2,O6,A0,G2],[a4,a0,a3,a1,a5,a2,a6,d5,a9,h7,x4,d J K,d J L,b2,b0,e4,b8,i0,d M T,b G L,b Q M,b R L,j6,e3,d8,b G S,m A I,c S D,e8,q4,f M D,j2,m A S,d R B,i3,m A T,d G L,b L O,e I E,f L Q,f Q R,j4,d A K,h6,i2,m B B,d Q F,m B D,c S O,j D B,j D T,i E J,h I Q,d R O]), ([A1,M8,A3],[c A L,c A O])
]
private def rsD23 : List (List Lit × List Cid) := [
  ([G4,B7,M8,A2,O6,A0,G2],[o7,m B E]), ([D2,B5,A3,A2,M6],[a4,a0,a3,a1,a2,a6,a8,a9,l T A,b4,b2,b0,b3,f O T,e4,b6,j A A,d8,c0,i3,x2,i O O,i2,e I T,j4]),
  ([M8,A2,A3,W9],[a4,a0,a3,a1,a5,a2,a6,d5,a9,l T A,m B F,x0,b4,d I T,f O T,e4,b6,m B G,j6,e3,c0,i T Q,j A A,f L Q,j I I,t8,m B I,y3,d R B,h O S,h S S,d L G]), ([I3,B5,A3,A2],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l T A,b4,b2,y3,d R B,d R D,v8,v0,i T Q,b3,x4,b8,e4,b6,b J M,h S S,i B F,i F G,h T A,b G S,e3,c0,i T T,q4,h Q A,h O S,b E D,n9,d L G,j B D,d S J,j D M,i2,l5,e L M,i F R,j E M,g E K,c T A,h G B]),
  ([B5,A2,A3],[a4,a0,a3,a1,a2,a6,a8,a9,l T A,m B K,b4,b2,b0,b3,f O T,x4,b8,e4,b6,j A A,b G S,d8,c0,q4,i3,x2,b E D,i2,i T T,j4,e I T]), ([A0,J1,G4,D8,W7,I1,N K M T,P A E K,F6,K9],[a4,a3,j L B,e J T,j L A,o7,d B Q,j A G,h S E,c S O]),
  ([N F I K,W2,N I J M,W7,A3,E4,N I K R,M2],[a3,a1,a2,a6,a8,d5,a9,l T A,m A Q,d B A,d A S,t6,b3,e I F,e I G,d F Q,q0,e4,m B L,e I M,e3,b T B,m B M,l5,n2,e J S,j J B,d B O,d Q E,h O K,j K B,n9,e J F,j B Q]), ([B2,W7,K8,R1,P A E M,A3,E4],[a3,a1,a6,d5,l T A,n2,m A Q,d F Q,e4,e K I,m B L,j J B,e3,b T B,d B O,l5,h Q A,j D D,n9]),
  ([A7,D2,E4,A3],[a4,a0,a3,a1,a2,a6,a8,d5,a9,b S R,l T A,m A Q,b4,d F F,g2,b2,b0,b3,x4,b8,q0,e4,m B J,m B L,b6,d S I,o6,d S J,j4,b G S,j6,e3,d8,c0,d S O,a D T,e I F,e I G,e I T,e J D,c M G,e8,d R S,i O J,i Q S,b E D,j2,g S T,m B O,g Q K,m B Q,e K J,j L A,d B Q,h S K,c M I,j A K,o7,e L M,j L B,g E Q,c Q I]), ([A1,A0,E2,A3,D2,K8],[a4,a0,a3,f S M,b4,h A S,b6,c S S,c0,j D E,x2]),
  ([A0,E2,B8,A2,D2,A3],[a4,a0,a3,a7,a1,a5,a2,a6,a8,a9,c B A,l T A,m B L,d F F,a K O,b0,v4,a K E,b3,f O T,c A S,i0,d F Q,q0,e4,g Q O,a K Q,g Q L,f R J,f Q F,b Q M,c J A,i3,m B S,o7,j A K,c S O,g R Q,g S B,g T K,i R A,e J Q,f S G,h T E,e K A,t6,d B Q,i G R,g B S,g A M,d R Q,c E D,h J L,g I K]), ([K8,A4,A2,A3,A1,D2,E2],[a4,a0,a3,a7,a1,a5,a2,a6,a8,a9,l T A,m B L,m B F,b4,a K O,b0,v4,a K E,b3,i0,d F Q,q0,e4,b R K,b6,a K Q,g Q L,f R F,j J B,c J A,b Q R,c0,i3,d Q E,x2,j D D,j D E,n9,c S S,g R Q,g S B,g T K,i O L,h A S,e J R,e K E,d B O,i I J,t6,g B S,d R R,g A M,h K O,c E D,g I K]),
  ([E5,A1,A2,A3,W5,E2,D2],[a1,a5,a8,a9,l T A,m B L,g S B,f S B,d F Q,g T B,a S J,b Q M,z7,f S E,a S S,d R R,d Q E,i I J]), ([N D E S,N M S T,I8,P I Q S,E2,J6],[a3,h K B,h J T,c S S,j F B]),
  ([D2,E4,A3],[a4,a0,a3,a1,a5,a2,a6,a9,b S R,l T A,m A Q,m B R,b4,f O T,x4,b8,e4,m B J,m B L,b6,b G S,i2,f Q D,b T B,c0,q4,m B T,x2,l5,n2,d K O,m D A,f Q F,m D B,c A R,c S O,c S R,d Q F,j A T,b K O,d Q E,m D D,d R R,i I E,i I J,j E I,h A S,c S S]), ([A4,O0,G6,N E M T,I8,N I K S,N E M S,E2,M2],[a4,a3,a1,a2,j D M,j B L,i B F,i F J,j8,j E R,i F O,c S S,h A O])
]
private def rsD24 : List (List Lit × List Cid) := [
  ([A0,A1,N E M T,E2,A2,M2,A3],[a3,a1,a5,a2,a9,i F R,e L M,i F E,g E K,j L B,h G B,j8,c T A,i F G,j E M]), ([A1,E2,N E M T,N E M S,M2,L7,A2,A3],[a3,a1,a5,a2,a6,a8,d5,a9,l T A,m B L,m D G,c S E,d Q S,i B D,d F Q,q0,e4,l5,j J B,e3,i B O,d Q E,i A S,g R Q,m D F,n9]),
  ([E2,E4,A3],[a4,a0,a3,a1,a5,a2,a8,a9,b S R,l T A,m A Q,m D E,b4,a K O,d F Q,q0,d Q S,m B J,m B L,a E R,d R B,d R D,v8,b6,b T B,c2,f9,i F E,c0,h F G,h J M,m D I,o7,n2,h T E,j L A,g R M,g R Q,d B Q,c S O,b K L,j A G,h J O,f Q R,i F I,c S T,j D T,j E O,d Q F]), ([B7,V7,I5,W7,N I J M,K9,N K M T,G4,E4],[a3,o7,n2,j A K,j L A,c S O,d B Q,i R A]),
  ([E4,A3],[a0,a3,a1,a5,a2,a6,a8,d5,a9,b S R,l T A,m A Q,m D E,m D J,g2,b2,b0,b3,d F Q,q0,e4,m B J,m B L,a J M,y3,d R D,v8,a K A,j6,i2,e3,d8,b T B,a L K,i B D,i B I,i F E,e8,o6,d S J,j4,d R S,d S O,d T B,b E D,j2,g S T,m D K,j J B,d B O,h Q A,c M J,j B Q,l5,e L M,j L B,g E Q,c Q I]), ([A1,A3],[a4,a0,a3,a1,a2,a6,d5,a9,l T A,m B F,m D L,b4,g8,e4,f Q D,b6,j J A,e3,l3,c0,j A S,f L R]),
  ([W5,G4,B3,B2,O6,D6,A7],[a4,a0,a3,a1,a2,a6,d5,a9,x4,g2,b2,b0,e4,e I F,f A E,b G L,o6,e3,d8,l3,j4,c S D,e S A,g0,f L R,h5,j A S,g T A,f Q D,d E F,j L O]), ([M8,K8,B2,D8],[a4,a0,a3,c B B,d O D,b4,c A T,b6,d K S,c0,f L Q]),
  ([B5,B0,D8,G2],[a4,a0,a3,a6,b4,d I T,j A A,b6,j G T,c0,f L Q]), ([Y1,F5,B2,P F Q R,G4,Q1,N G K O,F8,G9,L8,B8,P E J R,S6],[a4,a0,a3,a1,a5,a2,a8,d5,a S E,m A F,b4,c4,b2,b0,b3,e3,e M T,b6,q7,e J D,c0,e B F,x2,a L J,i2,z9,j4,g G L,h5,c D I,c D L,g S O,g G Q,d E F,h G K,j K R,f M F]),
  ([F5,B8,F8,B0,B2,O0,G4,D6,P F Q R,N G K O,G9,L8,S6],[a4,a0,a3,a1,a5,a2,d5,a9,b R O,b4,c O F,d A I,j6,c4,l3,b0,e3,m6,f Q D,b R L,b6,e8,j A E,a J O,g A G,j A S,c0,j2,a R O,b M L,m D S,f G B,j A J,f F T,g Q J,e F D,h S I,h S K,d L K,c S O,i B G,b I A,h S O,d R D,e F F,h5,j G E,g R E,d E F]), ([B8,B0,J6,F8,D6,B2,O0,G4,P F Q R,N G K O,G9,S6],[a0,a3,a1,a2,a8,a9,d8,l3,b0,b3,f Q D,j A S,h0,m D T,z2,g0,b E D,f B D,j A J]),
  ([B2,O0,D6,O6,G2,B7],[a4,a0,a3,a1,a5,a2,a6,d5,a9,c B T,d F E,d O J,d Q M,x4,d J K,b F G,b0,e4,b8,c B S,b G L,b Q M,b F F,c4,e3,d8,b G S,c S D,m D R,q4,f M D,d L J,m E A,d L T,d M L,d O D,j L O,m D Q,m A F,d E F,i E J,m D O,g0,i2,h I S,d R O,h5,w4,g T A,e R T]), ([W5,E7,E3,O6,M4,G2,A0,E9],[a4,a0,a3,a1,a2,a6,d5,a9,b R G,b R I,x4,a K Q,b0,e4,b8,i0,e I F,e S A,f A E,f Q F,i E J,j F M,b G L,c4,c J A,e3,g O J,g T A,f F I,c S D,q7,g A M,e6,f L Q,e B R,c E D,c A K,d A K,d E J,g M B,j D O]),
  ([R1,G4,B3,O6,E7,E9,K8,D6],[a3,a1,a2,a6,a9,e4,l3,j A S,j B T,e R T,f Q E,g T A,b D L,d E E,d E M,j L S]), ([G4,M8,O6,D6,G2,A0,F5,B7],[a4,a0,a3,a1,a5,a2,a6,d5,a9,o7,m B G,x4,d J K,d J L,b F G,b0,e4,m6,o0,h5,b G L,b Q M,b R L,c4,e3,l3,c S D,w4,j A E,f Q R,m E D,m E E,f L Q,j I K,d E E,d G O,d Q F,g R G,g T A,f B G,h T B,e S G,g G R,q7,d G A,e B G,j J Q])
]
private def rsD25 : List (List Lit × List Cid) := [
  ([B5,A0,A3],[a4,a0,a3,a1,a2,a6,d5,a9,l T A,m B L,m D L,m D M,i8,b0,i T Q,f O T,e4,b Q I,y4,c4,e3,f A K,m D R,q7,m A M]), ([O0,A3],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,l T A,m D L,m D M,b4,c O F,d A I,b0,b J Q,b3,m6,f O T,e4,b6,b J T,a J O,m E B,j6,c4,e3,l3,c0,m A I,m E G,e8,g A G,j A E,o7,m E F,j2,f Q R,f R J,j A J,g Q J,e F D,h S I,h S K,h S L,c S O,c S T,h S O,j D T,d E E,d Q F,g R E,j E O,h5,i F I,v8]),
  ([A0,A3],[a4,a0,a3,a1,a5,a2,a6,a8,a9,l T A,m D L,m D M,m E G,m E I,d A I,b0,b3,m6,f O T,b F G,b8,d F Q,d F S,e4,m A I,o7,n9,b F J,j6,c4,l3,m E F,b E S,e8,g A G,j A E,f R J,j2,a R O,f Q R,j A J,e9,b R T,b E D,g Q J,d B Q,g B O,e F D,e D O,h T E,g M D,g R M]), ([A3],[a4,a0,a3,a1,a2,a6,a9,l T A,m D L,m D M,m E I,m E J,d A I,b0,b F G,x4,b8,i0,d F Q,q0,d F S,e4,n9,d F E,d M B,d O J,d Q M,b F F,b F J,j6,c4,c J A,d8,l3,b R T,j I D,j B J,b E S,e8,j A E,j A L,b S E,c A F,a R O,e I M,f A M,i B G,f Q D,e9,g A M,q7,g0,j A S,c E D,e A R,h0,m D S,j A J,f D Q,g I B,e B F,e B I,h T E,j G F,g I M,d B R]),
  ([I3,K1,D5,B2,A1,B0,F5,F6,G8],[a4,a0,a1,a5,a2,e2,b K R,i8,b0,y4,e M F,y2,a R Q,g A G,c A A,h M T,j7,e E S,g D F,h5,j I B,m4,d E O,g L I,g L J,a J B,h R Q]), ([D2,E3,B0,W4,D8,L6,A8,Q1,I8],[a4,a0,a3,a7,a1,a6,e2,g Q K,b4,d4,b0,f T K,c1,d A S,b6,d1,b S L,c0,c F Q,d O S,h Q K,i O Q,e K K,g D M]),
  ([I3,F6,B2,G8,A1,B0,F5,D8,B8],[a4,a0,a3,a1,a5,a2,a9,e2,i8,e M T,f Q D,y2,b R E,c A A,j8,h M T,m E L,e M M,c4,j I B,h S J,g3]), ([J8,P G K Q,A2,I8,B0,W4,A8,Y8],[a4,a0,a3,a1,a5,a2,a8,b4,d4,b2,b0,b3,b6,d1,e J A,f R I,i D D,c0,j4,d R I,c I D,g T L,h B J,i O Q,i I K,d L J,d R R,h K F]),
  ([D2,F5,W9,B2,G2,I8,B0,W4,D8,Q1,O1],[a4,a0,a3,a1,a5,e2,c B T,i8,j3,v2,b0,b R F,x6,g Q I,i3,b R E,g Q G,w3,m E M,c T L,o0,j2,c G Q,m E Q,e8,f K D,j I F,g3,l E E,b J S,d R I,y1,g T L]), ([F5,D8,B2,A1,B0,W9,I8,Q1,O1],[a4,a0,a3,a1,a5,a2,a9,e2,x0,b4,y2,f Q D,b6,b Q R,c0,q0,f L M,f L O,f4,f R K,m E R,e M T,m E O,h S I,d L K]),
  ([P I K R,B9,A1,B0,I8,Q1,D8,B8],[a4,a0,a3,a1,a5,a2,a8,a9,e2,b4,c R L,j3,d4,b2,a Q R,b3,f Q D,y2,b6,a Q B,d1,b R E,h R I,c0,a Q E,b J D,a R R,h S I,i S D,a Q I,h Q K,f R K,e M T,f L J,e K K,f D J,i O Q,x2,g D L,g J A,c E Q,e7,h B O,g D I]), ([P G J O,A2,D5,N F O Q,B9,A1,B0,V1],[a0,a1,b2,b0,a L T,b A G,a L S,i6,d S B,o1,h Q J,e K K,g D I,g D J,h B Q,n4]),
  ([N A E O,J8,V1,L4,D5,N F O Q,B9,A2,P D G M,J7,G1],[a0,a2,a9,e2,g D I,a E A,a E B,f Q A,h B Q,g A K,d D K,n4,o1,g B R,b B O,c Q R,f K R]), ([A2,B9,V1,D5,A1,B0,L4,N F O Q,J7,D0,G8,G2,B2,E4,L8],[a4,a0,a3,a1,a5,a2,a8,e2,m F A,f R K,b4,b K S,i8,b0,b3,y2,d D K,d O A,b M D,d G Q,b6,i O S,d R S,c A A,c0,d8,g6,h M T,i O Q,y1,h8,j7,w6,g3,j I B,j I F,a T D,f J Q,a T B,c O E,d R I,m F B,e K K,h B L,h Q J,n4,o1,l D Q,g A K,c Q O,e I R]),
  ([I6,J8,K7,G8,A7,L8,B2,L6,E4,X8,D8],[a4,a0,a3,a1,a2,d J O,c R L,i8,j3,c E J,c K S,d8,d4,h M T,a O M,a Q B,h Q K,h Q L,d1,h Q J,w6,g6,o1,g3,h Q G,j I B,c M R,l A E,g G L,g A B,e B A]), ([J8,A7,K7,G8,B9,L8,B2,L6,E4,X8,D8],[a0,a1,a2,a8,e2,m F E,b0,b3,z2,g0,w3,f B A])
]
private def rsD26 : List (List Lit × List Cid) := [
  ([X8,B9,D8,E4,B2,G2,K7,L6,A5,Q1],[a4,a0,a3,a7,a1,a2,a9,e2,n2,b R B,b4,i8,j3,m3,b0,x6,d O A,d O D,b6,m E T,c0,b J B,e T Q,f L M,h Q K,d A S,e O R,a K O,e7,m F F,j I F,g3,b J S,h Q I,h Q L,c E K,d8,f T S,g0,q2]), ([D8,Q1,B2,I8,B0,A1,W9,O1],[a4,a0,a3,a1,a5,a2,a8,a9,e2,x0,m E S,c R L,i8,j3,d4,b2,b0,a Q R,b3,b S S,y2,f Q D,m E T,a O M,a Q B,d1,e M A,c A A,b Q R,b R E,b I K,c S F,a Q E,v6,q0,b J B,j8,c S M,f L M,f L O,c K G,f4,h M T,h0,a Q D,f R K,f L J,m F D,m F G,e O D,f D J,a K G,a G M,a G R,x2,g0,e7,d8,g6,w7,g G L,g J A,w3,c M R,i O Q,y1,f J K,b J S,d L J,g3,f R I,j I F]),
  ([Q8,P E F S,B0,D5,I8,D1,N A E O],[a3,a2,c F G,x5,a D O,e0,h M K,i M L]), ([P E O Q,L9,J8,L6,L8,B9,A1,B0,I8,V4],[a4,a0,a3,a1,a2,a8,d5,e2,f S R,b R L,e K K,f D J,f S O,i A Q,d J O,g8,a T Q,g2,b2,l6,m0,b3,a J J,y2,q0,h R D,j G Q,a Q M,a J I,h R O,f4,g J G,a Q O,a G R,f R K,y6,o3,m F J,b7,a O T,a Q A,f J A,f L J,m F D,e7,w7,g G L,g J A,w3,c M R,i O Q,f R I,f J K,d L J]),
  ([D0,A7,K7,B9,L8,B2,L6,W3,D4,X8,L9,J8],[a4,a0,a3,a1,a2,e O O,f J A,h Q G,d J O,i8,z8,c E J,b E O,c M R,i S E,h M T,a O Q,g G L,g3,h Q J,j I B,o1,e B A,l A E,g A B]), ([D1,P B E F,I8,B0,D5,W8,J8,A7,P F M Q,P A E F],[a0,a1,a2,a8,a9,e2,a B F,b2,m0,f Q O,b3,f Q A,u7,x6,g I F,g I G,w3,c M R,i A O,i L A,e0,e A B,i M L,h M I]),
  ([A7,X8,B9,E4,L8,J8,V4,I8,B0,L6,B2,L9],[a4,a0,a3,a1,a5,a2,a8,d5,a9,e2,b R L,d J O,i8,g2,m0,c E I,e3,c K E,m6,y2,q0,a Q M,c A A,m F L,c F G,x5,f7,a I T,a J A,o1,h K R,i J G,y8,c R J,m F M,o3,y6,e T R,e T T,l A F,i S I,j I B,g3]), ([L9,B9,A1,B0,G2,B2,E4,L8,J8,V4,I8,L6],[a4,a0,a3,a1,a5,a2,d5,e2,b R L,m F K,d J O,d4,l6,m0,a J J,j G R,q0,m F O,d1,a J I,h M L,f4,c I D,e7,a Q O,d2,f7,g O M,b7,a Q A,f J A,f L J,m F D]),
  ([B9,J8,A1,B0,G2,B2,E4,L8,V4,I8,L6],[a0,a1,a2,a8,e2,m F Q,d4,b0,b3,d1,g6,z2,g0,w3,f B A]), ([E8,F5,I0,A1,B0,J8,D5],[a0,a3,a1,a2,a8,e2,v2,b0,g L M,b3,y2,m4,f B A,c A A,w3,h M T,i3,g D F]),
  ([J4,K1,B2,A1,B0,F5,D5,J8,D1,A6,P B F G],[a4,a0,a3,a1,e2,b4,v2,b0,b6,b A E,e K O,i3,c0,e L A,b L B,i S G,m E L,d L K]), ([N F G K,F5,E4,D4,J8,I8,B0,B2,A1,D1,L6],[a4,a0,a7,a1,a5,a2,a6,a8,a9,e2,c G M,b T D,c T L,d J O,b4,c R L,d4,b2,a A S,e4,i M T,b3,q2,f Q A,b S O,y4,b6,d1,f4,g F F,b F R,d K L,b E G,c F Q,c J B,f R K,m E S,m F T,a J I,w3,a S B,b O R,i D D,m E Q,e B D,e F A,o0,e7,g Q K,g G L,d A S,c E Q,i O Q,e F S,g J A,b O J,e B L,u2]),
  ([J8,L8,B2,E4,I8,B0,A1,L6,V4,G2],[a4,a0,a3,a1,a2,d5,e2,m F R,d J O,i8,g2,c E I,e3,y2,d D K,v2,m F S,c A A,y6,h M T,o3,m G A,h8,f F O,g Q G,f F R,e E S,i S I,j I B,g3]), ([F5,D4,S4,A1,X3,I0,Q0,B0,P G J O],[a0,a3,a7,a1,d5,e2,h7,v2,b0,y2,i S I,a I Q,b A G,g T L,g7,f F S,e F G,e F J,i T M,h Q F,l E E,b F K]),
  ([D0,F4,P G J O,B9,D5,A1,B0,J7,G2,B2,E4,L8,I8,P G K Q],[a0,a1,d4,b2,l6,b0,d1,b7,e O L,h L G,g6,f L J,h Q G,m F A,f D J,e7,g J A]), ([Q1,B0,A1,B2,I8,W9,O1],[a4,a0,a3,a7,a1,a5,a2,a6,d5,a9,e2,x0,m F I,i8,b2,l6,m0,m6,b S S,y2,f Q D,a J J,c E I,c K A,e3,c K D,c A A,b R E,a J I,e4,h0,j8,f4,y4,a Q L,f R K,f O E,i Q L,m G B,c A D,j I F,u2,g3,w6,i S E,y1,m G D,m G E,f7,a J A,d2,h M D,e7,g J L,f E O,h M I,e E G,g D E,i L B,m4,i R L,g L K])
]
private def rsD27 : List (List Lit × List Cid) := [
  ([B9,Q4,S1,E4,N B E O,B2,M6,K6,F9,W4,E1,L1],[a4,a0,a3,a7,a1,a5,a2,a9,n2,b Q L,g I R,d A I,d4,b0,e I B,m6,u5,g J K,h L J,m3,i J D,d1,g A K,a I T,g0,g F I,f O E,c L R,f7,d8,g6,a K O,c L I,g I S,f J A,e7,b A Q,i R Q,g F R,g3,c O B,i T K,i J B,c L F]), ([A5,W4,S2,E4,D2,K6,E1,N B E O,S1,B2,U6,B6,F5],[a0,a3,a2,a9,c D A,o0,h5,a M K,e I B,u5,g O J,i4,l L E,e5,c D Q,y1,j S Q,c S J]),
  ([B0,B2,L3],[a0,a3,a7,a1,a5,a2,a6,a9,e2,b2,b0,o9,y2,d I M,d O S,d O T,b S S,x0,c A A,m G F,f Q D,d K I,d K L,b I M,b Q R,b R E,d A M,j A T,i0,e I B,f O R,h L I,h L K,h M B,h Q M,b R O,b J B,c S O,u2,f L J,f R K,e K K,e O D,f D J,c S S,b E Q,f Q L,i J K,a K G,h A B,o1,n4,m G G,v2,g O I,g T L,d A A,i O T,m G I,c T I,j4,g D J,g T M,h D K,h D M,i2,c I F,i R Q,i T K,g3]), ([F9,J3,L8,D4,A8,A2,L3,D5],[a0,a1,a5,a2,a6,a8,a9,b L I,d4,b2,b0,b3,e I D,d1,f F G,j4,j1,c I D,i E A,h E M,d R L]),
  ([A9,P J O Q,A8,A6,G3,J8,A2],[a4,a0,a1,a5,a2,a8,e2,i8,b0,f4,b3,f R L,f R I,j I M,w3,n7,i3,y3]), ([P J O Q,G3,A2,D4,B3,G4,A8,J8],[a0,a1,a5,a2,a6,a8,b0,e4,b3,f4,m G L,d Q F,f Q T,i B J,j1,d R D,i3]),
  ([G3,D4,A8,D0,F2,D5,A2,G4],[a4,a0,a7,a1,a5,a2,a6,a9,e2,i8,b S L,m3,b0,f O O,i M S,j I B,m G K,j I F,m G M,b O D,d G M,w3,h L M,i3,j7]), ([D4,A2,A8,B2,D0,G4],[a0,a7,a1,a5,a2,a6,a8,a9,e2,b S L,d4,b2,b0,b3,o9,m G J,d1,x0,b T F,m3,f Q D,l5,f O O,b R E,j8,m G O,g3,i Q M,h R S,y3,i3,j1,i Q T,e I O,f R B,i E B,j4,c Q T,i S F,d R L,c I D,h E Q,a M D]),
  ([F1,D2,A4,L8,A9,I0,G8,G9],[a4,a0,a3,a1,a2,e2,i2,b4,d4,m0,b6,d1,c0,c I D,x2,d K J,d K L,h E M,e F K,i D M,i E G,j D D,g S B,n9]), ([D2,L8,A4,S3,B3,A2,E3,A9,G9,A8],[a4,a0,a3,a1,a5,a2,a8,a9,e2,b4,b2,b0,a A T,b3,f O O,b6,i3,a A S,c0,m G R,j4,e I D,e I O,d K L,j I G,i M Q,g Q K,d A Q]),
  ([I3,S3,A4,F2,D8,A2],[a4,a0,a3,a1,a5,a2,a9,b4,j7,y3,b6,h Q D,c0,j I G,x1,q0,d K T,n7]), ([O0,A9,I0,E3,U6,A4,R1,N K Q S],[a2,a9,j D D,j D M,i D Q,h E E,e F K]),
  ([S3,A2,A4,E3,G9,K6,A8,F2,L3],[a4,a0,a3,a7,a1,a5,a2,a8,d5,a9,e2,d Q A,b4,m3,b2,b0,a A T,b3,e3,b R E,b6,f O O,a A S,m G T,j8,c0,i3,m G S,f Q Q,w3,c T F,d I B,x6,c1,f R B,e I D,f L O,j4,m I A,i2,n9,g S B,g T G,i E G,d S T,d R L,n4,h E S]), ([D2,A2,J8,G9,A8],[a4,a0,a3,a1,a2,a8,a9,e2,b4,b2,b0,b3,f Q A,b6,i3,d K L,c0,w3,x2,e J A,i2,j4]),
  ([A2,F5,B2,G4],[a4,a0,a3,a7,a1,a5,a2,a8,d5,a9,e2,b4,v2,b S L,b2,b0,a E O,d Q S,b6,a I Q,o9,m G J,g M S,c0,m G Q,x0,b T F,j6,e3,f Q D,l5,e8,b R E,j2,c K K,j8,m I B,a R J,m I D,j7,y3,d R D,x1,a S B,h O O,h O S,i B F,d K T,w3,j D M,n7,d S J,n9,d B T,i2,h S A,g R Q]), ([J8,E9,D5,K1,E7,K3,F8,D8,I3],[a4,a0,a3,a1,a5,a2,e2,b4,b0,e M R,y4,b6,n7,a S B,c0,g T A,w3,h O S,e S I,g L E,g B O,d L J,t7])
]
private def rsD28 : List (List Lit × List Cid) := [
  ([Y3,E9,F8,E7,B2,A4,S3,P J L R,F6,D5],[a1,j F K,j F J,b L I,d E O,j I G,h G M,q0,e S D]), ([A6,J1,E7,B2,S4,R6,E9,F8,N E Q S],[a2,e S D,i D R,h G M,j D G,d E O]),
  ([G9,I3,E7,K3,B2,A4,L3,A5,N I J R],[a4,a0,a3,a7,a1,a5,a2,a8,d5,a9,e2,m G J,b4,c4,c S J,b0,b3,e3,m6,o9,m3,b6,b G Q,w4,a K A,g A G,x0,e M K,c0,e F D,e T B,f Q D,x1,h S I,j0,b R E,d K T,d L K,c K J,j8,m I F,d Q A,m I G,a S B,l8,e F K,i D T,m I I,q0,g T A,j I G,e R S]), ([S3,D4,B2,S2,G2,A4,Y3],[a4,a0,j F L,i8,i R G,j I F,g3]),
  ([I3,A8,B2,A4,D0,E7,K3,L3,A5,P E F I],[a4,a0,a7,a1,a5,a2,a6,d5,a9,e2,m G J,c O F,d A I,i8,b0,a J M,m6,o9,m3,a J O,g R G,x0,e M K,e M T,f Q D,z4,h L M,h L R,h S G,b R E,d G M,m I J,j8,h M A,e4,j1,a J I,c E I,f F G,f F J,e7,b L I,m I K,e F A,e R L,n7,i S I,d B F,d B G,j I M,j K D,i B J,j G E,e F F]), ([J8,Y8,K3,E7,A5,B3,D2,G4],[a4,a0,a3,a1,a2,a8,a9,e2,b4,g2,b3,f Q A,b6,f R I,d K L,c0,d Q F,x2,f Q T,e7,g T F,o6,e S T]),
  ([G2,P D K M,B3,A9,A5,B8,E7,A4,I5,B2,E3,D2,S3],[a4,a0,a3,a1,a2,a8,c J R,d I E,h6,j I G,b4,d A I,d I S,i8,a K Q,d4,b0,b3,g Q K,b6,a O E,j I F,g Q G,d1,d A Q,c F R,c0,d E O,c F Q,g A A,i M Q,e S M,f A O,f R B,a O A,h G S,q7,h I O,i4,i E B,c D Q,e B Q,a F T,g K R]), ([K4,P F L R,B8,P D F K,F9,E7,A9,B3,E9,A4],[a5,a2,a8,a9,e S M,b3,f O O,h G S,f R B,i E B,d D J,e O I,h E G]),
  ([M5,P B E Q,A9,P A D J,G1,A4,I5,K3,E7],[d G G,g T F,f D B,i E G,g B A,e B Q]), ([E9,A9,P D F K,F9,B2,B8,E7,B3,A4,G1,I5,K3,A5],[a4,a0,a2,a8,a9,i8,b3,e I D,e R S,f O O,a M K,c F D,g T J,i4,a B S,c D Q,g K O,m I R,f R B,m I Q,d D J,d E O,h E G,j I B,e F K,i E A]),
  ([F5,B2,G4],[a4,a0,a3,a7,a1,a5,a2,a6,d5,a9,e2,m I E,c O F,v2,b S L,g2,b0,v4,m6,o0,c D D,h5,a I Q,o9,m G J,a J O,x0,b T F,d E D,m3,a I S,l5,f O O,m I L,g T J,i3,g S A,w3,m I M,d Q A,m I O,m I S,o6,w4,e7,c4,g Q R]), ([F1,A5,B9],[a3,e7,a F B,a K O,g F B]),
  ([G9,G5],[a3,e8,j6]), ([A8,A4,F2,B9],[a4,a0,a3,a7,a1,a2,a8,a9,e2,b4,m3,b2,b0,b3,b6,a K R,z2,g0,c0,e O S,w3,f A B,f A O,f B A,i M Q,j I G,d K T,d B T,f A G]),
  ([F3,B1,A4,J4,A6,B9,P F M Q,X4,R5,L9],[a0,a3,a1,a5,a2,l I D,h L O,b2,m0,y3,f7,m J A,e L Q,g I F,h L E,f E I]), ([P G M O,P D G M,B3,P F G M,F4],[a3,a5,e R F,f J M,e7,f7,d2])
]
private def rsD29 : List (List Lit × List Cid) := [
  ([I7,A2,B9,R5,K5,B3,G1,L4],[e K B,f L A,g B Q,g S K]), ([F1,U5,A4,B9,B2,F2,L6,W8],[a4,a0,a3,a1,a5,a6,d5,e2,a F B,m J A,d I Q,i8,d4,c I B,l6,c K F,c J A,d S A,d2,d1,e4,o1,f7,c I D,b B Q,b7,a O T,f K F,f K S,h L S,d I F,m J G,j I M,g3,i Q M,i R G,i S F,i J T,f L D,d S F,g S J]),
  ([G1,J4,G4,B2],[a4,a0,a3,a7,a1,a2,e2,m I T,i8,b S L,b F D,g2,b2,b0,m0,o9,m G J,a L R,b A E,z2,x0,b T F,m3,b A D,a K Q,d8,f M R,l5,a S S,a K O,b R E,m J F,j8,m J I,o6,e Q J,w7,l G I,b L I,f B T,i S F,d Q F,g3,f D G,j I F]), ([D7,A7,F2,P B F M,L9,F3,G2,B2,D4,U5,V7],[a4,a0,a3,a1,a5,a2,a6,d5,a9,c K M,c R R,i S F,b O G,i8,b2,h M A,e4,m6,g3,c E I,j I F,e F A,n7,d I F,j I M,h L O,f E F,f7,c R I,a I T,m7,g B F,c L Q,y5,i K Q,g J R,d G M]),
  ([I7,L4,B1,F3,E4,A1,D4,A7,G3,A4,L9,F2],[a3,a1,a2,a6,d5,h M A,e4,c E I,f4,f Q I,d I F,h L O,c F G,l I F,a D M]), ([J4,B2,G4],[a4,a0,a3,a7,a1,a2,a6,d5,e2,m I T,m J J,i8,b S L,d4,b F D,v1,b2,b0,m0,d Q L,o9,m G J,d1,a L R,b A E,z2,b S S,x0,b T F,c R R,b A D,a K Q,d8,g6,e L I,f M R,l5,a K O,h M A,e4,b R E,m J F,c E I,j8,m J I,e Q J,w7,g I F,b L I,m J K,f E I,h L F,l F B,m I K,e R L,i S I,g3,m J L,d Q F,j I M,f D G,n7]),
  ([D0,B2,D4,D7,S3,B3,L9],[a4,a0,a2,a9,i8,f O O,d D J,d I B,h8,f J B,f J M,j I F,i S F,g3]), ([B2,G4],[a4,a0,a3,a7,a1,a2,a6,a8,a9,e2,m I T,m J M,i8,b S L,d4,m0,b3,w3,o9,m G J,d1,x0,b T F,m3,l5,f O O,m J D,d8,g6,j1,i M S,e I O,f Q T,f R B,h O I,d Q F,f R I,m J O,c F G,a D L,e G S,h K R,i L G,i L I,j I B,i Q T,g3]),
  ([K4,N E F O,A0,A4,W8,O9,B3],[a0,a3,a1,a5,a2,a8,a9,f T Q,b B S,f E D,g2,a E O,d2,m0,b3,f O O,b B R,a I G,m J A,h O I,d I B,c E B,e L S,e B S,i M D,i M E,g I G,j J J,h Q S,c M T]), ([N D F M,A7,X1,B3,A0,D4,W8,O9,D7],[a0,a3,a7,a1,a5,a2,a6,e2,a L E,c M A,f3,g2,b2,e4,c M B,o1,b D Q,e L R,m J R,d G G,g I F,q6,e B S,f E Q,c E B,h R A,a I G,d G D,f D T,j K E]),
  ([Q8,P D I K,X1,D7,B3,D4,A0],[a0,a3,a1,a5,a2,a6,d5,a9,a O M,x5,f7,e4,a I Q,m6,j3,a E M,d2,c E J,a I T,a J A,c E I,m J A,o1,h K S,m J S,e F O,c R I,i J S,o4,d G D,i J I,j K E]), ([Q4,N F M O,A0,W8,J4,D7,A1,P B E M,L9,D0,X1],[a0,a3,a1,a5,a2,d E S,d E R,d I I,j K E,z8,h L O,d G D,a G R,e A S,e M K,i J S,a G Q,a A T,i3,o1,c D A,c E J,l A B,g B I,g M J,a B L,e D R]),
  ([F8,P B E M,G2,D7,A0,B3,A5,G5,V1,E9],[a0,a1,a2,a6,m J B,e4,e S D,f A G,f K F,n7,g O J,o1,o0,l A B,e A S,e B E,h R J,j J L,c Q K]), ([W8,A7,A0,L9,D0,D7,X1,G5,A1,D4],[a0,a7,a1,a5,a2,a9,j M F,d O M,z8,g2,b2,f O O,a O Q,o6,d I B,f K M,f J B,f6,d G G,d S J,w7,g I F,m K B,d I F,j K E,m K A,h L O,d G D,g K T,e M K,f D L,i3,i A B,a F E,o1,e Q A,a L D]),
  ([A7,R7,X1,L9,A0,D7,G5,A1,D4],[a4,a0,a7,a1,a2,a6,a8,a9,e2,b4,d O M,f3,g2,e4,b3,b6,f O O,j O I,o6,f4,f Q K,a M G,d I B,f R M,m J T,m K D,d D F,d D G,g O R,z4,e S M,f A O,b O D,g Q T,a F E,e O T,l A B,i J M,e A S,g G L,c M Q,c M T,f J F,j K E]), ([N F J M,B9,A2,B3,R7,D7],[a7,a2,a8,d D F,d L L,b3,g O S,e I O,g A K])
]
private def rsD30 : List (List Lit × List Cid) := [
  ([Q4,R7,A0,D7,A1,F1,L9,D0,X1],[a0,a3,a7,a1,a5,a9,e2,h7,a O S,c R O,d I I,d M G,j K E,a T Q,d O M,f3,z8,a Q G,h L O,d G D,b Q L,j O D,a O Q,f L K,e M K,x6,x2,g Q G,e7,v2,m K F,d S A,f K M,o1,f6,h T I,i K B,e K L,d S G,a E B,h G G,g B R,n4]), ([D2,J0,L1,F1,Q1,L9,L8],[a3,g Q G,v2,g A K,m J A]),
  ([N I L R,L9,D4,A0,D7,A1,X1,O7],[a4,a0,a7,a1,a5,a2,a6,a9,c O Q,c R M,d B F,b4,d O M,f3,l6,e4,e M B,m K E,b6,f O O,j O I,a M G,d I B,m J T,b7,m K G,e I I,f K F,n7,o1,m K I,y3,e M K,e7,h M A,a J I]), ([L9,D4,X1,D7,A0,A1,O7],[a3,a7,a1,a5,a2,a8,a9,m K J,d O M,f3,m0,i Q M,i S F,f O O,a Q M,d D J,h O E,h8,f J M,i J J,f7,e L R,e L S,h R A,i M E]),
  ([N E Q T,K5,N F G K,N D E O,A0,G8,A4,K4],[a2,a8,i G J,b3,h F T,i G F,c T O,j J J]), ([D2,N F G K,X5,A0,X1,P F K M,R5,B3,A4,F5,O7,D4],[a0,a7,a1,a5,a2,a6,a8,a9,e2,c G M,b A A,d4,b2,b0,v4,b3,f O O,c K O,b B M,d1,i3,a S R,b B L,c F Q,c J B,w3,j1,b O D,e I O,e K S,g A M,i R G,c E F,d B F,g Q L,o0,d R F,j4,c I D,m K L,d R M,h E O,h F A,j K E,g G D,c T O,d T D,h I E]),
  ([D4,X1,A0,O7,D7,A1],[a0,a7,a1,a5,a2,a6,d5,a9,j M F,m K K,d O M,f3,d4,l6,b0,m0,e4,m6,f O O,d1,f4,f Q K,d D J,b A K,c F Q,g6,a Q L,f R M,c T K,d7,g A G,m J D,h9,t0,a Q Q,h R F,h R G,i S F,c T O,d B F,j K E,g M T,h Q B,o0,y3]), ([F6,Q1,E3,Q2,D8,A0,X1],[a4,a0,a3,a5,a2,j K E,d J L,b4,n7,b6,c0,f L O,f L T,j J L,d A Q,e M S,g Q K]),
  ([D7,G4],[a4,a0,a3,a7,a1,a5,a2,d5,a9,e2,m J Q,b4,b S L,f3,d O Q,b2,b0,m6,b6,d O S,d O T,c B L,c0,h7,c B R,m3,j O A,f O O,j L K,b Q S,d K J,m K O,b Q R,c4,e3,d8,m J B,q0,g A G,m J D,f4,j2,f R M,m K Q,d G D,h R J,t0,i3,g Q K,x2,w3,d B A,c E O,b O D,i R F,e F R]), ([A4,G9,F5,L3,D2,K3,A0,B1],[a3,a2,a9,e2,m J B,f S L,j L T,v2,y2,j2,g S A,f Q E,h5,m I B,m I D]),
  ([K6,N D J M,E2,M4,A0,R1],[a3,a2,a8,b R G,y9,b3,b I O,f R J,c8,h G T,c T A]), ([E9,E2,A0,A2,J6,A1,M4,R1,Y8],[a3,a5,a2,a8,a9,e2,d S T,b3,d K L,m K T,a S D,f Q B,i A E,f R O,d R K,e K M,h E K,u8,j E T,h I G,c T A]),
  ([E2,A2,A0,A1,D2,J6,M4,Y8],[a4,a0,a3,a5,a2,a9,e2,n8,b4,b6,c0,x2,d K L,m L A,n4,h E S,h F R,d R K,d R M,i A E,i G I,y9]), ([Q1,A2,X2,M4,G9,D2,E3],[a4,a0,a3,a1,g Q K,b4,b2,d B A,b6,c0,x2,i R K,i2,d S L]),
  ([A2,G9,A1,D2,M4,Y8,A0,E3],[a0,a3,a7,a1,a2,a8,a9,e2,h7,b2,b3,m3,a S D,f O O,f R O,m L D,b I I,d K L,b I G,e I D,q4,j4,m L B,i2]), ([R1,A5,A1,E7,K3,K1,G7,G8],[a0,a1,a2,a9,e2,b I I,g T J,b0,d K L,d L D,w4,f A B,e R S,q7,a M K,g T A,i4,i A F,c D Q,e B M,g K O])
]
private def rsD31 : List (List Lit × List Cid) := [
  ([G9,F5,D2,K3,M4,A0,L3,B1],[a4,a0,a3,a1,a2,a8,d5,a9,e2,m J B,m K S,b4,c4,v2,b2,b0,b3,e3,v5,c K O,d O S,j2,b6,i3,a S A,c0,w3,f R O,m L E,h5,m L F,g Q K,x2,d B A,c E O,i A D,i R K,e K M,g E I]), ([F5,D2,A0,M4,B1,K3,L3],[a4,a0,a3,a1,a5,a2,a6,a8,a9,e2,m L G,d J D,v2,d4,b2,b0,b3,v5,b T R,c K O,d O S,b Q K,d1,i3,i M S,a S A,j1,g Q G,f R O,e I O,f A O,i A G,c F Q,c T O,e K M,e O G,f D L,g E J,h F A,g L A,i R L,x8,a I L,d B F,n4,g F S,l L E,j4,u8,c I D,h I I]),
  ([N A E Q,A2,B3,P F K M,U5,N F Q R,M7,B9],[a0,a3,a1,a5,a2,a6,a8,e2,g E D,l6,b0,d2,b3,h R S,h G I,d R S,f7,a E D,n4,d8,b7,a D T,g B R,g A K,c Q R,o1,f I Q,b B O,j1,f K M]), ([A2,Q1,B1,M7,A1,A0,B9],[a4,a0,a3,a1,a5,a2,a6,a8,a9,e2,b4,d A I,d4,l6,b0,d2,b3,v5,b T R,h R S,b6,d R T,d1,d R S,f7,a S A,c L J,d8,g6,b7,b B G,i M S,a Q F,g4,b A O,f L L,f J M,m L J,e K M,i A B,i A G,o1,j1,d S A,b A D]),
  ([L1,P B E M,D2,B1,D4,M4,A1,A0,U9,L9,M3],[a4,a0,a3,a1,a5,a2,a6,a8,a9,e2,d J D,e4,b3,i A I,m6,c K O,b Q K,i A F,i A G,i M S,a I T,g9,j1,b A O,f7,a G S,b A D,i A A,g B I,c M T,a B M,o2,g M Q,g S E,g S G,i R T,c O Q]), ([U9,D4,A1,A0,D2,B1,M4,A7,B9],[a4,a0,a3,a1,a2,a6,a8,e2,n8,d4,v1,b2,l6,b0,e4,b3,c K O,d1,i A G,j1,z2,g B B,w7,g I F,c E J,g6,g9,m L L,a G S,o1,a I K,i A B,f E R,b7,h R B,f7,a J F,g E A,h L F,o2,g M R]),
  ([D4,Q1,B1,A1,A0,M4,B9,D2],[a4,a0,a3,a1,a2,a6,a8,a9,e2,n8,d J D,d4,b2,b0,b3,v5,b T R,c K O,m L K,b Q K,d1,i M S,a S A,m J A,f R O,m L M,e K M,f D L,a G O,g9,n3,g0,w7,g G L,i R L,i R O,g6,l L B,j1,c M T,c O Q,c E B,h O I,i J Q,g S R,f L L,g E G,i K K,g G F]), ([Q1,B9,B1,A1,A0,M4,D2],[a4,a0,a3,a1,a2,a8,d5,a9,e2,m L O,b4,b0,b3,c K O,e3,d8,m J B,b6,a S A,e O M,g0,c0,f R O,q2,e T Q,i R K,f T S,d B A,c E K,e O R]),
  ([D2,M4,B1,A0,K3,L3],[a0,a3,a1,a2,a6,a9,e2,m L I,d4,b0,v5,d O S,d1,m L Q,b I I,d K L,f A B,f Q B,h O F,g0,j L R,d8,g6,d L D,e4,i M S,i A F,f J B,e K M,c F G,a D Q]), ([D4,M7,A0,D5,B1,A1,I3],[a4,a0,a3,a1,a5,a2,a6,d5,e2,c O F,d J D,d4,g2,b2,b0,e M L,m0,e M F,e4,h R S,d1,h M A,a J O,f4,l8,y3,e M S,c E I,a J I,z4,e O G,j L R,g E B,e7,j1,i A F,o2,o6,e Q J,g I F,d I J,g M L,g M O,g M M,b L I,j G A,g M R,y6,j J K,i T G,h L E,o3,d B I,g O J,o0,z2,g6,h L O,x5,v9,d T Q,c J D,i J T]),
  ([M4,K3,A0,B1,L3],[a4,a0,a3,a1,a5,a2,d5,a9,e2,m L R,n8,b4,b0,m6,d O S,e M L,h R S,b6,b S F,l8,y3,e M S,c0,d G A,e O G,j L R,m L S,c4,e3,d8,w4,g A G,x1,g E B,d L D,o2,i A F,g M M,g M O,g T A,g0,h5]), ([X4,F5,K3,K1,D8,A1,A0,F6,B1,I3],[a4,a0,a3,a5,a2,a9,b4,y3,e M S,v5,b6,h5,j J L,j L R,c0,m L F,f L O]),
  ([F5,I3,K3,A0,D8,K1,A1,F6,B1],[a4,a0,a3,a1,a5,a2,a8,a9,e2,h7,m M A,b4,c R L,j3,b0,e M L,f Q R,m6,h R R,h R T,b6,a Q B,b L L,g A G,c T A,b R E,c0,j0,j8,x1,h O S,c K J,h O O,d K T,j E M,v7,n7,i F G,e E O,d B T,v8,h S A,h5,g R O]), ([I3,A8,F6,A0,K3,D8,K1,A1,B1],[a0,a1,a2,a8,a9,e2,m M B,b0,b3,z2,g F E,g0,a K A,w3,f A B,e T A,j J L]),
  ([E8,Y8,F6,A0],[a2,a8,a9,b3,f A B,f B B,j J L]), ([A5,R1,A1,K3,K1,G7,G8,F5],[m L F,h5])
]
private def rsD32 : List (List Lit × List Cid) := [
  ([Y7,N M Q T,A0,J1,E2,J6,F9],[a3,a9,h E K,h E S,j E T,h G Q,c T A]), ([N M Q T,D2,A0,J6,G9,A1,K3,G7,F6],[a4,a0,a3,a7,a1,a5,a2,a8,d5,a9,j J L,b4,c4,d8,f3,b2,b0,f Q R,a K E,e3,e I D,f A B,b6,v5,g0,c0,f L O,m M F,j4,i2,m M G,d R M,i G E,i G G,j E K,h F M,c T A]),
  ([G9,K3,A0,L3,B1],[a4,a0,a3,a1,a2,a8,d5,a9,e2,m L T,b4,c4,d8,b2,b0,m0,b3,e3,d O S,f Q R,b6,f M S,m M D,b L L,j A F,c0,c K O,i3,b O I,q4,w3,i M Q,m M E,q7,g0,m K S,d L D,m M I,b F S,e B E,e J B,f Q B,x6,d K L,x2,i2,j4,g G L,h5,g S O]), ([G4],[a7,a1,a2,a6,d5,e2,m J Q,m K R,b S L,y2,d O T,d E D,c B R,m L T,m M J,f Q R,e4,i Q M,w0,j K G,c B L,f Q L,b S A,f S L,j L R,j O A,h M A,j K E,j L K,c E I,n7,c O Q,e F B,g S G]),
  ([P M Q T,I3,K3,A0],[a4,a0,a1,a5,a2,a6,a8,a9,e2,t3,g8,e M S,f Q B,b Q F,h R T,b Q D,n7,q0,e4,b Q R,m M J]), ([D7,I3,A0,N M Q T],[a4,a0,a3,a7,a1,a5,a2,a6,a8,a9,t3,b4,b2,b3,m6,i T Q,j L E,b6,y4,m3,c0,v7,e M K,f O O,h R J,h R K,d K J,d G D,b O G,j J L,c K I,a S L,b L I,o5,z4,y3,d G G,e7,e Q J]),
  ([F6,I3,A0,K3],[a4,a0,a3,a1,a2,a6,a9,t3,m M L,v1,f Q R,i T Q,j J L,m M M,b M M,e I D,j L R,j K L,a D R,b S A,c B R,b S D,f Q Q,w0,b S G,e4,c F I,c4,d8,m M D]), ([O6,A5,K3,F9],[a0,a3,a1,a2,a6,a9,b0,e4,f A B,c4,d8,w4,g0,e R S,h5,g T A]),
  ([G9,A6,A0,V9,G7,F3,Y8],[a4,a0,a3,a1,a5,a2,d5,e2,t3,b4,g8,c4,b0,a F A,f4,e3,b6,b Q F,e K Q,a E T,z4,c0,f A G,d G I,f L T,q7,d L D,i A F,a I E,e B O,e B R,j L L,i E K,d L F]), ([I3,K3,A0],[a4,a0,a7,a1,a5,a2,a6,e2,t3,m M L,m M O,b4,g8,b2,v4,m M M,d G D,i T S,e M L,j L R,m L T,h R S,b M T,b Q D,l8,y3,m M Q,f4,m M R,z4,f G O,j1,e7,e Q J]),
  ([A5,M7,D4,A6,A0,B1,F9],[a4,a0,a3,a7,a1,a2,a6,a8,a9,e2,t3,b4,d J D,d4,g2,b2,v4,b3,b L J,e I D,f A B,v5,h O F,f G Q,f M G,i Q I,b6,i T S,d1,b L I,y6,i M S,e7,b O A,o3,o6,e Q J,e Q S,n3,e Q O,e R S,j1,b M L,i A G,e B M,e B O,d O S,j F S,j K J,d K K,d M S,j G I,i T D,c G K,d B I,a E L,f D S,l L E,g6,f J B,c F G,x5,a D K,e A E,g B E,i K K]), ([A2,F9,D4,L8,B1,J0],[a0,a3,a1,a5,a2,a6,a8,d4,b2,b0,i O F,d2,b3,d1,j4,b L I,f7,c I D,f I Q,h E M,j1,d R K,i A G]),
  ([F9,B1,D4,A0,A6],[a4,a0,a1,a2,a6,a9,t3,b4,b2,e I D,v5,f Q B,f G Q,i T S,i M S,j L R,b O A,m O A,e7,m M T,e Q O,h4,d G R]), ([B1,D4,A0,K3,A6],[a4,a0,a3,a1,a2,a6,a8,e2,t3,m M S,m O B,g8,i8,g2,b0,m0,f M G,i Q I,i Q K,d O A,b Q D,b Q F,a Q M,b A J,c B R,m L R,f A G,h O G,b A T,f O D,f Q R,j J L,y6,j I F,i Q M,i Q R,b E A,o3,d B F,b D T,i I Q,e A G,f J T,x5]),
  ([D4,A6,K3,A0],[a4,a0,a3,a7,a1,a2,a6,a8,a9,t3,m O D,g8,i8,g2,b0,m0,b3,f M G,f T F,f T G,f T I,i Q K,i T Q,f3,d O Q,b Q F,a Q M,m3,c B F,j M E,c B L,f A G,h O G,f O O,m K O,f O D,y6,d D J,j I B,j K S,j L D,j I F,o3,f R E,b D B,b L I,d G G,b D F,f I Q,e A G,x5]), ([D7,R6,D2,E3,G8],[b Q S,d K J,b Q R,g Q K,d A Q])
]
private def rsD33 : List (List Lit × List Cid) := [
  ([Y7,J0,G9,F5,J6,V0,J5],[a0,a3,a1,h E I,l3,b2,h5,b J K,j4,h E K,i2]), ([A6,K3,A0],[a4,a0,a3,a7,a1,a5,a2,a6,d5,a9,e2,t3,m M S,m O E,b4,g8,b D J,b0,v0,c4,e3,d8,m J B,b6,b Q F,c0,e I I,f A G,f Q G,f L T,g A O,q7,g0,m3,c E K,f O O,b I G,m O F,q4,m M J,b J K,b Q D,m O G,f M M,f L O,a F A,j L R,d K K,a E T,d L D,i A F,a I E,e B O,e B R,j L L,i E K,d L F]),
  ([K3,A0],[a4,a0,a3,a7,a1,a5,a2,a6,d5,a9,e2,t3,m M S,m O I,b4,g8,b D J,b2,b0,v0,x4,b8,e4,b6,b G S,e3,d8,c0,q4,i3,d G G,w3,m M J,b J K,b Q D,f M L,f M M,e I D,f A B,f L O,m M Q,j L R,g0,j4,m O G,i2,d R K,i A E,y9,c A M,m L B,m M I]), ([F9,V9,A0,B1,D8],[a4,a0,a3,a1,a5,a2,a6,a9,e2,t3,m O J,b4,b0,a F A,f A B,v5,f Q B,f M G,b6,a E T,j L R,c4,c0,d E G,q7,f L O,d K K,j A R,i A E,a I E,e B O,e B R,j L L,i E J,d E J,j B S]),
  ([G2,B1,A0,D8],[a4,a0,a3,a1,a5,a2,a6,a9,e2,t3,m O J,b4,d I T,g8,j3,b0,m6,d K L,f M G,b6,j G O,b Q F,f K B,c4,c0,c L S,d E G,g A G,f L S,f L T,a K T,j L R,j L A,d A Q,q0,g Q K,n7,e F B]), ([B1,A8,A0,D8],[a4,a0,a3,a1,a2,a6,a9,e2,t3,m O J,m O L,b4,g8,j3,b2,b0,v5,f M G,i T Q,e I D,f A B,f Q B,m O K,b6,b Q F,f K B,c4,g A O,j L R,h E R,c0,q7,c E K,d E G,f L O,f L T,j A D,j B F,c O G,d A K,d K K,b I G,f Q R,h E E,q4,j B D,h E K,f Q O,i2,j L L,j4,d E J,c D L,j B S,j D O,i E J,g L Q,e B R]),
  ([G9,A0],[a4,a0,a3,a7,a1,a5,a2,d5,a9,e2,t3,m J B,m O J,b4,g8,c4,d8,b0,e3,m6,b D I,b6,b Q F,m O M,g A G,c0,g7,d E S,d E T,j L E,f L T,b S S,c B L,d E Q,m J D,j R B,f O O,j2,f L Q,m O F,b Q R,m M M,q0,e F B,n7]), ([D7,A0],[a4,a0,a3,a7,a1,a2,a6,a9,t3,m O J,m O O,i8,f3,b0,b B J,f T G,f T I,e4,i Q I,a T T,c B F,h K T,m K O,f I T,j K S,j L D,b M A,b M R]),
  ([A0],[a4,a0,a3,a7,a1,a2,a6,e2,t3,m O J,m O O,m O Q,d I T,i8,b0,b B J,b D I,e4,i Q I,i Q K,a T T,b B K,f4,h L F,m O B,b A J,b A G,d O A,j G O,b A T,c B R,d E G,f L I,f R M,j I F,i R G,d B F]), ([J8,W8,A4,U5,P G M Q,P D G M,P F G M],[a3,a5,e R L,f F R,f J S,v2,f7,m J A,d2]),
  ([A8,G2,S3,A4,D4,J4],[a4,a0,a1,a6,t3,m O R,b4,b0,i T S,f F G,b O A,m I K,f F K]), ([G2,D4,A4,B1],[a4,a0,a3,a1,a2,a6,a8,e2,t3,m O R,g8,i8,d4,g2,b2,b0,m0,e4,b3,b R F,b T R,y2,f M G,i Q I,i Q K,b Q F,d1,a Q M,f Q K,f R B,b R E,b A J,f A G,n7,f O A,j1,b A T,y6,a L R,b A E,o3,b A D,m O S,j I F,m O T,g3,v2,g6,i R T,m J I,m J E,w7,e A S]),
  ([D4,A4,B1],[a4,a0,a1,a2,a6,a8,a9,t3,m Q A,b2,b3,f R T,f G Q,i T Q,e I D,f R B,i M S,b L I,j1,m O A,e Q J,e7]), ([E2,A6,X4,E5,F6,B1,A4,A9],[a4,a0,a3,a1,a5,a2,a6,d5,e2,t3,m O R,m Q B,g8,b0,t4,y2,v0,c4,e3,d8,c S J,b Q F,b J M,g A G,l G F,m J D,h E L,e F K,i D T,i E G,g S B,y3,h5,w4,m I I]),
  ([N E Q S,A6,R6,S4,E9,E7,F6],[a2,a6,t3,m O R,i D T,j A B,m I I]), ([A6,L7,U6,J0,X4,B1,A4,S3,N I K R],[a4,a0,a3,a1,a2,a6,d5,e2,t3,m O R,m Q B,g8,g2,b2,b0,f Q K,y2,v0,i T Q,d L K,c4,e3,d8,c S J,b Q F,v6,b J M,l G F,m J D,f A G,n9,c O J,d L E,q7,j L M,f Q Q,m Q D,a L J,i2,z9,o6,j4,h5,c D L,m Q E,e B Q,i7,g K L,j D K,h G L,d E O])
]
private def rsD34 : List (List Lit × List Cid) := [
  ([N F L O,R1,E3,S4,I0,B1,S3,L7],[a4,a0,a2,a6,a9,t3,m O R,h6,b D M,c G E,c J F,d E I,i J R,d A I,v5,i T Q,f A B,d E O,j L M,a E G,a I I,d A K,j D A,f Q Q,g A F,i D Q,j D K,e B Q,g K S]), ([F9,A4,B1],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,e2,c A G,m Q B,b4,v1,b2,b0,m0,a Q R,e M I,f R T,e I D,m6,f A B,f Q A,h Q D,y2,c A F,c4,e3,d8,c R E,c S J,m J B,b6,a Q M,a R A,f Q D,a E F,g A G,g A O,g0,c0,a O T,f O J,e L E,c E K,f L O,f L D,q4,b I M,d A K,j A R,m Q F,m Q G,d B T,n1,m M Q,j4,m I B,i2,m O G,d R L,i D Q,i E F,j D D,g R Q,n9]),
  ([A2,V9,G9,A4,K6,L3],[a4,a0,a3,a1,a5,a2,a6,d5,e2,t3,m J B,b4,d8,l3,b0,d R L,e3,i T Q,j L F,b6,b J M,d R S,i D S,c0,j2,m I B,a T G,a T I,h O S,h Q A,j D M,n9]), ([N E Q S,E9,D8,G2,S4,A4,E7,F6],[a4,a0,a3,a1,a2,a6,t3,m O R,b4,g8,i D T,v0,i T Q,b6,b Q F,b J M,i D S,c0,f L T,m I I,q0,j I G,a T G,a T I,h O S,h Q A,j D M,n9]),
  ([O8,N Q S T,K8,L7,I0,P E F L,D8],[a4,a0,a3,a1,a2,a6,e2,t3,b4,g8,c K O,h O Q,i T Q,b6,b Q F,d E I,c0,n7,h O S,q0,d L J,j K A,i B F,e F F]), ([V9,M5,G2,A4,G9,K6],[a4,a0,a3,a1,a5,a2,d5,a9,e2,t3,m O R,m J B,b4,d I T,g8,c4,d8,c S J,b0,e3,m6,b R E,d K L,d M T,b B B,b6,j G O,j G T,b Q D,b Q F,g A G,e O G,c0,d D D,m J D,m Q J,f L R,f L T,i A D,j2,h5,w4,d L K,e S L,m Q K,q3,e F K,a J B,d O B,m Q L,e F A,i3,g Q K,w3,d A Q,d A S,e S T,f M E,g T F,j K O,d E I]),
  ([D2,M5,G9,G2,A4],[a4,a0,a3,a1,a2,a8,d5,e2,t3,m J B,b4,d I T,g8,d8,v1,b0,b3,e3,b R F,c R A,d K L,b6,j G O,b Q F,i3,m D R,b R E,c0,w3,m J D,f L T,x2,j2,c E O,g Q K,a D F,d A Q,d A S,f Q K,j I G,f M E,e G I,f R I,m I D,a M L,j K O,h5,d E I,g T A]), ([A4,B1],[a4,a0,a3,a1,a5,a2,a6,a8,d5,a9,e2,t3,m Q B,m Q I,b4,d I T,b0,b3,m6,y2,v0,i T Q,c4,e3,d8,b R F,d K L,b6,i T S,j G O,f R B,b J M,y4,g A G,m J D,c0,j9,m Q O,a R Q,f L R,l8,a K F,h O S,h Q A,n9,j D M,f Q Q,i B F,m Q L,d R D,a J B,h5]),
  ([S6,B1],[a4,a0,a3,a7,a1,a2,a6,a9,e2,t3,m O R,m Q Q,b4,d I T,v1,b2,v4,v5,i T Q,d Q L,l5,b6,b M Q,e I L,f Q Q,f Q M,j G O,c0,b M O,a D R,j B D,f Q A,f G L,f M E,d Q A,c F I,i M S,i Q G,m O A,e Q T,e7]), ([V4,B1],[a4,a0,a1,a2,a6,d5,a9,e2,t3,m O R,m Q Q,d I T,g8,b2,a J J,e3,v5,d Q L,l5,b Q F,a J I,e4,i Q I,i M S,i S T,j G O,e I I,a M A,m O A,e R Q,e7]),
  ([B1],[a4,a0,a3,a1,a2,a6,a9,e2,t3,m O R,m Q Q,m Q R,m Q S,b4,d I T,b0,v5,d Q L,l5,j3,f M G,b6,b S I,j G O,f K B,c4,c J A,c0,j B D,e I D,f A B,f L O,g A M,q7,d A K,j A R,c E D,i A E,g K S,e B M]), ([D8],[a4,a0,a3,a7,a1,a5,a2,a6,a9,t3,m O R,m Q T,b4,g8,j3,b0,m6,f M G,g7,f3,j L E,b6,b Q F,f K B,c4,d8,x0,m3,c0,g A G,m J D,f Q D,f O O,f L T,j2,b Q R,d K J,m O F,q0,f L O,t0,f4,n7,z4,l8,j9]),
  ([S3,A5,G2],[a4,a0,a7,a1,a2,a6,d5,t3,m O R,m Q T,m R A,d O B,b4,g8,i8,g2,b2,f3,a J J,e3,i T S,b Q F,j I F,a J I,e4,i Q I,b O A,g3,e7,f4,f A G,e Q O,n3,y6,i R G,o3,i E D,e B Q]), ([A5,G2],[a0,a1,a6,d5,t3,m R A,m R B,b2,a J J,e3,a J I,i Q I,i Q K,e7,a M A,b G B,e Q T,e R L,b G A,b O Q,a L O,h J S]),
  ([A2],[a4,a0,a3,a7,a1,a5,a2,a6,a8,d5,a9,t3,m O R,m Q T,m R A,g8,i8,l6,b0,d2,b3,g7,j L E,e3,b Q F,f7,x0,m3,e4,i Q I,b7,f O O,n7,b A J,f K F,y3,b A I,o1,d S D,v2,i3,h E B,d G G,d R L,i E A,i E B,j I B,i Q T,g3]), ([N I L R],[a4,a0,a3,a7,a1,a2,a6,a8,a9,t3,m O R,m Q T,m R A,m R E,b4,i8,c S J,d4,g2,b2,v4,b3,i T Q,j B G,g3,m R D,b6,f G Q,i Q I,d1,m3,b L I,e I D,f A B,f Q A,h O F,e7,f O O,y6,o6,e Q J,e Q T,n3,d I B,d K J,j I B,o3,e R S,d G G,b O K,i E A,b L Q,e B Q,b M O,d Q A,j K M,c G J,d B G,a E L,f D S,l L E,g6,f J B,c F G,x5,a D K,e A F,g B E,i L G])
]
private def rsD35 : List (List Lit × List Cid) := [
  ([],[a4,a0,a7,a1,a2,a6,a8,d5,t3,m O R,m Q T,m R A,m R E,m R F,b4,b2,m0,b3,i T Q,g7,d O Q,j L E,a J J,e3,m R D,i T S,a Q M,x0,m3,a J I,i Q I,i S F,b L I,b O A,e7,e T S,e Q J,e Q O,e Q T,n3,o3,i Q T,i R G,i E B,j G J,e B Q])
]

private def rupStepsD : StepTree := .node (.node (.node (.node (.node (.leaf rsD0) (.leaf rsD1)) (.node (.leaf rsD2) (.leaf rsD3))) (.node (.node (.leaf rsD4) (.leaf rsD5)) (.node (.leaf rsD6) (.node (.leaf rsD7) (.leaf rsD8))))) (.node (.node (.node (.leaf rsD9) (.leaf rsD10)) (.node (.leaf rsD11) (.leaf rsD12))) (.node (.node (.leaf rsD13) (.leaf rsD14)) (.node (.leaf rsD15) (.node (.leaf rsD16) (.leaf rsD17)))))) (.node (.node (.node (.node (.leaf rsD18) (.leaf rsD19)) (.node (.leaf rsD20) (.leaf rsD21))) (.node (.node (.leaf rsD22) (.leaf rsD23)) (.node (.leaf rsD24) (.node (.leaf rsD25) (.leaf rsD26))))) (.node (.node (.node (.leaf rsD27) (.leaf rsD28)) (.node (.leaf rsD29) (.leaf rsD30))) (.node (.node (.leaf rsD31) (.leaf rsD32)) (.node (.leaf rsD33) (.node (.leaf rsD34) (.leaf rsD35))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_D : checkProof initClausesD origSpecsD rupStepsD = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 9 10 11 <;> first | rfl | exact absurd hv p6⟩
  have he7 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [N B D E,N D J K] := by by_contra hne; exact p8 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 2 7 8 <;> first | rfl | exact absurd ⟨N D J K, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p9⟩
  have he10 : EvalCl fn [N E J K] := ⟨N E J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 3 7 8 <;> first | rfl | exact absurd hv p10⟩
  cases hsp1 : fn 6 9 11 with
  | true =>
    have hsp1E : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, hsp1⟩
    cases hsp2 : fn 5 7 10 with
    | true =>
      have hsp2E : EvalCl fn [P G J M] := ⟨P G J M, List.Mem.head _, hsp2⟩
      have hinitA : ∀ cl ∈ initClausesA, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesA, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
        · exact hsp1E
        · exact hsp2E
      exact checkProof_sound (mono_of_packet hp) hnc hinitA cert_ok_A
    | false =>
      have hsp2E : EvalCl fn [N G J M] := ⟨N G J M, List.Mem.head _, hsp2⟩
      have hinitB : ∀ cl ∈ initClausesB, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesB, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
        · exact hsp1E
        · exact hsp2E
      exact checkProof_sound (mono_of_packet hp) hnc hinitB cert_ok_B
  | false =>
    have hsp1E : EvalCl fn [N I L O] := ⟨N I L O, List.Mem.head _, hsp1⟩
    cases hsp3 : fn 3 8 10 with
    | true =>
      have hsp3E : EvalCl fn [P E K M] := ⟨P E K M, List.Mem.head _, hsp3⟩
      have hinitC : ∀ cl ∈ initClausesC, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesC, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
        · exact hsp1E
        · exact hsp3E
      exact checkProof_sound (mono_of_packet hp) hnc hinitC cert_ok_C
    | false =>
      have hsp3E : EvalCl fn [N E K M] := ⟨N E K M, List.Mem.head _, hsp3⟩
      have hinitD : ∀ cl ∈ initClausesD, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesD, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
        · exact hsp1E
        · exact hsp3E
      exact checkProof_sound (mono_of_packet hp) hnc hinitD cert_ok_D

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4.main
