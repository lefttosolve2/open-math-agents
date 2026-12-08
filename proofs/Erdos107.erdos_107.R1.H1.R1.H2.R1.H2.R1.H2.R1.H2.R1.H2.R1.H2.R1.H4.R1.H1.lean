import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2250 original clauses, 404
learned clauses, 13002 unit-propagation hints, max 96 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [N K M O,N F J M], [N K M O], [N F J K], [P R S T]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m3T A B D G, .m1T A B D O, .m1F A B E F,
  .m1T A B E F, .m2F A B E F, .m1T A B E G, .m3T A B E G, .m3T A B F G, .m1F A B G J, .m3F A B J K, .m2F A D E F,
  .m3F A D E F, .m1T A D E G, .m2T A D E G, .m3F A D E G, .m3T A D E G, .m3T A D E J, .m2T A D F J, .m3F A D F O,
  .m3F A D G O, .m3F A D J K, .m3F A D J O, .m2F A D K O, .m3T A E F G, .m1T A E F J, .m3F A E G J, .m1F A F I J
]
private def sp1 : List (OrigSpec) := [
  .m3F A F J K, .m3F A F J O, .m2F A F K O, .m3F A F K O, .m3T A G I L, .m2F A J K O, .m3F A J K O, .m3F A K M O,
  .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m3T B D E J, .m1T B D F G, .m3T B D F G, .m3F B D F I,
  .m1F B D F J, .m1T B D F J, .m2T B D F J, .m3F B D F J, .m3T B D F J, .m3F B D F K, .m3T B D F K, .m2F B D F O,
  .m2T B D F O, .m3F B D F O, .m3T B D F O, .m2T B D G I, .m3F B D G J, .m1F B D I J, .m1F B D J K, .m3F B D J K
]
private def sp2 : List (OrigSpec) := [
  .m3F B D J O, .m3F B D K O, .m1T B E F I, .m1T B E F J, .m3T B E G I, .m3F B E G J, .m2F B F G I, .m3F B F G I,
  .m3T B F G L, .m1F B F I J, .m3F B F I K, .m3F B F I O, .m2F B F J K, .m3F B F J K, .m3T B G I L, .m3T B G J L,
  .m3F B K M O, .m3T B K M R, .m1F D E F G, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I,
  .m2F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2F D E F J, .m3F D E F J, .m1F D E F K, .m2F D E F K
]
private def sp3 : List (OrigSpec) := [
  .m3F D E F K, .m2F D E F L, .m3F D E F L, .m2F D E F M, .m2F D E F O, .m3F D E F O, .m2F D E G I, .m2T D E G I,
  .m3T D E G I, .m1F D E G J, .m2F D E G J, .m3F D E G J, .m1F D E G K, .m2F D E G K, .m3F D E G K, .m2F D E G L,
  .m1F D E I J, .m1F D E I K, .m3F D E I K, .m2F D E I M, .m3F D E I M, .m1F D E J K, .m2F D E J K, .m3F D E J K,
  .m2F D E J M, .m1F D F G I, .m3F D F G I, .m1T D F G J, .m3F D F G J, .m1F D F I J, .m2F D F I K, .m2F D F I M
]
private def sp4 : List (OrigSpec) := [
  .m3F D F I M, .m1F D F I O, .m3F D F I O, .m2F D F J K, .m3F D F J K, .m2F D F J M, .m3F D F J M, .m3T D F J M,
  .m1F D F J O, .m1T D F J O, .m2F D F J O, .m3F D F J O, .m3T D F J O, .m1F D F K O, .m1T D F K O, .m2F D F K O,
  .m2T D F K O, .m3F D F K O, .m1F D F K R, .m2F D F K R, .m3F D F K R, .m2F D F K S, .m3F D F K S, .m3F D F L O,
  .m3T D F L O, .m1F D F M O, .m1T D F M O, .m3F D F M O, .m3T D F M O, .m1T D F O Q, .m3F D F O R, .m1F D G I J
]
private def sp5 : List (OrigSpec) := [
  .m2T D G I L, .m2F D G J K, .m3F D G J K, .m2T D G J L, .m3T D G J L, .m2F D G K M, .m1F D I J O, .m2T D J K L,
  .m3T D J K L, .m2T D J K M, .m3T D J K O, .m1F D J L M, .m3F D J L O, .m3F D J M O, .m3F D K L M, .m3F D K L O,
  .m2F D K M O, .m3F D K M O, .m3F D K O Q, .m3F D K O R, .m2F E F G I, .m3F E F G I, .m2F E F G J, .m2T E F G J,
  .m1T E F G L, .m2F E F G L, .m2T E F G L, .m1T E F G M, .m2T E F G Q, .m1F E F I J, .m2F E F I K, .m3F E F I K
]
private def sp6 : List (OrigSpec) := [
  .m1T E F I L, .m2T E F I L, .m1T E F J K, .m2F E F J K, .m3F E F J K, .m2T E F J L, .m1T E F J M, .m3T E F J M,
  .m2T E F K L, .m3T E F K L, .m2T E F K M, .m3F E F K O, .m3F E F M O, .m2T E F M Q, .m2T E F O Q, .m1F E G I J,
  .m1T E G I J, .m1F E G I L, .m1T E G I L, .m2F E G I L, .m2T E G I L, .m3F E G I L, .m3T E G I L, .m3T E G I M,
  .m1F E G I Q, .m2T E G I Q, .m3T E G I Q, .m1T E G J K, .m2F E G J K, .m3T E G J K, .m1F E G J L, .m1T E G J L
]
private def sp7 : List (OrigSpec) := [
  .m2T E G J L, .m3F E G J L, .m3T E G J L, .m1T E G J M, .m3T E G J M, .m1T E G K L, .m2T E G K L, .m3T E G K L,
  .m3F E G L M, .m3T E G L Q, .m1F E I J L, .m2T E I J L, .m1F E I J M, .m1F E I J O, .m1F E I J Q, .m2T E I K L,
  .m3T E I K L, .m3F E I L M, .m2T E I L Q, .m3T E I L Q, .m3T E I M Q, .m2T E J K L, .m3T E J K L, .m2F E J K M,
  .m2F E J K R, .m3F E J K R, .m2T E J M Q, .m3F E K L M, .m3F E K M O, .m3T E K M R, .m1T E L Q R, .m3T E L Q R
]
private def sp8 : List (OrigSpec) := [
  .m3T E L Q S, .m2T E L R S, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m1F F G I L, .m3F F G I L, .m1F F G I M,
  .m1F F G I O, .m2F F G I O, .m1F F G I Q, .m1F F G J M, .m1F F G J O, .m1F F G K O, .m2F F G L M, .m3F F G L M,
  .m1T F G O Q, .m2T F I J K, .m1F F I J L, .m2T F I J L, .m1F F I J M, .m1F F I J O, .m1F F I J Q, .m2F F I L M,
  .m3T F I L Q, .m3F F I M O, .m3T F I M Q, .m3T F I M R, .m2T F I O Q, .m3T F I O Q, .m2T F I Q R, .m1F F J K M
]
private def sp9 : List (OrigSpec) := [
  .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m3F F J K Q, .m2F F J K R, .m3F F J K R,
  .m2F F J K S, .m3F F J K S, .m1F F J L M, .m2F F J L M, .m3F F J L M, .m1F F J M O, .m2F F J M O, .m3F F J M O,
  .m2F F J M Q, .m3F F J M Q, .m2F F J M R, .m3F F J M R, .m2T F J O Q, .m2F F J R S, .m3F F J R S, .m1F F K L M,
  .m3F F K L M, .m3F F K L O, .m2F F K L R, .m1F F K M O, .m2F F K M O, .m3F F K M O, .m1F F K M Q, .m2F F K M Q
]
private def sp10 : List (OrigSpec) := [
  .m3F F K M Q, .m2F F K O Q, .m2T F K O Q, .m3F F K O Q, .m3T F K O T, .m2F F K R S, .m3F F K R S, .m1F F K S T,
  .m2F F K S T, .m3F F K S T, .m1T F L Q R, .m1F F M O Q, .m1T F M O Q, .m2T F M O Q, .m3T F M O Q, .m2F F O R S,
  .m3F F O R T, .m2F F O S T, .m3F F O S T, .m2T G I J K, .m3T G I J K, .m1F G I J L, .m2T G I J L, .m1F G I J M,
  .m3T G I K L, .m2F G I K M, .m3T G I K M, .m1F G I L M, .m1T G I L M, .m2F G I L M, .m3T G I L M, .m1T G I L O
]
private def sp11 : List (OrigSpec) := [
  .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m1T G I L R, .m2T G I L R, .m1T G I M O, .m3F G I M O, .m3T G I M O,
  .m2T G I M Q, .m3T G I M Q, .m3T G I M R, .m1T G I O Q, .m2T G I O Q, .m3T G I O Q, .m2T G I Q R, .m3T G I Q R,
  .m2T G J K L, .m2F G J K O, .m3F G J K O, .m2F G J L O, .m2F G J M O, .m3F G J M O, .m1T G K M R, .m3T G K M R,
  .m1T G L M O, .m3T G L M O, .m1T G L M R, .m3T G L M R, .m3T G L O R, .m1T G L Q R, .m2F G L Q R, .m3F G L Q R
]
private def sp12 : List (OrigSpec) := [
  .m3T G L Q R, .m2F G O Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m3T I J K O, .m1T I J K R,
  .m2T I J K R, .m3T I J K R, .m3T I J K S, .m2T I J L Q, .m3F I J M O, .m2F I J M Q, .m3F I J M Q, .m2T I J M R,
  .m3T I J M R, .m1T I J O Q, .m2T I J O R, .m2F I K M O, .m3F I K M O, .m1F I K M R, .m1T I K M R, .m3T I K M R,
  .m1T I K O Q, .m2T I K O Q, .m2T I K O R, .m3T I K O R, .m2T I K R T, .m1T I L M O, .m2T I L M O, .m3T I L M O
]
private def sp13 : List (OrigSpec) := [
  .m1T I L M R, .m1T I L O R, .m2F I L O R, .m1T I L Q R, .m2T I L Q R, .m3T I L Q R, .m1T I M O Q, .m3T I M O Q,
  .m1F I M O R, .m3F I M O R, .m3T I M O R, .m2F I M O S, .m1F I M Q R, .m2T I M Q R, .m3F I M Q R, .m3T I M Q R,
  .m2F I M Q S, .m2T I M Q S, .m3F I M Q S, .m3T I M Q S, .m2F I M R S, .m2F I O Q R, .m3F I O Q R, .m1T I O Q S,
  .m2T I O Q T, .m3T I O Q T, .m3T I Q R S, .m2F I Q R T, .m1T J K L O, .m3T J K L R, .m1F J K M O, .m1T J K M O
]
private def sp14 : List (OrigSpec) := [
  .m2F J K M O, .m3F J K M O, .m1T J K M R, .m2F J K M R, .m3T J K M S, .m1F J K O R, .m2T J K O R, .m3F J K O R,
  .m1F J K O S, .m1T J K O S, .m1F J K Q R, .m3F J K Q S, .m1F J K R S, .m3F J K R S, .m2T J L M O, .m3T J L M O,
  .m1F J L M Q, .m2F J L M R, .m1F J M O Q, .m2T J M O Q, .m3F J M O Q, .m3T J M O R, .m3F J M O T, .m2T J M Q R,
  .m3F J M Q R, .m3T J M Q R, .m2F J M S T, .m2F J O Q R, .m3F J O Q R, .m2F K L O Q, .m2F K L O R, .m2F K L Q R
]
private def sp15 : List (OrigSpec) := [
  .m1F K M O Q, .m2F K M O Q, .m1F K M O R, .m2F K M O S, .m3F K M O T, .m2F K M Q S, .m3F K M Q S, .m2F K M R S,
  .m3F K M R S, .m2F K M S T, .m2F K O Q R, .m3F K O Q R, .m1F K O R T, .m2F K O S T, .m3F K O S T, .m2F K Q R S,
  .m2F K Q S T, .m2T K Q S T, .m3F K Q S T, .m3T K Q S T, .m2T K R S T, .m3T K R S T, .m1T L M O Q, .m2T L M O Q,
  .m3T L M O Q, .m1T L M O R, .m3T L M O R, .m2T L M Q R, .m2F L O Q R, .m3F L O Q R, .m3F L O R T, .m2F M O Q R
]
private def sp16 : List (OrigSpec) := [
  .m1T M O Q S, .m2F M O Q S, .m3F M O Q S, .m2F M O R S, .m2F M Q R S, .m3T M Q R S, .m3F M Q R T, .m2F M Q S T,
  .m2T M R S T, .m3T M R S T, .m1F O Q R S, .m2F O Q R S, .m3F O Q R S, .m3F O Q R T, .m2F O Q S T, .m2T O R S T,
  .m2T Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L,
  .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F O, .k5 A B D G I, .k5 A B D I L
]
private def sp17 : List (OrigSpec) := [
  .k5 A B D J L, .k5 A B D K L, .k5 A B D K M, .k5 A B E F G, .k5 A B E F Q, .k5 A B E G I, .k5 A B E G L, .k5 A B E G Q,
  .k5 A B E I L, .k5 A B E I Q, .k5 A B E J L, .k5 A B E L Q, .k5 A B F G L, .k5 A B F G M, .k5 A B F G Q, .k5 A B F I L,
  .k5 A B F J L, .k5 A B F J M, .k5 A B F K M, .k5 A B G I L, .k5 A B G I Q, .k5 A B G J L, .k5 A B G L Q, .k5 A B I L Q,
  .k5 A D E F G, .k5 A D E F Q, .k5 A D E G L, .k5 A D E G Q, .k5 A D E I Q, .k5 A D E L Q, .k5 A D F G L, .k5 A D F I M
]
private def sp18 : List (OrigSpec) := [
  .k5 A D F J L, .k5 A D F J M, .k5 A D G I L, .k5 A D G J L, .k5 A D I L R, .k5 A D J K L, .k5 A D J M Q, .k5 A D J M R,
  .k5 A E F G L, .k5 A E F G Q, .k5 A E F J L, .k5 A E F K L, .k5 A E F L R, .k5 A E G I L, .k5 A E G I M, .k5 A E G I Q,
  .k5 A E G L Q, .k5 A E G O Q, .k5 A E I K L, .k5 A E I L Q, .k5 A E I L R, .k5 A E I M Q, .k5 A E I M R, .k5 A E J K L,
  .k5 A F G Q R, .k5 A F I L R, .k5 A F J M O, .k5 A F J M Q, .k5 A G I K L, .k5 A G I L Q, .k5 A G I L R, .k5 A G I M Q
]
private def sp19 : List (OrigSpec) := [
  .k5 A G I M R, .k5 A G I Q R, .k5 A G I Q S, .k5 A G J K L, .k5 A G L M O, .k5 A I J K L, .k5 A J K M Q, .k5 B D E F G,
  .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F O, .k5 B D E F Q, .k5 B D E G I,
  .k5 B D E G J, .k5 B D E G K, .k5 B D E G L, .k5 B D E G O, .k5 B D E G Q, .k5 B D E I L, .k5 B D E I Q, .k5 B D E J L,
  .k5 B D E J M, .k5 B D E J O, .k5 B D E J Q, .k5 B D E K L, .k5 B D E K M, .k5 B D E L Q, .k5 B D E M Q, .k5 B D E O Q
]
private def sp20 : List (OrigSpec) := [
  .k5 B D F G L, .k5 B D F G Q, .k5 B D F I L, .k5 B D F I M, .k5 B D F I O, .k5 B D F I Q, .k5 B D F J L, .k5 B D F J M,
  .k5 B D F J O, .k5 B D F J Q, .k5 B D F K L, .k5 B D F K M, .k5 B D F K O, .k5 B D F K R, .k5 B D F L O, .k5 B D F L R,
  .k5 B D F M Q, .k5 B D F O Q, .k5 B D G I L, .k5 B D G I Q, .k5 B D G J K, .k5 B D G J L, .k5 B D G K L, .k5 B D G L O,
  .k5 B D G L Q, .k5 B D G L R, .k5 B D G M O, .k5 B D G M Q, .k5 B D I K L, .k5 B D I L O, .k5 B D I L Q, .k5 B D I L R
]
private def sp21 : List (OrigSpec) := [
  .k5 B D I M O, .k5 B D I M Q, .k5 B D I M R, .k5 B D J K L, .k5 B D J L O, .k5 B D J M Q, .k5 B D J M R, .k5 B D K L M,
  .k5 B D K M Q, .k5 B E F G L, .k5 B E F G Q, .k5 B E F J L, .k5 B E F K L, .k5 B E F L O, .k5 B E F L R, .k5 B E G I L,
  .k5 B E G I M, .k5 B E G I Q, .k5 B E G J L, .k5 B E G J M, .k5 B E G K L, .k5 B E G L Q, .k5 B E G O Q, .k5 B E G Q R,
  .k5 B E I K L, .k5 B E I L Q, .k5 B E I L R, .k5 B E I L T, .k5 B E I M Q, .k5 B E I M R, .k5 B E I O Q, .k5 B E I Q R
]
private def sp22 : List (OrigSpec) := [
  .k5 B E J K L, .k5 B E J L O, .k5 B E J M O, .k5 B E J M Q, .k5 B E J M R, .k5 B F G L Q, .k5 B F G L R, .k5 B F G O Q,
  .k5 B F G Q R, .k5 B F I L Q, .k5 B F I M Q, .k5 B F I M R, .k5 B F J M Q, .k5 B F J M R, .k5 B F L Q R, .k5 B G I J K,
  .k5 B G I J Q, .k5 B G I K L, .k5 B G I L O, .k5 B G I L Q, .k5 B G I L R, .k5 B G I L T, .k5 B G I M O, .k5 B G I M Q,
  .k5 B G I M R, .k5 B G I O Q, .k5 B G I Q R, .k5 B G I Q T, .k5 B G J K L, .k5 B G J L Q, .k5 B G J M Q, .k5 B G J M R
]
private def sp23 : List (OrigSpec) := [
  .k5 B G L M O, .k5 B G L O Q, .k5 B G L Q R, .k5 B G L R S, .k5 B I J K L, .k5 B I J K R, .k5 B I L O Q, .k5 B I L Q R,
  .k5 B I M Q R, .k5 B I M Q S, .k5 B J K M R, .k5 B K M S T, .k5 B K R S T, .k5 D E G I L, .k5 D E J K L, .k5 D F G L Q,
  .k5 D F G L R, .k5 D F G M Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O Q, .k5 D F I Q R, .k5 D F J M O, .k5 D F J M Q,
  .k5 D F J O Q, .k5 D F M Q R, .k5 D F O Q S, .k5 D F O Q T, .k5 D G I L Q, .k5 D G I M Q, .k5 D G J K L, .k5 D G J M Q
]
private def sp24 : List (OrigSpec) := [
  .k5 D G J M R, .k5 D I J K L, .k5 D I J K R, .k5 D I M O Q, .k5 D I O Q T, .k5 D J K M Q, .k5 D L M O R, .k5 E F G L Q,
  .k5 E F G L R, .k5 E F G O Q, .k5 E F G O R, .k5 E F G Q R, .k5 E F I L Q, .k5 E F I L R, .k5 E F I M O, .k5 E F I M Q,
  .k5 E F I M R, .k5 E F I O Q, .k5 E F J L O, .k5 E F J L Q, .k5 E F J L R, .k5 E F J M O, .k5 E F J M Q, .k5 E F J M R,
  .k5 E F J O Q, .k5 E F L O Q, .k5 E F L Q R, .k5 E F M O Q, .k5 E G I J K, .k5 E G I K L, .k5 E G I L M, .k5 E G I L O
]
private def sp25 : List (OrigSpec) := [
  .k5 E G I L Q, .k5 E G I L R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I M S, .k5 E G I O Q, .k5 E G I O R,
  .k5 E G I Q R, .k5 E G I Q S, .k5 E G I Q T, .k5 E G I R T, .k5 E G J K L, .k5 E G J L O, .k5 E G J L Q, .k5 E G J L R,
  .k5 E G J M O, .k5 E G J M Q, .k5 E G J M R, .k5 E G J O Q, .k5 E G K M Q, .k5 E G K M R, .k5 E G K O Q, .k5 E G L M O,
  .k5 E G L O Q, .k5 E G L O T, .k5 E G L Q R, .k5 E G L R S, .k5 E G M Q R, .k5 E G Q S T, .k5 E I J K L, .k5 E I J K R
]
private def sp26 : List (OrigSpec) := [
  .k5 E I J K S, .k5 E I K M Q, .k5 E I K O Q, .k5 E I L M O, .k5 E I L O Q, .k5 E I L O T, .k5 E I L Q R, .k5 E I M O Q,
  .k5 E I M Q R, .k5 E I M Q S, .k5 E I M Q T, .k5 E I O Q T, .k5 E I Q R T, .k5 E I Q S T, .k5 E J K L O, .k5 E J K M Q,
  .k5 E J K M R, .k5 E J K O Q, .k5 E J L M O, .k5 E J M O Q, .k5 E J M Q R, .k5 E K M Q R, .k5 E K M S T, .k5 E K R S T,
  .k5 E L M O Q, .k5 E L M O R, .k5 E L M O T, .k5 E L O Q T, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 E Q R S T
]
private def sp27 : List (OrigSpec) := [
  .k5 F G L M O, .k5 F G L Q R, .k5 F I J K L, .k5 F I J K M, .k5 F I J K R, .k5 F I M O Q, .k5 F I M Q R, .k5 F J L M O,
  .k5 F J M O Q, .k5 F J M Q R, .k5 F K R S T, .k5 F L M O Q, .k5 F L M O R, .k5 F L R S T, .k5 F O Q S T, .k5 F O R S T,
  .k5 F Q R S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K R, .k5 G I J K S, .k5 G I K M R, .k5 G I K O Q,
  .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L O Q, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q T, .k5 G I M O Q
]
private def sp28 : List (OrigSpec) := [
  .k5 G I M O R, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M R S, .k5 G I O Q T, .k5 G I Q R T,
  .k5 G I R S T, .k5 G J K M Q, .k5 G J K M S, .k5 G J K O Q, .k5 G J K Q R, .k5 G J L O R, .k5 G J L Q R, .k5 G J M O Q,
  .k5 G J M O R, .k5 G J M O T, .k5 G K M Q R, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O Q, .k5 G L M O R, .k5 G L M O T,
  .k5 G L M S T, .k5 G L O Q T, .k5 G L Q R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G L R S T, .k5 G Q R S T, .k5 I J K L M
]
private def sp29 : List (OrigSpec) := [
  .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L T, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K O Q,
  .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q T, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O,
  .k5 I J L M Q, .k5 I J L O Q, .k5 I J L Q R, .k5 I J M O Q, .k5 I J M O R, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q T,
  .k5 I J O Q T, .k5 I J O S T, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M Q R, .k5 I K O R T, .k5 I K O S T
]
private def sp30 : List (OrigSpec) := [
  .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O T, .k5 I L O Q T, .k5 I L Q R T, .k5 I L Q S T,
  .k5 I L R S T, .k5 I M O Q T, .k5 I M O S T, .k5 I M Q R T, .k5 I M Q S T, .k5 I M R S T, .k5 I O R S T, .k5 I Q R S T,
  .k5 J M Q S T, .k5 J M R S T, .k5 J O R S T, .k5 J Q R S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q T, .k5 L M O R S,
  .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T
]
private def sp31 : List (OrigSpec) := [
  .k5 L Q R S T, .k5 M Q R S T, .k6 A B D F I J, .k6 A B D F J K, .k6 A B D F K M, .k6 A B D F K O, .k6 A B D F K R, .k6 A B D F K S,
  .k6 A B D F K T, .k6 A B D F L M, .k6 A B D F L R, .k6 A B D F M O, .k6 A B D F O Q, .k6 A B D F O R, .k6 A B D F O S, .k6 A B D F O T,
  .k6 A B D F Q S, .k6 A B D F R S, .k6 A B D F S T, .k6 A B D G I J, .k6 A B D G K O, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J K S,
  .k6 A B D J K T, .k6 A B D J M O, .k6 A B D K M O, .k6 A B D K O S, .k6 A B D K Q R, .k6 A B D K R S, .k6 A B D K S T, .k6 A B D O R S
]
private def sp32 : List (OrigSpec) := [
  .k6 A B D O S T, .k6 A B E F J K, .k6 A B E F K S, .k6 A B E F K T, .k6 A B E F O S, .k6 A B E F S T, .k6 A B E G I J, .k6 A B E G M O,
  .k6 A B E J K O, .k6 A B F J K O, .k6 A B F J K S, .k6 A B F J R S, .k6 A B F K M O, .k6 A B F K R S, .k6 A B F K S T, .k6 A B F O Q R,
  .k6 A B F O R S, .k6 A B F O S T, .k6 A B J O R S, .k6 A B K M Q R, .k6 A B K O Q R, .k6 A B K O S T, .k6 A B O Q R S, .k6 A D E F J K,
  .k6 A D E F K O, .k6 A D E F K S, .k6 A D E F M O, .k6 A D E F O S, .k6 A D E F R S, .k6 A D E F S T, .k6 A D E J K O, .k6 A D E K M O
]
private def sp33 : List (OrigSpec) := [
  .k6 A D E K R S, .k6 A D F G I J, .k6 A D F J K O, .k6 A D F J K S, .k6 A D F J M O, .k6 A D F K M O, .k6 A D F K R S, .k6 A D F K S T,
  .k6 A D F M O S, .k6 A D F M O T, .k6 A D F M Q R, .k6 A D F M S T, .k6 A D F O R S, .k6 A D F O S T, .k6 A D G J K S, .k6 A D J K S T,
  .k6 A D J M R S, .k6 A D K M Q R, .k6 A D K M Q S, .k6 A D K O S T, .k6 A D O Q R S, .k6 A D O Q R T, .k6 A E F G I J, .k6 A E F J K O,
  .k6 A E F J K S, .k6 A E F K M O, .k6 A E F K S T, .k6 A E F O S T, .k6 A E G I K R, .k6 A E G J K M, .k6 A E G J K O, .k6 A E G J K R
]
private def sp34 : List (OrigSpec) := [
  .k6 A E G J K S, .k6 A E G J R S, .k6 A E G L M R, .k6 A E O Q R S, .k6 A F J K M O, .k6 A F J K O S, .k6 A F J K R S, .k6 A F J K S T,
  .k6 A F J M O T, .k6 A F J M R S, .k6 A F J O S T, .k6 A F K M Q R, .k6 A F K M Q S, .k6 A F K M R S, .k6 A F K O Q R, .k6 A F O Q R S,
  .k6 A J K O S T, .k6 A K M O Q R, .k6 A K M O Q T, .k6 A K M Q R S, .k6 A K O Q R S, .k6 A K O Q R T, .k6 B D F G I J, .k6 B D F J K M,
  .k6 B D F J K O, .k6 B D F J K Q, .k6 B D F J K R, .k6 B D F J K S, .k6 B D F J K T, .k6 B D F J M O, .k6 B D F K M O, .k6 B D F K O S
]
private def sp35 : List (OrigSpec) := [
  .k6 B D F K R S, .k6 B D F K S T, .k6 B D F M O S, .k6 B D F M O T, .k6 B D F M Q S, .k6 B D F M R S, .k6 B D F M S T, .k6 B D F O Q R,
  .k6 B D F O Q T, .k6 B D F O R S, .k6 B D F O S T, .k6 B D J K M O, .k6 B D J K O R, .k6 B D J K O S, .k6 B D J K R S, .k6 B D J K S T,
  .k6 B D J M R S, .k6 B D J M S T, .k6 B D J O S T, .k6 B D K M Q R, .k6 B D K M Q S, .k6 B D K M R S, .k6 B D K O Q R, .k6 B D K O S T,
  .k6 B D O Q R S, .k6 B E F G I J, .k6 B E F J K S, .k6 B E F K M O, .k6 B E F K S T, .k6 B E J K R S, .k6 B F G I K R, .k6 B F G J K S
]
private def sp36 : List (OrigSpec) := [
  .k6 B F I M O S, .k6 B F J K M O, .k6 B F J K R S, .k6 B F J K S T, .k6 B F J M O T, .k6 B F J M Q S, .k6 B F J M R S, .k6 B F K M Q R,
  .k6 B F K M R S, .k6 B F K O Q R, .k6 B F K O S T, .k6 B F O Q R S, .k6 B J K O S T, .k6 B K M O Q R, .k6 B K M O Q S, .k6 B K M O R S,
  .k6 B K M Q R T, .k6 B K O Q R S, .k6 B K O Q R T, .k6 D E F G I J, .k6 D E F J K O, .k6 D E F J K R, .k6 D E F J K S, .k6 D E F J K T,
  .k6 D E F J L M, .k6 D E F J M O, .k6 D E F J Q S, .k6 D E F J R S, .k6 D E F K M O, .k6 D E F K O R, .k6 D E F K O S, .k6 D E F K Q R
]
private def sp37 : List (OrigSpec) := [
  .k6 D E F K R S, .k6 D E F K S T, .k6 D E F M O T, .k6 D E F M Q S, .k6 D E F M R S, .k6 D E F M S T, .k6 D E F O Q R, .k6 D E F O R S,
  .k6 D E F O S T, .k6 D E G I J M, .k6 D E G I J O, .k6 D E G I J Q, .k6 D E G I L M, .k6 D E G I Q R, .k6 D E G J K O, .k6 D E G J K R,
  .k6 D E G J K S, .k6 D E G J M O, .k6 D E G K M O, .k6 D E G L M Q, .k6 D E G L M R, .k6 D E G L R S, .k6 D E G M R S, .k6 D E I J M O,
  .k6 D E I J M R, .k6 D E I K M O, .k6 D E I O R S, .k6 D E J K M O, .k6 D E J K O R, .k6 D E J K O S, .k6 D E J K Q S, .k6 D E J K R S
]
private def sp38 : List (OrigSpec) := [
  .k6 D E J K S T, .k6 D E J M O S, .k6 D E J M O T, .k6 D E J M Q S, .k6 D E J M R S, .k6 D E K L Q R, .k6 D E K M O R, .k6 D E K M Q R,
  .k6 D E K M R S, .k6 D E K O Q R, .k6 D E K O S T, .k6 D E K Q S T, .k6 D E O Q R S, .k6 D E O Q R T, .k6 D F G I J O, .k6 D F G I K R,
  .k6 D F G I L M, .k6 D F G I Q R, .k6 D F G J K O, .k6 D F G J K S, .k6 D F G M Q S, .k6 D F I K O R, .k6 D F I M O S, .k6 D F J K M O,
  .k6 D F J K O R, .k6 D F J K O S, .k6 D F J K Q R, .k6 D F J K Q S, .k6 D F J K R S, .k6 D F J K R T, .k6 D F J K S T, .k6 D F J M O Q
]
private def sp39 : List (OrigSpec) := [
  .k6 D F J M O R, .k6 D F J M O S, .k6 D F J M O T, .k6 D F J M Q S, .k6 D F J M R S, .k6 D F J O S T, .k6 D F J Q S T, .k6 D F K M O Q,
  .k6 D F K M O S, .k6 D F K M Q R, .k6 D F K M Q S, .k6 D F K M R S, .k6 D F K O Q R, .k6 D F O Q R S, .k6 D F O Q R T, .k6 D G I J M O,
  .k6 D G I K M O, .k6 D G I M O S, .k6 D G J K M O, .k6 D G J K O R, .k6 D G J K O S, .k6 D G J K Q R, .k6 D G J K R S, .k6 D G J M O S,
  .k6 D G J M R S, .k6 D G L M R S, .k6 D I O Q R S, .k6 D J K M O R, .k6 D J K M O S, .k6 D J K M R S, .k6 D J K O Q R, .k6 D J M O S T
]
private def sp40 : List (OrigSpec) := [
  .k6 D J M Q R S, .k6 D J O Q R S, .k6 D K M O Q R, .k6 D K M Q R S, .k6 D K M Q R T, .k6 D K O Q R S, .k6 D K O Q R T, .k6 E F G I J M,
  .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I L M, .k6 E F G J K O, .k6 E F G J K S, .k6 E F I L Q R,
  .k6 E F I M O Q, .k6 E F I M O S, .k6 E F I M R S, .k6 E F J K M O, .k6 E F J K O R, .k6 E F J K O S, .k6 E F J K O T, .k6 E F J K Q R,
  .k6 E F J K R S, .k6 E F J K R T, .k6 E F J K S T, .k6 E F J M O S, .k6 E F J M O T, .k6 E F J M Q S, .k6 E F K M Q R, .k6 E F K M Q S
]
private def sp41 : List (OrigSpec) := [
  .k6 E F K M R S, .k6 E F M O Q R, .k6 E F O Q R S, .k6 E G I J M O, .k6 E G I J Q R, .k6 E G I K M O, .k6 E G J K M O, .k6 E G J K R S,
  .k6 E G K M Q R, .k6 E G L M Q R, .k6 E G L Q R S, .k6 E G O Q R T, .k6 E I O Q R S, .k6 E K M O Q R, .k6 E K M Q R S, .k6 E K M Q R T,
  .k6 E K O Q R S, .k6 F G I J M O, .k6 F G I J Q R, .k6 F G I J S T, .k6 F G I K M O, .k6 F G I K O R, .k6 F G I K Q R, .k6 F G I K R S,
  .k6 F G I K S T, .k6 F G I L M R, .k6 F G I L Q R, .k6 F G I L R S, .k6 F G I M O S, .k6 F G I M O T, .k6 F G I M Q R, .k6 F G I M Q S
]
private def sp42 : List (OrigSpec) := [
  .k6 F G I M R S, .k6 F G I O R S, .k6 F G J K M O, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K Q R, .k6 F G J K R S, .k6 F G J K S T,
  .k6 F G J L Q S, .k6 F G J M O R, .k6 F G J M O T, .k6 F G J M Q S, .k6 F G J M R S, .k6 F G J O R S, .k6 F G J O S T, .k6 F G K L Q R,
  .k6 F G K L R S, .k6 F G K M Q R, .k6 F G K M Q S, .k6 F G K M R S, .k6 F G L M Q R, .k6 F G L O Q R, .k6 F G L Q R S, .k6 F G M O Q R,
  .k6 F G O Q R S, .k6 F I L M O Q, .k6 F I L O Q R, .k6 F I L Q R S, .k6 F I M O S T, .k6 F I M Q R S, .k6 F I M Q S T, .k6 F I O Q R S
]
private def sp43 : List (OrigSpec) := [
  .k6 F J K M O R, .k6 F J K M O S, .k6 F J K M O T, .k6 F J K M Q R, .k6 F J K M Q S, .k6 F J K M R S, .k6 F J K M R T, .k6 F J K M S T,
  .k6 F J K O Q R, .k6 F J K O R S, .k6 F J K O S T, .k6 F J L M R S, .k6 F J L O Q R, .k6 F J M O Q R, .k6 F J M O S T, .k6 F J M Q R S,
  .k6 F J M Q S T, .k6 F J O Q R S, .k6 F J O Q R T, .k6 F K L O Q R, .k6 F K L Q R S, .k6 F K M O Q R, .k6 F K M Q R S, .k6 F K M Q R T,
  .k6 F K M Q S T, .k6 F K O Q R S, .k6 F K O Q R T, .k6 F M O Q R S, .k6 F M O Q R T, .k6 I M O Q R T, .k6 J K M Q R S, .k6 J M O Q R S
]
private def sp44 : List (OrigSpec) := [
  .k6 J M O Q R T, .k6 K L O Q R S, .k6 K L O Q R T, .k6 K M O Q R S, .k6 K M O Q R T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G,
  .j44 A I D E B F, .j44 A I D E B G, .j44 A I D F B E, .j44 A I D F B G, .j44 A J B D E G, .j44 A J B D E I, .j44 A J B D G I, .j44 A J B E G I,
  .j44 A J B F E G, .j44 A J B F E I, .j44 A J B F G I, .j44 A J D E B G, .j44 A J D E B I, .j44 A J D E G I, .j44 A J D F B E, .j44 A J D F B G,
  .j44 A J D F B I, .j44 A J D F E G, .j44 A J D F G I, .j44 A J D G B E, .j44 A J D G E I, .j44 A J E F B G, .j44 A J E F G I, .j35 A J B E G I
]
private def sp45 : List (OrigSpec) := [
  .j35 A J D B E G, .j35 A J D B E I, .j35 A J D B G I, .j35 A J D E F I, .j35 A J D E G I, .j35 A J D F G I, .j35 A J F B D G, .j35 A J F B D I,
  .j35 A J F B E G, .j35 A J F B E I, .j35 A J F B G I, .j35 A J F D E G, .j35 A J F D E I, .j35 A J F E G I, .j44 A K B D F J, .j44 A K B F D G,
  .j44 A K B F D J, .j44 A K D F B E, .j35 A K B B D J, .j35 A K B E F J, .j35 A K D B E F, .j35 A K D B E J, .j35 A K F B D G, .j35 A K F B D J,
  .j35 A K F D E G, .j44 A M D K G I, .j44 A M F J E G, .j44 A M J K G I, .j35 A M K B D F, .j35 A M K B D I, .j35 A M K B D J, .j35 A M K B E I
]
private def sp46 : List (OrigSpec) := [
  .j35 A M K B F I, .j35 A M K B F J, .j35 A M K D E F, .j35 A M K D E I, .j35 A M K D E J, .j35 A M K D F J, .j35 A M K D G L, .j35 A M K F J L,
  .j44 A O D F G I, .j35 A O B D F K, .j35 A O B D J M, .j35 A O D B D F, .j35 A O D B E F, .j35 A O D B F K, .j35 A O D D G K, .j35 A O D E F K,
  .j35 A O D F J K, .j35 A O D F J M, .j35 A O D G I M, .j35 A O D G J M, .j35 A O E D F K, .j35 A O E F J K, .j35 A O E F J M, .j35 A O F B D F,
  .j35 A O F B D G, .j35 A O F B D J, .j35 A O F B D K, .j35 A O F B E J, .j35 A O F B J K, .j35 A O F D E K, .j35 A O F D G K, .j35 A O F E J K
]
private def sp47 : List (OrigSpec) := [
  .j35 A O F F J K, .j35 A O F G J M, .j35 A O K B D F, .j35 A O K B D J, .j35 A O K D E F, .j35 A O K D E J, .j35 A O K D F J, .j35 A O K D F M,
  .j35 A O K D I M, .j35 A O K D J M, .j35 A O K E G M, .j35 A O K F J M, .j35 A O K G I M, .j44 B I D E F G, .j44 B I D F E G, .j44 B J D E E F,
  .j44 B J D E E G, .j44 B J D E G I, .j44 B J D F E G, .j44 B J D F E I, .j44 B J D F G I, .j44 B J D G E I, .j44 B J E F G I, .j35 B J D E F I,
  .j35 B J D E G I, .j35 B J D F G I, .j35 B J F E G I, .j44 B K D E E F, .j44 B K D E F J, .j44 B K D E G I, .j44 B K D E G J, .j44 B K D F E G
]
private def sp48 : List (OrigSpec) := [
  .j44 B K D F G J, .j35 B K D D F J, .j35 B K D E F J, .j35 B K D E G J, .j35 B K F D G J, .j35 B K F E G J, .j35 B K J D F J, .j44 B L D F E I,
  .j44 B L D F G I, .j44 B L D J E I, .j44 B L D J G I, .j44 B L D K E F, .j44 B L D K E G, .j44 B L D K E I, .j44 B L D K G I, .j44 B L F J E G,
  .j44 B L F K D G, .j44 B L G I D G, .j44 B L G I E G, .j35 B L K E G I, .j44 B M D F E I, .j44 B M D F G L, .j44 B M D F I J, .j44 B M D F I L,
  .j44 B M D G I L, .j44 B M D J E I, .j44 B M D J E L, .j44 B M D J G L, .j44 B M D K E F, .j44 B M D K E G, .j44 B M D K E I, .j44 B M D K E J
]
private def sp49 : List (OrigSpec) := [
  .j44 B M D K F I, .j44 B M D K G L, .j44 B M E J G I, .j44 B M E J G L, .j44 B M E K I L, .j44 B M F J E I, .j44 B M F J G L, .j44 B M F K D G,
  .j44 B M F K D I, .j44 B M F K E I, .j35 B M K D F J, .j35 B M K D I L, .j35 B M K D J L, .j35 B M K E G I, .j35 B M K E G J, .j35 B M K E G L,
  .j44 B O D E I M, .j44 B O D F E I, .j44 B O D F E L, .j44 B O D F G I, .j44 B O D F I J, .j44 B O D F K L, .j44 B O D F K M, .j44 B O F K D J,
  .j35 B O D E F K, .j35 B O D E I J, .j35 B O D E J M, .j35 B O D F G I, .j35 B O D F J K, .j35 B O D I J M, .j35 B O F D G J, .j35 B O F D G K
]
private def sp50 : List (OrigSpec) := [
  .j35 B O F D J K, .j35 B O F D J M, .j35 B O F D K M, .j35 B O F E J M, .j35 B O J D I M, .j35 B O K D F J, .j35 B O K D I M, .j35 B O K D J M,
  .j35 B O K E I M, .j35 B O K F G I, .j35 B O K F I M, .j35 B Q O D J M, .j35 D J E F G I, .j35 D J F E G I, .j35 D J F F G I, .j35 D K F E F J,
  .j35 D K F E G J, .j35 D K J E F J, .j44 D L F J E G, .j44 D L F J E I, .j44 D L F J G I, .j44 D L F K E G, .j44 D L F K E I, .j44 D L F K G I,
  .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K G I, .j35 D L K E G I, .j35 D L K F G I, .j44 D M F J E I, .j44 D M F J E L, .j44 D M F J G I
]
private def sp51 : List (OrigSpec) := [
  .j44 D M F J G L, .j44 D M F K E G, .j44 D M F K E I, .j44 D M F K E J, .j44 D M F K E L, .j44 D M F K G I, .j44 D M F K G L, .j44 D M F K I L,
  .j44 D M G I E L, .j44 D M G J E I, .j44 D M G J E L, .j44 D M G K E I, .j44 D M G K E L, .j44 D M G K I L, .j44 D M J K E I, .j44 D M J K E L,
  .j44 D M J K G I, .j35 D M F E G I, .j35 D M F E G L, .j35 D M F E I L, .j35 D M F E J L, .j35 D M F G I L, .j35 D M J E F L, .j35 D M J E G I,
  .j35 D M J E G L, .j35 D M J F G I, .j35 D M J F G L, .j35 D M K E F I, .j35 D M K E F J, .j35 D M K E F L, .j35 D M K E G I, .j35 D M K E G L
]
private def sp52 : List (OrigSpec) := [
  .j35 D M K E I L, .j35 D M K E J L, .j35 D M K F G I, .j35 D M K F G L, .j35 D M K F I L, .j35 D M K F J L, .j35 D M K G I J, .j35 D M K G I L,
  .j44 D O F J G I, .j44 D O F K G I, .j44 D O F K G J, .j44 D O F K I M, .j44 D O F M G I, .j44 D O F M I L, .j44 D O G M E L, .j44 D O J K G I,
  .j44 D O J M E G, .j44 D O J M F G, .j44 D O J M G L, .j44 D O J M I L, .j35 D O E F J K, .j35 D O E F J M, .j35 D O F E F J, .j35 D O F E F K,
  .j35 D O F E F M, .j35 D O F E G I, .j35 D O F E G J, .j35 D O F E G K, .j35 D O F E G L, .j35 D O F E G M, .j35 D O F E I J, .j35 D O F E I K
]
private def sp53 : List (OrigSpec) := [
  .j35 D O F E I L, .j35 D O F E I M, .j35 D O F E J K, .j35 D O F E J L, .j35 D O F E J M, .j35 D O F E K M, .j35 D O F F G I, .j35 D O F F J K,
  .j35 D O F F J M, .j35 D O F F K L, .j35 D O F F K M, .j35 D O F G I K, .j35 D O F G I L, .j35 D O F G I M, .j35 D O F G J K, .j35 D O F G J M,
  .j35 D O F G K M, .j35 D O F I J M, .j35 D O F I K M, .j35 D O F J K M, .j35 D O J E F I, .j35 D O J F I M, .j35 D O J F J K, .j35 D O J F J M,
  .j35 D O K E F I, .j35 D O K E F J, .j35 D O K E F M, .j35 D O K E G I, .j35 D O K E I M, .j35 D O K E J M, .j35 D O K F G I, .j35 D O K F I M
]
private def sp54 : List (OrigSpec) := [
  .j35 D O K F J K, .j35 D O K F J M, .j35 D O K G I M, .j44 D Q F M E F, .j44 D Q F M E J, .j44 D Q F M E L, .j44 D Q F M G I, .j44 D Q F M G K,
  .j44 D Q F M G L, .j44 D Q F M I L, .j44 D Q F O E F, .j44 D Q F O E I, .j44 D Q F O E L, .j44 D Q F O F M, .j44 D Q F O G I, .j44 D Q F O I L,
  .j44 D Q F O I M, .j44 D Q F O J M, .j44 D Q F O K M, .j44 D Q G O I M, .j44 D Q J M E L, .j44 D Q J M F G, .j44 D Q J M F L, .j44 D Q J M G I,
  .j44 D Q J M G L, .j44 D Q J M I L, .j44 D Q J O E G, .j44 D Q J O E I, .j44 D Q J O E L, .j44 D Q J O F G, .j44 D Q J O F L, .j44 D Q J O G I
]
private def sp55 : List (OrigSpec) := [
  .j44 D Q J O G L, .j44 D Q J O I L, .j44 D Q J O I M, .j44 D Q K O E L, .j44 D Q K O G I, .j35 D Q F G I K, .j35 D Q F G I L, .j35 D Q O E G L,
  .j35 D Q O E I M, .j35 D Q O E J M, .j35 D Q O F G I, .j35 D Q O F I M, .j35 D Q O F J M, .j44 D R F I E Q, .j44 D R F O E Q, .j44 D R F O G I,
  .j44 D R G L E Q, .j44 D R I L E Q, .j44 D R I M E L, .j44 D R I M E Q, .j44 D R J K E L, .j44 D R J L E Q, .j44 D R J M E L, .j44 D R J M E Q,
  .j44 D R J O E Q, .j44 D R K M E L, .j44 D R K M E Q, .j44 D R K O G I, .j35 D R F E F O, .j35 D R F E G J, .j35 D R F E G Q, .j35 D R F E I J
]
private def sp56 : List (OrigSpec) := [
  .j35 D R F E I K, .j35 D R F E I Q, .j35 D R F E J K, .j35 D R F G I K, .j35 D R F G I O, .j35 D R F G I Q, .j35 D R F G L M, .j35 D R F J M Q,
  .j35 D R F M O Q, .j35 D R K E F Q, .j35 D R K E G L, .j35 D R K E J Q, .j35 D R K F M Q, .j35 D R K J L Q, .j35 D R O E F Q, .j35 D R O K L Q,
  .j35 D R O K M Q, .j44 D S F O J K, .j35 D S F E I J, .j35 D S F G I O, .j35 D S F G I R, .j35 D S F G M R, .j35 D S F I M R, .j35 D S F J K R,
  .j35 D S F J M Q, .j35 D S F J M R, .j35 D S F K M R, .j35 D S F O Q R, .j35 D S K E J R, .j35 D S K F J R, .j35 D S K F K R, .j35 D S K F L R
]
private def sp57 : List (OrigSpec) := [
  .j35 D S K F M R, .j35 D S K G L R, .j35 D S K J L R, .j35 D S K J M R, .j35 D S O F J K, .j35 D S O F J R, .j35 D S O J M R, .j35 E J F F G I,
  .j35 E J G F G I, .j44 E L F J G I, .j44 E L F K G I, .j44 E L J K G I, .j44 E L J K G J, .j35 E L G F G I, .j35 E L J F G I, .j35 E L K F G I,
  .j44 E M F J G I, .j44 E M F J G L, .j44 E M F J I L, .j44 E M F K G I, .j44 E M F K G J, .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L,
  .j44 E M G I I L, .j44 E M G I J L, .j44 E M G J I L, .j44 E M G K I L, .j44 E M G K J L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L
]
private def sp58 : List (OrigSpec) := [
  .j35 E M F G I L, .j35 E M F G J L, .j35 E M I F G L, .j35 E M J F G I, .j35 E M K F G I, .j35 E M K F G L, .j35 E M K F I L, .j35 E M K F J L,
  .j35 E M K G I L, .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K G L, .j44 E O F M G I, .j44 E O F M I L,
  .j44 E O J K G I, .j44 E O J K G L, .j44 E O J M F G, .j35 E O F G I J, .j35 E O F G I K, .j35 E O F G I L, .j35 E O F G I M, .j35 E O F G J K,
  .j35 E O F G J L, .j35 E O F G K M, .j35 E O F I K M, .j35 E O F J K M, .j35 E O K F I M, .j35 E O K F J M, .j35 E O K G I M, .j44 E Q F J G L
]
private def sp59 : List (OrigSpec) := [
  .j44 E Q F K G L, .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M I L, .j44 E Q F O G I, .j44 E Q F O G L, .j44 E Q F O I L, .j44 E Q F O I M,
  .j44 E Q F O J L, .j44 E Q F O J M, .j44 E Q I M F L, .j44 E Q I M G L, .j44 E Q J K G L, .j44 E Q J M F G, .j44 E Q J M F L, .j44 E Q J M G L,
  .j44 E Q J M I L, .j44 E Q J O F G, .j44 E Q J O G I, .j44 E Q K M G L, .j44 E Q K M I L, .j44 E Q K O G I, .j35 E Q K G I M, .j35 E Q O F G I,
  .j35 E Q O F G L, .j35 E Q O F I M, .j35 E Q O F J M, .j35 E Q O G I J, .j44 E R F J G Q, .j44 E R F J I Q, .j44 E R F K G L, .j44 E R F K G Q
]
private def sp60 : List (OrigSpec) := [
  .j44 E R F L G Q, .j44 E R F M G Q, .j44 E R G I L M, .j44 E R G I L Q, .j44 E R G J I Q, .j44 E R G L F Q, .j44 E R G L I Q, .j44 E R G M I Q,
  .j44 E R I L F Q, .j44 E R I L G Q, .j44 E R I M F L, .j44 E R I M F Q, .j44 E R I M G Q, .j44 E R J K G L, .j44 E R J K G Q, .j44 E R J L G Q,
  .j44 E R J M G L, .j44 E R J M G Q, .j44 E R J M I Q, .j44 E R J Q G L, .j44 E R K M G L, .j44 E R K M G Q, .j44 E R L M G Q, .j44 E R L O G Q,
  .j35 E R F G I K, .j35 E R F J K O, .j35 E R F K M Q, .j35 E R J F G Q, .j44 E S I M Q R, .j35 E S F J K R, .j35 E S F J M Q, .j35 E S F J M R
]
private def sp61 : List (OrigSpec) := [
  .j35 E S F K M R, .j44 E T R S F K, .j44 F M G J G I, .j35 F M J G I L, .j35 F M J G J L, .j35 F M K G I J, .j35 F M K G I L, .j35 F M K G J L,
  .j44 F O J L G I, .j44 F O J M G I, .j44 F O J M G L, .j44 F O J M I L, .j35 F O K G I J, .j35 F O K G I L, .j35 F O K G I M, .j35 F O K G J M,
  .j35 F O M G J M, .j35 F O M J K M, .j44 F Q I O G L, .j44 F Q J M G I, .j44 F Q J M G L, .j44 F Q J M I L, .j44 F Q J O G I, .j44 F Q J O G L,
  .j44 F Q J O I L, .j44 F Q J O I M, .j44 F Q K O G I, .j44 F Q K O G L, .j44 F Q K O I M, .j44 F Q K O J L, .j44 F Q K O J M, .j44 F Q M O G I
]
private def sp62 : List (OrigSpec) := [
  .j44 F Q M O G L, .j44 F Q M O I L, .j44 F Q M O I M, .j44 F Q M O J L, .j35 F Q K I L M, .j35 F Q M G I L, .j35 F Q O G I J, .j35 F Q O G I K,
  .j35 F Q O G I L, .j35 F Q O G I M, .j35 F Q O G J L, .j35 F Q O G J M, .j35 F Q O G K L, .j35 F Q O G L M, .j35 F Q O J K M, .j35 F Q O J L M,
  .j44 F R I L G Q, .j44 F R I M G L, .j44 F R I M G Q, .j44 F R I O O Q, .j44 F R J M G L, .j44 F R J M G Q, .j44 F R J O O Q, .j44 F R K O G Q,
  .j44 F R K O O Q, .j44 F R L M G Q, .j44 F R M O G Q, .j44 F R M O I M, .j44 F R M O J M, .j44 F R M O O Q, .j35 F R J G I L, .j35 F R J I L Q
]
private def sp63 : List (OrigSpec) := [
  .j35 F R J L O Q, .j35 F R K G I J, .j35 F R K G I L, .j35 F R K G I O, .j35 F R K G I Q, .j35 F R K G L Q, .j35 F R K I L Q, .j35 F R K I O Q,
  .j35 F R K J L M, .j35 F R K J L Q, .j35 F R K J M Q, .j35 F R K J O Q, .j35 F R K M O Q, .j35 F R M K L Q, .j35 F R M K M Q, .j35 F R O G I J,
  .j35 F R O G I K, .j35 F R O G I Q, .j35 F R O G M Q, .j35 F R O I L Q, .j35 F R O K L Q, .j35 F R O K M Q, .j35 F R O M O Q, .j44 F S I M L R,
  .j44 F S I O G Q, .j44 F S I O L R, .j44 F S J M I R, .j44 F S K M J K, .j44 F S K O J K, .j35 F S K G I Q, .j35 F S K G J R, .j35 F S K G L Q
]
private def sp64 : List (OrigSpec) := [
  .j35 F S K G M Q, .j35 F S K G M R, .j35 F S K I L R, .j35 F S K I M R, .j35 F S K J K R, .j35 F S K J L R, .j35 F S K J M O, .j35 F S K J M Q,
  .j35 F S K J M R, .j35 F S K M Q R, .j35 F S K O Q R, .j35 F S M K L R, .j35 F S O G I K, .j35 F S O G I Q, .j35 F S O G J K, .j35 F S O G L Q,
  .j35 F S O G L R, .j35 F S O G M R, .j35 F S O I L R, .j35 F S O I M R, .j35 F S O I Q R, .j35 F S O J K M, .j35 F S O J K O, .j35 F S O J K Q,
  .j35 F S O J K R, .j35 F S O J L Q, .j35 F S O J M O, .j35 F S O J M Q, .j35 F S O J M R, .j35 F S O J Q R, .j35 F S O K L Q, .j35 F S O K L R
]
private def sp65 : List (OrigSpec) := [
  .j35 F S O K M Q, .j35 F S O K M R, .j35 F S O K Q R, .j35 F S O L O R, .j35 F S O M Q R, .j35 F S Q J K R, .j35 F S Q J M R, .j35 F S Q O Q R,
  .j35 F S R J K O, .j35 F S R J K Q, .j35 F S R J K R, .j35 F S R J M Q, .j35 F S R K M Q, .j44 F T K M J K, .j44 F T O S I L, .j44 F T R S I L,
  .j44 F T R S K L, .j35 F T K J K S, .j35 F T K J M O, .j35 F T K O Q R, .j35 F T O J K S, .j35 F T O J M S, .j35 F T S G I K, .j35 F T S J K O,
  .j35 F T S J K R, .j35 F T S J O R, .j35 F T S K M Q, .j35 F T S K O Q, .j35 F T S O Q R, .j44 G M J K I L, .j44 G O J K I M, .j44 G Q I L L M
]
private def sp66 : List (OrigSpec) := [
  .j44 G Q J K L O, .j44 G Q J K M O, .j44 G Q J M I L, .j44 G Q J O I K, .j44 G Q J O I L, .j44 G Q J O I M, .j44 G Q J O K M, .j44 G Q K M I L,
  .j44 G Q K O I L, .j44 G Q K O I M, .j44 G R I M K L, .j44 G R I M L Q, .j44 G R J K I L, .j44 G R J K I Q, .j44 G R J K L Q, .j44 G R J M I L,
  .j44 G R J M I Q, .j44 G R K M I Q, .j44 G R L M O Q, .j35 G R J L O Q, .j35 G R J M O Q, .j35 G R L M O Q, .j44 G S I M L R, .j44 G S I O L Q,
  .j44 G S I O L R, .j44 G S I Q Q R, .j44 G S J K L Q, .j44 G S J K L R, .j44 G S J O M Q, .j44 G S K M L R, .j44 G S K O L Q, .j44 G S K O L R
]
private def sp67 : List (OrigSpec) := [
  .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q J O K M, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K M O,
  .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R J O M Q, .j44 I R K M L Q, .j44 I R K O L Q,
  .j44 I R L M O Q, .j44 I R M Q L Q, .j35 I R J L O Q, .j35 I R J M O Q, .j35 I R K L O Q, .j35 I R K M O Q, .j44 I S J K L M, .j44 I S J K L O,
  .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J K M O, .j44 I S J K M Q, .j44 I S J K M R, .j44 I S J K O Q, .j44 I S J K O R, .j44 I S J K Q R
]
private def sp68 : List (OrigSpec) := [
  .j44 I S J M L R, .j44 I S J O M Q, .j44 I S J O M R, .j44 I S J Q M R, .j44 I S K M L Q, .j44 I S K M L R, .j44 I S K M M Q, .j44 I S K M Q R,
  .j44 I S K O L Q, .j44 I S K O L R, .j44 I S K O M Q, .j44 I S K O M R, .j44 I S K O Q R, .j44 I S K Q M R, .j44 I S M O L Q, .j44 I S M O L R,
  .j44 I S M O O R, .j44 I S M O Q R, .j44 I S M Q L R, .j44 I S M Q Q R, .j35 I S J M Q R, .j35 I S J O Q R, .j35 I S K O Q R, .j44 I T J K M O,
  .j44 I T J K M S, .j44 I T J K O S, .j44 I T J K Q S, .j44 I T K O Q R, .j44 I T K R O Q, .j44 I T K S Q R, .j44 I T R S O Q, .j35 J R K L O Q
]
private def sp69 : List (OrigSpec) := [
  .j35 J R K M O Q, .j35 J S K L M R, .j35 J S K M O Q, .j35 J S K M O R, .j35 J S K M Q R, .j35 J S K O Q R, .j44 J T R S K R, .j35 J T K M O S,
  .j35 J T K M Q R, .j35 J T S M Q R, .j35 K R O M O Q, .j35 K R Q M O Q, .j44 K S M Q L R, .j35 K S O L Q R, .j35 K S O M Q R, .j35 K S Q O Q R,
  .j35 K S R M O Q, .j35 K S R O Q R, .j44 K T M S Q R, .j44 K T O S Q R, .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S M O, .j44 K T R S M Q,
  .j44 K T R S M R, .j44 K T R S O Q, .j35 K T O M Q R, .j35 K T R M O Q, .j35 K T R M Q R, .j35 K T S M O Q, .j35 K T S M Q R, .j35 K T S O Q R
]
private def sp70 : List (OrigSpec) := [
  .j44 L S M O O R, .j44 L S M O Q R, .j44 L T M O O R, .j44 L T M O Q R, .j44 L T O S Q R, .j44 L T R S O Q, .j44 L T R S Q R, .j44 M T R S O Q,
  .j44 M T R S Q R, .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))))) (.node (.node (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.node (.leaf sp24) (.leaf sp25))))) (.node (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29))) (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34))))))) (.node (.node (.node (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38))) (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))))) (.node (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52)))))) (.node (.node (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56))) (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.node (.leaf sp60) (.leaf sp61))))) (.node (.node (.node (.leaf sp62) (.leaf sp63)) (.node (.leaf sp64) (.leaf sp65))) (.node (.node (.leaf sp66) (.leaf sp67)) (.node (.leaf sp68) (.node (.leaf sp69) (.leaf sp70)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N E F J,P D E I,N F J M,N M O Q,P K S T,P M O S,P O S T,P M Q R,P Q R S,N I M Q],[k A A A,k A A B,k A A M,k E D D,k E F M,k K O A,k A Q L,k F S M,k E B O,k I I L,k G I K,k E G E]), ([P E F J,N D J M,P J K T,P D E K,P M Q R,P Q R S,P K S T],[k A A J,k A A M,k A R A,k F M E,k G D I,k A I O,k D B S,k K O A,k A K T,k D O B,k F A F]),
  ([P M O S,P K S T,N M O Q,P O S T,P M Q R,P Q R S,N I M Q,P D E K,P J M O],[k A A G,k A A J,k G A O,k G J M,k K O E,k A A F,k K R J,k E Q S,k K R I,k J E S,k D K B]), ([P E I L,P D E F,P M Q R,P Q R S,P I L Q,P M O T,P K S T,N M O Q],[k A A A,k A A G,k A A L,k A A M,k A A F,k G I S,k E J J,k E Q S,k E O A,k G A T,k G K D,k I K L,k J F D,k A Q R,k F M R,k J Q R,k K B G,k F M S,k J I T]),
  ([P E F K,N D F J,N G I L,P F K T,P F M O,P M O T,P Q R S,N E I L,P M Q R,P K S T,P B E F,N E F J],[k A A A,k A A B,k A A J,k A A O,k F A T,k F K K,k A Q S,k E A R,k E F M,k E J R,k D K B,k I A J,k J M R,k D E F,k K B G,k A J Q,k A I O,k G T T,k F Q Q,k E T F,k F I T,k D B T,k D D E,k I G L,k I R B,k E D Q,k E D R,k K K F,k K K G,k B A Q,k B A R]), ([P F J M,N E F J,P Q R S,P K S T,N M O S,N M O Q,P M O T,N I M Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k G J O,k E F M,k E I S,k E J R,k A A F,k D J G,k G I S,k B R T,k B A S,k E M B,k E Q S,k K Q R,k B L B,k E O A,k E D F,k E O T,k G K D,k B E M,k F G F,k F L A,k F S S,k G G I,k K E S,k J O D,k E E R,k E K L,k K R L,k A T I,k D K B,k D K E,k G O K,k F Q S,k D Q T,k A F T,k K R M,k J F B,k D F I,k I G L,k D G L,k D O O,k E D R,k E D T,k G L Q,k G M G,k G O F,k G T S,k G F L,k F E G,k D E F,k E G E,k K L O,k I E G,k I I S,k E I M,k F B M,k E T F,k B A O,k K B G,k D D E,k I R B]),
  ([N E F J,P M O T,N M O Q,N I M Q,P K S T,P M Q R,P Q R S,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K R O,k E J R,k A A F,k E D D,k E M B,k E Q S,k K O A,k J E R,k J E S,k F S M,k D J S,k D K B,k I G L,k I I L,k E D T,k E G E,k G F L]), ([P D E F,N G Q R,N E J M,N J M Q,N J K S,N F I L,N D K M,P E G I,N M O Q,P M O T,P E F J],[k A A A,k A A M,k A A O,k F D E,k F M E,k K M E,k E J B,k E K O,k I K J,k I K M,k E B L,k D F I,k K K G,k J J O,k E M L,k B K L]),
  ([P M O T,P M Q R,P Q R S,N M O Q,P O S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E J R,k A A F,k B T A,k G I S,k E Q S,k B T G,k B L B,k E O A,k E O T,k G A T,k G E M,k G K D,k B S D,k D K K,k J O D,k B S I,k G E T,k K M A,k K R K,k K Q R,k K R Q,k E K L,k A R A,k G D I,k G D K,k A I O,k K K O,k K O A,k A K T,k J O T,k J Q B,k B J O,k D S I,k E E F,k B J M,k G T R,k F Q S,k K R R,k D B S,k D J E,k J F T,k J J L,k E K O,k D R F,k K M E,k I A G,k F A F]), ([N D E F,N L Q R,P M Q R,P O S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E J R,k A A F,k D B S,k D J E,k D J F,k D J G,k D J J,k A A I,k D B R,k K R F,k G B E,k G B J,k G B T,k G L A,k K M A,k E O A,k E M B,k E O T,k G E M,k K O M,k K Q M,k D K K,k J G A,k J G B,k G D B,k G D I,k F R I,k D S E,k E A L,k E K O,k E I R,k E O E,k K K K,k K K O,k K O A,k G T R,k E T T,k J I K,k F I A,k G B B,k B J I,k B D J,k I Q L,k B J M,k B D M,k J J L,k J J M,k D I F,k B G I,k G O B,k E J L,k G T G,k K K G,k I S F,k B J A,k D M G]),
  ([N F L R,P E F I,P J M O,N J M Q,P F L Q,N A K O,N B D F,N E F L],[k A A A,k A A B,k D L O,k D G K,k E I S,k I S D,k G M T,k G T G]), ([N B D F,P I M O,P J M O,P F G Q,N J M Q,N E F G,N I M R,N I M S,P F L Q,N E F L,N I M Q,N D K O,N A K O,N F I L],[k A A A,k A A B,k A A O,k D K S,k E I S,k I Q O,k E B O,k K S A,k K A E,k E M L,k J R R,k D G F,k D K Q,k G M T,k I S B,k G T G]),
  ([P I M O,N I Q S,N E F G,N F J M,N J M Q,N I M R,N L Q R,N B K O,P G L M,P J M O,N F I L,P D F J,N B K M,P F L M,P F G Q,N I M S,N E F L,N I M Q,N D K O,N A K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D R K,k A Q R,k E D I,k E J R,k J O T,k E S Q,k D K B,k K S B,k D I S,k I Q K,k A E Q,k E S T,k F I D,k G T K,k J M K,k I G E,k D B T,k D D E,k I K F,k I S A,k E F I,k B A M,k J Q A,k E I M,k D T Q,k K I D]), ([P E F J,P M Q R,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E J R,k A A F,k A A I,k A R A,k G B T,k D B F,k D B Q,k B L B,k E O A,k D B G,k D B L,k D B R,k G L A,k F L Q,k G B A,k G D M,k G E O,k K Q I,k K Q K,k K Q M,k D B M,k K O M,k E J J,k E M B,k E O T,k E Q S,k D K K,k G D D,k G D G,k G D I,k K R S,k J O D,k F R I,k E O E,k K J F,k K K K,k K K O,k K O A,k K Q T,k J I L,k F I A,k F L R,k G B B,k E K L,k K R T,k E A E,k J O T,k J Q B,k A I L,k F D E,k F L T,k F M E,k I K L,k B J O,k E E F,k I Q L,k K M F,k K M I,k B J M,k E B J,k K S D,k E J B,k E K O,k I K J,k I K M,k E B L,k D F I,k K K G,k J J O,k E M L,k B K L]),
  ([N D K O,P D G J,N A F J,N G I L,N K O Q,P G I Q,P E L Q],[k A A J,k I T A,k I S T,k D L S,k D D E,k G O D]), ([P A B D,P G I Q,N A D O,N A K O,P J K M,P J M O,N G I L,N J M Q,N A F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k E I S,k E J R,k F S E,k B A S,k G F S,k D S K,k E A M,k G O D,k D L S,k I S E,k F A G,k D M T,k I O T,k A D E,k G R J,k G M E,k I A A,k D E T])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N A B D,P J K M,N G I L,P J M O,P E L Q,N J M Q,N A D O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A B D,k E I S,k E J R,k D B T,k D D E,k F S E,k B A S,k I S A,k I G L,k G F S,k G R I,k D G L,k E E K,k D G B,k G L K,k F J J]), ([P D K O,N A K O,N J M Q,P J M O,N I Q R,P G L Q,N A F J,P E L Q,P I L Q,P M Q R,P Q R S,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A D J,k E I S,k E J R,k A A I,k B A S,k G B B,k E O E,k A E B,k G J I,k A E D,k K O M,k D J D,k F S E,k G F S,k D I T,k G R T,k K F S,k K S I,k K S G,k D I R,k D S I,k E E F,k G M I,k G T R,k I G L,k A D E,k D J S,k I O A,k J J O]),
  ([N G I Q,N D K O,N J M Q,P G L Q,P J M O,N D F J,N I Q R],[k A A A,k A A B,k A A J,k D S I,k E E F,k E J R,k G T R,k I G L,k I Q L,k D J S,k J J O]), ([N D E G,N A F J,P D E F,P Q R T,P M Q R,P G L O,N D K O,P G I Q,P E L Q,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B K T,k A A F,k A E J,k D J O,k D J Q,k D J T,k A A I,k D B R,k E O O,k J I R,k G E J,k G L A,k J F R,k K B G,k B J J,k E Q S,k D M B,k J F Q,k K S F,k G K G,k K Q O,k J G K,k F M R]),
  ([P K O Q,N A F J,P G I Q,P E L Q,P M Q R,P E I M,P F M O,N A K O,N D F J,N J M Q,N E G L,N E G I,P J M O,P I L O,P Q R T],[k A A A,k A A G,k A A J,k A A L,k A A O,k E D K,k A A I,k B S Q,k D B R,k B A T,k G K I,k K Q O,k G K E,k J O L,k J O O,k A S A,k D G L,k E A O,k E E R,k D K B,k G M G,k I I S,k G T E,k F E E,k K B G,k I R B,k I R D,k D D E,k D L S,k G O D]), ([N A K O,P I L Q,N J M Q,P E L Q,P J M O,P M Q R,P O S T,P E I M,P F M O,P I L O,P Q R T,P G L O,P D E F,P G L Q,N I Q R,P F J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k G T J,k E I S,k E J R,k A A F,k D B R,k B A S,k B K G,k K S J,k A O R,k I Q I,k I Q R,k K S K,k K S L,k I G L,k I K O,k K S M,k E O E,k J Q I,k A E B,k G J I,k A D S,k A E D,k K O M,k D J D,k G F S,k D I T,k E A M,k G S R,k K S F,k K F S]),
  ([P G I L,P A G J,P Q R S,P J M O,P I L Q,N J M Q],[k A A G,k A A J,k K F S,k J R F,k A A I,k G S R,k F G O]), ([N D E G,P G I Q,P D E F,P F M O,P J K M,P G L Q,P G L R,P M Q R,P Q R S,P K R S,P O S T,N G I L,P J M O,N J M Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k D T L,k E J R,k A E J,k D B T,k D J Q,k D J S,k A A I,k D L S,k G E D,k I S E,k D S K,k F A G,k D M T,k I O T,k F T L,k J J A,k F O F,k K D F,k K E A,k J L L,k J I R,k F Q J,k F D I,k G T R,k G L T,k D E T]),
  ([P A B D,P A D F,P J K M,P O S T,P J M O,P M Q R,P Q R S,P G I Q,N J M Q,N G I L,P B D F,P F M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k E T J,k E I S,k F G A,k B A S,k G F S,k E A M,k G O D,k D L S,k I R D,k I S E,k K E A,k F A G,k E T M,k D M T,k I O T]), ([P G I Q,P E L R,P O S T,P K R S,P J M O,P J K M,P E L Q,N J M Q,P M Q R,P Q R S,N G I L,P F M O,P D E F,P G L Q,P G L R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S R,k E I S,k E J R,k F K R,k F S E,k B A S,k I G L,k G F S,k D G L,k D O O,k E E K,k G L Q,k G M G,k G T S,k K S S,k D D E,k G L K,k I S A,k F J J,k I F R,k J A A,k F B R,k K D F]),
  ([N L R S,P K R S,P O S T,P J M O,N J M Q,N I Q R,P M Q R,P F M O,P E I M,P Q R T,P F J M,N I O R,N L Q R,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R T,k E I S,k E J R,k A A I,k D B R,k E I M,k E M L,k E R F,k B A S,k B A O,k B K K,k B K Q,k B M R,k B M T,k K S O,k F I A,k E O E,k G J I,k K O M,k E O A,k F K R,k F S E,k G F S,k D I T,k K S Q,k K S T,k D I R,k D S I,k E E F,k G L S,k G T R,k I G L,k F Q J,k D J S,k D Q Q,k J J O,k J L L,k I F T,k K D F,k F B R]), ([P J K M,P A B D,P O S T,P J M O,P M Q R,P Q R S,P I L Q,N J M Q,P F M O,N I L R,P B G I,P A G I],[k A A A,k A A B,k A A L,k A A M,k E A R,k E J R,k F G A,k F S E,k G O E,k I A A,k D M O,k E T J,k I S G,k I R G,k F A G,k K E A,k D M T,k E T M,k I O T]),
  ([N D E G,P I L Q,P B G I,P F J M,P J M O,P A E F,N I L R,P O S T,P G I M,P D I M,P M Q R,P Q R T,N J M Q,P F M O,P A G I],[k A A A,k A A B,k A A J,k A A O,k E J R,k D B T,k D J O,k A A I,k D B R,k K T B,k E O A,k G Q J,k F G T,k G A T,k G K D,k K O M,k K Q M,k G Q L,k G Q G,k J E T,k F G Q,k D M O,k F E T,k F F I,k E O E,k I Q R,k K B G,k F I A,k G M I,k I R G,k G T E]), ([N G I L,P G I M,P M Q R,P J M O,N I L R,P O S T,P D I M,P Q R T,N J M Q,N E F J,N L Q R],[k A A A,k A A B,k A A L,k A A M,k A A O,k D I M,k D S A,k E D R,k B R S,k E D D,k E K L,k E J R,k D B R,k E D F,k G M M,k B E M,k K T D,k I G L,k I K M,k F S E,k G A T,k E O A]),
  ([N A B F,N E G I,P M S T,P E I L,P I L M,P F K M,N D F J,P E G J,P L R S,P A E F],[k A A A,k A A B,k A A J,k A A L,k A B E,k E M S,k D E B,k G T S,k A A T,k F I M,k D D A,k I I D,k I J T,k K B J,k F J D]), ([N A B D,P A B F,P E I L,P M S T,P F K M,P I L M,P L R S,N D F G],[k A A A,k A A B,k A A J,k A A L,k A A R,k E M S,k D D A,k F E B,k I J T,k I I D,k F E J,k K B J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P F O S,P G L Q,N J M Q,N B D G,P J M O,P L R S,N K M S,P J K M,P A B F,P O S T,P A D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k F B R,k F E L,k E M S,k B B R,k I O T,k B B A,k D M T,k G G Q,k I F R,k D M D,k I S F,k I O Q,k D M G,k K I L]), ([P B D F,P A B F,P F G L,P M Q R,P Q R S,N J M Q,P J M O,N K M S,P J K M,P L R S,P O S T,N L Q R,P D E G,P G L M,P A B D,P F M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A S,k E T J,k E I S,k F G A,k I J S,k B A S,k E F I,k G F S,k E A M,k G O D,k K T I,k K B Q,k K E A,k D M G,k I R F]),
  ([P D E G,P L R S,P F K M,P O S T,P F M O,P B I L,P I L M,P F G L,P M Q R,P Q R S,N J M Q,P J M O,N L Q R,P G L M,P E I L,P M S T,N D F G],[k A A A,k A A B,k A A G,k A A L,k A A M,k G K D,k E I S,k E J R,k E M S,k E O A,k B A S,k F G A,k F S E,k G J E,k G F S,k I G L,k E A M,k E E K,k A J G,k F Q J,k D I E,k D Q Q,k A D L,k K T F,k K T G,k K T J,k G T S,k I D E,k D E B,k G M D,k F E B,k F E J,k D L I,k K B J]), ([N I M O,P J M O,P O S T,P M Q R,N J M Q,P M S T,P Q R T,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B R S,k B S A,k E D D,k E F M,k E I S,k E M S,k A A F,k D J G,k A A I,k B L T,k D B R,k K R F,k E D F,k E A T,k E G E,k E K O,k G J M,k A Q L,k B A S,k E M B,k E Q S,k K R G,k B M A,k B E M,k G F Q,k K L R,k K Q R,k K L Q,k K Q Q,k B M D,k E Q R,k K T A,k K L O,k E B L,k K T E,k B B B,k F R Q,k J O D,k F M K,k G K D,k E O A,k G F S,k D I T,k K S Q,k D T E,k E G D,k K T K,k D J O,k J E I,k J F Q,k K B J,k F O B]),
  ([P F K L,P E I K,P J M O,P M Q R,P Q R S,P A B D,N J M Q,P F M O,P J K M,P L R S,N I M Q,N L Q R,P O S T,P I M O,P E G I,P I L M,P D E F,P M S T],[k A A A,k A A B,k A A L,k A A M,k E M S,k G J E,k K B J,k K D O,k F O B,k F O F,k J F Q,k J I D,k J I I,k E K L,k D I O,k D S E,k K L B,k K T B]), ([P E I L,P E G I,P J M O,P M Q R,P Q R S,P A B D,N J M Q,P F M O,P J K M,P L R S,P D E F,N L Q R,N E F K,P O S T,N I M Q,P I M O,P I L M,P M S T],[k A A A,k A A B,k A A J,k A A L,k G K M,k B K T,k A A I,k B K S,k A T Q,k K T M,k A R G,k D G J,k J E I,k A Q R,k A R F,k E K L,k D K J,k J K A,k I O B,k F T L,k J J D,k F F J,k K B S,k D I M,k D S A,k K T B]),
  ([N I L R,P I L Q,P J M O,P M Q R,P Q R S,P A B D,N J M Q,P F M O,P J K M,P O S T,N G I L],[k D I M,k D S A,k K T B]), ([N D E G,P J K M,P F J M,P M S T,P L R S,P J M O,P M Q R,P Q R S,N J M Q,P F M O,P A B D,P O S T,N L Q R,P D E F,P I M O,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B D Q,k B K T,k E A R,k E F M,k E I S,k E J R,k D J O,k D J S,k F G A,k F S E,k G J E,k F M K,k B K S,k B D A,k G E R,k G O E,k G I L,k D M K,k K T O,k A R T,k D K B,k E G D,k K T Q,k K K Q,k K L B,k K F B,k F Q G,k I O S,k D Q F,k E T O,k G T T]),
  ([P J K M,P A B D,P O S T,P M Q R,N J M Q,P J M O,P M S T,P Q R T,N E F J,P L R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B S A,k E D D,k K T L,k B K T,k D J B,k E I S,k E J R,k A A F,k D J G,k F G A,k F S E,k G I S,k G J E,k J O R,k D B R,k B D Q,k B K S,k B A S,k E M B,k E Q S,k A D O,k I G M,k K Q T,k G F S,k K T R,k E E K,k I G L,k F O R,k E D L,k G F A,k K L B,k D I G,k E D R,k B B B,k K F S,k D T E,k E G D,k K T K]), ([P A B D,P L R S,P M Q R,P J M O,P O S T,P Q R T,N J M Q,P M S T,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B R S,k B S A,k E D D,k K T L,k K T S,k E A R,k E I S,k E J R,k A A F,k A A I,k D B R,k E D F,k G J M,k E O A,k B D A,k E Q S,k B E M,k K Q R,k G K D,k K O M,k K Q M,k G I L,k J O D,k G J I,k E K L,k E O E,k F I A,k G B B,k G K G,k G T J,k I Q R,k J O M,k G O E,k D I O,k D S E,k D M R,k G M I,k I A A,k G T F,k I L J,k G T E,k E T E,k E T F,k K B G,k K E R,k I R G,k K K G,k D G A]),
  ([P L R S,P A B F,N J M Q,P J M O,P M S T,P M Q R,P O S T,P Q R T,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B S A,k E D D,k K T L,k K T T,k B K T,k E I S,k E J R,k A A F,k A A I,k D B R,k G J M,k A A R,k D B T,k B K S,k B A S,k B D A,k E Q S,k K Q R,k F D R,k F E A,k G I L,k I G L,k E D L,k E D T,k G F A,k J O M,k G K G,k E O E,k G J I,k K O M,k E O A,k B D Q,k G F S,k G J E,k K T G,k D I T,k K L B,k E G D,k E D R,k K S Q]), ([P G I L,P I L Q,P Q R S,P J M O,P M Q R,N J M Q,P I L M],[k A A A,k A A B,k A A G,k A A L,k K S Q,k E I S,k J O D,k D I T,k B A S,k G K D,k G F S,k E O A]),
  ([N E G I,P J K M,P E L R,P J M O,P E L Q,P O S T,N J M Q,P M Q R,P Q R S,N G I L,P F M O,P D E F,P G L Q,P G L R,N K M S,N K M R],[k A A A,k A A B,k A A G,k A A L,k A A O,k B K T,k B K S,k E D L,k G F A,k B M E,k K L E,k E Q R,k E E F,k K S T]), ([N I K M,P E I M,P J M O,N J M Q,N L R S,P M Q R,P F M O,P O S T,P Q R T,P F J M,N L Q R,N L O R,N K M S,N K M R],[k A A L,k A A O,k B M E,k B S S,k D B R,k E Q R,k B M I,k K L E,k K T A]),
  ([P J K M,N L R S,P F M O,P O S T,P J M O,N J M Q,P M Q R,P Q R T,P F J M,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B S A,k B K T,k E A R,k E I S,k E J R,k A A F,k F G A,k F K R,k F S E,k G B T,k G I S,k G J E,k D B F,k D B O,k D B R,k E I M,k E M L,k E R F,k K R D,k B K S,k B D A,k E Q S,k D J G,k G J D,k K Q S,k B A O,k B K Q,k B O B,k G I L,k L A B,k L A D,k I A I,k I G L,k A E I,k D B T,k D J S,k D L S,k G O E,k J I O,k J J J,k D M K,k L A E,k F T Q,k I O S,k D I K,k D R R,k G M I,k G T R,k I A A,k F E L,k E T J,k K D L,k K E A,k J L T,k I R A]), ([N L R S,P J M O,N J M Q,P I M O,P F J M,P O S T,P M Q R,P F M O,P Q R T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A F,k E I S,k E J R,k A A I,k D B R,k E M L,k K R D,k E O A,k B D A,k B K Q,k K O M,k G I L,k G J I,k E O E,k G B B,k G K G,k I Q R,k J O M,k D S E,k E D T,k G T R,k I G L,k I Q L,k D J S,k J J O])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P K M Q,P I M O,P F J M,P J M O,P O S T,N A B F,N A B D,P M Q R,P Q R S],[k A A A,k A A B,k A A G,k A A J,k G A T,k G K D,k K O M,k E I S,k E J R,k D B T,k D D S,k D E S,k B D A,k F K E,k F L I,k G I L,k I Q R,k J O M,k I G L,k E D T]), ([P J M O,N J M Q,P O S T,P M Q R,P M S T,P Q R T,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B R S,k B S A,k E D D,k K T L,k B K T,k E F M,k E I S,k E J R,k A A F,k D B R,k E D F,k B K S,k B A S,k E Q S,k B E M,k L A G,k K T T,k L A A,k D B T,k D D A,k D D B,k L A I,k E O A,k B D Q,k F G A,k F K R,k F Q J,k F S E,k G F S,k G J E,k G L R,k D I E,k I G L,k E E K,k D G S,k A D L,k F Q G,k K T F,k K L B,k D I A]),
  ([N J M O,N M O Q],[k A A A,k A A L,k E O T,k B Q Q,k B L B,k B Q R]), ([P M Q R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E I S,k E J R,k A A F,k A A I,k D B Q,k B A S,k D B D,k D B L,k D B R,k G L A,k D B E,k D B M,k E M B,k E Q S,k L A K,k K S E,k L A J,k G J O,k K O A,k K O F,k K O G,k B D O,k B D R,k J E R,k J E S,k G E T,k K E L,k E O A,k D J S,k D K B,k K M A,k B T G,k K O M,k F S M,k G G E,k G J I,k I G L,k I I L,k E D T,k E G E,k K F M]),
  ([N F K O,P G I O,P A B D,N G I L,P B D F,P K S T,P M R S,N E G I,P I M O],[k A A A,k A A B,k A A G,k A A M,k E D K,k J O M,k B A T,k E E A,k K K K,k F G E,k G G E,k K E R,k E A M,k E T F,k G O D,k I L G,k D L S]), ([P I M R,P K S T,P G I K,P A B D,P B D F,N G I L,N K O S,P M R S],[k A A A,k A A B,k A A G,k A A M,k K L J,k B I A,k K K K,k B A T,k F G E,k K F A,k G G E,k E T O,k E A M,k I O J,k G O D,k D L S]),
  ([P K S T,P A B D,P I M Q,P Q R S,N G I L,N F K M,N E G I,P B D F,P M R S,P O S T,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k B K T,k E A R,k E I S,k A A I,k B K S,k E S S,k E D L,k G F F,k K M D,k E A A,k E E D,k B B F,k L A M,k G I F,k B D S,k E T B,k G K G,k E O E,k G J I,k L A O,k E E A,k I J B,k J R G,k D L S,k F G O,k A D R,k G S F,k G O E,k I R T,k D M S]), ([P G I M,N B D I,P I M Q,N G O Q,P Q R S,N G I L,P A B D,N F K M,N D F K,P M R S],[k A A G,k A A J,k I J B,k G F Q,k J R G,k A A I,k D L S,k D M S,k F G O,k I R T,k G S F]),
  ([P I M R,N J O Q,P M R S,P Q R S,P O S T,P G I K,P D E I,N K Q S],[k A A A,k A A B,k A A G,k A A J,k K L L,k B I A,k E F M,k A A I,k J R E,k K F T,k B A T,k F T L,k G G M,k I M M,k K K S]), ([N D F J,N E G I,P Q S T,N F J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A L,k D L E,k E A D,k B K T,k E A R,k A A F,k D J O,k A A I,k B B R,k B D O,k D B Q,k E S R,k B K S,k E O O,k D A O,k B B A,k D B L,k G K Q,k E D L,k B E K,k D A I,k E I G,k E Q T,k D B M,k I G S,k E S L,k I I M,k J M T,k D D E,k A S A,k D K B,k I I L,k E G E,k E G F,k L A Q,k B T L,k B T Q,k E O M,k B T M,k E O G,k B T S,k K A K,k B E A,k B B L,k E T B,k G J R,k G I F,k L A S,k E E A,k J R G,k L A R,k F G O,k G O E,k A D R]),
  ([P K O Q,P A B D,P M R S,N E I L,P B E G,N F J M,P D F J,P G I Q,P G L Q,P I L R,P G I M,P G I O,P Q R T],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k G F Q,k J O G,k A A I,k E S T,k D B R,k B M Q,k F I B,k F L S,k G B D,k G K I,k G K Q,k K Q O,k B I L,k J M T,k A G Q,k I G G,k A O R,k I Q M,k J O M,k F S M,k I E O,k A E L,k D K Q,k E G E,k K K G,k K O B,k D L S,k E F J,k J Q D,k I S O,k J S A,k G T D,k G S T,k G L B,k D E F,k I D G,k I D M,k J D T,k F A M]), ([N D K M,N B D K,P B E G,N A D F,N E I L,P E I M,P G I M],[k A A G,k I D M,k I K S,k D E F,k G L B]),
  ([P D K M,P J K O,P B E G,N A D F,N E I L,N F J M,P E I M,P A B D,P O S T,P J M R,P M R S],[k A A A,k A A B,k A A G,k A A M,k E I S,k B D R,k B A S,k A O G,k F E Q,k J E D,k F A Q,k I F K,k I E B,k D E F,k G L B,k G M Q,k F R S,k E E K]), ([P A B D,P G I M,N E I L,P B E G,P O S T,N F J M,N M Q R,P D F J,P A E F,P G I Q,P G L Q,P I L R,P G I O,P Q R T],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A F,k A A I,k A L A,k D B R,k D A O,k A K T,k D A I,k E S L,k L B A,k E O E,k F A D,k F D S,k F F E,k I O E,k I Q Q,k E D E,k F T L,k J R G,k E G F,k L B D,k I K S,k L B B,k G L B,k A F R,k D E F,k F A Q,k I D G,k J E D]),
  ([P B D F,P G I Q,P D F J,P Q R S],[k A A A,k A A G,k A A J,k A A M,k A A I,k F I F,k F I J,k E O E,k K O B,k F L R,k J Q D,k I G B]), ([N I M R,P D F J,N F J M,P O S T,N M Q R,P Q R T,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B O L,k E E A,k B K T,k A Q A,k A A F,k A A I,k D B R,k E E F,k A Q B,k E O O,k B Q B,k D A O,k L B F,k B E K,k E E E,k E Q T,k J M T,k A S D,k B I Q,k D G L,k D O O,k E D R,k A S A,k A D K,k L B E,k A B A,k D D G,k D E Q,k I Q M,k I T I,k G B B,k F K F,k E O E,k I F K])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N E G I,N F J M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A L,k L A T,k B K T,k A A F,k A A I,k B D R,k D B Q,k E S R,k B K S,k D A O,k E O D,k D B L,k E D L,k D A I,k E Q T,k D B M,k E S L,k J M T,k L B G,k B T E,k A S D,k K K K,k F S K,k A S A,k F S M,k E O L,k D K B,k B T L,k B T Q,k B T K,k B T S,k B R D,k L A S,k B S K]), ([N A B D,P J K O,N M Q R,P Q R S,N J O S,P M R S,P E G I,N F J M,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A B A,k D D G,k D D I,k E F M,k E J R,k D B S,k A A I,k D E R,k F R M,k F M A,k I F K,k K K S,k A Q L,k J E Q,k F K F,k E B Q,k E K T,k I T J]),
  ([N A B F,N B E G,N F J M,P G L M,P J K O,N E K M,N B F G],[k A A J,k A A M,k D E K,k D E L,k J G B,k B B M,k D J E,k B E I,k F M A,k D G I,k J E R,k A B E,k D E D]), ([N D O Q,P A B E,N A D F,N I M R,P I M Q,P F I M,P D E I],[k I T J,k I T F,k G L I,k D Q L]),
  ([N I M R,P I M Q,N F O Q,P J K O,P Q R S,N A D F,P D E I,N B E G,N F J M,P G L M,N E O Q,N B F I],[k A A A,k A A B,k A A G,k A A J,k A A M,k D F R,k D R J,k B Q K,k E F M,k A A F,k A A I,k I Q D,k J K G,k B R O,k A I G,k B E K,k F M A,k D O J,k J E R,k D E D,k L B L,k F F A,k A D I,k G R K,k G M R,k J J E,k D Q L]), ([P I M R,N I J Q,P D F J,P Q S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k L A L,k A A F,k A A I,k D A O,k D A I,k E S L,k K K K,k K K T,k F S M,k F T D,k B T Q,k B E B,k E O J]),
  ([P J K O,P D F J,N E K M,P D E I,N F J M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A L,k L B I,k D T A,k E A R,k E J R,k A A F,k A A I,k A L A,k B E A,k F D S,k F I F,k I M A,k I O E,k D B Q,k E S R,k A J Q,k D A O,k A K T,k D B L,k F R L,k F T M,k D A I,k E M D,k D B M,k J K J,k E S L,k F T B,k L B O,k L B J,k F A D,k I A F,k I A G,k L B K,k F B G,k A G G,k D R L,k L B M,k F R A,k E K T,k J E Q,k J F T,k F M A,k D J E]), ([N I M Q,N J O Q,P Q S T,N D K O,N F J M,N E K M,P D E I,N A K M],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L B I,k A A F,k A A I,k A O R,k E G F,k E J D,k E K T,k D A O,k G Q T,k I I L,k I K M,k I K S,k J E Q,k J G A,k D A I,k E Q T,k D B T,k D F F,k D A J,k I K Q,k E S T,k F M D,k I K J,k I Q G,k E G D,k D K Q,k J Q F,k J Q E,k E B L,k B K Q,k K K G,k E M L]),
  ([N F L R,P A B D,N A K O,P F L Q,N J O Q,P E F I,N B D F,N E F L],[k A A A,k A A B,k D L O,k D O M,k E I S,k I S M,k I A E,k G S T]), ([P A B D,P F G Q,N J O Q,N A K O,N E F G,N F I M,N I M R,N I O S,N F I O,P F L Q,N E F L,P D F J],[k A A A,k A A B,k A A M,k A A O,k E B Q,k E I S,k E S T,k L B S,k K A G,k E M L,k J R R,k D K Q,k D O G,k I S L,k I A E,k G S T]),
  ([P D E F,P E F J,N B K O,P I M O,N J O Q,N A K O,P D F J,N D K O,P Q S T,P I M Q,N G Q R,N I M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I Q G,k L A L,k B O F,k B O G,k E J R,k A A F,k A A I,k A O R,k F M E,k J Q G,k F L T,k D A I,k E J K,k E M D,k B K R,k B Q D,k K M I,k E B Q,k E B J,k D A J,k I K L,k E B I,k B Q E,k I Q F,k E D I,k B B G,k L B T,k D B T,k D D E,k I K O,k E F I,k J O S,k D G F,k E B F,k G L D,k K I F,k I G D,k E I M,k I T S]), ([N D E F,N A K O,N J O Q,N G I R,N J K S,N L Q R,P D G I,N E I M,N I M R,N E K M,P G L M],[k A A A,k A A G,k A A J,k A A O,k E K B,k D B S,k D J E,k D J J,k E T T,k J F S,k J L I,k E I R,k E J L,k K K G,k B J A,k D M G,k D R D,k I S Q,k I A G,k G S T]),
  ([P D F J,N E K M,P Q S T,N F J M,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L B I,k L B Q,k E F M,k A A F,k D K K,k A A I,k D B Q,k E S R,k A J D,k E O E,k D A O,k F I A,k F L R,k G B B,k K O O,k K O R,k K Q O,k D A I,k E M D,k A E E,k F R J,k F S K,k F S M,k D A J,k E S L,k K J G,k K K O,k K O B,k K K K,k L B R,k B O D,k J K D,k I Q K,k B J I,k D Q L,k B J M,k L D B,k L D A,k A Q L,k E D F,k J E R,k E B Q,k G T D,k I G B,k I Q O,k G L I,k G T M,k D E D]), ([N E I L,N F J M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A L,k L B I,k B K T,k E A R,k E J R,k A A F,k D K B,k A A I,k B D R,k A T J,k A J Q,k D A O,k E O B,k B A B,k D A I,k E M D,k D K J,k E S L,k F R F,k L D D,k A I K,k I G L,k J E R,k D J S]),
  ([N D F J,P E F J,N F J M],[k A A J,k A I K,k D L E,k G T O,k A E F]), ([N A B D,N F J M,P Q S T],[k A A A,k A A B,k A A J,k A A M,k A A O,k L B I,k E J R,k D B T,k D D A,k D D D,k B D R,k F O J,k I G L,k E O B,k L B O,k L D D,k E R L,k F R F])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P E K M,P D F J,N L Q R,P Q R S,N F J M,P G L M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E J R,k A A I,k B A K,k A L A,k B D O,k B D R,k G E Q,k A K T,k A R I,k E O B,k E O E,k A R E,k F R F,k F D S,k I M A,k F M A,k A K B,k I A K,k F R K,k D J E,k I G K,k I E D,k D F M,k D S S,k J K F]), ([P J K O,N I M R,P E F I,P I M Q,P Q R S,P A B F,P D F J],[k A A A,k A A B,k A A J,k A A M,k D T A,k A A I,k F B G,k I M A,k A G G,k F R K,k D R J,k J K G]),
  ([N D E F,P I L Q,P E I L,N D E I,P D F J,N B D F,P Q S T,N E K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A L,k E J R,k A A F,k D J E,k D J F,k D J I,k D K K,k G T L,k A A I,k D B Q,k E S R,k G B G,k J G A,k A Q T,k D A O,k L B O,k E K T,k E K Q,k E M D,k B J I,k B O L,k D S F,k J G B,k B J M,k G T R,k D E K,k D R F,k L D J,k E O E,k F I A,k F R G,k K Q O,k J I K,k F Q Q,k D R J,k K O B,k G L F,k J J R,k G T B]), ([N F J M,P Q S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k L A L,k L B I,k L D E,k L D G,k A A F,k A A I,k E S R,k A R R,k D A O,k D A I,k E M D,k E Q T,k D A J,k E S L,k J E R,k J M T,k L D F,k E K L,k E S T,k L D I,k L D D,k L D K,k A I D,k F M A,k F M D,k D K S,k E O E,k K O B,k G B B,k J Q F,k I Q G]),
  ([P E F K,N G I L,N E F J,P B G J,N B D O,P F K O,N A D O],[k A A A,k A A B,k I F F,k G R O,k E J R,k G M L,k I A D,k D E T]), ([N I M Q,N F K M,N E I L,N A D O,P F K O,P E G J,N A F J,N B F J,N G I L,N E F K,N M Q R],[k E G F,k E K T,k J E T,k D G L,k D O O,k G L Q,k G O F,k G R L,k D E F,k I E G]),
  ([P D F J,N M Q R,P I L M,P G L M,P F J M,P J M O,P M R S,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k F S O,k I M B,k I O F,k I Q E,k I Q R,k F T A,k E F M,k E I S,k E J R,k A A F,k A A I,k A L A,k F S E,k B A S,k G E R,k E J J,k F R K,k F T L,k G B B,k E O B,k B L Q,k E Q D,k E O E,k F T J,k B L O,k I T K,k J K I,k J Q M,k J R J,k B F E,k J O D,k F F A,k F K F,k D S O,k E E S,k A D I,k G R Q,k A F Q,k I F K,k L D M,k D O K,k J F B,k J F D,k L D O,k J R G,k E E A,k I A F,k D E D,k G M R,k G R K,k D Q L,k J J E]), ([N G I M,N I M R,N A D O,P I M Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D I Q,k D S F,k E E A,k E L B,k B O K,k B O M,k L D L,k E A R,k E J R,k A A F,k A A I,k E R O,k B I E,k G T R,k D A O,k E K Q,k E L Q,k E M D,k E Q T,k B E O,k G R R,k L D Q,k G J R,k G M I,k I A A,k I G L,k A D E,k D B T,k D J S,k G O E,k D M S,k I R Q,k I S S,k K B I,k A D I,k E T E,k D G B,k I L J,k I O T,k G K G,k J F M,k E O E,k I M S]),
  ([N I M R,N A D O,P I M Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B O K,k B O M,k L D L,k L D R,k E A R,k E F M,k E I S,k A A F,k A A I,k B B R,k D B Q,k E R L,k E R O,k J R G,k B A S,k B Q B,k D A O,k B B A,k G L A,k F T L,k G D S,k J R T,k E I G,k E Q T,k J S L,k B O E,k L A K,k B B F,k B E L,k J I D,k J O M,k G R R,k G I F,k G J R,k D J O,k G K G,k K G B,k E O E,k K G G,k I M I,k I M J,k E E K,k G F S,k I O M,k E O B,k G G T,k J F J,k D K B,k I M R,k D I D,k G M K,k A D F,k G R M,k I R T,k I J K,k D M S,k D D E,k G O E]), ([N K O S,P G I K,P E L M,N D F O,P I M R,P K S T,N G I L,P B D F,P M R S],[k A A G,k A A J,k K L J,k L A O,k G F Q,k I O J,k D D E,k I J F]),
  ([N E G I,P I M R,P I M O,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A L,k L B I,k E D K,k B K T,k E I S,k A A F,k A A I,k D B Q,k E S R,k B A T,k B K S,k B D A,k B M M,k E O O,k D A O,k D B L,k G K L,k E D L,k B D G,k B M O,k D A I,k E I G,k E M D,k J S J,k D B M,k L A K,k G I O,k E S L,k B E L,k E E D,k G F Q,k K A T,k K B T,k K K K,k L D Q,k G J R,k B I J,k D G M,k D O Q,k J F F,k J F G,k D K B,k D K E,k L A S,k B T S,k B T Q,k F Q Q,k G G E,k E E K,k G M G,k G T S,k F E E,k F E L,k L D T,k G J I,k E G R,k G K G,k B F J,k L A M,k I J A,k D D E]), ([N F K O,P F K S,P D E F,P O S T,P E G L,P G L M,P F K T,P F M O],[k B G A,k B F J,k B T L,k J F B,k F M R]),
  ([N A D O,P I M Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L D S,k B K T,k E I S,k E J R,k A A F,k A A I,k D B Q,k E S R,k B K S,k B D A,k D A O,k D B L,k G L A,k B O I,k D A I,k E M D,k E Q T,k J S J,k D B M,k L A K,k L E A,k E S L,k B E L,k G B S,k K A T,k K B T,k L D Q,k G J R,k D J F,k B G S,k I G L,k F O F,k B G R,k D J R,k D J S,k J G T,k B G E,k J I G,k L E B,k E L S,k G K G,k K I T,k E O E,k G J I,k K L J,k J I A,k D I K,k D R R,k E K D,k G M I,k G T R,k G J B,k A D E,k J F M,k I M S]), ([P I M R,P J K O,P I M O,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E A,k B K T,k E I S,k E J R,k A A F,k A A I,k B Q Q,k B E A,k D B Q,k B O O,k E S R,k B K S,k B D A,k D A O,k G D T,k D B L,k G J S,k L E D,k D A I,k E M D,k E Q D,k D B M,k F F A,k E S L,k G J I,k I T K,k G B S,k K B T,k K L J,k I G L,k D J F,k D J R,k D J S,k F O F,k J G T,k J I A,k J I G,k D I K,k D R R,k E L S,k G M I,k G T R,k K I T,k F E L,k E K D,k I M S,k G J B,k J F M]),
  ([N G I M,P A B D,P I M Q,N J O Q,N I M R,P Q R S,N D F Q,P G L M,P E G L,N M Q R,N D F O,P J K O,N B D G],[k A A A,k A A B,k A A J,k A A L,k A A M,k D S F,k E A R,k E J R,k E M S,k A A I,k G T R,k K G I,k I M S,k D M D,k J F M,k I O Q,k F G A,k I O T,k E L S,k G O E,k D M T,k J R M,k D M S,k F G O,k I S S,k G S G]), ([P E G I,N D F Q,P I M O,P I M Q,N J O Q,N I M R,P Q R S,P G L M,N M Q R,N D F O,P J K O,N D F J],[k A A A,k A A B,k A A G,k A A J,k E J R,k A A I,k I G L,k A E J,k D B T,k D J S,k L E F,k J I D,k J R G,k G D S])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D F O,N I M R,P I M Q,P E L M,P I L M,P M R S,P F J O,P Q R S,N K O Q,P G L M,N M Q R,N D F J,N D O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A M L,k E O E,k E A R,k E F M,k E I S,k A A I,k B B R,k B A S,k G J R,k G K T,k B B A,k B B K,k B O E,k G I F,k L E G,k D J O,k E E A,k J R G,k K G B,k K G G,k F G O,k I M I,k I M J,k A D R,k E E K,k G F S,k I O M,k E O B,k G G T,k J F J,k D K B,k I M R,k D I D,k D Q L,k G M K,k I A B,k G S M,k I J K,k D D E,k G O E,k G S F,k D M S,k I R T]), ([P F K O,P I M Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E D,k E I S,k E J R,k E M S,k A A F,k A A I,k B F K,k B D S,k D B Q,k E S R,k B D A,k D A O,k D B L,k F F B,k G K I,k G K K,k G I M,k D A I,k E I G,k E M D,k E Q T,k D B M,k E O E,k B O E,k L A K,k E S L,k L E E,k G E R,k L D Q,k E Q D,k L E I,k F T L,k J R G,k D I Q,k D S F,k E E A,k G M I,k G T R,k I A A,k I G L,k F E L,k I T G,k A E J,k D B T,k D J S,k K D K,k E T B,k J L Q,k D M G,k E M L,k I J D,k K O K,k K D R,k J R M,k E O B]),
  ([N I M R,P I M Q,P Q R S,P K S T,P D E F,N A K O,N A F J,N F K M,P G L M,N D F J,N G I M],[k A A A,k A A B,k A A J,k D I Q,k D S F,k E E A,k E A R,k E J R,k A A I,k G M I,k I A A,k I G L,k A B O,k D B T,k D J S,k G O E,k G S S,k J F B,k D M S,k F F I,k I R Q,k K B I]), ([P I M Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L A L,k L D L,k L E D,k L E J,k E I S,k E J R,k A A F,k A A I,k D B Q,k E S R,k B F L,k B D A,k D A O,k D B L,k F F B,k G L A,k J O B,k J Q K,k D A I,k E M D,k D B M,k B O E,k J Q S,k L A K,k E Q D,k F I A,k G E Q,k K Q O,k E S L,k J O M,k I T K,k G T J,k J I K,k D J F,k L E K,k K A T,k L E A,k B G G,k I G L,k L E B,k D J S]),
  ([P I M O,N D F O,P G I M,P E G I,P B I M],[k A A J,k J I D,k I E Q,k A J A]), ([N F O Q,N B D I,N M Q S,N I M Q,P E G L,N L Q R,N D F O,P E G I,P I L M,P F M Q],[k A A J,k A A O,k B O T,k D T G,k E L A,k D L R,k E A I,k B G K,k I R L,k E S Q,k B O R,k L E M,k A E G,k D A R,k I J R,k I M F,k I R I,k A E J,k J F Q,k A R M,k D L S,k E K L,k D K O,k I R M,k I R O,k A J A,k K I G,k D M O,k J J B,k K L O,k B K L,k E M L]),
  ([P B G I,N D F Q,P I L Q,N J O Q,N I M O,N M O S,N A F O,P A B D,P E G L,P K M Q,N B D I,P M R S,P G L M,N D O Q,P J K O,N D F O,P G I K],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k E K R,k E R I,k A F J,k B I A,k I A L,k B L T,k G J I,k I T D,k G T R,k I O B,k A S D,k I M S,k J F L,k G J B,k I O T,k J M A,k D M T,k E M L,k G S G,k K L G,k I S R,k D M O]), ([P B D F,N A E G,N D F O,P E G I,N B D I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L A L,k L D L,k L E L,k B K T,k E F M,k E J R,k A A F,k A E F,k A E G,k A A I,k D B Q,k E S R,k B O O,k D T F,k E K T,k B K S,k A R O,k E O O,k D A O,k D B L,k G L A,k B O L,k E R L,k L E M,k D M K,k D A I,k E M D,k E Q T,k D B M,k L A K,k I O S,k D A J,k B E O,k F I L,k G D T,k G J M,k B I I,k E Q L,k B E M,k G J R,k I G L,k E Q D,k A M J,k I M F,k A E J,k D B T,k D J S,k G J Q,k E A G,k J F Q,k J F R,k L E O,k D L S,k E K L,k D M B,k F G O,k K B I,k K E E,k K E T,k K F K,k E T Q,k L E B,k E T S,k G K G,k J D J,k E O E,k I O M,k L E Q,k D I T,k D S K,k D E T,k D S I,k A B I,k A B L,k I S O,k J J S,k J K B,k F B B,k G S K,k G S G,k G S J,k D M T,k D Q Q,k I O T,k I M S,k D T I,k G L T,k J M Q,k G S L,k D K K]),
  ([N A F J,N D F O,P E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L A L,k L D L,k L E L,k B K T,k E A R,k E F M,k E J R,k E M Q,k A A F,k A A I,k D B Q,k E S R,k B O O,k E K T,k A R O,k G O L,k D A O,k D B L,k G K S,k G L A,k B O L,k E R L,k D A I,k E M D,k E Q T,k D B M,k E O R,k L A K,k D A J,k B E O,k G D T,k I O F,k B E M,k E Q D,k I G L,k A M J,k G J Q,k A E J,k D B T,k D J S,k E A G,k G O E,k L E O,k L E R,k F G O,k G D S,k K B I,k K E T,k K F K,k A F A,k I A A,k A R K,k D J L,k J I F,k D M T,k D S I,k J F Q,k L E B,k D M B,k I O T,k D E T,k G K G,k E O B,k J F L,k E O E,k J K B,k I M S,k I O M,k D S K,k G L T,k F D L,k G S L,k J M Q,k D K K]), ([N D F O,P E G I,P Q S T],[k A A A,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E L,k L E S,k A A I,k D B Q,k E S R,k B O O,k E K T,k A D Q,k F G A,k G L A,k E R L,k B L B,k E O B,k L A K,k E Q D,k F G L,k G S D,k G T J,k J E T,k F F T,k F I A,k D K O,k J Q M,k A J A,k A R J]),
  ([P A F J,P K M R,P E G I,P F K O,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E J,k E J R,k A A F,k A A I,k A D Q,k F G A,k E S R,k B O O,k E K T,k D A O,k F G M,k B L B,k E R L,k J F L,k E M D,k E Q T,k E O E,k E Q A,k E Q D,k F G G,k F G L,k G R Q,k G S B,k L D Q,k J E T,k J O D,k F F A,k F F T,k A D D,k I G L,k J K I,k A E J,k D B T,k D J G,k D L S,k F D F,k I J B,k A D A,k A D B,k E T B,k A B S,k I T G,k I A A,k D R A,k D E T,k F B F,k A B I]), ([N B G I,N E F J,P F K O,P Q R S,P J M Q,P D E J,P G I M,P E G I,P K M R,P M R S,P F J M,P E J K,P J K O,P D E F,P O S T,N A E G,N F O Q,N G I L,N I Q R],[k A A A,k A A G,k A A J,k A A L,k G J O,k I M S,k B I K,k B I M,k D E T,k D S I,k D R O,k A A I,k B Q Q,k A B I,k J J A,k B A T,k L D Q,k F B F,k F O F,k J R J,k K D K,k D R A,k D S O,k I T G,k G M E,k F F A,k A D E]),
  ([P D E J,P K M R,P G I M,P M R S,P F K O,P D F O,P O S T,N D F J,P Q R S,P J M Q,P E G I,P F J M,P E J K,P J K O,N A E G,N I Q R,P I L M],[k A A A,k A A B,k A A J,k A I J,k A I K,k A K E,k F D M,k E J R,k A A I,k F R F,k A B R,k I G L,k F T L,k J G F,k D B T,k D F S,k L F B,k I A A,k E T B,k E T M,k I J B,k K D R]), ([P D E F,P A B G,N D E J,P F K O,P G I M,P E G I,N G J M,P K M R,P M R S,P F J M,P E F O,P O S T],[k F O F,k K D K,k K D R,k D S O,k J E T,k G L T,k F D F]),
  ([P A B G,P K M R,P F K O,P Q R S,N D F J,P M R S,P J K O,P G I Q,N D E J,P G I M,P E G I,N G J M,P F J M,P E F O,P O S T],[k A A B,k A A G,k A A J,k L F E,k J M S,k A A I,k A E G,k D J E,k D J I,k G B L,k J K E,k G D Q,k D S K,k F F T,k D L J,k G M E,k G S A]), ([N J K M,P J K O,P E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B Q O,k L A L,k L D L,k L E L,k L E T,k B L B,k E I T,k E J S,k E O B,k B Q K,k A A F,k A A I,k B E A,k D B Q,k E S R,k B O O,k E K T,k E Q D,k B A S,k B R O,k D A O,k B D T,k D B L,k F T M,k B O L,k E R L,k J F L,k B R Q,k E M D,k E Q T,k L F A,k D B M,k J R J,k J R I,k L D Q,k G O L,k L F D,k D K E,k G T R,k J J F,k D S I,k L F F,k D E T,k D F B,k J G F,k K F L,k F R F,k I A M])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P J K M,P E G L,P Q R S,P J M Q,P G I M,P F J M,P M R S,P O S T,P E G K,N M Q S,N M Q R,N F O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B K T,k E J R,k E M S,k A A I,k G B T,k J R M,k B K S,k D J G,k E L S,k E Q L,k K O K,k J I G,k B M A,k G F A,k E M L,k F O F,k B L T,k D I K,k D R R,k K D K,k G R S,k G T R,k J L Q,k F F A,k I T G]), ([P E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L A L,k L D L,k L E L,k L E T,k E I S,k E J R,k A A F,k A A I,k D B Q,k E S R,k B O O,k E K T,k B A S,k D A O,k D B L,k F T M,k G L A,k B O L,k E R L,k E M D,k E Q T,k D B M,k L A K,k G D T,k G J M,k L D Q,k E Q D,k I G L,k B E R,k G J Q,k J R J,k D B T,k D J R,k D J S,k B E Q,k L F I,k L F G,k E O E,k B F R,k F I A,k G B B,k G E Q,k K Q O,k B F M,k G S S,k J I L,k J I M,k J E T,k J O D,k I A A,k D J G,k A G M,k D E T,k D S A,k D S I,k F M R,k K L O,k J J A,k K B F,k D S T,k G T A,k D S O,k J L Q,k G L T,k I Q L]),
  ([P K O Q,N J M R,P J M O,P E L R,P A E G,P E G J,P B D F,P D F O,P Q R S],[k A A J,k A A I,k F I A,k F L R,k G S S,k D D E,k G L K,k J A D,k I G E]), ([P E F O,P J M Q,P Q R S,P F J M,P J M O,P E I M,N M Q S,N I M Q,N D F J,N E G I,P I L M,P M R S,P K M Q,P O S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k K L T,k E D K,k A Q A,k A A I,k E E F,k B A T,k D J F,k G D S,k A J B,k F O F,k J R J,k J R M,k A J A,k K D K,k E O B,k E E S,k K D R,k J O D,k A S D,k D G L,k D O O,k E D R,k A S A,k G M G,k G T S,k K L S,k D K B,k E I M,k I I S,k L F K,k J Q I,k E T B,k G R G,k D D E,k G L K,k F D D,k J A D,k I G J]),
  ([P F K O,P D F O,N J M R,P Q R S,P E I M,P M R S,P J M Q,P O S T,N M Q S,N I M Q,N D F J,N E F O,N E G I,N L Q R,P I L M,N J K M],[k A A A,k A A G,k A A J,k A A O,k A L O,k E D K,k E O B,k D J O,k A A I,k B A T,k F T L,k G B B,k J R J,k E O E,k E E S,k F O M,k K F L,k A S D,k D G L,k D O O,k E D R,k A S A,k G M G,k G T S,k K L S,k D K B,k F E L,k E I M,k K D R,k I I S,k E T B,k G R G,k D D E,k G L K,k F D D,k J A D,k I G J]), ([P D F O,N J M R,P J M O,P Q R S,N M Q S,N I M Q,N D F J,N E G I,P I L M,P J M Q,P F J M,P F M O,P E I M,P M R S,P O S T,N L Q R,P K M Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k E L A,k K L T,k G J M,k L F L,k E D K,k A A I,k E E F,k B A T,k F T L,k J R J,k J R M,k E E S,k L F M,k B F J,k J O M,k J Q I,k J O D,k D G L,k D O O,k E D R,k G T S,k K L O,k L F K,k E I M]),
  ([N F K O,N D F O,N L Q R,P E I M,N M Q S,N I M Q,N D F J,P F J M,N E G I,P Q R T,N J M R,P J M Q],[k A A A,k A A G,k A A J,k A A L,k A A O,k A L Q,k B O T,k E L A,k B L L,k B S F,k J Q M,k E D K,k A A F,k D J O,k A A I,k B F L,k D B R,k A O R,k B O R,k J O M,k B L M,k B A T,k D A O,k F I B,k G L A,k K Q O,k E E G,k E M D,k E Q A,k E Q T,k D A Q,k I K O,k G T J,k J O O,k J O D,k E A Q,k E E S,k A S A,k D G L,k E D R,k D K B,k G M G,k K L O,k I I S,k E I M,k F E E,k B A O,k K B I,k I R K,k I R M,k D D E,k D L S,k G O D]), ([N F O Q,N J M R,P J K O,P E I M,N M Q S,N I M Q,N E G I,P I L M,N D F O,P J M Q,N E F O,P J L Q,P K M Q],[k A A A,k A A J,k A A M,k A A O,k E R K,k E A J,k I R R,k J J G,k B E A,k J R M,k E R R,k D B M,k D G E,k D O D,k D K F,k B D T,k E O B,k I M S,k A L R,k J F O,k D K B,k I I S,k I J M,k F L F,k K D R,k I F Q,k G O Q,k F B R]),
  ([N A B D,N G J L,N D F O,P J K O,P A E G,N B F O,P J M O,N J M R,P E L R],[k A A B,k A A J,k D D E,k J A D,k I F R,k D D Q,k G L K,k A M T,k E E K,k A O A,k I O M]), ([P E G J,P A B D,N A F O,N G I L,P F S T,P F Q S,P Q S T,N E I L,N K O Q,P D E J],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E L,k L F J,k A J I,k E O E,k A A I,k E S R,k B O O,k E G F,k E K T,k D G L,k D O O,k E D M,k B E A,k B Q Q,k G S Q,k B O L,k E R L,k B I K,k A D M,k G J R,k G O D,k G O F,k E E F,k L D Q,k G S O,k D L S,k D E F,k G T S,k I S O,k I T A,k E T S,k G S E,k G S G,k G S I,k D M T,k I D M,k I O T,k J D I,k E G Q]),
  ([N G I L,N J M R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E L,k L F J,k B K T,k E I S,k E J R,k A A I,k B B R,k D B Q,k E R R,k E S R,k B O O,k E G F,k E K T,k A S D,k D G L,k E D M,k E D Q,k E D R,k B I D,k B K S,k B A S,k B B A,k D B L,k G L A,k B O L,k B I K,k A S A,k K J R,k A S Q,k E D L,k D B M,k L A K,k E E F,k D K B,k E L M,k D K E,k G F A,k G E R,k L D Q,k J Q O,k E Q L,k E Q D,k G J Q,k K L S,k L F L,k L F O,k E I M,k L F Q,k G K G,k E O E,k I M S,k L F R,k F G O,k F L J,k K E E,k K F K,k L F S,k L F T,k A S J,k E E K,k E F D,k G F S,k I O M,k E G Q,k D F T,k G G T,k G S M,k I J J]), ([N E G J,P A B D,N A F O,N A F K,N J M R,N D F O,P J M O,P E I M,P I L M,P M R S,P D E G,P J K O,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E E S,k E E T,k B Q K,k E E K,k E F M,k E I S,k A A F,k B B R,k I O O,k B J R,k B A S,k B R O,k B B A,k I M J,k G F S,k E O B,k G G T,k J F J,k J F K,k D K B,k D K E,k I J J,k I M S,k F A A,k G S M,k D Q Q,k I A B,k G M J,k D E F]),
  ([P A B D,P G L Q,N J O Q,N K O S,N A F O,P D E G,N D F O,P I L M,N L Q R,P G I L,P K M Q,N A F J,N J M R,N D F K,P J M O,N A F K,P E I M,P M R S,P J K O],[k A A B,k A A L,k A A M,k A A O,k L G B,k A J J,k F O M,k F O R,k I M I,k A J I,k K F L,k K G O,k K G D,k G O D,k G J B,k I O T,k E R F,k E F B,k D M T,k I M J,k G S G,k K I O,k I S Q,k D M G]), ([N J M R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E L,k L F J,k L G A,k B K T,k E I S,k E J R,k A A F,k A A I,k B B R,k D B Q,k E R R,k B S E,k E S R,k B O O,k E G F,k D J O,k B K S,k B A S,k D A O,k B B A,k D B L,k G L A,k B S J,k B O L,k B I F,k D A I,k E M D,k E Q T,k D B M,k L A K,k B S K,k E E F,k G F A,k D A J,k J O D,k B E O,k G E R,k L D Q,k J Q O,k E Q L,k E O S,k B F L,k E Q D,k G K F,k G K G,k L F L,k L F O,k E O E,k A L R,k A M J,k G J I,k L F R,k I J S,k I K B,k F G O,k F L J,k E F I,k A D R,k A D T,k L G D,k D D A,k D D B,k D D M,k I J T,k I M S,k E G D,k K G A,k K G F,k I F M,k I F O,k E A M,k I J J,k G F S,k G G T,k E G Q]),
  ([N E G J,P B D F,P F K S,P D G J,P Q R T,N D F O,N J O Q],[k A A A,k A A B,k A A J,k A A O,k E E T,k E E K,k A A I,k D B R,k I O M,k E O E,k G K G,k K Q O,k I L I,k F I R]), ([N A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D G,k L E L,k L F J,k L G E,k E I S,k A A F,k D B T,k D D A,k D D E,k A A I,k D B Q,k E S R,k B O O,k E G F,k B E T,k B S G,k B A S,k D A O,k D B L,k G L A,k E R L,k B E S,k G J Q,k B S B,k D A I,k E B D,k E Q T,k D B M,k F L D,k F T A,k G G K,k K B F,k K D K,k D A Q,k B E O,k D A J,k D D J,k I J G,k G J R,k F J B,k F J I,k I J T,k I M R,k L G F,k E G D,k I M I,k K G A,k D G L,k E D R,k G L K,k G L Q,k K L O,k F J Q,k F B R,k E I M,k A O J,k B A O,k A O E,k I S K,k D D R,k F J S,k I F S,k J A G,k G J B,k I J M,k I F Q,k B R G,k E O E,k E O M,k G K G,k F B M,k I F E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P K O Q,P E G J,P G I M,N D F J,P F K S,N B D G,N E G I,P F M O,P Q R T],[k A A G,k A A J,k A A F,k A A I,k G K I,k G K K,k K Q O,k B F J,k E Q S,k J O D,k D G L,k D L S,k G M G,k I J B,k F E E]), ([N G I L,N D F O,P E G J,P Q S T],[k A A J,k A A O,k L A L,k L D L,k L E L,k L E T,k L G A,k L G G,k A A I,k D B Q,k E S R,k B O O,k E K T,k A S D,k D J O,k D A O,k D B L,k B O L,k E R L,k A S A,k A J J,k J S K,k D B M,k E E F,k F G G,k F T A,k K B F,k K D K,k K E D,k A J I,k B G S,k G O D,k B G R,k D L S,k L G I,k I R M,k L F T,k F G O]),
  ([N D F O,P E G J,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E L,k L E T,k L G E,k L G G,k L G J,k B K T,k A A F,k A A I,k D B Q,k E S R,k B O O,k E K T,k D J O,k B K S,k D A O,k D B L,k B O L,k E R L,k A J J,k I M I,k B I F,k B S B,k D A I,k E M D,k E Q T,k J S K,k D B M,k F G G,k F T A,k K B F,k A J I,k G F A,k B E O,k D A J,k J O D,k A M J,k G O D,k E Q L,k G J R,k I O I,k I J S,k L G I,k K G A,k K G D,k I G Q,k E F I,k E O E,k B M T,k E G D,k K F L,k G J I,k E R F,k J F J,k I O T,k J R M,k I M J,k D M T,k F G O,k K I O,k G S G,k D M G,k I S Q]), ([P E G J,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A L,k L D L,k L E L,k L F J,k L G E,k L G G,k L G K,k B K T,k A A F,k A A I,k D B Q,k B O O,k E K T,k D J O,k B K S,k D A O,k F T M,k E R L,k A J J,k E D L,k E Q T,k J S K,k F G G,k F T A,k K B F,k K D K,k A J I,k G F A,k E T M,k G O D,k E Q L,k G T S,k L G I,k J R M,k D O O,k E O E,k K F L,k F O M]),
  ([P D F O,N E I L,N D F J,P B E G,P F O S,P O S T],[k A A A,k A A B,k A A G,k F E L,k F J I,k E F M,k E J R,k G T T,k I G M,k D E F,k G L B]), ([P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A O,k L A L,k L D L,k L E L,k L G E,k L G L,k E F M,k E I S,k A A F,k A A I,k D B Q,k E S R,k B O O,k E G F,k E E K,k B A S,k D A O,k D B L,k E R L,k B S B,k E Q T,k D B M,k F T A,k G G K,k K B F,k K D K,k B E O,k A K K,k D O T,k J F I,k G J R,k D K B,k L G M,k E E T,k I J G,k G G M,k I O M,k L G F,k B R G,k E O E,k G T T,k E O M,k G K G,k D E F,k D L K,k G L B,k F E E]),
  ([P K S T,N D F J,N E I L,N D F G,P B E G,N F K M,N E G I,N E G M,P J M Q,P Q R S,P G J K],[k A A A,k A A B,k A A G,k A A J,k L G O,k E D K,k E A R,k E F M,k E M Q,k A A F,k D K B,k A A I,k B A T,k A K L,k G K R,k G G E,k D A D,k K K O,k K O A,k E S K,k E A B,k E F K,k K K J,k B D I,k E G F,k B B E,k I I S,k K A Q,k F E E,k F I R,k G L B,k G T T,k D E F]), ([N D F J,P J M Q,N E G I,P Q R S,P K O Q,N E I L,N D F G,P B E G,N F K M,N E G M,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G Q,k E D K,k E M Q,k A A F,k D K B,k A A I,k B A T,k G J F,k G K R,k G K T,k K O R,k K Q O,k E O G,k D A D,k G G D,k B T L,k E S J,k E S G,k G J O,k K J F,k I I L,k E D T,k E G E,k G F K]),
  ([P K O Q,P Q R S,N E I L,N D F O,N E G J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E A R,k E E K,k E F M,k E I S,k E M Q,k A A F,k D K B,k A A I,k A R O,k B A S,k E F T,k A J Q,k G J F,k G K G,k G K R,k G K T,k K O R,k A Q A,k A Q D,k E O G,k B F L,k D A D,k L A K,k G G D,k J O D,k I O A,k J O O,k K J G,k D O O,k A R D,k A S T,k E E R,k E B R,k E E D,k E D J,k A K S,k I O D,k A M J,k L G R,k A K J,k A L J,k E D F,k K O B,k F D T,k F E M,k F I J,k F S M,k D F O,k G L B,k G R F,k D F S,k B T L,k K Q O,k D E F,k E S G,k E S J,k I D A,k G I L,k E G E,k D I O,k F T R]), ([P Q R S,N E I L,N D F O,N E G J],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L G S,k E A R,k E E K,k E F M,k E I S,k E M R,k A A F,k D K B,k E O E,k B A S,k B S L,k A J Q,k I M M,k B J S,k B Q Q,k I O M,k G F S,k G G A,k D A D,k I O A,k E O A,k E O D,k E S K,k K O M,k B S T,k E I A,k E S G,k G G J,k G G M,k I J G,k K K R,k E G F]),
  ([N K O Q,N G K M,N E I L,N E G I,P L Q R,P G J K,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E D K,k E O E,k E A R,k E F M,k E M R,k A A F,k D J O,k D K B,k A A I,k B A T,k B J S,k I O M,k B S L,k E F T,k F O M,k I M M,k G F S,k G F T,k B J R,k A M O,k D A D,k L G T,k E O A,k E S A,k K O I,k E S I,k G G L,k E I F,k K J K,k A T T,k D G T,k D Q G,k E A K,k A T S,k G M K,k I A B,k J O D,k D K L,k F L E,k K A B,k I J K,k G O O,k I F O,k F B Q]), ([N D G J,N B F O,P J M O,P E Q R,P A E I,P M R S,P D G K,N A F K,P D E L,P E L M,P B E I],[k A A A,k A A B,k A A G,k A A J,k I J I,k E F M,k E I S,k I A B,k B A S,k G Q D,k G G K,k D D F,k G L L,k J A E,k I F R]),
  ([N I M Q,N E I M,N E G J,N D F O,P E Q R,P M Q R,P I L M,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B A A,k D I B,k D Q K,k E G G,k E G I,k A T R,k E E K,k E F M,k E I S,k A A F,k A A I,k B B R,k A R O,k A T K,k B A S,k B B A,k E D T,k G F S,k E O A,k G G R,k K Q E,k L I A,k G G D,k K J A,k K J D,k E S L,k A T S,k E D Q,k D K L,k J O D,k B F Q,k F G J,k F L E,k F T G,k G K B,k K E K,k B F R,k A D Q,k A G L,k A L A,k E G E,k E G T,k E I F,k G O G,k G L R,k G T T,k I O L,k I J K,k I J O,k D E J,k F B O,k L I B,k I B A,k I O O,k D D M,k E E R,k E T R,k G Q E,k J B E,k I D I]), ([P I M Q,P K O Q,N J K Q,P G J K,N E G I,P M Q R,P M Q S],[k A A A,k A A G,k A A O,k E D K,k K J F,k G F M,k A A F,k B A T,k E D S,k G G D,k K I S,k K Q G,k E S D]),
  ([N M O Q,P D G J,N E I L,N D F O,N E G J],[k A A A,k A A B,k A A G,k A A L,k A A O,k L G O,k L A K,k L G T,k E E K,k E F M,k E J R,k A A F,k I O O,k E I O,k E S B,k E S Q,k E S R,k A M S,k F T S,k I O M,k A R O,k J E F,k D A F,k E F T,k E S D,k A T A,k E E R,k G A B,k A M R,k E O A,k E O E,k E S K,k A Q J,k K Q G,k L I E,k E D J,k G A D,k L I D,k A M J,k K J D,k D Q G,k E D Q,k I D A,k I K B,k J M T,k J O D,k K E J,k F G J,k F L E,k I B A,k D D M,k E T R,k G Q E,k J B E,k I D G]), ([P M O Q,N J K Q,P G J K,P L Q R,N E G I,P I L M],[k A A A,k A A G,k A A J,k A A L,k L G O,k E D K,k A A I,k B A T,k G K B,k J O D,k E D O,k E D Q,k K I R,k K J D,k E S M,k G G D,k K O Q])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N E I L,N E G J,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L G T,k E E K,k E F M,k E I S,k A A F,k D K B,k A A I,k B B R,k E I O,k E S B,k E S Q,k E S R,k B G T,k A R O,k B A S,k E F T,k B B A,k G F A,k G F S,k G G B,k B L A,k E O A,k K I Q,k L I G,k G G R,k E S K,k E I F,k E O T,k E S D,k L I F,k L I A,k K Q G,k L I E,k G G D,k L I D,k K J A,k K J D,k I J G,k I J J,k E S L,k A T T,k D G T,k D Q G,k J O O,k A T S,k G M K,k B F T,k F G M,k F L G,k D K L,k B F R,k G O O,k L I B,k F B O]), ([N M O Q,N E G J,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L A K,k L I I,k D T A,k E A R,k E E K,k E I S,k E J R,k A A F,k D J Q,k B B R,k I O R,k B A S,k J E F,k B R M,k D A F,k E Q S,k B B A,k G F S,k A I B,k E S K,k J F I,k E O A,k B K B,k G G G,k G G J,k J O O,k J O Q,k G G S,k B J T,k B K A,k D A I,k E Q D,k E Q E,k I M E,k A M J,k J F J,k I M K,k I M L,k E S L,k J F D,k I J T,k A J M,k A S A,k G G K,k F G J,k G K D,k K F I,k D D A,k D K D,k A J L,k G Q F,k E R O,k E S Q,k G Q D,k J L E,k J L S,k G F I,k I O A,k G M A,k D F E,k I D E,k I D F,k E T S,k J D B]),
  ([P E I Q,N E G M,P K S T,N E J L,N D F G,P B E G,N F K M,P F G M,P M R S,P I Q R,N J M R,N D K M],[k A A J,k J L E,k J L S,k D K E,k K A R,k I I T,k A M D,k F E E,k F I R,k A M B,k G L B,k D D G,k D E I,k F A M,k I D O]), ([P B D F,P D E I,P L R S,P E I L,P J L R,P K S T,P D F K,P F J M,N B K M],[k F I R,k I E I,k K B B,k I G T]),
  ([N E I Q,P J L R,P L R S,P E I L,P K S T,P F J M,N A K M,N D F G,P B E G,N D F L,N B K M,N F K L],[k A A J,k D K D,k I I D,k L I L,k I B E,k D E G,k G L B,k F E E,k G R B,k K B B,k D L D]), ([N E G J,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L I I,k L I J,k B K T,k E E K,k E F M,k E I S,k E J R,k E M O,k A A F,k A A I,k B G T,k A R O,k B A S,k J E F,k E O O,k F G R,k F L L,k G A S,k G K B,k G K T,k K O J,k A Q A,k A Q D,k A O M,k B F F,k J O E,k E R O,k E S Q,k G G B,k A S S,k D O S,k E E L,k E E O,k K I S,k L I G,k A Q F,k A S A,k A S Q,k E B M,k E D S,k B M L,k E R A,k I I K,k D K E,k B B E,k K Q D,k G F E,k G G D,k B L E,k K M O,k K M Q,k E Q K,k E D G,k E R B,k E D B,k E E Q,k A M E,k K Q L,k K R E,k G F Q,k G G K,k B M Q,k E R F,k L I M,k J L A,k J L S,k L I K,k K A M,k I I T,k I D L,k A M D,k F I R,k A M B,k D D G,k F A M]),
  ([P M R S,N J M O,P A B E,N A D F,P J M R,P F J M,N E F S],[k F T A,k J M O,k G M D,k D Q S]), ([N D F J,P L O Q,N E J L,N A D F,P A B E,N B D F],[k A A J,k D F Q,k G M D,k A A I,k D Q R,k G J K]),
  ([P L O Q,N E F J,N D K M,P K R S,N E J L,N A D F,P A B E,N B D F],[k A A G,k A A J,k A A M,k L I R,k A A F,k A A I,k F S K,k E G S,k K M O,k I L B,k E B S]), ([P D F J,P M O Q,N E F J,P K R S,P J M R,P M R S],[k A A J,k A A M,k F T A,k A A I,k F S K,k E D B,k K M Q]),
  ([N I L M,N B E G,N B D F,N D K M,N A D F,P E G J,N F K M,P K S T,P F K S,N B D K,N D K L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B G G,k D O E,k B K T,k A A F,k A A I,k D A A,k B G F,k B F F,k B M O,k E K F,k E O O,k E Q S,k D A B,k B M M,k I B M,k G E L,k G K T,k D S D,k E R O,k J G A,k D J E,k F M R,k A R A,k D O K,k J E I,k J F A,k J F E,k D E B,k D O R,k F B B,k L I S,k K G Q,k E R B,k K R E,k L I T,k D F R,k G J L,k L I Q]), ([P I L M,P F K S,P F O Q,P K S T,N D K M,P E I L,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J F D,k E J R,k E M O,k J O D,k A A I,k D A A,k F K K,k F M R,k B F F,k D A B,k A E F,k D J F,k D J G,k D J L,k D L I,k G B T,k G D F,k G D S,k A K T,k E O A,k K J G,k E S Q,k E S R,k B D K,k K J D,k B D F,k D R T,k J G D,k G T R,k F R E,k A K B]),
  ([P F K S,P K S T,N D K M,P E G J,N B D F,N F K M,P E I Q,N D K L,P F O Q,P E I L,P A B D,P D F K],[k A A G,k A A J,k A A L,k A A M,k A A O,k L J B,k A M D,k F E E,k A A F,k A A I,k D A A,k A M B,k E K F,k E Q S,k D A B,k F A M,k G K T,k L J A,k E R O,k G T S,k I A T,k I B K,k F S K,k F S M,k J L D,k K G K,k K I J,k E R F]), ([N I L M,N J K S,P G Q R,P F O Q,P E G Q,P A B D,P K S T,N B D F,N D K L,N D K M,N J K R,P E G I,N F J L,N F K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E M O,k A A F,k A A I,k E J E,k E K F,k E Q S,k K J G,k I I K,k J E G,k J S S,k G E L,k K M Q,k D K R,k E R F,k B A J,k J E O,k D J E,k I K K,k J O G,k J S B,k D S G,k E L D,k I B F,k I B M,k K R E,k F A M,k K M R,k J D O,k J D T,k J S G,k J K Q,k I K D]),
  ([P E F J,N J M O,P K S T,P F L R,N E F L,N B D F,P O Q T,N G I L,P F I L,P A B D,P D E F,P J R S,N D K M],[k A A J,k A A M,k A A O,k F M J,k I K K,k A A I,k J O J,k E K J,k J S Q,k K R B,k D L M,k D O L,k J D O,k I A S,k F A M]), ([N E F J,N G I L,N J K R,N F J L,N F J O,P E I L],[k A A J,k E B S,k J G J,k A A I,k E K J,k K M O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D F J,P M Q R,N B D F,P K S T,N D K M,N J K R,P E I L,P E I Q,P I Q R,N D F O,N I L Q,N F K M,P G Q R,N D K L,N F K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A L J,k D D L,k D L R,k D L J,k B L G,k E K A,k K J F,k B K T,k J T A,k A A F,k A A I,k F S E,k F S M,k A K T,k E Q K,k A S G,k B I R,k E O O,k K J G,k E O A,k A S I,k I L B,k B D K,k L J E,k B D F,k B D I,k I K Q,k J O D,k B D E,k D R T,k L J G,k G T R,k I E T,k A K B,k E L D,k F R E,k J G D,k D J F,k F D E,k I K L,k G L G,k J K Q,k D F D,k L J F,k K M Q,k B G L,k E M B,k B G M,k I D B,k A M J]), ([P K S T,P D F K,N B D F,P E I L,N D F O,P E I Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A L L,k D D L,k D L R,k L I O,k B K T,k E I S,k E J R,k E M Q,k A A F,k A A I,k I O I,k D A A,k A O R,k B A S,k A O O,k E O O,k D A B,k L J D,k J O E,k B G D,k K B A,k K B I,k K J G,k E M M,k E R O,k E S Q,k E S R,k J T A,k K J D,k K J F,k A S G,k L J I,k A S I,k D L D,k I A A,k J T G,k D F A,k D R T,k D S E,k D S G,k D S L,k J O D,k J S S,k E Q S,k E R F,k F G R,k G E L,k J T K,k K B B,k J G A,k J G M,k J L O,k D J E,k I K R,k G Q S,k G L T]),
  ([N J K R,P K R S,P J K S,P D E F,N F K M,P I Q R,N I M O,N B D F,N D F O,N O Q T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L I O,k E R G,k E M O,k A A I,k B F F,k G K T,k K J G,k E S Q,k B Q G,k E L D,k K J D,k B Q F,k I E T,k D R T,k D S J,k J T A,k K G L,k F M Q,k F O Q,k J E I,k D J O]), ([N I L M,N E F J,P D F K,N D F O,P E I Q,N B D F,N K S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A L R,k L I O,k E O M,k B K T,k E M Q,k A A F,k D J G,k A A I,k I O I,k B F G,k B M O,k E K F,k E O O,k E Q S,k E R A,k B M M,k G K T,k K Q L,k K Q D,k E R O,k E R B,k J K L,k L J K,k B E D,k F S K,k F E D,k F M Q,k G T S,k J E I,k J F E,k D E B,k L I R]),
  ([N K R S,N F K Q,P F J M,N I J M,P K O Q],[k A A G,k A A J,k A A L,k A A O,k A A F,k A A I,k K Q D,k K Q G,k E Q B,k E S D,k G J L]), ([N O Q T,P E G I,N E F J,N F K R,N I O Q,N I J O],[k A A J,k E L D,k E Q F,k A A I,k J G G,k J T J]),
  ([N E F J,P D F K,P E I L,N B D F,N D F O,P E I Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A L L,k A L R,k D D L,k D L R,k L I O,k L J J,k B K T,k D T A,k E J R,k A A F,k D J G,k A A I,k I O I,k A K T,k A O R,k A Q E,k E O M,k L J L,k I F A,k E O O,k J S F,k J O B,k B E G,k F A E,k I K Q,k J E S,k J F D,k J O D,k J O E,k B T I,k B E F,k I A G,k A I D,k A S A,k F M O,k F D G,k A E L,k D K S,k D L A,k A S D,k B F S,k D M B,k J R A,k G A M,k K Q O,k L J M,k E O G,k E S J,k F M Q,k B T L,k J T E,k J T I,k E S G,k L J O,k K Q L,k E O T,k F S R,k G A E,k I A A,k D S M,k D E T,k D R T,k G L T,k J J Q,k F Q R]), ([P O Q T,P E F J,N D F O,N F K M,P M O S,P F O Q,N K S T,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E O M,k E I S,k A A F,k A A I,k K Q L,k K Q G,k F K I,k F M D,k B A S,k K Q O,k B G L,k D A F,k E M B,k E Q S,k L A K,k G D F,k A E F,k D J E,k D J L,k B G M,k E S J,k J O D,k G D J,k K J G,k G B M,k G D S,k A M J,k K J F,k D L E,k B D K,k E S Q,k I D B,k F D T,k B D I,k K G M,k K J D,k A K Q,k D F D,k D R T,k G L J]),
  ([P D F K,P E I Q,P E I L,N B D F,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A L R,k D L R,k L J J,k L J Q,k E I S,k E J R,k A A F,k A A I,k I O I,k E O M,k A R A,k B A S,k J S F,k F M D,k A Q T,k B T I,k G D A,k D J E,k G D E,k E O E,k E O G,k G B M,k B T L,k E S G,k L J R,k E S D,k G E L,k K F R,k K I S,k J G A,k B J B,k D S D,k E K S,k E L D,k G T R,k K Q D,k K J G,k F Q O]), ([P J K R,P K R S,P F O Q,P E I L,N L M Q,P D E F,P F R S,N B G I,P I L M,N J K M],[k A A A,k A A B,k A A G,k A A J,k J F O,k D R O,k E O A,k A A I,k B A G,k F Q O,k J M L,k B A T,k B A F,k G G D,k D S K,k K F L,k D E T,k G L T,k F D K,k F D L,k F D Q,k K F K,k D K K,k E S J,k J M I]),
  ([N G I L,N J K R,N D F O,P D G J,P F O Q,N I J M,P F K O,P F K M,P K M Q,P E J K,N B G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G O,k D E T,k D R T,k A A F,k A A I,k K J D,k G K B,k E S Q,k D A F,k G D S,k G K D,k G K G,k E S K,k D J L,k E Q D,k E S J,k E O E,k K F K,k I M S,k I O M,k D K F,k D S K,k J M M,k G L T,k F D L]), ([P G I L,N D F K,P E G J,P I L M,N J K M,P I L O,N E F O],[k A A J,k K F L,k J I B,k I G Q,k D J O]),
  ([N D F K,P E I L,N D F O,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L I O,k D L I,k D L J,k D L K,k D L R,k B K T,k D T A,k E J R,k E M Q,k E M T,k A A F,k A A I,k A L A,k B F K,k B K S,k K E Q,k E O O,k G J T,k G K B,k A F A,k G T S,k I A A,k A M J,k B G J,k D A D,k E Q S,k E S D,k D M T,k A E I,k D R R,k I D D,k E S K,k I D E,k I O T,k D T D,k E O A,k J F O,k G D O,k D J I,k F M T,k F O D,k J F R,k L K B,k D M B,k D E T,k D L S,k D O O,k L K A,k I O J,k L J T,k E Q R,k K Q G,k B M J,k J M F,k E O E,k F D K,k F Q K,k F T T,k G L T,k D S K]), ([P J K R,N E I Q,N B D F,P D F K,P K R S],[k A A A,k A A B,k A A J,k A A M,k E A R,k E F M,k D K D,k B E E,k F S K,k A J Q,k B E D,k G T T,k F Q O,k F E D,k D E G,k D Q Q,k G M D]),
  ([N B E G,N E J K,N J K R,P I Q R,N E G I,N G K L],[k D O R,k D Q A,k K G L,k A S K]), ([N E J K,P E I L,N D F O,N B D F],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L I O,k D D L,k L K D,k B A D,k E G M,k A A F,k A A I,k A Q T,k J E K,k A L L,k I O I,k L J S,k I O G,k E G S,k A R A,k B J Q,k A O O,k A O R,k J F D,k E G L,k E K F,k E Q S,k E R A,k I I K,k J E I,k F G R,k G K T,k K Q D,k B Q I,k L K E,k K M Q,k L K F,k E D B,k G T S,k A L D,k A L F,k G R B,k I L B,k A L B,k G L B,k E B S,k G Q M,k D E G,k A O K,k I B G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P B E G,P F J M,P E I L,N D F O,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L I O,k D D L,k L K D,k L K G,k B K T,k E M Q,k A A F,k A A I,k I F D,k A G B,k G T S,k A L L,k L J S,k I F B,k E O O,k I E M,k A L D,k A L F,k I O F,k A O O,k A O R,k D K D,k A L B,k E L O,k E L R,k I L B,k I K Q,k F G R,k K Q D,k E K F,k G Q M,k G R B,k F K L,k I B T,k I I K,k K J G,k G L B,k E E D,k D E G,k J O F,k I B G,k A O K]), ([N E G I,P E I L,N B D F,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G O,k D D L,k L I O,k L K D,k L K G,k E M Q,k A A F,k D J O,k A A I,k A L L,k I O I,k L J S,k A J J,k A O O,k A O R,k D K D,k E G L,k I K Q,k E Q S,k E R A,k G K T,k K Q D,k B Q I,k F Q O,k K J G,k K M Q,k E E D,k J O G,k L K I,k D O R,k J T A,k K A L,k K G L,k A M A,k F E D,k F O Q,k A L T,k E O M,k F A L,k L J A]),
  ([N E F J,P E F K,P D E F,P J L R,P M O Q,P G I L,P E G I,N F K R,N I O Q,N I J O],[k A A G,k A A L,k A A O,k J E G,k L J O,k J S S,k K Q L,k E R F,k F M R,k K B B]), ([P E I L,N B D F,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D D L,k D L R,k L K D,k L K G,k L K J,k B K T,k D T A,k E F M,k E M Q,k A A F,k A A I,k A L L,k L J S,k I F A,k I O G,k E O O,k A O O,k A O R,k A T M,k D K D,k D K I,k I K Q,k I K R,k E K F,k E Q S,k E R A,k I I J,k J E I,k J E M,k G K T,k K Q D,k D K A,k D J E,k E M M,k F Q O,k F M Q,k J L O,k K J G,k L K K,k F M D,k F M F,k E O M,k L J E]),
  ([P E F J,N J K R,N B D F,N G I L,N B E G,N D F O],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k A F I,k D D L,k D L R,k L K L,k B L G,k D T B,k E A S,k E O K,k A A F,k A A I,k A R A,k B B R,k A F F,k D K B,k E Q K,k I F A,k E F T,k K J G,k A Q T,k A Q M,k A J Q,k K J A,k B D K,k B L R,k A J S,k I M O,k E S L,k B D L,k E Q J,k A I O,k B M F,k A G J,k A K S,k A L L,k E Q Q,k A I E,k A I F,k D K S,k A O R,k F Q M,k F M D,k F M I,k F M J,k A Q Q,k K I Q,k E O M,k K K K,k B F A,k E S K,k K O B,k D B B,k E M M,k E S Q,k J S O,k D Q G,k A F S,k I E R,k F A R,k I A S,k E G J,k D E E,k F A L,k J K Q,k J L K,k L J F,k I D A,k K M Q,k J B K,k B G L]), ([N F J O,N F K R,P F G L,N B E G,N J K S,N E F J,P G L O],[k A A J,k A A O,k E D F,k J G I,k A A I,k D Q B,k K O B,k J T B,k E S Q]),
  ([N F K R,N J K S,P F I L,N E I Q,N G I L,N B D F,N D F O,P F G L,N B E G,N E F J,P G L O],[k A A A,k A A O,k L K L,k L K O,k E F Q,k A L J,k G T T,k D Q G,k D Q O,k J T D,k K K O,k E S Q]), ([N J K S,N E I Q,N M O Q,P G L O,P E G I,P K R S,P D F K,N D F I,N B D F,N D F O,P F G L,N E F J],[k A A A,k A A G,k A A J,k A A L,k L G O,k D K S,k G T M,k L K L,k A A F,k D J G,k D K D,k I O I,k B K G,k D A F,k E F T,k E S K,k J O D,k K K J,k L K Q,k F E D,k F M Q,k J E T,k J F B,k E K O,k D E D,k I M R,k G L I,k D Q K]),
  ([P J K S,N J K O,P E G I,N I O Q,N B D F,P D E J,P K S T],[k A A A,k A A M,k F Q Q,k E J T,k F S M,k J G Q,k I A A,k D S G]), ([P D F K,N M O Q,P E G I,P K S T,N J K R,N D F O,P G L O,N B D F],[k A A A,k A A G,k A A J,k A A L,k A A O,k L G O,k A L R,k D L R,k L K L,k E A S,k E O K,k A A F,k A A I,k I O I,k D K B,k D A F,k E F T,k J S F,k K J G,k A J D,k A J Q,k E S K,k J O D,k B R E,k B D K,k L K S,k B D L,k K K J,k A K S,k A I E,k A K G,k G T M,k D K Q,k L K M,k L K R,k A T T,k B A A,k K J D,k I M R,k E S Q,k E K O,k K B I,k J E T,k F M R]),
  ([P J M O,N D K M,N J K R,N D F O,P E G I,N B D F,P K S T],[k A A A,k A A G,k A A J,k A A M,k L G O,k A F I,k D L R,k L K L,k D T B,k E A S,k E K A,k A A F,k A A I,k D K B,k I F L,k B R M,k E F T,k K M Q,k A J D,k K M O,k B G L,k D A F,k E M B,k A M O,k I L E,k B G M,k E S K,k A M J,k I D B,k D S R,k L K T,k A F D,k A L A,k D L J,k D L K,k D O F,k I A A,k I G L,k G J A,k L K A,k D J S,k J F M]), ([N D K M,P K S T,N B D F,N J K R,P E G I,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D L R,k L K L,k L L A,k E F O,k B K T,k A A F,k A A I,k D K B,k L A K,k E F T,k E O O,k K J G,k A J D,k F G R,k G K T,k B D K,k I L E,k E M M,k E S Q,k B D L,k K J D,k A K S,k A T T,k D Q G,k G T M,k A T S,k G T T,k L K M,k I L B,k E D B,k E B S,k G R B,k K M O,k G L I,k E G A,k D E E,k D E J,k K J B,k I E S,k J M E]),
  ([P D K M,N J K R,N D F O,P E G I,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D L R,k L K L,k D T B,k E A S,k E K A,k A A F,k A A I,k A O R,k D K B,k I F A,k E F T,k G A S,k A L L,k A L Q,k A O Q,k A J D,k E M B,k L A K,k A L A,k D L J,k A M G,k A M O,k B L K,k A F A,k I A A,k I G L,k I K B,k D M T,k D J S,k I O T,k E O A,k J F M,k L K A]), ([N D F J,N L M Q,N E J M,N D F O,N B G L,P G L M,N J K R,P E G I,N B D F],[k A A A,k A A B,k A A J,k A A L,k A A O,k A F A,k D L E,k L K L,k L L D,k E F O,k E K A,k D K F,k A A I,k D M T,k L L B,k G T T,k I G L,k I O T,k D Q G,k D J S,k K J D,k J F M,k D S S,k E S Q,k I M S,k J J O,k E O E,k G J O,k K Q O,k E S J]),
  ([N M O Q,N J K R,P E G I,N D F O,N B D F],[k A A A,k A A G,k A A J,k A A M,k L A K,k D L R,k L K L,k L L D,k E A S,k A A F,k A A I,k B G L,k D K B,k L L A,k D A F,k E M B,k K J G,k B G M,k A J Q,k E O M,k B D K,k A M J,k I O A,k B D L,k I D B,k A K S,k L L E,k A I E,k G T M,k A L D,k F D T,k I O E,k F M D,k E O E,k J E Q,k J E R,k K Q O,k E K O,k D E D,k E S J,k I M R,k G L I,k K J F,k D Q K]), ([N J K R,P E G I,N D F O,N B D F],[k A A A,k A A J,k A A L,k A A O,k L K L,k L L D,k L L F,k B L G,k E O K,k A A I,k D K B,k L L B,k G K B,k G K T,k K J G,k K J T,k E O M,k K Q L,k E R O,k E B A,k L J K,k A K R,k A I E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D F J,P M O Q,N G I L,P J K R],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k L G O,k E M Q,k A A I,k F S K,k K O J,k K O Q,k K Q A,k F S I,k E S M,k E K K,k K I R]), ([P M O Q,P J K R,P D E J,N I J M,N G I L,P E G I,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L L I,k E J R,k A A F,k A A I,k B E E,k A I J,k D L E,k I A A,k I G L,k G K B,k B E D,k G J L,k A G M,k D J S,k E Q B,k D S Q,k K Q D,k J F B,k F M Q]),
  ([P E J K,P O Q T,P D E J,P J K R,N D F O],[k A A A,k A A O,k F Q O,k I M S,k K Q G,k E O E]), ([N K R S,P E G I,N B D F,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L K L,k L L G,k E A R,k E F M,k E J R,k E M Q,k A A F,k I F D,k D T K,k K Q D,k D K B,k K Q A,k A G R,k E M E,k A J D,k A J Q,k E G B,k B Q T,k K Q F,k I O K,k F Q F,k D B F,k L L J,k D T J,k E S D,k B T E,k K Q G,k L L K,k E S L,k E O E,k D A I,k I O E,k G I Q,k I G L,k J F M,k D J S]),
  ([P E G I,N B D F,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L K L,k L L G,k L L L,k E A R,k E F M,k E J R,k A A F,k D K B,k F G D,k F K S,k F S K,k A J Q,k G O K,k A E R,k I A A,k I G L,k F Q O,k D M T,k D F I,k J E J,k I O T,k A G M,k J F M,k D S Q]), ([P J K R,P K R S,N B D F,N D F O],[k A A B,k A A G,k A A L,k A A M,k L I O,k L K L,k L L M,k A A F,k F K S,k F S K,k G E E,k E F T,k A E R,k G T S,k D M T,k D O O,k I O T,k K F L]),
  ([N D F J,P M R S,N G K M,N D F O,N B D F],[k A A B,k A A G,k A A J,k A A L,k L I O,k A F A,k L K L,k L L M,k A A F,k G T S,k D M T,k D J O,k E F T,k D O O,k I O T,k J O D,k K F L,k I O I,k I G Q]), ([N J K R,N B D F,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A F I,k D L R,k L I O,k L K L,k L L G,k A A F,k A A I,k A Q A,k A R S,k E F T,k K J G,k A S R,k K J A,k E B R,k E E D,k B J Q,k E S L,k A K S,k I E T,k I F J,k I O D,k D K S,k D K T,k A E L,k D K Q,k D M D,k I O Q,k L L Q,k A L A,k A L J,k I O E,k I O I,k J S D,k E O E,k E O G,k J O D,k B S J,k A G M,k D L S,k D O O,k D R T,k B R I,k J Q F,k K J D,k K I Q,k D S S,k E S Q,k G K T,k K O B,k J Q Q,k F D T,k F S M,k A M J,k G L B,k G R F,k B T L,k K Q O,k D E F,k E S G,k E S J,k I D A,k G I L,k E G E,k D I O,k F T R]),
  ([N B D F,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L I O,k L K L,k L L M,k L L R,k B K T,k E M Q,k E M S,k A A F,k A A I,k I F D,k A R S,k D J O,k L L O,k B K S,k E F T,k F O O,k D T K,k E Q R,k K Q A,k E D L,k A G R,k E F G,k F R O,k K Q F,k D K Q,k D B F,k G I B,k D T J,k E S M,k B T E,k K O Q,k E S L,k E S D,k D A G,k G F G,k K Q G,k B S M,k D O O,k E L J,k G T S,k F S F]), ([N K O Q,P K O R,P E L M,N J K M,P E G J,P A E G,P B D F,P D E I,P I K R,P K O S,N I K O],[k A A A,k A A J,k A A M,k E F S,k E O E,k J A Q,k K E F,k E T R,k D D E,k G L K,k I J O,k F J K]),
  ([N K R S,P D E I,P B D F,P I L O,N D F J,P E G J,P A E G,P G I K,N E K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k E O K,k E M Q,k E M S,k A A F,k A A I,k G F A,k E I E,k E Q R,k K Q D,k F F O,k K Q A,k B L A,k B A L,k F F K,k E I I,k E M E,k E Q B,k K Q F,k A J F,k D B F,k E I D,k B T E,k E S L,k D A G,k D A I,k F F S,k B S M,k D A M,k G I Q,k E F G,k B T I,k G F B,k D B O,k G F D,k E Q O,k E Q Q,k L L T,k K Q G,k E S D,k G J L,k K O Q,k I I M,k E S M,k D D E,k K F Q,k K G T,k K E G,k J A L,k E T R]), ([P M O Q,N G I L,P K R S,P E G J,P B D F,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D G L,k D O O,k E D M,k E D O,k E D Q,k B K T,k A A I,k G T Q,k B K S,k G K B,k G K T,k A J I,k E D L,k E I O,k E S Q,k G F E,k K J D,k B L E,k K K A,k K K B,k B E E,k F G D,k F K S,k E Q K,k E D S,k B E D,k G L Q,k F F R,k F I Q,k F B L,k K I A,k I J B,k I J E,k D L S,k G O D,k I E E,k D D E,k D D F,k D D O,k I L M,k I E F,k E I J,k I T T,k K R E,k G F Q]),
  ([N A B D,P J K R,P K R S,P E L M,N J K M,P E G J,P A E G],[k A A J,k G L K,k D D E,k F J M,k I J O]), ([P D E L,P A B D,P B D F,P K O Q,P O Q T,P J K R,P K R S,P E L M,N J K M],[k A A L,k A A M,k I J O,k K B A,k J D E,k E T E,k E T S,k I J A,k K F J,k B F L]),
  ([N F S T,N D F K,N E G I,P D G I,N I K R,P O Q T,P K O Q,P J K R],[k A A M,k K F J,k K F F,k I L G,k K M K,k E E D]), ([P J K R,P M R S,N E G I,P K R S,P B D F,P K O Q,N G I L,P E G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A S D,k D G L,k D T L,k A R Q,k G E E,k L M B,k B K T,k A A F,k A A I,k B E E,k F G D,k A S A,k E A M,k L A K,k B K S,k E I F,k E S D,k G J F,k B E D,k G O J,k D K B,k E D L,k B Q M,k F I Q,k G F E,k L M D,k G O D,k L M E,k D L S,k D F L,k L M F,k E T S,k J B S,k J D E,k I J Q,k I L O,k E E B,k E E D,k B Q A,k K M B,k J D A,k E S Q,k J K T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D F K,P A B D,N J K R,P K O Q,N E G I,N L M Q,N G I L,P M R S,P B D F,N M O Q,N F K M,P E G J],[k A A A,k A A G,k A A J,k A A O,k A S D,k E D Q,k A A I,k A S A,k K J D,k K J G,k D K B,k E S Q,k E E D,k I I S,k G K G,k E G E,k I L G,k J O M,k L A M,k E A L,k K Q O,k K J F,k E S J]), ([N F K S,P Q R S,N E G I,N D F O,P D E I],[k A A A,k A A G,k A A J,k A A M,k L G O,k A A I,k K B I,k I R J,k E G L,k K A L,k E E F,k K K O,k B E F,k B E G]),
  ([P A B D,P F K S,P B D F,N J K R,P K O Q,N E G I,N L M Q,N G I L,P M R S,N M O Q,N F K M,P E G J],[k E T E,k L M I]), ([P M R S,P K O Q,N D F J,N E G I,N G I L,N D F O],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k A S D,k D G L,k E D Q,k L I O,k L L S,k A A F,k A A I,k A S A,k G M G,k B T J,k G J F,k D K B,k B S S,k B Q R,k B T F,k B L B,k B T E,k L M B,k L M G,k D A F,k E I F,k E O T,k K J D,k E S Q,k F L R,k G K G,k L M J,k B F L,k L M K,k D D E,k G L K,k I I M,k I J A,k I G E,k F E E,k K Q O,k E I K,k E S J,k I S A,k G J O]),
  ([P K O Q,N G I L,N E G I,N D F J,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A S D,k D G L,k D T L,k E D M,k E D O,k E D R,k L I O,k L L S,k L M L,k B K T,k A A F,k A A I,k A S A,k A J J,k A S M,k G M G,k E S L,k B K S,k G J F,k D K B,k A J I,k B A B,k D A G,k D A I,k K J A,k E D L,k B Q R,k D K J,k B M S,k B E E,k F R D,k B E D,k L M A,k F E D,k F G D,k G F E,k K E I,k L M B,k E I F,k E S D,k J K S,k L M D,k E T R,k G O D,k D L S,k J B A,k L M F,k E E D,k E T S,k K M M,k J D A]), ([N G I M,N I O S,P J K O,P M Q S,N I K O,N E G I],[k A A G,k A A M,k E D T,k E E B,k A A F,k K L I,k B O J,k G J I,k E S G]),
  ([N D F S,P Q R S,N G I L,P G L Q,N E G I,P D G I,N D F J,N D F O,P G I O,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k A S D,k D G L,k E D O,k E D Q,k E D R,k A J E,k L I O,k L L S,k L M M,k I L F,k J B T,k B K T,k E M R,k A A F,k A S M,k A E G,k E O E,k B K S,k B S L,k B A B,k B D T,k B Q Q,k E D L,k D A D,k D K J,k B F K,k I O J,k E S K,k I O B,k L M O,k L M A,k I I O,k I O L,k J D E,k I J Q,k G I R,k G J A,k E R I,k K L M,k K L O,k K L R,k E I B,k E I L,k E F J,k E I M,k E E F,k G J O,k K S T]), ([P G I M,N F S T,N D F O,P K M Q,N L M Q,N B D K,P B E I,P Q R S,N M O Q,P D G I,N D F K],[k A A J,k I O L,k I J B,k A A I,k B O E,k E G E,k G K D,k I D M,k E R J,k I R S,k K F K]),
  ([P J K R,P A B D,N E G I,N D F O,N G I L,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L I O,k L L S,k A S D,k D G L,k D O O,k E D O,k E D Q,k L M M,k B K T,k E F M,k E M R,k A A F,k A A I,k B E E,k A S A,k A S M,k F F O,k G T Q,k E O E,k B K S,k B S L,k B E D,k D K B,k B A B,k E A M,k B E A,k I M S,k E D L,k D A D,k E T D,k I M M,k D K J,k I O B,k L M A,k F G D,k K E B,k K E I,k L M B,k G O D,k G O F,k E T Q,k E T R,k D L S,k D E F,k I O J,k I T B,k B M G,k E E D,k J B A,k E R M,k G J G,k E Q M,k K J O,k E F I,k E S Q,k L M Q,k E T S,k K F D,k K F F,k K F G,k B M K,k E E J,k I T O,k J A J,k B G Q,k B G R,k E Q O,k E S G,k F A J,k G I R,k E G O,k L M R,k E D T,k K J L,k E S J,k B Q J,k K F K,k E E I,k I R M]), ([P D G I,P Q R T,N D F O,N E G I,P J K O,P A B D,P G I O,P M Q S,N G I M],[k A A A,k A A B,k A A J,k A A M,k L L S,k B K T,k A A I,k B K S,k E D L,k I O J,k L M O,k J B T,k E T S,k K F E,k K F K,k K M J,k I R M,k E E F]),
  ([N G I M,P A B D,P J K O,N G I L,N D F O,N E G I,N L M Q,N J K R],[k A A A,k A A B,k A A G,k A A M,k L G O,k L I O,k A S E,k D G L,k D T L,k E D T,k E E A,k B R B,k B L G,k A A F,k B E A,k E S K,k F F M,k I M I,k K J F,k B L F,k B L S,k E A M,k E F K,k E S J,k B M B,k E E E,k K I K,k K L D,k L M T,k D L S,k G O D,k F G B,k F G I,k B S T,k E S G]), ([P B D G,N I M Q,P D E I,P Q R S,P J K O,P A B D,P D G J],[k A A L,k A A M,k A F K,k G O D,k F A D,k F G A,k F G B,k E B B,k I J M,k K O M,k E G F]),
  ([N M Q R,P A B D,P E I M,N E I L,P D G I,N D F O,P G I M,P B E G,N E G I,P F K M,P F J M,N I M R,N G K M,N L M Q],[k A A A,k A A J,k A A L,k A A M,k L G O,k L I I,k L L S,k A J E,k B O L,k B I G,k E L S,k E S I,k E S J,k A A I,k B F L,k E S K,k E E F,k B L A,k G K G,k F G K,k G J A,k I R M,k E Q D,k E O E,k A D Q,k I J M,k K F K,k G O F,k F A D,k E T S,k D E F,k J D F,k I D G]), ([P A B D,N G I L,N E G I,N D F O,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k A S D,k D G L,k D O O,k D T L,k E D M,k E D Q,k L I O,k L L S,k L M M,k L M S,k E M R,k A A F,k A S A,k A J J,k A S R,k G M G,k E O E,k E O K,k K J A,k K J D,k B S L,k D K B,k A J I,k B J Q,k B E A,k B Q Q,k I M S,k L M B,k E S L,k E S Q,k D A D,k B D T,k B E M,k E S K,k L O A,k A L R,k G F O,k G F Q,k L O B,k D L S,k D M D,k I I O,k I J B,k I O L,k I O Q,k E G E,k L O D,k G J O,k G K D,k E G O,k G I R,k E R I,k K L R,k K S S,k E E F]),
  ([N J K M,P M Q R,P I L Q,P F K M,P K R S,P E L M,N A B D,P E G J,P A E G],[k A A A,k A A O,k L M D,k E O A,k K J D,k G K D,k E S Q]), ([P M Q R,P K R S,N E G I,N G I L,P F M O,P F J M,N D F O,P J K O,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k A S D,k D G L,k E D Q,k E D R,k B E L,k L I O,k L L S,k B K T,k A A F,k D B S,k D D A,k D D E,k B Q Q,k B D T,k L M B,k B K S,k A L R,k E I F,k E D L,k I J A,k G F A,k L O F,k G I Q,k G I R,k G I T,k E S E,k E S G,k E F R,k G J G,k G J I,k I M O,k K J O,k K L F,k K L G,k E F I,k E S Q,k E I L,k E F J,k E I M,k G J O,k K L K,k K S T,k E E F])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N G I L,N D F J,N D F O,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k L I O,k L L S,k D G L,k D O O,k E D O,k L M M,k L O E,k B K T,k E M R,k A A F,k G T Q,k E O E,k D D A,k D D D,k D D E,k G L K,k B K S,k B S L,k B E A,k B Q Q,k I O B,k E D L,k D A D,k B E M,k I O A,k L M A,k E S K,k L M B,k E I F,k I I M,k L O G,k E I A,k E I B,k F L B,k K D J,k B T D,k G J A,k G L Q,k I J O,k F J L,k I F Q,k B S T,k F B R,k E S G]), ([N M O R,P B E G,P E G J,P G I L,N J K M],[k A A A,k A A G,k A A O,k E O B,k A A F,k D A I,k E Q T,k E S L,k J O D,k K F L,k F L F,k I B B]),
  ([P F K M,N J K M,P G I L,P E G J,P D E G,P B D F],[k A A G,k A A J,k A A L,k A A F,k A A I,k F I M,k G K B,k I G Q,k E Q S,k K F L]), ([N A B D,P M O Q,P B D F,P E I L,P E G J,N E G I,P G I L,P K R S,N D F J,N F K L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B K T,k A A F,k D D A,k D D F,k A A I,k E O O,k I G T,k I I D,k F L L,k G A S,k G K T,k B E K,k F I Q,k I K Q,k E I O,k E R O,k J S S,k J T F,k J T A,k E R F,k K J Q,k D G O,k E E I,k G L K,k I E K,k J A B,k L I L,k K Q L,k B Q F,k B Q G]),
  ([P D E I,N I L M,N E G I,P A B D,P D G J,P B D F,N D F J,N F K L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B K T,k A A F,k A A I,k E F T,k E O O,k E Q S,k I G T,k I I D,k F G R,k G K T,k E T D,k G Q K,k G R E,k E R O,k J T F,k J T K,k G O D,k J T A,k K J Q,k D L T,k E E D,k I L K]), ([N F K M,N D F J,P E G J,N E G I,P B D F,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B K T,k E A R,k E M O,k B B D,k J O D,k A A F,k D J O,k A A I,k B K S,k A K L,k B F F,k B M O,k E F T,k E Q S,k E R A,k A J J,k B I F,k B M M,k G K T,k K Q D,k A I K,k A J I,k D T S,k E M M,k E R O,k G F E,k L O L,k B B E,k B L E,k L O M,k G I E,k E Q K,k D K D,k J K L,k B F D,k B F B,k E T R,k J A M,k A S G,k J T A,k A M A,k I G Q,k I I B,k I I R,k K G L,k E F E,k J L E,k F G D,k I J D,k G O D,k D M E,k D M I,k G I B,k E R B,k K Q J,k K R E,k K F F,k J D B,k E T S]),
  ([N B D G,N E G L,N K O S,N M O S,P D E G,N D F O,N K M Q,P G I L,N K M R,N D G I],[k A A A,k A A B,k A A L,k A A O,k L G O,k L I O,k D L T,k E M R,k A S R,k B J Q,k D M D,k I O Q,k E F A,k K G E,k K G R,k I M J,k E R E,k E R O,k K I M,k K O L,k E F I]), ([P Q R S,N E I L,P G I L,N G J M,N M O S,P M Q R,P F J M],[k A A G,k G J O,k A A F,k K F S,k K Q R,k E G D]),
  ([N D F J,N E G I,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L I O,k L L S,k L O I,k B K T,k E F M,k A A F,k D J O,k A A I,k L O O,k B K S,k A J J,k I M I,k B D O,k G K B,k L O K,k B I F,k A J I,k D A F,k E Q S,k L A K,k B Q R,k F G A,k F K R,k G I Q,k G I R,k I O T,k G F A,k E S K,k G F G,k B K B,k E S E,k E S G,k A O F,k I I F,k I I I,k G J A,k E S L,k G J I,k A O E,k E Q L,k G J B,k L O Q,k G O D,k D D A,k D D F,k D D R,k I I G,k L O R,k E I O,k E S Q,k I T M,k J A I,k G F I,k I F S,k D G T,k F B Q,k G L R]), ([N E G I,N D F O],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k L I O,k L L S,k L O S,k A A I,k A L A,k E S T,k F I E,k F I I,k F I J,k A A Q,k D D A,k E O K,k K J G,k E O M,k D E B,k F I Q,k E E D,k F I R,k J S T,k L M J,k E R M,k E S Q,k K J D,k E D Q,k L O J,k F L O,k K M T,k I E I,k J O G]),
  ([P D E G,P G I L,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k L O T,k E M O,k A A F,k A A I,k F O K,k I I J,k E Q S,k A O M,k G A S]), ([P D F K,P G I L,P G Q R,P I Q R,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L L S,k L Q A,k B K T,k E J R,k A A F,k A A I,k I O I,k A E J,k D B T,k D K A,k E O O,k J O D,k E S T,k E T D,k E T E,k E Q S,k E J I,k J S S,k J T A,k F G R,k J T K,k K B A,k E R F,k D L T,k G Q K,k K J G,k I I A,k I L K,k K B B,k D S G,k J L O,k G T R,k I K A]),
  ([P M O Q,P G I L,P E G I,N D F K],[k A A A,k A A B,k A A J,k A A L,k E M O,k A A I,k G E L,k G K B,k D K K,k B F F,k A I O,k J E I]), ([P G I L,P G Q R,N D F O,P I Q R],[k A A G,k A A J,k A A M,k L L S,k L O T,k L Q B,k A A F,k A E G,k A S B,k L Q D,k I G O,k E M B,k E Q S,k L A K,k J E R,k J F Q,k B E O,k I M F,k B E M]),
  ([N J K R,N G I Q,P A B D,P F J M,P F K M,P M Q S,P G Q R,P E G Q,N D F O,P J M O,N B D G,P G L M,N G I L,P I L O,P L Q R],[k A A A,k A A G,k A A J,k A A L,k A A O,k J L M,k L L R,k E K A,k K J B,k K J D,k A A F,k A A I,k B F L,k B I R,k D R T,k D A G,k G J L,k G T R,k D A J,k E S L,k E S D,k A K E,k F Q J,k I M S,k I O A,k A K D,k E O A,k E O E,k J L R,k F G J,k K F J,k F G G,k G Q E,k E T S,k G O I,k J D G,k D F D,k I D J]), ([N I L Q,P J K R,P G Q R,N D F O,P E G L,P G L M,P E G Q,P O Q T,N D F M,N D F R,N B D I,N G I L],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k D M M,k D R T,k K F O,k B K T,k E J R,k A M Q,k E O Q,k G T R,k J B D,k I K A,k J A S,k E S L,k B A B,k J F M,k D K J,k G J B,k I O B,k J M B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P J K M,P K M R],[k A A G,k A A L,k A A M,k A A O,k A A F,k G I Q,k G J B,k D A I,k E S L]), ([P K R S,P F I L,P E G L,P G L M,P L Q R,N I J Q,N L M Q,P G Q R,N D F O,P E G Q,P O Q T,P A B D,P F J M,P F K M,P J M O,N B D G,P I L O,P I Q R],[k A A A,k A A B,k A A J,k A A L,k A A M,k L G O,k L L S,k B E O,k L Q E,k B K T,k E A R,k E J R,k E S K,k A E F,k A E G,k B E M,k D L S,k E K G,k B K S,k F K J,k A M J,k J K O,k B G D,k B G B,k E T R,k J B B,k L Q F,k F G D,k G O E,k D M K,k L Q G,k I O S,k B L J,k J T T,k K J M,k J A K,k L Q I,k J F M,k F Q O,k A J Q,k D K E,k G T R,k D K B,k J J F,k L J T]),
  ([N K R S,P F K M,P A B D,P O Q T,N D F O,P D G I,P M Q S,P E G L,P G L M,N G K M],[k A A A,k A A B,k A A J,k A A O,k L L S,k B K T,k E J R,k E M A,k E Q R,k K Q G,k B K S,k B K E,k E O E,k L Q I,k E O A,k J F M,k K E K,k I M S,k E T R,k G T R,k J A T,k D R R]), ([N F I L,P G L M,P G Q R,P E G L,P E G Q,N D F O,P O Q T,P L Q R,N E F L,N B F I],[k A A A,k A A B,k A A J,k A A L,k A Q R,k D R G,k B K T,k E A R,k D K B,k K J D,k A T J,k A J Q,k B A B,k L L K,k D K J,k J F M,k I O B,k L Q I,k J M B]),
  ([P F K M,P G L M,P E G L,P L Q R,N I J Q,N L M Q,P G Q R,N D F O,P E G Q,P O Q T,P A B D,P F J M,P F I L,P J M O,N B D G,P I L O,P I Q R],[k A A A,k A A B,k A A L,k L G O,k L Q E,k L Q J,k B K T,k E S K,k D L S,k B I D,k L Q K,k B J Q,k I O Q,k D M D]), ([P E F K,N D F K,P D E F],[k A I O,k A I Q]),
  ([P G L M,N E F L,P L Q R,N I J Q,P G Q R,N D F O,P E G Q,P A B D,N B D G,P I Q R,P E G L,N E F K,N E F J,P M Q R],[k A A A,k A A G,k A A J,k A A L,k A A M,k L L S,k L Q E,k J F B,k J E R,k G E G,k A A F,k A A I,k B B R,k A A T,k G K B,k F B K,k D A E,k E S D,k L A K,k A G I,k E K J,k L Q L,k L Q M]), ([P J K R,P I M R,P A B D,P B D F,P M O Q,N G L O,N I J R,N D I L,P K R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k E A R,k A A I,k F G D,k K J T,k G O E,k D M L,k D M Q,k K J S,k E M G,k K Q J,k K R E,k K F F,k J D D,k E T S]),
  ([N G L M,P A B D,P L Q R,P B D F,P E G Q,P G Q R,N D F K,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E F M,k A A F,k A E G,k A A I,k B K G,k E K F,k E M B,k E M E,k L Q O,k G K B,k G K T,k K Q D,k J K O,k I J E,k J F D,k E R O,k B G D,k D K B,k B G B,k I I S,k E T R,k J L K,k J A O,k J A R,k L Q R,k K J A,k K J D,k J M D,k A T S,k I J A,k D K L]), ([N D F K,P L Q R,N I J Q,P G Q R,N D F O,P I Q R,P M Q R],[k A A A,k A A B,k A A J,k A A M,k L L S,k L O T,k L Q E,k E J R,k E M S,k A L A,k A E G,k I G L,k I G O,k L Q O,k A E J,k D B T,k D J S,k D K A,k J K O,k L Q S,k B F I,k L Q Q,k E T I,k A I S,k A I R]),
  ([P F J M,N F K S,P J L R,P O Q T,N G I L,N I L Q,P A B D,N F K R,N D K S,N D F O,P G Q R,N E J Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E D Q,k L L S,k J T I,k E I S,k E J R,k A A F,k D K I,k A A I,k E J I,k A A T,k A E F,k E S T,k B A I,k B D A,k E K F,k K B A,k A B G,k I G L,k D K M,k K J A,k D K A,k E S L,k J K O,k K A T,k K B F,k F F G,k J L K,k J L R,k J O B,k A J T,k A K F,k I O A,k E O T,k F G R,k J T K,k G Q K,k G Q L,k G Q M,k D M M,k I L L,k E K J,k K M O,k K R B,k D O A,k J D S]), ([P A B D,N G I L,N D F O,P G Q R,P M Q R,P J Q R,P L Q R,P D F K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L L S,k L O T,k A L L,k A L R,k B K T,k E I S,k E J R,k A A F,k A A I,k A A T,k A F B,k E S T,k E T D,k E T E,k A O R,k E S S,k J O K,k E K F,k E O O,k I G L,k E J I,k J S R,k D K A,k F A L,k K B A,k E Q K,k K J A,k K J D,k K J F,k K J G,k E S L,k D R T,k D T T,k G T R,k K A T,k A I K,k I K R,k J B J,k J L K,k J K K,k L J O,k J L O,k B F D,k F B J,k B E F,k E O M,k F A M,k L R A,k I E B,k J E S,k D Q G]),
  ([N M O Q,P J O R,P D I M,P E G I,N A B D,N G L Q,N J K R,N D K M],[k A A A,k A A G,k A A J,k E K A,k A A F,k D B T,k E M B,k I K M,k I K O,k E K O,k D G Q,k K J E,k G L E,k G M O,k E S E,k I G A,k F B S]), ([N E G L,P E Q R,P I L M,N B K M,N J K S,P E G I,N A B D,P O Q T,N G L Q,N G L O],[k A A A,k A A J,k A A O,k D G Q,k E F F,k D D F,k G L E,k K R B,k I E J,k K K G,k I T R]),
  ([N Q R S,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L L S,k L O T,k E J R,k A A F,k A A I,k E I O,k E M M,k E R O,k E R T,k E S Q,k E S R,k F I D,k L Q E,k G E A,k E K F,k L Q T,k A L L,k L R B,k A O R,k D B T,k D D F,k F O L,k I G L,k I K M,k I M G,k A E T,k A L F,k F I I,k F I J,k J A F,k K J A,k K J D,k K J F,k K J G,k E O M,k K K D,k E S L,k B I R,k B J F,k B J K,k E L D,k F I R,k K K K,k D T O,k D T R,k B J I,k I T T,k K A R,k E L F,k L R D,k F L L,k K M Q,k I E I,k J O I,k L R E,k I K O,k B K I,k E M F,k E M L,k K K G,k I T R,k I E J,k A E O,k G L E,k I T L,k D G R,k K A I,k I L Q,k F J R]), ([N A B D,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k D D L,k L O T,k L R F,k E J R,k E M Q,k A A F,k D B T,k D D A,k D D E,k A A I,k F O G,k I G L,k L Q A,k G K R,k G K T,k A L F,k F I J,k E K J,k E O T,k K O B,k I M Q,k A O L,k I S K,k I K E,k E I L,k E K O,k K K F,k K K I,k E G D,k K Q R])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P D E J,P K S T,P F J M,P G L Q,P E J K,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k I M S,k L L S,k L O T,k L R F,k L R G,k E J R,k E M Q,k A A F,k A A I,k E O E,k A E F,k A A T,k E S T,k G K R,k G K T,k G K G,k A B G,k I G L,k D A D,k E M B,k L A K,k B F L,k D J S,k E S K,k I O A,k J F B,k J J O,k F F I,k K B E]), ([N J K S,P I L Q,N G I L,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L L S,k L O T,k L R F,k L R G,k B L I,k E K B,k E O M,k K K F,k E M Q,k A A F,k A A I,k A E G,k K K O,k E S T,k B I B,k B T R,k D A A,k E M K,k G K R,k G K T,k K M B,k K O B,k I G L,k B T T,k D A B,k D A D,k E M B,k L A K,k E A F,k A E J,k D J S,k B R J,k B R L,k E S K,k G D T,k I M D,k D L S,k D M B,k J J K,k K K J,k J E R,k L R I,k A E K,k G T R,k D M T,k D S E,k D S G,k D S I,k I O T,k I R M,k E O A,k K B I,k E T E,k I J B,k I L G,k L K A]),
  ([N D E J,N L Q R,N G I L,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E K L,k L I O,k L L S,k L R F,k L R G,k B K T,k D T M,k E F M,k E J R,k E M Q,k A A F,k A E K,k D K E,k D K G,k A A I,k L R J,k A J J,k G T Q,k A E F,k A E G,k B I D,k G T R,k E K F,k D M T,k A S M,k A T I,k A T L,k D A K,k G K R,k G K T,k B E G,k A E J,k A G M,k D E T,k I O T,k J B R,k G E K,k D A G,k E S O,k D A D,k E M B,k B E F,k D L S,k D M B,k D S S,k A B J,k B L B,k B R A,k E O A,k D S G,k E S L,k B G O,k E T E,k F A S,k F B A,k B T E,k I L G,k J F B,k J J B,k L J T,k L K A]), ([N L Q R,N G I L,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k E K L,k L L S,k L O T,k L R F,k L R G,k L R K,k B K T,k E A R,k E J R,k E M Q,k A A F,k A A I,k L R J,k A E F,k A E G,k E S T,k B I D,k B K S,k D A K,k G K R,k G K T,k B E G,k F K I,k I G L,k E L L,k D A D,k E M B,k L A K,k B E F,k D J S,k I M T,k E S K,k I O A,k E T E,k B A B,k A R D,k L Q O,k D K J,k E D J,k J F B,k I O B,k B F J,k G K G,k E O E,k I M S,k J F M,k F G A,k G I R,k G J A,k G O E,k E S G,k J J T,k J K A,k D M K,k G J I,k E M K,k D K B,k I O S,k K L F,k E F R,k I M O]),
  ([P L Q R,P B D F,P A B D,P Q R S,N B D G,P E G L],[k A A A,k A A G,k A A J,k A A L,k A A M,k G E I,k A A F,k A A I,k E S T,k D M F,k K Q R,k D B K,k G K T,k G I R,k D A R,k E M B,k L A K,k E O A,k D B A,k I I Q,k G A G,k K B D,k D A J,k E T E,k G K D,k I J D]), ([N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L L S,k L O T,k L R F,k L R G,k E J R,k A A F,k A A I,k A E G,k E S T,k G K T,k I G L,k E Q S,k L A K,k A E J,k D J S,k L R M,k L R L,k J F Q,k J M T,k I M F,k B E O,k B E M]),
  ([P B D F,N L Q R,P E G L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L R O,k A A T,k B K T,k E I S,k E J R,k E M Q,k E M R,k A A F,k A E F,k A E G,k A A I,k B B R,k E S T,k E S Q,k E T K,k E T M,k G S S,k E O S,k B A S,k A B G,k B B A,k A L K,k G K R,k G K T,k F I A,k J R I,k J R K,k D A D,k E M B,k L A K,k E O E,k E S K,k B E M,k G E R,k B D T,k F F E,k E T J,k E T B,k J E R,k I J S,k L Q O,k K D I,k K D J,k A E J,k J F B,k E S G,k E Q D,k D M B,k D M D,k K D Q,k K E A,k E O A,k I Q T,k I R E,k F T S,k K D B,k A R L,k E L T,k D K M,k K D E,k A I T,k E L K,k J I S,k E M J,k K O S,k L A J]), ([P J K M,P G I Q,N B E G,N F O Q,N D F J,P D E F,P F O S],[k A A B,k A A G,k A A L,k A A M,k L R O,k A A F,k G I R,k E S G,k F E L,k F O F,k J I J,k J J A,k D Q Q,k D E B,k G M D]),
  ([N G L Q,N B E G,P F K M,N B D F,N D F J,P D E F,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G O,k L R O,k D L D,k B K Q,k D S S,k E M I,k B K T,k E I S,k E J R,k A A F,k A A I,k E M K,k E M L,k E O S,k B A S,k I A A,k E O O,k F T L,k G K B,k K D G,k G G F,k A G M,k J R O,k E Q S,k A G O,k G F J,k E S K,k B O A,k D S I,k L R R,k E O A,k K F L,k F T I,k I A Q]), ([N J K M,N B G I,P I L M,P J K O,P D E F,P E F O,P F K M,P M Q S,P E G L,P G L M],[k A A A,k A A B,k A A G,k J F M,k D R O,k E O A,k E O D,k A A F,k B A T,k K D Q,k F D J,k F O F,k E S G,k B S T,k F Q L,k G G A,k D S K,k K F L,k G L T,k D E T]),
  ([N D F J,P D E F,P F K M,P E G L,N B D F,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L R O,k A F A,k B K T,k E I S,k E J R,k A A F,k A A I,k B F L,k F M K,k E S Q,k D M T,k B K S,k E O S,k B A S,k I A A,k I A G,k G K B,k F T L,k G K G,k D R R,k A E L,k D A F,k E M B,k E Q S,k J R I,k E O E,k J R E,k E S K,k A S S,k D M B,k E Q Q,k G T S,k L R S,k J I Q,k J J B,k L R T,k F T S,k G A K,k E S G,k F O F,k K D E,k K D S,k E L K]), ([P D F J,P F K M,P M Q S],[k A A A,k A A L,k A A M,k A L A,k F S E,k F T I,k E O A]),
  ([P F K M,N B D F,P E G L,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k E I S,k A A F,k A A I,k B F L,k E S Q,k B A S,k G K B,k G K G,k D A F,k E O E,k E S K,k L S B,k L S A,k D J E,k D J G,k D J I,k G B L,k G B T,k G D O,k E L G]), ([N D E F,P F J M,P K M Q,P Q R S,P M Q S,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k E J R,k A A F,k D J E,k D J G,k A A I,k G B E,k G D L,k G K T,k E Q D,k E M B,k G E M,k J G B]),
  ([N F O S,P F M O,P K R S,P F J M,N I O R,N L Q R,N B E I,P F I L,P I L R,P F I Q,P I L T,P F J Q,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A O,k L G O,k L R O,k B M S,k K B S,k K E M,k E J R,k A A F,k A A I,k E S Q,k D A G,k D A L,k F T L,k G K J,k K D A,k K D L,k E S L,k D A D,k J R D,k L A K,k K B T,k E S K,k E Q I,k G E R,k D Q L,k K D J,k E Q D,k K T A]), ([N D F J,P K M S,P E G L,N L Q R,P K M Q,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G O,k L R O,k A F A,k D L D,k D L E,k D L F,k D L G,k L S D,k B K T,k E F M,k E I S,k E J R,k A A F,k A A I,k E S Q,k A E S,k B B T,k E O S,k G T T,k B A S,k B D A,k B D B,k B D D,k I A A,k I A G,k J O B,k E O O,k D A K,k F T L,k G K T,k B B B,k G I O,k A E L,k J O E,k D A G,k E S O,k J R O,k E M B,k E O T,k E Q S,k J Q T,k D S G,k A S S,k D M B,k E S L,k E S K,k J F B,k J O D,k G F R,k G T S,k B T E,k L S E,k A G M,k D E T,k D S A,k D S B,k D S S,k A B J,k L S F,k J J B,k F B A,k F D J,k F O F,k A F T,k E S G,k B S T,k G A E,k K B D,k F M M,k F M R,k J Q J,k K Q O,k E S J,k G J O,k D Q T,k D S M,k F Q R,k G L T])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P F J M,P K M Q,P Q R S,P D F J,P M R S],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A F,k A A I,k G K T,k E M B,k E Q S,k L A K,k I Q R,k L D Q,k G B B,k K O M,k E O E,k F S G]), ([N J K S,N D K O,P E G L,N F J M,P Q R S,P M Q R,P I L Q],[k A A A,k A A G,k A A J,k A A L,k L G O,k K O A,k E K B,k K K F,k K K O,k A A I,k J O T,k E M K,k G K T,k D S I,k J J O,k E J F,k G T R,k I Q L]),
  ([P M Q R,N E K M,N B D F,P D J K,P A B D,P E G L,N F J M,P Q R S,P I L Q,P K M Q,N J K R],[k A A A,k A A G,k A A J,k A A L,k A A M,k D L E,k K O M,k D T B,k E K A,k K J F,k A A F,k A A I,k F S G,k G K T,k E O E,k E O G,k E M B,k G B B,k J E R,k L S J,k F A E,k F M D,k F S M,k I A G,k D J E,k D J F,k B T L,k J G A,k J G B,k E S G,k E K O,k D E K,k G B R,k F B I,k D R I,k A G G]), ([P K O Q,P E F J,N B D F,N E K M,N M Q R,P I L Q,P Q R S,P M Q S,P D F J,P Q R T],[k A A A,k A A G,k A A J,k A A L,k A A M,k L G O,k A A I,k G B B,k K Q O,k A O R,k F S M,k K K F,k K K J,k K O B,k E M K,k E K T,k I K S,k J G A,k D K Q,k D J E,k J Q E,k I Q G]),
  ([N J K M,N L Q R,P E G L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L R Q,k E J S,k E O A,k E O D,k E M Q,k A A F,k A A I,k E S Q,k L S D,k L S G,k D A K,k G K R,k G K T,k D L J,k D A G,k D A D,k E M B,k E Q S,k A K T,k E S L,k E S K,k J O D,k B T E,k L S I,k B T B,k E K L,k F S K,k J E R,k L D I,k F S J,k L S K,k E O I,k E S J,k L S L,k E O E,k B E A,k F M A,k F S G,k D J E,k K O T,k G B F,k J G A,k F T B,k E K T,k K K R]), ([N L Q R,P A B D,P E G L],[k A A M,k L R Q,k L S M,k L S D,k B D R,k B D Q]),
  ([N M Q R,P L Q R],[k A A G,k A A J,k D A J,k A A F,k A A I,k D A I,k D A O]), ([P Q R S,N B D F,P L Q R,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k E A R,k E J R,k E M R,k A A F,k A A I,k G K A,k K Q R,k G K T,k D L I,k E Q S,k L A K,k F T F,k F S R,k J O D,k A K L,k I A A,k D K S,k D R T,k G I J]),
  ([P E F K,P F K O,P F O R,P D E F],[k A A O,k A R J,k F M L,k F O E,k E S A]), ([N K O Q,P D E F,P F R S,P L Q R,P I L Q,P I L M,N B G I,P M Q S,P E G L,P G L M,P F O R,P F J L,P J L Q],[k A A A,k A A B,k A A G,k A A L,k J Q L,k E O E,k B K T,k E F M,k G F I,k L S S,k B K S,k A S D,k D E T,k J F B,k D R R,k A R O,k G E B,k K J M,k L Q I,k J F M,k L R T,k J I A,k J I E,k K J O,k D S K,k F Q K,k J M G,k G L T,k F D K]),
  ([P I L Q,N B G I,P O Q T,P I L M,P L Q R,P M Q S,P E G L,P G L M,P F J L,P F I L,N I J Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k G B O,k J T D,k J T T,k B L J,k D R Q,k K J D,k G F I,k A A I,k D J F,k A G M,k B I B,k D E T,k D R S,k D S B,k I B S,k G I I,k K E O,k A E I,k D S R,k L S T,k D M B,k G J F,k K Q G,k J G R,k F M Q,k G A D,k F Q O,k J M L,k J G L,k D S K,k K F J,k G L T,k F D L]), ([P K M Q,N I L Q,P I L M,N D F J,P M Q R,P M Q S,P E G L,P G L M,P E G K,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A O,k G E F,k A F A,k D T A,k E J R,k A F L,k I A A,k D M M,k D R T,k I J L,k G B K,k G F G,k J O D,k D J E,k E S L,k B F Q,k F T G,k J T M,k B F O,k I A O,k F O A,k J F Q,k D E B,k D J O,k A J K,k I J S,k F R E,k F E I,k G M F,k G O R,k D F E,k I E A]),
  ([P F O R,N K M R,P I Q R,N B G I,P E G K,P B G J,N D F J,P D E F,P O R S],[k A A L,k L R O,k F O E,k F E K,k J I G,k G M E,k K G R,k D F A]), ([N D F J,P I L M,P L Q R,N B D F,P I Q R,P M Q S,P E G L,P G L M,P O Q T,N I J Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L S Q,k A F A,k D L D,k B K T,k E I S,k E J R,k E M R,k A A F,k B B R,k D M T,k B B T,k B A S,k I A A,k B B A,k L T A,k G G O,k D R T,k A T E,k G B K,k G F G,k J O D,k L T B,k D J E,k E S L,k E O A,k F M K,k G A J,k G A L,k G F S,k E S E,k A S L,k D S K,k G T S,k L T D,k J T R,k K A A,k D O R,k J E I]),
  ([P D K M,N J M R,P G Q R,P J M O,N B E G,P A G I,P E F K,P B E F,P A B D,P O R S,P K M Q,P M Q S,P M Q R],[k A A A,k A A B,k F E S,k J B Q,k E J R,k G Q A,k F A O,k D E E,k G L O,k J L R,k I F I]), ([P J M O,N B D F,P E G L,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L S O,k E F M,k E J R,k A A F,k A A I,k L S Q,k L S R,k G E R,k G J L,k E M M,k E R O,k E R T,k D A F,k E M B,k E Q S,k E S D,k G E S,k E S K,k L T E,k A L A,k A L D,k F E A,k F S E,k F S Q,k F S R,k I Q R,k L S B,k A K T,k A L B,k E O A,k D A I,k E S E,k E S G,k J F B,k J O D,k F A G,k E S L,k A S D,k I A G,k F T A,k I A F,k B L Q,k K J I,k E Q K,k B I S,k D I L,k D R T,k B I R,k G T R,k D R B,k A K B,k F R E,k J G B,k D J E,k A B Q,k F M G,k A Q L,k I A D,k E B K,k L T F,k I K O,k I L A,k D F J,k G L J,k J K K,k D F D,k J E B,k I D R,k F A Q,k A F R])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P G L M,P K S T,P J R S,P G Q R,N E F J,P A B D,P D F J,P B G L,N D K M,P E G L],[k A A J,k I D R,k I K O,k F A M,k D K A,k J D L,k J K K]), ([P E G Q,P K S T,N D K M,P A B D,P B E F,N F M O,P I L O,P D F J,P J R S,P G Q R,N I L R,N E F J],[k J L G,k J K K,k J G O,k J D L,k I D K,k F A M]),
  ([P I L M,N A D F,N I L Q,P A B D,P G Q R,N E F J,P F I L,N L M R,P E G L,P E F K,P D E F,P M O Q,N G L Q,N F K R,N I O Q,N I J O,P B G I,N B D F,N L O Q,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A B Q,k G I G,k B K T,k E J R,k A A I,k F M K,k E O O,k I A A,k I A D,k J S R,k G A S,k J T K,k J O D,k E Q K,k I L A,k I L B,k A S D,k E K J,k G L J,k D G I,k G T M,k L J O,k D F D,k K Q L,k F F I,k L T I,k B K J,k E M L,k K A S,k L T J,k A S F,k D E E,k D F K,k G L I,k I K Q,k D Q G]), ([P B G I,N I L Q,P A B D,P E G L,P E F K,P D E F,N B D F,P M R S,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L S O,k L T G,k B K T,k E I S,k E J R,k E M O,k E M S,k A A F,k A A I,k F M K,k L S R,k B Q Q,k L A K,k B D A,k I A A,k B S O,k E O O,k B D Q,k J O B,k E M M,k B L D,k E O E,k F G R,k G A S,k A L D,k F T A,k F M O,k B E J,k G R B,k A O M,k I K J,k I K K,k I L B,k A K O,k A L B,k B Q S,k K J J,k L J M,k I K L,k E B K,k E B S,k E B T,k E D A,k G Q L,k G Q M,k F M Q,k A Q I,k K M O,k B R R,k A F J,k J T B,k L T K,k E K F,k I B I,k I B M,k J B L,k F A L]),
  ([N F J L,N B F J,N G I Q,P E G L,N E F J,P G I L],[k I B O,k J E G,k D O R]), ([N I L Q,P O R S,P D E F,P E F K,N B D F,P E G L,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L S O,k L T G,k B K T,k E I S,k E J R,k A A F,k A A I,k F M K,k L S R,k B Q Q,k L A K,k B A S,k E O O,k D B I,k E M M,k E R O,k B L D,k F G R,k G A S,k J O E,k D A S,k K O Q,k I K K,k A S S,k D A T,k F M Q,k L T L,k J T A,k J T K,k A G D,k D R T,k D F A,k A G E,k J O D,k A B K,k G Q R,k L T M,k G J J,k I L B,k J T G,k K J Q,k G T S,k D S L,k D S G,k D O R,k I G L,k J G M,k L K K,k D K A,k G Q S,k J L O,k G L T,k I K R]),
  ([P J K R,N F K R],[k A A M,k B E D,k B E E]), ([P E F K,P D E F,P E G L,P A B D,N B D F,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L S O,k L T G,k E J R,k E M S,k A A I,k F M K,k B Q Q,k L A K,k B S O,k J O B,k E O E,k F M O,k L J M,k F M Q,k L T Q,k K J D,k K J G,k L T O,k E R M,k J S T,k D S G,k E L D,k L T L,k K R E]),
  ([N G I L,N A D F,N E G Q,N I L R,N B D J,N F K M,N E F K,N D K M,P F I L,P E G L],[k A A A,k A A B,k A A G,k E D R,k E J R,k A A F,k I A F,k E K F,k D E E,k I L A,k J F D,k G L I,k D Q I]), ([P B G I,N B D J,P A B D,N E G Q,N E F K,P F I L,P E G L,P L R S,N J K R,N E F J,P F J M,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L S O,k L T G,k E K A,k E O K,k B K T,k E M O,k A A F,k D K A,k A A I,k L A K,k I A A,k E O O,k F Q B,k F G R,k G A S,k G K B,k K I B,k G R B,k A O M,k I K O,k I L B,k B K F,k E B S,k E B T,k K M O,k E M G,k K Q L,k F S M,k K K G,k L T S,k I B I,k I B M,k J B L,k F A L]),
  ([N F K R,P F I L,N E F J,N B D F,P F J M,P A B D,N E F K,P E G L,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L R O,k D L L,k J K M,k L S O,k L T G,k E K A,k B K T,k E M O,k A A F,k A A I,k E M L,k L S R,k L A K,k E O O,k E M M,k E R O,k F G R,k F T E,k G A S,k J T K,k J K O,k J T A,k J F B,k J F E,k A O M,k A M K,k D K A,k D S Q,k A S O,k A L B,k G Q M,k I A G,k L T T,k A G M,k D F A,k I I J,k A B K,k D O R,k G Q R,k G T S,k I B O,k I L B]), ([P G I L,N J K R,P I Q R,P E G J,N B E G,N B D F,P F K S,N D K M,N F K M,N B D K,N A D F,N E F K],[k A A A,k A A B,k A A G,k A A L,k A A M,k E O K,k B K T,k E M O,k J O D,k A A F,k A R A,k A O M,k B F F,k B M O,k E O O,k E Q S,k L J A,k J E I,k J F E,k K Q L,k D E B,k E R B,k L I S]),
  ([N J K R,N E F K,P A B D,P E G L,N E F J,P F J M,N B D F,N E F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L S O,k L T G,k E K A,k E O K,k B K T,k E M O,k A A F,k A A I,k K J D,k L S R,k L A K,k E O O,k K J G,k E B K,k E M M,k E R O,k G A S,k G K B,k M A A,k A O M,k D L J,k J F B,k J F E,k B G D,k A M A,k F E D,k B K G,k D J A,k A S O,k A L T,k F A L,k I B K,k M A B,k A E A,k B I O,k E K F,k G M I,k E L D,k I L A,k J F D,k K Q L,k K R E,k D Q G,k F S M,k G L I,k I D M,k K K K,k D E E,k J L K]), ([P D E F,N B D F,P A B D,P E G L,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L T G,k L T R,k B K T,k E J R,k E M O,k A A F,k A A I,k B B R,k B Q Q,k L A K,k A R A,k E O O,k A Q O,k B Q R,k G K B,k M A D,k B L B,k B F F,k D L J,k J F B,k J F E,k L T Q,k E Q B,k D J A,k A S O,k D K E,k K Q D,k F E D,k F Q O,k F S K,k D Q Q,k G M I,k G T S,k G M D,k A E A,k D E B,k J E I]),
  ([N B D F,P F J M,P A B D,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L R O,k L S O,k L T G,k M A E,k B K T,k E I S,k E J R,k E M O,k A A F,k A A I,k L S R,k L A K,k D J E,k D J F,k D J G,k D J K,k B D A,k E O O,k E M M,k F G R,k G A S,k G E L,k G B I,k G D R,k G B Q,k B A J,k J G A,k J G E,k E Q K,k A M K,k J E O,k B J E,k D S D,k D L D,k A L B,k E K F,k G T R,k L L I,k G Q M,k J G D,k K J D,k K J G,k I A G,k D R G,k E L D,k G Q Q,k I D Q,k K Q L,k D E M,k F A M,k J M J,k J D K]), ([N D K M,P G Q R,P A B D,P B D F,P F G Q,P E G Q,N G I L,P L Q R,P D G I,P F J M,P D G M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L R O,k L S Q,k A O B,k E I S,k E J R,k A A F,k A E G,k A A I,k E T L,k E T M,k B A S,k B D A,k I L D,k E K F,k I K K,k E J O,k J T O,k B B J,k B D E,k J K K,k E Q K,k E T G,k B F D,k A M F,k B F B,k K D T,k E T R,k D A G,k E S L,k K B R,k K D K,k B K D,k J L R,k K J I,k E M A,k D R T,k K D F,k G T R,k J L M,k F Q J,k E O A,k K A B,k I I T,k A L S,k E T B,k J S E,k A O T,k I Q L,k E O T,k F G R,k J B F,k G Q K,k A M I])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N G I L,P F J M,P A B D,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L R O,k A S D,k L S O,k M A F,k E I S,k E J R,k E M R,k A A F,k A A I,k L S Q,k A E F,k A E G,k A F G,k E S T,k E T L,k E T M,k B A S,k B D A,k E K F,k I G L,k E J O,k K A A,k B B J,k B D E,k A E J,k D K A,k F A O,k J T S,k E T G,k D L S,k L R M,k J B O,k D M J,k A M F,k E J Q,k E M M,k K D T,k J B M,k D A G,k A Q K,k E S L,k M A G,k K D K,k F A I,k G A S,k J B Q,k J L R,k I B J,k L A K,k E O A,k A R F,k F T O,k B A E,k D K J,k K J I,k F D O,k D I L,k E K M,k G M B,k K Q B,k F Q J,k K D F,k J L M]), ([N M O Q,P G I L,P E G L,P B D F,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k L R O,k A A T,k L R Q,k E M R,k A A F,k A E F,k E T L,k E Q S,k A B G,k K A A,k J O D,k E T A,k F F G,k I I B,k J E I,k D J O]),
  ([P F J M,P A B D,P E G L],[k A A J,k A A L,k L R O,k M A F,k M A I,k A A I,k E T L,k M A J,k F G R,k K A D,k G Q K,k A M K]), ([P B D F,P G I L,N F J M,P E G J,P A B D],[k A A G,k A A J,k A A M,k L R O,k J M T,k A A F,k A A I,k E S T,k E T L,k E Q S,k A L E,k K A D,k A M K]),
  ([P G I L,P M O Q,P A B D,N F J M,P E G J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M A L,k B K T,k E M O,k J M T,k A A F,k A A I,k D L E,k E O O,k E R A,k G A S,k G E L,k G K T,k K Q D,k A O M,k B A J,k E M M,k F S K,k I I K,k J E O,k B L G,k K J G,k K M Q,k D K R,k D J E,k E Q K,k E D B,k J O G,k J S B,k F D E,k F M D,k F M J,k D S G,k E E D,k E L D,k E O M,k J S M,k I B F,k I B M,k I I J,k K R E,k E R F,k F A M,k D F J,k K M R,k J D O,k J D T,k J S G,k J K Q,k I K D]), ([P E G Q,N E F Q,N B D F,P E F J,P K S T,N J M O,P O Q T,N G I L,P A B D,P D E F,P J R S,N D K M,N I L Q,N L M R,P G Q R],[k A A A,k A A M,k A A O,k A Q K,k F M D,k E S L,k J S G,k K K K,k I K L,k J R S,k J K Q,k I K J,k L J F,k E B K]),
  ([P F G Q,P D E G,N B D F,P E G I,N J M O,N G O Q,N D K M,P I L M,N D K S,P M R S,N I L R,P G Q R,N F J M],[k J R Q,k J S B,k I L A,k J D T,k G T M,k I L Q,k D Q D]), ([P B D K,P D E F,N A K M,N J M O,N B D F,N G O Q,N D K M,P G Q R,P E G L,P K S T,P O Q T,N G I L,P A B D,P J R S,N I L Q,N L M R,P F Q R,P K R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k A S D,k F A M,k M A E,k E K I,k F A L,k E I S,k E J R,k E S L,k D I I,k E D B,k J B G,k F L T,k F G E,k F D E,k M A O,k E B G,k D F J,k J B I,k E M L,k K K G,k M A Q,k B B I,k D K R,k D O I,k D L B,k I L R,k I L A,k G Q M,k E B K,k I A E]),
  ([P D E F,N B D F,P K S T,N J M O,P O Q T,N G I L,P A B D,P J R S,N D K M,N I L Q,P G Q R,N L M R,N A K M,N G O Q,P E G L,P F Q R,P K R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k M A E,k M A R,k E J R,k E S L,k D I I,k E D B,k F L T,k F G E,k I A S,k K K K,k D O I,k J R S,k J S G,k I D Q,k I K L,k D R G,k D O M,k L J F]), ([P F G Q,P M R S,P D E J,P E F G,N J M O,N F J M,P G Q R,N F O Q],[k J S B,k B B Q,k F R A,k J G S]),
  ([N D E I,P D E J,N A K M,P B F I,P E F G,N J M O,N F G Q,N G O Q],[k A A G,k A A J,k G T L,k D E M,k D R E,k G L F,k J G S,k G R A]), ([N B D F,P M O Q,P E G L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L S O,k M A F,k B K T,k E I S,k E J R,k A A F,k A A I,k D L E,k B A S,k E O O,k F G R,k G A S,k G E L,k G K T,k J O A,k E J Q,k E M M,k A S S,k M A M,k E K F,k L L I,k B L G,k E O K,k K J A,k K J D,k K J G,k K M Q,k E Q K,k E S L,k B I S,k D R T,k D I I,k J O G,k B J K,k G T R,k E L D,k K Q L,k F G E,k M A S,k K K K,k D J E,k D J F,k D J M,k F F D,k J G D,k J L J,k B D F,k D R G,k B D K,k M A T,k M B A,k A K A,k I K Q,k A J T,k D Q G,k J L F,k G Q L,k G Q O,k K K G,k D M M,k A B F,k K R B,k D E M,k E G A,k I A G,k I L T,k G Q M]),
  ([P M O Q,P A B D,P E G L],[k A A J,k A A M,k L R O,k M A K,k M B B,k A A I,k E S T,k E T L,k A L E,k K A D,k A M K]), ([N K R S,P E F J,P K M S,P O Q T],[k A A A,k A A B,k A A G,k A A M,k A A O,k B T E,k E M S,k A A F,k K Q G,k E S L,k E O E,k D A G,k G D A,k B S M]),
  ([P E F G,P A B D,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L S O,k M A K,k M B D,k E J R,k E M O,k E M S,k A A F,k L S Q,k B D O,k B D R,k F K G,k F L T,k J E E,k B S O,k E M B,k E Q S,k E S D,k B F F,k E O A,k E O D,k A E F,k D J M,k L D F,k G B K,k M B E,k D L I,k F S K,k A K T,k K J A,k K J D,k E S L,k B I S,k D R T,k B I R,k G T R,k A K B,k F R E,k J G A,k J G B,k E K O,k D R B,k G T L,k I A G,k A F O,k F A D,k F A E,k F A K,k E O E,k K K I,k K K K,k A O S,k K Q R,k I Q K,k E J Q,k J L J]), ([P B D K,P G Q R,P E G L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L S O,k M A K,k M B D,k M B F,k E M S,k A A F,k F A I,k B D O,k B D R,k E J F,k D J E,k B S O,k D A F,k E J J,k E M B,k E Q S,k E S D,k E O D,k F A K,k D A E,k I K L,k I K O,k J E R,k J F B,k J M T,k A Q I,k A G S,k D K A,k F D E,k F M A,k F M B,k F M D,k L D F,k M B E,k E K J,k E O E,k K J A,k K J D,k E O M,k E S T,k F M Q,k K J B,k A O S,k E S L,k D R T,k F A M,k D K R,k J T B,k E S O,k K K K,k K M T,k J L K,k J S I,k I Q I,k J K R,k J D Q,k I D A,k I D B,k D Q G,k D F D,k I J T,k G L G])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N A D K,N E J M,N G L Q,P G L M,P B G I,P A B E,P E J K,P D J K],[k A A A,k A A B,k G Q B,k A D G,k E J R,k I D T,k G M S,k D F D]), ([P G Q R,P A B D,P E G L],[k A A A,k A A G,k A A J,k A A M,k A A O,k L S O,k M A K,k M B D,k M B F,k M B G,k A A F,k L S Q,k B D O,k B D R,k D J E,k E M B,k E Q S,k E S D,k E O A,k E O D,k J E R,k J F B,k J F M,k J M T,k A I L,k F D E,k F M B,k F M D,k I A S,k I G R,k M B E,k K J A,k K J D,k D D T,k D O G,k D O I,k F M Q,k E S L,k D R T,k J S B,k J T B,k K K K,k F R A,k J R S,k M B I,k F E R,k I D Q,k I D R,k A F S,k D F D,k D Q G,k G L G,k I K Q]),
  ([P A B D,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L S O,k M A K,k M B D,k M B F,k M B J,k E M Q,k A A F,k A A I,k E J F,k D J E,k B K M,k E M M,k E M B,k E Q S,k B K O,k G K R,k K Q R,k J E R,k J M T,k F M D,k F M E,k B I Q,k E K J,k K K O,k K O E,k K K E,k E L E,k K R A]), ([P J K M,P Q R S,P B G I,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k L R O,k M B K,k B K T,k A A F,k A A I,k F S E,k G I R,k D B T,k D D J,k E S G,k K Q R,k I G S,k A F G,k F J I,k E O S,k F K F,k K D G,k I T E,k E M K]),
  ([P Q R S,P B G I,P E G L,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k L R O,k M B K,k M B L,k E J R,k A A I,k A A Q,k D B S,k D B T,k D D B,k B L B,k E O A,k E O D,k J F M,k F L T,k F O T,k I K O,k D D T,k E S K,k A O R,k G A T,k B T B,k F K A,k G B B,k E Q D,k E S J,k F Q M,k I A S,k E O E,k E O I,k J E R,k F Q L,k F S T,k K D J,k K O T,k D D J,k F J I]), ([N D F J,P L Q R,P E G L,P I L M,P D F M,P M R S,P B G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k M B K,k E J R,k E M R,k D B T,k D D J,k I G L,k F J B,k A S D,k J T L,k J O D,k I I B,k F I M]),
  ([P B G I,P G L M,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k A T F,k M B K,k M B M,k E J R,k E M R,k A A F,k A A I,k D B T,k D D D,k E S Q,k E S R,k F O T,k F Q A,k I I F,k I J S,k I K O,k F R B,k E S K,k E S L,k G A S,k A T B,k F Q D,k E Q S,k F O S,k M B O,k B K D,k F S E,k L S B,k E M A,k E O A,k J O D,k F S K,k F J T,k K J D,k A F O,k D I L,k G L M]), ([N G I L,N B G I,N A B D,P D G L],[k D E T,k I B R,k A B B]),
  ([P G L M,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L R O,k M B K,k M B Q,k E M R,k A A F,k A A I,k D B T,k D D E,k F O T,k I J S,k I K O,k A J O,k E S K,k G A S,k M B R,k E Q S,k L A K,k F R Q,k J M T,k J O D,k D D G,k B E O,k F I M,k F J A,k B E M,k I I B,k J R B,k F I S,k E R E,k E S G,k K D M,k F J I]), ([P G I L,P M O Q,P D F K,P K R S,P E G J,N A B D,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k E M O,k A A F,k D B T,k A A I,k F T E,k F L L,k G A S,k B F F,k J O D,k A O M,k E F T,k I I J,k I I K,k D D G,k F I Q,k L O L,k L T Q,k I E I,k K J G,k K M Q,k E E D,k J O G]),
  ([P B D F,P I R S,N J M S,P D E Q,P E Q R,N B K M,P D F J,N B D I],[k I E I,k A E O,k K A I,k I T L]), ([P E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M B K,k M B S,k B K T,k E J R,k E M O,k A A F,k A A I,k D B S,k D B T,k D D B,k D D F,k B K G,k D J A,k E I Q,k E M B,k E M E,k E O O,k F L T,k I I F,k F L L,k G A S,k G K B,k G K T,k K Q D,k I K R,k B F F,k E I O,k E M M,k E S Q,k A S O,k I I B,k M B T,k A E A,k A S D,k B I O,k E K F,k G L M,k I G L,k F J M,k K J A,k K J D,k K J G,k K M Q,k B K J,k K G S,k E L D,k B I T,k E M L,k K Q L,k E L F,k F J O,k K K D,k K K G,k E M F,k I T R,k I E J,k G L E,k D G R,k I L Q,k F J R,k M D A,k D D I,k I L A,k E B K,k J R Q,k G L D,k D G G]),
  ([N J M O,N F J M,P D E F,P D F J,N G I L,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M D B,k L A K,k E J R,k J O G,k A A F,k A A I,k L L I,k F L T,k E F E,k G A S,k G K T,k K J G,k I K T,k E S Q,k B J L,k E B E,k K J D,k B I R]), ([P M O Q,P J M O,P D F J,N G I L],[k A A J,k L L I,k A A I,k K M Q]),
  ([N I L Q,P G L Q,N G I L],[k B I R,k B I S]), ([N J K S,P O R T,P A E F,P J M O,P B D J,N F J M,P D E L,P Q R S,P K M Q,N G I M,P I M O,P I L Q,P M Q S],[k A A A,k A A G,k A A M,k L G O,k K K F,k K K I,k K K J,k A A F,k E I L,k E K T,k E S G,k K O A,k K O M,k E D D,k I S A,k G O T,k I G E,k F D B])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P O S T,N G I M,N I J O,P M Q S,P D F J,P Q R S,N K S T],[k A A A,k A A L,k A A M,k B T L,k F S E,k B T M,k E O G,k E O A,k B E A,k K O M,k F T B,k E K T,k K K R]), ([N D K M,N J K R,P D F J,P D E F,N F J M,P D E L,N G I L,N A B F,P D F I,P D F G],[k A A A,k A A G,k A A J,k A A M,k A A O,k L G O,k M D B,k M D D,k E F O,k E J A,k E K A,k I K S,k A A F,k A A I,k A L A,k B D R,k M D E,k B A S,k F L T,k F R M,k E F E,k E K F,k A K T,k E O A,k E O D,k D A F,k E K O,k I K T,k I L A,k E S K,k K J E,k D E K,k D G F,k E B E,k D E O,k E S F,k I A G,k M D F,k K J D,k E S Q,k M D G,k F F F,k F J O,k F K O,k A Q L,k M D I,k E S G,k B S T,k F K Q,k F J L,k E B O,k E L J,k K J F,k K Q O,k E S J]),
  ([N J K R,N F J M,P D F G,N G I L,N A B F,N A B D,P D F J,P D F I],[k A A A,k A A G,k A A J,k A A M,k A A O,k L G O,k M D B,k D E R,k E F O,k E K A,k A A F,k A A Q,k D B S,k D D E,k A A I,k B D R,k A S A,k A G L,k E K F,k D E D,k M D D,k M D J,k E O B,k A G K,k K J A,k K M Q,k A O G,k E S L,k D A F,k F K B,k E S K,k A F M,k G O M,k G L L,k I A F,k I A G,k D I J,k D G T,k D G L,k D E L,k K J D,k G Q I,k F S A,k E S Q,k E F K,k G A Q]), ([N F J M,P D F G,P D F J,N G I L,N A B F,N A B D,P D F I],[k A A A,k A A B,k A A G,k A A M,k A A O,k D E R,k M D K,k E M S,k A A F,k B B R,k B D R,k F K S,k L L I,k E O D,k E Q R,k E S D,k B T E,k F R O,k K Q G,k E S L,k E K E,k D A G,k F S B,k B S M]),
  ([P J K R,P F J M,P D F J,N G I L],[k A A G,k A A L,k A A M,k A A O,k L L I,k A A F,k F S E,k L A K,k B Q S,k F S Q,k F T A,k D A I,k E S L]), ([N A B D,N G I L,P D F J,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M D B,k A B A,k D D G,k D D I,k D D K,k E J R,k A A F,k D B S,k F S E,k M D L,k A K T,k E F E,k E K F,k F L T,k E O A,k M D M,k K J A,k E S L,k L S I,k E R O,k E S Q,k E S R,k F R R,k K J D,k B I R,k E D Q,k D G Q,k E B E,k G O A,k I K T,k A D G,k F E R]),
  ([P F J M,N J K R,N G I L,P A B D,P D F J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k M D B,k A L D,k E K A,k A A F,k A A I,k F S E,k A L B,k E K F,k B L B,k E O A,k K J A,k E S L,k L S I,k E S Q,k K J D,k E D Q,k M D F,k D Q B,k I A F,k F A G,k G Q M,k E O T,k F G R]), ([P M O Q,N F I L,N G I L,N B D F,P D F J,P G Q R,P F Q R,P O Q T,P D G L,P B D J,N J K R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k M D B,k M D E,k M D O,k A E R,k A A F,k F G S,k K Q L,k A L A,k D J S,k M D Q,k E F E,k G Q M,k F K T,k A K T,k G R D,k I L S,k A F O,k A B T,k E F F,k F A M,k K R B,k J D R,k K K G,k J L B,k J R Q,k D F G,k D K R,k M D D]),
  ([N Q R S,N J K R,N G I L,P D F J,N B D F],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k M D B,k M D O,k E K A,k A A F,k A A I,k A L A,k F S E,k E J Q,k E M M,k E S B,k E S Q,k E S R,k A S A,k D J S,k M D Q,k E F E,k E K F,k K J G,k A K T,k E O A,k K J D,k K J A,k D Q G,k E A K,k E D Q,k M D F,k E S L,k E T T,k D G Q,k D Q B,k D M F,k G O A,k F B D,k G T M,k I A F,k A D G,k A F O,k F A D,k F A E,k G O S,k F E R,k F A K,k E O E,k K K K,k I K M,k I L A,k A O S,k F D A,k D R G,k I Q J,k E L D,k M D R,k E J F,k E K O,k F A G,k I G F,k I G I,k J L J,k J R S,k D E A,k D K R,k F K G,k I K I,k E B E]), ([P B D J,N E K M,N B D F,P Q R S,P D E I,P A B D,P M R S,P D J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L R O,k M D B,k F A B,k F A D,k F A E,k F A F,k E J R,k E M Q,k A A F,k A A I,k D J S,k B L B,k E O E,k K K O,k G K R,k G K T,k K O B,k F I A,k D A D,k E O T,k G S T,k E S K,k F A G,k A L I,k I S I,k I S J,k K K J,k J Q D,k E F L,k E G K,k B J O,k E E F,k B J M,k I K E,k D Q E,k E K O,k E K T,k G T M,k K K I,k I Q B,k E S G,k K Q R,k E B O,k K M G,k K R T,k F L T,k I Q A,k E B J,k K A F]),
  ([P M Q R,P A B E,N E F G,N F J M,P D F G,P Q R S,N J K S,P K M Q],[k A A G,k A A M,k M D B,k K O A,k G A T,k A A F,k E D D,k E F E,k F A R,k I K T,k D O G]), ([N G I Q,N J K S,P D F G,P D E J,N E F G,N F J M,P Q R S,N J K M,N B D J],[k A A A,k A A B,k A A G,k A A J,k L G O,k M D B,k A I A,k E J S,k E O A,k K K O,k E M Q,k A A F,k A A I,k D S I,k E E F,k G K R,k I A F,k D A D,k D E D,k E S K,k M E A,k K K J,k E J G,k E K T,k F Q T,k I K M,k J F L,k I D S,k F E S,k G Q B]),
  ([N J K S,P D F G,N G I L,P D E F,P Q R S,N F K M,P A B D,N F J M,N I O Q,P D E J,N J K M,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L G O,k E J S,k E O M,k E M Q,k A A F,k A A I,k F L T,k F R M,k I G M,k D A A,k E K F,k G K R,k M E B,k F S L,k D A D,k B J L,k J O T,k K J A,k E S K,k I Q M,k K O A,k E S L,k K K J,k G B B,k E S J,k K K K,k B J G,k E O E,k B R F,k F M A,k E Q G,k J E Q,k L B G]), ([N M Q R,N E F J,N F J M,P D F J,P D F G,P Q R S,N K S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L G O,k L S Q,k E D B,k E O M,k E I S,k E J R,k A A F,k A A I,k B D O,k B A S,k F R M,k D A K,k G K O,k K A J,k F R T,k D A G,k D A F,k E S L,k E S J,k E S K,k K Q O,k B T B,k E L J,k F S J,k B E A,k F S G,k E L K,k K O T,k F T B,k M D I,k K K S,k J E Q,k L B G]),
  ([P D F G,P D E F,P D F J,N J K R,P Q R S,N G I L,P A B D,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k A I I,k M D Q,k E F O,k E K A,k E M Q,k A K I,k A A F,k A A I,k F S E,k B D O,k F R M,k G K R,k G K T,k K J G,k D A D,k M E D,k E S K,k F M D,k F S M,k A Q L,k E D D,k M E E,k G A Q,k K J F,k I K G,k E B O,k E K O,k M D I,k F S D,k E S G]), ([N G I M,N A D F,N I M Q,P D E I,N D K O,P F I M,N B D J,N M O Q],[k A A A,k A A B,k M D B,k E D T,k E K O,k E J R,k I Q K,k I Q O,k I A F,k D Q K,k D E D,k G L I])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P J K S,N I M Q,N D F G,N G I L,N B D J,P Q R S,P M Q R,N F J M,P D F J,P D E F],[k A A A,k A A B,k A A J,k A A L,k A A M,k M D B,k A E T,k E F M,k A A I,k B D R,k F D T,k F M D,k A S A,k D J S,k A E M,k G K T,k E O A,k A Q L,k E D D,k D K B,k D L S,k K O M,k E B O,k G A Q,k F S G,k E O E,k G B B,k M E G,k I K E,k I Q S,k D O O,k E G E,k G L B,k I D G,k D E F]), ([P M Q R,P F G L,N F J M,N B D J,P Q R S,N D F G,N G I L,P D F J,P D E F,N J K R],[k A A A,k A A G,k M D B,k E K A,k K J F,k M E I,k K K O,k K O A,k J O T,k J Q A,k E E F,k D Q B,k I A F]),
  ([P E F J,P I L Q,N E K M,N B D F,N M Q R,P Q R S,P D F J,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A M,k L G O,k E M Q,k A A F,k A A I,k F M A,k G K R,k E O E,k D A D,k E S J,k E S K,k L S L]), ([P G I M,P Q R T,P M R S,N F J M,P A B D,P D F J,P K Q R,N M Q R,N I O Q,N G I L,N E F J],[k A A A,k A A G,k A A M,k M D B,k L S Q,k J E Q,k G F Q,k A S A,k E F I,k D O O,k E D R,k E E D,k B O L,k L B G,k E E F,k K O T,k L B A,k F S G,k E O E]),
  ([P D E F,N J K R,P D F J,N B D F,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k M D B,k M D O,k M D S,k E F O,k E K A,k E M Q,k A A F,k A A I,k A L A,k F S E,k A S A,k D J S,k M D Q,k E K F,k G K R,k K J G,k A I M,k A K T,k E O B,k E O D,k D K B,k K J A,k D A D,k E S L,k E S K,k F R F,k B T B,k M D T,k F S J,k M E F,k E O I,k D K Q,k M E J,k D A J,k E S J,k E G D,k M E K,k M E L,k E K T,k K K J,k F D T,k F S M,k J E A,k K Q O,k E O E,k F S G,k K O T,k F A Q,k M D I,k F O I,k I F G,k D O O,k D E F,k G L B]), ([N M Q R,P Q R S,P D F J,N G I M,N I J O,P E F J,N B D F,N E K M,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k M D B,k E K T,k M E K,k E J R,k E M Q,k A A F,k A A I,k A R A,k F S E,k D J S,k G K R,k A Q T,k E O D,k A G T,k D A D,k I G K,k E S J,k E S K,k B T B,k K K J,k L S L,k F Q M,k F Q Q,k E O E,k E O I,k M D I,k F Q L,k K O T]),
  ([N J K R,N G I L,N B D F,P D F J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k M D B,k M D O,k M D S,k M E M,k E F O,k E K A,k A A F,k A A I,k A L A,k B B R,k F S E,k A S A,k D J E,k D J F,k D J G,k D J I,k D J J,k E K F,k G K T,k A K T,k A K M,k E O A,k E O B,k A T I,k D K B,k G B F,k A Q A,k A Q T,k A Q G,k K J A,k D K E,k A J R,k E S L,k F R F,k J G A,k M D T,k E K O,k I A F,k I A G,k D Q B,k A G F,k M D F,k K J D,k M E O,k D R M,k K J F,k K O M,k J J I,k F Q L,k I Q K,k E O E,k G B B]), ([N G I L,N B D F,P D F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k M E Q,k E M S,k A A F,k F S E,k F S K,k L L I,k E O D,k E S D,k B T E,k K Q G,k E S L,k E O E,k D A G,k F S F,k B S M]),
  ([N K O Q,P G I L,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k E O E,k E M R,k A A F,k A A I,k A L A,k F S E,k F S F,k B S L,k E O A,k K O I,k D A D,k E Q S,k E S K,k J O D,k F T I]), ([N B E G,P F K S,P G I L,N B D F,N J K R,N F K M,N B D K,N A D F,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E J A,k B K T,k J O D,k A A F,k A A I,k B A S,k E O O,k E Q S,k J O E,k G A S,k G K T,k D O S,k E R O,k M A B]),
  ([P F K S,P K S T,N J M R,P M R S,N F K M,N A D F,P G I L,N B D F,N J K R,N F J L,P D F K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M D B,k A M D,k B L G,k E M O,k B B D,k J O D,k A A F,k A A I,k A S B,k D J S,k J E L,k A M B,k B L O,k A Q G,k E F E,k E F T,k E Q S,k A I B,k E E A,k A R B,k B B O,k G A S,k G K T,k F M R,k A O M,k I K S,k E R O,k D D G,k F A M,k I B L,k M E T,k G L B,k I D L,k D E G,k L I K]), ([N B D F,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k M D B,k M E R,k B K T,k E M O,k A A F,k A A I,k A L A,k D J S,k A S B,k B B D,k J E L,k M E S,k E F E,k E O O,k A I B,k F T K,k B I J,k B F L,k J O L,k J O D,k E F T,k E Q S,k E R A,k F G R,k G A S,k G K T,k K Q D,k A O M,k I K S,k I L B,k E R O,k E S Q,k F S K,k D D G,k G F I,k K J G,k K M Q,k E R E,k E E D,k J O F,k J O G,k K M O,k A L D,k G R B,k I K K,k E R B,k A L B,k E B T,k K Q L,k K R E,k G Q M,k F T A,k M F A,k B G D,k K A O,k J T A,k A T G,k D Q B,k A S G,k G L B,k D E G,k I B G,k I B L,k J B L,k F A L]),
  ([P G I L,P D F J],[k A A A,k A A G,k A A J,k A A L,k A A M,k M D B,k M F B,k A A F,k A A I,k A L A,k A S B,k F I I,k F I M,k K J G,k J O D,k E E D,k E Q S,k F L L,k K M Q,k I E I,k J O G]), ([P M O Q,N F J M,N E F G,N A B D,P I L M,N J K S,N J K R,N F K R,P O Q S],[k A A A,k A A G,k A A J,k A A L,k A A O,k M D B,k K M S,k K J A,k K K L,k J M T,k A A Q,k D B S,k A A I,k F L M,k E A D,k J O G,k E S L,k D E D,k G K T,k M D D,k E E D,k E L D,k K K K,k E I O,k E S Q,k I E L,k K G J,k D T O,k L R E,k J O I]),
  ([N Q R S,P O S T,P K O S,P B J K,P I M O,P E G I,N A B D,N I O R,N G I O,N I M R],[k A A A,k A A B,k A A J,k A A O,k M D B,k F L K,k B J D,k E J R,k D D F,k A A I,k E I O,k E S Q,k E O E,k I T T,k K G J,k D G Q,k G L E,k G M O,k I G D,k A B M,k F D A]), ([P E G I,N I O R,N G I L,P B D J,P K O Q,P K O S,P B J K,N A B D,N J K S,N I M R,N I M Q,N M O Q,N D K O],[k A A A,k A A G,k A A J,k A A L,k A A M,k L G O,k M D B,k L A K,k E K B,k A A F,k D B T,k D D E,k A A I,k A O R,k I G L,k I Q J,k I K M,k M D O,k E K O,k E K T,k F I K,k K K I,k E S G,k K M G,k M F F,k F L R,k K O A,k K Q R,k I G E,k E F I,k I S A,k K I E,k E I L])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N E G I,P D F J],[k A A A,k A A M,k A A O,k M F B,k M F D,k F I I,k F I J,k E D Q,k K J D,k E S Q,k K K O,k L B F,k E E F]), ([P Q R S,N J K S,N G I L,P B D J,P K O Q,P K O S,P B J K,N A B D,N I M R,N I M Q,P E G I,N D K O,P O Q S],[k A A A,k A A J,k A A L,k D B J,k A A I,k K K M,k G K T,k M F G]),
  ([P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L R O,k M D B,k M F B,k M F D,k M F I,k E J R,k A A F,k A A I,k A L A,k F S E,k D J S,k A E F,k A E T,k E S T,k F I F,k F I G,k F I I,k F I J,k I A R,k I B D,k E K F,k F J E,k E O A,k F K G,k D D F,k E O E,k E O F,k E O K,k K I Q,k K J A,k E J M,k F K D,k F I Q,k E S K,k E S L,k A O R,k K K J,k K K K,k I K M,k M F J,k E K T,k E I O,k E S Q,k I T T,k K G J,k D G Q,k G L E,k G M O,k A B M,k F B T,k F D A,k I E I,k I G D,k M F E,k E K O]), ([N J K S,P J K R],[k A A A,k A A O,k B R K,k E O M,k K O D,k D A A]),
  ([P K O Q,P E L M,P D E L,P F K R,P B D F,P K M Q,P O Q T],[k A A O,k L R O,k K Q G,k F J F,k F I Q,k B F R,k I J A,k B F Q]), ([P K R S,P E L M,N A B D,P J K R,N J K M,P A E G],[k A A A,k A A B,k A A G,k L M D,k E I T,k E E K,k B A S,k G G D]),
  ([N M O Q,N A B D,P I L O,P D E I,N E K M,P A E G,P J K R,N J K M],[k A A A,k A A B,k A A G,k A A J,k A A O,k M F K,k L T Q,k E I T,k E J S,k E O A,k E O D,k B K T,k B Q L,k A A F,k D B T,k D D E,k D D J,k B A S,k B K S,k E I F,k E S D,k I G L,k M F O,k M F M,k E D L,k B T E,k E O E,k L M A,k E S L,k E E K,k D A G,k G F T,k B S M]), ([N A B D,P I L O,P D E I,N E K M,P A E G,P J K R,N J K M],[k A A A,k A A J,k A A L,k L G O,k L R O,k M F K,k L T Q,k M F Q,k E O A,k A A I,k D D J,k B S R,k G A S,k F J E,k D D S,k E J M,k F K D,k K O Q,k A L M,k F I Q]),
  ([P K R S,P B E G,P A B D,P J K R],[k A A A,k A A B,k A A G,k A A M,k L R O,k M F K,k E I S,k K D F,k B A S,k E T M,k G G D,k G T S,k E E K]), ([N G I L,P M Q R,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L R O,k M D B,k M F K,k B K T,k E J R,k E M S,k A A F,k A A I,k A S A,k D J S,k B I D,k B K S,k D K B,k I G L,k A T O,k D G L,k D O O,k E D L,k E D O,k E D Q,k D K J,k G F A,k K J D,k B L A,k K J M,k M F L,k L Q I,k B R A,k E O A,k F R E,k M F R,k M F S,k B T E,k E Q R,k K Q D,k E S L,k F K M,k J T Q,k E Q B,k D A G,k E T L,k B S M,k A E L,k D L E,k G T S,k D M B,k G J L,k E E K,k E S D,k F T T,k K Q G,k E O E]),
  ([N K R S,P G I L],[k A A A,k A A B,k A A G,k A A L,k A A O,k M D B,k B K T,k A A F,k E Q R,k K Q D,k B K S,k E F E,k E R A,k B I F,k B I J,k G F G,k G F A,k E S L,k B M D,k G F Q]), ([P A B D,P J K R,P L Q R,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L R O,k M D B,k M F K,k L T Q,k M G A,k E I S,k E M R,k B B D,k G F I,k A A F,k A A I,k B B R,k A S B,k D J S,k K D F,k M F S,k B A S,k B B A,k E T M,k A E I,k A G A,k D E B,k D O R,k D Q B,k G G D,k G G O,k D Q G,k G I D,k D M A,k D Q A,k E R O,k A J G,k F O S,k F Q O,k K G R,k D Q Q,k L Q I,k G M D,k J F O,k F E D,k E Q S,k D L J,k G K B]),
  ([P J K R,P G I L,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L R O,k M D B,k M F K,k M G A,k M G B,k E I S,k A A F,k A S B,k D J S,k K D F,k D D J,k B A S,k F J I,k G G D,k E S G,k E E K,k G I R,k L O O,k L O K]), ([P J K M,P E Q R,P G I L,P I Q R,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L R O,k M D B,k M F K,k M G D,k E I S,k E M R,k B B D,k A A F,k B D R,k F G A,k F K R,k G I Q,k G I R,k A S B,k B A S,k B D Q,k E S E,k E S G,k G F S,k E A M,k E E K,k K G K,k K G L,k E R F,k D G O,k G L Q,k G M G,k F B K,k F E B,k F E K,k F E L,k K A A,k K B Q,k I I E,k D L T,k G O D,k I B Q,k D D F,k I T Q]),
  ([P E G J,P B D F,P G I L,N J K M],[k A A J,k M D B,k M F K,k A S B,k D J S,k L O O,k L O K]), ([N F K M,P B D F,P L Q R,P D E I,N E G J,P G I L],[k A A A,k A A B,k A A G,k M F K,k M G A,k B K T,k E I S,k E M O,k J O D,k A A F,k B A S,k B F F,k E F T,k E O O,k I G T,k I I D,k J O E,k F I Q,k E E M,k J T G])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N A B D,P M Q R,P L Q R,N J K M],[k A A A,k A A J,k A A O,k L R O,k M F K,k M F T,k E O A,k D D A,k A A I,k D D J,k M G D,k F J E,k M G F,k M G G,k B F Q,k K A B,k B F R,k F J G,k E O E,k E R S,k B R B]), ([P B D F,P L Q R,P G I L,P I Q R,P M Q S,P A B D,N J K M],[k A A A,k A A G,k A A J,k L R O,k M D B,k L S Q,k M G F,k E O A,k E T L,k A S B,k J T R,k K A B,k A S I,k M G G,k A S G,k D K D]),
  ([N F K M,N E G J,P A B D,P I Q R,P L Q R,N B D F,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M D B,k M F K,k D L J,k M G A,k B K T,k E F M,k E I S,k E J R,k J O D,k A A F,k A A I,k D L D,k D L E,k G T T,k B A S,k I G M,k B M O,k E O O,k E Q S,k B B J,k A E M,k J O E,k G A S,k G J L,k A S Q,k D M B,k D O S,k E E L,k E E M,k E E Q,k G J K,k J T G,k E R B,k F E D,k J D M,k K Q L,k K R E,k G L B,k F A M,k G A F,k D E G,k I D L,k L I K]), ([N E G J,N B D F,P K M Q,P M Q R,P A B D,P I Q R,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L R O,k M D B,k M F K,k M F T,k D T A,k E F M,k E I S,k E M R,k A A F,k A A I,k B B R,k G I T,k A S B,k G F I,k M G K,k G T T,k B A S,k B B A,k B L B,k F T G,k G K B,k K A B,k D Q G,k G G O,k G G R,k E O T,k E Q S,k A T D,k J F I,k J F J,k D K J,k G G G,k I A O,k F R E,k E S E,k D E B,k F E K,k G M F,k G O R,k D F E,k I E A]),
  ([N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A O,k L G O,k L R O,k M D B,k M F K,k E J R,k A A F,k E I O,k E R O,k E S Q,k E S R,k D J S,k I G M,k E F E,k M F T,k I G L,k A G T,k B B D,k G F I,k M G A,k M G D,k M G E,k G I A,k E R E,k E O A,k M G I,k E S K,k M G J,k M G L,k G T S,k D O R,k D Q B,k J T A,k J T R,k K G L,k K A O,k F M Q,k A M M,k I G Q,k A L T,k F E D,k F T G,k F A L,k M E T]), ([P E G J,P G I L,N B D F],[k A A A,k A A G,k A A J,k A A L,k L G O,k L R O,k M D B,k M F K,k M G M,k B B D,k A A F,k A A I,k A S B,k D J S,k J E L,k D L E,k G T S,k F T L,k G K T,k A I B,k L S R,k A E I,k D O Q,k D O R,k D Q B,k J R F,k E Q S,k J Q O,k E R D,k E R E,k K A O,k K B O,k L G I,k L R R,k E O E,k K F L,k F O M]),
  ([P G I L,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L R O,k M D B,k M F K,k M G M,k M G O,k E F M,k E I S,k B B D,k A A F,k A A I,k E E K,k G T T,k B A S,k E F E,k F T L,k G K T,k G F S,k J R F,k J R L,k E Q S,k B L B,k E O A,k D Q G,k E S K,k J O D,k J F I,k G K D,k G G J,k E Q D]), ([N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L R O,k M D B,k M F K,k M G M,k M G Q,k B K T,k E A R,k E F M,k E I S,k E J R,k A A F,k A A I,k D J S,k A L G,k D L D,k D L E,k D L G,k A S A,k B I D,k B K S,k G T T,k I A A,k I G M,k D B K,k F T L,k G K T,k I G L,k A O D,k G A R,k B B S,k B D A,k L S R,k B D D,k D K B,k D E F,k D Q G,k D Q I,k D Q J,k D R R,k A E M,k D B J,k L A K,k D O O,k G A I,k J Q R,k J R E,k D M B,k G L B,k G T S,k D Q M,k E Q Q,k E E K,k E E T,k F Q I,k B T O,k F T S,k B K A,k L S F,k E O D,k F B E,k F E L,k E S G,k B S T,k F E F,k G A E,k G A A,k D L Q,k E E R,k E O E,k B F R,k L G R,k B F M]),
  ([P F K M,P G J K,N E I L,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L R O,k M G M,k M G R,k E I S,k A A F,k A A I,k B F L,k B A S,k G K B,k G K G,k G F S,k D A F,k E O E,k E O A,k E O D,k E S K,k G G A,k K D Q,k B S T,k F J I,k E S G]), ([N K O S,N E G J,P B E G,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L R O,k M F K,k M G M,k M G R,k E O F,k E A R,k E E K,k E F M,k E I S,k E J R,k E M Q,k A A F,k D K B,k A A I,k B Q Q,k M G S,k A R O,k B A S,k F I D,k A J Q,k G K R,k F Q E,k G F S,k D A D,k E O A,k E O D,k E S K,k K O M,k B S T,k E Q D,k E S G,k F Q T,k F J I,k A S T,k K B M,k L G Q,k E O M]),
  ([N E G J,N E I L,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k L R O,k M F K,k M G M,k M G R,k M G T,k E E K,k E F M,k E I S,k E J R,k A A F,k A A I,k A L G,k M G S,k A R O,k B A S,k F I D,k E F T,k G K T,k G A R,k G G A,k J O D,k L A K,k E E T,k E O E,k D G L,k B K A,k F I A,k G K G,k G T I,k J O O,k L G R,k E E R]), ([P G J K,P E G J,P A E G,P I L R],[k A A A,k A A G,k A A J,k A A L,k A A O,k L R O,k M D B,k M F K,k M G M,k M G R,k F F L,k F F M,k F F O,k F F Q,k A A F,k A A I,k D J S,k G M G,k B L B,k M G F,k E O E,k E O M,k K K G,k G K T,k I G Q,k E K F,k F I A,k E I M,k E I F,k E O T,k F E E,k K J A,k G S S,k L F K,k E S L,k D D E,k K B F,k I I M]),
  ([P J M Q,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k L R O,k M F K,k M G M,k M G R,k E M Q,k A A F,k A A I,k F I A,k G B B,k G K R,k G K T,k G S S,k A L M,k D A D,k E I F,k D D E,k E S K,k I I M,k G J O,k K B E,k E S J,k F I R,k K Q O]), ([N J K O,N G I L],[k A A A,k A A J,k A A L,k L G O,k L R O,k M D B,k M F K,k M G M,k M G R,k E J T,k E O E,k A A I,k B Q R,k A S A,k D J S,k A L G,k B S Q,k M I D,k F I A,k F L R,k G K T,k B L B,k I G L,k A O I,k G S S,k L A K,k E Q D,k D G L,k D O O,k E D R,k D D E,k M F T,k M I A,k E F I,k G L K,k M I B,k I G E,k D G D,k I S A,k E I K,k E I L,k K Q M,k K I I,k F E O]),
  ([N F K M,P M Q R,P J K O,P F J M],[k A A A,k A A G,k A A J,k A A L,k A A M,k L R O,k M G M,k M G R,k B D Q,k A A F,k A A I,k B E A,k E O A,k G K T,k B D T,k K O M,k E I F,k F I O,k K D D,k I J A,k E T M,k D D E]), ([N J M Q,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G O,k L R O,k M D B,k M F K,k M G M,k M G R,k M I E,k B K T,k E J R,k A A F,k E R Q,k A S A,k D J S,k A L K,k E A E,k A E G,k A F G,k B Q Q,k B K S,k D B A,k I G L,k A F E,k B E M,k G E R,k D G L,k D O O,k E D L,k E D Q,k E D R,k E Q D,k M I A,k G F A,k M F T,k M I F,k F F M,k E F I,k G K D,k E L G,k F K R,k G I R,k G J B,k G L Q,k E S G,k F B R,k K D B,k K L A,k K L B,k E I L,k E F J,k E I M,k L A D])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P F J M,P J K O,P A E G,N E I L,P B E G,P J M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k L R O,k M D B,k M F K,k M G M,k M G R,k M I A,k M I D,k B K T,k E J R,k E M R,k A A F,k A A I,k D J S,k G J O,k G M G,k B K S,k B S L,k G K T,k I G L,k D A D,k E I F,k E D L,k E S K,k G F A,k K D J,k E Q L,k E T M,k F E L,k B T D,k G J A,k D D E,k G L K,k E S G,k I J O,k B S T,k F J L]), ([N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k L R O,k M D B,k M F K,k M G M,k M G R,k M I E,k M I G,k B K T,k E J R,k E M Q,k A A F,k A A I,k A S A,k D J S,k B K S,k G K R,k G K T,k D K B,k I G L,k D A D,k E I F,k D G L,k D O O,k E D L,k E S K,k M I A,k M I I,k D B A,k F F M,k B D O,k B D R,k I I L,k I I M,k E L G,k E L I,k E G E,k D D E,k E T M,k K B K,k K D D,k B S T,k K O M,k E S G,k E G F,k E S J,k B O S,k L A Q,k B O Q,k K M L,k K B L,k E E F]),
  ([N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G O,k L R O,k M D B,k M G M,k M G R,k M I J,k L S Q,k B K T,k E I S,k E J R,k A A F,k A A I,k D J S,k B B D,k B K S,k B A S,k E F E,k D A O,k F J E,k G K T,k B I F,k E Q T,k J R F,k J R L,k L A K,k G F A,k J O D,k E G D,k E S K,k G E R,k E Q L,k E Q D,k G J A,k G G J,k L O K,k J F I]), ([],[k A A A,k A A G,k A A J,k A A L,k A A M,k L G O,k L R O,k M D B,k M G M,k M G R,k M I J,k M I K,k A A F,k A A I,k B B D,k F J E,k G K T,k J R F,k E Q S,k E R E,k J O D,k G K D,k E O A,k G I R,k E S G,k K Q R,k F J I,k E F I,k K B O])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [N K M O,N F J M] := by by_contra hne; exact p8 ⟨(by cases hv : fn 8 10 11 <;> first | rfl | exact absurd ⟨N K M O, by simp, hv⟩ hne), (by cases hv : fn 4 7 10 <;> first | rfl | exact absurd ⟨N F J M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [N K M O] := ⟨N K M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 10 11 <;> first | rfl | exact absurd hv p9⟩
  have he10 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 7 8 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p11⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1.main
