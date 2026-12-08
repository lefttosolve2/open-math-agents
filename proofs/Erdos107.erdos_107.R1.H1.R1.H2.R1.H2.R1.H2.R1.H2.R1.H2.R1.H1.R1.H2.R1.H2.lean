import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1996 original clauses, 337
learned clauses, 12430 unit-propagation hints, max 106 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [P D J K], [N B D F]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m3F A B D F, .m3T A B D I, .m1F A B D J, .m2F A B E F, .m2F A B E J, .m2T A B F I, .m2F A D E G,
  .m2F A D E J, .m3F A D F I, .m2F A D F J, .m3T A D F J, .m1T A D G J, .m1F A D J M, .m3F A D J M, .m3T A E F G,
  .m1T A E F I, .m3T A E G L, .m3T A E I L, .m3F A F J K, .m3F A F J M, .m3F A F J Q, .m3F A F M Q, .m3F A J K M,
  .m3F A M O Q, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m3T B D E I, .m1T B D E J, .m3T B D E J
]
private def sp1 : List (OrigSpec) := [
  .m3T B D E L, .m1F B D F I, .m3F B D F I, .m1F B D F M, .m2F B D F M, .m3F B D F M, .m1F B D G I, .m2T B D G I,
  .m3T B D G J, .m2F B D J M, .m3F B D J M, .m1F B D K M, .m2F B D K M, .m3F B D K M, .m2F B E G I, .m3F B E G I,
  .m3T B F I M, .m3F B F J M, .m1F B J K M, .m3F B J K M, .m3F B J M Q, .m3F B J M R, .m3T B K M O, .m3F B M O Q,
  .m2F D E F J, .m2F D E F K, .m2F D E F M, .m2F D E F Q, .m3F D E F Q, .m1F D E G I, .m2F D E G I, .m3F D E G I
]
private def sp2 : List (OrigSpec) := [
  .m1F D E G K, .m2F D E I M, .m2F D E J K, .m1F D E J M, .m2F D E J M, .m3F D E J M, .m2F D E J O, .m2F D E J Q,
  .m1T D E K L, .m1F D E K M, .m3F D E K M, .m1F D E K O, .m1F D E K Q, .m2F D E M O, .m2F D F G I, .m2T D F G L,
  .m3T D F G L, .m1T D F G M, .m3T D F G M, .m2T D F G O, .m3T D F G O, .m1F D F I J, .m2T D F I L, .m1T D F J K,
  .m2F D F J K, .m3F D F J K, .m1T D F J M, .m2F D F J M, .m2T D F J M, .m3F D F J M, .m3T D F J M, .m1T D F J O
]
private def sp3 : List (OrigSpec) := [
  .m1T D F J Q, .m1F D F K M, .m3F D F L M, .m1F D F M Q, .m3F D F M Q, .m3F D F Q R, .m2T D G I K, .m3T D G I K,
  .m3T D G I L, .m2F D G J K, .m3F D G J K, .m3T D G J M, .m1F D G K M, .m1F D I J M, .m2F D I J M, .m1T D I K L,
  .m3T D I K L, .m2F D I K M, .m3F D I K M, .m2F D I K O, .m3F D I K O, .m2F D I L M, .m2T D J K L, .m3T D J K L,
  .m3T D J K M, .m3T D J K O, .m3T D J K Q, .m1F D J M Q, .m2F D J M Q, .m3F D J M Q, .m3F D J Q R, .m3F D M O Q
]
private def sp4 : List (OrigSpec) := [
  .m3F D M Q R, .m2F E F G I, .m1T E F G K, .m2T E F G L, .m1T E F G O, .m2T E F I L, .m1T E F J M, .m3F E F J M,
  .m3F E F J S, .m2T E F K L, .m2T E F M O, .m2T E F M Q, .m2T E F M R, .m1T E F O S, .m2T E F Q R, .m1F E G I J,
  .m1T E G I K, .m2F E G I K, .m3T E G I K, .m1F E G I L, .m2T E G I L, .m3T E G I L, .m2T E G I O, .m2T E G K L,
  .m3T E G K L, .m3T E G K R, .m3T E G L M, .m2F E G L O, .m2T E G L O, .m3T E G L O, .m3T E G L R, .m2T E G M O
]
private def sp5 : List (OrigSpec) := [
  .m1F E I J M, .m3F E I J T, .m1T E I L O, .m2F E I L T, .m2T E J K L, .m3T E J K O, .m2T E J M O, .m2T E J M Q,
  .m2T E J M R, .m2T E J Q R, .m2T E K M O, .m3T E K M O, .m2T E L M O, .m3T E L M O, .m3T E L O R, .m3T E L O T,
  .m3F E M O Q, .m3T E O Q R, .m3T E O R S, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m3F F G I K, .m1F F G I L,
  .m3F F G I L, .m1F F G J K, .m3F F G J L, .m1F F G J M, .m2F F G J M, .m1F F G J O, .m1F F G J Q, .m1F F G K Q
]
private def sp6 : List (OrigSpec) := [
  .m1F F G L Q, .m2F F G M Q, .m1F F I J K, .m2T F I J K, .m1F F I J O, .m3F F I J Q, .m2F F I K M, .m3F F I K M,
  .m3F F I K Q, .m3T F I L O, .m2F F I M Q, .m3F F I M Q, .m1F F I O R, .m2T F J K L, .m1F F J K M, .m3F F J K M,
  .m1F F J K O, .m3F F J K O, .m1F F J K Q, .m2F F J K Q, .m3F F J K Q, .m3T F J K S, .m3F F J K T, .m3F F J L M,
  .m1F F J M O, .m2T F J M O, .m3F F J M O, .m1T F J M Q, .m2F F J M Q, .m2T F J M Q, .m3F F J M Q, .m3T F J M Q
]
private def sp7 : List (OrigSpec) := [
  .m2T F J M R, .m3T F J M R, .m1T F J M S, .m2F F J M S, .m3F F J M S, .m2F F J M T, .m3F F J M T, .m1F F J O Q,
  .m1T F J Q R, .m1T F J Q S, .m3F F J R S, .m3F F K L O, .m2T F K M O, .m3T F K M O, .m2T F K M Q, .m3T F K M Q,
  .m3F F K O Q, .m2F F L M Q, .m3F F M O Q, .m3F F M O R, .m2F F M Q R, .m3F F M Q R, .m3T F M Q R, .m2F F M Q S,
  .m2F F M R S, .m3F F M R S, .m1F G I J K, .m2T G I J K, .m3T G I J K, .m2F G I J M, .m1F G I J O, .m1F G I J Q
]
private def sp8 : List (OrigSpec) := [
  .m3F G I J R, .m2F G I J T, .m3F G I J T, .m1T G I K L, .m2T G I K L, .m3F G I K L, .m3T G I K L, .m1F G I K M,
  .m2F G I K M, .m3F G I K M, .m2T G I K O, .m3T G I K O, .m3T G I K Q, .m1F G I L O, .m2T G I L O, .m2T G I L R,
  .m1T G I M O, .m2T G I M O, .m3T G I M R, .m3F G I M T, .m2T G I O R, .m2T G J K L, .m3T G J K L, .m1F G J K M,
  .m2F G J K M, .m3F G J K M, .m1F G J K O, .m3F G J K O, .m3F G J K Q, .m1F G J L M, .m3F G J L M, .m2T G J L O
]
private def sp9 : List (OrigSpec) := [
  .m2T G J M O, .m2T G J M Q, .m2F G K L M, .m1T G K L O, .m2F G K L O, .m3T G K M O, .m3T G K M Q, .m3T G K O Q,
  .m1T G K O R, .m3T G K O R, .m2T G L M O, .m2F G L O Q, .m3T G L O R, .m2F G L O S, .m3F G L O S, .m3F G M O R,
  .m2T G M Q R, .m1T G O Q R, .m3T G O Q R, .m2T I J K L, .m3T I J K L, .m2T I J K M, .m3T I J K M, .m1T I J K O,
  .m2T I J K O, .m3T I J K O, .m1T I J K Q, .m1T I J K R, .m1T I J K S, .m3T I J L M, .m1T I J L T, .m1T I J M O
]
private def sp10 : List (OrigSpec) := [
  .m2T I J M O, .m3F I J M O, .m2T I J M Q, .m3T I J M Q, .m2T I J M R, .m1T I J M S, .m2F I J M T, .m3F I J M T,
  .m2T I J O Q, .m2T I J O R, .m3T I J O R, .m2T I J O S, .m2F I J O T, .m3F I J O T, .m2T I J Q S, .m3T I J Q T,
  .m2F I K L M, .m1T I K L O, .m2F I K L O, .m2F I K L Q, .m1T I K L R, .m1F I K M O, .m3F I K M O, .m2F I K M Q,
  .m2T I K M Q, .m3F I K M Q, .m3F I K M R, .m1F I K O Q, .m3F I K O Q, .m3T I K O Q, .m1F I K O R, .m3T I K O R
]
private def sp11 : List (OrigSpec) := [
  .m2T I K Q R, .m3F I K Q R, .m2T I K Q S, .m3T I K Q S, .m2T I K R S, .m2T I L M O, .m1F I L O Q, .m2F I L O Q,
  .m1F I L O R, .m3T I L O R, .m3F I L O S, .m3T I L O T, .m1F I L Q R, .m2F I L Q S, .m2F I M O Q, .m3F I M O Q,
  .m2T I M Q R, .m2F I M Q T, .m3T I M Q T, .m3T I O Q R, .m3T I O Q T, .m3T I Q R T, .m1T J K L M, .m3T J K L O,
  .m3T J K L Q, .m1F J K M O, .m1F J K M Q, .m1T J K M Q, .m2F J K M Q, .m2T J K M Q, .m1F J K M R, .m2F J K M R
]
private def sp12 : List (OrigSpec) := [
  .m2F J K M S, .m3F J K M S, .m2F J K M T, .m2F J K O Q, .m3F J K O Q, .m1F J K O R, .m3F J K O R, .m2F J K Q R,
  .m3F J K Q R, .m2T J L M O, .m2F J L O Q, .m1F J M O Q, .m2F J M O Q, .m3F J M O Q, .m2F J M O R, .m3F J M O R,
  .m1T J M O T, .m1F J M Q R, .m1T J M Q R, .m2F J M Q R, .m3F J M Q R, .m3T J M Q R, .m2F J M Q S, .m3F J M Q S,
  .m2F J M Q T, .m3F J M Q T, .m3T J M Q T, .m1F J M R S, .m1F J O Q S, .m3F J Q R S, .m2F J Q S T, .m3F J Q S T
]
private def sp13 : List (OrigSpec) := [
  .m2F K L O Q, .m2F K L O R, .m2F K L O S, .m2F K L Q R, .m2F K M O Q, .m2T K M O Q, .m3F K M O Q, .m2T K M O R,
  .m3T K M O R, .m1F K M O S, .m2T K M O S, .m2T K M Q R, .m3T K M Q R, .m1T K M Q S, .m2T K M Q S, .m2T K M R S,
  .m2T K O Q R, .m3T K O Q R, .m3T K O Q S, .m1T L M O Q, .m2T L M O Q, .m1T L M O R, .m3T L M O R, .m2T L M Q R,
  .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m1T L O Q S, .m3T L O Q S, .m1T L O R S, .m3T L O R S, .m1F M O Q R
]
private def sp14 : List (OrigSpec) := [
  .m2T M O Q R, .m3T M O Q R, .m2F M O Q S, .m2F M O R S, .m3F M O R S, .m2F M O R T, .m2F M O S T, .m2F M Q R S,
  .m2T M Q R S, .m3F M Q R S, .m3T M Q R S, .m3F M Q R T, .m2F M Q S T, .m3F M Q S T, .m3F M R S T, .m1T O Q R S,
  .m2T O Q R S, .m3T O Q R T, .m2T O Q S T, .m2T O R S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T,
  .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O, .k5 A B D G I, .k5 A B D G L
]
private def sp15 : List (OrigSpec) := [
  .k5 A B D G O, .k5 A B D I K, .k5 A B D I L, .k5 A B D I M, .k5 A B D J K, .k5 A B D K L, .k5 A B E G L, .k5 A B E I L,
  .k5 A B F G L, .k5 A B G L R, .k5 A B J K L, .k5 A D E G L, .k5 A D E I L, .k5 A D F G L, .k5 A D F J O, .k5 A D F K L,
  .k5 A D F M O, .k5 A D G L R, .k5 A D I K L, .k5 A D I L O, .k5 A D I L R, .k5 A D J K L, .k5 A E F K L, .k5 A E F M O,
  .k5 A E G I L, .k5 A E G K L, .k5 A E G K R, .k5 A E G L O, .k5 A E I K L, .k5 A E L O R, .k5 A F J K L, .k5 A I J K L
]
private def sp16 : List (OrigSpec) := [
  .k5 A J M Q R, .k5 B D E F K, .k5 B D E F O, .k5 B D E G I, .k5 B D E G K, .k5 B D E G L, .k5 B D E G O, .k5 B D E I K,
  .k5 B D E I L, .k5 B D E I O, .k5 B D E J M, .k5 B D E J Q, .k5 B D E K L, .k5 B D E L O, .k5 B D E M O, .k5 B D E M Q,
  .k5 B D E M R, .k5 B D E Q R, .k5 B D G I L, .k5 B D G I O, .k5 B D G K L, .k5 B D G K O, .k5 B D G L O, .k5 B D G L R,
  .k5 B D G O R, .k5 B D I K L, .k5 B D I L O, .k5 B D I M O, .k5 B D I O R, .k5 B D J K L, .k5 B D J M Q, .k5 B D J M R
]
private def sp17 : List (OrigSpec) := [
  .k5 B D L O R, .k5 B D L O S, .k5 B E I K L, .k5 B F G L O, .k5 B F I K L, .k5 B F I L O, .k5 B F I L R, .k5 B F I M O,
  .k5 B F I O R, .k5 B F I Q R, .k5 B F J K L, .k5 B F M O R, .k5 B F M Q R, .k5 B G I K L, .k5 B G I K O, .k5 B G I L O,
  .k5 B G I L R, .k5 B G I O R, .k5 B G L R S, .k5 B I J K L, .k5 B J K O R, .k5 B K M Q R, .k5 B K O Q R, .k5 B L O S T,
  .k5 D E F M R, .k5 D F G K L, .k5 D F G K O, .k5 D F G K R, .k5 D F G L O, .k5 D F G L R, .k5 D F G M O, .k5 D F G M Q
]
private def sp18 : List (OrigSpec) := [
  .k5 D F G Q R, .k5 D F I J K, .k5 D F I K L, .k5 D F I L O, .k5 D F J K L, .k5 D F J K O, .k5 D F J M O, .k5 D F J M Q,
  .k5 D F J M R, .k5 D F J O R, .k5 D F J O S, .k5 D F K M Q, .k5 D F K O R, .k5 D F K O S, .k5 D F K Q R, .k5 D F L Q R,
  .k5 D F M O R, .k5 D F M Q R, .k5 D F O R S, .k5 D G I J K, .k5 D G I K L, .k5 D G I L O, .k5 D G I O R, .k5 D G I Q R,
  .k5 D G J K L, .k5 D G J M O, .k5 D G J M R, .k5 D G K M O, .k5 D G K O R, .k5 D G K Q R, .k5 D G K R S, .k5 D G L O R
]
private def sp19 : List (OrigSpec) := [
  .k5 D G L O S, .k5 D G L Q R, .k5 D I J K L, .k5 D I J M O, .k5 D I K O R, .k5 D I K Q R, .k5 D I L O R, .k5 D I L O T,
  .k5 D I M Q R, .k5 D J K M O, .k5 D J K M Q, .k5 D J K M R, .k5 D J K O R, .k5 D J K O S, .k5 D J K Q R, .k5 D J K Q S,
  .k5 D J K R S, .k5 D J M O R, .k5 D J M O T, .k5 D J M Q R, .k5 D J O R S, .k5 D J O S T, .k5 D K M Q R, .k5 D K M Q S,
  .k5 D K O Q R, .k5 D K Q S T, .k5 D L O Q R, .k5 D M O Q R, .k5 E F I K L, .k5 E F J K L, .k5 E F J M O, .k5 E F K M O
]
private def sp20 : List (OrigSpec) := [
  .k5 E F L M O, .k5 E F L O R, .k5 E F L O S, .k5 E F L Q R, .k5 E G I J K, .k5 E G I K L, .k5 E G I K O, .k5 E G I L O,
  .k5 E G I L R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I O R, .k5 E G I O S, .k5 E G I O T, .k5 E G I Q R, .k5 E G I Q S,
  .k5 E G I R S, .k5 E G J K L, .k5 E G K M O, .k5 E G K M R, .k5 E G K O R, .k5 E G K O S, .k5 E G K Q R, .k5 E G K Q S,
  .k5 E G K R S, .k5 E G L M O, .k5 E G L O R, .k5 E G L O S, .k5 E G L O T, .k5 E G L Q R, .k5 E G L Q S, .k5 E G L R S
]
private def sp21 : List (OrigSpec) := [
  .k5 E G M Q R, .k5 E G O Q R, .k5 E G R S T, .k5 E I J K L, .k5 E I J K O, .k5 E I K M R, .k5 E I K O R, .k5 E I K O S,
  .k5 E I K Q R, .k5 E I K Q S, .k5 E I K R S, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I L Q R, .k5 E I L Q S,
  .k5 E I L R S, .k5 E I O Q R, .k5 E I O R T, .k5 E J M Q R, .k5 E K M O R, .k5 E K M Q R, .k5 E K O Q R, .k5 E K Q R S,
  .k5 E L O Q R, .k5 E L O R S, .k5 E L O R T, .k5 E L O S T, .k5 E L Q R S, .k5 E L Q S T, .k5 E L R S T, .k5 E O Q R S
]
private def sp22 : List (OrigSpec) := [
  .k5 E O Q R T, .k5 E O Q S T, .k5 E O R S T, .k5 F I J K L, .k5 F I J K O, .k5 F I J M O, .k5 F I J Q R, .k5 F I K Q R,
  .k5 F I L O R, .k5 F I L O S, .k5 F J K L Q, .k5 F J M O R, .k5 F J M O S, .k5 F J M Q R, .k5 F J O Q R, .k5 F J Q R S,
  .k5 F J Q R T, .k5 F J R S T, .k5 F K M O R, .k5 F K M Q R, .k5 F K M R S, .k5 F K O Q R, .k5 F M Q S T, .k5 F M R S T,
  .k5 F O Q R S, .k5 G I J K L, .k5 G I J K O, .k5 G I J M R, .k5 G I J Q R, .k5 G I K M S, .k5 G I K O R, .k5 G I K O S
]
private def sp23 : List (OrigSpec) := [
  .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S,
  .k5 G I L Q T, .k5 G I L R S, .k5 G I M O R, .k5 G I M O S, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M Q T, .k5 G I M R S,
  .k5 G I O Q R, .k5 G I O R S, .k5 G I Q R S, .k5 G J M O R, .k5 G J M Q R, .k5 G K L O S, .k5 G K M O R, .k5 G K M O S,
  .k5 G K M Q R, .k5 G K M Q S, .k5 G K M Q T, .k5 G K M R S, .k5 G K O Q R, .k5 G K O R S, .k5 G K O R T, .k5 G K O S T
]
private def sp24 : List (OrigSpec) := [
  .k5 G K Q R S, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O R, .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T,
  .k5 G L R S T, .k5 G M Q S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q,
  .k5 I J K L R, .k5 I J K L S, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K O R, .k5 I J K Q R, .k5 I J L M O,
  .k5 I J L O S, .k5 I J M O R, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M Q T, .k5 I J M R S, .k5 I J O Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 I J O S T, .k5 I J Q R S, .k5 I J Q S T, .k5 I J R S T, .k5 I K M Q S, .k5 I K M Q T, .k5 I K O Q R, .k5 I K O R S,
  .k5 I K O S T, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T, .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T,
  .k5 I L Q R S, .k5 I L R S T, .k5 I M O R S, .k5 I O Q R S, .k5 I O Q R T, .k5 I O R S T, .k5 J K M Q R, .k5 J K M Q S,
  .k5 J M O Q R, .k5 J M Q R S, .k5 J M Q R T, .k5 J M R S T, .k5 J O Q R S, .k5 J O Q R T, .k5 K M O Q R, .k5 K M O R S
]
private def sp26 : List (OrigSpec) := [
  .k5 K M Q R S, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T,
  .k5 L M O Q R, .k5 L M O R S, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T,
  .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O Q R S, .k5 M O R S T, .k5 O Q R S T, .k6 A B D F G I, .k6 A B D F I J,
  .k6 A B D F J K, .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J Q, .k6 A B D F J R, .k6 A B D F J S, .k6 A B D F J T, .k6 A B D F K M
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D F M O, .k6 A B D F M Q, .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F Q R, .k6 A B D F Q S, .k6 A B D F Q T,
  .k6 A B D F R S, .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G I J, .k6 A B D G J M, .k6 A B D G J Q, .k6 A B D G J T, .k6 A B D I J M,
  .k6 A B D I J Q, .k6 A B D I J T, .k6 A B D I M Q, .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T,
  .k6 A B D J O Q, .k6 A B D J Q R, .k6 A B D J Q S, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M Q S
]
private def sp28 : List (OrigSpec) := [
  .k6 A B F G I J, .k6 A B F I K M, .k6 A B F J M S, .k6 A B F J S T, .k6 A B F M Q R, .k6 A B F M Q S, .k6 A B F M Q T, .k6 A B F M R S,
  .k6 A B F M R T, .k6 A B F M S T, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B J K Q R, .k6 A B J M O Q, .k6 A B J M Q R, .k6 A B J M Q S,
  .k6 A B J M R S, .k6 A B J M S T, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B J R S T, .k6 A B M Q R S, .k6 A B M R S T, .k6 A B Q R S T,
  .k6 A D F I K M, .k6 A D F I M Q, .k6 A D F J R T, .k6 A D F J S T, .k6 A D F M Q R, .k6 A D F M Q T, .k6 A D F M R S, .k6 A D F M R T
]
private def sp29 : List (OrigSpec) := [
  .k6 A D F Q R S, .k6 A D F Q R T, .k6 A D F Q S T, .k6 A D F R S T, .k6 A D G I J M, .k6 A D G I K M, .k6 A D I K M Q, .k6 A D I K M S,
  .k6 A D I M O Q, .k6 A D I M Q S, .k6 A D J M O Q, .k6 A D J M O R, .k6 A D J M Q R, .k6 A D J M Q S, .k6 A D J M Q T, .k6 A D J M R S,
  .k6 A D J M S T, .k6 A D J O R S, .k6 A D J Q R S, .k6 A D J Q R T, .k6 A D J Q S T, .k6 A D J R S T, .k6 A D M O R S, .k6 A D M Q R S,
  .k6 A D M Q S T, .k6 A D M R S T, .k6 A D Q R S T, .k6 A E F I K M, .k6 A E F J M S, .k6 A E F J Q S, .k6 A E F J Q T, .k6 A E F J R S
]
private def sp30 : List (OrigSpec) := [
  .k6 A E F J S T, .k6 A E F K M T, .k6 A E G I J S, .k6 A E G I J T, .k6 A E G I K M, .k6 A E G J M T, .k6 A E J M Q R, .k6 A E J M R S,
  .k6 A F J K M Q, .k6 A F J K M S, .k6 A F J K M T, .k6 A F J K O Q, .k6 A F J K O R, .k6 A F J K O S, .k6 A F J K Q R, .k6 A F J K R S,
  .k6 A F J M O Q, .k6 A F J M Q R, .k6 A F J M Q S, .k6 A F J M Q T, .k6 A F J M R S, .k6 A F J M S T, .k6 A F J R S T, .k6 A F K L O Q,
  .k6 A F K O R S, .k6 A F M O Q S, .k6 A F M O Q T, .k6 A F M O R S, .k6 A F M Q R S, .k6 A F M Q R T, .k6 A F M Q S T, .k6 A F M R S T
]
private def sp31 : List (OrigSpec) := [
  .k6 A F Q R S T, .k6 A I J M O R, .k6 A I J M Q R, .k6 A I J Q S T, .k6 A J M O Q S, .k6 A J M O Q T, .k6 A J M O S T, .k6 A J M Q R S,
  .k6 A J M Q R T, .k6 A J M Q S T, .k6 A J M R S T, .k6 A J Q R S T, .k6 A M Q R S T, .k6 B D F G I J, .k6 B D F I J M, .k6 B D F I J Q,
  .k6 B D F I J S, .k6 B D F I J T, .k6 B D F I K M, .k6 B D F I M Q, .k6 B D F I O Q, .k6 B D F I Q R, .k6 B D F J K M, .k6 B D F J K O,
  .k6 B D F J K Q, .k6 B D F J K S, .k6 B D F J L M, .k6 B D F J M O, .k6 B D F J M Q, .k6 B D F J M R, .k6 B D F J M S, .k6 B D F J M T
]
private def sp32 : List (OrigSpec) := [
  .k6 B D F J O Q, .k6 B D F J Q R, .k6 B D F J Q S, .k6 B D F J R S, .k6 B D F J R T, .k6 B D F J S T, .k6 B D F L M Q, .k6 B D F L O Q,
  .k6 B D F M O Q, .k6 B D F M O R, .k6 B D F M Q R, .k6 B D F M Q S, .k6 B D F M R S, .k6 B D F M R T, .k6 B D F Q R S, .k6 B D G I J M,
  .k6 B D G I K M, .k6 B D G J M S, .k6 B D G J M T, .k6 B D G J O Q, .k6 B D I J M Q, .k6 B D I J M S, .k6 B D I J M T, .k6 B D I J Q R,
  .k6 B D I J Q S, .k6 B D I J S T, .k6 B D I K M Q, .k6 B D I K O Q, .k6 B D I K Q R, .k6 B D I M O Q, .k6 B D I M Q R, .k6 B D I M Q S
]
private def sp33 : List (OrigSpec) := [
  .k6 B D I M S T, .k6 B D J M O Q, .k6 B D J M Q R, .k6 B D K M Q S, .k6 B D K M R S, .k6 B D M O R S, .k6 B D M Q R S, .k6 B D M Q S T,
  .k6 B E F G I J, .k6 B E F J K Q, .k6 B E F J M T, .k6 B E F M Q R, .k6 B E F M R S, .k6 B E F Q S T, .k6 B E G I J M, .k6 B E G I J Q,
  .k6 B E G I J R, .k6 B E G I J S, .k6 B E G I J T, .k6 B E G I K M, .k6 B E G I O Q, .k6 B E G J M Q, .k6 B E G J Q S, .k6 B E G K Q R,
  .k6 B E J L O Q, .k6 B E J M O Q, .k6 B E J M Q R, .k6 B F G I J M, .k6 B F G I K M, .k6 B F I K M S, .k6 B F J K O Q, .k6 B F J M O Q
]
private def sp34 : List (OrigSpec) := [
  .k6 B F M O R S, .k6 B F M Q R S, .k6 B F M Q R T, .k6 B F M Q S T, .k6 B J M O R S, .k6 B J M Q R S, .k6 B J M Q S T, .k6 B J Q R S T,
  .k6 B M Q R S T, .k6 D E F G I J, .k6 D E F J Q T, .k6 D E G I J M, .k6 D E G I J O, .k6 D E G I J Q, .k6 D E G I J R, .k6 D E G I J S,
  .k6 D E G I J T, .k6 D E G I K M, .k6 D E G I M Q, .k6 D E G J M Q, .k6 D E G K M Q, .k6 D E G L O Q, .k6 D E I J M S, .k6 D E I J M T,
  .k6 D E I J Q R, .k6 D E I J S T, .k6 D E I M R S, .k6 D E L O R S, .k6 D G I J M Q, .k6 D G I K M Q, .k6 D G I K M T, .k6 D I K M O Q
]
private def sp35 : List (OrigSpec) := [
  .k6 D I M O R S, .k6 D J M O R S, .k6 D M Q R S T, .k6 E F J Q R S, .k6 E G I J M O, .k6 E G I J M Q, .k6 E G I K M Q, .k6 E G I K M R,
  .k6 E G J L O Q, .k6 E I K M O Q, .k6 E I K M R S, .k6 E J Q R S T, .k6 E M Q R S T, .k6 F G I J M O, .k6 F G I J M Q, .k6 F G I J M R,
  .k6 F G I J M S, .k6 F G I J M T, .k6 F G I J O Q, .k6 F G I J O T, .k6 F G I J Q T, .k6 F G I J S T, .k6 F G I K M Q, .k6 F G I K M R,
  .k6 F G I K M S, .k6 F G I K M T, .k6 F G I K O Q, .k6 F G I K O S, .k6 F G I K Q R, .k6 F G I K Q S, .k6 F G I L O Q, .k6 F G I L O S
]
private def sp36 : List (OrigSpec) := [
  .k6 F G I L Q R, .k6 F G I M O Q, .k6 F G I M Q R, .k6 F G I M Q T, .k6 F G I O Q S, .k6 F G I O R S, .k6 F G I R S T, .k6 F G J K M S,
  .k6 F G J K O Q, .k6 F G J K Q R, .k6 F G J K Q S, .k6 F G J K R S, .k6 F G J L O Q, .k6 F G J M O Q, .k6 F G J M Q R, .k6 F G J M Q S,
  .k6 F G J M Q T, .k6 F G J M R S, .k6 F G J M R T, .k6 F G J M S T, .k6 F G J O Q S, .k6 F G J O R S, .k6 F G J Q R S, .k6 F G J Q R T,
  .k6 F G J Q S T, .k6 F G K L O Q, .k6 F G K L R S, .k6 F G M O R S, .k6 F G M Q S T, .k6 F G M R S T, .k6 F G Q R S T, .k6 F I K M O Q
]
private def sp37 : List (OrigSpec) := [
  .k6 F I K M Q R, .k6 F I K M Q T, .k6 F I K M R S, .k6 F I K Q R S, .k6 F I K Q S T, .k6 F J K M O Q, .k6 F J K M Q T, .k6 F J K O R S,
  .k6 F J K O S T, .k6 F J K Q R S, .k6 F J K Q R T, .k6 F J K Q S T, .k6 F J K R S T, .k6 F J M O Q S, .k6 F J M O Q T, .k6 F J M O R S,
  .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J M Q S T, .k6 F J M R S T, .k6 F J O Q S T, .k6 F J O R S T, .k6 F J Q R S T, .k6 F K Q R S T,
  .k6 F M O Q S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 G J M Q R S, .k6 I K M O R S, .k6 I K M Q R S, .k6 I K Q R S T, .k6 I M Q R S T
]
private def sp38 : List (OrigSpec) := [
  .k6 J K O R S T, .k6 J K Q R S T, .k6 J M O Q S T, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L O Q S T, .k6 K L Q R S T, .k6 K M Q R S T,
  .j44 A I B D E G, .j44 A I B F E G, .j44 A J B F E G, .j44 A J B F E I, .j35 A J B D F I, .j35 A J B E F I, .j35 A J B E G I, .j35 A J F B D G,
  .j35 A J F B D I, .j35 A J F B G I, .j35 A J F D E G, .j35 A J F D G I, .j44 A L E G G J, .j44 A L J K B D, .j44 A M B D I J, .j44 A M B F D J,
  .j35 A M B D I K, .j35 A M B E F J, .j35 A M F B D J, .j35 A M F B D L, .j35 A M F D I K, .j35 A M F E G J, .j35 A M J B D F, .j35 A M J B D I
]
private def sp39 : List (OrigSpec) := [
  .j35 A M J D E K, .j35 A M J D F I, .j35 A M J D G I, .j35 A O M B D F, .j35 A Q B D J M, .j35 A Q B E F J, .j35 A Q D E I J, .j35 A Q F B D G,
  .j35 A Q F B D J, .j35 A Q F D J M, .j35 A Q J B D F, .j35 A Q J B F M, .j35 A Q J D F I, .j35 A Q J J M O, .j35 A Q M B D F, .j35 A Q M B D J,
  .j35 A Q M B J K, .j35 A Q M D J O, .j35 A Q M F J K, .j35 A Q M F J O, .j44 B I D E D F, .j44 B I D E E G, .j44 B J D E G I, .j35 B J F E G I,
  .j44 B L D E E J, .j44 B L F I D F, .j44 B L J K D G, .j44 B L J K D I, .j44 B M D E I J, .j35 B M D D F J, .j35 B M F D F J, .j35 B M F D I J
]
private def sp40 : List (OrigSpec) := [
  .j35 B M F E G I, .j35 B M F E I J, .j35 B M F E I K, .j35 B M F E J K, .j35 B M F E J L, .j35 B M F G I J, .j35 B M F G I K, .j35 B M J D F I,
  .j35 B M J D F K, .j35 B M J D G K, .j35 B M J D I K, .j35 B M J E F K, .j35 B M J E G I, .j35 B M J E G K, .j35 B M J F G K, .j44 B O D I E J,
  .j44 B O F M E I, .j44 B O J K G L, .j44 B O J M G I, .j35 B O M D G K, .j44 B Q D E L O, .j35 B Q F D G J, .j35 B Q F D J M, .j35 B Q F D J O,
  .j35 B Q F D M O, .j35 B Q J D F I, .j35 B Q J D F M, .j35 B Q J D G K, .j35 B Q J D I M, .j35 B Q J D I O, .j35 B Q J D K M, .j35 B Q J D K O
]
private def sp41 : List (OrigSpec) := [
  .j35 B Q J D M O, .j35 B Q M D F J, .j35 B Q M D F L, .j35 B Q M D I K, .j35 B Q M D I O, .j35 B Q M D K O, .j35 B Q M E I J, .j35 B R J D G K,
  .j35 B R J D K M, .j35 B R M D I K, .j35 B R Q D I K, .j35 B R Q D I M, .j35 D J F E G I, .j35 D K F E F J, .j35 D K J E F J, .j35 D K J E G I,
  .j44 D L F J E G, .j44 D L F K E I, .j44 D L F K G I, .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F J,
  .j44 D L J K G I, .j44 D L J K G K, .j44 D L J K I K, .j35 D L J E F J, .j35 D L J E G I, .j44 D M F G E K, .j44 D M F I E K, .j44 D M F I I K
]
private def sp42 : List (OrigSpec) := [
  .j44 D M F J E K, .j44 D M F J E L, .j44 D M G J E K, .j44 D M G J I K, .j44 D M J K E L, .j44 D M J K F J, .j35 D M F E G I, .j35 D M F E G J,
  .j35 D M F E G K, .j35 D M F E I J, .j35 D M F E I K, .j35 D M F E J K, .j35 D M F G I J, .j35 D M F G I K, .j35 D M I E G K, .j35 D M J E F K,
  .j35 D M J E G I, .j35 D M J E G K, .j35 D M J E I K, .j35 D M J E J K, .j35 D M J G I K, .j44 D O F I E G, .j44 D O F I E K, .j44 D O F I E L,
  .j44 D O F J E F, .j44 D O F J E I, .j44 D O F J E K, .j44 D O F J E L, .j44 D O F J G L, .j44 D O F J K L, .j44 D O F K E L, .j44 D O F M E G
]
private def sp43 : List (OrigSpec) := [
  .j44 D O F M E I, .j44 D O F M E K, .j44 D O F M E L, .j44 D O F M G K, .j44 D O F M G L, .j44 D O F M I K, .j44 D O G I E L, .j44 D O G K E L,
  .j44 D O I K E L, .j44 D O I M E K, .j44 D O I M E L, .j44 D O J K E I, .j44 D O J K E L, .j44 D O J K G I, .j44 D O J K G L, .j44 D O J K I L,
  .j44 D O J M E G, .j44 D O J M E I, .j44 D O J M E J, .j44 D O J M E K, .j44 D O J M E L, .j44 D O J M G K, .j44 D O J M G L, .j44 D O J M I K,
  .j44 D O J M I L, .j44 D O K M E L, .j35 D O F G I K, .j35 D O J E G I, .j35 D O M E F K, .j35 D O M E G I, .j35 D O M E G K, .j35 D O M E I J
]
private def sp44 : List (OrigSpec) := [
  .j35 D O M E I L, .j44 D Q F G J M, .j44 D Q F J E O, .j44 D Q F J G K, .j44 D Q F K G I, .j44 D Q F K G O, .j44 D Q F K I L, .j44 D Q F M E F,
  .j44 D Q F M E K, .j44 D Q F M G K, .j44 D Q F M G L, .j44 D Q F M G O, .j44 D Q F M I K, .j44 D Q F M I L, .j44 D Q F M I O, .j44 D Q F M L O,
  .j44 D Q G K E O, .j44 D Q G L E O, .j44 D Q I K E L, .j44 D Q I K E O, .j44 D Q I K G O, .j44 D Q I L E O, .j44 D Q J K E L, .j44 D Q J K E O,
  .j44 D Q J K G L, .j44 D Q J K I L, .j44 D Q J K K L, .j44 D Q J M E J, .j44 D Q J M E K, .j44 D Q J M E L, .j44 D Q J M E O, .j44 D Q J M G K
]
private def sp45 : List (OrigSpec) := [
  .j44 D Q J M G L, .j44 D Q J M I K, .j44 D Q J M I L, .j44 D Q J M I O, .j44 D Q J M L O, .j44 D Q J M M O, .j44 D Q K M E O, .j35 D Q F E F M,
  .j35 D Q F E G J, .j35 D Q F E I J, .j35 D Q F E J K, .j35 D Q F E J M, .j35 D Q F E K O, .j35 D Q F E L O, .j35 D Q F E M O, .j35 D Q F G K O,
  .j35 D Q F G M O, .j35 D Q F I J M, .j35 D Q F I K M, .j35 D Q F I K O, .j35 D Q J E F M, .j35 D Q J E F O, .j35 D Q J E G I, .j35 D Q J E G K,
  .j35 D Q J E G O, .j35 D Q J E J K, .j35 D Q J E L O, .j35 D Q J E M O, .j35 D Q J G L O, .j35 D Q J I K O, .j35 D Q M E F J, .j35 D Q M E G I
]
private def sp46 : List (OrigSpec) := [
  .j35 D Q M E G J, .j35 D Q M E G K, .j35 D Q M E G O, .j35 D Q M E L O, .j35 D Q M G I J, .j35 D Q M I K O, .j44 D R F G E L, .j44 D R F G E O,
  .j44 D R F J E O, .j44 D R F M G L, .j44 D R F M I L, .j44 D R F Q E F, .j44 D R F Q G I, .j44 D R F Q G K, .j44 D R F Q I K, .j44 D R G K E L,
  .j44 D R G Q I K, .j44 D R I K E L, .j44 D R I K E O, .j44 D R I M E L, .j44 D R I O E L, .j44 D R J K E L, .j44 D R J K E O, .j44 D R J K I L,
  .j44 D R J M E F, .j44 D R J M E J, .j44 D R J M E L, .j44 D R J M I K, .j44 D R J M I L, .j44 D R J O E L, .j44 D R J O G K, .j44 D R J O I K
]
private def sp47 : List (OrigSpec) := [
  .j44 D R J Q E J, .j44 D R J Q E O, .j44 D R J Q G I, .j44 D R J Q G K, .j44 D R J Q G L, .j44 D R J Q I K, .j44 D R J Q I L, .j44 D R K M E L,
  .j44 D R K M E O, .j44 D R K O E L, .j44 D R M O E L, .j44 D R M O I K, .j44 D R M O I L, .j44 D R M Q E L, .j35 D R F E K M, .j35 D R F G K Q,
  .j35 D R F I K O, .j35 D R F I K Q, .j35 D R J E J M, .j35 D R J E K O, .j35 D R J I L O, .j35 D R M G L Q, .j35 D R Q I K M, .j44 D S J M L O,
  .j35 D S F E K M, .j35 D S F G K Q, .j35 D S F I K M, .j35 D S F I K Q, .j44 E L F J G I, .j44 E L J K G I, .j35 E M F G I J, .j35 E M F G I K
]
private def sp48 : List (OrigSpec) := [
  .j35 E M J G I K, .j35 E M J G K L, .j44 E O F I G L, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G L, .j44 E O F M G L, .j44 E O F M I L,
  .j44 E O I M G L, .j44 E O J K G L, .j44 E O J K I L, .j44 E O J M G L, .j44 E O J M I L, .j44 E O K M G L, .j35 E O M G I L, .j44 E Q F I G O,
  .j44 E Q F J G O, .j44 E Q F K G O, .j44 E Q F M G O, .j44 E Q F M I O, .j44 E Q G K I O, .j44 E Q G K L O, .j44 E Q J K G O, .j44 E Q J K I O,
  .j44 E Q J K L O, .j44 E Q J M G O, .j44 E Q J M I O, .j44 E Q J M L O, .j44 E Q K M G O, .j44 E Q K M L O, .j35 E Q F G L O, .j35 E Q J G L O
]
private def sp49 : List (OrigSpec) := [
  .j35 E Q M G I J, .j44 E R F M G L, .j44 E R F M G O, .j44 E R F M I L, .j44 E R F M K L, .j44 E R F Q G L, .j44 E R F Q I L, .j44 E R J K G L,
  .j44 E R J K G O, .j44 E R J K I L, .j44 E R J M G L, .j44 E R J M G O, .j44 E R J M I L, .j44 E R J M I O, .j44 E R J O G L, .j44 E R J Q G L,
  .j44 E R L Q I O, .j44 E R M O G L, .j44 E R M O I L, .j44 E S K M L O, .j44 E T L O I J, .j44 F L J K G I, .j35 F M G G I K, .j35 F M J G I J,
  .j35 F M J G I K, .j35 F M J G I L, .j35 F M J G J L, .j35 F M K G I K, .j44 F O I K G L, .j44 F O I M G K, .j44 F O I M G L, .j44 F O J M G I
]
private def sp50 : List (OrigSpec) := [
  .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I K, .j44 F O J M I L, .j44 F O J M K L, .j35 F O J G I J, .j35 F O J G I K, .j35 F O J G I L,
  .j35 F O J G K L, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G J K, .j44 F Q I K G L, .j44 F Q I M G L, .j44 F Q J K G L,
  .j44 F Q J M G I, .j44 F Q J M G K, .j44 F Q J M G L, .j44 F Q J M G O, .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q J M L O,
  .j35 F Q I G K O, .j35 F Q J G I J, .j35 F Q J G I K, .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G J M, .j35 F Q J G K M, .j35 F Q J G K O
]
private def sp51 : List (OrigSpec) := [
  .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J I K M, .j35 F Q J I K O, .j35 F Q J I L O, .j35 F Q J I M O, .j35 F Q J J K O, .j35 F Q J J M O,
  .j35 F Q J K L O, .j35 F Q M G I J, .j35 F Q M G I K, .j35 F Q M G I L, .j35 F Q M G I M, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M G J O,
  .j35 F Q M G K O, .j35 F Q M G L O, .j35 F Q M I J M, .j35 F Q M I L O, .j35 F Q M J K O, .j35 F Q M J L O, .j35 F Q M K L O, .j44 F R I M G L,
  .j44 F R I O G K, .j44 F R I Q G K, .j44 F R I Q G L, .j44 F R J M G K, .j44 F R J M G L, .j44 F R J M I K, .j44 F R J M I Q, .j44 F R J M K Q
]
private def sp52 : List (OrigSpec) := [
  .j44 F R J O G I, .j44 F R J O G K, .j44 F R J O G L, .j44 F R J Q G I, .j44 F R J Q G K, .j44 F R J Q G L, .j44 F R J Q I K, .j44 F R J Q I O,
  .j44 F R M O J K, .j44 F R M Q G I, .j44 F R M Q G K, .j44 F R M Q G L, .j44 F R M Q G M, .j44 F R M Q I K, .j44 F R M Q I O, .j44 F R M Q J K,
  .j44 F R M Q K O, .j44 F R M Q L M, .j44 F R M Q L O, .j35 F R J G K Q, .j35 F R J G L O, .j35 F R J I K M, .j35 F R J I K Q, .j35 F R J I M Q,
  .j35 F R J J M Q, .j35 F R M G I J, .j35 F R M G I K, .j35 F R M G I L, .j35 F R M G I O, .j35 F R M G I Q, .j35 F R M J K O, .j35 F R M J K Q
]
private def sp53 : List (OrigSpec) := [
  .j35 F R M J M Q, .j35 F R M K L O, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G J K, .j35 F R Q G L O, .j35 F R Q I K M, .j35 F R Q J K O,
  .j35 F R Q J K Q, .j35 F R Q J M O, .j35 F R Q J M Q, .j44 F S M Q G R, .j44 F S M R J M, .j44 F S O Q G O, .j44 F S Q R J O, .j35 F S J G I J,
  .j35 F S J G K Q, .j35 F S J G L M, .j35 F S J G L Q, .j35 F S J G Q R, .j35 F S J I K M, .j35 F S J I K Q, .j35 F S J I K R, .j35 F S J I M Q,
  .j35 F S J I M R, .j35 F S J I O Q, .j35 F S J I O R, .j35 F S J K O R, .j35 F S J K Q R, .j35 F S J M O Q, .j35 F S J M O R, .j35 F S J M Q R
]
private def sp54 : List (OrigSpec) := [
  .j35 F S M G I J, .j35 F S M G I K, .j35 F S M G I Q, .j35 F S M G J K, .j35 F S M I K M, .j35 F S M J K O, .j35 F S M J K Q, .j35 F S M J K R,
  .j35 F S M J M Q, .j35 F S M J O Q, .j35 F S M J O R, .j35 F S M J Q R, .j35 F S M K Q R, .j35 F S Q G L O, .j35 F S Q I K M, .j35 F S Q J K O,
  .j35 F S Q J K R, .j35 F S Q J M O, .j35 F S Q J M Q, .j35 F S Q J M R, .j35 F S Q M O R, .j35 F S R J K O, .j35 F S R J M Q, .j44 F T J O J M,
  .j44 F T J Q Q S, .j44 F T M Q G I, .j44 F T M Q J M, .j44 F T M R I O, .j35 F T J I K M, .j35 F T J I M Q, .j35 F T J I M S, .j35 F T J K Q S
]
private def sp55 : List (OrigSpec) := [
  .j35 F T J M O Q, .j35 F T J M Q R, .j35 F T J M Q S, .j35 F T J M R S, .j35 F T J Q R S, .j35 F T M G K M, .j35 F T M I K M, .j35 F T M I R S,
  .j35 F T M J K Q, .j35 F T M J K S, .j35 F T M J O Q, .j35 F T M J Q R, .j35 F T M J Q S, .j35 F T M Q R S, .j35 F T Q G I J, .j35 F T Q G I M,
  .j35 F T Q I K M, .j35 F T Q J M O, .j35 F T Q J M R, .j35 F T Q J M S, .j35 F T Q M R S, .j35 F T R G I J, .j35 F T R J M Q, .j35 F T S I K M,
  .j35 F T S J M Q, .j35 F T S J M R, .j35 F T S J M S, .j44 G O I M K L, .j44 G O J K I L, .j44 G O J M I K, .j44 G O J M I L, .j44 G O J M K L
]
private def sp56 : List (OrigSpec) := [
  .j44 G Q I K L O, .j44 G Q I L L O, .j44 G Q I M L O, .j44 G Q J K L O, .j44 G Q J L L O, .j44 G Q J M I J, .j44 G Q J M I K, .j44 G Q J M I L,
  .j44 G Q J M L O, .j44 G Q K M L O, .j35 G Q J K L O, .j44 G R I K L O, .j44 G R I M L O, .j44 G R I Q L O, .j44 G R J M I K, .j44 G R J M I L,
  .j44 G R J M L Q, .j44 G R J O I K, .j44 G R J Q I K, .j44 G R J Q L O, .j44 G R K M L O, .j44 G R K Q L M, .j44 G R K Q L O, .j44 G R M O I L,
  .j44 G R M Q L O, .j44 G S I M L R, .j44 G S I M O R, .j44 G S I Q L O, .j44 G S J M L O, .j44 G S K M L R, .j44 G S K M O R, .j44 G S K Q L O
]
private def sp57 : List (OrigSpec) := [
  .j44 G S K Q L R, .j44 G S K R L O, .j44 G S L O K M, .j44 G S M Q L R, .j44 I O J M K M, .j44 I Q J K K M, .j44 I Q J K L O, .j44 I Q J M K O,
  .j44 I Q J M L O, .j35 I Q J K M O, .j44 I R J K L O, .j44 I R J M K M, .j44 I R J M K Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J Q K M,
  .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L O, .j35 I R J K M Q, .j44 I S J K L O, .j44 I S J K O R, .j44 I S J M K M,
  .j44 I S J M K Q, .j44 I S J M K R, .j44 I S J M L O, .j44 I S J M L R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J Q K M, .j44 I S J Q K O
]
private def sp58 : List (OrigSpec) := [
  .j44 I S J Q K R, .j44 I S J Q L O, .j44 I S J Q L R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J R K O, .j44 I S J R K Q,
  .j44 I S J R L O, .j44 I S J R M O, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S Q R K O, .j44 I S Q R L O,
  .j35 I S J K M Q, .j35 I S J K M R, .j35 I S J K O Q, .j35 I S J K O R, .j35 I S J K Q R, .j35 I S J L O Q, .j35 I S J L O R, .j35 I S J L Q R,
  .j35 I S J M O Q, .j35 I S J M O R, .j35 I S J M Q R, .j44 I T J K R S, .j44 I T J M K M, .j44 I T J M O Q, .j44 I T J M Q S, .j44 I T J Q K M
]
private def sp59 : List (OrigSpec) := [
  .j44 I T J Q M O, .j44 I T J R M Q, .j44 I T J S K M, .j44 I T J S M Q, .j44 I T K O R S, .j44 I T K Q O R, .j44 I T K Q R S, .j44 I T K S Q R,
  .j44 I T O Q R S, .j44 I T Q R O S, .j44 I T Q S O R, .j35 I T J K M Q, .j35 I T J K M S, .j35 I T J K O S, .j35 I T J K Q R, .j35 I T J K Q S,
  .j35 I T J K R S, .j35 I T J L Q S, .j35 I T J L R S, .j35 I T J M O Q, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O Q S,
  .j35 I T J O R S, .j35 I T J Q R S, .j44 J R M Q K M, .j44 J R M Q K O, .j44 J R M Q L M, .j44 J R M Q L O, .j44 J S M Q K R, .j44 J S M Q Q R
]
private def sp60 : List (OrigSpec) := [
  .j44 J S M R K O, .j44 J S Q R K Q, .j44 J S Q R M O, .j35 J S K M Q R, .j35 J S M K O Q, .j35 J S M K O R, .j35 J S M K Q R, .j35 J S M L O R,
  .j35 J S Q K M R, .j35 J S Q K O R, .j35 J S Q M O R, .j44 J T M Q K O, .j44 J T M R O S, .j44 J T M S K Q, .j44 J T M S O R, .j35 J T K Q R S,
  .j35 J T M K O Q, .j35 J T M K Q R, .j35 J T M K Q S, .j35 J T M K R S, .j35 J T M O Q S, .j35 J T M O R S, .j35 J T M Q R S, .j35 J T Q M R S,
  .j35 J T Q O R S, .j35 J T R M Q S, .j35 J T S K O R, .j35 J T S K Q R, .j35 J T S M Q R, .j44 K R M Q L O, .j44 K R O Q L M, .j44 K R O Q M O
]
private def sp61 : List (OrigSpec) := [
  .j44 K S M O L R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S O Q L O, .j44 K S O Q L R, .j44 K S Q R L O,
  .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M O R S, .j44 K T M Q L O, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S,
  .j44 K T M R L O, .j44 K T M R L Q, .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q R S,
  .j44 K T Q R L O, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S O R, .j44 K T R S L O, .j35 K T M L O Q, .j35 K T M L O R, .j35 K T M L Q R
]
private def sp62 : List (OrigSpec) := [
  .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S, .j44 L S M Q O R, .j44 L T M Q R S, .j44 L T M S Q R,
  .j44 M T Q R O S, .j44 M T Q S O R, .j35 M T Q O R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.leaf sp34))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38)))) (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54)))) (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))) (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.leaf sp62))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P E G L,P J M T,P G L O,N J M O,N F J O],[k A A B,k A A I,k A A L,k A A M,k I A S,k A D F,k A D G,k F E G,k G E S,k I F Q,k A K S]), ([N F J M,P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B E T,k D S F,k E B L,k A A F,k A A K,k A D G,k B E S,k F R A,k E G E,k I F E,k G E S,k E A T,k F Q R,k D L A,k I F M,k I F Q,k D T O,k A K S,k J K D,k D B A,k F G O]),
  ([P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J R K,k B E T,k D S F,k E B L,k A A F,k D D K,k A A K,k B E S,k F R A,k E G E,k A D M,k E A T,k F O K,k F Q E,k G F B,k I G F,k A M T,k E D M,k D B J,k F O T,k J L T,k F A M,k J R J,k G I G,k D B A,k D Q B,k G E J,k J Q R,k D L A,k F K F]), ([N L O Q,P I J T,N J M O,P R S T,P G I K,P J M T,P F M T,N F J O,N E F J,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B A J,k B E T,k D F T,k D I R,k D M S,k D Q E,k E E J,k E G L,k A I D,k D D K,k A A K,k A O T,k B A R,k I T L,k B E S,k G I I,k I A T,k I G D,k F K B,k F K F,k B A Q,k B S J,k D B E,k J Q T,k E I T,k E J D,k E J Q,k E K D,k D G L,k G G G,k G G K,k G O F,k D D F,k A R R,k D O E,k D B R,k B G M,k F Q B,k G M Q,k E J L,k E K I,k D I F,k G T A,k F L O,k D O G,k J O M]),
  ([N M Q T,P I J T,P R S T,N K M Q,N F J O,N E F J,N D F J,P G I M,P D E M,P I M T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E E A,k J O M,k B B S,k B J R,k B E T,k D I R,k D M S,k E B L,k I T M,k D D K,k I S F,k F K R,k I I I,k B E S,k B F L,k J O J,k E F O,k B J I,k I E T,k F Q B,k I A T,k G I I,k D B E,k B S J,k E I Q,k E J D,k E J Q,k G G G,k G O F,k D D F,k D O G,k B G M,k G T A,k E K I]), ([P Q R S,P M Q R,P I O Q,P L O Q,N I J M,P G L O,P R S T,P F J M],[k A A G,k F Q G,k F Q T,k I J K,k J E E,k B B L]),
  ([P D J Q,P I Q T,N I J Q,P I O Q,P L O Q,N I J M,P G L O,P R S T,P F J M,P E L T,N D F J,N F J O,N E G I,N I J S,P Q S T,P J Q T],[k A A A,k A A B,k A A G,k A A I,k A A L,k B T L,k B E T,k D F T,k E B L,k A I D,k A K G,k D A A,k D D K,k A A K,k B E S,k A R O,k F O I,k E O T,k E K I,k D L A,k D G J,k B G L,k B S G,k B S J,k F K B,k F K D,k F K F,k D L M,k G I I,k J Q S,k A O M,k D Q F,k J O O,k J M K,k J R Q,k E D Q,k E O S,k B K A,k J Q E,k I M K,k F K J,k E M M,k D O F,k G G G]), ([P D E I,P E I K,P L O Q,N I J M,N D J Q,N D F Q,N L Q S,N E G I],[k A A B,k A A G,k A A L,k G F A,k A A K,k D O M,k G G G,k G G R,k A I T,k A K K,k I J I,k J E E,k D L D]),
  ([N D E I,P L O T,P G J T,N G K L,N J M O,P F J M,P M Q R,P M Q T,P I O Q,P D E M,P D E G,P G K M,P Q S T,P J M T,P F R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D Q S,k E B L,k B S G,k D B F,k D D K,k A O S,k E J F,k E K D,k A F T,k G G Q,k I D G,k I B T,k F L L,k F O Q,k D I F,k J Q E,k E J L,k G T M,k D B T]), ([P J M Q,N E I K,P G I K,P L O T,P F J K,P Q S T,P F J M,P M Q R],[k A A A,k A A B,k A A G,k A A L,k F O R,k F O Q,k E B L,k A A K,k J Q E,k F K E,k F K J,k B O L,k D O F]),
  ([P D E L,N Q R S,P J M T,N E G I,P G L O,P L O Q,P Q S T,P F J M,N D J Q,P G J T,N J M O,P M Q T,P I O Q,P F R T,P E L T,N F J O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k G Q G,k D K T,k B E T,k E B L,k E B M,k A A F,k D A S,k A A K,k F A M,k A O M,k A O T,k F J Q,k B E S,k A O J,k A I D,k A I O,k D F T,k B F A,k D L A,k D B L,k A Q F,k A R O,k F O B,k F K D,k F K F,k F M F,k A T I,k E F O,k J B F,k J O O,k J Q O,k J R T,k G E Q,k J R S,k D O M,k A L O,k J S A,k D A F,k J B E,k J E E,k E R A,k F L R,k D O J,k D L Q,k J E L,k J O D,k D Q J,k F L F,k G M B]), ([N Q R S,P I L T,P L O Q,P G J T,N J M O,P F J M,P M Q T,P Q S T,P J M T,P F R T,N E G I,P G L O,N D J Q,P I O Q,P E L T,N F J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A T B,k A S E,k J S B,k D K T,k B E T,k E B L,k D A S,k D S E,k D D K,k A A K,k A D G,k F A M,k A T A,k B S J,k D B K,k A O T,k F J Q,k B E S,k G Q A,k D F T,k E I T,k E J F,k E K D,k B F A,k D L A,k A L G,k A Q F,k F O B,k G G K,k D B L,k F M F,k E F O,k J B F,k A F T,k G G E,k I D I,k I D A,k F L L,k F O Q,k D I F,k E J L,k D B R,k D B T,k F K L,k G T M,k B J I,k J Q E]),
  ([P I J T,P J M T,N J M O,P G L O,P R S T,P F J M,P Q S T,N F J O,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G B,k B L O,k A T B,k A S E,k D K T,k B E T,k D M S,k E B L,k A A K,k A D F,k A D G,k F A M,k B G J,k A T A,k A O T,k B A R,k F J Q,k F J S,k J A A,k B E S,k B F L,k A M Q,k F E G,k A I D,k D F T,k G I E,k B A Q,k B F O,k D L A,k A M S,k A R O,k A L G,k D L F,k F K B,k F K F,k J R M,k D G J,k D B L,k J Q K,k J Q S,k J R O,k B J T,k B J Q,k B M E,k B M L,k F J T,k F K A,k J R R,k J S D,k J R Q,k E D I,k J M K,k A K K,k F L O,k D Q F,k E E K,k G G T,k D I F,k G I I,k F K L,k B S J,k D B R,k E J L]), ([P M Q T,P A B D,P B D G,N J M O,P F J M,P J M Q],[k A A A,k A A B,k A A G,k E R S,k D Q S,k F R M,k A O S,k D I F,k F L O]),
  ([N M Q R,P F M T,P G I K,N J M O,P F J M,P R S T,N F J O,N E F J,N D F J,N I J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D I S,k D R A,k E D I,k B E T,k D F T,k E B L,k A I D,k A A K,k A O S,k A S L,k B E S,k A R O,k F K B,k F K F,k A Q L,k A S J,k D G J,k E F O,k J M K,k J Q S,k F M L,k D Q F,k E E K,k G I I,k I A T,k I G D,k B S J,k D B E,k E I Q,k G G G,k G G K,k D B R,k J S F,k J O M,k D O G,k I M R,k E S O,k A D A,k F T D,k F R O,k G R O,k D D F]), ([N M Q T,P M Q R,N J M O,N F J O,P G I K,P F J M,P J M T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B R I,k B M G,k I S G,k B R K,k B A J,k E B L,k A A K,k F A M,k E G M,k E R Q,k F B G,k A O T,k F K B,k A I D,k D F T,k G G K,k F L L,k J M Q,k A R O,k D I F,k D G K,k J O L,k D Q I,k E E M,k G I I,k F K L,k B S J,k D B R,k F R M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P A B D,N Q R T,P K O S,N L O S,P G K Q,P L O Q,N G K L,N D G I,P M Q T,N J M O,P F J M,P J M Q],[k A A G,k A A M,k J A B,k J S F,k E J F,k D B R,k D B T,k F K L,k G T M,k E E M,k J Q F]), ([P J M Q,N D F J,P G I K,N F J O,P M Q T,N J M O,P F J M,P D E G,P M Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B T L,k A S L,k F O O,k F O Q,k F O R,k D F T,k E B L,k A Q B,k A I D,k D A A,k A A K,k A S J,k E G L,k A R O,k I G E,k E O J,k B B F,k F K B,k F K E,k E M J,k D G K,k G G T,k B B E,k J M Q,k B O L,k G G E,k D M D,k J S J,k B S G,k B S J,k G G G,k G I I,k D O F,k D Q I,k F K J,k J Q F]),
  ([N A B D,P J M T,P G L O,N J M Q,P M Q R,P R S T,P F J M,N F J O,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D K T,k E B L,k B S G,k B S J,k B S K,k F A M,k A O T,k F J Q,k G F A,k G I F,k G I I,k G I J,k D O Q,k D Q E,k B S M,k J B E,k J E E,k J R Q,k F B R,k D O J,k D Q M,k D I E,k J O D,k G M D,k F L F]), ([N Q R S,N G M Q,N L Q S,N D J M,N E G I,N J M Q,N E J M,P G L O,N I J M],[k A A B,k A A G,k A A I,k A A J,k A A L,k E E S,k E G L,k I D G,k I D I,k J E E,k D B F,k D B K,k D L D,k G F A,k G M K,k D O M,k D Q J,k F K O]),
  ([P J M T,N F J O,N E G I,P G L O,P F J M,P R S T,P Q S T,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A S E,k A T B,k I S D,k J S E,k D K T,k B E T,k E B L,k E B M,k D A S,k D D K,k A A K,k A D F,k A D G,k F A M,k A T A,k B G D,k B G K,k A O T,k B E S,k F E G,k D F T,k G I E,k B F O,k A Q I,k D L A,k A Q F,k A L G,k D L F,k F K F,k J S G,k I G E,k D B L,k B B E,k J Q O,k J S I,k J S K,k E D J,k J S L,k F M J,k E I T,k E K D,k G G E,k A F T,k J S M,k E T J,k F Q G,k J Q T,k D J L,k D M B,k F T R,k I J L,k G L F,k D I E,k D B T,k F R M]), ([P M Q R,P F J K,P R S T,N E G I,P A B D,N J Q R,N F J O,N O R S,P G L O,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E T J,k F Q G,k D K T,k B E T,k D A S,k A I E,k D D K,k A A K,k A D G,k F T L,k A O T,k B E S,k F T M,k G E K,k D L A,k F K F,k I J G,k J Q T,k D J L,k D O E,k F T R,k I J L,k D I E,k D L Q,k F R M,k F R R,k G O E,k J B S,k E E K,k I A T,k I G D,k B T J,k D B R,k G G G,k G S R,k E I T,k D L O,k I T E,k J J B]),
  ([P D F M,N M Q R,P R S T,N E G I,P J K Q,P F J K,P A B D],[k A A A,k A A B,k A A G,k A A M,k B E T,k E I Q,k E I T,k B E S,k I L F,k I T E,k D L A,k D L O,k I J G,k J J B]), ([P A B D,P Q R S,P R S T,N J M T,N J M O,P F J M,N F J O,N E G I,P G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J M B,k B E T,k D M S,k E B L,k D D K,k A A K,k E I F,k B E S,k A D M,k D F T,k D G F,k D L A,k A F E,k J M A,k F K B,k F K F,k J S Q,k J Q T,k J M K,k D J L,k E E K,k J S R,k I A T,k D B E,k G G F,k G G G,k E D I,k J S G,k B M F,k I T K,k J O M,k I M R,k D O G]),
  ([N D F J,N L O R,N J M T,P R S T,P D E L,N F J O],[k D G F,k G I I,k J M A,k D Q F]), ([N O R S,N J M Q,P D E L,N M Q R,N L O R,N I K O],[k A A L,k D Q F,k E E D,k G J J,k J K I]),
  ([N M Q R,P I L R,N E G I,N J M T,N F J O,P R S T,P D E L,P F J M,N F M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D K T,k B E T,k E B L,k E B O,k D A S,k A A K,k I G A,k B E S,k G E T,k D L A,k F F J,k F K B,k F K F,k I G B,k J M K,k J Q Q,k E E B,k J S T,k D M M,k F A J,k G A L,k J T A,k J M A,k J Q S,k B G G,k I K O,k I K R,k D J J,k B G F,k D L O,k B T E,k J L O,k D L I,k J I T,k J J E,k J L I,k I J K,k E L B]), ([P O R S,P I R S,P R S T,N F M Q,P K O Q,N J M T,N E G I,N K Q S],[k A A A,k A A G,k A A L,k J M A,k D K T,k J I I,k F L B,k B K R,k B A O,k J Q S,k B G F,k D J J,k D L I,k J L O,k I J K,k J J E]),
  ([P Q R S,N F J O,N E G I,P R S T,P F J M,N J M O,P G L O,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A S E,k J S O,k B E T,k D M S,k E B M,k E B O,k D R L,k D A A,k A A K,k J M B,k J S S,k B E S,k F R B,k A A O,k B S G,k B S J,k D L A,k G F A,k F K F,k I G B,k B T D,k D O L,k J Q Q,k J Q T,k E E B,k D O O,k D J L,k J T B,k J L R,k E T J,k F G E,k F Q G,k F T Q,k G E B,k I J G,k I J I,k B I S,k D L D,k J E Q,k J S T,k G D Q,k I K S,k D L O,k B I T,k J T D,k J L S,k D J T,k D Q F,k B L A,k G J J]), ([P D F J,N J M T,N E G I,N Q R S,P Q S T,P G L O,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A I K,k D K T,k B E T,k D Q M,k E E S,k E G L,k G G A,k A A K,k E I F,k F A J,k F A K,k G A L,k E T K,k B E S,k F A B,k B S J,k B S K,k E F F,k D L A,k I F A,k G M D,k F B G,k F F J,k D L D,k J L R,k I J G,k I J K,k I J Q,k J E E,k B I S,k E E F,k J G G,k D L J,k A G O,k B T E,k B F J,k B I R,k J L Q,k A G M,k B G I,k D L M,k B S M,k F B M,k G J B,k D Q I,k J J F,k J L J,k I M K,k E L E]),
  ([N F M Q,N E L O,P G L O,P J O S,P F J K,N J M T,P Q S T,N E G I,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A M I,k D K T,k B E T,k D Q E,k E E S,k E F S,k A A K,k E T K,k B E S,k I J Q,k I J K,k I J T,k D L A,k B T K,k A M B,k B B L,k D J K,k F K D,k I J G,k D B F,k J E B,k E E F,k F O I,k I M M,k D O F,k J G G,k G G G,k D Q I,k E M M,k J O R]), ([N J K Q,P D E L,N Q R S,N E G I,N L Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k E B M,k E E S,k E G L,k G M B,k G M G,k J E B,k D Q J,k A G E,k D L D,k A F R,k F K O,k I D D,k D O M,k D B F,k G F A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P D E I,N I L O,N Q R S,N K Q S,P G I K,N D F M],[k A A A,k A A B,k A A G,k A A L,k E B L,k G F A,k A A K,k D O J,k G G G,k J O D,k D O F,k F K J]), ([P J M Q,N E L O,N K M Q,P K O S,P F J M,P Q S T,N J M T],[k A A A,k A A B,k F O R,k B M F,k E B L,k J O L,k J M Q,k D Q I]),
  ([P D E L,N Q R S,P G L O,P F J M,P Q S T,N J M T,N E G I,N F J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k J T F,k D K T,k B E T,k D M S,k E B L,k E B M,k D A S,k E G L,k D D K,k A A K,k A I D,k B T L,k D F T,k D G G,k G I I,k A O T,k B E S,k G I K,k A R O,k J T G,k D L A,k A G E,k D G K,k F K B,k F K F,k E F O,k J T K,k J Q O,k B A A,k E M J,k J B E,k J T I,k A T T,k G G D,k D L Q,k B D J,k F L F,k D Q D,k J O D,k G M J,k D Q I,k J Q F,k E M Q,k E S K,k F M D,k F S G,k E D Q,k B S G,k G O F]), ([N K Q R,P O S T,P G I K,P K O S,P A F M,N Q R S],[k A A G,k A A L,k J Q F,k E E F,k A A K,k I J G,k F K B,k E S K,k E F O]),
  ([P K Q R,P G J M,P D E G,P A B D,P F J K,P J K Q],[k A A A,k A A B,k A A G,k A A M,k I M M,k D Q S,k E I R,k A O S,k G G D,k F L F,k D L Q]), ([N J M Q,N L O S,N E F J,N F J O,P G I K,P K O S,N Q R S,P D E G,P A B D,P F J K,P J K Q,P D L O,P G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D M S,k E G L,k D D K,k G M T,k J B E,k F S G,k J T O,k E E F,k J T M,k I J G,k E E M,k E I Q,k I A T,k J E E,k D B E,k G G F]),
  ([N L O S,N F J O,P A B D,N J M O,P G I K,P K O S,P F J M,N J M T,N E F J,N Q R S,P D E G,P F J K,P J K Q,P G L O,N B D L],[k A A A,k A A B,k A A G,k A A J,k A A L,k D D Q,k B A J,k E G L,k D D K,k A A K,k J T Q,k A O T,k F K B,k B M F,k E J T,k E F O,k J O L,k G G T,k E R Q,k F L L,k E E M,k D I F,k F K L,k F R M,k D B R]), ([N F J O,P G L O,P F J M,P Q S T,N J M O,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k J S O,k J T E,k B E T,k E B L,k D A S,k D D K,k A A K,k E G L,k J T F,k J T L,k B E S,k A D L,k A D M,k A I D,k D F T,k A D O,k B S J,k D B K,k D L A,k G A E,k A F E,k A R O,k F K B,k A M T,k D G K,k D B J,k A F R,k I D E,k J T R,k J M Q,k J O D,k F O R,k J T O,k J B E]),
  ([P J K Q,N I K Q,P M R T,P D E G,P G J M,P F J K,P K Q R,P Q S T],[k A A I,k A A L,k A A M,k I M M,k J T O,k F O I,k A A K,k F B K,k B S G,k D O F,k G G G]), ([P K Q R,P L O Q,N E G I,P M R T,P G J M,P F J K,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A Q S,k B E T,k E B L,k E B M,k D A S,k A A K,k A Q A,k B E S,k G E T,k F M F,k D L A,k A M D,k F K F,k F K J,k D B J,k J Q O,k J Q T,k J T T,k A F R,k J T I,k I D E,k D B K]),
  ([P L O S,P G L O,P R S T,N E G I,P Q S T,P F J O,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B E L,k J R L,k D K T,k B E T,k E B L,k E B O,k D A S,k A A K,k B E K,k B Q J,k A O T,k B E S,k J O A,k A Q I,k A Q K,k D L A,k I O K,k F K B,k F K D,k F K F,k F K G,k A T D,k J M Q,k J M T,k J Q Q,k B F D,k F M J,k F O R,k B R L,k B Q K,k E D M,k J B E,k J D E,k F A O,k D F T,k K A A,k D J L,k J O D,k F I R,k F Q B,k F Q G,k J B S,k I J L,k G Q O,k D L Q]), ([P M Q R,P L O Q,P R S T,P I L O,N J Q R,P F J K,P D E L,N K M T,P B E I,P Q R S],[k A A A,k A A B,k A A L,k F G E,k F I R,k F Q G,k D M S,k E B M,k G Q S,k G E B,k B M O,k J E Q,k I J T,k D Q F,k D J J,k J Q S]),
  ([P L O Q,P D E L,P R S T,P F J K,N J M Q,P I L O,N J Q R,P B E I,P Q R S,P D E I,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J E E,k J E B,k D M S,k E B L,k E B M,k A A F,k D A A,k A A K,k B K J,k F A E,k G G F,k B M O,k E G E,k F K F,k A B I,k F K G,k F B E,k K A D,k J M K,k J T A,k J Q S,k D J J,k I J T,k E M K,k J O M,k J R G,k D J O,k I L E]), ([N M Q R,P J K O,P R S T,P F J K,P D E L,N J M Q,N L O R,P G I K,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E D I,k J K I,k D M S,k A A F,k D A A,k A A K,k F A D,k G G F,k E G E,k F K B,k A B I,k F B E,k I G G,k E E B,k E E D,k I J T,k E M K,k J O M,k J R G,k D J O,k I L E]),
  ([N A B D,N J M Q,P F J K,P Q R S,P R S T,P G I K,N J Q R,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k E B M,k A A F,k A A O,k B S G,k B S J,k F R B,k E G E,k G F A,k B T D,k D O J,k K A E,k B Q E,k D Q E,k G J J,k K A F,k F Q G,k A T R,k I J T,k I G G,k E E B]), ([P M Q R,P A B D,P R S T,P F J K,P J K Q,P G L O,N E G I,P G J M,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A R T,k E T J,k F Q G,k D K T,k B E T,k A A F,k D A S,k D A A,k A A K,k F Q B,k F T L,k A O T,k B E S,k E G E,k A A S,k I J L,k D L A,k A T R,k F T O,k D I E,k D L Q,k F K F,k I J G,k I G G,k E J J,k G G D,k G O E,k E E B,k E I T,k J B S,k I J T,k I T E,k I T K,k D E T,k J J B,k J Q S,k D L O,k E E K,k G R J,k I G I,k D B R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N O R S,P E I L,N E F M,N F M R,N L O R],[k A A G,k E E K,k A A F,k I B D,k E G F,k A T S]), ([N J M Q,P Q R S,P R S T,P G J M,N E G I,P F J K,P J K Q,P G L O,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B S B,k A R T,k B K J,k D K T,k B E T,k D M S,k A A F,k D A S,k D D K,k B R T,k F Q B,k A O T,k B E S,k E D E,k E G E,k A D M,k F O I,k D L A,k B O K,k K A G,k K A I,k D J S,k E D I,k J K K,k J S R,k A F S,k F S G,k D G Q,k G G D,k G G F,k A F G,k A D B,k E S L,k D L Q,k D B E,k E S O,k I M T,k D J O,k B O M,k E S M,k K A J,k J M S,k D J J,k F L E,k I G J,k J Q D,k E S G]),
  ([P Q R S,P F J K,P R S T,P G J M,N E G I,N J M O,P J K Q,P G L O,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A R T,k K A K,k A Q S,k D K T,k B E T,k D I R,k E B L,k D A S,k D A A,k D D K,k A A K,k F A E,k A R S,k A S J,k F Q I,k A Q A,k A O T,k F J L,k B E S,k F G S,k A D M,k A B I,k A Q M,k F L O,k E D F,k D L A,k D L Q,k F M L,k J R G,k F K B,k A J F,k J M K,k J O M,k A J G,k D Q F,k E E K,k D J O,k A E E,k I M T,k E M O,k E S O,k A I T,k G O I,k A D A,k F T F,k I B J,k G J T,k D B E,k B S J,k G G G,k F R O,k F T D,k D O G,k D D F,k G R O]), ([P I L O,N D F M,N J K O,P L O Q,N J M Q],[k A A A,k A A B,k A A I,k A A L,k J E E,k D M T,k D D K,k B F B,k G G F,k A D M,k D B E,k G G I,k I B G]),
  ([P F J K,P G J M,N L O S,N K Q R,P R S T,N E G I,N J M O,P G L O,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D K T,k E D B,k B E T,k D A S,k D A A,k D D K,k A A K,k A O T,k F A E,k F O I,k K A L,k B E S,k A D M,k A B I,k D Q D,k E E F,k E F S,k E G L,k D L A,k G F B,k F K B,k I J G,k A M T,k E F O,k D B J,k E M J,k F L L,k G G D,k G M J,k D L Q,k F L E,k D J K,k K A M,k E E M,k J T J,k J T M,k B S G,k F S G]), ([P D F J,P F J O,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A I K,k D S F,k A A F,k F A O,k E G E,k E D M,k F B E,k I G F]),
  ([N E L O,N I K Q,P D E G,P F J K,P Q S T,P I L O,N K M R,P K O S,P G L O,N J M Q,N O R S,N L O S],[k A A A,k A A J,k D Q F,k D Q I,k D Q E,k J E S,k J O R,k J B E,k J E B,k J T T]), ([P G J M,P M R T,N E G I,P F J K,P Q S T,P R S T,N L O S,N J M O,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k K A O,k B E T,k A A K,k K A A,k B E S,k E G L,k D L A,k J Q T,k F K F]),
  ([P M Q R,N J M Q,P R S T,P G L O,P F J K,N J M O,N E G I,P Q S T,N L O S,P F I O,P D F M,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D K T,k B E T,k D A S,k B Q O,k A I E,k A A K,k F B G,k E T K,k B E S,k G E T,k F B F,k A I F,k A G Q,k D L A,k I G F,k I G I,k A I L,k F K D,k F K F,k I G G,k I J G,k E D M,k A L T,k J T S,k E E B,k D B E,k I J T,k A K F,k D J J,k D J K,k G J I,k A I M,k J Q S,k D O Q,k D G R,k K A R,k I J K,k A R J,k G J J,k D L K,k B S J,k E I R,k E I T,k I S I,k I T D,k K A S,k D L O,k A J I,k J B E,k E G L,k E T J,k I T K,k F T L,k F T S,k G R J,k F R M,k D B R]), ([N J M Q,P I L O,P F J K,P R S T,N E G I,N J M O,P G L O,P Q S T,P F I O,P D F M,N L O S],[k A A L,k K A T,k D J S,k D T T,k A K E,k K A O,k J K G,k B O I]),
  ([P J M Q,N I K O,P F J K,P R S T,N K M Q,N J M O,P D J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k D S F,k E B L,k D A A,k D D K,k F J L,k E O J,k E O L,k F T F,k E J T,k E D F,k E F O,k J M K,k B S J,k J R G,k E S O,k D Q F,k E E D,k G J J,k I O D]), ([P D F M,P G L O,P R S T,N E G I,N J M O,P Q S T,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A I I,k J T S,k B E T,k D Q S,k E F E,k A A K,k K A B,k K A Q,k B E S,k A Q T,k F B E,k D F T,k D L A,k F K B,k I G G,k K B B,k K B A,k A R F,k D O J,k E E J,k A Q D,k G F A,k I J Q,k B S G,k E I Q]),
  ([P K Q R,N J M Q,N D F M,N E G I,P F J K,P R S T,P G L O,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k D K T,k B E T,k D A S,k A A K,k A O T,k B E S,k D L A,k F K D,k F K F,k J Q T,k E G L,k J B E,k G G D,k K A A,k D L Q,k J O S,k F L F,k D J M]), ([N J M Q,N D F M,P G L O,N J M O,P F J K,P Q S T,N L O S,P R S T,N E G I],[k A A A,k A A B,k A A I,k A A J,k A A L,k K B E,k B E T,k D A S,k A A K,k K A O,k B E S,k G E T,k J B E,k D L A,k E E J,k J B B,k J A L,k D O E,k A L T,k G G G,k D B E]),
  ([P Q R S,N E I K,P R S T,P G I K,P J M Q,N J M O,P F J M,P B D G,P D G J,N D J M,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k F Q T,k A S L,k E B L,k A A K,k F Q B,k F K B,k J M K,k D Q F,k G J T,k B S J,k E J K,k J S F,k J B R,k J O M,k D O G]), ([P I L O,N D J M,N J M O,N L O S,N K Q R,P F J M,P J M Q,P R S T,P G I K,N D F M,N E J M,N G J M],[k A A G,k A A I,k A A L,k I B J,k D I F,k J A K,k J A L,k A A K,k D B E,k F K B,k F K F,k G G K,k G G G,k D B R,k D O B,k D O D,k J Q S,k K B G,k E F O,k E R Q,k F O Q,k F R M,k J Q F,k B S J,k D Q I,k G J T])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P M Q R,P K O Q,N G K L,P A B D,N E G K,P D G J,N K Q R,P O S T,P J M Q,P F J M,P G I M],[k A A M,k E R Q,k F O Q,k I O G,k F R M,k J Q F,k E J A,k D B T,k D M A,k G O M]), ([N K Q R,P G L O,P F J M,P R S T,N E G I,N J M O,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k J T S,k K B D,k B E T,k E B L,k D A S,k D D K,k A A K,k K A B,k K A Q,k B E S,k A D M,k D F T,k D L A,k G F B,k K A O,k K B F,k B B F,k F K B,k A M T,k D I F,k D T S,k J A K,k J A M,k F O R,k B B E,k D B J,k E E B,k K B B,k D K D,k G G E,k A G F,k A F T,k K B I,k D O J,k E E M,k G F A,k B S G,k K B J,k J M K,k E E K,k F Q F,k J M S,k J R G,k D L T,k J S F,k G I S,k D B T]),
  ([P G L O,N E G I,P F J M,P R S T,N J M O,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k J T S,k K B D,k K B K,k D K T,k B E T,k E B L,k D A S,k D A A,k D D K,k A A K,k K A B,k K A Q,k B O O,k A O T,k B E S,k A D M,k D F T,k B O Q,k D L A,k A B E,k K B E,k B B F,k F K B,k F K D,k F K E,k F K F,k F K G,k F K J,k G G K,k F O R,k B B E,k B K K,k B O I,k J Q T,k K B B,k B O L,k G G E,k E R L,k F L F,k F O G,k E R B,k F L L,k E G L,k D O F,k D M D,k D I E,k J A M,k G G G,k B S G,k D B E,k F R M,k I B J,k D B T,k E E M,k G K A,k D M A,k J O L,k J S J]), ([N G J M,P D G L,P M Q R,P R S T,N L Q R,N B D G,P J K Q,N J M Q,N E G I,P L O S,N J M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k J D J,k D K T,k B E T,k E B O,k D A S,k D D K,k A A K,k E A T,k J B A,k B E S,k G E T,k B F R,k D L A,k D L G,k F K F,k B A K,k J Q Q,k J E E,k D M M,k D L D,k G F E,k I F A,k J B D,k B S L,k A R T,k E E O,k E T J,k F Q B,k F T M,k G S T]),
  ([N B D G,N E G I,P R S T,P Q S T,N J M Q,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k D D B,k B E T,k E B L,k E B M,k E B O,k D A S,k D A A,k D D K,k A A K,k B E S,k B D T,k G E T,k D L A,k D D A,k D A I,k D M G,k D M I,k D M J,k F K B,k F K D,k F K E,k F K F,k A J F,k J M K,k J M Q,k J M T,k J O T,k J Q O,k J Q Q,k D L Q,k D M L,k D M M,k G M E,k G M O,k A B L,k E O O,k E Q F,k I A A,k K B M,k E R A,k F S K,k J L R,k E S L,k I J G,k J G G,k D L D,k G F E,k I F A,k I J I,k B S L,k A R T,k E E O,k E T J,k F Q B,k F T M,k G S T]), ([P A B D,P G J M,P R S T,P L O S,N E G I,P M R T,P L O Q,P M Q R,P Q S T,P B D G,P F J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k E J J,k D K T,k E B L,k E I F,k D I E,k A O T,k D F T,k K A A,k D J L,k J O D,k I J L,k F Q G]),
  ([N K Q R,P I L Q,P L O R,N E G I,P R S T,P L O S],[k A A A,k A A B,k A A G,k A A L,k B E T,k E B L,k A A K,k B E S,k J O D,k D L A,k F K B,k J M K,k F Q G,k I J G,k I J I,k J E S,k D L D]), ([P G J M,P L O S,P Q S T,N E G I,P F J M,P D E L,P M R T,P L O Q,P R S T,P L O R,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B E T,k E B L,k E B M,k A A K,k B E S,k D L A,k F B O,k F K B,k F K F,k J M K,k J Q O,k K B Q,k B S G,k G F A,k D O M,k K B R,k F K J,k J Q T,k K A A,k J T I,k D F T,k I F A,k F A M,k D I A,k J L R,k J G G]),
  ([N E G I,P F J M,N J M O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K B L,k B E T,k E B L,k E B M,k D A S,k A A K,k E A T,k B E S,k G E T,k D L A,k A M K,k D M G,k D M I,k D M J,k B B F,k F K B,k F K D,k F K F,k A M J,k J M K,k J M Q,k J M T,k J O O,k J Q O,k D B K,k F O R,k F O S,k D M L,k K B O,k F B O,k K B S,k B A K,k D I F,k J B O,k J E E,k D I A,k I F A,k J B D,k D O L,k E E O,k G F A,k E T J,k J Q T,k B S G,k D J L,k F R M,k F T R]), ([P L O S,P G L R,N F J Q,N J M T,P R S T,N I Q S,N G I Q,N K Q R],[k A A A,k A A B,k A A G,k A A M,k J D I,k D S F,k E B L,k E T K,k J O D,k D F J,k J M B,k I L A]),
  ([P B D G,N K Q R,P R S T,P E G I,P Q S T,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E D B,k B E T,k D S F,k E B O,k A A F,k A D I,k A D J,k A K D,k A A K,k A D G,k B E S,k E T K,k E G E,k A E M,k F E L,k G A A,k G E J,k G E M,k G E T,k G F J,k A E L,k G F A,k E I F,k F A E,k F A J,k F A M,k G A K,k D S O,k B A T,k A E B,k B S J,k D K K,k E D I,k E D J,k J I J,k J I L,k D F F,k F E D,k J Q Q,k A K M,k G Q L,k G Q M,k D M M,k G K K,k K D A,k D T O,k D O J,k J I K,k J E E,k D Q E,k E G L,k F G E,k J M B,k A F D,k G D S,k I K T,k G J E,k J E D,k E A J,k J Q D,k G B S,k D I L]), ([N A B D,N B M Q,P Q R S,P R S T,P F J M,N K Q R,P E G I,N B D G],[k A A A,k A A B,k A A I,k A A L,k A A M,k B S M,k D S F,k E B M,k E B O,k B S E,k B S F,k A A K,k F R B,k G E S,k F G I,k G E J,k G E T,k D K S,k F A M,k G D Q,k G D R,k J I J,k J M B,k A G M,k J Q Q,k I L A,k D M M]),
  ([P G L O,P K R S,P R S T,N F M T,N F M Q,P F J K,N E F J,P E G L,P D G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k I A S,k D S F,k A A F,k G J L,k E G E,k I J T,k A T R,k J Q D,k I G F,k I T G,k E D M]), ([N G I K,N F M Q,P F J K,P R S T,N L O R,N E F J,P E G L,P D G L,P A B D,P D I K,N I K R,N K Q R],[k A A A,k A A B,k A A J,k A A L,k A A M,k A J B,k D S R,k D S O,k A Q S,k A A K,k G F F,k G L J,k E I T,k I T B,k K D E,k B D S,k E B A,k E A J,k J Q S,k I J T,k D J J]),
  ([P M Q R,P Q R S,P E G I,N K Q R,P I L O,P R S T,P F J M,N B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E T J,k F G E,k F J J,k F Q G,k E D B,k B E T,k D I R,k D S F,k E B O,k A A F,k D A A,k D D K,k A A K,k K D D,k B E S,k I D O,k E G E,k A D M,k A A S,k E I F,k F T M,k A D E,k A O O,k F T O,k A F E,k D F T,k G E J,k F S S,k I B L,k A R T,k F T R,k D B A,k D B R,k F Q B,k F R O,k F R S,k G S O,k J E Q,k D D F,k A O F,k G T A,k D B Q,k A G D,k I E M,k B T Q,k K D F,k F I L,k G K G,k J Q Q,k E E B,k D E R,k I J T,k D E T,k G B Q,k J Q S,k E B A]), ([P G I K,N M Q R,P R S T,P F J M,P D G I,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E B L,k D D K,k G E M,k A A K,k A D G,k A D M,k B S F,k D B A,k E O A,k F I K,k F I L,k G G K,k G E S,k E I F,k J M K,k E I O,k E I Q,k E I T,k A K S,k A F E,k D F T,k I G G,k I L I,k I L M,k E E B,k B T Q,k D J O,k I J T,k K D E,k D J J,k E B A,k J Q S])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N F M Q,P D G L,N G I K,P R S T,P F J K,P E G L,P A B D,N K Q R,N M Q R,P F L O],[k A A A,k A A B,k A A I,k A A M,k I L R,k A Q S,k E D B,k B E T,k D I R,k A D F,k I L K,k A R T,k B E S,k F E F,k A S J,k K D F,k E D I,k D D F,k E J M]), ([P O R S,P K O Q,P A B D,N E I K,N M Q S,P F J M,P J M Q,P F I K,P M O R,P R S T],[k A A A,k A A B,k A A L,k A A M,k A S L,k F Q F,k J R G,k B E T,k D I R,k A A K,k A S J,k E R S,k B E S,k F M Q,k E I Q,k F R O,k J M S,k D D F,k D O B,k G J A]),
  ([N G L O,P F J K,P Q R S,P R S T,N J M O,P Q S T,P F J M,N K Q R,N L O S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K B T,k D I O,k D M I,k E B D,k A Q S,k E D B,k B E T,k D I R,k D M S,k D S F,k E B M,k E A T,k D D K,k A A K,k A D G,k K D B,k G E T,k A R T,k B E S,k E D E,k B M O,k A D L,k A D M,k G E S,k B S F,k F Q B,k F F E,k D K R,k A M T,k D B J,k A F R,k I A K,k A J E,k D S T,k K D G,k K D I,k K D J,k E I Q,k G G J,k E D F,k E D I,k E J T,k F O R,k G J R,k A O B,k D B L,k A F T,k I B J,k D B E,k G G G,k D A J,k K D K,k E B A,k J E K,k J E Q,k E J O,k F T B,k G O F,k D D F,k E Q G,k E J D,k G K D,k I A B,k I T R,k D O D,k J O R]), ([P F J K,P Q R S,N K Q R,N J M O,P R S T,P Q S T,P F J M,N L O S],[k A A A,k A A B,k A A I,k A A L,k A A M,k K B T,k K D L,k E D B,k D S F,k D D K,k A D G,k K D B,k F A E,k A D M,k G E S,k G E J,k G F B,k D K R,k B S F,k D B A,k A M T,k A K S,k I B I,k D B J,k A G A,k A F R,k A F T,k I A K,k E J T,k D B R,k D S T,k K D G,k E D I,k K D I,k E M T,k G G J,k E I Q,k I L I,k K D J,k B T Q]),
  ([P Q R S,N L O S,N K Q R,N J M O,P R S T,P Q S T,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A M,k K B T,k K D M,k D S F,k K D B,k D F T,k I F A,k E I F,k F A J,k D S T,k B S F,k K D G,k F G I,k E D I]), ([N M Q R,N L O S,P F J M,P Q S T,N J M O,N Q R S,P R S T,P D G I],[k A A A,k A A B,k A A I,k A A L,k A A M,k B R G,k E F F,k E F O,k K B T,k B E T,k D I R,k D S F,k D D K,k A A K,k B R E,k F A J,k K D I,k B E S,k F I J,k A D M,k A I A,k D F T,k G E J,k B F A,k E D L,k D F R,k B S F,k D B A,k E R E,k E J T,k F R O,k G J R,k D D F,k A O B,k G K D,k G O R,k D B L,k D S M,k E J A,k E J D,k A F T,k I O B,k I T R,k I B I,k J O R,k E B D]),
  ([P J M Q,N G I K,N K Q R,P K O Q,N L O S,P A B D,P E G L,N J M O,P F J M,P M Q R],[k A A A,k A A B,k A A I,k A A L,k E R Q,k F O Q,k B E T,k D I R,k D A A,k D D K,k B E S,k F R O,k E O J,k A D L,k D D F,k F F G,k G K D,k I B I,k D S M,k E B D,k J Q F]), ([N G I K,P F J Q,N K Q R,N L O S,N Q R S,P A B D,P M Q R,P D G I,P E G I,N J M O,P F J M],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k E A O,k B A I,k B E T,k D I R,k D S F,k E F S,k E G L,k D D K,k G F E,k A A Q,k A D G,k E I F,k B D B,k B E S,k E J I,k D S T,k G E S,k G E J,k B D A,k D E K,k D B A,k D B T,k A K S,k K D R,k G M M,k J E E,k A E G,k E J M,k G B A,k G G J,k E K L,k D D F,k E K T,k E I T,k G Q T,k G R A,k I J Q,k E D Q,k D S M,k E B D,k I T I,k J Q F]),
  ([P G I K,P M Q R,P I K Q,P E G I],[k A A G,k A A I,k A A L,k A A M,k I J G,k A A K,k A D F,k I A M,k F E I]), ([P A B D,N L O S,N K Q R,P D G K,N Q R S,P M Q R,P D G I,P E G I,N J M O,P F J M],[k A A M,k E A O,k E E F,k E I F,k K D T,k G K S,k K D S]),
  ([N L O S,N K Q R,P F J M,N J M O,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K B T,k K D O,k B E T,k D M S,k D S F,k D D K,k K D B,k E G L,k E D E,k A L M,k A D L,k F J E,k F F E,k B D A,k A M T,k D B T,k D B J,k A F R,k I A K,k D B R,k D S T,k K D Q,k K E A,k B S F,k F G I,k G E J,k J E E,k F A J]), ([N A B D,P Q R S,P F J M,P R S T,P E G I,N K Q R,N B D G],[k A A A,k A A B,k A A I,k A A M,k K D D,k D S F,k B S F,k F G E,k F G I,k G E J,k E D I,k F A J]),
  ([N J M Q,N M Q R,P L O S,P E G I,P R S T,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k D T T,k E D I,k B K I,k B K J,k B E T,k D E S,k D Q S,k D S F,k E B L,k E B O,k B D E,k B E S,k G A J,k E T L,k F G I,k I A L,k J M K,k D F R,k B S F,k A F G,k B Q K,k A Q A,k E I T,k J Q Q,k I T A]), ([P J M Q,P L O S,P F J M,P R S T,P A B D,N J M O,P F J Q,P Q S T],[k A A A,k A A B,k A A L,k A A M,k A S J,k F O R,k K B T,k B E T,k D I R,k D Q S,k D S F,k E B L,k E B O,k A A K,k E I F,k E I Q,k B E S,k E I D,k F J A,k J M Q,k D F T,k D F R,k B F A,k E D F,k F J B,k F M Q,k E R E,k B B B,k J R G,k F R O,k B Q L,k D D F,k E O B,k G O R,k E J A,k E J D,k I O B,k I T O,k J M T,k J Q Q,k F O S,k I T T,k D T F,k J E K,k G R G,k B T S]),
  ([N K Q R,P F J M,P R S T,N J M O,P Q S T],[k A A A,k A A B,k A A I,k A A L,k A A M,k K B T,k K E B,k E D B,k B E T,k D I R,k D Q S,k E B L,k E B O,k D D K,k A A K,k K D B,k B E S,k J O D,k B M S,k A D M,k K E D,k G F B,k E I D,k E I F,k A M T,k D F R,k D F T,k D B J,k A R T,k A F R,k F Q B,k K E F,k I A K,k K E E,k D T B,k E T J,k F Q G,k K D G,k F T M,k F T R,k F R O,k D D G,k G L K,k G T B,k E I T,k D T F,k I T B,k J Q Q]), ([P Q R S,N I L O,P A B D,P F J K,N G I L,P K Q R,P R S T],[k A A A,k A A B,k A A L,k F Q D,k F Q L,k J Q T,k D I R,k E B M,k A I E,k A A K,k F R B,k B I F,k D T B,k D J G,k G L B,k E R G,k D D G,k F R O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N I L O,P M Q S,N G I L,P Q S T,P A B D,P K Q R,P F J K,P E G O,N J M Q,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k D E M,k K E I,k D S F,k D D K,k E B G,k G A B,k I D F,k G F B,k A G A,k A M T,k A F T,k D B J,k F S G,k A F R,k E S L,k I D B,k I B R,k I M M,k A F G,k E I R]), ([P L O S,N J M Q,P D G I,P K Q R,P F J K,P A B D,N G I L,P Q S T,P E G O,P R S T,N K M Q],[k A A A,k A A B,k A A M,k J R L,k D S F,k E B L,k B Q J,k J M Q,k K E J,k J E B,k J E E,k I M M,k G G J,k E I R]),
  ([N Q R S,N J M Q,P D G I,P K Q R,P F J K,P A B D,P I L O,P E G O],[k A A A,k A A B,k A A J,k A A M,k D S F,k E G L,k J E B,k J E E,k I M M,k G G J,k E I R]), ([N J M Q,N K M Q,P K Q R,P F J K,P D G I,P A B D,P E G O,N G I L,P Q S T,P R S T,P E G L],[k A A A,k A A I,k A A J,k A A L,k A A M,k K E K,k B O O,k A I E,k A A Q,k A D F,k D S T,k B O Q,k D G I,k A A T,k K E L,k F O F,k F Q D,k J Q T,k J E B,k A T O,k E Q Q,k E A T,k I B A]),
  ([P M Q R,P A B D,P F J M,N J M O,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K B T,k K E G,k B E T,k D I R,k D Q S,k D S F,k E F E,k D A A,k D D K,k A A K,k E I F,k B E S,k E I D,k A A S,k A D L,k A D M,k D F T,k G E J,k D F R,k A B A,k G F B,k A D J,k D B A,k D B B,k F M M,k F M O,k A M T,k D J F,k D B J,k A F R,k I A K,k D B R,k K E M,k A S L,k B K G,k E J T,k E R B,k E R Q,k K E F,k F O I,k G G T,k I B I,k F R O,k D S Q,k E B D,k D D F,k G K D,k G T Q,k D S M,k E J F,k J O L,k J A B]), ([P A B D,P F J M,P Q S T,N J M O,P R S T],[k A A A,k A A B,k A A L,k A A M,k K B T,k K E G,k K E O,k B E T,k D Q S,k A A K,k B O I,k B E S,k E I D,k B O J,k F J D,k D F R,k B I F,k J E A,k D G T,k I I R,k F M S,k B K J,k K D Q,k K E F]),
  ([P F J M,N J M O,P R S T,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K B T,k K E G,k K E Q,k D S F,k A A K,k B S F,k B S K,k F G I,k F G Q,k G E J,k F A K,k F A M,k J E J,k J I J,k D S Q,k J Q T,k J L R,k D Q M,k G M D]), ([N J M Q,P E O Q,P K Q R,N F J M,N A B D,N G J M,P L O Q,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J B E,k I G S,k B E T,k D S F,k B S F,k B S K,k A A K,k B E S,k E T K,k G E T,k G M D,k I F E,k A G T,k D F J,k D A I,k D L A,k A G S,k I G R,k F R L,k B S O,k G L Q,k E L J,k G A G]),
  ([N K M Q,P L O S,P K Q R,P E G I,N A B D,P D F J,P J M Q,P Q S T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E F O,k E B R,k B E T,k D S F,k E B L,k B S F,k B S K,k D Q M,k E G L,k B S T,k A A K,k B E S,k E T K,k J M Q,k F G O,k G E T,k F D R,k F G B,k J M F,k J K A,k G G O,k A E S,k F A T,k J A R,k D A I,k D F J,k F R E,k G A I,k G B G,k G M A,k G L S,k J J Q,k I M B,k D M L,k D F R,k I G L,k G B D]), ([P L O S,N Q R S,N K M O,P K Q R,P Q S T,P F G K,P E G I,N A B D,P D F J,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K E T,k D S F,k A A F,k A A O,k B S F,k A A K,k E T K,k F G K,k F G L,k F G O,k G E T,k B I F,k E D Q,k J E T,k B T B,k D M F,k J J M,k F A Q,k E G I,k I I L,k I I O,k D L R,k D F J,k F F D,k J D M]),
  ([N O S T,N D I K,P Q S T,N I J Q,P D E L,P L O Q,N L O S,N G K O],[k A A B,k A A L,k D Q I,k E A M,k D A A,k G J E,k G Q G,k J F M,k E O T]), ([N Q R S,P K Q R,P D F J,N G K O,P M O S,P Q S T,N A B D,N K M O,N F J M,N G J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B E T,k D S F,k A A O,k B S E,k B S F,k B S G,k B S J,k B S K,k D Q M,k E B G,k E G L,k D A A,k A A K,k B E S,k E T K,k G E S,k G E T,k G F A,k G M D,k K E S,k I F E,k D F G,k B T B,k B L E,k D L A,k B L D,k F E M,k F E O,k F E R,k K F A,k F A Q,k D K R,k D M I,k D O J,k F B D,k I I Q,k J A O,k I I T,k B T K,k J J L,k J J M,k A I B,k B S R,k F D J,k K F B,k J R E,k E O J,k J E T,k G G O,k J B F,k J A R,k G G Q,k D M A,k D M D,k J O L,k I L S,k J I Q,k E M G]),
  ([P K Q R,N A B D,P R S T,P D F J,N G K O,P M O S,P Q S T,N F J K,N K M O,N F J M,N G J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F D,k D R G,k D S F,k B S F,k B S J,k E A J,k A A K,k F Q L,k F Q Q,k F R B,k E T K,k G E T,k I F E,k B K T,k D M K,k G J J,k I G M,k D Q E,k D F J,k J A O]), ([P O R S,N K M Q,P Q S T,N G K O,P L O Q,P G L O,P D E G,P E G I,P J M Q,P M O R,P R S T],[k A A A,k A A B,k A A L,k J R L,k J B F,k J R G,k D S F,k D A A,k B R O,k F G O,k E O L,k F Q T,k G G O,k G G Q,k D T J,k D L T,k J K A,k J M S]),
  ([N K M Q,P B D I,P D E L,P Q R S,P R S T,P L O Q,N J M O,P Q S T,P G L O,P D E G],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E R,k B E T,k D S F,k E B L,k D A A,k A A K,k D R I,k I F M,k B E S,k E T K,k I F D,k I F E,k B B K,k B B L,k D L A,k B A T,k J E E,k F G K,k D F F,k F Q T,k I F O,k J M K,k K F F,k D Q F,k E A K,k G J T,k G Q G,k E O L,k F S T,k E O R,k J O M,k E M D,k J E O,k D S R,k G J E,k G E G]), ([N J Q R,N D I K,P D E L,N O R S,N I J Q,P K O R,P I L O],[k J E O,k J E Q,k G J E,k D Q F])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P G L O,P L O Q,P Q R S,P R S T,N J M O,P Q S T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K E R,k B E T,k D S F,k A A O,k B S F,k B S J,k D A A,k A A K,k D R I,k I F M,k I F Q,k B E S,k E T K,k F I A,k I F E,k B B K,k B B L,k A Q D,k A G O,k B T B,k D L A,k B A T,k A I B,k F E M,k F E R,k D F F,k B S R,k J K F,k I F O,k K F G,k F D G,k J J I,k J R G,k E A K,k K F I,k E O R,k G Q B,k G Q G,k J B K,k D Q F]), ([P J Q R,P F G L,N I Q R,N E G L,N M Q T,P R S T,P K M Q,P Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k F G D,k F Q B,k B E T,k A A F,k A A K,k B E S,k D M F,k I I R,k I I O,k D F R,k J R B,k G D F,k D M M,k I K G]),
  ([N F J Q,N M Q T,N E G L,P R S T,P F G L,N J Q R],[k A A G,k I L A,k A A F,k D M M,k D M F,k J R B,k I I O]), ([N G L O,P Q R S,N F J M,P R S T,N I J Q,P D F J,N E G L,N I J T,P G L Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D A I,k D M G,k D M I,k J K F,k D S F,k E B L,k E B O,k A A K,k A D F,k E T K,k I F D,k F E E,k D F J,k B F A,k A B M,k I G R,k A R M,k F Q T,k D K K,k J M K,k J J I,k K F K,k J E M,k K F L,k J M T,k E Q L,k J I M,k J M D,k J Q Q,k I K J,k D M M]),
  ([N M Q T,N J Q R,P R S T,P B D I,P D E L,P I L O,N I J Q,N G I K,P Q R S,N G K O,P D J M,P M O R,N I J M],[k A A B,k A A L,k J R G,k E D K,k D A A,k A A K,k E A K,k F S T,k K F I,k E M D,k F D G,k G E G,k J O M,k D S R]), ([N J M Q,P B D I,P I K Q,P Q R S,P R S T,P E L O,P D E L,N I J M,P K O Q],[k E D I,k J E D,k F G E,k G J E,k G D S]),
  ([P Q R S,N A B D,P R S T,N J M O,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K E R,k B E T,k D Q S,k D S F,k E B M,k A A F,k A A O,k B S E,k B S F,k B S J,k D A A,k A A K,k D G B,k D K L,k D R I,k D R J,k I F M,k B E S,k A O S,k E T K,k I F D,k F R B,k E D D,k G E T,k I F E,k G E L,k B A L,k J D T,k I F G,k B T B,k D M K,k D L A,k B D O,k B D A,k F E M,k F E R,k D F L,k D F F,k K F M,k A Q J,k I F O,k B B L,k I F Q,k K F J,k E A J,k K F E,k I F S,k A G O,k D Q E,k D S O,k A I B,k G J T,k B S R,k K F Q,k A K K,k E O L,k E O R,k K F O]), ([P D I K,N M Q S,P E G I,P D E G,P B D I,P J M Q,N Q R S],[k A A B,k A A L,k D A A,k A A K,k A J R,k F D G,k E F O,k E O J,k F D L,k G G O,k D T K]),
  ([N K M Q,N M Q T,P D E G,P J M Q,N G K O,P O S T,N M Q S,N Q R S],[k A A B,k A A L,k E A G,k J O L,k E F O,k D A A,k D M A,k E O J,k G G Q]), ([N M Q T,P G K Q,P D E G,N K M O,P M O S,P F G K,N F J Q,P J M Q,N G K O,N Q R S,P Q S T,P D E L,N L O S,P E G I,P B D I],[k A A A,k A A B,k A A J,k A A L,k D R M,k B R K,k D I R,k D S F,k E G L,k D A A,k A A K,k K F S,k F D D,k F G L,k K F B,k K F T,k I I L,k J E T,k D L R,k J R E,k G Q D,k E O S]),
  ([N A B D,N J M O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K E R,k K F R,k B E T,k D Q S,k D S F,k E B L,k A A F,k A A O,k B S E,k B S F,k B S G,k B S J,k D A A,k A A K,k D G B,k D R J,k I F M,k E G L,k B E S,k A O S,k E T K,k I F D,k E D D,k G E S,k G E T,k G F A,k I F E,k B A L,k J D T,k I F G,k B T B,k D L A,k B D O,k B D A,k F E M,k F E R,k D F L,k D F F,k E D Q,k A Q J,k I F O,k F A Q,k K F D,k E A O,k J O D,k I G Q,k D K R,k D M I,k D O J,k F B D,k I F S,k A I B,k B S R,k K G A,k E O L,k J J I,k G G O,k G J T,k B E B,k E F O,k J A R,k D Q I,k G G Q,k J J T,k D M A,k J Q F]), ([P D E G,P J M Q,N F J T,P Q S T,P A B D,N B D G,N I M Q,P L O Q,P E G I],[k A A A,k A A B,k A A L,k A A M,k B E T,k D Q S,k E B M,k D D K,k G E T,k A A K,k B E S,k E I D,k E J T,k D F R,k G G O,k I S J,k D T K,k J A R,k J Q O,k E T F,k I S R,k D D B,k D M L,k F S L,k G L G]),
  ([P J M Q,P M Q R,P A B D,P D G K,N F J T,P K O S,N Q R S,N F J R,N G I K,P Q S T,N E F K,N J M O,N I M Q],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k I M E,k A J D,k B E T,k D Q S,k D S F,k E B L,k D A Q,k E B G,k E G L,k D D K,k B E S,k E I D,k E J I,k I F T,k G E S,k A D L,k D L A,k D F R,k A L F,k F F G,k K G D,k D B J,k D B A,k D B B,k I B I,k I B Q,k I S M,k D S Q,k I M B,k D Q D,k J O D,k E B D,k J Q F,k E T E,k I S Q,k F S L,k G L E]), ([N Q R S,N F J M,P A B D,P Q S T,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D G B,k B E T,k D Q S,k D S F,k E B L,k E B M,k E G L,k A A K,k A A Q,k A D G,k E I E,k E I I,k E I J,k E I L,k B E S,k E I D,k I F D,k I F T,k I F E,k G E S,k I F A,k D F R,k D G T,k A L F,k B A T,k A R D,k E K Q,k I F R,k I I R,k I S J,k E J I,k D B J,k A R B,k D S M,k E F O,k J Q O,k D B T,k E I M,k I M D,k D T D,k A F F,k K G E,k I I A,k J E E,k D E A]),
  ([N J M O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K E R,k K G B,k B E T,k D Q S,k D S F,k E B L,k A A F,k D D K,k A A K,k A D G,k D G B,k K G F,k B E S,k A O S,k E I D,k I F T,k E D D,k I F E,k G E S,k E I I,k E I L,k D F R,k I F G,k D G T,k D L A,k A L F,k I S T,k A Q A,k A R D,k I F R,k I I R,k I S J,k B D A,k E J I,k D B J,k D S L,k J Q T,k D B T,k J Q S,k D S O,k I G T,k E J T,k F Q T,k D K B,k E A E,k J M K,k A G F,k E B A,k A F T,k I B I,k D B A,k G G O,k G G Q,k D T J,k I S K,k J O M,k D M E,k G R K,k I K T,k F T G,k E T I]), ([P E G I,N E G K,P Q R S,P R S T,P A B D,N K M Q,N G K L,P I M Q,P D E G,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A M,k A M E,k F Q M,k A F M,k D Q S,k D S F,k E I B,k A M D,k D Q A,k A F L,k E I D,k G E J,k D F F,k D B J,k E J I,k E I I,k E I L,k G F L,k D B T,k I S T,k I S K,k J O M,k D M E,k G R K,k I K T,k F T G,k E T I])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N K M Q,P D E G,P Q R S,P R S T,P A B D,P I M Q,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B I E,k F Q M,k B E T,k D Q S,k D S F,k A A F,k D D K,k G E T,k A A K,k E A E,k B E S,k A O S,k F J K,k E G E,k A D L,k E J S,k D M F,k E D I,k F L K,k F F F,k G G Q,k B L J,k B D D,k B D K,k E K E,k D I E,k B D A,k K G I,k D L A,k B B D,k I F E,k I I G,k F K Q,k F K S,k A S G,k E R O,k F Q B,k J O M,k F R M,k D M E,k D B T,k G S L,k G S S,k F Q A,k F T E,k E E R,k E S O,k I O F]), ([P D E G,P I M Q,P Q R S,P R S T,P A B D,P J M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K G J,k B E T,k D Q S,k D S F,k A A K,k B E S,k E I D,k F K B,k D F R,k D L A,k I I R,k G E J,k E I I]),
  ([P K M Q,N G I K,P R S T,P J M O,P A B D,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k F R D,k B E T,k D I R,k D Q S,k D S F,k A A F,k D D K,k A A K,k B E S,k E I D,k F J K,k E G E,k D F R,k B F A,k E D I,k A R D,k F M M,k I I R,k B K F,k B L J,k A R B,k E I I,k E K E,k D F T,k A R L,k A R Q,k E R E,k F R O,k D D F,k G O R,k E J A,k E J D,k I O F,k I T Q,k E F M,k J O I,k F Q A,k D S R,k G S M]), ([P I K R,P F J M,P J M O,P Q R S,P R S T,P A B D,P F J O,N J Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k K A Q,k B E T,k D I R,k D Q S,k A A F,k D D K,k A A K,k D F T,k B E S,k E G E,k A Q R,k B L K,k E R O,k F M M,k B L J,k F R O,k E K E,k D D F,k G S M,k G T A,k F Q A,k F T E,k E F M,k E S O,k I O F]),
  ([P F J Q,P I M Q,P A B D,P J M O,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k F Q B,k K G K,k B E T,k D I R,k D Q S,k D S F,k A A F,k D D K,k A A K,k E I I,k D A S,k B E S,k E I D,k F J K,k E G E,k A D L,k D F T,k D F R,k B F A,k F F F,k F M M,k A R M,k B K F,k I A O,k A S G,k E R O,k F O L,k K G M,k F R O,k D S R,k D D F,k F O J,k J O I,k J Q D,k B L B,k I T Q,k D S L,k E J D,k G O S]), ([P I M Q,P A B D,P Q R S,P R S T,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k F Q M,k K G K,k K G O,k B E T,k D Q S,k D S F,k E B L,k A A F,k D D K,k A A K,k A A Q,k A D F,k D B A,k I I I,k B E S,k E I D,k F J K,k E G E,k A D M,k A A T,k B B F,k D F R,k B F A,k B J L,k I J D,k G F B,k K G L,k A R D,k E Q I,k I I J,k A R M,k A M T,k D K B,k J M K,k I J A,k D F T,k D B J,k D T G,k E I L,k A G F,k F Q S,k I S K,k I S T,k D T Q,k E B A,k J O M,k I A R,k I B E,k D S R,k I L D,k A F Q,k E T I,k E J R,k F T G,k D D F,k G R L]),
  ([P M O R,N D F M,P D G L,N L O R,N F M R,P J M O,P R S T],[k A T S,k F Q S,k G I T,k E B A]), ([P J Q R,N F J T,N G I K,P R S T,N L O R,P J M O,N K M S,P A B D,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D S K,k E T I,k F J I,k F Q B,k I S T,k J L M,k K G L,k K G Q,k B E T,k D Q S,k E B O,k A A F,k A A Q,k A D G,k F T G,k D B I,k A T E,k A S B,k B E S,k E I D,k E G E,k G R I,k G F B,k I F A,k D G T,k D L A,k D F R,k B L K,k F T K,k A L L,k A M T,k I M A,k I S J,k F Q T,k F S L,k D B Q,k D B J,k J Q Q,k D J E,k D Q A,k D T J,k D G Q,k A F I,k D T F,k F S M,k F S O,k F S R,k G G B,k F T I,k I E B,k D D F,k B T I,k B T J,k G R L,k I E A,k G G G,k D S R,k B T Q,k B O M,k I S S,k K G R,k B O D,k D E I,k D O B,k I S O,k G O S,k J Q D]),
  ([N M O R,N F J T,P A B D,P J M O,P K R S,P R S T,N F J Q,N G I K,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k B O D,k B E T,k D Q S,k A A F,k D S L,k B E S,k E I D,k E G E,k D F R,k I I S,k J Q D,k E T A,k I S O,k F S L,k D G O]), ([N F J Q,N G I K,P R S T,N L O R,P J M O,P A B D,N K M S,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K G L,k K G Q,k E B T,k B E T,k D Q S,k D S F,k A A F,k D D K,k A D G,k B E S,k E I D,k E G E,k E J S,k G E S,k D G T,k D L A,k D F R,k B L K,k I J D,k E J I,k F Q T,k A R M,k B O J,k D T J,k D F T,k G G O,k E I L,k D B A,k K G S,k A K S,k I L B,k I L A,k D S R,k D D D,k B O M,k K G T,k I S S,k B L M,k K G R,k E T G,k F S L]),
  ([N G I K,N K M Q,P R S T,P Q R S,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K G G,k E B R,k B E T,k D I R,k D Q S,k E B L,k A A F,k D D K,k B K F,k B E S,k E I D,k E G E,k A D M,k D F R,k B L K,k B O B,k G F B,k B K G,k F Q T,k A M T,k F Q Q,k D Q A,k J M K,k D B J,k D S O,k F M T,k B O K,k K I A,k E I I,k F Q B,k D F T,k G F O,k A R Q,k E R O,k F O L,k K G M,k F R O,k D S R,k D D F,k F O J,k J O I,k J Q D,k B L B,k I T Q,k D S L,k E J D,k G O S]), ([N M O R,P F J M,P J M O,P A B D,P R S T,N E G K,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A S G,k B O D,k D L S,k E B S,k D Q S,k D S F,k E B K,k A A F,k B Q O,k D D K,k E I F,k D L T,k A O S,k F J K,k B D R,k E G E,k E G F,k D F T,k E D I,k E R O,k F L K,k F O L,k F Q A,k F O A,k B L J,k B D D,k B D K,k E K E,k D I E,k B D A,k F R M,k D B T,k G S L,k D M E,k J O I,k J Q D,k I T Q,k G O M,k E J D]),
  ([P G I K,P A B D,P R S T,P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B A J,k B E T,k A A F,k D D K,k A A K,k A O T,k F J K,k E D D,k E G E,k A D L,k E J S,k B B F,k F K D,k I F E,k B F A,k F L K,k F F F,k B B E,k A I I,k E I F,k E R O,k I J D,k B D F,k B D L,k I A O,k D F T,k F Q B,k D I E,k B D A,k D A S,k F R M,k G G E,k D B T,k K I D,k B L M,k I O F,k B K L,k E S O,k F O J,k F T E,k D M E,k G S S]), ([P A B D,P Q R S,P R S T,P Q S T],[k K G G,k K I E,k K G L,k K I B]),
  ([P F J Q,N O R S,P R S T,N A B D,P E G I,P E F J,N G K L,N D J M,P Q R S,P J M R,P I L O,P M O R],[k A A A,k A A B,k A A I,k A A L,k F I S,k D S F,k B S E,k B S F,k B S J,k A K D,k A A K,k F G G,k F G K,k G G O,k G F I,k J M D,k J E M,k J E Q,k J E R,k A R K,k D T M,k D R T,k E A I,k D Q F,k G G M,k G G Q,k G J G,k D A B,k D A F,k F T A,k F R E,k E M D,k G E I]), ([N J Q R,N O R S,P I L O,N I J Q,P D E L,P J M O,P I M Q,P G L R,N F J Q,P I O R,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D R B,k D S J,k J E Q,k I L A,k I L D,k J E R,k E B L,k I I I,k B Q Q,k A A K,k E T K,k D Q F,k J A I,k B T K,k G I D,k D F F,k A D R,k E M F,k F R J,k I F K,k E L K,k E A K,k G B G,k K F I])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P M O R,P E G I,N A B D,P R S T,P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B L M,k F Q S,k B E T,k D A M,k D S F,k E B M,k A A F,k A A O,k B S F,k B S I,k B S J,k B Q Q,k A K D,k B S T,k D A A,k A A K,k B E S,k E S Q,k E T K,k F R B,k E D D,k F G K,k F G O,k G E J,k G E T,k B L K,k A K B,k G F J,k F D Q,k B F A,k J E F,k J K F,k F A G,k F A I,k B T B,k D M K,k F Q T,k B T A,k B A T,k G G O,k F A B,k A R K,k K F M,k D F F,k D T J,k D K K,k B J L,k F E T,k B B L,k D T Q,k K I G,k B J E,k J J R,k D M M,k K I I,k E O R,k E T I,k F G D,k G Q B,k A E T,k J B K,k D Q F,k G K F,k G D L,k D Q A,k D R S,k E A E,k G B E,k G B K,k B T M,k D A F,k F R E,k G B G,k G D J,k G J E,k G J G,k B I L,k I J A,k J J O,k G F L,k D M E,k F T J,k I K F]), ([N F J Q,N I O R,P F G K,N E G K,P I O Q,N O Q T,P R S T,P E K M,P G K O,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k I I M,k B E T,k A A F,k A A K,k J Q D,k B E S,k E G E,k D M E,k I J A,k I K E,k A R D,k E T T,k D F R]),
  ([P E G I,N A B D,P R S T,P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K I J,k B E T,k D S F,k A A F,k B S E,k B S F,k A K D,k D A A,k A A K,k B Q O,k B E S,k E T K,k F I T,k E D D,k E G E,k E G F,k F G J,k F G K,k F G O,k G E J,k G F J,k B F A,k E O G,k E D M,k J E F,k J K E,k F A G,k B A T,k B K F,k F A B,k G G O,k F A O,k D O T,k D R R,k E A B,k A R K,k D F F,k F Q O,k D K K,k D T G,k D T J,k G G M,k G G Q,k J J S,k B J L,k D A B,k D L T,k K I K,k E Q L,k J I O,k J M E,k J O I,k I K Q,k D M E]), ([N M O R,N O Q T,P R S T,N E I K,P G I K,N G J O,P F J O],[k A A G,k A A L,k A A F,k A A K,k E G F,k F K D,k F Q A,k B O D,k J B Q,k D O B,k D O G,k F K G,k J Q D]),
  ([P Q R S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K G G,k K I F,k B E T,k D M S,k D Q S,k D S F,k A A F,k D A A,k A A K,k B S G,k K I L,k B E S,k A O S,k F J K,k E G E,k D L A,k B F A,k B L K,k E O G,k F L K,k I F E,k B L J,k G G R,k G G T,k B D F,k A S G,k A S L,k E R O,k F F M,k F O L,k D A J,k B S L,k D I E,k F Q B,k D A L,k F R I,k F B S,k K I M,k B L M,k I O F,k B K L,k E L G,k F O J,k G D A,k D O G,k J B R]), ([N D F J,P D E L,P L O Q,P Q S T,P J K O,N E I K,P K O Q,P J M Q,P J K M,P D E G],[k A A A,k A A B,k A A G,k A A L,k B E T,k B K D,k D F T,k D S F,k D A A,k A A K,k B E S,k A R M,k G E J,k A B I,k F O R,k D L A,k F K B,k F K G,k J M Q,k D O D,k F O E,k I R M,k D Q I,k E M R,k G O K]),
  ([N A B D,P F J Q,N Q R S,P J M O,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B E T,k D S F,k A A O,k B S F,k B S G,k B S J,k E F J,k E F S,k E G L,k E G S,k B S T,k A A K,k B E S,k F J K,k G E T,k B L I,k F D Q,k B F A,k B T B,k G G R,k B K F,k K I Q,k F A I,k F A Q,k I F E,k E D Q,k D L A,k F E M]), ([N G I K,N L O S,P L O Q,P Q S T,P J K O,N D F J,N I K O],[k A A A,k A A B,k A A I,k A A M,k D L B,k D S M,k D F T,k D S F,k A D F,k F O E,k I R M,k G E J,k E B D,k F E K,k D B A,k I D L]),
  ([P F J Q,P Q S T,P J M O,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J R L,k K I R,k B E T,k D I R,k D Q S,k D S F,k E B L,k A A F,k E F J,k E F S,k E G L,k E G S,k D A A,k D D K,k A A K,k B R O,k E I I,k B E S,k A O S,k F J K,k B L F,k B L I,k E O G,k A D L,k A D M,k E G F,k D F T,k F L K,k B F A,k F L J,k A I G,k F F F,k A F E,k A R M,k B D F,k B K F,k B D A,k A L B,k E R O,k F O R,k I O F,k D I E,k F R O,k E J A,k F R M,k D D F,k D B T,k G O R,k G O S,k G O M,k E A F,k J M Q,k K I S,k G G K,k I A M,k D B R,k D A S,k F K L,k G G E,k E E M,k D M A,k F O E]), ([P A B D,P D E G,N F J Q,P Q S T,P E G I,P J M Q,N Q R S,P D G I,P D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k B E T,k D Q S,k D S F,k E G L,k A A K,k E I J,k E I L,k B E S,k E I D,k E J I,k D F R,k K G D,k A R D,k I I R,k I M D,k E F O]),
  ([N I K O,P M Q R,P D E G,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K G G,k K I O,k B F D,k B E T,k D Q S,k D S F,k E B L,k A A F,k B Q O,k D A A,k G E T,k A A K,k E E S,k E F J,k E G L,k E G S,k K I T,k B F Q,k B E S,k A O S,k B L F,k E O I,k B I A,k B I B,k B L I,k I I F,k I I J,k I J D,k B F A,k F L K,k F L J,k B B G,k I F E,k A R M,k B D A,k D G T,k D L A,k D S M,k D F T,k F G L,k F G O,k G G O,k K J A,k J E T,k D T I,k B S J,k K F D,k E A O,k J O D,k B E B,k D M I,k G G Q,k J A R,k D A F,k J J T,k J K A,k F R E,k J Q F,k K F S,k K F B]), ([P K O S,N K M S,N A B D,P Q S T,P R S T,N I J T,P I K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B O F,k B O G,k J R L,k K G B,k K I O,k J J K,k B E T,k D M S,k D Q S,k D S F,k E B L,k F K I,k B S G,k B S J,k B S K,k D A A,k E F L,k B O R,k D Q M,k E G L,k J G L,k J K R,k K I R,k B E S,k A O S,k E T K,k F I E,k G K R,k I I S,k I J D,k B B B,k F L K,k J F M,k D F R,k B A T,k E O T,k F A A,k D F F,k G Q G,k I I E,k D Q I,k K F D,k J O D]),
  ([N K M Q,P D E G,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K G G,k K I O,k E B R,k B E T,k D Q S,k D S F,k E B Q,k A A F,k D A A,k G E T,k E E S,k E F J,k E F O,k E F S,k E G L,k E G S,k K I T,k B K F,k B E S,k A O S,k E T K,k B L F,k B L I,k K J B,k E O G,k I J B,k F L J,k B I I,k F K G,k D F T,k B D A,k D G T,k D L A,k D F F,k F G O,k K J A,k I I M,k J J M,k B O K,k K J D,k B M R,k D M A,k D M I,k G G Q,k J B F]), ([P D E G,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K G G,k K I O,k K J E,k B E T,k D Q S,k D S F,k E B L,k A A F,k A A K,k E F J,k E F S,k E G L,k E G S,k K I T,k B E S,k A O S,k E T K,k B L F,k F K B,k B L I,k I I F,k I I R,k I J D,k F L K,k F L J,k D L A,k J E F,k D D T,k D F R,k B D A,k F G O,k G E J,k A D Q,k E I D,k D F F,k J J I,k B S J,k I I L,k I I M,k E A D,k K F D,k E A O,k J O D,k K G A]),
  ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K G G,k K I O,k K J F,k B E T,k D Q S,k E B L,k D A A,k D D K,k A A K,k A D F,k A D G,k E B G,k E F S,k E G L,k E G S,k K I T,k B S F,k D B A,k D B B,k B E S,k A D M,k G E S,k I J D,k I J E,k A A S,k E I D,k I B O,k A K S,k I F E,k A L F,k E L K,k D F R,k A F E,k I I Q,k D B J,k A R D,k I I R,k I I S,k E I J,k E I K,k E I L,k A R B,k E F O,k D S M,k I O T,k G B I,k B O G,k I B Q,k I S M,k D S Q,k I M B,k D Q D,k J O D,k E B D,k E T B,k J Q F,k F S L,k I S Q,k G L E]), ([P E G L,P A B D,N Q R S,P D E Q,P J O S,P L O Q,P G L O],[k A A B,k A A I,k A A L,k A A M,k I D L,k I D M,k D D K,k A F I,k A G D,k A D M,k E J A,k E K F,k I O L,k D R M,k I A S,k E I I,k A F E])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J M Q,P G I K,P A B D,N G I L,P E K M,P F J M,P M Q S,P M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k B B A,k E R R,k I R E,k B A J,k D I R,k A A K,k E I S,k A O T,k F R O,k G G K,k F L L,k D D F,k D B R,k G F S,k F R M]), ([N D F J,P A B D,N Q R S,P D E G,P D E I,P G L O,P L O Q,P I L O,P E L O,N Q S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k J E B,k B E T,k D F T,k D M S,k D S F,k F K L,k A A K,k B E S,k G E J,k D L A,k F K B,k I F E,k E F O,k E F Q,k I D K,k K J J,k J B E,k J E E,k J T O,k G G F,k E E F,k E I Q,k I J G]),
  ([P A B D,P G L O,P L O Q,N Q R S,P F L O,P I L O,P E L O,N Q S T,P D E Q,P J O S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K J I,k B E T,k D Q S,k F K L,k D D K,k A A K,k D B A,k B E S,k E I D,k A L T,k D F R,k D B E,k A R D,k K J K,k E I F,k E I I,k E I J,k I F E,k I I D,k I I R,k D L A,k E J T,k E F O,k G G O,k I M D,k J A R]), ([N F J M,P D F J,P E L O,N A B D,P R S T,P I L O,P F G K,P G L O,P F L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k B E T,k D S F,k A A F,k A A O,k B S F,k B S J,k D A A,k A A K,k B R T,k B E S,k G E T,k I F E,k B R Q,k B S B,k E F T,k E G M,k B T B,k D L A,k B R R,k F B D,k G Q G,k I I D,k F E M,k F E O,k E G G,k E D Q,k A K L,k F A Q,k E Q A,k I I M,k I I T,k J G F,k E A M,k A I B,k G J G,k J G B,k B S R,k G J E,k K F S,k E O K,k F D M,k G G O,k J A R]),
  ([P D F J,P F G K,P R S T,P E L O,N A B D,P I L O,P G L O,P F L O],[k A A B,k A A I,k A A J,k A A L,k A A M,k K J G,k K J M,k B S J,k D A A,k B R T,k A I K,k F A J,k F A K,k G J J,k B R Q,k E F T,k E G M,k A I I,k E F G,k B R R,k G Q S,k A B L,k F B G,k A K O,k I J O,k E Q F,k E A M,k J K O]), ([N L O S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k B E T,k D Q S,k D S F,k D A A,k A D G,k B R T,k B E S,k E D E,k A O S,k E T K,k G E S,k B R Q,k B S B,k E F K,k E F T,k E G M,k D K R,k B R R,k F J R,k F L J,k D F D,k D Q I,k E B D,k E E M,k E D O,k B D A,k G B T,k D F F,k K J L,k B S F,k B S J,k K J O,k G J J,k G O K,k A B I,k D F T,k G E J,k G I I,k D L A,k I O L,k F K G,k A J A,k E E E,k E M S,k I S A]),
  ([N D F J,P D E I,P D E G,P R S T,P J K Q],[k A A A,k A A B,k A A G,k A A L,k K J F,k K J Q,k B E T,k D F T,k D Q S,k D S F,k E B L,k D A A,k A A K,k B R T,k B E S,k A O S,k G E J,k A B I,k B S B,k D L A,k J O D,k F K D,k I F E,k B L E,k F L F,k I M M,k J M T,k F O J,k D L Q,k E M L,k F O S,k G G D,k G G G,k J B L,k D O G]), ([P G I K,N K R S,P L O S,N G I L,N F M R,P D E G],[k A A G,k A A L,k I M G,k G E M,k J G K,k D L D]),
  ([P F J M,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k K J Q,k B E T,k D S F,k E B L,k A A O,k B S E,k B S F,k B S G,k B S K,k D A A,k B R T,k B E S,k F G F,k G E T,k B S B,k D Q O,k E E T,k E G M,k B T B,k J O D,k G M D,k B L E,k K J R,k B L D,k A B G,k F A E,k F A J,k F A K,k F A M,k F A Q,k A B T,k D K K,k I F A,k B K M,k J L S,k I I J,k J M T,k E S M,k K J S,k D L A,k D S R,k F E L,k J E E,k J E J,k B B L,k G L S,k D A I,k A B M,k F R E,k F S F,k G E F,k E M B]), ([N I L O,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k K J Q,k K J T,k B E T,k D S F,k E B L,k A A F,k A A O,k B S E,k B S F,k B S G,k B S K,k E E J,k A K D,k A A K,k B R T,k B E S,k E T K,k I F D,k B G R,k B J A,k F G F,k G E T,k G F A,k A K B,k I F E,k B S B,k D Q O,k E B I,k B F A,k B T B,k D M F,k D O K,k B T A,k B B I,k D L A,k J O D,k G M D,k A R M,k J Q G,k B B L,k B B Q,k F E O,k F E R,k G E J,k D K K,k J K Q,k D A I,k D F J,k D F L,k F A Q,k A B M,k F R E,k F R L,k A Q J,k I I O,k K E S,k E G I,k E L L,k J E T,k G B G,k G O B,k G L S,k B I Q,k J G D,k B G T,k E L T,k E Q M,k J J R,k G E E,k I M B,k D M M,k J M T,k D F R,k J K B,k G B D,k I K D]),
  ([N G L O,P G L R,N I J T,P R S T,N F J R,P B D K,P D E O,P B D I,N I J R,P J R S,P J M Q,P E G I,N F J Q,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J G,k K J Q,k D A I,k D M J,k B E T,k D S F,k E B L,k A A F,k A A K,k B R T,k B E S,k E T K,k F R L,k D M F,k B S B,k D Q O,k D R O,k J Q E,k D F J,k E L T,k B L Q,k I I O,k A F A,k E G I,k G B G,k J E T,k G L S,k G O B,k I M B,k G E E,k D F R,k J M T,k G B D,k J K B,k I K D]), ([N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k K J Q,k K J T,k K K A,k B E T,k D Q S,k D S F,k E B L,k A A O,k B S F,k B S K,k A K D,k D A A,k A A K,k B R T,k F K M,k B E S,k E T K,k I F D,k G E T,k A K B,k I F E,k B S B,k D Q O,k E E T,k E G M,k J R I,k B A T,k B F A,k B T B,k B T A,k D L A,k J G M,k J O D,k B J B,k J E E,k B Q L,k D F F,k A R M,k F E M,k F E O,k F E R,k G E J,k B J J,k D A L,k E D Q,k J G E,k J J R,k F A Q,k E Q A,k E S B,k D M M,k A K L,k G T T,k I L S,k B S R,k G L O,k K K B,k G Q J,k I I Q,k J A O,k J B I,k B S M,k B T K,k I M B,k J J O,k D F R,k J D Q,k F R J,k G E D,k E L T]),
  ([P E G L,P G L O,P A B D,P J O S,P L O Q,N Q R S],[k A A I,k A A M,k I D L,k K J I,k A D G,k A F J]), ([P G L O,P E G I,P L O Q,P A B D,P K Q R,P J O S,N Q R S],[k A A A,k A A B,k A A I,k A A L,k A A M,k K K E,k B E T,k D Q S,k D S F,k A A K,k D B A,k B E S,k E I D,k F G Q,k G E J,k D F R,k J A O,k E I J,k I M B]),
  ([N E G L,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A L S,k K J G,k K J Q,k K K D,k B E T,k D Q S,k D S F,k E B L,k E B O,k D B A,k A A K,k D B E,k B R T,k A A Q,k B E S,k E I D,k F G K,k G E J,k A F L,k B S B,k E F K,k E G M,k E K O,k D F R,k E D R,k E I F,k E I J,k E I L,k E J I,k J O D,k B M J,k I M A,k I S J,k K K F,k J M T,k J Q Q,k D D B,k D D S,k I S S,k D M M,k G R F,k I K J,k F S L,k E T G]), ([P D F J,P E G O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k K J Q,k K K D,k B E T,k D Q S,k E B L,k G F D,k A A K,k A D F,k A D G,k B R T,k A A Q,k E I F,k E I I,k E I J,k E I L,k B E S,k E I D,k A R K,k G E S,k B S B,k E B I,k A A T,k I F E,k D F R,k A L F,k J O D,k E Q I,k I I R,k I M A,k D B J,k I M B,k I B M,k E F O,k I D J,k J M T,k B B J,k A G G,k I S S,k D T R,k B A A,k I K L,k I B R,k E T G,k A F G,k F S L])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P M R S,P I K R,P D I K,P F M R,P R S T,P F J M],[k A A B,k A A L,k E S M,k K K D,k F O S,k D D K,k G S I,k F S G]), ([P E G I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k K J Q,k K K D,k K K G,k B E T,k D I R,k D Q S,k D S F,k E B L,k A A F,k D D K,k A A K,k B R T,k G E T,k B E S,k E I D,k E G E,k A D M,k B R Q,k B S B,k E B I,k E F K,k E F T,k E G M,k A D J,k D B B,k D F R,k G F B,k B R R,k J O D,k E K E,k K K I,k A R D,k F M M,k A M T,k D K A,k D F T,k A R B,k D B J,k K K E,k A R L,k A F R,k D D B,k I A K,k I D B,k A J E,k B L E,k E R L,k I M M,k I O E,k F O J,k F R O,k E I R,k E J A,k D D F,k G G J,k G G K,k G O J,k G O R,k D S R,k A O G,k E F Q,k I D J,k K K J,k D B L,k E D L,k J M T,k E K A,k G T L,k A F T,k E J E,k I D F,k I S B]),
  ([N A F M,N J M R,N L R S,P L O R,N J M Q,P I O Q,N I M O,P D E M,P A B D,P F J M],[k A A A,k A A B,k A A I,k A A J,k A A L,k A B T,k B E T,k D I R,k B Q G,k D D K,k A A K,k B E S,k F R O,k F S G,k D D F,k D D I,k A F T,k F S J,k A J L,k I D G,k J E E,k D B F,k B T S,k G F A,k G S J,k D O O]), ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k K J Q,k K K D,k K K K,k B E T,k E B L,k E B O,k A A F,k D D K,k A A K,k B R T,k D A S,k B E S,k E G E,k A D M,k B S B,k E B I,k E E T,k E G M,k J R I,k D L A,k G F B,k J O D,k B Q L,k E G F,k B B F,k F K B,k F K D,k F K F,k I F B,k I F E,k I F I,k A M T,k F K J,k F K Q,k E F O,k J M T,k J Q Q,k E I F,k E I M,k D B J,k B F G,k F M K,k F O S,k D F T,k A F R,k E D Q,k B E M,k B L T,k E K F,k G Q E,k A M M,k D B L,k K K L,k E S M,k I M M,k I M Q,k I D D,k J E B,k D B F,k D L D,k G E Q,k I M I,k D O O]),
  ([N D J M,P E K M,P A B D,P F J M,P M S T,N G I O,P L O S,P D L O,P G I K],[k A A A,k A A B,k A A G,k A A L,k A I I,k I A D,k B A J,k B E T,k D I R,k A A K,k E S A,k A O T,k B E S,k G G K,k F R O,k F L S,k D B S,k D D F,k F R M,k G F S]), ([P I L O,N F M Q,P A B D,P F J M,P L O S,N E G I,N J K O,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k B J G,k B F F,k D M T,k J F A,k F K M,k D D K,k A A K,k E I F,k E I A,k B F E,k A M A,k D F T,k D L B,k A L T,k F O F,k F K E,k D B E,k J E B,k G J I,k B Q I,k B Q J,k D K G,k D Q E,k E G M,k D O Q,k B J K,k I E S,k J Q B,k F K T,k K K O,k E K B,k J F G,k G G F,k E I S,k E I T,k I Q Q,k I Q R,k I T F,k D L L,k J J D]),
  ([P K Q R,N E G I,P A B D,P F J M,P L O S,N F M R,N K M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k B O I,k B E T,k E B L,k E B M,k A K Q,k D A S,k B O O,k D D K,k A A K,k A A Q,k E I F,k E I A,k B A A,k B E S,k G E T,k B O Q,k A D M,k A I D,k D F T,k D K J,k D L A,k G F B,k F O F,k I J T,k E K Q,k F K E,k A M T,k K K Q,k J O F,k D B J,k D E A,k D L D,k E E J,k D M K,k A F R,k A Q D,k I J I,k I K B,k G M E,k I D E,k I J Q,k D O L,k D B K,k D I M,k G E Q,k G M B,k J O E,k D B F,k E F A,k I E O]), ([P D J M,P E I O,P K O Q,P D E G,P M Q S,P A B D,N J M Q,P F G L,N I L O,N K M S,N F M R,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K M,k B K E,k D Q S,k E B L,k E E J,k D D K,k G E T,k E I A,k A O S,k A E G,k F S G,k J O F,k E K M,k D M K,k B E I,k G Q R,k A M B,k I M J,k E F A,k J O E,k D M G,k E E L,k I J Q,k J B E,k E I Q,k E S L,k G G D,k D L Q,k F L E,k F L G,k D J J,k J Q I]),
  ([N D E I,P F G L,N K M S,N J M R,N F M R,N J M Q,P K O Q,P D E G,P M Q S,P A B D,N I L O,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k B K S,k B K E,k E B L,k D B F,k E E J,k G E T,k E I A,k B L I,k K K S,k J O F,k D J S,k G J O,k D M K,k B A A,k A M B,k G M O,k I J Q,k I M J,k D I M,k E F A,k J O E]), ([N I L O,P K O Q,N J M R,N J M Q,N F M R,P M Q S,P A B D,P J K Q,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k B K J,k D L D,k B E T,k E B L,k E B O,k D A S,k A A K,k E I A,k A Q E,k I F A,k B E S,k F O F,k B B B,k B M S,k F K E,k K K T,k G F A,k D O I,k D O L,k J M K,k I J I,k B A A]),
  ([P F M Q,P D E I,N J M Q,N F M R,P A B D],[k A A A,k A A B,k A A M,k B A A,k D M S,k E I Q,k E D I,k G G F]), ([N E G I,P L O S,P A B D,N J M Q,N F M R,N J M R,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k B E T,k E B L,k E B Q,k A K Q,k D A S,k A A K,k E I F,k D S D,k B E S,k B M R,k G E T,k D F T,k D K J,k D L A,k F M R,k F K B,k F K I,k K K R,k J M Q,k E E B,k D J L,k K L A,k F K M,k A L T,k D B E,k K L B,k I J G,k D O E,k J G G,k G G G,k I R B,k E I S]),
  ([N J K O,P J K Q,N I J Q,P J Q S,P I L O,P F J K,P A B D,N J M Q,P E G L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k A R T,k E D A,k D D K,k E I A,k A D M,k E K G,k G Q F,k I B F,k E A T,k K A M,k E I S,k E I T,k I R B,k I R I,k I T J,k J E Q,k J Q I,k E B B]), ([P J K O,N F M Q,P F J K,P A B D,P K O S],[k A A A,k A A B,k A A G,k A A J,k A A M,k I J T,k E R K,k I R A,k B E T,k D I R,k A A F,k E E B,k E I S,k B E S,k F R O,k E G E,k D D F,k A T R,k G J A]),
  ([N F M Q,P I L O,P F J K,P A B D,N J M Q,P E G L,P L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k D S F,k E B Q,k D D K,k I J F,k B M R,k A D M,k J F Q,k K L F,k G F B,k K L E,k A M T,k J E B,k D B J,k E A T,k A F R,k I B F]), ([P F M Q,P D G I,N J M Q,N F M R,P A B D],[k A A A,k A A B,k A A M,k B A A,k D S F,k E I Q,k E D I,k G G J])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N D F M,N F M Q,P A B D,N I L O,P F J K,P L O R,P E G O,P I O Q,N F M R,P D E M],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k D G Q,k A F G,k A Q S,k B E T,k D I R,k E B L,k E B M,k A I E,k A A K,k I B R,k I B S,k I D R,k B E S,k I M Q,k F M O,k E B I,k D B F,k E B J,k D J G,k G E Q,k J O E,k E R F,k F R O,k D D F,k D D G,k I A G,k G L K,k E J G,k D O L,k J A D,k J Q M]), ([P L O S,N J M Q,N F M R,P A B D,N J M R,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K L D,k B E T,k D Q S,k D S F,k E B L,k E B Q,k A A F,k D D K,k A A K,k E I F,k B E S,k E I D,k B M R,k E G E,k A D M,k D F T,k G E J,k D F R,k B L K,k G F B,k A D J,k D B A,k D B B,k A M T,k D B J,k A F R,k I A K,k D B R,k K L I,k K L F,k K L G,k A O A,k G J K,k D S S,k D T A,k A O B,k D T O,k J Q J,k D B L,k K L J,k E I S,k I Q T,k I R D,k J O E,k I E E,k E B J]),
  ([N I L O,N F M Q,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D O J,k D R F,k D S T,k B E T,k E E J,k A D G,k G F A,k A Q D,k I F A,k E D E,k B S G,k I J Q,k G E L,k I K A,k E I E,k D M I,k I A J,k G E O,k D A S]), ([P E G L,N J K O,N K M T,P F J K,P A B D,N J M Q,N F M Q,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K L L,k A Q S,k D S G,k E B L,k D D K,k A A K,k A A Q,k I J F,k A D M,k E K Q,k G F B,k A M T,k D B J,k A F R,k I B F,k E A T,k E B D,k I J S,k J E B,k B R S,k D E B,k K L E,k J Q L,k J F R,k B E J,k E B E]),
  ([N J K O,N F M S,P A B D,N F M T,N J M S,N F M Q,N F M R,N I M R,N D F J,N J M Q,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k D G A,k K L L,k B F F,k D Q T,k D S G,k B E T,k A A F,k A I D,k A A K,k E I A,k A Q S,k B F E,k A O S,k B E S,k E G E,k I T B,k B I A,k A T R,k K L M,k I G I,k D B A,k D M I,k A L T,k G E J,k D B E,k D L A,k D L F,k G J I,k I J G,k I M G,k I Q Q,k D O Q,k E E I,k I J K,k I R D,k D L I,k J E G,k E G Q,k J F B,k J F K,k J G J,k I Q S,k I T F,k B A K,k I R B,k D I E,k D J L,k J A S,k E J J,k I R J,k E G M,k D B R,k J J D,k G K T,k D L L]), ([P D F M,N F M Q,N F M R,P A B D,N I M R,N J M Q,N L O S,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k A I I,k B E T,k D S F,k E B O,k D D K,k E I F,k E I O,k E I S,k E I T,k B E S,k A D M,k E K B,k D F T,k I G F,k G F B,k K L O,k E D M,k A M T,k A R Q,k I J T,k I M L,k E K E,k D B J,k I R F,k D K E,k E E B,k E G B,k J O B,k A G I,k I G G,k I R G,k E B E,k A G B,k D L A,k I E L,k G E J,k D B A]),
  ([N F M Q,N J M Q,P A B D,P F J M,N F M R,N I M R,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K L L,k K L Q,k B E T,k D M S,k D Q S,k D S F,k A A F,k D D K,k A A K,k A D G,k E I F,k B E S,k A O S,k E G E,k A D M,k G L D,k D F T,k A T R,k B L K,k G F B,k A L I,k I G I,k A M T,k D B M,k D B J,k A F G,k G I Q,k I B D,k D Q B,k D B E,k I J T,k G G F,k G G G,k G I O,k K A M,k D O Q,k B Q G,k E A T,k E G M,k I J K,k E G Q,k I B B,k D B A,k G E J,k D L A,k D L I,k F K E,k G G K,k I J G,k J F K,k D B R,k D O E,k J Q B,k E S A,k F L S,k F R M,k D I F]), ([P I L O,N Q S T,P A F M,P G I L],[k A A G,k A A J,k F K L,k I G I,k A A F,k E G O,k E G E,k E S F]),
  ([N J M Q,N F M R,N J M R,P A B D,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K L K,k B E T,k D Q S,k D S F,k E B O,k D D K,k A A K,k A D G,k D S D,k B E S,k A O S,k E I D,k I M F,k A D M,k G E S,k D F R,k B F T,k F M R,k K L R,k B A A,k E I Q,k K L B,k K L I,k B O I,k D J S,k D T T,k E D I,k A D K,k D B E,k D B F,k D G T,k D J L,k A F S,k F S G,k A E D,k A L A,k F K B,k F K E,k A F G,k A Q D,k I A L,k I D S,k D A S,k D E O,k E E Q,k G G D,k J M R,k D L Q,k E S L,k F L G,k K L S,k E E G,k B G Q,k K K S,k B I K]), ([N L O S,N I L O,P J M Q,N F M R,N G K L,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k K K M,k D S T,k E E M,k E A A,k E B O,k E E J,k A A K,k B A S,k I M I,k F K B,k F K F,k E E Q,k J Q K,k J M R,k B R R,k F O R]),
  ([P G I L,N I L O,P F J M,P J M Q,N G K L,N J M R,N K Q R,P A B D,P L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A S L,k B A S,k B L T,k D Q S,k D S F,k E B L,k E B M,k E E J,k D D K,k A A K,k A S J,k A O S,k F J L,k B M O,k A D M,k B B F,k F K B,k E I Q,k B F A,k B B E,k J M K,k J M Q,k G G I,k E E L,k E R R,k F L M,k F O R,k I R R,k I A K,k D I G,k E J B,k D A S,k F R M,k G G E,k D B T,k D M B,k G O M,k D L T,k J O K,k J Q I,k J A E,k I A F,k E J G]), ([N I L O,N F M R,P A B D,P F J M,N J M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K L T,k B E T,k D I R,k D Q S,k D S F,k E B L,k E E J,k D D K,k A A K,k A D G,k E I F,k B L T,k B E S,k A O S,k E I D,k F J L,k E J T,k D F T,k D F R,k B F A,k J E I,k A I G,k G S E,k A Q F,k B O I,k A L J,k F M F,k D B O,k K M A,k A F G,k K M B,k D L D,k D S S,k G E J,k J M K,k D B B,k E R E,k I D R,k F R O,k E B J,k D D F,k J O E,k G O R,k I R L,k E J B]),
  ([P D F Q,P F G L,P J M S,P F J M,P L O S,N L O R,P A B D],[k A A A,k A A B,k A A L,k A A M,k B E T,k D Q S,k E B Q,k A A K,k E I F,k E J B,k E J D,k B E S,k E I D,k B M R,k D F T,k I R K,k I T S,k D F R,k I R M,k E B B,k I R L,k D J J,k J Q A]), ([P K M Q,N D F Q,P A B D,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A Q S,k B E T,k D I R,k A A F,k A A K,k B E S,k E G E,k G O R,k F M M,k D D F,k D J F,k F R O,k E R E]),
  ([N J K O,N K M S,P J M S,P F J M,P I K Q,P D I K,P A B D,N Q S T,N L O R,P E G L],[k A A A,k A A B,k A A I,k A A L,k A A M,k E B T,k E D A,k D D K,k A D M,k E K B,k G G S,k I B F,k E B B,k J Q A,k J Q I,k J A G,k I A I,k E J G]), ([P I K O,N D F Q,P F J M,P L R S,P D I K,N D J M],[k A A A,k A A B,k A A G,k A A J,k G O S,k G K D,k E B O,k A A F,k J O B,k E G E,k F O K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P E G I,P J M S,P J M Q,P A B D,N L O R,P F J M,N F M R,P L O S,N E F M],[k A A A,k A A B,k A A I,k A A L,k A A M,k I M O,k I O J,k B Q K,k B Q L,k A L D,k D F E,k B E T,k D I R,k D Q S,k D S F,k E B L,k E B O,k D A A,k D D K,k A A K,k E I F,k D K K,k G E S,k B E S,k I D T,k A A S,k E J T,k I A M,k G E J,k A Q R,k D B J,k D E K,k D B A,k F M R,k A K S,k I D Q,k B O I,k K M E,k D S O,k K M F,k D F A,k D Q A,k J M Q,k E L M,k E R R,k F O R,k A E R,k F R O,k F R Q,k D D F,k B T F,k K M I,k D S L,k F O D,k G B Q,k K M G,k E B B,k I A E,k J O K,k E J G,k J A E]), ([P L O S,N F M R,P A B D,P F J M,N J M R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K L K,k K M D,k B E T,k D Q S,k D S F,k E B L,k D D K,k A A K,k A D G,k E I F,k F K M,k B E S,k A O S,k F J L,k E J T,k J E K,k J F G,k A I G,k G S E,k A L J,k D B O,k A F G,k K M J,k D L A,k F K B,k G G K,k J M Q,k D B R,k E R R,k F L M,k F R M,k D I G]),
  ([P M Q S,N D G I,P I L O,P F J M,P A B D,N A F J,N J M R,P J M Q],[k A A A,k A A G,k A A J,k F O R,k D G S,k A A F,k A O T,k E G E,k F L M,k D I G,k F R M,k D B R,k F K L,k J A L,k E G O,k F O K]), ([N D G I,N A F J,P A B D,N J M R,N F M R,N K M Q,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k K K M,k K L T,k K M D,k D G S,k E B L,k E B O,k A A F,k D D K,k B L T,k K M L,k A O T,k E G E,k E J T,k J M K,k J M R,k E G Q,k E E Q,k J M S,k I M I,k D J J,k D B R,k F R M,k D I E,k D I G,k I G J,k F L K,k A T S,k D J Q]),
  ([N A F J,P J M S,P F J M,P A B D,N F M R,N K M Q,N J M R],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k A S T,k K L T,k K M K,k K M M,k B E T,k D A L,k D I R,k D S F,k E B L,k E B O,k D A A,k D D K,k A A K,k A D G,k E I F,k E I A,k A S S,k B K K,k B L T,k B E S,k F R O,k A A S,k E J T,k E I S,k F O F,k D F A,k E A E,k J M K,k D D F,k G G T,k G S E,k E G Q,k D E K,k D L A,k D S O,k A L J,k F R Q,k G E J,k D B O,k D B A,k A F G,k I D Q,k B T F,k E B E,k J M R,k B A D,k E L M,k F O R,k E J B,k A E R,k K M I,k D S L,k F O D,k G B Q,k K M G,k J D R]), ([P A F J,N K M Q,N D J M,P O R S,P F J K,P F J M,P J M Q],[k A A B,k A A G,k A A I,k A A J,k A A L,k E R R,k A A F,k D D K,k J M S,k E G E,k A D M,k D J J,k E R O,k G F B,k E R I,k A M T,k D Q B,k D B J,k G J S]),
  ([N K M Q,N F M R,P F J M,P A B D,N J M R],[k A A A,k A A B,k A A I,k A A L,k A A M,k K K M,k K L T,k B E T,k D S F,k E B L,k E B O,k D D K,k A A K,k A D G,k E I F,k B L T,k B E S,k E J T,k D F T,k J M K,k A I G,k G S E,k E G Q,k A L J,k K M Q,k D B O,k K M M,k K M O,k A F G,k G G K,k B M D,k D L A,k J M R,k G E J,k E B E,k D B A,k I D Q]), ([N F M R,N J M R,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K L T,k K M D,k K M K,k K M R,k B E T,k D I R,k D Q S,k D S F,k E B O,k A A F,k D D K,k A A K,k A D G,k E I F,k B E S,k E I D,k F J L,k E G E,k E J T,k F K B,k D F T,k D F R,k B F A,k A I G,k G S E,k D G T,k D L A,k K M F,k F M M,k E R E,k A L J,k G E J,k E J B,k E J D,k F R O,k F R S,k D B O,k D B A,k D D F,k A F G,k E O B,k I D Q,k B T Q,k E B E,k J M O,k I R Q,k D J R,k G K B,k G K E,k E B D,k B T T,k B R B,k J F I,k I T S]),
  ([P K M Q,N I J M,P F J M,N B D I,N D J M,N J M R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k D D M,k D S I,k B E T,k E B L,k E B O,k A A F,k A A K,k A D Q,k E I F,k A D M,k B E S,k E G E,k B F A,k F K B,k D F T,k G S F,k D D F,k D D T,k B B B,k D G T,k D L A,k E R E,k F O A,k K M F,k A O E,k E O B,k G E J,k F R S,k E J B,k E J D,k D B O,k D B A,k D B B,k I R L,k A F T,k I E G,k I E I,k B T Q,k E B E,k E B J,k J M O,k J O E,k I R Q,k D S S,k G K B,k G K D,k G K E,k E B B,k D S L,k B T T,k J Q A,k J F I,k I T S]), ([P D F Q,P J M Q,P A B D,N A F J,P F J M,N J M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k B L T,k K M S,k B E T,k D A L,k D I R,k D Q S,k D S F,k E B L,k E B O,k A A F,k D D K,k A A K,k A A Q,k E I F,k E J A,k E J B,k E F I,k E I R,k B E S,k F R O,k A O S,k F J L,k E G E,k A D L,k E J T,k I R R,k E L D,k D D F,k B F A,k K M T,k G S I,k G A S,k J M K,k J M R,k E E I,k E G Q,k E B E,k E E Q,k I R O,k J M S,k I M S,k I E D,k I E F,k D B A,k D B E,k G E J,k G G G,k D L A,k D O B,k G G K,k G K D,k D B R,k F L K,k F R M,k D I G]),
  ([N L R S,P J M Q,N A F J,N J M R,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k B L T,k K M S,k K O A,k B E T,k D A L,k D I R,k D Q S,k D S F,k E B L,k A A F,k D D K,k A A K,k E I F,k E B E,k E E Q,k E I R,k B E S,k K M F,k F R O,k A O S,k E G E,k A D M,k E J T,k J M K,k D D F,k G O I,k B J F,k E G Q,k I E G,k I E J,k D B A,k D B E,k G E J,k G G G,k D L A,k G G K,k K M L,k J M S,k D O B,k G K D,k F L K,k D I G,k J B M,k F R M,k D B R]), ([P G I K,P J M Q,P F J M,N J M R,P A B D,N A F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K M,k B L T,k K M S,k K O A,k K O B,k D A L,k E B L,k E B O,k A Q B,k A A K,k A A Q,k E F I,k E I R,k K M F,k F M G,k F K D,k F K F,k E L D,k G G K,k J M R,k B O I,k G B B,k F O R,k K M L,k D E M,k E E J,k K M B,k J Q K,k E E M,k B R R]),
  ([P J M Q,N A F J,P A B D,N J M R,P F J M],[k A A A,k A A B,k A A I,k A A L,k A A M,k K K M,k B L T,k K O A,k K O B,k K O D,k B E T,k D A L,k D I R,k D S F,k E B L,k E B O,k D D K,k A A K,k E I F,k E F I,k B E S,k A Q S,k K M F,k F R O,k A D M,k E J T,k D L A,k F M R,k B K K,k D Q A,k J M K,k J M R,k D D F,k G F B,k G E J,k B O I,k G O G,k E G Q,k B M D,k F O R,k K M I,k A M T,k D B A,k D S O,k D S L,k D B J,k F O D,k I B F,k K M G,k E B B,k I A E,k J O K,k E J G,k J A E]), ([N D J M,N I J M,N B D I,N J M Q,P A B D,P F J K,N G I K,N J M R,P E G O,P E G L,P I O Q],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k B F S,k D D L,k G M S,k A Q S,k B E T,k E B L,k E B M,k A A K,k E I A,k B G E,k A D L,k B E S,k B L I,k G B M,k B B B,k D D F,k A O B,k G M Q,k D B L,k D S O,k A F T,k F O F,k I B I,k I D F,k I D G,k I E I,k E A T,k E B I,k D B F,k E B J,k J E B,k G F A,k D D G,k D S S,k G M F,k J O E,k D O L,k I A G,k J Q M,k E J G,k J A D]),
  ([N G I K,N I K O,N E F M,N D F M,P A B D,N J M Q,N J M R,N D F J,N B F M,N B D I],[k A A A,k A A B,k A A I,k A A J,k A A L,k K K M,k B B I,k D E L,k D L B,k D F T,k D S F,k D D K,k E I A,k D T O,k G B A,k G E J,k E D I,k D B A,k D B B,k K O F,k E K B,k F S G,k E S J,k G L L,k I B R,k D D J,k B E R,k J F K,k E B J]), ([N O R S,P A F M,N D G I,N J M Q,N D F M,P F J K,P K O Q,N E F M,N L Q R,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k E B L,k A I E,k E F A,k E G Q,k E G R,k B J S,k B Q E,k J M K,k E S J,k I B S,k I J T,k I K B,k D B F,k K A M,k G E Q,k D I A,k D O L,k I J I])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N I L O,P A F M,P K O Q,N K M R,N K M Q,N D F M,P D E G,N J M Q,N L O R,N D F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k K K M,k B J F,k D R E,k E E L,k D F Q,k E B O,k E E J,k G E T,k E I A,k E E Q,k A Q D,k A O S,k D M G,k J M R,k I J Q,k J B E,k E S J,k E S L,k G G D,k B O I,k D L Q,k D J L,k F L E,k F L G,k D J J,k J Q I]), ([N M Q R,P I L O,P K O Q,N D F M,P D E G,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k D J S,k D T T,k E D I,k D M S,k D Q S,k D D K,k A K E,k G G D,k G G F,k A O S,k A D M,k D L Q,k D B E,k G G I,k F L E,k I B G]),
  ([P D J M,N E G I,N D F M,N E F M,P F J K,P K O Q,N J M Q,N K M R,N K M Q,N K M S,N D G I,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k A I J,k B O A,k B E T,k D M S,k E B L,k E B M,k A G L,k D A S,k D D K,k A A K,k A A Q,k E F R,k E I A,k B E S,k E K A,k E K B,k F S G,k J O F,k D G T,k K L T,k K O I,k E L D,k J O E,k G B B,k K O J,k K O K,k B Q M,k E S J,k E S I,k I B D,k D B E,k G G F,k G I O,k J F K,k D O Q,k D E Q,k I J K]), ([P I L O,N D G I,N A F J,N J M R,P A B D,N J M Q,N D J M,N K M S,N D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k D D L,k D J S,k D G S,k B E T,k D I R,k A A K,k A D M,k B Q O,k A O T,k B E S,k F R O,k G M I,k B L M,k D D F,k A O D,k A J R,k G M Q,k D B M,k A J L,k A F T,k J E E,k J E K,k I B J,k E G M,k E G Q,k D B E,k G G G,k G J Q,k D O E,k D O Q,k J Q B,k G M S,k D D J,k F L A,k J F K,k D B S,k F L S,k F R M,k D I F]),
  ([N I K O,N J M Q,N D F M,P A B D,N J M R,N A F J,N E F M,N D F J,N B F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k B E T,k D A L,k D I R,k E B K,k E B L,k E B M,k A A F,k E E B,k D D K,k A A K,k E F I,k E I A,k A Q S,k A I A,k F R O,k E D D,k A D L,k B G O,k B I A,k F M R,k K O G,k G A T,k D D I,k F K B,k F K E,k G G K,k I A M,k A M T,k A J Q,k A K A,k J O F,k D A S,k K O L,k D B J,k K O M,k A G F,k D D G,k E E J,k A F T,k G M R,k G M T,k D O L,k G F A,k D B F,k I E K,k E F A,k J O E,k D D O,k K O J,k F S I]), ([N A F J,N J M R,P A B D,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K M S,k K O E,k B E T,k D I R,k D M S,k D S F,k E B O,k A A F,k D D K,k A A Q,k A D F,k E I F,k E F I,k E I A,k E I R,k B E S,k F R O,k E G E,k A D M,k B A F,k E L D,k F E J,k D D F,k B L K,k G F B,k B A E,k K O O,k A M T,k E J E,k A J T,k G J A,k G K D,k D B J,k G T O,k A J S,k A T R,k A E G,k F S G,k E G B,k A G I,k E K K,k E S F,k E S J,k E S I,k A G K,k E D I,k G B A,k G G F,k D E K,k D B E,k F K G,k I E R,k J O B,k E E Q]),
  ([P I L O,N D M O,P E I L,P A F M,P O R S,P F J K,P A F J,N E F M],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k G K O,k A B S,k I B D,k A Q S,k B E T,k E B O,k D K I,k D D K,k A A K,k A D K,k E S I,k B E S,k E S F,k F B E,k A D M,k F M M,k D D F,k A T J,k D J F,k G T I,k E S E,k G G I,k E E I,k D J J,k E R M,k E R I,k I E F,k J O B,k E E Q]), ([P D J M,P E I L,N E F M,P F J K,N J M Q,N K M R,P A B D,N D F M,P O R S,P A F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A I J,k E B S,k B E T,k E B L,k A A F,k D D K,k A B T,k E R E,k E R F,k B E S,k E G E,k A D M,k A E G,k J O E,k G G I,k E K K,k K O R,k B G Q,k D S S,k E E B,k G F E,k I A K,k K O L]),
  ([N D E I,P O R S,N D F M,N J M Q,P A B D,N J M R,N D F J,N B F M,N J M O,N E F M,P A F J],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k D G D,k B E T,k D F T,k E B L,k A D K,k D B D,k D B E,k E F E,k A A K,k F T T,k E F I,k A B T,k B E S,k F J F,k F J G,k D D F,k D J F,k K O S,k E R E,k E R F,k G K D,k G O A,k J O E,k E E B,k K O G,k K O R,k I A M,k K O J,k D A S]), ([P O R S,N J M Q,P F J M,P A B D,N J M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K L T,k K O Q,k B E T,k D M S,k D Q S,k D S F,k E B L,k A A F,k A A K,k A A Q,k A D F,k E I F,k E F I,k E I A,k E I R,k A B T,k B E S,k E I D,k E G E,k D F T,k E L D,k F E J,k D F R,k B L K,k F M M,k K O T,k D J F,k G F A,k G G F,k G G G,k E R F,k E D F,k E D I,k D D R,k J O E,k E S I,k E S J,k D O I,k G B O,k J E E,k D O Q,k E A T,k E G M,k I J K,k I B B,k D B A,k G E J,k D L A,k D L I,k I J G,k J F K,k D O E,k E S A,k J Q B]),
  ([N J M Q,N J M R,P A B D,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K L T,k K O Q,k K Q A,k B E T,k D Q S,k D S F,k E B L,k E B M,k A A F,k A A K,k A D F,k E I F,k E F I,k E I A,k E I R,k A B T,k E B J,k E G B,k E G Q,k B E S,k E I D,k E G E,k A I D,k D F T,k F E J,k B E R,k B O Q,k B Q G,k D F R,k A B S,k E R J,k F M M,k E S D,k K A M,k D J F,k E R E,k E R F,k J M K,k J O F,k E S J,k K O I,k I B R,k G E R,k D B B,k D L D,k G E J]), ([N J M R,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k K K M,k K O Q,k K Q B,k D S F,k E B L,k D D K,k A A K,k E I F,k B L T,k F J L,k E J T,k D F T,k B F A,k E R E,k J M K,k K M Q,k E G Q]),
  ([P K M Q,N I L O,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k K K M,k K Q D,k B E T,k D S F,k E B L,k A A K,k E I F,k B E S,k F J M,k F K B,k D F T,k B F A,k B B B,k K M F,k B K L,k D T A,k E J B,k J Q J,k I R O]), ([P D F Q,P F J M,P A B D],[k A A A,k A A B,k A A L,k A A M,k K K M,k K Q D,k B E T,k D Q S,k A A K,k E J A,k E J B,k B E S,k E I D,k I R S,k D F R,k E F R,k I O B]),
  ([N J M O,P E G L,P F J M,P A B D,P J M Q,N G I K],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q D,k K Q F,k A S L,k B E T,k D I R,k E B L,k E B O,k D D K,k A A K,k E I F,k E I A,k A S J,k B E S,k G O Q,k A D M,k E J T,k D F T,k F O O,k A I T,k B B B,k B F A,k E D G,k G O I,k K M F,k B K G,k I B I,k B O J,k J M K,k F O F,k E F R,k B E J,k D S S,k E B B,k D S O,k E R T,k E B E,k I B J,k B R A,k F R O,k J M R,k D B E,k J A F,k D D F,k F O R,k G G G,k E J G,k G K D,k I A I,k D O B,k J Q I]), ([N D E G,P J M Q,P A B D,P F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k A S L,k K Q F,k B E T,k D I R,k E B L,k A A F,k D A S,k D B A,k D D K,k A A K,k A D G,k E I F,k E I A,k A S J,k B E S,k G O Q,k E G E,k A D M,k E J T,k D F T,k F O O,k G O D,k B F A,k G F B,k K M F,k I A M,k A M T,k D K B,k J M K,k K Q G,k D B J,k E G Q,k B K F,k E R O,k A G F,k F O M,k F O D,k F R O,k G O L,k D S L,k D D F,k I E Q,k K M I,k E B E])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P J M Q,P I L O,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k A S L,k K Q D,k K Q F,k K Q I,k B E T,k D Q S,k D S F,k E B L,k E B O,k A A F,k D D K,k A A K,k E I F,k E I A,k A S J,k G E T,k B E S,k A O S,k E G E,k A D M,k D F T,k G E J,k F O O,k A I T,k D M F,k G F B,k K M F,k D L A,k A M T,k B O J,k D K B,k D Q A,k E A E,k J M K,k G G K,k D B J,k E F R,k G G E,k E G Q,k E R T,k F L Q,k B D D,k B D K,k G F R,k B D A,k F R M,k D B R,k D B T,k J A J,k J A L,k A J J,k F O D,k F O K,k F O M,k G O O,k D L T,k J D D,k G O M,k E E Q,k J O B]), ([P I L O,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q D,k K Q J,k B E T,k D Q S,k D S F,k A A F,k D A A,k D D K,k A A K,k E I F,k E I A,k B L R,k B E S,k A O S,k F J M,k E G E,k A A S,k A D L,k E K A,k J K M,k J E E,k B L K,k A B A,k A I G,k B R D,k E A T,k E R D,k E R T,k F L Q,k I B I,k D I F,k J A L,k D B A,k F R M,k G E J,k D B R,k D L A,k G G K]),
  ([N G I L,P D I K,P F J M,P A B D,N K M R,N I L Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k K K M,k K Q D,k D T B,k D T E,k E B M,k A A K,k E I A,k J O Q,k J O F,k J A F,k I A G,k E J G]), ([N J M Q,P F J M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q B,k K Q K,k B E T,k D I R,k D Q S,k E B L,k E B M,k A A F,k D D K,k A A K,k E I A,k B L R,k E E J,k K Q E,k B E S,k A O S,k E I D,k E G E,k A D M,k E K A,k J K M,k D J G,k F M B,k D F R,k B L K,k B R D,k G G S,k J B G,k E R T,k F L Q,k F M R,k F R O,k D I F,k J B E,k D D F,k D D G,k F R M,k G M R,k D D B,k K Q L,k G M O,k B A S,k I A K,k F K E,k D A S,k J O F,k G E T,k D M K]),
  ([P F J M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q D,k K Q F,k K Q K,k K Q M,k D Q S,k E B L,k E B M,k E B O,k D D K,k E I F,k E I A,k E E J,k K Q E,k K Q I,k A O S,k A D M,k E J T,k D F T,k F O O,k B M O,k B K K,k G F B,k A I G,k A Q F,k B O J,k D Q A,k E A E,k J M K,k F O F,k A M T,k F M F,k E F R,k G G E,k B J F,k E E L,k D B J,k E R T,k F L Q,k D M B,k E E Q,k G F R,k J M R,k F R M,k F O R,k D B T,k G O M,k D L T,k J O K,k J Q I,k J A E,k I A F,k E J G]), ([P L O R,N D F M,P G L Q,N B D G,N F J S,N I M R,N G I M,N K M Q],[k A A A,k A A B,k A A J,k K K M,k J B J,k E B L,k E I A,k D D B,k J M K,k G L G,k I Q M]),
  ([N D F M,N E I K,P F I K,N F J S,N F J T,N G I M,N B D G,P D G K,N G I K,N F J Q,P D E G,N I M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k K K M,k A F O,k E B M,k A A F,k G E T,k A A K,k E I A,k E G E,k A R D,k I I R,k I O T,k I J A,k J O F,k D T G,k D M K,k K Q Q,k D M G,k E G Q,k I Q L,k G I M,k G I Q,k D M Q,k D Q B,k I I S,k D O B,k J M S,k I Q D,k D T J,k J A R,k I Q M,k E G M,k G L F,k G L I,k D D E,k J D G,k J D L,k I S L,k G G E,k J Q B,k D M B]), ([P D E G,P J M Q,P A B D,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K M,k K Q O,k B E T,k D Q S,k D S F,k A A F,k A A K,k A A Q,k E I A,k B E S,k A O S,k E I D,k E D D,k I F E,k D F R,k I F G,k D G T,k D L A,k A R D,k E K Q,k B D A,k A F K,k E J I,k G E J,k G G O,k G G R,k D B T,k E I I,k E I J,k E I K,k E I L,k I M A,k E F R,k I Q E,k K Q R,k E I Q,k F S L,k E T D,k B J O,k D T J,k D E F,k A R G]),
  ([P G L O,P A J M,N Q S T,P E G L,N E J M,N E J Q],[k A A G,k A A J,k I B I,k I D M,k A A F,k E G O,k E G E,k E S T]), ([P D F M,P E G L,N E J M,P A B D,P J M Q,P J M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q O,k B E T,k D Q S,k D S F,k E B K,k E B L,k E B O,k D B G,k D D K,k G E T,k A A K,k A D G,k E I Q,k E I R,k E I S,k F S L,k E I A,k B E S,k E I D,k G F B,k D A T,k I F E,k G E S,k A S I,k D S D,k A S R,k I Q O,k E T D,k D F R,k A M T,k I A Q,k A K S,k J G Q,k I I R,k D B J,k I L I,k B O I,k J M K,k E B E,k D S O,k J M R,k I Q A,k B M B,k E T F,k E K G,k D K F,k E A Q,k A G J,k A G D,k K Q T,k B D S,k E B B,k B E D,k J Q I,k I I S,k D S L]),
  ([N M Q R,P K O R,N F J T,N K M Q,P F I K,N F J S,N G L O,N G I K,N D F M,N K M R],[k A A A,k A A B,k D G Q,k B O I,k E B L,k D S O,k J M K,k I Q A,k E B A,k E B B,k J M S,k J Q I,k I S R]), ([N G L O,P E G O,P A B D,N D F M,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q O,k B E T,k D Q S,k D S F,k E B L,k E B M,k A A F,k E A T,k D D K,k A A K,k A D G,k E I B,k E I A,k B E S,k E I D,k F J L,k E G E,k B M O,k A D M,k I F E,k G E S,k D F J,k D F R,k B F A,k G F B,k D K O,k F M M,k A R M,k A M T,k A I R,k D F T,k D B J,k E I I,k E I J,k E I K,k E I L,k I I R,k I I S,k D R Q,k I M A,k I O T,k D S L,k E K J,k J O F,k K R B,k G T S,k D G M,k E T D,k I Q M,k A O G,k A Q O,k A D D,k G L M,k D B L,k I O S,k F S A,k A F G,k D D O,k I B R,k J O E,k B E Q,k E B J]),
  ([P J M Q,N E J M,P A B D,P J M S,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q O,k K Q S,k B E T,k D Q S,k D S F,k E B O,k A A F,k D B G,k D D K,k A A K,k A D G,k D B A,k D B B,k B E S,k E I D,k F J L,k E G E,k G F B,k G E S,k K R A,k D F R,k B F A,k A M T,k A K S,k K R D,k F M M,k A R M,k D B J,k I B K,k D F T,k A G G,k E I I,k E I J,k E I K,k E I L,k A F G,k I I Q,k I I R,k D R Q,k I L T,k I B B,k E K J,k E G Q,k A T R,k I Q K,k I Q L,k E G O,k I S R,k J M R,k E B E,k I E Q,k I L A,k G Q I,k A K L]), ([P J M R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q O,k B E T,k D Q S,k D S F,k E B K,k E B M,k D A A,k D D K,k A A K,k A A Q,k A D F,k E I A,k B E S,k E I D,k F J M,k A A S,k A D M,k E K A,k B G O,k I F E,k A A T,k D F R,k B F A,k I F F,k D E K,k D G T,k D L A,k A R D,k E K Q,k E Q I,k A R M,k E J I,k A R B,k D F T,k E I M,k E I G,k E I J,k E I K,k E I L,k D R L,k D R Q,k I M A,k I O T,k B M I,k E K J,k E F R,k J O F,k G T R,k E L O,k D T B,k K R E,k B L I,k I G T,k I I A,k G B R,k D S O,k D E A,k D T O,k I Q J,k J E E,k I I B,k B Q E,k E A T,k E G M,k E G Q,k I A R,k J Q B,k D B A,k I S L,k G G O,k G I A,k J D G,k D M Q,k D D E,k G L A]),
  ([N J M Q,P G L O,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K Q M,k K R F,k B E T,k D Q S,k D S F,k A A F,k D D K,k A A K,k A A Q,k A D G,k D G D,k B E S,k E I D,k I F D,k E G E,k I F E,k G E S,k E I K,k E I L,k D F R,k B L K,k D G T,k D L A,k A R D,k E K Q,k I G T,k I K K,k I O T,k I F M,k I F Q,k E J I,k A R B,k D S O,k J A O,k J B I,k D T O,k A K S,k E I M,k I K M,k E G M,k E G Q,k I I B,k D B A,k J Q B,k D E E,k G I A,k I S L,k J F K,k D M Q,k E K B,k G L A,k G G O,k D D E,k J D G]), ([P J M Q,P A B D],[k A A A,k A A B,k A A I,k A A L,k A A M,k K K M,k K Q O,k K R F,k B E T,k D Q S,k E B O,k D D K,k A A K,k A D G,k A S Q,k D G E,k B E S,k E I D,k E J T,k G E S,k A S O,k E I I,k D F R,k G S E,k K Q S,k I I R,k A L J,k D B A,k D B O,k A K S,k A F T,k I K J,k K R E,k E B E,k B M D,k J M R])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K M,k K Q O,k K R F,k K R I,k B E T,k D Q S,k D S F,k E B K,k E B M,k A A K,k E I A,k D G E,k K R G,k B E S,k E I D,k I F D,k B G O,k E I K,k E A T,k D F R,k I F F,k J E E,k I O T,k D F S,k J O F,k I I A,k D T B]), ([N G I K,P D I K,N B M Q,P A E G,N K Q R],[k A A B,k A A L,k K R J,k D S O,k G F G,k G D S,k D L A,k F R E]),
  ([P F I K,N F J S,P A E G,N J M Q,P K R S,P L O R,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k I Q B,k D S F,k E B L,k E B M,k D A A,k A A K,k A D F,k A D G,k E I A,k B S F,k B S K,k B F I,k B I G,k I O T,k F E E,k G E T,k E D S,k D J I,k J O E,k J O F,k A B M,k A T G,k D Q R,k D M K,k A O Q,k G R E,k G R R,k I G R,k G M D,k G M L,k F A B,k A S T,k B K J,k A B L,k D K K,k I F A,k J L B,k J M K,k F S F,k E Q D,k E M A,k G Q L,k K R K,k E Q T,k I I G,k D L D,k J E S]), ([P F J M,N F I K,P L O R,P F G L,P M Q R,P K R S,P A E F,N F J S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k A S T,k A Q S,k B E T,k D Q S,k E B L,k E B M,k A A K,k E I A,k B S F,k B S K,k D K K,k B E S,k G E T,k F S F,k D D T,k D F R,k E M A,k A D Q,k E T L,k J F D,k J F F,k J O E,k J O F,k D Q R,k D M K,k G R R,k I G K,k G D S]),
  ([N F J S,P L O Q,N J M Q,P G O Q,P F G L,P F G M,P L O R,P K R S,P A E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K R L,k B E T,k D Q S,k D S F,k E B M,k E B O,k A A F,k A A K,k A D F,k E I A,k B S F,k B E S,k F E E,k G E T,k D F R,k A B M,k D M F,k E T L,k E T Q,k I O Q,k E D I,k K R M,k A Q J,k I G R,k D M K,k B M S,k J O F,k K E S,k J J J,k D Q O,k J R D]), ([N F J M,N K M T,P L O Q,P G O Q,N J M Q,P F G L,P F G M],[k A A A,k A A B,k A A I,k A A J,k A A L,k K R J,k I G R,k A Q J,k E B M,k E B O,k B S F,k G E T,k D M K,k B M S,k J Q M,k K E S,k D Q O]),
  ([N F I K,P A E G,P K R S,P L O Q,P G O Q,N J M Q,P F G L,P F G M,N E I O,P L O R,N E F O,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K R O,k A Q S,k B E T,k D Q S,k D S F,k E B L,k E B M,k D A R,k A A K,k E I A,k B S F,k B S K,k A S A,k D F T,k D K K,k B E S,k F G F,k G E T,k F B A,k A L E,k D D T,k D F R,k A B M,k A L K,k A D Q,k E T L,k E T O,k E D I,k J I R,k J Q L,k K R Q,k D O R,k E Q J,k F S F,k B K O,k J F F,k J F K,k E M A,k J O F,k A O R,k D M K,k G R R,k I G K,k G D S]), ([N G I K,N K Q R,N D M Q,P F J S,N D F I,P L O Q,N J M Q,P F J M,P J K M,P L O T],[k A A A,k A A B,k A A I,k A A M,k K R J,k D S O,k B E T,k D S F,k E B L,k A D G,k B S F,k B E S,k D L A,k F G I,k G E J,k F A B,k F A L,k F B A,k D K K,k J F E,k G Q L,k J Q G,k A T F,k B M L,k I S E]),
  ([P G I L,P E G J,P A E G,P M Q R,P Q R T,N J M Q,P I L Q],[k A A G,k J B D,k I J I,k F S K,k E S K]), ([N K Q R,P F J M,P L O R,N J M R,P A E G,P M Q R,N J M Q,N D M Q,P F J S,N D F I,P L O Q,P M Q S,P J K M,P L O T],[k A A A,k A A B,k A A G,k A A I,k A A L,k K K M,k K R J,k K R S,k D F Q,k D M S,k E B L,k E B O,k A A K,k E G D,k A A O,k B S G,k B S K,k A O S,k J Q E,k J Q J,k B M S,k E Q T,k F K E,k G F A,k J O E,k B T D,k D O L,k D Q R,k G S B,k F L I,k D L Q,k K R T,k D L D,k J E E,k J E S,k G A Q,k I J G,k F F Q]),
  ([P F J M,P J K Q,P L O R,N J M R,P A E G,N J M Q,N D M Q,P F J S,N D F I,P L O Q,P M Q S,P J K M,P L O T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K K M,k B K J,k D S F,k E B L,k A D F,k E I A,k J M K,k F E E,k K S A,k A B M,k F O F,k J L B,k D K K,k E Q J]), ([P E O Q,P F I K,N J M Q,P L O Q,P G O Q,P F G M,P L O R,P A E G,P F J S,P L O T,P L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k E B L,k D A A,k A A K,k E I A,k B S K,k E T R,k G M D,k G M L,k B K I,k B K J,k A B L,k J M K,k J M Q,k E Q D,k B R D,k E O M,k K S B,k A Q J,k I F E,k I G T,k K E S,k D S O]),
  ([N G L O,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k B E T,k D S F,k E B L,k A A F,k E A T,k A A K,k A D F,k A A O,k B S F,k B S G,k B E S,k E T K,k B D T,k B E G,k E G E,k F E E,k G E T,k G F A,k D F J,k D F G,k D F L,k A M K,k B T B,k D A I,k D M G,k D M I,k D M J,k A K T,k A M J,k D M Q,k J Q J,k A M R,k K R O,k K R R,k F M M,k K S D,k D J F,k A O Q,k D Q R,k J O E,k B K Q,k F F K,k F K E,k B K O,k D L A,k E Q R,k F R F,k G A D,k E K R,k E K S,k K R Q,k J I R]), ([N F J M,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k A S M,k D R K,k K S E,k B E T,k D Q S,k D S F,k I G O,k A A F,k A A K,k E I A,k B S J,k A S K,k A O S,k E T K,k I F D,k B A M,k E D D,k E G E,k I F E,k B D Q,k I F G,k A T R,k B L K,k D F M,k B D A,k I F M,k I F Q,k A Q J,k D F F,k D T O,k A G O,k A Q D,k B T K,k J B E,k I F O,k I I B,k A I B,k B Q G,k D Q E,k E G M,k E A J,k B S R,k E G Q,k G I D,k G I R,k G J J,k G J T,k J E D,k A B F,k E M E,k F R J,k A E A,k D S L,k G J E,k A E F,k J L A,k E O D,k F S E,k E L Q,k E M A,k J Q B,k G D S,k D R D]),
  ([N G I K,P O R S,N J M Q,P A D M,P J K O,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K K M,k K R J,k K S F,k B A I,k B E T,k B K B,k D S F,k E B O,k A A F,k A D G,k E I A,k B S F,k B S J,k B D B,k B E S,k E G E,k B D A,k D L A,k B L K,k F G I,k G E J,k E D F,k E D I,k F A B,k F A G,k F A L,k E Q B,k D K K,k A R K,k J F K,k J L A,k G K K,k D S L,k D T O,k J E D,k J F J,k D S A,k E A J,k J O B,k G K J,k G K L,k D Q L,k D A B,k D A F,k G R T,k F S F,k F R E,k E M A,k G D T]), ([N K O Q,P E L R,P O R S,P M Q R,P D J M,N G I L,P G I K,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K R J,k B A J,k D M S,k B Q O,k E A J,k E E B,k E F E,k E F S,k D A A,k D D K,k B S F,k B S G,k B S J,k A O T,k I G G,k J A K,k A B L,k A T S,k F B E,k F F O,k E Q B,k A T T,k G G D,k F S D,k G K M,k D L Q,k E L G,k E D M,k B D G,k G D D,k F M A,k G S K])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P G I L,P A E G,P J K O,P M Q R,P D J M,P O R S,P Q R T,N J M Q,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K R T,k D I R,k D M S,k D Q S,k E B O,k I J I,k B Q O,k D A A,k D D K,k B S D,k B S G,k B S J,k D L Q,k A J K,k A O S,k B A A,k F B G,k F F R,k B D I,k F I O,k F L E,k A T T,k G G F,k F S D,k F M A,k B F M,k E L G,k E D M,k F L T,k G D D,k J O B,k G S K,k D Q L]), ([N K O Q,N G I L,P G I K,N J M O,P M Q R,P D J M,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K S I,k B A J,k D M S,k E B O,k B Q O,k E A J,k E E B,k E F E,k D A A,k B S F,k B S G,k D Q L,k A O T,k I G G,k J A K,k A B L,k J O B,k F B E,k E Q B,k G G D,k G K M,k D L Q,k E D M,k B D G,k F L T]),
  ([N B F M,N I K O,P J K O,P O R S,P F J M],[k A A B,k A A I,k A A L,k K R J,k A E Q,k A A K,k A A O,k B S G,k D E G,k G F A,k F O D,k B T D,k D O B,k G A R]), ([P A E G,P M Q R,N L O Q,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K S F,k D S F,k A A F,k B Q G,k D Q E,k E G L,k E G M,k A K D,k D A A,k A A K,k A D F,k B S G,k B S J,k E G E,k B Q F,k E G Q,k A O K,k A K B,k F E E,k G F A,k G J J,k B L K,k G F T,k B T A,k A B M,k D O L,k G J T,k A B L,k K S J,k K S G,k E Q T,k K S K,k D L E,k B K T,k F K G,k K S L,k F F Q,k I J G,k I J T,k D F T,k D K K,k F A L,k F A M,k F S F,k J K T,k J L A,k E M A,k E G O,k G E A,k J L R,k G T F,k J G I,k D Q L]),
  ([P M Q R,N L O Q,N J M Q],[k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k K S M,k A A F,k B Q G,k B Q O,k D Q E,k E E J,k D A A,k A A K,k A A O,k B S F,k B S G,k B S J,k E G E,k E G Q,k A O K,k A B D,k G E T,k G F A,k G J J,k B L K,k G F T,k A B J,k B T B,k B T D,k G J T,k F R T,k A B L,k B D A,k K S G,k D A F,k F E S,k A L Q,k D A E,k G A R,k I G I,k F F O]), ([N M Q S,N K M Q,N J M Q,P K R S],[k A A A,k A A B,k A A I,k A A L,k K K M,k K R J,k J K L,k E B O,k B S J,k J M R,k G S A,k D Q L]),
  ([N L O Q,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K S O,k D M S,k D S F,k A A F,k B Q G,k D Q E,k E E J,k D A A,k A A K,k B S F,k B S G,k B S J,k B M A,k D A O,k D J S,k E D I,k E G E,k E G Q,k G J J,k E F I,k A B K,k A K E,k F G I,k F I B,k F I D,k G G F,k J K I,k K S G,k F B E,k F B J,k B O O,k F K B,k I G G,k I G I,k I M G,k D J L,k E E B,k D L E,k E E I,k J K T,k K S Q,k E G O,k F B I,k E Q E,k J L R,k I J G,k G T K,k J G I,k D Q L]), ([N M Q R,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k B M A,k D J S,k D O S,k E D I,k K S E,k K S R,k B E T,k D A M,k D M S,k D Q S,k D S F,k E B L,k A A K,k B S F,k B S G,k B S J,k E F I,k A K E,k B E S,k B F K,k F S B,k A M O,k E T L,k F F I,k F J O,k F J Q,k F G I,k G F A,k G G F,k J K G,k J K J,k F I G,k D L A,k A D T,k F B J,k B O I,k B Q D,k B J O,k F K B,k I M F,k I M G,k D J L,k D O L,k D L L,k J M K,k E E I,k B J D,k E G Q,k K S Q,k F B I,k I J G,k I J K,k I J Q,k D L I,k B T E,k B G F,k I L L,k J G J,k G I D,k J L R,k D Q G,k J J G,k J L L,k I Q R,k E L F]),
  ([N F M Q,P O R S,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K K M,k K R J,k K S E,k K S R,k K S S,k B E T,k D I R,k D M S,k D Q S,k D S F,k E I A,k B S G,k B S J,k I J Q,k B E S,k A O S,k E T K,k B R F,k A Q D,k A Q E,k A Q G,k A G O,k B T K,k B R D,k J A Q,k J A T,k A G M,k A I B,k B J D,k B L G,k B S M,k B S R,k I J K,k I J M,k B B L,k B D M,k J E B,k J E E,k F B M,k F D A,k F D B,k F F I,k G A M,k G G F,k D G T,k D I B,k G J B,k J L B,k J L D,k B T E,k E M L,k I J G,k D Q G,k I M G,k J G J,k J J A,k B I O,k J L R,k J L K,k D I D,k J J G,k E L F,k I Q R]), ([P O R S,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K S E,k K S R,k K S S,k K S T,k D M S,k D Q S,k E B L,k A A K,k E I A,k B S F,k B S G,k J B E,k F B G,k A O S,k F Q K,k G F A,k G G D,k G G F,k D J G,k D L Q,k J E E,k F L D,k D O I,k J O E]),
  ([P F M Q,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k K S E,k K S R,k K S S,k K T A,k D M S,k D Q S,k E B L,k B S F,k B S G,k B S K,k J B E,k F B G,k D Q R,k A O S,k G F A,k G G D,k G G F,k G S B,k D L Q,k J E E,k F L I,k D O K,k J Q J]), ([N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K S E,k K S R,k K T A,k K T B,k B E T,k D Q S,k D S F,k E I A,k B S K,k J B E,k D Q R,k E F A,k E G Q,k I J Q,k B E S,k A O S,k E T K,k A O Q,k B J S,k A G O,k G M D,k I J K,k A G M,k I J L,k B B L,k B S M,k D I E,k J E E,k F B Q,k F B M,k J L B,k D G T,k J E S,k I J G]),
  ([P E O R,P F G L,P D F J,P M Q R,P L O T,N I J S,N D I L,N D I K],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k B E T,k E B L,k A O Q,k E I A,k B S F,k B S K,k B E S,k J Q J,k F G A,k J I G,k G E T,k G L S,k G M A,k G R R,k J G T,k J I D,k J Q E,k D M K,k J M J,k I G L,k F B A,k G B D,k I Q B,k D F R]), ([P I K Q,P K Q S,P D F J,P F G L,P M Q R,P L O T,N I J S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k B E T,k E B L,k E B M,k E I A,k B S F,k B E S,k B G S,k F G A,k J G T,k J I G,k G E T,k J I D,k J Q E,k D M K,k J M J,k I G L,k F B A,k G B D,k I Q A,k D F R]),
  ([P M Q R,P L O Q,P E G I,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k D A M,k D S F,k E B L,k A A F,k D A A,k A A K,k A D F,k E I A,k B S F,k B S J,k B S K,k E S R,k E T K,k E O J,k F E E,k F G A,k F Q K,k J K S,k F G M,k F G O,k G E T,k B F A,k G G O,k B K K,k F A F,k J I G,k D M F,k A E S,k D K K,k D T L,k J A R,k A M K,k D A I,k D F J,k D M G,k D M J,k D M Q,k A B M,k F R E,k G A I,k G B G,k K T E,k D Q R,k J O E,k J O G,k J J J,k K T F,k B R J,k D J A,k G L R,k G L S,k G L T,k D Q K,k D Q O,k B S O,k J M I,k G A G,k E Q O,k I O Q,k I O R,k J R D,k D I Q]), ([P L O R,N M Q R,N F M Q,N G M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k K T D,k D M O,k J D E,k B E T,k D S F,k E B L,k A A K,k B S F,k B S K,k A S J,k B E S,k E T K,k J M K,k G E T,k D F J,k F K B,k A M G,k D A I,k I L I,k D L A,k I I O,k A M L,k E Q R,k D M R,k J G O,k I O I,k J R A,k G R D,k D Q R])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N D J M,P D J Q,N L M Q,N I J S,P O R S,N M Q R,N K M O,P E G K,P E L O],[k A A B,k A A I,k A A L,k K R J,k A K D,k D A A,k B S F,k B S J,k A K B,k G G Q,k G J T,k G K F,k B T A,k E A B,k E A E,k J L G,k F D S,k E O T,k E G J]), ([P D J M,P K O Q,N G I K,P B D I,N L O R,N I J Q,P K R S,N G M Q,P G L R,N L M Q],[k A A B,k A A I,k A A L,k K K M,k K R J,k K T D,k D A A,k E G Q,k B S J,k A K K,k E O K,k E B F,k J D S,k E O T,k D Q L,k J F O,k A O L,k G R Q,k G J J,k F D I,k J L F,k D S L]),
  ([P E L R,P B D G,N K M O,N L M Q,N I J S,N M Q R,N D J M,P M R S,P A B J,P L O Q,N G K R,N L O R],[k A A I,k K K M,k K R J,k B O T,k A O L,k E G Q,k B S J,k G J T,k G Q G,k G R M,k E L K,k K T J,k G B F,k D L R]), ([P L O Q,N F M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k B E T,k D Q S,k D S F,k E B K,k E B M,k A A F,k A A K,k A D G,k A A O,k B S F,k B S G,k B S J,k A S J,k B E S,k I J R,k E T K,k I J F,k B M O,k E G E,k B G O,k G E S,k G E T,k G F A,k A S L,k B F A,k J E F,k D K O,k B T B,k I F E,k I F F,k A R M,k D L A,k B A T,k D E G,k D F T,k F E Q,k F E R,k D F F,k K T G,k I I M,k B A B,k D G Q,k I L G,k I L Q,k D S D,k A G R,k E A R,k B Q D,k J G Q,k I L J,k D K S,k B O I,k B E O,k A T Q,k D S O,k D F O,k A Q Q,k K T I,k D K Q,k D M G,k D O I,k F B D,k I I Q,k I I T,k A G M,k B T K,k D F K,k A I B,k B S M,k B S R,k K T K,k G G O,k D T J,k A R G,k A R E,k D F R,k F R J,k K T L,k D Q L,k J D S,k E L M,k J G O,k J K A,k E A E,k G B F,k G B L,k D I J,k D I K,k G J D,k B T E,k D Q G,k J O K,k J Q I,k J I S,k I O O,k E K S]),
  ([N E G K,P I M Q,N F M Q,P B D I,P J M O,N G K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k A R G,k K T M,k A M F,k D A G,k B E T,k D Q S,k D S F,k E B O,k I J J,k A A F,k A A K,k A D F,k E I A,k B S J,k A R I,k D Q E,k D M R,k B E S,k A R A,k E T K,k E G E,k B B F,k F E E,k D F I,k J E F,k D L A,k A K R,k E Q R,k E Q S,k F R L,k D K M,k J I G,k E L K,k G B E,k G I L,k I L O,k D L T,k I F K,k I I E,k J I E,k E G A,k J O B,k J K A,k D Q L,k I O I,k G R B]), ([N M Q R,N D J M,N F M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k D E J,k D G Q,k K T M,k B E T,k D Q S,k D S F,k A A F,k A K D,k A A K,k B S F,k B S J,k A D S,k A I I,k B Q G,k D Q E,k B E S,k A O S,k E T K,k I J F,k E D D,k E G E,k A K B,k I F E,k E G Q,k G J T,k I F G,k J E F,k B T A,k D L A,k B D A,k G K F,k G G O,k D F F,k A E J,k D T J,k I L G,k A R G,k A R I,k A E O,k A D Q,k K T O,k G G Q,k E A B,k E A E,k F F T,k J L G,k F D S,k G D L,k A E R,k D S B,k B T G,k E L S]),
  ([P B D I,P Q S T,N G K Q,N B J M,N I M Q,N D K O,P K O Q,N F M Q,P M S T,P D I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k K T M,k F D O,k B E T,k D I R,k D S F,k A A F,k A A K,k A A O,k B S F,k B S J,k A S J,k B Q G,k D Q E,k E A T,k B E S,k F B T,k E T K,k E G E,k G B G,k G E T,k A S L,k E G Q,k B G A,k B J M,k G J E,k B T B,k I F E,k I I S,k J G S,k D L A,k D F R,k G T F,k G B J,k G B D,k D Q L,k I F L,k J D F,k D F K]), ([N B D I,P K O Q,N F J S,P O R S,N B J M,N G I K,N D J Q,P E L O,N I M O],[k A A I,k A A L,k A A M,k K R J,k A A K,k A D Q,k B S J,k B S Q,k D E D,k G Q K,k A R B,k D S L,k G B E,k I Q I,k G I L]),
  ([P E G K,N B J M,N I M Q,N F M Q,P M Q T,N F J S,N I M O,N B J Q,N D M O,N D M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k K T D,k K T M,k D S F,k A K D,k A A K,k B S F,k B S J,k A K J,k A S J,k B Q G,k D Q E,k I O M,k A K B,k G K L,k G Q Q,k A S L,k E G Q,k G J G,k B T A,k E A J,k I F E,k G D M,k K T S,k G B G,k G J E,k J G R,k E G O,k B R J,k K T R]), ([N D J M,N F M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k K T M,k K T Q,k B E T,k D A M,k D M S,k D S F,k E B K,k E B O,k A A F,k D A A,k A A K,k A D F,k E I A,k B S F,k B S G,k B S J,k A S J,k B Q G,k D Q E,k E G M,k B L T,k B Q O,k B E S,k E S R,k E T K,k I J F,k E D D,k E G E,k B G O,k F E E,k E T D,k F G A,k F O O,k E G Q,k A O K,k B R I,k J M J,k B L S,k B L L,k B F A,k A T R,k J E F,k A S D,k I F E,k I F F,k G F Q,k F I F,k E O Q,k A E S,k G I R,k A R K,k D L A,k B A T,k F B A,k J I F,k J I G,k B T G,k A E A,k G K I,k D F F,k E L R,k F E A,k F E B,k D T O,k K T T,k A K R,k D A F,k D K M,k F R E,k G B E,k G D K,k B T M,k G I L,k I Q I,k D L T,k I F K,k I I M,k F S Q,k G I D,k I Q F,k I Q G,k J O B,k G R T,k D Q L]),
  ([N F M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k K T M,k L A A,k D Q S,k D S F,k E B L,k A A F,k D A A,k A A K,k A S J,k B Q G,k E A T,k E E J,k A O S,k E T K,k I J F,k B O S,k E G E,k A S L,k B Q A,k I I K,k G K Q,k E O G,k I F E,k E G K,k A Q Q,k I F Q,k I F S,k J A M,k E O M,k A G O,k D F K,k D F F,k A I B,k I F O,k I K I,k B S R,k E A J,k E A R,k K T K]), ([N F I L,P D I L,N B F I],[k A A M,k A I B,k G A F]),
  ([P D J M,P I L O,P J K O,P K O Q,P F I L,P D I L,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k B E T,k D Q S,k D S F,k A A F,k D A A,k D D K,k A A K,k A A O,k B S F,k B E S,k A O S,k E G E,k E O K,k E O M,k G D B,k G E T,k F L E,k E O G,k B T B,k D L Q,k I F S,k F F A,k F A J,k J A L,k D F T,k G E J,k F F L,k D A E,k D L A,k D L E,k F R G,k F K B,k J B L,k G S D,k E F Q,k E E I,k E L I,k I R O]), ([P G I K,N K M R,N E I K,P J M O,P O R S,P K O Q],[k A A G,k D O A,k F K G,k I F E,k D O B,k F O M,k B O D]),
  ([P O R S,P E L O,P K O Q,N B D I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k L A B,k B E T,k D Q S,k D S F,k A A F,k A K D,k A A K,k A D Q,k A D R,k E I A,k A A O,k A A R,k B S F,k B S G,k B S J,k B S Q,k B S R,k B S S,k B E S,k A O S,k E D D,k E G E,k A K B,k A B B,k G E T,k G F A,k F I I,k G J J,k G F M,k L A D,k A J Q,k D D T,k F I M,k B T A,k B T B,k B Q A,k D M G,k D O I,k F L E,k A R B,k A Q D,k E G K,k B D B,k F D T,k L A E,k B D A,k G G R,k G J T,k D A J,k L A F,k A B O,k D L A,k F R E,k G A D,k G E J,k D A F,k F F L,k F A G,k G G Q,k D K K,k A R K,k E A B,k F F T,k J L G,k G B E,k E Q K,k B T M,k I I Q,k I I R,k E G M,k E A E,k I Q M,k J M J,k E M I]), ([P E L O,P K O Q,N B D I],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k L A G,k A D Q,k E I A,k B S F,k B S J,k B S R,k E G Q,k G E T,k L A D,k B Q G,k A Q D,k G O K,k F B L,k I O A,k A M J,k A M K])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P E G I,N E L O,N B D I],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k D S F,k A D Q,k B S F,k B S R,k F R E,k F G L,k G E J,k G E T,k L A D,k E D S,k A B Q,k D A I,k A Q D,k F A S,k D A K,k I L T]), ([P K O Q,N B D I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k L A B,k L A I,k B E T,k D M S,k E B L,k E B O,k A A K,k E I A,k B S G,k B S R,k L A J,k B E S,k G F A,k D L A,k F K B,k F K G,k I F E,k F A J,k F O O,k D F T,k J M K,k A O L,k D A K,k D O I,k D Q F,k D Q L,k A B R,k G J M,k J M R,k F F L,k K S L,k F R I,k E L A]),
  ([N D J M,P F J M,P B D M,N K O Q,P A E I,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k D M S,k E B K,k E B O,k A A F,k B O Q,k D Q B,k B S G,k B S I,k J M L,k E G E,k E G B,k G F A,k G J S,k E G K,k F F M,k F O K,k F O M,k F R I,k E G A,k J O B,k D O O,k G S J,k G T J,k I R S,k G D E,k E L I]), ([P G I K,P B D M,N K O Q,P D I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k B A J,k B E T,k A A F,k B O Q,k E E B,k D A A,k D D K,k A A K,k B S G,k F J L,k B E S,k E G E,k E G B,k I G G,k F K B,k I F E,k F B E,k G G G,k D A J,k L A L,k E O G,k E O K,k G D B,k E D F,k E F Q,k F F O,k I R T,k F S D,k E L I]),
  ([N B D I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K R J,k K T D,k L A K,k B E T,k D S F,k A A F,k A K D,k D A A,k A A K,k A D Q,k B S F,k B S Q,k B S R,k B S S,k E A J,k B E S,k E G E,k A K B,k A J Q,k D D T,k F I M,k B T A,k A Q A,k B E A,k A E K,k L A M,k A J B,k D L A,k G F F,k F R E,k G E J,k D A F,k F A J,k G G Q,k I F O,k E O G]), ([N G I K,N J M O,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A M,k K R J,k K T D,k B A I,k B E T,k D S F,k B S F,k B D B,k B E S,k E T K,k B D A,k D L A,k D F F,k G E J,k I F O,k F A J]),
  ([P D J M,P O R S,P I K O,P G K O,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k K T D,k L A O,k D I R,k A A F,k D A A,k D D K,k F B T,k E G E,k E O K,k G D B,k E O G,k E F Q,k E D F,k L A Q,k I G G,k F F O,k I R T,k F S D,k E L I]), ([P F J M,N K O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k K T D,k B E T,k D M S,k E B K,k E B O,k A A F,k B O Q,k D Q B,k E A J,k E E B,k E F S,k A K D,k A A K,k B S G,k B S I,k B S J,k B E S,k J M L,k E G E,k E G B,k F O O,k A K B,k E G K,k B M T,k B T A,k D F A,k L A R,k A E I,k G G R,k G J S,k D A J,k F F M,k F O K,k F O M,k F R I,k E G A,k J O B,k D Q L,k G S G,k G T G,k I R S,k G D E,k E L I]),
  ([N M O R,N K O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k L A O,k L A S,k B E T,k D Q S,k D S F,k E B K,k E B O,k A A F,k B Q O,k A K D,k D A A,k A A K,k B S F,k B S J,k D R I,k B E S,k A O S,k J M L,k E D D,k E G E,k A K B,k I F E,k E G K,k I F G,k B M T,k E O G,k B T A,k D L A,k B D A,k D F A,k E A E,k F G K,k F G M,k G G O,k A E I,k G G Q,k D T G,k D A F,k F D K,k J I E,k F R L,k E G A,k J O B,k D Q L,k G R S,k G T G,k J F T,k G D O,k E L S]), ([P Q S T,P O R S,P M O R,P D F J,P E K O,P J Q S,P A B J],[k A A I,k A A M,k K R J,k L A B,k B M M,k E L S,k B S I,k B M L,k G D G,k F B A,k G I Q,k I Q L]),
  ([N K O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k L A O,k L A S,k L A T,k B E T,k D Q S,k D S F,k A A F,k B O Q,k D F B,k D Q B,k D S A,k E A J,k E E B,k E F T,k A A K,k B S F,k B S I,k B Q Q,k J M M,k B E S,k A O S,k E T K,k E D D,k E G B,k I F E,k B M T,k A F B,k A O I,k A T K,k A S D,k I F G,k D L A,k L A Q,k L A R,k G F K,k G F O,k A R K,k B D A,k F G M,k F F T,k J L G,k G G O,k F M I,k D F F,k J I F,k A E R,k G B E,k G B G,k B B O,k G J F,k I F K,k B T G,k B T M,k B T R,k D T O,k G B D,k L B A,k G I B,k E F Q,k E G A,k E O F,k I Q F,k D T J,k E M I,k J M J]), ([P O Q S,N D I K,P E G I,P M O S],[k A A A,k A A B,k A A I,k A A J,k A A L,k K R J,k L B B,k B Q R,k B E T,k D S F,k E B L,k A A K,k B S F,k B S J,k B E S,k F G M,k G E J,k A J O,k J G O,k J G R,k G J E,k D Q E,k J I A,k K T G,k D J B,k J M K]),
  ([N K M Q,P J M O,P D F J,N Q S T,P F G K,P M O R,N K Q R,N G K O,N I M O,P I M Q,P A D I,N M Q R],[k A A A,k A A B,k A A I,k A A L,k A A M,k K R J,k L A B,k E F Q,k D K B,k E A E,k E F B,k E B L,k G F D,k B S F,k B S J,k E O F,k F B I,k B K F,k J M K,k A R K,k G G L,k G J G,k A I Q,k D L T,k D M B,k D Q G,k B T M,k J M G,k J Q I,k E M I,k I O O]), ([P J M O,P F G K,N Q S T,P M O R,P O R S,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k L A O,k L B B,k B Q T,k F F T,k F I Q,k J L G,k B E T,k D S F,k A A F,k A A K,k E I A,k B S F,k B S J,k B S K,k B Q S,k B E S,k E T K,k G B G,k F G M,k G E J,k G E T,k G G O,k B T R,k L B D,k J G Q,k J I F,k F A R,k D M F,k D Q Q,k E G O,k I I M,k G L S,k K T G,k J G T,k D T J,k L B E,k I I L,k J G O,k E G J,k J R F,k I I O,k E A L,k D F J,k J G S,k J B T,k G J E,k D Q G]),
  ([P K M Q,N I J S,P O R S,N F J Q,N Q S T,P M O R,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K R J,k L A O,k L B B,k B Q T,k I I L,k D S F,k A A F,k A A K,k B S F,k B S J,k I I M,k B Q S,k E T K,k F D G,k J G O,k G E T,k J G Q,k E G J,k J R F,k D M F,k E A L,k I I O,k J G S,k D F J,k G J E,k J B T,k D Q G]), ([N G I K,P O R S,N Q S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K R J,k K T D,k L A B,k B Q T,k B A I,k B E T,k D S F,k E B L,k B Q Q,k D A A,k A A K,k B S F,k B S J,k B Q S,k B D B,k B E S,k E T K,k B L J,k B D A,k D L A,k D F F,k F G K,k F G M,k G E J,k L B F,k E D R,k J G Q,k F A O,k L A Q,k F A R,k A S F,k L B G,k E F Q,k E O K,k F B I,k G G O,k G J T,k B T O,k D Q E,k K T G,k B O I,k D T J,k E A E,k J M K,k G G E,k D Q G,k D L T,k D M B,k J O K,k J Q I,k J I S,k I O O,k E M I])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P O R S,N Q S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k K T D,k L B B,k L B I,k E B L,k D A A,k A A K,k E I A,k B S G,k B S J,k F K G,k F K B,k F K D,k F K E,k I F E,k E F Q,k J O E,k F O M,k F O O,k E O K,k B O I,k G G R,k G J T,k D O B,k D O E,k D Q G,k F K K,k J Q I]), ([P K M Q,P L O R,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k B E T,k D Q S,k D S F,k A A F,k A A K,k A D G,k E I A,k A A O,k B S F,k B E S,k E T K,k E G E,k B I F,k F K B,k G E S,k G E T,k B A G,k B B B,k D L A,k D K O,k B T B,k D M F,k D L Q,k B A T,k F G K,k F G M,k G E J,k D F F,k E D R,k J E F,k J G O,k J G T,k F A R,k F F B,k E G J,k I I L,k I I R,k F B B,k I I O,k D I I,k D F R,k A G M,k B T K,k D F J,k B S M,k F R J,k J B S,k J D B,k E L R,k G D I]),
  ([N Q S T,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k K K M,k K T D,k L A B,k L B J,k B E T,k E B L,k A A K,k E I A,k B R M,k E G Q,k B E S,k E G O,k L B K,k A T L,k J M K,k A T M,k F O O,k A R L,k I F E,k D F T,k D L A,k K T G]), ([P M Q R,P F K M,P Q R T],[k A A B,k A A M,k K K M,k K T D,k L A B,k B S D,k F O Q,k J M J,k I Q M,k A R L,k F B A,k D F T]),
  ([N D F J,N K M Q,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k K T D,k L B B,k E B R,k B E T,k D F T,k D S F,k E B L,k E B O,k D A A,k A A K,k E I A,k B S F,k B S G,k B S J,k B E S,k A R M,k A B I,k G E J,k F O O,k F O R,k D L A,k J M K,k J M R,k F K G,k E G Q,k D Q L,k J M S,k G S A,k G T K,k B I M,k D O B,k E E I,k G G G,k I R O,k A I S,k E M R]), ([N J Q S,N K O R,N F J M,P F G K,P I K R,P M O R,P O R S],[k A A A,k A A B,k A A M,k K K M,k B I M,k J L G,k B E T,k D Q S,k I F O,k I F R,k B E S,k B E F,k D F R,k E A R,k E T M,k J F O]),
  ([N M Q S,N K M Q,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k L A O,k L B B,k E A F,k E D T,k E F D,k E F Q,k B E T,k D S F,k E B L,k E B O,k A K D,k D A A,k E I A,k B S F,k B S J,k L B O,k B E S,k E T K,k J M R,k A K B,k B R F,k F A B,k F A J,k D Q L,k B T A,k J M K,k I F A,k I F E,k G T K,k E G Q,k B A T,k D L A,k J M S,k D F F,k D S L,k G T F,k F D I,k G D M,k G R Q,k L B Q,k E L S,k E O T,k F R L,k A K I,k D A F,k G G Q]), ([N K M Q,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k K K M,k K R J,k K T D,k L A B,k L B L,k L B R,k B E T,k D S F,k A A K,k A A O,k B S F,k A T L,k B S A,k F F S,k F O R,k B E S,k G E T,k A T M,k I F E,k B T B,k L B M,k D L A,k F E R,k G A O,k J K A,k D T J]),
  ([P J Q S,P E G K,P M O R,P I K O,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k L A B,k L B B,k L B L,k L B S,k B Q T,k B E T,k D Q S,k D S F,k E B L,k A K D,k D A A,k A A K,k A D G,k B S F,k B S J,k B I J,k F K G,k B M M,k B Q S,k B E S,k E T K,k B G R,k A K B,k E O T,k G E T,k B I D,k A L R,k B M L,k B T A,k G O T,k G Q D,k F G M,k F G O,k G E J,k J G Q,k J I B,k J I F,k J J M,k F A R,k F B A,k D M G,k I I R,k I Q L,k D F R,k D K J,k D A D,k E T S,k F R K,k I F L,k E L S,k D F K,k G D L,k J D O,k G T D,k D Q L]), ([N G K O,N D J M,P O R S,P M O R,N K O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k K T D,k L A O,k L B S,k B E F,k D L T,k D S F,k E B O,k A A K,k B S F,k B S J,k E A R,k E T K,k B M Q,k F D G,k F K B,k F G T,k G E T,k D I T,k A L R,k D M G,k L B T,k F G K,k G E J,k J L G,k J F L,k J F O,k F A J,k G R Q,k I F Q,k D Q L,k D F K,k J D K]),
  ([P G K O,P O R S,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K R J,k L B S,k B E T,k D S F,k A A K,k B S F,k B E S,k E T K,k F K B,k F Q J,k B B B,k D L A,k L A Q,k B E A,k B A T,k G E J,k J L G,k D F F,k F A R,k I I L]), ([N J Q S,P O R S,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k K T D,k L A O,k B Q T,k J L G,k L B S,k L D B,k B E T,k D S F,k E B L,k A A K,k B S F,k B S J,k B Q S,k B E S,k E T K,k B I F,k F D G,k F K B,k G E T,k B I D,k D L A,k F G K,k F G R,k G E J,k J F L,k J F T,k J G A,k F A J,k J O E,k B B R,k D M G,k B B T,k I F Q,k B E E,k D F K,k E A R,k B B M,k J F O,k J F R,k G R Q,k D Q L]),
  ([P O R S,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K K M,k K R J,k K T D,k L A O,k L B J,k L B S,k L D B,k L D D,k B E T,k D I R,k D S F,k E B L,k D A A,k A A K,k B S F,k B S J,k B M M,k B E S,k E T K,k E O T,k B I F,k F D G,k F K B,k F Q J,k G E T,k B M L,k D F G,k A K K,k D L A,k F D F,k L D A,k F G O,k G E J,k J G S,k J J M,k F A R,k G J E,k J O G,k I I L,k I I R,k A O L,k D M G,k D L R,k D Q L,k I F J,k G Q D,k D F K,k J D O]), ([P J Q S,P K M Q,P Q S T,P E O R,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k L A O,k B M M,k B E T,k D A M,k D I R,k D Q S,k D S F,k E B L,k A A F,k B Q G,k A K D,k D A A,k A A K,k E I A,k B S F,k B S K,k B M L,k B E S,k E S S,k A O S,k E T K,k E G E,k A K B,k E O T,k B I F,k F K B,k G E T,k F D F,k F M E,k J E F,k B T A,k G S Q,k D L A,k D M F,k J G T,k J B G,k G E J,k D F F,k F A Q,k I I L,k D L R,k G Q D,k J D A,k J D B,k E G K,k D A I,k J G Q,k F R L,k G T E,k E L R,k G D L]),
  ([P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k L A O,k L B L,k L B S,k L D E,k B E T,k D S F,k E B L,k A K D,k A A K,k E I A,k B S F,k B S K,k D Q R,k E G Q,k B E S,k A K B,k F D G,k F K B,k L D F,k A J M,k G R R,k D L A,k B M K,k F G K,k J E Q,k J F O,k D J D,k J Q J]), ([N J Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K M,k K R J,k K T D,k L A O,k L B B,k L D G,k B E T,k D I R,k D S F,k E B O,k A A F,k D A A,k A A K,k A A O,k B S F,k B S G,k B S J,k E G T,k B E S,k F B T,k B Q B,k E G E,k G E T,k B F A,k E D F,k E G K,k B T B,k B K F,k E O G,k J L E,k J L F,k G G R,k D O B,k L A F,k F D I,k D L A,k B T R,k F E M,k G G O,k J E F,k J F T,k D T G,k E O E,k J F S,k G R S,k J M O,k D Q L])
]
private def rs21 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K M,k K R J,k K T D,k L A O,k L B B,k L D G,k L D I,k B E T,k D I R,k D Q S,k D S F,k A A F,k D A A,k A A K,k B S F,k B S G,k E G T,k B E S,k F B T,k F D E,k A O S,k E T K,k E A S,k E G E,k E D F,k J E F,k E O G,k F L K,k B O E,k E A B,k G G R,k B D K,k B O D,k G G Q,k L A F,k B D A,k D L T,k D L A,k D F F,k G E J,k I I M,k F A R])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15)))) (.node (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18))) (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p6.1⟩
  have he7 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p6.2⟩
  have he8 : EvalCl fn [N D J K,N I K M] := by by_contra hne; exact p7 ⟨(by cases hv : fn 2 7 8 <;> first | rfl | exact absurd ⟨N D J K, by simp, hv⟩ hne), (by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [P D J K] := ⟨P D J K, List.Mem.head _, p8⟩
  have he10 : EvalCl fn [N B D F] := ⟨N B D F, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 4 <;> first | rfl | exact absurd hv p9⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2.main
