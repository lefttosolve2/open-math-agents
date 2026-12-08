import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (3548 original clauses, 751
learned clauses, 22917 unit-propagation hints, max 97 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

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

private def initClausesT : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [P I L Q], [P E F G], [N R S T,N J K M], [N R S T], [P M Q S]]
private def initClausesF : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [P I L Q], [P E F G], [N R S T,N J K M], [N R S T], [N M Q S]]

private def spT0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m3F A B D J, .m2F A B E F,
  .m3F A B E F, .m1T A B E G, .m1F A B E J, .m3F A B L Q, .m1F A D E F, .m3F A D E F, .m3F A D E I, .m1F A D E J,
  .m3F A D F L, .m3F A D F Q, .m1F A D G I, .m3F A D G Q, .m1T A D I J, .m3F A D L Q, .m2T A E F G, .m3T A E F G,
  .m3T A E G J, .m3F A F G I, .m3F A F L Q, .m3F A L M Q, .m3F A L O Q, .m1T B D E F, .m3T B D E F, .m1T B D E G
]
private def spT1 : List (OrigSpec) := [
  .m2T B D E G, .m3T B D E G, .m3T B D E J, .m1T B D F G, .m2T B D F G, .m3T B D F G, .m1F B D F I, .m1T B D F I,
  .m2F B D F I, .m3F B D F I, .m3T B D F I, .m1F B D F J, .m1F B D F K, .m2T B D F K, .m3T B D F K, .m1T B D F L,
  .m2F B D F L, .m3F B D F L, .m1F B D G I, .m3F B D G I, .m1F B D G J, .m1T B D G J, .m3T B D G J, .m3T B D G K,
  .m3F B D G L, .m1T B D I J, .m3T B D I J, .m3F B D I K, .m3F B D I L, .m3F B D I Q, .m1F B D L Q, .m3F B D L Q
]
private def spT2 : List (OrigSpec) := [
  .m1T B E F G, .m3T B E F G, .m2F B E F I, .m3T B E F I, .m1T B E F K, .m2F B E F L, .m3F B E F L, .m2F B E G I,
  .m3T B E G J, .m1F B F G I, .m3F B F G I, .m3F B F G J, .m3T B F I L, .m2F B F L Q, .m3F B F L Q, .m3T B G I J,
  .m1T B G I K, .m1T B G J O, .m3T B G K O, .m3T B J K R, .m3F B L M Q, .m3F B L O Q, .m1F D E F G, .m2T D E F G,
  .m3T D E F G, .m1F D E F I, .m2F D E F I, .m1F D E F J, .m1F D E F K, .m2F D E F K, .m2F D E F L, .m3F D E F L
]
private def spT3 : List (OrigSpec) := [
  .m2F D E F M, .m1F D E F Q, .m2F D E F Q, .m3F D E F Q, .m1F D E G I, .m1T D E G I, .m2F D E G I, .m3T D E G I,
  .m1F D E G J, .m2T D E G J, .m1F D E G K, .m2F D E G K, .m3F D E G K, .m2F D E G L, .m2F D E I K, .m3F D E I K,
  .m2F D E I L, .m3F D E I L, .m1F D E J Q, .m1F D E L Q, .m2F D E M Q, .m2F D F G I, .m2T D F G I, .m3F D F G I,
  .m2F D F G J, .m2T D F G J, .m3F D F G J, .m3T D F G J, .m1F D F G K, .m3F D F G K, .m1T D F G L, .m2F D F G L
]
private def spT4 : List (OrigSpec) := [
  .m3F D F G L, .m2T D F G M, .m2F D F G Q, .m3T D F G Q, .m2F D F I J, .m2T D F I J, .m3F D F I J, .m3T D F I J,
  .m1F D F I K, .m2F D F I K, .m3F D F I K, .m2F D F I L, .m3F D F I L, .m2F D F I Q, .m3F D F I Q, .m2T D F J K,
  .m1F D F J M, .m3T D F J M, .m2F D F K Q, .m3F D F K Q, .m2F D F L M, .m3F D F L M, .m2F D F L O, .m1F D F L Q,
  .m2F D F L Q, .m3F D F L Q, .m3T D G I J, .m2F D G I K, .m3F D G I K, .m2F D G I L, .m3F D G I L, .m1F D G I Q
]
private def spT5 : List (OrigSpec) := [
  .m1F D G L Q, .m2T D G L Q, .m2T D I J M, .m3T D I J M, .m1F D I K Q, .m2F D I K Q, .m3F D I K Q, .m2F D I L M,
  .m1T D I L Q, .m2T D I L Q, .m3T D I L Q, .m3F D I O Q, .m2F D J K L, .m3F D J K L, .m3T D J K R, .m2T D K L Q,
  .m3F D K M Q, .m3F D K O Q, .m3F D L M Q, .m3F D L O Q, .m3F D L O R, .m1T D L Q S, .m1T E F G I, .m3T E F G I,
  .m1T E F G J, .m2T E F G J, .m3T E F G J, .m1T E F G K, .m2T E F G K, .m3T E F G K, .m1T E F I J, .m2T E F I J
]
private def spT6 : List (OrigSpec) := [
  .m3T E F I J, .m1T E F I K, .m2F E F I K, .m3T E F I K, .m1F E F I L, .m1T E F I M, .m1T E F I O, .m2T E F J K,
  .m2T E F J M, .m1F E F K L, .m2T E F K O, .m2T E F K R, .m2T E F Q R, .m1F E G I J, .m1T E G I J, .m2T E G I J,
  .m3T E G I J, .m1T E G I K, .m3F E G I K, .m3T E G I K, .m1F E G I L, .m3F E G I T, .m2F E G J K, .m2T E G J K,
  .m3F E G J K, .m3T E G J K, .m2T E G J M, .m3T E G J M, .m3T E G J O, .m1F E G K M, .m1T E G K M, .m3T E G K M
]
private def spT7 : List (OrigSpec) := [
  .m1T E G O T, .m2F E I J K, .m3F E I J K, .m2F E I J L, .m1T E I J M, .m2F E I J M, .m2T E I J M, .m2T E I K M,
  .m2T E I L O, .m2T E J K M, .m3T E J K M, .m1T E J K O, .m3T E J K O, .m3T E J K R, .m3T E J M O, .m2F E J M Q,
  .m3F E J M Q, .m2T E J O R, .m2T E K L M, .m3T E K L M, .m3T E K M O, .m3F E K M Q, .m3F E L M Q, .m3T E O Q T,
  .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L
]
private def spT8 : List (OrigSpec) := [
  .m3F F G I L, .m3F F G I M, .m1F F G I Q, .m1F F G I R, .m1F F G J K, .m1T F G J K, .m2F F G J K, .m2T F G J K,
  .m3F F G J K, .m1F F G J M, .m2F F G J M, .m3F F G J M, .m3T F G J M, .m1F F G J Q, .m2F F G J Q, .m1F F G J R,
  .m2F F G K L, .m3T F G K Q, .m2F F G L Q, .m1F F G O Q, .m1T F G Q R, .m1F F I J K, .m2F F I J K, .m3F F I J K,
  .m2F F I J L, .m1T F I J M, .m2T F I J M, .m3T F I J M, .m2T F I J O, .m2T F I J R, .m2F F I K L, .m3F F I K L
]
private def spT9 : List (OrigSpec) := [
  .m2T F I K M, .m3F F I K M, .m3T F I K O, .m1F F I K Q, .m2F F I K Q, .m3F F I K Q, .m1F F I K R, .m2F F I K R,
  .m3F F I K R, .m3F F I K T, .m2T F I L O, .m3T F I L O, .m1T F I L Q, .m2T F I L Q, .m3T F I L Q, .m2F F I L T,
  .m3F F I L T, .m2F F I M Q, .m3F F I M Q, .m3F F I O Q, .m1F F I O R, .m2F F I O R, .m3F F I O R, .m2T F I Q R,
  .m2F F J K L, .m3F F J K L, .m2T F J K M, .m3T F J K M, .m1T F J L M, .m2F F J M O, .m2F F J M Q, .m2F F J O Q
]
private def spT10 : List (OrigSpec) := [
  .m3T F J O Q, .m2T F J O R, .m2F F J Q T, .m3F F J Q T, .m3T F K L O, .m3F F K M O, .m3T F K M O, .m3F F K M Q,
  .m3F F K M R, .m2F F K O Q, .m3F F K O Q, .m1F F K O R, .m3F F K O R, .m2F F K Q T, .m3F F K Q T, .m3F F L M O,
  .m1F F L M Q, .m3F F L M Q, .m3F F L M T, .m1F F L O Q, .m2F F L O Q, .m3F F L O Q, .m3F F L O R, .m1T F L Q R,
  .m2T F L Q R, .m3T F L Q R, .m3F F L Q T, .m3F F M Q T, .m2F F M R T, .m1T G I J K, .m2F G I J K, .m1T G I J L
]
private def spT11 : List (OrigSpec) := [
  .m1T G I J M, .m2T G I J M, .m3T G I J M, .m1T G I J O, .m2T G I J O, .m1T G I J Q, .m1F G I K L, .m1T G I K L,
  .m3F G I K L, .m3T G I K L, .m2F G I K M, .m2T G I K M, .m3T G I K M, .m2T G I K O, .m3T G I K O, .m2T G I K R,
  .m1F G I L M, .m1T G I L M, .m1T G I L Q, .m2T G I L Q, .m2F G I L T, .m3F G I L T, .m3T G I M O, .m2F G I M Q,
  .m3F G I M S, .m2T G I Q R, .m3T G I Q R, .m1T G I R S, .m2T G I R S, .m2F G J K L, .m3F G J K L, .m1T G J K M
]
private def spT12 : List (OrigSpec) := [
  .m2F G J K M, .m2T G J K M, .m3F G J K M, .m3T G J K M, .m1T G J K O, .m2T G J K O, .m3T G J K O, .m2F G J K Q,
  .m3F G J K Q, .m3T G J K Q, .m2T G J K R, .m3T G J K R, .m2T G J K S, .m1T G J L M, .m2T G J L M, .m3T G J L M,
  .m3T G J M O, .m2F G J M Q, .m3F G J M Q, .m2T G J M R, .m3T G J M R, .m3T G J O R, .m2T G J Q R, .m3T G J Q R,
  .m1T G J R S, .m2T G J R S, .m3T G J R S, .m1T G K L M, .m3T G K L O, .m2T G K M O, .m3F G K M O, .m3T G K M O
]
private def spT13 : List (OrigSpec) := [
  .m3F G K M Q, .m3T G K M Q, .m2F G K O Q, .m3T G K O Q, .m3F G K O R, .m3F G K O S, .m1T G K Q S, .m2T G K R S,
  .m3T G K R S, .m3F G L M Q, .m2F G M O Q, .m2T G M R S, .m2T G O R S, .m3T G O R S, .m2F I J K L, .m3F I J K L,
  .m1F I J K M, .m2F I J K M, .m2T I J K M, .m3F I J K M, .m1F I J K O, .m2F I J K O, .m3F I J K O, .m1F I J K Q,
  .m2F I J K Q, .m3F I J K Q, .m1F I J K R, .m3F I J K R, .m2F I J L Q, .m2F I J M O, .m3F I J M O, .m1F I J M Q
]
private def spT14 : List (OrigSpec) := [
  .m2F I J M Q, .m3F I J M Q, .m1F I J M R, .m3F I J M R, .m2F I J O Q, .m2F I J Q T, .m3F I J Q T, .m3T I K L M,
  .m1T I K L Q, .m1F I K L T, .m2F I K L T, .m2T I K L T, .m3T I K L T, .m1F I K M O, .m2F I K M O, .m2T I K M O,
  .m3F I K M O, .m3T I K M O, .m1F I K M Q, .m2F I K M Q, .m3F I K M Q, .m3T I K M Q, .m1T I K M R, .m2F I K M R,
  .m3F I K M R, .m3T I K M T, .m1F I K O Q, .m2F I K O Q, .m3F I K O Q, .m1F I K O R, .m1T I K O R, .m2F I K O R
]
private def spT15 : List (OrigSpec) := [
  .m3F I K O R, .m3T I K O T, .m2T I K Q R, .m3F I K Q R, .m2F I K Q S, .m3F I K Q S, .m3T I K Q S, .m1F I K Q T,
  .m2T I K Q T, .m3F I K Q T, .m3T I K Q T, .m2T I K R S, .m1F I L M O, .m1F I L M Q, .m3F I L M Q, .m3F I L M T,
  .m2T I L O Q, .m1T I L O T, .m3T I L O T, .m1T I L Q R, .m2T I L Q R, .m3T I L Q R, .m1T I L Q T, .m3T I L Q T,
  .m1F I M O R, .m2T I M O R, .m2T I M O T, .m3T I M O T, .m1F I M Q R, .m2F I M Q T, .m3F I M Q T, .m2T I M R S
]
private def spT16 : List (OrigSpec) := [
  .m3T I M R S, .m2F I O Q T, .m3F I O Q T, .m3T I O Q T, .m2T I O R S, .m3T I O R S, .m1F J K L M, .m1F J K L Q,
  .m3F J K L Q, .m1F J K M O, .m1T J K M O, .m2T J K M O, .m3F J K M O, .m3T J K M O, .m1T J K M Q, .m2T J K M Q,
  .m3F J K M Q, .m3T J K M Q, .m2T J K M R, .m1T J K M S, .m2T J K M S, .m1T J K O Q, .m2F J K O Q, .m3F J K O Q,
  .m3T J K O Q, .m3F J K O R, .m2T J K Q R, .m3T J K Q R, .m3T J K Q S, .m1T J K R S, .m2T J K R S, .m3T J K R S
]
private def spT17 : List (OrigSpec) := [
  .m2T J L Q R, .m1T J M O Q, .m2F J M O Q, .m3T J M O Q, .m2T J M O R, .m3F J M O R, .m2T J M Q R, .m3T J M Q R,
  .m3T J M Q S, .m2F J M Q T, .m3F J M Q T, .m2T J M R S, .m3T J M R S, .m3F J O Q T, .m2T J O R S, .m3T J O R S,
  .m2F J O R T, .m3T K L M S, .m2T K L Q R, .m3T K L Q R, .m3T K L Q S, .m1T K L Q T, .m2T K L R S, .m1T K M O Q,
  .m2F K M O Q, .m3T K M O Q, .m1F K M O R, .m3F K M O S, .m2T K M Q S, .m3T K M Q S, .m2F K M Q T, .m3F K M Q T
]
private def spT18 : List (OrigSpec) := [
  .m2F K M R S, .m2T K M R S, .m3F K M R S, .m2F K M R T, .m2F K M S T, .m1T K O Q R, .m2F K O Q R, .m1T K O Q S,
  .m2T K O Q S, .m3T K O Q S, .m2F K O Q T, .m3F K O Q T, .m2T K O R S, .m3T K O R S, .m2F K O R T, .m3F K O R T,
  .m1F K O S T, .m2F K O S T, .m3F K O S T, .m1F K Q R S, .m2F K Q R S, .m3F K Q R S, .m2F K Q R T, .m3T K Q R T,
  .m2F K R S T, .m3F K R S T, .m1F L M O R, .m3F L M O S, .m2F L M Q T, .m3F L M Q T, .m2F L M R S, .m3F L M R S
]
private def spT19 : List (OrigSpec) := [
  .m2F L M S T, .m3T L O Q S, .m2F L O Q T, .m2T L O R S, .m3F L O R T, .m2F L O S T, .m3F L O S T, .m2F L Q R S,
  .m3F L Q R S, .m3T L Q R T, .m2F L Q S T, .m3F L Q S T, .m1T M O Q R, .m1T M O Q S, .m2F M O Q T, .m2T M O Q T,
  .m3F M O Q T, .m3T M O Q T, .m2T M O R S, .m3T M O R S, .m2F M O R T, .m1F M O S T, .m2F M O S T, .m1F M Q R S,
  .m3F M Q R S, .m1T M Q R T, .m2F M Q R T, .m1T M Q S T, .m3T M Q S T, .m2F M R S T, .m3F M R S T, .m2F O Q R S
]
private def spT20 : List (OrigSpec) := [
  .m3F O Q R S, .m2F O Q R T, .m1T O Q S T, .m3T O Q S T, .m1T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F,
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D E O, .k5 A B D F G,
  .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D G J, .k5 A B D G K, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J,
  .k5 A B D J K, .k5 A B D J M, .k5 A B D L M, .k5 A B D L Q, .k5 A B E F G, .k5 A B E G J, .k5 A B E G K, .k5 A B E G M
]
private def spT21 : List (OrigSpec) := [
  .k5 A B E I J, .k5 A B E I K, .k5 A B E J K, .k5 A B E J M, .k5 A B E J O, .k5 A B F G J, .k5 A B F Q R, .k5 A B G I J,
  .k5 A B G J M, .k5 A B G K O, .k5 A B J M R, .k5 A B J R S, .k5 A D E F G, .k5 A D E G J, .k5 A D E G K, .k5 A D E G M,
  .k5 A D E J K, .k5 A D E J M, .k5 A D F G J, .k5 A D F G K, .k5 A D F I J, .k5 A D F I M, .k5 A D G I J, .k5 A D G M O,
  .k5 A D I J M, .k5 A D J K O, .k5 A D J M O, .k5 A D K M O, .k5 A E F G J, .k5 A E F G K, .k5 A E F G M, .k5 A E F I J
]
private def spT22 : List (OrigSpec) := [
  .k5 A E F I K, .k5 A E F I R, .k5 A E F J O, .k5 A E F M O, .k5 A E G I J, .k5 A E G J M, .k5 A E G J R, .k5 A E G K O,
  .k5 A E G M O, .k5 A E J K M, .k5 A E J M O, .k5 A E J R S, .k5 A F G I J, .k5 A F I K M, .k5 A F J M O, .k5 A G I J M,
  .k5 A G I K M, .k5 A G I K O, .k5 A G J R S, .k5 A I J R S, .k5 A J K Q R, .k5 A J K R S, .k5 A L M Q S, .k5 B D E F G,
  .k5 B D E F I, .k5 B D E F J, .k5 B D E G J, .k5 B D E G K, .k5 B D E G L, .k5 B D E G M, .k5 B D E I J, .k5 B D E I M
]
private def spT23 : List (OrigSpec) := [
  .k5 B D E J K, .k5 B D E J M, .k5 B D E J O, .k5 B D E K M, .k5 B D E K O, .k5 B D E K R, .k5 B D E L M, .k5 B D E L O,
  .k5 B D E L Q, .k5 B D E Q R, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G O, .k5 B D F G Q, .k5 B D F I J,
  .k5 B D F I K, .k5 B D F I M, .k5 B D F I O, .k5 B D F I Q, .k5 B D F J K, .k5 B D F J M, .k5 B D F J O, .k5 B D F J R,
  .k5 B D F K M, .k5 B D F K O, .k5 B D F K Q, .k5 B D F K R, .k5 B D F L M, .k5 B D F L O, .k5 B D F L Q, .k5 B D F M O
]
private def spT24 : List (OrigSpec) := [
  .k5 B D F Q R, .k5 B D G I J, .k5 B D G J K, .k5 B D G J M, .k5 B D G K M, .k5 B D G K O, .k5 B D G K R, .k5 B D G L O,
  .k5 B D G M O, .k5 B D I J M, .k5 B D I J O, .k5 B D I J Q, .k5 B D I J R, .k5 B D I K M, .k5 B D I K O, .k5 B D I K R,
  .k5 B D I M O, .k5 B D J K M, .k5 B D J K O, .k5 B D J K S, .k5 B D J L M, .k5 B D J M O, .k5 B D J M S, .k5 B D J Q R,
  .k5 B D J R S, .k5 B D K M O, .k5 B D K M S, .k5 B D K Q R, .k5 B D L M S, .k5 B D M O S, .k5 B E F G J, .k5 B E F G K
]
private def spT25 : List (OrigSpec) := [
  .k5 B E F G M, .k5 B E F G O, .k5 B E F I J, .k5 B E F J K, .k5 B E F J M, .k5 B E F J O, .k5 B E F K M, .k5 B E G I J,
  .k5 B E G J K, .k5 B E G J M, .k5 B E G J O, .k5 B E G J R, .k5 B E G K M, .k5 B E G K O, .k5 B E G M O, .k5 B E I J M,
  .k5 B E I J O, .k5 B E I K M, .k5 B E I K O, .k5 B E I K R, .k5 B E I M O, .k5 B E J K M, .k5 B E J M O, .k5 B E J M R,
  .k5 B E J R S, .k5 B E K M O, .k5 B E K R S, .k5 B F G J K, .k5 B F G J M, .k5 B F G J O, .k5 B F G K O, .k5 B F G L O
]
private def spT26 : List (OrigSpec) := [
  .k5 B F I J M, .k5 B F I J O, .k5 B F I K M, .k5 B F I K O, .k5 B F I K R, .k5 B F I L O, .k5 B F I Q R, .k5 B F J K M,
  .k5 B F J M O, .k5 B F K M O, .k5 B G I J M, .k5 B G I J O, .k5 B G I K M, .k5 B G I K O, .k5 B G I K R, .k5 B G I L O,
  .k5 B G I R S, .k5 B G J K M, .k5 B G J M O, .k5 B G J O Q, .k5 B G J R S, .k5 B G K M O, .k5 B G K R S, .k5 B G O R S,
  .k5 B J K M O, .k5 B J K Q R, .k5 B J K Q S, .k5 B J K R S, .k5 B J M Q S, .k5 B J M R S, .k5 B J O R S, .k5 B L M Q S
]
private def spT27 : List (OrigSpec) := [
  .k5 D E G I J, .k5 D E J M O, .k5 D F G I J, .k5 D F G J K, .k5 D F G J M, .k5 D F G J O, .k5 D F G K M, .k5 D F G K O,
  .k5 D F G L Q, .k5 D F G M O, .k5 D F I J M, .k5 D F I J O, .k5 D F I K M, .k5 D F I K O, .k5 D F I L M, .k5 D F I L O,
  .k5 D F I M O, .k5 D F I M R, .k5 D F I Q R, .k5 D F J K M, .k5 D F J K O, .k5 D F J L O, .k5 D F J M O, .k5 D F J Q R,
  .k5 D F K M O, .k5 D F K M R, .k5 D F K M T, .k5 D F K Q R, .k5 D F L Q R, .k5 D F M Q R, .k5 D F M Q S, .k5 D F O Q R
]
private def spT28 : List (OrigSpec) := [
  .k5 D F O R S, .k5 D G I J M, .k5 D G I K M, .k5 D G I K O, .k5 D G I L O, .k5 D G I Q R, .k5 D G J K M, .k5 D G J K O,
  .k5 D G J M O, .k5 D G J R S, .k5 D G K M O, .k5 D G L M O, .k5 D G M R S, .k5 D I K L M, .k5 D I K M O, .k5 D I K M S,
  .k5 D I K Q R, .k5 D I K R S, .k5 D I L Q R, .k5 D I M Q S, .k5 D I O R S, .k5 D J K M O, .k5 D J K Q R, .k5 D J K Q T,
  .k5 D J K R S, .k5 D J M Q R, .k5 D J M Q S, .k5 D J O R S, .k5 D L M Q S, .k5 D L O Q S, .k5 D L O R S, .k5 D M O R S
]
private def spT29 : List (OrigSpec) := [
  .k5 E F G I J, .k5 E F G J K, .k5 E F G J L, .k5 E F G J M, .k5 E F G J O, .k5 E F G K L, .k5 E F G K M, .k5 E F G K O,
  .k5 E F G K Q, .k5 E F G K R, .k5 E F G L M, .k5 E F G L Q, .k5 E F G M O, .k5 E F G M R, .k5 E F G Q R, .k5 E F G R S,
  .k5 E F I J M, .k5 E F I J O, .k5 E F I K M, .k5 E F I K O, .k5 E F I K Q, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O,
  .k5 E F I M O, .k5 E F I M R, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K M, .k5 E F J K O, .k5 E F J K Q, .k5 E F J K R
]
private def spT30 : List (OrigSpec) := [
  .k5 E F J K S, .k5 E F J L Q, .k5 E F J M O, .k5 E F J Q R, .k5 E F J R S, .k5 E F K L M, .k5 E F K M O, .k5 E F K M S,
  .k5 E F K Q R, .k5 E F K R S, .k5 E F L M R, .k5 E F L Q R, .k5 E F M Q R, .k5 E F M Q S, .k5 E F M R S, .k5 E F O Q R,
  .k5 E F O R S, .k5 E G I J M, .k5 E G I J O, .k5 E G I J R, .k5 E G I J S, .k5 E G I K M, .k5 E G I K O, .k5 E G I K Q,
  .k5 E G I K R, .k5 E G I L M, .k5 E G I L O, .k5 E G I M O, .k5 E G I M R, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K M
]
private def spT31 : List (OrigSpec) := [
  .k5 E G J K O, .k5 E G J K Q, .k5 E G J K R, .k5 E G J K S, .k5 E G J L M, .k5 E G J M O, .k5 E G J M Q, .k5 E G J M R,
  .k5 E G J M S, .k5 E G J O R, .k5 E G J Q R, .k5 E G J R S, .k5 E G J R T, .k5 E G J S T, .k5 E G K M O, .k5 E G K M R,
  .k5 E G K Q R, .k5 E G K R S, .k5 E G M O S, .k5 E G M Q R, .k5 E G M Q S, .k5 E G M R S, .k5 E G O R S, .k5 E G O S T,
  .k5 E I J R S, .k5 E I K L M, .k5 E I K M O, .k5 E I K M Q, .k5 E I K M R, .k5 E I K Q R, .k5 E I K Q S, .k5 E I K R S
]
private def spT32 : List (OrigSpec) := [
  .k5 E I L Q R, .k5 E I M Q R, .k5 E I M Q S, .k5 E I M R S, .k5 E I O R S, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M R,
  .k5 E J K O T, .k5 E J K Q R, .k5 E J K Q S, .k5 E J K Q T, .k5 E J K R S, .k5 E J K R T, .k5 E J M O Q, .k5 E J M O T,
  .k5 E J M Q R, .k5 E J M Q S, .k5 E J M Q T, .k5 E J M R S, .k5 E J O Q R, .k5 E J O Q S, .k5 E J O R S, .k5 E K L Q R,
  .k5 E K M Q R, .k5 E K M Q S, .k5 E K O Q R, .k5 E K O Q S, .k5 E K O R S, .k5 E M O Q R, .k5 E M O Q T, .k5 E M O R S
]
private def spT33 : List (OrigSpec) := [
  .k5 F G I K M, .k5 F I J M O, .k5 F I K L M, .k5 F I K M O, .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R S, .k5 F I L Q R,
  .k5 F I L Q S, .k5 F I M Q R, .k5 F I M Q S, .k5 F I M R S, .k5 F I O Q T, .k5 F I O R S, .k5 F J K M O, .k5 F J K M R,
  .k5 F J K Q R, .k5 F J K Q S, .k5 F J K R S, .k5 F J L Q R, .k5 F J M Q R, .k5 F J M Q S, .k5 F J O Q R, .k5 F J O Q S,
  .k5 F J O R S, .k5 F K L Q R, .k5 F K M Q R, .k5 F K M Q S, .k5 F K O Q R, .k5 F K O Q S, .k5 F K O R S, .k5 F L M Q S
]
private def spT34 : List (OrigSpec) := [
  .k5 F L O Q S, .k5 F L O Q T, .k5 F M O Q R, .k5 G I J M O, .k5 G I J M R, .k5 G I J M S, .k5 G I J O S, .k5 G I J Q R,
  .k5 G I J R S, .k5 G I K L M, .k5 G I K M O, .k5 G I K M Q, .k5 G I K M R, .k5 G I K O S, .k5 G I K O T, .k5 G I K Q R,
  .k5 G I K Q S, .k5 G I K R S, .k5 G I L O Q, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I M Q R, .k5 G I M Q S,
  .k5 G I M R S, .k5 G I M S T, .k5 G I O Q R, .k5 G I O Q S, .k5 G I O R S, .k5 G I O S T, .k5 G J K M O, .k5 G J K M Q
]
private def spT35 : List (OrigSpec) := [
  .k5 G J K M R, .k5 G J K M S, .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K Q T, .k5 G J K R S, .k5 G J K R T,
  .k5 G J L Q R, .k5 G J M Q R, .k5 G J M Q S, .k5 G J M R S, .k5 G J O Q R, .k5 G J O R S, .k5 G K L Q R, .k5 G K M Q R,
  .k5 G K M Q S, .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O Q T, .k5 G K O R S, .k5 G L M Q S, .k5 G M O Q R,
  .k5 G M O Q S, .k5 G M O Q T, .k5 G M O R S, .k5 I J L Q T, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M Q T, .k5 I K M R S
]
private def spT36 : List (OrigSpec) := [
  .k5 I K O Q R, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L Q R T,
  .k5 I M O Q R, .k5 I M O Q S, .k5 I M O Q T, .k5 I M O R S, .k5 J K M Q R, .k5 J K M Q S, .k5 J K M Q T, .k5 J K M R S,
  .k5 J K M R T, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O R S, .k5 J M O Q R, .k5 J M O Q S, .k5 J M O Q T, .k5 J M O R S,
  .k5 J M Q S T, .k5 K L M O T, .k5 K L M Q S, .k5 K L M Q T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S
]
private def spT37 : List (OrigSpec) := [
  .k6 A B D F G I, .k6 A B D F G R, .k6 A B D F I K, .k6 A B D F I L, .k6 A B D F I T, .k6 A B D F J L, .k6 A B D F J M, .k6 A B D F J O,
  .k6 A B D F K L, .k6 A B D F K O, .k6 A B D F L M, .k6 A B D F L O, .k6 A B D F L Q, .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F M Q,
  .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F O T, .k6 A B D F Q T, .k6 A B D F R T, .k6 A B D G I L, .k6 A B D G I T, .k6 A B D G K L,
  .k6 A B D G L T, .k6 A B D I J K, .k6 A B D I K L, .k6 A B D I L T, .k6 A B D I M Q, .k6 A B D I O Q, .k6 A B D J K L, .k6 A B D K L T
]
private def spT38 : List (OrigSpec) := [
  .k6 A B D L M O, .k6 A B D L M Q, .k6 A B D L O Q, .k6 A B D L O R, .k6 A B D L Q R, .k6 A B D L Q T, .k6 A B D L R S, .k6 A B D M Q T,
  .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F I L, .k6 A B E F K L, .k6 A B E F L Q, .k6 A B E F L T, .k6 A B E G I L, .k6 A B E G L T,
  .k6 A B F G I L, .k6 A B F I L T, .k6 A B F I M Q, .k6 A B F I Q T, .k6 A B F L M Q, .k6 A B F L O Q, .k6 A B F L O R, .k6 A B G I L T,
  .k6 A B G L Q T, .k6 A B L M Q T, .k6 A B Q R S T, .k6 A D E F L Q, .k6 A D E F L T, .k6 A D E I K L, .k6 A D E J K L, .k6 A D F G I L
]
private def spT39 : List (OrigSpec) := [
  .k6 A D F I L T, .k6 A D F K L T, .k6 A D F L M Q, .k6 A D F L O Q, .k6 A D F L Q T, .k6 A D I K L T, .k6 A D I K Q T, .k6 A D I M Q T,
  .k6 A D K Q S T, .k6 A D L M O Q, .k6 A D L M Q T, .k6 A D L O Q T, .k6 A D L R S T, .k6 A D Q R S T, .k6 A E F I K L, .k6 A E F I L T,
  .k6 A E F I Q T, .k6 A E F J K L, .k6 A E F K Q T, .k6 A E F L M Q, .k6 A E F L O Q, .k6 A E F L O R, .k6 A E F L Q T, .k6 A E G I K L,
  .k6 A E G I L T, .k6 A E G J K L, .k6 A E G L Q T, .k6 A F G I L T, .k6 A F I J K L, .k6 A F I K L T, .k6 A F I K Q T, .k6 A F J K L T
]
private def spT40 : List (OrigSpec) := [
  .k6 A F J K Q T, .k6 A F L M O Q, .k6 A F L M Q T, .k6 A F L O Q T, .k6 A F L Q S T, .k6 A F Q R S T, .k6 A I J K L T, .k6 A I J K Q T,
  .k6 A I J M Q T, .k6 A I K M Q T, .k6 A I K Q S T, .k6 A L M O Q T, .k6 A L Q R S T, .k6 B D F G I L, .k6 B D F I K L, .k6 B D F I L T,
  .k6 B D F K L T, .k6 B D F L M Q, .k6 B D F L O Q, .k6 B D F L Q T, .k6 B D F L S T, .k6 B D G I L T, .k6 B D G I Q T, .k6 B D G J K L,
  .k6 B D I J K L, .k6 B D I K L T, .k6 B D I K M Q, .k6 B D I K Q T, .k6 B D I L R S, .k6 B D I M Q T, .k6 B D I O Q T, .k6 B D J K Q T
]
private def spT41 : List (OrigSpec) := [
  .k6 B D J M Q T, .k6 B D K M Q T, .k6 B D L M O Q, .k6 B D L M Q T, .k6 B D L O Q T, .k6 B D L Q S T, .k6 B D L R S T, .k6 B D Q R S T,
  .k6 B E F I K L, .k6 B E F I L T, .k6 B E F I M Q, .k6 B E F J K L, .k6 B E F L M Q, .k6 B E F L Q T, .k6 B E G I K L, .k6 B E G I L T,
  .k6 B E G J K L, .k6 B E L O Q T, .k6 B F G I K L, .k6 B F G J K L, .k6 B F L M Q T, .k6 B F L O Q T, .k6 B F L R S T, .k6 B F Q R S T,
  .k6 B I K M Q T, .k6 B L Q R S T, .k6 D E F I K L, .k6 D E F I K T, .k6 D E F I L T, .k6 D E F I M O, .k6 D E F I O Q, .k6 D E F I Q T
]
private def spT42 : List (OrigSpec) := [
  .k6 D E F J K L, .k6 D E F K L T, .k6 D E F K Q T, .k6 D E F L M Q, .k6 D E F L O Q, .k6 D E F L O R, .k6 D E F L Q S, .k6 D E F L Q T,
  .k6 D E G I K L, .k6 D E G I L T, .k6 D E G I M Q, .k6 D E G I M R, .k6 D E G I O T, .k6 D E G J K L, .k6 D E G K L T, .k6 D E G L Q T,
  .k6 D E G M Q T, .k6 D E G O Q T, .k6 D E I J K L, .k6 D E I K L T, .k6 D E I K M Q, .k6 D E I K Q T, .k6 D E I L S T, .k6 D E I M Q T,
  .k6 D E I M R T, .k6 D E I O Q T, .k6 D E J K L T, .k6 D E J K Q T, .k6 D E J K R T, .k6 D E J L Q T, .k6 D E J M Q T, .k6 D E K L S T
]
private def spT43 : List (OrigSpec) := [
  .k6 D E K M Q T, .k6 D E K O Q T, .k6 D E L M Q T, .k6 D E L O Q T, .k6 D E L Q R S, .k6 D E Q R S T, .k6 D F G I K L, .k6 D F G I K O,
  .k6 D F G I K R, .k6 D F G I L M, .k6 D F G I L T, .k6 D F G I M O, .k6 D F G I M Q, .k6 D F G J K L, .k6 D F G J R T, .k6 D F G K L S,
  .k6 D F G K L T, .k6 D F G K M O, .k6 D F G K M Q, .k6 D F G K O Q, .k6 D F G K Q T, .k6 D F G K R T, .k6 D F G L M Q, .k6 D F G L Q T,
  .k6 D F G M Q T, .k6 D F G M S T, .k6 D F G Q S T, .k6 D F I J K L, .k6 D F I K L T, .k6 D F I K M Q, .k6 D F I K Q T, .k6 D F I M Q T
]
private def spT44 : List (OrigSpec) := [
  .k6 D F I O Q T, .k6 D F I Q S T, .k6 D F J K L T, .k6 D F J K Q T, .k6 D F J M Q T, .k6 D F K M Q T, .k6 D F K O Q T, .k6 D F K R S T,
  .k6 D F L M O Q, .k6 D F L M O R, .k6 D F L M Q T, .k6 D F L O Q T, .k6 D F L O R T, .k6 D F L Q R S, .k6 D F L Q S T, .k6 D F L R S T,
  .k6 D F Q R S T, .k6 D G I K M Q, .k6 D G I K Q T, .k6 D G J M Q T, .k6 D G M O Q T, .k6 D G Q R S T, .k6 D I J K L T, .k6 D I J K M Q,
  .k6 D I J K Q T, .k6 D I K M Q T, .k6 D I K O Q T, .k6 D I K Q R S, .k6 D I K Q S T, .k6 D I K R S T, .k6 D I M O Q T, .k6 D I M R S T
]
private def spT45 : List (OrigSpec) := [
  .k6 D I Q R S T, .k6 D K Q R S T, .k6 D L M O Q T, .k6 D L M R S T, .k6 D L Q R S T, .k6 E F L Q R S, .k6 E G J K L Q, .k6 E G J K L T,
  .k6 E G J K Q T, .k6 E G K O Q T, .k6 E G L O R T, .k6 E I J K L T, .k6 E I J K Q T, .k6 E I J M O R, .k6 E I J O Q T, .k6 E I K M Q T,
  .k6 E I K Q S T, .k6 E J K O Q T, .k6 E K Q R S T, .k6 E L M O Q T, .k6 E L Q R S T, .k6 F G I K L S, .k6 F G I K L T, .k6 F G I K M Q,
  .k6 F G I K Q S, .k6 F G I K Q T, .k6 F G I M O Q, .k6 F G I M Q T, .k6 F G I M R T, .k6 F G I M S T, .k6 F G I O Q T, .k6 F G I Q S T
]
private def spT46 : List (OrigSpec) := [
  .k6 F G J K L Q, .k6 F G J K L T, .k6 F G J K Q T, .k6 F G J M Q T, .k6 F G K L S T, .k6 F G K M Q T, .k6 F G K O Q T, .k6 F G K O S T,
  .k6 F G K Q S T, .k6 F G K R S T, .k6 F G L M O Q, .k6 F G L M Q T, .k6 F G L O Q T, .k6 F G L O R T, .k6 F G M O Q T, .k6 F G Q R S T,
  .k6 F I J K L Q, .k6 F I J K L T, .k6 F I J K M Q, .k6 F I J K Q T, .k6 F I J M Q T, .k6 F I J O Q T, .k6 F I K M Q T, .k6 F I K O Q T,
  .k6 F I K Q S T, .k6 F I K R S T, .k6 F I L R S T, .k6 F I M O Q T, .k6 F I Q R S T, .k6 F J M O Q T, .k6 F K Q R S T, .k6 F L M O Q T
]
private def spT47 : List (OrigSpec) := [
  .k6 F L M R S T, .k6 F L Q R S T, .k6 G I K M Q T, .k6 G J K L Q T, .k6 G J K M Q T, .k6 G J K O Q T, .k6 G J K O R T, .k6 G J K O S T,
  .k6 G J K Q R S, .k6 G J Q R S T, .k6 G K M O Q T, .k6 G K Q R S T, .k6 G L Q R S T, .k6 G M Q R S T, .k6 I J K L Q T, .k6 I J K L R S,
  .k6 I J K L S T, .k6 I J K M Q T, .k6 I J K M S T, .k6 I J K O Q T, .k6 I J K O R T, .k6 I J K O S T, .k6 I J K Q R S, .k6 I J K Q S T,
  .k6 I J L R S T, .k6 I J M O Q T, .k6 I J M O R T, .k6 I J M Q R S, .k6 I J M R S T, .k6 I J Q R S T, .k6 I K M O Q T, .k6 I K Q R S T
]
private def spT48 : List (OrigSpec) := [
  .k6 I O Q R S T, .k6 J M Q R S T, .k6 J O Q R S T, .k6 K M Q R S T, .k6 K O Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G D F B E,
  .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B G, .j44 A I D F B E, .j44 A I D F B G, .j44 A I D F E G, .j35 A I D B E F, .j35 A I F B D G,
  .j44 A J B D E F, .j44 A J D F B E, .j44 A J D F E G, .j44 A J D I B E, .j44 A J D I E F, .j44 A J F G B D, .j44 A J F I B D, .j44 A J F I E G,
  .j35 A J F B D G, .j35 A J I B D F, .j35 A J I B D G, .j44 A K B D E F, .j44 A K B D E G, .j44 A K D E B G, .j44 A K D F B E, .j44 A K F G B D
]
private def spT49 : List (OrigSpec) := [
  .j44 A K F I B D, .j35 A K F B D G, .j35 A K I B D F, .j44 A L B D E F, .j44 A L B D G I, .j44 A L B D J K, .j35 A L B B D F, .j35 A L B E F I,
  .j35 A L B E G K, .j35 A L D B E F, .j35 A L D B E I, .j35 A L D B G I, .j35 A L D B G K, .j35 A L D G I K, .j35 A L D G J K, .j35 A L F B D G,
  .j35 A L F B D I, .j35 A L F B E I, .j44 A M F G B D, .j44 A M F L J K, .j35 A M L B D F, .j35 A M L B D G, .j35 A M L B D I, .j35 A M L B D J,
  .j35 A M L B F G, .j35 A M L D E J, .j35 A M L D F J, .j35 A M L E F K, .j35 A M L I J K, .j35 A O L B D F, .j35 A O L B D J, .j35 A O L B E K
]
private def spT50 : List (OrigSpec) := [
  .j35 A O L E G M, .j35 A O L E J K, .j35 A Q B B D I, .j35 A Q B B D L, .j35 A Q B B F L, .j35 A Q B D F L, .j35 A Q B D L O, .j35 A Q D B E F,
  .j35 A Q D B F L, .j35 A Q D B J O, .j35 A Q D D F L, .j35 A Q D E F L, .j35 A Q D F L O, .j35 A Q D G J K, .j35 A Q D I J K, .j35 A Q F B D G,
  .j35 A Q F B D L, .j35 A Q L B D F, .j35 A Q L B D I, .j35 A Q L B D K, .j35 A Q L B D M, .j35 A Q L B F G, .j35 A Q L B F I, .j35 A Q L B F J,
  .j35 A Q L B F O, .j35 A Q L B J K, .j35 A Q L B J M, .j35 A Q L B J O, .j35 A Q L D E F, .j35 A Q L D F I, .j35 A Q L D F J, .j35 A Q L D F K
]
private def spT51 : List (OrigSpec) := [
  .j35 A Q L D I K, .j35 A Q L D I M, .j35 A Q L D J M, .j35 A Q L E G I, .j35 A Q L E G M, .j35 A Q L F G I, .j35 A Q L F G K, .j35 A Q L F I K,
  .j35 A Q L F I M, .j35 A Q L F I O, .j35 A Q L F K O, .j35 A Q L I J K, .j35 A Q L I J M, .j44 B I D E D F, .j44 B I D E E F, .j44 B I D F E G,
  .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j35 B J I D F G, .j44 B K D E G I, .j44 B K D F E G, .j44 B K D F F J,
  .j44 B K D F G I, .j44 B K D F G J, .j44 B K D I E F, .j44 B K D I E G, .j44 B K D I E J, .j44 B K D I G J, .j44 B K E F G J, .j44 B K F I E J
]
private def spT52 : List (OrigSpec) := [
  .j44 B L D E D F, .j44 B L D E G I, .j44 B L D E J K, .j44 B L D F E I, .j44 B L D F G I, .j44 B L D F J K, .j44 B L E F G I, .j44 B L E F J K,
  .j35 B L D E F I, .j35 B L D E F J, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E G J, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K,
  .j35 B L D F G I, .j35 B L D G I K, .j35 B L D G J K, .j35 B L F E G I, .j44 B M D E J K, .j44 B M D I E F, .j44 B M D I E J, .j44 B M D I G J,
  .j44 B M D I G K, .j44 B M D I J K, .j44 B M D K E G, .j44 B M D K E I, .j44 B M D K G J, .j44 B M D L G K, .j44 B M D L J K, .j44 B M F L J K
]
private def spT53 : List (OrigSpec) := [
  .j35 B M D E G K, .j35 B M L D F K, .j35 B M L D I K, .j35 B M L E F I, .j35 B M L E G J, .j35 B M L F G J, .j35 B M L I J K, .j44 B O D F J K,
  .j44 B O D I J M, .j44 B O D M J K, .j44 B O E G J K, .j44 B O G K J M, .j44 B O G L J M, .j35 B O F E G K, .j35 B O L E G K, .j44 B Q D E J O,
  .j35 B Q D D L M, .j35 B Q D D L O, .j35 B Q D E F L, .j35 B Q D G J K, .j35 B Q D G K M, .j35 B Q L D F I, .j35 B Q L D F K, .j35 B Q L D F L,
  .j35 B Q L D F M, .j35 B Q L D G I, .j35 B Q L D G M, .j35 B Q L D I K, .j35 B Q L D I M, .j35 B Q L D I O, .j35 B Q L D J K, .j35 B Q L D J M
]
private def spT54 : List (OrigSpec) := [
  .j35 B Q L D K M, .j35 B Q L D L M, .j35 B Q L D L O, .j35 B Q L E F I, .j35 B Q L E G K, .j35 B Q L E I K, .j35 B Q L E I M, .j35 B Q L E I O,
  .j35 B Q L F I M, .j35 B Q L G J M, .j35 B Q L I J K, .j35 B Q L I J M, .j35 B R Q D I K, .j35 B R Q D K M, .j35 B R Q D K O, .j35 B R Q D L O,
  .j35 B R Q E F I, .j35 B R Q E F K, .j35 B R Q E F L, .j35 B R Q E F O, .j35 B R Q F I K, .j35 B R Q F I M, .j44 B S G J J O, .j44 B T F I D F,
  .j44 D J F I E F, .j44 D J F I E G, .j44 D K F G E I, .j44 D K F G G I, .j44 D K F I E G, .j44 D K F I E J, .j44 D K F I G J, .j44 D K G I E J
]
private def spT55 : List (OrigSpec) := [
  .j35 D K F E G I, .j35 D K F E I J, .j35 D K I F G J, .j44 D L F G E K, .j35 D L F E G I, .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K,
  .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G F G I, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G K, .j44 D M F I E J,
  .j44 D M F I E K, .j44 D M F I J K, .j44 D M F K E G, .j44 D M F K E I, .j44 D M F K E J, .j44 D M F L E G, .j44 D M F L E I, .j44 D M F L E J,
  .j44 D M F L E K, .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I E K, .j44 D M G L E I, .j44 D M G L J K, .j44 D M I J E F, .j44 D M I J E G
]
private def spT56 : List (OrigSpec) := [
  .j44 D M I K E F, .j44 D M I K E G, .j44 D M I K E J, .j44 D M I K F G, .j44 D M I L E F, .j44 D M I L E G, .j44 D M I L E K, .j44 D M I L G K,
  .j44 D M K L E G, .j35 D M F E I K, .j35 D M F I J K, .j35 D M I E F J, .j35 D M I E G J, .j35 D M I E G K, .j35 D M I F G J, .j35 D M I F G K,
  .j35 D M I I J K, .j35 D M L E F I, .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E I K,
  .j35 D M L E J K, .j35 D M L F G I, .j35 D M L F G J, .j35 D M L F G K, .j35 D M L F I K, .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K
]
private def spT57 : List (OrigSpec) := [
  .j44 D O F I E G, .j44 D O F I E J, .j44 D O F I E M, .j44 D O F I G K, .j44 D O F I J K, .j44 D O F J E K, .j44 D O F J E M, .j44 D O F K E F,
  .j44 D O F K E J, .j44 D O F K E M, .j44 D O F K J M, .j44 D O F L E G, .j44 D O F L E J, .j44 D O F L E K, .j44 D O F L E M, .j44 D O F L G K,
  .j44 D O F L J K, .j44 D O F M J K, .j44 D O G I E K, .j44 D O G I E M, .j44 D O G L J K, .j44 D O G M J K, .j44 D O I J E M, .j44 D O I K E G,
  .j44 D O I K E J, .j44 D O I K E M, .j44 D O I K J M, .j44 D O I L G K, .j44 D O I M E J, .j44 D O I M E K, .j44 D O J K E M, .j44 D O J M E K
]
private def spT58 : List (OrigSpec) := [
  .j44 D O K M E J, .j44 D O K M F J, .j35 D O I E G M, .j35 D O I F G M, .j35 D O I G J K, .j35 D O K E J M, .j35 D O K F G M, .j35 D O L E F I,
  .j35 D O L E F J, .j35 D O L E F K, .j35 D O L E F M, .j35 D O L E G I, .j35 D O L E G J, .j35 D O L E G K, .j35 D O L E G M, .j35 D O L E I K,
  .j35 D O L E I M, .j35 D O L E J K, .j35 D O L E J M, .j35 D O L F G I, .j35 D O L F G K, .j35 D O L F I K, .j35 D O L F J M, .j35 D O L G I K,
  .j35 D O L G I M, .j35 D O L G J M, .j35 D O L I J M, .j35 D O L I K M, .j35 D O L J K M, .j44 D Q F G J M, .j44 D Q F I J K, .j44 D Q F I J M
]
private def spT59 : List (OrigSpec) := [
  .j44 D Q F I K M, .j44 D Q F K G M, .j44 D Q F K J M, .j44 D Q F L E O, .j44 D Q F L G K, .j44 D Q F L G M, .j44 D Q F L I K, .j44 D Q F L J K,
  .j44 D Q F L J M, .j44 D Q F L K M, .j44 D Q F L M O, .j44 D Q I K F G, .j44 D Q I K F M, .j44 D Q I K J M, .j44 D Q I L F G, .j44 D Q I L F L,
  .j44 D Q I L F M, .j35 D Q F E G I, .j35 D Q F E G M, .j35 D Q F E I K, .j35 D Q F E I M, .j35 D Q F E I O, .j35 D Q F E J K, .j35 D Q F E J M,
  .j35 D Q F E J O, .j35 D Q F E K M, .j35 D Q F E L O, .j35 D Q F L M O, .j35 D Q I E F I, .j35 D Q I E F J, .j35 D Q I F G I, .j35 D Q I F G K
]
private def spT60 : List (OrigSpec) := [
  .j35 D Q I F G M, .j35 D Q I F G O, .j35 D Q I F J M, .j35 D Q L E F I, .j35 D Q L E F J, .j35 D Q L E F K, .j35 D Q L E F O, .j35 D Q L E G I,
  .j35 D Q L E G J, .j35 D Q L E G M, .j35 D Q L E G O, .j35 D Q L E I K, .j35 D Q L E I M, .j35 D Q L E I O, .j35 D Q L E J K, .j35 D Q L E J M,
  .j35 D Q L E K M, .j35 D Q L E K O, .j35 D Q L E L O, .j35 D Q L F G I, .j35 D Q L F G J, .j35 D Q L F G K, .j35 D Q L F G M, .j35 D Q L F G O,
  .j35 D Q L F I K, .j35 D Q L F I M, .j35 D Q L F I O, .j35 D Q L F J K, .j35 D Q L F J M, .j35 D Q L F K M, .j35 D Q L F K O, .j35 D Q L F M O
]
private def spT61 : List (OrigSpec) := [
  .j35 D Q L G I K, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G J K, .j35 D Q L G J M, .j35 D Q L G K M, .j35 D Q L G L M, .j35 D Q L I J K,
  .j35 D Q L I J M, .j35 D Q L I K M, .j35 D Q L I K O, .j35 D Q L I M O, .j35 D Q L J K M, .j35 D Q L K M O, .j44 D R F K E F, .j44 D R F K G M,
  .j44 D R F K I J, .j44 D R F Q E F, .j44 D R F Q E J, .j44 D R F Q E K, .j44 D R F Q G I, .j44 D R F Q G J, .j44 D R F Q G K, .j44 D R F Q G M,
  .j44 D R F Q I J, .j44 D R F Q I K, .j44 D R F Q J K, .j44 D R F Q J M, .j44 D R F Q K M, .j44 D R F Q M O, .j44 D R G Q I K, .j44 D R I K F G
]
private def spT62 : List (OrigSpec) := [
  .j44 D R I K F J, .j44 D R I K G O, .j44 D R I M F G, .j44 D R I Q F G, .j44 D R I Q F I, .j44 D R I Q F J, .j44 D R I Q F K, .j44 D R I Q F M,
  .j44 D R I Q G I, .j44 D R I Q G J, .j44 D R J M F G, .j44 D R J M F K, .j44 D R K Q F G, .j44 D R K Q F I, .j44 D R K Q I K, .j44 D R L M F G,
  .j44 D R L M F I, .j44 D R L M F J, .j44 D R L M I K, .j44 D R L Q F G, .j44 D R L Q F J, .j44 D R L Q G I, .j44 D R M Q F G, .j35 D R F L M O,
  .j35 D R L E I K, .j35 D R L F I K, .j35 D R L F K O, .j35 D R L G K M, .j35 D R Q E F K, .j35 D R Q E F L, .j35 D R Q E F O, .j35 D R Q E G J
]
private def spT63 : List (OrigSpec) := [
  .j35 D R Q E I K, .j35 D R Q E K M, .j35 D R Q F G K, .j35 D R Q F I K, .j35 D R Q F K M, .j35 D R Q F K O, .j35 D R Q F L O, .j35 D R Q F L Q,
  .j35 D R Q G K M, .j35 D R Q I K M, .j35 D R Q L M O, .j35 D S L G K O, .j35 D S Q E G I, .j35 D T F E I L, .j44 E K F G G J, .j44 E K F I G J,
  .j44 E K F I I J, .j44 E L F G J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L I G J K, .j44 E M F G J K, .j44 E M F I G J,
  .j44 E M F I G K, .j44 E M F I J K, .j44 E M F K G J, .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I I K, .j44 E M G I J K
]
private def spT64 : List (OrigSpec) := [
  .j44 E M G J J K, .j44 E M G L J K, .j44 E M I K G J, .j44 E M I L G J, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F G J K, .j44 E O F G J M,
  .j44 E O F I G J, .j44 E O F I G K, .j44 E O F I G M, .j44 E O F I J K, .j44 E O F I J M, .j44 E O F J J M, .j44 E O F K G J, .j44 E O F K G M,
  .j44 E O F K J M, .j44 E O F L G J, .j44 E O F L G K, .j44 E O F L G M, .j44 E O F L J K, .j44 E O F L J M, .j44 E O F M G K, .j44 E O F M J K,
  .j44 E O G I J K, .j44 E O G I J M, .j44 E O G K J M, .j44 E O G L J M, .j44 E O G M J K, .j44 E O I J G M, .j44 E O I J J M, .j44 E O I K G M
]
private def spT65 : List (OrigSpec) := [
  .j44 E O I K J M, .j44 E O I L J M, .j44 E O I L L M, .j44 E O I M G K, .j44 E O I M J K, .j44 E O J M G K, .j44 E O K M G I, .j44 E O K M G J,
  .j44 E O L M J K, .j35 E O F G J K, .j35 E O F G J M, .j35 E O L G J K, .j35 E O L G J M, .j35 E O L I J K, .j44 E Q F G J M, .j44 E Q F I K M,
  .j44 E Q F L J K, .j44 E Q F L J M, .j44 E Q F L J O, .j44 E Q F L K M, .j44 E Q F L K O, .j44 E Q I L J M, .j44 E Q I L L M, .j35 E Q L G J M,
  .j35 E Q L I J K, .j44 E R F K I M, .j44 E R F L J O, .j44 E R F Q G I, .j44 E R F Q G J, .j44 E R F Q I J, .j44 E R F Q I K, .j44 E R F Q I M
]
private def spT66 : List (OrigSpec) := [
  .j44 E R F Q J K, .j44 E R F Q J M, .j44 E R F Q J O, .j44 E R F Q K O, .j35 E R Q G I K, .j35 E R Q G K M, .j44 E S O R K O, .j35 F L I G J K,
  .j35 F L K G J K, .j44 F M I K G J, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j35 F M I G J K, .j35 F M L G I K, .j35 F M L G J K,
  .j35 F M L I J K, .j44 F O I K G J, .j44 F O I K G M, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J K, .j44 F O I L J M,
  .j44 F O I M G J, .j44 F O I M G K, .j44 F O I M J K, .j44 F O J K G M, .j44 F O J M G K, .j44 F O K M G I, .j44 F O K M G J, .j44 F O K M I J
]
private def spT67 : List (OrigSpec) := [
  .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M G K, .j44 F O L M J K, .j35 F O I G J M, .j35 F O K G I M, .j35 F O K G J M, .j35 F O L G I K,
  .j35 F O L G I M, .j35 F O L G J K, .j35 F O L G J M, .j35 F O L G K M, .j35 F O L I J K, .j35 F O L I J M, .j35 F O L I K M, .j44 F Q I K G M,
  .j44 F Q I K J M, .j44 F Q I L G J, .j44 F Q I L G K, .j44 F Q I L G M, .j44 F Q I L J K, .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L K M,
  .j44 F Q I L L M, .j44 F Q I L L O, .j44 F Q I L M O, .j44 F Q J K M O, .j44 F Q K M I K, .j35 F Q I G J K, .j35 F Q I G J M, .j35 F Q L G I K
]
private def spT68 : List (OrigSpec) := [
  .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J M, .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L G K O, .j35 F Q L G M O,
  .j35 F Q L I J K, .j35 F Q L I J M, .j35 F Q L I J O, .j35 F Q L I K M, .j35 F Q L I K O, .j35 F Q L I M O, .j35 F Q L J K M, .j35 F Q L J K O,
  .j35 F Q L K M O, .j44 F R I K G J, .j44 F R I K G M, .j44 F R I K G O, .j44 F R I K K O, .j44 F R I M G J, .j44 F R I M G K, .j44 F R I Q G J,
  .j44 F R I Q G K, .j44 F R I Q G M, .j44 F R I Q G O, .j44 F R I Q J K, .j44 F R I Q J M, .j44 F R I Q J O, .j44 F R I Q K O, .j44 F R I Q M O
]
private def spT69 : List (OrigSpec) := [
  .j44 F R J M G K, .j44 F R J Q G J, .j44 F R J Q G K, .j44 F R J Q M O, .j44 F R K M I O, .j44 F R K Q G I, .j44 F R K Q G J, .j44 F R K Q I J,
  .j44 F R K Q I K, .j44 F R K Q I M, .j44 F R K Q I O, .j44 F R K Q J O, .j44 F R L M G I, .j44 F R L M G J, .j44 F R L M I J, .j44 F R L M I K,
  .j44 F R L Q G I, .j44 F R L Q G J, .j44 F R L Q G K, .j44 F R L Q G O, .j44 F R L Q I J, .j44 F R L Q I K, .j44 F R L Q I M, .j44 F R L Q I O,
  .j44 F R L Q J K, .j44 F R L Q J M, .j44 F R L Q J O, .j44 F R L Q K O, .j44 F R L Q L O, .j44 F R M Q L O, .j44 F R O Q I K, .j44 F R O Q J K
]
private def spT70 : List (OrigSpec) := [
  .j44 F R O Q L O, .j35 F R K K M O, .j35 F R L G M O, .j35 F R L I J K, .j35 F R L K M O, .j35 F R Q G I K, .j35 F R Q G I O, .j35 F R Q G K M,
  .j35 F R Q G K O, .j35 F R Q I K M, .j35 F R Q I K O, .j35 F R Q L M O, .j44 F S I R G O, .j44 F S J Q G J, .j44 F S K Q G K, .j44 F S K R G J,
  .j44 F S K R I M, .j44 F S K R I O, .j44 F S L R I O, .j35 F S L G I M, .j35 F S L I J O, .j44 F T I L K Q, .j44 F T I L M Q, .j35 F T I G I L,
  .j35 F T I J K L, .j35 F T L G I K, .j35 F T L G I L, .j35 F T L G I Q, .j35 F T L G K L, .j35 F T L G K Q, .j35 F T L G M Q, .j35 F T L I J Q
]
private def spT71 : List (OrigSpec) := [
  .j35 F T L I K Q, .j35 F T L I M Q, .j35 F T L I O Q, .j35 F T L I Q S, .j35 F T L I R S, .j35 F T L J K L, .j35 F T L J K Q, .j35 F T L J K R,
  .j35 F T L J M Q, .j35 F T L J R S, .j35 F T L K M Q, .j35 F T L K O Q, .j35 F T L K Q S, .j35 F T L K R S, .j35 F T L M O Q, .j35 F T L Q R S,
  .j35 F T M J K Q, .j35 F T O J K Q, .j44 G L I K J K, .j44 G M I L J K, .j44 G O I K J M, .j44 G O I L J K, .j44 G O I L J M, .j44 G O I L K M,
  .j44 G O I M J K, .j44 G O L M J K, .j35 G O L J K M, .j44 G Q I J J M, .j44 G Q I K J M, .j44 G Q I K M O, .j44 G Q I L J K, .j44 G Q I L J M
]
private def spT72 : List (OrigSpec) := [
  .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q J K M O, .j44 G Q K L J K, .j44 G Q K L J M, .j44 G R I K J M,
  .j44 G R I K J O, .j44 G R I K K O, .j44 G R I K M O, .j44 G R I M J K, .j44 G R I M J O, .j44 G R I M K O, .j44 G R I Q J K, .j44 G R I Q J M,
  .j44 G R I Q J O, .j44 G R I Q K M, .j44 G R I Q K O, .j44 G R I Q M O, .j44 G R J Q M O, .j44 G R K M M O, .j44 G R K Q J M, .j44 G R K Q M O,
  .j44 G R L Q I K, .j44 G R L Q J M, .j44 G R L Q K M, .j44 G R L Q K O, .j44 G R M Q J O, .j44 G R M Q K O, .j44 G R O Q K M, .j44 G S I Q J K
]
private def spT73 : List (OrigSpec) := [
  .j44 G S I R K M, .j44 G S K L Q R, .j44 G S K Q Q R, .j44 G T I L O Q, .j44 G T I L R S, .j44 G T K Q R S, .j44 G T L Q R S, .j44 G T M Q R S,
  .j44 G T O Q R S, .j35 G T I J K L, .j44 I M K L J K, .j44 I O L M J K, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q K O J K, .j44 I Q L O J K,
  .j44 I Q L O K M, .j35 I Q K J M O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J L M, .j35 I Q L J L O, .j35 I Q L J M O,
  .j35 I Q L K M O, .j44 I R K M J O, .j44 I R K Q J M, .j44 I R K Q J O, .j44 I R K Q M O, .j44 I R L M J K, .j44 I R L M J O, .j44 I R L Q J K
]
private def spT74 : List (OrigSpec) := [
  .j44 I R L Q J L, .j44 I R L Q J M, .j44 I R L Q J O, .j44 I R L Q K M, .j44 I R L Q K O, .j44 I R L Q M O, .j44 I R M Q J K, .j44 I R M Q J O,
  .j44 I R M Q K O, .j44 I R O Q J K, .j44 I R O Q J M, .j44 I R O Q K M, .j35 I R L J K L, .j35 I R L K M O, .j35 I R Q K M O, .j44 I S K Q M O,
  .j44 I S K Q Q R, .j44 I S K R J K, .j44 I S L Q J K, .j44 I S L Q J R, .j44 I S L Q K O, .j44 I S L Q K R, .j44 I S M Q J K, .j44 I S M Q K O,
  .j44 I S M Q K R, .j44 I S M Q Q R, .j44 I S O Q Q R, .j35 I S L J K O, .j44 I T K M J Q, .j44 I T L Q J R, .j44 I T L Q J S, .j44 I T L Q R S
]
private def spT75 : List (OrigSpec) := [
  .j44 I T M Q R S, .j35 I T K J K L, .j35 I T K J O Q, .j35 I T L J K L, .j35 I T L J K Q, .j35 I T L J K S, .j35 I T L J M Q, .j35 I T L J M S,
  .j35 I T L J O Q, .j35 I T L J O R, .j35 I T L J O S, .j35 I T L J Q S, .j35 I T L J R S, .j35 I T L K M Q, .j35 I T L K M S, .j35 I T L K O Q,
  .j35 I T L K Q S, .j35 I T L K R S, .j35 I T L M O Q, .j35 I T L M R S, .j35 I T L Q R S, .j44 J R K Q M O, .j44 J R L Q M O, .j44 J S K Q M O,
  .j44 J S K Q Q R, .j44 J S L M M O, .j44 J S M Q K O, .j44 J S O R M O, .j44 J T K M M Q, .j44 J T K O O Q, .j44 J T K Q R S, .j44 J T L Q M S
]
private def spT76 : List (OrigSpec) := [
  .j44 J T L Q O S, .j44 J T L Q R S, .j44 J T M Q R S, .j44 J T O Q K L, .j44 K R L Q M O, .j44 K S L M M O, .j44 K S L M Q R, .j44 K S L Q M R,
  .j44 K S M Q Q R, .j44 K S O Q Q R, .j44 K S O R Q R, .j35 K S R M Q R, .j44 K T L M R S, .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S,
  .j44 K T M O O R, .j44 K T M Q O Q, .j44 K T M Q R S, .j44 K T O Q M S, .j44 K T O Q R S, .j35 K T L M O Q, .j35 K T L M R S, .j35 K T L Q R S,
  .j35 L T Q M R S, .j35 L T S Q R S, .j44 M T O Q R S, .j44 M T Q S O Q, .j44 M T Q S R S, .j35 O T Q Q R S
]

private def origSpecsT : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spT0) (.leaf spT1)) (.node (.leaf spT2) (.leaf spT3))) (.node (.node (.leaf spT4) (.leaf spT5)) (.node (.leaf spT6) (.node (.leaf spT7) (.leaf spT8))))) (.node (.node (.node (.leaf spT9) (.leaf spT10)) (.node (.leaf spT11) (.node (.leaf spT12) (.leaf spT13)))) (.node (.node (.leaf spT14) (.leaf spT15)) (.node (.leaf spT16) (.node (.leaf spT17) (.leaf spT18)))))) (.node (.node (.node (.node (.leaf spT19) (.leaf spT20)) (.node (.leaf spT21) (.leaf spT22))) (.node (.node (.leaf spT23) (.leaf spT24)) (.node (.leaf spT25) (.node (.leaf spT26) (.leaf spT27))))) (.node (.node (.node (.leaf spT28) (.leaf spT29)) (.node (.leaf spT30) (.node (.leaf spT31) (.leaf spT32)))) (.node (.node (.leaf spT33) (.leaf spT34)) (.node (.leaf spT35) (.node (.leaf spT36) (.leaf spT37))))))) (.node (.node (.node (.node (.node (.leaf spT38) (.leaf spT39)) (.node (.leaf spT40) (.leaf spT41))) (.node (.node (.leaf spT42) (.leaf spT43)) (.node (.leaf spT44) (.node (.leaf spT45) (.leaf spT46))))) (.node (.node (.node (.leaf spT47) (.leaf spT48)) (.node (.leaf spT49) (.node (.leaf spT50) (.leaf spT51)))) (.node (.node (.leaf spT52) (.leaf spT53)) (.node (.leaf spT54) (.node (.leaf spT55) (.leaf spT56)))))) (.node (.node (.node (.node (.leaf spT57) (.leaf spT58)) (.node (.leaf spT59) (.node (.leaf spT60) (.leaf spT61)))) (.node (.node (.leaf spT62) (.leaf spT63)) (.node (.leaf spT64) (.node (.leaf spT65) (.leaf spT66))))) (.node (.node (.node (.leaf spT67) (.leaf spT68)) (.node (.leaf spT69) (.node (.leaf spT70) (.leaf spT71)))) (.node (.node (.leaf spT72) (.leaf spT73)) (.node (.leaf spT74) (.node (.leaf spT75) (.leaf spT76)))))))

private def rsT0 : List (List Lit × List Cid) := [
  ([N E F M,P D F J,N F M O,N I K Q,P E G M,N I K M,P K L T,P E F J],[k A A A,k A A B,k A A J,k A A R,k D R B,k B O R,k G B F,k G M F,k E R O,k B O Q,k I D D,k F T E,k J A T,k J J M,k D L I,k E A R,k I D J]), ([N F J K,P K L T,N I K M,N I K Q,N J K M,N J K Q,P M O Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A R,k E K B,k E Q M,k K K L,k B D F,k G M F,k D S G,k D K I,k A Q I,k F E A,k A I L,k G O G,k G I K,k L B D,k E F E,k E O M,k K J R,k F A B,k L M Q,k J A S,k F T E,k G D J,k I D B,k I J T,k D M M]),
  ([P J M Q,P D J M,P K L T,N F K Q,P F K L,N I K Q,P F J M],[k A A A,k A A B,k J J A,k K J S,k B O R,k G R T,k F S T,k B O Q,k D Q D,k G K M]), ([N A D I,N F K Q,P F K L,P K L T,N E K M,P F G K,N I K M,N G L M,N G K M,N I K Q,N A F J,P M O Q,P O Q T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A R,k B O R,k G B F,k G M F,k G O L,k D S G,k E M S,k D K I,k F D J,k B O Q,k A D D,k D Q I,k D S Q,k G F T,k B G G,k G Q F,k I A J,k A B Q,k D R S,k L A O,k D Q K,k D R Q,k A D A,k L M S,k D Q G,k F J J,k B K R,k B L O,k K A K,k G Q T,k B K O,k D O O,k G J S,k G G Q,k D Q A,k A S Q,k F S T,k F A B,k J I T]),
  ([N J M Q,N G M O,N D I K,N I K M,P K L T,N G K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k E L Q,k E L O,k F K K,k L F A,k E M S,k E O M,k D K I,k F B T,k F F E,k F J K,k L E O,k L L D,k G Q F,k J B B,k J B A,k B K R,k B F L,k G S T,k E L A,k D L K,k G O G,k G Q T,k L E J,k K T E,k D S K,k D T K,k F Q F,k J A T,k F O Q,k E B I,k F A B,k J J E]), ([N E G M,P K L T,N I K Q,P E G J,N G M O],[k A A A,k A A B,k A A M,k A A R,k D R I,k B O R,k G R T,k E O M,k F A D,k B O Q,k I D G,k K J R,k G A O]),
  ([P F I K,N D J M,P M O R,P A B D,P K R S,P K L T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A R,k B O R,k G R T,k L I T,k D S G,k D K I,k B O Q,k G F L,k D J M,k G A O,k E O S,k I D F,k L F G,k E D E]), ([P K Q R,N J K M,P K R S,N G L M,P O Q T,N J K Q,P M R S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k B O R,k D K A,k E M S,k G Q A,k G S Q,k G T L,k I A R,k L M G,k F L O,k B O Q,k D J O,k D K B,k E O I,k B A E,k B M S,k B S D,k G Q F,k L M R,k L A O,k B F J,k G A R,k G L A,k K S I,k E O M,k B F I,k L M T,k F T E,k L O A,k J J O,k L A M,k B B M,k G Q T,k E S R,k L O B,k J A T,k D L I,k L O D,k E J M,k K J S,k F O D,k E A E]),
  ([P K L T,P K Q S,P K O R,P M O Q,P O Q T,P F G L,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k B O R,k L J B,k E M S,k D F M,k L M L,k B O Q,k D F O,k I A G,k G Q F,k E M F,k F B J,k F J B,k F G R,k A O O,k G I K,k B K Q,k G O G,k G Q T,k B T E,k A O M,k D L K,k B K O,k D S K,k B T D,k F Q R,k G G Q,k G Q R,k E D L,k E T S,k F T I,k G R I,k E O F,k E O G,k G T K,k L A T,k L D A,k D Q L,k B A R,k G J K,k G S M,k D Q A,k J I S,k F S S]), ([P B D F,P A B D,P I L T,P K Q S,N K M O,N K Q R,N F L Q,P D E G,N F I K],[k A A D,k A A G,k A A L,k A A M,k A A Q,k A A R,k F E D,k E M S,k D L F,k D F M,k D L E,k D F O,k G B K,k I E A,k E K I,k E K L,k K K G,k K T M,k F O B,k F O Q,k I S M,k J J J,k E T Q,k E D J,k K L E,k L A T,k I D R,k G A L]),
  ([P G K M,N B D F,P I L T,P K M Q,P M Q T],[k A A D,k A A L,k A A M,k G R E,k L A T,k E M S,k D T L,k G J K]), ([P A B D,N E G M,P I L T,N D I K,N K M R,P M O R,N K M O,P M Q T,P K Q S,N K Q R,N F L Q,N F I K],[k A A A,k A A B,k A A J,k A A R,k D S O,k D F M,k D K L,k L O G,k D F O,k I A A,k L O I,k F I Q,k E T Q,k L D E,k B K Q,k E E Q,k B K O,k I K L,k I T M,k F Q L]),
  ([P F G M,P D F I,P I L T,N A B D,P G M Q,P M Q T],[k A A L,k G K I,k K K B,k D L R,k G B R]), ([N E G M,P I L T,P M O Q,P O Q T,P M Q T,N F I K,N G I K,N D I K,N K M R,P M O R,N K M O,P K Q S,N K Q R,N F L Q],[k A A A,k A A J,k A A L,k A A M,k A A R,k L O J,k D F M,k D K L,k F A D,k D L K,k I A A,k F B E,k I S O,k I S R,k L O K,k E O M,k G M D,k L B B,k D M E,k G D E]),
  ([P B D F,N A B D,P K M Q,P M Q T,N K M O,N G M Q,P G J K,P D F I,P I L T],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k G B R,k D L K,k I B B,k K G G,k K K G,k E O D,k E G J,k L D M,k A E M,k F D F,k G D T,k J F S]), ([N A B D,P I L T,P K M Q,P M Q T,P G J K,N K M O,P E J K,N F I K,P E G M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A L,k A A M,k A A Q,k G T D,k F E B,k D L G,k D L I,k D L K,k E M S,k F E Q,k B S D,k G G S,k I S O,k G F S,k B Q G,k L O M,k I A O,k D L R,k D L T,k D M A,k E R B,k G J K,k G J O,k G L E,k D Q M,k E O D,k E R F,k L A S,k I D L,k B F S,k G D T,k J F T])
]
private def rsT1 : List (List Lit × List Cid) := [
  ([P D F G,P F G K,N K M O,P A B D,P I L T,P K M Q,P M Q T,N D I K,P G J K,P D G K],[k A A B,k A A M,k A K O,k G K A,k I T A,k B K Q,k A I G,k G L E,k E T Q,k E D Q,k B K O,k E R F,k I T M,k I K K,k F Q L]), ([N B D F,N D I K,P K Q S,N K M O,N K Q R,P I L T,N F I K,N E I K,P M Q T,P E G M,P I Q S,N F L M],[k A A A,k A A B,k A A J,k A A M,k A A R,k D T S,k E A M,k D S G,k D F M,k D K L,k D K M,k D F O,k I A A,k G K T,k L O I,k F B E,k F I Q,k A S R,k E L K,k E O F,k L O O,k L O Q,k D T K,k K G G,k A L L,k F S S,k G F M,k F Q L,k A Q T,k J T R,k K E R,k I K L,k E R F,k E F J,k D M O,k G L E,k I D Q]),
  ([P I K Q,N K M O,P K Q S,N K Q R,N F L Q,P M Q T,N F L M,P M O Q,P O Q T,N K M R,P M O R],[k A A A,k A A D,k A A J,k A A L,k A A M,k A A R,k B T E,k E M S,k D F M,k D K L,k D K M,k B T D,k G Q I,k D F O,k I A A,k G B K,k G M M,k G O S,k G S I,k L J S,k F B E,k F I Q,k L O L,k L O O,k L O R,k A B D,k A D O,k I E A,k L O G,k A B G,k E K I,k D S K,k K K G,k J T R,k F T R]), ([N D F K,P F L T,P M Q T,N K M O,P B G K,P K M Q,P O Q T,P G I K,N B D F,P E G K,P D I K],[k A A A,k A A B,k A A D,k A A J,k A A M,k I K I,k I K F,k A L I,k B O R,k D S G,k A G R,k D O G,k E G L,k E E G,k D T R,k B O Q,k I S S,k G S E,k K A A,k D S K,k E I B,k F S M,k K E G,k I D O,k G I S]),
  ([P F L T,P A B D,N I K Q,N K M R,N K M O,P K M Q,P M Q T,P O Q T,N K Q R,P D F L],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k B S D,k E L S,k F E D,k F G R,k F O Q,k B O R,k D S G,k E M S,k B O Q,k B A L,k G F K,k G J F,k G R E,k D T K,k E I E,k E T Q,k L O T,k G L E,k K I O,k K I Q,k F I M,k F J O,k K O D,k L F J,k E A A,k E O T,k G K L]), ([P A B D,N K M O,P O Q T,P F K L,P K M Q,P M Q T,N I K Q,N K M R,N K Q R,P G K L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A Q,k D F G,k F E D,k F G R,k B O R,k D S G,k E M S,k I B D,k B O Q,k B A L,k G F K,k G J F,k G R E,k E L K,k F Q G,k E A T,k I T I,k L Q A,k K S J,k K T K,k E K I,k K I O,k F O I,k F I K,k D T K,k K T A,k K I Q,k E A A,k F J M,k G K L,k L J A,k E O T]),
  ([P K Q S,P K R S,N F L Q,N F L M,P M R S,P F G L,P O Q T,N G L M,P M S T],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A Q,k A A R,k B O R,k D G M,k D K A,k E M S,k D F M,k L M M,k B O Q,k D G O,k D J O,k D K B,k D K E,k D F O,k I A A,k I A G,k D J Q,k L O E,k F E S,k F J B,k L O F,k B F J,k B K Q,k L M E,k L M F,k B F I,k B K O,k L O S,k B S D,k F E D,k F G R,k L Q B,k B A L,k D L I,k D L K,k G R E,k G G I,k E T Q,k D R D,k E S A,k I D M,k L F J,k G D T,k F D F,k J F S]), ([N I K Q,P K M Q,N K M O,P M Q T,N K Q R,N A B D],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k F E D,k F G R,k B O R,k D L I,k D L K,k E M S,k B O Q,k B A L,k G G I,k G R E,k D R D,k E S A,k E T Q,k L F L,k I D M,k F D F,k G D T,k J F S]),
  ([P K M Q,N K M O,P M O Q,P O Q T,P M Q T,N A B D,P K Q T,N K Q R],[k A A A,k A A D,k A A G,k A A J,k A A L,k A A M,k A A Q,k L Q E,k G T T,k D L J,k D L K,k E M S,k I B B,k F B E,k F I Q,k G I E,k G Q J,k F A K,k I S R,k G S F,k L J O,k I S O,k L O O,k F A B,k L O K,k E O M,k G M D,k L B B,k D M E,k G D E]), ([P D F G,P G K Q,P K O Q,P K Q T,P I L T],[k A A D,k A A L,k A A M,k G K D,k E M S,k E O G,k G J K,k L B A]),
  ([N G I L,P B D F,P I L T,P G K M,P D E G,N F I J,N J K O,P K O Q,P J K M],[k A A E,k A A L,k A A M,k A A R,k L B A,k F M K,k E O G,k B T Q,k K G L,k L A B,k G B R,k E S S,k I S J]), ([N K M Q,N A B D,P M O Q,P O Q T,P F G L,N J K O,P K O Q,P M Q T,P K Q T,N K Q R,N D L M,N F L M],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A R,k A A T,k D L I,k D L K,k D L L,k E M S,k D K I,k F D J,k F J S,k F L O,k G I T,k J D F,k J D I,k K G S,k D M Q,k E T S,k A T L,k F B J,k F D F,k L J D,k L Q G,k D L R,k L Q I,k B A R,k G E R,k G B R,k E S A,k I T S,k L G G,k G S L,k G Q L,k E S L]),
  ([N A B D,N J K O,P M Q T,P M O Q,P K Q T,N K Q R,P O Q T,P F G L,P K O Q,N D L M,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A L,k A A M,k A A R,k L Q J,k B O R,k D L I,k D L K,k E M S,k D K I,k G T T,k L Q F,k B O Q,k I A Q,k L M E,k G I K,k G M F,k G Q F,k G R T,k L J B,k F B J,k D M G,k E S E,k G D J,k G G J,k J A T,k L A Q,k L B B,k F A B,k E S R,k E O M,k I S J,k L O K]), ([P K M O,P F L T,N F L Q,P I K Q,P A B D,N G M O,N D F I,P M O R,P K R S,P M O Q,P O Q T],[k A A A,k A A B,k G T K,k I A Q,k L M E,k E J M,k G R T,k L O D,k D T R,k F O Q,k J J F,k J J I,k L O A]),
  ([P K M Q,N E F I,N D F I,N K M O,P M Q T,N G I L],[k A A A,k A A B,k A A J,k A A L,k G T T,k B O R,k L A T,k F I Q,k B O Q,k E T Q,k B J I,k F G K,k G S F,k I S M,k J T R,k D S K]), ([P I L T,N D F I,P A B D,N J K O,N F L M,N G I L,N A L M,P M Q T,N F L Q,P I K Q,P M O R,P K R S,P M O Q,P O Q T],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A R,k E J R,k D G M,k D K R,k L B B,k D S G,k D K I,k D S F,k B E S,k D G J,k G F M,k B T Q,k B E R,k L B A,k L Q L,k L Q M,k F J R,k F L M,k I F M,k K G S,k L A B,k D T R,k E L G,k F O Q,k I D K,k J A J,k E B E])
]
private def rsT2 : List (List Lit × List Cid) := [
  ([N D F I,N G I L,P M Q T,N K Q S,P M O Q,P O Q T,P K Q T,P A B D,N J K O,N F L M,N A L M,N F L Q,P M O R,P K R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A R,k D I B,k B O R,k D G M,k D K I,k D S F,k B O Q,k D G G,k B T Q,k B J I,k F G R,k B T J,k L Q O,k B R K,k L J D,k L J R,k L M E,k F J B,k E J O,k F G K,k L A B,k G S F,k F L M]), ([N K M Q,N G K O,N F I M,P A B D,P K Q T,N K Q R,N J K O,P D F I,N G I L,N D L M],[k A A A,k A A J,k A A L,k A A M,k A A R,k D S G,k E O G,k E M M,k F J S,k F L O,k B T Q,k J D R,k K G L,k L A B,k A L M,k E S S,k F J B,k A L L,k L J D,k F Q L,k G F M,k I K A,k K A I,k E E O]),
  ([N B D I,P B E J,N D I J,P I K Q,P K Q T,P E F J,N I K M],[k A A M,k I J T,k E B O,k D M M,k F T F,k I D B]), ([N G J K,P I L T,P A B D,P I K Q,P K Q T,N J K O,N J K M,P M O Q,N F I K,P O Q T,N K Q R],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A L,k A A M,k A A R,k F I Q,k F J B,k F E A,k D S G,k D K I,k I A Q,k L M E,k G B G,k G M I,k E Q A,k G F M,k K K D,k K K K,k E K B,k E Q M,k A I L,k I D J,k G I K,k E A R,k E F E,k L Q S,k F Q K,k F Q L,k J A S,k J J S,k E R M]),
  ([N D I L,P G J K,P F G K,N K Q R,P D F I,P D E L],[k A A B,k A A J,k A A L,k A J S,k B K Q,k K A E,k B K O,k D S K,k I T M,k E T S,k K K A,k A L L,k A L M]), ([P F I L,N B D I,P M Q T,P K M Q,N G K M,P M O Q,P O Q T,N F I K,P G J K,P D F I,P I L T],[k A A D,k A A J,k A A M,k F S S,k D S G,k E M S,k A B O,k G F M,k A K E,k A R B,k E Q A,k J T R,k A F B,k G M J,k I A Q,k D O O,k E B D,k E R F,k E T Q,k A J K,k G L E,k I K L,k G I S,k D M O,k E F J,k I D Q]),
  ([P I L T,P K M Q,P M Q T,P A B D,N G I K,P M O Q,P O Q T,N G K M,P D F I,N G K O,P B G I,N K Q R,P D E L,P K Q T,N J K O],[k A A A,k A A B,k A A J,k A A M,k F G R,k G T T,k D S G,k E O F,k G K Q,k A I J,k L Q T,k G I E,k B K Q,k L R A,k B K O,k F Q L,k A E J,k A F A,k L R B,k E B D,k K G G,k D T K,k G J S,k L M E,k F A K,k L O Q,k G M J]), ([N G I L,P A B D,P O Q T,P M Q T,P M O Q,P D E L,P K Q T,N J K O,N D L M,N K Q S,N F L M,N A L M,N F L Q,P M O R,P K R S,N G L M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A M,k A A R,k D I B,k L Q Q,k B J T,k B O R,k E G R,k D G M,k D S G,k F I G,k B O Q,k D G G,k A I J,k D A Q,k G K R,k B J I,k L B A,k D A O,k F G R,k E O G,k L Q R,k B T G,k G I E,k G R E,k L R D,k B R K,k L J O,k L M E,k F A K]),
  ([N I L T,P K M Q,P O Q T,P A B D,P F K L,P M Q T,P K Q T,N K Q R,P G K L,P M R S],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A Q,k A A R,k L J O,k L J B,k D K A,k E M S,k L M F,k D J O,k F G M,k L M E,k G Q J,k L Q B]), ([N K M O,N G I K,P K M Q,P A B D,P I L T,P M Q T,P G I L,N E F I,N F L Q],[k A A A,k A A D,k A A J,k A A M,k F G K,k G T T,k E M S,k G O R,k G S F,k F I Q,k G A L,k K S K,k J T R,k D S K,k G G J,k A R T,k E T Q,k G R E,k L O I,k I D R,k F O Q,k E D J,k J J J]),
  ([P I K Q,N E F I,P A B D,P M O R,P K R S,P M O Q,P O Q T,P K Q T,N F L Q,P K M Q,P I L T,P M Q T,P G I L],[k A A D,k A A L,k A A M,k A A Q,k B R I,k E M S,k G Q J,k K S K,k L R G,k I A Q,k L M E,k E Q A,k G K M,k G S J,k L Q L,k L B K]), ([P K M Q,P A B D,P O Q T,P F K L,P M Q T,N K Q R,P M R S,P K R S,P K Q T,N F L Q,P G I L,P F I L],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A Q,k A A R,k B O R,k B I R,k D K A,k D S G,k E M S,k B O Q,k B K O,k D J O,k D K B,k L R F,k G F M,k L R I,k F G R,k G Q F,k L M E,k L M F,k L Q B]),
  ([N D F L,P K O Q,N F L Q,P E K M,N F L M,P D E L],[k A A J,k J A I,k A I Q,k D T D,k K F D]), ([P I L T,P G K M,P M Q T,P K O R,N J K O,N D L M,P J K M,P K O Q,P O Q T,N F L M,P I K Q,P K Q T,P F I L,N E I J,P A B D,P D F L,P G I L],[k A A A,k A A D,k A A G,k A A J,k A A M,k A A R,k B E S,k K G S,k D S G,k E M S,k D K I,k B E R,k G F M,k G J K,k F O Q,k A Q Q,k D T K,k D T L,k D T R,k E Q O,k K G R,k G R F,k F S S,k G K Q,k J D O,k E S S,k E Q B,k I D A,k L G I,k D R G,k G K R,k K A I]),
  ([P K R S,P K S T,N F L M,N E L M,P O Q T,N F L Q,P D E L,P M R S,P F G L,N A L M,N G L M,P M S T,P O S T,N D L M],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k A A R,k L Q D,k B O R,k D G M,k D K A,k E M S,k D K G,k D I B,k B O Q,k D G G,k D G O,k D G S,k I A E,k D J O,k D K B,k D K E,k D G K,k D J Q,k L Q K,k L R E,k B A R,k B D Q,k L R J,k F D I,k F J R,k F K M,k F L M,k L R K,k K G Q,k K B E,k F G R,k B S L,k L R L,k G Q Q,k L J D,k L J R,k F J B,k B J O,k K B D,k K G R,k E O G,k D S K,k J D L,k J D F,k D T K,k E T S,k F O Q,k K S O]), ([P B D F,P E J K,P M O Q,P O Q T,P F G M,P M Q T,P G K Q,P K Q T,P D E M,P A B D,P D F L,N A L M],[k A A G,k A A K,k A A R,k A B D,k F O Q,k I F D,k D K I,k I F I,k K S O,k K S Q,k K T Q,k A I S,k E F Q,k K D G,k L D O,k F M B])
]
private def rsT3 : List (List Lit × List Cid) := [
  ([P K Q T,P D F L,N D L M,P M O Q,P O Q T,P M Q T,P A B D,N I M R,N A L M,P G K M,N F L M,P J K M,N E L M,N K Q S,N I L T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k L K A,k L J D,k D I E,k E M S,k E I K,k F B K,k F J D,k I M D,k K A F,k K B D,k K G R,k D S K,k J D F,k E T S,k L R O,k D T K,k G K D,k J D J,k E O G,k L A I,k L B O,k F M B]), ([N B D F,P J K M,N F L M,N K R S,N D L M,P F I M,P M Q T],[k A A A,k A A D,k A A G,k A A M,k A A R,k K G S,k E M S,k D K I,k D T R,k G K R,k F I F,k L G F,k J D J,k F J F,k D T K,k K G R]),
  ([N K M Q,P D J K,P O Q T,P M O Q,P A B D,N A L M,N F L M,N K R S,N D L M,P M Q T,P F J K,N I M R,N E L M,N I L T],[k A A G,k A A Q,k A A R,k L K A,k D I D,k I B F,k F J S,k F L O,k J A K,k L R Q,k D G K,k D G L,k F L T,k K I K,k L R R,k F O Q,k I F D,k K T Q,k J E T]), ([P A B D,N I L T,P O Q T,P M Q T,P G K L,P M R S,N A L M,N F L M,N K R S,N D L M,N E L M,N J K S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k D F S,k L J B,k D K A,k D S G,k L K B,k D K G,k D D D,k L M G,k D J O,k F G E,k L J F,k E M J,k F F D,k I F G,k B F M,k J D A,k E D B,k B F I,k E Q S,k L R S,k D F R,k L R F,k D F Q]),
  ([N K Q T,N I M O,N K R S,P M Q T,P G J K,N D L M,P D E J,P O Q T],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A R,k D F Q,k D G K,k D K R,k E M S,k D K I,k D F R,k D G L,k F L M,k F M A,k J D I,k L A I,k F B M,k G Q L,k L G F]), ([N I L T,N K R S,P O Q T,P M Q T,N D L M,P M R S,N A L M,N F L M,N E L M,N G L M,P K S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A Q,k A A R,k D F S,k L J E,k L J B,k D K A,k D K G,k D D D,k L M G,k D F L,k D J O,k F G E,k L K A,k L J F,k F J J,k B L O,k B K O,k L R T,k D L I,k D L K,k J D E,k E T B,k L S A,k L J D,k L Q F,k F B J,k F L M,k J D I]),
  ([P G J K,N A B D,P D G I,P I L T,N D L M,P J K M],[k A A L,k A A R,k J D Q,k E M M,k D M B,k B T Q,k G D E,k L A B]), ([N I M O,P B D F,P I L T,P D E G,P G K M,N F I J,P O Q T,P J K M,P D E K,N D I M,N G I M],[k A A A,k A A G,k A A K,k J F O,k E S L,k D K R,k G G J,k F D L,k I A B,k L Q I]),
  ([P B D F,N A B D,N J M O,P M Q T,N J Q R,P J K R,N I L R,P F G J,P G K M,P I L T,P E K M,P M O Q,P O Q T,N F I J,P J K M,N D I M,N B L M,P F K M],[k A A A,k A A E,k A A G,k A A J,k A A L,k A A Q,k A A R,k B A I,k I M T,k I O F,k B A B,k D L I,k D L L,k I B F,k D K I,k E I R,k E M B,k I K D,k B T Q,k G Q L,k I T B,k L S E,k G S L,k I T S,k G B R,k B A R,k K G K,k K G L,k K G M,k F J J,k E J G,k A L R,k L B A,k D M I,k F D K,k G D S,k J F R]), ([N A B D,N J M O,P M Q T,N J M R,P K Q T,P G K M,P I L T,P E K M,P M O Q,P O Q T,N F I J,P J K M,N B L M,P F K M,N D L M,P L R S,N K R S],[k A A A,k A A D,k A A G,k A A J,k A A L,k A A M,k A A R,k G T T,k J D R,k D L G,k D L I,k D L K,k D L L,k E M S,k D K I,k E I R,k L L I,k D M G,k J D B,k J D F,k J D I,k D E F,k B T Q,k E R J,k E T S,k F B M,k J B F,k L G F,k G D M,k G D O,k G Q L,k J A L,k L S D,k E M T,k L S F,k D L R,k D L T,k D M A,k G K D,k J B Q,k J R L,k D Q O,k F J J,k G D S,k G L D,k I B S,k E R A]),
  ([N F G K,P D F J,P M Q T,N J M O,N D I M,P F G J,N B D I,N D I J,N B D F],[k A A G,k A A M,k A A R,k D T L,k E D R,k D K I,k J B Q,k I J T,k F J J,k E R A,k G L D]), ([P D F J,N B D I,N E J K,N D L M,P D E G,N G J K,N D I M,P M Q T,P G K R,N J M R,P K R T,N J M O,N D I J,N B D F,P D J M],[k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k E B S,k E B L,k F M G,k E M T,k D K I,k I A O,k L G E,k L S I,k G B M,k G K E,k K M S,k K O A,k G L D,k I I Q,k F B S,k F J J,k I M F,k J B M,k D O A,k E E I,k I B G]),
  ([N J M Q,N A D F,N D F G,N G J K,N E J K,N D L M,P D E G,N B D I,N D I M],[k A A R,k F B T,k F J K,k I M F,k J B M,k D O A,k E E I,k I B G]), ([N B D I,N E G K,N B D F,N J M O,P M Q T,P A B D,P I L T,N F L Q,N G J K,N D L M,P D E G,N D I M,P D F I,P J K M,P G K R,N J M R,P K R T,N B I J],[k A A A,k A A D,k A A I,k A A J,k A A M,k A S G,k E B S,k A F J,k J B S,k E M S,k E M T,k D S S,k B T M,k E D E,k A K E,k L S J,k A F B,k A K K,k E A D,k E B A,k K G M,k F S S,k L S K,k G I Q,k G M B,k E F F,k E T E,k I B T,k I J S,k D M Q]),
  ([N D I L,N B D F,P M O Q,P D F L],[k A A E,k A A G,k A A J,k A A L,k A A M,k A A R,k A L L,k D S G,k D K I,k F M K,k K K K,k B T Q,k E A R,k J B D,k J J S,k E R M]), ([N D E G,N F I M,P G K M,P I L T,N B D F],[k A A J,k A A L,k A A M,k A A R,k D S L,k A I G,k D S G,k F E K,k K A I,k D T L,k B T O,k G F M,k K G L])
]
private def rsT4 : List (List Lit × List Cid) := [
  ([N G J K,P G K R,P I L T,N J M O,N F I M,P M Q T,P M R S,P O Q T,N B D F,P A B D,N F L Q,N B D I,N D L M,P D E G,N E G K,P D F I,P J K M,N J M R,P K R T,N B I J],[k A A A,k A A M,k A A Q,k A A R,k L S L,k J D R,k A I I,k E M T,k F E K,k A O G,k G M R,k F T G,k E Q J,k K M F,k G F M,k E D R,k K G K,k I B Q,k E T E,k D M Q,k I K A]), ([N B D F,P J K M,N F L M,P I L T,N J M O,P M Q T,P M R S,P O Q T,P A B D,N F L Q,N D L M,N J M R,P K R T,N B I J,N K R S,P G K M],[k A A D,k A A K,k A A L,k A A M,k A A R,k E A M,k L R R,k D K A,k E M S,k E M M,k D T T,k L S O,k D J O,k B T Q,k J D F,k L S M,k E T T,k F Q L,k L S Q,k K G O,k L A B,k D T K,k G J K]),
  ([P G J K,P J K M,N F L M,N F L Q,P D E L,N J M O,P A B D,P B D F,P I L T],[k A A D,k A A G,k A A J,k A A L,k A A M,k A A R,k K G R,k E M S,k D K I,k F F R,k B T Q,k L A B,k G A L,k K S K,k I D E,k F O Q,k E D E,k A I Q,k J J I,k K A O,k F B S,k D S S,k J A G]), ([N J M Q,P D E J,P A B D,P B D F,P F G J,P I L T,N F L M],[k A A L,k A A R,k F B T,k F F R,k F J K,k J A G,k B T Q,k F O Q,k K G K,k B E R,k B E S]),
  ([P D E G,N F I J,P I L T,P B D F,N J M O,P F J M,P M Q T,P A B D,N F L M,N G J K,N D L M,P G K M],[k A A J,k A A L,k A A M,k J D F,k E M T,k A S G,k D S S,k L S T,k G R B,k K K E,k E T E,k F O B,k I S J]), ([N K M Q,P K Q T,P D E L,N F L M,P M Q T,N D L M,N F L Q,P M R S,P O Q T,N K R S,P I L T,N B L M,P L R S,N A L M],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k D K A,k D S G,k D L F,k D S F,k F D J,k F F L,k F J S,k F K O,k F L O,k D J O,k D I F,k B T Q,k J D B,k B O S,k I F M,k I O F,k K G S,k I A J,k I A M,k L S G,k L S R,k I D J,k L S S,k E K F,k L T A,k D S L,k A Q M,k K A M,k K G L,k A I Q,k B E S,k F O Q,k B E R]),
  ([P E G J,P G J K,P I L T,N F I K,N E F J],[k A A B,k A A J,k J T R,k A Q J,k D S J,k K G G,k G F M]), ([P B D F,P K M Q,P M Q T,N K M O,P I L T,P A B D,N G I K,N F L Q],[k A A J,k A A L,k A B D,k F G K,k A D O,k G B J,k A B G,k I E A,k E K I,k K K G,k F O B,k F T R,k L Q M,k L R G]),
  ([P K Q T,P I L T,P O Q T,P M Q T,P D E L,N F L Q,N F L M,N D L M,P M R S,N K R S,N B L M,P L R S,N A L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k D F S,k L T B,k D I D,k D K A,k E M S,k D G A,k G T T,k D I E,k D F L,k D J O,k F E R,k F I S,k D B O,k L Q F,k B F J,k B K Q,k B F I,k B K O,k L Q B,k G Q J,k F G K,k L T E,k G F I,k G S F,k L O I,k D T S,k B M R,k E I E,k L R D,k A G S]), ([P G J K,N B D F,P I L T,P J K M,N F L O,P J K O],[k A A D,k A A I,k A A M,k K J J,k L A E,k E M S,k D T K,k G J K]),
  ([P J M Q,N A D F,N E G K,N B D F,N J M O,P F J M,P M Q T,P D E J,P F G J],[k G L D,k G I Q,k G R B,k E F F,k E T E,k I B T,k I J S,k D M Q]), ([P F I L,N B D I,N G J K,P D E G,N D L M,N E G K,N B D F,N J M O,P M Q T,P M O Q,P O Q T,N F I M,N E I J,P I L T,P D F I],[k A A G,k A A J,k A A M,k A A R,k A S G,k F S S,k A I I,k E M T,k D K I,k D S S,k G F M,k A Q Q,k E Q I,k E R A,k G M Q,k L T I,k F J J,k L S K,k J B Q]),
  ([N B D I,N G J K,N D I J,P G K M,N J M O,N D L M,N B D F,P M Q T,P M O Q,P O Q T,N F I M,N E I J,P I L T,P D F I],[k A A G,k A A L,k A A M,k A A R,k L S O,k E M T,k D K I,k E M M,k J D F,k B T Q,k L T J,k K G K,k K G L,k F J J,k E D R,k K K E,k I J T,k E R A]), ([N B D F,N J M O,P M Q T,N D L M,P G K M,P E K O,P I L T,P M O Q,P O Q T,N E I J,P J K M,N F L O,P J K O,N F L M,N K R S],[k A A A,k A A G,k A A J,k A A M,k A A R,k E A O,k L T G,k L R R,k J D R,k D K I,k L S M,k E M T,k D T T,k F E K,k L T K,k F Q L,k G D O,k D L L,k D L R,k D L T,k J F R,k J B Q,k J B R,k F J J,k D Q O,k G D S,k G L D,k I B S,k E R A]),
  ([N F J M,P J M Q,N J M O,P E K O,P M Q T,P B D F,N A I J],[k A A J,k E G I,k E K F,k A E L,k I D J,k G D S,k D L L,k J F R]), ([P J M Q,P F G J,P B D F,N F L M,P G K M,N F I J,P I L T,P M Q T,N J M O,P E K O,N A I J,P D E L],[k A A J,k A A L,k G R B,k L T M,k E T E,k K K E,k K T I,k G B R,k I S J,k D L I,k D S L,k F O Q,k K A M,k A I Q])
]
private def rsT5 : List (List Lit × List Cid) := [
  ([P A B D,N G J K,P G K M,P D E L,P I L T,N F I J,N J M O,P B D F,P M Q T,N F L M,P F J M,N D L M,P F L T],[k A A J,k L T A,k F O Q,k D S L,k A I Q,k K A M]), ([N G J K,N J M O,P M Q T,N J Q R,P B D F,P G K M,P I L T,P E K M,P M O Q,P O Q T,P J K M,N B L M,P F K M,P D E L,N F L M,N D L M,P L R S,P E K O,N A I J,N K R S],[k A A A,k A A G,k A A L,k A A M,k A A Q,k A A R,k F J F,k J D R,k K G S,k E M T,k D K I,k E I R,k L T O,k L G F,k B T Q,k F F D,k F J J,k K G K,k B E S,k G S K,k B E R,k L T Q,k D M G,k L S F,k G D O]),
  ([P K S T,N D L M,P O Q T,N F L M,N F L Q,P D E L,N B L M,P L R S,N E L M,N A L M,P M R S,N G L M,P F G L,P M S T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k L R M,k B O R,k D J B,k D K A,k D K R,k E M S,k D K G,k B O Q,k D J O,k D K E,k D I T,k D K S,k D J Q,k B I E,k L S B,k B R J,k L T F,k B T K,k D F Q,k D G K,k B Q G,k B S J,k D F R,k D G L,k I A O,k B O S,k F D I,k F F K,k F J R,k F L M,k F D K,k F L T,k I A J,k I F M,k K B E,k L T L,k L T R,k L S S,k D L K,k D L L,k L S D,k L S A,k J A L,k G Q K]), ([N A B D,N J M O,P M Q T,N J Q R,P G K M,P E K M,P M O Q,P O Q T,P J K M,N B L M,P F K M,P D E L,N F L M,N D L M,P L R S,P E K O,N A I J,N K R S,N E I J,N F L O,P J K O],[k A A A,k A A D,k A A G,k A A J,k A A M,k A A R,k J D R,k D L K,k D L L,k E M S,k D K I,k D M G,k J D I,k F B M,k L G F,k G D O,k G Q L,k J F O,k J A L,k L K A,k L S D,k L T L,k L T R]),
  ([P B D F,N E I M,P O Q T,P A B D,N F L M,P J K O,P M O Q,P I J O,P O R T,P I J M,P M Q T,N A L M,N J Q R,P G K M,N G J K,P E K M,P J K M,N B L M,P F K M,P D E L,N D L M,P L R S,P E K O,N K R S],[k A A A,k A A G,k A A J,k A A R,k I A J,k I F D,k I F M,k D K I,k F B A,k E K Q,k L T R,k K S F,k L J F,k L K A,k F O B,k F B S,k K E D,k E J S,k D S S,k K S T,k J A G,k F O Q]), ([N G J K,P I J O,P O R T,P M O Q,P O Q T,P M Q T,N D L M,P G K M,P E K O,N E I J,P J K M,N F L O,P J K O,N F L M,N K R S,P I J M,N A L M,N J Q R,P E K M,N B L M,P F K M,P D E L,P L R S],[k A A A,k A A G,k A A J,k A A M,k A A Q,k A A R,k F J F,k I A J,k I F M,k D S Q,k E M T,k I B F,k D K I,k L T T,k L G F,k G I G,k M A A,k L R R,k L T L,k L J I,k L K A,k F J M,k K I I]),
  ([N I L T,P J K O,P M Q T,P G J K,P O Q T,P G K L,P M R S,N A L M,N F L M,N K R S,N D L M,N E L M,P A B D],[k A A A,k A A D,k A A M,k A A Q,k A A R,k L R T,k E M S,k L K B,k D D R,k L I F,k L B L,k G Q L]), ([P L Q R,P L R S,P M R S,P O R T,P O Q T,P O S T,P M S T],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k D J B,k D K A,k D K R,k G B M,k G F J,k G O D,k G Q D,k G S T,k G T M,k D K G,k F M K,k D J O,k D K E,k D I T,k D K S,k D T I,k E O L,k A D L,k A I D,k A Q A,k B A F,k B G T,k B O J,k D J Q,k B I E,k L T S,k D G D,k D G T,k D I I,k D F R,k D G L,k D I J,k F D I,k F F K,k F J R,k F K M,k F L M,k F D K,k F K S,k F L T,k B M L,k B O S,k I F M,k K B E,k B Q D,k I A J,k I A M,k D E F,k L T T,k M A B,k M A D,k L S S,k L T G]),
  ([N D F L,P A B D,P M O Q,P O Q T,P M Q T,N I M O,P I L T,P G J K,P L Q T,N L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A R,k E K M,k B O R,k F E G,k F I B,k D S G,k E M S,k D K I,k F M K,k B O Q,k B K E,k G G G,k B A Q,k B K D,k K A B,k K A D,k G R L,k D S K,k D S Q,k G G J,k E S L,k G Q L,k F A T,k J A F,k J A M,k G S R,k F Q I,k L A J,k E A T,k F M B,k I T I,k L G D,k E S F]), ([P A B D,P G J K,N L Q R,P O Q T,N K Q R,P M R S,P M Q T,P I L T,P L Q T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k G T B,k D K A,k D K R,k E M A,k F I B,k E M S,k D K G,k F M K,k D J O,k D K B,k F L D,k F Q L,k B K E,k G J K,k K S K,k L G E,k L L D,k B K D,k M A F,k A K Q,k F O Q,k G L K,k G L L,k F Q I,k D T K,k E A T,k G Q T,k K G R,k K J J,k L M F,k F L M,k F M B,k D F R,k L Q A,k L G D,k D F Q,k E B Q,k G M A,k G M J,k F G K]),
  ([N F L Q,N E G I,N L Q R,P F I O],[k A A D,k A A K,k A A M,k K Q G,k E M S,k D B E,k K O S,k D B D,k E S Q]), ([N A B D,P I L T,P O Q T,P L Q T,N L Q R,P M Q T,N I M O,P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A R,k D L I,k D L J,k D L K,k F E G,k F I B,k L F R,k E M S,k D K I,k F M K,k G I A,k G G J,k B A Q,k G J K,k A R Q,k E S A,k E S L,k G R L,k D L R,k E T A,k L G A,k G Q L,k G B R,k F D F,k F A T,k J D T,k M A I,k G D B,k I T G,k J A F,k A T M,k G S R,k L A J]),
  ([P I L T,N L Q R,P O Q T,P O S T,N K Q R,P M R S,P M Q T,P L Q T],[k A A A,k A A K,k A A L,k A A R,k D K A,k E M A,k L F R,k D J O,k D K B,k L G E,k M A J,k F Q L,k M A G,k F J B,k F J F,k D G M,k D I A,k I A E,k D G K,k B L F,k G M I,k F J O,k E B K,k L G A]), ([N G J K,N I L T,P O Q T,N J K R,N K Q R],[k A A A,k A A K,k A A Q,k F J F,k F J G,k F J B,k D G M,k D I I,k L J D,k D G S,k D G K]),
  ([P F L M,N I K O,P G I L,P D E G,P A B D,P D G L,P M Q T],[k A A A,k A A B,k A A D,k A A E,k A A R,k B O R,k F M K,k B O Q,k G B A,k G L K,k I E R,k I T D,k E A T,k E S F,k I T I]), ([P B D F,P K Q T,P I K Q,N I K O,P D F L,P A B D,P F I L],[k F O Q,k F O B,k K S S,k E J O])
]
private def rsT6 : List (List Lit × List Cid) := [
  ([N J K O,P A B D,P M Q T,N K Q R,N L Q R,P L Q T,P O Q T,N I L T,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A L,k A A M,k A A R,k D J J,k G T Q,k F M B,k F E G,k F I B,k L F R,k E M S,k D K G,k F M K,k D K T,k F F J,k F J Q,k L G D,k M A L,k B A Q,k D G R,k G R L,k D G K,k L J D,k L R F,k E I J,k E M F,k F B J,k F J R,k F K M,k F L M,k I L A,k J A O,k K A T,k G J A,k K B D,k D S K,k G G R,k M A M,k L D L,k J A K,k K G Q,k K G R,k K G S,k E O G,k F G R,k E D Q,k M A O,k D T K,k D T R,k J D L,k G K Q,k F Q T,k E Q B,k I L I]), ([P A B D,N J M O,P M Q T,P O S T,P O Q T,N K Q R,N L Q R,P L Q T,P M R S],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A R,k M A K,k G T Q,k D K A,k L F R,k F M K,k M A Q,k F J Q,k D J O,k M A L,k B T Q,k I A E,k L E L,k D G M,k G B L,k G O A,k G Q B,k G S R,k M A D]),
  ([N B D F,P F J K,P M Q T,N I L T,P G I L,N K M O,P G J K,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A R,k A B E,k D L R,k D L T,k B O R,k E M S,k D K I,k F M K,k G J O,k B O Q,k D O E,k G J F,k I L S,k F G K,k G E B,k L J O,k J D O,k F L M]), ([N E J K,N I L T,P O Q T,N J K R,N K Q R],[k A A A,k A A K,k A A Q,k F B M,k F B O,k F B J,k D G M,k D I I,k L J D,k D G S,k D G K]),
  ([P L R S,P M R S,P O S T,P O Q T,P O R T,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M A E,k B O R,k G T R,k D J B,k D K A,k L F A,k D K G,k F M K,k F I B,k L F R,k I A I,k D F A,k D J F,k D J O,k D K B,k D K E,k D D S,k D J A,k L L D,k D J Q,k F G G,k M A K,k B Q M,k M A L,k M A T,k L K F,k M A R,k D L I,k D L K,k G G O,k I T G,k A Q I,k E Q R,k M A S,k A E T,k G E B,k J D I,k F L M,k D F R,k L Q F,k D F Q]), ([P M R S,P M S T,P O S T,P O R T,P O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A R,k M B A,k B O R,k D K A,k D K R,k F L F,k E M S,k F M K,k D I Q,k D J G,k D J O,k D K E,k D K S,k D J D,k B T Q,k L F E,k D E T,k D I L,k D I R,k L L E,k L L F,k D J I,k F E I,k F I D,k D J Q,k D J A,k L K J,k D F F,k L E L,k L F O,k B A Q,k M A K,k M A R,k F L T,k D S E,k F B M,k F F A,k F J F,k D L K,k D G L,k I E E,k M A S,k I T G,k D G K,k G E B,k G B T,k L Q K]),
  ([P M Q T,P K Q T,N A B D,N I L T,P O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A R,k L J D,k B O R,k L J B,k A A T,k D L I,k D L K,k D L O,k D K R,k E M S,k D K I,k F M K,k B O Q,k L M G,k D K S,k F L D,k D S D,k F B J,k F J B,k I E E,k I T G,k J T T,k G G O,k G E B,k G E D,k G L K,k G L L,k D M O,k J G T,k F L T,k L J R,k L Q K,k F D O,k F L I,k F M D,k J F J,k K J I,k J I A,k F B S,k L J F,k B I T,k E R T,k D R E,k G E Q,k I B J,k F G R,k G D L]), ([N I J M,P K Q T,P D I K,N A B D,N K Q R,N E G J,N G I M],[k A A A,k A A B,k A A D,k B I T,k B O R,k E R T,k D R E,k B O Q,k I B J,k G A G,k G D L,k F G R]),
  ([P K Q T,N I L T,N M R S,P O Q T,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k M B D,k L J D,k L J B,k D L I,k D L K,k D L O,k D K R,k E M S,k D J Q,k L M G,k D K S,k F L D,k D J S,k D S D,k F B J,k F J B,k F D O,k F L I,k F M D,k I E E,k I T G,k G G O,k G E D,k G L L,k J G T,k J I A,k K J I,k F L T,k F D B,k L J R,k J F J,k M B E,k J I K,k L F K,k D M G,k G D L]), ([P E J K,P A E F,N A B D,P O Q T,P J K O,N F L O],[k A A G,k A A J,k A A K,k K D D,k D L K,k D K R,k I E B,k J G T,k F F S,k G E D]),
  ([P F L O,N K R S,P D E J,P O Q T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k D K R,k F L D,k B I E,k G L L,k G S T,k I T G,k L F R,k F B M]), ([N E J K,N I L T,N A B D,P O Q T,P E K O,P G J O,N K R S],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F B M,k D I D,k D L I,k D L L,k D K R,k E M S,k L K D,k D K I,k L F R,k F B K,k G I T,k D K S,k F L D,k L G F,k G F J,k G O D,k D D I,k L G J,k A Q B,k J O G,k D B A,k G Q Q,k J G M,k D M G,k D A T,k J F A,k G D Q,k I Q M,k J F O,k L K A,k F M M,k L E O,k E S R,k J G D,k L B Q,k D M B,k G D F]),
  ([N I L T,N A B D,P O Q T,P O R T,P O S T,N M R S],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k M B F,k A A T,k D L K,k D K R,k D G K,k D M M,k D K S,k F L D,k D G L,k D I A,k F D K,k F K S,k F L T,k D G M,k B Q D,k M B I,k L J I,k K J M,k F J M,k M B J,k J G T,k M B G,k G E D,k D Q M,k D Q R,k K I B,k I L I]), ([N K O Q,P E J K,P O R T,N A B D,P O Q T,P I L T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A T,k D L K,k D K R,k F L F,k D M M,k I T G,k F K B,k F M A,k G L M,k K J M,k M B G,k D Q O,k D Q R,k K I D,k G E J]),
  ([P M O Q,P K M Q,P K Q T,P O Q T,N A B D,N K L T],[k A A G,k A A Q,k D J S,k L M E,k L M G,k D J Q,k L Q F]), ([P F G J,P K O Q,N M R S,P O Q T,N A B D,P E J K,P I L T,P G J Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k D G L,k B A K,k D L I,k D L K,k D L O,k D K R,k K J T,k I B D,k D K I,k F M K,k D G K,k G I K,k I T G,k F L D,k G I L,k L M G,k G L L,k B L J,k D S D,k G G O,k G J O,k I E E,k D L R,k G E D,k G B R,k G B T,k I S O,k K G R,k G S G,k F L M,k M B M,k F D O,k F L I,k F M D,k J F J,k K J I,k J I A,k M B E,k F D B,k J I K,k L F K,k D M G,k G D L])
]
private def rsT7 : List (List Lit × List Cid) := [
  ([P J M O,P I J M,P K Q T,P I L T,P E J K,N A B D,N M R S,N D L O,P G J M],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k J I J,k L A F,k D L K,k E M S,k D M B,k G I K,k J I A,k G D E,k L M G,k F D B,k I S R,k L F K,k G Q J]), ([P M O Q,N K Q R,N A B D,P O Q T,P F G L,P K O Q,P D F L,P B D L],[k A A A,k A A E,k A A R,k D J S,k D G L,k A E S,k I A B,k F M K,k D J Q,k D G K,k G E B,k G F D,k L Q K]),
  ([P E J K,P I L T,N A B D,N M R S,P O Q T,P O R T],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k M B L,k D L I,k D L K,k D K R,k F L F,k E M S,k J T T,k D G L,k I B D,k G I K,k I T G,k F L D,k D G K,k D G Q,k L M G,k G L M,k G I L,k G I M,k D S D,k F J B,k D D K,k I E E,k G G O,k G E D,k M B R,k E T K,k F L I,k F M D,k M B O,k K J I,k E O B,k B I T,k M B Q]), ([P J K Q,P E M O,P O Q T,P K Q T,N A B D,N I J M,P I L T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k B O S,k G M I,k G S B,k B J A,k L E R,k D L G,k D L O,k A O B,k E O S,k B J L,k I B E,k A O A,k G F M,k E O F,k D M J,k K I D,k G D R,k F K A,k J F Q,k I A B]),
  ([P E M O,P K Q T,N E J K,P O Q T,N A B D,N I J M,P I L T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A Q,k M B T,k A S T,k D L O,k D K R,k F B J,k F A J,k I A R,k L L J,k L M G,k B S M,k G M F,k J F J,k D Q I,k F T E]), ([P M O Q,N I J M,N A B D,P I L T,P O Q T,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A L,k A A M,k A A R,k D J S,k L M E,k E R T,k D L I,k D K I,k D J Q,k G M F,k G R T,k G G J,k J A R,k E J K,k L B B,k F A B,k E O M,k L O K]),
  ([N I J M,P I L T,P O Q T,P M S T,N E J K,N A B D],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A S T,k B O S,k B J A,k E R T,k A A T,k D L I,k D K R,k F A K,k B J L,k D M M,k G G J,k D K S,k M D B,k E O F,k F I B,k F D O,k G S T,k M D A,k D G K,k F B L,k D G L,k K L I,k F K A,k E O S,k K I D,k G E J]), ([N G I L,P K M O,P I L T,N F I J,P G K O,N D L O,P J K Q,N A B D],[k A A A,k A A I,k A A J,k A A L,k A A M,k L A G,k L E O,k D L I,k L A Q,k E O F,k E S R,k J I D,k K I D,k I S J,k D L R,k G B R]),
  ([P K M O,P J K Q,N D L Q,N A B D,P I L T,P D G I,N F I J,P G K O],[k A A A,k A A B,k A A I,k A A J,k L E O,k L E R,k D L I,k D L J,k A Q B,k G I A,k M D E,k G D E,k G G J,k D M B,k A R Q,k J O B,k E S R]), ([N K Q T,N A B D,P O Q T,P I J M,P I L T,N E J K,P O S T],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k D G K,k F B L,k A S T,k D L K,k D L L,k D L M,k D K R,k E M S,k D L F,k F M K,k D G L,k D I A,k F B I,k B Q J,k A T A,k D K S,k D K T,k B T Q,k F D L,k F F O,k F K B,k D G M,k B Q F,k I A O,k L E L,k F B M,k M B I,k L F R,k L G J,k B G R,k K J M,k D J I,k G B M,k G F J,k G O D,k G Q Q,k D J G,k A D L,k A I D,k A Q A,k J F A,k M D F,k B A D,k B G F,k B M R,k D B O,k F M M,k L S D,k D J S,k M A B,k D J Q]),
  ([N K M O,N A B D,P O Q T,P K Q T,N E J K,N M R S,P M S T,P I J M],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F B E,k A S T,k D L K,k D L L,k D L M,k D K R,k D K I,k F M K,k I A A,k L F B,k A T A,k D K S,k F M O,k B T Q,k D F M,k D F T,k F D I,k F F K,k F J R,k L L I,k D J S,k I A J,k F A Q,k F B K,k F B M,k M B I,k J B F,k D J Q,k B Q G,k G B G,k G M I,k L F R,k I A O,k D M G,k D J I,k G F J,k G O D,k G S T,k G T M,k A F M,k D J G,k A I D,k A Q A,k B G T,k E O L,k J A I,k M B R,k D D I,k F D K,k L T T]), ([P M O Q,N K Q R,N A B D,P O Q T,P K Q T,N D L M,P F G L,N F L M,N J K M,P I J M],[k A A R,k D J S,k I A J,k F L O,k D J Q,k D B K,k D F I,k L Q K]),
  ([P G I L,P J K Q,N D L Q,N J K M,N A B D,P I L T,P D G I],[k A A D,k A A J,k G D E,k D L I,k D M B,k G G J,k J O B,k A R S,k E S R]), ([N F G M,P J K Q,N D L Q,N J K O,N A B D,N B D J,P D G M,P F G J],[k A A M,k A K T,k B B J,k D Q Q,k A L T,k I B S,k J M L,k E Q O]),
  ([P J K Q,N A B D,P I L T,N D I O,N D L Q,N F I J,P J M Q,P K Q T,P O Q T,P K M O,N G I O,P F G L,N F L M,P I J M],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k I A F,k L E O,k L E R,k D L I,k D L O,k F F R,k I B E,k A Q A,k M D J,k D E B,k F D O,k F K G,k J F B,k M D F,k M D K,k F K A,k L A F,k L A Q,k I A B,k E O B,k E G T,k E S R,k J F Q,k I S J,k G D R,k A F D,k D M E,k M D L,k J G B,k K I E,k D L R,k G B R]), ([N A B D,P M S T,P O Q T,P O S T,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M B B,k B O R,k D L I,k D L J,k D L O,k D K R,k E M S,k D K I,k F M K,k M B K,k B O Q,k G I A,k D K S,k M B S,k M D D,k M D G,k M D I,k L E O,k A T K,k A T D,k F B S,k F D B,k F A T,k L F T,k L G K,k G O D,k G S T,k G T M,k G Q Q,k J O I,k B G T,k K L J,k E O L,k D M G,k G D Q,k M D M,k F B J,k I A R,k L M G,k B S A,k B S K,k G D J,k G Q F,k J A T,k J F J,k L A M,k F D O,k I A J,k L A O,k E T E,k L O B])
]
private def rsT8 : List (List Lit × List Cid) := [
  ([P M O Q,N F J M,N I K Q,N J K M,N J K Q,P K L T,P I J M,P O Q T],[k A A B,k A A R,k L E T,k F L O,k D R Q,k B S D,k G A R,k L M R]), ([P F J K,P D F I,P A B D,N F J M,P K L T],[k A A B,k G L A,k K S I,k E A E,k F O D]),
  ([P E G J,P I J M,P I L T,N J K Q,N J K M,P A B D,P O Q T,P D E G,N F L Q,N A L Q,N D L Q,N J Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k J L I,k B O R,k G G O,k D K R,k D K I,k B M G,k B O Q,k B L B,k F J B,k D K S,k B M F,k F J J,k I A R,k L L J,k L M G,k E O Q,k I J M,k J O I,k K L J,k B S M,k I S J,k G K M,k K J S,k M D Q,k M D R,k F K G,k E K B,k E Q M,k K I A,k I D J,k D Q Q,k D T M,k I D D,k J J L,k F T E]), ([N M O Q,P G J Q,P K Q T,P I L T,P A B D,N J K Q,P O R T,N D L Q,P G J K,N E G J,N G I L,P D E G],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B K Q,k E S K,k F I A,k D K R,k B K O,k A Q B,k F K I,k F M E,k F M O,k B J F,k J G Q,k L A F,k A S K,k D R E,k E E J,k E O B,k D S T,k A D G,k G J O,k G Q T,k K G G,k L M G,k B E S,k F T R,k F B J,k F G R,k B E R,k I T G,k I T O,k F O Q,k F Q L,k I J R,k F S S,k G K Q,k I B G,k E Q A,k D O B,k J I L,k I K M]),
  ([N K L T,P M O Q,N G I L,P D E I,P A B D,P K M Q,P O Q T,P I L T,P K Q T,N J K O],[k A A G,k A A I,k A A J,k A A L,k A A Q,k D F I,k D J S,k L M E,k B R L,k E G R,k F I B,k L A T,k L M G,k L B A,k D J Q,k B R M,k G Q D,k G S T,k B J I,k D T I,k F G K,k L T E,k L R D,k G S F,k D T S]), ([P I J M,N G I L,P D E G,P A B D,P O Q T,P I L T,P K Q T,N J K Q,P O R T,N D L Q,N J K M],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k A A R,k D B F,k E L D,k E S K,k F I B,k D K I,k F L O,k F M K,k A J D,k G B M,k G S T,k L A T,k A Q A,k E O F,k J D D,k F I F,k B Q R,k I A O,k M D S,k E S R,k E T D,k E T K,k L A E,k B K O,k M D T,k L B B,k M E A,k G G Q,k G J S,k G Q T,k K S M,k L E J,k A S R,k D T K,k F Q F,k F A B,k F O Q,k E B I,k J J E]),
  ([P M O Q,N I J M,P D E G,N J K M,N J K Q,P O Q T,N G I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A R,k B Q A,k D J S,k F G B,k D K R,k L B B,k D L F,k D J Q,k G S O,k D L A,k F K K,k D K T,k D K L,k L K E,k M D O,k I A R,k L M G,k G R T,k L M R,k E J K,k M D R]), ([P K L T,P F G K,N K L S,P A B D,N J K Q,P G M O,N I J M,P I L T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k B Q B,k B O R,k G B F,k G M F,k G R T,k D S G,k B O Q,k D Q I,k B D L,k E J K,k E O S,k F T E,k B D K,k G F M,k M D R,k K I E,k E K B,k F E S,k I D J,k I A R,k D T M,k G J S,k J J L,k L D T,k E O Q]),
  ([N G I L,P K Q T,P I L T,P A B D,N J K Q,P O R T,N D L Q,P D E G,N K L S,N J K M,P O Q T],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k M E B,k D K R,k F L O,k M E D,k L A T,k F K I,k E O F,k M E E,k L M G,k D D L,k F J B,k D D K,k G G O,k E T K,k M D T]), ([P D F I,N E G M,N E G I,P E J K,P K Q T,N K Q R,P O Q T,N M R S,P A B D,P I L T,P G J K,P J M O,P F I L,N D F G],[k A A D,k A A G,k A A I,k A A K,k A A M,k D I G,k A L M,k F O B,k F S S,k A R S,k E E G,k E R T,k D K R,k F L F,k A Q F,k D K T,k A L L,k D T K,k I B G,k D K S,k G L M,k F Q L,k K J J,k K J K,k F L T,k A S K,k E T G,k D O B,k L F K,k I K M,k G K Q,k G M K,k E Q B]),
  ([P I K M,N D F I,P E J K,N E G I,P J M O,P K M Q,P O Q T,P K M R],[k A A D,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k L E S,k L G B,k E M S,k I B E,k G S T,k L G L,k K L L,k G Q Q,k I S O,k K D J,k D S T]), ([N M O Q,N K Q R,P F L T,P O Q T,P A B D,P K Q T,N E G I,P E J K,P K M Q,P K M R,N M R S,P I L T,P G J K,P F I L,N D F G,N D L O,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k B O R,k G G O,k E J A,k E R T,k D K R,k B O Q,k A R R,k E M O,k F K I,k F M E,k D S Q,k J G Q,k M E G,k M E I,k E S E,k G Q J,k F A O,k L F K,k I T F,k E T G,k F O Q,k G L L,k D T K,k K J K]),
  ([N I K M,N D F I,P M Q T,N K M O,P F L T,P O Q T,P K M Q,P A B D,N E G I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A Q,k E J M,k B R T,k F A K,k B O R,k A R S,k E E G,k E S A,k E M S,k I B B,k B R R,k B O Q,k A R R,k A K G,k B A L,k E S L,k D S Q,k G R E,k G Q L,k I T F,k E T Q,k L G G,k F O Q,k E T J,k D T K,k I K F,k K I Q,k G L E]), ([P I K M,P M Q T,P K M Q,P G I L,P I L T,P A B D,N K M O,P K M R],[k A A D,k A A G,k A A J,k A A L,k A A M,k A A Q,k G T A,k L G B,k D S G,k E M S,k G S T,k B A S,k L R G,k B A R,k G F M]),
  ([N K L T,P K Q T,P K M Q,P O Q T,P A B D,P G I L,P I L T,P K M R,N M R S,P G J K,N D L O,P D E G,N J K Q],[k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k G G J,k G G O,k E M S,k L M G,k A Q F,k E S A,k G J K,k K S K,k F B J,k E Q G,k M E J,k D J S,k L M E,k D J Q,k M E L,k E L Q,k E Q A,k E S E,k M E K,k G Q J,k A L I,k F O A,k L F L,k G L E,k D T K,k E T J,k K I Q]), ([P K Q T,P D E G,P O Q T,N M R S,P I L T,P A B D,N J K Q,N J K M,P O R T,N D L Q,N K L S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k F L R,k M E F,k B O R,k D B F,k D K R,k E M S,k F L O,k G G J,k B O Q,k F L D,k B A S,k G A L,k G J K,k K S K,k A R S,k A Q B,k B A R,k E S R,k M E M,k G Q F,k G Q T,k E S E,k E S G,k D T K,k I D E,k L G B,k I A R,k F O Q,k E D D,k G S T,k F B J,k A O M,k J J J,k M E J,k F Q R,k I A Q,k E D J])
]
private def rsT9 : List (List Lit × List Cid) := [
  ([P D E G,N D L Q,P A B D,P I L T,N J K Q,N M R S,N J K M,P O R T,P O Q T,N K L S],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k F L R,k M E O,k D K R,k D A F,k E M S,k D G K,k E M G,k F B L,k F J E,k D K S,k F L D,k B T I,k D G L,k J T T,k A Q B,k B S T,k F L T,k G R M,k L A E,k J F D,k B K E,k G G J,k B K D,k K D I,k F Q I,k G Q Q,k E A T,k L G L,k J I G,k E S E]), ([P G J K,N A B G,P O Q T,P E G M,P F I K,P A B D,P F L T,N G I K,P D E L,P K M O,P E G J],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k G O G,k K A B,k D K R,k D S G,k L M E,k L M G,k A I Q,k D K S,k F L D,k F K I,k F M E,k F G R,k F O Q,k G J B,k B E E,k K E L,k K E M,k B E D,k F L T,k D O I,k D G L,k I K J,k D G K,k G L F,k G G A,k K B R]),
  ([P G I L,N G I K,N G L M,P O Q T,P E G M,P K M Q,N J K Q,P A B D,N I K M,P E G J,P I L T,P F G L,P D G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B J G,k B J J,k B J M,k E G M,k F D S,k F G K,k B A R,k A M O,k D K R,k D S G,k B B S,k B J L,k F S G,k I K T,k K S K,k F Q L,k D K S,k G F M,k E O F,k E B O,k E Q A,k B D F,k M E R,k F J B,k G M L,k G Q A,k G S Q,k L L J,k L M G,k B A E,k B G K,k F T E,k G A R,k G F T,k L M T,k K B R,k F K G]), ([N G J K,N G K M,N I K M,N G L M,P A B D,P O Q T,N J K M,N J K Q,P E G M,P O R T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k B K R,k F I R,k F J B,k F J D,k B I Q,k D K R,k E O F,k F J K,k G Q A,k G S Q,k I A R,k L M G,k D I D,k F G J,k D K S,k L L J,k B A E,k G O L,k B S M,k D S Q,k G I B,k K D R,k F K G,k F K K,k L M R,k B F J,k G A R,k B F I,k L M T,k F T E,k J J O,k L O D,k E J M,k K J S,k M D R]),
  ([N G I K,N I K M,P O Q T,P A B D,P E G J,P O R T,P I L T,P E G M,N G L M,N J K M,N J K Q,P F G L,P D G L],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B J M,k E G M,k F G K,k F G L,k F G J,k D K R,k D S G,k B J L,k M E S,k B R J,k D K S,k E O F,k M E T,k B B F,k G O G,k K A B,k L A E,k G F S,k L M E,k L M G,k A I R,k F L T,k L T D,k F K G,k F G R,k D G L,k B E J,k G S G,k D G K,k B E R,k K D R,k F S M,k M E R,k G I E,k I B K]), ([N M O Q,P K Q T,P E G M,N B D F,P O Q T,P G I K,N E F I,N I K Q,N M R S,P E G J,N D L O,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A Q,k E Q D,k J I G,k B I Q,k D S I,k D K R,k E M Q,k B D F,k G O G,k K A B,k F K I,k F K T,k F L J,k F M E,k G F S,k L M G,k G G E,k J I I,k A Q J,k F I I,k K J K,k F J L,k L F K,k E G K,k E O S,k I K I,k G K L,k G L F,k D T T,k K B R,k K O J,k G G A]),
  ([P G I K,P E G K,P O Q T,P K M Q,P E G M,N M R S,P E G J,P D G I,N D F G,N D L Q,P A B D,P I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A M M,k I S L,k J M S,k B I Q,k B O R,k E J A,k D K R,k F L F,k D S G,k A M L,k J O E,k B A M,k B B F,k G O G,k K A B,k B O Q,k F L D,k G F S,k B R L,k L M G,k G G E,k G F K,k I T I,k A Q B,k A Q J,k B T K,k K S J,k K J J,k F O Q,k M F B,k D J S,k L M E,k D J Q,k D B L,k E I E,k F G B,k L O T,k L F K,k G L E,k D E M,k E R F,k K I Q,k D E L,k G G A,k F J O,k F G I,k L F L,k K O G,k E O T]), ([N D L Q,P I L T,N J K Q,P O Q T,P A B D,P O R T,N J K M,N M R S,N K L S],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F L R,k M E Q,k F L F,k D S G,k F L O,k F M K,k A D T,k A I G,k D S K,k D S L,k D S M,k D S O,k E A T,k A E D,k G O K,k M F D,k E B G,k E F R,k J O F,k M F A,k B S D,k L G B,k I A R,k G S T,k F E S,k F J B,k K L L,k G F S,k L T D]),
  ([N G I K,P G I L,P O Q T,N I K M,P K M Q,N J K Q,P A B D,P I L T,P F G L],[k A A J,k B J M,k E L A,k E S E,k B J S,k A M Q,k G G J,k D S K,k D S O,k M E S]), ([P E G J,N L Q R,P G J R,P L Q T,N E F J,P G J K],[k A A B,k A A J,k A Q J,k K A B,k D S J,k K O T,k G G G]),
  ([P M O Q,P F G K,P K M Q,N E G K,P O Q T,N K L T],[k D J S,k L M E,k D J Q,k E T Q,k G R E]), ([P I L T,N J K M,P O S T,N M R S,N J K Q,P A B D,P O R T,P O Q T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F L R,k B O R,k D B I,k D A A,k D K R,k D A G,k D S G,k E M S,k F L O,k B O Q,k D J E,k D K S,k F L D,k G T S,k M F E,k A O R,k F R E,k G O D,k G M T,k F E G,k F I B,k F J Q,k L G B,k F B J,k F E S,k F J B,k B A Q,k B K E,k I L R,k G F S,k I M A,k G R M,k M F F,k B K D,k B A O,k G Q F,k I L T,k D O G,k E G K,k L F T,k D E M,k E F G,k E I O,k D E L,k E I D,k M F G,k A R R,k D S K,k G G I,k E E G,k I L O,k M F I,k F M D,k I O M,k K D K,k K D L,k F S I,k G R G,k F R R,k L D I,k D G M,k D M S,k F A R,k I L Q]),
  ([N L Q R,N E G K,P D E I,P E J K,P L Q T,P G I K,P O S T,P D E G,P J M O,P O Q T,N M R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k D J J,k A S A,k B O R,k D K R,k F L F,k E M S,k J T T,k D K T,k A Q F,k D R D,k E R T,k B O Q,k F L D,k B A O,k G R O,k A D G,k L F T,k F D B,k K B M,k K D K,k K D L,k M A I,k G R G,k G A K,k G A F,k D G M,k L D I,k K D E,k F A R,k G L L,k I T F]), ([N E G K,P G I K,P O Q T,N M R S,N K Q R,P J M O,P D E I,P E J K,P L Q T,P O S T,P D E G],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k A S A,k M F K,k D K R,k E M S,k E R T,k G S T,k D K S,k F L D,k B A O,k K K R,k B I E,k L F K,k K J G,k F D B,k F K S,k K D K,k G R F]),
  ([P G I K,N E G J,P J M O,P A B D,P F K L,P G K L,N M R S,P E J K,P L Q T,P O S T,N B D J,P O Q T,N I L T,P M S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B O R,k L J B,k A R R,k D S K,k D K R,k E M S,k B O Q,k L M G,k D S Q,k D K S,k F L D,k G G I,k G J F,k M F L,k E R T,k I T E,k L J G,k G L L,k E D F,k E T I,k K J G,k K J K,k F K S,k D T K,k F O I,k F O Q,k J E K,k K T L]), ([P K O Q,P E G I,P G M O,P A B D,P D F L,P G J K,N E G J,N G I K,P J M O,P O Q T,N I L T],[k A A A,k A A B,k A A G,k A A M,k A A Q,k D G L,k L J R,k L J B,k D G K,k L A D,k L M G,k E E J,k E O B,k F G R,k G J O,k K G G,k M A O,k D T M,k I J R,k K I A,k G K Q])
]
private def rsT10 : List (List Lit × List Cid) := [
  ([P E G K,N E G J,P O Q T,P G J K,P G M O,P A B D,N G I K,P J M O,N I L T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A S B,k B K Q,k D S K,k D K R,k B K O,k D K S,k F L D,k I T E,k G L L,k M F O,k F K A,k F L T,k J G O,k K D A,k K J J,k L A E,k F R A,k F T L,k E D Q,k I L L,k I E J,k D M O]), ([N B E G,P J K O,P O Q T,P K M R,P B J K,P D E G,N E G K],[k A A G,k A A K,k I O K,k E E M,k D K R,k G G T,k D K S,k L D Q]),
  ([P E G I,P J K O,P O Q T,P E J K,P A B D,N I Q R,P G K R,P G K Q,P K M R,P D E G,P G J K,P L Q T,P B E G],[k A A G,k A A I,k A A K,k A A M,k G O T,k L A E,k D K R,k F L F,k B O B,k I L L,k I M B,k I T D,k D K S,k F L D,k F R B,k F R E,k G F E,k J G L,k J L G,k K J J,k F I K,k L B T,k D Q M,k D B A,k E O F,k D A T,k J I D,k K M I,k D T K,k F T S,k F O Q,k K B L,k K T A]), ([N K O Q,N G I K,P K M R,P E J K,P O Q T,P A B D,N I Q R,P G K Q,P D E G,P G J K,P L Q T,P B J K,N E G K,N K Q S],[k A A D,k A A G,k A A K,k A A M,k D G G,k D K R,k E M S,k D G M,k D K S,k F M A,k E T T,k M F R,k M F S,k E S E,k K D I,k L G L,k G Q Q]),
  ([N E G J,P G M O,P A B D,P G J K,P J M O,P O Q T,N I L T,P K M R,P E J K,P L Q T,P B J K,P F K L,N M R S,P O S T,N B D J,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B K Q,k L J B,k D S K,k D K R,k L K D,k B K O,k L M G,k D L B,k M F M,k F G R,k M F Q,k L J S,k E T S,k M F T,k B O A,k L J R,k L E B,k E S F,k I T D,k M F O]), ([N G I K,P K M O,P A B D,P G J K,P D E L,P O Q T,P E G J,P G M O,N I K O,P F I L,N K Q R],[k A A B,k A A J,k A A M,k E G O,k F G Q,k F G R,k G G O,k K A B,k D S G,k D G K,k A I G,k D S O,k A I Q,k K D R,k M A O,k G I E,k D T M,k K I A,k K S S,k F S M,k M E R,k I B K]),
  ([N M O Q,P F K L,P A B D,P O Q T,N M R S,P G J K,N I L T,N E F J,P K M R,P E J K,P L Q T,P B J K,P O S T,N B D J,P M S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B O R,k L J B,k D S J,k I L A,k D K R,k B O Q,k L M G,k D K S,k F K I,k F L D,k F M E,k F M O,k G J B,k M G A,k A Q J,k G E S,k G G O,k J T Q,k K A B,k K E L,k K E M,k K G G,k A D R,k D S O,k A I Q,k F L T,k F J L,k E A T,k D G L,k L J R,k D G K,k M G B,k B A M,k G M A,k G F K,k L F K,k D R R,k E G K,k I E O,k I K E,k F T L,k M F B,k F O I,k F O Q,k A I O,k K T L,k K B R]), ([P B D F,P K M Q,P M Q T,N K M O,P A B D,P D F L,P F K L],[k F O Q,k F O I,k K T K,k E K I]),
  ([N F L T,N E F I,P O Q T,P I J R,N K Q R,P K Q T,P F G J,N K M O,P K M Q,P M Q T,P G I K],[k A A D,k A A G,k A A J,k A A Q,k D F G,k K T K,k B A K,k D S I,k I B D,k E R F,k K I Q,k K S J,k G G A,k F J M,k K O G,k L J A,k E O T]), ([N J K M,N J K Q,P M S T,P O R T,P O S T,P O Q T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A R,k M B B,k M D O,k B O R,k D K R,k F L F,k D S G,k E M S,k F L O,k F L R,k M F J,k B O Q,k D K S,k D J D,k L J B,k D J A,k L M G,k E I J,k E M F,k F B J,k F E S,k F J B,k F Q Q,k B F J,k G F S,k B K Q,k B F I,k B K O,k M G D,k D F I,k D J S,k L M E,k D D G,k D G L,k D J Q,k D B L,k D G K,k L J O,k F G B,k E L Q,k F E B,k F G K,k L J G,k B A L,k G F K,k G J F,k D E L,k G R E,k M F I,k F G I,k E I E,k E L K,k F Q G,k E A T,k I T I,k M G E,k D T K,k M G F,k L O T,k G L E,k E R F,k K I Q,k G G A,k F J M,k K O G,k L J I,k E O T]),
  ([P K O Q,P G K Q,P D F G,N G M Q,P O Q T],[k A A A,k A A G,k A A K,k A A M,k A A R,k D G L,k I A B,k D K I,k D G K,k F M B,k G K D,k L D O,k E O G]), ([P J K O,P D F G,P M O Q,P O Q T,N I M O,P G J K],[k A A A,k A A D,k A A I,k A A M,k L A I,k L A E,k E M S,k G J J,k J D J,k L E L,k G O A]),
  ([N B D F,P F I L,P O Q T,P G J K,P F G M,P J K M,P B J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k B L A,k B Q B,k I L E,k L E O,k I L A,k D K R,k L F B,k E M S,k D L F,k D K I,k F M K,k B K S,k B O T,k D K S,k D L A,k F M O,k L L I,k D K T,k B T Q,k D J S,k L A B,k D J Q,k D K F,k G J A,k G L K,k M B B,k M D O,k K B D,k K G Q,k K G R,k K G S,k F G R,k D T K,k E D Q,k D T R,k G J K,k G K I,k G K J,k L K A,k B O L,k M G J,k E O R,k F L T,k J S F,k D G L,k L J R,k M G I,k F R G,k D G K,k E T S,k G K Q,k I M S,k E Q B,k D M O,k F R K]), ([P D L Q,P K O R,P M Q T,P G I L,P D G L,P D E G,P J K M,P D J K,P A B D,N D F Q],[k A A G,k A A L,k A A Q,k A M G,k G O D,k J A K,k L G D,k M A M]),
  ([N E G I,P K O R,P M Q T,N G I K,P J K M,P E J K],[k A A D,k A A G,k A A M,k A A R,k E S F,k K A R,k E M S,k D K I,k G Q L,k L G I]), ([N J K O,P B D F,P A B D,P F I L,P O Q T,P D E G,P G I L,P J K M,P E J K,P D E I,P D J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k B Q B,k L E K,k D K R,k F M B,k L F B,k E M S,k J T T,k F M K,k B O T,k B D Q,k F M A,k L L I,k F O I,k D G L,k L L T,k E K L,k D G K,k G R L,k B G Q,k J A O,k B G O,k F Q B,k M G L,k A Q A,k J D G,k F A O,k G Q J,k M G M,k G G J,k I T D,k L J R,k M A O])
]
private def rsT11 : List (List Lit × List Cid) := [
  ([N J K Q,P M S T,P O R T,P O Q T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A R,k M B B,k M D O,k M G G,k D K R,k E M S,k F M K,k D B S,k I A A,k L E O,k B T Q,k L L I,k D F T,k F M O,k E I J,k E M F,k F B J,k F E S,k F J B,k D J S,k I L A,k K A F,k K G M,k L A B,k D J Q,k D K D,k G R Q,k M G K,k G J A,k F O B,k K B D,k K B E,k I T T,k D S K,k D S Q,k G S L,k M G O,k K D M,k K E D,k K E I,k G I I,k G B L,k G O A,k G S R,k J A E,k L R S,k F O Q,k K S K]), ([P D F L,P J K M,P O Q T,P M Q T,P O R T,P J K O,N K R S,N J Q R,P F K M,P A B D,P I L T,P B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k A E T,k F O K,k F O Q,k I E F,k B Q B,k G T T,k I A D,k L E O,k I K S,k D K R,k D L D,k E M S,k D K L,k F M K,k F D J,k F J S,k F D M,k F M R,k F M O,k K S K,k M G Q,k F Q T,k F S J,k I A K,k F I B,k F I D,k L A E,k G B M,k D J G,k I J L,k L T R]),
  ([P J K M,P I L T,P A B D,P B D F,P M Q T,N K R S,P O Q T,P O R T,P J K O,N J Q R,P M S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k B Q B,k G T T,k L E O,k D K R,k F M K,k F F L,k F J S,k F M R,k F M O,k B T Q,k M G R,k I A K,k L E L,k G B L,k G O A,k G Q B,k G S R,k I F M,k D T F,k J A K,k K G S,k I D J,k A I Q,k E M I,k E K F,k K A M,k L F R,k D S L,k G S T,k L T A,k L S S]), ([P G J K,N D F L,P J K Q,P K M R,N J K M,P A B D,P I L T,P K Q T],[k A A A,k A A D,k A A G,k A A J,k A A L,k A A M,k A A Q,k G O I,k G R A,k B Q J,k L A Q,k E M S,k D S K,k B Q I,k G A L,k G G J,k G Q J,k I D E,k E S E,k E B T,k L G B,k J J G,k G S T]),
  ([P I L T,P M Q T,P M S T,N K R S,P J K Q,P B D F,P A B D,N M R S,P O Q T,P O R T,P J K O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A Q,k B Q J,k I A D,k L E R,k I A O,k F K E,k I B E,k M G S,k D B Q,k D B T,k F L R,k L K M,k D F Q,k G B G,k I D J,k E K B,k G A S,k K T F,k K T T,k F O Q,k F Q A,k M G T,k E K R,k B B G,k E L F,k F J F,k G R E,k I D I,k L F R,k E B D,k G S T,k J E R,k B I B]), ([N G J K,P I J M,P A B D,P B D F,P J K O,P O R T,P O Q T,P M Q T,N J Q R,P G K M,P E K M,P J K M,P F K M,N K R S,N I L T,N K Q R],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k F J F,k F J B,k B Q F,k I A D,k L E O,k D K R,k F M K,k L F R,k L E R,k F D M,k F M O,k D J I,k G B M,k G F J,k G O D,k G Q D,k G S T,k D J G,k A D L,k A I D,k A Q A,k D T I,k K F I,k B G T,k B I E,k M A B]),
  ([P M Q T,P B D F,N K R S,P A B D,P J K O,P O Q T,P O R T,P J K Q,P M S T,N M R S],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k A B D,k M I A,k B Q F,k B Q J,k I A D,k I A F,k L E R,k A D O,k D L D,k E M S,k D L F,k D K I,k F M K,k L J D,k B Q I,k I A O,k F F Q,k I B E,k A B G,k L J K,k D K K,k B T Q,k D F Q,k F O J,k D E Q,k L E L,k D F R,k E K K,k B S E,k D B T,k F D I,k F J R,k B O S,k L E O,k L J F,k M I B,k F M M,k E M J,k G B L,k G O A,k G Q B,k G S R,k L K A,k I F G,k I F L,k L A I,k L S A,k E D I,k G Q L,k G Q M,k D S S,k L G F,k A R G,k A O Q,k L R S]), ([N J K R,N I L T,P O Q T,N M R S,P F K L,N M O Q,P G J K,N E F J,P L Q T,P A B D,P O S T,P M S T,N K R S,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k E I L,k E M I,k F B M,k D K R,k F Q Q,k F M O,k M G D,k L E O,k F L R]),
  ([N I L T,P G J K,P O Q T,P B D F,P F K L,N M O Q,P O S T,P M S T,N K R S,P I J O,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k L J I,k L J J,k M B B,k M D O,k M G Q,k A D O,k D K R,k F L F,k E M S,k L K D,k E M L,k F F I,k A B D,k D D E,k G T I,k L E R,k D K S,k F M O,k D J D,k F O G,k A B G,k L E O,k D J A,k E K B,k F T T,k M I E,k K Q R,k L B Q,k L F R,k L G J,k G B M,k G S T,k D B A,k A D M,k B I B,k D A T,k I F Q,k K S L,k E B T,k F O Q,k J E S]), ([N F L Q,N A F G,P A B D,N J K M,P J K Q,N D F L,P G J K],[k J J G,k K L A,k E B T,k I D E]),
  ([P G J K,P B D F,P O Q T,P J K O,P O S T,P M S T,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k G T G,k G T F,k M B B,k M D O,k M G Q,k B Q F,k B K Q,k L A E,k L E M,k A D O,k D K R,k F L F,k E M S,k D G M,k F F Q,k A B D,k L E R,k B K O,k D K S,k D J D,k B A S,k M I D,k B G D,k A B G,k D J A,k G R M,k D J Q,k D J S,k F M D,k F M M,k M I F,k L A K,k G A L,k K S K,k F L R,k F O Q,k M I G,k G A F,k G S T,k K A B,k K A D,k L F R,k L G B,k D S K,k D S Q,k F B M,k G G J,k I T E,k E S E,k M F K]), ([P B D F,P J K O,P O Q T,P O S T,P M S T,P O R T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k M B B,k M D O,k M G Q,k M I I,k I A D,k I A E,k D K R,k L E R,k E M T,k F K E,k D G M,k D K S,k F J F,k M I D,k L F R,k L G J,k D J Q,k G B M,k G S T,k D J S,k I J L,k B I E,k F M D,k F M M,k I D J,k K J K,k L E O,k B K T,k E K B,k E L F,k K I F,k I D K,k F O B,k E B D,k J E B,k J E R,k K T A,k F O Q]),
  ([P I L T,N G K M,P E G J,N D I J,P G K O,N F I O,P A B D,P D I L],[k A A I,k A A J,k A A M,k F Q L,k D S G,k E O F,k I K A,k K I D,k E E M,k G F M,k K B J]), ([N J K M,P J K R,P I Q T,N F I K,P M S T,P I J O,P O R T,N D I J,P G K O,N F I O,P A B D,N A I J,N G J K],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k B L B,k E L F,k E S R,k F I T,k B E K,k D K R,k L F R,k D S G,k B K T,k I D K,k D K S,k F F S,k G O D,k G S T,k E O F,k E B D,k A Q B,k K L F,k J F L,k L M B,k M I K,k L J I,k L J Q,k L K D,k F F F,k E Q A,k J G I,k G F R,k E Q M,k K M L]),
  ([N G J K,P J K O,P O R T,P O Q T,N K R S,P M S T,P A B D,N B D F,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F J F,k B Q F,k B Q J,k I A D,k L E R,k D S G,k F M K,k L F R,k B Q E,k I A O,k F D M,k F F Q,k F K E,k I B E,k D J I,k G B M,k G F J,k G O D,k G Q D,k G S T,k L G J,k D J G,k A D L,k I J L,k A I D,k A Q A,k A Q B,k J O G,k D T I,k K F I,k B G T,k B I E,k K L I,k D B A,k J G J,k D T R,k D A T,k G K S,k J I E,k M I L,k B Q B,k I A A,k L E O,k E R G,k B A D,k B M R,k F M M,k D J S,k M A B,k D J Q]), ([P J K M,P J K O,P O Q T,P G J K,N B D F],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A R,k L E O,k D K R,k F M K,k F L D,k F M O,k B T Q,k L E L,k G S R,k E A M,k K G R,k G L L,k D T K,k L T G,k M G J,k L K A])
]
private def rsT12 : List (List Lit × List Cid) := [
  ([P J K R,N I Q R,P J K Q,P G J K,N B D F],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A Q,k L B Q,k L F R,k E M S,k G O D,k G S T,k J M B,k K L A,k D T K]), ([N I L T,P F K L,N M R S,P O Q T,N M O Q,P G J K,P L Q T,P A B D,P O S T,P M S T,N K R S,P J K Q,N B D F],[k A A B,k A A G,k A A J,k A A M,k A A Q,k G T I,k D S G,k L K D,k M I Q,k F F A,k M I E,k G F S]),
  ([P J K O,P M S T,P O S T,P O Q T,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k M B B,k M D O,k M G Q,k M I J,k I A B,k I A D,k I A E,k L E M,k F L F,k E M S,k L E R,k F F Q,k D G M,k D J D,k B G D,k M I M,k D J A,k L A E,k M I O,k D B T,k D F I,k M I R,k G J K,k D T K,k K J J,k K K O,k G L L,k G S M,k I L E,k M I Q,k E I L]), ([P G J K,P J K Q,P A B D,N J K O,P K Q T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k G O I,k G R A,k B Q J,k L J D,k F M B,k L A Q,k E M S,k D S K,k B Q I,k G A L,k G J K,k K S K,k G G J,k G Q J,k I D E,k D T K,k E S F,k E D A,k F O Q,k L G D,k J J G,k G S T]),
  ([P B D F,P A B D,N J K O,P O Q T,P J K Q,P D E L],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A Q,k A A R,k D D E,k B Q J,k I A F,k D K I,k I B A,k L K O,k B Q I,k I A O,k D G K,k G B G,k G S B,k L J D,k M I T,k I D J,k B L F,k E L G,k E S S,k E K D,k E K G,k B L E,k F J O,k I D K,k K K D,k K T F,k K T S,k B F R,k E B E,k F O B,k F O Q,k F O S,k E J L,k I S J,k A I Q,k E K O,k L G A,k D S O,k G S T,k B G S,k B I B,k J J G,k J A J,k K D B,k E D A,k F J R,k F K G,k I D F,k K L Q,k G A Q,k L Q T]), ([P F G M,P G M O,P J K Q,P K Q T,P E G J,N B D F,N F I O,N J K O,P J M O],[k A A A,k A A I,k A A J,k A A M,k E A A,k K I L,k D B J,k L J D,k K I E,k D S G,k G L B,k F S S,k G F M,k I J S,k A B O,k K B K,k K B M,k D M R,k D O T,k I B T,k G I L,k E F E]),
  ([N J K M,P A B D,P J K Q,N B D F,N J K O,P O Q T],[k A A A,k A A G,k A A L,k A A M,k A A Q,k D B Q,k D D E,k B Q J,k I A F,k D L F,k D E O,k I B A,k L K O,k B Q I,k B R D,k I A O,k D K T,k D G K,k D E S,k G M I,k G S B,k L J D,k M I T,k D T R,k E M T,k E S R,k G K Q,k G K S,k L Q T,k D E B,k F K G,k M J B,k B B J,k D T M,k E D S,k E A E,k G J Q,k G L B,k B M F,k E Q M,k E O Q,k I J T,k J J Q,k F Q L]), ([P M S T,P O Q T,P O R T,P O S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k M B B,k M D O,k M G Q,k M I S,k D K R,k D K I,k F M K,k B Q J,k D D E,k D D I,k D K S,k B T Q,k B R D,k L K O,k D G K,k G B G,k G M I,k G O M,k G S B,k L J D,k M I T,k D S Q,k B L F,k E L G,k G I J,k B L E,k I D K,k A T I,k E B E,k D T G,k M J A,k D T R,k M J D,k D B J,k I A A,k L F B,k F M D,k D F T,k F J R,k L L T,k F J F,k J B G,k L F R,k L G F,k F Q L,k G O D,k G K R,k A Q A,k L T K]),
  ([N J K O,P J K Q,P G M O,N J K M,P E M O,N B D F,P O Q T,N G J K],[k A A J,k A A M,k M J D,k F J A,k D L O,k D L T,k D G K,k J F Q,k G L B,k G D R,k E Q M,k K I L,k I B S,k D Q Q]), ([P J K Q,P I L T,P O Q T,P K M O,N B D F,N G J K,P O S T,P G M O,P E M O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k L E O,k L E R,k B L B,k E L F,k E S R,k M J F,k I B E,k B K T,k A M K,k I A B,k I A E,k E O F,k F K A,k D G M,k K I D,k F J F,k L F R,k L G J,k G O D,k G S T,k J O G,k E A Q,k K L I,k A L L,k D T R,k M D F,k G K S,k M I K]),
  ([P I L T,N G J K,P O S T,P O R T,P O Q T,N B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A Q,k M J E,k B I Q,k D K R,k D K F,k D K O,k F G J,k D K S,k D J S,k D K Q,k F D O,k F K G,k F M M,k L E O,k M J G,k F J B,k M F J,k I A R,k L L J,k L M G,k D L O,k B S M,k G M F,k J F J,k D M G,k G D J]), ([N G J K,N B D F,P O R T,P O Q T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M J E,k M J I,k D K R,k D S G,k D K F,k D K O,k L J B,k L K D,k D K S,k F L D,k D J S,k D K Q,k L M G,k F M M,k M B K,k F J B,k M A L,k L E O,k L F R,k L G J,k E S R,k M J D,k G O D,k G S T,k D B A,k B Q F,k A Q B,k K L I,k D A T,k L J I,k D T R,k F F F,k F J M,k G K S,k J G I,k K B I,k E Q M,k G F R,k K M L]),
  ([N I L T,P J K Q,P A B D,P K M R,P G J K,P L Q T,N K Q S,P G M O,P J M O,P J K O,N B D F,N K R S,P O Q T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A M,k A A Q,k B L I,k G T E,k L E R,k E M S,k L K D,k B L G,k L E Q,k M I Q,k E I L,k F B M,k I L A,k I L E,k G J B,k G L L,k K E L,k K J G,k D S K,k M F Q,k M F T]), ([P J K Q,P J K O,N B D F,P O Q T,P G J K,P K M R,P A B D,P L Q T,N K Q S,P G M O,P J M O,N K R S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A Q,k M J K,k L A E,k L E R,k E M S,k G J K,k D T K,k K J J,k K K O,k G L L,k G S M,k I L E,k M I Q,k E I L]),
  ([P J K O,P A B D,P O Q T,N B D F,P O S T,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k M I S,k M J J,k B Q F,k I A B,k I A D,k I A E,k D K R,k F L F,k E M S,k D K F,k D K O,k M I O,k B Q E,k L L K,k D G M,k D G I,k D K S,k F L D,k D J D,k D J S,k D K Q,k D B K,k F L S,k D J A,k F K G,k M J L,k E I J,k F B J,k M F J,k I L A,k I L E,k L K D,k G J B,k G L L,k K E L,k K J G,k D S K,k M F Q,k E T S,k M F T]), ([N E G K,P A B D,P G M O,P K O Q,P G J K,P D F L,P J M O,P O Q T,N I L T,N M R S,P E J K,P L Q T,P O S T,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A Q,k A S I,k L J R,k L J B,k D S L,k A R R,k B R O,k L M G,k D S Q,k M F L,k E S E,k M F O])
]
private def rsT13 : List (List Lit × List Cid) := [
  ([N G I K,P A B D,P G J K,P K M O,P O Q T,P D E L,P G M O,N I K O,N E F J,N I L T,P J M O,P E G K],[k A A A,k A A B,k A A G,k A A M,k A A Q,k L A D,k M F Q,k L J B,k E O B,k L M G,k K G G,k M G B]), ([P A B D,N B D F,P O Q T,P O S T,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M J E,k M J J,k M J M,k B O R,k D K R,k L F A,k D S G,k E M S,k D K F,k D K O,k F M B,k B O Q,k D K S,k F L D,k F M A,k D J S,k D K Q,k D G R,k L L O,k L L S,k F K G,k F L I,k F M D,k D G K,k D B M,k M I T,k M F J,k L J B,k L J R,k L M G,k E I J,k F B J,k F E S,k I L A,k I L E,k G F S,k G L L,k M J O,k G O J,k M J Q,k E O G,k G F A,k G J F,k G Q J,k B A M,k A E B,k D T K,k G F K,k E A T,k K J K,k F J L,k L F K,k D R R,k E R T,k I E O,k G A G,k G G I,k F T L,k D R E,k D S O,k M F B]),
  ([N B D F,P O Q T,P O R T,P O S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k M J E,k M J J,k M J R,k D K R,k E M S,k D K F,k D K O,k D L R,k D K S,k D J S,k D K Q,k G J O,k F M D,k M B K,k E O B,k G J K,k L A F]), ([P K Q R,P F K L,P D E M,P B D F,P E M O],[k A A G,k A A K,k A A Q,k D K R,k G S Q,k L M G,k L L J,k G B S,k B G K,k J E J]),
  ([P G J K,N A B D,N J K M,P I L T,P E M O,P O Q T,P J M R,N E J K,P B D F],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A S F,k D R J,k D L O,k D K R,k E M S,k A Q L,k A S I,k D K S,k E R E,k A D I,k M J T,k F B J,k L A Q,k G A I,k E R T,k L F T,k L G K,k G O D,k G Q Q,k M D K,k J F B]), ([P J K Q,N A B D,P I L T,N D L Q,P O Q T,P K M O,N G I O,P F G L,P E M O,N E J K,P D G I,N F L Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A R,k J O G,k K L I,k L E O,k D K R,k F M K,k D M G,k M D F,k D B Q,k F I L,k B G T,k F K B,k G D Q,k D G L,k D G K,k M B T,k M D M]),
  ([N A B D,P I L T,P G M O,P E M O,P O Q T,P B D F,P K M O,N M R S,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M B S,k B O R,k B T T,k L E O,k D L I,k D L J,k D L O,k D K R,k B O Q,k A T K,k D B F,k G I A,k D K S,k F D B,k M K A,k B L B,k E L F,k E S R,k B L Q,k A M K,k A R Q,k E O K,k G G J,k G G M,k F I B,k F I K,k G O D,k G S T,k M K B,k F B J,k I A R,k L M G,k B S K,k G M F,k J F J,k D M G,k G D J]), ([N E J M,P I J M,P J K Q,P B D F,P A B D,N J K M,P O Q T,P I L T,N M R S],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A L,k A A Q,k A T J,k F D B,k L E R,k B A A,k D T B,k L F T,k I B E,k D T F,k G B M,k G S T,k M J A,k I J L,k B I E,k I A B,k I D J,k F D K,k E K B,k J E O,k K I F,k F O Q,k B E S,k B E R]),
  ([N G J K,P G K O,P A B D,P I L T,P E J M,P J M Q,P B D F,N J K M,N K R S],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A T K,k B L B,k F J F,k D I D,k B K T,k L F R,k F J D,k E O F,k G Q D,k G S T,k K I D,k D T I,k K E S,k B E S,k A I Q,k B E R,k F O Q]), ([P J K O,P E J M,P L Q T,P O S T,P O Q T,N M R S,P A B D,P J K Q,N J K M,P J M O,P B D F,P I L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A T K,k D B Q,k F L R,k A B D,k I A B,k I A E,k L E M,k A D O,k D K R,k E M S,k D G M,k A B G,k F K B,k B M M,k M K F,k L A E,k G A L,k K S K,k F O Q,k M I G,k G A F,k G S T,k K A B,k K A D,k L G B,k D S K,k D S Q,k G G J,k I T E,k E S E,k M F K]),
  ([P I J M,P J K Q,P O Q T,P B D F,P A B D,P L Q T,P O S T,N M R S,N J K M,P J M O,P I L T,P I M O],[k A A I,k A A J,k B Q Q,k M K E,k K D T,k M K G,k D D E,k M J A,k G O Q,k A J T,k D S Q]), ([N D E L,P B G I],[k A A G,k A A J,k A A L,k A A Q,k D T I,k I K T,k G Q D,k F I B]),
  ([P I L T,P O Q T,P O S T,P O R T],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M J E,k M J S,k B T T,k D K R,k D A G,k E M S,k D K F,k D K O,k D K S,k D A K,k D J S,k D K Q,k D A L,k F D O,k F K G,k F M D,k F M M,k L E O,k M K D,k F M S,k M F J,k M K I,k B J A,k B O S,k E G K,k B J L,k M K J,k E J F,k M J A,k I A B,k I A E,k M K G,k F K A,k D G M,k D S T,k K I D,k M B I,k F O B,k K J M,k E J K]), ([N E J M,N E F I,P O Q T,P B D F,P A B D,P J K O,P E J O,N D F I,N K R S,N M R S],[k A A A,k A A G,k A A J,k A A K,k F D B,k D S T,k D K R,k J D T,k M B I,k D K S,k J E M,k K J M,k F O Q,k E J K,k K T A,k L G K]),
  ([N F L O,P J K O,P O Q T,N I L T,P K M R,P F I O,P B D F,P A B D,P D E L,P E J M,P J M O],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A B D,k K D E,k B Q F,k I A B,k A D O,k D K R,k E M S,k A B B,k A I Q,k B Q E,k A G F,k D G J,k D K S,k F F S,k A B S,k F O Q,k K J G,k D G M,k G E T,k F T L,k K T A,k F I K,k L G J,k L G L,k F J F,k E S E,k K E L,k J G L,k D S K]), ([P J K O,P D E L,N I L T,P B D F,P A B D,P O Q T,P J M O,N M R S,N J K M,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A B D,k F L R,k B Q F,k I A E,k B O R,k A D O,k D K R,k E M S,k L J I,k D G M,k B O Q,k A B G,k F L D,k F D E,k F F G,k G J B,k F O G,k K E O,k E K B,k D S Q,k K I F,k B A Q,k F O B,k G R M,k A I K,k M K L,k K B M,k K D L,k K D T,k M K M,k A J O,k B I E,k F O L,k F S E,k G A D,k G B B,k G S T,k I T F,k I E R,k F I B,k L F R,k L G B,k E A T,k F J F,k E E T,k I T I,k K A B,k I E T,k E S E,k D M O,k I M B])
]
private def rsT14 : List (List Lit × List Cid) := [
  ([P E J M,P D E L,P B D F,P A B D,P K O Q,P O Q T,P J M O,N E F K,N I K O],[k A A A,k A A B,k A A J,k K B S,k K D S,k B O R,k K T L,k B O Q,k F O Q,k A I Q,k I T F,k K A D,k D S Q]), ([P D E L,P G M O,P O Q T,P B D F,P A B D,N M R S,P J M O,N I L T,N J K M,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A Q,k A B D,k M K O,k B O R,k L J B,k A D O,k D K R,k M J A,k B O Q,k L M G,k A B G,k F M A,k F B J,k F E S,k D G L,k L J R,k B F J,k D G K,k B F I,k F O I,k E K L,k G A A,k K S E,k M K Q,k D S T,k F D B,k F S Q,k I T G,k F O Q,k M A O,k K T L,k F G R,k L F K,k K B R,k E R T,k D O R,k G G I]),
  ([P O Q T,P O R T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k M J E,k M J S,k M K K,k D K R,k D S G,k D K F,k D K O,k D K S,k D J S,k F M J,k D K Q,k F K G,k F M D,k F M M,k M B K,k L E O,k M K R,k A I R,k D T F,k K A D,k K E A,k D S Q,k A J T]), ([N D E L],[k A A A,k A A B,k A A E,k A A J,k A A L,k A A M,k A A R,k D T F,k D S G,k F M K,k A I R,k K F F,k K A D,k A J T,k D S Q]),
  ([P F L O,P D E I,P E J M,P J M O,P A B D,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M K T,k F O L,k B O R,k G I A,k K D T,k D K R,k F L F,k E M S,k K B G,k A I Q,k B O Q,k K D Q,k A J S,k D K S,k F L D,k I T F,k B Q O,k K Q S,k B I E,k K D S,k B D B,k G S T,k G R R,k F I B,k L F R,k L G A,k L G D,k L G E,k L K L,k D G O,k F M R,k D K A,k D G M,k L E O,k F A R,k F J F,k F L R,k K A B,k L G B,k D S K,k I T D,k E S E,k I T I,k K R E,k E A T,k G B E,k A D K,k I G R,k I E S,k J Q Q,k E B O]), ([N E G I,N G I K,N F L Q,P K M R,P J M O,P E J M],[k A A D,k A A G,k A A K,k A A M,k E S E,k K D J,k D K R,k E M S,k D K S,k K K T,k L G L]),
  ([P I K M,P D G I,N E F I,N F L T,P A B D,N D F I,P K M R,P D J K,P F I O,P B D F,N I L T,N F L Q,P K M Q],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k B S I,k K L L,k L E S,k L G B,k K T R,k L J T,k J T S,k I B E,k G B M,k G O D,k D S Q,k L G L,k I G T,k I J J,k J L O,k J Q D,k J Q K,k J Q M,k I B R,k I D S,k F B D,k F J F,k E D K,k B F F,k J T R,k K T D,k D S K,k L D S,k I S M,k E B D,k E T T,k J Q F]), ([P I K O,P D E I,P B D F,N O Q T,N I L T,P A B D,P J M O,P E J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M K T,k A B D,k M L A,k B Q D,k L J B,k F L E,k A D Q,k E M S,k L M O,k D K I,k K D E,k B Q O,k L M G,k K J G,k A I Q,k K J I,k F G R,k A E T,k F O M,k F O Q,k F R A,k K T R,k J G R,k J G S,k J I A,k A T F,k A E A,k L F G,k F G A,k F M M,k L M K,k J G K,k L E O,k A R I,k E B T,k F L M,k F L R,k K I G,k M L B,k F O B,k A J F,k A I K,k K B M,k M L D,k A T G,k B J L,k E J M,k D T B,k K L M,k F D K,k F K A,k F L T,k L M D,k F A R,k K Q E,k K Q Q,k F R D,k G B M,k J L F,k A D M,k I G T,k I I I,k I J G,k J Q B,k J Q K,k I B R,k E F K,k F J F,k E B D,k I F R,k K E J,k J Q F,k D M O,k E T T,k I O O]),
  ([P D E I,N I L T,P A B D,P B D F,P E J M,N O Q T,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M K T,k M L A,k M L E,k B O R,k G I A,k L J B,k F L E,k A D O,k A D Q,k E M S,k K D E,k F L A,k F L B,k K D S,k B O Q,k K D Q,k L M G,k F M S,k A G F,k A I Q,k L F D,k A J R,k F S O,k B Q O,k I S K,k A G E,k A E T,k F O M,k F O Q,k D B L,k A J Q,k B R O,k F R A,k K L F,k K T R,k D F K,k F Q K,k J G S,k K D K,k L M F,k A E F,k A T F,k A J L,k A G M,k E G A,k B D Q,k F O I,k A I O,k E K L,k K B S,k B G J,k B G M,k K Q L,k B E F,k F R D,k G B M,k K T D,k J L F,k J L L,k I G T,k I J K,k F G R,k L F K,k I D T,k F J L,k E A T,k K E K,k J Q D,k D O O,k E S Q,k G G I]), ([N D E I,P J M O,P A B D,P E J M,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A Q,k M K T,k A B D,k A D O,k A D Q,k D S Q,k D K R,k F L F,k A B G,k I J Q,k K A D,k F L D,k J T S,k A I Q,k G A E,k B D F,k A E T,k F O M,k F O Q,k F T T,k F R A,k K T R,k A Q R,k K B O,k K J O,k B F O,k F G D,k J G K,k K F T,k A R I,k A J B,k K Q J,k A J A,k G B M,k I G T]),
  ([P J M O,P E J M,P A B D,P B D F,N O Q T],[k A A I,k M K T,k M L G,k K D T,k M L A,k M L F,k A J S,k K D E,k J T O,k F Q L,k A I Q,k A E F,k F O Q,k I S G,k B E R]), ([P I L T,N F L T,P A B D,P B D F,P M O Q,P E J M],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A R,k M K T,k B E R,k E M S,k D K I,k F M K,k B E S,k F M S,k K S G,k B T Q,k E G E,k L B B,k A E F,k E J J,k F Q L,k K K B,k A J S,k F A B,k K F E,k J B E,k F J J,k D S K,k K B B]),
  ([P L Q R,P J O R,N F Q R,P E J M,P J M Q,P B D F,P A B D],[k A A G,k A A J,k A A Q,k A D Q,k G B M,k G O D,k I G T,k J L R,k J O T,k D T A,k A R M,k K G A,k D T J,k A J A]), ([N G J M,N F L T,P B D F,P A B D,P E J M,N J M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A R,k B L S,k E L I,k F G B,k L F A,k K T R,k F J K,k F J O,k M L K,k F E G,k L F R,k L G A,k F O B,k E J L,k K L J,k B I K,k F O M,k L L R,k I T J,k F J F]),
  ([N D F L,N L Q R,P G I L,N F L O,N F L T,P D E I],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k M K T,k E K M,k B O R,k L F A,k L F R,k E M S,k K T R,k A I Q,k B I K,k B O Q,k L L R,k I T F,k E M I,k F J F,k F A R,k J E S,k K A B,k K R E,k F M B,k D S K,k L G D,k I T D,k E S F]), ([N L Q R,N M Q T,N D F I,P I M Q,P G J M,P J M Q,P B D F,P A B D,N F L O,N F L T,P D E I,P M O R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B M A,k A B D,k A I K,k B O R,k G I A,k F I B,k L F A,k L G E,k E M S,k G T J,k B O Q,k A Q Q,k M L M,k L L D,k E J S,k F R S,k E R B,k F O M,k F S A,k B F Q,k K K S,k K L B,k F O R,k E S L,k A Q J,k E F L,k D S K,k L A I,k G G I,k F M B,k F G K,k L G D,k J B J,k E G B,k K L L,k K Q E,k L M A,k F A R])
]
private def rsT15 : List (List Lit × List Cid) := [
  ([P E G I,N K R S,N F L Q,P D E G,N D F Q,N D F I,N I L T,P G M Q,N F Q R,P K O R,P M O R,P G I L,P A B D,N D L Q,P D E I],[k A A A,k A A B,k A A G,k A A Q,k J J T,k J K A,k A J F,k B O R,k G T O,k L K D,k F Q E,k B O Q,k L D A,k L D B,k G G I,k E B E,k E B I,k F G T,k J Q F,k J Q G,k J Q J,k E T T,k F A E,k A S O,k I S M,k D F S,k F D I,k E L R,k K L L]), ([N E G I,N F L Q,P A B D,P M O Q,N F Q R,N D F Q,P D E G,N I L T,N A L Q,P M O S,N K Q S,N G I M,P E J K],[k A A D,k A A G,k A A L,k A A M,k A A Q,k A A R,k E S L,k E S M,k K A R,k E M S,k L K D,k L G R,k L K B,k F L O,k E S O,k K K R,k F L R,k I J E,k A S B,k E S E,k J Q M,k L F I,k E D J,k E T Q,k I D R,k K L E]),
  ([P J M Q,N F L T,P A B D,P D E I,P E J M,P B D F,N F L O,N J M O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k M K T,k A T S,k A B D,k D D T,k D E B,k M L L,k B O R,k F G B,k F M G,k L F A,k E M S,k K E Q,k D L F,k K T R,k A T R,k M L J,k B M A,k L A L,k L A R,k B O Q,k L B F,k D L E,k L J B,k L J F,k L K D,k B B Q,k B L T,k B Q S,k B A S,k L M G,k B F R,k B A R,k B B S,k F O T,k F O B,k F O I,k E K S,k E K A,k M L O,k E K L,k G B M,k G J D,k G O D,k G S T,k M L K,k K T M,k I G T,k I I F,k K F G,k J L R,k K K S,k B F T,k E I Q,k J Q O,k D S K,k D S S,k K T J,k I I L,k I O R,k J K A,k D O L,k A J A,k A K D,k K F S,k I I D,k A I B,k E D O,k I O J,k M L R,k F M B,k A J F,k G G I,k J J T,k M L Q,k F Q E,k F G R,k L D B,k K T O,k L J T,k L M A,k J K B,k E B I,k E G D,k J O R,k K L L,k F A E,k F A M,k L M F]), ([N I K M,P D E G,P D G I,N I K R,N F Q R,P B D F,P A B D,N D F K,P M O R,N F K R,N K L T,N G I K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A Q,k F G K,k F G M,k L B K,k L F A,k L M G,k K Q T,k L M F,k E O M,k L L D,k F G R,k J A A,k G B M,k F A E,k J O R,k K M A,k E B I,k I J G,k I B R]),
  ([P F I K,P I M Q,N F L T,P K R S,P I K M,N F L Q],[k A A Q,k B D T,k K L L,k K S T,k L M A]), ([N F I L,P F K M,P F J K],[k A A E,k A A L,k A A R,k K K G,k F M K,k F L O,k B T Q,k K G M]),
  ([P D E G,P K O Q,P A B D,P E G I,P B D F,N F L Q,P K R S,N F L T,N I K R,P F J K,N D F K,P M O Q,P D G I,P M O R,N K L T],[k A A E,k A A G,k A A J,k A A K,k A A Q,k A A R,k K L R,k I S S,k A D Q,k K T O,k K T R,k L L M,k D K I,k F M K,k F M B,k J O Q,k M L T,k B I A,k B S S,k A R L,k B S I,k D T E,k E K J,k M M B,k F O B,k E J O,k K L L,k M M A,k F D I,k F I F,k J A I,k J D D,k A E T,k F Q T]), ([N K M Q,N D F I,P J O R,N F L T,P K R S,P F I K,N F L Q],[k A A A,k A A E,k A A G,k A A Q,k A A R,k L L M,k D K I,k F K O,k F L O,k B I A,k M M A,k K G S,k L G G,k E J L]),
  ([P K R S,N F L Q,N J M Q,P B D F,P A B D,N F L T,P M O Q,P G J M,P E G I,P M O R,P D E I,N O Q T,N I L T],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A Q,k A A R,k A B D,k A J F,k B O R,k G I A,k L J B,k A D O,k A D Q,k D G M,k K T O,k L J T,k L L M,k L M D,k F F E,k B O Q,k A B G,k D G O,k L K K,k B I A,k B T R,k F O F,k B G M,k B S S,k B F M,k E K D,k B F I,k F T T,k F O I,k J E G,k M M D,k A R K,k D S K,k D T D,k A Q J,k A I O,k K G K,k K A K,k K B Q,k F O B,k B G E,k B G I,k F J O,k E J O,k M M E,k K L L,k K T K,k E L Q,k L F J,k L L A,k F Q K,k F A I,k E B K,k J O S]), ([N I J O,N B D I,P A B D,P I J R,N F Q R,N F L Q,P B D F,N D F I],[k A A G,k A A Q,k E B K,k E J L,k J Q I,k K Q D,k I G T,k G B M]),
  ([P E G J,N I K M,P M O R,N F L Q,N K Q R,P A B D,P I J R,N F Q R,P B D F,N D F I,P K M Q,P D E I,P M O Q,P G J M,N D F K],[k A A A,k A A B,k A A D,k A A K,k A A M,k E J M,k D F I,k K B A,k B O R,k E M S,k K L M,k A J R,k B O Q,k F L B,k A I O,k A J Q,k I T F,k K A K,k F Q K,k A E T,k K L S,k M M G,k F G K,k K K R,k L F L,k F J O,k K B Q,k K E G,k K Q L,k J L S,k F R D]), ([N I K M,N D F I,P M O R,N I Q R,P A B D,P E G I,P B D F,N D F K,N K L T,P M O Q,N F L Q,P I J R,N F Q R,P K M Q,P D E I,P G J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k E J M,k A J F,k B O R,k L F A,k L M G,k B O Q,k M M I,k D S K,k G G I,k F G K,k F G M,k F G R,k K L S,k L L D,k L M F,k J A A,k G B M,k G O D,k F A E,k I G T,k I J G,k J L G,k J Q G,k I B R,k L D B,k E B I]),
  ([N D F I,P K O R,N F L Q,N K R S,N I L T,N F Q R,P E G I,P M O R,P A B D,P D E I,P K M Q,P B D F,P M O Q,N D F K,P I J R,P G J M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A L,k A A M,k A A Q,k A I K,k A B D,k L J B,k L F B,k E M S,k L K D,k B L B,k E K A,k M M J,k B B A,k K L L,k L F I,k E J O,k J T R,k L G D,k D S K,k G B M,k G O D,k I S M,k I I E,k J L G,k E T Q,k L D A,k K L E,k E F Q]), ([P K M Q,N F L Q,N I L T,P B D F,P A B D,N D F K,N K R S,N F Q R,P E G I,P D E I,P G J M,N J M S,N J M O,P E J M,N D F J],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A B D,k E K F,k I S T,k L L L,k A D O,k D K R,k F M G,k L F B,k E M S,k A B G,k F M E,k A T K,k B F L,k B L B,k D B K,k D D B,k F M S,k J T T,k F T T,k F M B,k D D Q,k F A I,k M M K,k F O B,k B A R,k K G G,k K K G,k L B B,k A Q J,k E J J,k D S K,k K K B,k J A A,k F A B]),
  ([N F I L,P J K M,N D F G,N I Q R,P G J M],[k A A E,k A A G,k A A L,k A A Q,k A A R,k F E G,k F M K,k G T M,k B T Q,k E J I,k K G K,k B A R,k E J B,k L A B]), ([P J K S,P B D L,P D E G,P E G I,N I Q S,P G J K],[k A A A,k A A G,k A A L,k A A Q,k L D R,k L I A,k D L F,k J L G,k D L E,k G E E])
]
private def rsT16 : List (List Lit × List Cid) := [
  ([N G K O,P G K R,P A B D,N F Q R,P B D F,N F L Q,N B D G],[k A A G,k A A M,k A A Q,k E B E,k E O G,k J Q F,k K Q A,k I G T,k G B M]), ([P G J K,P D E G,P E G I,N I Q R,P A B D,N F Q R,P B D F,N F L Q,P M O Q,P J K M,N D F I,N I Q S,N K R S,P G K M,P D G I,N D F J],[k A A E,k A A K,k A A L,k A A R,k E K A,k A K F,k F M K,k B B A,k B G T,k B T Q,k B D A,k K G R,k L A B,k A K J,k F Q E,k I T D,k A F F,k A E T,k F Q T,k M M O,k J D D,k J D F,k E D B,k E T T,k I T T,k M M Q,k K L O,k L A I,k F M B,k L D A,k L D L,k J L G,k F R D]),
  ([P D E G,N D F I,P D G I,N F Q R,P E J M,P A B D,P B D F,N F L Q,P E G I,N I Q R,P M O Q,P J K M,N I Q S,N K R S,P G K M,N D F J,N J R S],[k A A A,k A A G,k A A J,k A A L,k A A Q,k A A R,k B I G,k M M R,k D K I,k F J F,k K R B,k L F R,k L G F,k I S J,k G B M,k A S J,k E T L,k I G T,k A S G,k J Q E,k D S S,k E B A,k I T R,k I B R,k I J I]), ([N F L Q,P E G I,P A B D,P D E I,P B D F,P E J M,N J M Q,N F L T,N O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M K T,k A J F,k M L I,k B O R,k F L E,k A D Q,k E M S,k K T R,k L M O,k D E I,k D K I,k E M K,k F F E,k F J K,k F M I,k F M K,k F M F,k F M G,k L F F,k F M S,k F O F,k B G T,k M L J,k E K E,k L K D,k M M F,k B F I,k F O I,k M M L,k F J R,k F K M,k F L M,k K G Q,k K G S,k M M M,k F G T,k F O B,k B Q K,k A I K,k E K A,k I S I,k L J M,k K T B,k M M S,k D S K,k D S L,k A Q J,k K A G,k K A L,k K G R,k K L O,k A I Q,k F J F,k A E T,k L F R,k L G F,k F R D,k G B M,k J L M,k A D L,k I G T,k K E B,k I F G,k J Q K,k F K A,k E D A,k L F D]),
  ([P F L Q,N F L T,N F L O,P D E I,P B D F,P A B D],[k A A G,k A A L,k A A Q,k B I K,k F O M,k G S T,k F I E,k M L M]), ([N L Q R,N E G I,N F L T,N F L Q,N D F I,N D F K,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M A I,k E I S,k E S A,k L F A,k L G E,k E M S,k D K I,k F M K,k J D S,k L G A,k L L D,k E S L,k K O S,k B G T,k F A F,k F D F,k E K I,k K K S,k E S Q,k K Q B,k J D T,k L I S,k D S S,k K T K,k K B F,k F K M,k F L M,k F M B,k K G Q,k M G M]),
  ([N G I M,P J K M,N D F I,P M O Q,N F L Q,N E G I,P E J M],[k A A J,k E S L,k K A R,k K L O,k D S S,k I T R]), ([P J K M,N E G I,N F L T,P A B D,N A L Q,P F O R,N D M O,N D F I,N B D J,P M O R,N F L Q,P M O Q,P E J M,N I L T,P I J M],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k M O D,k B O T,k E S B,k E M S,k K T R,k D K I,k F M K,k L J M,k B A T,k K K S,k A D L,k B G T,k E D I,k K L G,k L G F,k K G Q,k K G S,k A O Q,k E S F,k D T R,k L G I,k I G T,k F M B,k J E D,k J F E,k B F D,k I F E,k K T D,k E A T,k E S Q,k J Q D]),
  ([N I M Q,P G K L,P A B D,N D F Q,N E G I,P K M Q,N F L Q,P D E I,N D F G,N F L T,P M O Q,N E K M,N D F K],[k A A D,k A A G,k A A Q,k A A R,k B S B,k E J A,k K T R,k F B A,k E S G,k J A B,k B A O,k K L S,k K T K,k K L E,k L I S,k E L K,k E S Q,k F Q G,k J Q D,k E A T]), ([N F L T,P D E I,P A B D,P E J M,P B D F,N O Q T,N F L O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M L I,k F F T,k M O A,k B O R,k A D Q,k E M S,k D L F,k K T R,k D K I,k F M K,k F G B,k F M F,k F M G,k M L L,k M L S,k F M S,k D L E,k B G T,k B T Q,k L F E,k M L J,k E M J,k F F D,k M M T,k B L R,k L J B,k L K D,k B F M,k A J G,k A Q F,k D R D,k B K O,k L M G,k E S O,k B F I,k E Q F,k F O I,k F O B,k E K L,k M O B,k K T M,k G B M,k A D L,k A D M,k I G T,k I J E,k I F G,k I F O,k J O T,k J Q O,k E K S,k A R M,k M O E,k D T J,k A T K,k D B K,k F L M,k A J A,k F M B,k K G B,k D T D,k J K J,k M O F,k B K G,k K K S,k I J D,k M L R,k E D O,k F A A,k I F A,k K L G]),
  ([N E G I,N A L Q,P A B D,N D G K,P K M Q,N F L Q,N D K M,N E G K,P M O Q,N G I K],[k A A D,k A A G,k A A I,k A A L,k A A M,k A A Q,k E S E,k E S K,k E M S,k L F I,k E D J,k E L K,k A F G,k K L E,k F Q E,k I D R,k G A L,k I J E,k L K D,k E L E]), ([N F L Q,N D F L,P A B D,P B D F,P D E I,N O Q T,P E J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k M K T,k E K M,k M L I,k B O R,k E M S,k D K I,k F M K,k A I Q,k G B M,k G T M,k F M F,k B O Q,k F M S,k B G T,k K E T,k B O J,k I T F,k J A G,k F J J,k D S S,k D T A,k B L O,k K A L,k K A O,k K F A,k B K O,k D S K,k F L M,k L L B,k I T E,k J J J,k L M G,k E T S,k F A O,k J J D,k K K R,k M O I,k A J F,k I T D,k L A T,k E B D,k E J F,k E L K,k I B R,k K K A,k L F I,k I J G,k A L M,k E J M]),
  ([N D E G,N E F L,P A B D,N D I J,N L Q R,N K M O,N F L O],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k A A R,k D S K,k D S L,k E M A,k L F R,k D K I,k F M K,k K A B,k K B T,k F I Q,k F J F,k F J O,k L F B,k L G A,k F J R,k L M A,k E B K,k K A M,k I E S,k G B A]), ([P I K R,N I K O,P A B D,P B D G,P F L Q,P G I K],[k A A D,k A A G,k A A L,k A A M,k A A Q,k B E O,k E M S,k G S T,k B B A,k K R E,k E M A,k G R R,k G B E,k A D K,k I G R,k I E S,k J Q Q,k E B Q]),
  ([P D E I,N F L O,P A B D,P B D F,N O Q T,P E J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M K T,k M L I,k M O G,k B O R,k L F A,k E M S,k F M K,k F M G,k F O Q,k B O Q,k A I Q,k I T K,k M O J,k I T F,k B E O,k G S T,k B E Q,k F I B,k L L D,k B A Q,k F A K,k M O K,k I T D,k E S A,k L G A,k F D F,k J E M,k D S S,k K D D,k F M B,k L G D,k E S F,k G Q G,k I T I,k K G Q,k E A T,k B G R,k M O L,k F A R,k L M A,k G R L,k M A M,k E L L]), ([N L Q R,N J M Q,P B D F,P D F L,P A B D,P K M Q,P F K L,P F I J,P M O R],[k A A A,k A A B,k A A D,k A A Q,k F O M,k G R S,k K Q D,k L L D,k F G I,k M G E,k L L A])
]
private def rsT17 : List (List Lit × List Cid) := [
  ([N D E I,P I J M,P B D F,P A B D,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A Q,k A A R,k M K T,k A B D,k B O R,k A D O,k A D Q,k D S Q,k D S R,k I J O,k D K I,k F M K,k B O Q,k A B G,k I J Q,k A R R,k G O L,k G O O,k K A D,k A T E,k E J R,k J T S,k L M G,k A I Q,k G A B,k B D Q,k B D F,k A E T,k F O M,k F O Q,k F O I,k F T T,k K T R,k M L L,k E K L,k A Q J,k A Q R,k K L B,k K G S,k F L M,k M O O,k F R D,k G B M,k J L E,k I G T,k K A K,k J O T,k K T K,k A R M,k L L A,k D T J,k F G I,k A J A,k K F O]), ([P K M Q,N D F L,N L Q R,N E F L,N J M O,P I K M],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A M,k F I B,k L F B,k L G B,k E M S,k D B K,k F I S,k G Q G,k F M B,k K A B,k L G D,k D S K,k E S F,k I T D]),
  ([P J K O,N E G I,P A B D,N L Q R,P B J K,P J K M,N M Q T,P M O Q,P D E I,P D J K,P F L M,P F G L,P M O R,P E J K],[k A A A,k A A D,k A A E,k A A G,k A A L,k A A Q,k F M L,k L G E,k B T Q,k K E D,k L E L,k G A T,k G R K,k K R L,k J A M,k G B E,k G L S,k I E R,k J K D,k J K L,k E A T,k L I S,k I M Q,k E S Q,k I G S,k J S E]), ([N M Q T,N D F M,P A B D,P F L Q,P M O Q,P D E I,P F G L,P M O R,N D F L,N E F L,N K M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k F K Q,k F L Q,k G S T,k L M A,k B R G,k J B J,k F I B,k L F R,k F A R,k E I L,k E M I,k F B M,k F J F,k J A K,k K A B,k D S K,k I T D,k M O S,k F M B,k L G D,k E S F,k I T I,k M O L,k E A T]),
  ([N E G I,N L Q R,P A B D,P J K M,P M O R,N D F R,P M Q T,P D E I,N G L M,N D F L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A J G,k A R S,k E S K,k F L F,k L F R,k L G E,k E M S,k D K I,k D K L,k F K F,k E T A,k E S L,k D I O,k G Q L,k G Q O,k D I M,k F A T,k J A F,k J A M,k G B A,k M A M,k I E R,k L G D,k L I G,k E A T,k F M B,k D G M,k L A J,k E I L,k D I K,k J S G,k G S S,k I M Q,k D A R,k F R E,k E S Q,k J S E]), ([P E J M,N O Q T,P A B D,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k A B D,k M L I,k B O R,k F L E,k A D O,k F L F,k L F A,k E M S,k D K I,k F M K,k F G B,k F M F,k F M G,k B O Q,k A B G,k B T Q,k M O Q,k M O M,k B I E,k F O L,k G A D,k K K J,k K Q O,k G S T,k I T F,k I T K,k B A Q,k F O R,k E M A,k F A S,k F I B,k L F R,k L L D,k F A K,k M O R,k D F O,k F J R,k F L M,k M O T,k B I L,k D I O,k D K J,k D K L,k G R L,k B I M,k D I S,k F Q D,k G I F,k M Q A,k I T D,k D S K,k D S L,k K A B,k K A M,k F J F,k G B A,k D F T,k D G M,k I E S,k G S S,k L I L,k E B K,k B L F,k L F Q,k F J O]),
  ([N L Q R,P M Q T,P D E J,P B D F,P A B D,P J M Q,P J O Q],[k A A A,k A A B,k A A D,k A A K,k A A L,k A B D,k D E K,k B O R,k D A E,k F E G,k D E J,k L F S,k D A D,k L G M,k B D I,k F O B,k D D S,k D F A,k F O E,k E K A,k F G G,k E K G,k B R F,k B G B,k B R E,k B G A,k F S B,k F Q B,k J K I,k F D F,k L G A,k E F T,k G S D,k K S R,k B O S,k F O Q,k L I M,k I T G,k D F Q,k F B J,k G S B]), ([N K Q R,N I K M,N A L Q,P A B D,N J K M,N J K O,P B D F,N F L Q,N D F L,P K Q T,N G I K,N E J K],[k A A A,k A A L,k A B D,k F G R,k F B J,k G B G,k G S B,k J J G,k L J D,k I D J,k E B T,k E K B,k I D F,k K K D,k G A Q,k F R T,k E G A]),
  ([P K M Q,N D J M,P A B D,P B D F,P M O Q,N A L Q,N F L Q,N D F L,N G I K,N E J K,P M Q T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k D F I,k J J K,k D F R,k G T T,k L F D,k E M R,k D F Q,k F B E,k L F I,k M Q E,k D I E,k I A F,k I A R,k L M G,k D I D,k L M R,k L O D,k K S I,k E J M,k F O D]), ([N D F L,P E G I,P A B D,P M Q T,N D L M,N F L Q,P J M Q,P M O Q,N A L Q,P B D F,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k A A R,k M K T,k J J I,k B O R,k I T G,k I A T,k E M M,k A I Q,k B O Q,k A S T,k B G T,k K A A,k M Q F,k D B R,k F A L,k F B F,k F J R,k I J L,k K L I,k B O S,k K A M,k I D J,k L F G,k L J F,k D S L,k E K F,k L S S,k L T A]),
  ([N K M Q,N F J M,P B D F,P A B D,P M O Q,N A L M],[k A A A,k A A L,k A A R,k F K O,k F L O,k B O S,k I F M,k L F G,k I D J,k E K F]), ([P I J M,N F J M,P B D F,P A B D,P M O Q,P J M Q,P M Q T],[k A A L,k G B I,k L F G,k I D J,k E K F]),
  ([P F J K,N I J M,P B D F,P A B D,P J Q T,N F L T,P K R T,P K Q T],[k A A B,k A A D,k A A G,k A A M,k A A Q,k K T G,k K T F,k K T E,k B J A,k L M G,k B I T,k D D K,k F J B,k E O B,k F G G,k K G G,k K S R,k F O B,k E J K]), ([N F L T,P M O Q,P B D F,P A B D,P J M Q,P M Q T,N A L M],[k A A A,k A A B,k A A G,k A A Q,k D E K,k K T I,k D L F,k D E J,k M Q I,k M Q J,k D K K,k D F R,k G T T,k D F Q,k D G B,k M Q K,k E G G,k E K B,k A E L,k I D J,k F Q Q,k G B F,k G B G,k L M G,k E M F]),
  ([P M Q T,N O Q T,P B D F,P A B D],[k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k D J R,k M Q B,k E M S,k F M K,k D J T,k D S T,k F B T,k B T Q,k D E A,k M Q D,k G B M,k G O D,k G S T,k A D L,k A Q A,k M Q L,k F O Q,k J J I,k M Q G,k A R S,k E R T,k E S J,k L F G,k L J F,k E D E,k E T E,k G A L,k G R B,k I D E]), ([N D F L,N J K M,P A B D,P J M Q,P I J M,P M O Q,P B D F,P D E I,P D E J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k B O R,k I T G,k L F A,k L F G,k B O Q,k F B E,k F M G,k L F I,k L L D,k G B M,k G F J,k G S T,k I J M,k I R L,k J J I,k K L J,k I D J,k E D E,k E K F,k A F J,k I D F,k K K E,k F Q K,k A L M,k E J M,k G A O,k I J G,k L M G,k E L S])
]
private def rsT18 : List (List Lit × List Cid) := [
  ([P B D J,N E F I,P M O Q,N A L Q,P I K Q,N J K M,P A B D,N F I J],[k A A B,k A A L,k I D F,k F Q Q,k I J G,k E M E,k E Q A,k L F I]), ([P F J M,N K Q R,P K M Q,N E J M,N J M O,P M O Q,P A B D,N F I J,P B D F,P D E I,N F L Q,N F L T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A R,k A T Q,k E F F,k E I T,k F D T,k A B D,k L F B,k K T R,k F B T,k F D F,k B F L,k K K E,k M Q O,k K T E,k F O B,k A E T,k A I K,k E J L,k L F L,k L G A,k F R D,k G B M,k J L L,k I G T,k M Q Q,k E D E,k J I R,k J Q L,k I I F,k F D B,k L M F,k F A M,k F B G,k K L L,k I K R]),
  ([P D F J,P I J M,P J M Q,P B D F,P A B D],[k A A G,k A A L,k A A Q,k B Q T,k F O E,k I D J,k B Q M,k I J M,k F F B,k G B M]), ([N L Q R,P I J M,P A B D,P B D F,N O Q T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M K T,k A B D,k M Q B,k M Q M,k D A E,k F E G,k L F T,k E M S,k D K I,k A T E,k D S T,k F B T,k D A D,k F O B,k F D B,k B A Q,k D S R,k F A T,k E K A,k D K A,k L M K,k B E T,k D K B,k L F G,k F O R,k L G E,k A T Q,k E J S,k F D F,k F S A,k L G A,k E F T,k K L J,k F O M,k A I Q,k M Q O,k M O T,k G S A]),
  ([P K M Q,P M O Q,N E J M,P A B D,P B D F,N F L Q,P I J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k A A R,k A T E,k D S T,k L F B,k L F G,k F B T,k D S R,k K L J,k M Q S,k M Q O,k E K B,k E K F,k F O Q,k K T E,k M Q R,k L M G]), ([P B D J,P D I L,P A B D,P J M Q,N F L Q,N J M O,N D F I,N F I J,P G K M,N E F I,P I M Q,N A L Q,N B I J],[k A A D,k A A G,k A A J,k A A M,k A A Q,k A B F,k I D F,k A F J,k E M S,k I I K,k I J I,k F Q L,k E J T,k K A I,k L K D,k L K B,k D S L,k E I O,k I S J,k E T E,k K L B,k L B R,k I D E,k I J E]),
  ([P D F L,P J K R,N F L Q,N J M O,N F I J,N E J M,P A B D,P G K M,N E F I,P I M Q,N A L Q,N B I J,P F I L,P B D F],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A Q,k A A R,k D R K,k F B Q,k A L L,k A B D,k F O B,k F O Q,k I G T,k E M S,k F B T,k I B F,k K T R,k A K G,k K K S,k M R B,k J Q K,k E D E,k E D A,k I J A,k J I O,k J Q L,k L F D,k A B R,k I I E,k F D B,k F K A,k K E E,k D O Q,k I S J,k E T E,k K L B,k L A R,k E F L,k K S K,k L B L,k L K B]), ([P M O Q,N A L Q,P A B D,N F L Q,P B D F,N B I J,N E J M,N M Q T,P I J M],[k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k M K T,k I G T,k F D A,k A T E,k M R A,k F M L,k D S T,k L F G,k E M S,k K L J,k M Q S,k D S R,k F B A,k D B R,k F J S,k F L O,k L M A,k B G T,k F B R,k F M S,k E K F,k J K F,k D J Q,k K K E,k F B M,k M Q T,k F O B,k G F J,k A I K,k M R D,k A I Q,k J J I,k K A M,k E D E,k D S L,k I S J,k E T E,k I R J,k K L B,k L A R,k A F E,k E J B,k I D E,k F Q E,k L S S,k I J E,k L K D,k E L E]),
  ([N D F L,N I Q R,P J M R,N A L Q,P A B D,N J K M,N F L Q,N F I J,P B D F,P F J K,N K Q R,P G M O,P D E J],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M K T,k A B D,k I T G,k D K R,k E M S,k A I Q,k F B J,k F L D,k K K D,k B I E,k A L M,k K D B,k E K A,k D S O,k B B A,k I S J,k I I E,k E S R,k K L A,k M I G,k E F M,k I J E,k L B R]), ([P A F G,N D F I,N K Q R,N A L Q,N I Q R,P K M R,P I K Q,P G M O],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k D K R,k A D F,k E M S,k F L D,k A D J,k A K G,k I J E,k A D M,k I J G,k L B T,k I F S,k E J F,k D S O,k I J F,k I S M,k E T S]),
  ([N G I Q,P G J K,P B E J,N A L Q,P I K Q,N K Q R,P A B D,N B F I,N F L Q,N D G J,P J M R,N I Q R,N I Q S],[k A A M,k E L E,k L B R,k E B B,k E O B,k I B R,k K L A,k I J G,k F B J,k I K R]), ([P D E G,N A F G,P A B D,N D F Q,N F L Q,N K Q R,P D E J,N D F I,P K M O,N F L T,N A L Q,P I K Q,N B F I,P J M R,N I Q R,N J R S,N F I J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k E G F,k E F S,k I S J,k D R M,k L E O,k D K R,k D L F,k K T R,k L F T,k E T L,k K K R,k E S R,k F L D,k D L E,k J Q A,k G T M,k J Q E,k B I E,k K T B,k D R L,k E F I,k A D I,k M R I,k B K A,k I J B,k K S K,k E S E,k E S I,k K J Q,k L J T,k I K R,k F B J,k F B M,k K L A,k J Q K,k I D E,k E B T]),
  ([N D F I,N F L T,N E L O,P K M R,N F L Q,P A B D,P B D F,N I L T,N F I J,N A L Q,P I O Q,P I O R,P G M O,N E I K,P D E I,P D E J,P K M O,P I K Q,P J M R,N J R S],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k A B D,k I G T,k A I K,k L E O,k B T S,k I A R,k I A S,k K T R,k L K D,k J K E,k A Q T,k F L O,k A D M,k J Q A,k E K A,k M R G,k A R F,k D R L,k I I F,k E R S,k M R J,k A J E,k D S O,k K B K,k K B R,k K D R,k I J J,k B G L,k I D F,k K T O,k E B T,k J Q K,k M L D,k F B M,k D R O,k I F T,k K L M,k F L T]), ([N I L T,P J M R,P F J K,P B D F,P A B D,P K M R,N F L Q,N F I J,N A L Q,P G M O,P D E I,P D E J,P K M O,N D L Q,P I J M,P I J R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k M K T,k I G T,k L J B,k L E O,k D K R,k L F T,k E M S,k L J M,k L K D,k D K I,k L M G,k F L O,k D K S,k F L D,k G T M,k F M S,k D E G,k L F K,k M R F,k L G K,k J K K,k E O L,k J K G,k J K B,k F O Q,k J K E,k M R A,k F B D,k D E B,k M R K,k F O B,k B A R,k K K D,k L A F,k F J B,k E J D,k K G G]),
  ([P D F I,P F J K,P D E J,P I L T,P A B D,P B D F],[k A A B,k A A G,k A A L,k A A Q,k A E J,k F O B,k F O D,k F Q L,k K K D,k K S I,k I T O,k L M G,k F B J]), ([P J K Q,P I L T,P A B D,N J K M,N D F L,N F L Q,P G J K],[k A A D,k A A L,k A A M,k M I G,k L A Q,k E M S,k G A L])
]
private def rsT19 : List (List Lit × List Cid) := [
  ([P I J M,N O Q T,P B D F,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M K T,k A B D,k M Q B,k M Q M,k M Q T,k B O R,k F L E,k E M S,k L M O,k F M K,k A T E,k D S T,k F B T,k G B M,k G F J,k G O D,k G S T,k B O Q,k B T Q,k D S R,k B Q T,k M Q S,k I R L,k B I E,k K L J,k I A O,k M R E,k E K G,k D E B,k F K G,k F M M,k L M K,k I I G,k L E O,k F B B,k F D B,k E G G,k F L R,k B R A,k L G K,k M R L,k M R M,k E J Q,k B E S,k F R T,k B E R,k A G K,k F O Q,k A I Q,k I T G,k K D B,k D S O,k I S J,k E S R,k M R O,k F B J,k I A R,k L M G,k B S K,k G Q F,k G Q T,k L A D,k E F M]), ([P G J K,P I L T,P B D F,P A B D,N J K Q,P D E J,P F G J],[k A A B,k A A G,k A A Q,k G Q T,k K G G,k L M G,k B E S,k F B J,k B E R,k I T G,k F O Q]),
  ([P I L T,N J K Q,P A B D,P B D F,N I J M,P D E J],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k B Q B,k B J A,k B I T,k E O B,k M R R,k F J B,k L M G,k G B F,k G R T,k I D J,k E J K,k E K B,k M R M]), ([N J R S,N D F Q,P G M O,N I K O,P A B D,N I J M,P G J K,P D E K,N F Q R,N G J R],[k A A A,k A A B,k A A D,k A A J,k E T L,k B O R,k F G I,k G G O,k B O Q,k J Q I,k D S O,k E B J,k K D R,k F Q K,k A J Q]),
  ([N D F Q,N K Q R,P B D F,P A B D,P D F L,N J K Q,N I J M,P D E K,P I M R,P D E Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A M J,k F O L,k F O O,k F O Q,k F B J,k F J B,k A J A,k B O S,k B O R,k B J A,k E K T,k E R T,k F G B,k F G D,k D K R,k K T R,k B O Q,k B I T,k L K E,k D K S,k K F R,k K F T,k E O B,k F K K,k D S R,k D S T,k K G G,k K J J,k G I A,k F S Q,k F O B,k F L T,k E J K,k E J M,k G A M,k K L M,k I B R,k E B B,k J Q E,k M R T,k D E Q,k L K Q,k K S D,k K S S,k K D O,k F G R,k D O R,k G G I]), ([N J K Q,N I J M,P A B D,P B D F,P D E K,P D E J],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k M R S,k B J A,k F G D,k L J B,k B I T,k L M G,k E O B,k D D L,k E M F,k F B J,k F J B,k D D A,k D D K,k F Q Q,k I T G,k K G G,k K G I,k L M F,k E D G,k F O M,k F O B,k F O I,k F I I,k A K A,k E J K,k E K L,k M S A,k F Q B,k I G T,k G B M,k K Q D,k F G I,k L K Q,k B G O,k B G Q]),
  ([P G J K,N G J M,P D G I,P A B D,P B D F,P J K Q],[k A A B,k A A L,k A A M,k L A Q,k E O B,k F Q E,k K L A,k E B B,k F O M,k I T J]), ([P F L Q,N E I K,N G J K,P E G I,N D F L,P A B D,P B D I,P J M O,N J L Q],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A Q,k D L F,k G S T,k D L E,k E M A,k F I B,k L F R,k L K F,k I E S,k I T D,k F J F,k F K K,k G B D,k D S O,k D G M,k K D R,k L I D]),
  ([N D F L,P J K Q,P A B D,P B D F,N I J M,P D E J],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A Q,k B Q B,k B Q J,k I T G,k I T K,k B J A,k E K T,k E R T,k F G B,k B Q M,k A S T,k E B J,k B I T,k M S D,k M S E,k E K M,k K L I,k G B M,k E J K,k I J L,k A L M,k I D J,k K K D,k E K B]), ([N O Q T,P B D F,P A B D],[k A A A,k A A G,k A A J,k A A L,k A A Q,k M Q B,k M R Q,k D S T,k B Q B,k A T J,k D T B,k M S B,k M S F,k F O M,k K L I,k E J K,k F O B,k F E G,k K K D,k G B M,k E K B,k I J L,k I D J]),
  ([P O Q T],[k A A G,k A A K,k A A Q,k D K R,k D L F,k D L A,k D K T,k M K S]), ([P M O Q,N E F M,P K M R,P B D I,P A B D,P D F L,N F I L],[k A A A,k A A B,k A A G,k A A L,k A A Q,k M S I,k F E G,k K K K,k M S G,k G B M,k E A R,k L S M,k I I A,k F Q L,k L J B,k L K D,k L M F,k J R G,k E R Q]),
  ([N F I L,P K M R,P A B D,P D F L,N I J M,P J K Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k M S I,k B O S,k B J A,k F E G,k D S G,k D L F,k L M O,k M S G,k B J L,k G B M,k G O D,k G T M,k D L E,k E O F,k J O G,k E O L,k I A G,k K K A,k E B J,k J A Q,k B A R,k L E A,k I I A,k M S J,k E O Q,k F K G,k K I E,k D T M,k J J Q,k F Q L,k L E D,k L K D,k E O R,k J R B]), ([P F G M,N F K R,N D L O,N I L T,P I O R,N F J K,P G M O,N F I K],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A Q,k M S I,k K I L,k D S G,k L M O,k L F D,k F F M,k L M D,k J G J,k E R J]),
  ([P L Q R,N D L O,P F G K,N I L T,P I O R,N F I K,N J K M,P F M R,P D F K,P D F J,P J K Q,P A B D,P B D I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k M S I,k B Q J,k L J D,k D S G,k G B M,k G O D,k L K D,k M S G,k I A O,k I I A,k J M L,k J R F,k J R G,k E Q M,k E A R,k J K O,k K O B,k F K K,k M S L,k D T M,k J K R,k J R B,k L E E,k E O R]), ([P B D I,N I L T,P A B D,N G J K,P D F K,P D F J,P J K Q,P E F I,N M R S,N I J M,P D I L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k A F M,k B I Q,k B O S,k B Q B,k B Q J,k F Q J,k L J D,k B J A,k F G B,k L E R,k L F A,k D S G,k M S G,k F G J,k B Q M,k B J L,k F R A,k J A Q,k F Q K,k G F K,k E O F,k J G G,k E R Q,k F E O,k M S M,k L F R,k L K F,k F J F,k F K K,k L J T,k L L R,k B S O,k F R E,k K I A,k D T M,k J M E,k J Q R,k L E E,k E O R])
]
private def rsT20 : List (List Lit × List Cid) := [
  ([N I J M,N G J K,P A B D,P J K Q,P D F L,N G I K,N F I J],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k B D L,k E O S,k F D T,k B O S,k B Q J,k F G J,k L F A,k D S G,k M S G,k B D K,k B D S,k F G M,k B Q M,k G F K,k E A E,k E A I,k M S K,k A L L,k G F M,k L J B,k L M F,k M S O,k E B J,k E B O,k J O G,k G O D,k L F R,k L K F,k F J F,k F K K,k D G M,k G M O,k L L R,k D G O,k F R E,k B S S,k I L I,k K I A,k E D S]), ([N L Q R,P G M R,N F L Q,P F G J,P I J M],[k A A L,k K O T,k L F T,k B M B]),
  ([N F G M,N B D I,P F G J,P J K Q,N F L Q,P I J M,N B D F],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A Q,k B B J,k D T M,k B Q J,k E D S,k E O M,k E O O,k E A E,k I A O,k M S R,k G O D,k J M D,k J M L,k J O G,k L D D,k I J T,k F M R,k E Q M,k L E O]), ([P D F J,N J K M,N B D I,P F G M,P G M O,N D L Q,P J K Q,P J M Q],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k M S I,k J M L,k J M M,k J O G,k L E R,k D S G,k L M O,k E Q M,k K I L,k B F K,k A Q B,k I J T,k L F D,k E E F,k F F M,k J G J]),
  ([P E F I,P J M R,P F J M,P F I L,N D L Q],[k A A G,k A A J,k A A M,k A A Q,k D S G,k G F M,k J L B,k L K D,k K M M]), ([P G M O,N A L Q,N D L Q,P J K Q,N B D F,N B D I,P I J M,N G J K,N F L Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A Q,k A A R,k M S I,k J O G,k K L I,k L E R,k E M T,k D K I,k L M O,k D T R,k A Q B,k I K B,k M S S,k A E B,k K I E,k K L G,k E B A,k F M D,k F M M,k L M K,k J I J,k L E O,k F J J,k F J L,k E S R,k M S T,k L G K,k I K A,k E A E,k J M K,k M T A,k K B K,k K B M,k D M R,k D S T,k J L Q,k E F E,k I B T,k F S S,k I I O,k L K D,k E Q K]),
  ([N I L T,N E F I,N B D I,N D I J,N J M O,N D L Q,N F L Q,N G J K,P M O Q,N D F J,P J K M,P D F I,N A L Q,P I K R],[k A A A,k A A D,k A A E,k A A G,k A A L,k A A M,k A A Q,k A A R,k A E J,k A L F,k L F B,k E M S,k E M T,k L J T,k L K D,k D K I,k F M K,k D Q R,k F J S,k A K E,k A K K,k F J F,k E Q K,k A Q A,k A F B,k L G F,k I I O,k E B A,k J M J,k A B M,k E Q I,k K A I,k K A J,k J O L,k D O Q,k D O S,k L S K,k J L R,k J O D,k E F F,k E T E,k I B T,k I J S,k D M Q]), ([P J M Q,N A D F,N D F J,N J M O,N D L Q,N B D I,N D I J,N E F I,P J K M,P D F I,P F G J,N F L Q,P I J Q],[k A A A,k A A J,k A A L,k A A R,k A E J,k K L B,k B Q S,k D S I,k L F B,k E T E,k J M J,k A B O,k F J S,k I J S,k K A J,k K A I,k D O S,k D M Q,k J L R,k I B T,k E F F]),
  ([P E G J,N E F I,P D F I,N D L Q,P I J O,N F I O,P G J M],[k A A G,k A A K,k A A R,k K B I,k K A G,k D K I,k F J O,k J M J,k L G G]), ([N E F I,N D F J,N D L Q,P D F I,N G J K,N B D I,P M O Q,N J M O,N D I J,N F L Q,P I J Q,P F I L,N A L Q,N F I K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A R,k M S I,k E B K,k D Q S,k E Q A,k E Q E,k E M S,k E M T,k D K I,k F M K,k L F I,k A K E,k A K K,k A Q A,k F I Q,k A F B,k M T D,k E B A,k B T T,k F S S,k D B B,k A B M,k M T E,k J M K,k F J J,k M T F,k A J J,k D O O,k E T A,k J D I,k L G F,k L S K,k J M J,k J O L,k E Q I]),
  ([N D F J,N D L Q,N G J K,N B D I,P M O Q,N J M O,N F L Q,N A L Q,P J K Q,N B D F],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k E A D,k E A F,k B Q J,k J O G,k K L I,k D S G,k E M T,k K K D,k B Q I,k E B M,k D T R,k J M I,k M T G,k G F M,k J L B,k L J M,k L K D,k K M G,k K M L,k K M O,k B M K,k D D O,k F J F,k F J O,k B L M,k D G M,k B L D,k B O E]), ([P G J M,P B G J,N F J K,P M O Q,N D L Q,N B D F,N B D I,N F I M,P F G M,P F G J],[k A A A,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k I M G,k B B K,k D S G,k I B F,k F M K,k J O L,k A Q A,k J D A,k J D K,k E Q O,k D T L,k L F D,k K I J,k F K A]),
  ([N I L T,N F I Q,N B D I,P M O Q,P I K Q,N A L Q,N G J K,N J M O,N D I J,N F M O,P D F J,N D L Q,N F J K,N B D F,N F I M,P F G M],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k A F K,k E B M,k D S G,k E M T,k I A R,k I B F,k L K D,k D K I,k F E K,k E D E,k L J M,k A I L,k F E S,k K M G,k E I D,k M T J,k F J J,k I J A,k J L R,k J M M,k D R K,k E F F,k E R A,k I J T,k D M M,k E D R,k E D T,k A B K,k I D B,k K I M,k K M K,k I I J,k I I S,k I I T,k F K A,k E I G,k E B O,k L F D,k A I A,k L F I,k D Q J,k I M I,k E I I,k F J R,k J O M]), ([N F I L,P M O Q,N G J K,P I K Q,N A L Q,N D I J,N F M O,N B D I,N J M O,P D F J,N D L Q],[k A A A,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k D S G,k E M T,k I A R,k D K I,k F M K,k A I L,k F J B,k B T Q,k K G K,k F J J,k J L R,k J M M,k D R K,k E F F,k E R A,k I J T,k D M M,k E D R,k A B K,k I D B,k K G L,k I I J,k I I S,k F J R,k E B O,k L F B,k L F I,k E I I]),
  ([P J M Q,P M O Q,N B D I,P I K Q,N A L Q,N G J K,N J M O,N D I J,N F M O,P D F J,N D L Q,N F J K,N B D F,P F G M,P D F I,P I J Q],[k A A J,k A A M,k A L D,k J M M,k M T L,k D S G,k B D J,k E R A,k A Q S,k G F M,k J L B,k M T K]), ([P L Q R,N B D I,N G J K,N B D F,P J K Q,N F L Q,P I J M],[k A A A,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k M S I,k B Q J,k K L I,k D S G,k E M T,k G B M,k G F J,k G O D,k D K I,k F M K,k L M O,k B Q I,k D T R,k M S S,k I R K,k J O G,k M T B,k A D L,k A Q A,k A F J,k F K G,k L F G,k E D E,k M T I,k A I L,k A L S,k J M L,k J L Q,k J M R,k M T M,k F B S,k F F D,k F J J,k I F J,k I F K,k J D A,k J D K,k E E B,k E Q O,k E Q R,k D Q B,k L F D,k L G F,k F K A,k J M J,k K I J,k J O L,k I M E,k L S K,k K D F,k D O Q])
]
private def rsT21 : List (List Lit × List Cid) := [
  ([N B D I,N G J K,P A B D,P J K Q,P I J M,N F L Q],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k K L I,k L F A,k D S G,k E M T,k F M K,k M R Q,k D T R,k M T O,k A I J,k F A S,k F E G,k L F R,k L F T,k G I A,k F J F,k L L R,k L M D,k D D F,k K L D,k F J O,k D E D,k L G A,k L L D,k E B K,k E E S,k E O T,k F I Q,k J O G,k G M G,k J D R,k F R E,k L M A,k I L I,k F T K,k D M M,k I E K]), ([P D L Q,N G J K,P A B D,P B D I],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A O J,k L F A,k G O D,k A O K,k L F R,k A F M,k F J F,k F R E,k L L R]),
  ([N L Q R,N I L T,P I J M,N D L M,N G J K,N F J K,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k L F A,k L F R,k D S G,k D K I,k L L D,k E Q R,k F F A,k F E Q,k J D A,k L F B,k F F D,k L M A,k L J F]), ([N J K M,N F M R,N D I K,N K L T,P M O Q,N G J K],[k A A J,k A A L,k A A M,k A A Q,k F I Q,k F I S,k D S G,k L F I,k L M F,k J A S,k E R Q]),
  ([P J M Q,N J M O,N B D F,N D I Q,N J Q R,N I L T,P F G J,N J Q S,N E I K,N D L Q,N K M Q,P I J M,P D F J],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k L J F,k J L A,k A T A,k D S G,k L K D,k F F L,k F M K,k L M A,k E R A,k A Q A,k F A R,k A Q Q,k J K O,k J D B,k B Q K,k J K M,k K R O,k E R J,k L J M,k J R F,k B M J,k E A J,k E O R,k K M Q,k J R B,k F K E,k D T L,k K I M]), ([P M O Q,N F J K,N E I K,P I J M,P D F J,N G J K,P D F I,P A B D,P B D I,P I J Q,P D F L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k M T R,k F A J,k L F G,k D S G,k E M T,k D L F,k I A O,k D K I,k F M K,k M R Q,k F Q K,k F M G,k D L E,k A Q A,k L S M,k F Q L,k L J B,k L J L,k L K D,k M T S,k G B M,k A D L,k I I A,k I F F,k J R D,k J R E,k B F G,k E A S,k A L O,k K M R,k E A R,k J R G,k M T T,k L F B,k O A A,k F F D,k J B L,k E Q R,k E R D,k B Q L,k L J M]),
  ([P D F J,N G J K,P J K Q,N F L Q,P A B D,P D F L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k B I Q,k B Q J,k K L I,k L E R,k D S G,k E M T,k L M O,k M S G,k B Q I,k I A O,k A L G,k M S Q,k A I L,k A K I,k A I J,k M T Q,k G I A,k M T R,k A Q B,k J L L,k J M I,k J M L,k O A B,k F G A,k F K G,k F M D,k F M M,k L M K,k J G K,k J I A,k J I F,k J I J,k L E O,k E R Q,k F D B,k B F K,k B K T,k E Q M,k L F T,k L G K,k E A I,k E O F,k A Q Q,k J L D,k F Q O,k K M T,k E M D,k B M F,k M S M,k E O Q,k F Q L,k G F M,k J J Q,k K I E,k D T M]), ([N D I Q,N G J K,P F J K,P F J O,N I L T,N B D F,P F J R,P D F I],[k A A G,k A A K,k A A M,k A A Q,k E M T,k L K D,k B B R,k J R D,k J R B,k B D O,k B F G,k A E E,k L J M,k E A S,k E B A,k A L O,k J R J,k K M L,k K M O,k B M K,k D D O,k F J F,k F J O,k B L M,k D G M,k B L D,k B O E]),
  ([N G J K,N F L Q,P A B D,P D F L,P J K Q],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A Q,k M S I,k O A D,k B I Q,k K L I,k E M T,k D L F,k M S G,k M S Q,k A K K,k D L E,k D T R,k E A D,k E A F,k E A G,k M T Q,k A E E,k D T L,k K K D,k M T R,k A L L,k F Q L,k O A E,k A F O,k I I A,k F R J,k G B M,k A Q E,k K Q A,k K Q I,k K Q K,k E B F,k F J F,k F J O,k D G M,k B L D,k J T L]), ([N D L Q,P D I Q,P A B D,P D F G,N I L T,N J K R,P F J K,P D F I,P G K Q],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A A R,k M S I,k J M E,k E M S,k G M S,k F M K,k F L E,k L M O,k B B G,k E O F,k E O G,k E O J,k J M B,k A Q A,k A Q B,k B K K,k L B T,k L D A,k J D J,k J I B,k B J R,k F M B,k F I M,k L J T,k L A I,k E I L,k E M I,k F B M,k D A I,k K B F,k L K B,k J M G,k F L R,k L E I,k J I M,k E O R,k F M M,k J S B,k J O L,k G B M,k I M J,k I I A]),
  ([P G K O,N M R S,N L Q R,P F J K,N F I M,N G L Q,P D F G,N D L O],[k A A A,k A A K,k A A L,k A A M,k L D L,k J I D,k L F R,k D G O,k F M B,k E O F,k D G M,k K I K,k L D K,k E M I,k L G E,k F L R,k F M R,k J I M]), ([P B D I,N G L Q,P D F G,P F J K,N G I K,N J M R,P D F I,P A B D,P D L Q,P D I Q,P D I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k A E I,k I G A,k A F M,k F G J,k F L F,k L F A,k E M S,k G O D,k D K I,k F M K,k F S K,k F R E,k F Q K,k F R B,k F Q T,k L E F,k J D J,k E O R,k F I F,k J R K,k J R R,k F Q M,k L M I,k J R A,k I S E,k O A I,k E O G,k F K E,k J B R,k L G D,k F J T,k J F K,k L G B,k F M G,k E L Q,k L L D]),
  ([P I K R,N K M R,P D I K,P D F G,P F G K,P A B D,P D L Q,P B E F,P F I L,N I K O,N F L Q],[k A A E,k A A G,k A A M,k A A Q,k A A R,k A I G,k G M O,k G O D,k F M K,k K Q A,k K Q E,k B O I,k E T T,k E Q B,k B O G,k I L I,k E O R,k F Q T,k F R E,k J D F,k J R R,k F J T,k L M I]), ([N G K O,P D L Q,P D F I,N E G J,P G I L,P A B D,P B E F,N G I K,P D F G,N F L Q,P G J M,N B D I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k F K E,k L F A,k E O G,k G O D,k F M K,k E R L,k F E G,k L G D,k E B Q,k E S F,k L A D,k F M G,k L L D,k F G K,k L G B,k O A K,k F G T,k L L R,k F R E,k I L I,k I L L,k E Q B,k D M O,k G K O,k J D M,k I E J,k L M A,k F T K]),
  ([P D L M,P F G K,N F L O,N K M R,P L M O,P A D L],[k A A Q,k M S I,k F T J,k F M Q,k L M K,k K J L,k F J T]), ([P F G K,P L M O,P D F G,P B E F,N L Q R,N E G J,N F I K,P G K L,P F I L,N K R S,P A B D,N F L Q,P G K O],[k A A I,k A A K,k A A L,k A A Q,k B I J,k E R L,k K Q A,k J I D,k F L F,k E I F,k E T T,k A Q D,k B I F,k F R B,k I L I,k I L O,k E Q A,k D M O,k L G B,k I E J,k F T M,k O A M,k E D M,k I M O,k D I Q,k F J T])
]
private def rsT22 : List (List Lit × List Cid) := [
  ([N M O R,N K M R],[k A A A,k A A I,k A A K,k D K B,k F M R,k D K A,k L E O,k F L R]), ([P D I Q,N E G J,P B E F,P D F G,P G J K,P G K L,P A B D,N F L Q,N G I K,P D F I,P G I L,P G J M,P F J K,N J K R,P G K Q],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k F L F,k A O K,k E M S,k D K I,k F M K,k A K E,k B A S,k G J K,k B G T,k A M R,k B A R,k O A G,k G M E,k G O D,k E O Q,k E R L,k K O S,k B D A,k L D J,k O A J,k O A L,k L D L,k D G O,k F M B,k D G M,k K J B,k F B M,k F G T,k D I K,k K B F,k K Q E,k K Q B,k O A O,k B O O,k E O F,k B O M,k L D K,k B K L,k O A Q,k D J M,k L G E,k L A I,k B K I,k J D J,k F Q S,k F T J,k G O B,k I E J,k D A R,k D M O,k E S Q,k I L L]),
  ([N F L Q,P J K Q,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k M S I,k O A F,k B Q J,k K L I,k L F A,k E M S,k M S G,k B L I,k K L A,k L A Q,k B Q I,k L B E,k D T R,k B L G,k A Q K,k D T K,k E D Q,k E O B,k K K R,k A K E,k A Q J,k G J K,k L K D,k M I Q,k E Q R,k O A R,k J K Q,k J K R,k J R B,k J R I,k E O G,k E O J,k E O R,k L D A,k B J R,k L E I,k F M B,k L J T,k J K T,k F B M,k K B F]), ([N G I M,N I M O,P G K O,N L Q R,P G J K],[k A A K,k A A L,k B K F,k L A I,k B J O,k F M B,k L G D]),
  ([P M O R,N F I K,P D F L,N F G J,P J K Q,P B E F,P A B D,P D F G,P G K O,P G J K],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k O A S,k B Q J,k L A Q,k E M S,k D L F,k D K I,k F M K,k B E O,k G L O,k B A S,k D L E,k D J M,k B E Q,k L F R,k L G E,k G K F,k G L Q,k O A T,k G J M,k J D J,k B Q S,k F Q T,k D B Q,k I L I,k I L S,k E Q B,k E Q E,k D O E,k L G D,k L I E,k F M B,k E I L,k L A J,k G L I,k J T K,k I M R,k F T O,k I G I]), ([N F G K,P J K Q,P D F L,P A B D],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k M S I,k O A S,k E D R,k E M S,k E O F,k E O G,k E O J,k M S G,k G L O,k B A L,k D T L,k L F R,k B L K,k B L L,k B B I,k O B A,k F L L,k O A Q,k G J L,k L G B,k B J L]),
  ([P D F G,N I K M,N F Q R,P E I L,P D L Q,P F I L,P G I L,P A B D,P G J K,P F G K,P G K O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k M S I,k G K B,k J I D,k G J O,k F L F,k A I G,k E M S,k F L A,k L M D,k E D Q,k F R B,k G G O,k A K G,k G J G,k I L I,k E S E,k F G T,k E Q A,k I L L,k J T B,k D M O,k F T O,k A D E,k I G G,k I E K,k K F Q,k E E T]), ([P I K R,N I K M,N F Q R,P E I L,N A D L,P B E F,N A D Q,N E G J,N B D L,P G I L],[k A A D,k A A M,k E M S,k K R E,k E S E,k I L L,k D M O,k I E K,k I G G,k E E T,k K F Q]),
  ([N I K M,P G J K,P E I L,P G I L,P F O Q,P D L Q,P A B D,N F Q R,P B J K,P A J K,P D F L,P F I L,P F G K,P G K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k M S I,k K R I,k O B D,k B O R,k F L F,k D S G,k F L E,k M S G,k D G O,k F M B,k B O Q,k D T K,k D G M,k I O G,k K J J,k A M F,k F T B,k G G D,k J T F,k F R A,k A B O,k I L G,k K A B,k K A D,k F T O,k D O O,k A D E,k O B E,k F A R,k F G T,k I L Q,k G G I,k D M S,k E E G,k I B G]), ([P G K O,P J K Q,P D F L,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O A S,k O B B,k L E R,k E M S,k F M K,k M S G,k A M J,k G L O,k K I D,k B I D,k B T Q,k A M I,k G L S,k F A S,k F I B,k L F R,k K R I,k D G O,k F M B,k D G M,k L E L,k D S E,k E I L,k F B M,k F J F,k O B F,k B O S,k L G B,k L F T,k O A Q,k D E E,k G L J,k L G E,k D B K,k L A I,k K A O,k K G R,k D Q M,k D T K,k I G L,k J D J,k F T O,k J T K]),
  ([N D Q R,N K M R,P F G K,P D F G,P A B D,P F L Q,P B E F,N K R S,N I K O,P I K R],[k A A D,k A A E,k A A G,k A A L,k A A M,k A A Q,k A A R,k J T A,k B E O,k A I G,k E M S,k G S T,k F M K,k B O I,k E T T,k B E Q,k A K G,k F A S,k B O G,k J T B,k E O R,k E Q B,k A R D,k I L I,k G E O,k F Q T,k J D F,k J R R,k F J T,k L M I]), ([P D F G,P B E F,P I K R,N F Q R,N I K O,P A B D,P D L Q,P F G K,P F L Q,N K R S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k L F A,k A I G,k E M S,k G O D,k G J I,k F A S,k F I B,k L F R,k E S F,k F J F,k G G O,k G J O,k E O B,k L A D,k F M G,k L L D,k F G K,k L G B,k O B I,k F R I,k F T O,k A F R,k A D E,k I L L,k D M O,k I E K,k I G G,k E F A,k K F Q]),
  ([P D Q R,P B E F,P I K R,N F Q R,N I K O,P G J K,P F L Q,P A B D,P D L Q],[k A A B,k A A D,k A A G,k A A L,k A A M,k A A Q,k F R I,k E M S,k F T O,k G O D,k A F R,k I Q A,k K R E,k A D E,k F A S,k F I B,k K A B,k E S F,k I L L,k D M O,k I E K,k I G G,k E F A,k K F Q]), ([P E G J,N E F K,N G I K,N I K O,N B G J,P F G J,P G J K,P F I K,P I K R,N D Q R,P F L Q,P B E F,N E F J,P G J R],[k A A B,k A A E,k A A J,k A A K,k A A Q,k A A R,k M S I,k B E I,k B S Q,k J T B,k J S R,k G A J,k K A B,k D S J,k F M K,k B F E,k D L I,k F R M,k G E O,k J S O,k G E M,k J S Q,k M S G,k A B J,k K G R,k K O O,k A E K,k D O I,k L M I,k E B Q,k K A K,k K E K,k F L R,k F M G,k J T J,k K R D,k F G K]),
  ([N B D L,P F G J,P I K R,P D F L,P F L Q,N I K O,N D Q R,P B E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k A M J,k B S Q,k J T G,k B Q K,k B O R,k B A K,k F L F,k J J R,k L F A,k D L F,k F M K,k G L S,k F E G,k F I B,k L F R,k J T F,k A F M,k F F J,k D L E,k K R E,k K R F,k B D I,k I L I,k E B Q,k I L K,k G L Q,k E S F,k B J O,k I L J,k E Q B,k G M O,k L I B,k I L L,k J T B,k F J F,k E E O,k I M A,k E I D,k O B L,k A R O,k D M O,k E E J,k D S Q,k F R M,k K J K,k J S S,k F M G,k E F A,k L L D,k I B L,k F A K,k F T A,k F T D,k J T J,k E R K,k K A M,k L M I,k F J T]), ([P A B E,N G R S,N G I K,N L Q T,P F G J,P G J K,N D L M,N I K O,P B F L,N L Q R,N E G J,P B E F],[k A A B,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k B J Q,k E S F,k A B I,k G Q S,k K G G,k D S K,k F L F,k F I B,k E M M,k B J O,k L L R,k F R K,k F S F,k F R Q,k F S D,k F G T,k E Q B,k E E J,k E E O,k K O R,k K J K,k J D F,k L M I,k F M G,k F J T,k L L D,k L G B,k F G K])
]
private def rsT23 : List (List Lit × List Cid) := [
  ([N E G J,P F G O,N D Q R,N I K O,P F G J,P I K R,N B D F,N G I K,N L Q T,P G J K,N D L M,P B F L,N L Q R,P B E F,N D Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k E G O,k E S F,k F G O,k B Q K,k G J O,k G Q S,k D S K,k F I B,k L I R,k L I O,k D L R,k L L Q,k J T M,k I L D,k E T M,k B K M,k K O T,k O B O,k A M J,k O B M,k D M O,k A M I,k I J R,k I G B,k J T B,k F S K,k E Q B,k K G T,k I R S,k A S M,k K R M,k F A G]), ([N F I K,N L Q T,P F J R,N D L M,N L Q R,N B D F,N G I K,N D Q R,N I K O,P F G J,P F G M,P G J K,P E G J],[k A A B,k A A J,k A A K,k A A L,k A A M,k A A Q,k B E A,k E Q B,k K G T,k K I A,k G O F,k D S G,k F J O,k F K K,k J B T,k L G A,k L L D,k K G O,k B D M,k F E B,k E A F,k L G B,k J R T,k F L R,k L M I]),
  ([P B E F,P I K R,P K O R,P F L Q,P A B D,P D F L,P F G K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k B S R,k A M J,k F O M,k B Q K,k G L O,k L F A,k E M S,k D L F,k F M K,k A M I,k G L S,k L F R,k L G D,k D L E,k K R E,k K R F,k G L Q,k F G O,k L I B,k L I E,k F F A,k F J F,k O B J,k G E L,k O B K,k D T K,k D T M,k D T O,k E R D,k O B M,k A E R,k A F R,k F Q T,k F R E,k I G B,k F R J,k L L Q,k F S K,k O B Q,k F I O,k G A J,k G G O,k K A B,k O B R,k D S O,k F R M,k G E M,k I S A,k B E I,k I S D,k J T B,k A B J,k K G R,k K O R,k B E G,k B F E,k A E G,k E A A,k L M I,k I R T,k I S B,k E B Q,k K S A,k F L R,k F R F,k J T J,k F G K,k L L D,k F K K,k F M G,k K B R,k K E K,k J S K,k D O I,k I K J]), ([P F I K,N D Q R,N I K O,N G I K,N A D E,P G J K,N B E F,P I K R,N L Q R,N L Q T],[k A A A,k A A B,k A A E,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k E G O,k E L B,k B E I,k B S Q,k J T B,k B Q K,k L A A,k A D O,k F I B,k D O M,k E D Q,k F M K,k B E G,k B F E,k A E K,k D T R,k I L F,k G F K,k J S M,k J S Q,k E B Q,k G G B,k J S O,k A G B,k E E F,k I K Q,k K G R,k K O Q,k E F A,k L M I,k J S S,k F L R,k A J D,k I B K,k J T J,k D O O,k D O I,k F G K,k K E K,k K R D,k F M G]),
  ([N D Q R,P E G J,N I K O,P G J K,P F J O,N G I K,N A D E,N B E F,P I K R,N L Q R,N L Q T],[k A A K,k A A L,k A A M,k O B T,k E D Q,k B E A,k K G T,k B D M,k F J O,k L G A]), ([P D Q R,N G I K,N L Q R,N L Q T,N I K O,P F G J,N F L M,N J R S,P J K Q,P G J K,P D L Q],[k A A B,k A A G,k A A K,k A A L,k A A Q,k B J Q,k E G O,k K G R,k G Q S,k F I B,k F T O,k G E G,k B J O,k D B T,k A D E,k I G O,k I Q B,k I E L,k D S A,k D O I,k D O J,k K O O,k L A D,k I Q D,k L M I,k F M G,k F J T,k L L D,k L G B,k F G K]),
  ([P I K R,P J K Q,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k O A S,k O B B,k O B G,k B Q K,k D S G,k E M S,k D L F,k F M K,k A M J,k G L O,k F K E,k D L E,k A M I,k G L S,k F I B,k L F R,k L G D,k O B S,k G L Q,k K R E,k A F T,k E D Q,k L I B,k L I E,k E G O,k F F A,k F J F,k I L F,k G F S,k F S L,k G G B,k G G G,k E E E,k O D B,k O B T,k O D A,k K G T,k E E K]), ([P K M R,P B E G,N B D F,N K M O,N D Q R,P F K M,P F G K,N F Q R],[k J T D,k K R G,k I K F,k E T Q]),
  ([N F L M,N K M R,N L Q T,P F G J,P G J R,P G I K],[k A A D,k A A Q,k K O O,k B A K,k L M I,k K G Q,k F K R]), ([N E G J,P E I K,P A B D,P D F L,N L Q T,P G I K,N D Q R,P F G K,N F Q R,N L Q R,N J R S],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k E T L,k B O R,k A R R,k D S K,k F L F,k L F A,k D S G,k E M S,k F M K,k M S G,k B O Q,k J T F,k L L R,k G G I,k G J F,k E E G,k E R T,k E S D,k D T K,k L F T,k L I Q,k B M D,k E T O,k K J K,k K R R,k F M G,k J S M,k L L D,k E R F,k O D E,k O D F,k A M E,k F T A,k A M D,k I B G,k F Q T,k D M S,k I L Q]),
  ([N K M R,P F I R,P A B D,N F L M,P I J R,P G J K,N L Q T,P G I K],[k A A A,k A A B,k A A D,k A A I,k A A J,k A A K,k A A M,k A A Q,k M S I,k B O R,k F L F,k D S G,k E M S,k M S G,k B O Q,k B A O,k K G Q,k G J F,k B A M,k F K R,k D T K,k G F K,k L M I,k D I K,k K O Q,k K I T,k E O T,k F J O,k L F J]), ([N K M O,N F K M,N J L Q,N L Q T,N E F I,N L Q R,N D Q R,N B D F,P F G J],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A Q,k E R F,k K I Q,k D S I,k L F A,k B J B,k F J O,k J S M,k L L R,k L G A,k E O T,k F G F,k G K L,k L K S,k E A A,k F I O,k K R T]),
  ([P D F K,N E F I,N B D F,N L Q R,N M R S,N D Q R,N F L O,P F G J,N E F J,P E G M,N J L Q,N L Q T,P K M R,P K O R],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A Q,k J T D,k J T E,k B A K,k D S I,k L F A,k O D J,k L L R,k L L D,k F K K,k F L L,k F M G,k K B R,k K J E,k K J F,k J S M,k F J L,k L F T,k E O S,k F G E,k G K L,k L K R,k D T T,k F I J,k K R S]), ([N L Q T,N K L T,P F L Q,P K O Q,N J L Q,P K O R,P F G K,N D Q R,P A B D,P G J K,P D F L,N I K R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F K L,k B B F,k A M J,k F O M,k J T G,k F L F,k L F A,k D S G,k E M S,k D L F,k L I R,k L K T,k F M K,k B O Q,k G L S,k J T F,k L L R,k G F S,k D L E,k F G I,k K R I,k E L T,k F A R,k F E F,k F G T,k D J L,k G F K,k G F A,k G J F,k O D G,k E Q L,k A E B,k D T K,k G A J,k G G O,k K A B,k E B E,k D S O,k F S L,k G G B,k J S O,k O D I,k J T I,k L L G,k O D K,k A E Q,k A L I,k E A I,k I K I,k A E O,k D T R,k D O G,k E G K,k A B J,k K J O,k F R M,k F M G,k A G D,k K R D,k E F J,k E I E,k J S T,k I D O]),
  ([N K M O,N I K M,N E F L,N B D F,P K M R,N D Q R,P F G K,N F Q R,N E F K],[k A A A,k A A B,k A A D,k F G K,k E R F,k B O R,k O D E,k B O Q,k E E G,k K A A]), ([P K M R,N E G J,N B D L,N L Q R,N E F L,N F L O,N B D F,N D Q R,P F G K,N F Q R,N E F K,N K L T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k F I B,k L F A,k L G B,k E M S,k L M F,k O D M,k L L D,k F L L,k F M G,k K J I,k K D E,k F D B,k L F T,k B I T,k E R T,k E E J,k I L L])
]
private def rsT24 : List (List Lit × List Cid) := [
  ([P K M Q,P A B E,N A D F,N I K O,P I K M,P F I K,P D E I],[k G K O,k G I D,k I B L,k E F A]), ([N B E G,N E F L,P D F L,N A D F,N I K O,P F I K,N K M O,N I K R,N E G J,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A Q,k A A R,k D M O,k E E O,k B O R,k K A D,k E E G,k D S K,k D K I,k F M K,k B O Q,k D S Q,k G G I,k F G K,k F G T,k O D Q,k F J R,k L M A,k K A M,k G L K]),
  ([P G J K,N D Q R,P D F L,P A B D,P J K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O A S,k O B B,k O B G,k O D D,k B Q J,k B O R,k F L F,k L A Q,k L F A,k D S G,k E M S,k F M K,k M S G,k A M J,k G L O,k F K D,k F K E,k B Q M,k B O Q,k J T F,k B A S,k A M I,k G L S,k F A S,k F D G,k L F D,k B S S,k A K R,k M I T,k D F E,k O D L,k F R E,k F T D,k G G G,k A F I,k A R D,k A R J,k K A B,k K A D,k E A T,k E Q B,k O D O,k D F K,k O D R,k I L L,k E S F,k G J F,k I B G,k D M S,k I L Q,k F A K,k F A R,k G L T,k K G Q,k L M A,k G L K]), ([N D Q R,P J K Q,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k O A S,k O B G,k O D D,k O D S,k F L F,k L F A,k D S G,k D L F,k F M K,k A M J,k G L O,k B I O,k B L D,k J T F,k D L E,k A M I,k F A S,k F I B,k E S I,k F G T,k F J O,k G L Q,k M T R,k L L R,k L G A,k D F D,k F R E,k F T D,k G G G,k E B K,k D F F,k I L L,k A R D,k K A D,k G L R,k E O T,k E E S,k K F K,k G K L,k I B L,k D M R,k D O D,k K D B,k I L R,k F K K,k L L D,k F B E,k G M G,k K G S,k L M A,k G L K]),
  ([N E F L,N K M O,N L Q R,N A D F,P D F L,N B E G,N I K R,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A R,k E E O,k B O R,k E E G,k F K E,k F A S,k D K I,k F M K,k B O Q,k B S S,k A R D,k K A A,k E Q B,k F G T,k O D R,k K A B,k F I Q,k L F B,k F J R,k L M A,k K A M,k G L K]), ([N K M O,N B E G,N A D Q,P J K Q,N B D L,N I K R,P F L Q,N B D Q,P D F L,P F G K,N G K O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k A M J,k I G K,k E E O,k B Q J,k I G Q,k B O R,k G L O,k L F A,k D S G,k F M K,k A M I,k B Q M,k B O Q,k L F R,k O E A,k F J Q,k A B O,k A I T,k A D E,k G G B,k G G G,k I G L,k I Q A,k G J E,k L K T,k L L R,k D M M,k D S B,k F E F,k F G T,k F J F,k A A S,k G F K,k I L T,k D Q T,k D O G,k O D I,k I E M,k K G E,k E I E]),
  ([P E F L,N M R S,N B D L,P J M O,N I K R,P F L Q,N B D Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I Q A,k B O R,k G O E,k F L F,k L F A,k D S G,k E D Q,k B O Q,k G G E,k G G G,k K J K,k L L R,k F J L,k F G T,k L F T,k I L T,k E G K]), ([N B E G,N I K R,P D F L,N B D L,P F L Q,N B D Q,N A D Q,P J K Q,P F G K,N G K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A M J,k O E B,k B O R,k E E G,k G L O,k F K E,k F L F,k L F A,k D L F,k A M I,k B O Q,k F A S,k B S S,k L L D,k D L E,k A D E,k D K B,k F K K,k F M G,k G L Q,k D K A,k D F D,k O E D,k K A A,k K A D,k F G T,k L A D,k D F F,k F J L,k G L R,k L F T,k B I F,k E E R,k K D B,k I E K,k D M R]),
  ([P J K Q,P D F L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O A S,k O B B,k O B G,k O D D,k O D T,k B Q J,k B O R,k L F A,k E M S,k F M K,k A M J,k B E O,k G L O,k F K D,k F K E,k F R I,k F T O,k B Q M,k B O Q,k A M I,k B B A,k F I B,k F J Q,k D D F,k B S S,k A B T,k F J I,k A D E,k A F R,k A L A,k O E E,k A D B,k I L L,k I L M,k D Q F,k E R T,k E S A,k E S F,k A R R,k L F T,k L G A,k G J F,k I L T,k E I Q,k I B G,k D O G,k I G J,k D M S,k I E M,k D O K,k I L Q,k I O L,k F A R,k F M G,k L L D,k F A K,k G L T,k K G Q,k L M A,k G L K]), ([P G I K,P B E G,P D F L,P A B D,P K R S,N L Q R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k B I Q,k B O R,k F L F,k L F A,k E M S,k F M K,k M S G,k G E S,k B O Q,k L L R,k A R R,k G E Q,k G F A,k G J F,k G Q E,k E R T,k E S A,k A E B,k D T K,k D F F,k L F T,k L G A,k E A T,k G L R,k E T G,k D E R,k B I F,k B I I,k D E Q,k K J K,k E A S,k E T L,k F M G,k K O T,k L L D,k A M I,k F T D,k F R E,k I B G,k D M S,k I L Q,k F A K,k G L T,k K G Q,k L M A,k G L K]),
  ([N K M Q,N F I M,P G J K,N B D F,P F G K,N D L M],[k A A R,k F J S,k F L O,k J D L,k K G O,k D T K]), ([N K M O,N D L Q,N I K R,N B D F,N F L Q,N L Q R,N I K O,P D E G,P K M Q,N I L T,N F I K,N G K O],[k A A K,k A A M,k A A Q,k F E B,k B M O,k J O J,k L J O,k E O M,k J F G,k F A F,k K M B,k D T O,k J M F,k J Q R,k L E G,k E O R]),
  ([P B E G,N L Q R,P K R S,P A B D,P D F L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O E F,k O E G,k D G M,k D A E,k F I B,k F L G,k L F A,k D K I,k F M K,k M S G,k D G O,k L G M,k D L E,k L L R,k L G D,k D F A,k D J K,k B J Q,k E L B,k E S F,k F G R,k F J B,k G T S,k B J O,k F Q E,k G E R,k I J R,k I L L,k I M B,k D F F,k E O G,k A D S,k L J T,k F Q T,k F R E,k G F F,k J D D,k J M I,k B I I,k F I F,k E A S,k J M J,k A M I,k O E I,k O E J,k L L D,k F K K,k F M G,k K I A,k L A D,k D T M,k E O B,k G J O]), ([P D F G,P J M O,N I K O,P G J K],[k A A A,k A A B,k A A D,k A A M,k B O R,k G J O,k E M S,k B O Q,k E O B,k G J F,k L A D]),
  ([N M O R,N L Q R,N B D F,P L Q T,P G J K,N B E G,N I K O,N F L O],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A M,k B O R,k D K B,k F K K,k F L L,k F M G,k D S G,k E M S,k B O Q,k D K A,k O E L,k K J I,k D T K,k D T M,k F I I,k K J K,k K I A,k E E J,k F J L,k G F K,k K A B,k L F T,k G G G,k E O S,k K Q F,k G K L,k D T T]), ([N G J M,N F L Q,P A B D,P L Q T,P F J M,N L Q R,P G J K,N J M O,N G M O],[k A A B,k A A K,k A A R,k M S I,k B L S,k E I A,k F J K,k M S G,k F J O,k I M A,k K Q K,k F R E,k E A F,k J M M])
]
private def rsT25 : List (List Lit × List Cid) := [
  ([N D L Q,P G J M,P F G J,P K M Q,N E F J,N L Q R,N B D F,N F L Q,P E G I,N K M O,P E G J,P D E K],[k A A A,k A A B,k A A K,k A A L,k A A Q,k K L B,k J L S,k B O R,k F E G,k K E F,k K E G,k B O Q,k F I M,k F J O,k K Q G,k K Q K,k L G A,k E A A,k D R A,k E A F,k G K L,k J S D,k E O T,k E R D,k F T Q,k F T R,k L L A,k F E B,k L J O]), ([N F L Q,P F G J,P A B D,P L Q T,P G J K,N E F J,N L Q R,N K M O,N J M O,N G M O,N B E G,P F G O,P K O R],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A R,k M S I,k K O T,k E R A,k K Q B,k K Q L,k E E G,k D S J,k D K I,k F M K,k M S G,k E E L,k O E O,k B O O,k E I G,k B G T,k E A J,k B O M,k K G R,k A I M,k B M I,k F L M,k O E Q,k F R E,k I M A,k A G T,k E I D,k I S F,k D E Q]),
  ([N D F G,N L Q R,P D F L,P K R S,P A B D],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k O E F,k O E K,k D G M,k F L F,k D A E,k F L G,k L F A,k D S G,k M S G,k D G O,k L G M,k D L E,k F J Q,k L L R,k D T K,k D T L,k D T M,k D T O,k L G D,k D F A,k D J K,k G R J,k F E S,k F J B,k G R D,k B O D,k G F S,k D F F,k G L R,k B I F,k O E M,k K R A,k L K E,k L L D,k O E R,k F T D,k G G G,k G L Q,k O E A,k L I E]), ([N L Q R,P K R S,P D F L,P A B D],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k A A M,k A A Q,k O E F,k O E K,k O E S,k B O R,k D G M,k D A E,k F E G,k F I B,k L F A,k E M S,k A D R,k E E G,k A I G,k B O Q,k D G O,k L G M,k L L R,k A K G,k B A Q,k F S R,k G J K,k G G I,k L G D,k D F A,k G K G,k L J T,k F G R,k F J B,k L D L,k G G O,k G J O,k O E L,k E B E,k D M O,k E E J,k E D Q,k F M G,k A K M,k F R K,k L L D,k E Q B,k O E A,k A L J,k J M I,k F R M,k F Q K,k O A L]),
  ([N B E G,P E J K,N D L Q,P K R S,P D F G,P B E F,P D F I,P F J K,N K M O,P F K L,N E G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A L,k A A Q,k A A R,k D M O,k B O R,k E E G,k A D R,k D S K,k D K I,k F M K,k F R L,k B O Q,k A Q A,k E R F,k G G I,k J D D,k M M B,k F G K,k F I F,k F R K,k J D M,k J M J,k E Q E,k K A J,k L J T,k F L M,k G G J,k J M O,k L A T,k A K M,k E B D]), ([P I L T,P K M Q,N K M O,P B E G,N D I K,P D F G,P D I L,P A B D],[k A A D,k A A L,k A A M,k F Q L,k E M S,k I K L,k G J K,k E T Q,k L A T]),
  ([P K M Q,N K M O,P D F G,P K R S,N D L Q,P B E G,P D I L,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k M S I,k B O R,k F M R,k L F B,k E M S,k M S G,k B O Q,k E I I,k G J F,k I L E,k F G K,k O E K,k J O J,k G B M,k O F B,k L J O,k L J T,k E B R,k J Q R,k L B K,k I I A,k E O R,k E O M,k L E G,k J K S]), ([N K M O,P D F G,P G J K,P K R S,P A B D,P B E F,P D F I,P F J K,P F K L,N E G J,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k A A R,k M S I,k O E F,k O E T,k B O R,k D G M,k E M S,k D K I,k F M K,k F M Q,k M S G,k G O D,k B O Q,k D G O,k L S M,k A Q A,k G J F,k J D J,k F G K,k F I F,k B S A,k J M J,k I A R,k F B J,k O F A,k O F D,k F L M,k L M A,k O E I,k K A F,k E O G,k G K I,k L D O]),
  ([P G K M,P D F G,P K R S,P K M O],[k A A D,k A A I,k A A K,k A A M,k A A Q,k B M Q,k G J T,k L A G,k D G M,k E M S,k D G O,k B A O,k G J K,k L B J,k L J T]), ([N I K R,P B E G,N A L Q,P A B D,N M R S,P D F G,N D L R,N G K Q,N K Q R,P K M O,N D L Q,P G J M,P K O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k B S S,k D G F,k B O R,k L E O,k E M S,k D K I,k B R S,k B O Q,k B L B,k G J F,k O E L,k F G R,k F M D,k F M G,k J O O,k L B K,k E O M,k J B B,k J M F,k A O F,k F A B,k A O E,k I M K,k I I B]),
  ([P B E G,P D F G,P K R S,N A L Q,P A B D,P K M O,N D L Q,P G J M,P G K L],[k A A G,k A A K,k A A M,k A A Q,k O F F,k D G M,k E O F,k D G O,k G J R,k G J S,k I T Q,k J M E,k D F K,k D F F,k L M G,k L M F,k E T S,k I L O,k F R F,k O F G,k G M O,k L J T,k I K L,k F Q L]), ([N F G J,P K R S,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k O E F,k O E T,k B O R,k B A J,k A Q K,k E D Q,k E M S,k E M T,k E O A,k E O B,k L M D,k L M O,k M S G,k D B G,k G B M,k G O D,k B O Q,k A Q J,k E Q Q,k B K O,k D T K,k D T R,k E Q T,k D S K,k G J F,k B F I,k O F E,k O F F,k O F I,k E O F,k A G I,k D M O,k A K O,k G J S,k J M E,k F R L,k J M Q,k L M G,k F G R,k L D F,k J M I,k E F G,k K B S,k F M D,k F M G,k L F I,k L D G,k E Q A,k E E Q,k I B Q,k J A T,k I I S]),
  ([P D F G,P K M O,P F G J,P K R S,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A A R,k M S I,k A K K,k O F F,k B O R,k D B I,k G J O,k L E O,k D L F,k L M D,k L M O,k E O F,k F J S,k B O Q,k L L R,k F J B,k D L E,k G M T,k I A R,k L M G,k D J K,k A O T,k B S D,k G J S,k G L A,k G M F,k G T S,k E Q M,k L M R,k L D T,k F K G,k E O Q,k J G F,k J J L,k D Q Q,k F T E,k I D D]), ([P K Q R,P G M O,P F G M,N B D F,P K O Q],[k A A A,k A A B,k A A G,k A A Q,k B O R,k I A R,k L M G,k B O Q,k B S M,k G R T,k K I A,k D T R,k G K M]),
  ([N I K Q,P I M R,N D L Q,N K Q R,P G M O,P E G M,N B D F,P K O Q,P J M R],[k A A A,k A A B,k A A D,k A A J,k A A M,k F E D,k F G R,k L F K,k B O R,k D S G,k E G K,k B O Q,k I K I,k G F K,k J M Q,k E O S,k K B R,k G K L,k J L E,k D T T,k K O J]), ([N D F I,N G J M,P E F L,N B D F,P G J K,P K R S,N D L Q,P G M O,P E G M,P I K Q,N K Q R,N F L Q,P D G J],[k A A D,k A A J,k A A K,k A A M,k A A Q,k M S I,k D T S,k E A B,k A M K,k D G M,k D S G,k L M D,k G S J,k B E D,k J M S,k D G O,k K L M,k J L E,k E G Q,k K D R,k K B R,k J L L,k B G M,k J M Q,k K T O,k I K J,k F S M,k D O I,k I B K])
]
private def rsT26 : List (List Lit × List Cid) := [
  ([N M O Q,N B E G,P F G M,N D L Q,N B D F,N F L Q,N J K Q,P K R S,N B D G,N F L O,P F G J],[k A A B,k A A D,k A A J,k A A K,k A A M,k A A Q,k M S I,k B A K,k E A T,k D S G,k F K J,k F L K,k F M F,k L M D,k L M K,k K J I,k K J K,k D D G,k O F L,k F I I,k E B B,k E E J,k F J L,k K I L,k F J B,k G F S,k G G O,k K A B,k D S O,k O F M,k B S L,k O F O,k J O A,k J M I,k F I M,k K I A,k L T D,k B S O,k L J T]), ([N F I K,P F J M,N D L Q,P F I L,N M R S,N I K M,P F G J],[k E Q A,k K G J,k M T A,k F J L]),
  ([P I K Q,P I J M,N F K M,N F K R,P M O Q,N F L Q,N B E G,N M R S,N A L Q,N D L Q,N B D F,N G K M,P F I Q,P F I K],[k A A D,k A A G,k A A J,k A A M,k A A R,k E A I,k B E D,k J M I,k K K M,k D S G,k E M S,k D K I,k I I R,k D T R,k D T T,k B S B,k J L E,k K L J,k K L O,k K K S,k F J J,k F I I,k K A K,k K F J,k D M O,k E F D,k I B L]), ([N K Q R,N D K M,N A L Q,P A B D,P F G J,N D L Q,N F K M,P M O R,P M O Q,N F L Q,N B E G,N G K M,P K R S,N I K M,P K M R,N J K Q],[k A A A,k A A B,k A A D,k A A J,k A A M,k A A Q,k M S I,k F E S,k F J B,k L K E,k B O R,k E E G,k D S G,k M S G,k G Q T,k K G G,k F G B,k B O Q,k G F S,k E A I,k L M F,k E R A,k G L G,k O F R,k G F K,k G S J,k B T A,k E Q K,k O F S,k F G R,k L F K,k L F M,k G G I,k D E M,k F J L,k E Q I,k D S K,k D E L,k K A K,k F G I,k J L E,k K O F,k K O G,k K O J,k E I D,k D T R,k D A S,k I M M,k D A R,k I I B,k E Q L,k J R O]),
  ([N B E G,P K M O,N J K Q,N A L Q,P A B D,N D L Q,N F L Q,P K R S,P F G J,N F L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k M S I,k O F K,k B O R,k L E O,k A D R,k D G M,k D K I,k M S G,k B O Q,k D G O,k D T L,k D T M,k D F K,k K J L,k O F Q,k J O O,k K L G,k K L S,k L F I,k F K K,k O F T,k I A R,k L M G,k G Q T,k G R T,k L M R,k B K R,k D T R,k F J J,k G K M,k M D R,k K J S]), ([N I K Q,N F I K,P B E G,P D E G,P F G J,P A B D,P F G M,P K M Q],[k A A E,k A A G,k A A Q,k A A R,k F E D,k K J R,k G M T,k L M G,k F A D,k A O S,k J B I,k I M K,k F Q R]),
  ([N G J M,P E J K,P B E G,N D F G,P F I L,P D I L,P A B D,P K R S,N F I K,N M R S,N E G J],[k A A A,k A A Q,k M S I,k A S L,k B D G,k M S G,k A S K,k F A E,k D T M,k D T R,k K M A,k G M O,k L J T,k F Q L,k F S S,k I K M,k I B G,k D O B]), ([N F I K,P K M O,P F G J,N F L O,P B E G,P A B D,P K R S,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A R,k M K T,k M S I,k O F K,k B D G,k L E O,k D G M,k L M D,k L M O,k M S G,k F L O,k D G O,k A E E,k D T L,k D T M,k D T R,k E A O,k D F K,k A D S,k O E K,k O G B,k G O D,k B S L,k I A R,k J M K,k F B J,k F J B,k G E S,k G Q T,k K G G,k L R A,k L M F,k O G D,k K G J,k K J D,k L F I,k F M D]),
  ([P D F I,N K Q R,P M O R,P I M Q,N D L Q,P F I K],[k A A A,k A A B,k A A J,k A A M,k J M J,k J M I,k B O R,k D S G,k L F M,k B O Q,k E Q I,k G F K]), ([P G J M,P B E G,N F L Q,N D L Q,P F I K,P A B D,N A L Q,N D F G,P F G J,P K M O,P K M R,N B L M,N F L O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A Q,k A A R,k M S I,k B B L,k K L B,k I O D,k I O E,k K J K,k L E O,k D K I,k M S G,k D E I,k A R R,k F M F,k F M G,k B L B,k A E B,k J O O,k K L G,k K L S,k G Q T,k E A T,k E A I,k L M F,k L M G,k D E L,k E T L,k K O F,k A M B,k I I R,k A M A,k I B G,k I I B,k D M S,k I M K,k I M L,k D R I,k F A T,k J M T,k O G F,k D Q E,k I B O,k K L O,k E S L]),
  ([N D F I,P J M Q,N F L Q,N B D F,P B E G],[k A A D,k D T R,k I J R,k K L J,k E R T]), ([P K M O,N D L Q,N F L Q,P A B D,N A L Q,P F G J,N B L M,N F L O,P K R S,N J K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k M S I,k O F K,k O G A,k B O R,k D G M,k D K I,k M S G,k A F T,k O G E,k B O Q,k D G O,k A E E,k G E I,k D F K,k A D S,k O G G,k E B B,k F J J,k A J I,k O G I,k J L R,k G K L,k G K M,k J M I,k E O S,k L M F,k L M G,k F D B,k L F K]),
  ([P F I K,P D F I,N K M O,N D L Q,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k A L K,k J M I,k B O R,k G K L,k D S G,k D K I,k F M K,k B O Q,k A Q A,k G F K,k G K M,k J D M,k E O T,k L M G,k F K M,k L F L,k J M O,k F J O,k K I Q]), ([P B E G,P K M Q,P K R S,P F G J,N K M O,P D I L,P A B D,N D L Q,N F I K,P E G K,P G J K],[k A A B,k A A K,k A A Q,k M S I,k O F D,k F E B,k G E S,k M S G,k J O J,k D T O,k I K F,k I K L,k J M O,k F Q L,k K I Q,k L J T,k A S M,k K M B,k F A F]),
  ([N F K M,N E F J,N D L Q,N B D F,P I K M,P K M Q,P K R S,N K Q R,P F I L,N E I K,P F G J,N K M O],[k A A A,k A A J,k A A K,k A A L,k A A Q,k J O J,k D F J,k E R F,k K I Q,k B O S,k D S J,k A Q T,k F J O,k L F G,k J L E,k G F M,k E R A,k K O L,k L J O,k L J T,k E A F,k J M M,k J Q S,k L L A,k E R D]), ([N K Q R,P D F I,N K M O,N D L Q,P K R S,P F G J,P D I L,P A B D,N F L Q,N F L R,N F L M,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k M S I,k O G K,k F E S,k F J B,k G K L,k D G M,k D S G,k D K I,k M S G,k F E B,k F E D,k B B D,k K G G,k K G R,k D G O,k A I J,k G F S,k F L M,k J L L,k K L E,k O G M,k E T Q,k J M O,k O G L,k E A J,k E A L,k K M D,k K T O,k L J T,k F S S,k G F M,k L T D,k E E A,k D M O,k F R O,k I D Q,k K F B,k E F J])
]
private def rsT27 : List (List Lit × List Cid) := [
  ([P D F I,N K M O,N D L Q,P K R S,P F G J,P D I L,P A B D,N F L Q,N F L R,N F L M,N J K Q],[k A A G,k A A Q,k A A R,k O G K,k O G O,k F E B,k I A R,k L L I,k B S D]), ([N E G I,N D L Q,P K M Q,N K M O,P F I J,N B D F,P E G K],[k A A D,k E E G,k E S A,k I K F,k K I R,k J M O]),
  ([N D F K,N K M O,P E G J,N D L Q,P K M Q,P B G K,N F L Q,P F I J,P E F L,P K R S,N B D F,P G I K],[k A A D,k A A J,k A A M,k A A Q,k E A L,k I K I,k D S G,k K T O,k A G R,k D O G,k E G L,k F S M,k K L K,k I D O,k E I B,k J L S,k K E G]), ([P K R S,P D F L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A R,k M S I,k O E F,k O E T,k O F J,k B O R,k D S G,k E M S,k D K I,k F M K,k F L E,k L M O,k M S G,k D J I,k G B M,k G F J,k G L O,k G O D,k B O Q,k D J G,k A I D,k B G T,k B I E,k G L R,k O G J,k F M M,k L S M,k O G Q,k A K G,k D T R,k D T S,k E A A,k D T L,k G R T,k K G S,k L M G,k F L M,k K L E,k K L L,k E I E,k E T Q,k F G K,k O G R,k G G I,k K A A,k D S K,k O G S,k J M O,k E R F,k K I O,k J L E,k F I M,k K O K]),
  ([P D F K,P F I K,N D L Q,N K M O,N B D F,P I J R,N K Q R,P K M Q],[k A A A,k A A B,k A A D,k A A J,k A A M,k A L J,k J M O,k B O R,k D S G,k E M S,k J O J,k E R F,k B O Q,k F G K,k J L E,k G J F,k K O G,k D T K,k D T R,k O G K]), ([P G I K,P G J R,N D L Q,P K M Q,N K M O,P D G I,N B D F,P F I J,N B G J,N K R S,N D F K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A M,k A A Q,k A M M,k J M S,k E A K,k I K I,k B O R,k D I D,k D S G,k J O E,k G S Q,k D O G,k E G L,k B O Q,k B T F,k E I E,k E T Q,k L F L,k B T L,k O G R,k B M E,k E G S,k G G I,k K A A,k J S E,k D S K,k G B M,k K E G,k J L S,k I D O,k F S M,k I I M,k K T R,k K F L]),
  ([P F L Q,N D L Q,P D F L],[k A M I,k A M J]), ([P F I J,P G J R,P K M Q,N K M O,N D L Q,N B D F,N K R S,N D F K,N F L Q,P G J K,P F J K],[k A A D,k I K J,k B D E,k I K G,k B A J,k K L L,k A G L,k F G K,k A E B,k O I B,k E A T]),
  ([P E G J,P F K O,P K O R,N D L Q,N F I K,P G J K,N E F J],[k A A G,k A A J,k A A Q,k J T R,k L T D,k D S J,k L K D,k J L B,k K M Q]), ([P E G K,N A D F,N D F K,N K M O,N D L Q,P K M Q,N E G J,N B D F],[k A A J,k I K F,k D S K,k D M O,k A J M,k I D Q,k J L S,k E F J]),
  ([N I L T,P D F I,P K M Q,P A B D,N D L Q,N J K R,P F J K,N F L Q,N K M O,N K Q R,N D F K,N E G J,P K O R],[k A A G,k A A Q,k M S I,k L K D,k M S G,k E A J,k K M Q,k K Q L,k A L Q,k G B M,k A L O,k I I O,k O I G,k E T Q,k E T S,k K L E,k O A G,k D Q B]), ([N D F K,P K M Q,N F L Q,N K M O,N D L Q,P A B D,N J K R,P F J K,P K O R,P G J K,N K R S,N J R S],[k A A B,k A A D,k A A G,k A A J,k A A L,k A A M,k M S I,k E K I,k D I D,k D S G,k E M S,k M S G,k K K G,k D I E,k G F S,k E A J,k I K J,k E I D,k O I E,k D T R,k A L K,k O I F,k O I I,k F S S,k O I G,k E T Q,k K L E,k L A T,k D Q B,k G J K]),
  ([N F G J,P F G R,P A B D,P D I L,N D L Q,P E F K,N D I K],[k A A G,k A A M,k A A Q,k M S I,k E D Q,k M S G,k I K K,k D T K,k F Q L,k J S B,k L K D,k G B M,k J R B,k I I A]), ([P K M Q,N K M O,N D L Q,P G J K,N J R S,P A B D,P D I L,N K R S,N F L Q,N J K R,P F J K,N J M O],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k M S I,k D F G,k F G I,k D I D,k D S G,k M S G,k K L R,k D I E,k G F S,k F M B,k E R D,k O I J,k J M O,k O I A,k E R F,k F E B,k A Q O,k A R B,k J L E,k J O J,k K R Q,k B O G,k E O R,k O I K,k K G G,k K I Q,k K O F,k G F M,k F J O,k E I D,k L K D,k K O L,k I K O,k E A F,k J R E,k J S D,k I I A,k G B M]),
  ([N K M Q,N D L Q,P E J K,P A B D,N J K R,P F J K,P G J K,N F L M],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k E M S,k F F R,k F J S,k F L O,k M S G,k A Q A,k B T Q,k K G R,k K G S,k L A B,k D T K,k D T R,k G J K,k J D L,k J M B,k L K D,k E O G,k E O I,k L D A,k O A G,k F M B,k J R B,k K B F,k E O R,k J K T,k L E I]), ([N K O R,N G I Q,N I Q R,N J M R,N J K M,N D L O,P D F G],[k A A K,k A A M,k F K E,k F M B,k J I D,k D B K,k E O F,k D E E,k L B T,k O A Q])
]
private def rsT28 : List (List Lit × List Cid) := [
  ([P J M O,P E J M,P D I L,N D L Q,N F G J,P F G R,P K O Q,N F K O,P A B D,N G I K],[k A A M,k K B S,k E O B,k O I K,k L A D,k J O K]), ([P K M O,N B D K,N E G J,N D L Q,P D F G,P I K Q,N I Q R,N F G J,P F G R,P K O Q,P A B D,N K L T,P K O R],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k J R B,k J S B,k F M T,k D F K,k B A J,k B R I,k E D Q,k E M S,k E O B,k I B D,k D K I,k A O I,k G B M,k L M F,k D T R,k G J F,k J M B,k I I A,k J M I,k L B R,k L B T,k F D B,k E O F,k A K O,k J M Q,k O I Q,k F M D,k F M G,k J O O,k L F I,k L D B,k E B O,k E Q A,k E O M,k I I S,k J M F,k I B Q,k F A B,k D M O,k I M K]),
  ([P D F G,N I Q R,P G J K,N J R S,P A B D,P K M Q,N K R S,N F L Q,N J K R,P F J K,N D L Q,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k A A Q,k M S I,k K L Q,k B O R,k G J O,k A I G,k E M S,k D L F,k L M G,k F L E,k B O Q,k E O B,k G G O,k J M B,k D L E,k A Q B,k G J F,k B K K,k L B R,k F G R,k B K J,k O I O,k E O Q,k D D J,k D G E,k L D A,k G K K,k J J Q,k E O G,k J M E,k B O F,k B O G,k E O R,k J R M,k J S B,k G B M,k I I B,k O I R,k D B L,k O I L]), ([N E G J,P J M R,P K M Q,P E J K,N D L Q,N K Q R,N D F G,P A B D,N F L Q,N I Q R,N G J M,N J R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k M S I,k A S L,k E E J,k E J D,k E T E,k E T F,k K A S,k E T L,k D S G,k F L E,k M S G,k A S K,k E S R,k K M G,k K O T,k A Q B,k B I E,k A E E,k O G I,k J L B,k G B M,k K J J,k E B B,k G K L,k I I O,k D B L,k J R J,k E O S,k I B G,k I I A,k L F K,k D O B,k J M I,k I K M,k E Q A,k J I L]),
  ([N F I K,N A L Q,P A B D,P F J R,N I Q R,N E F J,P G M O,N D L Q,P J M R,P F I L,P K O Q,P K O R,P E G J,P G J K,P F G M],[k A A B,k A A J,k M S I,k J T R,k O I F,k K I A,k G G O,k M S G,k M T A,k J O K,k D S O,k E A E,k E E D,k K B R,k J R E,k I K K,k I I A]), ([N A L Q,P E G J,N J R S,N G J M,P G J K,P K O Q,N D L Q,P G M O,P I K Q,P I K R,N K Q R,N F L Q,P K M Q,P A B D,N I Q R,N E F J,P J M R,P F I L,P K O R,P F G M],[k A A B,k A A D,k A A G,k A A J,k A A M,k A A Q,k M S I,k E R D,k G G O,k K A B,k D S J,k E M S,k M S G,k O J A,k D S O,k K K R,k K L L,k K L M,k K O I,k E G M,k K D R,k J L E,k J L L,k K B R,k J M Q,k I K J,k D O I,k E I D,k I B K,k F S M,k I I M,k K T R,k K F M]),
  ([P J M O,N I Q R,N D L Q,P K M Q,P A B D,N F L Q,N K R S,N D F G,N J K Q,N F L O],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k M S I,k D I D,k D S G,k L M O,k M S G,k D D M,k D I E,k F B K,k F E T,k F J D,k L K G,k A E E,k D T K,k D T M,k D D Q,k L K E,k G F S,k D K A,k E A T,k K G G,k K J J,k K J K,k F K K,k E R D,k F L T,k F M B,k B I S,k F J L,k F I I,k O I T,k G G O,k D S O,k O F M,k J M S,k F G T,k O J B,k G B M,k J S D,k K Q J,k E A E]), ([P I K Q,P E G J,N F K M,N F L Q,P I J M,N D L Q,N B D F,P F I Q,P F I K],[k A A G,k A A J,k A A M,k A A R,k B E D,k J M I,k D S G,k D K I,k D T R,k J L E,k K L J,k K A K,k F J J]),
  ([P E G J,N A L Q,P A B D,N D K M,N J R S,P F G J,N D L Q,N F K M,N M R S,N K R S,P I J M,N F L Q,P F I Q,P F I K],[k A A D,k A A G,k A A J,k A A M,k M S I,k F G I,k D I D,k D S G,k M R Q,k D I E,k J L B,k O J E,k B T F,k L F K,k B T L,k F J L,k E Q L,k K A K,k J L E,k K O F,k K O G,k E I D,k D T R,k I M M,k J R O,k I I B]), ([N I L T,N D L Q,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O E F,k O G T,k O I D,k B O R,k L J B,k L F A,k D S G,k L K D,k F M K,k F L E,k L M O,k M S G,k D I D,k B O Q,k L M G,k B G T,k B I E,k D D M,k F B K,k F E T,k F J D,k D D L,k D D Q,k G F S,k O I M,k O I S,k D T K,k O J D,k K G G,k K J J,k E R A,k F G B,k F M D,k F M G,k A L L,k F M B,k O I L,k D F K,k J O O,k K L S,k L F I,k L L D,k L M F,k E A I,k G B M,k G F J,k O F R,k A I D,k G F K,k E Q K,k O J F,k A R R,k D S K,k E T E,k E T L,k D S Q,k O G G,k K O F,k D M O,k E E G,k I I R,k G G I,k F G R,k J L L,k J M I,k E E T,k I B L]),
  ([P I K Q,N E G J,N D L Q,P K M Q,P A B D,N K R S,N J K Q,N F L O,N F L Q,P F I K],[k A A D,k A A G,k A A J,k A A M,k A A Q,k M S I,k B E E,k J M I,k K L L,k A R R,k E M S,k L M O,k M S G,k B E D,k G S M,k D S Q,k A K G,k K K R,k J L L,k O J D,k E S E,k F G K,k F G T,k E E T,k F M D,k I J R,k K Q E,k K L S,k D M O,k G B M,k E A I,k I B L,k I I R]), ([N E G J,P F I K,N D L Q,P A B D,N F L Q,N F L O,P K M Q,N K R S,P D I L,N J K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k M S I,k E S T,k O J I,k B D F,k B O R,k D I D,k D S K,k E M S,k F M K,k M S G,k B O Q,k B T F,k D D M,k D I E,k F G S,k L G S,k B T L,k D D Q,k D D L,k G G I,k G J F,k K J G,k E E G,k E S Q,k D T K,k O J D,k F L B,k K O S,k E T E,k O I L,k G B M,k G F J,k D F K,k A I D,k O G G]),
  ([N I Q R,P F I K,N D L Q,N K R S,N F L Q,P A B D,P K M Q,P D I L,N J K Q,N F L O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k M K T,k M S I,k O J J,k B D F,k B O R,k D B I,k D I D,k D S G,k F F T,k L M O,k B O Q,k D D M,k D I E,k F J D,k G F S,k J M A,k G F K,k D D Q,k D D L,k G G O,k G O G,k A Q J,k K E L,k E Q K,k A I F,k F M B,k O J D,k F G B,k F M D,k F M G,k O I L,k D F K,k J O O,k K L S,k L L D,k L M F,k G B M,k O J F]), ([P F I K,N D L Q,P A B D,P D F L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A Q,k A A R,k M S I,k O E F,k O G T,k O I D,k O J G,k B D F,k B O R,k F M K,k F L E,k D I D,k B O Q,k B G T,k B I E,k D I E,k F B K,k F J D,k B D R,k D D L,k A L L,k O I M,k F Q L,k K L L,k O J K,k E B O,k B T A,k G M S,k J R Q,k A O D]),
  ([N J M O,N D I K,N D L Q,P A B D,P D F L],[k A A E,k A A G,k A A L,k A A R,k M S I,k O E F,k O G T,k O I D,k O J G,k F M K,k F M F,k M S G,k D I D,k B G T,k L S M,k D D M,k D I E,k F B K,k F E T,k F J D,k F Q L,k D D Q,k D D L,k E B O,k O I M,k L F I,k O I L]), ([N D F G,N B E J,N E G M,N E G J,P I L T,P D F I,N F L Q,P J M Q,P G J K,N B D F],[k A A B,k D T K,k K G G,k K L B,k F S S,k A S K,k E E J,k D O B,k I B G])
]
private def rsT29 : List (List Lit × List Cid) := [
  ([N B D I,N E G M,P G J K,P I L T,N E G J,P D F I,N F L Q,N B D F,N D I O,P J M O,N D I K,P E J K],[k A A B,k A A D,k A A I,k A A M,k A A R,k I O I,k I K M,k E M S,k E I M,k O J O,k G J K,k G J O,k L A F,k E O B]), ([N D I Q,N D L Q,P A B D,P D F L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M K T,k M S I,k O E F,k O G T,k O I D,k O J G,k O J L,k D S G,k M S G,k D I D,k B T T,k D T S,k D I E,k F B K,k F E E,k F E T,k F J D,k D B B,k A O F,k G F S,k A O L,k O J M,k L T D,k L K E,k D S K,k F K K,k J G A,k O J Q,k F Q L,k A J S,k I T O,k K D T,k D S T]),
  ([P D F G,P I L T,P G J K,N J R S,P A B D,P K M Q,N K R S,N F L Q,N J K R,P F J K,N D L Q,N I Q R],[k A A B,k A A D,k A A L,k A A M,k M S I,k O I S,k G J O,k E M S,k L L B,k E O D,k G J K,k L A S]), ([N D L Q,P D F L,P A B D],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M S I,k O I D,k O E F,k O G T,k O J G,k O J L,k O J R,k D S G,k F M K,k F L E,k L M O,k M S G,k D I D,k A O I,k G M S,k B G T,k B I E,k D D M,k D I E,k F B K,k F E T,k F J D,k D D Q,k D D L,k G F S,k O I M,k L T D,k O J S,k D T K,k O J D,k E T E,k F M D,k O I L,k K G J,k L F I]),
  ([N E G J,N F L Q,N K R S,P A B D,P D L Q,P G J K,P F J K,N J K R,N G L Q,N J R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A M,k A A Q,k A A R,k M S I,k A M T,k E T L,k B K Q,k B O R,k F G I,k A O J,k E M S,k G O D,k F M K,k M S G,k G M E,k B K O,k B O Q,k A O K,k F E G,k F I B,k K O T,k K Q D,k B G T,k E O Q,k D T K,k E D Q,k E O B,k D T R,k G J F,k L D J,k F G T,k O A R,k O A J,k K Q E,k B B T,k O A L,k K J A,k O A O]), ([N F I K,N D L M,P F J R,N L Q T,N B D F,P E G J,N D Q R,N I K O,P F G J,P G J K,N L Q R],[k A A B,k B B I,k G J O,k B A M,k D T M,k O B R]),
  ([N F L Q,N J L Q,P A B D,P G J K,N K R S,P D L Q,N J R S,P F J K,N J K R,P F G Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k B D A,k B O R,k F G I,k F L F,k D S G,k G O D,k F M K,k M S G,k O K A,k B O Q,k G F S,k K Q D,k K Q M,k B G T,k G G O,k A Q J,k E R D,k D T R,k D S O,k K J J,k K O T,k F M B,k D S A,k E I D,k L G D,k I E Q,k I K J,k I M A,k A D E,k F Q T,k F R E,k F T O,k L I R,k O K B,k G F K,k J T B,k E Q L,k F G T,k J R S,k O D I,k L M I,k O D K]), ([P G I K,P F I R,P A B D,P F G K,N K L T,P K O R,P D F L,P K O Q,P E F L,P E G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M K T,k B A M,k O E F,k O G T,k O J T,k A S A,k B I Q,k B O R,k L F A,k D S G,k E M S,k L M G,k F M K,k B D F,k D B G,k D I D,k A K B,k A M G,k G O D,k B O Q,k B B B,k D D L,k G G B,k D D M,k G J E,k G L S,k F J Q,k D D Q,k K G D,k B D D,k F G I,k O K D,k G G F,k G G G,k O D I,k O D L,k K G E,k L L G,k F R I,k F T O,k A F R,k A D E,k I L T,k O E D,k D O G,k F M G,k I E M,k L L D,k E I E]),
  ([P F I K,P E G J,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O E F,k O G T,k O J L,k B D F,k B O R,k A R S,k L F A,k D S G,k E M S,k F M K,k F L E,k L M O,k D B G,k D I D,k A M G,k G O D,k B O Q,k G F S,k B A L,k D D M,k F J D,k L K I,k G L S,k L F R,k G F K,k A Q J,k D D Q,k G O G,k K A B,k E R B,k G G B,k G G D,k B B O,k K G R,k K J J,k O K D,k F L T,k F M B,k F S L,k G G G,k K R K,k L I R,k E Q L,k O K E,k E G O,k F G T,k K O R,k O B S,k L M I,k E E A,k O B T,k F L R,k G K L,k F R I,k F T O,k K R J,k A F R,k A B T,k F G K,k I M A,k I B M,k L L D,k D O I,k F M G,k K J K]), ([P E G J,P D F L,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k O E F,k O G T,k O J T,k O K F,k D S G,k F L E,k L M O,k D B G,k D I D,k G O D,k F E F,k D D M,k F E E,k F E T,k F J D,k L K I,k L F R,k D D Q,k G F S,k J T Q,k J T R,k K A B,k A Q J,k E R B,k G G D,k B B O,k K J J,k O K D,k F L T,k F M B,k B S L,k L G D,k O B S,k G F Q,k K G T,k E E E,k F J O,k B D M,k L G A]),
  ([P K O R,N F I K,P F G J,P A B D,P D F L],[k A A A,k A A B,k A A G,k A A L,k A A Q,k O E F,k O G T,k O J T,k O K G,k D B G,k D I D,k F E F,k A M G,k G O D,k E S T,k D D M,k F E T,k L F R,k L G D,k B B I,k G F B,k G J O,k D D Q,k K G T,k A L B,k E E K,k O K D,k A F S,k O B S]), ([N K O R,P F G J,P D F L,P A B D],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A R,k M S I,k O E F,k O J T,k O K G,k F K E,k F L F,k F M B,k L L K,k F M K,k F L E,k L M O,k A M G,k G O D,k E S T,k D S D,k E I J,k B T Q,k G L S,k F A S,k F E G,k F I B,k B B I,k K J J,k L E L,k J T F,k K Q S,k F T O,k O B F,k I G M,k B O S,k L G B,k L F T,k O A Q,k D E E,k G L J,k D B K,k I F B]),
  ([P L Q T,P E I K,N D F G,P B E G,P A B D,P D F L],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A Q,k M S I,k O E F,k O G T,k O J T,k O K G,k B O R,k M S G,k D B G,k D I D,k F R E,k G O D,k A R R,k E S T,k B O Q,k D T Q,k D D M,k F E T,k L F R,k I L Q,k D D Q,k D M S,k O K D,k I B G,k F T D]), ([N I K R,N D F G,P A B D,P D F L,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A Q,k O G T,k O J T,k O K G,k B O R,k F A R,k F G T,k L G T,k A M G,k G O D,k A R R,k D S K,k B O Q,k D D Q,k G L S,k G G I,k E E G,k O K K,k O D G,k F R I,k F T O,k A F R,k A B T,k I L Q,k I B G,k D M S]),
  ([P F G J,P D F L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k O E F,k O G T,k O J T,k O K G,k O K J,k B O R,k B A K,k L F A,k D S G,k D K I,k F M K,k D B G,k D I D,k A M G,k G O D,k A R R,k E S T,k O K I,k B O Q,k D D M,k E I K,k F E T,k G L S,k L F R,k L G D,k D S Q,k B B I,k G F B,k G J O,k G F K,k D D Q,k A L B,k O K L,k O K D,k K R E,k O B S,k A F S,k A G B,k I L G,k E E J,k E F A,k G G B,k L A D,k K G R,k F M G,k F L M,k L L D,k G I D,k F G K]), ([P F G K,P D F L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O E F,k O G T,k O J T,k O K G,k O K M,k B O R,k E M S,k F M K,k F L E,k M S G,k D B G,k D I D,k A M G,k G O D,k E S T,k B B E,k E D Q,k B O Q,k D T K,k D D M,k E I K,k F B K,k G L S,k F A S,k F E G,k F I B,k L F R,k G J F,k D D Q,k J T T,k I T L,k F G T,k G K F,k A M S,k G M E,k E O Q,k O K D,k O B S,k F K E,k F M B,k J I D,k O B D,k L A J,k F R A,k B O S,k L G B,k L F T,k O A Q,k D E E,k G L J,k D B K,k I M Q,k K A O,k J T K,k I Q A,k F R I])
]
private def rsT30 : List (List Lit × List Cid) := [
  ([P M O R,P D F L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O E F,k O G T,k O J T,k O K G,k O K M,k O K O,k E M S,k D K I,k F M K,k M S G,k D I D,k A O J,k G O D,k E S T,k B A J,k E D Q,k E O B,k E O E,k E O G,k E O I,k B A L,k B A O,k D J M,k D T K,k E I K,k F B K,k F E T,k F E G,k F I B,k L F R,k L G E,k D T R,k F E E,k J T T,k O A T,k O A R,k G K F,k G J M,k J D J,k B S B,k F Q T,k F L M,k I L I,k I L S,k E Q B,k D O E,k L G D,k F M B,k L A J,k G L I,k J T K,k I M R,k F T O,k I G I]), ([P D F L,P A B D],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k M S I,k O J T,k O K M,k O K O,k O K Q,k E M S,k M S G,k G O D,k E O F,k F L L,k O A Q,k D T K,k L G B,k G J L,k B J L]),
  ([P A B D],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A L,k A A Q,k A A R,k M K T,k M S I,k O K R,k B O R,k F M K,k M S G,k A I Q,k B O Q,k E A M,k E A Q,k I L E,k K A D,k K K I,k G S T,k D S Q,k A L M,k F A S,k L F R,k I T F,k D T S,k I L B,k E I L,k E F B,k G S J]), ([N L Q R,N D F L],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A L,k O K S,k F I B,k L F R,k D L I,k D L K,k I T D,k I T G,k E S A,k A T O,k F B M,k L G A,k D G M,k A T T,k F D F,k K G F,k A T L]),
  ([N K Q S,N D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k O K T,k B O R,k D I E,k E M S,k D K I,k F M K,k F L E,k L M O,k D L I,k D L J,k D L K,k D L L,k D L O,k G S T,k G T M,k B O Q,k I T G,k B G T,k B I E,k E O L,k I T F,k F B J,k J A E,k J A I,k J E Q,k A K S,k F A O,k J J G,k K L I,k F A B,k F D I,k F D O,k K K R,k L F B,k E M E,k L F I,k E S E,k I T D,k L A Q,k L B B,k E S R,k E J J,k I S J,k K K B,k A L M]), ([N D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k O K T,k O L A,k B O R,k E M S,k D L F,k F M K,k F L E,k L M O,k D L I,k D L K,k D L O,k D L Q,k G S T,k D F M,k B O Q,k D L E,k I T G,k B G T,k B I E,k J J B,k D F O,k I A G,k J A E,k J E L,k J E Q,k B A G,k L F B,k F B J,k F D O,k A S S,k F B E,k I A R,k L M G,k L F I,k G Q F,k E S E,k L A O,k A S E,k L O B,k L E J,k E S R]),
  ([N I K Q,N E G M,N G M O,P E G J,N G I K],[k A A G,k A A Q,k L O B,k F G R,k L M G]), ([P G M Q,N E M O,N I K R,N D L Q,N B L Q,P E G J,N F L Q,N E J K,P E G I,P K M R],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k O K S,k B S I,k A S T,k F D R,k L F A,k F D Q,k D L I,k F A J,k F A K,k B O K,k J L J,k G G I,k L L D,k J L K,k L B K,k G B M,k F A F,k D R I,k E O M,k O L D,k I B J,k J M F,k K K B,k B T B,k I Q L,k D L R,k F B J,k J Q T,k K L I,k D M F,k I D G,k I S J,k I Q K,k I J G,k G B R,k K M A,k L J B,k E L M,k L M F]),
  ([P I K Q,P D I K,N E J K,N D L Q,N B L Q],[k A A A,k A A G,k O K S,k I Q L,k G M L,k D M G,k F B J,k J O G]), ([P D I K,N E J K,N G I K,N D L Q,N B L Q],[k A A A,k A A B,k A A E,k A A G,k A A Q,k O K S,k O L F,k F G J,k F G R,k L M G,k G D J,k G M F,k D M G]),
  ([N E J K,N I K R,N F L Q,N D L Q,N B L Q,P E G I,N I K M],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k A S T,k D K I,k F K O,k D L I,k D L L,k D L O,k F A J,k F A M,k F A R,k L F B,k G G I,k D G M,k L M D,k O L G,k D G O,k J L T,k J A T,k B S S,k A T L,k F A B,k J F J,k F D F,k O L E,k L B I,k E S R,k E O D,k G Q T,k K L A,k L M G,k F B J]), ([N D I K,N K Q R,N J K Q,N I K R,N G I K,N M R S,N I K O,N I K M],[k A A B,k A A J,k A A K,k O K S,k F J B,k D L I,k D L K,k D L O,k G G O,k J B A,k J F J,k F D B,k F D R,k L B G,k L K E,k E T E]),
  ([N F I K,N B D I,N I K R,P G J R],[k A A M,k O K S,k E Q E,k K L T,k I B I,k D Q M]), ([N I K R,P E G I,N D L Q,N F L Q,N B L Q,N I K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A Q,k M S I,k O K S,k O L I,k B O R,k F L E,k L M O,k A A T,k D L I,k D L J,k D L K,k B O Q,k A Q B,k G I A,k G I K,k J L Q,k G G I,k J G L,k D M S,k L M G,k E G M,k F G K,k F G M,k F I M,k F G R,k F J B,k L M F,k B S O,k I R E,k G G O,k O L J,k I Q L,k A F A,k I B J,k D M B,k A D I,k D R E,k D R F,k J I J,k O L K,k D R K,k F M D,k A R A,k J M I,k K L S,k E R I,k D L S,k J A D,k I Q F]),
  ([P F I K,P D F K,N B L Q,P I K R,N K Q R,N D L Q,P I K Q],[k O K S,k K O I,k J M I,k I Q F,k D L S]), ([P D I K,P E G I,N B L Q,N D L Q,N F L Q,N I K M,N E I K],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k M S I,k O K S,k O L L,k E E T,k F A K,k F A J,k F L E,k L M O,k D L I,k D L K,k G M O,k A G G,k A Q B,k G G I,k D I D,k O L G,k D I E,k F A Q,k J L Q,k I Q L,k F J B,k A F A,k I B J,k G G O,k D M B,k A D I,k D R E,k J I J,k D R K,k F M D,k K L S,k J A D,k O L M,k E Q A,k K G J,k I B I,k D Q M])
]
private def rsT31 : List (List Lit × List Cid) := [
  ([P F G J,N E G J,N F I Q,P I J R,P E F I,P G J K],[k A A B,k A A G,k A A J,k A A M,k A A Q,k K G G,k D S G,k G F M,k L J M,k L K D,k E T L,k K M G]), ([P G J M,N E J M,N G I Q,P I M R,P D G I,N D L Q],[k A A G,k A A L,k A A Q,k A A R,k O K S,k F B T,k J O D,k L A R,k D M B,k G D E,k L K B,k L K D,k F D B,k L B R]),
  ([P I L T,P E F I,N D L Q,N B L Q,N D I K,P F G J,P F G K,P G M Q,N J K M,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k M S I,k O K S,k B T T,k D S G,k L M O,k D L I,k D L O,k D B B,k G F M,k G G J,k K G G,k K I B,k K I D,k K K B,k F J M,k F K A,k D Q Q,k E O M,k K K F,k L F D,k L B B,k F D O,k J E F,k J F J,k J F Q,k B S K,k I A R,k F J B,k I Q Q,k J M L,k I B S,k E Q M]), ([P E F I,N E G M,N J K M,N D L Q,N B L Q,P F G J,P F G K,P I M R,P I K R,N D I K,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k B Q K,k D S O,k D S G,k F A D,k F L E,k L M O,k A A T,k D L O,k J L G,k J L B,k O L S,k A I E,k D M R,k L J B,k L J M,k L J T,k L K B,k L K D,k L M G,k F A E,k K M G,k K M I,k K M J,k E T L,k E T T,k D Q Q,k E O M,k G E S,k I O Q,k L D B,k F J B,k F J F,k F K A,k F D R,k K M L,k L F D,k E Q M,k J F Q,k I B S,k I Q Q]),
  ([N G J K,N D F I,N F L R,N K R S,N J K M],[k A A A,k A A J,k O K S,k F J F,k E S R,k D L I,k K R B,k I S J]), ([P E G I,N I K M,N F L R,N D L R,N F L Q,N D L Q,N B L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k O L L,k F L F,k F K O,k L M O,k A A T,k D L I,k D L J,k D L K,k D L O,k B S F,k B I F,k L F B,k J L G,k A J F,k J S I,k G G L,k O L O,k B J L,k J A T,k J B A,k E O F,k D M R,k O L R,k E O B,k O L T,k E Q A,k G S J,k J S J,k D I D,k O M A,k D I E,k G E S,k K J J,k K L A,k E T E,k F L T,k L K E,k K L M,k F D R,k J F J]),
  ([N K M O,P A E G,N B L Q,P K M Q,N G K M,P E J O],[k A A J,k O K S,k E T Q,k D L K,k I D M,k J F S,k I Q S]), ([N I K M,N B L Q,N F L Q,P L S T,N F L R,N D L R,N D L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A R,k M S I,k O K S,k O L B,k O M B,k B O R,k F L F,k E M S,k F K O,k L M O,k D L K,k A Q F,k D R D,k E R T,k E S A,k E S E,k B O Q,k A Q D,k B I F,k E Q A,k B A O,k K K R,k G J F,k G Q F,k K J G,k K L E,k D L R,k L M G,k F L B,k G B Q,k G D D,k L F K,k L F L,k F D F,k O M D,k D F K,k L M F,k F D B,k I T R,k J I A,k F M D,k K L O,k K L S,k E S L,k J A D,k K S B,k I Q F,k D A R,k K O E,k E S Q]),
  ([N D F I,P D G I,N E G I,N B L Q,P F O Q,P E M O,N F I K,P G J K],[k A A G,k A A I,k A A Q,k O K S,k I S Q,k E S K,k D M B,k G D E,k I Q J,k L K D,k E S O]), ([N G K M,N E G I,N B L Q,N E F I,N F L Q,P I K M,N D L Q,P G K Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k M S I,k O K S,k B J K,k B M T,k A R S,k E E G,k E Q G,k E M S,k E O F,k L M O,k A A T,k D L O,k K A Q,k K L L,k L F B,k I R D,k J M E,k D M T,k E S R,k E T Q,k E T R,k D L R,k L F I,k L G L,k F D O,k I R G,k K K T,k A R F,k J F B,k E R R,k O M F,k G B R,k I Q E,k L K D,k E Q K]),
  ([N M O R,P G J M,N B L Q,P D G I,N D L Q,N D L R,P G K M,P I K R],[k A A I,k A A J,k A A K,k O K S,k O A Q,k F L F,k F M G,k D L K,k B S G,k J S L,k A Q D,k D M D,k J I A,k I Q J,k O L R]), ([N I Q R,P D F I,N D L Q,N B L Q,N E G I,N E F I],[k A A D,k A A M,k O K S,k E S O,k E Q K,k E M S,k I Q E,k J M B,k D L R]),
  ([P D F I,N E G I,N B L Q,N D L Q,N E F I],[k A A D,k A A G,k A A I,k A A M,k A A Q,k O K S,k O M J,k E Q G,k E S K,k E M S,k L K D,k G B R,k G J K,k D L R]), ([P I Q R,N D F I,P I K M,P F K Q],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A Q,k A A R,k M S I,k O K S,k D K R,k G S M,k G S Q,k D K I,k L I J,k L M O,k D L K,k D L L,k D L O,k L I K,k B E B,k B F A,k B F B,k I S O,k I T S,k J E A,k F B J,k F D I,k F D O,k J I Q,k L F B,k L F I,k E M E]),
  ([N J K M,N K M O,N F L Q,P I K M,N D F I],[k A A J,k A A R,k O K S,k F B E,k F L O,k D L K,k K L L,k I S O]), ([N K M O,P I K R,N F L Q,N E G I,N D F I,N D L M,P I K M],[k A A A,k A A D,k A A G,k A A J,k A A L,k A A M,k A A R,k M S I,k O K S,k O M M,k E M S,k D K I,k F M Q,k D L K,k D L L,k L F B,k J D I,k F D I,k I T S,k K L O,k E S L,k K K S,k L G F,k L I I,k F B M])
]
private def rsT32 : List (List Lit × List Cid) := [
  ([N E G I,N K Q R,P I K M,N B L Q,N D L Q,N D L R,N I L R,N E F I,N F L Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k O M K,k E M S,k F M K,k L M O,k D L J,k D L O,k A Q A,k B G T,k J D G,k K G Q,k A R T,k E S I,k E T S,k O M O,k O M G,k L E O,k L F I,k L G O,k B K T,k F D O,k O A Q,k O M I,k L G L,k J F B,k K K T]), ([N D F I,P F G J,N F L Q,N J K M,N K Q R,N F I K],[k A A A,k A A J,k O K S,k B D G,k D L I,k D L K,k I S J,k I S O,k E S R,k F B J,k K L A]),
  ([P B D F,P D F I,N E F I,N B L Q],[k A A G,k A A I,k A A Q,k I Q E,k E Q G,k E Q K,k G B R,k L K D]), ([P K M O,N K Q R,N D L Q,N E F I,N B L Q,N F L Q,P D G I,N G I Q,P I O R,P I K M,N I L R],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A R,k M S I,k O K S,k L G O,k L E O,k F L E,k D L J,k D L K,k D A J,k F M G,k F L O,k A Q B,k G I A,k K L L,k J I A,k A Q Q,k O L R,k E Q M,k E O B,k O M R,k O M S,k D L R,k D L T,k G J O,k J M L,k F J B]),
  ([N B D F,P D G I,N E F J,N K Q R,N D L Q,P F K M,P F J M],[k A A D,k A A E,k A A G,k A A M,k A A Q,k A A R,k O K S,k E M S,k D K I,k F M K,k D L R,k D L T,k D M A,k A Q A,k J M B,k J M M,k J M O,k F J J,k F L M,k J D K,k J D O,k E M T,k E Q R,k L S D,k L B Q,k L K D]), ([N K Q R,N E F I,N B L Q,P I K M,N F L Q,N D L Q,N I L R,N D L R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k M S I,k O K S,k O M Q,k B O S,k F L F,k D K I,k F M K,k L M O,k A A T,k D L I,k D L J,k D L K,k D L L,k A Q D,k A Q A,k B G T,k J L G,k A J F,k G I A,k J G L,k J D D,k J D G,k A Q Q,k D M S,k F I M,k F I F,k A Q T,k A G G,k O M T,k I R F,k E R I,k E R F,k F M M,k A R E,k L F G,k E R M,k E R A,k O O A,k I Q I,k O M S,k O M L,k O M M,k J B K,k K G S,k L F B,k D M G,k I S J,k F D I,k I Q M,k I T S,k I R I,k K L O,k A G J,k J F M,k J F O,k F D F,k F D K,k L B S,k L F D,k E F O,k E S S,k K G R]),
  ([P K Q R,P I K M],[k A A G,k A A Q,k A A R,k I A R,k L L I,k B S D]), ([P F G J,P G J K,P K M Q,P E F I,P I K M,N F I Q,N F L Q,P G J M],[k A A A,k A A B,k A A J,k A A M,k A A Q,k O K S,k K K Q,k K G G,k D S G,k D L I,k D L J,k G F M,k G G O,k G I A,k L J O,k O L Q,k L L A,k F A I]),
  ([P K M O,P E F I,N D L Q,N B L Q,N J K M,N I Q R,P I K M],[k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k B R S,k L G Q,k L F I,k A Q F,k D S G,k F L O,k F L E,k D L I,k D L J,k D L K,k B R Q,k F K K,k F M G,k O A Q,k L M K,k J O J,k A Q B,k J L G,k A J F,k G F O,k B S I,k J G Q,k J I A,k L B T,k F E L,k E O F,k O L R,k O L T,k E O B]), ([N I Q R,N J K M,N B L Q,P I K M,N F L Q,N D L Q,N D L R],[k A A B,k A A J,k A A K,k A A L,k A A M,k A A R,k O K S,k O O D,k D A B,k D S G,k F L O,k D L I,k D L K,k D L L,k O O B,k J L S,k A Q F,k J L B,k O O F,k J L G,k B A D,k D B O,k F I Q,k F D M,k D B L,k G G O,k K M Q,k E T E,k O O E,k D Q M,k E O D,k L B S,k F D F,k J E I,k J F S,k J M O,k I Q S,k E R F,k I D L]),
  ([P E F I,P A E F,N B L Q,P K M Q,P I K M,P G J O,P G J M,P I L T],[k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k M S I,k O K S,k F T R,k A Q F,k L M O,k D L I,k D L K,k K K G,k G G J,k L A F,k L A S,k F M D,k F D D,k L F I,k E R F,k J F S,k I D L,k I Q S]), ([N E F I,P L R S,N B L Q,P I K M,N F L Q,N D L Q],[k A A I,k A A Q,k O K S,k O O D,k E Q G,k D M L,k G S K,k G E F,k O O B]),
  ([P K M Q,P G J M,P E F I,P I K M,N B L Q,N F L Q,N D L Q,N D L R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A Q,k L F B,k D S G,k B L B,k O O G,k J L B,k L K D,k O O E,k D Q M,k E O D,k O O I]), ([P I L T,P G J Q,P E F I,P J K M,N D L M],[k A A J,k A A L,k A A M,k A A R,k O K S,k A Q F,k D S G,k E M M,k D L I,k G F M,k B T Q,k G G J,k K J T,k L A B,k E M T]),
  ([N G J K,N I L T,N E G J,N F I Q],[k A A A,k A A G,k A A M,k A A Q,k E T A,k E M T,k L K D,k B Q L,k K M G,k L J M,k E T L]), ([P G J M,P E F I,P I K M,N B L Q,N F L Q,N D L Q,N D L R],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k M S I,k O K S,k O O D,k O O K,k B R G,k A Q F,k D S G,k F M K,k D L I,k D L K,k D L L,k F L O,k G F K,k J L B,k A Q A,k J L G,k F E D,k J B T,k J D E,k J D I,k B Q G,k I A O,k E T K,k O O L,k L K D,k O O M,k K G O,k L B Q,k E O D,k F B M,k L B S,k L M D,k F D F,k J L T,k A T L])
]
private def rsT33 : List (List Lit × List Cid) := [
  ([P G J K,P I J M,P E F I,N F I Q,N G J M],[k A A B,k A A J,k A A M,k O K S,k E O B,k D L I,k G G O,k E T G,k O L Q,k B R B]), ([P J K M,N F I L,N B L Q,N J Q R,N G J Q,P J M Q,P I J M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k B J E,k I A L,k L E O,k K K E,k L F B,k F M K,k L M O,k D L L,k B K B,k F M Q,k F J R,k B T Q,k E O L,k L F G,k K G L,k B A R,k E R A,k D Q O,k E O G,k I B S,k L B A,k I Q R,k F D K,k J F R]),
  ([N F I L,N D L Q,N B L Q,P E F I,P I K M,N F L Q,N D L R],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k O O D,k B E M,k O O O,k B O S,k B E L,k A Q F,k D K I,k F M K,k L M O,k D L I,k D L K,k B I S,k E O B,k F J K,k O O Q,k F E M,k A I D,k F I F,k K J T,k B Q T,k J O I,k F J B,k I A O,k D M G,k J L Q,k O O R,k I O A,k I Q O,k B K T,k F B E,k F B G,k O O G,k E O F,k L F I,k B S I,k D A M,k F K G,k O L T,k J G A]), ([P L Q R],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k O L B,k D J I,k G F J,k G O D,k G S T,k L M J,k D K I,k F M K,k F L E,k L M O,k A A T,k D L I,k D L L,k D J G,k D M L,k A I D,k A Q B,k D M M,k G L R,k G E F,k O M E,k B O S,k O O J,k A Q F,k I O B,k I R B,k O O O,k O O S,k J L G,k F E J,k F J J,k O O Q,k G E J,k J O I,k L J F,k L K D,k O O M,k D M G,k O O G,k J G M,k I Q M,k L E O,k L F B,k F J O,k F M M,k F J R,k L M A,k K M O,k L F G,k J B O,k E T T,k K M I,k D Q O,k E O G,k L D A,k F D M,k J E E,k J F R,k J M M,k I Q R,k E R A,k I B S]),
  ([N G J K,P B D L,P I J M,N I L T,N K M Q],[k A A A,k A A E,k A A G,k A A J,k A A L,k A A Q,k A A R,k O K S,k O O T,k D K I,k F M K,k D L I,k L F R,k E T A,k F J F,k L M A,k G E B,k L J F,k J D E,k F J J]), ([N D L M,P E F I,P J K M],[k A A A,k A A E,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k O K S,k O O T,k B Q B,k L E K,k L E O,k L F B,k A Q F,k D S G,k D L I,k D L K,k D M K,k F E G,k L F R,k F M R,k J B T,k G G I,k J D D,k J D I,k G F M,k L G E,k F B M,k O Q A,k L J T,k K G O,k L A I,k E O D,k A T M,k L B I,k F D F]),
  ([P E F I,P J K M],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k M S I,k O K S,k O O T,k O Q B,k B Q B,k L E K,k L E O,k L F B,k A Q G,k D S G,k F M K,k A A T,k D L K,k F A S,k F E G,k F M Q,k G F K,k B T Q,k D M M,k A R D,k G F M,k I L I,k G E M,k G E A,k G E B,k I Q T,k O Q A,k K I S,k L E L,k L M A,k K G R,k F M B,k F E F,k D Q M,k E O D,k L G D,k I B I,k I E G,k B J D,k A B L,k L G A,k F S K,k F D F,k I R M,k J F I]), ([P I K R,P E J O,P D L M,P B D L,N F I J,P F I K,P K O R],[k A A E,k A A G,k A A J,k A A L,k A A Q,k A A R,k O K S,k O L B,k O O T,k F M K,k D L K,k K Q E,k L G D,k I O S,k J F I,k G E G,k J T B,k A L G,k D Q D,k A L E,k I G E,k D M G,k F S K,k I R M]),
  ([P G I K,P I K M],[k A A D,k A A E,k A A M,k A A R,k O K S,k O L B,k B R G,k E M S,k F M K,k G J F,k K G Q,k D L R,k G B T]), ([P F L M,N F Q R,P J K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A R,k M S I,k O K S,k O L B,k O O T,k O Q D,k B Q B,k L E O,k L F B,k F M K,k L F R,k B O T,k F M Q,k B G T,k B T Q,k F T A,k G B T,k G L K,k O Q F,k G L I,k A B A,k D L S,k L M A,k L E L,k D O F,k D S E,k F G T,k F M B,k A G O,k I E E,k L G D,k A F Q,k E Q B,k G E G,k J T B]),
  ([N K R S,P D L M,N E F I,N F I J,P M O Q,N G I K],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A R,k O K S,k O O T,k E O T,k F G T,k F M K,k L F R,k L G A,k B T Q,k D S E,k F D F,k I E E,k G E A,k L E L,k F M B,k L G D,k O Q E,k E Q B]), ([P D L M,P J K M],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A R,k M S I,k O K S,k O L B,k O Q D,k B Q B,k L E O,k L F B,k F M K,k B O T,k F M Q,k D F O,k A Q A,k O Q F,k A M G,k G L S,k O Q G,k K G S,k D Q R,k O Q I,k D F T,k L M A,k G O B,k G E B,k E R K,k I E B]),
  ([P J K M],[k A A A,k A A E,k A A J,k A A K,k A A L,k A A Q,k A A R,k M S I,k O K S,k O L B,k O O T,k O Q D,k O Q J,k L F B,k F M K,k D L K,k L F R,k D M K,k J D I,k A E S,k F B M,k L M A,k L M D,k G F D,k L F D,k K G S,k A T M,k E O T,k F D F,k L G A]), ([P I K M,P F I K,P L Q T],[k A A R,k O K S,k O L B,k O Q K,k F L O,k G K O,k K L L,k D L S,k G D B]),
  ([N G I K,N D F I,N F L Q,N I K M,N I K O],[k A A A,k A A B,k A A J,k A A K,k A A L,k O K S,k O O T,k F G K,k B J Q,k L F A,k D L O,k F I M,k L L D,k K Q G,k F D R,k J E A]), ([P B D F,P F I K,N I K O,P L Q T],[k A A A,k A A B,k A A D,k A A J,k A A K,k A A M,k O K S,k O L B,k O O T,k O Q L,k B O R,k G T Q,k E M S,k D L I,k D L K,k G D B,k B O Q,k D F B,k G B Q,k D F A,k O Q M,k G G I,k K K R,k E S A,k M A I,k L F L,k J D T,k F D F])
]
private def rsT34 : List (List Lit × List Cid) := [
  ([N E F I,P L R S,N I K O,P L Q T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A Q,k O K S,k O O T,k E Q B,k B O R,k G T Q,k E M S,k O Q L,k O Q O,k B O Q,k F J Q,k B A L,k D L R,k D L S,k G J F,k G J S,k G K L,k F G K,k F G M,k E O S,k L L D,k L M F,k L F T,k F M G,k F J L,k L A D]), ([N M O R,N I K O,P E F I],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k O K S,k O O T,k B O R,k F D R,k F K K,k F M G,k A Q F,k D S G,k D L I,k D L O,k B O Q,k G F K,k G G I,k K I A,k L A D,k D Q Q,k E O B,k I B I,k K G T,k G D I,k F J O,k J F F,k L G A]),
  ([N B D F,N I K R,P I K M,N F I K,N G L Q,P B D L,N K M O,N I K O,N F L Q,N I L T],[k A A B,k A A J,k A A K,k A A M,k A A R,k O K S,k O Q K,k O Q F,k E Q E,k D L K,k D L R,k F I Q,k F L O,k G J O,k D Q M,k E O D,k I B I,k L B I,k G D K,k F D F,k J F I]), ([P K R S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k O K S,k O O T,k O Q K,k B O R,k D G M,k L F A,k E M S,k D L F,k A A T,k D L I,k D L J,k D L K,k D L L,k F A S,k F E G,k F I B,k F L O,k B O Q,k D G O,k F D G,k L L R,k D L E,k D M M,k G I A,k A T B,k L G D,k D J K,k D M S,k G I O,k G I R,k D F F,k O Q Q,k A G A,k A Q F,k A R D,k G E I,k G E J,k I L I,k O Q R,k A S D,k G G I,k G E O,k L J T,k L K F,k L L D,k G G R,k F E B,k F I Q,k L J O,k O Q S,k G G O,k A E F,k G B O,k E T E,k G D K,k J F G,k J F I,k F A F,k F D F,k J Q T,k L B I,k D M F,k E J E,k G D G,k K L B,k K L T,k L L A,k E L J]),
  ([N I K O,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k O K S,k O O T,k O Q K,k O Q T,k E Q B,k L F A,k D S G,k A A T,k D L I,k D L K,k F E G,k L F R,k F L O,k D I D,k A Q F,k O Q R,k D M M,k G F M,k D D R,k F J F,k F E E,k L L D,k D D Q,k G G O,k B S B,k F E B,k E T L,k G E K,k G G K,k L G B,k F L R,k L K B,k K M E,k D Q M,k E O D,k I B I,k L B M,k G D K,k F D F,k J F I]), ([N F I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k O K S,k O L B,k O O T,k O Q K,k O Q T,k O R A,k F L F,k L F A,k F L E,k D L K,k F E G,k L F R,k L G D,k D S E,k F B M,k F J F,k F M B,k I E E,k D B O,k J G T,k L L D,k I O T,k I R A,k I R R,k O A Q,k G E G,k F S K,k L G B,k J T F,k A B L,k E Q A,k K J J,k I E G,k D Q M]),
  ([P I K O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k O K S,k O L B,k O O T,k O Q T,k O R B,k F L F,k E M S,k F L E,k D L K,k L F R,k L G D,k D S E,k F B M,k F M B,k I E E,k J G T,k I O T,k I R R,k G E G,k F S K,k J T F,k I G F,k K J G,k K J M,k A B S,k F G T,k D Q D,k J T B]), ([N G I K,N F I J,P G J M],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k M S I,k O K S,k O L B,k O O T,k O Q K,k O Q T,k O R B,k O R D,k F G J,k L F A,k D S G,k L M O,k D L K,k F G T,k L A D,k G F K,k K Q E,k F M D,k F M G,k E O T,k A M J,k O Q I,k L L D,k L G A,k G L S,k F G K,k F D F,k K R J,k O Q L,k J F I,k F L R,k J S A,k L M I]),
  ([N F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k O K S,k O L B,k O O T,k O Q K,k O Q T,k O R B,k O R D,k B O R,k B A J,k L F A,k D Q M,k E M S,k E O B,k F M K,k D L I,k D L K,k L F R,k F L O,k F L B,k B O Q,k O R E,k D S E,k F T Q,k G F A,k G G I,k G J F,k G Q G,k I E E,k E O S,k E O T,k D O E,k A K L,k D L R,k A E S,k L F T,k L G A,k A L E,k G B Q,k G B T,k O Q O,k F D F,k D M G,k L I R,k J D T,k J F I,k E S Q,k M A I,k A F L,k K O M,k I G D,k L M I,k F S K,k F D B,k F K R,k I R Q,k I R O,k J G E,k J F S,k F M G,k L L D]), ([P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k M S I,k O K S,k O L B,k O O T,k O Q T,k O R B,k O R D,k O R F,k B I Q,k B O R,k L F A,k F M K,k F L E,k D L I,k D L K,k L F R,k B B I,k G J O,k B O Q,k F J Q,k G G O,k D D R,k D S E,k D L R,k G G I,k D D Q,k I E E,k G B T,k G D A,k O Q O,k D R D,k E R T,k E S A,k E T L,k A E S,k L F T,k L G A,k K O T,k O D F,k B M D,k F D F,k A G Q,k I Q G,k K J K,k G F G,k F M G,k K R G,k L L D,k E T Q,k J F S,k I D M,k I E I,k I R O,k A B L,k F S K]),
  ([],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k M S I,k O K S,k O L B,k O O T,k O Q K,k O Q T,k O R B,k O R D,k O R F,k O R G,k L F A,k F M K,k F L E,k D L I,k D L J,k D L O,k F I B,k L F R,k D R T,k E S F,k F G J,k F G T,k D D R,k F J F,k I E D,k K Q E,k D D Q,k G G O,k G J O,k A M J,k O I D,k E T L,k D L R,k G L S,k A F R,k G B Q,k G B T,k G D A,k G D B,k G E G,k K O O,k J S S,k L M I,k F L R,k K R J,k F A K,k L L D,k F D R,k F M G,k J F J,k K J K,k D R E,k I B J,k I B O,k I R M,k I G E,k F S K])
]

private def rupStepsT : StepTree := .node (.node (.node (.node (.node (.leaf rsT0) (.leaf rsT1)) (.node (.leaf rsT2) (.leaf rsT3))) (.node (.node (.leaf rsT4) (.leaf rsT5)) (.node (.leaf rsT6) (.leaf rsT7)))) (.node (.node (.node (.leaf rsT8) (.leaf rsT9)) (.node (.leaf rsT10) (.leaf rsT11))) (.node (.node (.leaf rsT12) (.leaf rsT13)) (.node (.leaf rsT14) (.node (.leaf rsT15) (.leaf rsT16)))))) (.node (.node (.node (.node (.leaf rsT17) (.leaf rsT18)) (.node (.leaf rsT19) (.leaf rsT20))) (.node (.node (.leaf rsT21) (.leaf rsT22)) (.node (.leaf rsT23) (.node (.leaf rsT24) (.leaf rsT25))))) (.node (.node (.node (.leaf rsT26) (.leaf rsT27)) (.node (.leaf rsT28) (.leaf rsT29))) (.node (.node (.leaf rsT30) (.leaf rsT31)) (.node (.leaf rsT32) (.node (.leaf rsT33) (.leaf rsT34))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_T : checkProof initClausesT origSpecsT rupStepsT = true := rfl

private def spF0 : List (OrigSpec) := [
  .m3T A B D E, .m3F A B D F, .m1F A D F I, .m1F A D G I, .m3T A E F G, .m3F A M O Q, .m1T B D E G, .m3T B D E G,
  .m1T B D E J, .m1F B D F I, .m3F B D F I, .m2F B D F L, .m3F B D F L, .m3F B D I L, .m1F B E G I, .m2T D E F G,
  .m3T D E F G, .m1F D E F I, .m2F D E F I, .m2F D E F L, .m3F D E F L, .m2F D E F M, .m1F D E G I, .m2F D E G I,
  .m1F D E G J, .m3F D E G J, .m1F D E G L, .m1F D E I L, .m2F D E I L, .m1T D F G I, .m2F D F G I, .m3F D F G I
]
private def spF1 : List (OrigSpec) := [
  .m3T D F G I, .m2T D F G J, .m3T D F G J, .m3F D F G M, .m2T D F I J, .m1F D F I K, .m1F D F I L, .m2F D F I L,
  .m3F D F I L, .m3F D F I Q, .m2F D F L M, .m3F D F L M, .m2F D F L Q, .m3F D F L Q, .m2F D F M Q, .m1F D G I K,
  .m2F D G I K, .m3F D G I K, .m2F D G I L, .m3F D G I L, .m3F D I K M, .m2F D I L M, .m3F D I L M, .m2T D L M O,
  .m3F D L O Q, .m3F D M O Q, .m1T E F G I, .m1T E F G J, .m2T E F G J, .m3T E F G J, .m1T E F G K, .m2T E F G Q
]
private def spF2 : List (OrigSpec) := [
  .m3T E F G Q, .m2T E F I J, .m1F E F I L, .m2F E F I L, .m3F E F J L, .m3F E F L M, .m2T E G I J, .m3T E G I J,
  .m1T E G I K, .m2F E G I L, .m3F E G I L, .m1T E G I M, .m3T E G I M, .m3F E G J K, .m3T E G J K, .m3T E G J O,
  .m3F E G K L, .m3T E G K M, .m3T E G M O, .m1T E I J O, .m1F E I K L, .m3F E I K S, .m2T E I L Q, .m3T E I L Q,
  .m1T E I R S, .m2T E K R S, .m3T E K R S, .m3F E M O Q, .m1F F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K
]
private def spF3 : List (OrigSpec) := [
  .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I Q,
  .m1F F G J K, .m2F F G J K, .m3F F G J K, .m1F F G J M, .m3F F G J M, .m1F F G L M, .m2F F G L M, .m2F F I J L,
  .m1F F I K L, .m2T F I K O, .m1F F I K Q, .m2F F I L M, .m3F F I L M, .m2T F I L O, .m2T F I L Q, .m3T F I L Q,
  .m1F F I O R, .m3F F J K L, .m2F F J L M, .m3F F K O Q, .m2F F K O R, .m2T F K R S, .m3T F K R S, .m2T F L M Q
]
private def spF4 : List (OrigSpec) := [
  .m3F F L M Q, .m3T F L M Q, .m2F F L M T, .m3F F L M T, .m3F F L O Q, .m1F F M O Q, .m3F F M O Q, .m1T G I J K,
  .m2F G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J O, .m3T G I J O, .m1F G I K L, .m1T G I K L, .m3F G I K L,
  .m2T G I K O, .m3F G I K Q, .m3F G I K R, .m1T G I L M, .m2F G I L M, .m3F G I L M, .m3T G I L M, .m3T G I L O,
  .m2T G I M Q, .m3F G I O R, .m2T G I Q R, .m3T G I Q R, .m2F G J K L, .m3F G J K L, .m1F G J K M, .m1T G J K M
]
private def spF5 : List (OrigSpec) := [
  .m3T G J K M, .m1T G J K O, .m1F G J K R, .m1T G J L M, .m3T G J L M, .m1T G J M R, .m3T G J O Q, .m2T G J Q R,
  .m3T G J Q R, .m3F G K O Q, .m2T G K Q R, .m3T G K Q R, .m3T G K Q S, .m2T G K R S, .m2T G L Q R, .m2F G M O S,
  .m3F G M O S, .m2T G M Q R, .m3T G M Q R, .m2F G M Q S, .m3F G M Q S, .m2F I J K L, .m3F I J K L, .m1F I J K M,
  .m3F I J K M, .m1F I J K Q, .m3F I J K Q, .m1F I J L M, .m2F I J L M, .m2T I K L M, .m1F I K O Q, .m2T I K O Q
]
private def spF6 : List (OrigSpec) := [
  .m3F I K O Q, .m3T I K O S, .m2T I K Q R, .m3T I K Q R, .m2T I K R S, .m3T I K R S, .m1F I L M O, .m2T I L M O,
  .m3F I L M O, .m1F I L M Q, .m2T I L M Q, .m3F I L M Q, .m2F I L M T, .m3F I L M T, .m2T I L Q R, .m3T I L Q R,
  .m2T I L Q S, .m3T I L Q S, .m2T I M O Q, .m3F I M O Q, .m3T I O Q S, .m3F I O R T, .m2F I O S T, .m2F I Q R S,
  .m3F I Q R S, .m2F I R S T, .m2F J K L T, .m3F J K L T, .m3T J K O S, .m2T J K Q R, .m3T J K Q R, .m2T J K Q S
]
private def spF7 : List (OrigSpec) := [
  .m2T J K R S, .m3T J K R S, .m2F J L M T, .m3F J L M T, .m2T J L Q R, .m3F J M O Q, .m2F J M O S, .m3T J O Q S,
  .m3F J O Q T, .m2T J O R S, .m2F J O R T, .m3T K L M T, .m2T K L Q R, .m2T K L R S, .m3F K M O Q, .m3F K M O R,
  .m2F K M Q R, .m3F K M Q S, .m2F K M R S, .m2T K O Q R, .m2F K O Q T, .m3F K O Q T, .m1T K O R S, .m2T K O R S,
  .m3T K O R S, .m2F K Q R S, .m1F L M O Q, .m3F L M O Q, .m1F L M O R, .m1T L M Q R, .m1T L M Q T, .m1F L M R S
]
private def spF8 : List (OrigSpec) := [
  .m2F L M R S, .m3F L M R S, .m2F L M R T, .m3T L O Q S, .m2T L O R S, .m3F L O R T, .m2F L O S T, .m2F L Q R S,
  .m3F L Q R S, .m2F L R S T, .m2T M O Q S, .m3T M O Q S, .m1T M Q R S, .m2F M Q R S, .m2F M R S T, .m3F M R S T,
  .m2F O Q R S, .m3F O Q R S, .m1F O Q R T, .m2F O Q R T, .m2T O Q R T, .m1T O Q S T, .m2T O Q S T, .m3T O Q S T,
  .m1T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E O
]
private def spF9 : List (OrigSpec) := [
  .k5 A B D F G, .k5 A B D F I, .k5 A B D G J, .k5 A B D I J, .k5 A B D I K, .k5 A B E F G, .k5 A B E G J, .k5 A B E G K,
  .k5 A B E I J, .k5 A B E J K, .k5 A B F I J, .k5 A B G I J, .k5 A B G J O, .k5 A D E G J, .k5 A D E G K, .k5 A D E I J,
  .k5 A D E J K, .k5 A D F G J, .k5 A D F I J, .k5 A D F J O, .k5 A D F L O, .k5 A D G K O, .k5 A E F G J, .k5 A E F I J,
  .k5 A E F K O, .k5 A E F R S, .k5 A E G J K, .k5 A E G J O, .k5 A E G L O, .k5 A E G Q R, .k5 A F G J O, .k5 A F I K O
]
private def spF10 : List (OrigSpec) := [
  .k5 A G I L O, .k5 A G J Q R, .k5 A G J R S, .k5 A J K R S, .k5 A M O Q T, .k5 B D E F G, .k5 B D E F J, .k5 B D E G J,
  .k5 B D E G K, .k5 B D E G O, .k5 B D E G Q, .k5 B D E I J, .k5 B D E I O, .k5 B D E J K, .k5 B D E J O, .k5 B D E K O,
  .k5 B D E L M, .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q, .k5 B D F G J, .k5 B D F G K, .k5 B D F G O, .k5 B D F I J,
  .k5 B D F I O, .k5 B D F J O, .k5 B D F K O, .k5 B D F M O, .k5 B D G I J, .k5 B D G J K, .k5 B D G K O, .k5 B D G L O
]
private def spF11 : List (OrigSpec) := [
  .k5 B D I J M, .k5 B D I J O, .k5 B D I K O, .k5 B D J K O, .k5 B D J K R, .k5 B D L M Q, .k5 B E F G J, .k5 B E F G K,
  .k5 B E F K O, .k5 B E G I J, .k5 B E G J K, .k5 B E G J O, .k5 B E G K O, .k5 B E G Q R, .k5 B E I K O, .k5 B E I L O,
  .k5 B E J K O, .k5 B E M Q R, .k5 B F G I J, .k5 B F G K O, .k5 B F G Q R, .k5 B F I L O, .k5 B G I L O, .k5 B G J Q R,
  .k5 B G J R S, .k5 B G K R S, .k5 B J K Q R, .k5 B J K R S, .k5 D F G I J, .k5 D F G J K, .k5 D F G J O, .k5 D F G K O
]
private def spF12 : List (OrigSpec) := [
  .k5 D F G M O, .k5 D F G M Q, .k5 D F I J M, .k5 D F I J O, .k5 D F I K O, .k5 D F I L O, .k5 D F I M O, .k5 D F J K O,
  .k5 D F J L O, .k5 D F K O S, .k5 D F K Q R, .k5 D F L M Q, .k5 D F M Q R, .k5 D F O R S, .k5 D G I K O, .k5 D G I L O,
  .k5 D G I M Q, .k5 D G J M Q, .k5 D G L M Q, .k5 D G M Q R, .k5 D I K Q R, .k5 D I L O Q, .k5 D I L Q R, .k5 D I M Q R,
  .k5 D J K R S, .k5 D L M Q R, .k5 D M O Q S, .k5 E F G I J, .k5 E F G J K, .k5 E F G J O, .k5 E F G J Q, .k5 E F G K O
]
private def spF13 : List (OrigSpec) := [
  .k5 E F G K Q, .k5 E F G L Q, .k5 E F G M O, .k5 E F G M Q, .k5 E F G M S, .k5 E F G Q R, .k5 E F G R S, .k5 E F I J M,
  .k5 E F I J O, .k5 E F I K O, .k5 E F I L M, .k5 E F I L O, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K O, .k5 E F J K Q,
  .k5 E F J K R, .k5 E F J M O, .k5 E F J M R, .k5 E F J Q R, .k5 E F J R S, .k5 E F K O S, .k5 E F K Q R, .k5 E F K R S,
  .k5 E F L M O, .k5 E F L M Q, .k5 E F L O Q, .k5 E F M Q R, .k5 E G I J M, .k5 E G I J O, .k5 E G I J S, .k5 E G I K M
]
private def spF14 : List (OrigSpec) := [
  .k5 E G I K O, .k5 E G I L O, .k5 E G I M Q, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K M, .k5 E G J K O, .k5 E G J K Q,
  .k5 E G J K R, .k5 E G J M O, .k5 E G J M Q, .k5 E G J M S, .k5 E G J O Q, .k5 E G J Q R, .k5 E G J R S, .k5 E G K O S,
  .k5 E G K Q R, .k5 E G K R S, .k5 E G M Q R, .k5 E G O Q R, .k5 E I J Q R, .k5 E I K O S, .k5 E I K Q R, .k5 E I L M O,
  .k5 E I L M Q, .k5 E I L Q R, .k5 E I M Q R, .k5 E I O Q R, .k5 E J K Q R, .k5 E J K R S, .k5 E J L M O, .k5 E J M Q R
]
private def spF15 : List (OrigSpec) := [
  .k5 E J O Q R, .k5 E J O Q S, .k5 E J O R S, .k5 E K L M Q, .k5 E K M Q R, .k5 E K O Q R, .k5 E K O R S, .k5 E L M Q R,
  .k5 E M O Q S, .k5 F I K O S, .k5 F I K Q R, .k5 F I L M O, .k5 F I L M Q, .k5 F I L O Q, .k5 F I L Q R, .k5 F I L Q S,
  .k5 F I M Q R, .k5 F J K Q R, .k5 F J K R S, .k5 F J L M O, .k5 F J L M Q, .k5 F J M Q R, .k5 F J O Q S, .k5 F K L M Q,
  .k5 F L M Q R, .k5 F L O Q S, .k5 G I J M O, .k5 G I J M Q, .k5 G I J Q R, .k5 G I J Q S, .k5 G I J R S, .k5 G I K M O
]
private def spF16 : List (OrigSpec) := [
  .k5 G I K M Q, .k5 G I K O S, .k5 G I K Q R, .k5 G I K R S, .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L O Q,
  .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I M Q R, .k5 G I O Q R, .k5 G I O R S, .k5 G J K Q R, .k5 G J K R S,
  .k5 G J L M O, .k5 G J M Q R, .k5 G J O Q R, .k5 G J O Q S, .k5 G J O R S, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R,
  .k5 G K L M T, .k5 G K L Q R, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O R S, .k5 G L M Q R, .k5 I K L M Q, .k5 I K L M T
]
private def spF17 : List (OrigSpec) := [
  .k5 I K M Q R, .k5 I K O Q S, .k5 I K O R S, .k5 I L M Q R, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L Q R T,
  .k5 I M Q R T, .k5 J K M Q R, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O R S, .k5 J M Q R T, .k5 K L M O Q, .k5 K L M Q R,
  .k5 K M O Q T, .k5 K M Q R T, .k6 A B D F I L, .k6 A B D F I Q, .k6 A B D F I T, .k6 A B D F K L, .k6 A B D F L M, .k6 A B D F L T,
  .k6 A B D F M T, .k6 A B D G I L, .k6 A B D G L M, .k6 A B D I L M, .k6 A B D I L T, .k6 A B D I M T, .k6 A B D L M T, .k6 A B E I L T
]
private def spF18 : List (OrigSpec) := [
  .k6 A B F L M T, .k6 A B I L M T, .k6 A D E F L M, .k6 A D E G K L, .k6 A D E K L T, .k6 A D F I K L, .k6 A D F I L T, .k6 A D F J K L,
  .k6 A D F L M T, .k6 A D I K Q T, .k6 A D I L M T, .k6 A D L M S T, .k6 A E F I K L, .k6 A E F I L T, .k6 A E F L M T, .k6 A E G I K L,
  .k6 A E G O S T, .k6 A F G I L T, .k6 A F G K L T, .k6 A F I L M T, .k6 A I J L M T, .k6 A I L M S T, .k6 A L M Q S T, .k6 A L M R S T,
  .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D F I K L, .k6 B D F I L M, .k6 B D F I L T, .k6 B D F L M T, .k6 B D G I K L, .k6 B D I K Q T
]
private def spF19 : List (OrigSpec) := [
  .k6 B D I L M T, .k6 B E G I K L, .k6 B E G I L M, .k6 B E G I L T, .k6 B E G J K L, .k6 B E I L M T, .k6 B F G I L T, .k6 B F I L M T,
  .k6 B L M Q S T, .k6 B L M R S T, .k6 B L Q R S T, .k6 B M Q R S T, .k6 D E F I K L, .k6 D E F I L M, .k6 D E F I L T, .k6 D E F J K L,
  .k6 D E F J L T, .k6 D E F K L T, .k6 D E F L M T, .k6 D E F L O Q, .k6 D E F L O R, .k6 D E F L Q T, .k6 D E F L S T, .k6 D E F M S T,
  .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L T, .k6 D E G J K L, .k6 D E G J L T, .k6 D E G J M T, .k6 D E G J R T, .k6 D E G K L T
]
private def spF20 : List (OrigSpec) := [
  .k6 D E G L M T, .k6 D E G M Q S, .k6 D E I J K L, .k6 D E I K L T, .k6 D E I K Q T, .k6 D E I L M T, .k6 D E I M Q S, .k6 D E L M Q S,
  .k6 D E L M S T, .k6 D E M Q S T, .k6 D F G I K L, .k6 D F G I L M, .k6 D F G I L T, .k6 D F G J K L, .k6 D F G K L T, .k6 D F G L M T,
  .k6 D F G Q S T, .k6 D F I J K L, .k6 D F I K Q T, .k6 D F I L M T, .k6 D F I M Q S, .k6 D F J K L T, .k6 D F L M Q S, .k6 D F L M S T,
  .k6 D F L O R T, .k6 D F M Q S T, .k6 D G I K L T, .k6 D G I L M T, .k6 D I J K L T, .k6 D I L M S T, .k6 D I M Q S T, .k6 D L M O S T
]
private def spF21 : List (OrigSpec) := [
  .k6 D L M Q S T, .k6 D L M R S T, .k6 D L Q R S T, .k6 D M Q R S T, .k6 E F I L M T, .k6 E F L O R T, .k6 E G I L M T, .k6 E G J K L T,
  .k6 E G J M Q S, .k6 E G K O S T, .k6 E I J K L T, .k6 E L M Q S T, .k6 E L Q R S T, .k6 E M Q R S T, .k6 F G I K L T, .k6 F G I K Q T,
  .k6 F G I L M T, .k6 F G I M Q S, .k6 F G I O Q T, .k6 F G I R S T, .k6 F G J K L T, .k6 F G J O S T, .k6 F G K O R T, .k6 F G L M S T,
  .k6 F G L O R T, .k6 F G L R S T, .k6 F G M Q S T, .k6 F G M R S T, .k6 F I J K L T, .k6 F I J L M T, .k6 F I L M S T, .k6 F I M Q S T
]
private def spF22 : List (OrigSpec) := [
  .k6 F I Q R S T, .k6 F J L M S T, .k6 F K Q R S T, .k6 F L M O S T, .k6 F L M Q S T, .k6 F L M R S T, .k6 F L Q R S T, .k6 F M Q R S T,
  .k6 G J M Q S T, .k6 G K M Q S T, .k6 G K Q R S T, .k6 G L M Q S T, .k6 G L Q R S T, .k6 G M Q R S T, .k6 I J K L R S, .k6 I J K L S T,
  .k6 I J K O Q T, .k6 I J K O R T, .k6 I J K Q R S, .k6 I J L M S T, .k6 I J L O Q T, .k6 I J L O R T, .k6 I J L R S T, .k6 I J M O S T,
  .k6 I J M Q S T, .k6 I J M R S T, .k6 I J Q R S T, .k6 I K M Q S T, .k6 I K Q R S T, .k6 I L M R S T, .k6 I M Q R S T, .k6 I O Q R S T
]
private def spF23 : List (OrigSpec) := [
  .k6 J M Q R S T, .k6 J O Q R S T, .k6 K M Q R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G D F B E, .j44 A I B D E F,
  .j44 A I B F E G, .j44 A I D F B E, .j44 A I D F B G, .j44 A I D F E G, .j35 A I D B E F, .j35 A I F B D G, .j35 A I F D E G, .j44 A J B I E G,
  .j44 A J D I B E, .j44 A J D I E G, .j44 A J F I B D, .j44 A J F I E G, .j35 A J I B D F, .j44 A K D E G J, .j44 A L B D J K, .j35 A L D E F I,
  .j35 A L D G J K, .j35 A L I D E J, .j35 A L I D F K, .j44 A M F G B E, .j35 A M L B D F, .j35 A M L B D G, .j35 A M L B D I, .j35 A M L D F I
]
private def spF24 : List (OrigSpec) := [
  .j35 A O M B D F, .j35 A O M I J K, .j44 A Q L M F G, .j35 A Q L D F G, .j35 A Q L I J K, .j35 A Q M B D F, .j35 A Q M B D L, .j35 A Q M B F I,
  .j35 A Q M B F L, .j35 A Q M B G K, .j35 A Q M D F K, .j35 A Q M D F L, .j35 A Q M E F K, .j44 B I D F E G, .j44 B J D I E F, .j44 B J D I E G,
  .j44 B J F I E G, .j44 B K D F E G, .j44 B L D E J K, .j35 B L D E F I, .j35 B L D E G I, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D F G I,
  .j35 B L D G I K, .j35 B L D G J K, .j35 B L F E G K, .j44 B M D I E G, .j44 B M F G E J, .j35 B M L E J K, .j44 B O F I J K, .j44 B O I L E G
]
private def spF25 : List (OrigSpec) := [
  .j44 B Q D L E G, .j44 B Q L M F G, .j35 B Q L I J K, .j35 B Q M D F I, .j35 B Q M D F L, .j35 B Q M D I K, .j35 B Q M E F I, .j35 B Q M E G I,
  .j35 B Q M F I K, .j44 D J F I E G, .j44 D K F I E G, .j44 D K F I E J, .j44 D L F G E I, .j44 D L F G J K, .j35 D L F E G I, .j35 D L F E G K,
  .j35 D L F E I K, .j35 D L F E J K, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G K,
  .j44 D M F G E J, .j44 D M F G E K, .j44 D M F I E G, .j44 D M F I E J, .j44 D M F L E G, .j44 D M F L E I, .j44 D M F L E J, .j44 D M I J E F
]
private def spF26 : List (OrigSpec) := [
  .j44 D M I J E G, .j44 D M I L E G, .j44 D M I L G J, .j35 D M F E I L, .j35 D M I E G J, .j35 D M I F G J, .j35 D M L E F J, .j35 D M L E G I,
  .j35 D M L E G J, .j35 D M L E J K, .j35 D M L F G I, .j35 D M L I J K, .j44 D O F I E J, .j44 D O F K E J, .j44 D O F L E J, .j44 D O F L E K,
  .j44 D O F L J K, .j44 D O F M J K, .j44 D O G I E J, .j44 D O G L J K, .j44 D O I K E J, .j44 D O I L E J, .j44 D O I L E K, .j44 D O L M E J,
  .j35 D O L E G K, .j35 D O M E F J, .j35 D O M E G J, .j35 D O M E G K, .j35 D O M E J K, .j35 D O M F G J, .j35 D O M I J K, .j44 D Q F L E G
]
private def spF27 : List (OrigSpec) := [
  .j44 D Q F L G J, .j44 D Q F L G K, .j44 D Q F L J K, .j44 D Q F M G K, .j44 D Q I L E G, .j44 D Q I L E O, .j44 D Q I L F G, .j44 D Q I L F K,
  .j44 D Q I L G K, .j44 D Q L M E G, .j44 D Q L M E L, .j44 D Q L M F G, .j44 D Q L M F J, .j35 D Q L E J K, .j35 D Q L I J K, .j35 D Q M E F I,
  .j35 D Q M E F L, .j35 D Q M E G K, .j35 D Q M E I K, .j35 D Q M E J K, .j35 D Q M F G I, .j35 D Q M F G K, .j35 D Q M F I K, .j35 D Q M F K O,
  .j35 D Q M F L O, .j35 D Q M G I K, .j35 D Q M G K O, .j35 D Q M I J K, .j35 D Q M I K O, .j44 D R F Q G I, .j44 D R L Q E F, .j44 D R L Q E I
]
private def spF28 : List (OrigSpec) := [
  .j44 D R L Q E K, .j44 D R L Q F G, .j44 D R L Q F I, .j44 D R L Q F J, .j44 D R L Q F K, .j44 D R L Q G K, .j44 E K F G G J, .j44 E K F I G J,
  .j44 E K G I I J, .j44 E L F G G I, .j35 E L F G J K, .j35 E L F I J K, .j35 E L I G J K, .j44 E M F G J K, .j44 E M F I G J, .j44 E M F I G K,
  .j44 E M F L G J, .j44 E M F L J K, .j44 E M G I J K, .j35 E M L G J K, .j44 E O F I G J, .j44 E O F J G K, .j44 E O F K G J, .j44 E O F L G J,
  .j44 E O F L G K, .j44 E O F L J K, .j44 E O F M J K, .j44 E O G I J K, .j44 E O I K G J, .j44 E O I L G K, .j44 E O L M G J, .j35 E O M G J K
]
private def spF29 : List (OrigSpec) := [
  .j44 E Q F G M O, .j44 E Q F K G O, .j44 E Q F L J O, .j44 E Q I L G O, .j44 E Q I L J K, .j44 E Q I L J O, .j44 E Q L M G J, .j44 E Q L M I O,
  .j44 E Q L M J O, .j44 E Q L M K O, .j35 E Q L G J O, .j35 E Q M G J K, .j44 E T O Q K L, .j35 F L I G J K, .j35 F L K G J K, .j44 F M I L G J,
  .j35 F M I G J K, .j35 F M L G I K, .j35 F M L G I L, .j35 F M L G J K, .j44 F O I K G J, .j44 F O I L G J, .j44 F O I L G K, .j44 F O I M J K,
  .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M J K, .j35 F O L G J K, .j35 F O M G J K, .j35 F O M I J K, .j44 F Q I L G J, .j44 F Q I L G K
]
private def spF30 : List (OrigSpec) := [
  .j44 F Q I L G O, .j44 F Q I L J K, .j44 F Q I L J O, .j44 F Q I L K O, .j44 F Q I L L O, .j44 F Q I L M O, .j44 F Q I M G J, .j44 F Q I M G K,
  .j44 F Q L M G I, .j44 F Q L M G J, .j44 F Q L M G K, .j44 F Q L M I J, .j44 F Q L M I K, .j44 F Q L M I O, .j44 F Q L M J O, .j35 F Q L I J K,
  .j35 F Q L I K O, .j35 F Q L I L M, .j35 F Q M G I K, .j35 F Q M G K O, .j35 F Q M G L O, .j35 F Q M I J K, .j44 F R K Q G J, .j44 F R L M G K,
  .j44 F R L M I K, .j44 F R L Q G I, .j44 F R L Q G J, .j44 F R L Q G K, .j44 F R L Q I J, .j44 F R L Q I K, .j44 F R L Q I O, .j44 F R L Q J O
]
private def spF31 : List (OrigSpec) := [
  .j44 F R L Q K O, .j44 F S K O I J, .j44 F S O Q I J, .j35 F S L G K O, .j35 F S M G J K, .j35 F T I G K L, .j35 F T I J L M, .j35 F T I M Q S,
  .j35 F T L G I L, .j35 F T L M Q S, .j35 F T M I L M, .j35 F T M I R S, .j35 F T M L O Q, .j35 F T M L O R, .j35 F T M Q R S, .j44 G M I L J K,
  .j44 G O I L J K, .j44 G O L M J K, .j44 G Q I L J K, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I L L O, .j44 G Q I L M O,
  .j44 G Q I M J K, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q L M J K, .j44 G Q L M J O, .j44 G Q L M K O, .j44 G R I Q J O, .j44 G R M Q J K
]
private def spF32 : List (OrigSpec) := [
  .j44 G S I Q Q R, .j44 G S I R J K, .j44 G S L M Q R, .j44 G T L M R S, .j44 G T O Q K L, .j44 I O L M J K, .j35 I O L J K M, .j44 I Q L M J K,
  .j44 I Q L M J O, .j44 I Q L M K O, .j44 I Q L O J K, .j35 I Q L J K L, .j35 I Q L J K O, .j35 I Q L J L O, .j44 I R L M J K, .j44 I R L M K O,
  .j44 I R L Q J K, .j44 I R L Q J O, .j44 I R L Q K O, .j44 I R M Q J K, .j44 I R M Q J O, .j44 I R M Q K O, .j35 I R L J K L, .j44 I S L M Q R,
  .j44 I S L Q J K, .j44 I T L M R S, .j44 I T O Q L M, .j44 I T O R R S, .j44 I T O S L M, .j35 I T L J K L, .j35 I T L M Q S, .j35 I T L Q R S
]
private def spF33 : List (OrigSpec) := [
  .j35 I T R M Q S, .j35 I T S M Q S, .j44 J Q K M M O, .j44 J S L M Q R, .j44 J S O Q Q R, .j44 J T L M R S, .j44 J T O Q K L, .j44 J T O Q R S,
  .j44 J T O S K L, .j44 K S L M Q R, .j44 K S L Q M O, .j44 K S L Q Q R, .j44 K S O Q Q R, .j44 K T L M O Q, .j44 K T L M O R, .j44 K T L M O S,
  .j44 K T L M Q R, .j44 K T L M R S, .j44 K T O Q Q R, .j35 K T L M Q S, .j35 K T L Q R S, .j35 L T M Q R S, .j35 L T S M Q S, .j44 M S O Q Q R,
  .j44 M S O R Q R, .j44 M T O Q R S, .j35 M T S Q R S, .j35 O T Q Q R S, .j35 O T R Q R S, .j35 O T S Q R S
]

private def origSpecsF : SpecTree := .node (.node (.node (.node (.node (.leaf spF0) (.leaf spF1)) (.node (.leaf spF2) (.leaf spF3))) (.node (.node (.leaf spF4) (.leaf spF5)) (.node (.leaf spF6) (.leaf spF7)))) (.node (.node (.node (.leaf spF8) (.leaf spF9)) (.node (.leaf spF10) (.leaf spF11))) (.node (.node (.leaf spF12) (.leaf spF13)) (.node (.leaf spF14) (.node (.leaf spF15) (.leaf spF16)))))) (.node (.node (.node (.node (.leaf spF17) (.leaf spF18)) (.node (.leaf spF19) (.leaf spF20))) (.node (.node (.leaf spF21) (.leaf spF22)) (.node (.leaf spF23) (.leaf spF24)))) (.node (.node (.node (.leaf spF25) (.leaf spF26)) (.node (.leaf spF27) (.leaf spF28))) (.node (.node (.leaf spF29) (.leaf spF30)) (.node (.leaf spF31) (.node (.leaf spF32) (.leaf spF33))))))

private def rsF0 : List (List Lit × List Cid) := [
  ([P K L T,N F I O,N I L M,N L M Q,P D E K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k B T M,k D B E,k D Q M,k F D O,k B T B,k D D Q,k A K E,k B B S,k B G E,k B M L,k D G D,k B B T,k D A J,k D J Q,k D O Q,k B A K,k B O I,k F B E,k F B I,k D E K,k D D A,k F B J,k E M D,k B Q S,k B E O,k D K K]), ([P G J O,N K Q R,N F L M,N L M Q,P G I L,N K M O,N I K O,P O Q T,P F I L,N G Q R,N D L M,P E G K,N B F G,N E L M,N G L M],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A Q,k B L L,k B K D,k F A M,k B K A,k D D Q,k B B S,k E J L,k E R I,k B S T,k D E D,k B A K,k E I G,k E M Q,k E Q J,k B D O,k B G G,k B I D,k E J J,k D F A,k D F G,k B F O,k B L D,k E T I,k E R M,k F D R,k D B A,k B R B,k D G R]),
  ([P L M R,N E L M,N K M O,P O Q T,N L M Q,N G L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A R,k B B S,k B G E,k B M L,k B B O,k B B T,k D E D,k D I G,k D J J,k D M T,k D R E,k D S O,k B A K,k B T M,k D B E,k F B G,k E Q I,k F B E,k D B M,k D E K,k E O G,k E R O,k E O J,k F A O,k F B J,k B G M,k B G R,k B M R,k D L A,k F F Q,k E R K,k F F D,k A O L,k A S Q,k B R S,k B T T,k D B Q,k A O K,k A S O,k D J R,k B O E,k B S D,k B Q B,k E B A,k E D T,k E R L,k E J M,k F F R,k B F Q,k D D A,k E R J,k E R Q,k F B I,k B R O,k B I J,k B L B,k D K L,k D F A,k B D L]), ([P F I L,P J O Q,P L M S,N L M Q,N G J Q,P E G J,P D E J,N K Q R,N L M R,P J O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A Q,k D E R,k B G E,k F F K,k D Q Q,k F B G,k F B I,k F B Q,k B S M,k B T T,k D B Q,k A S O,k E E T,k D J R,k D K L,k B F T,k D A M,k D M G,k B Q B,k B D L,k E A I,k E R L,k E R Q,k D G L,k B L B,k E J M,k D F A,k B I J]),
  ([P E G J,N K Q R,P O Q T,P L M S,N L M Q,N L M R,N E L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k B T G,k E O F,k A Q F,k B B S,k D E F,k B G E,k F F K,k B M Q,k B B T,k B A M,k D S B,k E M Q,k B S Q,k D A B,k D B S,k D D A,k D D D,k E O I,k B G Q,k F F T,k B T L,k E O O,k E R A,k D I E,k D M O,k D B Q,k E A J,k E F A,k E F D,k E Q T,k B E Q,k B O Q,k E M E,k D R S,k D D L]), ([N F I L,P F G J,N K Q R,N E G J,P F K L],[k A A A,k A A G,k A A L,k A A Q,k A J S,k E Q Q,k B T K,k B R O,k A Q J,k D S K]),
  ([P J O Q,N E G J,P L M S,N L M Q,N K Q R,N L M R,N G L M,N E L M],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k A A Q,k D D O,k F A M,k E O I,k D A G,k F F K,k B M O,k B G Q,k F G B,k D Q Q,k F B G,k F B Q,k B S M,k A S O,k E E T,k B R O,k D M G,k E R J]), ([N D F L,P K Q T,N K Q R,N I K O,P D E I,P D E G,P G I L],[k A A A,k A A B,k A A D,k A A M,k E E Q,k A Q F,k B M L,k B Q S,k A Q E,k D O R,k E E S,k B S F]),
  ([N F I K,P A B D,N L M Q,P L M S,N F G J,P F I L,P F G Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k D E R,k B B S,k B F F,k F F K,k B B T,k D E D,k D Q Q,k B A K,k F B E,k D E K,k F B J,k B L D,k B O J,k D F A,k E A G,k B I D,k D G L,k E J L]), ([P F I K,N F L M,N K Q R,N L M R,P D E G,N L M Q],[k A A D,k A A E,k A A M,k E S I,k E R M,k D D Q,k B M L,k A R A,k D B A,k E R I,k D K I,k B R B]),
  ([P F I L,P E J O,P L M S,N L M Q,N K Q R,N L M R,P D E G,P G J R,P D E I,P O Q T,N G L M],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B M A,k D D O,k B B S,k D E F,k A D K,k F F K,k B B T,k B A M,k D L I,k D Q Q,k E O I,k D B D,k F B E,k D D A,k D E K,k B A E,k F A O,k F B J,k B A D,k B M R,k F G E,k D M G,k E Q J,k E S G,k F G G,k B F F,k A O K,k B O J,k B O E,k E A G,k F G F,k D G L,k B D O,k E I G]), ([N K Q R,P L M S,N L M Q,N I M Q,P F G L,N L M R,P O Q T,N E L M],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k B T G,k F G A,k D D F,k B B S,k D E F,k F F K,k A G F,k B G G,k B B T,k B A M,k D Q G,k B G L,k F G D,k A T G,k B R M,k B S S,k A T J,k B R Q,k F G I,k A J B,k B T L,k E Q E,k D M O,k B M M,k E F E,k E T S,k B R S,k D E K,k E Q R,k F A E,k B M R]),
  ([N F G J,P D F I,P F I T,N F K O,N A I L,N G L M,N L M Q,N D F G,N A F G],[k A A E,k A A G,k A A J,k A A K,k B E T,k B I D,k B K Q,k D A G,k B B S,k D F D,k F A M,k E A K,k B D O,k B S T,k E G O]), ([N F I L,P F I T,N D F J,N J K O,N I K O,P K L T,N F K O,N G L M,N L M Q,N D F G,N A F G,P L M S],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A L,k A A Q,k B L G,k B T M,k D D O,k A S L,k D A G,k B L E,k B T O,k A K J,k A R I,k F F K,k A S K,k A J S,k D T D,k D I E,k D Q T,k F G K,k D B S,k D Q D,k E Q D,k B R F,k D D A,k D K M,k E R A,k B D L,k B I J,k D F D]),
  ([P L M S,P F G L,P O R T,N I M Q,N L M Q,P O Q T,N K M O,P D E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A Q F,k D A G,k D D F,k D D Q,k D E R,k B B S,k B G E,k B M L,k F F K,k B B T,k D E D,k D L I,k D Q G,k D S B,k B A K,k F F S,k D A D,k F G J,k B A B,k D R A,k D R K,k D S M,k F E M,k F F D,k D R T,k B M S,k A K L,k A Q S,k A S L,k D J T,k D O K,k D O Q,k D Q M,k F D O,k D I A,k D L Q,k E T E,k A S K,k B F I,k B G L,k B Q S,k D J S,k D L B,k B O Q,k B J Q,k D M E,k F G L,k D G O,k D Q Q,k B O I,k B S G,k D B D,k F B I,k D F R,k D J B,k D D A,k B E F,k E M F]), ([P E G J,P G J O,P L M T,N L M O,N F L O,N E F J],[k A A J,k E M G,k A F M,k B G F,k E Q J,k D K A])
]
private def rsF1 : List (List Lit × List Cid) := [
  ([P I K Q,N A D F,N E G J,N B D L,P G I L,N I K O,P F I K,P K Q T],[k A A D,k A A J,k A A M,k D M A,k A G F,k B M L,k B G L,k D O R,k D L D,k B Q S,k B J Q,k E D D,k D T J,k B E F]), ([N I L M,N D F G,N K Q R,N E G J,P L M T,P G J O,P F G J,P O Q T,N L M Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k B S I,k D B E,k A G F,k D D Q,k B G G,k B B S,k B G E,k B G L,k B B T,k D E D,k B A K,k E Q J,k F B E,k D K A,k D E K,k A G A,k B A E,k F B J,k B A D,k B O J,k F G E,k A E L,k D G I,k D I O,k A E K,k B D S,k D F Q,k F G Q,k B S F,k D B A,k E D F,k D K I,k B E I,k B J J,k D T F]),
  ([N A D F,P E G I,N D F I,N E G J,P F L M,P L M T,P B E I,N F L O],[k D T J,k B F D,k B E F,k D I O,k E B O]), ([P F G J,P E J O,N F L Q,N K Q R,P O Q T,P L M T,P F I L,P G J O,N L M Q,P F J Q,P F J O,N D M O],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k E I O,k A I Q,k D D F,k B B S,k B G E,k B B T,k B M K,k D E D,k E I J,k B A L,k A L D,k E Q J,k F G O,k D K A,k A G F,k B G G,k F G R,k B G L,k D I B,k D M B,k D O S,k D L E,k B L R,k B Q T,k B J R,k D T Q,k F G S,k D G I,k E E R,k E G Q,k B R S,k B D O,k B E S,k E I T,k D T O,k E M J,k B I Q,k D E K,k F A E]),
  ([N D F L,P D G I,N F L Q,P F I L,P L M T,N K Q R,P G J K,N L M O,P E J O,P D E G,P G K L,P E G I],[k A A G,k A A I,k A A J,k A A K,k A A L,k E E R,k E E Q,k B B S,k B R S,k D B D,k D B G,k E T S,k E I T,k D I B,k A L D,k D E L,k E G Q,k F A E,k B D O,k B I Q,k D T O]), ([P E G I,P A D F,P F I L,P E J O,P O Q T,N F G J,N L M Q,N A L Q,P D E I,P L M T,N L M S,N L M R,P D E G,P F G M,N F L Q],[k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A D G,k D D F,k D D Q,k F E J,k B B S,k D E F,k B M M,k D K I,k B B T,k B A M,k D B A,k F I A,k D G I,k A J Q,k B Q I,k E R M,k E T T,k F B A,k A G B,k D E K,k B O E,k D L E,k B A E,k E B B,k F B J,k B A D,k B I D,k B F R,k B L D,k A B A,k D F A,k D G J,k B D O,k E I D]),
  ([P A D F,P D E I,P L M T,P D E G,P O Q T,N L M Q,N L M S,P F I L,P E J O,N F G J,N A L Q,N L M R,P F G M,N F L Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k F I B,k F E J,k B B S,k D E F,k B M L,k B Q T,k B B T,k B A M,k D O S,k F B E,k F D G,k D E K,k B R B,k B A E,k F B J,k E R I,k B A D,k D G I,k F G E]), ([N J O Q,P F I L,P L M T,P O Q T,N L M Q,N D M Q,N L M S,P F G L,N A L Q,N L M R,P F G M,N F L Q],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k D D Q,k D E R,k F E J,k B B S,k D E F,k B G E,k B M L,k B B T,k B S T,k D A F,k D D B,k D E D,k F E D,k F F G,k B A M,k A L D,k A F J,k E I J,k B Q B,k F G O,k F G T,k A G F,k B G G,k A I M,k B F F,k B J F,k B M M,k B G L,k F I D,k B E T,k B F A,k D L K,k D L R,k D M B,k D B A,k E T T,k F B A,k E K F,k D E K,k B O E,k B A E,k F B J,k E J L,k B A D,k B O J,k E D B,k D F Q,k B D O,k D T G,k E I D,k D I R]),
  ([N I L M,P D E G,P L M T,N D M Q,N A D F,N L M Q,P F I L,N L M S,P J O Q,P I J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k B S I,k F B I,k A Q M,k F B G,k F E J,k A L M,k B Q O,k F E B,k D B Q,k A L L,k D K L,k B M O,k B F L,k B R O,k A B D,k D T L,k E R J,k D L T,k D G Q,k B O I,k A G A]), ([P D E G,N A D F,N F L Q,P J O Q,P F I L,P L M T,N D M Q,N L M Q,N L M S,P I J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k F I F,k F E J,k B M L,k D M B,k D O S,k B F A,k B Q T,k F A B,k E R R,k D T L,k D B Q,k B F L,k D K L]),
  ([P I L M,P A B D,N K Q R,P L M T,N G J O,N F L Q,N A D F,P D I L,P F I L],[k A A A,k A A B,k A A D,k A A I,k A A M,k A F F,k D M B,k B M L,k A F E,k B F A,k D O S,k D F Q,k E R R,k B K F,k D B Q,k D T K,k E D J,k B E M]), ([N A D F,P D I L,N L M Q,N L M S,P J O Q,P I J M,N F L Q,P L M T,P F I L,N E L Q,N D M Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A M,k F I G,k F E J,k B G E,k A B R,k B D L,k B G G,k B E T,k E O K,k F I I,k A Q M,k F B G,k F E B,k B T T,k D B Q,k D J R,k E L K,k B Q B,k D K A,k E R J,k E R Q,k B K G,k B F B,k E D J,k E J M,k D F Q]),
  ([N I L M,N F L M,P F I L,N L M Q,P A D F,N G J Q,N L M S,P J O Q,P I J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k E R Q,k F B I,k A Q M,k F B G,k F E J,k F E B,k B T T,k D B Q,k B R O,k D A M,k D G G,k D K L,k E R L,k B I J,k B D L,k B L B,k D F A]), ([P D F L,P F I L,N L M Q,N L M S,P J O Q,P I J M,P F G M,P L M T,N F L Q,N E L Q,N D M Q],[k A A M,k A E G,k F I J,k D G I,k A J Q,k F A M,k B M O,k E R J,k F I K,k A K B,k A K D]),
  ([N D E G,N D J K,P O Q T,N A F I,N F I J,N F L O,N E F L],[k A A A,k A A G,k A A J,k A A Q,k B Q K,k B D L,k B G I,k D T D,k E A A,k E M I,k B J B,k D D L,k D R S]), ([P F I L,N F L Q,P O Q T,P L M T,N F M Q,N L M Q,N L M S,P I J M,P F G M,N E L Q,N D M Q,P F G L,N A L Q,N L M R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k F I E,k D D Q,k F E J,k B G T,k B B S,k B M L,k D S T,k F I L,k D E D,k A D B,k A E I,k A L D,k E L L,k E O A,k B G L,k B G Q,k E E S,k E E T,k B S F,k B S M,k A Q J,k E J A,k E R R,k F B G,k D S K,k D I B,k D O S,k F I M,k B L R,k F A A,k E E J,k B R F,k B R O,k D R S,k E I S,k B T E,k B I O,k E G R,k D T O,k B D Q])
]
private def rsF2 : List (List Lit × List Cid) := [
  ([P J O Q,N A B D,N I M Q,N K Q R,P D E G,P G K L,P I L M,P L M T,N G I L,N D M Q,N F I L,P F K L,P O R T,P O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A L O,k A T I,k B D Q,k B T Q,k F A B,k D S T,k D B A,k A T K,k D O A,k B M O,k A Q J,k E O O,k F G B,k D S K,k D B Q,k D K Q,k E J Q,k A O G,k B E B,k B O E,k D I S,k E F E,k E I F,k E J F,k B R S,k B T E,k E Q R,k F A E,k B K R]), ([N A B D,P D E G,P L M T,N I M Q,N K Q R,P I L M,P G K L,N G I L,N D M Q,N F I L,P F K L,P O R T,P O Q T],[k A A G,k A A I,k A A J,k A A K,k A A M,k F I Q,k B O L,k B D O,k B B S,k B S T,k D D B,k E I E,k E Q E,k D I S,k B F F,k D T G]),
  ([N J O Q,P A B D,P G K L,P L M T,P D E G,N K Q R,N F I L,N G I L,N I M O,N L M O,N F L O,N D M O],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k B T L,k D E Q,k B O L,k B B S,k D T E,k D D B,k E I K,k E Q E,k B J F,k B M M,k E T S,k D E K,k F A E,k B M R,k E Q R,k B R S,k E F E,k A F F,k D G K,k A F E,k D T M,k D F Q,k B E F,k E D E]), ([N J K O,N A D I,N D I J,N B D I,N E J K,N F J K],[k A A M,k B J S,k B O Q,k D T S,k E B Q,k B E E]),
  ([P D I L,P D E G,N D M O,P E F I,N I M O,P O Q T,N D I J,N E J K,N F J K,P E G J,P I L M,P L M T],[k A A A,k A A G,k A A I,k A A K,k A A M,k D G K,k D I S,k D O D,k B B S,k E B R,k F I T,k B B T,k D R S,k D D L,k E I L,k E Q F,k B E G,k B J G,k D T M]), ([P D E G,P L M T,N I M Q,N L M O,N K Q R,P G K L,P O Q T,N D M Q,N A M Q,N F I L,P F K L,P O R T,N G I L,N F L O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k B T L,k A J S,k A Q F,k D E Q,k A R G,k B L E,k B L R,k B O L,k B T O,k B T Q,k F I R,k B T K,k A F J,k A D F,k D S D,k D I I,k D O A,k A Q J,k F I S,k D L E,k D S K,k F A B,k E O E,k B M O,k B G Q,k E O O,k E Q Q,k F G B,k D B Q,k A O I,k E B D,k E J O,k E J Q,k E Q T,k A O G,k F J A,k B O E,k E F D,k E F E,k E J F,k D B S,k B R S,k E Q R,k B I E,k D F D,k E A D,k E T F,k B L I]),
  ([N D I L,N K Q R,P D F K,P F K L],[k A A J,k A A L,k A A M,k E J G,k B G E,k B Q F,k E F B]), ([P L Q R,P L R S,N I M Q,N D M Q,N A M Q,P O R T,N F M Q,N L M Q,P I J M,P F G M,P O Q T,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k D A G,k D D F,k B B D,k B B S,k B G E,k D I I,k D O A,k D O M,k D R F,k D R M,k F F E,k B B B,k B B T,k B G T,k B M T,k A L D,k B A K,k F G M,k B A R,k F E J,k F I O,k A J B,k B L E,k B T L,k F J B,k A B T,k B D L,k B G G,k B G I,k D L E,k E L M,k E M O,k D B Q,k D D L,k E B D,k E J Q,k E O D,k E Q T,k D R S,k E R B,k B L G,k E A D,k B I K,k F J D,k D F L,k D G K,k F I T]),
  ([N L M T,P E G J,N E M O,N J K R,P O Q T],[k A A E,k A A G,k A A K,k A A Q,k F E O,k B B S,k F E T,k D E L,k D B R,k E M R]), ([P E G J,P F I L,N L M Q,P I J M,P F G M,N D M Q,N J Q R,P O R T,N I M Q,P O Q T,N K M O,N K Q R,P G I L,N E M O,N J K R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k F J F,k A G G,k B B S,k B G E,k B A Q,k D O F,k E L J,k B B T,k B T I,k F B G,k B A L,k B K K,k B T T,k D B Q,k E D A,k D J R,k D K L,k E L K,k F G M,k A F M,k B D L,k A D B,k D K A,k D K E,k E Q J,k E R J,k D D A,k B K G,k F I L,k E D J,k E J K,k D F Q]),
  ([P J O Q,N B D L,P G I L,N E G J,P O Q T,N I L M,N L M Q,P I J Q],[k A A D,k F B I,k A L M,k B Q O,k A L L,k E D D,k B J L]), ([P F G J,P G J O,N E G J,P L M T,N I L M,N K Q R,P O Q T,N L M Q,P G J K],[k A A B,k F G R,k D L O]),
  ([N B D L,P L M T,P F I L,N E G J,N K Q R,P O Q T,N L M Q,P G J K,P G I L,P I J Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k B J E,k E D J,k A G F,k D D Q,k B G G,k B B S,k B M L,k D S K,k B G L,k B B K,k B B T,k B D E,k D O S,k B K G,k D M R,k F J I,k F B E,k A O F,k D E K,k F J J,k B A E,k F B J,k A I M,k B J F,k B A D,k E D B,k F G E,k B O J,k A B M,k B I D,k B I G,k D L K,k D M A,k D B A]), ([P D F G,P E J O,P A E F,N I K O,P K Q T,P L M T,P B D L,N K Q R,P F G Q,N L M Q],[k A A D,k A A E,k A A J,k A A M,k E J L,k D D Q,k B M L,k D F Q,k A D R,k D L K,k B D O,k D B A,k E I D,k D M A,k D I R,k B O J,k D T G]),
  ([P E J O,N F G J,N B M Q,P F I L,N K Q R,N L M R,P D E G,N L M Q,P D F L,P L M T,N I K O,P K Q T,P B D L,P F G Q],[k A A J,k A A M,k B F F,k F J L,k B E T,k B I D,k D G I,k F G G,k B F R,k B L D,k B T K,k A B A,k D F A,k D G J,k B D O,k E I D]), ([P G J O,N I L M,P O Q T,N L M Q,P I J Q,N B M Q,P F I L,N K Q R,N L M R,P D F L,P L M T,P B D L,P F G Q,N E G J,P G J K],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k F J J,k A G F,k B G G,k B B S,k D E F,k B M L,k B B T,k B A M,k F B E,k D E K,k B A E,k F B J,k B A D,k F J M,k A I B,k B S S,k B S L,k F B I,k D Q A,k A L L])
]
private def rsF3 : List (List Lit × List Cid) := [
  ([P L M T,P G J Q,N L M Q,N D M Q,P F I L,N L M S,P I J M,P O Q T,P I J Q,N B M Q,N K Q R,N L M R,P F G Q,N E G J,P G J K,P G I L],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k F J K,k A G F,k B G G,k B B S,k D E F,k B M L,k B G L,k B B T,k B A M,k D O S,k F B E,k D E K,k B A E,k F B J,k B A D,k F G E,k F J O,k A O F,k B M O,k F I F,k E R J,k D G I]), ([P L R S,P M Q R,P O R T,P O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A Q F,k D R Q,k B B D,k B B S,k B M L,k D I J,k D J L,k D O B,k D O O,k D R G,k D R O,k D S Q,k D S S,k D T A,k D T B,k D S F,k B B B,k B B T,k F F G,k B O B,k D A L,k B A K,k A F J,k A I L,k A L F,k A T Q,k F J E,k A T D,k A T M,k B A O,k B M F,k B T Q,k D B J,k F B S,k D A M,k A J A,k F J G,k D Q J,k A F L,k A G F,k B R I,k B R O,k A O Q,k B O S,k B G L,k B O E,k A D L,k F G M,k F J Q,k F E O,k F E T,k D E K,k B M I,k B S O,k E Q K,k E Q M,k F B E,k E G T,k E I M,k D L L,k B D O,k B I D,k D F F,k D F I,k E G S,k E T M]),
  ([P J K O,P D J K,P O Q T,P G I L,N D M O,P E J K,N F M O,P F J K,N L M O,P G J K],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k E I M,k E G T,k E Q K,k E Q M,k F B E,k B B S,k B M L,k B D O,k D E D,k D L L,k B I D,k D F F,k D F I,k E G S,k E T M]), ([P M Q R,P O Q T,P O R T,N K L S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k F J R,k B B S,k F B L,k B M L,k D J L,k D O B,k D O O,k D R G,k D R O,k D S Q,k D S S,k D T B,k B B O,k A T O,k B B G,k B B K,k B B T,k D E D,k F F G,k B O B,k D A L,k B A S,k B A J,k A R T,k B B I,k B T R,k D B K,k F D I,k F E L,k F E K,k B A K,k A F J,k A I L,k A L F,k B A T,k A R S,k F B S,k A S R,k A S O,k B M I,k B S O,k D A A,k D B R,k D A O,k F J G,k F J S,k B R O,k D E K,k F E O,k F J Q,k A J G,k B O E,k F A S]),
  ([N F G Q,N M Q R,P L S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k A Q F,k B B S,k A F S,k B M L,k B O E,k B D K,k B B M,k A Q E,k B B K,k A F R,k A J G,k A O T,k B D J,k B B L,k B G K,k A Q A,k D Q L,k E M S,k A M I,k B O A,k B I A,k F D Q,k F A G,k D L J,k D G T,k D J F,k D K K,k B J T,k B Q M,k E A L,k D S I,k B S R,k E D M,k B E J,k E L O,k D E J,k D S L,k F F B,k B Q R,k D O Q]), ([N D F L,P G J M,N M Q R,P E J K,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A Q,k A A R,k A Q F,k D E R,k B M L,k B D K,k A Q E,k B D J,k D O L,k D R D,k B G S,k A D B,k E L S,k E L T,k B G G,k D E J,k E E Q,k D S L,k F F B,k B Q R,k D O Q]),
  ([P K M Q,P D E G,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k A Q F,k B M L,k B D K,k A Q E,k B D J,k D S L,k F F B,k D O Q,k F D O,k B Q R,k D K K]), ([N E G I,P D J K,P O Q T,P D F L,P A B D,N F G J,N M Q R,P D G I,N G I K,P E G M],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k A G M,k D E R,k B B S,k B M L,k B D G,k D I F,k D M S,k E G K,k B I D,k D F G,k E A M,k E T J,k B L M]),
  ([P D E G,P D F L,P G I L,P O Q T,N M Q R,P G J K,P E J K],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A R,k F K D,k D E R,k B B S,k B M L,k D D S,k D E J,k D M F,k B D G,k E L O,k E O T,k E Q B,k D I F,k D J I,k D M S,k D Q K,k E D O,k E G J,k B M B,k B S A,k F A R,k A B I,k B D O,k B J D,k E A O,k B I M,k F K E,k D K K,k E G G,k F D Q,k D B L]), ([P E G J,P G J K,N M Q R],[k A A B,k A A E,k A A G,k A A J,k A A M,k A A Q,k A A R,k D O G,k E L K,k D E R,k B G E,k B D K,k A D D,k B D J,k D L G,k F F B,k E M B,k D E J]),
  ([P E G I,P D E G,N M Q R,P G I L],[k A A E,k A A G,k A A Q,k A A R,k D K K,k D E R,k B D K,k B D J,k D M S,k F D Q,k E G G,k D B L]), ([N I M Q,P G J K,P O Q T,N M Q R,P G I L],[k A A A,k A A D,k A A E,k A A J,k A A K,k A A M,k A A Q,k A A R,k B S K,k D E I,k F K G,k F D B,k D E R,k B M L,k B D J,k A G F,k B G G,k D R D,k B G L,k F K D,k F K I,k E F O,k D D S,k F K F,k E O T,k B S O,k B Q S,k B A G,k F D E,k B A I]),
  ([P G J K,P G I L,N M Q R,P O Q T],[k A A D,k A A G,k A A J,k A A K,k A A M,k A A R,k F K G,k F K J,k B B S,k B M L,k B G G,k B D G,k D O T,k F K D,k F K I,k F D Q,k D E J,k A G M,k B Q M,k D L M,k E M A,k B S A,k D S I,k B G O,k D Q K,k B S R,k E F I]), ([N E G I,N G J K,P O Q T,N M Q R],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k A L I,k A G G,k B Q M,k B B S,k B M M,k B B M,k E L I,k A F L,k B R I,k B D G,k D S J,k B G L,k F D B,k B Q A,k D L F,k A J L,k A G L,k D Q K,k B S A]),
  ([P I M Q,P E G K,N M Q R,P E G J,P A B D,P D I L,P F I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k A A R,k B G E,k B D K,k B D J,k D Q R,k F D Q,k D F M,k D J Q,k E L Q,k E L R,k D B T,k D D K,k D S I,k F F B,k B I S,k D M M]), ([P G I L,N M Q R,P O S T,P O Q T],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A R,k F K K,k D E R,k B B S,k B M L,k F K L,k B D G,k A J D,k A G K,k F K I,k D I F,k D M S,k D O L,k A J B,k A G J,k B D L,k B G G,k B G I,k B G S,k A D M,k F K M,k B M G,k D B L,k F D B,k E A Q,k A L K,k D B R,k A M S,k B A G,k E G L,k D O J,k B I T,k A M T,k F D D,k D D D])
]
private def rsF4 : List (List Lit × List Cid) := [
  ([P G J M,P E G J,N F I M,P I L T,N I L M,P F G J],[k A A J,k A A M,k E L Q,k E O R,k B G E,k D J Q]), ([N D E G,P I L T,N M Q R,P I S T,N F I M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k B T S,k B D L,k B G G,k B B S,k A B R,k B G E,k B D K,k A R J,k F K G,k B B K,k B D J,k A L G,k B K O,k B B L,k F K Q,k D B T,k D S I,k A Q G,k D A S,k F F B,k D M M,k D Q M,k E F R,k B L A,k B O G,k B Q L,k D J Q,k D M J,k E T G,k E R E,k D F D,k B I L]),
  ([N I J M,N M Q R,P E G M,P D E G],[k A A A,k A A B,k A A G,k A A Q,k A A R,k E F S,k A Q G,k B D K,k D M M,k D D S,k B D J,k F F B]), ([P K M Q,P D E G,P G K L,P E G M],[k A A G,k A A L,k A A Q,k A A R,k F K D,k B D K,k F A D,k B D J,k A G T,k F F B,k D K R]),
  ([P O Q T,P O R T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k B B S,k D E F,k B B K,k B D G,k B B E,k B B L,k B B F,k D R R,k F J T,k D E R,k F K O,k A R L,k D R L,k F A G,k A M F,k B O A,k D B L,k D Q K,k D M Q,k D Q R,k F D Q,k F D T,k B S A,k F K R,k E F K,k E F T,k F K S,k D S I,k D B T,k A O B,k E G D,k A M M,k F K T,k D E J,k E T R,k B J K,k B M M,k E D L,k E G E,k E O R,k D F M,k D I M,k B D S]), ([N F I M,P E G M,P G J M,P J K M,P D E G,N M Q R,P F G M],[k A A G,k A A L,k A A M,k A A Q,k A A R,k E F K,k B T S,k A J F,k B D K,k A R J,k A G M,k B D J,k E F T,k F K I,k D M Q,k F D Q,k E T R,k E G D,k B M M,k B J K,k E G E,k E O R,k E D L,k D I M,k D F M,k B D S]),
  ([P E G M,P J K M,P O R T,N M Q R,N G I K,P D E G,P G J M],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k D E R,k B M L,k B D K,k D K T,k B D J,k B O B,k D I F,k D M S,k D R D,k F L B,k E G I,k E F M,k D Q R,k D B L,k F D B,k E G G,k E G K,k B R I,k B Q S,k E Q B,k F D E,k B I D,k B A I,k B A G,k B S O,k E G J,k B D O,k D F G,k E A M,k E T J,k B L M]), ([N M Q R,N J M Q,P D E G,P O R T,N K M Q,P L S T],[k A A D,k A A E,k A A J,k A A M,k A A Q,k A A R,k B S R,k D B T,k D E O,k D D S,k D E J,k F K A,k D E R,k B M L,k B D J,k D R D,k E O T,k F L D,k B S A,k A Q D,k D Q K,k A Q B,k E L O,k D L S,k B G O,k E F I]),
  ([P G J K,N F I M,N I M Q,N E G K,N O Q T,N G I M,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k A G O,k F A I,k E O S,k F B F,k F F L,k A F L,k B M O,k D E S,k B O R,k F A J,k A S B,k F E F,k E Q G,k F F D,k D E K,k B R S,k F A K,k E R G,k B M R]), ([N F I M,N E G K,N I M Q,N E G J,N O Q T,P J K M,P F G M],[k A A A,k A A G,k A A M,k A A Q,k A J F,k F L F,k B M M,k B R G,k E R F,k A Q K,k B R O,k D S K]),
  ([N G J K,P F I L,N E G J,P F I M,P O R T,N F M Q,N L M Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k B R F,k B R G,k B R I,k B M L,k D R T,k A Q K,k E S E,k F B G,k F B K,k F B S,k B T F,k D S K,k A K B,k D R F,k F F E,k B R O,k A L D,k D I B,k D M B,k D O S,k B F A,k B L R,k D G I,k E G R,k E I S,k B D Q,k B I O,k D T O]), ([P I L M,P A B D,P G K Q,N F M Q,P F M T,N G K O,P B E G,P E G I,P D G I,P F I L,P L M T],[k A A G,k A A L,k A A Q,k D J A,k A K D,k D I B,k D M B,k D B J,k A K B,k D T O,k E B O,k D R F,k B I Q,k D F F,k E I T]),
  ([N A B D,P F L M,P L M T,P E J K,N D F G],[k A A B,k A A J,k B D S,k B D O,k D I O,k E E T]), ([N I L M,N G I K,P D E G,N D F L,N L M Q,P K O Q],[k D B E,k F B J,k E E Q,k B Q S]),
  ([P B D F,P A B D,P F I L,P L M T,P D E G,N L M Q,P K O Q,N F M Q,N G K O,N K Q R,P G K Q,P D E I,P F L M],[k A A D,k A A E,k A A I,k A A M,k A L B,k D F F,k D D Q,k B M L,k A L A,k E E S,k D F I,k B S F,k E J B,k E S A,k B I Q,k F L L,k D I B,k D O S,k D T O,k B L R]), ([N I L M,P A B D,P D E G,N L M Q,N F M Q,P D E I,N F G J,N D M Q,N E G K,N E F I,P O R T,N O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k B T M,k B D A,k A I O,k D E E,k B M L,k B O I,k B A K,k F B I,k F B E,k F E F,k D E K,k D E M,k F F D,k F B J,k F E Q,k B R S,k B O J,k A I R,k D Q F,k E K E,k E R K,k B I D,k F L M])
]
private def rsF5 : List (List Lit × List Cid) := [
  ([N L M T,N E F M,N F M O,P O R T],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A Q,k F E Q,k F E T,k F F E,k D E M,k F B S,k E M K,k B S O]), ([P F I L,N G J K,P O R T,N F M Q,N L M Q,P A E G,N F I J,P I L M,P L M T],[k A K D,k D I B,k F L I,k E A B]),
  ([P G K O,P I L M,P A B D,P D E G,P L M T,P A E G,P O R T,N F M Q,N L M Q,N D M O,N A M O,P I O Q,N I M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A S A,k A Q F,k D A G,k A R I,k B B S,k D E F,k B M L,k D S R,k A L F,k D S E,k D O S,k F A E,k A Q R,k D E K,k F E M,k A Q J,k E A T,k E I Q,k E Q O,k E T S,k D S K,k B M M,k F L R,k B L E,k E Q F,k E Q Q,k F G B,k A O I,k D T T,k A O G,k D G K,k B O E,k E F D,k E J F,k D B S,k B I E,k D F D,k E A D,k E T F,k B L I]), ([P B D F,N G K Q,P D E G,P G K L,P L M T,P I L M,P F G K,P D F I,P A B D],[k A A G,k A A Q,k A B K,k D F D,k D F L,k E T E,k E F E,k F F D,k B R S]),
  ([N F I L,P I L M,P G K L,P L M T,P A B D,P B E G,P F G K,P D E G,P G O Q],[k A A G,k A A I,k A A L,k A A Q,k B L E,k E Q R,k E Q S,k F L T,k B I F,k D L Q,k E F G,k F F D,k A F F,k B R S,k A F E,k E D E,k D F Q]), ([P I L M,P A B D,N F M Q,P B E G,P D E G,P L M T,P G O Q,P A E G,P O R T,N L M Q,N D M O,N A M O,N I M Q,N O Q T],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A Q,k F D K,k D D F,k D E R,k B M L,k F L S,k F F K,k D O S,k B M R,k B L R,k B Q T,k F M A,k A K D,k D J G,k D Q Q,k E T K,k A K B,k D T I,k F E J,k F L J,k D F S,k B R S,k E D K]),
  ([P K L T,N I K O,P D E G,P G I L],[k A A A,k A A B,k A A D,k A A M,k A Q F,k F D O,k B M L,k A Q E,k D K K,k D O Q,k B Q S]), ([P I L M,N J K Q,P L M T,N A B D,N D F G,P F I M,P F I L],[k A A E,k A A G,k A A L,k A A Q,k A K B,k A R L,k F L K,k D E R,k B S M,k F F K,k F E J,k D Q Q]),
  ([N B D I,N F I L,N K Q R,N D L Q,N A B D],[k A A A,k A A B,k A A I,k A A M,k B E B,k B O L,k E J Q,k D T G,k D B Q,k B F F,k E O O]), ([P D F G,N A B D,P L M T,P I L M,N K Q R,P G K L],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k B D M,k B D Q,k B B S,k B M L,k D L E,k B B T,k A D R,k D L L,k B S J,k D M B,k D O A,k F M F,k D I S,k E F G,k E I F,k B M R,k B T E,k F A E]),
  ([N F I L,N A B D,P D E G,P G K L,P L M T,P I L M,N K Q R],[k A A D,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k F M G,k B K E,k B T O,k B D Q,k B M L,k B D S,k D T D,k D O S,k A B J,k D I S,k E F E,k E I F,k B R S,k B T E,k E Q R,k F A E,k B K R]), ([N A B D,N K Q R,N F M Q,N L M Q,P O R T,P L M T,P I L M,P D E G],[k A A A,k A A D,k A A E,k A A L,k A A M,k D D F,k B M L,k F M G,k F M I,k D O S,k A K D,k D M B,k F M E,k E S E,k F A A,k E E J,k F L I]),
  ([N D I L,N L M S,P D E G,P L M T,P I L M,P O R T,N F M Q,N L M Q,N D M O,N A M O,P I O Q,N I M Q,N B D G,N K Q R],[k A A D,k A A E,k A A G,k A A I,k A A L,k F M J,k B I M,k D D F,k B M E,k E J D,k D M L,k E F E,k F A F,k B R S,k E J I,k B I Q,k F L S,k B F M,k B F O,k D K S,k F B A]), ([P D F L,N E F J,P L M T,P E G I,N D F I,P F L M,P B E I,N L M Q,N F L Q,N E L Q,P I J M,P F G M,P F I L,N L M S,N D M Q],[k A A A,k A A B,k A A E,k A A G,k A A J,k D G I,k D I O,k F E J,k B G F,k B F A,k D T J,k E B O,k D K A,k E R R,k B E F,k D B Q,k E L K]),
  ([P F I L,N K Q R,P L M T,P I L M,P O R T,N F M Q,N L M Q,N A M O,P I O Q,N I M Q,P D E G,P I J M,P F G M,N D M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A K D,k D I B,k D M B,k A S A,k F M J,k A Q F,k D D F,k D E R,k D E F,k A B S,k B M L,k A K B,k A F J,k A J R,k F F K,k A J A,k D O S,k D K A,k D Q Q,k D Q I,k B F S,k B L R,k B Q T,k D B J,k A G D,k A D F,k D T O,k D O M,k D R F,k D L E,k F M K,k B J R,k D G K,k F M L,k A B B,k E E R,k E I R,k B R S,k E I T,k B F E,k F L S,k B F M,k B F O,k D K S,k F B A]), ([P E G Q,P E F I,N D M O,P D E G,P O R T,N E J K,N D I J,N F J K,P L M T,P I L M,P A B D,N I M Q,N L M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k D O D,k E J J,k E J D,k B T O,k B T Q,k D F Q,k D F L,k D G K,k D O A,k F I T,k A F I,k E D S,k D R T,k D D M,k E I I,k E Q F,k B E G,k B J G,k D T M])
]
private def rsF6 : List (List Lit × List Cid) := [
  ([N K Q R,P I L M,P L M T,P D E G,N F M Q,P O R T,N L M Q,N A M O,N I M Q,N O Q T,N D M Q,P I J M,P F G M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k F M J,k B D A,k B G D,k F D K,k D A G,k D D F,k A R F,k A R I,k D E E,k A B S,k B M L,k A F J,k F M M,k D O S,k A J S,k B L E,k B O L,k B T Q,k E R D,k B T K,k A B T,k D J K,k D O A,k F I S,k A Q J,k D L E,k F A B,k D S K,k E O E,k B M O,k B G Q,k E O O,k E Q Q,k F G B,k D B Q,k A O I,k E E A,k E J O,k E J Q,k E Q T,k A O G,k F M O,k B F O,k B J O,k D T R,k F M B,k D F T,k B S B,k E D R]), ([P I L M,P L M T,P O R T,N L M Q,P D E G,N F M Q,N A M O,N I M Q,N O Q T,N D M Q,P I J M,P F G M],[k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k B D D,k F M Q,k B T B,k D D F,k D E R,k D R K,k F E J,k F F A,k F F D,k F F K,k B M S,k A O J,k D K R,k E O M,k F B D,k D M O,k D Q Q,k B J M,k E J E,k F M A,k B D R]),
  ([P F G J,N A B D,P E J K,P L M T,N L M Q,P G J Q,P G J K],[k A A B,k E R J,k D L O,k F L K]), ([N D F G,N A B D,N B M Q,N I K O,N K Q R,N L M Q,N F G J,P F G M,P L M T,P E J K],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A E A,k B K Q,k F L K,k A I O,k B K M,k D D Q,k B D O,k B B S,k A D T,k A J Q,k A E D,k B B T,k D E D,k B E A,k F A M,k B E B,k B A K,k B S S,k E Q I,k E I D,k E I A,k E E E,k D I Q,k D B A]),
  ([N A B D,N I K O,N B M Q,N D M Q,N L M Q,N K Q R,P L M T,P F G L,P F G M,P E J K,P G J Q,P G J K],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k F M S,k D D Q,k B D O,k B B S,k B M L,k B F F,k B M O,k F M T,k B B T,k A D R,k D L K,k D L R,k D B A,k F A M,k E K F,k B S S,k B O J,k E I D,k D T G,k E E E]), ([P D F G,P L M T,N L M Q,P A B D,P F I L,N I K O,N D M Q,N K Q R,P G J K,P G I L],[k A A B,k A A D,k A A E,k A A G,k A A M,k A A Q,k D L O,k D D Q,k B M L,k B J F,k A D R,k D L K,k D L M,k E K D,k D B A,k F D R,k E K F,k A M L,k B O J,k A M K,k E D B,k B O E,k D F Q,k E J L]),
  ([N F G J,P L M T,N L M Q,P D E G,N F M Q,N I L M,P A B D,N D M Q,P O R T,N O Q T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A M,k A A Q,k B T M,k D B E,k B D A,k A I O,k D A G,k D D F,k D D Q,k D E E,k A F O,k B M L,k B M M,k B A K,k A F T,k F B E,k B G L,k D E K,k F B J,k F M D,k F F D,k F O B,k B I D,k D F A,k D F E,k A D A,k B L D,k B L K,k F L O,k A K A,k E E R,k D Q S,k D F F,k E R I,k E R M,k B R B,k D B A,k D K I]), ([N I K Q,N E I J,P L M T,P A B D,N D F G,P F L M,P D E G,N K Q R],[k A A A,k A A B,k A A D,k A A J,k B S F,k D B A,k A Q F,k B G L,k A Q E,k D K I,k E E S,k B J J,k A E L,k D G I,k A E K,k D T F,k D F Q,k B E I,k E D F]),
  ([P L M T,N L M Q,P D E G,P O R T,N D M Q,N F M Q,N O Q T,N B M Q,P F G M,N A M O,N I M Q,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k B D A,k B G D,k F M R,k D E F,k A B S,k B M L,k B A L,k B S I,k B T M,k D B E,k F B G,k F B E,k A J A,k D E K,k F B J,k F M D,k F F D,k A S Q,k B S M,k D B Q,k A S O,k D K L,k A G F,k B R O,k B G L,k F O A,k F O B,k F O D,k E R J,k D K A,k F O E,k A G A,k E K A,k E S A,k B O J,k B J Q,k B Q S,k F L L,k E K F,k D G I,k D M I,k F G S]), ([P I J M,N K M Q,P D E G,N O Q T,P O R T,P L S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k B D D,k D E E,k D E F,k B M L,k B B O,k B D J,k F F J,k D S I,k F L E,k D I J,k D J L,k D O B,k D O O,k D R G,k D R O,k D S Q,k D T B,k A B E,k A F J,k B I B,k A L F,k B O B,k B A K,k F O F,k F E Q,k F E T,k F F E,k F L Q,k D E M,k D B J,k F B S,k A D E,k F B E,k B M I,k B S O,k D B R,k D L L,k E Q A,k E I M,k E Q M,k B D O,k B I D,k D F F,k D F I,k E G S,k E T O]),
  ([N K M Q,P D E G,N O Q T,P O R T,P L S T],[k A A A,k A A D,k A A G,k A A Q,k A A R,k F O G,k B B O,k A Q I,k D A K,k F F J,k F E A]), ([P D E G,N O Q T,P O R T,P L S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A Q,k A A R,k B D D,k F O I,k B B O,k B D J,k D T A,k F K D,k F F J,k D R J,k F F B,k F A G,k D M M,k F E F,k B O A,k F A B,k D Q K,k B M O,k B S A,k D Q D,k E F S,k A M R,k D S I,k D B T]),
  ([P L M Q,P D G J,P E G J,P E G K,P A B D,P F G J,N J M Q,N G I L],[k A A G,k A A L,k A A Q,k A R L,k D T B,k A M F,k D B T,k D B L,k E G A,k E O R,k F K M]), ([P F I L,N F M Q,P L M T,P A B D,P E G K,N F L Q,N G J K,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A G Q,k A K D,k D I B,k E R T,k A Q F,k B B S,k B G E,k B M L,k A K B,k D E R,k A Q L,k B B T,k D E D,k A J E,k D O S,k D K A,k D O B,k F F K,k A L D,k D B J,k D Q Q,k E M G,k E M I,k D O M,k F E J,k D D A,k D D L,k D B Q,k F I L,k F B M,k E R R,k E J A,k E A A,k B J B]),
  ([N G J K,N J M Q,N O Q T,P E G O,P E G K,N G I L,P E G J,P F G J,P A B D,N B D G],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k B I O,k D B J,k B G E,k F F L,k F O K,k D I I,k D O A,k D R F,k F F E,k D A G,k D B E,k D D F,k A K R,k F O L,k B L E,k E Q E,k A B T,k D D A,k D L E,k E M O,k E O B,k E O E,k D D L,k F B D,k B G Q,k E R B,k F B M,k F F D,k D B Q,k E B D,k E J O,k E J Q,k E Q T,k B L G,k E A D,k B I K,k F J D,k D F L,k D G K,k F I T]), ([P G J K,P F G J,N G I L,P E G J],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A Q,k F K G,k E L K,k E O O,k D B J,k B G E,k D T B,k F F E,k D B E,k D K A,k A K D,k A K B])
]
private def rsF7 : List (List Lit × List Cid) := [
  ([P J M Q,P I S T,N D E G],[k A A D,k A A G,k A A J,k A A Q,k A A R,k B G G,k B D K,k D S S,k D O I,k B D J,k A L K,k D B L,k D Q R,k F D Q,k F K R]), ([N G J K,N G I L,P E G O,P E G K,N O Q T,P E G J,N J M Q,P A B D,N B D G],[k A A M,k F O M,k B M M]),
  ([N G I L,P O R T,P O S T],[k A A I,k A A J,k A A K,k A A M,k F L A,k A M G,k D B I,k D B O,k B B F,k A S E,k F O J,k A S F,k A B G,k B D L,k B G G,k B G I,k B G J,k F O Q,k F O R,k F O O,k A F M,k A F O]), ([N F G J,P E G J],[k A A M,k A F M,k A F O]),
  ([P G J K,P F I L,P A B D,P E G J,P G I L,P O R T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F K G,k F O T,k D J D,k D O G,k E L K,k B B S,k D E F,k B G E,k E L F,k D O O,k D T B,k A B F,k F F D,k B B T,k D E D,k D O E,k A J J,k E O L,k B I M,k B A K,k E Q L,k D J R,k A S Q,k D E M,k A S O,k F E Q,k B Q B,k D A M,k D K A,k D M L,k F G O,k E R J,k E R L,k D D A,k B K G,k E R Q,k F B I,k E D J,k B L B,k D F Q,k D F A,k E J M,k B I J]), ([N J K Q,N L M Q,P E G O,N O Q T,P G K L,P G J L,N G J K],[k A A E,k A A G,k A A J,k A A M,k A A Q,k D B Q,k D A G,k B G E,k D R A,k F F D,k D J T,k F B D,k E M T]),
  ([N L M T,N G J K],[k A A A,k A A E,k A A G,k A A L,k A A Q,k F E T,k F F E,k D B R,k F B S]), ([N L M Q,N I L M,P E G O,N O Q T,P G K L,P G J L,N G J K],[k A A A,k F Q B,k F B G]),
  ([P O R T,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A R,k F L A,k F O S,k D E F,k B M L,k B D F,k A L J,k B B E,k A J D,k A M M,k B B F,k A J B,k D Q I,k F O J,k A B G,k B D L,k B G G,k B G I,k B G J,k B I M,k B I R,k F Q A,k A F A,k F Q D,k D M L,k F Q E,k D I F,k D M S,k D T B,k F K M,k B M G,k D B L,k F D B,k E A Q,k A L K,k D B R,k A M S,k B A G,k E G L,k D O J,k B I T,k A M T,k F D D,k D D D]), ([N I M Q,P E G I,N G J K,P O S T,N A L M,N D L M,N M Q R],[k A A A,k A A D,k A A J,k A A K,k B M G,k D B L,k F D B,k A L K,k E G G,k D B R,k A M S,k B D L,k B G I,k B A G,k E G L,k E A Q,k D O J,k B I T,k A M T,k F D D,k D D D]),
  ([P E G J,P E G O,N M Q R,N I L M,N G J K,P O S T,N A L M,N D L M],[k A A D,k A A G,k A A K,k A A L,k A A Q,k A A R,k F O T,k A G G,k B B S,k B D K,k F Q G,k B B K,k B D J,k B B L,k D Q R,k F D Q,k F D T,k F K Q,k F K R,k D B T,k D K K,k D S I,k F A G,k F K S,k A I A]), ([P E G O,N M Q R,P O S T,N G J K,N I L M,N A L M,N D L M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k F Q I,k B B S,k B M M,k B D K,k A G R,k B F K,k B G G,k B R E,k B R I,k B B K,k B D J,k D Q E,k D G S,k F D B,k A T F,k A O R,k D Q R,k B R L,k A O S,k B O D,k A I A,k F L B]),
  ([P G J M,N M Q R,P D E G,N G J K,N D L M],[k A A A,k A A G,k A A M,k A A Q,k A A R,k A M S,k E G I,k B M M,k B D K,k B R I,k A J M,k B D J,k F D B,k D Q K,k D Q R,k B S A,k F L B]), ([P L M Q,N G J K,P O S T],[k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k B B S,k A R L,k B D K,k D T B,k B B K,k B D J,k B B L,k D I F,k D M S,k F Q J,k B G J,k F Q K,k A L K,k D B T,k D B L,k D S I,k F D Q,k B Q M,k F K S,k D K K,k B S A,k F A G,k D Q K,k B O A]),
  ([N I L M,P E G I,P D E G,N G J K,N L M Q],[k A A A,k A A B,k A A G,k A A Q,k D B E,k F B G,k D K K,k D B Q,k F D O,k F F D]), ([N D I M,N G J R,N I M Q,P D E G,P G K L,P I L M,N G J K,P E G J,N L M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k B M G,k A F F,k F Q D,k A Q F,k A Q O,k F F K,k B M E,k E F D,k E F E,k A F D,k F B O,k D B S,k D I D,k D Q O,k D S B,k E E J,k F E J,k D M B,k B M D,k B R S,k F M I,k A Q J,k E Q R,k D S K,k A O G,k B O E,k E J F,k B I E,k D F D,k E A D,k E T F,k B L I])
]
private def rsF8 : List (List Lit × List Cid) := [
  ([P J K Q,P B E G,P L M T,P G K L,P I L M,P D I M,P E G J,P D E G,N F M Q,N D M Q],[k A A A,k A A G,k A R O,k E K L,k E S E,k D S A,k A R M,k E B R,k E B S,k D F O,k D J G,k F M I]), ([P L M S,P E G J,P D E G,N L M Q,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A Q,k A Q F,k D E R,k A R I,k F F K,k D M O,k D S B,k E F D,k D B S]),
  ([N G J M,P D E G,N G J K,N L M Q],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k F Q D,k A L K,k B T B,k D D F,k D E R,k B B S,k A R K,k B B O,k D O B,k D R G,k D R O,k D S S,k B B T,k D E D,k B L S,k B R A,k B O B,k B L T,k B R K,k B A K,k A D F,k F Q M,k D Q L,k A D I,k A M E,k A R O,k D L E,k F Q R,k A O E,k D B J,k A R M,k A I D,k F E J,k F Q O,k D O A,k D R F,k B S F,k D B Q,k A F I,k A Q J,k E J O,k E J Q,k E R R,k F Q Q,k D S K,k E E J,k A O G,k D M B,k B J O,k B O L,k E Q T,k F M I,k E J D,k D F O,k D G K,k F I T,k F B M,k D D L,k E I I,k E Q F,k B E G,k B J G,k D T M]), ([P E G J,P I L M,N L M Q,P D E G,N G J K],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A D J,k F Q R,k F Q D,k F Q S,k A G G,k D D F,k D E R,k B B S,k F E J,k D K O,k E G D,k D K J,k D O B,k D R G,k B B T,k D E D,k D B Q,k A T A,k D B J,k E K B,k E K L,k E S E,k F Q Q,k A T B,k D O A,k E E J,k A O D,k A F I,k D M B,k E F D,k B O L,k E Q T,k D G K,k D I S,k F I T,k F B M,k D D L,k E I I,k E Q F,k B E G,k B J G,k D T M]),
  ([P I L M,P D E G,N L M Q,N O Q T,N G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k F Q D,k F Q S,k F Q T,k A Q F,k D A G,k D E R,k D E E,k A R J,k B M L,k B M M,k F F L,k A M S,k A F L,k A G Q,k B J K,k B R F,k B R G,k B R I,k A Q L,k D O B,k F F K,k D O S,k A J M,k F B M,k A Q K,k D S A,k F B S,k B K F,k B L R,k B Q T,k F L G,k B T E,k D S K,k F G B,k D O M,k D R F,k A B Q,k A K B,k B R O,k D I B,k D M B,k D Q Q,k A L D,k F M L,k E G R,k E I S,k B D Q,k B I O,k D T O]), ([P D E G,N G J K,N L M Q,N O Q T],[k A A A,k A A D,k F R A,k F B G,k F Q M,k B R G,k A G G]),
  ([N G J K,P O S T],[k A A D,k A A E,k A A G,k A A J,k A A M,k A A Q,k F Q D,k F Q F,k F Q L,k B M M,k B D K,k D D F,k D E R,k B D B,k D S S,k F R B,k A B G,k B D L,k B G G,k B G I,k B G J,k B I M,k F O M,k A L J,k D M L,k F Q E]), ([P L M T,N I L M,P G J K,P A B D,P E G J],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F K G,k F O T,k D O G,k E L K,k B B S,k B G E,k E L F,k D O O,k D T B,k E O O,k F F D,k B B T,k D E D,k D K A,k A J J,k E O L,k B A K,k E R J,k D J R,k A S Q,k E Q J,k A S O,k D D A,k B K G,k B Q B,k D A M,k E R Q,k F B I,k E D J,k E R L,k D F Q,k B L B,k E J M,k D F A,k B I J]),
  ([N I L M,P A B D,P O S T,P E G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F Q F,k F R D,k F O T,k A Q F,k D E F,k B G E,k F F M,k E L K,k F K G,k F R E,k E O Q,k A Q E,k D K D,k D I J,k D O B,k D T B,k F D J,k F E R,k F E T,k F F E,k E Q L,k E J S,k A S M,k D E K,k D E M,k E S K,k A S S,k F B J,k E S S,k B K I,k D A Q,k B T J,k B L J,k E D J,k E S M,k D J M,k D F E,k E B F,k B O O,k B I G,k E L A]), ([N D E G,P O S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F Q F,k F R D,k A B G,k B D L,k B G G,k D E F,k B G E,k B M L,k F F M,k B I M,k E L K,k F K G,k F O T,k F R F,k A D D,k D K D,k D I J,k D O B,k E O O,k F O O,k A D B,k E Q L,k E J S,k D J O,k D M L,k E Q A,k D E K,k E L G,k F E R,k F E T,k F F E,k D F F,k E R S,k A S M,k E S K,k A Q T,k A S S,k A R D,k B K I,k D A Q,k B O O,k E D J,k E S M,k E B F,k B I G,k E L A]),
  ([P D F I,P A B D,N A M Q,N K O S,N L Q R,N E I J,P G J R,P G J K,P B E G,N D F G,N D M Q,P F I Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A E J,k D F B,k A M O,k B B S,k A K G,k A E Q,k B I D,k B I E,k A M M,k B B T,k D E D,k A E I,k E S K,k E K I,k A E M,k E Q L,k E B F,k D E K,k E D E,k E S B,k B R R]), ([N B D F,N D F I,P B E G,N F M Q,N D M Q,P I J S,P G J K,N K O S,N D F G],[k A A G,k A A K,k B I G,k B I D,k B I E,k B B S,k E S T,k B B T,k E T A,k A L E,k E Q M,k D E K,k E K G,k E S B,k E B T,k B R R]),
  ([P A B D,N E G I,N L Q R,N A M Q,P G L M,P B J K,P D J K,P E J K,N E F I,N K O S,P D F M,P F L M,N F M Q,N D M Q,P G J K,N D F G,N E I J,P G J R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k A A R,k A Q F,k E E O,k B J J,k B Q Q,k B G L,k B B S,k A R R,k A Q E,k B B K,k D E D,k A R Q,k B B L,k E S D,k B O M,k A B E,k F R I,k F R J,k A A T,k D F F,k D F I,k E A S,k E B E,k E B G,k E E S,k E T Q,k B L O,k B S E,k F D A,k D E M,k E D Q,k E I B,k A K I,k D F K,k E T L,k B I M,k B R D,k E K O]), ([N L M T,P I L M,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k F Q D,k F Q F,k F R G,k F E R,k A R L,k B G E,k B M L,k F E T,k F F E,k D K L,k D E R,k B S J,k B T Q,k D B J,k F B S,k A G F,k D I J,k D J L,k D O B,k D R G,k D J O,k A M E,k D K J,k D L L,k E Q A,k A S T,k B K L,k B M I,k B S O,k B G L,k A M D,k B Q O,k A S S,k E G B,k F B T,k B R Q,k B T A,k F R K,k B D O,k B D S,k E E T,k D I L,k E E D,k E G M,k E S J,k E S Q,k B R D,k F D L]),
  ([N D F I,N G K O,P G K L,P D E G,P L M T,P B E I,N E F J,P I L M,N J K Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A Q,k D J E,k A Q F,k A R F,k B L E,k A R L,k B M L,k A I G,k B S J,k A Q L,k B L F,k D I B,k D E R,k A D R,k D O S,k A I F,k D R F,k A J E,k A K B,k D O B,k F F K,k F M E,k B L R,k B Q T,k D Q Q,k D T O,k F E J,k F M L,k B I Q,k E E R,k E I T,k B R S]), ([P I L M,P O S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k F Q F,k F R D,k F R G,k F R L,k A R F,k A R I,k B B S,k A R L,k B M L,k B D K,k F F M,k D K L,k D D E,k D E Q,k D E D,k D E R,k D O S,k B D B,k A F L,k A G F,k D O B,k D B J,k E T S,k F A A,k B G L,k A F J,k D R F,k D E K,k D L E,k A L D,k F A E,k B J R,k F R M,k D M B,k E O O,k B M O,k F A B,k F E F,k F F D,k F I S,k F M I])
]
private def rsF9 : List (List Lit × List Cid) := [
  ([N F I L,N O Q T,P G J K,N I L M,P D E G],[k A A B,k A A G,k A A L,k A A M,k A A Q,k A A R,k B O K,k B T M,k E O O,k B D K,k A F K,k D T B,k B M O,k B D J,k F K I,k E T R,k F A B,k D E J,k F E F,k F F B]), ([P D F G,P G J M,P D E G,N M Q R,P G K L,N D L M,P F G Q],[k A A D,k A A G,k A A L,k A A M,k A A Q,k A A R,k B M J,k F Q K,k B M L,k B D K,k A R L,k E G K,k B D J,k D B L,k D L S,k F D Q,k A Q B,k D L M,k A Q D,k E T R,k B S A,k D E J,k F K T]),
  ([P A D F,N M Q R,P D F I,N A L M,P F I L],[k A A G,k A A Q,k A A R,k E A R,k D G F,k B D K,k B T S,k B D J,k F D Q]), ([P G I M,N F L M,P G J K,N M Q R,N A D F,P D E G,N D L M,N G L M],[k A A D,k A A M,k A M B,k B M L,k F K D,k E G K,k D E J,k B E T,k E Q B]),
  ([P L M Q,P D F I,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k F Q F,k F Q L,k F R G,k F R O,k D L T,k B B S,k B G E,k B D K,k D T B,k A M O,k D K L,k B B K,k B D B,k B D J,k A M M,k F R Q,k D I F,k D M S,k D R D,k D R L,k F F F,k F R S,k F K A,k F R T,k D B L,k D M D,k F D Q,k D J Q,k B O G,k D S G,k B R J,k F R R,k B E T,k D Q D,k E O S,k F F B,k D E J]), ([N G I K,N D F G,P D F I,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A D O,k F Q F,k F R D,k F R G,k F R O,k F S A,k B B S,k B G E,k F F M,k A D F,k D K L,k B S I,k B T M,k D B E,k D E B,k F B G,k D E D,k E E M,k D J L,k D O B,k D R O,k B A K,k B K T,k F B E,k D E K,k F B J,k D A T,k F M D,k F E R,k F F D,k A S Q,k B S M,k D B A,k A S O,k E K F,k B R O,k B O J,k F O A,k A G A,k D F A,k D K A,k B I D,k E R J]),
  ([N D F G,P D F I,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k A D O,k A D S,k F Q F,k F R D,k F R G,k F R O,k F S A,k F S B,k D L T,k B B S,k B D K,k F F M,k A D F,k D K L,k D D Q,k D E B,k A E T,k A I T,k D E D,k B D B,k D L A,k D K I,k D M K,k D I J,k D O B,k A E S,k A I S,k B A K,k A F K,k B Q O,k F F D,k E K J,k A E E,k D G E,k D I K,k F B E,k B F G,k F B I,k B E T,k B D S,k D E K,k B R M,k F E G,k E K G,k E Q J,k B R Q,k F O E,k E S F,k F E R,k E B M,k B Q E]), ([P D F I,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A Q,k F Q F,k F R D,k F R O,k F S A,k F S D,k B B S,k B M L,k F F M,k B T M,k D B E,k D D Q,k D E B,k F B G,k D L O,k D E D,k A J A,k D L M,k D L K,k D J L,k D O B,k D R O,k B M Q,k B A K,k F D O,k B O B,k F B E,k F F D,k D E K,k B S M,k F B J,k D A T,k F E R,k F O A,k F O B]),
  ([N L M Q,N A B D,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F Q F,k F R D,k F R G,k F R O,k F S E,k D D Q,k D E R,k A A S,k B D O,k B B S,k B M L,k F F M,k D K L,k B T M,k D B E,k F B G,k B D T,k D J L,k D O B,k D R O,k D E D,k B E F,k A J A,k B O B,k B A K,k F B E,k D E K,k F B J,k F M D,k F F D,k A S Q,k B S M,k A S O,k E E T,k B R O,k E E D,k F O A,k F D J,k F E R,k F F E,k D A T,k E S J,k D I T,k B R D]), ([N K O S,N M Q R,P G J K,N D L M,P D E J,N D F G,P D E K],[k A A G,k A A K,k A A Q,k A A R,k B A G,k B D K,k B B M,k B D J,k B A A,k A T T,k B T D,k D E J,k E F J,k E G J,k D Q K,k B S O,k F A R]),
  ([P E G M,N M Q R,P D E G,P K O R,P G J K,N I L M,N F L M,N D F I],[k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k D E B,k E F K,k A M O,k B M L,k B D K,k A M M,k B D J,k F K T,k D M S,k D Q R,k D D S,k D B L,k F D E,k E O T,k E G G,k B Q S]), ([N A B D,P O S T],[k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F R D,k F R G,k F R O,k F S E,k F S F,k B D O,k B D Q,k B B S,k B M L,k B D K,k D T B,k B B K,k A D R,k B D J,k B B L,k D M S,k D R D,k F S G,k B A I,k F S I,k B S A,k D Q K,k B K S,k E F J,k F A G,k B T D,k F K D]),
  ([P K M Q,P G J K,N O Q T,P D E G],[k A A B,k A A G,k A A L,k A A M,k A A Q,k A A R,k F K D,k A M O,k B D K,k D T A,k B B O,k A M M,k B D J,k F F J,k F K T,k F A G,k B S A,k B O A,k D Q K]), ([N G I L,N K M Q,P G J K,N I L M],[k A A G,k A A Q,k D B E,k E T R,k D T B,k D E J]),
  ([N M Q R,P G I L,P A B D,N D F G,P G J K,N K M Q],[k A A E,k A A J,k A A Q,k A A R,k D D K,k D E J,k D E T,k D E R,k A M Q,k B D J,k D I F,k D R D,k D R I,k E Q B,k B S R,k B I D,k E A M,k B L M,k E T J,k D F G,k E F Q,k F K B,k B G O]), ([N F L M,P I K M,N K Q R,N L M Q,P F I K],[k A A D,k A A M,k E R M,k B M L,k D B A,k E O T])
]
private def rsF10 : List (List Lit × List Cid) := [
  ([N G I K,P F L M,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A Q,k A A R,k F Q F,k F R D,k F R G,k F R O,k F S E,k B B S,k B D K,k B B O,k F F M,k D K L,k B B K,k D E D,k B D J,k D R E,k A G F,k D R B,k D R D,k D B F,k B G L,k F B E,k D E B,k D E K,k D O B,k F B J,k F L L,k B Q S,k D A T,k F M D,k E K I,k F E R,k F F D,k D G I,k D B A,k F G S,k E K A,k B J Q]), ([P F L M,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A M,k A A Q,k F Q F,k F R D,k F R G,k F S E,k F S J,k F S Q,k A Q F,k B M L,k B D K,k D K L,k A Q E,k A D R,k B D B,k A G F,k A L R,k D K I,k D O Q,k F S K,k B G L,k B J J,k B Q Q,k F F D,k F S M,k D O B,k D R G,k E S A,k B S F,k F O E,k E E S,k F E R,k D F F,k F R J]),
  ([P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k F Q F,k F R D,k F R G,k F R O,k F S E,k F S J,k F S R,k A Q F,k B B S,k B M L,k B D K,k F F M,k A Q E,k D E D,k A D R,k B D B,k F S K,k F S L,k F S M,k D T B,k B A K,k B L L,k E R I,k E Q I,k F B E,k D B M,k D E K,k E R O,k F B J,k B I I,k B L D,k F M D,k D F G,k E R M,k F F D,k E T I,k D B A,k F D R,k D K I,k B R B]), ([P G I K,P D E G,N G I Q,N F M Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k A L T,k A Q F,k B M L,k A Q E,k D K I,k D O Q,k B R B,k F F D,k A R A,k A R B]),
  ([P B D F,P D I L,P A B D,N L M O,P D F I],[k A B K,k D F A,k D F L,k B T L]), ([P I L M,N K Q R,P G K L,P D E G,P A B D,N J O Q,N L M O,N F L O,N D M O,N F L M,P E G I],[k A A G,k A A I,k A A L,k A A Q,k A K B,k D K J,k A R F,k A K D,k D B J,k F I S,k F F E]),
  ([N K Q R,P D E G,N L M Q,P G J K,P A B D,N F L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F S S,k A K T,k B Q J,k D A I,k D K L,k D D F,k B B S,k D E F,k A B S,k B M L,k F F O,k A K R,k A T S,k D I J,k D O B,k D R O,k F F I,k A G F,k D E D,k F F G,k D K D,k E R I,k B O B,k A T R,k B G L,k B A K,k A F J,k F S T,k A J Q,k D A R,k D B A,k E T T,k F S O,k A Q J,k E K A,k D E K,k D S K,k F A O,k B R O,k B M R,k E R J,k E R K,k B J F,k B M O,k B R S,k F A M,k A G I,k E E K,k E F E,k F T B,k F T A,k B T L,k D B D,k F B J,k B I D,k B O J,k F O B,k E D B,k F B B,k F F E,k E B F,k B O F,k E K T]), ([P K L T,N L M Q,N G L M,P G J K],[k A A B,k A A G,k A A K,k A A M,k F S S,k D Q D,k B B S,k F E I,k B M O,k A T G,k F A M]),
  ([P A B D,N L M Q,N F L M,P G J K],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k F S S,k D A I,k B B S,k B G E,k B M L,k F F O,k D I J,k D R O,k D S S,k D E D,k F F G,k B O B,k B A K,k A T E,k A J Q,k F A L,k F T E,k F F D,k A S Q,k B T T,k F T D,k A S O,k D J R,k B G G,k D A M,k B O T,k A F M,k E R L,k A K K,k E O O,k E Q J,k E R J,k F O O,k D D A,k B K G,k E Q A,k E R Q,k E D J,k F B I,k F R E,k E B F,k B L B,k F E E,k F F E,k D F A,k B Q D,k B I J,k E L B]), ([N I K O,N B M Q,P I K Q,N A B D,P A E F,P E J O,N F I K],[k A A J,k B O J,k B D O,k D T G,k E I D,k E E E]),
  ([N L M Q,P G J K,N F L M],[k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k F S S,k A K T,k D A I,k F T F,k B B S,k B M L,k F F O,k A K R,k D J L,k D O B,k D R O,k D T A,k B D L,k B D O,k D E D,k F F G,k E R I,k B O B,k D K L,k B A K,k A T Q,k F S T,k A J Q,k D A R,k E T T,k F A L,k F T E,k D E K,k D E M,k F F D,k A S Q,k B S M,k D B A,k F S O,k A S O,k E F F,k B R O,k E R J,k B F F,k B M O,k F A M,k B S S,k F T G,k E K M,k F B J,k F D A,k B E D,k F F E,k D I S]), ([P G J K,N F L M],[k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F S S,k F T I,k A M O,k B B S,k B M L,k B D K,k A R L,k D T B,k A M M,k B D E,k B D J,k F K G,k D I F,k D M S,k F F F,k B G G,k F K A,k F R Q,k F S K,k D D K,k D D S,k D E J,k F S L,k A M Q,k E O T,k E Q B,k F K I,k D R I,k F R R,k B Q S,k B S R,k B E T,k F S M,k F R S,k B D O,k B D Q,k E F L,k F S G,k D Q R,k B A I,k F D E]),
  ([P D E G,N G J K],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k F S S,k B B S,k B D K,k B B K,k B D E,k B D J,k B B L,k F R B,k D M S,k D T B,k F Q K,k A L K,k D B T,k D B L,k D S I,k F D Q,k B Q M,k F K S,k D K K,k B S A,k F A G,k D Q K,k B O A]), ([P J M Q,N D E G],[k A A D,k A A G,k A A J,k A A Q,k A A R,k F O Q,k B G G,k B D K,k D S S,k A S J,k D O I,k B D J,k A L K,k F D S,k D B L]),
  ([N F L M],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k F S S,k F T J,k B B S,k B G E,k B M L,k B D K,k B B O,k A L G,k B M M,k F Q D,k F T K,k B D E,k B D J,k B B R,k A B G,k B D L,k B G G,k B G I,k B G J,k F T L,k B B A,k B I M,k F O M,k B B J,k A F B,k A J D,k A L J,k A L Q,k D M L,k A F A,k A J B,k F Q E,k D I F,k D M S,k D T B,k D A E,k D B T,k F K M,k E G F,k A M S,k E L S,k B M G,k F D B,k E G L,k D K F,k E A Q,k B O S,k D B R,k B I T,k A J I,k B A G,k F D D,k E T B,k D D D,k A M T]), ([N G J K,P E G O,P E G J,P E G K,P A B D,N B D G],[k A A D,k A A E,k A A G,k A A K,k A A Q,k A A R,k F S S,k F T M,k F Q D,k F T K,k F O T,k B I M,k B B S,k B D K,k B B O,k F T L,k B D E,k B D J,k D R E,k F O M,k D R D,k D D G,k A L J,k D M L,k F Q E])
]
private def rsF11 : List (List Lit × List Cid) := [
  ([N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F T M,k A Q F,k A B G,k B D L,k B G G,k B G I,k B G J,k B B S,k B G E,k B B O,k A Q E,k F O T,k F T O,k D E D,k B B R,k A J K,k E L K,k F K G,k B B Q,k A J J,k A D D,k A G E,k D G A,k D K A,k D K B,k D I J,k D O B,k D J R,k A D B,k D K G,k F E T,k F F E,k E Q L,k E J S,k D F F,k E T D,k D E M,k E S K,k A S S,k E S S,k F D A,k B G A,k B K I,k B Q D,k D A Q,k B I K,k E A E,k E D J,k E S M,k E B F,k A F T,k B I G,k E K Q,k E K S,k E L B,k E L D,k B E R,k E L A,k A I K,k B I J,k A K Q,k E K R,k A I J,k E S R,k A K O,k A I I,k D D D,k B F J,k E M M,k E Q D,k A I E,k D G M,k A R D,k B O O]), ([P F G J,P G J O,P A B D,P E G K,N L Q R,P G J R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F T Q,k E S K,k A Q F,k B B S,k A R R,k D B J,k F B L,k B G E,k F T K,k A K F,k A Q E,k B B K,k F D F,k F K D,k D D J,k D K L,k D L O,k B B L,k A T M,k D G B,k E E R,k A G F,k F S M,k A E O,k B E R,k D I J,k D O B,k A E M,k E B L,k A F J,k E J R,k E B F,k E I L,k E D E,k D D M,k B E F,k B J J,k F D A,k D K I,k B O J,k D B A,k E K A,k E K F,k B J Q,k D T J]),
  ([N F G J,N I K O,P F I L,P A B D,N K Q R,N L Q R,P F G R,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A Q,k A A R,k F T M,k B I D,k A Q F,k A I O,k D B J,k D E G,k B J F,k B M L,k E K T,k A Q E,k B I G,k B D J,k D L L,k D L K,k D R D,k D B A,k D E B,k D I J,k D O B,k E B F,k E K F,k E D B,k B O J]), ([N L M T,P E G K,P A B D,P F I L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k A A R,k F T M,k F T Q,k F Q D,k A T L,k D D I,k B B S,k F E T,k F F E,k D K L,k F F D,k E E R,k B B K,k B A J,k F B S,k D F F,k D M F,k B B L,k A S T,k D E R,k A S S,k D I J,k D O B,k B R Q,k A F J,k E J T,k E I L,k A O M,k D D M,k A O O,k F D A,k B O F,k F T S,k E S K,k F T R,k A E O,k B J L,k A E M,k E D E,k E B F]),
  ([P E G K,P G I L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k A A R,k F S S,k F T M,k F T Q,k A Q F,k A L J,k D E F,k B G E,k B M L,k B D K,k B B O,k F F O,k F T K,k A Q E,k A M M,k A J D,k B D J,k D R E,k D K L,k A G S,k D G B,k D K R,k E E R,k A J B,k D R D,k B A M,k A G F,k A G J,k F F D,k A E L,k F T T,k D E R,k B E R,k A E K,k D G I,k D K A,k D K S,k D O S,k D O B,k D F Q,k A G A,k E T T,k E D E,k D E K,k B E F,k B J J,k F B J,k D K I,k B O J,k D B A,k E K A,k E K F,k B J Q,k D T J]), ([N D F I,N B D L,P A B D,N I K O,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k F T M,k F T Q,k B L D,k G A A,k A Q F,k B B S,k B M L,k F K D,k F M D,k F T K,k A Q E,k D D T,k A D R,k A I R,k F F D,k A G O,k F S M,k B R S,k A G F,k D I J,k D R G,k B G L,k E S B,k B J M,k E D D,k B Q S,k E D I,k E S A,k B E L,k B S F,k F O E,k E B J,k E D F,k E E S,k F E T,k F F E,k B E I,k B K J,k D T F,k E S L,k E B L]),
  ([N B D L,N I K O,P A B D,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k F T M,k F T Q,k G A A,k G A B,k A Q F,k B B S,k B G E,k B M L,k B D K,k F M D,k A F Q,k A Q E,k D D T,k A B T,k A D Q,k A J D,k E D G,k B D J,k F F D,k D L A,k A F B,k A J B,k D R D,k B Q F,k B R S,k A F A,k D E R,k A B O,k D I J,k D O B,k B J A,k A E E,k A E R,k E B K,k E K G,k E K K,k B J I,k B J M,k B K B,k E D B,k E K E,k B O J,k D T F,k E K F,k B E I,k B S F,k E D F]), ([P D F I,N I K O,N E F K,P F O R,P B D L,P A B D,P F I L],[k A A E,k A A G,k A A Q,k A A R,k F T M,k A E I,k D F A,k A E L,k D M F,k A E K,k D E R,k D F Q,k D I J,k F E T,k F F E,k E B F,k B Q G,k E L A,k E L D,k A K I,k B I K,k A J T]),
  ([N L M T,N I K O,P A B D,P G I L],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F T M,k F T Q,k F Q D,k G A A,k G A D,k A T L,k D D R,k B B S,k D E A,k B M L,k B D K,k F E T,k F F E,k D K L,k A F Q,k F F D,k D D T,k B D J,k B R T,k B T Q,k A G F,k B Q G,k D R D,k B G L,k A K M,k D E R,k G A E,k D I J,k D R G,k B L D,k E B F,k A I R,k E L E,k E S B,k E S L,k B I Q,k A E M,k D F J,k A E O,k B L Q,k E E S,k E S A,k B S F]), ([N I K O,P G I L,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A R,k F T M,k F T Q,k G A D,k G A F,k B B S,k B G E,k B M L,k B D K,k F M D,k D F Q,k D D T,k D K A,k A J D,k D O S,k B D J,k F F D,k A E K,k E L L,k A J O,k D R D,k A E L,k A E B,k B M J,k F L L,k F O E,k D R G,k E S A]),
  ([N I L M,P I K O],[k A A A,k A A G,k A A I,k A A K,k A A Q,k A A R,k F T M,k D E F,k B B O,k D R E,k B A M,k F B R,k F B E,k D E M]), ([P G I L,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k F T M,k F T Q,k G A A,k G A G,k B M L,k F T K,k G A I,k A G O,k A M E,k A R L,k D K J,k D L L,k D O S,k A G F,k A M D,k D E R,k A F K,k F E T,k F F E,k B G L,k D I J,k D O B,k D R G,k B R T,k B S J,k F B S,k F D A,k A O A,k E G B,k B K L,k B M I,k B S O,k B A F,k F R K]),
  ([P A B D],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k A A R,k F S S,k F T M,k F T Q,k G A J,k B B S,k D E F,k B B O,k F F O,k F T K,k B L R,k D B G,k D B J,k B D E,k D R E,k D K L,k E T S,k F A A,k A D F,k D O A,k D R F,k F F E,k B A M,k D B F,k D D G,k A F L,k D E K,k A F I,k A L D,k A R G,k D L E,k F A E,k A F G,k B J R,k F R M,k D M B,k E O O,k B M O,k F A B,k F E F,k F I S,k F F D]), ([P I K O,P L M T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k F S S,k F T M,k F T Q,k G A K,k G A I,k B B S,k B M L,k F T K,k A R I,k F D M,k D O S,k D D E,k A S D,k F A A,k A Q Q,k D S M,k B S M,k F M G,k F L K]),
  ([N G I L,P L M T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k F S S,k F T M,k F T Q,k G A K,k G A L,k A M G,k B B S,k B B O,k F T K,k A A S,k B D M,k A L S,k B D E,k D R E,k D K L,k F A A,k D L A,k D B F,k D D G,k A F L,k B E I,k F R M,k D M B,k E O O,k F M I,k B M O,k F F D,k F A B,k F E F]), ([P L M T],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A Q,k A A R,k F T M,k F T Q,k G A K,k G A L,k G A M,k B M L,k B D K,k B B O,k F T K,k F M D,k A J D,k D O S,k B D J,k D R E,k D K L,k F F D,k A J O,k D R D,k F B Q,k D E B,k F B G,k A S O,k D J L,k D O B,k B S M,k B R O,k F O A])
]
private def rsF12 : List (List Lit × List Cid) := [
  ([N F L Q,P D F I,N I R S],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k F T M,k F T Q,k G A K,k G A O,k A S G,k B M L,k B D K,k A K S,k F T K,k A A S,k D D R,k F E T,k F F E,k A S I,k F E S,k D E R,k D K L,k D B J,k E S J,k D J L,k D O B,k B E F,k B R D,k F A T,k D I T,k D J A,k E E G,k A S S,k D B A,k G A I,k B R Q,k E K F,k E S K,k B F F,k B M O,k F T G,k F A Q,k B T A]), ([P D F I,N I R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k F T M,k G A K,k G A O,k G A Q,k D L T,k B M L,k B D K,k A A S,k D D R,k F E T,k F F E,k A K F,k B D J,k F E S,k B E E,k B M F,k D B J,k F B S,k D R D,k A E F,k B G B,k D E R,k E A F,k D I J,k D J L,k A B L,k E E B,k E E F,k E B I,k B D S,k B E K,k D L K,k D L L,k D B A,k G A I,k E E I,k B O J]),
  ([N I R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k A A Q,k A A R,k F T M,k F T Q,k G A K,k G A O,k G A R,k B M L,k B D K,k F T K,k A A S,k B D O,k D D R,k F E T,k F F E,k B D T,k B D J,k D K L,k F B S,k D R D,k B E F,k B S O,k D E R,k E E L,k E E T,k D J L,k E E D,k E S J,k E S O,k B R D,k D B B,k D I T]), ([],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k F S S,k F T Q,k G A O,k G A S,k B M L,k B D I,k F E T,k F F E,k F D J,k D Q B,k F D L,k A R D,k D B J,k F B S,k A M J,k A R E,k D K J,k B S O,k A M A,k E M L,k B Q S,k D E M,k F D A])
]

private def rupStepsF : StepTree := .node (.node (.node (.leaf rsF0) (.node (.leaf rsF1) (.leaf rsF2))) (.node (.leaf rsF3) (.node (.leaf rsF4) (.leaf rsF5)))) (.node (.node (.leaf rsF6) (.node (.leaf rsF7) (.leaf rsF8))) (.node (.node (.leaf rsF9) (.leaf rsF10)) (.node (.leaf rsF11) (.leaf rsF12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_F : checkProof initClausesF origSpecsF rupStepsF = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7.1⟩
  have he8 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p7.2⟩
  have he9 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p8.1⟩
  have he10 : EvalCl fn [P E F G] := ⟨P E F G, List.Mem.head _, p8.2⟩
  have he11 : EvalCl fn [N R S T,N J K M] := by by_contra hne; exact p9 ⟨(by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne), (by cases hv : fn 7 8 10 <;> first | rfl | exact absurd ⟨N J K M, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [N R S T] := ⟨N R S T, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 13 14 15 <;> first | rfl | exact absurd hv p10⟩
  cases hsp : fn 10 12 14 with
  | true =>
    have hspE : EvalCl fn [P M Q S] := ⟨P M Q S, List.Mem.head _, hsp⟩
    have hinitT : ∀ cl ∈ initClausesT, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesT, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitT cert_ok_T
  | false =>
    have hspE : EvalCl fn [N M Q S] := ⟨N M Q S, List.Mem.head _, hsp⟩
    have hinitF : ∀ cl ∈ initClausesF, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesF, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitF cert_ok_F

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3.main
