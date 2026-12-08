import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2108 original clauses, 407
learned clauses, 12531 unit-propagation hints, max 104 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [N D E F,N O Q R], [P D E F], [P R S T]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m3F A B D E, .m1F A B D F, .m3F A B D F, .m1T A B D G, .m3T A B D G, .m3T A B D I, .m2T A B E G,
  .m1T A B F G, .m1F A B G J, .m1F A B J K, .m3T A D F G, .m3T A D F I, .m2F A D F O, .m3F A D F O, .m3T A D G I,
  .m3T A E F G, .m2F A E F J, .m3F A E F J, .m3T A E F M, .m3F A E F O, .m1F A E G J, .m3F A E J K, .m3F A E J M,
  .m3F A E J O, .m3F A E M O, .m3F A F I K, .m2F A F J K, .m3F A F J K, .m3T A F J M, .m2F A F J O, .m2F A J K O
]
private def sp1 : List (OrigSpec) := [
  .m3F A K M O, .m1F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m1F B D E J, .m3F B D E J, .m3F B D E K,
  .m3F B D E O, .m1F B D F G, .m1T B D F G, .m3T B D F G, .m3T B D F I, .m3T B D F J, .m1T B D F O, .m1F B D G I,
  .m3F B D G I, .m3T B D G I, .m1F B D G J, .m2T B D G J, .m3F B D G J, .m3T B D G J, .m1F B D I J, .m1T B E F G,
  .m3T B E F G, .m1F B E F J, .m1T B E F J, .m2T B E F J, .m3F B E F J, .m3T B E F J, .m3F B E F K, .m1T B E F M
]
private def sp2 : List (OrigSpec) := [
  .m2F B E F M, .m2T B E F M, .m3F B E F M, .m3T B E F M, .m3F B E G J, .m1F B E I J, .m3F B E J K, .m3F B E J M,
  .m3F B E J O, .m1T B E K M, .m1F B E K O, .m3F B E M O, .m3F B F J K, .m2F B F J M, .m2F B F J O, .m2F B F K M,
  .m3F B F K M, .m2F B F M O, .m3F B F M O, .m3F B F M R, .m1F B G I J, .m2F B J K M, .m2F B J K O, .m3F B J K O,
  .m3F B K L M, .m1F B K M O, .m3F B K M O, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F I, .m2T D E F I
]
private def sp3 : List (OrigSpec) := [
  .m1T D E F J, .m2F D E F J, .m3T D E F J, .m1T D E F K, .m3T D E F K, .m1T D E F M, .m3T D E F M, .m1T D E F O,
  .m3T D E F O, .m2T D E G I, .m1F D E G J, .m2T D E G J, .m1F D E G K, .m2T D E G L, .m1F D E I J, .m1F D E I M,
  .m2T D E I M, .m1F D E J K, .m1T D E J K, .m3F D E J K, .m1F D E J L, .m1T D E K M, .m3T D E K M, .m3F D E K O,
  .m3F D E L M, .m3F D E M O, .m1F D F G I, .m2F D F G I, .m3F D F G I, .m1F D F G J, .m2F D F G J, .m2T D F G J
]
private def sp4 : List (OrigSpec) := [
  .m2T D F G L, .m2T D F G Q, .m3T D F G Q, .m1F D F I J, .m3F D F I K, .m1T D F I L, .m2F D F I M, .m3F D F I M,
  .m2F D F I O, .m1F D F J K, .m2F D F J K, .m3F D F J K, .m1T D F J M, .m2F D F J M, .m3F D F J M, .m3T D F J M,
  .m2F D F J O, .m3F D F K M, .m3F D F K O, .m1F D G I J, .m3T D G I J, .m1T D G I L, .m2T D G I L, .m3T D G I L,
  .m3T D G I M, .m2T D G I Q, .m3T D G I Q, .m1F D G J K, .m2T D G J L, .m3T D G J L, .m1T D G J M, .m3T D G J M
]
private def sp5 : List (OrigSpec) := [
  .m1F D G K M, .m3T D G L Q, .m2T D I J K, .m3T D I J K, .m3F D I J M, .m3T D I K M, .m2T D I L Q, .m3T D I L Q,
  .m3F D J K M, .m2F E F G I, .m2F E F G J, .m1F E F I M, .m1F E F J K, .m2F E F J K, .m3F E F J K, .m1F E F J M,
  .m1T E F J M, .m2F E F J M, .m3F E F J M, .m3T E F J M, .m1F E F J O, .m2F E F J O, .m3F E F J O, .m3T E F J O,
  .m2F E F J S, .m3F E F J S, .m1F E F K M, .m2F E F K M, .m3F E F K M, .m1F E F K O, .m1T E F K O, .m2F E F K O
]
private def sp6 : List (OrigSpec) := [
  .m3F E F K O, .m2F E F K R, .m3F E F K R, .m3F E F K S, .m3F E F K T, .m2F E F L M, .m3F E F L M, .m2F E F L O,
  .m1F E F M O, .m2F E F M O, .m3F E F M O, .m2F E F M R, .m3F E F M R, .m2F E F M S, .m3F E F M S, .m3F E F M T,
  .m2F E F O S, .m2F E F R S, .m3F E F R T, .m2F E F S T, .m1F E G I O, .m1F E G I Q, .m1F E G J K, .m2F E G J K,
  .m1F E G L Q, .m1F E I J M, .m1F E J K M, .m2F E J K M, .m3F E J K M, .m3F E J K O, .m2F E J K R, .m3F E J K R
]
private def sp7 : List (OrigSpec) := [
  .m2F E J M O, .m2T E J M O, .m3F E J M O, .m3T E J M O, .m3F E K L M, .m3F E K L O, .m3F E K L S, .m1F E K M O,
  .m2F E K M O, .m2T E K M O, .m3F E K M O, .m3T E K M O, .m3T E K M S, .m2F E K O R, .m3F E K O S, .m3F E M O S,
  .m2F E M R S, .m2F E O S T, .m3F E O S T, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m3F F G I K, .m1F F G I L,
  .m3F F G I L, .m2F F G I M, .m3F F G I M, .m1F F G J K, .m1F F G J L, .m2T F G J L, .m3F F G K O, .m2F F G M O
]
private def sp8 : List (OrigSpec) := [
  .m2T F I J K, .m1F F I J L, .m1F F I J M, .m1F F I J O, .m1F F I K R, .m3T F I L R, .m2T F I M R, .m3T F I M R,
  .m2T F J K L, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m2F F J K S,
  .m3F F J K S, .m2F F J L M, .m2T F J L O, .m3T F J L O, .m1F F J M O, .m2F F J M O, .m2T F J M O, .m3F F J M O,
  .m2F F J M S, .m2T F J O Q, .m3F F K L M, .m3F F K L O, .m1F F K M O, .m2F F K M O, .m2T F K M O, .m3F F K M O
]
private def sp9 : List (OrigSpec) := [
  .m3T F K M O, .m3F F K M Q, .m3F F K M R, .m3T F K M S, .m2F F K O Q, .m3F F K O Q, .m3T F K O S, .m2F F K Q R,
  .m1F F K R T, .m2T F L M O, .m3T F L M O, .m2T F M O Q, .m3T F M O Q, .m3F F M O R, .m2F F M O S, .m3F F M O S,
  .m1F F M O T, .m2F F M R S, .m3F F M R S, .m2F F M R T, .m3F F M R T, .m2F F M S T, .m2F F O R T, .m3F F O R T,
  .m2F F O S T, .m2T F O S T, .m3T F O S T, .m2T F R S T, .m2T G I J K, .m3T G I J K, .m1T G I J L, .m2T G I J L
]
private def sp10 : List (OrigSpec) := [
  .m1F G I J M, .m3F G I J M, .m1F G I J R, .m1T G I K L, .m3T G I K L, .m3F G I L M, .m3T G I L M, .m2T G I L Q,
  .m3T G I L Q, .m1F G I L R, .m3T G I M Q, .m2T G I M R, .m3T G I M R, .m2T G I O Q, .m2T G I O R, .m2T G I Q R,
  .m3T G I Q R, .m1T G J K L, .m2T G J K L, .m3T G J K L, .m1F G J K M, .m2F G J K M, .m3F G J K M, .m2F G J K O,
  .m3F G J K O, .m2F G J L M, .m3F G K L Q, .m2F G K O Q, .m1F G L M Q, .m3F G L M Q, .m1T G L M R, .m1T G L O R
]
private def sp11 : List (OrigSpec) := [
  .m1T G L Q R, .m3T G L R S, .m3F G O Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m2T I J K M, .m3T I J K M,
  .m2T I J K O, .m3T I J K O, .m3T I J K Q, .m2T I J K R, .m3T I J K R, .m1T I J K S, .m2T I J L Q, .m2T I J L R,
  .m1T I J M O, .m2T I J O R, .m3T I J O R, .m2F I K L M, .m1T I K L O, .m2F I K L R, .m2T I K M Q, .m3F I K M Q,
  .m3T I K M Q, .m1F I K M R, .m1T I K M R, .m3T I K M R, .m1T I K O R, .m3T I K O R, .m1T I L O Q, .m3T I L O R
]
private def sp12 : List (OrigSpec) := [
  .m2T I L O T, .m1T I L Q R, .m2T I L Q R, .m3T I L Q R, .m3T I L Q T, .m1T I M O Q, .m2T I M O R, .m2T I M Q R,
  .m2F I O Q R, .m1T J K L M, .m1T J K L O, .m3T J K L R, .m1T J K M O, .m2F J K M O, .m2T J K M O, .m1T J K M R,
  .m3F J K M R, .m1F J K M S, .m3F J K M S, .m3T J K M S, .m1F J K O R, .m1T J K O S, .m3F J K O S, .m3T J K Q S,
  .m1F J K R S, .m3F J K R S, .m2T J L M O, .m1F J L M Q, .m1T J L O Q, .m2T J M O Q, .m3T J M O Q, .m2F J M O S
]
private def sp13 : List (OrigSpec) := [
  .m3F J M O S, .m2F J O Q S, .m2F J O S T, .m2T J Q R S, .m2F K L M Q, .m2F K L O Q, .m2F K L O R, .m2F K L O S,
  .m2F K L Q S, .m2F K L R S, .m2F K M O Q, .m2T K M O Q, .m3F K M O Q, .m3T K M O Q, .m2F K M O R, .m2T K M O R,
  .m2F K M O S, .m3F K M O S, .m1F K M Q R, .m2T K M Q R, .m2F K M Q S, .m2T K M Q T, .m3T K M Q T, .m2F K M R S,
  .m3F K M R S, .m2F K M S T, .m2F K O Q R, .m3F K O Q R, .m2F K O Q T, .m2T K O Q T, .m3T K O Q T, .m2F K O R S
]
private def sp14 : List (OrigSpec) := [
  .m2T K O R T, .m1T K O S T, .m2F K O S T, .m2T K O S T, .m3F K O S T, .m2F K Q R S, .m2F K Q S T, .m2T K Q S T,
  .m3F K Q S T, .m1F K R S T, .m2T K R S T, .m3T K R S T, .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R,
  .m1T L M O S, .m2T L M Q R, .m3T L M Q R, .m2T L M Q T, .m2T L O Q T, .m3T L O Q T, .m3T L Q R S, .m2T L Q S T,
  .m3T L Q S T, .m1T M O Q R, .m2F M O Q R, .m3F M O Q R, .m1T M O Q S, .m2F M O Q S, .m3F M O Q S, .m2F M O Q T
]
private def sp15 : List (OrigSpec) := [
  .m3F M O Q T, .m1F M O R S, .m2F M O R S, .m3F M O R S, .m2F M O R T, .m3F M O R T, .m2F M O S T, .m3F M O S T,
  .m1F M Q R S, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m3F M Q S T, .m2T M R S T,
  .m3T M R S T, .m1F O Q R S, .m2F O Q R S, .m3F O Q R S, .m1F O Q R T, .m3F O Q R T, .m1T O Q S T, .m2F O Q S T,
  .m2T O Q S T, .m3T O Q S T, .m2T O R S T, .m3T O R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D F G, .k5 A B D F I
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D F L, .k5 A B D F Q, .k5 A B D G I, .k5 A B D G J, .k5 A B D G L, .k5 A B D G Q, .k5 A B D I L, .k5 A B D I O,
  .k5 A B D I Q, .k5 A B D J L, .k5 A B D L Q, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E F M, .k5 A B E G I,
  .k5 A B F J L, .k5 A B F O Q, .k5 A B G I L, .k5 A B G I Q, .k5 A B G J L, .k5 A B G K L, .k5 A B G L Q, .k5 A B I K L,
  .k5 A B I L Q, .k5 A D E F G, .k5 A D E F J, .k5 A D E F O, .k5 A D E K M, .k5 A D E M O, .k5 A D F G L, .k5 A D F G Q
]
private def sp17 : List (OrigSpec) := [
  .k5 A D F J L, .k5 A D G I L, .k5 A D G I O, .k5 A D G I Q, .k5 A D G J L, .k5 A D G K L, .k5 A D G L Q, .k5 A D I K L,
  .k5 A D I L Q, .k5 A D I L R, .k5 A D J L R, .k5 A D L Q T, .k5 A E F G L, .k5 A E F G M, .k5 A E F G Q, .k5 A E F K L,
  .k5 A E G I L, .k5 A E G I M, .k5 A E G I Q, .k5 A E G L Q, .k5 A E M O Q, .k5 A F G L Q, .k5 A F G O Q, .k5 A F I M Q,
  .k5 A F M O Q, .k5 A G I K L, .k5 A G I L Q, .k5 A G I M O, .k5 A G I M Q, .k5 A G I O Q, .k5 A G I Q R, .k5 A G J K L
]
private def sp18 : List (OrigSpec) := [
  .k5 A G J L Q, .k5 A G L Q R, .k5 A I J K L, .k5 B D F G L, .k5 B D F G Q, .k5 B D F I M, .k5 B D F J L, .k5 B D F J M,
  .k5 B D F J O, .k5 B D F K M, .k5 B D F L O, .k5 B D F M R, .k5 B D F O Q, .k5 B D G I K, .k5 B D G I L, .k5 B D G I M,
  .k5 B D G I O, .k5 B D G I Q, .k5 B D G I T, .k5 B D G J L, .k5 B D G J M, .k5 B D G K L, .k5 B D G L Q, .k5 B D G L R,
  .k5 B D G L S, .k5 B D G Q R, .k5 B D I J K, .k5 B D I K L, .k5 B D I K M, .k5 B D I L O, .k5 B D I L Q, .k5 B D I L R
]
private def sp19 : List (OrigSpec) := [
  .k5 B D I L T, .k5 B D I M Q, .k5 B D I M R, .k5 B D I O Q, .k5 B D I Q R, .k5 B D J K L, .k5 B D J K R, .k5 B D J L O,
  .k5 B D J L Q, .k5 B D J M O, .k5 B D L O Q, .k5 B E F G J, .k5 B E F G K, .k5 B E F G L, .k5 B E F J M, .k5 B E F K L,
  .k5 B E F K O, .k5 B E F M O, .k5 B E F M Q, .k5 B E F O Q, .k5 B E F S T, .k5 B E G I M, .k5 B E G J M, .k5 B E G L Q,
  .k5 B E G O Q, .k5 B E I K L, .k5 B E I L Q, .k5 B E I M R, .k5 B E J K L, .k5 B E J K M, .k5 B E J M O, .k5 B E J O Q
]
private def sp20 : List (OrigSpec) := [
  .k5 B E M O Q, .k5 B F G L Q, .k5 B F I L Q, .k5 B F J L Q, .k5 B F M O Q, .k5 B G I K L, .k5 B G I L Q, .k5 B G I M O,
  .k5 B G I M Q, .k5 B G I M R, .k5 B G I O Q, .k5 B G I O T, .k5 B G I Q R, .k5 B G J K L, .k5 B G J K R, .k5 B G J L Q,
  .k5 B G J M O, .k5 B G J M Q, .k5 B I J K L, .k5 B I J K M, .k5 B J K L Q, .k5 B J K M R, .k5 D E F G J, .k5 D E F G K,
  .k5 D E F G L, .k5 D E F G O, .k5 D E F G Q, .k5 D E F I L, .k5 D E F I Q, .k5 D E F I R, .k5 D E F J L, .k5 D E F J M
]
private def sp21 : List (OrigSpec) := [
  .k5 D E F J O, .k5 D E F J Q, .k5 D E F J S, .k5 D E F K L, .k5 D E F K M, .k5 D E F K O, .k5 D E F K Q, .k5 D E F K R,
  .k5 D E F K S, .k5 D E F L O, .k5 D E F L R, .k5 D E F M O, .k5 D E F M Q, .k5 D E F M R, .k5 D E F M S, .k5 D E F O Q,
  .k5 D E G I L, .k5 D E G I Q, .k5 D E G J L, .k5 D E G J M, .k5 D E G K L, .k5 D E G K M, .k5 D E G L Q, .k5 D E G L R,
  .k5 D E G O Q, .k5 D E I L Q, .k5 D E I L R, .k5 D E I M R, .k5 D E I O Q, .k5 D E I Q R, .k5 D E J K L, .k5 D E J L O
]
private def sp22 : List (OrigSpec) := [
  .k5 D E J L Q, .k5 D E J M O, .k5 D E J M Q, .k5 D E J M R, .k5 D E J O Q, .k5 D E K M O, .k5 D E K O Q, .k5 D E L Q R,
  .k5 D F G L Q, .k5 D F G O Q, .k5 D F G Q R, .k5 D F I L Q, .k5 D F I L R, .k5 D F I M Q, .k5 D F I M R, .k5 D F I Q R,
  .k5 D F J L O, .k5 D F J L Q, .k5 D F J M O, .k5 D F J M Q, .k5 D F J M R, .k5 D F J O Q, .k5 D F K O T, .k5 D F L M O,
  .k5 D F L O Q, .k5 D F L Q R, .k5 D F M O Q, .k5 D F M Q R, .k5 D F O Q R, .k5 D G I J K, .k5 D G I K L, .k5 D G I K O
]
private def sp23 : List (OrigSpec) := [
  .k5 D G I L O, .k5 D G I L Q, .k5 D G I L R, .k5 D G I L T, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R, .k5 D G I O Q,
  .k5 D G I O R, .k5 D G I Q R, .k5 D G J K L, .k5 D G J K M, .k5 D G J K O, .k5 D G J K R, .k5 D G J L O, .k5 D G J L Q,
  .k5 D G J M O, .k5 D G J M Q, .k5 D G J M R, .k5 D G J O Q, .k5 D G L Q R, .k5 D G L Q T, .k5 D G L R S, .k5 D G L S T,
  .k5 D G M Q R, .k5 D I J K L, .k5 D I J K M, .k5 D I J K O, .k5 D I J K R, .k5 D I K Q R, .k5 D I L M O, .k5 D I L O Q
]
private def sp24 : List (OrigSpec) := [
  .k5 D I L Q R, .k5 D I M O Q, .k5 D I M Q R, .k5 D I M Q T, .k5 D I Q S T, .k5 D J K M R, .k5 D J K O Q, .k5 D J K Q R,
  .k5 D J K Q T, .k5 D J L M O, .k5 D J L O Q, .k5 D J L Q T, .k5 D J M O Q, .k5 D K M O Q, .k5 D L M O Q, .k5 D L O Q T,
  .k5 E G I L Q, .k5 E G I M O, .k5 E G I O Q, .k5 E I J K L, .k5 E J O Q R, .k5 E L M O Q, .k5 E M O S T, .k5 F G L O Q,
  .k5 F G L Q R, .k5 F I J K L, .k5 F I J K M, .k5 F I J K O, .k5 F I J K R, .k5 F I L M O, .k5 F I L Q R, .k5 F I M Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 F K M O Q, .k5 F L M O Q, .k5 F L Q S T, .k5 F L R S T, .k5 F M O Q R, .k5 F M O Q S, .k5 F M O Q T, .k5 F M O S T,
  .k5 F M Q S T, .k5 F M R S T, .k5 F Q R S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K R, .k5 G I J K S,
  .k5 G I K Q R, .k5 G I L M O, .k5 G I L M R, .k5 G I L O Q, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q T, .k5 G I M O Q,
  .k5 G I M O R, .k5 G I M Q R, .k5 G I O Q T, .k5 G I Q R T, .k5 G I Q S T, .k5 G I R S T, .k5 G J K L Q, .k5 G J K L R
]
private def sp26 : List (OrigSpec) := [
  .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R, .k5 G J K M S, .k5 G J K M T, .k5 G J K O Q, .k5 G J K O R, .k5 G J K O T,
  .k5 G J K Q R, .k5 G J L O Q, .k5 G J L O R, .k5 G J L O T, .k5 G J L Q R, .k5 G J L Q T, .k5 G J M O Q, .k5 G J M O R,
  .k5 G J M O S, .k5 G J M Q R, .k5 G J R S T, .k5 G K M O Q, .k5 G K Q S T, .k5 G L M O Q, .k5 G L O S T, .k5 G L Q S T,
  .k5 G L R S T, .k5 G M Q S T, .k5 G M R S T, .k5 G Q R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R
]
private def sp27 : List (OrigSpec) := [
  .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R,
  .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T,
  .k5 I J L M O, .k5 I J L M Q, .k5 I J L M R, .k5 I J L O Q, .k5 I J L O R, .k5 I J L O T, .k5 I J L Q R, .k5 I J L Q S,
  .k5 I J M O Q, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q T, .k5 I J M S T, .k5 I J O Q T, .k5 I J O S T, .k5 I J Q S T
]
private def sp28 : List (OrigSpec) := [
  .k5 I J R S T, .k5 I K M O Q, .k5 I K M O S, .k5 I K M Q R, .k5 I K M S T, .k5 I K O Q T, .k5 I K O S T, .k5 I K Q S T,
  .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q T, .k5 I L M R T, .k5 I L M S T,
  .k5 I L O Q T, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M Q R T,
  .k5 I M Q S T, .k5 I M R S T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 J K M O Q, .k5 J M R S T, .k5 J O R S T
]
private def sp29 : List (OrigSpec) := [
  .k5 J Q R S T, .k5 K M O Q R, .k5 K M O S T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q T,
  .k5 L M O S T, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O Q S T,
  .k5 M O R S T, .k5 M Q R S T, .k6 A B D E I J, .k6 A B D E J K, .k6 A B D E K M, .k6 A B D E K O, .k6 A B D E K S, .k6 A B D E K T,
  .k6 A B D E M O, .k6 A B D E M R, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E O R, .k6 A B D E O S, .k6 A B D E O T
]
private def sp30 : List (OrigSpec) := [
  .k6 A B D E R S, .k6 A B D E R T, .k6 A B D E S T, .k6 A B D F I J, .k6 A B D F J K, .k6 A B D F K M, .k6 A B D F K O, .k6 A B D F K S,
  .k6 A B D F M O, .k6 A B D F O S, .k6 A B D G I J, .k6 A B D I J O, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D K R S, .k6 A B D K S T,
  .k6 A B E F J K, .k6 A B E F K M, .k6 A B E F K O, .k6 A B E F K S, .k6 A B E F M O, .k6 A B E F M R, .k6 A B E F M S, .k6 A B E F O R,
  .k6 A B E F O S, .k6 A B E F Q R, .k6 A B E F R S, .k6 A B E F S T, .k6 A B E J K M, .k6 A B E J K O, .k6 A B E J K R, .k6 A B E J K S
]
private def sp31 : List (OrigSpec) := [
  .k6 A B E K R S, .k6 A B E K R T, .k6 A B E K S T, .k6 A B E M O S, .k6 A B E M R S, .k6 A B E M S T, .k6 A B E O Q R, .k6 A B E O R S,
  .k6 A B E O S T, .k6 A B F G I J, .k6 A B F M O S, .k6 A B F M Q R, .k6 A B F M R S, .k6 A B J M Q S, .k6 A B J M R S, .k6 A B K M O S,
  .k6 A B K M Q T, .k6 A B K O Q R, .k6 A B M O R S, .k6 A B O Q R S, .k6 A B O Q R T, .k6 A D E J S T, .k6 A D E K S T, .k6 A D E M O S,
  .k6 A D E M S T, .k6 A D F J K O, .k6 A D F J K S, .k6 A D F K R T, .k6 A D G J K M, .k6 A D G J K O, .k6 A D G J K R, .k6 A D G J K S
]
private def sp32 : List (OrigSpec) := [
  .k6 A D G J M O, .k6 A D G J O S, .k6 A D J K M O, .k6 A E F G I J, .k6 A E F J K M, .k6 A E F J K O, .k6 A E F J K R, .k6 A E F J K S,
  .k6 A E F K M O, .k6 A E F K M S, .k6 A E F K O S, .k6 A E F K R S, .k6 A E F K S T, .k6 A E F M O Q, .k6 A E F M O S, .k6 A E F M R S,
  .k6 A E F M S T, .k6 A E F O Q R, .k6 A E F O S T, .k6 A E G J K M, .k6 A E J K S T, .k6 A E J M O S, .k6 A E J M R S, .k6 A E K L Q R,
  .k6 A E K M Q R, .k6 A E K M R S, .k6 A E K Q R S, .k6 A E M O Q R, .k6 A E M O S T, .k6 A E O Q R S, .k6 A E O Q R T, .k6 A F G J K M
]
private def sp33 : List (OrigSpec) := [
  .k6 A F K L Q R, .k6 A F K M O S, .k6 A F K M Q R, .k6 A F M O Q R, .k6 A F M O R S, .k6 A F O Q R S, .k6 A F O Q R T, .k6 A K M O Q R,
  .k6 A K M O Q T, .k6 A K O Q R S, .k6 A K O Q R T, .k6 A M O Q R S, .k6 B D E G I J, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J K R,
  .k6 B D E J K S, .k6 B D E J K T, .k6 B D E J M O, .k6 B D E J R S, .k6 B D E K O Q, .k6 B D E K R S, .k6 B D E K R T, .k6 B D E K S T,
  .k6 B D E M O Q, .k6 B D E M O S, .k6 B D E M R S, .k6 B D E M S T, .k6 B D E O Q R, .k6 B D E O R S, .k6 B D E O S T, .k6 B D F G I J
]
private def sp34 : List (OrigSpec) := [
  .k6 B D F J K M, .k6 B D F J K O, .k6 B D F J K R, .k6 B D F J K S, .k6 B D F J K T, .k6 B D F J M O, .k6 B D F K R S, .k6 B D F K S T,
  .k6 B D F M O S, .k6 B D F M R S, .k6 B D F M S T, .k6 B D G I J M, .k6 B D G I J R, .k6 B D G I M Q, .k6 B D G J K M, .k6 B D G J K O,
  .k6 B D G J L M, .k6 B D G J M O, .k6 B D G J Q R, .k6 B D G J Q S, .k6 B D I M R S, .k6 B D J M Q S, .k6 B D K M O S, .k6 B D K O Q R,
  .k6 B E F G I J, .k6 B E F J K M, .k6 B E F J K O, .k6 B E F J K R, .k6 B E F J K S, .k6 B E F J M O, .k6 B E F K M O, .k6 B E F K M S
]
private def sp35 : List (OrigSpec) := [
  .k6 B E F K O Q, .k6 B E F K O S, .k6 B E F K R S, .k6 B E F K S T, .k6 B E F M O S, .k6 B E F M Q S, .k6 B E F M R S, .k6 B E F M S T,
  .k6 B E F O R S, .k6 B E F O S T, .k6 B E J K M O, .k6 B E J K M R, .k6 B E J K O R, .k6 B E J K O S, .k6 B E J K R S, .k6 B E J K S T,
  .k6 B E J M O S, .k6 B E J M R S, .k6 B E K L Q R, .k6 B E K M O S, .k6 B E K M Q R, .k6 B E K M Q S, .k6 B E K M R S, .k6 B E K O Q R,
  .k6 B E M O Q R, .k6 B E M Q R S, .k6 B E O Q R S, .k6 B F G I J S, .k6 B F G I L M, .k6 B F K L Q R, .k6 B F K M O S, .k6 B F M O Q R
]
private def sp36 : List (OrigSpec) := [
  .k6 B F M O R S, .k6 B F O Q R S, .k6 B F O Q R T, .k6 B I K M O S, .k6 B J K O S T, .k6 B K M O Q R, .k6 B K M O Q T, .k6 B K M Q R S,
  .k6 B K O Q R S, .k6 B K O Q R T, .k6 B M O Q R S, .k6 D E K M O S, .k6 D F G I J M, .k6 D F J K M O, .k6 D F J K O S, .k6 D F J K O T,
  .k6 D F J K Q T, .k6 D F J K R S, .k6 D F J K R T, .k6 D F J K S T, .k6 D F J M O S, .k6 D F K M O Q, .k6 D F K M R S, .k6 D G I J M O,
  .k6 D G J L M R, .k6 D I K M O S, .k6 D I K M Q S, .k6 D J K M R S, .k6 D K M O Q R, .k6 D M O Q R S, .k6 E F G I J M, .k6 E F G I J O
]
private def sp37 : List (OrigSpec) := [
  .k6 E F G I K M, .k6 E F G I K R, .k6 E F G I L M, .k6 E F G I L R, .k6 E F G J K M, .k6 E F G J K O, .k6 E F G J K R, .k6 E F I M O S,
  .k6 E F J K M O, .k6 E F J K M Q, .k6 E F J K M R, .k6 E F J K M S, .k6 E F J K M T, .k6 E F J K O Q, .k6 E F J K O R, .k6 E F J K O S,
  .k6 E F J K O T, .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J K Q T, .k6 E F J K R S, .k6 E F J K R T, .k6 E F J K S T, .k6 E F J L Q R,
  .k6 E F J L Q S, .k6 E F J M O S, .k6 E F J M Q S, .k6 E F J M R S, .k6 E F J M S T, .k6 E F J O Q R, .k6 E F J O R S, .k6 E F J O S T
]
private def sp38 : List (OrigSpec) := [
  .k6 E F J Q S T, .k6 E F K L O S, .k6 E F K L Q R, .k6 E F K L Q S, .k6 E F K M O Q, .k6 E F K M O S, .k6 E F K M Q R, .k6 E F K M Q S,
  .k6 E F K M R S, .k6 E F K M R T, .k6 E F K M S T, .k6 E F K O Q R, .k6 E F K Q R S, .k6 E F M O Q R, .k6 E F M O Q S, .k6 E F M O R S,
  .k6 E F M O S T, .k6 E F M Q R S, .k6 E F O Q R S, .k6 E F O Q R T, .k6 E G I J M O, .k6 E G I K M O, .k6 E G I M O S, .k6 E G I M Q S,
  .k6 E G J K M S, .k6 E G J K O S, .k6 E G J K Q S, .k6 E G J K R S, .k6 E G J M O S, .k6 E G J M Q S, .k6 E I M O Q R, .k6 E I O Q R T
]
private def sp39 : List (OrigSpec) := [
  .k6 E J K M O S, .k6 E J K M Q R, .k6 E J K M Q S, .k6 E J K M R S, .k6 E J K O S T, .k6 E J L O Q R, .k6 E J M O Q R, .k6 E J M O R S,
  .k6 E J M O S T, .k6 E J M Q R S, .k6 E J O Q R S, .k6 E K L O Q R, .k6 E K M O Q R, .k6 E K M O Q T, .k6 E K M O R S, .k6 E K M Q R S,
  .k6 E K O Q R S, .k6 E K O Q R T, .k6 E M O Q R S, .k6 F G I J M O, .k6 F G I J M R, .k6 F G I J Q R, .k6 F G I K M O, .k6 F G I K M T,
  .k6 F G I K Q R, .k6 F G I K S T, .k6 F G I L M R, .k6 F G I L O R, .k6 F G I L Q R, .k6 F G I L R S, .k6 F G I M O R, .k6 F G I M O S
]
private def sp40 : List (OrigSpec) := [
  .k6 F G I M Q S, .k6 F G I M R S, .k6 F G I O Q R, .k6 F G I O R S, .k6 F G I Q R S, .k6 F G I Q R T, .k6 F G J K M O, .k6 F G J K M Q,
  .k6 F G J K M R, .k6 F G J K M S, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K R S, .k6 F G J K S T, .k6 F G J L M R, .k6 F G J L O R,
  .k6 F G J L Q R, .k6 F G J M O S, .k6 F G J M Q S, .k6 F G J M R S, .k6 F G K L O R, .k6 F G K L Q R, .k6 F G K M Q S, .k6 F G K M R S,
  .k6 F G K O Q R, .k6 F G O Q R S, .k6 F I L M R S, .k6 F I L O Q R, .k6 F I M O Q R, .k6 F I M Q R S, .k6 F I O Q R S, .k6 F J K M O S
]
private def sp41 : List (OrigSpec) := [
  .k6 F J K M Q S, .k6 F J K M R S, .k6 F J K M S T, .k6 F J K O Q R, .k6 F J K O Q T, .k6 F J K O R S, .k6 F J K O S T, .k6 F J L M R S,
  .k6 F J L O Q R, .k6 F J L O R S, .k6 F J L O S T, .k6 F J L Q R S, .k6 F J M O Q R, .k6 F J M O S T, .k6 F J M Q R S, .k6 F J O Q R S,
  .k6 F J O Q R T, .k6 F K L O Q R, .k6 F K L O R S, .k6 F K L Q R S, .k6 F K M O Q R, .k6 F K M O Q T, .k6 F K M O R S, .k6 F K M O S T,
  .k6 F K M Q R S, .k6 F K O Q R S, .k6 F K O Q R T, .k6 F M O Q R S, .k6 F M O Q R T, .k6 G J K M R S, .k6 G J K O S T, .k6 J M O Q R T
]
private def sp42 : List (OrigSpec) := [
  .k6 K L O Q R S, .k6 K L O Q R T, .k6 K M O Q R S, .k6 K M O Q R T, .j44 A G E F B D, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G,
  .j44 A I E F B D, .j44 A I E F D G, .j44 A J B D G I, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E G I, .j44 A J B F B D, .j44 A J B F D G,
  .j44 A J B F D I, .j44 A J D E G I, .j44 A J D F B G, .j44 A J D F G I, .j44 A J E F B D, .j44 A J E F B G, .j44 A J E F B I, .j44 A J E F D G,
  .j44 A J E F D I, .j44 A J E G B D, .j44 A J E G D I, .j35 A J B D G I, .j35 A J B F G I, .j35 A J E B D G, .j35 A J E B D I, .j35 A J E B G I
]
private def sp43 : List (OrigSpec) := [
  .j35 A J E D G I, .j35 A J F B D G, .j35 A J F B D I, .j44 A K B D F J, .j44 A K E F B D, .j44 A K E F D G, .j35 A K B D E J, .j35 A K E B D F,
  .j35 A K E B D J, .j35 A K F B E G, .j35 A K F B E J, .j35 A K F E G J, .j44 A L E J B D, .j44 A M D E G L, .j44 A M D F I J, .j35 A M B E F K,
  .j35 A M E B D F, .j35 A M E B D I, .j35 A M E B F K, .j35 A M E B J K, .j35 A M E D F K, .j35 A M E F J K, .j35 A M E G I J, .j35 A M F B E K,
  .j35 A M F E G K, .j35 A M F E J K, .j35 A M K B D E, .j35 A M K B D I, .j35 A M K B D J, .j35 A M K B E F, .j35 A M K B E J, .j35 A M K D F I
]
private def sp44 : List (OrigSpec) := [
  .j35 A M K D F J, .j35 A M K E F J, .j35 A M K E J K, .j44 A O E J D L, .j35 A O B E F K, .j35 A O B E F M, .j35 A O E B D F, .j35 A O E B F K,
  .j35 A O E B J K, .j35 A O E D F K, .j35 A O E D F M, .j35 A O E F J K, .j35 A O F B E G, .j35 A O F B E K, .j35 A O F E G K, .j35 A O F F J K,
  .j35 A O K B D E, .j35 A O K B D I, .j35 A O K B D J, .j35 A O K B E F, .j35 A O K B E J, .j35 A O K D E I, .j35 A O K E F J, .j35 A O K E F M,
  .j35 A O K E G J, .j35 A O K E J M, .j35 A O K I J M, .j35 A O M B D E, .j35 A O M B E F, .j35 A O M D J K, .j35 A O M E F K, .j44 B I D F F G
]
private def sp45 : List (OrigSpec) := [
  .j44 B I E F D G, .j44 B J D F G I, .j44 B J E F D G, .j44 B J E F D I, .j44 B J E F E I, .j44 B J E F G I, .j44 B J E G D I, .j35 B J E D F I,
  .j35 B J E D G I, .j35 B J E F G I, .j35 B J F D G I, .j44 B K E F D G, .j35 B K D D E J, .j35 B K E D F J, .j35 B K F D E J, .j35 B K F E G J,
  .j44 B L D J G I, .j44 B L E J D I, .j44 B L E J G I, .j44 B L E K D I, .j44 B L F J D I, .j44 B L F K D I, .j44 B L J K G I, .j35 B L K D G I,
  .j44 B M D F G K, .j44 B M D F G L, .j44 B M D G I J, .j44 B M D J G L, .j44 B M D K I L, .j44 B M E F D I, .j44 B M E F D J, .j44 B M E F I J
]
private def sp46 : List (OrigSpec) := [
  .j44 B M E J D I, .j44 B M E J D L, .j44 B M E K D I, .j44 B M E K D J, .j44 B M E K D L, .j44 B M F J D I, .j44 B M F K D I, .j44 B M F K G I,
  .j44 B M G J D I, .j44 B M J K D I, .j44 B M J K E F, .j35 B M E D F K, .j35 B M E D G I, .j35 B M E D G J, .j35 B M E D G K, .j35 B M E D G L,
  .j35 B M E D I J, .j35 B M E D I K, .j35 B M E D J K, .j35 B M E D J L, .j35 B M E E J K, .j35 B M E F J K, .j35 B M E G I K, .j35 B M E G J K,
  .j35 B M F D G K, .j35 B M F E G K, .j35 B M F E J K, .j35 B M F E J L, .j35 B M J D F I, .j35 B M J E I L, .j35 B M K D E J, .j35 B M K D E L
]
private def sp47 : List (OrigSpec) := [
  .j35 B M K D F I, .j35 B M K D F J, .j35 B M K D F L, .j35 B M K D G I, .j35 B M K D G J, .j35 B M K D G L, .j35 B M K D I L, .j35 B M K D J L,
  .j35 B M K E F I, .j35 B M K E F J, .j35 B M K E F L, .j35 B M K E I L, .j35 B M K E J L, .j35 B M K E K L, .j35 B M K F J K, .j44 B O D F F M,
  .j44 B O E F F M, .j44 B O E K F I, .j44 B O E M F I, .j35 B O E D F K, .j35 B O E D G J, .j35 B O E D I J, .j35 B O E D J M, .j35 B O E F J K,
  .j35 B O E G J K, .j35 B O F D G J, .j35 B O F D J K, .j35 B O F E G K, .j35 B O F E J K, .j35 B O K D E J, .j35 B O K D E L, .j35 B O K D E M
]
private def sp48 : List (OrigSpec) := [
  .j35 B O K D F J, .j35 B O K D F L, .j35 B O K D F M, .j35 B O K D G I, .j35 B O K D I M, .j35 B O K D J M, .j35 B O K E F J, .j35 B O K E F M,
  .j35 B O K E I M, .j35 B O K E J M, .j35 B O K F K M, .j35 B O K I J M, .j35 B O M E F K, .j35 B O M E J K, .j35 B O M E J L, .j44 B Q K O D I,
  .j35 B Q O E J K, .j35 B Q O E J M, .j44 B T E F F O, .j44 B T E F F R, .j44 D J E F G I, .j35 D J E F G I, .j35 D J G F G I, .j44 D K E F F J,
  .j44 D K E F G J, .j44 D L E F G I, .j44 D L E F G J, .j44 D L E J G I, .j44 D L E K G I, .j44 D L F J G I, .j44 D L F K G I, .j44 D L J K G I
]
private def sp49 : List (OrigSpec) := [
  .j35 D L J F G I, .j44 D M E F G I, .j44 D M E F G J, .j44 D M E F G K, .j44 D M E F G L, .j44 D M E F I J, .j44 D M E F I K, .j44 D M E F I L,
  .j44 D M E F J K, .j44 D M E F J L, .j44 D M E J G I, .j44 D M E J G L, .j44 D M E K F I, .j44 D M E K F J, .j44 D M E K F L, .j44 D M E K G I,
  .j44 D M E K G L, .j44 D M E K I L, .j44 D M F J G I, .j44 D M F J G L, .j44 D M F J I L, .j44 D M F K G I, .j44 D M F K G J, .j44 D M F K G L,
  .j44 D M F K I L, .j44 D M G J I L, .j44 D M G K I L, .j35 D M E F G I, .j35 D M E F G L, .j35 D M E F I L, .j35 D M E F J K, .j35 D M E F J L
]
private def sp50 : List (OrigSpec) := [
  .j35 D M E G I J, .j35 D M E G I K, .j35 D M E G I L, .j35 D M E G J K, .j35 D M E G J L, .j35 D M J F G L, .j35 D M K F G I, .j44 D O E F G J,
  .j44 D O E F J K, .j44 D O E F J L, .j44 D O E J G L, .j44 D O E K F I, .j44 D O E K F J, .j44 D O E K I L, .j44 D O E K I M, .j44 D O E M F J,
  .j44 D O E M G I, .j44 D O E M G L, .j44 D O E M I L, .j44 D O E M J K, .j44 D O E M J L, .j44 D O F J I L, .j44 D O F K G L, .j44 D O F K I L,
  .j44 D O F M I L, .j44 D O F M J K, .j44 D O F M J L, .j44 D O G K J L, .j44 D O J L F G, .j35 D O E F J K, .j35 D O E F J M, .j35 D O E G I J
]
private def sp51 : List (OrigSpec) := [
  .j35 D O E G J K, .j35 D O E G J L, .j35 D O E G K M, .j35 D O E J K M, .j35 D O K F I M, .j35 D O M F J K, .j44 D Q E F G J, .j44 D Q E K I M,
  .j44 D Q E M J L, .j44 D Q E O F M, .j44 D Q E O G L, .j44 D Q E O I L, .j44 D Q E O I M, .j44 D Q E O J K, .j44 D Q E O J L, .j44 D Q F I J M,
  .j44 D Q F M G K, .j44 D Q F M G L, .j44 D Q F O G I, .j44 D Q F O I K, .j44 D Q F O I M, .j44 D Q F O J K, .j44 D Q G I I L, .j44 D Q J K I M,
  .j44 D Q J M F L, .j44 D Q J O I M, .j44 D R E F I O, .j44 D R E F I Q, .j44 D R E F L M, .j44 D R E F L O, .j44 D R E F L Q, .j44 D R E K G Q
]
private def sp52 : List (OrigSpec) := [
  .j44 D R F J G Q, .j44 D R F J I Q, .j44 D R F L G Q, .j44 D R F M G L, .j44 D R F M G Q, .j44 D R I L F Q, .j44 D R I L G Q, .j44 D R I M F L,
  .j44 D R I M F Q, .j44 D R J K G Q, .j44 D R J K I O, .j44 D R J K I Q, .j44 D R J L G Q, .j44 D R J M G L, .j44 D R J M G Q, .j44 D R J M I Q,
  .j35 D R E F O Q, .j35 D R E G I Q, .j35 D R E J K O, .j35 D R E J L M, .j35 D R E K M Q, .j35 D R K G I L, .j35 D S E F K R, .j35 D S E F M O,
  .j35 D S E F M R, .j35 D S E G I J, .j35 D S E G M O, .j35 D S E J K O, .j35 D S E J K Q, .j35 D S E J K R, .j35 D S E J M O, .j35 D S E J M R
]
private def sp53 : List (OrigSpec) := [
  .j35 D S E K M R, .j35 D S K J L R, .j35 E J F F G I, .j44 E L J K F G, .j35 E L K F G I, .j35 E M F F G I, .j35 E M F F J K, .j35 E M F F J L,
  .j35 E M F G I K, .j35 E M F G I L, .j35 E M F G J K, .j35 E M F G J L, .j35 E M F G K L, .j35 E M J F G I, .j35 E M J F G L, .j35 E M J F I L,
  .j35 E M J F J K, .j35 E M K F G I, .j35 E M K F G L, .j35 E M K F I L, .j35 E M K F J K, .j35 E M K F J L, .j35 E M K G I L, .j44 E O J L F G,
  .j44 E O J M F G, .j44 E O J M F L, .j44 E O J M G L, .j44 E O J M I L, .j35 E O F F G I, .j35 E O F F J K, .j35 E O F G I K, .j35 E O F G I M
]
private def sp54 : List (OrigSpec) := [
  .j35 E O F G J K, .j35 E O F G J M, .j35 E O F J K M, .j35 E O I F J K, .j35 E O J F J K, .j35 E O J G I M, .j35 E O J G L M, .j35 E O K F G I,
  .j35 E O K F I L, .j35 E O K F I M, .j35 E O K F J K, .j35 E O K F J L, .j35 E O K F J M, .j35 E O K G J M, .j35 E O M F G L, .j35 E O M F I L,
  .j35 E O M F J K, .j35 E O M F J L, .j44 E Q I O F L, .j44 E Q J M F G, .j44 E Q J O F G, .j44 E Q J O F I, .j44 E Q J O F L, .j44 E Q J O F M,
  .j44 E Q J O G I, .j44 E Q J O G L, .j44 E Q J O I L, .j44 E Q K O I M, .j35 E Q K F I M, .j35 E Q M F G K, .j35 E Q M G I L, .j35 E Q O F G I
]
private def sp55 : List (OrigSpec) := [
  .j35 E Q O F I M, .j35 E Q O F J K, .j35 E Q O F J L, .j35 E Q O F J M, .j35 E Q O J K M, .j35 E R F G I M, .j35 E R F J K O, .j35 E R F J L O,
  .j35 E R F J L Q, .j35 E R F J M O, .j35 E R F J M Q, .j35 E R F J O Q, .j35 E R F K L Q, .j35 E R F K M Q, .j35 E R J F G L, .j35 E R K G I Q,
  .j35 E R K G O Q, .j35 E R K J L Q, .j35 E R K M O Q, .j35 E R M F J K, .j35 E R M G I Q, .j35 E R M J L Q, .j35 E R M K L Q, .j35 E R M K O Q,
  .j35 E R O F J K, .j35 E R O K M Q, .j44 E S J O F J, .j44 E S K M F K, .j35 E S F J K O, .j35 E S F J K R, .j35 E S F J L M, .j35 E S F J M R
]
private def sp56 : List (OrigSpec) := [
  .j35 E S F K L Q, .j35 E S F K M R, .j35 E S K F J K, .j35 E S K F J O, .j35 E S K F J R, .j35 E S K F K R, .j35 E S K F L R, .j35 E S K F M O,
  .j35 E S K F M Q, .j35 E S K F M R, .j35 E S K G O R, .j35 E S K G Q R, .j35 E S K I L R, .j35 E S K J L R, .j35 E S K J M O, .j35 E S K J M Q,
  .j35 E S K J M R, .j35 E S K O Q R, .j35 E S M F J K, .j35 E S M F J O, .j35 E S M F J R, .j35 E S M F K R, .j35 E S M F M O, .j35 E S M F M R,
  .j35 E S M J K O, .j35 E S M J L O, .j35 E S M J O R, .j35 E S M O Q R, .j35 E S O F J K, .j35 E S O F M R, .j35 E S O J M R, .j35 E S O K M Q
]
private def sp57 : List (OrigSpec) := [
  .j35 E S O K M R, .j35 E S O K Q R, .j35 E S O M Q R, .j35 E S R F M R, .j44 E T J O F J, .j44 E T K O F J, .j44 E T K O O S, .j44 E T R S F R,
  .j35 E T K F J K, .j35 E T K O Q R, .j35 E T M F O S, .j35 E T O F M S, .j35 E T O F O S, .j35 E T R M O Q, .j35 E T S F K R, .j35 E T S F M O,
  .j35 E T S F M R, .j35 E T S K O Q, .j35 E T S M O Q, .j35 E T S O Q R, .j35 F M J G I L, .j35 F M K G I J, .j35 F M K G I L, .j35 F M K G J L,
  .j44 F O J L G I, .j44 F O J M G I, .j44 F O J M G L, .j44 F O J M I L, .j44 F O K M G I, .j44 F O K M J L, .j35 F O J G I M, .j35 F O K G I L
]
private def sp58 : List (OrigSpec) := [
  .j35 F O K G I M, .j35 F O K G J L, .j35 F O K G J M, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G J K, .j35 F O M G J L,
  .j35 F O M G K L, .j44 F Q I M G L, .j44 F Q I O G L, .j44 F Q J M G I, .j44 F Q J M G L, .j44 F Q J O G I, .j44 F Q J O G L, .j44 F Q J O I L,
  .j44 F Q J O I M, .j44 F Q K O J L, .j44 F Q M O G I, .j44 F Q M O G L, .j44 F Q M O I J, .j44 F Q M O I K, .j44 F Q M O J K, .j44 F Q M O J L,
  .j35 F Q M G I L, .j35 F Q O G I J, .j35 F Q O G I K, .j35 F Q O G I L, .j35 F Q O G I M, .j35 F Q O G J K, .j35 F Q O G J L, .j35 F Q O G J M
]
private def sp59 : List (OrigSpec) := [
  .j35 F Q O G K L, .j35 F Q O I K M, .j35 F Q O J K M, .j44 F R I L G Q, .j44 F R I M G L, .j44 F R I M G Q, .j44 F R I O G Q, .j44 F R J L G Q,
  .j44 F R J M G L, .j44 F R J M G Q, .j44 F R J O G Q, .j44 F R K M J Q, .j44 F R L M G Q, .j44 F R M O G L, .j44 F R M O G Q, .j44 F R M Q G I,
  .j44 F R M Q G L, .j44 F R M Q J L, .j35 F R J G I Q, .j35 F R J L O Q, .j35 F R K G I J, .j35 F R K G I O, .j35 F R K G I Q, .j35 F R K G O Q,
  .j35 F R K I L Q, .j35 F R K J L M, .j35 F R K J L Q, .j35 F R K L O Q, .j35 F R K M O Q, .j35 F R M G I J, .j35 F R M G I K, .j35 F R M G I L
]
private def sp60 : List (OrigSpec) := [
  .j35 F R M G I O, .j35 F R M G I Q, .j35 F R M G L Q, .j35 F R M I O Q, .j35 F R M J L O, .j35 F R M J L Q, .j35 F R M K L Q, .j35 F R O G I Q,
  .j35 F R O K L Q, .j44 F S I Q L R, .j44 F S K M J Q, .j44 F S K M M O, .j44 F S M O I Q, .j44 F S M O I R, .j44 F S M O J K, .j44 F S M Q J K,
  .j35 F S J G M Q, .j35 F S J O Q R, .j35 F S K G M R, .j35 F S K J L O, .j35 F S K J M O, .j35 F S K J M Q, .j35 F S K J M R, .j35 F S K M O R,
  .j35 F S K M Q R, .j35 F S K O Q R, .j35 F S M J K O, .j35 F S M J K R, .j35 F S M J L O, .j35 F S M J L Q, .j35 F S M J L R, .j35 F S M K L R
]
private def sp61 : List (OrigSpec) := [
  .j35 F S M O Q R, .j35 F S O G M Q, .j35 F S O J K Q, .j35 F S O J L Q, .j35 F S O J M Q, .j35 F S O J M R, .j35 F S O K L R, .j35 F S O K M Q,
  .j35 F S O K M R, .j35 F S O K Q R, .j35 F S O M Q R, .j35 F S R J L M, .j35 F S R K M O, .j44 F T K O I L, .j44 F T M O G I, .j44 F T M O I L,
  .j44 F T M O J K, .j44 F T M O O Q, .j44 F T M O Q R, .j44 F T O S G I, .j44 F T R S G I, .j44 F T R S I L, .j35 F T J O Q R, .j35 F T S G I L,
  .j35 F T S J L Q, .j35 F T S J M R, .j35 F T S K L Q, .j35 F T S K O Q, .j35 F T S M O Q, .j35 F T S M O R, .j35 F T S O Q R, .j44 G M J K I L
]
private def sp62 : List (OrigSpec) := [
  .j44 G O J K I L, .j44 G O J M I L, .j44 G Q J O I K, .j44 G Q J O I L, .j44 G Q M O I L, .j44 G Q M O J L, .j44 G R I M I L, .j44 G R I M L Q,
  .j44 G R I M O Q, .j44 G R J K I L, .j44 G R J K I Q, .j44 G R J M I L, .j44 G R J M I Q, .j44 G R J O I K, .j44 G R K M I O, .j44 G R K M I Q,
  .j44 G R M O L Q, .j44 G S I O L R, .j44 G S I O Q R, .j44 G S I Q Q R, .j44 G S J K I Q, .j44 G S J O M Q, .j44 G S L O M R, .j44 G S M O Q R,
  .j44 I Q J K L O, .j44 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q
]
private def sp63 : List (OrigSpec) := [
  .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J O L Q, .j44 I R K M L Q, .j35 I R J M O Q, .j44 I S J K L O, .j44 I S J K L Q, .j44 I S J K L R,
  .j44 I S J K M O, .j44 I S J K M Q, .j44 I S J K M R, .j44 I S J K O R, .j44 I S J K Q R, .j44 I S J M L O, .j44 I S J O M Q, .j44 I S J O M R,
  .j44 I S J O Q R, .j44 I S J Q Q R, .j44 I S K M M O, .j44 I S K O M R, .j44 I S K Q M R, .j44 I S M Q Q R, .j35 I S J L Q R, .j35 I S J O Q R,
  .j35 I S K O Q R, .j44 I T J K L M, .j44 I T J K O S, .j44 I T J K Q R, .j44 I T J K Q S, .j44 I T K Q Q R, .j35 J R K L O Q, .j35 J R K M O Q
]
private def sp64 : List (OrigSpec) := [
  .j35 J S K K M O, .j35 J S K L M R, .j35 J S K M O Q, .j35 J S K M O R, .j35 J S K M Q R, .j35 J S K O Q R, .j35 J S O M Q R, .j44 J T M O Q S,
  .j35 J T K M O S, .j35 J T K M Q R, .j35 J T K O Q R, .j35 J T K O Q S, .j44 K R M O L Q, .j35 K R M L O Q, .j35 K R O M O Q, .j44 K S M O L Q,
  .j44 K S M O L R, .j44 K S M O Q R, .j44 K S M Q L R, .j35 K S M L O Q, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R,
  .j35 K S O M Q R, .j35 K S R L O Q, .j35 K S R M O Q, .j35 K S R O Q R, .j44 K T M O Q R, .j44 K T M Q Q R, .j44 K T M R O Q, .j44 K T M S O Q
]
private def sp65 : List (OrigSpec) := [
  .j44 K T M S Q R, .j44 K T M S Q S, .j44 K T O S Q R, .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S M O, .j44 K T R S O Q, .j44 K T R S Q R,
  .j35 K T M L Q R, .j35 K T M O Q R, .j35 K T O L Q R, .j35 K T O L Q S, .j35 K T Q O Q R, .j35 K T R M O Q, .j35 K T S L O Q, .j35 K T S M O Q,
  .j35 K T S O Q R, .j44 L S M O Q R, .j44 L S M Q Q R, .j44 L T M O Q R, .j44 L T O S Q R, .j44 L T R S O Q, .j35 M S R O Q R, .j44 M T Q S O Q,
  .j44 M T R S O Q, .j35 M T S O Q R, .j44 O T R S Q R, .j44 O T R S Q S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))))) (.node (.node (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))) (.node (.node (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56)))) (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))) (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P F M S,N E M O,P J K O,P M S T,P D G J,P E F M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A R M,k F B Q,k F J E,k E E J,k I R Q,k A R L,k G M S,k I D A,k F F J,k D A S,k I G T,k G I A,k D J B]), ([N B D J,P J L Q,N F M S,P Q R S,P M S T,N G J K,N J K R,N A M O,N E M O,P J K O],[k A A A,k A A J,k A A K,k A A M,k A A O,k D J D,k D L M,k E E M,k I R Q,k A A L,k G M L,k I G T,k A E S,k D M M,k I D A,k F F J,k D A S,k D G M,k J D J,k G M J,k J R G,k I J M,k E M D,k D E I,k J M M]),
  ([N B D G,N A M O,P F K O,P E F O,P O S T,N G J K,N J K R,P B D J,N E F J],[k A A A,k A A B,k A A M,k A A O,k E E M,k E F O,k D D I,k I D A,k D A S,k D G M,k A A Q,k G I A,k J R G,k G M K,k F B S,k G M M,k E M D,k D J O,k J O D]), ([P M O Q,P M S T,P Q R S,P O S T,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B J A,k E D G,k E E J,k E I L,k E I M,k E I O,k A A L,k B I T,k A T T,k F E J,k F L I,k F M L,k F T S,k G F J,k G F Q,k G F S,k K F D,k D O J,k E J T,k E I R,k J G E,k G D S,k K D B,k K D D,k E G K,k E J D,k B B M,k G E B,k I J B,k I R Q,k J G D,k B B L,k A I Q,k I D A,k D T I,k D Q M,k D S M,k K F K,k I B L,k J G A,k B E S,k J M Q,k B K L,k D O O,k E L F,k J M J,k K F L,k K F M,k G M S,k G M K,k I B K,k G G J,k D M T,k D D R,k J M O,k J K O,k E M D]),
  ([N A D G,P B E F,P L R S,P M S T,N M O Q,N D G I],[k A A A,k A A B,k A A G,k A A M,k A B O,k D D R,k D D T,k E I O,k A A F,k G A L,k J G S,k E L G,k D E G,k J F D,k I E E,k F J A,k F J E,k K B Q,k J M O,k F I M,k D M T]), ([P G I L,P E F J,P Q R S,P O S T,P G J K,P M S T,P I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k E D G,k J F A,k J F D,k A O M,k A A L,k A T T,k A O S,k F R I,k E J A,k K D D,k F O F,k E J D,k I Q L,k J G D,k F R S,k F R Q,k J I L,k K B R,k E J I]),
  ([N F O Q,P J K M,P O S T,P G J K,P F M O,P Q R S,N D E G,P J L Q],[k A A A,k A A B,k A A G,k E D G,k A T T,k G B D,k J I L,k J I M,k E J I,k D O S,k K B R,k I O I,k F R Q]), ([P J K M,N A E G,P G J K,P J K O,P E M O,P Q R S,P O S T,P F M O,N D E G,N M O Q],[k A A A,k A A B,k A A G,k A A M,k G F M,k B J A,k E A G,k E D G,k E I M,k A A L,k B I T,k A T T,k K D E,k G B D,k E K D,k E K R,k K F S,k F R S,k A R F,k I Q Q,k I E D,k G I I,k D E E]),
  ([P F O Q,N D I L,N A E G,P B D J,P G J K,P J K O,P E G K,P Q R S],[k A A A,k A A B,k A A M,k B I F,k E A G,k A A L,k B I E,k F K R,k F R S,k I A J,k I Q Q,k G I G,k G O D,k D B D]), ([P E G K,P J K O,P B D J,P G J K,N D I L,P F O Q,P Q R S],[k A A M,k B I F,k K G A,k A A L,k B I E,k F E B,k G L M]),
  ([P J K O,P G J K,N M O Q,P M R S,N D E G,P B D J,P F O Q,P Q R S,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k B I F,k B E J,k B F K,k B J A,k E A G,k E D G,k A A F,k F F R,k A A L,k B I E,k B E K,k B A D,k B I T,k A T T,k E L G,k A I Q,k F E B,k F K R,k F R S,k B A M,k D Q M,k I A I,k A R I,k I Q Q,k G D G,k I A K,k I E E,k D Q F,k K G B,k D Q B,k G D E,k E B B,k G B D,k E K R,k I E D,k D E E,k D I J,k G G K,k G O D,k G L K]), ([P G J K,P F O Q,N D G I,P Q R T,N M O Q,P M R S,P B D J,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B E J,k D S L,k E A G,k A K J,k A A F,k A A L,k D A L,k B E K,k B A A,k A K K,k E L G,k F R T,k J M G,k A E J,k A I J,k A R I,k K G D,k I E E,k E J D,k G F G,k K D J,k K E Q,k D O B,k G B K,k F G E,k G B L,k F B K,k F I T,k J S O,k A L J,k K B B,k D T E,k D S B,k I Q K,k A Q D,k G G A,k G M T,k D B D]),
  ([N J K O,N E F O,P F K S,P B D F,N D G I,P Q R T,P I L O,N G J K],[k A A K,k A A M,k A A O,k D T K,k E G B,k J Q Q,k A A L,k D A L,k D D R,k G F I,k K E Q,k D O B,k F G E,k A O L,k F B K,k A I T,k G I E,k A J T,k A Q A,k F Q D,k D R A,k K B B]), ([P F O Q,P B D J,P M R S,N D G I,P B D G,N M O Q,P O S T,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B E J,k K G E,k B J A,k E I L,k E I M,k A K J,k A A F,k A A L,k D A L,k B E K,k D T I,k B I T,k A K K,k E L G,k F E D,k F K S,k F R T,k G F R,k J Q M,k J M G,k D S M,k A E J,k A I J,k I A G,k A R I,k I E E,k E A O,k K G F,k B B M,k F F R,k G D T,k G E D,k G L O,k I A I,k I Q L,k G E O,k A I Q,k K D E,k G I R,k G M S,k A J S,k D Q M,k E A Q,k D B D,k D R D,k I A K,k J Q T,k D D R,k D O Q,k G G J,k I O F,k I Q M,k E S J,k G L L,k E K R,k J T T,k I Q S,k D T D,k E B B,k I Q O,k J A R,k E A R,k G Q S]),
  ([N J K M,P F K S,P B E F,P M S T,N F O S],[k A A A,k A A M,k A A O,k E I T,k E J B,k B T O,k B Q G,k B T Q,k F I T,k J O F,k D O A]), ([N K M O,P F M O,P Q R S,P D G J,P A D G,P E J K,P A E F,P B E F,P O S T,P G I K,P E G I,N M O Q],[k E K R,k E M L,k E M R,k I O F,k F A K,k E S A,k F B M,k G L B,k G G J,k K B R,k E T T,k E G F,k I B Q])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P E F M,N I J M,P Q R T,P E J M,P J K O,P E J K,P K M O,P D G J,P A D G,P F M O,P A E F,P B E F],[k A A M,k A A O,k B L L,k F A L,k G L B,k E S A,k A A L,k D A L,k F A Q,k G G J,k F A A,k F J I,k F J L,k I B R,k E F R,k E G R,k K D F]), ([N E F J,P A D G,P D G J,P M S T,N F O Q,P Q R T,P J K O,P G I K,P O S T,P E G I,N D E J,P B D G],[k A A A,k A A B,k A A K,k A A M,k A A O,k G I E,k F A L,k G M S,k B F L,k D Q M,k E I M,k B B M,k G E D,k D M M,k D M O,k D O O,k A A L,k B T O,k D A L,k B G T,k B B L,k A D A,k F B S,k K F I,k B T Q,k K D E,k F D L,k K F O,k J O B,k E G K,k D Q T,k J I E,k K G J,k B L L,k F S B,k F A Q,k F S A,k K G K,k D O K,k J O I,k E G R,k E K T,k I T A,k K G I,k D O F,k E R S,k G L A,k G G J,k E T T,k I B R]),
  ([N E F M,P G I M,N A E F,N D I L,P B D G,N B E F,P D I M],[k A A G,k G Q L,k I O B,k D B D,k G G A]), ([P A B D,P K M R,P M R S,P E J K,P G I M,P B D G,P D G J,N A E F],[k A A G,k G I L,k G G A,k A D D,k I O R,k F D G]),
  ([P E O Q,P B F K,P A D G,P J K O,P D G J,P Q R S],[k A A K,k A A M,k B B M,k A A L,k B B L,k F D L,k F K I,k G L E,k I A E,k G G O]), ([P K M O,P E F J,P J K O,P O S T,P D G J,P Q R S,N D I L,P B D G,N F O Q,N D G I,P M S T],[k A A A,k A A G,k A A K,k A A O,k B L L,k F G O,k A K J,k A A F,k A O M,k F B B,k F I I,k F O F,k F O O,k B T O,k F G R,k A K K,k E A M,k A O L,k E F R,k E F S,k E G A,k B T Q,k A E J,k J Q O,k K D F,k F R G,k B Q G,k F F R,k D D R,k E G R,k F Q D,k J T I,k J T K,k D T D,k D T G,k J I K,k K G O,k E A S,k D B D,k G R D,k K G Q,k I S O,k I S T,k D B J,k D S A,k G R B,k E S L,k I A E,k G Q Q,k E T F,k J D M]),
  ([N D I L,P D G J,P O S T,P B D G,P J K O,P M S T,N F O Q,N D G I,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k F G O,k A M B,k B J A,k E I M,k A K J,k B B M,k G E D,k D O O,k A A L,k D A L,k B I T,k A K K,k B B L,k K F I,k K D E,k D S M,k A E J,k A I J,k A Q O,k K F O,k E A A,k E A Q,k J I I,k F F R,k J I J,k A I Q,k D D R,k D O Q,k D Q M,k K G L,k A O K,k F B B,k F I I,k I R Q,k K G R,k A T J,k E K R,k A Q I,k F M Q,k D B J,k D E K,k G G A,k J G T,k D B D,k F R Q,k K B R,k E A L,k E G F,k G R R,k I S R,k A G J,k E T D]), ([N G I L,P D I L,N D G I],[k A M D,k A M E]),
  ([N G J K,P J K O,N D G I,P O S T,P B D G,N F O Q,P M S T,P Q R T],[k A A B,k A A G,k A A K,k A A M,k A A O,k D T I,k E F M,k E F O,k A K J,k A A F,k G E D,k A A L,k D A L,k K G S,k A K K,k K F I,k K D E,k K G T,k A E J,k K F O,k J I J,k F F R,k E L G,k B K T,k A I Q,k I E E,k J Q O,k B K S,k E M D,k D Q M,k D T G,k J G S,k F R Q,k K B Q,k F J I,k F O F,k G M S,k E S A,k K F Q,k G G J]), ([P B E F,P J M R,P M R S,P E F O,P O S T,P J K O],[k A A K,k A A M,k F J G,k F I I,k J O B,k D M O]),
  ([N E F J,N E F G,P B D G,P E F O,P O S T,N D I L,P J M R,P M R S,N B E F],[k A A A,k A A B,k D J M,k E A G,k J O B,k G M T,k F B S,k D B D,k G G A]), ([P J K O,N F O Q,P B D G,N D G I,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D S L,k B J A,k E I M,k A K J,k A A F,k B A Q,k D O O,k A A L,k B T O,k D A K,k B A A,k A K K,k B A B,k B T Q,k D A B,k D A L,k K F I,k A I J,k J I Q,k D A E,k D Q A,k G E D,k K F O,k K I A,k K D E,k E L G,k A S E,k F G O,k F O B,k J G D,k J I L,k E K D,k E J K,k K F S,k B R D,k B J E,k E I S,k G B L,k K D F,k J T I,k E K I,k D T D,k J I O,k J I K,k D T S,k I F G,k E A S,k K I B,k D B J,k K I D,k E S L,k F B B,k F Q J,k G G A,k D B D,k G Q Q,k G R B,k J D M,k I A E,k E T F]),
  ([P E F J,P A B E,P M R S,P K S T,N E K M,N D I L,P B D G,N A K O,N F O Q,N D G I,P G L Q,N E K O,P J M O,P Q S T,P I L R],[k A A A,k A A G,k A A K,k A A M,k A A O,k A M B,k I R K,k A K J,k A A F,k E R Q,k F Q D,k D O O,k A A L,k D A K,k A K K,k E A M,k J T E,k J T I,k A Q O,k D A L,k G F O,k A I J,k J F A,k E A D,k D T D,k J T K,k K B B,k D O Q,k I O R,k J F Q,k D T G,k D J L,k E A R,k I S F,k J G L,k J J F,k G M A,k G M D,k G G A,k D B D,k G Q Q,k G Q S,k J B Q,k E S S]), ([N B E F,N G J M,P B D G,N D I L,P M R S,P K S T,N E K M,N A K O,N F O Q,N D G I,P G L Q,N E K O,P J M O,P Q S T,P I L R],[k A A A,k A A B,k A A G,k A A M,k A A O,k D J T,k B J A,k A A L,k D A K,k B I T,k D A B,k D A L,k D S M,k D A E,k G A G,k K A F,k D T E,k I R E,k D B J,k K I F,k G M S,k K I D,k D T S]),
  ([N E F J,P A D G,N A B E,N B K O,P J M O,N G J M,N F O S,P M R S],[k A A M,k A I S,k D M O,k J O B,k D Q T,k D T S,k I B G,k G G J]), ([N F O Q,P B D G,N D G I,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K I E,k D S L,k B J A,k E I L,k A K J,k A A F,k D O O,k A A L,k B T O,k D A K,k E J D,k B A A,k B I T,k A K K,k B T Q,k D A B,k D A L,k G F R,k K F I,k B E A,k F E I,k F L G,k F T R,k G F I,k K E G,k K E Q,k D S M,k A I J,k D A E,k K D D,k E J T,k D O D,k G A E,k G A G,k K F O,k J F R,k F R I,k B J B,k B J L,k K A F,k E I B,k E K R,k E L G,k D O S,k E K F,k D T E,k A I I,k A T I,k J F D,k I R L,k I R E,k G T B,k D D R,k D S R,k D S S,k K G T,k D M F,k K A D,k E A A,k K I G,k F J G,k G L T,k K I I,k F I K,k I B D,k K B B,k J G M])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P B D G,N D G I,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k K I J,k D S L,k B J A,k D L S,k E I L,k A K J,k A A L,k B T O,k D A K,k B A A,k A K K,k B T Q,k D A B,k D A L,k F R T,k G F R,k K F I,k A E J,k D A E,k J M G,k J M Q,k E J T,k K F O,k F G I,k I G G,k K G G,k D S I,k A E S,k D B G,k D J B,k A R I,k A I A,k D L L,k I G F,k E J D,k G F G,k K E Q,k D O B,k G B L,k F B K,k J T I,k G G A,k D L G,k I O B]), ([P E F J,P G I L,P F M O,P O S T,P I L M,P Q R S,P M S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K F R,k E I M,k E I O,k J F A,k J F D,k A O M,k A A L,k J Q O,k A O S,k F R I,k F O F,k A R I,k F R Q,k K D B,k F R S,k K B Q,k J I J,k E M D,k B K T]),
  ([N B D J,P M Q R,P F J L,N D E M,P J L Q,P E F M,P M S T,P L R S,P Q R S,P A B D,P O S T,P K M O,P J K M],[k A A B,k A A J,k D J B,k F A S,k I I T,k E Q M,k E Q O,k J D S,k J E J,k I J F,k J M M,k D E I]), ([P A E F,P L R S,P F K M,P K M O,P E F O,P O S T],[k A A A,k A A B,k A A M,k F B F,k F B S,k E I O,k D M T,k J O D]),
  ([P J K M,N I K M,P F J L,N D E M,P J L Q,P E F M,P M S T,P L R S,P Q R S,P A B D,P O S T,P K M O,N B D J,N F O Q],[k A A K,k K I M,k J I S,k E K T]), ([P E F O,P G I L,P I L M,P M S T,P Q R S,P A B D,P O S T,P G I K,P F M O,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A R G,k K I L,k B F L,k B J A,k E I M,k E I O,k G A I,k J F D,k A A L,k E Q F,k A I S,k D M M,k B A A,k I D A,k E O J,k B D K,k F R S,k D Q M,k A E R,k D G R,k G F G,k J I J,k G B A,k E J D,k D I M,k B K R,k F T A,k I E E,k E M D,k K D E,k F R Q,k E K D,k K B Q,k J I M,k G A D,k K I O,k D G T,k G I A,k K I Q,k E I T,k J Q O,k F R F,k I D F]),
  ([N D G I,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k K I K,k A A F,k A A L,k D A K,k A E R,k D A S,k D G L,k D G M,k D G R,k D A B,k D A L,k K F I,k G B B,k D A E,k D J A,k K F O,k E L G,k J G S,k J F A,k J F D,k K I R,k B D A,k B D K,k A R I,k G E O,k G F G,k I E E,k E J D,k A O E,k I G F,k J Q T,k D J B,k I G E,k A F B]), ([P F O Q,P E F J,P O S T,P M R T,N M O Q,P Q R T],[k A A K,k A A M,k A A O,k A O M,k A A L,k D A L,k F R T,k J Q D,k J L R,k A Q A,k A Q L,k D D J,k A Q G,k J E A,k J E B,k A Q F,k B M S,k B Q S,k F A B,k F Q D,k D R A,k K B B]),
  ([N A K O,P B D J,P A B D,N E F I,P I M Q,N J O Q,P F J O,P E F J,N I M R],[k G L S,k G M D,k I K G,k G G F,k D I S]), ([P B D J,P I M Q,P E F J,P A B D,P Q R S,N J O Q,N I M R,N E F I,P F J O],[k A A A,k A A K,k A A M,k A Q D,k K J A,k A A L,k F E G,k F R S,k E J D,k E R L,k F B B,k A L I,k G G F,k A L J,k D I S,k A E L,k I K A,k I K E,k G L D,k I S R,k F D L]),
  ([P E O Q,P J K O,N F J L,P A B D,P D F O,P Q R S],[k A A J,k A A K,k A A M,k E Q K,k A A L,k I I L,k F D L,k D G D,k G L D]), ([N K O Q,P I M Q,P O S T,P E F J,P Q R S,P D I M,N F J L,P A B D,P D F O,P E I M],[k A A A,k A A J,k A A K,k I S J,k E J D,k E Q B,k K J D,k I J E,k I J K,k I S R,k E Q M,k E J I,k J D R]),
  ([N E F M,P A B D,P Q R S,P O S T,N F O Q,P M S T,N M O Q,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B J A,k D L S,k E B T,k E E J,k A A F,k D O L,k I D R,k A A L,k B T O,k E O S,k I D A,k E J Q,k E F E,k B T Q,k A O M,k A O O,k I O D,k I O E,k A O L,k E J B,k E O T,k B Q G,k D Q S,k F Q D,k J T I,k K B A,k K B B,k B B D,k D Q J,k E F G,k B B E,k A O J,k J G Q,k K J B,k A F D,k D I S,k I K A,k K J E,k F E G,k F T Q,k G L Q,k I G M,k I J K,k E Q D,k J B R]), ([P I M Q,P D I M,P O S T,P E F J,P Q R S,N F J L,P A B D,P E I M,N D E K,N F O Q,N I O Q],[k A A M,k I K A,k B L B,k A A L,k K J E,k I G M,k F T Q]),
  ([P K O Q,P D I M,P D G I,N D E K,N M O Q,N M O R,P Q R S],[k A A M,k B O J,k A A L,k B O L,k F T Q,k A T I,k I G M,k I E O,k E F E]), ([N K M O,N I K Q,P B G I,N B E M,N M O S,P Q R S,N M O Q],[k E K S,k K B R,k G S D,k E E Q])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D I M,N F J L,P M R S,P Q R S,N B E M,N M O S,N M O Q,N F O Q,P O S T,P E O Q,P A B D,P D G I,N M O R,N I O Q,N A E M,N D E M],[k A A A,k A A B,k A A J,k A A K,k A A M,k G J R,k A J Q,k B B F,k B J A,k E A G,k E E J,k A A R,k E Q K,k D M M,k A A L,k D M T,k B I T,k A L T,k I I O,k E T D,k F D L,k J B R,k D I J,k E Q D,k K J G,k K J I,k E J D,k B B M,k F O O,k I A E,k I I Q,k K J D,k B B L,k F Q O,k D B Q,k I J S,k I J T,k J T Q,k G L E,k D L K,k K J J,k F O F,k E F R,k E F S,k K D F,k F R F,k E F G,k G R E]), ([P J K O,N D I M,N I J O,P M R S,P A B D,P E F J,P O S T,N A E O],[k A A A,k A A B,k A A K,k E A G,k B B M,k G L J,k F Q O,k G I S,k J T O,k D I S]),
  ([N D I M,N A E O,P A B D,P M R S,P E F J,P Q R T,N I J O,P O S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K J L,k E A G,k A O M,k A A L,k D A L,k E J D,k A O L,k K E Q,k E O T,k F Q D,k J T I,k K B B,k D I S,k D R A,k G I M,k A D F]), ([N D F O,P E K M,P M R S,P D G I,P Q R S,N B E M,N M O S,N M O Q,N I Q R,N F O Q,P D I K,P D I M,P F K O],[k A A A,k A A B,k A A K,k A A M,k D S K,k I J S,k I J T,k I K A,k A L S,k A M T,k E E J,k A J E,k G F G,k D L K,k A L T,k I D A,k E J D,k K J J,k A O M,k I I Q,k F O F,k E F R,k E F S,k F T O,k F R F,k E F G,k I F B]),
  ([P E O Q,P A B D,N G I L,P D G I,N M O S,P M S T,P O S T,N M O R,P Q R T,P E M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B J A,k E A G,k E E J,k A A F,k A A R,k E Q F,k E Q K,k A A L,k B T O,k D A L,k B F O,k B I T,k A L T,k I D A,k E J Q,k I I O,k B S J,k E T D,k F D M,k J E G,k J E T,k B T Q,k K E R,k A O M,k K I T,k A G J,k A D G,k E Q E,k E Q S,k K J M,k E G K,k I M G,k G J R,k K J I,k K A E,k D I J,k E J D,k K J K,k B B M,k I I L,k I I Q,k I Q B,k J G R,k F Q O,k D F O,k D L L,k J T Q,k K J O,k G L D,k G M R,k D B S,k D L B,k A B G,k G G S,k I F R,k G L F,k G L G,k E K R,k D G G,k F O F,k F R F,k D M B]), ([P J K O,P D I M,P K M R,P M R S,P D G I,N E O Q,P Q R S,N F J L,P A B D,P E I M,P O S T,N F O Q,N I O Q,N I J M,P K M Q],[k A A J,k A A K,k A A M,k G E D,k D M M,k K D F,k I R I,k E K I,k E Q B,k I S T,k K J G,k E F G,k I E O,k I E S,k J D Q,k I I L,k E Q M]),
  ([N B D F,P G L S,N J K T,P Q S T,N D E O,N E O Q,N F J M,P G L Q,N F M R,N D F G],[k A A O,k I J I,k D G J,k A E J,k D F T,k D A K,k I J G,k D I E,k J G K,k J J Q,k K B G]), ([P D I M,P A B D,P D G I,P Q S T,N E O Q,N L Q R,P E F M,P M R S,P I L Q,P K M O,N M O Q,N M O R,N F O Q,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E K F,k B J A,k E B T,k E E J,k A A F,k A A L,k E O M,k E K D,k E O S,k E R I,k I D A,k E O E,k A J G,k A O M,k F O F,k I S R,k I S S,k D A E,k A O L,k E I S,k E I T,k E J A,k E J K,k E O T,k B Q E,k B R D,k I D B,k F Q A,k F Q D,k J S O,k J T I,k J T K,k D Q J,k D Q L,k K J R,k A S B,k E J D,k F E G,k F T Q,k K J I,k A D Q,k G L Q,k I R K,k E Q D,k E Q E,k G K J,k I J J,k I J K,k J B G,k J B J,k J E F,k D I O,k J T E,k E I F,k B I Q,k I J I,k D I F,k K J S,k E R A,k D R T,k I E S,k K B A,k E F G]),
  ([P K O Q,N I M R,N B D G,P I M O,N D E J,P G L M,P A B D,P B D I,P J M O,P E J O,P E F M,P F M O,P Q R S],[k A A A,k A A B,k A A G,k A A M,k E A G,k E D G,k E E J,k A A L,k G I M,k I D B,k F E G,k F T Q,k G M E,k G M G,k G G F,k I E J,k I R G,k D I E,k D R M,k J J A,k E Q T,k D F T]), ([P A B D,P F M O,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K I S,k D L S,k E A G,k E E J,k A A F,k A A R,k B A Q,k A A L,k B T O,k D A K,k E R I,k I D A,k B T Q,k D A B,k D A L,k G F K,k K F I,k A O M,k E R Q,k D A E,k E I B,k E L G,k A O L,k K I T,k K I L,k E O T,k D J T,k K J F,k A R G,k F R O,k F R Q,k E Q F,k K E R,k K J Q,k I F Q,k E F B,k I S R,k E K F,k E J I,k E J K,k K B R,k B R D,k F O F,k K J T,k F Q D,k E I S,k E A R,k J T I,k K B B,k D I S,k D R A,k A F D,k G I M,k K K A,k A D D,k E J D,k F D I,k B M D,k E R L,k F B B,k K D F,k A L I,k G G F,k E A S,k A L A,k I S K,k D R M]),
  ([P E O Q,N D F J,N M O Q,P M R S,P F M O,P O S T,N A B D,N G I L,P D G I,P F K O,P B D F,P E J O,P E M O,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B J A,k E A G,k E E J,k E I O,k A A F,k A A L,k B I T,k A L T,k I D A,k E I B,k F D L,k F F K,k F K I,k G F G,k A O M,k A D F,k A K G,k A G F,k A G J,k G T T,k E J D,k G I Q,k I F Q,k G O F,k I I Q,k A B A,k E K F,k D B A,k D B S,k I E A,k I E T,k I F E,k F R Q,k F Q J,k F R F,k E F S,k F O F,k E K R,k K B Q,k G S D,k E I F,k D F G,k I L L,k G G I,k I A D]), ([N K M O,P K Q R,P O S T,P E F J,P F M O,P Q R S],[k A A A,k A A K,k K B R,k E I R,k F R Q,k I O D]),
  ([P J K O,N A B D,P D G I,P F M O,P M R S,P Q S T,N M O Q,N G I L,P E M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E A G,k E E J,k A A F,k B B M,k D A K,k I D A,k E I B,k E O E,k B B L,k D A L,k A O M,k F I I,k F O O,k I R A,k D A E,k A O L,k F E M,k I D B,k D A M,k F F R,k A K T,k K K D,k I S R,k E J I,k E J K,k K K E,k B R D,k B L L,k F O F,k F Q D,k F M E,k E I S,k J T I,k K D F,k D R M,k E K I,k I S T,k I E S,k I E T,k E F G,k D B A,k I S Q,k G M Q]), ([N D F J,P B D G,P D G I,N E K O,P I M O,N B K O,N I M R,N J O Q],[k A A A,k A A B,k A A M,k D S B,k E A G,k E E J,k A K T,k I D A,k D R M,k I B D,k I R G,k G M Q]),
  ([N E F I,P I L Q,N B K O,N J O Q,P D G I,P B D G],[k A A A,k A A B,k A A M,k G M Q,k E E J,k D M J,k I D A,k J G O,k I B D]), ([P F J O,P B D G,N B K O,P D F J,P E F O],[k A A A,k A A B,k A A G,k A A J,k I A Q,k A Q B,k E E J,k A E J,k I A L,k I D B])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E J O,P D F I,N B K O,P I M O,N F G L,N I M R,N A K O,P B E J],[k A A A,k A A B,k A A G,k A A J,k G M A,k E A G,k E E J,k I A L,k A J M,k I D B,k D Q J,k D D M,k I B F,k G G D]), ([P B D G,N I M R,N A B D,P Q S T,N B K O,N A K O,P E F O,N E K O,P D G I,N G I L,N J K S,N I O Q,N M O Q,N B K M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A Q M,k A E Q,k I A T,k G S T,k E E O,k A A F,k A A L,k D A K,k A O L,k E B S,k E F I,k B G K,k E F E,k G O F,k E E R,k E I B,k D A L,k F E K,k D A E,k I B A,k J T F,k G T D,k G T B,k J T K,k K B B,k K E R,k B G O,k K K G,k E A A,k E A Q,k K K J,k K K I,k J G M,k I R G,k D M F,k D R M,k K K K,k D R A,k I S A,k I S G,k F E R,k D R I,k D Q E,k K A I,k F F O,k J R R,k D A Q,k E D T,k I L E]),
  ([N E J O,N L Q R,N J O Q,P F L O,N B K O,N A B D,N D E M,P G L M,P Q S T,N G Q R,P E J K,P I L Q,P E G L,P E F O],[k A A A,k A A J,k A A M,k A A O,k D R A,k E D A,k A S L,k I S I,k I R D,k I S G,k A Q B,k E I J,k F E L,k F E O,k F E Q,k F E R,k E J D,k B E I,k B I Q,k D F R,k E D F,k J G O,k E I R,k J S O,k K A K,k F E G,k E I F,k G J L,k I F K,k D M J,k A I I,k J T E,k D A M,k I S B,k D Q I,k G S S,k J L G,k G M B,k D S G,k D O I,k I R S]), ([P F M O,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K I S,k K K B,k E D G,k E E J,k A A F,k A A L,k B T O,k D A K,k I D A,k B E G,k B T Q,k D A B,k D A L,k G F K,k A O M,k D A E,k E I B,k E L G,k A O L,k K I T,k K I L,k D O O,k A R E,k A R G,k K K F,k E J D,k B E A,k B O J,k F E G,k F L F,k F T Q,k K D J,k K E Q,k B D R,k B O L,k I A M,k I A O,k A T E,k F Q A,k F Q D,k J F B,k A I I,k J S O,k J T I,k K B B,k E K F,k K K L,k I R K,k D B A,k A J L,k I E A,k I E Q,k I E T,k F R Q,k F F E,k K E R,k J B G,k D R E,k E F B,k A S F,k J B J,k K K M,k I A L,k I D B,k I E J,k D A M,k I B G,k I A Q,k I A S,k G O E,k J G O,k I K T,k D R K,k E I F,k J T E]),
  ([P B D F,P J M O,N I J Q,P M R S,N B K O,P Q S T,N M O Q,N F M O,N D E J,N E K M,N G I L,N A K O,P E F O,N E K O,P D G I,N B K M,N A K M,P D F J],[k A A A,k A A B,k A A G,k A A K,k A A O,k B D B,k E E A,k E E B,k E E D,k E D G,k A A F,k E R A,k F F S,k F F T,k F G A,k D A K,k K F J,k D A E,k E D R,k E I B,k J S O,k J T I,k K B J,k D A L,k K A T,k K B F,k G S S,k K K L,k K E R,k D B A,k E F B,k A K Q,k I E J,k J G O,k J J L,k I B G,k E I F,k G O E,k J T E,k D R K]), ([N F J O,N D E J,P Q S T,N B K O,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K I S,k K K O,k E A G,k E E J,k A A F,k B B K,k B B M,k D M Q,k A A L,k B T O,k D A K,k I D B,k D O B,k E J D,k B T Q,k D A B,k D A L,k K F I,k F E I,k F T R,k K E G,k K E K,k K E Q,k D A E,k K D D,k F O K,k F O T,k F Q D,k K F O,k F R I,k B J E,k E I R,k B J I,k J T K,k K B B,k E I B,k E L G,k J G S,k K I T,k E K F,k A D Q,k A I I,k A T I,k D R A,k D S B,k J F D,k B G Q,k D O O,k K A T,k A S Q,k B G O,k K K Q,k A E J,k D A M,k D F T,k D I G,k G L Q,k J G M,k J J L,k A M R,k E I F,k I E J,k J T E,k F T F,k G M G,k K E R,k K J Q,k G I M,k E F B,k D I O,k I J J]),
  ([N B K O,P E J O,P M S T,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K I S,k K K O,k E E J,k I A L,k B A Q,k A A L,k D A K,k I D A,k K K R,k D A B,k D A L,k K F I,k B D B,k D A E,k K F O,k E K F,k J I B,k B J B,k I F Q,k B K E,k I A O,k B O J,k I R Q,k E J D]), ([P J K O,P A G I,P O S T,P Q R S,N M O Q,N F M O,P E F J],[k A A A,k A A B,k A A K,k E E J,k B B M,k I R Q,k J I D,k B B L,k B D B,k E J I,k B D L,k E K F,k K B R,k G K D,k F D K]),
  ([P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K I S,k K K O,k E E J,k A A F,k A A L,k B T O,k D A K,k I D A,k B T Q,k D A B,k D A L,k K F I,k A O M,k D A E,k A O L,k K F O,k E D B,k E D R,k E I B,k E L G,k J G S,k J I D,k K I T,k E J I,k E J K,k D O O,k F R K,k K E E,k B R D,k F Q A,k F Q D,k J S O,k J T I,k J T K,k K B B,k B G Q,k D F M,k B G O,k E F L,k K K T,k E J D,k B O J,k F E G,k F L F,k F T Q,k B D R,k B O L,k K K S,k J F B,k J F D,k A I I,k D K O,k D R A,k E K F,k G S O,k A E B,k E O T,k F E R,k I B B,k K K L,k K A K,k K B F,k D B A,k J L L,k K E R,k A J L,k D M L,k I S G,k I S B,k B I Q,k E D F,k E I F,k I G B,k J L G,k D A M,k D O I,k G S S,k I S D,k D S G]), ([P D E J,N F M O,P Q S T,N B K O,N A K O,N E K O,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K L A,k E I L,k A A F,k A E D,k E O T,k F E L,k F E O,k F E Q,k F E R,k G O M,k I A L,k D O J,k A A L,k D A K,k B T L,k B J E,k E I R,k K A K,k J S O,k D A B,k D A L,k G F R,k K A J,k K B I,k K F G,k B T K,k B T M,k A I I,k I B I,k B S O,k B R K,k I S E,k E D B,k E D R,k E I B,k E K F,k E L G,k J G S,k B S K,k J O R,k K E T,k B R S,k J J O,k G S O,k I B B,k J F D,k D T G,k J R T,k D O O,k E O J,k E F L,k J T I,k J L L,k K K L,k D M L,k D B A,k I S B,k A J L,k I S G,k B I Q,k E D F,k E I F,k I G B,k J L G,k D A M,k D O I,k G S S,k I S D,k D S G]),
  ([N F M O,P E F J,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k E A G,k E D G,k E E J,k E I L,k A A F,k A O M,k A A L,k D A K,k B T L,k A O L,k D A B,k D A L,k G F R,k K F G,k B T K,k B T M,k B S O,k D A E,k B R K,k B E K,k E I B,k E L G,k J G S,k J I A,k J I D,k B S G,k B S K,k J O Q,k J O R,k J O S,k K E T,k B R S,k J J O,k J L O,k E J I,k K A J,k K B I,k D O O,k E O J,k B E E,k B O T,k K B R,k B G O,k D F M,k D T G,k B D S,k K K T,k J F B,k J F D,k E J D,k E K F,k E F B,k F E G,k F L F,k F T Q,k B D B,k A D Q,k A I I,k A T I,k K L B,k D S B,k I D B,k K K Q,k A E J,k D A M,k D F T,k D I G,k G L Q,k J G M,k J J L,k A M R,k E I F,k I E J,k I E Q,k J T E,k G M G,k E Q D,k G I M,k J B R,k D I O,k I J J]), ([N E K O,N B D I,P Q S T,P I L Q,P A B D,N F O Q,N I J M,P D G I,P E F J,P D G L,P E J M,P E M O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k A O O,k A T E,k A T G,k A A F,k I R I,k A A L,k D A K,k B T L,k E J D,k F R L,k D A L,k K F I,k B T K,k B T M,k K E Q,k B R M,k E I B,k F R O,k F Q D,k B R S,k K E S,k I E Q,k E O J,k E Q D,k J T I,k J B R,k D I S,k K J T]),
  ([N A K O,P D G L,N B D F,P Q S T,P A B D,N F O Q,P D G I,P E F J,N G I L,P E J M,P E M O,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k D G K,k K L D,k A O O,k G M G,k D F S,k E A G,k E E J,k A A F,k G L Q,k A A L,k D A K,k B T L,k G M I,k A L T,k G I M,k F R L,k D A L,k B T M,k B R M,k K E S,k E F B,k K L E,k F T Q,k E J D,k A D O,k B B M,k I I L,k I I Q,k A D M,k G M R,k D L L,k A B L,k D B S,k A B M,k G G S]), ([P J K O,N D E M,N B D F,P E F J,N M O Q,P D G I,P M R S,P Q R S,N G I L,P J L Q,P D F O,N B K O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A I D,k B J A,k E A G,k E E J,k A O M,k B B M,k A A L,k A I E,k B I T,k A L T,k A G M,k B B L,k A E M,k A E F,k I I L,k I I Q,k D G D,k G M R,k D L L,k I S S,k D B S,k D L B,k F D L,k G G S,k I F R,k G L G,k E K R,k D G G,k F O F,k F R F,k D M B]),
  ([P F J O,P I L Q,P Q S T,P D G I,P K M O,P A B D,N F O Q,N I J M,N I M R,N A K O,P K S T,P D F O,N E K O,P D F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K L A,k A L Q,k I G K,k D L S,k G L Q,k A A L,k B R I,k D A K,k E M G,k B T L,k G L S,k E Q E,k F L S,k G F T,k B T K,k A F D,k J E G,k J S K,k B S G,k D I S,k I J K,k K J T,k E F G,k I D R]), ([P E F O,P D G I,P Q S T,N B D F,P E F J,P J M O,N D E J,N B D G,N B K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k B J A,k D L S,k E E J,k A A F,k A A L,k D A K,k B T L,k A R G,k I B J,k I D B,k B M I,k E J Q,k D A B,k D A L,k F R T,k G F K,k B T K,k I A O,k E K J,k D A M,k D F T,k B S O,k D G K,k B R M,k E I B,k E L G,k B M J,k K E T,k B R S,k I F S,k E O J,k E F B,k K L G,k B L M,k E J D,k F E G,k F T Q,k K E Q,k I R J,k F Q D,k D G D,k J T I,k K B B,k K L I,k J G M,k D I D,k I E J,k K L F])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N E F O,N D E J,P O S T,P Q R S,N B D F,P O Q T,P E F J],[k A A A,k A A K,k A A M,k A Q A,k A Q D,k I Q L,k A A L,k D R A,k D G F,k E J G,k K B B,k B Q S,k F L T]), ([N D E J,N B K O,N B D G,P Q S T,N B D F,P J M O,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K L A,k K L D,k E I O,k A A F,k A O M,k A A L,k D A K,k B T L,k D A B,k D A L,k G F K,k B T K,k B T M,k B S O,k D A E,k B R M,k E L G,k B S K,k K E T,k K L K,k B R S,k F R S,k K L J,k E O J,k D G M,k J F D,k J I J,k F R F,k B K T,k E I T,k E M D,k F O F,k K B Q]),
  ([N B K O,P J M O,N B D G,N B D F,P Q S T,P E F J],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k K L L,k A A F,k A O M,k A A L,k D A K,k B T L,k A E D,k F E S,k I A L,k A O L,k D A B,k D A L,k G F K,k I B B,k I O Q,k E O T,k F E Q,k B S O,k E D B,k E I B,k E I R,k D A M,k D B A,k K B B,k K E T,k A I I,k I G B,k G S O,k E D F,k A J L,k I S G]), ([P E O Q,N G I L,N B D F,P J K O,P D G J,P D F K,P Q R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k E E J,k B B M,k A A L,k B B L,k F D L,k F F K,k G L G,k I I L,k I I Q,k G M R,k D L L,k D B S,k G G S]),
  ([N J K M,P J K O,N I J M,P Q S T,N B D F,P E F J,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k D L T,k E D I,k E E K,k E I S,k E I T,k E J A,k B J A,k E I M,k E I O,k A A F,k A O M,k F O L,k F O M,k F O O,k F O Q,k I Q L,k I Q T,k A A L,k D A K,k B T L,k A T T,k A O L,k B O I,k B O D,k B O Q,k K E J,k D A L,k F R T,k F S O,k E K J,k F E M,k E L G,k B R O,k E O F,k E K E,k J I O,k I D B,k E O J,k D I A,k D A M,k F R F,k A A R,k D G G,k J F D,k E S L,k A L I,k D G M,k K L O,k A G B,k E R L,k I S R,k I S S,k A F D,k E J K,k D G D,k B R D,k F L T,k J T I,k D I S,k D K J,k K J R]), ([P J M O,N B D F,N B D G,P E F J,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k K L M,k B J A,k E D G,k E E J,k E I O,k A A F,k A O M,k A A L,k D A K,k B T L,k B I T,k A T T,k F T T,k A O L,k D A L,k F L G,k G F K,k B T K,k B T M,k E K J,k E J D,k B R M,k B S K,k F E M,k I Q L,k I R Q,k K L Q,k B R S,k I D B,k F R S,k B B J,k F O F,k E O J,k D A M,k J I O,k E K R,k K B Q,k F Q J,k E Q F,k E M D,k I F M,k J R J,k G M R,k D G M,k D L B,k I F R]),
  ([N B D F,N B D G,P E F J,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k K L R,k E E J,k E I O,k B A Q,k A A L,k D A K,k B T L,k B D D,k D A B,k D A L,k G F K,k B T M,k A Q D,k B S O,k E K F,k A R G,k F R S,k K B E,k B J B,k F L K,k J I G,k J I R,k D A M,k J T R,k K B S,k E Q F,k E M D,k I F Q,k B K R,k D G M,k J I J]), ([P G I L,P E F J,N M Q S,N L Q R,P Q R S,P M R S,P F M O,P I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B T J,k B G B,k E I O,k J F A,k J F D,k A O M,k A A L,k G A R,k A O S,k F R F,k B T T,k B L E,k A R I,k E I T,k B S L,k F R S,k F O F,k J I J,k K B Q,k B K R,k E M D]),
  ([N D G I,P I K M,N B E M,N K Q R,P D G J,N A F J,N F O Q,N G I L],[k A A A,k A A B,k A A G,k D G M,k K G T,k B J A,k G I R,k B I T,k D B D,k D S M,k G R R,k J I I,k E A L]), ([P J K M,P B D F,P E F J,N F O Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k B J A,k E A G,k E D G,k E I M,k B B J,k F F Q,k F O F,k F O G,k F O I,k F O J,k F O K,k I O D,k D O O,k A A L,k D A K,k B T L,k B I T,k A T T,k B D A,k B D M,k B O A,k E O A,k E L A,k K D R,k A R G,k F R L,k D A B,k D A L,k K D Q,k K E F,k K E G,k B T M,k A Q B,k E L L,k E J J,k D A E,k E J D,k K L T,k I S R,k J I L,k F D L,k F F K,k F K I,k D T I,k A D F,k G L J,k A K G,k A G J,k K M A,k I F R,k K K D,k E E Q,k G I M,k G L D,k D I J,k I J T]),
  ([N D I K,N D F I,P E F J,P A B D,N D F J,P Q S T,N I K M,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A I R,k K L A,k K L D,k A O B,k D I K,k A M S,k E A G,k A A F,k A A L,k D A K,k D Q M,k B T L,k D J B,k E R J,k G I M,k D A B,k D A L,k G F K,k B T K,k E A T,k A D D,k D A E,k B R M,k B R S,k E O J,k K J M,k F D L,k I S R,k E B E,k E B F,k F D I,k B R D,k F D A,k J T I,k K B B,k D R M,k D S B,k I S K,k K J B]), ([N E O Q,P A B D,P B D F,N F O Q,P D G I,P E F J,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k K M B,k B J A,k D L S,k E B T,k E D G,k A A F,k E R A,k I S R,k A A L,k D A K,k B T L,k B J E,k E O S,k E Q T,k E J Q,k E J K,k D A B,k D A L,k G F K,k B T K,k E K J,k B R D,k D A E,k B R M,k B M J,k I S T,k F Q D,k B R S,k I S S,k I E S,k K B B,k E O J,k E F G,k D S B,k J T I,k D Q J,k D R M,k I S Q,k K J B,k A F D,k D I S,k I J K,k I K A,k G L Q,k K J E,k F E G]),
  ([P A B D,P D G I,N F O Q,P E F J,P B D F,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k K M B,k K M E,k B J A,k E D G,k E E J,k A A F,k A A R,k E R A,k D O O,k A A L,k D A K,k B T L,k E R F,k B J E,k E Q K,k E Q T,k E J Q,k A R G,k E T D,k D A B,k D A L,k F D M,k G F K,k J E G,k J E T,k B T K,k B T M,k A J B,k B J D,k E K J,k I I O,k A G J,k D A E,k A D G,k G L D,k B R M,k E Q E,k E Q S,k B S G,k B S K,k K M D,k B M J,k B R S,k I M G,k E O J,k K A E,k K J M,k I K A,k K J I,k K J K,k K A B,k I Q B,k J G R,k K J O]), ([P D G I,P B D F,P E F J,P Q S T,N F O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k K M B,k K M F,k E D G,k A A F,k D O O,k A A L,k D A K,k B T L,k B J E,k E I R,k E J A,k B E G,k A R G,k D A B,k D A L,k G F K,k B T K,k B T M,k B S O,k B R M,k E I B,k E K F,k E L G,k K E T,k B R S,k E O J,k B Q E,k K L T,k F Q A,k E F B,k K K F,k J S O,k E J D,k F E G,k F L F,k F T Q,k K E Q,k A I I,k I A R,k I A S,k A T E,k I R K,k F Q D,k D S J,k J T I,k K B B,k K K L,k D B A,k A K Q,k I E A,k I E Q,k I E T,k I O S,k I B E,k I S E,k F F E,k I A Q,k D B J,k J B G,k J G O,k G M A,k I K T,k G O E,k E I F,k D R K,k J T E]),
  ([P K O Q,N D G I,P E F J,N F O Q,N G J M,P J M O,P Q S T,P G I O,P K M O],[k A A A,k A A G,k A A K,k A A M,k A A O,k K I S,k K L D,k A A F,k D O O,k A A L,k D A K,k B T L,k A R G,k D A B,k D A L,k F E I,k F L G,k F T R,k G F K,k K E Q,k B T K,k B S O,k A T E,k I R K,k B R M,k E L G,k F Q D,k K E T,k B R S,k J F A,k J T K,k K B B,k E O J,k A M E,k D G M,k D S S,k K G T,k D T G,k E A A,k J G L,k K I G,k I B D]), ([N E K M,P K S T,N D F J,P B D I,P D I M,P J M Q,P E F J,P M R S,P J K O,P Q R S,P B K O,P G I M],[k A A B,k A A G,k A A K,k A A M,k G Q S,k A I R,k I O R,k F I I,k A A L,k A G I,k D Q M,k D B J,k F K I,k E S L,k E S S,k I S T,k G Q Q,k D S A,k J B Q])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N E O Q,P E O S,P O S T,P J K O,P B D I,P D I M,P G I Q,P J M Q,P E F J],[k A A G,k A A K,k I S T,k I S O,k F I I,k G R B,k D B J,k I A E,k E T F]), ([P E O Q,P B G J,P J K O,P A D G,P B F K,P Q R S],[k A A B,k A A M,k K G Q,k A A L,k D T I,k F K I,k I A F]),
  ([P D I M,P B D I,N D F J,P J M Q,P E F J,P J K O,P Q S T,P K M R,N D G I,N G J M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K L A,k K L D,k G R F,k E I M,k E I O,k A A F,k A O M,k F O I,k F O M,k F O Q,k A A L,k D A K,k B T L,k G R G,k B O D,k B O M,k D A B,k D A L,k K E I,k B T K,k B T M,k A I E,k B R O,k E L I,k D A E,k A I D,k E O J,k F I A,k F R F,k K L T,k B L E,k D T D,k G R D,k D D R,k D T G,k K M L,k I S R,k K M K,k E J K,k J D Q,k B R D,k K M J]), ([P I M R,N I K Q,P E F J,P Q S T],[k A A A,k A A G,k A A K,k A A M,k A A O,k K L A,k K L D,k A A F,k A A L,k D A K,k B T L,k G F K,k B T K,k B R M,k B R S,k E O J,k J T I,k K A A,k F Q D,k B R F,k B R D]),
  ([P B D F,N F O Q,P Q S T,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K L A,k K L D,k K M B,k K M G,k B J A,k E D G,k E E J,k A A F,k A O M,k A A L,k D A K,k B T L,k B J E,k E I R,k E I T,k B I T,k A T T,k F F O,k A O L,k D A B,k D A L,k G F K,k B T K,k B T M,k E K J,k D S M,k B S O,k B R M,k E K F,k E L G,k B S G,k J I O,k J I I,k K E T,k B R S,k K M O,k E O J,k B L D,k D T D,k K L T,k D T F,k J I K,k D D R,k D G M,k K G T,k K M I,k E A S,k A B J,k E J D,k F A G,k F B B,k K M M,k D B D,k G G A,k K G O,k F O B,k D T I]), ([N F O Q,P E F J,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K L A,k K L D,k K M Q,k E E J,k A A F,k A O M,k D O O,k A A L,k D A K,k B T L,k K L S,k A O L,k D A L,k G F K,k B T K,k A E I,k A E J,k B R M,k E L G,k E T G,k F K J,k G M O,k I D B,k B R S,k F K K,k D B R,k K A E,k A K J,k A J T,k E O T,k F E M,k F E Q,k E O J,k A G R,k E J D,k J T I,k F E G,k F F A,k F L F,k A I G,k K K L]),
  ([P E F J,P Q S T],[k A A K,k A A M,k A A O,k K M R,k A O M,k A A L,k D A K,k D A B,k D A L,k F R T,k J Q D,k D A E,k B T T,k J L R,k A Q A,k A Q L,k J A I,k J E B,k B M R,k B Q S,k F Q Q,k F Q D,k B D G,k K B B]), ([P F O Q,P B D G,N E F G,N D J L,P E F K,P K S T,P M R S,N D G I,N M O Q,P O S T,P Q R T],[k A A M,k A A O,k K G G,k A A L,k D A L,k D B G,k J M G,k G G A,k F B K]),
  ([N J K O,P Q S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k K L A,k K M S,k B J G,k E D J,k E E L,k E J D,k E J E,k B J A,k E I L,k A A F,k A A L,k D A K,k B T L,k B J F,k A T T,k I D A,k I M S,k B Q I,k D A B,k F E I,k F L G,k F T R,k G F I,k G F R,k K E G,k K E Q,k K F G,k B T K,k D S O,k A I L,k K D L,k B S O,k D A E,k D O B,k B R K,k E J T,k E L G,k G A E,k B O L,k K E T,k B R S,k J F R,k B J B,k A T I,k B D O,k E O J,k D O S,k E K F,k J F D,k I R L,k A M E,k D D R,k D G M,k D S S,k K G T,k A M K,k E A A,k K M T,k D O O,k K I G,k F J G,k G L T,k K I I]), ([N B E F,N D I L,N E F J,P B D G,P O S T,P E F O,N G J M,P M R S],[k A A A,k A A B,k A A G,k G M S,k E E J,k D T S,k I M S,k K I D]),
  ([P E F K,P B D G,P J M Q,N E F J,N G J M,P M R S,P J K O,P O S T,P E F O,P Q R S,P I L M,P K M R],[k A A A,k A A B,k A A G,k A A M,k A Q E,k F R F,k E E J,k A I S,k A A L,k B B L,k J F D,k I D A,k D D R,k K G T,k K O B,k E R S,k K I B,k D Q T,k D T S,k G G J,k G I E,k I B R,k G L A,k E T T]), ([P B D G,N G J M,P I L M,N E F J,P O S T,P E F O,P M R S,P K M R,P J M Q,P J K O,P Q R S],[k A A M,k K O D,k D O A,k J O F,k F J G,k G M S,k K O B,k I F G]),
  ([P K M T,N G J L,P I L M,P M R S,N E F J,P O S T,P J K O,P Q R S,N F O Q,N M Q T],[k A A A,k A A B,k A A G,k A A K,k A A M,k B Q D,k E D G,k E E J,k G E D,k D O O,k J I S,k A T T,k I D A,k K D F,k B J E,k E I T,k E K I,k J I O,k K O E,k D G M,k D G T,k J F D,k J Q O,k F R F,k I D F]), ([N F O Q,P Q R S,P O S T,N M O Q,N E F J,N L Q R,N M Q S,P I L M,P M R S,P J K O,N M Q T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B T J,k B J A,k E D G,k E E J,k E I O,k A A F,k A I S,k D M M,k B I T,k E K D,k A T T,k I D A,k I M S,k B R M,k D Q M,k J I E,k J I M,k D S M,k A I L,k E O G,k K O F,k J I I,k B Q B,k E J B,k K A L,k J I S,k K F S,k E K T,k K B S,k D T I,k G A D,k E M D,k B K R,k J I J,k D D R,k D G M,k D O Q,k G I E,k G M S,k K G J]),
  ([P Q S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k K L A,k K M S,k K O A,k B J A,k E E J,k E I L,k A A F,k A A L,k D A K,k B T L,k D M M,k D M Q,k I D A,k D A B,k D A L,k G F R,k K F G,k B T K,k B T M,k G E Q,k B S O,k D A E,k B R K,k E L G,k K E T,k B R S,k E K D,k E O J,k J I E,k K O G,k F R S,k A R I,k I G F,k I E E,k D J B,k E A Q,k K G G,k A F B,k D G M,k I G E,k J Q T]), ([N E F O,P I L M,P O S T,N E F J,P A B D,P G I L,P Q R S,P J K O,P D G J],[k A A A,k A A B,k A A K,k A A M,k K O I,k E I M,k B B M,k G E D,k A I S,k A J F,k D O O,k I G E,k I G F,k A A L,k K D E,k D Q M,k I I Q,k D J B,k G E O,k J M Q,k J Q O,k G I A,k J Q T,k I Q S,k E A Q,k E M B,k I E E,k K B O,k F B Q,k B T E,k B T D])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P I L M,P D G J,P Q R S,P J K O,P G I L,P O S T,N E F J,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O I,k K O J,k B J A,k E E J,k E I M,k G E D,k D M M,k A A L,k I D A,k K D E,k F R S,k E K D,k J I J,k B K T,k E A Q,k E M B,k B K S,k I E E,k J M T,k D T G,k F B S,k J E I,k J E K,k G I A,k E Q J,k E Q O,k D J B,k I I Q,k I G T,k J Q O,k F T S,k I I T,k J G S,k K B O,k F R Q]), ([N I L M,P Q R S,P O S T,N L M S],[k A A G,k A A O,k E L O,k A A F,k D A I,k E L G,k D A J,k K F O]),
  ([P J K O,P Q R S,N B D G,P O S T,N E F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k B J A,k E D G,k E E J,k E I M,k E I Q,k A A F,k G E D,k A A L,k A T T,k I D A,k B O E,k K D E,k D A S,k D G M,k B R Q,k E K D,k K O L,k K O K,k A F B,k D G T,k D J B,k J I M,k I G F,k F R S]), ([P Q R S,N B D G,P O S T,N E F J],[k A A A,k A A B,k A A G,k A A M,k K O M,k B J A,k E E J,k E I L,k A A F,k D M M,k A A L,k E J D,k I D A,k G F Q,k G F G,k K D D,k D G M,k D G S,k E J T,k D O B,k G E I,k B R Q,k K O L,k J F D,k B D K,k F R I,k J O M,k B T D]),
  ([P D G J,P G J K,P F K M,P M Q S,N D E M],[k A A A,k A A M,k I F T,k I D F,k E I S,k F R E]), ([P E F K,P G J L,P K O Q,P F K M,P M R S],[k A A A,k A A B,k A A G,k A A M,k F R F,k B J A,k E D G,k E I L,k A A L,k A T T,k F R J,k K B L,k J F R,k E J T]),
  ([P K O Q,P E F M,P M Q R,N D E R,P B I L,P I L M,P A B D,P F K M,P M R S,N B D G,P M Q S,P G I Q,P I Q R,P D J K,N D E S,P O Q T],[k A A A,k A A B,k A A G,k A A M,k A A O,k B J A,k E D G,k E I L,k G B A,k J K R,k A A L,k K E D,k A T T,k E O M,k F B O,k I M F,k I M L,k A J B,k J R I,k K O Q,k A F B,k D G T,k G B Q,k K O R,k D J F,k D E O,k G J A,k G E R,k G Q K,k E J T,k I M A,k I I I,k B O J,k F R L]), ([P I L M,N B D G,P M R S,P O S T,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k K O O,k D L S,k E E J,k E I M,k B A Q,k D A I,k D A F,k B T I,k E M K,k E O M,k E O R,k I D A,k B A B,k D A J,k A E R,k D A S,k D G M,k D G R,k G D B,k G A K,k J F D,k J K R,k J L E,k D I B,k D I M,k B F E,k I E E,k B F D,k B F F,k A R K,k F B O,k J D L,k J D T,k A R S,k G I A,k G I D,k E Q M,k E Q Q,k A R T,k D J B,k D D F,k E Q S,k I M F,k K O S,k E J D,k I I G,k F R O,k K B K,k I I S,k J R O,k F R F,k I M Q,k G J A,k G Q K]),
  ([N E F K,P I Q R,P K R S,N B D G,N E F J,P M R T,P M O Q,P M R S,P D G K],[k A A A,k A A B,k A A G,k A A J,k A A M,k B J A,k E D G,k E E J,k E I L,k A I S,k D M T,k D O A,k A A L,k A T T,k I D A,k D Q M,k G E R,k G F A,k D A S,k D G R,k E J T,k E I R,k J K R,k F S T,k J R O,k I D T,k F B O,k F R L,k J E Q,k G I A,k G J B,k J G E,k E Q S,k D J B,k D E A,k I M L,k I D F,k J R I]), ([P F K M,N B D G,P M O Q,P O Q S,P G J K,P M Q S,N D E M,P E F K,P M S T],[k A A A,k A A B,k A A G,k K O Q,k A Q K,k F R I,k B J A,k E D G,k E I L,k D G T,k F R M,k A T T,k K B T,k J G E,k E J T]),
  ([N B D G,P O S T,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k K O O,k K O T,k B J A,k E D G,k E E J,k E I K,k E I M,k A A F,k B A Q,k D M O,k A A L,k D A I,k D A F,k B T I,k E M K,k E O M,k A T T,k I D A,k B J T,k E J Q,k E L G,k E L K,k B A B,k D A G,k D A S,k D G O,k D G R,k G E K,k B T A,k B T D,k G D B,k G A R,k J K D,k J K R,k D I B,k B K I,k B F A,k E L F,k B E T,k B F B,k K Q A,k B E F,k F B J,k J D B,k A R A,k G I A,k E Q I,k A R T,k D J B,k D J G,k E Q S,k I M D,k I M L,k I M O,k J R I,k J R K,k K Q B,k I F D,k J F E,k D G T]), ([P M O Q,N D J L,P B D G,N E F J,P E F K,P K R S,P J L Q,P M R S,N D G J,P K M O],[k A A A,k A A B,k A A G,k A A M,k A A O,k E A G,k E D G,k E E J,k D M M,k D M O,k A A L,k A T T,k I M S,k F T K,k G E K,k G F S,k D T Q,k E M K,k E O M,k G B T,k J K I,k A Q S,k F B J,k F I S,k A Q R,k G G A,k D B J,k G M T,k D B G,k E S Q,k D B F,k G Q T,k I L O]),
  ([P E F M,P B E F,P K M Q,P Q R S,P F J L,P J L R,P F M O,P O S T,P M Q S],[k A A A,k A A K,k A A M,k I B E,k F J B,k G D Q,k A A L,k J J R,k G R I,k F L F,k K D F,k E J D,k F L A]), ([N J K O,P B E F,P M R S,N D G J,P F J M,P E F K,P J M O,P O S T],[k A A A,k A A G,k E D J,k E J D,k E J G,k A T T,k F I Q,k B Q S,k J F S,k F I T,k D T S,k J M D]),
  ([P B E F,P M Q S,P F J M,N I J M,P O S T,P K M Q,P Q R S,P E G J,P M R S,N D G J,P E F K,P J M O],[k A A B,k A A K,k K Q G,k D T I,k G E D,k I Q Q,k K D F,k F J G,k E K I,k J O A]), ([P J K O,P M Q S,N I J M,N E F J,P O S T,N D I L,N B E F,P M R S,P K M Q,P Q R S,P E G J,P G J K],[k K Q D,k F S G,k I Q Q,k K D F,k K O B,k E K I,k F S L])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N D G J,N F K M,P O S T,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O I,k K Q D,k B J A,k D T I,k E A G,k E D G,k E E J,k A A F,k D M M,k D M O,k D O A,k A A L,k A L T,k A T T,k I D D,k I M S,k J F B,k E J Q,k B B I,k A I J,k J F E,k E I R,k E I S,k E J A,k A M L,k D O S,k D T M,k D T O,k B Q E,k A M K,k G E F,k F S J,k K Q E,k B R K,k E K F,k E L G,k E O I,k J F D,k B Q A,k A M D,k D S R,k F S I,k J S K,k E J I,k E O M,k F R K,k K Q I,k G M T,k K Q J,k D B D,k E J D,k E J G,k G G A,k B E B,k B Q S,k J F S,k F B K,k D T R,k J M B]), ([N F K S,P F M Q,N I J M,P Q R S,P F J M],[k A A A,k A A B,k A A G,k A A M,k K O I,k J M F,k E I L,k A A F,k A A L,k E K I,k G F Q,k J M B,k B R K,k E O I]),
  ([P Q R S,N F K M,P O S T,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k K O I,k K O O,k K Q K,k E D G,k E E J,k E I L,k A A F,k D M M,k D M O,k D M Q,k D O A,k A A L,k G M S,k I D A,k J F B,k B A R,k B B I,k G F Q,k E I R,k E I S,k E I T,k E J A,k B R K,k G F S,k B Q E,k E O I,k E K F,k E L G,k F I S,k B D B,k F G R,k J F D,k J K A,k D D R,k D S S,k D S T,k G I E,k B J O,k K Q F,k D O K,k K Q L,k F B K,k B Q S,k B R A,k E J G,k J O L,k K D F,k A Q Q,k E G R,k K O D]), ([N F K M,P O S T,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K Q D,k K Q K,k K Q M,k B J A,k E D G,k E E J,k A A F,k A I S,k D M M,k D M O,k D M R,k D O A,k A A L,k G M S,k E M K,k E M Q,k E O M,k I D A,k E J Q,k A J I,k B A R,k B B I,k A F M,k J J J,k E I R,k E J A,k F K D,k B Q E,k F I S,k J K D,k J K F,k J K I,k D D T,k D O R,k D S R,k D Q Q,k I Q D,k E L G,k F E E,k F L B,k J K K,k G T K,k D O J,k G G J,k G K L]),
  ([P E F K,P D G J,P F K M,P O R S,N E F J,P L Q R,P I Q R,P B E F,P M R S],[k A A A,k A A B,k A A G,k A A M,k A Q K,k E R R,k F I M,k F I O,k B J A,k E E J,k E I L,k E I M,k A I S,k D M M,k F J D,k I D A,k K D A,k K B K,k J K R,k J L B,k E K A,k D D T,k D Q Q,k G G J,k G I E,k I B M,k G J O,k E T S]), ([N G I Q,P D I L,P L R S,N A F M,P E K M,P B E F,P F S T,P D G J,N B E J,N A B D,N D G I],[k A A A,k A A B,k K O I,k A M I,k D D T,k I K D,k E I M,k A M G,k G G J,k E M B,k D B F,k E S J,k G K E,k J A Q,k G O T]),
  ([N J L Q,N B E J,P D G J,P B E F,P F S T,N E F O,N L O R,P I Q R,N G J L,N A F M,P E K M,N A B D,N D G I,N L O Q,P O R S,N G J M,N J M O,N I J Q,N G J Q,N D E J],[k A A A,k A A B,k A A M,k A A O,k A F G,k A F K,k E G I,k E G K,k E G L,k E G O,k E G Q,k B J M,k B G S,k D K K,k E I M,k D K T,k F T M,k B S S,k D S R,k K E A,k E I R,k J F L,k J Q R,k B I D,k F S T,k K Q Q,k B K O,k E A O,k D M T,k E M D,k J L D,k K Q R,k F J D,k J R I,k J R O,k J A L,k I D T,k E S J,k D E B,k G G J]), ([P G I Q,N B E J,P D G J,N G K L,P B E F,P F S T,N E F M,P E J M,P M R S,N K M R,P I Q R],[k A A M,k J R O,k I D S,k I D T,k J R K,k D E B,k J A O,k G G J,k E S J]),
  ([N K M O,N L O Q,N D G I,P B E F,P F S T,P L Q R,P D G J,N A B D,N E F M,N D E G,P M R S,P I Q R,N E F O,N L O R,N G J L,P O R S,N I J Q,N G J Q,N D E J,P F J M,N D E K],[k A A A,k A A B,k A A G,k A A K,k A A M,k D A S,k D R B,k E I R,k B G S,k B J A,k D Q M,k E I M,k A A F,k D O J,k D O M,k I D S,k F G M,k G D R,k B I T,k A S I,k K B K,k B E R,k D F O,k D S M,k F E A,k F K Q,k F T E,k G K G,k G S I,k A D B,k K Q S,k K Q T,k A M I,k D D T,k D E S,k A M G,k G G J,k I O F,k D B F,k E S I,k J S T,k I T F,k D S R,k G O R,k I O G,k E A M]), ([P D G J,P B E F,P L Q R,P M R S,P I Q R,P O S T,N E F J,P J Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K Q D,k K Q O,k B J A,k E E J,k E I L,k E I M,k A A F,k A I S,k D M O,k A A L,k D A I,k F G S,k G A B,k I D A,k E J Q,k A J I,k D Q M,k D A J,k F G Q,k K Q Q,k A J A,k D M T,k I D F,k F D Q,k G E R,k G E S,k J L D,k J L F,k A D K,k F J D,k B F E,k F J F,k G I R,k B F F,k K R A,k G F A,k I Q S,k E L G,k E F T,k J Q O,k B Q E,k D D R,k D S R,k J S K,k F J M,k J A L,k G G J,k E S J]),
  ([N E F M,P E G I,P L Q R,N D G I,P G J K,P M R S,P F K M,P E G J],[k A A A,k A A G,k A A M,k I O I,k A A F,k A A L,k E I R,k E J A,k G F A,k B Q E,k E L G,k F S J,k I O G,k J S K,k D S R]), ([P E F M,P B E F,P F K M,P M R S,N D G J,P L Q R,P F J L],[k A A A,k A A B,k A A G,k A A M,k F J D,k D T I,k E D G,k E I M,k J L B,k A T T,k J L D,k D T O,k D M T,k F I M,k K O R,k K B K,k E J D,k B E L,k J G D]),
  ([N K M O,P G J K,P I Q R,P L Q R,N D E G,P O R S,N E F M],[k A A A,k A A B,k A A G,k A A M,k A A O,k B F K,k E I R,k E A G,k E D G,k E I M,k D O J,k B A D,k B I D,k B L G,k I E F,k I O I,k A T T,k K B K,k G D B,k B I B,k I E G,k D J B,k D O S,k F E A,k F K Q,k D Q A,k G B Q,k G K F,k G S G,k E B J,k G I G,k G O D,k K E A,k D B F,k G B K,k I L J]), ([P G J L,P A D I,N A F K,P E G K,N B F M,P B D I,N D E J,N E F M,P L Q R],[k A A A,k A A B,k A A G,k B J A,k E A G,k E D G,k A A F,k A T T,k E J Q,k G B Q,k I O J,k D Q Q,k G O D,k G S J,k G J G,k G G K]),
  ([P B E F,P M Q R,P L Q R,P M Q S,P M R S,P I Q R,P O S T,N E F J,P J Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K Q O,k K R B,k E A G,k E D G,k E E J,k E I M,k A A F,k B A Q,k A I S,k D M M,k A A L,k D A I,k D T I,k A L T,k A T T,k F I F,k B A B,k D Q M,k K R E,k D A J,k A I L,k G D B,k A Q K,k D O K,k D O M,k I E B,k K R F,k D Q A,k D M T,k B E R,k G B D,k G F A,k F D Q,k F K L,k J L F,k E J A,k E B M,k E K F,k E L G,k A D K,k A G K,k F J F,k B Q E,k I E E,k G B K,k J S K,k A O E,k D E F,k D I M,k D S R,k A O D,k G G Q,k G I S,k I O G,k E T J,k D B I,k K R G,k D O S,k G O O,k I Q R,k D B O,k D T R,k E S I,k G J I,k I T I,k G Q R]), ([N E F M,P L Q R,P G J K,N B D I,P M R S,P F K M,P I Q R,N D E G,P O R S],[k A A A,k A A B,k A A G,k A A M,k K R F,k E D G,k A A F,k G F D,k A T T,k E L I,k G B D,k I E E,k E J A,k D I M,k B Q E,k J S K,k G B K])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P K M O,N B D I,N E F G,P B D G,N B E F,P O S T,P F K M,P M Q S,P E F M,P G J K],[k A A A,k A A G,k D J J,k D J K,k B D O,k G F E,k A A F,k G B D,k B D L,k E L J,k E I S,k A R I,k F R E,k G D D,k J O E,k G O J,k F B S,k I F I,k G G A,k D B D]), ([N Q R S,P O S T,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O I,k B T I,k K Q D,k K Q O,k B J A,k E A G,k E D G,k E E J,k E I L,k E I M,k A I S,k D M M,k A A L,k D A I,k E M K,k E M Q,k E O M,k E O R,k D A F,k A T T,k I M S,k D Q M,k D A J,k K R I,k A I L,k D B J,k G M S,k G M T,k D T I,k K R J,k K R K,k E I R,k K B K,k F S T,k B T B,k F R O,k K B L,k B T D,k J G D,k E J T,k E J D,k J G E,k K E D,k A M L,k D T O,k G B K,k A M K,k J L B,k F B O,k J D E,k G G A,k E T B,k D B F,k D B G,k I L J,k G R S]),
  ([P L Q R,P J K M,P O S T,P Q R S],[k A A A,k A A B,k A A G,k A A K,k E I M,k A A F,k K D B,k K E R,k G D S,k B T E,k B T D]), ([P G I L,P B E F,P E F M,P O S T,P J L Q,P F J L,N K M O,N F M Q,N F M R],[k A A A,k A A B,k A A G,k K O I,k E I M,k J I F,k E M B,k J M L,k K B O,k F J E,k B T E,k B T D]),
  ([P G J K,P J K M,P O S T,P Q R S,N D E G,P E F M],[k A A A,k A A B,k A A G,k A A M,k K R M,k B J A,k E D G,k A A L,k E K D,k A T T,k G B G,k K D D,k E J D,k J G D,k A R I,k K F S,k F R S]), ([P F M O,N K M O,P Q R S,P A D G,P E J K,P D G J,P B E F,P O S T,P G I K,P E G I,P A E F,P E F M],[k K G J,k F B L]),
  ([N K M O,P E F M,P O S T,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O I,k K Q D,k K R L,k E I R,k B J A,k E D G,k E E J,k E I L,k A A F,k A I S,k D M M,k A A L,k D A I,k K R M,k B I T,k A T T,k I D A,k I M S,k D Q M,k B A R,k G F Q,k D A J,k E K D,k B A K,k D S M,k A I L,k B R K,k K R Q,k E O I,k D T I,k G M S,k F J B,k F J D,k K R O,k A M E,k D D R,k D O Q,k D S T,k E A A,k G I E,k K R R,k J G T,k J O O,k K F O,k B T D]), ([P B E F,P K Q S,P Q R S,P E F O,P O S T,P F K M,P K M O],[k A A A,k A A K,k A A M,k F J G,k F I M,k J M S,k D O D,k E J I,k J O G]),
  ([P E F M,P O S T,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A M,k K O I,k K Q D,k K Q O,k K R L,k K R S,k B J A,k E A G,k E E J,k A A F,k A A L,k B D O,k B I T,k I D A,k I M S,k G F A,k B D L,k D S M,k B R M,k A R I,k E O I,k F R S,k J I I,k E L E,k K R T,k G M S,k G M T,k D T I,k K R K]), ([N B E F,P O S T,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A M,k K O I,k A F L,k K Q D,k K Q O,k K R L,k K S A,k B J A,k D L S,k E A G,k E D G,k E E J,k E I L,k A A F,k A A L,k G M S,k A Q K,k D J R,k B I T,k G Q O,k G M T,k A T T,k G O G,k G F Q,k D T I,k D J Q,k G F J,k D I J,k A F E,k B R K,k G F G,k E L G,k I E D,k E O I,k E J D,k I E E,k E K R,k G B D,k E I S,k G F F,k K Q J,k E K I,k D K D,k G B S]),
  ([P K M Q,P B D G,N D G I,P M R S,N M O Q,P O S T,P J K O,P B E F,P F K M,P Q R S],[k A A B,k A A G,k A A M,k K O I,k G F F,k A A F,k B R M,k E O G,k E O I,k J O E,k F J G,k D O O,k I G F,k K G G,k D J B]), ([P K M O,P Q R S,P B E F,P O S T,P F K M,N K M Q,P E J K,P G I K],[k A A A,k A A G,k K O I,k E I S,k G A D,k I Q S,k B K F,k K R T,k E L E]),
  ([P O S T,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k K Q D,k K Q O,k K R L,k K S A,k K S B,k B J A,k E A G,k E E J,k A I S,k D M O,k D M Q,k A A L,k A Q K,k D O J,k A D R,k B I T,k I E B,k F I F,k I D A,k D Q M,k G E O,k D O B,k G F J,k A I L,k D S M,k G F G,k E K F,k E J D,k G E L,k K S D,k E I S,k K S E,k I E F,k E K R,k K B R,k D J B,k I E D,k D E E,k E A L,k G I F,k J I I,k J Q S,k F B R,k K G D,k I G E,k D T I]), ([N E F M,N K M O,N D G I,N D E G,P M O S,P Q R S,N J O Q,P F K M],[k A A A,k A A B,k A A G,k A A M,k A Q K,k D S L,k B J A,k E A G,k E I M,k A A F,k D O J,k A A L,k D M T,k B A A,k B I T,k I E B,k G F J,k G E T,k D S M,k E G T,k E K F,k E K R,k E L G,k B M Q,k G B R,k I E D,k I O F,k I E E,k B M O,k B I A,k D E E,k D O Q,k E A Q,k D T I,k A B O,k J Q T,k F A R]),
  ([P L Q R,P F K M,P B E F,P Q R S],[k A A A,k A A B,k A A M,k E I M,k G E T,k K D B,k D M T,k F I O]), ([P E F K,P K O S,P Q R S,P F J L,P B E F,P F K M],[k A A A,k A A B,k A A M,k F I R,k F I O,k K S I,k B J A,k A A L,k E K D,k K D D,k J G R])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P M O Q,P F K M,P B E F,P E J K,P Q R S,P F J L,N D G I,N D E G,N O S T,N J O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k K S I,k D S L,k B J A,k A A F,k A A L,k B A A,k B I T,k E K D,k E O F,k B S J,k G F A,k G F J,k D S M,k B M K,k B S I,k K S G,k J G A,k J G E,k A F S,k E L D,k D O S,k F K G,k K S J,k D O B,k G F G,k E J D,k F J L,k F S G,k J M I,k A G A,k D T I,k E S D,k F J E,k D B O,k G G J,k K F G,k D D R,k E M A,k I S M]), ([P F K M,P Q R S,N D G I,P B E F,P E J K,N D E G,N J O Q,P F J L,N O S T],[k A A A,k A A B,k A A G,k A A M,k K S I,k K S K,k D S L,k B J A,k A A F,k A A L,k B A A,k E K D,k B R M,k E L G,k E O F,k J I E,k B D K,k B E O,k F J A,k G F G,k B E M,k K S G,k E J D,k B O R,k F S Q,k B O Q,k E I S,k F J L,k G B J,k J A K,k G F F,k D T I,k J Q O,k E O G,k D D R,k G G J,k E S F,k E S J,k D O O,k J Q M]),
  ([P Q R S,P B E F,P F J M,N D E J,N D G I,P F J O,P F J L,N D E G,N O S T],[k A A A,k A A B,k A A G,k A A M,k D S L,k B J A,k D Q M,k E I L,k A A F,k A A L,k B A A,k E J Q,k E O F,k G E O,k G F Q,k K S L,k B R K,k E J T,k B B I,k D O A,k J F B,k J F E,k J F L,k E J A,k D O S,k G F S,k B O Q,k E K F,k E L G,k F I R,k F S K,k J M A,k J F D,k B B L,k E R T,k F I T,k D D R,k E J D,k K E Q,k E O G,k G E M,k D Q S,k D T R,k F J Q,k G G J]), ([N F K M,P B E F,N D G I,N D E J,N D E G,P L Q R,P F I L,P F J L,P I Q R,P M Q R,P M R S,P J Q S,P F J Q,P F J M],[k A A A,k A A B,k A A G,k A A M,k J L I,k B B I,k D S L,k B J A,k A A F,k D O A,k A A L,k B Q E,k E I R,k E I S,k B A A,k E J Q,k A F M,k F I S,k J F E,k F K A,k J K D,k J K F,k J K I,k D D T,k D O R,k D S R,k D Q Q,k D T O,k I Q D,k E L G,k F E E,k F L B,k J K K,k G T K,k D O J,k G G J,k G K L]),
  ([P D G J,P D L M,P F I L,P M Q R,P L Q R,P K R S,P B E F,P F R S,P E J K,N D G I,P I L M,N J K M,P F K M,P M Q S,N D E M],[k A A A,k A A K,k A A M,k K O Q,k E I S,k J Q O,k F D S,k D D R,k D G M,k D S R,k A D K,k J S K,k G I R,k A S O,k F J M,k A S M,k G G J,k E S I,k E S Q,k I K M,k I T L,k D B I,k G R A]), ([P K M O,P B E F,P M O S,N D E G,P L Q R,N D G I,P M R S,P F K M,P F I L,P M Q R,P E J K,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A M,k B O R,k B D O,k F D R,k F K M,k J O K,k F S Q,k D S L,k A A F,k A D R,k A A L,k B Q E,k B D L,k B J E,k B A A,k G F A,k F G F,k F J A,k E B M,k E K F,k E L G,k A J B,k G B R,k I E E,k K S Q,k D O T,k D T I,k D T R,k F S J,k G J J,k G O O,k K R D,k J S K,k D B O,k D E R,k D I M,k E S I,k G J I,k G A O,k I T I,k E A R,k G Q Q]),
  ([N D G J,P I Q R,N D E G,P L Q R,N K M O,P B E F,P M R S,P F K M,P F J L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K R E,k E I R,k D T I,k E D G,k E I L,k A A L,k B L G,k G D R,k I O I,k K R F,k A T T,k I E G,k K B L,k D O S,k E O L,k E B I,k G B O]), ([N F M R,P B E F,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k K S F,k E D G,k E E J,k E I M,k A I S,k D M M,k D M O,k D M Q,k D M R,k D O L,k A A L,k F I F,k I D A,k J K L,k B A R,k B A T,k A I L,k E K Q,k J K T,k K S M,k D T E,k B M T,k E M K,k E O M,k E O R,k J K Q,k J L D,k K S O,k E M J,k D M T,k K R E,k K Q Q]),
  ([P O R S,N A B E,N D G I,P D G J,P B E F,P L Q R,N K M O,N E F M,N D E G,P M R S,P I Q R,N A B D,N G J L,N I J Q,N D E J,P F J M,P F O R,P F K L],[k A A A,k A A B,k A A M,k K O I,k D A S,k F J F,k E I R,k D Q M,k E I L,k E I M,k D O J,k I D S,k A A L,k E K O,k I E F,k A S K,k G E S,k K B K,k G E R,k F G T,k A J S,k F K Q,k F T E,k K R A,k G S I,k J Q L,k G G J,k E L R,k D D R,k J Q R]), ([N B F M,P B D G,N K M R,P I O R,N G K L,N D G I,N A B E,P D G J,P J K M,P E J K],[k G S I,k G G J,k D D S,k D E B,k J R M,k G S F]),
  ([P B F M,N E F M,N K M O,N B F J,P M Q R],[k A A A,k A A B,k A A M,k B J A,k E A G,k D O J,k D O K,k A A L,k B I T,k E T J,k F K O,k G G Q,k E K R,k D E E,k I E D]), ([N A B E,N B F M,N D G I,P D G J,P B E F,P L Q R,N K M O,N E F M,N D E G,P M R S,P I Q R,N G J L,N I J Q,N D E J,P F J M,P F O R,P F K L,P A D E],[k A A A,k A A B,k A A K,k A A O,k A A Q,k E I R,k B G S,k D Q M,k D A S,k K T A,k G D R,k E M J,k K T B]),
  ([N O R S,N L O Q,P E J K,N B E K,N E K L,P B E F,P A B E,N D I Q,P F K O,N A E J,N E F R],[k A A A,k A A B,k A A M,k A A O,k A G D,k B J A,k E M J,k E O B,k E O L,k E J T,k I K I,k I T D,k I K L,k I T E,k E J D,k D J I,k E B O,k G J K,k J Q J,k K E D,k D B E,k E S J,k G O R,k J A L,k E A O,k J S J]), ([N F S T,N E F R,N A E J,N I J O,N L O Q,N D L Q,P F M O,P M O Q,P F K L],[k A A A,k A A B,k A A M,k J Q K,k E I M,k A A L,k E B O,k E K L,k J Q I,k I T J,k D E J,k G K T]),
  ([P B E F,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k K S F,k K S T,k B J A,k E A G,k E D G,k E E J,k E I L,k E I M,k A A F,k A D R,k B A Q,k A I S,k D D I,k D M M,k D M O,k D M Q,k D M R,k A A L,k B E S,k F J D,k B I T,k F I F,k I D A,k E J Q,k E O F,k F G G,k B A B,k D Q M,k B A R,k B E R,k D O J,k I E B,k A I L,k D S M,k B B R,k I E G,k K S M,k A R D,k B T I,k E E I,k E M K,k E M Q,k E O D,k E O M,k E O R,k G A B,k G A F,k G D B,k E K O,k K S O,k A L R,k A Q K,k B D K,k K S R,k A I T,k D M T,k E I R,k K B K,k K S S,k D R B,k F K L,k G E R,k J L F,k A S K,k F S R,k F S T,k I D I,k I D S,k A G K,k E B I,k B K D,k K T D,k D T B,k G S I,k K T E,k G A M,k E S E,k E S G,k E S I,k B J Q,k I J D,k I K J,k I K M,k I T G,k I T K,k E G M,k F D T,k G K E,k G K G,k K T F,k K T G,k G E G,k K Q T,k K R A,k D G R,k G I L]), ([P F M O,N K M R,P G I Q,N B D G,P E G K,P M O Q],[k A A A,k A A B,k A A M,k A A O,k E I K,k A A L,k F R L,k G F J,k I O K,k E M K,k D I B,k J R O,k I D T])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P F K L,P M O Q,P D G J,N E F J,P M R S,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K S F,k K T I,k B B F,k B J A,k E E J,k E I K,k E I L,k E I M,k B A Q,k A I S,k A A L,k G M S,k B I T,k G O B,k I D A,k B D I,k B D J,k G E S,k B A B,k A J J,k D Q M,k D L B,k D G M,k D G Q,k D G R,k D G S,k G F A,k E K A,k A S D,k G A S,k G A T,k E I R,k F S T,k K T J,k D J R,k J G A,k J G B,k J G F,k J O M,k B K K,k B K M,k E L R,k E L S,k D I B,k E L F,k B T A,k F Q R,k J M K,k I D F,k K Q A,k E M K,k F T S,k G E T,k G F G,k E M A,k E G B,k K F G,k K F K]), ([P M S T,P Q R S,P E F M,P F M S,P D G J,N E M O,P J K M],[k A A A,k A A K,k A A M,k K F K,k G D S,k A A L,k E J D,k K D D]),
  ([P Q R S,N I L Q,P A B D,P E F K,N E F J,P M O Q,P E F M,P D G J,P L O S,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A M,k B J A,k E I L,k E I M,k D M M,k A A L,k F T S,k G F Q,k G F S,k E J T,k E I R,k J F K,k J L T,k J M K,k A Q T,k K T L,k A R L,k K F G,k E Q I,k E M A,k I I A,k G E J,k K D B,k D J F,k F B G,k G I A]), ([N F M O,P M O Q,P M R S,P F S T,N E F J,P D G J,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K S F,k K T I,k K T K,k B J A,k E E J,k D M Q,k D O J,k A A L,k B F J,k E E E,k G M S,k D J O,k B I T,k G O B,k I D A,k B D B,k B T R,k D L B,k D A S,k D G M,k D G Q,k D G R,k B S L,k J G A,k J G B,k G A S,k E L D,k E L S,k B K M,k B Q O,k K T M,k E M K,k J K D,k A Q S,k F B J,k J D B,k A R S,k G I A,k E Q I,k A R T,k D J B,k D J G,k E Q S,k I M D,k I M L,k I M O,k J R I,k J R K,k K O Q,k I F D]),
  ([P M O Q,P O R S,N E F J,P D G J,P F S T,P M R S],[k A A A,k A A B,k A A J,k A A M,k A A O,k K T I,k K T K,k K T O,k E E J,k D M O,k A A L,k B F J,k G M S,k D J O,k I D A,k B S J,k F R L,k G E K,k G F J,k J K K,k D A S,k D G R,k J M E,k A Q I,k I D S,k E M K,k A Q S,k J A J,k J R K,k A R S,k B Q E,k A R T,k F B J,k E Q S,k G I A,k I M O,k D J G]), ([P O R S,P D G J,N E F J,P F S T,N B F M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O I,k K S F,k K T I,k K T Q,k B J A,k E E J,k E I M,k A A F,k A I S,k D D I,k A A L,k B F G,k A F O,k G M S,k D L A,k I D A,k B R M,k E J Q,k E L G,k E O F,k D Q M,k B F I,k D K Q,k B E Q,k D A S,k D G M,k E O I,k F A E,k J F D,k I G A,k K O Q,k B G S,k D L L,k J Q O,k D I B,k F S Q,k F S S,k E B L,k E G T,k B O J,k A M Q,k I D T,k E G B,k A R F,k A R O,k F B M,k F R O,k A R T,k G I A,k G I B,k K B K,k E Q S,k D J B,k D D B,k E O M,k I M E,k I M I,k I M J,k F R S,k G Q F,k J R A,k E R G,k E M A,k I K B,k K D S,k E G F]),
  ([N K R S,P K O Q,N I L O,P O Q S],[k A A A,k A A B,k A A O,k E I L,k K E D,k K D G,k E L Q]), ([N B D J,N D E S,P F J M,P M R S,P G I Q,P I Q R,P G I L,P D G J,N D E M,P M Q S,P F K R,N I L O,P O Q S,P K O R,N D E R],[k A A A,k A A B,k A A G,k A A M,k A F A,k I L R,k D J B,k A A F,k A A L,k A E R,k I L S,k D I L,k E J D,k K T S,k I M D,k I M L,k J R I,k K O Q,k I F D,k I F F,k J R K,k E L G,k I M O,k G E K,k D J G]),
  ([P D G J,N B F M,P M R S,P F S T,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k K T I,k K T R,k B J A,k E A G,k E E J,k E I L,k A A F,k B A Q,k D M M,k D M O,k A A L,k B F J,k G M S,k E M J,k E O B,k E O L,k E O Q,k B I T,k G M T,k I D A,k E J Q,k B A B,k B L F,k B S I,k D I J,k D A S,k D G M,k D G O,k D G Q,k D G R,k G E E,k G D A,k B T F,k G A J,k G A R,k G A S,k J K B,k J K Q,k D I B,k D I L,k D I T,k E M I,k I K I,k A R J,k A R S,k J E E,k E Q G,k A R T,k E Q Q,k E Q S,k K T T,k G I A,k F B O,k I E D,k I E E,k B K I,k E L G,k E L M,k E L F,k F B J,k K Q A]), ([N F K M,P M O Q,N E F J,P B D G,P K R S,P M R S,N D G J,N D J L],[k A A A,k A A B,k A A G,k A A M,k E D G,k A A F,k D M O,k D O A,k A T T,k E B G,k B B I,k J F E,k E I R,k D T O,k K Q E]),
  ([P E F M,N D J K,P B D J,P M R S,N E F J,N J K R,N K M S,N D G J,P J L O,P M O Q],[k A A A,k A A G,k A A M,k A A O,k K T I,k A F B,k D T L,k E A K,k E D K,k E E M,k D M M,k A A L,k G M T,k A T T,k I M S,k F R L,k J G D,k J G E,k E B D,k D T O,k K D D,k E M K,k E O M,k I L J,k J L B,k D B F,k F B O,k G G A]), ([P M O Q,P K R S,P B D J,N E F J,N D G J,N B F M,P M R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k A F B,k K T I,k B J A,k D T I,k E A G,k E D G,k E E J,k E I L,k A A F,k A A L,k A F O,k G M T,k A T T,k I D D,k E J Q,k G B K,k A I J,k G R T,k J S O,k L A B,k D I T,k G F A,k E I R,k B L Q,k G B G,k G R S,k K B L,k I L I,k E B I,k E M J,k L A D,k D J R,k G F J,k E M K,k E O M,k K R F]),
  ([N Q R S,N J K R,N B F M,P B D J,N B D I,N E F G,N M O Q,P M O S,N D G J],[k A A A,k A A G,k A A M,k A A O,k D L A,k A F B,k A A F,k D M D,k E M K,k E O M,k E L G,k J S K,k D I M,k I E E,k I F G,k A F Q,k F B M,k G B R,k G G A,k E K F,k D B F,k B J E,k I L J,k G R S]), ([P E F M,P Q R S,P E I K,N O S T,N M O Q,P F M O,N D G J,N D G I,N B D I,N E F G,P B D G,P O R S],[k A A A,k A A B,k A A G,k A A M,k A R I,k F R O,k B J A,k D T I,k E I M,k A A F,k D M D,k A A L,k B I T,k E L G,k E O F,k F R S,k F B M,k J I L,k G G A,k E J I,k A B D,k D B D,k D D E,k I F G,k K G T,k G B R,k J F D,k J I J,k E K F,k B D K,k B J B,k G F G,k F K T,k E J D,k K B K,k G B J,k E M A,k K D S]),
  ([P K R S,P B D J,N E F J,N D G J,N B F M,P M R S],[k A A A,k A A B,k A A G,k A A M,k K O I,k A F B,k K S F,k K T I,k L A E,k B J A,k D L S,k D T I,k E A G,k E B T,k E D G,k E E J,k A A F,k D M O,k A A L,k D L A,k E O O,k B I T,k A L T,k G M T,k G O A,k A T T,k I M S,k B R M,k E L G,k E O F,k D I J,k D K G,k G B K,k A F F,k L A F,k B T S,k L A G,k D J S,k G Q M,k G Q O,k I E D,k I E E,k E B K,k K Q L,k E K R,k D B D,k G B R,k B O R,k G G A,k D K D,k D T R,k B O Q,k G E M,k F S G,k E O G,k E J D,k G F G,k K E Q,k D J Q,k F B K]), ([N M O Q,N K M O,P E F M,P E I K,N O S T,N D G J,N D G I,N B D I,N E F G,P B D G,N K M Q,N B F M],[k A A A,k A A B,k A A M,k A A O,k B O J,k D L A,k D T I,k E I M,k D M D,k E J D,k G B I,k E O B,k F R O,k L A G,k K B K,k E O M])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P B D J,N D G J,N B F M,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O I,k A F B,k K S F,k K T I,k L A I,k B J A,k D T I,k E A G,k E B T,k E D G,k E E J,k E I L,k A A F,k A A L,k A F O,k B Q E,k E L F,k B I T,k B F K,k A L T,k G M T,k G O A,k A T T,k I D D,k I M S,k E O F,k B Q F,k E J A,k J K M,k D I J,k D K G,k A E J,k B O R,k B K J,k K B L,k G B E,k G R S,k F G G,k I E D,k E O K,k F B O,k L A J,k G G A,k F R L,k D B D,k J G D,k I I F,k E B D,k K T S]), ([P J K M,P B D G,P M R S,P F J L,N E F G,P E F M,N B D J,N B F M,P K O Q,P G J M,P G J K],[k A A A,k A A B,k A A M,k A A O,k A F Q,k B I B,k G F L,k B J A,k E I L,k D M D,k D M E,k A A L,k G R M,k G B G,k G D F,k K B L,k K D D,k E J T,k E O M,k I I J,k D B G,k D J F,k G G A,k J L B,k F B O]),
  ([P B D G,P E F M,P M O Q,P M R S,N D G J,N E F J,N B F M],[k A A A,k A A B,k A A G,k A A M,k A O Q,k A F Q,k L A K,k B J A,k D T I,k E D G,k E E J,k A A F,k D M M,k A A L,k A E S,k A T T,k I M S,k E J Q,k F R L,k F T D,k J G D,k D L Q,k E J D,k B I G,k G B T,k L A L,k G R O,k B L O,k E I R,k E J L,k G F A,k J F E,k L A B,k A M K]), ([P E F M,P M O Q,N D G J,P M R S,N E F J,N B F M],[k A A A,k A A B,k A A G,k A A M,k L A K,k L A M,k B J A,k E D G,k E I L,k A A F,k A A L,k D J B,k D G T,k A T T,k E J Q,k F R L,k J F E,k J G E,k G F A,k E J T,k E I R,k K B L,k F M J]),
  ([P M O Q,N D G J,N E F J,P M R S,N B F M],[k A A A,k A A B,k A A G,k A A M,k A A O,k K T I,k L A K,k L A O,k B J A,k D L S,k E D G,k A A F,k D M O,k A A L,k D J B,k D J R,k G Q O,k A T T,k E J Q,k G E K,k I E F,k G F J,k I E G,k E K G,k E I R,k E O M,k D J F,k G F A,k K E B,k G B Q,k L A B,k D G T]), ([N E F M,N D G J,N E F G,P F J M,P M O S,P M R S,N B D I,N B D J,N M O Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A O S,k A E T,k D I I,k B J A,k D J B,k D T I,k A A F,k D M D,k A A L,k K T I,k I E B,k I E F,k B R M,k E J Q,k E L G,k E K F,k E J A,k I E G,k I E E,k G B R,k J M A,k B O Q,k B Q E,k D B G,k D I M,k D I A,k D L R,k G B J,k G B K,k G G A,k E J D,k J S K,k E O M,k G E M,k G F G,k E O G,k D J Q,k K E Q,k F B K]),
  ([P B D G,P E F M,N O S T,P E I K,P F M O,N D G J,N D G I,N B D I,N E F G,N M O Q,N B D J,N B E M],[k A A A,k A A B,k A A G,k A A M,k A A O,k B J A,k E I M,k A A F,k D M D,k B I T,k B R M,k E I B,k E L G,k E O F,k B R L,k G R O,k F B M,k E J T,k G G A,k A B D,k D B D,k D B G,k D D E,k I F G,k A M K,k G B R,k G B O,k E K F,k E O L,k B J B,k F R O,k L A G,k F K T,k E O M,k K B K]), ([N B F M,P F S T,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K S F,k K T I,k L A A,k B J A,k D L S,k E A G,k E B T,k E D G,k E E J,k E I M,k A A F,k D M O,k B F G,k A F O,k L A K,k L A Q,k B I T,k A L T,k G M T,k G O A,k A T T,k I M S,k E O F,k B R M,k D L A,k D K G,k L A R,k B R L,k B E Q,k F B M,k L A S,k E J T,k A R O,k G I D,k D A S,k D G T,k D I A,k A R T,k D D E,k G B O,k G B R,k E Q S,k E O L,k E K F,k F R O,k B J B,k G Q I,k F K T,k I M I,k K B K,k J R B,k E K D]),
  ([N M O Q,N J M O,P A B D,P F S T,N B E F,P B F M,P F O T,P M O S,P G I Q],[k A A A,k A A B,k A A G,k A A J,k E K F,k D F S,k J G S,k A G S,k E T I,k I B S,k A A S,k A R T,k G J M,k E Q S,k I M E]), ([N D G J,P A B D,P B F M,P M R S,P F S T,N B E F,P F O T,P M O S,P G I Q,N B D G],[k A A A,k A A B,k A A G,k A A M,k A F B,k D G T,k D I A,k B J A,k E D G,k E I L,k A A F,k A A L,k D J B,k A T T,k E J Q,k G B R,k J F E,k L B A,k F K O,k G F A,k J G E,k E I R,k E J T,k F M J,k K B L]),
  ([P M O Q,P A B D,P M R S,P D G J,P G I L,P G I Q,P F S T,P E F M,P G I O,N E F J],[k A A G,k A A J,k A A M,k A A O,k K O I,k A O T,k K T I,k K T Q,k L A A,k A A L,k B F J,k A F L,k E M J,k E O B,k E O L,k E O Q,k G A S,k A F J,k B L F,k J K B,k J K Q,k G A J,k B S I,k E M I,k A G T,k E T K,k J D E,k J D T,k B T F,k I B T,k G G M,k E Q I,k E Q Q,k A R T,k K T T,k E Q S]), ([N B D G,P E F M,P F S T,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k K O I,k K Q D,k K T I,k L A T,k E E J,k A A F,k A A L,k B F G,k A F L,k I D A,k E O F,k A F J,k D A S,k D G M,k D G O,k D G Q,k D G R,k G A O,k G A S,k L B B,k B L B,k L B D,k E M F,k E L G,k J G S,k L B A,k J F D,k A G S,k E T I,k J D D,k I B S,k G G M,k E Q I,k A R T,k D J B,k K O Q,k E Q S,k J Q O,k I M M,k A O F]),
  ([P J M O,P I L M,P B D G,N B F G,N D G J,N B D I,P M O S,P B F M,P F J O],[k A A A,k A A B,k A A G,k A E I,k B D B,k E D G,k E T I,k A T T,k A A T,k G B R,k D B D,k I F G]), ([N M O Q,P E F M,N O S T,P E I K,P B D G,N D G J,N D G I,N B D I,N E F G,P B F M,N B F G,P F J O],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O I,k B J A,k D T I,k E I M,k A A F,k D M D,k B I T,k B R M,k E L G,k E O F,k D I J,k E O I,k L B F,k E K F,k B J B,k F M G,k F M I,k B O J,k E J D,k G B I,k J G D,k E O B,k F K Q,k L A G,k K B K,k E O M]),
  ([N J K M,P B D G,N E F J,P M O Q,P M R S],[k A A A,k A A B,k A A G,k A A M,k K T I,k E D I,k E I R,k E J A,k B J A,k A A F,k A A L,k G M S,k A T T,k B Q E,k E J Q,k G F A,k J F E,k L A B,k A M L,k A M K]), ([P E F M,P F S T,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k K S A,k K T I,k L A T,k L B E,k B J A,k E A G,k E B T,k E D G,k E E J,k E I L,k A I S,k D M M,k D M Q,k A A L,k A F L,k D B L,k G M S,k B I T,k G M T,k G O A,k A T T,k I D A,k I M S,k D Q M,k G O G,k D T I,k D K G,k L B G,k F K O,k L B I,k J G D,k F D O,k F S T,k G B G,k E J D,k K B L,k K D D,k E J T,k E O M,k J G E,k D T O,k J L B,k A R K,k E T K,k A R J,k A B F,k E T A,k D D A,k G S E])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F S T,P M R S,N E F J],[k K T I,k L A T,k L B J,k A F R,k A F T]), ([P F M O,P B F M,N O S T,N F S T,N D G J,N D G I,P E I K,N B D I,N E F G,N B F G,P F J O,N B G I,P A B E,P M R S,N B E F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D J J,k G T Q,k B J A,k E I M,k A A F,k A A L,k A R G,k E O F,k F K O,k A T O,k E S T,k E T I,k B R M,k E O E,k A T Q,k A F R,k B R L,k L B G,k E J T,k D A S,k D G T,k D I A,k A A T,k E Q Q,k G B O,k J F R,k G B R,k G T O,k E O L,k J Q J,k I L Q,k F K Q,k E J D,k J I M,k B L L,k E K D,k K B K]),
  ([N G J L,P B F M,P M R S,N E F J,N D G J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K S F,k K T I,k L B K,k A M L,k D G T,k D T O,k B J A,k D T I,k E A G,k E B T,k E D G,k E E J,k D M M,k D M Q,k A A L,k A F L,k D B L,k B I T,k A L T,k G M T,k G O A,k A T T,k G O B,k I D D,k I M S,k B A L,k J Q F,k G O G,k D K G,k A I J,k E A B,k L B L,k D O S,k D J R,k J G D,k J G T,k E J D,k L B I,k F D O,k F S F,k K D D,k E O M,k J K S,k A R K,k E T K,k A R J,k A B F,k E T A,k D D A,k G S E]), ([P B F M,N D G J,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A M,k K S F,k K T I,k L B K,k L B M,k B J A,k D T I,k E A G,k E B T,k E D G,k E E J,k E I L,k A A F,k D M Q,k A A L,k A F L,k D B L,k B I T,k A L T,k G M T,k G O A,k A T T,k G O B,k I M S,k E J Q,k G O G,k D K G,k J F E,k L B L,k J G D,k J G E,k E J D,k E J T,k K O R,k G E R,k D J O]),
  ([N D G J,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K S F,k K T I,k L B K,k L B O,k B J A,k E A G,k E B T,k E D G,k E E J,k E I M,k A A F,k D M O,k A A L,k A F O,k L A K,k L A Q,k B I T,k A L T,k G M T,k G O A,k A T T,k I M S,k E O F,k B R M,k D K Q,k D L A,k E O E,k D K G,k L A R,k B R L,k A R F,k L A S,k E J T,k D G T,k D I A,k G B O,k J F R,k G B R,k E O L,k J Q J,k F R O,k E J D,k B L L,k K B K,k E K D,k E O M,k J I M,k F R S]), ([P G J L,P M R S,P D G J,N D E O,N G K L],[k A A A,k A A B,k A A G,k A A M,k I I R,k B G R,k B J A,k E D G,k A A F,k B L I,k I D F,k A T T,k E J Q,k E J D,k J F E,k K O R]),
  ([N E S T,P D J K,N D E O,P Q R T,N K M O,P F M O,P E F M],[k A A A,k A A M,k J E O,k A A L,k K D K,k J E T,k E J I,k I J L]), ([N M O Q,P F M O,P J K O,P A B D,N D E O,N O S T,P G I L,N D E R,N E F J,N G J K,P D I L,N B E M],[k A A B,k A A G,k A A J,k A A M,k A A O,k K O I,k D K Q,k B G T,k E F M,k A A F,k A I S,k A A L,k B G S,k E L G,k E O F,k D Q M,k B F T,k I E E,k J Q O,k A R F,k F B M,k F S Q,k G I A,k D J B,k I L S,k E O B,k F R O,k K B K,k E O M,k F R S,k J I I,k J I J,k E L E,k E M A,k L B S,k E Q S,k I M J,k I M K,k K D S,k E G F]),
  ([P F M O,N B E M,P J K O,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K S F,k K T I,k L B K,k L B Q,k E A G,k E E J,k A I S,k A A L,k D K A,k G M S,k G M T,k I D A,k A J J,k D Q M,k G D T,k D A S,k D G M,k D G R,k D G S,k A S D,k J Q E,k J O T,k J Q A,k D I Q,k A R Q,k A R R,k E Q M,k E Q Q,k I I Q,k L B T,k B O I,k K T J,k E F R,k F S T]), ([P A E F,P M O Q,P M R S,N E F J,P J L O,P F K O,P K O S,P E F M],[k A A M,k A A O,k K T I,k L B Q,k F B I,k F B O,k D M M,k D J O,k J L A,k K T K,k E O L]),
  ([N B F M,N K O Q,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k K S F,k K T I,k L B Q,k E J D,k B J A,k E E J,k A I S,k D M Q,k A F O,k G M S,k B L I,k B I T,k G O B,k I D A,k D Q M,k B B L,k L D A,k D L B,k D A S,k D J R,k D L A,k J G A,k E L B,k E L D,k J D F,k L D B,k E Q I,k G I A,k D J B,k I G T,k I M J,k J E S,k E Q S]), ([P M O Q,N K O Q,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k K S F,k K T I,k L B Q,k L D D,k E J D,k B J A,k E E J,k A I S,k D M Q,k A A L,k G M S,k B L I,k B I T,k G O B,k I D A,k D Q M,k B B L,k F K O,k D L B,k D A S,k D J R,k J G A,k E L B,k E L D,k J D F,k L D B,k E Q I,k G I A,k D J B,k I G T,k I M J,k J E S,k E Q S]),
  ([N K O Q,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k K S F,k K T I,k L B Q,k L D D,k L D E,k E J D,k E E J,k A A F,k D B L,k G M S,k I D A,k E O F,k D G R,k J G S,k G T Q,k L D A,k A R G,k E S T]), ([N M O Q,P G I L,N F S T,P K O Q,P G I Q],[k A A G,k J G S,k A A F,k E L G,k E O E,k J F D,k J Q J,k B D K]),
  ([P F M O,N F S T,P F J M,P G I Q,N L M R,P D G J,P D I L,P M O Q],[k A A M,k A A O,k A A L,k F R L,k G F J,k I D S,k I E E,k E M K,k E L M,k J R K,k J Q G]), ([P I Q R,P M R T,N E F J,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O I,k K T I,k L B K,k L B Q,k L D F,k B J A,k E A G,k E E J,k A A F,k D M M,k D M O,k A A L,k D K A,k G M S,k G M T,k I D A,k E J Q,k J Q G,k B Q J,k D A S,k D G M,k D G Q,k D G R,k D G S,k G E E,k J Q E,k G A S,k G B A,k J K D,k J K R,k J R K,k L D G,k J Q A,k D I Q,k E M I,k B T I,k B E S,k I D S,k A R R,k L D I,k A R L,k F B O,k J E Q,k E Q Q,k J G B,k E Q I,k G I A,k E Q S,k K T T])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N I Q R,P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K S F,k K T I,k L B K,k L B Q,k L D F,k E D G,k E E J,k D M Q,k A A L,k E M K,k G M S,k G O B,k I D A,k B A T,k G F G,k D L K,k D A S,k D G M,k D G Q,k G D M,k D J Q,k J F O,k L D G,k B K M,k E L S,k G F J,k K T M,k D J R]), ([P M R S,N E F J],[k A A A,k A A B,k A A G,k A A M,k K T I,k L B K,k L B Q,k L D F,k L D K,k B J A,k E A G,k E E J,k E I L,k A A F,k A I S,k D M M,k D M O,k A A L,k G M S,k L D J,k G M T,k I D A,k E J Q,k D Q M,k D G M,k D G R,k G E E,k J Q E,k L D G,k E L M,k D I Q,k J F D,k L D I,k G F A,k J G B,k E I R,k F S T,k K B L,k K D M,k E L Q]),
  ([P G I L,P E F S,P D G J,N E F J,N O Q T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L D L,k B J A,k E E J,k E I L,k A A F,k D M M,k A A L,k B T Q,k E O J,k I D A,k E J Q,k B T O,k B R O,k G A I,k F M F,k J K G,k G A J,k E L O,k E L Q,k J O J,k G E F,k G E R,k A R R,k E G J,k D M T,k K D T,k F B J,k F I S,k G M S,k D A S,k E Q Q,k G I A,k I L T,k D J E]), ([P E F M,P D G J,P M O Q,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O I,k A O Q,k L D L,k E B T,k E D G,k E E J,k A I S,k D M M,k D M S,k A A L,k B T Q,k E E G,k E M M,k E O A,k E O J,k K F F,k A S G,k I D A,k D Q M,k B A R,k B T O,k G A A,k F S M,k E K K,k D T A,k B D F,k A R M,k L D M,k B G D,k D D R,k D G M,k D S Q,k J S I,k G M S,k G D J,k F A M,k E S B,k E O K,k G G J,k F J J,k F J M,k E F Q,k K D I]),
  ([N G I L,P D G J,P M O Q,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O I,k L D L,k E D G,k E E J,k A A F,k A I S,k D M M,k D M O,k A A L,k E M G,k E O A,k E O J,k I D A,k E E R,k A J I,k D Q M,k B A R,k B A S,k D D R,k D G M,k D S Q,k D S T,k J S I,k D O Q,k G D K,k G M S,k G D J,k J Q B,k F A M,k D T A,k E O K,k I T B,k E S I,k G G J,k F J J,k F J M,k E F Q,k K D I]), ([P D G J,P M O Q,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k L D L,k L D O,k L D Q,k B J A,k A A F,k A I S,k D M M,k D M O,k A A L,k B T Q,k E O J,k K F F,k I D S,k E J Q,k G E K,k B T O,k G A I,k L D M,k J Q R,k E L O,k E L Q,k J A M,k G E F,k D Q O]),
  ([P M O Q,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k L D L,k L D R,k B J A,k E D G,k E E J,k A A F,k D M M,k D M O,k A A L,k E M M,k E O A,k E O J,k K F F,k D T I,k A T T,k I D D,k E J Q,k G E K,k G A A,k B R O,k G B F,k A I J,k G B M,k E K G,k E I R,k D O S,k D T M,k K E B,k G E F,k F S J,k E L Q,k J S J]), ([P G J K,P O Q T,P J K R,P K O R],[k A A A,k A A B,k A A G,k A A O,k E D G,k A T T,k G B I,k G B K,k E J D,k K E D]),
  ([N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k L D L,k L D S,k E D G,k E E J,k E I O,k A A F,k A I S,k D M M,k E O J,k I D A,k E B M,k E L G,k E O E,k D Q M,k B A R,k B R O,k I K K,k G A I,k J S I,k B O D,k D D R,k D G M,k D S T,k L D T,k J Q B,k D T I,k G M S,k E S I,k G G J,k F J K,k F J M,k E G B,k K E D]), ([P G I K,P B D G,P E O R,P D G J,P O R S,N B E F,P I K R,N J O R],[k A A G,k J R L,k F M R,k I A A,k D B J,k E T E]),
  ([P B D G,N G I L,N M O Q,P M R S,N D F J,N K R S,P F K O,P E J O,P E M O,P F J O,P D G J,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K O I,k L E A,k B Q E,k A K O,k E J L,k B J A,k E E J,k E I M,k A A F,k A I Q,k E L F,k F Q M,k E J A,k B A J,k F I J,k J A F,k B I T,k K E A,k B R M,k D Q M,k B B J,k I O Q,k L E B,k E F D,k E O I,k F Q J,k D S M,k F Q I,k F G J,k G O F,k E K I,k J S R,k A G E,k E S K,k E O M,k D B J,k B R B,k F K G,k E I A,k I S L]), ([N G I L,P M R S,N M O Q,N D F J,P F K O,P E J O,P E M O,N K R S,P F J O,P I K O,P D G J,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K O I,k L E A,k B Q E,k L E D,k E J L,k B J A,k E E J,k E I M,k A A F,k B R J,k E L F,k B Q F,k E J A,k D G M,k I T T,k B F O,k B I T,k K E A,k B R M,k B R I,k B K J,k B B J,k F O F,k I O D,k F F I,k B G S,k E F D,k E O I,k E J O,k F Q J,k I F Q,k I F R,k D I B,k F Q I,k E K F,k J S R,k D L B,k E K I,k B D B,k F Q G,k E O M,k G M R,k E M S,k B R B,k F R R,k B M E,k E I A,k I S R,k I J Q,k K K D,k E R F]),
  ([N K R S,N M O Q,P D G J,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k E J L,k B J A,k E I M,k E I O,k A A F,k A A L,k B R J,k E L F,k K E D,k A O M,k J A F,k B I T,k B R I,k B K B,k E J D,k E J O,k B B M,k F O M,k I Q L,k I R A,k I R Q,k J A S,k B B L,k B K L,k B O D,k E O B,k B K A,k B R O,k F F L,k E O J,k I I L,k B Q E,k L E E,k A T K,k B L T,k J G B,k A Q I,k F O F,k F R O,k K B K,k B K T,k E O M,k J I J,k F R S]), ([P F M O,N K O S,P E F M,N K M O,P G I L,P E F O,P O R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K O I,k L E A,k F R O,k B J A,k E I M,k A A L,k B I T,k K B K,k B G A,k E O M,k F R S,k J I I,k J I J,k E L E,k E M A,k E M B,k F O S,k K B O,k E J I,k F R Q,k K D S]),
  ([P G I L,N M O Q,P D G J,P M R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K O I,k L E A,k E E J,k E I M,k B A F,k A A F,k A O M,k B R M,k E L G,k E O E,k E O I,k F M S,k J F A,k J F D,k L E F,k D D G,k A O S,k F R E,k F Q A,k B O J,k E I S,k E J D,k F I G,k F O F,k B B M,k B M A,k F O O,k I Q L,k I R Q,k D B J,k E M O,k L E G,k B D B,k J G S,k J G T,k E G M,k E K F,k E I E,k K B O,k E S T,k F A E,k G R L,k I F Q,k D G R]), ([N K M O,P M O S,N G I Q,P D G J,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k L E A,k B O L,k E D Q,k E M L,k E E J,k B O J,k B B G,k F I G,k F O I,k E J D,k F Q G,k E O A,k I R Q,k E G M,k E K F,k L E I,k F F G,k F M M,k I F Q,k D B J,k D G M,k E S T,k G R L])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N D G I,P D F J,N J K R,N G I L,N G I Q],[k A A A,k A A G,k A A K,k A A O,k D D R,k D S R,k D T G,k A K J,k J S K,k A K K,k E O M,k A B J,k J T K,k F A I]), ([P J K S,N A B D,N E J M,P F L M,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k E E J,k F F T,k I D E,k D A M,k A O L,k I D B,k F E Q]),
  ([P B D G,P K M O,P M O S,P D G I,P O R S,P J M O,P F L M,P D F J],[k A A A,k A A B,k A A G,k A A K,k A A M,k B O R,k B S S,k E E J,k I D E,k A A L,k B Q E,k E R I,k G O F,k A O L,k F L R,k F J Q,k K A O,k L E L,k J T F,k E F E,k G S T,k I E I,k I O L,k E T O,k D D G,k G J D]), ([N J K S,N A B D,N F M O,N M O Q,P K M O,P M O S,N G I L,P O R S],[k A A A,k A A G,k A A K,k A A M,k A A O,k K O I,k L E A,k D F F,k D S I,k K A Q,k J T F,k J G S,k A A F,k B J E,k E F E,k B R M,k E K F,k B R L,k F Q G,k K A T,k E E T,k A D L,k A L O,k J T B,k G I T,k F I D,k I G D,k D A M,k F G A,k G O L,k K B F,k F J T,k I O R,k D M F,k D M I,k J G T,k J J M,k E I E,k E I J,k J T D,k J T K,k E F B,k E F J,k K F A]),
  ([N A B D,P K M O,N M O Q,N F M O,P M O S,N G I L,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k L E A,k D S I,k L E O,k E E J,k G D O,k A O M,k B J E,k A O L,k E K F,k F E Q,k F Q G,k I D B,k A L O,k D A M,k F F T]), ([P M O S,N F M O,N M O Q,N J K R,P D G J],[k A A A,k A A G,k A A J,k A A K,k A A O,k L E A,k D S I,k E E A,k E E M,k J G S,k A A F,k A O M,k L E J,k B R M,k E D R,k E I B,k E L G,k A O L,k B O R,k F O F,k F R B,k B R L,k B O Q,k B J E,k J F D,k F O O,k E K F,k E E T,k E J D,k F Q G,k J S J,k A L O,k E O L,k L E K,k L E Q,k L E M,k E O T,k E R A,k I D B,k D F T,k D G A,k J G T,k D I D,k I E J,k A S S,k F T E,k J B M,k A S Q,k J J M,k E Q D,k E I J,k I E Q,k F T Q,k A T E]),
  ([P A B D,P D F J,N M O S,N M O Q,N F M O,N M O R,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k E E J,k A A F,k E R A,k J L M,k I D E,k A O L,k E O T,k I D B,k D F T,k D G A,k J G T,k J J M,k E I E,k E I J,k J T D,k K E R,k E F B]), ([P Q R S,P D F L,N J K S,N G I L,P B D J,P J M O,P M Q R,N M O S,P K O Q],[k A A A,k A A G,k A A M,k K O I,k K B A,k A A F,k A A L,k K E R,k F L F,k E F B,k I B B,k J T D,k I K F,k E D S]),
  ([N B D F,N A B D,N I M R,N J K S,N G I L,N M O S,N M O Q,N D E G],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k L E A,k D A M,k D A O,k D A Q,k D A R,k E E O,k A A F,k B A Q,k A A L,k A O M,k A I K,k F L K,k I D B,k B R M,k E I B,k A O L,k E K F,k A E D,k E O I,k F E M,k G O K,k F E S,k J T G,k E J D,k I O L,k I O M,k F I E,k E F E,k E F G,k I J A,k L E T,k D F E,k E E I,k E O M,k A D I,k I L F,k J R E,k A D J,k D F B,k G G B,k G I K,k I B A,k A B I,k E T R]), ([N Q R S,N E K M,P G L M,N D F G,N M O R,N G M O,N F M O],[k A A M,k A A O,k E I J,k E O M,k J J M,k J R Q,k D M I,k D R F,k I O S]),
  ([P D F J,N F M O,N M O Q,N G I L,N M O S,N M O R,N G O Q,N I M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O I,k B E K,k E E A,k L E S,k E D G,k E E J,k J G S,k A A F,k J L M,k E E F,k E F K,k E E R,k E I B,k J T G,k J L K,k D M K,k A O G,k F E K,k L F A,k F F O,k F F Q,k F F R,k G O L,k D R G,k B J E,k E I R,k E I S,k E J D,k B A O,k E K F,k F K B,k I O T,k L F B,k F L F,k J S E,k J T K,k K E R,k A I I,k D R I,k D R O,k E D M,k G O E,k G S Q,k J T D,k I B G,k E D O,k E I E,k K B A,k J G G,k I R T,k D M F]), ([N F M O,N M O Q,N J K R,P D G J],[k A A A,k A A G,k A A K,k A A M,k A A O,k K O I,k D S I,k E E A,k L E R,k E A K,k E E M,k J G S,k A A F,k J S O,k E E E,k J L M,k E F K,k E L G,k B G L,k D A I,k J L K,k J S I,k D A J,k E O J,k B S T,k J T I,k L E I,k L F D,k A K T,k A L K,k D R O,k I J O,k J T K,k B M L,k E I J,k D S B,k J J M,k B D B,k D M I,k E K F,k F M M]),
  ([P E K M,N A B D,P G Q R,N D F J,P G L M,P J M O,P M R S,P O S T,P D G I,P A G I,P K M Q,P M Q S],[k A A A,k A A B,k A A M,k L E A,k F K B,k J D O,k E E J,k A I Q,k G G I,k D Q M,k A G D,k G G L,k G O F,k E T F,k D B A,k D B B,k I A D,k I E T,k I L M,k F Q J]), ([P F J M,N D J M,P D G I,N E F I,P G Q R,N A B D,P J M O,P M R S],[k L E A,k F I L,k F Q J,k G M Q,k I L M,k D B B]),
  ([N F J M,N E F I,P E I L,P I L M,P D G I,N I M R,N G L Q,N D F J,P G L M],[k A A A,k A A B,k A A K,k K O I,k L E A,k D R T,k B I K,k I E T,k E E J,k E I G,k D E D,k D I D,k G I J,k G M Q,k E T L,k E R Q,k G S L,k G G E]), ([N A B D,N D F J,P G Q R,P J R S,P K S T,P D G I,P J M O,P M R S,P E I L,P I L M,N I M R,N G L Q,P G L M,P F I L,P O S T,P A G I,P K M Q,P M Q S],[k A A A,k A A B,k A A G,k L E A,k L F F,k E E J,k B A E,k I O T,k G G I,k I O S,k L F I,k F I L,k L F G,k D B J,k G M Q,k G Q T,k D B B,k E S S,k I K Q,k J B A])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D F J,P K S T,P K M R,P M R S,P J M O,N G L Q,P D G I,P G Q R,P J R S,P G L M,P I L M,N I M R,P O S T,P A G I,P K M Q,P M Q S,N I L Q,P B G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L E A,k B I L,k B J A,k E A G,k E E J,k A I Q,k A O M,k F Q D,k E J R,k A K T,k G M R,k A J M,k F R E,k K A R,k D R J,k D Q G,k J F D,k L F J,k E F B,k E R I,k B R R,k D I D,k I E T,k I F E,k I R K,k G J E,k E Q B,k F D F,k I E Q]), ([P F J M,P A B D,P D G L,P K M Q,P M Q R,P G L M,P O R S,P J M O,P D F J],[k A A J,k L E A,k I I M,k I R K,k E Q L,k E Q B,k J A G,k I E L]),
  ([P A B D,P D G L,P M R S,P K M Q,P M Q S,P G L M,P O S T,N G L Q,P B G I,P G Q R,P M Q R,P O R S,P J M O,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L F L,k E E J,k A L J,k E R A,k I D E,k A L I,k A O L,k E O T,k I D B,k I E J,k D G A,k J J G,k F D D,k J B Q,k J D M,k G I O,k E Q D,k A T S,k D D D,k I E Q,k A T R,k F D F,k E Q S,k G J F,k I M O,k G Q J]), ([N B D G,P D F J,P F M O,P G Q R,P M R S,P K M R,N G L Q,P J M O,P O R S,N J K S,N G I L,N M O S,N M O Q,N D E G,P K M Q,P B G I,P M Q R],[k A A A,k A A G,k A A J,k A A K,k A A M,k D I D,k B T F,k E J O,k J T I,k A A F,k I D E,k A A L,k E I B,k E O F,k A O L,k I E A,k L F M,k D B B,k L F A,k A E G,k F F R,k F G B,k G O L,k D K R,k E J D,k F K A,k I E Q,k I O S,k F F E,k D D G,k D M I,k J B G,k J J G,k I L A,k J B Q,k I A S,k I E J,k E T R,k G J D]),
  ([P D G L,P A D E,P K M Q,P M Q T,N E J M,P G L M,P B D G],[k A A K,k L E A,k I E J,k G T B,k A O M,k E T Q,k A O L,k G J D]), ([N J K S,N M O S,P M R S,P G Q R,N G I L,N M O Q,P F M O,P O R S,P M Q R,P J R S,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L E A,k B S R,k B T F,k B G F,k D F I,k D L D,k D S R,k E B Q,k E F B,k E F D,k E E O,k E J O,k J T I,k E I M,k A A F,k A O M,k B G E,k F E K,k K B K,k E E R,k E I B,k E O F,k A O L,k F O F,k B J E,k E I S,k E I T,k E K F,k L F K,k L F O,k E R I,k G O F,k L F A,k A G D,k F F O,k F G A,k F G B,k F K A,k D R F,k K A G,k I O S,k B R T,k D D G,k D M I,k J J B,k J J G,k F J R,k L F Q,k D E D,k G I J,k E T M,k G S K,k A I M,k D R J,k D Q G,k I O O,k G S L,k G M Q,k G G E,k E R Q]),
  ([P B D G,P F I L,P I L M,P G Q R,N D F J,P G L M,P J M O,P M R S,P O S T,P D G I,P A G I,P K M Q,P M Q S,N B E F],[k A A A,k A A B,k G M Q,k E E J,k I O T,k E R I,k L F F]), ([N M O S,P G Q R,P M R S,N I L Q,N G I L,N M O Q,P F M O,P O R S,P M Q R,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k L E A,k B S R,k B G F,k D F I,k D L D,k D S R,k E F B,k B T F,k L F R,k E A G,k E E J,k E I M,k A A F,k A O M,k B G E,k B B Q,k F I K,k F Q D,k J D K,k K B K,k E E R,k E I B,k E O F,k B B O,k F O F,k B Q S,k F F M,k B J E,k E I S,k B R A,k E J G,k J E D,k E K F,k F R D,k B E D,k I I L,k A K E,k A K T,k G M R,k D R J,k L F S,k D I D,k I E Q,k I F E,k L F F,k E R D]),
  ([N D F J,P D G I,P M O S,N M O Q,N G L Q,N I M Q,N F J M],[k A A A,k A A B,k A A G,k A A K,k L E A,k I E S,k E A G,k A A F,k E F E,k A K T,k E I B,k J T F,k D R L,k I E T,k F B E,k F O E,k D E D,k G G G]), ([P E K M,N A B D,P D F J,P J M O,P M O S,P K M O],[k A A A,k A A B,k A A G,k A A K,k F J T,k F L J,k E E J,k A L J,k G O L,k A L I,k D A M,k A J R,k I D B]),
  ([N A B D,P D F J,P E K S,P G L M,P D G L,P J M O,P M O S,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L G B,k E E J,k I D E,k I E Q,k A O L,k F F E,k E J O,k F E Q,k F F T,k I D B,k D A M]), ([N Q R S,N M O Q,P O Q T,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L E F,k E E J,k A A F,k E I J,k E O M,k E O R,k A O M,k F Q A,k B R M,k E D R,k E I B,k E L G,k A O L,k B J K,k J S K,k J S M,k L F E,k B R L,k J S I,k E K Q,k E O J,k L E I,k B G F,k D L D,k D S R,k E E T,k B G E,k J S J,k E O L,k L F T,k L E J,k B O R,k F O F,k B O Q,k B J E,k F O O,k E K F,k E J D,k F Q G,k L G A,k L E M,k D I D,k I E A,k A R I,k J B E,k A R G,k L G D,k E O T,k E Q D,k E R A,k I E J,k I E Q,k F D B,k A T E,k G I O,k J E R,k D D D,k E Q S,k G Q G,k I M E]),
  ([P D G L,N E K M,P F M O,P M O S,P G L M,P A B D],[k A A J,k A A M,k I E Q,k I E A,k E Q D,k J B E]), ([N E K S,P G L Q,P F G L,P Q R S,P J O S],[k A A K,k A A M,k L E A,k A A L,k J A S,k J A T,k K B B,k J G M]),
  ([P J M O,P M O S,N M O Q,P D G I,P D F J,P A B D,N I O Q,P F M O,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B M Q,k F M A,k E E J,k A A F,k E R A,k I D E,k A A L,k B M O,k B B G,k E R I,k B R M,k E I B,k A O L,k E D Q,k J L J,k E O T,k B O Q,k I D B,k F L M,k D F T,k E J D,k F T Q,k A T I,k L G F,k D I D,k J G I,k L G G,k E Q D,k I E O,k I G J,k E F E,k A E K,k D G B,k I G M,k J T F,k D I R,k F L T,k G D L,k K E Q,k E O G]), ([P M O S,P A B D,P F M O,P D G I,N M O Q,P D F J,N I O Q,P Q R S],[k A A A,k A A B,k A A J,k L E A,k L G I,k E E J,k B D D,k E K F,k A Q D,k I F Q,k A R G,k E Q F])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P E K M,P A B D,P Q R S,P D F J,P E M O,P M Q S],[k A A A,k A A J,k A A K,k A A M,k A T E,k E Q F,k A A L,k I F M,k F T Q,k E I S,k E J D,k J D O,k I I L,k E Q M]), ([N J K O,P D I O,P A B D,P M R S,P O S T,P Q R S,P D G I,N M O Q,N M O R,N D E K],[k A A A,k A A G,k A A K,k A A M,k K O I,k L E A,k E J D,k E J G,k A A F,k A A L,k K J I,k B Q S,k B R M,k F E G,k F Q D,k E O I,k G L R,k J T G,k D I R]),
  ([N D E K,P O S T,P Q R S,P K M Q,P D F J,P A B D,P M R S,P D G I,N M O Q,N M O R,P D F O,N I O Q,N E K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k K O I,k L E A,k I E O,k E E J,k A A F,k A L J,k E R A,k E R I,k B R M,k E I B,k A L I,k E O I,k I E Q,k A J R,k D I D,k I D B,k D F T,k J G I,k A L F,k L G L,k F L M,k I I L,k K D F,k E Q M,k E F G,k J D K,k J T G]), ([P A B D,P D F J,P Q R S,P M R S,N M O Q,N I O Q,P F M O,N G I L,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O I,k L E A,k E E J,k A A F,k E R A,k I D E,k A A L,k B R M,k A O L,k E O I,k E O T,k I D B,k A E J,k D F T,k D G M,k L G J,k B S R,k E O F,k K E R,k K L K,k E F B,k A R G,k F R S,k E Q F,k L G K,k D G K,k I F M,k I F Q,k E I S,k E K F,k L G M,k E Q B,k E Q D,k I R K,k J A S,k J T D,k J T G,k E I E,k J G K,k J B O,k K B A,k I E I,k E F G]),
  ([N B D G,N M O S,P Q R S,P G L Q,N E K S,P D F J,N A B D,N J K S,N G I L,N I M R,N M O Q,P F M O],[k A A A,k A A G,k A A J,k A A K,k A A M,k K O I,k D B A,k A A F,k A D T,k A A L,k B R M,k E I B,k L F A,k E O I,k I E A,k F F R,k J B F,k E J D,k I J R,k F L F,k I A S]), ([P B D F,P B D G,N J K S,N I M Q,P G L Q,P Q R S,P D G I,P J M O,P D F J,P K M O,P O S T],[k A A A,k A A G,k A A K,k A A M,k E E O,k F F R,k F G A,k A A L,k F F O,k G O F,k E J D,k K A I,k K B B,k F L F,k A I I,k I A Q,k I A T,k I B G,k G S T,k J G M,k J R S,k E F G,k D M F,k D R I,k K B A,k I R T]),
  ([N M O S,P G L Q,N A B D,N J K S,N G I L,N I M R,N M O Q,P D G I,P Q R S,P J M O,P D F J,P K M O,N E K S,P F M O],[k A A A,k A A G,k A A J,k K O I,k L G Q,k E E O,k A A F,k B R M,k E O F,k E O I,k J T G,k L G R,k A D R,k L F A,k G M Q,k F E K,k A O G]), ([P M O S,N M O R,P D G I,P F M O,N E K S,N J K S],[k A A A,k A A M,k J B E,k J T F,k I D R,k E F F]),
  ([N J K S,P D E K,N A B D,N M O Q,P D G I,P Q R S,P J M O,P D F J,P K M O,P F M O,N G I L,P O R S,P M R S],[k A A A,k A A G,k A A J,k K O I,k K A T,k E J O,k J T I,k A A F,k F F E,k L G T,k K E R,k L G S,k E F B,k E I E,k J T D]), ([P J K S,N A B D,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k E E J,k F F T,k I D E,k D A M,k A O L,k I D B,k F E Q]),
  ([P D G I,N M O S,P M R S,P Q R S,P D F J,N G I L,N M O Q,N A B D,P F M O,P O R S],[k A A A,k A A B,k A A G,k A A K,k K O I,k L I B,k E A G,k A A F,k A L J,k E J O,k J T I,k A L T,k B R M,k E I B,k E O F,k K E R,k A L I,k B R E,k E O I,k E F B,k A M J,k F L Q,k J T G,k J T D,k E J I,k E I E,k K B R,k F L L,k B J E,k E I S,k E K F,k L I A,k A J K,k L F A,k G O L,k L G R,k F K B,k D B A,k I E Q]), ([N D G I,P D F J,P Q R S,N A B D],[k A A A,k A A G,k A A K,k A A M,k L I B,k A K J,k A A L,k J T K,k D A O,k K B B,k D T G,k F F R,k J G L,k E J D,k I A Q,k F L F]),
  ([P D F J,P Q R S,N M O Q,P F M O,P O R S,P M R S,N G I L,N I O Q,P O Q T],[k A A A,k A A J,k A A K,k A A M,k L G O,k L I B,k L I E,k E J O,k L I D,k J T F,k E A R,k E F E,k I D R,k F R O,k F R Q,k J B E,k B Q T,k F F E,k F L O,k K J I,k E J D]), ([P D G I,P M O S,N M O Q,N D F J,P G I M,N D E M],[k A A A,k A A B,k L E A,k I E S,k E E J,k F Q G,k I F Q,k E K F]),
  ([P J K O,P M O S,P F M O,P K S T,P G I M,P D I M,N D I L,P B D G],[k A A K,k L E A,k F B B,k F I I,k F O Q,k K G M,k B Q T,k F R Q]), ([P M O S,N J K S,P M R S,P D G J,N M O Q,P Q R S,N I O Q,N D F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O I,k L E A,k L E I,k E J O,k J T F,k A I Q,k A A L,k B R E,k E A R,k E F E,k D Q M,k K B B,k F O T,k D R A,k D S B,k E J I,k A Q A,k A R G,k F F G,k L I G,k D G M,k D T E,k K G T,k L I I,k E J D,k B O J,k F E G,k F L F,k F T Q,k B O S,k G M D,k I B D,k A T E,k I R E,k K G O,k K G M,k D B J,k D B D,k J B E,k G Q S,k E S S])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P K O Q,P B D I,P G L R,P Q R S,N J K S,P E F M,P G I Q,N M O Q,P G I O,P K M O,P F J O,P G I M],[k A A A,k A A G,k A A K,k A A M,k K O I,k L E A,k E J O,k A A F,k A A L,k A Q D,k F O F,k B R M,k F E G,k F L F,k F T Q,k G F G,k A Q B,k B J E,k E O I,k I B D,k A T I,k I R E,k J F Q,k E K F,k D B J,k E A R,k I R K,k G M A,k G Q S,k J G J,k G Q Q,k E S S,k J B O]), ([P B D I,P E F M,P G I Q,N D F J,P M R S,P Q R S,P G I M,P D G J,P A D G,N J K S,P B D G,P G L R,P O S T,N M O Q,P G I O,P K M O],[k A A A,k A A G,k A A K,k A A M,k K O I,k L E A,k E J O,k J G S,k A A F,k A A L,k A O M,k F O F,k A R I,k B R M,k K B B,k B J E,k E I S,k E I T,k F R S,k E O I,k D S B,k E K F,k F R F,k J I K,k L I K,k F A Q,k E J D,k B M D,k F A L,k K D F,k J S A,k E A S,k E G R,k E B A,k G R D,k I B O,k K G Q,k K M J,k K M K,k J D O]),
  ([P A E F,P F J O,P Q R S],[k A A A,k A A K,k A A M,k L E A,k A A L,k F B B,k G M D,k E J D,k F E G]), ([P K O Q,N J K S,P M R S,P Q R S,P D G J,N D F J,P O S T,N M O Q,P K M O,N I O Q],[k A A A,k A A G,k A A K,k A A M,k K O I,k L E A,k L E I,k J T K,k A A F,k A A L,k F O F,k B R M,k E E R,k E I B,k F E G,k F L F,k F T Q,k K B B,k B J E,k E O I,k A T I,k D S B,k E K F,k J T G,k G M D,k I B D,k I R K,k D R T,k I E T,k I F A,k K B A,k E A S,k E F G,k I E S,k I O R,k D G M,k D S S,k D T E,k D T G,k G G A,k K G M,k J T E,k D B D,k E A D,k L I K]),
  ([N J K S,N D F J,P M R S,P Q R S,P D G J,N M O Q,N I O Q,P F M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k K O I,k L E A,k L E I,k L I J,k E J O,k J T K,k A A F,k A I Q,k A A L,k B R E,k B R M,k E E R,k E I B,k E O F,k K E R,k D Q M,k K B B,k F O T,k E O I,k E F B,k D S B,k E J I,k J T G,k J T D,k L I M,k K B R,k B S F,k F O F,k L I O,k B S E,k B J E,k E I S,k E I T,k E J D,k B M D,k F I I,k K D F,k E A S,k E F G,k E K I,k F Q I,k I E S,k I E T,k I F A,k D D R,k D G M,k D S S,k D T E,k D T G,k E A E,k K G M,k K G O,k J T E,k D B D,k B I R,k L I L]), ([N J K M,P A D G,P D G J,P J K O,P Q R S,P E O S,P D I M,N D G I,N D I L,P M R S,P B D G,N A E F,P G I M,P M Q S],[k A A A,k A A G,k A A K,k L E A,k B L K,k E I S,k E I T,k E J A,k G A R,k A A F,k A O M,k F O O,k F A Q,k A O L,k F R E,k B O Q,k K D F,k K G O,k E O F,k B L E,k E G R,k D B D,k D T G,k G R D,k K M K,k K G Q]),
  ([N D G I,P D I M,N M O Q,N A E F,N B E F,P Q R S,P D G J,P J K O,P E O S,P E M O,P M R S,P G I M,N F O Q],[k A A A,k A A B,k A A G,k A A K,k K O I,k L E A,k L E I,k B J A,k J I K,k D D R,k D G M,k K G T,k B I T,k E M F,k F A L,k D S M,k L I R,k J I I,k B B J,k F O F,k E L E,k E K R,k F O S,k F M Q,k E G F,k D B J,k K B R,k E S T,k F Q G,k G R L,k E G M]), ([P B D G,P F J M,P Q R S,N K O S,P F M O,N M O Q,P D G I,P G I M],[k A A A,k A A B,k A A K,k A A M,k K O I,k L E A,k F G L,k G R K,k G S T,k E J F,k E A G,k E E J,k I D R,k A A L,k A O M,k E M F,k I R Q,k A L T,k F G J,k G O F,k A O R,k A O L,k F Q I,k A G J,k F G O,k E K F,k E K I,k F K I,k F J Q,k F L E,k I S R,k E F R,k E G F,k F J I,k K B R]),
  ([N J K M,N J M Q,P Q R S,N K O S],[k A A A,k B J E,k E I S,k E K I,k K D F]), ([N I J M,P D G K,N D F J,P F M O,P Q R S,P D G I,P E O S,N K M O,P E F M,P F J M,N M O Q],[k A A A,k A A B,k A A J,k A A K,k K O I,k L E A,k A R I,k B O L,k E K F,k E K R,k E M R,k B J A,k E E J,k A R G,k E M T,k F Q G,k B I T,k F Q I,k E M S,k K B R,k E K I,k F F M,k E J I,k F R R,k A K G,k F O S,k I S R,k I F R,k E I A,k F D L,k D F G,k I J Q,k G G T,k G L I]),
  ([P D E M,P E M O,P E O S],[k A A G,k A A J,k A K G,k A A F,k F F G,k F F M,k E O F]), ([P I J M,P J K O,N A E F,N B E F,P Q R S,P D G J,N M O Q,P E O S,P E M O,P M R S,N F O Q],[k A A A,k A A B,k L J D,k E A G,k E E J,k A O A,k B F R,k I F Q,k L I S]),
  ([P G I M,N M Q R,N M O Q,N A E F,N B E F,P Q R S,P D G J,P J K O,P E O S,P E M O,P M R S,N D G I,N F O Q],[k A A G,k L I S,k J I K,k E A S]), ([N D G I,P J K O,P D G J,N B E F,P M R S,N M O Q,N A E F,P Q R S,P E O S,P E M O,N F O Q,N K O S,N M O S,N I O Q],[k A A A,k A A B,k A A G,k A A K,k K O I,k L E A,k A M A,k L E I,k B J A,k A A F,k B B M,k D D R,k D G M,k B I T,k B R M,k E O F,k F A L,k D S M,k E O I,k F Q O,k J I I,k E L E,k F O S,k E G F,k K B R,k F O F,k E F R,k K D F,k L J F,k A M F,k D T B,k E A F,k J T M,k J S B,k F M O,k I A A,k D B J,k E T F]),
  ([N G I M,P D G I,P M R S,P Q R S,N D F J,N M O Q,N G I L,P F M O,P F K O,P E J O,N I J M,P E O S,P E F M,N M O S,N J O S,N K O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k K O I,k L E A,k E K F,k E J F,k B J A,k E A G,k E E J,k A A F,k A S Q,k B F O,k A L T,k B R M,k E O F,k B G S,k E O I,k F F M,k I I O,k I I Q,k J T M,k D L F,k E F G,k G M R,k K B D,k D R T,k L J A,k F O F,k K B R,k L J B,k E G F,k D I B,k I S R,k E R I,k K K D]), ([N M O S,P E F M,P F M O,P Q R S,N D F J,N M O Q,P M R S,P D G J,N I O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k K O I,k L E A,k A R I,k L E I,k L I Q,k B J A,k A A F,k A I Q,k A A L,k A R G,k B B Q,k F B E,k F I K,k F Q D,k J D K,k B F O,k B R M,k E O F,k D Q M,k F R S,k B B O,k B G S,k E O I,k B Q S,k B R A,k E J G,k B E D,k A S L,k B B M,k L J E,k L J G,k F Q O,k L J I,k I E S,k F Q I,k L I T,k L J A,k D I B,k F O F,k L J B])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P D G I,N M O R,N M O Q,P Q R S,N A E F,P E K S,N B E F,P M O S,N J K R,N K S T,P F M O,N D F J,N D E M],[k A A A,k A A G,k A A J,k A A K,k A A M,k L E A,k L I G,k E A K,k E E M,k E J O,k A A F,k A A L,k E F E,k A K T,k B F Q,k B B Q,k B R M,k E I B,k E G M,k B B O,k F Q G,k B B G,k I E T,k B D T,k B O Q,k F O O,k E J D,k F T Q,k K E Q,k E O G,k J S M,k D R L,k F O E,k G M Q,k D B A,k E Q D,k G G F,k I G M,k D I R]), ([N G I M,P M O S,N L M Q,N K S T,N J K R,P M R S,N D G I],[k A A A,k A A K,k A A M,k L E A,k D T A,k D T B,k D T D,k B J K,k A A L,k J S M,k B J J,k E O G,k B K G,k K E Q,k J T S,k E J D,k B O Q,k F O O]),
  ([P E F M,P Q R S,N D F J,N M O Q,P D G J,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O I,k L E A,k A K L,k L F E,k E E M,k B J A,k A A F,k A I Q,k A A L,k E O O,k A O M,k A I J,k A R I,k B I T,k B R M,k D Q M,k J S O,k B T S,k A R G,k F R S,k E O I,k F R O,k B T G,k L E I,k L I Q,k L J J,k D O Q,k F B E,k F I K,k F Q D,k J A S,k J D K,k F F G,k L J K,k D D R,k D G M,k D S M,k D T E,k K G T,k L J L,k F A O,k J I I,k F S D,k F S E,k E L E,k E A R,k F O S,k L I S,k E G F,k E G B,k E G D,k F R K,k B O J,k F T Q,k K E Q,k B O O,k B D R,k I R E,k E M E,k K G O,k J F B,k D B J,k D B D,k E K F,k E S O,k F Q G,k G Q Q,k D R T,k F T G]), ([P G I M,P B D G,P J M Q,N M O Q,N B E F,N E F M,P Q R S,N A E F],[k A A G,k A A M,k K O I,k L E A,k I O B,k A A F,k A O S,k A B Q,k B R M,k E L G,k E O I,k I E E,k J F A,k G A Q,k K G M,k D E Q,k E A R,k E A S,k F S D,k J F M,k K B D,k E O F,k F Q O]),
  ([N D G I,N B E F,P D G J,N M O Q,N A E F,P Q R S,P E O S,N K S T,N J K R,P J M Q,N E F M],[k A A A,k A A G,k A A M,k K O I,k L E A,k A B T,k E J O,k A A F,k A A L,k A O S,k D F A,k B R M,k E L G,k J S O,k E O I,k J F A,k B T G,k D D R,k D G M,k F A O,k A F A,k L J O,k D T B,k L J L,k J S M,k E O F,k E O G,k B Q S,k K G G,k B R A,k E G E,k L J G]), ([N M O Q,P D G J,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O I,k L E A,k L E F,k L G E,k E E J,k A A F,k A A L,k D A G,k A O M,k F Q A,k B R M,k E I B,k B T S,k A O L,k J S O,k L F E,k E O I,k B T G,k L E I,k L I F,k A I Q,k L I Q,k L J M,k B B Q,k F B E,k F I K,k F Q D,k J A S,k J D K,k A J D,k A O O,k A O S,k I E A,k I O D,k B B O,k D B M,k D Q S,k D G E,k E I S,k E S O,k L J Q,k G O F,k I D R,k D B A,k E F E,k E Q M,k E R E,k J S L,k I I O,k L J K,k E O F,k B Q S,k B R A,k D S D,k K D F,k B B K,k E F G,k F Q O,k J T M]),
  ([P Q R S,P M O Q],[k A A A,k A A K,k A A M,k L E A,k A A L,k F T S,k G F S,k I R Q,k E I R,k E J D,k F O J,k K D D]), ([N K S T,N E M O,P D G I,P D G L,N I J M,P O Q T,P K O Q,P K O T,P M O Q],[k A A A,k A A B,k A A J,k A A K,k L E A,k B Q S,k K E O,k E J O,k B J A,k E I L,k E I R,k J B S,k K E M,k B B J,k F O J,k E J T,k K D O,k I R R,k F F J,k F Q K,k I F M,k I G R,k I D L,k E I D,k E E T,k J T L]),
  ([P I L O,P A D E,P J O S,P G Q R,P M S T,N E M O,P F G L,P D G L,N D E J,N O S T,N J M S,N I J M,N J K R],[k A A A,k A A M,k A A O,k L E A,k J T L,k J S J,k E I D,k E O L,k I G I,k I G R,k I R M,k F A F,k D M I,k J B T,k J D I,k J J I]), ([P J K M,N O S T,P D G I,P J O S,P G Q R,N E M O,P D G L,N I J M,N G L Q,P A G I,P O Q T,P K O Q,N J K S,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k L E A,k D A D,k B L R,k B L S,k E E O,k B J A,k E I L,k K E D,k A O M,k E K K,k K B T,k B M G,k A O L,k E J T,k F E L,k I R R,k G G R,k I D B,k D R F,k L K A,k E E T,k E L S,k I D J,k I D L,k J D G,k I F M,k F A F]),
  ([P G I L,P D G Q,P G Q R,N L M R,N B K M,N E K S,N A B D,N E K L,P D G I,N D J L,N G I M,N I M R],[k A A G,k A A M,k A A O,k J R D,k I D Q,k I O A,k I D G,k E M D,k D A M,k D M I,k J B D,k J J K,k I K S,k G S S]), ([P L O Q,N A B D,P G Q R,N L M R,N B K M,N D J L,N G O Q,P I L M,P D G Q,N E K S,N J K S,P O Q T,N F K R,N J K R],[k A A A,k A A G,k A A M,k A A O,k I L K,k A A L,k K F B,k J K J,k K A M,k J B L,k J T E,k D O G,k I L D,k J B D,k G T D,k I K S,k G G B,k D F D,k I I K,k I Q E,k D A M,k D M I,k G S S,k J J K]),
  ([P D E M,N B K M,N J M O,N G L Q,P E G L,N O S T,P G Q R,N L M R,N G O Q,P O Q T,N E K L,P D G I,N G I M,N I M R,P K R S,N B D G,P A G I,P K S T,N A K M,N D K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k L E A,k B G K,k A K B,k B J A,k E E J,k A A F,k G K I,k A O M,k F Q A,k F Q D,k F F E,k E J S,k B F S,k D B B,k G G I,k J B B,k E G S,k G T E,k J B A,k L K D,k I K Q,k E E R,k L K E,k E E T,k J T B,k E I D,k I Q I,k G S M,k I D B,k D A M,k D R F,k G S R,k J F I]), ([N A B D,N D F G,N E K M,P I L M,P G Q R,N L M R,N B K M,P L O Q,N G O Q,P O Q T,P K R S,P K S T,N B D G,P A G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k L E A,k D A M,k D B B,k B J A,k E E J,k E I L,k A A L,k E O J,k K F B,k A O M,k F Q A,k F Q D,k E J S,k G G I,k K B L,k J T E,k G T E,k F R F,k I L D,k I E R,k I F F,k F F E,k F G D,k L K E]),
  ([N D F G,P I L M,N E K M,P G Q R,N L M R,P K S T,N B K M,P L O Q,N G O Q,P O Q T,P K R S,N B D G,P A G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k L E A,k L K G,k B J A,k A A L,k K F B,k A O M,k F Q A,k E J S,k A O L,k K A M,k I Q B,k E O T,k B B T,k D R Q,k D Q O,k B B S,k E R A,k D G A,k D G I,k J J E,k J J K,k J B L,k I E M,k E Q D]), ([N G I L,N B K M,N L M R,P G Q R,N G O Q,P O Q T,N B D G,P K S T,N D E M,P D G I,N E K M,P K R S,P A G I,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k L E A,k E E S,k E E T,k B J A,k E E J,k B A Q,k A O M,k F Q A,k F Q D,k K F B,k L K I,k E J S,k A O L,k J T E,k A K I,k I D B,k I F L,k A E D,k A J T,k E O T,k B B B,k G T E,k F F E,k D B B,k B B A,k L K E])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N O S T,P K S T,N B D G,N G I M,N E M O,P O Q T,P M O Q,P K O Q,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k D G O,k E D D,k D A D,k L J S,k E K M,k B J A,k E E J,k E I L,k A A F,k A D S,k A A L,k K E D,k K F F,k A O M,k F Q D,k E I J,k E O M,k B F R,k E J Q,k A O L,k J T F,k J T I,k K A S,k K A R,k D F J,k B G K,k J R E,k J R F,k D I D,k D K E,k L K B,k E I R,k A T F,k F E E,k F L B,k F M K,k F T K,k A T B,k I Q B,k L K F,k D D L,k I G R,k E I D,k J T B,k L K J,k B G G,k I D K,k I D L,k I O A,k E I F,k F A D,k I G O,k D M I,k B D D,k J J E,k J J K,k D O J,k J B L,k A R B,k I D J,k A K F,k E O T,k A K A,k D B B,k L K D]), ([N E J M,P I L M,P D G Q,N J K S,P G Q R,N B K M,N G O R,N I L Q,N J M O,P E G L,P I L O],[k A A A,k A A J,k A A O,k I Q I,k I Q J,k B I O,k D K I,k E I F,k A E A,k J T E,k G T D,k I L D]),
  ([N B K M,P D G Q,P G Q R,N A B D,P M R S,N E K S,N J K S,N G O R,N I L Q,N J M O,P E G L,N G O Q,P O Q T,N F K R,N J K R,P D G I,N G I M,P B D J],[k A A A,k A A B,k A A G,k A A J,k A A O,k L E A,k B J K,k E E M,k J T I,k B J A,k E I Q,k A A F,k E K Q,k A T D,k E J Q,k J B A,k G T E,k K A R,k I K Q,k L K D,k E E R,k L K E,k E E T,k L K L,k G S M,k J B Q,k I D B,k D A M,k G S R,k J J G,k A K R,k A K S]), ([N A B D,N E K S,P M O Q,N J K S,N G O R,P O Q T,N F K R,N J K R,N G I M,N B D G],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J S,k A B B,k D A S,k D B B,k B J K,k E E M,k A D S,k D O E,k A A L,k K F F,k E I J,k E O M,k E K Q,k A B E,k A O L,k B I S,k J T A,k K A O,k J T I,k J S K,k J B A,k D F J,k J R E,k I K Q,k G G I,k D E T,k L K M,k F L B,k E I R,k F E L,k F F Q,k I D B,k D A M]),
  ([P J K M,P A B D,N E M O,N I L Q,N A E F,N E K O,P D G I,N E K L,P O S T,P E J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k L E A,k A S J,k D L S,k E I L,k B A Q,k A A L,k F O I,k E Q A,k K B L,k I D K,k E E T,k I G L,k D I M,k A F D,k G G F,k E R K,k I R F,k A L I,k D R J,k A L A]), ([N F I L,N D F G,N B E J,N I L R,P G Q R,N I L Q],[k A A A,k A A B,k D R K,k J I T,k E D G,k D G A,k G O E]),
  ([N G I L,P A B D,N I L Q,N A E F,N E M O,N D E M,N E K M,P F I L,N L M R,P G Q R,N G O Q,P O Q T,N B D G,P K S T,N B K M,P D G I,P K R S,P A G I],[k E E S,k L K J,k I O T,k I G S,k G G F,k D I M]), ([N E K S,N E M O,N A E F,P O Q T,N B D G,P K S T,P K R S,P M O Q,P O S T,N G I M,P K O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k L E A,k L J S,k D G O,k A T M,k B J A,k E B T,k E E J,k E I L,k A A F,k A A L,k D A I,k K F F,k K F E,k A O M,k F Q A,k F Q D,k E I J,k E O M,k A T B,k E J Q,k D A J,k A O L,k J B B,k K A O,k J T G,k J T I,k J S K,k K A R,k J T J,k D F K,k D L F,k B G K,k J R E,k J R F,k B G M,k D I D,k L K O,k A A R,k E O S,k E O T,k D Q G,k D Q R,k I D B,k L K Q,k E I R,k A T I,k F E E,k F L B,k I Q B,k G K I,k G K M,k I G R,k B I O,k E I F,k J B K,k L K R,k L K S,k G O S,k I O A,k J B L,k D E M,k J J E]),
  ([P G I L,P A B D,P B G I,P M R S,N E M O,P L Q R,P D G I,N D E K],[k A A A,k A A B,k A A J,k A A M,k I D K,k B J A,k E I L,k E I M,k I D O,k A A L,k F D E,k J A D,k F T J,k G J F,k E Q G,k E J T,k G O Q,k I I A]), ([P I L O,N D E M,N A E F,N I L Q,N E M O,P F I L,P A B D],[k I G S,k I R O,k D I M,k G G F]),
  ([N D E M,P A B D,N E M O,N A E F,N G I L,P F I L,N G O Q,P O Q T,N B D G,P K S T,P D G I,P K R S,P A G I,P M O Q,P O S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E A,k L J S,k E I L,k A A F,k A A L,k K F F,k F Q A,k E I J,k E O M,k E E R,k J S K,k G D I,k I F L,k L L B,k A K I,k E E T,k K B L,k B L Q,k E I R,k F L B,k F T K,k L K I]), ([P A B D,P F I L,N A E F,P D G I,P O S T,P M O Q,P K O Q,N D E K,N E M O,N G O Q,P O Q T,N B D G,P K S T,P A G I,P B G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K O I,k L E A,k L J S,k E I M,k A A L,k B R I,k K E D,k K F F,k D A G,k A O M,k F Q D,k E O M,k F Q B,k A O L,k K A S,k L L A,k J S K,k A J T,k L L D,k D Q R,k A K B,k E Q G,k F M K,k J A D,k J A E,k E I R,k L K Q]),
  ([N E K M,P I L M,P G Q R,P D G Q,N G M R,N D E K,N J K S,P D G L],[k A A A,k A A O,k I E R,k I E Q,k I L D,k B I M,k J T E,k E I F]), ([N G I L,P F I L,P M S T,N E M O,N B E F,P J R S,P D G Q,P B D J,P D J K,P B D F,P M R S,P M O Q,N G M R,N D E K,N J K S,P D G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E A,k L J S,k B M F,k E I L,k A A F,k A A L,k E I J,k E E R,k L L F,k F T K,k E I R,k B L Q,k F F Q,k G R S,k K B L,k I K Q,k E E T,k J D A,k I R O,k E T B,k D B K]),
  ([P F I L,N E M O,P D G I,N D E K,N B E F,P M O Q,N G M R,P D G L,N B D G,P A G I,N A E F,P O S T,P K O Q,N G O Q,P O Q T,P K S T,P B G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J S,k B I J,k B S Q,k L L E,k E E J,k E I L,k E I M,k G E A,k A A L,k B R I,k D A I,k E I I,k A O M,k F Q D,k E I J,k E O M,k B T D,k D A T,k D B B,k G G I,k B I I,k E J E,k F Q B,k D A J,k A O L,k I K O,k B J K,k I L G,k A J T,k A T L,k E K Q,k I D B,k F F L,k D A M,k L B R,k L L G,k I D K,k F J S,k F T J,k G O L,k E G G,k I D L,k I R R]), ([N A B D,P D F J,P M O Q,P I L M,N G M R,N D E K,N J K S,P D G L,N B D G],[k A A A,k A A G,k A A K,k A A M,k A A O,k L J S,k D B B,k E E O,k A L J,k A A L,k E I J,k A L I,k L L F,k A J R,k F T K,k I D B,k E I R,k D A M,k F F Q])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N E M O,N B E F,P O Q T,P M O Q,N B D G,P K O Q,N A E F,N G I M,P K O S,N I J O,P K O T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J S,k D G O,k B Q K,k E A G,k E D G,k E E J,k A A F,k A A L,k K E D,k K F F,k A O M,k E I J,k E O M,k E O R,k F O T,k B F R,k F Q A,k A O L,k J S G,k J S K,k J S M,k J S O,k D F J,k D L E,k B G I,k B G E,k B G L,k D I D,k L J T,k F Q D,k L K K,k J T I,k D A I,k L K T,k B G K,k D A J,k F F E,k B G J,k J T J,k A J T,k L L I,k G G R,k I D B,k D K S,k D R J,k E D L,k A K T,k L L J,k A A Q,k E Q T,k E S S,k D G A,k J J D,k G T R,k G T S,k J A E,k E T A]), ([N E K M,P D I L,N D E K,P D G I],[k A A A,k A A B,k A A G,k I E R,k E I K,k A A F,k A T A,k E E R,k I D K]),
  ([P A B D,N D E M,N F K O,P B G I,P D G I,P M R S,P M O Q,N D E K,N I L Q,N A E J],[k A A A,k A A B,k A A K,k A A M,k L E A,k E A G,k E E J,k E I L,k A A L,k G I M,k B D J,k D I M,k L L L,k F T K,k E I R,k B B J,k F O I,k I F M,k B B I,k K B L,k G M R,k E R B,k I D M,k I I E,k E E T]), ([P E M O,N B D G,P M R S,P M O Q,P A G I,N F K O,P B G I,P D G I,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J S,k E E J,k F F F,k D O B,k A A L,k F Q A,k E I J,k E O M,k A O L,k F D J,k F K F,k I T S,k K A O,k J S K,k F F B,k A S R,k A J T,k A S T,k I D B,k A D E,k A G E,k L L M,k G G L,k D A M,k D B B,k G G I,k E S Q,k I L G,k G O L,k G R S,k D R S,k E I R,k F Q J,k F T K,k I L M,k G Q T]),
  ([N D E K,N E K M,P M O Q,N B D G,P K O Q,N G I M,P K O S,N I J O,P K O T,P O Q T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E A,k A K D,k D D K,k D R B,k L J S,k D G O,k B Q K,k B J A,k E E J,k E I K,k A A F,k A A L,k K E D,k K F F,k A O M,k F E F,k F L D,k K E O,k E I J,k E O M,k L L L,k F O T,k A T A,k E J Q,k F Q A,k A O L,k F R J,k F Q D,k E A M,k J S G,k I D K,k J S K,k K A O,k A J T,k J T I,k K A R,k D F J,k D L E,k D Q R,k I D B,k B G K,k J R E,k J R F,k L L O,k B G J,k D I D,k L K J,k I E Q,k L L F,k B I M,k D B B,k E I F,k A A Q,k J T E,k E R Q,k G K M,k L L K,k L K R,k G K R,k J F J]), ([N E K M,N B D G,P O Q T,P M O Q,N G I M,P K O S,P K O Q,N I J O,P K O T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J S,k L L Q,k E E J,k A D S,k A A L,k K E D,k K F F,k A O M,k I Q A,k E I J,k E M K,k D K B,k F F B,k F Q A,k A O L,k E I R,k I T O,k I T S,k J S O,k K A O,k F E E,k K E O,k B G L,k F F E,k F Q D,k L K K,k D K F,k J B B,k D A I,k L K T,k D A J,k A B S,k F A T,k G K R,k J B I,k D M I,k L K O,k J J G,k E O T,k F D D,k D Q R]),
  ([N B D G,N G I M,P M O Q,P K O Q,P O Q T,P K O S,N I J O,P K O T],[k A A A,k A A K,k A A M,k A A O,k L E A,k D G O,k B Q K,k L L R,k A A L,k K E D,k K F F,k A O M,k F O T,k F T L,k F R J,k J S G,k E I R,k D F J,k D L E,k F B A,k F I G,k L L O,k L L K]), ([P E K M,P B D G,N I L Q,P D G I,N E K O,P M R S,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L E A,k A T I,k E A G,k E E J,k E I L,k A A L,k A O M,k E I R,k G O F,k A T B,k A O L,k F I G,k F O I,k E S K,k F E L,k G M Q,k K B L,k D B J,k I D B,k I O A,k A E J,k E E T,k F F Q,k I R F,k A K T,k D R J]),
  ([N D E J,P D F I,N I M R,P G Q R,N B K M,P I L M,P B E J,N A K M,P B D G,N I L Q,N J M O],[k A A A,k A A B,k A A G,k D Q R,k E A G,k E E J,k G K M,k A J M,k I D B,k D Q G,k A E J,k G T J,k G S Q,k G G D,k J J B,k D D O]), ([N D F G,P D F I,N I M R,N B K M,P G Q R,N J M O,N E J M,P B D G,N G O Q],[k A A M,k A E J,k D R G,k G S Q,k I Q F,k J J B,k D M I]),
  ([P D F I,N E K R,P O Q T,N J K S,N D I L,P F Q R,N A B D,N D E G,N I M R,N B K M,P G Q R,N J M O,P B D G,N G O Q,P E G L,P I L M,P B E J,N A K M,N I L Q],[k A A A,k A A G,k A A J,k A A O,k L M A,k E E O,k A K J,k G S M,k F G K,k I Q I,k L M B,k E K Q,k A I K,k F F O,k F E T,k D A R,k I L B,k J T E,k E I F,k K F B,k I T M,k E D E]), ([P D E K,N B K M,N J M O,P D G I,P B D G,N E K M,N I L Q,N I M O,P O Q T,P F Q R,N D E G,N I M R,P G Q R,N G O Q,P E G L,N A K M,P J R S,P K S T,P K R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L E A,k A E Q,k E E J,k E I K,k A A F,k F F D,k F F E,k A A L,k F Q D,k E R I,k G O F,k A I F,k J B A,k G Q E,k E E R,k G T D,k L M D,k A L B,k D R J,k D S E,k I O T,k G M Q,k G T G,k G T I,k J F J,k D O G,k E A O,k J J T]),
  ([N G I M,P K O Q,P M O Q,P O Q T,P K O S,N I J O,P K O T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J S,k B Q K,k L L S,k B J A,k E E J,k E I K,k A A F,k A A L,k K E D,k K F F,k A O M,k E E I,k E I J,k E O M,k E O R,k F O T,k E J Q,k F Q A,k A O L,k J S G,k B J K,k E J M,k J S K,k J S M,k J S O,k K A O,k D L E,k D T A,k E B R,k E K Q,k B G I,k A E O,k G O F,k F E K,k B G E,k B G L,k A G D,k D Q D,k F K E,k L L T,k I Q A,k E I R,k F E E,k F L B,k K E O,k A I F,k G T K,k F J O,k G Q E,k J T I,k E E R,k L M E,k G T D,k A J T,k D Q O,k D Q R,k L M A,k K A M,k G K M,k D R J,k E A O,k I O T,k J F J,k D B K,k G T G]), ([P B E J,N B E F,P E J M,P M O Q,P G I L,N B K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A F I,k A G E,k E I K,k A A L,k G T M,k A G G,k E I R,k G T L,k F E E,k I O A,k G K M,k D B J]),
  ([N J K M,N A E F,P A B E,N B E J,N D F J,N D I Q,P G I L,P M R S,P G I M,P K R T,P D G J,P B D G,P M O Q,P M O S],[k A A A,k A A B,k A A G,k A A M,k A A O,k L E A,k D K L,k L J S,k E I R,k E I T,k B J A,k E I K,k A A F,k A A L,k B R J,k E O M,k K G O,k E J Q,k F T K,k G F A,k D B F,k A T A,k I Q B,k J F D,k D R R,k E A M,k G O R,k G O T,k I T R,k E S Q]), ([N A K M,N I L O,P D G J,P B D G,N B K M,P M R S,N B E J,N D F J,P G I L,P G I M,P K R T,P M O Q,P M O S,P F J M],[k A A A,k A A B,k A A K,k A A M,k A A O,k L E A,k G T A,k G S T,k L J S,k D K K,k E I L,k E I M,k A A L,k A O M,k F Q B,k F Q J,k G K R,k E M K,k E O M,k J R K,k F Q S,k A M I,k D D T,k A M G,k G G J,k L M I,k A I B,k B B I,k B L Q,k G K S,k A G L,k K B L,k G I L,k A G Q,k E A O,k D B F,k G Q B])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N B K M,P E J M,P B D G,P M R S,P M O Q,P G I M,P K R T,P M O S,P D G J,P B D F,N J M O,N I L Q,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k L E A,k L J S,k G S T,k G T A,k E I L,k E I M,k G S M,k A A L,k E M B,k A O M,k F Q B,k E L T,k E M K,k D S R,k D T E,k D Q M,k F Q T,k J Q R,k J F G,k F Q J,k G S R,k G T G,k J R K,k L M G,k A M I,k L M J,k A M G,k F E E,k E I R,k J F K,k B L Q,k F B A,k A G O,k K B L,k A G Q,k E A O,k G Q B,k D B F,k G G A,k G I L,k I O A,k A D D,k F D E]), ([P A B D,P G I L,P L Q R,P D G J,P B D G,N A E F],[k A A A,k A A B,k A A G,k G I L,k G G A,k E I M,k B A F,k I O A,k I M T,k F D E,k A D D]),
  ([P E M O,P A D G,P D G J,P B F K,P J K M,P M O Q],[k A A K,k A A M,k B B J,k A A L,k B B I,k F D J,k F K F,k G J S,k G S B,k G G O]), ([N B E J,P J K M,P M R S,N D F J,P D G J,P M O Q,P B D G,N G I Q,N F M O,N I L Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k K O I,k L E A,k L J S,k F G M,k E E J,k E I L,k E I M,k G D R,k A A L,k E M B,k A O M,k F B A,k E L T,k B G T,k G O F,k K B L,k F Q T,k A M I,k D D T,k D S R,k E G G,k A M G,k G G J,k J G B,k L M L,k E A O,k D B F,k G O R,k G Q B,k L M M,k I R R,k D R R,k G Q A,k J A B,k G S B,k E T A]),
  ([P E J M,P B D G,P M R S,P M O Q,P K O Q,P D G J,N J K R,P B D F,P G I M,P M O S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E A,k L J S,k E J M,k E I M,k A A L,k A O M,k A O O,k E M K,k E O M,k F T D,k J S O,k A O L,k F R L,k J S K,k L M K,k F L B,k E I R,k A S J,k F F Q,k F G M,k F I G,k J R I,k L M O,k A G D,k E S K,k F J S,k F K E,k D B J,k L L T,k I O A,k D S R]), ([P B D G,N D F G,P M O Q,P M R S,P K O Q,P D G J,N J K R,P M O S,P G I M],[k A A A,k A A G,k A A K,k A A M,k L E A,k A E J,k A A L,k L M Q,k J S O,k K A O,k I O Q,k D Q R,k E I R,k A I Q,k F L B,k G S R,k G S T,k J F G,k D T E]),
  ([N D G I,P B E J,N A K M,P D F J,N J M O,N B D G,N I O Q],[k A A G,k A A J,k D A S,k D G Q,k A E B,k J F G,k G K K,k A L M,k A L L]), ([P E J M,P B E J,N E F G,P G Q R,N A K M,N B K M,P M R S],[k A A M,k L E A,k G K M,k F J R,k D M I,k D B J,k J J G,k G T G]),
  ([N E F L,N I L O,N F J R,P D G I],[k A A M,k D O G,k I D G,k A A L,k E E T,k J J T]), ([P B E J,P D F J,N J M O,P G Q R,N B K M,N B D G,N D F I,P E I L,N A K M,P M R S,P J R S,P K S T,P G I M,N E K M,P O Q T,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L M S,k B J A,k A K K,k I O R,k A A F,k F L T,k I D E,k I E O,k D M I,k L M T,k E J Q,k A O L,k F F E,k D Q R,k I Q J,k K A R,k J B A,k E O T,k J J K,k L O A,k D A M,k D B B,k I Q G,k G S S,k D S F,k I K S,k K F B,k J B D]),
  ([P D G I,P D F J,P O Q T,P K S T,N B K M,N E K M,P K R S,N A K M,N D F I,N B D G,P M O Q,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k A K I,k L J S,k I E O,k B J A,k I O R,k A A F,k F L R,k F L T,k A I M,k I D E,k A A L,k K F F,k E I J,k E O M,k A E E,k F F B,k F F E,k D M G,k D M I,k E J Q,k B J K,k J S O,k K A O,k J S K,k I T S,k J B B,k I Q B,k K A R,k E K Q,k D Q G,k J K E,k J J E,k L O B,k D K M,k J B Q,k J J G,k A L M,k G K Q,k G S R,k A L L,k A B K,k D A M,k D E F,k E R M,k E R O,k G K I,k G K K,k I G Q,k I G S,k D F L,k D L I,k L K J,k G O Q,k I M B,k I M R,k E M D]), ([P D F J,P K S T,N E K M,N B D G,P O Q T,N B K M,P K R S,N A K M,N D F I,P M O Q,P G I M],[k A A G,k A A J,k A A K,k A A M,k A A O,k B R G,k L J S,k L O D,k A L J,k I D E,k E M K,k D A S,k D G R,k J K D,k I M D,k J E M,k E Q S]),
  ([P G I Q,N F K M,P D G J,P K R T,P A D F,P I Q R,N J M R],[k A A G,k J R K,k J K D,k I F D,k F A J]), ([P K M O,N B D G,P O Q T,P K R S,P G I M,P D G J,N D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J R,k B J A,k A A F,k A A L,k A O M,k F Q A,k B O K,k F E F,k F L D,k F T L,k G F B,k K E L,k K E O,k K F F,k L J S,k E J Q,k B J K,k J S O,k K A O,k B O I,k I O R,k F Q D,k L O E,k E I J,k E M K,k E O M,k I Q B,k E K Q,k F R J,k D D G,k K A R,k D R S,k J S K,k D D Q,k F Q J,k G K R,k D R J,k L O F,k B G L,k D G R,k I D L,k I E O,k D F I,k D L D,k F A D,k L L O,k J B A,k I K Q,k D B B,k G K I,k L K S]),
  ([P G I L,N D F J,P F K M,N G J L,P M O Q,N G I Q,P L Q S,P J L O,N B J K,P D G I],[k A A B,k A A K,k A A M,k L E A,k I D L,k D M A,k G Q D,k A A L,k A O M,k F Q F,k I R R,k D B T,k F Q T,k D L O,k F D J,k I D M,k G G S,k G K A]), ([P D F J,P G I L,P D G I,P L Q R,N D F G,P M R S,P J K M],[k A A A,k A A B,k A A J,k A A K,k L E A,k E I M,k F F Q,k I F M,k I Q A,k D A M,k F F I,k E Q A,k J A D,k I D K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P G I L,N G I Q,P J K M,N G J L,P M O Q,P L Q S,P D G I,N D F G,P M R S],[k A A A,k A A B,k A A K,k A A M,k L E A,k B F M,k L J S,k E I L,k E I M,k B B J,k G D R,k A A L,k A O M,k B S D,k B B I,k K B L,k F Q T,k L O J,k E G G,k I D M,k I D L,k L O I,k F Q E,k I R R,k D F Q,k F D J,k F K F,k G J T,k G R J,k A B G,k G M R,k D B T]), ([P D F K,P K S T,P F I L,N G I L,P J R S,N B E F,N E M O,P B D F,P M R S,P M O Q,N D E K,P D G L,P F G M,N B D G,P A G I,P M S T,P F K M],[k A A A,k A A B,k A A K,k L E A,k F G E,k E R B,k E E J,k A L I,k F Q D,k J L S,k D B B,k G G I,k L L G]),
  ([P K S T,N D E K,N A E F,P F I L,P M O Q,P D G I,P D G L,N B D G,N B E F,P K O Q,N G O Q,P O Q T,N G I L,P B D F,P F G M,P M S T,P F K M,P I L O],[k A A A,k A A K,k A A M,k A A O,k L E A,k L J S,k A A L,k B R I,k K E D,k K F F,k A O M,k F Q D,k E O M,k F Q B,k F R J,k J T B,k B J K,k J S K,k E K Q,k D F I,k D L D,k L L O,k L O L,k I I D,k E I D,k J S D,k L L I]), ([N K S T,P D G L,P D G I,P M S T,N E M O,P O Q T,P K O Q,P K O T,P M O Q],[k A A A,k A A B,k A A J,k A A K,k L E A,k L J T,k E J O,k E E J,k J B S,k I F Q,k F F J]),
  ([N D E K,P I L O,P K O Q,N A E F,N D F I,P M O Q,P D G I,P D G L,N B D G,N B E F,N G O Q,P O Q T,N G I L,P K S T,P F G M,P M S T,P F K M],[k A A A,k A A J,k A A K,k A A M,k A A O,k L E A,k L J S,k A K I,k A A L,k B R I,k K E D,k K F F,k A O M,k E O M,k F Q B,k F R J,k J S K,k D F I,k D L D,k D R J,k L L O,k L O M,k A E K,k D A M,k D I M,k L L B,k I G L,k E Q G,k J A E]), ([N G I Q,P D G I,N B D G,N D F I,P K O Q,P M O Q,P J K M,P O Q T,P F G M,P K O T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K O I,k L E A,k A K I,k L J S,k E E J,k E I L,k B B J,k A A L,k K E D,k K F F,k A O M,k F B A,k F I G,k F O I,k F O J,k I Q A,k E I J,k E O M,k B B I,k F Q A,k A O L,k F R J,k K B L,k K D O,k K O R,k B J K,k J S K,k J S O,k F E L,k E K Q,k B G E,k E M B,k B G L,k D I D,k L O K,k D F I,k D L D,k E E T,k G G R,k L L O,k L O O,k L O Q,k E Q A,k F A D,k D A M,k D B B,k J B A,k F F Q,k I K Q]),
  ([P D G I,N B D G,P D G J,N D F I,P K O Q,P J K M,P O Q T,P F G M,P K O T],[k A A J,k A A K,k A A M,k A A O,k L E A,k L J R,k A I M,k K E D,k K F F,k L J S,k L O R,k A J G,k F Q A,k E M K,k J A A,k J R I,k F F I,k I F T]), ([N D F I,P K O Q,P D G J,P O Q T,P K O T,P G I M],[k A A A,k A A G,k A A J,k A A K,k A A O,k K O I,k L E A,k L J R,k A K K,k B A I,k K E D,k D A G,k K F F,k L J S,k F Q A,k B S M,k E M K,k B J K,k L M R,k E K Q,k L O G,k E I R,k L O S,k D A S,k D G R,k J J S,k J R I,k J D A,k I F T,k E Q I]),
  ([P F K M,N E K O,N I L Q,P D J K,P D G I,P D F J,P M R S,P M O Q,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A L G,k L J S,k A Q J,k D L S,k E E J,k E I L,k I D E,k A A L,k F M B,k F M D,k E L T,k A O L,k E I R,k K B L,k F E L,k F F Q,k I D B,k D A M,k L O J,k E Q A,k E R K,k E E T,k A F D,k I G L,k D I M]), ([P J K M,N F K M],[k A A K,k B B I,k B B J]),
  ([P D E M,P G I M,P D F I,P M O Q,N I L Q,P M R S,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k E A G,k A K J,k B A I,k F F I,k B A Q,k A J D,k A A L,k A K T,k B A G,k A L A,k J A E,k A L I,k L Q A,k L Q B,k E I R,k F E E,k F L B,k F M K,k G K I,k G S Q,k I G D,k D A M]), ([N J K O,P D G J,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k L E A,k L J R,k B J G,k E A J,k E J D,k E J F,k E J G,k B J A,k A A F,k A A L,k D A G,k A O M,k K F F,k L J S,k K E D,k L M F,k E J Q,k B S M,k A O L,k E I J,k E O M,k F Q A,k B A I,k L O T,k J S K,k J S O,k K A O,k B A G,k A K J,k A K T,k L Q D,k A L E,k I F J,k I F M,k I F O,k A L D,k L M R,k E I R,k A J O,k F E E,k F L B,k F T K,k K E O,k A I O,k A J G,k D Q K,k G K O,k G S Q,k I E K,k I O R,k F L T,k G T F,k A S A,k D D O,k D A M,k A E E,k F F B,k F F E,k K A R,k D B J,k J J E,k E O T,k G K J,k E R M,k I T Q,k I T S,k D Q R,k D I M,k I G Q,k G K M,k I G S,k D F L,k D L I,k L K J,k G O S,k I M B,k J B L,k E M D]),
  ([N B D F,P D G I,N G J L,P M O Q,P J K M,N D F G,P M R S,N I L Q,P E R T,N D F J],[k A A A,k A A B,k A A J,k A A O,k K O I,k L J S,k D A M,k E E J,k E M B,k E M K,k E Q R,k G M R,k I L R,k D L D,k L O K]), ([P A B D,P I L O,N I L Q,N F M O,N A E J,N A E M,P B D F],[k A A A,k A A B,k G J Q,k E A G,k I I F,k G I M,k D I M]),
  ([P D G I,P J K M,N B E M,N I L Q,N A E M,N L O Q,P F K M,N G J L,P M O Q,N D F G,P M R S,P E R T,N D F J],[k A A A,k A A B,k A A K,k A A M,k A A O,k K O I,k L E A,k L J S,k L Q F,k E E J,k E I M,k G K B,k G S B,k A A L,k E M B,k A O M,k I O D,k E I J,k G R J,k A B R,k G O I,k F Q T,k F R L,k I D M,k D F I,k E E T,k E F D,k L Q G,k K E A,k D B B,k G G I,k F Q A,k G R S,k I L G]), ([P D G J,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E A,k L J R,k L Q E,k B J A,k E E J,k E I M,k A A F,k A A L,k A O M,k K F F,k L J S,k B B M,k F O L,k F O M,k I R Q,k B I T,k E J Q,k A O L,k E M K,k E O M,k B B L,k B O B,k B O I,k E O B,k K B M,k F D J,k F F F,k F K F,k J E L,k F E M,k E I S,k F Q M,k B D Q,k I G A,k I D B,k G S A,k I F M,k I F T,k I O D,k F R L,k J F T,k B J S,k J S S,k B J R,k L Q I,k D S M,k J G A,k B K K,k E L F,k F Q A,k J R I,k D G R,k L M O])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P B D I,P L Q R,P A B E,P J L Q,P J K M,P D I L],[k A A K,k A A O,k L E A,k A O M,k F O I,k F Q E,k A O L,k E O A,k G Q A,k E S K,k G S B,k G O R,k E T A,k J A B]), ([P M O Q,P G I L,P O Q T,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E A,k L J S,k L Q J,k B J A,k E D G,k E I L,k A A L,k F B A,k F I G,k F O I,k F O J,k I O D,k E M K,k E O M,k D T I,k A T T,k K B L,k F R L,k A K M,k F O A,k E J T,k J G B,k J G D,k D B J,k J G E,k E A O,k E J D,k E J E,k A M L,k D G T,k D T O,k K D O,k L D T,k A M K,k G G A,k L Q K,k B J K,k D B G,k D B F,k E K Q,k I K R,k I L J,k J D A,k G R S,k E T B]),
  ([P G I L,P J K M,P O Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k L E A,k L Q J,k L Q L,k E D G,k F O F,k F O G,k I O D,k D T I,k A T T,k B O J,k E J D,k F O M,k F O O,k I Q L,k J G D,k E O B,k L E G]), ([N M O Q,P B D I,P J K M,N D E G,P G J K],[k A A A,k A A B,k A A G,k A A K,k A A O,k L E A,k E A G,k E D G,k E I M,k B B J,k F I G,k F O F,k F O G,k I O D,k A T T,k B O J,k A O I,k F O A,k E J D,k F B T,k D B J,k F O M,k I R Q,k J G D,k E O B,k F R O,k K B K,k E O M,k K F T,k E M S,k E S T,k F Q G,k G R Q,k E K F]),
  ([P J K M,P O Q T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E A,k L Q J,k L Q M,k B J A,k E A G,k E D G,k E E J,k A A L,k F B A,k I O D,k D T I,k B F O,k A L T,k A T T,k I D D,k D G T,k D S R,k K G T,k F O A,k A I J,k G G A,k D B D,k L Q O,k F R L,k L J S,k J G D,k E O M,k E J E,k J S K,k L D T]), ([P B D I,P L Q R,P J L Q,P K R T,P A B E,N B E J,P D I L,N E K L],[k G O R,k G O T,k I T R,k E S R]),
  ([P M O Q,P O Q T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L E A,k L J S,k L Q J,k L Q Q,k B J A,k E A G,k E D G,k E I K,k A A F,k A A L,k K F F,k A O M,k E I J,k E M K,k E O D,k E O M,k D T I,k E I R,k A L T,k A T T,k E J Q,k F O R,k F E E,k F L B,k F R A,k F T K,k K B M,k K E L,k K E O,k A K M,k J S G,k J F E,k A T A,k L D T,k A I Q,k D T A,k A M L,k D G T,k D T O,k B J K,k J S K,k K A O,k I O R,k A M K,k E K Q,k D S R,k D Q R,k D R S,k J F D,k L M T,k F Q J,k G K R,k G T G,k E A M,k G G A,k D B J,k D B G,k L Q R,k D B F,k I K R,k I L O,k J B A,k G Q T,k E S S]), ([P J K R,P A B D,P B D G,P G J K],[k A A A,k A A B,k A A G,k A A K,k L E A,k E D G,k F B D,k A T T,k G G A,k F O D]),
  ([P A E F,P Q R S,N D F J],[k A A K,k A A M,k L E A,k L I M,k A A L,k F B E,k D S B,k K B B]), ([P A B D,P G J K,P B D G,N D F J,N D G I,P I L Q],[k A A A,k A A G,k A A M,k A A O,k L Q T,k D S L,k A A L,k J S K,k B A A,k J S O,k E O M,k D T E,k L R A,k G G A,k F O B,k I R E,k E J D,k F T Q]),
  ([P E F G,P Q R S,P G J K,P G I O],[k A A A,k A A B,k A A G,k A A M,k E D G,k I R E,k A A L,k A T T,k F T Q,k F O B,k E J D]), ([P J K O,P Q R S,P B D I,N D G J,N J K M,P M Q S],[k A A A,k A A G,k A A K,k L E A,k D T J,k D L T,k E A I,k E D I,k E I S,k E J A,k A A F,k B B M,k F B B,k F I I,k F O O,k A F D,k A T T,k B O Q,k K D F,k L J A,k F O B,k E O F,k F I B,k F Q I,k D B J,k D E L,k F Q O,k A M M,k E A F,k J L Q,k J M R,k A Q G,k A R Q,k E T F,k I A B,k I A E,k J T M,k G R B,k E A S]),
  ([N J O S,P F J O,P B D I,N M O Q,P G I O,P K M O,P Q R S,P B D G,N B E F,P J M Q,N A E F,N D G I,N D G M,P I L R,N J K O],[k A A A,k A A G,k A A O,k K O I,k B M B,k E J D,k A A F,k J T E,k J T K,k B R M,k E I F,k D T G,k E O I,k J T G,k B G I,k L I K,k L J O]), ([P D I M,P E K S,N L M Q,P K O Q,P A B E,P Q R S,P J M Q,P B D I,N E K M,N B E J],[k A A M,k G Q S,k G Q Q,k A A L,k E S S,k F T G,k K E Q,k E O G]),
  ([P F J O,P A B E,N M O Q,N J K R,P Q R S,P J M Q,P B D I,P K M O,P B D G,N A E F,N D G M,P I L R,N J K O,N D G J],[k A A A,k A A G,k A A K,k A A M,k K O I,k L E A,k B M M,k E A J,k E D J,k E J D,k A A F,k A A L,k A Q D,k E R Q,k A L T,k A T T,k B R M,k E L G,k F E G,k F Q L,k F T Q,k J S O,k A Q B,k A O I,k E O I,k D T T,k A T I,k I R K,k D T E,k G M A,k B T G,k G M F,k J F A,k L R F,k D E Q,k F Q O,k J A T,k E O F,k L R G,k E A R,k F S D,k J T F,k L J L,k F Q D]), ([P A B E,N J K R,N M O Q,P Q R S,P J M Q,P B D I,P G L Q,P K M O,P B D G,N A E F,N D G M,P I L R,N J K O,N D G J],[k A A A,k A A G,k A A K,k A A M,k K O I,k L E A,k B M M,k L R I,k E A J,k E D J,k E E L,k E J G,k A A F,k A A L,k A O M,k B D E,k A L T,k A T T,k I D D,k B R M,k E L G,k A O L,k A K M,k A I J,k E O I,k J F A,k D S B,k B T G,k D O Q,k F T I,k K B B,k A S S,k E S O,k F Q D,k G Q Q,k B Q S,k E A R,k E O F,k I R B,k L J L])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P Q R S,N A E F,N J K M,N D G J],[k A A A,k A A G,k A A K,k A A M,k K O I,k L E A,k L J S,k D T J,k B J E,k E A I,k E D I,k E I R,k E I S,k E J A,k A A F,k A A L,k A O M,k E K F,k A L T,k A T T,k B R M,k E L G,k A K M,k E O I,k B Q A,k F R E,k B R B,k F O S,k J F D,k F Q A,k E J I,k A M E,k D G M,k D S R,k D S S,k K G T,k J S O,k F R K,k J S K,k L R B,k D T E,k E A A,k D B D,k L R D,k L R E,k E J D,k B E B,k F L F,k J F S,k A M O,k D T R,k L R J,k D B J,k F I K,k I B D,k K B B,k D S B]), ([P J K R,P O Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k L E A,k L Q J,k L Q Q,k B L J,k A A F,k F Q A,k D T I,k E J A,k L D T,k B Q E,k B O D,k E O J,k B R O]),
  ([P O Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k K O I,k L E A,k L Q J,k L Q Q,k L Q S,k L R L,k E A G,k E D G,k A A F,k A O M,k E I S,k A L T,k A T T,k B R M,k E L G,k A K M,k E O I,k F R E,k J F D,k D S R,k J S K,k E O M,k L R A,k L R K]), ([P L O Q,N J K R],[k A A A,k A A B,k A A G,k A A M,k L E A,k L R M,k B J A,k E I L,k A A F,k A A L,k E J Q,k E O E,k J S O,k K A M,k K B L,k E F I,k B L Q,k J F F,k E I R,k I Q B,k F T K]),
  ([N J K R],[k A A A,k A A G,k A A K,k A A M,k A A O,k L E A,k L R M,k L R O,k E J M,k A A F,k A A L,k A O M,k B S B,k E L Q,k E O E,k D A A,k B S A,k L J S,k B Q Q,k E O M,k B Q M,k J S K,k F R J,k E F D,k J F O]), ([N I L Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K O I,k L E A,k L R M,k L R Q,k B J A,k E I L,k E I M,k E I Q,k A A L,k E M B,k A O M,k F I J,k F Q A,k B O F,k A O L,k B O G,k K D T,k K E A,k F O S,k E M D,k E K B,k B L A,k E F D,k E J K,k B K Q,k F M T,k B Q L,k D B J,k B Q M,k E S M,k F R J,k J F O,k E L Q,k K T S,k F T B,k E M I,k G O S,k G A S,k D L J]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k L E A,k L R M,k L R Q,k L R R,k E A G,k E E J,k E I L,k A A F,k A A L,k F B D,k F I J,k F Q A,k F Q B,k I T T,k E O E,k K D T,k B R I,k L J S,k E O D,k E O M,k F O R,k G A K,k E J K,k E F A,k B Q L,k J S F,k B Q R,k F O Q,k E O K,k B Q O,k B J G,k K D I,k E O L,k E K L,k E I R,k F Q L,k B B J,k F O I,k E O A,k F F I,k F Q J,k I F M,k J S Q,k I I B,k F M M,k I F Q,k D B J,k D G M,k E T A,k G G A,k G R Q,k D B D])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have he8 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N D E F,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [P D E F] := ⟨P D E F, List.Mem.head _, p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1.main
