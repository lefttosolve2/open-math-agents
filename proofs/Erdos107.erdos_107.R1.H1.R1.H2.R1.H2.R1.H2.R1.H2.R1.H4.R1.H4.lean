import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (2835 original clauses, 691
learned clauses, 19954 unit-propagation hints, max 88 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [P F G I], [P L M O], [N G J K], [N J K M], [N B D E,N O Q R], [N B D E], [N D E F]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m2F A B D F, .m2F A B D G, .m3F A B D G, .m3T A B D I, .m1F A B E F, .m3F A B E F, .m1F A B E G,
  .m3F A B E G, .m3F A B E M, .m1F A B F G, .m1T A B F G, .m3F A B F G, .m3T A B F G, .m1T A B F J, .m3T A B F J,
  .m1F A B F M, .m3F A B F M, .m3F A B F O, .m2F A B F Q, .m3F A B F Q, .m1T A B G J, .m3T A B G J, .m2F A B G M,
  .m3F A B G M, .m3F A B G O, .m1F A B I M, .m2F A D E F, .m3F A D E F, .m3T A D E I, .m1F A D E J, .m3T A D E J
]
private def sp1 : List (OrigSpec) := [
  .m2T A D F I, .m1F A E F G, .m3T A E G J, .m3F A F G M, .m1F A F I J, .m3T A F M Q, .m2F A G I M, .m3F A G J K,
  .m3F A G J M, .m3T A G M Q, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m3F B D E I,
  .m1F B D E J, .m2F B D E J, .m3F B D E J, .m1F B D F G, .m2F B D F G, .m3F B D F I, .m1F B D F M, .m2F B D F M,
  .m3T B D G I, .m2F B D G J, .m1F B D G M, .m2F B D G M, .m3F B D G M, .m1F B D K M, .m3F B D K M, .m1F B E F G
]
private def sp2 : List (OrigSpec) := [
  .m2T B E F G, .m1F B E F J, .m3F B E F M, .m3T B E G J, .m3F B E G Q, .m2F B E M Q, .m3T B F G I, .m1F B F G J,
  .m1T B F G J, .m2T B F G J, .m3F B F G J, .m3T B F G J, .m3F B F G K, .m1F B F G M, .m1T B F G M, .m2F B F G M,
  .m2T B F G M, .m3F B F G M, .m3F B F G O, .m3F B F G Q, .m1F B F I J, .m2F B F I K, .m3F B F J K, .m3F B F J Q,
  .m3F B F K M, .m1F B F M O, .m3F B F M O, .m1F B F M Q, .m3F B F M Q, .m2T B F M R, .m3F B F O Q, .m3F B F O R
]
private def sp3 : List (OrigSpec) := [
  .m3F B F Q R, .m3F B G J K, .m3F B G J M, .m3F B G J O, .m3F B G J Q, .m3F B G K M, .m1F B G K O, .m3F B G K O,
  .m2F B G K Q, .m3F B G K Q, .m3F B G L M, .m3F B G L O, .m2F B G M O, .m3F B G M O, .m2F B G M Q, .m3F B G M Q,
  .m1F B I J K, .m3T B K O Q, .m3F B M O Q, .m3F B M O R, .m1F D E F G, .m3F D E F G, .m1F D E F I, .m3F D E F I,
  .m1F D E F J, .m3F D E F J, .m3F D E F M, .m3F D E F O, .m2T D E G I, .m1T D E G J, .m2T D E G J, .m3T D E G J
]
private def sp4 : List (OrigSpec) := [
  .m2F D E G M, .m1F D E I J, .m1T D E I J, .m2T D E I L, .m3T D E I L, .m2T D E I O, .m3T D E I O, .m2T D E I Q,
  .m3T D E I Q, .m2T D E J L, .m3T D E J L, .m3T D E J M, .m1T D E J O, .m3T D E J O, .m2T D E K L, .m1F D E K M,
  .m1F D E L Q, .m2T D E M Q, .m2T D F G I, .m3T D F G I, .m1T D F G J, .m3F D F G J, .m2F D F G M, .m3F D F G M,
  .m1F D F I J, .m3T D F I L, .m2T D F I O, .m3T D F I O, .m2T D F J L, .m2T D F J Q, .m1F D F K M, .m3F D F K M
]
private def sp5 : List (OrigSpec) := [
  .m3T D F K Q, .m2F D G J K, .m3F D G J K, .m2T D G J L, .m3T D G J L, .m1T D G J O, .m2T D G J Q, .m3T D G J Q,
  .m2T D G K L, .m1F D G K M, .m3F D G K M, .m2T D G M Q, .m3T D G M Q, .m1F D I J K, .m1F D I J L, .m3F D I J Q,
  .m3T D I K L, .m2F D I K M, .m3T D I K Q, .m3T D I L Q, .m3T D J K L, .m2F D J K M, .m3F D J K M, .m3T D J K O,
  .m2T D K M O, .m2T D K M Q, .m2T E F G I, .m3T E F G I, .m1T E F G J, .m2T E F G J, .m3T E F G J, .m1T E F G K
]
private def sp6 : List (OrigSpec) := [
  .m3T E F G L, .m1F E F G M, .m1T E F G M, .m2F E F G M, .m2T E F G M, .m3F E F G M, .m3T E F G M, .m1T E F G Q,
  .m3T E F G Q, .m2T E F I L, .m2T E F I O, .m2T E F J K, .m1T E F J L, .m2T E F J L, .m2T E F J M, .m3F E F J M,
  .m2T E F J O, .m2T E F K L, .m1F E F K M, .m3F E F K M, .m3T E F K O, .m2T E F K Q, .m3T E F K Q, .m1T E F K R,
  .m1F E F L M, .m3F E F L M, .m1T E F M Q, .m3F E F M Q, .m1T E F M R, .m3F E F Q R, .m3F E F Q S, .m1F E G I J
]
private def sp7 : List (OrigSpec) := [
  .m2F E G J K, .m3F E G J K, .m2F E G J L, .m3F E G J L, .m2F E G J M, .m2T E G J Q, .m3T E G J Q, .m2T E G K L,
  .m3T E G K L, .m2T E G M Q, .m3T E G M Q, .m3F E G M R, .m2T E I J K, .m1F E I J L, .m2T E I J L, .m2F E I K L,
  .m3F E I K L, .m3T E I K L, .m2F E I K M, .m3F E I K M, .m2F E I K Q, .m3F E I K Q, .m2F E I L M, .m3F E I L M,
  .m1F E I L O, .m3F E I L Q, .m2T E J K L, .m3T E J K L, .m2F E J K M, .m3F E J K M, .m3T E J K O, .m3T E J K Q
]
private def sp8 : List (OrigSpec) := [
  .m1F E J L M, .m2F E J L M, .m3F E J L O, .m3T E J M O, .m2F E K L M, .m2T E K M O, .m3T E L M O, .m3T E O Q R,
  .m1T F G I M, .m3T F G I Q, .m1F F G J K, .m2F F G J K, .m3F F G J K, .m1F F G J M, .m1T F G J M, .m2F F G J M,
  .m3T F G J M, .m3F F G J O, .m1T F G J Q, .m3F F G J Q, .m3T F G J Q, .m2F F G J R, .m1F F G K M, .m2F F G K M,
  .m3F F G K M, .m1F F G K O, .m3F F G K O, .m2T F G K Q, .m3F F G K Q, .m3T F G K Q, .m3F F G L M, .m2F F G L Q
]
private def sp9 : List (OrigSpec) := [
  .m1F F G M O, .m1T F G M O, .m2F F G M O, .m2T F G M O, .m3F F G M O, .m1F F G M Q, .m1T F G M Q, .m2F F G M Q,
  .m2T F G M Q, .m3F F G M Q, .m3T F G M Q, .m1F F G M R, .m2F F G M R, .m3F F G M R, .m1F F G M S, .m2F F G M S,
  .m3F F G M S, .m1F F G M T, .m2F F G M T, .m3F F G M T, .m1T F G O Q, .m2F F G O Q, .m3F F G O Q, .m2F F G O R,
  .m3F F G O R, .m2F F G O S, .m2F F G O T, .m3F F G O T, .m1F F G Q R, .m2F F G Q R, .m3F F G Q R, .m2F F G Q S
]
private def sp10 : List (OrigSpec) := [
  .m2F F G R S, .m3F F G R S, .m2T F I J K, .m1F F I J M, .m3F F I J M, .m2F F I L M, .m1F F I L O, .m2F F I Q R,
  .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O, .m2T F J K O, .m3F F J K O, .m1F F J K Q,
  .m2F F J L M, .m1F F J L O, .m1F F J L Q, .m2F F J M O, .m1F F J M Q, .m1F F K L O, .m1F F K M O, .m2F F K M O,
  .m2T F K M O, .m3T F K M O, .m3F F K O Q, .m3F F K O R, .m2F F K Q R, .m3F F K Q R, .m1F F K Q S, .m2F F K R S
]
private def sp11 : List (OrigSpec) := [
  .m2F F L Q R, .m3F F L Q R, .m1F F M O Q, .m2F F M O Q, .m2T F M O Q, .m3F F M O Q, .m2F F M O R, .m3F F M O R,
  .m2F F M O S, .m3F F M O S, .m3F F M O T, .m1F F M Q R, .m2F F M Q R, .m3F F M Q R, .m1F F M Q S, .m2F F M Q S,
  .m3F F M Q S, .m2F F M Q T, .m3F F M Q T, .m2F F M R S, .m3F F M R S, .m2F F M S T, .m1F F O Q R, .m2F F O Q R,
  .m3F F O Q R, .m2F F O S T, .m3F F O S T, .m2F F Q R S, .m3F F Q R S, .m2F F R S T, .m3F F R S T, .m2T G I J K
]
private def sp12 : List (OrigSpec) := [
  .m2T G I J L, .m1F G I J M, .m1F G I J O, .m1F G I J Q, .m2F G I K Q, .m2F G I L O, .m2F G I L Q, .m2F G I M Q,
  .m2F G I Q R, .m1F G J K L, .m2T G J K L, .m2F G J K M, .m3F G J K M, .m1F G J K O, .m2F G J K O, .m3F G J K O,
  .m1F G J K Q, .m2F G J K Q, .m3F G J K Q, .m3F G J K R, .m2F G J L M, .m1F G J L O, .m2F G J L O, .m3F G J L O,
  .m2F G J L Q, .m3F G J L Q, .m1F G J L R, .m1F G J M O, .m2F G J M O, .m1F G J M Q, .m1T G J M Q, .m2F G J M Q
]
private def sp13 : List (OrigSpec) := [
  .m3F G J M Q, .m2F G J M R, .m3F G J M R, .m2F G J O Q, .m2F G J O R, .m2F G J Q R, .m1F G K L O, .m3F G K L O,
  .m1F G K M O, .m2T G K M O, .m1F G K M Q, .m1T G K M Q, .m2T G K M Q, .m1F G K M R, .m3F G K M R, .m1F G K M S,
  .m3F G K O Q, .m3T G K O Q, .m2F G K O R, .m3F G K O R, .m1F G K Q R, .m2F G K Q R, .m3F G K Q R, .m2F G K Q S,
  .m3T G L O Q, .m1F G M O Q, .m1T G M O Q, .m2F G M O Q, .m2T G M O Q, .m3F G M O Q, .m3T G M O Q, .m1F G M O R
]
private def sp14 : List (OrigSpec) := [
  .m2F G M O R, .m3F G M O R, .m1F G M O S, .m2F G M O S, .m3F G M O S, .m1F G M Q R, .m2F G M Q R, .m2T G M Q R,
  .m3F G M Q R, .m1F G M Q S, .m2F G M Q S, .m3F G M Q S, .m2F G M R S, .m1F G O Q R, .m3F G O Q R, .m3T G O Q R,
  .m3F G O R S, .m2T G Q R S, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m1T I J K O, .m2F I J K O, .m2T I J K O,
  .m3T I J K O, .m1T I J K Q, .m3T I J K Q, .m3T I J K R, .m2T I J L O, .m1F I J L Q, .m1T I J L Q, .m2T I J L Q
]
private def sp15 : List (OrigSpec) := [
  .m1T I J M O, .m3T I J M O, .m3T I J M R, .m1T I J O Q, .m2T I J O Q, .m1T I J O R, .m2T I J Q R, .m3T I J Q R,
  .m1T I K L M, .m2F I K L M, .m1T I K L O, .m2F I K L O, .m1T I K L Q, .m2F I K L R, .m3T I K M O, .m1F I K M Q,
  .m3T I K M Q, .m3T I K M R, .m2T I K M S, .m1T I K O Q, .m3T I K O Q, .m1T I K O R, .m3T I K Q S, .m1T I L M O,
  .m2T I L M O, .m3T I L M O, .m3T I L M Q, .m3T I L M R, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m3T I L O R
]
private def sp16 : List (OrigSpec) := [
  .m1T I L Q R, .m2F I L Q R, .m2T I L Q R, .m3T I L Q R, .m3T I M O R, .m2F I O Q R, .m3T I O Q R, .m2T I O Q S,
  .m1T J K L M, .m1T J K L O, .m3T J K L O, .m1T J K L Q, .m3T J K L Q, .m1T J K L R, .m1F J K M O, .m2F J K M O,
  .m3F J K M O, .m1F J K M Q, .m2F J K M Q, .m3F J K M Q, .m3F J K M R, .m1F J K O Q, .m3F J K O Q, .m3F J K O R,
  .m3T J K O R, .m3F J K O S, .m3T J L M O, .m3T J L O R, .m3T J L Q R, .m2T J M O Q, .m2T J M Q R, .m3F J M Q R
]
private def sp17 : List (OrigSpec) := [
  .m2F J Q R S, .m2F K L M Q, .m2F K L M R, .m2F K L O Q, .m2F K L O R, .m2T K L O R, .m2F K L Q R, .m2F K L R S,
  .m2T K M O Q, .m1T K M O R, .m2F K M O R, .m2T K M O R, .m3F K M O R, .m3T K M O R, .m2T K M O S, .m3T K M O S,
  .m2T K M Q R, .m3T K M Q R, .m2T K M Q S, .m3T K M Q S, .m2T K M Q T, .m2T K M R S, .m3F K M R S, .m3T K M R S,
  .m2F K O Q R, .m2T K O Q R, .m3F K O Q R, .m3T K O Q R, .m2F K O Q S, .m2T K O Q S, .m3T K O Q S, .m2F K O R S
]
private def sp18 : List (OrigSpec) := [
  .m2T K O R S, .m2F K Q R S, .m2T K Q R S, .m2F K Q S T, .m3F K Q S T, .m2F K R S T, .m3F K R S T, .m1T L M O Q,
  .m2T L M O Q, .m3T L M O Q, .m1T L M O R, .m3T L M O R, .m1T L M Q R, .m2T L M Q R, .m1F L O Q R, .m1T L O Q R,
  .m2F L O Q R, .m3T L O Q R, .m1F L O Q S, .m2T L O R S, .m1T L Q R S, .m2F L Q R S, .m3F L Q R S, .m3T L Q R T,
  .m2T L Q S T, .m3T L Q S T, .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m3T M O Q R, .m1F M O Q S, .m2F M O Q S
]
private def sp19 : List (OrigSpec) := [
  .m3F M O Q S, .m1F M O R S, .m2F M O R S, .m3F M O R S, .m1F M Q R S, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S,
  .m3T M Q R S, .m2F M Q S T, .m2T M Q S T, .m2F M R S T, .m2T M R S T, .m3F M R S T, .m3T M R S T, .m1F O Q R S,
  .m1T O Q R S, .m2F O Q R S, .m2T O Q R S, .m3F O Q R S, .m3T O Q R S, .m2F O Q R T, .m2T O Q R T, .m3F O Q R T,
  .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m3F O Q S T, .m3T O Q S T, .m2T O R S T, .m3T O R S T, .m1F Q R S T
]
private def sp20 : List (OrigSpec) := [
  .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D I K,
  .k5 A B D I L, .k5 A B D I M, .k5 A B D I O, .k5 A B D I Q, .k5 A B D J L, .k5 A B D J Q, .k5 A B D K L, .k5 A B D L O,
  .k5 A B D M O, .k5 A B D M Q, .k5 A B E G I, .k5 A B E I L, .k5 A B E I O, .k5 A B E I Q, .k5 A B E J L, .k5 A B E J Q,
  .k5 A B F G I, .k5 A B F G J, .k5 A B F G Q, .k5 A B F I L, .k5 A B F I M, .k5 A B F I O, .k5 A B F J K, .k5 A B F J L
]
private def sp21 : List (OrigSpec) := [
  .k5 A B F J M, .k5 A B F J O, .k5 A B F K L, .k5 A B F O Q, .k5 A B G J L, .k5 A B G J O, .k5 A B G K L, .k5 A B G M Q,
  .k5 A B I K L, .k5 A B I L O, .k5 A B I L Q, .k5 A B I O S, .k5 A B J K L, .k5 A B J L R, .k5 A D E G I, .k5 A D E G J,
  .k5 A D E I K, .k5 A D E I L, .k5 A D E I M, .k5 A D E I O, .k5 A D E I Q, .k5 A D E J L, .k5 A D E J O, .k5 A D E K L,
  .k5 A D E L O, .k5 A D E M O, .k5 A D E O Q, .k5 A D F K L, .k5 A D I K L, .k5 A D I L O, .k5 A D I L Q, .k5 A D I L R
]
private def sp22 : List (OrigSpec) := [
  .k5 A D I L S, .k5 A D I M O, .k5 A D I O Q, .k5 A D I Q R, .k5 A D J K L, .k5 A E F G I, .k5 A E F I L, .k5 A E F I O,
  .k5 A E F I Q, .k5 A E F J L, .k5 A E F M O, .k5 A E G M Q, .k5 A E I K L, .k5 A E I L R, .k5 A E I O Q, .k5 A E J K L,
  .k5 A E J L O, .k5 A E J L Q, .k5 A E J L R, .k5 A E J L S, .k5 A E J O Q, .k5 A F G J L, .k5 A F G K L, .k5 A F G M O,
  .k5 A F G M Q, .k5 A F I L O, .k5 A F I L R, .k5 A G Q R S, .k5 A I J K L, .k5 A I L Q R, .k5 B D F M O, .k5 B E F G I
]
private def sp23 : List (OrigSpec) := [
  .k5 B E G J L, .k5 B E G M Q, .k5 B E J K L, .k5 B E J L Q, .k5 B F G I L, .k5 B F G I O, .k5 B F G I Q, .k5 B F G I R,
  .k5 B F G J L, .k5 B F G J O, .k5 B F G J Q, .k5 B F G K L, .k5 B F G K O, .k5 B F G K Q, .k5 B F G M O, .k5 B F G M Q,
  .k5 B F G O Q, .k5 B F I K L, .k5 B F I L O, .k5 B F I O Q, .k5 B F J K L, .k5 B F J K O, .k5 B G L O R, .k5 B G M O Q,
  .k5 B G M O R, .k5 B G M Q R, .k5 B G M Q S, .k5 B I J K L, .k5 B I J K O, .k5 B J L O R, .k5 B K M O R, .k5 D E G J L
]
private def sp24 : List (OrigSpec) := [
  .k5 D E G J M, .k5 D E G J O, .k5 D E G J Q, .k5 D E G K L, .k5 D E G K O, .k5 D E G M Q, .k5 D E I J K, .k5 D E I K L,
  .k5 D E I K O, .k5 D E I L O, .k5 D E I L Q, .k5 D E I L R, .k5 D E I L S, .k5 D E I L T, .k5 D E I M Q, .k5 D E I M S,
  .k5 D E I O Q, .k5 D E I O R, .k5 D E I Q S, .k5 D E J K L, .k5 D E J K O, .k5 D E J K Q, .k5 D E J L O, .k5 D E J L Q,
  .k5 D E J L R, .k5 D E J L S, .k5 D E J M Q, .k5 D E J O Q, .k5 D E J O R, .k5 D E L O Q, .k5 D E L O R, .k5 D E L O S
]
private def sp25 : List (OrigSpec) := [
  .k5 D E L Q S, .k5 D E O Q S, .k5 D E Q R S, .k5 D F G I K, .k5 D F G I Q, .k5 D F G J L, .k5 D F G K L, .k5 D F G K O,
  .k5 D F G M Q, .k5 D F I K L, .k5 D F I L O, .k5 D F J K L, .k5 D F J L O, .k5 D F J L Q, .k5 D F J O Q, .k5 D F J O R,
  .k5 D F J Q R, .k5 D F L O R, .k5 D G J L O, .k5 D G J L Q, .k5 D G J M Q, .k5 D G J O Q, .k5 D G J O R, .k5 D G K L O,
  .k5 D G K L Q, .k5 D G K O Q, .k5 D G K Q R, .k5 D G L O R, .k5 D G M O Q, .k5 D G M Q R, .k5 D G O Q S, .k5 D G Q R S
]
private def sp26 : List (OrigSpec) := [
  .k5 D I J K L, .k5 D I J K O, .k5 D I J K Q, .k5 D I K O Q, .k5 D I K O R, .k5 D I K Q R, .k5 D I K R S, .k5 D I L M O,
  .k5 D I L O Q, .k5 D I L O R, .k5 D I L Q R, .k5 D I L Q S, .k5 D I L R S, .k5 D I L S T, .k5 D I O Q R, .k5 D I O Q S,
  .k5 D I O R S, .k5 D I Q R S, .k5 D J K O Q, .k5 D J K O R, .k5 D J K Q R, .k5 D J K Q S, .k5 D J K R S, .k5 D J L O R,
  .k5 D J L O S, .k5 D J O Q S, .k5 D K M O Q, .k5 D K O Q R, .k5 D L Q R S, .k5 E F G I L, .k5 E F G I O, .k5 E F G I Q
]
private def sp27 : List (OrigSpec) := [
  .k5 E F G I R, .k5 E F G J L, .k5 E F G J M, .k5 E F G J O, .k5 E F G J Q, .k5 E F G J R, .k5 E F G K L, .k5 E F G K O,
  .k5 E F G K Q, .k5 E F G K R, .k5 E F G M O, .k5 E F G M Q, .k5 E F G M R, .k5 E F G M S, .k5 E F G O Q, .k5 E F G O R,
  .k5 E F G Q R, .k5 E F G R S, .k5 E F I K L, .k5 E F I K O, .k5 E F I L O, .k5 E F I L Q, .k5 E F I O Q, .k5 E F I O R,
  .k5 E F J K L, .k5 E F J L O, .k5 E F J L R, .k5 E F J L S, .k5 E F J M O, .k5 E F J M Q, .k5 E F J M R, .k5 E F J O Q
]
private def sp28 : List (OrigSpec) := [
  .k5 E F J O R, .k5 E F K M O, .k5 E F K M Q, .k5 E F K O Q, .k5 E F K Q R, .k5 E F L O Q, .k5 E F L O R, .k5 E F L Q R,
  .k5 E F L Q S, .k5 E F M O Q, .k5 E F M O R, .k5 E F M Q R, .k5 E F M Q S, .k5 E F M R S, .k5 E F M S T, .k5 E F O Q R,
  .k5 E F O Q S, .k5 E F Q R S, .k5 E F Q R T, .k5 E F Q S T, .k5 E G K O R, .k5 E G K Q R, .k5 E G K R S, .k5 E G L Q S,
  .k5 E G M O Q, .k5 E G M O R, .k5 E G M Q R, .k5 E G M R S, .k5 E G O Q S, .k5 E I J K L, .k5 E I J K O, .k5 E I J K Q
]
private def sp29 : List (OrigSpec) := [
  .k5 E I K O Q, .k5 E I K Q R, .k5 E I K R S, .k5 E I L O Q, .k5 E I L O R, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L Q T,
  .k5 E I L R S, .k5 E I O Q R, .k5 E I O R S, .k5 E I Q R S, .k5 E J K L O, .k5 E J K L Q, .k5 E J K L R, .k5 E J K O Q,
  .k5 E J K O R, .k5 E J K O S, .k5 E J K Q R, .k5 E J K R S, .k5 E J L O R, .k5 E J L O T, .k5 E J L Q R, .k5 E J L Q S,
  .k5 E J L R S, .k5 E J L S T, .k5 E J M O Q, .k5 E J M O R, .k5 E J M O S, .k5 E J M Q R, .k5 E J M Q S, .k5 E J M R S
]
private def sp30 : List (OrigSpec) := [
  .k5 E J O Q R, .k5 E J O Q S, .k5 E J Q R S, .k5 E K M O Q, .k5 E K M Q S, .k5 E K O R S, .k5 E L M O Q, .k5 E L M R S,
  .k5 E L O R S, .k5 E L O S T, .k5 E L Q R S, .k5 E O R S T, .k5 F G M O Q, .k5 F G M O R, .k5 F G M O T, .k5 F G O Q S,
  .k5 F G Q R S, .k5 F G Q R T, .k5 F G R S T, .k5 F I J K L, .k5 F I J K O, .k5 F I J K Q, .k5 F J M O Q, .k5 F J M Q R,
  .k5 F J Q R S, .k5 F K M O Q, .k5 F L M O Q, .k5 F M O Q S, .k5 F M Q R S, .k5 F M R S T, .k5 F O Q S T, .k5 F O R S T
]
private def sp31 : List (OrigSpec) := [
  .k5 F Q R S T, .k5 G I J K L, .k5 G J L M O, .k5 G J L Q S, .k5 G K O Q R, .k5 G L R S T, .k5 G M O Q S, .k5 G M Q R S,
  .k5 G M Q R T, .k5 G M Q S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T,
  .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S,
  .k5 I J L O Q, .k5 I J L O R, .k5 I J L O S, .k5 I J L O T, .k5 I J L Q R, .k5 I J L Q S, .k5 I J L Q T, .k5 I J L R S
]
private def sp32 : List (OrigSpec) := [
  .k5 I J L R T, .k5 I J L S T, .k5 I J M O Q, .k5 I J M O R, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S,
  .k5 I J O Q R, .k5 I J O Q S, .k5 I J O Q T, .k5 I J O R S, .k5 I J O S T, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T,
  .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M R S, .k5 I K M S T,
  .k5 I K O Q R, .k5 I K O Q T, .k5 I K O R S, .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T
]
private def sp33 : List (OrigSpec) := [
  .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M Q R, .k5 I L M R S, .k5 I L O Q R, .k5 I L O Q S,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T,
  .k5 I M O Q R, .k5 I M Q R T, .k5 I M R S T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T,
  .k5 J K O Q R, .k5 J K Q R S, .k5 J L M O Q, .k5 J L Q R S, .k5 J L Q S T, .k5 J L R S T, .k5 J M Q R S, .k5 J M Q R T
]
private def sp34 : List (OrigSpec) := [
  .k5 J O Q R S, .k5 J O Q R T, .k5 J O Q S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O S T,
  .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O Q S T, .k5 K O R S T,
  .k5 K Q R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T,
  .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M Q R S T
]
private def sp35 : List (OrigSpec) := [
  .k5 O Q R S T, .k6 A B D E F G, .k6 A B D E F M, .k6 A B D E F Q, .k6 A B E F G S, .k6 A B E F M T, .k6 A B E F O S, .k6 A B E F R T,
  .k6 A B E F S T, .k6 A B E G K M, .k6 A B E G M O, .k6 A B E G M Q, .k6 A B F G J K, .k6 A B F G J L, .k6 A B F G K M, .k6 A B F G M O,
  .k6 A B F G M Q, .k6 A B F G M R, .k6 A B F G M S, .k6 A B F G M T, .k6 A B F G O R, .k6 A B F G O T, .k6 A B F G Q R, .k6 A B F G Q S,
  .k6 A B F G Q T, .k6 A B F G R S, .k6 A B F G R T, .k6 A B F G S T, .k6 A B F J K M, .k6 A B F M O Q, .k6 A B F M O R, .k6 A B F M O S
]
private def sp36 : List (OrigSpec) := [
  .k6 A B F M O T, .k6 A B F M Q R, .k6 A B F M Q S, .k6 A B F M Q T, .k6 A B F M R S, .k6 A B F M R T, .k6 A B F M S T, .k6 A B F O Q R,
  .k6 A B F O R S, .k6 A B F O S T, .k6 A B F Q R S, .k6 A B F Q R T, .k6 A B F Q S T, .k6 A B F R S T, .k6 A B G J K M, .k6 A B G J K O,
  .k6 A B G M O Q, .k6 A B G M O R, .k6 A B G M O S, .k6 A B G M O T, .k6 A B G M Q R, .k6 A B G M Q S, .k6 A B G M Q T, .k6 A B G M R S,
  .k6 A B G M R T, .k6 A B G M S T, .k6 A B G O Q R, .k6 A B G O R S, .k6 A B G O S T, .k6 A B G Q R S, .k6 A B G R S T, .k6 A B J M O R
]
private def sp37 : List (OrigSpec) := [
  .k6 A B M O Q R, .k6 A B M O Q S, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B M Q R T, .k6 A B M Q S T, .k6 A B M R S T, .k6 A B O Q R S,
  .k6 A B O R S T, .k6 A B Q R S T, .k6 A D E F G M, .k6 A D E F G O, .k6 A D E F G Q, .k6 A D E F G R, .k6 A D E F G S, .k6 A D E F G T,
  .k6 A D E F I J, .k6 A D E F J K, .k6 A D E F J M, .k6 A D E F K M, .k6 A D E F L M, .k6 A D E F M O, .k6 A D E F M R, .k6 A D E F M S,
  .k6 A D E F M T, .k6 A D E F O R, .k6 A D E F O S, .k6 A D E F O T, .k6 A D E F Q R, .k6 A D E F Q S, .k6 A D E F Q T, .k6 A D E F R S
]
private def sp38 : List (OrigSpec) := [
  .k6 A D E F S T, .k6 A D E G K M, .k6 A D E G M O, .k6 A D E G M R, .k6 A D E G M S, .k6 A D E G M T, .k6 A D E G O R, .k6 A D E I K M,
  .k6 A D E J K M, .k6 A D E J M R, .k6 A D F G Q S, .k6 A D F J K M, .k6 A D F J O Q, .k6 A D F R S T, .k6 A D G R S T, .k6 A E F K M Q,
  .k6 A E F M O Q, .k6 A E F M O R, .k6 A E F M Q R, .k6 A E F O R S, .k6 A E F O S T, .k6 A E F Q R S, .k6 A E F Q R T, .k6 A E F Q S T,
  .k6 A E F R S T, .k6 A E G M Q R, .k6 A E J K M Q, .k6 A E J K M R, .k6 A F G J K M, .k6 A F G K M Q, .k6 A F G K Q S, .k6 A F G M R S
]
private def sp39 : List (OrigSpec) := [
  .k6 A F G Q R S, .k6 A F J K M O, .k6 A F J K M R, .k6 A F J K O Q, .k6 A F M O Q R, .k6 A F M O R S, .k6 A F M Q R S, .k6 A F M Q R T,
  .k6 A F M Q S T, .k6 A F M R S T, .k6 A F O Q R S, .k6 A F O R S T, .k6 A F Q R S T, .k6 A G J K M O, .k6 A G J K M R, .k6 A G K O R S,
  .k6 A G M O Q R, .k6 A G M O R S, .k6 A G M Q R S, .k6 A G M Q S T, .k6 A G M R S T, .k6 A G Q R S T, .k6 A I J Q R T, .k6 A M O Q R S,
  .k6 A M O Q S T, .k6 A M O R S T, .k6 A M Q R S T, .k6 B D E F G K, .k6 B D E F G M, .k6 B D E F G O, .k6 B D E F G Q, .k6 B D E F G R
]
private def sp40 : List (OrigSpec) := [
  .k6 B D E F G S, .k6 B D E F G T, .k6 B D E F I J, .k6 B D E F I K, .k6 B D E F J K, .k6 B D E F J M, .k6 B D E F J O, .k6 B D E F J Q,
  .k6 B D E F J R, .k6 B D E F J T, .k6 B D E F K M, .k6 B D E F K O, .k6 B D E F K T, .k6 B D E F L M, .k6 B D E F L O, .k6 B D E F L Q,
  .k6 B D E F M O, .k6 B D E F M Q, .k6 B D E F M R, .k6 B D E F M S, .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F O R, .k6 B D E F O S,
  .k6 B D E F O T, .k6 B D E F Q R, .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E F R S, .k6 B D E F R T, .k6 B D E F S T, .k6 B D E G J K
]
private def sp41 : List (OrigSpec) := [
  .k6 B D E G K M, .k6 B D E G K O, .k6 B D E G L M, .k6 B D E G M O, .k6 B D E G M Q, .k6 B D E G M R, .k6 B D E G M S, .k6 B D E G M T,
  .k6 B D E G O Q, .k6 B D E G O R, .k6 B D E G O S, .k6 B D E G Q R, .k6 B D E G R S, .k6 B D E I J M, .k6 B D E I J O, .k6 B D E I J Q,
  .k6 B D E I K M, .k6 B D E I K O, .k6 B D E I K Q, .k6 B D E I L M, .k6 B D E I L O, .k6 B D E I L R, .k6 B D E I M Q, .k6 B D E J K M,
  .k6 B D E J L M, .k6 B D E J L O, .k6 B D E J L Q, .k6 B D E J M Q, .k6 B D E J M R, .k6 B D E K M R, .k6 B D E K O Q, .k6 B D E K Q R
]
private def sp42 : List (OrigSpec) := [
  .k6 B D E K R S, .k6 B D E L O Q, .k6 B D E M O Q, .k6 B D E M O R, .k6 B D E M Q R, .k6 B D E O S T, .k6 B D F G K M, .k6 B D F G M O,
  .k6 B D F G M Q, .k6 B D F G M R, .k6 B D F G M S, .k6 B D F G M T, .k6 B D F G O Q, .k6 B D F G O R, .k6 B D F J K M, .k6 B D F L O R,
  .k6 B D F M O Q, .k6 B D F M O R, .k6 B D F M O T, .k6 B D F M Q R, .k6 B D F M Q T, .k6 B D F Q R S, .k6 B D G J K M, .k6 B D G K M O,
  .k6 B D G K M Q, .k6 B D G K M R, .k6 B D G K M S, .k6 B D G K M T, .k6 B D G K O R, .k6 B D G K Q R, .k6 B D G K R S, .k6 B D G M O Q
]
private def sp43 : List (OrigSpec) := [
  .k6 B D G M O R, .k6 B D G M O S, .k6 B D G M O T, .k6 B D G M Q R, .k6 B D G M Q S, .k6 B D G M Q T, .k6 B D G M R S, .k6 B D G M S T,
  .k6 B D G Q R S, .k6 B D I J M O, .k6 B D I J M S, .k6 B D I J R S, .k6 B D I K M O, .k6 B D I Q R S, .k6 B D J K M Q, .k6 B D J K Q R,
  .k6 B D J O Q R, .k6 B D K Q S T, .k6 B D M O R S, .k6 B E G J K M, .k6 B E G K M R, .k6 B E G M O R, .k6 B E G M O T, .k6 B E G M Q R,
  .k6 B E G M Q S, .k6 B E G M Q T, .k6 B E G M R S, .k6 B E G Q S T, .k6 B E G R S T, .k6 B E I K M O, .k6 B E J K M O, .k6 B E J K M Q
]
private def sp44 : List (OrigSpec) := [
  .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K O Q, .k6 B E J K Q S, .k6 B E J L O Q, .k6 B E M Q R S, .k6 B E M R S T,
  .k6 B F G J K M, .k6 B F G J K O, .k6 B F G J K Q, .k6 B F G J L R, .k6 B F G K M O, .k6 B F G K M Q, .k6 B F G K M R, .k6 B F G K M S,
  .k6 B F G K M T, .k6 B F G K O Q, .k6 B F G K O R, .k6 B F G K Q R, .k6 B F G K R S, .k6 B F G M O Q, .k6 B F G M O R, .k6 B F G M O S,
  .k6 B F G M O T, .k6 B F G M Q R, .k6 B F G M Q S, .k6 B F G M Q T, .k6 B F G M R S, .k6 B F G M R T, .k6 B F G M S T, .k6 B F G O Q R
]
private def sp45 : List (OrigSpec) := [
  .k6 B F G O R S, .k6 B F G O S T, .k6 B F G Q R S, .k6 B F G Q R T, .k6 B F G Q S T, .k6 B F G R S T, .k6 B F J K M O, .k6 B F J K M Q,
  .k6 B F J K M R, .k6 B F J K M S, .k6 B F J K M T, .k6 B F J K O Q, .k6 B F J K O R, .k6 B F J K Q R, .k6 B F J K Q S, .k6 B F J K R S,
  .k6 B F J K S T, .k6 B F J M O T, .k6 B F J M R S, .k6 B F J Q R T, .k6 B F K O R S, .k6 B F K Q R S, .k6 B F K Q S T, .k6 B F K R S T,
  .k6 B F M O Q R, .k6 B F M O Q S, .k6 B F M O R S, .k6 B F M Q R S, .k6 B F M Q R T, .k6 B F M Q S T, .k6 B F M R S T, .k6 B F O Q R S
]
private def sp46 : List (OrigSpec) := [
  .k6 B F O Q S T, .k6 B F O R S T, .k6 B F Q R S T, .k6 B G J K M O, .k6 B G J K M Q, .k6 B G J K M R, .k6 B G J K M S, .k6 B G J K M T,
  .k6 B G J K O Q, .k6 B G J K O R, .k6 B G J K Q R, .k6 B G J K R S, .k6 B G J L O Q, .k6 B G J L Q R, .k6 B G J L R S, .k6 B G J M O Q,
  .k6 B G J M O R, .k6 B G J M O S, .k6 B G J M O T, .k6 B G J M Q R, .k6 B G J M Q S, .k6 B G J M Q T, .k6 B G J M R S, .k6 B G J M R T,
  .k6 B G J M S T, .k6 B G J O Q R, .k6 B G J Q R T, .k6 B G K L O Q, .k6 B G K L O R, .k6 B G K L R S, .k6 B G K O Q R, .k6 B G K O R S
]
private def sp47 : List (OrigSpec) := [
  .k6 B G K Q R S, .k6 B G K Q S T, .k6 B G K R S T, .k6 B G M O Q R, .k6 B G M O Q S, .k6 B G M O Q T, .k6 B G M O R S, .k6 B G M O R T,
  .k6 B G M O S T, .k6 B G M Q R S, .k6 B G M Q R T, .k6 B G M Q S T, .k6 B G M R S T, .k6 B G O Q R S, .k6 B G O Q S T, .k6 B G O R S T,
  .k6 B G Q R S T, .k6 B I K Q R T, .k6 B I O Q R T, .k6 B J K M Q S, .k6 B J K M Q T, .k6 B J K M R S, .k6 B K L O Q R, .k6 B K L O R S,
  .k6 B K L Q R S, .k6 B K Q R S T, .k6 B M O Q R S, .k6 B M O Q R T, .k6 B M O Q S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D F G J K M
]
private def sp48 : List (OrigSpec) := [
  .k6 D F M Q R T, .k6 D F Q R S T, .k6 D G J K M Q, .k6 D G J K M R, .k6 D K L Q R S, .k6 D M O Q R S, .k6 E F G J K M, .k6 E F G J K O,
  .k6 E F G Q R S, .k6 E F M Q R T, .k6 E F M R S T, .k6 E F Q R S T, .k6 E G J K M Q, .k6 E G K O R S, .k6 E G K Q R S, .k6 E G K R S T,
  .k6 E G M R S T, .k6 E I K Q R S, .k6 E J K M O Q, .k6 E J K M O S, .k6 E J K M O T, .k6 E J K M Q R, .k6 E J K M R S, .k6 E J K M R T,
  .k6 E J K M S T, .k6 E J K O R S, .k6 E J L Q R S, .k6 F G J K M O, .k6 F G J K M Q, .k6 F G J K M R, .k6 F G J K M S, .k6 F G J K M T
]
private def sp49 : List (OrigSpec) := [
  .k6 F G J K O Q, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K Q R, .k6 F G J K Q S, .k6 F G J K R S, .k6 F G J K R T, .k6 F G J K S T,
  .k6 F G J L O Q, .k6 F G J L O R, .k6 F G J L Q R, .k6 F G J L Q S, .k6 F G J L R S, .k6 F G J M O Q, .k6 F G J M O R, .k6 F G J M O S,
  .k6 F G J M O T, .k6 F G J M Q R, .k6 F G J M Q S, .k6 F G J M Q T, .k6 F G J M R S, .k6 F G J M R T, .k6 F G J M S T, .k6 F G J O Q R,
  .k6 F G J O Q S, .k6 F G J O R S, .k6 F G J Q R S, .k6 F G J Q R T, .k6 F G K L O Q, .k6 F G K L Q R, .k6 F G K L Q S, .k6 F G K M O Q
]
private def sp50 : List (OrigSpec) := [
  .k6 F G K O Q R, .k6 F G K O R S, .k6 F G K O R T, .k6 F G K Q R S, .k6 F G K Q R T, .k6 F G K Q S T, .k6 F G K R S T, .k6 F G M O Q R,
  .k6 F G M O Q S, .k6 F G M O Q T, .k6 F G M O R S, .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S, .k6 F G M Q R T, .k6 F G M Q S T,
  .k6 F G M R S T, .k6 F G O Q R S, .k6 F G O Q S T, .k6 F G O R S T, .k6 F G Q R S T, .k6 F I L Q R T, .k6 F I M O R S, .k6 F J K M O Q,
  .k6 F J K M O R, .k6 F J K M O S, .k6 F J K M Q R, .k6 F J K M Q T, .k6 F J K M R S, .k6 F J K M R T, .k6 F J K M S T, .k6 F J K O Q R
]
private def sp51 : List (OrigSpec) := [
  .k6 F J K O R S, .k6 F J K Q R S, .k6 F J K Q R T, .k6 F J M Q R T, .k6 F J M R S T, .k6 F J O Q S T, .k6 F J O R S T, .k6 F K O Q R S,
  .k6 F K O Q R T, .k6 F K O Q S T, .k6 F K O R S T, .k6 F L M Q R T, .k6 F M O Q R S, .k6 F M O Q R T, .k6 F M O Q S T, .k6 F M O R S T,
  .k6 F M Q R S T, .k6 G I K Q R T, .k6 G I L O Q R, .k6 G I M Q R T, .k6 G I O Q R S, .k6 G I O Q R T, .k6 G J K M O Q, .k6 G J K M O R,
  .k6 G J K M O S, .k6 G J K M Q R, .k6 G J K M Q T, .k6 G J K M R S, .k6 G J K M R T, .k6 G J K M S T, .k6 G J K O Q R, .k6 G J K O R S
]
private def sp52 : List (OrigSpec) := [
  .k6 G J K Q R T, .k6 G J K Q S T, .k6 G J K R S T, .k6 G J L M Q S, .k6 G J L M R S, .k6 G J L O Q R, .k6 G J L O R S, .k6 G J L Q R S,
  .k6 G J L Q R T, .k6 G J L Q S T, .k6 G J M O Q R, .k6 G J M O R S, .k6 G J M Q R T, .k6 G J M R S T, .k6 G J O Q S T, .k6 G J Q R S T,
  .k6 G K L O Q R, .k6 G K L O R S, .k6 G K L Q R S, .k6 G K L Q R T, .k6 G K L R S T, .k6 G K O Q R S, .k6 G K O Q R T, .k6 G K O Q S T,
  .k6 G K O R S T, .k6 G M O Q R S, .k6 G M O Q R T, .k6 G M O Q S T, .k6 G M O R S T, .k6 G M Q R S T, .k6 K L O Q R S, .k6 K L O Q R T
]
private def sp53 : List (OrigSpec) := [
  .k6 K L O R S T, .k6 K L Q R S T, .k6 K M O R S T, .j35 A G B D E F, .j44 A J B E D I, .j44 A J B F D E, .j44 A J B F D I, .j44 A J B F E I,
  .j44 A J B G D E, .j44 A J B G D I, .j44 A J D F E I, .j44 A J D G E F, .j44 A J E G B I, .j44 A J E G D I, .j44 A J F G D E, .j44 A J F G D I,
  .j35 A J B D E I, .j35 A J F D E I, .j35 A J G D E F, .j35 A J G D E I, .j35 A K G D E F, .j44 A L F J D E, .j44 A M B D I J, .j44 A M B G I J,
  .j44 A M B G I L, .j44 A M D E I J, .j35 A M B B F G, .j35 A M B D E F, .j35 A M B D E J, .j35 A M B D F G, .j35 A M B D G K, .j35 A M B F G K
]
private def sp54 : List (OrigSpec) := [
  .j35 A M B G J K, .j35 A M F B E G, .j35 A M F B G K, .j35 A M F D E G, .j35 A M F D J K, .j35 A M F E G K, .j35 A M F E J K, .j35 A M G B E K,
  .j35 A M G B F K, .j35 A M G D E F, .j35 A M G D E L, .j35 A M G D F K, .j35 A M G D J K, .j35 A M G E I K, .j35 A M G F J K, .j44 A O B M I J,
  .j35 A O B B F M, .j35 A O B D E F, .j35 A O B D F G, .j35 A O B F G M, .j35 A O B F J K, .j35 A O F B E G, .j35 A O F B G M, .j35 A O M B F G,
  .j35 A O M E J K, .j35 A Q B D E F, .j35 A Q B D F G, .j35 A Q B F G M, .j35 A Q F B E G, .j35 A Q F D J M, .j35 A Q G D J M, .j35 A Q M B F G
]
private def sp55 : List (OrigSpec) := [
  .j35 B G D D E F, .j35 B G F D E F, .j44 B I F G D E, .j44 B J E F D I, .j44 B J E G D I, .j44 B J F G D E, .j44 B J F G D I, .j35 B J D D E I,
  .j35 B J F D E I, .j35 B J F D F I, .j35 B J G D E F, .j35 B J G D E I, .j35 B J G D F I, .j44 B K E G G J, .j44 B K F G E J, .j35 B K G D E F,
  .j44 B L E J D E, .j44 B L E J D I, .j44 B L F G D E, .j44 B L F J D E, .j44 B L F J D I, .j44 B L F K D E, .j44 B L F K D I, .j44 B L G J D E,
  .j44 B L G J D I, .j44 B L G J E I, .j44 B L G J F I, .j44 B L G K D E, .j44 B L G K D I, .j44 B L J K D I, .j35 B L G D E I, .j35 B L K D E I
]
private def sp56 : List (OrigSpec) := [
  .j44 B M E F F G, .j44 B M G J F G, .j35 B M E D G K, .j35 B M E F G K, .j35 B M F D E F, .j35 B M F D E G, .j35 B M F D E J, .j35 B M F D E K,
  .j35 B M F D E L, .j35 B M F D F G, .j35 B M F D F K, .j35 B M F D G K, .j35 B M F D G L, .j35 B M F D I J, .j35 B M F D I K, .j35 B M F D I L,
  .j35 B M F D J K, .j35 B M F E G K, .j35 B M F E I K, .j35 B M F E J K, .j35 B M F F G K, .j35 B M F F J K, .j35 B M F G J K, .j35 B M G D E F,
  .j35 B M G D E G, .j35 B M G D E J, .j35 B M G D E K, .j35 B M G D E L, .j35 B M G D F J, .j35 B M G D F K, .j35 B M G D F L, .j35 B M G D I J
]
private def sp57 : List (OrigSpec) := [
  .j35 B M G D I K, .j35 B M G D I L, .j35 B M G D J K, .j35 B M G D J L, .j35 B M G E G K, .j35 B M G E I K, .j35 B M G E J K, .j35 B M G F G K,
  .j35 B M G F J K, .j35 B M G G J K, .j35 B M J F J K, .j44 B O E J D I, .j44 B O E K D I, .j44 B O F G D I, .j44 B O F G E I, .j44 B O F J D E,
  .j44 B O F J D I, .j44 B O F J E I, .j44 B O F K D I, .j44 B O F M D G, .j44 B O F M D I, .j44 B O F M E I, .j44 B O G J D I, .j44 B O G J E I,
  .j44 B O G K D I, .j44 B O G M D E, .j44 B O G M D I, .j44 B O G M D K, .j44 B O G M I K, .j44 B O G M I L, .j35 B O F D E F, .j35 B O F D E G
]
private def sp58 : List (OrigSpec) := [
  .j35 B O F D G M, .j35 B O F D I J, .j35 B O F D I K, .j35 B O F E G M, .j35 B O F E I K, .j35 B O F F G M, .j35 B O F F J K, .j35 B O F G J K,
  .j35 B O F J K M, .j35 B O G D E F, .j35 B O G D E J, .j35 B O G F J K, .j35 B O M D E F, .j35 B O M D E G, .j35 B O M D E I, .j35 B O M D E J,
  .j35 B O M D E K, .j35 B O M D G K, .j35 B O M D I J, .j35 B O M E J K, .j35 B O M F G K, .j35 B O M F J K, .j35 B O M F J L, .j35 B O M G J K,
  .j35 B O M G J L, .j44 B Q E G I L, .j44 B Q E M G K, .j44 B Q F G D E, .j44 B Q F G D L, .j44 B Q F G I J, .j44 B Q F G J L, .j44 B Q F J D E
]
private def sp59 : List (OrigSpec) := [
  .j44 B Q F J D I, .j44 B Q F J D L, .j44 B Q F M J K, .j44 B Q G J D I, .j44 B Q G J D L, .j44 B Q G K D I, .j44 B Q G M D E, .j44 B Q G M I J,
  .j44 B Q G M I L, .j44 B Q G M J K, .j44 B Q G M J L, .j35 B Q F D E F, .j35 B Q F D E G, .j35 B Q F D E J, .j35 B Q F D G M, .j35 B Q F D G O,
  .j35 B Q F D J K, .j35 B Q F D M O, .j35 B Q F E G M, .j35 B Q F E J K, .j35 B Q F E J O, .j35 B Q F F J K, .j35 B Q F G K M, .j35 B Q F G M O,
  .j35 B Q F J K M, .j35 B Q G D E F, .j35 B Q G D J K, .j35 B Q G D M O, .j35 B Q G E J K, .j35 B Q G F J K, .j35 B Q G J K M, .j35 B Q K D E F
]
private def sp60 : List (OrigSpec) := [
  .j35 B Q M D E F, .j35 B Q M D E O, .j35 B Q M D G K, .j35 B Q M E G K, .j35 B Q M E J K, .j35 B Q M E J L, .j35 B Q M E J O, .j35 B Q M F G K,
  .j35 B Q M F G O, .j35 B Q M F J K, .j35 B Q M F J L, .j35 B Q M F J O, .j35 B Q M G J K, .j35 B Q M G J L, .j35 B Q M K L O, .j35 B Q O D G M,
  .j35 B Q O F G M, .j35 B Q O G J K, .j35 B Q O G J L, .j44 B R F G M Q, .j35 B R F D G M, .j35 B R F D G O, .j35 B R F D J M, .j35 B R F D M O,
  .j35 B R F E G M, .j35 B R F E G O, .j35 B R G D M O, .j35 B R M D G K, .j35 B R M D G O, .j35 B R M E J O, .j35 B R M F G K, .j35 B R M F G O
]
private def sp61 : List (OrigSpec) := [
  .j35 B R M F J K, .j35 B R M F J L, .j35 B R M F J O, .j35 B R M G J L, .j35 B R M G J O, .j35 B R M K L O, .j35 B R O D G M, .j35 B R O E J K,
  .j35 B R O F G M, .j35 B R O F J K, .j35 B R O F M Q, .j35 B R O G J Q, .j35 B R Q D G M, .j35 B R Q E J K, .j35 B R Q F G O, .j35 B R Q F J K,
  .j35 B R Q F M O, .j35 B R Q G J L, .j44 B S F M M Q, .j44 D J F G E I, .j35 D K G F G J, .j44 D L E J G J, .j44 D L F J E I, .j44 D L G J E F,
  .j44 D L G J E I, .j44 D L G K E I, .j44 D L J K E I, .j44 D M E G I K, .j44 D M E G I L, .j44 D M F G I J, .j35 D M F G J K, .j44 D O E G I K
]
private def sp62 : List (OrigSpec) := [
  .j44 D O E G I L, .j44 D O E J I L, .j44 D O E K I L, .j44 D O E K J L, .j44 D O F J E I, .j44 D O F J I L, .j44 D O F K I L, .j44 D O F K J L,
  .j44 D O F M I L, .j44 D O F M J L, .j44 D O G J E F, .j44 D O G J I L, .j44 D O G K E I, .j44 D O G K I L, .j44 D O G K J L, .j44 D O G M I J,
  .j44 D O G M I K, .j44 D O G M I L, .j44 D O G M J L, .j44 D O G M K L, .j44 D O J K I L, .j44 D O J M I L, .j35 D O M G J K, .j44 D Q E J L O,
  .j44 D Q E K I O, .j44 D Q E K L O, .j44 D Q F G I J, .j44 D Q F G I L, .j44 D Q F G I O, .j44 D Q F G L O, .j44 D Q F J E I, .j44 D Q F J I L
]
private def sp63 : List (OrigSpec) := [
  .j44 D Q F K E F, .j44 D Q F K I L, .j44 D Q F M I L, .j44 D Q F M I O, .j44 D Q G J E L, .j44 D Q G J I L, .j44 D Q G J I O, .j44 D Q G J L O,
  .j44 D Q G K I L, .j44 D Q G K I O, .j44 D Q G M I J, .j44 D Q G M I K, .j44 D Q G M I L, .j44 D Q G M I O, .j44 D Q G M J L, .j44 D Q G O I L,
  .j44 D Q J K I L, .j44 D Q J K I O, .j44 D Q J M I L, .j44 D Q K M I O, .j44 D Q M O I L, .j35 D Q F G J K, .j35 D Q F J M O, .j44 D R E L I O,
  .j44 D R F G I Q, .j44 D R F I I Q, .j44 D R F J I Q, .j44 D R F M I Q, .j44 D R G J I O, .j44 D R G J I Q, .j44 D R G K I L, .j44 D R G K I O
]
private def sp64 : List (OrigSpec) := [
  .j44 D R G K I Q, .j44 D R G M I L, .j44 D R G M I O, .j44 D R G M I Q, .j44 D R G M J L, .j44 D R G O I L, .j44 D R I Q I J, .j44 D R J K I O,
  .j44 D R J K I Q, .j44 D R J M I L, .j44 D R K M I Q, .j44 D R K O I Q, .j44 D R M O I L, .j35 D R F J M O, .j35 D R G J M O, .j44 E J F G G I,
  .j35 E K F F G J, .j44 E M F G I J, .j44 E M F G I K, .j44 E M F G I L, .j44 E M F G J K, .j44 E M F G J L, .j44 E M F G K L, .j44 E M F I I K,
  .j44 E M F I I L, .j44 E M F J I K, .j44 E M F J J K, .j35 E M F G J K, .j35 E M G G J K, .j35 E M J G J K, .j44 E O F G I J, .j44 E O F G I K
]
private def sp65 : List (OrigSpec) := [
  .j44 E O F G I L, .j44 E O F G J K, .j44 E O F G J L, .j44 E O F G K L, .j44 E O F K I L, .j44 E O F K J L, .j44 E O F M I J, .j44 E O F M I K,
  .j44 E O F M I L, .j44 E O F M J K, .j44 E O F M J L, .j44 E O F M K L, .j44 E O G K I L, .j44 E O G K J L, .j44 E O G M I J, .j44 E O G M I K,
  .j44 E O G M I L, .j44 E O G M J K, .j44 E O G M J L, .j44 E O J K I L, .j44 E O J M I K, .j44 E O J M I L, .j44 E O K M I L, .j44 E O L M I L,
  .j35 E O F G J K, .j35 E O F G J L, .j35 E O F I K M, .j35 E O F J K M, .j44 E Q F G I J, .j44 E Q F G I K, .j44 E Q F G I L, .j44 E Q F G I M
]
private def sp66 : List (OrigSpec) := [
  .j44 E Q F G I O, .j44 E Q F G J K, .j44 E Q F G J L, .j44 E Q F G L O, .j44 E Q F J I L, .j44 E Q F K I L, .j44 E Q F K I O, .j44 E Q F K J L,
  .j44 E Q F K J O, .j44 E Q F K K L, .j44 E Q F K L O, .j44 E Q F L I O, .j44 E Q F M I J, .j44 E Q F M I K, .j44 E Q F M I L, .j44 E Q F M I O,
  .j44 E Q F M J K, .j44 E Q F M J L, .j44 E Q F M J O, .j44 E Q F M L O, .j44 E Q F O G K, .j44 E Q F O G M, .j44 E Q F O I J, .j44 E Q F O I K,
  .j44 E Q F O I L, .j44 E Q F O J K, .j44 E Q F O J L, .j44 E Q G J I L, .j44 E Q G J L O, .j44 E Q G K I L, .j44 E Q G K I O, .j44 E Q G K J L
]
private def sp67 : List (OrigSpec) := [
  .j44 E Q G K J O, .j44 E Q G M I J, .j44 E Q G M I K, .j44 E Q G M I L, .j44 E Q G M I O, .j44 E Q G M J K, .j44 E Q G M J L, .j44 E Q G M J O,
  .j44 E Q G M L O, .j44 E Q G O I K, .j44 E Q G O I L, .j44 E Q G O J K, .j44 E Q G O J L, .j44 E Q G O K L, .j44 E Q J K I L, .j44 E Q J K I O,
  .j44 E Q J K L O, .j44 E Q J M I K, .j44 E Q J M I L, .j44 E Q J M L O, .j44 E Q J O I K, .j44 E Q M O I L, .j35 E Q F G J K, .j35 E Q F G J L,
  .j35 E Q F G M O, .j35 E Q F I K M, .j35 E Q F I K O, .j35 E Q F I L O, .j35 E Q F J K M, .j35 E Q F J K O, .j35 E Q F J L O, .j35 E Q F J M O
]
private def sp68 : List (OrigSpec) := [
  .j35 E Q F K L O, .j35 E Q G I K M, .j35 E Q G I L O, .j35 E Q G J L O, .j35 E Q M J L O, .j44 E R F G I L, .j44 E R F G I O, .j44 E R F G J K,
  .j44 E R F G J L, .j44 E R F G L O, .j44 E R F G L Q, .j44 E R F G O Q, .j44 E R F K I L, .j44 E R F K I O, .j44 E R F K J L, .j44 E R F K L O,
  .j44 E R F M I K, .j44 E R F M I L, .j44 E R F M I O, .j44 E R F M I Q, .j44 E R F M J K, .j44 E R F M J L, .j44 E R F M J O, .j44 E R F M J Q,
  .j44 E R F M K L, .j44 E R F M K O, .j44 E R F M K Q, .j44 E R F M L O, .j44 E R F M O Q, .j44 E R F O I K, .j44 E R F O I L, .j44 E R F O J K
]
private def sp69 : List (OrigSpec) := [
  .j44 E R F O J L, .j44 E R F Q I K, .j44 E R F Q I L, .j44 E R F Q J K, .j44 E R F Q J L, .j44 E R G J I L, .j44 E R G K I L, .j44 E R G K I O,
  .j44 E R G K I Q, .j44 E R G M I K, .j44 E R G M I L, .j44 E R G M I O, .j44 E R G M I Q, .j44 E R G M J K, .j44 E R G M J L, .j44 E R G M J O,
  .j44 E R G M L O, .j44 E R G M L Q, .j44 E R G O I K, .j44 E R G O I L, .j44 E R G O J K, .j44 E R G Q I K, .j44 E R G Q I L, .j44 E R G Q J K,
  .j44 E R J K I L, .j44 E R J K I O, .j44 E R J K I Q, .j44 E R J K L Q, .j44 E R J M I L, .j44 E R J M L O, .j44 E R J M L Q, .j44 E R J O I K
]
private def sp70 : List (OrigSpec) := [
  .j44 E R J O I L, .j44 E R K M I L, .j44 E R K M I O, .j44 E R K M I Q, .j44 E R M O I L, .j44 E R M Q J K, .j35 E R F G K O, .j35 E R F G K Q,
  .j35 E R F G M Q, .j35 E R F G O Q, .j35 E R F I L O, .j35 E R F I L Q, .j35 E R F I O Q, .j35 E R F J K M, .j35 E R F J K O, .j35 E R F J K Q,
  .j35 E R F J L Q, .j35 E R F J M Q, .j35 E R F J O Q, .j35 E R F K L O, .j35 E R F K L Q, .j35 E R F K O Q, .j35 E R G I L O, .j35 E R G I L Q,
  .j35 E R G J M O, .j35 E R M G J Q, .j35 E R M J K O, .j44 E S F G L R, .j44 E S F M M R, .j44 E S J K I O, .j35 E S F G K M, .j35 E S F G K R
]
private def sp71 : List (OrigSpec) := [
  .j35 E S F G M O, .j35 E S F G M R, .j35 E S F G O Q, .j35 E S F G O R, .j35 E S F G Q R, .j35 E S F I K M, .j35 E S F I L Q, .j35 E S F I Q R,
  .j35 E S F J K M, .j35 E S F J K O, .j35 E S F J K Q, .j35 E S F J K R, .j35 E S F K L Q, .j35 E S F K L R, .j35 E S F M Q R, .j35 E S O J K Q,
  .j44 E T F G Q R, .j44 E T K M Q R, .j35 F M G G J K, .j35 F M J G J K, .j35 F M K G J K, .j35 F M L G J K, .j44 F O G K I L, .j44 F O G M I J,
  .j44 F O G M I K, .j44 F O G M I L, .j44 F O G M J K, .j44 F O G M J L, .j44 F O J M I K, .j44 F O J M I L, .j44 F O K M G M, .j44 F O L M J K
]
private def sp72 : List (OrigSpec) := [
  .j35 F O G I K M, .j35 F O G J K M, .j35 F O K J K M, .j35 F O M G J K, .j35 F O M G J L, .j35 F O M G K L, .j35 F O M J K M, .j44 F Q G K I L,
  .j44 F Q G M I K, .j44 F Q G M I L, .j44 F Q G M I O, .j44 F Q G M J K, .j44 F Q G M J L, .j44 F Q G M J O, .j44 F Q G M K O, .j44 F Q G M L O,
  .j44 F Q G O I K, .j44 F Q G O I L, .j44 F Q G O J K, .j44 F Q G O J L, .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J O I K, .j44 F Q K M G O,
  .j44 F Q M O G M, .j44 F Q M O I J, .j44 F Q M O I K, .j44 F Q M O I L, .j44 F Q M O J K, .j44 F Q M O J L, .j35 F Q G G J L, .j35 F Q G G K L
]
private def sp73 : List (OrigSpec) := [
  .j35 F Q G I K M, .j35 F Q G I L O, .j35 F Q G J K M, .j35 F Q G J K O, .j35 F Q G J L O, .j35 F Q G J M O, .j35 F Q G K L O, .j35 F Q M G J K,
  .j35 F Q M G J L, .j35 F Q M G J O, .j35 F Q M G L O, .j35 F Q M J K M, .j35 F Q M J K O, .j35 F Q M J L O, .j35 F Q O G J K, .j35 F Q O G J L,
  .j44 F R G K I O, .j44 F R G K I Q, .j44 F R G M I L, .j44 F R G M I O, .j44 F R G M J K, .j44 F R G M J L, .j44 F R G M J O, .j44 F R G M K Q,
  .j44 F R G M L O, .j44 F R G M L Q, .j44 F R G M O Q, .j44 F R G O I K, .j44 F R G O I L, .j44 F R G O J K, .j44 F R G O J L, .j44 F R G O K L
]
private def sp74 : List (OrigSpec) := [
  .j44 F R G Q I K, .j44 F R G Q I L, .j44 F R G Q J K, .j44 F R G Q J L, .j44 F R G Q K L, .j44 F R J M I K, .j44 F R J M I O, .j44 F R J M L Q,
  .j44 F R M Q I L, .j44 F R M Q J K, .j44 F R M Q J L, .j44 F R O Q G O, .j44 F R O Q J L, .j35 F R G G M Q, .j35 F R G I K M, .j35 F R G I M O,
  .j35 F R G I O Q, .j35 F R G J K M, .j35 F R G J K O, .j35 F R G J K Q, .j35 F R G J L O, .j35 F R G J L Q, .j35 F R G J M O, .j35 F R G J M Q,
  .j35 F R G J O Q, .j35 F R G K L O, .j35 F R G K L Q, .j35 F R G K O Q, .j35 F R G M O Q, .j35 F R M G J K, .j35 F R M G J L, .j35 F R M G J O
]
private def sp75 : List (OrigSpec) := [
  .j35 F R M G J Q, .j35 F R M G K Q, .j35 F R M G L Q, .j35 F R M G O Q, .j35 F R M I L O, .j35 F R M I O Q, .j35 F R M J K M, .j35 F R M J K O,
  .j35 F R M J K Q, .j35 F R M J L Q, .j35 F R M J O Q, .j35 F R M K L O, .j35 F R M K L Q, .j35 F R M K O Q, .j35 F R O G J K, .j35 F R O G M Q,
  .j35 F R O J K M, .j35 F R O J K Q, .j35 F R Q G J K, .j35 F R Q G J L, .j35 F R Q G K O, .j35 F R Q G M O, .j35 F R Q I M O, .j35 F R Q J K M,
  .j35 F R Q J K O, .j35 F R Q J K Q, .j35 F R Q J M O, .j44 F S G M J K, .j44 F S G M J R, .j44 F S G R I L, .j44 F S G R M Q, .j44 F S K M O Q
]
private def sp76 : List (OrigSpec) := [
  .j44 F S Q R G M, .j44 F S Q R G Q, .j44 F S Q R J O, .j44 F S Q R K O, .j44 F S Q R K Q, .j35 F S G I K M, .j35 F S G I M O, .j35 F S G I O R,
  .j35 F S G J K M, .j35 F S G J K O, .j35 F S G J K Q, .j35 F S G J K R, .j35 F S G J L R, .j35 F S G J M O, .j35 F S G J M Q, .j35 F S G J M R,
  .j35 F S G K L Q, .j35 F S G K L R, .j35 F S G K O R, .j35 F S G K Q R, .j35 F S G M O Q, .j35 F S G M O R, .j35 F S G M Q R, .j35 F S G O Q R,
  .j35 F S M G J Q, .j35 F S M G J R, .j35 F S M G K Q, .j35 F S M G K R, .j35 F S M G O Q, .j35 F S M G O R, .j35 F S M I K M, .j35 F S M J K M
]
private def sp77 : List (OrigSpec) := [
  .j35 F S M J K Q, .j35 F S M J O R, .j35 F S M K O Q, .j35 F S M K O R, .j35 F S M K Q R, .j35 F S M O Q R, .j35 F S O G J R, .j35 F S O G K R,
  .j35 F S O G M O, .j35 F S O G M Q, .j35 F S O G M R, .j35 F S O J M R, .j35 F S O K Q R, .j35 F S O M Q R, .j35 F S Q G K M, .j35 F S Q G K R,
  .j35 F S Q G M O, .j35 F S Q G M Q, .j35 F S Q G M R, .j35 F S Q G Q R, .j35 F S Q J K M, .j35 F S Q J K O, .j35 F S Q J K Q, .j35 F S Q K O R,
  .j35 F S Q K Q R, .j35 F S Q M O R, .j35 F S R G J L, .j35 F S R G K O, .j35 F S R G K Q, .j35 F S R G K R, .j35 F S R G M O, .j35 F S R G M Q
]
private def sp78 : List (OrigSpec) := [
  .j35 F S R G M R, .j35 F S R G O Q, .j35 F S R G Q R, .j35 F S R I L Q, .j35 F S R J K M, .j35 F S R M O Q, .j44 F T G O J K, .j44 F T M O R S,
  .j44 F T M S R S, .j44 F T Q R R S, .j44 F T R S K O, .j35 F T G G Q R, .j35 F T G I K M, .j35 F T G J K M, .j35 F T G J K O, .j35 F T G J M O,
  .j35 F T G J M Q, .j35 F T G J M R, .j35 F T G J M S, .j35 F T G J Q R, .j35 F T G K Q R, .j35 F T G K Q S, .j35 F T G M O Q, .j35 F T G M O R,
  .j35 F T G M O S, .j35 F T G M Q R, .j35 F T G M Q S, .j35 F T G M R S, .j35 F T G O Q R, .j35 F T G O Q S, .j35 F T G O R S, .j35 F T G Q R S
]
private def sp79 : List (OrigSpec) := [
  .j35 F T J O Q S, .j35 F T K M Q R, .j35 F T M G K M, .j35 F T M G M O, .j35 F T M G O Q, .j35 F T M G Q R, .j35 F T M J K M, .j35 F T M J Q R,
  .j35 F T M K Q R, .j35 F T M K Q S, .j35 F T M K R S, .j35 F T M O Q R, .j35 F T M O Q S, .j35 F T M O R S, .j35 F T M Q R S, .j35 F T O G O S,
  .j35 F T O M Q R, .j35 F T O M Q S, .j35 F T O M R S, .j35 F T Q G K M, .j35 F T Q G M O, .j35 F T Q G M Q, .j35 F T Q G M S, .j35 F T Q G Q R,
  .j35 F T Q J K M, .j35 F T Q J M R, .j35 F T Q J Q R, .j35 F T Q M O R, .j35 F T Q M O S, .j35 F T Q M R S, .j35 F T Q O R S, .j35 F T R G M O
]
private def sp80 : List (OrigSpec) := [
  .j35 F T R G M Q, .j35 F T R G R S, .j35 F T R J K M, .j35 F T R K Q S, .j35 F T R M O Q, .j35 F T R M O S, .j35 F T R M Q S, .j35 F T R M R S,
  .j35 F T R O Q S, .j35 F T R O R S, .j35 F T S G K M, .j35 F T S G M O, .j35 F T S G M Q, .j35 F T S G M R, .j35 F T S G M S, .j35 F T S G Q R,
  .j35 F T S J K M, .j35 F T S K O Q, .j35 F T S M O Q, .j35 F T S M O R, .j35 F T S M Q R, .j35 F T S O Q R, .j44 G O K M J K, .j44 G O L M J K,
  .j35 G O K J K M, .j35 G O M J K M, .j44 G Q K O J L, .j44 G Q M O I J, .j44 G Q M O I K, .j44 G Q M O I L, .j44 G Q M O J K, .j44 G Q M O J L
]
private def sp81 : List (OrigSpec) := [
  .j44 G Q M O K L, .j35 G Q J I L O, .j35 G Q K I L O, .j35 G Q K J K M, .j35 G Q K J L O, .j35 G Q M I L O, .j35 G Q M J K M, .j35 G Q M J K O,
  .j35 G Q M J L O, .j35 G Q M K L O, .j35 G Q O J K M, .j44 G R K O I Q, .j44 G R K O J Q, .j44 G R K Q I L, .j44 G R K Q I O, .j44 G R K Q J L,
  .j44 G R L O O Q, .j44 G R M O I L, .j44 G R M O I Q, .j44 G R M O J K, .j44 G R M O J L, .j44 G R M O K L, .j44 G R M Q I L, .j44 G R M Q J K,
  .j44 G R M Q J L, .j44 G R M Q K L, .j44 G R O Q I L, .j44 G R O Q J L, .j35 G R K J L O, .j35 G R M I K Q, .j35 G R M I L O, .j35 G R M I L Q
]
private def sp82 : List (OrigSpec) := [
  .j35 G R M I O Q, .j35 G R M J K M, .j35 G R M J K O, .j35 G R M J K Q, .j35 G R M J L O, .j35 G R M J L Q, .j35 G R M J O Q, .j35 G R M K L O,
  .j35 G R M K L Q, .j35 G R M K O Q, .j35 G R O J K M, .j35 G R O J K Q, .j35 G R O J L Q, .j35 G R O K L Q, .j35 G R Q J K M, .j35 G R Q J K O,
  .j35 G R Q J L M, .j35 G R Q J L O, .j35 G R Q K L O, .j44 G S K R J O, .j44 G S M Q J L, .j44 G S M Q K L, .j44 G S M R I L, .j44 G S M R J L,
  .j44 G S M R K L, .j44 G S O Q J L, .j44 G S O R I L, .j44 G S O R J L, .j44 G S O R K L, .j44 G S O R M Q, .j44 G S Q R I L, .j44 G S Q R I O
]
private def sp83 : List (OrigSpec) := [
  .j44 G S Q R J L, .j44 G S Q R K L, .j44 G S Q R M O, .j35 G S M I O Q, .j35 G S M I O R, .j35 G S M J L O, .j35 G S M J L Q, .j35 G S M J L R,
  .j35 G S M J O R, .j35 G S M K L R, .j35 G S M K O Q, .j35 G S M K O R, .j35 G S M O Q R, .j35 G S O I Q R, .j35 G S O J K M, .j35 G S O J L R,
  .j35 G S O K L R, .j35 G S O K Q R, .j35 G S O M Q R, .j35 G S Q J L R, .j35 G S Q K L R, .j35 G S Q K O R, .j35 G S Q M O R, .j35 G S R I O Q,
  .j35 G S R J K M, .j35 G S R J K O, .j35 G S R J L O, .j35 G S R J L Q, .j35 G S R K L O, .j35 G S R K L Q, .j35 G S R K O Q, .j35 G S R M O Q
]
private def sp84 : List (OrigSpec) := [
  .j44 G T M Q I L, .j44 G T M S I L, .j44 G T Q S I L, .j44 G T Q S K L, .j44 G T R S I L, .j44 G T R S K L, .j35 G T M I Q R, .j35 G T M J K M,
  .j35 G T M J Q R, .j35 G T M K Q S, .j35 G T M O R S, .j35 G T M Q R S, .j35 G T O J Q R, .j35 G T O M Q R, .j35 G T O M Q S, .j35 G T O M R S,
  .j35 G T Q M R S, .j35 G T R K Q S, .j35 G T R M Q S, .j35 G T S K O Q, .j35 G T S M O Q, .j35 G T S M Q R, .j44 I Q J K L O, .j44 I Q J K M O,
  .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K O Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q
]
private def sp85 : List (OrigSpec) := [
  .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M O Q, .j44 I R K O L Q, .j44 I S J K O R, .j44 I S J M O R, .j44 I S J Q Q R, .j44 I S K M O R,
  .j44 I S O Q K O, .j44 I T J K Q R, .j44 I T K M Q R, .j44 I T K M Q S, .j44 I T K R Q S, .j44 J Q M O K M, .j44 J R M O L Q, .j44 J R M Q L O,
  .j44 J S M R L O, .j44 J S Q R K M, .j35 J S M L O R, .j44 J T M O Q R, .j44 K Q M O L O, .j44 K R M O L Q, .j44 K R M O O Q, .j44 K R M Q L O,
  .j44 K R O Q L O, .j44 K R O Q L Q, .j35 K R M L O Q, .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M O O Q, .j44 K S M O O R, .j44 K S M O Q R
]
private def sp86 : List (OrigSpec) := [
  .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M Q Q R, .j44 K S M R L O, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S O Q L R,
  .j44 K S O R L Q, .j44 K S Q R L O, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j35 K S Q L O R, .j35 K S R L O Q,
  .j44 K T M O L Q, .j44 K T M O L S, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q L S, .j44 K T M Q O R, .j44 K T M Q O S,
  .j44 K T M Q Q S, .j44 K T M Q R S, .j44 K T M R L Q, .j44 K T M R L S, .j44 K T M R O Q, .j44 K T M R Q S, .j44 K T M R R S, .j44 K T M S L O
]
private def sp87 : List (OrigSpec) := [
  .j44 K T M S L Q, .j44 K T M S O Q, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q L S, .j44 K T O Q R S, .j44 K T O R L Q,
  .j44 K T O R L S, .j44 K T O R Q S, .j44 K T O S L Q, .j44 K T O S L R, .j44 K T O S Q R, .j44 K T Q R L O, .j44 K T Q R L S, .j44 K T Q R O S,
  .j44 K T Q R R S, .j44 K T Q S L O, .j44 K T Q S L R, .j44 K T Q S O R, .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S O Q, .j35 K T M L O Q,
  .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q R, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S, .j35 K T O L Q R
]
private def sp88 : List (OrigSpec) := [
  .j44 L S M O Q R, .j44 L T M O Q R, .j44 L T M O Q S, .j44 L T M O R S, .j44 L T R S O R, .j44 M T Q R O S, .j44 M T Q R R S, .j44 M T Q S O R,
  .j44 M T Q S R S, .j44 M T R S O Q, .j44 M T R S O R, .j44 M T R S Q R, .j35 M T Q O R S, .j35 M T R O Q S, .j35 M T R O R S, .j35 M T S O Q R,
  .j35 M T S O Q S, .j35 M T S O R S, .j44 O T Q S R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15)))) (.node (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18))) (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21)))))) (.node (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26)))) (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))) (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40))) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))))))) (.node (.node (.node (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.node (.leaf sp47) (.leaf sp48)))) (.node (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51))) (.node (.leaf sp52) (.node (.leaf sp53) (.leaf sp54))))) (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.node (.leaf sp58) (.leaf sp59)))) (.node (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62))) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))) (.node (.node (.node (.node (.leaf sp66) (.leaf sp67)) (.node (.leaf sp68) (.node (.leaf sp69) (.leaf sp70)))) (.node (.node (.leaf sp71) (.node (.leaf sp72) (.leaf sp73))) (.node (.leaf sp74) (.node (.leaf sp75) (.leaf sp76))))) (.node (.node (.node (.leaf sp77) (.node (.leaf sp78) (.leaf sp79))) (.node (.leaf sp80) (.node (.leaf sp81) (.leaf sp82)))) (.node (.node (.leaf sp83) (.node (.leaf sp84) (.leaf sp85))) (.node (.leaf sp86) (.node (.leaf sp87) (.leaf sp88)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,N O Q R,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k E M L,k F G R,k I A K,k I J M,k O B Q,k J G K,k I K L,k E L O,k L K O,k L S L,k L S Q,k L T K,k G B I,k G A R,k G B G,k G D A,k E K F,k K E D,k F B F,k I J B,k I L M,k B G J,k E I T,k E K T,k I D O,k O A K]), ([N D E I,N F Q R,P Q R S,P R S T,P F J K,P B F J,P B F G,N E F G,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k D O R,k E B J,k B R T,k E I L,k G L F,k G O E,k G O I,k B R S,k O A M,k E B E,k F A A,k J L G,k I A M,k F D A,k M F D,k K B S,k G M J,k M S G,k F A E,k J O O,k F O G,k I S G,k I S J,k K M T,k I O M,k E B T]),
  ([N E F G,N E I L,P R S T,P B F J,P B F G,P Q R S,N E G J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A Q K,k B R T,k E M L,k E T L,k G L F,k A E J,k E K F,k A T M,k B R S,k E I R,k E J A,k G G M,k G O E,k G O I,k I L O,k O A I,k O A M,k E E Q,k E Q F,k F A A,k A I E,k J K L,k J L G,k G Q S,k G T Q,k I A M,k O D A,k E J Q,k F D A,k I T J,k J O T,k G E Q,k J O R,k D R K,k F O G,k I O I,k I S I]), ([P D E I,N F G Q,P R S T,P Q R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B R T,k E F Q,k E M L,k E R T,k B L K,k B R S,k A K R,k G E L,k I T J,k G A S,k G F E,k A I R,k G R A,k G R E,k E J S,k A S Q,k O A M,k E M B,k E O S,k A J G,k J L K,k G T Q,k I A M,k L F Q,k F B B,k F D A,k G S B,k G E Q,k M S G,k E M S]),
  ([N E I L,P B F J,P Q R S,P R S T,P B F G,N E G J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O D B,k G A K,k G A M,k O D D,k D O R,k I M T,k F L M,k I T I,k E K F,k G O E,k G O I,k J E F,k O A M,k F A A,k J K L,k L B J,k F M L,k F M D,k L F S,k M S G,k F A E]), ([N I L O,P F J K,P B F J,P R S T,N O Q R,N L O R],[k A A A,k A A B,k A A K,k F E D,k F E G,k E T K,k G O I,k D D T,k O A L,k G O J,k E T R]),
  ([P K R S,P F J K,N F G J,P M O Q,P R S T,P B F J,P F K O],[k A A A,k A A B,k A A K,k A A M,k A A O,k D G D,k A I D,k B R T,k E T L,k G O I,k J E F,k D G B,k G Q E,k O A I,k G O Q,k B I J,k F A O,k E T R,k D D G,k G O J,k J I B,k D F Q,k M T D,k I A L,k G T B,k E R L,k M F A,k G A K,k E I R]), ([P F J K,N K M Q,P B F G,P Q R S,P R S T,P B F J,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A A E,k B F S,k B R T,k E T J,k B G I,k G L F,k G O I,k A E J,k F G R,k G A T,k B R S,k B G G,k O A M,k A E T,k A Q I,k A T R,k G B I,k F A A,k G I D,k J K B,k J K L,k J L G,k G Q S,k G T Q,k I A M,k F D A,k M Q E,k O D F,k K E A,k O D G,k F A E,k J O O,k L F S,k M F E,k F O G,k G A M,k K B S,k G M B,k K E Q,k G E A,k A K L,k D O M,k E B T,k I S G,k K M T]),
  ([N K M Q,P E I L,P R S T,P Q R S,P B F G,P B F J],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A E,k O D I,k B R T,k E R T,k E T J,k B L K,k F G R,k E E J,k E K F,k B R S,k G A S,k A K F,k G B B,k I T I,k E J S,k G F E,k G R E,k G R O,k O A M,k L A K,k E O S,k F D F,k J L K,k G R F,k I A M,k E O Q,k K E T,k M Q E,k O A L,k F E G]), ([P B F J,P B F G,P Q R S,P R S T,N E G J],[k A A B,k A A J,k A A K,k A A M,k A A O,k O D E,k O D J,k G O E,k G R A,k E K F,k I T I]),
  ([N M O R,N E F G,P M O Q,P E I L,P B F G,P J L R],[k A A I,k A A J,k A A K,k F D S,k G L F,k K B T,k E I R,k G M B,k M F A]), ([P K M Q,P E I L,P Q R S,P R S T,P B F G,P F I M,P B J K,P F J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A A E,k B R T,k E M L,k E T J,k E T L,k E T M,k B G I,k B L K,k D B T,k I A A,k I B K,k J K F,k J K M,k L D S,k M E D,k F G R,k B L J,k D B S,k A S O,k G Q S,k G T Q,k G A M,k G L L,k E J D,k I M A,k M G S,k F A O,k O D L,k L K D,k L K I,k O B K,k F E G,k M I K,k D A E,k K D Q,k K F B,k K B T,k J O M,k G F J,k G M B,k F O G,k E B T,k K E Q,k K K K,k G E A,k I S G,k D O M]),
  ([P J L R,P M O R,P R S T,P Q R S,P E I L,P I L O,N K M Q,P B F G,P F G M,P F J L,P G J L,P F G O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A E,k A G R,k G M D,k G L J,k A G S,k E S R,k A E J,k G A K,k L G K,k M F J,k K E Q,k A E T,k A F Q,k K B O,k A I M,k J L F,k G I D,k G Q S,k I A M,k L G I,k M F F,k G B R,k G E A,k G K G,k K E F,k A K L,k D O M,k M S G,k J O Q,k E B T,k F A E,k F O G,k K M T,k I S G]), ([P L R S,N E F G,P B F G,P R S T],[k A A A,k A A B,k A A J,k A A K,k E T L,k B L K,k I M A,k O A I,k B L J,k E J D,k G L Q]),
  ([P I L O,N E F G,P E I L,P R S T,P Q R S,N K M Q,P B F G,P F J L],[k A A A,k A A B,k A A I,k A A J,k A A K,k K D Q,k A A E,k O D Q,k B R T,k D A G,k G L F,k F G R,k F A O,k K B T,k E I R,k O D L,k O D O]), ([N F G M,N E F G,P R S T,N L M Q,P F J L,P E I L,P Q R S],[k E J J,k K B T,k I M L,k F E A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P M Q R,N E F G,P R S T,P B F G,P Q R S,P L O Q],[k A A A,k A A B,k A A J,k A A K,k O D Q,k I A M,k I M L,k B R T,k E T J,k B L K,k G L F,k F A O,k M E G,k B L J,k E I R,k E J D,k G L Q,k J L E,k O A M,k M E O]), ([N E F G,N K M Q,P B F G,P R S T,P Q R S,P F J L,P E I L],[k A A A,k A A B,k A A I,k A A J,k A A K,k O D Q,k A A E,k O D R,k B R T,k E T J,k E T K,k G L F,k F G R,k F E D,k F A O,k D D R,k E I R,k O D T,k O D L,k O D S,k M F F,k M Q E,k G M J,k F E G,k O B K]),
  ([P E I L,N A B E,P Q R S,P R S T,P F J L,P F J K,P F J M,P B F G,P F I M,P B J K],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A E,k O D M,k B R T,k E T J,k E T K,k E T L,k F G R,k O E A,k I M R,k G A K,k G A M,k G A R,k F A K,k L E B,k L R L,k L S O,k L B K,k O A I,k I M L,k F A O,k M Q E,k L F T,k D D J,k G T Q,k L E A,k A J O,k J K G,k F E D,k K O A,k K F B,k D M D,k J D G,k J E D,k E B T]), ([N A B F,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B R T,k E A J,k E M L,k D M F,k A E J,k B R S,k A E I,k A B D,k A F O,k G J T,k O D K,k A B O,k A I A,k D M M,k D M O,k D M Q,k I O E,k I T F,k D O K,k D M J,k D M K,k D R K,k O E B,k A T L,k D O R,k D R L,k D M D,k I O B,k E B T,k G K O,k G K S,k O A M,k F A A,k J J T,k J K K,k J L A,k G Q S,k G T Q,k I A M,k L F R,k F D A,k F O K,k E I L,k K B S,k M F D,k G M J,k M S G,k F A E,k J O L,k K M T,k F O G,k I S G]),
  ([P F G M,P B F G,P A B F,N E F G,P Q R S,P R S T],[k A A A,k A A B,k A A J,k F J Q,k F J T,k O D Q,k B R T,k F J K,k M L J,k F A O,k E I R,k E J Q,k M F F,k I S O,k G A I]), ([P B F G,N E F G,P A B F,P Q R S,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A B K,k O E E,k B R T,k E M L,k F J K,k F L M,k E J J,k E J K,k B R S,k A Q M,k I T J,k I M L,k E K F,k E B E,k K B S,k F D A,k L D S,k F K D,k F K F,k M G M,k M L Q,k F D D]),
  ([N F G M,N B F G,N E F G],[k A A B,k A A J,k A A K,k A A M,k K D A,k K T S,k E B T,k I T B]), ([N E I L,P D I L,N D E I],[k A K T,k A L A]),
  ([N J L O,N F Q T,P R S T,N E F M,P J L R,N K M R,N A E J],[k A A A,k A A B,k D R Q,k B R T,k E T J,k K M B,k F A I,k M A L,k M R A]), ([P E J L,P G J L,P B D G,N B Q R,P E I L,P D I L,N D G K,N F Q T,P F G M,N F Q R,N L O R,P A B F,P M O Q,P R S T,N E F M,P J L O,N E F O,P J L R],[k A A A,k A A B,k A A J,k A A K,k K E I,k K M B,k K M Q,k B R T,k E T M,k I K D,k F K L,k M A L,k M A M,k A G R,k F E G,k F G D,k J R L,k L K B,k M A J,k J R R,k J O K,k M I E,k M I F,k F A R,k D T J,k M T F,k L K A]),
  ([N M R S,P D I L,P F G M,N F Q R,N L O R,N F Q T,P R S T,N E F O,P E J K,P B D G,N B Q R,P G J L,P J L S,N K M S],[k A A A,k A A K,k M I E,k D F B,k K F J,k J O K,k F A E,k K M O,k M A M,k F E G,k F G D,k J R R,k L K B]), ([P K M Q,P J L R,P R S T,N E F M,P F G M,N E F O,N G Q R,P Q R S,P Q S T,N B F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A R B,k A A E,k O E D,k E F Q,k B L K,k G R A,k I A S,k I D K,k I K I,k M G M,k I S S,k A A D,k D R B,k F G R,k B L J,k A G F,k D T F,k I T B,k I T D,k D L B,k I K D,k E A A,k E B T,k D L F,k G I F,k F S I,k K K K,k O E I,k F S B,k F S E,k G D J,k J J J,k L Q A,k O E J,k A D A,k M G R,k F O G,k O E K,k A L I,k D R T,k A L G,k O E L,k D L K,k M A L,k G J M,k K M A,k E I D,k M S A,k M A A,k M F A,k B J E,k O B K,k K E F,k F E G]),
  ([N F Q T,P M R S,N K M Q,P R S T,N B F G,P G M Q,P F G M,P Q R T],[k A A A,k A A B,k A A J,k A A M,k A A O,k M A L,k B E G,k M A B,k B E E,k M S G,k G B R,k F A E,k K M A,k L I L,k E B T,k I T B]), ([P I L O,P F G J,P R S T,P K R S,P M O Q,P F G M,P D I L,N D J K,N D G M],[k A A J,k J S A,k J R R,k I D Q,k I G G,k M T D]),
  ([P F G J,P K R S,N O Q R,N L O R,P R S T,P F G M,P D I L,N D J K,N D G M],[k A A A,k A A B,k A A I,k A A J,k A A K,k B R T,k F G R,k I D O,k B R S,k O E Q,k B T I,k F E G,k F D F,k O A L,k I D Q,k E G T]), ([N I L O,P E J K,N E F Q,N K M Q,N M Q S,N O Q R,N L O R],[k A A A,k A A B,k F E D,k F E G,k E T K,k M Q S,k D D T,k E T R,k K K L])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P K R S,P I L O,P R S T,N B F G,P F G M,N O Q R,N L O R,P D I L,N D J K,N E F Q,P G M Q,N K M Q],[k A A B,k A A I,k A A J,k A A M,k A A O,k J S A,k M S G,k F G R,k A M R,k A A D,k D L D,k G J B,k J R R,k O E Q,k I G G,k I T B,k M T D,k E B T,k K K L]), ([P J K R,N F Q R,N E F Q,N B F G],[k A A B,k A A J,k A A M,k K M T,k L J S,k E B T,k I T B]),
  ([N F G J,P K R S,N K M Q,N M Q S,N O Q R,N L O R,P R S T,N B F G,P F G M,N E F Q,N D J K,P G M Q],[k A A A,k A A B,k A A M,k A A O,k E F Q,k I T B,k A A D,k I T D,k E B T,k D L F,k O E S,k O E T]), ([P K R S,N E F Q,N O Q R,P R S T,P F G M,N K M Q,N M Q S,N B F G,N M Q R,P G M Q,N G M R,P J L R,P A B F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k M S G,k B E G,k E F Q,k E T J,k B L K,k I S S,k A A D,k B E E,k M Q E,k A K D,k F K T,k A L S,k D L A,k G J B,k K B A,k D L K,k J B Q,k O F B,k I E T,k O E R,k F B B,k D L F,k J B L]),
  ([P B D I,N G M R,P E I K,N K R S,N B F Q,P G M Q,N B F M,P I K M,N E G J],[k A A A,k A A B,k J B M,k E F Q,k E G D,k I T A,k K O G,k J J S]), ([P E J K,N E F Q,N D G M,P D I L,P J K R,N G M R,N K M Q,N M Q S,N O Q R,N L O R],[k A A I,k K O L,k O E S,k F G R,k J R R,k K K F]),
  ([P M R S,N K M Q,N B F G,P R S T,N M Q S,P G M Q,P Q R S,P F G M,P J L R,P A B F,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D J A,k E R A,k F D B,k M Q T,k A A E,k B E G,k I G Q,k O E O,k B R T,k E T I,k E T J,k B L K,k I S S,k A A D,k F A A,k F G R,k B E E,k G D J,k B R S,k B B A,k M Q E,k A K D,k K K D,k O F D,k E B E,k A L S,k F A E,k D L A,k O F A,k B J J,k F L I,k F L A,k J J M,k J B F,k O F E,k D L F,k A K T,k O F F,k E B T,k I T B,k J B D,k I E L,k E Q L,k E Q J,k K F B,k I E T,k F E G,k O B K]), ([N E J K,N L O R,P I K M,N M R S,N K R S,N J Q R,P J K Q,P A B F,P F M Q,P Q R S,P R S T,N B F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k E O T,k I J Q,k A A E,k B R T,k D S S,k E B T,k A S Q,k B L S,k B L K,k I S S,k A A D,k F G R,k B R S,k A E Q,k I T B,k A S R,k E B E,k B B T,k I E L,k L J S,k A K O,k I I A,k F L I,k F T K,k A I K,k J J K,k J J Q,k J B D,k K Q B,k D R A,k E Q K,k E Q L,k E G D,k D I S,k I S L,k J B M,k F E G,k D L F,k J S B]),
  ([P F Q R,P I L O,P I K M,P D I L,P E G Q,P B D G,P G M Q,P Q R S,P R S T],[k A A I,k A A M,k G Q S,k I B J,k A A E,k D A G,k J J K,k J J M,k F G R,k J Q K,k J R R,k K K F]), ([N F Q R,P D I L,N M R S,P F G M,P R S T,N K M S,P Q R S,N K M Q,P A B F,P G M Q,N B F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k D F B,k D J B,k A A E,k B E G,k B O K,k I G L,k B R T,k E T J,k E T M,k I S S,k A A D,k D F R,k F A E,k F D B,k F G R,k B E E,k B L Q,k M Q E,k A K D,k F A B,k L J S,k O F A,k B I T,k I L O,k A L S,k D T F,k G D J,k J J J,k G D B,k O F I,k D L A,k M A B,k A D A,k M S B,k F O G,k F A R,k O E L]),
  ([P D I L,N K M Q,N M Q S,P G M Q,P Q R S,P R S T,N M R S,P F G M,N K M S,P A B F,N B F G],[k A A A,k A A B,k A A J,k A A M,k A A O,k F D B,k B O K,k D J E,k M Q T,k A A E,k B E G,k D F B,k O F K,k E T J,k A A D,k B L Q,k F A A,k B E E,k I I A,k F A E,k G D G,k I A R,k M Q E,k I L O,k K A B,k O F I,k D L B,k K Q E,k O E S,k O F J]), ([P J L R,P G M Q,P R S T,N B F G,P Q R S,P F G M,P Q R T,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k I M L,k A A E,k B E G,k I G O,k O E D,k B R T,k E F Q,k E T J,k B L K,k A A D,k F G R,k B E E,k I I A,k B R S,k B M L,k B I T,k G B R,k M G M,k I L O,k G D B,k K D J,k D E Q,k O E M,k F A A,k D E T,k F D A,k M Q E,k O F G,k D F B,k O F L,k F A E,k O F I,k D L F,k K Q E,k K R B,k I T A,k I T D,k A G A,k L J S,k A G B,k F L I,k F T K,k A I J,k J J T,k I S K,k J B M,k I O A,k D Q K]),
  ([P G M Q,N B F G,P R S T,P Q R S,P F G M,P Q R T,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k I G O,k O F M,k B R T,k E T L,k B L K,k F A O,k B L J,k I M A,k M Q R,k O A I,k D T J,k I D K,k L T T,k I T B,k G D J,k E B T,k K K K]), ([N M Q S,P G J L,N G M Q,P Q R S],[k A A A,k A A B,k A A J,k A A K,k D J E,k B R T,k E T L,k M E D,k M F F,k M Q R,k F A O]),
  ([N J L R,P G J L,N G M Q,P Q R S,P R S T,P D I L,P F J K,P B D G,N E F G,N O Q S,N D E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A E,k E D F,k B R T,k D B L,k E T J,k E T K,k E T L,k B L K,k M E D,k F A O,k F A E,k I M R,k B L J,k I M A,k M R E,k O A I,k F A K,k E J D,k M E E,k G I J,k L T D,k M A F,k I G D,k E T R,k G D A,k G D J,k B O T,k K G R,k J R L,k I J Q,k F E D,k M Q E,k K K M,k F A G]), ([P I L O,P G O Q,P R S T,N E F Q,N B F G,N G M Q,P Q R S,P E I L,N F M O,N E F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k D T O,k K E F,k K D Q,k B L K,k M E D,k A S J,k G D A,k B B O,k L D E,k L T A,k L T M,k G B B,k G B I,k O F A,k E K F,k K E A,k F A E,k L T I,k M T D,k B I J,k L E K,k E T R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P G J L,N E F Q,P R S T,P Q R S,N D E J,N G M Q,N B F G,N E F G,P D I L,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A E,k B R T,k E T K,k A Q J,k F G S,k I S S,k A K F,k A A D,k I M R,k A Q I,k O E I,k E E J,k F A K,k A K K,k D L A,k O F R,k M F F,k M F J,k I J Q,k B J B,k O F S,k F E D,k M E F,k E D D,k K G R,k K O A,k G D A,k L T M]), ([P E F Q,N E F G,P R S T,N G M Q,P Q R S,P F J K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E J J,k D K S,k B R T,k E T L,k M E D,k G D J,k J K O,k J K Q,k D K Q,k M A F,k I A G,k I A M,k O E D,k O A I,k F A A,k M F E,k O E E,k F A O,k F A E,k M F F,k M S G,k D T F,k B J R,k L E E,k B J S]),
  ([N G J L,P E G M,P M Q T,P A B F,P J K Q,N E G J,N E F G],[k A A J,k A A M,k E A O,k E I R,k J B B,k L E E,k F K T]), ([N M Q R,P M Q T,N G M Q,N O Q S,N E F K,N O Q R,P R S T,P A B F,N E F G,N E F Q,P M S T,N D E I,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E F L,k E M I,k D E Q,k B R T,k E T J,k E T L,k E I L,k I K I,k A K D,k A A D,k F A A,k M F D,k M Q E,k A L S,k K K D,k E B J,k F A G,k D L A,k O G B,k G J E,k M E F,k M F F,k M J B,k F E D,k F A O,k K E A,k D G T,k M R E,k I J I,k M E E,k E T R]),
  ([P G J L,N F M Q,P Q R S,N G M Q,N B F G,N E F G,N O Q S,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k D T O,k B R T,k E F Q,k E T K,k B L K,k A A D,k I M R,k B B O,k F A K,k G B B,k L E F,k E K F,k I T B,k I T D,k O G A,k D L F,k O F T]), ([N F M Q,N E F G,P R S T,P Q R S,N G M Q,N B F G,N O Q S],[k A A A,k A A J,k A A K,k O G E,k D T F,k I D O,k L E E,k O A M,k F A A]),
  ([N E F G,P Q R S,P R S T,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A E,k O E D,k B L K,k O B T,k O E F,k B L J,k I S S,k O E G,k B B O,k B D E,k O F O,k G B B,k G B I,k M E D,k O G F,k E K F,k I J Q,k O G A,k D E R,k M F E,k F A E,k M S G,k D J G,k O G D]), ([P M Q T,P B D J,N F G Q,P F J K,N F G T,N M Q S,N E F Q,N O Q R,N F Q R,N M Q R,P R S T,P A B G,P G M Q,P A B F,P F M Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k F M D,k F K T,k E F Q,k E T J,k F G R,k B G I,k I I J,k A E J,k A A D,k J D S,k L R Q,k M Q E,k G I A,k E Q L,k F B B,k J B D,k J B L,k E B T,k D L F,k K M T,k O E S,k E I D,k J R F,k J S A,k L S D,k K K L,k M T D]),
  ([P B D J,N E F Q,P A B F,P F M Q,P Q R S,P R S T,N F G Q,P F J K,N F G T,N M Q S,P A B G,P G M Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k I J Q,k A A E,k O D D,k L S O,k B R T,k E T J,k B G I,k L D S,k A A D,k F G R,k O G I,k B R S,k F D A,k M Q E,k M Q T,k L E B,k M S G,k E B E,k F A A,k F A E,k K M R,k K M T,k L F S,k E G D,k E B T,k F M L,k G A B,k A J O,k J K I,k J D G,k J D Q,k D R A,k E Q J,k E Q L,k D L F,k O B K,k I S M,k F E G,k J S B]), ([N E F Q,P F M Q,P A B F,P Q R S,P R S T,N F G Q,P F J K,N F G T,N M Q S,P A B G,P G M Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k L S O,k O G J,k B R T,k E T L,k L D S,k A A D,k A E S,k M Q R,k D L K,k F A O,k K O A,k A L G,k A L I]),
  ([P F M Q,N F G Q,P R S T,P F J K,P Q R S,N F G T,P A B G,P G M Q,P Q S T],[k A A A,k A A K,k A A M,k A A O,k L S I,k O E D,k L D S,k O G K,k G D J,k J K G,k F M L,k L F S,k F A E,k M S G,k B J R,k B J S]), ([P Q R S,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O E D,k O G G,k A K B,k G A K,k G A M,k G A R,k I S R,k G D O,k A B K,k O D K,k E A A,k L D S,k L R L,k O A M,k F A A,k L B J,k I M L,k O G L,k E L J,k L G G,k J D E,k F A E,k F M D,k M S G]),
  ([N F G T,N F G M,P Q R T,N Q R S,N B G M,N D F K,P F J M,P K Q R,P J Q R,P G O T],[k A A A,k A A B,k A A K,k A A M,k A A O,k L S A,k L R T,k B F J,k E F Q,k E T K,k A E J,k G B B,k A A D,k A M Q,k J S Q,k J D K,k E K F,k A M L,k A S B,k J E F,k L A R,k L R L,k D L L,k J I O,k M R S,k O A F,k J D S,k E D S,k L R O,k E I K,k F E K,k K T R,k J I R,k J S O,k J D I,k D L O,k D L F,k J S G,k J D O,k F I I,k F A S,k O A J,k I M I,k E G S,k L A I]), ([P G M Q,N F M Q,N Q R S,P Q R T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B E E,k E S K,k B R T,k E M L,k E T K,k B L K,k A E J,k B E G,k G T I,k I K G,k M L L,k B R S,k B L J,k I L K,k A I S,k J D E,k A J B,k B D F,k I T I,k I T J,k K G K,k I T O,k E K F,k E K L,k E B E,k F B L,k E K S,k J E F,k K G L,k J D L,k F D L,k I I S,k O G O,k G A R,k E J D,k E J I,k K B S,k K D A,k O E G,k I L T,k E B T,k F E K,k K F M,k D O R,k E B G,k I O B,k M M D,k F K B,k F I I,k L A R,k I M I,k F B R]),
  ([P B F G,P A B F,P Q R T,N Q R S,P F G M,N E F G],[k A A A,k A A B,k A A J,k A A M,k A A O,k F J Q,k F J T,k I Q I,k E M L,k F J K,k E T E,k E J A,k F O A,k M L F,k J K Q,k F B L,k E L R,k K F K,k F L J,k A G T]), ([P G K L,N F G Q,N B F G,P F J K,N Q R S,N F M Q,P Q R T],[k A A A,k A A B,k A A M,k A A O,k E F Q,k E T K,k J I J,k I S R,k A A D,k I L T,k L D O,k E I K,k F E K,k B B I,k A L Q,k K F M,k I T D,k A K T,k D L F])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F G J,N G K Q,P Q R T,P R S T,N E F K,P F G M,P B D G,N Q R S,N F G Q,P F G T,N B F G],[k A A A,k A A B,k A A K,k A A M,k A A O,k B B Q,k B D J,k A F A,k D T F,k D T I,k D T L,k B R T,k E A J,k E F Q,k E T J,k E T K,k I T B,k A A D,k B L J,k J I L,k I T D,k E B T,k F B L,k D L F,k D L I,k M L F,k M L K,k J S J,k J S K,k B E S,k B F I,k F E K,k F E T,k G D A,k G D F,k I L F,k O A F,k D K E,k I M O,k K F J,k E D E,k F A L,k G I J,k D K B,k F A F,k M Q B,k K E B,k K E I,k B I I,k I J O,k E F G,k M R F,k I F S]), ([N F G Q,P A B F,N F M Q,P Q R T,N Q R S,P R S T,P F G T,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O G Q,k B R T,k E F Q,k E M L,k E R T,k E T K,k B G I,k B L K,k F K K,k A E J,k G A R,k A A D,k B R S,k B G G,k I T F,k I T G,k E J J,k G B I,k E B E,k A L S,k O G R,k K F L,k D L A,k O G S,k F D L,k A F A,k D T J,k B D K,k O G T,k I D J,k I D O,k M R S,k O A F,k I E Q,k E I K,k F E K,k J I K,k J S J,k D L O,k D L F,k J S L,k F I I,k O A J,k E T Q,k L A T,k B J B,k F K Q,k F A S,k J B L]),
  ([P F G J,P A B F,N F M Q,P Q R T,N Q R S,N D E I,P F G Q,N D G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E F Q,k E T K,k F J K,k L E E,k B L K,k I D J,k I D O,k A A D,k D T A,k B S I,k F A A,k O A F,k F B L,k M R S,k F E K,k I F J,k I E Q,k A O E,k J T B,k E F O,k D L F,k L T B,k G D A,k K G M,k E B G,k M D R,k F I I,k O A J,k E T Q,k L A T,k B J B,k F K Q,k F A S,k J B L]), ([P I L Q,P G J L,P Q R T,N F M Q,N E F J,N Q R S,P F J Q,P F G Q,P F I L,P A B F,N E F K,P E I L,P D I L],[k A A A,k A A B,k A A M,k A A O,k E S K,k B E D,k I I B,k K G B,k K G M,k B R T,k E M L,k E T J,k G A M,k F F J,k A K I,k G B Q,k G D A,k J B A,k O G R,k L E F,k G G A,k L D J,k L T B,k L T E,k L T F,k A B R,k I T B,k M I Q,k F B L,k M R G,k F O A,k E D G,k F A I,k A J S,k K L A,k J G K,k F I I,k K I D,k L T J]),
  ([P A B F,P F G T,P R S T,P Q R T,N Q R S,N F M Q,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O I A,k B R T,k E F Q,k E M L,k E R T,k E T J,k E T K,k B G I,k B L K,k D B F,k F K K,k A E J,k G A R,k G B A,k A A D,k B E D,k B R S,k B G G,k B L J,k B G Q,k I T F,k I T G,k O G R,k G B I,k G B L,k A L S,k D L A,k G I D,k O I B,k B B S,k D T F,k I T B,k I T D,k E B T,k D L F,k D L I,k O E I,k A R G,k O I D,k B S M,k B T K,k F E K,k F B L,k F D L,k I L F,k I L T,k O A F,k O A R,k L T E,k E D E,k F A L,k D T J,k G I J,k I D A,k G D A,k I G A,k M Q B,k J T G,k F E T,k D K E,k I M O,k D K B,k F A F,k K E B,k K E I,k I J F,k I J O,k E F G,k M R F,k I F S]), ([P L Q R,P B F G,N E F G,P Q R T],[k A A A,k A A B,k A A J,k A A K,k E T K,k B L K,k I L T,k O A F,k B L J,k E J D,k G L Q]),
  ([N G Q R,P F G T,N Q R S,P Q R T,P B F G,P Q S T,N F M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D S J,k E F O,k E R Q,k E S K,k O G Q,k B R T,k D S K,k E R T,k E S R,k E T J,k E T M,k B L K,k G L F,k A E J,k G A R,k B B G,k A E G,k A O K,k B R S,k G A S,k M I R,k B K R,k B L J,k A E T,k A Q M,k E I M,k E I R,k E J B,k E J S,k E J D,k A E D,k M I O,k M I Q,k B O B,k A G K,k G L K,k E K J,k F A R,k F B L,k A I B,k M R R,k B S G,k G I S,k B L A,k G T R,k M D J,k J L E,k M R G,k F O A,k F A I,k A D I,k L E L,k D O J,k F I I,k G T S,k I A J,k B S T,k I R O]), ([P F G K,P G J L,P Q S T,P J L Q,P B F G,N E F O,P F G M,P K Q R,P Q R T,P O Q R,N F G Q],[k A A J,k A A K,k B L K,k B L J,k G L K,k G L Q,k M R S,k O A J,k G M F,k M D I,k M D O,k J I A,k I A J]),
  ([P M O Q,N A B F,P A D E,P J K O,P F J K,N E F M,P O Q R,P Q R T,N F M Q],[k A A B,k I A J,k I J L,k J I B,k K E G,k I O B,k E B T]), ([P F G T,P F J K,P Q R T,N F M Q,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O G M,k B R T,k E M L,k A E J,k G A R,k O G Q,k O I E,k B R S,k A E I,k E I L,k E J J,k D M F,k A B D,k G L F,k O I F,k O I G,k E I R,k E J A,k F A K,k F E K,k G M T,k K F K,k K F M,k K F S,k F B L,k D M D,k G S I,k M L F,k M L K,k I T J,k B E S,k G G J,k B F I,k D O R,k E B E,k E B G,k G D A,k G D F,k K F L,k M E B,k F D L,k F I I,k O I I,k E E E,k I M D,k E T Q,k O I J,k M D L,k G M F,k M R S,k G K M,k G O D,k E B T,k I O B]),
  ([P B F J,N E I L,P J K O,P F J K,N G M Q,N F G T,N M O Q,P F M O,P K Q R,P Q R T],[k A A A,k A A B,k A A K,k A A M,k A A O,k E M L,k B G I,k G O D,k J E F,k M R S,k B J I,k G O R,k B E R,k F A S,k E J J,k E R K,k G E L,k F L T,k D O R,k I M T]), ([N E F M,P B F G,N Q R S,N F G T,P F J K,P Q R T,N M O Q,N F M Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k E L G,k O G Q,k B F S,k E M L,k E T K,k E R D,k B G I,k L E J,k L R L,k A E J,k A A D,k K G K,k A S F,k B G G,k D E F,k O A F,k G G M,k F B L,k A R T,k E T Q,k E L E,k F E K,k L R T,k K G M,k B G O,k B G S,k J S O,k E L A,k D L F,k O I L,k D M O,k I T F,k J I O,k J I Q,k A B K,k D O R,k E D S,k E G R,k K T Q,k M O G,k M O I,k A Q R,k A R B,k F O J,k E M F,k L A Q,k L R D,k M R S,k F K Q,k F L T,k J B I,k O G O]),
  ([P E F G,P B G M,P M O T,P J K O,P F J K,P A D E],[k A A O,k F O I,k I M T,k L A I,k F L T]), ([P E F M,N M O Q,N F G T,N G M Q,P J K O,P F J K,P Q R T,N Q R S,P F J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k L R M,k E F Q,k E M L,k E R T,k E T K,k E S I,k A E J,k F I S,k G B A,k G B Q,k J D E,k O A O,k G B L,k G G M,k B G T,k L A T,k L D G,k F E K,k F A S,k A Q L,k F B L,k L D J,k G E L,k L R T,k M O T,k A R G,k J S O,k D O R,k D L F,k O I O,k I T A,k A Q S,k E I L,k G K D,k M D L]),
  ([N M O Q,N F G T,N Q R S,P Q R T,P F J K,N F M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k E S K,k O G Q,k E M L,k B G I,k L E J,k A E J,k I I T,k D E F,k G G M,k D D L,k E T Q,k E E M,k O I Q,k K G K,k O I M,k F B L,k D M F,k I S R,k L R T,k F K K,k K T Q,k J I O,k E D S]), ([P J K O,N E F G,P Q R T,P M O Q,N F G T,N Q R S,N F M O,N G M Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k E J J,k E M L,k L A T,k M E E,k B E T,k E J A,k F G K,k M L F,k I A J,k L S K,k F B L,k J G K,k K I D])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N J Q R,P L O R,N E F G,N Q R S,N F G T,P Q R T,N F M Q,N D F G],[k A A A,k A A B,k A A G,k A A J,k F B L,k B R T,k E F Q,k E T J,k E D T,k B S G,k B S I,k J S I,k I J R,k L E E,k L R J,k M R G,k E E B,k F A I,k M G R]), ([N E F G,N D F J,N E F J,N F G T,P Q R T,N Q R S,N F M Q,N K M T,P R S T,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O G Q,k B J B,k E T J,k E T K,k E I L,k E I O,k B L K,k A E J,k E J J,k O I S,k O A F,k B L J,k B E T,k E T Q,k E T R,k F E K,k M L D,k O A J,k O A L,k E O J,k F I I,k M E B,k M E G,k F E G,k E J D,k G G D,k O I T,k L R T,k J S M,k K G A,k E B G]),
  ([P F J K,N F M Q,P Q R T,P R S T,P Q S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k O G M,k O I K,k E F Q,k E T K,k A E J,k G B A,k O G Q,k L R L,k O I R,k G G M,k O A F,k B Q L,k A M F,k O J A,k F E K,k G A K,k L A I,k L B G,k L B J,k E T Q,k E E I,k O A J,k M M D,k F I I]), ([N F M Q,P Q R T,P R S T,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O G M,k O J B,k B R T,k E R T,k E T K,k B L K,k A E J,k E S K,k B B J,k E A A,k E E J,k E K F,k B R S,k G A S,k A E I,k I L K,k B B K,k A K F,k G B B,k G B E,k I T I,k E J S,k A G J,k A Q M,k G F E,k E S F,k F L M,k G Q T,k G R E,k L D A,k A E T,k A F O,k G S I,k I M T,k O A F,k F D L,k G I D,k G J T,k E R I,k M R S,k J T A,k G R S,k D Q F,k E S D,k K I K,k F I I,k I A J,k O A J,k J I E,k E O O]),
  ([P E F G,N Q R S,P F M Q,P Q R T],[k A A B,k A A J,k A A K,k A A M,k A A O,k G A M,k G A R,k L S G,k F G F,k G R A,k L D S,k I T I,k E K F]), ([P M R T,P J M Q,N M R S,N Q R S,P G J L,P J L O,P F J M,P F G R,P K O S,P A E F,P Q R T,P K M Q,P E I K],[k A A J,k A A K,k A A M,k A A O,k B G G,k I K K,k F R O,k F D D,k K K G,k F S D,k G D J,k B F L,k L K T,k M A G,k M I Q,k K E B,k E Q O,k E D G,k G F J]),
  ([N G Q R,N M R T,N Q R S,P G J L],[k A A A,k A A B,k A A J,k A A K,k M I Q,k B R T,k E T M,k M G M,k F A R,k M S J]), ([N M Q R,P F G M,P Q R T,N Q R S,P J L O,P F J M,P K O S,P A E F,P E I K,P F G Q,N E F M],[k A A B,k A A J,k A A K,k A A M,k D J F,k F F M,k F G F,k A R B,k D J D,k I D K,k E L L,k E I R,k B E J,k O J F,k O J G,k B F L,k G M T,k F S D,k I T B,k K K K,k E B T]),
  ([P F G M,P L O Q,P I J Q,P Q R T,P F M Q,N Q R S,P K O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B E B,k O J E,k B S I,k B R T,k E M L,k E T J,k B L K,k G B R,k D R B,k I K Q,k B R S,k G E O,k B B O,k K D J,k M R G,k E B E,k F A I,k O J I,k G Q K,k I G M,k K I R,k M E F,k J B B,k E A O]), ([N J K O,P I J Q,P Q R T,N Q R S,P F M Q,N K M S],[k A A A,k A A G,k O J E,k B S F,k E M M,k E T S,k E I M,k B S T,k K F K,k D E M,k I K B,k F I I,k O J J,k E J I,k O E G,k M I S,k G M T]),
  ([P B F G,P F G K,P Q R T,N Q R S,P F M Q],[k A A J,k A A K,k B L K,k B L J,k G L L,k J D A,k F G F,k G Q K]), ([P M Q R,P A B F,N Q R S,P Q R T,P I J Q,P J K O,P F G M,P F M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k I G M,k B J L,k I A Q,k I B G,k L T Q,k B S G,k B R T,k E F Q,k E M L,k E S R,k A A D,k M E E,k B J K,k J Q M,k G D F,k B R S,k J T I,k G E O,k D A A,k F G K,k F L J,k D L B,k K I D,k E B E,k A I M,k K E E,k J F Q,k I J L,k M D J]),
  ([N G Q R,P J K O,N Q R S,P Q S T,P Q R T,P I J Q,P F M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O J E,k B R T,k E M L,k E T M,k B L O,k M G O,k B L K,k M G M,k G B R,k B R S,k G E O,k M I R,k B L M,k B L J,k E B E,k E J D,k B D F,k B D I,k O J L,k D M F,k O J M,k D J F,k F G F,k F I D,k D J D,k F S L,k I D K,k M E I,k D G G,k F D D,k D S B,k I T B,k I G S,k I F O,k K K G,k M I Q,k E B T,k D J S,k G D J,k F A R,k K E G,k F G D,k M T F,k M A J]), ([N J Q R,N Q R S,P Q R T,P F M Q,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k E Q S,k F B L,k O J E,k E M L,k M O R,k K F K,k O J K,k O J O,k B F M,k G M T,k M A E,k B F L,k D M F,k O E G,k G D J,k F L J,k O J M,k J J L,k F G F,k E B T,k K K K]),
  ([N M Q R,P Q R T,P J Q R,N E F Q,P F J K,N Q R S],[k A A B,k A A J,k A A K,k A A M,k D D M,k F G F,k B L K,k I D K,k K K K,k L D S,k B M S,k E B T,k B O B,k I T B,k G M T]), ([P B F G,P Q R T,P F J K,N Q R S,N J M Q,N B F J,N E F G,N L M Q,P J Q R,N B F M],[k A A A,k A A B,k A A K,k A A M,k A G I,k O I F,k A G R,k B R T,k E M L,k E J A,k F E K,k E J I,k K D A,k B R S,k I T F,k K B R,k M L K,k D A I,k E B T,k E B E,k K B T,k K B S,k D O R,k E B G,k I O B,k M M F,k F K B,k F I I,k L A R,k I M I,k F B R])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D E J,P Q R T,N Q R S,N J M Q,N D E I,N A F M,N D G K,P E I M,P J Q R,N B F M,N B F G,N D G J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E F A,k E T K,k J D D,k A E S,k I T B,k J B D,k A A D,k J B Q,k I D J,k I D O,k I F J,k O A F,k B L Q,k E I K,k E F I,k J J A,k M R S,k D L O,k I E Q,k J T E,k E Q I,k F I I,k I J L,k O A J,k L A T,k E G S]), ([P F G J,N E F M,P E I K,P Q R T,N B F M,N Q R S,N D G K,N K M O,N A F M,P J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I F J,k E F Q,k E T K,k A M S,k J Q A,k B L K,k G L F,k I D O,k J D D,k K D J,k A A D,k B L Q,k A O E,k E E A,k B M L,k B M Q,k I S S,k O A F,k A T D,k E A S,k E F I,k A O D,k B L E,k E I K,k F E K,k A T B,k J B B,k M R S,k D L L,k E B M,k J J A,k J T B,k I E Q,k J B Q,k O J T,k D L O,k D L F,k E B T,k J S E,k J B L,k F I I,k F A S,k O A J,k B Q L,k E G S,k K E R]),
  ([P I L Q,P O Q R,P G J L,P Q R T,P B D G,N D F M,P D I L,N B F Q,N E F O,P E I L,N G M Q,N I J Q],[k A A A,k A A B,k K I F,k J T K,k B S L,k E T J,k A I M,k B K Q,k I M O,k J F Q,k D A M,k M D L,k J R F,k I J L]), ([P O Q R,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k D K E,k A A E,k O J D,k B R T,k D S K,k E F Q,k E M L,k E S R,k E T J,k E T K,k B L K,k D B F,k A E J,k A A D,k D K B,k G B R,k O J E,k O J Q,k B R S,k I M O,k B K R,k B L J,k K D J,k G A D,k D G E,k F A F,k A Q K,k F I D,k E K F,k B J L,k F T E,k G G T,k G Q K,k I J T,k I L K,k L S R,k L T Q,k B J K,k J Q M,k J D B,k G B K,k G D F,k D L B,k I T F,k O J S,k J B J,k E B E,k E B M,k D M F,k O E G,k O J T,k F L J,k A D T,k I G M,k E B T,k E D I,k I R D,k K F J,k B A R,k O K A,k J B F,k D S B,k I T D,k D L F,k A K T,k O K B,k F E K,k I L F,k I L T,k M Q B,k D R R,k F A L,k D S D,k K E B,k K E I,k I J F,k I J O,k E F G,k M R F,k I F S]),
  ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O G M,k O J D,k O K D,k B R T,k E F Q,k E M L,k E T J,k B L K,k D B F,k A E J,k A A D,k G B R,k O J E,k O J Q,k F E T,k F G R,k F I I,k B R S,k B L J,k K D J,k I K D,k A Q K,k E K F,k B G I,k G G M,k B G Q,k B I A,k A M F,k G O T,k M A I,k A L S,k I T F,k G D J,k D L A,k E B E,k O J R,k F T E,k G Q K,k I I T,k I J J,k J B J,k O J S,k O K A,k O E G,k D T F,k I T D,k A D T,k I G M,k D L I,k M E F,k M E G,k J T G,k F A I,k D S D,k M R G,k I G A]), ([N B F M,P F G K,P K Q R,P E J K,P Q S T,P M Q S,P I O Q,P D I O,P B D G,P B D M],[k A A A,k A A J,k A A K,k A A M,k A A O,k A F E,k B L K,k J S T,k B L J,k M B D,k J B J,k G D L,k J T G,k K R O,k I G B,k F A B]),
  ([N E I O,P D I O,N D E I],[k A L B,k A L D]), ([N I L Q,P B F M,P Q S T,P F J K,P E I O,P I O Q,P F K Q,P A B F,N Q R S,P E J K,P F L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k F E K,k E T L,k B I R,k D E D,k B I Q,k G D G,k K K K,k F G F,k F K R,k K G O,k G B S,k G D A,k L J F,k L T G,k F A B]),
  ([P K Q R,P I L Q,P Q S T,P F J K,P E I L,P F K Q,P B F M,P A B F,N Q R S,P E J K],[k A A A,k A A K,k A A M,k A A O,k B I L,k B I K,k G D G,k K K K,k F G F,k F K R,k K G M,k G B S,k G D A,k L J F,k L T G,k F A B]), ([P B F M,P F G Q,P A B F,P E J K,N E F G,P G J L,P L O Q,P R S T,P Q S T,P F J K,P E I L,P F K Q,P E I O,P I O Q,P F L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k O K E,k B R T,k E T J,k E T M,k D K O,k O K I,k O K J,k M R G,k M T M,k M T Q,k F A I,k F A R,k F A E,k M E F,k M I Q,k K L E,k B E E,k B F L,k F K R,k G D G,k F G F,k K K K]),
  ([N K Q R,P E I L,P L O Q,N Q R T,P E J K,P K O Q,N E F G,N Q R S,P G J L,P R S T],[k A A A,k A A B,k A A M,k A A O,k M T Q,k B R T,k E T J,k E T M,k F A E,k M R G,k M T M,k K L E,k F A R,k M I Q,k B F L,k G D G,k K K J,k K K L,k F E J,k E T S,k M T O]), ([N L O S,P K Q R,P E J K,P F G M,N B E J,P Q S T,P K O S,N E F Q,P L O Q,P G J L,N I L O],[k A A A,k A A B,k A A K,k A A M,k A A O,k F E J,k B R T,k K K K,k A E J,k F A I,k M S E,k A E I,k K K M,k M E F,k D J G,k D M D,k I G O,k M A Q,k I D F,k F J E,k D E S,k K R O,k F A B]),
  ([N F G J,N B F G,P E J K,P Q S T,P I O Q,P F G M,P K O Q,P R S T,P F J K,N E F L,N E F K,N D E I,P L O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D M G,k D T F,k O K E,k E F Q,k E T J,k B A L,k D B F,k A K D,k G A K,k A A D,k D K O,k I T D,k B A R,k A L S,k D L F,k D L I,k D L A,k O E I,k O K G,k O K L,k K F Q,k K G D,k K G J,k B I L,k O K K,k B I K,k J B F,k J B T,k G D G,k K K J,k K K K,k K K L,k K K Q,k J T T,k E T S,k A L M,k O K M,k D L M,k M Q Q,k A F M,k I G O,k O K F,k M E G,k D T J]), ([P G J L,N E F Q,N G K Q,P J L Q,P M Q R,P A B F,N D E J,P F G J,P L O Q,P I O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K K E,k L E F,k I E F,k E F Q,k B L K,k A A D,k A K M,k F K R,k E D D,k B L J,k D L B,k K I O,k J B J,k J B R,k J T G,k I T A,k D L I]),
  ([N B F M,N E J L,N G K Q,N L Q S,P E I L,N G J L,P F G K,P E J K,P Q S T,P K Q R,P I O Q,P M Q S,P B D G,P B D M],[k A A J,k A A K,k A A M,k A A O,k O K F,k B L K,k J B T,k J B A,k A A D,k B L J,k D M D,k K D J,k D L I,k D S Q,k I T R,k F J G,k E G J,k K I L]), ([N E F Q,P M R S,P K Q R,P A B F,P I O Q,P F G J,P L O Q,P Q S T,P R S T,N D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k B R T,k E B T,k E F Q,k E T J,k E T K,k B B K,k I D T,k I A O,k I D K,k I D O,k L A A,k A A D,k D K O,k O B D,k A K R,k B B J,k I F K,k B S I,k F A B,k M M D,k A L T,k O A G,k G B I,k D J D,k F K K,k F B L,k I G B,k E B G,k A L S,k F A L,k D L A,k O K Q,k G I D,k A O A,k E E S,k A O F,k K K M,k D L M,k G J R,k A Q G,k D L R,k O K R,k F K R,k F L A,k L E L,k L I Q,k J T D,k D L I,k J A A,k E G J,k K G B,k O K J])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P E F Q,P K Q S,N Q R S,N E F K],[k A A M,k A A O,k A S D,k G D G,k L L A]), ([P K Q R,P A B F,P F G J,P Q S T,P I O Q,P L O Q,P R S T,N D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k B R T,k D S K,k E B T,k E F Q,k E T K,k B B K,k I D T,k B L K,k I A O,k I D K,k I D L,k I D M,k I D O,k L A A,k A A D,k D K O,k A K R,k F A B,k M M D,k A L T,k F G G,k O A G,k G B I,k D E S,k I G B,k M S L,k E B G,k A L S,k F A L,k O K T,k I F B,k D L A,k O K Q,k O K S,k G I D,k D F B,k F B E,k E E S,k F A E,k I Q D,k K K M,k L I L,k O K R,k F L B]),
  ([N B F G,P L O Q,P R S T,P Q S T,P I O Q,N D E J,P K O Q,P F G M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k E B T,k E F Q,k E T J,k D M F,k B L K,k D B F,k I S S,k A K F,k A A D,k D K O,k B B O,k E E J,k B G G,k B G Q,k G B I,k G B L,k O K O,k I D K,k I D Q,k O L A,k F G F,k E T S,k F A A,k M R G,k M T Q,k I E R,k M T O,k L E E,k F A E,k E R G,k F E J,k F K R,k L J S,k G F R,k M M F,k G D G,k J B L,k K K J,k D L F,k A K T]), ([N E F Q,P B F G,P R S T,P Q S T,P L O Q,P K O Q,N D E J,P F G M,P J O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k B R T,k E B T,k E F Q,k E T J,k E T K,k B L K,k G L F,k G A K,k D K O,k K K K,k A K R,k B B O,k B L J,k E I L,k E I R,k E J A,k F G F,k B G G,k G M G,k G B I,k M E B,k M E F,k M E G,k E B G,k E D D,k E J D,k O K L,k A G K,k G L Q,k G L T,k O A G,k B L R,k F A L,k F A B,k K G E,k G Q D]),
  ([N O Q R,P F G M,P Q S T,N D E J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k E B T,k E F Q,k B L K,k A E J,k A K F,k G A K,k D K O,k F F A,k F F R,k F G L,k F I J,k A K R,k B B O,k A E I,k E E J,k E I L,k O L B,k B G G,k A F O,k G L F,k O L D,k G B I,k E I R,k A R E,k G D G,k O K T,k G K J,k F A B,k B R R,k L K G,k E J R,k O K L,k B F L,k E B K,k M I M]), ([P E F Q,N E F G,N Q R S,N Q R T,P F J K,P O Q R,N E F K],[k A A A,k A A B,k A A J,k A A M,k A A O,k A R F,k O K T,k B R T,k E T M,k G D G,k D F S,k F A B,k B K E,k L K R,k F A E,k L K G,k B R R,k L J M,k M T M,k E J R,k E I R,k F A R,k B F L,k M I Q]),
  ([P B F G,P B F M,P I K Q,P E J K,P J K Q,P Q S T,P G J L,P J L S,P F G O,P O Q R,P F G M,P M Q R],[k A A A,k A A B,k A A M,k A A O,k A G S,k G M O,k G M G,k A T K,k B R T,k E R T,k M I G,k M I A,k B R S,k G A S,k G Q Q,k G Q L,k E J S,k K I E,k K G L,k J G K,k G B Q,k I A K,k L D I]), ([P B F M,P J L S,P J K Q,P Q S T,P G J L,P E J K,P O Q R,P F G O,P I K Q,P M Q R,P F G M],[k A A A,k A A B,k A A G,k A A M,k A A O,k O L G,k A T K,k B R T,k G A K,k A G D,k D M F,k B R S,k K F L,k A B R,k F K R,k D T R,k B E E,k K G L,k M I A,k G B Q,k G B S,k G D A,k F O B,k L D I,k L I T,k A J S,k M I G,k J G K,k L T K,k K I E]),
  ([P D I K,N E F R,P Q S T,P G J L,P J L S,P J K Q,P O Q R,P F M O,N B F O,P B D G,P I K O,N D E G,P I K Q,N G M Q],[k A A A,k A A J,k J Q O,k J T J,k B K O,k K R G,k J F Q,k M I G,k M D K,k I J M]), ([P M Q S,P J L S,P Q S T,P G J L,N E G J,P J K Q,P O Q R,P F M O,P B D G,P I K O,P I K Q,P E J K,N B F M,P F G M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A G R,k I G O,k A T K,k B R T,k E F Q,k J B T,k G B Q,k A A D,k D M F,k K J B,k B R S,k K G L,k J B B,k B J Q,k F T F,k L T R,k M B D,k B J O,k G D F,k G D L,k F L K,k K I E,k A I M,k O L J,k D L E,k D Q K,k I T A,k I O A,k I Q R]),
  ([P B D I,N M Q S,P M Q R,N B F M,N B F G],[k A A A,k A A B,k A A J,k A A K,k E F Q,k B L K,k I T D,k J B L,k I E R,k F B D]), ([N K Q R,P J K Q,P E J K,P Q S T,P O Q R,P F G M,P B D G,P G J L,N E G J,N K M Q,N Q R T],[k A A A,k A A B,k A A G,k A A M,k A A O,k D F F,k F D M,k F G G,k A T K,k B R T,k E T M,k G A K,k A A D,k D F I,k E T R,k B T Q,k M T M,k D A A,k K D R,k F A R,k O L I,k A G R,k J B A,k D M F,k K E E,k O L K,k M I A,k O L L,k G I T,k L J O,k D L E,k G D D,k J R Q,k K F I,k K I E,k I G E,k F L E,k F G A,k I G S,k M B F,k K J G,k G D L,k J F O,k K R F,k J Q J]),
  ([P D I L,N M Q S,N E F G,P O Q R,P G J L,P M O Q,N F R T,P M Q R,P B D G,N D F M,P I L O,N G M O,N D G K],[k A A A,k A A B,k J R F,k E J I,k J R R,k J R L,k B R T,k E T M,k F T A,k M B A,k G I T,k A D T,k M I A,k M I B,k F A R,k D S D,k M T B,k I F Q]), ([P J K Q,P G J L,P O Q R,P F G M,P B D G,P Q S T,P E J K,P F J K,N Q R T,N E F Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k D K O,k B R T,k E F Q,k E T J,k E T M,k B L S,k K K D,k K K K,k A E J,k G A K,k A A D,k B L R,k F G F,k O L M,k G I L,k I D T,k K R O,k L J F,k L J R,k M F T,k G D L,k G B S,k G D D,k G G G,k K G Q,k K F J,k K I G,k G G T,k M B D,k M B F,k M Q Q,k F G A,k F A I,k I G E,k I L B,k F E E,k O L O,k D L F,k I T D,k G L T,k G M G,k E E D,k M I B]),
  ([N F R T,P E J L,N E F K,P Q S T,P K Q S,P F J K],[k A A A,k A A B,k A A K,k M A T,k B R T,k E T K,k M A S,k K G E,k O A G,k F A L]), ([P E J L,N F M O,P Q S T,P K Q S,P F J K,N E F K,P O Q R,P E J K],[k A A A,k A A B,k A A K,k A A M,k A A O,k O L R,k B R T,k E T J,k E T K,k G D L,k K R L,k M Q I,k F A F,k K E I,k G D A,k L T D,k L T G,k O A G,k K G E,k F A L])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P E F M,N J O Q,P B F G,P E J K,N E F G,P M O Q,P Q S T,N E J L,P B D I,P O Q R,P F J K,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A O,k E F Q,k D R B,k F Q F,k I Q J,k L T D,k F M Q,k J G S,k F B G,k G A F,k O A K,k E T Q,k J G T,k K D R,k D M D,k I S E,k A B B]), ([N J O Q,P B F G,N E F G,P Q S T,N G M S,N F M O,P E J K,P M O Q,N E J L,P B D I,P O Q R,P F J K,P A D E],[k A A A,k A A B,k A A J,k A A K,k O L T,k E M L,k B L K,k K E G,k K E D,k B L J,k E T Q,k F B G,k I M E,k O A K,k E J E,k G L Q]),
  ([P B F G,P M O Q,P Q S T,P F G M,P O Q R,P K Q S,P B D I,N D E J,P M S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A G R,k G M M,k E B T,k B L K,k G L F,k A K F,k G A K,k G Q F,k B B O,k E E J,k D R B,k E I T,k B G G,k G B I,k O L S,k D Q B,k O M A,k M G D,k F J R,k G M L,k A B B,k M S L,k D M D,k G K Q]), ([P M O Q,P B D I,P O Q R,P Q S T,P G J L,P F G M,P K Q S,N D E J,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k O M B,k B R T,k E F Q,k E T J,k E T K,k D M F,k I T D,k I D L,k I D O,k M Q I,k O A G,k F A F,k F A L,k B M E,k L B A,k L E O,k I F E,k I J M,k F L E,k F B G,k J F R]),
  ([N B F G,N M O Q,P B D I,P K Q S,P Q S T,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k E F Q,k D M F,k B L K,k I T D,k I D J,k L A T,k M R T,k F K Q,k I E Q,k J B L,k F A S]), ([P A B F,P F M O,P G J L,P J L R,P F G M,P B F G],[k A G R,k F J O,k F K M,k M F A]),
  ([N E J L,N A B E,P Q S T,P F G M,P B F G,N M O Q,P G J L,P K Q S,N D E J],[k A A B,k A A K,k D M D,k E D E,k E B T,k M D O,k G K M,k G M F,k M R T]), ([P F M O,P B F G,P Q S T,P F G M,P R S T,N M O Q,P G J L,N D E J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k A G R,k B D Q,k O K E,k O L E,k B R T,k E B T,k E T K,k F G T,k A E J,k A K F,k G A K,k G B Q,k D K O,k B A L,k D K G,k A E T,k E E J,k D R B,k O D Q,k B A K,k G M R,k F A O,k A R S,k M J M,k O M F,k O L F,k A B B,k O L Q,k F A B,k D E S,k O M G,k G Q L,k K M B,k O L R,k K G R,k G Q M,k G D L,k F A L,k K R L,k M R B]),
  ([P B D I,P G J L,N D E J,P Q S T,P F G M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k O L E,k E B T,k E F Q,k B L K,k A K F,k G A K,k D K O,k B B O,k A M F,k E E J,k B G G,k A L S,k G B I,k A F F,k O L F,k K K K,k O L Q,k F A B,k M S F,k D J G,k O M D,k D E F,k E T Q,k K D R,k O M E,k O M I,k B D S,k O L S,k M D O,k E D E]), ([N M O Q,P B F G,P G J L,P Q S T,P F G M,P R S T,N D E J],[k A A A,k A A B,k A A K,k A A M,k A A O,k O M I,k B R T,k E T K,k A K F,k G A K,k E L G,k L D F,k E E J,k G D A,k B Q K,k L T D,k E J M,k O A G,k B D S,k F A L,k M D O]),
  ([P I L Q,N F M Q,P Q S T,N E F K,P E I L,P K Q S],[k A A M,k A A O,k K G B,k K G M,k L T G,k G D A]), ([P B F G,P G J L,P F G M,P Q S T,N D E J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A G R,k O K E,k O L E,k O M J,k O M K,k E B T,k B L K,k A E J,k A K F,k G A K,k A A D,k D K O,k A E O,k D I K,k G Q F,k B B O,k A E T,k E E J,k D R B,k D L F,k D I J,k B G G,k O E I,k G M G,k G B I,k O L F,k O L Q,k F A B,k O L S,k E D E,k E D G,k M I A,k G Q L,k O M L,k F E K,k M G B,k F J R,k G M L,k A B B,k M S L,k D M D,k G K Q]),
  ([P L Q R,N F M O,P Q S T,N L O Q,P E I L,P M O Q,P E J K,P F G M,P R S T,P G J L,P J L Q,P E L Q],[k A A A,k A A K,k A A M,k A A O,k M G B,k B E L,k I G Q,k B E K,k G B S,k K E F,k K E G,k F E E,k E T Q,k O B L,k M R D,k I D E]), ([P I L Q,P B D J,P Q S T,P F J K,P E I L,P A B F,N Q R S,P E J K,N J K Q,P D I L,N E F K],[k A A K,k F F G,k J T Q,k K G B,k J B Q,k O K J]),
  ([N O Q S,N D J K,P D I L,P O Q R,N L O Q,P K Q S],[k A A J,k F E E,k D F L,k J S A,k D F M,k I K M]), ([P M O Q,P O Q S,P Q S T,N L O Q,P E I L,P L Q R,P E J K,P F G M,P R S T,P G J L,P J L Q,P E L Q],[k I J M,k O M O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N M O Q,P M O R,P K Q S,P Q S T,P E J K,P F G M,P M O T,P J L Q,P G J L,N K M Q],[k A A A,k A A M,k A A O,k M D O,k D E F,k I G J,k M A O,k E T Q,k M T G,k G D L,k K R M]), ([N E J L,P G J L,P F G M,P R S T,P Q S T,N D E J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O K E,k A L I,k D Q B,k E D D,k E D E,k J Q B,k O L E,k O M J,k O M M,k E B T,k E T K,k B L K,k A K F,k G A K,k A A D,k D K O,k A L G,k I L G,k I L B,k D M F,k B B O,k E E J,k D L B,k D L F,k D L K,k E D Q,k D G E,k B G G,k A K T,k F I D,k F O T,k I D B,k O L F,k O L Q,k F A B,k O M Q,k F E K,k K L I,k M G K,k B F E,k F Q G,k K F J,k M Q B,k M R T,k O M T,k O M O,k O M S,k F K L,k O M R,k J B Q]),
  ([N O Q S,N I O Q,N J O Q,P K Q S],[k A A A,k F B G,k D F L,k B S B,k M O F]), ([P J L Q,P E J L,P R S T,P B D G,N G M Q,P D I L,P O R T,P M Q S,P Q S T,N M O Q,P G J L,N E F R,N E F M,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K J D,k O K E,k M D O,k K R Q,k E L G,k K G R,k B R T,k F G R,k G F I,k A R A,k F E L,k L T R,k A T M,k O M I,k J T K,k G D F,k D M F,k J F Q,k K I F,k F L E]),
  ([P G J L,P F G M,P Q S T,P R S T,N D E J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O K E,k O L E,k O M J,k O O A,k B R T,k E B T,k E T J,k E T K,k B L K,k A E J,k A K F,k G A K,k A A D,k D K O,k A E O,k B B O,k A F B,k E E J,k D L F,k D L I,k B G G,k A L S,k O K G,k G B I,k D L A,k O L F,k K K K,k O L Q,k B S I,k F A B,k F B L,k M S F,k O L R,k O L S,k D J G,k G D L,k B I D,k G B Q,k I D F,k K R K,k K R L,k D E S,k M Q I,k I G O,k F A F,k B A S,k K R S,k O O B,k I J G,k I J M,k E T Q,k K R M,k M T G,k O O D,k F A K,k F A L,k M R F,k O A S,k I J O,k I D A,k M Q B]), ([P K Q S,N M O Q,P F G M,N Q R S,P J L Q,P D E G,P E K M,P F G J,P Q S T,P J K O,P F G K],[k A A G,k A A J,k A A K,k A A M,k A A O,k I G B,k B L O,k G L G,k I D R,k L A T,k B L K,k I D J,k A A D,k B L M,k D M F,k I S S,k O M E,k M T G,k M R T,k G D R,k D L F,k F K Q,k I E Q,k O E I,k J B B,k K I L,k E M F,k F E K,k I G J,k M O M]),
  ([P O Q S,P O Q R,P E J K,P F G M,N Q R S,P J L Q,P Q S T,N G J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B L I,k B A L,k B L K,k G A K,k B A K,k B B O,k E I R,k E J D,k B G G,k G L F,k I D O,k G B I,k D M F,k O A K,k E K T,k E T Q,k B D G,k L A T,k I G S,k G B Q,k I J M,k K D J,k E A O,k O O F,k F A B,k K J J,k L E M,k J F O,k F L E]), ([P F M O,P F G J,P O Q R,P Q S T,N O Q S,P F G K,P E J K,N G M O,N G J L,P B D J],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k D J O,k E T D,k A T K,k E F Q,k E M L,k E T J,k E S S,k B A L,k B L K,k I D L,k G B Q,k A A D,k G Q F,k B A R,k M Q I,k K D J,k J B Q,k J D D,k J B F,k F E E,k E A O,k J B B,k K E M,k K E O,k K E Q,k F B G,k F D I,k A K T,k I F E,k D F F,k D L F,k I D T,k J B L,k J F D,k E I B,k E G O,k M S L,k M M O,k I F B]),
  ([N B F M,P O Q R,N J M R,N O Q S,P B D I,N F M O],[k A A A,k A A B,k J F A,k E F Q,k E G O,k J B L,k M M O]), ([P F G M,N D E J,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k O L E,k O O E,k E B T,k E F Q,k E T J,k E T K,k B L K,k A K F,k G A K,k A A D,k D K O,k B L G,k A M F,k E I M,k E I R,k E J D,k A L S,k G L F,k I D J,k I D L,k I D O,k D L A,k D M F,k M Q I,k O A G,k G I D,k E S T,k A O A,k O O G,k A M T,k F E E,k F G A,k D L K,k I G E,k O O I,k L A T,k B S F,k E T R,k F B G,k D F F,k G J Q,k I F E,k I D T,k A L K,k A O B,k J R J,k F A B,k E D R,k E F M,k D L F,k M S L,k K L J,k I F B,k O O J,k F L B,k B E K,k L I T,k M F Q,k J E L,k E G O]),
  ([P O Q R,N J M R,N O Q S,N E J O,P E J K,P A B G,P M R T,N D F J,N F G M,P F O Q,P J O Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k L F I,k E E J,k E T J,k F G S,k I D E,k K D A,k G F E,k A A D,k F M F,k M Q I,k G A O,k A L L,k J D E,k J E F,k F E E,k L I F,k L I K,k E D R,k J Q R,k D M R,k K M K,k D L F,k F L B,k O O J]), ([P K Q S,N O Q S,N Q R S,N F G M,N D E J,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k D F L,k B R T,k E B T,k E F Q,k E T K,k I K R,k D B F,k A K F,k A K G,k A A D,k D F M,k K D A,k A K R,k E E J,k K D I,k D D D,k G A O,k G A R,k B G G,k B G Q,k B S F,k L G R,k L R L,k L S B,k G B I,k G B L,k F B G,k M S L,k O A G,k B I I,k K G F,k L R R,k E L F,k F A L,k A S A,k A L L,k D Q D,k K G E,k E L Q,k I M T,k A L I,k E D D,k O O L,k F E T,k F I I,k K G D,k K G I,k M M D,k A L B,k E D O,k E B G,k D L I,k M O Q,k K G B,k E G J,k F E K,k I T R,k L F G,k J E D,k F M E]),
  ([N O Q R,P G M Q,P E F G,N Q R T,N K Q R,N D E J,N Q R S],[k A A A,k A A B,k A A K,k A A M,k A A O,k F G L,k F I J,k B R T,k E B T,k E F Q,k E T J,k A K B,k A K F,k A K G,k F I R,k G A M,k G A O,k M R G,k E E J,k K D I,k E R Q,k F A I,k L D S,k L D T,k G E J,k F G F,k E T S,k K K T,k L I E,k M T O,k A L I,k D Q B,k F E J,k I M T,k K K S,k M M F,k F M A,k A K T,k J D O,k D L F]), ([N O Q S,N F M O,N Q R T,N D E J,N F G M,P Q S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k E S J,k D K O,k E B T,k A K F,k O O M,k K D A,k E E J,k D F S,k F A B,k A K B,k G A O,k F A E,k L B J,k L G T,k G E A,k O O O,k D F F,k D D F,k K E G,k K E R,k J D E,k G S T]),
  ([N F M O,N D E J,P Q S T,N F G M,N Q R T],[k A A A,k A A B,k A A K,k A A M,k A A O,k B D R,k O O Q,k B R T,k E B T,k E T K,k D B F,k A K F,k A K G,k K D A,k E E J,k K D I,k G A R,k L A R,k B G Q,k L R L,k G B L,k O A G,k O A K,k F A L,k E T Q,k K E G,k L A I,k J D E,k I M J,k L D K,k L D L,k F A B,k A R L,k M R T,k D Q B,k O I O]), ([P K Q S,P J K O,P E F G,N Q R S,N D E J,N M O Q,P F M O,P Q S T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B R T,k E B T,k E F Q,k E T K,k F G T,k A E J,k A K F,k A K G,k F I R,k G A L,k G A O,k G A R,k G B Q,k B A L,k D K G,k E E J,k K D I,k L S B,k B A K,k L S F,k L A R,k L G S,k A R S,k E I I,k M Q J,k M R T,k M T G,k F A L,k G G S,k L R O,k L S E,k K G E,k A M M,k F A S,k M O M,k D Q B,k F E K,k O I O,k J S R,k J D O,k D L F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P O Q S,P E F G,P Q S T,N Q R S,N D E J,P F M O],[k A A A,k A A B,k A A K,k A A M,k A A O,k D K J,k I J M,k E B T,k A K F,k G A L,k G A R,k D K G,k E E J,k L S L,k L S F,k L A R,k M Q L,k E T Q,k O O S,k F A B,k K I G,k L B S,k J G G,k G T M]), ([N D E J,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k O K E,k O O K,k E B T,k A K F,k D K O,k O O R,k K D A,k E E J,k G A L,k G A O,k O O T,k B D T,k E R O,k F G S,k O O M,k B Q G,k L I K,k F A B,k O O O,k L G T]),
  ([P F J K,P L O Q,P G M O,P E F G,P D E J,N M Q S,N Q R T,P F M R,N Q R S,P K O Q,P J K Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k E M L,k E T J,k B G I,k G F E,k G A L,k G A M,k G A O,k L A R,k L D S,k L D T,k L G T,k M Q A,k F G F,k M Q Q,k E O R,k L I E,k M T O,k E Q M,k F B D,k F E J,k J D G,k G E L,k K E T,k F L Q,k D O R,k I M T]), ([P M O Q,P F M O,P E F G,P D E J,N Q R T,P J K Q,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B J B,k D K O,k I J M,k E T J,k I K D,k A E J,k G A L,k G A M,k G A O,k G A R,k D J S,k B I F,k G G Q,k B D T,k L I K,k L S I,k F G D,k B I G,k F F Q,k F G K,k F I I,k B J E,k A M O,k L E D,k O Q B,k D Q J,k E E J,k E K F,k F R K,k I T I,k B G L,k G R F]),
  ([P E F J,N J O Q,P J K Q,N Q R S],[k A A A,k A A B,k A A J,k A A M,k A A O,k B R T,k E R T,k G B D,k I T I,k B R S,k G A S,k G R I,k E J S,k F D L,k L D D]), ([P F M O,P E F G,P J K Q,P Q S T,P D E J,N Q R T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k D K O,k O Q D,k B R T,k E M L,k B L K,k G A L,k G A O,k G A R,k F G S,k M D M,k B R S,k L S L,k B M J,k I L M,k O Q E,k E K F,k L B S,k L G T,k G T M,k F D L,k A I T,k J G G,k I T J,k K I E,k E B E]),
  ([P O Q S,P F J K,N F G M,N K Q S,P M O Q,P Q S T],[k A A A,k D F K,k I M J,k E T S,k L A I]), ([N G M O,P G M Q,P E F G,P D E J,N Q R S,N Q R T,N K Q R,N O R S,P F J K],[k A A A,k A A B,k A A K,k A A M,k A A O,k B F S,k E M L,k E T J,k B G I,k G F E,k A K B,k G A K,k G A M,k G A O,k M R G,k G E A,k L A F,k L A I,k L D S,k F D I,k E O R,k F G F,k D F F,k M T O,k L I E,k F I I,k E R G,k F E J,k K J T,k K E Q,k M M F,k J D G,k G E L,k F M A,k D O R,k I M T]),
  ([N J K O,P G M Q,P E F G,P M Q R,P D E J,N J M Q,N Q R S,N Q R T,N K Q R],[k A A A,k A A B,k A A K,k A A M,k A A O,k E M M,k E T R,k E T S,k E T J,k G F E,k D F F,k M T O,k M R G,k F I I,k E R G,k F E J,k K J T,k K E T,k M M F,k J D G,k G E L,k F M A,k D O R,k I M T]), ([P F J K,P E F G,P D E J,N Q R T,N K Q S,P Q S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k D K O,k F A B,k E M L,k B G I,k G A K,k G A M,k G A O,k O Q F,k L B J,k L D S,k L G T,k L D K,k F G F,k O Q G,k L I E,k D J S,k O Q J,k O Q I,k B G M,k L D T,k F G K,k G S T,k L I F,k J D E,k F B G,k K E D]),
  ([P E F J,P J K Q,N Q R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B R T,k E R T,k B L K,k G B B,k I T I,k B R S,k G A S,k G R A,k G R I,k E J S,k F G F,k F D L,k G R T,k L D A]), ([P G M Q,P B G M,N E F G,P D E J,N J M Q,N E F M,P M Q R,P Q S T],[k A A A,k A A B,k A A G,k A A M,k G T J,k E M L,k E L K,k E Q M,k F B D,k J B D,k K B R,k F K R,k G M G,k D M F]),
  ([N B G M,N J M Q,P I K Q,P D E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k B R T,k E M L,k J E G,k J D G,k B R S,k I T J,k K J R,k E B E]), ([N E J M,N J M Q,P J K Q,P I K Q,N E F G,P D E J,P Q S T,P M Q R,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E Q M,k K J R,k O Q O,k B R T,k E K F,k E M L,k A E J,k G T J,k B R S,k G G M,k E J J,k D R K,k E B E,k I O I,k I S S,k I T F,k G L F,k J L G,k J O T,k F O B,k I Q L]),
  ([P D E I,P F G M,P R S T,P F J K,P J K R,N J M R,P I K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B R T,k E M L,k G E S,k I S S,k A E J,k B R S,k G E L,k I T F,k G L F,k G G M,k D R K,k F B E,k J M Q,k J O T,k I O I,k F O D,k I Q L]), ([P B F G,P M O Q,P J L S,P Q S T,P D E J,N E F G,P E I K,P I K Q,N Q R S,P J L O,N G M Q],[k A A G,k A A J,k A A K,k A A M,k A F Q,k K I S,k E I M,k G L F,k G J T,k E I R,k E I T,k A K O,k M E F,k G E B,k F I I,k M F Q,k M G D,k B T T,k K K A,k K D O,k J G O,k G M O,k I A K,k M I G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N B F G,P B F M,P J K Q,P M Q R,P D E J],[k A A G,k A A J,k A A M,k D M F,k I T B,k F K R,k L E E]), ([N G M Q,P B F G,P J L S,P Q S T,N E F G,P J K Q,P I K Q,P J L O,P B F M,P R S T,P J K R,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E J J,k O K E,k O Q A,k B R T,k A Q J,k G L I,k D K O,k B R S,k A Q M,k E I R,k E J S,k E K F,k M I A,k O Q R,k G Q L,k E B E,k K G L,k O Q S,k G B Q,k L D I]),
  ([N J M Q,P M Q R,N E F G,P Q S T,P J L S,P J K Q,P I K Q,P J L O,P R S T,P J K R],[k A A B,k A A J,k A A K,k A A M,k O K E,k O Q A,k D K O,k G F E,k O Q O,k O Q L,k A S Q,k D R O,k O Q Q,k A S R,k G F K,k J B D,k A D S,k O Q T,k O R A,k F S G,k O Q M,k A Q S]), ([P M Q R,P J L S,P Q S T,N E F G,P J K Q,P I K Q,P J L O,P R S T,P J K R],[k A A A,k A A B,k A A J,k A A K,k A A M,k O Q A,k O R B,k B R T,k E M L,k B L S,k B L K,k I K G,k B R S,k B M O,k G R T,k I E R,k B T Q,k I T J,k I T B,k E B E,k G M G,k K B S]),
  ([N K Q R,N E F G,P Q S T,P J K Q,P R S T,P J K R],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k O K E,k O Q A,k B R T,k D B J,k E M L,k E T J,k E T M,k D K O,k F D M,k G F E,k B R S,k G F I,k M T L,k M T M,k M R G,k O Q L,k A S Q,k E Q B,k E Q G,k E K F,k A S R,k O R D,k A K O,k F G F,k F I D,k G O E,k I D K,k L D S,k D G E,k D G G,k I T F,k E I R,k I T B,k I I E,k E B E,k M I Q,k F K D,k G E J,k I O B,k A R E,k K K R,k D O R,k F B T,k K K J,k O B B,k F E J]), ([P I K Q,N B F J,P D E J,P K Q R,P B F G,P G Q R,N E F G],[k A A A,k A A B,k A A K,k A A M,k B R T,k E M L,k D B F,k B R S,k I T F,k G F F,k E B E,k B A I,k B A B,k K F L,k B A A,k F K D,k G F O,k I O B,k D Q E]),
  ([N M Q R,N L O S,N Q R T,P D E J,N B F J,P B F G,P G Q R,P Q S T,N E F G,P E I M,N I K Q],[k A A B,k A A I,k A A K,k A A M,k A A O,k F E R,k F F O,k F I E,k F D M,k E A A,k B T O,k G F D,k K F O,k D B R,k D G E,k D G G,k F K D,k L K G,k I I E,k I O B,k G D G,k F B T,k D O R,k O B B,k K K J,k F E J]), ([P I K M,P J K Q,P Q S T,P B F G,N Q R S,N E F M,P D E J,N B F J,P G K L,P J L O,P G J L,P G M R,P M Q R,N E F O,N E F G],[k A A A,k A A B,k A A M,k K F G,k B R T,k D B K,k E M L,k A K O,k B R S,k I T F,k G E B,k E B E,k K B S,k K F I,k F J R,k G M G,k G M L,k I O B,k M E F,k D O R,k K I T,k F E K,k M Q B,k G M D,k E M F,k K E Q,k O B L,k F E E]),
  ([P M O Q,N L O Q,P E I L,N E K M,N M R T,P Q S T],[k A A J,k A A K,k O B L,k I K D,k F E E,k K F D]), ([N G M Q,P G O R,P R S T,P B F G,P J K Q,P Q S T,N B F J,N I K M,P G M R,P J L O,P G J L,N E F G],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k O Q A,k M E F,k A F Q,k E J J,k E M L,k M E D,k G F G,k G J T,k A G R,k B E L,k F J R,k G M K,k G M L,k I T F,k F D B,k B A I,k A K O,k B F E,k I O B,k F D D,k G Q L,k G E B,k D O R,k D Q E,k G F L,k O R J,k B J A,k E M F,k D M T,k G M D,k G Q R,k F I A]),
  ([N K Q S,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O K E,k O Q A,k F A B,k E M L,k E T J,k D B F,k D K O,k A E S,k G F E,k B L S,k G F F,k D F S,k O Q L,k A S Q,k B L R,k B A I,k E O T,k E K F,k E M D,k O Q K,k O R E,k B Q B,k G J O,k G O L,k I D T,k L G T,k L J F,k L J R,k M F T,k M G J,k A Q A,k I T F,k E I R,k I T B,k G B S,k G D D,k G L T,k G O B,k O R F,k E J D,k M K F,k D A D,k M K K,k B T S,k E I F,k E B O,k O R G,k I I I,k O R I,k F D B,k O R K,k B R J,k G M G,k M L S,k B R I,k B R K,k F K I,k G O A,k F D D,k D M O,k I O B,k I I L,k L E A,k D O R,k D Q E,k K B T,k G F L,k F D R,k O R J]), ([P K M O,P L Q R,N G O S,N E F G,P B F G],[k A A A,k A A B,k A A I,k A A J,k A A K,k E T K,k B L K,k I K E,k B L J,k F I A,k G L K,k B R Q,k E J D,k M G L]),
  ([N G M O,P G J L,P D E G,N M O Q,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k E M F,k M D O,k B R T,k E T K,k G E E,k F A L,k M L E,k O A G]), ([P E I L,P B F G,N E F G,P G M O,P M S T,N Q R S,P I L M,N E J K,N J K Q],[k A A B,k K B T,k K J M,k E O L,k G M D,k G M M,k F E K,k B Q S,k M Q B,k O R M]),
  ([P F G M,N E I L,P F J K,P D E J,P K Q S,P Q S T,P B F G,P G M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k F J O,k G M F,k E M L,k G L F,k A E J,k M R T,k G G E,k G O D,k J O T,k I O B,k D O R]), ([P B F G,N M O Q,P D E J,N E F G,P Q S T,P K Q S,N Q R S],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A F Q,k B R T,k E M L,k F D R,k I K R,k B L K,k G L F,k G F E,k G J T,k B R S,k D B T,k A Q M,k E I R,k A K O,k M S F,k E K F,k O R O,k D J G,k I I M,k O R Q,k D E S,k O R R,k E J J,k G T J,k M L M,k A I S,k J E F,k I T J,k D O R,k E B E,k I O B,k K B S,k F K B,k F B R,k L A R])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N M O Q,N E F G,N Q R S,P Q S T,P D E J,P K Q S],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k O R S,k E T K,k F F I,k I K R,k G F E,k I T B,k O E G,k G F F,k D B T,k A S Q,k B B K,k I D J,k I D O,k D E F,k A S R,k E Q T,k O A G,k E O O,k A K O,k E Q E,k O O F]), ([N B G M,P L Q R,N J M R,N L Q S,N G J L,P D E J],[k A A J,k A A K,k A A M,k J E G,k J D G,k J A E,k K Q M,k E D Q]),
  ([N B G J,P L Q R,P A B F,P F G J,P D E G,N E J K,P M R T,N L Q S,P B G M],[k A A B,k A A J,k A A M,k B A J,k E Q E,k I E I,k D O A,k J A E,k F M F,k E D Q,k K O R,k K Q J,k J B B,k L I L,k F L B]), ([P L Q R,N L Q S,N B F J,P F G J,P M R T,P A B F,P D E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A G I,k B R T,k E T K,k B B K,k B L K,k G F E,k F A L,k I F L,k I F B,k A S Q,k I E I,k A T F,k E A T,k O S A,k E M E,k O S B,k J D D,k F L B,k L I L,k L I S,k K Q J,k I T S,k E D Q]),
  ([P B G J,P O Q R,N B F G,P Q S T,P D E G,P F G J,P M O Q,N E I L,P M R T,P M O R,P B E G],[k A A A,k A A G,k A A J,k A A K,k A A M,k D M F,k F L M,k G R E,k J D D,k I S S,k A B F,k A B R,k F K L,k F L B,k D L T,k F M Q,k L A T,k L I L,k J G L,k E T Q,k M M K,k O A K,k E B Q,k E M K,k J E M,k L I T]), ([N F M R,N G K R,N I O S,N E G K,N D E I,P Q S T,N Q R S,P B D I,N B G J,P F G J,P J Q R,P M O R],[k A A A,k A A J,k A A K,k L I Q,k B J E,k I D O,k J I T,k L A T,k E G R,k E T Q,k K O F,k O A K,k E B S,k D B E]),
  ([N G K R,N I O S,P Q S T,P F G J,N D E I,P B D I,N G K Q,N G M O,P A B G,P M R S,P R S T,P A B F,N B G J,P M O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k O K E,k O Q A,k O R L,k B R T,k B L K,k I D O,k D K O,k A E S,k G F E,k I E A,k B R S,k B L J,k A F G,k A S Q,k B A O,k E B E,k A K L,k E Q S,k O S F,k F L A,k F T G,k J B B,k I Q S,k K E O,k J J B,k E G R,k K O F,k E B S,k D B E,k M O J,k O A K,k J B M,k E F T]), ([N G M R,N D E I,P Q S T,P B D I,P A B G,P R S T,P A B F,P F G J,P F G K,N G M O,N B G J,P M O R,P G I O,P O Q R,P I L S,P G I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k O Q A,k O R L,k M F Q,k A A E,k M I D,k B R T,k B L K,k A E S,k G F E,k D G A,k I G B,k E B Q,k B R S,k B L J,k A F G,k D F T,k E B E,k A K L,k I E E,k K S L,k O S G,k I G D,k E O T,k I E D,k L I L,k F L A,k F T G,k J B B,k I Q S,k K O G,k J J B,k M O K,k E G R,k E B S,k K O K]),
  ([N B F G,P F G M,P R S T,P Q S T,P G I O,P G I L,P M O Q,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k O O K,k O R L,k E T K,k D M F,k B L K,k I S S,k A A D,k D K O,k A E S,k G F E,k I T B,k F K K,k B L J,k A E R,k A S Q,k B B I,k I D K,k I D L,k I D O,k A S R,k I G B,k F G F,k M S L,k O A G,k A F T,k A K O,k B O I,k D I I,k I F B,k O S D,k B Q L,k F E K,k K I L,k D O R,k E B G,k E B K,k O E I,k M D S,k D L F,k F I I,k O S E,k I O F,k O S I,k F M F,k I G Q,k J D G,k E Q O]), ([P A B F,P B F G,P Q S T,N E F G,P K Q S,P F G M],[k A A J,k A A K,k F J T,k B L K,k M L G,k B L J,k E J F,k F J M]),
  ([N M R T,N D E I,P Q S T,N G M Q,P M O Q,N E F G,P D E J,N A B F,P B F G,P K Q S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B Q L,k O B L,k E J J,k A F Q,k M S L,k E T J,k B L K,k G L F,k A E J,k G J T,k M F R,k B L J,k A Q M,k A K O,k G G G,k G L M,k E K F,k G E B,k E E D,k G O F,k M E G,k I O B,k F E E,k D O R,k K E Q]), ([P L Q R,N G M R,P Q S T,N E F G,P B F G],[k A A A,k A A B,k A A J,k A A K,k B R T,k E T K,k B L K,k G L F,k M G F,k B L J,k E I R,k E J D,k M G B,k G L Q,k F A L,k O A G]),
  ([N B G J,P B F G,P K Q S,N Q R S,P D E J,N E F G,P Q S T,P F G M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O R S,k A G R,k O S K,k E M L,k E I L,k E I M,k I K R,k G L F,k G F E,k I T I,k A G O,k I T J,k D B R,k E I T,k E K F,k F F M,k G M G,k O S L,k G M L,k O S M,k F E K,k K J M,k D O R,k E B G,k I O B,k I O F,k M E B,k G O I,k A D F,k F I I,k F M Q,k M F Q,k M G D,k J I B,k O O B,k E O O,k O A K]), ([P F G M,N E F G,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O K E,k O O K,k O R L,k E M L,k E T K,k E I L,k E I M,k B L K,k D B F,k A E J,k D K O,k G F E,k I K R,k B B O,k B L J,k G F F,k O R T,k A S Q,k D B T,k G B B,k A Q O,k M S F,k E K F,k D J G,k O S J,k I I M,k G L F,k O S O,k D E S,k E I R,k A G E,k A I R,k G R B,k G R E,k A I D,k G S R,k M S L,k O A G,k G Q D,k E J F,k G M L,k E Q E,k G G D,k O S M,k J L L,k J O T,k F E K,k F O B,k K G B,k I Q O,k D O R,k I O M]),
  ([N E I L,N B F J,N O Q S,P J O Q,N E F G,P B F G,P G R T,N Q R S,P D E J,N J K Q,N D E I],[k A A A,k A A M,k D O R,k E B G,k I O B,k M M D,k F K I,k F I I,k K L J,k L I F,k E D R,k J E O]), ([N E F G,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O K E,k O Q A,k O R L,k O S Q,k E M L,k E T J,k B L K,k A A D,k D K O,k A E S,k G F E,k I K R,k A R D,k E J I,k E J J,k E J L,k K T S,k O E G,k K B R,k B L J,k O R T,k A S Q,k D B R,k A Q M,k B D F,k B O I,k B O O,k B Q J,k I K D,k I M J,k M M E,k A Q O,k F B B,k F B D,k E K F,k E J D,k G S R,k M L R,k B Q E,k B S Q,k E K R,k O Q M,k F T T,k A I R,k G O A,k F B G,k J D S,k J E F,k I T J,k B F D,k O S R,k K B T,k K D Q,k E G E,k F E E,k I L Q,k L E D,k F E T,k J T R,k K F Q,k D L I,k D O T,k J A D,k I O B,k I R F])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P A B G,P L Q R,P D E J,N F G M,N F G R,N F G T,P Q S T,P K Q S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E T K,k I K R,k D B F,k F L M,k D B R,k G F F,k I T I,k A R K,k E K F,k E K L,k L G R,k L R L,k M S L,k O A G,k L R R,k E L F,k E Q E,k L F G,k L I B,k F M F,k J D G,k J E F,k K Q M,k I T T,k E D Q]), ([N O Q S,P F J K,P E I L,N F G S,N E J K,N L O Q,P K Q S],[k F E E,k D F L,k K E T,k L L G]),
  ([P F J K,P E I L,P Q S T,N F G M,N F G R,P K Q S,N F G S,N E J K,N A B F,P L Q R,P O Q R,N F G T,N F G O],[k A A B,k A A K,k B A J,k E O K,k E O L,k L A R,k L G R,k L R L,k M Q B,k M Q I,k O A G,k O T A,k E Q E,k O A K,k L I B,k E O O,k D M O,k L A I,k L G S,k J E F,k M T G,k G T E]), ([P E I L,N D E I,P K Q S,N Q R S,P Q S T,P E F G,P D E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E T K,k I K R,k B L K,k D B F,k G F E,k G A K,k G A L,k G A O,k G A Q,k G A R,k I S Q,k I S R,k G F F,k K J M,k G I D,k F E K,k O S T,k A B K,k I M T,k D O T,k K J O,k F E T,k O T B,k E K F,k G B B,k I T I,k G R B,k G R E,k M S L,k O A G,k G S E,k E Q E,k L G E,k G R L,k E L F,k J Q E]),
  ([P B G M,P O Q R,N E J K,P Q S T,P E F G,P A D E,P M O T,P M R T],[k A A B,k A A J,k A A K,k A A M,k A A O,k F O I,k F O O,k I M T,k A D F,k F L M,k F L T,k F M F,k I T I,k E R K,k L F I,k E K F,k F M Q,k L A I,k L R L,k J G K,k E O O,k E L Q,k O A K]), ([N J K O,P B D I,N B F J,N F G R,P O Q R,N I O Q,N K M T,P Q S T,N D J K],[k A Q E,k E G S,k O A K,k E G O,k E I G,k J E Q,k L I F]),
  ([N D E I,P Q S T,P D E J,P E F G,P K Q S,N Q R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A K S,k O T D,k I K R,k A E S,k G F E,k F I R,k G A K,k G A L,k G A O,k G A R,k D O R,k E B G,k O E I,k D B R,k I M T,k M M D,k D L F,k F L M,k F I I,k I T I,k E K F,k E K L,k L A R,k L G R,k L R L,k M R T,k M S L,k L R O,k L R R,k O T E,k J D G,k J D O,k J D S,k J E F,k B A T,k E Q I,k M M O,k O T F,k D D B,k L A I,k E Q R,k I M J]), ([P J K O,P M O Q,P Q S T,N I K O,P B G J,N J K Q],[k A A J,k B S D,k D D B,k J I E,k F B G,k I A K]),
  ([P O Q R,N D G J,N O Q S,P B G J,P J O Q,N F G M,N G M R],[k A A O,k G S G,k L F I,k J R I,k E L Q]), ([P Q S T,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O K E,k O Q A,k O R L,k O S S,k B R T,k E M L,k E R T,k E T K,k B L K,k D B F,k D K O,k G F E,k I K R,k G A J,k G A K,k I S Q,k B R S,k G A S,k G F F,k O T G,k D B R,k G I D,k E J S,k G E L,k I T J,k F B D,k A I R,k A I S,k G Q T,k G R B,k G R E,k G S R,k G T J,k M R T,k M S L,k O A G,k G R S,k G S E,k E Q E,k F A S,k F B E,k B Q L,k G T K,k L A F,k O T I,k B A M,k E O O,k O A K,k E Q R,k O T J,k F I I,k M M D,k E K A,k L B E,k E O D,k F E K,k J Q F,k G R L]),
  ([N J K Q,N E J K,P B G J,N F G M,N O R S,N O S T,P I O Q,P R S T,P L O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K J O,k K J Q,k E S B,k M M D,k B A J,k E O K,k E O M,k A I R,k A S Q,k B L K,k F L M,k G R B,k G R E,k J E G,k A E J,k E O I,k E R F,k E R G,k G A S,k G S J,k I T L,k B L J,k O A I,k M R A,k E K A,k A E K,k B D F,k E Q F,k G T K,k G I D,k E J D,k L E S,k L E T,k L F B,k I M T,k E O F,k D R E,k D O T,k J A O,k J Q D,k J Q G,k J O B,k G G M,k F O D,k E K F,k I Q M,k I O J]), ([N E J K,N F G M,N J K O,P B G J,N O R S,N O S T,P I O Q,P R S T,P L O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E D A,k O T K,k O T L,k B S F,k E S A,k E O K,k A I R,k B L K,k G R A,k D K Q,k G R I,k B S E,k G A S,k G S J,k B L J,k F G I,k D K S,k F G G,k F D M,k E J T,k B D F,k G S A,k L B F,k E J D,k O Q J]),
  ([N F G M,P B G J,N E F O,P L O Q,N J K O,P R S T,N O R S,N O S T,P I O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T M,k B S F,k B R T,k E T J,k F L M,k G R B,k J E G,k K T S,k A E J,k G F E,k K D A,k F B J,k A G G,k A E I,k I M T,k A F R,k D Q B,k D Q D,k G L B,k A R Q,k F A I,k L F D,k M R A,k G T K]), ([P G M R,P M Q R,P F G M,P M Q S,P B F M,P L O Q,N O S T,N K M R,P B G M,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k B E L,k G T K,k E T J,k G A K,k B E K,k M R A,k E I L,k G B S,k E R G,k F E J,k K G T,k M E B,k F K R,k G M G,k D M F]),
  ([P A B F,P E I L,P R S T,N E F K,N F M R,P L O R,N D G J,P I O Q,P J Q S,P B G J,P M S T,P F J K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k B R T,k E M L,k E T L,k F K K,k G R E,k J D D,k A A D,k D J I,k A G G,k I T F,k O A I,k F L D,k F K T,k L I L,k F A O,k L M F,k F A E,k M M I,k M M K,k L I M,k J T D,k D G R,k E E S,k D L I,k L E L,k J A A,k D Q L,k E G K,k A D L,k K L K,k K L R,k L T I,k F Q F]), ([N D E J,N G K Q,P J O Q,P M R S,P R S T,P B G J,P L O R,P J O R,N E F G,N E F K,N D G J,P I O Q,P J Q S,P F J K,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D J L,k E J F,k B R T,k E F Q,k E T L,k A Q J,k E I M,k B L K,k G R E,k J D D,k J E G,k A E J,k D J J,k A K R,k A Q I,k B L J,k O A I,k G Q M,k G T K,k E B G,k G G D,k F A O,k M F Q,k O T R,k D G R,k D M F,k G L F,k E E B,k G R K,k J M T,k E D D,k F O D,k K M B,k I Q J,k D O M,k D O T,k G D Q,k K I M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F G J,P F G K,P D E J,P M R S,P R S T,N E I O,P B G J,P J O R,N E F G],[k A A A,k A A B,k A A K,k A A M,k A A O,k E I S,k E I T,k E M L,k A E J,k B L J,k J O A,k G G D,k F O D,k J O T,k I Q O,k D O T,k I O M]), ([P B G J,N J K O,P I O Q,P J O Q,N O S T,N O R S,P L O Q,N E F O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O T K,k O T O,k B S F,k E T J,k A I R,k B L K,k G R A,k G R B,k J D D,k J E G,k A E J,k A A D,k D K Q,k G A K,k F B J,k G S J,k B B O,k B L J,k F G I,k D K S,k F G G,k E I L,k E J D,k B G G,k O T Q,k B B J,k G G D,k G B I,k B R F,k A L T,k M E B,k A L S,k F E G,k F E J,k D L A,k M R A,k M R G,k G I D,k D J L,k G Q M,k G R I,k D J J,k L I R,k B S I,k F B O,k O T S,k G F E,k K J O,k O T T,k G L F,k D M F,k I S S,k O T R,k E B G]),
  ([N G M Q,P I L O,P L O Q,P F J K],[k A A A,k A A G,k A A M,k A A O,k M E B,k M M D,k E I L,k L B J,k G A K]), ([P E F G,P G M Q,P F J M,N Q R T,N O Q R,N Q R S,P J K Q,P F J K,P A D E],[k A A K,k A A O,k F G L,k F O K,k F O L,k L D S,k L D T,k L G T,k F G F,k O O O,k L I E,k O Q J]),
  ([N F G M,P D E J,P A D E,P G Q S,P F J K,P I L O,P L O Q,N E F G,P E I K],[k A A K,k O E G,k K B S,k M M G,k G O E,k L D S,k I O B,k F K E]), ([P B F G,P D E J,N Q S T,P A D E,P F J K,P G M Q,P F G M],[k A A K,k F J Q,k G M I,k I O B,k F G I,k G O E]),
  ([P D E J,P B D I,N Q R S,N Q S T,P A D E,P G Q S,P I L O,P L O Q,N E F G,N B G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I O F,k M M D,k B R T,k E M L,k E I L,k B L K,k I T I,k B R S,k I T J,k M E B,k E K F,k E B E,k Q A E,k Q A F,k I T B,k I D K,k I D T,k F G F,k F D L,k F M A,k I E R,k O Q O]), ([N E I L,N B G J,N Q R S,N Q S T,P L O Q,P F J M,N Q R T,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E F Q,k E M L,k B L K,k G B B,k A A D,k I T J,k E K F,k D O R,k E B G,k E B L,k O E I,k M M D,k Q A B,k D L F,k Q A D,k E I L,k M K S,k B R G,k Q A G,k E B T,k K D A,k K F R,k L K Q,k B E E,k F Q K,k K K K,k F G F,k G M G,k D M F,k I T D,k F K R,k I E R,k J B L,k M M F]),
  ([N K M Q,P F G M,P E J K,P L O Q,P E I L,N O S T,P R S T,P G M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k O T K,k E T J,k G A K,k D K Q,k F G I,k D R B,k F G G,k L O R,k L Q O,k B R F,k G D I,k F S F,k I G Q,k K K J,k K R L,k F E J,k M R A]), ([N B F G,P E J K,P E I L,P F J K,P K O Q,P L O Q,P R S T,N O S T,P G M Q],[k A A J,k A A K,k A A M,k A A O,k O T K,k I S R,k D K Q,k K D A,k D K S,k Q A J,k D B T,k I D K,k K K K,k D T F,k G D G,k O K L,k L K G]),
  ([P F G M,P E J K,P J O S,P F J K,P G M Q,P B F G,P L O Q,P E I L,N O S T,P R S T],[k A A K,k A A M,k A A O,k F J Q,k O T K,k Q A J,k D K Q,k G O E,k K K K,k D K S,k D M R,k G D G,k L K S]), ([P E J K,P G M Q,P E I L,P I O Q,P R S T,N O S T,N D E I,P F J K,P L O Q,P F I L,P J O S,P K O Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k O T K,k Q A K,k B R T,k E T J,k E T L,k B A L,k A A D,k D K Q,k Q A L,k B A K,k D K S,k K D A,k G A M,k G A O,k G A R,k E R Q,k L D R,k L G R,k L R L,k B R B,k F E J,k O A I,k M R A,k M R G,k F A O,k G T K,k L S J,k J D E,k J D I,k J E D,k K L R,k K M B,k K M I,k E G K,k J S F,k I T R,k D L I]),
  ([P E F G,P G M R,P E I L,P F J K,N D E I,P F K M,P R S T,P I O Q,N E J K,P L O S,P L O Q],[k A A B,k A A K,k A A M,k A A O,k O T K,k D S S,k E B T,k E O K,k E O M,k F I R,k G A M,k G A O,k G A R,k D K Q,k A E Q,k L E D,k L G R,k L R L,k D K S,k M R A,k O A I,k M R G,k G A A,k G T K,k L S J,k L G T,k J D E,k J D S,k J E F,k K J O,k K L R,k J T R,k D O T,k E G K,k D L I,k I O B,k J A D,k I R F]), ([N F G M,P D E J,P F K M,P F J K,P G M R,P R S T,N D E I,P L O S,P I O Q,N E F G,P L O R,P F Q R,P E I L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B D D,k O E G,k K B T,k E T I,k E T J,k A A D,k E J D,k E G E,k B T G,k M K K,k G O B,k B F K,k L G R,k L I G,k K F Q,k F D D,k D O T,k O K G,k G A A,k G T K,k D L I,k J E F,k J A D,k I O B,k I R F]),
  ([P G M Q,P F J K,P R S T,P F K M,N D E I,P I O Q,P E I L,P L O Q,N O S T,N O R S,N J K O,P F I L,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O T K,k B S F,k E T J,k B L K,k A E J,k A K D,k A A D,k D K Q,k F B K,k B L J,k A L S,k D K S,k Q A M,k B O I,k D L A,k E B T,k K E T,k G I D,k F E G,k F E J,k A K L,k M R G,k B Q D,k B Q B,k B R B,k G E J,k Q A O,k A R E,k E L R,k Q A Q,k B E L,k G G F,k I G Q,k M R A,k I D L,k I T B,k G L M,k G O B,k E E D,k M K K]), ([N E J K,P M R S,P R S T,P F J L,P J L R,P B G M,N A B F,N B G J,P I O Q,N J K Q],[k A A A,k A A M,k E D B,k K J O,k E M O,k I T J,k D O T,k I O B,k I O F,k J M R,k A D F,k F O D])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P F G M,P B F G,P R S T,P J O Q,P J O S,N E F K,N B G J,P I O Q,P L O S,N G M Q,P L O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A G R,k O T K,k J A R,k B R T,k E M L,k E S R,k E T J,k G L F,k G A K,k I T I,k A G O,k D K Q,k B L J,k I T J,k M E G,k E I R,k E I T,k E J A,k K B O,k O D Q,k D K S,k E J D,k M E F,k F A O,k M R G,k A G K,k F J M,k G L M,k E K G,k G L T,k M R A,k B L R,k G Q M,k Q A S,k G F E,k E D D,k K L M,k K M B,k G Q E,k M G T,k J M M,k F O D,k I Q J,k D O M,k D O T,k G D Q,k K I M]), ([N A B F,N F G M,P R S T,N G M Q,P L O Q,N B G J,P F I L,N F J O,N F I O],[k A A A,k A A B,k A A K,k A A M,k A A O,k O T K,k L B G,k D M R,k D M L,k B R T,k E T J,k E T L,k I T I,k F E M,k J A I,k E K F,k D G S,k M E F,k G O F,k G O I,k J E F,k E K G,k M R A,k O A I,k G T K,k F A O,k L F B]),
  ([N G M R,N L R S,N B F J,P B D I,P F I L,N F G M],[k A A A,k A A B,k L E S,k B R T,k E G K,k F A O,k J A A,k L F B]), ([N F G M,P E I L,P R S T,P F I L,N G M Q,P L O Q,N B G J,N E F O,P J O Q,P I O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k D S F,k E J J,k L B G,k L B L,k L B I,k E M L,k E T J,k E T L,k B L K,k I T I,k A A D,k G A O,k G A R,k F E M,k A R I,k Q B A,k I T J,k M E G,k B L J,k E K F,k D G S,k A B I,k O K G,k F K K,k L G R,k L R L,k D L I,k M R A,k O A I,k L S J,k Q B B,k F M E,k A J B,k J D E,k J A K,k K L R,k E G K]),
  ([P K M R,N G M Q,P I O Q,P R S T,P L O Q,N B F G,N E F G,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O T K,k B R T,k E F Q,k E T J,k D R B,k B L K,k I D L,k A A D,k M E G,k B L J,k D T F,k I T B,k I T D,k D T J,k G I G,k M E F,k E B T,k D L I,k F A J,k K R L,k J T G,k M T R,k F S F,k L Q K]), ([P G K Q,P E G M,N G K L,P K Q R,P M R S,P R S T,P F G K,P K Q S],[k A A M,k A A O,k L I R,k L Q K,k G Q M,k G D K,k J B B,k K R E,k E A T]),
  ([P D I O,P J O S,P R S T,P M R S,P I O Q,P J Q R,P A B F,N G K L,P K Q R,P F G K,P K Q S,N G M Q,N E F K,N D E I],[k A A G,k A A J,k A A K,k A A M,k A A O,k O K G,k B L K,k I K J,k A K D,k A K E,k A A D,k K G D,k K J A,k B L J,k D E Q,k A L S,k A Q I,k B I L,k Q B F,k D L A,k J T G,k K I M,k G I D,k J A S,k J B J,k G D Q,k J T D,k G L E,k A B R,k F K R,k D O M,k K S G,k F O D,k K G O,k E A R,k J M J,k F Q F,k M G T,k L T I]), ([P B F M,P F K R,P R S T,P F G J,P I O Q,P E I O,P M R S,P A B F],[k A A A,k A A J,k A A M,k A A O,k O T K,k G Q M,k O B F,k L I L,k F K S,k F A E,k K G O,k L T I,k G D A]),
  ([P E I O,P B D I,P R S T,P F G J,P I O Q,P M R S,P A B F,N G K L,P K Q R,P F G K,P K Q S,P I O R,N E F K,N G M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K L L,k K J A,k E F Q,k B L K,k Q B I,k Q B F,k B L J,k J B A,k K I M,k K D J,k J B R,k I T A]), ([N B F M,N B G J,P A D E,P M R S,P R S T,P L O R,N G K L,P B D I,N L R S,N G M R,P E I L,P F K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A I F,k B R T,k E F Q,k E T J,k B L K,k J B A,k F A O,k B L J,k K D J,k I T A,k J B R,k E A T,k J B B,k K O I,k K O M,k E G K,k I T R,k J A D,k J A K,k J B T,k L J J,k E B T,k F T G,k I O F,k I Q S]),
  ([N J K O,N O Q R,P I O Q,N O R S,P L O Q,P J O Q,N E F O,N O S T,P K O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O T K,k Q A A,k B S F,k E F R,k E M M,k E S A,k B R T,k E T J,k E T L,k B K O,k D B F,k D B M,k A E J,k A A D,k D K Q,k I T I,k F B K,k I T J,k A E I,k I T K,k D K S,k E K F,k E K K,k A L S,k B G G,k B G Q,k Q A I,k D L A,k G B I,k G B L,k A R G,k Q A R,k M E G,k Q A B,k Q B D,k F E G,k F E J,k G A K,k M R G,k Q A T,k E J D,k D M F,k Q B E,k M R A,k I G Q,k M F L,k B S G,k F D O,k F B L,k Q B G,k D L I,k E G Q,k I T D,k I D O,k Q B J,k O A I,k D O T,k F A O,k Q B K,k F L A,k L I L,k L I M,k F A E,k J A F,k J A G,k E G K,k D M A,k K L K,k K L R,k L T I,k F J B]), ([P M R S,P B F M,P F M Q,P R S T],[k G Q M,k O T K,k B J L,k D K Q,k O B D]),
  ([N B F G,P G M Q,P F J K,P K O Q,P L O Q,P R S T,N O S T,P E I L,N F G J],[k A A B,k A A M,k Q A K,k I T B,k E B T]), ([N O Q R,N O S T,P K O Q,P R S T,P L O Q,P I O Q,N O R S,P J O Q,N E F O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B L,k B R T,k E M L,k E T M,k E T O,k D K Q,k B L O,k G R F,k I D Q,k M E E,k B R S,k D K S,k B L M,k I T I,k I T J,k E K F,k E B E,k B G I,k L D T,k Q A I,k G A M,k Q B O,k G L R,k E J D,k M I R,k M K T,k B F M,k L K R,k G O B,k G D G,k M K G,k K K I,k F D K]),
  ([N O Q S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k D S K,k E M L,k E T J,k F G S,k B L K,k A A D,k D K K,k E S M,k F F B,k F F S,k F G M,k F I K,k O B S,k B L J,k D K I,k G D B,k Q B Q,k I K M,k I L I,k I L Q,k M Q I,k Q A A,k I A T,k I T I,k I T J,k D L B,k E K F,k E K K,k F S S,k L G R,k B G G,k A E A,k G A O,k E I L,k E J D,k I J S,k G L M,k D S G,k E B G,k Q B E,k Q A R]), ([P L O Q,P R S T],[k A A A,k A A B,k A A J,k A A K,k O T K,k Q B R,k E T J,k D K Q,k M R O,k D K S,k I K S,k D K A,k D D A,k M Q I])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N O S T,N F R S,P G J L,P O Q S,P F G K,P E I L,N E F M,P D I L,N D G K,P F G M,N L O S],[k A A A,k A A B,k A A I,k F E J,k B R T,k E T K,k F I B,k J R L,k K E F,k L Q M,k L Q J,k L R B,k M T I,k M D O,k F A M]), ([P F M O,P M O R,P B D G,N G M Q,P D I L,P G J L,N Q S T,N K M O,N F R T,P O S T,N F R S,P O Q S],[k A A A,k A A B,k M B B,k L R B,k B R T,k E T K,k M Q J,k F A L,k F E M,k M D O,k J T K,k G I Q]),
  ([P K M R,P F G K,N D E J,P E I L,P B D G,N G M Q,P D I L,P G J L,P F G M,P R S T,P A E F,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O O E,k Q B R,k Q B S,k B R T,k E B T,k E I M,k B B J,k B L K,k F A F,k F S J,k K R L,k L G R,k L J D,k L J Q,k B L J,k F S F,k G D L,k G B S,k G D D,k G I G,k M A R,k M B G,k K F J,k M K E,k M K I,k F I A,k Q B T,k Q D A,k K E F,k K E I,k D A K,k D R R,k F E M,k M K J]), ([N I L Q,P J L Q,P R S T,N K M R,P F G M,P G J L],[k A A A,k A A B,k O T K,k E T K,k D K Q,k F E M,k F E L,k M R B,k M G B,k I G Q]),
  ([N F M O,P J L S,P G J L,P R S T,P B D G,P D G O,P E J K,P J K R,P F G R,P A B F,P E I L,P I L O,P I L Q,P F I L],[k A A M,k A A O,k Q B R,k J E T,k K E F,k L D J,k A B R,k G B S,k G D A,k F M R,k B E K,k J G K,k M I E,k K M O,k F O D,k L T L,k J M K,k M I J]), ([P J L Q,N F R S,P R S T,P G J L,P A B F,P B D G,P E I L,P E J K,P D I L,N E F G,N G M Q,N K M R,P F G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B R,k Q B S,k B M G,k Q D D,k B R T,k E I L,k B L K,k G F E,k D K Q,k B M F,k D A M,k J T K,k K F M,k B B O,k A K F,k D K S,k F I J,k K D Q,k B D O,k B G G,k E E J,k L Q R,k G B O,k G B I,k J T O,k A R G,k K G B,k O L F,k L Q T,k E L R,k E L T,k D I G,k B F K,k B I M,k D I F,k B I O,k F A R,k F A E,k Q D E,k G B Q,k L R B,k K G M,k M D L,k B J M,k G I Q,k J F Q,k B J T,k F I A,k A B S,k M I E,k F O F,k J O D]),
  ([P F M O,P L Q S,P R S T,P E J L,N F M R,N F M S],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B J G,k B A J,k B R T,k E T K,k G B Q,k M Q J,k K M B,k I D A,k F A O,k O A T]), ([N F R S,N K M R,P R S T,N D E J,P G J L,P A B F,P B D G,P E I L,P D I L,N E F G,N G M Q,P F G M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q B R,k Q B S,k B R T,k E B T,k E T K,k E T L,k B L K,k A K F,k F A F,k Q D F,k B B O,k B L J,k E E J,k E D E,k F A K,k F A L,k B G G,k M R B,k G B I,k B J T,k I G Q,k K E B,k B K A,k M G F,k L M S,k Q D G,k E J D,k E T Q,k B I E,k K E I,k L J E,k M Q B,k G D A,k M R F,k L S S,k I A L,k L T L,k O A I,k J G K,k F A O,k K M Q]),
  ([P L Q S,N G M R,N F M T,P R S T,N F M R,P J L R,N E F O,N E F K,N D E J,N G M S,P G J L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k M J D,k B R T,k E B T,k E T K,k M F R,k A E J,k D K Q,k E D E,k F A F,k M R B,k A E I,k F I J,k K M B,k K M Q,k K E B,k A F S,k L T L,k L J L,k G L E,k M R F,k E T Q,k K S I]), ([P E F M,N F M O,P R S T,P B D G,P G J L,P A B F,P E I L,P D I L,N E F G,N I O Q,N D E J,P F G M,P F R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k A Q S,k F L L,k L R E,k B R T,k E T L,k B L K,k A K F,k A K I,k G B S,k G B T,k G D A,k D K Q,k B B O,k E E J,k A K Q,k A I L,k L R F,k L S T,k F F A,k L R G,k B G G,k L T D,k J M A,k G J E,k G B I,k O A I,k F A O,k M F A,k A J T,k J G K,k Q D J,k D I G,k F E M,k D I F,k D A K,k K I F,k F A R,k K D Q,k B K D,k L I T,k L T L,k J T O,k M I J,k J M B]),
  ([N F M O,N K M R,P R S T,P F G M,P G J L,N D E J,P E I L,P B D G,P A B F,P D I L,N E F G,N I O Q,P F R S],[k A A A,k A A B,k Q B S,k Q D K,k B R T,k K E F,k F A F,k D A K,k K E I,k Q D D,k E D E]), ([N F M R,P L Q R,P R S T,P E J L,P F M O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B J E,k B A J,k B R T,k E T K,k G B Q,k M Q B,k K M B,k I D A,k F A O,k O A T]),
  ([P L Q S,P F G K,P D I L,P F M O,P R S T,P B D G,N D E J,P G J L,N K M R,P F G M,P E I L,N E F S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k K T D,k B R T,k E B T,k E T K,k B L K,k D K Q,k Q D D,k F A F,k B A L,k I F M,k K T K,k M R B,k B L J,k F E L,k E D E,k B A K,k I G Q,k Q D M,k M G A,k F T G,k G Q M,k L T S,k M B E,k J B E,k J B J,k G D F,k G D L,k D Q E,k K F J,k M Q B,k B Q R,k I J O,k K E S,k F E G,k M R F,k I Q T,k J R L,k E A T,k K R D]), ([N G K L,P G J L,P R S T,P D I L,N G M Q,N D E J,P E I O,N B F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k D T J,k D T O,k B R T,k D M F,k B L K,k I S S,k I S R,k A A D,k D K Q,k B B J,k B B O,k B L J,k A K D,k O E I,k D R B,k D K S,k F I J,k B G G,k A L S,k G B I,k D L A,k O L F,k Q D B,k E L R,k Q D I,k B K M,k F L L,k F S F,k B K L,k A I Q,k K R K,k G D M,k Q D L,k G B Q,k Q D O,k D I G,k F E M,k D I F,k D A K,k J T K,k K G M,k K I T,k F A R,k J M A,k A I K,k B J J,k M I Q,k M I E,k J B B,k J B J,k L T S,k E A T,k J Q Q,k J T F,k G D F,k K R G,k B Q A,k K I A,k J T O,k I B O,k A I M,k J M B,k F A E,k J F Q,k M I J,k M E T,k I J O]),
  ([P M O R,P I L Q,P D I L,P B D G,P E G O,P A B F,P R S T,P F M O,P J L Q,P G J L,P J L S,P D G M],[k A A M,k A A O,k Q B R,k I J O,k G I Q,k D J Q,k M I J,k M D O,k L R B,k F L L,k G D K,k J M B,k K R G,k J T O]), ([N L Q S,P F M R,P G J L,P R S T,P B D G,P E I L,P A B F,P J L R,P D I L,P F M O,N G M Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k O T K,k Q B S,k M F F,k B R T,k E R T,k G B Q,k D I G,k D K Q,k F E M,k F F K,k G A S,k D I F,k F I J,k D A M,k J T K,k K G M,k K I T,k A Q I,k F A R,k F K R,k J B B,k D O M,k J Q Q,k Q D R,k F I A,k M F A,k J F Q,k A B S,k F L E,k F O F,k K I F,k J O D,k F Q J,k M I E,k L T S])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P F M R,P F M O,P F G M,P R S T,P G K L,P G J L,P B D G,P E I L,P A B F,P D I L,P E J K,N G M Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k B E J,k B R T,k E T K,k E T L,k I M A,k F A O,k Q D S,k D I A,k M K L,k M G F,k M A R,k I G Q,k G D L,k M R B,k K R L]), ([P F M O,N D E J,P R S T,P F G M,P G J L,P E I L,P G K L,P B D G,P A B F,P D I L,N G M Q],[k A A A,k A A B,k A A M,k A A O,k O Q A,k E B T,k E T K,k E T L,k G B Q,k D K Q,k Q D T,k M F G,k D K S,k E L L,k B J L,k I G Q,k K G M,k M G F,k F E K]),
  ([N F M R,P G J L,P F G M,P R S T,N D E J,P E I L,P B D G,P A B F,P D I L,N E F G,N F M O,N G M Q],[k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k B L K,k D B F,k A K F,k D K Q,k B B O,k E E J,k F I J,k B G Q,k L J D,k G B L,k Q D I,k A R G,k E L B,k Q D L,k B G D,k L J B]), ([N F G J,N B F G,N G M Q,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D M G,k D T F,k D T G,k D T O,k Q B R,k Q B S,k B R T,k E F Q,k E T J,k I S S,k I T B,k A E J,k I S R,k A A D,k F A F,k I T D,k A K D,k E B T,k A E I,k B M D,k D L F,k D L I,k A L S,k O E I,k O K G,k D L A,k Q D Q,k B O D,k Q E A,k L B B,k Q E B,k I T M,k B E J,k G B S,k K E F,k K E G,k K E I,k D A M,k E T Q,k D M D,k D S T,k M K M,k Q D D,k M A R,k K R L,k F J E]),
  ([P F M R,N G M R,N G J L,N O R S,P E I L,N F M O,P M R S,P R S T],[k A A J,k A A K,k A A M,k G Q M,k I B I,k Q B S,k J D D,k K D J,k K E F,k J A E,k E A O,k F E G,k E D L,k J B B,k K O Q]), ([N F M O,P E I L,N B F J,P R S T,N D G J,P F G J,P F G M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B R,k Q B S,k B R T,k L A T,k I D L,k I D O,k L A A,k L A B,k D K Q,k F A F,k B S F,k E T Q,k E T R,k G B I,k G B L,k F I J,k L B A,k M R D,k O A L,k E L B,k I G Q,k F B J,k Q E E,k L I L,k L I O,k L J L,k F A E,k E F B,k K E A,k L J I,k F E G,k B G R,k I T T,k E D L,k K L O,k K M J,k L T I,k G D A]),
  ([N F M R,P E I L,N K M O,N Q R S,P F M O,P M Q R],[k A A A,k A A B,k A A M,k A A O,k B J E,k B J L,k E T K,k G B Q,k M Q B,k K G M,k F E K]), ([N I L Q,N G J L,P E I L,P F G M,P R S T,P A B F,P F M O,N K M R,N K M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k E T K,k G B Q,k D K Q,k F E M,k K D J,k F E L,k M Q J,k M R B,k E A O,k M Q B,k F K O,k I G Q,k I J O,k J B B,k J D D,k B Q R,k J A E,k K E Q,k E D L,k F E G,k K O Q]),
  ([N G J L,P E I L,P A B F,N G M Q,P F G M,P R S T,P F M O,N K M R,N K M O],[k A A J,k A A K,k A A M,k A A O,k O T K,k Q E I,k G B Q,k E T G,k K I T,k K D J,k K G M,k E A O,k F K S,k J B B]), ([N G M R,P I L Q,P R S T,P F G K,P G J L,P A B F,N I M Q,P F G J,P G I L,P B D G,P E I L,N G M Q,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k M F O,k K I T,k B R T,k E F Q,k E T L,k B L K,k I D O,k G B Q,k A A D,k D K Q,k E T G,k B R S,k F A K,k A T A,k B L J,k O A I,k K D J,k K G M,k D I E,k E T F,k F I J,k I E J,k L E O,k F A O,k F K S,k D I F,k B J L,k F L E,k J B B,k J B D,k F A R,k Q D S,k E B T,k M I E,k A O M,k D L F,k E G K,k J B T,k F T G,k D L K,k I T A,k J B Q,k I Q R,k J B R,k J F T,k I O A,k E B A,k M E R,k D Q K,k I F Q,k I J O,k J F S,k E G S,k F D I,k I D R]),
  ([P I L Q,P E I L,P R S T,P F G J,P B D G,P A B F,N G M Q,P F G M,N I M Q,P G I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k K I T,k B R T,k E F Q,k E T K,k E T L,k B B K,k G I D,k I D J,k I D L,k I D O,k A A D,k D K Q,k B B J,k O A I,k D K S,k E T F,k F K K,k F A O,k Q E F,k G B Q,k Q E G,k Q E J,k K D J,k Q E K,k I B Q,k M R B,k D I G,k Q D S,k D I F,k D L F,k F A R,k I T A,k L Q I,k J M F,k F L L]), ([P E I L,P B D G,P R S T,P F G M,P A B F,P F G J,N G M Q,N I M Q,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k Q E L,k B R T,k E F Q,k E T K,k B B K,k B L K,k G I D,k I B D,k I D J,k I D L,k A A D,k D K Q,k F E M,k F A F,k B B J,k B L J,k D R B,k F E L,k F I J,k F K K,k M Q B,k Q E F,k F K M,k F R R,k I J O,k Q E I,k J B J,k K D J,k M R F,k I E G,k I D R,k F E G,k E T Q,k I F Q,k J R L,k K E K,k D L F,k J B R,k I T A]),
  ([P M R S,P E G M,P B E G,N E J L,P F M R,P R S T],[k A A B,k A A J,k A A K,k A A M,k F T G,k G Q M,k G J T,k I Q R,k J B B,k D M D,k A K O,k J B T,k E B T]), ([P E G M,P G J L,P F G J,P A B F,P R S T,P B E G,P I L S,P G I L,N E J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F J L,k O T K,k E T L,k I D K,k I D O,k K T S,k A E K,k D T D,k I S S,k F G I,k O A I,k G I D,k G K F,k E Q F,k B L E,k L I M,k Q E M,k Q E O,k D O R,k M I D,k F Q T,k J M F,k A K L,k F L L,k E D G,k L Q I]),
  ([N M R S,N E G M,P F G M,P F G O,P R S T,P F G J,P E I K,N E G O,P B D I,N B F M],[k A A A,k A A B,k A A J,k A A K,k O T K,k Q B R,k Q B S,k E F Q,k B L K,k I D J,k I D L,k I D M,k D K Q,k J B L,k F D D,k M R D,k D F B,k F I J,k J B M,k E F T,k E G D,k K E O,k K O S,k I G E,k I G T,k F A S,k F G D,k I E M]), ([N O R S,N A F M,P F G K,P B D I,P O Q S,N G M R,N B G J,P A D E,N J O Q,N E G M,P E I K,N I O R,N I J O],[k A A I,k A A J,k A A K,k D J Q,k E G Q,k F B J,k F I A,k B L K,k K O O,k B Q R,k B L J,k D S A,k E D J,k K E O,k A D M,k I O F,k F D I,k I R A,k I Q S,k M F S,k J F F,k E G S,k I F Q])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P G J L,P F M O,P F G J,P B D I,P R S T,P A D E,P F G M,P A B F,N D E I,P I L Q,N G M Q,P I L S,P G I L,N E J L,P G L Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k O T K,k Q B R,k Q B S,k B D Q,k A S S,k E B D,k B R T,k E F Q,k E T L,k B B K,k B L K,k I D J,k I D O,k D K Q,k B Q F,k A S T,k B R S,k O A I,k E T F,k F I J,k B M B,k I T A,k E B E,k E Q F,k I F E,k Q E Q,k L I M,k E B B,k K I R,k B S O,k B T A,k L E F,k L E O,k E B Q,k F K R,k F L E,k J B L,k J D D,k J F O,k J F R,k Q E R,k F T G,k I G Q,k K O G,k K O J,k Q E S,k I J O,k F A T,k F B S,k I E Q,k J B M,k M S A,k E G D]), ([N B F M,N I K R,P F G J,P R S T,N M O R,P B D I],[k A A A,k A A B,k A A J,k A A K,k E F Q,k B L K,k I D J,k J B L,k F B S,k F A T,k J B M,k I E Q,k E G D,k M S A]),
  ([P M R S,N M O R,P F G J,P F M O,P A B F,P R S T,P B D I,N E G M,P E I K,P F G M],[k A A A,k A A J,k A A K,k I G Q,k I D J,k K O G,k Q F A,k F K Q,k F L A,k M S A,k L I L,k F A E]), ([P O R S,N E G M,P R S T,P F G J,P E I K,P F G M,P B D I,P D E G,P A D E,P F M O,P A B F],[k A A A,k A A J,k A A K,k A A M,k B D Q,k I J O,k I D M,k Q F B,k D F B,k F A E,k L J M,k F L F,k A I I,k J F O,k Q E R]),
  ([N E G M,P D E G,P B D I,P A D E,N D E I,P R S T,P F G M,P F G J,P A B F,P F M O,P G I L,P I L S],[k A A A,k A A B,k A A J,k A A K,k O T K,k Q B R,k Q B S,k B D Q,k B R T,k E F Q,k B B K,k B L K,k I D J,k D K Q,k B R S,k F I J,k E B E,k Q F D,k F G D,k M I I,k B J E,k F K M,k I E M,k F R D,k J B L,k J D D,k Q E R,k B S R,k F T G,k I F A,k I G Q,k M M O,k E B Q,k K O J,k E G Q,k Q E S,k J F D,k I F E]), ([P F M O,P G I L,P I L R,P A B F,P B D I,P A D E,N D E I,P R S T,P F G M,P F G J,P I L S,P I L Q,N G M Q,N E J L,P G L Q],[k A A J,k A A K,k A A O,k O T K,k Q B S,k Q E T,k F Q B,k D K Q,k K D J,k F I J,k E A O,k Q F E,k F Q S,k I Q T,k M D L,k F T A]),
  ([N F M R,P E I O,P R S T,N E F K,N O R S,P B D I,N B F J,N D G J,P J O R,P F G J],[k A A A,k A A G,k A A I,k A A J,k A A K,k Q B R,k L I O,k F I A,k K B Q,k L I L,k K T S,k D J Q,k E F B,k B J E,k D S O,k F A E,k L J I,k Q E F,k J E Q,k J E R,k E G Q,k D L T,k K L L,k K L S,k L T I,k F J B]), ([N B F G,N G M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D T O,k O T K,k Q B R,k Q B S,k Q E D,k B R T,k E M L,k D M F,k D T A,k D T B,k D T D,k I S S,k A A D,k D K Q,k B B K,k I D L,k I D O,k L A A,k F A F,k B L E,k A K D,k F I J,k B B J,k G B I,k A L S,k F K K,k D L A,k G I D,k Q E M,k A T L,k D O R,k E B I,k E B J,k E B K,k O E I,k B L D,k D L F,k Q F F,k L A T,k L B A,k B S F,k E T Q,k E T R,k M R D,k O A L,k I G Q,k F B J,k M F Q,k E B Q,k Q F G,k F L A,k F Q D,k F T G,k J F A,k J F B,k K D J,k E G Q,k D L T,k D S Q,k K O J,k I Q R]),
  ([P A B F,N O R S,N E G M,P O Q R,P B F G,P F G M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A B K,k A G R,k A Q T,k F J R,k B R T,k E M L,k F I A,k B L K,k K D K,k G A K,k F L M,k E M J,k B R S,k F K M,k B L J,k A Q K,k I T J,k F L A,k F J M,k E K F,k E B E,k E J E,k K E E,k M G G,k F D I,k E T Q,k L J E]), ([N D E I,N G M R,N E F G,P M R S,P R S T,P F J O,N O R S,N F G J,N A B F,N E G M,N G M O],[k A A A,k A A B,k A A K,k A A M,k E J K,k Q B R,k Q B S,k A Q M,k E I R,k E I S,k E I T,k D M G,k A Q S,k E M F,k E B D,k B R T,k D J Q,k E K F,k B L J,k A G R,k K E M,k B R S,k F A F,k M G D,k G Q F,k G Q M,k F B J,k E B E,k M G A,k K M D,k K E E,k F E G,k E D J,k F D I,k K E F,k G F E,k L J E,k D O R,k E O O,k I O B,k I O M,k M G G,k J M S,k E J E,k F O D,k I Q O]),
  ([N G M R,N O R S,N E G M,N G M O,P F G M,P R S T,N F G J,N A B F,P J Q S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E M J,k A Q T,k Q B R,k B B M,k B B Q,k D M G,k B R T,k E M L,k A E J,k G A K,k D J Q,k A R O,k B L J,k A G R,k B R S,k K E M,k E I T,k E K F,k G Q M,k F B J,k M G D,k G G M,k K M D,k E K O,k E D J,k Q F K,k G F E,k I T F,k I T J,k J O T,k J M S,k A I R,k G G D,k F O D,k E J E,k I Q L,k G S M,k I O I,k E O O,k D R K,k G O K,k G E R,k F D I]), ([P B F J,N M R S,P O Q S,P K O R,P F J K],[k A A A,k A A K,k G O K,k G O F,k E T Q,k M R D]),
  ([N K O Q,N D E I,N G M Q,N Q S T,N E G M,N G R S,N A B F,N B F J,N E F G,P B F G,P K O R,N E F M,N F M O],[k A A A,k A A B,k A A J,k A A M,k A A O,k E J J,k A G I,k E T Q,k E T K,k A E J,k E I T,k K E G,k M F S,k B L M,k E B T,k G G G,k G L S,k I O B,k E E D,k D O R,k M K L,k K I T,k F E M]), ([N O R S,P F G M,N E G M,P R S T,N G M Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A Q T,k O T K,k Q B R,k Q F I,k B R T,k E M L,k F I A,k B L K,k K D K,k A E J,k G A K,k D J Q,k A G R,k G L F,k B R S,k K I R,k G M D,k B L J,k A Q K,k Q F J,k F B O,k E M F,k E K F,k Q F L,k G Q F,k B E L,k G G G,k G M K,k G O B,k J O T,k E B E,k K E E,k F D I,k Q F M,k Q F O,k M K M,k M R D,k E E E,k G L M]),
  ([P K O R,N E F G,P B F G,P O R S,P R S T],[k A A J,k A A K,k I M F,k O A L,k B L K,k E J E,k B L J,k G L Q]), ([N G M R,N A B F,P F G M,N E G M,P R S T,N B F J,N G M Q,P G K L],[k A A A,k A A B,k A A K,k A A M,k A A O,k A Q T,k E M J,k O T K,k Q F I,k Q F Q,k E M L,k E T K,k G A K,k D K Q,k A G R,k J A Q,k I T F,k K I R,k M G F,k Q F R,k G Q M,k Q B M,k A B D,k F B M,k F E L,k E T R,k K M E,k K G M,k D M E,k D O R,k I O B,k E B T,k G K M,k K E R,k K M A,k G M F,k F A E,k M S A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P A B F,P O R S,P B F G,P R S T,N E F M,P F G M],[k A A A,k A A B,k A A J,k A R B,k F J O,k F J T,k B R T,k F J K,k O D Q,k M L I,k E I R,k F A O,k E J O,k M F A,k I S E,k G A G]), ([N F M O,N B F J,N E G M,P R S T,N G M Q,P F G M],[k A A A,k A A B,k A A M,k A A O,k O T K,k Q F I,k A Q T,k Q F Q,k E M L,k G A K,k D K Q,k A G I,k E L I,k Q F T,k K I R,k Q F R,k E J A,k I A L,k O B M,k F B M,k G M L,k M E K,k Q F S,k J I A,k E J D]),
  ([N G M R,N B F J,N E G M,P R S T,P F G M,N G M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E M J,k O T K,k A Q T,k E M I,k Q F I,k Q F Q,k Q G A,k E M L,k B L K,k G A K,k D K Q,k A G R,k Q F T,k I J O,k I T F,k B L J,k D K S,k G Q M,k Q F S,k E M G,k E J D,k G M F,k G L K,k M S A,k Q E G,k F A E,k D O R,k K M A,k I O B,k E B T]), ([N B F J,P F G M,N G M Q,P R S T,N E G M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q F I,k A Q T,k Q F Q,k Q G A,k Q G B,k E M L,k E T K,k A G R,k Q F T,k B D Q,k G M K,k G M L,k J O F,k I T F,k A I I,k G M Q,k F O F,k G Q R,k M G I,k M R B,k M S M,k F E M,k F A E,k K I T,k D O R,k I O B,k I R R,k E B T,k K M O]),
  ([P F G M,N E G M,P R S T,N G M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q F I,k Q F Q,k Q G D,k E M L,k E T K,k K D K,k A E J,k G A K,k G L F,k O D K,k A Q K,k Q F R,k E K F,k E T R,k G O D,k J G D,k J I B,k G Q R,k I A L,k E M G,k M Q B,k G G E,k G M F,k F E K,k J O T,k M S A,k K I T,k F A E,k D O R,k J O G,k F O F,k I R R,k I R T,k K M O,k I O M,k E B T]), ([P A D E,P O R S,P R S T,P B F J,P E F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k F O J,k I M T,k F L M,k I T I,k E K F,k G O D,k G O I,k J E F,k O A L,k E T R,k J G J,k O I O,k F M J,k M S A,k L F L,k F A E]),
  ([P O R S,N E I L,P R S T,P B F J,P E F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q G F,k B R T,k E F Q,k E M L,k E R T,k B L K,k A K B,k G A L,k D O R,k B R S,k G A S,k B L J,k A K R,k G E L,k I T J,k E J S,k G D Q,k G F E,k A I R,k G Q T,k G R E,k O A L,k E M A,k E O Q,k A J E,k J I E,k G T O,k I A L,k L F J,k F A T,k F B S,k G R S,k G E Q,k M S A,k E M S]), ([P D E I,N M O T,P M O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k E M L,k B L K,k G E L,k I T J,k F B A,k G R Q]),
  ([N M O T,P M O R,P B F J,P E F G,N E I L,N F G M],[k A A B,k A A J,k A A K,k A A M,k A A O,k Q G I,k E R M,k D O R,k I M T,k F L M,k F L R,k I T I,k J E F,k E K F]), ([N D E I,N E I L,P R S T,P B F J,N G M Q,N F G M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k D O R,k O T K,k Q B R,k Q B S,k E J J,k E R T,k A D K,k D K Q,k I M T,k Q G F,k A D J,k F I J,k F L M,k F I A,k I T I,k Q G J,k E K F,k F K K,k F R J,k G O F,k J E F,k A B B,k F L R,k O I O,k D L T,k L A E,k E T Q,k F B J,k M R D,k F M E,k L F A,k L F D,k M M K,k E E M,k E B Q,k M G D,k J F E]),
  ([N E I L,P B F J,P R S T,N G M Q,N F G M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B R,k Q B S,k E J J,k Q G K,k B R T,k E F Q,k E M L,k E R T,k B L K,k A E J,k D K Q,k E M T,k I S Q,k Q G G,k B R S,k A K R,k G E L,k G E M,k I T J,k G A S,k B L J,k F I J,k G I D,k F I A,k G F E,k F B J,k A I R,k A I S,k G R B,k E J S,k G R Q,k F A S,k B Q L,k L A F,k L A G,k F D I,k D R D,k G R G,k E O O,k G S M,k M R D,k G S D,k G T K,k M M O,k L F D,k E K D,k L E T,k E O I,k J G M,k J R A,k J R K,k F M Q,k G G M,k I Q M,k E K F,k I O J]), ([P L O R,N G M R,N D G J,N F G M,N L O Q],[k A A A,k A A B,k A A O,k L F F,k B R T,k E L B,k F A F,k J Q E,k M G A]),
  ([P B G J,P F I L,N D G J,N F G M,P R S T,P L Q S,P L Q R],[k A A A,k A A B,k A A J,k A A K,k Q B S,k E T K,k G Q T,k G R B,k G R E,k J E G,k M Q B,k M R B,k G T K,k B Q R,k Q G M,k L A G,k F E G,k I A L,k O A L,k J I E,k E T R]), ([P B F J,N E G M,P R S T,N G M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k D S R,k Q F I,k Q G E,k E R T,k E T K,k K D K,k A E K,k Q G L,k G A S,k O D K,k G I D,k K I T,k E K B,k F E K,k F E M,k Q G O,k I T I,k E K F,k G O D,k G O F,k G O I,k J E F,k M Q B,k M R B,k G T K,k B Q R,k Q G M,k K E Q,k L A I,k F E G,k E T R,k O A L]),
  ([P M O T,P B D I,N M O R,P E F G,P F J K,P J K O,P A D E],[k A A A,k A A B,k A A K,k A A O,k O I O,k E F Q,k B G I,k F O O,k J D O,k L R O,k F A T]), ([P O R S,N E G M,P R S T,N G M Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k O T K,k Q G E,k Q G Q,k B R T,k E M L,k E T K,k E T L,k A A D,k D K Q,k D S F,k E J J,k E A A,k B R S,k I T F,k D K S,k G A L,k G A R,k E B E,k L A R,k L R L,k L S M,k O A I,k O A L,k F A O,k E T R,k L A I,k B Q L,k I M K,k F B R,k M Q B,k D D K,k F E K,k L B K,k K I T,k D M O,k D O R,k O E I,k A B I,k D L F,k Q G R,k M S A,k F A E,k L F L,k F M J,k A J L,k J G G,k J D Q,k K M L,k E G D])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P J K O,N D G M,N G M Q,N B G M,N Q S T,N O R S,P F J K,N F G M],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k B E I,k E J J,k L A I,k E F Q,k E T K,k F I A,k B G I,k A E J,k J D E,k A A D,k B E F,k G A O,k B Q L,k L G S,k L I D,k E L G,k M R F,k F A S,k G G R,k F E M,k J D O,k J S S,k D L F]), ([N B G M,N O R S,N B F J,N F G M,P R S T,N G M Q,N E M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B R,k Q B S,k E J J,k B R T,k E A A,k E F Q,k E M L,k M E D,k J J D,k A E J,k J D E,k A A D,k D J Q,k G A O,k G A R,k F A F,k B G I,k I T F,k A L R,k L G R,k B G G,k D L R,k J D L,k A F J,k Q G T,k E T Q,k D E F,k L B M,k M R D,k B Q L,k I J A,k L S J,k L A J,k I T T,k E D L,k K M J,k F E G,k J R D,k D L F,k J D O,k J F I,k M M O,k E G Q,k E B Q,k K L S]),
  ([N J K O,N O R S,N B G J,N F G T,P R S T,N B F J,N F G M,N D G J,P B G M,N K M R],[k A A A,k A A K,k A A M,k A A O,k Q B R,k Q B S,k E A B,k B S F,k E A K,k E T Q,k A E J,k A A D,k D J Q,k F B J,k A I A,k M R D,k G G M,k G T K,k L F A,k L F D,k Q G M,k M M K,k F E G,k D T T,k J R B,k L E T,k D L F,k E G Q,k J E Q]), ([N E G M,N G M Q,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A T I,k D S R,k Q F I,k Q G E,k Q G Q,k Q G S,k B R T,k E T K,k A T G,k A E K,k D S F,k E J J,k A G E,k E A A,k F I A,k Q I A,k G I D,k G A O,k G A R,k L G R,k Q I B,k L A I,k L G S,k F L R,k M R F,k A B I,k F A L,k D M O,k L B K]),
  ([N F G M,P J K O,P R S T,N G M Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k E E F,k Q I D,k B R T,k E R T,k A K A,k B R S,k G A S,k G D T,k G E B,k E J S,k E R L,k L A I,k M F S,k L A F,k E K F,k F D I,k I T I,k I A L,k J I E]), ([N A B F,N E J L,N B M O,P J K O,N B F J,P A D E],[k A A B,k A A O,k I O B,k A D K,k E B T,k A D J,k J G T,k A B B,k D M D]),
  ([P A B F,N A M O,P R S T,P B F G,P F G M,P O R S],[k A A M,k A A O,k I S E,k F J T,k G A K,k M L I,k E J O]), ([N F G O,N B M O,P J K O,N B F J,N A B F,N E F G,P I L O,P J L O],[k A A A,k A A B,k A A M,k K D Q,k K D S,k E M L,k Q I F,k I T F,k D O R]),
  ([P M O R,P O R S,P J K O,P R S T,P B F G,P F G M],[k A A A,k A A B,k A A J,k A A M,k A A O,k G A G,k I A L,k I M S,k O B M,k O B R,k O T K,k Q B R,k Q B S,k B R T,k D B G,k E M L,k E S R,k E T K,k B L O,k G L G,k G A K,k Q I G,k J G K,k J I E,k M D D,k G M L,k G M M,k D K Q,k B K S,k B L M,k A Q M,k O D Q,k I T J,k B D E,k D K S,k F I J,k M I T,k J I A,k E K F,k F A O,k G B I,k E J D,k J I B,k O L F,k M G F,k E L R,k F E K,k D A K,k Q I I,k A G S,k G Q R,k B K D,k K M Q,k K I F,k Q I F,k D O R]), ([P B E J,P O R S,P R S T,P A D E,P E J K,N F O R,N M O T],[k A A A,k A A K,k A A O,k G K M,k M S A,k F A E,k J O E,k K M O,k F O F,k I R R]),
  ([P O R S,P F G M,P B F G,P E G M,P R S T,P J K O],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k A G R,k O T K,k Q B S,k Q I J,k B R T,k E S R,k E T K,k G L G,k A E J,k G A K,k A G O,k D K Q,k D G E,k A E T,k A F Q,k E I R,k K B O,k O D Q,k F I E,k G I D,k F A O,k M F A,k A J L,k B E A,k F J I,k G D T,k G K D,k J F T,k G T O,k B D S,k A K L,k D O M,k G Q R,k M G I,k G B Q,k E B T,k Q I K,k D M D,k K M B,k K M Q,k G Q M,k I R R,k M R B,k F O F,k F A L,k J O I,k K G R]), ([P M O Q,P B M O,P J K O,P E J K,P O Q S,P A D E,P B F M,P O Q R],[k A A O,k F M R,k G Q G,k I Q J,k K E G]),
  ([N M O Q,P G K O,P B F G,N O R S,N E F G,N Q S T,N G M O],[k A A A,k A A B,k A A G,k E T K,k E I L,k M D Q,k M D L,k E J D,k F E M,k G L S,k M R F]), ([P B M O,P A D E,P E J M,P O Q S,P M O Q,P J K O,P B F M,P O Q R],[k A A B,k F M R,k Q I M,k I Q K,k E B T]),
  ([P A B F,P E I K,N O R S,P J K O,P B F G,P G O R,P F G M],[k A A J,k A A M,k A A O,k F K A,k F J R,k G A K,k M F S,k K D O,k F D I]), ([P A D E,P J K O,P B F G,P R S T,N O R S,P F G M,P E J M,P B F M],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k O T K,k Q B R,k B R T,k D B G,k E M L,k E T M,k F I A,k B L O,k G L G,k F O I,k D J Q,k B R S,k G M D,k B L M,k A Q M,k O D Q,k Q I O,k E K F,k F A O,k G Q F,k Q I Q,k J I A,k J I B,k E J D,k I T F,k M I K,k E B E,k Q I R,k Q I F,k K D S,k K E I,k K L F,k J M O,k F Q D,k I Q J,k B E K,k F O D,k M I F])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P F G O,N A D E,P I L Q,P G O R,P O Q R,P B F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k G M O,k E M L,k E S R,k G L F,k A E J,k G A L,k G G L,k K B O,k J O T,k D O M,k D O R,k G E G,k K J I]), ([P J K O,N G M Q,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q F I,k Q I D,k Q I E,k B R T,k D B I,k E M L,k E S R,k E T K,k B L O,k M E E,k B L K,k A E J,k D K Q,k G L F,k A G R,k G A K,k Q I L,k B R S,k B L M,k A T A,k F G L,k A F Q,k A Q M,k E I R,k K B O,k F I A,k Q I S,k E K F,k G K B,k D O M,k G G M,k Q I O,k G E B,k M F S,k E R B,k F D I,k M R F,k D I G,k F E M,k D I F,k F A R,k M I J,k Q I T,k K D O,k K D T,k D O Q,k D R K,k D Q E,k J O T,k I O I,k J G Q,k I Q L,k F M Q]),
  ([N E F G,N A D E,N J K O,N F G J,N O R S,P J L O,N G M R,N G K O],[k A A A,k A A K,k A A M,k A A O,k A Q M,k E I R,k E I S,k E J E,k E M M,k A E J,k A Q L,k M G A,k B L J,k D O O,k F E G,k G G D,k G D Q,k J O T,k K E K,k D O R]), ([N A D E,N G M Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k Q F I,k Q I D,k Q J A,k B R T,k E M L,k E R T,k B L K,k A E J,k D K Q,k G L F,k E T Q,k E T R,k F A F,k G A S,k B L J,k A E T,k F I J,k A Q I,k G I D,k D O M,k G D Q,k G E B,k G E E,k M G G,k M L E,k O A L,k Q J B,k G A K,k Q G M,k F E G,k K E K,k D O R,k Q G L,k I T F]),
  ([P E F G,N G M Q,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q B R,k Q B S,k Q I D,k Q J A,k Q J D,k E M L,k B L K,k A K B,k G A K,k G A R,k I S Q,k E T Q,k E T R,k I M T,k B L J,k F Q T,k F R A,k F R B,k J D F,k G I D,k F L M,k F Q R,k M F R,k M J I,k M L E,k Q G M,k I T J,k O A L,k F E G,k Q I B,k K E K,k Q G K]), ([N A B M,N J O Q,P J O R,N F M R,P E J M,P A D E],[k A A O,k I Q K,k I Q J,k E D J,k K M D]),
  ([N G M R,P A D E,P J O R,P R S T,P E J M,N E F K,P K O Q,P B F G,P B F M,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k O T K,k Q B R,k Q B S,k B R T,k D R B,k B L K,k G L F,k M F R,k D K Q,k F A F,k B L J,k A Q M,k E I T,k M R D,k F I J,k G Q M,k M G D,k M G G,k L J L,k E K O,k Q J F,k E J E,k K E B,k F O D,k F J M,k J M S,k A B B,k I O B,k D M D,k E D J,k J M L]), ([N G M Q,P R S T],[k A A A,k A A J,k A A K,k A A O,k Q B R,k Q F I,k Q I D,k Q J A,k Q J D,k Q J E,k B L K,k B S F,k E T Q,k E T R,k A F Q,k E J J,k A T A,k B L J,k Q F R,k A G R,k B D E,k F B J,k F O T,k Q J G,k A T J,k F Q T,k G K I,k G K K,k M R D,k M K M,k G K A,k E B A]),
  ([N G K O,N E F G,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k E J E,k O S S,k Q B R,k Q B S,k Q J I,k D R B,k B L K,k D K Q,k D G E,k B L J,k F I E,k F I F,k B D F,k B O I,k B R F,k G M G,k L Q O,k B O R,k I G Q,k F S F,k M R D,k I D L,k K R L,k I T B,k E B T]), ([P K O Q,N B F G,N E F R,P O Q S,N M R S,P G K O],[k A A B,k A A J,k A A K,k A A M,k M R D,k I D L,k K R L,k I T B,k E B T]),
  ([P K M R,N B F G,N E F R],[k A A B,k A A J,k A A K,k A A M,k I D L,k K R L,k I T B,k E B T]), ([N B D I,N M O Q,N B F R,N D F R,P F G O,P R S T,P E J K,P J K R,N B F O,P I L Q,N J M Q,N E G M,P I K M],[k A A A,k A A B,k A A M,k A A O,k A T K,k D S K,k J F M,k A A D,k K F I,k D L E,k D L F,k J Q J,k J T S,k K A A,k J F O,k K Q A,k I G T,k F G D,k J M E,k K B L,k I Q D,k F A S]),
  ([P E J K,N B F G,P R S T,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B R,k Q B S,k Q F I,k O E G,k Q J J,k A T K,k B R T,k E F Q,k E T K,k E T L,k D M F,k D R B,k D T A,k B A L,k A E J,k D K Q,k D G E,k B E G,k B R S,k A A R,k F I J,k F I E,k F I F,k B E E,k B R F,k L J O,k L Q O,k F K R,k F R S,k I G Q,k F L L,k F R L,k F S F,k J B T,k K D J,k A I O,k K R F,k K R L,k K R R,k Q J K,k D D S,k D F E,k F D D,k M R B,k E T Q,k F E B,k D F B,k D I G,k F E M,k K D R,k K E R,k F A E,k D I F,k I G E,k Q J M,k I T A,k I T D,k J B M,k J B O,k Q E R,k D Q K,k E G L,k J M G,k I O A,k M I I,k I S B,k F T J]), ([N B F G,N E F G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O E G,k O S S,k Q B S,k Q F I,k Q J J,k Q J O,k B R T,k E T K,k D M F,k B L K,k I S S,k A A D,k D K Q,k D G E,k B E G,k B L L,k A S Q,k D R O,k D S S,k E B T,k B R S,k F I E,k F I F,k B E E,k A S R,k A E Q,k I T B,k E B E,k B R F,k L J O,k L Q O,k F K R,k A D S,k A K O,k B B R,k I D L,k I E R,k I G Q,k F L L,k J B D,k F S G,k M R B,k A I O,k E Q O,k F E M,k J F O,k J M D,k Q E R,k J T S,k D L F]),
  ([N M R S,N K M R,P A D E,N E F G,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k D F E,k F D D,k O S S,k Q B R,k Q B S,k Q J I,k Q J Q,k B R T,k E M L,k D F B,k D K Q,k M R D,k D G E,k G L F,k B R S,k F A E,k F I J,k E T Q,k F I E,k A Q M,k G M G,k E K F,k E J I,k K B R,k K B S,k K D A,k F B E,k E B E,k E B T,k I O Q,k I O R,k I T F,k F R G,k F S R,k I R M,k I S A,k J E I,k J O G,k F T Q,k F O F,k E Q I,k F G D,k F M O]), ([P M R S,N E F G,P R S T,P A D E],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k O S S,k Q B S,k Q J I,k Q J Q,k B R T,k E M L,k B L K,k D B F,k A D K,k A A D,k D K Q,k O B F,k G L F,k B R S,k I L L,k B M A,k F I J,k O B D,k B R J,k G M I,k A Q M,k B R F,k B R K,k B D M,k E J I,k K B R,k K D A,k E K F,k E K M,k G A A,k G T K,k M L O,k G O B,k A Q Q,k M M O,k D R O,k E B T,k B G G,k A E F,k J E F,k E L B,k A D M,k I R J,k I O T,k I O B,k I R K,k E B E,k E B Q,k F K B,k I R F,k K B S,k K L D,k K D O,k L A R,k F B S,k I M K,k E G Q,k F D I,k L G S,k E G S,k L I J,k B I B,k J E S,k J A B,k D L F,k E D L,k J R D,k K L G,k F E G])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N E F G,P A D E,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k O S S,k Q B R,k Q B S,k Q J I,k Q J Q,k Q J S,k B R T,k E M L,k D K Q,k D G E,k G L F,k Q J R,k B R S,k F I E,k A Q M,k F T M,k M G I,k G M G,k E K F,k I O T,k E J I,k K D A,k G O F,k L G R,k E B E,k E B T,k G O B,k K B S,k I O B,k M K O,k F K A,k F B R,k L A R]), ([P D E J,P G O R,P R S T,N F G R,P F J M,N K O Q,N K R S,N B G M,P I K M,N D E I,P I L Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k B F F,k E T Q,k B R T,k G F E,k J D G,k G B B,k A A D,k D K Q,k D G E,k B R S,k D R O,k K D L,k E K F,k F I E,k E B E,k A D S,k B G M,k L A R,k L I E,k J E B,k K J S,k D L T,k O E I,k A B E,k D L F,k J D Q,k E F T,k E G D,k K F A,k L I D,k F G D,k F M J,k I J D,k J G I,k K Q O]),
  ([P B D I,P G O R,N F G T,P R S T,P E I K,N F G R,P F J M,N K R S,N M O Q,N B G M,P I K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B F F,k J D Q,k B R T,k E F Q,k J E G,k G B B,k E G D,k B R S,k J D O,k E K F,k D Q K,k F A S,k L A R,k I O G,k L I D,k F G D,k F M J,k L S M,k J G G,k K M L]), ([N M R S,N F G T,P R S T,P A B G,N F G R,P D E G,N F G O,N K M S],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B R,k Q B S,k Q J I,k D F B,k B R T,k D S K,k E M L,k E T K,k E T L,k F L M,k A E L,k A A D,k D K Q,k D G E,k F A E,k B R S,k I T I,k I T J,k A A S,k F I J,k F I E,k F I F,k E K F,k E B E,k F M A,k B G I,k L A R,k L F L,k L G R,k J D E,k L I E,k G E G,k D D S,k F D D,k M R B,k M R D,k E R E,k F E M,k E T Q,k J D J,k Q K A,k E B T,k K E G,k L I K,k Q K B,k D L F,k A K T,k J T S,k K A A,k K G M,k K J I,k L K M,k F M I,k F M M,k F R M,k J G G,k K M O,k L S M,k F G D,k J M I,k K B M,k I Q D,k F A S]),
  ([N O R S,P I K M,P R S T,N D E I,N J M R,N B G M,N F G T,N A G M,P E K M,N F M R,N L O R],[k A A A,k A A B,k A A I,k A A M,k A A O,k Q B R,k E R F,k F E G,k B R T,k E F Q,k F I A,k J D E,k A A D,k D J Q,k B B D,k B R S,k B J E,k J D J,k E B E,k K E F,k I R L,k J E B,k K E E,k A K T,k D L T,k F D I,k D L F,k I R E,k K M G,k J D O,k J E K,k M M O,k E G Q,k D R M,k K L S]), ([P I K M,P A D E,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k Q J I,k Q J T,k B R T,k E M L,k E R T,k E T I,k E T L,k B L K,k A A D,k D K Q,k D G E,k A K B,k F O I,k F O J,k F O L,k F O M,k F O O,k I M T,k B R S,k F O Q,k B T G,k D K S,k F I E,k F L M,k E J S,k B R F,k F M A,k I T I,k I T J,k L A Q,k L L B,k L R K,k J D E,k E K F,k E B E,k Q K D,k O A I,k A T T,k G A A,k I L L,k L S J,k F A O,k A T S,k B A D,k K L Q,k K M B,k I R I,k A L G,k E D L,k D L K,k K M J,k J D S,k Q K E,k O A L,k E G T,k L A I,k I M K,k E L I,k Q E G,k A K T,k D L F,k J D Q,k Q G R,k E G D,k M S A]),
  ([P O R S,N F G M,P F J K,P M O R,P R S T,N K M T],[k A A A,k I M K,k O A L,k L A I,k E T R]), ([P B D I,P A D E,N B F J,N E J O,N A G M,P F K M,P O Q R,N F G R,P D I O,N F K O],[k J E Q,k J E S,k L I F,k I R F,k E D J,k I O B]),
  ([P A D E,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k Q J I,k Q J T,k Q K F,k B R T,k E M L,k B L K,k A E J,k A A D,k D K Q,k D G E,k F O I,k F O J,k F O L,k F O O,k I M T,k F A F,k B L J,k F I J,k F I E,k F L M,k B R F,k F M A,k I K G,k I T I,k I T J,k A J B,k J D E,k E K F,k I T O,k J E F,k L A R,k L G R,k L R L,k E K S,k B T M,k F B S,k F D D,k M M S,k J D L,k B S B,k Q K G,k G A A,k L S J,k E B Q,k F B J,k F D I,k I R M,k K L S,k K M D,k L G S,k E G Q,k E T Q,k L I J,k Q K I,k D L F,k J R D,k F E G,k K M J,k L I A,k E D L,k I Q B]), ([N F G R,N B G M,P R S T,N O R S,N I K M,P E I L],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q B R,k Q B S,k Q K J,k B R T,k F I A,k J E G,k J D E,k D J Q,k F A F,k I K E,k I T I,k F B R,k E K F,k L I K,k B G I,k J E F,k L G R,k K E F,k K E I,k F D D,k F E G,k D Q B,k I J A,k L I A,k J D G,k I T T,k K Q L,k D Q F]),
  ([P F G R,P M O Q,P R S T],[k A A M,k A A O,k Q B R,k Q J I,k G A O,k D I Q,k Q J Q,k D I O,k G O B,k G M I,k M K O,k E J I]), ([N I K M,N O R S,P R S T,P E I L],[k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q B R,k Q J I,k F I A,k D J Q,k I K E,k D I J,k F B R,k B R F,k Q K L,k Q K K,k G T K,k F D D,k G R B,k L G R,k I T I,k E K F]),
  ([P B G M,N F G R,P M O R,P F L M,P D K M,P E I L,P D I L,N K M R,P R S T],[k A A A,k A A B,k A A I,k A A M,k A A O,k O T K,k Q B S,k Q J I,k Q K J,k D S K,k E T K,k E T L,k A E J,k G B L,k D K Q,k D G E,k A J O,k D D S,k A R G,k E L B,k F I J,k F I E,k A J M,k B G D,k B R F,k J L T,k L G Q,k G T K,k A E T,k E R E,k M R B,k G I T,k F E M,k D A K,k J R R,k G S T,k K K B,k L D J,k G F T,k G B Q,k A L O,k I Q G,k D Q E,k F A S,k B A I,k L I D,k B A Q,k A R M]), ([N F G R,P M O R,P R S T,P I K M,P E I K,P E K M,P D K M,P E I L,P D I L,P G O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B S,k Q J I,k Q K J,k B F F,k B R T,k D S K,k E R T,k E T I,k E T J,k E T L,k B L K,k D K Q,k D G E,k B R S,k G A S,k B T G,k F I J,k F I E,k A Q I,k E J S,k K D E,k L G L,k D O M,k L G M,k B G B,k K B S,k Q K O,k G A Q,k G A R,k A I S,k J D E,k J D I,k L L B,k I T I,k D Q E,k K D G,k K E J,k K M F,k L I D,k L I K,k L S J,k F A S,k Q K D,k I Q E]),
  ([N O R S,P E I K,P R S T,P E I L,P D I L,P D I M,P E I M],[k A A I,k A A M,k A A O,k O T K,k Q B R,k Q B S,k Q J I,k Q K M,k F I A,k D J Q,k D G E,k A O R,k A T S,k D I J,k F I F,k M I L,k Q K Q,k G A O,k K B S,k Q J Q,k G M G]), ([P F G R,P E I L,P R S T],[k A A I,k A A M,k A A O,k O T K,k Q B S,k Q J I,k Q K L,k G A O,k D K Q,k D G E,k F D R,k Q J Q,k F I E,k K B T,k G M G])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P I L Q,N F O Q,P R S T,P O R S,P E I L,P F I L,N F G O],[k A A M,k A A O,k O T K,k K I F,k B F A,k L B R,k D K Q,k J G G,k E R R,k G T O,k B R L]), ([N M O Q,P O R S,P R S T,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q J I,k Q K S,k E R T,k E T K,k D G G,k E S I,k F D R,k F G R,k A A D,k D K Q,k B Q M,k G A S,k G B L,k G E T,k A A E,k F I E,k I M K,k A Q I,k A R G,k L G L,k A K K,k K B T,k D L A,k G A L,k G A R,k G I D,k L S M,k B K F,k Q K T,k F E K,k F E M,k M Q B,k Q G O,k L A R,k I T I,k E K F]),
  ([N B D I,P R S T],[k A A I,k A A M,k A A O,k O T K,k Q B S,k Q J I,k Q K J,k A E O,k A A D,k D K Q,k D G E,k D O Q,k D O R,k D O S,k D L F,k D L G,k F I J,k F I E,k F I F,k Q K S,k Q K R,k B R F,k L G L,k Q L A,k D I I,k D I M,k I M K,k D I S,k E J I,k G T K,k G A R,k J D E,k J F G,k L S J,k D Q I,k K M K]), ([P O R S,P E I L,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k O T K,k Q B R,k Q B S,k Q J I,k Q K J,k Q L A,k Q L B,k E F Q,k E T J,k B L K,k D K Q,k D G E,k B Q J,k D I Q,k I M Q,k F I J,k F I E,k D I S,k B R M,k D I K,k M E Q,k B R F,k I L L,k G T O,k I M K,k G T K,k A J J,k J D O,k J F I,k J A M,k M M O,k A D L,k D Q S]),
  ([P E I L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k O T K,k Q B R,k Q B S,k Q J I,k Q K J,k Q K S,k Q L B,k Q L D,k B R T,k D S K,k E R T,k E T I,k D K Q,k D G E,k A A Q,k D J Q,k F I A,k Q K M,k B R S,k G A S,k F I E,k B T G,k A T R,k A Q I,k B A E,k G E T,k K D F,k D L S,k D O M,k B A D,k A D L,k B G B,k L G O,k G K E,k D Q K,k G B L,k D Q R,k J D Q,k A R G,k A O R,k Q K R,k D Q L,k D Q M,k D Q Q,k K E Q,k L K L,k G S T,k G E K,k K K B,k G F T,k A L O,k I Q G,k D Q E,k F A S,k B A I,k K S F,k B A Q]), ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k O T K,k Q B R,k Q B S,k Q J I,k Q K J,k Q L E,k B R T,k E F Q,k E M L,k E R T,k B L K,k A E J,k D K Q,k D G E,k D O R,k B R S,k G A S,k B L J,k B M L,k A E I,k D K S,k F I J,k F I E,k A K R,k G E L,k G E O,k I S S,k I T F,k I T J,k E J S,k B O I,k B R F,k F B L,k A F O,k G L F,k G M G,k A I R,k A I S,k A J A,k G Q T,k G R B,k B O L,k J O J,k G J T,k J O T,k G T K,k A J F,k G S S,k F B E,k F D D,k M R D,k G F K,k G E Q,k A J R,k D R K,k E M Q,k E M S,k A J D,k L A F,k G S T,k E Q I,k G R Q,k F G D,k F O F,k G T O,k Q G G,k L F J,k A Q K,k I R S,k E K F,k I O I,k G G M]),
  ([P D E I,P G M Q,P B G M,P B G O,N M O R,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k B Q M,k B R T,k E F Q,k E M L,k E R T,k E T K,k F G R,k B L K,k I S S,k A E J,k B R S,k A K R,k I T J,k G A S,k B L J,k B M J,k G L F,k G F E,k A I R,k G Q T,k E J S,k B O I,k G S G,k J O T,k F B R,k M Q B,k G E Q,k F I M,k D R K,k G S Q,k G T L,k E M R,k E O S,k L B Q,k L D D,k J L R,k G B D,k F O E,k E K F,k I R S,k G G M,k I O I]), ([P B G J,P F G M,P A D E,P J K Q,P G M O,P Q R S,P O Q R,P J K O],[k A A B,k A A J,k A A O,k J G E,k J L R,k G Q O,k F O E,k L E M,k I R R,k I R T,k K I G,k I O M,k E B T]),
  ([P B F G,N B G J,P A D E,P J K Q,P B G M,P G M O,P Q R S,P O Q R,P G M Q,P F G M],[k A A B,k A A O,k A J L,k J G B,k J L Q,k G Q O,k F O E,k A D G,k I R R,k I O F,k K I G,k E B T]), ([P F G O,P J M Q,P I K M,P B G M,P G M O,P Q R S,P O Q R,P B D I,P A D E,P J K Q,P G M Q,P J K O,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A O,k A J L,k B R T,k E F Q,k F O J,k A J K,k B R S,k K B S,k Q L I,k Q L J,k D M F,k I T D,k L E M,k F L E,k F T I,k A I G,k I S D,k J B M,k I O G,k D Q K]),
  ([N F G O,N G O Q,P A D E,P J K Q],[k A A B,k A A J,k A A K,k A A M,k A A O,k E J M,k L B S,k I M T,k E K F,k F L M,k I T I]), ([N M Q R,P B D I,P O Q R,P A D E,P B G M,P G M O,P G M Q,P J K O,P E I K,N K M R,N L M Q],[k A A A,k A A B,k A A J,k A A K,k A A O,k A J L,k D E Q,k F I D,k E F Q,k A J K,k F A A,k G T L,k M E I,k Q L L,k F D A,k F O J,k Q L K,k K B S,k F B B,k Q L I,k J B L,k Q L J,k A I G,k I T D,k G Q O,k L E M]),
  ([P G M Q,P B G M,N M O R,P G M O,N E I L,N M O Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k A J L,k B R T,k E F Q,k E T K,k D G G,k D G J,k F G R,k A A D,k Q L G,k B R S,k F I G,k D O R,k E B I,k O E I,k E B E,k I K J,k D L F,k D E J,k E T R,k Q L M,k F M A,k G T G,k F I M,k M M R,k M Q B,k G J K,k G Q T,k D Q K,k I O G]), ([P J K Q,P B E G,P G M O,N G M Q,P B D I,P I K M,P O Q R,P Q R S,P M Q R,P F G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k B R T,k G L I,k I D T,k L E E,k L E M,k B R S,k I S S,k G Q J,k G Q O,k E B E,k J B M,k J F T,k E G B,k K I S]),
  ([N B F G,P B D I,N M O R,P G M O,N G M Q,N M O Q,P I L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k B Q G,k E F Q,k E T K,k D M F,k D T A,k F G R,k B L K,k D T Q,k I T D,k M F D,k B D S,k I D J,k G B Q,k F B R,k M Q B,k K D J,k F I M,k I T A,k Q L Q,k F A A,k M Q O,k F K O,k I E O,k J B L,k F A S]), ([P F G M,P K Q R,P I K M,N E I L,P Q R S,P E I K,P B F G,P G M O],[k A A M,k A A O,k F J O,k G M E,k A E J,k M Q O,k A E I,k G K L,k A B D,k D L T])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P K Q R,P I K M,P B G M,P G M O,P Q R S,P A D E,N G M Q,N E I L,P E I K,P B F G],[k A A O,k A T Q,k F R E,k Q L S,k A K D,k E J J,k E E G,k F O J,k I M T,k L A Q,k F L S,k M Q O]), ([P J K Q,P Q R S,P G M O,P F J K,P A D E,P B F M,N G M Q,P I L R,P B F G,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A O,k I I R,k L B J,k L D K,k F G R,k A G O,k F J O,k F O I,k F Q B,k D F F,k E I L,k E T R,k M F D,k Q L I,k G Q J,k K G Q,k E B T,k I O B,k I O F,k J L G,k A D F,k F M T]),
  ([P Q R S,P B F G,P F J K,N M O Q,P B G M,P G M O,P A D E,N G M Q,N E I L,P E I K,P I L R],[k A A A,k A A I,k A A J,k A A K,k A A O,k A G L,k B L K,k Q M A,k B L J,k F A A,k Q L T,k F B R,k G L K,k I I G,k L A R,k F I B,k F O J,k G M R,k E J F,k M J R]), ([N B G J,P B G M,N M O Q,N M O R,P G M O,N E I L],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q L O,k B R T,k E F Q,k E M L,k E T K,k D G J,k I T I,k A A D,k M E D,k B R S,k I T J,k F I G,k E K F,k D E F,k D O R,k E B E,k E B I,k E B J,k O E I,k I K J,k B G I,k E T Q,k D L F,k Q L R,k Q M B,k F I M,k M M R,k M Q B,k D B O,k K F I,k G J G,k F Q I,k M M M,k L O J]),
  ([P A D E,P B F G,P Q R S,P G M O,P B G J,P O Q R,P J K O,N G M Q],[k A A A,k A A J,k A A K,k A A O,k F L O,k G Q T,k I M T,k E J J,k G M E,k Q L I,k M Q O,k F A A]), ([N A D E,P Q R S,P B G J,N M O Q,N G M Q,P G M O,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D O R,k B R T,k E M L,k E R T,k B L K,k G Q T,k A E J,k I S S,k B R S,k G E L,k G A S,k F B R,k G L F,k F A S,k E J S,k G E Q,k J O T,k G R R,k G G E,k M Q O,k L B F,k E M R]),
  ([P B G M,P G M O,N M O Q,N E I L,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q L O,k Q M D,k E T K,k F G R,k A A D,k M E D,k G Q T,k D E F,k M Q B,k E T Q,k F I M,k Q M F,k Q M E,k I S S,k E B J,k O E I,k Q L R,k D L F]), ([N B F G,P G M O,N M O R,N M O Q,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q M G,k B R T,k E F Q,k E T K,k E R D,k F G R,k B L K,k I S S,k I S R,k A A D,k A G M,k J D E,k J E G,k A T M,k B R S,k J D J,k B L J,k E B J,k O E I,k O E G,k K D J,k A G F,k E B E,k A L G,k D L F,k B E A,k E A A,k D L K,k I T A,k I T D,k Q L R,k J B Q,k B B I,k I D J,k B O I,k F B R,k M Q B,k J B M,k J B S,k F I M,k D L T,k I F T,k I G R,k E G B,k E I A,k K J G,k L E M,k I S B,k F T I]),
  ([N K M O,P Q R S,P B F G,P G M Q,N B G M,P B D I,N M O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B Q M,k E S G,k F B R,k F F T,k B R T,k E F Q,k E M L,k E R T,k J E G,k J D Q,k B R S,k J D O,k G A S,k I T I,k I T J,k D Q K,k F A S,k E J S,k E K F,k E B E,k A D L,k I O G,k B G F,k J E F,k I O D,k F J O,k K B S,k F O J,k F O M,k L L L,k L M E,k M Q O,k E G B,k K I E,k L B Q,k J G G,k F M I]), ([P F G M,P B F G,N B G M],[k A G R,k A G O]),
  ([P Q R S,P G M Q,P B F G,N B G M,P B D I,N M O Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q M K,k Q M J,k B R T,k E M L,k F G R,k J E G,k I K F,k B R S,k I T I,k I T J,k F I B,k E K F,k E B E,k L A R,k G A L,k G M O,k G M R,k K B S,k M E I,k M J S,k F D A]), ([P L Q R,P E I K,N F G M,P F J K,P I L Q,N M O R],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k E T K,k D G J,k M Q B,k F I G,k L A R,k I I K,k G A L,k M M R,k K B S]),
  ([P G M O,N M O R,N M O Q,N E I L],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q M G,k Q M I,k B R T,k E F Q,k E M L,k E R D,k A A D,k J E G,k Q M K,k A T M,k B R S,k J D J,k I T I,k I T J,k A K T,k A L G,k E K F,k D O R,k E B E,k E B I,k D L F,k D L K,k B G I,k Q M M,k J D O,k J D S,k F I M,k F A S,k Q M L,k E J J,k L B J,k F O J,k F O M,k E I A,k L A R,k L L L,k M Q O]), ([N M O R,N M O Q,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q M O,k E T K,k E R K,k M D G,k G A K,k M Q B,k E I L,k E O B,k M D L]),
  ([N M O Q,P O R S,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q M Q,k E F Q,k E M L,k B L K,k A A D,k I L J,k F A S,k G E L,k D O R,k E B I,k O E I,k D L F,k J D O,k G T D,k E R K,k M D L,k F O I,k E I L]), ([N O Q R,N F M Q,N E F G,N E I L,N G O R,P M Q R,P Q R S,P B F G,P F G O,N G M Q,N I K O,N I J O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k F D F,k F B F,k E M L,k B L K,k G L F,k A E J,k M E E,k B L J,k E J A,k E J B,k E T R,k B M T,k B O A,k B O S,k G G K,k J L F,k E J G,k J O T,k F M T,k D O R,k I Q O,k I Q J,k I O M,k K G S,k E D K])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P B F J,P O Q R,P Q R S,P F J K,N B M O],[k A A A,k A A K,k J I B,k G O G,k E T Q,k M R K]), ([P O Q R,P F G O,P F J K,N E I L,P B F G,P Q R S,P M O Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k G A E,k I A I,k B R T,k E M L,k A E J,k I S E,k Q M T,k A T M,k A E I,k I T F,k A B D,k D O R,k D M D,k I O B,k Q I F,k E B T,k E T Q,k G K R,k M R K]),
  ([N J K O,N G O R,N E I L,N E F G,N O Q R,P Q R S,P B F G,P F G O,N G M Q,P B F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k B S F,k E M M,k E T R,k E I L,k B L K,k G L F,k A E J,k B S E,k B O S,k B L J,k E J G,k G G D,k J O T,k E B J,k M F D,k G Q J,k Q M S]), ([N D E I,N G O R,N G M Q,N E F G,N F M O,P Q R S,P B F G,P F G O,P F J K,N E I L,P M O Q,N I M O,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A O,k D O R,k E B J,k Q O A,k B R T,k E I L,k Q O B,k B R S,k M F D,k M F I,k M E E,k E B E,k J L F,k F D F,k F M T,k K E E,k I Q J]),
  ([P F G O,N F M O,N E F G,N G M Q,P Q R S,P B F G,P F J K,N E I L,N I M O,P B F M,P O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k G M Q,k Q M R,k E M L,k G L F,k A E J,k Q O A,k Q O D,k E J A,k G E M,k J O T,k F B F,k G G K,k B M T]), ([P D E I,N O Q R,N D M O,N G M Q,P F G M,P Q R S,P J L Q,P O R S,P J O Q,N F G J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B B M,k B B Q,k B R T,k E F Q,k E M L,k A E J,k G A K,k G B B,k B L J,k B R S,k A K R,k G E L,k I T F,k I T J,k J O T,k E I R,k E J A,k E K F,k G F E,k A I R,k G G D,k J L L,k B M O,k G G M,k E J E,k F B B,k G S O,k F M T,k E O Q,k I Q L,k G O J,k I O I,k F D F,k D R K,k G E R]),
  ([P D F G,P K O R,P O R S,P F G M],[k A A J,k A A K,k A A M,k A A O,k B L K,k A E J,k G A K,k B L J,k G G I,k G G D,k M J J,k E J E]), ([P B F J,N M S T,P Q R T,P K Q S,P F J K],[k A A A,k A A K,k G O M,k G O G,k F A A,k M S T]),
  ([P G M S,P Q R T,N F M Q,P A D E,P K O S,N L O Q,N E J L,P M Q T,P F G M,P B F G],[k A A A,k A A B,k A A J,k A A K,k A A O,k F J S,k G M M,k G L F,k A D K,k F O I,k D J G,k A D J,k A Q M,k F I K,k A B B,k E K F,k D F K,k D M D,k Q O I,k I O B,k E B T,k G K R,k G L A,k M S T,k F A A]), ([P E J O,P M Q R,P Q R S,P A D E,P J O Q,P B E J,N F M Q],[k A A O,k J L D,k K G S,k F M T,k I Q J]),
  ([N O Q R,P B F G,P Q R S,P O R S,P F G M,N G M Q,P B F M,N F G O,N E I L,N D M O,P J L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B R T,k E M L,k B L K,k G L F,k A E J,k G A K,k A T M,k B R S,k B L J,k A Q M,k D R B,k E I L,k E I T,k K D M,k E K F,k F B F,k G G M,k Q O F,k D O R,k E B E,k E B G,k E B J,k E B L,k K D O,k M E B,k M F D,k M K Q,k F D F,k F I J,k G Q J,k M E E,k E T R,k E T S,k Q O G,k Q O J,k M J F,k M J J,k E E O,k E E E,k F J M,k A B B,k D M D,k Q O K,k E D K,k I O B,k I O M,k J L J,k I Q O,k F M T]), ([P B F G,P Q R S,N E I L,P F G M,P O R S,N G M Q,P J L Q,P M O R,P B G M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A G R,k Q M R,k B R T,k E M L,k B B F,k G L F,k A E J,k G A K,k G Q I,k A T M,k I I D,k A F D,k A Q M,k D R B,k E I R,k E I T,k G J S,k E K F,k I L E,k Q O E,k E J M,k Q O L,k D G Q,k G T L,k I A I,k M J K,k E O A,k E Q A,k A I T,k Q M T,k F J S,k I T J,k A B B,k Q I I,k D O R,k D M D,k E T Q,k I O B,k M R K,k E B T,k G K R]),
  ([P B F M,P F M S,P Q R T,P A B F,P M Q T,P F G J],[k A A A,k A A J,k A A K,k F L D,k F K T,k I D M,k L E E,k M S T,k F A A]), ([N A B G,N E J O,P F G J,P O R S,N B G J,P A D E],[k D O B,k I O F,k I F G,k E D K]),
  ([P G M S,P Q R T,P B D I,P B G M,P F G J,P O R S,P A D E,P J O Q,N G M Q,P E I K,N G K O,P A B F,P M Q T,P F G M],[k A A A,k A A B,k A A J,k A A K,k A A O,k B E Q,k E F Q,k E T J,k B L K,k I D M,k B E O,k B O E,k B L J,k F Q E,k Q O O,k K D J,k J D D,k I T A,k J B R,k E A T,k F R A,k K I S,k K J E,k Q O Q,k F M G,k F D E,k M S T,k J B M,k E G B]), ([N B F M,P A B G,P M O R,P O R S,P B D I,N G K O,N O Q R,N G M Q,P E I O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E F Q,k E T J,k B L K,k J B A,k B O E,k B L J,k K D J,k I T A,k J B R,k E A T,k J B B,k K J A,k E G M,k J F A,k J F F,k F T B,k I Q S])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P A B G,P E I O,N E F K,N O Q R,P Q R S,P B D I,P F G J,P J O Q,P A B F,P M Q T,P M S T,P M O R,P O R S,N G K O,N G M Q],[k A A A,k A A J,k A A K,k Q O S,k F L M,k F K T,k F L D,k L E E,k L E G,k F A A,k J F D,k L O A,k E G M,k K G D]), ([P B F M,N O Q R,N B F J,P B D I,P E I O,N E F K,P O R S,P Q R S,N D G J,P F G J,P J O Q,P A B F,P M Q T,P M S T],[k A A A,k A A J,k F K T,k F L D,k L E E,k L E G,k F A A,k E F D,k L O A,k L M R,k K G D,k J E Q,k E G M]),
  ([N J K O,P B D I,N G M Q,P F G J,P O R S,P A D E,P Q R S,P A B F,P M O R,N D E I,P I L T,P B G M,P F G M,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B S F,k E F R,k E T Q,k E T R,k E T J,k B B K,k F J K,k B L K,k I D M,k L A A,k A K D,k B S E,k B B J,k I F R,k D T A,k D T B,k B L J,k M R K,k F O T,k A L S,k E B F,k F K K,k B O E,k M K Q,k F B F,k F I J,k A F F,k Q O R,k G I D,k M J A,k M K R,k E B R,k Q O T,k Q Q A,k J B A,k J D D,k K D J,k Q O Q,k I T A,k K J E,k J B R,k J B B,k E A T]), ([N L Q R,N G M Q,P O R S,P M O R,N E I L,P B G M,P F G M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q M R,k G T D,k B R T,k E F Q,k G A K,k A A D,k F I M,k B R S,k F A K,k E I L,k Q O M,k D M F,k I S S,k D O R,k E B E,k E B G,k E B L,k O E I,k M E B,k D L F,k I T D,k Q Q B,k I D Q,k L A T,k B J E,k F Q B,k F T B,k I J K,k B J D,k K D J,k F D F,k F L F,k I T A,k K E O,k J G A,k I Q R,k D L T]),
  ([N B F M,P L Q R,P B G M,P M R S,P G I L,N E I L,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A G L,k B R T,k E F Q,k I K J,k J B A,k A A D,k I S S,k B R S,k K D J,k E B I,k O E I,k E B E,k M F O,k M M R,k D L F,k F M E,k J B S,k I T A,k D L T,k A B F]), ([P A B F,P L Q R,P M R S,P F G M,N E I L,P B G M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E M L,k B L K,k G A K,k B B O,k E I L,k G B B,k Q Q E,k E K F,k F L A,k F K K,k I T F,k E B I,k M F O,k B E K,k B E L]),
  ([P L Q R,P B G M,P F G M,P M R S,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q Q F,k E M L,k E T K,k B L K,k A E J,k G A K,k D M F,k B L J,k E I L,k G L F,k G M K,k M F O,k M G F,k E B I,k E J D,k J O T,k G G D]), ([P B F J,N M Q S,P O R S,P K O Q,P F J K],[k A A A,k A A K,k G O J,k G O E,k E T R,k M Q S]),
  ([N F G J,N F M O,P O R S,P F G M,P G M Q,N O Q R,N E I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B B M,k B E G,k B R T,k E F Q,k E M L,k A E J,k G A K,k A A D,k G B B,k B E E,k A T M,k B R S,k G G F,k D R B,k E K F,k G B R,k J O T,k D O R,k E B E,k O E I,k K E E,k D L F,k F D F,k I T D,k F J Q,k G M I,k A B B,k Q Q I,k D M D,k I O B,k E B T,k G K O,k G K T,k M Q S,k E T R]), ([P B F M,P G M Q,P F G M,P O R S,N O Q R,N E I L,P M O R],[k A A A,k A A G,k A A J,k A A K,k B E G,k G Q I,k B E E,k Q Q J,k G L F,k I D K,k L A T,k D M F,k E T R,k F K S,k M Q S]),
  ([P B G M,P M O R,P O R S,P F G M,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k D I T,k G T D,k B R T,k E F Q,k B L K,k A A D,k D I S,k B R S,k Q Q G,k F I M,k Q Q D,k B E G,k G T G,k B E E,k D I J,k G B R,k Q Q K,k K D J,k A G L,k I S S,k E B E,k O E I,k D L F,k I T A,k I T D,k J B L,k I D K,k F B B,k F D A,k I E S,k J B M,k J B S,k M Q S,k D L T,k E G A,k F J J,k K E O]), ([P J K O,P Q R S,P M O Q,N D K O,P F G J],[k A A J,k I D Q,k L A T,k E I J,k I J K]),
  ([P M O R,P F G M,P O R S,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k D I T,k I G I,k Q M R,k Q Q L,k B R T,k E F Q,k E M L,k B L K,k A A D,k D I S,k A G O,k J D E,k J E G,k Q M K,k A T M,k B R S,k B L J,k K D J,k I T I,k I T J,k B A I,k E K F,k A L A,k E B E,k E B G,k E B I,k O E I,k A L G,k A L M,k D L F,k D L K,k D L M,k I T A,k I T D,k J B L,k J F I,k J B Q,k J F J,k J B R,k B B I,k I D K,k I D M,k I F A,k M M M,k F I M,k Q Q M,k E G S,k E G T,k M R K,k I F R,k M Q S,k E G M,k E B A,k I E S,k J B B,k F B B,k M M F,k I G L,k F I J,k K I S,k K J A,k E B R,k M O B,k M O E,k I F D,k J B M,k M S T,k E G B]), ([P F G J,P B D I,P M O Q,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k E F Q,k B L K,k G L F,k I D L,k I E L,k D M F,k D E J,k F A T,k E T R,k J B L,k L A T,k F K L]),
  ([N G M O,N M O R,N E I L,P G I L,P G J O],[k A A A,k A A B,k A A M,k M E R,k B M K,k E M L,k E B J,k F A T,k G E L]), ([P F G M,P O R S,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q M R,k Q Q O,k E F Q,k G A K,k A A D,k I K D,k E I L,k D E L,k D E J,k E T R,k B L O,k Q Q R,k G M B,k I S S,k O E I,k D L F,k I T D,k Q Q Q])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N D E I,N M O R,P M O Q,P B D I,N F G M,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E R L,k D O R,k B R T,k E F Q,k I K D,k B R S,k F B S,k E B E,k K B S,k F O K,k I M T,k F L M,k F L Q,k I T I,k J D O,k K D G,k F A T,k L E B]), ([N M O R,P B D I,P M O Q,N F G M,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k Q Q T,k E M L,k B L K,k G E L,k I T J,k F A T,k G R O]),
  ([P J K O,N I K O,P M O Q,P Q R S,P B G J],[k A A J,k G R F,k J I E,k F D F,k I A I]), ([P E I O,P A E F,N D G J,P O R S,P M O R,P D E I,N G K O,N F J O],[k A A B,k A A J,k A A K,k A A M,k A A O,k J R K,k J R A,k B L K,k J G M,k A E J,k B L J,k F M S,k G G M,k I Q M,k E K F,k I O J]),
  ([P D E I,N D G J,P O R S,P M O R,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k D I T,k Q M R,k Q Q O,k B R T,k E F Q,k E M L,k E R T,k E T J,k B L K,k D I S,k B R S,k A K R,k G E L,k I T J,k G A S,k G F E,k A I R,k A I S,k G R A,k G R D,k G S D,k E J S,k G T D,k M R I,k L A F,k E O A,k L A G,k D R D,k E K B,k M M M,k F I M,k Q R B,k B A M,k E O O,k E O Q,k M R K,k G S O,k M Q S,k E Q Q,k G S A,k F B B,k M M F,k G T G,k F I J,k L B F,k L B L,k Q R D,k E O G,k L B I,k E K E,k M O B,k M O E,k G S F,k G E Q,k M S T,k E M R]), ([P B G J,P K O R,P A D E,P O R S,N F G K],[k A A J,k A A K,k A A O,k A I R,k F L M,k G S O,k I M T,k E J E]),
  ([P B G M,N I J M,N F G M,P B D I,N B G J,P O R S,N O Q R,P A B G,P F J M,N F G T,P Q R T,N K M S,P J O Q,P M Q R],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k F M A,k E M L,k B G G,k G B B,k O B J,k L B L,k I T J,k G B I,k E K F,k F M E,k E K Q,k L B J,k F A A,k L F E,k M S T,k F M G,k L R S,k M J F,k M O B,k J F D,k E B R,k E G M,k K G D]), ([N I J M,N F G T,P F J M,P B D I,P O R S,N D E I,N O Q R,N G M O,N F G M,N B G J,P A B G,P J O Q,N F G S,P Q R S,P I L O,N J M Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k F B B,k M M F,k B R T,k G B B,k L M D,k F I J,k B R S,k E K F,k E B E,k L L F,k Q R G,k J D E,k J F I,k K G L,k E G M,k K G O,k E B R,k M O B,k M O E,k L R S,k J D Q,k M S T,k E G B]),
  ([N G K O,P F J M,P O R S,P B D I,N F G M,P I L O,N D E I,N I J O,P K O Q,P I L Q,P K O R,P K R S,P A D E],[k A A A,k A A B,k A A J,k A A K,k A A O,k Q L F,k E F Q,k E T J,k B G G,k M D F,k A D K,k A K D,k F O S,k B O E,k B D D,k F O T,k B O G,k M Q M,k E K F,k E J D,k L A D,k Q R F,k D I S,k F R J,k F O K,k F O M,k F O O,k I M T,k A M G,k L D S,k L L F,k L L J,k M Q S,k M R I,k M M J,k L L M,k E E R,k F I M,k M R K,k F B F,k Q R I,k J D O,k F M B,k F M E,k L B J,k L B L,k L B O,k F A A,k E E O,k F I J,k L F E,k M S T,k F M G,k L K J,k M J F,k M O A,k J F D,k E B R,k E G M,k K G D]), ([P I J M,P K O Q,P I L O,N F G M,P G K O,P O R S,P K O R,P M R S,P A D E,P B D I],[k A A A,k A A B,k A A I,k A A J,k A A O,k F T O,k M J J,k M K B,k B S A,k B R T,k E F Q,k E M L,k E R T,k D A G,k I K O,k A D K,k A E E,k B R S,k G J I,k J D O,k J Q L,k K B R,k B G A,k F O Q,k B S F,k I O S,k F R I,k F O M,k I M T,k B G B,k E J S,k B S K,k E K F,k F M E,k F M G,k F Q A,k L D Q,k L L B,k M O S,k M G G,k M Q S,k E L D,k F M B,k L B J,k L B O,k F A A,k F I J,k M S T]),
  ([P E F G,P J M Q,P K O R,P F J M,P O R S,P F J K],[k A A K,k A A M,k A A O,k G A M,k G A Q,k L D S,k L L M,k M Q S]), ([P F G Q,P F J K,P A D E,P O R S,P M O R,N F G M,P B F G,P G Q S],[k A A B,k A A K,k A A O,k F K E,k F O K,k E J I,k K D A,k G T D,k E B T,k J E F,k I O B]),
  ([N E F G,P K O R,P O R S,P B D I,N D E I,P K O Q,P G K O,P A D E,P I L O,P I L Q,P M O R,N F G M],[k A A A,k A A B,k A A J,k A A K,k A A O,k Q L F,k F T O,k M K B,k D I T,k E J I,k E J J,k O E G,k B R T,k I K E,k K D A,k K T S,k I Q A,k D I S,k F T R,k G T D,k B R S,k E B T,k A Q M,k E K R,k I K J,k E B E,k E K F,k K B S,k J E F,k Q A E,k Q R M,k M M R,k I O B,k L D S,k F I M,k I R F,k F D A,k I M B,k F I J,k M M B,k F K J,k L L F,k L L S,k M O E,k J E S,k E B R,k E G M,k K F Q]), ([P I O R,N I K Q,P Q R T,N K M S,N B G M,P B D I,P F J M,N F G T,P O R S,N I J M],[k M O E,k M O B,k J D Q,k L R S,k E G B,k M S T]),
  ([N J K O,P A D E,P O R S,P B D I,N D E I,P M O R,N F G M,P I L O,P I L Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k D I T,k B S F,k E T Q,k E T R,k E T S,k B L K,k D B M,k D I S,k B S E,k D F O,k B L J,k E B F,k B D F,k Q R F,k I T I,k E K F,k E K K,k B G G,k Q R J,k Q R K,k Q R O,k F O M,k F O O,k I M T,k Q R L,k L L F,k L L J,k L L S,k F B B,k M M F,k M M J,k F I M,k I M B,k L M D,k F B F,k F I J,k Q R I,k Q R G,k F T R,k J D E,k J E F,k K G L,k K G S,k Q R Q,k E B R,k K G O,k E G M,k J E J,k J E S,k J E D,k I R F,k E B T,k I O B]), ([N F G S,P G M O,P M O Q,N K O Q,P I L Q,N I J M,N E F M,P E I K,P F J M,P O R S,P M O R],[k A A A,k A A J,k Q L F,k L M B,k E T Q,k K E E,k I K O,k F D F,k M M T,k I M G,k F I M])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P F J K,P I L Q,P M O Q,P E I K,N F G M,P O R S,P M O R,P J K O,P B D I,P A D E],[k A A A,k A A B,k A A J,k A A K,k A A O,k Q L F,k I I Q,k L A I,k E F Q,k B G I,k K T S,k D E I,k B Q R,k F T R,k G T D,k M K D,k I T D,k B Q Q,k I R G,k J D O,k Q R M,k G M Q,k L D T,k Q R S,k F O M,k K B S,k K D O,k M M R,k F D F,k F I M,k I M G]), ([P B D I,P O R S,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q M R,k Q Q S,k B R T,k E F Q,k A E J,k K T S,k Q R A,k B R S,k A E I,k I T D,k A E T,k A F O,k G I D,k G J T,k Q R E,k D O R,k E B E,k E B G,k E B I,k Q R R,k Q R T,k E K F,k A Q K,k I T I,k I M T,k F L M]),
  ([N B D I,N E I L],[k A A M,k A A O,k A E O,k A A D,k O E I,k D L F]), ([P E F J,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S B,k E M L,k E R T,k E T J,k E T K,k B L K,k G B B,k I T I,k Q S A,k G A S,k K T T,k F L M,k G R A,k G R B,k G R D,k F F D,k F I L,k A Q M,k F G J,k M Q E,k I M T,k G S D,k G R T,k D O R,k L G D,k G E L,k E K D,k M M L,k M M O,k E K A,k F I Q,k L D B,k M R J,k E O B]),
  ([N I L Q,N E I L],[k A A A,k A A B,k A A K,k A A M,k Q L F,k E B I,k E O B,k E O E,k Q S B,k Q S D,k E M L,k E T J,k E T K,k Q S A,k E K F,k I T F,k O A B,k F I L,k G O F,k G O G,k G O O,k M R J,k M M I,k F I Q,k E M T,k M Q I]), ([P D E I,P L Q R,P I L Q,P F J K],[k A A A,k A A B,k A A K,k A A M,k Q L F,k E M L,k B G I,k G E L,k I T F,k M M M,k G O F,k G O S,k F G J]),
  ([P B G M,P M R S,P I K M,P L Q R,N E I L],[k A A A,k A A B,k A A O,k Q Q G,k Q S D,k Q S E,k B R T,k E K F,k M M J,k B R S,k Q S F,k L F A,k D O R,k E B E,k F M E,k K B S,k I M T]), ([N K M R,P L Q R,N E I L],[k A A A,k A A B,k A A J,k A A K,k Q L F,k Q S B,k Q S D,k Q S E,k B R T,k E F Q,k B L K,k F G J,k Q S A,k E K F,k M M J,k M M R,k B R S,k I S T,k F I L,k B G I,k Q S F,k B L T,k Q S G,k E B E,k E B G,k J D O,k J D Q,k J E B,k M M L,k D Q K,k D L T,k B M R,k I F A,k L L O,k I O O,k F J A,k F S O,k K B S]),
  ([P L Q R,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S B,k Q S D,k Q S E,k Q S I,k E F Q,k E K F,k I D L,k G O F,k L G R,k Q S F,k I T D,k G A O,k D O R,k E B L,k E I L,k M L A,k B F R,k F K G,k B F Q,k I O B,k F Q O,k E B T,k K R L]), ([P K M R,N E I L],[k A A A,k A A B,k A A J,k A A K,k Q L F,k Q S B,k Q S D,k Q S J,k E F Q,k E T K,k I D L,k I K J,k M G M,k E K F,k F I M,k I T D,k F I G,k G M S,k D G K,k L D S,k D D R]),
  ([N D E I,N E F G,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k Q L F,k E B G,k Q S B,k Q S J,k Q S K,k B R T,k E F Q,k E T J,k E I L,k Q S A,k F I M,k F G J,k B R S,k F I L,k E B E,k D G O,k M F M,k M M Q,k M E B,k K B S,k G M K,k I G L,k I T D,k M Q E,k I D K]), ([N E F G,N E I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S B,k Q S L,k E M L,k E T J,k B L K,k A E J,k Q S A,k I S S,k I T J,k B L J,k F I L,k G L F,k A I R,k J O T,k G S K,k G G D,k E J D]),
  ([P D E I,P I L Q,N F G M,P Q R S,P M Q R,P F J K,P L O R,N J M R],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q S F,k D D O,k B F S,k E M L,k D G O,k G A T,k G E L,k I T F,k M M F,k J E F,k E K A,k G T G,k L B G]), ([N E I L],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S B,k Q S D,k Q S E,k Q S J,k Q S K,k Q S M,k E F Q,k E T J,k Q S A,k E K F,k F I M,k F G J,k G A K,k G A M,k G A Q,k F I L,k B G I,k L D S,k D G O,k L L O,k M Q E,k D D O,k Q S O,k D O R,k E B G,k I M T,k M M F,k Q A B,k J D O,k F M A]),
  ([P I L Q,P Q R S,P M Q R,N F M Q,P F I L,N F G M],[k A A M,k A A O,k Q S Q,k L B G,k K G M,k G T G,k J D E]), ([P G M Q,P D I L,N F K L,N D E I,N F M Q,P J L Q,P I O Q,P F J K,P M Q R,P Q R S],[k A A B,k A A K,k A A M,k A A O,k F T S,k G T G,k B G I,k A A D,k J D E,k J E F,k B G G,k K G O,k K G R,k D O T,k O K G,k D L I,k I T R,k J A D,k J E D,k I R F,k E B T,k I O B])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P Q R S,N F K L,N D E I,P E F G,P F J K,P M Q R,N I L O,P K O Q,N O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k D J R,k B R T,k E T K,k A E J,k A K D,k F I R,k G A K,k G A Q,k E S O,k F F D,k D J T,k F E E,k G G M,k E E I,k L L F,k L M D,k G D D,k D B D,k M R J,k Q S R,k F A K,k E G I,k Q S S,k L B I,k L B K,k A M J,k A R I,k E E K,k A M I,k D O T,k M E F,k D L I,k I M T,k J A F,k F L M]), ([P L O R,P E F G,P F J K,N D E I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B R T,k E T J,k E T L,k B G I,k D B F,k A E J,k A K B,k F I R,k G A K,k G A M,k G A O,k G A Q,k I S Q,k D E A,k B G G,k B G Q,k L D S,k E R S,k L G R,k L I G,k L L F,k G I D,k L G S,k G B I,k G B L,k M Q E,k G E K,k F G J,k M R I,k E T Q,k K S D,k F F D,k Q S T,k F I M,k F I Q,k K S E,k L I J,k M Q I,k D A L,k E G F,k E L B,k F A F,k F E F,k Q G M,k E B Q,k G G O,k K E B,k L I A,k O A D,k A M K,k L L J,k D L K,k K Q G,k G F E,k D Q B,k I M T,k F M E,k J D S,k J E D,k K B E,k I T R,k D L I]),
  ([N B G M,P D I Q,P I Q R,P F J K,N F G S,N I O R,P J L O,N F M O],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B R T,k J D E,k A A D,k B R S,k K E F,k K E I,k B T I,k D A B,k F D Q,k L L J,k K B F,k J D S,k A E Q,k D L K,k I T Q,k A L G]), ([N B D I,P I Q R,P E F G,P F J K,N L O Q,N I O R,P J L O,P O R S,P M O R],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B F S,k E R T,k D D I,k B G I,k A E M,k A E J,k F I R,k G A K,k G A Q,k G B A,k B G Q,k G G M,k D L J,k L L F,k L M B,k G B L,k K A I,k Q T B,k A R G,k G T D,k D S E,k L A E,k L A F,k L A G,k L A I,k L A J,k B T B,k D A B,k F E F,k E T Q,k A R L,k D R G,k F B Q,k F D Q,k M S R,k A D R,k L K K,k L L J,k F M G,k A B E,k I M T,k D M B,k D Q B,k K Q I,k G F E]),
  ([N A D E,N J K R,P I Q R,N D E I,N E J L],[k A A K,k A A M,k D Q A,k D Q B,k K Q I,k G F E]), ([P B G M,P I Q R,P E F G,N D E I,P F J K,N L O Q,P M O R],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k Q T A,k B R T,k B G I,k D B F,k A E J,k G A J,k G A K,k G A Q,k D G I,k F I L,k F A F,k B G Q,k G G M,k F I G,k G T D,k G B L,k L A I,k L A J,k A R G,k E L B,k E T R,k E T S,k A R L,k E E L,k L A G,k B G D,k D F O,k D A O,k E G F,k L L E,k L L J,k D A S,k Q T D,k Q T E,k I M T,k Q R F,k F M E,k J A F,k M G B]),
  ([N Q R S,P E F G,P F J K,N D E I],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k Q T A,k B R T,k E T K,k B G I,k D B F,k G A K,k G A L,k G A O,k G A Q,k F F E,k F I M,k F I Q,k F I L,k B R S,k F A G,k B G G,k B G Q,k L A R,k D G M,k L I I,k A T R,k G B L,k M Q B,k A R G,k E L B,k L M B,k Q T F,k B G D,k J D E,k J E F,k L L E,k E L G,k K E E,k K E F,k K E I,k Q T D,k D A B,k E G F,k F D Q,k I T R,k J A A,k J A D,k L L J,k J E D,k L A J,k Q T E,k E B T,k F T Q,k I O B,k I R F]), ([N I L O,P B D I,N F G M,N F G Q,P Q R S,N B G M,N B F J,N L O R],[k A A A,k A A B,k A A I,k E G G,k B R T,k J A A,k J D R,k F A G,k F D R,k L A J,k L E A,k I M G,k F E D]),
  ([P B D I,N B G M,P B F G,P Q R S,P F J M,N F G Q,N F G M,N L Q R,N F G S,N B F J,N L O R],[k A A A,k A A B,k A A I,k A A M,k A A O,k Q L F,k Q S Q,k Q T I,k E F Q,k J D E,k F I L,k D A G,k J D O,k A R A,k K E F,k J D R,k L M B,k E G I,k F A T,k K I T,k L E B,k Q M L]), ([P L R S,P F J L,P F M O,N F G T,N F G S,N K O S,N K M O],[k A A A,k A A B,k L L K,k B R T,k E T L,k F A Q,k M Q K,k M T J,k L S F]),
  ([P F J L,P B D M,P Q R S,N F G S,P A B G,P O R S,P D I L,N L Q R,N F G Q,N F G O,P F M O,N F G T,N K O S,N K M O],[k A A M,k A A O,k Q L F,k Q S Q,k L M B,k Q T K,k F E O,k F F L,k D A T,k K B K,k L F M,k L F T,k F M J,k F M L,k J G G,k J K J,k K I F,k F F T,k L M E]), ([P I L R,P B D M,P Q R S,N F G S,P O R S,P A B G,P D I L,N M O R,N L Q R,P F I L,N F G O,N F G Q],[k A A I,k A A M,k A A O,k Q S Q,k K B K,k D A T,k L F K,k L F R,k F M J,k F M L,k J G G,k J K J,k K I F,k F G R,k L M E]),
  ([P I L O,P D I L,P Q R S,N F G T,P O R S,P A B G,N F G S,N F G O,N F G Q,P F J K,N E K L,N B G M],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k E R T,k E T K,k E T L,k B G I,k D B F,k J E F,k L A R,k L L F,k A E J,k J D E,k A A D,k K F E,k B F T,k B G G,k B G Q,k K F D,k M R J,k K E F,k A S F,k J D J,k J D M,k J D I,k B I D,k L M B,k A R G,k A L M,k D Q E,k L L S,k E A M,k D L M,k E T R,k A F L,k L D T,k L L G,k Q T M,k Q T L,k F E O,k A M K,k D M O,k M Q K,k M R E,k D L K,k B J G,k F K O,k L L D,k L L L,k L S F,k L M A,k J D S,k B J F,k E Q J,k F E Q,k F Q I,k J B D,k L M E,k E B T,k K I F,k K I G,k F E L,k E I A,k M T K]), ([N M O R,N I K O,N F G S,P F J K,P M O S,N F G T,N E F M,N K M R],[k A A A,k E L I,k D E J,k L S F,k E T R,k F D K,k L L G]),
  ([P J K O,P M O Q,P Q R S,N I K O,P F J K,N F G M,N F G Q],[k L A I,k L D T,k I M G,k F D F]), ([N B G M,N E K L,N F G S,N F G T,P Q R S,N L O R,N F G Q,N F G M,N K M R,P A B G,N F G O,P F J K,P B F G],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B R T,k E T K,k E T L,k B G I,k J E F,k L A R,k L D S,k L L F,k A E J,k J D E,k A A D,k F I L,k A T O,k F A G,k B G G,k M R J,k A R T,k J D L,k Q T J,k D L F,k Q T O,k B T I,k D A O,k F E I,k F E O,k M Q K,k M Q R,k Q T Q,k L M B,k E L G,k Q T R,k E T Q,k E T R,k M R K,k L L S,k F E D,k J R E,k L E A,k D L K,k I T T,k J D S,k E D M,k K G I,k K G T,k L L T,k L S I,k E I A,k M T T,k L L I])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P B G M,P A B G,N K M S,P F L O,N F G M,P F J K,P Q R S,N K M Q,N K M O,P M R S],[k A A A,k A A B,k A A M,k A A O,k Q L F,k Q S Q,k F M E,k E T L,k G B M,k A R G,k L E S,k F E O,k M Q K,k M Q R,k F L S,k F M B,k L A G,k L A I,k L B O,k E T Q,k F E D,k M R K]), ([P A B G,N F G Q,N F G S,P Q R S,N F G O,N F G T,N L O R,N F G M,N K M R,P F J K,P B F G],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k D S K,k E T J,k E T K,k E T L,k B G I,k D B F,k L A R,k L D S,k L L F,k A E J,k A A D,k F G J,k F I L,k B G G,k B G Q,k M R J,k L L O,k G B I,k G B L,k A R G,k E L D,k Q T T,k J D E,k J E F,k Q T S,k Q T J,k A R R,k B A I,k K E J,k K G G,k D L F,k L F O,k L G A,k L L R,k B A J,k L M B,k L L T,k F M J,k F M L,k F E O,k F A A,k J G G,k J K G,k K B G,k Q T M,k K I G,k K M S,k I Q D,k L M E,k G I B,k F A T,k F F T,k K A D]),
  ([N M O R,P M O Q,N F G Q,P F J K,N A D E,N A B G,N F G M,N K M R],[k A A A,k A A B,k A A K,k A A M,k Q L F,k Q S Q,k E R L,k D E J,k D S K,k E T L,k B G I,k E T R,k L E B,k L D T,k F A T,k I Q E,k I Q G,k G T A,k G F S,k M R E,k K R A,k F E O]), ([P J K O,N F M O,P O R S,P M O R,P Q R S,P M O Q,P F J K,N F G M,N F G Q],[k A A B,k A A M,k A A O,k Q S Q,k L A I,k Q T R,k D B I,k G T D,k B T J,k J D E,k K E F]),
  ([N O Q R,N F G S,P F J K,N K M R,N A B F,N F G M,N F G Q,N F G T,N L O R,P Q R S,N A D E,N A B G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B R T,k F G R,k B G I,k D B F,k L D S,k F I L,k F A G,k R A B,k B G G,k B G Q,k L M B,k G B I,k G B L,k R A D,k E L D,k E T R,k L L S,k M Q S,k K E A,k K E B,k F E D,k F E I,k D Q B,k L B O,k L E A,k G F E,k D M O,k J E F,k G T G,k G T J,k D E Q,k M T T,k E O S,k G O M]), ([N B G M,P Q R S,P O Q R,N F O Q,N F G O,N L Q R,N A B F,N A B G,P I L M,P F J K],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q S Q,k I Q F,k B R T,k J E F,k D S L,k F A K,k D M O,k K I F,k L B T,k J G G,k G T L]),
  ([P E F G,P F J K,N D E I],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q S Q,k Q T A,k Q T G,k E T K,k B G I,k D B F,k G A K,k G A L,k G A M,k G A O,k G A Q,k G A R,k I S R,k B G Q,k L A R,k L G R,k L L F,k G B L,k R A A,k M R J,k A R G,k A B K,k I M T,k R A E,k L M E,k M R K,k E T Q,k L A I,k L L G,k I M G,k F D R,k R A F,k A J L,k G T L,k L B R,k L B S,k F E L,k F A A,k M Q O,k M T K,k G T F]), ([P K M O,N E J L,N G M S,P L R S,N A B G,P F G K],[k A A J,k A A K,k A A M,k B L K,k G Q T,k I D J,k B L J,k D O A,k G L K,k M J E,k I T B,k E D F]),
  ([N F G S,N F G Q,N M O Q,N A B G,N E F G,P J K O,P Q R S,P F J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k L L G,k B R T,k E T K,k E T L,k F D R,k B L K,k A E J,k K F M,k M R L,k K B T,k B L J,k D A T,k F A K,k B E M,k B E Q,k F E O,k K F S,k M J G,k E J D,k G G D,k R A I,k M Q K,k B J G,k B R A,k L A T,k M D O,k E E B]), ([N G J L,P M O S,P J K O,N A B G,N D F G],[k A A G,k A A J,k A A K,k D O A,k E E B,k J D D,k G L F,k L A T,k D M F,k F K O]),
  ([N J L Q,N K M O,P F J K,N K O R,P Q R S,N M O Q],[k A A A,k A A B,k A A M,k A A O,k Q S Q,k F B R,k B F S,k B R T,k E T K,k B R S,k F A K,k F A M,k A T R,k M Q B,k M R J,k M T E,k K T B,k L M M,k G D M,k G B T,k M B T,k E L G]), ([P L Q R,P J L Q,P Q R S,N E F G],[k A A A,k A A B,k A A J,k A A K,k I L E,k E T K,k E I R,k M R J,k I D M]),
  ([P G J L,P Q R T,P F G M,P J K O,N K M O,P M O S,N A B G,N F G Q,P B G M,P F G O,P J L Q,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k L D M,k M D O,k A E J,k G A K,k B D S,k G M E,k G T F,k A E I,k K F S,k D M F,k I T B,k F K O,k E B T,k J B T,k K F R,k D M D,k F A A,k M R S,k M T K,k M B J,k K T G,k F J F]), ([N K M O,N F G Q,N A B G,N E F G,P J K O,P B G M,N M O Q,P Q R S,P F J K],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k F G A,k E T L,k F D R,k A E J,k K F M,k D J R,k K B T,k G G M,k I I Q,k B E G,k R A L,k B Q K,k R A M,k E J M,k D A T,k F E L,k F E O,k M Q K,k R A O,k E I R,k R A K,k A M B]),
  ([N B F G,P G J L,P L R S,P F G S,N A B J,P O S T,P B F O,N F G Q,P J L Q],[k D M I,k J I M,k F L G,k D O L,k B F G,k M J O]), ([N F G Q,P J K O,N A B G,P Q R S,N E F G,P B G M,N M O Q,P F J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A J,k R A Q,k B R T,k E T L,k F D R,k B L K,k A E J,k K F M,k F T L,k G Q T,k I I G,k L A R,k M D G,k K B T,k B L J,k A D B,k D O A,k F I B,k O A Q,k G G E,k D O K,k D A T,k F A K,k J G F,k F E O,k R A R,k G L K,k G M R,k E E D,k M J Q])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P K M O,P B F G,P B G M,P G M O,P O Q R,P Q R S,P F G M,N G M R,N L Q R,N G Q R,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A G L,k B E A,k G M E,k E J Q,k E T L,k A Q J,k E I L,k E I Q,k B L K,k G Q T,k A E J,k B D S,k F I B,k A Q I,k B L F,k B L J,k G G E,k G B Q,k G M R,k G L K,k B D L,k E E D,k M J R,k M J Q,k F A A,k F E O,k D A Q,k K O I,k K G M,k G D T,k G Q J,k D O M,k M F D,k Q L J]), ([P B F G,P G M O,P B G M,P O Q R,P Q R S,P F G M,P J K O,N L Q R,N E F G,P F G Q,P M R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k Q L F,k Q S Q,k A G L,k B E A,k G M E,k G M S,k G M K,k E T L,k A Q J,k E I L,k E I Q,k B D S,k R A T,k A Q I,k B L F,k G B Q,k M Q K,k M Q O,k F E O,k F A A,k D A Q,k K O I,k K G M,k G D T,k G Q J,k D O M,k M F D,k Q L I,k Q L J]),
  ([P G M R,P O S T,P D I K,P I K M,P E G O,P M R S,P A B F,P F G M],[k A A M,k A A O,k L O I,k B K I,k F L G,k B K G,k J F O,k G D M,k J Q J,k K S R]), ([P O S T,P I L R,P G I L,P B D G,P F M Q,P Q R S,P O Q R,P A B F,P G M O,P D I K,P I K M,P E G O,P M R S,P F G M],[k A A M,k A A O,k Q S Q,k R B B,k G B R,k A A D,k K L R,k F L A,k J B M,k D L F,k K A R,k J F Q,k A B S,k F L G,k F O E,k L O L,k J L O,k M F D]),
  ([P I L R,P I K M,P G M O,P D I K,P O Q R,P F G M,P Q R S,P B D G,P G I L,P A B F,P M R S,N G O Q,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q S Q,k B E A,k D A T,k E R T,k M E I,k A A D,k B D S,k K J I,k G A S,k G B Q,k A Q I,k K G M,k K L R,k R B D,k B K A,k F L A,k F I B,k J B M,k B J F,k B R A,k G I R,k D L F,k G D E,k B Q T,k J T K,k K I F,k G E I,k I G L,k D O M,k J Q J,k F G G,k K S Q,k M D B,k F Q Q]), ([P E G M,P Q R T,P O Q R,N E F O,P G M Q,P G M O,P M O S],[k A A M,k A A O,k K I B,k K S Q,k M D B,k G D M]),
  ([P G M Q,N D E K,N B G J,N A B G,N G O Q,P D I L,P I L M,P O Q R,P G M O,P M O S,N K M R,P F G M,P Q R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B Q J,k B R A,k L O F,k I G L,k B R T,k E T K,k I K F,k M E I,k B Q T,k G D E,k D E Q,k B R S,k F B R,k F G G,k F A A,k A O Q,k R B F,k J Q J,k G E I,k K J J,k K J L,k E B T,k D Q E,k I O F]), ([N E G M,N B E J,N A B G,N G M Q,P J L Q,P B I K,P I K M],[k D R J,k K J D,k A B E,k D M D]),
  ([N K M O,N B G J,N A B G,P J L Q,N B F G,P G J L,N L Q R,P F G M,P Q R S,P B D G,P B G M,P G I L,P M R S,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k A D D,k A A T,k E Q T,k F B R,k F F T,k F G B,k M D O,k B R T,k E A J,k E F Q,k E T L,k D M F,k F D R,k I K J,k D O K,k A J L,k B E A,k B R S,k I O G,k A J Q,k G T L,k B D S,k D Q K,k R B E,k D Q O,k F E O,k M Q K,k F K O,k G I R,k G T F,k J B E,k D K G,k R B G,k E F L,k J T K,k J T M,k F E L,k F E M,k D L K,k I E J,k J B Q,k I T B,k D R A,k E B T,k A D O,k J B T,k R B I,k K S Q,k F Q Q,k M B J,k M D A,k M R S,k J I S,k E I A]), ([N J L R,P M Q S,N F O T,N E O S,N F O S,P Q R S,P J L Q,N E F M,N E F K,N D E J],[k A A A,k A A B,k E D F,k B R T,k E B T,k E T L,k K G E,k K G R,k F A Q,k L O K,k L T R,k F A A,k M T S,k K T O]),
  ([N G M Q,N F O S,N L Q R,N E F M,P Q R S,P G J L,N G O S,N F O T,N E O S,P J L Q,N E F K,N D E J],[k A A A,k A A B,k Q L F,k Q S Q,k O F Q,k B M G,k E S R,k R B K,k B K T,k M F F,k M J O,k M J L,k L O L,k F E O,k K G M,k D A Q]), ([N B G J,P G J L,P B D G,P Q R S,P M R S,P F G M,P F G Q,N L Q R,P G I L,P J L Q,N E F K,N B F G,N A B G,P B G M,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k A G F,k A A T,k A D D,k M D O,k R B J,k E F Q,k E T L,k D M F,k F G R,k E A A,k D O K,k A J L,k B E A,k I D J,k I K F,k L B D,k J G F,k G T L,k I T B,k I T D,k F I B,k G B Q,k A B S,k M E I,k E B T,k D L F,k F L G,k F O E,k K F J,k L O I,k A K J,k G D F,k G G B,k L T O,k R B L,k J L O,k L O G,k K A R,k M Q R,k F E O]),
  ([P G J L,P J L Q,P Q R S,P B D G,P F G Q,N E F K,N A B G,P B G M,N M O Q,P J K O,N E F G],[k A A G,k A A I,k A A J,k A A K,k Q L F,k Q S Q,k I L E,k M D O,k E I L,k D G G,k F D R,k F G R,k D G K,k K B T,k F I G,k B E A,k R B A,k B D S,k D M F,k R B M,k J D D,k J L S,k I R Q,k F O E]), ([N G J L,P M R S,P J K O,N A B G,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k D O A,k E I R,k E T L,k G Q T,k J D D,k G L F,k I A O,k L A T,k D M F,k R A K,k G B Q,k F L A,k M Q K,k K L R,k F E O]),
  ([P J K O,N A B G,P F J K,N M O Q,P B D G,P Q R S,P B G M,N E F G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k B G M,k R A S,k B R T,k E T L,k F G S,k B G K,k D J R,k G B J,k I I Q,k D E A,k D G I,k F I G,k R B Q,k R B O,k F A K,k R A L,k O A Q,k I I G]), ([N J K O,N M O Q],[k A A A,k A A K,k E T Q,k D B M,k D E F,k M O L])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N K M O,P G J L,P Q R S,P B G M,N E F G,P B D G,N M O Q,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k Q L F,k Q S Q,k F B R,k F F T,k F G A,k R B S,k E F Q,k E T L,k E I L,k F D R,k A A D,k D J R,k R B R,k K B T,k I I Q,k D E G,k R A L,k F G J,k I L E,k M D O,k F M E,k B E A,k F L S,k I S D,k B Q O,k B D S,k F G E,k M Q K,k F T I,k G B Q,k F E O,k L E O,k D A T,k K O T,k K F M,k K G M,k R B A,k A B L,k I T D,k R B D,k D L E]), ([N B F G,N K M Q,P G I L,P B D G,P Q R S,P O Q R,P M R S,P F G M,N E F M,P G J L,N G O S,N E F K,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k A R B,k B R T,k E F Q,k E T L,k D M F,k I D J,k I K F,k A A D,k D R B,k I T B,k I T D,k F I B,k O A Q,k E B T,k D L F,k F A K,k K F J,k A K J,k F S A,k G D F,k J F M,k G G B,k L O I,k A B S,k R B L,k F O E,k L O G,k J L O,k M Q R,k K A R,k F E O]),
  ([P G J L,N M O Q,P B G M,P Q R S,P B D G,P F J K,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R B S,k R B T,k E T L,k E I L,k E I O,k F D R,k F G R,k B L K,k A E J,k R B R,k I I F,k I I G,k L A R,k L A S,k L B D,k M D G,k K B T,k B L J,k D G J,k F I B,k O A Q,k I G R,k G B J,k G B Q,k A J L,k G G E,k F I G,k M E I,k F M K,k M J L,k R D A,k G L K,k R B A,k E E D,k K F M,k M J Q,k D A Q,k F E O]), ([P M O S,P D E G,N M O Q,P A B F,P F M O,P A B G,P B G M],[k A A M,k F K O,k F L S,k J B B,k E M F]),
  ([N M O Q,P Q R S,N E F G,P B G M,P B D G,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R B S,k R D B,k E T L,k E I L,k R B R,k E I R,k F S K,k I D J,k I D L,k L A T,k A B J,k F G J,k G B Q,k F M E,k K D J,k E A O,k R D D,k D I R,k M Q K,k F E O,k K O I,k M E R,k G D T]), ([N M O S,P Q R S,N E F G,P M O Q,P B G M,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B R T,k E F Q,k E T L,k E I L,k F D T,k F I B,k I K D,k A A D,k K B T,k D K L,k D E O,k M Q K,k D K M,k D E M,k F A O,k F E O,k O B A,k D I T,k E T S,k D G I,k M E R,k O D L,k F I G,k F L Q,k G I O,k G T B,k J K E,k D M F,k R B Q,k D K I,k F L I,k F L K,k L J T,k L O S,k I T D,k K A R,k D L F]),
  ([P F G M,P I L R,P Q R S,P B F Q,P M O S,P G M O],[k A A G,k A A M,k A A O,k Q S Q,k G M E,k L O Q,k D M F,k G D I,k F L I,k K M S]), ([P I L R,N M Q R,P G J L,P F J K,P Q R S,N E F G,P B F Q,P M O S,P G M O],[k A A A,k A A B,k A A K,k Q S Q,k R D G,k E T I,k D B F,k K B T,k O E G,k B T G,k D A J,k F D A,k M G Q,k L D S,k G M S]),
  ([P B F G,P G M O,P B G M,N K M O,N E F G,P Q R S,P F G Q,P G K O,P K O Q,P M O S],[k A A A,k A A B,k A A I,k Q L F,k Q S Q,k G M S,k G L R,k G M E,k E T J,k E J D,k K B T,k M G S,k F D S,k F I L,k G T D]), ([P G M O,P J K O,P M O S,N E F G,P B G M,P Q R S,P F J K,P G J L,P M O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k B Q L,k G T A,k J K E,k E T L,k B L O,k I I E,k G T G,k B L M,k R D I,k F E O,k M R E,k I D Q,k L D T,k R D J,k I T B,k O E G,k E B T,k L O Q,k K K L,k G D I]),
  ([P G M Q,N K O Q,N G M O,P D I K,P F G O,P Q R S,P M Q S,P B D G,P M O Q],[k B Q I,k G J A,k I G R,k J R Q,k F D F]), ([P F Q S,P J K Q,P E J K,P J K O,P M O Q,P G K Q,N E F G,N M Q R,P G J L,N G M O,P D I K,P Q R S,P B D G,P A B F,P B F Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k K D R,k F L K,k B R T,k E T L,k G D I,k K K K,k K K L,k F G I,k R D L,k M F F,k M F G,k F A Q,k E J D,k M T A,k M T S,k K T I,k L M I,k G D M,k G B T,k M B S,k K E G]),
  ([P O Q R,N M Q R,P M O Q],[k D I J,k D I K]), ([N G M Q,N K Q S,N O Q R,P L R S,P G J L,N M Q R,P J K O],[k A A A,k A A B,k A A J,k M F F,k B R T,k E T L,k M E E,k F A Q,k M R E,k M T S,k O B T]),
  ([N M Q R,P E J K,P G J L,N G M O,P M O S,P J K O,P L R S,P F G Q,P M O Q,P F J K,N E F G,P D I K,P Q R S,P B D G,P A B F,P B F Q,P G J Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k Q L F,k K E R,k R D O,k L A I,k F L I,k B R T,k E T L,k A Q J,k L K E,k L K F,k A Q I,k D E Q,k F G O,k F A A,k B L R,k R D M,k L Q B,k L Q D,k R D Q,k B E E,k G E A,k L O R,k G B R,k D O M,k M Q R,k K E G,k K K K,k L Q G,k F Q M,k M F A,k M A K,k F A Q,k M T J]), ([N O Q R,N F M S,P F J K,P G J L,N G O Q,P O Q S,N K O R],[k A A A,k A A B,k M F J,k O B T,k D F G,k B R T,k E T L,k F A A,k F A Q,k L M Q,k M T S])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N F G J,P B F Q,P L R S,P B D G,P Q R S,P F J K,P J K O,P B G M,P F G Q,N E F G,P G J L,N B F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k B D A,k R D E,k D M G,k B R T,k E F Q,k E T K,k E T L,k I T B,k A A D,k R D F,k A D A,k F L I,k I T D,k E B T,k R D K,k A B T,k L K F,k D L E,k K D R,k K E R,k R D R,k B J K,k D I I,k G T G,k B J L,k B J E,k M E E,k A E B,k K E G,k M R E,k A B Q,k A K I,k G B T,k F M R,k F M T,k A K Q,k L M K,k L M O,k J G K,k J K Q,k R D S,k M R J,k E L S,k G A E,k L O B,k F A K,k O B O,k I S F,k K I I,k G J E,k D R S,k M J E]), ([P K Q S,P L R T,P M O Q,P J K O,P J K Q,N E F Q,N B F G,P F J K],[k A A A,k A A B,k A A J,k A A M,k A A O,k L M Q,k E T L,k I E A,k G B T,k I T B,k E B T,k K E G,k K K L,k K T I,k M T A,k G D M,k M B S]),
  ([P K O Q,N E F Q,P J K O,N B F G],[k A A B,k A A J,k A A M,k K K L,k I D Q,k E B T,k I T B]), ([N K Q S,P E J K,P O Q S,P Q R T,P J K Q,P I K O,P D I K,P E G M,P F G S,P G J L,N O Q R,P L R S,N G M Q,P J K O],[k A A A,k A A B,k A A G,k A A M,k A A O,k O B T,k R D Q,k A T K,k B R T,k E R T,k E T L,k G A Q,k F D O,k G A S,k M T S,k K D O,k A Q I,k F A Q,k M F J,k M J E,k L M K,k G E D,k G B T,k D O M,k J Q O,k K G L,k K S S,k M D A,k F Q Q]),
  ([N F G J,P F G S,P M O Q,P J K O,N E F Q,N B F G,P F J K,P G J L,N O Q R,P L R S,N G M O,P M Q S,P Q R S,P F G O,P B D G],[k A A A,k A A B,k A A M,k A A O,k R E B,k B R T,k E F Q,k E T L,k I T B,k A A D,k D F J,k F D F,k F G L,k I T D,k M R E,k E B T,k D F G,k D L E,k K E R,k F A A,k R D L,k R E D,k K T I,k L M Q,k R E A,k G D M,k G B T,k F A Q,k K G Q,k M F F,k M D A]), ([P O Q R,P L R S,P G J L,P Q R S,P J K O,P F J K,N E F G,N B F G,P M O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q S Q,k G A E,k I A I,k I B B,k I J K,k I M G,k B R T,k E T K,k A A D,k J G K,k J S D,k L A T,k D L B,k I T B,k E B T,k I S F,k K E G,k K E R,k A K I,k G B T,k A K Q,k L M O,k L O B,k M R J,k K I F,k F A K,k F E L,k K I I,k O B O,k D R S,k G J E,k M J E]),
  ([P J L R,P L R S,P M O S,P G J L,P M O Q,P J K O,N B F G,P F J K,N G M O,P Q R S,P B D G,N E F G],[k A A A,k A A B,k A A K,k A A M,k A A O,k I E K,k M J E,k M J T,k D T M,k R E F,k E T L,k I T B,k B E Q,k E B T,k B F O,k K D R,k G D I,k K K K,k R E E,k M Q R]), ([P K Q S,P J K Q,P F J K,P M O Q,P J K O,P L R T,N B F G],[k A A M,k A A O,k L Q D,k R E A,k G D I]),
  ([P L R S,N B F G,P J K O,P B D G,P F J K,P B G M,P Q R S,N E F G,P G J L],[k A A A,k A A B,k A A J,k A A M,k A A O,k R D E,k B R T,k E T L,k R D F,k R E F,k R D K,k R E G,k D B L,k F A Q,k D D E,k D F G,k F A A,k R E I,k M T S,k O B T,k M R E,k I D Q,k L D T,k R E B,k R D T,k J J J]), ([P E F Q,P F O R,P F J K,P J K O,P M O R,N B F G,P G J L,P J L R],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k D M F,k L A O,k I S S,k F I T,k G D G,k G D I,k I S R,k J K Q,k G B L,k A K D,k B K E,k E S Q,k L J T,k L K E,k L K F,k O E G,k A R G,k A L S,k D I L,k I T B,k F G J,k F G O,k L K B,k D L A,k E B T,k D I R,k L Q G,k R E G,k K E G,k F E O,k G B R,k J B A,k L G F,k A B R,k F M T]),
  ([P B D I,N B F Q,P E G M,P I L R,P O R S,P M O R,N O Q R,P J K O,N B F O,N B F G,N E G J,P I K O],[k A A A,k A A B,k A A J,k Q S Q,k J F S,k B R T,k E F Q,k B L O,k B R S,k I T A,k I T D,k J F R,k D Q K,k I F G,k L A T,k F B F,k K Q Q,k F T B,k J K A,k I Q R,k I O A]), ([N O Q R,P I L Q,P M O Q,P I L R,P B D G,N G M O,P J K O,N B F G,N E F G,P Q R S,P F J K,P G J L,P J L R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k Q L F,k Q S Q,k M F A,k M F J,k B R T,k D M F,k D T A,k A A D,k K F M,k B R S,k B F B,k A T R,k G D B,k K F F,k K M M,k R E K,k K M S,k R E B,k F L I,k D F J,k F D F,k F G L,k A I M,k J J O,k F G O,k K D O,k K E O,k R E L,k D L E,k D L F,k J R Q,k K B B,k J J M,k L M L,k M F D,k G B T,k K E E,k K G M,k A I I,k M D A,k J B B,k G D M,k J Q O,k K S T]),
  ([N B F G,P J K O,P B D G,P Q R S,N E F G,P F J K,P G J L,P B G M],[k A A M,k A A O,k Q L F,k Q S Q,k R D B,k R E J,k R D F,k D I B,k F E O,k F F L,k R D K,k D I D,k D A T,k R E M,k D G Q,k I A I,k I J K,k D A O,k J G K,k K E F,k K I F,k G B T,k L O B]), ([P I L R,P O Q R,P Q R S,N E F O,N F M O,N L Q R,N L O R],[k A A M,k A A O,k Q S Q,k D A T,k D A O,k K I F,k K E F,k L O B,k G B T]),
  ([P O Q R,P B F G,P M O Q,P F G M,P Q R S,N E F G,P G J L,P J L O,P B F M,P G K O],[k A A A,k A A B,k A A M,k A A O,k Q L F,k Q S Q,k R D O,k D J T,k I A I,k I J K,k E T K,k E T L,k G Q J,k D J R,k J G K,k J I A,k I L D,k E J D,k I L S,k R E Q,k F E O,k M J G,k B E Q,k G M M,k B E O,k O B O,k G B T,k F E L,k K G M]), ([N E F M,N F M O,P L R S,N E F G,P F G M,P Q R S,P J K O,P F J K,N O Q R,P B F G],[k A A A,k A A B,k A A J,k Q S Q,k E L I,k D B G,k D B I,k E T L,k B L O,k G L G,k K E F,k B L M,k E I R,k B T J,k F E D,k F D F,k M E F,k G L R,k L D T,k G M I,k E J D,k G M S,k M K A,k M G O,k G O A,k F D J,k O B E])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P E F M,P L R S,P G J L,N O Q R,N E F G,P F J K,P J K O],[k A A A,k A A B,k A A M,k A A O,k Q S Q,k B R T,k E T L,k G B R,k G B S,k G B T,k B R S,k L E K,k L J E,k A T R,k F D F,k M R E,k K D O,k R D S,k L M K]), ([P L R S,P B F M,N G M O,N E F G,P G J L,P B F G,P Q R S,P M O Q,P J K O,P F J K],[k A A A,k A A B,k A A J,k A A M,k A A O,k Q L F,k E J I,k D B G,k E T L,k B L O,k A E J,k B L M,k R E R,k R E T,k R E S,k B J B,k G G Q,k G Q G,k B E B,k A M E,k M R E,k G M S,k G L R,k M G O,k E E D,k F G O,k M F B,k G Q I]),
  ([P J K O,P G J L,N E F G,P Q R S,P F J K,P B G M,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k Q L F,k Q S Q,k R D B,k R E O,k B R T,k D B G,k A Q J,k L A O,k B L O,k R D F,k A G L,k A Q I,k G B L,k B L M,k R D K,k A R G,k E J I,k R F A,k R E R,k D I B,k F A O,k F E O,k D I D,k M F A,k M F J,k D A T,k K F M,k G M S,k M G O,k M G R,k F G O,k D A O,k G Q I,k K D Q,k K E F,k G M Q,k J L F,k G B R,k K O T,k L G F,k G E F,k F M T,k D O M,k I Q J]), ([N L O R,N F M S,P K O R,N E F K,P I L R],[k Q L F,k Q S Q,k D A O,k F I L,k K E A,k L M T]),
  ([P E F M,P I L R,P B D G,P Q R S,N E F G,P G J L,P K O R,N E F K,P J L R,P F K Q,P F I L,P J L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A R D,k B R T,k E F Q,k E T J,k A Q J,k E I L,k B L K,k F I S,k G B R,k G B S,k G B T,k K L B,k A Q I,k B B O,k B L J,k L E F,k L G F,k L O A,k R F D,k B E K,k G B B,k M E L,k M G A,k M G E,k A Q L,k F A J,k E J D,k O A A,k L M J,k K O D,k G D Q,k D O M,k I Q J,k F M T,k J K S,k J K T,k K A M,k I T A,k D L F]), ([P K M Q,P K R S,P F G K,P I L R,N D G K,N B F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E F Q,k I D K,k A A D,k I T B,k I T D,k E B T,k D L F,k K K K,k K A M,k G D I,k L O O]),
  ([N G Q R,N I L O,P I L R,P F M Q,N E G J,P Q R S,P B G M,P L O R,N B F G,N E K L,P B D G,P F M R,N E F G,P G J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k Q L F,k Q S Q,k M G R,k B R T,k E F Q,k E M L,k E T J,k D M F,k D S O,k D T E,k B L K,k M G M,k K Q D,k F A J,k A S O,k M G S,k B L F,k B L J,k F G J,k O A A,k D T J,k D A Q,k F L A,k J B J,k R F F,k M Q E,k B J K,k F T D,k F L I,k J J K,k E A T,k I R B,k J B R,k I O L,k D L S,k D Q L,k J T F,k K A M,k I B M,k K S O,k M T L,k F J F,k M D A]), ([P M Q R,P F G K,P G Q R,P F G Q,P Q R S,P I L Q,N D G K,N I L O,N E G J,N B F M,N G K L,P A D E,P L O Q,P G J L,P F M Q,P B G M],[k A A A,k A A B,k A A G,k A A J,k A A K,k Q S Q,k I B F,k E F E,k F T D,k G T G,k B R T,k E A J,k E F Q,k E M L,k B L K,k D S O,k K I T,k M E F,k A S O,k B L J,k I Q T,k F A J,k E A T,k I R B,k J B R,k I O K,k I O L,k D L S,k D O G,k D Q L,k J I G,k J T F,k K T A,k I B M,k F J F,k M T L,k M B O]),
  ([P F G K,N B F Q,P B G M,P M R S,P L O R,P G Q R,P F G Q,P Q R S,P I L Q,N D G K,N I L O,N E G J,P A D E,P L O Q,P G J L,P F M Q,N F M O],[k A A A,k A A B,k A A J,k A A K,k A I K,k E T J,k B L K,k I F K,k B L J,k R F I,k B R E,k M Q E,k F M E,k J K D,k D O D]), ([N F M O,N B F G,P Q R S,P B G M,P L O Q,P L O R,N E F G,P I L Q,P G J L,P I L R,P B D G,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A F A,k D R I,k E T J,k D M F,k B L K,k G I D,k K D J,k K E F,k K F M,k K G M,k K L B,k K L R,k K E J,k B L J,k A M A,k R F G,k E E J,k B F L,k F S Q,k L Q S,k F L I,k F S B,k G D K,k A I K,k Q J L,k J B J,k F G J,k K Q R,k J B E,k D Q E,k R F J,k B B I,k D S D,k I O M,k M E G,k E B T,k G T G,k K K K,k M Q E]),
  ([N F G K,N E F Q,P L O R,P Q R S,P B G M,P L O Q,N B F G,N E F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k D T J,k E T J,k B B K,k M E G,k I T B,k G T G,k E B T,k M Q E,k K K K]), ([N B F G,P L O R,P B G M,P Q R S,P I L Q,P L O Q,P G J L,N E F G,P I L R,P B D G,P K O T,P M O Q,P F K M,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R F K,k E T J,k D M F,k B L K,k K D J,k K F M,k K G M,k K L B,k K L R,k B I D,k F K L,k B L J,k L R I,k J B J,k G D K,k K R I,k K R T,k Q J L,k R F G,k F G J,k K Q R,k B F L,k J B E,k A S L,k F L I,k D Q E,k R F L,k I F K,k R F I,k B R E,k M Q E,k F M E,k J K D,k D O D]),
  ([P L O R,P I L R,P Q R S,P B G M,P G J L,N E F G,P B D G,P K O T,P M O Q,P F K M,N E F M,N L Q R],[k A A A,k A A B,k A A J,k A A K,k Q S Q,k D A T,k D G O,k E T J,k B L K,k K F M,k K G M,k R F M,k B L J,k A G L,k G M S,k G Q J,k M G S,k M Q E,k E J D,k G L L]), ([N G K O,N E G J,N B F M,P I L O,N D G K,N D E G],[k A A A,k A A B,k A A K,k A A M,k A A O,k J R L,k E A Q,k E B A,k E F Q,k A A D,k B L J,k D L F,k J B R,k I T A]),
  ([N L R S,N O Q R,P K O R,P Q R S,P B D G,P B G M,N E F G,P G J L,P K O T,P M O Q,P F K M,P F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k D I B,k B R T,k E F Q,k A Q J,k E I L,k B L K,k G B I,k A A D,k E T B,k F E O,k F F L,k D I D,k F A L,k A Q I,k B L J,k B M I,k K L B,k D A T,k B D B,k K G B,k G B F,k R F E,k E K F,k K D J,k K G M,k R F O,k R F B,k D A O,k D G I,k F I L,k K E A,k K E F,k K E T,k F I G,k L Q E,k I D D,k G D I,k D E J,k K K J,k K K K,k G Q I,k G T D,k F I J,k M Q S,k A G L,k J B J,k K E Q,k J B B,k D O M,k R F Q,k B O T,k I F R,k B O S,k B B I,k I T D,k D L F,k J Q Q,k J R R,k K S T,k G J A,k F Q Q,k M F D,k M D A]), ([P M Q R,N F G J,P M O Q,P K O R,N D G K,P G O R,P G M S,N E F G,N O Q R,P G K L,P Q R S,P B G M],[k A A A,k A A B,k A A M,k A A O,k Q L F,k Q S Q,k B R O,k G T G,k E F Q,k E S R,k E T J,k A A D,k B Q G,k E J J,k K B O,k M E G,k B E Q,k D G R,k F E D,k F I J,k B E O,k F I L,k K D Q,k K E Q,k G B T,k G M Q,k L G J,k G E D,k K E F,k I T D,k D O M,k B I S,k D L F,k M D A,k J Q Q,k F Q Q,k K S T])
]
private def rs35 : List (List Lit × List Cid) := [
  ([N B F G,P J K Q,P G M Q,P F G M,P K O R,N L O R,P B G M,P B D G,N E F Q,N F G J],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k A G J,k E F Q,k D G I,k I T B,k A A D,k F I L,k E A A,k I T D,k F I G,k E B T,k D L F,k I I K,k K K K,k D E J,k M Q S,k G T D,k G J A,k G T J,k J R R,k F E I,k M S D,k M T T,k M B K,k K T I,k G D M]), ([N L O R,P G Q S,N E F G,P G M Q,P G O R,P K O R,P B G M,P B D G,N F G J,P G M S,N M Q R],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A Q M,k D G I,k F I L,k E K F,k F I G,k I I K,k D E J,k D E Q,k G T D,k F A A,k E J I,k B E G,k B E Q,k B F O,k G D I,k R F T,k G M I,k G M Q,k G O A,k K D Q,k O B E,k F E I]),
  ([N F G K,N O Q R,P B G M,N E F G,P F J K,P K O R,P B D G,P Q R S,P L R S],[k A A A,k A A B,k A A K,k A A M,k A A O,k E J D,k E J E,k E J G,k B B I,k R D E,k E T J,k E T K,k E T L,k G I K,k B O S,k I L S,k M J G,k M K A,k R F S,k M F G,k R G A,k D G O,k M G S,k M Q E,k L D S,k G M S,k L O T,k R F L,k G D I]), ([P K M Q,N B F G,P I O R,N G K R,P B D G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E F Q,k B L K,k I D K,k A A D,k B L J,k I T D,k G I F,k D L I,k K A O]),
  ([N B F G,P B M Q,P Q S T,N F Q S,P L R S,P I O R,N G K R,P B D G],[k A A A,k A A B,k A A G,k R G D,k E T L,k D M F,k M Q R,k B J O,k F O B,k J O S,k A B R]), ([P E F Q,P L O R,P L R S,P F G K,P F J K,N D E I,P G J L,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q T A,k B R T,k E T J,k E T M,k B G I,k B L K,k A K D,k A K E,k F I T,k G D I,k J K Q,k A R F,k D E E,k B G G,k B L J,k A L S,k A Q I,k L Q A,k L O T,k L O O,k G B I,k D L A,k M R I,k M G R,k A S D,k F F D,k F A J,k L Q F,k F A A,k L Q D,k M T R,k R G E,k G L L,k J A T,k M Q E,k F M T,k G L D,k A S I,k I Q J,k D O M,k D O T,k G D Q,k K O E]),
  ([N B M Q,P A D E,N A B F,N J L O,P J L Q,P B E J,P F J L],[k J L B,k J L I,k E D D,k I O B]), ([P A D E,N A F G,N F M Q,P J L Q,N F G J,N J L O,N A B M],[k A A O,k I O M,k I Q J,k E D D,k K G R]),
  ([N A D E,N G K R,P I O R,N D E I],[k A A G,k A A J,k A A K,k A A M,k A A O,k D O T,k B L K,k A K E,k K O E,k B L J,k A Q I,k G D Q,k D O M]), ([N A B M,N F M Q,P J L Q,N F G J,N J L O,P A D E,P F G K],[k A A J,k A A K,k R G I,k B L K,k I Q O,k B L J]),
  ([P B F G,P L O R,P Q R S,P F G K,N D E I,N E F J,N E F K,P G J L,N E F G,P K R S,P B G M],[k A A A,k A A B,k A A G,k A A J,k A A K,k Q L F,k A G K,k G M A,k A G L,k B R T,k E T J,k E T K,k D R B,k E I M,k B L K,k G L F,k M F K,k B L J,k E K G,k F J M,k G L L,k G L O,k A B B,k M Q E,k M R I,k M R J,k G Q J,k F F D,k F A K,k R G J,k R G K,k F M T,k J L E,k R G G,k M E M,k D M D,k G Q B,k K G E]), ([N F M S,P F K Q,P B D G,P D I O,P G J Q,P L O R,N B M Q,P Q R S,P K R S,P F G K,P F J K],[k A A A,k A A B,k A A K,k Q L F,k L O A,k L M J,k E T J,k L M O,k F A A,k M R I,k B L R,k F F D,k J K S,k K A O]),
  ([P I O R,P F M Q,P M Q R,P L O T,P F G K,P Q R S,P K R S,P E G K,P D I O,N D G K,N O Q R],[k A A A,k A A B,k A A M,k A A O,k K A O,k D B D,k E T J,k K S O,k J T G,k G D M,k I B M,k M D A,k M T L]), ([P J L Q,P D I L,P Q R S,P F G K,P L O T,P M Q R,P E J K,P L O R,P K R S,P D I O,N O Q R,N G K L,P B D G,P A B F,P M Q S,P E J L,P G J Q,N B M Q,P F J K,N G M Q,N E F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k Q L F,k I D I,k B M M,k K J D,k E T J,k A Q J,k D S O,k B G I,k B L J,k A Q I,k B G G,k G B I,k K G E,k R G M,k G B T,k K G R,k F K R,k J B B,k J B J,k E A T,k J B R,k R G O,k D L S,k F F D,k M R I,k K S M,k F J F,k M D A,k F E L,k M T L,k J T F,k I B M]),
  ([N F G J,P A B M,N O Q R,P B D G,P Q R S,P L O R,N E F G,P G J L,P F J K,P B G M,N E F Q,N B F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k Q S Q,k D G R,k E I S,k E J A,k A D E,k R D B,k R F B,k D M G,k B R T,k E F Q,k E T J,k E T K,k E T L,k E T M,k A G D,k B G I,k I T B,k A A D,k K K J,k R F L,k B L J,k E T R,k E T T,k I T D,k B G G,k E B T,k D T S,k I F K,k D L F,k D L I,k K K K,k R F R,k M Q E,k D E E,k M Q R,k F M T,k F T S,k M E F,k E D D,k F A J,k R G Q,k D B J,k F A K,k F A A,k M R J,k I F T,k G I I,k K T F,k J T G,k G D M,k F F A,k M B I,k O A F]), ([P K Q R,N B G J,P A D E,N G K L,P I O Q,N D G K,P L O Q,P G J L,P F G J,N E F Q,P M Q R,P A B F,P F G K,P Q R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q S Q,k E F F,k I F T,k B R T,k I D T,k B L K,k I D M,k A A D,k J T G,k B L J,k M R J,k D L I,k F A K,k L E F,k O K Q,k F T D,k F R F,k I O F,k K J M,k I Q S,k E G I,k J A K])
]
private def rs36 : List (List Lit × List Cid) := [
  ([P B D I,N A F M,P A D E,N B G J,N G K L,N L Q R,P J K Q,N G M Q,N B F M,P G K Q,N B M Q,N E G J],[k A A A,k A A B,k Q S Q,k B O J,k E F Q,k I T A,k J B R,k E A T,k I Q T,k K I T,k K J B,k E G I,k E B T,k J A K,k I O F,k I Q S]), ([P A B M,P A D E,P L O R,N O Q R,P F J K,N D E I,P Q R S,P G J L,P B G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k D G R,k Q T A,k A D E,k B R T,k E T J,k E T K,k E T L,k E T M,k F G R,k B G I,k B L K,k D B F,k A K D,k F O R,k A A D,k D E A,k B G G,k B L J,k B G Q,k A L S,k F O T,k F Q A,k D L A,k A R G,k R F B,k E T T,k R F R,k D E E,k R G B,k I F K,k R G F,k R G L,k D M F,k R G R,k I D K,k I D M,k I E F,k M Q E,k M R I,k M R J,k F A J,k F M T,k F T S,k E R J,k F F D,k F A K,k B B E,k D B D,k J L L,k K K E,k L E F,k J K R,k F K R,k F T D,k J B J,k R G S,k E F I,k F A A,k R G T,k D L I,k A L B,k R G O,k K J A,k E A T,k I Q T]),
  ([N K Q R,N A B M,P B J K,N B F M,P M Q R,P Q R S,N G K L,P E J K,N G M Q,N E F M,P L O T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k F A A,k E M L,k E T J,k B L K,k K D J,k B L S,k J I S,k J J G,k K J B,k M T L,k B L J,k A S O,k B L R,k A D F,k J B B,k M D A,k D O D,k E A T,k G D M,k J B R,k K T M,k D L S,k J I I,k A B G]), ([N I O Q,N A B M,N J L O,P A D E,P F G K,P M Q R,P F J K,P E J K,P L O R,N O Q R],[k A A A,k A A B,k A A J,k A A K,k A A O,k Q L F,k D B D,k F F A,k B R T,k E T J,k E T K,k B L K,k F R F,k I Q J,k F F D,k B L J,k E D D,k M R I,k K T F,k F Q Q,k M B I,k M D A,k O A F,k K G R,k F A K]),
  ([P A D E,P L O R,P Q R S,P F J K,P G J L,N O Q R,P B G M,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q S Q,k D G R,k Q T A,k R I A,k B R T,k E F Q,k E T J,k E T L,k E T M,k F G R,k B G I,k B L K,k D B F,k A K D,k F O R,k A A D,k A D F,k I Q J,k I Q Q,k D E A,k B G G,k B L J,k B G Q,k A L S,k A D B,k A R T,k A S G,k D L A,k D O K,k A R G,k R F B,k E T T,k R F R,k D E E,k R G B,k I F K,k R G F,k R G L,k D O D,k D M F,k A B R,k J B J,k J D D,k I O F,k E B T,k K K K,k M Q E,k G T G,k M E F,k F A J,k R I D,k R I B,k G S Q,k R G S,k J T G,k I T D,k D L I]), ([N G K Q,P L O R,N B F G,N A D E,N O Q R,P J O Q,P E I O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k E R T,k E T J,k B L K,k G A S,k B L J,k A Q I,k D O M,k G D Q,k K I M,k K I Q,k D B D,k D Q D,k F F D,k I T B,k M R I,k I D M]),
  ([P F G J,P E I O,N K M R,P D E K,P A B F,P L O R,P L R S,P J K Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k Q L F,k E T J,k I E A,k L E E,k I D K,k M R M,k M Q E,k F F D,k F K R,k K Q S,k J B E]), ([P L O R,N O Q R,P Q R S,P G J L,P F J K,P B G M,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q S Q,k D G R,k Q T A,k R I E,k E T J,k E T L,k E T M,k F G R,k B G I,k B L K,k D B F,k A K D,k A K E,k G B A,k A A D,k D O T,k M Q F,k D E A,k I I E,k B G G,k B G Q,k B M A,k A L S,k A Q I,k G B I,k G B L,k D L A,k D O M,k A R G,k R F B,k G D S,k B S F,k E T T,k F B F,k R F R,k D E E,k R G B,k I F K,k R G F,k R G L,k A T E,k D M F,k R I F,k D Q E,k I F T,k G F M,k G F Q,k F A A,k B B B,k A S E,k D Q G,k Q J L,k R I G,k I T B,k R G R,k A L J,k A B R,k B A K,k J B E]),
  ([N A D E,N F G J,P F G K,P F G M,P K O R,P G J L,N L O R,N O Q R],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B B Q,k D E B,k B R T,k E S R,k G A J,k F I L,k B L J,k F A G,k K B O,k I F R,k D O M,k G D Q,k K E K,k K E L,k D A O,k F E D,k D Q B,k F E O,k M E F,k I T B,k G L L,k G M I,k M Q R]), ([P D E J,P G K Q,N L O R,P F G K,P L R S,N J K O,N F G J,P A D E],[k A A A,k A A B,k A A J,k A A K,k A A M,k Q S Q,k I O M,k E T R,k E T L,k B L K,k F R F,k I T B,k F S M,k B L J,k K E T,k J L E,k F S L,k I Q O,k F E I,k M Q R,k M T T,k F O B]),
  ([P B F G,P M Q S,N E F K,P J L O,P G J L,P K O R,P O R S,N O Q R,P F G M,P F G K],[k Q S Q,k G M I,k A G K,k M E F,k G Q A,k F E D,k K E A]), ([P I L O,P A B F,P E J K,P J K Q,P M Q S,P B D G,P K O R,P O R S,N G K O,P D I L,N E F K],[k A A J,k A A K,k A A M,k A A O,k Q S Q,k I D G,k J R L,k B L K,k K E A,k R B S,k B L J,k L M T,k J B J,k G B T,k F K L,k K E F]),
  ([P M Q S,P J K Q,N L O R,P K O R,P F G M,P B G M,P B D G,N F G J,P G J L,N O Q R,P E J K,N E F K,P F G K],[k A A A,k A A B,k A A G,k A A M,k A A O,k Q L F,k R I J,k B R T,k E F Q,k A A D,k F I L,k F A G,k I F R,k R I L,k D M F,k I T D,k D L F,k R I M,k F E D,k M E F,k L O R,k R F T,k F Q L]), ([P G K Q,N F G J,P G J L,P L R S,N L O R,N E F K,P B D G,P F G K,P F G M,P B G M,N O Q R,N J K O,P Q R S],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k B B Q,k I F T,k E F R,k E T R,k B R T,k E T L,k A A D,k F I L,k B L J,k F A A,k R I J,k F A G,k I F R,k R I K,k E B T,k R I O,k M Q R,k F S I,k G I F,k G L L,k K K K,k I T D,k F Q L,k F Q M,k D L F,k L O M,k L Q E,k J R L,k K E B,k F E I,k D R S,k M S S,k M J E,k M A D]),
  ([N F G J,N O Q R,N E F K,P G J L,P B D G,P F G M,P F G K,P Q R S,P L R S,N L O R,P B G M,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B B Q,k F F F,k R B S,k R I Q,k E F R,k E T R,k B R T,k E T L,k A A D,k F I L,k B L J,k B O Q,k M D T,k R I J,k F A G,k M Q R,k M E A,k R I L,k F E D,k D M F,k I T D,k K E A,k D L F,k L M T,k J R L,k F Q E,k J B J,k K E F,k F K L]), ([N O Q R,P G J L,P Q R S,P B G M,P F J K,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R I I,k B R T,k F G R,k B G I,k B L K,k D B F,k A K D,k A A D,k D R B,k D G I,k F I L,k F A G,k B G G,k B L J,k B G Q,k A L S,k F I G,k G B I,k G B L,k D L A,k I I K,k A R G,k R F B,k E T R,k E T T,k D E J,k R F R,k G T D,k R G B,k E J I,k I F R,k R I R,k I E F,k L B A,k F E D,k F R Q,k G Q I,k K E K,k K D J,k J B J,k G D Q,k R F Q])
]
private def rs37 : List (List Lit × List Cid) := [
  ([P G J L,P Q R S,P B G M,P F J K,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q S Q,k R A G,k R I S,k B R T,k E T J,k B G I,k B L K,k A K D,k A A D,k E I M,k I M M,k B G G,k B L J,k A L S,k I K A,k F A F,k G B I,k D L A,k R D B,k R F B,k I J K,k E T Q,k L B A,k I J E,k I M B,k M R K,k K E A,k K E B,k E J E,k I I M,k D A K,k G L O,k O B O,k I T B,k F E L,k E D E,k I L E]), ([P O Q R,P F G J,P Q R S,P M O Q],[k A A A,k A A J,k A A K,k I J K,k I D M,k L A T,k M R K,k E T Q]),
  ([N B F M,P E L O,P L O Q,P M Q T,P B G M,N G J L],[k A A J,k A A K,k A A M,k A A O,k J D D,k J B A,k D O A,k K D J,k F M D,k E A O,k K J F,k J B B]), ([P E L O,P M Q T,P Q R S,P M Q S,P F G J,P Q R T,P L O Q,P B G M,N G J L,N E F K],[k A A A,k A A G,k A A J,k A A K,k R J B,k K G I,k G L F,k D M F,k F K S,k Q O O,k L E E,k L O A,k F A A]),
  ([N L O R,P M Q S,P L O Q,N G J L,P Q R S,P F G J,P B G M,N E F K,P K O R,N I L O,N D G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F E I,k E F J,k E T J,k G L F,k I D K,k I D O,k D M F,k M S D,k O A E,k D K D,k R J D,k E D M,k I T S,k J A E,k L E I,k J D D,k F K S]), ([N F M S,N F J L,N B F J,N L Q R,P I O R,N D G J,N E F K,P F G J,P J R S,P K Q R,P Q R S],[k A A M,k A A O,k Q S Q,k L M G,k L O A,k A A D,k K A K,k K G B,k D L I,k E G I,k J A A]),
  ([P B F M,P I O R,P F G J,N B F J,N L Q R,N D G J,N E F K,P Q R S,P J L O,P L O Q,P M Q S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A G I,k D J B,k I D O,k D M F,k F K S,k F L A,k L E E,k L E L,k L I L,k F A A,k F A D,k B S J,k D F A,k F B Q,k R J F,k G B T,k Q O O,k K G M,k F E L]), ([P M Q S,N I L O,N D E I,N L Q R,P F G J,N B F J,N E F K,P Q R S,N O Q R,P B G M,N G J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k F E D,k E T J,k E T K,k B L K,k I D M,k A K D,k A A D,k D D T,k I E S,k A L S,k I D Q,k D L A,k E T R,k G I D,k A O A,k E E S,k R J E,k M O O,k M R I,k G T G,k F F D,k D B D,k R J G,k J B A,k J D D,k K D J,k E A O,k J B B,k K I T,k K J A,k E G I,k O K G,k J A F,k D L I]),
  ([N I L O,P Q R S,N D E I,N L Q R,P F G J,N B F J,N E F K,N O Q R,P B G M,N G J L],[k A A A,k A A B,k A A J,k A A K,k Q L F,k R J I,k E T J,k E T L,k I D K,k D J E,k M Q R,k M Q E,k F E O,k D A O]), ([N B F M,P I L O,P M O Q,P B G M,N G J L],[k A A J,k A A K,k A A M,k A A O,k Q S Q,k J D D,k J B A,k D O A,k K D J,k F L Q,k E A O,k K E Q,k J B B]),
  ([P Q R S,P B G M,N D E I,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R I T,k E T K,k B G I,k D B F,k A K D,k A A D,k E I R,k B G G,k B G Q,k A L S,k G L F,k I D L,k I D M,k G B I,k G B L,k D L A,k D M F,k F G J,k M R J,k A R G,k R D E,k F K K,k R J A,k R J J,k K E A,k R J K,k F K L,k F L A,k K E F,k L A T,k L J A,k G B T,k E T R,k F I L,k L M T]), ([N G J L,P B F M,P I Q R,N D G J,P O Q R,P L Q R,P F J K,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k E E T,k E I R,k E T J,k E T K,k A A D,k G L F,k I D J,k I D L,k I D M,k L A A,k D M F,k M Q B,k F G J,k M Q I,k G B I,k F K K,k F K M,k F L A,k L A T,k L I L,k L J G,k E T Q,k B S J,k L J L,k F B Q,k K E A,k E G F,k F E F,k J A A,k M S R,k D L J,k F L D,k K A L,k L M G]),
  ([P F G J,P G J L,P B F M,P O Q R,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k B R T,k E T J,k E T K,k G L F,k I D J,k I D L,k D M F,k M Q B,k M Q I,k F K M,k F A F,k L B A]), ([N G M R,P J L O,P I Q R,P D I Q,P B D G,N E F K,N F M O,P A B M,P M O R,N D E J,N E F G,P L Q R,P G J L],[k A A A,k A A B,k A A G,k A A M,k A A O,k Q L F,k M G A,k M G B,k B R T,k E T K,k E I O,k F I L,k E D E,k F A M,k M G F,k F M S,k K E B,k K E I,k O A B,k E J D,k G B T,k L M J,k L M T,k K A Q,k M E J,k J G R]),
  ([N L O Q,P F G R,P B F M,P A B F,N F M O,P I Q R,P D I Q,P B D G,N E F K,P M O R,N D E J,N E F G,P L Q R,P G J L,N I L O],[k A A A,k A A B,k A A M,k A A O,k Q L F,k A B R,k F E F,k B R T,k F A F,k R J Q,k B E K,k F L A,k G B S,k O B G,k E L G]), ([N B F G,N F M O,P O Q R,P G J L,P B F M,P A B F,N E F G,P I Q R,P B D G,N E F K,P M O R,P L Q R,N I L O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k A F A,k R J O,k B R T,k E F Q,k E T J,k B L K,k A A D,k I T B,k I T D,k B L J,k E B T,k D L J,k K A F,k R J R,k I L B,k I L Q,k M Q I,k F A J,k D T J,k B O M,k K R L,k O A A,k G D K,k L Q L])
]
private def rs38 : List (List Lit × List Cid) := [
  ([N F M O,N I L O,N E F G,P L Q R,P B G M,P O Q R,P B F M,P I Q R,P B D G,P A B F,P F J K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k E T K,k B G I,k B L K,k G I D,k L B D,k B G G,k B L J,k R J M,k M Q B,k G B I,k R J S,k A B K,k F J M,k F L R,k E J D,k E J I,k M G F,k F J R]), ([N I L O,P A B F,P B F M,N D E I,P B G M,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R J L,k E F Q,k D A F,k A K D,k A A D,k E I O,k F F E,k F I M,k F I O,k F I Q,k A L S,k F K R,k D L A,k G I D,k R J T,k R J M,k B J B,k F K M,k G B Q,k R J O,k F D R,k D B A,k M E S,k K B T,k F E S,k F J O,k F L A,k I T D,k K L T,k D L J,k A L F,k A L E]),
  ([P F M O,P A B F,P I Q R,N F G J,P B F M,N D E I,P F G M,P G I Q],[k A A A,k A A B,k A A I,k A A M,k A A O,k Q L F,k F K M,k E F Q,k G B Q,k A A D,k D G J,k M E S,k F I G,k F J O,k F L A,k I T D,k K L T,k D L J,k A L F,k A L E]), ([P A B F,P B F M,P F J K,N D E I,P B G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A B R,k R A G,k R J L,k R K A,k B R T,k E F Q,k E T K,k B G I,k B L K,k D B F,k A K D,k A A D,k E I M,k E I O,k F F E,k F I M,k F I Q,k D A G,k K D Q,k B G G,k B L J,k B G Q,k A L S,k B L B,k K B T,k G B I,k G B L,k D L A,k K E A,k A R G,k G I D,k R J M,k B M B,k R J O,k R K B,k B D S,k K E F,k K E Q,k M E S,k A K I,k G B S,k G B T,k A K Q,k E S L,k L J A,k L J L,k G J D,k F I L,k E T Q,k M G B,k M G F,k F M S,k B L M,k F A M,k E J D,k J G R,k O A B,k F J M,k L M J,k I T D,k K A Q,k D L J]),
  ([N A D E,N G K R,P I Q R,N D E I],[k A A G,k A A J,k A A K,k A A M,k A A O,k D Q A,k B L K,k A K E,k K O F,k B L J,k A Q I,k G D Q,k D O M]), ([P E F M,N I L O,P M O R,P I Q R,N D E I,N A B F,P G J L,P G J O,P L Q R,P O Q R,P F J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k Q L F,k R A G,k B R T,k E T J,k E T K,k D M F,k B G I,k A E J,k G B S,k A Q S,k E I O,k A F Q,k B G G,k G G M,k E S L,k L J D,k L J K,k G B I,k G K I,k M Q I,k D M S,k M G B,k M G F,k F A F,k E E L,k F A M,k E J D,k M G A,k O A B,k F E G,k G M A,k R K E,k I Q J,k F M S,k J I A,k J I D,k M E J,k I O B,k G Q A,k E D E,k K E B]),
  ([P M R S,P A D E,N A B F,P M O R,N F G J,N E F M,N F M O,P G J L,N E F J,N E F G,P L Q R,P O Q R,P F G M],[k A A A,k A A B,k A A J,k A A K,k A A O,k D M G,k E L G,k E I S,k B R T,k E K F,k E T J,k E T K,k I K J,k A D K,k G M K,k B L J,k M Q I,k F R J,k M G B,k M G F,k F A F,k E E L,k E J D,k K E I,k E D E,k I O B,k I O M,k J I D,k I Q O,k F M Q]), ([N M R S,N I L O,N E F G,P O Q R,P B F G,P M O Q],[k A A A,k A A B,k A A J,k A A K,k Q L F,k E T J,k B L K,k F G J,k O B G,k B L J,k F E F,k G L M,k I L Q,k E J D]),
  ([N I L O,N F M O,P G J L,N A B F,N F G J,N D E I,P B G M,P F J K],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k D M G,k R A G,k R I T,k B R T,k E T K,k L B D,k G B A,k E I T,k F F E,k F I M,k F I Q,k M Q B,k R K F,k E L G,k G S T,k R K I,k E J I,k G M K,k R K G,k M G B,k M G F,k R K E,k F A M,k E J D,k O A B,k G M A]), ([N F M O,P G J L,P F J K,N D E I,N A B F,N F G J,P B G M],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k D M G,k R I T,k R K J,k B R T,k E T K,k B G I,k D B F,k L B D,k A E J,k E I T,k F F E,k F I M,k F I Q,k K E F,k B G G,k B G Q,k A E T,k M Q B,k A K I,k A Q S,k G B S,k G B I,k G B L,k A K Q,k E S L,k K E A,k A R G,k G J D,k L J L,k L J A,k M G B,k M G F,k E T Q,k F I L,k F A M,k E J D,k B L M,k O A B,k J I A,k G M A,k F M S,k R K E,k I Q J]),
  ([N G M R,P B F M,P L Q R,P F M O,P B F G,N E F G,P G J L,P J L O],[k A A A,k A A B,k A A J,k A A K,k Q L F,k M G A,k E T K,k B L K,k F I L,k M G F,k B L J,k G Q I,k E J D,k M Q B,k G L K]), ([P B F M,P B G M,N D E I,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R J L,k R K D,k B R T,k E T K,k B L K,k A E J,k F I M,k F I O,k F I Q,k D M F,k B L J,k I I I,k G L F,k D D R,k E I R,k R K K,k G Q F,k D G F,k F D R,k F A F,k K B T,k R K L,k G G G,k G M K,k F G J,k F I G,k G L M,k D G J,k E E D,k G M D,k M D Q]),
  ([N M R S,N Q S T,N E F M,N D G K,P F G M,P O Q R,N E F G,P F J K,N B F G],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k B R T,k E F Q,k E T J,k E T O,k A A D,k D J M,k F G J,k F I G,k D J K,k I D L,k Q J L,k D G J,k E L M,k D T F,k I T D,k G D K,k O B I,k B E M,k D L F,k L R A,k D K L,k B F Q,k M S O,k M L B,k F A J,k D T J,k I L B,k M K I,k F I K,k Q B T]), ([P J K O,P G M R,P M R S,P F M O,P E J K,N D G M,P B G M,P M O R,N J K Q,N E F R],[k A A A,k A A M,k A A O,k Q L F,k D D B,k K R M,k E F S,k F G O,k G T D,k E F K,k J R O,k K E R,k F B I,k K S R,k M B S,k G D M]),
  ([P G M R,P F K O,P I Q R,P D I Q,N B F M,P E J K,P D I L,P B G M,P O Q R,P M R S,P F M O,P M O R,N J K Q,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k A G L,k A G Q,k F M E,k G J D,k B R T,k E T J,k E T K,k B A L,k I D D,k J D D,k G B J,k A A D,k I S S,k L Q Q,k B A K,k M Q I,k D O A,k A R J,k G D K,k J B E,k F A F,k R I T,k R K Q,k F I M,k E T Q,k K S A,k K S B,k D Q E,k J Q S,k J Q T,k F E F,k D L K,k M B R,k O A D,k J B Q,k F Q Q,k K B F,k K T J]), ([P F M O,P F G K,P D I L,P M O R,N D E J,P G J L,P L Q R,P I Q R,P D I Q,N B F M,P B G M,P O Q R,P M R S,N J K Q,P B D G,P F K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k B J E,k E D B,k B I D,k B R T,k E T J,k E T K,k B L K,k I K J,k B K A,k B A L,k J B T,k R K R,k I F L,k B L J,k M Q I,k B J T,k B A K,k B Q R,k M G B,k J B J,k F A F,k G D K,k J B E,k D S T,k F A M,k K A Q,k M G A,k K S A,k K E S,k O A B,k F I L,k D Q E,k J B B,k E A T,k K S O,k F Q Q,k M B T,k F E I,k M T E,k J R L,k I B L])
]
private def rs39 : List (List Lit × List Cid) := [
  ([N F M O,P D I Q,P I Q R,P F G M,N B F M,P L Q R,P G J L,N K M R,N D E J,N L O Q,N D F M],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k D S M,k B R T,k E B T,k J B A,k A A D,k A E I,k F A F,k J B T,k K E F,k K E G,k J R G,k K E I,k F E F,k E T Q,k D L K,k D M D,k D S T,k M S K,k O A D,k J B Q,k M G B,k K B F,k M B L,k K T J,k F J F]), ([N F G J,P M O R,N E F G,P I Q R,N B F M,P B G M,P O Q R,P M R S,P L Q R,P B D G,P G J L,P F K M,P K Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A G L,k A G Q,k A F I,k E F Q,k E T J,k E T K,k I K J,k A A D,k I T B,k A F E,k I T D,k M Q I,k E B T,k D L F,k D L J,k K A J,k R K T,k B K A,k B I D,k B J T,k G D K,k K R O,k R K R,k R K S,k M G F,k D T J]),
  ([P E G K,N E F S,N D G K,P I Q R,P K R S,N B F M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K S O,k E F Q,k B L K,k J B A,k A A D,k K A Q,k B L J,k K D J,k D L J,k J B R,k I T A]), ([P M O R,P G J L,P B G M,N D E I,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R I T,k R K M,k B R T,k E T J,k E T K,k B G I,k B L K,k I I F,k A K D,k A A D,k D K T,k F F E,k F G Q,k F I M,k F I Q,k A G L,k A G Q,k J B A,k J D D,k B G G,k B L J,k A L S,k D K R,k D L A,k J B J,k R K O,k I I K,k R L A,k M Q I,k B B I,k I D M,k I E I,k F A F,k I F L,k F A M,k I E G,k L B A,k M R Q,k M S Q,k O A B,k F I L,k B J I,k I E B,k F T B,k G T D,k B K B,k G D M,k R L B,k E A T,k J B B,k K E Q,k K E S,k E G F,k D S T,k E D E,k Q T E,k A E Q,k I O F,k J B Q,k I Q S,k K B F,k J A K,k D L J]),
  ([P G J L,P B G M,N D E I,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k R A G,k R I T,k R K M,k R L D,k B R T,k E F Q,k E T K,k B L K,k A E J,k A K D,k A A D,k D R B,k F F E,k F I M,k A G L,k A G Q,k F I A,k B L J,k A L S,k M Q B,k J B G,k D L A,k I D J,k I I G,k G I E,k I T B,k I T D,k F I B,k E B T,k D L J,k K F J,k K A F,k K A Q,k F R T,k F S A,k B F E,k M G K,k M G L,k F A M,k D T J,k O A B,k L O E]), ([P B G M,P F J K,N D E I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R J L,k R K M,k R L E,k E T J,k E T K,k A A D,k F F E,k F I M,k F I Q,k J B A,k J D D,k E I R,k K D J,k D O A,k I D J,k I D L,k E A O,k M Q B,k F G J,k M Q I,k J B B,k F L R,k F M E,k K E Q,k K O K,k E G F,k A L F,k J A F,k A L E,k D L J]),
  ([P O Q R,N E G M,N D I L,P M O Q,P F G M,N K M R],[k A A A,k A A B,k Q S Q,k I G E,k E T J,k K E Q,k M Q I,k E G F]), ([N G J L,P M O R,N B G M,P I Q R,P F J M,P B D I,N E F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k E I R,k E F Q,k E T K,k B L K,k J E G,k J D E,k B B L,k I D L,k I D M,k J D O,k I E M,k J A F,k K D J,k A G O,k F G J,k F A S,k E A O,k I F A,k J B B,k B S S,k R L G,k B T D,k F I Q,k I F I,k M R J,k K I J,k E G I]),
  ([P F G J,P Q R S,P G J L,P J Q R],[k A A A,k A A B,k A A J,k A A K,k I F I,k B R T,k E T K,k I D M,k B M G,k M R J,k F A K]), ([P Q R S,P G J L,N D I Q,N E F G,N B G M,P I Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q S Q,k E F Q,k E T K,k E I Q,k B L K,k A A D,k A O O,k B L F,k B L J,k D L J,k M O D,k D D Q,k G J J,k B T D,k R L J,k I T D,k G M S,k J E E,k K F M,k E J D,k I L S,k D A S,k D A T]),
  ([P F G S,N F G M,P I Q R,N K M R,N E K L,N D E I,P D E J,N B F J,P G S T,P B F G],[k A A B,k A A M,k F K J,k E A A,k I O B,k R L F,k D Q A,k D Q E,k K Q T,k J D I]), ([P B F G,P G J L,P I Q R,N D E I,P F J K,P B D I,P O Q R,N K M O],[k A A A,k A A B,k A A I,k A A K,k Q L F,k Q S Q,k R A G,k R L E,k B R T,k E T I,k E T J,k E T K,k B G I,k D B F,k J E F,k Q M K,k B R S,k B G G,k E J I,k K B T,k K D A,k K D B,k K D D,k B D D,k B T F,k D A G,k E G E,k F D R,k E B T,k E J D,k J A L,k F T Q,k I M I,k R K I,k I L Q,k D K R,k I A B,k D A M,k F E F,k B T R,k F E M,k M M A,k F D Q,k R L L,k L L J,k L L Q,k Q T E,k J A D,k I O B,k I R F]),
  ([P M O R,N D I Q,P I Q R,N D E I,P F J K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k R A G,k R L F,k E F Q,k E T K,k B G I,k B L K,k I I F,k A A D,k J D E,k B L J,k D L J,k K D J,k A J B,k J D O,k R L I,k I T A,k R L K,k J E A,k F I M,k F I Q,k R L M,k A G M,k I T D,k O E G,k B B I,k I D L,k I E M,k I F L,k F A S,k E A T,k J A K,k J B B,k R L G]), ([N D I Q,P I Q R,N D E I,P F J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R L F,k R L O,k E F Q,k E T K,k B L K,k A A D,k J D E,k D G J,k F D S,k D L J,k K D J,k F I G,k K B T,k J D O,k J D R,k Q M K,k I T D,k I D J,k I F A,k M Q B,k B S S,k E G I,k F I M,k B T D,k K I J,k I F I]),
  ([N D I L,N J M R,P I Q R,P D I Q,N B G M],[k A A A,k A A B,k A A M,k A A O,k Q L F,k A O T,k E F Q,k A A D,k D L F,k G J L,k J D O,k F I M,k M M M]), ([N G M O,N L O Q,P I Q R,P D I Q,N B G M,P F G J,P B I L,P B D K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k J F L,k J F J,k B R T,k G L F,k I D J,k A A D,k F E F,k K B J,k F A F,k A G M,k A Q F,k I D R,k D L Q,k E T Q,k A F J,k O A D,k J R S,k I E B,k D L K,k K B F,k J B Q])
]
private def rs40 : List (List Lit × List Cid) := [
  ([P L Q R,P F G J,P F G M,P I Q R,P D I Q,N B G M,N D G L,P F G K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k E T J,k E T K,k B L K,k I D J,k I D L,k I D M,k A A D,k I F L,k B L J,k M Q B,k F G J,k K B I,k M R J,k A O F,k A J B,k I F A,k F I Q,k D L M,k R L R,k M Q I,k A F M,k J A K,k A F J,k A B A,k K A T,k L Q Q,k G D K,k K R J,k D O I,k R L S,k I G E,k I G I,k R B S,k F G O,k I D R]), ([P F G J,P F G M,N B G M,P I Q R,P D I Q,N D G L,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k Q M K,k B B I,k E A J,k I B D,k I D K,k J D E,k D T E,k R L T,k K D J,k B L F,k D A S,k F I M,k D A T,k B A G,k K F M,k K I J,k K T E,k I F I,k G D M,k B T D,k M B O,k B T E,k F G G,k J J E,k I G L]),
  ([N L Q R,P D I L,N B G M,P F G M,N L M Q,P I Q R,P G Q R,P B D G,N E F L],[k A A M,k A A O,k Q L F,k Q S Q,k Q M K,k D A S,k A A D,k F I M,k A F A,k D A T,k G J F,k B A G,k J S J,k K T E,k G D M,k M B O,k F I E,k I G L,k A O J,k J T K,k D L R,k A F J]), ([P Q R S,P F G M,P D I Q,N B G M,P I Q R,P E J K,P L Q R,N E F G,P F Q R,P B D G],[k A A A,k A A B,k A A K,k A A M,k A A O,k R A M,k B K K,k B R T,k E T K,k A A D,k B K J,k F A M,k I B A,k M R J,k G D K,k D L M,k K T F,k K R L,k G D M,k K B I,k M S I,k A F M,k M B L,k A F J,k K A T]),
  ([N K O R,N O R T,P B I K,P M O R,P F G M,N B G M],[k Q L F,k F D J,k F G O,k J F K,k I G I]), ([N F S T,P F M O,N L O Q,P D I L,N E F R,P E J K,P B I K,P M O R,P F G M,N B G M,N D G M,N K M R,P K Q T,P G M R,P F J K],[k A A A,k A A K,k M B T,k D E K,k M B Q,k R M E,k B I F,k D F A,k K R M,k M B K,k E T Q,k R B S,k M B R,k B Q L,k F E F,k J R R]),
  ([N G M O,N E F S,P D I Q,P E J K,P I Q R,N B G M,N L O Q,N E G M,N D G M,P B I L],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k K E R,k J F L,k B R T,k A A D,k E T Q,k F E F,k F A F,k O A D,k J R S,k K T J,k D L K,k K B F,k J D S]), ([N D G M,P O Q R,P F G M,P D I Q,P I Q R,N B G M,P M R S,P D I L,P F J K,N A B I,P L Q R,P G J L,N D E J],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A M D,k K A T,k A G O,k B R T,k E B T,k E T J,k E T K,k E T L,k I I K,k L O I,k L Q Q,k B R S,k B A L,k D E D,k M Q I,k G D E,k G D K,k D O F,k B A K,k R K T,k K F J,k K R J,k K R O,k K S A,k J B E,k M Q B,k D O I,k F A D,k D Q E,k R M F,k F Q Q,k K S R,k R M G,k I G E,k I G I,k R B S,k F G O,k K R M]),
  ([P D G M,N B G M,P B D G],[k A F J,k A F K]), ([P I Q R,P F G M,P F J K,P J K O,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k R A G,k R L F,k R L Q,k E F Q,k E T K,k L A O,k M D E,k B L K,k A K D,k A A D,k E I Q,k A G O,k J D E,k Q M K,k G B L,k B L J,k A L S,k K A G,k B L F,k D L A,k B G E,k J B J,k J B K,k R M J,k G D G,k R M A,k R E B,k D T F,k I T B,k I T D,k D D T,k E B T,k A B A,k D L F,k D G E,k R M B,k M Q G,k R M D,k R M I,k D K T,k R K O,k D K R]),
  ([N M R S,P Q R S,P F G M,N B G M],[k A A J,k A A K,k A A M,k A A O,k Q L F,k D J B,k Q M K,k F G J,k E A I,k M G M,k Q J L,k B E G,k G D K,k L Q S]), ([P E F R,P M R S,N E F M],[k A A M,k A A O,k A S K,k G D K,k K S K,k B J T]),
  ([P D E J,P Q R S,P J K O,P M R S,N B G M,N B F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k Q L F,k Q S Q,k E T L,k B L O,k B L K,k I T B,k J D G,k I D J,k I D Q,k I F A,k L A T,k K Q K,k F E O,k M Q K,k M R E,k I E O,k I F F,k B A T,k E Q I,k E Q Q,k I J K]), ([P L R S,N G O Q,N L Q R,N K O S,P E J K,N E G J,P F G J,P F G M,P G M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q S Q,k B E A,k E T S,k B R T,k E T L,k G L F,k I D J,k G F E,k A A D,k B D S,k M D E,k D M F,k M Q K,k A K M,k B R A,k F K O,k I G K,k D L B,k B Q T,k M T J,k J B K,k F A Q,k I E K,k A M T,k E A O,k D L K,k G E I,k J B Q,k K J I,k K J J,k F E L,k E I A,k M T K]),
  ([P O Q R,P D I Q,P Q R S,P F G J,P F G M,P B D G,P G I L,N K O S,P E J K,N B G M,P F G O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R J A,k Q M K,k R M L,k I G R,k A T K,k E T S,k B R T,k E F Q,k E T K,k B B K,k I D J,k J E D,k J D E,k A A D,k E A E,k D M F,k I S S,k B R S,k M R L,k B B J,k F B R,k K D J,k R M K,k R M Q,k F E O,k D A Q,k R B E,k K J I,k A O L,k A O S,k D L E,k D Q K,k I B R,k I T A,k I O A,k E I A,k I S B,k L E M,k F T I]), ([P G M O,P I L R,P M O Q,P F G M,P M R S,P A B F,N D G M,N L O Q,P F G J,P O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k I G F,k I G I,k D S K,k B L K,k A A D,k F I K,k Q Q Q,k I E L,k D L F,k F A T,k K A R,k K B K,k I Q D,k L O S,k J J R,k F L K])
]
private def rs41 : List (List Lit × List Cid) := [
  ([N G M O,P D K O,N B G M,N D G M],[k A A A,k A A B,k A A M,k A A O,k J F J,k E T J,k A A D,k J R T,k D L M]), ([N O Q R,P F G J,P F G M,P M R S,N D G M,N K O Q,P O R S,N B G M],[k A A A,k A A B,k A A G,k A A I,k Q L F,k E I J,k Q M K,k E T K,k E T L,k F G R,k R M T,k D M F,k D D T,k I G F,k R M S,k M R E,k F E O]),
  ([P F G J,N K O Q,P F G M,N I Q R,P B D G,P G I L,P F G O,N B G M,P J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k A G O,k Q M K,k R M J,k E F Q,k E T K,k I B E,k I D R,k I D S,k L A T,k I D L,k I D M,k J D E,k A A D,k F F E,k D S O,k F G O,k F G J,k K D J,k M R J,k R M O,k R O A,k E B T,k I G R,k I J K,k J B T,k R M R,k E A E,k F D R,k D L J,k D Q T,k K B D,k R M Q,k I T A,k J B O,k I O A,k F B Q,k F E O,k E G I,k K O B,k K J I,k L O D,k I S B,k F J D,k F T I,k K I F]), ([P I L R,P O Q R,N D G M,P D I L,P A B F,P D I K,P F G M,P B D G,P G I L,P G M O,P M R S,N G O Q,N I Q R],[k A A J,k A A K,k Q L F,k D A Q,k D A R,k M E I,k F F E,k J T K,k R B E,k I G L,k F D A]),
  ([P I L Q,P O Q R,P I L M,P D I L,P G M O,P L R S,P F G M,P Q R S,N D G M,N G O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q S Q,k J T K,k B R T,k E T L,k M E I,k K J I,k I G L,k B R S,k M Q R,k F D A,k F G G,k A O Q,k A T R,k G M I,k L O G,k D M F,k G D E,k K F I,k K I F,k M Q K,k F L E,k R B F,k J F O,k J Q J]), ([N K M O,P E G M,P Q R T,P O Q R,P F G M,P G M O,P E J K,P L R S],[k A A A,k A A B,k A A M,k A A O,k E T L,k M Q K,k K S Q,k L O F,k G D M,k G D E,k M B J,k M D B,k M R S,k K I G,k F A A]),
  ([N K M O,N G O Q,P G M O,P J K O,P E J K,P F G M,P D I L,P O Q R,P L R S,N I L Q,N M O R],[k A A A,k A A B,k A A K,k A A M,k A A O,k L A M,k F B S,k A T K,k B R T,k E T K,k E T L,k A E J,k G B I,k G E Q,k B R S,k M Q B,k M Q K,k A E I,k A R J,k A O Q,k F A K,k F E L,k B R A,k I G K,k R L F,k R O F,k B Q T,k J E D,k J Q J,k G E I,k K J J,k K J K,k F A A,k D M D,k M R S,k M T K,k M B J,k K T G,k F J F]), ([P O Q R,P G M O,P G I L,P B D G,N E F M,P G J L,P M R S,P F G M,N E F K,P E J K,N B F G,P J K O,P D I L,N D G M,P D I K,N I Q R,P F G O],[k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k I G E,k D B B,k D M F,k F F E,k F D R,k F F D,k I G R,k I G I,k M E I,k R O D,k F E O,k R O E,k R O G,k I B T,k K F J,k R D A,k F I B,k G D F,k L T O]),
  ([P G M O,P D I L,P M R S,P F G M,N D G M,N K O Q,P G I L,P B D G,N E F M,P G J L,N E F K,P E J K,N B F G,P J K O,P D I K,N I Q R,P F G O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k Q L F,k A R B,k R M M,k R O I,k D S K,k E T L,k D M F,k B A L,k A A D,k D R B,k K R M,k F G R,k F G O,k I G F,k I G I,k F G M,k M R E,k F E O,k K A R,k K B K,k L O S,k F L K,k F S E,k J J R,k K K O,k I Q D,k F A T]), ([N K O Q,P F G M,N B G M,P B D G,N E F K,P J K O,N I Q R,N E F G],[k A A A,k A A B,k A A G,k A A M,k A A O,k Q L F,k Q M K,k R M J,k B R T,k E F Q,k E I L,k J D E,k A A D,k F F E,k B R S,k R M L,k R M O,k E B T,k K D R,k K E G,k R O B,k D T F,k I T D,k A B A,k D L E,k D L F,k D O F,k R O J,k E A E,k J F K,k I J K,k F D F]),
  ([P F G M,P J K O,P F J K,N D E I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k B G M,k R A G,k R L F,k R M K,k E F Q,k E T L,k A K D,k A A D,k B G K,k J D E,k Q M K,k F F E,k A L S,k G B J,k R M L,k D L A,k R M M,k R M O,k R M J,k R O K,k E B T,k I D Q,k I I O,k R E B,k K E G,k K R M,k I T D,k F G R,k G D I,k F G O,k D L F,k I B S,k L O S,k L Q G,k K A R,k E A F,k F E O,k L O Q,k M Q K]), ([P Q R S,P G Q S,N I L O,N I K M,P G J L,P G M R,P M O R,P B F G,P J K O,P F J K,P M O Q,N F G M],[k A A B,k A A J,k A A K,k L A I,k D B I,k I M G,k B T J,k F D F,k Q T R,k F S T,k F K E,k G M S,k G O A,k A B M,k B R D,k M G O,k D O K,k F D A,k F D J,k G T T,k O B E]),
  ([P M R S,P J K O,P F J K,N D E I],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k Q L F,k Q S Q,k R A G,k R L F,k R O L,k B R T,k E T I,k E T L,k B G I,k I I K,k J E F,k E J I,k E J K,k K B T,k K D A,k K T S,k O E G,k B R S,k K D D,k B G G,k D D S,k B T G,k D A G,k F D R,k F D S,k D S S,k E B T,k E I R,k B D D,k D A J,k B T R,k B T I,k A E Q,k E J D,k F E O,k F D Q,k J D S,k M K A,k R O M,k F F E,k F I Q,k R L O,k I I O,k K B F,k F D G,k L L J,k M M A,k R L L]), ([P J K O,P F J K,N D E I],[k A A A,k A A B,k A A I,k A A J,k A A K,k Q L F,k Q S Q,k R A G,k R O L,k R O O,k B R T,k K B T,k O E G,k F G J,k B R S,k D A G,k F D R,k M G M,k B T I,k O B G,k R K I,k F D G,k F I Q,k L D T,k G M S]),
  ([N A B F,N F G Q,P G K L,N E F G,N O Q R,N D J L,N D E I,P L O Q,P D E J,N B F J],[k A A A,k A A B,k Q L F,k D M O,k I O B,k E T J,k L E A,k D O T,k E I E,k K F Q,k I L R,k D B D,k F F D]), ([N F G Q,N O Q R,P B F G,P F J K,N D E I],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R A G,k R L F,k E T J,k E T K,k B G I,k D B F,k L D S,k A A D,k F I Q,k K F M,k J E F,k Q M K,k B G G,k D D R,k E J J,k K B T,k K D A,k B D D,k D A G,k E G E,k F E A,k D S S,k E B T,k E J D,k F E D,k F T S,k A E Q,k I L S,k K F T,k L E D,k J D T,k D A T,k F E L,k R O R,k F E O,k M M B,k I R F,k F K J,k J A B,k J A D,k K S J,k E D M,k D L I,k I L R,k K A E,k F F D])
]
private def rs42 : List (List Lit × List Cid) := [
  ([N O Q R,P B F G,P F J K,N D E I],[k A A A,k A A B,k A A I,k A A J,k A A K,k Q L F,k Q S Q,k R A G,k R L F,k R O Q,k R O S,k E B D,k E T J,k E T L,k B G I,k D B F,k G L F,k F I Q,k Q M K,k D B M,k B G G,k E I R,k G M S,k E J K,k K B R,k K B T,k B D D,k M G Q,k B R D,k F A T,k D A G,k E J D,k D A J,k F E A,k M G S,k F E O,k I K T,k F E I,k M K A,k O B E,k G O A]), ([P B F G,P F J K,N D E I],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k Q L F,k Q S Q,k R A G,k R L F,k R O Q,k R O T,k E T I,k E T J,k B G I,k B L K,k J E F,k Q M K,k D B Q,k E T Q,k R B S,k B G G,k B L J,k E J I,k K B T,k K D A,k K D D,k M Q D,k B D D,k B O F,k I M G,k D A G,k D S S,k E B T,k E J D,k F F E,k R K I,k A E Q,k I L Q,k R L O,k I I K,k J D S,k F E F,k K B F,k M L T,k O A D,k R L L,k L L J]),
  ([N Q R S,P O Q R,P F J K,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q T G,k R L F,k R Q A,k E F Q,k B L K,k D B F,k A K D,k A A D,k D K T,k F F E,k F I M,k J D E,k A G M,k O E G,k B L J,k B M A,k A L S,k D K R,k R L Q,k D L A,k J B J,k J B K,k R M J,k R K O,k R M A,k D T F,k I T B,k I T D,k A B A,k D L F,k R M I]), ([P O Q R,P F J K,N D E I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k Q S Q,k R A G,k R L F,k R O Q,k R Q A,k R Q B,k B R T,k E T J,k E I M,k J D E,k E T Q,k R B S,k I M M,k I K A,k M R K,k I J K,k R J A,k F A F,k I I M,k K E F,k D T F,k I T B,k K E I,k O B O,k D A K,k E D E,k F E L,k I L E]),
  ([P L Q R,P D I O,N O Q R,P F J K,N D G M,P E J K,P F G M,N L M R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k A M D,k D G L,k E T K,k B L K,k F I Q,k A M E,k B L J,k I G L,k I L S,k M R J,k J T L,k E E D,k K T F,k F F A,k G D M,k O A F,k M B I]), ([P M Q R,N F S T,N E F M,P J L Q,P L O Q,P G J L,N D E J,P Q R T,P F G M,P Q R S],[k M D A,k I G M,k K G R,k M E F,k E D D]),
  ([P K M S,N I L O,P K O R,P F G M,N B G M,P J L Q,P L O Q,P G J L,N D E J,P Q R T,P Q R S,P F J K],[k A A A,k A A B,k A A K,k A A M,k A A O,k E B T,k E T J,k L Q A,k J D E,k K T F,k G D I,k G D M,k K K K,k R Q F,k E A G,k M Q E,k M B K,k F E I,k M S D]), ([N L O R,N F S T,N D E J,P F G M,P G J L,N E F M,P K O R,N K M S,P M O R,N I L O],[k A A A,k A A B,k Q L F,k D A O,k F E I,k B R T,k F E O,k M B T,k M S S,k F A G,k M B M,k K E I,k M J E,k E D F]),
  ([P L O R,N M Q R,P M R S,N D G M,P D I O,P E J K,N K M S,P F G M],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k E T J,k M Q E,k M R I,k K K K,k F F D,k G D I,k K A S,k L O S]), ([N M Q R,N K M S,P G J L,N E F K,P K O R,P F G M,N D E J,N I L O,P M R S,N D G M,P D I O,N B G M],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k D F D,k E F L,k A G O,k B R T,k E B T,k E T L,k J D E,k D E J,k D E Q,k B A L,k R Q J,k F A A,k B A K,k D A O,k F A G,k F E G,k F E I,k R Q I,k J B E,k F E O,k M S S,k G D M,k K T I,k K T L,k M T T,k D Q E,k I G O,k M Q R,k F S I,k K K K,k A S M,k F Q M,k L Q E,k M A D,k K E B,k M J E,k D R S]),
  ([N I L O,P Q R T,N D G M,P G J L,P D I O,P F G M,P K O R,N D E J,N B G M,N O Q R,P F J K],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k F E D,k B R T,k E B T,k E T J,k B G I,k D B F,k J D E,k D K T,k B G G,k R M L,k A R T,k I L A,k R Q E,k F A K,k R Q G,k R Q K,k I G L,k J J I,k J T L,k M E F,k D B D,k E A L,k F F D,k M R I]), ([P I L O,P D I L,P M O R,P F G M,N D G M,N E F R],[k Q L F,k Q S Q,k J R R,k K R I,k I G I,k F I L]),
  ([N F G J,P F J K,N D G M,N O Q R,P K O R,N B G M,N B F G,N E F G],[k A A A,k A A B,k A A K,k A A M,k A A O,k Q L F,k A G M,k D T F,k O E G,k E F Q,k E T J,k D B F,k I T B,k J D E,k A A D,k F I Q,k I T D,k E B T,k R M L,k A B A,k D L F,k D L I,k B A L,k I D D,k I L A,k R M M,k B A K,k D E J,k R Q E,k J B E,k R Q M,k D O G,k R Q L,k D K F,k F E L,k D K D,k J J F,k F E I,k I G L,k K R T,k F G G,k R Q J,k D Q E,k K K K,k L Q A,k F Q L]), ([P L O R,N B G M,N D G M,N O Q R,P F G M,N K M S,N K M Q,P F G K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k D G R,k A G O,k E F Q,k E T J,k E T K,k B L K,k J D E,k A A D,k F I Q,k I F K,k M Q E,k M R I,k B L J,k K D J,k M R J,k I G L,k F F D,k A J B,k D B D,k J T L,k D L I,k I T A,k J A K,k J B R,k E G I,k E A T,k K I T,k J B B]),
  ([N G M Q,N B G M,P E L O,P J L O,N O Q R,P M O R,P F G M,N D G M,P O R S,N B F M,N G K O],[k A A A,k A A J,k A A K,k A A M,k A A O,k Q S Q,k D O E,k Q M K,k E T A,k B L K,k G A K,k J B A,k A A D,k B A F,k D T K,k M E E,k B L J,k K D J,k Q O S,k B B J,k E T R,k A O I,k D L F,k R Q O,k J R L,k F E D,k I E F,k K J F,k E A O,k J B B]), ([P F J K,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k R A G,k R L F,k R O Q,k R Q A,k R Q D,k B R T,k E F Q,k B L K,k D B F,k A K D,k A A D,k E T R,k A G M,k O E G,k F I Q,k B L J,k B M A,k A L S,k R M L,k A J B,k A J I,k D L A,k I I K,k J B J,k R M J,k D E J,k R Q O,k B B I,k I D K,k I D M,k R Q Q,k E A D,k F A G,k F I L,k I F R,k M Q S,k B O D,k J R M,k I E S,k J A J,k D L K,k E D M,k J B Q,k R Q R,k B O I,k I G L,k I G O,k I F T,k F B B,k E I A,k J B L,k I E A,k D L F,k M T T,k J R L,k F E I])
]
private def rs43 : List (List Lit × List Cid) := [
  ([N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R Q S,k B R T,k E T J,k E T L,k B L K,k D B F,k A K D,k A A D,k B B J,k E E J,k E K F,k B R S,k A L S,k B B K,k A K F,k G B B,k I T I,k E E G,k D L A,k A Q M,k G F E,k G F F,k B B M,k A I S,k F L M,k G Q T,k G R A,k G R B,k G R D,k G I D,k I M T,k F G J,k A D L,k D O T,k D Q A,k G S D,k A D Q,k L G B,k F D Q,k G R J,k K Q F,k K Q G,k K Q I,k D S I,k F E O,k F F D,k F F E,k M Q K,k M Q R,k M R I,k G R R,k G S A,k E Q A,k E S D,k L A K,k L A L,k E S E,k Q R B,k G T G,k E O O,k M R K,k F E D,k G R K,k L B O,k J Q E,k E L D]), ([P J L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R Q T,k E M L,k E R T,k E T L,k B L K,k A E J,k G E T,k G F A,k G F B,k I S S,k J Q I,k I T J,k G A S,k B L J,k F D R,k B T L,k F E O,k A E T,k G L F,k A Q D,k A I R,k F D Q,k G I D,k J O T,k A Q B,k G S L,k J Q F,k G G D,k J Q G,k G R K,k G R M,k J I F,k E J D,k A O G,k G I M,k F E D,k G A K,k G I O,k F M Q,k I A I,k L A J,k I Q M,k F F E,k E K I,k L E R,k I O J,k D R F]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k Q L F,k Q S Q,k R Q T,k R R A,k B R T,k E F Q,k E M L,k E R T,k E T I,k E T J,k E T K,k B L K,k D B F,k A E J,k G E T,k I S S,k J A O,k J Q I,k F A F,k F A G,k F A J,k A K R,k I T E,k I T J,k G A S,k B L J,k B T G,k A E T,k G L F,k I A D,k J L M,k I A E,k O A A,k G F F,k G J M,k J D S,k A I R,k G I D,k J O T,k F I Q,k F F D,k F D A,k G S J,k G G D,k I A F,k F M T,k G T G,k J Q G,k E J D,k E Q D,k G I M,k I Q M,k G A K,k L E Q,k L B K,k D R E,k E K G,k I O J])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15)))) (.node (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18))) (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21)))))) (.node (.node (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.node (.leaf rs25) (.leaf rs26)))) (.node (.node (.leaf rs27) (.node (.leaf rs28) (.leaf rs29))) (.node (.leaf rs30) (.node (.leaf rs31) (.leaf rs32))))) (.node (.node (.node (.leaf rs33) (.leaf rs34)) (.node (.leaf rs35) (.node (.leaf rs36) (.leaf rs37)))) (.node (.node (.leaf rs38) (.node (.leaf rs39) (.leaf rs40))) (.node (.leaf rs41) (.node (.leaf rs42) (.leaf rs43))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 9 10 11 <;> first | rfl | exact absurd hv p6⟩
  have he7 : EvalCl fn [N G J K] := ⟨N G J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 7 8 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [N D E F] := ⟨N D E F, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 3 4 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4.main
