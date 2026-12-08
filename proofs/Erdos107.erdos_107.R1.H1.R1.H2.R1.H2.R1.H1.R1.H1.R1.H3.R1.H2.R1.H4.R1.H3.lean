import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H4.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (2820 original clauses, 622
learned clauses, 18654 unit-propagation hints, max 96 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [N K O R], [N M O R,N E F G], [N M O R], [P B D F]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m3T A B D E, .m1T A B D F, .m3T A B D F, .m1T A B D G, .m2F A B D G, .m3F A B D G,
  .m3T A B D G, .m1F A B D I, .m3F A B D I, .m3F A B D L, .m1F A B E F, .m1T A B E F, .m1T A B E G, .m2F A B E G,
  .m3T A B E G, .m2F A B E I, .m3F A B E I, .m2F A B F G, .m2F A B F L, .m1F A D E F, .m2T A D E F, .m3F A D E F,
  .m3T A D E F, .m3F A D E G, .m1F A D E I, .m3F A D E I, .m3F A D E L, .m1F A D F G, .m1F A D F I, .m2F A D F I
]
private def sp1 : List (OrigSpec) := [
  .m3F A D F I, .m3F A D F L, .m1F A D G I, .m3F A D G J, .m3F A D G L, .m1F A D I L, .m3F A D I L, .m1T A E F G,
  .m1T A E F I, .m3F A E I L, .m3T A F G J, .m3T A F G O, .m2F A F I L, .m2F A I J K, .m3F A I J K, .m1T A I J Q,
  .m3T A J K O, .m3T A J K Q, .m2T B D E F, .m1T B D E G, .m2T B D E G, .m3T B D E G, .m1T B D E I, .m3T B D E I,
  .m1T B D E K, .m1T B D E L, .m3T B D E L, .m1T B D F G, .m3T B D F G, .m1T B D F I, .m3T B D F I, .m3T B D F J
]
private def sp2 : List (OrigSpec) := [
  .m1T B D F L, .m3T B D F L, .m1F B D G I, .m2F B D G I, .m3F B D G I, .m3T B D G I, .m2T B D G J, .m1F B D G L,
  .m3F B D G L, .m1T B D I J, .m1F B D I K, .m1F B D I L, .m1T B D I L, .m3F B D I L, .m3F B D I M, .m3F B D I Q,
  .m1F B D J L, .m3F B D J Q, .m3F B D K L, .m3F B D L M, .m1T B E F G, .m2T B E F G, .m3T B E F G, .m3F B E F I,
  .m2F B E G I, .m3F B E G I, .m3F B E G K, .m3F B E G L, .m1T B E I J, .m3F B E I L, .m3T B E I L, .m1F B E J L
]
private def sp3 : List (OrigSpec) := [
  .m1F B F G I, .m3F B F G I, .m3T B F G I, .m3T B F G J, .m3T B F G K, .m3T B F G O, .m1T B F I J, .m3T B F I J,
  .m3T B G J M, .m3T B G M O, .m2F B I J K, .m3F B I J K, .m1T B I K O, .m3T B J K O, .m1F D E F G, .m2F D E F G,
  .m2T D E F G, .m3F D E F G, .m1F D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m3F D E F J, .m1F D E F K,
  .m1F D E F L, .m2F D E F L, .m3F D E F L, .m1F D E G I, .m2F D E G I, .m1F D E G J, .m2T D E G J, .m1F D E G K
]
private def sp4 : List (OrigSpec) := [
  .m2F D E G K, .m1F D E G L, .m2F D E G L, .m1F D E I K, .m1F D E I L, .m2F D E I L, .m3F D E I L, .m2F D E I M,
  .m2F D E J M, .m2F D E K M, .m3F D E K M, .m2F D E L M, .m3F D E L M, .m2F D E L Q, .m3F D E L Q, .m1F D F G I,
  .m2F D F G I, .m2T D F G I, .m3F D F G I, .m3T D F G I, .m1F D F G J, .m3F D F G J, .m1F D F G K, .m2F D F G K,
  .m3F D F G K, .m3T D F G K, .m2F D F G L, .m2F D F G M, .m3F D F G M, .m1F D F I K, .m2F D F I K, .m3F D F I K
]
private def sp5 : List (OrigSpec) := [
  .m1F D F I L, .m2F D F I L, .m3F D F I L, .m1F D F I O, .m1F D F J K, .m2F D F J K, .m3T D F J K, .m3T D F J L,
  .m2F D F K M, .m3F D F K M, .m1F D F K Q, .m1F D F L M, .m2F D F L M, .m3F D F L M, .m2F D F L Q, .m3F D F L Q,
  .m2F D F L S, .m3F D F L S, .m2T D G I J, .m3T D G I J, .m2F D G I K, .m3F D G I K, .m1F D G I L, .m2F D G I L,
  .m3F D G I L, .m3F D G I M, .m1F D G I O, .m1F D G J K, .m3F D G J K, .m3T D G J M, .m3F D G K L, .m2F D G K M
]
private def sp6 : List (OrigSpec) := [
  .m2F D G L M, .m2F D I J K, .m3F D I J K, .m3F D I J L, .m3T D I J Q, .m3F D I K L, .m2F D I K M, .m3F D I K M,
  .m1F D I L M, .m2F D I L M, .m3F D I L M, .m1F D I L Q, .m2F D I L Q, .m3F D I L Q, .m2F D I L S, .m3F D I L S,
  .m3F D I Q S, .m2T D J L Q, .m2T D K L M, .m3F D L M O, .m1F D L M Q, .m2F D L M Q, .m3F D L M Q, .m3F D L M S,
  .m2F D L Q S, .m3F D L Q S, .m1F E F G I, .m1T E F G I, .m2F E F G I, .m3F E F G I, .m3T E F G I, .m1F E F G J
]
private def sp7 : List (OrigSpec) := [
  .m1T E F G J, .m2T E F G J, .m3F E F G J, .m3T E F G J, .m3T E F G L, .m2T E F G O, .m3T E F G O, .m2T E F I J,
  .m3T E F I J, .m1T E F I K, .m1F E F I L, .m2F E F I L, .m3F E F I L, .m3T E F I L, .m3T E F J K, .m2T E F J O,
  .m1F E F K L, .m3F E F K L, .m1T E F K M, .m1T E F K O, .m1F E G I J, .m2T E G I J, .m3T E G I J, .m2F E G I K,
  .m3T E G I K, .m1F E G J K, .m2T E G J O, .m3T E G J O, .m1T E G K O, .m2T E G K O, .m3T E G K O, .m1F E G L M
]
private def sp8 : List (OrigSpec) := [
  .m2F E I J K, .m2T E I J O, .m3T E I J O, .m3F E I K L, .m3T E I K M, .m2T E I K O, .m3T E I K O, .m1T E I L M,
  .m2F E I L M, .m2T E I L M, .m3F E I L M, .m3T E I L M, .m2T E I L O, .m3T E I L O, .m2F E I L Q, .m3F E I L Q,
  .m2T E I M O, .m2T E J K O, .m3T E J K O, .m1T E J L M, .m2T E J M O, .m2T E K L M, .m2T E L M O, .m3T E L M O,
  .m2T E L M Q, .m3F E L M Q, .m3T E L M Q, .m3F E L M S, .m1F F G I J, .m1T F G I J, .m2T F G I J, .m3T F G I J
]
private def sp9 : List (OrigSpec) := [
  .m1F F G I K, .m1T F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m2F F G I M,
  .m3F F G I O, .m2F F G I S, .m3F F G I S, .m1F F G J K, .m1T F G J K, .m2F F G J K, .m2T F G J K, .m3F F G J K,
  .m3T F G J K, .m2F F G J L, .m3F F G J L, .m3T F G J L, .m3T F G J M, .m1F F G J O, .m1T F G J O, .m2F F G K L,
  .m3F F G K L, .m2F F G K M, .m3F F G K M, .m2T F G K O, .m3T F G K O, .m1F F G K Q, .m2F F G L M, .m3T F G L O
]
private def sp10 : List (OrigSpec) := [
  .m1F F G L S, .m2F F G L S, .m3T F G M O, .m2T F G O R, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m2F F I J L,
  .m1T F I J O, .m2T F I J O, .m3T F I J O, .m1F F I K L, .m3F F I K L, .m2F F I K M, .m2T F I K M, .m3F F I K M,
  .m2T F I K O, .m3T F I K O, .m1T F I L M, .m2F F I L M, .m2T F I L M, .m3F F I L M, .m3T F I L M, .m2T F I L O,
  .m3T F I L O, .m2F F I L Q, .m2T F I L Q, .m3F F I L Q, .m2F F I L S, .m3F F I L S, .m2T F I M O, .m2F F J K L
]
private def sp11 : List (OrigSpec) := [
  .m3F F J K L, .m1T F J K M, .m2F F J K M, .m3F F J K M, .m1T F J K O, .m2T F J K O, .m3T F J K O, .m2F F J L M,
  .m3F F J L M, .m1T F J L O, .m2T F J L O, .m3T F J L O, .m2T F J M O, .m3T F J M O, .m3T F J O Q, .m2T F J O R,
  .m3T F J O R, .m3T F K L M, .m1F F K L O, .m2T F K L O, .m2F F K L Q, .m2T F K L Q, .m3T F K L Q, .m2F F K L S,
  .m3F F K L S, .m1F F K M O, .m3F F K M O, .m2T F K Q R, .m3T F K Q R, .m2T F L M O, .m2T F L M Q, .m2F F L M S
]
private def sp12 : List (OrigSpec) := [
  .m3F F L M S, .m3F F L Q S, .m3T F L Q S, .m1T F M O Q, .m2F F M O Q, .m3T F M Q S, .m1T G I J K, .m2F G I J K,
  .m1T G I J L, .m3T G I J M, .m1T G I J O, .m2T G I J O, .m3T G I J O, .m1F G I K L, .m2F G I K L, .m3F G I K L,
  .m1F G I K M, .m1T G I K O, .m2T G I K O, .m3T G I K O, .m3F G I K S, .m1T G I K T, .m2F G I L M, .m3F G I L M,
  .m2T G I L O, .m3T G I L O, .m1T G I L S, .m2F G I L S, .m3F G I L S, .m3T G I L S, .m2F G I L T, .m2T G I M O
]
private def sp13 : List (OrigSpec) := [
  .m3T G I M O, .m2F G I M S, .m3T G I M S, .m2F G I M T, .m3T G I M T, .m2F G I Q S, .m2T G I S T, .m1F G J K L,
  .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2F G J K M, .m2T G J K M, .m3T G J K M, .m1F G J K O, .m1T G J K O,
  .m2T G J K O, .m3T G J K O, .m1T G J L M, .m2F G J L M, .m1T G J L O, .m3T G J L O, .m2T G J M O, .m3T G J M O,
  .m1T G J O R, .m2T G J O R, .m3T G J O R, .m2F G J Q R, .m2T G K L M, .m3T G K L M, .m1F G K L O, .m2T G K L O
]
private def sp14 : List (OrigSpec) := [
  .m2F G K L T, .m3F G K L T, .m2T G K M O, .m3F G K M Q, .m3T G K M Q, .m2F G K M R, .m2F G K M S, .m3T G K M T,
  .m2F G K O Q, .m2F G K O R, .m2T G K Q R, .m3F G L M Q, .m2F G L M S, .m3F G L M T, .m2T G L S T, .m2T G M Q R,
  .m3F G M Q R, .m2T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M, .m2T I J K M, .m3F I J K M,
  .m1F I J K O, .m2F I J K Q, .m1F I J L M, .m2F I J L M, .m3F I J L M, .m2F I J L S, .m3F I J M O, .m1F I J M S
]
private def sp15 : List (OrigSpec) := [
  .m1T I K L M, .m2T I K L M, .m3T I K L M, .m2F I K L O, .m2F I K L Q, .m2F I K L S, .m1F I K M O, .m2T I K M O,
  .m3F I K M O, .m3T I K M O, .m3F I K M Q, .m1F I K M S, .m2F I K M S, .m3F I K M S, .m2F I K O Q, .m3F I K O Q,
  .m3F I K O R, .m2F I K Q R, .m2T I K Q R, .m2F I K Q S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q,
  .m2T I L M Q, .m3F I L M Q, .m3T I L M Q, .m1F I L M S, .m1T I L M S, .m2F I L M S, .m3F I L M S, .m3T I L M S
]
private def sp16 : List (OrigSpec) := [
  .m1T I L M T, .m2F I L M T, .m3F I L M T, .m3T I L M T, .m1T I L O S, .m3T I L O S, .m2F I L Q S, .m3F I L Q S,
  .m2F I L S T, .m2T I L S T, .m3F I L S T, .m2T I M Q R, .m3F I M Q R, .m2F I M Q S, .m3F I Q R S, .m2F I Q S T,
  .m3F I Q S T, .m1F J K L M, .m1F J K L O, .m1F J K L Q, .m2F J K L Q, .m3F J K L Q, .m2F J K L S, .m3F J K L S,
  .m2F J K L T, .m3F J K L T, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m3T J K M O, .m1F J K M Q, .m1T J K M Q
]
private def sp17 : List (OrigSpec) := [
  .m2T J K M Q, .m3F J K M Q, .m3T J K M Q, .m3F J K M R, .m2F J K O Q, .m3F J K O Q, .m2F J K O R, .m2T J K Q R,
  .m3T J K Q R, .m2T J L M O, .m3T J L M O, .m3T J L M Q, .m2T J L M R, .m3T J L M R, .m2F J L M S, .m3F J L M S,
  .m1T J L O S, .m1T J M O Q, .m1T J M O T, .m2T J M Q R, .m3F J M Q R, .m3F J M Q T, .m3T J O R T, .m2T K L M O,
  .m3T K L M O, .m1T K L M Q, .m2T K L M Q, .m3T K L M Q, .m1T K L M R, .m1T K L M S, .m3T K L M S, .m2T K L O Q
]
private def sp18 : List (OrigSpec) := [
  .m2T K L O R, .m2T K L Q R, .m2F K L Q S, .m3F K L Q S, .m2T K L S T, .m3F K L S T, .m3T K L S T, .m1F K M O Q,
  .m2T K M O Q, .m3T K M O Q, .m1F K M O R, .m1F K M O S, .m3T K M O S, .m2T K M O T, .m1F K M Q R, .m2F K M Q R,
  .m2T K M Q R, .m3F K M Q R, .m3T K M Q R, .m2F K M Q S, .m3F K M Q S, .m3T K M Q S, .m1F K M R S, .m2F K O Q R,
  .m2F K O R S, .m3F K O R S, .m2T K Q R T, .m3T K Q R T, .m2F K Q S T, .m3F K Q S T, .m1F L M O Q, .m3F L M O Q
]
private def sp19 : List (OrigSpec) := [
  .m3F L M O R, .m3F L M O T, .m1F L M Q R, .m2F L M Q R, .m3F L M Q R, .m1T L M Q S, .m2F L M Q S, .m3F L M Q S,
  .m2F L M R S, .m3F L M R T, .m1F L M S T, .m2F L M S T, .m3F L M S T, .m2F L O R S, .m2F L Q R S, .m1F L Q S T,
  .m2F L Q S T, .m3F L Q S T, .m2T L R S T, .m1T M O Q R, .m2F M O Q R, .m3T M O Q R, .m2F M O Q S, .m2F M O R S,
  .m3F M O R S, .m2F M O R T, .m2F M O S T, .m1T M Q R S, .m2F M Q R S, .m3F M Q R S, .m2T M Q R T, .m3F M Q R T
]
private def sp20 : List (OrigSpec) := [
  .m3T M Q R T, .m2F M Q S T, .m2T M Q S T, .m3F M Q S T, .m3T M Q S T, .m2T M R S T, .m3F O Q R S, .m2T O Q R T,
  .m3T O Q R T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E J, .k5 A B D E O,
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D F O, .k5 A B D G I, .k5 A B D G J,
  .k5 A B D G K, .k5 A B D I J, .k5 A B D I K, .k5 A B D I M, .k5 A B D K M, .k5 A B D L M, .k5 A B E F G, .k5 A B E F J
]
private def sp21 : List (OrigSpec) := [
  .k5 A B E F O, .k5 A B E G J, .k5 A B E G K, .k5 A B E G O, .k5 A B E I J, .k5 A B E J O, .k5 A B E L O, .k5 A B F G J,
  .k5 A B F G M, .k5 A B F G O, .k5 A B F I J, .k5 A B F J O, .k5 A B F K O, .k5 A B G I J, .k5 A B G J O, .k5 A B G K O,
  .k5 A D E F G, .k5 A D E F J, .k5 A D E G I, .k5 A D E G J, .k5 A D E G K, .k5 A D E G O, .k5 A D E I J, .k5 A D E J O,
  .k5 A D F G J, .k5 A D F G K, .k5 A D F G O, .k5 A D F I J, .k5 A D F I O, .k5 A D F J K, .k5 A D F J M, .k5 A D F J O
]
private def sp22 : List (OrigSpec) := [
  .k5 A D F K M, .k5 A D F K O, .k5 A D F M O, .k5 A D F O R, .k5 A D G I J, .k5 A D G J O, .k5 A D G K O, .k5 A D G O R,
  .k5 A D I J M, .k5 A D I J O, .k5 A D I K O, .k5 A D I L O, .k5 A D I M O, .k5 A D L M O, .k5 A E F G J, .k5 A E F G K,
  .k5 A E F G O, .k5 A E F I J, .k5 A E F J M, .k5 A E F J O, .k5 A E F K M, .k5 A E F K O, .k5 A E F L O, .k5 A E F M O,
  .k5 A E F Q R, .k5 A E G I J, .k5 A E G K O, .k5 A E I K O, .k5 A E I L O, .k5 A F G I J, .k5 A F G K O, .k5 A F G M O
]
private def sp23 : List (OrigSpec) := [
  .k5 A F G O R, .k5 A F I L O, .k5 A F I M O, .k5 A F J K M, .k5 A F J K O, .k5 A F J O R, .k5 A F L M O, .k5 A F L S T,
  .k5 A F O Q R, .k5 A G I L O, .k5 A G K M O, .k5 A I J O R, .k5 A I K M O, .k5 A I L M O, .k5 A I Q R T, .k5 A J K Q R,
  .k5 A J O Q R, .k5 A J Q R T, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M,
  .k5 B D E F O, .k5 B D E F R, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G O, .k5 B D E I J, .k5 B D E I K
]
private def sp24 : List (OrigSpec) := [
  .k5 B D E J K, .k5 B D E J L, .k5 B D E J O, .k5 B D E K M, .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D E M O,
  .k5 B D E M Q, .k5 B D F G I, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G O, .k5 B D F I J, .k5 B D F I K,
  .k5 B D F I L, .k5 B D F I M, .k5 B D F I O, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O, .k5 B D F J R,
  .k5 B D F K M, .k5 B D F K O, .k5 B D F L M, .k5 B D F L O, .k5 B D F M O, .k5 B D F M Q, .k5 B D F O R, .k5 B D G I J
]
private def sp25 : List (OrigSpec) := [
  .k5 B D G I K, .k5 B D G J M, .k5 B D G J O, .k5 B D G J R, .k5 B D G K M, .k5 B D G K O, .k5 B D G L O, .k5 B D G M O,
  .k5 B D G O R, .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I K O, .k5 B D I K Q, .k5 B D I L M, .k5 B D I L O,
  .k5 B D I M O, .k5 B D I M Q, .k5 B D I O Q, .k5 B D I O R, .k5 B D J K M, .k5 B D J K O, .k5 B D J M O, .k5 B D J O R,
  .k5 B D K Q R, .k5 B D L M O, .k5 B D L M Q, .k5 B D L Q R, .k5 B D L Q T, .k5 B D M O Q, .k5 B E F G J, .k5 B E F G K
]
private def sp26 : List (OrigSpec) := [
  .k5 B E F G O, .k5 B E F I J, .k5 B E F I K, .k5 B E F J O, .k5 B E F K M, .k5 B E F K O, .k5 B E F L O, .k5 B E F M O,
  .k5 B E F O R, .k5 B E G I J, .k5 B E G J O, .k5 B E G K O, .k5 B E G M O, .k5 B E I J O, .k5 B E I K M, .k5 B E I K O,
  .k5 B E I L O, .k5 B E J K M, .k5 B E J K O, .k5 B E J L O, .k5 B E J M O, .k5 B E K M O, .k5 B E L M O, .k5 B F G I J,
  .k5 B F G J O, .k5 B F G K O, .k5 B F G L O, .k5 B F G M O, .k5 B F G O R, .k5 B F I J O, .k5 B F I K O, .k5 B F I L M
]
private def sp27 : List (OrigSpec) := [
  .k5 B F I L O, .k5 B F J K M, .k5 B F J K O, .k5 B F J L O, .k5 B F J M O, .k5 B F J O Q, .k5 B F J O R, .k5 B F K M O,
  .k5 B F O Q R, .k5 B G I J O, .k5 B G I J R, .k5 B G I K O, .k5 B G I K Q, .k5 B G I L M, .k5 B G I L O, .k5 B G I L Q,
  .k5 B G I M O, .k5 B G I O R, .k5 B G I Q R, .k5 B G J K O, .k5 B G J M O, .k5 B G J O Q, .k5 B G J O R, .k5 B G J Q R,
  .k5 B G K M O, .k5 B G L M O, .k5 B G O R T, .k5 B I J M O, .k5 B I K M O, .k5 B I K M Q, .k5 B I L M O, .k5 B I O Q R
]
private def sp28 : List (OrigSpec) := [
  .k5 B J K M O, .k5 B J K O T, .k5 B J K Q R, .k5 B J L M O, .k5 B J O Q R, .k5 B J O R T, .k5 D F I L M, .k5 D F I L O,
  .k5 D F L S T, .k5 D G I J M, .k5 D G I J O, .k5 D G I J Q, .k5 D G I K M, .k5 D G I K O, .k5 D G I L M, .k5 D G I L O,
  .k5 D G I M O, .k5 D G I M Q, .k5 D G J K M, .k5 D G J K O, .k5 D G J M O, .k5 D G K M O, .k5 D G L M O, .k5 D G O R T,
  .k5 D I J M O, .k5 D I K M O, .k5 D I K M Q, .k5 D I K Q R, .k5 D I L M O, .k5 D I L M Q, .k5 D I L O R, .k5 D I L O S
]
private def sp29 : List (OrigSpec) := [
  .k5 D I L S T, .k5 D I M O Q, .k5 D I M O S, .k5 D I M O T, .k5 D I M Q R, .k5 D I M Q S, .k5 D I Q R T, .k5 D J K M O,
  .k5 D J L M O, .k5 D L M Q R, .k5 D L Q R T, .k5 E F G I J, .k5 E F G J K, .k5 E F G J L, .k5 E F G J M, .k5 E F G J O,
  .k5 E F G J R, .k5 E F G K M, .k5 E F G K O, .k5 E F G K R, .k5 E F G L M, .k5 E F G L O, .k5 E F G M O, .k5 E F G O Q,
  .k5 E F G O R, .k5 E F G Q R, .k5 E F G S T, .k5 E F I J O, .k5 E F I J R, .k5 E F I K M, .k5 E F I K O, .k5 E F I L M
]
private def sp30 : List (OrigSpec) := [
  .k5 E F I L O, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O R, .k5 E F I Q R, .k5 E F I S T, .k5 E F J K M, .k5 E F J K O,
  .k5 E F J K Q, .k5 E F J K R, .k5 E F J L M, .k5 E F J L O, .k5 E F J M O, .k5 E F J O Q, .k5 E F J O R, .k5 E F J Q R,
  .k5 E F K L M, .k5 E F K M O, .k5 E F K M Q, .k5 E F K O T, .k5 E F K Q R, .k5 E F L M O, .k5 E F L S T, .k5 E F M O Q,
  .k5 E F M Q R, .k5 E F M S T, .k5 E F O Q R, .k5 E G I J O, .k5 E G I K M, .k5 E G I K O, .k5 E G I L M, .k5 E G I L O
]
private def sp31 : List (OrigSpec) := [
  .k5 E G I M O, .k5 E G I O R, .k5 E G I Q R, .k5 E G J K M, .k5 E G J K O, .k5 E G J L M, .k5 E G J L O, .k5 E G J M O,
  .k5 E G J O R, .k5 E G K L M, .k5 E G K M O, .k5 E G K M Q, .k5 E G K Q R, .k5 E G L M O, .k5 E G O Q R, .k5 E G O R T,
  .k5 E I K L M, .k5 E I K M O, .k5 E I K M Q, .k5 E I K Q R, .k5 E I K S T, .k5 E I L M O, .k5 E I L M Q, .k5 E I L O S,
  .k5 E I L S T, .k5 E I M Q R, .k5 E I O Q R, .k5 E J K M O, .k5 E J K M Q, .k5 E J K Q R, .k5 E J M Q R, .k5 E J O Q R
]
private def sp32 : List (OrigSpec) := [
  .k5 E J O R T, .k5 E K L M O, .k5 E K L S T, .k5 E K M Q R, .k5 E K M S T, .k5 E L M Q R, .k5 E L M Q T, .k5 E O Q R T,
  .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I L M, .k5 F G I L O,
  .k5 F G I M O, .k5 F G I M Q, .k5 F G I O R, .k5 F G J K M, .k5 F G J K O, .k5 F G J L M, .k5 F G J L O, .k5 F G J M O,
  .k5 F G J M Q, .k5 F G J O R, .k5 F G J Q R, .k5 F G K L M, .k5 F G K M O, .k5 F G K M Q, .k5 F G K O S, .k5 F G K Q R
]
private def sp33 : List (OrigSpec) := [
  .k5 F G K S T, .k5 F G L M O, .k5 F G L M Q, .k5 F G L S T, .k5 F G M O Q, .k5 F G M O T, .k5 F G M Q R, .k5 F G O Q R,
  .k5 F G O R T, .k5 F I J M O, .k5 F I J O R, .k5 F I K L M, .k5 F I K M O, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O T,
  .k5 F I K Q R, .k5 F I L M O, .k5 F I L M Q, .k5 F I L M T, .k5 F I L O R, .k5 F I L O S, .k5 F I L Q R, .k5 F I L S T,
  .k5 F I M O S, .k5 F I M Q R, .k5 F I M R T, .k5 F I O Q R, .k5 F I Q R T, .k5 F I Q S T, .k5 F J K M O, .k5 F J K M Q
]
private def sp34 : List (OrigSpec) := [
  .k5 F J K M S, .k5 F J K O T, .k5 F J K Q R, .k5 F J L M O, .k5 F J L M Q, .k5 F J L S T, .k5 F J M O Q, .k5 F J M O S,
  .k5 F J M O T, .k5 F J M Q R, .k5 F J O Q R, .k5 F J O Q S, .k5 F J O Q T, .k5 F J O R T, .k5 F J O S T, .k5 F J R S T,
  .k5 F K L M O, .k5 F K L M Q, .k5 F K L Q R, .k5 F K L S T, .k5 F K M Q R, .k5 F K M R T, .k5 F K M S T, .k5 F K Q S T,
  .k5 F K R S T, .k5 F L M Q R, .k5 F L Q S T, .k5 F M O Q T, .k5 F M Q R T, .k5 F M Q S T, .k5 F O Q R T, .k5 F O Q S T
]
private def sp35 : List (OrigSpec) := [
  .k5 G I J M O, .k5 G I J M Q, .k5 G I J O R, .k5 G I J Q R, .k5 G I K L M, .k5 G I K M O, .k5 G I K M Q, .k5 G I K M S,
  .k5 G I K O S, .k5 G I K Q R, .k5 G I K R T, .k5 G I K S T, .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L M T,
  .k5 G I L O R, .k5 G I L Q R, .k5 G I L Q T, .k5 G I L S T, .k5 G I M O Q, .k5 G I M O S, .k5 G I M Q R, .k5 G I M R T,
  .k5 G I M S T, .k5 G I O Q R, .k5 G I O R T, .k5 G I Q S T, .k5 G I R S T, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R
]
private def sp36 : List (OrigSpec) := [
  .k5 G J K M T, .k5 G J K O T, .k5 G J K Q R, .k5 G J K R T, .k5 G J L M O, .k5 G J L M Q, .k5 G J L M R, .k5 G J L S T,
  .k5 G J M O Q, .k5 G J M O T, .k5 G J M Q R, .k5 G J M R T, .k5 G J O Q R, .k5 G J O Q T, .k5 G J O R T, .k5 G J Q R T,
  .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R, .k5 G K L Q R, .k5 G K L S T, .k5 G K M Q R, .k5 G K M S T,
  .k5 G K Q R T, .k5 G K Q S T, .k5 G L M Q R, .k5 G M O Q T, .k5 G M Q R T, .k5 G M Q S T, .k5 G O Q R T, .k5 I K L M O
]
private def sp37 : List (OrigSpec) := [
  .k5 I K L M Q, .k5 I K L S T, .k5 I K M O T, .k5 I K M Q R, .k5 I K M S T, .k5 I L M O Q, .k5 I L M O S, .k5 I L M Q R,
  .k5 I L M Q T, .k5 I L M R T, .k5 I L M S T, .k5 I L O Q R, .k5 I L Q R T, .k5 I L Q S T, .k5 I M O Q R, .k5 I M Q R T,
  .k5 I M Q S T, .k5 I O Q R T, .k5 J K M O Q, .k5 J K M O S, .k5 J K M O T, .k5 J K M Q R, .k5 J K M Q S, .k5 J K M Q T,
  .k5 J K M R T, .k5 J K M S T, .k5 J K Q R T, .k5 J K Q S T, .k5 J L M O Q, .k5 J L M Q R, .k5 J L M Q T, .k5 J L M R T
]
private def sp38 : List (OrigSpec) := [
  .k5 J L Q R T, .k5 J L Q S T, .k5 J M O Q T, .k5 J M Q R T, .k5 J M Q S T, .k5 J O Q R T, .k5 J O Q S T, .k5 K L M O Q,
  .k5 K L M O S, .k5 K L M Q R, .k5 K L M Q T, .k5 K L M R T, .k5 K L M S T, .k5 K L Q R T, .k5 K L Q S T, .k5 K M O Q R,
  .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k6 A B D G I K, .k6 A B D G I L, .k6 A B D G I M, .k6 A B D G I Q, .k6 A B D G I R,
  .k6 A B D G I S, .k6 A B D G I T, .k6 A B D G J L, .k6 A B D G K L, .k6 A B D G K M, .k6 A B D G L M, .k6 A B D G L Q, .k6 A B D G L S
]
private def sp39 : List (OrigSpec) := [
  .k6 A B D G L T, .k6 A B D G M S, .k6 A B D G O Q, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D G S T, .k6 A B D I J K, .k6 A B D I K L,
  .k6 A B D I K M, .k6 A B D I K S, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I M S, .k6 A B D I M T,
  .k6 A B D I Q S, .k6 A B D I Q T, .k6 A B D I R S, .k6 A B D I S T, .k6 A B D J K L, .k6 A B D J L S, .k6 A B D K M S, .k6 A B D L M Q,
  .k6 A B D L M S, .k6 A B D L Q R, .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D L S T, .k6 A B D Q S T, .k6 A B E F I L, .k6 A B E F I S
]
private def sp40 : List (OrigSpec) := [
  .k6 A B E F L S, .k6 A B E G I S, .k6 A B E G L T, .k6 A B E G M S, .k6 A B E I K L, .k6 A B E I L Q, .k6 A B E I L S, .k6 A B E I L T,
  .k6 A B E I M S, .k6 A B E I Q S, .k6 A B E I S T, .k6 A B E L M S, .k6 A B E L S T, .k6 A B F G I S, .k6 A B F G K L, .k6 A B F I L S,
  .k6 A B F L S T, .k6 A B G I K L, .k6 A B G I L S, .k6 A B I J K L, .k6 A B I L M Q, .k6 A B I L S T, .k6 A B L M S T, .k6 A D E F L S,
  .k6 A D E I K L, .k6 A D E I L S, .k6 A D E K L S, .k6 A D E K L T, .k6 A D E K M S, .k6 A D E L M S, .k6 A D E L Q S, .k6 A D E L S T
]
private def sp41 : List (OrigSpec) := [
  .k6 A D F G I S, .k6 A D F G K L, .k6 A D F I L Q, .k6 A D F I L S, .k6 A D F J K L, .k6 A D F K L S, .k6 A D F K L T, .k6 A D F K M Q,
  .k6 A D F K M S, .k6 A D F L M S, .k6 A D F L Q S, .k6 A D F L S T, .k6 A D G I K L, .k6 A D G I L S, .k6 A D G J K L, .k6 A D G K L S,
  .k6 A D G K M Q, .k6 A D G L M S, .k6 A D G L Q S, .k6 A D G L S T, .k6 A D I J K L, .k6 A D I K L S, .k6 A D I K M S, .k6 A D I K Q S,
  .k6 A D I L M Q, .k6 A D I L M S, .k6 A D I L M T, .k6 A D I L Q S, .k6 A D I L R S, .k6 A D I L S T, .k6 A D I Q R S, .k6 A D L M Q S
]
private def sp42 : List (OrigSpec) := [
  .k6 A D L M R S, .k6 A D L M S T, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A E F G I L, .k6 A E F I K L, .k6 A E F I L S, .k6 A E F I L T,
  .k6 A E F I Q S, .k6 A E F I S T, .k6 A E F J K L, .k6 A E F J L S, .k6 A E F K M Q, .k6 A E F L M S, .k6 A E G I K L, .k6 A E G I L S,
  .k6 A E G J K L, .k6 A E G L Q S, .k6 A E I L Q S, .k6 A E L O R S, .k6 A F G I M S, .k6 A F G I Q S, .k6 A F G I Q T, .k6 A F G I S T,
  .k6 A F G J K L, .k6 A F I L S T, .k6 A F I Q R S, .k6 A F L M Q S, .k6 A G I K L S, .k6 A G I K M Q, .k6 A G I L M S, .k6 A G I L Q S
]
private def sp43 : List (OrigSpec) := [
  .k6 A G I L S T, .k6 A G L M Q S, .k6 A G L Q S T, .k6 A I J K L S, .k6 A I J K M Q, .k6 A I J L M S, .k6 A I K O R S, .k6 A I L M Q S,
  .k6 A I L M S T, .k6 A I L Q R S, .k6 A I M Q R S, .k6 A L M O Q S, .k6 A L M O R S, .k6 A L M Q R S, .k6 A L M Q R T, .k6 A L M Q S T,
  .k6 B D G I K L, .k6 B D G I L S, .k6 B D G J K L, .k6 B D G K M Q, .k6 B D G K M R, .k6 B D G K M S, .k6 B D G K Q S, .k6 B D G L Q S,
  .k6 B D G L S T, .k6 B D I J K L, .k6 B D I K L S, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I K Q S, .k6 B D I L M Q, .k6 B D I L M S
]
private def sp44 : List (OrigSpec) := [
  .k6 B D I L Q S, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I M S T, .k6 B D I Q R S, .k6 B D J K M S, .k6 B D K M Q S, .k6 B D L M O R,
  .k6 B D L M Q R, .k6 B D L M Q S, .k6 B D L M R S, .k6 B D L M S T, .k6 B D L O R S, .k6 B D L Q R S, .k6 B D L Q S T, .k6 B D M Q R S,
  .k6 B E F G I L, .k6 B E F G K L, .k6 B E F G L S, .k6 B E F I K L, .k6 B E F I L S, .k6 B E F I L T, .k6 B E F I M Q, .k6 B E F I Q S,
  .k6 B E F I S T, .k6 B E F J K L, .k6 B E F J L S, .k6 B E F K M S, .k6 B E G I K L, .k6 B E G I L M, .k6 B E G I L Q, .k6 B E G I L S
]
private def sp45 : List (OrigSpec) := [
  .k6 B E G J K L, .k6 B E G K M Q, .k6 B E G L M Q, .k6 B E I J K L, .k6 B E I K L S, .k6 B E I K M Q, .k6 B E I K M S, .k6 B E I L M S,
  .k6 B E I L Q S, .k6 B E L M Q S, .k6 B E L Q S T, .k6 B F G I K L, .k6 B F G I L S, .k6 B F G I Q S, .k6 B F G I S T, .k6 B F G J K L,
  .k6 B F I J K L, .k6 B F I L M Q, .k6 B F I L M S, .k6 B F I L Q S, .k6 B F I L S T, .k6 B F J L M S, .k6 B F L M R S, .k6 B F L M S T,
  .k6 B G I K L S, .k6 B G I K M S, .k6 B G I L M S, .k6 B G I L Q S, .k6 B G J K L Q, .k6 B I J K M S, .k6 B I K O R S, .k6 B L M O R S
]
private def sp46 : List (OrigSpec) := [
  .k6 B L M Q R S, .k6 B L M Q R T, .k6 B L M Q S T, .k6 D E F G I K, .k6 D E F G I L, .k6 D E F G I Q, .k6 D E F G I S, .k6 D E F G I T,
  .k6 D E F G J K, .k6 D E F G J L, .k6 D E F G K L, .k6 D E F G L S, .k6 D E F G M S, .k6 D E F G Q S, .k6 D E F G S T, .k6 D E F I K L,
  .k6 D E F I K M, .k6 D E F I L M, .k6 D E F I L Q, .k6 D E F I L S, .k6 D E F I L T, .k6 D E F I M S, .k6 D E F I M T, .k6 D E F I O Q,
  .k6 D E F I Q S, .k6 D E F I S T, .k6 D E F J K L, .k6 D E F J L Q, .k6 D E F J L S, .k6 D E F J L T, .k6 D E F J M S, .k6 D E F K L S
]
private def sp47 : List (OrigSpec) := [
  .k6 D E F K L T, .k6 D E F K M Q, .k6 D E F K M S, .k6 D E F K Q S, .k6 D E F L M S, .k6 D E F L Q S, .k6 D E F L S T, .k6 D E F M Q S,
  .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L Q, .k6 D E G I L S, .k6 D E G I M S, .k6 D E G I O S, .k6 D E G I Q S, .k6 D E G I S T,
  .k6 D E G J K L, .k6 D E G J L S, .k6 D E G K L Q, .k6 D E G K L S, .k6 D E G K L T, .k6 D E G K M Q, .k6 D E G K M S, .k6 D E G K O Q,
  .k6 D E G K Q S, .k6 D E G L M S, .k6 D E G L Q S, .k6 D E G L S T, .k6 D E G O R S, .k6 D E I J K L, .k6 D E I K L Q, .k6 D E I K L S
]
private def sp48 : List (OrigSpec) := [
  .k6 D E I K L T, .k6 D E I K M Q, .k6 D E I K M S, .k6 D E I K Q S, .k6 D E I L M Q, .k6 D E I L M S, .k6 D E I L Q S, .k6 D E I L R S,
  .k6 D E I L S T, .k6 D E I Q S T, .k6 D E J K L Q, .k6 D E J K L S, .k6 D E J K M Q, .k6 D E J K M S, .k6 D E J K Q S, .k6 D E J L M S,
  .k6 D E J O R S, .k6 D E K M Q S, .k6 D E K O R S, .k6 D E L M O R, .k6 D E L M Q S, .k6 D E L M R S, .k6 D E L M S T, .k6 D E L O R S,
  .k6 D E L Q R S, .k6 D E L Q S T, .k6 D E M Q R S, .k6 D F G I K L, .k6 D F G I L M, .k6 D F G I L Q, .k6 D F G I L S, .k6 D F G I L T
]
private def sp49 : List (OrigSpec) := [
  .k6 D F G I M S, .k6 D F G I O Q, .k6 D F G I O S, .k6 D F G I Q S, .k6 D F G I S T, .k6 D F G J K L, .k6 D F G K L Q, .k6 D F G K L S,
  .k6 D F G K L T, .k6 D F G K M Q, .k6 D F G K M S, .k6 D F G K O Q, .k6 D F G K R S, .k6 D F G L M Q, .k6 D F G L M S, .k6 D F G L Q S,
  .k6 D F G L S T, .k6 D F G M Q S, .k6 D F G M R S, .k6 D F G O R S, .k6 D F G Q R S, .k6 D F I J K L, .k6 D F I J K M, .k6 D F I K L Q,
  .k6 D F I K L S, .k6 D F I K L T, .k6 D F I K M Q, .k6 D F I K M S, .k6 D F I K Q S, .k6 D F I K R S, .k6 D F I L M Q, .k6 D F I L M S
]
private def sp50 : List (OrigSpec) := [
  .k6 D F I L Q R, .k6 D F I L Q S, .k6 D F I L S T, .k6 D F I M Q S, .k6 D F I M R S, .k6 D F I O R S, .k6 D F I Q R S, .k6 D F I Q S T,
  .k6 D F J K L Q, .k6 D F J K L S, .k6 D F J K L T, .k6 D F J K M Q, .k6 D F J K M S, .k6 D F J K O Q, .k6 D F J K Q S, .k6 D F J L M S,
  .k6 D F K L Q S, .k6 D F K M Q S, .k6 D F K M Q T, .k6 D F K M R S, .k6 D F K O R S, .k6 D F K Q R S, .k6 D F L M Q R, .k6 D F L M Q S,
  .k6 D F L M Q T, .k6 D F L M R S, .k6 D F L M S T, .k6 D F L O R S, .k6 D F L Q R S, .k6 D F L Q S T, .k6 D F M O R S, .k6 D F M Q R S
]
private def sp51 : List (OrigSpec) := [
  .k6 D G I K L Q, .k6 D G I K L S, .k6 D G I K L T, .k6 D G I K M Q, .k6 D G I K M S, .k6 D G I K Q S, .k6 D G I K R S, .k6 D G I L M S,
  .k6 D G I L Q S, .k6 D G I L S T, .k6 D G I M Q S, .k6 D G I M R S, .k6 D G I M S T, .k6 D G I Q R S, .k6 D G J K L S, .k6 D G J K L T,
  .k6 D G J K M Q, .k6 D G J K M S, .k6 D G J K R S, .k6 D G J L M S, .k6 D G K M Q S, .k6 D G K M Q T, .k6 D G K M R S, .k6 D G K M S T,
  .k6 D G K O Q S, .k6 D G K O R S, .k6 D G K Q R S, .k6 D G L M Q S, .k6 D G L M R S, .k6 D G L M S T, .k6 D G L Q R S, .k6 D G L Q S T
]
private def sp52 : List (OrigSpec) := [
  .k6 D G M Q R S, .k6 D I J K L S, .k6 D I J K M Q, .k6 D I J K M S, .k6 D I J K Q S, .k6 D I J L M S, .k6 D I J O R S, .k6 D I K L R S,
  .k6 D I K L R T, .k6 D I K M O R, .k6 D I K M Q R, .k6 D I K M Q S, .k6 D I K M Q T, .k6 D I K M R S, .k6 D I K M S T, .k6 D I K O R S,
  .k6 D I K Q R S, .k6 D I L M Q R, .k6 D I L M Q S, .k6 D I L M Q T, .k6 D I L M R S, .k6 D I L M S T, .k6 D I L Q R S, .k6 D I L Q S T,
  .k6 D I M O R S, .k6 D I M Q R S, .k6 D I M Q S T, .k6 D J K O R S, .k6 D J K Q R S, .k6 D J M Q R S, .k6 D K M O R S, .k6 D L M O R S
]
private def sp53 : List (OrigSpec) := [
  .k6 D L M Q R S, .k6 D L M Q R T, .k6 D L M Q S T, .k6 E F G I K L, .k6 E F G I K M, .k6 E F G I L Q, .k6 E F G I L S, .k6 E F G I L T,
  .k6 E F G J K L, .k6 E F G J L T, .k6 E F G J O S, .k6 E F G K L T, .k6 E F G L M S, .k6 E F I J K L, .k6 E F I K M S, .k6 E F I L M S,
  .k6 E F I L M T, .k6 E F I L S T, .k6 E F J K L Q, .k6 E F J K L R, .k6 E F J K L S, .k6 E F J K L T, .k6 E F J K M Q, .k6 E F J K M R,
  .k6 E F J K M S, .k6 E F J O R S, .k6 E F K M O R, .k6 E F K O R S, .k6 E F M O R S, .k6 E G I K L Q, .k6 E G I K L S, .k6 E G I K M S
]
private def sp54 : List (OrigSpec) := [
  .k6 E G I K Q S, .k6 E G I L M S, .k6 E G I L Q S, .k6 E G I L S T, .k6 E G J K L Q, .k6 E G J K L S, .k6 E G J K L T, .k6 E G J K M Q,
  .k6 E G J K M S, .k6 E G J L S T, .k6 E G K M O R, .k6 E G K M Q S, .k6 E G K O R S, .k6 E G L O R S, .k6 E G M O R S, .k6 E I J K L Q,
  .k6 E I J K L S, .k6 E I J K L T, .k6 E I J K M Q, .k6 E I J K M S, .k6 E I J L M S, .k6 E I J O R S, .k6 E I K O R S, .k6 E I L M R S,
  .k6 E I L M S T, .k6 E I L Q S T, .k6 E J K L R S, .k6 E J K O R S, .k6 E J L M O R, .k6 E K M O R S, .k6 E K M Q R S, .k6 E K O R S T
]
private def sp55 : List (OrigSpec) := [
  .k6 E L M O R S, .k6 E L M Q S T, .k6 F G I K L Q, .k6 F G I K L S, .k6 F G I K M Q, .k6 F G I L M Q, .k6 F G I L M S, .k6 F G I L Q S,
  .k6 F G I L Q T, .k6 F G I L S T, .k6 F G J K L Q, .k6 F G J K L S, .k6 F G J K M Q, .k6 F G J K M S, .k6 F G J K R S, .k6 F G J L M S,
  .k6 F G J L S T, .k6 F G K L Q S, .k6 F G K O R S, .k6 F G L M Q S, .k6 F G L M R S, .k6 F G M O R S, .k6 F G O Q R S, .k6 F I J K L Q,
  .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K M Q, .k6 F I J K M S, .k6 F I J L M S, .k6 F I J M R S, .k6 F I J O R S, .k6 F I K M Q S
]
private def sp56 : List (OrigSpec) := [
  .k6 F I K O R S, .k6 F I K Q R S, .k6 F I L M Q S, .k6 F I L M R S, .k6 F I L M S T, .k6 F I L Q R S, .k6 F I M Q R S, .k6 F J K L R S,
  .k6 F J K L S T, .k6 F J K M Q R, .k6 F J K O R S, .k6 F J L M R S, .k6 F J M O R S, .k6 F J O Q R S, .k6 F K M O R S, .k6 F K O Q R S,
  .k6 F K O R S T, .k6 F L M O R S, .k6 F L M Q R S, .k6 G I K L S T, .k6 G I K M O R, .k6 G I K M Q T, .k6 G I K M S T, .k6 G I K O R S,
  .k6 G I K Q R S, .k6 G I L M Q S, .k6 G I L M R S, .k6 G I L M S T, .k6 G I L Q R S, .k6 G I L Q S T, .k6 G I M O R S, .k6 G I M Q R S
]
private def sp57 : List (OrigSpec) := [
  .k6 G I M Q R T, .k6 G I M Q S T, .k6 G J K M Q S, .k6 G J K M R S, .k6 G J K O R S, .k6 G J M O R S, .k6 G J O Q R S, .k6 G K M O R S,
  .k6 G K M Q R S, .k6 G K M Q R T, .k6 G K M Q S T, .k6 G K O Q R S, .k6 G K O R S T, .k6 G L M O Q S, .k6 G L M O R S, .k6 G L M Q R S,
  .k6 G L M Q R T, .k6 G L M Q S T, .k6 I J K L Q S, .k6 I J K L R S, .k6 I J K L S T, .k6 I J K M O Q, .k6 I J K M O R, .k6 I J K M Q R,
  .k6 I J K M Q S, .k6 I J K M Q T, .k6 I J K M R S, .k6 I J K M S T, .k6 I J K O Q R, .k6 I J K O R S, .k6 I J K Q R S, .k6 I J K Q S T
]
private def sp58 : List (OrigSpec) := [
  .k6 I J L M O Q, .k6 I J L M O R, .k6 I J L M Q S, .k6 I J L M R S, .k6 I J L M S T, .k6 I J L O R S, .k6 I J L Q R S, .k6 I J L Q S T,
  .k6 I J M O R S, .k6 I J M Q R S, .k6 I J M Q S T, .k6 I K M O R S, .k6 I K M Q R S, .k6 I K M Q R T, .k6 I K M Q S T, .k6 I K O Q R S,
  .k6 I K O R S T, .k6 I L M Q R S, .k6 I L M Q R T, .k6 I L M Q S T, .k6 J K M Q R T, .k6 J L M Q R T, .k6 J L M Q S T, .k6 J M O Q R S,
  .k6 K M O Q R S, .k6 K M O R S T, .k6 K O Q R S T, .k6 L M O Q R S, .k6 L M O Q S T, .k6 L M O R S T, .j44 A G B D E F, .j44 A G D E B F
]
private def sp59 : List (OrigSpec) := [
  .j44 A G D F B E, .j35 A G D B E F, .j44 A I B D E F, .j44 A I B D E G, .j44 A I B D F G, .j44 A I D E B F, .j44 A I D E B G, .j44 A I D F B E,
  .j35 A I D B D G, .j35 A I D B E F, .j35 A I D B E G, .j35 A I D B F G, .j35 A I D E F G, .j35 A I E B F G, .j44 A J B D E F, .j44 A J D E B F,
  .j44 A J D F B E, .j44 A J D F B G, .j44 A J D F E G, .j44 A J D G B E, .j44 A J D G E F, .j44 A J D I B E, .j44 A J D I B F, .j44 A J D I E F,
  .j44 A J D I F G, .j44 A J G I B D, .j35 A J I B D G, .j35 A J I B E F, .j44 A K B D E F, .j44 A K D E B F, .j44 A K D E B G, .j44 A K D F B E
]
private def sp60 : List (OrigSpec) := [
  .j44 A K D G B E, .j44 A L B D F I, .j44 A L B D G K, .j44 A L B D J K, .j35 A L B D G K, .j35 A L B D I K, .j35 A L B E F I, .j35 A L D B E F,
  .j35 A L D B E G, .j35 A L D B E I, .j35 A L D B E K, .j35 A L D B F I, .j35 A L D B G K, .j35 A L D E F I, .j35 A L D E F K, .j35 A L D F G I,
  .j35 A L D F J K, .j35 A L D I J K, .j35 A L G B D I, .j35 A L I B D G, .j35 A L I B D J, .j35 A L I D F K, .j35 A L I E F J, .j44 A M D L J K,
  .j44 A M I J B D, .j35 A M I B D G, .j35 A M L B D G, .j35 A M L B D I, .j35 A M L B D J, .j35 A M L B D K, .j35 A M L B E K, .j35 A M L D E K
]
private def sp61 : List (OrigSpec) := [
  .j35 A M L D F K, .j35 A M L D G K, .j35 A M L D I K, .j35 A M L D J K, .j35 A M L E I K, .j35 A M L F I K, .j35 A M L G I K, .j35 A M L I J K,
  .j44 A O D E B F, .j44 B I D E E G, .j44 B I D E F G, .j44 B I D F E G, .j35 B I D E F G, .j44 B J D E F G, .j44 B J D F E G, .j44 B J D G E F,
  .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B K D E F G, .j44 B K D E F I, .j44 B K D E F J, .j44 B K D E G I, .j44 B K D F E G,
  .j44 B K D F G I, .j44 B K D F G J, .j44 B K D I E F, .j44 B K D I E G, .j44 B K D I E J, .j44 B K D I F G, .j44 B K D I F J, .j44 B K G I E J
]
private def sp62 : List (OrigSpec) := [
  .j44 B L D E F I, .j44 B L D E F J, .j44 B L D E F K, .j44 B L D E G I, .j44 B L D E G J, .j44 B L D E I K, .j44 B L D E J K, .j44 B L D F G I,
  .j44 B L D F G J, .j44 B L D F I K, .j44 B L D F J K, .j44 B L D G J K, .j35 B L D E F G, .j35 B L D E F I, .j35 B L D E F J, .j35 B L D E F K,
  .j35 B L D E G I, .j35 B L D E G J, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F G I, .j35 B L D F G K, .j35 B L D F I K,
  .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L D I J K, .j35 B L I E F J, .j35 B L I F G K, .j44 B M D I E J, .j44 B M D L F G
]
private def sp63 : List (OrigSpec) := [
  .j44 B M D L F I, .j44 B M D L G J, .j44 B M D L G K, .j44 B M D L I K, .j44 B M D L J K, .j35 B M L D G K, .j35 B M L D I K, .j35 B M L E G K,
  .j35 B M L G I K, .j44 B O D E F I, .j44 B O D K E G, .j44 B O D K E I, .j44 B O D K F I, .j35 B O K F G J, .j44 B Q D L G K, .j44 B Q D L J O,
  .j44 B Q D L K O, .j35 B Q D E F I, .j35 B Q D F G I, .j35 D I E E F G, .j35 D I F E F G, .j44 D J G I E F, .j44 D J G I E G, .j35 D J I E F G,
  .j44 D K G I E F, .j44 D K G I E J, .j44 D K G I F J, .j35 D K G E F I, .j35 D K I E F G, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K
]
private def sp64 : List (OrigSpec) := [
  .j35 D L F E G J, .j35 D L F E G K, .j35 D L F F G K, .j35 D L F G I K, .j35 D L F I J K, .j35 D L G E F I, .j35 D L G E F K, .j35 D L G E I K,
  .j35 D L G E J K, .j35 D L G F I K, .j35 D L G F J K, .j35 D L I E F G, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J, .j35 D L I E G K,
  .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F I K, .j35 D L I F J K, .j35 D L I G J K, .j44 D M G K E F, .j44 D M G L E K,
  .j44 D M G L F I, .j44 D M G L F K, .j44 D M G L I K, .j44 D M G L J K, .j44 D M I J E F, .j44 D M I K E F, .j44 D M I K F G, .j44 D M I L E F
]
private def sp65 : List (OrigSpec) := [
  .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F I, .j44 D M I L F K, .j44 D M I L G K, .j44 D M I L I K, .j44 D M I L J K,
  .j44 D M K L F G, .j35 D M E I J K, .j35 D M G E F I, .j35 D M G E I K, .j35 D M G F I K, .j35 D M I E F G, .j35 D M I E I K, .j35 D M I E J K,
  .j35 D M I F G J, .j35 D M I F G K, .j35 D M I F J K, .j35 D M I G I L, .j35 D M I G J K, .j35 D M L E F G, .j35 D M L E F I, .j35 D M L E F J,
  .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F G I, .j35 D M L F G J, .j35 D M L F G K
]
private def sp66 : List (OrigSpec) := [
  .j35 D M L F I K, .j35 D M L F I L, .j35 D M L F J K, .j35 D M L G I K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O G K E F, .j44 D O G K E G,
  .j44 D O G K E I, .j44 D O G K E J, .j44 D O G K F I, .j44 D O G K F J, .j44 D O G M E F, .j44 D O I K E F, .j44 D O I K E G, .j44 D O I K E I,
  .j44 D O I K E J, .j44 D O I K F G, .j44 D O I K F I, .j44 D O I K F J, .j44 D O I L E F, .j44 D O I L F G, .j44 D O I L F I, .j44 D O I L G I,
  .j44 D O I M E F, .j44 D O I M F J, .j44 D O K M E J, .j44 D O K M F J, .j44 D O K M G I, .j44 D O L M E F, .j44 D O L M E J, .j44 D O L M F G
]
private def sp67 : List (OrigSpec) := [
  .j44 D O L M F I, .j44 D O L M F J, .j44 D O L M I J, .j35 D O L E G I, .j35 D O L F G J, .j44 D Q G K E O, .j44 D Q G K F O, .j44 D Q G K J O,
  .j44 D Q G L F M, .j44 D Q G L J M, .j44 D Q G M F I, .j44 D Q G M F K, .j44 D Q G M F O, .j44 D Q G M J K, .j44 D Q G M J O, .j44 D Q I J E O,
  .j44 D Q I K E O, .j44 D Q I K F G, .j44 D Q I K F J, .j44 D Q I K F O, .j44 D Q I L F M, .j44 D Q I L G M, .j44 D Q I L G O, .j44 D Q I L J M,
  .j44 D Q I M E F, .j44 D Q I M F G, .j44 D Q I M F J, .j44 D Q I M F K, .j44 D Q I M F O, .j44 D Q I M G J, .j44 D Q I M G K, .j44 D Q I M G O
]
private def sp68 : List (OrigSpec) := [
  .j44 D Q I M J K, .j44 D Q I M J O, .j44 D Q J K E O, .j44 D Q J L F M, .j44 D Q J L G M, .j44 D Q J L G O, .j44 D Q J M F O, .j44 D Q J M G O,
  .j44 D Q K M F G, .j44 D Q K M F K, .j44 D Q L M F G, .j44 D Q L M F I, .j44 D Q L M F J, .j44 D Q L M F L, .j44 D Q L M F O, .j44 D Q L M G I,
  .j44 D Q L M G J, .j44 D Q L M G O, .j44 D Q L M I K, .j35 D Q G E I L, .j35 D Q G E I O, .j35 D Q G E K M, .j35 D Q G F I M, .j35 D Q G F K M,
  .j35 D Q G F L M, .j35 D Q G I K L, .j35 D Q G I K M, .j35 D Q G I L M, .j35 D Q G J K L, .j35 D Q G J K M, .j35 D Q I E F M, .j35 D Q I E L M
]
private def sp69 : List (OrigSpec) := [
  .j35 D Q I F G M, .j35 D Q I F G O, .j35 D Q I F J O, .j35 D Q I F K L, .j35 D Q I F K M, .j35 D Q I F L M, .j35 D Q I G J M, .j35 D Q I G K L,
  .j35 D Q I G K M, .j35 D Q K G I O, .j35 D Q L E F I, .j35 D Q L E F K, .j35 D Q L E F L, .j35 D Q L E F M, .j35 D Q L E G K, .j35 D Q L E I M,
  .j35 D Q L E K M, .j35 D Q L E L M, .j35 D Q L F G I, .j35 D Q L F G J, .j35 D Q L F G M, .j35 D Q L F G O, .j35 D Q L F I L, .j35 D Q L F I M,
  .j35 D Q L F I O, .j35 D Q L F J K, .j35 D Q L F J M, .j35 D Q L F J O, .j35 D Q L F K M, .j35 D Q L F L M, .j35 D Q L G I K, .j35 D Q L G I M
]
private def sp70 : List (OrigSpec) := [
  .j35 D Q L G I O, .j35 D Q L G J M, .j35 D Q L G J O, .j35 D Q L G K M, .j35 D Q L G K O, .j35 D Q L I K M, .j35 D Q L J K M, .j35 D Q M F I K,
  .j35 D Q M F J K, .j35 D Q M F J O, .j35 D R I E F G, .j44 D S G I I L, .j44 D S G L L M, .j44 D S I L M Q, .j35 D S G E I L, .j35 D S G F I L,
  .j35 D S G F K M, .j35 D S G I K M, .j35 D S G I L M, .j35 D S G J K L, .j35 D S G J K M, .j35 D S I E F L, .j35 D S I E J M, .j35 D S I E L M,
  .j35 D S I F K M, .j35 D S I F K Q, .j35 D S I F L M, .j35 D S I F M Q, .j35 D S I G K M, .j35 D S I G K Q, .j35 D S I G L M, .j35 D S I J K L
]
private def sp71 : List (OrigSpec) := [
  .j35 D S I J K Q, .j35 D S I L M Q, .j35 D S I M O R, .j35 D S L E K M, .j35 D S L E L M, .j35 D S L E O Q, .j35 D S L F G M, .j35 D S L F I M,
  .j35 D S L F I Q, .j35 D S L F J M, .j35 D S L F K M, .j35 D S L F K Q, .j35 D S L F M Q, .j35 D S L F O Q, .j35 D S L G I Q, .j35 D S L G J M,
  .j35 D S L G K M, .j35 D S L G O Q, .j35 D S L I K M, .j35 D S L I K Q, .j35 D S L K M Q, .j35 D S L K O R, .j35 D S L K Q R, .j35 D S Q E G I,
  .j35 D S Q F G I, .j35 D S Q I L M, .j44 D T I L L S, .j44 D T L M G I, .j44 D T M Q L M, .j44 E K F G G I, .j44 E K F G G J, .j44 E K F I G J
]
private def sp72 : List (OrigSpec) := [
  .j44 E K G I F J, .j44 E L F G J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F J K, .j35 E L I F G J, .j35 E L I F G K,
  .j35 E L I F J K, .j35 E L I G J K, .j35 E L J F G K, .j44 E M F I G K, .j44 E M F L G K, .j44 E M F L I K, .j44 E M G I F K, .j44 E M G I J K,
  .j44 E M G L J K, .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L G K, .j44 E M I L J K, .j35 E M L F G I,
  .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F I G J
]
private def sp73 : List (OrigSpec) := [
  .j44 E O F K G I, .j44 E O F K G J, .j44 E O F K I J, .j44 E O G K F J, .j44 E O I J F G, .j44 E O I K F G, .j44 E O I K F J, .j44 E O I K G J,
  .j44 E O I L F G, .j44 E O I L F J, .j44 E O I L F M, .j44 E O K M F J, .j44 E O K M G J, .j44 E O L M F G, .j44 E O L M F J, .j44 E O L M G J,
  .j44 E O L M I J, .j44 E Q F G J O, .j44 E Q F I G K, .j44 E Q F I G O, .j44 E Q F I J M, .j44 E Q F I J O, .j44 E Q F K G O, .j44 E Q F L G M,
  .j44 E Q F L G O, .j44 E Q G I F O, .j44 E Q G I J O, .j44 E Q G K F M, .j44 E Q G K F O, .j44 E Q G L F O, .j44 E Q I K F M, .j44 E Q I K F O
]
private def sp74 : List (OrigSpec) := [
  .j44 E Q I K G O, .j44 E Q I L F O, .j44 E Q I L G M, .j44 E Q I L G O, .j44 E Q I L J O, .j44 E Q I M F O, .j44 E Q I M G K, .j44 E Q J K F M,
  .j44 E Q J K F O, .j44 E Q J L F O, .j44 E Q J M F K, .j44 E Q J M F O, .j44 E Q J M G O, .j44 E Q K L F O, .j44 E Q K M F O, .j44 E Q L M F K,
  .j44 E Q L M F O, .j44 E Q L M J O, .j35 E Q L F G K, .j35 E Q L F G M, .j35 E Q L F G O, .j35 E Q L F I K, .j35 E Q L F I M, .j35 E Q L F J K,
  .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L G J O, .j35 E Q L G K M, .j35 E Q L I J O, .j35 E Q L I K M, .j35 E Q L J K L, .j35 E Q M F G O
]
private def sp75 : List (OrigSpec) := [
  .j35 E Q M I J K, .j44 E R J K F O, .j44 E R K M F J, .j44 E R K M F O, .j44 E R O Q F J, .j44 E S I M F R, .j44 E S J K F R, .j44 E S J M F R,
  .j44 E S K M F R, .j35 E S I G K M, .j35 E S L I K M, .j35 E S L K O Q, .j35 E S L K O R, .j44 F L G I J K, .j44 F L I J G K, .j35 F L I G J K,
  .j44 F M G I J K, .j44 F M G L J K, .j44 F M I K G J, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j44 F M J L G K, .j35 F M I G J K,
  .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O I K G I, .j44 F O I K G J, .j44 F O I L G I, .j44 F O I L G J, .j44 F O I L I K
]
private def sp76 : List (OrigSpec) := [
  .j44 F O I M G I, .j44 F O I M G J, .j44 F O K M G I, .j44 F O K M G J, .j44 F O K M I J, .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M I J,
  .j44 F Q G I J O, .j44 F Q G I K M, .j44 F Q G K J O, .j44 F Q G L I K, .j44 F Q G L J K, .j44 F Q G L J M, .j44 F Q G L J O, .j44 F Q G L K M,
  .j44 F Q G M J K, .j44 F Q G M J O, .j44 F Q G M K O, .j44 F Q I K G O, .j44 F Q I K J O, .j44 F Q I L G M, .j44 F Q I L G O, .j44 F Q I L J K,
  .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L K M, .j44 F Q I L K O, .j44 F Q I L M O, .j44 F Q I M G J, .j44 F Q I M G K, .j44 F Q I M G O
]
private def sp77 : List (OrigSpec) := [
  .j44 F Q I M J K, .j44 F Q I M J O, .j44 F Q I M K O, .j44 F Q J L G M, .j44 F Q J L G O, .j44 F Q J L M O, .j44 F Q J M G K, .j44 F Q J M G O,
  .j44 F Q K L G M, .j44 F Q K L G O, .j44 F Q K L M O, .j44 F Q K M G I, .j44 F Q K M G O, .j44 F Q K M I J, .j44 F Q K M I O, .j44 F Q L M G J,
  .j44 F Q L M G O, .j44 F Q L M I K, .j44 F Q L M I O, .j44 F Q L M J O, .j35 F Q G J K L, .j35 F Q G J L M, .j35 F Q I G K L, .j35 F Q I G K M,
  .j35 F Q I J K L, .j35 F Q I J K M, .j35 F Q L G I K, .j35 F Q L G I L, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J M
]
private def sp78 : List (OrigSpec) := [
  .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L I J M, .j35 F Q L I J O, .j35 F Q L I K M, .j35 F Q L J K M, .j35 F Q M I J K, .j44 F R I L M O,
  .j44 F R I M G O, .j44 F R I M K O, .j44 F R I Q G O, .j44 F R I Q K O, .j44 F R J L M O, .j44 F R K L M O, .j44 F R K Q G K, .j44 F R K Q I O,
  .j44 F R L M G O, .j44 F R L M J O, .j44 F R L M K O, .j44 F R L Q I J, .j44 F R L Q J O, .j44 F R L Q K O, .j44 F R M Q J O, .j44 F R M Q K O,
  .j44 F S G M O Q, .j44 F S I L K M, .j44 F S I L O Q, .j44 F S I L O R, .j44 F S I M O R, .j44 F S J M O R, .j44 F S K L O R, .j44 F S K Q J R
]
private def sp79 : List (OrigSpec) := [
  .j44 F S K Q O R, .j35 F S G J K L, .j35 F S G J L M, .j35 F S G K O R, .j35 F S I G K L, .j35 F S I G K M, .j35 F S I G M Q, .j35 F S I J K L,
  .j35 F S I J K M, .j35 F S I J L M, .j35 F S I J O R, .j35 F S I K M Q, .j35 F S I K O R, .j35 F S I M O R, .j35 F S L G I K, .j35 F S L G I L,
  .j35 F S L G J K, .j35 F S L G K L, .j35 F S L G K M, .j35 F S L G O R, .j35 F S L I J Q, .j35 F S L I K M, .j35 F S L I K Q, .j35 F S L I L M,
  .j35 F S L I M R, .j35 F S L I O R, .j35 F S L J K L, .j35 F S L J K R, .j35 F S L J M R, .j35 F S L J O R, .j35 F S L K M Q, .j35 F S L K O R
]
private def sp80 : List (OrigSpec) := [
  .j35 F S L M O R, .j44 F T L S G I, .j44 F T L S G L, .j44 F T L S I L, .j44 F T O R L S, .j44 F T R S G I, .j44 F T R S I L, .j44 G M I L J K,
  .j44 G M K L J K, .j44 G O I L J K, .j44 G O I L K M, .j35 G O I J K L, .j35 G O L J K L, .j44 G Q I K J O, .j44 G Q I K K O, .j44 G Q I K L O,
  .j44 G Q I K M O, .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q I M J K,
  .j44 G Q I M J O, .j44 G Q J L M O, .j44 G Q J M M O, .j44 G Q K L M O, .j44 G Q L M I K, .j44 G Q L M J O, .j44 G Q L M K O, .j35 G Q I J K L
]
private def sp81 : List (OrigSpec) := [
  .j35 G Q I J K M, .j35 G Q L I K M, .j44 G R I L J O, .j44 G R I L K Q, .j44 G R I M J O, .j44 G R J K M O, .j44 G R J L M O, .j44 G R K L M O,
  .j44 G R L M K O, .j44 G R L Q J O, .j44 G R L Q K O, .j44 G R M Q J O, .j44 G R M Q K O, .j44 G S I L K L, .j44 G S I L K M, .j44 G S I L K Q,
  .j44 G S I L O Q, .j44 G S I L O R, .j44 G S I M O R, .j44 G S J M O Q, .j44 G S J M O R, .j44 G S K L O Q, .j44 G S K L O R, .j44 G S K M O R,
  .j44 G S K Q J R, .j44 G S K Q O R, .j44 G S M Q O R, .j35 G S I I L M, .j35 G S I J K L, .j35 G S I J K M, .j35 G S I J K Q, .j35 G S I J K R
]
private def sp82 : List (OrigSpec) := [
  .j35 G S I J L M, .j35 G S I J O R, .j35 G S I K M Q, .j35 G S I K M R, .j35 G S I K O R, .j35 G S I L M Q, .j35 G S I M O R, .j35 G S I M Q R,
  .j35 G S L I K M, .j35 G S L I K Q, .j35 G S L I M Q, .j35 G S L J K L, .j35 G S L J O R, .j35 G S L K M Q, .j35 G S L K O Q, .j35 G S L K O R,
  .j35 G S L K Q R, .j35 G S L M O R, .j35 G S L M Q R, .j35 G S M I L M, .j35 G S Q I K M, .j35 G S Q I L M, .j35 G S Q L M R, .j44 G T I S L M,
  .j44 G T I S M R, .j44 G T M S Q R, .j44 G T Q R M O, .j35 G T I J K L, .j35 G T I L M S, .j35 G T L I L S, .j35 G T L I M S, .j35 G T L K M S
]
private def sp83 : List (OrigSpec) := [
  .j35 G T L K Q S, .j35 G T L M Q S, .j35 G T M L M S, .j35 G T Q L M S, .j35 G T S I K M, .j35 G T S I L M, .j35 G T S I L R, .j35 G T S I M R,
  .j35 G T S I Q R, .j35 G T S L M Q, .j35 G T S L M R, .j35 G T S L Q R, .j35 G T S M Q R, .j44 I M K L J K, .j44 I O L M J K, .j35 I O J J K L,
  .j35 I O K J K L, .j35 I O K J K M, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q K M J O, .j44 I Q K M K O, .j44 I Q L M J K, .j44 I Q L M J O,
  .j44 I Q L M K O, .j44 I Q L M M O, .j35 I Q K J K O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q M J K O, .j35 I Q M J L O
]
private def sp84 : List (OrigSpec) := [
  .j44 I R K M J O, .j44 I R K Q J O, .j44 I R L M J O, .j44 I R L M J Q, .j44 I R L M K O, .j44 I R L Q J O, .j44 I R L Q K O, .j44 I R M Q J O,
  .j44 I R M Q K O, .j35 I R Q J K O, .j44 I S K M J R, .j44 I S K M O Q, .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q J O, .j44 I S L M O R,
  .j44 I S L Q O R, .j44 I S M O J K, .j44 I S M Q J R, .j44 I S M Q O R, .j35 I S K J K L, .j35 I S K J O R, .j35 I S L J K L, .j35 I S L J K M,
  .j35 I S L J K Q, .j35 I S L J K R, .j35 I S L J M Q, .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J O R, .j35 I S L J Q R, .j35 I S L K M Q
]
private def sp85 : List (OrigSpec) := [
  .j35 I S L K M R, .j35 I S L K O R, .j35 I S L K Q R, .j35 I S L L M Q, .j35 I S L M O R, .j35 I S L M Q R, .j35 I S M J L M, .j35 I S O J L M,
  .j35 I S Q J K L, .j35 I S Q J K M, .j35 I S Q J L M, .j35 I S Q J O R, .j35 I S Q K O R, .j35 I S Q L M R, .j44 I T L S K M, .j44 I T L S M R,
  .j44 I T L S Q R, .j44 I T M R K O, .j44 I T M S Q R, .j44 I T Q R K O, .j44 I T Q R M O, .j44 I T Q R M Q, .j44 I T Q S L M, .j44 I T Q S O R,
  .j35 I T L J K L, .j35 I T L J K M, .j35 I T L J K S, .j35 I T L J M Q, .j35 I T L J M S, .j35 I T L K M S, .j35 I T L K Q S, .j35 I T L M Q S
]
private def sp86 : List (OrigSpec) := [
  .j35 I T Q L M S, .j35 I T S J K L, .j35 I T S J L M, .j35 I T S J L R, .j35 I T S K Q R, .j35 I T S L M Q, .j35 I T S L M R, .j35 I T S L M S,
  .j35 I T S L Q R, .j35 I T S M Q R, .j44 J Q L M K O, .j44 J S K M O R, .j44 J S K Q O R, .j44 J S L M O R, .j44 J S M Q O R, .j35 J S K M O R,
  .j35 J S K O Q R, .j35 J S L M O R, .j35 J S L O Q R, .j44 J T L S Q R, .j44 J T M S Q R, .j44 J T Q S O R, .j44 K Q L M M O, .j44 K R L M M O,
  .j44 K R L M O Q, .j44 K R L Q M O, .j44 K S L M O R, .j44 K S L M Q R, .j44 K S L O O Q, .j44 K S L O O R, .j44 K S L Q O R, .j44 K S M Q O R
]
private def sp87 : List (OrigSpec) := [
  .j35 K S L M O Q, .j35 K S L M O R, .j35 K S L M Q R, .j35 K S L O Q R, .j35 K S M M O R, .j35 K S M O Q R, .j44 K T L M Q R, .j44 K T L R O Q,
  .j44 K T L S M Q, .j44 K T L S M R, .j44 K T L S O R, .j44 K T L S Q R, .j44 K T M Q O R, .j44 K T M R O Q, .j44 K T M S O R, .j44 K T M S Q R,
  .j44 K T Q R M O, .j44 K T Q R O R, .j44 K T Q S O R, .j35 K T L M Q S, .j35 K T L O Q R, .j35 K T L O Q S, .j35 K T L O R S, .j35 L S Q M O R,
  .j35 L S R M O R, .j44 L T Q R M O, .j44 L T Q S M O, .j44 L T Q S M R, .j44 L T Q S O R, .j35 L T S M O R, .j35 L T S M Q R, .j44 M T Q S O R
]
private def sp88 : List (OrigSpec) := [
  .j44 M T R S Q R, .j35 M T Q O R S, .j35 M T S O Q R, .j35 M T S O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15)))) (.node (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18))) (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21)))))) (.node (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26)))) (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))) (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40))) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))))))) (.node (.node (.node (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.node (.leaf sp47) (.leaf sp48)))) (.node (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51))) (.node (.leaf sp52) (.node (.leaf sp53) (.leaf sp54))))) (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.node (.leaf sp58) (.leaf sp59)))) (.node (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62))) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))) (.node (.node (.node (.node (.leaf sp66) (.leaf sp67)) (.node (.leaf sp68) (.node (.leaf sp69) (.leaf sp70)))) (.node (.node (.leaf sp71) (.node (.leaf sp72) (.leaf sp73))) (.node (.leaf sp74) (.node (.leaf sp75) (.leaf sp76))))) (.node (.node (.node (.leaf sp77) (.node (.leaf sp78) (.leaf sp79))) (.node (.leaf sp80) (.node (.leaf sp81) (.leaf sp82)))) (.node (.node (.leaf sp83) (.node (.leaf sp84) (.leaf sp85))) (.node (.leaf sp86) (.node (.leaf sp87) (.leaf sp88)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N E F G,P Q S T,N F L M,N O Q R,P D F K,P M Q T,P K L T,N I K O,N K M O,N L M O,P F J L,N G K O],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k E Q B,k B I S,k D D K,k J A K,k M Q J,k F M A,k F M S,k E A B,k A A J,k G E G,k D D J,k E B R,k I E J,k G S T,k I I E,k J F Q,k G S Q,k I F K,k D Q J,k E S A,k D S F,k E R I,k E Q R,k L K O,k I I B,k I G L,k G G I,k F L O,k M S S,k D Q S,k F F A,k L Q D,k J I D]), ([P I L M,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B S D,k D L M,k D A G,k M K B,k A A J,k J I L,k D L L,k F B A,k F G T,k F M A,k D F I,k I S S,k J B T,k J E O,k J F Q,k J G T,k M S L,k O A G,k O B A,k O B D,k E B E,k B K B,k E D K,k B Q R,k D D K,k J D M,k J G E,k G D M,k E D M,k D D J,k E L S,k F B S,k F G D,k F L E,k I I L,k O B E,k I O K,k I O M,k F D E,k F D O,k I J S,k I R G,k M I M,k D Q D,k G R I,k I A E,k D L O,k D Q A,k F S K,k L E D,k E E B,k E E F,k E E G,k F G L,k I K F,k I K Q,k M S S,k M D Q,k J I D]),
  ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k O B F,k B S D,k D L M,k M K B,k A A J,k J I L,k B S B,k D L L,k J B T,k J E O,k J G T,k J I K,k J I Q,k M S L,k O A G,k O B A,k O B D,k B K D,k E D K,k F A F,k F F A,k F J O,k F M A,k I S A,k J A K,k M Q J,k E D M,k B G I,k B R A,k E A R,k E B R,k I I L,k B Q T,k I A T,k I F K,k O B E,k E G S,k F A A,k E Q R,k I O I,k G B I,k G M F,k G S E,k F B K,k F B Q,k D M S,k D L O,k I J B,k J D F,k L E G,k E D S,k M S S,k F G L,k F S T,k M K I,k E M G,k J F A]), ([P B D G,P D J K,P A B D,P E F J,P M S T,P L M Q,P Q S T,N L M O,P G M T,P G L T],[k A A B,k A A E,k A A K,k A A O,k F S T,k D F J,k A F D,k A A J,k E M G,k D F I,k M S L,k G O B,k J F A,k M J D,k L B F,k M S S,k F T E,k F F R,k K M Q]),
  ([N M Q S,P B E I,P L Q S,P Q S T,N K M O,P E I M,P D E I,P G I K,N G L Q,P I J R,P J R S],[k A A A,k A A B,k A A K,k A A O,k M M B,k B S D,k A A J,k K O S,k B S B,k M S S,k G L R,k M E A,k J S D,k B B E]), ([P I L T,N L M O,P Q S T,P G I L,P J O Q,P E F J,P E F R,P M S T,P A B D,N I L M,N F I J,P G I T,P E F G],[k A A A,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k O B G,k D A T,k D B D,k E M O,k F F A,k B M R,k I O I,k D F J,k F M S,k D A F,k A A J,k E B R,k B O D,k D J M,k F T Q,k M B G,k B D Q,k F B K,k F B M,k D F I,k F B T,k M S L,k I G B,k M K I,k M M Q,k M O A,k F D K,k E E O,k F B Q,k A R A,k O B I,k E D S,k A Q G,k I I T,k I J B,k I J O,k K A S,k I K Q,k M S R,k L J F,k I D G,k E T Q,k I K S,k L E R,k L E S,k L E T,k B J T,k E A L,k E A R,k F G S,k G T J,k E G K,k G B B,k D O E,k O B J,k I O B,k O A D,k K G D,k M K E]),
  ([P G I K,N D L M,N K M Q,P J O Q,P D G I,P E F G],[k A A A,k A A B,k A A D,k K G D,k B S D,k M K E,k B S B,k F B K,k I O D]), ([P I J O,P I M T,P A B D,N F G O,P J O Q,N I M Q,N B D J,N G J O,N D L M,N L M O,N I L S],[k A A K,k K J B,k A A J,k M M Q,k B Q L,k E F I,k F D K,k B Q K,k K L A,k E I O,k F T S,k J Q B]),
  ([P L M Q,N B D G,P E F G,P A B D,N F I J,P J O Q,N L M O,N I L S,P E F R,P G I T,N I L T,P M S T,P M Q S,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k O B G,k M O D,k G J S,k I O B,k I T A,k J I G,k M Q S,k M M G,k M Q J,k E D S,k D F J,k A A J,k M J R,k B D I,k L E Q,k D E L,k M T D,k O A D,k D F I,k M O A,k B D G,k E B Q,k D E K,k F E I,k O B L,k E B I,k F E K,k F B Q,k F J F,k M Q O,k K F Q,k M B F,k M Q Q,k B O E,k M D J,k L J I,k E E B,k A L J,k J M O,k E F F,k O B M,k F E L,k M R M,k J O D,k K G E,k K G F,k A E D,k F D E,k E E L,k K F R,k F T S,k M F E,k K K S,k D R I]), ([N L M Q,N I L T,P G I L,P E F R,P M S T,P E F O,P J O Q,P E F G,N L M O,P Q S T,P G I T,N F I J,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k O B G,k F F A,k F O F,k M K I,k M K G,k M Q J,k F M S,k D L K,k A A J,k M S G,k E I Q,k F B K,k F E L,k O A E,k M S L,k J Q T,k I O D,k M B F,k M R O,k I D G,k F J F,k D I Q,k L E Q,k L G T,k L I A,k M Q Q,k D I O,k D T J,k E B B,k M R M,k M Q L,k A E M,k L J G,k J L S,k K F O,k G G A]),
  ([N I J O,N I L T,P M S T,P E F G,P A B D,N F I J,P J O Q,N L M O,N I L S,P E F R,P G I T,P L M Q,P Q S T,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k F E L,k M J S,k E L L,k F B K,k F M S,k A A J,k D F I,k F S E,k I O F,k I O D,k O B O,k F J F,k M S S,k M Q Q,k M K O,k M R M]), ([N G I K,N L M O,P E F J,P Q S T,P E F R,P E F G,P A B D,N F I J,P J O Q,N I L S,P G I T,N I L T,P M S T,P L M Q,P G I L],[k A A A,k A A B,k A A E,k A A K,k A A O,k O B G,k O B R,k D F J,k A A J,k D F I,k M M Q,k M O A,k M S L,k F J F,k E J M,k E L Q,k F B Q,k M Q Q,k J R D,k F S E,k I O F,k M B F,k I D G,k O B O,k M K M,k L J J,k L E R,k M S S,k M S R,k D T F,k E J G,k M K O,k F F R,k J L T,k J Q F,k G G D,k K O T]),
  ([P I K M,P K M Q,P E F J,P M S T,P L M Q,P Q S T,N L M O,P G I K,P A B D],[k A A A,k A A D,k A A E,k A A K,k A A O,k G I Q,k I J D,k M E A,k B L I,k A A J,k J K K,k E D S,k J E E,k M S L,k F S R,k E F F,k D J O,k E M G,k B R Q,k M J B,k O B I]), ([N M Q S,P G I M,P A B D,P G K L,P M S T,P Q S T,P I J R,N J O R,P E F J,N L M O,P D F I,P L M Q,P G I K],[k A A B,k A A D,k A A E,k A A K,k A A O,k O B G,k B L K,k D F J,k F M S,k A A J,k D F I,k M S L,k M S S,k O B T,k B S F,k E K O,k F E O,k F F R,k J R F,k I F I,k K B K,k I D G,k M S R,k L E R,k B J T,k D T F,k F G S,k J L T,k M L L,k M M B,k G G D,k K Q S,k E D S,k F S M,k F S T,k E M F,k M I S]),
  ([N L M O,P M S T,P A B D,P Q S T,P E F G,N F I J,P E F R,P G I T,P J O Q,P E F J,P G I L,P E F O,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k O B K,k F M A,k F M S,k D A F,k A A J,k E B R,k M Q J,k O B Q,k M S L,k D J O,k D J M,k D B L,k O B R,k O B S,k M M Q,k I O D,k F B M,k F B T,k O D A,k G J S,k J F A,k O A D,k O B O,k E M G,k M K E,k J M L,k F S T,k J O G,k M J A,k J K K,k K J R,k E F I]), ([P D J O,N I K O,P I K M,P A B D,P B D G,N G L M,P M Q S,P Q S T,N A L M,P J O Q,N I M Q],[k J M L,k K L A,k K J R,k J M M,k M J A,k E E O,k F S T,k K D L])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P G I K,P B D G,P A B D,N G L M,P G I L,P M Q S,P Q S T,N A L M,P J O Q,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A B I,k F S D,k B L I,k B S D,k B L J,k A A J,k E L L,k B S B,k B O J,k J D I,k J E E,k M S L,k G D A,k F S M,k D J O,k D J M,k J D D,k M T A,k B T I,k E M F,k E J T,k J E L,k J E A,k M K E,k J D G,k J O G,k O D D,k J K K,k E F F,k E F I,k M M Q,k M R M,k M I Q,k K D M,k F S T]), ([P B D G,P M Q S,P A B D,P G I L,P E F J,N G L M,P Q S T,N A L M,P J O Q,P M S T],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A R,k A B I,k F S E,k O D E,k A F D,k A A J,k E L O,k E L Q,k A B S,k J F Q,k M S L,k J G M,k M O A,k D J O,k B M O,k G G S,k D J M,k B M M,k L A T,k G I T,k F S S,k F F R,k J K K,k K D M,k E F F]),
  ([P J K M,P I M T,P A B D,N I M Q,N B D G,N O Q R,N G K O,N J M S,P E F G,N I K O,N E L M,N D L M,P I K M,P G K T,N I L T,P D G J],[k A A A,k A A K,k A A M,k K G E,k K G F,k L D R,k M Q K,k A A J,k M K R,k E A R,k B R I,k F D E,k K F M,k L D K,k L D J,k L E F,k E I K,k M F E,k F E I,k J Q B,k E E J,k F T S,k K K S]), ([N G I K,N B D G,P A B D,P E F G,N E L M,N D L M,P J O Q,P G I T,P M S T,P M Q S,P Q S T,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k E D T,k B M F,k A A J,k L A M,k J F Q,k D J M,k I J K,k J F E,k M O A,k M T A,k M T D,k B M D,k F B Q,k D D M,k F J F,k B M B,k I O I,k L D I,k F I T,k M Q Q,k M Q S,k B O E,k M Q O,k M D J,k E E B,k O D G,k F K Q,k M R M,k I O J,k F D K]),
  ([P M Q S,N D L M,P Q S T,P J O Q,P E F G,P A B D,N E L M,P G I T,P M S T,P G I L,P E F J,N G L M,N A L M],[k A A A,k A A B,k A A D,k O D F,k B S D,k E D S,k O D I,k B S B,k O B L,k I J B,k O A D]), ([N F G I,P D G I,P L Q S,P Q S T,N M Q S,P F J K,N F J O,N I L S],[k A A B,k A A D,k A A K,k A A R,k O B G,k F B K,k F B M,k A A J,k M M Q,k M O E,k B J T,k D T F,k F B T,k F G S,k J L T,k M M B,k G G D,k K Q S]),
  ([P F G I,P K M Q,P L Q S,P Q S T,N F J O,P E F R,P M S T,P G I T,P E F G,P G I L],[k A A A,k A A B,k A A K,k A A R,k O B G,k I O F,k I O G,k I O I,k B S D,k A A J,k M B F,k M K O,k M M G,k B S B,k M T A,k I O D,k F F R,k F J F,k M Q Q,k L J J,k M R M,k D T F,k E J G,k J L T,k J Q F,k G G D,k K O T]), ([P M S T,P A B D,P Q S T,P J O Q,P E F R,P G I T,P E F G,P G I L,P E F J,N F I J,P E F O,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k O B G,k O D B,k B L J,k A A J,k D L F,k D I T,k B O J,k G J O,k I M S,k I S T,k J E R,k O A I,k D J K,k E B F,k O D J,k J D Q,k D J M,k I D K,k M S S,k J F E,k L I K,k M K O,k M T A,k E D G,k O D L,k F F R,k F B K,k F B M,k K B L,k L B J,k L I O,k I K S,k E A R,k I B J,k M M Q,k M O A,k O D K,k B J T,k F B Q,k E D S,k F G S,k M E A,k F S M,k F S T,k M L L,k E M F,k M I S]),
  ([P F J K,N I K M,P Q S T,P E F J,P J O Q,P E F I,N M S T,P A B D,P B D G,P I J O,N J K M,N D G K,P D E I],[k A A B,k A A K,k A A O,k A A R,k M K E,k I Q B,k I Q E,k L B F,k L B J,k A F D,k A A J,k A L G,k A I M,k M S R,k M T A,k A L B,k G O L,k E M F,k F E O,k F O B,k F S T,k L I K,k B R D,k L I F,k D K L,k M I T,k F G R,k M L R]), ([P F J K,N J K M,P Q S T,P E F J,P J O Q,P E F I,N M S T,P A B D,P B D G,P I J O,P G I K,N D G K,P D E I],[k A A B,k F Q K,k O D O,k L B F,k L B J,k M G J,k A L G,k F S S,k A L B]),
  ([P K M O,P Q S T],[k A A A,k A A B,k A A I,k A A K,k A A R,k M K B,k A A J,k D F I,k M T A,k O A I,k J F E,k D K A,k D J T]), ([P K M Q,P B D G,P E F G,N I L M,P J K M,P L Q S,P Q S T],[k A A A,k A A K,k A A O,k G J E,k I L B,k M K O,k A A J,k J D Q,k J F Q,k M B I,k E M D,k F D E,k J K L,k K A I,k D L O]),
  ([P D E F,P B D G,P E F G,N I L M,P J K M,P E F J],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k K A F,k M J Q,k A A J,k A G E,k G J T,k J F Q,k G K K,k K A I,k F D E,k M B I,k G K A,k G R E,k M O A,k F B Q]), ([P G I L,P M Q S,P Q S T,P B D G,P E F J,P A B D,P J O Q,N I L M,P E F R,P E F G,N F I J,P E F O],[k A A D,k A A E,k A A K,k A A O,k D L D,k F S E,k A A J,k D L A,k E L L,k M S L,k O D M,k M K I,k M I O,k G J S,k O D F]),
  ([P B D G,P J O Q,N I L M,P Q S T,P E F J,P J K M,P E F G,N F I J,P L Q S],[k A A A,k A A K,k A A O,k A A R,k O D T,k O D S,k A A J,k D L O,k E A J,k E A K,k J F Q,k M S S,k O E A,k F J O,k M B I,k G J O,k E M D,k J O I,k J K L]), ([N I L S,P G O Q,P A B D,P F G J,N D I J,N A L M,N F G O,N B D G,P M Q R,N G I L],[k A A G,k A A K,k M O F,k A A J,k M F A,k E E J,k E I O,k K K S,k J Q B,k J M M])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N F G O,N J M Q,N B D G,N I L M,N K M S,P J K M,P L S T,N G M O,P E F G,N G I L],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k F J O,k M B I,k A A J,k M T F,k E B Q,k G J O,k I M S,k I S T,k J F Q,k F E I,k K G F,k L D R,k B Q A,k F D E,k E A R,k B O T,k K A I,k K F R,k E E F,k D L O,k F L L,k O E D,k I B J,k L D B,k D S S,k J K J,k G F Q,k K E F,k K E I,k M F I,k E F F,k E E J,k J M O,k K L I]), ([P F G O,P D E I,P L S T,P E F G,N E I K],[k A A I,k A A K,k A A O,k L E F,k L E J,k A A J,k I B J,k M O A]),
  ([N D I L,P A B D,P Q S T,P L Q S,P G O Q,N B D G,P D F G,N I L M,P D G K,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A O,k O D R,k D K A,k K E F,k K E I,k B S D,k J F B,k A A J,k D J T,k F D O,k J G I,k J F Q,k J F E,k K D B,k E F F,k F M E,k M F G,k E E J,k K K G,k K L F,k G J K,k J M E]), ([N G I L,N B D G,P J K M,N I L M,P E F G,P Q S T,P L Q S,P I K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k F J O,k M B I,k D K A,k B S E,k A A J,k D J T,k I M S,k I S T,k J F Q,k J G J,k J F E,k K G F,k L D R,k B Q A,k F D E,k M T D,k E A R,k B O T,k B Q G,k K A I,k K F M,k E E F,k D L O,k O E F,k E B Q,k F E I,k O E G,k I M I,k M K O,k M S S,k D L D,k J G L,k D L A,k O E E,k J F M]),
  ([P F G J,N E L M,P M Q S,P Q S T,P G O Q,P J K M,N F G O,N B D G,P E F G,P G I L,P A B D,N F I J],[k A A A,k A A E,k A A G,k A A K,k A A O,k D L D,k L D J,k B D Q,k B S I,k A A J,k D L A,k I O I,k J G L,k M S L,k M Q O,k M Q S,k F L L,k M F E,k D S T,k E E J,k E I O,k J L S,k K K S,k G G A,k K G F,k K M A,k J Q B,k G J Q,k J M M]), ([P B D I,P D G O,P Q S T,P G O Q,P M Q S,P A B D,P D I L,N A L M],[k F T Q,k J M M,k M Q S,k K K S]),
  ([N B D I,N D I J,P E F G,P J O Q,P I K M,P D G I,N F G J,P M Q S,P Q S T,N I L S,N I L M,N E L M],[k A A K,k A A O,k A A R,k A A S,k E E L,k A A J,k E B L,k M K I,k M M Q,k M O A,k M O E,k I O B,k F D K,k E E T,k K G D,k I M L,k F B Q,k M D J,k K F Q]), ([P B D I,N E L M,N B D G,P J O Q,P E F G,P J K M,P G J K,N I K O,P M Q S,P Q S T,P D G K,P D I L,P A B D],[k A A A,k A A E,k A A K,k A A O,k L D Q,k A G Q,k F T Q,k M J Q,k A A J,k E A L,k M Q S,k F T I,k M S L,k A Q E,k G A J,k E S Q,k K G E,k K F K,k E E B,k M D J]),
  ([N E L M,P D G K,N I L M,P G I L,P M Q S,P Q S T,P J K M,P E F G,P I K M,N I L S,N B D G,P J O Q,P A B D,P A F J,P G O Q,N F G O,N F I J],[k A A A,k A A D,k A A E,k A A K,k A A O,k O E J,k B S E,k E D S,k A A J,k J G L,k A Q J,k I K K,k J F Q,k M O A,k M S L,k F D J,k A Q I,k F D E,k B O M,k O E M,k L D K,k O E L,k E I K,k K G F,k G A J,k I O B,k J S F,k M K I,k F B K]), ([P E L M,P M S T,P B F I,N I L M],[k A A E,k A A K,k A A O,k A A R,k A A J,k I S T,k M S L,k F F A,k I D G,k J Q T]),
  ([N F G O,P A B D,P G I L,P M Q S,P Q S T,P J K M,P E F G,P I K M,N I L S,N B D G,P J O Q,N E L M,P A F J,P D G K,N I L M,N F I J,N O Q R],[k O E O,k F E I]), ([P F G O,P D E I,P I K M,P E F G,N I K O,N E L M],[k A A K,k A A R,k L E F,k L E Q,k A A J,k K F M,k I M S]),
  ([N D G K,N I K O,N B D G],[k A A D,k E E F,k E D S,k B M B,k A Q F,k B M D]), ([P L Q S,P I K M,P Q S T,N I L M,P E F G,P J K M,P A F J,N F I J,P B F I,P E F J,N F J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k D K A,k A A J,k D J T,k J F E,k M T D,k F G L,k O E B,k E D S,k O E I,k I J J,k I J K,k M K O,k M O A,k M S S,k O E T,k D L D,k D L A,k O E Q,k L D R,k E A R,k O E S,k O E R,k A B J,k D L O,k D O Q,k G R E,k F B K,k F B Q,k M K I,k J T J,k G R B]),
  ([N F J K,P Q S T,P E F G,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k O D R,k B G F,k A A J,k F F R,k B G G,k F E O,k J F Q,k M S L,k B J G,k D T E,k E J B,k E R I,k A J I,k A T J,k O F A,k D J F,k D J G,k M S R,k O A I,k M S S,k I R S,k M K M,k F A F,k F F A,k F J O,k E A R,k B B S,k G S B,k I O F,k I B K,k D L O,k F B K,k M O K,k M O O,k M O M,k F B Q,k F G Q,k O B T,k M T R]), ([P J K M,P K M Q,P I K M,N I K O,N I L M,P F J K,N E L M],[k A A A,k A A K,k A A S,k I Q G,k L K F,k J A L,k M K O,k E A E,k E B R,k G S B,k I F L,k E Q R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D E F,P K M Q,N I L M,P D G K,P Q S T,P E F G,P F G I,P G K L],[k A A K,k A A R,k O D R,k G R E,k G R L,k A A J,k F J O,k F D O,k O A I,k K E F,k M D E,k I M I]), ([N G I L,N F G J,N M Q S,P J O Q,N I L Q,P G J M],[k A A K,k M D D,k M D B,k A A J,k F D K,k M R R]),
  ([N M Q S,P A B D,P D G K,P Q S T,N I K O,P I K M,N I L M,P E F G,N E L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k O B G,k O D R,k O F B,k B S E,k D K Q,k E B F,k A A J,k D K E,k J G J,k M S S,k B T L,k O F D,k F K Q,k B O K,k I O J,k B O J,k E B L,k F D I,k F S M,k E D S,k I J D,k F B Q,k O F E,k E A E,k I Q B,k L B J,k M S R,k I D K,k I S K,k L I I,k L I Q,k L E G,k F G L,k O F F,k I D S,k M Q R,k M R O,k B J T,k D T F,k F D K,k F G S,k J L T,k L E I,k G G D,k E A L,k K R B,k K R D,k E E D,k E T L,k M F J,k K O R]), ([P F G I,P B F I,P I K M,P E F J,N K M O,N I K O,N E L M,N I M Q,N J K M,P M S T,P E F G,P G I L],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k F F R,k F K Q,k L D I,k I O I,k E B F,k A A J,k I Q E,k I O J,k M Q Q,k M S L,k M T D,k M R M,k D J O,k F D K,k D J M,k M D J,k F G L,k L E G,k L E M,k L E R,k G J O,k I M S,k K F M,k J O L,k D O I,k J J F,k G D S,k J M S,k L J O,k E B E]),
  ([N D E F,P D G I,P F J K,P M S T,P I K M,N E L M,N I K O,N K M O,P E F G,P G I L,N K M Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k D L O,k E A D,k E A E,k A A J,k L D L,k L D M,k M S L,k E I R,k F Q F,k D J O,k D J M,k I J K,k M O F,k O F I,k F B K,k F B Q,k M M Q,k K G D,k G A J,k I M S,k J S J,k L E R,k E J G]), ([P G I L,P M S T,P E F G,P I K M,N E L M,N I K O,P F J K,N K M O,N K M Q,P D G K,P A B D],[k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k B L J,k B T B,k A A J,k B O J,k M S L,k A Q R,k F S M,k I K Q,k E D S,k O F J,k A K A,k G R E,k G S L,k F B Q,k G T J,k K G D,k E G K,k G A J,k G G A,k I M S,k E T Q,k F E A,k J L J,k J R O,k D M S]),
  ([P B D I,N B D G,N G I L,P Q S T,P M Q S,P A B D,N A L M,P G O Q,P D I L],[k A A K,k F T O,k O E K,k A A J,k E E J,k M F A]), ([P D E F,P A B D,P E F G,N I K O,P Q S T,P I K M,N I L M,P D G K,N E L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A K A,k O D R,k O F B,k O F G,k B S E,k A A J,k G S L,k D L D,k J G R,k B S M,k I K K,k A S S,k D L A,k D G J,k B A F,k E T F,k O F K,k E A R,k B O J,k E S R,k F B R,k F J O,k O E S,k F S M,k G R L,k G J O,k I M S,k J I M,k F D O,k F E I,k K E F,k K F L,k O F L,k E G M,k E E O,k J O O,k J O B,k D M S,k J J L]),
  ([P F J O,N A L M,P D E L,P L S T,P B F I,N F G J,P F G I,P I K M,N D L M,P E F J,N K M O,N I K O],[k A A K,k A A O,k L E M,k L E G,k A A J,k K F M,k J O L,k D O I,k J J F,k G D S,k J M S,k L J O,k E B E]), ([P A B D,P I K M,N I K O,P Q S T,P D G K,P E F G,N E L M,N I L M],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k B T J,k O F B,k O F G,k O F M,k E B F,k A A J,k D L D,k J G R,k E A D,k E A E,k M S L,k D L A,k L D L,k I Q E,k L B J,k L D M,k D J G,k D J O,k O F K,k E I R,k M T D,k A L F,k F K Q,k I S K,k D J M,k F B R,k F J O,k B O K,k I O J,k G J O,k I M S,k B O J,k O F O,k F S M,k B F G,k F G L,k F E I,k M D D,k O F L,k F D K,k E E O,k M R M,k I L R]),
  ([N B D I,N A B D,P Q S T,P I K M,P G J K,N I K O,P E F G,P B E F],[k A A B,k A A D,k A A E,k A A K,k A A O,k D M K,k J O O,k B T B,k A A J,k A Q B,k F B Q,k M S L,k A Q D,k G E R,k I J D,k K G D,k A B F,k M S S,k D O Q,k D L D,k J S K,k D L A,k G L M]), ([P I K M,P D G K,N I K O,P Q S T,P E F G,N E L M,N I L M],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k B T J,k O F B,k O F Q,k B S E,k A A J,k A B B,k D L O,k D M B,k B S M,k J B L,k M S L,k G S L,k I G J,k K D E,k A S S,k D M S,k M S R,k E T E,k E T F,k O F R,k B O J,k A G Q,k G M A,k G L R,k F D O,k K R D,k M S S,k D L D,k D L A,k G L M,k I K I,k K G B,k M R M,k E R R,k K I D,k K J A,k J T G,k G Q S]),
  ([P B D I,N I K M,P D G K,P E F G,N K M O,N J O R,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k E M K,k F E O,k F J F,k B S D,k A A J,k A F Q,k B L G,k B S B,k M S L,k G O T,k B O K,k F T I,k B O J,k D L O,k G R L,k G R S,k F D O,k D S A,k J I R,k G J T,k G K F,k J T F,k D R E,k F O E,k J L E,k G D G]), ([N A B D,P D L M,P Q S T,P I J R,P L Q S,N B D I,P A I K],[k A A A,k A A B,k A A E,k A A K,k A A O,k D K A,k A E Q,k A A J,k D J T,k J L D,k M S L,k G L R,k D J L,k G L M,k A S E,k D L A,k L A O]),
  ([P D L M,N F I J,P F I K,P E F G,P G I K,P E I K,P F J K,P D G K,P Q S T,N B D I,P A I K,N E L M,P G J O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k B L I,k B S D,k A A J,k E B R,k B O K,k B S B,k I K K,k I M S,k M S L,k B O J,k B B D,k I F I,k I O D,k L E S,k M S R,k F B K,k F B M,k B A F,k E A L,k D K A,k O G A,k E A R,k G T J,k D J T,k F S M,k G A J,k G D J,k E G K,k I B J,k E D S,k J S D,k J S J,k J S B,k M M Q,k G E O,k D O E,k E J G,k J J A,k L E D,k E G A,k D Q A,k G R S]), ([N E F J,N B E I,N A D G,N F I J,P E F G,P F I K],[k A A A,k A A B,k A A K,k A T I,k B S D,k E A E,k D O E,k B S B,k J J A,k G R S,k E G A])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N B D L,N A D G,P L S T,P B F G,N D L M,N K M O,N G K O,P D E L,N F I J,P E F G,P F I K,N J O R,P E I K,P F J K,P G K L],[k A A A,k A A B,k A A K,k A A O,k A A R,k E F K,k J S G,k B S D,k J S J,k A A J,k F D O,k B S B,k E J G,k G J O,k J S D,k J S I,k O G D,k D O L,k L E D,k L E M,k K F L,k J I S,k G D S,k J M S,k L J O,k E B E]), ([P A B E,P E K M,N E L Q,N F G I,N F I J,N I K M,N O Q S,N D L S,N A L M,P G I K,P B E L,P L S T,P E G K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k J M R,k G B O,k B A I,k B S D,k E I I,k D L G,k A A J,k A F J,k A I L,k B A T,k B S B,k L A F,k L J O,k A F D,k E G K,k L I R,k E B E,k E D S,k G T J,k M S R,k J M S,k K T D,k A S K,k J I S,k M L O,k D O L,k F D B,k J T O,k K Q T,k F F M]),
  ([P F J O,N B E F,N D L Q,P A B D,N F G I,N I K M,N D L S,N F I J,P D G I,N E L Q,N O Q S,P B E L,P L S T,P E F J,N K M O,N G K O,N E L M],[k A A B,k A A G,k A A K,k A A O,k A A R,k F B O,k F E O,k L E M,k L E D,k L E R,k D L G,k A A J,k B G E,k G J O,k L A F,k G G L,k O G F,k A B Q,k D O L,k J Q E,k A L L,k K T D,k A L K,k M L O,k J M Q,k F D B,k J T O,k K Q T,k F F M]), ([N F J O,P D G I,P Q S T,N I K M,P F J K,N F G I,N K L T,P L Q S,N I L S],[k A A D,k A A M,k O D K,k F B K,k O A F,k O A D,k F G M,k M K E]),
  ([P E F J,N D L Q,P A B D,N F G I,N I K M,N D L S,N F I J,P D G I,N E L Q,N O Q S,P B E L,P L S T,P F J O,N K M O,N G K O,N E L M,P F J K],[k A A B,k O G G,k G M K]), ([P A B D,N I K M,P Q S T,P D G K,P E F G,N E L M,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O D R,k B I T,k B S D,k E B F,k A A J,k D T O,k E M K,k F A A,k F E O,k F J F,k B I S,k B S B,k I K K,k B L G,k B G M,k B L S,k F T I,k I O D,k B R B,k I O J,k B L R,k E I I,k F B K,k B D R,k F S M,k E B R,k E D S,k E E I,k I F I,k I F J,k I F K,k G E O,k M S R,k M T D,k O A F,k D K A,k I D K,k D J T,k I G B,k M M Q,k O G I,k F D K,k O G B,k O G E,k A F K,k G A L,k G A O,k L A F,k O G J,k E A E,k O G D,k G R L,k G R S,k F D O,k A Q S,k K T T,k M L O,k E R D,k K I T,k K Q J,k G J O,k F A L,k J M Q,k J T M]),
  ([P D G K,N I K O,P Q S T,N E L M,P E F G,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A S,k O D R,k O F B,k O F S,k B S D,k F E O,k F J F,k O G K,k B S B,k B L G,k D L O,k D M A,k B L S,k I O D,k G R S,k I F F,k B L R,k F B K,k D S A,k G R L,k J I R,k F D O,k G K B,k G K E,k A Q B,k M K T,k D M K,k O F T]), ([N A B D,N D G K,P Q S T,P E F G,P B D G,P F J K,N D I J],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k D M K,k D L O,k A A J,k D M B,k D M F,k G S L,k I G J,k I G K,k K B L,k K D E,k M S R,k M T D,k A G J,k D K A,k G L R,k D J T,k K Q K,k G K J,k G L B,k M G S,k K G G,k K G M,k E S L,k D S D,k E R R,k K J G,k M M Q,k M R O,k F B K,k M E S,k G G E]),
  ([N F J O,N J K M,N D G J,N G I L,P G K M,P A B D,P B D I,P F J K,N O Q S],[k A A B,k A A I,k A A K,k A A S,k F G M,k M B L,k A A J,k E D G,k E O I,k K D E,k G A E,k F T M,k F T O,k A G G,k M D D,k M E R,k E K G,k M R M]), ([N I L S,N D I M,P F O Q,N J K M,N F G R,P G K M,N G I L,P L Q S],[k A A G,k A A K,k A A S,k D B I,k A A J,k M D E,k M F A,k F Q F,k B G D,k M O F,k E D R,k K K O]),
  ([P F G I,N I K O,P E F G,N I L M,P Q S T,N E L M],[k A A A,k A A B,k A A G,k A A K,k A A R,k A A S,k O B G,k O D R,k O F B,k L D I,k O G L,k A A J,k B T I,k B I T,k E M F,k O E T,k B M T,k E J T,k E L T,k F K E,k B I S,k L D K,k A F F,k B M B,k A G B,k B E R,k B F O,k K G I,k G K K,k A Q O,k B F M,k B A Q,k O G M,k E D K,k E B E,k F S E,k F S I,k A K T,k F J O,k M B I,k F K O,k G J O,k J I M,k J I O,k O A I,k G A B,k J M M,k O G O,k L E D,k E A E,k K G G,k K R L,k E S L,k O G Q,k F T O,k K B Q,k K E E,k E S A]), ([P I L S,N I K O,N K M O,N I L M,P F J K,P D E L,P D F I,P B D G,P A B D,P G I L],[k A A A,k A A B,k A A K,k A A R,k A A S,k B M O,k B I T,k B S D,k A A J,k B M M,k B I S,k B S B,k F S S,k A L B,k K B K,k L B F,k B I A,k E Q R,k E A E,k B G T,k G S D,k K B G,k E D K,k F F A,k E S A,k J E R,k K D K]),
  ([N K M Q,N F I M,P A B D,P G I M,P D E F,P E F I,P B D G,N I L S,N D I M,P F O Q,P Q S T,N J K M],[k A A G,k A A K,k A A S,k F Q F,k F Q I,k A A J,k J D S,k D L A,k K K O,k E D R,k L S M,k L S O,k K B F,k M I R,k F S T]), ([P L M O,N J K M,P D E F,P F K L,P L Q S,P B D G,P G I K,P I K M,P A B D,P G I M,P E F I,N I L S,P F O Q,P Q S T,P D F K,P B D I],[k A A K,k A A R,k O D R,k A A J,k G J O,k I M S,k J E R,k J M M,k K F G,k O G T,k M E A,k F S R,k K B G,k K D K,k E S A]),
  ([N J K M,P F O Q,P A B D,P B D I,P G I M,P D E F,P E F I,P B D G,N I L S,P Q S T,P G I K,P I K M,P L Q S,N I L M,P F K L,P D F K],[k A A E,k A A G,k A A K,k A A O,k A A S,k O I A,k A A J,k E K R,k E M O,k M S L,k A G M,k J M B,k G A J,k G J B,k K F G,k M E A,k F Q F,k O G T,k F T R,k J M M,k L S O,k G J Q,k E D R,k K L R]), ([P B D I,N F L Q,P A B D,P G I M,P E F I,P D E F,P B D G,N I L M,P F J K,P Q S T,N I L S,P G I K,P I K M,P L Q S,P D F K,N I K O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k F T J,k A O F,k B I T,k M M G,k A A J,k K G Q,k B I S,k M T D,k M S L,k E S L,k O I B,k K E I,k L K F,k L R F,k A G Q,k K B F,k M S S,k G A J,k F S T,k D L D,k J E A,k K F G,k M J A,k D L A,k F F K,k M I R,k L S O,k E D R,k K J O,k K L R,k J M L,k G J Q])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P J K M,N F L Q,P B D G,P A B D,N O Q R,N D G K,P D E F,P E F I,P G I M,N I L M,P F J K,P Q S T],[k A A E,k A A G,k A A K,k A A O,k A A S,k A K D,k F S F,k L K F,k L R F,k A A J,k A K O,k K B F,k M S L,k M S S,k A S M,k A G J,k F S S,k F S T,k D L D,k G A J,k M G S,k M J A,k D L A,k K F F,k K F G,k K G G,k M I R,k F E G,k E S L,k L S O,k E D R,k K J O,k K L R,k J M L,k G J Q]), ([P A L M,P M S T,P E F I,P D E F,P G I M,P F O Q,P A B D,P B D G,N I L M,P M Q R],[k A A E,k A A G,k A A K,k A A O,k A A S,k A B I,k G J Q,k A A J,k A B G,k F F B,k M S L,k K B F,k A E E,k F S T,k G G A,k M I R,k K F G,k K L R,k L S O,k E D R]),
  ([P F O R,P M S T,P A B D,P G I M,P B D G,P D E F,P E F I,N F I M,N I L S],[k A A K,k A A J,k L S M,k L S O,k K B F,k M I R,k F S T]), ([N D G L,P D I K,N I L M,P I K M,P D E F,P E F I],[k A A K,k A A R,k K D L,k K B F,k A A J,k F F A,k J E R]),
  ([P L Q S,P E F I,P Q S T,P G I M,P D E F,P A B D,N I L S,N I L M,N D G K,P G I K,P I K M,P F J K,N I K O,P D F K,P D F L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k O E T,k I I Q,k M M G,k A A J,k O I D,k M T D,k M S L,k E E O,k O I E,k O I I,k A G J,k F S R,k F S S,k G A J,k M E A,k M G J,k M G S,k K F G,k F Q F,k F Q K,k K G G,k M I B,k O I G,k E S L,k E D R,k O I F,k K J O,k J M L]), ([N F I K,P D E F,N I L M,P Q S T,P G I M,P A B D,N I L S,N D G K,P G I K,P F J K,N I K O],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k O D R,k B I A,k E Q R,k A A J,k F E O,k B G T,k B I I,k E D K,k E D M,k O I J,k M S R,k O A I,k M K M,k F F A,k G S B]),
  ([P D E F,N D G K,P Q S T,P D F I,P A B D,N I L M,P G I M,N I L S,P G I K,P F J K,N I K O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k O D R,k A Q F,k O E T,k O I K,k B S D,k A A J,k B T I,k E M F,k D R E,k K A M,k B S B,k M S L,k E R A,k I F I,k K B K,k M S R,k A E E,k A G J,k F S S,k F S T,k G G D,k G A J,k M G S,k K Q I,k K F T,k K G L,k E R D,k M L O,k M M D,k M I S,k D L D,k D L A]), ([N I K O,N E L M,N I L M,P E F G,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k O B G,k O D R,k O F B,k O G L,k O G R,k B S D,k E B F,k A A J,k B T I,k E M F,k O E T,k B D S,k F B K,k F B M,k F B Q,k F B R,k B S B,k M S L,k F B T,k A F D,k A F F,k B D R,k A Q F,k G M O,k E B R,k A Q D,k K A G,k D S K,k A Q B,k B A F,k O G M,k E A R,k O G S,k M M G,k M M Q,k O I L,k M T D,k A K E,k E A E,k E A J,k E A K,k I Q B,k L B F,k L D M,k M S R,k A L B,k G I A,k A G J,k F S S,k F S T,k G A J,k M G S,k K F L,k L E D,k B J T,k F G L,k F G S,k O D Q,k O E A,k M I S,k F Q G,k M L L,k M E A]),
  ([N D I L,P D E F,P F K L,N K M O,P D F K,N I L M],[k K B Q,k K E E,k E S A]), ([P B D G,N G L M,N K M O,P D F K,N G I K,P D E F,N B D L,N A D I,P A B D],[k A G J,k J J J,k K D K,k K A J,k E S A]),
  ([P I K O,P Q S T,P E F G,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k O D R,k O F B,k A A J,k B I T,k I L S,k I S G,k J A T,k J D I,k M O A,k M O O,k B I S,k A R B,k E A S,k E B S,k D B T,k I G I,k D B S,k L Q J,k M S R,k D K A,k D J T,k I B J,k I G B,k F A F,k L B J,k E Q S,k I M S,k J E R,k A S S,k E A E,k E A L,k G S K,k K A O,k L T O,k F D O,k E D K,k K F L,k O I O,k A R S,k G F Q,k G L B,k I M I,k A R R,k D M K,k G A O,k O I Q,k E D S,k I J K,k E S R,k F B R,k M D F,k J O O,k E G M,k D M S,k J J L]), ([P D E F,N I K O,P F I L,P Q S T,P E L M,P D I L,P E F G,P G J L,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k G R K,k B S D,k G S L,k A A J,k B D R,k B S B,k M S L,k A T I,k E B R,k E A R,k I F S,k A L E,k I D G,k D L A,k F O J,k B D K,k I D K,k M S R,k I F I,k M K M,k E Q R,k G S B]),
  ([P D E L,P E L M,P Q S T,P L Q S],[k A A E,k A A K,k A A O,k I D K,k A A J,k B D K,k M S L,k F R L,k I D G,k D L A]), ([P Q S T,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k O F B,k O I R,k B S D,k A A J,k O I M,k B S B,k I S T,k E M O,k F F A,k F J O,k B L J,k O I S,k E A D,k E A E,k I O Q,k I Q B,k E B R,k M S R,k O I T,k J Q T,k K A Q,k E I R]),
  ([N D E L,P D F I,N I L M],[k A A A,k A A B,k A A K,k A A O,k A A R,k B S D,k E B F,k A A J,k B S B,k B B K,k I S T,k K A Q,k B B M,k F F A,k A L G,k J Q T,k E A S,k E I R,k I S G]), ([P F J K,P B F G,N A D E,P I L S,P G I L,N F J O,N G I K,P E F J,N D I K,N B D I],[k L A T,k J Q R,k G T M,k D O M,k J I S])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D G I,N E G I,P E F O,P I K O,P K O T,P L M Q,N L S T,P G I M,P M Q S],[k A A G,k A A M,k A A O,k I J L,k J G S,k M L J,k O A R,k F I R,k M Q D,k L F K,k I J Q]), ([N L M O,N I L Q,P A B D,P E F O,P I K O,N L S T,P D G S,N A D E,P E F J,N B D I,N F I J,P E F G,N I L M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k F J O,k F O G,k O I R,k M J R,k D F J,k D A F,k A A J,k M K J,k M L E,k M L G,k E B R,k D F I,k D K I,k I L S,k J D I,k M O A,k O J B,k B M O,k I O G,k I D F,k B M M,k B D Q,k E I I,k F B T,k L E R,k F D E,k O J D,k F F R,k F G A,k L D Q,k M K O,k D Q D,k F S A,k G T M,k O J E,k E D S,k F S S,k F T F,k E M G,k B R M,k J E S,k M J M,k F R T]),
  ([N D G I,P D G L,P I L S,P A B D,P D I L],[k A A D,k K R M,k E D S,k B M M,k F S S]), ([N E G I,N K M Q,P L M Q,N L S T,N B D I,P E F O,P E F K,P J K M,P I K O,P K O T,P D G I],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k B S I,k A A J,k J G S,k G Q R,k J F Q,k J G J,k M S S,k A J M,k O J E,k A G K,k E S T,k L B R,k L B S,k E F G,k I M J,k F I E,k E I B,k I M Q,k O A R,k J S R,k F I R,k L G M]),
  ([P G J K,P E G I,P I L S,P J K M,N E L M,N I L M],[k A A K,k L D Q,k M B I,k E A L,k G T M]), ([N F J K,N G L M,N I L M,P E F O,P E F K,P I K O,P A B D,P D I L,P F I L,P E F G,N I L Q,N F I J],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k A A J,k J G S,k M K J,k M K Q,k M L E,k M L G,k E B R,k D K J,k G Q R,k I L S,k I Q M,k M O A,k E J B,k F G A,k O J B,k D K I,k A J M,k A R B,k F T O,k I G B,k A J I,k I D J,k I D F,k A G K,k E E M,k G B S,k E F F,k J G M,k D O O,k F F R,k K D M,k M K O,k O J G,k O J I,k O J J,k F D E,k J Q B,k A J E,k D O K,k L D K,k L I E,k F M G,k F M R,k O A R]),
  ([N B F G,P J O R,N I L R,P I L S,P E F G,N F G J],[k A A D,k E I J,k E I I,k M E B,k I O G]), ([N F J O,P F J K,P I L S,N A D E,N G I K,P E F J,N D I K,N B D I,N I L R,P E F G,N F G J,P F I L,N O R T],[k A A I,k J Q R,k F G Q,k D O M,k O J L,k G B S,k O J D,k A I T,k E J R]),
  ([N I L Q,N A D E,P E F K,P E F J,N I L R,P E F G,P F I L,N I L M,P E F O,P I K O,P A B D,P D I L,N F I J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O J A,k A A J,k J G S,k M K J,k M L E,k M L G,k E B R,k D K J,k I L S,k I Q M,k J D I,k M O A,k O J B,k D K I,k A R B,k E D K,k F T O,k I G B,k K R S,k I D J,k I D F,k E E K,k E E M,k O J F,k J G J,k J G M,k J E R,k O A Q,k O J K,k J Q R,k L A T,k L D M,k E J E,k F K Q,k L I J,k I O J,k F R E,k O J M,k L E M,k L I K,k F R F,k O A R,k F Q F,k I D A,k I I A,k E J I,k J K Q,k D O I,k J Q D,k F D O,k I R M,k M D E,k D Q E,k G T M]), ([P F I L,P I K O,P A B D,P E F G,N I L M,P E F J,P E F K,P E F O,P E F L,P E F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k O I R,k A T M,k I O Q,k B T D,k A A J,k M L E,k E B R,k D K J,k I S G,k J F Q,k M O A,k M O O,k M S Q,k A O B,k D K I,k E A S,k D J Q,k A O A,k G D K,k I B I,k O J O,k I B G,k K M D,k F R R,k O A I,k O A M,k I Q B,k D A F,k F J O,k F G A,k B M O,k I O F,k M Q A,k B O F,k F B T,k F T D,k I J M,k E D S]),
  ([N D G L,P J K M,N O Q R,P E F O,P L M Q,P D E L,P L Q S,P G I L,P I L S,P A B D,N B I J,N G L M,P D F K],[k A A A,k A A D,k A A K,k A A O,k A L B,k K D M,k A A J,k L B T,k J F Q,k B D B,k E F F,k B D A,k A G K,k J K K,k E B E,k F T O,k G I S,k G I T,k K D I,k A L F,k M K O,k L G A,k F B D,k F I R,k O A R]), ([N F J K,P G I L,P E F K,P I K O,P L Q S,P E F O,P A B D,P D E L,N G L M,P G J K,N I L M,N K M O],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k F F R,k A A J,k J G S,k M K J,k M L E,k D K J,k G Q R,k I Q M,k J E E,k M O A,k D K I,k A J M,k E D K,k F G A,k I D F,k O J R,k O J J,k A Q I,k F T O,k O J G,k I J J,k I J K,k M K O,k O J I]),
  ([P G I L,N F I L,P I K O,P E F J,P A B D,P E F K,P E F O,N I L M,N F I J,P E F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B E F,k E I S,k E L G,k F F A,k F F B,k B L J,k L K S,k A A J,k J G S,k B E G,k O J B,k B F B,k I L S,k I S G,k I S T,k J D I,k J E R,k J F Q,k M O A,k O A I,k A J B,k B E A,k E A S,k F B O,k F D E,k J G M,k F D O,k O J S,k L A T,k L B J,k L D M,k G T M,k I R B,k I R D,k A L F,k G D K,k E A M,k F F G,k F T O,k I D J,k O J D,k L I M,k L I K,k F Q F,k F R F,k O A R]), ([P F J K,N I L Q,N D L M,N D I K,N B D I,P E F O,N G I L,N K M Q,P E F J,N E L Q,N O Q R,P L M Q,P E F G,P D E I,P I L S,N F I L,N E L M],[k A A B,k A A G,k A A M,k J Q R,k E J S,k L I I,k L D M,k L B J,k M D F,k A G B,k F K R,k F Q F,k G D K,k I B J,k E E F,k I O J,k O A R,k F I R,k F Q L,k F R F,k I K L,k L I K,k M D D,k L F O,k D O M,k E I J,k J Q M,k J I S,k E G L,k G T T]),
  ([N I L Q,N B D I,P E F G,N K M Q,N I L M,P E F O,N G I L,P E F J,N F I L,P D E L,P I K O],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k F J O,k F J Q,k F J S,k F K A,k A A J,k D G I,k D G J,k J G S,k M D F,k M K Q,k I D D,k I D J,k G Q R,k I L S,k I M S,k I S G,k M O A,k M D G,k A J M,k A R B,k E A S,k A G K,k O K A,k E F F,k E J B,k F F R,k M B I,k F D E,k J Q B,k E I K,k E I M,k L D K,k L I B,k L D B,k F M G,k G D K,k I B J,k D J M,k O A R,k F M I,k F I R,k F M J,k F M R,k I M O,k L I E,k L G J,k D O K,k I B Q,k J J S]), ([P D I L,N K M Q,N I L M,P E F K,P E F G,P E F O,N G I L,P E F J,N F I L,P D E L,P I K O,P A B D],[k A A E,k A A G,k A A K,k A A O,k O J A,k F J R,k D F K,k A A J,k F R R,k I S G,k M O A,k E A S,k F T O,k O K B,k I B G,k I M G,k L D E,k D J D,k F I E])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N K M Q,N G I L,P E F O,P A B D,N I L M,P E F J,P E F G,P D E L,P E F K,N F I L,P I K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k F J Q,k O J A,k O K D,k A A J,k D G I,k J G S,k M K F,k A L F,k G J G,k J F Q,k B S E,k L B J,k L D E,k L E J,k A E R,k F F R,k F I E,k F E I,k L D G,k M B I,k J G K,k E A T,k B Q A,k E M D,k K D T,k B O T,k J K L,k L G M,k L G O,k E E F,k F I R,k F I S,k E A Q,k K E F,k O A R,k E T L,k J F E,k K B S,k M F F]), ([P M Q R,P D G I,P E F O,P A B D,N J L M,N K L Q,P D E L,N O Q R,P I L S,N F M O,P L M Q,N D I K,N E I K,P E F G,P E F J,P K M Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k D I A,k J F I,k I S R,k J E J,k J G O,k M T B,k D G S,k E B D,k L D A,k I Q E,k J F E,k J F R,k E J A,k O A R,k F I R,k L G J,k L G Q,k I B M,k G D L,k J J S,k D O J,k J O Q,k B E O,k F D D,k F D M,k I R F,k M F O,k D Q D,k F S J,k I A D,k E E E,k L F O,k I K L]),
  ([P G J K,N D I L,N O Q R,N F J M,N G I L,P J O Q,P A B D,N K L Q,P E F O,N F J K,N E I L,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A R,k B E Q,k B B M,k E L R,k E M Q,k F B R,k M B I,k B G F,k K D F,k L B K,k K I E,k A A J,k B E S,k F D M,k B B K,k D D A,k D T D,k E R G,k F F R,k F F S,k F E M,k E A L,k E A B,k E A I,k E B F,k A E L,k J E I,k M S K,k M T A,k A R F,k B B D,k K B S,k I Q O,k M E Q,k M F O,k O K F,k F S J,k G I I,k F G K,k E E A,k E E E,k J E F,k M D B,k F G J,k M R J,k F I O,k M T T,k L F M,k I K L]), ([N Q R T,N D I L,P E F M,P F G J,N F J K,N F G M,P M O Q,N F K M,N M Q R,N K L Q],[k A A A,k A A B,k A A G,k A A K,k A A R,k A A S,k D K T,k F I O,k F R Q,k B S D,k A A J,k E B O,k D K R,k J G G,k D K J,k K D A,k F I F,k D K I,k M D K,k J F L,k E I M,k F E F,k F F R,k J O Q,k M T T,k K B T,k J F R,k L G I]),
  ([P K M O,P B D I,P A B D,P J L S,P Q R T,P G M Q,N D I L,N B D G,N G J L,P M O Q,N K L Q],[k A A A,k A A B,k A A G,k A A K,k A A R,k J F F,k B S D,k A A J,k M S K,k M T A,k J G G,k M D K,k E E I,k K K F,k K L E,k M R J,k G A F,k G A D,k E F E,k K S S]), ([P B D I,N L S T,N Q S T,N K L Q,P K M Q,P E F M,N F J K,N F G M,N F K M,N M Q R,N I L M,P A B D,N A I J,N O Q R,N F J M,N G I L,P J O Q,P E F O,N E I L,P I L S,P I Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k F E G,k F T O,k B S D,k L E L,k A A J,k D K D,k E B O,k O K G,k E D O,k J F Q,k B Q A,k E M D,k F D E,k B O T,k J K L,k K D A,k O K I,k E E F,k F L I,k K E F,k O K J,k F D O,k F F R,k K D B,k J F J,k K E I,k F M E,k F I Q,k E F F,k J G G,k G A F,k K L D]),
  ([N B D I,N F G M,N I L M,N G I L,N F J K,N D I K],[k A A A,k A A K,k A A O,k A A R,k E E M,k A R B,k A A J,k B S E,k J F Q,k J G M,k J G J,k F F R,k M B I,k B Q A,k F D E,k B Q G,k J Q B,k E I M]), ([N E I L,P K M Q,N A I J,P A B D,N O Q R,N G I L,N K L Q,P E F O,N I L M,P E F M,N M Q R,P I L S,P I Q S,N D I K,P E F K,P E F J,P E F G],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k L D E,k L D D,k L D B,k O J A,k L B J,k L E J,k L E K,k A A J,k O K L,k F G L,k J F Q,k A B L,k F T O,k O K K,k O K G,k G D F,k J F E,k B Q A,k E M D,k M T A,k B O T,k J K L,k F F R,k B R B,k E E F,k J F J,k E I M,k K E F,k O A S,k F D O,k F E J,k J S Q,k M F G]),
  ([P I K O,P E F J,P E F G,P A B D,P E F O,N I L M,P E F M,P E F K,P E F L,P E F I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O I R,k O J Q,k B S D,k I O Q,k A A J,k J G S,k M K J,k E B T,k F F A,k O J T,k G J G,k I L S,k I Q O,k I S G,k M O A,k M O O,k D K F,k O J B,k J G A,k O A I,k O A J,k E L R,k A E R,k E A S,k O K E,k J F B,k O K F,k O K M,k A L F,k G D K,k I B G,k I B I,k F T O,k F F G,k L M L,k M D E,k M D G,k M K O,k E E M,k I D J,k J G M,k E J I,k F D O,k F F R,k F K Q,k J Q Q,k J Q R,k I O J,k E I M,k D O I,k O J L,k L I D,k J K Q,k E J G,k F M Q,k L E M,k I D A]), ([P I L Q,P B F I,P D E L,P L Q S,N F G J,P F G I,P E I L],[k A A K,k B B S,k I B G,k B B R,k J O L,k G D R,k D O I,k J J F]),
  ([N J O Q,P L M Q,P M Q R,P E F J,P D E L,P F G I,N F G J,N A L M,P I K M,N D L M,P B F I,N K M O,N I K O,N O Q R],[k F G L,k F R F,k O F O,k O A R]), ([N G I L,N J K M,P E F O,P A B D,P F J K,P D I K,N F G J,P E F J,N K M O,N I K O,N Q S T,P G J K,P D F I,N I L M],[k A A B,k A A G,k A A K,k A A R,k D D Q,k F Q B,k F Q E,k F B R,k F J O,k F J Q,k O J B,k B O K,k L B J,k A A J,k D D M,k J I M,k O A L,k B O J,k G J O,k I M S,k F D I,k B L Q,k F J F,k J O B,k K F T,k E I R,k O K Q,k F K A,k M D A,k M D B,k I D J,k F R E,k I L M,k F Q F,k O K R,k L I K,k M D D,k E I J,k F D K,k J J M,k J O L,k M R M,k D O M,k K F M,k L A B,k J S J,k G A O,k O A R,k F I R,k F Q L,k L F S,k I L T]),
  ([N D E I,P B F G,P J O Q,N E L Q],[k A A D,k A A K,k E A R,k J O L,k L I O,k F B K]), ([N I K M,N K M Q,P E F G,P J O Q,N K M O],[k A A A,k A A B,k A A D,k F J G,k M K E,k B S D,k F B K,k B S B,k I O D]),
  ([N F G I,P I K M,P A B D,P E F O,P D F K,P D G L,P E F I,N J K Q,N O Q R,P M Q R,N L S T,P J O Q,N I L M,N I K O],[k A A A,k A A B,k A A D,k A A G,k A A S,k F B Q,k I O Q,k E I I,k F B K,k E B R,k M K I,k O J B,k D J E,k I M T,k O A R,k D J D,k F I R,k F Q L,k I D J,k J D J,k O K T,k L F S,k K F M]), ([N Q R T,P I K M,P F G I,N J K M,N F G J,N O R T,N G I K,P J O Q,P E F O,P E F J,P D I K,P D E L,N J K Q,N K L Q,N O Q R],[k A A G,k A A K,k F Q L,k F I R,k A A J,k I L T,k L F S,k M B Q,k E I J,k F D K,k J O L,k M R M,k I B B])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P M Q R,P J O Q,P G I L,P D I K,N F G J,P A B D,N L S T,N K L S,N J K M,P E F O,P E F J,N K L Q,P E F G,P D F K,P D G L,P E F I,N I L M,N I K O,N K M O],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k F O A,k E K T,k M T B,k A A J,k M T D,k M T L,k E B L,k J R G,k D E B,k O L A,k M S L,k O L B,k B E G,k I D M,k I E R,k O L D,k M T M,k O A R,k F J K,k M D Q,k K M B,k E I J,k G A J,k J S F]), ([P F G I,P K M Q,P E F J,N I K O,P D E L,N F G J,P G I L,P F J K,N L S T,P E F G,P A B D,N Q S T,N J K M,P E F I,P D I K,N K M O],[k A A A,k A A B,k A A K,k A A S,k B D O,k I O F,k I O G,k B T I,k F Q D,k B S D,k I Q E,k I Q F,k A A J,k E B L,k E B R,k F O Q,k B S B,k M T J,k D G E,k D K I,k I D M,k D L B,k B M D,k F J F,k F J M,k F Q K,k B M S,k I F L,k I L M,k I L Q,k K R F,k B T O,k E I R,k F M Q,k F Q J,k G A L,k I D T,k M O S,k J S F,k J S J,k D O I,k E I J,k E I M,k M E E,k L I D,k E J G,k G D R,k L E G,k J J F,k I B A]),
  ([P I K M,P K M Q,P D G L,P L Q S,P G I K],[k A A D,k I J D,k M E A,k D R E,k G F B]), ([P E L Q,N A D E,P K M Q,P B F G,P E F J,N K M O,N I K O,N F I J,P G K L,P D G L,P F I K,N O R T,P L Q S,P A B D,N I L Q,P I J O,P D E Q,P D E L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A L Q,k B S D,k I D J,k A A J,k G A L,k B S B,k M L F,k A G J,k J S G,k J S I,k F G Q,k O E T,k F D O,k D O L,k I K K,k J I S,k L E D,k I A F]),
  ([N E L Q,N K Q R,P I J O,N O R T,P E F I,P F I K,P E F J,P J O Q],[k L I F,k L I K,k M L A,k F G Q]), ([P E L Q,P K M Q,P B F G,P E F J,N K M O,N I K O,N F I J,P G K L,P D G L,P F I K,N O R T,P L Q S,P A B D,N I L Q,P I J O,P D E L],[k A L R,k G D R,k O L I]),
  ([P J O Q,N I L Q,P A B D,P E F I,N L S T,P D I K,P E F J,N K M O,N I K O,P G K L,P D I L,N F G J,P G I L,P F J K,P E F G,N J K M,P E F O,P D F K,N I L M],[k A A A,k A A B,k A A D,k A A K,k A A O,k B T I,k E K T,k F Q D,k O J A,k I O Q,k I Q B,k I Q E,k L B F,k A A J,k J R G,k F O Q,k M T L,k D K I,k A L B,k O L E,k F Q F,k O L F,k E I I,k F B K,k F B Q,k F B T,k O L G,k F E O,k O L K,k L I K,k O L J,k F G Q,k D G R,k M L I,k M M Q,k M T K,k L I G,k O J G,k F F L,k I J M]), ([P K M Q,P B F G,N E L Q,N K M O,P G J K,P D I K,P M Q S,P E K M],[k A A D,k A A K,k J E B,k I D A,k F A M,k A L D,k J Q D,k E A R,k F D O,k B A F,k I R M,k B A K]),
  ([N I K M,N E L Q,P F J O,N K M O,N I K O,N F I J,P D G L,P A B D,N J K M,P D E L,P E F J,P L O Q,N L S T,P Q R T,P G J K,P D I K,P M Q S,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k F E O,k F J F,k L E M,k L I K,k B O K,k B S D,k B T A,k A A J,k B O J,k B S B,k O J A,k M S L,k I O D,k F R G,k E I I,k O L M,k F O D,k O A R,k B D J,k D I R,k E B J,k L E R,k A L M,k G D Q,k I D G,k G A J,k F O E,k A G J,k J S G,k J S I,k O E T,k F D O,k D O L,k I K J,k J I S,k L E D,k I A G]), ([N E L Q,P F J O,N I K O,P D G L,P E F I,P A B D,N J K M,P D E L,P G I L,P E F J,P L O Q,N L S T,P Q R T,P D I K,P M Q S,N K M O,P G J K,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k L E G,k I O J,k I O Q,k A A J,k E B R,k O L O,k M S L,k I L M,k F Q F,k O A R,k B D J,k D I R,k E B J,k L E R,k A L M,k G D Q,k I D G,k G A J,k F Q K,k A G J,k I B B,k I F M,k E D S,k E I R,k I J E,k J J F,k F B Q,k D O I,k J O L]),
  ([P B F G,P K M S,N B D L,N A D E,N K M O,P E G I,P D G I,N F I J,N I K O,P G I L],[k A A A,k A A B,k J S F,k B S D,k F B Q,k B S B,k I J E,k G T J,k F E O,k J I S,k J S I,k D O L]), ([P K M S,N A D E,N I K O,P E I K,P E F I,N K M O,P E F G,N F G J,N B D L,P E G I,P D G I,P G I L],[k A A A,k A A B,k A A D,k A A S,k B S D,k I O Q,k E B L,k B S B,k E B R,k O L R,k D O I,k E I I,k I D M,k F J F,k I B B,k I F M,k J J F,k E I R]),
  ([P M S T,N L S T],[k A A E,k A A K,k A A O,k D J M,k A A J,k D J O,k M S L]), ([N B F G,N L S T,P E F I,P A B D,N J K M,P E F J,N I K O,P D I K,N K M O,P G J K,P E F G,P D I L,P F J K,P E F O,P D F K,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A S,k O L T,k E K T,k O J A,k B O K,k B S D,k I O J,k I O Q,k I Q B,k I Q E,k E I I,k A F M,k F Q K,k J R G,k B O J,k B S B,k A J D,k D O I,k E B L,k E B R,k D F S,k F R R,k M T D,k J R M,k I O D,k O K S,k F J F,k I D Q,k O L F,k I F M,k O L L,k D I F,k E I R,k E J F,k F R F,k L E G,k O L Q,k I B B,k G D R,k J J F]),
  ([P F G I,P I K M,N I K O,P E F J,P A B D,P E F I,N L S T,P D I K,N K M O,P G K L,P D I L,N F G J,P G I L,P F J K,P E F G,N J K M,P E F O,P D F K,N I L M,P B F G],[k A A B,k A A G,k A A K,k A A M,k O L T,k I O F,k I Q E,k J O L,k F Q K,k O L L,k M T D,k I B B,k F G L,k L E G]), ([P I K M,N L S T,N I K O,P E F J,P E F I,P A B D,P D I K,N K M O,P G K L,P D I L,N F G J,P G I L,P F J K,P E F G,N J K M,P E F O,P D F K,N I L M,P B F G],[k A A B,k A A D,k A A K,k O L T,k E K T,k O M B,k L B F,k F Q K,k J R G,k F B Q,k A L B,k I J E,k M G J,k E D S,k F S S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N L S T,N J K M,N I K O,P A B D,P E F I,N K M O,P E F J,P D I K,P G J K,P E F G,P D I L,P F J K,P E F O,P D F K,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k O L T,k D D Q,k E K T,k O J A,k O M A,k B I T,k B O K,k B S D,k G G L,k I O J,k I O Q,k I Q B,k I Q E,k I Q F,k L B F,k F Q K,k D D M,k J R G,k B I S,k B O J,k B S B,k E B R,k D F S,k F R R,k M T D,k M T L,k D G E,k A L B,k O K S,k O M D,k F E O,k F J F,k B G M,k G O M,k I G A,k F B K,k O L L,k D F A,k F G L,k F R F,k F R E,k O L O,k A L R,k G D R,k O L K,k A L Q,k F O D,k G A L,k O A R,k A G J,k J S G,k J S I,k B D L,k E D S,k F D T,k D O L,k B A S,k O L R,k B R G,k A B Q,k E G K,k G B D]), ([P E L Q,P K M S,P E F J,P B F G,N F I J,N K M O,N I K O,N J O R,P F I K,P G K L,P F J K,P L S T,P A B D,P D E L],[k A A A,k A A B,k A A K,k A A O,k A L R,k B S D,k I Q B,k L B F,k A A J,k A L Q,k B S B,k A L B,k M S R,k G A L,k G D R,k A G J,k J S G,k J S I,k J S J,k O E T,k F D O,k D O L,k E J G,k I K K,k J I S,k L E D,k I A G]),
  ([P A B F,N A D E,P F J O,P L S T,P E G L,P K M S,N K M O,P B F G,P E F J,P G K L],[k A A K,k A A O,k J I S,k G B R,k A A J,k I A M,k F D O,k M G S,k I A G,k L E D]), ([P B F I,P E K M,P K M S,P L S T,P A B D,P F I K],[k A A A,k A A B,k A A K,k B S D,k J Q E,k B S B,k K T D,k J S I,k G A O]),
  ([P F J O,P K M S,P D E L,P L S T,P E G L,N K M O,P B F G,P E F J,P G K L,N F I J,P A B D,P F I K],[k A A K,k A A O,k L E M,k A A J,k O M I,k D O L,k O M G,k G D O,k G D S,k E B E,k L J O]), ([P K M S,N F G I,N Q S T,P A B D,P G K L,N K M O,P L S T,P E F O,P F J K,N I K M,P G J O,N I L M,N F I J,P B F G,P E F J,N I K O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k A A S,k F B O,k F E O,k B I T,k B S D,k I Q E,k L B F,k F B K,k A A J,k E B R,k B I S,k B S B,k M T D,k O J B,k B G M,k O M J,k I G B,k F G L,k M M Q,k M K E,k M M O,k E J G,k F G Q,k O M F,k F I S,k J S J,k O A S,k L I L,k G A O,k E A L,k L A E,k G T J,k I A M,k L F K,k M G Q,k E M F,k F S M,k E D S,k K I O,k K T R,k E T A,k M Q I]),
  ([P B F I,P O Q S,P E O Q,P L S T,P A B D,P F I O,P F I K],[k A A A,k A A B,k A A K,k B S D,k J T K,k B S B,k K T F,k J S I,k G A O]), ([P B D L,P E K M,N A L M,P A B F,N O Q R,P D F O,P O Q S,P E O Q,P L S T,P A B E,P A B D],[k A A K,k A A M,k G A O,k A F K,k K T F,k K T Q,k G B O,k E J J,k L J M,k J O J,k E B E,k J M S]),
  ([N I K M,P B F G,P L S T,N K M O,N F I J,P E F G,P F J K,P G K L,N I K O,P A B D,P E F J,N B D I,N J K M,P E F O,N I L M,N F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O B G,k F A A,k F E O,k F J F,k E K T,k O J A,k B I T,k B S D,k G G L,k I Q E,k L B F,k A A J,k E B R,k J R G,k B I S,k B S B,k M T D,k D I K,k M S L,k A L B,k B G M,k G O M,k D I J,k I G B,k F B K,k F B M,k M M Q,k F D K,k O M K,k D I G,k F O E,k M L L,k M L O,k D L B,k I D G,k F G S,k E F D,k D L E,k B J T,k L J B,k L J E,k A O D,k D I E,k L E R,k M K E,k G J O,k I M S,k F R G,k M L M,k F F M,k O M L,k D O L,k A B Q,k O M M,k A G J,k E D S,k O E T,k G E O,k I K J,k O G E]), ([N B D L,P I K M,N I K O,P A B D,P G I L,P F J K,N K M O,P E F G,P D E L,N J K M,P B F G,P D G L],[k A A D,k A A E,k A A K,k A A O,k J S F,k A G J,k A A J,k F B Q,k E D S,k O E T,k M S L,k I J D,k I J E,k F Q K,k I D G,k O F K]),
  ([P B F G,P G I L,P A B D,N I K O,N K M O,P E F G,P E F J,P F J K,N J K M,P L S T,N F I J,P G K L,N B D I,P E F O,N I L M,N F G J],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k E K T,k E O I,k E E O,k O J A,k O M O,k G S L,k I Q B,k I Q E,k L B F,k A A J,k E B R,k J R G,k G A E,k F R R,k M T D,k M S L,k A L B,k O M Q,k A B M,k G A J,k G A L,k G A O,k K F T,k K R F,k K T E,k L A B,k D E B,k F Q K,k M R M,k F Q M,k G D G,k O F J,k O F K,k E F I,k L A D,k D R E,k E D S,k E M F,k F E T,k G F D,k A F D,k M G S,k M G T,k J T I,k K J I,k L E D,k F G L]), ([P B D L,N J K M,N I K O,P G I L,N D E F,P I K M,P F J K,N K M O,P E F G,P D G I,P D I K,P A B E,P L S T],[k A A B,k A A E,k A A K,k A A O,k A B B,k A F K,k E A E,k A A J,k G A O,k G B O,k I Q B,k M S L,k L A B,k M S R,k B D M,k F Q K,k A S K,k O F J,k K R F]),
  ([P M S T,P I K M,P D I K,N I K O,P G I L,N D E F,P F J K,N K M O,P E F G,P D G I,N Q S T,P D E L],[k A A E,k A A K,k A A O,k D L B,k A A J,k I L O,k M S L,k O F J,k I D G]), ([N J K M,P F J K,P E F G,N D E F,N K M O,N B D I,N I L M,P G J K],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k E K T,k E E R,k O J A,k B O K,k B S D,k I O J,k D L O,k E A D,k E A E,k E A F,k E A G,k E A I,k E A J,k A A J,k A F B,k J R G,k B O J,k B S B,k B D R,k E B L,k G G L,k I Q D,k L B F,k O K O,k I Q M,k E B R,k D F T,k E E O,k E D K,k I R Q,k O K S,k O M E,k O M R,k A F M,k A I E,k A J D,k D O I,k E I I,k E I J,k E I L,k E D S,k E G K,k A B Q,k I D M,k I E T,k F J F,k M G O,k O M S,k O M T,k E J G,k F Q K,k L E G,k L J L,k O L S,k G D S]),
  ([N B F G,N A D E,N I K O,P K Q S,P E F I,N E M Q,N K M S,N M S T,P E F J,N O Q R,N B F J,N L M Q,N L M R,P E F G,N F G J,N G L O],[k A A A,k A A B,k A A D,k A A E,k A A S,k F O E,k D O I,k E I J,k E I L,k I O Q,k E I I,k F R O,k E B R,k I O E,k I O O,k M D Q,k E J F,k F R F,k L E G,k M T S,k F J K,k I B D,k I F O,k J J F,k E I R]), ([P F J K,P G J K,P E F G,N I L M,N D E F,N K M O,N B D I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k O B G,k O J A,k O O A,k I O J,k D L O,k E A D,k E A E,k E A F,k E A G,k E A I,k E A J,k A A J,k M B I,k M B J,k M J Q,k B D R,k I Q D,k I Q E,k I Q G,k I Q I,k I Q J,k L B F,k L D M,k O K O,k M S L,k E B R,k D F T,k M T D,k F S A,k F S B,k O J B,k I R Q,k A L B,k A L O,k G D Q,k I D E,k I D F,k I D G,k A L M,k F O I,k M K G,k G A J,k I D L,k F Q M,k A G J,k J S J,k E D S,k O E T,k O O B,k I K K,k J S F,k J S G,k F B K,k F B Q,k M K I,k I J F,k E J F,k F R F,k L E D,k M T S,k F D S,k F E T,k I A J,k J S I,k J I S,k D O L])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D G I,P J O R,P G I M,P I J O,P L M Q,P I K M,P G I K],[k A A G,k A A K,k A A O,k I J D,k K G D,k A A J,k I M T,k M S S,k M L I,k I J L]), ([N K M S,P I J O,P D I K,P I K M,P A B D,P D I L,P G I M,P G I K,P G I L,N I L M,P E F K,N F J O,N M S T],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k F B E,k F I G,k A R A,k A A J,k M T F,k M T R,k E D G,k L D E,k F G L,k F G Q,k A O E,k M K I,k I S F,k M M F,k M M Q,k M O M,k O O E,k E A R,k B M E,k E D S,k O J G,k A L D,k K R R,k B O F,k K D K,k F T F,k F T D,k B R M,k J E S,k K M D,k K M F,k M L F,k F R T,k M J M]),
  ([P J O R,N K M Q,N G S T,P G L M,P I J O,N I L M,N F J O,N K M R,N I L Q],[k A A G,k A A M,k M L B,k M L F,k M J L,k M T Q,k F G O,k M K I,k B R M,k J E S,k M J M,k F R T]), ([N F G I,N M S T,N I L M,P K O T,P J K M,P D I K,P I K M,P A B D,P D I L,P G J K,P E F K,N F J O,N I M O,N I K O],[k A A A,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k F B R,k B S T,k F B T,k F B Q,k E O M,k F B K,k A A J,k O J A,k O O F,k D K J,k I J E,k I S D,k K S A,k M I E,k M M I,k D K I,k E D S,k E A R,k O J G,k I L Q,k F T D,k F T F,k I B B,k K D L,k K M K,k K M L,k M J E,k D S M,k J E R,k F R R,k D G Q,k F A F,k G I B,k O O G,k F G Q,k D K K,k M T O,k M J L,k M J K,k M S J,k M K I,k F G L]),
  ([N M S T,N F J O,N B D I,P J K M,P A B D,P B F G,P E F G,N I L M,P K O T,P I K M,P G J K,P E F K,N I M O,N I K O],[k A A A,k A A K,k A A O,k E E R,k F O L,k M B I,k E E O,k A A J,k O O I,k G O O,k J S F,k M M I,k G A J,k M T R,k K G F,k F G Q,k E E L,k M M Q]), ([P I L S,P I K M,P D I K,N I L M,P D I L,P A B D,P L S T,P D E I,P G I L],[k A A K,k A A R,k I B J,k I J K,k A A J,k F A F,k O J G,k J E R,k K D L]),
  ([N J O R,P I K M,P D E I,P E F O,P D I K,N K M R,N F J K,N I L S,N Q S T,P J O Q,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A O,k A R A,k F J B,k A A J,k M K I,k M M O,k I M M,k F I S,k B J G,k F G Q,k O A B,k M M J,k F G B,k D G T,k I L T,k I M T,k L F S,k K F M]), ([P G J K,N B D I,N I L M,P E F G,N K M O,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k E E R,k O J A,k O O D,k I O J,k D L O,k E A D,k E A E,k E A F,k E A G,k E A I,k E A J,k A A J,k B G F,k F F R,k O K O,k D K J,k I Q M,k J E E,k M S L,k E B S,k F E O,k M B I,k B T I,k E E O,k F E S,k D K I,k B J E,k E J B,k O J B,k I L Q,k A J D,k O O J,k I D G,k I L R,k O L T,k L D R,k M T F,k E A R,k F G L,k O O K,k O O L,k M M Q,k E E L,k F B K,k K G F,k J S F,k G A J]),
  ([N E I J,P D L M,P E F O,P M Q S,N O Q R,P B F I,P F I L,N A E F,N B F G,P E I L,P E F G,N I J O],[k A A E,k A A K,k A A O,k E G Q,k L E E,k A A J,k A I Q,k A J F,k D O K,k M S L,k E J J,k A B Q,k J L M,k G B M,k G F S,k L G T]), ([N I L S,P J O R,N G J K,N I L M,N J L M,P J K M,P E F O,P F G I,P A B D,N B D I,N F I J,P E F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k O J A,k M M I,k A A J,k E B R,k M T F,k M M Q,k M R Q,k O J B,k E E L,k E I Q,k G F E,k I L B,k K E K,k K G F,k J J O,k F S A,k G A J,k I M S,k F A F,k F F A,k F J O,k B E E,k J S F,k I O O,k O O O,k I A Q,k L D R,k G D Q,k I D E,k I D G,k J J F,k F M L,k M K G,k D O K,k I D L,k F L B,k L I S,k M T S,k F M R]),
  ([P J O R,P I K M,P E F G,N I K O,N B D I,P J K M,N I L M,N G J K,N J L M,P E F O,P A B D,N F I J,P E F J],[k A A A,k A A K,k A A O,k A A R,k A A S,k E E O,k B L I,k A A J,k E B R,k F B Q,k J F Q,k O J B,k O O Q,k F D E,k I O G,k F J O,k G J O,k I D D,k I M S,k J O B,k L D M,k L D R,k K G F,k E J B,k E A R,k J Q B,k J K G,k O E S,k D O K]), ([P L M O,P I K M,P E F G,N I K O,N G O R,P F G J,P J K M,P D I K],[k A A A,k A A K,k A A R,k A A J,k G J O,k I M S,k I S T,k J O B,k K G F,k L D R,k J K J,k E A R,k D S T,k O E S]),
  ([N B D I,N K M O,N D E F,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O J A,k O O M,k D L O,k E A D,k E A E,k E A F,k E A G,k E A I,k E A J,k A A J,k B L G,k F K Q,k I O Q,k O K O,k D K J,k J F Q,k M S L,k F J F,k B S I,k E B R,k E E O,k E L Q,k F B Q,k D K I,k B Q A,k F D E,k B S M,k O J B,k I L Q,k O O R,k B Q L,k F L R,k B Q K,k O O S,k F J O,k I O G,k M M G,k M M I,k M T D,k M T R,k F L O,k I D G,k O M T,k L D R,k O O L,k E A R]), ([N J O R,N L M O,N K M O,P E F G,N D E F,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k E K R,k E M O,k F F A,k F J O,k O J A,k O O T,k F J B,k F M S,k D A F,k D L O,k E A D,k E A E,k E A F,k E A G,k E A J,k A A J,k A F I,k A G M,k F T I,k F T O,k J M B,k O J Q,k M S L,k E M K,k M M G,k K G S,k G A J,k M T D,k B B F,k B B T,k K F M,k E B E,k E B I,k L E F,k L E G,k A L M,k E B Q,k B J T,k F G L,k F G Q,k B J S,k M K I,k M M O,k M T L,k O A B,k O A S,k E D R,k F I S,k G A O,k M M J,k G J A,k M M S,k K K D,k F E A,k L G R,k M O B,k I E T,k K T D,k F G B,k M G K,k M T R,k E L Q,k O F J]),
  ([P M S T,N D L M,P A B D,P B D I,P G O Q,N Q S T,N B D G,N I L S,P D F G,P E F O,P D E J,N I L T,P I J M,P J O R,P I K M],[k A A A,k A A D,k A A G,k A A K,k A A O,k A A S,k D L B,k M Q O,k M Q Q,k A A J,k M Q M,k D I K,k J F Q,k M M Q,k M R M,k D I J,k B L O,k K F O,k M M K,k B L M,k L J A,k E E B,k E D R,k K G E,k F D E,k K F R,k F L L,k M F D,k M O F,k F I S,k K K O,k K L R,k J M M,k G J Q]), ([P J K M,N M S T,N D I M,P D G K,N I L S,P D F G,N D L M,P I J M,P E F O,P D E J,P D G J,N I L Q],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k K E S,k K F E,k M K O,k M M I,k A A J,k M K Q,k F M I,k M T F,k J G J,k M S S,k B D B,k F D E,k K F A,k M M L,k B D E,k K E T,k E B I,k F L L,k A L I,k M O F,k K K R,k L G F,k F D S,k F I R,k M T S])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N L M O,N K M O,P E F G,N D E F,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k E K R,k E M O,k F F A,k F J O,k O J A,k O O T,k O Q A,k M J R,k F M S,k D A F,k D L O,k E A D,k E A E,k E A F,k E A G,k E A J,k A A J,k A F G,k A F I,k A G M,k G K K,k D D M,k F T I,k F T M,k F T O,k F T Q,k O J Q,k M S L,k G O D,k E M J,k E M K,k F O Q,k M M G,k M M Q,k K G S,k G A J,k G A L,k M T D,k B L O,k E L L,k F B K,k L E E,k B B A,k B B T,k B L M,k B M B,k F S E,k E B Q,k F E I,k E B B,k E B I,k E E B,k E E F,k K F Q,k K Q B,k O Q B,k F K M,k F K J,k F T T,k B S S,k F T R,k B S Q,k A L I,k O Q D,k F K Q,k I E F,k F D I,k K O G,k F R E,k M M S,k F Q F,k M O F,k K K Q,k L G F,k F D L,k F I R,k M S D,k M S E,k G A O,k K T S]), ([N F O Q,N G J O,P G J M,N F G J,P B D L,P A B D,N D I M,P L M Q,N I L S,N M S T,N J K M,P D G I,P I K M,P G O Q,N Q S T,N O Q R,P M O Q],[k A A G,k F I S,k F I R,k B L E,k M E T,k F I Q,k F S E,k M M S,k E E B,k F Q F,k M O F,k O A R,k K K Q,k G A O,k F D L,k K T S,k M S E]),
  ([N I J O,N D I Q,P G J M,P A B D,N I L Q,P J O Q,N F G J,N Q S T,P I K M,N I L S,N J K M,P E F O,N E I M,P B D L,N D I M,P L M Q,N M S T,P G O Q,N O Q R,P M O Q],[k A A D,k A A G,k B L O,k E L L,k B L M,k O Q F,k L G F,k M O F,k F Q F,k M M S,k F R E,k O F F,k K O G,k F S E,k E E B]), ([N J O R,N J K M,N I L S,P I K M,N D I M,P J O Q,N Q S T,N B D J,N F J O],[k A A G,k A A R,k E F I,k F G Q,k K L A,k O A S,k M O F,k M M S,k F Q F]),
  ([N J K M,P B D I,P A B D,N Q S T,P E F O,N E I M,N D I M,P L M Q,P G O Q,N O Q R,P M O Q,N F J O,P L Q S,P E F G,P E F J,N K M O],[k A A A,k A A B,k A A K,k A A S,k F G L,k D D Q,k E O I,k F F R,k F K Q,k B S D,k A F G,k A A J,k E D G,k D D M,k G A E,k L B J,k I O J,k B S B,k K D E,k G O J,k F D I,k F T I,k A G Q,k F T O,k F T Q,k E M K,k G A L,k O Q I,k K Q K,k M M Q,k M R M,k F Q M,k B T Q,k M Q Q,k D A D,k O Q G,k F T T]), ([N M S T,P D E J,P J K M,N I L S,N D L M,P I J M,P E F O,N D I M,N I L Q,N G J O,N I K O,P D G I,P A B D,N F G O],[k A A A,k A A D,k A A K,k A A O,k A A S,k M M I,k B L L,k A A J,k E B Q,k M T R,k B M B,k F E J,k M F A,k F S E,k E E B,k E E F,k O Q D]),
  ([P G I L,P D E J,P B D I,N D L M,N Q S T,P G O Q,N I L S,P D F G,P E F O,P A B D,P M S T,P I J M,P J O R,P I K M,P E F G],[k A A D,k A A K,k A A J,k M M Q,k E L L,k F B K,k F S E,k I D S,k O Q B]), ([P J O R,N I L S,P A B D,N I L M,P J K M,P E F G,P B D I,N D L M,P G O Q,N A I J,P E F O,P I J M,P I K M,N D I M,N I L Q,N I K O,N I M O],[k A A A,k A A D,k A A K,k A A M,k A A S,k O J A,k F T J,k B T J,k E O D,k K I J,k M K O,k M M I,k A F I,k A A J,k M K Q,k O Q E,k F S A,k K E R,k K G S,k M M Q,k D J A,k M M L,k L E F,k B B A,k B L O,k E L L,k E B Q,k E B B,k B L M,k B M S,k O Q K,k D J M,k O Q L,k M B I,k O E E,k E M D,k J K L]),
  ([N I L S,P J O Q,P E F O,N F J O,P A B D,N I L M,P J K M,P E F G,P B D I,N D L M,P G O Q,N A I J,P I J M,P I K M,N D I M,N I K O,N I M O,P L Q S],[k A A A,k A A G,k A A O,k A A S,k O J A,k F T J,k D B I,k E D G,k O Q M,k K F B,k B J T,k D T M,k F G Q,k B J S,k M M O,k O A B,k E D R,k F I S,k M M J,k K K D,k F G B,k M O B]), ([P F O Q,N A I J,P A B D,N O Q R,N E I L,N K L Q,P E F O,N I L M,P E F M,N G I L,P I L S,P I Q S,N D I K,P E F K,P E F J,P E F G,P I J M,N E K M,N D J M,P D F O],[k A A G,k L G R,k K L G,k O K M,k J G K]),
  ([N K M O,N D E F,P E F G,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k O J A,k O O T,k O Q E,k B S D,k D L O,k E A D,k E A E,k E A F,k E A G,k E A I,k E A J,k A A J,k A F G,k A F I,k A F R,k B S B,k A B L,k O K O,k D K J,k G J O,k I M S,k I Q O,k I S T,k J F Q,k O A I,k O J B,k F T I,k A D A,k G D D,k B T I,k D K I,k J M M,k D D M,k J F B,k E M K,k K G S,k E O A,k E K M,k J O E,k O E S,k B B F,k B B T,k D I S,k J I M,k L E G,k E B Q,k E B E,k E B I,k F E I,k F G L,k A L I,k O Q J,k J F L,k J O I,k O Q O,k D B G,k F T O,k A L F,k K E A,k K E I,k L J D,k E F F,k E D R,k J K K,k J M O,k J O G,k B M D,k E S Q,k F B Q,k B M B,k O J J,k I D R,k E M D,k O Q Q,k J K L,k B L D,k F I R,k F I S,k E E F,k F I Q,k K E F,k J F J,k F D O,k F B D,k K D B,k O A R,k M F F,k J F E]), ([P M Q R,P D G I,N E I K,N O Q R,P K M R,P A B D,N J L M,P K M Q,P D E L,N K L Q,N F M O,P I L S,P E F G,P E F J,P E F O,N L S T],[k A A G,k D G S,k D F L,k O A R,k O K F,k F I R,k I L T,k L F S]),
  ([P D I K,N G I L,N F G O,N J M O,P J M Q,P B F J,P L Q R,P K L S,P A B D],[k A A A,k A A B,k A A G,k B S D,k I L A,k M M E,k B S B,k F T K,k A R F,k G F F,k I M G,k J K G,k M D B,k D O K,k F D I,k J Q B]), ([N G I L,N O Q R,P A B D,P K M Q,P D E L,N K L Q,P E F O,N I L M,P E F M,P E F K,P E F J,P E F G,N I K O,N J M O,P L Q R,P K L S,N F J M,P K M R,N J L M],[k A A A,k A A B,k A A K,k E L R,k B J Q,k E J E,k F G I,k B S D,k G J D,k I Q E,k I R T,k J F E,k M M G,k M O J,k A A J,k B J O,k B S B,k E A R,k D K I,k I A S,k J F L,k L E F,k O Q S,k F F R,k F G K,k B T J,k O Q T,k E E M,k O K M,k F T O,k A L F]),
  ([N D I L,N O Q R,P L M Q,N L S T,N F J M,P E F O,N I L Q,P D J M,P D E L],[k K K I,k A L F,k F G K,k L G A,k O A R,k F I R]), ([P M Q R,P D I K,N E I K,P E F O,N O Q R,P K M R,N L S T,P L M Q],[k A A G,k D G S,k O A R,k I L T,k F I R,k L F S])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N J M O,P E F O,P K M O,N I K O,P A B D,P D E L,P E F G,N I L M,P E F M,P E F K,P E F J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B T J,k M K A,k B S D,k M J T,k A A J,k D G I,k D G L,k I Q L,k D D A,k B S B,k D F I,k M T A,k O A I,k I Q E,k I R T,k J F E,k M M G,k J F B,k B J A,k E A R,k D F L,k M S K,k F G G,k F G J,k I A S,k J I J,k O R A,k B M O,k I O G,k J D O,k B M M,k F B O,k G I O,k I J A,k J K K,k E D S,k E F E,k E F G,k F S S,k K S D,k O R B,k F T F,k F T O,k E E M,k O R D,k F G K,k K J K,k M J M,k F I O,k M T T,k L F R,k I L T]), ([N M Q R,P K M Q,P A B D,N A I J,N G I L,N K L Q,P E F O,N I L M,P E F M,N D I K,P I L S,P I Q S,N E I L,P E F K,P E F J,P E F G],[k A A R,k O K M,k D K E]),
  ([N D E F,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k O Q R,k B S D,k M K B,k D L O,k E A D,k E A E,k E A F,k E A G,k E A I,k E A J,k A A J,k D G I,k J F G,k B S B,k D F I,k O K O,k I Q O,k J G M,k M T A,k D D A,k I S T,k O A I,k O A J,k D D I,k G J D,k I L A,k I R T,k M M G,k M O J,k E B F,k J F B,k J F D,k D D G,k E A R,k O R E,k D F L,k I A S,k J E F,k J G J,k L D A,k D R J,k E E K,k E L K,k F B J,k J M J,k G F F,k F T O,k I O G,k A L F,k O R F,k O K F,k J I I,k E F Q,k F E E,k F I M,k K T B,k I R R,k M G G,k M T I,k G A D,k E A O,k F S J,k M R D,k E E A,k M E G,k I J R,k I A A,k E T D]), ([P O Q R,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k O R G,k B S D,k D L G,k M K B,k A A J,k J F O,k J G S,k M T D,k D K E,k B S B,k M S O,k D D B,k I L A,k J A J,k M M G,k D J Q,k K A I,k E B R,k J F D,k F D E,k F D G,k I F J,k M F O,k B O J,k E Q R,k G R G,k G S D,k F B J,k F B Q,k F B R,k F F A,k J G J,k I J A,k J I M,k D R E,k K A F,k D G J,k F R B,k G E S,k E R I,k J E J,k M T I,k L T A,k K D G,k G R R,k E S I,k M J G,k L R I]),
  ([P K M Q,P I L S,P D E F,N O Q R,P M Q R,P G I L,P D F I,N F G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A S,k D I A,k B M O,k J F I,k B S D,k E O M,k J E J,k J G O,k M T B,k D G S,k B M M,k B S B,k B Q O,k F B O,k J F E,k G R M,k I F J,k I J A,k J D J,k F E B,k K A F,k O A R,k E R G,k F R F,k I G K,k L M E,k E D G]), ([P B D G,P F J O,P D E F,P I L S,P D F I,N K M Q,P G I L,N O Q R,N F G L,P F J K,P M Q R,N L S T,N I L M,P A B D],[k A A G,k A A K,k A A M,k A A O,k G K A,k F E D,k O J B,k A A J,k D G I,k F S S,k O G S,k J D I,k M K J,k M L E,k J E S,k O A R,k D J D,k K D J,k L K A,k F R F,k J D O,k F A M,k F Q I,k L O A,k L M K,k K A K,k M Q F,k G S D,k E B B,k I G G,k L F F]),
  ([P K L S,P F J K,N F G L,P M Q R,N I L M,N F G I,P G I L,P D E F,P I L S,P D F I,N O Q R],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A S,k D A S,k A M D,k O R J,k B S D,k I G K,k J B J,k D K Q,k A J R,k B S B,k D M B,k E D G,k D J G,k G T M,k O R K,k E D S,k A Q J,k I J A,k I J J,k E S Q,k M K J,k M L G,k O A R,k I K R,k F R F,k L L R]), ([P D G I,P A B D,N D I K,P E J K,N E F J,P E F G,P I L S,P J O Q,N F G I,N E G I,P G I L,P I Q R],[k A A G,k A Q J,k G E Q,k I J Q,k A Q I,k L F L,k L L J,k F T O,k E G D,k J Q O,k J J A,k D O F]),
  ([P A B D,N L S T,P G I L,P M Q R,P I L S,N I L M,N G I K,N D I K,P E J K,N E F J,P E F G,P J O Q,P I Q R],[k A A D,k A A G,k A A K,k A A O,k A A S,k B M O,k A S S,k A T B,k I O G,k O R G,k O R I,k A A J,k B M M,k E A L,k B D R,k F B O,k I S M,k G R M,k G T M,k E B R,k J G O,k E R I,k O R M,k E D S,k K A L,k O R K,k E D G]), ([N L S T,N G I K,P E F G,P G I L,P I L S,N E F J,P M Q R,N I L M,N D I K,P I K R,P L M Q],[k A A A,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k B M O,k I O G,k O R G,k O R I,k O A R,k A R B,k J E S,k A A J,k B M M,k F B J,k F B O,k F R F,k J F Q,k G R M,k J G K,k J G M,k E R I,k L K A,k D D S,k F A M,k F Q L,k D A A,k O R O,k D L R,k D M B,k D M K,k K A K,k G L E,k G K A,k K O B,k J I R,k D S D]),
  ([P I K O,N E F J,P I L S,P E F G,P G I L,P M Q R,N I L M],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k A T B,k B M O,k I O G,k O R G,k A A J,k M K J,k B T T,k M L E,k B D R,k B M M,k I L S,k J D I,k J E S,k D J D,k E B R,k F B O,k O R Q,k J D O,k J G M,k I G B,k I J K,k L M M,k D R E,k K A J,k E D K,k G F D,k E S A,k K D K]), ([N D G I,P F J K,P M Q R,P E F G,P I L S,N I L M,P F J M,N I K O,P G I L],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A S,k D A S,k O R G,k O R I,k E L Q,k B M O,k I O G,k A Q D,k D R E,k E D S,k E L L,k D K Q,k B M M,k B D S,k A Q B,k D J G,k G R M,k B D R,k E B R,k O J B,k O R J,k D G I,k O G S,k D L S,k D M B,k D M K,k K B L,k G F A,k G F B,k G F D,k F E B,k L K A,k L L O,k O L T,k O A R,k F Q K,k F B I,k F Q L,k F R F,k J D J,k M K E,k K J T,k G K O]),
  ([N A E F,N M S T,P G I K,P D G I,N O Q R,N I K Q,N K M O,N F G M,N G M Q,P D E F,N E F J,N F I J],[k A A A,k A A B,k D S D,k D S A,k B S D,k L M A,k B S B,k F R F,k G R S,k F E O,k F E T,k I J E,k M T S]), ([P Q R T,P A B D,N E F J,N F I J,P E F G,N A D G,P D G M,N I K Q,N F G L,N K L S,N L S T,P M Q R],[k A A E,k F O A,k M T M,k O L T,k O A R,k F A D,k F E T,k F R O,k F E B,k O G D,k A Q T,k J S D,k G A J]),
  ([N E F J,P I L S,P E F G,N I L M,P G I L,P M Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k A T B,k D A O,k O J A,k O R G,k O R I,k B M O,k I O G,k O R R,k B S D,k B L J,k A A J,k B D R,k B M M,k B O A,k F B J,k F B K,k F B Q,k B S B,k B O J,k J F Q,k E B R,k G R M,k G R O,k J G J,k G R L,k E R I,k O R J,k E R O,k O R L,k D G I,k F D Q,k O R S,k B L T,k G E O,k G J T,k I J K,k A Q K,k I J O,k I K T,k L L T,k F Q M,k I J F,k O R T,k J I R,k O S A,k F R F,k M K I,k O B L,k I M T]), ([P I L S,P G I L,N I L M,P M Q R,P E F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A S,k D A O,k I O G,k O R G,k O R I,k O S B,k D K Q,k A A J,k B D S,k E B K,k F B K,k A K A,k A K G,k G S L,k K A F,k D B Q,k J F Q,k B D R,k G T M,k A L S,k G E Q,k G K A,k I J K,k B J G,k F D E,k A T J,k O R J,k F G L,k G S J,k F F S,k M K I,k I M T,k O A R,k K F O,k K G E,k F F O,k F I R,k E I B,k J O S,k I J Q,k J K D,k L F K,k D M T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P E F J,P D G I,P I J O,N I L M,P G I K,P M Q R,N O Q R,N K M O,P D E F,N F I J],[k A A A,k A A B,k A A G,k A A K,k A A O,k B L I,k G S L,k A A J,k B G E,k J E E,k F E O,k B J G,k K G D,k F G L,k I M T,k M K I]), ([P L M Q,P D K M,N O Q R,P E F G,N F I J,P B F G,N K M O,P D E L,N J O R,P G K L,N E F J,P D E F,P M Q R,N K M Q,N Q S T,P G I K,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A O,k G R L,k A Q F,k B S D,k G J Q,k G Q T,k I M T,k A A J,k D E G,k F D O,k B S B,k K G D,k O B L,k I K K,k E R K,k J O A,k J T F,k F A A,k F E O,k F R F,k F R G,k B F O,k O F T,k G R S,k O G D,k O A R,k F E I,k D S A,k J S D,k J I R,k G A O,k K T T,k L A A,k M L M,k A Q L,k E F B]),
  ([N D L M,P Q R T,N I L S,P G K M,N E G I,N L M Q,P D G I,P G I K,P G J Q],[k A A E,k A A G,k E F L,k K L S,k A Q F,k K G D,k K L T,k F M T,k E T B,k G J T,k M L Q,k M O T,k D M I,k K T T,k G A O]), ([N I K M,N B D L,N F I J,P E F G,N A D G,N E F J,N K M Q],[k A A A,k A A B,k F A B,k F E Q,k B S D,k O G D,k B S B,k J S D]),
  ([P M S T,P I K M,P F J K,N I K O,P D G K,N K M Q,N K M O,P E F G,P A B D,P G I L,P D E L],[k A A E,k A A K,k A A O,k O F K,k A A J,k I D G,k M S L]), ([P A B D,N E F J,N F I J,P E F G,N I K Q,P Q R T,N I K O,N K M Q,N K M O,P G I L,P D E L,P G I K,P D G I,P D L M],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A Q F,k B S D,k A A J,k M K L,k B S B,k M S L,k E R I,k G E O,k G A J,k O S I,k I J E,k O S J,k M T S,k F A D,k F E T,k J S D,k O G D]),
  ([P D G I,P G I L,P E F G,N I L M,P M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k A Q J,k O J A,k O R G,k O R I,k O S D,k B S D,k B L J,k A A J,k A K A,k G R E,k M M G,k M O F,k B S B,k B O J,k G R K,k J F Q,k M O A,k M S L,k A L A,k E I I,k F B K,k F B L,k M T A,k M T B,k F D A,k G R L,k B D R,k F B Q,k M M Q,k M M R,k A Q K,k F D O,k G E O,k G J T,k G T J,k O S E,k F D L,k A Q S,k A D K,k O S F,k M K G,k M K I,k F Q M,k D T T,k F R F,k I J F,k A E T,k O S G,k O S K,k A B A,k A B F,k J I R,k J L D,k D M S,k D O Q,k D S A,k G L M,k G M D,k F E O,k F E T,k G Q K,k M T S]), ([P D L M,P Q R T,N F G K,P B D G,P K Q S,P G K M,P F J O,P D F J,N G L M,P B D L,P M Q R],[k A A E,k A A K,k A A M,k A A O,k G L J,k A A J,k M D R,k M S L,k K G M,k G L M,k G K F,k G K G,k M T S,k F D S]),
  ([N A B D,P A D G,P G K M,P M Q R,P F J Q,N F G K,P B D G,P F J O,N O Q R,N Q S T,P F J K,N I M O,N D I J],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k F O R,k D M K,k D L R,k A A J,k D M B,k M S L,k K B L,k K I K,k A G J,k G F A,k A G R,k G L S,k K R J,k K R K,k F Q M,k F A S,k F R F,k F R G,k O S M,k K I R,k K L O,k G J M,k O A R,k J O A,k G F D,k K G K,k M G R]), ([N I K M,N D G M,P Q R T,N O Q R,P D F I,P G K M,N D G K,N D L S,P M Q R,N I M O,P B D G,P A B D,N Q S T,P D E F,P I J O,N K M Q],[k A A A,k A A B,k A A G,k A A M,k A K B,k F A B,k F E Q,k M K E,k B S D,k K A M,k F R G,k B S B,k E R A,k K B I,k K T I,k F S S,k F S T,k M G R,k M I B,k K G J,k K J L,k F A L,k E R E,k M L M,k M Q B,k M I S]),
  ([P E F O,P O Q S,P A B D,P B D G,P D E F,P F K L,N D G K,N E K O],[k A A M,k K G G,k B A D,k M G R,k K B G,k F S S]), ([P L M Q,P Q R T,P G I K,P D E F,P G I M,P B D G,P A B D,N I L S,N O Q R,P F K L,N D G K,N Q S T,P F J K,P F J O,N D L M,P D F I,P G K M,P M Q R,P I J O,P E F G,P B D L],[k A A K,k A A O,k A A R,k A A S,k A K B,k G J R,k J D T,k J E K,k O A R,k A A J,k J M L,k G A O,k J D I,k J D R,k O S Q,k K E M,k K E O,k B B G,k E Q R,k B B F,k K E L,k L M T,k L O A,k F Q M,k F R G,k O S R,k E S L,k K T Q,k L S L,k E D R,k K B F,k O I G,k F S S,k M G J,k M G K,k M T S,k F A D]),
  ([P I K M,P Q R T,P G I K,N L M Q,P B D G,P A B D,P A D G,P D E F,P G I M,P F O R,N I L S,P F I L,N D L M,P D F I],[k A A M,k A K B,k K F T,k K G A,k K F M,k M K J,k E Q R,k K B F,k K F G,k F S Q,k F S S,k O I G,k M D O,k M G J,k F A D,k M T S]), ([P Q R T,P B D L,P A B D,N I L S,P D F I,P G K M,N D G K,P M Q R,P B D G,P I J O,P G I K,P A D G,P G I M,N D L M,N I L M,P F K L,P F J K,P F J O,P E F G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A R,k A A S,k J E K,k O J A,k O R G,k O R I,k B S D,k A A J,k D G I,k K F F,k F O M,k O S S,k B S B,k J D R,k D I R,k F F B,k K L M,k M K I,k K I Q,k F R G,k E S L,k K L R,k L S J,k E D R,k F T A,k O S T,k F E O,k O S Q,k G R S,k G A O,k E R E,k M O T]),
  ([P J O Q,N D L M,P D E F,N I K O,P D F I,N I M Q,P F J O,P E F G,N K M Q,N K M O],[k L O A,k O L A,k K F G,k K F T,k E Q R]), ([N D L M,P D F I,P F K L,P B D G,P A B D,N I L S,P G K M,N D G K,P M Q R,P I J O,P G I K,P A D G,P G I M,N I L M,P F J K,P F J O,P E F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O J A,k O R G,k O R I,k B S D,k J D S,k J E J,k A A J,k D K F,k B S B,k D G I,k J D I,k O T B,k F R F,k F R G,k O T A,k A G J,k E F K,k K B G,k K B K,k J E Q,k E S A,k B I A,k K D K,k B G T,k E D K])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P G I L,P M Q R,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k O J A,k O R G,k O R I,k O S D,k O S L,k B S D,k B L J,k A A J,k F O M,k M M G,k M O F,k A Q D,k D R E,k E D S,k E L L,k E L M,k K A F,k B S B,k B O J,k G R K,k J F Q,k M O A,k M O E,k M S L,k M T A,k E M A,k M K S,k A Q B,k M M Q,k M M R,k G R L,k B D R,k E R I,k E L Q,k E R M,k E R R,k E R S,k F D O,k E B R,k B I S,k O S O,k F S M,k O T D,k G A J,k I M S,k A G J,k F F A,k K B K,k K B F,k E Q R]), ([P B D G,P A B D,N G I L,P L Q S,N I L M,N G M Q,P E F G],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k O B G,k E J Q,k E L R,k F J O,k O R G,k O R I,k B S D,k A A J,k A G B,k F S I,k F S J,k B S B,k G J O,k I M S,k J F Q,k F T G,k F K O,k M G G,k F T I,k J M L,k J M M,k K F F,k K A I,k G A B,k K A O,k K G O,k L M B,k F D E,k K R L,k F D M,k E S L,k E D K,k M B I,k M F O,k F S M,k K J O,k M T A,k E D R,k E M F,k L S R,k O G Q,k O I O,k F T O]),
  ([P F J O,P D I L,P I L S,P L M Q,P M Q R,P E G I,N O Q R,N B E F,N G M Q,N F G M,N E G K,N G K O],[k L M A,k E G M,k L E D,k F R F,k D M S,k O A R,k J J L,k G F Q]), ([P J K M,N G I L,N I L M,P E F G],[k A A A,k A A K,k A A O,k A A R,k F J O,k M B I,k O R G,k A A J,k I M S,k J F Q,k K G F,k F D E,k K A I]),
  ([P D I L,N F J O,P E F G,N J K M,P D E F,N B D G,N G I L,P J O Q,P I L S,P A B D,P L Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k F T O,k I M G,k F B S,k A A J,k M D D,k J O O,k E E B,k E G D,k G S L,k F F R,k M T A,k I J R,k I L A,k F D D,k K A I]), ([N F J O,N B D G,P D E F,P E F G,N J K M,N G I L,P I L S,P A B D,P L Q R,N O Q R],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k F G L,k B S D,k F B S,k A A J,k E D G,k O T J,k G R G,k A R D,k K D E,k K A I,k F F R,k F D D,k M T A,k M F O]),
  ([P A B D,P I L S,P M Q R,P E F G,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D A S,k O J A,k O R G,k O R I,k O S D,k B S D,k D K Q,k A A J,k A K A,k D K F,k B M K,k E S R,k F B R,k F J O,k F J Q,k F J R,k O T I,k D J G,k F K K,k A S L,k G R G,k I M S,k J F T,k D J D,k G S I,k M G E,k M G G,k M G I,k K F F,k B I I,k O T F,k B G B,k L M B,k O T K,k E D K,k B F F,k B J K,k L M A,k F D D,k F D F,k B I S,k F R G,k M F O,k B O J,k M S T,k G R L,k O I O,k F D O,k F T O,k K F L,k J O O,k O T G]), ([P I L S,P M Q R,P E F G,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k A A S,k O R G,k O R I,k O S D,k O T L,k B S D,k D B F,k A A J,k D K F,k F B R,k F J O,k F J Q,k F J R,k F J S,k O T I,k D L R,k D L S,k D M B,k D J Q,k G R G,k I M S,k J F T,k D J D,k M G G,k D M Q,k K F F,k G L Q,k D S S,k J J E,k G K K,k K A I,k F D D,k F D F,k M F O,k B O J,k M T A,k M T B,k G R L,k F A M,k F F R,k D E B,k F D O,k K B T,k G S L,k G L A,k G L B,k D J M,k O A R,k F Q K,k F B I,k F Q L,k F R F,k M E D,k K Q M,k K J F,k D S D,k G K F,k J I R]),
  ([P M Q R,N I L M,P E F G],[k A A A,k A A B,k A A G,k A A K,k A A R,k O J A,k O R G,k O R I,k O T E,k O T M,k A A J,k F J O,k O T I,k B M Q,k M M G,k I M S,k M G G,k M T A,k M T B,k K F F,k F F R,k F K Q,k D E B,k B G B,k G S L,k B O K,k F Q M,k F E I,k B O J,k M E S,k M E T,k G R L,k F R G,k F D O,k L L L,k M E R,k E R R,k M R M]), ([N J K M,N A B D,N Q S T,P E F G,P D E F,N I L S,N M Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k F Q F,k B S D,k M M G,k A B B,k D L R,k A A J,k D M A,k D M B,k B S B,k M O A,k M O E,k M T A,k I F F,k F A M,k F F R,k F K Q,k I B L,k K B J,k G S L,k B O K,k F R R,k D M S,k B O J,k D B I,k G M A,k F D O,k M D E,k G L T,k F B K,k F B Q,k M M Q,k O L G,k E R R,k E K O,k F E O,k K I M,k G M D,k D S A,k E R A,k J I R,k G J T,k G K B,k G K D,k G K I,k D R E,k A Q B,k K G M,k A E E,k D M K,k M E L,k A G L,k G G B,k G L G,k K Q I,k F O T]),
  ([P B D G,P J K M,N A B D,P E F G,N I L M],[k A A A,k A A B,k A A K,k A A O,k A A S,k O J A,k O R G,k O T O,k A A J,k D M B,k O D T,k F O I,k J F Q,k E R I,k I G M,k K B L,k K G B,k F S A,k A G J,k G L K]), ([N A B D,N I L S,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A K,k A A O,k O J A,k O R G,k O T O,k B S D,k A A J,k F O I,k O T Q,k B S B,k M O A,k B S I,k O T I,k O T R,k B S F,k G R E,k A B J,k D M G,k F B Q,k D O Q,k I J D,k K G D,k J S K,k F S A,k G L K]),
  ([N B D G,P I K M,N K M R,N I L S,N I L M,P E F G,P G I L],[k A A B,k A A D,k A A K,k A A O,k A A R,k B S T,k O J A,k O R G,k O R I,k O T O,k O T S,k E D S,k A A J,k B L R,k A K A,k G R E,k F O I,k A Q J,k M O A,k A K M,k F B K,k F B Q,k O E T,k M M Q,k G T J,k I J D,k K G D,k A Q E,k I K K,k E G K,k F S A,k G A I,k I M S,k G F S,k I K M,k J S B,k E T Q,k F E A,k J L J,k J R O,k D M S,k D M T,k G S L,k L E D,k O O L,k F G L]), ([N D G L,P F I L,P D E F,N I K O,P D F I],[k A A A,k A A B,k K B F,k B S D,k E Q R,k B S B,k K B K]),
  ([P J K M,N I L S,P E F G,N I L M],[k A A A,k A A D,k A A K,k A A O,k A A R,k A A S,k O J A,k O R G,k O T I,k O T O,k O T S,k B S I,k M M I,k A A J,k B L J,k G R E,k F O I,k B S F,k D I K,k J F Q,k M O A,k M O E,k G R K,k D I J,k F B Q,k F B T,k B D R,k D I G,k E B R,k O T T,k O D T,k E R I,k L K F,k Q A A,k A G J,k F S R,k F S S,k G A I,k M E A,k K F T,k F S A,k E Q R,k M G L,k K F G,k F F K]), ([P I K M,P G I K,N J K M,P D E F,P D F I,N Q S T,P A B D,P B D G,P K M Q,N I L S],[k A A B,k A A D,k A A K,k A A O,k A A R,k F S D,k J D F,k M E A,k D D A,k A A J,k J D E,k K A F,k D L B,k F S R,k J D I,k E R L,k F Q K,k Q A A,k B I S,k L S K,k K B G,k E S A])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N I K M,P B D G,N Q S T,P A B D,P K M Q,P G K M,N I M O,P D F I,P D E F,P D E I,N K M O],[k A A A,k A A B,k F S O,k F A A,k F E O,k B S D,k K A M,k B S B,k E R A,k I A R,k K B I,k F R R,k A G J,k F S S,k G A L,k M G Q,k K Q I,k F O T]), ([P B D G,N I L S,P E F G,P D E F,N Q S T,N J K M,P A B D,P K M Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k A B I,k M M G,k A F D,k A A J,k A F M,k A B S,k M O A,k M O E,k M T A,k A D D,k F K Q,k B O K,k G G T,k G I J,k B O J,k B A F,k B D R,k F S M,k E A R,k E B R,k E M F,k B R D,k Q A E,k B R J,k M M S,k Q A D,k F T B,k O A S,k E L Q,k E M I,k F S E,k M F A]),
  ([N I L S,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k O J A,k O R G,k O T O,k O T S,k Q A B,k B S D,k M M G,k A A J,k A K A,k F Q F,k B S B,k D K J,k M O A,k M T A,k Q A F,k D K I,k F F R,k F K Q,k E D S,k O E T,k G S L,k B O K,k G R J,k A K S,k B O J,k B D R,k I D B,k G R L,k F D O,k G E T,k I A F,k I K E,k I K G,k K R D,k B A O,k O A S,k E T S,k M F A,k G R E,k O T T,k F B Q,k F A A,k F E O,k I I T,k O G D,k F R R,k J S D,k G A L]), ([P G I K,P K M Q,P E F G,P A B D,P D E F,P D G I],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A R,k G R D,k A Q F,k I J D,k B L I,k B S D,k A A J,k A M A,k F B J,k B T A,k B O K,k B S B,k I F F,k B S F,k O J A,k B O J,k G E O,k I I T,k I J A,k G R L,k F R R,k M T A,k F A A,k F D O,k F E O,k F F R,k K R D,k G S L,k G A L,k O G D,k J S D]),
  ([N I K M,N G I K,P E F G,P D E F],[k A A A,k A A B,k A A K,k A A R,k F B O,k F J F,k A A J,k G R G,k J F G,k M T A,k I L A,k M F O,k K A I,k F D D]), ([P F G I,P K M Q,P E F G,P A B D,N I L M,N B D G],[k A A B,k A A K,k A A O,k A A R,k A S Q,k O R G,k Q A G,k A A J,k A S O,k A K A,k G R D,k G R E,k G R G,k A J S,k Q A J,k F J O,k O T I,k M G E,k J G M,k O A I,k E E F,k F F R,k F K Q,k A M G,k B I T,k G S L,k B O K,k B I S,k B O J,k O I O,k G R L,k F T O,k F D O,k J O O,k I A F,k M D E,k D M S,k E G M,k G F M,k J J L]),
  ([P K M Q,N B D G,P A B D,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k O J A,k O R G,k Q A G,k Q A K,k E D S,k A A J,k A K A,k D S Q,k F B J,k F B R,k Q A I,k D K J,k J G J,k A Q J,k B M O,k G E Q,k G T M,k F B O,k F B Q,k D K I,k A Q I,k B M M,k A D Q,k B A J,k J G M,k I L S,k M L E,k F T O,k G R M,k E T L,k I K O,k F E A,k O A I,k I J J,k M K O,k M L G,k F F R,k I K R,k G S L,k L L S,k E R O,k D Q T,k E S A,k L L Q,k A K I,k J Q L,k F R E,k D M S,k I D A,k I K E,k E I F,k J K T]), ([N B D G,P A B D,P E F G,N I L M],[k A A A,k A A D,k A A K,k A A O,k A A R,k O J A,k O R G,k O T O,k Q A G,k Q A L,k E D S,k A A J,k F O I,k F I E,k F Q F,k F S A,k J F Q,k O T I,k A Q J,k B L J,k B M O,k G E Q,k I K M,k G R K,k B M M,k F D E,k G R M,k F E A,k L K A,k I M S,k B J G,k E R I,k K F J,k K G E,k B J F,k J K E,k D S F]),
  ([P J K M,P A B D,N I L M,P E F G],[k A A A,k A A D,k A A K,k A A O,k A A R,k A A S,k O R G,k O T I,k O T O,k Q A B,k Q A M,k A A J,k B L J,k G R E,k B M O,k O D T,k D K J,k J F Q,k G R K,k B M M,k D K I,k E R I,k B D R,k F S S,k G R M,k L J T,k L K F,k E B R,k L K A,k J D R,k G S D,k Q A A,k E R A,k M L E,k M L J,k M I G,k K M G,k F T D]), ([P E F I,N K L Q,P G I Q,N G S T,P G I L,P F K O,P D E F,P I Q S,P I L S],[k A A G,k A A M,k A A O,k G S J,k G S D,k L R M,k L M M,k M J J,k J D O,k F R Q]),
  ([P I K O,P G I L,N I L M,P D F I,P E F G,P F J K,N E F K,P A B D],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k O I R,k O R G,k O T E,k Q A G,k Q A M,k Q A O,k A A J,k G R E,k M L J,k B M O,k A B I,k F S E,k F Q F,k J D I,k M O O,k F B J,k B M M,k G D B,k E L O,k B O F,k J G J,k G R M,k J G M,k F T D,k G R Q,k E S A,k F A M,k F Q E,k K M G,k L Q E,k K M I,k L L K,k L L S,k J Q S,k F R R,k E D K,k E I E,k L T D,k G R R,k Q A Q,k E Q S,k E R A,k I G A,k M L G,k M J M,k F R D,k M Q E,k L F E,k I G G]), ([P G I L,P F J K,P E F G,N I L M,P A B D,P D F I,P F K L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A R,k A A S,k O R G,k O R I,k O T E,k Q A G,k Q A M,k Q A O,k O J B,k B S D,k M K B,k A A J,k G R E,k G S L,k D K F,k B M O,k B S B,k F B J,k B M M,k J G J,k F S S,k E R O,k K B G,k K B K,k K B L,k Q A R,k A F S,k B I A,k O G S,k Q A A,k E F E,k B G T,k D F I,k I S Q,k M T A,k E D K,k O A I,k B A B,k K S D,k G E F,k I G T,k E S J,k F T F,k M S K,k J D O,k L M J,k L M O,k F R D,k D R B,k M J M,k K J J]),
  ([N E F J,P A B D,P E F G,N I L M],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k A S S,k A T B,k O R G,k Q A G,k Q A M,k Q A O,k A A J,k B D R,k E B L,k D D A,k E R G,k E B R,k E R L,k E T F,k B I S,k B O J,k Q A S,k B L Q,k E J Q,k E L R,k Q A J,k A G B,k F S J,k J G M,k F T O,k M G E,k K I F,k O I O,k B F M,k E D K]), ([P A B D,N I L M,P E F G],[k A A B,k A A D,k A A K,k A A R,k O R G,k Q A M,k Q A O,k Q A T,k A A J,k G S L,k K A F,k F F R,k F S D,k J G M,k Q A J]),
  ([N F J K,P B D G,P D E F,P E F G,N J K M],[k A A A,k A A D,k A A E,k A A K,k A A R,k E R G,k F F R,k B G F,k A A J,k K A F,k F E M,k J G M,k G J T,k Q A J]), ([P B D G,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k O J A,k O R G,k O T O,k Q A G,k Q B A,k A A J,k A B B,k D L R,k D M B,k O T R,k J F Q,k D D A,k F Q F,k Q B B,k G S L,k I G J,k I G K,k K B L,k K D E,k A S S,k D M S,k F R R,k M T A,k E T D,k E T F,k G K I,k D D M,k F A M,k G K B,k B O J,k E R O,k A Q B,k G M A,k D M K,k F D O,k G K T,k G L B,k M D E,k B M O,k G K A,k B M M,k E L L,k K A K,k G M B,k M E A,k L L Q,k E K O,k F E O,k F R D,k F R E,k A G L,k L L M,k M T M,k G L G,k M L A,k K I M,k E R R])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P F J K,N A B D,P D I L,P L Q S,P B G I,N F I L,N Q S T,P D G K,P K M Q,P E F G,P D E F,N J L M,N A E F],[k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k G S L,k A B B,k A A J,k D M B,k A S S,k D S B,k D M S,k I K K,k I G K,k D O A,k E T F,k M T A,k B O J,k G M A,k F D O,k G O A,k I K E,k D S L,k F R E,k L M J,k G K T,k G Q M,k J J D,k E S S]), ([P J K M,N I L M,P E F G],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k O R G,k O T I,k Q A B,k Q A O,k Q B D,k A A J,k B L J,k D M A,k D M I,k J I R,k J F Q,k G R K,k I F F,k F D E,k D S A,k K G E,k G S D,k I M S,k F F A]),
  ([N I L M,P E F G],[k A A A,k A A B,k A A D,k A A K,k A A R,k A A S,k O J A,k O R G,k O T O,k Q A G,k Q B A,k Q B D,k Q B F,k B S D,k A A J,k D M A,k D M E,k A B J,k D M J,k J I R,k D D A,k F Q F,k B S B,k I F F,k I I R,k D O Q,k D S A,k D S I,k G S D,k K D S,k F F A,k O A I,k Q B E,k F F R,k J G M,k M T A,k Q A J,k G Q J]), ([P B D I,P E F J,P D E F,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k Q B G,k G K K,k K A F,k A A J,k D A G,k K A I,k A G D,k J F Q,k M S L,k D D B,k G K S,k G Q L,k F D G,k K B O,k F B S,k F G D,k G R G,k M F T]),
  ([P J L M,N G I S,P E F G,P D E F],[k A A A,k A A B,k A A E,k A A K,k A A O,k B S D,k A A J,k J F Q,k M S L,k D D B,k I L F,k M F T,k K A I,k F D G]), ([N F J K,P D E F,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A K A,k Q B G,k A A J,k B T A,k D A E,k D A G,k D K J,k J F Q,k M S L,k J G M,k F M A,k D K I,k B J G,k D D B,k E R I,k D A R,k F F R,k G R L,k B J L,k K A F,k Q B I,k D A Q,k I J I,k E E S,k E E T,k D T K,k E S S,k F B S,k G F K,k I M E,k I M F,k A R K,k G T O,k G R F,k G R G,k J O O,k A E B,k M S J,k M G E,k Q B J,k E G G,k D R G,k D S R,k F L E,k G T E,k J J E,k G R K,k G A J,k F D E,k G T T,k M D T,k M F Q,k M S S,k M T R,k I M B,k F G Q,k F I K,k M G A,k I M K,k E G L,k M D I,k J J L,k J S B,k F G B,k D M T,k I K L,k M T S,k L F O,k F I R]),
  ([P D I L,N O Q R,N J L M,N G K O,P E G I,P D E F,P E F G,P F G I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A K A,k Q B G,k Q B K,k G R E,k K A D,k K A E,k A A J,k A R L,k B T A,k D A G,k G S L,k F J T,k A M T,k M S L,k J G M,k F M A,k I I M,k D A R,k G F K,k G K S,k I B F,k I M F,k G R L,k D A Q,k J J O,k J O O,k E G T,k F D O,k D S D,k D S G,k D M S,k G T E,k G B J,k J J L,k E G M,k I A F,k I A G,k M S S,k I M B,k F I K,k L Q D,k I M K,k F R F,k L G G,k M T S,k F D S]), ([P F K Q,P M Q R,P Q R T,P B D I,P A B D,N D I M,P D F K,P K Q S],[k K K M,k K S K,k M R K,k G A D]),
  ([N G I S,N J L M,P E F G,P D E F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q B G,k Q B K,k A A J,k B T A,k D A G,k G S L,k J B L,k M G E,k M S L,k J G M,k F G T,k F M A,k A S S,k D A R,k M F M,k G R L,k E T E,k D A Q,k E S S,k F B S,k B F O,k M F O,k G R F,k G R I,k B F M,k M T D,k M D S,k E D K,k Q B L,k M S R,k E E S,k K B M,k K B Q,k K D E,k D B G,k F E A,k E S A,k D M B,k E D G,k M I O,k F T R,k F T T,k K E Q,k K O E,k M S S,k M G F,k F Q Q,k F Q R,k M G I,k D L A,k L L T,k L M A,k F Q M,k F R F,k Q B M,k E S E,k M T G,k M T S,k M I I,k K S J,k G A D]), ([N I M Q,N D I M,P I L M,P G I L,N E F K,P A B D,N F I M,P F J O],[k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k E F A,k E O E,k E O F,k K F D,k L O A,k B T A,k A A J,k L O B,k D K O,k A G F,k J G O,k M S L,k E D K,k J D L,k E S B,k J D M,k K K M,k M S J,k E S E,k F R F,k M T G,k M T S,k M J F,k K R T,k F T F]),
  ([P B D I,P G I L,P I L M,P D F L,P L Q S,P G I M,N E F K,P A B D,N F I M,P F J O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k F T L,k D A E,k D A G,k M K B,k A A J,k A Q I,k F F J,k D F I,k M S L,k A Q J,k D K I,k E S A,k D A R,k M I F,k A G F,k J D L,k D A Q,k F T D,k F T R,k Q B Q,k D A I,k J D S,k J D Q,k F R K,k J D K,k K M J,k F S A,k L S B,k K M I,k E D K]), ([N J L M,P D E F,P E F G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q B G,k Q B K,k Q B O,k A A J,k D A E,k D A G,k G S L,k G R G,k D K J,k M S L,k F G T,k A T B,k F B S,k F B T,k D K I,k D A R,k B D R,k I J I,k M I D,k M I F,k B M G,k J D L,k D A Q,k E B R,k D R E,k E D S,k G R Q,k M S J,k I F S,k G F A,k L Q E,k B I J,k D T A,k E Q T,k K B G,k K B L,k M S R,k B I I,k G S F,k D M B,k E D G,k E D M,k F T A,k F T D,k Q B R,k E E S,k E E T,k G F K,k K M M,k K S B,k A D R,k F Q Q,k F T F,k I M K,k M J F,k L O A,k L O B,k F R F,k D R A,k M J O,k M T G,k K J M,k E S E]),
  ([P D E F,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q B G,k Q B K,k Q B S,k B S D,k A A J,k D A E,k D A G,k B I T,k Q B J,k D K J,k M S L,k F B A,k B J J,k G R G,k D K I,k I G S,k J A O,k L T B,k M O G,k M O L,k B J I,k F B S,k F B T,k J B M,k D M B,k E D G,k E B R,k G R R,k B O A,k B O F,k G T E,k I J I,k F R M,k M S J,k I F S,k M J F,k G R Q,k A T T,k E D S,k M J I,k E Q T,k L Q F,k F T A,k G S F,k F R K,k L R K,k D B O,k E D K,k L O A,k F R F,k M J O,k M T G,k K J M,k E S E]), ([N J K M,N D E I,P E L M,P E F G],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k Q B G,k Q B T,k B D F,k E A R,k A A J,k E A D,k B A F,k I S Q,k M S L,k B A G,k E K T,k F K Q,k I O S,k I R A,k J R G,k I O J,k E I T,k F B S,k G D Q,k J O L,k J J F,k D O I]),
  ([P F J O,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k Q B G,k Q B T,k A A J,k D A G,k E A D,k E A E,k J F Q,k M S L,k F G T,k I Q K,k L E K,k L E R,k B J G,k I O S,k I B F,k I S J,k B G M,k E I T,k E A R,k E A S,k Q D A,k B A F,k I S G,k I Q J,k B A G,k M T R,k I R A,k E L F,k F L R,k F B S,k A J Q,k L K O,k J O L,k J R G,k D O I,k G D Q,k J J F]), ([P F J K,P D E L,N F G J,N G I L,P B F I,N F J O,P I L M,P E F J],[k A A B,k A A E,k A A K,k A A O,k L B J,k L J Q,k A A J,k B B L,k M S L,k B B J,k I B F,k G D Q,k J O L,k J J F,k D O I])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P A B F,P E L M,P I L M,P G J L,P B F J,N A D E,P F G I,P B F G,N A E F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k J J S,k G B Q,k J J M,k A B Q,k D A G,k A A J,k J F Q,k M S L,k G B M,k G F K,k M F T,k K B T,k E L D,k E I B,k A I S]), ([N D I L,N G I S,N O Q R,P D J K,P E L M,P D E L,P A B D,P G J K,P J K M,P D G I,N B D L,N F J K,P E F O,N G J O,P D E J],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A L O,k B E Q,k B O R,k B O K,k K B T,k K D F,k E E S,k K I E,k A A J,k I D D,k A L M,k F D R,k E E B,k D K J,k M S L,k D I J,k A G I,k A G J,k F S G,k D K I,k G D Q,k K S I,k M F T,k M F S,k E K K,k K R O,k M D T,k I D F,k A D J,k G A D,k L J A,k B R O,k M S S,k F Q S,k M I I,k D R D,k F T A,k I D E,k M I J,k F Q Q,k B R T,k K J O,k K J Q,k F I R,k F A Q,k M T G]),
  ([N G I S,P D J K,P E F O,N F J K,P G J K,N G I M,P E L M,P D E L,P E G I,P A G I,P I L M,N O Q R,P A B D,P D G I,N E G J,N F G O,N F J O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A L O,k B M I,k B O K,k D A G,k M K B,k E A L,k A A J,k A L M,k E J R,k F J T,k D F I,k M S L,k I D I,k F F R,k G A J,k G D Q,k I D G,k M F T,k M F Q,k M T R,k F E J,k F G Q,k I A O,k M G A,k B A L,k E G L,k D Q I,k Q D F,k A G Q,k A R J,k G F K,k A G B,k J J L,k E E B,k D O F,k D O G,k I J T,k J S E,k M S S,k G O K,k F Q Q,k I M K,k M D I,k F A Q,k L G J,k M T S,k F I R]), ([N G J O,P D I M,P E F O,N F J K,P G J K,N G I M,N O Q R,P E L M,P D E L,N B D L,P J K M,P E G I,P G I S,N B D G,N E G J],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k B E Q,k B O R,k E E B,k B A M,k E G L,k B O K,k A A J,k F D R,k I J R,k I J T,k I K A,k B A L,k G B A,k J R T,k M S L,k D I J,k M S S,k D O F,k B M L,k F B S,k I D G,k I K D,k I K B,k I D E,k J S E,k B E L,k M T R,k F Q Q,k L J A,k B G A,k I M K,k M B E,k M D I,k F A Q,k L G J,k M T M,k F I R]),
  ([P D I L,P G I S,P A B D,P F G I,P B F G,P A F G,P G J K,P I L M,N G I M,N G I O,P E F O,N F J K,N O Q R,P E L M,P D E L,P E G I,N F J O,N B D G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A R L,k F G L,k M B M,k D A G,k J O L,k A A J,k A R K,k D F I,k M S L,k F F R,k G A J,k I B F,k I D G,k L B K,k Q D I,k B L M,k M D J,k I M K,k F R K,k I D E,k M S S,k M D T,k G I F,k M O K,k M O M,k M T R,k F G Q]), ([P D I Q,P I J O,P A B D,P D Q S,P I L S,N F J O,P B D I],[k A A I,k A A K,k A G S,k F T O,k F T T,k A A J,k G A Q,k E M R,k D B G,k M O M,k O A O,k F G Q]),
  ([P G I S,P E L M,N O Q R,P D E L,P E F O,P D F K,P A B D,N F J O,N G I M,N G I O,P G J K,P F G I,P B F G,P A F G,P I L M,N F J K,P E G I,P B F K,P D G I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k F G L,k B O B,k G O R,k B E Q,k F S J,k B M J,k D A G,k A A J,k D A M,k A M K,k Q D J,k E E G,k F G T,k M S L,k L A J,k A L F,k E E S,k K D F,k G D Q,k L B K,k E E B,k D Q D,k B L M,k M D J,k Q D K,k K M S,k K O D,k F R K,k M D Q,k M R K,k I A K,k F I R,k F R Q,k L F Q,k I K R]), ([P E L M,N O Q R,P G J K,N G I M,P D E L,P E G I,P A G I,P I L M,N F J K,P D G I,N F G O,N F J O,P G J L,N G I O,P F G I,P B F G,P A F G,N D E F],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k A L O,k B M I,k D A G,k D L O,k E A F,k E A J,k J O L,k A A J,k A L M,k M B K,k I Q M,k M S L,k E J B,k E D K,k G A J,k G D Q,k I B F,k A D J,k L B K,k A D G,k Q D E,k D O O,k Q D L,k M F T,k Q D G,k E L D,k E F F,k A G T]),
  ([P M Q R,N D I S,P A B D,N G L O,P J O Q,P D J O,P G J O,N G I S,P I M Q,P I L M],[k A A E,k A A G,k A A K,k A A O,k G J L,k J I A,k M G I,k A A J,k M D Q,k K J R,k M S L,k J M K,k K S R,k E E G]), ([P G J O,N G I S,P G J K,N F J K,P I L M,P A B D,N G L O,P J O Q,P D E G,P E G I,P D J L,N F J O,N G I M],[k A A B,k A A E,k A A I,k A A K,k A A O,k B E Q,k B Q E,k G T K,k M D J,k M B O,k D A E,k D A G,k A A J,k F B S,k M B K,k F K F,k D F I,k M G A,k M G E,k M S L,k E J B,k D K I,k F D O,k F F R,k F G Q,k D S R,k M F T,k M G D,k M F Q,k F G D,k M T R,k J R A,k G J J,k I M F,k M Q T,k M R I,k I D G,k J M E,k E E S,k G I G,k E F F,k E F I,k G A D,k M D T,k Q D O,k M S S,k D G T,k F B F,k F G B,k J I D,k K S T,k O A B]),
  ([P B D G,P L M Q,N G I S,P A B D,P I L M,P G J K,P J K M,P D G I],[k A A I,k A A K,k A A O,k F S G,k D A G,k A A J,k M D T,k M S S,k G J I,k M G F,k J M D,k E M G]), ([P L M Q,N G J O,P G J K,P J K M,P I L M,N G I S,P A B D,P D G I],[k A A B,k A A K,k A A O,k Q D R,k A A J,k E E B,k I J T,k K D F,k M S S,k I M B]),
  ([P D G J,N K M S,P G J K,N G I M,N F J K,P Q R T,P M Q R,P I L M],[k A A B,k A A E,k A A G,k A A K,k A A O,k F F T,k K D F,k A A J,k K F E,k M S L,k I M K,k I M F,k M D I,k M T S,k F G B]), ([P M S T,P B D G,P A B D,N G I T,P I L M],[k A A E,k A A I,k A A K,k A A O,k D A G,k A A J,k M S L,k G J J,k M I O,k J M D,k E M G]),
  ([N G I S,N O Q R,N F J K,P A B D,P I L M,P D G I,N G I M,P G J K,N E L M,P E F O,P E F K,N G L O,P D E G,P E G I,N F J O,P G J L],[k A A B,k A A E,k A A I,k A A K,k A A O,k B M I,k F G L,k G T T,k M B O,k D A G,k A A J,k D T K,k D F I,k M S L,k F F R,k M F T,k M F Q,k E O J,k Q D Q,k B A M,k Q D S,k B A L,k F B F,k F B G,k L G S,k L G T,k E B B,k F I R,k Q D T,k D R F,k E E B,k A E B,k F S K,k G F K,k Q E A,k K B T,k D L A,k M T S,k F I I,k F A Q,k M F R]), ([P M Q R,N B D G,P G J K,N F J K,N G I M,P J O Q,N I S T,N O Q R,N E L M,P E F O,P I L M],[k A A E,k A A G,k A A K,k A A O,k B T A,k J I A,k A A J,k J G O,k L G T,k M S L,k F F S,k F I R,k M R I,k M R K,k M D I,k M D J,k F G B,k E E B,k M T S,k I K A])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D G J,P L M Q,P I L M,P G J K,P J K M],[k A A B,k A A K,k A A O,k I J T,k K D F,k A A J,k I M B,k M S S]), ([P G I Q,P D Q S,P A B D,N F J O,P I L S,P I J O,P F G I,P B F G,P A F G],[k A A I,k A A K,k G O O,k G O Q,k K A B,k A A J,k F J T,k D B G,k G A Q,k M O M,k O A O,k F G Q]),
  ([N O Q R,P B F G,P G J K,P F G I,P E F G,P A F G,N G I O,N F J K,P E G I,P D G I,P G J L,P D E L,P A G I,N F G O],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k Q B G,k Q B T,k Q D B,k B M J,k J O L,k A A J,k B T A,k D A G,k D L O,k E A F,k E A J,k F G L,k M S L,k J G M,k D A R,k I B F,k F F R,k D A Q,k L B K,k G I E,k E A L,k Q D M,k B B I,k Q E B,k F S J,k G I I,k L A I,k E E G,k Q E D,k F A K,k F B F,k D A I,k M R F,k Q E E,k E E B,k B L M,k Q E F,k M D S,k M D T,k M S R,k F R T,k M S S,k M T O,k M R J,k I K M,k F G Q,k E T Q,k M E K,k I A L]), ([P D E L,N G I L,N F G J,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q B G,k Q B T,k Q D B,k B S D,k B D R,k B M K,k D T K,k E L S,k E S S,k F B S,k F J T,k A A J,k B T A,k D L O,k E A E,k B F G,k E B R,k D K J,k J F Q,k J G F,k M S L,k J G M,k D K I,k F D E,k F D G,k I F S,k E I T,k Q D D,k D T E,k E J B,k F F R,k A E L,k A J D,k J E D,k Q E G,k M S J,k M T D,k I J R,k M F O,k F S J,k G I I,k E E B,k M R G,k J E G,k M T Q,k F G O]),
  ([N G I L,N F G J,P E F G],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k Q B G,k Q B T,k Q D B,k Q E I,k F B S,k F J T,k A A J,k D A G,k E A F,k E D G,k E B G,k J F Q,k F G T,k I Q M,k K A R,k B B O,k G I D,k J R B,k E J B,k B B Q,k D O O,k A J D,k A E K,k J J Q]), ([N D I M,P G I L,P I L M,P A B D,N F J K,P E F O,P D E M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k B M I,k K F D,k A L I,k D A E,k D A G,k M K B,k A A J,k E D S,k E O B,k D F I,k J F Q,k M S L,k D K I,k F F R,k G I R,k J D M,k M I F,k J D L,k J K K,k F T D,k M S J,k E F F,k K M Q,k M S S,k J D K,k F R K,k J D S,k K K T,k L G F,k F G B,k F I R,k M T G,k M T S,k M J F,k K S E,k F T F]),
  ([P Q R T,N D G M,P D J K,N F J K,N G S T,P M Q R,N L M T],[k A A E,k M J O,k M T G,k K J Q,k F G B]), ([P G I L,P E F O,P I L M,P A B D,P D F J,N F I O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k B M I,k D A E,k D A G,k M K B,k A A J,k B M G,k F R J,k D F I,k J F Q,k M S L,k D K I,k D A R,k G I R,k I J I,k I R A,k M I D,k M I F,k J D L,k D A Q,k J K K,k D R E,k E D S,k B A G,k M S J,k E F F,k G F A,k F T A,k F T D,k B A F,k F F M,k K B L,k K M O,k E A R,k F F R,k I B F,k K M E,k K M Q,k B B T,k M S S,k E B I,k J D K,k Q E K,k F R K,k F T R,k E E S,k K S B,k F T F,k M J F,k Q E L,k F I R,k F R Q,k L G A,k I M G]),
  ([P B D G,N L M O,P D G J,P A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k F S L,k J K L,k B S D,k A A J,k F L E,k M S L,k G J F]), ([P J L M,P E J L,P E F G],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k Q B G,k Q B T,k Q D B,k B S D,k A A J,k I S O,k D L O,k E A D,k E A J,k E D G,k J F Q,k M S L,k F M A,k I O Q,k D D B,k D E S,k I B S,k I S E,k B G J,k D E T,k E A R,k Q E M,k I B F,k Q E J,k L B I,k I O L,k J O Q,k B O T,k E I K]),
  ([P M Q R,P G O Q,P E F G,P B F J,P F O Q,N Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k O T O,k Q B T,k Q D B,k B S D,k A A J,k D A G,k J I A,k D L O,k E A D,k E A J,k E D G,k M S L,k D F M,k I O Q,k L G T,k F R Q,k A J I,k B G J,k J G G,k Q E M,k L G K,k F B S,k Q E J,k Q E Q,k F G D,k F L E,k J R A,k L B G,k G D Q,k I D J,k I B F,k L I E,k J J F,k J O L,k D O K]), ([N M Q R,N Q R T,P E F G],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A R,k D K T,k Q B G,k B S D,k A A J,k D K R,k D A G,k D K J,k F R M,k D K I,k I S I,k J D L,k J G D,k Q E J,k F L E,k L B G]),
  ([N O Q R,N Q R T,P B F J,P E F G],[k F I R,k F M R,k Q E S,k Q E R]), ([P L M R,P E F G],[k A A A,k A A B,k A A I,k A A K,k A A R,k Q B G,k B S D,k A A J,k D A G,k D K J,k D K I,k I S I,k J D L,k J G D,k Q E J,k F L E,k L B G]),
  ([P G J L,P E F G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q B G,k Q B T,k Q D B,k Q F A,k A A J,k D L O,k E A D,k E A J,k E D G,k M S I,k M S J,k J F Q,k M S L,k I O Q,k I O S,k B G J,k E I T,k Q E M,k Q E J,k B F B,k I O J,k L B G,k I O O,k E K D,k F K Q,k B B L,k I B F,k I S J,k J R E,k B B J,k E A R,k A L O,k G D Q,k I S B,k I S D,k A L M,k J J F,k M S S,k G A J,k D O M,k I D E,k J S J,k Q E T,k F M L,k M T S,k I D L,k F G B,k L I T]), ([N I S T,N F G K,P D G K,N D I M,P Q R T,P M Q R,P J L M],[k A A A,k A A B,k A A E,k M R K,k B S D,k K K R,k M R B,k F D S,k M T G])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q B G,k Q B T,k Q D B,k Q F A,k Q F B,k B S D,k A A J,k D A G,k D L O,k E A F,k E D G,k F M D,k M S I,k M S J,k B L J,k B O K,k F L G,k B S L,k J F Q,k M S L,k Q E J,k Q E Q,k B Q A,k D D B,k E M D,k D E S,k I G S,k I L F,k J G E,k M O G,k M O L,k E B A,k L B L,k B O T,k Q E O,k D E R,k E J D,k F D O,k E I K,k E E F,k Q E T,k J Q B,k F T R,k F T T,k K O J,k M S S,k J G B,k F R K,k F R L,k J G K,k Q F D,k D L A,k G A D,k K S G,k K S O,k L G L,k M T S,k F I I,k F D S,k K S Q]), ([P B F J,N D I M,P Q R T,P F G K,P F K Q,P M Q R,P J L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k D K S,k J I F,k B S D,k A A J,k E A B,k F M B,k B S O,k J G A,k J F Q,k M S L,k B S M,k J G K,k D A F,k D D B,k D E S,k G Q F,k J G E,k A R L,k E E T,k D E R,k B J M,k E R M,k D L A,k K D B,k B J F,k G S R,k D L T,k E D K,k L O G,k Q B M,k F M K]),
  ([N B F J,P J K Q,P M Q R,P J L M,P Q R T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k Q F E,k J I F,k B S D,k A A J,k E A B,k M K G,k J F Q,k M S L,k D D B,k E J B,k J A O,k M O G,k E J D,k E B R,k L T K,k I F S,k E Q T,k G S F,k G S K,k L M T,k M R K]), ([N D I M,N K Q R,P Q R T,P F G K,P B F J,P M Q R,P J L M],[k A A A,k A A B,k A A E,k A A K,k Q F E,k J I F,k Q F F,k B S D,k E A B,k F I A,k E S E,k B S O,k K B Q,k B S M,k A R L]),
  ([P D I L,P E F J,N D I J,P B E J,P I L M],[k A A E,k A A K,k A A O,k Q F E,k A A J,k M S L,k G F K,k G K S,k J K F,k J O T,k D M R]), ([N K Q R,P F G K,P Q R T,P M Q R,P J L M,N G J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k Q F E,k J I F,k F L B,k B S D,k A A J,k E A B,k F M B,k M K G,k Q F G,k B S O,k J F Q,k M S L,k Q F I,k J G K,k D D B,k D E S,k G Q F,k I L F,k M O G,k D E R,k E D E,k E R M,k A K F,k G S R,k I B S,k L O G,k E I D,k E T O,k Q F J,k E E S,k K B S,k F T R,k D L Q]),
  ([P F G J,P J L M,P Q R T,P M Q R],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k J I F,k B S D,k D D A,k A A J,k E A B,k F I A,k F M B,k B S O,k J F G,k J F Q,k M S L,k B S M,k D D B,k I L F,k I T S,k J A O,k J G E,k B O I,k B Q F,k E B R,k B O T,k I F S,k E Q B,k E Q T,k Q F K,k M T G,k M T S,k M R B,k G S K,k L T F,k L T J,k L T O,k E T L,k E D D,k E R I,k E D K,k A K F,k I B Q,k E I B,k Q F J,k E E S,k K B Q,k K B S,k E S A,k D L Q,k K S J,k G A D]), ([P J L M,P M Q R,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k Q F E,k Q F L,k B S D,k A A J,k E O M,k E B L,k E O R,k M S L,k B Q D,k M O I,k I E R,k I E B,k E Q F,k B M J]),
  ([P I S T,N G J O,P F J O,N L M Q,P D F L,P G K L,P F G K,P A B D,P B D I,P E F I],[k A A E,k A A G,k A A K,k A A M,k A A O,k Q F E,k G A D,k A A J,k E A B,k M S L,k G S K,k K S L,k L T E,k L Q D,k M T D,k F L O]), ([P F G K,P F J O,N F I M,P Q R T,P M Q R,N L M Q,P G K L,P A B D,N F I L,N D I L],[k A A A,k A A B,k A A I,k A A M,k A A S,k K D B,k B I J,k E E S,k E Q T,k E B L,k B I I,k L K R,k E D M,k Q F O,k M R A,k M R K,k O A E,k L O A,k F L O]),
  ([N F G K,P F G L,N L M Q],[k A A E,k A A K,k A A M,k A A O,k A A S,k Q F E,k A A J,k E B M,k E Q B,k M S L,k M D R,k I E R]), ([N E G K,N M S T,P Q R T,P F G K,P D F G,N G K Q,N K M O],[k E T O,k E T L,k M T S,k I E L]),
  ([N F G J,N B E G,N A D I,P E F I],[k Q F E,k A T D,k E F R,k A T A,k J J K,k D O A]), ([P F G J,N K Q R,P I L M,P K Q S,N I M Q,P D I L,P D F G],[k A A A,k A A B,k A A K,k A A M,k Q F E,k A M F,k I E F,k M K R,k E A B,k F L B,k A K F,k I G R,k I L E,k I B R,k E R I,k E I B,k Q F J]),
  ([N F G J,P D L M,P E G K,P G K L,N B D I,P E F I,N A D I],[k A A E,k A A K,k A A O,k Q F E,k Q F T,k A A J,k D R R,k J S B,k M S L,k J J B,k G A J]), ([P D F G,P I L M,P Q R T,P M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k Q F E,k D K S,k J I B,k Q F M,k D A G,k M K B,k A A J,k E A B,k E O M,k F M B,k M R L,k D F I,k M S L,k A M B,k I D O,k D A R,k I F S,k B M K,k D A Q,k E Q T,k B M J,k G S F,k E Q F,k Q F R,k K D B,k A R L,k G F K,k G K S,k I M F,k A R K,k I M K,k D L A,k L M R,k F M K,k Q F S,k Q G B,k A M F,k I E F,k Q G A,k A K F,k F K Q,k M T S,k I B Q,k I G O,k I L D,k E I B,k E R I,k Q F J])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P D I L,N E I L,P E J K,P J K M,N G J O,P K Q R,P Q R T,P I L M],[k A A B,k A A E,k A A G,k A A I,k A A K,k M T G,k M S M,k D A G,k D S O,k F A I,k A A J,k G F L,k I M F,k F R I,k D J Q,k A D L,k M T S,k O B B,k I S L,k I B Q,k F L O,k D G A,k D Q I,k I M G,k L G E]), ([P E F I,P E J K,P Q R T,P M Q R,P K Q R,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A S,k Q F E,k J I B,k Q G D,k M T G,k M S M,k D A G,k M K B,k E A B,k F M B,k D L T,k E B L,k E B M,k D B B,k I O T,k D F I,k A K D,k D B A,k L J S,k L K R,k I B F,k G S G,k F K Q,k Q G E,k K B T,k K I E,k Q F Q,k E B B,k A T S]),
  ([N E F I,P K Q R,P Q R T,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k Q F E,k B T A,k M S M,k D A E,k D A G,k E Q T,k M K B,k E A D,k A A J,k E O M,k E R A,k I F S,k J B E,k D F I,k I T G,k B I D,k E B R,k E B S,k M T S,k E S S,k G T E,k J A T,k J A M,k J O M,k L B E,k E K T,k F K Q,k E A R,k J R L,k L B D,k I B B,k G E K,k D O A,k E G S,k J J I]), ([P D I L,P K Q R,P M Q R,P I L M,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k Q F E,k A R L,k I M A,k Q F M,k Q G G,k B T A,k M T G,k M S M,k D A G,k E A B,k I M K,k M R L,k I O Q,k Q G F,k J G O,k D B B,k G F L,k I M F,k F Q O,k E B R,k B D B,k E I B,k F A O,k D B A,k M T S,k O B B,k A D T,k G S G,k I L D,k F A S,k Q F J,k L O A,k E R I,k D Q S,k I G O]),
  ([P K Q R,P I L M,P M Q R,P Q R T],[k A A B,k A A E,k A A K,k A A M,k A A S,k Q F E,k J I B,k Q F M,k Q G D,k Q G G,k Q G I,k M T G,k E A B,k F M B,k F G E,k M R L,k D L T,k E B M,k D B B,k I O T,k K B O,k D B A,k E R I,k G S G,k K D E,k Q F Q,k E D G]), ([N D I L,N F I M,P I M S,P A B D,P F G K,P Q R T,P M Q R,N L M Q,P G K L,P J K M,N F I L,P F J L],[k A A B,k A A K,k A A M,k A A S,k Q F E,k Q F M,k Q F Q,k E A B,k M R L,k E D G,k K B O,k K D E,k E R I]),
  ([N F I M,P J K M,P M Q R,P Q R T,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k Q F E,k D K S,k Q F M,k B I F,k J I B,k Q G D,k Q G J,k A A J,k E A B,k D T A,k F G E,k F M B,k M R L,k D L T,k E B L,k E B M,k M S L,k L J S,k D A R,k F L B,k D A Q,k Q G K,k A R L,k G F K,k I M F,k I M K,k A D R,k D L A,k L M R,k L M T,k F M K,k D Q Q,k E R I,k I L E,k A K F,k Q F J,k I B R,k E I B]), ([N E G J,P F L M,N D F I,P B E I,P E G K,P G K L,N B E G],[k A A E,k A A K,k A A O,k D O A,k E A L,k A A J,k J J I,k K B A,k M S L,k G E K]),
  ([P F I M,P G J L,P M Q R,N K Q R,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k Q F E,k B I D,k B O J,k J B G,k J I A,k D A E,k A A J,k E A B,k E O M,k M K R,k M S L,k D A R,k G T E,k I T G,k D A Q,k L B E,k B M K,k E S S,k G S F,k E A R,k B M J,k E Q T,k I B F,k E Q F,k G Q B,k I F S,k E G T,k Q F R,k A F Q,k E B R,k J O M,k J A B,k E E T,k E G M,k A R K,k Q G M,k L B D,k E K D,k F L B,k J R J,k L R G,k A O M,k I I S]), ([P I L M,P M Q R,P Q R T],[k A A A,k A A B,k A A I,k A A S,k J I B,k Q F M,k Q G D,k Q G J,k D A G,k M K B,k F L F,k E B L,k D F I,k Q G O,k B I F,k Q G L,k L J S,k F K Q]),
  ([P A B E,P D I L,P I K M,N A L M,N F I L,P L S T,P B E J,N D I J,P E F J,N A I J],[k A A K,k A A O,k Q F E,k J K F,k J K M,k A A J,k E A B,k G F Q,k J O B,k L S M,k M O A,k E G J,k K G Q]), ([P D I L,N B E G,N O Q R,P M Q R,N F I L,P I K M,N B L M,P L S T,P E F J,N D I J,N A L M,P B E J,N A I J],[k A A G,k A A K,k A A O,k A A S,k Q F E,k Q G R,k A A J,k E A B,k D M R,k D O D,k J O T,k G L B,k J T G,k L S M,k M O A,k M O F,k E D R,k K G Q,k K G R,k E S L,k D L Q,k K K O,k J M M]),
  ([N D I L,P F G M,N A L M,N K L S,N O Q R,N I L M,N J M Q,N K M O,P D F K,P J K M],[k A A A,k A A I,k A A K,k A A O,k A A S,k Q F E,k K E B,k K E I,k A A J,k E A B,k D L T,k J F Q,k K I E,k O I O,k E F F,k E S L,k L S R,k J M O,k E D R,k K L G]), ([N G J K,N F I L,N K M Q,N F I M,P M Q R,N O Q R,P L S T,P I K M,N I L M,N K M O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k Q F E,k F K R,k F F B,k F R S,k B S E,k J F E,k A A J,k E A B,k E O O,k L K F,k G J Q,k G Q T,k I M T,k J E S,k J G K,k J F Q,k L K D,k E D D,k J O I,k K G F,k E Q E,k B J G,k E R I,k E T E,k M D L,k A K F,k B E F,k B J F,k E Q G,k K F O,k E D K,k E I B,k Q G T,k Q G S,k J Q A,k G L B,k J T G,k L S M,k M F A,k M O A,k M O F,k E D R,k E Q J,k K G Q,k K I A,k E S L,k D L T,k K K O,k J M M]),
  ([N A B D,P F J O,P D I L,P L S T,P I K M,N B L M,P A E F,P E F I],[k A A K,k A A O,k A A S,k J J B,k A A J,k D M B,k G L B,k J T G,k M O A,k K I D]), ([P B D I,P D F G,P F G Q,P M Q R,P A B D,N A L M,P D I L,P L S T],[k A A G,k J M M,k F T O,k K K K,k M O F])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N I L S,P L S T,P A B D,N B D K,P G K L,P E G K,N F G J,P E F I,N O Q R,P I K M,N A L M,N F I M,N B D I,P M Q R,N G I L],[k A A G,k A A K,k A A O,k Q F E,k M O F,k A A J,k M F A,k M O A,k E Q J,k E E O,k L M S,k J O B,k E T R,k Q F T,k J S B,k J T L,k G A O,k L A F]), ([N F I L,N F I M,P M Q R,N K Q R,P Q R T],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k D G S,k Q G Q,k B S D,k E Q T,k A A J,k D I I,k D G L,k D I A,k F F A,k F F B,k B S B,k D I K,k G J O,k G Q S,k I M S,k J E R,k O A R,k B G O,k D I J,k E Q E,k F E O,k B E F,k Q I A,k B O K,k L J S,k B O J,k A T D,k D R R,k E B L,k E O S,k I E T,k M G O,k M G S,k E R R,k E Q B,k I E O,k K D B,k K F S,k B R L,k Q I B,k E T L,k E Q K,k K L J,k Q I D,k J M Q,k Q I E,k A R S,k G F Q,k A R R,k Q F T,k G A O,k J S B]),
  ([P L S T,P B E G,N F I M,P A B D,P M Q R,N K Q R,P F I L,N B D I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k D G S,k B S D,k A A J,k D I I,k E D A,k A I G,k E O M,k D G L,k B S B,k M S L,k I G B,k M O A,k M O E,k M O F,k E E O,k E E T,k E R A,k L K T,k G M D,k J R Q,k B M B,k F E O,k F E T,k G A J,k G A O,k E Q B,k A R G,k K M B,k L A D,k L A F,k L M R,k G J Q,k M F K,k J M Q,k E Q J,k J T L,k L M S,k E T R]), ([P B E G,P A B D,N K Q R,N B D I,N F I M,P Q R T,P M Q R],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k Q F E,k Q G Q,k Q I F,k B S D,k A A J,k D I I,k A I G,k Q I G,k B S B,k M S L,k D K F,k O A R,k M K J,k M K K,k E E O,k E R A,k G M D,k J R Q,k F E T,k G A J,k K M B]),
  ([N L S T,P A B D,N F I M,N K Q R,N B D I,P Q R T,P M Q R],[k A A A,k A A B,k A A E,k A A K,k A A M,k Q F E,k O L T,k D K S,k O A R,k Q G Q,k Q I I,k E A B,k F R O,k D L A,k F M T,k D A L,k M K G,k M K J,k D A J,k D E J,k F L B,k F Q M,k E E O,k E R B,k D E I,k G R S,k F E T,k G F I,k K M B,k Q F T,k G A J,k L M Q,k J S L,k E K I]), ([N B D L,P D I K,P M Q R,N I L M,N K Q R,N F I M,N I M Q,N J Q R,N I M O,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k Q F E,k D G S,k E R B,k B S D,k M K R,k D I I,k E A B,k D G L,k J R Q,k B S B,k D M R,k E F R,k G R S,k L L A,k L M Q,k F E O,k F L O,k E K I,k L O A,k J S L,k E D G,k F K Q,k F L B,k A K F,k M K G,k G J Q,k I M T,k J O B,k K F O,k K G F,k E I B,k J K F]),
  ([P J K M,N A D I,N B D I,N D L M,P D F J],[k A A A,k A A K,k A A O,k Q F E,k K G B,k K G F,k A A J,k E A B,k J F Q,k A K F,k E R I,k K F O,k J O T,k E I B,k D M R,k J K F]), ([P A B D,N B D I,N F I M,P M Q R,N K Q R,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k D G S,k Q G Q,k Q I F,k Q I I,k Q I J,k B S D,k A A J,k D I I,k E D A,k E A B,k D G L,k B S B,k D I K,k M S L,k I G B,k D I J,k M O A,k M O E,k M O F,k M M K,k E E O,k D T B,k E R A,k D E I,k G R S,k Q I K,k F E O,k F E T,k G A J,k G A O,k K M B,k L A B,k G J Q,k J O B,k A D R,k Q F T,k L K O,k F L O,k L O A,k D Q S,k Q I L,k F F R,k M R M,k G S L,k E R R]),
  ([N B D I,N F I M,N K Q R,P M Q R,P Q R T],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k Q F E,k D G S,k Q G Q,k Q I F,k Q I M,k A A J,k D G L,k D L T,k D M K,k D M M,k I M J,k D T B,k E R A,k J L A,k J J B,k D R R,k I E F,k F K Q,k F L B,k K G F,k M K G,k G L J]), ([P D L M,P F G J,N K Q R,N I L M,P B D L,P M Q R],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k G L J,k A A J,k M K G,k M S L,k F L B,k G A J,k I E F,k D L T]),
  ([P D F G,N D L M,P D F I,P B D I,P Q R T,P M Q R,P F I L,N K Q R,P F G J,N D L O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k Q F E,k Q G D,k A O B,k D G S,k K J E,k I E F,k A A J,k A O A,k D G L,k B L G,k F K S,k F L B,k J F Q,k F J F,k M K G,k B O T,k G Q T,k O A R,k E Q B,k J T G,k G L B,k K F S,k M M I,k M O A,k M F I,k K I A,k E Q J]), ([N D I M,N I L S,N K Q R,N I M Q,P F O Q,P D F K,P D F J],[k A A A,k A A B,k A A K,k A A S,k O B G,k Q F E,k K K O,k K K M,k K K L,k A A J,k E A B,k E D R,k B K O,k K K J,k L S T,k B K M,k F I J,k M M J,k D S J,k M M K,k F G B,k D E I,k G G L,k E R S]),
  ([P F G J,N F I M,P M Q R,N K Q R,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k D G S,k Q G Q,k Q I F,k Q I O,k B S D,k A A J,k D I I,k E D A,k E A B,k D F O,k B S B,k A O B,k D F T,k A O A,k A G Q,k G L O,k Q I Q,k Q I R,k D L T,k F T I,k F T O,k M O A,k M O E,k M O F,k K G Q,k L L A,k L O B,k E S L,k F L O,k E D K,k L O A,k E D G,k Q I S,k F T R,k J M M,k L S O,k G J Q,k E D R,k K L R]), ([N L M Q,N D L M,P D F G,N K Q R,P F G L],[k Q F E,k K L L,k Q F R,k E Q K,k B F Q,k B R L,k L R R]),
  ([P L M Q,P B D I,N K Q R,P M Q R,P D F G,P D I L,P A E F,N E F J,N F I K,P I J O,P F I L,P D F I,P Q R T],[k A A K,k A A O,k Q F E,k D G S,k G J R,k G R A,k J E T,k O A R,k A A J,k F E R,k E Q E,k G L B,k D I K,k I E T,k M M Q,k M O A,k D I J,k M G S,k E R R,k E Q R,k E Q B,k Q I B,k I E O,k Q I D,k B R L,k E Q K]), ([N F I M,N K Q R,P M Q R,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k Q F E,k D G S,k D K S,k Q G Q,k Q I F,k Q I O,k Q I T,k B S D,k D K Q,k A A J,k D I I,k E D A,k E O M,k D G L,k A F Q,k A T D,k D R R,k E B L,k E O S,k B S B,k M S L,k A O B,k B E E,k I D M,k D J G,k A O A,k I E R,k F J F,k F J K,k G Q D,k A G Q,k B G S,k B T R,k I E A,k B L M,k Q J B,k D A J,k M D Q,k M K J,k Q F R,k Q J A,k F A S,k L M R,k G A J,k G L M,k D L R,k D L A,k K G T,k F M K,k G K Q])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N A B D,P D L M,P G K L,N I K O,N K Q R,P F G K,N J K Q,P M Q R,P M Q T,P F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A S,k Q F E,k D E J,k D T S,k F G B,k F L B,k B S D,k I M T,k D L O,k A A J,k D L T,k D M A,k D M B,k E O M,k D E I,k J L D,k B S B,k G S L,k M S L,k I E F,k A I D,k I D M,k E R S,k G L M,k I E R,k D R R,k E O S,k G L S,k F J K,k D L A,k M D Q,k K R I,k F Q M,k B J R,k E Q R,k K I D,k J J B,k G K Q]), ([P D F G,N B D L,N J K Q,N L M Q,N I K O,P F I L,P M Q T,N K Q R],[k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k Q F E,k E L B,k F L B,k F M T,k A A J,k E O M,k J R L,k I E F,k M S L,k A M B,k I D M,k E F R,k F J K,k J R Q,k E Q R,k I F O,k L Q A,k F Q M,k I I L,k D L A]),
  ([N I K Q,N D F G,N A D F,N E I J,P D E G,N B D L,N K Q R],[k A A A,k A A B,k A A D,k F A D,k F J K,k B S D,k B S B,k G T J,k J S D,k E G K,k D O E,k J I T]), ([N B D L,N I K O,N K Q R,N J K Q,P M Q T,P F I L,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k Q F E,k D E J,k E L B,k F L B,k F Q L,k Q J F,k F R K,k A A J,k E A B,k D E I,k J R L,k J S L,k A F O,k E B L,k Q G Q,k M S L,k E K I,k E D S,k F A G,k L O S,k G E K,k G T E,k I I L,k A D I,k A T L,k L B D,k L B E,k D L A,k E Q R,k D Q D,k D Q G,k F Q M,k Q J G,k I B D,k I F O,k I J F,k E G S,k E S Q,k J J I,k J O M,k D O A]),
  ([P F G J,N L M Q,N K Q R,N I L M,P B D L,P M Q R],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A S,k Q F E,k Q I Q,k M K G,k D F M,k D I I,k A G A,k E A B,k D E J,k F G B,k D F S,k K L Q,k D E I,k G S L,k D I R,k B K R,k E R S,k E D Q,k K L O,k A O O,k E D G,k L L G,k L Q D,k F L O]), ([N L M Q,N K Q R,P M Q R,P M Q T,N I L M,P F I L],[k A A A,k A A D,k A A E,k A A K,k A A M,k A A O,k A A S,k Q F E,k M K G,k F M B,k A A J,k M K J,k E O M,k M S L,k Q J I,k B E E,k Q J J,k Q F R,k E B L,k Q J A,k G A J,k Q J E]),
  ([N F G J,N E F I,N D L M,N K M O,P F I L,P L S T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k Q F E,k B S D,k B D R,k A A J,k E B L,k E O M,k B S B,k E B R,k I D M,k I G B,k F J F,k M O A,k K F T,k E Q R]), ([P D F G,P F J K,N D L M,N K M O,P F G J],[k A A B,k A M F,k I E F,k K G B,k F K Q]),
  ([P E I K,N E F K,P I J O,P L S T,N D L M,P I K M,N F L M],[k A A K,k A A O,k K F M,k L B Q,k E A F,k A A J,k E A R,k G T G,k L E B,k M A S]), ([N G I K,P B F L,P L S T,N A L M,N I K O,N D L M,N F L M,N F L Q,N D L S,P F I M,N K Q R,N K M O],[k A A A,k A A D,k A A K,k A A O,k A A S,k Q F E,k E S Q,k F J F,k A A J,k D I I,k E A B,k B G Q,k K F G,k K F J,k E Q R,k J O F,k K F T,k A F R,k E B R,k J O M,k E E O,k L K L,k L A B,k M R M,k F J B,k L R D,k Q J O,k F L O,k D S M,k E G S,k L E I,k A E J,k D O A,k A B O,k J J I,k G B T,k J M T,k M A S,k E D K]),
  ([N F K O,P G J O,N F L Q,N D F G,P G I K,N A L M,N I K M,N K M Q,P F K Q,P F K M,N D L S,N O Q R,N E F K,P I J O],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k B K E,k L E A,k L E B,k B S D,k A A J,k A F O,k D L T,k E D K,k E A L,k B S B,k L A F,k M S R,k E D S,k J M T,k K L K,k K T L,k G T J,k A S K,k J M Q,k M L O,k E G K,k E T A,k J I T,k K Q T,k D O E,k F A L,k J T M]), ([P F L S,N D L S,P D F L],[k A O T,k A Q A]),
  ([P I J O,P G I K,N D F G,N F L Q,N A L M,N K M Q,N F K O,N D L S,N K Q R,N D L M,P F G J,N K M O],[k A A D,k A A K,k A A O,k A A S,k Q F E,k D I I,k A F O,k E A B,k E D S,k K G D,k M K E,k F L O,k L L D,k K F J,k E S E,k Q J R]), ([P B D L,N I K O,N F L Q,N A L M,N K Q R,N D L M,P F G J,N K M O,N F L M,P L S T,N K M Q,P F I M],[k A A A,k A A D,k A A K,k A A O,k A A S,k Q F E,k A A J,k A F T,k A G A,k E A B,k D I K,k K F G,k D I J,k E Q R,k B G F,k Q J M,k D L T,k G A O,k Q J Q,k Q J S,k B L G,k M A M,k M A S,k L K K,k D E I,k E D K,k Q J T,k F J D,k E Q M,k F J B,k L O Q,k M R M,k K T L]),
  ([N I J O,P F I K,P L S T,N K M O,N F L M,N B D L,N E F I],[k A A A,k A A B,k A A D,k A A K,k A A S,k E Q M,k B S D,k B L O,k E J K,k E S M,k F J B,k E A D,k A A J,k I F F,k L K L,k B S B,k B L M,k J O M,k F K Q,k M R M,k J S K,k E G L,k F J F,k L B D,k M A F,k G T G]), ([N G I K,N I K O,P L S T,N A L M,N O Q R,N F L Q,P I J O,N D L M,N F L M,P F I M,N K M O],[k A A K,k A A O,k A A S,k Q F E,k E S Q,k F J F,k A A J,k E D L,k E A B,k B G Q,k K F G,k K F J,k E Q R,k Q J O,k K F T,k E G S,k E B R,k J O M,k L R D,k F L O,k L E I,k D O A,k J J I,k G E M,k J M T,k M A S,k E D K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N F K O,N B D L,N D F G,N I K Q,N K Q R,N A L M,P F K M,N E F K,P G J O,P I J O],[k A A K,k A A S,k L E A,k L E B,k E D K,k E A L,k J M T,k Q J G]), ([N I K O,N K Q R,N F L M,P L S T,N A L M,N D L M,N K M Q,N F L Q,P F I M,N K M O,P F G J],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k Q F E,k Q K A,k B S D,k B D S,k A A J,k D I I,k E D L,k E A B,k J S M,k J S T,k B S B,k D I K,k J F Q,k K F G,k A J A,k A J G,k E I R,k D I J,k A F M,k E J B,k Q K B,k E D S,k Q J M,k Q K D,k B L G,k I J G,k J S K,k K G D,k L Q L,k J S L,k D A B,k M K E,k E K B,k E K F,k L O M,k K F J,k Q K E,k M A S,k G E M,k G T G,k A D I,k L B B,k L B E,k D Q B,k Q J G]),
  ([N K Q R,P M Q R,P Q R T],[k A A G,k A A K,k A A O,k A A S,k Q F E,k D G S,k D K S,k Q G Q,k Q J D,k A A J,k E A B,k D G L,k D I A,k B I G,k Q J K,k D J E,k G J Q,k I M T,k J D B,k O A R,k D J D,k K F G,k E D L,k Q J L,k I I O,k Q K F,k J A T,k M O A,k E B S,k I G B]), ([P I K O,P M Q R,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k Q G Q,k Q K G,k A A J,k B T S,k J G S,k E A B,k E O M,k M K J,k I L S,k I S G,k J A T,k M O A,k M R E,k I M T,k J D B,k J E S,k O A R,k E A S,k E B S,k E Q E,k I T K,k J F E,k I B J,k I G B,k E S R,k M T A,k M T B,k B I B,k E Q S,k B T K,k G S K,k Q I A,k L T O,k B O K,k L B K,k L J S,k E D K,k B F A,k E A L,k E B L,k B I S,k G T S,k O I O,k M G E,k G F Q,k G L B,k E Q B,k Q F T,k K F S,k J Q M,k E T L]),
  ([P I K Q,P D I L,P L S T,N I K O,P K Q R],[k A A G,k I L T,k M O B,k D R L,k G F Q]), ([P I L S,P E F I,P L S T,N F G J,N I L M,P F G K],[k A A A,k A A B,k A A K,k A A R,k A A S,k Q F E,k I Q A,k J F E,k A A J,k E B L,k D R R,k E O Q,k L K E,k M T A,k B O J,k E T L,k K D B,k A R S,k G F Q,k G L B,k A R R,k Q F T,k J J B,k J S B,k G A O]),
  ([N F I L,P D K M,P L S T,P E F I,N F G J,N O Q R,P I K M,P M Q R,P D I K,N I L M,P F G K,P F G L],[k A A B,k A A G,k Q F E,k I L L,k B I G,k F F B,k L K E,k Q K K,k B E F,k B F D,k D R R,k G J Q,k G Q T,k E T M,k B O J,k J T G,k J J B,k J M Q,k Q I E]), ([P A B D,P D K M,P B E G,N O Q R,P M Q R,P D F G,N D L Q,P I K M,P D I K,P F G K,P L S T,P B D L],[k A A E,k A A K,k A A O,k A A R,k Q F E,k G A O,k A A J,k L A B,k L A F,k M S L,k A S I,k K F S,k M F I,k E Q J,k K I S,k K Q F,k G J O,k E T R,k J M Q,k J T L]),
  ([N A D I,P B E G,P E F I,P Q R T,P M Q R,N F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k O B G,k Q F E,k Q G Q,k Q K G,k Q K I,k B S D,k D R M,k A A J,k E B L,k O A T,k A I G,k A S M,k A T D,k D R R,k E O Q,k E O S,k J F R,k M S M,k D R L,k B S B,k B O J,k D D F,k D J J,k I L T,k G G F,k G M O,k D F S,k I L I,k M B Q,k M B R,k M B S,k D G A,k E R Q,k E Q B,k E Q F,k I E I,k M T A,k M T D,k M T M,k B T I,k F E O,k D R O,k A R G,k Q K L,k J L G,k J L Q,k J R Q,k G G B,k Q K M,k J J B,k Q I B,k G K O,k G D G,k M T S]), ([N A B D,P A D I,P Q R T,P K Q R,P I K M,P E J O,N I K O,P F J O,P L S T,P D I L,P A E F,P E F I],[k A A E,k A A G,k A A K,k Q I B,k B T B,k M S M,k D L R,k K G T,k G F G,k J L F,k M T S,k G D G]),
  ([N D I K,P A B D,P Q R T,P D F G,P F G M,P F G K,P L S T,P I K M,P D I L,N I K Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k Q F E,k E E Q,k E M M,k K K A,k J F E,k A A J,k A G Q,k F T Q,k M S M,k E Q K,k M T D,k G A O,k G A J,k B S A,k K T G,k K F S,k M I K,k M F I,k M Q Q]), ([P B E G,P E F I,P M Q R,N F G J,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k O B G,k Q F E,k Q G Q,k Q K G,k Q K I,k Q K O,k B S D,k A A J,k E B L,k O A T,k A I G,k A S M,k A S R,k A T D,k D R R,k E O Q,k E O S,k J F R,k M S M,k B S B,k B O J,k E R J,k D J J,k G G F,k G M O,k J B I,k L K M,k D G A,k B L M,k B M B,k B M J,k E Q B,k E Q F,k I E I,k K D B,k M T A,k M T D,k M T M,k A E G,k B R B,k F E O,k G F Q,k Q K J,k G G B,k E Q G,k M M Q,k M B Q,k E R R,k F A S,k Q K Q,k Q K R,k A R I,k A R G,k Q K L,k Q K M,k J R Q]),
  ([P E F I,N F G J,P Q R T,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q G Q,k Q K G,k Q K I,k Q K S,k B S D,k A A J,k E B L,k A T D,k E F R,k E O Q,k J F R,k A F D,k A I F,k Q F T,k B S B,k A J T,k A T A,k A I I,k B O J,k E R J,k O E T,k D O I,k D O A,k I K K,k A B E,k G A R,k G A S,k G B E,k E G M,k E I K,k F F A,k F F B,k L T I,k K B S,k G J O,k O A R,k M T A,k Q K J,k B R B,k F A A,k E I M,k J O B,k Q K R]), ([N F G J,P M Q R,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A R,k A A S,k Q F E,k Q G Q,k Q K G,k Q K I,k Q K T,k B S D,k B D R,k A A J,k E B L,k A T D,k E F R,k E O M,k M S M,k E Q R,k E Q S,k B S B,k E B R,k A T A,k I D M,k A O B,k I F J,k E S Q,k M T A,k M T M,k F J F,k Q J L,k I F M,k I M S,k M T S,k F J O,k G G A,k G L M,k I I L,k J R T,k E S F,k D O A,k J L I]),
  ([P D F G,N E F I,N O Q R,N I L M,P M Q R,P F G J,N K M O,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A M,k A M F,k Q J M,k I E F,k B D S,k I G Q,k I M T,k A M B,k B Q A,k I F F,k F L O,k E Q M,k M K I]), ([P D F I,P M S T,P F G J,N L M O,N I L M,N L M Q,N O Q R,N E F I,P D I L],[k A A A,k A A B,k A A E,k A A K,k A A O,k A M T,k I F F,k A A J,k E Q M,k M S L,k M K I,k I I L,k F L O,k L L G])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P I J O,P M S T,N O Q R,N L M O,P F I J,N I L M,N L M Q],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k L L I,k M K I,k M J R,k A A J,k E L E,k M S L,k A J Q,k I I L,k J R L]), ([P M S T,N B D L,P F I K,P D I L,N E F I,N L M O,N I L M,N L M Q,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k O L T,k E F K,k D T Q,k F O F,k A A J,k J F E,k M S G,k M S L,k M T D,k G G A,k Q L D,k A E F,k E B R,k Q L E,k D R K,k Q K B,k K B E,k I I L]),
  ([P D L M,N E F I,P L S T,P Q R T,P D I L,P I K M,P M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k I O A,k J G Q,k Q G Q,k Q K G,k Q K I,k Q L A,k J F E,k E A D,k A A J,k E O M,k F M B,k D G I,k F J Q,k M S M,k E Q R,k M T D,k I M S,k I T K,k B D T,k B G F,k J A B,k Q L B,k A F O,k D L T,k E D S,k G A J,k Q L F,k M T S,k I F M,k I J E,k M A F,k M M I,k E S Q,k G T G,k F K Q,k J O M,k E S F,k L B E,k L B D,k E G M,k E A R,k Q G M,k I B B,k E G S]), ([P K M S,P F I M,N I K O,N G I K,N D L M,P L S T,P M Q R,P L Q R,P A B D,P I K M,P D I K,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k A A S,k B T J,k L A B,k I O R,k J F E,k A A J,k G A O,k M T D,k E F K,k G J O,k J D A,k E D L,k Q K B,k I I O,k Q K D]),
  ([N F L M,P F I M,N I K O,N G I K,N D L M,P L S T,P M Q R,N K M S,P L Q R,P F I O,P F I J],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A S,k B M D,k F J J,k L K L,k A A J,k M T F,k E D L,k D G M,k M R M,k F K K,k I I O,k F J B,k L Q B,k Q K D,k G J Q]), ([N E F I,P D I K,P M Q R,P Q R T,P I K M,P L S T],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A R,k A A S,k O B G,k Q G Q,k Q K G,k Q K I,k Q L A,k B T B,k A A J,k I L K,k D K B,k K E G,k M S M,k B T G,k E Q R,k I L J,k Q L G,k E R A,k B G F,k D G A,k K F T,k Q J M,k D M A,k E B R,k E D B,k A F O,k E D S,k K G D,k Q L I,k M T S,k Q L J,k G Q I,k J D A,k A F T,k E F K]),
  ([P F L M,P E F I,N I L M],[k A A E,k A A K,k A A O,k Q F E,k B I E,k A A J,k E A B,k B I G,k M S L,k A T O,k G T E]), ([P K M S,N I M S,P I K M],[k B T O,k B T Q]),
  ([P M S T,P F I L,P E F I,P E I L,P B E I,P D L M],[k A A E,k A A K,k A A O,k Q F E,k A A J,k M S L,k G G A,k G L M,k J L K,k J R Q,k D M R]), ([P D L M,P E F I,N F J O,P Q R T,P L S T,P M Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A R,k A A S,k Q F E,k I O A,k Q G Q,k Q K G,k Q K T,k J F E,k A S B,k A A J,k E A B,k F A G,k F F B,k M S M,k M T D,k I M R,k A K D,k G S D,k F G L,k I A Q,k M K I,k E G Q,k Q L O,k M T S,k M M I,k F F R,k F K Q,k G S L,k I E F,k E G D,k D L T,k J R Q,k G A J]),
  ([P K M S,P E F I,P L S T,N F J O,P F G J,N D L M,P D I K,P I K M],[k A A B,k A A K,k A A R,k A A S,k Q F E,k G F G,k G K O,k L A B,k I L K,k E D G,k E A B,k Q I L,k F F R,k F K Q,k G S L,k Q J M,k L J S,k E G D,k D L T,k J R Q,k G A O]), ([N J K M,N F J O,N K M S,N K M O],[k A A B,k A A K,k Q F E,k F F T,k A A J,k E A B,k M R M,k G S L,k E R R]),
  ([N B D I,P J O Q,N I L M,P M Q R,P D I K,P I K M,P D F J,N D L M,P J K M],[k A A A,k A A G,k Q I L,k K G F,k J O B,k E E L,k G J Q,k M K I]), ([P D I K,P I K M,P M Q R,P L S T,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k A A S,k Q F E,k A R I,k I L L,k Q G Q,k Q K G,k Q K I,k Q L A,k Q L K,k J F E,k B T B,k A A J,k I L K,k E A B,k E O M,k D G J,k I L T,k Q L L,k M T D,k G R S,k L K J,k L K O,k M B T,k F L O,k E Q G,k L M E,k E D G,k Q L Q,k K F G,k Q L R,k B E I,k M T S,k Q L S,k Q L T,k F T I,k G L D,k J T G,k D L T,k M F B,k G Q S,k E Q J,k K I S]),
  ([N D L M,P J K M,P Q R T,P L S T,P M Q R,P I K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k Q F E,k J I E,k Q G Q,k Q K G,k Q K I,k Q L A,k Q M A,k B S E,k J F E,k M K D,k A A J,k E A B,k D R L,k E E O,k M T D,k J F Q,k K G Q,k A F R,k E S L,k A D S,k K F T,k K I B,k E Q R,k L K O,k B I I,k K F G,k F L O,k E D M,k L K I,k Q I A,k A O A,k G I K,k G S E,k Q K J,k M M I,k K K D,k L M E,k M T S,k E D R,k E D G,k M Q O,k K G B,k L S Q,k E R I,k K F I]), ([P D L M,P J O Q,P E F I,P Q R T,P L S T,P M Q R],[k I O A,k Q G Q,k Q L Q,k Q L L,k L Q D])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P I K M,P L S T,P Q R T,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k Q F E,k J G Q,k Q K G,k Q K I,k Q L A,k Q M A,k B S E,k J F E,k A A J,k E A B,k D G I,k E E O,k M T D,k J G J,k A F R,k K I B,k B G T,k B I I,k E D K,k E D M,k A M R,k E Q R,k L K O,k F L O,k Q M D,k Q M B,k F F R,k F K Q,k G S L,k Q J M,k L J S,k E R O,k D L T,k A O A,k G S E,k A G Q,k Q K J,k G A O,k L M E,k E D G,k Q L S,k K K B,k K T K,k M Q Q,k E R S,k M S E]), ([N F J O,N D L M,P K M S,P L S T,N K M Q,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A S,k Q F E,k E M L,k F E Q,k F J G,k B S D,k J F E,k E D G,k E A B,k E O M,k A R A,k B G F,k B S B,k M T D,k A O E,k G E E,k G R S,k I D M,k F G L,k D L T,k M K E,k B L O,k E J K,k E Q M,k F K K,k J S K,k I F F,k G A O,k D Q O,k K T L,k L O R]),
  ([N I J O,P F J O,P G I K,P L S T],[k A A A,k A A B,k A A D,k A A K,k Q F E,k B S D,k E S M,k F J B,k A A J,k E A B,k B S B,k M A Q,k L B B,k G T G]), ([N D L S,P F K M,P K M S,P D F L],[k A A K,k A A O,k A A S,k K T L,k Q J S,k A A J,k E D K,k M A S]),
  ([N F L S,N B D L,P G I K,N K M O,N E F K,P G J O,P F G K,P K M S],[k A A A,k A A B,k A A D,k A A K,k A A O,k M A B,k B L I,k B S D,k A A J,k E T L,k B O K,k B S B,k M A S,k B O J,k L E A,k J S B,k E A L,k E G K,k G T J]), ([N D L M,P K M S,P L S T,P F G J,N K M Q,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A S,k Q F E,k E K Q,k F A B,k F E Q,k F J G,k Q M F,k B S D,k J F E,k B D S,k D G I,k E A B,k A J L,k B G F,k Q M G,k B S B,k M T D,k B D T,k J R L,k Q J M,k M K E,k D L T,k F L O,k L L D,k G T B,k Q M I,k G A O,k J S D,k Q M J,k G E M,k G T G,k L B B,k L B E,k E G K,k D O E,k J I T]),
  ([P D L M,P G I K,P D F L,P F G J,N I L S,P E I K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k B L I,k B S D,k A A J,k E A B,k I E F,k B S B,k I M S,k M S L,k D L T,k G A J,k J S D,k J S K,k J S L,k E J K,k M M Q,k E K G,k L L G,k G E K,k G T E,k L B B,k L B E,k E G K,k D O E,k J I T]), ([P F L S,N B E I,P G I K,P D F L,P L S T],[k A A A,k A A B,k A A D,k A A K,k Q F E,k G E M,k B S D,k E A B,k E O M,k B S B,k G T G,k I D M,k L B B,k L B E,k E G K,k D O E,k J I T]),
  ([N B D L,P F K M,N A L M,N E F K,P I J O,P G I K,P D F L,P L S T,N I O R,P E I K],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A S,k Q F E,k B S D,k A A J,k E O M,k B S B,k I D M,k J S D,k J S K,k Q M M,k E K A,k M A S,k E D K,k L D T,k L E B,k J M T,k E G K,k D O E,k J I T]), ([P L S T,P M Q R,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k Q K G,k Q L A,k Q M E,k B S D,k J F E,k A A J,k E A B,k E O M,k J F R,k M S M,k B S B,k M T B,k M T D,k M T A,k D D T,k E K Q,k F A B,k F J G,k F J A,k J R K,k B L S,k G O M,k I D M,k B S F,k I T K,k A F M,k D L T,k Q M L,k E D S,k Q M K,k F O E,k M L O,k M R M,k I I L,k F J B,k M K E,k F L O,k L L D,k L L G,k K F J,k G J O,k Q M O,k G A O,k L A F,k L A G,k Q J S,k M A S,k M A T,k E D K,k L E A,k L E B,k E D O,k J M T,k E A L,k A O J,k G T J,k J M Q,k E G K,k E T A,k J I T,k K O K,k D O E,k F A L,k J T M]),
  ([P M Q R,P Q R T],[k A A A,k A A B,k A A K,k A A S,k Q F E,k Q G Q,k Q K G,k Q K I,k Q M Q,k B S D,k E A B,k M T M,k O A R,k B S B,k J A J,k M M G,k F F B,k E B R,k G S D,k I F J,k E Q R]), ([P K M Q,N E F I,P D F I,P I K O,P K O T,P I Q S,P F J K,P J K M],[k A A A,k A A E,k A A I,k A A K,k A A O,k A A R,k J B K,k L Q K,k M K O,k E Q T,k A A J,k F R K,k I G I,k I G A,k D K J,k I F R,k O A I,k D K I,k M L E,k D A F,k O A M,k E R A,k M Q A,k I G E]),
  ([N E F I,P I Q S,N M Q R,P K O T,P E G K,P J K M,N F I J,N F I K],[k A A A,k A A K,k A A O,k A A S,k A T J,k E Q R,k A A J,k E B R,k M L J,k J F Q,k E R I,k Q M S,k F M G,k M S S,k L B M,k I G D]), ([N K M Q,P J K Q,N G J O,P Q R T,P E F I,P J L S,P B D L,P A B D,P E G K,N F L M,P F G K,P K M S,N F I L],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k Q F E,k D E B,k Q M R,k D I F,k B I B,k B S D,k D F K,k A A J,k E A B,k F I K,k F M G,k F F K,k J F Q,k M S R,k J G B,k L B O,k L K E,k L T F,k L K G,k G T F,k D A I,k G S K,k G S O,k M R F,k M R J,k E R I,k M T O,k I G O,k F L R,k E D G,k L S E]),
  ([P K L S,P F K M,P A B D,P D F K,P B E F,N G J O,P Q R T,P B D L,P E G K,P F G K,P K M S,P I L S,P K O T,N K M O,P F G J],[k A A A,k A A B,k A A E,k A A K,k A A O,k A O K,k Q M R,k G E J,k G M M,k D G O,k B S D,k D D I,k I L A,k I T M,k J A J,k M O J,k D F R,k A A J,k B S B,k D D G,k F K Q,k D Q M,k G A J,k D K I,k I I E,k J F Q,k I F J,k A O O,k I I D,k D S F,k Q M T,k D G T,k G G G,k G G J,k F L B,k Q O A,k K O E,k L Q K,k F T T,k E R I,k J O T]), ([P K L Q,P K O T,N M Q R,P E G K,P I Q S,N F I J,N F I K,N K M O,P F G K,P G K L,P B G J],[k A A B,k A A K,k Q F E,k L Q G,k G Q O,k E A B,k F K Q,k G S J,k Q M T])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P F K M,N F K O,P F G K,P I L S,P K M S,P E G K,P B D L,P A B D,P I J O,N L S T,P B E F,P F G J,N A B G,P Q R T,P E G J,N G I K],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k B K K,k B K L,k G M M,k Q M R,k B S D,k A A J,k E D K,k E D O,k F J F,k D S F,k E S D,k L E A,k F R K,k J F Q,k G E J,k A O J,k D O R,k Q O B,k G A G,k F M F,k M T L,k M T M,k F L R,k E F J,k J A R,k M L I,k M O M,k A O L,k D Q M,k I F M,k Q O D,k M S R,k G A L,k A O R,k K Q I,k K Q O,k D I F,k F M G,k F Q F,k J G B,k L B M,k L T F,k L K G,k G G G,k G G K,k L K E,k D A I,k G J I,k M R J,k J M G,k L S E,k E R I,k D Q S,k I G O]), ([P J K M,N F K M,N L S T,P A B D,P I L S,P B E F,P F G M,P K M Q,P K M S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A R,k A A S,k B J B,k D E A,k I L B,k J F J,k M K O,k M K D,k A A J,k A F B,k B J D,k E S A,k A T R,k J O T,k F T M,k K B Q,k F G T,k F I D,k O A I,k D G B,k J F B,k J F S,k L O J,k F M Q]),
  ([P E F J,P L Q R,P A B D,P Q R T,N Q S T,N I K M,P F G M,P I L S,P J L S,P B E F,N D I J],[k A A A,k A A B,k A A E,k A A G,k A A R,k A A S,k Q M R,k G M L,k J O T,k B S D,k B T A,k A F B,k D K D,k F T O,k J G G,k K D S,k L O D,k L O F,k E S J,k F M Q,k E D O,k K K E,k K S M,k M R J,k G A D]), ([P E F I,N J K M,P A B D,P F G M,P I L S,P B E F,P Q R T,N G K M,P F G J],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k G M E,k Q M R,k M K B,k A A J,k L J S,k B O L,k F K Q,k F L L,k D F I,k J G M,k M T A,k O D R,k O A I,k D D I,k I L A,k J F B,k D D G,k M S K,k Q O G,k E R G,k I G K,k L T I,k E D F,k G M J,k L M J,k M R J]),
  ([N F K M,N E I K,P A B D,P F G M,P I L S,P B E F,P Q R T,P F G J,N L S T,P K M S],[k A A A,k A A B,k A A E,k A A K,k A A R,k A A S,k B F K,k Q M R,k E T T,k A A J,k E D J,k F I E,k Q O F,k Q O I,k A T K,k E R T,k E S A,k J G M,k M T A,k E Q Q,k G E F,k J A J,k I F J,k D Q M]), ([N J K M,P I K M,P E G J,P I L S,P F G J,N K M O,N M Q R],[k A A B,k A A K,k A A O,k Q F E,k F K Q,k F Q F,k A A J,k E A B,k I R E,k L B D,k L J S,k M S R,k G S D,k G T F,k L A S,k L R E]),
  ([P F K M,P I L S,P A B D,P Q R T,P B E F,P B D L,P E G K,P K M S,P F G J,P E G J,N G I K,P F G K,P I J O,N L S T,N A B G],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k Q M R,k Q O E,k A A J,k A G A,k D K J,k I I E,k J B R,k J F Q,k L T O,k D K I,k F J F,k B J F,k Q O K,k B J G,k I R J,k J A M,k J F L,k M O K,k F L A,k E B R,k D G T,k A M S,k F L B,k Q M T,k G M E,k G M I,k G M J,k L M I,k L Q J,k M R J,k M S R,k L S F,k G A L,k A O S,k A O R]), ([P I L S,P B E F,P D E I,P A B D,P F G M,N G I K,P Q R T,P F G J,N L S T,P K M S,P B D L,P E G K,P E G J,P F G K,P I J O,N A B G],[k A A E,k A A K,k A A R,k Q M R,k Q O L,k F J E,k A A J,k F I E,k Q O J,k I A S,k I B A,k M T A,k F J F]),
  ([N A B E,P B E I,P K M S,N G I K,N L S T,P I J O,P A B D,P F G M,P Q R T,P F G J,P B D L,P F G K,N B E G],[k A A A,k A A B,k A A K,k A A O,k A A R,k Q F E,k A A T,k Q M R,k A B T,k D O A,k D O B,k G O D,k A A J,k D M R,k D Q G,k Q O M,k M M G,k M M I,k M M Q,k M O A,k M T A,k M T L,k F Q F,k F J F,k F L R,k G O F,k L E I]), ([N I L S,P B E I,P A B D,P F G J,P K M S,N G I K,N M Q R,P B D L,P A B E,N L S T,P I J O],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k F A J,k M M I,k M M G,k F J E,k A A J,k A G A,k G B F,k F Q F,k M T L,k G B E,k M M Q,k M O A,k M T A,k M K M,k F L R,k F A A,k M S R,k L K O,k G A L,k L R E,k A O R,k A O S]),
  ([N J K M,N K M O,P A B E,P I L S,P I K M,P A B D,P B D L,P F G J,P D G K,N B E G,N M Q R],[k A A B,k A A K,k A A O,k A A S,k F K Q,k F Q F,k Q O K,k A A J,k A G A,k I T L,k L J S,k E A L,k E G L,k M S R,k A O A,k A K S,k L L D,k G A L,k F T O,k K O T,k K Q O,k K R F,k E I F,k E E O,k J K S,k J A T,k G E D,k E B S]), ([P K M Q,P I K M,P A B D,P B D L,P K M S,P A B E,N J M O,P F M S,P E G K,N E I Q,P J K M,N F I Q],[k A A A,k A A E,k A A K,k A A O,k A A R,k Q F E,k L Q K,k G J E,k J F I,k J F J,k M K O,k M O K,k A F K,k A A J,k E A B,k F R K,k B L F,k B B S,k J F Q,k A I R,k B J G,k E R I,k A D B,k B J O,k J K M,k E G I,k K M R,k K O Q,k F T T,k G A L,k A G O,k O A I,k G D E,k F A F]),
  ([N K M O,P A B E,P Q R T,P F G K,P K M S,P A B D,P B D L,P F M S,P I L S,P B E I,P F G J,P D G K,N B E G,N G I K],[k A A A,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k A B M,k G B G,k F J F,k A A J,k A F T,k E A B,k F R K,k B S E,k Q L M,k Q O R,k I K K,k J F Q,k A D E,k J G J,k G B J,k I T Q,k J A M,k M O K,k E G M,k F A K,k F L A,k E B R,k G B K,k I F M,k Q M T,k G S J,k Q O S,k D F K,k D I F,k F I E,k F M G,k M S R,k G I M,k G T B,k L D F,k L J K,k L T F,k L B O,k D A I,k G B L,k G A S,k G T F,k M R J,k E G F,k L S F]), ([P B E I,P I J O,P F G J,P A B D,P Q R T,N L S T,P K M S,P F G K,P B D L,P F M S,P D G K,N B E G,N G I K,P F G M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k Q O O,k F J E,k M K B,k A A J,k A G A,k E A B,k D K D,k Q O Q,k G B E,k J F Q,k Q O T,k D D O,k D F I,k J B R,k J G M,k M T A,k O A I,k Q O J,k I L A,k J F B,k E G E,k G S S,k B I S,k L O L,k A O I,k E G I,k A K F,k K D Q,k I B M,k G F F,k E I A,k J K F]),
  ([P K M O,N B E I],[k A A A,k A A B,k A A K,k A A R,k B S D,k A A J,k B S B,k J G M,k M T A,k E G R,k I R T,k I A S,k E A R]), ([N B E F,P I L S,P K M S,N B E I,P I K M,P A B D,P B D L,P F G J,P D G K,N B E G,N M Q R],[k A A A,k A A E,k A A I,k A A K,k A A O,k A A S,k Q F E,k Q Q B,k F R K,k E G T,k A A J,k D M R,k E A B,k J F Q,k Q O R,k G Q Q,k I S D,k J A M,k A I O,k E A R,k E G A,k E I B,k I B E,k G S D,k I B Q,k L K F,k A K F,k E D D])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P J K M,N E F I,P I K M,N M Q R,N D L M,P E G K,P K M S,P F G J],[k A A A,k A A K,k A A O,k A A S,k I T Q,k J A M,k M O K,k A A J,k E B R,k J F Q,k I F M,k F L A,k Q M T]), ([P I L S,P I K M,P F G J,N B E G,N M Q R,P A B D,P B D L,P D G K,P E G K,P K M S,N B E I],[k A A E,k Q Q B,k Q Q D,k F R K,k A I I,k G A I,k Q Q E,k Q O K,k Q O R,k D O A]),
  ([N B E I,N B E G,P A B D,P F G J,N M Q R,P K M S,P B D L,P D G K,P E G K,N G I K],[k A A A,k A A B,k A A K,k A A O,k Q Q B,k A F G,k A A J,k F J F,k Q Q F,k M M I,k M O A,k F K Q,k F Q F,k E E O,k I T L,k K R F,k M S R,k G A L]), ([N J K M,P I K M,N I J O,P B D L,P A B D,P E G J,P F G J,N K M O,N M Q R],[k A A B,k A A D,k A A K,k A A O,k A A S,k Q F E,k B S G,k F F R,k F K Q,k F Q F,k Q O K,k F J B,k A A J,k E A B,k B S R,k I R E,k L B D,k M M S,k G S L,k M S R,k M R R,k E R O,k G A L,k G T F,k K Q L,k L R B,k E D G,k B G L,k B G K]),
  ([N K M O,N B E G,P A B D,P F G M,P Q R T,P F G J,N L S T,P K M S,P B D L,P F M S,P D G K,P F G K,N G I K],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k Q F E,k Q M R,k D G O,k F J F,k A A J,k A G A,k E A B,k F R K,k D K I,k I K K,k J F Q,k G A I,k B M A,k E G M,k Q Q G,k G O D,k G O G,k Q Q A,k B B B,k B L M,k B S J,k B B A,k E G L,k E B B,k Q Q I,k I B Q,k I L D,k J A M,k J F L,k M M I,k M O K,k Q Q E,k E E L,k B G L,k D G T,k Q O T,k G S D,k F T O,k F T T,k B G K,k B G T,k F A Q,k D M R,k K O F,k E D G,k E D K,k Q O J,k I G O,k K O E,k E R I,k Q O A,k K B O,k F G F]), ([N B E G,P K M S,P F G M,P Q R T,P F G J,N L S T,P A B D,P B D L,P F M S,P D G K,P F G K,N G I K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A R,k Q F E,k Q M R,k Q Q J,k F J E,k M K B,k A A J,k E A B,k D K D,k Q Q B,k D F I,k J B R,k J G M,k M T A,k Q Q A,k O A I,k G O E,k I L A,k M M G,k J F B,k D R K,k Q O J,k G F F,k E G E,k K D Q,k G S S,k E G I,k L O L]),
  ([P K M O,P B E F,P F G M,P A B D,P Q R T,P F G J,N L S T,P K M S,P D E I],[k A A A,k A A B,k A A K,k A A R,k Q Q B,k B S D,k A A J,k B S B,k J B R,k M T A,k G O E,k M M G,k Q O J]), ([N J K M,N G I L,P B E G,P I K M,N K M O,P A B D,P I L S,P B D L,P D F I,P F G J,N M Q R],[k A A B,k A A K,k A A O,k A A S,k F F R,k F K Q,k F Q F,k A A J,k A G A,k B E M,k G O S,k I T L,k L J S,k J A B,k A F M,k M S R,k A O A,k E E F,k G A L,k F T O,k K R D,k K R F,k E T L,k J Q M]),
  ([P I L S,P B E G,P A B D,P F G K,P K M S,P F G J,P I K M,P B D L,P F G M,P Q R T,N L S T,P E G I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k A I K,k G M S,k B S D,k A A J,k J O M,k A I G,k E A B,k F R K,k G O G,k J F Q,k J G M,k Q O J,k Q Q M,k I L D,k I T Q,k M O K,k E T E,k J O R,k J Q A,k I G O,k F T O,k F T T,k B J G,k E R I,k B J F,k K B O,k E D K,k K E E,k K O E,k D A G,k D I F,k F G D,k J G B]), ([P K M S,P A B D,P B D L,N L S T,P E G I,P F G J,P F G K,P F G M,P Q R T,N G I K,N B D G,P F M S],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k O L T,k Q M R,k A A J,k F R O,k D K J,k J A B,k G A J,k D K I,k E E F,k Q Q K,k A F E,k A I G,k J O K,k J O M,k K F K,k Q Q L,k F K G,k F K J,k F J F,k B T M,k I F M,k Q Q O,k B T F,k M M I,k M M T,k M O A,k M T L,k F F R,k F K Q,k F Q J,k E Q R,k L K O,k Q J M,k G M T,k M O S,k G M G,k E B Q,k B A M,k L R J,k E T S]),
  ([P B E G,N I Q R,P F G O,N O R T,P B D L,P A B D,N I K O,P I O R,P I K M,P G K M,P E G I,P G I L,N B D G],[k A A K,k A A O,k A A S,k Q F E,k G M Q,k G M R,k A F E,k O E T,k A A J,k J O M,k E A B,k A K S,k M L S,k M L T,k I D B,k G A J,k G A L,k K F L,k K F T,k B A O,k E Q R,k E T S,k K O L,k L R L]), ([N D L Q,N I L S,N D L M,N M Q R,P I K M,P J K M,N L S T,N O R T,P E G J,P D G K,P G K M,P D F L,P D E L],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k E O K,k K R D,k B S E,k B A G,k A A J,k K R E,k D K E,k E A B,k K Q A,k K Q Q,k J F Q,k M S S,k L D O,k L D Q,k L K L,k M M L,k B M A,k B O S,k E B R,k F G K,k F K K,k F L R,k K F I,k K Q J,k M M Q,k E R I,k B G K,k K G B,k E D G]),
  ([N I L S,P I K M,P I O R,P B D L,P A B D,P J K M,N L S T,N O R T,P G K M,N G K O,P F G O,P E G I,N B D G,P Q R T],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k Q F E,k F F I,k F K D,k O L T,k E E F,k M O T,k Q M R,k B T B,k A F L,k A A J,k A G A,k E A B,k F R O,k M O A,k G A J,k Q Q R,k E G M,k K F L,k E A L,k Q Q S,k G A L,k M L T,k M S R,k G S B,k J A I,k E Q R,k E B R,k I F I]), ([P K L Q,N F I O,N D L M,P A B D,P I L S,P G K M,P F G K,P J K M,N M Q R,P G K L,N F I K,P E G K,N K M O,N F I J,N O R T],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k K F S,k J A A,k L J R,k D D F,k A A J,k E A B,k E B L,k D D E,k I R O,k J F Q,k M S L,k O A I,k I T L,k B O S,k E K D,k F L A,k F L R,k Q O D,k M O L,k M O M,k F G D,k B G K,k G S M,k E D G,k E R I,k I G J]),
  ([P D F I,P E G K,P A B D,P G K M,P F G K,P I L S,P Q R T,P J K M,N O R T,P F L S,P D G K,P B D L,P G K L,N K M O,P I O R,P I K M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k Q F E,k Q M R,k I F G,k B S D,k A F L,k A A J,k A G A,k E A B,k F R K,k I G F,k I K K,k J F Q,k G A I,k K F L,k K F T,k E A L,k Q R A,k M S R,k D B G,k G A L,k K Q A,k K Q Q,k K R D,k L D Q,k L B O,k M S S,k B O S,k F L A,k G T F,k K S F,k J G B,k F L R,k Q M T,k L K G,k G S D,k L K E,k A R K,k D A E,k D A K,k I M B,k E E T,k K B O,k G A D,k E R I,k M R J,k K D E,k L S E,k E D G]), ([P F L M,N D L M,P D F L],[k A O O,k A O Q])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N D F G,P E G I,P F L S,P B D L,N L S T,P Q R T,N G I K],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k O L T,k B S D,k A A J,k A F O,k A G A,k D L T,k E B L,k E B M,k E B O,k E B Q,k E A B,k F R O,k D I K,k D K J,k J F Q,k J A B,k B K S,k G A J,k D K I,k B M A,k E E F,k Q Q Q,k Q R D,k D F Q,k D G M,k F J I,k F M I,k F Q K,k M T R,k F M F,k K G F,k L K K,k L K L,k F K L,k E T E,k E B R,k Q Q T,k Q R B,k B A R,k E G M,k E T S,k J O R,k J Q A,k L R T,k K G B,k F T O,k J G D,k E R I,k L K G,k K B O]), ([P J K M,N E G K,P Q R T,P I L S,P F G S,P D E L,N D L O,P D F G,N D L M,P E G I],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k Q F E,k D B E,k M K D,k E A M,k A A J,k E T L,k G T M,k G T Q,k J F Q,k K F S,k B M J,k E Q B,k E Q F,k B M B,k B O T,k M D F,k M G E,k M O O,k B Q A,k G T S,k G T R,k M R J,k M D S,k M E L,k M S R,k I E S]),
  ([P G K M,N J K M,P Q R T,P E G I,N G I O,N G I L,P D F G,N D L M],[k A A B,k A A I,k A A K,k A A O,k Q F E,k B O O,k Q M R,k K F S,k B M J,k A A J,k A J T,k B O Q,k F Q F,k E Q B,k E Q F,k M D E,k B M B,k M G E,k M O O,k G T S,k G T R,k M R J,k M D S,k M E L,k M S R,k I E S]), ([N E G K,N D L M,P Q R T,P E G I,P D F G,P I L S,P F G S,P D E L,N D L O],[k A A E,k A A I,k A A K,k A A R,k Q F E,k Q R F,k E T K,k D B E,k E A M,k A A J,k G T M,k G T Q,k Q R G,k E Q A,k E T L,k I E I,k M T A]),
  ([P K M O,N J K M,N L S T,P E G I,P K M S,P Q R T,N G I K,P F M S,P D F G,P B D L,P E G K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A R,k Q F E,k Q Q B,k Q M R,k F J E,k M K B,k A A J,k I R L,k A J T,k A I J,k D K D,k D F I,k J G M,k M T A,k B Q O,k E Q A,k O A I,k I A D,k I L A,k E Q E,k J F B,k B O J,k M D M,k B F D,k E Q G,k K D R,k G K L,k A G B,k D M K,k Q Q Q]), ([P A B D,P B E F,N K M O,P K M Q,P I K M,P D F K,P D I L,P I L S,P B D L,P L Q S],[k F T O,k G A L,k K Q O,k K R F,k E S A,k J Q L]),
  ([N B D I,N F I K,P A E F,N A B D,P B F G,P F G K],[k A A K,k A A O,k D M L,k J J B,k A A J,k E Q R,k I L S]), ([N J K M,P E G K,N L S T,P B D L,P I L S,P D F G,N D L M,N G I K,P E G I,P Q R T,P F M S],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k O L T,k Q M R,k A A J,k A J T,k E A B,k E O M,k F Q K,k F Q F,k D K J,k I R O,k G T M,k A M B,k Q R J,k D K I,k E Q B,k B R B,k F F R,k F J F,k F K Q,k A M J,k E Q G,k G S L,k Q J M,k I F L,k B O K,k I F B,k B F E,k D R R,k E F R,k E O S,k E O T,k B O J,k B R S,k G E A,k I A B,k K B S,k B Q M,k M S R,k E R S,k Q R K,k A B D,k D M B,k D O I,k Q R L,k G K T,k F K A,k F K B,k M D B,k M D D,k G L Q,k D J T,k B J R,k K Q O,k F R E,k K I M,k E S A,k G L G,k J K O]),
  ([N D I L,P F G K,P D F G,P F G M],[k A A E,k A A I,k K D B,k K E B,k F M A,k D A G]), ([N D L M,P I L S,P D F G,N L S T,P B D L,N G I K,P E G I,P Q R T,P F M S,P F G S],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k Q F E,k O L T,k Q M R,k A F L,k A A J,k A J T,k E A B,k J F Q,k G T M,k F J T,k G L O,k Q R I,k I A I,k K F L,k Q R M,k E Q B,k F M G,k F M I,k B O M,k B S I,k D D L,k D D O,k K G F,k M K O,k E O R,k B S F,k E M E,k B R B,k Q J M,k Q Q E,k A K Q,k E Q G,k E R I,k G S B,k I B O,k Q R O,k E I B,k A R Q,k Q F J,k A R O,k F F A,k O A I,k G A L,k G K T,k D M K]),
  ([P I L S,P D F G,P B D L,N L S T,N G I K,P E G I,P Q R T,P F M S,P F G S],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k Q F E,k O L T,k Q M R,k Q R Q,k D B E,k A A J,k A J T,k E O M,k F R O,k F R K,k A S B,k G L I,k D K J,k G T M,k G T Q,k A M B,k G A J,k G L K,k I M R,k F M A,k D K I,k F J O,k B M J,k M S S,k G L L,k I F R,k E Q F,k E Q T,k I E Q,k M E J,k E Q B,k I E K,k K D B,k E T L,k G F J,k G K R,k D M K,k Q G B,k I L B,k I E F,k F K Q]), ([P J K M,P D I J,P B D L,P L M Q],[k A A A,k A A K,k A A O,k I L B,k K G F,k A A J,k G L K,k M S S]),
  ([N B D I,N A B D,N I K O,P D F G,P I K M,N K M O,N M Q R,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k Q F E,k D M K,k D M L,k F R K,k A A J,k A B E,k D M A,k E O M,k A Q B,k A R A,k Q R S,k J J E,k A Q M,k F K Q,k F Q F,k I K K,k I E F,k I F L,k D S R,k D O I,k D R R,k Q R L]), ([N J K M,P D E J,P D F G,N L S T,N I L S,P I K M,P B D I,P I K Q,N M Q R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k Q F E,k M O R,k F Q F,k M M G,k A A J,k B T R,k E O M,k F K T,k G K M,k M T L,k M O A,k I E A,k I E F,k K G T,k E O S,k F A T,k B L M,k M M Q]),
  ([N K M Q,P D F G,P F G K,P B D L,N M Q R],[k A A E,k A A K,k A A O,k F M G,k F R K,k A A J,k K F S,k M S S,k G L K]), ([P B D I,P D F G,P B D L,N L S T,N I L S,P I K M,P I K Q,N M Q R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k Q F E,k F K D,k M M G,k A A J,k B T R,k A J T,k E O M,k M T L,k M O A,k M O E,k I D Q,k I E A,k B T E,k B M B,k B M S,k M S R,k E Q B,k E Q G,k Q S B,k G K M,k M K O,k M M S,k K G R,k Q S A,k E T S,k D L R,k M F L,k G A L,k K Q E])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P E G I,N G I K,N L S T,P F L S,P B D L,P Q R T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k Q F E,k O L T,k Q M R,k Q R E,k M K B,k A A J,k F R O,k A J T,k M S Q,k B K S,k D J Q,k J F D,k D F T,k G L O,k K J D,k B M J,k E Q F,k B F T,k Q R R,k F K D,k M M G,k M O A,k G T L,k M T A,k M T M,k B M B,k M K M,k F J F,k F J K,k E Q B,k M S R,k Q S D,k Q S B,k E E O,k Q R T,k K R F,k G A L]), ([N G I K,P B D L,N L S T,P F L S,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k Q S E,k A A J,k A F T,k E O M,k F R K,k B A G,k B A J,k E S O,k E S Q,k E S S,k D K J,k J F Q,k J G M,k J A T,k M O A,k I T F,k D K I,k E T E,k E T L,k E B S,k I D R,k M L E,k A L T,k D L T,k E B L,k E B M,k G Q G,k G E Q,k I T L,k J A B,k L K K,k M S R,k D R G,k F Q F,k G A L,k K R D]),
  ([N E G I,P F G J,N K M O,N D L Q,P K M Q,N K Q R,N I K Q,P E G K],[k A A D,k A A S,k B A G,k E G K,k E S M,k J Q I,k M L A,k K Q O,k E T J,k L L D]), ([P G J O,N A D E,P G I K,N D L Q,P K M Q,P E G J],[k A A A,k A A B,k A A D,k A A K,k A A R,k Q F E,k B L I,k A A J,k D O T,k I R F,k L A R,k L B D,k M T A,k K O O,k L E O,k L R A,k K O T,k E K J,k J Q G,k J K R,k D O Q]),
  ([P B D L,P F L S,N L S T,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k Q S F,k B S D,k A A J,k E A B,k E O M,k F R K,k B L G,k B S B,k D I K,k B E D,k G O M,k I D M,k I T B,k I T D,k D I J,k B E B,k J A B,k A F M,k D L T,k E B L,k M S R,k M T A,k M T L,k M T M,k G R S,k E D S,k E E F,k G A I,k I T R,k G A L,k K G D,k D E I,k K Q R,k F O D,k F J D,k K R D,k B S K,k E T L,k Q S G,k G T J,k L B B,k E A L,k G D I,k Q S I,k B L L,k F L R,k F K L,k M L A,k M R O,k E J K,k E Q M,k J Q J,k I F F,k K Q O,k E D B,k E S A,k L R S,k G T D]), ([P G I K,P J O R,N L S T,P Q R T,P E G I,P K Q S,N B D L],[k A A A,k A A B,k A A D,k I Q T,k B S D,k B S B,k I Q R,k J S K,k M T M,k E J K,k M L A]),
  ([P J K M,P F G M,N Q S T,P L Q R,P K M Q,N F L Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k Q F E,k L R F,k J F J,k M K O,k B S D,k A A J,k E A B,k F M Q,k I M G,k J G G,k J F Q,k L O D,k E R I,k K B O]), ([N G J O,N D L Q,N K M O,N B D L,P K M Q,P F G J,N L S T,P Q R T,P E G I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k E F M,k E F O,k D G K,k O L T,k Q M R,k A A J,k D J T,k O B B,k F R K,k J F Q,k F L O,k A S G,k B O T,k D D M,k J T S,k E F K,k B R B,k E Q B,k J D A,k O A Q,k E Q G,k E D L,k E L F,k J S S,k I I O,k A F M,k L R A,k Q S L,k E E B,k E K J,k E T L,k F K Q,k J T R,k B O K,k J S L,k F M K,k B O J,k E K E,k Q S K,k J S B,k K R A,k F J F,k E G L,k F R E,k Q O K,k M M S]),
  ([P I K M,N D L Q,P K M Q,N K M O,P D G K,N D F K,N B E G,P F I L,P F G J,N J K M,N M Q R,P M Q S,N F L Q],[k A A K,k A A S,k J A S,k M M S,k E B S,k Q O K,k G E D,k D O A,k E A L,k J K S,k A K S,k E I F,k I D A]), ([N D L Q,P E G I,P F L S,P K M Q,N K M O,P F G J,N L S T,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k Q M R,k Q S J,k B S D,k A A J,k E A B,k F R K,k E F M,k E F O,k J T T,k Q S M,k B S B,k J F Q,k A S G,k D J T,k J T Q,k L K R,k L L D,k B Q A,k D D M,k E F K,k A F M,k K Q O,k B E S,k I T O,k B Q I,k J D A,k J A B,k E D L,k E E F,k I I O,k K R D,k L Q S,k E T L,k F R E,k J Q I,k Q S O,k F J F,k G T J,k L B B,k E A L,k G D I,k Q S I]),
  ([N I K M,P D L Q,N K M O,P F L S,P K M Q,P E G I,N B D L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k Q F E,k F E O,k F J F,k B S D,k A A J,k E A B,k B L G,k L A Q,k B S B,k B O K,k G G R,k G R S,k I Q Q,k J S K,k L B B,k B O J,k M S R,k D O Q,k E J L,k G T F,k A B R,k L R A,k G A T,k E K J,k E G A,k J L O,k L S D,k G G B]), ([N J K M,P E G J,P F G J,P K M Q,P I K M,N L S T,N B D L,N K M O,N M Q R],[k A A B,k A A K,k A A O,k Q F E,k D D Q,k F K Q,k Q O K,k A A J,k E A B,k D D M,k I R E,k J S L,k L B D,k M M S,k M S R,k E K E,k G T F,k L Q S,k F R E,k D J T,k D K A]),
  ([P Q S T,P L Q S,N L S T],[k D K A,k D J T]), ([P A B E,P F K L,P I L Q,P L Q S,N F K O,P B E J,N D I J,P E F J,N A I J],[k A A K,k Q F E,k J K F,k J K M,k E A B,k G F M,k E G F,k K B Q]),
  ([N F L Q,N E I K,P F G J,P K M Q,P Q R T,N L S T,P J K M,N K M O,P F L S],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k O L T,k D E A,k L R F,k B L B,k Q S J,k B S I,k G J E,k I L B,k J F J,k M K O,k A A J,k E A B,k D E E,k E D D,k J F B,k Q S T,k B I K,k D B I,k J F Q,k J G J,k L Q T,k A K F,k F M Q,k F F Q,k B J G,k E R I,k B O T,k B Q G,k I B O,k B J F,k E Q B,k E Q G,k E I B,k E D K,k L Q I,k L O J,k Q S L,k D T L,k F M I,k Q T A,k F M E,k D M R,k J L B,k J O T,k Q O F,k F T T,k K O E]), ([P L Q S,N F L O,N B D L,N K M O,P J K M,P F G K,P K M Q,P F L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k Q F E,k I L B,k J A L,k M K O,k J F B,k A A J,k E D M,k E A B,k E B R,k D B I,k B K F,k J F Q,k G E L,k I I O,k G T F,k I G A,k D B G,k B K G,k F M E,k D S G,k E G G,k E Q T,k B A A,k G G J,k E S A,k L Q I,k L Q K,k D T L,k B J G,k E R I,k J L B,k B J F,k J O T,k D R A,k F T T,k K O E])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P I Q S,P D I Q,P E G J,N G K O,N D I J,N M Q R,P G K L,N F I K,P K O T,P K L Q,N K M O,N F I J,P B G J],[k A A S,k Q F E,k E Q B,k I E G,k Q O D,k D L T,k E G M,k F T T,k J Q A]), ([N Q S T,P E G J,N B D L,N M Q R,N F I K,P K O T,N K M O,P B G J,P J K M,P K M Q,P F L Q,N G J O],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k B G G,k I L B,k J F J,k B S D,k B L L,k A A J,k E B S,k E A B,k O A S,k B M J,k J F Q,k M S L,k F K L,k F L R,k E Q F,k B O T,k I G F,k E Q B,k B I I,k E D M,k Q T D,k A M L,k F R A,k F R R,k O A I,k A G J,k F M A,k E E F,k K O I,k Q T E,k M O L,k M O M,k F G D,k B G K,k G S M,k E D G,k E R I,k I G J]),
  ([P E G J,P I K M,N L S T,N K M O,P F G J,P Q R T,P F L S,P K M Q],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k O L T,k Q M R,k Q S J,k B S D,k A A J,k E A B,k F R O,k Q S S,k J F Q,k D E A,k I R I,k I S B,k J A L,k B Q A,k E K D,k F L A,k E A R,k E B R,k B O T,k I B A,k I F L,k E Q B,k Q T B,k Q T F,k Q S T,k M S R,k O A I,k D D E,k F M A,k L Q G,k I G I,k M O J,k M O L,k M O O,k M T L,k F G D,k B I A,k F L R,k G S M,k M O M,k E R I,k B G K,k I G J,k E D G]), ([N I Q S,P I K M,P K M Q,P F G J,P D F L,N E G J,P G J M,N B D L,P E G I,N L S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k B A E,k M O J,k D B R,k A A J,k E A R,k D G G,k M L K,k M O O,k I B A,k D G E,k E T E,k E G S,k F A E,k I T L,k D A D,k M S R,k D B G,k Q S T,k F K D,k F Q M,k J R T,k L Q R,k D O A,k E G L,k G E L,k L K O,k J J I,k I F L]),
  ([P F I K,N E G J,P E G I,P L Q S,P D F L,P I K M,P K M Q],[k A A K,k A A O,k A A S,k B A E,k I F L,k L R E,k A A J,k E A R,k J O M,k G E L,k J A T,k I B A,k D O A,k E G S,k J J I]), ([P F L Q,N F I K,N I L Q,P I Q S,P D F L,P F I L],[k A A G,k A A K,k A A O,k Q F E,k B I L,k I I O,k E A B,k M L G,k G S J,k E Q R]),
  ([P E G I,N K M O,P F G J,P K M Q,N L S T,P Q R T,P F L S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k Q S J,k Q S Q,k A A J,k Q S R,k J F Q,k Q T G,k D D B,k D D M,k E A L,k E T E,k E T G,k E T I,k B E S,k G O S,k I T L,k I T M,k I T O,k L J S,k B O J,k J A B,k A F M,k M S R,k F B B,k E K T,k E E F,k Q S T,k J R L,k A K S,k A O A,k Q T I,k Q T J,k A G Q,k E B S,k I G A,k Q T K,k L Q S,k L R A,k F R E,k E T L,k I D A,k I L M,k J S B,k E I F,k E E O,k D O A,k M L G,k J L L,k G G B]), ([N K M O,P F G J,P K M Q,N L S T,P Q R T,P F L S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A S,k Q S J,k Q T L,k B S D,k B D S,k A A J,k B A G,k E G K,k E S S,k B S B,k J F Q,k B A F,k J S F,k B L R,k E T E,k A F M,k J S B,k B E S,k I E F,k I T L,k I T O,k E D S,k E T L,k M S R,k E K T,k L R A,k I J J,k J R L,k G E L,k I I O,k J I T,k M L G,k D O E,k E S Q,k J S D,k I J D,k F A A]),
  ([P G K L,N F K M,P F G J,P A B D,N E I K,P Q R T,N L S T,P K M S,P K L S,P F G K,P F G L],[k A A A,k A A B,k A A K,k A A S,k Q F E,k I E I,k B F I,k M M G,k E A B,k E B O,k G S S,k Q O J,k E G E]), ([P F G J,P K M Q,N L S T,P Q R T,P F L S],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k Q F E,k Q M R,k Q S J,k Q T M,k B S D,k M K B,k A A J,k E A B,k D K D,k J F G,k Q Q B,k B S B,k D F I,k J B R,k J E I,k J G M,k M T A,k M T E,k J S D,k I M S,k J D A,k J E R,k O A I,k E Q A,k I L A,k J A J,k M M G,k D M Q,k E D L,k E Q E,k J F B,k E B R,k Q T O,k I F J,k M D M,k E Q Q,k E Q G,k Q O I,k D M R,k E G E,k G S S,k B I S,k L O L,k A O I,k E G I,k A K F,k K D Q,k I B M,k G F F,k E I A,k J K F]),
  ([P I L Q,P A B E,P B E F,P D I L,P L Q S,P D F I],[k A A I,k G F M,k I G A,k J J K,k E Q T]), ([P F G K,N Q S T,P B E F,P D F I,P F L S,N B D L,N E G J,P G J O,P K M Q,P G K L,N E F K,N L S T,P D F G],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k Q F E,k A M J,k I E G,k I E I,k I E K,k K B B,k K D B,k A A J,k I E M,k E O M,k F R R,k F O A,k M T A,k I D M,k B R B,k E S A,k E T L,k F J F,k I I A,k J S B,k I F L,k F M Q,k D O A,k E G O,k G A T,k Q T R,k L F I,k L G B,k I I O,k A T L,k M L G,k E Q R]),
  ([N F G K,P D F G,P Q R T,P G J K,P K M Q],[k A A B,k A A D,k A A I,k A A K,k A A O,k Q F E,k A A J,k E O M,k E Q A,k E Q B,k E Q D,k M G E,k B R K,k I E E,k I F D,k B E J,k B M B,k B M J,k M O A,k M O O,k E Q F,k I D R,k I E D,k M D E,k M D S,k M R J,k M S R,k M E L,k I E S]), ([P K M Q,P F L S,N L S T,P Q R T],[k A A B,k A A D,k A A K,k A A O,k A A S,k Q F E,k Q S J,k Q T Q,k A A J,k A T D,k B D R,k E B L,k E F R,k E O O,k E O Q,k E O S,k A T A,k E B R,k Q T T,k B O J,k B F J,k I E G,k B F I,k M S R,k J R S,k Q S T,k Q T S]),
  ([P D F G,P I L Q,P F G K,P L M Q,P M Q S,P G K M],[k A A D,k A A K,k A A R,k Q F E,k B F L,k K F S,k A A J,k E O M,k Q R O,k I M S,k I D Q,k I M B,k F J O]), ([N F I L,P I L Q,N K M Q,P Q R T,P F J K,N B D L,P F G K],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k Q F E,k Q M R,k D F K,k B I J,k A A J,k E A B,k F M G,k F R K,k B I I,k M S R,k M S S,k L K E,k E D M,k R A B,k D A G,k I M B,k I I I,k D L T,k E B L,k E F K,k E E S,k K D E,k E S F,k L K R,k K T A,k E D G,k G T F,k G A D,k M R F,k M R J,k M T O,k L S E,k F L R])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P I L Q,P F J K,P Q R T,N K M Q,N B D L,P F G K],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k R A D,k D F K,k A A J,k E O M,k F Q F,k F R K,k M S R,k M S S,k I G A,k I T I,k J B B,k E B R,k F J O,k L K L,k J D A]), ([N D F I,N I L M,P D G I,P L M Q,P M Q S,P J K M],[k A A A,k A A E,k A A K,k A A O,k A A R,k A A S,k M J Q,k A A J,k E B R,k E B S,k L K L,k J A T,k I I I,k J D A,k K B D,k F J O,k E J M,k J R I]),
  ([N L M O,P D F I,N L S T,N G I K,N E F I,N B D L,P M Q S,N M Q R,N E I J,P F L S,P B E F,N F L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k E F K,k D T G,k E S F,k F I K,k I F F,k F G T,k F J E,k D A F,k E Q T,k A A J,k G A T,k G F S,k E Q M,k J R S,k E R A,k A E O,k I F R,k I G D,k A E F,k F J O,k M L I,k M L J,k D R L,k E Q R,k E S Q,k A M Q,k I F J,k J R T,k I I E,k M T L,k D O A,k F L R,k L E A]), ([P B E F,P F G K,N L S T,P F L S,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k Q S J,k R A A,k B S D,k A A J,k A F B,k E O M,k F R K,k F M G,k F O D,k F Q F,k J A B,k J F Q,k M S S,k B Q Q,k J G B,k J S G,k L K G,k A F M,k J R R,k E D S,k E E F,k E R I,k R A E,k D A K,k K E F,k L K E,k R A F,k J R Q,k A K B,k A M T,k I A Q,k I I I,k L K J,k R A G,k I M S,k J T B,k K F S,k K F T,k K G B,k D O S,k E B L,k E Q R,k L K K,k M O A,k E K D,k G E D,k J K A]),
  ([P L M O,P E F I,P I J M,P M Q S,N M Q R,P G K M,P F G K,N B D L,P B G J],[k A A I,k A A K,k A A R,k Q F E,k D A G,k A A J,k E A B,k L K E,k I M S,k G S D,k J T A,k M M L,k F L L]), ([P D F I,P F G K,P G K M,P F K M,P M Q S,N M S T,N B E F,N M Q R,N B D L,P J K M,N K Q R],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k Q F E,k B S I,k I F G,k B K A,k F R K,k M J Q,k A A J,k D M R,k E A B,k E F R,k E G A,k J A B,k J F Q,k A K B,k G R S,k I A Q,k F E T,k B T R,k G S I,k B I I,k E D M,k I I I,k L K K,k B O S,k E K D,k R A J,k B K Q,k E F K,k E G I,k G F S,k G T I,k L S I,k E G F,k G T B,k K B Q,k M T R,k I M B,k F L R,k F A F,k F F A,k J L K,k G S D,k E G Q,k M M Q]),
  ([P F G K,P F L S,N L S T,P Q R T],[k A A D,k A A E,k A A K,k A A O,k A A S,k Q F E,k O L T,k Q M R,k Q S J,k R A A,k R A I,k A A J,k F R K,k D I B,k F I E,k F M G,k F Q F,k A I G,k M S S,k D G T,k A F D,k R A K,k E D S,k E B T,k R A F,k J B B]), ([P F L S,N L S T,P Q R T],[k A A A,k A A D,k A A I,k A A K,k A A O,k A A S,k Q F E,k Q M R,k R A A,k R A L,k A A J,k E O M,k F Q F,k E B M,k E Q B,k E Q D,k J F Q,k M S S,k M E O,k B R K,k B O T,k I F A,k I F D,k B Q A,k E Q G,k B E J,k B M B,k B M S,k M O A,k D A E,k I D R,k M B I]),
  ([N B D L,P F I L,N L S T,N F L S,P M Q S,N M Q R,P J K M],[k A A A,k A A D,k A A E,k A A K,k A A M,k A A O,k A A S,k Q F E,k O L T,k D T I,k E S G,k M B D,k D K M,k B S I,k J F J,k F R K,k A A J,k E O M,k F R O,k D B K,k J F L,k B S F,k F I E,k F M G,k G I M,k M B A,k D J G,k D G T,k B Q Q,k L K J,k L K L,k B O G,k B L A,k F J K,k E B R,k E Q L,k B T R,k B G A,k L Q Q,k M G S,k E Q B,k M A A,k R A K,k M T L,k J R Q,k F K L,k E Q M,k E R F,k I G F,k B I O,k F K D,k M M Q,k M O A,k F L R,k E Q R,k E S Q,k L D S,k K F T,k J R T,k G F S,k D O A,k J L I]), ([P J K M,P M Q S,N M Q R,N L S T,N F L S,N I L M],[k A A A,k A A E,k A A K,k A A O,k A A S,k Q F E,k O L T,k D T I,k E L J,k E S G,k F O I,k B S I,k J F J,k A A J,k E A B,k F O L,k A T E,k G I M,k B S F,k F M G,k J F Q,k M A S,k A K J,k D J G,k M B B,k B Q Q,k E D K,k B R R,k E Q L,k B G A,k M G S,k E Q B,k A M I,k L K E,k M A A,k R A O,k M T L,k G L K,k Q S B,k D L T,k E B L,k G A L,k L K K,k E T E,k Q Q S,k B I O,k B I Q]),
  ([N D F G,N O R T,N J K M,N F L S,N G K M,P Q R T,P F G M,P I L S],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k Q F E,k B I O,k B S D,k A A J,k D L T,k E B L,k E A B,k B I Q,k B S B,k L T Q,k E Q T,k L J S,k L K R,k Q O I,k F K Q,k F L R,k D M R,k E G I,k J G M,k M T A,k L T L,k K D Q,k I L A,k E D G,k G F F,k A K F,k J K F,k I B M,k E I A]), ([N G J K,P E F M,P D F G,N J K M],[k A A A,k A A B,k A A E,k A A K,k A A R,k Q F E,k E M B,k F K Q,k B L I,k A A J,k A J T,k E A B,k A M E,k F J E,k I S Q,k J G M,k M T A,k A K Q,k B A B,k K D Q,k I G K,k I L A,k I B M,k G F F,k G K L,k A T R,k E I A,k J O T,k J K F,k D M R]),
  ([P B D L,P I L S,P M Q S,N O R T,N J K M,N L S T,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k O L T,k Q M R,k Q S J,k B S D,k A A J,k E A B,k E O M,k F R O,k F Q F,k F R K,k B I O,k E S G,k B S B,k M A S,k L T S,k D J G,k G L K,k B I Q,k A T E,k E D K,k B L S,k E S S,k B G O,k M B B,k A K I,k B R R,k I D A,k E Q L,k B E K,k M G B,k M G G,k E Q A,k E Q G,k L T G,k R A R,k Q R O,k Q R Q,k E S K,k B A B,k R A S,k I E F,k M F O,k D R R,k E F R,k E O S,k M T A,k M E M,k F E O,k F A T,k Q R K,k D L R,k J K O,k K I L,k G L G]), ([P G J K,N B D L,N F K M,N L S T,N G L S,N F I L],[k A A B,k A A K,k A A R,k Q F E,k L J S,k M G M,k A A J,k E F R,k F I D,k M T A,k J R S,k E S A]),
  ([P I L S,P M Q S,N L S T,P Q R T,N I L M],[k A A D,k A A K,k A A R,k Q F E,k Q M R,k R A M,k A A J,k E O M,k B I O,k E S G,k R A Q,k M A T,k L T S,k B I Q,k A T E,k F Q F,k F J O,k A T Q,k M B B,k L T M,k I M S,k O A Q,k B R R,k R A T,k E Q L,k D M Q,k B E K,k B G A,k M G B,k M G G,k R B A,k E Q G,k E O O,k R A R,k Q O I,k R A S,k E G I]), ([P M Q S,N I L M,P Q R T,N L S T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k O L T,k R A M,k R B B,k B S D,k A A J,k E A B,k E O M,k R A Q,k M M G,k B S B,k F Q F,k F Q K,k M T A,k M T L,k M T M,k M A R,k M M S,k D I D,k E S A,k L L B,k F E O,k F J F,k G T D,k F K L,k G R S,k M A G,k I D M,k L R S,k E B L,k E D B,k L L D,k I F F,k F L R,k E Q M,k M L A])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N D F G,P G J K,N F L S,N M Q S,N L S T],[k A A B,k A A K,k A A O,k A A R,k A A S,k Q F E,k A A J,k D L T,k E B L,k E B M,k E B O,k E B Q,k E A B,k D K J,k I T L,k I T M,k L T T,k B E Q,k J A F,k M A D,k D K G,k M S R,k M T L,k M R S,k G S L,k B L A,k Q S T,k E K L,k E R O,k F R E,k F R G,k A J K,k L Q S,k L Q T,k A J J,k F L R,k J S L,k M A Q,k G A L,k E D G,k K Q L]), ([P B D L,P F J O,P I K M,P K M Q,P L Q S,P D I L,N F I K,P F G K,N F G J,P D L Q],[k A A G,k A A O,k A A S,k Q F E,k G A L,k G L Q,k D R R,k A B E,k D M B,k D O I,k Q R L,k G K M,k G K T,k K I D,k M L G]),
  ([P G J K,N M Q S,N L S T,N F L S,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k E S G,k R B E,k B O K,k B S D,k A A J,k E A B,k E O M,k A T E,k A J T,k I E F,k B O J,k B S B,k J E E,k M A S,k M S S,k A M B,k M B B,k G T T,k A T D,k E F R,k E O S,k B F I,k I D M,k E D K,k B R R,k E R I,k E Q L,k M A L,k B G A,k M T A,k M G O,k M G S,k M I A,k F J F,k O I O,k E R R,k E Q B,k E Q G,k I F L,k I E G,k I E K,k M S R,k E T L,k Q S T,k F M Q,k K Q E,k R B F,k J S B,k D O A,k J L I,k Q T R,k G G B,k L M F,k M L G,k G A R,k E Q R]), ([P J K M,P D I L,P D F J,N B D I,N I L M,P D F G,P K M Q],[k A A A,k A A D,k A A K,k A A R,k Q F E,k M K O,k A A J,k E O M,k I D Q,k F J O,k I M S,k O A I,k Q I L,k G F M]),
  ([P D F G,N B D L,N L S T,N I L M,P Q R T],[k A A A,k A A D,k A A E,k A A K,k A A O,k A A R,k Q F E,k O L T,k R A M,k R B D,k A A J,k E A B,k E O M,k E S G,k R B G,k J F Q,k M A T,k M S S,k A M B,k A T E,k E O O,k B Q A,k A K B,k M B B,k A M F,k B O T,k B R R,k E Q B,k E Q L,k I E K,k B G A,k F M I,k M I A,k E Q G,k K E B,k K E J,k A G Q,k A I B,k R B I,k F K Q,k R A S,k I M R,k E G I,k D M O,k Q Q L]), ([N J K M,N D F G,N F L S,P Q R T,P F G M,N M Q S,P F G K,N G J K,N M S T],[k A A A,k A A B,k A A K,k A A R,k B O Q,k F K Q,k A A J,k B O O,k O D R,k M T A,k O A S,k M M G,k R A R]),
  ([N Q S T,P D I L,N I L M,P J K M,P K M Q,N M Q R,P B G J,P K O T,N F I K,N B D L,P E G J,N G J O],[k A A A,k A A D,k A A I,k A A K,k A A R,k A A S,k Q F E,k A G Q,k M K O,k M K D,k A A J,k E O M,k Q T F,k F I L,k L Q M,k L R F,k G F M,k F J O,k E D D,k I M S,k Q I L]), ([P D I L,N F I J,P K O T,N M Q R,P B G J,N I L M,N L S T,P J K M,P K M Q,N B D L,P E G J,N G J O,N G K O],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k B S I,k M K O,k M K D,k A A J,k E B R,k E A B,k E O M,k E O S,k B S F,k I F L,k R B L,k D L K,k I M I,k Q T G,k O A I,k F F A,k F J O,k G S B,k L T S,k E Q R,k M O A]),
  ([N B D L,N I L M,N L S T,P Q R T],[k A A A,k A A K,k A A O,k A A R,k A A S,k Q F E,k O L T,k Q M R,k R A M,k R B D,k R B J,k A A J,k E A B,k R B G,k D L T,k E B M,k E B O,k J F Q,k M A S,k M A T,k M S S,k J A B,k R B K,k B Q A,k E K D,k E T E,k F L A,k E D K,k J A L,k A K I,k R B M,k E M T,k K D S,k K E A,k K E E,k E G I,k F B E,k Q O F]), ([N D I L,P J K M,N L S T,N F M O,P F G M,P K M Q,N I L M,P D F K,P D G K],[k A A K,k A A S,k Q F E,k E M T,k O L T,k K E B,k K E E,k E A B,k D L T,k F I G,k K D S,k Q O F,k E G I]),
  ([N B E F,P D L Q,P B D L,N I L M,P I L Q,N F I K],[k A A K,k A A R,k Q F E,k E G B,k A A J,k D M R,k E A B,k A B B,k G S B,k G A L,k F F A,k O A I]), ([N L Q S,P J K M,N L S T,P Q R T,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k A A S,k Q F E,k R A M,k M J Q,k A A J,k E A B,k E O M,k M S R,k O A I,k J A I,k M K M,k F F A,k F J O,k E B R,k G S B,k L T S,k I F I,k M O A,k E Q R]),
  ([P J K M,N I L M,P Q R T,N L S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k R A M,k R B D,k R B O,k R B S,k B S I,k A A J,k E O M,k R B G,k B L A,k D J R,k J F Q,k J G J,k M A S,k M A T,k M S S,k J F D,k B Q A,k E D K,k L R F,k M K O,k D F T,k B O T,k B Q G,k A O G,k I T I,k G L O,k E Q B,k E Q G,k F J O,k A M I,k A S D,k R B Q,k G F M,k G K T,k Q I L]), ([N I L M,N L S T,P Q R T],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k Q F E,k R A M,k R B D,k R B T,k M K B,k A A J,k R B G,k M S Q,k B O Q,k F K Q,k D J Q,k B O O,k D F I,k M T A,k O D R,k J F D,k E Q A,k O A I,k B K I,k F M Q,k M A A,k J F B,k B K J,k M E I,k L O J,k E Q G]),
  ([N J K M,P I L M,P F G M,P F G K,N F L S,N O R T,P Q R T,N M S T],[k A A A,k A A B,k A A E,k A A I,k Q G Q,k F Q K,k F R O,k D A G,k M K B,k F R K,k M A B,k D A R,k M A I,k F M A,k D F I,k R A R,k E Q T,k E T L,k F K Q,k K D B,k I E F,k A R L,k G F J,k G K R,k A R K,k Q G B]), ([P D F G,P I L M,P J K M,N M S T,P F G K,N F L S,P F G L,P L M Q,P F G M],[k A A A,k A A E,k A A K,k A A O,k Q F E,k A M O,k Q R O,k F R O,k A A J,k A J T,k A M M,k I M B,k D A R,k J F Q,k M S S,k B I O,k I E K,k I L B,k B O M,k F M I,k A Q Q,k L T J,k A K Q,k E R I,k I B O,k Q F J,k E I B])
]
private def rs33 : List (List Lit × List Cid) := [
  ([P D I L,P I L M,P J K M,P D F J,P L M Q],[k A A A,k A A K,k A A O,k Q F E,k I M B,k A A J,k E A B,k J F Q,k M S S,k A K F,k I G M,k I L B,k I B O,k E R I,k E I B,k Q F J]), ([N L S T,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k O L T,k Q M R,k R A M,k R D A,k B S D,k A A J,k E A B,k E O M,k F R O,k F R K,k E S G,k B T A,k D A E,k D A G,k J F Q,k M A S,k B K T,k D A R,k M A I,k A T E,k J G M,k F G T,k F M A,k E D K,k L L F,k B I O,k M B B,k B M S,k B R R,k E Q G,k E Q L,k B E K,k M G E,k E Q B,k L T E,k M T L,k R D B,k R D D,k D L T,k E B L,k L K R,k F L R,k L T L,k E D G,k R D E,k E E S,k K B Q,k K D E,k E S A,k E R I,k K B O,k F G D,k J G B,k M O L,k M S S,k F T T,k K O E]),
  ([N D F G,P K M Q,P J K M,P B E F,P I L M,P F K M,P D F L,P L S T,P B D I,P A D I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A S,k J F I,k B S D,k D A G,k A A J,k A F Q,k D L T,k E B L,k F R K,k F R J,k J F Q,k M S L,k A B K,k I T O,k G Q A,k D K I,k D A R,k G D E,k B Q A,k E Q T,k D B L,k D B J,k G A D,k G M J,k K S L,k L T O,k E D K,k G E I,k K O E,k K S J,k A R T,k G A A,k D B G,k M O L,k M O Q,k M Q T,k M S R,k F G D,k M T R,k J S O,k F L R,k E R I,k L S A,k I G J,k D Q S]), ([P D F G,N D I L,P F G L,P F G M,P L S T],[k A A K,k A A O,k Q F E,k Q R O,k I E T,k A A J,k E Q B,k M G S]),
  ([N D I L,P J K M,P L S T,P I L M,N M Q R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k Q F E,k B S D,k F R K,k D A E,k D A G,k D R M,k E E S,k M K D,k A A J,k E A B,k E O M,k F G T,k F R J,k A F Q,k A F R,k J F Q,k M S L,k I T F,k K B Q,k D K I,k G Q A,k K I G,k D A R,k B M K,k E S A,k J F L,k E Q T,k B I I,k B I R,k D B L,k B M J,k B M S,k D G T,k E D M,k E D O,k D B J,k E Q F,k E Q G,k E S E,k G S K,k R D I,k L T O,k D L T,k E B L,k D S F,k E D K,k E G F,k G A D,k L K R,k R D G,k K S K,k M S S,k G J I,k J G B,k J I D,k K S M,k J M F,k F G D,k O A B,k J M G,k F L R,k E R I,k L S G,k K D E,k D Q S]), ([P J K M,P I L M,P L S T,N M Q R],[k A A A,k A A E,k A A I,k A A K,k A A O,k A A S,k Q F E,k R D J,k F R K,k A A J,k E A B,k I M B,k R D E,k M S L,k M S S,k D M B,k E D D,k E D F,k D A R,k D J L,k L A K,k J A L,k L Q K,k B J B,k D B L,k E B R,k G T A,k D B J,k I F R,k E Q T,k G S J,k G S K,k M Q G,k L T O,k G A Q,k E G F,k K A A]),
  ([P F G J,P I L M,N K M O,N J K M,N M Q R],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A S,k E K T,k F K Q,k F Q F,k B D S,k B T A,k F R K,k A A J,k J R L,k I T L,k L J S,k I T F,k M S L,k M S R,k I F R,k E S S,k D A R,k E B S,k Q O K,k Q T J]), ([P I L M,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A S,k Q F E,k Q G Q,k R D F,k D A G,k M K B,k E O M,k F R K,k R D K,k F M A,k D F I,k F Q F,k F K Q,k R D L,k B D O,k E B L,k E B R,k Q T T,k I F R,k I E K,k K D B,k E Q T,k E T L,k A R L,k G F J,k G K R,k A R K,k Q G B]),
  ([N F I L,P I L S,P K M Q,P G J K,P Q R T],[k A A B,k A A I,k A A S,k R D F,k R D M,k L J S,k E Q T,k E B L,k Q K K,k Q T T]), ([P I L S,N J K M,P Q R T],[k A A A,k A A B,k A A D,k A A K,k A A R,k A A S,k Q F E,k Q M R,k R D F,k R D M,k B S D,k A A J,k E A B,k E O M,k F Q F,k J F E,k B S B,k I T K,k M T A,k B L S,k E S R,k F J O,k E K T,k F K Q,k F J F,k I M S,k O A I,k J R L,k R D O,k G S D,k I G B,k Q J L,k E B S,k Q O K,k Q T J]),
  ([P I K M,P F I K,P D F L,P G J K,P K M Q,P L Q S,N I K O],[k A A B,k A A D,k A A K,k Q F E,k L R E,k E A B,k E O M,k G T F,k I T E,k L B D,k E S Q,k Q T J]), ([P I J O,P F I J,N F K O,N O Q R,P K M Q,P E G J,N F L Q,N K M O],[k A A K,k Q F E,k L R D,k L L E,k E A B,k F L O,k G T A,k L E A]),
  ([N D F I,P E G J,N K L T,N O Q R,P K M Q,N F L Q,N K M O,N F L S,P I J Q],[k A A A,k A A D,k A A K,k A A O,k A A S,k A A J,k E B R,k E D B,k J F Q,k M A S,k M A E,k M A K,k D D M,k R D S,k F I T,k B L O,k F J B,k L R B,k F K L,k M R R,k M S F,k O A D]), ([P M Q S,P D F I,N E F I,P F I Q,P A B D,P L Q S,P L S T,P F K L,N J O R,N O Q R,P F G J,P K M Q,N K L T,N F L S],[k A A A,k A A B,k A A D,k A A K,k A A R,k D G F,k O A D,k M A R,k I F F,k B D S,k A A J,k E G A,k M T A,k E S A,k L L B,k L L D,k J R S,k F K K,k F L R,k G A L,k G A O,k K Q J,k K T J,k E R D,k M Q I]),
  ([N F K M,P D F I,P F I M,P I J R,N M Q S,P A B D,P L Q S,P B E F,P F K L,N G O R,N K M O,P F G J],[k O B G,k E S A,k L L D,k J R S,k B Q J,k G A L,k F L T,k K Q I,k M M B]), ([P E G J,N E F I,P K M Q,P F K L,P F G J,P G J K,P L S T,N I L S,N M Q R],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k B E S,k L A S,k B O K,k G T T,k I E F,k I R E,k I R F,k I R G,k L B D,k B D S,k E A D,k A A J,k D K E,k B E Q,k I R K,k D L Q,k E B Q,k A K L,k G T G,k D K J,k J A T,k M O E,k M S R,k M T A,k G S L,k M S A,k A K K,k M A D,k M A S,k D K I,k E R A,k B L A,k E R O,k R D R,k E D K,k M A J,k M A O,k F J F,k D B M,k D F D,k L T R,k E R E,k F J D,k R D T,k I F F,k D S A,k E G A,k E Q M,k E Q O,k M M F,k R E A,k R E B,k G G O,k K Q O,k L E A,k G A L,k E K G,k J S L])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P D F I,P E I K,N E I J,P L Q S,P B E G,N D F G,P K M Q,P F K M,P F I K],[k A A A,k A A B,k A A S,k A M S,k B S D,k D L T,k G E I,k K Q O,k B S B,k J I T,k G A L,k D O E,k J S D]), ([N B D L,P F I O,P L S T,P D F L,P G I K,P F K M,N E F K,P I J O,N A L M,P E I K],[k A A A,k A A B,k A A K,k Q M O,k B S D,k A A J,k B S B,k M A K,k J S D,k Q M M]),
  ([N E F I,P F G J,P D F L,P L S T,P K M Q,N I L S,P F K L,P G J K,N M Q R],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k B E S,k R E D,k B S D,k G I J,k G O S,k I E F,k I T L,k I T M,k A A J,k B A F,k E A L,k B S B,k A F M,k D L T,k J A B,k M O A,k M S R,k M T A,k E E F,k E Q R,k R D R,k F A A,k F J F,k G T J,k Q M L,k D S K,k E G K,k E S M,k Q R D,k A E I,k M M Q,k E T J,k L L D,k L L G,k G G O,k R E E,k G J O,k E D B,k R E F,k G A L,k K Q O,k K R D,k J Q I,k E T L]), ([P F K M,P F I L,P E F I,P A B D,P L Q S,N F K O,P K M Q],[k A A K,k A A S,k Q F E,k E D K,k E A B,k K Q O,k G T A,k G A L,k E G F,k J R Q]),
  ([N B D L,N F L S,N E F J,N G J O,P E F K,P F K L,P G J K],[k A A B,k A A K,k J R S,k J S L,k A A J,k E G D,k E K G,k M A Q]), ([P J O R,N D L Q,P F J M,N M Q S,N F L S],[k A A K,k A A S,k A A J,k M A Q,k M R R,k E D G,k K Q L]),
  ([P F G J,N E F J,P K M Q,P F K L,P G J K,N I L S,P L S T,P D F L,N M Q R],[k A A A,k A A B,k A A K,k A A O,k A A R,k A A S,k O B G,k R E G,k B O K,k B S D,k I E F,k I T L,k I T M,k L J S,k E A E,k A A J,k I T T,k B S B,k D L T,k E B Q,k A T O,k G S E,k M O A,k M S R,k M T A,k M S A,k G R S,k G T G,k E R O,k F E O,k L K O,k M A D,k M A S,k B T L,k M M S,k B Q J,k R E I,k F L T,k E S A,k R E J,k G A L,k K O M,k K R F,k R E K,k E R R,k F L R,k K I D,k O A S,k E D I,k M Q R,k L S S]), ([N D L Q,P D F G,N I K O,N M Q S,P K M Q,P I K M,P F G M],[k A A K,k Q F E,k K R F,k K Q E,k A A J,k K I A,k M F L,k E Q J]),
  ([N J K M,P Q R T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k A A S,k Q F E,k Q M R,k R D F,k R D Q,k B S D,k A A J,k E A B,k E O M,k F Q F,k J F E,k B S B,k M O A,k M T A,k E K T,k F A M,k F F R,k F K Q,k J R L,k L B A,k B I T,k G S L,k B O K,k B I S,k B O J,k R E L,k B D O,k E B L,k E F R,k E O S,k E B R,k I D M,k I E T,k Q T T,k F J F,k M G O,k M I A,k I E G,k K D B,k I F L,k M M S,k E R R,k E Q G,k M S R,k E Q R,k R E M,k D B I,k R B F,k J R Q,k J R S,k L M L,k E S A]), ([P D F G,N J O R,N M Q S,N I L M,P J K M],[k A A A,k A A D,k A A K,k A A O,k A A R,k Q F E,k A A J,k D E G,k E O M,k J F Q,k M S S,k M K O,k I D Q,k F J O,k M B I,k O A I,k B Q A,k M E F,k F L R,k E Q G,k O A S,k K E B,k I M I]),
  ([P L Q S,P Q S T,P A B D,P D L Q,N I L M,P J K M,P I L Q],[k A A A,k A A B,k A A K,k A A O,k A S K,k I M I,k B S D,k A A J,k A S J,k K E I,k J G I,k J F Q,k G A Q,k A S A,k E F F,k A I A]), ([N J O R,N M Q S,N K M O,N I L M,P D L Q,P J K M,N M Q R],[k A A A,k A A K,k A A O,k A A R,k A A S,k Q F E,k R E Q,k B S I,k A A J,k D E G,k E A B,k D L T,k E B L,k E B M,k B S F,k M S S,k D E D,k J A B,k I S B,k I T O,k J A L,k M K O,k D G R,k E A R,k B O S,k E B R,k F L R,k I F L,k O A A,k O A S,k R B T,k R E R,k O A I,k F A F,k F F A,k I B J,k G S B,k M O A,k E Q R]),
  ([N L M O,P J O R,N D I J,P L S T,N B D L,N I L M],[k A A D,k A A K,k Q F E,k E K R,k F J O,k A A J,k E O M,k A G M,k I T K,k E E L,k M M Q]), ([N M Q S,N B D L,P J K M,N I L M,N M Q R,P D L Q,P L S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k B S I,k J F E,k M K D,k A A J,k E A B,k E O M,k B S F,k R E S,k J F Q,k J G J,k M S S,k I L B,k J A L,k M K O,k R E T,k E B R,k I M S,k O A I,k I F L,k D M Q,k J T E,k D G D,k I G A,k I T I,k R E R,k E L A,k L K F,k M B I,k F M Q,k B J G,k B Q A,k E K D,k E T E,k B J F,k B Q G,k R B L,k E D K,k E Q G,k O I O,k L O J]),
  ([N D I L,P F K M,N I L M,P L S T,P D L S,P M Q S,P D M Q],[k A A K,k A A O,k A A S,k Q F E,k E E R,k K E E,k L A L,k K R Q,k A A J,k E A B,k A F Q,k E D K,k D B J,k G Q E,k L T O,k E Q S,k G S K]), ([N F I L,N B D I,P J K M,N I L M,P G K M],[k A A A,k A A K,k A A O,k A A R,k Q F E,k F F A,k L K F,k L K E,k A A J,k E F S,k I M S,k J F Q,k K G F,k E R I,k J O T])
]
private def rs35 : List (List Lit × List Cid) := [
  ([N D L M,N B D L,P F I L,N F K O,N I K O,P F K M,P I K M,P D F I],[k A A K,k Q F E,k K F T,k E A B,k E Q R,k K F J,k J R Q,k E G F]), ([P E F I,N Q S T,N I L S,N E I J,N K Q R,P L S T,P B E L,N A D L,P E J L,P E I L,P J K M,N F L M,N L M O,N A D I,N B E G,N B D L,P F I L],[k A A A,k A A K,k A A O,k Q F E,k Q F T,k J R Q,k A A J,k L K K,k L L G,k D M R,k F L B,k J L K,k M M J,k E G Q,k O A B,k M M Q,k F L R]),
  ([N B D L,P D L Q,P J K M,N I L M,N M Q R,P L S T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A R,k Q F E,k F O I,k R F A,k B S I,k J S M,k A A J,k E A B,k E O M,k A S F,k D J I,k D K M,k J F J,k B S F,k J F Q,k D J G,k J F L,k F I E,k F M G,k A S K,k D G T,k B K A,k R F B,k A G Q,k A G K,k R F D,k E F F,k B E E,k J A D,k K D M,k A G J,k E D S,k R A F,k A K B,k A M T,k I F F,k I G B,k O J B,k I A Q,k I I I,k M M L,k M O A,k I D E,k L K J,k F A R,k E E O,k E S Q,k F J K,k B D D,k A M Q,k I I E,k R F E,k G F S,k I M S,k I O B,k A E G,k E I G,k E S F,k F A F,k F J O,k J R T,k R F F,k D S A,k E G A,k E Q M,k E Q R,k J L R,k J L I,k M M Q,k I F O,k D O A,k O A B,k L E A,k F L R]), ([P L Q T,P F G K,P B D L,N M Q R,P J K M,P G I L,P D L Q],[k A A A,k A A D,k A A S,k Q F E,k G A M,k E O M,k D L T,k I T J,k Q S B,k M K O]),
  ([P G I L,N E F I,P B D L,N M Q R,P J K M,P D L Q,P L S T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k A A S,k Q F E,k M J Q,k A A J,k E O M,k I T K,k M O A,k E Q R,k B D T,k R F I,k D J S,k M S R,k I F I,k J A I,k E B R]), ([N G I L,P F I L,P J K M,N L Q R,N I L M],[k A A A,k A A K,k A A R,k A A S,k F K A,k F J O,k A A J,k J D A,k O A I,k L K L,k I G A,k E B R]),
  ([P F I L,P D L Q,P J K M,N M Q R,P L S T,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k Q F E,k R F G,k M J Q,k A A J,k E A B,k E O M,k G L Q,k R F K,k I T K,k R F J,k M O A,k G R S,k G S B,k L K M,k M K M,k B M B,k M S R,k E Q B,k D J S,k R F I]), ([P D L Q,N I L M,P L S T,P J K M,N M Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k F O I,k R F G,k R F L,k J F E,k M J Q,k M K D,k A A J,k E A B,k G L Q,k Q R S,k F F A,k L K F,k B G O,k J F Q,k F F G,k O A I,k E R I,k R B R,k D G D,k G A L,k J O T,k F I B,k D M D,k G K T,k O I O]),
  ([N F I L,P F G L,N M Q R,P L S T,N I L M,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k B E F,k F F A,k L K F,k R F M,k B S I,k B S D,k J F E,k M K D,k A A J,k E A B,k M B I,k J F Q,k J G J,k O A I,k B J G,k B Q A,k D G D,k B J F,k B J O,k B O T,k B Q G,k E D K,k E D O,k E Q B,k E Q G,k L K E,k F M G,k K Q O,k K R G,k M K O,k E S A,k E F F,k A R O,k A R Q,k K B Q,k K D S,k K E B,k F I B,k E S J,k D L T,k G J K,k J G G,k J M E,k K L D]), ([P B D L,P J K M,P L S T,N M Q R,N I L M],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k F O I,k R F M,k B S I,k A F L,k A A J,k A G A,k E A B,k E O M,k A S G,k B S F,k K Q A,k D K J,k J F Q,k K Q Q,k L D R,k D K I,k L K L,k E A R,k J F L,k E B R,k K F M,k D G T,k A L T,k K F T,k F A D,k B T R,k K Q J,k K Q T,k B M J,k E Q F,k R F O,k I G B,k K Q G,k M O A,k M O E,k M K O,k B G T,k B M B,k E Q R,k B I R,k F I E,k F M G,k M S S,k E D K,k E Q B,k G S E,k K F G,k E D O,k K F J,k M M L,k K F S,k F F K,k E S E,k F G K,k D L T,k E B L,k M Q S,k K F I,k G A O,k L K O,k E R I,k K T M,k K T O,k K G B,k O A B,k E D G,k F L R,k L S G]),
  ([P Q R T],[k A A A,k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k Q M R,k R D F,k R D M,k R E O,k A A J,k D K E,k F R K,k B S I,k R F M,k R F Q,k B S F,k A S G,k E F M,k J T T,k E F K,k J T D,k J D A,k J E R,k A J O,k L K L,k E Q E,k E K S,k E B R,k R F O,k K Q J,k I F T,k I G B,k M K O,k M O A,k F I E,k B G T,k R F E]), ([P E F I,N I K Q,P G O Q,N B D L,P F I L],[k A A A,k A A B,k A A K,k Q F E,k J R Q,k B S D,k E A B,k E F T,k B S B,k L M D,k G R S]),
  ([N E F I,P J O Q,P M Q R,N I L M,P I K M,P D F I,N I K O],[k A A A,k A A B,k A A G,k E Q R,k I F F,k K F T,k E Q M,k I M T,k M K I]), ([N D L M,P F G K,N K M S,N I M Q,P G O Q,P E F I],[k A A K,k A A S,k Q F E,k A A J,k E A B,k K F G,k L M S,k E B Q,k E Q J,k K F S,k M F I]),
  ([P E F I,N D L Q,P F I L,N I L M,P J K M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k R F R,k Q L L,k B S I,k A A J,k A S R,k E A B,k B S F,k D K J,k M S L,k G S B,k G S D,k L K J,k D K I,k M K O,k M M G,k M M I,k M O A,k M O E,k F R T,k M T D,k B M D,k M O F,k F B I,k F M R,k F R F,k B M B,k B M S,k E Q B,k E Q G,k R G A,k B F R,k A S G,k L O T,k M D Q,k D R T,k E B Q,k E F T,k E O S,k J L Q,k J R Q,k K Q D,k G F T,k G A J,k F L S,k D L S,k J J B,k M L D,k G K K,k K J S]), ([N L M Q,P D F I,N E F I,P I J O,N I L M],[k A A E,k A A G,k A A M,k R F R,k M K I,k F M T,k M K J,k F R F,k E Q R,k M T D,k I F J])
]
private def rs36 : List (List Lit × List Cid) := [
  ([P D F G,P I L S,P J K M,N I L M,N D F J],[k A A D,k Q F E,k A M F,k E O M,k E O O,k I D R,k M B I]), ([N F L M,N D L Q,N I L M,P F I L,P J K M],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A S,k R F R,k R G B,k B S I,k L K L,k A A J,k B S F,k A T J,k D S A,k E B R,k E Q M,k J F Q,k R G D,k E R I,k A S G,k K F T,k K G B,k E Q R,k J G S,k M O A,k F M R,k F R F,k G E D,k R G E,k A D F,k D Q J,k L K K,k E T E,k F L A,k J O R,k M Q D,k I G G,k L F D,k L F F,k D O D,k D Q I,k J J T,k K F O,k E I B]),
  ([N D L M,P F L M,N L M Q],[k A A S,k Q R D,k E F L,k A G A]), ([N D F I,N B D L,P F L M,N I K Q,N L M Q,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k Q F E,k R F R,k F M T,k A A J,k A F R,k E B R,k E A B,k M S L,k J A J,k G T E,k M T D,k L B E,k F M R,k F R F,k M K I,k E E L,k E G Q,k E S M,k K B E,k J S D,k J O M,k G E K,k L F T,k J J I,k D O D]),
  ([P D F I,N E F I,N L M Q,N I L M],[k A A A,k A A B,k R G D,k I F F,k E Q M]), ([N D L Q,N I L M,P F I L,P J K M],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k R F R,k R G B,k R G F,k A A J,k E O L,k M S L,k J B F,k M K O,k F R T,k J D B,k F O J,k M K J,k R G G,k R G J,k Q J K,k E Q R,k D M A,k J B A,k G A J,k R G I]),
  ([N D F I,N I L M,P F I L,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A S,k R F R,k R G K,k A A J,k A F R,k D M A,k E B R,k E B S,k J A I,k J A L,k L K L,k J A T,k F R Q,k F R T,k E E O,k G A K,k J D B,k F O J,k R G I,k Q J K,k I L T]), ([N L M Q,P D L Q,P F I L,P D F I,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k Q F E,k R F R,k D A L,k F O I,k F O J,k R G J,k E A B,k F O O,k Q J K,k G S D,k G L Q,k M M G,k M O B,k M T D,k R F S,k F M R]),
  ([P K Q R,N B D L,N I L M,P F I L,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A S,k Q F E,k R F R,k R G K,k R G L,k J F R,k E A B,k A O B,k O J B,k R G M,k D D D,k D D R,k D E A,k D E F,k A O A,k F Q T,k F R D,k D G J,k A G Q,k A R M,k G G B,k I I G,k I M T,k A D O,k A E A,k A E G,k J M A,k D R Q,k J M I,k K G F,k Q I L,k J I M,k A F A,k A R E,k F M R,k F R F,k A E S,k E A A,k D T R,k M M R,k I G G,k G S D,k R G E,k L F D,k L F F,k D Q J,k D Q I,k L K K,k K F O,k E T E,k E I B,k J O R,k J J T,k D O D]), ([N F L M,N G K O,N E F I,P D F I,P G K Q,N B D I,N K R T,P J K M,P F G J],[k A A A,k A A D,k A A G,k A A K,k A A O,k R F R,k L K K,k I F G,k A A J,k B L G,k F L D,k E Q M,k D I K,k J F Q,k F J L,k D E G,k D I J,k E T E,k F L A,k I L G,k I F Q,k J Q A,k E Q R,k E G M,k M Q D,k L F B,k I G G]),
  ([P F L M,P I J O,P D L Q,P J K M,N I L M,P L M Q,P D F L,N F I J,P J O Q],[k A A K,k A A R,k R F R,k I I J,k A A J,k D K R,k D K J,k F O K,k D K I,k I I K]), ([P K M Q,N E F I,N I L M,P D F I,P J K M,P I K O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k Q F E,k R F R,k E Q S,k M K O,k A A J,k E O M,k B I M,k G E B,k I F T,k J F Q,k I G G,k F R Q,k R F K,k M Q D,k I D Q,k F L A,k D Q J,k I T L]),
  ([N E F I,P G K Q,P D F I,N B D I,N K R T,P J K M,N I L M,P L M Q,P D L Q,P D F L,P J O Q],[k A A A,k A A D,k A A G,k A A K,k A A O,k Q F E,k R F R,k E Q S,k B S I,k I F G,k A A J,k E O M,k B S F,k A T J,k E Q M,k D I K,k J F Q,k R G R,k D I J,k E R I,k L K J,k F J L,k I F Q,k E Q R,k M O A,k R G S,k G E D,k F R T,k I M T,k K G B,k R G E,k D Q J,k D Q K,k R G Q,k J A B]), ([N B D L,N I L M,P J K M,P F I L],[k A A A,k A A K,k A A O,k Q F E,k R F R,k R G K,k R G L,k R G O,k A A J,k E A B,k A O B,k R G M,k D I I,k D I M,k F M J,k D I K,k A O A,k F R F,k D I L,k D I J,k A G Q,k R G T,k G S D,k J R Q,k Q L L,k M M K,k E F R,k F L D,k L K K]),
  ([N I L M,P F I L,P J K M],[k A A A,k A A E,k A A G,k A A K,k Q F E,k R F R,k R G K,k R G L,k R I A,k M J Q,k E A B,k G L Q,k F O O,k F R Q,k G S B,k D F K,k I F I,k R G S,k E Q R]), ([P F I L,P J K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k R F R,k R I B,k B S D,k A A J,k E A B,k E O M,k B I F,k D A G,k D K J,k M S L,k B I D,k F M A,k D K I,k G Q B,k I F S,k I T G,k G T E,k J B D,k A F Q,k A M B,k E B R,k E S S,k L B E,k M S J,k E E S,k E B M,k J A I,k J A O,k J O M,k E A R,k F M R,k G F K,k J A B,k F R Q,k F L E,k I B F,k A D M,k E G M,k I M G,k E G T,k L G D,k Q G M,k D O D,k D Q F,k J J I,k K A T,k G E K])
]
private def rs37 : List (List Lit × List Cid) := [
  ([N J O Q,P F G K,P I L M,N F I L,N K M R],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k Q F E,k R F R,k B T A,k D A G,k E Q T,k E A B,k F R F,k F M A,k G R T,k J G S,k M S J,k M T D,k I E I,k L T E,k E B L,k G S K,k L K O,k M R G,k F L Q,k M T Q]), ([P O Q R,N F K O,P I L M,P J O Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k Q F E,k B S D,k J B Q,k M R T,k M S B,k D A E,k D A G,k A A J,k J F O,k M S J,k M T D,k E A B,k E D G,k M M A,k I G K,k D K I,k E R I,k J G D,k G S O,k F G D]),
  ([P L M R,P G O Q,P J K M,P I L M,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k Q F E,k R F R,k R I D,k B S D,k D A G,k A A J,k E A B,k B I J,k E Q T,k F M A,k F R J,k J F Q,k B I I,k D K I,k E D M,k I M E,k J G D,k M O Q,k I I K,k K D B,k F G D,k G S J,k E B Q,k K B O,k L O T,k E R I,k J I A,k L Q K,k F R T]), ([N D I L,P G J L,N F L Q,P G O Q,N L M Q,N F I L,P F G K,P G K L],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A S,k Q F E,k K D B,k A A J,k E A B,k E B L,k E B Q,k J F Q,k M S L,k L J S,k L O T,k E T E,k G T E,k K B R,k L F J,k E A Q]),
  ([P G J L,P G O Q,N F I L,P J O Q,P I L M,P L Q R,N L M Q,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k Q F E,k B O J,k B I J,k D T A,k E L I,k E Q T,k A A J,k E A B,k B F J,k B I I,k J F Q,k M S L,k A K B,k B E F,k E D M,k I B F,k I I O,k R I I,k A R L,k G F K,k G K S,k I M G,k A R K,k A D R,k L G D,k L M G,k M D D,k D Q L,k D R T,k E F T,k E O S,k J J B,k J J K,k I E F,k G A J,k D O D,k E T E,k J S A]), ([P D I L,P G O Q,N F I L,N D I J,P E G J,P L Q R,P I L M],[k A A E,k A A G,k A A I,k A A K,k A A O,k Q F E,k I M G,k E Q T,k A A J,k L M G,k M S L,k A T G,k E F T,k G F K,k G K S,k A T F,k J J K,k J Q A,k D O D]),
  ([N I K O,P I L M,P J K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k Q F E,k R F R,k R I D,k B S D,k D A G,k A A J,k E A B,k E O M,k B I J,k E Q T,k F F E,k F G T,k F M A,k F R J,k M S L,k L K Q,k B G T,k B I I,k J G F,k D K I,k B M B,k E D M,k J F L,k E Q B,k R I E,k R I F,k F M R,k R I G,k F R M,k D K R,k D K T,k J F K,k D J E,k D F K,k F R Q,k I I O,k J G G,k R I J,k E T G,k F L E,k I L F,k R I K,k K B Q,k K D B,k D S F,k E G F,k E B Q,k L O E,k L O T,k I G S,k L T K,k G G Q,k J O R,k G A S,k L F J,k D O D]), ([P F G O,N D I Q,P J K M,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k Q F E,k R F R,k R I D,k R I L,k B S D,k D A G,k A A J,k E A B,k E O G,k B I J,k D T A,k J G S,k F M A,k J F Q,k M S L,k B I I,k G I L,k F M R,k F R F,k E D M,k K O A,k L M G,k E B L,k E B M,k A R Q,k L J S,k J A B,k L Q G,k R I G,k E T E,k F R Q,k D J B,k I I O,k J G G,k L O T,k R I J,k L O E,k G E K,k G T E,k F L E,k A D I,k L F J,k I G S,k D Q F,k J K B,k K B S,k D S L]),
  ([N D I L,P I L M,P J K M],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A S,k Q F E,k R F R,k R I D,k R I L,k D A E,k D A G,k D R M,k A A J,k E A B,k E O M,k E Q T,k F M A,k M O O,k L K Q,k G S J,k B M J,k B M S,k F F O,k E Q F,k E Q G,k G F R,k R I M,k E B Q,k K D B,k K M T,k Q F R,k F M O,k J I A]), ([P I L M,P J K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k Q F E,k R F R,k R I D,k R I L,k R I O,k B S D,k D A G,k A A J,k E O M,k F F E,k J G S,k F R J,k I L S,k L K Q,k J G F,k F M R,k F R F,k D K I,k A R B,k B M J,k I M E,k E Q F,k F R M,k D K R,k I M D,k D F M,k Q F R,k F R Q,k R I J,k R I K,k E T G]),
  ([P J K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k R F R,k R I D,k R I Q,k B S I,k M K D,k A A J,k E A B,k D L K,k B I J,k B I G,k F F A,k F F D,k L K F,k B S F,k J F Q,k J G J,k B I I,k I M S,k I S T,k O A I,k E R I,k E D M,k K G F,k J F B,k A S T,k A T D,k K F I,k F R Q,k L D Q,k L K R,k F G G,k I I O,k B O T,k B Q G,k J I M,k E Q B,k E Q G,k F B I,k F M R,k L K E,k Q S L,k B R E,k F M G,k F M J,k J G K,k Q I A,k J F R,k L O I,k D J M,k F F I,k D R T,k E B Q,k E F T,k F M I,k K E B,k J O T,k F T O,k D L S,k J J R,k K L B,k G L F]), ([N G J K,P D F G,P A E F,P F G K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A R,k Q F E,k R I R,k B E T,k B L I,k M K B,k A A J,k F K Q,k A M F,k F J E,k M S Q,k J G M,k M T A,k D J Q,k I E I,k I G K,k I L A,k J F D,k E R G,k M E I,k J K I,k E Q G,k G F F,k K D R]),
  ([N F I L,P G O Q,P F G K,P D I L,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A R,k A A S,k Q F E,k R F R,k F F A,k L K E,k A A J,k B Q O,k O A I,k E Q E,k J F B,k B E F,k F R Q,k I M G,k L M G,k D R T,k E B Q,k R I S,k B O K,k I E F,k B O J,k E O S,k I E I,k M D D,k M T D,k F R F]), ([P D F G,P G J K,P F G K,P F I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k Q F E,k R F R,k R I R,k B O K,k B S D,k I E F,k A A J,k I E M,k E O M,k B O J,k B S B,k E O R,k E O S,k D K J,k A M B,k I E G,k I E I,k I D M,k J E F,k D K I,k F R Q,k M T A,k M T D,k B M A,k I F T,k F J F,k D L J,k F R F,k B L M,k D L I,k M B Q,k M D D,k I D R,k M M Q,k M M T,k M O B,k D F G,k F Q J,k F Q L,k D F B,k D K R,k D D S,k D F F]),
  ([N M Q R,N K M O,P F G J,P F I L,N F L Q],[k A A D,k A A K,k A A S,k Q F E,k R F R,k R I R,k B D S,k A A J,k E A B,k D K T,k F O S,k F R D,k D D Q,k F Q D,k D K R,k L Q O,k L Q S,k D D M,k D K I,k F K I,k F L M,k E T I,k F I T,k J A Q,k M M M,k E B R,k G S D,k Q O K,k I G E,k B T K,k E R A,k B T I]), ([N I K M,N E F K,P G O Q,P K Q R,N K M Q,P J O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A S,k F J G,k M K E,k B S D,k E J K,k E S M,k B S B,k J Q J,k G T J,k I I F,k E A Q,k L F G])
]
private def rs38 : List (List Lit × List Cid) := [
  ([P E G J,P F L S,P G J K,P K M S,P I K M,P K Q R,P G O Q,N E F K,N G J O,N E F I],[k A A B,k A A D,k A A G,k A A K,k A A S,k L A S,k G T T,k L B D,k B A G,k E A D,k J B A,k E A Q,k I Q S,k G D I,k L F G,k L F T,k E J O,k I I F,k I B B,k J Q K,k J J G,k D O R]), ([N D F I,P B E G,P J O Q,N F L Q],[k A A D,k A A S,k E B R,k J O M,k L R D,k E S M]),
  ([P I L S,N D F G,N I L M,P F I L,P G J K,P G O Q,P D I L],[k A A B,k A A G,k A A K,k A A O,k A A R,k A A S,k Q F E,k R F R,k R I R,k B I Q,k A A J,k A F O,k D L T,k E B L,k E B Q,k E A B,k B I O,k F T O,k I T L,k I T M,k J A G,k G S D,k F R Q,k M T A,k D L J,k F R F,k E K T,k F A M,k D L I,k J R L,k I I O,k L Q R,k L Q T,k R J B,k F Q L,k E E B,k F L R,k M T B,k M R M,k L O O,k G T B,k R J D,k R J E,k A K R,k E G L,k I B T,k R J F,k G E D,k R F T,k J I T,k I L S,k D O F,k J Q O]), ([P G J K,P G O Q,N I L M,P D I L,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A R,k A A S,k Q F E,k R F R,k R I R,k R I T,k B S D,k A A J,k E A B,k R J A,k B S B,k E B L,k E B Q,k R J G,k I T L,k I T M,k J A G,k F R Q,k M T A,k D L J,k F R F,k E K T,k D L I,k J R L,k I I O,k L Q R,k L Q T,k R J B,k F Q L,k F L R,k M T B,k M O B,k M M Q,k M R M,k L O O,k L M D,k E S M,k G T B,k G R S,k R J D,k I F M,k M A F,k J O M,k R J E,k E G L]),
  ([P G O Q,P D I L,N I L M,P F G K],[k A A A,k A A B,k A A K,k A A R,k A A S,k Q F E,k R I R,k R I T,k R J I,k B S D,k A A J,k E A B,k F K Q,k B S B,k J G M,k M T A,k J A J,k M M G,k E B R,k G S D,k I F J,k E Q Q]), ([N I J M,N F I L,N M O Q,P D I L,N D I J],[k A A I,k A A K,k A A R,k Q F E,k D R J,k F F F,k A A J,k E A B,k D J Q,k K D O,k G F O,k E S I,k L R I]),
  ([P D I L,P F G K,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k R F R,k R J J,k B S D,k M K B,k A A J,k E A B,k E Q I,k F M R,k B S B,k D K J,k J A B,k D K E,k J G S,k M S J,k M T D,k D K I,k B Q S,k I L A,k J A J,k M M G,k B F S,k E B R,k J A E,k I F J,k E Q R,k G S D,k F F A,k J I M,k D G J,k R J K,k J G O,k J G J,k F L J,k B Q B,k L K B,k B O J,k E B L,k I E I]), ([N G O Q,N D I L,N E F M,P L M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k Q F E,k R F R,k R I R,k B S D,k D A G,k E E S,k E M S,k E A I,k A A J,k E Q I,k F M R,k B S B,k A F R,k D J Q,k J D A,k K I F,k J B S,k J G S,k J I M,k M T D,k K D D,k J F D,k E D L,k E B L,k E B O,k E D K,k E S I,k D D I,k E Q R,k A O A,k J A F,k K E E,k L R Q,k L T Q,k D D G,k L K D,k F M M,k G E F,k G S S,k G S K,k F L J,k M T I,k D S E,k J B O,k M R D,k D Q R,k L R O,k I G K,k G G M,k E R G]),
  ([N D F G,N F K M,N D I L,P G O Q,N K L Q,N I K M,N F I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A R,k A A S,k Q F E,k R F R,k R I R,k B S D,k B T A,k E Q T,k A A J,k E B L,k E B Q,k E D J,k E A B,k F R Q,k L J S,k L K D,k L M G,k L O K,k J G G,k E T D,k F K Q,k G J K,k K B Q,k L O E,k M T A,k J M F,k E G E,k K B O,k E R G,k I G K,k L T I,k D Q R,k J O R,k G A S,k J B O,k D O D,k F L K,k L F G,k M T T,k I I F]), ([N I K M,P F G K,N I L M],[k A A A,k A A B,k A A K,k A A R,k A A S,k Q F E,k R J L,k B S D,k A A J,k E A B,k E E R,k E M O,k B S B,k K D S,k A F R,k J D A,k O A I,k O A J,k A R F,k R J M,k K E D,k E D L,k J F B,k J F D,k E M K,k B G R,k A O A,k M T A,k R J O,k I E I,k K D R,k M E I,k E Q G]),
  ([P F G K,N I L M],[k A A B,k A A K,k A A O,k A A R,k A A S,k Q F E,k R I R,k R J L,k R J Q,k A A J,k E M O,k J A B,k J G M,k J D A,k B R B,k F K Q,k E D L,k E Q G,k A O A,k K E B,k L J S,k E B L]), ([N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k R F R,k R I R,k R J R,k A A J,k E O M,k D R S,k E B M,k E Q A,k E Q B,k J F Q,k J E I,k J E M,k M G E,k B O T,k F A M,k F Q E,k F Q A,k F R F,k G D T,k I E A,k A D F,k B M B,k M O A,k I D R,k F J O,k M D D,k O A K,k I M G,k K B T,k K E B,k D Q I,k E Q G,k L F A,k M I L,k I F E]),
  ([N D I L],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k A A S,k Q F E,k R I R,k R J S,k E E S,k A A J,k E O M,k B T A,k D A E,k D A G,k A F G,k A F Q,k A F R,k D K J,k M S L,k J G M,k F M A,k A L T,k D K I,k G O I,k G Q B,k I T G,k F A M,k F K Q,k K I I,k E S S,k L B A,k L B K,k L J S,k B M S,k E A L,k E B L,k E Q G,k I E R,k K D B,k I F B,k E Q B,k E Q D,k M E J,k M G E,k B R F,k G T S,k F Q J,k M R G]), ([],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k Q F E,k R F R,k R I R,k R J S,k R J T,k A A J,k E A B,k E O M,k D D A,k B T A,k D A G,k D K J,k M S L,k J G M,k F L E,k D K I,k I M F,k I T G,k F A M,k F K Q,k I M E,k F Q K,k E S S,k L B A,k D E Q,k F Q S,k M S J,k D E O,k D K R,k F M R,k F R F,k D K T,k I M D,k D F E,k D E M,k Q F R,k D D S,k F Q T,k F Q L,k I M G,k R I J,k M D D,k B I F,k G S A,k I F S,k M A I,k B G Q,k J O M,k G T B,k E G L,k R J E])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13)))) (.node (.node (.leaf rs14) (.leaf rs15)) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))))) (.node (.node (.node (.node (.leaf rs19) (.leaf rs20)) (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23)))) (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.node (.leaf rs27) (.leaf rs28))))) (.node (.node (.node (.leaf rs29) (.leaf rs30)) (.node (.leaf rs31) (.node (.leaf rs32) (.leaf rs33)))) (.node (.node (.leaf rs34) (.leaf rs35)) (.node (.leaf rs36) (.node (.leaf rs37) (.leaf rs38))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [N B D E,N O R S] := by by_contra hne; exact p7 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne)⟩
  have he8 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N K O Q,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 8 11 12 <;> first | rfl | exact absurd ⟨N K O Q, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N K O Q] := ⟨N K O Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 12 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N M O R,N E F G] := by by_contra hne; exact p12 ⟨(by cases hv : fn 10 11 13 <;> first | rfl | exact absurd ⟨N M O R, by simp, hv⟩ hne), (by cases hv : fn 3 4 5 <;> first | rfl | exact absurd ⟨N E F G, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N M O R] := ⟨N M O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 10 11 13 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [P B D F] := ⟨P B D F, List.Mem.head _, p14⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
    · exact he13
    · exact he14
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3.main
