import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (905 original clauses, 104
learned clauses, 4092 unit-propagation hints, max 102 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1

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
private abbrev a1 : Cid := a A O
private abbrev a2 : Cid := a A F
private abbrev a3 : Cid := a A Q
private abbrev a4 : Cid := a A M
private abbrev a5 : Cid := a A L
private abbrev a6 : Cid := a A G
private abbrev a7 : Cid := a A B
private abbrev a8 : Cid := a A K
private abbrev a9 : Cid := a A E
private abbrev b0 : Cid := a A J
private abbrev b1 : Cid := d Q A
private abbrev b2 : Cid := a A D
private abbrev b3 : Cid := d J K
private abbrev b4 : Cid := d Q Q
private abbrev b5 : Cid := c A G
private abbrev b6 : Cid := d M Q
private abbrev b7 : Cid := d Q K
private abbrev b8 : Cid := i R L
private abbrev b9 : Cid := i A E
private abbrev c0 : Cid := b O S
private abbrev c1 : Cid := i B D
private abbrev c2 : Cid := d J G
private abbrev c3 : Cid := d M G
private abbrev c4 : Cid := d Q G
private abbrev c5 : Cid := i A D
private abbrev c6 : Cid := i Q A
private abbrev c7 : Cid := d J S
private abbrev c8 : Cid := b M O
private abbrev c9 : Cid := i A S
private abbrev d0 : Cid := i E E
private abbrev d1 : Cid := i A K
private abbrev d2 : Cid := d M I
private abbrev d3 : Cid := c G T
private abbrev d4 : Cid := b S G
private abbrev d5 : Cid := j Q Q
private abbrev d6 : Cid := d O B
private abbrev d7 : Cid := h T S
private abbrev d8 : Cid := d M R
private abbrev d9 : Cid := h T T
private abbrev e0 : Cid := i D B
private abbrev e1 : Cid := d M K
private abbrev e2 : Cid := d J I
private abbrev e3 : Cid := a T B
private abbrev e4 : Cid := i A J
private abbrev e5 : Cid := j B D
private abbrev e6 : Cid := j G D
private abbrev e7 : Cid := d B A
private abbrev e8 : Cid := b T F
private abbrev e9 : Cid := a J L
private abbrev f0 : Cid := c M O
private abbrev f1 : Cid := i D F
private abbrev f2 : Cid := j I B
private abbrev f3 : Cid := d L O
private abbrev f4 : Cid := i A I
private abbrev f5 : Cid := b T J
private abbrev f6 : Cid := d K S
private abbrev f7 : Cid := e J K
private abbrev f8 : Cid := d Q B
private abbrev f9 : Cid := i A O
private abbrev g0 : Cid := d M O
private abbrev g1 : Cid := c Q I
private abbrev g2 : Cid := d F B
private abbrev g3 : Cid := b K A
private abbrev g4 : Cid := d L K
private abbrev g5 : Cid := b A O
private abbrev g6 : Cid := h A R
private abbrev g7 : Cid := b M R
private abbrev g8 : Cid := b A M
private abbrev g9 : Cid := b B A
private abbrev h0 : Cid := a S B
private abbrev h1 : Cid := d B R
private abbrev h2 : Cid := c A A
private abbrev h3 : Cid := b S E
private abbrev h4 : Cid := c S T
private abbrev h5 : Cid := c L E
private abbrev h6 : Cid := d O O
private abbrev h7 : Cid := b B B
private abbrev h8 : Cid := d I R
private abbrev h9 : Cid := d L A
private abbrev i0 : Cid := f M K
private abbrev i1 : Cid := d E M
private abbrev i2 : Cid := a S J
private abbrev i3 : Cid := a J B
private abbrev i4 : Cid := a J A
private abbrev i5 : Cid := d B T
private abbrev i6 : Cid := i A R
private abbrev i7 : Cid := c G Q
private abbrev i8 : Cid := e B G
private abbrev i9 : Cid := d M F
private abbrev j0 : Cid := c M R
private abbrev j1 : Cid := c K E
private abbrev j2 : Cid := c S S
private abbrev j3 : Cid := h A J
private abbrev j4 : Cid := d K I
private abbrev j5 : Cid := i D J
private abbrev j6 : Cid := i A T
private abbrev j7 : Cid := g D J
private abbrev j8 : Cid := f B A
private abbrev j9 : Cid := d L J
private abbrev l0 : Cid := f R D
private abbrev l1 : Cid := a T D
private abbrev l2 : Cid := b K M
private abbrev l3 : Cid := c M A
private abbrev l4 : Cid := c F L
private abbrev l5 : Cid := d Q O
private abbrev l6 : Cid := b T B
private abbrev l7 : Cid := h L D
private abbrev l8 : Cid := b T R
private abbrev l9 : Cid := d I Q
private abbrev m0 : Cid := h L B
private abbrev m1 : Cid := b K L
private abbrev m2 : Cid := f M I
private abbrev m3 : Cid := c I F
private abbrev m4 : Cid := i S K
private abbrev m5 : Cid := d G K
private abbrev m6 : Cid := c G S
private abbrev m7 : Cid := i B A
private abbrev m8 : Cid := e E L
private abbrev m9 : Cid := b T S
private abbrev n0 : Cid := a K E
private abbrev n1 : Cid := d E A
private abbrev n2 : Cid := b D D
private abbrev n3 : Cid := c T J
private abbrev n4 : Cid := a J G
private abbrev n5 : Cid := c Q K
private abbrev n6 : Cid := b Q O
private abbrev n7 : Cid := d M M
private abbrev n8 : Cid := h A A
private abbrev n9 : Cid := c F A
private abbrev o0 : Cid := e Q B
private abbrev o1 : Cid := b M M
private abbrev o2 : Cid := d L G
private abbrev o3 : Cid := f L B
private abbrev o4 : Cid := i B B
private abbrev o5 : Cid := d K J
private abbrev o6 : Cid := c I O
private abbrev o7 : Cid := d F F
private abbrev o8 : Cid := b T G
private abbrev o9 : Cid := c I R
private abbrev q0 : Cid := d S Q
private abbrev q1 : Cid := a K K
private abbrev q2 : Cid := d L L
private abbrev q3 : Cid := b O K
private abbrev q4 : Cid := d B J
private abbrev q5 : Cid := d F E
private abbrev q6 : Cid := d T G
private abbrev q7 : Cid := b K F
private abbrev q8 : Cid := e O B
private abbrev q9 : Cid := b O L
private abbrev t0 : Cid := h L G
private abbrev t1 : Cid := g D M
private abbrev t2 : Cid := d D A
private abbrev t3 : Cid := e S K
private abbrev t4 : Cid := a Q I
private abbrev t5 : Cid := c M F
private abbrev t6 : Cid := c M E
private abbrev t7 : Cid := b A Q
private abbrev t8 : Cid := b S I
private abbrev t9 : Cid := e O S
private abbrev u0 : Cid := d L S
private abbrev u1 : Cid := c B R
private abbrev u2 : Cid := g G T
private abbrev u3 : Cid := f D K
private abbrev u4 : Cid := g B B
private abbrev u5 : Cid := a L K
private abbrev u6 : Cid := b J T
private abbrev u7 : Cid := d Q D
private abbrev u8 : Cid := e F I
private abbrev u9 : Cid := d Q M
private abbrev v0 : Cid := c Q J
private abbrev v1 : Cid := c G O
private abbrev v2 : Cid := i D T
private abbrev v3 : Cid := c R O
private abbrev v4 : Cid := f O B
private abbrev v5 : Cid := d L D
private abbrev v6 : Cid := h L Q
private abbrev v7 : Cid := d B E
private abbrev v8 : Cid := i K M
private abbrev v9 : Cid := d O G
private abbrev w0 : Cid := d K M
private abbrev w1 : Cid := e A I
private abbrev w2 : Cid := d L F
private abbrev w3 : Cid := c F F
private abbrev w4 : Cid := d R E
private abbrev w5 : Cid := c O Q
private abbrev w6 : Cid := d F K
private abbrev w7 : Cid := c L J
private abbrev w8 : Cid := b K J
private abbrev w9 : Cid := e E E
private abbrev x0 : Cid := c O A
private abbrev x1 : Cid := b G R
private abbrev x2 : Cid := e I D
private abbrev x3 : Cid := j E J
private abbrev x4 : Cid := e R K
private abbrev x5 : Cid := f Q E
private abbrev x6 : Cid := d J A
private abbrev x7 : Cid := d R Q
private abbrev x8 : Cid := e D T
private abbrev x9 : Cid := c B B
private abbrev y0 : Cid := d J L
private abbrev y1 : Cid := a D G
private abbrev y2 : Cid := b I D
private abbrev y3 : Cid := c F D
private abbrev y4 : Cid := b B G
private abbrev y5 : Cid := d B G
private abbrev y6 : Cid := c F M
private abbrev y7 : Cid := l A G
private abbrev y8 : Cid := c J F
private abbrev y9 : Cid := b A S
private abbrev z0 : Cid := c A Q
private abbrev z1 : Cid := c S F
private abbrev z2 : Cid := c K Q
private abbrev z3 : Cid := c A F
private abbrev z4 : Cid := d J Q
private abbrev z5 : Cid := c L M
private abbrev z6 : Cid := c E J
private abbrev z7 : Cid := c I L
private abbrev z8 : Cid := d A M
private abbrev z9 : Cid := b K D
private abbrev A0 : Lit := P R S T
private abbrev A1 : Lit := N A B D
private abbrev A2 : Lit := P A B D
private abbrev A3 : Lit := P B D E
private abbrev A4 : Lit := N B D E
private abbrev A5 : Lit := P D E F
private abbrev A6 : Lit := P Q R T
private abbrev A7 : Lit := N F I J
private abbrev A8 : Lit := P M Q R
private abbrev A9 : Lit := P E F I
private abbrev B0 : Lit := P B D F
private abbrev B1 : Lit := P F G J
private abbrev B2 : Lit := N D E I
private abbrev B3 : Lit := P D F I
private abbrev B4 : Lit := N E I L
private abbrev B5 : Lit := N F I L
private abbrev B6 : Lit := P L O T
private abbrev B7 : Lit := N D I L
private abbrev B8 : Lit := P E F G
private abbrev B9 : Lit := P J K M
private abbrev D0 : Lit := P I L O
private abbrev D1 : Lit := N E F G
private abbrev D2 : Lit := P F I L
private abbrev D3 : Lit := P I O T
private abbrev D4 : Lit := N F J K
private abbrev D5 : Lit := P B E F
private abbrev D6 : Lit := N M R S
private abbrev D7 : Lit := N M O T
private abbrev D8 : Lit := N J M Q
private abbrev D9 : Lit := N E F I
private abbrev E0 : Lit := P E I O
private abbrev E1 : Lit := P F I O
private abbrev E2 : Lit := N L O T
private abbrev E3 : Lit := P E I L
private abbrev E4 : Lit := P E G J
private abbrev E5 : Lit := P B D I
private abbrev E6 : Lit := P E F J
private abbrev E7 : Lit := N D E F
private abbrev E8 : Lit := N J K M
private abbrev E9 : Lit := N D I J
private abbrev F0 : Lit := P D F J
private abbrev F1 : Lit := P G J M
private abbrev F2 : Lit := N E F J
private abbrev F3 : Lit := N B D F
private abbrev F4 : Lit := N F O R
private abbrev F5 : Lit := P J L M
private abbrev F6 : Lit := P J K R
private abbrev F7 : Lit := N B D I
private abbrev F8 : Lit := P D E G
private abbrev F9 : Lit := N I L Q
private abbrev G0 : Lit := P F J M
private abbrev G1 : Lit := P G M Q
private abbrev G2 : Lit := N D F I
private abbrev G3 : Lit := P G K L
private abbrev G4 : Lit := N E O R
private abbrev G5 : Lit := P D G J
private abbrev G6 : Lit := P G K M
private abbrev G7 : Lit := N D F J
private abbrev G8 : Lit := N G K M
private abbrev G9 : Lit := N F L M
private abbrev I0 : Lit := P F G K
private abbrev I1 : Lit := P I M R
private abbrev I2 : Lit := N B E F
private abbrev I3 : Lit := P D E I
private abbrev I4 : Lit := N E I J
private abbrev I5 : Lit := P M R S
private abbrev I6 : Lit := P K L O
private abbrev I7 : Lit := P F G M
private abbrev I8 : Lit := P B E I
private abbrev I9 : Lit := N F G M
private abbrev J0 : Lit := P D F G
private abbrev J1 : Lit := P B F I
private abbrev J2 : Lit := N D F G
private abbrev J3 : Lit := P A D E
private abbrev J4 : Lit := P E L O
private abbrev J5 : Lit := N D O R
private abbrev J6 : Lit := P D I L
private abbrev J7 : Lit := N E I O
private abbrev J8 : Lit := N B E I
private abbrev J9 : Lit := P B D J
private abbrev K0 : Lit := P J M R
private abbrev K1 : Lit := N E J K
private abbrev K2 : Lit := P G K Q
private abbrev K3 : Lit := N F G K
private abbrev K4 : Lit := P F J K
private abbrev K5 : Lit := P I J Q
private abbrev K6 : Lit := P A B E
private abbrev K7 : Lit := P L M R
private abbrev K8 : Lit := P G Q R
private abbrev K9 : Lit := N F I O
private abbrev L0 : Lit := N J K Q
private abbrev L1 : Lit := N I O T
private abbrev L2 : Lit := N G J M
private abbrev L3 : Lit := N D E G
private abbrev L4 : Lit := P D E J
private abbrev L5 : Lit := N G I L
private abbrev L6 : Lit := N K L O
private abbrev L7 : Lit := N F G Q
private abbrev L8 : Lit := P M O T
private abbrev L9 : Lit := N I J Q
private abbrev M0 : Lit := N D E L
private abbrev M1 : Lit := P F L O
private abbrev M2 : Lit := P I Q R
private abbrev M3 : Lit := N G O R
private abbrev M4 : Lit := P E J K
private abbrev M5 : Lit := N A B E
private abbrev M6 : Lit := P L R S
private abbrev M7 : Lit := N G M Q
private abbrev M8 : Lit := N A D I
private abbrev M9 : Lit := N B E O
private abbrev O0 : Lit := P J K Q
private abbrev O1 : Lit := P F G I
private abbrev O2 : Lit := P E K Q
private abbrev O3 : Lit := N E L M
private abbrev O4 : Lit := P K M Q
private abbrev O5 : Lit := P D O R
private abbrev O6 : Lit := P F I J
private abbrev O7 : Lit := P F K Q
private abbrev O8 : Lit := P I L Q
private abbrev O9 : Lit := P J Q R
private abbrev Q0 : Lit := P D E K
private abbrev Q1 : Lit := P F L M
private abbrev Q2 : Lit := P B E G
private abbrev Q3 : Lit := N F K Q
private abbrev Q4 : Lit := P L M Q
private abbrev Q5 : Lit := N J M R
private abbrev Q6 : Lit := P D I O
private abbrev Q7 : Lit := P F J L
private abbrev Q8 : Lit := N G K Q
private abbrev Q9 : Lit := P D G I
private abbrev R0 : Lit := N D G I
private abbrev R1 : Lit := P B G L
private abbrev R2 : Lit := N B O R
private abbrev R3 : Lit := P B F J
private abbrev R4 : Lit := P E L M
private abbrev R5 : Lit := P B F G
private abbrev R6 : Lit := N D L M
private abbrev R7 : Lit := P A E F
private abbrev R8 : Lit := P E F K
private abbrev R9 : Lit := N F J Q
private abbrev S0 : Lit := P E G L
private abbrev S1 : Lit := P E J M
private abbrev S2 : Lit := N I L R
private abbrev S3 : Lit := P B E J
private abbrev S4 : Lit := N F J L
private abbrev S5 : Lit := N B E G
private abbrev S6 : Lit := P F G L
private abbrev S7 : Lit := P D E L
private abbrev S8 : Lit := N F J M
private abbrev S9 : Lit := P E I J
private abbrev Y0 : Lit := N F G J
private abbrev Y1 : Lit := N J K R
private abbrev Y2 : Lit := P G L O
private abbrev Y3 : Lit := N G J Q
private abbrev Y4 : Lit := P E J L
private abbrev Y5 : Lit := N B I J
private abbrev Y6 : Lit := N E F K
private abbrev Y7 : Lit := N B D L
private abbrev Y8 : Lit := P B D G
private abbrev Y9 : Lit := N A D E
private abbrev U0 : Lit := P D J M
private abbrev U1 : Lit := P A D F
private abbrev U2 : Lit := P D J L
private abbrev U3 : Lit := N I M R
private abbrev U4 : Lit := N R S T
private abbrev U5 : Lit := N E G K
private abbrev U6 : Lit := P E G K
private abbrev U7 : Lit := N E G M
private abbrev U8 : Lit := N E F L
private abbrev U9 : Lit := P D F L
private abbrev V0 : Lit := N D F L
private abbrev V1 : Lit := N F G I
private abbrev V2 : Lit := N B I L
private abbrev V3 : Lit := N A I J
private abbrev V4 : Lit := N B E L
private abbrev V5 : Lit := P D E M
private abbrev V6 : Lit := P D F O
private abbrev V7 : Lit := N D E O
private abbrev V8 : Lit := N E F O
private abbrev V9 : Lit := N L O S
private abbrev W0 : Lit := P K M S
private abbrev W1 : Lit := N A D O
private abbrev W2 : Lit := P D L O
private abbrev W3 : Lit := N D I M
private abbrev W4 : Lit := P E Q R
private abbrev W5 : Lit := P G L M
private abbrev W6 : Lit := N E G J
private abbrev W7 : Lit := P K Q R
private abbrev W8 : Lit := N F I Q
private abbrev W9 : Lit := P J M Q
private abbrev X0 : Lit := N A B O
private abbrev X1 : Lit := P F K M
private abbrev X2 : Lit := N K M R
private abbrev X3 : Lit := N L R S
private abbrev X4 : Lit := P A F I
private abbrev X5 : Lit := P F G Q
private abbrev X6 : Lit := N G L M
private abbrev X7 : Lit := N L M R
private abbrev X8 : Lit := P I J R
private abbrev X9 : Lit := N O R S

private def initClausesA : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [P Q R S], [P M O Q], [X9,E7], [X9], [P L O R], [P G J K], [P I O R], [P I L M], [P G I L]]

private def spA0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2F A B D E, .m2T A B D E, .m3F A B D E, .m3T A B D E, .m1T A B D F, .m3F A B D F,
  .m3T A B D F, .m1T A B D I, .m1F A B E F, .m2F A B E F, .m3F A B E F, .m3T A B E F, .m3F A B E L, .m1F A B E O,
  .m3F A B E O, .m3F A B F I, .m3F A B F O, .m3F A B I L, .m3F A B I O, .m3F A B J O, .m3F A B L O, .m1T A D E F,
  .m3T A D E F, .m1T A D E I, .m3T A D E I, .m2F A D E O, .m3F A D E O, .m3F A D F I, .m3F A D F J, .m3F A D F L
]
private def spA1 : List (OrigSpec) := [
  .m1F A D G I, .m1T A D I J, .m3F A D I O, .m3T A E F G, .m3T A E F I, .m3T A E F J, .m1F A E G I, .m1T A E I J,
  .m2T A E I J, .m3T A E I J, .m3F A E I L, .m3F A E I O, .m3F A E M O, .m1F A F G I, .m1T A F I J, .m2T A F I J,
  .m3T A F I J, .m3F A F I L, .m3F A F I O, .m3F A I J L, .m1F B D E F, .m1T B D E F, .m2F B D E F, .m2T B D E F,
  .m3F B D E F, .m3T B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m2F B D E I, .m2T B D E I, .m3F B D E I
]
private def spA2 : List (OrigSpec) := [
  .m1F B D E J, .m1T B D E J, .m3T B D E K, .m3F B D E L, .m3F B D E O, .m1T B D F G, .m1F B D F I, .m1T B D F I,
  .m3F B D F I, .m1F B D F J, .m1T B D F J, .m3F B D F J, .m3T B D F J, .m3F B D F L, .m3F B D F O, .m1F B D G I,
  .m2T B D I J, .m3T B D I J, .m1F B D I L, .m3F B D I L, .m1F B D I O, .m2F B D I O, .m3F B D I O, .m3F B D L O,
  .m1T B E F G, .m2F B E F G, .m3F B E F G, .m3T B E F G, .m1F B E F I, .m2F B E F I, .m3F B E F I, .m3T B E F I
]
private def spA3 : List (OrigSpec) := [
  .m1T B E F J, .m2T B E F J, .m3F B E F J, .m3T B E F J, .m1F B E F L, .m3F B E F L, .m1F B E G I, .m3F B E G I,
  .m3T B E I J, .m2F B E I L, .m3F B E I L, .m3F B E I O, .m3F B E J L, .m3F B E L O, .m2T B E O R, .m2F B F G J,
  .m3T B F G K, .m1T B F I J, .m3T B F I J, .m3F B F I L, .m3F B F I O, .m2T B F J K, .m3F B F J L, .m3F B F L O,
  .m2T B F O R, .m3T B F O R, .m2F B I J O, .m2T B I O R, .m3T B I O R, .m2T B L O R, .m3T B L O R, .m1F D E F G
]
private def spA4 : List (OrigSpec) := [
  .m2F D E F G, .m2T D E F G, .m3F D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m2T D E F I,
  .m3F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2T D E F J, .m3T D E F J, .m2T D E F K, .m2F D E F L,
  .m3F D E F L, .m1F D E F M, .m2T D E F M, .m3T D E F M, .m2T D E F Q, .m1F D E G I, .m1F D E G J, .m2T D E G K,
  .m3T D E G K, .m2F D E G L, .m3F D E G L, .m2T D E G M, .m3T D E G M, .m1T D E I J, .m2T D E I J, .m3T D E I J
]
private def spA5 : List (OrigSpec) := [
  .m1T D E I L, .m2F D E I L, .m3F D E I L, .m1F D E I O, .m2F D E I O, .m3F D E I O, .m1T D E I Q, .m3F D E I R,
  .m2F D E J L, .m3T D E J M, .m3T D E K M, .m3F D E L O, .m3T D E M Q, .m2F D E O R, .m3F D E Q R, .m1F D F G J,
  .m2F D F G J, .m3F D F G J, .m2T D F G K, .m3T D F G K, .m1F D F G L, .m2T D F G M, .m3T D F G M, .m1T D F I J,
  .m2T D F I J, .m3T D F I J, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m1F D F I O, .m2F D F I O, .m3F D F I O
]
private def spA6 : List (OrigSpec) := [
  .m2T D F J K, .m3T D F J K, .m1F D F K M, .m1F D F L O, .m2T D G J K, .m2T D G K M, .m2F D I J K, .m3F D I J K,
  .m2F D I J L, .m3F D I J L, .m2F D I J O, .m2F D I J R, .m3T D I L M, .m2F D I L O, .m3F D I L O, .m2T D I O R,
  .m3T D I O R, .m3T D J K M, .m2T D J K Q, .m3T D J K Q, .m3T D J K R, .m3T D J L R, .m1F D J O R, .m2T D K L R,
  .m3T D K M R, .m2T D L O R, .m3F D O Q R, .m1F E F G I, .m1T E F G I, .m3F E F G I, .m1F E F G J, .m2F E F G J
]
private def spA7 : List (OrigSpec) := [
  .m2T E F G J, .m3F E F G J, .m3T E F G J, .m1F E F G K, .m1T E F G K, .m2F E F G K, .m2T E F G K, .m2T E F G M,
  .m3T E F G M, .m2T E F G Q, .m3T E F G Q, .m1F E F I J, .m1T E F I J, .m2F E F I J, .m2T E F I J, .m3F E F I J,
  .m3T E F I J, .m1F E F I L, .m1T E F I L, .m2F E F I L, .m3F E F I L, .m1F E F I O, .m2F E F I O, .m3F E F I O,
  .m3T E F I O, .m2T E F J K, .m3F E F J K, .m3F E F J L, .m3T E F K M, .m1F E F L O, .m3F E F L O, .m1F E F M O
]
private def spA8 : List (OrigSpec) := [
  .m3T E G I J, .m1F E G I L, .m2T E G I L, .m1F E G I O, .m2F E G I O, .m2T E G J K, .m3T E G J K, .m1F E G J M,
  .m2T E G J M, .m1T E G K M, .m2T E G M Q, .m3T E G M Q, .m2F E I J K, .m1T E I J L, .m2F E I J L, .m2T E I J M,
  .m3F E I J Q, .m3F E I K L, .m2T E I K M, .m2T E I L M, .m3T E I L M, .m2F E I L O, .m3F E I L O, .m2T E I L Q,
  .m2F E I M O, .m2F E I Q R, .m3F E I Q R, .m2F E J K L, .m3F E J K L, .m1T E J K M, .m3F E J K M, .m3T E J K M
]
private def spA9 : List (OrigSpec) := [
  .m2T E J K Q, .m3T E J K Q, .m2T E J M Q, .m1T E K M Q, .m3T E K M Q, .m2F E L M O, .m2T E L O Q, .m2T E L O R,
  .m3T E L O R, .m3F E L Q R, .m3T E M O Q, .m3F E M Q R, .m3F E O Q R, .m3F E O Q S, .m2F E O R S, .m3F E O R S,
  .m1T F G I J, .m3T F G I J, .m2T F G I L, .m2T F G I M, .m2F F G I O, .m1F F G J K, .m2T F G J K, .m3T F G J K,
  .m1F F G J L, .m1T F G J M, .m2T F G J M, .m3F F G J M, .m1F F G K M, .m1T F G K M, .m2T F G K M, .m3F F G K M
]
private def spA10 : List (OrigSpec) := [
  .m3T F G K M, .m2T F G K Q, .m3T F G L M, .m2F F G L O, .m1T F G M Q, .m2F F I J K, .m3F F I J K, .m1F F I J L,
  .m1T F I J L, .m3T F I J L, .m2T F I J M, .m3F F I K L, .m2T F I K M, .m3T F I K M, .m2T F I L M, .m3T F I L M,
  .m2F F I L O, .m3F F I L O, .m3T F I L Q, .m3F F I L T, .m2T F I O R, .m3T F I O R, .m2F F I O T, .m2F F J K L,
  .m3F F J K L, .m2T F J K M, .m3T F J K M, .m1F F J K Q, .m2T F J K Q, .m3T F J K Q, .m2T F J L M, .m2F F J L O
]
private def spA11 : List (OrigSpec) := [
  .m2F F J L R, .m3F F J L R, .m1F F J M Q, .m2T F J M Q, .m3F F K M Q, .m3T F K M Q, .m3T F K M R, .m3T F K Q R,
  .m3F F L Q R, .m3F F O Q R, .m2F F O R S, .m3F F O R S, .m1T G I J K, .m1T G I J O, .m1T G I J Q, .m3T G I J Q,
  .m2T G I K Q, .m2T G I L M, .m3T G I L M, .m1T G I L Q, .m3T G I L Q, .m3T G I L R, .m2T G I O R, .m1T G J K M,
  .m2F G J K M, .m2T G J K M, .m3T G J K M, .m1T G J K Q, .m2T G J K Q, .m3T G J K Q, .m2T G J K R, .m3T G J K R
]
private def spA12 : List (OrigSpec) := [
  .m1T G J L M, .m2T G J L M, .m1T G J L Q, .m1T G J M Q, .m2T G J M Q, .m3T G J M Q, .m2T G J M R, .m3T G J M R,
  .m2T G K L M, .m3T G K L M, .m2F G K L O, .m3F G K L O, .m3T G K L Q, .m3T G K L R, .m3F G K M O, .m1F G K M Q,
  .m1T G K M Q, .m2T G K M Q, .m3F G K M Q, .m3T G K M Q, .m1T G K M R, .m2T G K M R, .m3T G K M R, .m3F G K Q R,
  .m2T G L O Q, .m3T G M O Q, .m3F G M Q R, .m2T G M Q T, .m3T G M R T, .m2F I J K L, .m3F I J K L, .m1F I J K M
]
private def spA13 : List (OrigSpec) := [
  .m3F I J K M, .m1F I J K Q, .m3F I J K Q, .m3F I J K R, .m2F I J L M, .m1F I J L O, .m1F I J M R, .m1T I J O R,
  .m2T I K L R, .m1F I K Q R, .m1T I L M R, .m2F I L O T, .m3F I L O T, .m1F I L Q R, .m3F I L Q R, .m2F I M Q R,
  .m1F I O Q R, .m3F I O Q R, .m1F J K L M, .m2F J K L O, .m3F J K L O, .m1F J K L R, .m2F J K M O, .m2T J K M Q,
  .m1F J K M R, .m1T J K M R, .m1F J K Q R, .m3F J K Q R, .m2F J L M O, .m3F J L M R, .m2F J M Q R, .m3F J M Q R
]
private def spA14 : List (OrigSpec) := [
  .m3T J M Q R, .m2T J M R S, .m3T J M R S, .m1T K L M O, .m2T K L O R, .m3T K L O R, .m1T K L O S, .m3T K L O S,
  .m2T K L R S, .m3T K L R S, .m1F K M Q R, .m2F K M Q R, .m2T K M Q R, .m3F K M Q R, .m2T K M Q T, .m3T K M Q T,
  .m2T K M R S, .m3T K M R S, .m3T K M R T, .m2F L M Q R, .m2F L M R S, .m1F L O Q R, .m3F L O Q R, .m1T L O R T,
  .m2T L Q R T, .m3T L Q R T, .m2F L R S T, .m2T M Q R S, .m3T M Q R S, .m2T O Q R S, .m2F O R S T, .m3F O R S T
]
private def spA15 : List (OrigSpec) := [
  .m2F Q R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K,
  .k5 A B D E M, .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D F Q,
  .k5 A B D G K, .k5 A B D G M, .k5 A B D G Q, .k5 A B D I J, .k5 A B D I L, .k5 A B D J K, .k5 A B D L M, .k5 A B E F G,
  .k5 A B E F J, .k5 A B E F K, .k5 A B E F M, .k5 A B E F Q, .k5 A B E G K, .k5 A B E G M, .k5 A B E G Q, .k5 A B E I J
]
private def spA16 : List (OrigSpec) := [
  .k5 A B E J K, .k5 A B E J M, .k5 A B E J Q, .k5 A B F G K, .k5 A B F G M, .k5 A B F G Q, .k5 A B F I J, .k5 A B F J K,
  .k5 A B F J M, .k5 A B F K M, .k5 A B G K M, .k5 A B G K Q, .k5 A B I J M, .k5 A B I J Q, .k5 A B I L M, .k5 A B J K Q,
  .k5 A D E F G, .k5 A D E F J, .k5 A D E F K, .k5 A D E F M, .k5 A D E F Q, .k5 A D E G K, .k5 A D E G M, .k5 A D E G Q,
  .k5 A D E I J, .k5 A D E J K, .k5 A D E J M, .k5 A D F G K, .k5 A D F G M, .k5 A D F G Q, .k5 A D F I J, .k5 A D F J K
]
private def spA17 : List (OrigSpec) := [
  .k5 A D F J M, .k5 A D F K M, .k5 A D F K Q, .k5 A D F O Q, .k5 A D G J K, .k5 A D G K M, .k5 A D G K Q, .k5 A D I J Q,
  .k5 A D I L M, .k5 A D J M Q, .k5 A E F G K, .k5 A E F G M, .k5 A E F G Q, .k5 A E F I J, .k5 A E F J K, .k5 A E F J M,
  .k5 A E F J Q, .k5 A E F K M, .k5 A E G J K, .k5 A E G K M, .k5 A E G K Q, .k5 A E G M Q, .k5 A E I J M, .k5 A E I L M,
  .k5 A E J K M, .k5 A E J K Q, .k5 A E J M Q, .k5 A F G J K, .k5 A F G K M, .k5 A F G K Q, .k5 A F G M Q, .k5 A F I L M
]
private def spA18 : List (OrigSpec) := [
  .k5 A F I O R, .k5 A F J K M, .k5 A F J K Q, .k5 A F J M Q, .k5 A G I L M, .k5 A G J K M, .k5 A I J M Q, .k5 A I J M R,
  .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F Q, .k5 B D E G K,
  .k5 B D E G M, .k5 B D E G Q, .k5 B D E I J, .k5 B D E I L, .k5 B D E J K, .k5 B D E J M, .k5 B D E K Q, .k5 B D E L M,
  .k5 B D E L Q, .k5 B D E O Q, .k5 B D F G K, .k5 B D F G M, .k5 B D F G Q, .k5 B D F G R, .k5 B D F I J, .k5 B D F J K
]
private def spA19 : List (OrigSpec) := [
  .k5 B D F J M, .k5 B D F K M, .k5 B D F K Q, .k5 B D F L M, .k5 B D F M Q, .k5 B D F O Q, .k5 B D F O R, .k5 B D G J K,
  .k5 B D G K M, .k5 B D G K Q, .k5 B D G M Q, .k5 B D I J M, .k5 B D I J Q, .k5 B D I K M, .k5 B D I L M, .k5 B D I L Q,
  .k5 B D I O R, .k5 B D J K M, .k5 B D J K Q, .k5 B D J M Q, .k5 B E F G K, .k5 B E F G M, .k5 B E F G Q, .k5 B E F I J,
  .k5 B E F I K, .k5 B E F I L, .k5 B E F J K, .k5 B E F J M, .k5 B E F J Q, .k5 B E F K M, .k5 B E F K Q, .k5 B E G J K
]
private def spA20 : List (OrigSpec) := [
  .k5 B E G K M, .k5 B E G K Q, .k5 B E G M Q, .k5 B E I J M, .k5 B E I J Q, .k5 B E I K M, .k5 B E I L M, .k5 B E I L Q,
  .k5 B E I O R, .k5 B E J K M, .k5 B E J K Q, .k5 B E J K R, .k5 B E J L M, .k5 B E J M Q, .k5 B E L M R, .k5 B F G I J,
  .k5 B F G J K, .k5 B F G K M, .k5 B F G K Q, .k5 B F G M Q, .k5 B F G M R, .k5 B F G O Q, .k5 B F I K R, .k5 B F I L M,
  .k5 B F I O Q, .k5 B F J K M, .k5 B F J K Q, .k5 B F J M Q, .k5 B F K R S, .k5 B F L O Q, .k5 B G I L M, .k5 B G J K M
]
private def spA21 : List (OrigSpec) := [
  .k5 B G J K Q, .k5 B J K R S, .k5 D E F G K, .k5 D E F G M, .k5 D E F G Q, .k5 D E F I J, .k5 D E F J K, .k5 D E F J L,
  .k5 D E F J M, .k5 D E F J Q, .k5 D E F K M, .k5 D E F K Q, .k5 D E F L M, .k5 D E F M Q, .k5 D E F O R, .k5 D E G J K,
  .k5 D E G K M, .k5 D E G K Q, .k5 D E G L M, .k5 D E G M Q, .k5 D E G O R, .k5 D E I J L, .k5 D E I J M, .k5 D E I J Q,
  .k5 D E I K M, .k5 D E I L M, .k5 D E I L Q, .k5 D E I O R, .k5 D E J K M, .k5 D E J K Q, .k5 D E J K R, .k5 D E J L M
]
private def spA22 : List (OrigSpec) := [
  .k5 D E J M Q, .k5 D E L M Q, .k5 D E L O Q, .k5 D E L O R, .k5 D F G J K, .k5 D F G K M, .k5 D F G K Q, .k5 D F G L M,
  .k5 D F G M Q, .k5 D F G R S, .k5 D F I J M, .k5 D F I J Q, .k5 D F I J S, .k5 D F I K M, .k5 D F I L M, .k5 D F I L R,
  .k5 D F I M Q, .k5 D F I O Q, .k5 D F I O R, .k5 D F J K M, .k5 D F J K Q, .k5 D F J K R, .k5 D F J L M, .k5 D F J M Q,
  .k5 D F J M R, .k5 D F J M S, .k5 D F J R S, .k5 D F K M Q, .k5 D F K M R, .k5 D F L O Q, .k5 D F L O R, .k5 D F M Q S
]
private def spA23 : List (OrigSpec) := [
  .k5 D F M R S, .k5 D G I L M, .k5 D G J K M, .k5 D G J K Q, .k5 D G J K R, .k5 D G J L M, .k5 D G J M Q, .k5 D G K Q S,
  .k5 D G K R S, .k5 D G M R S, .k5 D G Q R S, .k5 D I J Q R, .k5 D I L M Q, .k5 D I L M R, .k5 D I L O R, .k5 D I L O S,
  .k5 D I M R S, .k5 D I Q R S, .k5 D J L O R, .k5 D J M O Q, .k5 D J M R S, .k5 D K M R S, .k5 E F G J K, .k5 E F G K M,
  .k5 E F G K Q, .k5 E F G L M, .k5 E F G M Q, .k5 E F G M R, .k5 E F G O Q, .k5 E F G Q T, .k5 E F G R S, .k5 E F I J L
]
private def spA24 : List (OrigSpec) := [
  .k5 E F I J M, .k5 E F I J Q, .k5 E F I K M, .k5 E F I L M, .k5 E F I M Q, .k5 E F I O R, .k5 E F J K M, .k5 E F J K Q,
  .k5 E F J K R, .k5 E F J L M, .k5 E F J M Q, .k5 E F J O Q, .k5 E F K M Q, .k5 E F L O Q, .k5 E F L O R, .k5 E F M R S,
  .k5 E G I L M, .k5 E G I O R, .k5 E G J K M, .k5 E G J K Q, .k5 E G J M Q, .k5 E G J R S, .k5 E G K M Q, .k5 E G K M R,
  .k5 E G K R S, .k5 E G M Q S, .k5 E G M Q T, .k5 E G M R S, .k5 E G Q R S, .k5 E I J M Q, .k5 E I K L M, .k5 E I K Q R
]
private def spA25 : List (OrigSpec) := [
  .k5 E I L M Q, .k5 E I L M R, .k5 E I L M S, .k5 E I L O R, .k5 E I L O T, .k5 E I M R S, .k5 E J K M Q, .k5 E J K O R,
  .k5 E J K Q S, .k5 E J K R S, .k5 E J L O R, .k5 E J M O Q, .k5 E J M Q S, .k5 E J M R S, .k5 E K M O Q, .k5 E K M R S,
  .k5 E K Q R S, .k5 E M Q R S, .k5 E M Q S T, .k5 E Q R S T, .k5 F G I L M, .k5 F G I O R, .k5 F G J K M, .k5 F G J K Q,
  .k5 F G J K R, .k5 F G J K S, .k5 F G J L M, .k5 F G J M Q, .k5 F G K L M, .k5 F G K M Q, .k5 F G K M R, .k5 F G K Q S
]
private def spA26 : List (OrigSpec) := [
  .k5 F G K R S, .k5 F G M O Q, .k5 F G M Q R, .k5 F G M Q S, .k5 F G M Q T, .k5 F G M R S, .k5 F G Q R S, .k5 F I J M Q,
  .k5 F I K L M, .k5 F I L M Q, .k5 F I L M R, .k5 F I L O R, .k5 F I L O T, .k5 F I M R S, .k5 F I Q R S, .k5 F J K M Q,
  .k5 F J K M R, .k5 F J K O R, .k5 F J K R S, .k5 F J L O Q, .k5 F J L R S, .k5 F J M O Q, .k5 F J M Q S, .k5 F J M Q T,
  .k5 F J M R S, .k5 F J Q R S, .k5 F K L O R, .k5 F K L R S, .k5 F K M O Q, .k5 F K M Q T, .k5 F K M R S, .k5 F K Q R S
]
private def spA27 : List (OrigSpec) := [
  .k5 F K R S T, .k5 F L M O Q, .k5 F L M R S, .k5 F M Q R S, .k5 F M Q S T, .k5 F Q R S T, .k5 G I K M Q, .k5 G I K Q R,
  .k5 G I L M Q, .k5 G I L M R, .k5 G I L M S, .k5 G I L O R, .k5 G I L R S, .k5 G I M O Q, .k5 G I M R S, .k5 G I Q R S,
  .k5 G I R S T, .k5 G J K M Q, .k5 G J K M R, .k5 G J K M S, .k5 G J K O Q, .k5 G J K O R, .k5 G J K Q R, .k5 G J K Q S,
  .k5 G J K Q T, .k5 G J K R S, .k5 G J L O Q, .k5 G J L O R, .k5 G J L R S, .k5 G J M O Q, .k5 G J M Q R, .k5 G J M Q S
]
private def spA28 : List (OrigSpec) := [
  .k5 G J M Q T, .k5 G J M R S, .k5 G J M S T, .k5 G J Q R S, .k5 G K L O Q, .k5 G K L O R, .k5 G K L O T, .k5 G K L R S,
  .k5 G K M O Q, .k5 G K M Q T, .k5 G K M R S, .k5 G K Q R S, .k5 G K R S T, .k5 G L Q R S, .k5 G M Q R S, .k5 G M Q S T,
  .k5 G M R S T, .k5 G Q R S T, .k5 I K Q R S, .k5 I L Q R S, .k5 J K Q R S, .k5 J M Q R S, .k5 J Q R S T, .k5 K L M O Q,
  .k5 K L O S T, .k5 K L Q R S, .k5 K L R S T, .k5 K M Q R S, .k5 K M Q S T, .k5 K M R S T, .k5 K Q R S T, .k5 M O Q R S
]
private def spA29 : List (OrigSpec) := [
  .k5 M Q R S T, .k6 A B D E F I, .k6 A B D E F O, .k6 A B D E F R, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G J, .k6 A B D E I L,
  .k6 A B D E I O, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E L O, .k6 A B D E L T, .k6 A B D E O Q, .k6 A B D E O R, .k6 A B D E O S,
  .k6 A B D E O T, .k6 A B D E R T, .k6 A B D F G I, .k6 A B D F I L, .k6 A B D F I O, .k6 A B D F I T, .k6 A B D F J L, .k6 A B D F L O,
  .k6 A B D F O S, .k6 A B D F O T, .k6 A B D F R T, .k6 A B D G I O, .k6 A B D G I T, .k6 A B D I J K, .k6 A B D I L O, .k6 A B D I L R
]
private def spA30 : List (OrigSpec) := [
  .k6 A B D I O S, .k6 A B D I O T, .k6 A B D J L O, .k6 A B D L M R, .k6 A B D L O T, .k6 A B D L R S, .k6 A B D O R S, .k6 A B D O S T,
  .k6 A B E F G I, .k6 A B E F I O, .k6 A B E F L O, .k6 A B E F O R, .k6 A B E F O T, .k6 A B E F R S, .k6 A B E F R T, .k6 A B E I L O,
  .k6 A B E I O T, .k6 A B E J L O, .k6 A B E L O T, .k6 A B E O R S, .k6 A B E O S T, .k6 A B E R S T, .k6 A B F I L O, .k6 A B F L O T,
  .k6 A B F O R S, .k6 A B I J K L, .k6 A B I K L O, .k6 A B I L O S, .k6 A B I L O T, .k6 A B I O S T, .k6 A B L M Q R, .k6 A B O R S T
]
private def spA31 : List (OrigSpec) := [
  .k6 A D E F G I, .k6 A D E F I O, .k6 A D E F I T, .k6 A D E F L O, .k6 A D E F O T, .k6 A D E F R T, .k6 A D E I L O, .k6 A D E J L O,
  .k6 A D E L O T, .k6 A D E O R S, .k6 A D E O S T, .k6 A D E R S T, .k6 A D F I L O, .k6 A D F K L O, .k6 A D F L O T, .k6 A D F O R S,
  .k6 A D F R S T, .k6 A D I J K L, .k6 A D I J K M, .k6 A D I K L O, .k6 A D I L O T, .k6 A D I L Q R, .k6 A D I O S T, .k6 A D J K L O,
  .k6 A D L M Q R, .k6 A D O R S T, .k6 A E F I L O, .k6 A E F I O T, .k6 A E F J K L, .k6 A E F J L O, .k6 A E F K L O, .k6 A E F L O T
]
private def spA32 : List (OrigSpec) := [
  .k6 A E G I O T, .k6 A E I J K L, .k6 A E I J K M, .k6 A E I K L O, .k6 A E I L O T, .k6 A E I O S T, .k6 A E J K L O, .k6 A E L M Q R,
  .k6 A E O R S T, .k6 A F G J L O, .k6 A F I J K L, .k6 A F I K L O, .k6 A F I L O T, .k6 A F I L Q R, .k6 A F I Q R T, .k6 A F J K L O,
  .k6 A F L M Q R, .k6 A F O R S T, .k6 A I J K L O, .k6 A I J K M O, .k6 A I J L O T, .k6 A I J Q R T, .k6 A I L Q R T, .k6 A L M Q R T,
  .k6 A L M Q S T, .k6 A L M R S T, .k6 B D E F G I, .k6 B D E F I L, .k6 B D E F I O, .k6 B D E F I T, .k6 B D E F J O, .k6 B D E F K L
]
private def spA33 : List (OrigSpec) := [
  .k6 B D E F L O, .k6 B D E F O S, .k6 B D E F O T, .k6 B D E F R S, .k6 B D E G I O, .k6 B D E G I T, .k6 B D E G J L, .k6 B D E G J Q,
  .k6 B D E G K L, .k6 B D E G K M, .k6 B D E G M O, .k6 B D E I K L, .k6 B D E I L O, .k6 B D E I M O, .k6 B D E I O S, .k6 B D E I O T,
  .k6 B D E J K L, .k6 B D E J L O, .k6 B D E J L R, .k6 B D E K L O, .k6 B D E L M O, .k6 B D E L O T, .k6 B D E O R S, .k6 B D E R S T,
  .k6 B D F G I T, .k6 B D F I L O, .k6 B D F I O S, .k6 B D F I O T, .k6 B D F J K L, .k6 B D F J L O, .k6 B D F K L O, .k6 B D F L M O
]
private def spA34 : List (OrigSpec) := [
  .k6 B D F L O T, .k6 B D F O R S, .k6 B D G I O T, .k6 B D G J M O, .k6 B D I J K L, .k6 B D I J K M, .k6 B D I K L O, .k6 B D I L O S,
  .k6 B D I L O T, .k6 B D I L Q R, .k6 B D I O S T, .k6 B D I Q R T, .k6 B D J K L O, .k6 B D J K M O, .k6 B D J L O T, .k6 B D L M Q R,
  .k6 B D L Q R T, .k6 B D L R S T, .k6 B D O Q R T, .k6 B D O R S T, .k6 B E F G K L, .k6 B E F I L O, .k6 B E F I O S, .k6 B E F I O T,
  .k6 B E F J K L, .k6 B E F J L O, .k6 B E F J M O, .k6 B E F K L O, .k6 B E F K M O, .k6 B E F L O T, .k6 B E F O R S, .k6 B E F R S T
]
private def spA35 : List (OrigSpec) := [
  .k6 B E G I O T, .k6 B E I J K L, .k6 B E I K L O, .k6 B E I L O S, .k6 B E I L O T, .k6 B E I L Q R, .k6 B E I L R S, .k6 B E I O S T,
  .k6 B E J K L O, .k6 B E J K M O, .k6 B E L M Q R, .k6 B E O R S T, .k6 B F I J K L, .k6 B F I J K M, .k6 B F I K L O, .k6 B F I L O T,
  .k6 B F I L Q R, .k6 B F I L R S, .k6 B F J K L O, .k6 B F J K M O, .k6 B F L M Q R, .k6 B F L R S T, .k6 B F O Q R T, .k6 B F O R S T,
  .k6 B I J K L O, .k6 B I J K M O, .k6 B I J L O T, .k6 B I J Q R T, .k6 B I L O S T, .k6 B I L R S T, .k6 B L M Q R T, .k6 B L M Q S T
]
private def spA36 : List (OrigSpec) := [
  .k6 B L M R S T, .k6 D E F G I O, .k6 D E F G I T, .k6 D E F G J L, .k6 D E F G K L, .k6 D E F G K M, .k6 D E F I L O, .k6 D E F I O S,
  .k6 D E F I O T, .k6 D E F J K L, .k6 D E F J L O, .k6 D E F K L O, .k6 D E F L M O, .k6 D E F L O T, .k6 D E F L Q R, .k6 D E F O R S,
  .k6 D E G I O S, .k6 D E G I O T, .k6 D E G J L O, .k6 D E G K L O, .k6 D E I J K L, .k6 D E I K L O, .k6 D E I L O S, .k6 D E I L O T,
  .k6 D E I L Q R, .k6 D E I L R S, .k6 D E I O S T, .k6 D E I Q R T, .k6 D E J K L O, .k6 D E J K M O, .k6 D E J L O T, .k6 D E L M Q R
]
private def spA37 : List (OrigSpec) := [
  .k6 D E L Q R T, .k6 D E M R S T, .k6 D E O Q R T, .k6 D E O R S T, .k6 D F G J L O, .k6 D F G K L O, .k6 D F I J K L, .k6 D F I K L O,
  .k6 D F I L O S, .k6 D F I L O T, .k6 D F I L Q R, .k6 D F I L R S, .k6 D F I O S T, .k6 D F I Q R T, .k6 D F J K L O, .k6 D F J K M O,
  .k6 D F J Q R T, .k6 D F L M Q R, .k6 D F O Q R T, .k6 D F O R S T, .k6 D I J K L O, .k6 D I J K L Q, .k6 D I J K M O, .k6 D I J K M Q,
  .k6 D I J K Q R, .k6 D I J L O T, .k6 D I J M Q R, .k6 D I J Q R T, .k6 D I J R S T, .k6 D I L Q R T, .k6 D I L R S T, .k6 D L M Q R T
]
private def spA38 : List (OrigSpec) := [
  .k6 D L M Q S T, .k6 D L M R S T, .k6 E F G I O T, .k6 E F G J L O, .k6 E F G J Q R, .k6 E F G K L O, .k6 E F G K M O, .k6 E F G K Q R,
  .k6 E F I J K L, .k6 E F I K L O, .k6 E F I L O S, .k6 E F I L O T, .k6 E F I L Q R, .k6 E F I L R S, .k6 E F I Q R T, .k6 E F J K L O,
  .k6 E F J K M O, .k6 E F J K Q R, .k6 E F J M Q R, .k6 E F J Q R T, .k6 E F K R S T, .k6 E F L M Q R, .k6 E F L Q R T, .k6 E F L R S T,
  .k6 E F O R S T, .k6 E G K Q R T, .k6 E G L Q R T, .k6 E I J K L O, .k6 E I J K L Q, .k6 E I J K M O, .k6 E I J K M Q, .k6 E I J L M O
]
private def spA39 : List (OrigSpec) := [
  .k6 E I J L O T, .k6 E I J L Q R, .k6 E I J L R S, .k6 E I J M Q R, .k6 E I J Q R T, .k6 E I L O S T, .k6 E I L Q R T, .k6 E I L R S T,
  .k6 E J K L O T, .k6 E L M Q R T, .k6 E L M Q S T, .k6 E L M R S T, .k6 F G K Q R T, .k6 F G L Q R T, .k6 F I J K L O, .k6 F I J K L Q,
  .k6 F I J K L R, .k6 F I J K M O, .k6 F I J K M Q, .k6 F I J K Q R, .k6 F I J L O T, .k6 F I J L Q R, .k6 F I J M Q R, .k6 F I J Q R T,
  .k6 F I L Q R T, .k6 F I L R S T, .k6 F J K L O S, .k6 F J K L O T, .k6 F J K L S T, .k6 F J K M Q R, .k6 F L M Q R T, .k6 F L M Q S T
]
private def spA40 : List (OrigSpec) := [
  .k6 F L M R S T, .k6 G L M Q R T, .k6 I J K L O S, .k6 I J K L O T, .k6 I J K M Q R, .k6 I J K O S T, .k6 I J K Q R T, .k6 I J K R S T,
  .k6 I J L Q R T, .k6 I J L R S T, .k6 I J M Q R T, .k6 I J M R S T, .k6 I J O R S T, .j35 A F B B D E, .j44 A G B D E F, .j44 A G B E D F,
  .j44 A G B F D E, .j44 A G D E B F, .j44 A G D F B E, .j44 A G E F B D, .j44 A I B D E F, .j44 A I B D E G, .j44 A I B D F G, .j44 A I B E D F,
  .j44 A I B E F G, .j44 A I B F D E, .j44 A I B F D G, .j44 A I D E B F, .j44 A I D E F G, .j44 A I D F B E, .j44 A I D F B G, .j44 A I D F E G
]
private def spA41 : List (OrigSpec) := [
  .j44 A I E F B D, .j35 A I B D E F, .j35 A I B D E G, .j35 A I B D F G, .j35 A I B E F G, .j35 A I D B E F, .j35 A I D B E G, .j35 A I D B F G,
  .j35 A I E B D F, .j35 A I E B D G, .j35 A I E B F G, .j35 A I E D F G, .j35 A I F B D E, .j35 A I F B D G, .j35 A I F B E G, .j44 A J B D E F,
  .j44 A J B D E G, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B E F G, .j44 A J B F D E, .j44 A J B F D G, .j44 A J B F E G,
  .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I E F, .j44 A J B I E G, .j44 A J B I F G, .j44 A J D E B F, .j44 A J D E F G, .j44 A J D F B E
]
private def spA42 : List (OrigSpec) := [
  .j44 A J D F B G, .j44 A J D F E G, .j44 A J D I B E, .j44 A J D I B F, .j44 A J D I B G, .j44 A J D I E F, .j44 A J D I F G, .j44 A J E F B D,
  .j44 A J E I B D, .j44 A J E I B F, .j44 A J E I D F, .j44 A J E I F G, .j44 A J F I B D, .j44 A J F I B E, .j44 A J F I D E, .j44 A J F I D G,
  .j35 A J F B D E, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E G, .j35 A J I D E F, .j35 A J I E F G, .j44 A K D E I J,
  .j44 A L B D E F, .j44 A L B D F I, .j44 A L B E D F, .j44 A L B E F J, .j44 A L B F D E, .j44 A L E F F I, .j35 A L E F G J, .j44 A M B L F G
]
private def spA43 : List (OrigSpec) := [
  .j35 A M E B F J, .j35 A M L B E J, .j35 A M L I J K, .j44 A O B D F I, .j44 A O B D G I, .j44 A O B E F I, .j44 A O D F E I, .j35 A O B B E F,
  .j35 A O B D E F, .j35 A O B D E I, .j35 A O B D E L, .j35 A O B D F I, .j35 A O B D F L, .j35 A O B D I L, .j35 A O B E F I, .j35 A O B E I L,
  .j35 A O B F I L, .j35 A O B I J K, .j35 A O D B D L, .j35 A O D B E F, .j35 A O D B E I, .j35 A O D B E L, .j35 A O D B F I, .j35 A O D B F L,
  .j35 A O D B I L, .j35 A O D E F L, .j35 A O D E G L, .j35 A O D E I L, .j35 A O D F I L, .j35 A O E B D F, .j35 A O E B D I, .j35 A O E B D L
]
private def spA44 : List (OrigSpec) := [
  .j35 A O E B F I, .j35 A O E B F L, .j35 A O E B I L, .j35 A O E D F L, .j35 A O E D I L, .j35 A O E F G I, .j35 A O E F I L, .j35 A O F B D E,
  .j35 A O F B D I, .j35 A O F B D L, .j35 A O F B E L, .j35 A O F B I L, .j35 A O F D E L, .j35 A O F D I L, .j35 A O F E I L, .j35 A O F F I L,
  .j44 B I D E F G, .j44 B I D F E G, .j44 B I E F D G, .j35 B I D E F G, .j35 B I E D E F, .j35 B I E D F G, .j35 B I F D E G, .j44 B J D E F G,
  .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J E F D E, .j44 B J E F D G, .j44 B J E I D F, .j44 B J E I D G
]
private def spA45 : List (OrigSpec) := [
  .j44 B J E I E F, .j44 B J E I F G, .j44 B J F I D E, .j44 B J F I D F, .j44 B J F I D G, .j44 B J F I E G, .j35 B J E D F G, .j35 B J F D E G,
  .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G, .j35 B J I E F G, .j44 B K F G E F, .j44 B L D E F I, .j44 B L D E G K, .j44 B L D F G K,
  .j44 B L E F D J, .j35 B L D E G J, .j35 B L D E G K, .j35 B L D F G J, .j35 B L D F G K, .j35 B L D I J K, .j35 B L E D G J, .j35 B L E D G K,
  .j35 B L E D J K, .j35 B L E F J K, .j35 B L E I J K, .j35 B L F D G J, .j35 B L F D G K, .j35 B L F E J K, .j35 B L F I J K, .j35 B L I D F J
]
private def spA46 : List (OrigSpec) := [
  .j35 B L I D F K, .j35 B L I D G J, .j44 B M D I E G, .j44 B M D I E J, .j44 B M D I F J, .j44 B M D L E J, .j44 B M D L F G, .j44 B M D L F J,
  .j44 B M E I D J, .j44 B M E I F G, .j44 B M E J D F, .j44 B M E L D J, .j44 B M E L F G, .j44 B M E L F J, .j44 B M F L D E, .j44 B M F L D J,
  .j44 B M F L E J, .j44 B M I K D F, .j44 B M I L D E, .j44 B M I L D G, .j44 B M I L E G, .j35 B M L E F G, .j35 B M L E F J, .j35 B M L E G J,
  .j35 B M L F G J, .j35 B M L I J K, .j44 B O D E F I, .j35 B O D E F I, .j35 B O D E F L, .j35 B O D E I L, .j35 B O D E J L, .j35 B O D F I L
]
private def spA47 : List (OrigSpec) := [
  .j35 B O D F K L, .j35 B O D G J M, .j35 B O D G K L, .j35 B O D I J K, .j35 B O E D E L, .j35 B O E D F I, .j35 B O E D I L, .j35 B O E D J L,
  .j35 B O E F I L, .j35 B O E F J M, .j35 B O E J K L, .j35 B O E J K M, .j35 B O F D E I, .j35 B O F D E L, .j35 B O F D E M, .j35 B O F D F L,
  .j35 B O F D G I, .j35 B O F D I L, .j35 B O F D J L, .j35 B O F E I L, .j35 B O I D I L, .j35 B O I E I L, .j44 B Q D K E J, .j44 B Q I J D G,
  .j35 B R E I L Q, .j35 B R E L M Q, .j35 B R O D E I, .j35 B R O D E Q, .j35 B R O D F L, .j35 B R O D G K, .j35 B R O D G M, .j35 B R O D I L
]
private def spA48 : List (OrigSpec) := [
  .j35 B R O D I M, .j35 B R O D I Q, .j35 B R O D J K, .j35 B R O D J L, .j35 B R O D J M, .j35 B R O E F J, .j35 B R O E F L, .j35 B R O E I L,
  .j35 B R O E I M, .j35 B R O E I Q, .j35 B R O E J K, .j35 B R O E J M, .j35 B R O F G J, .j35 B R O F I L, .j35 B R O F I M, .j35 B R O F J K,
  .j35 B R O F J M, .j35 B R O F L Q, .j35 B R O G J Q, .j35 B R O I J K, .j35 B R O I J Q, .j35 B R O I L Q, .j35 B R O L M Q, .j44 B S E O L M,
  .j44 B S E O O R, .j44 D J E F F G, .j44 D J E I F G, .j44 D J F I E G, .j44 D J G I E G, .j35 D J I E F G, .j44 D L E F G J, .j44 D L E F G K
]
private def spA49 : List (OrigSpec) := [
  .j44 D L E F J K, .j35 D L E F G J, .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E I J K, .j35 D L F E G J, .j35 D L F E G K,
  .j35 D L F I J K, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K,
  .j35 D L I F J K, .j35 D L I I J K, .j44 D M E F G J, .j44 D M E I F G, .j44 D M E I F J, .j44 D M E I F K, .j44 D M E J F G, .j44 D M E K F G,
  .j44 D M E L F G, .j44 D M E L F J, .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L G K, .j44 D M E L J K, .j44 D M F G E F, .j44 D M F I E J
]
private def spA50 : List (OrigSpec) := [
  .j44 D M F I E K, .j44 D M F I G K, .j44 D M F I J K, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L G J, .j44 D M F L G K, .j44 D M F L J K,
  .j44 D M I K E G, .j44 D M I K F G, .j44 D M I L E F, .j44 D M I L E G, .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L F J,
  .j44 D M I L F K, .j44 D M I L G J, .j44 D M I L G K, .j44 D M I L J K, .j44 D M J K F G, .j35 D M I E G J, .j35 D M I F G J, .j35 D M L E F G,
  .j35 D M L E F J, .j35 D M L E G K, .j35 D M L F G J, .j35 D M L F G K, .j35 D M L F J K, .j35 D M L I J K, .j44 D O E F G M, .j44 D O E F I L
]
private def spA51 : List (OrigSpec) := [
  .j44 D O E F J M, .j35 D O E E I L, .j35 D O E F I L, .j35 D O E F J M, .j35 D O E F K L, .j35 D O E F K M, .j35 D O E G J M, .j35 D O E I J K,
  .j35 D O E J K L, .j35 D O E J K M, .j35 D O F E G I, .j35 D O F E I L, .j35 D O F E J M, .j35 D O F E K M, .j35 D O F G J M, .j35 D O F I K L,
  .j35 D O F J K L, .j35 D O I E I L, .j35 D O I F G L, .j35 D O I G K L, .j35 D O L E I L, .j44 D Q E G F K, .j44 D Q E G F M, .j44 D Q E I G J,
  .j44 D Q E I G K, .j44 D Q E I G M, .j44 D Q E J G M, .j44 D Q E L F K, .j44 D Q E M G K, .j44 D Q F I G J, .j44 D Q F I G K, .j44 D Q F I G M
]
private def spA52 : List (OrigSpec) := [
  .j44 D Q F J E M, .j44 D Q F J G K, .j44 D Q F K G M, .j44 D Q F L G M, .j44 D Q G J F K, .j44 D Q G K F M, .j44 D Q G M E K, .j44 D Q I J E M,
  .j44 D Q I J F K, .j44 D Q I J F M, .j44 D Q I J G M, .j44 D Q I K E M, .j44 D Q I L E G, .j44 D Q I L E M, .j44 D Q I L F K, .j44 D Q I L F M,
  .j44 D Q I L G J, .j44 D Q I L G K, .j44 D Q I L G M, .j44 D Q I M E K, .j44 D Q I M F K, .j44 D Q I O E G, .j44 D Q I O E M, .j44 D Q I O G K,
  .j44 D Q J K E M, .j44 D Q J L E M, .j44 D Q J L F K, .j44 D Q J L F M, .j44 D Q J L G M, .j44 D Q J M E K, .j35 D Q E F G J, .j35 D Q E F G M
]
private def spA53 : List (OrigSpec) := [
  .j35 D Q I E F K, .j35 D Q I E G J, .j35 D Q I F G J, .j35 D Q I F G K, .j35 D Q L I J K, .j35 D Q O E G J, .j35 D Q O E I L, .j35 D Q O I J K,
  .j44 D R E L J K, .j44 D R E L J M, .j44 D R E O J K, .j44 D R E O J M, .j44 D R F I G Q, .j44 D R F K G Q, .j44 D R F L J K, .j44 D R F L J M,
  .j44 D R F O J K, .j44 D R F O J M, .j44 D R I K G Q, .j44 D R I L F G, .j44 D R I L F M, .j44 D R I L G M, .j44 D R I L G Q, .j44 D R I L J M,
  .j44 D R I O E Q, .j44 D R I O F G, .j44 D R I O F M, .j44 D R I O F Q, .j44 D R I O G K, .j44 D R I O G M, .j44 D R I O J K, .j44 D R J K E Q
]
private def spA54 : List (OrigSpec) := [
  .j44 D R J K F Q, .j44 D R L O I L, .j44 D R L O L M, .j35 D R E I J K, .j35 D R E I L Q, .j35 D R E L M Q, .j35 D R F I L Q, .j35 D R F L M Q,
  .j35 D R L F J M, .j35 D R L I J K, .j35 D R O E F L, .j35 D R O E F Q, .j35 D R O E I L, .j35 D R O E I M, .j35 D R O E J K, .j35 D R O E J L,
  .j35 D R O E J M, .j35 D R O E J Q, .j35 D R O E L M, .j35 D R O F G K, .j35 D R O F G M, .j35 D R O F G Q, .j35 D R O F I L, .j35 D R O F I M,
  .j35 D R O F I Q, .j35 D R O F J K, .j35 D R O F J M, .j35 D R O F K Q, .j35 D R O F L Q, .j35 D R O G J M, .j35 D R O I J K, .j35 D R O I J M
]
private def spA55 : List (OrigSpec) := [
  .j35 D R O I J Q, .j35 D R O I L Q, .j35 D R O I M Q, .j35 D R O L M Q, .j35 D S O F I R, .j35 D S O F K R, .j44 E L F I J K, .j35 E L F F J K,
  .j35 E L F I J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I I J K, .j44 E M F I G K, .j44 E M F L G J, .j44 E M F L G K,
  .j44 E M F L J K, .j44 E M I J F G, .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L F I, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L F L,
  .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K, .j44 E M J L F G, .j35 E M I F G J, .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F J K
]
private def spA56 : List (OrigSpec) := [
  .j35 E M L I J K, .j35 E O F G J M, .j35 E O F I J K, .j35 E O F I K L, .j35 E O F J K L, .j35 E O F J K M, .j35 E O I F G I, .j35 E O I F G J,
  .j35 E O I F G L, .j35 E O I G K L, .j35 E O I J K L, .j35 E O L F I L, .j35 E O L F J M, .j35 E O L I J K, .j44 E Q F I G J, .j44 E Q F I G K,
  .j44 E Q F I G M, .j44 E Q F I J M, .j44 E Q F K G M, .j44 E Q F L G M, .j44 E Q F L J M, .j44 E Q F O G K, .j44 E Q G J F K, .j44 E Q G M F J,
  .j44 E Q G M F K, .j44 E Q I J F M, .j44 E Q I J G M, .j44 E Q I L F M, .j44 E Q I L G J, .j44 E Q I L G K, .j44 E Q I L G M, .j44 E Q I L J K
]
private def spA57 : List (OrigSpec) := [
  .j44 E Q I L J M, .j44 E Q I L K M, .j44 E Q I M F K, .j44 E Q I O F G, .j44 E Q I O F K, .j44 E Q I O F M, .j44 E Q I O G K, .j44 E Q I O G M,
  .j44 E Q J K F M, .j44 E Q J K G M, .j44 E Q J L F M, .j44 E Q J L G K, .j44 E Q J L G M, .j44 E Q J M F K, .j35 E Q I F G M, .j35 E Q L F G J,
  .j35 E Q L F G K, .j35 E Q O F G J, .j35 E Q O F G K, .j35 E Q O F G M, .j35 E Q O F J M, .j35 E Q O J K M, .j44 E R F I G Q, .j44 E R F K G Q,
  .j44 E R F L I Q, .j44 E R F L J K, .j44 E R F L J M, .j44 E R F O J K, .j44 E R F O J M, .j44 E R I K F M, .j44 E R I K G M, .j44 E R I K G Q
]
private def spA58 : List (OrigSpec) := [
  .j44 E R I K J M, .j44 E R I L F G, .j44 E R I L G M, .j44 E R I L G Q, .j44 E R I L J K, .j44 E R I L J M, .j44 E R I L J Q, .j44 E R I O F G,
  .j44 E R I O F Q, .j44 E R I O G I, .j44 E R I O G K, .j44 E R I O G M, .j44 E R I O G Q, .j44 E R I O J K, .j44 E R I O J M, .j44 E R I O M Q,
  .j44 E R J K F M, .j44 E R J K F Q, .j44 E R J K G M, .j44 E R J K G Q, .j44 E R J L F M, .j44 E R K M G Q, .j35 E R F I L Q, .j35 E R F L M Q,
  .j35 E R I F G Q, .j35 E R I F K Q, .j35 E R I G K Q, .j35 E R O F G K, .j35 E R O F G Q, .j35 E R O F I L, .j35 E R O F I M, .j35 E R O F I Q
]
private def spA59 : List (OrigSpec) := [
  .j35 E R O F J K, .j35 E R O F J L, .j35 E R O F J M, .j35 E R O F L Q, .j35 E R O F M Q, .j35 E R O G J L, .j35 E R O G J M, .j35 E R O G M Q,
  .j35 E R O G O Q, .j35 E R O I J K, .j35 E R O I J M, .j35 E R O I J Q, .j35 E R O I L Q, .j35 E R O I M Q, .j35 E R O J K M, .j35 E R O L M Q,
  .j44 E S Q R I J, .j35 E S O F I R, .j35 E S O F K R, .j35 E S O I K R, .j35 E S O J K R, .j35 E S O L M R, .j35 E S R I J K, .j35 E S R I J M,
  .j35 E T F I L O, .j35 E T F I Q R, .j35 E T F O R S, .j35 E T I F I O, .j35 E T I J L O, .j35 E T L I L O, .j35 E T O F I L, .j35 E T O I Q R
]
private def spA60 : List (OrigSpec) := [
  .j35 E T O L R S, .j35 E T R O R S, .j35 F L I I J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j44 F M J L G K, .j35 F M J I J K,
  .j35 F M L I J K, .j35 F O I G K L, .j35 F O I J K L, .j35 F O L J K L, .j44 F Q I J G M, .j44 F Q I L G J, .j44 F Q I L G K, .j44 F Q I L G M,
  .j44 F Q I L J M, .j44 F Q I O G J, .j44 F Q I O G K, .j44 F Q I O G M, .j44 F Q I O J M, .j44 F Q I O K L, .j44 F Q J K G K, .j44 F Q J K G M,
  .j44 F Q J L G K, .j44 F Q J L G M, .j44 F Q J M G J, .j44 F Q J M G K, .j44 F Q J M G M, .j44 F Q J O G M, .j44 F Q L O G M, .j35 F Q L I J K
]
private def spA61 : List (OrigSpec) := [
  .j35 F Q O I J K, .j44 F R I K G Q, .j44 F R I K J M, .j44 F R I K J Q, .j44 F R I K M Q, .j44 F R I L G K, .j44 F R I L G M, .j44 F R I L G Q,
  .j44 F R I L J K, .j44 F R I L J M, .j44 F R I L M Q, .j44 F R I O G K, .j44 F R I O G M, .j44 F R I O G Q, .j44 F R I O J K, .j44 F R I O J M,
  .j44 F R I O J Q, .j44 F R I O K M, .j44 F R I O K Q, .j44 F R I O M Q, .j44 F R J K G Q, .j44 F R J K M Q, .j44 F R J L G K, .j44 F R J L G Q,
  .j44 F R J L M Q, .j44 F R J M G Q, .j44 F R K L G Q, .j44 F R K M G Q, .j44 F R L O G J, .j44 F R L O G K, .j44 F R L O J K, .j44 F R L O J Q
]
private def spA62 : List (OrigSpec) := [
  .j35 F R I J K Q, .j35 F R K I J Q, .j35 F R O G J M, .j35 F R O G L Q, .j35 F R O G M Q, .j35 F R O I J K, .j35 F R O I J M, .j35 F R O I J Q,
  .j35 F R O I L Q, .j35 F R O I M Q, .j35 F R O J K M, .j35 F R O J M Q, .j35 F R O K M Q, .j35 F R O L M Q, .j44 F S L R J M, .j44 F S L R K M,
  .j35 F S O I K R, .j35 F S R L M Q, .j35 F T I J L O, .j35 F T O I L O, .j35 F T O I L R, .j35 F T O I Q R, .j35 F T O L R S, .j35 F T R I L O,
  .j35 F T R O R S, .j44 G Q I L K M, .j44 G Q I O K M, .j44 G R I L K Q, .j44 G R I L M Q, .j44 G R I O J M, .j44 G R I O J Q, .j44 G R I O K M
]
private def spA63 : List (OrigSpec) := [
  .j44 G R I O K Q, .j44 G R I O M Q, .j44 G R J K M Q, .j44 G R J L M Q, .j44 G R J M M Q, .j44 G R K L M Q, .j44 G R K M M Q, .j44 G T I O R S,
  .j44 G T K L Q R, .j44 G T K L R S, .j44 G T L O Q R, .j44 G T L O R S, .j35 G T I J L O, .j35 I O J J K L, .j35 I O L J K L, .j35 I O L J K M,
  .j35 I Q L J K M, .j35 I Q O J K L, .j35 I Q O J K M, .j44 I R L M J K, .j44 I R L O J K, .j44 I R L O J Q, .j35 I R L J K Q, .j35 I R L J M Q,
  .j35 I R L K M Q, .j35 I R O J K L, .j35 I R O J K M, .j35 I R O J K Q, .j35 I R O J L M, .j35 I R O J L Q, .j35 I R O J M Q, .j35 I R O J O Q
]
private def spA64 : List (OrigSpec) := [
  .j35 I R O K M Q, .j44 I S Q R J K, .j35 I S O J K M, .j35 I S O J K O, .j35 I S O J K R, .j35 I S O J L R, .j35 I S O J M R, .j35 I S O K M R,
  .j35 I T L J Q R, .j35 I T L K R S, .j35 I T O J K L, .j35 I T O J L R, .j35 I T O J Q R, .j35 I T O K R S, .j35 I T O L Q R, .j35 I T O L R S,
  .j44 J R L O K M, .j44 J R L O M Q, .j44 J S L O K R, .j44 J T L O Q R, .j44 K R L O M Q, .j44 K R L O O Q, .j44 K S L O M R, .j44 K S L R M Q,
  .j44 K T L O M S, .j44 K T L O Q R, .j44 K T L O R S, .j44 K T L R Q S, .j44 K T L R R S, .j44 K T O S M Q, .j44 K T Q R M S, .j44 K T Q R R S
]
private def spA65 : List (OrigSpec) := [
  .j44 K T R S M Q, .j44 L T O S M Q, .j44 L T O S M R, .j44 L T Q R R S, .j35 L T O M Q R, .j35 L T O M Q S, .j35 L T O M R S, .j44 M T Q R R S
]

private def origSpecsA : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spA0) (.leaf spA1)) (.node (.leaf spA2) (.leaf spA3))) (.node (.node (.leaf spA4) (.leaf spA5)) (.node (.leaf spA6) (.leaf spA7)))) (.node (.node (.node (.leaf spA8) (.leaf spA9)) (.node (.leaf spA10) (.leaf spA11))) (.node (.node (.leaf spA12) (.leaf spA13)) (.node (.leaf spA14) (.leaf spA15))))) (.node (.node (.node (.node (.leaf spA16) (.leaf spA17)) (.node (.leaf spA18) (.leaf spA19))) (.node (.node (.leaf spA20) (.leaf spA21)) (.node (.leaf spA22) (.leaf spA23)))) (.node (.node (.node (.leaf spA24) (.leaf spA25)) (.node (.leaf spA26) (.leaf spA27))) (.node (.node (.leaf spA28) (.leaf spA29)) (.node (.leaf spA30) (.node (.leaf spA31) (.leaf spA32))))))) (.node (.node (.node (.node (.node (.leaf spA33) (.leaf spA34)) (.node (.leaf spA35) (.leaf spA36))) (.node (.node (.leaf spA37) (.leaf spA38)) (.node (.leaf spA39) (.leaf spA40)))) (.node (.node (.node (.leaf spA41) (.leaf spA42)) (.node (.leaf spA43) (.leaf spA44))) (.node (.node (.leaf spA45) (.leaf spA46)) (.node (.leaf spA47) (.leaf spA48))))) (.node (.node (.node (.node (.leaf spA49) (.leaf spA50)) (.node (.leaf spA51) (.leaf spA52))) (.node (.node (.leaf spA53) (.leaf spA54)) (.node (.leaf spA55) (.leaf spA56)))) (.node (.node (.node (.leaf spA57) (.leaf spA58)) (.node (.leaf spA59) (.leaf spA60))) (.node (.node (.leaf spA61) (.leaf spA62)) (.node (.leaf spA63) (.node (.leaf spA64) (.leaf spA65)))))))

private def rsA0 : List (List Lit × List Cid) := [
  ([B4,B8,Y4,B6,D8,A3,A2],[a2,a6,a8,a5,a1,a3,b6,g1,h1,h3,d O I,d O D,h K L,w5,o5,h A G,g T I,w6]), ([B8,A2,D8,O3,B9,A3,A6,B6,Y4],[a0,a2,a8,a5,a1,a3,i E G,g6,d M D,j2,h1,e2,b3,d O F,a S K,b S A,e B B,h K M,x4,e T E,f E I,f G G,d O L,v3,l7,y8,g F M,f E G,g F K,c J T,c I Q,w6,f B E,f G J,j7,g4,c D K,h L O]),
  ([E3,D1,B6,O3,B9,A7,A6,A3,A2],[a0,a7,a2,a6,a8,a4,a3,g6,b6,b3,c0,e B B,h K G,h K M,d7,f G G,d6,d O L,d2,c M T,c O D,g F M,e T E,x4,c J T,h L O,f B E,g4]), ([A2,A3,A6,B6,B9,O3,A7,D8,N A L M],[a0,a2,a6,a8,a4,a1,a3,a B B,d G F,f I T,b6,b3,b O B,f G S,c0,q9,c Q Q,c Q R,q3,i E I,f I S,i E J,g1,j3,d O I,f E L,w7,e B L,f B E,e7,g4,d M S,h K K,c M T,h L T]),
  ([W7,B0,N K M Q,B6,B4,Y5,D1,A3,D4,K9,A6],[a0,a7,a8,a4,a1,d G Q,f B E,j8,n1,h O T,j3,d B F,d I J,c Q M,f O G,u1,c O K,f F G,h A E,d S L,c S K,f Q R]), ([B5,B4,V3,A1,D1,B7,B6,Y5,A3,A6,Q5,A8],[a0,a7,a2,a6,a8,a5,a4,a1,c G F,b Q Q,j8,b6,c T O,d A E,g1,v3,e7,b O B,e0,c0,h3,q9,h L A,c7,q3,c T E,d D B,h T B,l7,e E Q,f O I,a K S,f5,e F K,i E L,g4,b L R,h E E,h L T,u2,c D D,c M T,l8,d S T,f D S,f I D,d S L,d B I,f Q S,h R T,o5]),
  ([B4,D1,B7,A7,A6,A3,B6,V3,A1,Y5,Q5,A8],[a0,a7,a2,a8,a5,a4,a1,a3,b Q Q,i E M,j8,c T O,g1,c T L,h1,a Q K,b A A,e0,q9,e J Q,f A O,c S O,c7,q3,c B E,f M E,f M T,g T R,e E Q,d S F,w5,c Q M,h G Q,f R O,g T O,f B E,c T E,g4,v4,g K L,l8]), ([F1,V4,B6,A7,B1,G9,E4],[a8,a1,a3,g T O,h L A,b3,a J D,x4,c K F]),
  ([D1,B7,G9,A6,B6,A1,O3,V3,A3,Y5,Q5,A8],[a0,a7,a2,a6,a8,a5,a1,a3,b Q Q,j8,b6,c T O,d A E,c T M,h1,e0,h3,b S A,c7,g6,t0,i E O,a M S,y9,e B B,m8,e J B,e T E,c Q T,a M J,a E F,j7,z0,w5,f5,d R T,f M O,i E Q,z1,c T E,f R M,f M Q,l8,g L S,g4,f B E,c F I,c M J,g T R,l7,a J D,x4,c K F]), ([E3,B1,D4,I4,B7,A1,A6,G5,B6],[a0,a7,a2,a6,a8,a4,a M S,b6,c T O,a M T,c0,e J B,j7,d7,f M Q,f5,d2,l8,f M O,e T E,c S B,g L S,f B E,g4]),
  ([L2,A1,Y5,N K M Q,M7,A3,B8,I4,B7,A6,B6,D8],[a0,a7,a2,a8,a5,a4,a1,a3,b L A,c T E,d D B,w6,d K O,j8,c T O,c7,c T L,g2,h9,a S O,f O I,v5,q9,e T I,e S A,q3,h A Q,b J A,e Q T,i E S,g1,g T J,n8,e E Q,d F M,b G B,c R G,h A I,d G E,f O J,c O S,h G L,b T M,h S R,g K D,l9]), ([A3,B6,A6,O3,Y5,A8,G9,Q5,E9,N A L M],[a0,a7,a2,a6,a8,a5,a4,a1,a3,b Q Q,j8,b6,u6,h1,g2,b3,e0,h3,b J S,q9,c7,q3,f I T,g6,t0,i E K,h2,e G G,i E R,a S K,e D J,e Q T,x4,h S S,l7,i E T,c O E,b K R,g G S,h A M,c T A,c R B,f B E,l9,b J D,g G R,b T M,e F G,f M D,h T L,e J B,d I A,h A D,h A E,h A G,z1,c B T,w5,f Q Q,f D T,d S L]),
  ([A1,P E K M,B6,E9,A4],[a8,a1,a3,h2,e8,b3,g G M,e G G]), ([F1,F7,Y6,B6,M8,Y7,G9,B4],[a0,a8,a5,a1,a3,n1,w8,h A G,c G B,h1,g2,t0,z2,a D R,f E E,c E B,c A I,g G D,f M A,a G M,d A E,o6,h L A,e O I]),
  ([J6,K2,U5,B6,E9,A5,F8,A7,D8,Y6,G9,B4,A2,A6],[a0,a7,a2,a8,a1,j8,d M D,n1,e0,a R O,l5,e A B,b M A,a R M,d R B,i F D,d D B,w6,f M J,g D K,t1,c A L,e O I,e7,m0,f E D,c K B]), ([L2,A2,V3,B6,G6,M7,E9,A5,F8,A7,B7,D8],[a8,a1,c G E,d D B,w6,c T O,b O B,g D K,g E K,t1,e O I,d K K,d A J,m0,g G O,c I J,u7,f G T,h R T,c S E])
]
private def rsA1 : List (List Lit × List Cid) := [
  ([N K Q R,B6,V3,E9,G9,B4,A6,A4,A8],[a0,a2,a6,a8,a5,a4,a1,a3,b R K,d E R,l9,g4,b6,n1,d D R,j2,h1,g2,b R M,d J T,h3,q9,f A S,b E B,b J D,b M A,g7,t0,q3,i F B,h A E,h A I,f B J,c G K,i7,e L S,i F E,h S S,i F F,b K R,g G S,y8,d Q L,f E M,h T L,e B L,d I A,h L A,l7,g E I,c R B,q4,d O T,g G Q,c I Q]), ([B7,A2,V3,W7,N K M Q,L0,A4,B6,B4,A7],[a0,a7,a8,a5,a1,j8,c T O,l2,c T A,c7,d I J,v5,m1,f I A,g I A,c J I,c J T,u2,f G L,d F M,e B L,g T J,l7,c G G,b I M,c S B,g E J,b I L,f G T,d B L,c I T,g G R]),
  ([A2,L0,B6,E9,B4,G9,M7,V3,W7,N K M Q,A4],[a0,a7,a8,a5,a1,j8,n1,l2,o7,c7,v5,m1,j3,t0,w7,i F I,a R O,l5,e A B,a R M,a G S,i0,f F T,d R B,c J T,c L T,g G F,g T J,a G M,z3,o6,m2,e O I,d B F,l7]), ([I5,A6,A0],[a0,a7,b2,a2,a6,a8,a5,a1,a3,b S R,b S K,b6,b J L,c2,b3,b S L,h3,e D G,e K Q,e Q R,e T J,f A Q,i E D,j8,d L B,e0,d J E,c7,b M Q,f I T,f S I,g I M,g6,t0,f B J,f B K,i F A,d3,e M F,i F G,f B E,l2,t2,o7,m1,b L B,i F J,b T A,l6,h2,t1,g D K,e G G,d A G,e O I,g E L,m0,d D E]),
  ([A4,B7,A1,B6,D6],[a0,a7,a2,a6,a8,a5,a4,a1,a3,a B D,l6,b T E,e8,o8,c8,j8,b6,c T O,h1,g G K,g E M,g G M,v5,c0,h3,q9,c A M,d E Q,g E L,d7,q3,e4,d2,e I R,i5,d E E,i A M,h S Q,g E K,e0,n9,o5,d E S,f E R,g M I,e G O]), ([F8,E4,A3,B6],[a0,a7,a8,w9,f O I,c8,d K K,e K J]),
  ([A5,Y8,G5,B6,A3,A9,J3],[a0,a7,a2,a6,a8,a4,a1,a3,e D M,f D S,c8,b6,e2,b3,d S I,h3,i A L,d S L,f O G,f Q S,d B I,o5,h R T]), ([B4,A9,B1,G8,G5,A3,B6,G1,B3,A1,L3,P F M Q],[a0,a7,a2,a6,a8,a4,a1,c8,j8,b6,n1,g1,v5,c0,h3,q9,q3,e E Q,h E D,h E F,a M L,c D E,a L T,a M K,b T O,m9,e F K,i F O,h M A,x0,g T I,g T J,o5,c R D,e K J,f O J]),
  ([B5,G5,B6,A1,G1,B7,P F M Q,A6,B1,G8,A3,L3],[a0,a7,b2,a2,a6,a8,a4,a1,c8,b E S,b6,c T O,v3,e7,c0,h3,i F Q,d7,a M S,e J B,d2,c Q T,e T E,g L Q,g L T,v6,b T O,m9,f M D,f M Q,c D L,e S R,f D F,o5,d R T,x5]), ([E8,B7,A6,A1,B6,A3],[a0,a7,a2,a6,a8,a5,a4,a1,a3,c8,j8,b6,c T O,w8,h4,i5,q5,c7,j2,c0,h3,b K I,i F M,e0,d7,x6,f3,d2,i F R,a Q K,e J Q,x4,f A G,c S M,g L R,g L T,h9,m9,f L T,v4,e I M,f A B,f A F,g T G,o5,c Q F,h D J,f Q K,c D E,d S F,f D I]),
  ([B7,B6,A1,A6,D6],[a0,a7,a2,a6,a8,a4,a1,a3,i F L,g E S,b6,c T O,c T L,j2,i F S,c0,q9,g7,e4,d9,q3,j9,e1,u2,e D F,e K O,e T I,f A O,f B J,l8,f S I,g6,t0,e F T,i F A,h S S,h S M,c T E,d D B,i E T,f M Q,v4,f O I,e J B,e J Q,h A I,e7,m0,c D D,c M T,i F O]), ([A3,P D E O,S7,B6,F7],[a8,a4,a3,e F D,a F L,b3,c L G,n2]),
  ([A9,D1,G1,L9,A1,F7],[a0,a7,f D B,e R G,c E K,h L L]), ([B6,A1,A6,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i F K,c8,j8,b6,h1,g2,b3,i F T,c0,h3,i D D,e A B,e G G,d7,d K B,a B I,h2,f D D,f D E,d2,e Q I,g E D,g E G,g J F,c E T,c F K,e Q M,o5,i G A,b T A,b T D,e L A,e M B,e M F,h A G,h D L,f6,h9,e Q K,c B M,f T A,e I A,g S Q,d D M,i B S,f3,i G B,a T T,d A R,d B M,e O E,e F R,b T K]),
  ([F7,F9,I8,F8,A6,E2,A1],[a0,a7,a2,a6,a8,a5,a1,a3,h2,b6,h1,c2,b3,o0,f D D,i E B,i D I,e1,d K E,g4,h S I,g O F,n9,e G T,h D M,f S M]), ([D9,F8,A6,A1,E2,V5,I8,I4],[a0,a7,a2,a6,a8,a5,a4,a1,a3,a T L,b6,e7,h1,c2,b3,c0,b E T,a S K,i E B,d7,d A E,d E S,e1,d2,d9,e T M,f A G,v7,i5,g3,i G E,b F D,z4,e G B,e G K,g L F,g M S,h9,f A F,g D K,u8,f5,b T L,g O A,e O O,g4,i D I])
]
private def rsA2 : List (List Lit × List Cid) := [
  ([E5,V5,A1,A6,E2,A5,A9,F8],[a0,a7,a2,a6,a5,a4,a1,a3,e G B,b6,c2,c0,i E B,d E S,f3,e1,g L F,g M E,d9,a I E,w8,i5,q5,e G T,b K I,t1,g O D,d A F,h9,i B L,e L G,h L T,h M A,h O R,g4,c E K,g K R,f B E,i D I,g M G,e O O,e G L,v7,f E Q]), ([A4,E2,A6,A1],[a0,a7,a2,a6,a4,a B D,b T A,l6,b T D,o8,b6,e M B,c0,z0,d7,i G F,d2,i G G,c A B,i G E,e Q M]),
  ([F8,E2,A6,A3],[a0,a7,a2,a6,a5,a4,a1,a3,c8,b6,j2,c2,o1,c0,a M D,i E B,e E K,e1,d9,i5,e E F,f O I,h9,e K G,e K K,i D I,b M S,d D Q]), ([A5,I6,E8,A3,A9],[a0,a7,e D L,e K G,h L J,f O G,v7]),
  ([L9,E9,A9,E2,A1,A6],[a0,a7,b2,a2,a5,a4,a1,a3,i G I,b M S,b M T,e R G,b J Q,u6,c2,d L T,o7,b J R,b J S,i E B,i D I,b R L,x6,f3,e K G,t3,e4,g L I,b L Q,g L J,h L L,c L B,h D I,i G K,b T O,m9,x0,f O J,g A F,f O K,c R D,c R F,n3,c A J,e R D,h T J,h T G,h B G,i B J,d R R]), ([J7,I0,B8,A1,I6,E2,A6,E7],[a0,a7,a2,a6,a5,a4,a1,a3,i G I,e K G,b6,b F F,u6,c2,i G J,c0,b J S,i E B,h E A,x6,d G E,h G L,h T J,g K E,h B G,b T O,c R F,f O J]),
  ([E0,F0,D3,I6,E8,I9,A1,A3],[a0,a7,a5,a1,e E Q,o0,t3,h T O,q5,g1,a M M,j7,c Q L,f5,c D L,e J G,f M O,f E T,x7]), ([B8,D3,I6,E2,A6,E7,A1,L0],[a0,a7,a9,a2,a5,a4,a1,a3,b T A,d M B,l2,t2,c2,i G J,m1,a S O,i E B,c O S,e R Q,b R L,f3,c S B,e4,h M F,i G O,h B I,i G M,d F L]),
  ([L0,I6,A9,A1,E7,E2,A6,K5],[a7,b2,a2,a6,a5,a4,a1,a3,b T A,b6,l2,c T A,c2,i G J,c0,b J O,h9,i E B,z4,i B L,f3,e R O,i G Q,a K S,x0,f5,h M A,h M F,e F K,e I F,e R Q,g K Q,f M M,m9]), ([D3,F2,W8,K2,G5,A1,E1,B0,A9],[e F K,e I F,g K O,f M M,l8]),
  ([D1,K2,A6,K5,G1,A1,A9,I6,E8,E7,L3],[a0,a7,a2,a6,a5,a4,a3,c M T,a K S,c8,b O T,b Q B,h T O,b6,w8,h4,f5,b Q A,c0,b K S,h L T,d7,c O T,d2,e S J,f B G,g3,h M G,z4,e F M,e R O,c S A,e R Q,i G S,i B L,i B O,h9,h L O,g K M,u8]), ([I6,E7,A6,A1,A9,K5,E2],[a0,a7,a2,a6,a5,a4,a1,a3,b T A,i G R,b Q B,b6,u6,c2,i G J,f B E,b Q A,c0,b J S,i E B,w5,g4,d7,c O T,f3,e1,b L L,d2,d9,e S J,w8,q5,i G T,b K I,a S O,e R A,e R D,c O R,e R Q,b K T,b F R,h B I,c S A,h9,i G O,i B L]),
  ([L1,N D I Q,W8,G5,A1,B1,A6,K5],[a0,a7,a2,a8,a4,a3,i B L,c T S,b3,h9,b O R,g K M,g M T,d7,f5,d2,u8,i B O,h L M]), ([P G J Q,F9,W8,G5,B0,B1],[a8,a3,g K M,h L M,b3,u8]),
  ([N K Q R,B0,D3,A1,A6,A9,K5,E2],[a0,a7,a2,a6,a5,a4,a1,a3,i G I,c8,l9,g4,b6,u6,c2,i G J,c0,b J S,i E B,d7,c O T,e1,d2,d9,e S J,f B G,w8,h4,q5,g3,b K I,z4,c O R,e R O,h E E,e E Q,g1,e T E,i I D,h9,e K K,i D A,f O J,c R D,h L T,h M G,i G S,e F M,e S A,c S A,b I K]), ([W7,K5,A1,E2,A6,A9],[a0,a7,i D I,i G I,f B E,e K G,i I A,e D L,f O G,h L J,d B F])
]
private def rsA3 : List (List Lit × List Cid) := [
  ([E5,A9,A1,A6,E2],[a0,a7,a2,a6,a5,a4,a1,a3,i G I,e G B,b6,u6,c2,i G J,i G L,c0,b J S,i E B,i I F,d7,c O T,e1,g4,d2,d9,e S J,w8,h4,q5,g3,b K I,z4,c O R,e G K,e R O,h E E,i I B,e E Q,i I E,a O E,f5,j7,g M O,e T B,h9]), ([P D I J,A3,A6,E2],[a0,a7,a2,a5,o0,e Q D,g E D,i D I,d2,a G A,d K E,e G R,g O B]),
  ([A7,K2,A6,E5,U6,G8,A3,P F O T,N A F I,G5,D9],[a0,a7,a2,a6,a8,a4,a1,a3,f G Q,c O D,b6,c F Q,b3,c E D,x8,c0,h D D,d7,e K E,d2,f T S,f A G,g L S]), ([N K Q R,P A G J,G5,A0,A6,E5,U6,G8,A3,D9,M2],[a0,a7,a2,a6,a8,a4,a1,a3,g4,d L T,d M B,b6,b O R,e7,b3,h B Q,b M S,d7,e B O,h S D,d2,i I J,f A G,f A F,h M R,h9,e K E,g L R,f T S]),
  ([A1,A6,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,i G D,b6,u6,h1,c2,b3,i G I,c0,b J S,i E B,i G J,i I I,d7,f3,e1,c O T,h2,d2,d9,i I G,e S J,w8,c G D,h4,a S K,e7,g3,b K I,a K S,z4,c O R,f5,i I K,u8,e S I,f B E,i D I,a Q F,b K K,e T O,c S A,h9,c O D,c R K,e J T,i B G,i B L,b I A,b I E,x8,h B B,c Q L,h E I,f M T,c D E,d S E,f F D]), ([K5,W7,A3,A2,A6,D9],[a0,a7,a2,a8,a5,a1,a3,f B E,e7,b3,l2,h9,e D D,f A F,f G S,c O D,c Q M,d M T,d6,h B B,i D I,e B L,h K G,f E L,g1]),
  ([W7,A3,D9,A2,A6],[a0,a7,a8,a5,a4,a3,i I M,d B D,f4,b3,d A S,b R B,x1,e B J,e T O,d K D,f E L,i D I,c Q F,g T G,h B M,e A Q,d O K,f D R,g E D,c J L]), ([B6,A3,D9,A2,A6],[a0,a7,a2,a6,a8,a5,a4,a1,a3,i I O,c8,b6,e7,j2,b3,d K E,c0,h3,e B L,d7,f E L,f E M,d2,g1,y8,h K G,d6,c O D,f A B,h M Q,o5,e S E,g D O]),
  ([A3,D9,A6,A0],[a0,a7,a2,a6,a5,a4,a1,a3,i I L,b6,e7,u6,f0,h1,c2,i I O,i I Q,c0,b J S,d O D,d K E,g4,i E B,d7,c O T,e1,b L L,d2,d9,e S J,f A G,c G D,h4,g3,h S I,z4,c O R,h D M,i I K,d O F,a G Q,c J G,g K G,h K I,d6,c O D,g D Q,h M Q,e S E]), ([O6,E2,F9,A6,A4],[a0,a7,b2,a2,a6,a8,a5,a1,a3,e R G,e T O,d M A,b6,b J L,c2,b3,c G I,i D I,i E B,d J F,d K E,e1,b M S,h M Q,h M R,e T T,f A F,e L O,e O T,i5,h9,g T G,h D L,d3,g J K]),
  ([P F I Q,V6,A2,A7,M2,A6],[e O M,h S D,o6,d Q I]), ([E3,P F J Q,E4,A6,G8,K2,D9,A2,A7,S7,I3],[a0,a7,a2,a6,a8,a4,a1,a3,a M S,b6,e7,f0,b3,c0,l5,g J K,d7,a G Q,d2,c J G,e M G,b K B,z4,i I T,g K O,h B O,h B Q,d T L,h9,n9,e O R,f F S]),
  ([N K Q R,O4,A6,A4,A2,D9,A7],[a0,a7,a2,a6,a5,a4,a1,a3,a T R,l9,g4,b6,e7,a T O,c0,b E T,d3,d7,d9,d2,w8,v7,i5,e T M,f A G,b K I,b I K,g3,z4,e M K,b D F,c I G,i J A,h D L,h D M,h9,i7,c K R,e O R,g D K,f M G,b1]), ([B4,G7,E8,D2,I6,A7,A4,W9,F9,G1],[a0,a7,a5,h D R,h D O,h T O,i5,c I D,c G R,e M L,g D K,c L I,d T L,u8,f F Q,f M G,c A M]),
  ([E2,A4,D9,A2,A6],[a0,a7,a2,a6,a8,a5,a4,a1,a3,b6,f4,e7,h1,c2,b3,c0,b R B,b E T,a S K,i E B,d7,d K D,f3,d M D,e1,d2,d9,e T M,f A G,i5,g3,h S I,i I S,z4,d A F,a T R,d A S,i J B,a T O,v7,e T L,i D I,d3,b K K,b Q A,e O O,o0,h9,i J D,i B L,b B M,d T E,g J K,g J S,i I T,d Q S,h B R,h B S,f M J,c D J,c A M,e M L,d R S,c L I]), ([L3,E9,B4,A2,B6,V3,A4,A6,F9],[a0,a7,a2,a8,a1,i7,c G R,j8,d D R,h D M,h D O,g4,f3,f B E,f A O,e0,i F J])
]
private def rsA4 : List (List Lit × List Cid) := [
  ([A7,A4,A6,B6,B4,G2,A2,F9,N A F I],[a0,a2,a5,a1,t4,a E R,d D R,a Q G,a E Q,i J F,g D K,i5,t2,h T R,f B E,e1,f A O,i F G]), ([B9,O6,A6],[a0,a2,a1,a3,e T T,t0,c2,e1,f A O]),
  ([D9,A6,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,i I L,i I R,c8,b6,d B D,e7,h1,b3,c G I,i J E,c0,h3,x1,e B L,e O I,j8,d7,e L M,d2,g T G,f A G,d3,e M F,h5,i J G,f A B,i J I,o5,i5,c7,e0,f3,h D O,c G R,g E E,d Q F,d T O,f L S,f D M,c A M]), ([B8,B6,A5,B1],[a0,a7,a8,e L A,t1,c8,d K K,e Q I]),
  ([P D I J,B6,U7,A2,E4,A9,D5],[a0,a7,a8,a4,a3,u9,c8,d T S,b3,c J R,e Q I,f E D,a R M,d K K,c A M,d R B,f O S]), ([J6,D5,A9,U7,E4,B6,A2],[a8,a3,i J L,b3,l5,e A B,f M J,f E D,c A M]),
  ([B6,I9,B3,A2,E4,F8,A9,U7,G8,A5,B1],[a0,a7,a2,a6,a8,a4,a1,a3,i J K,c8,j8,b6,e2,c K D,d A F,v5,h3,i A L,i J M,g E K,g E Q,o5,c I K,e D B,u7,f G T,h R T,c S E]), ([B0,I6,E8,A2,B3],[a0,a7,f8,e B T,h L J,f G T,c S A]),
  ([D1,E2,A6,A2,F8,F9,S8,I9,E8,B3,B5],[a0,a7,a2,a5,c K D,d G L,b O T,w8,b K I,b K S,d A F,d A I,h L O,g4,i D I,o0,i J Q,c I K,o9,e O D,e O O,v7,m2,l5,g L L,d D L,h T G,h T J,i B J,g J T,d Q S]), ([F9,G1,B4,A2,E8,A9,A6,W9,A4,P F M Q],[a0,a7,a2,a8,a5,v0,h D O,h D K,c8,n1,w8,i5,q5,a L E,c G R,c G M,o1,b K I,h D L,e L E,b B S,h9,v6,h L R,i J O,i J R,t1,o0,e Q K,i D I,b M S,d D Q]),
  ([N M Q R,B4,A2,A6,A9,A4,E8],[a0,a7,a2,a6,a8,a5,a4,a1,c I A,c8,b O T,x6,f3,d M D,b6,w8,h4,i5,q5,b D B,a L E,i J S,c0,h3,b K I,b K S,b D A,d7,m3,d2,e D E,e M R,e Q M,i B O,a F A,b E E,a R I,c J O,f I A,c I I,d Q S,c J G,a O B,g M F,h E D,h E F,g4,c G M,c G R,e L G,t1,g M D,h M A,d A I,d D L,i J O,h T J,i D I,g J T,i J Q,c I K]), ([A8,O4,A6],[a0,a7,a8,a1,a3,e0,c2,j8,i E B]),
  ([B6,G8,A4,A2,G1,F9,E3,A9],[a0,a7,a8,a1,a3,j8,g2,b3,v5,b D E,e J B,e M F,x4,n2,a I O,f L R,t5,v6,a F D,c L S,x9,c I K,u3,g D T,q6]), ([P D I J,B8,B1,A6,K5],[a0,a7,a2,e Q K,e Q D,g E D,h9,d2,h E Q,e M R]),
  ([I9,B8,G3,K2,A6,G8,E9,B1,A2,F9,O7,F3],[a2,a8,a3,b F O,c I K,d M A,b3,c I S,g L O,l5,i0,c L S,g D T,h E R,e M R]), ([B8,F3,A6,G1,F9,G3,K2,G8,B1,A2,O7,B3,K5],[a2,a6,a8,a3,i K D,b6,b3,i K E,h F A,v6,e M T,g I T])
]
private def rsA5 : List (List Lit × List Cid) := [
  ([D1,K2,F9,A9,G8,A4],[a8,a3,d A F,c G G,b3,h L O,e L E]), ([L6,G1,A6,F9,G8,B1,A2,A4,A9,E2],[a0,a2,a5,d L E,i D I,i I S,l9,d K E,g4,b M T,i K G,i K D,t1,a F I,o6,i K F]),
  ([B8,I6,P F M Q,Y9,A6,E8,N B F G,A4,N E I Q,G1],[a0,a7,b2,a5,a I I,h E O,b Q B,t3,j8,c L Q,c L R,c7,a I J,x9,b Q A,i G I,a S M,a S S,i K A,a B M,e R Q,i J T,c M I,b B M,f F M,d R S,e M L,c L I]), ([O4,A4,A2,A9,A6],[a0,a7,a2,a6,a8,a5,a4,a3,i K A,b6,b3,x6,f3,d M D,c0,d7,d9,d2,w8,q5,i J T,b K I,e T E,b K B,i K B,z4,i K I,o0,t3,d3,a L E,a M T,d T E,e M K,i J Q,a M S,l5,i0,i K J,u1,e L E,v6,h L R,c I K,i J R,a K Q]),
  ([A4,A2,A6,D6,A9],[a0,a2,a8,a5,a4,a1,a3,i K K,h1,c2,b3,c7,e1,e4,e D F,e Q Q,e T I,f A O,i E B,j9,f I T,g I M,g6,q9,d3,q3,e M F,h A I,i F G,i7,f B E,e L S,i F J,h S S]), ([E8,G6],[a5,b K I,w8]),
  ([G6,A6,A2,A3,A7],[a0,a2,a6,a4,a1,a3,v8,b6,c2,g7,c0,d9,e1,e D F,e T I,f B J,i E B,i E K]), ([O8,B6,A2,A3,B8,B1,A6],[a0,a7,a2,a6,a8,a4,a1,a3,c8,b6,e2,c0,h3,i A L,d7,d2,e D E,e T E,a F A,g1,g T I,f G S,d O I,o5,c Q Q,h K L]),
  ([B4,B6,A3,A2,B8,B1],[a0,a7,a8,a4,a1,g T I,c8,g1,d D S,d K K,d O I,i A L,e D B,h K L,f G S,c Q Q]), ([B6,B8,A2,A3,B1,G1,A6,A9],[a0,a7,a2,a6,a8,a1,a3,i K R,i K Q,c8,b6,b3,d O F,h3,e B B,x4,h K M,v3,v6,d O L,f E G,c I K,j7,g D S,e S R,o5]),
  ([F3,I9,E2,A6,O9,B1,B2,N F K M,E9],[a0,a7,a2,c I K,c I S,j7,t3,e T B,i D I,g L G,l9]), ([S9,B0,A2,A7,O9,A6],[a0,a7,e T B,e A S,c R K,f E G]),
  ([B0,O9,A6,E6,E8,G8,J8,A2,A7,E2],[a7,a2,e S A,i L A,f M O,c S A,b I K,e R Q,l9,i D I]), ([P J L O,B2,B8,E2,A6,E9,E6,E8,G8,J8,A2,A7,N G L Q],[a2,a8,a5,a1,a3,a T R,d L M,q5,c7,h5,b3,e R A,i K A,i K K,e T E,b K T,x6,f3,h9,e S A,i L B,b I T,o6,b I I,i K T,h F A,v6,d O M,g I T]),
  ([E3,B8,G8,A2,A6,W8,E2,E9,E6,E8,A7,N G L Q,K6,J3],[a0,a7,a2,a8,a5,a4,a3,d L M,h4,q5,c7,f4,b3,b S D,e T E,i K A,b R B,x7,d T E,f3,d K D,i L D,b Q A,i D A,d L B,i D I,c T K,h9,l9,g4,g K M,i I D,i K F]), ([B8,E8,A2,A3,A6,A9],[a0,a7,a9,a2,a6,a5,a4,a1,a3,v8,a B B,e R G,b6,i5,q5,c7,b L G,a A T,c0,a S O,d O E,i K A,d7,c O R,c O T,f3,d2,a T A,i K S,e S J,i I I,g3,z4,e R O,i L E,g1,v9,h E B,l9,i D I,e B T,h B J,f G S,c Q L])
]
private def rsA6 : List (List Lit × List Cid) := [
  ([N E O T,B2,G5,K5,A6,M2,A9,D2],[a2,h K Q,h K O,g K F,i B G,h9]), ([A6,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,i F K,i I L,i J J,b6,u6,h1,b3,e R G,i K L,c0,b J S,a B B,d M S,d O D,i K O,d7,c O T,j9,d2,e4,e S J,h4,c7,i L F,g3,i K A,x0,z4,f3,e R O,h L L,h M A,b A F,b A E,v9,g1,x7,e T E,v6,e A J,x4,i L G,f D A,d O R,c J G,g I T,o6,g K M,g K O,h9,g4,i L B,i D I,f G F,g J G,c J S]),
  ([I6,E8,A2,A3,A0,F2,K0,E3,A7,B0,M4],[a0,a7,a5,a1,a3,v7,a B F,i J Q,c8,h B B,h T O,h L K,v3,o1,d M T,d Q F,d S E,c O D,a T S,e A J,e R I,f G F,t6,c J S,g J G,h6,d O R,h I M,h K O,y0,i B I,e S F,j4,g O O]), ([A9,F6,A2,B0,A0,E8,F2,E0],[a0,b0,a8,a4,a1,a3,v7,b A D,i A B,h O O,h Q O,e S G,f8,d Q F,v3,b A B,e A J,f G F,c J S,g O O,g O R,e S F,f K M,y0,i8,h I M]),
  ([G8,A7,A2,A3,A0,B0,F2,E0,E2,E3,N D E J],[a0,b0,a8,a5,a4,a1,a3,a B B,a T O,a L L,q7,e2,b3,d0,x7,f6,j9,n4,e4,c L I,c S A,i L J,j5,j4,h O O,i L K,c O D,d M T,d6,h F K,h K J,e B S,a E T,f L F,f G L,g O J,c J S]), ([F1,D2,A2,A8,M0,O3,U8,E4],[a5,a1,a3,c Q S,g F K,g T O,j2,y8,e B R,f E M,a E S]),
  ([D9,D8,A2,A7,A3,A0,S1,D6,A8,M0,E4],[b0,a4,a1,a3,c O D,d B D,e7,c2,a L R,d M T,d O A,d6,h I F,h K J,i L M,f6,h F L,e B S,a E T,f L F,f G L,g O K,c K A]), ([A7,B0,A2,A0,F2,O9,B2,E2],[a0,a2,a6,b0,a8,a5,a4,a1,a3,a T O,b6,n5,g1,j2,c2,e2,b3,a M Q,c D G,d3,c Q E,c0,a M D,d0,n2,a A R,i L L,w5,d O K,x7,v8,a S O,n4,d9,e4,e1,b R S,f9,b R R,z5,j4,i L O,a I O,a T S,b A D,c K B,c K J,e S D,e S G,m0,h Q O,e A J,d Q F,f D A,f G F,y8,c K A,g G D,f6,g O Q,g O S,e S F,f K M,y0,i8,h I M]),
  ([L2,U0,A2,A3,V7,A0,V8,D6],[a6,b0,f6,w0,g O K,g I R,h K J,d6]), ([A8,A3,A2,N E F M,G5,M0,V7,A0,V8,D6,N B D J,P I J M],[a4,a1,a3,f9,c2,c K A,i L R,g E T,g F K,d O A,h I F]),
  ([O6,E2,A2,B2,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,e B J,e T O,e T R,n5,g1,u6,j2,e2,b3,j5,b R B,d J M,f E M,d0,n2,j4,d K D,b D G,y8,h R D,e B S,e S G,f L O,g8,t7,h A T,c D G,c F E,d3,f G G,f L L,f L F,i L S,e1,e T T,c J S,g D R,g O J,d6,h K J]), ([D9,E2,A0,F2,A2,B2],[a0,a2,a6,a8,a5,a4,a1,a3,a L F,i L T,b6,n5,d B D,g1,e7,j2,c2,e2,b3,a T O,o6,c O D,c0,a M D,d0,n2,x1,a M Q,c D G,d3,i L Q,w5,d T A,d O A,d O K,i L L,v8,d9,e1,n6,h I F,f6,i L M]),
  ([L2,V7,A0,A2,F2,B2,E2,U0,A8],[a7,a8,a5,a1,a3,i L T,i M A,e2,b3,a L G,d0,c O E,f6,n6,i L Q,o6,g I T,l7,a R S,c7,g J G,e0]), ([V7,U0,A0,F2,B2,E2,A2,A8],[a8,a5,a1,a3,i L T,i M A,i M B,g1,j2,c2,b3,a L G,w8,a T S,a M D,c O E,e S D,w5,l7,a S O,b G S,e A J,g I T,x1,f D A,o6,y8,d Q F,g G D]),
  ([B0,W8,A2,F9,A0,F2,E2,B2],[a2,a8,a5,a1,a3,i L T,i M A,j2,g2,b3,i L Q,a M D,d O T,h9,w5,c R B,a S O,h L M,i I D,e A J,y8,f D A]), ([U0,A8,A2,F2,E2,B2,A0],[a0,a7,b0,a8,a5,a4,a1,a3,i L T,i M A,i M D,n5,f4,g1,u6,j2,c2,e2,b3,a T O,a L G,e O A,a M D,b S A,d0,n2,c D G,d3,c Q E,c O E,h J Q,w5,h J L,d J O,a A R,a D L,d O K,d O R,f9,a S R,b O Q,x7,w1,h I Q,f M S,i M E,a G D,o6,y8,g F K,d K Q,f6,g O I,h K R,y0,f1,g S E,c7,l7])
]
private def rsA7 : List (List Lit × List Cid) := [
  ([A8,E2,A0,F2,B2,A2],[a4,a1,a3,i L T,i M F,e2,a T O,d0,a M Q,c Q E,d A B,a L L,f9,n6,c K A,i L Q,a G L]), ([O8,A3,A2,Q6,A0,E3],[a0,a7,a2,a6,b0,a4,a1,b6,c0,d7,d2,h J L,i8,h K S,f K O,d O S,c J O,g R B]),
  ([E2,A2,A0,F2,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i L I,i L T,i M A,i M G,c8,b6,n5,g1,b3,a T O,a L G,f3,d M D,e1,i E F,o1,c0,b A D,n2,a M Q,d3,c O G,d9,e S G,a L L,d O K,h M B,w8,v8,b J I,b F J,f6,i L L,a G L,o6,c J D,c J S,g E A,a Q O,h M T,i M I,v6,g I T,h6,d O R,h I M,h K O,y0,i B I,h K R,j4,g O G]), ([A7,F3,A0,A2,F2,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,o6,a T O,i M J,b6,n5,g1,b3,a L B,a L F,d3,j8,c0,e O I,c O E,c O G,b A D,l7,e S G,w8,c7,c J E,e0,d K O,h L R,h M B,i M I,a Q O]),
  ([A3,O6,A0,F7,A2,P E F T,J4],[a0,a7,a2,a6,b0,a8,a5,a1,a3,d6,d O K,b6,c J O,b3,g E D,g I Q,c J L,e S G,b J I,h R F,h M R,h9,l2]), ([F3,A2,A0,B2,F2],[a0,a7,a8,a4,a1,a3,i M J,i M K,n5,g1,h1,b3,a T Q,e J L,n2,h K G,a S K,d B D,a G F,x1,i M L,c G G,d3,e L M,g T G]),
  ([A4,M1,B6,B2,D1],[a0,a7,d3,c G G,g T G,e L M]), ([A2,F2,B2,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,i M J,i M M,c8,b6,n5,g1,j2,b3,c0,h3,a M D,n2,e B B,h K G,w5,f E G,f E I,a S O,v3,c R S,y8,x4,x1,i M O,d6,c O D,f A B,i M L,o5,f D R,g D O,e A Q]),
  ([P E F L,O6,B7,A1,D2,A0,B6],[a0,a7,a2,a6,b0,a8,a5,a1,a3,a Q K,e R G,e T O,e T Q,j2,c S O,d2,g5,e I M,e S G,f L T,h R G,l8,m9,u2,g L T,o2,f3,e T S,e0,c7]), ([O6,E7,J4,B6,A0,A1,J8,E4,B7,Q7],[a0,a7,a2,a6,a8,a5,a1,b G F,c8,c T O,h5,c T L,i M R,f A B,h S A,h S F,e B B,g D R,g T G,c T T,d K K,c A D,z0,c F E,g D O,f O R,d R T,h4,d R L,d R O,e T T,e1,f A E,h I F,c T E,f R K,h A S,d A A]),
  ([E7,B6,B0,V9,J4,A0,A1,J8,E4,B7,F2],[a2,a6,a4,a1,c T Q,a S R,c O F,c O I,b6,q9,i M S,c0,q3,c O D,x4,v3,e F K,h L S,h O R,h9]), ([E8,B7,F9,A1,I4,J8,L6],[a2,a8,a5,h4,c7,f M Q,e0,m9,f3,g L T]),
  ([B6,F2,A0,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i L I,i M Q,j8,b S Q,b S F,n5,g1,j2,c2,b3,b T D,b S O,d4,a M D,n2,e B B,e J B,e T D,t8,w5,e F D,a S O,g E D,a K S,h2,f5,e G G,c E G,i M T,a D I,a L B,a L R,v3,g T G,h S A,h S F,a E I,z0,c F E,d T B,d T D,d R T,h I E,i O A,g I A,h T R,c A D,e1,h I F,f9,f R K,d A A,h A S,c T E,f M Q,l8,g F L,g L S,o2,g4,h B D,d1,c F I]), ([J8,A5,A8,A3,J9,E4,J4,A0,U8,D8,Y8],[a0,a7,a6,b0,a1,a3,a F G,g T G,c2,a F E,z0,f M Q,c T E,g T O,h R M,d R K,e B S,h S G,h A S,f L J,d R O,d A A,h I F,f R K]),
  ([A5,J3,A0,S1,D6,B9,E4,E3,A3,J9,J4,Y8,M0],[a0,a2,a6,b0,a8,a4,a1,a3,a L R,g7,b6,c2,b3,c0,d9,e1,f9,i O D,x7,g A A,e K F,h R M,g T O,g T R,f6,c A R,h F L,g B K,f J G,q0]), ([U8,J9,E4,D8,J4,A8,Y8,A0,E3,E7,D2],[a0,a7,a6,b0,a8,a1,a3,a T S,c O L,g T G,j2,c2,b3,f L T,h R M,b J K,e B S,e I O,e K F,b J J,g A A,e I Q,z0,f M Q,h I F,f L J,c T E,f R K,h A S,d A A])
]
private def rsA8 : List (List Lit × List Cid) := [
  ([G4,G2,A8,P E I M,A9,I1],[h J M,h I O,c R R]), ([B7,B9,F2,A0,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,a M R,i M Q,i O B,g7,g E S,b6,c T O,e4,a R L,c E G,g1,c T L,c T M,g I A,j2,c R A,b T D,a M M,c0,a D J,d0,c A D,a M D,a L L,d9,b R S,c T R,j9,w5,a G L,e1,b R R,u2,a S O,a S R,f9,l8,c T G,c Q R,i O E,c M T,m0,h Q M,u8,i O F,g8,e S D,e S G,t0,c O D,x2,z3,f M M,x7,c T E,h Q T,d A B,f R G,f R Q,i O G,d S A,i8,f T G,f K S,c B E]),
  ([E7,B9,D6,F2,A1,B1,A0,E3,J6,D1,B0],[a0,a2,a6,b0,a8,a5,a4,a1,a3,a L M,c O E,c O G,a L A,b6,e4,u6,b3,a L L,l7,w5,c0,b R S,j9,d J O,g I Q,u8,d9,b R R,e S G,e1,j4,h R K,h R D,a Q G,c O D,h2,x2,f T E,z3,f7,x7,h I O,i O G,g F S,g F T,l8,c A D,f M M,f R G,c T E,d A B,h J E]), ([B9,F2,B2,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i M Q,i O B,i O I,g7,b6,g1,j2,c2,e2,b3,b T D,c0,a M D,d0,d9,w5,e1,a S O,a S R,f9,a K S,f5,i O J,a L B,c R S,x1,e D R,g T G,a M Q,c D G,a M O,c Q R,h2,f T S,e K F,h R M,g T O,f6,h F J,h F L,d T B,f J G,h S E,q0,y0,g A Q]),
  ([A8,F2,A0,B2],[a0,a7,b0,a8,a5,a4,a1,a3,i M Q,i O B,i O K,c8,f4,g1,j2,e2,b3,w8,b O T,v7,i5,c7,o1,a M D,d0,d B I,a S O,i6,e0,f6,b I F,a K S,c Q G,e B Q,t3,e T O,h L K,f5,b B L,e I T,h B A,c Q E,e F O,e B E,z0,e S G,f9,h R L,c F J,c G A,d K Q,c D S,f1,e T F,h O I,d T L,c R M,e R I,c K F,d R J,d R L,h F J,h S E]), ([U8,D9,M2,P E F O,B2,G1,A0,A1,K0,G5,J8],[a0,a7,a2,b0,a4,a1,a3,g T G,e S G,b O R,e7,a M Q,z0,c L A,f M Q,d7,a M O,h R E,m9,d2,h2,c K F,g K I,h R G,d R L,f J F,h F G,g L T,q0,h S E,g A Q,y0]),
  ([O6,F4,A0,E2],[a0,a7,a5,h R D,e T O,j4,j5]), ([D9,A7,M2,P E F O,B2,G1,A0,A1,K0,G5,J8],[a8,a3,c O D,b A G,b T D,i O M,b3,e D R,x1]),
  ([J6,P D G M,G1,A9,M2,B0,A0,I7,E5],[a0,a7,a2,b0,a8,a4,a3,b O R,b3,d7,f T E,d2,f7,e G I,h I Q,v6,g K Q,u8]), ([P E F O,J8,F2,B2,A0],[a0,a7,a2,a6,b0,a5,a4,a1,a3,i L I,i M Q,i O B,i O K,i O L,b6,e S G,h5,j2,w8,b O T,h4,i5,q5,f3,i E F,c0,i O O,a M D,d B I,a S O,f6,d7,a T O,b F G,a K S,d2,a M Q,z0,f M Q,f5,h R A,a M O,m9,g3,h2,z4,i O Q,a I O,c K D,h M A,i O R,g L T,e R L,h J L,v3,d S A,f T D]),
  ([J8,F2,B2,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i M Q,i O B,i O K,i O L,i O S,b6,c L G,f4,h5,b3,h4,f3,c0,b A D,b R B,b M I,d7,a L F,d K D,d2,b T K,h A T,n4,a M Q,z0,f M Q,c L I,a M O,m9,h B B,h2,g I O,j5,a F E,j4,a B L,h F K,d S G,h S G,f T S,d R O,g L T,h I E]), ([V8,E2,A0,M4,F4],[a7,a5,h F K,h B B,j4,j5]),
  ([D9,J1,A0,M4,W9,E2,E3,I8,J3,A3],[a0,a7,a2,a6,b0,a8,a5,a4,a3,e J L,g T E,b6,d B D,b3,c O D,a K A,c0,a K B,x1,x7,d7,e K F,d T A,d2,c6,f J G,q0,g B F,g B S,y0,h D B,e K D,c A S,h F I,e J G,j4,j5]), ([A9,G1,F9,D1,D5,B2],[a8,a3,a L G,b3,x0,x2,v6]),
  ([F2,B2,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i L I,i M Q,i O B,i O K,i O L,i O T,b6,g1,b3,b T D,w8,h4,i5,f3,d M D,i E F,e I S,c0,x7,g A A,a S O,f6,a M Q,c D G,c Q E,d7,b5,e K F,c Q L,d2,h R E,c6,e J D,b K B,i Q D,z4,c O D,i Q B,f J G,v4,q0,m9,g B I,g K I]), ([D1,G1,F9,A9,B2,M5],[i Q D,z3])
]
private def rsA9 : List (List Lit × List Cid) := [
  ([E8,F6,A0,M4,M5,I4,I9,B2,D4],[a0,b0,a8,a5,a1,c S A,i A B,q5,g1,j7,c D L,f E T,f G J,g B J,f J Q,q0]), ([B9,M4,G1,E4,G4],[a2,a6,b D O,b6,b B F,b E L,h J F,h F D,e1]),
  ([F6,M4,A0,M5,I4,I9,B2,E8,G4],[i Q E,i Q G,h I R]), ([M4,I9,E2,A0,I4,M5,B2,G4,G1],[a7,a5,i Q E,b B D,b B E,i Q I,q5,i Q J,j7,j4,c D L,j5,e J G,e R Q,f E T,c S A]),
  ([G1,G4,E2,A0,I4,M5,B2,F9,A9],[a0,a2,a6,a5,a4,a1,a3,a M Q,c Q E,i Q F,b6,j2,b E L,a M D,h F A,w5,i Q K,c Q L,h T R,e1,h J F,f9,b B F,c Q R]), ([F0,G0,I8,A0,O3,B2],[a0,a7,b0,a8,a4,a1,a3,g F I,a F O,g F B,e I S,n5,g G Q,u6,e2,b3,c D G,n2,e G G,f J J,d0,q0,d J O,g B G]),
  ([I9,D4,A0,I8,B2,M7],[a0,a7,b0,a8,a5,a4,a1,a3,c R G,d F T,e I S,n5,g1,j2,g2,c2,e2,b3,c Q E,j7,a J K,a J J,a M D,x7,e J B,f9,f7,a J I,e J J,w5,d0,w6,h J E,d I G,i Q M,c D Q,f B Q,f E A,f S F,a D A,d S O]), ([R2,F1,B2,I7,I8,I1,E6,P F J R],[a8,a5,a1,a3,g B G,g B D,g1,b3,g F A,x7,c R B,z3,h A L]),
  ([G7,D4,A0,B2,I8,A9],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,c D Q,c S A,i Q E,e I S,b6,n5,g1,u6,g2,c2,e2,b3,g7,c0,a J K,a J J,x7,e J B,g A D,d7,d9,f7,d0,d2,e1,d J O,e J D,e J J,f9,i Q L,z1,i Q O,h I T,b Q T,f6,b Q S,c S J,i Q Q,q0,a D B,f E A,c R B,h A M,h L A,z3,x2]), ([K1,I8,B2,A0,A9],[a0,a7,a2,a6,b0,a8,a4,a1,a3,i Q E,e I S,b6,n5,g1,c2,e2,b3,a M Q,c Q E,c0,a J K,a J J,x7,e J B,c Q L,c Q M,c Q O,d7,f7,c A R,d0,d9,d1,d2,h I R,e1,g4,e J D,i Q R,e J J,f9,i Q L,i Q M,c Q R,i Q O,d I G,h M K,b F I,g B K,j7,q0,c D K,f J Q,f G J]),
  ([O4,I8,B2,A8],[a0,a7,a8,a4,c8,e0,i6,o1,c Q G,e I T]), ([I8,A9,B2,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,a F O,i Q E,i Q S,e I S,b6,b S Q,n5,g1,c2,e2,b3,e G B,c D G,c0,b S O,a J K,a J J,x7,e J B,d7,e J F,f7,a A R,d0,d2,e J D,i Q L,f3,e J J,i Q T,c7,h A Q,h J O,j6,i Q O,i Q R,j9,b R R,a Q F,i Q M,d G T,b F I,j7,f5,u8,m0,c D K,f E T,f G J,g B J,f J Q,q0]),
  ([N K M Q,J2,M5,Y4,S8,S9],[a0,a7,a9,a2,a6,a5,a1,a3,c8,e1,i9,c7,c2,e S Q,g7,e S M,g6,e T A,o2,e J J,c G A,z1,e9,f I K,f E T,h L E,c D K]), ([O4,M5,R3,A0,B8,I7,L6],[a0,a7,a2,a6,b0,a8,a4,a1,a3,b6,e0,h1,b3,c0,f3,a S K,h F A,h M A,e R G,b E L,a J T,f7,f J D,f T G,c F Q]),
  ([M5,S8,A0,I7,Y4,N A B F,I2,J8],[a0,a7,a2,b0,a8,a5,a1,a3,b F I,c B G,z3,z0,c2,b3,t3,v5,i R D,c7,e1,i R B,g6,g G O,e M Q,h J Q,g D T,g E D,f7,c B A,f T E,i0]), ([J0,M0,N A B F,E9,B1,M9,B2,I7],[a0,a7,a8,a1,a3,j7,g G O,b3,t3,f T E,v5,i0,g D T,c B A])
]
private def rsA10 : List (List Lit × List Cid) := [
  ([S8,P B O R,I7,A0,B2,J1,I2,J8],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,b F I,c8,b6,q0,a K M,q1,c L G,f4,h5,b3,c0,a K O,a K L,b R B,b B O,n2,b O D,d7,a D E,a D B,d K D,a K J,d2,a B S,c B O,a D D,c B G,i R E,a B O,a B R,f Q I,f Q J,f T G,g D G,c B L,b E O,d S D,a J O,g A G,e O A,v6,a O K,g J F,f3,i R F,f9,z1,f F I,c D K,m0,h L O,o2,g4,d1,c B Q,f T J,f T K,e0,d G Q]), ([M9,B9,N A B F,B1,G0,J1],[a6,a8,a1,a3,b3,f T G,h L A,l7,w0,c B F,f T I]),
  ([N K M Q,B1,X0,A0,N A B F,J8,G0,J1],[a0,a2,b0,a5,a1,a3,e1,c7,c2,i R I,a B R,f7,z0,h J Q,g6]), ([O4,P B I L,A0,G0,J1,E6],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,b6,b S M,b S Q,b3,c0,b S O,d7,d9,e K L,d2,b I J,w8,d J T,e R Q,b F J,e0,i D E,d K O,f3,f6,h F B,h M B,h I T,b E M,f7,b E O,f T G,c F Q,v6,f J D,g A G,d S D]),
  ([P B O R,I7,A0,B2,A7],[a2,b0,a8,a5,a4,a1,a3,i Q E,q0,a K M,q1,n5,g2,c2,d J J,a T R,a K O,a K L,b A D,i R A,a D E,a D B,e S G,a I O,c B O,a K G,a K I,a B T,c B E,i R G,i R K,e1,i R J,c F K,f D G,f I Q,a B R,g A I,g D F,d S D,b E O]), ([Y0,M9,A8,A0,B9,I7,B2],[b0,a8,a5,a4,a1,a3,c F K,c L R,c R B,n5,g2,c2,b3,g G O,f L R,n2,a R O,f T E,a J M,a R M,f D E,f R L,h J Q,i8,h K S,f K Q,d O S,f R E,g R D]),
  ([J1,N A E I,B9,J8,A0,G0,V7,M7,D8,N A E O,N A E M,B1,M9],[a0,a2,a6,a8,a4,a1,a3,i R I,b6,e2,b3,f I R,f K R,c0,d S E,c R T,h O Q,h L S,h L A,l7,h9,c T E,w0,f6,c M J,h O R,g J A,e T K,d1,c I Q,g6,g4,f E G,f M Q,g K S,l8]), ([L2,B0,D8,F4,N A E O,A7,N D G K,N B F I,D6],[a8,a1,a3,c T E,f6,t5,b3,v4,f L E,l8,f G L,f K M,c K A,g O S]),
  ([P E O R,G0,B1,F4,D8,A7,B9,A0,A9,J8,G9,M7,M9,E0],[a0,a2,a6,b0,a8,a5,a4,a1,a3,d I S,b6,i8,e O A,b E F,e4,j2,e2,b3,c0,a E K,b E G,b E D,a E L,i R O,c B E,t5,c M G,x4,g I T,x1,d0,c D O,o6,f K S,j9,f L A,g G E,g G F,i R Q,g G D,h Q T,y8,d A B,f E I,f R Q,c A D]), ([F1,N D J K,V4,O3,Q5,A0,A9,B1,M0,G9,A7,E4],[a8,a5,a1,a3,c L O,h A M,g F K,i E Q,h L A,b3,y8,d0,e A J,d A B,f D A,f R K,c A D]),
  ([G0,B1,A0,A7,M7,B9,M9,B2,A8],[a0,a2,b0,a8,a4,a1,a3,i O K,n5,g1,c2,e2,b3,a S Q,a T R,e R T,a J K,n2,a T S,b A D,a J M,e S D,e S G,i R R,h I T,h J Q,f R M,h A Q,g6,c M J,d3,d1,f T B,g4,g F I,g F M,b L R,c I Q,i R S,g F L,c T E,f6,f M Q,d0,l8,e B B,x4,f E G,v3]), ([I5,A2,D8,S8,M9,B9,B2,B1,A0],[a0,b2,a2,a8,a4,a1,a3,c M K,z1,h M J,h L F,n5,g1,e2,d J J,b3,b J O,a J T,e D I,e T K,d0,b S B,n2,z4,f T G,f I T,g6,e B B,e T F,f G T,c D G,j7,f G G,b O M,q6,c I J,g F M,h L O,c J T,g4,b9]),
  ([B6,K3,A8,B9,B2,B1,B3,A2],[a0,a7,a2,a6,a8,a1,a3,c8,b6,g1,c2,b3,h3,e B B,f E G,c I J,j7,e S R,g6,o5,e M Q,g D S]), ([R4,K3,B1,M9,B2,I7,R3,B3,A2,A0,A8],[a0,a7,b0,a8,a1,a3,g1,c2,b3,e B F,e M Q,h J Q,a E J,g E D,i8,f E G,c I J,g G O,i R F,o3,f G A]),
  ([A2,M9,B2,B9,J8,I7,B3,A0,A8,B5,S8],[a0,a4,a1,i R M,g7,e4,f9,c M K,z1,i S A,j9,m0,i S D,g6,f M O,j7,c I J]), ([M9,A8,A0,I7,B9,B2,A7],[a0,a7,a6,b0,a8,a4,a1,a3,i O K,i R M,b8,g7,n5,c2,e2,b3,a T R,f9,a J K,g D E,n2,a L G,b A D,f S I,e S G,h R B,i R T,c M K,z1,a J S,t4,f T G,i S E,b T A,f T B,g E D,h2,f T E,g G O,f5,f M O,f T D,e S M,g6,h O L,o2,e T K,h J Q,u2,m0,c T I,i8,l8,c D K,f S A,f F I,f K T])
]
private def rsA11 : List (List Lit × List Cid) := [
  ([D6,U1,G4,A8,A9,J8,J9,B1,Q5],[a8,a1,a3,d A B,f6,u6,b3,f R G,h L A,d J O,d T L,i O G]), ([A1,B1,I4,D8,G9,J8,A7,E4,J4,A3,A0,G4,A8,M7,D4,E6,J2],[a0,a2,a4,a1,a3,z0,a T L,f5,c2,e2,a A S,f M O,h J Q,a Q S,c D Q,c S B,z1,a Q R,d1,h I T,c A D,g4,i S G,b L R,d0,d R T,q6,i E Q,g F L,c T E,l8,f M Q]),
  ([B6,B1,A8,B9,B2,F9,A2,N D J K,I4,A9],[a0,a2,a8,a4,a1,a3,v0,b3,e B B,x4,f G G,v3,c J T,i S B,d1,h L O,g4]), ([B5,J2,J8,I4,E6,G4,D8,D6,G6,B1],[a1,h L A,m0,f6,c I J,h I T,f M O,z1]),
  ([L2,J2,J8,I4,D8,N D G K,E6,G4,D6],[c T E,f6,f M Q,h I T,c J I,z1,h M K,f M O,c I J]), ([B1,G4,A0,A8,B9,B2,A7,M7],[a0,a8,a5,a4,a1,a3,i O K,g7,n5,e4,g1,c2,e2,b3,a S Q,a T R,f9,h J Q,b S A,n2,a T S,i R A,h A Q,g6,h J L,e S D,d3,j7,i S I,d O K,g F M,i S J,d0,j9,g F L,m4,i S L,e A J,g F K,h A M,y8,f D A]),
  ([N K M Q,I7,A0,B2,A7],[a0,a2,b0,a8,a5,a4,a1,a3,i Q E,b8,e1,c7,n5,u6,g2,c2,e2,b3,a T R,i S F,n2,b A D,i R A,f7,e S G,h J Q,h R B,g6,i S M,a M Q,z0,d3,c L R,c R B,o7,a M O,f R I,f R L,f M D,g F G,d1,h J M,d R T,d O K,l9,d0,b T M,h2,d J O,g M B,g A R]), ([A8,G4,K0,I4,A7,A0,B2,I7],[a0,a7,a8,a5,a4,a1,a3,d3,c Q D,c Q E,i O L,i S O,n5,f4,b3,o1,b O B,f9,h I T,f B B,i6,e0,i Q T,n2,b F I,b I O,d I E,h M L,i5,c Q G,e R Q,j7,f1,e B A,i S I,d O K,f G G,c J S,c K A,g J G,g O I,d O R,h K R]),
  ([F3,M0,M6,A0,A2,A3,I7,G1,D2,N F K M,A7,S8],[a0,a7,a2,a8,a3,i L I,f A I,c I S,o6,o9,b3,i E A,g E B,g I T,h M F,d O R,b9,h K R,l9,b E I,g K K]), ([K4,E2,A0,E6,G4],[a7,a5,h I R,e R Q,j4,j5]),
  ([G4,I4,I7,A7,A0,K0,B2],[a0,a7,a2,a6,a8,a4,a1,a3,d3,i Q E,i S O,i S Q,b6,n5,g1,b3,a T L,h I T,f3,c0,n2,i R A,b F I,d7,d9,j7,d2,b I I,h J L,v6,x4,h I M,i S S,y0,c S A,f M O,f5,d O K,i S R]), ([D4,A3,A0,E3,I7,O4,V7,N A E I,I4,J2,F4,N A E O,J8,A7],[a0,a7,a2,a6,a8,a4,a3,a E I,b6,b3,a E G,b J I,c0,d9,c F S,c S A,a E O,f G J,f M O,f L E,c E A,f5,f G G,c J S,g J G,e0,f3,v6,h M A,i M I,a Q O]),
  ([F3,A2,A3,A0,E3,I7,G1,V7,F4,A7],[a2,a6,a8,a4,a3,c J E,o6,b6,b3,c0,g I T,h M A,v6,a Q O,i M I]), ([A2,L6,A0,A9,F4,N A E O,A3,E3,I7,G1,V7,A7,E8,N A E I,I4],[a8,a5,a1,a3,i T B,f G G,b3,f E G,f K M,c J S,v3,g O R,x4,j4,j5]),
  ([I4,K0,I7,A7,A0,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,a M Q,c D G,d3,i Q E,i S O,i S T,b6,n5,g1,b3,a M O,a T L,d T I,i8,f7,c0,b A D,i R A,a E K,d7,d9,e S G,d2,h4,q5,f M Q,j7,i T A,e R Q,e0,f3,h M A,i T D,f5,m9,h2,f T D,f T E,v3,g L T,e R L]), ([D2,A1,G1,G5,A7,A0,N D E Q,W9,K0,S9,B0,F4],[a0,a7,a2,b0,a8,a3,a T O,e S L,b3,a T R,d2,u8,e R L,t4,c R J,a Q G,h J J,h2,f7,f T E,f T G,g L T,v4,m9])
]
private def rsA12 : List (List Lit × List Cid) := [
  ([A1,G1,E3,I7,A0,G5,A7,W9,K0,S9,F4,R2,L3],[a0,a7,a2,a6,b0,a4,a1,a3,h L L,l6,e S L,b6,u6,b B R,d2,c0,b J S,h M A,b F T,h R A,g3,z4,b D J,b D I,g A K,g M Q,f5,i T F,v3,v6,f T D,h J L,f7]), ([B0,A2,F4,A7,E8,A0,K0,S9,A9,E1],[a0,a7,b0,a8,a5,a1,a3,f8,t3,b3,c R J,v3,h J J,x4,i8,j5,f K M,f L E,j4,f G L,g O R,c J S]),
  ([D2,S9,A0,B3,A9],[a0,a7,b0,a8,a5,a3,t3,b3,e O I,g I T,j5,e O A,j4,h J I]), ([K0,I7,A0,A7,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i Q E,b8,i S O,i T E,b6,n5,g1,j2,a T R,t3,e S L,e S O,c0,a M D,b A D,e0,d2,h4,e S G,b Q R,f3,b J I,h M A,i T G,i T I,o6,c J D,i T J,a Q O,t5,v6,h J L,i M I,e O A,f S J]),
  ([I7,A7,A0,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i S O,i T K,b6,b S Q,g1,e2,b3,c0,b S O,d9,e T D,w8,d J T,f6,i D E,d0,j8]), ([Q5,E9,A0,A3,K6,B2,P J M O,D4,J8,B5,D6],[a0,a2,a6,b0,a5,a4,a1,a3,a A T,i Q E,d I G,f6,b6,b G Q,d G I,g2,b I J,h B L,h L A,c0,d G M,c R B,o7,d9,f M D,d1,e1,c I Q,l9,g F B,g J A,a D L,d T I,a D K,h J M,h J Q,a B Q,g F I,q0,d O K,b T M,h2,g M B,g A R]),
  ([E8,I4,J8,I9,B2,D4],[a5,c S A,q5,f M O,j7,c I K]), ([Y0,K0,A0,E4,D8],[b0,a5,a4,a1,a3,w6,c F K,g2,h J E,h S M,i8,f L D]),
  ([I6,B5,J8,A0,B2,I9],[a0,a7,a9,a2,a6,a5,a4,a1,a3,i O T,b Q B,o0,t3,j8,b R A,b6,d G J,f0,e R Q,z0,d3,c L A,f M R,b Q E,c0,d0,a J E,i T O,c K D,i T M,z2,d9,e1,n6,f9,i T Q,e R B,f M S,b L B,l3]), ([B1,B9,A0,B2,A7],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i O K,b E R,i T L,g7,b6,f4,j2,e2,b3,a T R,b F K,c0,b R B,i R A,d9,d K D,e1,f9,b L D,b L B,c F O,l3,c R G,i S M,f M S,f M D,i8,e O A,e A S,e S M,g6,g J F,d I L,e T K,f G E,i0,d G D,o3,g G R,b T M,f E I,f K O,c J J,g Q M]),
  ([S9,F0,Q5,D4,A3,A0,R5,P J K S,F6,B9],[a0,a2,b0,a8,a1,a3,e A T,e S O,g6,h J I,h K E,i A B,i A A,g2,c2,e1,i8,f7,e F F,e T K,f E J,g R A,g R D,d I G,c B F,g G Q,f R F,a R O,f T E,a R M,h2,f K Q]), ([G0,N A E O,E9,M9,R3,R6,F0],[a8,a1,a3,f R F,g G Q,b3,a R O,f T E,a R M,h2,f K Q]),
  ([P E O R,F3,X1,A0,F1,Q5,E9,D4,A8,R5,A3,J3,E0],[a6,b0,a8,a5,a1,a3,c I Q,b E Q,d T I,i8,f7,b E F,j2,g2,c2,e2,b E O,a E K,b E G,d T K,f E J,a O K,g R D,c B F,j A A,d I D,d I G,g J E,e T K,y8,g F J,f E I,b T M]), ([B6,F3,F1,O3,X1,J4,A3,E3],[a8,a5,a1,a3,e F D,j2,b3,g F J,g F K,e B B,b T M,y8,f E I]),
  ([B9,B5,B2,A7,A0],[a0,a2,a6,b0,a8,a5,a4,a1,a3,i T S,g7,b6,m5,n5,b G Q,g1,e7,d G I,d G J,l7,j2,g2,c F K,c L R,c R B,o7,d F G,d F I,c0,n2,i R A,a M D,f D L,f L R,d1,d9,f M D,w5,l9,e1,c I Q,b J D,f9,w6,i T Q,i T T,a M Q,a M O,j A B,h J Q,j A D,d0,d G M,d I G,g F B,g F I,h J M,d O K,f J J,b T M,h2,q0,g M B,g A R]), ([I4,A1,G4,A0,J8,E8,L6,I9,B2],[a5,h4,q5,f M Q,j7,m9,a Q E,a Q D])
]
private def rsA13 : List (List Lit × List Cid) := [
  ([A1,G4,B3,I9,L6,A0,J8,O9,E8,B2],[a0,a7,a2,a6,a8,a5,a4,a3,b T D,j A F,c8,b6,h4,q5,c7,c L G,b3,h J I,h J K,h3,e0,n2,j4,d F T,j5,e F D,e S R,g E D,o5,g L J,g D S,m9,c D L,x5,f D F,d R T]), ([B6,A2,B2,I9,B1,B3,G8,G1,F9,A9],[a0,a7,a2,a8,a4,a3,v0,c8,d M A,n5,b3,i K B,b S D,n2,e B B,d O K,f E G,c I K,j7,g D S,e S R,o5]),
  ([G4,E8,B2,I9,A0,L6,B3,A9],[a0,a7,a2,a6,a8,a5,a4,a1,v8,i Q E,a L B,i R A,b6,q5,c7,g1,x0,b E L,c0,e0,h E S,d7,d F T,h9,d2,j A G,h J L,j A I,j5,i S S,j4,i T O,h J I]), ([A2,N K R S,B1,E9,N A E O,G8,M0,G3,I9,B3,N A E I],[a4,a1,a3,f E G,j2,c I K,f E I,g D T,c J G,c L S,d F R,i0,g Q L,f K O]),
  ([J0,A1,B1,M9,P F M Q,G8,M0,G3,J8],[a0,a7,b2,a2,a6,a8,a4,g D S,g D T,c8,b E S,b6,d K K,l4,c L S,f M D,c0,f E S,f M S,b T O,d7,f T F,d2,g M K,e S S]), ([N K R S,G3,V4,B3,N A E O,I9,G8,B1,M9,P F M Q,M0,J8,E9,N A E I],[a4,j A K,j A L,a Q E,f5,c R D,a Q D,f T D,m9,h O K,f Q F,c T G]),
  ([B5,A7,A0,B2],[a0,a7,a2,a6,b0,a8,a5,a4,a1,i T L,j A E,c8,b6,b S Q,m5,n5,f4,g1,v3,e7,h4,q5,c7,v8,c0,h3,b S O,n2,b R B,i R A,d7,e T D,d K D,i T R,d2,b R F,d L B,e0,j A J,d F T,x6,i8,f7,e O A,a E K,a J M,a O K,g J F,j A M,b R G,j5,e T F,b O O,j A I,h2,e G G,g L T,i O A,m9,e S R,x5,o5]), ([S9,G5,A0,D2,A1,A7,A3,F4,L2,I9,W0,O4,A9],[a0,a7,a2,a8,b F J,e D K,i T J,t3,t4,b T K,c D O,c R J,c R L,e0,z1,c S G,c S I,y1,h J R,d F T,h K F,i T F,d T K,a O O]),
  ([G8,A1,B2,A0,A7],[a0,b0,a8,a5,a4,a1,a3,b T D,i Q E,i T L,j A O,q7,n5,e2,b3,a T R,b F O,b A D,x4,i R A,e S G,d0,d I O,e4,h4,q5,c7,d K A,j A Q,f M Q,j7,m9,a Q E,a Q D]), ([A1,A7,A0,B2],[a0,a2,a6,b0,a8,a5,a4,a1,a3,i Q E,i T L,j A O,j A R,b6,u6,c G B,g2,e2,b3,a T R,v8,c0,b F A,x4,i R A,e4,i T S,d9,d0,c F K,c R B,o7,e1,d G M,d I O,a E M,f D E,f M D,d1,f J R,f L E,b T M,l9,q0,i8,g F D,g A R,h J M,g M B]),
  ([G6,A7,B2,A0],[a0,a2,a6,b0,a8,a5,a4,a1,a3,v8,i Q E,i T L,j A O,j A S,b6,n5,c G B,j2,g2,c2,e2,b3,g7,i T S,a T R,b F Q,c0,a M D,n2,c F K,c L R,c R B,x4,b F E,d9,w5,a E M,f L R,d O T,d0,e1,f L E,d O K,c I Q,f9,i8,i T Q,h J Q,d I G,g F I]), ([J0,D2,A0,A9,B2,B1],[a0,a7,a O S,j7,e R G,i T J,t4]),
  ([A7,B2,A0],[a0,a7,b0,a8,a5,a4,a1,a3,i Q E,i T L,j A O,j A S,j A T,n5,e2,b3,a T R,b G G,b F O,q7,b G S,b A D,x4,b F J,e S G,d0,d I G,d I O,e4,q5,j B A,c I K,d Q E,i T I,c S A,e R Q,i S S,j5,i8,j4,a E K,f K M,f G G,g O R,c J S]), ([B2,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,i Q E,j B B,b6,n5,h1,b3,a T M,b G E,e R G,h K T,n2,g T G,b G D,a S K,g8,b A J,e A L,e L I,e S G,u1,b J I,h R D,i O O,h M R,j4,q6,l2,e S B,g E D,h9,h Q S,c E F,c J L,e A B,f D R,i M R]),
  ([J8,A1,I3],[a0,a7,a F M,e M B,a F Q,z0,a B D]), ([N B F O,U2,E4,A1,G8,F8,G3,B0,M1],[a8,f T Q,g E E,g E F,d K K,n9,f T T,f E R])
]
private def rsA14 : List (List Lit × List Cid) := [
  ([A4,E4,O6,A0,A1,G8,P E M Q],[a0,a7,a2,a6,b0,a8,a4,a3,l6,o8,c8,e B J,e O E,e T O,e T Q,b6,b3,c F R,b T K,v5,d2,h3,x1,f A D,g M I,j B F,e K F,i O O,e F R,f A B,g E E,o5]), ([B6,G5,A1,I3,G1,A3,O6],[a0,a7,a2,a6,a8,a4,a1,a3,c8,e B J,e J L,b6,h1,b3,f A B,c F R,c0,f M E,q9,d K K,x1,q3,e E Q,h E F,a M L,c D E,a M K,f D I,m9,d S F,f Q K]),
  ([E8,O6,A1,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,v8,e5,e B J,e J L,e T O,b6,h4,i5,c7,h1,b3,c F R,v5,c0,e0,x1,d E S,f3,b E J,j B G,f M E,j B I,c O R,j5,i O O,e K F,a K F,f T L,f T O,h E F,h G J,a M K,c T G,m9,f Q L]), ([O6,A1,A0],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,e5,j B J,e J L,e O E,i9,j2,h1,c2,e2,b3,g7,e T S,e T T,t0,b T K,d E O,o2,e1,f A R,e F Q,e K B,f A E,h R M,g E G,f Q O,e B S,e F S,e K F,h2,g J K,f T S,h A I,g G M,u2,e8,l8,f M E,f T L,f T R,c D D,w5,h S S,h A G,c Q A,f6,h G K,h G O,c T I,c Q R,f S A,f F G,f L K]),
  ([P F O R,J1,A0],[b0,a4,e K F,b I B,a K B,y2]), ([B6,B1,B0,M7,B4,A3,G5,Y8,J3,G6,J1],[a0,a7,a2,a6,a8,a1,c8,b6,n1,h3,e J Q,e7,m0,i F O,c M T,g T I,n8,o5,c R G,e K J,f O J]),
  ([I9,J3,A0,O9,K5,P E G M,B1,B0,D6,M7],[b0,a4,e5,d G D,c R G,h G K,f O J,f J I,g D B,q0]), ([E7,B0,G6,D1,I3],[a8,a1,a3,c M T,a L D,b3,m0,u8]),
  ([R2,B4,D8,K0,J3,J1,A5,A3,O9,K5],[a8,a4,a1,g D B,n1,f O G,q4,g B R,h O Q,d S S,e7,d S E,g B M,f F D,h G D,c Q R]), ([L3,G6,A0,A1],[a0,a2,a6,b0,a8,a5,a4,a1,a3,v8,e5,l6,j B K,b6,w5,e2,b3,g7,c0,m8,d9,h A G,h A I,e1,a M G,c D D,c O S,f9,a M F,b L D,c T E,w6,l8,m1,b L B,h9,v4,b M T,d1,c Q A,j B L,l9,b J D,h A E,a L O,b T M,j B M,d0,f6,j B O,n8,j B Q,j B R,q1,q0,a K L,f J G,a D B,h F L,f D S,c Q R,e7,f G O,f J R]),
  ([P B O R,P A B I,A0],[b0,a4,q0,q1,a D B,a K L]), ([A3,J3,F8,B1,N B L M,D8],[a0,a7,a8,a1,a3,h1,b3,f D T,f M E,d S I,f O I,d D B,f S G,h L A,f B R,d S E]),
  ([J3,A5,F8,D8,A8,A0,A1],[a5,a1,a3,h1,g2,c2,f D T,d S R,j B T,d A E,g D E,j D A,a B A,a B D]), ([D2,J1,A1,A8,Q0,A0,R2,B1,D8,X2,A5],[a0,a7,b0,a8,a1,a3,e5,g B M,u6,c2,e2,b3,e M B,y0,e J Q,e L E,f S Q,d0,a T L,e I A,d E Q,d J O,q4,g T A,g B O,c A E,d B B,g F R,e G S,g S T,u8,f5,b T L,g I E,g R G,f6]),
  ([E5,K0,Q0,R2,D8,E6,A1,K3,A5,B1,J6],[a0,a7,a2,a3,g A Q,e G B,t1,z6,d A G,f E Q,h S K,u4,d E R,g M M]), ([D6,R3,K3,A1,A9,Q0,R2,A5,B1,A0,B9,L2],[a0,b2,a2,a6,b0,a8,a4,a1,a3,a L G,a J Q,f6,g7,b E S,b6,e4,b3,j B E,b Q G,g B R,c0,d E Q,d9,g G M,e1,n6,f9,g B T,q4,b L B,j D E,h2,f D B,f D E,g S O,z6,c F O,e I A,n8,f S M])
]
private def rsA15 : List (List Lit × List Cid) := [
  ([F3,K3,A5,B1,B9,A0,A1,A9,Q0,R2,L2,D4],[a0,a8,a1,a3,c I J,a B G,g7,e2,b3,c B A,c B F,g B L,j D F,e Q S,f B K,d0,g I M,b L E,i J K,h2,d A K,e G G,g G O]), ([B5,B1,R2,A1,A4,A0,A5,G6],[a0,a7,a2,a6,a4,a1,e8,v8,b6,t5,e7,d G I,d G J,h L A,m0,g7,l7,c0,j D G,d9,a G E,e1,e G B,g D E,f9,t1,f S I,b L D,d A G,f O J,m1,a Q A,d1,a Q R,d E R,c A D,b E B,g M M,i F B,u4,d0,f6]),
  ([B1,R2,A0,A1,A4,A5,G6],[a0,a2,a6,b0,a8,a5,a4,a1,a3,j B K,l6,e8,v8,j D I,b6,u6,e2,b3,g7,e4,c0,d9,e1,f9,j D D,c B E,a B E,a B G,d T L,f O A,g D K,a Q G,t2,h2,d1,d E R,b E B,g F R,g G M,i F B,f T S,d0,d S G,d J O,h R I,g A R,g M A]), ([R2,A4,A5,A0,A1,G6],[a0,a7,a2,a6,a5,a4,a1,a3,a B D,e8,v8,j D J,b6,g2,c2,e2,g7,b F F,c F K,d A E,o7,d F I,c0,b F E,f D E,e K S,d1,c9,d9,e G B,d E R,l9,g A S,e1,b E B,g M R,g D E,h S S,f9,i F B,c A I,g L E,w6,d0,f S D,h S M,d G D,d I G,g A O,f S E,f B O,c E O]),
  ([Y0,D6,A5,A8,N A B I,X0,A1,D8],[a5,a4,a1,a3,w6,b F F,c F K,d A E,c B O,g2,c2,b F E,e K S,f D E,f E B,h S M,a G T,c E O,d I G,e G Q,g I G]), ([F1,U9,X0,A7,A1,B1,R6],[a8,a1,a3,g I J,h L A,b3,f5,b G S,u8,x1,c D O,f J L]),
  ([K3,K0,D8,J5,M8,E9,N A D F,D1],[a5,z6,b F E,f G D,c D Q,q4,g S J]), ([E5,D6,G6,A1,X0,B1,Q0,A0,A5,P B I L,P B I O],[a0,a7,a2,a6,b0,a8,a4,a1,a3,v8,j B K,j B S,a G T,a I B,e G B,b6,c2,b3,g7,e4,e I A,t1,c0,d E Q,d9,g G M,e1,f J M,f T S,e G Q,f9,e K F,h R M,g G B,j D M,d D B,f6,g D K,a D M,j D O,g I K,m0,f5,u8]),
  ([D6,X0,G6,A0,A1,Q0,A5,P B I O,N A B I],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,v8,e5,j B K,b6,f4,c B O,c G B,g2,b3,g7,e4,j B E,c0,b R B,b R S,d E Q,d9,d K D,b R R,g G M,e1,f J S,j4,f J M,f9,a D S,j D L,j D Q,h2,f D E,a Q G,g S O,a D O,e I A,a B E,f J B,f S M,c B E,h S S,f S Q,c F O,e7,m0,n8,f D B,z6]), ([A4,A5,A1,A0,G6],[a0,a2,a6,b0,a5,a4,a1,a3,l6,e8,o8,v8,j D K,b6,e2,d J J,q1,q0,j B T,c0,a K L,c B O,d9,j D R,e1,b S B,e K R,e M S,e Q S,d0,e K M,f S I,b E K,g I I,g I M,h S L,i F B,b B I,b E A,y3,d E R,f F K,b9,t2]),
  ([B6,B1,D8,F8,A3],[a8,a1,a3,i F M,h1,b3,d D B,f M E,h L A,e J Q]), ([F1,J1,A0,L4,G9,A7,D6,B0,B1],[b0,a8,a1,a3,j B L,h L A,u6,b3,h Q T,d J O,b G S,u8,i1,x1,c D O,g F Q,g G A,g B O,f J L,q0]),
  ([A5,G6,A0,A1],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,v8,e5,j B K,j B S,j D S,b6,h1,g2,c2,e2,b3,g7,e4,a F G,a F Q,e E I,c0,e E B,f M E,e D J,e G B,b B D,d9,j B L,d A E,e1,h R M,h S S,f9,d A J,j D B,j D T,c D I,d0,b R S,j E A,b R R,d D B,f6,d E I,f O I,g D K,g D A,u8,q0,e7,m0,e D L,z6,h O L,h O Q,d D K,q4,g G K,f G D,f J M]), ([B1,E7,F8,X2,A3,A0,E6,D8],[a0,a7,a8,a1,a3,e5,a S Q,j D T,h1,e2,b3,f O I,d0,m8,d S I,d I O,f D T,h A E,c B T]),
  ([G6,A1,A0],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,v8,e5,j B S,j E B,c8,b L I,b6,h1,e2,b3,g7,e4,a L A,b T A,c0,h3,i A L,a F K,e E B,e E D,m8,d9,g T J,n8,e1,b F E,d F S,h S S,f9,c O E,e E J,h A D,j E D,h D F,z1,d I D,o7,d F J,w6,d I I,d1,w9,e G A,h S M,h S O,l9,d I G,g L B,h D E,d0,b T M,c B T,h T L,f D T,d I A,d S L,f Q Q]), ([Y0,G8],[a0,a5,a4,b F F,q5,d F O,e4])
]
private def rsA16 : List (List Lit × List Cid) := [
  ([B9,B6,B4,A7,A1,G8],[a0,a7,a2,a6,a8,a4,a1,j8,o2,b6,n1,e4,j3,d I J,v5,e K I,e Q E,c0,q9,d D F,d F O,h2,d9,q3,g T J,e G G,b M A,g E L,g E Q,g4,l6,f5,d1,c Q M,f M T,e J Q,v3,l7,e F K,d B F,h O T,f O G,u1,c O K,f F G,h A E,d S L,c S K,f Q R]), ([A3,B6,G8,A1,A7,I3],[a0,a7,a2,a6,a8,a5,a4,a1,a3,j E F,j8,b6,b3,c0,q9,m8,q3,j E G,e E Q,h4,i5,c7,i F M,e0,x6,f3,h E F,a M L,a M K,m9,v4,e J Q,v3,e7,i F Q]),
  ([B6,A1,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,i G D,e5,j B K,j E E,j8,b6,b3,j E F,j E I,c0,q9,e M F,a B D,b T A,l6,q3,j E G,i J K,i5,c7,z3,g D K,e0,e O I,f3,i E F,e7,i F L,e I F,e G G,h M A,f D B,c E K]), ([E6,P D J K,A0,J6,R7,A1,E9],[a7,b0,a8,a3,f E Q,x3,f G D,e A L,b3,e G L,f J M,j5,q0,d G T,g A T]),
  ([D3,G1,J6,A1,V5,A9,D1,A0,D5,F8],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,a S L,j E E,x3,e I F,b6,d A E,e2,b3,e L S,d A F,c0,d0,a R O,h S S,h L S,h L T,h M A,j9,d E S,h9,g4,c E K,e4,h O R,d1,f D B,g K R,g M G,a I E,e G B,e I A,j E K,v7,e O O,g S I,j5,j4]), ([F6,E5,J6,A0,R7,B5,K4],[b0,a4,a1,h O G,h O O,e7,g A Q,f J O,q0]),
  ([R7,K4,M2,L1,A0,G1,J6,B5,V5,A1],[a0,a7,a2,a5,a1,x3,c8,e7,o1,f D B,j E M,j4,h S T,i B M,j5,d E S,b O I,e G E,g L K]), ([I7,G1,J6,A1,A0,B5],[a0,a7,a2,a6,b0,a4,a1,v6,b6,c F Q,c0,h M A,d7,f J A,d2,e I A,g S S]),
  ([G1,J6,V5,A0,A1,B5,D1,D5,F8],[a0,a7,a2,a6,b0,a8,a4,a1,a3,j E E,x3,j E Q,b6,m5,e7,d G J,d A F,b F O,c E K,c0,j E L,d0,f D B,d7,d I O,e G B,d2,e4,e G I,b G T,h L O,d G O,g4,j E O,d1,v7,f G D,j E K,f J M,g M G,q0,d E S,g A Q,h S L]), ([M7,B5,D5,A0,F8,A1,D1],[a0,a7,a2,a8,a5,a4,a1,j E E,x3,d A J,c8,f3,f4,e7,d G J,o1,d0,j9,e4,c7,i6,e0,o0,h2,e G E,g G G,y3,d D I,d D K,a E A,f1,h O E,h O L,i B Q,e A K]),
  ([I7,B7,A0,F8,A1,V5,A5,D5,B5,G1],[a0,a7,a2,a6,b0,a5,a4,a1,j E E,x3,c8,b6,f4,t5,v3,c T M,e7,g G K,g G O,q7,c0,j B L,d0,f5,y4,h M A,d7,h R B,d D K,j9,a O I,e F K,d2,d E S,h O E,e4,g E M,i A M,i B Q,i5,c F G,g M I,h M I,w2,g E K,g E I,g E L,d K L,a E D,n9,f J O,f E R,q0,g B A]), ([P E M Q,L1,A1,I0,I9,B7,F8,A0,M2,V5],[a0,a7,a2,b0,a5,a4,a1,b F L,b F Q,j B K,x3,g L M,c8,b O R,f4,c T M,b O M,d7,d0,b O G,i B Q,d2,d I O,i B M,w2,i A M,e4,g E L,g E Q,g M I,i5,n9,d D G,c D L,g D K,g E K,f E R,h O K,d K L,f J K,g B A,q0]),
  ([L1,G1,A0,A1,I0,I9,B7,F8,M2,V5],[a0,a7,a2,a5,a4,a1,a3,j E E,j F A,c8,f4,g G K,q7,d E S,y4,h S L,h T D,h T E,a O I,i B Q,g E L,b R K,e4,g E M,d D E,d1,i5,f1,d E G,g E K,d E T,d K L,i D K,i B K]), ([B5,D5,A0,A1,V5,F8,D1,A5],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,j E E,x3,j E S,b6,t5,e7,d G J,h1,b L G,d A F,j E R,c0,h3,j B L,d0,d A I,j E T,d7,j9,c E K,d2,e4,h R A,i5,g3,g E K,z4,b K T,j F B,h9,e A K,e L S,h L T,h O K,h O R,h S S,g4,d E S,d1,g K R,g M G,g E R,v7,f E Q,e G L,d L B,j5,g E L,d D G]),
  ([D2,A5,A1,B3,A0],[a0,a7,b0,a8,a5,a4,a1,a3,a L B,j B K,j E B,x3,e2,b3,e M B,d0,d T L,u8,e L E,j9,a B E,b T L,a T L,e4,c B E,v7,f S Q,e O O,e I A,j5,g S I,j4]), ([D5,A5,A0,A1,V5,F8],[a0,a7,a5,a4,a1,a3,j B K,j E B,x3,g2,e2,j E F,d0,j9,e4,i5,g D K,j F E,j F D,f M A,t1,e G B])
]
private def rsA17 : List (List Lit × List Cid) := [
  ([A4,F8,A0,A1],[a0,a7,a2,a6,a8,a1,a3,a B D,b T A,o8,j E E,b6,g2,j F F,j E F,h3,z3,t1,e G B,o0,f D E,d L B,l4,e L B]), ([F8,A1,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,j B K,j E E,x3,j F G,c8,b6,h1,g2,e2,c0,h3,d0,d7,j9,d2,e4,i A M,h4,i5,c7,a M E,w9,f O I,g D K,o5,d S I,e K G,e E S,f D T,d L B,e0,j5,e E G,x6,d D G,h E J,c D A,e D J,j F E,d A F,e7,h O K,e D L]),
  ([A9,A5,A3,L3,E8,E2,A0],[a0,a7,a2,a6,a8,a5,a4,e D L,i G K,b6,c7,d J T,d I J,j5,c0,e0,h O S,e D Q,j4,f3,b A L,h O O,h M A,v7,a T F,f O G,c D E,d S I,f D S]), ([I9,N D F M,A5,A0,A1,F6],[a0,a7,b0,a8,a5,a4,a1,a Q D,e5,j B K,j E B,x3,j F I,i A B,i A A,m9,e M B,a R D,q7,a K Q,l6,d0,b F J,g F O,d A D,a T F,e4,c D E,h4,j F J,v4,a T L,e7,j B L,v7,d S E,c B G,g B Q,q0,f J G,f J R,h F K,f G O,c Q L]),
  ([X0,J3,A7,E8,F6,F4,D2,A5],[a0,a8,f J G,i A B,h F K,f J R,c Q L,f G O]), ([F4,N D E M,A0,A5,A1,F6,G1,W9],[a0,a7,a2,a6,b0,a8,a5,a4,a1,e5,a L S,o8,j B K,j E B,x3,j F I,b O A,b6,i A B,i A A,j F K,b O F,c0,m8,d0,i A Q,h M A,d7,j9,h M M,e D L,d2,e4,e D O,e7,h4,v7,h R G,h D O,a M K,c D E,m9,j F L,v4,q0,d S E,g B M,g B Q,h G B,f F D,c Q L]),
  ([P F O R,F6,E8,A7,A3,A0],[b0,a4,j B B,j B L,e K F,f M T,f T L,c Q L,h G M]), ([L6,A5,A0,A1],[a0,a7,a2,a6,a8,a5,a4,a1,a3,e5,j B K,j E B,x3,j F I,b6,e2,b3,q7,j5,l6,c0,d0,j4,m8,d7,f6,j9,d2,e4,c7,j F J,j F O,e0,e7,b Q R,f3,h R G,j F M,h D O,a M L]),
  ([N B F I,F6,A5,A0,A1],[a0,a7,a2,a6,a8,a5,a4,a1,e5,j B K,j E B,x3,j F I,j F Q,c8,b6,i A B,f4,t5,i A A,q7,l6,c0,i A L,d0,m8,f M T,d7,j9,c Q Q,d2,e4,b D K,c Q L,c7,j F O,e F A,h B B,h G B,h R G,x8,f A I,h D Q,h D S,h S B,f1,d K F,a O J,d K Q,i D K,j F M,d L Q]), ([F6,A5,A0,A1],[a0,a7,a2,a6,a8,a5,a4,a1,e5,j E B,x3,j F I,j F Q,j F R,c8,b6,i A B,i A A,q7,l6,j B L,o1,c0,d0,m8,e J O,d7,f6,j9,d2,e4,c7,i G K,d A T,e7,i6,e J R,b Q R,f3,h D O,j F M,a M L]),
  ([J1,N B F J,L3,L0,E8,I6,N E J M,D9,R7],[a0,a7,a2,a5,a4,a1,c8,h T O,c7,e7,o1,d S E,e J O,a B J,d A T,c A S,i6,e J G,f3,c Q L,h E I,f F D,c D E]), ([A5,A1,A0],[a0,a7,a2,a8,a5,a4,a1,a3,i I L,e5,j B K,j E B,x3,j F I,j F Q,j F S,f4,e2,b3,q7,l6,e K G,b K Q,c T B,j4,d0,m8,f O G,b K O,i D L,i D Q,f6,w3,y5,b S J,b M F,b Q K,b Q G,e J T,f A L,b K K,i G K,b R G,h9,a E B,d A R,e7,f A I,h G D,h G E,j F T,f M T,v4,c Q R,m9,i A F,g K J,f3]),
  ([M4,P K R S,A8,P E G M,A0,A1],[a0,a7,a5,a1,a3,e5,j E E,x3,j F I,j G A,c8,e2,q7,j5,l6,a L D,o1,d0,e J G,e M L,h B J,e E K,e O F,f6,e E Q,i B M,h F O,h F R,h O B,d G D,c O M,g F E,h F M,f5,c S R,f R J]), ([Y1,A8,A1,P E G M,A0],[a0,a7,a8,a5,a4,a1,a3,e5,j E E,x3,j F I,j G A,c8,j4,e2,b3,q7,l6,o1,j5,j G B,d0,m8,e K G,c L K,c Q O,h G T,f6,a F R,u5,d G D,b Q G,e G L,e O O,n8,d E E,g I B,h Q D,u1,i6,f5,c O M,f F G,h G R,d S J,c S R,f R S]),
  ([P E F M,N D F M,A0,O4,N E J L,P F M R,K1,L0],[a0,a7,a4,h I B,h E G,c8,f4,c S Q,f B I,f1]), ([I7,K1,A0,M7,A1],[a0,a7,a9,a2,a8,a4,a1,a3,e5,j E E,x3,j F I,j G A,b B L,c8,f3,f4,e2,b3,b L R,l6,a L D,d D O,b R B,d0,g4,m8,d E F,j9,d1,n8,e4,c Q M,d E G,a K S,u1,d E E,u5,f5,i6,e0,b Q A,e K G,d T F,e F M,f F G,d S J,f R S,c S R,j G E,c O M,h Q A,h Q G,e F K,f B I,i B K,f1,i D K,d L Q])
]
private def rsA18 : List (List Lit × List Cid) := [
  ([K1,M7,A0,A1],[a0,a7,a8,a4,a1,a3,e5,j E E,x3,j F I,j G F,f4,e2,b3,l6,c Q A,b F O,d G A,d0,m8,d G D,d I O,h F T,h G K,e4,e E Q,d E E,i B Q,f1]), ([M7,A1,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,e5,j E E,j F I,j G A,j G G,c8,f3,f4,u6,b3,j B E,q7,b L R,l6,c Q A,a L I,b D L,b R B,d J M,g4,m8,e6,a I M,b D K,d K D,e E M,d1,j3,h G B,h G M,j B L,d K F,c7,e E Q,h R L,i6,e0,i B Q,c O J,b B T,b Q A,e F A,d I K,f1,e A O,d G A,d K Q,d L Q,g F F,h R K,i D K,f5,c E Q,i B K,e R Q,d I B,c S A,e F M]),
  ([N J L R,X3,A1,A0,E0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,d I B,d K L,i I L,e5,j E E,x3,j F I,j G A,j G I,b6,e2,b3,y0,b I F,a O D,q7,j E F,l6,a L I,c0,d0,b O J,e O A,m8,d7,j9,h I M,h I O,g T I,d2,e4,b G O,a K S,u1,x0,h4,d K A,c O L,f5,f J I,v6,h J A,q0,g A J,g D D,f Q Q,f Q R,f Q S,c S A,m9,g T K,g K T,g L A,c O G,g A L,h R O,h R Q,d K T,c O J,i D O,h I I]), ([I7,P J L R,A0,A1,E0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,e5,j F I,j G A,j G I,c8,b6,e2,b3,a O D,l6,w5,a L I,c0,i A L,e O A,m8,d7,h J D,n8,h A B,d2,c T D,a K S,u1,b G O,i A M,f5,f J I,c O L,h M I,q0,h J A,b I S,h I S,b I R,g A L,g B E,g L A,f M M,m9]),
  ([X3,M4,A0,A1],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,e5,j E E,j F I,j G A,j G I,c8,b6,b B D,f4,b3,j E F,l6,c0,b R I,w2,m8,e E R,d7,b R G,j3,d2,j4,c7,i A M,h G M,f1,e E Q,j G J,i B K,j G K,x0,g T J,l4,c R D,d F R,f E S,f F O,f J I,q0,g A J,g B A,g B J,g M L,f O E,m9,b T M,b T O,g A M,g M J,g M K,l9,d J B,h I J,i D K,c T F]), ([L1,B8,B4,A0,G8,B0,E2,M4,M6],[a0,a7,a5,j E F,i B Q,i B J,h F S,h G B,j4,j5,e J G,f O E,c R D,c R I,e R D,h T I]),
  ([J7,M4,A0,E2],[a7,a5,a4,h B J,h G M,j5,j4]), ([M4,A1,A0],[a7,a2,a8,a5,a1,a3,i I L,e5,j E E,x3,j F I,j G A,j G I,j G L,e2,b3,q7,j G O,l6,a L I,i E A,d0,m8,e E Q,e E R,f6,h A B,i B Q,b G O,b O O,h G D,h S L,c O L,a O I,x6,b A A,h D K,v6,a L T,x0,b T O,j G M]),
  ([J2,B8,A0,B4,N K L T,N F G R,G8],[c R I,c R D,h T I,g T J]), ([S2,E0,A1,A0],[a0,a7,a2,b0,a8,a1,a3,i I L,e5,j E E,x3,j F I,j G A,j G I,j G Q,b3,y0,j E F,l6,a L I,h S L,i E A,m8,e E Q,x6,b O O,h A B,i B J,h D K,b G O,a M A,c D A,c O L,a L T,f J I,b A A,b T O,q0,v6,x0,h F S,j G R,f O J,e K G,g D A,j5,d E I]),
  ([E0,A1,A0],[a0,a7,a2,a6,b0,a8,a4,a1,a3,e5,j E E,x3,j F I,j G A,j G I,j G Q,j G S,c8,b6,f4,e2,b3,j E F,l6,c O R,c0,b O G,d0,m8,e E Q,d7,j9,i B M,i B Q,d2,e4,d E I,w2,j G J,i A M,c Q L,d E E,i B K,j G K,e E T,f1,x0,h E K,h E L,g T J,a M L,c D E,c R D,d F Q,d F R,a M K,f J I,i D K,m9,q0,d J B,g A M,g D A,g L D,f O J,b T O]), ([L6,N G K R,B4,B8,E2,A0],[d L E,j5,g T J,d F R]),
  ([A1,A0],[a0,a7,a9,a2,a6,a8,a4,a1,a3,e5,j E E,x3,j F I,j G A,j G I,j G T,b6,h1,b3,j B E,b L G,j E F,c O R,a L I,c0,h G I,b D E,h G J,a I M,h E F,b K E,j B L,a M L,c Q B,c O O,h7,b A E,h S S,h M A,x6,x0,h E D,h G F,j I A,a L T,e K G,b T O,f O J,c R F,c R I,h B G,h T K]), ([J2,J7,B8,A0,B4],[a5,a4,a1,a3,a K R,f2,c R B,h G F,u6,a K T,c I M,c R I,b J S,a F I,c R F,i K R,h B G,h T K]),
  ([B1,B6,B4,A2,N J O R,J7,B8],[a0,a7,b2,a2,a6,a8,a4,a1,g T I,h B F,i J K,i K R,c8,j8,b6,d K K,b J M,c G K,c G L,c G M,c0,e D B,e Q I,h A F,h E B,h E D,l9,x6,d1,h S S,e0,i F J]), ([J6,B6,A2,Y6,G9,F1,B4],[a8,n1,a R O,l5,e A B,a R M,i F D,d R B])
]
private def rsA19 : List (List Lit × List Cid) := [
  ([B6,J7,B4,B8,A2,N J O R,F3],[a0,a7,a2,a6,a8,a5,a4,a1,a3,j I E,c8,b6,d D S,n8,u6,j2,h1,b F F,q5,o7,c0,h3,i A L,b F A,b F E,g7,d1,d9,d F J,b G O,c I Q,l9,e1,h E B,f9,w6,h A G,j I F,w5,g G Q,g G S,d O D,q4,y8,c G K,d Q L,g E I,h T L,d I A]), ([G0,D4,A2,B8,F0,B4],[a8,a1,a3,n1,g G Q,h A D,g2,l5,c K J,f M A]),
  ([G6,A5,B8,N G I O,D6,A2,B4,U7,F3,B5],[a0,a7,a2,a6,a4,a1,v8,b6,d B S,d F D,h S Q,g7,l7,c0,d I O,c I Q,h S J,h A E,j I I,e1,d I G,h S S,f9,h S M,c K T,w6,t1,u9,d T S,f M A,f E E,c A I]), ([A5,J7,B4,B8,A0],[a0,a7,a2,a6,b0,a8,a4,a1,a3,j G A,j I D,c8,b6,n1,d D S,n8,h1,g2,c0,b O D,a S K,d O T,e K S,f B L,e L E,j I G,d0,j G O,d G D,h G K,j I J,j9,j E F,e4,t1,d E E,u9,d T S,o0,f M A,e0,j I A,x6,h G J,h E D,c K R,c A J,f E E]),
  ([A3,Q8,B8,A0,J7,B4,L4],[a0,a7,a8,a4,a1,a3,f2,c8,h1,d O J,f G S,d O D,d E J,e B T,c O S,e D B,h G J,j I A]), ([G8,J7,B4,A0,B8],[a0,a7,a2,a6,b0,a8,a4,a1,a3,j E F,f2,j I D,j I K,c8,b6,n1,f4,d D S,n8,g2,a S S,a O S,c0,b O D,b F O,h B E,a S Q,a O R,f B L,c O J,j I E,h E B,d0,j G O,l9,d G D,d I O,h S R,d1,h G K,e4,c Q M,d E E,j I L,c G M,h E D,x6,h S S,e0,c K T,d D I,e B T,o0,f1,f I A,f M J,c J J,l5,g Q M,g Q D,d Q S,i B Q]),
  ([J7,B8,A0,B4],[a0,a7,a2,a6,b0,a8,a4,a1,a3,f2,j I D,j I K,j I M,c8,b6,n1,d D S,n8,h1,g2,v8,c0,b O D,d O T,h B E,e4,d9,f B L,e1,j I G,h S S,d0,d G D,d I O,h G K,h A E,c Q A,c G K,d O D]), ([B9,N F K M,G9,A4,A0,B4],[a0,a2,a6,a5,a4,a1,i L I,f2,g7,d I L,b6,e4,d D S,e D A,e Q E,c0,d I O,d9,f B K,d0,i E F,b J D,b Q Q,l9,d1,l2,i F J,b L B]),
  ([A8,G1,B8,A0,O4,N G J L,P K M R,P E F M,G4],[a0,a7,a5,a4,a1,a3,h T A,b R K,h J B,c8,h S S,f4,g2,d1,f B I,e Q T,d K F,f1,i B K,d J B,i D K]), ([X3,Y4,B1,A0,G8,B4,B8],[a0,a7,b0,a8,a4,a1,e5,f2,g T I,j I M,f4,h5,d K K,d K L,v9,w2,g T J,l4,c L S,f M F,g R Q,w4,w1,f S O,f K B,f F B]),
  ([P F M Q,B1,A0,G8,B4,B8,P E F M],[a0,a7,a2,a6,a4,a1,e5,f2,j I M,h D K,c8,b6,a O D,c0,a O B,d7,d2,b O O,i A M,h E J,j I S,e Q O,i B Q,c J O,d Q S]), ([E7,B8,A0,B4],[a0,a7,a2,b0,a8,a5,a4,a1,a3,e5,f2,j I O,n1,f4,d D S,n8,u6,a O D,v9,b F A,a O B,e O A,c G J,c G K,c G M,b G O,g T K,h A E,j I Q,h4,q5,d G Q,d G R,v8,g T I,j I T,x6,e0,j I R,e B T,o0,j8,l3,d G A,f I A,d0,i0,f1,c J J,d G D,l5,d Q S,g Q D,i B Q]),
  ([G8,B8,B4,A0],[a0,a7,a2,a6,b0,a8,a1,a3,j E F,f2,j I M,j J A,o2,h5,g2,a S S,t1,i J K,e L I,u9,o0,e Q E,f M A,j5,d G Q,d G T,e0,g S O,x6,w1,j I T,f K B,c A J]), ([P D I J,E0,I8,A0,Y6,A8,B8,B9],[a0,b0,a1,a3,e G D,g I M,g2,c2,f M A,g T A,c A I,w1,f K B]),
  ([B8,B4,A0],[a0,a7,a2,a6,a8,a5,a4,a1,a3,e5,f2,j I O,j J A,j J B,c8,b6,h5,d D S,n8,u6,g2,v9,a K T,e L D,v8,c0,h3,i A L,b F A,e K S,e K T,a K R,b F E,g7,d9,b G O,d O T,e1,j I Q,c I Q,f9,h A E,j I I,j J D,q4,t1,d F J,w6,h S M,d I G,d0,h T L,j I F,d I A,g E I]), ([M5,E9,A0,B6,B4,D8,A8,F7,K1,U5],[a8,a5,a4,a1,a3,f2,j J E,c A R,c A L,n1,c J R,c J O,d D R,d D S,h1,e3,d A E,f M J,q9,a R M,c E T,d D B,q3,d R B,h L A,j I F,e A R,e O I,h S F,f A R,h S M,f L S,i1,d Q J,l0,g R F])
]
private def rsA20 : List (List Lit × List Cid) := [
  ([E9,B6,A0,B9,B4,U5,F7],[a0,a2,a6,a8,a5,a4,a1,a3,e5,x3,j J E,c J K,b6,n1,b B D,c J R,e4,c J O,h5,d D S,h1,a F Q,b O B,c0,h3,q9,a R M,d D F,e A B,i7,c I B,d9,q3,d R B,e1,f9,j J F,d R R,f E E,f F T,z2,c L L,z5,h A G,e M O,h G O,o5,f6,g E E,f A R,a G M,t0,o6,e O I,e7,m0,f E D,c K B]), ([B6,F7,B4,B9,A0,G6],[a0,a7,a2,a6,a8,a4,a1,x3,j J E,g7,c8,b6,n1,c J R,c J O,d D R,h A I,c0,h3,a R M,e A B,e3,j J G,d9,d R B,e Q I,g E G,g I M,e1,o5,e A G,t9,e Q J,a D Q,t0,i F D,c D O,d D B,e O I,f O S,e7,m0,c A L,c K B,f E D]),
  ([K6,K0,M8,G6,W1,A7,D8,D1,I8],[a8,a4,a1,a3,f K B,b3,h G O,z5,f G M,f K L,e7,m0,f E D,c K B]), ([L2,W1,Y5,D8,D6,D1,N B D O,G6,A7,U5,M8,I8],[a8,a4,a1,a3,b L D,d D B,f6,b3,b L B,j J J,d A J,z3,c A L,f O D,f S Q,e7,m0,f S K,z6,h O L,h O Q,d D K,q4,f S B,f F J,f K G]),
  ([P D I J,G9,D6,B4,G6,A0,B9],[a0,a7,a2,b0,a8,a5,a1,a3,d I T,j E E,j J E,g7,d T T,e Q F,g I M,t0,g E G,n1,b D B,h5,d D R,h A I,j3,h1,d A E,e1,d R A,g Q T,d E D,e Q J,g T A,f Q D,a R A,b O E,w4,w1,e Q A,e Q L,j J K,h A G,h L A,h Q T,z2,d D D,f S Q,i1,f E E,h Q L,c B E,c A R,f K F,f R R]), ([W1,D2,A0,A8,A7,S3,S1,P B F L,W2],[b0,a8,a1,a3,f2,c2,b3,f J T,b G S,l0,x1,g T A,f K F,w4,c B E,f S Q]),
  ([M5,A7,A0,A8,G9,F7,D6,B1,A5,D8,E9,K1,U5],[b0,a8,a5,a4,a1,a3,f2,t1,c A R,c A L,c J R,u6,f0,b3,f M J,d J O,a G Q,a R M,c E T,d D B,y8,a E A,h L A,g G D,b G S,e A J,a R A,x1,e Q A,d Q F,h Q T,o6,i1,f R A,f R R,j J M,w1,g S F,g S T,d B B]), ([F1,D2,A7,K6,A2,B1,R6,G5,G9,B4],[a8,a5,a1,g I J,g G D,b A A,n1,h A G,d B O,z2,d Q F,f B T,o6,d T L]),
  ([D2,J5,D8,K6,L4,F8,A7,D6,A2,B1,R6,G5,G9,B4,A5],[a8,b G G,b A A,j J Q,n1,b A K,d D B,f6,q4,g D K,g R R,g S J,d T L,z5,f F Q]), ([J5,E9,F7,D1,D6,G6,B9,K6,L4,F8,A2,G9,B4,A5],[a0,a2,a6,a5,a4,a1,a3,c J K,t0,b6,d A E,d D R,f0,c0,a G Q,d9,y8,e1,g T A,f9,j J R,t5,h L A,m0,l7,a G E,f6,c K B,c I Q,m2,g S J,q4]),
  ([G9,F7,G6,A0,B4,B9],[a0,a2,a6,b0,a5,a4,a1,a3,e5,j E E,j J E,j J I,g7,t0,b6,c J R,h5,d D S,h A I,j3,h1,a F Q,d A E,c0,d0,c G G,i7,c I B,d9,j J L,e1,a G S,f9,a G R,j J O,j J S,w4,w1,a D T,f E E,j J K,z2,h A G]), ([F1,Y7,A8,K1,P F R S,A0,M8,G2,G5,N D F O,B4],[a6,a5,a1,a3,g J O,d D R,h A G,h1,d E K,c E T,z2,f D Q,f E E,d T R,c A R,g R F,l0]),
  ([F7,G6,B4,A0,B9],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,e5,j E E,j J T,g7,b6,n1,c J R,c J O,d D R,h A I,j3,f0,a F Q,c0,a R M,a G Q,c I B,d9,y8,e1,t9,h R M,f9,a Q J,g E G,b J K,e B S,e Q A,b J J,f L I,f L M,j K A,d D B,w0,f M J,g J L,c A L,z5,f F T]), ([Q1,K6,U5,M7,I3,A2,B7,E4,A8],[b2,a1,b A R,b G O,c T L,b G Q,e B R,a E S,f E L,f E O,i7,c K T,g G K]),
  ([D2,A3,A7,D8,L2,A0],[b0,a8,a1,a3,j B B,f2,e2,b3,a B B,d O F,v9,f E L,b G S,b A A,e B L,f L Q,b A E,f I M,d0,e B S,a B J,f6,d S E,h F L,f M T,c Q R]), ([A3,A7,G6,D1,D8,L2,A0],[a1,j E E,j K E,e7,m0,d M S,c M T])
]
private def rsA21 : List (List Lit × List Cid) := [
  ([K6,L2,D1,B7,U5,G6,A0,B9],[a0,a7,a2,a6,a8,a4,a1,e5,j E E,g7,c8,b6,c T O,c T M,c0,h3,d9,e1,f9,b L D,d D B,b L B,d A J,j K D,g G O,t0,j K F,i7,g D K,g E K,g G K,o5,c K T,a I K,f B T,f I B,d T L,e D B,e7,d0,d R I,d D K,h O L]), ([B5,F8,G6,E9,B7,A5,L2,D8,Y9,A0,A8,D1],[a0,a7,a2,a4,a1,b L D,j E B,h K T,v3,c T M,g G K,m0,b L B,d A G,b B K,d A J,m1,b B J,g G O,d1,c I J,d E R,f8,b E A,h O L,g G M,d D K,f I F,d0,i F F]),
  ([L2,E5,A0,B9,G6,D1,U5],[a0,a7,a2,a6,b0,a8,a4,a1,a3,f2,g7,e G D,c8,b6,j2,e2,b3,c0,h3,l5,d9,j K G,e1,a A R,f9,u1,c D D,b L D,d D B,g G K,j K I,b L B,g E K,a Q K,o5,a Q L,g D K,e B J,f A B,f E M,d0,i O O,c J J,d D K,e B S,g Q M,f L G]), ([G6,B4,A0],[a8,a5,a4,a1,a3,v8,j E E,j J E,n1,d D S,h A I,j2,h1,j3,j K B,d A E,l5,j K J,g G S,h A G,h L A,y8,w5,b7,f E M,d O D,h S M,e B L,c I B,d0,g G L,i1]),
  ([B7,F8,G8,A0,E4,D2],[a0,a7,b2,a2,a6,b0,a8,a4,a1,j F I,g E K,a Q K,c8,g D L,b6,c J O,d K K,a Q L,h3,g D K,e B J,e T O,f A B,f E M,d L B,j5,i O O,c J G,g E F,e B S,d D G,f L G,g Q L]), ([Q2,G2,M1,A2,F7,E4],[a0,a7,b2,f M J,b A R,g E G,f L S,d Q F]),
  ([O6,F8,D2,A0,B4,E4,O4],[a0,a7,a2,b0,a8,a1,j B K,b A A,j K K,e O E,e T O,e T Q,n1,h5,d B O,j K L,v5,e0,d2,a R O,l5,f3,a R M,j K M,c K R,g E F,a R A,e Q A,h R G,i O O,h D O,d T O,c A M,f D M]), ([M4,K6,A0,L4,D5,E2,F4],[a7,b0,a5,c6,e M L,f K A,j5,w1,j4,g R O]),
  ([K6,E2,K4,A0,D2,N A D F,A7,E8,L4,D5,F4],[a7,b0,a8,a3,j K Q,b3,c L I,f F Q,f G M,e O O,f K L,j5,w1,d E I,g S I]), ([Q2,K5,D2,A0,O9,E4,A7,F7],[b0,a8,f2,f O D,f M J,c5,g S R,f S Q,w4]),
  ([F8,E8,D2,A0,B4],[a0,a7,a2,a6,b0,a8,a5,a4,a1,v8,j F I,b A A,c8,g T L,b6,n1,h4,i5,c7,h5,b A B,o1,c0,a M E,j K L,j K O,a I Q,a T L,d7,a R O,l5,d A S,g D K,v7,d2,a Q M,d T L,e O I,e O J,e Q A,h D L,j K R,h9,j K S,c A M,h D O,f3,i6,e0,d A T,e O F]), ([F7,F9,K0,M1,A7,O4,D9,B4,A0,L3],[a0,a7,a2,a8,a5,a4,c J Q,d A Q,d A R,c L F,f2,j K K,f4,a R G,o1,a F L,q7,b R B,c G R,d K D,h D O,f3,f9,i6,e0,d K Q,c J M,d A T,b Q A,f1,g J Q,e O F,d Q T,o6,c K A,d Q F,d Q I,g O Q,h S E]),
  ([A8,I6,B7,A7,D2,A0,K0,O4,D9,L2],[a0,a7,a4,b G I,f2,d A R,f4,i6,o1,f9,d A T,d K Q,e B K,f1,f G L,f A I,c K A,g Q F]), ([I6,F9,D2,B4,A7,E8,A0,K0],[a0,a7,a2,a8,a5,b A A,v0,b G G,f2,j K T,h T O,w8,c7,b A B,d B O,b A K,a L I,j L A,v7,l5,e B Q,e O O,j L B,b Q R,f3,i J D,d M T,f G R,h B B,c Q L]),
  ([F9,E2,A7,B4,E8,A0,D2,K0],[a2,a8,a5,a4,v0,d E B,f2,b A A,j K T,j L D,c7,b A B,j5,e0,a L I,j4,f3,h D O,c G R,v9,f B M,h G M,d S E,c Q L,f M T]), ([O8,A7,E8,A0,D2],[a0,a7,a2,a6,b0,a5,a4,a1,f2,b6,f4,c0,d7,d2,b O O,e B M,e O J,h R G,f A I,f G L,o6,e B S,h S G,b R I,c J S,d Q J,b R G,g R E,j4,c J O,g Q O,f L G])
]
private def rsA22 : List (List Lit × List Cid) := [
  ([A7,E8,D2,B4,A0,K0],[a2,a8,a5,j B B,f2,j K T,j L F,n1,c7,j L D,j L E,e0,e B L,f3,f E L,h D O,c G R]), ([D6,D2,A0,B4],[a0,a7,a2,a6,b0,a8,a5,a4,a1,e5,f2,j K K,b6,w3,q7,j9,c0,f6,e4,d7,c7,j K T,j L G,d2,e B J,e T O,f E L,e0,c G R,f3,h D O,h E F,h R G,a O D,b J K,e B S,e Q A,a O B,b J J,f J E,f L G,d T R,c J O,g R E]),
  ([D2,B4,A0],[a0,a7,a2,a6,a8,a5,a1,a3,i L I,e5,f2,j K K,j L I,n1,d D S,d D T,o2,i E F,f A R,d0,b S B,e B L,j8,f A I,f E L,e0,h S L,b M A,c7,g4,e D A,e Q E,b9,i F J]), ([B9,B4,A0],[a0,a2,a6,a4,a1,i L I,f2,j K K,j L J,b6,e4,d D S,j3,o2,b G Q,c0,b M E,j9,e D A,e Q E,b G O,d9,b M D,d0,i E F,b M A,b M J,g4,d1,c Q M,i F J,f G S]),
  ([A3,E8,A2,D1,F4,A9,I3],[a0,a7,a2,a6,a8,a5,a4,d M S,v9,b6,c7,x0,c O O,c0,b A E,h M A,f3,e0,e B T,h B J,f G S,c Q L]), ([N D E J,A8,B4,A0],[a0,a7,a8,a5,a4,a1,e5,f2,j J E,j K K,j L J,j L K,f4,b D B,d D S,q7,t5,v3,e7,c Q L,c7,j B L,e0,h R L,j L L,e T G,i J Q,c G G,c I D,d0,c I S,a L J,b B Q,f6,a Q S,f9,h G D,h L J,d K Q,e L G,f1,i B Q]),
  ([P I L R,M6,A8,D6,A9,A5,F3,A0],[a4,a1,e Q O,i B Q,j G A,c J O,g G J,e L G,d Q S,d B Q,h Q A,g Q J,c J B]), ([B7,S2,D6,P D F M,A5],[a1,g Q B,g G J,d B Q]),
  ([S2,S3,D1,A2,D6,A5,E8,B5,A8,K0],[a0,a7,a8,a5,c R Q,h O J,h O I,c8,m5,c7,o1,i A G,e0,o0,i J Q,o9,c J B,e O O,j L Q,v7,l5,c J M,m2,e A A,z3,f F T]), ([A8,B4,A0],[a0,a7,a8,a5,a4,a1,e5,f2,j J E,j K K,j L J,j L K,j L M,c8,f4,b D B,d D S,d A F,t5,v3,e7,c7,d J T,b R B,j B L,i6,e0,b R K,d K D,h R L,j L L,b B T,e M L,j8,i J Q,d1,b Q A,c G G,b D M,c L I,d0,c I S,d E G,i1,j L R,j L O,d I K,w2,f1,d T M,e L K,e O D,h L I,d E L,c E S,c D L,e L G,h R K,h R B,c D R,d L Q,e O O,i D K,v7,i B K,e A M,d I B]),
  ([X3,B7,G1,A4,I6,G8,F3,A5,E8,U9,A0,I0],[a0,a7,a2,a6,b0,a5,a4,a1,a Q K,i L I,j G A,c8,b Q B,e B T,b6,q7,h4,i5,d K A,f4,c E G,e7,b Q A,c0,f I A,d I K,w2,d7,c J G,e L K,e O D,h L I,d2,g K A,c I K,d S S,i A M,a D T,h M I,w1,e L J,g S L,v7,e O O,o9,f M G,c K R,e M A,c D E,h B T,h D A,g R J,h R O,h R Q,d K T,c I S,i D O,g S K]), ([B7,I6,D1,F3,G1,A9,P I L R,A4,A0,G8,E8,U9],[a0,a7,a9,a2,a6,a4,a1,c G G,f2,d A F,j8,b L G,b6,c J O,j L T,d A I,c0,i B Q,d Q S,e L G,h M A,c I K,g J T,g Q I,h T K,d A O]),
  ([I6,F3,A0,B5,G1,G8,P I L R,D1,E8],[a0,a7,a2,a6,b0,a5,a4,a1,e5,f2,d A F,o0,b6,c M Q,f4,b G Q,t5,e7,c0,b G O,j B L,d7,c J A,j L L,d2,j M A,e Q O,w2,e O D,c I K,v6,e A D,g S S,f G B,w4,c B J,f S T]), ([I7,J6,I8,A0,D1,B5,G1],[a0,a7,a2,a6,b0,a4,a1,f2,v6,b6,e7,c0,h M A,d7,b A F,d2,b A E,g S S,w4,w1,f S K,f K B,z3]),
  ([E1,F7,E4,F6,U7,A0,A9,D5,R7],[a0,b0,f2,d R I,f S K,c A M,w4,f M J,g S O]), ([J6,G3,A0,E8,I0,D1,I8,B5,G1,N K L S,P I L R],[a0,a7,b0,a8,a5,a4,a1,f2,j M D,e Q O,g Q S,i5,e7,b4,a T G,c E K,c K D,b R G,a T F,j4,j M E,h O K,h O O,d D G,v7,m2,d T S,g S O,f E D,w4,c A M,a I F,f O T])
]
private def rsA23 : List (List Lit × List Cid) := [
  ([F3,P I L R,G8,A0,E8,G1,D1,I8,B5],[a0,a7,a2,a6,b0,a8,a5,a4,a1,e5,f2,d A F,j M B,c8,b6,b S Q,q7,i5,d K A,b G Q,t5,e7,v5,c0,h3,i D D,b S O,b G O,j B L,d7,d K B,c J A,c J E,j L L,d2,f B D,c G G,i A M,b R E,j M F,c E G,g E Q,c I K,h M A,h M I,h M O,a Q O,d S S,e L G,g E I,a D T,i B Q,v7,w1,g E R,g S L,o9,f M G,c K R,g E L,c D E,h D A,e L M,g R J,i D G,h R O,d K T]), ([B0,G8,A0,B3,A9,A5,B1,A4,I0,G1,E8],[a2,a6,a8,a5,a4,a1,a3,f2,a G G,b6,i5,b3,f8,i J Q,c0,l5,h O K,v5,h M A,g G J,a T F,c G R,g E L,i J O,d D G,j5]),
  ([L6,K9,M6,A0,A9,D5,E8,U7,N G K R,I0,J0,E2],[a0,a7,a8,a5,a4,a3,f2,d L E,j5,b3,g E Q,d D G,j4,l5,h O O,v7,m2,d T S,g R I,f E D,d R D,c A M,f O T]), ([K9,J0,E2,A0,D1,S2,D5,E8,F0,A9,U7,N G K R,I0,P F G O],[a0,a7,a9,a8,a3,f2,v8,b F B,b3,y0,b L G,j M J,d A I,e O O,o0,v7,m2,l5,g Q A,d A O,h T F,h T K,d Q S,g J T]),
  ([I6,S2,J0,D1,N K L T,A0,Q2,E4,I0],[a0,a7,f2,e O D,o0,h T O,h T I,f M J,d A O,l5,g Q A]), ([B4,A0],[a0,a7,a9,a2,a6,a8,a5,a4,a1,i L I,e5,f2,j J E,j K K,j L J,j L K,j L S,b6,n1,h5,d A E,q7,b L G,d A F,t5,v3,e7,i5,f3,i E F,c0,h3,d A I,j B L,f6,d7,j L L,d2,c G G,h R A,j M I,b M G,j M G,d A L,b O O,h O D,h O I,h D O,v6,o9,c G R,c E K,c I K,c K D,i J O,j M K,d R I,e A K,c A M,i B J,j M L,d L B,j5,g E Q,j4,l5,j M E]),
  ([D1,E4,E1,A0,A9,F6,G1],[a0,a7,a2,a6,a8,a4,e5,f2,j M M,b6,i A B,a M T,d O F,c0,a M S,c G G,d7,l5,e L E,d2,e M G,v6,a T G,c E K,c K D,a T F,j M E]), ([W1,I9,I0,G3,J1,E1,A2,W2],[f K E,f J T,x9,f Q B]),
  ([E8,A9,I0,E1,A0,L6],[a0,a7,a2,a6,b0,a8,a5,a4,a3,e5,f2,j M M,e R G,b6,v5,b F F,i5,c7,b3,d O F,e0,d T E,e M F,g I S,g K B,x6,f3,j5,e O A,j4,b E L,j M O,a S O,e L B,h E T,h F A,h I R,c D A,g4,c M I,d1,a J T,h E G,j M Q,w1,g R O,f F M,f M F,x9]), ([A9,E1,I0,A0,L6],[a0,a2,a6,a8,a4,a1,a3,e5,j M M,j M R,b6,c2,e2,b3,a M T,e4,c0,d T E,e M F,d9,d0,e1,j9,e M Q,m0,h A O,e L E,u1]),
  ([Q2,E4,F6,A0],[a0,b2,b0,a8,e5,f2,j M M,b A R,i A B,a M T,a J F,a M S,f S M,l5,w4,f M J,g S O]), ([O5,E4,D8,D5,G9,R7,M1,A0],[a0,a7,b0,a8,a1,a3,e5,j M M,w1,e I A,e2,b3,e M B,f K I,e M F,f K K,f S M,g J K,g T O,d0,a E I,z0,e Q A,f6,c F J,f K A,h F L]),
  ([J8,J5,D6,A4,E4,G9,B9,D8,M1,D5,I4],[a8,a1,a3,n4,z0,d3,h5,b3,z5,d R J,d T E,g T O,g T R,f6,c D I,g R R]), ([E4,B9,D9,M1,A0,F6],[a0,a7,a2,a6,b0,a8,a4,a1,a3,e5,f2,j L K,j M T,g7,b6,i A B,e4,i A A,u6,c2,e M B,a M T,d O F,c0,e M F,g J K,d9,d0,e Q A,e1,d J O,j9,h R D,h R M,f9,c E M,c K F,j O A,j O B,x7,c A L,g T M,g T Q,g S F,a L Q,o6,d Q F]),
  ([B9,D9,A0,B1,F6,M1],[a0,a2,a6,b0,a8,a5,a4,a1,a3,e5,f2,j L K,j O D,g7,b6,i A B,i A A,c G B,f0,c2,a L I,a M T,b B E,c E T,z2,c0,e M F,g J K,a M S,b B D,a E E,a J E,d9,d0,e Q A,l5,f K K,x7,e1,h R D,w1,h R M,f9,g S O,j J O]), ([B0,M6,A0,F6,P D J K,M1],[a0,a8,e5,f2,j M M,i A B,d Q F,g J K,g O O,d Q I,h S E])
]
private def rsA24 : List (List Lit × List Cid) := [
  ([J5,E8,A0,D9,W9,G1,F6,M1],[a0,a7,a2,a6,b0,a8,a5,a1,a3,e5,f2,j M M,g S O,b6,i A B,i5,e7,e M B,a M T,g R L,i2,d T E,e M F,g J K,j M T,a T L,a M S,y0,g O E,e Q A,v7,l5,b K B,h R D,a G S,z4,c K F,c J S,j O F,o6,d T L,g S G,h B R,h B S,c A M,c D J,j K R]), ([E1,I0,L6,A0],[a0,a7,a2,b0,a8,a5,a3,e5,f2,j M M,j M S,b F F,b3,e M B,x1,e M F,g J K,j5,e Q A,j4,i O O,j O E,c K F,b Q I,c7,e0,b Q R,f3,j O G,w4,w1,f S M,n4,z0,c L I,f K A,h F K]),
  ([W1,I9,I4,R3,I0,G3,E3,A2,W2],[a8,a3,f J T,b3,f Q B,f K K,x9,f G I]), ([I0,L6,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,e5,f2,j M M,j O I,b6,d I J,v5,b F F,e2,b3,e M B,a M T,c0,b G S,d T E,e M F,g K B,a M S,h L T,h M D,m0,j5,d0,l5,g4,d2,j4,j9,d1,e M G,h O O,e4,c M J,d B F,d G Q,e0,x6,f3,v6,j O J,w1,g S O,m2,i0,c K D,x9,e L B,f F M,c D A,g R O,h E G]),
  ([E8,E9,F7,K3],[a5,v8,q5,c L S,i0]), ([I2,P A B F,Y9,D8,J5,O7,D6,A4,B1,O3,I7,R6,K3],[a F D,b F D,c K B,c I Q,g I F,h A M,c B T,f6,h E M,g S J,g R R,c M K,f F M]),
  ([B1,J5,F6,K3,A0],[a0,b2,a2,a6,b0,a8,a4,a1,a3,b F D,e5,f2,j M M,f B F,g S O,b E S,b6,i A B,i A A,c2,b G D,a M T,d O F,g R L,i2,c0,d T E,e M F,g J K,b G E,a M S,g R T,g O E,d0,e Q A,l5,c J K,i0,j O L,a J R,c B A,c L T,h T R,c M L,h S K,e1,b J F,g T A,h R M,h S L,i A F,l3,j O M,f M A,f O L,u1,a T E,b A I,j J O,x7,a I L,a I O,c M G,j O E,x1]), ([J5,F6,K3,A0],[a0,a2,a6,a8,a5,a4,a1,a3,e5,f2,j M M,j O O,b6,i A B,b F E,i A A,u6,f0,g2,c2,a M T,g R L,c L R,d A E,q5,o7,c0,d T E,e M F,a M S,g7,b9,d9,d0,l5,l9,e1,d J O,a G Q,f M A,g T A,h S L,i A F,g R M,y8,c K J,w6,g S M,d I G,g I G,c B T,h D G,h D T,g S T,f Q T,f R B,z2,c B F,g I D,f B S]),
  ([Y0,E4,A0,V4,P I J M,D4,M8],[a0,a2,a6,a8,a5,a4,a1,a3,e5,j M M,b6,c L R,q5,g2,c2,e2,b3,a M T,c0,f E F,e M F,d9,c B F,d0,e1,e M Q,f9,f R M,i T Q,d I G]), ([I2,B1,D6,O3,G4,G0,K3],[b F D,c K B,c K J,h A M,h I T,f6]),
  ([L6,A0],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,e5,f2,j M M,j O K,b6,f0,c2,e2,b3,e M B,a M T,b A T,b F E,c0,h3,b D E,e M F,g I S,g J K,g J S,a M I,d7,n2,j5,d0,e O A,d2,d G T,e M G,j O Q,w4,w1,a G O,f S M,a D T,f K K,c I J,a J E,z0,c L A,a Q B,z2,f K D,j O R,f G K,f M S,l4,c B A,h S I,f G I,e1,e M Q,t9,f9,c M K,j O S,a B K,i3,j O A,c M M]), ([K3,B1,A0],[a0,a7,a9,a2,a6,b0,a8,a4,a1,a3,b F D,e5,f2,j M M,j O T,d F L,b6,b S Q,h1,c2,e2,b3,a M T,o0,j8,b L K,c0,b S O,b D E,g I S,g J S,a M S,d0,b L J,g9,e M J,e O A,l5,h J G,c J K,i0,j O L,a J R,c B A,c M D,d9,j6,a K D,b G A,e1,b R R,e M Q,f9,c M S,j O E,j O O,a T S,w4,w1,f S L,a D T,j O S,f G A,c M K]),
  ([G6,A9,Y9,I0,P K M O],[a8,a1,a3,e R E,m0,b3,u1,e L E]), ([D8,I2,N E I K,E3,N B F G,O4,L2],[a8,a4,a3,b L D,d K O,b3,b L B,i6,l3,c L D,g T T,x7,z3]),
  ([D1,G1,F9,A9,I2,Y9],[a8,a3,c K D,u1,b3,v6,e L E]), ([I2,B1,A0],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,e5,f2,j M M,j O T,j Q A,c8,b6,e2,b3,a M T,b R A,o0,e T O,j8,o1,c0,d T E,g I S,a M S,c K F,d0,e M D,d7,e O A,l5,j Q B,d2,b E L,c J K,i0,q7,j9,e M G,a I G,e4,z2,c7,j Q D,f9,x6,f3,j Q E,a S O,t1,h E T,h F A,e R Q,c D A,g4,x9,c M I,d1,f F M,h E G,e M L])
]
private def rsA25 : List (List Lit × List Cid) := [
  ([D4,B1,A0],[a0,a7,a9,a2,a6,a8,a4,a1,a3,e5,f2,j M M,j O T,j Q A,j Q F,b6,e2,b3,a M T,b Q B,b R A,o0,j8,h T M,d T E,a M S,b Q A,d0,i A Q,l5,m2,v7,y5,d B K,e4,b I Q,j9,j O E,j Q B]), ([A9,B1,A0],[a0,a7,b0,a8,a1,a3,e5,f2,j M M,j O T,j Q F,j Q G,e2,b3,a L E,j8,a I O,e O O,h L J,x2,d0,f S M,f8,h L A,w4,o9,f6,g R L,h O I]),
  ([B3,J5,E8,K4,D5,D9,W9,A0],[a0,a7,a2,b0,a8,a5,a4,a1,a3,a L F,f2,j M M,j O T,e O E,i5,d B D,e7,b3,g R L,e O O,f A K,i J Q,d A R,a Q Q,j L F,d T E,d T L,f M G,i A F,e Q A,b K B,f3,z4,g S G,h B R,h B S,c A M,c D J,j K R]), ([J5,W9,E8,K4,D5,D9,A0],[a0,a7,a2,a8,a5,a3,i J J,e5,f2,j M M,j O T,j Q J,i5,b3,a M T,g R L,e T O,h L K,d T E,g J K,y0,o6,c R J,g D K,i E A,d Q F,d Q I,i A F,c D E,a L Q,h S E,f3,b J G,h D A]),
  ([O5,E8,A0,D5],[a0,a7,b0,a8,a3,e5,j M M,j O T,w1,e I A,b3,e M B,e B T,f K K,f S M,a E F,z0,c F G,f K A,h B B]), ([G8,D9,A0,K4,D5],[a0,a7,b0,a8,a5,a1,a3,e5,f2,j M M,j O T,c8,q7,e2,b3,a M T,b Q B,e T O,f A K,h L K,b B O,o1,g J K,b Q A,d0,a O G,e Q A,f6,j9,d Q T,h R J,c J S,c7,j Q L,e A F,g R L,j Q K,y0,b Q R,c E I,i A G,d A T,e O F,o6,d Q F,d Q I,g O Q,h S E]),
  ([B1,A0],[a0,a7,b0,a8,a5,a1,a3,e5,j M M,j O T,j Q F,j Q G,j Q I,b S Q,e2,b3,j8,h L K,j Q M,b S O,b D E,d0,v8,e M J,j O E,j6,j4,b R R]), ([A0],[a0,a7,a9,b0,a8,a5,a3,e5,f2,j M M,j O T,j Q O,b3,e M B,b A T,b R A,b F F,q5,d F G,j E F,b D E,g J S,b F E,g7,j O Q,b L O,n2,w4,w1,b L J,f S M,a D T,f K J,z0,c E T,f K D,j O R]),
  ([E9,F7,F6,B9,P J M O,J1,O5,E3],[a0,a2,a6,b0,a8,a5,a4,a1,a3,d5,a G S,h2,c J K,i A B,e4,c2,g0,d8,w4,b D E,d1,f9,f S Q,l2,c J T,j0,o7,m1,f S S,i0,d K R,c L T,m0,b M E,o2,q2,e S M,g J I,o4,a G B,d3,e M E,e M J,i D S]), ([N B D O,G6,I4,J1,E3],[a0,a2,a8,a5,a4,a1,a3,d5,b3,g0,f S M,f S Q,d1,m0,l2,o7,m1,f M S,c L T]),
  ([F7,P J M O,O5,J1,E3,B9,F6,P A F J],[a0,a7,a2,a6,b0,a5,a1,a3,d5,j Q R,e J M,g2,c2,g0,d8,e Q E,g E D,g I M,a E R,e Q G,o2,e M Q,e G Q,l2,g6,m1,j Q S,w4,f D E,f I I,y6,m0]), ([I0,G6,A1,B3,X4],[a2,a8,a1,a3,d5,m0,c2,b3,d8,f I I,u8,e G Q,f5,g I K]),
  ([K3,P J L O,P D J R,F6,E3,A1,E9,I2],[a0,a7,a2,b0,a8,a5,a4,a1,a3,d5,c K B,c8,i A B,f4,g2,g0,d M J,d1,l2,o7,m1,t1,y6,c R E,b T A,f E S,m8,j7,e I S,e S T,h J I,f D G,a S D,d S A,f T F]), ([P J L O,E3,F0,F6,B9,B3,X4,I2,O5,J1,P A F J],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,d5,b O A,i9,i A B,a R Q,e4,c2,g0,b Q L,a R K,a R R,b R J,d1,j Q T,o7,a I E,e G B,w4,j R B,j R A,b M E,o2,d L I,q2,e S M,o4,e G J,i D S,e J A,e M E,f M O,j7,f5]),
  ([G8,E3,F0,F6,N J L O,O5,J1,B9,P A F J],[a0,a6,b0,a8,a4,d5,j E F,b K G,o2,d K K,i A B,i B R,a R Q,w0,e S M,b M E,a R R,j Q T,q2,a I E,i B T,w4,e G F,e J A,g E O,f M O,f5]), ([I0,G6,O5,J1,B3,X4],[b0,a8,a1,a3,j R A,m0,b3,w4,f S Q])
]
private def rsA26 : List (List Lit × List Cid) := [
  ([E3,F6,I2,O5,J1,B3,X4,F0,B9,P A F J],[a0,a7,a2,a8,a5,a4,a1,a3,d5,j R D,a S I,i A B,f4,c2,g0,d8,d K K,j R E,d M J,d1,j R F,l2,o7,c K B,m1,e L A,y6,c L T,c R E,f I O,f Q A,e B F,d R D,g6,b T A,j7,m8]), ([F6,B9,I2,R8,O5,J1,B3,X4,F0,P A F J],[a0,a7,a2,a6,a8,a5,a4,a1,a3,d5,j R G,g7,a S I,i A B,a R Q,f4,e4,c2,d J D,u0,g0,d8,g1,h A E,j3,a R R,a S F,b R J,d1,f9,b J E,c S L,d I L,h Q K,a S G,d I M,b D S,l2,o7,h8,e K I,e Q E,j1,a Q T,b D T,b L B,o4,t1,n8,a Q E,c F O,l3,f O J,f F L,f G E,i0,e A E,d Q R,i D S,b T A,b T Q,d S K,e E O,f R T,h G G,a O L,a M B]),
  ([K3,A1,R8,B9,B8,P D J K],[a0,a7,a2,a6,a8,a5,a4,a1,a3,d5,a R B,g2,c2,b3,g0,d8,a O T,d1,a Q A,l2,o7,m1,y6,f D E,f E S,e G B,e G M,f Q G,t1,d I L,e J J,b T A,h A E,g6,m8,j7]), ([A1,B8,R3,P D J K,B9,B3,X4,R8],[a0,a2,a6,a8,a5,a4,a1,a3,d5,j R J,e4,b3,d8,b F F,j R A,o2,h T E,e G M,e Q E,e S M,a G I,f E S,t1,f5,c F O,b T A,j7,n8,m8]),
  ([P K M O,B9,R3,Y1,B8,L7,N B D O,J0,F7,P D J K],[a0,a2,a5,a1,d5,b Q G,g J I,e Q E,e S M,h T Q,b K Q,d F G,d J D,a G B,b L E,i0,j7,t1,c B D,c M B,v1,n8,h G S,d T E,e M M,f F M]), ([B9,O5,I2,D4],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,d5,b G D,c8,a R Q,c2,b3,u0,g0,d8,b G E,a R R,b O D,d1,a R J,b I M,l2,c F T,c M J,c S B,o7,a S E,b I L,m1,a E R,a J T,t4,c K O,j R I,h0,h Q B,g I A,j1,j R K,l5,w4,a G E,f S Q,z7,j R L,d I L,o2,h A E,m0,j Q S,c L T,g6,i0,e M Q,g E D]),
  ([B2,O5,Q3,R3,F0,O4],[a0,a7,a2,b0,a8,a5,a4,d5,b J B,c8,l9,f4,u0,d8,o1,d1,i6,e0,i Q T,o7,c Q G,t3,e B A,f M O,j7,f G I,f5,z7,c B I,w4,h Q J,f S R]), ([N B D O,I6,Q3,R3,N I K M,Q6],[a0,a7,b2,a2,a5,a4,d5,a I E,c8,o0,l9,b J L,f4,u0,c J M,o1,d1,d J E,e A A,o7,b J B,f G A,i0,c B I,c B D,f S R,h Q J]),
  ([X5,B0,B3,S4],[a0,a7,a2,a4,d5,c8,f4,u0,d M J,h O M,h Q F,e F J,c1]), ([J2,I6,N I K M,N E I K,I2,B3,F0,A1,G8],[a0,a7,a2,a4,d5,f5,c R D,b Q B,f4,d8,b Q A,e F M,j R R,j1,e R D,g T T,h T D,c R G]),
  ([I0,P D J R,P B I O,I6,A1,I9,B8,G4,J0],[a0,a7,a2,a5,a4,a1,a3,d5,e R D,h I K,e K G,f A T,b F F,f4,c2,d8,q2,h T D,c F O,d G B,f E S,f F L,i D S,e G L,d S M,h0,o4]), ([O5,I2,D4],[a0,a7,a9,a2,b0,a8,a5,a4,a3,d5,j R M,b G D,c8,a R Q,f4,b3,g0,d8,c M I,c S A,i5,q5,d G Q,v8,b G E,d G G,a R R,b R B,d M J,b O D,d1,i6,e0,t4,d G S,a R J,b I M,e K G,o0,b Q A,a S E,b I L,j R O,j R Q,a O A,e M D,a I D,w4,h2,j R S,e G E,q8,g G I,c K D,t1,b T A,e F E,f O I,j R T,c O R,l4,d F L,f E S,h B I,e G L,e E O,h0,c1,o4,h T A,i D R,d G B]),
  ([I6,A1,B8,K3],[a0,a7,a9,a2,a5,a4,a1,d5,c8,b Q B,e K G,o0,t3,h T O,d F L,f4,d J D,g0,d8,b Q A,d M J,d1,l2,t2,o7,m1,e R A,t1,y6,c R E,b T A,f E S,f O J,j7,f O I,e G L,b T Q,m8,c O S,g Q R,n8,h A I,h B I,d F M,e E O,o4,c1,i D R,h T A,d G B]), ([X1,F6,Q3,P A F G,J0,E5,A3,R8],[a0,a7,a2,b0,a8,a5,a4,a1,a3,l9,i A B,h A E,g2,d1,m8,o7,j7,e A S,e I S,h J I,f E K,f D G,c D T,d S A,g G R,f T E]),
  ([P K M O,G6,A3,J0,B9],[a0,a2,a5,a4,a1,d5,e K I,e S M,h T Q,g0,d1,l2,t2,o7,m1,f O I,j7,c O S,m8,h A I]), ([A1,K3,R8,Q3,B8],[a0,a7,a2,a6,a8,a5,a4,a1,a3,d5,j S B,l9,b F E,g2,b3,d J D,d8,d1,e0,l2,o7,d F M,d G Q,m1,j R J,y6,c R E,a R E,f D E,a R F,t1,b T A,j S E,d I L,h A E,j S D,m8,g Q R,j7,b T Q,e I S,f M D])
]
private def rsA27 : List (List Lit × List Cid) := [
  ([N K M Q,A2,P D F K,R6,K3],[a0,a2,a6,a8,a5,a4,a1,a3,d5,d F M,c7,b3,g0,g I M,d1,l2,c T A,o7,m1,c L T,i0,l5,g G R,u2,d I L,c J I,e D A,f I A]), ([A4,I6,Y1,R5,E7],[a7,a2,a5,d5,v1,d F G,d J D,f M F,h G S,e M L]),
  ([K3,R6,Q3,I2],[a0,a7,a9,a2,a8,a5,a4,a1,a3,d5,c K B,c K O,c8,d F L,l9,b F E,f4,g2,d8,j S F,d1,b R B,d M J,l2,c T A,o7,d G S,m1,y6,c L T,c R E,d O T,c I T,j S G,b J B,b L T,e0,b F M,b Q A,e B T,o0,t3,e B I,f I A,i0,t1,j7,c J G,g K A,d Q R,c1,h T A,d G B,i D R,o4,j S I,a F J,v9,c K R,h B I]), ([A2,I3,A3,I6],[a0,a7,a2,a4,d5,v9,e B T,g0,h B J,f G S,d1,c Q M]),
  ([J0,Y1,I6,A3,B8],[a0,a7,a2,a5,a1,d5,e K G,t3,h T O,d F G,d J D,d8,f O J,j7,h S T,m8,j S K,n8,b T Q,c F O,g Q R,f E S,e G L]), ([Y1,I6,A3,I2,D4],[a0,a7,a2,a5,a1,a3,d5,c S D,b Q B,b Q D,e B T,t3,h T O,d F G,e2,u0,d M E,d8,b Q A,b Q M,h Q B,b Q J,h S T,j1,f I E,j S L,c D M,z7,c R G,a D F,f M O,n8,h A K,x7,d T F,f E T,c Q M,e J G]),
  ([A1,J2,F6,F0,I0,I6,I2,B3,X4],[a0,a7,a2,a4,a1,a3,d5,f5,j R A,c8,b Q B,e K G,e O O,t3,f A T,h T O,f4,c2,g0,d8,o1,b Q A,f M O,d1,e F M,e I T,h M E,j R R,j R S,c D M,j1,i6,f F I,e R D,b L S,d L I,b L M,c R G,i D S,q2,n8,o4,g A D,d S M]), ([J2,F6,F0,A3,I6,Q3,I0,I2,B3,X4],[a0,a7,a2,a4,a1,a3,d5,j S O,e B T,e O O,t3,h T O,l9,f4,c2,u0,d8,j S K,f G S,f G T,d1,c Q E,n5,z7,c I T,c Q M,f9,n2,h Q J,d O K,g J B,h6,d O Q,h J Q,h K B,g F I,g F J,d I F,h Q K,i D R,h J O,d G Q]),
  ([I6,A3,I2,D4],[a0,a7,a2,a5,a4,a1,a3,d5,j S A,j S M,e B T,e K G,o0,t3,f A T,h T O,f4,c2,d J D,g0,d8,d1,g T A,b I M,c F T,c S B,t2,o7,b I L,a E O,a Q F,f O I,j S J,j S Q,a K S,e O D,f O J,j7,g S A,h T D,a F Q,m8,j S K,q2,n8,b T Q,o4,d G B,g Q K,i D S,e G J]), ([J0,I4,G3,A3,L3,I0],[a8,a5,a3,a K S,b F F,b3,g T J,j7,m8]),
  ([B4,I7,X2,I2,R8],[a2,a1,d5,n8,h A E,u0,j1,h Q K]), ([A1,B9,F0,E9,A3,I2,R8,B3,M7,G3,I0,X4],[a0,a7,a2,a6,a8,a4,a3,d5,l1,j R A,f4,e4,b3,u0,g0,e E G,o2,d M J,d1,e S M,j S S,f5,c R G,u8,f M O,j S T,x7,m8,e J E,a M M,h O F,c Q M,c D M,e J I,f E T]),
  ([F3,M0,B3,A3,I0,X2,J2,Q3],[a2,a6,a8,a1,a3,d5,f5,z7,c I T,c2,b3,u0,d8,h Q K,g F J,h J Q,h6,g I T,g J D,m0,o2]), ([J2,A2,B3,F0,A3,I0,X2,Q3,I2,M7],[a0,a7,a8,a3,a B B,c K O,c R G,b3,j S T,b D E,x7,n2,d O K,j T B,f E G,f M O,e A S]),
  ([A3,I2,D4],[a0,a2,a6,a8,a5,a4,a1,a3,d5,j S A,j S R,b G D,c2,g0,d8,v5,b G E,d1,g T A,e0,b I M,l2,c F T,c S B,b Q F,d G Q,b I L,a E R,t4,b L B,g I M,e4,c K O,j S J,l1,j T A,e E G,j T D,g I K,j S S,o2,e S M]), ([S9,I0,A4,J1],[a0,a7,a2,a6,a8,a5,a1,a3,d5,t3,c2,d8,e0,c7,e S M,g6,o2,e M Q,m0,f O M])
]
private def rsA28 : List (List Lit × List Cid) := [
  ([B4,P F K L,R8,A4,I7,I2],[a0,a2,a8,a5,a4,a1,d5,j S T,n8,d8,e4,c G G,c7,e L K,e0]), ([J2,J5,I3,A4,A9,R8,I2],[a0,a7,a2,a8,a4,a3,d5,a F D,f4,b3,u0,c I K,z7,d M J,h Q J,j T G,d T E,e M I,h O F,e L E,u1,h I G,h I L,a O F,a O M]),
  ([P K M R,I7,B8,I3,I5,N I O S,V9],[a0,a7,i B F,i D E,c8,g T T,o1,e M D]), ([I7,Y9,R3,B8,V9,P K R S,E0,J6,A4,I4,J5,J0],[a0,a2,a6,a5,a4,a1,a3,d5,c D G,g T S,g S B,n8,c2,d J D,u0,g0,d8,d L R,g R L,g S D,d1,g T A,f9,h S K,o7,g I F,b F S,g I J,a F I,c D B,d K R,a F F,i D S,j S J,e M J,g I K,o4,j T J,o2,h G S,d J T,e M M,f F M,f M F,c B D]),
  ([E3,A4,J5,P K R S,I2,I4,R3,J0],[a0,a2,a6,a8,a5,a4,a1,a3,d5,d3,c2,b3,d J D,u0,d M E,g0,d8,a M T,g R L,b D E,d T E,e M E,g S D,d1,g T A,a M S,h S K,h S L,j1,o7,b F S,j T K,j S J,c F O,l3,d G B,b F L,f F O,f G K,f M S,i D S,d I L,g R S,x7,e B D,c A K,c A T,o4,g R K,h G S,j S I,e J I,e0,c7]), ([I2,D4],[a0,a7,a2,a6,a8,a5,a4,a1,a3,d5,j S A,j T E,b G D,b6,f4,c2,d J D,u0,g0,d8,b G E,c K G,h3,d1,g T A,b I M,c M J,o7,b I L,a J T,c K O,j S J,j T F,d3,j T I,g S A,g S D,q2,j1,j T L,w3,g T J,n8,d L B,h T D,o0,f A T,l3,d G B,t1,i D S,v1,j S I,h G G,o4,e B D]),
  ([B8,A4,D5],[a0,a7,a2,a5,a4,a1,a3,d5,g2,g0,f M A,d1,e G B,o7,t1,a F F,a F I]), ([I9,A4,D1],[a0,a7,a2,a8,a5,a4,a1,a3,d5,a T G,d A J,c8,f4,h1,g0,d8,a T F,d M J,d1,h S S,c G R,l2,t2,e L R,b L B,c1,i B S,h T A,e L T]),
  ([B0,Y1,A4,I6,F0],[a0,a7,a2,d5,a G K,e B T,d F A,e G L,f G T,g Q Q,b T I]), ([I6,N I O S,A4,F0,E6,D5],[a0,a7,a2,a5,a4,a1,d5,j T O,c8,b Q B,o0,h T O,f4,d F A,u0,g0,j T Q,b Q A,m2,d M J,d1,e I I,c1,l2,h Q F,m1,c E L,d A G,h Q E,q2,o4,j T R,z7,g G O,l5,b T I,f E Q,g Q Q,e G L]),
  ([N I O S,A4,E6,S8,D5,G8,F0],[a0,a7,a2,a6,a8,a4,a3,d5,a I T,j T O,j T S,e I G,o2,b3,d F A,u0,g0,d8,c G G,v5,b G D,d1,e0,b G E,b Q F,d D E,d G Q,d G F,e D A,e J I,e Q E,e4,f I D,m2,b M E,j9,q2,i B E,o4,h Q I,h I A,c E L,c D F,g E L,l5,b T I,f E Q,g Q Q,e G M]), ([L6,P I O S,E6,D5,F8,G8],[a0,a7,a2,a6,a8,a3,d5,e I G,o2,v5,b3,d8,e0,d D E,d G Q,g E L,e Q E,a R O,m2,e G F,e G J,c3]),
  ([N O S T,P G Q T,N G M R,V9],[a1,a3,c2,e2,i D S,v2,b M K,b M L]), ([A4,F0,E6,D5,A9],[a0,a7,a2,a6,a8,a5,a4,a1,a3,d5,j T O,b3,d F A,u0,g0,a S T,j T Q,x2,d1,h L A,l2,w0,m1,e I J,d A G,m0,j T T,e I E,h O L,h O M,a T J,c E L,z8,a T I,m6,l A A,e B T,e K G,o0,f A T,f F J,f G D,m2,l A B,d S M,e A E,g A B,g Q G,g G O,b T I,z7,f G T]),
  ([I6,B3,E6,D5,A3],[a0,a7,a2,a5,a4,d5,a F B,b Q B,e K G,g0,b Q A,f O G,d1,e I I,o7,j R R,f O K,c O B]), ([D1,D5,Q3,E6,A3,B9,B5],[a0,a2,a6,a5,a4,a1,d5,l9,e4,u0,d1,l2,m1,d A G,m0,o2,e K I,f O G,c O B,c O K,h Q K,e I L])
]
private def rsA29 : List (List Lit × List Cid) := [
  ([D4],[a0,a2,a6,a8,a4,a1,a3,d5,j T M,b G D,b6,g2,b3,g0,d8,b G E,h3,d1,b I M,c S B,d B F,b I L,t4,a T R,x2,l A D,l A E,d L B,e0,d G Q,l A F,d R G,e D J,e I B,a B B,c O K,j S F]), ([E7,G3,B9,F2,D9],[a0,a7,a2,a8,a5,a1,a3,d5,a L M,a L I,c O D,c2,b3,g0,d8,g1,t0,f A A,e K B,e S D,l2,c Q M,c T A,g D Q,g T G,m1,f Q M,c E E,c J I,f F A,f M Q,x7]),
  ([O6,I8,L6,A3,A5],[a0,a7,a2,a6,b0,a8,a5,a1,a3,d5,e I S,e J L,j2,h1,c2,b3,b S T,g0,d8,f M E,b S S,f A A,e0,l2,c7,d M L,m1,e T S,t0,c O S,o2,e K B,h R M,h R S,h A I,e E A,m8,g A A,h I F,c D G,d S G,f D J,f I L,c E E,g F L]), ([G6,A7,L6,I8,U6,U8],[a2,b0,a8,a1,a3,d5,y7,v8,g T Q,h A I,c2,b3,d8,l7,g A A,e K B,h R M,a K A,d S G,c B E]),
  ([M4,P K M O,D5,B9,U8],[a2,b0,a1,a3,d5,h B D,g T R,c2,d8,e I O,h R M]), ([I8,E9,A3,D5,L6],[a0,a7,a2,a6,a8,a5,a4,a1,a3,d5,y7,a F B,b R D,v5,b3,u0,g0,d8,e I G,d M J,d1,e0,l2,t2,c7,m1,l7,b G S,u8,x2,x1,l A I,e D R,l A J,g D K,c O S,l A K,o2,e K A,l A L,c Q M,a M M,f M T,m8,d S E,e J S,f F D,h G A,c D F]),
  ([J8,A5,A3,P M Q S,D5,B9],[a0,a7,a2,a6,b0,a8,a5,a4,a1,a3,d5,f M B,b S L,c L G,c2,b3,g0,d B D,n2,d1,x1,l2,c T A,e D R,m1,g T G,n4,z0,f M Q,w7,a B L,c J I,g T R,l A L,h R M,h R S,o2,d S G,d R M,f T M,h I F,g F L]), ([L6,D5,A3],[a0,a7,a2,a8,a5,a1,a3,d5,y7,v5,b3,b S T,d8,e I G,b S S,e0,c7,d M L,l7,x2,l A I,l A O,a F L,l A M,e G B]),
  ([B9,D5,A3],[a0,a7,a9,a2,a8,a5,a4,a1,a3,d5,y7,l A Q,f4,b3,u0,g0,l7,b R A,e J T,o0,e T O,h L K,d M J,d1,x2,t2,c O D,f O F,e D R,l A L,c Q M,a M M,f M T,m8,d S E,e J S,f F D,h G A,c D F]), ([K1,E8,A3,I6,G7,F2],[a0,a7,a2,a5,a4,d5,y7,b D Q,c F G,c Q L,e K G,e T O,i5,g0,e J T,h L J,a E D,u5,f M T,f O I,d1,e D L,j F T]),
  ([D5,A3],[a0,a7,a2,b0,a5,a4,d5,y7,a F B,l A Q,l A R,c8,u0,d8,b I G,e I G,e F L,o0,e T O,h L J,w8,h4,c7,o1,b I F,l A S,i6,e I K,h B B,e I O,h R L,c O J,d M T,e D L,e D S,h2,d A R,d A T,e G E,f9,e J O,d K R,v4,i D R,b T T,h R R,g O T]), ([D2,O4,I2,L2],[a0,a7,a2,a8,a5,a4,a3,d5,y7,c8,f4,b3,u0,g0,d8,o1,d M J,d1,i6,e0,c T A,t2,e O O,e R Q,e T O,a O Q,a S O,b5,c K K,c K F,j1,b A B,e L E,e R I,e R M,b A A,c G G,b G M,c R M,h M S,x7,b G J,u8,g I T,c L D,i A F,f5,d K R,d O Q,i D R,h K A]),
  ([P E O S,N F K M,B3,I6,K6,P O S T,J3],[a0,a7,a2,a4,d5,y7,d S B,d T J,g0,e J T,h L J,g J G,d1,f T D,c J T,a G J]), ([E8,A3],[a0,a7,a2,a8,a5,a4,a1,a3,d5,y7,l A T,c8,w8,h4,c7,c2,u0,d M E,d8,b I G,o1,l B A,i6,e0,b I F,b G K,b G Q,c K I,v3,e O O,e R Q,f A J,b G L,i G K,a O Q,b5,c K K,c K L,f M M,l A S,c K M,c B S,b G J,h O A,h B J,f9,d K R,i D R,i D S,l B B,h J T,h K A,c Q G,v9,f5,b T T,e F O,g O M]),
  ([B0,N F I R,G9,F2,N A E F,N B D G,B9],[a2,a8,a1,a3,d5,y7,c E R,b3,u0,d M E,g0,l7,h Q Q,h Q R,u8,g O L,b T T,d Q F,f G F,g G F,c J T]), ([N E O S,G7,A3,F2,A9],[a0,a2,b0,a8,a5,a4,a1,a3,d5,y7,l A T,l B D,b E Q,c2,b3,g0,d8,b F E,i4,l7,d1,h J Q,b F F,a I S,b A B,e A J,h B K,h I M,c T A,a O S,e S D,z9,f M M,d J R,h J S,l B E,a G J,f5,c J T,d O K,g F M])
]
private def rsA30 : List (List Lit × List Cid) := [
  ([F3,P E O S,A3,J2,A7],[a8,a1,a3,y7,l B D,f5,o6,b3,l7,d O Q,g I T]), ([A2,G9,B9,F2,N A E F,B0],[a0,a2,a8,a4,d5,c E R,f G F,d M E,g0,h Q Q,d1,d Q F,c J T,g G F]),
  ([I6,A3],[a0,a7,a2,a5,a4,a1,a3,d5,y7,l A T,l B D,o0,e T O,f A T,h T O,f4,c2,u0,g0,d8,b F E,e O O,e R Q,l7,c K F,d M J,d1,f A M,b F F,b5,b A B,e A J,l B F,e R M,c T A,d K G,a O S,e S D,f M M,l B G,l B I,b T T,h2,g Q E,f T E,d S B,i D S,b R O,b R Q]), ([F2,A1,G7,A3,E7],[a0,a7,a2,a8,a5,a4,a1,a3,d5,y7,l A T,l B D,l B J,u5,f4,b3,u0,g0,b5,l7,v5,d M J,d1,l A I,c T A,a T K,e R J,e R M,l B F,f M M,a M O,c3,b T T,h2,d S B,g Q E,f T E]),
  ([P D G K,P E O R,V4,U1,E5,G6,G9],[b0,a8,a1,a3,g G E,u2,b3,f I J,f T E,d S A]), ([A1,G2,G7,A3,E7],[a0,a7,a9,a2,a6,a8,a5,a1,a3,d5,y7,l B D,l B K,i9,v3,c2,b3,g0,d8,e R R,g T F,h A Q,e R S,o2,e S D,e F B,e J J,h J Q,l2,c T A,t0,g E D,f Q I,m1,c D O,h2,l B L,l8,c E E,v4,f F E,d S E]),
  ([E6,A2,V0,E3,B9],[a7,a2,a6,a5,a1,a3,d5,y7,j2,c2,g0,d8,e R R,g T F,h A Q,e R S,o2,e S D,e B F,l2,g G E,a E J,m1,f E I,c J I]), ([B0,A3],[a0,a7,a2,a8,a4,a1,a3,d5,y7,l A T,l B D,l B J,c2,b3,g0,d8,e F L,a F E,l7,v5,d1,u5,b G S,u8,c Q M,x1,l B M,j3,d Q F,l B O,l A I,a T S,e A J,e S D,l B I]),
  ([F2,A3],[a8,a5,y7,l A T,l B D,l B J,l B Q,b F E,f M L,v5,a F G,b F F,a L L,l A I,g D I,a T Q,l B F,l B G]), ([A3],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,d5,y7,l B D,l B J,l B Q,l B R,i9,c2,e2,d8,b F E,e4,v5,g T F,h A Q,n7,e S D,e F B,h K D,t0,g D T,l B G]),
  ([E6,B9],[a0,a7,a2,a8,a5,a1,a3,d5,y7,l B S,c2,b3,g0,d8,b F E,e I G,e L I,e R Q,h A Q,l7,e R S,a F D,c G G,c G I,v5,e M Q,j0,e R F,e R G,f O O,g E B,o6,c B K,d T L,f F R]), ([U8,N I O S,S5,N A D F,G7,G9,B9],[a0,a7,a2,a5,a4,a1,a3,d5,y7,g T R,g7,t0,z2,f4,e4,u0,g0,l7,c D O,f F S,g T O,d M J,n7,d1,e O K,i B E,w7,h S K,b L F,f F Q,c F B,b L E,c A O,g T Q,h I A,b M B,o4,q2]),
  ([P O S T,A2,B3,S5,D5,G7,B9],[a0,a7,a2,a8,a4,a1,a3,d5,y7,f4,c2,b3,u0,d8,l7,d M J,a Q L,b G S,d T L,x2,e O K,t9,x1,e O L,z9,l D A,d J R,d R J,f S L,c A O,d R F,h F E,g T B]), ([N O S T,V9,X2],[a0,a2,a5,a4,a1,a3,d5,c2,e2,g0,i D S,v2,d1,b R T,d K G,b R O]),
  ([G7,B3,D5,B9,F3],[a0,a2,a8,a5,a4,a1,a3,d5,y7,b T L,e4,b3,g0,l7,d1,e O G,t2,l D D,f M G,l D B]), ([N B D O,G9,G6,A7,D5,D2],[a0,a2,a8,a5,a4,a3,d5,b3,g0,b G S,f S Q,d1,x1,l2,t2,f S L,m1,f O D,g T Q,c K S])
]
private def rsA31 : List (List Lit × List Cid) := [
  ([A7,F3,B9],[a0,a7,a2,a6,b0,a8,a4,a1,a3,d5,y7,l B S,o6,l B T,f4,h1,c2,b3,g0,d8,l7,c G J,d M J,a Q L,e L E,e O K,a Q K,t9,c E M,c K F,h S K,l D E,e O Q,g I L,o2,e G Q,g T A,l D F,a I A,w4,f D D,f I G,c F B,g T Q]), ([F3,B9],[a0,a7,a9,a2,a6,b0,a8,a5,a1,a3,d5,l B S,l B T,l D G,i9,f0,h1,c2,b3,g0,d8,c G J,e O E,e T O,e T S,t0,f A A,f L S,v5,o2,e L L,t9,h R M,l2,g T G,f O Q,m1,d3,c B K,c K S,f D O,h A I,d T Q,g J K]),
  ([U5,Q0,P F O R,B9,N B F J,E9],[a0,a2,a6,b0,a8,a5,a4,a1,a3,d5,y7,a M G,l D I,h1,b3,g0,l7,e F S,d1,u8,g J J,t2,h S R,g D K,c F B,c K S,e T S,f F F,f M J,d E O,d S G,g G M,f T S]), ([Q1,B9],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,d5,y7,l B S,l D I,i9,e4,c2,b3,u0,g0,d8,b I G,l7,e F Q,d1,e B R,e K B,e S D,h R M,g E G,t2,a E S,a K A,n0,g T G,e F S,d3,g J K,j3,b D S,w7,b D R,c I E,l D J,h A I,o2,e T S,g J M,f G M,f O D,h I D,c A O]),
  ([B9],[a0,a2,a8,a5,a4,a1,a3,d5,y7,l B S,l D I,l D K,e4,b3,u0,g0,l7,t0,d1,b G S,u8,t2,x1,g D K,l6,m6,d Q F,h I D,g G F,g G B,a S A,c J T,a F T,c I E,a R T,a F S,b D R,g A E]), ([G2],[a0,a7,a2,a8,a5,a4,d5,l B S,l D L,c8,u0,d8,w8,i5,c7,o1,i6,e0,c R M,t3,e T O,e B K,d3,o6,c R J,g D K,e M D,f9,l6,m6,d K R,f G L,h F Q,i D R,c J S,h R R,g J R,c4]),
  ([B0,P E G M],[a0,a7,a2,a8,a5,a4,d5,l B S,l D L,l D M,c8,d8,c7,a G G,o1,i6,e0,e G E,i J Q,g G G,l6]), ([P E G Q],[a0,a7,a2,b0,a8,a5,a4,d5,y7,l B S,l D L,l D M,c8,f4,u0,d8,b I G,w8,h4,i5,c7,o1,b R B,h G L,b I F,i6,e0,d K D,e O F,e O O,e R Q,h L J,b G M,d A T,a O Q,a S O,c G J,b G L,b A D,j T Q,e L F,e L K,e L Q,m7,c K M,h F F,h R B,f S K,b B K,l D O,f5,o9,c I S,h R K,d K R,i D M,i D R,d R F,g T D]),
  ([],[a0,a7,a2,b0,a8,a5,a4,d5,y7,l B S,l D L,l D M,l D Q,c8,d F A,d8,h4,i5,c7,m6,o1,i6,e0,a M E,e J T,e O F,e O O,e R Q,h L J,e M L,d A T,u5,a S O,c L I,b A F,e L F,j T Q,a I R,e L Q,d R I,h R B,c A O,f M G,f8,l D O,b T I,y3,d D J,f E R,i D R,e G L,o4,g Q Q])
]

private def rupStepsA : StepTree := .node (.node (.node (.node (.node (.leaf rsA0) (.leaf rsA1)) (.node (.leaf rsA2) (.leaf rsA3))) (.node (.node (.leaf rsA4) (.leaf rsA5)) (.node (.leaf rsA6) (.leaf rsA7)))) (.node (.node (.node (.leaf rsA8) (.leaf rsA9)) (.node (.leaf rsA10) (.leaf rsA11))) (.node (.node (.leaf rsA12) (.leaf rsA13)) (.node (.leaf rsA14) (.leaf rsA15))))) (.node (.node (.node (.node (.leaf rsA16) (.leaf rsA17)) (.node (.leaf rsA18) (.leaf rsA19))) (.node (.node (.leaf rsA20) (.leaf rsA21)) (.node (.leaf rsA22) (.leaf rsA23)))) (.node (.node (.node (.leaf rsA24) (.leaf rsA25)) (.node (.leaf rsA26) (.leaf rsA27))) (.node (.node (.leaf rsA28) (.leaf rsA29)) (.node (.leaf rsA30) (.leaf rsA31)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_A : checkProof initClausesA origSpecsA rupStepsA = true := rfl

private def initClausesB : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [P Q R S], [P M O Q], [X9,E7], [X9], [P L O R], [P G J K], [P I O R], [P I L M], [L5]]

private def spB0 : List (OrigSpec) := [
  .m3F A B D E, .m1F A B D F, .m3T A B D F, .m1F A B D G, .m3T A B E F, .m1F A B E G, .m1F A B E L, .m1T A B F I,
  .m1F A D E F, .m1T A D E F, .m1T A D E G, .m3T A D E J, .m3F A D E O, .m3F A D F O, .m3F A D G O, .m1F A D I L,
  .m1T A E F I, .m3T A E F J, .m3F A E F L, .m1F A E I L, .m3F A F G I, .m3T A F I J, .m3F A F I O, .m1T A G I J,
  .m3T A G I J, .m2F A G I L, .m3F A G I L, .m3F A G I O, .m3F A G J L, .m3F A G L O, .m1F B D E F, .m3F B D E F
]
private def spB1 : List (OrigSpec) := [
  .m3T B D E F, .m1F B D E G, .m1T B D E G, .m2F B D E G, .m3F B D E G, .m3T B D E G, .m1F B D E I, .m1T B D E I,
  .m2F B D E I, .m3F B D E I, .m1F B D E J, .m3T B D E J, .m1F B D E L, .m2T B D E L, .m3F B D E L, .m3T B D E L,
  .m2F B D E O, .m3F B D E O, .m1F B D F G, .m3F B D F G, .m3F B D F I, .m2T B D F J, .m3T B D F J, .m3F B D G I,
  .m3T B D I J, .m1F B D I L, .m3F B D I L, .m1F B D J L, .m3F B D L O, .m3T B E F I, .m3F B E G K, .m3F B E G L
]
private def spB2 : List (OrigSpec) := [
  .m1F B E I L, .m3F B E I L, .m3F B E K L, .m3F B E L O, .m3T B F G I, .m2T B F I J, .m1F B F I L, .m3F B F I O,
  .m1T B G I J, .m3T B G I J, .m2F B G I L, .m3F B G I L, .m2F B G J L, .m3F B G J L, .m3F B O Q R, .m1F D E F G,
  .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I,
  .m3T D E F I, .m1T D E F J, .m2F D E F J, .m2T D E F J, .m2T D E F K, .m3T D E F K, .m1F D E F L, .m2F D E F L
]
private def spB3 : List (OrigSpec) := [
  .m2T D E F M, .m3T D E F M, .m1F D E F Q, .m2T D E F Q, .m3T D E F Q, .m1T D E G I, .m2F D E G I, .m2T D E G I,
  .m3F D E G I, .m3F D E G J, .m1F D E G L, .m2T D E G M, .m1T D E I J, .m1T D E I K, .m1F D E I L, .m2F D E I L,
  .m3F D E I L, .m3F D E J L, .m2F D E L M, .m2T D E L M, .m3F D E L M, .m3F D E L O, .m3F D E O R, .m1T D F G I,
  .m2F D F G I, .m3F D F G I, .m3T D F G I, .m1F D F G J, .m3T D F G L, .m1T D F I J, .m2T D F I J, .m3T D F I J
]
private def spB4 : List (OrigSpec) := [
  .m3T D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m3F D F I O, .m2F D F L O, .m3F D F L O, .m2F D F O R,
  .m3F D F O R, .m1T D G I J, .m2T D G I J, .m3T D G I J, .m2T D G I K, .m3T D G I K, .m2F D G I L, .m3F D G I L,
  .m3T D G I M, .m2T D G J K, .m3T D G J K, .m1F D G J L, .m3F D G J L, .m2T D G J M, .m2T D I J Q, .m3T D I J Q,
  .m2T D I K Q, .m1F D I L M, .m2F D I L O, .m3F D I L O, .m3F D O Q R, .m1F E F G I, .m1T E F G I, .m3F E F G I
]
private def spB5 : List (OrigSpec) := [
  .m3T E F G I, .m1F E F G J, .m3F E F G O, .m2T E F I J, .m3T E F I J, .m1F E F I L, .m2F E F I L, .m3F E F I L,
  .m3F E F I O, .m2T E F J K, .m3F E F J L, .m2F E F J M, .m3F E F J M, .m1T E F L O, .m2F E F L O, .m3F E F L O,
  .m1T E G I J, .m2T E G I J, .m3T E G I J, .m3T E G I K, .m1F E G I L, .m2F E G I L, .m3F E G I L, .m1F E G I O,
  .m3T E G I Q, .m2T E G J K, .m3T E G J K, .m3F E G J L, .m2F E G L O, .m2T E G M Q, .m2F E I J K, .m2T E I J Q
]
private def spB6 : List (OrigSpec) := [
  .m3T E I J Q, .m1F E I L M, .m2T E I L M, .m3T E I L M, .m2F E I L O, .m3F E I L O, .m2T E I O R, .m3T E I O R,
  .m2T E K L M, .m1T E K M Q, .m3T E K M Q, .m2F E L M O, .m3F E L M R, .m2T E L O Q, .m2F E L O T, .m3F E L O T,
  .m1F E L Q R, .m3F E L Q R, .m2F E L R S, .m3F E L R S, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m2T F G I K,
  .m3T F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I O, .m2T F G J K, .m3T F G J K, .m3F F G J L
]
private def spB7 : List (OrigSpec) := [
  .m2F F G J M, .m3F F G J M, .m3F F G K L, .m2F F I J K, .m3F F I J K, .m2F F I J L, .m2T F I J Q, .m3T F I J Q,
  .m2F F I K L, .m2T F I K Q, .m1F F I L M, .m2T F I L M, .m3T F I L M, .m2F F I L O, .m3F F I L O, .m3T F I M R,
  .m2F F J K M, .m3F F J K M, .m2T F J K R, .m3T F J K R, .m1F F K L M, .m1T F K L M, .m3T F K M Q, .m2F F L M O,
  .m1F F L M R, .m3F F L M R, .m1F F L Q R, .m3F F L Q R, .m3F F O Q R, .m1T G I J K, .m1T G I J L, .m1T G I J M
]
private def spB8 : List (OrigSpec) := [
  .m1T G I J Q, .m2F G I J Q, .m3T G I J Q, .m1T G I K L, .m2T G I K Q, .m3T G I K Q, .m1F G I L M, .m1F G I L O,
  .m2F G I L O, .m3F G I L O, .m1F G I L Q, .m3F G I L Q, .m3T G I M R, .m1T G J K M, .m2T G J K M, .m3T G J K M,
  .m1T G J K Q, .m2T G J K Q, .m3T G J K Q, .m3T G J K R, .m2T G J K S, .m3T G J K S, .m1F G J M Q, .m1T G J M Q,
  .m3F G J M Q, .m3T G J M Q, .m2T G J Q R, .m3F G L M Q, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m2F I J K M
]
private def spB9 : List (OrigSpec) := [
  .m3F I J K M, .m1F I J K O, .m1F I J K Q, .m2F I J K Q, .m3F I J K Q, .m2F I J L M, .m2F I J L O, .m2F I J O R,
  .m3T I K L M, .m2F I K L O, .m3T I K M R, .m1T I L M O, .m2T I L M Q, .m1T I L M R, .m2F I L M R, .m2T I L M R,
  .m3F I L O T, .m2F I M O R, .m2F I M Q R, .m3F I M Q R, .m2T I M Q S, .m2F I M R S, .m3F I M R S, .m3T I M R S,
  .m3F I O Q R, .m1T J K M Q, .m2F J K M Q, .m1T J K Q R, .m3T J K Q R, .m1T J M O R, .m3T J M O R, .m2T J M Q R
]
private def spB10 : List (OrigSpec) := [
  .m3F J M Q R, .m3T J M Q R, .m2T K L M Q, .m3T K L M Q, .m2T K L O R, .m1F K L Q R, .m3F K L Q R, .m2T K L R S,
  .m3T K M O Q, .m2F K M Q R, .m2T K M Q R, .m3F K M Q R, .m2T K M R S, .m3T K M R S, .m2T K Q R S, .m3T K Q R S,
  .m2F K Q R T, .m2F L M O R, .m2F L M O T, .m3F L M O T, .m2F L M Q R, .m3F L O Q R, .m2T M Q R S, .m3T M Q R S,
  .m2F M Q R T, .m3F M Q R T, .m2F O R S T, .m3F O R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E K
]
private def spB11 : List (OrigSpec) := [
  .k5 A B D E M, .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D F Q,
  .k5 A B D G K, .k5 A B D G M, .k5 A B D G Q, .k5 A B D I J, .k5 A B D J K, .k5 A B D J M, .k5 A B D J Q, .k5 A B D K Q,
  .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E F K, .k5 A B E G M, .k5 A B E G Q, .k5 A B E I J, .k5 A B E J K,
  .k5 A B E J Q, .k5 A B F G M, .k5 A B F G Q, .k5 A B F I J, .k5 A B F J K, .k5 A B F J Q, .k5 A B G I J, .k5 A B G J K
]
private def spB12 : List (OrigSpec) := [
  .k5 A B I J Q, .k5 A D E F G, .k5 A D E F K, .k5 A D E G K, .k5 A D E G M, .k5 A D E G Q, .k5 A D E I J, .k5 A D E J K,
  .k5 A D E J Q, .k5 A D E L M, .k5 A D F G I, .k5 A D F G J, .k5 A D F G K, .k5 A D F G M, .k5 A D F G Q, .k5 A D F I J,
  .k5 A D F J K, .k5 A D F J Q, .k5 A D F K Q, .k5 A D F L M, .k5 A D G I J, .k5 A D G J K, .k5 A D I J Q, .k5 A D J M Q,
  .k5 A E F G M, .k5 A E F G Q, .k5 A E F I J, .k5 A E F J K, .k5 A E F J Q, .k5 A E G I J, .k5 A E G J K, .k5 A E G K Q
]
private def spB13 : List (OrigSpec) := [
  .k5 A E I J Q, .k5 A E J M Q, .k5 A F G J K, .k5 A F G K Q, .k5 A F I J Q, .k5 A F J K R, .k5 A F J M Q, .k5 A G I J M,
  .k5 A G I J Q, .k5 A G I K Q, .k5 A G I M Q, .k5 A G J K M, .k5 A G J K Q, .k5 A G J K S, .k5 A G J M Q, .k5 A I L O R,
  .k5 A I M R S, .k5 B D E F G, .k5 B D E F I, .k5 B D E F K, .k5 B D E F M, .k5 B D E F Q, .k5 B D E G M, .k5 B D E G Q,
  .k5 B D E I J, .k5 B D E J K, .k5 B D E J Q, .k5 B D E L M, .k5 B D F G M, .k5 B D F G Q, .k5 B D F I J, .k5 B D F J K
]
private def spB14 : List (OrigSpec) := [
  .k5 B D F J Q, .k5 B D G I J, .k5 B D G J K, .k5 B D G K Q, .k5 B D I J M, .k5 B D I J Q, .k5 B D I K M, .k5 B D I K R,
  .k5 B D J K M, .k5 B D J K Q, .k5 B D J K S, .k5 B D J L M, .k5 B D J M Q, .k5 B E F G I, .k5 B E F G M, .k5 B E F G Q,
  .k5 B E F I J, .k5 B E F J K, .k5 B E G I J, .k5 B E G J K, .k5 B E G K S, .k5 B E I J M, .k5 B E I J Q, .k5 B E I K M,
  .k5 B E I K Q, .k5 B E J K Q, .k5 B E J K S, .k5 B E J M Q, .k5 B F G I J, .k5 B F G K Q, .k5 B F I J M, .k5 B F I J Q
]
private def spB15 : List (OrigSpec) := [
  .k5 B F I K M, .k5 B F I L M, .k5 B G I J Q, .k5 B G J K M, .k5 B G J K Q, .k5 B G J M Q, .k5 B I L M Q, .k5 B I L M R,
  .k5 B I L O Q, .k5 B I L O R, .k5 D E F G M, .k5 D E F G Q, .k5 D E F I J, .k5 D E F I Q, .k5 D E F J K, .k5 D E F J Q,
  .k5 D E G I J, .k5 D E G J K, .k5 D E I J M, .k5 D E I J Q, .k5 D E I K M, .k5 D E I L M, .k5 D E I O R, .k5 D E J K Q,
  .k5 D E J K S, .k5 D E J M Q, .k5 D E L O Q, .k5 D E L O R, .k5 D F G I J, .k5 D F G J K, .k5 D F G K M, .k5 D F G K Q
]
private def spB16 : List (OrigSpec) := [
  .k5 D F G Q R, .k5 D F G R S, .k5 D F I J L, .k5 D F I J M, .k5 D F I J Q, .k5 D F I K M, .k5 D F I K Q, .k5 D F I K S,
  .k5 D F I L M, .k5 D F I L Q, .k5 D F I M Q, .k5 D F I O R, .k5 D F I Q S, .k5 D F J K Q, .k5 D F J K R, .k5 D F J K S,
  .k5 D F J M Q, .k5 D F L M Q, .k5 D F M R S, .k5 D G I J M, .k5 D G I J Q, .k5 D G I K Q, .k5 D G I M Q, .k5 D G I O R,
  .k5 D G J K M, .k5 D G J K Q, .k5 D G J K R, .k5 D G J K S, .k5 D G J M Q, .k5 D I L M Q, .k5 D I L M R, .k5 D I L O Q
]
private def spB17 : List (OrigSpec) := [
  .k5 D I L O R, .k5 D I M R S, .k5 D J K M Q, .k5 D J M O Q, .k5 D J M R S, .k5 E F G I J, .k5 E F G J K, .k5 E F G K M,
  .k5 E F G K Q, .k5 E F G R S, .k5 E F I J M, .k5 E F I J Q, .k5 E F I K M, .k5 E F I K Q, .k5 E F I K S, .k5 E F I L M,
  .k5 E F I M Q, .k5 E F I O Q, .k5 E F I O R, .k5 E F J K Q, .k5 E F J K R, .k5 E F J M Q, .k5 E F L M Q, .k5 E G I J M,
  .k5 E G I J Q, .k5 E G I M Q, .k5 E G I O R, .k5 E G J K M, .k5 E G J K Q, .k5 E G J K S, .k5 E G J M Q, .k5 E G L O R
]
private def spB18 : List (OrigSpec) := [
  .k5 E G Q R S, .k5 E I J M Q, .k5 E I L M Q, .k5 E I L M R, .k5 E I L O Q, .k5 E I L O R, .k5 E I M R S, .k5 E J K M Q,
  .k5 E J K O R, .k5 E J M O Q, .k5 E J M R S, .k5 E K M O Q, .k5 E K M R S, .k5 E K Q R S, .k5 E L M O Q, .k5 E L Q R S,
  .k5 E M Q R S, .k5 E Q R S T, .k5 F G I J M, .k5 F G I J Q, .k5 F G I K Q, .k5 F G I M Q, .k5 F G J K M, .k5 F G J K Q,
  .k5 F G J K R, .k5 F G J K S, .k5 F G J M Q, .k5 F G L O R, .k5 F I J M Q, .k5 F I L M Q, .k5 F I L M R, .k5 F I L O Q
]
private def spB19 : List (OrigSpec) := [
  .k5 F I L O R, .k5 F I M O Q, .k5 F I M R S, .k5 F J K M Q, .k5 F J M O Q, .k5 F J M R S, .k5 F K M O Q, .k5 F K M R S,
  .k5 F K Q R S, .k5 F L M O Q, .k5 F M Q R S, .k5 F Q R S T, .k5 G I J M Q, .k5 G I J Q R, .k5 G I K M Q, .k5 G I K M R,
  .k5 G I K O R, .k5 G I K R S, .k5 G I M R S, .k5 G I M R T, .k5 G I Q R S, .k5 G I R S T, .k5 G J K M Q, .k5 G J K M R,
  .k5 G J K M S, .k5 G J K O Q, .k5 G J K O R, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K Q T, .k5 G J K R S, .k5 G J K S T
]
private def spB20 : List (OrigSpec) := [
  .k5 G J M O Q, .k5 G J M Q S, .k5 G J M Q T, .k5 G J M R S, .k5 G J M S T, .k5 G J Q R S, .k5 G J Q S T, .k5 G J R S T,
  .k5 G K M O Q, .k5 G K M R S, .k5 G K M R T, .k5 G K Q R S, .k5 G M Q R S, .k5 G Q R S T, .k5 I K M O Q, .k5 I K Q R S,
  .k5 I L Q R S, .k5 J K M O Q, .k5 J K Q R S, .k5 J M Q R S, .k5 J M R S T, .k5 J Q R S T, .k5 K L M O Q, .k5 K L M R S,
  .k5 K L O S T, .k5 K L Q R S, .k5 K L R S T, .k5 K M O S T, .k5 K M Q R S, .k5 K M R S T, .k5 K Q R S T, .k5 L Q R S T
]
private def spB21 : List (OrigSpec) := [
  .k5 M O Q R S, .k5 M Q R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F O, .k6 A B D E G O, .k6 A B D E G T, .k6 A B D E I L,
  .k6 A B D E I O, .k6 A B D E I R, .k6 A B D E L O, .k6 A B D E L T, .k6 A B D E M O, .k6 A B D E O R, .k6 A B D E O S, .k6 A B D E O T,
  .k6 A B D E R S, .k6 A B D F G O, .k6 A B D F G T, .k6 A B D F I L, .k6 A B D F I O, .k6 A B D F L O, .k6 A B D F M O, .k6 A B D F O R,
  .k6 A B D F O S, .k6 A B D F O T, .k6 A B D G J L, .k6 A B D G L O, .k6 A B D G O R, .k6 A B D G O T, .k6 A B D G R T, .k6 A B D I L O
]
private def spB22 : List (OrigSpec) := [
  .k6 A B D I L T, .k6 A B D L M O, .k6 A B D L M R, .k6 A B D L O S, .k6 A B D L O T, .k6 A B D L R S, .k6 A B D O R S, .k6 A B D O S T,
  .k6 A B E F G T, .k6 A B E F L O, .k6 A B E F O T, .k6 A B E G O R, .k6 A B E G R T, .k6 A B E I L O, .k6 A B E L M O, .k6 A B E L O T,
  .k6 A B E O R S, .k6 A B E O S T, .k6 A B F I L O, .k6 A B F L M O, .k6 A B F L O S, .k6 A B F L O T, .k6 A B F O R S, .k6 A B G I L O,
  .k6 A B G L O T, .k6 A B G O R S, .k6 A B L M O T, .k6 A B L M R S, .k6 A B O Q R T, .k6 A B O R S T, .k6 A D E F G O, .k6 A D E F G R
]
private def spB23 : List (OrigSpec) := [
  .k6 A D E F G T, .k6 A D E F L O, .k6 A D E F O T, .k6 A D E G L O, .k6 A D E I L O, .k6 A D E L M O, .k6 A D E L O T, .k6 A D E O Q R,
  .k6 A D E O S T, .k6 A D F I L O, .k6 A D F I L T, .k6 A D F L M O, .k6 A D F L O T, .k6 A D F O R S, .k6 A D G I L O, .k6 A D G L O T,
  .k6 A D I M O T, .k6 A D L M O S, .k6 A D L M O T, .k6 A D L O S T, .k6 A D O Q R T, .k6 A D O R S T, .k6 A E F I L O, .k6 A E F I L T,
  .k6 A E F L M O, .k6 A E F L O T, .k6 A E G I L O, .k6 A E G L O T, .k6 A E I J K L, .k6 A E L M O T, .k6 A E L M R S, .k6 A E L R S T
]
private def spB24 : List (OrigSpec) := [
  .k6 A E O Q R T, .k6 A E O R S T, .k6 A F G I L O, .k6 A F I J K L, .k6 A F J M O S, .k6 A F L M O T, .k6 A F L M R S, .k6 A F O Q R T,
  .k6 A F O R S T, .k6 A G I L O S, .k6 A G I L O T, .k6 A G I L R S, .k6 A G J L O T, .k6 A G L M Q R, .k6 A G O R S T, .k6 B D E F G O,
  .k6 B D E F G T, .k6 B D E F I L, .k6 B D E F I O, .k6 B D E F J M, .k6 B D E F K L, .k6 B D E F L O, .k6 B D E F M O, .k6 B D E F O S,
  .k6 B D E F O T, .k6 B D E G I L, .k6 B D E G J L, .k6 B D E G L O, .k6 B D E G O T, .k6 B D E G R T, .k6 B D E I L O, .k6 B D E I L T
]
private def spB25 : List (OrigSpec) := [
  .k6 B D E I M R, .k6 B D E J K L, .k6 B D E L M O, .k6 B D E L O T, .k6 B D E L Q R, .k6 B D E O Q R, .k6 B D E O R S, .k6 B D F G I L,
  .k6 B D F G J L, .k6 B D F G J M, .k6 B D F I J K, .k6 B D F I L O, .k6 B D F I L T, .k6 B D F L M O, .k6 B D F L O S, .k6 B D F L O T,
  .k6 B D F O R S, .k6 B D G I L O, .k6 B D I J K L, .k6 B D I J K M, .k6 B D I K L O, .k6 B D I L O T, .k6 B D I M R S, .k6 B D L M O S,
  .k6 B D L M O T, .k6 B D L M Q R, .k6 B D L M R S, .k6 B D L O S T, .k6 B D O R S T, .k6 B E F G I L, .k6 B E F I L O, .k6 B E F J K L
]
private def spB26 : List (OrigSpec) := [
  .k6 B E F L M O, .k6 B E F L O T, .k6 B E G I L O, .k6 B E I J K L, .k6 B E I J K M, .k6 B E I L O T, .k6 B E L M O T, .k6 B E L M Q R,
  .k6 B E L M R S, .k6 B E O R S T, .k6 B F G I L O, .k6 B F I J K L, .k6 B F L M O S, .k6 B F L M O T, .k6 B F L M R S, .k6 B F L Q R T,
  .k6 B F L R S T, .k6 B F O R S T, .k6 B G I L O T, .k6 B G L M Q R, .k6 B G O R S T, .k6 B I J K M O, .k6 D E F G I L, .k6 D E F G J L,
  .k6 D E F I L O, .k6 D E F I L T, .k6 D E F L M O, .k6 D E F L O T, .k6 D E F O R S, .k6 D E G I L O, .k6 D E G J L O, .k6 D E I J K L
]
private def spB27 : List (OrigSpec) := [
  .k6 D E I K L O, .k6 D E I L O T, .k6 D E L M O T, .k6 D E L M Q R, .k6 D E L M R S, .k6 D E L R S T, .k6 D E O R S T, .k6 D F G I L O,
  .k6 D F G I L T, .k6 D F G J L O, .k6 D F I J K L, .k6 D F I K L O, .k6 D F I L O T, .k6 D F I M R S, .k6 D F I M R T, .k6 D F I O S T,
  .k6 D F I Q R T, .k6 D F J K M O, .k6 D F L M O T, .k6 D F L M Q R, .k6 D F L M R S, .k6 D F O R S T, .k6 D G I L O T, .k6 D G L M Q R,
  .k6 D G O R S T, .k6 D I J K L O, .k6 E F G I L O, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G J L O, .k6 E F I J K L, .k6 E F I J K M
]
private def spB28 : List (OrigSpec) := [
  .k6 E F I K L O, .k6 E F I K M O, .k6 E F I L O S, .k6 E F I L O T, .k6 E F I M R S, .k6 E F I Q R T, .k6 E F J M O T, .k6 E F L M O T,
  .k6 E F L M R S, .k6 E F O R S T, .k6 E G I L O S, .k6 E G I L O T, .k6 E G I L R S, .k6 E G L M Q R, .k6 E G O R S T, .k6 E I J K L O,
  .k6 E I J K L S, .k6 E I J K M O, .k6 E I J M O T, .k6 E L M Q R T, .k6 F G I L O S, .k6 F G I L O T, .k6 F G L M Q R, .k6 F G O R S T,
  .k6 F I J K L O, .k6 F I J K L R, .k6 F I J K L S, .k6 F I J K M O, .k6 F I J K M Q, .k6 F I J K M R, .k6 F I J K Q R, .k6 F I J M O T
]
private def spB29 : List (OrigSpec) := [
  .k6 F I J M Q R, .k6 F I L Q R T, .k6 F L M Q R T, .k6 G L M Q R T, .k6 I J K L O T, .k6 I J K L Q R, .k6 I J K M O T, .k6 I J K Q R T,
  .k6 I J M Q R T, .k6 I J M R S T, .j44 A G B D D F, .j44 A G B D E F, .j44 A G B E D F, .j44 A G B F D E, .j44 A G D E B F, .j44 A G D F B E,
  .j44 A G E F B D, .j35 A G B D E F, .j35 A G D B E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D E F, .j44 A I B E D F, .j44 A I B F D E,
  .j44 A I D E B F, .j44 A I D F B E, .j44 A I E F B D, .j35 A I D B E F, .j35 A I E B D F, .j35 A I F B D E, .j35 A I G B D E, .j35 A I G B D F
]
private def spB30 : List (OrigSpec) := [
  .j35 A I G B E F, .j35 A I G D E F, .j35 A I G D E G, .j44 A J F I B D, .j44 A J G I B D, .j44 A J G I B E, .j44 A J G I D E, .j44 A J G I D F,
  .j44 A J G I E F, .j44 A J G I F G, .j44 A L B D G I, .j44 A L B D G J, .j44 A L B E G I, .j44 A L D E G J, .j44 A L D F G I, .j35 A L B D E I,
  .j35 A L B D F I, .j35 A L B E F I, .j35 A L B F G I, .j35 A L D B E I, .j35 A L E B D I, .j35 A L F B D I, .j35 A L G B D E, .j44 A M D L F J,
  .j44 A O B D I M, .j44 A O E G G L, .j35 A O B D E G, .j35 A O B D E I, .j35 A O B D E L, .j35 A O B D F L, .j35 A O B D G L, .j35 A O B F I L
]
private def spB31 : List (OrigSpec) := [
  .j35 A O B G I L, .j35 A O D B E G, .j35 A O D B F G, .j35 A O D B F L, .j35 A O D B G L, .j35 A O D E F I, .j35 A O D E F L, .j35 A O D E G L,
  .j35 A O D F I L, .j35 A O D G I L, .j35 A O E B D G, .j35 A O E B F G, .j35 A O E B F L, .j35 A O E B G L, .j35 A O E D F G, .j35 A O E G I L,
  .j35 A O E G J L, .j35 A O F B D G, .j35 A O F B G L, .j35 A O F D E G, .j35 A O F D G L, .j35 A O F E G L, .j35 A O F G I L, .j35 A O F I J K,
  .j35 A O G B D E, .j35 A O G B D F, .j35 A O G B D L, .j35 A O G B E L, .j35 A O G B F L, .j35 A O G D I L, .j44 B I D E F G, .j44 B I D F E G
]
private def spB32 : List (OrigSpec) := [
  .j44 B I E F D G, .j35 B I G D E F, .j44 B J D I E G, .j44 B J E I D F, .j44 B J F I D E, .j44 B J G I D E, .j44 B J G I D F, .j44 B J G I E F,
  .j44 B K D E E G, .j44 B K D J E G, .j44 B L D E G I, .j44 B L D E G J, .j35 B L D D E I, .j35 B L D E F I, .j35 B L D E I K, .j35 B L D E J K,
  .j35 B L D F G I, .j35 B L D F J K, .j35 B L D I J K, .j35 B L E D F I, .j35 B L E D F J, .j35 B L E D I K, .j35 B L E D J K, .j35 B L F D E I,
  .j35 B L F D G I, .j44 B M D I E J, .j44 B M D I F J, .j44 B M D L E J, .j44 B M D L G J, .j44 B M E I D J, .j44 B M E L D E, .j44 B M E L D J
]
private def spB33 : List (OrigSpec) := [
  .j44 B M E L F J, .j44 B M F I D J, .j44 B M F L D J, .j44 B M F L E J, .j44 B M G I D J, .j44 B M G L D J, .j44 B M G L E J, .j44 B M G L F J,
  .j35 B M L D E J, .j35 B M L D F I, .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D J K, .j44 B O D E I L, .j35 B O D E J M, .j35 B O D F I L,
  .j35 B O D F L M, .j35 B O D G I L, .j35 B O E D F G, .j35 B O E D I L, .j35 B O E D I M, .j35 B O E F I L, .j35 B O E G I L, .j35 B O F D E G,
  .j35 B O F D E L, .j35 B O F D I L, .j35 B O F D I M, .j35 B O F D J M, .j35 B O F G I L, .j35 B O G D E F, .j35 B O G D E L, .j35 B O G D I L
]
private def spB34 : List (OrigSpec) := [
  .j35 B O G D J M, .j35 B O G E I L, .j35 B O G F I L, .j35 B Q O D E M, .j35 B R O D E F, .j35 B R O D I K, .j35 B R O D I M, .j35 B R O D J M,
  .j35 B R O E J M, .j35 B R O E L Q, .j35 B R O G I L, .j35 B R O G J M, .j35 B R O L M Q, .j44 D J F I E F, .j44 D J F I E G, .j44 D J G I E F,
  .j44 D K G I E G, .j44 D K G I F G, .j44 D K G I I J, .j44 D K G J F G, .j44 D L E F G I, .j44 D L E G G I, .j35 D L E F G I, .j35 D L E F G J,
  .j35 D L E F I K, .j35 D L E F J K, .j35 D L E I J K, .j35 D L F E G I, .j35 D L F E J K, .j35 D L F I J K, .j35 D L G I J K, .j44 D M E I F K
]
private def spB35 : List (OrigSpec) := [
  .j44 D M E I G J, .j44 D M E L F J, .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L J K, .j44 D M F I E J, .j44 D M F I E K, .j44 D M F I G J,
  .j44 D M F I G K, .j44 D M F L E I, .j44 D M F L E J, .j44 D M F L E K, .j44 D M F L G J, .j44 D M F L J K, .j44 D M G I E K, .j44 D M G I F K,
  .j44 D M G L E J, .j44 D M G L E K, .j44 D M G L F J, .j44 D M G L F K, .j44 D M I L E J, .j44 D M I L E K, .j44 D M I L F J, .j44 D M I L F K,
  .j35 D M F E F K, .j35 D M I E F J, .j35 D M I F J K, .j35 D M L E F I, .j35 D M L E F J, .j35 D M L E G J, .j35 D M L E J K, .j35 D M L F G J
]
private def spB36 : List (OrigSpec) := [
  .j35 D M L F G K, .j35 D M L F I K, .j35 D M L F J K, .j35 D M L I J K, .j35 D O E F I L, .j35 D O E G I L, .j35 D O E G J L, .j35 D O E G K L,
  .j35 D O F E I L, .j35 D O F E L M, .j35 D O F F I L, .j35 D O F G I L, .j35 D O F G J L, .j35 D O F I J K, .j35 D O G E I L, .j35 D O G E J M,
  .j35 D O G F I L, .j35 D O G F J M, .j35 D O L F G K, .j35 D O L F J M, .j35 D O L I J K, .j44 D Q E L G J, .j44 D Q E L I K, .j44 D Q E M J K,
  .j44 D Q F I G J, .j44 D Q F I G M, .j44 D Q F L G I, .j44 D Q F O E K, .j44 D Q G I E K, .j44 D Q G I F K, .j44 D Q G I J K, .j44 D Q I J E M
]
private def spB37 : List (OrigSpec) := [
  .j44 D Q I J F M, .j44 D Q I J G M, .j44 D Q I K G M, .j44 D Q I M E K, .j44 D Q I M G J, .j44 D Q J M F K, .j44 D Q L M G J, .j44 D Q L O E G,
  .j35 D Q O F I K, .j35 D Q O G I L, .j44 D R E L J K, .j44 D R E L J M, .j44 D R E O J M, .j44 D R F I G Q, .j44 D R F K E Q, .j44 D R F L J M,
  .j44 D R F O J M, .j44 D R G O J M, .j44 D R I J E Q, .j44 D R I K G Q, .j44 D R J K E Q, .j44 D R J K F Q, .j44 D R J K G Q, .j44 D R L M E Q,
  .j44 D R L O E Q, .j44 D R L O F G, .j44 D R L O F Q, .j35 D R G L M Q, .j35 D R L I J Q, .j35 D R O E I K, .j35 D R O E J K, .j35 D R O E J M
]
private def spB38 : List (OrigSpec) := [
  .j35 D R O F I K, .j35 D R O F I M, .j35 D R O F I Q, .j35 D R O F J M, .j35 D R O F L M, .j35 D R O G I L, .j35 D R O G I M, .j35 D R O G J M,
  .j35 D R O G K M, .j35 D R O G M Q, .j35 D R O I J K, .j35 D R O I M Q, .j35 D R O J K M, .j35 D R O L M Q, .j35 D S O E O R, .j35 D S O F I R,
  .j35 D S O F L M, .j35 D S O I K R, .j35 D S O L M R, .j44 E K G I I J, .j44 E K G J F G, .j35 E L F I J K, .j35 E L G I J K, .j35 E L I F G J,
  .j44 E M F I G K, .j44 E M F I J K, .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I F J, .j44 E M G L F J, .j44 E M G L F K
]
private def spB39 : List (OrigSpec) := [
  .j44 E M I L F I, .j44 E M I L F J, .j44 E M I L F K, .j44 E M I L J K, .j35 E M L F G J, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F J K,
  .j35 E M L I J K, .j35 E O F G I L, .j35 E O F G J L, .j35 E O G F I L, .j35 E O G F J M, .j35 E O G G I L, .j35 E O G I J K, .j35 E O I G I L,
  .j35 E O L F G K, .j35 E O L F I L, .j35 E O L F J K, .j35 E O L G I L, .j35 E O L I J K, .j44 E Q F I G K, .j44 E Q F I G M, .j44 E Q F I J K,
  .j44 E Q F L G M, .j44 E Q F M J K, .j44 E Q I J F I, .j44 E Q I J F M, .j44 E Q I J G M, .j44 E Q I K G M, .j44 E Q J L L M, .j44 E Q J M F K
]
private def spB40 : List (OrigSpec) := [
  .j44 E Q K L L M, .j44 E Q L O F G, .j44 E Q L O F K, .j44 E Q L O F M, .j35 E Q L F G M, .j35 E Q L I J M, .j35 E Q O F I K, .j35 E Q O I J K,
  .j35 E Q O I J M, .j44 E R F I G Q, .j44 E R F L I M, .j44 E R F L J M, .j44 E R F L L Q, .j44 E R F O J M, .j44 E R G O J M, .j44 E R I K G Q,
  .j44 E R I L J M, .j44 E R I O J M, .j44 E R J K F Q, .j44 E R J K G Q, .j44 E R L M F Q, .j44 E R L M G Q, .j44 E R L O F G, .j44 E R L O J M,
  .j35 E R F J K M, .j35 E R G L M Q, .j35 E R O F I K, .j35 E R O F I M, .j35 E R O F I Q, .j35 E R O F J K, .j35 E R O F J M, .j35 E R O F L M
]
private def spB41 : List (OrigSpec) := [
  .j35 E R O G I L, .j35 E R O G I M, .j35 E R O G I Q, .j35 E R O G J M, .j35 E R O G K M, .j35 E R O I J K, .j35 E R O I J Q, .j35 E R O I K Q,
  .j35 E R O I M Q, .j35 E R O J K M, .j35 E R O K M Q, .j35 E R O L M Q, .j35 E S O F I R, .j35 E S O I K R, .j35 E S O L M R, .j44 E T Q R L O,
  .j35 E T G I L O, .j35 E T G J M O, .j35 E T G O R S, .j35 E T L F I L, .j35 E T O F I L, .j35 E T O F I O, .j35 E T O G I L, .j35 E T O J M R,
  .j35 E T O L M R, .j35 E T O L Q R, .j35 E T O L R S, .j35 E T O M Q S, .j44 F K G I I J, .j35 F L G I J K, .j35 F L I I J K, .j44 F M G I J K
]
private def spB42 : List (OrigSpec) := [
  .j44 F M I L G J, .j44 F M I L J K, .j35 F M J I J K, .j35 F M L I J K, .j35 F O G I J K, .j35 F O I G I L, .j35 F O L G I L, .j35 F O L I J K,
  .j35 F O M G I L, .j44 F Q I J G M, .j44 F Q I K G M, .j44 F Q L M G J, .j44 F Q L M J K, .j35 F Q O I J K, .j44 F R G O I M, .j44 F R G O J M,
  .j44 F R I J G Q, .j44 F R I K G Q, .j44 F R I M G Q, .j44 F R I O G Q, .j44 F R I O J M, .j44 F R J K G Q, .j44 F R L M G Q, .j44 F R L O G Q,
  .j35 F R G L M Q, .j35 F R O G I L, .j35 F R O G I M, .j35 F R O G I Q, .j35 F R O G J M, .j35 F R O G K M, .j35 F R O I J K, .j35 F R O I J M
]
private def spB43 : List (OrigSpec) := [
  .j35 F R O I J Q, .j35 F R O I K M, .j35 F R O I K Q, .j35 F R O I M Q, .j35 F R O J K M, .j35 F R O J M Q, .j35 F R O K M Q, .j35 F R O L M Q,
  .j35 F S O L M R, .j44 F T Q R L O, .j35 F T G I L O, .j35 F T G O R S, .j35 F T O G I L, .j35 F T O I M R, .j35 F T O I Q R, .j35 F T O J M R,
  .j35 F T O L M R, .j35 F T O L Q R, .j35 F T O L R S, .j35 F T O M Q S, .j44 G O J K I L, .j44 G Q J K K M, .j44 G R I J J M, .j44 G R I M M Q,
  .j44 G R J K K M, .j35 G R O I M Q, .j35 G R O L M Q, .j44 G S Q R K Q, .j44 G T K O Q R, .j44 G T K O R S, .j35 G T O I L O, .j35 G T R I L O
]
private def spB44 : List (OrigSpec) := [
  .j35 G T R O R S, .j44 I M K L J K, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q L M J K, .j44 I Q L O J K, .j44 I Q L O J M, .j44 I Q M O J K,
  .j35 I Q O J K L, .j35 I Q O J K M, .j44 I R L M J K, .j44 I R L M J Q, .j44 I R L O J K, .j44 I R L O J M, .j44 I R L O J Q, .j44 I R L O K M,
  .j44 I R L O K Q, .j44 I R M O J Q, .j35 I R L J K L, .j35 I R L J K M, .j35 I R L J K Q, .j35 I R L J M Q, .j35 I R L K M Q, .j35 I R O J K L,
  .j35 I R O J K M, .j35 I R O J K Q, .j35 I R O J L Q, .j35 I R O J M Q, .j35 I R O K M Q, .j44 I S L M J R, .j44 I S L O J R, .j44 I S L O M R
]
private def spB45 : List (OrigSpec) := [
  .j44 I S L R J K, .j44 I S L R J M, .j44 I S L R J Q, .j44 I S L R K M, .j44 I S M R J K, .j44 I S M R J Q, .j44 I S M R K Q, .j44 I S Q R J K,
  .j44 I S Q R K M, .j35 I S L J M O, .j35 I S O J K M, .j44 I T M R K Q, .j44 I T Q R K S, .j44 I T R S K Q, .j35 I T L J K O, .j35 I T L J K R,
  .j35 I T L J M O, .j35 I T L J Q R, .j35 I T L K R S, .j44 J R L O M Q, .j44 J T L O Q R, .j44 K R L M M Q, .j44 K R L O M Q, .j44 K R L O O Q,
  .j44 K S L R M Q, .j44 K T L O Q R, .j44 K T L O R S, .j44 K T M O Q R, .j44 K T M O R S, .j44 K T M R Q S, .j44 K T Q R M S, .j44 K T R S M Q
]
private def spB46 : List (OrigSpec) := [
  .j44 L T O S M Q, .j44 L T O S M R, .j44 L T Q R R S, .j35 L T O M Q R, .j35 L T O M Q S, .j35 L T O M R S
]

private def origSpecsB : SpecTree := .node (.node (.node (.node (.node (.leaf spB0) (.leaf spB1)) (.node (.leaf spB2) (.node (.leaf spB3) (.leaf spB4)))) (.node (.node (.leaf spB5) (.node (.leaf spB6) (.leaf spB7))) (.node (.leaf spB8) (.node (.leaf spB9) (.leaf spB10))))) (.node (.node (.node (.leaf spB11) (.node (.leaf spB12) (.leaf spB13))) (.node (.leaf spB14) (.node (.leaf spB15) (.leaf spB16)))) (.node (.node (.leaf spB17) (.node (.leaf spB18) (.leaf spB19))) (.node (.leaf spB20) (.node (.leaf spB21) (.leaf spB22)))))) (.node (.node (.node (.node (.leaf spB23) (.node (.leaf spB24) (.leaf spB25))) (.node (.leaf spB26) (.node (.leaf spB27) (.leaf spB28)))) (.node (.node (.leaf spB29) (.node (.leaf spB30) (.leaf spB31))) (.node (.leaf spB32) (.node (.leaf spB33) (.leaf spB34))))) (.node (.node (.node (.leaf spB35) (.node (.leaf spB36) (.leaf spB37))) (.node (.leaf spB38) (.node (.leaf spB39) (.leaf spB40)))) (.node (.node (.leaf spB41) (.node (.leaf spB42) (.leaf spB43))) (.node (.leaf spB44) (.node (.leaf spB45) (.leaf spB46))))))

private def rsB0 : List (List Lit × List Cid) := [
  ([A9,B0,L8,G0,E3,L0,L9,B9,F1,D2,A3,A6],[a0,a9,a6,a5,d B S,d K Q,t6,m3,a T F,x9,a T E,e D A,b T Q,d G E,e T B,e T F,e T G,b K S,c B M,h2,e E J,x7,c S J]), ([A1,L9,E3,L8,B9,G0,L0,F1,D2,A6],[a0,a7,b2,a9,a6,a5,a3,b O G,t6,l4,m3,d R J,d F G,e K M,e K Q,b I M,b I T,f R E,c E K,f G A,d G M,w2,e D F,e S D,h2]),
  ([R4,L9,A2,J6,L8],[a0,a7,a9,a6,t6,z8,d I T,d S B,e I J,b R D]), ([P D L M,A9,D1,D2,I8,E3,L8],[a9,a6,t6,c T T,d F G,d S A,e B M,b J R]),
  ([A9,L0,B9,G0,D1,D2,I8,E3,L8,A2,L9,I3,A6],[a0,f R I,a I D,c O F,d G B,c Q A,c0,f A J,e K L,a T E,n9,b Q R,e K T]), ([N I L T,L8,B9,A6],[a0,a7,a9,a2,a6,a8,a5,b D R,t6,j0,f O R,b I A,y2,c J B,c K R,b G T,b E R,c D Q,c G B,c I Q,f L D,b B T,m3,c L D,f L O,f R F,f R G,e T B,e T G,h3,h2,f R J,c E K,f G A,d B D,d J T,d S D,e I M,b R D]),
  ([L9,E3,L8,B9,A6,D9],[a0,a7,b2,a9,a6,a1,a3,f R K,c E K,b D R,b E B,c D B,t6,c E Q,f F T,f G A,b6,a L Q,d J T,c K R,a L O,e I M,f R F,b R D,c Q R]), ([L0,K5,B6],[b2,a2,a8,a5,a3,b B T,q9,c L D,y1,f L O,q4]),
  ([E3,D9,A8,A6,L8],[a0,a7,b2,a9,a2,a6,a8,a5,a1,a3,t6,j0,c E Q,b I A,y2,b G T,d6,x5,j1,f R L,f R M,o3,f L D,d M A,d M T,d G D,d M D,f J J,e T G,f G A,c E D,b K E,b R R,c R G]), ([D9,L8,A6,A8],[a0,b2,a6,a8,a5,a1,a3,f R O,c E Q,g5,a Q D,c A D,c F T,c G D,a Q K,c F Q,a I G,d M T,d O A,f R A,c F K,y0,d K E,d M D,f J J,d O E,f G A,b M B,c A L,c E D,c G K,n6,c T Q,h1,c O T,e J S,b I Q]),
  ([A1,D4,D8,L8,N B G I,A9,N B G L,X6,N D F K,N D E K,N D J K],[b2,a6,b J D,b I Q,b J L,e B E,e A S,e E D,u1,b T O,c E A,d L E]), ([O0,L8,A8,A6],[a0,b2,a2,a6,a8,a5,a1,a3,f R Q,d O F,j0,g8,o3,b G I,c G M,c J G,y2,d O A,f R A,b G K,c J Q,c K F,f L D,a R J,b A E,b D O,b B I,q4,d G T,d K E,h9,g4,v9,y4,b K O,a L M,b M B,c B G,f F S,o1,l8,c S G,a L S,c T Q,d A K,e J S,e K A,e S Q,f R R,b4,b Q Q,e J T,y3,c J B,e B F,e G Q,g3,b Q A,d R D,c O E,b S K,f E S]),
  ([L8,A8,A6],[a0,a7,b2,a9,a2,a6,a8,a5,a3,f R Q,f R S,t6,g5,d K O,b B T,q9,c D I,m3,c K K,b I A,b A R,y1,a M B,h0,a S Q,b G T,c K B,a L O,i2,q4,d6,f R M,v5,f L R,x5,x9,a T I,j1,d O E,f R K,c J E,n3,d E L,d I I,c2,d K L,f F A,b L T,b I T,c0,f R G,c O K,e I T]), ([S9,P K M O,A8],[a0,a7,a8,a5,u0,d L Q,j1,x5]),
  ([O4,A8,A6],[a0,a7,a8,a4,b G K,x5,f M F,b G I,d6,b G D,f R A,b F T]), ([L0,B6,B9,D7,A6],[a0,b2,a2,a3,f R M,c L T,b O G,f Q K,q4,f L A])
]
private def rsB1 : List (List Lit × List Cid) := [
  ([A3,A2,B6,D0],[b2,a1,a3,q4,g4,l5,l8,c A D,c O E,f E R]), ([A2,D0,B6,X6,D8,Y6],[b2,a5,a1,a3,f S E,g8,b B I,q4,d K E,d M D,b Q A,y4,b M B,a S G,c A L,e G Q,c T Q,a S M,y3,e J T,b Q Q,c O T,b4,f J J,c B G]),
  ([B6,A8,A6],[a0,b2,a2,a6,a8,a5,a1,a3,f R T,f S B,j0,g8,j1,y2,b D R,f S D,v9,d O F,o3,f L D,c G M,c J G,d O A,b B I,q4,d G T,d K E,g4,d M D,a R J,b A E,y4,b K O,b M B,a Q A,o1,a S G,c E D,c S G,c T Q,t4,d A K,a S M,e J S,e K A,e S Q,f S F,b I Q,b J D,e B D,e B E,c A I,u1,w9,e S O,q7,b R S,c R G,d Q R,f J J,c E Q]), ([I5,A6,A0],[a0,a7,b2,a2,a8,a5,a4,a1,a3,b I E,g8,f M F,g5,b I F,b G B,f S G,c J R,f R A,l0,c D M,c F T,o3,b B T,l4,c K K,c L D,f Q I,f L K,f Q B,b E I,j4,d L Q,d I O,b R D,h2,c Q Q,d D O,b I M]),
  ([A1,P K Q S,D6,G4,P I K M,P K M O,N I M Q,A7,D2,D0,P E F O,P F O T,J2,L3],[b I T,b I M,d E K,d D G,c B J,b T L,f6,u3,c B E,f O E]), ([B9,D2,D0,A0,A6,E2],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,f S I,b D R,f K S,j0,f M G,g5,b D Q,b F G,b G M,f L G,f L I,b G L,c M I,c M L,c K O,d M S,b I I,f R A,f R T,b I G,b E L,o3,b F K,b F L,q9,c D I,l4,m3,c K L,c K M,f Q B,f Q I,f Q K,a O T,a S E,x1,d I O,e2,w0,d T R,e L E,e L L,e T J,c3,f O Q,d A S,f F E,f J L,f S J,w5,g1,c0,n6,d I G,b3,c E R,c E M,d J O,f O E]),
  ([L0,F3,A6,P F I Q,E2],[a0,a7,b2,a2,a5,c L T,b B T,f Q I,b A R,c3,c K B,n6,d J R]), ([F3,P F I Q,W0,N D O Q,D9,A6,N F O Q,E2],[a0,a2,f S L,b E B,f G M,b E A,n6,d J R,e O G,f O G,c E L]),
  ([P F I Q,D9,A6,M1,A2,V6,W0,N D O Q,Q9,N F O Q,E2],[a2,a3,f S M,e O I,c Q D,g1,c L R,f J O,f J S,c K B,e M J]), ([D9,A2,P E F O,L3,G1,A6,M1,V6,W0,N D O Q,Q9,N F O Q,E2],[f S O,b T M,f A E,c O B,b Q E]),
  ([A2,G5,A6,D2,G1,J4,D1,D0,P E F O,L3,W0,N D O Q,N F O Q,E2],[a0,a7,b2,a2,a3,a T O,u5,a T M,e L D,e L K,e O I,f S Q,c L R,d A E,d I G,d K O,b M G,c0,f G I,c O J,w5,f F B,f F I,f O S,e M D,c L D]), ([A9,N E O Q,G2,W0,P F I Q,A6],[b2,a2,a5,v5,g8,c K B,f O G,b B D,c B D,f B E]),
  ([O6,N F O Q,A6,E2],[a0,a7,a5,f G M,c3,c K K,f Q I]), ([D2,D0,E2,A6,A0],[a0,a7,b2,a2,a6,a5,a4,a3,a T O,f S I,f S K,j0,g5,a T M,b B Q,q3,c D G,c F K,c I E,j1,c K G,b F G,c L A,y1,u5,a O T,a Q K,a S E,f S B,f L G,d S R,d T I,d T Q,e A E,d E S,d I M,e T I,f A A,a Q D,d J F,o5,b F S,c G R,c L L,c M I,c S L,d A B,d A R,d B F,f S R,f S T,b I M,b I T,b J I,d D O,e G A,d E K,a J K,c B A,e M I,f B G,f S S,b L E,b T L,j2,h4,f A G,f J S]),
  ([B5,E2,A6],[a0,b2,a2,a6,a5,a4,a1,a3,j0,c I M,i2,g5,b F G,f R A,a S Q,c M L,c I E,f L I]), ([E2,A6,A0],[a0,a7,a8,a5,f T B,f T A,f K T,f L L,f Q J,c K O])
]
private def rsB2 : List (List Lit × List Cid) := [
  ([J4,U1,N I J M,B3,J6,B6,P B E L,A3],[a0,a7,c R Q,n1,d Q E,a J O,d G A,b T T]), ([B0,B8,A6,B3,B6,A3,I9],[a0,a7,b2,a2,a6,a8,a5,a4,a3,f S G,d E J,d6,j0,g5,l3,c M L,b F G,y2,f Q F,f L I,c K I,b B Q,q3,c D G,c I E,b B O,y1,a M B,h0,a S Q,d E G,q4,a L O,d K L,i2,b L M,c A O,f L E,f O O,e D A,f T E,e T R,f A S,f K L,c A R]),
  ([A3,A1,B6,A6,A9],[a0,a7,b2,a2,a6,a8,a5,a4,a3,f S G,d K O,d6,j0,g5,c J J,c L L,l3,c M L,b F G,y2,f Q F,f L I,c K I,q3,c I E,y1,h0,a S Q,q4,i2,f L D,f L E,d B S,f R M,c B A,f G I,f5,f T F,b I T,b J E,e I E,e M R,n1,d E T,f A B,a E E,b S D]), ([A1,A9,B6,A6],[a0,a7,b2,a2,a6,a8,a5,a4,a3,f S G,f T G,d K O,j0,g5,c G R,c L L,c M L,b I L,b I R,b F G,y2,f L I,q3,c I E,y1,d I F,q4,f L D,f R M,e M Q,f G I,d E T,b M G,u7]),
  ([D1,A9,B6,A6],[a0,a7,a2,a6,a8,a5,a3,a M O,f S G,f T I,d K O,d6,j0,g4,c L L,l3,c M L,y2,f Q F,o9,f L D,f L E,c K I,f K D,f R M,c B A,c E F,f G I,c Q A,b M G,b R O,f5,b Q L,d A F,e B M,a G Q,f O O,c R B,e L T,e O F,f K L,c F R]), ([A4,I9,J1,O1,B6,S7,P F M Q,L9,E7],[a0,a7,a2,a6,a8,b Q B,j0,f A K,y2,l9,j8,e A O,c T E,b K I,c4]),
  ([A9,B6,A6],[a0,a7,b2,a2,a6,a8,a5,a4,a3,f S G,f T I,f T J,d K O,d6,j0,g5,c J J,c L L,l3,c M L,b F G,y2,f Q F,f L I,c K I,q3,c I E,y1,h0,a S Q,d I F,e S F,q4,i2,f L D,f L E,f R M,b S O,c B A,f G I,c Q A,b Q L,e I E,f T K,c O F,c O J,b T T,f A B]), ([A2,A3,D9,B6,N I J M,E3],[a0,a7,a2,a6,a8,a5,z6,c O F,d6,j0,b T T,f Q F,e S D,c K I,f A B,f G F,c O J,d A I,e I J,d Q J,b R B]),
  ([A3,B6,A6],[a0,a7,b2,a2,a6,a8,a5,a4,a3,f S G,f T L,d6,j0,g5,c L L,l3,c M L,b F G,y2,f Q F,f L G,f L I,c K I,c M I,q3,c D G,c F K,y1,u5,a O T,a Q K,d D J,q4,a M M,a Q D,f L D,f L E,a G S,f R M,z6,f T M,m5,f G F,b I T,d E Q,e I M,e M S,b J I,e A R,e D G,d F S,c S D,d G Q,e S D,f A G,b T T,b L B,d Q F]), ([A6,A0],[a0,a7,b2,a2,a6,a8,a5,a4,a3,f T D,j0,f M F,f S G,f T L,f T O,b F G,y2,b G B,c L L,l3,c M L,b O T,c K J,f L I,q3,c F K,y1,a O T,q4,f L D,f L E,f R M,z6,d J J,f G F,d I K,e S D,b S D,f A L,b Q E,e I K,c T L,d E Q,d Q I,e A Q,b K B]),
  ([U7,G2,I8,P E G I,B6,M1,E4,A4],[a3,b Q E,e I K,c T L,d E Q,d Q I,e A Q,b K B]), ([O6,L9,A4,A0,I4,B6],[a0,a7,b2,a9,a2,a6,a8,a5,a3,h3,b E B,d J J,c3,d2,b O G,c F G,t6,l4,b G B,q4,c K J,c D R,f L L,f G F,c K O,f T R,f A L,c L L,x5,j1,e1,f G A,f Q L,d B D,d J T,e I K,e I M,b I M,b R D,d S D]),
  ([B8,P I J M,L8,B1,O3,O1],[a6,a3,e T B,d K L,c K R,f O R]), ([A8,R9,B3,A4,L9,A9,I8,A0,N I L O,N J L O,L6],[a0,a7,b2,a9,a6,a8,a5,b E B,d G A,c I A,t6,b O Q,c G D,o9,f L L,f Q A,x5,l4,m3,g7,c K O,c F S,j1,a D A,f L A,f Q L,z8,f T T,c0,f R I,d I I,e K K,e L A,f O R,c I S,b M E,c J B,c K R,c T R,e K L,e K M,n9,b I M,e K J,c Q A,b Q R]),
  ([A2,D1,N K O T,A0,I0,I9,B6,P B D L,D2,B3],[a8,c R B,c Q A,b Q L,e L T,e Q I,f K M,c E I]), ([L9,I4,A0,B6,A4],[a0,a7,b2,a2,a6,a8,a5,a3,h3,f T S,b D T,b E B,d6,b O G,c I A,j0,g5,a T F,x9,c E K,c L Q,q9,q4,f Q F,a T E,d B L,o9,f L L,c K I,g A A,b G J,c G R,c J J,c L L,f K G,f A K,f G I,b Q B,d I E,d I I,b M G,b R O,c E F,f O O,e B M,g A B,b I R,u7,e M Q,d E T])
]
private def rsB3 : List (List Lit × List Cid) := [
  ([A1,D0,B6,P E K M,A4],[a0,b2,a5,a1,a3,b I Q,g8,d K E,e K D,e G T,d F D,b J K]), ([B3,A2,B6,R6,D0,K1,G0,D5],[b2,a6,a5,a1,a3,y0,g8,q4,d K E,d M D,f K O,c E Q,b4,b Q S,a S G,d Q R,c Q M,a S M,q7,b Q Q,e K E,e L S,a M K,c G I,a M J,e D K,c R B]),
  ([I4,A4,B6,A0],[a0,b2,a2,a6,a8,a5,a4,a1,a3,b Q G,g A D,j0,g8,f R M,b F G,y2,o3,m2,f L D,c G M,c J G,q4,d I S,d K E,g4,d M D,f K Q,y1,b O F,b Q S,a Q A,a S G,c A L,f F L,q3,t4,a S M,f L I,b Q I,a R J,b A E,c M L,w4,g A E,e S T,i0,c Q O,b K T,e Q K,e G Q,b R S,y3,g A F,n6,c B G,c O T,f J J]), ([O6,P E F L,B6,A4],[a0,a7,a8,a5,d K O,d2,b O T,b G B,d I K,c K J,f G F]),
  ([A4,B6,A0],[a0,a7,b2,a9,a2,a6,a8,a5,a3,f T Q,g A G,d6,t6,j0,g8,g5,d G A,l9,d L R,e S D,y2,f Q F,e S A,a E F,b I O,g A I,c K I,g4,a O A,f A B,f L D,f L L,a O B,f E Q,l6,m3,f R M,c K O,a I F,e B K,h0,a T F,b R D,b S Q,b G F,c0,c T E,e A O,a T E,e M B,d J D,c4,c R B,a R R,b K I,l2,f B B,e B S,c L L,x5,f S A,c J A,f Q L,e T G,d I T]), ([B3,P A E L,M0,P K R S,A0,S9,L9,J2,W7,A2,V7],[a0,a7,a9,a2,a6,a8,d A L,d J J,d L Q,t6,d Q L,a T F,b Q L,a T E,f G I,b Q R,c L L,e I I,x5,f S A,c J A,f Q L,e T G,z8]),
  ([A2,B6,A0],[a0,a7,b2,a2,a6,a8,a5,a3,g A J,d6,j0,f S E,y2,f Q F,c D R,c G D,f L L,f L D,c K I,c O F,c I G,c K O,c K K,f R M,a S E,h2,e S D,f A B,a R Q,c O J,a R O,e I E,e I J,w5,b R D,d S B,g A K,x9,d K O,f G F,d Q J,d A I]), ([S9,P B D K,A0,B6,M1,N A F I,L9,J9,D9],[a0,a7,b2,a9,a2,a6,a8,a5,a3,g A L,b O B,d L Q,e S D,b O G,c D B,t6,d J J,a O Q,d F S,q4,b J A,a O O,b J S,e A R,f L L,d E Q,c R Q,b J I,c K O,e I M,e D E,e M S,c L L,x5,f S A,c D T,f Q L,f G A,w2]),
  ([G2,L9,A0,B6],[a0,a7,b2,a9,a2,a6,a8,a5,a3,x9,f T Q,g A J,g A L,b D T,d6,b O G,c F G,t6,j0,e7,m5,d K O,d M J,b J A,q4,d D I,f Q F,c G D,f L L,c K I,c K O,f G F,b G F,d E Q,f J I,e I M,a M F,a M E,a M G,b J O,b J Q,g A M,a Q R,g7,h2,a Q Q,a B R,e D F,d A I,c S D,d G R,a B F,d Q F,b A J,b K R,b L B,b L G,f A G,d D S,c L L,x5,c G F,d I D,f G A,f Q L,d G M]), ([I3,L8,E3,A1,E7,L3,L0,P I J M,O1,E6,A3,B6],[a0,a7,a9,a2,a6,a8,a5,a J R,d D Q,e B L,d6,t6,j0,m3,n1,f O R,d D T,d F G,f Q F,c J B,c K R,f T T,c K I,e K Q,b K S,e T T,b I T,x7,c B M,c S J,e E J]),
  ([N K M O,L9,B6,A0],[a0,a7,b2,a9,a6,a8,a5,a3,g A J,g A L,g A O,b E B,b O G,c F G,c I A,c L O,c L S,t6,d J J,m3,q4,d R J,d D I,b D O,a T F,c E K,c G D,o9,f L L,a T E,d B S,c K O,b T Q,f Q L,d F G,g A Q,h2,d L T,e T G,c K R,d G E,e K Q,e D A,b I T]), ([J4,B3,N I J M,J6,B6,A3,D2,I9,A1,O1],[a3,n1,e I E,b I T,b L M,e D A,f T E]),
  ([L9,B6,A0],[a0,a7,b2,a2,a6,a8,a5,a3,g A J,g A L,g A O,g A R,d6,b O G,c I A,c J M,j0,d J J,q4,y2,f Q F,c E K,c D R,o9,f L A,c K I,d B S,b B Q,j1,b B O,x5,b F Q,c J J,c L L,f L M,f G I,f5,g A S,d K L,j8,f D E,f O O,a I S,a I R,b J E,d E F,c A O,c A S,e T R,f K M]), ([A5,B6,D0,J3],[b2,a1,a3,q4,d M D,d Q S,c E D,c E Q,c S R,f J J]),
  ([B6,A0],[a0,b2,a2,a6,a8,a5,a4,a1,a3,g A J,g A L,g A T,j0,g8,f R M,b F G,y2,o3,m2,f L D,c J G,q4,d G T,d K E,g4,d M D,f K O,f K Q,y1,b O F,e B D,a L M,e G T,a Q A,l8,e S A,a S G,q3,a L S,b J K,t4,d D L,d D M,a S M,f L I,b J L,d F D,b L F,b A E,c M L,g B A,e K F,f D I,i0,b T O,b J D,e B E,u1,e S S,e T L,a J Q,d G D,c E A,c A J,b K E,e D Q,c R Q]), ([U1,N E G L,D0,E3,J4,P B E L,A0,Q4,A8,E6,B3,D8,N A G I],[a0,a7,b2,b0,e S E,d R F,u1,e S O,f K J,d B O,d I B,e A K,e F S,b K E])
]
private def rsB4 : List (List Lit × List Cid) := [
  ([F8,I4,A0,D0,E3,D6,J3,B0,B7,D4,J4,P B E L,Q4,A8,E6,B3,D8,N A G I,A3,Y2],[b2,b0,a5,a J Q,d G F,d Q T,c T A,w4,g8,g B D,c A I,a Q A,b L R,t4,e B A,e I S,c R M,e F S,c J D,q7,d I B,e G G,f B O,c S M,d S J]), ([P B E L,E3,D0,J0,D4,J9,B7,D6,N A G I,F1,I1,A0,J3,B0,J4,Q4,E6,B3,D8,A3,Y2,B9],[a0,b2,a2,b0,a5,a3,a J Q,d E I,a G A,l3,c I G,d G I,d G F,f E D,g B E,l8,m9,d F T,f D S,f E A,b O J,c E B,c J D,f E G,e I S,e D M,b L R,c R M,d O L]),
  ([O3,M3,A0,R5,G0,F1,E4,D6,D4,J9,V4],[b0,e D Q,e D R,c E B,m1,f E A,f G Q,d A S,d T K]), ([L3,G0,Y2,D6,J9,D0,J0,U1,A0,Q4,A8,R5,F1,D4,V4],[b2,b0,a5,a3,l8,m9,a Q E,d F T,e T M,d L M,d O L,f3,g B G,f E K,c R R,d A S,e F E,d T O,b K O,f G Q,d T M,c E B,e E D]),
  ([U1,V4,J9,Q4,A8,A3,E6,A0,Y2,D6,D0,J0,R5,F1,D4,D8,N A G I],[b2,a6,b0,a1,d R B,d R F,d R G,d O J,a I J,u1,a B I,e S S,g B I,a F S,a E A,a J I,c T A,a O S,e S O,b K E,f K J,c R K,f K R,e T L,c R L,c E A,f D I,e D Q]), ([E3,B7,D0,F6,B0,D4,J9,Q4,A3,E6,Y2,D6,J0,R5,F1,D8,N A G I,A0,I1,J3,J4,B3,B9],[a0,b2,a2,b0,a3,g B F,l3,a F S,g B J,b L R,e B A,e B E,f E D,e F E,d G I]),
  ([B4,J3,A0,S1,B0,D6,D8,E6],[b2,b0,a4,a1,a3,c A D,e S S,u1,c J D,e B E,f B R,f B S,e G J,d S K,c S M]), ([K0,P B G J,A0,F1,J3,G4,M3,S1],[b0,a5,e G K,f E A,f B O,c S M,m9,d S J]),
  ([F0,J3,I1,J4,A0,R0,O3,D6,F1,G4,M3,S1,D0,B0],[a0,b2,a2,a6,b0,a5,a4,a1,a3,u5,e B E,j0,b B Q,c D I,z1,b F G,o3,b K Q,f L I,g B M,c M L,c J D,e E J,e I S,e G L,d S L,c S M]), ([J3,N A G I,D0,J9,J0,I1,D6,A3,Y2,E6,J4,A0,Q4,B3,D8,R5,F1,D4,B0,E5,F6,B9],[b2,a2,b0,a3,a E T,w4,l3,d E S,c A I,g B L,g B K,e F A,e F Q,d G I,d I B,f E K,f K J,g B O,b L R,u1,e S O,f D O,c T A,c E B,l8,d F T,f D S,d O L,b O J,c R M,f E G,e D M]),
  ([Y9,E7,A3,X1,D0,P A D G],[a0,b2,a5,a1,a3,b K T,a B J,g8,e S T,d A J,d D O,e S A,b L E]), ([E3,G4,A8,J9,D0,J0,I1,D6,A3,Y2,E6,X6,D8,D4,J4,A0,J3,F1,M3,O3,B0,E9],[b2,a3,d D O,a F A,e9,d E S,c A I,g B O,b L R,u1,e S O,f D O,c T A,c E B,l8,d F T,f D S,d O L,c D E,c R M,f E G,e D M]),
  ([E7,B0,F1,D0,D6,D8,J9,J0,I1,A3,Y2,D4,J4,A0,Q4,B3,R5,E5,F6,B9],[a0,b2,a2,b0,a5,a4,a1,a3,a F A,b T O,d F A,l3,f M G,b B F,d E S,y8,b M B,g B R,g B Q,a D J,a D K,d S R,d T Q,d B M,d B O,c S M,d A S,f E K,g B S,e S S,u1,c J D,e B E,e G K,z1,b K Q]), ([B0,I1,A0,Y2,D6,B8,Q4,D0,D4,D8,A3,A9,P F K L,F1,J0,J4,B3,R5,F6,B9,A1,J1],[b2,a2,b0,a5,a4,a3,a F A,a F B,l3,g8,d E S,a L M,b M B,a L S,b J L,g B T,i5,d D B,e A S,e G Q,a O I,a G K,z1,y3,d I A,d O S,f I B,b L F,c G J,e E G,e J R,e G L,d S O,c S M]),
  ([Y9,O0,A3,D0,X1,E7],[a0,b2,a2,a6,a1,a3,b K T,g B R,j0,e S T,b M B,d D O,e L D,b L E,d E D,f B F]), ([Q9,P E I M,A8,V1,I1,A0,D0,B2],[b0,a3,a J F,e L D,d J E,f D S,f E G,c I D])
]
private def rsB5 : List (List Lit × List Cid) := [
  ([B2,Y2,A3,X1,M2,Q4,A8,A0,P D F K,D0,A1,O7,V1,I1],[a0,b2,b0,a5,a1,e I Q,a S E,g8,e K F,g D D,a S O,a L M,b M B,e G T,e J Q,a S F,a L L,b J K,a K R,a J M,e F A,e F Q,a I A,a I L,d G I,d I B,g B R,f D S,f K J,l8,e S Q,c T A]), ([B5,J4,A0,A1,A3],[a0,b2,a2,a6,a8,a5,a4,a1,a3,u4,j0,o9,g8,a T L,b S S,c B G,c E Q,c I M,o6,i2,g5,b F G,g9,a T K,l0,a S K,c I K,a S Q,a S T,c I T,a G B,a K J,a M R,d3,c I E,m3,c I G,c I I,a S M,f L I,f M G,m2,f O F,c M L,y8,c J G,i0,b A D,c I J,g D A,a D Q,b J D,g D B,g D E,c T B,e S T,a I L,a I M]),
  ([M3,N B G I,J9,A8,D6,D9,N F G O,G0,I1],[f G Q,f G O,c E B,c E R,e E B,f K I]), ([V1,J3,D6,D2,D0,A5,J9,A0,A8,D9,G0,I1,D8,A3,Q4],[b2,b0,a3,a T O,a S E,c E D,a T M,a S D,c S O,c S Q,c S R,d O S,f I G,f J K,z1,e B D,g D G,c A I,c S I,d B O,e F M,e F T,f B M,b K K,c E B,e A L,x8]),
  ([N B G I,R1,I1,O1,A0,Y2,U0,J9],[b2,b0,e E B,b K O,f I J,d T T,y5]), ([U0,O1,A8,I1,N E G I,P A B F,D0,A0,J9,N B F I,X6],[b0,a4,a3,e D S,e E D,c F J,y4,j7,e F L,c S E,f I J,f J A,c F I]),
  ([J3,F8,D0,D8,A0,F1,D6,A8,I1,N E G I,J9,D2,Q4,N E G L,A5,D9,G0,A3],[b2,b0,a5,a3,a T O,g D I,a M Q,a S I,a S L,d G J,c E E,d M E,i9,d O M,c R T,g D K,c E B,f I L,c S E,e F F,e F L,f B O,e B D,c A I]), ([K0,A5,A3,M3,G0,F1,F4],[a5,f G Q,f I L,d B Q,c E E]),
  ([I3,J9,A8,A3,J4,D0,I1,A0,D2,R0],[a0,a7,b2,b0,a5,a4,a1,a3,a E I,d D O,d D R,u4,a T O,a J D,a J E,b D M,u5,c D A,a E G,a O E,a Q D,c F T,c G A,a Q T,a T M,l1,c D G,c D J,i0,a O F,l0,a O J,e T A,c D L,a F M,a I G,y3,a D O,g D L,d E K,b L F,b L I,e F G,e F O,d G S,d I B,f I O,f J F,t1,b L Q,c G J,e E G,e J J,e G L,d S M,c S M]), ([A5,G9,A0,A8,I1,J9,D2,G0,A3,B2,D0,A7,R0],[a0,b2,a5,a4,a1,a3,u4,d B S,t2,a T O,u5,c D A,c D F,a O A,a T M,c D I,c D J,i0,y4,b L E,d D D,o3,f L J,c D L,l0,e S J,c8,m9,d A J,c T A,g D L]),
  ([N E G I,E7,G0,X6,A3,Y2,A9],[b2,a5,a M O,a O T,l8,e S B,d D K,a S M,e S O,b T O]), ([F2,F4,A8,D0,R0,I1,U0,R1,J9,A0,E3,E4,I2],[b0,a4,a3,a M S,u6,c D F,b R M,c R M,y4,f I J,e D M,j7,c D E,e F E,f E G,c R R]),
  ([G4,I2,D0,U0,A8,I1,A3,E6,J4,A0,J3,M3,A1,R0,P E G I],[a0,b2,a2,a5,a4,a1,a3,b E T,u4,a J E,f D S,u5,c D A,c D F,f D R,f D T,c A D,a L R,b B E,c D E,a L J,a L T,c D I,c D J,i0,y4,b E Q,a M D,f E G,a L S,f M B,f D M,l0,a Q S,b J L,c J G,e D M,e M M,c R M,b J D,b J R,g B S,o5,c A L]), ([F4,M3,A0,U0,A8,I1,A3,J4,D0,A1,R0,G0],[a0,b2,b0,a5,a4,a1,g D F,u5,b M B,c D F,a T O,a L T,c D G,c D I,c D J,y4,a T M,a L S,a T R,o3,f I O,b J L,f J F,f K J,g D O,x8,e E D,c A D,g D Q,b T L,g B R,d F O,g D R,n4,m9,g D S,g D T,d A S,d G I,d T L,e F D,b K K]),
  ([M3,U0,A0,D0,A8,I1,A3,J4,A1,R0,G0],[a0,b2,b0,a5,a4,a1,a3,g E A,u5,c D F,y5,d G S,a L T,c D I,y4,e F L,a L S,o3,b K O,b J L,f K J,d T T,e E D]), ([Q5,R0,A0,A8,I1,A3,J4,A1,D0],[a0,b2,b0,a5,a1,a3,u4,b F R,g D F,u5,f K B,a T O,a L T,c D I,c D J,a L S,o3,f L J,b J L,l0,g D O,c E B,c J D,g E B,f3,i9,e T K,e T O,a S L,f G B,b L E,b T L,g D I])
]
private def rsB6 : List (List Lit × List Cid) := [
  ([U0,R0,D0,A8,I1,A3,J4,A1,A0],[a0,b2,b0,a5,a4,g D F,g E D,u5,c D A,b E S,a L T,c D J,i0,b F O,a L S,b J L,e F K,e F R,e G F,d G S,d I B,c S M,f I O,g E A,q0,b O E,a D D]), ([F4,M3,G0,A0,D2,D0,B0,A3,F1,K0,F6],[b0,a5,f G Q,f I L,t1,a S O,c A M,a S M,e E T,b T O,d G I,f D O]),
  ([M3,J3,D0,A0,G0,D2,B0,A3,F1,K0,F6,S1],[b2,b0,a3,g E F,f B O,y5,d L I,e A A,e T I,l8]), ([R0,I1,A0,A8,D0,A3,J4,A1],[a0,b2,a2,b0,a5,a4,a1,a3,g D F,g E D,g E E,u5,c D A,f K B,a T O,b J M,a L J,c D I,c D J,d O I,i0,g D O,o3,m2,b M F,c D L,e9,c J G,a B K,c A I,e O D,b J D,d E K,a K M,u1,g E G,f3,i9,e T K,a S L,f G B,g D I,b T L]),
  ([K0,G0,D6,P D G K,I1,G4,D2,D0,E7,A1,F4,A8,J5],[a0,a7,b2,a8,a5,a3,f D O,f J D,e R A,b D M,a L T,b T O,c J L,b J B,b D L,u5,f I Q,d E K,e R D,b T L,u3,e J G,c L I,f J B,j1,f M E,x5,c B D,d K R]), ([F1,E7,D0,A1,I1,D2,A8,Q9,A0,B2,G9],[a0,b0,a5,a3,b I L,b B Q,c T O,e L D,f G A,b M D,d E E,b T L,e I R,u3,g D D,e J F,d J F,d E K,b I T]),
  ([G2,A7,A8,S8],[a4,a K Q,c B A,u1,i0]), ([V1,L2,A8],[b2,a4,a S E,d3,c I J,i0]),
  ([O6,F4,A0],[a0,a7,a5,u4,f I O,c3,c K O,f Q J]), ([S8,G5,A1,A8,D2,D0,J5,A7,D6],[a3,g E L,c J D,d E K,e R F,b I T,g E M,d J F]),
  ([L2,N D E J,P D G K,S2,K5,A3,I1,E5,A0,G0,D0,P E F O,G4,D2,A1,F4,A8,J5,M7],[a0,a7,b2,b0,a5,a3,b E Q,u4,a T O,f J D,g E M,b D F,f L T,l0,a T M,b O O,c A I,c K S,f G G,c L A,y1,g E J,d S R,d D D,d D E,d D G,c S M,f B K,f J Q,e G B,e G G,f J T,f M R,f M T,f Q G,b S J,h5,j1,f K A,f D G,f A I,f Q M,c K L]), ([G2,S2,G5,A0,I1,E4,A3,P E F O,D0,N G I M,G4,A8,J5,P D G K,B2,D2,A1,F4,M7],[a0,b0,a5,a1,a3,a T O,g E O,a T M,a K Q,x9,g E L,a K O,e9,b J K,g E R,b B M,e I R,e J F,e R G,f E G,u3,b O J,b T L,d S R,d D D,d D G,c S M,e S J,f B J,f J M,e G E,f J F,f J T,q8,o3,f M T,c K L,h5,f Q M]),
  ([I1,A8,A1,D0,A0,A3,J4],[b2,b0,a5,a3,u4,g D F,g E I,a L Q,c T O,d E S,e L D,e L K,a L O,b M D,a D S,a E B,b J G,b J I,a E S,d E E,d K D,b R T,b S A,x2,d F L,g E O,e T I,f D R,f D S,a Q D,e R I,b E Q,d D O,l0,g E S,g E Q,a I A,a K S,g E J,e R B,c L A,g E K]), ([L2,U3,D2,D0,A1,A0,A8],[b2,a2,b0,a1,a3,u4,b F A,g E M,t7,d J F,b O J,c J T,f K F,b I T,e A E,l0,b D F,d E K,y5,c L D,g E O,f L K,x9]),
  ([X7,K5],[a0,a2,a5,a1,f L J,f L K,b D A,c K O,c L D,b D J,b G O,b B R,f K K]), ([P G J Q,P K S T,N Q R T,G2,G4,P I K R,A7,A3,M1,G6,U6,A8,F4,G5,R6],[f E B,e M G,e O E,b E J,f E K,f J F,t3,d D D,b T L,e T E,f D L,c B F,f O L])
]
private def rsB7 : List (List Lit × List Cid) := [
  ([A0,G4,A9,G2,Y3,P I Q S,K5,X2,A8,A1,A3,J4],[a0,a7,b2,a2,a8,a5,u4,g F B,g D F,d K O,c L D,g8,l0,a O F,a K Q,f L O,b G M,f D Q,g E T,b G L,b F F,v4,f O D,c J S,b F B,c B Q,h5,f D J,f R B,c B E,f G L,f O E,c K L]), ([P I K Q,P D E O,A3,A9,P F I R,V9,K7,U4,U3],[a0,a2,b0,a8,a5,a1,a T Q,b E O,b D T,c M D,f0,d E E,e S R,f L O,f M B,f E E,d D O,c K M,b L E,f O K,f O M,f Q S,f E L,c T G]),
  ([U4,A1,K7,P I K M,A9,G2,A3,D0,F1],[a0,a7,b2,a9,a2,a5,a4,a1,a3,d K O,b E G,z5,f0,b B Q,c B G,a K Q,m2,f M G,d F O,d K T,a K O,l6,c D I,m3,c M M,a G I,a L I,e J F,h0,e F E,d E S,e L D,d L B,o5,b J J,b J R,e O M,g F F,c B E,d K R,e T E,c M G,f E O,c R S]), ([A1,A9,G2,Y3,K5,A8,A3,J4,M2,P I K M,F1,E9],[a0,a2,b0,a8,a5,a4,a1,g F B,b J K,c L D,b B Q,c B G,b G S,f L O,f M G,f L S,h9,g F G,l0,g E T,c D S,e F B,d G I,f D L,g F E,c B L]),
  ([E7,F1,G2,Y3,A8,A7,F4],[b2,a2,a8,a5,a4,a1,a3,a I B,a K Q,n6,b T L,c B A,x9,b A R,c L D,b B Q,c B K,c B G,c A E,a K O,a D R,g F B,c K B,f L O,b D Q,a O F,a R B,a T M,d A E,e T K,g F I,c O D,c Q D,l8,d A J,b1,c A L,o5,d O R,b Q S,b Q T,e L D,e J L,c O M,f D Q]), ([A3,A2,D0,A5],[b2,a3,c M T,c O B,c E D,e T I,d A T,l8,f8]),
  ([D6,U3,A8,F4,A2,B0,Y3,V0,I3,X2,K5],[a0,a2,a8,a5,a1,c G E,f O D,g F B,c L D,a R A,e J I,h5,f L O,f J F,e L G,o3,g1,c K L,f J R,f Q M]), ([Q1,I5,I3,B0,A2,K7,D0,A8,F4],[a1,f J G,f J F,c Q G,c F T,e L G]),
  ([I5,A2,K7,D0,D8,Y6,N G L Q,V0,F1,I3,B0,A8,F4],[a0,a2,a5,a4,g F M,c B S,e J L,b D K,c D I,f S F,m2,l0,f0]), ([K0,A2,F4,D8,B0,P G I O,A0,G0,F1],[b2,b0,a5,f I L,c A M,c O S,f G Q,d B O,a D K,w1,d R B,e O R,b R L]),
  ([G9,A4,Y3,V0,S1,F1],[a5,e J J,e J L,b B Q,a E K,b Q I,b Q T,e J M,t4,a D T,e B I]), ([A2,F1,K5,B0,A8,F4,Y3,D8,G0,I4,A5,M1,P F M O],[a0,a2,b0,a8,a5,a4,a1,a3,g F B,y9,c Q D,c Q E,c L D,b B Q,b B J,f L O,a T R,f M G,b B I,g F K,e K G,b Q G,g F O,c B T,c M M,g F L,g F Q,c G J,g F R,a T K,b A G,f J F,b T E,c F T,o3,e E M,e L G,l4,c K L,d J E,g1,a O R,f J M,f J T,f D R,f Q M,f M T,h5]),
  ([Q1,A1,A8,Y3,X2,A5,G2,A7,F4],[a0,a2,a8,a5,a1,a3,x9,e G M,f J F,c L D,g F B,a O A,o3,f L O,b A I,l4,m3,c K L,a O R,e G O,h0,e T I,b I M,f I I,d D F,d D G,f J G,f J R,c M M,f Q M,f J T,h5,f M T]), ([A3,G9,U1,M1,A5,F4,G0,F1,D0,D8,A8,D2,A1,K7,N G I Q],[a0,a2,b0,a5,a4,a3,d D D,d B S,b B Q,b B I,c F E,e S J,e S L,f G A,y4,c8,b S A,m9,l4,y6,d A J,a D S,d D K,m2,d E S,f0,e M O,u4,b J L,l0,v4,g D L,b L F,e B B,e F T,d I B,t1,c G J,e E G,e J J,e G L,d S M,c S M]),
  ([F1,Y3,A8,G2,A7,F4],[a0,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,b D E,b D G,b L Q,n6,x9,g E L,g F J,b A R,c L D,t6,j0,b B Q,c B K,c B G,g F B,e G M,f L O,b A L,f M G,a O A,a T M,b A F,g F S,g F T,g G A,b I M,b I Q,d I M,e G O,a Q G,l4,y6,a Q M,m2,c G M,f0,a R I,e M K,e M L,g A G,e J E,a B M,l0,f J A,d A D,v4,c F I,e R E]), ([O4,U4,P D E O,A3,B2,E5,V9,P M Q T,P D G Q,A8],[a0,a7,a2,a6,a8,a4,f Q Q,b D M,z5,c M Q,b G G,x5,f M L,b D L,d O D,f S A,c A B,g2,b F T,b L E,e Q A,f Q R,f E M,c T G])
]
private def rsB8 : List (List Lit × List Cid) := [
  ([I1,A3,P M Q T,F9,P D E O,V9,G2,A7,G9,B2,P D G Q,A8,D0,J4,A1],[a0,a2,b0,a5,a4,a3,a E S,c B I,a K Q,x9,g E T,d E E,c B K,a E R,a K O,z5,c M D,f0,a T M,e9,b J K,e O M,f E E,m2,g G D,b L E,z3,m3,j1,h0,e S L,f E I,o5,j2,c M M,b T L,b F E,d F O,d L B,b F D,b J R,c B J,f E L,b E L,c R S,f Q R]), ([A1,G9,A7,G2,A8,D0,L2,F9],[a0,b2,a2,b0,a5,a4,a3,a K Q,b L Q,c B A,x9,g E M,c B I,t7,g5,a K O,i0,g F B,d M B,f G E,b J K,b D I,c D L,c F O,c K T,c L D,a L I,a O T,a Q K,e G O,d E S,e L D,e L K,f A A,a Q D,b I M,b J J,c T M,d D O,d E E,f I I,e9,g G E,f E E,b B L,c K A,g F A,b L E,f Q S,c K D,z5,f0,g G D,c T G,e O M,f M B,j1,f E L,z3,b T L,e S L,j2]),
  ([U4,I4,L3,D0,A2,A7,N F O S,G2,P M Q T,A8,G9,N B D J],[a0,a7,b2,a2,a8,a5,a4,a1,a3,a K Q,b L Q,n6,c A T,c B A,l8,z5,f0,c B K,f M F,c B G,a F D,a A S,b D L,b E D,j9,e T I,m2,a T M,c M J,a G D,c R T,b R K,b R I,l6,c D I,c Q D,q2,a G G,a M A,c B S,e J M,e E S,a L O,f Q R,j1,c Q Q,c R F,f M E,x5,f Q Q,b R E,b S R,e R S,d K R,b T L,c O B,b Q F,b Q G,f B Q,h8]), ([G9,L2,A7,G2,A8,S2,Y3,F9],[b2,a2,b0,a8,a4,a3,a K Q,n6,c B A,x9,g E M,c L D,c B K,g5,a K O,f M D,g F B,f L O,b T D,c D L,c F O,c K S,c K T,a T M,d M B,d M D,g G F,a G I,a L I,a M B,e G O,c Q D,e E S,e L D,e L K,a L O,c B S,c Q G,g1,c Q Q,f Q R,f R B,a F G,c R F,h5,b R L,e R O,f M T,f E E,g G G,f J T,l0,e O Q,c L A]),
  ([A0,Y3,A8,G2,A7,F4],[a0,a7,b2,a2,b0,a8,a5,a4,a1,a3,u4,a K Q,n6,c A T,c B A,x9,g G B,b A R,c L D,c B G,a K O,b D L,i0,g F B,t7,g E M,b B K,f L O,a T G,b O O,c D L,l0,f I I,y1,a L I,c J T,g G I,d T Q,e L K,a T J,b A B,b A I,f J F,d A S,f J E,o3,u3,j1,c K L,b T L,f M A,g F T,g1,f J M,f J T,f Q M,f M T,h5]), ([Y3,F4,G2,A7,A8],[a0,a7,b2,a2,a8,a5,a4,a1,a3,a K Q,n6,c A T,c B A,x9,g G B,g G J,b A R,c L D,c B G,a K O,b D L,i0,g F B,g E M,f0,b B K,f L O,a T G,c D L,f I I,m2,a L I,g G I,c B M,e L K,b A B,f J E,j1,f J B,c M M,o2,f J G,e I B,c Q G,g F T]),
  ([A4,A1,F4,G2,A7,A8],[a0,a7,a2,a6,b0,a8,a5,a4,a1,b I M,b I O,b I Q,a K Q,b L Q,c B A,x9,g G K,j0,c B K,e G O,l9,a K O,i0,g F B,b B T,y2,y6,b J K,b F J,o3,m2,f L D,f J F,c G M,f0,a T M,a R J,g A G,e J E,f7,l0,f J A,d S M,v4,e O A,c S M,e G E]), ([A5,A1,F4,A7,A8,G2],[a0,b2,a2,a6,b0,a8,a5,a4,a1,a3,b L Q,c B A,x9,g E L,g G K,g G L,j0,g8,c B K,c B G,i0,g F B,b B T,y2,i5,b D I,b F I,o3,m2,f L D,f J F,f0,a T M,u4,d D D,g G A,l0,e S J,e S L,b S A,y6,a D S,v4,f O F,d E S,g E T,f I K,a L M,a O M,c E D,a L S,a M T,b J L,g D I,b L F,e B B,e F T,d I B,f G O,f G Q,e J D,c G J]),
  ([A1,F4,A7,A8,G2],[a0,b2,a2,a6,b0,a8,a5,a4,a1,a K Q,c B A,x9,g G K,g G L,g G M,j0,g8,c B K,c B G,a K O,i0,g F B,b B T,a I B,a I I,b T L,y2,b J K,b D I,o3,f L F,m2,c A E,f L D,b B M,b G Q,f0,a R B,a T M,h9,b G O,f T Q,g E T,l0,c J S,b O R,c D S,v4,d S G,e F B,b5,c D K,z2,d F L,d G I,t4,e R M,g F D]), ([A3,A2,B0,D0,Y8,D2,A7],[b2,a3,g F K,b T L,d A E,e T K,d O R,c O D,o5,l8,c A L,d A J,b1]),
  ([F4,G2,A8,A7],[a0,a2,a6,a8,a5,a4,a1,a3,n6,c B A,x9,g E L,g G K,g G O,j0,c B K,c B G,i0,g F B,b B T,y2,b D I,b F J,o3,m2,f L D,f J F,c G M,f0,a T M,b B I,a R J,g A L,c Q D,g F Q,l0,f7,e J L,c G J,b Q T,e J J,g G Q,a D T,b Q I,i8,t4]), ([D0,A4,D6,M3,U0,A2,N A F O,S6,A8,N B F O,V8,N D F O],[a0,b2,a5,a1,a3,g8,b B I,e A E,e L K,e T I,y4,y1,b M B,b Q S,a Q A,q9,e A B,d T S,t4,o3,t9,b Q I,d M E,c G J,e J R]),
  ([N I L O,A0],[a0,a7,a8,a5,u4,f K T,f L L,f Q J,c K O]), ([A0,A2,A8,E1,D8,A7,B0,P F O R,K7],[b2,b0,a1,a3,u4,u2,c Q B,c Q F,y5,d G S,d L I,f J K,l0,c B G,e L K,a D E,c O T,b Q S,d R A,c A L,g G Q,b R L,a S I,a S L,g G S,i9]),
  ([U4,N D F O,K5],[a0,b2,a2,a8,a5,a4,a3,c M D,f0,f L O,m2,e L K,c D I,u5]), ([G2,A8,A7],[a0,a7,b2,b0,a8,a5,a4,a1,a3,a K Q,b L Q,n6,c B A,x9,g E L,g G R,g8,c B K,f M F,c B G,a K O,i0,g F B,c T M,b G B,g I B,c K J,y5,d G S,d L I,u4,u2,g I A,e A F,a G F,a O G,l0,b B I,b E K,e A E,e L K,e T I,b J K,b T L,y4,a D F,a L M,a Q A,o1,l8,u8,e F J,q3,b O O,a L S,t4,e A D,c D M,c D S,f M G,b J L,c G L,e K D,b I Q,e B B,g D L,b L F])
]
private def rsB9 : List (List Lit × List Cid) := [
  ([A5,N D G L,D6,K1,K9,Q4,A8,D0,R0,A3],[b2,a4,a3,c D A,e G Q,c E T,f G D,i0,e A S,a M R,y3,a G K,z1,f I B,d I A,d O S,c G J,b L F,e J R]), ([R0,E7,D0,D6,A1,A0,A3,A8,B3],[a0,b2,a2,a6,b0,a8,a5,a4,a1,a3,a K F,a K G,u5,b M B,c D A,j0,g E M,c D G,c D I,c D K,e I A,i0,y2,f M G,m2,v4,a S M,y8,c J G,g E I,b T O,g B R,a R B,f A T,a R D,a I M,e S S,a I L,u1,c J D,b J D,f B S,e B E,c A I,z1,w4,b K Q,d S R,e G K,c S M]),
  ([J4,D6,A1,D0,B3,A8,A3,A0],[a0,a7,a5,a3,g D F,g E T,d J J,d E K,v4,b I T,c I I,d J F,h0]), ([D6,A1,A8,A0,D0,B3,A3],[b2,b0,a5,a4,a1,a3,g I G,g8,b B I,a R B,f A A,y4,a R D,a Q A,b R T,w3,c F T,t4,a D S,i0,d E S,a K G,b M B,g I F,c E D,a D Q,e G Q,d E K,y3,c E Q,i5,e A S,f I B,g I E,z1,c G J,d S O,d O S,c S M,b L F,e G L,e E G]),
  ([A1,A3,B3,A0,A8,D0],[b2,a1,a3,u4,g I I,l0,o6,g F B,d E K,c I A,b I T,d J F]), ([X7,A2,D0,A0],[a0,a7,a5,a1,g F B,g A L,c D O,f L J,c Q Q,c K O,b R D,f Q J,j4]),
  ([L9,A2,D0,A3],[a0,a7,b2,a3,c D B,c F G,a L Q,f A A,a L O,c O J,c Q Q,e I J,b R D]), ([F1,B1,S2,K5,G9,N E O T,A0,K7,G4,A8,F4,I0,G5,M0],[a0,a5,a1,e J A,b B M,a R L,f E K,f F G,f I M,f F J,f G K,o3,f M T,c K L,h5,f Q M]),
  ([J2,N A D F,N B D J,K5,S2,N E O T,A0,A9,G4,M0,S1,D8,G9,K7,A8,F4,G5,J5],[a0,a7,a6,a8,a5,a3,b L J,b L K,b L L,u4,u2,b R L,b M A,g E O,f L T,c J I,c A K,g I M,l0,o5,a I O,b L Q,a R K,b D I,c K S,c L A,c0,e O K,f F F,g I G,f F J,c O L,f M R,f M T,f Q G,b R J,h5,j1,f F K,e R L,e M F,f Q M,c K L]), ([J0,Q9,A8,A0,D0,D6,M0],[a0,b2,b0,a5,a1,a3,g5,c T O,d J F,e L D,e I F,b M D,g E M,d J E,m3,e J A,o3,f E K]),
  ([Q9,M0,D0,A0,A9,B3,A8,A3],[a0,a7,b2,b0,a5,a3,u4,g I J,e I J,a L Q,c T O,e L D,e L K,x0,g I K,g I L,a J J,a L O,b M D,a E S,c O M,w5,d K D,e I B,l0,l8,a K S,c Q Q,c R E,f D Q,g I Q,f D R,a F G,b R B,a K L,a E J,f M D,i2,b S K,c T I,g I O]), ([G7,Q4,A9,A3,A8,D0,A2,J0,B3,D8,D4],[a3,x0,u1,b Q Q,b B I,b1,b4,y4,d A J,a D J,g D R,d B M]),
  ([G4,D8,A2,A3,P G I O,A0,S1,F1,D6,M0,F0,Q4,A8],[b2,b0,a5,f E K,e I S,c J D,f E A,m9,c O D,f B O,d B O,a D K,e A G,d R B,e O L,b R L]), ([M0,A3,A8,D0,A0,A9,B3],[a0,b2,b0,a5,a4,a1,a3,u4,g I J,g I R,g8,b B I,g I K,a K F,a K G,u5,b M B,b Q S,c D A,y4,l0,e G S,g E M,c D I,a B A,i0,n5,a S M,o3,z1,g I S,e B D,c A I,g I T,a R E,d A S,f E T,a R F,c O I,d T J,d T Q,c O E,c A D,d R B,l8,b R L,a Q B,a Q F,d L M,f3,e J T,t9,c J D]),
  ([A3,A0,A8,D0,A7],[b2,b0,a4,a1,a3,u4,g I D,b B I,g I J,y4,a A R,g F K,g I K,b T L,l0,g J A,c O J,d S E,a Q L,e T S,f A A,a D M,d S I,c I M,w3,d B O,a B D,d B M,i0,z1,g D R,e B D,c J D,c A I,f B O]), ([S1,F1,K0,A0,A4,P J M O,S7],[b0,a8,a5,f D F,a K D,d J E,f E A,a Q J,b S A,t4,b Q I,e L Q,e Q Q,d K G,d A D,d F L,f B O,e E O,d S S,q7])
]
private def rsB10 : List (List Lit × List Cid) := [
  ([F1,S7,A0,K0,A4,D0,S8,A8],[a0,b2,a2,a6,b0,a5,a4,a3,a S R,c J B,b B Q,a S S,g J D,b D R,m3,i0,m2,b S K,y3,c J G,f A Q,b Q A,e G Q,c T O,b M D,e R F,d A D,d F L,d T I,e E S,d R D,e B F,g3]), ([D9,S8,A8,A7],[a4,a O B,z6,y3,i0]),
  ([O1,A9,D0,A4],[a3,a S K,o5,i2,c0,d I G]), ([S8,D6,A0,D0,A8,A7],[a0,a7,b2,a9,a5,a4,a1,c J D,g E L,g J B,g J F,b D M,t5,f M F,g J G,b I B,a K J,h0,g E M,b G E,f M J,m3,g J E,o3,a E Q,b Q K,g I Q,a E M,f A O,f A R,b Q S,a J S,a F T,a D T,b Q I,a F O,t4]),
  ([M0,Q4,A4,A8,A0,D0,D6,J0],[a0,a7,b2,a1,a E Q,b Q K,g I Q,a E M,a Q T,b Q S,a R A,a D T,a J R,a F Q,b Q G,e S E]), ([K0,A9,A0,G0,D4,D8,B3,A2,S7,A4,F1],[b2,b0,a4,f K E,f I B,b E F,c Q B,b F M,b Q Q,g J D,e R A,a O K,b M S,d A D,a O L,d T D,a B S]),
  ([R0,A9,S1,A8,G0,A2,D0,A0,A4],[a0,b2,b0,a5,a4,a1,a3,g J G,u5,b Q S,g8,c D F,c D I,a D T,a E D,a S G,y4,o3,d F T,e G R,a S M,n5,e S A,t4,b Q G,b Q I,e J R,e K B,f K J,a M K,c Q L,d B O,f K R,a M J,e L O,e A M,c Q O,e A J,e S S,e Q K,b R S,e D K,b7,q7]), ([O5,R1,D0,A0],[b2,b0,a3,d A D,d F L,b B I,e E S,y4,b K O,d T B]),
  ([S3,V1,A8,I1,Q9,D0,A0,S1,F7],[a0,b2,a5,a1,a3,e D I,a S E,a L Q,m3,o3,d K F,w9,g J M,e R E,x4,c I D]), ([F2,J5,N B E J,F6,N A D G,B8,F0,D4],[a I K,b R S,e Q O,d O T,q7]),
  ([J5,I3,D0,G0,N B E J,F7,A8,V1,I1,Q9],[b2,a5,a1,a3,g E M,a F F,e R E,a S E,b S L,c A L,c E D,c T O,b B Q,b Q T,c I D,c I G,f F Q,q1,x4,g J Q,e D J,e S M,e S S,m1,d I M,c T B,h6]), ([A9,G0,D0,A0,A8,A2,A4,B3],[a0,b2,b0,a5,a4,a1,a3,u4,g I K,g J G,g8,b B I,l0,a K J,a M R,a S E,b S L,d3,g E M,a S G,y4,c I E,m3,c I I,i0,a S M,o3,v4,g J J,x6,g J K,e T G,c G J,b Q G,g J L,a L Q,c T O,e L D,a L O,d K F,c Q Q,g J O,g J R,d A D,g J M,a B L,e E F,m1,h6,d I M,a Q A,o1,t4,d T F,q7,e S O,d O T,b R S]),
  ([V1,N B G L,X6,D6,K1,G0,M3,D5,N A D G,P A B F,W1],[b2,b S L,c E D,d S T,d O T,f G Q,q7,c G J,w9]), ([O5,D6,D0,D5,A8,D8,A7,D2,M1,R7,A0],[a0,b2,b0,a5,a1,a3,g I D,g J I,g J M,d A D,d F L,g5,a L A,c T I,e L J,e L R,d T E,q6,e E Q,a G M,d K D,a B O,d K G,b K K,b T A,l6,b T D,d T A,o3,d K A,f K J,e S J,e S L,b S A,g J T,a D B,d J F,b M T,d O Q,f I L,q7,c G J,e E A]),
  ([K1,S1,D6,J2,N A D F,D5,M1,J5,G9,N B E J,A4],[a5,q7,b Q I,c R I,d O Q,e Q Q,b S A,c L A,e S J]), ([O4,D9,B3,A8],[a0,a7,a8,a4,b D M,x5,f M L,b D L,c E L,b3])
]
private def rsB11 : List (List Lit × List Cid) := [
  ([M4,J5,B3,D9,P I K S,N Q R T,P I K Q,D6,B9],[a0,a5,e S I,e Q S,v4,f O E,z2,c K L,f O L,f A F,e Q T]), ([N B E J,A2,D0,G0,I3,F7,A8,J5,M3,D6,K1,N A D F,D5,M1,G9,A4,D8],[a0,b2,a1,a3,t8,b S J,b Q I,b S K,b B I,o3,v4,g K B,y4,f K J,d J F,e J R,g J R,n5,b Q S]),
  ([V1,S3,A8,D0,A0,F7,A2,G0,J5,M3,N A D F],[a0,b2,a5,u4,g I K,a S E,l0,a S D,a S O,c I I,b L Q,g J B,a S M,v4,g J S,b L R,e Q S,e R A,c E R,c G J,x4,e D I]), ([U3,D9,B3,J5,F7,E9,P I K S,N Q R T,P I K Q,D6],[a0,a2,a5,a1,f O E,v4,b E M,c K L,n2,y6,z2,f M B,b D B,e A T,f O L,c L K,b S B,e Q T,f A D]),
  ([A2,A0,A8,D0,A7],[a0,a7,b2,a2,a6,b0,a5,a4,a1,a3,f T Q,g A L,g I K,g I D,g J B,j0,b I K,g8,l0,b F G,b I J,g J I,g J S,a I E,b M J,b R R,z6,c E Q,c E S,g K D,l9,i0,a L A,c T I,e L R,a T M,z4,j1,a K T,a B G,d K G,g K A,f M G,f O J,c Q Q,e R B,c L I,b G L,c J S,c K O,e Q R,e R J,c E M,c E O,g K E,g K I,g K F,e Q S,g K G,c E R,e S G,a K G,x4,b L A,a F F,e D I,d I M,b Q T,c G J,a O R,e R F,c F O]), ([R0,E5,I1,Q0,O2,A0,M3,A8,P D G L,Y2,P E K M],[b2,b0,e J O,b M B,f K I,d S O,e O A,c S M,e G E]),
  ([O1,A1,D0,B3],[a3,a S K,d J F,i2,b I T,d E K]), ([E5,A1,D0,B8,I1,Q0,O2,A0,A8,P E K M,D4,A5,G0,Q4],[b0,a1,a3,e K D,b B I,a F J,e F Q,y4,d F I,d I B,e K L,f K J,b M K,e J S,d O K,g K K,d E S]),
  ([A0,A8,A7],[a0,a7,b2,a2,a5,a4,a1,u4,u2,g I D,g8,g J B,g K J,b I L,b I Q,g K L,h0,a S G,c E D,c I A,c I E,m3,c I G,c I I,a S M,g F B,f M G,o3,m2,l0,c G M,c G L,v4,g J I,g K M,a F B,b J K,a A T,e I O,e R J,m1,d K F,g J M,e E F]), ([F1,F0,K7,I5,A1,B1,B8,R6],[a0,a7,a1,e T B,e K Q,b D M,f F R,d G G,b I T,l1,e D B]),
  ([D4,G0,P L O S,N K M O,P B D L,J9,K7,I5,A1,B1,W3,K8,Y1],[a6,d F J,b O D,c B O,c F B,f I D,d S F,e K I,b T K,g K Q,c K R,d B B,e M A,c M K,d A A]), ([K4,J9,A9,D2,Y1,W4,B9,A1,G6,I5,K7,K8,B3,U9,P L O S,R9,R6],[a8,a5,e K T,a S M,a F E,b L S,d E O,e D A,d R R,f I F,d G G,c S K,e T D,m8,b T K,o0,d B S,b I S]),
  ([D1,N F K R,X1,W4,I5,K7,A1,D2,A9,R6,G6,L7,Q8],[b M I,b T K,c E G,d R S,d B S,e K R,c S K,b I S,b I T,e O O,e E K]), ([I1,I5,Q8,B3,B1,A1,P F Q R,P B D L,P I J M,W4,A9,K8,B9,U9,R9,L9,S2],[a0,b2,a6,a8,a3,b E Q,a S E,d F J,a S K,g K L,e L A,i2,b O Q,f L A,f L L,f M Q,a M F,b J K,b M E,c J E,c L G,a M E,q5,a B Q,b J O,g K S,b A A,f I D,g K R,a T T,c J B,g K T,d K K,f O I,c M K,d A A,e Q J,b J F,d E F,e D A,z0,d G G,e T D]),
  ([B0,B8,G6,K7,I5,Q8,B3,B1],[b2,a3,a S E,a S K,d E F,i2,z0,e D A,e T D,d G G]), ([F3,K7,I5,B1,B9,J9,Q8,P F Q R,Y1,R6,G6,A1],[b2,a3,b I T,b J F,a S E,e K R,e Q D,b O A,m8,d R T,c S K])
]
private def rsB12 : List (List Lit × List Cid) := [
  ([N A B L,J2,Y1,R9,K8,D1,D2,A9,B3,P A E L],[a7,d R S,a B E,b M I,b M L,b J R,f I D,d F Q]), ([K7,A9,A1,K8,U3,W4,B3,B9,I5,R9,P A I L,L9,Q8,B1,P F Q R,P B D L],[a0,b2,a6,a8,a3,d F J,a S E,e L A,a S K,g K L,a M F,i2,f L A,f L L,a M E,c L G,b J O,g L D,d E F,e D A,g L B,d G G,e T G,g7,a D A,g L E,c S K,e E I,m8,f G T,o0,b T K,b I S,d B S]),
  ([B0,D1,P B D L,N I L O,P J R S,W4,X7,A1,A9,D2,N K M O,K8,U9,B3],[a0,a7,a9,a6,a8,g F B,a F B,t6,b O Q,d E T,i1,b M E,f I E,a B Q,b T K,d B S,b I S,e O T,e Q F,e Q G,f M O,c T S,d A A,c M K]), ([D1,A1,P F Q R,A9,N I L O,P J R S,P B D L,K8,X7,N K M O,P E F L,W4,D2,U9,B3,Q8],[a0,a7,a9,a6,a8,g L G,c E G,c L G,t6,b I T,b J F,a G S,e K R,e Q J,a G T,o7,a I T,d I J,c M K,f I E,w6,b M I,f M O,u7,e O T,d E T]),
  ([F3,I2,A3,X7,P F Q R,O1,A1],[a9,a6,a3,a D Q,b I T,b J F,t6,e I E,d D T,f D B,i4,i3]), ([A1,A8,A7],[a0,a7,b2,a9,a2,a6,a8,a5,a4,a3,g I D,g K O,t6,g8,f M F,g5,m6,c J K,z5,c M D,f0,b G B,c M J,m2,c J R,b B T,q9,c D I,l4,m3,b D S,b B S,y1,a D L,d R K,a M B,a Q K,h0,a S Q,d B K,a D I,a L O,a Q D,g K L,i2,a K S,b E E,b E I,f L L,f L O,f Q A,x5,b D A,a T F,c E K,z7,j1,c L F,a T E,a O D,f L M,f L A,c M B,c L G,g L A,g L F,g L I,d F M,d I E,b I L,g L J,d E F,i1,e D A,z0,f I E,e T D,b L O,v3,d D T,d Q E,a J O,d G A,h2]),
  ([X5,P B F L,U9,A2,B9,F0,P J R S,K8,X7,A7],[a0,a9,a6,a1,f I E,f G R,t6,f L J,f M M,d G L,e E R,f I D,e R R,c7,c R F,c M K]), ([Y7,L9,E3,J1,S7,G6,L7,Q8,A9,B1],[a0,a7,b2,a9,a6,a8,a3,a E O,a S E,t6,a S K,e B R,g J G,i2,w8,b S M,b T I,e B M,a B B,b R Q,e T D,v3,c T D,a F R,c4,h3,l9]),
  ([R4,R6,S7],[a J T,a K B]), ([X7,A8,A7],[a0,b2,a9,a2,a6,a5,a1,a3,g F B,g I D,g K O,g L K,f Q D,t6,e8,c D O,c G A,o6,f L J,a T F,b A T,b D T,b S Q,c E K,c I A,c J K,z5,j1,a K S,c Q A,b D A,c I G,a T E,h7,a G E,c L F,b Q R,g L L,b Q M,d J F,e I E,f L A,c L G,g L M,c Q S,e K R,g L O,c E G,e T G,f D B,d I E,h2,b Q D,c O F]),
  ([L7,O3,A7,A8],[a0,a7,b2,a2,a6,a8,a5,a4,a3,g I D,g K O,g L K,v1,g8,f M F,g5,c J K,c M D,f0,b G B,m2,c J R,b B T,l4,m3,b B S,a Q K,h0,a S Q,a Q D,i2,c Q A,b Q M,d J F,e I E,b E I,f L L,f L O,x5,b S Q,c E K,j1,e T G,f L A,a Q R,h2,c L G,a Q Q,c O F,g L M,b Q J,c Q S,e K O,e K R,f B T,c E G,b Q D,d I E]), ([N I L O,V9,X8],[a0,a8,a5,u2,f M O,f L L,c L F,b D A]),
  ([L9,D0,O1,A2,A7],[g I L,c E K,g J G]), ([A4,V9,B3,K7,A2,P B D O,U4,R6,A8,D0],[a0,a7,b2,a2,b0,a5,a4,a3,d J J,z5,f0,g8,m2,b B T,l4,m3,c K M,b B S,a O T,h0,d A J,d I M,e T I,o5,g J G,b M Q,b Q F,c0,a O B,g K D,f B I,d I L,n9,c J O,j1,e K S,f J B,c E M,c M M,f O M,e R Q,c R F,f Q S,w7,f O K,e S G,d J M]),
  ([P B D L,O3,A8,A7],[a0,a7,b2,a2,a8,a5,a4,a3,g I D,g K O,g L K,g L Q,g L R,b D M,f M F,g5,z5,c M D,f0,c Q T,b D L,c M J,f G R,f I A,f I F,m2,c R D,a L B,q9,c D I,l4,m3,a L D,y1,a M B,a O T,h0,a S Q,a F L,c R A,d B K,a L O,i2,g L S,c Q Q,e L B,f A A,g L T,g M A,e Q L,a E E,c O J,c O O,a F G,b R B,e I G,e J A,b R I,f M D,f G S,e J B,c K T,j1,f M E,f Q Q,b S F,f E M]), ([A3,X5,A2,A8,U4,O3,B3,Y7],[a0,a7,b2,a2,a8,a5,a4,a3,a E L,a E O,b D M,z5,c M D,f0,f M F,g5,e D O,e I J,b D L,m2,c M J,a K A,e I G,q9,l6,m3,f G S,y1,a G M,e D L,a S Q,d B K,a G J,a G L,i2,a F I,a F R,a F K,b R B,b R D,b R I,f M D,f L O,e J B,c K T,e L B,j1,c O O,f M E,f Q Q,b S F,f E M])
]
private def rsB13 : List (List Lit × List Cid) := [
  ([D0,Y7,M1,A8,A7,A4],[a0,a7,b2,a2,b0,a5,a4,a3,g I D,g K O,g L K,g L Q,b D M,e B T,g5,z5,f0,b D L,m2,q9,l6,c D I,l4,m3,c K M,y1,a G G,a G M,a M B,a O T,h0,d B I,e E S,a G L,a L O,d I M,g J G,c R E,g M A,a F K,a K S,b Q F,a I E,b R R,g K D,a M I,e R M,b R I,e R B,l9,j1,x4,c F E,e R L,c E R,c R I,c M M,e Q S,b K E,e R T,e B O,c R F,f B Q,f Q S,e Q R,f O K,c E M]), ([O3,A8,A7],[a0,a7,a2,a6,a8,g I D,g K O,g L K,g L R,g M B,j0,z5,c M D,g M D,y2,f G R,f I F,g M E,o8,f L L,f L O,g L S,f I D,a T F,b S Q,e B S,a T E,a G E,l2,c S B]),
  ([S7,U4,R4,A8,K7],[a0,a9,a5,a4,x6,d J B,b G A,c M M,b F T,f M G,j1]), ([I5,O9,B3,D2,E9,A2,A3,J6,K7,R4],[a8,d A O,f E O,d S B,c O O,b R D,e L B,f L O]),
  ([A8,A7],[a0,a7,b2,a9,a2,a8,a5,a4,a3,g I D,g K O,g L K,g L Q,g M F,g8,f M F,g5,c M D,f0,a R G,a R L,g M G,g9,c M J,m2,e I J,a S A,b B T,q9,l6,c D I,m3,a R T,b B S,y1,e B K,a M B,v0,a S Q,d B K,c O R,a L O,b R A,i2,g M I,c M M,f M A,j1,f E J,x5,n0,e L F]), ([X3,P I K Q,G4,N Q R T,W0,B2,L2,S2,P I J M],[f O A,f M S,c A B,c L B,f E F,f Q O]),
  ([P I K Q,L1,A0,F7,M0,P D J K,N E O T,G4,W0,B2,L2,S2],[a0,a7,b2,a5,a3,f T Q,e I J,a L S,g8,b R B,a L M,g M K,a J F,f F J,f Q T,f F E,e O J,a R S,c K O,e M E,f O T,b R F]), ([A2,A3,A7],[a0,a7,b2,a2,a6,b0,a5,a4,a3,g M J,b D M,j0,g8,g5,c L L,c M L,c M S,b D L,b F G,g A L,u2,f L I,g F K,b B Q,q3,b T A,c D G,c F K,c I E,c K G,b T L,y1,a G M,u5,a M B,a O T,h0,d T Q,g J M,e L D,a L O,e T Q,f A A,o5,f G D,d A S,e R D,w5,c Q Q,c O G,c O J,f5,f F D,e I J,a F G,b R G,g M L,f G J,d K R,f D J,f Q J,c J S]),
  ([A9,P I K Q,W0,G2,N E O Q,G4,P F I Q],[a2,f B E,f D L,c B D,f O G]), ([P E L Q,A3,A7],[a0,a7,b2,a2,a6,b0,a5,a4,a3,g M J,g M M,b D M,j0,g5,c L L,c M L,c M S,b D L,b F G,f T Q,u2,f L G,f L I,c M I,b B Q,q3,b T A,c D G,c F K,c I E,c K G,a R S,d E B,y1,a G M,u5,a M B,a O T,h0,d R M,e I J,d S R,d T Q,g J M,d E S,e L D,a L O,e T I,g K L,b J K,c S M,d A S,e R D,b J I,c T F,a J O,c B A,e G I,e M I,d R L,e D D,e M T,g M K,g M O,d A Q,b M J,b R R,a B T,c R J,f B L,f J T]),
  ([P I K Q,A3,A7],[a0,b2,a2,a6,b0,a8,a5,a4,a3,g M J,g M M,g M Q,j0,g5,c G R,c L L,l3,c M L,c M S,i7,b F G,y2,f T Q,u2,f L I,a R M,b B Q,q3,b T A,c D G,c F K,c I E,c K G,y1,a G M,u5,a O T,a Q K,h0,d S R,d T Q,g J M,d E S,e T I,a Q D,f G E,g K L,c S M,d A S,e R D,b J I,d D O,c B A,a G O,e M I,f B D,g M K,e G A,g M O,b L E,a J K,b T L,j2,h4,f A G,f J T,b A K]), ([A3,A7],[a0,a7,b2,a2,b0,a5,a3,g M J,g M M,g M R,b D M,g8,c L L,c M S,b D L,b O I,c D D,c I B,u4,u2,d E S,d S R,g K L,b J I,c S M,a K Q,e M T,a K O,b J K,g2,e G D,f Q J,c J S]),
  ([P E I K,A0,I3,J5],[a0,a7,b2,a5,u4,e Q M,b D M,g8,b D L,c J S,h8,f Q J]), ([X3,P I K Q,F4,N Q R T,W0,D9,L2,S2,P I J M],[f O A,f M S,c E L,c L B,f I T,f Q O]),
  ([B0,G1,P E G M,A0,M6,S7,A2,V6,M1],[f T Q,g1,c Q D,f Q T,f J T,a I Q,b A K,f A G]), ([A7],[a0,b2,a2,a6,b0,a5,a4,a3,g M J,g M S,j0,g5,c L L,c M L,c M S,b F G,f T Q,u2,f L I,b B Q,q3,b T A,c D G,c F K,c I E,c K G,y1,a G M,e B K,u5,a O T,h0,e A E,g J M,e L K,d I M,f G E,g J G,y5,a M L,e R D,b I M,b Q E,a O B,z6,f A E,a O A,b Q G,g M T,f A M,g O A,g O B,n6,e O G,e Q T,c E L,f O G])
]
private def rsB14 : List (List Lit × List Cid) := [
  ([A2,D0,N A F O,N B F O,D6,M3,V8,N D F O],[a0,a7,b2,a2,a5,a3,g O D,e A E,e T I,a S D,f F M,y1,b O F,d R B,l8,d R I,q3,f8,d M L,c M L,d8,g G S,b R L]), ([A0],[a0,a7,b2,a2,a6,b0,a5,a1,a3,g O D,u4,u2,g8,e3,d J J,d K O,c3,f F M,f F O,g E O,b B I,f K B,f F L,a T A,f Q J,y5,d G S,d K D,d L I,y4,f G B,a K I,c K O,e A E,e F L,e L K,e L M,e T I,i9,f L J,y1,b O F,b K O,a L M,o1,l8,l0,q3,q9,b O M,d T T,a L S,e A D,a G R,g O E,a T S,e1,d M L,o3,v4,b J K,b J L,c G K,c M L,u8,d M E,d8,e K D,e E D,b O O,b I Q,b M F,e B D,g D L,a B K]),
  ([S9,Y1,J9,A1],[a0,a7,b2,a9,a2,a6,a8,a5,g O D,g O F,d L Q,e S D,a O S,t6,c D J,d K O,z5,c M S,a O T,u5,x5,a M M,j1,e T G,f G A,d F R,b J R,e A R,v3,b J J,e D E,e Q E]), ([N D F O,A1],[a0,a7,b2,a9,a2,a6,a8,a5,a4,a3,g O D,g O F,t6,j0,f M F,m5,c3,z5,c M S,g I B,y2,b G B,x5,c D B,c F G,c K J,j1,a L Q,e L K,e L M,f G F,n7,f G A,a L O,c G B,f L L,a M F,a L E,c M M,a M E,e I K,b J O,b I M,g O G,h2,a J O,e D F,d D T,c S A,d G O,d Q F,f D D,b L D]),
  ([A1],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a3,g O D,g O F,g O I,t6,g8,g5,e3,m5,d J J,c3,z5,c M D,f0,c M S,b J A,g0,x5,d E R,c D I,l4,c J O,j1,f I O,f I R,a M B,a O T,a Q K,f I S,f G A,a L O,a Q D,c M M,i1,e I K,e I M,b I M,a M F,a M E,b J O,g O G,h2,a J O,e D F,d D T,c S A,d G O,d Q F,f D D,b L D]), ([K5,V6],[a0,b2,a2,b0,a8,a5,a3,g O D,g O F,g O J,c M D,f0,f I R,f L O,g0,a L G,l6,a L F,a G I,c R E,e E S]),
  ([L9,A3],[a0,a7,a9,a2,a6,a8,a5,a4,g O D,g O F,g O J,t6,f M F,e7,d K O,c3,c M S,b G B,u9,x5,c K J,h2,j1,e S D,f A B,f G A,c O J,d A G,e I J,d Q J,b R D]), ([K5],[g O F,g O K,g I B]),
  ([N D F O],[a0,a7,b2,a9,a2,a6,a8,a5,a4,a3,g O D,g O F,g O J,g O M,t6,g8,f M F,c3,z5,c M S,b S T,c D B,c F G,g O L,b G B,x5,a L Q,e L K,e B J,c K J,c J O,j1,a L O,e L I,e L M,f G F,f L Q,f G A,b R D,a L E,c M M,d S D,e I K,v7,b Q F,f D D]), ([M4],[a0,a7,a9,a2,a6,a8,a5,g O D,g O F,g O J,g O M,t6,d J J,d K O,c3,c M S,g O L,x5,b O T,j1,f G A,d I J,e S D,a Q R,h3,a Q Q,b Q J,e I L,e K O,c T K,c Q S,d Q I,e B Q,b K G]),
  ([U9],[a0,a7,b2,a9,a2,a6,a8,a4,a1,g O D,g O F,g O J,g O M,g O Q,t6,f M F,d J J,c3,z5,c M S,b D T,c F G,a Q O,b G B,x5,d4,c G G,c G F,f G F,n7,f G A,c Q D,c M M,c T K,e A Q,d K B,d Q I,f L J,z9,f D A]), ([],[a0,b2,a2,b0,a3,g O D,g O F,g O M,g O O,g O Q,g O R,z5,b O G,c F G,g O L,d R O,e I K,c T M,b Q F,f I O,f D A])
]

private def rupStepsB : StepTree := .node (.node (.node (.leaf rsB0) (.node (.leaf rsB1) (.leaf rsB2))) (.node (.node (.leaf rsB3) (.leaf rsB4)) (.node (.leaf rsB5) (.leaf rsB6)))) (.node (.node (.node (.leaf rsB7) (.leaf rsB8)) (.node (.leaf rsB9) (.leaf rsB10))) (.node (.node (.leaf rsB11) (.leaf rsB12)) (.node (.leaf rsB13) (.leaf rsB14))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_B : checkProof initClausesB origSpecsB rupStepsB = true := rfl

private def initClausesC : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [P Q R S], [P M O Q], [X9,E7], [X9], [P L O R], [P G J K], [P I O R], [N I L M], [B9]]

private def spC0 : List (OrigSpec) := [
  .m1T A B D E, .m3F A B D E, .m3T A B D G, .m3F A B D O, .m2T A B E G, .m3T A B E G, .m3F A D E F, .m1T A D F G,
  .m1F A D F J, .m2T A E F G, .m3F A I J K, .m2T B D E G, .m3T B D E G, .m1T B D E I, .m1F B D E J, .m3F B D E O,
  .m1T B D F G, .m3F B D F I, .m3F B D I O, .m2T B E F G, .m3T B E F I, .m3T B E F J, .m3F B E L O, .m3F B F L O,
  .m3F B I J K, .m2F D E F I, .m3F D E F I, .m1T D E F J, .m2T D E F J, .m3T D E F J, .m2T D E F M, .m3T D E F M
]
private def spC1 : List (OrigSpec) := [
  .m1F D E G I, .m2T D E G M, .m3T D E G M, .m1T D E I J, .m3T D E I J, .m1T D E I L, .m2F D E I L, .m2F D E I O,
  .m3F D E I O, .m3F D E L O, .m3F D F G J, .m2T D F G M, .m3T D F G M, .m1T D F I J, .m2T D F I J, .m3F D F I J,
  .m1T D F I L, .m2F D F I L, .m2F D F I O, .m3F D F I O, .m3T D G I J, .m2T D G K M, .m3T D G K M, .m3F D I J L,
  .m1F E F G I, .m1F E F G J, .m2T E F G M, .m3T E F G M, .m1F E F I J, .m1T E F I J, .m2F E F I J, .m2T E F I J
]
private def spC2 : List (OrigSpec) := [
  .m3F E F I J, .m2F E F I O, .m3F E F I O, .m1F E F J O, .m2F E F L O, .m3T E G I J, .m3T E G J K, .m3T E G K Q,
  .m2F E I J O, .m2F E I L O, .m3F E I Q R, .m3T F G I J, .m1F F G I M, .m2T F G J K, .m1F F G J M, .m2F F G K L,
  .m3F F G K L, .m3F F G K M, .m3T F G L M, .m1F F I J K, .m3F F I J K, .m2T F I J L, .m3F F I J M, .m1T F I J O,
  .m2F F I J O, .m2F F I L M, .m3F F I L M, .m1T F I L O, .m2F F I L O, .m2F F I O T, .m3F F I O T, .m2T F J K M
]
private def spC3 : List (OrigSpec) := [
  .m3T F J K M, .m2F F L Q R, .m1T G J K L, .m2T G J K M, .m3T G J K M, .m2T G J L M, .m3T G K L Q, .m3T G K L S,
  .m3F I J K L, .m1F I J K R, .m1F I J L M, .m1F I J L O, .m2T I K L M, .m2F I K M Q, .m3F I K M Q, .m3F I K M R,
  .m3F I L M O, .m1F I L M Q, .m3F I L M R, .m3F I L M S, .m2F I L R S, .m1F I O Q R, .m3F I O Q R, .m1F J K L M,
  .m2F J K L O, .m3F J K L O, .m1F J M Q R, .m2T K L M R, .m2T K L O R, .m3T K L O R, .m1T K L O S, .m1T K L R S
]
private def spC4 : List (OrigSpec) := [
  .m2T K L R S, .m3T K L R S, .m3F L O Q R, .m2F L R S T, .m2T M Q R S, .m3T M Q R S, .m2F O R S T, .k5 A B D E F,
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E M, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F M, .k5 A B D G K,
  .k5 A B D G M, .k5 A B D I J, .k5 A B D I K, .k5 A B D J K, .k5 A B D K M, .k5 A B E F G, .k5 A B E F M, .k5 A B E G M,
  .k5 A B F G M, .k5 A B F J M, .k5 A B G K M, .k5 A D E F G, .k5 A D E F M, .k5 A D E G M, .k5 A D E I J, .k5 A D F G M
]
private def spC5 : List (OrigSpec) := [
  .k5 A D G K M, .k5 A E F G M, .k5 A E G K M, .k5 A E I O R, .k5 A E J K M, .k5 A F G K M, .k5 A F J K M, .k5 B D E F G,
  .k5 B D E F M, .k5 B D E G K, .k5 B D E G M, .k5 B D E I J, .k5 B D F G M, .k5 B D F J M, .k5 B D G K M, .k5 B D J K M,
  .k5 B E F G M, .k5 B E F I J, .k5 B E F I K, .k5 B E F K M, .k5 B E G K M, .k5 B E J K M, .k5 B F G K M, .k5 B F J K M,
  .k5 B G J K M, .k5 D E F G M, .k5 D E F I J, .k5 D E F I L, .k5 D E F J M, .k5 D E G K M, .k5 D E I O R, .k5 D E J K M
]
private def spC6 : List (OrigSpec) := [
  .k5 D E J L M, .k5 D F G K M, .k5 D F G L M, .k5 D F G R S, .k5 D F I O R, .k5 D F J K M, .k5 D F J L M, .k5 D F L R S,
  .k5 D G J K M, .k5 D G K L M, .k5 D G K R S, .k5 D K L O R, .k5 E F G I J, .k5 E F G J K, .k5 E F G K M, .k5 E F G L M,
  .k5 E F G R S, .k5 E F I O Q, .k5 E F I O R, .k5 E F J K M, .k5 E G J K M, .k5 E G K R S, .k5 E G Q S T, .k5 E I Q R S,
  .k5 E K L O R, .k5 E M Q R S, .k5 F G J K M, .k5 F G K R S, .k5 F I O R T, .k5 F I Q R S, .k5 F J L O Q, .k5 F J L Q S
]
private def spC7 : List (OrigSpec) := [
  .k5 F J M Q R, .k5 F J M R S, .k5 F M Q R S, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R, .k5 G J K M S, .k5 G J K O Q,
  .k5 G J K O R, .k5 G J K R S, .k5 G J L M R, .k5 G J L M S, .k5 G J L O Q, .k5 G J L O R, .k5 G J L R S, .k5 G J M Q R,
  .k5 G J M R S, .k5 G J M S T, .k5 G J Q R S, .k5 G K L M Q, .k5 G K L M R, .k5 G K L M S, .k5 G K L O Q, .k5 G K L O R,
  .k5 G K L Q R, .k5 G K L R S, .k5 G K L R T, .k5 G K Q R S, .k5 G L M Q R, .k5 G L Q R S, .k5 G M Q R S, .k5 K L M O Q
]
private def spC8 : List (OrigSpec) := [
  .k5 K L O R T, .k5 K L Q R S, .k5 K L R S T, .k5 M O Q R S, .k5 M Q R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E G J,
  .k6 A B D E I O, .k6 A B D E I T, .k6 A B D E L O, .k6 A B D E O Q, .k6 A B D E O R, .k6 A B D F I O, .k6 A B D F I T, .k6 A B D I L M,
  .k6 A B D I O T, .k6 A B D L Q R, .k6 A B D O Q R, .k6 A B D O R S, .k6 A B D R S T, .k6 A B E F I O, .k6 A B E G K L, .k6 A B E I O T,
  .k6 A B E O R S, .k6 A B F I O T, .k6 A B I J K L, .k6 A B I L M O, .k6 A B O R S T, .k6 A D E F I O, .k6 A D E F O T, .k6 A D E I O T
]
private def spC9 : List (OrigSpec) := [
  .k6 A D E I R S, .k6 A D F I O T, .k6 A D F J K L, .k6 A D I L M O, .k6 A D J L O T, .k6 A D O R S T, .k6 A E F I O T, .k6 A E F I Q R,
  .k6 A E F J K L, .k6 A E I J K L, .k6 A E I L M O, .k6 A E O R S T, .k6 A F I J K L, .k6 A F I L M O, .k6 A F O R S T, .k6 A I J K L O,
  .k6 A I K R S T, .k6 B D E F G J, .k6 B D E F I O, .k6 B D E F I T, .k6 B D E F J O, .k6 B D E F Q R, .k6 B D E G K L, .k6 B D E I L M,
  .k6 B D E I O Q, .k6 B D E I O T, .k6 B D E J L O, .k6 B D E L Q R, .k6 B D E O Q R, .k6 B D F I O T, .k6 B D F I Q R, .k6 B D F J K L
]
private def spC10 : List (OrigSpec) := [
  .k6 B D F L Q R, .k6 B D I J K L, .k6 B D I L M O, .k6 B D J K L O, .k6 B D O R S T, .k6 B E F I O T, .k6 B E F L M O, .k6 B E I J K L,
  .k6 B E I L M O, .k6 B E J K L O, .k6 B E O R S T, .k6 B F I J K L, .k6 B F J K L O, .k6 B F O R S T, .k6 B I J K L O, .k6 B I K R S T,
  .k6 B I L R S T, .k6 D E F G K L, .k6 D E F I O T, .k6 D E F J K L, .k6 D E F J L O, .k6 D E F L Q R, .k6 D E I J K L, .k6 D E I L M O,
  .k6 D E I R S T, .k6 D E O R S T, .k6 D F G K L S, .k6 D F I L M O, .k6 D F J K L O, .k6 D F O R S T, .k6 D I J K L O, .k6 D I K R S T
]
private def spC11 : List (OrigSpec) := [
  .k6 D I L M R S, .k6 D I L R S T, .k6 E F G K L S, .k6 E F I L M O, .k6 E F J K L O, .k6 E F O R S T, .k6 E I J K L O, .k6 E I J L Q R,
  .k6 E I L R S T, .k6 F I J K L O, .k6 F I J K L Q, .k6 F I K M Q R, .k6 F I K R S T, .k6 F I L R S T, .k6 F J K O S T, .k6 I J K L O T,
  .k6 I J K L S T, .k6 I J L R S T, .j44 A G E F B D, .j44 A I B D E F, .j44 A I B D E G, .j44 A I B D F G, .j35 A I B D E F, .j35 A I B D E G,
  .j35 A I D B E F, .j35 A I D B E G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I F B D E, .j35 A I F B D G, .j44 A J B D E F, .j44 A J B D E G
]
private def spC12 : List (OrigSpec) := [
  .j44 A J B D F G, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B E F G, .j44 A J B F D E, .j44 A J B F D G, .j44 A J B F E G, .j44 A J D E B F,
  .j44 A J D E B G, .j44 A J D E F G, .j44 A J D F B E, .j44 A J D F B G, .j44 A J D F E G, .j44 A J E F B D, .j44 A J E F B G, .j44 A J E F D G,
  .j44 A J E F E G, .j44 A J F I D G, .j35 A J I B D E, .j35 A J I B D F, .j35 A L I E G J, .j44 A O B D F J, .j35 A O B D E I, .j35 A O B D F I,
  .j35 A O B E F I, .j35 A O B E J L, .j35 A O D B E I, .j35 A O D B F I, .j35 A O D E F I, .j35 A O D I L M, .j35 A O E B D I, .j35 A O E B F I
]
private def spC13 : List (OrigSpec) := [
  .j35 A O E D F I, .j35 A O F B D I, .j35 A O F B E I, .j35 A O F D E I, .j44 B I D E F G, .j35 B I D E F G, .j35 B I E D F G, .j35 B I F D E G,
  .j44 B J D E F G, .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J E F D G, .j44 B J E I D F, .j44 B J E I D G,
  .j44 B J E I F G, .j44 B J F I D E, .j44 B J F I D G, .j44 B J F I E G, .j35 B J F D E G, .j35 B J I D E F, .j35 B J I D F G, .j35 B J I E F G,
  .j44 B L D E G J, .j44 B L D E G K, .j44 B L D F G K, .j44 B L D I E J, .j44 B L D I F J, .j44 B L D I G J, .j44 B L D I G K, .j44 B L E F G K
]
private def spC14 : List (OrigSpec) := [
  .j44 B L E I D K, .j44 B L E I F J, .j44 B L E I G K, .j35 B L D F G K, .j35 B L E D G K, .j35 B L E F J K, .j35 B L F D G K, .j35 B L F E J K,
  .j35 B L I D F J, .j35 B L I D G J, .j35 B L I D G K, .j35 B L I E G K, .j35 B L I E J K, .j35 B L I I J K, .j35 B O D E F I, .j35 B O D F J L,
  .j35 B O D I L M, .j35 B O E D F I, .j35 B O E D F J, .j35 B O E D J L, .j35 B O F D E I, .j35 B O F D E J, .j35 B O F D J L, .j35 B R D E J L,
  .j35 B R O D F I, .j35 B R O D F L, .j35 B R O D J L, .j35 B R O E F L, .j35 B R O E J K, .j35 B R O E J L, .j35 B R O F J K, .j35 B R O I L M
]
private def spC15 : List (OrigSpec) := [
  .j44 D J E I F G, .j44 D J F I E G, .j35 D J I E F G, .j44 D L E F G K, .j44 D L E I F J, .j44 D L E I G K, .j44 D L E I J K, .j44 D L F I G K,
  .j44 D L F I J K, .j35 D L E F G J, .j35 D L E F G K, .j35 D L E F J K, .j35 D L E I J K, .j35 D L F E G J, .j35 D L F E G K, .j35 D L F E J K,
  .j35 D L I E F I, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J, .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K,
  .j35 D L I F J K, .j35 D L I I J K, .j35 D O E F J L, .j35 D O E I L M, .j35 D O F I L M, .j35 D O I E F I, .j35 D O I F G L, .j44 D Q F G E M
]
private def spC16 : List (OrigSpec) := [
  .j44 D Q F I G M, .j44 D Q F J E M, .j44 D Q F L G M, .j44 D Q J K E M, .j44 D Q J K F M, .j44 D Q J L E M, .j44 D Q J L F M, .j44 D Q J L G M,
  .j35 D Q L I L M, .j35 D Q O I L M, .j44 D R I O F G, .j44 D R I O G K, .j35 D R O E F J, .j35 D R O E F L, .j35 D R O F L Q, .j35 D R O I J M,
  .j35 D R O I L M, .j35 D S R I L M, .j44 E L F I G K, .j44 E L F I J K, .j35 E L F I J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K,
  .j35 E L I I J K, .j35 E O F I J K, .j35 E O F I L M, .j35 E O F J K L, .j35 E O I F G L, .j35 E O I G K L, .j35 E O I J K L, .j35 E O L I L M
]
private def spC17 : List (OrigSpec) := [
  .j44 E Q F L G M, .j44 E Q I O F M, .j44 E Q I O G J, .j44 E Q I O G M, .j44 E Q I O K L, .j44 E Q J K F M, .j44 E Q J K G M, .j44 E Q J L F M,
  .j44 E Q J L G M, .j35 E Q F I L M, .j35 E Q I F G M, .j35 E Q L I L M, .j35 E Q O I L M, .j44 E R I O F G, .j44 E R I O G K, .j44 E R J L F G,
  .j35 E R I F L Q, .j35 E R O F I Q, .j35 E R O I J M, .j35 E R O I L M, .j35 E T I F I O, .j35 E T I J L O, .j35 F L I I J K, .j35 F O I G K L,
  .j35 F O I J K L, .j35 F O L I K M, .j44 F Q I O G J, .j44 F Q I O G L, .j44 F Q I O G M, .j44 F Q J K G M, .j44 F Q J L G K, .j44 F Q J L G M
]
private def spC18 : List (OrigSpec) := [
  .j35 F Q L I J M, .j35 F Q L I K M, .j44 F R I L K M, .j44 F R I O G K, .j44 F R I O J K, .j44 F R I O J Q, .j35 F R O I J M, .j35 F R O I K M,
  .j35 F R O I L M, .j44 F S I R J M, .j44 F S J R G Q, .j44 F S L R J M, .j35 F T I J L O, .j44 G T L O R S, .j35 I Q O J K L, .j35 I R O J K L,
  .j35 I R O J K Q, .j35 I R O J L Q, .j35 I R O K M Q, .j35 I R O L M Q, .j44 I S Q R K M, .j35 I T O J R S, .j35 I T O K M S, .j35 I T O K R S,
  .j35 I T O L Q S, .j35 I T O L R S, .j44 K R L O O Q, .j44 K T L O R S
]

private def origSpecsC : SpecTree := .node (.node (.node (.node (.leaf spC0) (.leaf spC1)) (.node (.leaf spC2) (.leaf spC3))) (.node (.node (.leaf spC4) (.leaf spC5)) (.node (.leaf spC6) (.node (.leaf spC7) (.leaf spC8))))) (.node (.node (.node (.leaf spC9) (.leaf spC10)) (.node (.leaf spC11) (.node (.leaf spC12) (.leaf spC13)))) (.node (.node (.leaf spC14) (.leaf spC15)) (.node (.leaf spC16) (.node (.leaf spC17) (.leaf spC18)))))

private def rsC0 : List (List Lit × List Cid) := [
  ([I7,A2,B4,P D G K,A3,A9,D3],[a0,a7,a9,a2,a6,a5,a4,a1,a3,n4,g9,e9,e3,n0,d3,v1,g5,y9,l4,m6,b E E,c F B,c F Q,b B I,l6,b T E,a R D,a O Q,c D F,b L M]), ([L6,N B E J,D3,B4,B2,P B D K],[a8,a5,a4,a3,a R K,b A F,a Q O,i3,a R G,b Q R,b T D,i4,b D F,a M R,b K T]),
  ([D1,E0,I4,D3,A1,W8,A9,B0,E7],[a9,a2,a5,a4,a1,a3,t4,a S M,e9,a R G,e3,a K D,d3,g5,l4,b F M,b G D,c A R,a M D,a L R,b D F,b O Q]), ([B8,Y9,B7,Q6,D3,A4,B4,N E I Q],[a0,a7,a9,a2,a5,a4,a1,a3,n4,c A I,a S F,e9,h0,i2,e3,a K D,a F I,b S T,d3,v1,c D F,a L F,a M L,a S T,g5,y9,a Q F,b B R,z6,m6,q9,c E F,a M G,b Q K,b L F,a Q D,c A D]),
  ([A1,E1,D3,A7,G7,A4],[a5,a3,a L M,a L G,h0,b F M,b S S]), ([E1,G7,S3,U7,B3,D3],[a5,a3,b D S,b F M,h0,b L J,b O I,a M F]),
  ([K9,Y8,Q7,A5,A1,G7,K4,O9],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,c F G,g9,a R T,a S L,c G B,c G D,i7,e9,a R G,e3,l1,a K T,c I J,a T I,d3,q1,a T F,a S I,h7,a J T,c A S,a L E,c I K,a L J,b J O,b F A,a K O,c G L,a K R,a T L,x1,b R I]), ([I9,O9,D3,Q7,A1,G7,K4,D1],[a0,a7,b2,a2,a6,a8,a5,a1,a3,a M S,t4,n4,a R L,g9,a G M,a R M,a R G,h0,a J J,a G L,a K T,a G S,a E J,a G O,a I E,a I J,a E L,a M Q,a E K,a L R,b O T,c I T,b D I,b D S,b E E,a M I,b S S,b G L,a Q M,b A E,c B T]),
  ([L3,G3,N K L S,A1,J7,D9],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,t7,g9,a R T,i7,e9,i3,e3,l1,a J R,n0,i4,d3,q1,a I L,a Q M,g5,h7,a J T,c B T,c E O,c E A,b J M,c G G,a D T,a K R,b G M,a D S,a R J,a D F,a L R,b R E]), ([L6,G2,B0,A1,J7,D9],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,n4,g9,a S G,b A F,b A R,a O A,e9,i3,h0,e3,a J J,n0,a K T,c I J,b E I,i4,a G D,d3,c D T,c E B,a T F,a F M,a S I,a T Q,h7,a T T,y9,a S A,a L E,a K J,m6,b J O,a K O,c J B,b S S,b G K,c F R,c G E,b O F,b F R,b G M,a L J,b T M,b T O,c B D,a T L,a M T,h3,b K Q]),
  ([J7,G7,D3,A1,K4,Q7,D1],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a L M,g9,e9,h0,e3,n0,d3,c D T,g5,a T T,c E A,c J A,l4,a F S,b F M,a F T,c J D,b G L,b J I,c D K,b S S,o9,a Q Q,a M M,c0,b L B,b D I]), ([I6,G7,F2,D3,A1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,a L M,n4,a K I,b I O,b J E,b J I,g9,i7,e9,a K F,a R D,a R G,h0,e3,l1,a T E,a K G,n0,a R E,c F G,a F I,d3,q1,c I B,v1,a I O,b F M,o9,c J E,g5,h7,y9,a I M,b F I,m6,a E A,a M O,a Q Q,c D K,b D O,b J D,a Q J,c G G,b G D,o6,o8,a M D,b O M,c E S,a M A,a L R,b D G,c B F,b S A]),
  ([A9,B2,G3,B0,D3,E0,A1,F2],[a9,a2,a6,a5,a1,a3,a D J,a F L,t7,e9,i3,a R G,h0,a T E,b J A,i4,a F I,c I B,o6,b E F,b F O,b L Q,e8,a M R]), ([A3,L6,D3,A1,B0,E0,F2],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,b F I,n4,t7,g9,a K M,b A F,e9,i3,a R G,e3,l1,a J R,n0,c J G,i4,a F B,d3,q1,a J K,a R S,a D R,h7,a G G,a I L,a Q M,c B T,c G G,b G M,b J D,a D F,b S D,c D J,a Q Q,b T D,b R F,a F E,c I M,a F D,a M B]),
  ([O6,U2,A1,F8,G3,B0],[a0,a7,a9,a2,a6,b0,a8,a5,a1,a3,a I B,b J J,g9,e9,i3,h0,e3,l1,y9,a K T,i4,b J K,c F S,c G F,h7,b F R,b G M,b T M,b T O,a T L,a M T,h3,b K Q]), ([G7,D3,A1,F2],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,a L M,y8,n4,g9,e9,a K F,a R D,h0,i2,e3,b A F,n0,a R E,a F I,d3,v1,c J E,a S I,y9,c J I,m6,a L G,a L J,c A S,c B D,c J J,o9,c F J,c G D,a T T])
]
private def rsC1 : List (List Lit × List Cid) := [
  ([F0,F2,A1],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,a D L,t7,g9,i7,e9,i3,a S A,h0,e3,l1,a D M,a K T,i4,b D T,b F Q,b I L,b5,a F I,a G D,d3,a J Q,q1,a B E,a L L,b A E,b F T,h7,u1,a A R,b I K,a L T,b K B,b G B,a M D,b I Q,a M T,a T I,c B T,c G B,b R O]), ([A4,E1,G7,A1,X3],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,a L G,a L J,a L M,n4,t7,g9,i7,e9,i3,h0,e3,n0,b A I,b A T,i4,d3,v1,a S I,y9,m6,c B D,c J J,a E O,b S S,a L S,b F T,h2,c A B,a T O,a M T,b K Q,b L L,b S J,b M F,b D L]),
  ([F8,A7,G7,F6,E1,A3,G3],[a9,a2,b0,a5,a4,a1,a3,b F E,e9,i3,a R D,h0,e3,i4,b Q B,b S S,d3,a M T,b S O,h7,b L L,b D L,b M F]), ([P A E G,A9,A1,F2,U6],[a0,a7,a9,a2,b0,a5,a4,a1,a3,c J L,a G E,i7,e9,a R G,a S A,e3,l1,c J K,b L R,d3,a J Q,q1,h7,a J T,m3,c I I,a T I,b A I,c G B,b M G,b D L,b S Q,b R K,a B B,a A T,a B D,b O M,n2]),
  ([N B D G,P I R S,J3,V0,G3,E7,B4,A1],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a L Q,a L R,g9,e9,e3,b T A,b T D,n0,d3,b D R,v1,g5,y9,c A T,c E R]), ([R2,A9,F2,A1,B3],[a0,a7,a9,a2,b0,a5,a4,a1,a3,c J L,i7,e9,i3,a R G,a S A,h0,e3,l1,a T E,a L M,c J K,i4,a F I,d3,a J Q,q1,d4,c I E,h7,a J T,b S Q,a T S,m3,c I I,a T I,b A I,c G B,b R S,c J M,b G J,b E T,n9,a D K,a M K,a Q L,a Q Q,c G I,c G K,b R L,t8,c J R,b O M,b R J,n2,a M R,b K T]),
  ([B3,U6,A1,F2],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c J L,t7,a G E,i7,e9,i3,a S A,e3,l1,a L M,c J K,b I K,a F I,i4,d3,a J Q,q1,h7,a J T,m3,c I I,a T I,b A I,c G B,c B T,b R S,c J M,a F T,c J Q,c J S,b G J,b E T,a F S,a B I,b D L,n9,a M K,b M F,b M E,a B F,b T D,a M R]), ([A9,I4,F2,F6,G3,G2],[a9,a2,a6,b0,a5,a4,a1,a3,a D I,t7,a R B,e9,i3,a R G,e3,a E B,b J A,i4,d3,a Q Q,e8,h7,a M R,a O O,b L Q,b O M,b M G,n2,b D L,b K T,b S L]),
  ([A7,F2,A1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,a F Q,c J L,t7,g9,i7,e9,i3,a K F,a R G,a S A,e3,l1,a E O,c J K,n0,i4,a J D,d3,a J Q,q1,a L S,v1,b A L,h7,a J T,b F T,y9,m3,c I I,a K Q,a T I,b A I,c G B,c J M,c J O,a Q M,c J T,a E R,c K A,a R F,a Q J,c B T,c J B,a I S,b E M,c G G,b F D,b L S,b G M,c E I,a M R,b S B,b T D]), ([F2,A1],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,c J L,c K B,n4,t7,i7,e9,i3,a R G,a T A,e3,l1,a L M,a E Q,a F R,a I B,b J I,c F E,a J R,a K L,i4,d3,q1,a R B,c F I,c G F,b A F,c J D,a J K,a T G,h7,a J T,a G G,b E O,b G M,b J D,b J M,a D F,c D I,c D J,c J M,b S B,b S D,b T D,a Q Q,a L Q,a M R,b R F,b O Q,b K T,b M T]),
  ([B4,E7,G3,B2,E6],[a0,a7,a9,a2,a6,a5,a4,a1,a3,n4,c D F,c D G,g9,e9,i3,i2,e3,a R D,n0,i4,b S R,d3,l6,v1,a Q S,g5,y9,c D E,m6,t4,c F Q]), ([F3,M9,A1,B7,G3,M0],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,u5,a L O,n4,g9,e9,i3,i2,e3,f5,n0,a K T,i4,b T I,d3,v1,a O D,a T L,a S T,y9,b K R,m6,b S A,c B E]),
  ([B2,E1,G3,A1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,a L I,c K D,n4,t7,g9,a Q O,i7,e9,i3,a K F,a R G,e3,l1,a J J,a J R,n0,i4,a J D,d3,q1,a G I,a J K,v1,a L D,b A L,h7,a G G,a I G,y9,a L B,a G A,b F B,a T R,b J D,j1,c G E,c G G,c E K,c E L,n9,b F K,b F L,b E K,b G J,c A K,a D E,c K F,b R S,b R T,e8,a R D,a L Q,a M R,b R D,b O T,b L D,b M Q]), ([V2,B0,B4,E7,G3,F0],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b R G,n4,b R M,g9,e9,i3,i2,e3,n0,i4,b Q E,d3,v1,a Q S,g5,y9,c D E,m6,t4,c F Q]),
  ([R2,X3,A1,B7,G3,B4,E7],[a0,a7,a9,a2,a6,a5,a4,a1,a3,c K D,n4,g9,i7,e9,i3,i2,e3,l1,c D F,n0,i4,d3,q1,a R D,v1,a S T,b S Q,y9,c K I,m6,u5,a L O,c A E,z3,c B E,a T O,a O D,b S J,b K R]), ([E7,E0,G3,I3,A1,B7],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,a L F,n4,g9,i7,e9,i3,i2,e3,l1,b F F,b F G,b F I,a K T,i4,d3,q1,v1,a S T,h7,a J T,y9,c I I,m6,c K J,b D L,b M E,a M K,a M L,c D D,c D E,c E F,a T L,a O D,b F J,b L I])
]
private def rsC2 : List (List Lit × List Cid) := [
  ([E1,G3,A1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c K D,c K G,n4,t7,g9,i7,e9,i3,i2,e3,l1,b I E,a J J,b I F,n0,i4,a J O,d3,a J Q,q1,a F M,a F O,c D F,v1,a J M,a L D,a S I,h7,a J I,a F T,a I F,a I R,a O E,y9,a J S,a L B,a F S,b M D,m6,a S S,b G B,c B Q,u1,c K K,b E T,b G T,b S T,m9,c B L,a L G,a L J,c I D,a R O,a S Q,c A B,z3,c F O,c I G,z0,a G F,c G J,a S E]), ([N K R S,U7,A5,A9,B7,G3,Y8,N G K R],[a9,a6,a1,a R J,a S D,t7,b R J,c A B,b D K,a M M,b K E]),
  ([I0,A5,A1,G3],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,c K D,a G R,b G S,c K L,n4,t7,g9,e9,e3,l1,b I A,a R T,w3,c G A,n0,a K T,d3,a J Q,a O E,c F K,a S I,g5,h7,g8,l4,m6,a F K,a M S,a F J,g3,b F T,m9,z3,a S O,a E L,a M Q,a E K,a B G,a L R,c K M,b G Q,c I K,y1,b E B,b Q D,c B D,a L J]), ([A5,G3,A1],[a0,a7,b2,a5,a3,c K O,i3,i2,i4,a G K,a O D,a R O,z9,b S T,b F S]),
  ([J7,K3,A1,E7],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,g9,e9,i3,h0,i2,e3,l1,n0,i4,a G D,d3,a J Q,a Q S,a S T,h7,c D S,a D Q,a M L,a D O,a L O,b Q E,y1,b D J,b G Q,q7,a S K,a Q M,c E O]), ([K3,G3,A1],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,c K L,z2,n4,t7,g9,a G M,e9,i3,i2,e3,c K R,a J J,n0,a I R,i4,a G K,d3,c F J,a O D,a Q S,a S R,h7,a T T,z9,a K J,b F T,c K K,a E D,b S R,b G F,c E T,b O E,b G J,c K F]),
  ([G3,A1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c K L,z2,c K S,t7,g9,i7,e9,i3,a K F,e3,l1,a L F,a G R,c G A,n0,a J D,d3,q1,c F K,b A L,g5,h7,a J T,g8,l4,t4,b I T,c D E,b J G,c D Q,c E K,n9,a K R,b F K,b G J,a R J,f5,a D E,a E L,b R B,a E K,a L R]), ([P F G R,U1,F0,V2,P J L O,A3,D3,I8,B8,N J L R],[a7,a4,a3,c E Q,c E M,b F J,b D F,a Q Q,b K S,b R L]),
  ([B0,B8,F0,D3,V2,E2,N G K S,P J L O,A3,N J L R,I9,I4,Y5],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,b O O,t7,g9,e9,i3,a K F,i2,e3,b G G,n0,a K T,a J D,b E S,b Q E,b Q F,d3,v1,c K I,a M Q,a Q T,a S T,h7,a J E,b A E,c L A,b A K,a R A,c G R,c G M,c D L,b D F,a M E,b K S,c E D,b G I]), ([E7,A1],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,a L F,c K D,c K T,n4,g9,i7,e9,i2,e3,a I T,b A B,b A F,n0,b A I,b A J,d3,a T M,a J T,b G O,b J B,b J E,b J Q,v1,a S T,g5,h7,a R D,a J E,a L A,x1,b J S,c I I,b A K,b J R,c G R,a J F,y6,t4,c L B,u5,a L O,b S R,x9,b F I,b G A,c D O,a B O,a Q D]),
  ([A1],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,c K D,c K T,c L D,n4,g9,e9,i2,e3,a I T,b A F,n0,d3,a T M,b G O,b I O,v1,a S I,g5,b I B,b Q D,b S T,a J E,b A G,a L J,b A K,m6,c G R,c F Q,c B A,a M S,b G A,b K O]), ([F3,E2,D1,D3,E9,B7,I9],[a7,a9,a2,a5,a4,a1,a3,h5,a O L,a O R,a R M,e9,i3,a K F,e3,a E J,a J D,d3,b5,a R Q,h7,a S A,b O J,b B R,c A O,c B J,c G M,a R R]),
  ([N G K L,B3,D1,I9],[a0,a7,a9,a2,a8,a4,a1,a3,h5,b A A,b A B,b A F,i7,c I A,a J T,b E Q,b I O,b J Q,b A I,h7,b I S,c I I,c L F,b B M,b M A,c F G,a R D]), ([B0,F8,G3,I0,B3],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,h5,a B S,g9,e9,a K F,h0,e3,l1,b B M,b B O,b B Q,a K T,d3,a J Q,w3,c G A,h2,c A B,h7,a T L,a S D,b E R,c I K,a B J,c G L,b M A,a R E]),
  ([K9,G3,V2,U7,N K R S,D5,M8,I0],[a4,a R T,c G A,b K G,a S D,a M F,b R K]), ([I9,A4,D1],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,h5,a F K,a M S,a O R,n4,a R L,t7,g9,i7,e9,i3,a K F,h0,e3,l1,a F J,a J J,a G L,n0,i4,a J D,d3,q1,a O J,a I E,a I J,v1,a R O,b A L,h7,a J T,b S S,y9,c L G,c L I,a O L,b I J,z3,b E A,b I S,c B G,c B I,u1,a K R,b B S,b B T,b E D,b R A,b R R,a M G,w7,b M K,b M L,b Q A,c B T,a Q B])
]
private def rsC3 : List (List Lit × List Cid) := [
  ([U5,N B D O,Q7,E1,W1,A7],[a9,a2,a6,a8,a5,a1,a3,t7,g9,i3,h0,o1,a K T,i4,a M T,a Q B,b M B,b Q A,a T L,b M K,b R Q,b L E]), ([J6,G3,Q7,E1,D1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,h5,n4,t7,i7,e9,i3,a Q G,e3,l1,a J J,c A K,c A L,i4,d3,q1,h7,b I R,u1,b I I,b I M,a T R,b D A,b E D,n9,c G G,c G E,a B Q,c L L,a O F,c B T,a F T,b M L,b R O,a F S,a M D,b M J,b Q S,b Q T,a Q F,a M J,b I A,b L O]),
  ([A9,I2,G3,A5,B7,X1,N D E J,E1],[a9,a2,b0,a5,a4,a1,a3,h5,l8,b D M,b G T,c A M,e9,a I Q,i3,a Q G,e3,l1,a T E,i4,b L G,d3,c F T,c I E,a M J,h7,a T S,n6,b Q Q,c I I,a B T,c G K,b D A,c B M]), ([I2,U6,G3,A5,B7,A4,E1,F2,Y6],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c A B,a D D,a Q A,n4,g9,e9,i3,a Q G,e3,l1,a O J,a Q D,a J J,n0,i4,d3,c A D,v1,a T Q,g5,h7,c L O,y9,c E A,a D B,a O S,a O T,a B M,c F R,c G F,n6,y2,b E O,a M J,c D B,b L G,a O K,b O A]),
  ([D2,Y4,G3,B7,E0,A4,D5],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,h5,a E S,t7,i7,a I J,e9,i3,a Q G,e3,l1,a I I,i4,d3,q1,b G E,h7,c G G,c D B,b E O,a O K,a E G,b O A,a E F,b M S,b Q K,n6,a Q D,a M J,b T Q,b L G]), ([U6,G3,E1,A5,B7,A4,F2,Y6],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,h5,c A B,c L Q,n4,g9,i7,e9,i3,a S A,e3,l1,a T E,a B L,a O J,n0,i4,b5,d3,q1,a B K,v1,a O O,g5,h7,a J T,y9,c E A,m6,c E G,c L R,e8,c B T,b B M,n2,b G D,b R O,a O M,a B D,c I E,c I I,a B A,b D A,a M J,a T S,b D L,b Q J,c G K,c B O,b S K,c D R]),
  ([G3,A4,D1],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,h5,a O F,c L K,n4,g9,e9,i3,a K F,a R G,h0,e3,l1,a J J,n0,i4,a J D,a F B,d3,a J Q,v1,a G T,a L D,g5,h7,y9,a G Q,a L B,l4,m6,a T R,c F Q,z5,a F F,m9,b T T,a S A,c L S,b5,a O I,a Q B,b O I,q3,b B M,b S S,a I A,b E L,c G E,b J L,l2,b E O,a S D,a O O,b M S,c B K]), ([A4,D1],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,a O F,c L K,c L T,g9,i7,e9,h0,e3,b A B,b A F,n0,b A I,d3,a J T,b J I,v1,g5,h7,a J E,l4,b J M,c I I,b A K,b G T,c G R,c D A,y6,a Q D,c E E,b I L,a O J,c I S,b S S]),
  ([N G K L,D1],[a0,a7,a9,a2,a8,a4,a1,a3,h5,l3,a R I,b A A,b A B,b A F,i7,c I A,a J T,b E Q,b A I,h7,b L T,b J G,b J M,c I I,a Q Q,c D A,b B E,z7,t4]), ([G2,I2,D1,B5,E9],[a7,a5,a3,h5,c M B,a E M,i3,a R G,e8,a R D,i4,a O O,u6,b O M,b E G]),
  ([B5,Q7,E1,D1],[a0,a7,a9,a2,b0,a5,a4,a1,a3,h5,a I D,a I K,l3,c M B,i7,e9,i3,a Q G,h0,e3,l1,a A S,z5,i4,b B F,d3,q1,a F F,a Q M,h7,b D E,c B T,a D A,a F T,n2,a F S,a G B,c M D,y4,b B J,a F A,b B M,a E T,a B R,a O O,b T D,n9,b E K,c8,g7,b Q L,n6,a Q F,a M J,b T K,b L K]), ([D2,G3,A3],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,h5,t7,i7,e9,i3,a R G,e3,l1,b E M,i4,a F B,d3,q1,m1,l2,h7,c G G,a O O,b J D,b T D,c D J]),
  ([D1],[a0,a7,a9,a2,a6,a5,a4,a1,a3,h5,l3,c M B,n4,g9,e9,i3,h0,e3,t5,n0,i4,b B F,d3,v1,a Q M,g5,y9,c B T,m6,b B E,t4,l4,c F Q,t6]), ([E1,A3,G3],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,h5,c M G,t5,n4,t7,g9,i7,e9,i3,a K F,a Q G,a R G,h0,i2,e3,l1,b B D,a I K,n0,a K T,i4,a J D,a F B,a F I,d3,q1,a Q K,v1,b A L,g5,h7,a F T,y9,a F S,a G B,m6,y4,b B J,j1,b T L,b E J,c E L,n9,b K K,b B K,b E K,a O O,c A K,e8,a F A,g7,a E T,c8,q9,b Q M,n6,a Q E,a T L,a M J,f5,b L K,a M Q,c A J,c F Q]),
  ([E3,B7,G3,P D G K,I9,B3],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,h5,a E E,c A I,t7,i7,e9,i3,i2,e3,l1,b E J,i4,d3,q1,w8,h7,a J T,n9,a O L,b J G,b E K,f5,a K S,a Q E,a K R,q9,a S K,c8,c B K]), ([B4,A3,G3],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,h5,c M G,g9,e9,i3,a K F,h0,i2,e3,l1,b B D,c D E,a K T,i4,a F I,b B F,c D D,d3,a J Q,j1,a Q M,a T L,h7,y4,b B I,c D M,c E O,a S K,b E R,c I K,a B J,y3,b L T,a Q R])
]
private def rsC4 : List (List Lit × List Cid) := [
  ([A3,G3],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,h5,c M I,c M K,t7,g9,i7,e9,i3,a R G,e3,l1,a R B,b E J,n0,i4,a F B,d3,q1,b K K,g5,n9,a O O,l4,b B L,c M J,c A K]), ([E3,G3],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,h5,c M G,c M L,n4,t7,g9,i7,e9,i3,a Q G,a R G,h0,e3,l1,b E J,b I F,c D Q,n0,a K T,i4,a F B,a G D,d3,q1,a O K,v1,b K K,a F G,g5,h7,n9,y9,a O O,b J A,b E K,b I I,b J F,e8,a E I,c A K,b Q G,b Q I,c M J,a T L,a M J,l4,c F Q,g7,c A J,b L K]),
  ([B7,N G J L,A4,R5],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,h5,c M G,n4,c A I,g9,a T M,e9,a K F,i2,e3,n0,a T J,a G K,b O G,q9,b S T,d3,v1,a J T,b O B,c A D,a O G,a S T,h7,y9,a O B,a Q D,c D S,m6,a E G,c E F,a E F,b M I,b B R,b D L,c I I,b S M,a T O]), ([M5,P J L R,N B D R,P A F G,I2],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a M E,n4,g9,e9,i2,e3,n0,b L A,d3,v1,b S F,a S T,y9,c E F,m6]),
  ([G3],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,h5,c M G,c M L,c M M,t7,i7,e9,i3,a K F,h0,i2,e3,l1,c D E,c D G,i4,a G D,a G K,c D D,d3,q1,a O D,a Q E,a T K,h7,a J T,b O R,f0,b B Q,b E A,b I S,u1,c B S,b O D,a K S,a T O,b E D,b D B,a K R,c M Q,a S K,b K I,b M J,a Q B,c E O]), ([A4],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,c M G,j0,g9,i7,e9,i2,e3,a T E,b A B,b A D,b A F,n0,b A I,d3,c I B,a J T,a K A,b I O,b J E,a S T,h7,a K B,b S T,a O K,b I S,b J G,c I I,a O G,b I G,c D S,a G J,a E G,b D Q,a E F,c I Q]),
  ([],[a0,a7,b2,a9,a2,a8,a5,a4,a1,a3,h5,c M G,j0,c M S,i7,e9,h0,i2,e3,a R I,b A B,b A F,b A I,a F I,a G D,d3,a J T,b E Q,b J E,b J B,a F G,h7,b L T,a R D,b J G,c I I,a Q Q,b M A,z7,c D O,a O L,y4,b S R])
]

private def rupStepsC : StepTree := .node (.node (.leaf rsC0) (.leaf rsC1)) (.node (.leaf rsC2) (.node (.leaf rsC3) (.leaf rsC4)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_C : checkProof initClausesC origSpecsC rupStepsC = true := rfl

private def initClausesD : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [P Q R S], [P M O Q], [X9,E7], [X9], [P L O R], [P G J K], [P I O R], [N I L M], [E8]]

private def spD0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2T A B D E, .m3F A B D E, .m3T A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F,
  .m1F A B D G, .m1T A B D G, .m2F A B D I, .m2T A B D I, .m3F A B D I, .m3T A B D I, .m1F A B E F, .m1T A B E F,
  .m2F A B E F, .m1F A B E G, .m1T A B E G, .m3T A B E G, .m3F A B E I, .m1T A B F G, .m3T A B F G, .m1F A B F I,
  .m3F A B L O, .m1F A D E F, .m3T A D E F, .m2T A D E G, .m1F A D E I, .m2F A D E I, .m3F A D E I, .m3F A D E K
]
private def spD1 : List (OrigSpec) := [
  .m3F A D E M, .m3F A D E O, .m3T A D F G, .m1F A D F I, .m3F A D F I, .m1F A D F J, .m3F A D F O, .m3F A D G I,
  .m3F A D G L, .m3T A D I J, .m1F A D I O, .m3F A D I O, .m3F A D K O, .m3F A D L O, .m3F A D M O, .m2T A E F G,
  .m3T A E F G, .m3F A E F I, .m2F A E I O, .m3F A E I O, .m3F A E L O, .m3T A F I L, .m3F A F L O, .m3T A G I J,
  .m3F A G I O, .m3T A G J Q, .m1F B D E F, .m1T B D E F, .m2F B D E F, .m2T B D E F, .m3F B D E F, .m3T B D E F
]
private def spD2 : List (OrigSpec) := [
  .m1T B D E G, .m2F B D E G, .m2T B D E G, .m3F B D E G, .m3T B D E G, .m1F B D E I, .m1T B D E I, .m2F B D E I,
  .m3F B D E I, .m3T B D E I, .m3F B D E L, .m3F B D E O, .m1F B D F G, .m1T B D F G, .m2T B D F G, .m3T B D F G,
  .m1F B D F I, .m1T B D F I, .m3F B D F I, .m3T B D F I, .m1F B D F J, .m1T B D F J, .m2F B D F J, .m3F B D F J,
  .m3T B D F J, .m3F B D F L, .m1F B D G I, .m2F B D G I, .m3F B D G I, .m3F B D G L, .m1T B D I J, .m3T B D I J
]
private def spD3 : List (OrigSpec) := [
  .m2T B D I L, .m3T B D I L, .m3F B D I O, .m1F B D J L, .m1F B D L O, .m3F B D L O, .m2T B E F G, .m3F B E F G,
  .m3T B E F G, .m1F B E F I, .m3F B E F I, .m3T B E F I, .m1F B E F J, .m1T B E F J, .m2F B E F J, .m3F B E F J,
  .m1F B E F L, .m1T B E F L, .m3F B E F L, .m3F B E G K, .m1F B E G L, .m3F B E G L, .m1T B E I J, .m3T B E I J,
  .m1T B E I L, .m1F B E I O, .m2F B E I O, .m3F B E I O, .m1F B E J L, .m3F B E J L, .m3F B F G K, .m2F B F G Q
]
private def spD4 : List (OrigSpec) := [
  .m3F B F G Q, .m3T B F I J, .m1F B F I L, .m1F B F I O, .m2F B F I O, .m3F B F I O, .m1F B F J L, .m2F B F J L,
  .m3F B F J L, .m3F B F L O, .m1F B G J L, .m3T B G J Q, .m1F B G K L, .m3T B G L Q, .m3F B I J L, .m3F B I L M,
  .m2F B I L O, .m3F B O Q R, .m1F D E F G, .m2F D E F G, .m2T D E F G, .m3F D E F G, .m3T D E F G, .m1F D E F I,
  .m1T D E F I, .m2F D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2F D E F J, .m2T D E F J
]
private def spD5 : List (OrigSpec) := [
  .m3F D E F J, .m3T D E F J, .m1F D E F K, .m2T D E F K, .m1F D E F L, .m1T D E F L, .m3F D E F L, .m2F D E F M,
  .m3F D E F O, .m1F D E G I, .m2F D E G I, .m3F D E G I, .m1F D E G J, .m2T D E G J, .m2T D E G K, .m3T D E G K,
  .m1F D E G L, .m3F D E G L, .m3F D E G M, .m2T D E G Q, .m1T D E I J, .m1T D E I K, .m2T D E I K, .m1T D E I L,
  .m2F D E I L, .m2T D E I L, .m3T D E I L, .m1F D E I M, .m2F D E I M, .m3T D E I M, .m1F D E I O, .m2F D E I O
]
private def spD6 : List (OrigSpec) := [
  .m3F D E I O, .m2T D E J K, .m1F D E J L, .m2F D E J L, .m3F D E J L, .m3F D E J M, .m1F D E J O, .m1F D E K L,
  .m1F D E K O, .m1F D E L M, .m1F D E L O, .m3F D E L O, .m1F D F G I, .m1T D F G I, .m2F D F G I, .m3F D F G I,
  .m2F D F G J, .m3F D F G J, .m3T D F G J, .m2T D F G K, .m3F D F G K, .m3T D F G K, .m2T D F G Q, .m3T D F G Q,
  .m1T D F I J, .m2T D F I J, .m3T D F I J, .m1T D F I L, .m2F D F I L, .m2T D F I L, .m3F D F I L, .m3T D F I L
]
private def spD7 : List (OrigSpec) := [
  .m1F D F I M, .m2F D F I M, .m3F D F I M, .m1F D F I O, .m2F D F I O, .m3F D F I O, .m3T D F I O, .m1T D F I Q,
  .m1T D F J K, .m2T D F J K, .m3T D F J K, .m1F D F J L, .m2F D F J L, .m3F D F J L, .m2T D F J Q, .m1F D F K L,
  .m2F D F K L, .m3F D F K L, .m2F D F L M, .m3F D F L M, .m1F D F L O, .m3F D F L O, .m1T D G I L, .m2F D G I L,
  .m2T D G I L, .m3F D G I L, .m1T D G I O, .m2T D G J K, .m3T D G J K, .m1F D G J L, .m3F D G J L, .m1F D G K L
]
private def spD8 : List (OrigSpec) := [
  .m3F D G K L, .m3F D I J K, .m1F D I J L, .m3F D I K L, .m2F D I K O, .m2F D I L M, .m3F D I L M, .m2F D I L O,
  .m3T D I L O, .m2T D I O Q, .m2F D J K L, .m3T D J L Q, .m3T D K L M, .m3T D K L Q, .m2T D L O R, .m3T D L O R,
  .m3F D O Q R, .m2F D O R S, .m3F D O R S, .m1F E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I, .m1F E F G J,
  .m1T E F G J, .m2F E F G J, .m3F E F G J, .m1F E F G K, .m2T E F G K, .m3T E F G K, .m3T E F G L, .m3F E F G O
]
private def spD9 : List (OrigSpec) := [
  .m2F E F G Q, .m2T E F G Q, .m3F E F G Q, .m3T E F G Q, .m1T E F I J, .m3T E F I J, .m3T E F I K, .m1T E F I L,
  .m2F E F I L, .m2T E F I L, .m3F E F I L, .m3T E F I L, .m1F E F I O, .m1T E F I O, .m2F E F I O, .m2T E F I O,
  .m3F E F I O, .m2T E F I Q, .m2T E F J K, .m3T E F J K, .m1F E F J L, .m2F E F J L, .m2T E F J L, .m3F E F J L,
  .m2T E F J Q, .m3T E F J Q, .m1F E F K L, .m3F E F K L, .m2F E F L M, .m3F E F L M, .m2F E F L O, .m1T E G I J
]
private def spD10 : List (OrigSpec) := [
  .m2T E G I J, .m3T E G I J, .m3T E G I K, .m1F E G I L, .m1T E G I L, .m2T E G I L, .m1F E G I Q, .m2T E G J K,
  .m3T E G J K, .m1F E G J L, .m2T E G J L, .m3T E G J Q, .m1F E G K L, .m1T E G K Q, .m2T E G L M, .m3T E G L Q,
  .m2F E I J K, .m3F E I J K, .m2F E I J L, .m1F E I K L, .m3F E I K L, .m1F E I L M, .m2F E I L M, .m3F E I L M,
  .m2F E I L O, .m1T E I L Q, .m3T E I L Q, .m2F E I M O, .m3F E I M O, .m2F E I O T, .m3F E I O T, .m2F E J K L
]
private def spD11 : List (OrigSpec) := [
  .m2T E J K Q, .m2T E J L M, .m3T E J L M, .m3T E J L Q, .m3T E K L Q, .m3T E K M Q, .m2F E L M O, .m3F E O Q R,
  .m1T F G I J, .m2T F G I J, .m3T F G I J, .m2T F G I K, .m3T F G I K, .m1T F G I L, .m1F F G I O, .m1F F G I Q,
  .m2T F G I Q, .m1F F G I T, .m1F F G J K, .m2T F G J K, .m3T F G J K, .m1F F G J L, .m2T F G J L, .m2F F G J M,
  .m3F F G J M, .m1F F G J Q, .m3T F G J Q, .m1F F G K L, .m1F F G K Q, .m3F F G K Q, .m3T F G K Q, .m2F F G L M
]
private def spD12 : List (OrigSpec) := [
  .m1F F G L O, .m3T F G L Q, .m1F F G M Q, .m1T F G O Q, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m1F F I J L,
  .m2F F I J L, .m3F F I J L, .m1T F I J M, .m1T F I J Q, .m2F F I J Q, .m2T F I J Q, .m1F F I L M, .m1T F I L M,
  .m2F F I L M, .m3F F I L M, .m1T F I L O, .m2F F I L O, .m3F F I L O, .m3T F I L O, .m1T F I L Q, .m3F F I L Q,
  .m3T F I L Q, .m3F F I L T, .m2F F I M O, .m3F F I M O, .m2T F I O Q, .m3T F I O Q, .m2T F I O R, .m2F F I O T
]
private def spD13 : List (OrigSpec) := [
  .m3F F I O T, .m1T F J K L, .m2F F J K L, .m3F F J K L, .m2T F J K Q, .m3F F J K Q, .m3T F J K Q, .m2F F J K R,
  .m1F F J L M, .m2F F J L M, .m3F F J L M, .m2F F J L O, .m2T F J L Q, .m3F F J L Q, .m3T F J L Q, .m1F F J Q R,
  .m3T F K L M, .m3T F K L Q, .m3F F L M O, .m3F F M Q R, .m3F F O Q R, .m1T G I J K, .m1F G I L M, .m1T G I L M,
  .m2F G I L M, .m3F G I L M, .m1T G I L Q, .m2F G I O T, .m3F G I O T, .m1T G J K Q, .m2T G J K Q, .m3T G J K Q
]
private def spD14 : List (OrigSpec) := [
  .m2T G J K R, .m3T G J K R, .m1T G J L M, .m2T G J L M, .m3T G J L M, .m1T G J L Q, .m2T G J L Q, .m3T G J L Q,
  .m1F G J L R, .m3F G J L R, .m2F G J M O, .m2T G J M Q, .m2T G K L M, .m3T G K L M, .m2T G K L Q, .m3T G K L Q,
  .m2T G K M Q, .m3F G K Q R, .m3T G K Q R, .m2F G L M O, .m3T G L M Q, .m2F G L Q R, .m3F G L Q R, .m3F G O Q R,
  .m3F I J K L, .m3F I J K M, .m1F I J K Q, .m3F I J K Q, .m1F I J K R, .m3F I J K R, .m2T I J L M, .m1F I J L Q
]
private def spD15 : List (OrigSpec) := [
  .m1F I J L R, .m2F I J M Q, .m1F I J Q R, .m2T I K L M, .m1F I K L O, .m1F I K L R, .m2T I K L R, .m2F I L M O,
  .m3F I L M O, .m1F I L M Q, .m3F I L M Q, .m1F I L M R, .m3F I L M R, .m1T I L O R, .m2F I L O T, .m3F I L O T,
  .m1F I L Q R, .m3F I L Q R, .m2T I M O T, .m3T I M O T, .m1F I M Q R, .m3F I M Q R, .m3T I M R T, .m1F I O Q R,
  .m3F I O Q R, .m2F J K L O, .m3F J K L O, .m1F J K L Q, .m1F J K M Q, .m3F J K M Q, .m2F J L M O, .m3F J L M O
]
private def spD16 : List (OrigSpec) := [
  .m2T J L M Q, .m3F J L M R, .m2T J L O R, .m1T J L O S, .m3F J L Q R, .m2T J L R S, .m3T J L R S, .m1F J M Q R,
  .m2T J M R S, .m3T J M R S, .m2T J Q R S, .m3T J Q R S, .m1T K L M O, .m1T K L M Q, .m2T K L O R, .m1F K L Q R,
  .m2T K L R S, .m1F K M Q R, .m2T K M Q R, .m3F K M Q R, .m2T K M R S, .m3T K M R S, .m2T K Q R S, .m3T K Q R S,
  .m2F L M O T, .m3F L M O T, .m3F L M Q R, .m3F L O Q R, .m2T L Q R S, .m3T L Q R S, .m2F L R S T, .m1T M O Q T
]
private def spD17 : List (OrigSpec) := [
  .m2T M O S T, .m2T M Q R S, .m3T M Q R S, .m2F O R S T, .m3F O R S T, .m2F Q R S T, .k5 A B D E F, .k5 A B D E G,
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K,
  .k5 A B D F L, .k5 A B D F Q, .k5 A B D G J, .k5 A B D G K, .k5 A B D G Q, .k5 A B D I J, .k5 A B D I L, .k5 A B D J K,
  .k5 A B D J Q, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E F K, .k5 A B E G K, .k5 A B E G Q, .k5 A B E I J
]
private def spD18 : List (OrigSpec) := [
  .k5 A B E I L, .k5 A B E J K, .k5 A B E J Q, .k5 A B F G K, .k5 A B F G Q, .k5 A B F I J, .k5 A B F J K, .k5 A B F J Q,
  .k5 A B F L Q, .k5 A B G J K, .k5 A B G K Q, .k5 A B G L Q, .k5 A B I O R, .k5 A D E F G, .k5 A D E F J, .k5 A D E F K,
  .k5 A D E G J, .k5 A D E G K, .k5 A D E G Q, .k5 A D E I J, .k5 A D E I L, .k5 A D E J K, .k5 A D E K Q, .k5 A D F G K,
  .k5 A D F G Q, .k5 A D F I J, .k5 A D F I L, .k5 A D F I Q, .k5 A D F J K, .k5 A D F J Q, .k5 A D F K Q, .k5 A D F L Q
]
private def spD19 : List (OrigSpec) := [
  .k5 A D G J K, .k5 A D G K Q, .k5 A D I J Q, .k5 A D I L Q, .k5 A D I O R, .k5 A D J K Q, .k5 A D J L M, .k5 A E F G K,
  .k5 A E F G Q, .k5 A E F I J, .k5 A E F I L, .k5 A E F J K, .k5 A E F J Q, .k5 A E F K Q, .k5 A E G J K, .k5 A E G K Q,
  .k5 A E I L Q, .k5 A E I O R, .k5 A E J K Q, .k5 A F G J K, .k5 A F G K Q, .k5 A F I J Q, .k5 A F I J R, .k5 A F I L Q,
  .k5 A F I O R, .k5 A F J K Q, .k5 A F K Q R, .k5 A F L M Q, .k5 A G J K Q, .k5 A G J R S, .k5 A G Q R S, .k5 B D E F G
]
private def spD20 : List (OrigSpec) := [
  .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F Q, .k5 B D E G J, .k5 B D E G K,
  .k5 B D E G L, .k5 B D E G Q, .k5 B D E I J, .k5 B D E I L, .k5 B D E I O, .k5 B D E I Q, .k5 B D E J K, .k5 B D E J Q,
  .k5 B D E K L, .k5 B D F G K, .k5 B D F G Q, .k5 B D F I J, .k5 B D F I K, .k5 B D F I L, .k5 B D F I M, .k5 B D F J K,
  .k5 B D F J Q, .k5 B D F K Q, .k5 B D F L Q, .k5 B D F O Q, .k5 B D F O R, .k5 B D G I J, .k5 B D G J K, .k5 B D G K Q
]
private def spD21 : List (OrigSpec) := [
  .k5 B D I J L, .k5 B D I J Q, .k5 B D I L O, .k5 B D I L Q, .k5 B D I L R, .k5 B D I M Q, .k5 B D I M R, .k5 B D I O Q,
  .k5 B D I O R, .k5 B D J K Q, .k5 B D J K R, .k5 B D J K S, .k5 B D J L M, .k5 B D J L Q, .k5 B D J O R, .k5 B D L M Q,
  .k5 B D L O R, .k5 B E F G K, .k5 B E F G Q, .k5 B E F I J, .k5 B E F J K, .k5 B E F J Q, .k5 B E F K Q, .k5 B E F L Q,
  .k5 B E F O R, .k5 B E G I J, .k5 B E G J K, .k5 B E G K Q, .k5 B E G L Q, .k5 B E I L Q, .k5 B E I O R, .k5 B E J K Q
]
private def spD22 : List (OrigSpec) := [
  .k5 B E J L M, .k5 B E J L Q, .k5 B E J M Q, .k5 B E L M Q, .k5 B F G J K, .k5 B F G K Q, .k5 B F G L Q, .k5 B F I L Q,
  .k5 B F I O R, .k5 B F J K Q, .k5 B F J L Q, .k5 B F J R S, .k5 B F K Q R, .k5 B F K R S, .k5 B F L M Q, .k5 B G I L Q,
  .k5 B G J K Q, .k5 B G J K R, .k5 B G J L Q, .k5 B G J M Q, .k5 B G J R S, .k5 B G K Q R, .k5 B G K R S, .k5 B G L M Q,
  .k5 B G L M R, .k5 B G Q R S, .k5 B J L M Q, .k5 B J L M R, .k5 B K L M Q, .k5 B K L M R, .k5 D E F G K, .k5 D E F G Q
]
private def spD23 : List (OrigSpec) := [
  .k5 D E F I J, .k5 D E F I L, .k5 D E F J K, .k5 D E F J L, .k5 D E F J Q, .k5 D E F K Q, .k5 D E F L Q, .k5 D E F O Q,
  .k5 D E F O R, .k5 D E G I J, .k5 D E G J K, .k5 D E G K Q, .k5 D E G L Q, .k5 D E I K R, .k5 D E I L O, .k5 D E I L Q,
  .k5 D E I L R, .k5 D E I M Q, .k5 D E I M R, .k5 D E I O Q, .k5 D E I O R, .k5 D E J K Q, .k5 D E J K R, .k5 D E J L M,
  .k5 D E J L Q, .k5 D E K L M, .k5 D E L M Q, .k5 D F G I J, .k5 D F G I L, .k5 D F G J K, .k5 D F G K Q, .k5 D F G L Q
]
private def spD24 : List (OrigSpec) := [
  .k5 D F G M Q, .k5 D F G R S, .k5 D F I J R, .k5 D F I L Q, .k5 D F I L R, .k5 D F I M R, .k5 D F I O Q, .k5 D F I O R,
  .k5 D F J K Q, .k5 D F J K R, .k5 D F J K S, .k5 D F J L Q, .k5 D F J M Q, .k5 D F J O R, .k5 D F J R S, .k5 D F K L M,
  .k5 D F K M Q, .k5 D F K Q R, .k5 D F K R S, .k5 D F L M Q, .k5 D F L O R, .k5 D F Q R S, .k5 D G I L Q, .k5 D G I M R,
  .k5 D G I O Q, .k5 D G J K Q, .k5 D G J L Q, .k5 D G J M Q, .k5 D G J M R, .k5 D G J R S, .k5 D G K Q R, .k5 D G K R S
]
private def spD25 : List (OrigSpec) := [
  .k5 D G L M Q, .k5 D I K Q R, .k5 D I K R S, .k5 D I L O R, .k5 D J K R S, .k5 D J L M Q, .k5 D J L M R, .k5 D J Q R S,
  .k5 D K L M R, .k5 D K M R S, .k5 D K Q R S, .k5 D O Q R S, .k5 E F G I J, .k5 E F G J K, .k5 E F G K Q, .k5 E F G L Q,
  .k5 E F G M Q, .k5 E F G R S, .k5 E F I J L, .k5 E F I J Q, .k5 E F I L Q, .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q,
  .k5 E F I O R, .k5 E F J K Q, .k5 E F J K R, .k5 E F J L Q, .k5 E F J M Q, .k5 E F J M R, .k5 E F J Q R, .k5 E F J R S
]
private def spD26 : List (OrigSpec) := [
  .k5 E F K M Q, .k5 E F K Q R, .k5 E F K R S, .k5 E F L M Q, .k5 E F L M R, .k5 E F Q R S, .k5 E G I L Q, .k5 E G I L R,
  .k5 E G I M R, .k5 E G I O Q, .k5 E G I O R, .k5 E G J K Q, .k5 E G J K R, .k5 E G J K S, .k5 E G J L M, .k5 E G J L Q,
  .k5 E G J M Q, .k5 E G J M R, .k5 E G J Q R, .k5 E G J R S, .k5 E G K M Q, .k5 E G K Q R, .k5 E G K R S, .k5 E G L M Q,
  .k5 E G L O Q, .k5 E G L O R, .k5 E G Q R S, .k5 E I K R S, .k5 E I M O Q, .k5 E I M R S, .k5 E I Q R S, .k5 E J K R S
]
private def spD27 : List (OrigSpec) := [
  .k5 E J L M Q, .k5 E J L M R, .k5 E J L R S, .k5 E J Q R S, .k5 E K L M Q, .k5 E K L O Q, .k5 E K L R S, .k5 E K M R S,
  .k5 E K Q R S, .k5 E L M R S, .k5 E Q R S T, .k5 F G I L O, .k5 F G I L Q, .k5 F G I M Q, .k5 F G I M R, .k5 F G I O Q,
  .k5 F G I O R, .k5 F G J K Q, .k5 F G J K R, .k5 F G J K S, .k5 F G J L M, .k5 F G J L Q, .k5 F G J M Q, .k5 F G J M R,
  .k5 F G J R S, .k5 F G K M Q, .k5 F G K M R, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M Q, .k5 F G L O Q, .k5 F G Q R S
]
private def spD28 : List (OrigSpec) := [
  .k5 F I K Q R, .k5 F I L O R, .k5 F I L R S, .k5 F I Q R S, .k5 F J K O R, .k5 F J K Q R, .k5 F J K R S, .k5 F J L M Q,
  .k5 F J L O R, .k5 F J Q R S, .k5 F K L M Q, .k5 F K L M R, .k5 F K Q R S, .k5 F L M O Q, .k5 F L M R S, .k5 F M Q R S,
  .k5 F Q R S T, .k5 G I K Q R, .k5 G I L O R, .k5 G I L R S, .k5 G I Q R S, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S,
  .k5 G J L M Q, .k5 G J L M R, .k5 G J L O Q, .k5 G J L O R, .k5 G J L R S, .k5 G J Q R S, .k5 G J Q S T, .k5 G K L M Q
]
private def spD29 : List (OrigSpec) := [
  .k5 G K L M R, .k5 G K L R S, .k5 G K M O Q, .k5 G K M R S, .k5 G K Q R S, .k5 G L M O Q, .k5 G L M R S, .k5 G L Q R S,
  .k5 G Q R S T, .k5 I M Q R S, .k5 I Q R S T, .k5 J K Q R S, .k5 J L M O T, .k5 J L M Q R, .k5 J L M R S, .k5 J L M R T,
  .k5 J L Q R S, .k5 J M Q R S, .k5 J Q R S T, .k5 K L M O Q, .k5 K L M O T, .k5 K L M R S, .k5 K L M R T, .k5 K L M S T,
  .k5 K L Q R S, .k5 K L R S T, .k5 K M O S T, .k5 K M Q R S, .k5 K M R S T, .k5 K Q R S T, .k5 L Q R S T, .k5 M O Q R S
]
private def spD30 : List (OrigSpec) := [
  .k5 M Q R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F O, .k6 A B D E G I, .k6 A B D E G L, .k6 A B D E G O, .k6 A B D E I O,
  .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E L O, .k6 A B D E M O, .k6 A B D E O R, .k6 A B D E O S, .k6 A B D E O T, .k6 A B D E Q R,
  .k6 A B D F G I, .k6 A B D F G L, .k6 A B D F G O, .k6 A B D F G Q, .k6 A B D F I O, .k6 A B D F I T, .k6 A B D F J L, .k6 A B D F L O,
  .k6 A B D F M O, .k6 A B D F O Q, .k6 A B D F O R, .k6 A B D F O S, .k6 A B D F O T, .k6 A B D G I O, .k6 A B D G I T, .k6 A B D G J L
]
private def spD31 : List (OrigSpec) := [
  .k6 A B D G L O, .k6 A B D G M O, .k6 A B D G O R, .k6 A B D G O T, .k6 A B D I L M, .k6 A B D I M O, .k6 A B D I O Q, .k6 A B D I O S,
  .k6 A B D I O T, .k6 A B D I Q R, .k6 A B D J K L, .k6 A B D L M O, .k6 A B D O Q R, .k6 A B D O R S, .k6 A B D O S T, .k6 A B D R S T,
  .k6 A B E F G I, .k6 A B E F G L, .k6 A B E F G O, .k6 A B E F I O, .k6 A B E F J L, .k6 A B E G I O, .k6 A B E G I T, .k6 A B E I M O,
  .k6 A B E I O T, .k6 A B E L M O, .k6 A B E O Q R, .k6 A B E O R S, .k6 A B E O S T, .k6 A B F G O T, .k6 A B F I M O, .k6 A B F I O S
]
private def spD32 : List (OrigSpec) := [
  .k6 A B F I O T, .k6 A B F L M O, .k6 A B F O R S, .k6 A B F O S T, .k6 A B G I M O, .k6 A B G I O T, .k6 A B G I Q R, .k6 A B G L M O,
  .k6 A B I L M O, .k6 A B O R S T, .k6 A D E F G I, .k6 A D E F G O, .k6 A D E F G T, .k6 A D E F I O, .k6 A D E F I T, .k6 A D E F O S,
  .k6 A D E G I O, .k6 A D E G M O, .k6 A D E G O R, .k6 A D E G O T, .k6 A D E I M O, .k6 A D E I O S, .k6 A D E I O T, .k6 A D E L M O,
  .k6 A D E O R S, .k6 A D E O S T, .k6 A D F I M O, .k6 A D F I O S, .k6 A D F I O T, .k6 A D F L M O, .k6 A D G I L M, .k6 A D G I M O
]
private def spD33 : List (OrigSpec) := [
  .k6 A D G I O T, .k6 A D G L M O, .k6 A D I L M O, .k6 A D I O S T, .k6 A D J L M O, .k6 A D M R S T, .k6 A D O R S T, .k6 A E F G I O,
  .k6 A E F I M O, .k6 A E F I O T, .k6 A E F J M O, .k6 A E F L M O, .k6 A E F O R S, .k6 A E G L M O, .k6 A E I L M O, .k6 A E J L M O,
  .k6 A E O R S T, .k6 A F G I O T, .k6 A F G L M O, .k6 A F I L M O, .k6 A F J L M O, .k6 A F O R S T, .k6 A G I L M O, .k6 A G O R S T,
  .k6 A I J L M O, .k6 A I L M O T, .k6 A I L Q R T, .k6 A I M R S T, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G O, .k6 B D E F I M
]
private def spD34 : List (OrigSpec) := [
  .k6 B D E F I O, .k6 B D E F I Q, .k6 B D E F I T, .k6 B D E F J L, .k6 B D E F K L, .k6 B D E F K Q, .k6 B D E F L M, .k6 B D E F L O,
  .k6 B D E F M O, .k6 B D E F O Q, .k6 B D E F O S, .k6 B D E F O T, .k6 B D E F Q R, .k6 B D E G I O, .k6 B D E G J L, .k6 B D E G J M,
  .k6 B D E G L O, .k6 B D E I L M, .k6 B D E I M O, .k6 B D E I O Q, .k6 B D E I O S, .k6 B D E I O T, .k6 B D E L M O, .k6 B D E L O T,
  .k6 B D E O R S, .k6 B D F G J L, .k6 B D F G J M, .k6 B D F I L M, .k6 B D F I M O, .k6 B D F I O Q, .k6 B D F I O S, .k6 B D F I O T
]
private def spD35 : List (OrigSpec) := [
  .k6 B D F J K L, .k6 B D F J L O, .k6 B D F J L Q, .k6 B D F L M O, .k6 B D F L Q R, .k6 B D F O R S, .k6 B D F Q R T, .k6 B D G I M O,
  .k6 B D G I O T, .k6 B D G L M O, .k6 B D I J K L, .k6 B D I L M O, .k6 B D J L M O, .k6 B D O Q R T, .k6 B D O R S T, .k6 B E F G M O,
  .k6 B E F G O T, .k6 B E F I M O, .k6 B E F I O Q, .k6 B E F I O S, .k6 B E F I O T, .k6 B E F J L M, .k6 B E F L M O, .k6 B E G I M O,
  .k6 B E G I O T, .k6 B E G L M O, .k6 B E I J K L, .k6 B E I L M O, .k6 B E J L M O, .k6 B E L M O T, .k6 B E L M Q R, .k6 B E O R S T
]
private def spD36 : List (OrigSpec) := [
  .k6 B F G I O T, .k6 B F G J M O, .k6 B F G L M O, .k6 B F I J K L, .k6 B F I L M O, .k6 B F J K M O, .k6 B F J L M O, .k6 B F O R S T,
  .k6 B G I L M O, .k6 B G J L M O, .k6 B G O R S T, .k6 B I J K M O, .k6 B I J L M O, .k6 B I J Q R T, .k6 B I L M O T, .k6 B I L M Q R,
  .k6 B I L Q R T, .k6 B I M R S T, .k6 D E F G J L, .k6 D E F G M O, .k6 D E F I L M, .k6 D E F I M O, .k6 D E F I O Q, .k6 D E F I O S,
  .k6 D E F I O T, .k6 D E F J K L, .k6 D E F J L M, .k6 D E F J L O, .k6 D E F J M O, .k6 D E F L M O, .k6 D E F O R S, .k6 D E G J L M
]
private def spD37 : List (OrigSpec) := [
  .k6 D E G J L O, .k6 D E G J M O, .k6 D E G L M O, .k6 D E I J K L, .k6 D E I L M O, .k6 D E J K M O, .k6 D E J L M O, .k6 D E L M O T,
  .k6 D E L M Q R, .k6 D E L Q R T, .k6 D E O Q R T, .k6 D E O R S T, .k6 D F G J L O, .k6 D F G J M O, .k6 D F G J Q R, .k6 D F G L M O,
  .k6 D F I J K L, .k6 D F I L M O, .k6 D F I L M R, .k6 D F I O S T, .k6 D F J K M O, .k6 D F J L M O, .k6 D F L M O S, .k6 D F L Q R T,
  .k6 D F M R S T, .k6 D F O Q R T, .k6 D F O R S T, .k6 D G I L M O, .k6 D G J L M O, .k6 D G L M Q R, .k6 D G L Q R T, .k6 D G O R S T
]
private def spD38 : List (OrigSpec) := [
  .k6 D I J K L Q, .k6 D I J K M O, .k6 D I J K M Q, .k6 D I J L M O, .k6 D I J Q R T, .k6 D I J R S T, .k6 D I L M O T, .k6 D I L M Q R,
  .k6 D I L M R S, .k6 D I L Q R T, .k6 D I L R S T, .k6 D I M R S T, .k6 D J L Q R T, .k6 D M O R S T, .k6 E F G J L M, .k6 E F G J M O,
  .k6 E F G L M O, .k6 E F I J K L, .k6 E F I L M O, .k6 E F I M R S, .k6 E F J K L O, .k6 E F J K M O, .k6 E F J L M O, .k6 E F J O S T,
  .k6 E F L M O T, .k6 E F M R S T, .k6 E F O R S T, .k6 E G I L M O, .k6 E G J L M O, .k6 E G L M O T, .k6 E I J K M O, .k6 E I J L M O
]
private def spD39 : List (OrigSpec) := [
  .k6 E I J L R S, .k6 E I J R S T, .k6 E I L M O S, .k6 E I L M O T, .k6 E I L M Q R, .k6 E I L M R S, .k6 E I L M R T, .k6 E I L R S T,
  .k6 E I M R S T, .k6 E J O R S T, .k6 F G I L M O, .k6 F G J L M O, .k6 F G J L S T, .k6 F G J R S T, .k6 F G K R S T, .k6 F G L M O T,
  .k6 F G L Q R T, .k6 F G O R S T, .k6 F I J K L O, .k6 F I J K M O, .k6 F I J K M Q, .k6 F I J K Q R, .k6 F I J L M O, .k6 F I J Q R T,
  .k6 F I J R S T, .k6 F I L M O S, .k6 F I L M O T, .k6 F I L M Q R, .k6 F I L M R S, .k6 F I L Q R T, .k6 F I L R S T, .k6 F I M R S T
]
private def spD40 : List (OrigSpec) := [
  .k6 F J K M Q T, .k6 F J K Q R T, .k6 F J K R S T, .k6 F J L M O T, .k6 F J L Q R T, .k6 F J M Q R T, .k6 F J M R S T, .k6 F L M R S T,
  .k6 G I L M O T, .k6 G I L M Q R, .k6 G I L Q R T, .k6 G I M R S T, .k6 G J O R S T, .k6 G L M R S T, .k6 I J K L R S, .k6 I J K M O T,
  .k6 I J K M Q S, .k6 I J K M Q T, .k6 I J K Q R T, .k6 I J K R S T, .k6 I J L M O S, .k6 I J L M O T, .k6 I J L M R S, .k6 I J L Q R T,
  .k6 I J M Q R T, .k6 I J M Q S T, .k6 I J M R S T, .k6 I L M Q R T, .k6 I L M Q S T, .k6 I L M R S T, .j44 A G B D E F, .j44 A G B E D F
]
private def spD41 : List (OrigSpec) := [
  .j44 A G B F D E, .j44 A G D E B F, .j44 A G D F B E, .j44 A G E F B D, .j35 A G B D E F, .j35 A G D B E F, .j35 A G E B D F, .j35 A G F B D E,
  .j44 A I B D E F, .j44 A I B D E G, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B F D E, .j44 A I D E B F, .j44 A I D F B E, .j44 A I E F B D,
  .j35 A I B D E F, .j35 A I B D E G, .j35 A I B D F G, .j35 A I D B E F, .j35 A I D B E G, .j35 A I D E F G, .j35 A I E B D F, .j35 A I E B D G,
  .j35 A I E D F G, .j35 A I F B D E, .j35 A I F B D G, .j35 A I F B E G, .j35 A I F D E G, .j35 A I G B D E, .j35 A I G B D F, .j35 A I G B E F
]
private def spD42 : List (OrigSpec) := [
  .j35 A I G D E F, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B F D E, .j44 A J B I D E,
  .j44 A J B I D F, .j44 A J B I E F, .j44 A J D E B F, .j44 A J D E B G, .j44 A J D F B E, .j44 A J D F E G, .j44 A J D I B E, .j44 A J D I E F,
  .j44 A J D I F G, .j44 A J E F B D, .j44 A J E I B D, .j44 A J E I B F, .j44 A J E I D F, .j44 A J F I B D, .j44 A J F I D E, .j44 A J G I B D,
  .j35 A J F B D E, .j35 A J F B D G, .j35 A J G B D E, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E F, .j35 A J I B E G
]
private def spD43 : List (OrigSpec) := [
  .j35 A J I D E F, .j44 A L B D D G, .j44 A L B D E G, .j44 A L B D F G, .j44 A L B D G J, .j44 A L B E D F, .j44 A L B E D G, .j44 A L B E F G,
  .j44 A L B E G J, .j44 A L B F D G, .j44 A L B F E G, .j44 A L B F G J, .j44 A L B G D F, .j44 A L D E B G, .j44 A L D E F G, .j44 A L D E G J,
  .j44 A L D F B G, .j44 A L D F E G, .j44 A L D F G J, .j44 A L D I B E, .j44 A L D I B G, .j44 A L D I E G, .j44 A L D I F G, .j44 A L D I F K,
  .j44 A L E F B G, .j44 A L E F D G, .j44 A L E F G J, .j44 A L E I G J, .j35 A L B D E J, .j35 A L D B E F, .j35 A L D B E J, .j35 A L D F G J
]
private def spD44 : List (OrigSpec) := [
  .j35 A L E B D J, .j35 A L E D F G, .j35 A L F B D J, .j35 A L F D E G, .j35 A L I B D E, .j35 A L I B D F, .j35 A L I B D G, .j35 A L I B D J,
  .j35 A L I D E F, .j35 A L I D F G, .j35 A L I D F J, .j35 A L I D G J, .j35 A L I E F G, .j35 A L I F G J, .j35 A L I I J K, .j35 A M D D E K,
  .j35 A M I D G J, .j44 A O B D E I, .j44 A O B D F G, .j35 A O B B D I, .j35 A O B D E I, .j35 A O B D F I, .j35 A O B D G I, .j35 A O B D L M,
  .j35 A O B E F I, .j35 A O B E F L, .j35 A O B I L M, .j35 A O D B D I, .j35 A O D B E G, .j35 A O D B E I, .j35 A O D B F I, .j35 A O D B F L
]
private def spD45 : List (OrigSpec) := [
  .j35 A O D B G I, .j35 A O D E F I, .j35 A O D E F L, .j35 A O D E I M, .j35 A O E B D I, .j35 A O E B F I, .j35 A O E B G I, .j35 A O E D F I,
  .j35 A O E E F I, .j35 A O F B D I, .j35 A O F B E I, .j35 A O F B G I, .j35 A O F D E I, .j35 A O F D G I, .j35 A O F D L M, .j35 A O F I L M,
  .j35 A O G B D I, .j35 A O G B E I, .j35 A O G B E L, .j35 A O G B F I, .j35 A O G D L M, .j44 A Q I O F G, .j44 B G D E E F, .j35 B G D D E F,
  .j44 B I D E E F, .j44 B I D E F G, .j44 B I D F E G, .j35 B I D E F G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F, .j44 B J D E F G
]
private def spD46 : List (OrigSpec) := [
  .j44 B J D F E G, .j44 B J D I E F, .j44 B J D I E G, .j44 B J D I F G, .j44 B J E F D G, .j44 B J E I D F, .j44 B J E I D G, .j44 B J F I D E,
  .j44 B J F I D G, .j44 B J F I E G, .j44 B J G I D E, .j44 B J G I D F, .j35 B J D E F G, .j35 B J F D E G, .j35 B J I D E F, .j35 B J I D E G,
  .j35 B J I D F G, .j35 B J I E F G, .j44 B K E F D E, .j44 B L D E F G, .j44 B L D E G J, .j44 B L D F E G, .j44 B L D F F K, .j44 B L D F G J,
  .j44 B L D F G K, .j44 B L D I D E, .j44 B L D I E G, .j44 B L D I E J, .j44 B L D I E K, .j44 B L D I F G, .j44 B L D I F J, .j44 B L D I F K
]
private def spD47 : List (OrigSpec) := [
  .j44 B L D I G J, .j44 B L D I G K, .j44 B L E F D G, .j44 B L E F D J, .j44 B L E F G J, .j44 B L E F G K, .j44 B L E G D F, .j44 B L E G D J,
  .j44 B L E I D F, .j44 B L E I D G, .j44 B L E I D J, .j44 B L E I F G, .j44 B L E I F J, .j44 B L E I G J, .j44 B L F I D E, .j44 B L F I D G,
  .j44 B L F I D J, .j44 B L F I E G, .j44 B L F I E J, .j44 B L F I G J, .j44 B L G I D J, .j44 B L G I E J, .j44 B L G I F J, .j35 B L D E F G,
  .j35 B L D E F J, .j35 B L D E F K, .j35 B L D E G J, .j35 B L D E J K, .j35 B L D F G J, .j35 B L E D F G, .j35 B L E D F K, .j35 B L E D G J
]
private def spD48 : List (OrigSpec) := [
  .j35 B L E F G K, .j35 B L F D E G, .j35 B L F D E J, .j35 B L F D E K, .j35 B L F D G J, .j35 B L G D E F, .j35 B L I D E F, .j35 B L I D E G,
  .j35 B L I D E J, .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K, .j35 B L I E F J,
  .j35 B L I E F K, .j35 B L I E G J, .j35 B L I E G K, .j35 B L I F G J, .j35 B L I F G K, .j35 B L I F J K, .j35 B L I I J K, .j44 B M D E G J,
  .j35 B M I D F J, .j44 B O D E D I, .j44 B O D E L M, .j35 B O D D E I, .j35 B O D E F I, .j35 B O D E F L, .j35 B O D E L M, .j35 B O D F L M
]
private def spD49 : List (OrigSpec) := [
  .j35 B O D G L M, .j35 B O D I L M, .j35 B O E D F I, .j35 B O E D F L, .j35 B O E D I M, .j35 B O E D J L, .j35 B O E D L M, .j35 B O E E I L,
  .j35 B O E F I M, .j35 B O E F L M, .j35 B O E G I M, .j35 B O E G L M, .j35 B O E I L M, .j35 B O F D E I, .j35 B O F D I M, .j35 B O F D L M,
  .j35 B O F E L M, .j35 B O F G L M, .j35 B O F I L M, .j35 B O G D E I, .j35 B O G D L M, .j35 B O G E L M, .j35 B O G F L M, .j35 B O L I L M,
  .j44 B Q D G F I, .j44 B Q D L F G, .j44 B Q F G D F, .j44 B Q F G E F, .j44 B Q F I E J, .j44 B Q F L D J, .j44 B Q G I E J, .j44 B Q I L E J
]
private def spD50 : List (OrigSpec) := [
  .j44 B Q L M F G, .j35 B Q O D E I, .j35 B R O D E I, .j35 B R O D F J, .j35 B R O D F K, .j35 B R O D F L, .j35 B R O D L M, .j35 B R O E G J,
  .j35 B R O E J K, .j35 B R O E L M, .j35 B R O F J Q, .j35 B R O F L M, .j35 B R O G L M, .j35 B R O I J K, .j35 B R O I L M, .j35 B R O I L Q,
  .j44 D J E I F G, .j44 D J F I E F, .j44 D J F I E G, .j44 D J G I E F, .j35 D J I E F G, .j44 D K E I I J, .j44 D K F I I J, .j44 D K G I I J,
  .j44 D L E F G J, .j44 D L E F G K, .j44 D L E G F J, .j44 D L E I E G, .j44 D L E I F G, .j44 D L E I F J, .j44 D L E I F K, .j44 D L E I G J
]
private def spD51 : List (OrigSpec) := [
  .j44 D L E I G K, .j44 D L E I J K, .j44 D L F I E G, .j44 D L F I E J, .j44 D L F I E K, .j44 D L F I G J, .j44 D L F I G K, .j44 D L F I J K,
  .j44 D L G I E F, .j44 D L G I E J, .j44 D L G I E K, .j44 D L G I F J, .j35 D L E F G J, .j35 D L E I J K, .j35 D L F E F I, .j35 D L F E F J,
  .j35 D L F E G J, .j35 D L F E G K, .j35 D L F E J K, .j35 D L F I J K, .j35 D L I E F G, .j35 D L I E F J, .j35 D L I E F K, .j35 D L I E G J,
  .j35 D L I E G K, .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F J K, .j35 D L I I J K, .j44 D M E F I L, .j44 D M E I I L
]
private def spD52 : List (OrigSpec) := [
  .j44 D M F I G J, .j44 D M J L E K, .j35 D M I F I K, .j35 D M I F J K, .j44 D O E F E I, .j44 D O I L E I, .j35 D O E F I M, .j35 D O E F L M,
  .j35 D O E G L M, .j35 D O E I L M, .j35 D O E J K M, .j35 D O E J L M, .j35 D O F E L M, .j35 D O F G J M, .j35 D O F G K L, .j35 D O F G L M,
  .j35 D O F I L M, .j35 D O F J K M, .j35 D O F J L M, .j35 D O G E J M, .j35 D O G E L M, .j35 D O G F J M, .j35 D O G F L M, .j35 D O G I L M,
  .j35 D O I E F G, .j35 D O I E J M, .j35 D O I F G M, .j35 D O I F J M, .j35 D O I F K M, .j35 D O I G J M, .j35 D O I G K M, .j35 D O I G L M
]
private def spD53 : List (OrigSpec) := [
  .j35 D O I I L M, .j35 D O I J K M, .j35 D O M E F I, .j44 D Q E J G K, .j44 D Q F G E K, .j44 D Q F I E J, .j44 D Q F J E F, .j44 D Q F J E K,
  .j44 D Q F L E K, .j44 D Q F L J K, .j44 D Q G J E K, .j44 D Q G L E K, .j44 D Q I L E F, .j44 D Q I L E G, .j44 D Q I L E J, .j44 D Q I L E K,
  .j44 D Q I L F K, .j44 D Q I L G J, .j44 D Q I L G K, .j44 D Q I M E K, .j44 D Q I M F K, .j44 D Q I O E G, .j44 D Q I O E J, .j44 D Q I O E K,
  .j44 D Q I O F G, .j44 D Q J L E K, .j44 D Q J L F K, .j44 D Q L M E K, .j44 D Q L M F G, .j44 D Q L M F K, .j44 D Q L M G K, .j44 D Q L M I L
]
private def spD54 : List (OrigSpec) := [
  .j44 D Q M O E K, .j35 D Q O E F G, .j35 D Q O E F K, .j35 D Q O E G K, .j35 D Q O I J K, .j44 D R E L G J, .j44 D R E M I L, .j44 D R E M J K,
  .j44 D R E M J L, .j44 D R F L G Q, .j44 D R F M G J, .j44 D R F M J K, .j44 D R F O G J, .j44 D R G K E Q, .j44 D R G L L Q, .j44 D R G M F J,
  .j44 D R I L G Q, .j44 D R I M F G, .j44 D R I M F J, .j44 D R I M F K, .j44 D R I M G J, .j44 D R I M G K, .j44 D R I M J K, .j44 D R I O F G,
  .j44 D R I O F J, .j44 D R I O F K, .j44 D R I O F Q, .j44 D R I O G J, .j44 D R I O G K, .j44 D R I O J K, .j44 D R J L E Q, .j44 D R J L F Q
]
private def spD55 : List (OrigSpec) := [
  .j44 D R L M G Q, .j35 D R M I L Q, .j35 D R O E F I, .j35 D R O E F L, .j35 D R O E G J, .j35 D R O E J K, .j35 D R O E K Q, .j35 D R O E L M,
  .j35 D R O E O Q, .j35 D R O F G J, .j35 D R O F J K, .j35 D R O F L M, .j35 D R O F L Q, .j35 D R O G I Q, .j35 D R O G J M, .j35 D R O G L M,
  .j35 D R O G L Q, .j35 D R O I J K, .j35 D R O I L M, .j35 D R O I L Q, .j35 D S O E O R, .j35 D S O F L R, .j35 D S O I L R, .j44 E K F I I J,
  .j44 E K G I F G, .j44 E K G J F G, .j44 E L F I G J, .j44 E L F I G K, .j44 E L F I J K, .j44 E L G I F J, .j35 E L F I J K, .j35 E L G I J K
]
private def spD56 : List (OrigSpec) := [
  .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I I J K, .j44 E M F I J L, .j44 E M K L J K, .j35 E M I F G J, .j44 E O G J F G,
  .j44 E O I L F I, .j35 E O F G J M, .j35 E O F G L M, .j35 E O F I L M, .j35 E O F J K M, .j35 E O F J L M, .j35 E O G F L M, .j35 E O G I L M,
  .j35 E O G J L M, .j35 E O I F G M, .j35 E O I F J M, .j35 E O I F K M, .j35 E O I F L M, .j35 E O I G J M, .j35 E O I G K M, .j35 E O I I L M,
  .j35 E O I J K M, .j35 E O I J L M, .j35 E O J I L M, .j35 E O L I L M, .j44 E Q F I G K, .j44 E Q F J G K, .j44 E Q F J J K, .j44 E Q F M G K
]
private def spD57 : List (OrigSpec) := [
  .j44 E Q G L F K, .j44 E Q G O F K, .j44 E Q I L F G, .j44 E Q I L F J, .j44 E Q I L F K, .j44 E Q I L G J, .j44 E Q I L G K, .j44 E Q I L J K,
  .j44 E Q I M F K, .j44 E Q I O F G, .j44 E Q I O F J, .j44 E Q I O F K, .j44 E Q I O G K, .j44 E Q I O J K, .j44 E Q J K F G, .j44 E Q J L F K,
  .j44 E Q J M F K, .j44 E Q L M F G, .j44 E Q L M F K, .j44 E Q L M G K, .j35 E Q O F G K, .j35 E Q O I J K, .j44 E R F L G Q, .j44 E R F M G J,
  .j44 E R F M J K, .j44 E R F M J Q, .j44 E R F O G J, .j44 E R F O J K, .j44 E R G M F J, .j44 E R I L G Q, .j44 E R I M F G, .j44 E R I M F J
]
private def spD58 : List (OrigSpec) := [
  .j44 E R I M F K, .j44 E R I M G J, .j44 E R I M G K, .j44 E R I M G Q, .j44 E R I M J K, .j44 E R I O F G, .j44 E R I O F I, .j44 E R I O F J,
  .j44 E R I O F K, .j44 E R I O F Q, .j44 E R I O G J, .j44 E R I O G K, .j44 E R I O G Q, .j44 E R I O J K, .j44 E R I O J L, .j44 E R I O J Q,
  .j44 E R I O K Q, .j44 E R I O L M, .j44 E R J L F Q, .j44 E R L M F Q, .j44 E R L M G Q, .j44 E R L O F J, .j44 E R L O G Q, .j35 E R I F L M,
  .j35 E R I G L M, .j35 E R L J K Q, .j35 E R M I J K, .j35 E R O F G J, .j35 E R O F G Q, .j35 E R O F J K, .j35 E R O F J L, .j35 E R O F L M
]
private def spD59 : List (OrigSpec) := [
  .j35 E R O F L Q, .j35 E R O G K Q, .j35 E R O G L M, .j35 E R O G L Q, .j35 E R O I J K, .j35 E R O I L M, .j35 E R O I L Q, .j35 E R O I M Q,
  .j35 E R O L M Q, .j35 E S O F L R, .j35 E S O F O R, .j35 E S O I L R, .j44 E T Q R F I, .j35 E T I L M O, .j35 E T O F I O, .j35 E T O I L M,
  .j35 E T O L R S, .j35 E T O M R S, .j44 F K G I I J, .j44 F L G I J K, .j35 F L I I J K, .j35 F L J I J K, .j44 F M J L G K, .j44 F M K L J K,
  .j35 F M G I J K, .j35 F M L I J K, .j35 F O G I L M, .j35 F O G J L M, .j35 F O I G J M, .j35 F O I G K M, .j35 F O I G L M, .j35 F O I I L M
]
private def spD60 : List (OrigSpec) := [
  .j35 F O I J K L, .j35 F O I J K M, .j35 F O I J L M, .j35 F O L G L M, .j35 F O L I L M, .j35 F O M I L M, .j35 F O M J L M, .j44 F Q I L G J,
  .j44 F Q I L G K, .j44 F Q I L J K, .j44 F Q I M G J, .j44 F Q I M G K, .j44 F Q I O G J, .j44 F Q I O G K, .j44 F Q I O G L, .j44 F Q I O J K,
  .j44 F Q I O J L, .j44 F Q I O J M, .j44 F Q J L G J, .j44 F Q J L G K, .j44 F Q L M G J, .j44 F Q L M G K, .j44 F Q L M J K, .j35 F Q G I J K,
  .j35 F Q J I J K, .j35 F Q J I L M, .j35 F Q L I J K, .j35 F Q O I J K, .j35 F Q O I L M, .j44 F R G M L Q, .j44 F R G O L M, .j44 F R I K J Q
]
private def spD61 : List (OrigSpec) := [
  .j44 F R I L G Q, .j44 F R I L J Q, .j44 F R I M G J, .j44 F R I M G K, .j44 F R I M G Q, .j44 F R I M J K, .j44 F R I M J L, .j44 F R I M J Q,
  .j44 F R I M L Q, .j44 F R I O G J, .j44 F R I O G K, .j44 F R I O G Q, .j44 F R I O J K, .j44 F R I O J L, .j44 F R I O J Q, .j44 F R I O K M,
  .j44 F R I O K Q, .j44 F R I O L M, .j44 F R I O L Q, .j44 F R J L G Q, .j44 F R J M G K, .j44 F R J M G Q, .j44 F R K L G Q, .j44 F R L M G Q,
  .j44 F R L O G J, .j44 F R L O J K, .j44 F R L O J L, .j44 F R L O J Q, .j44 F R L O L M, .j35 F R M I J K, .j35 F R M J L Q, .j35 F R O G J L
]
private def spD62 : List (OrigSpec) := [
  .j35 F R O G K Q, .j35 F R O G L M, .j35 F R O G L Q, .j35 F R O I J K, .j35 F R O I J Q, .j35 F R O I L M, .j35 F R O I L Q, .j35 F R O J K Q,
  .j35 F R O J L Q, .j35 F R O L M Q, .j44 F S L R J Q, .j35 F S O I L R, .j44 F T I L Q R, .j44 F T I O Q R, .j35 F T G L M O, .j35 F T I L M O,
  .j35 F T O I L M, .j35 F T O I Q R, .j35 F T O J L M, .j35 F T O J Q R, .j35 F T O J R S, .j35 F T O L Q R, .j35 F T O M R S, .j44 G M I J I L,
  .j35 G O I I L M, .j35 G O I J L M, .j35 G O J I L M, .j35 G O M I L M, .j44 G R I O J M, .j44 G R I O K Q, .j44 G R I O L M, .j44 G R I O L Q
]
private def spD63 : List (OrigSpec) := [
  .j44 G R J M K Q, .j44 G R J M L Q, .j44 G R J M M Q, .j35 G R O I L M, .j35 G R O I L Q, .j35 G R O L M Q, .j44 G S L R J L, .j44 G S Q R J Q,
  .j44 G S Q R K L, .j44 G T L M R S, .j44 G T M O Q R, .j44 G T M O R S, .j35 G T I L M O, .j35 G T I M R S, .j35 G T O I L M, .j35 G T O I Q R,
  .j35 G T O M R S, .j44 I M K L J K, .j35 I O M J L M, .j44 I Q M O J K, .j35 I Q M J K L, .j35 I Q O J K L, .j35 I Q O J K M, .j44 I R L O L M,
  .j44 I R M O J K, .j44 I R M Q J K, .j35 I R L J K Q, .j35 I R M J K Q, .j35 I R M J L M, .j35 I R M J M Q, .j35 I R M L M Q, .j35 I R O J K L
]
private def spD64 : List (OrigSpec) := [
  .j35 I R O J K M, .j35 I R O J K Q, .j35 I R O J L M, .j35 I R O J L Q, .j35 I R O J M Q, .j35 I R O L M Q, .j44 I S Q R J K, .j44 I S Q R J R,
  .j35 I S O J K Q, .j35 I S O J L M, .j35 I S O J L R, .j35 I S O L M Q, .j35 I S O L M R, .j44 I T O S M R, .j35 I T L J Q R, .j35 I T O J L M,
  .j35 I T O J Q R, .j35 I T O J R S, .j35 I T O K R S, .j35 I T O L M O, .j35 I T O L M R, .j35 I T O L Q R, .j35 I T O L R S, .j35 I T O M R S,
  .j44 J T L M R S, .j44 J T L O Q R, .j44 J T L O R S, .j44 J T L R R S, .j44 J T M O Q R, .j44 J T M O R S, .j44 K T L M Q R, .j44 K T L M R S
]
private def spD65 : List (OrigSpec) := [
  .j44 K T L O R S, .j44 K T M O Q R, .j44 K T M O R S, .j44 K T M R Q S
]

private def origSpecsD : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spD0) (.leaf spD1)) (.node (.leaf spD2) (.leaf spD3))) (.node (.node (.leaf spD4) (.leaf spD5)) (.node (.leaf spD6) (.leaf spD7)))) (.node (.node (.node (.leaf spD8) (.leaf spD9)) (.node (.leaf spD10) (.leaf spD11))) (.node (.node (.leaf spD12) (.leaf spD13)) (.node (.leaf spD14) (.leaf spD15))))) (.node (.node (.node (.node (.leaf spD16) (.leaf spD17)) (.node (.leaf spD18) (.leaf spD19))) (.node (.node (.leaf spD20) (.leaf spD21)) (.node (.leaf spD22) (.leaf spD23)))) (.node (.node (.node (.leaf spD24) (.leaf spD25)) (.node (.leaf spD26) (.leaf spD27))) (.node (.node (.leaf spD28) (.leaf spD29)) (.node (.leaf spD30) (.node (.leaf spD31) (.leaf spD32))))))) (.node (.node (.node (.node (.node (.leaf spD33) (.leaf spD34)) (.node (.leaf spD35) (.leaf spD36))) (.node (.node (.leaf spD37) (.leaf spD38)) (.node (.leaf spD39) (.leaf spD40)))) (.node (.node (.node (.leaf spD41) (.leaf spD42)) (.node (.leaf spD43) (.leaf spD44))) (.node (.node (.leaf spD45) (.leaf spD46)) (.node (.leaf spD47) (.leaf spD48))))) (.node (.node (.node (.node (.leaf spD49) (.leaf spD50)) (.node (.leaf spD51) (.leaf spD52))) (.node (.node (.leaf spD53) (.leaf spD54)) (.node (.leaf spD55) (.leaf spD56)))) (.node (.node (.node (.leaf spD57) (.leaf spD58)) (.node (.leaf spD59) (.leaf spD60))) (.node (.node (.leaf spD61) (.leaf spD62)) (.node (.leaf spD63) (.node (.leaf spD64) (.leaf spD65)))))))

private def rsD0 : List (List Lit × List Cid) := [
  ([A2,A3,L8,I3],[a0,a9,a2,a6,a4,a1,a3,d R G,c D Q,b1,f B S,u8,h J M,b7,o3,c1,d A J]), ([A3,A9,L8,R9,L0,J2,I3,N E J Q],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,i E B,b I R,d4,b1,b4,b Q Q,e G S,c A L,f B Q,c E L,u8,e L O,f D D,c D K,n6,d O S,c B L,d M T,d A O,c1,d J D,h K E,g B I,g B K,c I E,y5,h A T,c T B,e B O,f L G,h R Q,d G A]),
  ([B0,A2,L8,B3],[a0,a9,a2,a6,a4,a1,a3,d S D,c D Q,b1,f B S,u8,h R Q,b7,f L D,c1,t2]), ([G2,A5,P F G T,L8,K1,F8],[a0,a7,a9,a2,a6,a5,a4,a1,a3,d4,c D Q,b1,f B S,f A J,f D D,b7,g I T,c1,d I F,h8,w2,e T Q,g J A,z9,c I D,i1,e B L]),
  ([K9,A5,E0,L8,B0,K4],[a7,a9,a2,a6,a5,a4,a1,a3,b O A,c D Q,b1,d B F,h O L,f A R,e R E,j8,i D A,a M F,d0,d G L,b7,x2,c1,c E F,c3,g K F]), ([A5,K4,E0,L8,B0],[a7,b2,a9,a2,a6,a5,a4,a1,a3,a F L,i E G,b O A,c D Q,b1,g3,b Q D,f A R,f A J,j8,i D A,b J L,b7,g7,e I Q,e K B,c1,b J S,h A L,c3,i E F,j3,n3]),
  ([K4,E0,L8,B0],[a7,a9,a2,a6,a5,a4,a1,a3,i E I,b O A,c D Q,b1,g3,h K F,a F Q,f A R,o8,c D I,e T A,j8,i D A,b K K,b7,b I G,c D G,x2,e T Q,c1,e I F,d D R,c3,d A J,g I Q,e K M,o9,f0,f J E,f T I,e A G]), ([E7,E0,B0,L8],[a0,a7,a9,a2,a6,a4,a1,a3,a F Q,i E J,d4,c D Q,b1,h4,f B S,o8,c D I,e L O,e T A,f D D,i D A,b7,b I G,c D G,c1,e I F,h8,w2,d A J,b F B,g B K,e K M,e S G,z7,t2,f J D,f T G,e A G]),
  ([A3,K1,L8,A5,E0],[a0,a7,a9,a2,a6,a5,a4,a1,a3,d4,c D Q,b1,f B S,e L O,f A J,f D D,i D A,b7,g B E,x2,c1,a M F,a M J,d G A,c3,h R O,j3,i E F,n3]), ([B5,P G J L,Q7,B0,P F O T,A4,G2,L4],[a0,a7,a9,a2,a6,a5,a4,a1,a3,g J D,g J A,b1,b4,d D I,b5,c9,c5,b9,c2,b7,b J B,c1,g J B,h8,z6,e T K,h K K,z8,d R T]),
  ([F5,P F G O,D3,P A B F,P G J L],[a9,a6,a5,b1,e T K,h S I,c R B,b Q L,e A M,b Q K]), ([A1,F9,O2,A4,E9],[a9,a6,a1,z6,y3,b1,g O Q,f7]),
  ([F9,Q6,D3,B0,P F O T,O2,A4,E9],[a9,a6,a1,i E Q,b1,d S L,q6,g L R,x0]), ([E1,B0,A4,A6,D3,E0,D4,A5],[a0,a7,a9,a2,a6,a4,a1,a3,g7,e I Q,e M G,b L D,d4,b4,b M Q,b E E,b L E,g I E,h A F,b5,b E T,i2,w7,c5,b9,c L O,y5,a Q R,e D E,c4,b7,f B T,a Q Q,f D F,u3,c2,d B K,b6,i E R,f A M,h A K,i E M,m6,d G Q,u2]),
  ([N G J L,J9,K9,D7,A6,Q0,Q2,D3,G6,Y5,B0,I4],[a0,a7,a9,a2,a6,a4,a1,a3,d4,f8,b4,b5,c5,b9,c4,b7,f D F,u3,d G Q,d K D,c3,b F Q,f R R,e J L,e K G,g Q I,c2,h S M,i D S,d A O,h K M]), ([O8,B0,Q0,K9,D3,A1,A6,F8,D7,Q2,I4,D4],[a0,a7,a9,a2,a6,a5,a4,a1,a3,d4,f8,b4,b5,c5,b9,c4,b7,e F J,e L R,f B J,f D F,u3,a L O,d J B,j9,b6,g J J,g B L,g B T,a T I,d I B,w3,i E T,g B S,m5,f B T,d I D,c2,h L M,g Q I,a S A,e J L,n9,w2,e J G,g B M,g B K,h S Q,o9,g O J,z7,g O K,h L L,e D S,z8,w0,f L I])
]
private def rsD1 : List (List Lit × List Cid) := [
  ([B0,E0,D7,A4,D3,D4,A6,A5],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a F K,i E S,f8,b4,b E Q,c R G,b5,a O G,a G R,a J I,b9,a Q Q,f7,e A G,e K J,b7,q6,u3,c E F,c E I,z6,b6,g K G,y6,d I B,i F A,g O L,g O O,g O Q,d G D,x6,c2,e J E,h O O,f B T,i D S,a T O,m5,e L K,c F G,g K F,i E T]), ([W7,F3,D3,E0,A5,D4,A6,D7],[a0,a9,a5,a4,a1,a3,a F O,t5,i D S,f B T,f8,i6,a M L,e L K,e Q S,e S O,b Q Q,c A M,d F I,c7,c B T,e O D,a Q B,n6,b E B,g I B,u3,c Q Q,a Q R,e M G,d E O,b6,n0,a Q Q,h K M,e A G,d I B,c F I,f Q S,q6,f7,c E F,g K G]),
  ([A1,F9,A6,O2,A4,O0,E0,P A E I],[a0,a2,a6,i E Q,f L S,b4,g R B,e J M]), ([P D I J,F9,S3,A6,O0,K5],[a0,a9,a2,a6,a1,e R B,g R B,b1,b4,x6,e J M,g F Q,g D S]),
  ([P G I L,A2,P D G O,D3],[b2,a9,a6,a1,b1,e Q K,h S G,c M M,b Q L,d T A,b Q K]), ([F9,O0,A6,D3,D7,K5,Q6,O2,A4,E0,A5,B4,O7,K2,B5],[a9,a5,a1,c J R,c Q M,h E F,h E B,h E E,t0,h L I,f8,b T I,i F E,e A G,i F B,b S S,q6,l4,y6,c F S,c L S,x0,i F F,x8,g M F,f Q S,f Q T,i F G,c J K,d G R,y0,f F D,i1,e O M,h L F,i D L,d G T]),
  ([K9,D1,D3,B7,F7,E0,Y6,S6,K2],[a0,a7,a9,a2,a6,a5,a4,a1,a3,d4,g K M,b1,b4,i1,c R G,b5,a G R,h L M,h L O,b9,u6,c L S,c O S,d O F,b7,t5,g K J,f Q S,m7,c1,w6,c3,e Q D]), ([B1,F7,B7,F0,A7,B3,D3,A5,E0,K2,A6,U2],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a R R,a M F,a M L,a T K,b A T,b1,b4,g8,e D E,e O A,g K I,a S L,f R A,g I B,b5,c5,b9,b R Q,c4,b7,e Q O,e R L,u3,c R E,j9,g K E,i F J,e D L,e M G,b E B,h A K,w6,m6,e Q D,h8,c3,f S K,g K F,g K J,c F S,v0,f D T]),
  ([D9,B8,L5,K1,P A B G,D3,F0,A7],[a0,a7,a9,a2,a6,a4,a1,a3,b D A,b E D,c Q A,d E T,b1,b4,d G J,b5,e B D,c5,b9,c4,b7,m7,c1,w6,e Q D,g J K,h8,e D R,g A D,f E D,c F S]), ([M5,F7,B7,F0,K1,Y6],[a0,a7,a9,a2,a6,a4,a1,a3,c F S,l4,d4,g K M,b1,b4,f S K,f Q S,b5,c5,b9,c4,b7,m7,c1,w6,h8,e Q D]),
  ([F7,L5,D4,Y5,E0,D3,B7,F0,A5,B3,K2,A6],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a I O,a M L,d4,e O R,b1,b4,g K I,b5,c5,b9,c4,b7,f D F,u3,c O M,j9,i F K,g K E,i1,d K D,i F M,f S R,e A G,c G I,n0,i F L,c Q S,a J J,e O E,c Q B,w2,g K D]), ([E6,D5,K3,A1,U2,V2],[a0,a7,a9,a2,a6,a5,a4,a1,a3,g B Q,d4,b1,b4,b5,c5,b9,c4,b7,m7,c1,w2,e J L,w3,f F S,b A K,y8,b A L,f R L,e Q L,d K D]),
  ([E0,D3,D4,A4,A5,A6,D7],[a0,a7,a9,a2,a6,a5,a4,a1,a3,i F B,b L D,d4,f8,b4,t5,i F D,c M B,b5,c2,d K R,v5,q2,d6,a M F,t9,c5,b9,b S J,a Q R,q8,b J B,c0,b R Q,c4,b7,a Q Q,f D F,u3,i F I,e F J,e L R,e R I,f B J,a L O,g K E,i F O,a G E,q6,e A G,a B F,z6,c E L,l4,c G E,g J J,g Q I,g K K,c G A,i F Q,c J K,w6,e L E,c3,g D A,i1,f D O,f L L,e J G,w0,h S Q,e J I,g O K]), ([A1,W5,O2,L4,Y4,D3,A6,B8,R7,A4,E9],[a0,a7,a9,a2,a6,a5,a4,a R B,f D O,z6,i E Q,b1,b4,a R A,e J I,b5,g8,g O K,c5,o9,c4,f B J,h S Q,g J I,e D R]),
  ([B8,Y4,L4,D3,D4,G0,D7,A6,U2,A5,E5,O2,R7,A4,F8],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a M A,e J J,f8,b4,f7,b5,g K B,b9,b7,f B D,u3,w0,i F S,q6,g M G,g M Q,g Q E,h K J,g8,x6,g J A,o9,i D L,a B G,g M I,g M K,c Q T,t5,d R R,f F O,z4,e F E,e B D,g A D]), ([A2,Y4,L4,Q9,D3,D4,F1,B1,G0,D7,A6,E5],[a9,a2,a6,a5,a4,a1,q6,f8,b4,b5,g Q E,x6,i D L,g M K,g M M,h K L,z7,f0,e D L,f F J,g J A,e F A])
]
private def rsD2 : List (List Lit × List Cid) := [
  ([N J L M,E5,D3,A6,F8,D7,Q2,D4,O2,A4,G0,L4,A5,R7],[a0,a7,b2,a2,a6,a5,a4,a1,a3,d O L,a G E,e J J,b4,f7,e K J,b5,c5,b9,c4,b7,f B D,u3,d E D,h8,c3,i F T,g K F,d E L,i1,d G R,e T J,g K J,g J I,i G A,z6,c E L,i E Q,f A M,i F A,g J A,e I Q]), ([F5,Q2,D3,D4,Q7],[a0,a7,a9,a2,a6,a4,b L D,d4,b1,b4,b L E,e L E,h K K,h K T,b5,c G E,c5,e A R,i E O,c4,f R I,m7,d G Q]),
  ([E1,Q6,D3,O2,A7,F9,A4,E9,A5],[a9,a6,a1,g7,e M G,b1,b M Q,g2,i E R,t9,l3]), ([M5,D5,A6,D3,A4,A5,D7,O0,D4,G0,R7,Q7,K1],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a A T,i F R,c F S,c L O,b L D,b S K,f B T,f8,b4,b L E,c2,d6,o8,b5,h E L,c5,b9,y6,m6,c4,b7,i G D,f B D,u3,i G B,h8,c O F,f S K,x8,e R I,g L R,g M F,i F F,y3,f Q T,i G E,i F G,d G R,a T E,b M B,h L M,y0,a E B,f F D,m3,i1,e O M,h L F,i D L,d G T]),
  ([K9,D5,K6,A6,D3,D7,D4,O2,A4,G0,L4,A5,R7,Q7,K2],[a9,a2,a6,a5,a4,a1,i F R,f8,b4,c R G,d F G,h K T,b5,f F A,f F Q,h E L,h L M,h L R,h L S,x8,e F E,c L F,d O R,d O S,u3,h8,c3,g J I,g K F,v0,i G B,a G R,a I L,x0,c L S,f0,e F J,g K J,f L K,i1,f E D]), ([O8,P G J L,D9,K1,D3,K6,D4,E1,N B F I,Y4,L4,F8,A6],[a0,a7,a2,a6,a5,a4,b L D,b4,b L E,b5,f R F,c5,a B B,c4,e R I,f A M,f B J,g K F,g A A,g J A,v0,c G I,d S B,e D L,t5,f D T,i F L,g K J,i1]),
  ([N J L M,F8,A6,D3,D7,D4,O2,A4,G0,A5,R7,K1,K6,E1,N B F I],[a0,a2,a6,a5,a4,a1,a3,d O L,c L O,g7,e E I,b L D,b4,b M Q,b L E,b5,b9,b7,u3,h8,c3,i G I,c R F,t9,l3,u2,g I E,v0,i E R,i G B,c O F]), ([F2,D3,D4,A6,D7,A4,A5],[a0,a7,a9,a2,a6,a5,a4,a3,b F A,c J K,c Q B,d F I,i F R,b L D,d4,f8,b4,t8,b E T,f B T,b L E,b5,c L O,c2,d6,c5,b9,h E L,c4,b7,c L F,f D F,f D G,w6,d F L,i G F,a B O,i G G,e A R,i G J,e Q D,i G D,z7,v0,e D L,u2]),
  ([B0,S5,A4,E6,A5,B3],[a0,a7,a9,a2,a6,a4,a1,a3,a F K,a M R,a G T,d4,b1,b4,a M O,f7,b5,g K D,b9,b7,c1,w2,b6,e F G,f I L,f I O,c E F,y6,g K G]), ([M5,F8,E6,E9,S5,D1],[a0,a9,a2,a6,a4,a1,a3,y6,c F I,b1,b4,f Q S,b5,f7,b9,g K G,b7,b6,c1]),
  ([F8,S4,S5,D1,S3,E9,E6,V3],[a0,a7,a9,a2,a6,a4,a1,a3,i G M,d4,b1,b4,f G O,f I O,b5,x8,c O S,c5,b9,c4,b7,m7,c1,h M A,b6,n5,g K G]), ([K6,Q3,A5,S3,E9,E6,V3],[a0,a9,a2,a6,a4,a1,a3,f G O,f I O,q2,b1,i6,c Q E,x8,c B T,g K E,c1,j9]),
  ([F5,F3,D3,E6,A5,Q5,D7,A6,J7,A4,S5],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,a M R,e M J,d4,f8,b4,v0,o2,h K D,j6,e F G,e O E,e R A,b5,c A O,b E D,g4,f I R,c5,b9,h D D,e M G,c4,d K F,f D F,g I B,c Q S,i G O,c E F,m6,h E L,d6,h O R,i D S,c M I,i G Q,c F I,f Q S,d T B,q6,g K E,g M L,d F R]), ([M5,F7,A6,J7,E6,D7,S5,D1],[a0,a2,a6,a4,a3,y6,c F I,b4,f Q S,b5,e Q S,h E L,i D S,d6]),
  ([S5,E6,A5,Q5,A6,D7,J7,D3,A4,B3],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a M R,i G L,f8,b4,v0,i G R,t9,b5,h E J,c5,b9,d L I,c4,b7,c B F,i D L,u3,h D D,w2,c3,d K E,g K D,e L T,x8,f7,e R I,i G S,e A B,c O S,t0,d6,f B T,i D S,e O D,e Q S,c Q Q,f G O]), ([J6,K6,Q2,L5,A6],[a0,a7,a9,a2,a6,a4,a1,b1,b4,x8,b5,f F B,c5,d G E,c4,e R I])
]
private def rsD3 : List (List Lit × List Cid) := [
  ([K6,D3,Q2,A5,E6,A6],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,d4,g I A,b1,b4,e Q K,b5,i I A,c5,b9,g K D,c4,b7,f D F,u3,w2,e F G,f I Q,f I R,d G Q,a A S,e Q L,h S I,f0,d S M]), ([P G J L,F5,D3,Q9],[a9,a6,a5,b1,e Q L,h S I,o9,e D R]),
  ([A1,O2,E6,K3,D5,V2,A4],[a0,a7,a2,a6,a4,i F Q,z6,d4,b4,g Q I,b5,m7,c5,c4]), ([K2,F3,A6,I7,E5,D3,E6,D5,A4,Y5,D1,D7,K9,J7,N G I O],[a9,a2,a6,a4,a1,f8,b4,h S M,b5,c2,h E L,h L M,c L F,y8,c L S,f G I,i8,i I E,q6,g M J,g Q D,h T J,d I J]),
  ([F3,E5,D3,X1,B7,Q5,D7,A6,D1,I7,E6,D5,A4,Y5,K9,J7,N G I O],[a9,a2,a4,a1,a I A,a F M,i I F,b O R,f8,h O Q,i G T,d E O,d6,g K E,c B S,c B T,h O R,i D S,u3,c J M,h K M,b6,f G I,d I B,i8,g B T]), ([B7,Q2,A6,D7,D3,A4,Q5,E6,J7,A5],[a0,a7,b2,a9,a2,a6,a4,a1,a3,c L L,a M R,g K D,i I B,d4,g K M,g I A,f8,b4,e O A,a M O,g K I,b5,b E B,c F S,h E J,c5,b9,e M G,a J O,d L I,c4,b7,c B F,f D F,u3,w2,j9,b6,e F G,e L L,i I D,g K E,b R F,d G Q,d K D,l4,d F R,i F M,b R K,b F Q,g I B,e K G,d E R,i I G,a I B,f I L,c E F,z6,g K G,i E T,d I B]),
  ([P D I J,O9,A6,D7],[a0,b2,a5,a3,e R B,b Q D,e Q S,b S J,i D S,u0]), ([D3,D4,D7,A4,Q5,A5,A6],[a0,a7,a9,a2,a6,a5,a4,a1,i F R,i G K,b L D,f8,b4,b L E,h D F,b5,g G S,h E J,c5,i G T,d L I,c4,i I B,i I I,i I J,f7,e R I,f Q S,f Q T,l4,m5,h E B,f B T,q2]),
  ([P G I L,S3,A2,M2,A6,P E J Q,P D G O],[b2,a9,a6,a1,b1,e L G,e Q K,g F O,c M M,h T Q,d T A]), ([S3,V6,A2,M2,A6,A7,P E J Q,P G J Q,F9,R7,M8,P D G O],[a9,a6,a5,a1,i I L,b1,y0,f F D,i1,h L F,e L B,t9,g F L,l3,h R S,d S L]),
  ([F7,E9,A4,D4,L1,A6],[a0,a7,b2,a9,a2,a6,a5,a4,a1,y3,c M S,b L D,b1,b4,i B R,b L E,b5,x6,d L I,n7,c5,b O E,c4,i D D,x0,x8,g L I,g L R,g M F,e O J,h F D,w7,q8,b I J,h E A,h E D,h E F,d I O,c J K,c Q B,v0,i I M,c F S,f F A,i I A,g2,e T J,h K J,d E L,d T T]), ([B7,L1,A5,A6,D4,A4],[a0,a7,a9,a2,a6,a4,a1,a3,d4,b4,d7,b5,g9,c5,b9,c4,b7,i D D,u3,j9,g K E,b E T,c L O,g O O,x6,i B R,b S J,b S K,d D S,d F I,i D O,g K D,i B Q,w2]),
  ([D4,A4,A6,D7,A5,Q5],[a0,a7,b2,a9,a2,a6,a5,a4,a1,i I K,b L D,f8,b4,b Q D,i I Q,b5,x8,f7,c5,i I O,c4,g I E,g I F,i I J,e R I,a M F,t9,e Q K,d L I,n7,q8,y0,h L F,h E A,i1,c J K,f F D]), ([P D I J,O0,K4,Q1,A6,U2],[a0,a7,a9,a2,a6,a5,a1,b A T,b S K,e Q R,g K A,b1,g3,e R B,c4,e D M,b K B,n7,e Q F,e R I,h M J,h L F,c I I,t9]),
  ([J6,P E J Q,A6,O0,A4,B4,K4,E9],[a0,a7,a9,a2,a6,a5,a4,a1,t4,c L K,f A S,b1,b4,g3,d6,x8,f7,g L R,b5,a D O,y3,e Q I,c5,h M K,c4,e O I,e R I,b I I,h E F,t0,d I O,c I D,t9,l3,g O D,d S L,h R S]), ([F9,O0,A4,B4,P E J Q,B7],[h E F,g O O,c L O])
]
private def rsD4 : List (List Lit × List Cid) := [
  ([N J Q R,A4,A5,A6,K4],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b O A,d E F,x6,n7,b1,b4,g3,h K F,b Q M,b Q Q,b5,b K B,b K K,h L M,c5,b9,c4,b7,e T R,f B B,u3,b R D,b B K,b J A,h M B,e M M,i I S,h A O,w7,q8,i I T,g K J,i J A,f A M,i D D,e M G,j3,h A L,v0,c L O,g J A,g Q E,e D L,e I Q,f D T,c E L,c F S,q6,f S K]), ([S3,Q9,D3,E9,F7,U5,B7,G7,N A D F],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a I L,j0,f S K,f G L,b1,b4,f0,y6,b5,f Q T,c5,b9,c4,b7,m7,c1,d G Q,h8,e Q L]),
  ([B3,D9,B5,J2,L4,D3,E9,B7,G7,E1,O1],[a0,a7,a9,a2,a6,a5,a4,a1,a3,c J J,a R M,l1,e D L,e I Q,d4,g K I,b1,b4,e3,a D I,c E L,b5,q6,c5,b9,c4,b7,m7,c1,b6,h A K,m6,i J D,c F S,c Q S,f D T,e O E,v0,c3,g K F]), ([O0,B5,A4,A7,D3,E9,B7,A6,A5,K4],[a0,a7,b2,a2,a6,a5,a4,b O D,f A S,i J B,b O A,g K L,b4,g3,b Q D,d6,h O O,h S A,b5,b K B,b J L,e M G,c5,a R S,h A L,b R Q,c4,c L O,h A K,f B B,i J E,c L F,l3,u2,i E M,d G Q]),
  ([O8,A4,A5,K4,D7,A6],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,i J B,d4,b4,g3,b Q D,i I J,b S Q,b5,b K B,b J L,f A F,i B R,c5,b9,c4,b7,e R I,f A M,u3,g K L,i J F,b6,a R S,m5,d M D,i D S,h K S,e M G,h A K,h A L,c L F,c L O,u2,i J E]), ([B3,B7,A4,I5,A0,A5,D7,A6],[a0,a7,a9,a2,a5,a1,a3,c E D,d4,f8,c D S,t8,t9,f D L,f D J,i I R,g3,g K L,i J B,i J G,b M G,g2,g O L,t0,h L I,d G D,d6,m5,h R L,i D O,i D S,h K S,e M G,b T O,i B Q,i B R,i D I,c3,b L M,e M R,c M G,c E F,d S B]),
  ([L9,N D I K,A6,D7,N A F I],[a0,a3,c K D,b S J,f A A,d D S,i D S]), ([L3,N A F I,D7,A6,A7,E5,D3,F9,A4],[a0,a9,a2,a4,a1,a3,a G E,c E F,c L F,f8,c K G,q6,f I D,e K K,e3,h E E,d6,f B T,i D S,c O I,g L S]),
  ([B7,A4,A5,A6,D7,I5,A0],[a0,a7,b2,a9,a2,a5,a1,a3,c E D,i J I,g K M,f8,c D S,b Q D,t8,d7,f D I,f D J,g9,i I R,g3,i J B,i J G,b J L,i D L,x0,e7,e T J,a I A,e F A,d D E,i J J,f A F,i B O,i B R,b M I,i J K,b M Q,u2,m5,d G R,f A S,c2,i E Q,i E R,f F J,g M M,f0]), ([O0,F9,Q6,A7,D3,A4,E9,A5,K4,A6],[a2,a4,b O D,f A S,i J B,c2,h O O,i G E]),
  ([A4,A5,D7,A6,I5,A0],[a0,a9,a5,a1,a3,i J L,f8,t8,x8,f7,g L R,g M R,f D J,i I R,i J B,i J G,i I J,y3,c I T,f A F,i B R,i J M,d M D,i D S,h K S,g7,e M G,b M Q,g2,d S L,t9,l3]), ([L0,A5,A3,D7,A6],[a0,a9,a2,a5,a1,a3,f8,d O K,b Q Q,m5,c A L,i D O,i D S,n6,d O S,e L K,f A A,u3,f R O,f R Q,b6,d F I,c T K,h K S,e F R,h A K,e L B,h R R,f R F,e G K,d A D,h B L]),
  ([D2,E4,V8,D7,A6,A3,O0,A7],[a0,a7,a9,a2,a6,a4,a1,a3,f B T,f8,b4,b L S,c2,d6,e F A,e L B,h B K,b5,b L J,b L R,c G D,c5,b9,e A S,b J B,c4,b7,g B A,f A M,f B D,c T Q,h E D,h E E,f F I,n7,a O O,i D L,n9,h B I,f R G,d D K]), ([E4,K4,E1,A3,A7,V8,D3,A6,D9,O0,D7,G2],[a0,a7,a9,a2,a6,a4,a1,a3,f A S,i J R,u2,b O A,f8,b4,d6,e7,j3,b5,c5,b9,b R Q,c4,b7,h A K,e L R,f B B,u3,m6,g D D,c3,h B M,d A G,f G E,f R F,e A R]),
  ([B5,U2,D3,E1,F8,A3,K1,A6,G2,Y4,O0,K4],[a0,a7,a2,a6,a5,a4,e7,g I T,g J A,g J F,b4,g3,b G J,c I D,b5,b K B,c5,c4,e F J,e L R,f L M,g D A,f E F,f D R,w3,e A R,f T R]), ([K4,D3,A6,A3,E1,G2,O0,A7,V8,D9,D7],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,i J S,b O A,f8,b4,g3,b Q D,b G G,n3,b5,b K B,b J L,b G F,c5,b9,e T J,c4,b7,f B B,u3,d G Q,e T K,d E D,h8,i J T,e L B,f A M,f Q M,d G E])
]
private def rsD5 : List (List Lit × List Cid) := [
  ([D2,V8,A5,A3,D7,A6,A7],[a0,a7,b2,a9,a2,a6,a5,a4,a1,i J Q,f8,b4,i J R,e L B,h K J,b5,n3,b D Q,c5,f Q M,d E L,c4,e T J,f A M,d G E]), ([N B F I,F8,A3,D3,A5,N D J K,B5,U2],[b2,a4,f Q M,f T R,d G J,w3,d Q S,f E F,d E L,e E S]),
  ([F8,D3,A5,V2,L5,D4,E1,A3,B5,A7],[a0,a7,a2,a6,a5,a4,a1,a3,e M G,a F O,a G A,d4,g D E,b4,h A L,e I Q,a F S,f R Q,b5,i2,g J F,c5,b9,c4,b7,m7,c1,d B K,d G Q,i G D,d E D,h8,i K D,g B G,e A R,c I D,c G E,f D R,g A E,g D A,z8,i1,a R L,f E B,d D G,e B D]), ([D3,E1,A7,A3,A5,A6,D7],[a0,a7,a9,a2,a6,a5,a4,a1,a3,g7,a F O,e F R,i J Q,d4,f8,b4,b M Q,e I Q,b5,e G K,i2,c5,b9,i K A,i K B,c4,b7,e7,f D F,u3,e L R,f B J,d B K,i K E,n3,j3,c3,e L E,h B M,c G E,d A G,e A R,f R F]),
  ([E1,A7,A5,A3,A6,D7],[a0,a7,a9,a2,a6,a4,a1,a3,a F O,e F R,i J Q,i K F,f8,b4,d F A,o8,b5,i B R,b M A,c5,b9,d E F,e G F,c4,b7,i D D,u3,g2,d G A,e L B,i K B,e J A,c G D,d R A,e G K,e A S,h S D,g F M,g O I,w3]), ([L3,K9,D7,A6,A5,A3],[a0,a7,a9,a2,a6,a5,a4,a1,a3,a L T,i J Q,d4,f8,b4,d F G,t8,z8,b S K,f B T,b5,d Q T,q2,d6,h L L,c5,b9,e G D,h L M,n7,c4,b7,a S D,b D L,e L M,i D L,f D F,f D G,u3,a S A,m6,f R O,h K L,n9,f E R,w6,d D K,i8,h K T,g B M,c3]),
  ([F9,F1,A6,K9,D7,A5,A3],[a9,a2,a5,a4,a1,a F O,i K I,f8,c R G,d F G,e G Q,a G R,f Q O,f7,e L G,g O M,y0,d I J,e F L,h O K,b D G,i1,b K I,h K L,d F O,i D L]), ([N J L M,D3,A5,A3,K9,A6,D7],[a0,a7,a2,a6,a5,a4,a1,a3,d O L,i J Q,i K I,b4,d B F,d F G,b S O,b5,a M F,f Q O,c5,b9,x2,c4,b7,h E M,f D G,u3,h8,w2,c3,e G O,d G R,i K J,e L R,g B F,g B G,d I F,c I D,h K O,z9,i1,e B J,f E B,z4,e B D]),
  ([F5,K9,A3,A5],[a0,a7,a9,a2,a6,a4,d4,b1,b4,e L L,h K T,b5,f R O,c5,w6,c4,m7]), ([K9,A5,D7,A6,A3],[a0,a7,a9,a2,a6,a4,a1,a F O,i K L,f8,b4,c R G,i K K,b5,a G R,h R M,c5,f7,d G D,c4,g O L,i D D]),
  ([A5,D7,A6,I5,A0],[a0,a7,b2,a9,a2,a5,a1,a3,i J O,d4,f8,c D S,b Q D,i J Q,v8,f B R,b S K,i K G,c B M,b L I,e L A,f A F,h J T,h M K,c4,n7,e T J,e G I,f A M,h B K,d G E,h E D,f Q M,n3]), ([A1,O7,F9,F3,E9],[a9,a6,a1,c E Q,y3,b1,g O R,f7]),
  ([A2,P K M O,L0,A3,P L M T,F9,E0],[a0,a9,a6,a1,a3,d R F,b1,e S O,c T Q,e E O,h J Q,f G T,d R O,c O I,g L J]), ([D3,G5,F5,A1,E1,B1,A3,A9],[a0,a7,a9,a2,a6,a4,a1,b E R,e K B,d4,b1,b4,b E O,j6,e R A,e R T,e S Q,b5,x2,d8,c5,g G R,c4,c E L,m7,e I Q,a S G,g J E,d B K,n9,e S E,f R B]),
  ([B2,F3,K9,N B D J,Q7,B4],[a7,a4,g I M,g I S,t5,c O J,h O L]), ([K3,E0,D3,F0,N B E J,I4,J2],[m3,c L S,f G B,l0,e A G])
]
private def rsD6 : List (List Lit × List Cid) := [
  ([B6,L1],[a9,a6,a1,b T O,b1,b T Q,o8]), ([E1,U2,D3,B5,S6,A1,P G J L,Y4,B0,J7],[a0,a7,a9,a2,a6,a5,a4,a1,a3,e I Q,b E O,b1,b4,g J A,g J F,b E R,b5,w3,j3,h A L,b9,f T R,n3,c I D,b7,e A R,g I T,c1,f D R,d I F,e K T]),
  ([B8,P B G I,D3,J3,A5,A3],[a4,e B J,f E B,d J R,e B D]), ([F3,Y6,A1,A3],[c E Q,a F J,a O A,f R T]),
  ([F5,A2,A3,J7],[a0,a7,a9,a2,a6,a4,d4,b1,b4,e F G,h D I,b5,f I K,c5,d A G,c4,m7]), ([A2,Q7,D4,A3,B8,F8,I3],[a9,a6,a1,d Q S,d R B,f F M,b1,h4,e F E,h A M]),
  ([E3,E9,N I M Q,O7,A1,A0,J0,O1],[a0,a7,a9,a2,a6,b0,a1,y3,i A B,b1,c4,o8,e K K,e8,f Q L,c E Q,i K Q,g Q B,h J E,g E B,e K Q]), ([P E O R,P G I M,L5,U2,A1,A0],[a7,a9,a6,b0,a8,a5,b Q F,b B J,b1,e K Q,e O K,d L T,g L G,e8,t7,g E J,b A K,g A B,w3]),
  ([V1,N I M Q,L5,D3,B8,A3,U2,A1,B2,F6,A0,Q7],[a0,a7,a9,a2,a6,d J M,d A L,b3,y0,c T S,h K A,i A B,b1,i L K,c4,e8,h J B,h J E,c I A,g I M,g I S,z7,w3,f T J,g A B,e A F,i L E,f D Q,h4,e K F,h A M]), ([B4,D4,P E I M,O1,P G J L,A1,Q7,B2,B8],[a9,a6,a5,a1,c T O,g I M,b D E,g6,b1,c E O,z7,b D B,z8,e8,a O K,f E T,f Q L,n3,i8,e A F,g B S,f D Q]),
  ([G4,N I M Q,D7,A0,P G J L,A1,K2,B8,O7,E9,O1,Q7,B2,F6],[a0,a7,a9,a2,a6,a5,a4,a1,a3,y3,c T S,h J B,f4,i A B,f8,b4,t8,c4,f7,b J F,o4,h F B,g3,i L M,e K K,h J E,i L J,g O T,z8,n9,h I K,f R E,d D K,d D M,e R Q,i D M]), ([E3,A1,F5,J0,F0],[a0,a7,a9,a2,a6,b0,a5,a4,a1,d4,b1,b4,e K K,q8,e R A,e S Q,b5,y3,c I A,l0,g G R,c5,f7,c E Q,c7,c4,c9,m7,q2,g O R,g Q J,h J E,g L K,e D G]),
  ([Y0,A1,F0,F5],[a0,a7,b2,a9,a2,a6,a5,a4,d4,b1,b4,c7,j6,d9,b5,c9,u7,c5,c2,q2,u9,c4,m7,d K D,e L I,e Q L,e S L,h S I,c G I,b A L,n3,b A K,w3,e J L,g Q I,g Q J,z6,c E Q,e G M,f R K,e B B,e B D,d G G,f1]), ([O7,A3,M2,I5,I3,R8,R9],[a0,a2,a6,a4,b O B,z3,i A A,c9,h E K,e G T,u9,x2,h E G,f1,c A B]),
  ([L1,A0,N E I M,U6,K3,F5],[a0,a7,a9,a4,d4,j6,i B Q,u7,i D Q,f1,d K L,h F T]), ([A0,K3,U6,A3,I3,F5],[a0,a7,a9,a6,a4,a3,d4,b1,i6,f D D,d9,o5,e G T,i L T,x2,h D E,h G K,v2,d K L])
]
private def rsD7 : List (List Lit × List Cid) := [
  ([A1,J0,M2,R9,F5,B8,E6,F0],[a0,a7,a9,a2,a6,a4,a3,i L Q,i L R,d4,d L I,b1,z3,i A Q,h B A,b D I,j6,e O O,e L L,e R A,f D B,b9,g G R,d8,u7,f R R,g I B,h A S,c E S,c E E,j4,f R Q,i L F,i L S,q2,c9,n6,c K B,c T K,f G A,f G R,i M A,e J L,d L R,d Q I,g S J,g S Q,i B J,e E A,e I B,d Q J,h D E]), ([A3,I3,A2,F5],[d R F,i L G]),
  ([U4,A2,F5,B8,J0,R9],[a0,a7,a9,a2,a6,a5,a4,a1,d4,d L R,u9,b1,i A Q,j6,c9,e R A,e S Q,d Q I,d8,b Q Q,c7,n6,g G R,g I B,q8,i M D,h A S,c L D,c R D,h G I,f Q Q,f R A,a Q R,e O E,a Q Q,h G T,d T F,i B J]), ([L1,P D G K,K3,W3,A0,F5],[a0,a7,a9,a4,d4,j6,i B Q,u7,i D Q,f1,d K L,g S D]),
  ([L0,K3,A0,A2,F5],[a0,a7,a9,a6,a5,a4,a3,d4,b1,b Q Q,d D I,c7,c A M,e F G,e R A,f D D,d9,n6,j4,f I M,c R D,c M Q,f R A,d T D,i M F,q6,g M O,g S L,v2,d K L]), ([B1,A4,F5,R3,A0,O7,B8],[a0,a7,a9,a2,a6,a8,a4,a1,a3,e R O,d4,b1,b4,t8,e1,j6,e R A,e S Q,d9,b5,c A O,d8,u7,g I B,w7,c5,e R Q,f D J,c K T,q8,c4,d D L,h E K,h A S,m7,h E Q,e O E,a O L,f Q Q,c L F,c G A,f G J,e D B,e D E,i L T]),
  ([A4,A2,E6,F5,R3,A0,B8],[a0,a7,b2,a9,a2,a6,a5,a4,a1,d4,b1,b4,j6,e S Q,b5,d8,w7,c5,q8,c4,h A S,m7,i M G,c9,q2,i M I,d K D,e Q L,e S L,h S I,f0,b G G,d S M,b G F,g I A,c L O,c K T,e O E,h E Q]), ([J0,B8,E6,R3,F5,R9,M2,F0],[a0,a7,a9,a2,a6,a5,a4,i M B,d4,b1,z3,i M E,e F G,e S Q,c5,i M J,c4,f I K,i M D,m7,g G R,d A G,d K D,h B R,e S L,w4,n3]),
  ([A2,A3,A0,S4,B8,P E M O],[a0,a7,a9,a2,a6,a4,a1,a3,d Q S,d R K,b O A,d4,h K D,b1,b4,c T A,b5,c5,b9,c4,b7,m7,c1,b O O,c R J,d B K,w2,b6,b L K,e F G,e S Q,j6,h9,f I L,u7,i M K,c L S,h A S,h M A,e E O,d6,f G T,c9,c O M,c O I,g L K,d R O,h J Q,h J S,i D Q,g R F,d L E]), ([B2,A0,B8,S4],[a0,a7,a9,a2,a6,a4,a1,a3,d4,h K D,b1,b4,d A B,o8,b5,b I G,e8,c5,b9,b J E,c4,b7,m7,c1,b O O,c R J,d B K,w6,w2,b6,b L K,e R A,e S Q,j6,h9,a Q B,w7,u7,i M K,d A G,i M L,e K L,c E L,l0,e K K,h A S,m3,i L A,f G B,f1,e A F,c T T]),
  ([L1,N E I M,B8,J2,X6,A0,F5],[a0,a7,a4,d4,j6,i B Q,d O E,h T I,f1,d A S,h F O]), ([A0,B8,S4],[a0,a7,a9,a2,a6,a8,a4,a1,a3,i M M,d4,h K D,b1,b4,o2,t8,e O A,o8,q8,b5,c A O,e8,c5,b9,c4,b7,m7,c1,b O O,c R J,d B K,w6,w2,b6,b L K,e L L,f D D,j6,h A S,h9,u7,i M K,f D J,a M A,a R T,a S D,m3,c L S,d A O,a M D,e R Q,f R S,l0,a D J,a F Q,h S R,h S S,h S T,e D B,d B S,d A Q,d A R,i L S,e R R,l4,i M O,e A G,h B S,h G D,h T K,d A S]),
  ([B8,S4],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,i M Q,b O A,d4,b1,i6,v9,d O J,u9,l5,d Q R,d Q L,c9,m7,c1,b O E,b Q Q,c R I,y5,d F I,w2,b6,q9,n6,e S Q,f D E,i M K,d A O,h A S,e E O,e K K,f I A,f I B,c F Q,c G G,c I G,h I L,h Q F,e A K,g E I]), ([E3,J2,S4,K8,M6],[a0,a7,a9,a2,a6,a4,a1,a3,i M R,d4,c D L,b1,b4,b G T,b L G,c D M,e E O,e K K,q8,b5,b F E,m7,b9,b E K,b O O,d B K,b7,a E S,a M J,q9,e T B,c J G,z2,w2,h M R,e S Q,j6,h J K,f I B,l0,h Q F,c I Q,c E L,g L F,d R M]),
  ([E7,B4,Q3,M6,S4,K8],[a0,a7,a2,a4,c T A,i M R,b O A,d4,f B O,h B A,h K D,q2,c G M,c S Q,b E B,c9,h O K,h Q A,h Q E,y5,b E R,i B J,i2,b E O,e D K,e D D,o6,g I O]), ([X5,A5,M6,S4,K8],[a0,a7,a2,a4,h Q A,d4,c D L,h O K,e S R,i B J,c D M,e M F,m7,b E B,w6])
]
private def rsD8 : List (List Lit × List Cid) := [
  ([J2,I0,W4,M6,S4,K8,Q3],[a0,a7,a9,a2,a6,a4,a1,a3,i M S,b O A,d4,h K D,q2,b1,i6,i M T,c9,c B T,i O A,c K I,c R I,y5,d F I,c1,a S F,c I G,c L T,a K S,w2,b6,a S E,a E D,e F G,e L L,e E B,f I L,f G G,f R O,c F B,i8,c E K,g B O,g D B,g S O,g R M,c G B,i B J,h O J,e A Q]), ([U4,S4],[a0,a7,a9,a2,a6,a5,a4,a1,i M R,b O A,d4,d J J,v9,u9,d Q R,b1,i A Q,c9,c1,d Q I,b O E,b Q Q,d F I,w2,b6,b O B,n6,e R A,d E O,i O B,a M B,g K K,a M E,x8,i O A,f G Q,c J G]),
  ([L1,W3,D1,J0,X6,A0,F5],[a0,a7,a4,d4,j6,i B Q,d O E,h T I,f1,d E S,g R S]), ([J0,A4,D1,I7,F5,E6,A0,D5,V2,S6],[a0,a7,a9,a2,a6,a4,a1,a3,a M B,b D G,d4,b1,t8,e M Q,j6,e O Q,e R A,f D D,d9,d8,u7,b Q T,f Q S,f D J,f7,g K K,d E O,h S R,c2,i I E,d T D,i O E,q6,g M J,g S F,h T K,d E S]),
  ([L7,A9,F5,A0,D1,F0,P A F J,I7,E6,S6,P J M O],[a0,a7,a9,a2,a6,a4,a1,a3,b E A,c J G,c O T,c S Q,b K T,d4,b1,t8,i6,b D S,e E J,d L Q,j6,e F G,e L L,f D D,q7,c D A,d8,u7,f I O,f G I,f R O,f D J,i K O,c F O,i8,g B T,i O F,d I B,a S F,c L T,a S E,f I L,z6,c E K,c F B,g O B,g B O,c2,h S R,d A O,h Q B,d D Q,g R M,i D Q,v2,h J L,i B Q,h K M,g7]), ([A4,Q3,A0,D3,F0,E6,D1,Q8,X5,F5,P J M O],[a0,a7,a9,a2,a6,a4,a1,a3,z2,d4,q2,b1,t8,i6,a M L,e M L,j6,c9,e F G,e R A,f D D,c B S,e O E,g4,d8,u7,c A K,f D J,b J A,c Q S,h Q D,b I R,i G Q,d I J,c F I,b G M,f Q S,f7,g K E,g K G,d F R,c E F,q6,f I L,c M I,g M L,g S I,v2,d F T]),
  ([D5,J3,F5,R8,E6],[a0,a7,a9,a2,a6,a4,a1,a J Q,d4,b1,b4,j6,e K L,e L L,b5,g4,c5,g B R,c4,i8,m7,f G F,d A G]), ([B0,R8,D7,A0,K6,D3,I4,F0],[a0,a9,a2,a6,a4,a1,a3,l0,f8,b4,a D B,e A G,b5,i8,h G G,b9,b7,c1,j9,g B L,h1,i5,h D A,v2]),
  ([Q8,D3,F5,J2,A0,F0,D1,E6,X5,P J M O,R9],[a0,a7,a9,a2,a6,a4,a1,d4,d6,b1,j6,c9,e L L,e S Q,f D D,g4,b O B,c A K,i O I,f R O,c G M,c T D,i O J,c F I,i O K,c E L,c M I,i L G,i M D,b I O,g I O,b I M,e E O,d R O,f G T,g L K,c O M]), ([K2,J2,S4],[a0,a7,a9,a2,a6,a5,a4,a1,a3,i M R,d4,b1,b4,z8,b5,c5,b9,c4,b7,m7,c1,d B K,w6,h L T,h M A,w2,n6,m3,c L S,c O S,c S O,e F G,e L L,c9,f I L,f G G,f R O,c2,i8,i I E]),
  ([E7,D5,F5,E6,Q3,D1],[c T D,c G M,i O J]), ([D5,U3,Q3,F0,N K R S,E6,F5,D1,I0,A9],[a0,a7,a9,a6,a1,i O O,d4,b1,i A L,e F G,e L L,e R A,d9,g4,d8,f R O,f Q S,e J S,f7,h O A,g K E,d I E,d F T,g K G,c E F,d T D,f I L,g S A,c M I]),
  ([A5,K6,E6,F5,Q3],[a0,a7,a9,a2,a6,a4,a M R,d4,q2,b1,c9,e F G,e O E,e R A,c A K,i G Q,c Q S]), ([F3,A3,A0,F6,F5,L0,Q3,J2],[a0,a7,a9,a6,a4,a1,c M I,c E L,d4,c A K,b1,i L G,i M D,j6,e S Q,d9,g4,u7,b I K,g I O,d R K,e E O,f G T,c O I,c O M,g R F,g L K,h J S,d R O]),
  ([J2,S4],[a0,a7,a9,a2,a6,a8,a4,a1,a3,i M R,i O D,i O M,b O A,d4,h K D,b1,o2,i A Q,i6,d A O,d6,o8,c A O,c B Q,c B S,c B T,c9,e8,b R O,b R R,c1,b O E,c K I,y5,d F I,d A Q,d A R,w2,j9,b O B,b E D,e S Q,j6,i O G,u7,i O L,i B Q,f1,i D Q,d L E,i O Q,c F I,c Q E,i O R,z2,i O S,l0,a D B,e A F,i8,h F R,g B L,i5]), ([S4],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,i M R,i O D,i O T,d4,b1,b4,o2,t8,i1,a M B,b5,a R S,e O L,a M E,c5,b9,a M L,c4,b7,m7,o4,c1,b R F,w6,d G Q,w2,b6,b R E,b R K,e F G,e L L,e O E,e R A,d E Q,d E R,f R O,c Q S,i G O,n4,f Q T,i O F,f7,i8,g K K,f G I,y8])
]
private def rsD9 : List (List Lit × List Cid) := [
  ([J6,S5,A4,F5,B5,D5,O9,P F J Q,A0],[a0,a7,a9,a2,a6,a5,a4,a1,c6,a S M,a J F,h M S,d4,b1,b4,v0,i A Q,b B E,a S Q,z2,e R J,j6,x8,e Q D,d9,b5,e S L,a S R,a M F,d M S,u7,a E B,c5,d M L,a D O,e Q G,x4,c4,h O E,h Q O,e J S,h A K,h A L,y6,c I D,f G L,e O E,c Q S]), ([D9,B3,K4,A0,J2,B7,O1,F5,S0,A4,S5],[a0,a7,a9,a2,a6,b0,a4,a1,c6,d4,g K L,g K M,b1,b4,d F G,j6,t9,d9,b5,l1,d8,u7,h A L,c5,e Q J,h A K,c L O,c4,y6,e O E,i J E,h R G,f1,c Q S,q5,f G L,e D J]),
  ([F3,A0,O9,D5,J2,O1,F5,A4,N G L Q,E4],[a0,a7,a9,a6,a4,a1,c6,d4,b1,j6,e Q D,f A E,h K T,d9,u7,t5,c M G,f Q R,l3,c Q L,t9,i Q B,i Q D,e J S,e K B,h O F,f1]), ([A9,A0,A4,B0,F5,D5],[a0,a7,a9,a2,a6,a4,c6,f Q G,d4,b1,b4,b O J,a M I,j6,e F B,h K T,d9,b5,b O I,u7,d S B,e I Q,e I L,c5,e J A,c E I,z6,i B Q,f1,c4,e O E,g J T,i D Q,h O E,h O G,l9,d I T,g O G,h O D,i D E,c2,c K I,e4]),
  ([L3,A0,B0,F5,D9,A4],[a0,a7,a9,a2,a6,a5,a4,a1,c6,c E F,c L F,d4,b1,b4,b O J,j6,e S Q,f A E,h L E,b5,b O I,d8,u7,w7,d S G,c5,h A K,q8,c4,b L O,e F A,m7,f A Q,f I D,c O M,e E B,g L T,d S J,d S L,h R E,h R R,h S E,h E E,i D Q,d6,i9,d1,g R K,c J D]), ([A0,E4,F5,A4,D5,O9,J2,O1,N G L Q],[a0,a7,a9,a6,a4,c6,i Q E,d4,b1,i Q F,j6,f A E,h K T,d9,i Q G,u7,u2,e I L,e I Q,q5,f1]),
  ([B3,D9,W4,E4,A4,M6,Q8,F5],[a0,a7,a9,a6,a4,a1,c6,d4,b1,d F G,j6,t9,e Q D,d8,h A K,c J Q,n5,f G M,f Q R,e D K,d S B,i B J,c E K,f F T,g S O,e J L]), ([D9,M6,F5,K8,A4,E4,W4,Q8],[a0,a7,a9,a2,a6,a4,a1,i Q J,d4,c D L,b1,j6,c D M,e S Q,f A E,d8,m7,w7,l3,u2,q8,c E F,c L F,c L I,h A K,h F M,e F A,h R K,f I D,d S K,c O M,g L T]),
  ([B0,E4,F5,Q8,W4,N J L R,A4,B5,B3],[a9,a6,c6,c A S,b1,b O J,d8,h K T,b O I,d S B,e J A,c E F,c E K,g J S,g S O,c J Q,e J L,f F T]), ([D1,A4,F5,D5],[a0,a7,b2,a9,a2,a6,a5,a4,c6,d4,d E L,b1,b4,i1,i A Q,b O J,j6,e Q D,e S Q,j8,h K T,b5,e T K,b O I,d8,a R S,w7,c5,e K E,c4,m7,b R F,d G Q,b R E,n7,i Q I,d J J,v9,d Q I,u9,c9,n6,i Q K,a M I,b E J,e A A,e K A,g D L,i B I,i B J,d Q F,i Q L,c D R,c E L,f Q R,d T O,a D A,c F O,c G J,h F E,f S G,h A D]),
  ([A4,D5,F5],[a0,a7,a9,a2,a6,a5,a4,c6,i Q M,d4,b1,b4,b O J,e K D,x5,j6,z0,e Q D,h K K,b5,b O I,b D F,a M A,u7,c A O,e J R,c5,m5,h A I,h B F,c4,c9,g3,b R J,c2,u9,z7,t5,e J Q,h T R,e D M,d R T,h M M,z6,g O G]), ([B3,A0,E1,A3,I5,U8,B0],[a0,a7,a9,a2,a6,a1,e I M,e I Q,c D S,b1,c5,f1,c D T,o8,c4,c A D,e8,e I L,d F D,h O G,e F R,c T E]),
  ([A9,A0,I5,G2,E1,D5],[a9,a6,a1,e K B,b1,f1,o8,d B D,e8,e J S]), ([I1,L3,A3,D9,F5,A0],[a0,a7,a9,a2,a6,a4,c6,d4,b1,b4,d F G,b O J,j6,e L E,f A E,b5,b O I,d8,u7,c5,f A Q,f1,c4,b L O,h B B,m7,h A K,d A G,m6,f R F,f G E,e A R]),
  ([L4,L3,N B F J,D9,P F I M,A3,A7],[a0,a9,a2,a6,a4,a1,a3,f R F,b1,b4,o8,e L B,b5,e8,b9,e A O,b7,f G E,c1,m6,b6,h A K]), ([A0,A1,D5,F5],[a0,a7,a9,a2,a6,a5,a4,c6,i Q O,d4,b1,b4,b O J,a F J,j6,e L E,f A E,h K K,h K T,h L E,d9,b5,b O I,u7,c5,e K E,c4,i Q Q,m7,i Q R,c J I,c S R,e F O,e G G,i1,e T K,b R F,d D J,d G Q,n7,f R M,i Q S,d B D,i Q T,d A G,e E Q,e K L,h B M,e G K,h R T,h S E,i D Q,h F I,i9,c F T,h F G,a B O,c J T,e A O,d1,f R G,d6,n9,g O A])
]
private def rsD10 : List (List Lit × List Cid) := [
  ([D9,M6,A3,K8,F5,A1,G5,L3,U6],[a0,a7,a9,a2,a6,a4,a1,c6,d4,c D L,b1,b O J,j6,c D M,e L E,e R A,f A E,b O I,d8,m7,y3,c S R,h A K,f7,b L O,e L B,i Q T,f R G,d A G,c F B,h B M,g R R,e G J,h R K]), ([A1,D5,F5],[a0,a7,a9,a2,a6,a5,a4,c6,i Q O,i R A,d4,b1,i A Q,b O J,v9,u9,l5,j6,e L E,e Q D,h K T,d Q I,b O I,c9,m7,d8,e K E,b Q Q,d D I,m5,n6,f R M,c T K,i R B,e A A,e F R,a M M,g I I,d A G,c I S,e K L,f G D]),
  ([D5,F5],[a0,a7,a9,a2,a6,a4,c6,i Q O,i R D,d4,b1,b4,a B A,e F B,f A E,h K T,b5,f I G,e A A,c5,c S R,c4,d R A,m7,h B M,d A G]), ([U4,A2,A3,F5],[a0,a7,a9,a2,a6,a5,a4,a1,c6,i M D,i R E,d4,v9,u9,l5,b1,i A Q,b O J,j6,c9,m7,e F B,e S E,f A E,d Q I,b O I,d8,b Q Q,d D I,c7,c Q D,c Q A,n6,f I I,b K I,a M J,e R T,c M Q,h M R,g I I,g I R,e E K,h J K,f G S,d R M,c O M,g L K]),
  ([U2,P J L R,A2,A3,F5],[a0,a7,a9,a6,a4,i L G,i R F,d4,b1,j6,g L K,d9,u7,d R O,b I K,h J S,d R K,g R G]), ([P J L R,A2,A3,F5],[a0,a7,a9,a2,a6,a4,c6,i R E,i R F,i R G,d4,b1,b4,h O M,j6,e L E,e S E,f A E,d9,b5,u7,c Q A,c5,c4,m7,c O M,a I D,f G S,d S B,e E G,e E I,d B D,f1]),
  ([A2,A3,F5],[a0,a7,a9,a2,a6,a5,a4,a1,c6,i R E,i R F,i R I,d4,b1,b4,e S E,f A E,h K T,b5,c Q B,c Q D,c Q A,c5,g3,e R T,c4,b K B,x9,e T K,b R F,d M L,n7,h M S,i D E,e E I,h J O,f G S,d R O,c O M,g L K]), ([A3,F5],[a0,a7,a9,a2,a6,a5,a4,a1,c6,i R E,i R J,d4,b1,b4,i A Q,b O J,j6,e Q D,e S E,f A E,h K T,d9,b5,b O I,d8,u7,d Q E,c E O,c F K,c Q B,c Q D,c Q A,c5,a F L,e J A,g3,e R T,c4,b K B,m7,e T K,b R F,d D J,n7,f R B,i K S,n9,c F B,g I I,g J E,e I L,e I O,g D T,h O F,i B M,f1,e A L,v9,d Q I,g R I,h J I]),
  ([F5],[a0,a7,a9,a2,a6,b0,a5,a4,c6,i R E,i R K,d4,b1,b4,b O J,a F K,j6,e L E,e Q D,e S E,f A E,h K T,d9,b5,b O I,d8,u7,a J M,t5,c K S,c Q A,c5,g3,e M M,b E R,e B M,e M D,e M G,c4,b K B,c Q F,f T D,e M O,m7,e T K,h O G,c Q S,c R T,f1,e O E,u9,f G K,h Q R,c G J]), ([U8,P O S T,E4,M6,U9,A2,K8,E1,A9,P B G J],[a0,a9,a2,a6,a4,a1,a3,b8,b1,b4,b5,b9,b7,c1,d G A,c3,b A A,f T B,a T T,e A A,g D L,d T K,d T O,g A J,h A D,c F O,h F E]),
  ([A5,I1,A2,E1,A9,F3,K8,E4,P B G J,M6,Q8,I5,B1],[a9,a6,a1,b8,e M F,b1,b T K,i B L,d2,d O Q,e L T,f S F,i B M,i R M,e M M,h Q F,c L T,c O T,g K J,g D L,h A E,d T O]), ([I1,A2,K8,P A G J,M6,A4,I5,B1,E1,A9,F3,E4,P B G J,Q8],[a0,b2,a9,a2,a6,a4,a1,a3,b8,e S A,i R O,b J J,c D S,b1,b T K,b L S,z2,c D T,c1,c3,f S B,g A A,g6,a Q G,b I F,q8,e S T,e T D,h A E,b I E,w7,f Q I,e D F,e S O,f E M,d Q J,c G B,f J K,d T O,h Q F,g D Q]),
  ([E7,Q1,P D E O,A2,K8,P A G J,N B F G,J1,S7,B1,A4],[a0,a9,a2,a6,b0,a4,a1,a3,b8,a O D,z2,c L B,b1,b4,b F L,e Q E,b5,e D F,b9,b7,e O G,c3,g6,q8,c I A,f E M,e S O,c G B,f J K,d Q J,h I L,g D Q,h A B,d T O]), ([Q1,A2,M6,L0,K8,E1,A9,U3,O9,A4],[a9,a2,a6,a5,a1,a3,b8,b E R,b1,c K L,c R R,d D I,m5,c7,c A L,b O T,o8,e R T,d O S,b F O,e8,f9,h8,c3,f S B,g A A,g J D,a R K,d S B,f S F,b A A,e D M,e Q E,a T T,d T K,g A L,i R R,e M D,e M M,h O F,b F B,i R M,c I M,d F I,d Q J,o0]),
  ([D1,S5,L7,E1,A9],[b E A,c O T,b D S,e A A,c F O]), ([A2,A9,A4,E1,P F Q R,I5,K8,M6,L0,O9],[a9,a2,a6,a5,a4,a1,b8,c D S,b1,b Q Q,c K L,c R R,d D I,m5,c7,c D T,e R T,n6,c1,c3,f S B,g A A,g J D,d S B,i R Q,i R S,b L Q,h O B,c L T,g K J,b B E,e R G,b B D,d T K,g A J,g A L,i R T,c G B,e L T,g6,c L D,q8,h I A,f E M,e D F])
]
private def rsD11 : List (List Lit × List Cid) := [
  ([A9,E1,I5,A4,K8,P F Q R,M6,L0,O9],[a9,a2,a6,a5,a4,a1,b8,i S A,c D S,b1,c K L,m5,c7,a B B,c E E,c E F,c D T,e M F,c1,i B L,c3,e L T,g K F,c F I,f7,f E G,c J G,f K J,h Q F,e K E]), ([A1,Q1,E4,G2,A4],[a0,a9,a2,a6,a1,a3,c6,b8,c E M,c E F,b1,u2,e J A,b L F,f A B,g J R,b7,c3,f A K]),
  ([B0,D2,M6,S7,K8,B4,X7,A4,E4],[a9,a6,a1,b8,b E G,b1,e I K,d2,d G B,e J A,i S D,g J R,c L I,h F M,h I B,h R K,g L L,d S K]), ([D9,M6,K8,P A G J,P B G J,A4,E4,I5],[a0,a7,b2,a9,a2,a6,a4,a1,a3,b8,c K R,b F S,c D S,b1,c D T,c1,c3,f S B,j3,b L S,t9,f A I,f A L,b L R,e M M,i S D,h A O,w7,q8,f T M,i S E,l3,f Q J,f S F,f A A,e D M,d Q J,f E O,c F O,f J G,h F E,h I B,h A D,g D O,d T O]),
  ([B0,N B D G,E4,L7,J1,A4],[a0,a9,a2,a6,a4,a1,a3,b8,a G L,a G R,a F K,b1,b4,g F K,f7,b5,b D S,b9,c L I,b7,g K F,c1,c3]), ([N E G Q,I0,L7,A9,M8,P E G I,S5,A4],[a0,a9,a2,a6,a5,a4,a1,a3,b8,m1,b G E,c F O,b1,b K B,i6,q2,z5,f F A,c B T,q8,c O T,c1,g6,c3]),
  ([A2,B1,J1,L7,S7,K8,A9,A4,Q8,E4,I5,G5],[b2,a9,a2,a6,a4,a1,b8,b F S,c D S,b1,c D T,c1,c3,q0,i S G,c L T,g K J,b B E,x8,e R G,b B D,d T K,g A J,g A L,c G B,c R D,i S I,b D S,h I B,b E A,e D F,g6,f E M,q8]), ([U4,A4],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b8,d L R,v9,d O T,u9,d Q R,b1,i A Q,i6,c9,c1,d Q I,d Q L,b Q Q,c K L,c R R,d D I,m5,c7,c3,n6,i S F,f S B,e R T,i S B,g A A,h O K,i S J,c E E,c E F,e L T,g K F,c J G,f7,f E G]),
  ([A1,A9,L7,E4,A4],[a0,a9,a2,a6,a5,a4,a1,a3,b8,c E E,c E F,b1,b4,e M B,b5,b9,b7,c1,h8,c3,b G I,g K F,e M T,f7,w0,f E G,b J M,c J G,f E J,e L T,c K A]), ([F8,B8,E4,A0,B5],[a0,b2,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,b D F,b F S,b1,b4,t8,b F F,a O K,b5,b F D,q8,b9,b G I,b7,e M T,o4,c1,w0,c3,b J M,g K F,g6,f7,e R E,c K A,c R B,c7,d K E,f Q K,f E J,f T K,c9,e M S,q2,i D M,d K G,g T B,h G J,d T M,w9,f M M,l4,f J F,h E T,g D O]),
  ([J6,P A F G,R4,E0,D4,L3,R5,K2,A4,S0,F6],[a0,a7,b2,a9,a2,a6,b0,a4,a1,a3,c6,a G B,c E F,c L F,m4,b1,b4,a F T,c M M,x8,g L I,b5,a J E,a E F,e O K,c5,b9,b D K,a D K,h I S,h J B,c4,b7,q2,w7,h J A,e R F,a D O,q8,f D S,h E B,c G E,n8,f T L,d T M,w9,g D O,f M M,a B T,f J F,c G K,w0,g D R]), ([M5,Q6,K8,P E G Q,R4,A2,F1,A4,B7,D4,S5,R5],[a9,a6,b0,a5,b8,m4,y4,a D A,b1,b R B,c G I,e8,f S B,f S R,g D F,a I T,d T D,q6,d T M,a Q L,g T F,h G A,h6,f1]),
  ([E5,K6,A4,R4,P D G L,K8,P E G Q,R5,Q6,A2],[a0,a9,a2,a6,b0,a1,a3,b8,a G E,m4,a I T,g D I,d T E,q6,b1,d T M,e O K,b9,o8,b7,e8,h J G,e A F,h G A,f1,h6,g T F,g T Q,f S A,w0]), ([I3,R5,S0,L3,K8,D4,B7,A4,R4,A2,F1],[a0,a9,a2,a6,b0,a8,a5,a4,a3,c6,b8,a G B,c L F,c L I,m4,b1,b4,n1,b M S,b R B,a F T,a G O,f0,h G L,b5,e8,a J E,g K J,g5,a Q R,b9,b D K,d J T,a Q Q,e O K,b7,f D A,i S Q,h J G,i S R,f S M,f S O,f S Q,w0,c G E,c R M,h I T,f D S,h6,e D B,e D E,h F R,f1]),
  ([Y0,L3,S0,A4,K8,A2,R8],[a0,a9,a2,a6,b0,a5,a4,a1,a3,b8,a G B,c L I,m4,b1,b4,b K B,c K A,c R B,c7,d J T,t8,d K B,f0,h G L,b5,g3,c9,g5,b9,d K K,q2,b7,o4,c1,d K E,h E T,i S O,i S S,a G I,w7,f S M,h J B,w0,e O K,g L G]), ([B8,B5,L7,A4,A2,E4],[a0,a9,a2,a6,b0,a8,a5,a4,a1,a3,b8,m4,d K Q,b1,b4,i S M,b5,a M D,c L G,c L I,b9,a F Q,c K T,h I E,b7,c L T,i S T,c1,c3,g J L,g K J,g6,a R K,e R E,q8,e O K,w7,e S O,h J B,v2,i9])
]
private def rsD12 : List (List Lit × List Cid) := [
  ([A9,E4,A4,L7],[a0,a9,a2,a6,a4,a1,a3,b8,i S L,b1,b4,e R T,b5,i T A,b9,b E A,c O T,b7,b D S,c1,c L I,c3,g K F,b B E,x8,b B D,f F A,d T K,c F O,g A J]), ([E4,L7,A4],[a0,b2,a9,a2,a6,a4,a1,a3,b8,i T B,b F S,b1,b4,b D A,n2,b5,b E A,b J Q,b9,b D S,b E S,b7,c L I,z5,c1,q8,c3,b E F,g J R,j3,d G A,t9,e D M,c I K]),
  ([D2,G5,W6,Q6,A7,A4,A5,A2,V6,N F I K,W8],[a0,a9,a2,a6,b0,a5,a4,a1,b8,m4,b M F,b1,m5,d G L,e Q J,t9,h K Q,l7,c9,b S M,h R D,l3,g I E,c2,h6,d S G,d S L,i G E,h S E,i B S,g R J,d I A]), ([D1,D7,L7,F7,Q6,A4,A2,V6,M8,Y7],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,c O T,c S Q,m4,i T D,d E L,f8,b4,i1,t8,b M T,b G G,v0,m5,d G O,b J Q,e T J,b5,z9,b K I,g A I,b G F,h M F,c9,g A L,b9,b O D,c L O,d F S,c G B,b7,b L B,m1,o4,c1,d G R,h8,g J I,a E F,o9,i T E,g J A,a E B,m3,e O M,e O Q,i D M,d I F,d I A,f T S,g T I,h O I,w9,f M O]),
  ([S0,A5,O7,A2,Y7,B8,Q2,M8,P A E G,B4],[a0,a9,a2,a6,a4,a1,a3,a K D,f K D,b G B,b1,b4,f F B,e E M,b5,b9,b7,e R F,w0,g A F,l4,g Q T,h E T,d T L,g D O]), ([M5,R4,A0,A2,P G M O,X8,B8,O7,A5,J6,F0,K1],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,a M D,e M A,c F S,b1,b4,d T B,a T M,b I S,h K G,g M F,b5,a O B,b I T,i2,c5,a K M,t9,c4,g D O,i S M,d T L,d T M,m5,g Q T,g T F,n8,g R B,l4,h6,f Q K,f Q S,y0,e Q K,i F G,c M M,i B S,d S S,d T A,d F Q,h T R,g R Q]),
  ([P G I L,K6,M8,D4,B5,A5,M3],[a0,a7,b2,a9,a2,a6,a4,a1,b1,b4,e Q K,b5,g I A,c5,c Q B,c4,f F A,h T B,g2]), ([K6,A5,D4,M8,L4,B5,B8,M3,Q2],[a0,a2,a6,a4,a1,a3,c6,b8,i T J,f F B,b4,h A M,b5,c Q B,b9,f E D,b7,a E F,c1,g J I,h8]),
  ([L5,W5,A0,J6,S3,V1],[a0,a7,a9,a2,a6,b0,a5,a4,a3,b8,b A G,y0,b1,b4,d J R,b5,c5,b9,c4,b7,n8,e Q M,w9,e J O,c S J,h8,g D R,g A D,a L J,f M R,c G I]), ([A5,B5,A2,X8,J6,B8,O7,K1,D4,L4,A0,Q2,P A E G,B4],[a0,b2,a9,a2,a6,b0,a8,a4,a1,a3,c6,a S M,b1,b4,b B E,d T B,a S Q,x8,g M F,b5,c D K,b B D,a G T,e Q Q,b9,d T K,t5,i T K,b7,i T G,c F S,e R F,d I G,d I F,b S A,i T I,h E T,l4,f Q K,g A G,i T L,e Q K,h T A,i F G,c M M,e2,i B S,d S S,d T A,d F Q,h T R,g R Q]),
  ([R8,J6,Q2,A0,K1,O7,B4],[a0,a7,a9,a2,a6,b0,a4,a1,a3,b8,h E B,b1,b4,g M F,b5,e Q Q,c5,b9,b S F,c4,b7,h D S,n8,e R F,w9,e J O,c S J,h E T,f M L,g D O,c F S,a K L]), ([J6,A2,A4,L7],[a0,b2,a9,a2,a6,a5,a4,a1,m4,i T D,b1,b B E,d T B,b F R,b G G,c J O,h5,v0,m5,d G L,x8,e R E,g L R,g M R,b B D,w7,b G F,h M F,c9,b S M,d T K,a D O,q8,c L O,d I D,q2,i T F,l2,i T O,a M A,g3,i7,i T M,t9,h K J,l3,d R T]),
  ([E5,M8,A2],[a B J,a B L]), ([M8,L5,A4,A2,L7],[a0,a7,a9,a2,a6,a5,a4,a1,a3,c6,b8,i T R,i T D,i T Q,b1,b4,c J B,b M T,b G G,v0,m5,a I S,g K M,b5,f K F,b G F,c9,a E I,b9,c L O,c K J,c J E,b7,m1,a Q T,c1,g3,h8,f S K,g J I,c F S,a E F,f F B,f K A,h A M,c R A,c Q B,e O F,g L L,f E D,i T F]),
  ([F7,Q9,L7,A4,B7,P A D I],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,a I L,m4,i T D,x0,b1,b4,c O G,b M T,f0,b G G,v0,m5,d G M,d G O,b5,a E K,f S Q,a O M,b G F,f S J,c9,i B E,g5,c5,b9,w9,c R L,c4,b7,g T M,m1,g T R,c1,b J R,g3,h D R,d I F,h8,b M F,c K T,e D S,f S K,g J A,g K D,c F S,a G T,c Q B,c L S,f E D,g K J,i1]), ([B3,B1,W6,A0,B0,A2],[a0,a2,a6,a4,a3,d S B,d0,b4,t8,h O I,b5,d I A,b9,i D M,b7,h K L,o4,d G R])
]
private def rsD13 : List (List Lit × List Cid) := [
  ([D2,K6,Q2,L5,W8],[a9,a6,a1,b M F,b1,d G E,e F A,f F K]), ([B1,B3,W6,A0,L7,A2,W3],[a1,b8,j A A,b B E,d G O,c L T,g K J]),
  ([K6,A5,B7,A2,W6,A0,L7,W3,L4,L5,P B G I],[a0,a9,a2,a6,a5,a4,a1,a3,c6,b8,b1,b4,b G G,c J O,v0,m5,d G M,g K D,b5,a B S,c9,i B E,b9,d I D,e B E,b7,l2,b J R,c1,g3,j A B,d E D,h8,c Q B,g J A,g J I,j A D,i1,d T R,d T S,f E D,z4,w0,d S M,e D S,f0,g8]), ([Y8,F0,E5,A2,A0,X8,F2,W5,Q9,P G M O],[a9,a6,a4,b8,d S M,d S O,d S S,b1,b R A,h S O,h T L,h S L,h6,d F M,h T M,g R Q,d F Q,i B S,i D M,q6,g M K]),
  ([N B D G,W5,W6,A0,E5,A2,P A D I,S3],[a0,a9,a6,b0,a5,b8,b1,f0,m5,d G L,d G O,i A A,b S M,g5,d T D,g M Q,a E K,q6,w9,i B S,g T Q,d I A,h6,g S B,f1]), ([Y0,S3,D4,E5,A0,Q9,W6,P A D I,A2,A5,B7],[a0,a9,a2,a6,a8,a5,a4,a1,a3,c6,b1,b4,z8,i1,d G L,g K D,b5,c D K,g K B,b S M,b9,d K O,b7,b S A,c1,w0,j A G,d S M,j A F,z4,t5,d R R]),
  ([Q6,G5,W6,A5,A7,A4,D2,A2,N F I K,W8,E5],[a0,b0,a5,m4,i T E,q6,f O I,d G L,e F D,b S M,g R L,i B S,d I A]), ([A5,L5,A2,L7,A4],[a0,a7,b2,a9,a2,a6,a8,a5,a4,a1,a3,c6,b8,m4,i T D,i T Q,i T S,b1,b4,d L T,b Q D,t8,b M T,b G G,m5,b5,e8,g K E,b G F,h M F,c9,b9,c L O,d F S,b7,m1,o4,c1,b J K,g3,d G R,h8,g J I,i T T,a I K,d T D,j A E,c F S,j A I,b J G,j A D,b J Q,g J A,e F A,f A J,f F J,f0,j A J,g M M,g S K,i D M,d I A]),
  ([L5,A2,A4,L7],[a0,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,c6,b8,m4,i T D,i T Q,i T S,j A K,b1,b4,d L T,t8,b F R,b G G,m5,d G M,c K S,c K T,c L A,b5,e8,w7,b G F,c9,i B E,h A M,b F D,b9,a D M,c L O,q2,a O J,b7,a R B,h E K,i T T,o4,c1,a F A,a Q R,d T D,h E R,h E T,a E T,a Q Q,a R D,a E J,q6,a Q L,w9,h E G,g T F,c A B,h6,f1]), ([R8,E5,A0,A2,P G I L,P D E O,B4,O7],[a0,a7,a2,a6,b0,a4,h E B,b4,b5,h E K,c5,a Q Q,c4,f O R,h T B,e F F]),
  ([B0,N A G I,L4,A2,J0],[a0,b2,a9,a2,a6,a4,a1,a3,b8,f F O,d R T,d S A,a F F,b1,b4,f I J,h K J,b5,j A L,g J A,b9,h8,b7,f B I]), ([Q6,F2,A2,F0,P G I L,A0,X8,E5],[a9,a6,b0,a1,b8,q6,f O R,b1,b Q I,i B S,e F F,o8,d F Q,h T A,e8,h6,d T D,f B K,g R T]),
  ([E5,F0,A2,P G I L,X8,B7,A4,P D E O,B4,O7],[a0,b2,a9,a2,a6,a4,a1,a3,b A F,m4,b1,b4,h S F,b A I,j A M,f B G,b5,c K T,b9,g I A,b7,j A Q,o4,b A J,g S G,d F L,d F Q,g M D,i D M]), ([A2,L7,A4],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,c6,b8,m4,i T D,i T Q,j A L,b1,b4,b Q D,t8,b F R,b G G,m5,d G L,e F E,e Q K,e T J,f B G,h S J,b5,w7,b G F,c9,b S M,f I F,c M M,b J L,d A K,f B L,c5,b9,q8,c L O,q2,c O L,g3,c O O,c4,b7,j A O,a Q T,a R E,f B I,o4,t5,h8,a T K,j A R,a I S,x0,f S K,f S O,w5,h T B,c F S,c Q T,d S T,e F F,g M A,g M B,g M E,f Q B,i D M,c R A,d G A,c R K,f O T,f K M,h I D,c Q B]),
  ([F7,A1,A0,B4,F6,P A E G],[a0,b2,a9,a2,a6,b0,a5,a1,a3,b8,a B M,y3,c F E,f E I,b1,b Q D,a B K,e Q T,g T S,b G B,g I F,b7,e J O,a E F,e R F,a B I,c S J,d I F,c G I,g D R,a L J]), ([L7,A4],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,m4,i T D,j A S,b1,b4,b G G,c J O,m5,d G L,d G O,c E E,c E G,c E I,z6,b5,i A A,c9,q8,c5,b9,d E J,d I D,c2,j A T,c4,b7,b B M,l2,b J D,g O B,e J J,f7,c1,g3,g K S,i E Q,g K D,g K J,c S J,h8,g Q K,c J K,i1,f D O,g K B,w0,e J I,g8,t7,g O K,o9,b A K,h S Q,w3,e E F,i4,g F B,e L J,h T B,g J I,e D Q,e D R,f M E,d J O,e B I,f1,g G E,h6])
]
private def rsD14 : List (List Lit × List Cid) := [
  ([N D G L,Q9,A0,S6,O2,Q0],[a0,a7,a2,a6,b0,a5,a4,a3,b8,g O K,b4,b5,c5,b9,c4,b J D,h Q T,h S Q,g K S,e F D,g8,f O M,o9]), ([P G J Q,I5,A0,M2,B3,B0,B1],[a0,a6,a5,a4,b Q Q,z3,i A A,h L L,e I L,e I Q,h L J,f1,c A B]),
  ([P A D G,F1,A0,Q0,O2,M2,B0,B1,L4,O8,P D G L,A1],[a0,a7,a9,a2,a6,b0,a4,a1,a3,c6,b8,e I J,l8,a E G,f I S,b1,z3,a D T,b T M,e D S,c5,b9,e8,c4,b7,c1,h8,g Q K,f M F,f O O,e B I,e F D,g G E,g G Q,h R E,d O E,g B K,g J A,g O F,e D J,e5,n7,g O J,h O F,f L R,e F K]), ([I1,I5,Q0,A0,M2,O2,B0,B1,G0,F1,G5],[a2,a4,e L S,f A Q,f1,g D G,g K R,g O F,e I Q,e5,h O O,n7]),
  ([I5,W6,X5,A0,B0,B1,L4,O8,E5,Q0,G0,G5],[a0,a9,a2,a6,b0,a5,a4,a1,a3,b8,f B E,c D S,m5,d G M,f D M,d G S,f B R,i A A,c9,i B E,d I S,c B M,c2,c4,j B F,c A B,g Q A,g E O,e L F,h R E,g J A,e I L,e5,h O B,b G K,d I J]), ([E5,A1,A4],[a0,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,c6,b8,c E E,c E F,c E I,z6,m4,j B A,b1,b4,t8,f7,b5,g K D,b9,b7,o4,c1,d F L,h8,c3,g K F,c J O,m5,d G M,d G R,c9,i B E,c2,g O Q,g Q F,g Q K,a I T,e J O,b B R,g Q S,a E R,d E L,i1,e T J,z9,g K J,g J I,c E L,j B B,j B E,o9,g T O,j B G,c B I,h6,c B G,g T Q,d I A,d I F,h O I,h Q G,f I T,g E Q,g G E,e L F,e B I,h R D,m2,g I T,d G A,f M D,e J A,f J S]),
  ([A1,A4],[a0,a9,a2,a6,b0,a5,a4,a1,a3,b8,a B B,c E E,c E G,m4,j B A,j B I,b1,b4,d7,a B M,y3,c F E,o8,q8,c G L,e Q S,e Q T,e R E,g L R,b I B,a L R,b7,v2,e Q J,e R F,d I K,i9,b Q B,c3,b S L,g T S,h R A,j A T,b L A,e R D,e J O,a S I,c J O,i3,f L T,i2,f J B,c K A,t9,c K M,e L T,j3,h O I,c F I,g D L]), ([O5,E1,R1,B4,B1,A5,A9,W2,A0],[a0,a9,a2,a6,b0,a5,a4,a1,a3,b8,b E R,e M E,h B G,b1,w9,e J O,b E O,b9,b M A,a E M,f M S,g D L,b7,c1,c3,e L T,f K Q,c F I,f M M,f T M,c G I,a D D,f K G,f M Q,e M M,v3]),
  ([J5,E4,A4,K7,O2,Q0,O8],[a0,a9,a2,a6,a4,a1,a3,b8,m4,g T E,b4,g T T,i6,f D M,d6,b5,d E I,b9,b B L,b7,a R F,c1,g T F,c3,h F A,g K F,a O Q]), ([W7,W1,Y7,D1,I8,D4,O2],[a0,a4,c6,h G R,c9,f M M,d F I,c F I,g A G]),
  ([E4,Q0,K7,B1,F6,Q6,R1,A4,O2,O8,B5],[a0,a9,a2,a6,b0,a8,a4,a1,a3,b8,m4,i T D,j B J,j B L,b4,g Q R,f6,d7,i6,f D M,d T M,w9,b5,b B F,l6,d J F,a E K,a E O,b9,a J D,h7,f L Q,b7,a R G,c1,e O K,c3,h J D,g A J,j3,g6,c G M,j B K,h L L,h O K,h O L,c S I,u5,f T M,j B M,d6,h L M,b D M,c O S,b D L,f F A,y6]), ([Q0,O2,S0,B1,N J L R,O8,B5,F7,F6,R1,A4,K7],[a0,a9,a2,a6,b0,a8,a5,a4,a1,a3,m4,j B J,b1,b4,c O G,b T L,b5,j B O,b9,b D I,c J O,v0,b7,b D J,f S J,f T S,c1,a E R,e R J,g T T,c B E,d T M,w9,c B D,d I A,h O I,h Q G,f M O,f M T,f J J,d G A,g D Q]),
  ([D5,E1,W1,S0,B5,K7,N B D R,N B D O],[a0,a9,a2,a6,a5,a4,a1,a3,b8,b L T,g D L,b1,b4,t1,b5,b9,b7,c1,d G A,c3,g D Q,j3,c J O,v0,f J J,f T S,f M O]), ([V7,M8,R1,A4,W2],[a0,a9,a2,a6,a5,a4,a1,a3,b8,a R J,b1,b4,c J B,g L I,b5,a Q O,f K B,b9,c L K,c G I,b7,f S B,e T B,c3]),
  ([I2,O7,R1,B4,B1,A5,O5,W2,A0,A7],[a0,a2,a6,a4,a1,a3,b8,c Q A,b4,j B K,b5,h O R,b9,d6,b7,h L M,c1,c O S,c3,e L T]), ([O5,N D E K,S0,B5,K7,R1,A7,F3,B1,A4,O8,Q6],[a0,a2,a6,b0,a8,a4,a1,a3,b8,l3,z6,c L R,m4,j B A,b4,b B T,b B O,a T A,d T M,w9,b5,b B S,b B Q,a I T,a E E,a E K,b9,d T Q,j B S,b7,a D S,e O K,c1,h J D,c3,b I A,g6,a Q E,c G M,y9,a M T,o6,j B T,f Q S,j B R,o7,h L L,h O K,h O R,f F A,n7,d I J,d6,h O O,b G K,h D M,f Q T,y6])
]
private def rsD15 : List (List Lit × List Cid) := [
  ([J5,K7,B3,A4,N K R S,B1,F7,O8],[a0,b2,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,m4,a G T,b J J,b4,c O G,e O T,g T T,t8,i6,z9,f D M,a R O,b5,a T A,d O A,a I L,b9,e Q J,b R M,f0,b7,h Q S,f S S,o4,c1,c S E,z1,d I F,c3,f S J,f S R,g K J,v0,c G I,c R R,c S A,c L S,g K F,j3,c9,g T O,h O J,c L F,b R T,c B I,h F A,h M D,c B G,g T F,g T K,c S B,f J M,f J R,e B M,f O F,z2,e E R,h I K]), ([D6,O8,A4,B1,F7,B3],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,c6,b8,m4,j B J,a G T,e O R,u7,b4,c O G,d7,i6,z9,e O T,i A F,b5,a T A,c D D,b B F,l6,b9,e Q J,c D B,h7,b7,h Q S,i9,j D B,c1,d T M,w9,z1,d I F,h8,c3,a J D,a E K,a E L,a E M,j D A,h Q Q,j B S,a D Q,j B Q,e O K,c2,h J D,c9,g6,c R R,m5,c G M,f T M,j3,j B K,h O L,d F I,g A G,c F I,f K O,f M M,c Q Q,h G M]),
  ([I2,K1,R1,B4,B1,A5,O5,W2,A0,A7],[a0,a7,a2,b0,a4,c6,a F L,j B T,w9,b M T,a F O,c Q E,q2,a E M,j B A,b F K,c9,b F D,c Q Q,h E O,f K O,c F I]), ([K9,O8,A7,A4,B1,I5,F7],[a0,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,m4,j B A,j B J,c D S,b1,b4,c O G,d F G,z9,f D M,h O K,c D T,f B R,o8,b5,h K O,d2,d8,c K O,c S I,d I J,c D J,c B M,b B F,e8,h L L,c S G,h T G,c4,b M K,a F I,u5,b G K,n7,m9,f S B,f S R,h O O,a R J,b B E,x8,e R J,g Q Q,g S S,n8,e O K,x4,u1,a R I,d T K,e E D,w9,h J E,i9,g A J,a D R,f K K,g6,h O D,f O A,c G M,h G B,j D E,f F A,g A G,y6,d F I,h D M,d1,d6]),
  ([O5,D5,B5,E1,R1,B1,A5,B4,W2,A0],[a0,a9,a2,a6,b0,a5,a4,a1,a3,b8,j B K,b1,b4,w9,e J O,b E F,b5,g D R,b9,b7,c1,d G A,d I F,c3,g D Q,j3,c J O,v0,f J J,f T S,f M O]), ([D5,R1,F7,E1,O8,B1,A0,B3],[a0,a7,a9,a2,a6,b0,a5,a4,a1,b8,a G T,b1,b4,c E B,c O G,a F J,a F M,o8,t9,b5,c E A,j D D,a M F,b B F,c5,e Q A,c D S,f D M,q8,c4,i B K,d2,j D G,n8,f S R,c G I,e B F,d I F,f S J,a D A,v0,e A A,j3]),
  ([A5,I0,I5,A0,P G K R,E1,A9],[a0,b0,a5,e T O,e M G,g M T,i9,f1,e R M,h O A,i A G,e M D]), ([B7,A9,B1,A4,Q9,E1,I5,R1,F3,F7],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,b8,m4,c M T,e R S,c D S,b1,b4,c O G,t8,f D M,l3,c D T,e8,d2,d8,o4,f S R,g K J,f S S,c G I,c R R,c R S,c S A,c L S,f K B,c9,f D A,a E K,c S D,c S E,w9,j D J,z2,h B E,h F B,e T G,g T G,h O A,g L E]),
  ([R1,O8,B1,A4,F7,B3],[a0,a7,b2,a9,a2,a6,b0,a4,a1,b8,m4,a G T,j D D,e O R,b J J,b1,b4,c O G,f D M,j D F,a R O,o8,b5,d2,j D I,b B F,c5,c Q A,c4,j D K,g L I,n8,e O K,w9,h J E,a D S,g6,j B K,c G M]), ([W1,K1,B5,Q2,J2,E1,P A B F,V6],[a5,a1,b8,f M O,a E E,e3,z8,c R F,a B D,c I J,f D T,i0,a B A,c F S,m4,j D D,f T T,f D M,d I S]),
  ([O8,F7,B3,A4,B1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,c6,b8,a G T,m4,j D D,j D L,e O R,b1,b4,c O G,z9,f D M,j D F,o8,t9,b5,a T A,c S G,c S K,c S M,d I S,d2,e8,c5,e E T,e O Q,e R R,a L J,a L L,c4,c L S,z2,c G I,c R S,a D D,f D A,c S E,j D J,j3,h A L,v0,j D M,w9,n8,f S K,c F S,f D T,e D J,e D L,q5,f1]), ([N B G L,F9,B5,F3,S6],[a0,a9,a6,a5,a4,a1,b8,b1,f5,z1,c S J,c S L,e O Q,a L J,a L L,c L S,c R R,t0,c9,c S D]),
  ([K4,F0,D7,A0,J5],[a5,a3,g T J,o0,i9,v2]), ([P K R S,D4,A5,Y7,N F I R,A0,L1],[a0,a7,c6,i L B,f D A,i D R,d F J,c A J,e M K,c A I]),
  ([D5,N I O S,B4,F9,L1,K5,S5,D4,R9,A9,M8,Y7],[a0,a2,a4,c6,f F A,g A G,y6,d F I,h D M,c9,d6]), ([E1,A5,Y7,F7,F9,A0,X5,B1,B3],[a0,a9,a2,a6,b0,a8,a1,c6,b8,x0,a G T,a M F,b1,c E B,c O R,f5,z9,b B E,o8,x8,q8,t9,e R E,c E A,c3,e8,a E B,h D T,g2,h L F,j D Q,e Q A,e M D,e M G,n7,j B K,g S T,g T T,h6,x4,h O B,h O F,d I J,c I M,b G K,a M L,j D R,g A J,j D S,d L E,g T D,g T S,c I T,j D T,c F I,c O S,f G O,t0,c Q Q,d6,d1])
]
private def rsD16 : List (List Lit × List Cid) := [
  ([J5,F6,M8,K6,L0,L4],[a0,g T D,g T S,c Q Q,f G O]), ([F6,I2,R1,A5,B1,B4,I8,W2,A0,A7,M8,L0,L4],[a2,b0,a4,a1,a3,b8,c A L,d O S,c1,c3,e L T,c F I,j E B,w9,j D E,f M M,h G M]),
  ([I2,L4,M8,A0,D7,R1,A5,B1,B4,W2,A7,F9,B5],[a0,a7,a9,a2,a4,a1,a3,b8,a F L,c J A,c Q M,e7,h L F,f8,f5,a F O,b B E,n7,f7,c3,j B A,j B J,b B D,e L T,d T K,c F I,c O S,j E A,t0,h O O,d6,c Q D,c9,e M I,j E D,d L E,v2,e O D,e Q S,c Q Q,f G O]), ([A5,F9,A0,Y7,B1,X5,F7,B3],[a0,a7,a9,a2,a6,a8,a4,a1,a3,c6,b8,x0,a G T,a M F,j E A,e O R,b1,c O R,f5,z9,c K G,d F G,h O K,x8,q8,t9,e R E,c3,d I J,a E A,h L F,j D Q,b G K,n7,g A J,h O O,c I M,a M L,j E E,f F A,g A G,y6,b F I,h D M,b F G,d6,c F T,c9,g A K,d F I,o0,h O L,v2,l9]),
  ([F7,B3,B1,A4],[a0,a9,a6,b0,a5,a1,a3,b8,m4,j B A,j B J,j D O,b1,b T I,f5,x0,c O D,c3,e R E,g L I,b B D,e O K,d T K,j E F,z2,g6,q8,w7,e S O,h J B,v2,i9]), ([K9,P K R S,B3,A0,A2,G7,K4],[a2,a6,a5,a4,a3,f A T,b4,h K S,d J T,b5,v2,h L L,d0,n7,c M G,h O O]),
  ([Y1,A5,A0,A2,B3,W3,F2],[a9,a2,a5,a1,a3,d F J,b Q S,d J T,i9,b T A,g L A,b Q R,c D E,g K T,j E I,c D F,l1,d S B,b R S,e3,a F O,c M G,b Q M,j E G,n7,q6,h M Q,i B T]), ([L0,X3,P F J Q,Y3,A5,J5,L1,A0,W3,F6,F3,N B D J],[a0,a2,a5,a4,a1,a3,b8,c O I,c R R,d M E,c A L,i6,g S E,d O S,f1,c1,h6,c3,e0,f S F,i E A,g T K,g0,d G A,h R J,g T A]),
  ([K7,D5,E1,B5,F3,J5,Q1,S6,F4],[a0,a2,a6,a5,a4,a3,b8,g T K,h Q S,b4,b5,b9,b7,h R I,d I F,c3,f S D,f S F,v0,c G I,j3,a D A,e A A]), ([P F I M,B3,W3],[a S T,a S S]),
  ([K2,J5,E1,A5,A7,F3,B5,S6,F4,A0,L1,M2,N F I M,I0],[a0,a2,b0,a5,a4,a1,a3,b8,a F O,l3,c M L,t0,h L K,b K B,z3,j B J,e3,c A B,j D O,b9,f1,a G E,f M A,b7,h6,e B I,c1,h Q S,c3,h M D,z1,g G K,g T K,j E L,f S F,a J K,a J S,c G I,e B M,c R A,f J M,g T F]), ([E1,P F J Q,A5,A0,F3,S6,I0,L5,A2,E5,B3],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,c6,a G S,i T R,l1,e O R,b1,b4,d L T,d T B,e3,e Q J,e L B,b5,e8,g K D,a E K,q6,f M A,c5,d T D,w9,e B I,c4,x3,j E M,h Q T,b Q J,d M B,j E O,b Q M,d6,n7,c9,g G J,h M S,a I D,i D E,j E K]),
  ([P F J Q,F3,A5,A0,B1,A2,E5,B3],[a0,b2,a9,a2,a6,a4,a1,a3,c6,b8,b J J,b1,b4,d T B,z9,e T J,b5,b9,b7,c1,c3,g K J,c L S,j E Q,h L L,h O O,n7]), ([F3,A5,A0,A2,E5,B1,B3],[a0,a7,a9,a2,a6,b0,a4,a1,a3,c6,b8,a G S,i T R,j E R,e O R,b1,b4,d T B,z9,c M G,b L K,o8,e L B,b5,g K D,g K L,h9,e8,b M L,b9,d F I,d T D,c M K,b7,c9,j E M,e Q J,c1,d6,c3,g K J,c L S,h L M,e3,a E K,q6,w9,j E O]),
  ([B3,B1,A4],[a0,a9,a2,a6,a4,a1,a3,c6,b8,m4,j B J,j E G,b1,b4,a G E,d T B,o8,b5,e K K,e8,b9,d T D,b7,c1,c3,g6,z2,g K D,j E S,x3,d S B,d S E,j A A,h L L,h O L,g K F,n7,y5,c L F,h O O,c9,h D M,d6]), ([O0,E5,D2,A4,A5,G5,F2,R9],[a0,a9,a2,a6,a4,a1,c6,m4,j B I,b O D,h D O,b S K,h M G,b1,c9,e M B,h M I,b O M,b L D,c L O,b L L,e F A,t9,f A J,d6,c A R,f I E,h D L,m6,u2,d G R,j A J,g M M,g S K,i D M,d I A])
]
private def rsD17 : List (List Lit × List Cid) := [
  ([N D I O,P D J K,D7,A0],[a5,a4,a3,g S M,g M S,i9,v2]), ([P D J K,E5,B0,D2,A0,A2],[a0,a9,a2,a6,b0,a5,a4,a1,a3,b8,b1,b4,b A K,b L S,o8,f A J,b5,e8,j F B,b9,d T D,q6,f O I,b7,i L B,e F D,f A K,h R D,b6,h6,f A Q,g S E,i9,i D Q,i D R,h R R,g L O,d S L]),
  ([J9,D7,A0,A2,N A F I],[a0,a7,a9,a2,b0,a1,a3,c6,b8,f I D,d T J,f8,b L F,f A A,f A B,m0,v2,b7,d E B,f A K,h R A,d E D,e F D,f K T,a F E]), ([Y1,D2,B0,A2,A0],[a9,a6,a5,a1,a3,b1,i9,e F A,f A J,i D Q,v2,j F E,h R R,c O J,d S L,g L S]),
  ([O0,D2,A5,A4,G5,V0,R9],[a0,a9,a2,a6,a4,a1,c6,j B J,a S O,g J O,b O D,b S K,h M G,b1,b4,c9,g J Q,b L D,b L L,b5,d6,j F A,b M F,h D L,c O F,x0,c L F,g L R,u2,i T E]), ([R9,B0,A5,A4,G2,L5],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,c6,b8,m4,j B J,b1,b4,d L T,d B F,d S E,b5,e8,b M A,g O E,b9,b M J,d S F,b F G,b7,d S G,c L Q,c1,g J T,h8,g J A,g J I,e F A,f A J,j F F,f F J,j F E,f0,j F G,c O I,c Q Q,g R K,j F D,f S K,g L R,d S J,d S L,h R D,h S E,h6]),
  ([V6,D2,U8,V0,N D F M,L5,D9,F7,A4,B0],[a0,a7,a9,a2,a6,b0,a5,a4,a1,b8,a S O,m4,j B J,g K A,h A O,b1,b4,e J D,b L S,d S I,d S L,j F F,a I Q,w7,b5,h R D,h M L,h R R,h R A,q8,c5,h6,d O M,i D G,c4,f A Q,h S E,h R E,c O E,b Q A,g R K,c J R,x0,c R Q,a Q K,c O I,x8,a I J,a O F,d1,a D L,f0,d6,g R J,h D Q,d I A,m6,u2]), ([G5,N A F O,I3,A4,P F I M,V0,F7,D7,N D F O],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b8,g K A,f8,b4,a I Q,g L R,b5,c O L,b9,g8,b7,g L Q,c1,z1,d I F,c3,b6,f S J,f S R,f S S,v0,c G I,c R R,g J R,c9,c L F,c S D,h E L,h F A,f O L,g L L,f J M]),
  ([D2,F7,L5,A4,V0,U8,N D F M,D9,B0],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,b8,m4,j F J,h A O,b1,b4,i A Q,b L S,w7,f A J,g L R,b5,x0,c O B,c5,b9,f A O,c4,b7,d J E,h R E,f A K,f S L,e F D,h8,j F K,f0,a F R,a I L,a K A,g J I,b G F,c L O]), ([B5,D9,A4,G2],[a0,a7,a2,a6,a4,a1,a3,b8,h A L,b4,c L O,b5,g J A,b9,h8,b7,c1]),
  ([Y8,N D O Q,L5,A4,K2,N A F I],[a0,a2,a5,a4,a1,a3,b8,a G B,j B J,d E K,g R A,f F J,b5,b G F,b9,c L O,b7,g J I,c1,h8]), ([N D F O,W6,A2,E5,G5,A0,D7],[a0,a2,a6,b0,a4,a3,b4,t8,b5,b9,b7,o4,d G R,g L M,i D M,d I A,g R L,g S K,e F D,f O I]),
  ([W6,N D F M,G5,A0,P F J R,D2,A2,B0,E5],[a9,a6,a1,b8,b1,f A J,j F Q,d S J,d S L,h R D,h S B,h6,d I A,h S E,g R J]), ([B0,A5,L5,G2,A4],[a0,a7,a9,a2,a6,b0,a8,a5,a4,a1,a3,b8,a F L,m4,j B J,j F I,b1,b4,d L T,d B F,a B E,b5,e8,b M A,a B R,c5,b9,b M J,d S F,c4,b7,d S G,c1,t2,c3,e E K,h A O,w7,a M I,q8,j F M,e F A,f A J,j F L,j F E,j F D,c O I,c O K,c9,i B E,d6,d T I,a T F,b B I,d D D,j F O,b O Q,f0,j F R,g J R,c L F,h E E,h E L,h R E,a Q R,e F D,a Q Q,f O I]),
  ([A5,J2,A4,G2,L5],[a0,a7,a9,a6,b0,a8,a5,a4,a1,a3,m4,j F S,b1,d L T,a G Q,a I A,l3,c M D,t6,f0,c O G,f A A,h K I,f A J,b B F,e M M,v2,h A O,i9,w7,h R A,e F D,e Q J,b A B,j F K]), ([B1,A4],[a0,a7,b2,a9,a6,a1,j E T,b J J,b1,a R Q,e T J,j F T,a F Q,c K R,l3,e R S])
]
private def rsD18 : List (List Lit × List Cid) := [
  ([J6,A4],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,m4,j B A,j B J,j G A,b1,b4,b J I,b K B,c K A,c R B,z8,i1,d J T,g L I,b5,g3,b K O,a K R,d S A,b D T,e O K,h E I,c5,b9,a K Q,l3,b D R,h I L,h J B,c4,b7,t9,w7,b S D,e R F,q8,h3,h E S,h D T,a L M,b G Q,n8,i S O,d T M,i S M,g D O,v0,a K B]), ([A4],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,m4,j B A,j B J,j G A,j G B,b1,b4,w8,c K A,c R B,z8,i1,c7,b5,i A A,f Q D,g Q G,c5,b9,c4,b7,c1,g F R,g Q L,h E S,j7,d T K,e O K,g F I,h I L,b S D,h T F,h3,g R O,c B J,b K S,a I M,d K G,e E T,f K E,f S A,f S M,f0,a E J,d T D,q6,w9,g S B,g T F,f1,d O E]),
  ([F8,A2,B7,V2],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,c6,b8,e6,b1,b4,b M T,a G A,d R B,d R D,w4,f E F,b5,d I I,h B Q,b9,d S R,b7,c1,d D R,h8,e E T,z9,b K K,i1,g3,d Q S,i L I,h4,g I M,b F B,h A M,t5,h B O,e F E,t2,f F O,a S K]), ([J0,B0,S0,A2],[a0,a9,a2,a6,a4,a1,a3,d R S,f E E,b1,b4,e E M,b5,w0,b9,c1,b7]),
  ([U9,B1,E7,A2,B0,B7],[a0,a7,a9,a2,a6,a8,a4,a1,c6,d S F,a S K,b1,b4,d S E,h Q J,d S B,f F E,b5,c D K,c A T,e E O,h L L,d B M,n7,q3,h O O,d M J,c T B,g6,h A T,c S O,y5,h L M,c9,d6]), ([B3,Q1,E7,A2,B1,B0],[a0,a7,a9,a2,a6,a4,a1,c6,b8,a B E,d S B,f F E,b1,b4,h O S,e A S,e E O,b5,d2,a L G,h L L,g6,n7,c S O,h O O,h L M,c T B,d6,h A T,c9,c R I]),
  ([R7,Y8,A0,S0,I2,G2,Q1,A9],[a0,a9,a2,a6,b0,a4,a1,a3,b8,b1,b4,d B F,o8,e E K,b5,b E R,e E I,f O G,e8,f S T,b9,m8,e E R,e E G,b7,d B D,h R I,f1,d D R,h6,h I T]), ([B0,L5,A2,A0,S0,A9,B5,B7],[a0,a9,a2,a6,a5,a4,a1,a3,c6,b8,e6,j G F,b1,b4,a B A,d Q T,z8,b5,z9,j G G,b9,b7,c1,t2,c3,j G I,v7,g J D,e A A,f0,j G J,f E A,e R R,g6,d D R,e E O,b A E,f F F]),
  ([V0,A2,E5,A0,B5],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,e6,a B L,a S M,b1,b4,a T M,b M T,i8,b5,j G E,c5,b9,c T I,n3,c4,b7,t3,c1,h8,c3,b G I,j3,d Q T,j G K,a G S,t5,c M J,f S E,f S F,g3,h O T,c G I,a K O,a D E,a G M,f O D,f0,e E R,g I G,h I R]), ([P K R S,L0,E0,A2,F9,A0,D7],[a9,e6,v2,i D Q,i K R]),
  ([L0,N A E I,A2,U3,W3,G4,E0,F9,A0,D7],[a0,a5,j G M,i9,g S E,h J B,c O I,f G T]), ([G5,L1,B5,A0,B7,M2,A2,W3,G4,E0,F3],[a0,a7,a9,a2,a6,a4,a1,a3,b8,e6,c M D,b1,b4,z3,d R F,j E M,i D A,b J F,c5,b9,a Q F,c4,b7,c1,d A J,c3,g I Q,y2,e E O,h J D,h J E,h6,g O S,e T G,n7,g S B,j G O,h O F,b S K,h F D,d1,c M G,b S T,d6,f I B,i B S,t0,d K G,m3,g G R]),
  ([E1,A2,B5,A0,E5],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,c6,e6,b L T,b M D,a B L,i T R,j G L,b1,b4,d T B,a B A,b A D,d S F,e8,i8,b5,e3,e Q J,a F J,d T D,j G E,c5,b9,a E K,q6,v4,c Q G,c T I,c4,b7,w9,e E R,b E O,b F O,t3,c1,g T L,d R F,d R J,b6,b M E,d A J,h9,w1,j G Q,f0,a G M,g A R,g3,t5,g I M,g J K,e E O,f F F]), ([N D I O,D7,A0,Y0,G5],[a0,a2,a6,a4,a3,b4,g S K,t8,b5,d K G,b9,i D M,b7,g M M,o4,d K E]),
  ([E0,Y0,B5,A2,E5,A0,F0],[a0,b2,a9,a2,a6,b0,a8,a5,a1,c6,e6,a B L,b1,f6,d K A,d T B,d S E,d R F,i8,e8,i B E,g I M,j G E,d T D,e E O,e T A,c T I,t3,g J K,f F F,f0,j G S,q6,v4,j G Q,e E R]), ([O0,A2,A0,B5,E5],[a0,b2,a9,a2,a6,a5,a4,a1,a3,c6,b8,e6,a B L,j G R,b1,b4,c9,d T B,t8,d F G,i8,b5,d6,d Q T,j G E,v6,b9,h L M,c T I,n3,h4,b7,t3,b F F,o4,c1,b F D,c3,b G I,j G K,c L S,t5,g K J,d K E,j G T,d A A,h D D,h G J,i E B,d K G,i D M])
]
private def rsD19 : List (List Lit × List Cid) := [
  ([J7,D7,A0,M4],[a5,a4,a3,h G M,h D G,i9,v2]), ([Q6,E0,B5,A2,A0,E5],[a9,a2,a6,b0,a8,a5,a1,e6,d T E,q6,v4,j G L,j G R,j I A,b1,f6,d T B,d R F,e E R,a S Q,o1,d D I,c7,e8,a M F,h9,d T D,j G G,j G Q]),
  ([D7,A2,A0,B5,E5],[a0,a9,a2,b0,a8,a5,a4,a1,a3,c6,b8,e6,j G L,j G R,j I A,f8,f6,d T B,a T L,d F G,b Q Q,c A L,c7,d Q T,n7,d O S,j G G,h O O,c1,c M G,h8,d R I,d A D,f2,b I G,d R F,j I D,g I M,j F B,e E O,c O I,f G T,f K R,e S O,a F B,v2,e E R,d E B,h J B]), ([A2,B5,A0,E5],[a9,a6,a1,c6,e6,j G L,j G R,j I E,b1,a S Q,a T L,i E B,u8,e T A,d0,f L F,i K T]),
  ([L8,E0,B7,A1],[a7,a9,a6,a1,c6,e6,b1,e T A,f A J,i D A,x2,g I M,c E O,i E K,a M J,i E L,h A L]), ([J0,M5,S0,U1,B4,B2],[a0,a9,a2,a6,a5,a4,a1,a3,c6,f D Q,g I K,g I L,b1,b4,n3,b K E,e K I,b5,g B S,w0,b9,e L Q,b7]),
  ([D3,U1,B4,S0,A9,B2,I8,E0],[a0,a9,a2,a6,a5,a4,a1,a3,b8,a M J,e A G,b4,j I I,b5,z8,b9,b7,c1,c3,b6,g I Q,g6,g I R,d D I,c F I,c S O,c9,e K B,d D O,h L M]), ([D1,L1,I8,A0,B2,P E F L,G4,K2,E7],[a0,a9,a2,a6,a4,a1,a3,b8,c S O,b1,b4,o8,b5,e8,b9,b7,c1,h M D,e K E,h I Q,c F I,h6,e A F,f1,c T T]),
  ([D4,A9,I8,B4,B2,A0,E0,G7,M4],[a0,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,a M J,c T R,q1,z7,y5,b E T,b4,b G F,h B D,h4,e K Q,i A A,c9,b5,b F J,b G L,h I O,d6,b9,j I J,b7,i D E,j I K,c1,d M L,g6,z8,g I L,j I I,w0,e A F,h I T,c T T,h6,f1]), ([M4,J9,R4,A0,B2,B4,E0,G7,B5],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,b8,c T O,c T R,d4,g I S,h A L,b1,b4,b G F,h B D,b S R,a T G,a M J,b E L,e8,b5,b G L,e S J,b9,b7,c1,d E D,c3,b6,f T J,g I Q,g I R,q1,j I L,o9,d D I,e K Q,g3,v6,h R F,h0,b K B,h A S,d D O,a D T,j I J,i B S,j I K,d D M,f T A,e A A,e J S,h M T,f1,h6,h I T,d D R,f J E,f K I,g G I,f M G,e B I]),
  ([E7,E1,P A D G,A0,R4,P B E L,F4,L1,P G K R,D5,I8,B2,G4,K2,D1,B5],[a0,a9,a2,a6,b0,a5,a3,b8,a M E,c S O,j I K,b M D,j2,b1,b I S,n3,e J T,e8,b I T,b9,e J S,b G I,b7,h O A,e K O,f1,h6,g G I,h I T,e B I,d D R,f M G,f K I]), ([D1,P B E L,A0,L1,J1,J3,F4,B5,B2,P A D G,R4,P G J R,P G K R,I8,G4,K2,M5],[a0,a9,a2,a6,a8,a5,a4,a3,c6,b8,c F I,b1,b4,f6,i1,e D F,b5,e8,z9,h O I,b9,j I O,b7,a M F,a M J,e K O,c3,j3,n3,a O R,d D R,e K T,h Q S,f D R,h6,e A O,f1,d B D]),
  ([M5,L1,A0,M0,B2,B4,G7,F4,B5,G4,J9,K1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,c F R,c I B,c T O,c T Q,c T R,c F S,x1,d4,g J M,b1,b4,i A Q,i D E,c T M,b S R,a Q B,e8,b5,d M S,i B T,i B S,d A D,d A F,c5,b9,g I R,c9,a K M,f T T,c4,b7,d D Q,d D O,c1,d A J,d E D,c3,g F D,g I Q,e L J,o9,d D M,h T B,j I Q,g A B,g6,h A S,z8,g3,z7,j I I,b G I,n3,a O I,a O K,h A M,h4,a O B,e B K,f E B,t2,e B B,h M O,d D F,h6,f1]), ([B8,K7,M3,V4,K6,J9,G4,B4,B2],[a0,a9,a2,a6,a5,a4,a1,a3,c6,b8,b4,h T A,g I M,b5,a I G,b9,b7,c1,d E D,c3,b6,g6,h A S,z8,g3,g A M,w0,h I T,h S O,f T F,e A D,h A M,c Q B,a J R,d T T,v3,h M O]),
  ([L1,J9,A0,B2,B5,B4,E0,M0,G7],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,c T O,c T R,d4,g J M,b1,b4,i A Q,i D E,b S R,a I Q,a Q B,e8,b5,b T E,d M S,i B S,j I F,b9,i B T,g I R,b7,n9,d D Q,c1,d A J,d E D,c3,j I M,f T J,f T R,g I Q,d A D,q1,d D M,c9,a K J,e K Q,b R T,a L A,e L F,j I R,e A F,w1,f O S,a Q M,c T T,e F F,f1,h6,j I S,i1,z9,h O I,h Q S,b G O,d D R,a O T,n3,j3,a M J,e A A,j I K,f S T]), ([E7,N G L Q,B4,D3,U1,B2,I8,E0,D1,B5],[a M E,j2,c T L,j I J])
]
private def rsD20 : List (List Lit × List Cid) := [
  ([D1,J1,B5,D3,B2,B4,I8,E0,F4,B7],[a0,a7,b2,a2,a6,a5,a4,a1,a3,c6,b8,c I B,e K J,d E L,b4,i1,b5,z9,g G R,c5,b9,c4,b7,h Q T,c1,c3,g I Q,o9,a D T,j J A,a M F,a M J,v7,j3,e A R,n3,a O I,f D R,d D G,e K R]), ([B4,G7,B2,B5,E0,B7,A0,A1],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,e6,a Q J,c I B,c T Q,g I S,g K M,b1,b4,w3,a Q B,b5,j I T,d A F,c5,b9,c4,b7,c1,c S J,d A J,d E D,c3,b6,j I M,f T J,f T R,q1,e A G,a K J,c F S,a L A,a K L,e L F,g F D,j J B,e L J,g6,h A S,h T B,z8,g3,g A B,z7,i L E,j I I,h4,b G I,h A M,n3,a O K]),
  ([N E G L,B8,A0,E7,B2,G7,E3],[a0,a7,b2,a9,a6,a5,a1,b8,b G A,b G D,h A Q,b1,b Q D,c T I,c I A,h B Q,h S K,h A G,e B T,e D A,e B S,g3,h T A,h T O,h4,h6,i D G,h T R,d B O,h F L]), ([K3,U3,A0,D7,B8,A1,E9,B2,B5,N A E I,V4,L5,D3,N D F K,G7],[a0,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,e6,y3,b T T,a S A,f8,b4,g3,c J S,t8,h2,c A E,b A K,n9,f7,b5,z7,y5,d B I,q4,w3,j J D,b9,d1,i B E,e T E,b7,d B S,d D O,c A B,d E E,d2,i A M,f T R,i L L,g A Q,f F G,i L O,d D K,z8,e K Q,e R Q,g E G,i D M,h M T,d D M]),
  ([D4,M9,N I M Q,I0,B5,A1,N D F K,G7],[a0,a2,a6,a4,a1,b8,a T I,y5,d O I,w3,i A A,c9,c1,d6,d E D,h L K,f T R,g E G]), ([M9,U3,B5,A0,D7,E6,I0,N D F K,G7,E5],[a0,a9,a2,a6,a8,a5,a4,a1,a3,b8,j I E,f8,b4,f6,b5,e8,b9,g E B,b7,c A D,f9,j J G,d E D,e S D,v2,i9,g S E,h O D,w3,g E G,f T R]),
  ([U3,K6,D7,E6,G7,B8,A0,B5,N D F K,E5,B2,N A E I,L5,D3],[a0,a7,a9,a2,a6,b0,a5,a1,a3,j I E,c T T,e J J,f8,b4,b I E,w1,j J F,j J I,e A J,e A K,h F B,d6,d1,y5,e S D,h I M,v2,i9]), ([K4,M9,B5,D3,B8,B0,F6],[a0,a9,a2,a6,a8,a5,a4,a1,a3,b8,b1,b4,h Q I,g3,h O L,h K F,b5,g E A,e I Q,b K K,b9,e R R,b7,c1,t2,d D R,c3,g E I,g J D,o9,f0,f J I,f T Q,e A R]),
  ([E1,M9,D4,B0,J1,D3],[a0,a9,a2,a6,a4,a1,a3,c6,g D T,a G R,a L D,e A R,b1,b4,a L B,c G E,f7,b5,a K I,a L G,a S K,b9,f T L,g E I,b7,t2,e T B]), ([K6,D3,B0,B5,G7,B8,A0,E3,D7,E5,B2],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,b E I,j I E,f8,b4,c E B,b I F,i6,b M T,b E K,e E O,h D J,h D K,b5,c E A,b I E,a M J,e T I,b9,w1,j J E,d B M,b7,g A O,a K D,e T B,g1,v0,c S J,d E D,c3,t3,b D F,e S F,j J J,b T K,e T G,e T F,c D D,h6,c D B,h J D,i9,e A K,e E R,j J K,a F B,a T I,z7,y5,w3,c9,i4,f T R,g A B,g E D,d6,g E E,j J L,c B A,g Q O,h O S,c B D,n9,t2,g A Q,d D M,h O I,z8,f F G,f K S,z4,w0,e B D,g E K,f J L]),
  ([D3,B8,B0,B5,G7,A0,D7,E3,E5,B2],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,b E I,j J M,h K B,f8,b4,b E K,e E O,e K K,b5,a E S,c F Q,a B Q,e S O,c G D,v2,i9,h J B,e K Q,j J K,z7,j J L,f E K,v7]), ([K9,P B G I,A0,E3,L5,B0,N J R S,A1,R4,N D F K,U1,K2],[a0,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,b1,b4,d B F,e E O,e K K,b5,f E K,h L M,h L R,b9,w1,a S A,d O R,b7,n9,e T B,c S J,c3,g A Q,d D M,h O I,z8,f F G,g A M,y0,z4,w0,h J E,e A K,e E R,g E K,f O E,a L J,c G I]),
  ([M9,D4,J1,E1,A0,E3,B5,B0],[a0,a7,a9,a2,a6,b0,a4,a1,a3,b8,b L T,g D T,b1,b4,g E A,e7,b5,c5,b9,c4,b7,h J E,e T B,e E R,c S J,t2,f O D,g E I,c G E,a L E]), ([D4,B8,A1,A0,D7,E9,B2,L5,E3,B5,B0,R4,L1,G7],[a0,a7,a2,a6,b0,a4,a1,a3,c6,b8,y2,a T J,z7,y5,d B I,b4,a T I,c9,b S M,b5,w3,d B S,d6,i B S,c5,b9,c4,b7,e T B,d E D,c3,f T R,g A B,j J Q,j J R,e K Q,h J E,h J F,y0,i L O]),
  ([B8,E3,B0,A0,D7,B2,B5,G7,E5],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,c6,b8,b E I,j I E,j J O,e J J,f8,b4,b I F,b M T,b E K,i L B,f7,b5,b I E,a M J,a Q F,b9,j J E,b7,a O S,e T B,c T I,n3,c3,t3,b D F,j J S,g3,e S B,b K K,i D R,e R R,i9,d D R,h I M,h O L,h Q I,e E R,e K Q,g D T,g E A,g J D,t2,c E T,o9,g E I,f T Q,f J I,f O D]), ([M9,E1,N A F G,N G L Q,B5,A0,A1,E3,B0],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,b8,b L T,b M D,g D T,d O F,b1,b4,i A Q,g E A,g E F,e7,d B B,g J F,g E L,b5,h J E,e T F,w3,a K G,b9,e E R,d M S,b7,g J E,e T B,n9,t2,d E D,c3,g E I,f T R,g A Q,f O D,o9,a D D,f J I,c G K,d D R,g E K])
]
private def rsD21 : List (List Lit × List Cid) := [
  ([E1,E7,A0,G7,B0,B1,B5,I0,E3,N A F G,N G L Q,A1],[a0,a7,a9,a2,a6,b0,a5,a1,b8,b M D,j2,j K A,d O F,b1,b I F,e K Q,e8,e E O,h J D,h J E,a E S,h6,e7,h L F,t0,e T G,e I L,e I Q,n7,d6,i L B,h O F,d1,c J L,y5,e S B,h I M,i D R,i9]), ([G7,B0,A0,B5,B2,E5,E0],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,j I F,b1,b4,f7,b5,a Q F,j I G,j J D,c5,b E I,e E O,h B K,j J T,c4,a O E,b E K,e S J,b D O,i1,c S O,a E S,h Q T,a E R,a E Q,j K B,h L L,h L M,n7,d6,h O O,c9,c J L,y5,e S D,h O L,v2,i9]),
  ([B0,B2,A0,B5,E5,E0],[a0,a7,a9,a6,b0,a1,a3,c6,j K D,b1,e I R,g B K,g I M,e L O,g E L,e K K,e K Q,l0,e S O,h J B,v2,d L E]), ([B2,E0,B5,E5,A0],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,e6,j I F,j K E,b1,b4,b M T,a B F,c E L,c E O,c E Q,c E R,f7,b5,g I M,a T R,a Q F,g K L,c5,b9,c G E,c4,b7,a L G,e T B,a L F,c3,g J L,c K A,c7,c9,q2,g O R,g Q M,h J E,e I G,e K Q,g E E,i4,f J A,w3,w0,b A K,g L G,t7]),
  ([W5,P E G I,F0,K7,G4],[a4,c6,e6,h I T,h S O,g I J,e G M]), ([F3,I3,A0,E0,A1,B7],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,e6,a Q R,c E L,c E O,c E Q,c E R,g L D,b1,e I A,x2,g D K,g F A,i L F,e I G,g K L,a S L,e8,c5,b9,e J O,e L J,b F A,e G T,c4,b7,g T L,c1,b M E,c3,h9,g K J,c K A,c7,c9,q2,g O R,g Q M,h E G,h E T,h T B,c A B,e I E,h A M,f1,h6,j K G,w0,f J A,f J O,g G E,f M B,e B I]),
  ([X0,O7,B7,S6,K3,F0,I3,E0],[a0,a9,a2,a6,a5,a4,a1,a3,c6,b8,e6,f M B,b1,a T M,e I A,f M J,a S L,b9,f L J,b J M,b7,m3,c1,c3,g K J,c K A,i1,f J O,e F L,e I E,i7,h E T]), ([N K Q R,M5,B7,P E G I,F0,B0,A0,S6,I3,E0],[a0,a7,a9,a2,a6,b0,a8,a5,a1,a3,c6,e6,e I R,c D F,q2,d6,b1,a T M,e I S,e I T,g B K,e G S,e I A,x2,c D E,e J A,e1,d O R,i8,b9,i L B,d L E,b7,j5,e L Q,h M D,j K J,e B I,g G A,g G M,g G Q,d F Q,f G G,h E B,h E E,e G A,m3,y6,i7,e I I,f E S,d K G,n3,g G F]),
  ([F0,P E G I,I3,E0,B7,A0,B0,S6,I8],[a0,a7,a9,a6,b0,a8,a5,a4,a1,c6,e6,a I F,e I R,b1,i A Q,e I S,g B K,e G S,x2,a I E,c B O,e1,i8,i L B,d L B,a D B,c A I,j K K,i D R,c9,d L E,d F I,c7,e G A,g6,c F I,c G M,e9,f M B,e B I,g G G,g G M,d A D,f G F]), ([E7,R2,B0,Y3,P K Q S,G4,L1,A0,B5,F2,G5],[a0,a9,a2,a6,a8,a5,a4,a1,a3,b8,e6,a M S,h4,c T B,c D F,n7,b1,f6,d7,i6,a M Q,c9,h M S,i D A,e8,c B T,c R R,d A D,b T D,i D E,c1,f2,i B T,c3,i9,g A A,g I G,g J D,a G R,e I L,j K D,h O D,g F T,f1,h6,h I F,e0,t2,i E A,g G D,g0,h R J]),
  ([K9,K4,E2,A0],[a7,a5,a4,h K R,h O L,i D R,i9]), ([L0,G7,I3,E0,B0,B5,A0],[a7,a2,b0,a5,a4,a1,a3,b8,e6,y5,a Q R,b Q Q,d D I,m5,d M E,c A L,e G S,x2,e I G,d O S,h A T,i L B,c1,b D F,j K O,c3,j3,e F R,c G M,j K M,f M B,e B I]),
  ([E7,Y9,B4,G7],[a7,a D J,v1,z7,h A T]), ([D4,Y9,N J R S,B7,B1,K2,X0,B5,Y6,G7],[a0,a9,a2,a6,a4,a1,a3,b8,e6,b E T,z7,b1,b4,c I D,b5,b9,b7,c1,d E D,h8,c3,a Q T,g J A,e I E,f M D,h F A,h O I,m6,d I A,e G O]),
  ([X0,S0,B5,B0,O0,N J R S,B7,G7,O1,I3,E0],[a0,a7,a9,a2,a6,a5,a4,a1,a3,c6,b8,e6,f M B,b1,c9,b M T,e G S,e I A,d6,j K R,b9,e F L,e G B,b7,i1,c1,j K S,c3,v6,h M E,e F R,e J A,j3,c G R,c J O,g I T,f J S,f M D]), ([D9,S0,R2,B5],[a0,a7,a2,a6,a5,a4,a1,a3,b8,e6,g2,b4,b5,c5,b9,c4,b7,g G Q,c1,g B F,c3,n3,j3])
]
private def rsD22 : List (List Lit × List Cid) := [
  ([A5,A9,A1,N J R S,N D F K,K2,O1,B7],[a0,a9,a2,a6,a5,a4,a1,a3,b8,e6,d B Q,b1,b4,e F L,e F R,e G B,b5,i1,h L M,b9,h O I,a S A,b D L,b7,d D M,d I A,n9,c1,c3,e G O,g B M,m6,i8,f E R]), ([K9,O1,B0,S6,B4,G7,E7,F6,K2],[a0,a9,a2,a6,a5,a4,a1,a3,b8,b1,b4,h O L,b5,z7,h L M,b9,c S O,b7,c1,c3,g6,z8,f E T,g B J,i8]),
  ([P B I L,R2,P F J R,E7,B5,O0,B4,I8],[a0,a7,a2,a6,a4,a1,b8,e6,b4,i A A,c9,a L Q,g G O,b5,u9,h6,c5,e L S,c4,g G Q,c T Q,h L I,e G T,h4,h F Q]), ([X6,I8,B5,A0,A1,B7,I3,E0],[a0,a2,a6,b0,a5,a4,a1,a3,b8,e6,g L D,j K I,d O D,b Q G,e G S,e I A,e I B,x2,e8,b Q I,b9,b7,c1,b S B,d D R,d I F,w0,c3,b Q J,b G B,b J M,d M B,j K L,j K Q,b S K,c9,i B G,b S T,d6,c D E,i B S,i9,d B O,j K T,b O F,e B I,g F T,g G B,j L A,a M I,j L B,e I L,j L D,j L E,g B J,z8,g6,c S O,h L K,h M D,c A B,e J A,f1,a O D,d O E,d A J,h I F,g G I,g I G,c E T,o9,f S T,f J E,e A A]),
  ([B1,M2,A0,L1,K2,N F I M,E7,W5,F4,B4],[a9,a6,c6,b8,b1,z9,e R R,h Q S,c S O,h6,h L K,f1,c A B]), ([G7,E7,A0,W5,I3,E0,B0,B5],[a0,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,e6,a M M,a M G,g L B,j K Q,b1,b4,d7,a G G,e G S,e I B,x2,g F A,d A F,e S J,i A A,c9,f7,j K R,i B G,e L J,e G T,e I L,d6,g9,f M B,c D E,e B I,d D T,a L S,g F T,b S L,g F S,i B S,d I O,d B O,j L G,b K B,g3,h4,h F Q,f1,h6,h I G,h S O,h T A,b G I,h A M,n3,e B R]),
  ([E7,W5,A0,B0,B7,I3,E0,B5],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,c6,b8,e6,a Q R,g L D,j L I,b1,b R A,x2,e I G,a T M,e I R,e I S,e I T,f R K,g B K,e8,i L B,e J A,h4,d O R,e L G,a L Q,i8,e G T,j5,b K Q,e J B,h A M,b K G,b M E,j K G,c7,d K G,h9,f3,c9,e L S,q2,c A B,h F S,h E G,n3,i7,f E S]), ([L4,R0],[a0,b2,a9,a2,a6,a4,a1,a3,b8,e6,b1,b4,f R J,b5,e L G,b9,g J I,b7,h8,c1]),
  ([Y0,U3,B5,A5,A1,M3,W5,N E I M,B0],[a0,a7,a9,a2,a6,a5,a4,b8,e6,d I M,b R L,d I L,b1,b4,c R B,i1,d J T,c D S,b R M,b5,a G L,e F L,h G B,c D T,c5,e J I,d J O,h T D,c4,b A R,e J F,d E D,b A K,j L K,w3,c I D,f E B,e B B,f Q O,g A B,g2,h T B]), ([I5,B0,A1,A0,B5,A5,W5,M3,N E I M,L1],[a7,a9,a2,a6,a5,c6,b8,e6,f B M,f1,c D S,d I L,b1,d E E,d I S,d2,j L L,c D T,z9,c A D,e K T,h K O,h L A,e F R,e G F,d F D,j3,h A L,i Q Q,n3,g J A,g J F,c I D,w3,f D R,f T R,e A O]),
  ([E0,B5,A0,E5],[a0,a9,a2,a6,b0,a8,a5,a4,a1,a3,c6,b8,e6,j I F,j K F,b1,f6,a G F,e I A,x2,g D K,g E M,g F A,f7,e8,b9,e J O,e L F,e L J,j K I,j L F,e G T,b7,j L J,h T D,j L M,d E D,h6,g T Q,h Q S,h S O,h T A,g8,z9,o9,i1,e F O,h M O,d G A,g B D,g J G,g G L,f M E,e B I]), ([L4,V1,A0,P A D G],[a0,a7,a2,a6,b0,a4,a1,a3,b8,e6,j L K,b4,d J R,e D O,b5,f M E,y0,c5,b9,e B I,c4,b7,g G Q,c1,g B G,h8]),
  ([K7,J3,Q1,J1,A0,N F G O,J7],[a7,a9,a6,b0,a8,a5,a4,c6,h M O,b1,h Q L,h O S,b M T,e F F,e L J,b K R,f Q A,g F E,b K K,a L G,g3,c G E]), ([P G O R,J1,D4,A5,J3,Q1,P G I O,A0],[a9,a2,a6,b0,a4,c6,b1,b4,e F F,e L J,b5,a F G,g F E,f F R,a L G,o7,c G E,f Q A]),
  ([Y0,A5,A1,B5,A0,J7,B7],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,b8,e6,b1,b4,n1,b K B,z8,i1,c7,d J T,a F O,b5,c D K,e8,g3,a L T,e F L,e F M,e F O,f Q F,c9,h G M,c5,b9,b I L,z4,d K O,d E J,b7,e G R,b B M,c1,d E D,d I F,e J I,g8,t7,o9,b A K,j L Q,w3,c I D,f T R,f E B,e B F,g B D,d G A,j L R,j L S,h6,j L L,j L M,f B K,e B D,b Q E,g A B]), ([V2,K9,B1,A1,A0,D7,V0,A5,B7,K1],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,c6,b8,e6,c F E,b J J,f8,b4,d F G,t8,z9,b M T,h K Q,b5,h K O,a T S,j L O,h L L,b9,n7,b7,h G Q,o4,c1,d I F,h8,c3,g B F,g B G,n3,d A D,c9,d6,g O A,j L B,n9,i D M,g B M,h D D,d D K])
]
private def rsD23 : List (List Lit × List Cid) := [
  ([K4,D7,A0,R3,K9],[a5,a4,a3,h O L,e L D,i9,v2]), ([K9,Q1,B7,A0,A1,A5,J7,B1],[a0,b2,a9,a2,a6,a4,a1,c6,b8,e6,b J J,b1,b4,c R G,d F G,h O S,b O G,g K D,a F O,b5,e F Q,e F S,e F T,d E E,d E G,d2,h6,e J A,h L L,h L S,h9,h R Q,a T K,a T Q,n7,f2,h O O,j M A,a K T,a L Q,i8,e A S,e L S,f E R,c G F,c A B,j M B,y5,d1,d6,h D M,h L K,j L B,m6,c G A,i D M,e G O,e K S,d G R]),
  ([Q1,I5,A1,A0,A5,B5,J7,B7],[b2,a9,a2,a6,b0,a8,a5,c6,b8,e6,f B F,j L T,c D S,b1,n1,a F O,e G E,d E E,d I S,d2,b J J,z9,j M D,c D T,e8,b J O,e F R,i L D,i Q Q,c D J,b I L,e T S,j3,j L M,n3,d I F,g I T]), ([G9,A5,A1,A0,B7,J7,B5],[a0,b2,a2,a6,a8,a4,a1,a3,c6,b8,e6,j L T,d L M,b4,t8,g K D,a F O,b J J,h D F,b5,b9,b7,o4,c1,c K K,d G A,c3,h M B,a F D,b E F,e G F,g B E,e I I,n7,e F R,i8,e L O,h Q K,a D F,f E R,c G F,j M B,d F I,c9,d6,h D M,h L M,m6,a S D,c G A,e G O,j L B,d G R,i D M,e K S]),
  ([A5,B5,A0,J7,A1,B7],[a0,a9,a2,a6,b0,a5,a4,a1,a3,c6,b8,e6,j L T,j M F,b1,b4,a F O,z9,j M D,j M E,b5,e J A,e F R,h6,b9,h G S,b7,c1,d A J,c3,f T O,j3,a L D,c J O,n3,e L F,h Q S,d I F,f J S,g I T,j L A,f M D,e B I]), ([B1,J7,A0,A9,E7,A1,B7],[a0,a7,a9,a2,a6,b0,a4,a1,a3,c6,b8,e6,b1,b4,d A B,h G E,h D F,b5,c8,b9,c T G,b7,b E O,c1,h L L,h8,c3,n7,g K J,g6,h G Q,h O O,c E L,c G M,c S O,c T B,h L M,h A T,d6,c9,y5,i E D,g B K,f2,i8,g F F,d A D,f G F,f K L,e L K,y1,v2,e B I,l9,g G M]),
  ([P J R S,D7,A0,B0,E6,J7,F1,J3,X8],[a0,b2,a9,a2,a5,a4,a1,a3,c6,i D M,f8,i B F,t8,h B T,h D D,z3,n3,b9,b7,o4,d B L,f R K,g B K,e L G,i8,h A M,f E S]), ([N J R S,E6,J3,B0,J7,Y0],[b2,a9,a6,a5,a4,a1,c6,d K G,b1,h G F,h G J,d B O,n3,f R K,g B K,e L G,i8,h A M,f E S]),
  ([B5,E5,A0],[a0,a9,a2,a6,a5,a4,a1,a3,c6,b8,e6,j I F,j L O,b1,b4,t8,d A B,f7,b5,j M G,b9,a M K,b7,j M I,o4,c1,b K B,z8,c7,d J T,d K E,h8,g3,c9,b S M,h4,q2,b F B,h E K,h D B,i7,i L F,t2,j M K,j M J,e L O,f B G,g B J,g B Q,h A M,w0,l4,e S M,h T L,f T E,e A E]), ([N B F L,F9,B7,A1,K1,G5],[a0,a2,a4,a1,b8,e6,f5,h8,c3,g A T,u4,d A D,n9,c9,g O T,d6]),
  ([P B F L,D7,A0,N B F I,Q1,M1],[a0,a9,b0,a5,a3,a L I,f8,e L F,e A S,c G D,f A A,h R A,v2,i9]), ([J7,P J R S,D2,A0],[a0,b2,a9,a2,a6,a5,a4,a1,a3,b8,e6,c B J,b1,b4,d A B,b L S,t8,c B K,e F A,e L B,t9,e R T,f A J,h K J,m0,b5,b L R,h G Q,f F I,a M G,b E M,i D M,f2,b9,j M O,e F O,b7,d E L,i1,f A K,o4,e T J,h8,c3,g A T,h G O,c I D,d A D,d A E,i D K,c9,b S M,c D O,d6,f A G,e T L,g O A,c B D,n9,f A O,f R G,d G F,d D K,f F L,h B I,n3]),
  ([X8,F9,P F O T,E0,D9,A0,P J R S],[a9,a6,a1,e6,f A G,i B S,b1,c S R,x2,e G K,c T Q,h B K]), ([N I J R,D7,A0,N D I K,N A F I],[a0,a3,j1,b S L,f A A,d D T,v2]),
  ([P J R S,D2,A0,X8],[a0,a9,a2,a6,a5,a4,a1,a3,b8,e6,j M Q,e S S,f A G,i B S,i B F,b1,i D G,x2,z3,e R T,h K J,h R R,c I A,b9,c S R,j M R,b7,e B K,l8,f A K,i1,f A O,c3,e T M,c B D,b R I,c B E]), ([A2,V8,N A I L,Y8,B7,V2],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b8,e6,f L E,j G E,f L O,b1,b4,n3,f I K,b5,d A F,b9,b G I,b7,h B J,c1,d D R])
]
private def rsD24 : List (List Lit × List Cid) := [
  ([P F O R,E0,B7,A0],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,b8,e6,b1,b4,e F D,e L F,e S J,d7,b5,f O Q,g E M,g E T,h B K,g9,b9,a Q F,g I S,a Q D,b7,d A I,c1,c S J,d A J,d E D,c3,g E R,g I Q,a K L,o9,f0,j O A,w3,f T J,f O J,c F S,f J E,b G F,d D R,b G L,h B J]), ([P G J R,I5,A0,A5,N E F M,E4,F4],[e6,h F F,h F J,h S E,e G K]),
  ([N F O T,M4,N E F M,A0,I5,D2],[a9,a5,a1,h S E,h R R,h F G,i D Q,i9]), ([M4,F4,A0,A5,D2],[a9,a6,a5,a1,a3,b8,e6,b1,h R D,f A J,l7,h6,e G G,j O E,e G K,h B L,h F K,v2,i9]),
  ([E0,A5,B7,A0,D2],[a0,a7,b2,a9,a2,a6,a8,a5,a4,a1,a3,b8,e6,j O B,a S L,b1,b4,b L S,d7,h R D,j O F,d D B,e F A,e L B,f A J,h K J,l7,b5,b L R,g9,d I S,h6,e F O,e G G,c5,j M O,j M S,d E L,c4,g A T,j M T,e T J,h R E,c I D,d G E,f F L,n3,j O D,d D M,j M M,d R A,d R F,h B K,c T Q]), ([A7,D2,A0,B7],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,b8,e6,a S L,b1,b4,b L S,a S O,d D B,e F A,e L B,e R T,f A J,h K J,b5,b L R,d A T,c G D,f R F,c S R,c5,b9,j M O,j M T,d A F,e F O,j O G,c4,b7,b I Q,d E L,d A A,f2,f A K,g B A,e T J,f F I,c I D,d A D,c S J,d E D,a Q S,c9,w3,d6,g A B,h E L,a O O,n9,f R G,d D M,h G J,n3,f F L,g A S,d G E,d G I,d I F,h R E,e A T,e F D,g E S,f O K,a L J,c G I]),
  ([E5,A0],[a0,a7,b2,a9,a2,a6,b0,a8,a5,a4,a1,a3,b8,e6,j M L,b1,b4,b Q D,d7,b L S,e F A,f7,e L B,f A J,m0,b5,c D K,b L R,g9,j O I,b9,j M O,j M S,e T T,f A A,h J T,b7,f A G,d J D,v2,e T J,f A K,g B A,i9,c S J,d E D,h8,c3,h R A,g A T,e F D,e L F,j O B,a F E,d A A,h G M,f F I,a Q S,c I D,d A D,w3,f A D,i4,g A B,d6,g E Q,g Q O,n9,u4,d D M,h G J,n3,f F L,f L A,d G I,d I F,f O K,g E S,c G I,a L J]), ([P F O R,A0],[a9,a6,b0,a4,a1,e6,j O J,b1,e Q J,a G D,g L R,c Q O,j O B]),
  ([J6,K2,A0,A7,A2],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,b8,e6,j O J,b1,b4,b B E,a G D,a G G,o8,g L I,b5,b B D,c Q O,e8,a G K,d R O,c5,d T K,b I K,d T M,c4,a G J,d R K,g T T,n8,t4,h6,h B K,h B Q,h J Q,h J S,d R A,w4,i D G,i D Q,g R E,c S R,c T I,i9,e R T,t3,h I J,a S M,d K T,t0,b A G,a I I,h J R,a I M,c L S,f0,g G R,g R D,d K G]), ([G5,P G J R,B3,F3,A0,K2,B7],[a0,a7,a9,a2,a6,b0,a5,a4,a1,a3,b8,e6,j O J,g K M,b1,b4,a G G,c F E,x0,f S I,a I Q,b5,c O L,c5,b9,g8,c4,b7,c1,c3,f S R,g I Q,c G I,h J E,d R L,e E R,g L G,z1,w0,f S M,c R B,g J L,h O I,c L S,f O F,h M D,f J R,g L F]),
  ([R0,F3,L5,B3],[a7,c6,a R O,g J K,h K A,t5]), ([K1,A0],[a0,b2,a9,a2,a6,a5,a4,a1,a3,b8,e6,j O J,j O K,x1,b1,b4,a G D,a G G,b G S,b Q B,b5,g I D,a K F,b9,y3,c Q Q,c Q R,b7,h M K,c9,c1,d6,c3,j O L,a I S,c O B,f S R,j O I,a I R,j G E,c T I,n3,t3,b G I,j3,j G K,l3,j O O,a I L,f0,g I Q,j O M,e T F,b R G,c S B,h T E,c B D]),
  ([B7,A0],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,c6,b8,e6,j O J,j O K,j O Q,b1,b4,b Q D,a G G,c F E,x0,c O B,b G F,h B D,b5,b F T,b G L,c5,b9,t3,c4,b7,h R E,c1,b L F,h A L,c3,b6,j G K,f S R,f S S,l3,c R R,j O O,c9,a I L,c S D,f0,g I Q,j O M,e T F,b R G,c S B,h T E,c B D]), ([A0],[a0,a7,b2,a9,a2,a6,b0,a5,a4,a1,b8,e6,j O J,j O Q,j O R,b1,b Q D,a G D,a G G,b G F,o8,x8,g L I,c Q O,g K Q,b F T,e8,a G K,b I E,t3,b I K,e J O,e I E,g T T,t4,g J M,h6,h B K,a E I,y3,d R A,d R K,d R O,g K O,h J Q,h J S,e S I,i D Q,g R E,i9,d M A,g R F,h Q M,h J R,c J D,j O L,h I I,d6]),
  ([J6],[a0,a7,a9,a2,a6,b0,a5,a4,a1,b8,e6,j O S,b1,i A Q,v9,d O T,u9,l5,d Q R,x8,f7,g L I,d Q I,c9,e R F,a G D,a G G,e I G,c K L,c R R,d D I,c7,c3,g K Q,f T M,b I E,h B K,h J E,e I E,f J Q,g J L,g J M,y3,c I T,a A R,d R A,d R M,w1,g I G,h J J,h J K,a J T,h R B,c Q A,e R T,c K F,h M R,a E A,c I G]), ([B5,E3,A2],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b8,e6,j O S,j O T,b1,i A Q,i6,v9,u9,d Q R,a Q G,e E O,d Q I,d Q L,c9,e T B,e T D,c R R,d D I,c7,c3,g J D,g J L,f F E,c L T,f S F,h M R,h Q F,h J K,g L F,d R M])
]
private def rsD25 : List (List Lit × List Cid) := [
  ([E3,A2],[a0,a9,a2,a6,a5,a4,a1,b8,e6,j O S,j O T,j Q A,b1,u9,d Q R,b L S,e R T,h B K,c9,e T B,b L R,d R A,c R R,d D I,c3,f S R,g I G,f E Q,e E K]), ([A2],[a0,a9,a2,a6,a5,a4,a1,b8,e6,j O S,j Q B,b1,b4,d J J,v9,u9,d Q R,b5,x7,c9,c1,c R R,d D I,m5,c7,c3,q0,g I Q,g6,d R F,f F I,h G L,e F A,a Q A,g A A,j3,g F G,d Q T,b M L,c S Q,c T F,h O K,b E O]),
  ([E7,B3,I3,D1],[a0,a7,a9,a2,a6,a8,a5,a4,a1,a3,b8,j O S,j O T,j Q D,a M E,c G M,c S Q,b1,i A Q,i6,v9,u9,d Q R,n1,a M B,d Q I,d Q L,h O K,c9,c1,e8,c E L,l1,d D I,c3,e I L,e I O,e3,g I G,h O B,i B L,a Q O,d O Q,h Q F,i B M,b F M,e J A,e K E,e D I,b F L,c F I,h J I,w1,g R I,g A Q,c F B]), ([B5,I3,D1],[a0,a9,a2,a6,a5,a4,a1,b8,e6,j O S,j O T,j Q D,b1,i1,d L R,v9,u9,d Q R,c9,c1,d D I,m5,c3,e G O,g J D,g K J,j3,j Q E,e F R,e G L,h O K,a S F,b D S,a S E,d3,c F B,f E R,g B M,i8]),
  ([L7,Q1,N B F G],[a0,a9,a2,a6,a5,a4,a1,b8,j O S,j Q D,c G B,b1,u9,d Q R,a B F,e A S,c9,c1,g F J,d D I,c3,a S E,u4,c F B]), ([Y9,X7],[a0,a9,a2,a6,a5,a4,b8,e6,j O S,b1,d2,v9,u9,c9,c K L,m5,f J Q,e G O,e I E,d3,h I B]),
  ([B4],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b8,e6,j O S,j O T,j Q D,b1,i A Q,i6,v9,u9,d Q R,d Q I,d Q L,c9,c1,c K L,d D I,c7,h8,c3,f J B,g I Q,g6,j Q F,a S L,b E G,e L B,f A I,f A L,t2,g I G,j Q I,f E L,e A S,g A T,u4,d A D,c F B,g R R,g S R,h R K,g E Q,e B Q,e B A,h B L,d Q J]), ([A5],[a0,a7,a9,a2,a6,a5,a4,a1,e6,j O S,j O T,j Q D,j Q J,b1,i A Q,v9,u9,a Q G,e K K,h B K,d Q I,c9,a O E,e G J,d D I,b E I,h A O,h R K,f R E,g R R,c F B]),
  ([D2,P B E O,P I L R],[a0,a7,b2,a9,a2,a6,a5,a4,a1,a3,b8,j O S,j Q J,j Q K,b1,b Q D,i A Q,b L S,u9,d Q R,e R T,e S T,d Q I,b L R,c9,e T B,c S R,h J K,d D I,c3,f A A,h J T,g I G,d Q J,b D E,e K E,e A L,c F I]), ([Q1,P B E O,P E O S,B3,N B F G],[a0,a9,a2,a6,a8,a5,a4,a1,a3,b8,j O S,j O T,j Q D,j Q J,j Q G,b1,c R B,i6,v9,u9,d Q R,n1,a Q G,e K K,d Q L,h O K,c9,e T B,e8,e T D,c K L,c3,d O Q,g J L,c E L,e I L,e I O,e J A,h O B,f J T,i B M,f E K,e A L]),
  ([N B D G],[a0,a7,a9,a2,a6,a5,a4,a1,a3,b8,j O S,j O T,j Q D,j Q J,b1,f0,i A Q,i6,v9,u9,d Q R,c F B,a Q G,d Q I,d Q L,c9,e T B,g R R,e T D,c K L,c7,c3,h J K,g S R,f J B,g J L,g E E,a G O,j Q L,g J D,j Q M,h Q F,a S E,a S F]), ([G9],[a0,a2,a6,a5,a4,a1,a3,b8,j O S,j O T,j Q J,j Q O,d L M,i6,v9,u9,d Q R,a Q G,b I F,e K K,d Q L,c9,e T B,b I E,e T D,d D I,c7,t2,c3,h Q F,a S K,g A Q,g J L,w1,c I G,f E K]),
  ([],[a0,a9,a2,a6,a5,a4,a1,b8,j O S,j O T,j Q J,j Q K,j Q O,d5,b1,u9,d Q R,a Q G,b I F,e K K,c9,e T B,b I E,c K L,d D I,c7,c3,g A Q,g I G,g J L,w1,e K E,a G Q,c F J,e J A,e R T,f J T,g J D,f E K])
]

private def rupStepsD : StepTree := .node (.node (.node (.node (.leaf rsD0) (.node (.leaf rsD1) (.leaf rsD2))) (.node (.leaf rsD3) (.node (.leaf rsD4) (.leaf rsD5)))) (.node (.node (.leaf rsD6) (.node (.leaf rsD7) (.leaf rsD8))) (.node (.node (.leaf rsD9) (.leaf rsD10)) (.node (.leaf rsD11) (.leaf rsD12))))) (.node (.node (.node (.leaf rsD13) (.node (.leaf rsD14) (.leaf rsD15))) (.node (.leaf rsD16) (.node (.leaf rsD17) (.leaf rsD18)))) (.node (.node (.leaf rsD19) (.node (.leaf rsD20) (.leaf rsD21))) (.node (.node (.leaf rsD22) (.leaf rsD23)) (.node (.leaf rsD24) (.leaf rsD25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_D : checkProof initClausesD origSpecsD rupStepsD = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [P Q R S] := ⟨P Q R S, List.Mem.head _, p4.1⟩
  have he5 : EvalCl fn [P M O Q] := ⟨P M O Q, List.Mem.head _, p4.2⟩
  have he6 : EvalCl fn [N O R S,N D E F] := by by_contra hne; exact p5 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N O R S] := ⟨N O R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 13 14 <;> first | rfl | exact absurd hv p6⟩
  have he8 : EvalCl fn [P L O R] := ⟨P L O R, List.Mem.head _, p7⟩
  have he9 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p8.1⟩
  have he10 : EvalCl fn [P I O R] := ⟨P I O R, List.Mem.head _, p8.2⟩
  cases hsp1 : fn 6 9 10 with
  | true =>
    have hsp1E : EvalCl fn [P I L M] := ⟨P I L M, List.Mem.head _, hsp1⟩
    cases hsp2 : fn 5 6 9 with
    | true =>
      have hsp2E : EvalCl fn [P G I L] := ⟨P G I L, List.Mem.head _, hsp2⟩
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
      have hsp2E : EvalCl fn [N G I L] := ⟨N G I L, List.Mem.head _, hsp2⟩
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
    have hsp1E : EvalCl fn [N I L M] := ⟨N I L M, List.Mem.head _, hsp1⟩
    cases hsp3 : fn 7 8 10 with
    | true =>
      have hsp3E : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, hsp3⟩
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
      have hsp3E : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, hsp3⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1.main
