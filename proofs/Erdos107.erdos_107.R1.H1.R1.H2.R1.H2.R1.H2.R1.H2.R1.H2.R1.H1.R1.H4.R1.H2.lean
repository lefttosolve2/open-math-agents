import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2260 original clauses, 568
learned clauses, 17243 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [N D J K], [N J K M], [N F M Q]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2T A B D E, .m3T A B D E, .m3F A B D F, .m3T A B D F, .m3T A B D J, .m1T A B E F,
  .m2F A B E F, .m3F A B E F, .m3T A B E F, .m1F A B E G, .m1T A B E G, .m3T A B E G, .m2T A B E I, .m3T A B E I,
  .m1F A B E J, .m3T A B E J, .m3F A B E Q, .m1T A B F G, .m3T A B F G, .m2T A B G I, .m1F A B G J, .m3F A B J Q,
  .m3F A D E F, .m1F A D E G, .m3F A D E G, .m3F A D E I, .m3F A D E J, .m1F A D F J, .m2T A D F J, .m3F A D F J
]
private def sp1 : List (OrigSpec) := [
  .m2F A D F M, .m2T A D F M, .m3F A D F M, .m3T A D F M, .m3F A D F Q, .m1F A D G J, .m3F A D G J, .m1F A D I J,
  .m3T A D J L, .m3F A D J Q, .m3F A D M Q, .m1T A E G I, .m3F A E G I, .m1F A E G J, .m1F A F I J, .m3F A F J K,
  .m3F A F J M, .m3F A F M O, .m3F A F M Q, .m3T A G I L, .m1T B D E F, .m2F B D E F, .m2T B D E F, .m3T B D E F,
  .m1T B D E G, .m3T B D E G, .m2T B D E J, .m1T B D E M, .m3T B D E M, .m1T B D E Q, .m1T B D F G, .m3F B D F G
]
private def sp2 : List (OrigSpec) := [
  .m3T B D F G, .m1F B D F J, .m2T B D F J, .m3F B D F J, .m3T B D F J, .m3F B D F K, .m1T B D F M, .m2F B D F M,
  .m3F B D F M, .m1T B D F Q, .m3F B D F Q, .m3T B D F Q, .m1F B D G I, .m2T B D G I, .m1F B D G J, .m3F B D G J,
  .m3F B D G K, .m3F B D G M, .m1F B D I J, .m2F B D J K, .m3F B D J K, .m3F B D J M, .m2F B D J Q, .m3F B D J Q,
  .m3F B D M Q, .m3F B D Q R, .m1T B E F G, .m3T B E F G, .m1F B E F I, .m1T B E F J, .m2F B E F J, .m3F B E F J
]
private def sp3 : List (OrigSpec) := [
  .m3T B E F J, .m2F B E F M, .m2T B E G I, .m3T B E G I, .m1T B E G J, .m2F B E G J, .m3F B E G J, .m3T B E G J,
  .m3F B E G L, .m3F B E G Q, .m1F B E I J, .m2F B E I K, .m2T B E I K, .m1T B E I L, .m3F B E J M, .m1F B E K M,
  .m2F B F G I, .m3F B F G I, .m3T B F G K, .m3F B F J M, .m3T B F J M, .m3F B F M Q, .m1F B G I J, .m1F B G I K,
  .m1T B G I L, .m3T B G I L, .m2F B G J K, .m3F B G J L, .m1F B G L M, .m2T B I J K, .m3T B I K L, .m1F B I K M
]
private def sp4 : List (OrigSpec) := [
  .m2F B I K M, .m3F B I K M, .m3T B J K L, .m3F B J K M, .m1F D E F I, .m1F D E F J, .m2F D E F J, .m1F D E F M,
  .m2F D E F M, .m3F D E F M, .m1F D E F Q, .m1F D E G J, .m3F D E G J, .m1F D E G L, .m2F D E G M, .m2F D E G Q,
  .m3F D E G Q, .m1F D E I J, .m1F D E I M, .m1F D E J K, .m1F D E J M, .m2T D E J M, .m1F D E J Q, .m1F D E K M,
  .m3F D E K Q, .m1F D E M Q, .m2F D E M Q, .m3F D F G I, .m3F D F G J, .m3T D F G K, .m3F D F G M, .m1F D F I J
]
private def sp5 : List (OrigSpec) := [
  .m1F D F I K, .m3T D F I K, .m1F D F I M, .m3T D F I M, .m1F D F J K, .m2T D F J K, .m1F D F J M, .m2T D F J M,
  .m3F D F J M, .m1F D F J O, .m1F D F J Q, .m1F D F K M, .m2F D F K Q, .m3F D F K Q, .m1F D F M O, .m2F D F M O,
  .m3F D F M O, .m2F D F M Q, .m3F D F M Q, .m1F D F M R, .m3F D F Q R, .m3F D G I J, .m2T D G J K, .m3T D G J K,
  .m2T D G J L, .m3T D G J L, .m2T D G J M, .m2T D I J K, .m1F D I J L, .m1F D I J M, .m1F D I J O, .m2F D J K M
]
private def sp6 : List (OrigSpec) := [
  .m3F D J K M, .m1F D J K O, .m3F D J K O, .m1F D J K Q, .m3F D J K Q, .m2F D J M O, .m3F D J M O, .m1F D J M Q,
  .m2F D J M Q, .m3F D J M Q, .m3F D J O Q, .m1F D K M Q, .m3F D M O R, .m2F D M Q R, .m3F D M Q R, .m2F E F G I,
  .m3F E F G I, .m2T E F G L, .m3F E F G M, .m2F E F I L, .m2T E F I L, .m3T E F I L, .m2T E F I O, .m3T E F I O,
  .m2F E F J K, .m1T E F J L, .m3F E F J L, .m1F E F J M, .m2F E F J M, .m2T E F J M, .m3F E F J M, .m2T E F K L
]
private def sp7 : List (OrigSpec) := [
  .m1F E F K M, .m3F E F K M, .m1F E F L M, .m3F E F L M, .m2F E F M Q, .m3F E F M Q, .m3F E F O Q, .m3F E F Q R,
  .m1F E G I J, .m3F E G I J, .m2T E G I L, .m3T E G I L, .m1F E G I O, .m1F E G J K, .m2F E G J K, .m2T E G J K,
  .m2T E G J L, .m3T E G J L, .m1F E G J M, .m2T E G J M, .m3T E G K L, .m1F E G K M, .m1F E I J K, .m2T E I J K,
  .m1F E I J L, .m2T E I J L, .m1F E I J M, .m1F E I J O, .m3T E I K L, .m2F E I K M, .m1T E I K O, .m3T E I K O
]
private def sp8 : List (OrigSpec) := [
  .m3F E I L M, .m3T E I L O, .m1F E I M Q, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m2F E J K M, .m3F E J K M,
  .m3T E J M O, .m1F E J M Q, .m3F E J M Q, .m1F E K M O, .m2T E K M Q, .m3F E M O R, .m1F F G I J, .m3F F G I J,
  .m1F F G I K, .m3F F G I K, .m1F F G I L, .m2T F G I L, .m3F F G I L, .m1F F G I R, .m1F F G J K, .m1F F G J L,
  .m1F F G J M, .m2F F G J M, .m1F F G J Q, .m2F F G K L, .m3T F G K L, .m1F F G K M, .m3F F G K M, .m1F F G K Q
]
private def sp9 : List (OrigSpec) := [
  .m1F F G M O, .m1F F G M Q, .m2T F I J L, .m3T F I K L, .m2F F I K M, .m3F F I K M, .m2F F I L M, .m2T F J K L,
  .m3T F J K L, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m3F F J K O, .m1F F J K Q, .m3T F J K Q,
  .m1F F J M O, .m1T F J M O, .m2F F J M O, .m2T F J M O, .m3F F J M O, .m1F F J M Q, .m2T F J M Q, .m3T F J M Q,
  .m1F F J O Q, .m3F F K L R, .m2T F K M O, .m1F F K M Q, .m2T F K M Q, .m3T F K M Q, .m2F F K Q R, .m3F F K Q R
]
private def sp10 : List (OrigSpec) := [
  .m3T F L M O, .m2F F M O Q, .m3T F M O Q, .m1F F M O R, .m3F F M O R, .m1F F M Q R, .m2F F M Q R, .m3F F M Q R,
  .m2F F M Q S, .m3F F M Q S, .m1F F M Q T, .m2F F M Q T, .m3F F M Q T, .m2F F M R S, .m2F F M R T, .m3F F M R T,
  .m2F F M S T, .m3F F Q R T, .m3F F Q S T, .m1F G I J K, .m2T G I J K, .m3T G I J K, .m1F G I J L, .m2T G I J L,
  .m2F G I J M, .m3F G I J M, .m3F G I J O, .m1T G I K L, .m2T G I K L, .m3T G I K L, .m2F G I K M, .m3F G I K M
]
private def sp11 : List (OrigSpec) := [
  .m1T G I K O, .m3F G I K O, .m3F G I L M, .m1F G I L O, .m1T G I L O, .m2T G I L O, .m3F G I L O, .m3T G I L O,
  .m3T G I M O, .m2T G I O R, .m3T G I O R, .m2T G J K L, .m3T G J K L, .m1F G J K M, .m2F G J K M, .m3F G J K M,
  .m2T G J K O, .m3F G J K O, .m3F G J L M, .m2T G J L O, .m2F G J M Q, .m3F G J M Q, .m2F G K L M, .m1F G K L O,
  .m3F G K L O, .m2T G K M O, .m3T G K M O, .m2T G K O R, .m3T G K O R, .m3T G L M O, .m1T G L O R, .m3T G L O R
]
private def sp12 : List (OrigSpec) := [
  .m3F G M Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m1T I J K O, .m2T I J K O, .m3T I J K O, .m1T I J K Q,
  .m1T I J K R, .m1T I J L O, .m2T I J L O, .m2T I J L R, .m1T I J M O, .m2T I J M O, .m3T I J M O, .m2T I J M Q,
  .m3T I J M Q, .m2T I J O R, .m1T I J O S, .m2T I J R S, .m2F I K L M, .m1T I K L O, .m2F I K L O, .m2F I K L R,
  .m1T I K M O, .m2T I K M O, .m3T I K M O, .m1F I K M Q, .m1T I K M Q, .m3T I K M Q, .m3T I K M R, .m2T I K O R
]
private def sp13 : List (OrigSpec) := [
  .m3T I K O R, .m2T I K O S, .m3T I K O S, .m3T I K Q R, .m1T I L M O, .m2T I L M O, .m3T I L M O, .m3T I L M R,
  .m3T I L O R, .m2T I L O S, .m3T I L O S, .m1T I O Q R, .m3T I O Q R, .m1T J K L M, .m1T J K L O, .m3T J K L O,
  .m3T J K L Q, .m1F J K M O, .m2F J K M O, .m3F J K M O, .m1F J K M Q, .m2F J K M Q, .m2T J K M Q, .m3F J K M Q,
  .m1F J K M R, .m2F J K M R, .m3F J K M R, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m1F J K O Q, .m3F J K O Q
]
private def sp14 : List (OrigSpec) := [
  .m1F J K O R, .m1F J K Q R, .m2F J K Q R, .m2F J K Q S, .m2F J K Q T, .m1F J K R S, .m3F J K R S, .m1F J L M S,
  .m2T J L O R, .m3T J L O R, .m2F J M O Q, .m3F J M O Q, .m3T J M O Q, .m3F J M O R, .m2F J M Q R, .m2F J M Q S,
  .m3F J M Q S, .m2F J M Q T, .m3F J M Q T, .m3T J O Q R, .m2F K L M Q, .m2F K L O Q, .m2F K L O R, .m2F K L O S,
  .m2F K L R S, .m1T K M O Q, .m2F K M O Q, .m3F K M O Q, .m2T K M O R, .m3T K M O R, .m2T K M O S, .m1T K M Q R
]
private def sp15 : List (OrigSpec) := [
  .m2F K M Q R, .m2T K M Q R, .m3F K M Q R, .m3T K M Q R, .m1T K M Q S, .m2T K M Q S, .m3F K M Q S, .m3T K M Q S,
  .m2T K M R S, .m2T K O Q R, .m3T K O Q R, .m1T K O Q S, .m2F K O Q S, .m2T K O R S, .m3T K O R S, .m2T K O R T,
  .m3T K O S T, .m2F K Q R S, .m2T K Q R S, .m1T L M O R, .m2F L M O R, .m2T L M O R, .m3T L M O R, .m1T L M Q R,
  .m1T L O Q R, .m3T L O Q R, .m3T L O R T, .m2T L O S T, .m2T M O Q R, .m3T M O Q R, .m2F M O Q T, .m2T M O Q T
]
private def sp16 : List (OrigSpec) := [
  .m3F M O Q T, .m3T M O Q T, .m2F M O R S, .m2F M O R T, .m3F M O R T, .m3T M O R T, .m2F M O S T, .m2T M O S T,
  .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m2F M Q S T, .m2T M Q S T, .m3F M Q S T, .m2T M R S T, .m2F O Q R S,
  .m2T O Q R S, .m3T O Q R S, .m3T O Q R T, .m2T O Q S T, .m1F O R S T, .m2F O R S T, .m3F O R S T, .m3T O R S T,
  .m1F Q R S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J
]
private def sp17 : List (OrigSpec) := [
  .k5 A B D E K, .k5 A B D E L, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F M, .k5 A B D F Q, .k5 A B D G I,
  .k5 A B D G J, .k5 A B D J L, .k5 A B E F G, .k5 A B E F K, .k5 A B E F L, .k5 A B E F M, .k5 A B E G I, .k5 A B E G L,
  .k5 A B E G O, .k5 A B E I L, .k5 A B E I O, .k5 A B E J L, .k5 A B E J O, .k5 A B E K L, .k5 A B F G K, .k5 A B F G L,
  .k5 A B F K L, .k5 A B F K O, .k5 A B G I L, .k5 A B G I O, .k5 A B G K L, .k5 A B G L S, .k5 A B I K L, .k5 A B I L O
]
private def sp18 : List (OrigSpec) := [
  .k5 A B J K L, .k5 A D E F G, .k5 A D E F L, .k5 A D E G I, .k5 A D E G L, .k5 A D E I L, .k5 A D E I O, .k5 A D E J L,
  .k5 A D E J O, .k5 A D F G L, .k5 A D F I L, .k5 A D F I O, .k5 A D F I R, .k5 A D G I L, .k5 A D G I O, .k5 A D G J L,
  .k5 A D G K L, .k5 A D G L O, .k5 A D G L R, .k5 A D I L O, .k5 A D I O S, .k5 A D J M O, .k5 A D L O R, .k5 A D M Q R,
  .k5 A E F G L, .k5 A E F I L, .k5 A E F I O, .k5 A E F K L, .k5 A E F M O, .k5 A E G I L, .k5 A E G I O, .k5 A E G I R
]
private def sp19 : List (OrigSpec) := [
  .k5 A E G K L, .k5 A E G L O, .k5 A E G R S, .k5 A E I K L, .k5 A E I L O, .k5 A E I O S, .k5 A E J K L, .k5 A F G K L,
  .k5 A F G L O, .k5 A F G M O, .k5 A F I K L, .k5 A F I R S, .k5 A F J K L, .k5 A F J K O, .k5 A F J O R, .k5 A F M O R,
  .k5 A G I K L, .k5 A G I L O, .k5 A G I M O, .k5 A G I O S, .k5 A G I R S, .k5 A G J K L, .k5 A G J K Q, .k5 A G L O R,
  .k5 A G L O S, .k5 A I J K L, .k5 A I J K Q, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L
]
private def sp20 : List (OrigSpec) := [
  .k5 B D E F M, .k5 B D E F O, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G L, .k5 B D E G O, .k5 B D E I K,
  .k5 B D E I L, .k5 B D E I O, .k5 B D E J K, .k5 B D E J L, .k5 B D E J M, .k5 B D E J O, .k5 B D E K L, .k5 B D E K O,
  .k5 B D E M O, .k5 B D E M Q, .k5 B D F G K, .k5 B D F G L, .k5 B D F I K, .k5 B D F I L, .k5 B D F I M, .k5 B D F I O,
  .k5 B D F J K, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O, .k5 B D F K L, .k5 B D F K O, .k5 B D F M O, .k5 B D F M R
]
private def sp21 : List (OrigSpec) := [
  .k5 B D F Q R, .k5 B D G I K, .k5 B D G I L, .k5 B D G I O, .k5 B D G I T, .k5 B D G J K, .k5 B D G J L, .k5 B D G J M,
  .k5 B D G J O, .k5 B D G J T, .k5 B D G K L, .k5 B D G K O, .k5 B D I L O, .k5 B D I L R, .k5 B D I O R, .k5 B D J O R,
  .k5 B D K L O, .k5 B D K O R, .k5 B E F G L, .k5 B E F G O, .k5 B E F I L, .k5 B E F J K, .k5 B E F J L, .k5 B E F J O,
  .k5 B E F K L, .k5 B E F M O, .k5 B E F M R, .k5 B E F Q R, .k5 B E G I L, .k5 B E G I O, .k5 B E G I Q, .k5 B E G I R
]
private def sp22 : List (OrigSpec) := [
  .k5 B E G K L, .k5 B E G K O, .k5 B E G M O, .k5 B E I K L, .k5 B E I L O, .k5 B E I L R, .k5 B E J K L, .k5 B E J K O,
  .k5 B E J L O, .k5 B E J M O, .k5 B E L O R, .k5 B F G K L, .k5 B F G L O, .k5 B F I K L, .k5 B F I M O, .k5 B F J K L,
  .k5 B F J M O, .k5 B G I J K, .k5 B G I K L, .k5 B G I K M, .k5 B G I K O, .k5 B G I L O, .k5 B G I L Q, .k5 B G I L R,
  .k5 B G I M O, .k5 B G I O R, .k5 B G I O S, .k5 B G I R S, .k5 B G J K L, .k5 B G J K Q, .k5 B G J M O, .k5 B G K M O
]
private def sp23 : List (OrigSpec) := [
  .k5 B G L M O, .k5 B G L O R, .k5 B G L O S, .k5 B G L Q S, .k5 B G L R S, .k5 B I J K L, .k5 B I J K O, .k5 B I J M O,
  .k5 B I K M O, .k5 B I K M Q, .k5 B I K O R, .k5 B I K O S, .k5 B I K R S, .k5 B I L O S, .k5 B I L R S, .k5 B J K O R,
  .k5 B J K O S, .k5 B J K Q S, .k5 B J L O R, .k5 B J L R S, .k5 B K M Q R, .k5 B K M Q S, .k5 B L M Q R, .k5 D E J K L,
  .k5 D F G J L, .k5 D F G K L, .k5 D F I K L, .k5 D F I L O, .k5 D F J K L, .k5 D F J K O, .k5 D F K L O, .k5 D F M O R
]
private def sp24 : List (OrigSpec) := [
  .k5 D F O R S, .k5 D G I J K, .k5 D G I K L, .k5 D G I L O, .k5 D G J K L, .k5 D G M O R, .k5 D G M Q R, .k5 D I J K L,
  .k5 D I J K O, .k5 D K M Q R, .k5 D K O R S, .k5 E F G K L, .k5 E F I J K, .k5 E F I K L, .k5 E F I K O, .k5 E F I L O,
  .k5 E F I L R, .k5 E F I M O, .k5 E F J K L, .k5 E F J K O, .k5 E F J M O, .k5 E F M O R, .k5 E G I J K, .k5 E G I K L,
  .k5 E G I K O, .k5 E G I L O, .k5 E G I M O, .k5 E G I O R, .k5 E G I O S, .k5 E G I R S, .k5 E G J K L, .k5 E G J K Q
]
private def sp25 : List (OrigSpec) := [
  .k5 E G J M O, .k5 E G K M Q, .k5 E G L O R, .k5 E G L O S, .k5 E G L R S, .k5 E I J K L, .k5 E I J K O, .k5 E I J K Q,
  .k5 E I K M O, .k5 E I K O R, .k5 E I K R S, .k5 E I K R T, .k5 E I L M O, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T,
  .k5 E I L Q R, .k5 E I L Q S, .k5 E I L R S, .k5 E I L R T, .k5 E I O Q R, .k5 E I O R S, .k5 E J K L O, .k5 E J K O R,
  .k5 E J K O S, .k5 E J K Q R, .k5 E J K R S, .k5 E J L O R, .k5 E J L R S, .k5 E J M O R, .k5 E J M O S, .k5 E J M Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 E J M Q S, .k5 E J O R S, .k5 E K M O R, .k5 E K M Q R, .k5 E K M Q S, .k5 E K O R S, .k5 E K O R T, .k5 E L M O R,
  .k5 E L M Q S, .k5 E L O Q R, .k5 E L O R S, .k5 F G L O R, .k5 F I J K L, .k5 F I J K O, .k5 F I J K Q, .k5 F I J K R,
  .k5 F I K M O, .k5 F J K O R, .k5 F J K R S, .k5 F J M Q R, .k5 F J O R S, .k5 F K M O R, .k5 F K M Q R, .k5 F K M Q S,
  .k5 F K M R S, .k5 F K O R S, .k5 F L M O R, .k5 F L O R S, .k5 F L O S T, .k5 F L R S T, .k5 F M O Q R, .k5 F M O Q T
]
private def sp27 : List (OrigSpec) := [
  .k5 F M O R S, .k5 G I J K L, .k5 G I J K O, .k5 G I J K Q, .k5 G I J K R, .k5 G I K M O, .k5 G I K M S, .k5 G I K O R,
  .k5 G I K O S, .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S,
  .k5 G I L O T, .k5 G I L R S, .k5 G I L R T, .k5 G I L S T, .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G I R S T,
  .k5 G J K L O, .k5 G J K L Q, .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K R S, .k5 G J L O R, .k5 G J L Q S
]
private def sp28 : List (OrigSpec) := [
  .k5 G J M O R, .k5 G J M O S, .k5 G J M Q R, .k5 G J M R S, .k5 G J O S T, .k5 G K M O R, .k5 G K M O S, .k5 G K M O T,
  .k5 G K M Q R, .k5 G K M Q S, .k5 G K O Q R, .k5 G K O R S, .k5 G K O S T, .k5 G K Q R S, .k5 G L M O R, .k5 G L M Q R,
  .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L R S T, .k5 G M Q R T, .k5 G O Q R S, .k5 G O Q R T,
  .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K O R, .k5 I J K O S
]
private def sp29 : List (OrigSpec) := [
  .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J L O Q, .k5 I J L O R, .k5 I J L O S, .k5 I J L O T, .k5 I J L Q R,
  .k5 I J L Q S, .k5 I J L R S, .k5 I J L R T, .k5 I J L S T, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M Q S,
  .k5 I J M R S, .k5 I J M S T, .k5 I J O Q R, .k5 I J O R S, .k5 I J O R T, .k5 I J O S T, .k5 I J Q R S, .k5 I J R S T,
  .k5 I K M O R, .k5 I K M O S, .k5 I K M O T, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R
]
private def sp30 : List (OrigSpec) := [
  .k5 I K O R S, .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O R,
  .k5 I L M O S, .k5 I L M Q R, .k5 I L M Q S, .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S,
  .k5 I L R S T, .k5 I M Q R S, .k5 I M Q R T, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T,
  .k5 I O R S T, .k5 J K O R S, .k5 J M O Q R, .k5 J M O R S, .k5 J M Q R S, .k5 J M Q R T, .k5 J M Q S T, .k5 J O Q R S
]
private def sp31 : List (OrigSpec) := [
  .k5 J O Q R T, .k5 J O R S T, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T,
  .k5 K O Q R S, .k5 K O Q R T, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T,
  .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T,
  .k5 L O R S T, .k5 M O Q R S, .k5 M O Q R T, .k5 M O R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D F G I, .k6 A B D F M O
]
private def sp32 : List (OrigSpec) := [
  .k6 A B D F M Q, .k6 A B D F O Q, .k6 A B D F O R, .k6 A B D F Q R, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F R S, .k6 A B D F R T,
  .k6 A B D F S T, .k6 A B D G O Q, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D K M Q, .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M Q S,
  .k6 A B D M Q T, .k6 A B D Q R S, .k6 A B D Q R T, .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F J Q, .k6 A B E F M Q, .k6 A B E F Q R,
  .k6 A B E F Q S, .k6 A B E F Q T, .k6 A B E F S T, .k6 A B E G I J, .k6 A B E G J M, .k6 A B E I J M, .k6 A B E J M Q, .k6 A B E J O Q
]
private def sp33 : List (OrigSpec) := [
  .k6 A B E J R S, .k6 A B E M Q T, .k6 A B E Q S T, .k6 A B F G I J, .k6 A B F G I L, .k6 A B F J M Q, .k6 A B F J Q R, .k6 A B F M O Q,
  .k6 A B F M Q R, .k6 A B F Q S T, .k6 A B J K M Q, .k6 A B J Q S T, .k6 A B Q R S T, .k6 A D E F M Q, .k6 A D E F Q R, .k6 A D E F Q S,
  .k6 A D E F Q T, .k6 A D E F S T, .k6 A D E M Q T, .k6 A D E R S T, .k6 A D F G I J, .k6 A D F I K M, .k6 A D F J K M, .k6 A D F K M Q,
  .k6 A D F K M R, .k6 A D F M O Q, .k6 A D F M Q R, .k6 A D F M Q S, .k6 A D F M Q T, .k6 A D F Q R S, .k6 A D F Q R T, .k6 A D F Q S T
]
private def sp34 : List (OrigSpec) := [
  .k6 A D F R S T, .k6 A D J K M Q, .k6 A D J K M R, .k6 A D J K O Q, .k6 A D J K O R, .k6 A D J M O Q, .k6 A D J M Q R, .k6 A D J M Q S,
  .k6 A D J M Q T, .k6 A D J O Q T, .k6 A D J O R T, .k6 A D M O R S, .k6 A D Q R S T, .k6 A E F G I J, .k6 A E F J M Q, .k6 A E F J O Q,
  .k6 A E F J Q R, .k6 A E F J Q S, .k6 A E F K M Q, .k6 A E F M Q S, .k6 A E F M Q T, .k6 A E F O R T, .k6 A E F Q S T, .k6 A E G I K M,
  .k6 A E J M O Q, .k6 A E J M Q R, .k6 A E J Q R T, .k6 A F J O R T, .k6 A F J Q R T, .k6 A F K Q R S, .k6 A F M O Q S, .k6 A F M O Q T
]
private def sp35 : List (OrigSpec) := [
  .k6 A F M O R S, .k6 A F M O R T, .k6 A F M O S T, .k6 A F M Q R S, .k6 A F M Q R T, .k6 A F M Q S T, .k6 A F M R S T, .k6 A F O R S T,
  .k6 A F Q R S T, .k6 A G I J M Q, .k6 A G I J Q T, .k6 A G I K Q T, .k6 A G I K R S, .k6 B D F G I J, .k6 B D F G I L, .k6 B D F J K M,
  .k6 B D F J M Q, .k6 B D F K M Q, .k6 B D F M O Q, .k6 B D F M O R, .k6 B D F M Q R, .k6 B D F M Q S, .k6 B D F M Q T, .k6 B D F M R T,
  .k6 B D F Q R S, .k6 B D F Q R T, .k6 B D F Q S T, .k6 B D F R S T, .k6 B D G J K M, .k6 B D J K M Q, .k6 B D J K M R, .k6 B D J K M S
]
private def sp36 : List (OrigSpec) := [
  .k6 B D J K O Q, .k6 B D J K O R, .k6 B D J K Q R, .k6 B D J M O Q, .k6 B D J M O R, .k6 B D J M Q R, .k6 B D J M Q S, .k6 B D J M Q T,
  .k6 B D J O R T, .k6 B D M O R S, .k6 B D M O R T, .k6 B D M O S T, .k6 B D Q R S T, .k6 B E F G I J, .k6 B E F I J M, .k6 B E F I J Q,
  .k6 B E F J K M, .k6 B E F J M Q, .k6 B E F J O Q, .k6 B E F J Q R, .k6 B E F J Q S, .k6 B E F J Q T, .k6 B E F J R S, .k6 B E F K M Q,
  .k6 B E F L O Q, .k6 B E F M O Q, .k6 B E F M O R, .k6 B E F M Q R, .k6 B E F M Q S, .k6 B E F M Q T, .k6 B E F Q R S, .k6 B E F Q S T
]
private def sp37 : List (OrigSpec) := [
  .k6 B E G I J M, .k6 B E G J K M, .k6 B E G J M Q, .k6 B E I L O R, .k6 B E J K M Q, .k6 B E J K O Q, .k6 B E J M O Q, .k6 B E J M Q S,
  .k6 B E J M Q T, .k6 B E J Q R T, .k6 B E M O R S, .k6 B E Q R S T, .k6 B F G I J M, .k6 B F G I K M, .k6 B F G I L O, .k6 B F G I O Q,
  .k6 B F G J K M, .k6 B F M O R S, .k6 B F M O R T, .k6 B F M O S T, .k6 B F M Q R S, .k6 B F M Q R T, .k6 B F M Q S T, .k6 B F M R S T,
  .k6 B F Q R S T, .k6 B G I J M Q, .k6 B G I K M Q, .k6 B I K M O Q, .k6 B J M O R S, .k6 D E F G I J, .k6 D E F G I L, .k6 D E F G L O
]
private def sp38 : List (OrigSpec) := [
  .k6 D E F I J M, .k6 D E F I J Q, .k6 D E F I K M, .k6 D E F I K Q, .k6 D E F J K M, .k6 D E F J L M, .k6 D E F J M Q, .k6 D E F J O Q,
  .k6 D E F J Q R, .k6 D E F J Q S, .k6 D E F J Q T, .k6 D E F J R S, .k6 D E F K M Q, .k6 D E F K M R, .k6 D E F L M Q, .k6 D E F M O Q,
  .k6 D E F M O R, .k6 D E F M Q R, .k6 D E F M Q S, .k6 D E F M Q T, .k6 D E F M R S, .k6 D E F Q R S, .k6 D E F Q R T, .k6 D E F Q S T,
  .k6 D E F R S T, .k6 D E G I J M, .k6 D E G I K M, .k6 D E G I M Q, .k6 D E G J K M, .k6 D E G J M Q, .k6 D E G M O Q, .k6 D E I J M Q
]
private def sp39 : List (OrigSpec) := [
  .k6 D E I J Q T, .k6 D E I K M Q, .k6 D E I K O Q, .k6 D E I L M Q, .k6 D E I L O R, .k6 D E I M O Q, .k6 D E J K M Q, .k6 D E J K M R,
  .k6 D E J K O Q, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J L O Q, .k6 D E J M O Q, .k6 D E J M Q R, .k6 D E J M Q S, .k6 D E J M Q T,
  .k6 D E J M R T, .k6 D E J O Q T, .k6 D E J O R T, .k6 D E K L O Q, .k6 D E K O S T, .k6 D E M O Q T, .k6 D E M O R S, .k6 D E M O R T,
  .k6 D E M O S T, .k6 D E M Q R S, .k6 D E M R S T, .k6 D E Q R S T, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q, .k6 D F G I K M
]
private def sp40 : List (OrigSpec) := [
  .k6 D F G I K R, .k6 D F G I L M, .k6 D F G I L O, .k6 D F G I M Q, .k6 D F G I O Q, .k6 D F G J K M, .k6 D F G J L M, .k6 D F G J M Q,
  .k6 D F G K M Q, .k6 D F I K M Q, .k6 D F I K M R, .k6 D F I K O Q, .k6 D F I K Q R, .k6 D F I K Q S, .k6 D F I L M Q, .k6 D F I L O Q,
  .k6 D F I L O R, .k6 D F I M R T, .k6 D F I O R T, .k6 D F J K M Q, .k6 D F J K M R, .k6 D F J K O Q, .k6 D F J K Q R, .k6 D F J K Q S,
  .k6 D F J L O Q, .k6 D F J M O Q, .k6 D F J M O R, .k6 D F J M Q R, .k6 D F J M Q S, .k6 D F J M Q T, .k6 D F J O R T, .k6 D F J Q R T
]
private def sp41 : List (OrigSpec) := [
  .k6 D F K L M Q, .k6 D F K L O Q, .k6 D F K O R S, .k6 D F K Q R S, .k6 D F K Q R T, .k6 D F K Q S T, .k6 D F M O Q S, .k6 D F M O Q T,
  .k6 D F M O R S, .k6 D F M O R T, .k6 D F M O S T, .k6 D F M Q R S, .k6 D F M Q R T, .k6 D F M Q S T, .k6 D F M R S T, .k6 D F O R S T,
  .k6 D F Q R S T, .k6 D G I J O Q, .k6 D G I K M Q, .k6 D G I K O Q, .k6 D G J K M Q, .k6 D G J K M R, .k6 D G J K O Q, .k6 D G J K Q S,
  .k6 D G J M Q T, .k6 D G K L O Q, .k6 D G K Q R T, .k6 D G Q R S T, .k6 D I K M O Q, .k6 D I K M R S, .k6 D I K Q R T, .k6 D I M O R T
]
private def sp42 : List (OrigSpec) := [
  .k6 D I O R S T, .k6 D J K M O Q, .k6 D J K M O R, .k6 D J K M Q R, .k6 D J K M Q S, .k6 D J K M Q T, .k6 D J K M R S, .k6 D J K M R T,
  .k6 D J K M S T, .k6 D J K O Q S, .k6 D J K O Q T, .k6 D J K O R S, .k6 D J K O R T, .k6 D J K O S T, .k6 D J K Q R S, .k6 D J K Q R T,
  .k6 D J K Q S T, .k6 D J K R S T, .k6 D J M O Q S, .k6 D J M O Q T, .k6 D J M O R S, .k6 D J M O R T, .k6 D J M O S T, .k6 D J M Q R S,
  .k6 D J M Q R T, .k6 D J M Q S T, .k6 D J M R S T, .k6 D J O Q S T, .k6 D J O R S T, .k6 D J Q R S T, .k6 D K L O R T, .k6 D K L O S T
]
private def sp43 : List (OrigSpec) := [
  .k6 D K Q R S T, .k6 E F G I J M, .k6 E F G I J Q, .k6 E F G I K M, .k6 E F G I K Q, .k6 E F G I L M, .k6 E F G I L O, .k6 E F G I M Q,
  .k6 E F G I O Q, .k6 E F G J K M, .k6 E F G J M Q, .k6 E F G K O Q, .k6 E F I K M Q, .k6 E F I L O Q, .k6 E F J K M Q, .k6 E F J K Q R,
  .k6 E F J M Q S, .k6 E F K L O Q, .k6 E F K O R S, .k6 E F K Q S T, .k6 E F M O R S, .k6 E F M O R T, .k6 E F M Q R S, .k6 E F M Q R T,
  .k6 E F M Q S T, .k6 E F Q R S T, .k6 E G I K M Q, .k6 E G I K O Q, .k6 E G I L O Q, .k6 E G J K M Q, .k6 E I L O R S, .k6 E J K O S T
]
private def sp44 : List (OrigSpec) := [
  .k6 E M Q R S T, .k6 F G I J M Q, .k6 F G I J M T, .k6 F G I J O Q, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M S, .k6 F G I K M T,
  .k6 F G I K O Q, .k6 F G I K O R, .k6 F G I K Q R, .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I L O Q, .k6 F G I L O R, .k6 F G I M O Q,
  .k6 F G I O R S, .k6 F G I O R T, .k6 F G I O S T, .k6 F G I Q R S, .k6 F G J K M Q, .k6 F G J K M R, .k6 F G J K M S, .k6 F G J K M T,
  .k6 F G J K O Q, .k6 F G J K O R, .k6 F G J K Q R, .k6 F G J K Q S, .k6 F G J K R S, .k6 F G J L O Q, .k6 F G J L Q R, .k6 F G J L R S
]
private def sp45 : List (OrigSpec) := [
  .k6 F G J M O Q, .k6 F G J M Q R, .k6 F G J M Q S, .k6 F G J M Q T, .k6 F G J M R S, .k6 F G J M S T, .k6 F G J O Q T, .k6 F G J O R S,
  .k6 F G J O R T, .k6 F G J Q R T, .k6 F G K L O Q, .k6 F G K L O R, .k6 F G K O R S, .k6 F G K O R T, .k6 F G K O S T, .k6 F G K Q R S,
  .k6 F G K Q S T, .k6 F G M O Q S, .k6 F G M O Q T, .k6 F G M O R S, .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S, .k6 F G M Q R T,
  .k6 F G M Q S T, .k6 F G M R S T, .k6 F G O R S T, .k6 F G Q R S T, .k6 F I L O R S, .k6 F I L O R T, .k6 F I L O S T, .k6 F I L Q R S
]
private def sp46 : List (OrigSpec) := [
  .k6 F I L R S T, .k6 F J K R S T, .k6 F J L O R S, .k6 F J L R S T, .k6 F J Q R S T, .k6 F K L O Q S, .k6 F K L O R S, .k6 F K L O R T,
  .k6 F K L Q R S, .k6 F K L Q R T, .k6 F K L Q S T, .k6 F K O R S T, .k6 F K Q R S T, .k6 F M O Q S T, .k6 F M O R S T, .k6 F M Q R S T,
  .k6 J K O R S T, .k6 J M Q R S T, .k6 K M Q R S T, .j44 A F B D B E, .j44 A G D F B E, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B D E I,
  .j44 A J B D F I, .j44 A J B D G I, .j44 A J B E B I, .j44 A J B E F I, .j44 A J B E G I, .j44 A J D E B G, .j44 A J D E B I, .j44 A J D E G I
]
private def sp47 : List (OrigSpec) := [
  .j44 A J D F B E, .j44 A J D F B G, .j44 A J D F B I, .j44 A J D F E G, .j44 A J D F E I, .j44 A J D F G I, .j44 A J D G B E, .j44 A J D G E I,
  .j44 A J E F B G, .j35 A J B E F I, .j35 A J D B E F, .j35 A J D B E G, .j35 A J D B E I, .j35 A J D B F I, .j35 A J D B G I, .j35 A J D D E I,
  .j35 A J D E F I, .j35 A J D E G I, .j35 A J D F G I, .j35 A J F B E G, .j44 A L D J B E, .j44 A L D J B G, .j44 A L D J E G, .j44 A L D J E I,
  .j44 A L G I E G, .j44 A M B E I J, .j44 A M E F G J, .j35 A M D B E J, .j35 A M D B G J, .j35 A M D B I J, .j35 A M D G I J, .j35 A M F B D G
]
private def sp48 : List (OrigSpec) := [
  .j35 A M F B D K, .j35 A M F B E J, .j35 A M F B E K, .j35 A M F D E G, .j35 A M F D E K, .j35 A M F D G K, .j35 A M F D I K, .j35 A M F D J K,
  .j35 A M F E G J, .j35 A M F E I J, .j35 A M F E J K, .j35 A M F F J K, .j35 A M F G I J, .j35 A M F G I K, .j35 A Q B D F K, .j35 A Q B D F M,
  .j35 A Q B E J M, .j35 A Q B F J M, .j35 A Q D B E F, .j35 A Q D B E I, .j35 A Q D B E J, .j35 A Q D B E M, .j35 A Q D B F M, .j35 A Q D E F M,
  .j35 A Q D E F O, .j35 A Q D E J M, .j35 A Q D F J M, .j35 A Q D F M O, .j35 A Q D G I J, .j35 A Q F B D G, .j35 A Q F D E G, .j35 A Q F E G J
]
private def sp49 : List (OrigSpec) := [
  .j35 A Q F E J M, .j44 B I D F F G, .j44 B J D E E I, .j44 B J D E G I, .j44 B J D F E G, .j44 B J D F E I, .j44 B J D F G I, .j44 B J D G E I,
  .j44 B J E F G I, .j35 B J D D F I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j35 B J E F G I, .j44 B K D F E G, .j44 B K E F G I,
  .j35 B K D F G I, .j44 B L D J E G, .j44 B L D J G I, .j44 B L D K E I, .j44 B L D K G I, .j44 B L F I E F, .j44 B L J K F G, .j44 B L J K G I,
  .j44 B L J K G J, .j44 B M D E E J, .j44 B M D E G K, .j44 B M D E I J, .j44 B M D E I K, .j44 B M D F E G, .j44 B M D F E J, .j44 B M D F G J
]
private def sp50 : List (OrigSpec) := [
  .j44 B M D F G K, .j44 B M D F I J, .j44 B M D F I K, .j44 B M D F I L, .j44 B M D F J K, .j44 B M D F J L, .j44 B M D G E J, .j44 B M D G I J,
  .j44 B M D G I K, .j44 B M E F G J, .j44 B M E F G K, .j44 B M E F I J, .j44 B M E F I K, .j44 B M E G I J, .j44 B M E G I K, .j44 B M E J F K,
  .j44 B M E J G K, .j44 B M E J I K, .j44 B M F G I K, .j44 B M F J D F, .j35 B M D D J K, .j35 B M D E F J, .j35 B M D E F L, .j35 B M D E G J,
  .j35 B M D E G K, .j35 B M D E G L, .j35 B M D E I J, .j35 B M D E I K, .j35 B M D E I L, .j35 B M D E J K, .j35 B M D E J L, .j35 B M D G I J
]
private def sp51 : List (OrigSpec) := [
  .j35 B M D G I K, .j35 B M E G I J, .j35 B M F D G K, .j35 B M F D J K, .j35 B M F E G J, .j35 B M F G I J, .j35 B M F G I K, .j44 B O D F E K,
  .j44 B O D G E J, .j44 B O D G I K, .j44 B O D K E I, .j44 B O D K E L, .j44 B O E F I L, .j44 B O E M I K, .j44 B O F J G L, .j44 B O F M I K,
  .j44 B Q D E F M, .j44 B Q D E J K, .j44 B Q D F E G, .j44 B Q F G J K, .j35 B Q D D F M, .j35 B Q D D J M, .j35 B Q D E F J, .j35 B Q D E F M,
  .j35 B Q D E I K, .j35 B Q D E I O, .j35 B Q D E J M, .j35 B Q D E K M, .j35 B Q D E K O, .j35 B Q D E M O, .j35 B Q D F J M, .j35 B Q D G I K
]
private def sp52 : List (OrigSpec) := [
  .j35 B Q D G I O, .j35 B Q D G K M, .j35 B Q D G K O, .j35 B Q D G M O, .j35 B Q F D J K, .j35 B Q F E J M, .j35 B Q J D J K, .j44 B R E Q I K,
  .j35 B R D E F Q, .j35 B R D E J Q, .j35 B R D E K M, .j35 B R D F J Q, .j35 B R D F K M, .j35 B R D F M Q, .j35 B R D G I K, .j35 B R D G K M,
  .j35 B R Q D J K, .j35 B R Q E J M, .j35 B R Q E J O, .j35 B R Q I K O, .j35 B R Q I M O, .j35 D J E F G I, .j35 D J F E F I, .j35 D J F E G I,
  .j35 D J F F G I, .j44 D L F K E G, .j44 D L F K E I, .j44 D L F K G I, .j44 D L G K E I, .j44 D M F G J K, .j44 D M F J J K, .j44 D M G J I K
]
private def sp53 : List (OrigSpec) := [
  .j44 D M G J J K, .j35 D M E G I K, .j35 D M F E F K, .j35 D M F E G J, .j35 D M F E G K, .j35 D M F E G L, .j35 D M F E I J, .j35 D M F E I K,
  .j35 D M F E I L, .j35 D M F E J K, .j35 D M F E J L, .j35 D M F F K L, .j35 D M F G I J, .j35 D M F G I K, .j35 D M F G I L, .j35 D M F G J K,
  .j44 D O F J I K, .j44 D O F K G I, .j44 D O F M E I, .j44 D O F M E K, .j44 D O F M E L, .j44 D O F M G I, .j44 D O F M G L, .j44 D O F M I K,
  .j44 D O F M I L, .j44 D O F M J K, .j44 D O G I E L, .j44 D O G J E L, .j44 D O G J J L, .j44 D O G K E I, .j44 D O G K E L, .j44 D O G M E I
]
private def sp54 : List (OrigSpec) := [
  .j44 D O G M I K, .j44 D O G M J K, .j44 D O J M J K, .j35 D O F E I K, .j35 D O F E J K, .j35 D O F G I K, .j35 D O M E G K, .j35 D O M E I K,
  .j35 D O M E J K, .j35 D O M F G K, .j35 D O M F I K, .j35 D O M F J K, .j35 D O M G I K, .j35 D O M G J K, .j44 D Q F G J K, .j44 D Q G J I L,
  .j44 D Q G K I L, .j44 D Q G K L O, .j44 D Q G M I L, .j44 D Q G M I O, .j44 D Q G M J K, .j44 D Q K M J K, .j35 D Q E J K M, .j35 D Q E J M O,
  .j35 D Q F E F M, .j35 D Q F E F O, .j35 D Q F E G M, .j35 D Q F E G O, .j35 D Q F E I O, .j35 D Q F E J M, .j35 D Q F E J O, .j35 D Q F E L O
]
private def sp55 : List (OrigSpec) := [
  .j35 D Q F E M O, .j35 D Q F G I O, .j35 D Q F G J M, .j35 D Q F G M O, .j35 D Q F I K M, .j35 D Q F I K O, .j35 D Q F J K M, .j35 D Q F J K O,
  .j35 D Q F J L O, .j35 D Q F J M O, .j35 D Q F K L O, .j35 D Q J J K M, .j35 D Q J J M O, .j35 D Q M J K M, .j35 D Q M J K O, .j44 D R F K G L,
  .j44 D R F K I L, .j44 D R F M E G, .j44 D R F M G I, .j44 D R F M I O, .j44 D R F M J K, .j44 D R F M J L, .j44 D R F O J K, .j44 D R F Q J K,
  .j44 D R F Q J L, .j44 D R G M I L, .j44 D R G O J K, .j44 D R G Q I K, .j44 D R G Q J K, .j44 D R M O J K, .j44 D R M Q J K, .j35 D R E F M Q
]
private def sp56 : List (OrigSpec) := [
  .j35 D R F G K Q, .j35 D R F G L Q, .j35 D R F J K M, .j35 D R F J K Q, .j35 D R F J L Q, .j35 D R F J M Q, .j35 D R F K L O, .j35 D R Q E F J,
  .j35 D R Q E F L, .j35 D R Q E F O, .j35 D R Q E I K, .j35 D R Q E J K, .j35 D R Q E J M, .j35 D R Q E K L, .j35 D R Q E K M, .j35 D R Q E K O,
  .j35 D R Q E M O, .j35 D R Q F G I, .j35 D R Q F I K, .j35 D R Q F I L, .j35 D R Q F J K, .j35 D R Q F J L, .j35 D R Q F J O, .j35 D R Q F K L,
  .j35 D R Q F M O, .j35 D R Q G J K, .j35 D R Q J K M, .j35 D R Q J K O, .j35 D R Q J L O, .j35 D R Q J M O, .j35 D R Q K L O, .j44 D S M R J M
]
private def sp57 : List (OrigSpec) := [
  .j44 D S Q R M Q, .j35 D S F G K R, .j35 D S F G O R, .j35 D S F J K M, .j35 D S F J K Q, .j35 D S F J K R, .j35 D S F J M Q, .j35 D S F J M R,
  .j35 D S F J O Q, .j35 D S F J O R, .j35 D S F K O R, .j35 D S F M Q R, .j35 D S Q F I R, .j35 D S Q F J R, .j35 D S Q F M R, .j35 D S Q J K M,
  .j35 D S Q J K R, .j35 D S Q J M O, .j35 D S Q J M R, .j35 D S Q J O R, .j35 D S Q M O R, .j35 D S R F M Q, .j35 D S R J K M, .j35 E J F F G I,
  .j35 E K J F G I, .j44 E L F K G I, .j44 E L J K F G, .j44 E L J K F J, .j44 E L J K G I, .j44 E M F G J K, .j44 E M F J G K, .j44 E M G J I K
]
private def sp58 : List (OrigSpec) := [
  .j35 E M F F J K, .j35 E M F G I J, .j35 E M F G I K, .j35 E M F G I L, .j35 E M F G J K, .j35 E M J F G K, .j35 E M J G I K, .j35 E M J G J L,
  .j44 E O F I G L, .j44 E O F J G L, .j44 E O F K G L, .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M I K, .j44 E O F M I L,
  .j44 E O F M J K, .j44 E O F M J L, .j44 E O G K I L, .j44 E O G K J L, .j44 E O G M I J, .j44 E O G M I K, .j44 E O G M I L, .j44 E O G M J L,
  .j44 E O I M F K, .j44 E O J K G L, .j44 E O J K I L, .j44 E O J M F K, .j44 E O J M F L, .j44 E O J M G I, .j44 E O J M G K, .j44 E O J M G L
]
private def sp59 : List (OrigSpec) := [
  .j44 E O J M I K, .j44 E O J M I L, .j44 E O K M G L, .j44 E O K M I L, .j44 E O L M I L, .j35 E O F G I L, .j35 E O J F G I, .j35 E O J F G K,
  .j35 E O M F G I, .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F J K, .j35 E O M G I K, .j44 E Q G K I L, .j44 E Q G K I O, .j44 E Q G K J L,
  .j44 E Q G K J O, .j44 E Q G M I O, .j44 E Q G M J L, .j44 E Q J K G O, .j44 E Q J K I O, .j44 E Q K M F M, .j44 E Q K M G O, .j44 E Q K M I O,
  .j35 E Q F G I K, .j35 E Q F G I M, .j35 E Q F G I O, .j35 E Q F G L O, .j35 E Q F I L O, .j35 E Q F J K M, .j35 E Q F J K O, .j35 E Q F J L O
]
private def sp60 : List (OrigSpec) := [
  .j35 E Q F K L O, .j35 E Q J F G K, .j35 E Q J G L M, .j35 E Q J I K M, .j44 E R F I G L, .j44 E R F J G L, .j44 E R F M G L, .j44 E R F M G O,
  .j44 E R F M J L, .j44 E R F O J K, .j44 E R F Q G L, .j44 E R F Q I K, .j44 E R F Q J K, .j44 E R F Q J L, .j44 E R G K I O, .j44 E R G K J O,
  .j44 E R G M J L, .j44 E R G O I L, .j44 E R G O J K, .j44 E R G Q I L, .j44 E R G Q J K, .j44 E R G Q J L, .j44 E R I O G L, .j44 E R J K G L,
  .j44 E R J K G O, .j44 E R J K I O, .j44 E R J M G L, .j44 E R J M I K, .j44 E R J M I L, .j44 E R J M I O, .j44 E R J O G L, .j44 E R J O I K
]
private def sp61 : List (OrigSpec) := [
  .j44 E R J O I L, .j44 E R J Q I K, .j44 E R J Q I L, .j44 E R K M G O, .j44 E R M O G L, .j44 E R M O I L, .j44 E R M O J L, .j44 E R M Q J K,
  .j44 E R O Q J K, .j35 E R F J K Q, .j35 E R F J L Q, .j35 E R F K L O, .j35 E R J I L M, .j35 E R J I L O, .j35 E R Q F I K, .j35 E R Q F J K,
  .j35 E R Q F J M, .j35 E R Q F J O, .j35 E R Q F K L, .j35 E R Q F M O, .j35 E R Q J K M, .j35 E R Q J K O, .j35 E R Q J M O, .j35 E S F K O R,
  .j35 E S Q M O R, .j35 E S R F M Q, .j44 F L J K G I, .j35 F M G G I J, .j35 F M G G I L, .j35 F M J G I K, .j44 F O J K G I, .j44 F O J K G L
]
private def sp62 : List (OrigSpec) := [
  .j44 F O J K I L, .j44 F O J M G I, .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I K, .j44 F O J M I L, .j44 F O K M G I, .j44 F O K M G L,
  .j44 F O K M I L, .j35 F O G G J K, .j35 F O K G I L, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G J K, .j35 F O M G J L,
  .j44 F Q K M G O, .j44 F Q L M G O, .j35 F Q J G I J, .j35 F Q J G I K, .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G K M, .j35 F Q J G L M,
  .j35 F Q J G L O, .j35 F Q J I K M, .j35 F Q J I K O, .j35 F Q J I L M, .j35 F Q J I L O, .j44 F R J K G L, .j44 F R J K I L, .j44 F R J M G I
]
private def sp63 : List (OrigSpec) := [
  .j44 F R J M G L, .j44 F R J M I O, .j44 F R J O G L, .j44 F R J O I K, .j44 F R J O I L, .j44 F R J Q G I, .j44 F R J Q I K, .j44 F R J Q I L,
  .j44 F R J Q M O, .j44 F R K M G O, .j44 F R M O G I, .j44 F R M O G L, .j44 F R M O I L, .j44 F R O Q G I, .j44 F R O Q M O, .j44 F R O Q M Q,
  .j35 F R J I L M, .j35 F R K G L O, .j35 F R M G I J, .j35 F R M G I L, .j35 F R M I L O, .j35 F R M K L O, .j35 F R O G I K, .j35 F R O G I L,
  .j35 F R O G J K, .j35 F R Q G I J, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G I M, .j35 F R Q G I O, .j35 F R Q G J K, .j35 F R Q G J L
]
private def sp64 : List (OrigSpec) := [
  .j35 F R Q G J O, .j35 F R Q G K L, .j35 F R Q G K O, .j35 F R Q G L O, .j35 F R Q I K M, .j35 F R Q I K O, .j35 F R Q I L O, .j35 F R Q J K M,
  .j35 F R Q J K O, .j35 F R Q J L O, .j35 F R Q J M O, .j35 F R Q J M Q, .j35 F R Q K L O, .j44 F S J O I L, .j44 F S J R I L, .j44 F S M O I R,
  .j44 F S O Q Q R, .j44 F S O R J L, .j44 F S O R J O, .j44 F S Q R G L, .j44 F S Q R J L, .j44 F S Q R J M, .j44 F S Q R J O, .j44 F S Q R K L,
  .j35 F S Q G I J, .j35 F S Q G J R, .j35 F S Q G L R, .j35 F S Q J K M, .j35 F S Q J K O, .j35 F S Q J M O, .j35 F S Q J M R, .j35 F S Q J O R
]
private def sp65 : List (OrigSpec) := [
  .j35 F S Q K L O, .j35 F S Q K L R, .j35 F S Q K O R, .j35 F S Q M O R, .j35 F S Q M Q R, .j35 F S R G L O, .j35 F S R J K M, .j35 F S R J K Q,
  .j35 F S R J M Q, .j35 F S R K L O, .j44 F T R S G I, .j44 F T R S G J, .j35 F T Q G R S, .j35 F T Q I K M, .j35 F T Q J K M, .j35 F T Q J K Q,
  .j35 F T Q J M O, .j35 F T Q J M Q, .j35 F T Q J M R, .j35 F T Q J M S, .j35 F T Q J O R, .j35 F T Q K O R, .j35 F T Q K O S, .j35 F T Q K R S,
  .j35 F T Q M O R, .j35 F T Q M O S, .j35 F T Q M R S, .j35 F T Q O R S, .j35 F T R J M Q, .j35 F T R M Q S, .j35 F T S J M Q, .j35 F T S K O R
]
private def sp66 : List (OrigSpec) := [
  .j35 F T S K Q R, .j35 F T S M Q R, .j44 G L J K I K, .j44 G O J K I L, .j44 G O J M I K, .j44 G O J M I L, .j44 G O J M K L, .j44 G O K M I L,
  .j44 G Q J K I L, .j44 G Q J K I O, .j44 G Q J K L O, .j44 G Q J M I L, .j44 G Q J M I O, .j44 G Q J M L O, .j44 G Q K M I O, .j44 G Q K M J K,
  .j44 G Q K M L O, .j35 G Q M J L O, .j35 G Q M K L O, .j44 G R J K I O, .j44 G R J M I O, .j44 G R J O K L, .j44 G R J Q I K, .j44 G R K M I O,
  .j44 G R M O I L, .j44 G R M O J K, .j44 G R M O J L, .j44 G R M Q I L, .j44 G R M Q J K, .j44 G R M Q J L, .j44 G R M Q K O, .j44 G R O Q I L
]
private def sp67 : List (OrigSpec) := [
  .j44 G R O Q J K, .j44 I O J K K M, .j44 I Q J K K M, .j44 I Q J K L O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J M L O,
  .j44 I R J Q K M, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K Q L M, .j44 I R K Q L O, .j44 I R M Q L O,
  .j44 I S J L L O, .j44 I S J M L R, .j44 I S J M O R, .j44 I S J Q L R, .j44 I S J R L O, .j44 I S K M L O, .j44 I S K M L R, .j44 I S K M O R,
  .j44 I S K M Q R, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q Q R, .j44 I S K R L O, .j44 I S M Q O R, .j35 I S J L O R, .j44 I T J K O S
]
private def sp68 : List (OrigSpec) := [
  .j44 I T K M O R, .j44 I T K M O S, .j44 I T K M R S, .j44 I T M Q O R, .j44 I T M Q O S, .j44 I T M Q R S, .j44 J R M Q K M, .j44 J R M Q K O,
  .j44 J S M Q K R, .j44 J S M Q L R, .j44 J S M Q O R, .j44 J S Q R K M, .j44 J S Q R M O, .j44 J T M Q O R, .j44 J T M Q O S, .j44 J T M Q R S,
  .j44 J T O Q M Q, .j44 J T O R M Q, .j44 J T Q R M Q, .j44 J T Q R O S, .j44 J T Q S M O, .j44 J T Q S O R, .j44 J T R S L O, .j44 J T R S M O,
  .j35 J T Q L O R, .j44 K R M Q L O, .j44 K R O Q L O, .j44 K S M O L R, .j44 K S M O O R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R
]
private def sp69 : List (OrigSpec) := [
  .j44 K S M R L O, .j44 K S O Q L R, .j44 K S Q R L O, .j35 K S M L O Q, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M O L R,
  .j44 K T M O O R, .j44 K T M O R S, .j44 K T M Q L S, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q Q S, .j44 K T M Q R S, .j44 K T M R O S,
  .j44 K T M S L O, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q R S, .j44 K T O S L R, .j44 K T Q R L O, .j44 K T Q R L S, .j44 K T Q R O S,
  .j44 K T Q S L O, .j44 K T Q S L R, .j44 K T Q S O R, .j44 K T R S L O, .j35 K T M L O R, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S
]
private def sp70 : List (OrigSpec) := [
  .j35 K T M L R S, .j35 K T M O R S, .j35 K T Q L O R, .j35 K T Q L O S, .j35 K T Q L R S, .j44 L S M Q O R, .j44 L T M O O R, .j44 L T M Q O R,
  .j44 L T M Q O S, .j44 L T M Q R S, .j44 L T M R O S, .j44 L T O R R S, .j44 M T Q R O R, .j44 M T Q R O S, .j44 M T Q R R S, .j44 M T Q S O R,
  .j44 M T Q S R S, .j35 M T Q O R S, .j35 M T Q Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))))) (.node (.node (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.node (.leaf sp24) (.leaf sp25))))) (.node (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29))) (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34))))))) (.node (.node (.node (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38))) (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))))) (.node (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52)))))) (.node (.node (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56))) (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.node (.leaf sp60) (.leaf sp61))))) (.node (.node (.node (.leaf sp62) (.leaf sp63)) (.node (.leaf sp64) (.leaf sp65))) (.node (.node (.leaf sp66) (.leaf sp67)) (.node (.leaf sp68) (.node (.leaf sp69) (.leaf sp70)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,N K Q S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k B T K,k E I R,k A A F,k E M O,k E T L,k A Q S,k G R L,k G I J,k J R J,k E O S]), ([P K O R,N K M Q,P Q S T,P O R S,P R S T,N M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K M O,k K Q R,k E I R,k A Q Q,k B Q L,k G I G,k B Q K,k E O M,k G K S]),
  ([P I J M,N A F M,P J K O,P O Q T,P J L R,P O R S,P R S T,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B K S,k D T B,k E E B,k E I R,k A A F,k A Q J,k G G I,k B K R,k I F J,k B I G,k I B K,k J Q J,k E T L,k E Q O,k B I F,k D J Q,k G A B,k G O S,k J R K,k J J K,k I Q Q,k G E E,k G R M,k D K S,k I O D,k K I I,k I M T,k D D M,k E D M,k I A O,k I O O,k D O D]), ([N A F M,P J K O,P R S T,N M Q R,P O R S,P O Q T,P J L R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S D,k B K S,k E G K,k E I R,k E M K,k A A F,k A Q J,k A Q S,k G G I,k A Q Q,k I B E,k E O M,k B K R,k B B M,k E T L,k G I K,k E L I,k E Q O,k G T S,k B R I,k D A Q,k G G T,k G O D,k D A M,k E O K,k K I B,k G M T,k G R M,k D J E,k K G A,k I Q E,k J Q S,k D J Q,k F F K,k G D L,k G T B]),
  ([P O Q T,P O R S,P R S T,N M Q R,P Q S T,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B K S,k E I R,k E M J,k E M K,k A A F,k B K R,k E T L,k D A Q,k D A M,k D A T,k G G B,k G G E,k K S B,k B S R,k E M M,k E M Q,k A Q S,k G G I,k G G Q,k B S B,k E L I,k E Q O,k K S A,k E R J,k K M R,k E O G,k K S E,k F I O,k J R J,k J R K,k J R L,k E O S,k D R S,k E D E,k B I K,k F G G,k I D T,k G T R,k G T S,k A D K,k F T R,k D I Q,k D J E,k J G K,k J J E,k F R T,k D F R]), ([P M Q T,N A D F,N F M O,P I K O,N J O R,N G K L,N G I L,P E G I,N M Q S,N M Q R,P J M Q,P D F J,P D E J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k G D L,k F T O,k B K S,k E G K,k E I R,k A Q Q,k G G B,k B E R,k B K R,k F G F,k E L F,k E I A,k A D K,k G T S,k D J E,k J G B,k D F R,k F R T,k D I K,k E D B,k G T Q,k G I A,k E B L,k J R A]),
  ([P K O Q,N E F G,N B D J,N A D J,P I K O,P D F I],[k A A A,k A A B,k A A I,k G B J,k B K S,k E E B,k E G K,k D K J,k B K R,k A L A,k E B L,k F S S,k I E I,k D Q T,k D E I,k G T K]), ([N A D F,N G I K,N F M O,N J O R,N O Q T,P R S T,P I K O,P O S T,P O R S,N M Q S,N M Q R,P J M Q,P A G I],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E I O,k B I A,k B K S,k E E B,k E G K,k E I R,k E M K,k A Q Q,k B R I,k G F R,k B J K,k B K R,k F J G,k G T B,k B J J,k B I L,k D R S,k E D E,k I D T,k K S G,k K R R,k E F S,k E L B,k E O K,k B E S,k F G B,k F K T,k F T K,k G I D,k G T S,k B B B,k K M J,k D J E,k D R D,k E J R,k J G B,k J T A,k D G I,k K S I,k K O T,k E J J,k J S T,k E B L,k I E I,k D E I,k F D O,k G T K,k J M O,k D Q T]),
  ([P A D F,P D J O,N F M O,N I J M,P O R S,P R S T,P D F M],[k A A J,k A A L,k A A M,k A A O,k G I K,k E I M,k A Q Q,k F F K,k K R R,k E O K,k B E S,k F G B,k D J M,k A D L]), ([N G I K,N J O R,N F M O,N O Q T,P R S T,N A D F,P O S T,P O R S,N M Q S,N M Q R,P J M Q,N K O R],[k A A A,k A A B,k E J E,k B K S,k K S J,k B K R,k D J Q]),
  ([N M O R,P G I K,N F M O,N I J M],[k A A G,k A A J,k A A L,k A A M,k E O K,k E I M,k B E S,k G F R,k B F A,k E Q F,k J Q L]), ([P J K O,N F M O,P J M Q,N M Q R,P D F M,P O R S,P R S T,N O Q T,P O S T,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k G R Q,k E G K,k E I R,k A Q S,k B B M,k G K R,k G I K,k J R M,k K S K,k E D M,k K S L,k K S M,k K R R,k F K D,k G G B,k E Q J,k G I T,k J Q L,k D K J,k G D L,k F R T,k I E A,k J F S,k J G Q,k D E M,k D R D,k G S Q]),
  ([N J K O,N I J M,P R S T,N M Q S,P O R S],[k A A A,k A A L,k A A M,k E M M,k B O R,k K M O,k E O K,k G G B,k K R R]), ([N F M O,P J M Q,N M Q R,P O R S,P R S T,N O Q T,P O S T,N M Q S],[k A A A,k A A B,k A A G,k A A L,k E I R,k G K R,k K S Q,k I Q G,k K S O]),
  ([P G I K,N B D F,P J M Q,P M Q T,N A D F,P D G J,N G K L,P I K M,P G K M,P E G J,P B G J],[k A A G,k A A I,k A A O,k G I T,k J Q L,k D K J,k G D L,k A D F,k F R T,k G S R,k I E A,k J F S,k D F K,k D E M,k D F T,k G S Q,k A L J,k I G Q,k F T O]), ([N G I K,N A D F,N O Q T,P R S T,N B D J,N A D J,N J Q R,P G K M,N J O R,P M Q T,N G K L,P J M Q,N L R S,N K O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D A O,k B I J,k K L Q,k K L R,k K L S,k E J E,k B K S,k E G K,k E I R,k A Q Q,k D A R,k E J R,k D D B,k D D G,k B K R,k G K T,k G T S,k G I F,k G I G,k D J Q,k D R S,k E D E,k E O T,k D J E,k G T B,k G T M,k I D T,k G T R,k K S J,k G D L,k D F K,k A D K,k F T O,k D I Q,k J G B,k J F M,k D F R,k F R E,k F R O,k J T A,k I G I,k D G I,k I E I,k K S I,k E B L,k K O T,k J S T,k E J J])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N A D F,P M Q T,P F M O,P J M Q,P A F M,P D G J,N G K L,P I K M,P G K M,P E G J,P B G J,N O Q T,P R S T,N B D J,N A D J,N J Q R,N J O R,N L R S,N K O R],[k D A O,k K S T,k D A R,k K S S,k F J S,k A D R,k A D T]), ([N D G I,N D F M,P I L M,N L R S,P D F Q,P F Q T,N F O R,N B D G,N A D G],[k A A G,k D E E,k D M S,k F B B,k K A E,k I F T,k D T M]),
  ([P M Q T,P D F Q,N B D J,P I K M,P I L M,N L R S,N F O R,N A D J,P F M O,P J M Q,P A F M,P D G J,P G K M,P E G J,P B G J,N O Q T,P R S T,N J Q R,N J O R,N K O R],[k A A A,k A A B,k A A M,k A A O,k A E D,k A G O,k G F F,k D A O,k B K S,k E I R,k B O L,k B G K,k D A R,k B K R,k B J S,k B G J,k B J J,k K T A,k A D O,k F F G,k K T B,k I O L,k D J Q,k D R S,k G S G,k I E D,k F B B]), ([P B D F,N E J K,P R S T,P J M O,N F O R,P A B D,P F M O],[k A A G,k A A J,k A A L,k A A M,k A A O,k F A O,k A A F,k A Q Q,k E T L,k A O E,k B F R,k G F R,k I T G,k F A R,k F B B,k J A D,k K E Q,k E F I,k K O G]),
  ([N G I K,N M Q T,P R S T,P I K M,N J O R,P J O Q,P G K M,P J M O,N F O R,P F M O,P E K M,N L R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B I A,k B K S,k E G K,k E I R,k A A F,k A Q Q,k B J K,k B K R,k E T L,k B J J,k B I L,k D J Q,k D R S,k E D E,k F G B,k F K T,k E J R,k I D T,k G T M,k G T R,k G T S,k G S G,k A D K,k F T K,k D F K,k D I Q,k D J E,k B B B,k J G B,k K T E,k D F R,k I E D,k F R O,k A D O,k G D G,k I G I,k J F M,k I E I,k F L S,k E B L,k J T A,k J S T,k D G I,k E J J,k G B G,k K O M]), ([N B D F,N D F J,P B E J,P F M O,N E G I,P B I K,P I K M,P E G J],[k A A G,k A A J,k I F S,k I E A,k A A F,k D E M,k E T L,k G S Q,k F F G]),
  ([P J M Q,P A F M,P R S T,N O Q T,P O R S,P O S T,N M Q S,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D B I,k E G K,k E I R,k E M K,k A A F,k A Q J,k A Q Q,k K S R,k B B M,k G K R,k E T L,k A R G,k A E R,k F I Q,k F I S,k K S Q,k B F R,k B R I,k G F R,k G I L,k F J E,k E O K,k E R E,k A Q S,k G G J,k E F S,k E L B,k E Q F,k K M J,k F G B,k F K T,k G M Q,k I T G,k G I K,k B J L,k I M O,k D S K,k E D M,k K T D,k K T F,k G I T,k G L A,k J Q L,k K A D,k D K J,k K O M,k G D G,k F R O,k D T K,k E E I,k E K L,k J F S,k J A D,k D K S,k A L J,k F T K,k I G R,k K T G,k F A R,k F J S,k D D M,k I O E]), ([P F M O,P B D F,P R S T,P J K O,N O Q T,P G J M,P I J M,P O R S,P A F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A E R,k E E B,k E G K,k E I R,k A A F,k A F A,k F J E,k B B M,k E T L,k B F R,k F J S,k F M G,k I O D,k J F R,k D D M,k D K S,k F A R,k I M T,k J A D,k E D M,k E M S,k G M F,k K O T]),
  ([P B D F,P I J M,N J M Q,P R S T,P O R S,P Q S T,P J K O,N O Q T,P G J M,P A F M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k K T J,k E I R,k I Q G,k A O S,k F A Q,k F K D,k F K I,k D D L,k K L O,k K R R,k K D F,k F S G,k J T I,k B L T,k E D L]), ([N M Q T,N E G I,N I J S,N F M O,N J M Q,P R S T,P O R S],[k A A G,k K L O,k K R R,k B L T,k J T I,k E D L]),
  ([N E G I,N F M O,P O R S,P R S T,P E J M,P J K O,P G J M,P D F M,P D E F,P D M Q,P A B D,N J M Q,P D G J,P O S T,N I O R],[k A A A,k A A B,k A A G,k A A J,k A A O,k E D J,k E D D,k B K S,k G L S,k B B O,k J R J,k B K R,k J R M,k B L S,k E D E,k E D M,k K T L,k J R K,k F B Q,k F F K,k F R T,k E Q O,k I I E,k A S J,k J G Q,k D E M,k E B S,k D R D,k G D B,k G S Q]), ([N F M O,P A B D,N K M Q,P R S T,N J M Q,P O R S,P Q S T,P I J M,P E J M,P J K O,P G J M,P D F M,P D M Q,P D G J,P O S T,N I O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k E G K,k E I R,k E I M,k B B M,k G I R,k J R M,k D K J,k K T M,k J F R,k A T B,k F R T,k F S E,k K L O,k K O M,k K R R,k K D F,k E K L,k J T I,k B L T,k J A L,k D S J,k F B L,k I I O]),
  ([N K R S,N B D F,P F M O,N E G I,P I K M,P D E J,N D Q R,P F J K,N F O R,N I K R],[k A A A,k A A B,k A A G,k D T K,k E D D,k E M S,k B B O,k J B J,k J D A,k K A F,k D R D,k E D M,k K T G]), ([P A F M,N O Q T,P R S T,P Q R S,P O R S,P Q S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B K S,k D T B,k E G K,k E I R,k E M K,k A A F,k A E S,k F I T,k F J B,k B K R,k B B M,k E T L,k F J F,k K T I,k K A G,k E F O,k E K S,k E O M,k K L D,k K L I,k B K T,k F O K,k G A K,k G I R,k B S R,k B L R,k D K J,k E M Q,k B Q B,k K M M,k K M O,k E O G,k E M M,k K A O,k K T K,k A F M,k D D S,k D M Q,k I F R,k D O D,k A O R,k K T O,k A E R,k F F G,k F R O,k I D J,k F J E,k A D F,k A S J,k J F R,k F G K,k E B S,k D F T,k E D E,k A L J,k K A D,k K T Q,k K O T,k F T F,k G D B,k G F D,k G L F,k D R D,k E D M,k D T I,k K T G]),
  ([P K O Q,N B D F,P F M O,N E G I,P I K M,N K O R,P F J K],[k A A A,k A A B,k A A G,k A A I,k E D D,k E M M,k B K S,k D K S,k B B O,k G D B,k B K R,k G M F,k E D E,k E B A,k E D M,k G L F,k A L J,k D T I,k F T F,k K T G,k D R D]), ([P E G J,N B E J,P J K R,N M O R,P O R S,P R S T,P Q R S,N E G I,P J K O,N E F M],[k A A B,k A A G,k A A I,k A A J,k A A M,k A J D,k D R D,k A A F,k D K S,k J G A,k D Q O,k B B E,k E T L,k A L K,k D K B,k J T L,k F T K,k I R A,k J B J,k E K Q,k G E O,k F G K,k I A I,k J L G,k I D F])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N B E J,P J K R,P R S T,P Q R S,N M O R,P O R S,N E G I,P J K O,N E F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k K T T,k E D D,k D R D,k D K S,k E D M,k B B O,k K I Q,k J R G,k K A M,k G Q I,k G E Q,k J L S,k I S J]), ([P G J K,P B E J,N B D F,N M O R,P Q R S,P R S T,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G K,k A A F,k J A L,k B J O,k B B M,k E T L,k E T M,k K A F,k G M Q,k G E O,k E F L,k A O M,k I F M]),
  ([P E J M,N B D M,P E G J,N E G I,N M O R,N A F M,P B E J],[k A A G,k A A J,k I A R,k A A F,k D E M,k E T L,k I I E,k F O D,k E K Q]), ([N B D F,N E G I,P F M O,N A F M,P Q R S,P R S T,P O R S,N O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k G R M,k B K S,k A R O,k A A F,k A Q Q,k B K R,k D K K,k E T L,k E D E,k F R O,k G F R,k B F I,k E Q F,k G R J,k G A O,k J Q L,k E M M,k D D S,k A E Q,k D J K,k K T S,k K O T,k E M S,k J A L,k L A A,k F B L,k L A B,k E D M,k L A D,k E F L,k G D G,k I T G,k K T G,k G E Q,k D T K,k K A I]),
  ([N E J M,P B D F,P R S T,P O R S,P F M O,N D G I],[k A A A,k A A G,k A A J,k A A L,k A A M,k G R M,k E A R,k A A F,k A Q Q,k B B E,k E F L,k B B O,k E T L,k F K T,k G M Q,k I T G,k I M Q,k A G O,k D E E,k F B B,k K T E,k K F J]), ([P B E J,P E J M,P Q R S,P R S T,N M O R,N G O R,N O Q T,P J K O,P D E G,N D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k I F M,k E E B,k E G K,k A A F,k B B M,k E T L,k F O D,k E K Q,k E O K,k I M T,k I O D,k E D M,k D D M,k G M F,k K O T,k E M S,k J A I,k K A M,k K I G,k K I Q,k F A T,k F B G,k I S T,k I G D]),
  ([N E G I,P F M O,P R S T,P Q R S,P O R S,N O Q T,N A F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k G R M,k L A E,k E D D,k B K S,k A A F,k D K S,k A F A,k B B O,k F J L,k B K R,k E T L,k I M L,k E D E,k F J S,k F M G,k G F R,k B D Q,k B F I,k E L B,k E Q F,k G Q I,k G R J,k I O A,k I O L,k E M M,k L A F,k L A G,k D R D,k L A A,k A T O,k E M S,k G M F,k K O T]), ([P G J K,P F M O,P E G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k E G K,k A A F,k J G A,k B B M,k E T L,k G J G,k F R O,k D K J]),
  ([P E F G,P E J M,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B K S,k E I R,k A A F,k B K R,k G I R,k E T L,k E O K,k G F R,k F T K,k E Q F,k I D T,k G I T,k D R S]), ([P E J M,N M O R,P E G I,P F M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L A K,k B K S,k E I R,k A A F,k D K J,k B K R,k E T L,k F R O,k G F R,k J F R,k E Q F,k E O K,k J F S,k F T K,k D R S,k I D T]),
  ([P B D F,P A B D,P R S T,P O R S,P J M O,N E J K,P F M O],[k A A G,k A A J,k A A L,k A A M,k K T E,k A A F,k A Q Q,k K F J,k E T L,k F B B,k I T G]), ([P F M O,N O Q T,P R S T,P O R S,P O S T,P Q R S,N A F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k G R M,k L A I,k B K S,k E E B,k E I R,k E M K,k A A F,k A Q Q,k B O L,k I B E,k G R O,k L A L,k B K R,k A T F,k E T L,k B B E,k E F L,k E F O,k J G E,k G F R,k A R D,k B O R,k F K T,k G I D,k I T K,k B R I,k B J J,k E F S,k E L B,k E Q F,k G I K,k G G J,k K M J,k G I L,k J G D,k D J Q,k D R S,k G S G,k L A M,k I E D,k A D O,k A O G,k K S T,k G E O,k K T F]),
  ([P O R S,P O R T,P Q S T,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E B E,k E G K,k E I R,k G R O,k B B M,k K S F,k K T R,k L A O,k D J O,k K R R,k G G B,k K S B,k E M M,k A Q S,k I Q G,k J R M,k A Q M,k A D Q,k F K D,k G E L,k E B A,k G F Q,k D I E,k K S O,k E F O,k E K S,k E O M,k G A K,k K T O,k D D S]), ([P J K O,P D E F,P J M Q,P F G K,N O R S,N F J O,P O R T],[k A A B,k A A G,k A A L,k A A M,k B E L,k A A F,k G G K,k A Q Q,k E B S,k E T M,k E L J,k F R D,k G I B,k J Q S]),
  ([N A B D,P E J M,N O R S,P O R T,N M Q R,P J O R,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D D E,k D D S,k D E A,k E E B,k E G K,k E I R,k A A F,k A A T,k D D K,k D D L,k D D M,k D D O,k B O L,k G D M,k B A I,k B B M,k G A K,k G A M,k E T L,k E T M,k F Q L,k F T S,k G B B,k G B D,k E O M,k F T B,k K R K,k D F A,k E D M,k B J J,k B B I,k F T O,k I K I,k E B J,k F O G,k L A R,k E Q D,k E K I,k F L K,k K O J,k J B R,k F K L,k G S D,k G S G,k D I O,k D J S,k D K A,k F S J,k K L B]), ([P D F G,N E F I,P D F I,P I L M,N J Q R,N M Q T,P O R T,N O R S,N F I O,N A B E,N B D J,P I M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k D D E,k E I R,k G A T,k A A F,k A Q Q,k G A K,k G A M,k E T M,k D B A,k K J J,k D A T,k E B R,k E D I,k G B R,k I E J,k E K A,k D E O,k G I I,k J G F,k E L R,k K J E,k K R E,k E B O,k G B M])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N F J K,P D E F,P O R T,N O R S,N J K O,N B D F,N J Q R,N B D J,P E J M,P J M Q,N M Q T],[k A A A,k A A B,k A A G,k A A L,k A A M,k D J L,k E A L,k E B T,k E G R,k E G L,k E I S,k J Q I,k J Q M,k A A F,k B O T,k A L B,k F R D,k K O J,k F Q L,k G K R,k E K D,k E J K,k K O F,k F F R,k F T D,k K K T,k D A T,k A D L,k D R D,k F T Q,k F D M,k J S R,k D E I,k D G J,k I E I,k L A T,k D G G,k J Q O,k E L R,k K J E,k K R E,k E B O,k G B M]), ([N I L O,N D F J,P K M Q,P F K M,N B D F,N E F K,P O R T,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A M,k E R K,k E G K,k E I R,k E M I,k B B M,k I E D,k G R E,k G M A,k D S B,k D M K,k E B A,k E D M,k J F G,k F F E,k I E A,k D K S,k D E M,k A L J,k G S Q,k F T D,k D R D]),
  ([P D E F,N M Q T,P E J M,P J M Q,N O R S,N J K O,N B D F,P O R T,N J Q R,N B D J,N F M O],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k E S G,k L B A,k E B F,k E G L,k E I S,k K O J,k B E J,k B B M,k G B T,k B E I,k G M A,k A M O,k I E D,k F R K,k D S K,k E D M,k D M B,k L B B,k I E A,k G Q L,k J R L,k E L R,k D F I,k D Q K,k A B L,k I M E,k F D M,k D L B,k D R D,k J G L,k F T D,k F E L,k G S L]), ([N M Q T,P J M Q,P E J M,P O R T,N O R S,N J K O,N B D F,N J Q R,N B D J,N F M O],[k A A A,k A A B,k A A G,k A A I,k A A M,k E S G,k L B D,k B L D,k E I S,k B O R,k K O J,k D K J,k D K L,k I E K,k B L L,k F G L,k G J M,k J Q M,k E K D,k K K T,k G J E,k D S F,k I D T,k F T D,k D R D,k J F I,k F D M,k D F E,k A B E]),
  ([P J M Q,N J K O,N M Q R,P E J M,P O R T,N O R S,N B D F,N J Q R,N F M O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k D M M,k B L D,k E G L,k E I S,k B K S,k E M I,k B O R,k E O T,k B B M,k B K R,k L A S,k G O F,k F B I,k B J Q,k I E K,k L B E,k B K F,k A F M,k F F K,k F T O,k G G B,k G M T,k D O F,k I D T,k E L F,k E Q J,k D S M,k E D Q,k D R S,k K S S]), ([N J M Q,P A B D,N O R S,N F M O,P D F M,N M Q R,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k E O M,k E E B,k E I R,k E M I,k K L D,k A O S,k G A K,k G I R,k J R J,k B S R,k A O R,k D K J,k E O T,k E M Q,k K L L,k B Q B,k F B Q,k F F K,k F R T,k K M G,k I I I,k J F R,k E R K,k J G O,k J R L,k D E R,k D Q K,k G S A]),
  ([P E J M,N F M O,P O R T,N B D F,N O R S,N M Q R,N J Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k D M M,k B K S,k E G K,k E I R,k B K R,k B B M,k J R J,k E O T,k G O F,k L A S,k L B G,k L B F,k A Q S,k B J R,k G G K,k F G I,k B J K,k E L J,k E Q Q,k G T S,k B J J,k J R K,k D J E,k D R S,k I D T,k I E D,k A D K,k F T S,k G D M,k J J E,k L A R,k D F R]), ([N D E F,N E J M,N O R S,N J M O,N J Q R,N E M O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B B F,k E I R,k D D K,k D K J,k D K O,k B B E,k F B I,k G I S,k J J D,k J I K,k J F I,k I E K,k E I J,k D R K,k K J I,k B J B]),
  ([P B G I,N B D K,P L M Q,N B D J,N E J M,P R S T,P J Q T,P D E F,N O R S,N K M R,P K M Q,N D K L,N I L O,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D O Q,k I F A,k E E B,k E G K,k E I R,k A A F,k D L K,k A Q Q,k F F R,k B J E,k E J O,k F Q L,k I E D,k E J K,k A D K,k E K D,k K M Q,k G B T,k G I I,k E B S,k J M L,k F R I,k D G D,k J S J,k F S T,k E B O,k D R A,k I E I,k G T K,k D E I]), ([P F J K,N I L O,P K M Q,N B D F,P O R T,N O R S,N E J K],[k A A M,k A S F,k B E J,k G B T,k B E I,k L B B]),
  ([N I L O,N B D J,N E J M,P R S T,P D E F,N O R S,N B D F,P O R T,N M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k E R K,k E I R,k E M I,k A A F,k A Q Q,k B B E,k G I M,k K M G,k K Q K,k K Q S,k K R D,k A Q O,k G G B,k L B L,k B Q L,k D A T,k K R E,k J Q I,k B R A,k G G E,k D J R,k D S B,k G S G,k L B K,k F B K]), ([N A B D,P I M Q,N I M O,N B D J,N B D F],[k A A A,k A A B,k A A G,k D D S,k E I R,k G A T,k G S G,k D J S]),
  ([N F G L,N M Q T,P I L M,N J Q R,P D F I,P O R T,N O R S,N F I O,N B D J,P I M Q,P E F J,N A D J,N E F G,N A D F],[k A A A,k A A B,k D I F,k D O S,k D G G,k E G K,k G T I,k G T Q,k L A T]), ([P L O R,P D E I,P J L O,P O R T,N J Q R,P I L O],[k A A A,k A A B,k K M F,k K J I,k E E B,k F S Q]),
  ([N M Q T,P D F I,N J Q R,P I L M,P O R T,N O R S,N F G L,N B D J,P E F J,N E F G,N A D F,P I O R,P K O R],[k A A L,k A A M,k G B S,k K K T,k K O J,k L B Q,k F F R]), ([N F J K,N B D J,N E G L,P J M Q,N B D F,N G K L,N M Q R,N J Q R,P O R T,N O R S,P G L O,P I L O,P D E F,P J O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k D M F,k B K S,k E B S,k E I R,k A A F,k A Q Q,k G D M,k B K R,k F R D,k F Q L,k B O D,k E T M,k E B J,k G I B,k L A R,k J Q R,k J Q T,k J R B,k E G R,k E K D,k D L T,k D O S,k D M B,k F F A,k L B S,k F G F,k G G B,k G T I,k E Q J,k D E O,k G A O,k I E J,k E D E])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P M Q T,P D G J,N B D F,P J M Q,N G K L,N J M O,N M Q R,P F J M,P D F M],[k A A A,k A A B,k A A L,k A A M,k A A O,k G F F,k G D L,k B K S,k E I R,k G G B,k F F K,k D S M,k E D Q,k B K R,k I E D,k E L F,k E Q J,k D R S,k K S S]), ([P D F J,N M Q T,N O R S,P O R T,P F J K,P J O R],[k A A M,k G D M,k G B T,k B E K,k K O J,k E I G]),
  ([N B D J,N F M O,N O R S,P O R T,N B D F,N M Q R,N J Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E I Q,k D M M,k L B I,k B K S,k E E B,k E G K,k E I R,k A Q Q,k E F O,k B K R,k B B M,k I E K,k J R J,k A M B,k G I B,k A F M,k E O T,k G A E,k G O F,k L B J,k D O F,k L B M,k B L I,k J I R,k J R L,k D L F,k B I K,k L B R,k E L R,k J I O,k D L B,k L B T,k B E J,k A S K,k L D A,k L D B,k D M J,k I E B,k I M E,k F I J,k D E R,k D Q T,k D Q K,k J G M,k G T T,k E Q Q,k E D M,k K O J,k G F A]), ([N F M O,N B D F,N O R S,P O R T,N M Q R,N J Q R,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k L B I,k L D D,k E I R,k A Q Q,k E F O,k F K L,k J R J,k F L E,k E O T,k K O J,k F L F,k E B I,k A Q R]),
  ([N B D F,P O R T,N M Q R,N O R S,N J Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k L D E,k B K S,k D T B,k E B E,k E G K,k E I R,k E M I,k A A F,k A Q Q,k B K R,k B B M,k E T M,k A Q L,k A Q O,k F I R,k F O S,k G E G,k G I B,k G K B,k K F F,k G F O,k I B E,k I I T,k A O D,k A O J,k I F R,k D K Q,k I E K,k I E D,k D M K,k B L K,k A F M,k D R S,k G R E,k E O T,k E L R,k E R K,k G O F,k D O F,k A E D,k I O O,k D S K,k E D M,k I F O,k I E A,k K G A,k K G B,k E Q Q,k D F I,k D G L,k D Q K,k G G K,k I O L,k I M E,k E Q J,k D L B,k J I G,k F T D,k J K L,k G S L,k F E Q]), ([N A B D,N G I L,N D F J,N B D J,P E G J],[k A A A,k A A B,k A A I,k G S D,k E I R,k D D L,k D I L,k I M E]),
  ([N G I L,N I K M,N O R S,P O R T,N D F K,P K O R,P B D F,P D F Q,N B D J,P E G J,N B D G],[k A A L,k A A M,k A F T,k D M S,k A O B,k L D G,k F B B,k K E M,k K F B,k K K Q,k I O R,k E K D]), ([P G I L,N J K O,P D F Q,N B D G,P F J K,N D F K,P O R T,N O R S,P B D F,N G J K],[k A A B,k A A M,k K F T,k E K F,k E R K,k G R E,k K Q K,k I M J,k K E M,k D E E,k F B B]),
  ([P K O R,P K M Q,P O R T,N O R S,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B K S,k E G K,k E I R,k E M I,k A F A,k G G K,k F F R,k F K L,k I T D,k B K R,k B B M,k B L D,k B O R,k A F R,k A F T,k I E G,k G M A,k E O T,k D R O,k D R Q,k E A I,k D K B,k D S K,k E D M,k F L Q,k B E I,k A E B,k A G M,k F J R,k L D J,k D G L,k L D G,k L D I,k F B B,k G E S,k K E L,k K F A,k E D E,k K Q K,k I M E,k E L R,k D L B,k J G G]), ([P K M Q,P B D F,P O R T,N O R S,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D K,k B Q B,k B K S,k E G K,k E I R,k A A F,k A Q J,k F K L,k I T D,k E Q Q,k B K R,k B B M,k E T L,k A F T,k G M A,k B R I,k B S I,k I O Q,k E D M,k G K T,k G L F,k E O T,k B I L,k K F A,k L D G,k F B B]),
  ([P I K O,N G I L,N M Q R,P I K M,P G L O,P A B D,P B D F,P M O R,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B K S,k E I R,k F A M,k A Q J,k A Q Q,k F A Q,k B I E,k B K R,k I M L,k G I B,k I Q E,k B J J,k G Q A,k F I R,k K F F,k I Q Q,k I B E,k F B B,k I A O,k I T B,k D M S,k E L I,k I O K,k I O L,k E O M,k D R S,k E D E,k I D T,k G T R,k I S L,k D I Q,k J I M]), ([N G I K,N J K O,P G L O,N D F M,N D F J],[k A A A,k A A I,k A A M,k B L D,k E I S,k B L B,k D S A,k E D F,k I D T,k I M E,k I O G,k D L B,k J I G]),
  ([N G I L,P A B D,P O R T,N O R S,N M Q R,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A B A,k E E B,k E G K,k E M I,k A A F,k A F A,k A Q Q,k F B I,k F A Q,k B B M,k E T M,k A B F,k A F T,k D B A,k G I B,k D A T,k G G E,k B S R,k E M Q,k L D L,k E Q J,k K M G,k E L R,k L D M,k E Q Q,k G G K,k K O J,k L D O,k F I A,k I O L,k J F S,k D M S,k A T J,k A G M,k A T I,k D S M,k D L F,k G M T,k I O D,k E O M]), ([N J K O,N D F M,P I K M,N E G K,P I L O,P E I O,P F G K,P O R T],[k A A A,k A A I,k B L D,k E M M,k B L B,k G O L,k B A O,k J G S,k I O E,k D L F]),
  ([P A B D,N O R S,N M Q R,P O R T,P O S T,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A B A,k L D Q,k E E B,k E G K,k E M I,k F A M,k A A F,k A F A,k A Q Q,k F A Q,k J Q I,k B B M,k I M L,k E T L,k E T M,k A B F,k B D D,k B F R,k D B A,k G I B,k G Q A,k F A R,k D A T,k E A Q,k G G E,k F I B,k B S R,k E M Q,k L D L,k E L F,k E Q J,k K M G,k E L R,k E R K,k B I T,k J J B,k J R L,k K G B,k G L R,k D K S,k K F F,k E F B,k I M T,k I O A,k F B B,k E D M,k L D R,k B J R,k G G L,k G O F,k B T L,k E O T,k E M S,k J I A,k K I K,k I S I]), ([N D F M,N A B D,P M O R,P O R T,P E L O,P I K M],[k A A A,k A A B,k A A I,k A A L,k A A M,k B K S,k E E B,k D D M,k D D R,k B K R,k I O E,k I Q A,k D I T,k F O S,k G S E,k I I T])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P O R T,P O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L A Q,k B K S,k E E B,k E I R,k E M I,k A A F,k G R O,k B K R,k E T L,k E T M,k D B A,k D A T,k G G E,k B S R,k E M Q,k A R A,k G I L,k L D F,k L D L,k L D S,k E Q J,k K M G,k D D M,k E G I,k L D T,k A G F,k F J S,k F K D,k F L I,k J R J,k K O J,k E O T,k E B I,k E Q Q,k A Q R,k I R E,k F L F,k D I T,k G S E]), ([P J K O,P B D F,N M Q R,P D E G,N J M O,N E F G,N F M O,N O R S,N D Q R],[k A A A,k A A B,k A A G,k A A L,k B K S,k B O M,k E G K,k E I R,k J D J,k B K R,k B B M,k F J L,k E L J,k E Q Q,k J R O,k J R K,k B J J,k E D E,k E A G,k F S G,k I M E,k J Q S,k E O M,k F J Q]),
  ([P B D F,P D F M,N A B D,N O R S,P O S T,P M O R,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A G F,k F J T,k E G K,k E I R,k E M I,k A F A,k D D L,k A Q Q,k F K A,k F K D,k I K A,k A G E,k B B M,k F L L,k F L K,k J D I,k J D L,k L E B,k E M O,k K O K,k K O O,k F K L,k G M A,k F K E,k A F R,k A F T,k D S K,k E D M,k A K A,k A G M,k L D G,k B E I,k D E E,k J R L,k F J R,k E R K,k I M J,k K A B]), ([P G I L,P D F J,N M Q R,P D F G],[k A A A,k A A B,k A A G,k A A M,k E M G,k G A R,k J Q I,k B M A,k G B T,k E Q J]),
  ([N K M Q,P K O S,P D F G,N A B D,P O S T,N M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K O K,k E Q J,k B K S,k E I R,k A Q Q,k G A O,k B K R,k G A K,k D J Q,k E O M,k G S G,k F L E]), ([N J K O,N B D F,P O S T,N I M O,N A B D,N M Q R],[k A A A,k A A G,k A A L,k A A M,k D D S,k D E A,k E I S,k E M O,k L E F,k F K L,k G B T,k G G B,k G S G,k L B O,k J Q M,k K L A,k D J T]),
  ([P K M Q,P G L O,P J M Q,P D E F,P O S T,N A B F,P D F J,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E I R,k A A F,k A Q Q,k F K L,k G B T,k E T L,k I E K,k E B S,k G F R,k D F D,k D F E,k F R D,k G B F,k J Q T,k E L D,k G I D]), ([P D F M,N A B D,N O R S,P O S T,P M O R,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L E D,k B K S,k E G K,k E I R,k E M L,k D D K,k D A L,k A Q Q,k A O S,k G E J,k A B B,k D D S,k D E A,k B K R,k B B M,k F Q L,k A O R,k G A K,k G A M,k L E E,k A R E,k E O M,k B I K,k G I L,k G B E,k E B J,k K J J,k L E G,k G G L,k B S E,k E J O,k K J I,k E L R,k L E I,k E Q J,k G A O,k D J Q,k E J F,k G S G,k K J G,k A I B,k F K T,k E L J,k E K R,k I R G,k F L J]),
  ([N K M Q,N A B D,P O S T,N D F M,N O R S,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E Q J,k B K S,k E E B,k E M I,k A A F,k D D M,k D D R,k A Q Q,k B K R,k K M G,k E T L,k I O D,k I O E,k E G I,k D I T,k I Q A,k G S E,k F K T,k I I T,k E O L,k F O T]), ([N A B D,N O R S,P M O R,P Q R S,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L E J,k E E B,k E G K,k E I R,k E M I,k A A T,k D D L,k D D M,k A Q Q,k G R O,k D E B,k B B M,k I O D,k A O D,k A O E,k A Q O,k L E K,k E O M,k I M E,k A O J,k F K L,k G M A,k I T D,k D E M,k D S K,k E D M,k F K F,k A G M,k F M S,k L D G,k K B I,k D E E,k K G B,k I M J,k E R K,k K B K]),
  ([N D F K,P F J K,P O S T,N G L O,P A B D,P D F Q,N F K L,P D E G],[k A A M,k D M K,k E A M,k I M G,k F B B,k E D T,k K E M,k K Q L]), ([P G I L,P K M Q,P O S T,P A B D,N F Q R,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B K S,k E G K,k E M I,k B D A,k J Q I,k A A F,k A Q Q,k I T D,k B K R,k B B M,k B E J,k G B T,k G J M,k E T L,k A Q O,k B I L,k G M A,k B E I,k D K L,k B S I,k F B K,k E B A,k E D M,k F R K,k G L F,k E Q Q,k K B F,k K F T,k E R K,k K A T,k K B K,k J F G,k D K S,k A L J,k L E M,k F T D,k A G B,k F F E,k D R D,k I E A,k G S Q,k D E M]),
  ([N B D F,N D F J,P O S T,N F Q R,N O R S,P K M Q,P R S T,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k D M F,k D M G,k D M I,k B K S,k E G K,k E I R,k A A F,k G J M,k B E I,k B D S,k B K R,k B B M,k I E D,k E T L,k D K L,k G M A,k A K G,k D F I,k D R S,k D S B,k D S E,k B S I,k D K B,k D S K,k E D M,k G Q M,k G Q Q,k G L F,k A D D,k G S R,k I E A,k D S S,k D T A,k E Q Q,k F E I,k F F E,k D Q K,k K B F,k D M L,k I M E,k D T Q,k D L B,k K F D,k J I G,k J L I,k F T D,k F E Q,k G S L]), ([N D F J,P K M Q,P O S T,N O R S,P R S T,P A B D,N F Q R,P M O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k L E O,k D K G,k E A K,k E G K,k E I R,k E M I,k A Q Q,k B Q E,k F F R,k I M M,k I T D,k L E Q,k K B E,k B B M,k A Q O,k B Q B,k A E E,k K B I,k F A Q,k F B B,k G M A,k F B K,k G K R,k K E M,k A Q D,k E O L,k K Q L,k A G Q,k K F G,k E J O,k D M S,k I Q G,k I Q B,k E K J,k E K D,k K O O,k K E S,k E O Q,k K J E,k K F I,k E L R,k I T T,k L D O,k D I A,k G E S,k K K R]),
  ([N J K O,P G L O,N B D J,P O S T,P G I K,P K M Q,N B D F,N F J K],[k A A A,k A A G,k A A L,k A A M,k E B T,k J Q O,k B I B,k B L D,k J Q M,k B O R,k F F R,k G G B,k D L T,k B L L,k I M B,k F T D,k J F F,k J I G,k D O S,k G T I,k D E O,k I E J,k E D I,k E D K,k G A T,k K L A]), ([P G L O,P G I K,N B D J,P Q R S,P R S T,P K O R,P O S T,P K M Q,N B D F,N F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G R S,k L E S,k B I B,k D J K,k E B S,k G L A,k G L G,k A A F,k A Q Q,k F F R,k I S D,k G G L,k J D J,k K L E,k E T L,k G A J,k B M S,k F G K,k G F R,k J Q B,k B M R,k I D I,k E Q G,k D J D,k J F F,k G I D,k I D G,k J Q R,k J Q T,k J I O,k E D K,k D O S,k I E J,k G T I,k D E O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P I L O,P A G I,P R S T,P Q R S,N J Q R,P L O R,N I K M],[k A A A,k A A B,k A A L,k A A M,k K J I,k K J K,k E I R,k J D I,k I D K,k F G K]), ([N I O S,P G I K,N B D J,P R S T,N O R S,P K M Q,N B D F,P O S T,P E F J,N B D K,N G I L,P Q R S,P L O R,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D J T,k D S I,k B I B,k E G K,k E M I,k G L A,k A A F,k B Q E,k F F R,k G G B,k I T J,k I D T,k E J K,k B Q B,k G G M,k G I L,k A D K,k F T D,k L F A,k D R D,k J F F,k E J O,k D F R,k G I O,k K Q L,k K Q T,k K R F,k B Q L,k F J J,k B R A,k K J L,k F R I,k K R I,k J S J,k G G E,k E B O,k L B K,k I E I,k F D M,k D E I]),
  ([N I L O,P G I K,N B D K,P R S T,N O R S,P K M Q,N B D F,P E F J,P O S T,N K Q R,N B D J,P J K T,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D J R,k D S B,k E J O,k B I B,k E M Q,k E G K,k E M I,k A A F,k F F R,k G G B,k I D T,k B Q B,k G I O,k K Q T,k E J K,k K R F,k A D K,k F T D,k B R A,k F J J,k D R D,k J F F,k K J L,k D F R,k K R I,k F R I,k G G E,k J S J,k L B K,k E B O,k F D M,k I E I,k D E I]), ([P G I K,N G I L,P R S T,P Q R S,N B D K,N O R S,P K M Q,N B D F,P O S T,N B D J,N F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E B S,k G L A,k I E Q,k A A F,k B Q E,k I T J,k A F M,k E T L,k G G M,k G I L,k D M S,k B S I,k G F R,k G E T,k E Q I,k E Q Q,k D B D,k L E T,k G G F,k B J A,k E L R,k L F B,k K K O,k L F D,k K K B,k L F A,k D K F,k A E T]),
  ([P E J M,P I L O,P E F J,P F G K,N O R S,N E J K,P J M Q,P J O R,P Q R S,P R S T,N B E G,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k D J D,k D R D,k E I R,k A A F,k I B Q,k I D G,k F D M,k G K R,k E T L,k F E K,k F G K,k D E O,k F I F,k I L R,k I L S,k K J E,k E L R,k J I G,k J D J,k E L J,k J J E,k J Q S,k D E I,k F L R]), ([N A B E,P G L O,P R S T,P K M Q,P M O R,P Q R S,N E J M,N B E G,N E K L],[k A A L,k A A M,k D E O,k D F B,k A Q Q,k G F S,k J I O,k J I S,k J D L,k I K J,k F L K]),
  ([P A B E,N E J M,P Q R S,P R S T,P M O R,P I L O,P B E J,P K M Q,P I K M],[k A A A,k A A B,k A A I,k A A L,k A A M,k B K S,k E E B,k D L K,k A Q Q,k F F R,k B K R,k A D K,k G T K,k D Q T,k F S R,k J K T,k D G B,k I D A,k J I R,k F G K,k J D L]), ([P I L O,P I K M,P K M Q,N B D F,N O R S,P R S T,P M O R,P Q R S,N B E G,P E F J,P D E J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A L D,k K I S,k B K S,k E G K,k E I R,k G L A,k A F F,k D A L,k F F R,k F T D,k G J M,k I T D,k I T J,k B Q B,k B K R,k D M R,k A D O,k G T S,k B B A,k D R D,k J Q I,k G E Q,k G I L,k B R I,k B A T,k B I K,k G E R,k D J E,k E O T,k L F F,k L F I,k L F G,k D J F,k E L R,k J F I,k K B D,k K J I,k D E I,k D G I,k F L O,k G B G,k E B L]),
  ([P K M Q,N O R S,P R S T,P O S T,P M O R,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k L E L,k B K S,k E G K,k E I R,k E M I,k A Q Q,k B Q E,k F F R,k F K L,k G F S,k G G B,k I T D,k I T J,k B K R,k A Q O,k B Q B,k G T S,k G E Q,k G I L,k F B K,k L E O,k L E R,k A F T,k G B T,k E B S,k L F E,k D J Q,k D R S,k E D E,k E J B,k I D T,k I E J,k A D K,k F T D,k L F J,k D R D,k B J E,k E J O,k B J B,k G I O,k K Q L,k K Q T,k K R F,k D J F,k B Q L,k J F I,k B R A,k D F R,k F J I,k F R I,k K J F,k J S G,k L B K,k E B L,k F D M,k I E I,k D E I]), ([P E J K,P D M Q,P O S T,P A B D,N K M Q,P B E J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A F,k F B I,k I I L,k E T L,k A F I,k F B Q,k F B L,k K O K,k I R F,k E M O]),
  ([N J M Q,N B D F,N F J O,N O R S,N G I L,P A B D,P Q R S,P R S T,P O S T,N K M Q,P E F J,P E F M,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B K S,k E G K,k E I R,k E M I,k E M L,k A A F,k B F D,k G K D,k B K R,k E T L,k B F E,k E O M,k K M G,k G A K,k G I R,k E L R,k D L T,k D E I,k F L M,k F L Q,k F M L,k I I B,k E B L,k J Q O,k K L M,k K O I,k F B L,k K L E,k E J T,k E Q Q,k K B L,k I R I,k D M B]), ([P E F J,P B E J,N O R S,P Q R S,P R S T,P O S T,N A B E,P E J M,P M O R,P J L R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A I M,k A J M,k A S J,k L E L,k L F K,k B K S,k E G K,k E I R,k E M I,k G R O,k A I R,k A T B,k F B I,k B K R,k B B M,k E Q J,k K M G,k I J Q,k A T A,k G K G,k A F I,k A F R,k I E K,k E R K,k G A J,k A M I,k K A O,k J O T,k L F L,k B J J,k J R J,k J R L,k D R J,k E O T,k J O R,k L F M,k L F F,k A I I,k I E J,k F L R,k E D E,k J Q L]),
  ([P B E G,P I K O,N J M O,P E G J,P J M Q,N B D J],[k A A A,k A A B,k F M S,k B K S,k E I R,k K G A,k B K R,k I E J,k E D E]), ([P J M Q,P F J K,P A B D,N A B E,N O R S,P O S T,P Q R S,P R S T,N K M Q,P E J M,P B E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B Q D,k F O F,k I K I,k I L B,k E G K,k E I R,k A A F,k F B I,k A R A,k K O K,k K O M,k F B R,k F Q F,k B B M,k G K R,k E T L,k A F I,k A R F,k E M O,k E M S,k F O D,k A L T,k I S L,k L F L,k J D J,k J D A,k K A M,k E O L,k E G B,k E Q Q,k E D M,k L F Q,k A B L,k D E M,k J F K,k D F I,k I E D,k F A Q,k F B B,k I O T,k K F G]),
  ([N B E G,P B E F,P Q R S,P R S T,P A B D,P I L O,N O R S,P D E M,P M O R,N E Q R,N E F J,P G L O,P I J M,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A O,k A B L,k D E M,k D E O,k E I R,k D A L,k J G G,k J F R,k A L F,k F M G,k I K E,k F A Q,k J R J,k J R L,k F B R,k E O T,k D F I,k J D D,k I E D]), ([N E I L,P F J K,P O S T,N K M Q,P A B D,P I J M,N A B E],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k D E R,k D T B,k E E B,k A A F,k D L F,k A J I,k I I I,k E T L,k I O D,k F B L,k A O S,k F A Q,k A O R,k I E B,k F B Q,k L F L,k I R J,k K O K,k E F F])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N B D F,P B E G,P A B D,N O R S,N A B E,P F J K,P O S T,N K M Q,P B E J,P Q R S,P R S T,P E J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I F M,k L F R,k B K S,k E G K,k E I R,k E M I,k A A F,k F B I,k G R O,k A O S,k B K R,k B B M,k E T L,k I E J,k E K S,k E O M,k K M G,k A O R,k G E Q,k E D E,k L F T,k E R K,k L F L,k B B A,k J I I,k B A T,k G G L,k K B F,k D F B,k B T L,k E G B,k E Q Q,k E F I,k I J E,k J R K,k K A M,k A O O,k E D M,k F B L,k I I E]), ([P B E J,N A B E,P E J M,P Q R S,P R S T,N O R S,P O S T,P M O R,P J L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L E L,k L F K,k L F O,k B K S,k E G K,k E I R,k E M I,k A A S,k I F G,k D A L,k G R O,k F B I,k B F K,k A I Q,k E B S,k B K R,k B B M,k E L F,k K M G,k A F I,k G R K,k B E M,k L F R,k B D D,k E L R,k E R K,k E M Q,k B D I,k E K S,k E O M,k A R A,k G Q J,k L F T,k A M D,k B A K,k G A J,k L F S,k F M Q,k L G A,k D F T,k F A Q,k I M T,k I O A,k I O G,k E D M,k J G S,k J I I,k G O M,k G M F,k B T L,k E Q O,k E F I,k J A K,k K A M,k K I K,k F A T,k F J F,k I S I,k I D L,k J I B,k I G D,k I S T]),
  ([P B D F,P B E G,P E I K,P B I K,N O R S,P M O R,P D G Q,P E J K,N E Q R,P Q R S,P R S T,P J L R,P F G K,P O S T,P E J L,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L E L,k L F K,k E G K,k E I R,k E M I,k E M J,k D A L,k G R O,k F A Q,k F B I,k B B M,k B S A,k E Q J,k K M G,k I E J,k E L O,k E R K,k D K S,k I O B,k A T Q,k K A O,k K I L,k F A T,k F J F,k I S I,k I D L,k J I D,k I G F,k I S T]), ([P B E G,P E J L,P J L R,P Q R S,P R S T,P B J K,P B I K,N O R S,P M O R,P D G Q,P F G K,P O S T,P E I L,N B E J],[k A A A,k A A B,k A A G,k G F J,k A J D,k B B A,k E G K,k J M B,k B A E,k B B M,k A J G,k F O J,k L G D,k I J S,k G E Q,k K A O,k A T Q,k A T R]),
  ([N A B E,P E J M,P Q R S,P R S T,P O S T,P M O R,P J L R,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k L E L,k L F K,k L G B,k B K S,k D T B,k E E B,k E G K,k E I R,k D A L,k G R O,k B F K,k A B R,k D E T,k B K R,k G S I,k G S J,k G S K,k I E L,k E Q J,k G R K,k D F Q,k B A F,k D F M,k D J I,k D J Q,k E M Q,k B B Q,k G I T,k I J R,k I J T,k D E I,k G Q J,k J M B,k A L O,k L G E,k D E M,k J F S,k F M G,k F M L,k I K E,k J R K,k K O K,k F B R,k E Q Q,k E M O,k J D J]), ([P B E F,P D F M,P M O R,P Q R S,P R S T,P E J L,P J L O,P A B E,P E F Q],[k A A O,k I B S,k F D D,k F G K,k J G R,k J D F]),
  ([P B I K,P E F Q,P Q R S,P R S T,P A B D,N E Q R,P J K R,P E J K,P J K O,N O R S,P M O R,P I K M,P E J L,P J L O,P A B E,P F J M,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k J Q B,k I F S,k B K S,k E I R,k D A L,k G R O,k E Q Q,k L G G,k B K R,k I G K,k J O T,k J R K,k D R S,k I D T,k I E F,k I R F,k J B J,k J O O,k F B L,k F G K,k D J K,k I I O,k I D I,k E O M]), ([N F Q R,P E J L,N E Q R,P Q R S,P R S T,P A B D,P M O R,P F J M,P J L O,P A B E,P E J K,P J K O,N K R S,N O R S,P I K M,N B D F,P J L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J L L,k E M S,k B K S,k E I R,k D A L,k G R O,k L G I,k B K R,k D T K,k K A I,k D R S,k I D T,k I O G,k I R F,k J B J,k L G G,k F B L,k F G K,k I E F,k I I O,k J O O,k E O M,k D J K,k I D I]),
  ([P F Q R,P F G M,P I L O,P E I L,P O S T,P I K O,N K R S,N J M O,N B D F,P I K M,P E O Q,P D J Q,P Q R S,P R S T],[k A A A,k A A B,k A A I,k A A M,k A A O,k J I R,k F J F,k G E Q,k G K G,k E M S,k B K S,k D T B,k E I R,k B D R,k A O I,k A O S,k A T B,k B K R,k G Q J,k I E D,k I F M,k I F S,k D R S,k D R D,k D F M,k J F S,k I O G,k J M A,k D K S,k G S M,k I D M]), ([N B I K,N B E F,P J K O,P D E M,P O S T,N B D Q,P F J M,N J M O,N M Q R,N F Q R,N A D M,N K R S],[k A A A,k A A B,k A A G,k D T K,k B K S,k D T B,k E I R,k K A I,k B K R,k D F M,k D R S,k I A L,k I E F,k E O L,k E O M,k G A F,k I K M,k J J J,k D R O]),
  ([P F G K,N J M O,P O S T,P M O R,N E Q R,P J K O,P A B E,P Q R S,P R S T,P E J K,N O R S,N B D F,P J L R,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k G K O,k J Q B,k L E L,k L F K,k B K S,k B O M,k B O O,k E I R,k I Q S,k G R O,k B T L,k B T G,k E L J,k E Q Q,k B K R,k E I D,k E Q J,k E M S,k E M Q,k J Q S,k B M D,k B D L,k J A M,k J O E,k J O F,k A R A,k L G K,k J L K,k L G J,k D L J,k A M A,k J B J,k F B R,k F G K,k A E I,k I B S,k I D B,k L G L,k I G K,k I J L,k J O T,k G A F,k J R K,k E O L,k D J Q,k I A M]), ([N F G K,N B F G],[k A A A,k A A B,k A A G,k D R J,k E I R,k B B R,k B J J,k B G T,k B J K]),
  ([P I J M,N F J O,N G I L,N B E F,P O S T,N K M Q,N O R S,P A B D,P Q R S,P R S T,P E F M,P B G I],[k A A A,k A A B,k A A G,k A A I,k A A O,k D Q E,k E G K,k E I R,k E M L,k A F A,k A T B,k F Q G,k G I R,k I I R,k A T A,k L F M,k D K J,k F D R,k F Q Q,k K L M,k K O I,k D Q A,k E J T,k K B L]), ([N D Q R,P F K O,P J M Q,N O R S,N B E G,P F G K,P J O R,P Q R S,P R S T,P E F J,P D E J,P I L O,P E F K,P J K R,P M O R],[k A A L,k A A M,k J B J,k A Q Q,k L F F,k J D L,k J I J]),
  ([P J K O,P A B E,P D E J,P O S T,P M O R,P B I K,P J M Q,P E M Q,P Q R S,P R S T,N O R S,N B E G,P J O R,P E F J,P E F K,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k G K Q,k L E L,k L F K,k B Q Q,k B K S,k B O O,k E I R,k E M K,k B R T,k D A L,k A L T,k A Q S,k G G L,k F B I,k B B K,k E A A,k E F T,k E I D,k G G R,k B K R,k K M G,k A R I,k E J F,k I E K,k A M F,k A K O,k A S Q,k E J J,k E R K,k G I L,k L G O,k G A J,k I L E,k J O O,k J O S,k J O T,k A B S,k D R O,k I J O,k F E K,k I L T,k I M A,k E I G,k E L J,k J I F,k L G R,k B A S,k F B R,k F G K,k I K M,k I B T,k I D D,k J Q S,k D Q T,k D F F,k F T K,k J M R,k I G O,k I D A]), ([N J K O,P J M Q,N J Q R,N O R S,P D E J,P E F M,P D E M,P O S T,N K M Q,N I J M],[k A A A,k A A L,k A A M,k A A O,k E M O,k A L T,k B O R,k J K B,k K O K,k G A A,k F R T,k F T O,k B B J,k L B J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N A B E,N B E F,P Q R S,P R S T,P O S T,P M O R,P J L R,N O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A B I,k D E I,k L E L,k L F K,k L G F,k E I R,k G R O,k F B I,k E L F,k I E K,k J G B,k D F D]), ([N E J M,N B E F,P A B E,P O S T,P M O R,P B I K,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L E L,k L F K,k E I R,k D L K,k D A L,k A Q Q,k B B E,k G R O,k F B I,k A M A,k D R D,k E F O,k E Q J,k I E K,k A I Q,k A R G,k B R I,k G K R,k I G K,k A I I,k J F J,k G I L,k F D O,k A S K,k A T B,k B E E,k L G T,k E F R,k J Q L,k A T A,k D Q F,k L G S]),
  ([P J M Q,P J K R,P R S T,P A B E,P E M Q,P Q R S,P B I K,N O R S,P J K O,P O S T,P M O R,N B D F,P J L R,P E J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k G K Q,k L F K,k F D M,k E E B,k E I R,k J A M,k E Q J,k D R D,k G K R,k I E L,k I F K,k L G O,k A M G,k G A J,k J Q B,k J Q D,k E Q Q,k E O L,k L G M,k G A F,k B A F,k I J L,k D L J,k I D B,k J B J,k F G K]), ([P J K O,N B E F,P O S T,N O R S,P Q R S,P R S T,P B I K,P M O R,P J L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k L E L,k L F K,k L I A,k B K S,k B O O,k E I R,k A F A,k G G L,k G R O,k L I B,k B K R,k B T L,k E Q J,k K M G,k E M S,k I F K,k I G K,k E R K,k J A M,k A T B,k A M G,k A T A,k G A J,k L I D,k J O T,k E O M,k K L E,k J R J,k J R L,k G I R,k E Q Q,k E O S,k D K J,k J R K,k D R S,k I E F,k L G Q,k F R E]),
  ([N B E F,P B I K,P O S T,N K M S,P Q R S,P R S T,N O R S,P M O R,P J L R],[k A A A,k A A B,k A A G,k A A I,k A A O,k L F K,k L I A,k L I E,k B K S,k E I R,k G R O,k L I B,k E M O,k B K R,k E Q J,k K O K,k I F K,k I G K,k A T B,k F R T,k A T A,k D K J,k F E S,k G I R,k G I T,k E O M,k D J Q,k F T O,k G S O]), ([N D E J,N E F M,P I K M,P G K M,P M O S,P O S T,P J L O,N G K O],[k A A A,k A A B,k A A I,k B K S,k E I R,k D L J,k B K R,k I D T,k J G R,k J G T,k D R S,k G E I,k J F S,k I O A,k D K S]),
  ([P G I K,P J M Q,N G K L,P M Q T,N M Q R,N J M O,P A B D,P I K M,P D G I],[k A A A,k A A G,k A A O,k I O L,k B I B,k J Q L,k F A Q,k A Q B,k L D A]), ([P J M Q,P M Q T,P B E F,P G K M,N G K O,N M Q R,N J M O,P A B D,P I K M,P G L O,P I L O,P D E J,P D J Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B K E,k F T O,k A R F,k B K S,k E G K,k E I R,k A Q Q,k F B I,k J I O,k F B Q,k B K R,k B B M,k F G F,k D L B,k G M T,k A Q I,k K G B,k A G R,k D M S,k L I I,k E D E,k I E J,k I M E,k D E O,k G D L,k G T I,k E D A]),
  ([P D F M,N E G I,P A B E,N D F G,P I L O,P M Q T,P M O S,P O S T],[k A A G,k A A O,k G E I,k F F K,k J R L,k G S A,k D Q K]), ([N J K O,P B E F,P Q R S,P R S T,P M O R,P J L R,N O R S,P O S T,N K M S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L E L,k L F K,k E E D,k E I S,k E M O,k E M I,k B O R,k G R O,k F B I,k B F K,k B S M,k K O K,k E L F,k E Q J,k K M G,k I E K,k G R K,k F M L,k B R G,k E L R,k E R K,k L G O,k E M Q,k G O M,k A R A,k L I G,k L I J,k E F O,k E O M,k L G F,k G A K,k J F R,k D K S,k L I K,k I O A,k I O D,k J G S,k D L F]),
  ([N J M Q,N D F M,P J K R,P Q R S,P R S T,N E F M,P B E J,P O S T,P M O R,P J L R,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A O,k E G K,k E I R,k G R O,k B B M,k E F O,k E K S,k E O M,k L G B,k J F R,k I A R,k D K S,k A E S,k I M T,k F J F,k E D M,k K A M]), ([P M Q T,N D G I,P I L O,P A B D,P B D F,P J M Q],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k E A R,k A A F,k A Q Q,k B G K,k B B O,k E T L,k F G F,k B G J,k G M T,k F B B,k I M Q,k I T G,k A E D,k K G B,k D G L]),
  ([N J M O,P A B E,P I K M,N D F M,P E K M,P B I K,P F M O,P O S T,N E J M,P I L O,N I J M],[k A A I,k E F M,k J I R,k F I S,k D L F,k I A S,k I O E,k A J K]), ([P J M O,P F J M,P R S T,P M O R,P Q R S],[k A A J,k A A L,k A A M,k K B I,k D A L,k A Q Q,k G E Q,k I T G]),
  ([N D F M,P D E J,P O S T,P B I K,P J K O,P R S T,P M O R,P Q R S,P J L R,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L E L,k L F K,k L I E,k B O O,k E E B,k E G K,k E I R,k D A L,k G G L,k I Q G,k A Q Q,k I O G,k G R O,k F B I,k B B M,k B T L,k F M G,k A O E,k D R D,k E F T,k E Q J,k K M G,k E F I,k B D F,k L I R,k I F S,k E L R,k E R K,k L I M,k G K R,k E O L,k F I S,k G Q B,k K F G,k I Q R,k F B B,k I A O,k I S L,k I T E,k J I O,k J I R,k L I Q,k E Q O,k D E O,k D E R,k L F Q,k I E E,k E D M,k I O O]), ([N A B E,N J M O,N E F G,P J K O,N B D F,N F Q R,N L R S,P Q R S,P R S T,P O S T,P M O R,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D E I,k L E L,k L F K,k B K S,k B O O,k E G K,k E I R,k G G L,k G R O,k F B I,k B K R,k E O G,k B B M,k B T L,k E Q J,k K M G,k L G F,k E M S,k E L R,k E F O,k K A M,k J I O,k E D M,k D E O,k I E A,k I E J,k L F Q,k E D E,k E Q O,k J Q L,k G D B,k F L R,k E B S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N I K O,P A B E,P B E F,P J K O,N F Q R,N O R S],[k A A B,k A A L,k E Q Q,k F G A,k K B F,k G T I,k E B S]), ([N E J M,N J M O,P E G J,N G K L,P I K O,N B D J,P G K O,N M Q R],[k J I M,k E F O,k D Q Q,k L F Q]),
  ([N A D Q,P E J M,N F Q R,P J K R,P A B E,P B E F,P D M Q],[k A A B,k I B S,k A E I,k J L K,k I A J,k D R D]), ([N J M O,P D F M,P M O R,P Q R S,P R S T,P B E F,N O R S,P J K O,N L R S,P O S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k L E J,k B K S,k E G K,k E I R,k G G L,k A O S,k G E J,k F A Q,k F B I,k B K R,k E O G,k B B M,k F L L,k B T L,k A O R,k G E Q,k I E I,k E M S,k K A O,k L I T,k E B L,k K A M,k B J J,k F D D,k L J A,k E D M,k J R A,k K B B,k A S M,k E L J,k E B S,k L J B,k L J D,k F G K,k J D A,k J D F,k I E A,k J G K,k D Q Q]),
  ([P D F M,P B E F,P Q R S,P R S T,P M O R,N O R S,P J K O,N L R S,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L E J,k L F K,k L J E,k B K S,k E G K,k D A L,k G G L,k A Q Q,k G E J,k F B I,k L I R,k B K R,k B T L,k I T K,k J D L,k E Q J,k I E I,k B E J,k G I L,k F B R,k J Q L,k E B L,k E B S,k E J J,k I K D,k J T D]), ([P B I K,N O R S,P R S T,P Q R S,P M O R,P O S T,N L R S,N K M S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L E L,k L F K,k B K S,k E B E,k E G K,k E I R,k G R O,k F B I,k B K R,k E O G,k B B M,k E Q J,k I E K,k L I F,k I F K,k I G S,k L G O,k L I L,k B D R,k G G L,k L J F,k G Q J,k B T L,k A L F,k I F S,k L I S,k E M S,k A L R,k D L I,k D L J,k I D T,k J A K,k J A M,k D L E,k D L F,k D R S,k A M G,k J F S,k G A J,k D K S,k L G D,k A L J,k I G M,k E B A,k K A M,k K I K,k F A T,k I S I]),
  ([P F Q R,N J M O,N G Q R,P I L R,P F G K,P O S T,P I K M,P G K M,P J L O,N B I K,P A B E,P E J M,N J Q R,P Q R S,P R S T],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k D D J,k F J F,k G E Q,k G K G,k A K L,k B K S,k D T B,k E I R,k E M I,k G R O,k D D G,k A E S,k A O S,k I T D,k A T B,k A K S,k B K R,k L E A,k I A R,k K M G,k D F M,k D R D,k K R J,k I O G,k D T T,k D L J,k G S M,k I D T,k J M B,k D R S,k I D M,k J F S,k D K S]), ([N D F M,P D E J,P E J M,N M Q R,P A B E,P D G I],[k A A A,k A A B,k A A M,k E I R,k I O G,k I O K,k D R D,k E O M,k F D M]),
  ([N K O S,N J M O,P Q R S,P R S T,N O R S,P E J M,P O S T,P M O R,N L R S,N B I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B T L,k L E L,k L F K,k D T J,k A K L,k E M O,k B K S,k E I R,k E M I,k E M K,k G R O,k B T R,k D T K,k E M S,k F B I,k B F K,k D T G,k B O M,k B K R,k E O G,k B M D,k E L F,k D T R,k B M E,k I E K,k L G F,k A R A,k L G O,k G I L,k B D O,k G Q J,k L J I,k K A I,k K A J,k D R S,k E A S,k E D E,k I D T,k F D J,k A M D,k L J J,k G A J,k L J E,k I E F,k A S J,k J O O,k J O T,k D R O,k J R J,k E O T,k J O R,k L G Q,k E O M,k L F F,k F T F,k J B J,k E L I,k F B R,k J Q S,k I K M]), ([P E F G,P M Q T,P E J M,N M Q R,P I K M],[k A A A,k A A B,k A A G,k A A I,k B K S,k E I R,k G I T,k B K R,k G I R,k D R S,k E O M,k I D T,k F T O]),
  ([N J M O,P E J M,P O S T,P Q R S,P R S T,P M O R,N O R S,N K M S,N L R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L E L,k L F K,k L J G,k B K S,k D T B,k E I R,k E M I,k G R O,k F B I,k D T G,k L J K,k E O G,k E L F,k K M G,k I E K,k B S M,k G G L,k K O K,k B R G,k L G O,k L I L,k L J L,k G O M,k D K J,k F R T,k I G J,k L I G,k E O M,k F T O]), ([P E J M,P M O R,P R S T,P Q R S,P O S T,N O R S,N K M S,N L R S],[k A A J,k A A L,k A A M,k L J M,k D A L,k A Q Q,k J Q D,k I S E,k G A J]),
  ([P J M O,P B E J,P Q R S,P R S T,P O S T,P M O R,N O R S,N B I K,N L R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k B R L,k L I R,k B K S,k E E B,k D A L,k A Q Q,k B O R,k B Q F,k B K R,k E O G,k A O E,k F G B,k I T K,k J D L,k G G R,k L J F,k G I L,k F G K,k D T K,k L I A,k G T K,k I D A,k D Q T,k J M R]), ([N B E F,P J M Q,P G L O,N J M O,P B E J,N E F G],[k A A I,k A I Q,k D O S,k D K J,k J Q T,k F R D]),
  ([P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L E A,k B K S,k E E B,k E I R,k E M I,k A A F,k A Q Q,k G R O,k D D A,k B K R,k E T O,k L E L,k L F K,k F B I,k B F K,k E F T,k E I D,k E L F,k E Q J,k K M G,k I E K,k G R K,k E L R,k E R K,k K R J,k L G O,k E M Q,k E O G,k B D L,k G G Q,k B T A,k L J G,k L J O,k B B B,k E F O,k J G B,k D R D,k L J Q,k E F M,k J I O,k J I R,k L J R,k G Q B,k D L B,k D L F,k L I L,k G G L,k I Q R,k L J E,k D T J,k A O D,k I O E,k I Q G,k I M E,k D Q T,k F I S,k K F G,k E D E,k I E B,k I A O,k K G A,k F B B,k I E E,k I S S]), ([P K O S,P J K O,P R S T,P Q R S,P F J K,N O R S,N K Q S],[k A A L,k B T M,k B T J,k K B F,k I T E,k G E Q])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N E J M,P D G Q,P J K Q,P Q R S,P R S T,P I K O,N J M O,N D F J,N K R T,P G K O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k J I Q,k J I M,k B K S,k E E B,k E I R,k G R O,k E E J,k D L A,k B K R,k E F O,k I M E,k D I T,k D Q T,k E D E,k G T A,k K A I,k K G A,k F F L,k F J F,k F Q F,k I S S,k I L A,k I E E,k G S E,k I D L]), ([P J M Q,N D F Q,P I K O,N A F Q,N J M O,N E F O,N G Q R,P J K R,P E J M],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k B R K,k I D Q,k I S L,k B K S,k D T B,k E E B,k E I R,k D K R,k J A K,k G F R,k D J D,k D D O,k B K R,k I D T,k I S F,k B M I,k B A D,k J M A,k I D L,k D R S,k J F S,k K G A,k D K S,k B K B,k I D M,k B K A,k G S M,k I S I,k D F M,k J I B,k I G F,k I S T]),
  ([N D F Q,P J K R,P I K O,P M O S,N D F M,N E F M,N J M O,P E J M,P Q R S,P R S T,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A S L,k B K S,k D T B,k E E B,k E G K,k E I R,k E S I,k J A E,k G R O,k B F B,k B K R,k B B M,k B F R,k F J F,k B D I,k I S G,k A E S,k G Q J,k J A K,k L K B,k E K S,k E O M,k I B G,k I O D,k J F R,k D I T,k D D M,k D K S,k I D L,k I M T,k I G E,k E D M,k I S T,k K I K,k J I B,k I S I]), ([N J M Q,N E F M,P E G J,N D F M,N M Q R],[k A A A,k A A B,k A A I,k E K S,k E O M,k E I R,k I M T,k J F R,k D K S]),
  ([N E G I,P E G J,N D F M,P I K O,N J M O],[k A A A,k A A B,k A A I,k B K S,k D K S,k B K R,k I M T,k E D E,k K G A]), ([P J K O,N D F M,P Q R S,P R S T,P D E F,N O S T,N K Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D D B,k E M R,k B K S,k E G K,k E I R,k A A F,k I Q G,k A Q Q,k G R O,k D D D,k B K R,k B B M,k E T L,k E T O,k E T Q,k A O D,k A O E,k F R O,k G F R,k B G A,k A M K,k E A K,k L I R,k I R M,k L J T,k G Q J,k B T L,k B T Q,k E L K,k E Q S,k E M S,k B T O,k B M I,k J A K,k L K A,k L K D,k G E Q,k K A M,k E D M,k L K E,k L K F,k G K R,k I M E,k J F S,k D D L,k D J Q,k D R S,k G T B,k I D T,k I E D,k A E A,k F B B,k F G K,k K F I,k J B K,k E O Q]),
  ([N F Q T,N J M R,N D F K,N B D I,N I J M,N O R S,P E G I,N E F K,P E G L,N E F M,P M O R,P R S T,P K R S,P J K Q,P F J K],[k A A A,k A A B,k E O Q,k K F E,k G Q R,k K E O,k E M K,k K F I,k B F G,k K R A,k B G A,k J F G,k J G L,k E J R,k E L R,k I T Q,k K J D,k D O K]), ([P F Q T,N E F M,P B E F,P E G I,N M Q R,N D F M,P E J M,P D F Q],[k A A A,k A A B,k A A I,k A A M,k A S L,k B K S,k E I R,k A O F,k B K R,k I M E,k D D L,k F B B,k I E D,k I F M,k I G A,k D R S,k D R D,k D F Q,k J F S,k A B R,k E Q J,k F D G,k J K L]),
  ([P M R S,N E F M,N I J M,N O R S,P E G I,N E F K,N D F M,P M O R,P R S T,N F Q T,P J K Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k K F I,k D T B,k E I R,k A Q Q,k J A A,k A O D,k A Q O,k G I I,k E M S,k E A K,k I M E,k A O J,k D D L,k D L B,k F B I,k L K I,k A G S]), ([P E F M,N D F M,P D E F],[k A L F,k A L G]),
  ([N F Q T,P E G I,N D F M,N O S T,N J K O,N E F M,N E F K,P R S T,P J K Q,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k D D B,k B G R,k E I S,k E M I,k A A F,k A Q Q,k D D D,k J F R,k E T O,k A O D,k L K K,k E A K,k K B E,k E Q L,k K M Q,k J F S,k E L T,k L D O]), ([N G I K,P F Q T,N M Q R,P A B D,N O R S,N J K O,N D F M],[k A A A,k A A B,k A A L,k A A M,k B L D,k E I S,k E M I,k A Q J,k A Q Q,k B O T,k B L B,k A O D,k E J B,k D S A,k L D O,k I E D,k E L R,k F B B,k K M G,k I T A]),
  ([P E G I,N D F M,P B E F,P Q R S,P R S T,N J K O,N O S T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k D D B,k E E D,k E I S,k E M I,k A Q Q,k B O R,k G R O,k D D D,k A T F,k F L L,k A O D,k A O E,k A Q O,k D K J,k I M E,k B E I,k A O J,k L K L,k D D L,k D L B,k I M S,k L K E,k B Q A,k L K M,k L K O,k J F S,k E Q J,k I T D,k F B B,k G E Q,k L K J,k D M K,k J I O,k K B K,k E L R]), ([N G L O,P F Q T,N D F K,P D E G,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E L R,k B K S,k E G K,k E I R,k E M I,k A O A,k A O B,k G R O,k B K R,k B B M,k I M E,k K M G,k E D E,k F K L,k G M A,k I T D,k G L A,k D S K,k G E Q,k A G M,k K B E,k K B K,k K J K,k D M K,k E D G,k F B B,k I M J,k D E E]),
  ([P K M Q,N D Q R,N J M O,N O R S,P J L O,P D E G,N D F M,N A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k E G K,k A Q Q,k B Q E,k F K L,k B B M,k A O D,k B Q B,k D E G,k G M A,k J D K,k E D M,k E R K,k F S L,k L D G,k K G B]), ([P B D F,N G J O,P R S T,N O R S,N I K O,N D F M,P G I K,N J M O,P D E G,P Q R S,P D F Q,P F Q T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k E Q Q,k A G I,k F K F,k F B B,k E M I,k A Q Q,k G R O,k F L K,k D D M,k D D Q,k D D R,k A Q O,k J B O,k A O J,k L K R,k B J T,k L K S,k E Q J,k K M G,k I O E,k I O L,k E G I,k B A M,k I Q I,k E F B,k K A L])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P D F Q,P F Q T,N J K O,N O R S,N D F M,P R S T,N J M O,P Q R S,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k G E Q,k B L D,k E D D,k D K S,k A Q Q,k B L B,k E O T,k B B O,k A O D,k A Q O,k E D F,k K A Q,k A M K,k A O J,k L K T,k L K R,k A F Q,k D L T,k D O F,k K A T,k I O O,k E R K,k E D M,k K F T,k I E A,k D Q K]), ([N B D F,N D F Q,P D E G,N J M O,N O R S,N I K O,P Q R S,P R S T,N D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D M Q,k D B O,k D M M,k B L A,k B K S,k D T B,k E E B,k E G K,k E M I,k E M J,k E Q O,k A Q Q,k I T D,k G R O,k F J F,k K B Q,k B E T,k E O T,k B K R,k B B M,k I T E,k A O D,k B S A,k E Q J,k K M G,k B F F,k D M G,k I E B,k E R G,k I F S,k B R F,k E R K,k B D I,k D Q T,k I F T,k D F M,k G Q T,k G Q J,k I O E,k D T M,k D L F,k J I I,k J L T,k I O G,k I D M,k G S M]),
  ([P E I L,P A B D,N A F Q,N G Q R,N D F Q,P D E G,P J L R,P R S T,N M Q R,N D F M,P I L O,N J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J I I,k D T D,k E M M,k B K S,k A A F,k I T D,k I O G,k B K R,k E T L,k E L F,k E Q J,k D L J,k I O A,k J M B,k J G S,k A L Q,k I D M,k K I M,k A L O,k G S M,k I S I,k I D L,k D F M,k J I D,k I G F,k I S T]), ([N A B D,N B D J,P I K M,N D F M],[k A A A,k A A B,k A A I,k B K S,k E E B,k D D M,k B K R,k G S E,k I O E,k D I T]),
  ([P F Q R,P B D F,P R S T,N E G I,N D F M,P I L O,N D F Q,P J L R,N J K O,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k F J F,k F Q F,k B L D,k E D D,k E E D,k B K S,k D K S,k A Q J,k A Q Q,k I T D,k G R O,k A E S,k A K B,k B L B,k F J L,k B K R,k A O E,k E Q J,k I I T,k E D F,k I M L,k B F B,k L L E,k I B L,k I O L,k B D R,k G R A,k G Q J,k L L D,k D L F,k I O D,k I O E,k E O M,k D I T,k D Q T,k L I O,k A E J,k K O M,k E E I,k J A J,k K I D,k I D L,k I D O,k I E E,k E D M,k I O O]), ([N D F Q,N D F M,P R S T,N E G I,N J K O,P Q R S,N J M O,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k E S G,k B L D,k E D D,k E E D,k E M I,k E M J,k A R O,k D K S,k A Q Q,k I T D,k G R O,k B L B,k E O T,k B B O,k B F K,k B S A,k E L F,k E Q J,k K M G,k E B M,k L L B,k G R K,k E L O,k I O A,k B R F,k E L R,k E R K,k B B Q,k A F A,k E M Q,k I O B,k L L F,k A R A,k J A E,k J A F,k K A O,k K A S,k E M S,k A T Q,k J G S,k K O M,k D L J,k D L F,k I O D,k E O M,k F L E,k L I J,k D E G]),
  ([P I K M,N M Q T,N I K R,P R S T,N D F M,P D E I,P G I K],[k A A G,k I O E,k G L A,k E E I,k K O M]), ([N A B D,N D F M,P J O R,N F Q T,P R S T,N K M R,N M Q R,N I K R,P G I K],[k A A A,k A A B,k A A I,k A A L,k A A M,k E E B,k E M K,k D D M,k D D O,k A Q Q,k B O L,k I O D,k A O D,k A O E,k I O I,k E O M,k E A K,k K E R,k K E M,k L L I,k K Q Q,k E Q J,k E Q L,k E F K,k F K L,k K F I,k D E G,k J A B]),
  ([N I K M,N D F M,N F Q R,N L R S,N O R S,N J M O,N F Q T,P R S T,N E G I,N E F I,P A B D,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E S J,k E Q J,k E B K,k B K S,k D K G,k D K S,k A Q Q,k F F R,k B B M,k E O G,k A O D,k A Q O,k G M A,k A D M,k E A K,k A O J,k D K B,k E B A,k A E M,k K B E,k K E M,k A E B,k A L J,k E Q L,k K K S,k F T D,k K F I,k D J J,k E D L,k B G A,k I T R,k J A A,k J A B,k B D B,k I T S,k E F I,k K E K,k D G L,k K F E,k D I S,k B D A,k J R L,k I A D,k E R K,k E E A,k J T R,k I T O,k D G R]), ([N D F M,P B E F,P Q R S,P R S T,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L J S,k B K S,k E G K,k E I R,k E M I,k E M K,k A A F,k A Q Q,k G R O,k D D B,k B K R,k B B M,k F L L,k A O D,k A O E,k D D D,k E T O,k D K J,k E A K,k B E I,k L I R,k I M D,k B D D,k B F J,k G R K,k E M Q,k G G Q,k L K G,k B L D,k E M M,k L K Q,k B L L,k E O T,k D K S,k E D E,k L L G,k E D I,k G E Q,k L L A,k K A I,k K A S,k K B E,k K E M,k L L J,k K Q Q,k L L K,k B I M,k G L A,k I O A,k K M G,k E R K,k J G S,k D L F,k L L I,k B G J,k B G K]),
  ([N F M O,N D F G,N A D F,N E G I,N B E I,P I L O,N E F M],[k A A G,k J G O,k J R L,k D E R,k D Q K,k G S A]), ([N J M Q,N K M S,P B E F,P Q R S,P R S T,P D F M,P M O R,N A D F,P I L O,N E F M,N B D M],[k A A A,k A A B,k A A G,k A A O,k E E B,k E G K,k E I R,k A O S,k G E J,k B B M,k A O R,k G E Q,k E F O,k E K S,k E O M,k G A K,k I I I,k J F R,k L L M,k B G A,k J D F,k G E M,k F G K,k B T F,k E M S,k K A M,k L J D,k E D M,k D E M,k I I E]),
  ([P M Q T,P I K M,P B E F,P Q R S,P R S T,P D F M,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D B J,k L J S,k B K S,k E G K,k E I R,k E M I,k E M K,k A Q Q,k F B I,k G G B,k A O S,k F A Q,k F F K,k F M L,k G E J,k G E L,k G G F,k D B E,k D D B,k B K R,k B B M,k I E K,k A O R,k G E Q,k E L F,k K M G,k K M M,k D B B,k A F M,k L G O,k A R E,k F B Q,k E L S,k E R L,k E O G,k K A R,k G I L,k L L O,k K A O,k B R S,k F G F,k G M T,k D O D,k B R R,k B J L,k D S K,k E D M,k K S S,k D J Q,k E D E,k G T B,k G T R,k I E J,k G D L,k D I Q,k J F M,k F M B,k G T I,k J T F,k D E O,k J G L]), ([N K M Q,P E G L,N O R S,P J M Q,P F G K,P Q R S,P R S T,N B E G,P D E J,P I L O,P D F J,P M O R,P B E F,N F M O,N M Q T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k G R R,k K O M,k E I R,k E M I,k A Q Q,k E M S,k J R J,k K M G,k E O T,k E L R,k J G L,k I K E,k F L K,k J B J,k J D A,k J D L,k E B S,k J I O,k L F F]),
  ([P K M Q,P D E J,P I K M,N O R S,P R S T,P M O R,P Q R S,P I L O,N B E G,N B D F,P D F J],[k A A B,k A A M,k L F J,k G B T,k E B S]), ([P A B E,N A D Q,P I K R,P B E F,N F Q R,N A D J],[k A A A,k A A B,k I B S,k B K S,k E E B,k J L J,k B K R,k G T K,k D Q T])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E F J,P G L O,P J M Q,N B E G,P A G I,P I K R,P B E F,N F Q R,P D J Q,P Q R S,P R S T,P M O R,P D F J,P J K R,P E G K,P G K M],[k A A A,k A A B,k J F M,k E B S,k E I R,k G D I,k J D A,k F G K,k F L K,k A E G,k L L T,k D E O,k G S K,k J I O,k I K I]), ([N G I K,P J M Q,P D F M,N O R S,P M O R,P F G K,P Q R S,P R S T,N B E G,P I L O,P B E F,N M Q T,P F I K,P I K M,N B D F],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k G R R,k B I A,k B K S,k E I R,k E M I,k A Q Q,k A O S,k B J K,k B K R,k A R G,k G E Q,k B J J,k D J Q,k D R S,k G I L,k D Q Q,k I D T,k I E D,k L L S,k E L F,k K M G,k K O M,k E L R,k E J J,k E K L,k J T D,k L M A,k F D B,k I K D,k D E O,k F L K,k L L R,k J D F]),
  ([P J M Q,P E G I,P I L O,P Q R S,P R S T,N M Q T,P M O R,P B E F,N B D F,P I K M,P D F M,N O R S,P F G K,N B E G,P F I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k L M B,k E I R,k D A L,k F I E,k F S I,k G K I,k J F S,k J Q L,k D D L,k K O M,k F D D,k F M G,k I K E,k F L R,k E M S,k A B K,k J R L,k F B R,k E B S,k D F I,k J D A,k I E D]), ([P E G I,P I L O,P A B D,P Q R S,P R S T,N O R S,P B E F,P M O R,N M Q T,P I K M,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D D J,k K R S,k B K S,k E G K,k E I R,k E M L,k D A L,k A Q Q,k F B I,k A O S,k F A Q,k D D G,k B K R,k A Q O,k I E I,k I E J,k I E K,k A O R,k G E Q,k A F D,k L J S,k E B L,k L G O,k A R J,k K A G,k A L E,k A L I,k L M D,k G I Q,k G A J,k E G T,k E O M,k K L O,k E M Q,k G A K,k J F R,k K K A,k B Q B,k D L T,k F D D,k F M G,k I K E,k E L T,k K O I,k J R L,k F B R,k L F S,k E J T,k F L Q,k I I B,k J B E,k J Q O,k F B L,k K B M,k J D J,k D M B,k E Q Q,k I R I]),
  ([P E F J,P G I K,N O R S,P Q R S,P R S T,P M O R,N E Q R,P F G L,P G L O,P B E F,P F J M],[k A A G,k A A M,k A A O,k A S M,k F L R,k F L Q,k G R O,k F M I,k J Q O,k J R K,k K L E,k E Q Q]), ([N D Q R,N E G I,N B D F,P E G J,P I L O,P F J K,P J K R,P M O R,P D F M],[k A A G,k J D A,k J D F,k I E A,k J R L,k D Q K]),
  ([P I L O,P I K M,P Q R S,P R S T,P D F M,P M O R,P B E F,P A B D,N O R S,N M Q T],[k A A A,k A A B,k A A G,k A A I,k A A O,k K R S,k L M E,k B K S,k E G K,k E M I,k A O S,k F A Q,k D K S,k B K R,k B B M,k A O R,k G E Q,k A F D,k E D E,k A L I,k G A O,k G L A,k G L D,k J Q L,k K A I,k G A J,k D L T,k K M G,k K O M,k K B I,k E L R,k E E I,k E M S,k L M F,k K A M,k E B S,k E D M,k L M G,k F B R,k F G K,k A I F,k I K E,k A E A,k I I J,k L L O,k F S L,k K G B,k A T J,k D Q K,k A T I,k G S A,k D E R]), ([P I K M,P A B D,P Q R S,P D F M,P B E F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k L J S,k L L Q,k B K S,k E G K,k E I R,k E M I,k A A F,k A Q Q,k F B I,k A O S,k F A Q,k G E J,k D D B,k B K R,k A Q O,k I E I,k I E K,k A O R,k G E Q,k D D D,k E T O,k E B L,k L G O,k A R J,k L M I,k B E B,k K B A,k G I Q,k B M B,k E R K,k E R M,k B E A,k E M Q,k E Q Q,k K B K,k K M G,k K M Q,k K A S,k D M K,k B Q B,k F M E,k G B G,k G L A,k G I I,k F F E,k D I J,k D M E,k B I Q,k D J Q,k E K D,k G T B,k J S R,k G B T,k F G M,k E B S]),
  ([P F I L,N F J Q,P R S T,N G I L,N M Q T,N J Q R],[k A A G,k J T E,k A A F,k E J R,k E J K,k K R G,k J S J]), ([P D Q R,P E F J,N I M O,N B D J,P M O R,P Q R S,P K M Q,N O R S,N J Q R,P B E F,P R S T,P J M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A I O,k F L K,k E G K,k E I R,k F F R,k F L Q,k G G B,k F O A,k I K D,k I K I,k I E I,k G T I,k J Q I,k B B A,k J R S,k J T B,k L M K,k B A T,k E B O,k K J I,k E L R,k L F G,k I E J,k E D I,k E D L,k J S A,k K L B]),
  ([N E G I,N F J M,N B D F,N J M O,N O R S,N M Q T,P R S T,N I J M,N J M R,N G I L,N I M O],[k A A G,k A T J,k E D G,k E D I,k J S O,k K J E,k E D L,k E D S,k K L B,k J Q T,k G A T,k D L T]), ([P E F J,N I K M,P R S T,N O R S,N B D J,N B D F,P M O R,P Q R S,N J Q R,P B E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B K T,k E G K,k E I R,k E M I,k A A F,k A Q Q,k F L Q,k G F S,k G R O,k I E I,k A Q O,k D J K,k J Q I,k B M I,k E O M,k E Q J,k E J K,k B M G,k E Q Q,k F L R,k F F R,k G G B,k L M L,k A D L,k G T I,k J D I,k J D J,k J D L,k E Q L,k J Q M,k G I I,k E K D,k L M M,k J S R,k I E J,k A S E,k D G J,k D I I,k D E O,k A S D,k G S B,k J G F,k D E S,k F B K,k E L R,k J D M,k K J E,k I E T,k E B O,k G B M,k J B T,k K R G,k E E S]),
  ([N I L O,P K M Q,N D F J,P F K M,N B D F,N E F K,N F Q R,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A M,k E R K,k E G K,k E I R,k E M I,k B B M,k I E D,k K B K,k G M A,k D S B,k D M K,k E B A,k E D M,k J F G,k F F E,k I E A,k D K S,k D E M,k A L J,k G S Q,k F T D,k D R D]), ([P A B D,P B E F,P D F M,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L J S,k L M J,k E B E,k E G K,k E I R,k A A F,k A Q Q,k F B I,k A O S,k F A Q,k G E J,k D D B,k B K T,k B B M,k E T L,k A O R,k G E Q,k E Q J,k D D D,k E T O,k E O M,k G F R,k A R E,k G M A,k B R I,k B M I,k G I L,k E D M,k G K T,k E Q Q,k L M O,k E Q B,k E B S,k B E J,k G B T,k K B E,k K B F,k B E I,k A M O,k D M J,k I E A,k I E D,k E Q L,k F M E,k D M B,k K B S,k G E M,k L M Q,k B F T,k K A A,k K F T,k E L R,k D F I,k D Q K,k A B L,k I M E,k F D D,k D L B,k J G L]),
  ([P K M Q,N B D F,N O R S,P R S T,P M O R,P Q R S,N J Q R,P B E F,P D F J,P D E J,P I L O,N B E G],[k A A B,k A A L,k A A M,k L L S,k F K L,k G B T,k L M O,k E B S]), ([N B D F,N B E G,P D F M,N O R S,P I L O,P Q R S,P R S T,P F G K,P M O R,P B E F,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k D D S,k D E A,k D E D,k G R T,k B K S,k E I R,k D D L,k D D O,k A Q Q,k G E J,k A O R,k D E M,k D E O,k B K R,k G A K,k A R E,k E O M,k G I L,k L M S,k E Q J,k F S I,k D J Q,k G S G,k A I E,k F L E,k F L K,k L L R,k J D F])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P D F J,N J K O,P R S T,P D F M,P G L O,P Q R S,P B D F],[k A A A,k A A G,k A A L,k A A M,k A A O,k A F T,k E I S,k A O A,k F J O,k F K D,k F K L,k F J L,k J Q O,k B F K,k K O M,k D G G,k E G S,k I B M,k I L Q,k F E K]), ([P B D J,N D F J,P D F M,P A E G,P Q R S,P R S T,N M Q T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A G A,k E G K,k F K L,k A O S,k B B M,k K O M,k F K F,k E M S,k I L Q,k K A M,k F E K,k E D M,k I B O,k G S T]),
  ([P B D F,P G L O,N A B D,N G I L,P D F M,P Q R S,P R S T,N E F G,N O R S,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k F J T,k E G K,k E I R,k D D L,k A Q Q,k A O S,k F K A,k F K D,k I K A,k B B M,k J R J,k F K F,k F L K,k E O T,k J D L,k K A Q,k L E B,k B J T,k L O A,k I M E,k D I L,k L O B,k D E G,k G S D,k I Q K,k E D M,k G F A,k J D G,k K O M,k E M S]), ([N B D J,P B E G,N G I L,N A B D,P E G J],[k A A A,k A A B,k G S D,k E I R,k D I L,k I E J]),
  ([P G L O,N G I L,P R S T,P Q R S,N A B D,P D F M,N O R S,P M O R,P I L O,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B K S,k E G K,k E I R,k D A L,k A Q Q,k A O S,k G E J,k B I E,k B K R,k B B M,k F L L,k A Q O,k A O R,k B J J,k L O D,k A R E,k A R J,k E B J,k D D S,k D D T,k D E A,k G I Q,k L M T,k G A K,k G B B,k E M Q,k E O M,k E D M,k L O E,k A I E,k F K L,k F K T,k F L E,k I L D,k F L K,k E Q J,k K O M,k G A O,k E K L,k E J J,k I L Q,k J D A,k J B S,k F E K,k D J K,k E B L,k A D E,k I B R,k G T G,k J Q T,k D I F]), ([N G I L,P I L O,N A B D,N O R S,P R S T,P Q R S,P D F M,P M O R,P B E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k L E J,k L O F,k B K S,k E I R,k E M I,k A O S,k G E J,k E L R,k E L T,k B K R,k G E Q,k K J D,k K M G,k G G R,k F K L,k K K K,k G S G,k K A I,k D J Q]),
  ([P I L O,P D F M,N A B D,N O R S,P R S T,P Q R S,P M O R,P B E F],[k A A G,k A A J,k L O G,k D A L,k G A S,k J R L,k D D S,k F J S]), ([P B E F,P Q R S,P R S T,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L J S,k L L L,k E E B,k E G K,k E I R,k E M I,k A A F,k G R O,k D D B,k A O S,k L M R,k B B M,k E T L,k D D D,k E T O,k G E Q,k D D M,k D D O,k G F R,k L O I,k E R K,k K B K,k K M G,k F K L,k F T D,k G M A,k G S E,k G S G,k E D M,k D J A,k D J R,k G S D,k I M I,k J F K,k J Q I,k D I M,k G B T,k J R D,k D E A,k F J R]),
  ([N D F J,P K M Q,P E F K],[k A A B,k A A I,k A A L,k A A M,k E A K,k I M M,k G J M,k B E I,k D K L,k F R K]), ([P I L R,N F K M,P Q R S,P R S T,P B E J,P A B E,P E I L,N E J M,N J Q R],[k A A L,k A A M,k J M K,k J M S,k A Q Q,k I D A,k G I I,k F G K,k E I F,k J D I]),
  ([N I L O,P Q R S,P R S T,N B E F,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k E R K,k E E B,k E I R,k E M I,k E M L,k A A F,k G R O,k K M G,k B Q E,k F F R,k G G B,k I T D,k I T J,k B Q B,k G T S,k G E Q,k G I L,k K B K,k D Q F,k L O K,k G B T,k J Q I,k B J E,k D S B,k E J K,k B J B,k E K D,k I D T,k D J F,k A D K,k F T D,k D R D,k J F I,k D E I,k D F R,k F D M,k G T K,k F R K,k D R A,k L O L,k E J R,k B S F,k K R G,k G G R,k F S T,k J M G,k D G D]), ([N F G L,N A E F,P I L O,N O R S,P R S T,P M O R,P Q R S,P K M Q,N B E G,P E F J,N B D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k D I F,k D L T,k E I R,k G F S,k I M B,k F T D,k L F J,k J F F,k E J B]),
  ([N F K M,P K M Q,N O R S,P R S T,P M O R,P Q R S,N J Q R,P E F J,N B E F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k L O M,k E G K,k E I R,k A F A,k F F R,k F K L,k G F S,k I E K,k J R F,k A I I,k D Q A,k G T Q,k L O O,k J R E,k E L R,k K J I,k F Q R,k G I S,k D K J]), ([P K M Q,P D F J,P R S T,P M O R,P Q R S,N B E F,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L O M,k E I R,k A F A,k D A L,k F K L,k G B T,k I S D,k I T J,k B S I,k I E K,k B E F,k D Q B,k G A J,k G I L,k A I I,k L G O,k B E E,k L O Q,k D Q F,k F G S,k F R K,k L O O,k D K J,k G I S,k G J J,k J F I,k K J I,k E L J,k E L R,k J Q B,k J Q O]),
  ([P E F G,P F G L,P G L O,P Q R S,P R S T,P D J Q,P M O R,P I K M,P G K M,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k F Q O,k J J I,k J G B,k B K S,k E G K,k E I R,k G I T,k D A L,k A Q Q,k G R O,k D K L,k B B L,k B K R,k B B M,k G I R,k D R S,k E O M,k I D T,k G J I,k A M A,k A M D,k F T K,k G A I,k G A J,k J Q T,k E K T,k J O Q]), ([P E J K,P A F J,P A B E,P E M Q,N F M O,P G L O,P F G L,P Q R S,P R S T,P D E J,P J K R,P J K O,P E K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k G K Q,k J B J,k F T F,k B B B,k B K S,k E I R,k E I M,k J A M,k F G K,k E Q O,k B K R,k F T K,k A E I,k J R K,k J Q T,k D J Q,k I D I,k I A M,k E O M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P E J M,N K R S,P I L S,P D E F,N B E F,P Q R S,P R S T,P A B E,P E M Q,N E J K,N O R S,P E F J,P F G K,P J O R,N B E G,P D E J],[k A A A,k A A B,k A A O,k B B G,k G K Q,k L O M,k A S J,k D R D,k E G K,k L F F,k F R T,k I D A,k E O M,k K L O,k F G K,k F Q Q,k J B E,k D Q A,k K B M]), ([P E F J,N E F G,P Q R S,P R S T,P M O R,N B E F,N J Q R,P E M Q,N O R S,P F G K,P D E J,P F G L,N K M Q,N L S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A I J,k D E I,k G K Q,k B K S,k E E B,k E I R,k E M I,k D K J,k D A L,k A Q Q,k B O L,k E F T,k E Q J,k B K R,k K M G,k F R A,k F R B,k E L R,k D J K,k J Q I,k B E E,k J Q O,k D Q K,k E J T,k D Q F,k A S Q,k F R O,k F R T,k J R J,k K O M,k E O T,k E G S,k L O T,k D R D,k L Q A,k A S K,k J G D,k J Q T,k E J J,k F G B,k J D L,k G T K,k F G K,k D Q T,k I D A,k J M R]),
  ([N K R S,N E F J,P I L O,N A D Q,P D E F,N B E F,P I K M,N F Q R],[k A A A,k A A B,k A A G,k A A J,k A A O,k E M S,k B K S,k E G K,k E I R,k A A F,k B K R,k B B M,k I E F,k E T L,k K A M,k D R S,k D S K,k K A I,k D T K,k I G K,k F R O,k I D E,k J R L,k G T F,k D F I]), ([P F G L,P D F J,P R S T,P Q R S,N B E F,P J L R,P M O R,N O R S,N L S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k D D J,k L O M,k L O R,k E G K,k E M I,k A O A,k A Q Q,k G R O,k D D G,k B F K,k B B M,k A O D,k E L F,k E Q J,k K M G,k A O L,k G E B,k E L R,k A O K,k G E Q,k B T A,k A Q T,k D Q J,k K A O,k G I L,k A T A,k B J J,k B D K,k L O S,k D K J,k A L B,k L Q B,k D Q D,k J D B,k F G K,k L Q D,k B T F,k K O M,k G E M,k F R T,k D Q I]),
  ([P D F J,P Q R S,P R S T,N B E F,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L J S,k B K S,k E G K,k E I R,k E M I,k E M K,k A A F,k A F A,k A Q Q,k G R O,k D D B,k B K R,k B B M,k A O D,k D D D,k E T O,k A O S,k G E L,k L O M,k L O R,k A O R,k G E Q,k E L F,k E Q J,k K M G,k K M M,k A R E,k D A I,k E O G,k D A J,k K A O,k L Q E,k B J J,k B B S,k B D E,k D L T,k D O S,k D Q A,k D Q D,k G A K,k G A L,k G A O,k G B B,k I M B,k F Q L,k A R O,k E O M,k E O T,k A M D,k D D K,k G A J,k F B I,k I E J,k I E K,k D F E,k D R J,k J G B,k F T O,k L F F,k K O M,k E J J,k E K L,k J O M,k J B J,k D R L,k F G K,k G T L,k A E G]), ([P E F J,P G I K,N M Q R,P F J K,P F J L],[k A A G,k A A I,k A A M,k F R A,k G J M,k D K J,k E Q J,k G I T]),
  ([N D F Q,P I K M,P G I K,P R S T,P Q R S,N J M O,P D E F,N O S T,N K Q S],[k A A O,k D D B,k A O S,k I S F,k D D D,k L K G,k J F S,k L L G]), ([N A D Q,P I K M,N B E F,P R S T,N D F J,P I L O,N E F J,N F Q R,P D F Q],[k A A A,k A A B,k A A G,k A A I,k A A O,k A E A,k B K S,k D T B,k E I R,k D K L,k B K R,k G S S,k G T B,k L Q D,k D F M,k D J Q,k I G K,k G L A,k F R T,k K O M]),
  ([P I K M,N B E F,P R S T,P Q R S,N D F J,N O S T,N K Q S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k D D B,k B K S,k E A K,k E B E,k E G K,k E I R,k E M I,k E M K,k A A F,k A F A,k I M M,k G R O,k D D D,k B K R,k A M O,k B B M,k I M F,k E T O,k A G A,k D M G,k I E D,k L O M,k I D R,k A F Q,k L I R,k A F S,k D R S,k A I I,k A I L,k G I T,k G L A,k G L E,k L Q G,k D R D,k D K J,k K M G,k K Q Q,k L Q I,k D A I,k E O G,k G E Q,k D A J,k K A O,k L Q J,k E O J,k D O D,k F G K,k K B R,k J B G,k I J K,k D T M,k K A J,k D F I,k D Q K,k J F S,k F E L,k F R T,k K O M,k E M S,k J B J,k J D G,k G S L,k D S K]), ([P Q R S,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L J S,k L O J,k B K S,k E G K,k E I R,k A A F,k G R O,k D D B,k A F A,k L Q F,k B K R,k B B M,k E T L,k D D D,k A G A,k D M F,k D M G,k D M I,k I E D,k G F R,k L O M,k A F S,k B E I,k D R S,k A I L,k B F J,k L Q G,k D R D,k G R K,k D K L,k E M Q,k G G Q,k L Q K,k B M I,k E Q J,k E Q S,k F T D,k G M A,k I S D,k J K L,k L J T,k D S K,k G A J,k K F T,k J Q A,k D F I,k E Q L,k G S L,k F E L,k F E Q,k D Q I,k K F I]),
  ([P I L O,P F J K,P Q R T,N I K M,N Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B K T,k E G K,k F A B,k F A G,k A Q Q,k B B M,k G L L,k K I T,k K J A,k K J B,k G F R,k G G O,k G I G,k F K L,k G B T,k G M A,k I T D,k E J B,k E Q T,k D B G,k D S K,k E D M,k E Q L,k L D G,k J D I,k K B E,k F B S,k F F M,k I K O,k G S R,k D F I]), ([P K M Q,P D E F,P Q R T,N Q R S,P F J K,N I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G K,k F A G,k B Q E,k G B T,k G G A,k I T D,k B B M,k G F R,k G G O,k D B G,k G M A,k E J B,k E Q T,k E Q L,k E D M,k K B E,k F F M,k F K G,k F S D,k I E A,k J K F,k J K L,k D E M,k D R D,k G S Q]),
  ([N G J K,P G I L,N D F K,P Q R T,N Q R S,N A D J,N J K Q],[k A A B,k A A J,k D K D,k K G F,k E K G,k E S B,k A E B,k E R O,k K G G,k G R G,k D G M,k I M J]), ([P G J K,P D I L,N Q R S,N G J Q,P Q R T,N D F M],[k A A A,k A A B,k A A G,k A A M,k E G K,k E M J,k I O O,k B B M,k I R O,k G M E,k E R O,k K Q M]),
  ([N E F J,N I K M,N Q R S,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D K G,k E B S,k E G K,k E I R,k D K L,k E M D,k A Q Q,k L Q M,k B B M,k L Q O,k B F K,k B M L,k E Q J,k B L E,k E Q T,k F J A,k G E K,k E Q D,k G E A,k G G O,k I B E,k A O D,k G O G,k A E E,k D G T,k L Q R,k L Q Q,k D S B,k E D G,k I D T,k I M E,k I O G,k D L D,k J J T]), ([N I L O,N G I L,P E F J,P Q R T,N Q R S,P Q S T],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k D S B,k E J O,k E I R,k E M I,k A Q Q,k I D T,k K M S,k A L D,k G G O,k A O D,k B Q A,k G E K,k E S K])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I L O,N I K M,N Q R S,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L Q M,k L Q S,k B K T,k F A B,k F A G,k A Q Q,k D J K,k D R O,k K I T,k K J A,k K J B,k G F R,k G G O,k G I F,k G I G,k F K L,k B M I,k E G Q,k E J B,k E Q G,k E Q T,k E R R,k D B G,k A F R,k B M G,k G J A,k J R T,k E Q L,k L B O,k D K J,k F I K,k J D I,k F Q T,k F R D,k K L K,k F B S,k J R B,k I K D,k D Q A]), ([N I K M,P Q R T,N Q R S,P Q S T],[k A A B,k A A G,k A A M,k A A O,k L Q S,k L R A,k L Q T,k J Q I,k G J M,k J F Q,k E Q J,k G K E]),
  ([P G I L,N I L O,P Q R T,N Q R S,P I K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B K S,k E E B,k E G K,k E M G,k E M I,k E M J,k J Q I,k E R J,k A Q J,k A Q Q,k B K R,k B B M,k B M A,k B I L,k B D D,k B I S,k G J B,k G L J,k J Q K,k G L E,k G O I,k B I M,k D K J,k E T R,k K Q M,k F J A,k F Q B,k F R R,k G E K,k G I F,k G Q E,k E R O,k I B D,k I I T,k J F S,k K G J,k D G T,k L L E,k D K S,k I R S,k I M T,k I O A,k I A O,k E D M,k D O I,k I O O,k D O D,k I E E,k G M L,k D R A,k E O B,k J J L,k K M S,k G F I]), ([N I L O,P Q R T,P Q S T,N Q R S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k L R B,k E I R,k E M I,k E M D,k A Q J,k L R D,k D S B,k E D G,k E J O,k L Q T,k I D T,k K M S,k E B S,k G F M,k G G O,k B E J,k B L E,k B M J,k B F B,k E Q D,k E R R,k G D O,k G E K,k I M E,k I O G,k D L D,k J J T]),
  ([P M Q R,P L O Q,P I L O,P Q R T],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k E E B,k A Q Q,k B G E,k G E K,k G K E,k G I F,k B G D,k D K Q,k K J A,k F S D,k I O D,k J K K,k D L F]), ([N D F M,P E G I,P R S T,P J K Q,P Q R T,P K M Q,P A B D,N Q R S,P B G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B Q B,k E I R,k E M I,k A A F,k D B R,k G G O,k A Q Q,k F F R,k G G A,k I T D,k F Q G,k I D T,k D B Q,k K M S,k A O D,k A O E,k D B G,k A D K,k E T M,k I E D,k I M E,k E O Q,k A G I,k F A T,k D G A,k F B S,k K B I,k L E R,k J B K,k E L T,k J I O]),
  ([P B E F,N F J M,P Q R T,P I L O,P M O R,N B D F,P I K M,P K M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k D M I,k B K S,k E G K,k E I R,k G L A,k A Q Q,k B E J,k F F R,k F K L,k B K R,k E B S,k A D O,k I E I,k D J Q,k E B L,k G S G,k G B G,k J S G,k D G I,k I K D,k J R B,k F B S,k J D L]), ([P D E F,N B E F,P K M Q,P I K M,P I L O,P E F K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A F B,k F R K,k B K S,k E E B,k E I R,k F F R,k B E A,k B K R,k F Q L,k D M D,k D E I,k A L A,k G T K,k F S R,k D Q T]),
  ([P E F G,P A E J,P Q R T,N Q R S,P G K Q,P F G K],[k A A A,k A A B,k A A G,k J K R,k E I R,k F I I,k G I S,k E Q D]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L Q L,k B K S,k E I R,k E M G,k A A F,k D B R,k F A B,k L R B,k L R E,k B K R,k D B Q,k G L L,k K I T,k L R F,k E T M,k B I K,k G G O,k E S K,k E T A,k E T R,k E L L,k F F R,k F K L,k G L A,k G T S,k D J Q,k D R S,k E D E,k D J E,k G S G,k I D T,k L R G,k A D K,k F T D,k F A Q,k D J D,k I E D,k L R K,k A O A,k G B T,k D F R,k G D Q,k E B S,k F R D,k L R I,k D Q F,k L R J]),
  ([P I K M,P K M Q,N B E F,P D E F,P I L O],[k A A A,k A A B,k A A G,k A A M,k L R J,k B K S,k E I R,k G L A,k B O L,k D Q F,k B K R,k B E E,k D R S,k F R B,k I E F]), ([N E F K,P K M Q,P D E F,N B E F,P E G I,N G I L,N I M O,N Q R S,P G I K],[k A A A,k A A B,k A A L,k A A M,k D Q F,k I E O,k B I B,k E M L,k B O L,k G F T,k B E E,k D F I,k D S F,k A T G,k K D E,k E R R,k F R B,k G K L,k J K G,k A I Q,k D S K,k F E M,k D R D,k G S L,k F T D]),
  ([P K M Q,P D E F,N K Q S,P I L O,N B E F,P F G L,P E G I,N Q R S,N Q R T],[k A A J,k A A L,k A A M,k L R M,k F A B,k F A G,k G F T,k G K K,k G F R,k B M I,k E G Q,k E J B,k E Q G,k B M G,k K R L,k L R O,k F R K,k J R E,k J R F,k E L T,k D Q A,k K K G,k F Q T]), ([N E F G,N B E F,P I L O,N Q R S,N K Q S,N Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A I J,k D O S,k D O T,k B K S,k E I R,k E M J,k D K J,k E M D,k F A B,k B K R,k G L L,k D Q K,k L R Q,k B S A,k E T A,k J R Q,k K J B,k J R R,k F R R,k A S R,k A S T,k J F S,k D Q F,k D R S,k B E E,k I E F,k A S I]),
  ([N K M Q,P E F G,N M Q S,P I L O,P L O Q,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E L G,k E Q K,k E T A,k B K S,k E I R,k G J D,k G I T,k B K R,k F Q L,k G I R,k B I K,k D R S,k D D K,k E O O,k I D T,k F B I,k F T L,k I E K,k J G B,k D R J]), ([P I K M,P E F G,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B K S,k E G K,k E I R,k A R Q,k G I T,k F F R,k F K L,k B K R,k G J K,k I E K,k D R S,k D R L,k I D T,k G T L,k F T D,k D F E,k J F I])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P E F G,P I L O,N Q R S,P L O Q,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E I R,k F A G,k F Q L,k G F R,k D K Q,k G K F,k L R S,k G F T,k L R T,k E R R,k B M I,k E J B,k G J E,k B M G,k J F F,k D S F,k F T D,k I D T]), ([P G L O,P E F J,P D E F,N Q R S,P M O S,P L O Q,P F G L,N F J M],[k J S F,k J Q T,k F R F,k K L K]),
  ([P L O S,P G I K,P I L O,N K Q S,N Q R S],[k A A A,k A A B,k A A G,k K K G,k E M I,k G L I,k K M S]), ([N B D F,N E G L,P B E F,N I M O,P I M Q,P K M Q,N F G L,P B G I],[k A A A,k A A B,k A A G,k A A L,k A A M,k D L T,k E I R,k F F R,k F K L,k G A T,k I E D,k E D I,k G B T,k I E J,k E B S,k D E O,k G T I]),
  ([P B D F,P D F Q,P K M R,N G I L,N B D J,P E G J],[k A A B,k A A M,k A F R,k A F T,k D R O,k L D G,k K B E,k F A T]), ([N D F J,P I M Q,P B E F,N G I L,N I M O,P K M R,P E G J,N B D F],[k A A A,k A A B,k A A L,k A A M,k D M F,k I E A,k E I R,k F F S,k K B E,k D Q K,k I E D,k G T R,k D F I,k D S F,k A B K,k J K G,k F D E]),
  ([N I K M,P I L O,N Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D D F,k B K T,k E G K,k F A D,k F A I,k A Q Q,k B B M,k G L L,k K I T,k K J A,k K J B,k L S A,k G F R,k G G Q,k G I G,k F F R,k F K L,k G F T,k G M A,k I T D,k D K J,k B M I,k E J B,k E Q G,k L R R,k D B G,k E R R,k E D M,k B M G,k L S D,k K R L,k E Q L,k E I K,k E L T,k L S F,k F M F,k L S G,k A D O,k G B T,k E B S,k F L R,k L S B,k A R R,k D G G,k L S E,k G A T,k D S F]), ([P D F J,N B F M,N E I L,P I L O,P L O Q,P B E G,N D F G,P F J M,P M Q R,P F J K],[k A A A,k A A B,k A A M,k A O F,k G D J,k E E B,k F F D,k A G E,k K J A,k G S A,k I I I,k D E R]),
  ([N B D F,P M Q R,P B E G,P I K M,P G I K,N E I L,N G I L,N D F J,N B F G],[k A A A,k A A B,k A A G,k A A O,k A F M,k E E B,k G A O,k D M S,k I E B,k I O L,k D E R,k F F I,k G S A]), ([N B G I,P I L O,P L O Q,P I K M,P D E F,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k D R R,k B K S,k E E B,k A J Q,k G L L,k A Q J,k B B O,k B K R,k A J R,k D F I,k D R S,k A D A,k G A O,k G L A,k J Q L,k E T A,k F E F,k F R R,k A J T,k I I T,k J F S,k D R O,k A T J,k D Q K,k A T I,k D L F,k L S J,k L S K,k F K A,k I O D,k I O L,k K J A,k D M S,k G M R,k A G O,k I M O]),
  ([P M Q R,P E G L,P F J M,P J M Q,P K O Q,P B D F,P A B D,N M Q S,P A E J,P F M R],[k A A A,k A A B,k A A L,k A A M,k K B J,k F I G,k E M I,k A Q Q,k G F T,k F A T,k B B E,k J B B,k K M L,k I T E,k F B E,k E F F,k J I G,k K F K,k E L T,k K O K]), ([P A B D,N D F J,P R S T,P Q S T,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L R L,k B K S,k D T B,k E A K,k E G K,k E I R,k E M I,k A A F,k A Q J,k A Q Q,k F B I,k I M M,k D D F,k E S Q,k E T G,k F A D,k K R T,k L S I,k B K R,k B B M,k A F S,k A G S,k G K T,k G L L,k K I T,k L S A,k E T M,k B L I,k E O T,k B I D,k G G Q,k D K J,k B T S,k F R A,k L S L,k E M S,k A G K,k A G L,k I D T,k I E D,k D O D,k F T J,k F A Q,k A S G,k I O G,k I O K,k I O L,k I O O,k J A A,k D J D,k K J A,k E D E,k E D M,k G I G,k I M E,k D B G,k D L B,k A R R,k L S M,k E T A,k F F R,k I T A,k G T M,k F A T,k L S F,k K A Q,k K B T,k L E R,k K M Q,k D F L,k E L A,k E L T,k K D D,k I J M]),
  ([N D F J,P I L O,P R S T,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k L R L,k L S O,k B K S,k E E B,k E I R,k A Q Q,k D D F,k F A D,k L S I,k D D K,k D D L,k D D M,k D E A,k B K R,k L S L,k I M E,k E D E,k F Q I,k I J D,k E T A,k F Q D,k F K A,k I O D,k L L E,k E O O,k F L B]), ([N A B D,P M Q R,P I L O,P L O Q,P I K M,N B D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k D D S,k B K S,k E I R,k A Q Q,k G A O,k B K R,k G A K,k D J Q,k K J A,k G S G,k F L B]),
  ([P M Q R,P I L O,N Q R T,P D E F,P B E F,P D F J,N M R S,N K Q S,P B G I,P I K M,N M Q S],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k E M R,k B K S,k E G K,k E I R,k E M I,k E M J,k E T G,k F A D,k A O A,k A Q Q,k G F T,k F M J,k A R A,k B K R,k G D R,k A O D,k B S A,k E G A,k E I E,k K M L,k A O I,k F F I,k F K A,k E G F,k A S Q,k A O R,k L S R,k A S S,k D I J,k F B I,k F B M,k I E I,k I I O,k I I Q,k E B L,k E O O,k E O Q,k E D E,k E J I,k F G D,k G D J,k B R M,k I E J,k B E G,k E B S,k F G Q,k G T I,k J S I,k J S K,k D E O,k E J F,k D G I,k A R R,k G B K,k J S F,k K Q E,k E L T]), ([P I L O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L R L,k L S Q,k B K S,k E G K,k E M L,k A Q Q,k D D F,k E S Q,k F A D,k F A I,k L S I,k B K R,k A O D,k G L L,k K I T,k L S A,k G F R,k G E L,k G G Q,k D K J,k D B G,k B T S,k L R R,k L S L,k E M S,k L S S,k E S K,k E T A,k F F R,k F K L,k G B T,k A D O,k I E I,k E B S,k E B L,k F L R,k F L S,k G B G,k J S G,k D G I,k F L T,k J R B,k B Q S,k K L K,k K Q D,k E S T,k E J T,k K L T,k K B L])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P I K M,N B D F,N M R S,P L M Q,P K M Q,P J K R,N Q R S,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k L R T,k B K S,k E E B,k E G K,k E I R,k E M I,k G L A,k F F R,k F K L,k D K J,k B K R,k B I L,k D R S,k E J O,k I E D,k K M S,k A O A,k G B T,k B Q S,k E B S,k F R F,k J S G,k A M R,k E B L,k A L A,k I E I,k F S R,k D E I,k D Q T,k G T K]), ([N F J K,P J Q R,N M R S,P L M Q,N I L O,P G I K,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B I B,k D J K,k E B S,k E E B,k E G K,k J Q I,k A A F,k F F R,k F K L,k D S B,k E J K,k A D L,k I D T,k A D K,k F T D,k J F F,k D F R,k F R F,k J S J,k D G I,k E B O,k A L A,k I E I,k F S T,k D E I,k D R A,k G T K]),
  ([N B E F,P L O S,P K M Q,P Q S T,N E F K,N E F J],[k A A A,k A A B,k A A I,k A A M,k D Q F,k A I Q,k E M I,k D K L,k D R D,k K D Q,k J K L,k F S E]), ([P A D F,P L O S,N B D F,P D F Q,P Q S T,P K M R,P F K M],[k A A A,k A A B,k F F O,k F F F,k E M I,k D M K,k K D Q]),
  ([N E F Q,N D F J,N A D F,N B E G,P I M Q,P G I M,P K M Q],[k A A B,k A A M,k J K G,k J K L,k D E M,k D R D,k G S Q]), ([N B D F,N M R S,N I L O,P Q S T,N Q R T,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D D F,k E R S,k E S L,k E T B,k E T S,k E G K,k E I R,k E M I,k A A F,k F A I,k I T D,k B B M,k G K R,k B O B,k G F R,k G M A,k E O Q,k E D M,k B Q F,k L T A,k E J B,k E Q G,k E Q L,k K R L,k E R M,k K M S,k B Q S,k L T B,k B E J,k G B T,k G J M,k K B E,k B E I,k I E A,k I E D,k L O K,k L T E,k D S B,k D S F,k L T D,k L T F,k F D E,k F M O,k D E M,k K D Q,k J F G]),
  ([P L O S,N B D G,N D F K,P D F Q,P B D F,N B D J,P E G J,P J K Q,N F Q S,N M R S,N Q R S],[k A A A,k A A B,k A A L,k A A M,k E M I,k A O B,k K D Q,k K M Q,k K B E,k L S F,k F A T,k I M J,k D E E]), ([N M Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k L R L,k L S T,k E G K,k A A F,k D D F,k E S L,k E T B,k E T S,k K R M,k B B M,k B Q A,k F K L,k I T D,k L T G,k G M A,k A F T,k F K I,k D S K,k E D M,k I M M,k A G M,k B E I,k F J R,k L T I,k E J O,k E R M,k G L J,k K R L,k E R F]),
  ([P M Q S,N F Q S],[k A A O,k B G F,k B G G]), ([N F Q S,P O S T,P F M R,P B D F,N Q R T,P F Q R,P G I K,N D F M,P E I K,N K M Q],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A O,k L T K,k E T G,k B T E,k E Q K,k B T B,k G L B,k I O E,k E M R,k D D M,k F A T,k I T E,k E M O,k K O K,k K O O,k K Q E,k B G K,k J A T,k B G M,k F B E]),
  ([N M Q S,P F M T,P B D F,P K Q R,P K O S,P O S T,P G I K,N D F M,P E I K,N K M Q],[k A A A,k A A G,k A A I,k A A L,k B T E,k E Q K,k B T B,k G L B,k I O E,k E M R,k K O O,k D D M,k J A T,k B G M,k F B E]), ([N L O S,P B D F,P Q S T,N D F M,N K M Q,N Q R T,P F M R,P F Q R,N I L O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k B O I,k E E M,k E J O,k E R M,k B K S,k A F A,k E R J,k E S D,k E T G,k B O G,k B K R,k E O B,k B A K,k B I L,k L T L,k B G S,k F K I,k F M O,k B G I,k I T E,k I T F,k J K O,k E M O,k D L J,k K Q E,k I O G,k L T M,k F J B,k F Q D,k K F L,k I B E,k I I T,k I A E,k D E G,k D J B,k F B E,k J K A,k J A T]),
  ([N G I L,N J K Q,P G O Q,N D F M,N I L O],[k A A A,k A A I,k A A L,k A A M,k D S B,k E D G,k E I T,k A Q Q,k I D T,k A O D,k I O G,k I M E,k J J T,k D L D]), ([N G J K,N J K Q,P R S T,P Q S T,P B D F],[k A A B,k A A J,k A A L,k A A M,k A A O,k D K D,k L R L,k L S T,k L T J,k B J K,k E K F,k E K G,k A Q Q,k B Q E,k D D F,k E M E,k E S D,k F A D,k B G E,k F K A,k A Q O,k K G G,k K G I,k B G D,k L T Q,k A O J,k L T O,k K G F,k K M L,k E R O,k F J B,k F Q D,k I B E,k I I T,k A E B,k D G M,k D G R,k I M J,k G R I,k K E G,k E K O,k F K J,k J A R,k J B A,k D S T,k I E S,k I A B,k D F J]),
  ([N D G K,N L Q S,N G K Q,P D I L,P D E I,N G K L],[k I R Q,k I M K,k E E R]), ([N J K Q,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L R L,k L S T,k L T J,k L T R,k D K I,k E E E,k E G M,k E M R,k B K S,k E M I,k E M J,k A F A,k E S D,k F A D,k F K A,k B I A,k B J O,k B B M,k F M J,k I O O,k B B R,k B J M,k G M D,k G M E,k J G A,k G O I,k G O Q,k B T B,k K Q O,k D K T,k F J B,k F Q D,k E O F,k I O A,k I B E,k J J M,k J J O,k A E E,k D L G,k D L J,k D G T,k I O G,k L T S,k D R D,k I B B,k I I S,k G T D,k I E E,k D E S])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P B D F,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k L R L,k L S T,k L T J,k L T T,k E B E,k E G K,k E M I,k A Q Q,k D D F,k B G E,k F K A,k G F T,k B B M,k A Q L,k A Q O,k B G D,k A M S,k A O J,k L T O,k E A J,k K M L,k K M S,k B B S,k K F L,k F K S,k G M I,k J A T,k E D M,k F B E,k F K J,k D D L,k G S D,k K E B,k K E G,k D I R,k I M G]), ([P L O S,N D F J,P B G J,N G J M,P R S T,P Q S T,P J K Q,P F K L],[k A A A,k A A B,k A A J,k A A L,k A A M,k L R L,k L T J,k M A A,k E I R,k E M I,k A Q Q,k D D F,k E S D,k G F T,k I E D,k K E G,k K M S,k K M L,k J A T,k G I G,k F F Q,k K G K,k G S R,k D F J]),
  ([N D F M,P B G J,P Q S T,P R S T,P J K Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k L R L,k L S T,k L T J,k M A A,k B O Q,k E I R,k A Q Q,k E S D,k G F T,k I F O,k A O D,k A Q O,k B S A,k I E D,k A O J,k D M K,k M A B,k B O I,k D T L,k B O G,k I F T,k D S I,k E R I,k K G K,k G I G]), ([N D F J,P O S T,N Q R T,P J K Q,P D E J,N A D F,P B E F,P F Q R,N E G I,N B D F,P E G J],[k A A B,k A A I,k A A J,k A A M,k I E A,k D K S,k E T G,k D E M,k F S K,k G S Q,k D R D,k F T F,k F T G,k E K J,k K Q E]),
  ([N G J K,P F J K,P J K Q,P G I K,P Q S T,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L R L,k L S T,k L T J,k M A A,k D S K,k E B A,k E D M,k E K F,k K F S,k E T G,k B G E,k G F T,k M A D,k B G D,k F F I,k G E L,k E Q K,k K M L,k G I T,k D T L,k E R M,k D K J,k A K M,k A D F,k F R R,k I G K,k J F S,k D F T,k A L J,k M A E,k G D B,k G D D,k E K J,k K Q E]), ([P G J K,P J K Q,N Q R T,N Q R S,N I L O],[k A A A,k A A B,k A A G,k A A J,k E G K,k E M I,k E T F,k B B M,k G M F,k G M I,k E M O,k K M S,k K Q E,k E R M]),
  ([P J K Q,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L R L,k L S T,k L T J,k E M I,k D D F,k F A D,k G F T,k M A G,k A Q D,k D S K,k G F G,k M A D,k G E L,k K M L,k E J O,k B I J,k J Q I,k M A F]), ([N L O S,P I O Q,N J K Q,N D F M,N B G I,N B D G,P L O Q,N I L O],[k A A A,k A A B,k A A G,k A A M,k B O I,k D R R,k B K S,k B O G,k B B O,k E O B,k D S I,k G M L,k K G G,k D O D,k I O O]),
  ([N G J K,N D F M,P G I L,P J L Q,N E F R,N Q R S,N B D F,N D F J,N J K Q,P I O Q],[k A A B,k A A I,k A A M,k E D O,k K G F,k K G G,k I E A,k E R O,k D Q L,k J O I,k J F K,k D L J,k I O G]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L R L,k L S T,k L T J,k M A A,k M A I,k B K S,k E E B,k E G K,k E I R,k E M I,k E M J,k A Q J,k D D F,k E S D,k F A D,k F A I,k G F T,k B Q A,k E M R,k B B M,k G F R,k B F K,k B F D,k K O L,k G E B,k G J T,k B E O,k D B J,k A M Q,k A O A,k D M K,k D K M,k B D D,k G G F,k A M J,k I E B,k I E D,k G R I,k F R R,k G O Q,k B T B,k A F Q,k D R A,k D S B,k E O F,k G E L,k I G A,k M A J,k K E G,k F S F,k M A K,k A K I,k I O O,k J G A,k D S O,k D O D,k D K T,k G M M,k I O A,k E R O,k J J L]),
  ([N B D F,N D G J,P L O Q,P G K M,N A F M,N G M R,P J L R,N G M Q,P I O Q,N G K L,P B E G,N D F M,N B F G],[k A A A,k A A B,k I F L,k A F M,k E E B,k J J R,k J L Q,k D O D,k D O I,k I E E,k K G R,k I B B,k D E S,k D R F,k G T D]), ([N B D G,N D G J,N D F M,N E G K,P I O Q,P J O Q,P K Q R,N D F R,P G K M,N A F M,N G K L],[k A A A,k A A B,k A A M,k D I Q,k D O I,k E E B,k I B B,k J A Q,k I E E,k A D G,k J J M,k J J Q,k D E S,k D G F,k G T D,k I O G,k D R D]),
  ([N D E I,P D E M,N A F M,P B D G,N G M Q,P I O Q],[k A A I,k D D M,k D L G,k I A O,k J J R,k A L M]), ([P G J K,N I L O,N G K L,P K Q R,P R S T,P M Q R,P F M S,P F G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M A L,k B K S,k D K G,k E E B,k E G K,k E M I,k E M K,k E R J,k A Q Q,k B J O,k B G E,k G R O,k D D G,k B B M,k A Q O,k B J M,k E S B,k E S O,k D B S,k K R T,k F O Q,k G J G,k G M B,k G M E,k D B T,k E R K,k D K J,k K Q Q,k E R M,k F R R,k E O G,k K M Q,k J G A,k B G L,k F J D,k F Q E,k G E M,k G Q G,k D K T,k F S F,k I B E,k I I T,k I O O,k B K Q,k I O A,k J O J,k A E E,k D Q Q,k D L M,k D G T,k M A M,k A M E,k F K J,k M A O,k I I S,k M A Q,k I M K,k D J A,k E E S,k G S E,k J A G,k I A O]),
  ([P B D J,P F M R,P R S T,P L O S],[k A A A,k A A B,k A A L,k A A M,k E M I,k F K M,k I I T,k K M Q,k F Q E]), ([N E I O,N D K L,P E I L,N A F M,P E G J,N B D J,N A F J,N G I O,P G I L,N D F M],[k A A A,k A A B,k A A I,k A A L,k A A M,k E B E,k D L G,k A Q Q,k I B E,k A L R,k A Q O,k I O G,k J F K,k D I M,k D Q L,k G S D,k G T J,k I A Q,k D E S,k I E T])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P E I O,N A F M,P B G J,P D E K,N G I O,N D F M,P I O Q,N J K Q],[k A A A,k A A I,k A A M,k J K A,k E I T,k B Q E,k I O G,k J K E,k I D T,k I B A,k D F J,k G S L]), ([N A F M,N D F M,P R S T,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M A L,k E E E,k E G M,k E M Q,k E M I,k A A F,k A Q Q,k B Q A,k I B E,k D D G,k B B M,k A O D,k A O E,k A Q O,k E S M,k D B S,k E M E,k E S D,k E S L,k F A D,k K R T,k A D M,k E A K,k B D F,k A O J,k B G G,k D B T,k B G E,k K I T,k B D D,k E R K,k E R M,k L T Q,k G O I,k M A S,k M A R,k D K B,k D S K,k E D M,k K G G,k A E B,k D G M,k I M J,k I O M,k G J R,k K E G,k E E K,k D K M,k F S F,k J O J,k D L M,k M B A,k B A J,k M A T,k D L L,k J B D,k I O G,k F F Q,k J F K,k G S T,k D I M]),
  ([N D F M,N J K Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M A L,k M B B,k E G M,k E M Q,k E M I,k A Q Q,k B Q A,k D D G,k A D R,k B B M,k A O D,k A O E,k A Q O,k E S M,k D B S,k E M E,k E S D,k E S L,k F A D,k A D T,k E A K,k B D F,k A O J,k B G G,k D B T,k B G E,k K I T,k B D D,k F J D,k E R M,k L T Q,k G O I,k K M Q,k M A R,k F F S,k J A S,k D K B,k K G G,k F F Q,k A E B,k K E G,k D G M,k I M J]), ([N J K Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k M A L,k M B D,k E G M,k E I T,k E M Q,k E M I,k B Q A,k D D G,k B B M,k B F D,k E S M,k D B S,k E S D,k E S L,k F A D,k B E O,k B F E,k B G G,k F F J,k F K B,k D B T,k B G E,k K I T,k B D D,k B D F,k G E M,k E R M,k G O I,k K M Q,k M A R,k G D A,k D S K,k K G G,k I E D,k G S R,k D F J]),
  ([P G I L,N B D F,N G I O,P J K Q,P K Q R,N E J K],[k A A B,k A A G,k A A L,k B J D,k J F K,k J Q I,k G G M,k G G O,k D Q L,k G D D,k M A G,k I E A,k E D M]), ([N A B E,P I L M,N Q R S,N F J Q,P G O Q,N I L O,P K M R,N B D R,N B D J,N B E G,N E K L,N E F G],[k A A A,k A A B,k A A L,k A A M,k D E Q,k D F B,k D E I,k E G K,k I L I,k I E I,k J K D,k E B O,k G F T,k J S J,k E T R]),
  ([N K M R,P L O S,P R S T,P D F M],[k A A A,k A A B,k A A O,k M A L,k E M I,k D D G,k K M Q,k G E M,k K R M,k B G E]), ([P G I L,P K Q R,N G I O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k M A L,k M B E,k B K S,k J Q I,k J A T,k B K R,k G J O,k B I L,k D K L,k G L I,k E R B,k K E E,k F K J,k F S F,k M B F,k J O G]),
  ([N D F J,N A D F,P B G J,N G I O,N B D F],[k A A A,k A A B,k G S R,k E I R,k D F J,k I E D]), ([P I L O,N F K L,N A D J,N B D F,P K M R,P B F J,P J Q R,P D R S,P R S T,P M Q R],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k B K S,k E G K,k F K M,k G F T,k G R O,k B K R,k A F S,k B F K,k F A B,k A D O,k B F L,k K J B,k L S R,k F D A,k I L J,k I L K,k J S K,k D F F,k D G I,k G T L,k G B I,k D R L]),
  ([P M Q R,P K Q R,P K M R,P R S T,N G I O,P D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M A L,k M B J,k E G K,k E I R,k E M I,k A A F,k B Q I,k F F S,k F K M,k G F T,k F F I,k F K A,k G E J,k B B M,k E J K,k B Q S,k G T S,k B F K,k E T D,k E M D,k F A B,k G M B,k B F L,k J F B,k D S K,k M B K,k A O A,k G D A,k G D R,k D R O,k E B S,k M B L,k B J B,k D J R,k D S B,k E D G,k D J F,k G S G,k I D T,k I E J,k F D A,k A D K,k A L T,k F T E,k I L J,k F T T,k J F I,k D F R,k M B G,k F R L,k G T I,k D Q F]), ([N I L O,P J Q R,N M R S,P L M Q,P K M Q,P K M R,N B D F,P J K R,N Q R S,N G I L],[k A A A,k A A B,k A A J,k A A L,k A A M,k L T A,k D S B,k E I R,k F A G,k I E D,k G F R,k G B T,k E J B,k L T B]),
  ([N I K M,P B G I,N B D F,P I M Q,P R S T,P L O S,P I L O],[k A A G,k A A J,k A A L,k A A M,k M A L,k M B E,k K K B,k A A F,k D D G,k F K O,k J F D,k E T L,k D D J,k G F R,k K L J,k B M I,k E J B,k B Q R,k B M G,k G G R,k L B O,k K K K,k F D A,k I L M]), ([P B G I,P E F J,P K M Q,N B D F,P I M Q,P R S T,P L O S,P I L O,P G M Q,P F G M,N F K L],[k A A A,k A A B,k A A I,k A A L,k A A M,k M A L,k M B Q,k B K S,k E G K,k E M I,k F K L,k G G A,k D D G,k L R T,k B K R,k K R Q,k D D J,k D K J,k K M Q,k K M S,k L R M,k B Q I,k I E I,k B Q S,k E B L,k F L T,k J S G]),
  ([P D F J,P L M Q,N G I O,P K M Q,N B D F,P I M Q,P R S T,P L O S,P G M Q,P F G M,P K M R],[k A A A,k A A B,k A A G,k A A L,k A A M,k M A L,k B K S,k E I R,k E M G,k E M I,k A A F,k A O A,k B Q I,k F F R,k G B T,k G G D,k D D G,k B K R,k G D Q,k G G R,k A D O,k G T S,k D R O,k E B S,k J Q I,k D D J,k K M S,k B Q S,k M B O,k K K K,k M B R,k A K G,k D F I,k D R S,k D S Q,k A B T,k G A Q,k F E D,k D G G,k J S E]), ([N D F J,N B D F,N G I O,P I L O,P D F M,P R S T,P J L O,P J L S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A G A,k D M G,k D M I,k B J D,k L S Q,k B K S,k E I R,k A A F,k B E I,k D D G,k B D S,k B I E,k B K R,k I E D,k I E K,k E T L,k D D J,k F A D,k D R S,k A F M,k G F R,k K D A,k G J L,k B I R,k D O D,k B G B,k D K K,k B M G,k G E M,k L S L,k E Q L,k K J B,k F R L,k G F B,k G F T,k E D M,k E R R,k I E A,k L S G,k D Q K,k L R O])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N I K M,P K M Q,N B D F,P G L O,P B F J,P R S T,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M A L,k E I R,k A A F,k G G A,k G G B,k D D G,k B K L,k E T L,k E R T,k E T T,k D B K,k D D J,k G F R,k E Q M,k B M I,k E J B,k J F D,k K L J,k B M G,k L B O,k F D A,k I L J,k J S A,k J S E,k D S F,k I D T,k F T D,k D R D,k J F F,k I L G,k D O S,k J K S,k L S E]), ([P K M Q,P E F J,N A D J,P I L O,P G L O,P F L O,P J M R,N B D J,N B D F,P B F J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L S T,k M B E,k M D A,k B K S,k E I R,k A A F,k A Q J,k G G A,k D D G,k B Q B,k G L A,k L R T,k B K R,k B F Q,k E T L,k E T T,k D B S,k D D J,k F A D,k D K J,k E D E,k G F K,k D B T,k F R D,k F R M,k L R M,k I E J,k E S T,k G T I,k L S B,k D E O,k A R R]),
  ([P K M R,N B D F,N G I O,P D F M,P I L O,P G L O,P F L O,P R S T,P D F J],[k A A B,k A A L,k A A M,k B Q I,k F F S,k F K M,k G D A,k B Q G,k D R O,k E B S,k M D B,k B S O,k B S T,k M B M]), ([P B E F,P F K M,P M Q R,P D F J,P I L O,P L O Q,P I K M,P G L O,N Q R S,N B D R,N B D F],[k A A A,k A A B,k A A L,k A A M,k A A O,k A F D,k L S R,k B K S,k E I R,k A Q Q,k B G E,k I L L,k L S L,k F B I,k B K R,k B G D,k I J B,k I J D,k I L F,k K J A,k E D E,k J K J,k F G D,k G D J,k I E J,k B E G,k D E O,k E B S,k G T I]),
  ([N K M Q,N B D F,P I L O,P G L O,P D F J,P R S T,P D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k L S T,k B K S,k E I R,k E M I,k A O A,k B F K,k D D G,k E T D,k B K R,k B F L,k D D J,k E T B,k F A D,k J F B,k J A O,k G D R,k G L L,k K G Q,k K J B,k B I K,k L S R,k F B I,k F D A,k I E K,k M D E,k D R J,k D Q F,k A S R,k F R R,k J Q G,k D K J,k F E T,k G I R,k G I T,k J G B,k K J A,k D J Q,k F T L,k G S O]), ([N B D F,P I L O,P G L O,P F L O,P R S T,P D F M,N G I O,P J L O,P J L S],[k A A A,k A A B,k A A G,k A A L,k A A M,k L S T,k M B E,k M B T,k E I R,k D D G,k M D D,k M D F,k B Q B,k B S S,k F F R,k F K L,k G B T,k G K R,k K R M,k D R O,k E B S,k E O Q,k M D B]),
  ([P B D F,P F K M,P D F M,P R S T],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k M A A,k B K S,k E E B,k A Q Q,k F A Q,k F K B,k F K D,k B K R,k D D M,k E S M,k E T D,k K R Q,k D B K,k F S O,k F J R,k F K L,k E O R,k A O B,k G S E,k J D O,k D I T,k A O T,k F S R,k F K J,k E Q M,k K E D]), ([N D F J,P K M Q,P D F R,P R S T,P G I O,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L O K,k M A L,k M B E,k D M F,k D M I,k B K S,k E G K,k E I R,k A A F,k G G A,k G G B,k D K M,k D D G,k B Q B,k B K R,k B B M,k I E D,k E T L,k E R T,k D B K,k D D J,k E T G,k G K R,k G M A,k D R S,k G F R,k E O R,k E D M,k G L A,k G L F,k K D B,k I E A,k E Q M,k B M G,k K E D,k B J F,k F F Q,k F S F,k L T F,k A T E]),
  ([P K M Q,P G I O,P R S T,P D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M A L,k M B E,k E I R,k A A F,k A Q Q,k G G A,k G G B,k D D G,k B Q B,k E T L,k K R Q,k D B K,k D B S,k D D J,k E S D,k F A D,k G K R,k G F R,k D B T,k G B A,k G J F,k E O R,k J R D,k E S T,k D K J,k J D O,k M D I,k A O T,k D L T,k M D J,k G B T,k E B S,k J Q I,k F R D,k B J A,k L S B]), ([P D F J,N B G I,P L O Q,P D E F,N Q R S,N O S T,N M R S,P J K Q,P F J Q,N B D Q,N E F K],[k A A A,k A A B,k A A L,k A A M,k E M I,k A O A,k G D R,k D Q F,k I K D,k E B S,k G D A,k E Q L,k K M Q,k L S L,k E R M]),
  ([P I L O,N K M Q,P L O Q,N B G I,P D E F,N Q R S],[k K J B,k L S L]), ([P G I O,P D F M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k M A L,k M B E,k M D K,k E M I,k A O S,k D D G,k B F K,k E T D,k A O R,k D B S,k D D J,k E S D,k E T B,k F A D,k B F L,k F F J,k F K B,k J F B,k D B T,k J D Q,k F O O,k G B A,k G J F,k J S B,k K G M,k B G E,k L G O,k D D S,k D K J,k G E M,k G O I,k F D A,k F R R,k A I G,k A S R,k I K Q,k M D L,k M D M,k E R M,k M A G,k K M Q,k D S K,k I L O,k G S R,k D F K]),
  ([N D F J,N M R S,N Q R S,N Q R T,P J K Q,N G I O,N A D F,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k M B K,k D T B,k E G K,k F A B,k D S K,k A K D,k B B M,k M A G,k G J G,k G M A,k D K J,k M D M]), ([P L O S,P M Q R,P R S T,P D F M],[k M B I,k M D O,k B S Q,k M B M]),
  ([N K M Q,P D F M,P R S T],[k A A J,k A A O,k M A L,k M B E,k M D O,k D D G,k E T D,k D B S,k D D J,k E T B,k F F J,k F K B,k D B T,k B G E,k M D R,k G E M,k E L T,k E R M,k M D Q,k M D F]), ([N L O S,N B D F,P R S T,P D F M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M A L,k M B E,k M D O,k M D S,k B K S,k E I R,k B O L,k D D G,k B Q B,k G G B,k E O B,k D B S,k G K R,k D B K,k D B T,k E O R,k E I K,k E L T,k B R E,k M D G])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N F G M,P F G K,N A F G],[k A A G,k A A J,k A A L,k A A M,k B D M,k D J G,k A A F,k E T L,k G F R,k B K G,k B K I]), ([N B D F,P I L O,P D F M,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k L S T,k M D O,k M D S,k M D T,k B K S,k E I R,k D D G,k F F R,k F K L,k G F T,k M B I,k K J Q,k B I I,k G T S,k I E K,k E M B,k E R S,k E T S,k B L I,k L G O,k M B T,k M E A,k M B S]),
  ([P I L O,P D F M,P R S T],[k A A L,k A A M,k M D S,k M E B,k F K L,k M D I,k A F R,k B E I,k I G T]), ([P D F M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M A L,k M B E,k M D O,k M D S,k M E D,k E G K,k E I R,k E M I,k A O S,k D D G,k B Q B,k F K L,k G F T,k B J B,k B B M,k D B S,k D D J,k G K R,k E T S,k K R M,k G M A,k D B T,k E O Q,k E D M,k E L T,k B Q F,k K M Q,k K M S,k B Q S,k M B J,k L S F,k M B O]),
  ([N I L O,N B D F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M A L,k M B E,k M E E,k E G K,k E I R,k E M I,k E R J,k A Q Q,k D D G,k B B M,k A O D,k A Q O,k D B S,k D D J,k E S D,k A M K,k I E D,k A O J,k D B T,k M A G,k D L S,k D S B,k D M K,k E R M,k D S K,k G O I,k K E G,k K M S,k J A T,k M B J,k F F Q,k M D J,k G S R,k K G M,k D F K,k I F Q]), ([N B D F,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M A L,k M E E,k M E F,k B K S,k E B E,k E G K,k E I R,k E M I,k A A F,k A Q Q,k D D G,k B K R,k B B M,k E T L,k A O D,k A Q O,k D D J,k E T G,k F A D,k G F R,k A M K,k A M O,k I E D,k A O J,k G L L,k A F Q,k D M B,k D R S,k D M K,k B I D,k D M S,k G J L,k G L F,k G J R,k D O D,k I O L,k D K K,k B M G,k I O O,k K J B,k E D M,k G F T,k I E A,k E R R,k K R M,k D Q K,k E Q L,k L R O,k L S G]),
  ([P K M Q,N G I L,P F J M,P B D F,N D F J,N Q R S,N Q S T,P J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k B Q B,k E G K,k E I R,k F K L,k G G B,k I T D,k B B M,k G K R,k D B K,k G M A,k E O R,k E D M,k K D B,k L D G,k F A T]), ([P A B D,P M Q S,P B D F,P M Q R,P I L O,P L O Q,N D F M,P B G I,P I K M],[k A A A,k A A B,k A A L,k A A M,k A A O,k A B A,k E I R,k A Q Q,k F E F,k A O E,k I J B,k K J A,k J B B,k K E F,k F B D]),
  ([P I L O,P L O Q,N D F M,P B D F,N Q R S,N Q S T,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E E B,k G L L,k A F E,k A Q Q,k A O D,k A O E,k M E I,k E T A,k E T D,k K J B,k M D M,k M E J,k D D M,k L L E,k I O D,k F L B,k K J A]), ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M A L,k M B E,k M E E,k M E G,k E G K,k E M I,k A Q Q,k D D G,k B B M,k A O D,k D B S,k D D J,k F A D,k E A K,k D B T,k M E K,k B D D,k E R M,k G O I,k K M S,k J A T,k F K J,k K E E,k E R B,k K Q F,k G L I,k E J Q,k B I J]),
  ([P J M Q,N K M Q,N A B D,N D F M,P M Q S],[k A A J,k A A L,k A A M,k M E L,k A Q Q,k F A L,k F L D,k G I E,k L L E,k E Q J]), ([N K M Q,N A B D,N Q S T,P J K Q,N I L O,N D F M,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k E T D,k D E B,k E E B,k E G K,k E I R,k E M I,k J Q I,k A A T,k D D L,k D D M,k E R J,k I S B,k F A L,k M E M,k B B M,k B E J,k F J O,k I O D,k A O J,k I M E,k B L Q,k E O M,k D E M,k B L O,k B G E,k F I T,k F Q A,k B G D,k A E Q,k I I T,k F K F,k G S E,k L L E,k I T I,k D J A,k B M K,k I M I,k E R B,k G R B,k G M J,k E S E,k E D M,k I S K,k I J A,k M A T,k K G K]),
  ([N A B D,N Q S T,N I L O,P B D F,P J K Q,N D F M,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M E O,k E E B,k E M I,k A A F,k D D M,k A Q Q,k F A L,k F K L,k G G A,k I T D,k E T L,k A Q O,k G S E,k L L E,k F K F,k G F R,k A O J,k D J A,k E Q F,k I M I,k K R O,k K B K,k E R L]), ([P K M Q,N I K M,P F J K,P B D F,P A B D,N Q S T],[k A A L,k A A M,k G G B,k I T D,k D B K,k F B A,k E Q M,k K D J]),
  ([N I K M,P A B D,P B D F,P J K Q,N Q S T,P F J K],[k A A J,k A A L,k A A O,k M E L,k M E R,k F A L,k B M L,k E Q J,k G G M,k E R B,k E R A,k J E A,k K F R,k F B F]), ([P M Q R,N Q S T,P L O Q,P J K Q,N D F M,P D E G,P I O Q,P G K M,N D G I,P A B D,P F G M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k I O A,k E A R,k B K S,k E M I,k A Q Q,k F A L,k B B O,k F I T,k G I E,k G Q D,k I S A,k K G S,k I A O,k D I Q,k D M T,k D O I,k K G K,k I B B,k I B F,k E D M,k G M J,k I O O,k K Q F,k D G O,k E O D,k G M L])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N Q S T,P J K Q,P B D F,N I L O,N D F M,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E Q,k B K S,k B O Q,k E M I,k F J M,k J Q I,k A F E,k E R J,k B K R,k I M L,k M E S,k L K L,k B S B,k B I L,k B I O,k G L A,k G L D,k I O L,k J F S,k B I M,k E T D,k K M T,k D K S,k L T K,k E S E,k F B A,k M E T,k I T E,k K M G,k E M M,k E R L,k K O J,k K O R,k K Q I,k B G K,k J E A,k B G Q,k F B F]), ([N M Q R,P A B D,N D F M,P J K Q,N E F M,P Q S T,P F G M,N K M Q,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k B K S,k E G K,k E M I,k E M K,k E R J,k A Q Q,k B B M,k K M G,k B O F,k E O A,k E R Q,k G M L,k K M M,k F J B,k G I G,k G Q F,k L K E,k E B D,k E D M,k I A O,k I O O,k D O D]),
  ([N D G J,N D F S,N E G K,N K M S,N D F M,P I K M,P L O Q,N B D G,N A D G],[k A A A,k A A B,k A A G,k A A I,k M E L,k D O B,k D O D,k B K S,k E E B,k E G K,k E M I,k D L A,k B I A,k B K R,k G T E,k B B M,k A D I,k B B R,k D I T,k G M L,k G O I,k I O E,k E O A,k E O D,k D G Q,k D G D,k K O A,k K Q J,k E S F,k J D R,k J L M]), ([P A B D,N K M S,N E G L,N D F M,P D E G,P I K M,P G K M,N D G I,P B D F,P J K Q,P Q S T,N K M Q,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k I O A,k A B A,k E A T,k E M G,k E M I,k F A M,k A F E,k E R J,k A Q Q,k D D I,k F A L,k F E A,k B M A,k I M L,k L K L,k L G O,k G L K,k M F B,k G O I,k F A A,k F I T,k G I E,k G Q D,k K F R,k D I Q,k I S A,k F B F,k I A O,k J E E,k D M T,k D O I,k I B B,k M F D,k I O O,k E D M,k I B F,k K G L,k K I A,k E D S,k E S F,k K O A]),
  ([P I K M,P Q S T,N I L O,N D F M,P B D F,P J K Q,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k B I O,k I O L,k E M G,k E M I,k G L A,k G L D,k A F E,k F A L,k B I M,k B M A,k L K L,k B K D,k J F S,k D K S,k I O B,k M F E,k D D M,k L L E,k I O F,k I I T,k E E L,k F Q A,k K M G]), ([P D G J,N D F Q,P I O Q,N A F M,N D K L,N B D J,P E I L,P G I L,N D F M,N A B D],[k A A B,k A A G,k A A I,k A A M,k A G O,k J Q I,k D D M,k I O O,k D E E,k I B J,k I S K,k E D M,k I S R,k M A T]),
  ([N K M Q,N A B D,P J K Q,P G I L,N D F M,N I L O,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M E O,k B K S,k E E B,k E G K,k E M I,k J Q I,k D D M,k D D O,k E R J,k B O L,k F A L,k G G Q,k B K R,k B B M,k I O I,k B T A,k B I L,k B D D,k M F F,k G O I,k E Q J,k K K F,k F I T,k F Q A,k K E A,k I I T,k F K I,k D E G,k G S E,k I T I,k I T F,k D J A,k E F J,k I M K,k K O A,k E S F,k B O J,k M F G,k A Q E,k D E F,k K G O,k I I S]), ([N A B D,P J K Q,N I L O,P B D F,P G I L,N D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M E Q,k M F I,k E E B,k E M K,k D D M,k A Q Q,k F A L,k F K L,k I T D,k A Q O,k G S E,k F K F,k F K I,k A O J,k D J A,k K A J,k I M I,k E R Q,k K D R]),
  ([P K M Q,N B D G,P M O R,N D F M,P G I L,P F G L,P B D F,P Q S T,P D G J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k M E L,k E M I,k E M K,k J Q I,k A Q Q,k F F R,k I T D,k D D I,k F J O,k A Q O,k A E D,k F K I,k F K G,k L O K,k A O J,k K D J,k K A J,k E R Q,k K D I,k K D R,k D G S,k I M J,k J F G,k D G M,k D K S,k K A L,k I M G,k E S F,k K D T,k K O A,k I Q D,k E D S]), ([N L O R,N A D J,P L O Q,N D F Q,N B D K,N J M Q,N D F M,P E G J,P G I L,N E M Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k B K S,k D L R,k A I A,k A T A,k E O A,k A L F,k I T F,k J K O,k J G A,k D L J,k D K B,k A D K,k I O G,k A E B,k J F K,k D F T,k I M T,k K G L,k D G R,k E D S,k A L L,k I E R,k I S O,k D E M,k D R I,k I A A]),
  ([P D G J,P A B D,P G I L,P L O Q,P B D F,N D F M,N I K M,N K Q S,N K Q R,P F G L,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k A B A,k E M I,k J Q I,k A A F,k A F A,k A Q Q,k F B I,k I O O,k D D I,k E T K,k B E J,k E T L,k A B F,k A Q O,k A G O,k D K B,k D S K,k E D M,k G F R,k E Q F,k M F K,k B M L,k B T A,k E Q J,k B M T,k K K J,k F I T,k G I E,k K E A,k K F R,k E R D,k A E Q,k I A Q,k I B E,k F B A,k F I D,k F B F,k A E B,k I T I,k J K Q,k J E B,k I F A,k D L M,k A M E,k G A G,k M F L,k K O A,k E S F,k B O J,k K G T,k D F J,k D G M,k I O M,k E E K,k M A T,k J K E,k J M G,k I B A,k I O G,k G S L]), ([P J K Q,P G I L,P B D F,N D F M,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M F A,k M F J,k B K S,k E E B,k E G K,k E M I,k B D A,k F J M,k J Q I,k A F E,k E R J,k F A L,k D D I,k G G Q,k B K R,k B L G,k B B M,k I M L,k L K L,k G G M,k B I L,k B D D,k M F F,k G O I,k M F M,k E B A,k I M Q,k G M A,k G M B,k G M D,k J G A,k B J M,k E Q J,k B M M,k D K T,k F I T,k G Q D,k K F R,k E R D,k I O A,k I S A,k F B F,k D I Q,k I A O,k D O D,k D O I,k I E E,k G M L,k I B B,k J D R,k E O A,k A D G,k K O A,k E O T,k E S F,k J L O,k J L M,k D G F,k D E S,k I O G,k G T D,k D R D]),
  ([N D G K,N L Q R,P D E I,N G K L,N G K Q,P D I L],[k I M K,k I R Q,k E E Q]), ([N D G J,P L O R,N D F M,P K Q R,P J O Q,N A F M,N G K L,N B F M,P D I L,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k B K S,k E B A,k E E B,k E G K,k E M I,k E M J,k A F E,k I M Q,k F A L,k B I A,k B B M,k L K L,k B J M,k B B R,k G M D,k J G A,k G O O,k K O A,k K O B,k D K T,k E S F,k E O E,k I O A,k B O K,k J J O,k J J M,k D L J,k D L G,k I O G,k M F Q,k D R D,k I B B,k I I S,k G T D,k I E E,k D E S]),
  ([N K M S,N G J K,P G I L,N D F M,N J K Q,P D E K,N D K L,P L O R],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k D S L,k E D O,k E K K,k K G F,k E K F,k E K G,k J Q I,k B Q E,k F A L,k K O A,k B F K,k K M G,k K O B,k E S F,k F I L,k F I T,k F Q A,k E E Q,k B O K,k A E O,k I I T,k K G G,k M A T,k M B A]), ([N E I O,N A D G,P G I L,N D K L,N D F M,N J K Q,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k E D O,k E K K,k E E E,k J Q I,k A A F,k D L G,k E F A,k B Q A,k B Q E,k F A L,k I O D,k K G G,k B F K,k E O M,k D G M,k F I L,k F I T,k F Q A,k I O M,k A E O,k I I T,k E E K,k M A T])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P I O Q,P E I O,P D E K,N D F M,N J K Q,N G J K],[k A A J,k A A M,k A A O,k M E L,k D S L,k E K K,k K G G,k B Q E,k F A L,k M B A,k F I T,k B S R,k B S T]), ([P L O R,P G I L,N D F M,N I L O,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M F O,k B K S,k D K G,k E G K,k E M I,k J Q I,k A F A,k D A G,k A Q Q,k F A L,k B Q E,k E M Q,k B L G,k B B M,k A Q O,k B F K,k K M G,k E O S,k B D D,k A O J,k B F O,k F I T,k F Q A,k G O I,k B F M,k I B E,k F K F,k F M M,k A E E,k I T I,k J K Q,k D G T,k D L M,k M F R,k A E D,k I O O,k M F S,k M F T,k J D T,k B A R,k M G A,k B O K,k E S D,k E S F,k K F Q,k G R D,k F B F,k I M I,k D D M]),
  ([P G I L,N D F M,N I L O,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M F O,k M G B,k B K S,k E G K,k J Q I,k A A F,k A F A,k E R J,k A Q Q,k F A L,k B Q A,k B Q E,k E M Q,k E O A,k B B M,k B T T,k A Q O,k B F K,k B D D,k G M L,k F A A,k B F O,k G O O,k G G D,k B F M,k B S R,k F K F,k F M M,k F I T,k F Q A,k I T F,k J K O,k I B E,k I I T,k D L J,k A E F,k D E G,k A M A,k D I D,k I A Q,k G A G,k I R R,k M F L,k A G Q,k E D M,k D O D,k I O O]), ([N K M S,P A B D,P B D F,N E J K,P E G O,N E F M,P L O T,P L O R],[k A A B,k A A L,k M E L,k E F D,k K O A,k K O Q,k K Q J,k E M F,k D B M,k J L E,k J M F,k B G O,k J E B,k B G Q,k F B F]),
  ([N D F M,N I L O,P B D F],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G D,k E I R,k E M I,k A F E,k A Q Q,k F A L,k D S B,k E D G,k E J M,k E J Q,k L K L,k A O D,k I D T,k E A K,k I M E,k I O G,k D D L,k D L D,k M G E,k J D T,k K D J,k F B F,k F B A,k I T D,k K M G,k K F R,k E M E,k K Q B,k J J T,k G G M]), ([P L O R,P D F M,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k A G F,k E G K,k E M I,k A O S,k F A Q,k F K A,k F A L,k A G E,k B B M,k K M G,k F K F,k F K L,k G M A,k K B K,k A F R,k A F T,k D S K,k E D M,k A K A,k A G M,k L D G,k B E I,k D E E,k F J R,k I M J]),
  ([N I L O,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G F,k B K S,k E M K,k A A F,k A O S,k F A Q,k F K B,k M G G,k B K R,k E T L,k D D M,k B O F,k E E L,k E J M,k E R L,k G F R,k E R Q,k B A K,k J Q I,k K M M,k B E J,k F S R,k B E I,k E Q F,k F J R,k K R O,k I M I,k F K I,k K D R]), ([N G J K,P B D G,P G I L,N D F M,P D E G,P I L O],[k A A B,k A A G,k A A J,k A A L,k A A M,k D S K,k E D M,k A A F,k A Q Q,k A G M,k I M T,k E T L,k K G B,k F K T]),
  ([N A B D,P G I L,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M G I,k E E B,k E G K,k A A F,k D D L,k D D M,k D D O,k D D R,k F O M,k G L L,k G L M,k J R L,k B B M,k B O D,k E T L,k L G O,k E G G,k F A F,k B I S,k F J S,k G F R,k G L O,k I O D,k I O G,k I O M,k K G E,k B L K,k D E E,k M G J,k B J L,k F K K,k G M Q,k I Q J,k E O K,k G O E,k F O R,k E Q A,k I I S,k L D T,k I Q M,k B M F,k G O K,k E Q O,k E F E,k G M F]), ([P M O R,P J K O,P B D G,P A B D,P F M O,P O R S,P F G M],[k A A L,k F I Q,k G O T,k I A O,k I Q R]),
  ([P I L R,P D E M,P B D F,P E I L,N M O R,P G I L],[k A A G,k A A J,k J O B,k M G K,k K A J,k A A F,k F A T,k E T L,k I S Q]), ([P E I L,P B D G,P B D F,P G I L,P G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M G K,k B I A,k D T B,k E G K,k E M K,k F J M,k A A F,k A F G,k B J O,k G L M,k J R L,k F A Q,k B B R,k B B M,k I M L,k E T L,k B J M,k F A F,k G M Q,k I O A,k J G S,k G O K,k E M M,k G M F,k M G L,k E O K,k I F J,k M G M,k E R Q,k K M R,k F I M,k G O R,k I A O,k E B B]),
  ([P B D G,P G J K,P G I L,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M G K,k M G O,k D T B,k E B E,k E E B,k E G K,k F J M,k A A F,k B J O,k F A L,k B J D,k G L M,k J R L,k F A Q,k F B I,k D L F,k B B M,k I M L,k E T L,k F A F,k A G S,k A L R,k I O D,k G M A,k G M Q,k G L Q,k I O G,k E O K,k D O M,k F I Q,k G O T,k M G L,k I A O,k E F E,k I Q O,k K M O,k E F A,k G M S,k I R T,k E O M,k G Q D]), ([N J K O,N D G J,P G K M,P B D F,P A B D,N B D G,P J L O,N E G K,P F M O,P O R S,P F K O,P F G K,N K M R],[k A A A,k A A B,k A A I,k A A M,k M G I,k F A O,k E E D,k E M M,k I E E,k B S K,k G O K,k F I Q,k D O J,k J G S,k J G T,k I B B,k D E R,k D L J,k G T D,k I O G,k D R D]),
  ([P I L R,N A D E,N B D G,P I K O,P B D F,P E I L,N D F Q,N G M Q,P G I L,N J O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k M E L,k M G I,k K I J,k M G K,k J M Q,k B K S,k D T B,k A A F,k A F A,k K I O,k A O S,k E S R,k G L L,k B K R,k B O D,k F M J,k F A D,k J F T,k K F R,k D F T,k F B F,k I S J,k J L R,k J D S,k I J F,k I J G,k D R D,k D F M,k I O G,k G S M]), ([P L R S,N K Q S,P G J L,N K O Q],[k A A A,k A A B,k A A G,k B K S,k E G K,k E M K,k B B M,k K M R,k G M O,k K S A,k E O I,k K Q G])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P M O R,N B D G,P I K O,P B D F,P I L R,N D F Q,P G I L,N J O R,P E I K],[k A A G,k A A I,k A A L,k A A M,k A A O,k M E L,k A F O,k M G I,k M G K,k K A E,k A A F,k A F E,k E S R,k I M L,k J R L,k F A S,k B O D,k I S F,k G O T,k F I Q,k I Q T,k J F T,k J I B,k D L F,k D K S,k I A T,k I S I,k M G S]), ([P G J K,P G I L,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M G K,k M G Q,k B I A,k B K S,k D T B,k E E B,k E G K,k A A F,k B J O,k G L L,k G L M,k J R I,k J R L,k F A Q,k B B R,k B K R,k B B M,k E T L,k B J M,k E M T,k F A F,k L A J,k I O O,k G M B,k B F R,k G M Q,k D K T,k D O D,k D O F,k D O G,k I E E,k F A R,k I O A,k G O E,k K E J,k D Q T,k M G R,k F B D,k G G J,k G M F,k B T G,k E Q O,k E M Q,k I Q T,k G M J,k D L F,k M G T,k E O G,k E R Q,k K A O,k A Q A,k M I A,k E O K,k M G M,k I F J]),
  ([P G I L,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M G K,k M I B,k B K S,k E M K,k A A F,k A F E,k A Q Q,k G L L,k G L M,k F A Q,k F B I,k D S K,k E D M,k B K R,k B O D,k E T L,k F A F,k L K L,k A G M,k B I L,k I O M,k G F R,k J F T,k D O A,k D K S,k K E I,k I M T,k F B D,k K G B,k B R J,k G G S,k G I A,k I T G,k L I O,k F A E,k E Q F,k A Q A,k D B L,k G L A,k K A J,k K M M,k E R Q]), ([N I L R,N F Q T,P F M O,N K O S,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E J R,k E J S,k E M K,k A A F,k K Q A,k E T L,k K F G,k G F R,k K M J]),
  ([P L R S,N F Q S,P F J M,N M O R,P J L R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L T K,k E I R,k E M K,k A A F,k K L G,k E T L,k G K R,k G F R,k E O K,k K M J,k K D L]), ([P I J M,N G J R,P I L R,N M Q R,N E F M,N D F M],[k A A A,k A A B,k A A I,k D T B,k E E B,k E I R,k I F R,k I O D,k J F R,k M I D,k D L F,k A T J,k A T I]),
  ([P A B D,P D F Q,P F M O,P B D F,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k A G I,k F A O,k F A T,k F B A,k F B B,k M I D,k B K S,k E G K,k E I R,k A A F,k A F E,k D A K,k A Q Q,k F B I,k F A J,k F A L,k B K R,k B B M,k K A G,k D A D,k E T L,k L K L,k A O D,k A O E,k F B R,k E Q E,k F A A,k G F R,k E A K,k B E Q,k J D I,k K D G,k K D M,k E Q F,k K D O,k B S K,k D O O,k E M M,k K D K,k M I E,k B L J,k M I G,k M I F,k E O K,k E M A,k A R B,k G M Q,k F B L,k A Q I,k A G R,k D M S,k I O L,k E D E,k I M E,k L A L,k D L B,k J M I]), ([N A B D,N D F M,N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E E B,k A A F,k D D M,k A Q Q,k E T L,k I O D,k G F R,k E O K,k E Q F,k F K T,k L L E]),
  ([P F M O,N M O R,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M I D,k E E B,k A A F,k A Q Q,k E T L,k F J S,k M I J,k M I I,k I T G,k E F L,k E O K,k L A L,k I O D,k A T J,k D L F,k A T I]), ([N E G I,P J K O,N A B D,N F M O,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k D I L,k E D D,k B K S,k B B O,k B K R,k J R M,k E D E,k E D M,k J R K,k G S D,k E Q O,k F K Q]),
  ([N M O R,P B D F],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k M I D,k M I K,k E I R,k A Q Q,k B F S,k E A O,k G F R,k F A Q,k B S L,k D D L,k B S K,k E M M,k M I L,k F S G,k I M E,k E O K,k A F T,k F K T]), ([P D F J,N M Q S,P O R S,P B D F,P J M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A F T,k M I M,k F J Q,k E I R,k A O A,k A Q Q,k F J O,k F K L,k F J L,k F L A,k K M O,k A M L,k E G R,k J Q S,k F K Q,k E L I]),
  ([P D F M,N F M O,N A B D,P B D F,N I J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k M E L,k M G G,k M G K,k E G K,k E I R,k D D L,k F K A,k F K B,k F A F,k B B M,k E O M,k M I O,k I M E,k D I L,k M I L,k E M M,k K M O,k F K L,k G M A,k G S D,k E D M]), ([N F M O,N I J M,N A B D,P B D F],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k M G I,k M I Q,k E B E,k E M I,k D D R,k A Q Q,k I Q F,k I Q G,k I Q A,k A Q K,k E M M,k E G G,k D E G,k K J A,k F K L,k F L B,k F L D,k K M G,k K M O,k E G I]),
  ([P B D J,P F M O,P M O R],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k M E L,k E M I,k F K L,k I I T,k F A L,k F O R,k F Q A,k F A F,k K M G]), ([P F M O,N A B D,P B D F],[k A A A,k A A B,k A A L,k A A M,k M G K,k M I K,k B K S,k A Q Q,k F J T,k M I S,k B I E,k A O D,k D E G,k L D G,k A Q F,k E D M,k A Q G,k I O O])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A O,k M E L,k M G K,k M I T,k B K S,k E E B,k E I R,k D D L,k D D M,k M I R,k B K R,k B K T,k F S G,k I O D,k E D E,k M I L,k F K B,k M G G,k G L A,k E M M,k F A F,k K M O]), ([N E G J,P M Q S,N I J M,P I O Q,P A B D,P F G M,P I L O,N G J L,P O R S,N D F M,N J M O],[k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k A T R,k A M M,k D T E,k E D Q,k E D M,k F B I,k F A L,k A T Q,k E A F,k I O O,k A G S,k D L J,k G M D,k G M S,k D O D,k I O G,k E O M,k K J A,k F I T,k G Q D,k F A D,k I A O,k I R T,k I S A,k D O M,k E F G,k K J S,k K O S,k G O B]),
  ([P M Q R,P D G I,P B D F,P O R S,N F M O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M J A,k E E B,k E I R,k A F A,k A Q Q,k F K A,k F A L,k F M J,k A O D,k I O K,k I Q B,k I Q G,k F I T,k G I E,k J G O,k I B E,k K J A,k D L F,k E L Q,k F A D,k G T O,k J G L,k L D O,k K F R,k D G A,k I O L,k F B F,k I M E,k J D T,k E D J,k K K E]), ([N K M Q,N L O R,P B D F,P O R S,N F M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M G I,k M I D,k M I M,k M J A,k B K S,k E E B,k A F E,k A Q Q,k F A M,k F A Q,k F B I,k B I E,k E O A,k G I A,k I M L,k A O D,k A O E,k I Q G,k L K L,k E M M,k J G O,k J G R,k K M O,k D L F,k D L J,k I O D,k I O S,k I O G,k E F A,k D R D,k M J B,k A J B,k A G M,k D M S,k M J D,k E O M,k E Q J,k J E D,k I O L,k F B F,k L D O,k K F M,k E L S,k K O J]),
  ([N G L O,N F Q T,P F J M,N I J M,P I L R,P K O R,N K M S,N L O R],[k M E L,k B K O,k E L S,k E M A,k K O R,k K J R,k K E T]), ([N L O R,P O R S,N F M O,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k M G I,k M I D,k M J A,k M J E,k D K G,k D T B,k E G K,k E I R,k A F E,k A Q Q,k F A Q,k F B I,k B Q E,k F F R,k I T D,k B B M,k A Q O,k A O D,k A O E,k I Q F,k I Q G,k L K L,k A G S,k B Q B,k A E E,k F B A,k F B B,k G M A,k A O J,k F B K,k E A K,k L O K,k E M M,k J G O,k D O L,k G K R,k A Q D,k K D J,k K D S,k D L F,k A G Q,k M J F,k A D J,k D M S,k J G I,k L D O,k I O R,k D G A,k G E S,k I M E,k K K E,k E D J]),
  ([P O R S,N F M O,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M J A,k M J G,k E E B,k E I R,k E M I,k A Q Q,k F A L,k F A Q,k D A G,k G K M,k K K M,k D L F,k K D F,k I O D,k F B A,k K J A,k I T D,k G I E,k K M G]), ([N F M O,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M I D,k M J A,k M J I,k E E B,k E G K,k E M I,k A F E,k A Q Q,k F A L,k F A Q,k F B I,k F A F,k B B M,k A O E,k L K L,k D A G,k J G O,k D L F,k I O D,k K J A,k K J E,k G I E,k K M G,k G M A,k I T D,k E D M,k F B A,k L S F,k K D M,k E T E]),
  ([P L O R,N I J M,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k M G G,k M G I,k M I D,k M J A,k E G K,k E M I,k D A G,k A Q Q,k F A L,k K J E,k F B I,k B B M,k K J A,k A O E,k G I E,k K M G,k G M A,k I T D,k E D M,k F B A,k L S F,k K D M,k E T E]), ([N J K O,P I K M,N L O R,P B D F,P J M Q],[k A A A,k A A G,k A A L,k A A M,k A A O,k M E L,k M I D,k M I M,k M J A,k M J J,k E G L,k E M M,k K I R,k A Q J,k A Q Q,k F A F,k F A Q,k B B M,k B F I,k A R G,k K D T,k A O D,k A R F,k F B A,k I T A,k K M O,k F B O,k G M S,k J E D,k A Q I,k F B F,k A G R,k K F O,k D M S,k E L S,k I O L,k L D O]),
  ([N M Q R,N I J M,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k E O M,k M I D,k M I M,k M J A,k M J J,k M J K,k B K S,k E I R,k A Q Q,k F A M,k F A Q,k F B I,k F A F,k B I E,k B K R,k I M L,k G I A,k K D T,k B J J,k F B A,k I T D,k E Q J,k M J L,k I T E,k M G L,k E L I,k E Q O,k D M S,k D O D,k I O L,k I O O,k D R S,k E D M,k I D T,k L J B,k I S L]), ([N G I K,N D F S,P J O Q,P O R S,N D F Q,N D M Q,N D F J,N D F M,P G L O],[k A A A,k A A B,k A A I,k A A L,k M E L,k L D O,k B K S,k E I R,k E M K,k A Q S,k I T E,k B K R,k J E F,k J E G,k D R S,k E D E,k K M R,k I D T,k I M E,k E M A,k I S M,k D L B,k J M M]),
  ([P J K O,P G I K,N D F O,N G I L,N D M Q,P M O R,P A B D,P F M O,P O R S,P F G M],[k A A J,k A A L,k M G L,k I T M,k D M S,k E Q O,k I R B]), ([N E J K,P D G I,N B D K,N D K O,N D F Q,P E G J,N A D J,N I O R,N G I L,N D F J,N J K O,P G L O,P I L O],[k A A A,k A A I,k A A J,k J I G,k J I I,k E I S,k D L B,k I M E,k D Q K,k E D J,k G T J,k I S R,k D E R,k E F A,k I J I]),
  ([P D G I,P O R S,N A F M,P F S T,P B E F,N G I L,N D F M,N B F M,N B D K,N D K O,N D F Q,N D F J,N J K O,P G L O,P I L O,N K M S,P G I K],[k A A A,k A A B,k A A I,k A A L,k A A M,k D O R,k I O L,k B I B,k I B E,k K K E,k A Q B,k I O O,k D K B,k D S K,k E D M,k M J R,k B B E,k I B I,k I O G,k B B D,k A E L,k I D T,k D F I,k A B K,k G S L,k F D I,k I B A,k J Q E,k D L O]), ([N I J M,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M G I,k M I D,k M I M,k M J A,k M J J,k M J K,k M J M,k B K S,k E I R,k A F A,k A Q Q,k F A L,k A B A,k F A M,k F A Q,k J T M,k F A F,k B I E,k A Q O,k D B I,k F I T,k F Q A,k G I E,k K E A,k F D T,k I M L,k A O D,k F A R,k G I A,k I A Q,k I B E,k K J A,k F B A,k L G O,k B L M,k E G G,k E L Q,k F A D,k E O S,k K F R,k F B F,k J D T,k J E J,k M J O,k M J Q,k E M M,k G O K,k J E I,k I J J,k M J S,k D G L,k D M S,k A E B,k A F F,k A G Q,k D K B,k A J F,k F M R,k A T I,k M J B,k D L F,k E F A,k I Q L])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P B D F],[k A A A,k A A B,k A A I,k A A O,k M I D,k M I M,k M J A,k M J J,k M J T,k E E B,k E I R,k A F A,k F A Q,k F M I,k I O D,k J F R,k D L F,k A T J,k A T I]), ([P O R S,N I K M,P I L O,P A B G,P B G J,N D F M,P E G L,N J K O,N B G L],[k A A A,k A A I,k A A J,k A A L,k A A M,k A A O,k M K A,k B K T,k B L D,k E M M,k A Q Q,k B O R,k B O T,k D M M,k B L I,k A O D,k E O K,k D M G,k F I Q,k G K A,k K D T,k G Q S,k D K Q,k D S R,k J I G,k J I S,k I O G,k G S L,k F E O,k I B A,k J K J,k J K L,k D L O,k F A D,k E Q J,k J Q E,k K F R,k F E R]),
  ([N D F M,N J K O,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k E B F,k E G L,k E I S,k B K S,k A A F,k A Q Q,k F A L,k B B M,k B I D,k B K R,k E J K,k A O D,k I F T,k A M K,k A M O,k I E D,k A F Q,k D M B,k A K F,k D F I,k D R S,k D S B,k D S D,k D M S,k D O D,k G Q O,k I O L,k I O O,k D S K,k E D M,k G S R,k I E A,k D Q K,k I M E,k D L B,k M K B,k F A F,k D A F,k K B D,k K J B,k F F L,k I T D]), ([P G I K,P A B D,P L O R,P I L O,P E G I,P K M Q,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k G K I,k E M I,k A A F,k B Q E,k F A L,k K J K,k K M I,k E T L,k G G M,k G G D,k J D I,k G K J,k G F R,k K J M,k E S A,k F B R,k B M G,k G J A,k J K F,k I K O,k D K J,k D S F,k F S B,k K A K]),
  ([P I L O,P E G I,P L O R,N J K O,P F G K,N M Q R],[k A A A,k A A B,k A A I,k A A L,k A A M,k M K A,k K J O,k B L D,k E G L,k E I S,k B K S,k E M I,k B O R,k B O T,k B K R,k K M G,k B L L,k F F R,k F K L,k L B O,k M K E,k D R S,k E J B,k I E D,k L R T,k A D O,k G B T,k D K J,k J Q Q,k L R M,k D G I,k I E I,k G B G,k E B L]), ([P B E F,P I K M,P A B D,P D E F,P E F J,N E J K,P G O R,P K M Q,P L O T,N B E G],[k A A A,k A A B,k A A L,k A A M,k M E L,k B K S,k E F D,k E G K,k F B I,k F F R,k B K R,k K Q J,k I E I,k G T I,k E B L,k D E Q,k J S G,k J M F,k F M A,k I K D,k B R D,k J E Q,k B Q T,k F B T,k K Q F]),
  ([P I K M,N E F G,P K M Q,P G O R,N F K L,P A B D,P E F J,N E J K,P L O T,N B E G],[k A A A,k A A B,k A A I,k A A L,k A A M,k B K S,k E A E,k E E B,k D K J,k A Q Q,k F F R,k B K R,k A L D,k M K G,k A O D,k D E I,k D Q F,k G T K,k F R K,k D Q T,k B E A,k F S R,k A M T,k A L A]), ([N B E F,N I L O,P I L M,P G O R,P B E J,P J R S,P K M Q,N E F G,N F K L],[k A A A,k A A B,k A A I,k A A L,k A A M,k M E L,k D E I,k D O T,k D Q F,k E E B,k D K J,k F F R,k F D Q,k F R K,k G T K,k J T G,k D R A,k G G D,k J O K,k F A A]),
  ([P E G I,P G O R,P L O R,N G I L,N J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M K D,k E G L,k E I S,k E M I,k A A F,k D A G,k B O T,k F A L,k B I D,k E J K,k G E J,k B J J,k K M G,k F F R,k F K L,k G G A,k G T S,k I E J,k D J E,k M K F,k B J E,k D J R,k D S B,k E J Q,k B J B,k G S G,k I D T,k I E D,k K Q J,k D J F,k A D K,k A L T,k F T D,k A O A,k G B T,k F T T,k D R D,k J F I,k G D R,k E B S,k D F R,k M K I,k E J B,k F J K,k B L F,k E Q E,k F R J,k M K J,k G T I,k I E I,k D E Q,k D F B,k E B O,k J M F,k J T Q,k B R B,k J E Q,k F A A,k G G D,k J M T,k I K J,k F B T,k E T T,k K Q F,k J S J,k B Q T,k F M A]), ([N O R S,N J K O,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M K D,k B L D,k E G L,k B K S,k E M I,k B O R,k B O T,k E M F,k F A F,k F A L,k B B M,k B K R,k B L L,k D A G,k M K K,k G E J,k A T J,k D Q K,k E D E,k E D G,k K M G,k A T I,k K I T,k K J O,k F F R,k F K L,k G L A,k G M A,k G G M,k L B O,k E E F,k K J K,k E D M,k K J M,k J D I,k G T J,k F B R,k D E R,k I K F]),
  ([P B E G,P G L O,N J K O,P O R S,P K M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k M K A,k B L D,k E G L,k E I S,k B O R,k F F R,k F K L,k G G A,k B B M,k B L L,k I E J,k G M A,k E D I,k E D M,k I E A,k A D O,k G B T,k J Q M,k J Q O,k E D J,k D G G,k K K L,k G A T]), ([P G L O,N A B E,N G I L,N J K O,P K M Q],[k A A A,k A A I,k A A M,k M K L,k E I S,k M K M,k A B L,k D E O,k D F I,k J I G,k I D T,k F T D]),
  ([N A B E,P I L O,N I K M,N J K O,P A B D,N G I L],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M K D,k M K L,k B K T,k E G L,k E I S,k B O R,k B O T,k F B I,k F A L,k E O K,k E O L,k E E F,k E J B,k G E J,k D A S,k E O M,k E Q J,k G G D,k B Q A,k G G A,k M K O,k K J K,k B K O,k D K E,k D S R,k E L S,k E M A,k A E T,k A K G,k K R O,k G S K,k I E D,k G G Q,k F O A,k G B T,k J F F,k J I I,k J Q Q,k D E I,k D E R,k I E I,k E B Q,k K K D,k K K I,k J E O,k I K F,k F B T]), ([N G L O,P A B E,P F I K,N J K O,P I L O,P K M Q,N G I L,N L O R],[k A A A,k A A B,k A A I,k A A L,k A A M,k M E L,k M K A,k B K O,k D K E,k D S R,k E G J,k E L S,k E E D,k E I S,k B O R,k B Q E,k F F R,k G G A,k E M A,k A E T,k A K G,k B Q B,k G T K,k I D T,k I E D,k F J G,k A D K,k F T D,k G B T,k E O K,k J F I,k J I I,k E B S,k J Q Q,k K R O,k D F R,k D R B,k G T I,k G G Q,k D Q A,k K K I,k F Q T]),
  ([N E J K,P E G I,P K M Q,P A B E,P G L O,P J M Q,N J K O,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D R E,k J I G,k B I B,k J F F,k B O R,k F F R,k D L B,k L J R,k I M E,k G T I,k G B T,k E B S]), ([P I L O,P A B D,N G I L,N I K M,N J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M K D,k M K L,k M K Q,k B K T,k B L D,k E G L,k E I S,k B O R,k B O T,k F A L,k B L I,k B B M,k E O K,k E O L,k E G Q,k E J B,k G E J,k G E F,k D A S,k E O M,k E Q J,k G G D,k F F R,k G M A,k K J K,k D S K,k E D M,k M K R,k G T J,k D Q K,k M K S,k F T D,k D L J,k I D T,k I M B,k J G R,k D F I,k D L T,k G S L,k J Q O,k F E L,k G J M,k D K L])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N I L O,P G I K,P J K Q,P K M Q,P O R S,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k M K A,k D S B,k E J M,k B I B,k E E B,k E G K,k E M I,k A A F,k F F R,k F K L,k G G A,k I D T,k I E D,k K O A,k K O D,k E J K,k K R B,k A D K,k F T D,k A D O,k G B T,k B Q J,k J F F,k E B S,k B Q T,k D F R,k F R G,k J S J,k D G I,k E B O,k A L A,k I E I,k F S T,k D E I,k D R A,k G T K]), ([N I K M,N J K O,N G I L],[k A A A,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K D,k M K L,k B K T,k E I S,k B O R,k B O T,k F A L,k E O L,k E J B,k G E J,k D A S,k E O M,k E Q J,k G G D,k B Q A,k F K L,k M L A,k K J K,k M K T,k A A T,k G S G,k M K O,k A E T,k D K E]),
  ([P F I K,P K M Q,P O R S,N G I L,N J M O,P I K M,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k M K A,k G B G,k G J K,k J S G,k B Q B,k B K S,k E I R,k E M I,k G L A,k D M B,k D K K,k B K R,k D R S,k I E D,k G B T,k E B S,k F R D,k F R G,k J R B,k E J M,k K O A,k K O D,k B Q J,k B Q T]), ([P K M Q,P I K M,P O R S,N G I L,N J M O,P J K Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k M K A,k L R T,k M L D,k B K S,k E E B,k E G K,k F F R,k F K L,k D K J,k D M A,k B K R,k A L A,k E B L,k F S R,k I E I,k D Q T,k D E I,k G T K]),
  ([P I J M,N B E I,N A D F,P I L O,N E F M,N F M O],[k A A A,k A A B,k A A G,k E I R,k G A K,k J F R,k L L M]), ([N A D J,P D E J,P A B E,N J M O,P M Q S,N A D F,N M Q R,P I L O,N E F M,N F M O],[k A A A,k A A B,k D Q G,k E E B,k G T I,k G T K,k E D A,k M L F,k E O M,k F T M,k G D K,k D R G,k G S Q]),
  ([N E F M,P A B E,P I L O,N F M O,N M Q R,P M Q S,N A D F,N J M O,P J L O],[k A A A,k A A B,k A A I,k A A L,k A A M,k J G R,k E E B,k A Q Q,k D L J,k M L G,k F G E,k E O M,k F D L,k M L F]), ([P A B E,P M Q S,N M Q R,P G K M,P I K M,P I L O,N F M O,N A D F,N J M O,P J L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k M L I,k B K S,k E I R,k J R L,k A A T,k F R S,k B K R,k F B I,k D K J,k B I K,k I E K,k G I R,k G I T,k D R J,k E O M,k D R S,k J G B,k I D T,k F T M]),
  ([P E F M,P M Q S,P G K M,N A B E,N M Q R,P O R S,P K O R,P I K M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k B K S,k E I R,k F G T,k F M K,k F R S,k B K R,k A B E,k D E I,k D E J,k D D K,k G I R,k G I T,k G J S,k F B I,k E O M,k D J Q,k D F G,k I E K,k G S K,k A J S,k F O E,k J G B]), ([P J M Q,N L O R,N J K O,N Q S T,N A B E,N K Q R,P I L O,P I K M,P B E F,P M Q S,P D F J,P D E J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k M E L,k M K A,k G D K,k B L D,k E G L,k E I S,k E M M,k B K S,k A O A,k A Q Q,k B O R,k G G A,k F M K,k F A F,k J Q L,k B L B,k B K R,k F L D,k J R B,k B F K,k G D S,k E J G,k E D F,k I E I,k D M B,k B F L,k I E J,k E B L,k A S R,k D E O,k G B L,k J G I,k K Q I,k E L S]),
  ([N J K O,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M K D,k M K L,k M L B,k E E D,k E I S,k E M M,k E M I,k A Q J,k B O R,k B O T,k F A L,k A O S,k B I D,k K M K,k G E J,k A O R,k D A S,k G F L,k B S K,k B S R,k G E F,k E M Q,k M L E,k E L F,k K M G,k K M O,k E J M,k E K M,k F F J,k G E L,k M L J,k A A S,k M L K,k D E L,k J G O,k J G R,k D E R,k D G E,k I E B,k M L L,k E O M,k G A K,k I I I,k D D S,k F B O]), ([P I J M,N E F M,P M Q S,N G I L,N A B E],[k A A A,k A A B,k A A G,k A A O,k M K A,k D T B,k E E B,k E I R,k I F R,k G A K,k J F R,k A O S,k D D S,k A T J,k A O R,k A T I,k F B O,k D E R,k I I I]),
  ([N D F M,P I K M,N A B E],[k A A A,k A A B,k A A L,k A A M,k M K A,k B K S,k E E B,k A Q Q,k I F S,k B K R,k A O D,k D F M,k I E B,k A B O]), ([P I J M,P M Q S,N G I L,N A B E],[k A A A,k A A B,k A A G,k A A O,k M L O,k E I R,k F M K,k G I R,k D E I]),
  ([P E F M,P M Q S,N A B E,N I J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k B K S,k E I R,k G G A,k F G T,k F M K,k F R S,k F A L,k B K R,k A B E,k D E I,k D D K,k G K D,k F B I,k E L F,k E O M,k E Q J,k I E K,k G I T,k D F D,k D J Q,k J G B,k G S K,k F O E]), ([P E I L,P J M Q,P M Q S,P I L O,P I K M,N E F M,N G I L,P D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k B R Q,k J G O,k A T I,k M L M,k B K S,k E I R,k A A F,k D K Q,k F F J,k G E L,k B R O,k A T J,k B K R,k E T L,k J J A,k J F S,k G E D,k A S S,k D J Q,k E T I,k F A E,k A S A,k G T B,k J S K,k G D B,k F R G,k E B S])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P I K M,P M Q S,N A B E,P I L O,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M L Q,k M L M,k M L R,k B K S,k E E B,k E G K,k E M I,k A A F,k A Q Q,k G G A,k F A L,k G E L,k M L S,k B K R,k E T L,k B F K,k G E J,k D E L,k B F L,k E O M,k K M G,k B R Q,k F L D,k M L T,k F A F,k B R O,k I E I,k D E R,k G G J,k E B L,k I E B,k G D K,k B E G,k J Q L,k E B S,k E J E,k F M A,k J R A,k J S I,k G G S,k E T I]), ([P M Q S,P I L O,N A B E,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M M A,k E E B,k A A F,k A Q Q,k G G A,k F A L,k E T L,k E Q J,k G E J,k G I E,k A O D,k I G A,k B R J,k I E B,k D F Q,k D E R,k A B R,k J I R,k I F M]),
  ([N D F M,N A B E,N G I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k M K A,k E E B,k E I R,k A A F,k A Q Q,k E J K,k A O D,k I F T,k I E B,k I E D,k A J L,k D E R,k D F I,k A T I,k A B L,k A J F]), ([N D F J,N A B E,N G I L],[k A A A,k A A B,k M K A,k E E B,k E I R,k I E B,k I E D,k A B O,k D E R,k D F I,k A D B,k A T I,k A B K,k I A F]),
  ([P I L O,N E F M,N F K L,P D F M,P M O R,P E F J,P K M Q,P B E K,P E I L],[k A A I,k A A J,k A A L,k A A M,k M E L,k J G O,k G F S,k F A L,k G E F,k J D F,k J I T,k F A F,k I K J,k F T A,k F B R,k D D M]), ([N E F M,P K M Q,P E I O,P B E K,P E F J,P D E F,P G I K,N G I L,N F K L,P D F M,P M O R,P E I L,P F L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k M L M,k A T I,k M M F,k A S T,k B I B,k E M K,k A A F,k B Q E,k F K L,k F A L,k B O M,k A T J,k D J R,k E J M,k E J Q,k A S A,k E J K,k M L A,k A T K,k G S G,k B S D,k K M D,k E M F,k J D J,k F R J,k F B R,k J T Q,k I K J,k F A A,k J M T,k G G D]),
  ([N I L O,P B D Q,N B D J,N G I L],[k A A A,k A A B,k A A J,k A A L,k M E L,k D J R,k E J M,k M L M,k E I R,k E M K,k F A L,k G S G,k B S D,k F B R,k J D J]), ([N F I L,P B E F,P E I L,N B F I],[k A S A,k I F B]),
  ([N I K M,N M Q S,N G I L,N B E I,N A B E,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k E Q K,k A B O,k D E S,k M M D,k M M E,k A T I,k B K T,k E I R,k A A F,k A A S,k A Q Q,k F A L,k F K L,k A B M,k G B T,k A T J,k E O O,k E J K,k E T L,k B E F,k E B S,k A E K,k G F R,k B E E,k A B K,k B M I,k E J B,k E Q F,k D F I,k B M G,k I D T,k F T D,k B B A,k J F F,k B A T,k D E I,k D F R,k D F B,k A I K,k F L R,k D R M,k M M J,k B E D,k M M G,k A T B,k I K E,k F M M,k M M I,k J R B,k K B D,k G I A,k F A F]), ([P K M Q,P B D Q,N G I L,P F I L,P I L O,P E F M,P I K M,P D F J,P E I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k L R T,k F S R,k K I S,k B K S,k E M K,k A A F,k A Q J,k A Q Q,k F F R,k G B T,k F A L,k D K J,k D D M,k B Q B,k B K R,k E T L,k A D O,k E B S,k A L A,k L R M,k F B R,k B D T,k F R O,k G F K,k F R D,k D G K,k J S G,k J R B,k F M A,k J D L,k J T I,k J T K,k E K E,k E J S,k K B O,k K O E,k J E R,k K M A,k F B T]),
  ([P D E F,P E F J,P O R S,N M Q S,P G L R,P F I L,P I L O,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G Q K,k E I R,k B B S,k A A F,k A Q Q,k B K O,k E T L,k F R O,k J R J,k J T J,k E O S,k G I A,k F R E,k J Q T,k J S S,k F R D,k K L I]), ([P E F G,P O R S,P D E M,P G L O,P F G L,P F G K,P G K M],[k J J I,k J G B,k G A D,k L A K]),
  ([P B D Q,P E F M,P D F J,P D E M,P E G L,N M Q S,P F I L,P I L O,N B D J,P F G K,N M Q R,N G I L,P I K M,P E I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k M E L,k A T J,k B B T,k M L M,k M M L,k B K S,k E I R,k E M I,k E M K,k A A F,k B S T,k E L F,k E T D,k B K R,k K M G,k K M M,k E T L,k E T E,k F A F,k E M A,k B K O,k M M O,k D K J,k F R O,k F S A,k M M M,k J T J,k J T S,k E B S,k J L B,k G A D,k E Q E,k G D B,k J E L,k E Q O,k F B T,k J J K,k G S G,k D J Q]), ([P E F M,N B D J,P F G K,N M Q S,P B G I,P I K M,P B I K,P E G L,P F I L,P I L O,N A B E,N G I L,P E I K],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k M E L,k M L Q,k B B T,k M M E,k B K S,k E I R,k I F K,k F A L,k A O S,k B K R,k D B I,k A O R,k M M Q,k A I F,k I K E,k I I Q,k D E I,k D J Q,k J F I,k G S K,k I I L]),
  ([N K M Q,P B E M,P A B D,P E G L,P D F M,P F M O,N E F M,N M Q S],[k A A A,k A A B,k A A G,k A A J,k M E L,k E T D,k E M I,k E M K,k A A F,k F A L,k K M M,k E T L,k D B I,k E M A,k B S T,k K M G,k J L D,k E T E,k F A F,k J E M,k G E F,k F B T,k J O A,k I K L]), ([N D Q S,N E J M,P E G L,P M R S,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k E M K,k A A F,k A Q Q,k E T L,k J E R,k J E S,k G F R,k J M I,k K M J,k E M A])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N B D J,P F I L,N G I L,P I L O,P I K M,P B I K,N M Q S,N A B E,P E I L,P F G K,P B G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M L M,k A K R,k M L Q,k M M E,k A T I,k B K S,k E I R,k E M G,k E M K,k A A F,k B O L,k F A L,k A Q S,k A K Q,k A T J,k B K R,k I D T,k B M A,k E T L,k D B I,k A O G,k B A K,k B D T,k A L T,k B A Q,k F Q J,k M M R,k B A L,k D E L,k J F R,k J F S,k J G O,k E O M,k D J Q,k A O O,k B R I,k G S G,k G S K,k F B L,k I I M,k B A T,k D F B,k A J O,k M M S,k G B T,k I K J,k J S G,k E B S,k F B R,k A S J,k F L S,k F M A,k J B M,k J D F,k J I R,k E T E,k E S S,k M M T,k F B T,k K M A,k K M B,k K O E,k J T A,k E J S]), ([P B D J,P E G K,P E G I,P J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k E I R,k A A F,k F B J,k F K Q,k F K R,k A Q Q,k I I A,k E T L,k D D L,k E L I,k E T J,k F K T,k F S G,k I R D,k E O K,k F L G]),
  ([N A B D,P I K M,P E G I,N B D J],[k A A A,k A A B,k A A I,k B K S,k E I R,k D D L,k B K R,k G S G,k F S I,k D J Q]), ([N B E F,N E M O,N B F G,P G L O,N A B E],[k A B I,k D E I,k D F E,k J J I]),
  ([N K M Q,P M O R,N G I L,N A B E,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k M E L,k M K A,k M L M,k M M D,k M M E,k A T I,k B K S,k E I R,k E M I,k E M K,k F A L,k A T J,k B I E,k B K R,k G E J,k B J J,k B A K,k E L F,k E Q J,k K M G,k B A A,k E J M,k F A F,k M O B,k M M A,k G E F,k I E J,k I E K,k M O D,k K M M,k J G O,k A B L,k D R J,k E I L,k E M A,k D F K,k B K O,k I F I,k G A D,k M O E,k A F D,k I K E,k F B R,k M M Q,k J B F,k A S A]), ([N B E F,N E J K,N B F G,N A B E],[k A A B,k A B I,k D E I,k D F E,k J F I]),
  ([N F I L,N E F I,P E I L],[k A S B,k A S A]), ([P I L O,P M O R,P E I L,N G I L,N A B E],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k M E L,k A T I,k M M B,k M M E,k M O F,k B K S,k E G K,k E I R,k A Q Q,k A T J,k B Q E,k F F R,k F K L,k G B T,k B K R,k B Q B,k G T R,k I E K,k E B S,k B A K,k A B K,k L G O,k D F I,k I D T,k F T D,k B B A,k M O G,k B A T,k F L R,k I E I,k D F B,k M O I,k A J J,k J R B,k M O A,k G I A,k M M K,k F A F,k F M T]),
  ([P M O R,P E I L,N A B E,N G I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k M E L,k A T I,k M L M,k M M E,k M O F,k M O J,k E I R,k E M I,k E M K,k A A F,k A T J,k A O A,k F F R,k F K L,k G B T,k G G A,k I T L,k B J E,k D J R,k E J L,k E J M,k E J Q,k E J K,k G T S,k I E J,k M M I,k E B S,k B J B,k G S G,k G S K,k G D R,k B S D,k A I F,k D J F,k F O A,k G G J,k I I K,k J F I,k E M F,k M M K,k M K I]), ([N B D Q,P E I L,N A B E,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A T I,k M M D,k M O K,k B K S,k E I R,k A A F,k A Q Q,k A O S,k B I E,k B K R,k D A D,k E I I,k E J K,k E L M,k E T L,k A O R,k B J J,k D A B,k G F R,k A I F,k E J M,k E L B,k E Q F,k A I B,k I I G,k I I K,k M M B,k I E K,k A B L,k A B O,k D R J,k D F I,k D F M,k I D T,k I I O,k M O A,k E O K,k A S A,k F T K,k I I D,k J G B,k D E I]),
  ([P E I L,N A B E,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k A T I,k M L M,k M O K,k M O L,k B K S,k E G K,k E I R,k E M K,k A A F,k F A L,k A T J,k B I E,k B K R,k D A D,k E T L,k B J J,k B A K,k D A B,k G F R,k B A A,k E J M,k E L B,k E Q F,k M O B,k M M B,k I E J,k I E K,k M O D,k A B L,k D R J,k F B R,k D F I,k I D T,k A L T,k J B L,k D F B,k A J J,k M O A,k M O I,k I E I,k D E I,k J G B,k L A K]), ([P E F G,N M O R,P F G K],[k A A G,k A A J,k A A L,k A A M,k L A K,k A A F,k J G B,k E T L,k E L B,k G F R]),
  ([N E J M,P Q S T,P B D Q,N A B E,N B D J,P A E F,P D F J,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k E F L,k B K S,k E I R,k A A F,k B K R,k D A D,k E T L,k F A A,k G D G,k G F R,k B E J,k E Q F,k E B S,k J Q L,k G S B,k E D E,k F B T,k I E J,k M M T,k D E O]), ([N M O R,N F I L,P B E I,P D E J,P B D Q,N A B E,N B D J,P D F J,N M Q S,P D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k M K A,k B K S,k D T B,k E E B,k E G K,k E I R,k E M K,k A A F,k D M B,k B K R,k A J I,k I E K,k E T L,k L G O,k G F R,k M O O,k E Q F,k D E I,k I E I,k D I G,k E B L,k F F B,k G B G,k E T D,k K M M,k M O Q,k E M A,k F O D,k E O K,k G A K,k I I I,k D D S,k D G G,k F B L,k J T J,k A O O]),
  ([P A B D,P G L R,P I K M,P D F I,P F I K,P J K O,P D F J,P M O R,P O R S,P B D Q,P Q S T],[k A A G,k A A L,k M E L,k F F B,k F B T,k G G J,k D D I,k J F A,k F B S,k I R I,k I R J,k J B S,k E J E,k E R D,k G A O,k J E Q,k D G G,k J S L]), ([P F I K,P I K M,N B D J,N G I L,P D F I,P D F J,P M O R,P B D Q,P D F M,N M Q S],[k A A A,k A A B,k A A J,k M E L,k M L M,k G B G,k E M I,k E M K,k F A L,k E T D,k K M M,k D B I,k E M A,k K M G,k F A F,k G E F,k M O S,k M I L,k M O D])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N F I K,P M O R,P D E J,P J K O,P D E M,N A B E,P B D Q,N B D J],[k A A A,k A A B,k A A G,k A A J,k M E L,k B K S,k E G K,k E I R,k F A L,k B K R,k I E K,k D J I,k E B L,k L G O,k G S F,k G S J,k I E I,k F B R,k D E I,k M O G,k J B Q,k F O B,k J J G,k E L I]), ([N F I L,P B D Q,N B D J,N A B E,N M Q S,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k M L M,k M M D,k M M E,k M O M,k D T B,k E B E,k E E B,k E G K,k E I R,k A A F,k A Q Q,k F A L,k D M B,k A Q S,k D E R,k D L F,k I E K,k E T L,k A Q L,k D B I,k A O G,k A J I,k I D S,k G F R,k A L S,k M O R,k M Q A,k M O T,k B K T,k B M I,k E E F,k E Q J,k E O M,k F O A,k G B T,k M O G,k E B S,k I E I,k F L R,k D I G,k E B Q,k G S B,k F B R,k J B I,k J D J,k J D L,k B M O,k E Q R,k J Q R,k K R O,k B J I,k E D J,k F B T,k E K E,k I E J,k J E O,k J E K,k D E O,k K K D,k J L A,k E M A]),
  ([N I K M,P F J M,P D E F,P D F J,N M Q S,N M Q R],[k A A A,k A A B,k A A M,k E Q K,k B K T,k G B T,k E O M,k E B S,k F R D]), ([P M O R,P A B D,P D F J,P B D Q,P D E F,N M Q S,N G I L,N M Q R,P I L O,P F I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M L M,k B B T,k B K S,k E I R,k E M K,k A O A,k A Q Q,k G F S,k F A K,k A Q S,k B K R,k A O D,k J R F,k F B R,k B D T,k B F J,k J D F,k J D J,k J D L,k G D T,k J R J,k E T J,k J R B,k E M Q,k E O S,k M Q D,k M L D,k E T D,k K M M,k F B T,k E M A,k J E T,k J F A,k J S S,k I R J,k F R E,k E B S]),
  ([N K M Q,P A B D,P B E I,N M O R,P D F O,P D F J,P F G L,P B D Q,N M Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k E T D,k E E B,k E M K,k A A F,k A Q Q,k F B T,k K M M,k D A D,k E T L,k E M A,k F A A,k J T J,k J E S,k A O O,k J S Q,k F B L,k G D G,k I I I,k E O K]), ([P A B D,P B D Q,N G I L,N A B E,N B D J,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k M L M,k A A Q,k M M E,k M O M,k M M B,k B K S,k D T B,k E I R,k E M K,k A A F,k F A L,k A Q S,k A O A,k D E R,k M Q B,k B K R,k I E K,k E T L,k D B I,k F B R,k A O G,k A J I,k A R T,k B B S,k B D T,k L G O,k G F R,k J D E,k J D I,k J D J,k D E K,k D F S,k J R F,k B S R,k E T J,k M Q E,k E M Q,k E L B,k E Q F,k E S S,k M Q F,k B Q B,k F M E,k G B T,k J S D,k M L D,k B R I,k D I J,k E B S,k F O D,k F G O,k F G R,k M O Q,k K M A,k K M B,k K O E,k J T A,k E E T]),
  ([P B D Q,N B D J,P I L O,N G I L,N A B E],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k M M B,k M M E,k M Q G,k B K S,k E I R,k A A F,k F A L,k M Q B,k A B D,k D D K,k D D S,k D D T,k B K R,k G S G,k E T L,k D B I,k B B S,k D F Q,k G B O,k G B Q,k D J Q,k G F R,k A K T,k E L Q,k F A F,k G A O,k E Q F,k M Q D,k F Q K,k J Q T]), ([P M O R,P I K O,N B D Q,P J M Q,N A B E,N E J M,P G L O,P F I K,P D F M,P O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k G E F,k B K S,k E I R,k A Q Q,k J R K,k B K R,k G I A,k I K B,k E D E,k J I O,k I E J,k D E O]),
  ([N K M Q,N B D J,N A B E,P D F J,N B D Q,N E J M,P F I K,P D F M,P J K O,P B E K,P B E I,N M Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M E L,k E A B,k E F Q,k E Q K,k B K S,k B O O,k E I R,k E M K,k A A F,k A O S,k F A L,k A J O,k B K R,k K M M,k E T L,k A O R,k D B I,k E M A,k I K L,k A I F,k K M G,k I I J,k B K O,k F A F,k G G J,k E E G,k M Q J,k E F L,k J O A,k G D G,k D E O,k J Q L,k I E J,k E D E]), ([N B D J,P I L O,N A B E,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M L M,k M M B,k M M D,k M M E,k M O M,k M Q I,k B K S,k D T B,k E E B,k E G K,k E I R,k A A F,k A Q Q,k F A L,k A O S,k D E R,k B A G,k B K R,k I E K,k E T L,k D B I,k A O R,k A J I,k B A T,k G F R,k A I F,k D F B,k I I I,k I I L,k E O M,k M O G,k B Q A,k I K I,k I E I,k G G M,k E B L,k M Q K,k B S G,k G B T,k I K J,k I K K,k D R O,k E B S,k E F S,k I K M,k I K D,k J S G,k E E F,k I K F,k B M T,k K J M,k F A F,k G G J,k G I A,k B M O,k E G D,k J Q R,k J R B,k K R O,k E D J,k E K B,k E B Q,k G G Q,k I E J,k I K G,k K K I,k D E O,k E M A,k J M D]),
  ([P B D J,N G K L,P J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k E I R,k A A F,k F B J,k F K Q,k F K R,k A Q Q,k I I A,k E T L,k D D K,k D D S,k E L I,k E T J,k F K T,k F Q L,k G A K,k E B J,k E O K,k I R G,k F L G]), ([N F J K,P J M Q,P D E M,P G L O,P G K M,N B F G,P F J M,P O R S],[k A A B,k A A I,k L G O,k D R O,k E B S,k F E B,k F R D,k D F E,k D K J,k M M O]),
  ([P J M Q,N D M O,P I K M,N G I L,N E M O,P D E M,P G L O,P G K M,P F J M,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M K A,k M L M,k B K S,k E I R,k E M K,k G G J,k B I E,k B K R,k B S D,k B J J,k E J M,k M Q M,k I E K,k M Q L,k A F M,k M Q O,k D M S,k D O D,k I R J,k J J J,k I R L,k I E D,k D K L,k D S K,k E D M,k D F I,k D R S,k I E A,k I R K,k D Q K,k E Q O,k J F S,k J G D,k F E L,k F D M,k G S L,k D R D,k F T F]), ([P B D M,P F J M,P I K M,N G I L,P O R S,P B D Q,N K M Q,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M E L,k M K A,k M L M,k F L G,k B K S,k E G K,k E I R,k E M K,k A F J,k A F K,k F A L,k A G D,k A G J,k A Q S,k G G J,k B I E,k B B M,k F O I,k F O R,k F Q A,k A O R,k B S D,k B J J,k J R J,k J R M,k E L F,k E J M,k M Q M,k E O S,k D S K,k E D M,k M Q I,k A A T,k F B O,k E T D,k K M M,k F B T,k E M A,k J E T,k B K O,k M Q Q,k E K S,k E O M,k F D K,k G A K,k G I R,k D Q K,k D L T,k D K J,k J F R,k J S S,k F D D,k F E L,k F R E,k A I Q,k I E F,k D R D,k D F I,k I R F,k G S L]),
  ([N D M O,P E G I,P D E F,P A B E,P I K M,N E F J,N G I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k M K A,k M L M,k B K S,k E B S,k E I R,k A A T,k B I E,k B K R,k I R J,k F D J,k F B I,k I E D,k A F F,k A F S,k D F I,k D R S,k D M S,k D O D,k J F S,k I R K,k I R L,k F D D,k F E L,k E Q O,k D S K,k A I L,k G S L,k D R D,k F T F]), ([P E G I,N E F J,N J M Q,N L M Q,P B D Q,P M O R,P O R S,P I K M,P D E F,N G I L],[k A A A,k A A B,k A A J,k A A L,k A A O,k M E L,k M L M,k B K S,k E I R,k E M K,k F A L,k G G J,k B I E,k B S D,k B J J,k E J M,k M Q M,k M O D,k M Q I,k F B R,k M Q S,k A R K,k J F A,k A R L,k F B T,k E O M,k E S M,k J F R,k F R S])
]
private def rs31 : List (List Lit × List Cid) := [
  ([N E F J,P D E F,P O R S,P I K M,N G I L,N J M Q,N L M Q,P B D Q,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k M K A,k M L M,k M Q T,k B K S,k E B S,k E G K,k D A L,k D Q K,k E D G,k B I E,k B K R,k B B M,k B J J,k E D E,k M Q M,k F O L,k G A O,k M Q I,k A F M,k G S A,k D M S,k F F D,k I O L,k I E A,k F F G,k E D M,k J R M]), ([P D E F,N J M Q,P B D Q,N G I L,P M O R,P F J M,P O R S,P I K M,N L M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k M E L,k M K A,k M R A,k E I R,k E M K,k D A L,k B F B,k A S M,k F R A,k F R O,k F R R,k F R S,k B E O,k J R J,k E O M,k K L I,k B Q B,k E O S,k G A K,k K M M,k F R E,k D L T,k E M A,k J S S]),
  ([N J M Q,P F J M,N G I L,P M O R,P B D Q,P O R S,P I K M,N L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k M E L,k M R B,k E I R,k F A L,k D K J,k D K Q,k G I R,k G K D,k E O M]), ([N D E F,P J M Q,P O R S,P J K O,P B D Q,N K M Q,P A B E,P M O R,P F J M,P F G K,P I K M],[k A A A,k A A B,k A A G,k A A I,k B K S,k E I R,k A A T,k D K J,k D K L,k D K Q,k B K R,k G I T,k G J Q,k A S K,k D R S,k E T D,k F D M,k I D T,k F B T,k D R D,k J F A,k I R F]),
  ([P M Q S,P F J M,N G I L,N J M O,P I K M,P J M Q,P D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k M K A,k G D K,k B K S,k E G K,k E I R,k A Q Q,k F R S,k M M E,k B K R,k B B M,k I E D,k F G E,k G M S,k D R S,k E D Q,k J F S,k G T J,k D Q K]), ([P F J M,P I K M,N G I L,P O R S,P M O R,P B D Q,N K M Q,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M L M,k M Q R,k E I R,k E M J,k E M K,k A F L,k A Q Q,k F A L,k G G J,k I I A,k B S A,k B S D,k I E K,k M M I,k M R D,k L G O,k M Q I,k G I E,k A A T,k M R E,k E L F,k M R F,k E T D,k K M M,k F B T,k F D S,k E M A,k J F A,k J Q F,k B K O,k D L Q,k M Q Q]),
  ([P I K M,N K M Q,N J M O,N G I L,P O R S,P M O R,P B D Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M L M,k M R G,k B K S,k E G K,k E I R,k G G J,k B E J,k J Q L,k B I E,k B K R,k A O B,k E J E,k B J J,k D R S,k J R A,k M Q M,k I D T,k A M R,k D R L,k I E K,k D R J,k J Q S,k E L I,k F F T,k F T F,k G T L,k K S I,k D F E,k J F I]), ([P M Q R,N D Q R,P D M Q],[k A R L,k A R M]),
  ([N F J M,P Q S T,N J M O,P I L O,P B J Q,N L O R,P J M Q,P A B E,P G I K,P J K O,P K O Q,N I O R,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A M,k M E L,k E D A,k J R B,k D I B,k B I B,k E E B,k E G K,k J Q L,k J Q R,k G T I,k G I G,k G T K,k B J I,k D S G,k D Q A,k E Q K,k B J G,k I D T,k A D K,k F T D,k D J D,k D R D,k J F F,k A B Q,k F D M,k D F R,k L J R,k F E J,k J I R,k F Q R,k B K M,k D R B,k E M A,k K J T]), ([P D E F,N D M O,N J K R,P M O R,P O R S,P B F Q,N I K M,N K M S,N G I L,P F J M,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k M K A,k E J D,k E Q M,k K K E,k E Q J,k E G O,k E J A,k B Q E,k B T D,k F F R,k F K L,k G G B,k B B M,k M L A,k M Q D,k G T S,k D B K,k G M A,k M Q L,k I E D,k D S K,k E D M,k A K G,k D F I,k D S E,k D S G,k G T J,k A B T,k K K D,k D Q K,k F E G,k D T A,k I M E,k K D T,k D L B,k J G J,k J M E,k F E L,k F T D,k G S L]),
  ([N I K M,P B D Q,P O R S,N G I L,N J M O,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M L B,k B K T,k B K S,k E I R,k E M K,k A F L,k A Q Q,k G F S,k F A L,k A G G,k A G J,k G G J,k B I E,k B M I,k E J B,k A O R,k B S D,k B J J,k B M Q,k E Q O,k E Q R,k A R E,k E J M,k M Q M,k B M O,k E R D,k F F T,k A I D,k M Q I,k A A T,k F B R,k M R J,k E O M,k E Q J,k G G A,k K R O,k F B T,k F D S,k M R K,k J E O,k J E Q,k J F A,k J Q F,k M R L,k D K J,k J F F,k J J F,k F T D,k D S G,k I D T]), ([P B D Q,P O R S,N G I L,N J M O,P M O R],[k A A M,k M R M,k M R I,k B Q E,k M L E]),
  ([N F J M,N K M Q,P J K O,N B D J,N B D Q,N K O R,P I K M,P I L O,N J M O,P F G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k M K A,k J R B,k B D G,k B K S,k B O O,k E G K,k E I R,k J Q L,k D M B,k B K R,k K G D,k I E K,k E J E,k D R S,k D R J,k J R A,k I D T,k J Q S,k D R L,k E L I,k F F T,k F T F,k G T L,k K S I,k D F E,k J F I]), ([P E F G,P F J M,P M O R,P O R S,N B D Q,P J K O,P I K M,P F G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k A R S,k B K S,k E I R,k G I T,k A Q Q,k F A L,k B K R,k G I R,k J F E,k G K D,k D R S,k E O M,k I D T,k I K M,k A M A,k D R O,k G A D,k J J J]),
  ([P B G I,P F J K,P M O R,P O R S,P A B E,P J K O,N G K L,P I K M,N B D M,N E F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k M K A,k I I Q,k B K S,k E I R,k A Q Q,k B K R,k I E D,k I E F,k E D E,k A O D,k G D B,k F D D,k F D J,k G E F,k E L I,k D Q Q,k J G K]), ([P J M Q,P I K M,P O R S,P M O R,N G I L,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k M L M,k M R O,k B K S,k E G K,k E I R,k E M K,k A Q Q,k B Q A,k F A L,k G G J,k B I E,k B K R,k B B M,k A R G,k I K B,k M L E,k G I E,k B S D,k B J J,k A R F,k I E K,k E I D,k E L F,k E J M,k A I F,k A F M,k D R J,k M Q L,k D M S,k B D L,k M R Q,k I K M,k M R R,k D R O,k D K J,k F R A,k M R S,k A K G,k D F I,k D R S,k D S R,k I M R,k I O L,k G A D,k G E F,k M Q Q,k J R K,k J R M,k F G J,k E Q O,k D S K,k A D S,k G D B,k G S R])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N B G I,N J M Q,P D E F,P I K M,N G I L,P M O R,P O R S,N B D Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k D F I,k D S B,k D S E,k M L M,k D R R,k B K S,k A J Q,k F A L,k G G J,k B B O,k B I D,k B K R,k A J R,k B J J,k D R L,k D R S,k A F M,k M Q M,k F Q S,k D M S,k M Q L,k I O L,k G E F,k G E J,k J R K,k J R M,k E K S,k E O M,k B M Q,k D S K,k E D M,k E R D,k I A K,k F D K,k F G J,k D Q K,k J F R,k M Q S,k F D D,k F R S,k F R A,k D Q A,k K L F,k J S M]), ([P I K M,P O R S,P M O R,N G I L,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M L M,k M R O,k M R T,k E G K,k E I R,k A Q Q,k F A L,k G G J,k B F D,k B B M,k B T G,k B F E,k E M Q,k B D F,k A R A,k M R R,k D K J,k M S A,k I E D,k A O D,k A O I,k G E J,k A O R,k E O M,k A I F,k I I O]),
  ([P B G I,P J K Q,P M O R,P O R T,N L O R,N J M O,P I L O,N B D Q,P A B E,N I K M,P J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k B O S,k B K T,k E E B,k E I R,k G G K,k I Q S,k F A L,k B M I,k D T F,k E J B,k I D T,k I E D,k E Q O,k A K E,k I K O,k A O D,k F F T,k F T F,k G D B,k I K S,k G E J,k G T K,k D R D,k J F F,k E B S,k B K K,k E O M,k E Q J,k G T I,k B K J,k F D M,k G G A,k L J R,k J I R,k K R O,k B K M,k D R B,k G G Q,k E M A,k K K I]), ([P K M Q,P O R S,P M O R,P A B G,P J K O,P K O Q,N B D Q,P E J M,P F J M,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k B Q O,k E G K,k I T E,k G G A,k B Q B,k B B M,k K R O,k I K I,k I K M,k G M A,k D R D,k D R O,k D S K,k F T D,k G B T,k G J M,k G S L,k G S R,k D K L,k F F O,k F E L,k K D T,k J G Q]),
  ([P O R S,N J M O,P M O R,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M L M,k M R O,k M S B,k B K S,k E G K,k E M K,k A Q Q,k G F S,k F A L,k G G J,k B I E,k B B M,k B M I,k B S D,k B T G,k B J J,k B M Q,k E Q O,k E Q R,k E J M,k E M Q,k M Q M,k B M O,k F F T,k G G G,k G M F,k I T E,k M Q L,k D S K,k E D M,k M S D,k G T J,k D F I,k D S G,k D Q K,k J Q R,k J I L,k M S E,k E Q J,k K J B,k G E J,k K E A,k F A E,k A O D,k F F O,k G S R]), ([P M Q R,P L O Q,P I L M,P D F Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k D T B,k A Q Q,k B G E,k F A L,k B G D,k G E J,k G I E,k F F L,k A O D,k I F R,k I F T,k G S S,k K J A,k D F O]),
  ([N D F J,P L O R,P K M Q,N G I L,P E G J],[k A A A,k A A B,k A A J,k A A L,k A A M,k M E L,k M K A,k M L M,k E I R,k G K L,k I T D,k F A L,k D M G,k B O M,k I E D,k D S K,k K B G,k D F I,k F F L,k G S R]), ([N B G I,P L O R,N G I L,P K M Q,P E G J,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D S B,k B K S,k A J Q,k F K L,k B K R,k A J R,k M Q L,k D R S,k L G O,k A A T,k G T J,k M K E,k D Q K]),
  ([P I L O,P K M Q,P B G I,N J M O,P D Q R,P J M Q,P B E J,N A D J,P L O R,N K Q R,N G I L],[k A A A,k A A B,k A A I,k A A L,k A A M,k M E L,k B R K,k K J M,k B K S,k E E B,k E I R,k F K L,k E T K,k G F R,k B K R,k I D T,k M Q L,k A D K,k A A T,k F D M,k G T K,k F B R,k J I R,k D Q T,k I K O,k D G B,k E J B,k F S R]), ([N J M O,P M O R,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M L M,k M S F,k E G K,k E I R,k E M I,k A A F,k G F S,k F A L,k B O M,k E M F,k E S R,k E T J,k F A F,k B B M,k E J K,k B R T,k B T I,k F G A,k F K R,k J D J,k D A G,k G M G,k B Q M,k I T E,k G T S,k E D M,k G G M,k M S G,k K L E,k K M G,k M S I,k M S J,k A O A,k G B T,k I D T,k G D R,k E B S,k A L T,k F T D,k F T T,k D R D,k M S K,k B J E,k D J R,k E D G,k E J Q,k M M I,k B J B,k G S G,k I E J,k K M D,k D J F,k J F I,k M K I,k M K J,k E J B,k G T I,k I K O,k D E Q,k D F B,k K J L,k I K J,k F A A,k J M T,k G G D]),
  ([N A B E,P G O R,P E F J,P K M Q,N G I L,N E K L,N E J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k M E L,k M L M,k M O M,k D F B,k E G K,k E I R,k A A F,k F K L,k B O M,k E E K,k I E K,k M Q L,k M O G,k E D G,k E E O,k M M I,k I E I,k I E J,k K M D,k I K J,k E B O,k D E Q,k F M D,k J M T,k J T Q,k G G D,k F A A]), ([N I L O,N E J K,N B F G,P I L M,P G O R,N B E F,P K M Q,P J R S,N F K L,N G I O],[k A A B,k B J B,k D R D,k D R K,k M K J,k J F I]),
  ([P M O R,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M S L,k B K S,k E E B,k E G K,k E I R,k E M I,k A A F,k D A L,k A Q Q,k G F S,k F A L,k B I E,k B K R,k B B M,k E J K,k B R J,k F G B,k F K T,k G I A,k J D L,k B J J,k G M Q,k G I E,k G T S,k I E K,k E M F,k E S F,k F A F,k B J O,k D J E,k B O K,k D A G,k K M G,k E D M,k M S I,k M S J,k A O A,k G B T,k G T M,k I D T,k G D R,k E B S,k D F K,k A D K,k A L T,k F T D,k F T T,k D R D,k M S M,k A A R,k A B J,k G T I,k G T K,k F B R,k D I L,k D Q T,k I K Q,k I K R,k E L E,k K M E,k F D Q,k M S O,k J O L,k M K E,k D G B,k E J B,k F S R]), ([P B G I,P B E F,P A B E,N G K L,N B D J,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M K A,k A B G,k E I R,k A A F,k A Q Q,k F D D,k I E D,k E T L,k E D B,k G F R,k F E E,k E I B,k I J B,k E O K,k F G B,k G D G,k G T I,k B E G,k E B S]),
  ([P B E F,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M K A,k M L M,k M S Q,k B K S,k E I R,k A A F,k B I E,k B K R,k D A D,k E T L,k B J J,k D A B,k G F R,k M Q M,k E J M,k E Q F,k I E K,k M Q L,k A F M,k F D D,k M S R,k D M S,k E D B,k D R S,k G A O,k I O L,k J F S,k F F G,k D Q K,k G S A]), ([N B G I,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D S E,k M S Q,k M S S,k B K S,k A J Q,k A A F,k B K R,k A J R,k E T L,k D R L,k D R S,k A I I,k L G O,k G F R,k D Q K,k M O O,k E Q F,k D K J,k J F S,k F Q S,k F R O,k D Q A,k J T K])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M L M,k M S Q,k M S S,k M S T,k B K S,k E I R,k E M K,k A A F,k B O L,k B I E,k I E F,k D A D,k E T L,k B J J,k D A B,k G F R,k M Q M,k E J M,k E F S,k E Q F,k I E K,k D R J,k M O O,k D K J,k D O S,k F R B,k L R M,k B E E,k D Q F,k A S Q,k F R O,k F R S,k J T J,k K M M,k E M A]), ([P B G I,N B E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k M E L,k M K A,k M T A,k B K S,k E I R,k F A L,k I F E,k J Q I,k B K R,k I E D,k I E F,k I G A,k B I L,k G B T,k F R A,k G E J,k D K J,k E Q J,k G I T]),
  ([P F M O,N M O R,N B E F,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M T A,k D T B,k E G K,k A A F,k F Q M,k J Q I,k B B M,k E R E,k E T L,k A I J,k F R A,k F R O,k G F R,k A F F,k A I Q,k I G J,k J F T,k E F S,k D R D,k E O K,k D K S,k B B B,k G M Q,k F T K,k D O E,k A L J]), ([N M O R,N K M Q,P D E F,N B E F],[k A A A,k A A B,k A A G,k A A O,k M E L,k M T A,k M T D,k E M K,k B D A,k D Q G,k J T J,k F R S,k E M A,k K M M]),
  ([P E F M,N K M Q,P M R S,P D E F],[k A A A,k A A B,k A A G,k A A O,k M E L,k M T A,k F S A,k E M K,k F R S,k J T T,k K M M,k E R Q]), ([P O R S,P A B I,P D E G,P E J K,N B E G,P M O R,P F M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k F I Q,k G E F,k D T B,k E G K,k A Q Q,k I O G,k B B M,k A O E,k G S M,k B D F,k I A T,k G O T,k D Q S]),
  ([P I K M,N B E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k M E L,k M T A,k M T B,k B K S,k E G K,k E M G,k E M I,k F A L,k J Q I,k A J Q,k B K R,k B B M,k B M A,k A J R,k B I L,k B D D,k B I S,k G J B,k G L K,k A I I,k G L A,k B I M,k D K J,k F A A,k F R A,k M T E,k M T F,k A I Q,k D Q G,k I G K,k J F S,k D R D,k D F M,k D K S,k M T G,k F A F,k G O J,k K M G,k D Q Q,k G E J,k I O A]), ([N E G K,P K O R,N B E G],[k A A A,k A A B,k A A G,k M E L,k M T A,k D Q Q,k D Q R,k E G K,k E M I,k J Q I,k B B M,k B D D,k G O J,k G O K,k F A F]),
  ([N E G I,P I O R,N K M R,N D F M,P E G K,N B E G],[k A A I,k D Q L,k D K S,k K I E,k I O A]), ([N O R S,N D E J,N B G I,N E F M,N E F Q,N K M R,N D F M,P E G K,N B E G,N A F M,P E K M],[k A A A,k A A B,k A A I,k A A J,k A A M,k M E L,k E E B,k E M I,k E S F,k F A F,k B O K,k M T K,k D A G,k A T F,k J K I,k J K Q,k J G A,k D F J,k D L M,k D S K,k I B A,k G S L]),
  ([N K M Q,P F K L,N B G I,N E F M,N B E G,P E J K,P D E F,P F M R,N I K M],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M T A,k E Q J,k E Q K,k E M I,k B B E,k B O L,k F A L,k B G D,k D A K,k J T O,k B B D,k D B F,k F I T,k G E J,k F S B,k G F S,k G G D,k I G A,k I G B,k I O G,k A T D,k B M I,k D L J,k E Q O,k J K M,k D T O,k M T J,k M T L,k G R D,k D T S,k J K O,k E R J,k J J B,k K G E,k D K S,k I O A]), ([P F M O,P D E F,N B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k M T A,k M T B,k M T D,k M T I,k E G K,k E M I,k E M K,k F A L,k F Q M,k J Q I,k B G A,k F R Q,k B B M,k A I J,k B E J,k F R A,k B E I,k A I Q,k A S R,k D R D,k D Q F,k M T M,k G G A,k G M A,k J K L,k D S K,k F S B,k I G G,k K A J,k K B I,k K B K,k E R Q,k K G B,k K D R,k E R L,k F S E,k K R O]),
  ([P D E F,N B E F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k M E L,k M K A,k M T A,k M T B,k M T I,k M T O,k E M I,k E M K,k F A L,k J Q I,k B K T,k D R T,k D M M,k D Q G,k J R L,k B E J,k K S M,k G E J,k A T B,k F R S,k B E I,k E Q J,k F S B,k F R K,k K A J,k D Q F,k E R Q,k K B K,k K D R,k E R L,k F S E,k K R O]), ([N D E F],[k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k M E L,k M K A,k M T A,k D K L,k D K Q,k F A L,k A F D,k J Q I,k G K D,k M T I,k G J M,k E Q J]),
  ([P E F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M T A,k M T R,k B K S,k E G K,k E M I,k E M K,k A A F,k A T B,k F A L,k J Q I,k F R S,k M T Q,k B K R,k B B M,k E T L,k F S B,k B E J,k F D D,k B I L,k F M G,k G F R,k K A J,k B E I,k J R L,k E R Q,k K M M,k F M E,k G B T,k G L A,k G M A,k L M Q,k E Q F,k E D M,k I E A,k D E M,k J F G,k G R D,k K D R,k E R L,k F M O,k K R O]), ([P E G I,P E F Q,N M Q S,N L O R,P M O R,N I M O],[k A A A,k A A B,k A A M,k M E L,k M T A,k M T R,k M T S,k D A A,k E M K,k J F K,k M T Q,k J F T,k B B E,k B O A,k B O E,k B B D,k E R L,k E R Q,k A S Q,k K R O,k J F G,k F M O,k K D R])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P E F Q,N L O R,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k M T A,k M T R,k B K S,k E G K,k E M K,k A A F,k G G A,k F A L,k J Q I,k M T Q,k B K R,k B B M,k E T L,k F S B,k B E J,k G B T,k B I L,k G M A,k B S I,k G F R,k K A J,k B E I,k G L A,k E B A,k E D M,k G L F,k E R Q,k E Q F,k I E A,k B M G,k M T T,k D E M,k D K S,k F D F,k A L J,k K D R,k F T D,k D M K,k D R D,k F F E,k G S Q]), ([N L O R,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k M T A,k O A A,k B K S,k E G K,k E M K,k A A F,k A Q Q,k B Q E,k G G A,k I T D,k F A F,k J Q I,k J K L,k B K R,k B B M,k E T L,k B Q B,k B E J,k G B T,k D R D,k J F K,k B I L,k G M A,k G F R,k B E I,k D K S,k G L A,k E D M,k E Q F,k F S L,k I E A,k G I A,k D E M,k K G B,k G S Q,k B O F,k E R L,k F F E,k E R Q,k K R O,k D M K,k F F O,k K D R]),
  ([P A D F,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k M E L,k M K A,k M T A,k O A B,k E M I,k I T D,k F A L,k J Q I,k F F L,k B E J,k K B K,k B E I,k D M K,k F F E]), ([N E G I,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k M K A,k M T A,k O A D,k E D D,k D K S,k J Q I,k B B O,k G B T,k G M A,k E B A,k E D M,k A L J,k I E A,k F T D,k D E M,k D R D,k G S Q]),
  ([P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k M E L,k M T A,k M T R,k O A B,k O A E,k E M I,k F A L,k J Q I,k M T Q,k J F K,k G B T,k J K L,k L O K,k F M M,k J F G,k K B K]), ([P E G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M T A,k M T R,k M T S,k O A F,k E E B,k E I R,k E M G,k E M J,k A Q Q,k F A L,k J F K,k J F T,k B F K,k A T F,k B S A,k B B E,k B M A,k B F L,k E R G,k A T S,k A S R,k B G E,k G E J,k J F G,k A O D,k I F L,k I E D,k M T M]),
  ([P L O R,N B E G,P F K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k M E L,k O A F,k O A G,k E M I,k E M K,k F A L,k D K S,k D Q L,k D Q M,k G R D,k K M G,k B S D,k G L T,k E S F,k G E J,k M T J,k B O J,k I O A,k K G M]), ([P M Q R,N B E G,P E J K,P F K L],[k A A A,k A A B,k A A I,k A A J,k A A O,k M E L,k M K A,k M T R,k M T S,k O A F,k O A G,k O A I,k B K S,k D A K,k B G E,k F A L,k A I T,k D K S,k F A F,k B K R,k G E J,k A I S,k D M M,k M T M,k M T G,k I F S,k D F M]),
  ([N D F M,N B E G,P E J K,P O R S,P I L M,P I K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k M K A,k O A G,k B K S,k D T B,k E G K,k A A F,k A F F,k I O G,k D M M,k I F S,k D K S,k B K R,k I F R,k B B M,k E T L,k A L J,k D F M,k D O E,k M T G,k G M Q,k E O K]), ([N M O R,P A B I,N B E G,P D F M,P I K M,N K M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k M E L,k M K A,k M T A,k M T S,k O A G,k B S K,k D T B,k E M K,k A A F,k J Q I,k E D B,k D K S,k E T L,k B E J,k K T S,k F F G,k G E D,k G S S,k K M R,k G D G,k E R Q,k E O K,k K I F,k I G L,k F S M]),
  ([P A B I,N B E G,P F K L,P E J K],[k A A A,k A A B,k A A G,k A A I,k A A O,k M E L,k M T A,k M T S,k O A F,k O A I,k O A J,k B K S,k E M G,k F A F,k B S T,k E Q J,k E O A,k B S R,k B M A,k E M Q,k O A K,k O A L,k G E F,k J G Q,k J G R,k J R L,k E M M,k D L J,k E R L,k K M O,k F T I,k G E L,k K Q I]), ([N F M O,P D F M,P E J K,P J K Q,N L O R],[k A A A,k A A B,k A A G,k A A I,k A A O,k M E L,k M T A,k M T S,k O A F,k B K S,k F A F,k J R L,k J G Q,k E O A,k E R L,k E M M,k J G R,k K M O,k D L J,k G E L,k F T I,k K Q I]),
  ([N B E G,P E J K,P F K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k M E L,k M K A,k M T A,k O A F,k O A G,k O A I,k O A J,k O A M,k B K S,k E M G,k E M K,k A A F,k J Q I,k D K S,k F A F,k B S T,k E Q J,k B K R,k E T L,k B S R,k B M A,k D F M,k E M Q,k O A K,k I G M,k O A O,k F S M,k G E D,k G E F,k B S K,k K I F,k K T S,k E R Q,k K M R]), ([P D F M,P E J K,P M R S,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M T A,k M T S,k O A F,k O A G,k B A E,k B K S,k D K G,k E G K,k E M I,k E M K,k A A F,k G G D,k F A L,k J Q I,k B K R,k B B M,k E T L,k G E J,k B I L,k B S R,k E L F,k E Q J,k K M G,k E M Q,k G A O,k F A F,k O A O,k D D S,k A O Q,k F F G,k G E D,k G E F,k A O O,k G S A,k B S K,k F B L,k K T S,k I I F,k I I L,k E T I,k K M R,k A T L,k D E T,k E O G,k J F O,k J L F,k J O D,k G M Q,k J E M,k E O K,k F B T,k I A G,k I K L]),
  ([P E J K,P F K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k M E L,k M K A,k M T A,k M T R,k O A F,k O A Q,k B K S,k D T B,k E G K,k E M I,k E M J,k A A F,k B B E,k B O L,k F A L,k F Q M,k B B M,k B S A,k E T L,k G R F,k J F L,k D A E,k E O E,k F A A,k O A R,k I F L,k I F R,k I G B,k I O G,k A T T,k D L J,k G M Q,k J J S,k E O K,k G Q D,k K M G,k D T S,k F A F,k J I E,k G O T]), ([P O R S,N J M O,N E J M,N B E I,N D G J,P G K M,N B D G,P K O R,P M O R,P F M O,P F K L],[k A A A,k A A B,k A A G,k A A J,k D R G,k D O B,k D O D,k F I Q,k O A S,k E G K,k E M I,k B I A,k A T M,k B B A,k B B M,k G R D,k B B R,k E F J,k G O K,k G M L,k D O J,k E R J,k I B B,k J G S,k G T D,k D E R])
]
private def rs35 : List (List Lit × List Cid) := [
  ([P B E G,N D F M,P F K L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M T A,k O A F,k O A S,k B K S,k E E B,k E G K,k E M G,k E M I,k E M J,k A A F,k A Q Q,k F A L,k D M M,k I G A,k B D A,k J Q I,k D R D,k B K R,k B B M,k I O J,k B S A,k E T L,k A O D,k G R F,k I F D,k I F M,k B D D,k I E M,k I E A,k I E B,k D A E,k A F M,k E D R,k E D M,k D Q T,k F A A,k B J L,k I O O,k G M Q,k G O A,k E F L,k J I Q,k J M J,k E Q O,k E R D,k G M F,k G M K,k D T O,k O A T,k E S F,k F A F,k J M G,k G O J,k K M G,k D E S,k D O I,k F I T,k G T D,k I B B]), ([N D F M,P F K L],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M E L,k M K A,k M T A,k O A F,k O A G,k O A S,k O B A,k A A F,k A Q Q,k F A L,k D M M,k D M O,k I G A,k D K S,k D L I,k D R D,k D E M,k O A I,k E T L,k A O D,k A G T,k A M A,k A J A,k A J E,k F A F,k B S J,k G S Q,k I F F,k B J J,k D Q Q,k I O A,k E L B,k E L F,k K G E,k F I Q,k B G D,k G A G,k G I E,k E R J,k I B E,k F F L,k M F L]),
  ([N F M O,P J K Q,P B E J,P D F M,P F J L],[k A A A,k A A B,k A A G,k A A J,k A A O,k M E L,k M K A,k M T A,k O A F,k O A G,k B K S,k E G K,k E M I,k E M K,k F A L,k J R L,k B K R,k B B M,k G E J,k B M D,k E R J,k B I L,k E Q J,k K M G,k E Q O,k F O L,k B O F,k E O A,k E R L,k O A O,k A F M,k E R Q,k G D F,k G M L,k K M M,k D O D,k F F J,k G E L,k G S Q,k D E M,k I E A,k E D M,k G F D,k G F E,k E F E,k K Q I]), ([P B E I,N M O R,N B D M],[k A A A,k A A B,k A A G,k A A J,k A A M,k M K A,k M T A,k E E B,k A A F,k J Q I,k I E B,k I I I,k E T L,k B E J,k E O K,k G D G]),
  ([N A B E,N B D Q,N M O R,P I L R,P B K M,N B E I,N E K L],[k A A G,k A A J,k D E R,k D F B,k A A F,k J O B,k A J O,k E T L,k I K L]), ([P F K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k M E L,k M K A,k M T A,k O A F,k O A G,k O A S,k O B B,k B E E,k B K S,k E M I,k E M J,k E M K,k A A F,k F A L,k J Q I,k D K S,k B B A,k D R D,k B K R,k B S A,k E T L,k G E J,k B A T,k B I L,k B S T,k E A A,k E A D,k E F T,k E Q J,k K M G,k B S R,k E T E,k G A O,k F A F,k E F G,k D D S,k O B D,k A O Q,k F F G,k G E D,k G E F,k A O O,k B S K,k F B L,k K T S,k O B E,k E T I,k K M R,k E R Q,k J T T,k K I F,k J E M,k F S M,k F B T,k B A B,k I K T,k O B F,k A K K,k G S A,k A J A,k D Q Q,k A K J,k B J J]),
  ([N M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k M E L,k M K A,k M T A,k M T S,k O A F,k O A G,k O B G,k E M K,k A A F,k D A K,k B D A,k J Q I,k E D B,k D K S,k D M K,k D A D,k E G E,k E R E,k E T L,k B S T,k E A A,k E B G,k E F T,k E Q J,k B D J,k F A A,k A S S,k G A R,k B S K,k A O J,k A S O,k D D S,k K T S,k A O Q,k F F G,k G E D,k A O O,k E T I,k K M R,k F B L,k E R Q,k O B E,k J T T,k K I F,k J E M,k F S M,k F B T,k B A B,k O B F,k D Q Q,k G S A]), ([],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k M E L,k M K A,k M T A,k O A F,k O B G,k O B I,k B K S,k E M I,k E M K,k A Q Q,k F A L,k J Q I,k B F K,k D M K,k B K R,k A Q O,k G D T,k B I L,k A O J,k E M Q,k G E J,k K M G,k F A F,k G E F,k J R K,k J R L,k O A O,k E Q O,k B O F,k E R L,k D R D,k E R Q,k O B D,k K M M,k D M G,k G E L,k G D B,k G D E,k E F E,k K Q I])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))) (.node (.node (.leaf rs13) (.leaf rs14)) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))))) (.node (.node (.node (.node (.leaf rs18) (.leaf rs19)) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.node (.leaf rs25) (.leaf rs26))))) (.node (.node (.node (.leaf rs27) (.leaf rs28)) (.node (.leaf rs29) (.leaf rs30))) (.node (.node (.leaf rs31) (.leaf rs32)) (.node (.leaf rs33) (.node (.leaf rs34) (.leaf rs35))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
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
  have he9 : EvalCl fn [N D J K] := ⟨N D J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he10 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p9⟩
  have he11 : EvalCl fn [N F M Q] := ⟨N F M Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 10 12 <;> first | rfl | exact absurd hv p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2.main
