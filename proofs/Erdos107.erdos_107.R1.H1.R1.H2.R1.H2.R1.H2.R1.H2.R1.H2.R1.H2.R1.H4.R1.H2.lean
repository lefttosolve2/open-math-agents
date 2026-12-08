import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2046 original clauses, 348
learned clauses, 10969 unit-propagation hints, max 90 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [N K M O,N F J M], [N K M O], [N F J K], [N R S T]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m3F A B D F, .m3T A B D F, .m3T A B D G, .m2F A B D J, .m3F A B D J, .m1T A B E F, .m2F A B E F,
  .m1T A B E G, .m3T A B E G, .m3F A B J K, .m1F A D E F, .m3F A D E F, .m1T A D F G, .m3F A D F I, .m3F A D F K,
  .m3F A D F O, .m3F A D J K, .m3F A D J O, .m3T A E F G, .m3T A E F I, .m3F A F J K, .m3F A F J O, .m3F A F K O,
  .m3F A K L M, .m3F A K M O, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G, .m3T B D E J, .m1T B D F G
]
private def sp1 : List (OrigSpec) := [
  .m2T B D F G, .m3T B D F G, .m1F B D F I, .m3F B D F I, .m3T B D F J, .m3F B D F O, .m1F B D G I, .m3F B D G I,
  .m1F B D G J, .m3F B D G J, .m3F B D G K, .m1F B D I J, .m1F B D J K, .m3F B D J K, .m1T B D K M, .m3F B D O R,
  .m1T B E F G, .m3T B E F G, .m2T B E G I, .m1F B E I J, .m3F B F G I, .m3T B F G L, .m3T B F G O, .m1F B F I J,
  .m3F B F I K, .m3T B F I O, .m2F B F J K, .m3T B F J M, .m3T B F J O, .m3T B G I L, .m3T B G J M, .m3T B G K M
]
private def sp2 : List (OrigSpec) := [
  .m3F B K M O, .m1F D E F G, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m2F D E F I, .m1F D E F J, .m2F D E F J,
  .m2T D E F J, .m1F D E F K, .m2F D E F K, .m3F D E F K, .m1F D E F L, .m2F D E F M, .m1F D E F O, .m2F D E F O,
  .m2F D E F T, .m1F D E G I, .m2F D E G I, .m3F D E G I, .m1F D E G J, .m1F D E G K, .m1F D E G L, .m1T D E G L,
  .m3F D E G L, .m1F D E G M, .m1F D E G O, .m1F D E I J, .m1F D E I K, .m1F D E I M, .m1F D E I O, .m1F D E J K
]
private def sp3 : List (OrigSpec) := [
  .m2F D E J K, .m2F D E J M, .m1F D E J O, .m2F D E J O, .m3F D E K T, .m2F D F G I, .m3F D F G I, .m3F D F G J,
  .m2F D F G K, .m2F D F G O, .m1F D F I J, .m2F D F I K, .m3F D F I K, .m3T D F I R, .m1F D F J K, .m1T D F J K,
  .m2F D F J K, .m3F D F J K, .m2F D F J M, .m3F D F J M, .m1T D F J O, .m2F D F J O, .m2T D F J O, .m3F D F J O,
  .m3T D F J O, .m1T D F J R, .m3T D F J R, .m3T D F J T, .m1F D F K O, .m1T D F K O, .m2F D F K O, .m2T D F K O
]
private def sp4 : List (OrigSpec) := [
  .m3F D F K O, .m3T D F K O, .m2F D F K R, .m3F D F K R, .m3T D F L O, .m3F D F M O, .m3F D F O R, .m1F D G I J,
  .m1F D G I M, .m2T D G J L, .m3T D G J L, .m3T D G L O, .m3T D G M O, .m1F D I J K, .m2T D I J K, .m2T D I J O,
  .m2T D J K L, .m3T D J K L, .m2F D J K O, .m2T D J K O, .m3F D J K O, .m1F D J K Q, .m3F D J M O, .m3F D K L M,
  .m1F D K M O, .m3F D K M O, .m3F D K M Q, .m3F D K O Q, .m3F D K O R, .m3F D K Q R, .m2F D K R S, .m3F D K R S
]
private def sp5 : List (OrigSpec) := [
  .m1F E F G I, .m2F E F G I, .m3F E F G I, .m2F E F G L, .m2T E F G L, .m3F E F G L, .m3T E F G L, .m1T E F G O,
  .m2F E F G O, .m1F E F I J, .m3T E F I L, .m1F E F I M, .m2F E F J K, .m3F E F J K, .m1T E F J L, .m3T E F J L,
  .m1T E F J M, .m3T E F J M, .m3T E F J O, .m1T E F K M, .m3F E F K R, .m1T E F L O, .m3T E F M O, .m2T E F M R,
  .m2T E F O Q, .m2F E F O R, .m2T E F O R, .m1F E G I J, .m1F E G I L, .m2T E G I L, .m3T E G I L, .m2T E G I M
]
private def sp6 : List (OrigSpec) := [
  .m3F E G I M, .m3T E G I M, .m2T E G I O, .m2T E G J L, .m1T E G J M, .m3T E G J M, .m1T E G K M, .m1T E G L O,
  .m3T E G L O, .m3T E G M O, .m1F E I J M, .m2T E I K L, .m1F E I L M, .m3T E I L M, .m2T E I L O, .m1T E I M O,
  .m3T E I M O, .m3T E I M Q, .m2T E J K L, .m1F E J K M, .m3T E J K M, .m2F E J K O, .m3F E J K O, .m1F E J L M,
  .m2T E J M Q, .m2T E J O R, .m3F E K L M, .m3F E K M O, .m3T E K M Q, .m2T E K O Q, .m3F E K O Q, .m2F E K R S
]
private def sp7 : List (OrigSpec) := [
  .m1T E L M O, .m1T E L O Q, .m3F E O Q R, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m3F F G I K, .m1F F G I L,
  .m2F F G I L, .m2T F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M, .m1F F G I O, .m1F F G I R,
  .m3T F G J L, .m1F F G J M, .m1F F G J O, .m1F F G L M, .m2F F G O R, .m2T F I J K, .m1F F I J L, .m2T F I J L,
  .m1F F I J M, .m2T F I J M, .m1F F I J O, .m2T F I J O, .m1F F I K M, .m2F F I K O, .m2F F I L O, .m1F F I M R
]
private def sp8 : List (OrigSpec) := [
  .m2F F I O R, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m2F F J K Q,
  .m3F F J K Q, .m2F F J K R, .m3F F J K R, .m2F F J K S, .m3F F J K S, .m2F F J K T, .m3F F J K T, .m1F F J L M,
  .m2F F J L M, .m3F F J L M, .m1F F J M O, .m1T F J M O, .m2F F J M O, .m3F F J M O, .m3F F J M R, .m2F F J M T,
  .m2F F J O R, .m3F F J O R, .m2F F J R S, .m3F F K L M, .m1F F K M O, .m2F F K M O, .m3F F K M O, .m2F F K M Q
]
private def sp9 : List (OrigSpec) := [
  .m3F F K M Q, .m3F F K O Q, .m1F F K O R, .m2F F K O R, .m3F F K O R, .m3T F K O R, .m2F F K O S, .m2F F K O T,
  .m3F F K Q R, .m3F F K R S, .m2F F L O Q, .m3F F L O Q, .m1F F L O R, .m2F F M O Q, .m3F F M O Q, .m2F F M O R,
  .m2T F M O R, .m3F F M O R, .m3T F M O R, .m3F F M Q R, .m3T F M R T, .m1F F O Q R, .m2F F O Q R, .m3F F O Q R,
  .m2F F O R S, .m2T F O R S, .m3F F O R S, .m3T F O R S, .m1F G I J L, .m2T G I J L, .m1F G I J M, .m3T G I J M
]
private def sp10 : List (OrigSpec) := [
  .m2F G I J O, .m2F G I J R, .m3F G I J R, .m2T G I K L, .m3T G I K L, .m3T G I K M, .m3T G I K O, .m1F G I L M,
  .m1T G I L M, .m2T G I L M, .m3F G I L M, .m3T G I L M, .m2T G I L O, .m3T G I L O, .m1T G I L Q, .m1T G I L R,
  .m1T G I M O, .m3T G I M O, .m1T G I M Q, .m2T G I M Q, .m3T G I M Q, .m3T G I M R, .m1T G I O Q, .m2T G I O Q,
  .m2T G I R S, .m3T G J K L, .m3F G J K M, .m2F G J K O, .m3F G J K O, .m3F G J K R, .m1F G J L M, .m2T G J O Q
]
private def sp11 : List (OrigSpec) := [
  .m3F G K L M, .m1T G K L Q, .m3T G L M O, .m3T G L O Q, .m3T G L Q R, .m2F G M O Q, .m3F G M O Q, .m2T G O R S,
  .m2T I J K L, .m3T I J K L, .m1T I J K M, .m2T I J K M, .m3T I J K M, .m1T I J K O, .m2F I J K O, .m2T I J K O,
  .m3T I J K O, .m1T I J K Q, .m2T I J K Q, .m3T I J K Q, .m3T I J K R, .m3T I J K T, .m2T I J L Q, .m2T I J M O,
  .m3T I J M O, .m1T I J M Q, .m2T I J M Q, .m3T I J M Q, .m2T I J R S, .m2F I K L O, .m1T I K M O, .m2F I K M O
]
private def sp12 : List (OrigSpec) := [
  .m3F I K M O, .m1T I K M Q, .m2T I K M Q, .m3T I K M Q, .m2T I K O Q, .m2T I L M O, .m3T I L M O, .m2F I L O Q,
  .m3F I L O Q, .m2F I M O Q, .m2T I M O Q, .m2F I M O R, .m3F I M O R, .m2F I M Q R, .m2T I M R S, .m3T I M R S,
  .m1F J K M O, .m2F J K M O, .m3F J K M O, .m1T J K M Q, .m1T J K M R, .m3T J K M R, .m1T J K M T, .m3F J K M T,
  .m3F J K O Q, .m1T J K O R, .m2F J K O R, .m2F J K O T, .m3F J K O T, .m2F J K Q R, .m1F J K Q T, .m2T J L M O
]
private def sp13 : List (OrigSpec) := [
  .m2T J M O Q, .m3T J M O Q, .m1F J M O R, .m2F J M O R, .m2T J M O R, .m3F J M O R, .m1F J M Q R, .m1T J M Q R,
  .m2F J M Q R, .m1F J O Q R, .m3F J O Q R, .m2F J O R S, .m3F J O R S, .m3F J Q R T, .m2F K L O Q, .m1F K M O Q,
  .m2F K M O Q, .m2T K M O Q, .m3F K M O Q, .m2F K M O R, .m3F K M O R, .m1F K M O T, .m2F K M Q R, .m3F K M Q R,
  .m2F K M Q S, .m2F K M R S, .m2F K M S T, .m1F K O Q R, .m2F K O Q T, .m2F K O R S, .m2T K O R S, .m3F K O R S
]
private def sp14 : List (OrigSpec) := [
  .m2F K O S T, .m3T K Q R T, .m2F K R S T, .m3F K R S T, .m1T L M O Q, .m2F L M O Q, .m2T L M O Q, .m3T L M O Q,
  .m2T L M R S, .m2F L O Q R, .m3F L O Q R, .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m3T M O Q R, .m2F M O R S,
  .m2F M R S T, .m1T O Q R S, .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m2F O R S T, .m1F Q R S T, .m3F Q R S T,
  .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D E O
]
private def sp15 : List (OrigSpec) := [
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F L, .k5 A B D F O, .k5 A B D G I, .k5 A B D G L,
  .k5 A B D G M, .k5 A B D I L, .k5 A B D I M, .k5 A B D J L, .k5 A B D J M, .k5 A B D K L, .k5 A B D K M, .k5 A B E F G,
  .k5 A B E F I, .k5 A B E G I, .k5 A B E G L, .k5 A B E G O, .k5 A B E I L, .k5 A B E I M, .k5 A B E I O, .k5 A B E J L,
  .k5 A B E L O, .k5 A B F G L, .k5 A B F G O, .k5 A B G I L, .k5 A B G I O, .k5 A D E F G, .k5 A D E F I, .k5 A D E F L
]
private def sp16 : List (OrigSpec) := [
  .k5 A D E G L, .k5 A D E I L, .k5 A D F G L, .k5 A D F I L, .k5 A D F J O, .k5 A D F K O, .k5 A D F L Q, .k5 A D G I L,
  .k5 A D G I O, .k5 A D G L O, .k5 A D I L Q, .k5 A E F G L, .k5 A E F I Q, .k5 A E F J L, .k5 A E F J O, .k5 A E G I L,
  .k5 A E G I O, .k5 A E I M Q, .k5 A E I O Q, .k5 A F G O Q, .k5 A G I L Q, .k5 A G I L S, .k5 A G I M O, .k5 A G I M Q,
  .k5 A G I O Q, .k5 A G J K L, .k5 A G J M Q, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L
]
private def sp17 : List (OrigSpec) := [
  .k5 B D E F O, .k5 B D E F R, .k5 B D E G I, .k5 B D E G J, .k5 B D E G L, .k5 B D E G M, .k5 B D E G O, .k5 B D E I L,
  .k5 B D E I O, .k5 B D E I Q, .k5 B D E J L, .k5 B D E J M, .k5 B D E J Q, .k5 B D E K L, .k5 B D E K M, .k5 B D E K O,
  .k5 B D E K S, .k5 B D E L O, .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q, .k5 B D E M R, .k5 B D E O Q, .k5 B D E O R,
  .k5 B D F G L, .k5 B D F G O, .k5 B D F I L, .k5 B D F I O, .k5 B D F I Q, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O
]
private def sp18 : List (OrigSpec) := [
  .k5 B D F J Q, .k5 B D F K L, .k5 B D F K M, .k5 B D F K O, .k5 B D F K R, .k5 B D F L Q, .k5 B D F O Q, .k5 B D F O R,
  .k5 B D F R S, .k5 B D G I L, .k5 B D G I M, .k5 B D G I R, .k5 B D G J L, .k5 B D G K L, .k5 B D G L O, .k5 B D G L Q,
  .k5 B D G M Q, .k5 B D G O Q, .k5 B D I J K, .k5 B D I K L, .k5 B D I L O, .k5 B D I L Q, .k5 B D I M Q, .k5 B D I O Q,
  .k5 B D J K L, .k5 B D J K O, .k5 B D J L O, .k5 B D J M Q, .k5 B D J O R, .k5 B D L O Q, .k5 B D M O Q, .k5 B E F G L
]
private def sp19 : List (OrigSpec) := [
  .k5 B E F J L, .k5 B E F J O, .k5 B E F L Q, .k5 B E G I L, .k5 B E G I M, .k5 B E G I O, .k5 B E G J L, .k5 B E G L Q,
  .k5 B E G L S, .k5 B E G O Q, .k5 B E I L O, .k5 B E I M O, .k5 B E I M Q, .k5 B E I M R, .k5 B E I O Q, .k5 B E J K L,
  .k5 B E J L O, .k5 B E J M Q, .k5 B E L M O, .k5 B E L O Q, .k5 B E L R S, .k5 B E M O Q, .k5 B F G L O, .k5 B F G L Q,
  .k5 B F G O Q, .k5 B F G R S, .k5 B F I L O, .k5 B F I L Q, .k5 B F I M O, .k5 B F I M Q, .k5 B F I O Q, .k5 B F L M O
]
private def sp20 : List (OrigSpec) := [
  .k5 B F L Q R, .k5 B F L Q S, .k5 B F M O Q, .k5 B F O R S, .k5 B G I J K, .k5 B G I K L, .k5 B G I K M, .k5 B G I L O,
  .k5 B G I L Q, .k5 B G I L R, .k5 B G I L S, .k5 B G I M O, .k5 B G I M Q, .k5 B G I M R, .k5 B G I O Q, .k5 B G I R S,
  .k5 B G J K L, .k5 B G J L Q, .k5 B G J M O, .k5 B G J M Q, .k5 B G J O Q, .k5 B G L O Q, .k5 B G L Q R, .k5 B G L Q S,
  .k5 B G L Q T, .k5 B G L R S, .k5 B G L S T, .k5 B G M O Q, .k5 B I J K L, .k5 B I J K M, .k5 B I J K O, .k5 B I L O Q
]
private def sp21 : List (OrigSpec) := [
  .k5 B I L R S, .k5 B J K M Q, .k5 B J K M R, .k5 B J M Q S, .k5 D E G I L, .k5 D E J K L, .k5 D F I J K, .k5 D F I L O,
  .k5 D F I O Q, .k5 D F J L O, .k5 D F J M O, .k5 D F J M Q, .k5 D F J O Q, .k5 D F J O R, .k5 D F K M Q, .k5 D F O R S,
  .k5 D G J K L, .k5 D G J L O, .k5 D G J M O, .k5 D G J M Q, .k5 D G L O Q, .k5 D I J K L, .k5 D I J K M, .k5 D I J K O,
  .k5 D I J K R, .k5 D I L M O, .k5 D I L O Q, .k5 D I M O Q, .k5 D J K O Q, .k5 E F G L Q, .k5 E F G M Q, .k5 E F G O Q
]
private def sp22 : List (OrigSpec) := [
  .k5 E F G R S, .k5 E F I J K, .k5 E F I L O, .k5 E F I L Q, .k5 E F I L S, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O Q,
  .k5 E F I R S, .k5 E F J L O, .k5 E F J L Q, .k5 E F J M O, .k5 E F J M Q, .k5 E F J O Q, .k5 E F J O R, .k5 E F L M O,
  .k5 E F L O Q, .k5 E F L Q S, .k5 E F L R S, .k5 E F M O Q, .k5 E F O R S, .k5 E G I J K, .k5 E G I K L, .k5 E G I K M,
  .k5 E G I K O, .k5 E G I K Q, .k5 E G I L O, .k5 E G I L Q, .k5 E G I L R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I O Q
]
private def sp23 : List (OrigSpec) := [
  .k5 E G I O R, .k5 E G I O S, .k5 E G I Q R, .k5 E G I Q S, .k5 E G I R S, .k5 E G J K L, .k5 E G J K Q, .k5 E G J L O,
  .k5 E G J M O, .k5 E G J M Q, .k5 E G J O Q, .k5 E G L M O, .k5 E G L O Q, .k5 E G L Q R, .k5 E G L R S, .k5 E G L S T,
  .k5 E G M O Q, .k5 E G O R S, .k5 E I J K L, .k5 E I J K M, .k5 E I J K R, .k5 E I J K T, .k5 E I K M Q, .k5 E I L M O,
  .k5 E I L O Q, .k5 E I L O S, .k5 E I L R S, .k5 E I M O Q, .k5 E I M O S, .k5 E I M Q S, .k5 E I M R S, .k5 E I O Q S
]
private def sp24 : List (OrigSpec) := [
  .k5 E I O R S, .k5 E I Q R S, .k5 E J K M Q, .k5 E J K M R, .k5 E J K O Q, .k5 E J L M O, .k5 E J L O Q, .k5 E J M O Q,
  .k5 E K M Q S, .k5 E L M O Q, .k5 E L M O R, .k5 E L M O S, .k5 E L O Q S, .k5 E L O R S, .k5 E L Q R S, .k5 E L Q S T,
  .k5 E O Q S T, .k5 F G L M O, .k5 F G L O Q, .k5 F G L R S, .k5 F G O R S, .k5 F I J K L, .k5 F I J K M, .k5 F I J K O,
  .k5 F I J K Q, .k5 F I J K R, .k5 F I J M O, .k5 F I L O Q, .k5 F I M O Q, .k5 F J M O Q, .k5 F J O R S, .k5 F L M O Q
]
private def sp25 : List (OrigSpec) := [
  .k5 F L O R S, .k5 F L Q R S, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K R, .k5 G I J K T, .k5 G I J O R,
  .k5 G I K Q S, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O Q, .k5 G I L Q S, .k5 G I L R S, .k5 G I M O Q, .k5 G I M O R,
  .k5 G I M Q S, .k5 G I M R S, .k5 G I O Q S, .k5 G I O R S, .k5 G I Q R S, .k5 G I Q R T, .k5 G I Q S T, .k5 G J K L O,
  .k5 G J K M Q, .k5 G J K O Q, .k5 G J K O R, .k5 G J K O S, .k5 G J K R S, .k5 G J L M O, .k5 G J L O Q, .k5 G J L R S
]
private def sp26 : List (OrigSpec) := [
  .k5 G J M O R, .k5 G J M Q S, .k5 G K Q R S, .k5 G L M O Q, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q S,
  .k5 G L M R S, .k5 G L O Q S, .k5 G L O R S, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G M O R S,
  .k5 G O Q S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L T, .k5 I J K M Q, .k5 I J K M R,
  .k5 I J K M S, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K R S, .k5 I J K R T
]
private def sp27 : List (OrigSpec) := [
  .k5 I J K S T, .k5 I J L M O, .k5 I J L O Q, .k5 I J M O Q, .k5 I J M O R, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S,
  .k5 I J O Q S, .k5 I J O R S, .k5 I J Q R S, .k5 I J Q S T, .k5 I K M Q S, .k5 I K M R S, .k5 I K O Q S, .k5 I K O R S,
  .k5 I K O S T, .k5 I K Q R S, .k5 I K Q S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M Q S, .k5 I L M R S, .k5 I L M S T,
  .k5 I L O Q S, .k5 I L O R S, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I M O Q R, .k5 I M O Q S, .k5 I M O R S
]
private def sp28 : List (OrigSpec) := [
  .k5 I M Q S T, .k5 I O Q S T, .k5 K M Q R S, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O S T, .k5 L M Q R S,
  .k5 L M Q R T, .k5 L M Q S T, .k5 L O Q S T, .k6 A B D F J K, .k6 A B D F K O, .k6 A B D F K Q, .k6 A B D F K R, .k6 A B D F K T,
  .k6 A B D F L M, .k6 A B D F M O, .k6 A B D F O Q, .k6 A B D F O R, .k6 A B D F O T, .k6 A B D F Q R, .k6 A B D F R S, .k6 A B D F R T,
  .k6 A B D G I J, .k6 A B D G J K, .k6 A B D G J R, .k6 A B D G L M, .k6 A B D J K O, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T
]
private def sp29 : List (OrigSpec) := [
  .k6 A B D J M O, .k6 A B D J O R, .k6 A B D J O T, .k6 A B D J Q R, .k6 A B D J R S, .k6 A B D K M O, .k6 A B D K R S, .k6 A B D K R T,
  .k6 A B D K S T, .k6 A B D O R S, .k6 A B D R S T, .k6 A B E F I J, .k6 A B E F J K, .k6 A B E F K O, .k6 A B E F K R, .k6 A B E F O R,
  .k6 A B E J K O, .k6 A B E J K R, .k6 A B E J K T, .k6 A B E J M O, .k6 A B F G I J, .k6 A B F I J R, .k6 A B F J K O, .k6 A B F J K R,
  .k6 A B F J K T, .k6 A B F O R S, .k6 A B F R S T, .k6 A B K M O R, .k6 A B K M Q R, .k6 A B K O Q R, .k6 A B K R S T, .k6 A B O R S T
]
private def sp30 : List (OrigSpec) := [
  .k6 A D E F J K, .k6 A D E F K O, .k6 A D E F K R, .k6 A D E F K T, .k6 A D E F M O, .k6 A D E F O R, .k6 A D E F O T, .k6 A D E F R S,
  .k6 A D E F R T, .k6 A D E G I J, .k6 A D E J K R, .k6 A D E J K T, .k6 A D E K O T, .k6 A D E R S T, .k6 A D F J K O, .k6 A D F J K R,
  .k6 A D F J K T, .k6 A D F K M O, .k6 A D F K O T, .k6 A D F K Q R, .k6 A D F K R T, .k6 A D F O Q R, .k6 A D F O R S, .k6 A D F R S T,
  .k6 A D I K M O, .k6 A D K M O R, .k6 A D K M Q R, .k6 A D K O Q R, .k6 A D K R S T, .k6 A D O R S T, .k6 A E F G I J, .k6 A E F J K R
]
private def sp31 : List (OrigSpec) := [
  .k6 A E K M O R, .k6 A E K O Q R, .k6 A E K R S T, .k6 A E O R S T, .k6 A F G I M R, .k6 A F J K M O, .k6 A F J K O R, .k6 A F J K O T,
  .k6 A F J K Q R, .k6 A F J K R S, .k6 A F J K R T, .k6 A F J M O R, .k6 A F J M Q R, .k6 A F J O S T, .k6 A F J R S T, .k6 A F K M O R,
  .k6 A F K M Q R, .k6 A F K O Q R, .k6 A F K R S T, .k6 A F O R S T, .k6 A G J K O T, .k6 A K M O Q R, .k6 A K M O Q S, .k6 A K M Q R T,
  .k6 A K O R S T, .k6 B D F G I J, .k6 B D F G I L, .k6 B D F J K O, .k6 B D F J K R, .k6 B D F J K T, .k6 B D F J M O, .k6 B D F K M O
]
private def sp32 : List (OrigSpec) := [
  .k6 B D F K O T, .k6 B D F K R S, .k6 B D F K R T, .k6 B D F K S T, .k6 B D F M O R, .k6 B D F O Q R, .k6 B D F O R S, .k6 B D F O S T,
  .k6 B D F R S T, .k6 B D G J M O, .k6 B D J K M O, .k6 B D J K O R, .k6 B D J K O T, .k6 B D J K R T, .k6 B D J L M R, .k6 B D J M O R,
  .k6 B D J M O T, .k6 B D J M Q R, .k6 B D K M O R, .k6 B D K M Q R, .k6 B D K O Q R, .k6 B D K R S T, .k6 B D O R S T, .k6 B E F J K O,
  .k6 B E F J K R, .k6 B E F J K T, .k6 B E F K O Q, .k6 B E F K R S, .k6 B E I J M O, .k6 B E I M O R, .k6 B E I M Q R, .k6 B E J K M O
]
private def sp33 : List (OrigSpec) := [
  .k6 B E J M O R, .k6 B F G I J Q, .k6 B F J K M O, .k6 B F J M O R, .k6 B F J M Q R, .k6 B F K M O R, .k6 B F K M Q R, .k6 B F O R S T,
  .k6 B K M O Q R, .k6 B K M O Q S, .k6 B K O Q R T, .k6 B K O R S T, .k6 D E F G I J, .k6 D E F J K O, .k6 D E F J K R, .k6 D E F J K S,
  .k6 D E F J K T, .k6 D E F J M O, .k6 D E F K M O, .k6 D E F K O Q, .k6 D E F K O T, .k6 D E F K R S, .k6 D E F K R T, .k6 D E F M O R,
  .k6 D E F M Q R, .k6 D E F R S T, .k6 D E G I J M, .k6 D E G I J O, .k6 D E G I J Q, .k6 D E G I J R, .k6 D E G I J S, .k6 D E G I J T
]
private def sp34 : List (OrigSpec) := [
  .k6 D E G I L M, .k6 D E G I M O, .k6 D E G J K O, .k6 D E G J K R, .k6 D E G J K T, .k6 D E G J M O, .k6 D E G J Q R, .k6 D E I J Q R,
  .k6 D E I J R T, .k6 D E I M O R, .k6 D E I M O T, .k6 D E I M Q R, .k6 D E I O Q R, .k6 D E J K M O, .k6 D E J K O R, .k6 D E J K O T,
  .k6 D E J K R T, .k6 D E J L M R, .k6 D E J M O R, .k6 D E J M O T, .k6 D E J M Q R, .k6 D E J O R S, .k6 D E K M O R, .k6 D E K M Q R,
  .k6 D E K O Q R, .k6 D E K Q R T, .k6 D E K R S T, .k6 D E L M Q R, .k6 D E L O Q R, .k6 D E M O Q R, .k6 D E O R S T, .k6 D F G I J M
]
private def sp35 : List (OrigSpec) := [
  .k6 D F G I J O, .k6 D F G I J R, .k6 D F G I L M, .k6 D F G I M O, .k6 D F G I M R, .k6 D F G I O R, .k6 D F G J K O, .k6 D F G J M O,
  .k6 D F G M O R, .k6 D F I M O R, .k6 D F I M O T, .k6 D F I M Q R, .k6 D F I M S T, .k6 D F I R S T, .k6 D F J K M O, .k6 D F J K O R,
  .k6 D F J K O S, .k6 D F J K O T, .k6 D F J K Q R, .k6 D F J K R S, .k6 D F J K R T, .k6 D F J K S T, .k6 D F J M O R, .k6 D F J M O T,
  .k6 D F J M Q R, .k6 D F J O Q R, .k6 D F J R S T, .k6 D F K M O R, .k6 D F K M Q R, .k6 D F K O Q R, .k6 D F K R S T, .k6 D F L M Q R
]
private def sp36 : List (OrigSpec) := [
  .k6 D F O Q R T, .k6 D F O R S T, .k6 D G I J O T, .k6 D G I K M O, .k6 D G I K O T, .k6 D G I K Q R, .k6 D G I K Q T, .k6 D G J K M O,
  .k6 D G J K O T, .k6 D G J M Q R, .k6 D G L M Q R, .k6 D I K M O R, .k6 D I O R S T, .k6 D J K M O R, .k6 D J K R S T, .k6 D J L O Q R,
  .k6 D J M O Q R, .k6 D J M Q R T, .k6 D J O R S T, .k6 D K M O Q R, .k6 D K M O Q S, .k6 D K M O R T, .k6 D K M Q R T, .k6 D K M R S T,
  .k6 D K O Q R T, .k6 D K O Q S T, .k6 D K O R S T, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I L M, .k6 E F G I O R, .k6 E F G J K R
]
private def sp37 : List (OrigSpec) := [
  .k6 E F G O Q R, .k6 E F I M O T, .k6 E F I M Q R, .k6 E F J K M O, .k6 E F J K O R, .k6 E F J K O T, .k6 E F J K R T, .k6 E F J M O R,
  .k6 E F J M O T, .k6 E F J M Q R, .k6 E F J R S T, .k6 E F K M O R, .k6 E F K M Q R, .k6 E F K O R S, .k6 E F K R S T, .k6 E F O Q S T,
  .k6 E F O R S T, .k6 E G I J M O, .k6 E G I J O R, .k6 E G I K M O, .k6 E G J K M O, .k6 E G J K O R, .k6 E G J K R T, .k6 E G J M O T,
  .k6 E G J M Q R, .k6 E G L O Q R, .k6 E G M Q R T, .k6 E I L O Q R, .k6 E I L Q R T, .k6 E I M Q R T, .k6 E J K R S T, .k6 E J M O Q R
]
private def sp38 : List (OrigSpec) := [
  .k6 E J M Q R T, .k6 E J O R S T, .k6 E K L O Q R, .k6 E K M O Q R, .k6 E K M Q R T, .k6 E K O R S T, .k6 F G I J M O, .k6 F G I J M R,
  .k6 F G I J O R, .k6 F G I J O T, .k6 F G I J Q R, .k6 F G I K M O, .k6 F G I K O R, .k6 F G I K O T, .k6 F G I K Q R, .k6 F G I K R T,
  .k6 F G I L M O, .k6 F G I L O Q, .k6 F G I L Q R, .k6 F G I M O Q, .k6 F G I M O R, .k6 F G I M O T, .k6 F G I M Q R, .k6 F G I O Q R,
  .k6 F G J K M O, .k6 F G J K O R, .k6 F G J K O T, .k6 F G J K R T, .k6 F G J M O R, .k6 F G J M O T, .k6 F G J M Q R, .k6 F G J O Q R
]
private def sp39 : List (OrigSpec) := [
  .k6 F G J Q R T, .k6 F G J R S T, .k6 F G K M O R, .k6 F G K M Q R, .k6 F G K R S T, .k6 F G L M Q R, .k6 F G L O Q R, .k6 F G M O Q R,
  .k6 F G O R S T, .k6 F I K O Q R, .k6 F I K R S T, .k6 F I L M Q R, .k6 F I L O Q R, .k6 F I L Q S T, .k6 F I L R S T, .k6 F I M O Q R,
  .k6 F I M Q R T, .k6 F I O Q S T, .k6 F I O R S T, .k6 F J K M O Q, .k6 F J K M O R, .k6 F J K M O T, .k6 F J K M Q R, .k6 F J K O Q R,
  .k6 F J K O R T, .k6 F J K O S T, .k6 F J K Q R T, .k6 F J K Q S T, .k6 F J K R S T, .k6 F J L M Q R, .k6 F J L O Q R, .k6 F J L R S T
]
private def sp40 : List (OrigSpec) := [
  .k6 F J M O Q R, .k6 F J M O Q S, .k6 F J M O R S, .k6 F J M O R T, .k6 F J M O S T, .k6 F J M Q R T, .k6 F J M Q S T, .k6 F J M R S T,
  .k6 F J O R S T, .k6 F K L O Q R, .k6 F K M O Q R, .k6 F K M Q R T, .k6 F K M Q S T, .k6 F K M R S T, .k6 F K O Q R T, .k6 F K O Q S T,
  .k6 F K O R S T, .k6 J M O Q R T, .k6 K L O Q R T, .k6 K L O R S T, .k6 K M O Q R T, .k6 K M O Q S T, .k6 K M O R S T, .k6 K M Q R S T,
  .k6 K O Q R S T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I D E B F, .j44 A I D E F G, .j44 A I D F B E, .j44 A J B D E G, .j44 A J B D E I
]
private def sp41 : List (OrigSpec) := [
  .j44 A J B D G I, .j44 A J B F D G, .j44 A J B F E G, .j44 A J D E B G, .j44 A J D E G I, .j44 A J D F B E, .j44 A J D F B G, .j44 A J D F E G,
  .j44 A J D G B E, .j44 A J E F B G, .j44 A J E F G I, .j35 A J D B E G, .j35 A J D B E I, .j35 A J F B D G, .j35 A J F B D I, .j35 A J F E G I,
  .j44 A K D E B G, .j35 A K B B D J, .j35 A K B D F J, .j35 A K B E F I, .j35 A K B E F J, .j35 A K D B E F, .j35 A K D B E G, .j35 A K D B E J,
  .j35 A K D B F I, .j35 A K D B F J, .j35 A K D D F J, .j35 A K D E F J, .j35 A K E B D J, .j35 A K E D F J, .j35 A K F B D G, .j35 A K F B D J
]
private def sp42 : List (OrigSpec) := [
  .j35 A K F D E J, .j35 A K F D G J, .j44 A L D F B E, .j44 A L D K B E, .j44 A L D K G I, .j44 A L F K B D, .j35 A L K B D I, .j44 A M B D E G,
  .j44 A M B F E G, .j44 A M B K D F, .j44 A M D E B G, .j44 A M D F B G, .j44 A M D F E G, .j44 A M D G B E, .j44 A M D K B G, .j44 A M E F B G,
  .j35 A M K B D F, .j35 A M K B D I, .j35 A M K B D J, .j35 A M K B E F, .j35 A M K B E I, .j35 A M K B E L, .j35 A M K D E F, .j35 A M K D E J,
  .j35 A M K D E L, .j35 A M K D F J, .j35 A M K D F L, .j35 A M K D J L, .j35 A M K E G I, .j35 A M K F G I, .j35 A M K F J L, .j35 A O B B D F
]
private def sp43 : List (OrigSpec) := [
  .j35 A O B D F K, .j35 A O D B E F, .j35 A O D B F K, .j35 A O D D J K, .j35 A O D E F K, .j35 A O D E G J, .j35 A O E D F K, .j35 A O F B D G,
  .j35 A O F B D J, .j35 A O F B D K, .j35 A O F D E K, .j35 A O F D G K, .j35 A O F D J K, .j35 A O F G J M, .j35 A O K B D F, .j35 A O K B D I,
  .j35 A O K B D J, .j35 A O K B F I, .j35 A O K D E F, .j35 A O K D E J, .j35 A O K D F J, .j35 A O K D I M, .j35 A O K F J M, .j44 B I D E F G,
  .j44 B I D F E G, .j44 B J D E G I, .j44 B J D F D G, .j44 B J D F E G, .j44 B J D F E I, .j44 B J D F G I, .j44 B J D G E I, .j44 B J E F G I
]
private def sp44 : List (OrigSpec) := [
  .j44 B J F G E I, .j35 B J D D F I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j35 B J F D G I, .j44 B K D E E F, .j44 B K D E F J,
  .j44 B K D E G I, .j44 B K D F E J, .j44 B K D F G J, .j35 B K D E F I, .j35 B K D E F J, .j35 B K F D G J, .j44 B L D F G I, .j44 B L D J E G,
  .j44 B L D J E I, .j44 B L D K E G, .j44 B M D E G I, .j44 B M D F E G, .j44 B M D F E I, .j44 B M D F G I, .j44 B M D F G L, .j44 B M D J E G,
  .j44 B M D J E I, .j44 B M D J E L, .j44 B M D J G I, .j44 B M D J G L, .j44 B M D K E F, .j44 B M D K E I, .j44 B M D K G I, .j44 B M E J G I
]
private def sp45 : List (OrigSpec) := [
  .j44 B M F J E I, .j44 B M F K E I, .j44 B M G J E I, .j44 B M G J I L, .j35 B M K D F J, .j35 B M K D F L, .j35 B M K D I L, .j35 B M K D J L,
  .j35 B M K E F I, .j35 B M K E F L, .j35 B M K F G I, .j44 B O D F I J, .j44 B O D F J K, .j44 B O D F J M, .j44 B O D J E I, .j35 B O D D J K,
  .j35 B O D E F K, .j35 B O D F J K, .j35 B O D G J K, .j35 B O F D G J, .j35 B O F D G K, .j35 B O F D J K, .j35 B O F D J M, .j35 B O F D K M,
  .j35 B O K D F J, .j35 B O K D I M, .j35 B O K D J M, .j35 B O K E F J, .j35 B O K F G M, .j35 B R D E I J, .j35 B R D E J K, .j35 B R D F G L
]
private def sp46 : List (OrigSpec) := [
  .j35 B R D F J K, .j35 B R D F M O, .j35 B R D K M Q, .j35 B R F D J K, .j35 B R F D M O, .j35 B R K D I O, .j35 B R K D J M, .j35 B R K D J O,
  .j35 B R K D M O, .j35 B R K F G O, .j35 B R O D J M, .j35 B R O E J M, .j35 D J E E G I, .j35 D J E F G I, .j35 D J F E F I, .j35 D J F E G I,
  .j35 D J F F G I, .j35 D K F E G J, .j44 D L F J E G, .j44 D L F J E I, .j44 D L F K E G, .j44 D L F K E I, .j44 D L G I E G, .j44 D L J K E G,
  .j35 D L J E F I, .j35 D L K E F I, .j35 D L K E G I, .j35 D L K F G I, .j44 D M F I E L, .j44 D M F J E I, .j44 D M F J E L, .j44 D M F J G I
]
private def sp47 : List (OrigSpec) := [
  .j44 D M F J G L, .j44 D M F K E G, .j44 D M F K E I, .j44 D M F K E L, .j44 D M F K G I, .j44 D M F K G J, .j44 D M F K G L, .j44 D M F K I L,
  .j44 D M G I E L, .j44 D M G J E I, .j44 D M G J E L, .j44 D M G K E I, .j44 D M G K E L, .j44 D M J K E G, .j44 D M J K E I, .j44 D M J K E L,
  .j44 D M J K G I, .j35 D M F E G L, .j35 D M F E I L, .j35 D M F F G I, .j35 D M F G I L, .j35 D M J E G I, .j35 D M J F I L, .j35 D M K E F I,
  .j35 D M K E F J, .j35 D M K E F L, .j35 D M K E G I, .j35 D M K E G L, .j35 D M K E I L, .j35 D M K E J L, .j35 D M K F G I, .j35 D M K F I L
]
private def sp48 : List (OrigSpec) := [
  .j35 D M K F J L, .j35 D M K G I L, .j44 D O F J E L, .j44 D O F J G I, .j44 D O F K E L, .j44 D O F K G I, .j44 D O F K I M, .j44 D O F L E G,
  .j44 D O F L E I, .j44 D O F M E I, .j44 D O F M E L, .j44 D O G J E L, .j44 D O I L E G, .j44 D O J K G I, .j44 D O J L F G, .j44 D O J M E F,
  .j44 D O J M E G, .j44 D O J M E L, .j44 D O J M F G, .j35 D O E F J K, .j35 D O F E F K, .j35 D O F E F M, .j35 D O F E G J, .j35 D O F E G K,
  .j35 D O F E I J, .j35 D O F E I K, .j35 D O F E I M, .j35 D O F E J K, .j35 D O F E J L, .j35 D O F E J M, .j35 D O F E K M, .j35 D O F E L M
]
private def sp49 : List (OrigSpec) := [
  .j35 D O F F J K, .j35 D O F F K M, .j35 D O F G I J, .j35 D O F G I K, .j35 D O F G I M, .j35 D O F G J K, .j35 D O F G J M, .j35 D O F I J M,
  .j35 D O F I K M, .j35 D O F J K M, .j35 D O I F J K, .j35 D O J E F M, .j35 D O J E I M, .j35 D O J F G I, .j35 D O J F I L, .j35 D O J F I M,
  .j35 D O K E F J, .j35 D O K E F L, .j35 D O K E G I, .j35 D O K E I M, .j35 D O K E J M, .j35 D O K F G I, .j35 D O K F G L, .j35 D O K F I M,
  .j35 D O K F J M, .j44 D Q F I E L, .j44 D Q F J E I, .j44 D Q F J G I, .j44 D Q F O E F, .j44 D Q F O E L, .j44 D Q F O G I, .j44 D Q F O I J
]
private def sp50 : List (OrigSpec) := [
  .j44 D Q G J E L, .j44 D Q G M E L, .j44 D Q I M E L, .j44 D Q I O E L, .j44 D Q I O F L, .j44 D Q J K E L, .j44 D Q J K G I, .j44 D Q J K G L,
  .j44 D Q J L E O, .j44 D Q J M E I, .j44 D Q J M E L, .j44 D Q J M G I, .j44 D Q J O E L, .j44 D Q K M E L, .j44 D Q M O E L, .j35 D Q F G I J,
  .j35 D Q J E G I, .j44 D R F M E F, .j44 D R F M G I, .j44 D R F M G L, .j44 D R F M G O, .j44 D R F M I L, .j44 D R F M I O, .j44 D R F O E F,
  .j44 D R F O E J, .j44 D R F O F K, .j44 D R F O G I, .j44 D R F O G L, .j44 D R F O I L, .j44 D R F O J K, .j44 D R G K I O, .j44 D R G K L O
]
private def sp51 : List (OrigSpec) := [
  .j44 D R G O I M, .j44 D R I M F O, .j44 D R J M E O, .j44 D R J M F O, .j44 D R J M G O, .j44 D R J O E J, .j44 D R J O E L, .j44 D R J O F G,
  .j44 D R J O F L, .j44 D R J O G I, .j44 D R J O G L, .j44 D R J O I L, .j44 D R J O J K, .j35 D R E F J K, .j35 D R E F M O, .j35 D R E K M O,
  .j35 D R F E F K, .j35 D R F E I J, .j35 D R F E I M, .j35 D R F E J K, .j35 D R F E M O, .j35 D R F G I J, .j35 D R F G I K, .j35 D R F G I M,
  .j35 D R F G I O, .j35 D R F G M O, .j35 D R F I M O, .j35 D R F I M Q, .j35 D R F J K O, .j35 D R F J M O, .j35 D R F J M Q, .j35 D R F K M Q
]
private def sp52 : List (OrigSpec) := [
  .j35 D R K E F L, .j35 D R K E F M, .j35 D R K E G I, .j35 D R K E I O, .j35 D R K E J O, .j35 D R K E L O, .j35 D R K E M O, .j35 D R K F I M,
  .j35 D R K F I O, .j35 D R K F J M, .j35 D R K F J O, .j35 D R K F K Q, .j35 D R K F L M, .j35 D R K F L O, .j35 D R K F M O, .j35 D R K G M O,
  .j35 D R K J L Q, .j35 D R K J M O, .j35 D R K J M Q, .j35 D R K J O Q, .j35 D R O E I M, .j35 D R O E J M, .j35 D R O E J Q, .j35 D R O F I M,
  .j35 D R O F J K, .j35 D R O F J M, .j35 D R O I K Q, .j35 D R O K M Q, .j44 D S F J I L, .j35 D S K E G I, .j35 D S R F J K, .j35 D S R F J Q
]
private def sp53 : List (OrigSpec) := [
  .j35 D S R J M Q, .j44 E L F J G I, .j44 E L F K G I, .j35 E L K F G I, .j44 E M F I G L, .j44 E M F J G I, .j44 E M F J G L, .j44 E M F J I L,
  .j44 E M F J J L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L, .j44 E M G I I L, .j44 E M G J I L, .j44 E M G K I L,
  .j44 E M G K J L, .j44 E M J K F L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M F G I L, .j35 E M J F G I, .j35 E M J F G L,
  .j35 E M K F G I, .j35 E M K F G L, .j35 E M K F I J, .j35 E M K F I L, .j35 E M K F J L, .j44 E O F J G I, .j44 E O F J G L, .j44 E O F K G L
]
private def sp54 : List (OrigSpec) := [
  .j44 E O F K I L, .j44 E O F K I M, .j44 E O F L G I, .j44 E O F M G I, .j44 E O F M G L, .j44 E O F M I L, .j44 E O I M F G, .j44 E O J L F G,
  .j44 E O J M F G, .j44 E O J M F L, .j44 E O J M G L, .j35 E O F J K M, .j35 E O J F G L, .j35 E O K F G I, .j35 E O K F G L, .j35 E O K F I M,
  .j44 E Q F J G L, .j44 E Q F J G O, .j44 E Q F M G L, .j44 E Q F O G L, .j44 E Q F O I L, .j44 E Q I M F L, .j44 E Q I M G L, .j44 E Q I O F L,
  .j44 E Q I O G L, .j44 E Q J K G I, .j44 E Q J K G O, .j44 E Q J L G O, .j44 E Q J M F L, .j44 E Q J M G I, .j44 E Q J M G L, .j44 E Q J O G L
]
private def sp55 : List (OrigSpec) := [
  .j44 E Q K M G L, .j44 E Q K O G L, .j44 E Q L M G O, .j44 E Q M O G I, .j44 E Q M O G L, .j35 E Q O G I L, .j44 E R F K I M, .j44 E R F K I O,
  .j44 E R F K L O, .j44 E R F M G L, .j44 E R F O I M, .j44 E R F O I Q, .j44 E R F O J Q, .j44 E R J O L Q, .j44 E R K O G I, .j44 E R L M F O,
  .j35 E R F G I K, .j35 E R F G I M, .j35 E R F G I O, .j35 E R F G M O, .j35 E R F I M O, .j35 E R F J K O, .j35 E R F J M O, .j35 E R F J M Q,
  .j35 E R F K M Q, .j35 E R K F I M, .j35 E R K F I O, .j35 E R K F M O, .j35 E R K F O Q, .j35 E R K G O Q, .j35 E R K I M O, .j35 E R K L O Q
]
private def sp56 : List (OrigSpec) := [
  .j35 E R K M O Q, .j35 E R O F G I, .j35 E R O F G L, .j35 E R O F I M, .j35 E R O F J K, .j35 E R O K M Q, .j44 E S G L L O, .j35 E S R F G L,
  .j35 E S R K M Q, .j35 E T F J Q R, .j35 E T K J Q R, .j35 F M J G I L, .j35 F M K G I J, .j35 F M K G I L, .j35 F M K G J L, .j44 F O I M G L,
  .j44 F O J M G I, .j44 F O J M G L, .j35 F O J G I M, .j35 F O J J K M, .j35 F O K G I J, .j35 F O K G I L, .j35 F O K G I M, .j35 F O K G J M,
  .j35 F O K J K M, .j35 F O M G I J, .j35 F O M G I L, .j35 F O M J K M, .j44 F Q I M G L, .j44 F Q J M G I, .j44 F Q J O G I, .j44 F Q J O G L
]
private def sp57 : List (OrigSpec) := [
  .j44 F Q K M J L, .j44 F Q K O G I, .j44 F Q K O G L, .j44 F Q M O G L, .j44 F Q M O J M, .j35 F Q K G I L, .j35 F Q O G I J, .j35 F Q O G I K,
  .j35 F Q O G I L, .j44 F R I M G O, .j44 F R J L I O, .j44 F R J M I O, .j44 F R J M O Q, .j44 F R J O G I, .j44 F R J O G L, .j44 F R J O I Q,
  .j44 F R J O J K, .j44 F R J O L Q, .j44 F R J O O Q, .j44 F R K O G L, .j44 F R K O I L, .j44 F R K O J K, .j35 F R K G I M, .j35 F R K G I O,
  .j35 F R K G J K, .j35 F R K G J M, .j35 F R K G J O, .j35 F R K G L O, .j35 F R K G M O, .j35 F R K G M Q, .j35 F R K G O Q, .j35 F R K I L Q
]
private def sp58 : List (OrigSpec) := [
  .j35 F R K I O Q, .j35 F R K J L M, .j35 F R K J L O, .j35 F R K J M O, .j35 F R K J M Q, .j35 F R K J O Q, .j35 F R K L O Q, .j35 F R K M O Q,
  .j35 F R O G I J, .j35 F R O G I K, .j35 F R O G I L, .j35 F R O G I M, .j35 F R O G I Q, .j35 F R O G J K, .j35 F R O G J M, .j35 F R O G L Q,
  .j35 F R O G O Q, .j35 F R O I L Q, .j35 F R O I M Q, .j35 F R O I O Q, .j35 F R O J K M, .j35 F R O J K O, .j35 F R O J K Q, .j35 F R O J M O,
  .j35 F R O J M Q, .j35 F R O K L Q, .j35 F R O K M Q, .j35 F R O K O Q, .j35 F R O M O Q, .j44 F S I R G I, .j44 F S L R I Q, .j44 F S M R I Q
]
private def sp59 : List (OrigSpec) := [
  .j44 F S O R G L, .j44 F S O R G O, .j35 F S K J M Q, .j35 F S O K O Q, .j35 F S R G I K, .j35 F S R G J K, .j35 F S R I L Q, .j35 F S R I M Q,
  .j35 F S R I O Q, .j35 F S R J K O, .j35 F S R J K Q, .j35 F S R J L M, .j35 F S R J L Q, .j35 F S R J M O, .j35 F S R J M Q, .j35 F S R K M Q,
  .j35 F S R K O Q, .j44 F T O R J K, .j44 F T Q R K L, .j35 F T K J K O, .j35 F T K J M O, .j35 F T K J Q R, .j35 F T K M O S, .j35 F T K M R S,
  .j35 F T K O Q S, .j35 F T K O R S, .j35 F T O J K M, .j35 F T O J K O, .j35 F T O J K R, .j35 F T O J M R, .j35 F T O J Q R, .j35 F T O M R S
]
private def sp60 : List (OrigSpec) := [
  .j35 F T R J K O, .j35 F T R J K Q, .j35 F T R J K R, .j35 F T R J K S, .j35 F T R J O S, .j35 F T R J Q S, .j35 F T R J R S, .j35 F T R K O Q,
  .j35 F T R O Q S, .j35 F T R O R S, .j44 G M J K I L, .j44 G O J K I M, .j44 G O L M I L, .j44 G Q J K I L, .j44 G Q J K L O, .j44 G Q J O I L,
  .j44 G R I O L Q, .j44 G R J K L O, .j44 G R J K M O, .j44 G R J K O Q, .j44 G R J O I L, .j44 G R J O L Q, .j44 G R L M O Q, .j35 G R K M O Q,
  .j44 G S I R L Q, .j44 G S J R M O, .j44 G S O R L Q, .j44 I O J K K M, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q K O L M
]
private def sp61 : List (OrigSpec) := [
  .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J M L Q, .j44 I R J O L Q,
  .j44 I R J O M Q, .j44 I R K M L Q, .j44 I R K O M Q, .j44 I R L M O Q, .j44 I R M O L Q, .j35 I R J K M O, .j35 I R J L O Q, .j35 I R J M O Q,
  .j35 I R K L M Q, .j35 I R K L O Q, .j44 I S J K L M, .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J K M Q, .j44 I S J K M R, .j44 I S J K O R,
  .j44 I S J O M Q, .j44 I S J Q L O, .j44 I S J R M Q, .j44 I S J R O Q, .j44 I S K O L R, .j44 I S K Q M O, .j44 I S K R M Q, .j44 I S K R O Q
]
private def sp62 : List (OrigSpec) := [
  .j44 I S M O L Q, .j44 I S M R L M, .j44 I S M R L Q, .j44 I T J K L S, .j44 I T J K M O, .j44 I T J K Q R, .j44 I T J K R S, .j44 I T K M Q R,
  .j44 I T K M R S, .j44 I T K O L Q, .j44 I T K O Q R, .j44 I T K O Q S, .j44 I T K O R S, .j44 I T K Q O S, .j44 I T K R Q S, .j44 I T K S O Q,
  .j44 I T M O Q R, .j44 I T M O Q S, .j44 I T M O R S, .j44 I T O R L S, .j35 I T J M Q R, .j35 I T J O R S, .j35 J R K L O Q, .j35 J R K M O Q,
  .j35 J R O K M O, .j35 J R O K M Q, .j44 J T Q R K M, .j44 J T Q R K O, .j35 J T K L R S, .j35 J T K M O R, .j35 J T K M Q R, .j35 J T K M R S
]
private def sp63 : List (OrigSpec) := [
  .j35 J T K O R S, .j35 J T R O Q S, .j35 K R O L M Q, .j35 K R O M O Q, .j35 K R Q L O Q, .j35 K R Q M O Q, .j44 K S M R L Q, .j35 K S R L O Q,
  .j35 K S R M O Q, .j44 K T M R Q S, .j44 K T Q R R S, .j44 K T Q S M O, .j35 K T O L Q R, .j35 K T O L R S, .j35 K T O M Q R, .j35 K T O M Q S,
  .j35 K T O M R S, .j35 K T O Q R S, .j35 K T Q M O S, .j35 K T R M Q R, .j35 K T R M Q S, .j35 K T R M R S, .j35 K T R O Q S, .j35 K T R O R S,
  .j44 L R M O O Q, .j44 L S M R O Q, .j44 L T M O Q R, .j44 L T M O Q S, .j44 L T M O R S, .j44 L T O R Q S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.leaf sp31)))))) (.node (.node (.node (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35))) (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))) (.node (.node (.leaf sp44) (.leaf sp45)) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55)))) (.node (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))) (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.leaf sp63))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N E F J,N F J M,P I M O,P M O T,N I M Q,P I L M,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k I O E,k I O D,k J R A,k D T S,k E D S,k F S B,k D E E,k D E A,k A O G,k D S M,k F G I,k D R D,k G R O,k D J K,k F J I,k E R Q,k F A L,k G D L,k G K F,k B T S]), ([P E F J,P I M O,N I M Q,P M O T,N E J M,P G L M,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A M,k J R A,k D M K,k E D S,k A O L,k F E Q,k A G I,k B S F,k D D J,k D D K,k A J Q,k I Q E,k F M R,k E M O,k D K L,k G L A,k A F E,k D A G,k E Q F]),
  ([P I M O,P D E K,N F K M,P G L M,P J M O,P M O T,N I M Q,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k J R A,k E D S,k F S B,k B B M,k D L K,k D S M,k B B L,k G K G,k F G T,k K A O,k K A M,k F K E,k G K L,k G R O,k B S G,k D E A,k E L O,k I O I,k A G I]), ([P E G I,N J M Q,P J M O,P M O T,P J K T,N G I L,N D F J,P D E F,P D E K,N D K M,P G I M,N A K M,N F K M],[k A A A,k A A B,k A A J,k A A M,k D O J,k I A I,k G I K,k I O G,k E D S,k J K A,k B S G,k D D T,k A G I,k A O K,k E Q T,k F Q E,k E L O,k D L T,k G K L,k D A J,k A B F,k G D T,k E O S,k F G T,k D J R]),
  ([P F J M,P J K T,N J K R,P M O T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E D G,k E G S,k A A F,k A A I,k B B M,k G A B,k A S T,k B A F,k G B S,k G D A,k A A E,k B B L,k B J K,k E I D,k B R A,k E F T,k E J T,k E I T,k E L E,k F K E,k F O F,k F S L,k F A E,k F M D,k F R A,k F T Q,k G B B,k G B J,k D D L,k D E M,k D T G,k J B L,k K A Q,k E A J,k E E M,k K A R,k A Q M,k D B O,k D I T,k D S J,k A Q L,k G K J,k J M S,k D E E,k E B M,k G S S,k E L O,k B S L,k G D M,k I G I,k F B Q]), ([P J K T,N J K R,P Q R T,P M O T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K A S,k E G S,k A A F,k A A I,k G A B,k B A R,k G B S,k G D A,k A A E,k E I D,k B R A,k E D L,k E F T,k E J T,k E L E,k J B J,k F M D,k F R A,k J O A,k D E M,k K A Q,k E A J,k E E M,k I A M,k I Q F,k D D J,k F E Q,k D R K,k I O B,k I O E,k F L R,k D I T,k D E E,k G S L,k G T M,k E R Q,k F A L,k G D G,k B S Q,k D A A,k E M O,k G M F]),
  ([N F K M,P A B G,P J M O,P E J M,P Q R T,N J M Q,P G I Q,P D E F,P F K T,P E G I,P G I M,P J L Q,P F J L],[k A A A,k A A B,k A A G,k A A J,k I O G,k J D Q,k E D B,k E D S,k A A I,k E Q T,k A S T,k F O R,k E J B,k J T M,k F F A,k J D E,k J D R,k D L T,k F M F,k G D T,k I F A]), ([N B D F,P E J K,P D E F,P Q R T,P J M O,P E J M,N J M Q,P G I Q,P E G I,P J L Q,N G I L,N D F J],[k A A A,k A A B,k A A J,k A A L,k A A O,k A E A,k D F L,k D F Q,k B J G,k E D S,k A A I,k B F L,k F O R,k G K L,k G K T,k A A E,k B K J,k E J B,k D A J,k A D K,k B K I,k E J I,k D G K,k B I A,k J K B,k J K M,k K B A,k G B J,k E I D,k F G L,k F L E,k I R J,k D L Q,k E R D,k G D T]),
  ([P J M O,P D E F,P Q R T,P E G I,P J L Q,N G I L,N D F J,P G L Q,N J K T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B K B,k E E D,k J R B,k A A F,k A A I,k F O R,k G R O,k G B R,k A A E,k A D L,k B S G,k D E B,k B R E,k E F A,k D G G,k E L E,k I F J,k F Q I,k J S A,k J S M,k B G S,k B K G,k I G J,k I S L,k E J I,k E M Q,k B O L,k J K B,k J K M,k D I F,k B M M,k I S G,k K B B,k E L O,k E M A,k G T A,k I E G,k G B J,k E I D]), ([N J M O,N M O Q],[k A A A,k A A L,k E I T,k B L R,k B J K,k B L S]),
  ([N D F O,P J K M,P E J M,P J M O],[k A A B,k A A J,k A A L,k I D L,k I E G,k A D M,k D I F]), ([P F K M,P E G I,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D T S,k E D S,k A A F,k A A I,k B A B,k B A R,k A Q J,k G B I,k A A E,k B A K,k B R E,k K B E,k E L E,k F O R,k F T Q,k G B B,k G B J,k B K G,k E I D,k E J I,k E T B,k F J M,k F M T,k F Q A,k G A B,k G E O,k G R O,k D D L,k D L Q,k K A I,k B S G,k D E A,k E G K,k E K I,k I R Q,k I S M,k J K M,k K B F,k E M A,k F K Q,k G K L,k I R T,k J E F,k E R D,k D A J,k A B F,k G D T,k E O T,k F G L,k D J O]),
  ([P J K M,N F K M],[k A A M,k B A S,k B A T]), ([P D E J,P E J K,P Q R T,P K O T,P E J M],[k A A A,k A A J,k A A L,k F G O,k A A I,k E I G,k G D A,k F M F,k K B E,k I F A]),
  ([P E J M,P E G I,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K B G,k B J G,k D Q B,k D T S,k E D B,k E D S,k E G S,k A A F,k A A I,k K B I,k A R I,k A S T,k J B K,k E I R,k G B S,k G D A,k A A E,k A S A,k E I D,k B R A,k E I T,k E J T,k E L E,k J B L,k F Q L,k F Q Q,k F R A,k J T M,k B K G,k D E M,k K B J,k E J I,k A I J,k D E I,k D E K,k G K G,k D E E,k I O K,k J B G,k J B I,k A F L,k D A J,k D L F,k D L K,k A J A,k B K D,k F Q K,k I Q F,k A G Q,k D M D,k D D J,k A G D,k F F A,k A K J,k K B D,k J D E,k B B L,k D L T,k E Q T,k G D T]), ([N J M Q,N D K O,P E G I,P Q R T,N J K R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K B K,k E E B,k A A F,k A A I,k I S L,k G D A,k A A E,k E B E,k E F A,k J R B,k K A T,k K A I,k E D R,k E G K,k I S K,k I S M,k D D O,k D E A,k F E Q,k G R O,k D R K,k I F F])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N E F J,N I M Q,P E G I,P J K T,N D K O,N M O Q,N F J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k I O B,k D T S,k E D S,k A A F,k E E M,k A O G,k E F T,k E J T,k D R D,k I O D,k I O E,k I F E,k D E A,k D E E,k G R O,k I E T,k E R Q,k F A L,k D J K,k G K F,k G D L,k B T S]), ([P E J K,P E G I,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B G,k K B K,k E D S,k E G S,k A A F,k A A I,k K B I,k A R T,k D E J,k G B S,k G D A,k A A E,k E I D,k E I E,k D E M,k B R A,k E F T,k A I Q,k E L E,k B Q D,k J T M,k J T T,k F I G,k F G O,k F G Q,k E I G,k J O A,k A S M,k F M F,k K B L,k G B B,k J S M,k E R J,k K A T,k K B M,k K A I,k F E Q,k E D R,k B S F,k D A L,k D A M,k D A O,k E M O,k I Q D,k I Q E,k I S B,k G L A,k E E M,k D A G,k I E T,k I R O,k G D J,k D K L]),
  ([P E G I,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B G,k K B K,k K B O,k E D S,k E G S,k A A F,k A A I,k K B I,k A O K,k G B S,k G D A,k A A E,k E A S,k E A T,k A O L,k B R A,k E B E,k E F T,k E L E,k I O I,k B Q D,k J T M,k D E A,k G A I,k F F O,k G R O,k I S G,k J S A,k F J R,k E F A,k E B A,k J R B,k F M F,k I F F,k K B M]), ([P D F J,N D J M,N E I L,P J K T,P B E G,N D K M,P Q R T,P K R T,P K O T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k E G S,k A A F,k A A I,k A J R,k E R Q,k F A L,k F J R,k F K A,k G B S,k G D A,k A A E,k A J Q,k E I G,k J O B,k B R A,k F K L,k F M F,k D S O,k E L E,k I F B,k J O A,k B S Q,k G D G,k D S M,k E M O,k D A A,k J D D,k G M F,k E A J]),
  ([P G I M,N F J M,P Q R T,N D F J,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k G S O,k E D B,k F R T,k J D D,k A A F,k A A I,k B A T,k A S T,k B R E,k E B G,k E J T,k G B M,k A A E,k E I D,k G S M,k J B J,k E I G,k E L E,k B S L,k D G G,k J T M,k E T E,k F S I,k G E L,k D O Q]), ([N F J M,P J K T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k B J G,k E D B,k E G S,k A A F,k A A I,k B A T,k B B M,k A M R,k B J F,k A S T,k E I R,k B R T,k G B S,k G D A,k A A E,k E I D,k B B L,k D D K,k D S D,k B B R,k B R S,k B R A,k E B G,k E J T,k E K T,k F E Q,k E L E,k J B J,k D R K,k I O E,k I O F,k F M D,k J T M,k J T T,k D I T,k F L R,k D E E,k D E I,k F R L,k F R O,k K B R,k D F L,k G S L,k G S M,k E A J,k B S L,k K B S,k E L O,k D S M,k J O A,k J O I,k E T I,k F G Q,k F S J,k G A K,k G A F,k D O Q,k J Q O,k E B A,k G E L,k D S O,k G B M,k D G G,k I B B]),
  ([N J K O,N D F J,P Q R T,P J K T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k K B T,k E D E,k E I G,k E I J,k E G S,k A A F,k A A I,k B B M,k D D S,k A S T,k B A F,k B R T,k F E I,k F M F,k G B M,k G B S,k G D A,k G D F,k B B L,k B R S,k A M G,k B D M,k B R A,k E F T,k E J T,k K B E,k E L E,k I A J,k J B L,k G A T,k J D E,k F T Q,k G B B,k A Q L,k D B O,k D I T,k E L B,k D S M,k D T G,k D E E,k B Q L,k J D D,k G K J,k G A K,k E A J,k K A S,k G S S,k J R Q,k E L O,k E A R,k G D M,k I G G,k G Q I]), ([P K O T,N A B D,P J K O,N J K Q,P Q R T,P F K O,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B M F,k K B Q,k F A Q,k E D F,k E G T,k A A F,k B S J,k B S L,k A A I,k A S T,k B O M,k F G O,k G D A,k A A E,k F S I,k B R A,k E B G,k D T B,k E L E,k G S T,k G B J,k E A S,k G A B,k K A I,k E B M,k E K I,k I G B,k J L L,k F B I,k D B O,k G D M]),
  ([N A B D,P J K O,P Q R T,N J K Q,P F K O,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K B Q,k B M F,k B S Q,k B J T,k E D F,k E G T,k A A F,k B S L,k A A I,k K D B,k A S T,k B O M,k A A E,k J T K,k B R A,k E J I,k E B M,k E K I,k E L E,k F S Q,k I G B,k J T M,k I F Q,k E I D,k F B I,k F L E,k D T B,k J L L,k G D M,k D B O]), ([N F O T,P D E I,N D F J,P Q R T,P J Q R,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k J K M,k B J G,k A A I,k J K I,k I F I,k B J F,k A A E,k D S D,k E A R,k F R J,k J R E]),
  ([N K O T,P A B D,N J K Q,P Q R T,N D F J,P J Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k B J T,k E D F,k E I L,k E G S,k E G T,k A A F,k A A I,k D D S,k B J S,k A S T,k J T R,k J T K,k G B S,k D S G,k E K I,k B R A,k F R J,k E L E,k J T M,k E A D,k E I D,k E T B,k F S F,k D O Q,k D T B,k J L L,k G E L,k D I T,k D G G,k G K J,k A G R,k K D E,k E M A,k I D G,k I E G,k J R I,k I G D,k D S S]), ([P J K M,P A B D,N J K Q,P G I M,P Q R T,P F O T,N D F J,N B D G,N E J K,N G J K],[k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k D T D,k A A F,k A A I,k G A B,k A A E,k K A I,k E K I,k J L L,k D G G,k D I T,k G K J,k E M A,k I E A,k I E G,k J R Q,k I G D,k D S S]),
  ([N D F J,P J K T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k K B T,k K D A,k B J G,k E D B,k E D S,k E G S,k A A F,k A A I,k B B M,k D D S,k B B D,k B L R,k B J F,k A S T,k B A F,k G R Q,k G B S,k G D A,k A A E,k B B L,k B B B,k F R D,k D S D,k B R A,k E J T,k F R J,k E L E,k F T Q,k B K G,k B K R,k D S M,k E J I,k E J R,k G A I,k K D D,k K D F,k B E E,k E T E,k F S I,k D O Q,k D T B,k A I A,k G E L,k F G O,k K D G,k E A S,k J L I,k G B J,k D B O,k D G G,k G E E,k G T A,k E R S]), ([P J K T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B T,k K D I,k E G S,k A A F,k A A I,k F J M,k G B S,k G D A,k A A E,k E I D,k B R A,k K B E,k E L E,k I F F,k J T M,k F M F,k F J R,k E I G]),
  ([P K M Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K B Q,k K D J,k E D B,k E D S,k E G S,k A A F,k A A I,k D D S,k B K B,k J R B,k A S T,k G B S,k G D A,k A A E,k D S S,k B R A,k E F T,k E J T,k K B E,k E A R,k E L E,k F R D,k F M D,k G B J,k J S A,k J S M,k J T M,k I A J,k J B L,k A R R,k B K G,k J D L,k B M K,k A Q L,k D B O,k D I T,k E J I,k E I G,k D E E,k F E I,k F M F,k G B M,k G S S,k I G G,k I F F,k J D E,k G Q I,k I F I,k D T G,k J K B,k G D M,k G K J,k E L O]), ([P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B Q,k K D J,k K D K,k B J G,k E D B,k E D S,k A A I,k B O O,k B O S,k E I D,k B J F,k A S T,k A A E,k E I G,k K B E,k B A T,k F J M,k J D F,k D S D,k E K S,k B M K,k F R D,k A J E,k F R J,k G B B,k B K T,k B K J,k E J R,k E J I,k G A I,k K D D,k K D F])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N J K Q,P A B F,P J K M,P I L Q,N I K M,N J O R,P G L Q,N A B D,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k I G E,k E D F,k A A F,k B S L,k J S F,k B S E,k B T E,k A S T,k I G B,k E L B,k F S F,k E B M,k D O Q,k J M B,k J O G,k G O T,k J I A,k E Q G]), ([P I L R,P G I L,P E G J,P D E G,P O R S,N J O R],[k A A G,k A A O,k J M A,k J G I,k I D D,k F K R]),
  ([P F O R,N A B D,N J O R,N E G I,N K M Q,N L R S,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k D S B,k E I D,k D T S,k A A F,k B S G,k B S I,k B S L,k B O S,k B S E,k A T A,k F J M,k G A A,k E J T,k F S F,k B S S,k E L B,k D T B,k F B D,k F E E,k A L B,k I D D,k I D F,k I E G,k G T S,k A L R,k E A I,k A L Q,k J M A,k B T L,k D S J,k G Q E,k J O E,k I G L,k E B M]), ([N G I L,N J K Q,P J K M,N K M R,N A B D,N E G I],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A Q M,k D B O,k D S J,k B J T,k D S B,k A A F,k B Q A,k F D S,k G A B,k J B T,k B J S,k A T A,k E L B,k K A K,k D S G,k F S F,k G B F,k D T M,k F R J,k D T B,k J O G,k G D M,k G D S,k B J A,k F B I,k K D M]),
  ([N A B D,N G J M,N J O R,N L R S,N E G I,P M Q R,N K M Q,P F M O,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K D Q,k B S Q,k E I D,k B J G,k E G T,k B S I,k A A I,k B S E,k J I A,k K B I,k B J F,k B F E,k F A O,k D S D,k J E E,k E J R,k J I D,k K D R,k J E F,k J G I,k E K I,k E A I,k J I G,k G S B]), ([N D F K,P M R S,P D G L,N L R S,P A B D,P D F O,P F M O,P D E G,N F K L],[k A A O,k D F R,k G S A,k E L R,k E M A,k D T M,k J K O,k I G T]),
  ([P D F K,N E G I,P E G J,N D F J,P B E J,P F K M],[k A A L,k E R R,k F A O,k G E B,k G K J,k B T R]), ([N B D F,P G I L,N K M Q,P D E G,P F M O,P B I L,N D F K,N D F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K D L,k D F R,k A E A,k E I D,k E G T,k E I B,k A A F,k B S E,k D I F,k G A A,k J J S,k I E G,k E L B,k F K R,k B F B,k J I G,k J E F,k E K I]),
  ([N F O R,P G L R,N D F K,N L R S,P A B D,P F M O,P D E G,N G J M,N I K M,P G I L,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k B I I,k E G T,k A T I,k A A I,k E T B,k J I A,k B S E,k D O Q,k B F E,k E J L,k G E L,k J E F,k E K I,k J G O,k J I G,k D G O,k I I J,k K D T]), ([P G I L,P A B D,N J O R,N K M Q,P D E G,N D F K,N L R S,P F M O,N G J M,N I K M,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k E I D,k A A F,k A A I,k B O S,k B S E,k B I I,k E T B,k G A A,k B O I,k E F T,k D O Q,k D T B,k E L B,k G E L,k K D O,k D M Q,k K E B,k E L R,k G T R,k D T M,k K E D,k E L T,k E T T,k I D D,k I E G,k J L O,k D I F,k E K I,k G J F,k J M B,k I J I,k D G O]),
  ([N D F O,P A B D,P D G I,N E G I,N K O T,P J K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B J G,k A A F,k I E G,k G A A,k J B T,k B J F,k D I F,k E L B,k D S D,k G B F,k I D T,k J R K,k D T A,k I I I,k I J G,k E T T,k G J F]), ([N E G I,N K M Q,N D F J,N K O T,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D S B,k E I D,k E I K,k B J G,k E I A,k A A F,k D D S,k A T A,k G R Q,k E T B,k G A A,k J B T,k J D J,k K B I,k B L R,k B J F,k J T L,k F S F,k E L B,k D S D,k D O Q,k D T B,k G B F,k F R J,k A I A,k F G B,k F G L,k K D S,k D J O,k G E L,k K E A,k K E E,k D B O,k D G G,k D I T,k G E E,k K E F,k G K J,k E S D,k E L R,k E M A,k J I A,k J K I,k E J L,k J R F,k J K O,k D T A,k I G S]),
  ([N I K M,N D F M,P E G L,N K M R,N B D I,P D E F,P I L R,P M Q R,N F O T],[k A A A,k A A J,k A A M,k A A O,k K D L,k E J L,k B J I,k E I E,k B S E,k J K O,k B A T,k B E T,k I G R,k I I B,k G B E,k A Q E,k D I B,k D F B,k J O D,k A G L,k E G K,k I R S]), ([P G L Q,N F O T,N I J M,P B E J,N B O R,P M Q R,P E G L,N J M Q,N E F M],[k A A O,k I S M,k I R S,k G R J,k B E T,k E J E,k J K O]),
  ([N M R S,P K Q S,N K M R,N G L Q,P F J M,N F O T,N I J M],[k A A A,k A A B,k E J E,k E G T,k J K L,k J T D,k J T G,k E G M]), ([P B D F,P I L R,N I J M,P M Q R,P E G L,P J K M,P A B D,P D F O,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k A E B,k E L S,k E L T,k E M A,k G I O,k E L R,k B J G,k D Q B,k E D S,k A A F,k A D J,k B A T,k E T B,k G A A,k B S E,k J G I,k J I A,k B J F,k J E D,k J I F,k G E M,k E L B,k A Q M,k B F T,k E J I,k D G T,k K E I,k E O G,k E Q O,k E S F,k F O T,k D L B,k G K G,k F G L,k I M D,k D J O,k A S F,k D F A,k A G L,k K E J,k B I R,k E G K,k E F S,k I M I,k E E F,k K E K,k G B E,k J K O,k J O D,k I I B,k D B I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N G I L,N D F K,P J K M,N L R S,P E G I,P F M O,N D F J,N I J M,P M Q R,P D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k E E L,k B J G,k D T S,k E D S,k E G T,k A A F,k A A I,k B L S,k B A T,k E T B,k F M T,k G A A,k B S E,k B J F,k A Q J,k G R O,k B L R,k G E O,k D D L,k E L B,k F Q A,k A D L,k B S G,k D E A,k F K R,k D L Q,k D G G,k K E L,k B F E,k J I A,k J I F,k D F R,k G K L,k J I G,k A F L,k D A J,k D L B,k E G K,k D M G,k A B F,k F K T,k I R T,k I S M,k E J L,k E O T,k D J O,k F G L,k G D T,k E R A,k E R D,k I T G,k J K O]), ([P G I L,N F O R,N E F K,P E G I,N E O Q],[k A A A,k A A B,k K D L,k I M S,k I T B,k E G T,k E K J,k J I G]),
  ([P D F O,P J K M,N I J M,P M Q R,N D F J,P F M O,N L R S,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B I,k D T S,k E D S,k A A F,k A A I,k F M T,k G A A,k A Q J,k G R O,k D D L,k E L B,k F Q A,k B S G,k D E A,k A G M,k F E S,k F K R,k D L Q,k F I M,k A S S,k K E O,k E E L,k K E M,k K E L,k E R R,k G K L,k G E D,k D A J]), ([N K M Q,N K O T,N D F J,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K E G,k E I D,k E I K,k D Q B,k E D S,k E I A,k A A F,k B O S,k B S E,k E T B,k F M T,k G A A,k J B T,k J D J,k B L R,k G R O,k J T L,k E B G,k E J T,k D D L,k E L B,k F O R,k A D L,k B S G,k D E A,k G B F,k K E Q,k G E M,k I D B,k I E G,k K B F,k I Q B,k D I F,k A S E,k D G G,k E E L,k A R S,k I D S,k D E L,k I D M,k I S Q,k E G K,k J O E,k D I B,k I I K,k I J J,k E T T,k G J F]),
  ([P E F R,P F O Q,P O Q S,N L M Q,P K M Q,P F K M,P D E F,P A D E,P A E F],[k E R E,k E R F,k J J O,k J L F,k E L G]), ([N D E G,P B D F,P K M Q,P M Q R,N I J Q,N G I L,P J K O,N D F O,P F O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D O A,k B J G,k D Q B,k E D S,k E G T,k A A F,k A D I,k A D J,k A D L,k B S G,k D E A,k A A I,k B B D,k G A D,k B F L,k B J F,k D G G,k A A R,k G A E,k B B B,k D G K,k A B E,k B O M,k B O Q,k I D A,k I E B,k B R A,k E F T,k E K T,k D L Q,k I O I,k I O T,k E T Q,k A S D,k I D J,k A D B,k A S B,k A I J,k G K G,k G E O,k D E E,k D A J,k D L B,k D L F,k A B F,k G D T,k I D T,k E O O,k I S A,k K E S,k J A B,k J A F,k E J O,k D E M,k E T T,k G J I]),
  ([N B D G,P A B G,N E I L,P J K O,N A F O,P B E G,N J K M,N M R S,P G I M,N D F R,N D F O,N G I L],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k K D L,k A A T,k B G J,k D G G,k D Q D,k E I D,k A A I,k B S E,k G T Q,k I E A,k I K E,k A L E,k G A E,k A M A,k G J K,k B K O,k E A M,k I E B,k A L S,k J M O,k D T B,k G J G,k E L E,k G E J,k I K O,k D A A,k G M L]), ([P B D G,N G O R,P D E I,N G K M,N M R S,P D I M,P A B D,N A F K,N A F O],[k G F M,k G J E,k G T J,k I I Q,k E A M]),
  ([P O R S,P A B D,P J K O,N G I L,N M R S,N D F O,P K M Q,P M Q R,N E G I,P B D F,P F O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A Q M,k D I T,k D S B,k D Q B,k D T S,k B A B,k B B D,k G A D,k E T T,k J L G,k A Q L,k A T A,k A T B,k B B B,k G B F,k A D D,k E M E,k D E E,k A T S,k F S T,k A D E,k G E M,k I K O,k I D F,k F T F,k J O F,k D I D,k D S M,k K F B,k D G G,k K F A,k G T Q,k D A J,k A M A,k G M M,k A L S,k G J G]), ([P Q S T,N F R T,P D G I,N E G I,P O Q S,N D F O,N K O T,N I K O],[k J L F,k J R J,k I F M,k D S T]),
  ([P D F R,P D G I,N E G I,N I K O,P K M Q,N D F O,N K O T,P A B D,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A M,k E M D,k E M E,k B J L,k E I K,k E G T,k A A F,k A A I,k B B D,k J J G,k G A E,k B B B,k E J Q,k B O M,k E J M,k A K Q,k J L A,k B R A,k K F E,k E L G,k J J O,k J Q F,k G T A,k D S M]), ([P A B D,N E G I,P K M Q,N D F O,N K O T,P B D F,N G I L,P M Q R,P F O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B Q E,k D S B,k E I K,k B J G,k A A F,k A A I,k G A D,k B Q D,k J T Q,k A T A,k B J F,k G A E,k K F D,k D S D,k E L B,k F R M,k B O T,k B L A,k E T D,k F R K,k F S G,k D S O,k J R K,k D O Q,k D T A,k G E L,k D G G,k K F F,k I K F,k I K K,k B L J,k G T Q,k B I B]),
  ([N B D J,N A B D,P J K O,N D F O,N G J L,P A E G],[k A A B,k B T J,k G D M,k A L G,k D T B,k A L I,k I E B]), ([P B D F,N D F O,P F O R,N K O T,N G I L,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E R,k E I K,k B J G,k E D S,k A A F,k A A I,k B Q E,k G A D,k B F L,k G A E,k J T Q,k B J K,k B O Q,k E J E,k E B G,k B O F,k F R I,k K E T,k G R O,k D B O,k K F G,k B S L,k K F I,k G T O,k F B J,k G Q B,k B O T,k F E E,k E L B]),
  ([N D F O,P F O R,P M Q R,N D F J,N G I L,N K O T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E R,k K F J,k E I K,k B J G,k E D S,k A A F,k A A I,k G A D,k D F L,k D F M,k D F O,k D G D,k B L R,k B F L,k B J F,k G K L,k G R Q,k E I R,k G A E,k B B B,k G A Q,k A F L,k D A J,k D L B,k D L F,k A D R,k G A L,k A K Q,k E F T,k E K T,k D G G,k D G K,k D F S,k I D T,k I E B,k F O K,k J R G,k D L Q,k D T B,k A O L,k D D M,k D M F,k G K J,k G E G,k D I T,k G R O,k D E A,k I O T,k I S R,k I D J,k G D T,k K E S,k J A B,k J A F,k E J O,k D E M,k E T T,k G J I]), ([N D E G,P F O R,P D F O,N D F J,N G I L,P J K O,P K O R,N J K M,P G L M],[k A A A,k A A B,k A A J,k A A M,k D Q D,k E D T,k B S G,k D D T,k D E A,k A A I,k F O A,k E L T,k F Q B,k I O T,k D D L,k G K L,k D L Q,k F G M,k D A J,k D L F,k A I J,k G D T,k G E D,k D E E,k E R B,k E S B,k I S A])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P F O R,N G I L,N D F J,P M Q R,N K O T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E R,k K F K,k E I K,k E D B,k E D S,k A A F,k A A I,k B Q E,k G A D,k F K R,k A S T,k G A E,k E L B,k B O Q,k B O T,k E B G,k E F T,k F S G,k K F L,k D T B,k G R O,k D B O,k D I T,k G K J,k E L T,k B S L,k G D M,k G T O,k F B J]), ([N A B D,N G I L,N K O T,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E R,k K F M,k E I K,k D Q B,k E D B,k E D S,k A A F,k B S G,k B S L,k B Q E,k G A D,k J I I,k B B D,k J I B,k A J I,k A S T,k G R O,k J T Q,k B J K,k B B B,k B O T,k D B O,k D S J,k E J E,k E B I,k E L B,k J G M,k G S K,k G S M,k G S T,k J G S,k J I F,k D S M,k D T G,k E F R,k J G J,k G D M,k G E E,k J T O,k J Q S,k G I Q,k E B O,k E Q O,k I G I,k G R I]),
  ([P B D F,N E G I,P M Q R,N L M Q,N F O R,N M R S,N F K M,P D E I,P A B D,P D F O,P F K O],[k A A A,k A A B,k A A G,k A A M,k A A O,k E M A,k E L K,k B J G,k G S S,k B J F,k E A M,k D S D,k B L L,k J G J,k J G G,k J G K,k D S M,k D S T,k J O A,k G A K,k J K K,k J Q M,k J R M,k E L G]), ([N E G I,P D F O,N F O R,P M Q R,N D F J,N L M Q,N M R S,N F K M,P A B D,N G J M,P F K O,N G I L],[k A A J,k A Q M,k D I T,k A Q L,k D E E,k K F Q,k D F M,k G K J,k J I F,k D T G]),
  ([N B D F,P E F K,P F K O,P J L R,P J M R,P O R S,P E G L,P D F O,N D F J,N F O R,N G I L,P M Q R,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k F O L,k A E A,k D F L,k D F M,k A Q M,k D F S,k B J G,k E D B,k E D S,k A O K,k E I I,k G A O,k J I F,k B A E,k A S T,k G K L,k G K T,k A T E,k J G M,k A F L,k D A J,k D L T,k D M G,k A B G,k G E D,k E O Q,k A B Q,k G J D,k D J R,k E S L,k E S T,k I M B,k J A S,k G D T,k D D J,k E Q R]), ([P D F O,P A B D,P F K O,P J L R,P J M R,P O R S,N D F J,N F O R,N G I L,P M Q R,N F K M,P G L M,N L M Q,N M R S],[k A A A,k A A B,k A A G,k A A J,k E D B,k E D S,k A S T,k J G M,k K F R,k G R O,k D E A,k I O I,k K F S,k A D I,k E L K,k G L D,k A G I]),
  ([N G I L,N K O T,N D F J,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E R,k K F M,k K F O,k E I K,k B J G,k D T S,k E D S,k E G R,k E I A,k A A F,k A A I,k B Q E,k G A D,k J I I,k B B D,k J I B,k B F L,k J T L,k E E G,k B F E,k J T Q,k B J K,k B B B,k B O T,k J S S,k E F O,k E J E,k E G A,k E L B,k G B F,k K F T,k A K Q,k D G D,k A D J,k I D A,k I O I,k I O J,k D E A,k D E E,k G R O,k G S S,k I D F,k E A M,k J O F,k J G J,k D S M]), ([N B D G,N D G J,P B E J,N E I L,P G K O,N A F O,N G K L],[k A A A,k A A B,k D G L,k D T S,k G J J,k G K M,k G E F,k D A A]),
  ([N K O T,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E R,k K G A,k E I K,k B J G,k D Q B,k E D B,k E G R,k A A F,k A A I,k B A B,k B Q E,k G A D,k B B D,k A S T,k E I R,k G A E,k A T B,k J T Q,k A T S,k B O Q,k F S T,k E B G,k E F T,k E J T,k B I Q,k B G E,k F M L,k J B L,k J L I,k F S D,k D D J,k B D Q,k E T Q,k J I I,k B I K,k F S G,k B D O,k A D B,k B I J,k B O T,k F F F,k E L B,k I Q B,k E T T,k F E E,k F K R,k F T F,k D D S,k I E B,k I D E,k I O O,k I O Q,k D E E,k D E I,k I D J,k D J O,k K G B,k G Q A,k G T K,k B S L,k G E M,k K F B,k D I D]), ([P O R S,P D E G,P G I L,P A B D,N D F K,N D F J,P M Q R,P J M O,P I L M,P F O R,P F K O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G D,k B J G,k E D B,k F R Q,k B D L,k B B A,k E T T,k G B Q,k B J F,k A S T,k G B F,k E I I,k B G A,k F S I,k F R J,k D D G,k J L I,k G J L,k G A B,k G A D,k K A K,k K E E]),
  ([N D F R,N E I L,N A D G,N B D J,P E I M,N M O Q,P M O R,P G M O,P D E M],[k K B E,k I K G,k I K A,k I K L,k D K B,k G M F,k G G L,k D A A]), ([P F K M,P A B D,N D F J,P G I L,P M Q R,P F O R,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K G D,k B J G,k D T S,k E D B,k E D S,k A A F,k A A I,k B D M,k I D R,k B J F,k A S T,k G R Q,k G B I,k B D L,k B G A,k E F T,k E J T,k E K T,k K B E,k F R L,k B G E,k F M L,k D D J,k I D B,k I Q B,k D D S,k K G E,k E J O,k E L B,k E T O,k F S A,k F S K,k G A A,k D Q J,k E A J,k B I M,k J L I,k F S G,k G R R,k E I G,k A R B,k D J D,k I O M,k J J Q,k D T Q,k D E E,k A I L,k G T G,k G T M,k G F R,k G F O,k K G F,k E M D,k E S E,k G K K,k G D G,k D A A]),
  ([P J M O,P A B D,N D F J,P M Q R,N F K M,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B I,k B J G,k E D B,k A T I,k J B L,k A A F,k A A I,k E I D,k A S T,k B L D,k E A E,k E I R,k E J T,k F Q O,k G A Q,k J S E,k D E J,k B B R,k G A K,k A G E,k G R T,k J T F,k I M R,k D E F,k E K F,k D D S,k F T D,k G R S,k A R F,k D T J,k A Q S,k F T B,k G S Q,k F S E,k E K B,k D G M,k E K R,k K A A,k E T I,k F S J,k G E L,k D O Q]), ([P G L O,N G J K,N I L O,P L O R,P M O Q,P F G L],[k A A J,k A A L,k A A M,k A A O,k J L R,k A A I,k G A K,k F T D,k J T F,k E K F]),
  ([N G J K,N I O Q,P K M Q,P M Q S,P M O Q,N D F J,P A B D,N D G L,N E G L,N I L O,P L O R,P F G L],[k A A B,k A A G,k A A J,k A A L,k A A M,k K G J,k B I G,k D O Q,k E F E,k A A F,k A A I,k D G M,k D Q A,k E F L,k F A B,k G E L,k G I M,k D O G,k J S D,k E T G,k E T I,k J T E,k K A A,k E K R]), ([P J K R,N I O Q,P K M Q,P M Q S,P M O Q,P G J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E D B,k G A K,k A S T,k J T F,k F S J,k E K R,k K A A])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D F K,P D E G,P F G L,N F K M,N J M O,P A B D,N D F J,N I L M,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D O M,k G S R,k K B E,k D O I,k B J G,k E D B,k E G R,k A A F,k A A I,k B A B,k B R J,k A S T,k B D J,k B L D,k E A E,k E I R,k A T B,k G D D,k A T R,k G S A,k G S B,k J B M,k E K G,k F T E,k D T J,k D E F,k A R G,k F T B,k G T D,k A Q S,k E K B,k F S E,k K G K,k G R R,k K G L,k D T E,k D T F,k E I M,k J S D,k G T B,k F T A,k D Q A,k D G K,k J F J,k E T S,k G F M,k G G B,k I I O,k D I L]), ([N D G J,N G L O,N J K R,N G J L],[k A A J,k A L I,k D O R,k A A I,k D Q A,k J S D]),
  ([N L O Q,N F K R,N D F J,P L O R,P D E G,N G L O],[k A A A,k A A B,k D T K,k B J G,k G R S,k E I S,k J F S]), ([N E G O,P M R S,P D G O,P A B D,P D F K,N A K M,P E G J,N D F J,N O R S,N G O Q],[k A A O,k D T R,k D J G,k G K J,k E L O,k G G Q,k J K E,k I I A]),
  ([N J K R,P G J K,P F L M,P A B D,P D E G,P D F K,N I L M,N G J L,N D F J,P F G L,N E F I],[k A A A,k A A G,k A A J,k A A L,k A A O,k D Q F,k E E B,k E I M,k A A F,k A A I,k A J I,k G R O,k F K M,k B L D,k E F L,k E J T,k E K A,k J O B,k F A B,k F L T,k G D D,k D O F,k E K G,k A T M,k J F J,k J F M,k K G O,k K G Q,k A I A,k E M G,k J G D,k J S D,k I A L,k D G R,k D O G,k D T E,k D J Q,k J F R,k E K D,k K G R,k I B E,k E L Q,k G I I,k G K J,k G E B,k B T R]), ([P G J K,P D F K,N G J L,P A B D,N D F J,P D E G,P F L M,N I L M,P F G L,N E F I],[k A A G,k A A J,k A A L,k A A O,k A J O,k A T Q,k K G S,k A A F,k A A I,k F F T,k F L M,k J F F,k B L D,k E J T,k D T E,k E L M,k J T F,k D F L,k E K F,k G A M]),
  ([P J K R,P L O Q,P D F K,N D F J,N E J L,N I L M,N E G I,P K M Q,P M Q R,P E G J,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E G S,k A A F,k A A I,k B B I,k G A K,k E B B,k B B G,k J T E,k E L M,k D F L,k G K J,k G A L,k G A M,k B T R,k D J B,k E K B,k D J Q,k F S E,k G E B,k E K R,k E S A,k K A A]), ([P L O Q,P D E G,P F L M,P A B D,N D F J,P D F K,N I L M,N G J K,P K M Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B I G,k D O Q,k D T B,k E D S,k A A F,k A A I,k A I A,k G R O,k E F L,k E J T,k E K A,k F A B,k F L T,k G D D,k I A L,k K I A,k E F K,k J L T,k J S D,k F K M,k D J Q,k D O G,k J G D,k G I M,k J F R,k G E L,k E K D,k D G R,k K G R,k I B E,k E L Q,k G I I,k G K J,k G E B,k B T R]),
  ([P D E G,P A B D,N D F J,N I L M,P M Q R,P F G L,N E F I,N F K M,N J M O],[k A A A,k A A B,k A A G,k A A L,k A A O,k K B I,k D O I,k K B E,k K G M,k D Q R,k B J G,k A A F,k E I D,k B R J,k A S T,k B L D,k E I R,k G D D,k B B Q,k J B M,k E K G,k K G T,k K G J,k K I B,k E G G,k K G Q,k J T F,k F K M]), ([P F K R,N G J L,P E G O,P F J L,N I L Q,N I L M,P D E F,P K M Q,P M Q S,P K M S,N D F J,P E F K,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A G J,k A Q A,k E Q S,k F F B,k F F D,k E D S,k A A F,k A A I,k A G I,k F F G,k B Q G,k K A A,k E F L,k E J T,k E L M,k E K D,k E K K,k J T F,k G K L,k J J K,k E G Q,k E K R,k D L R,k I S J,k F S E,k F G R,k D A K,k G D T]),
  ([P A B D,P G I L,P M Q R,N D F J,P F O R,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K G G,k B J G,k E D B,k E D S,k E G R,k A T I,k A A F,k A A I,k J B L,k K B I,k K G I,k A S T,k B D J,k E I R,k B L D,k D Q G,k E J T,k E K A,k E I D,k E I F,k D O I,k J B M,k F A B,k F L T,k F Q T,k G D D,k B B Q,k A D F,k A S I,k D E M,k E K G,k G G D,k I M T,k B R G,k D D J,k F R S,k G R M,k I A F,k I A G,k K I D,k D D S,k D E D,k I M R,k I M S,k G A L,k A G I,k E K B,k K I E,k J F R,k J F S,k E K D,k J O J,k E F M,k D I E,k J G D,k I Q S,k D L M,k E E T,k G K L,k E L O,k G G Q,k J K E,k I I D]), ([N F K R,P D E I,N D F J,P D E G,P B D F,P D E J,P G I L,N D F O,P F O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A G E,k B D S,k B J G,k E D S,k A T I,k A A F,k A A I,k A K O,k B D M,k J D B,k G R O,k E I R,k A M G,k J B L,k I A L,k E A E,k E J T,k E K A,k A O M,k G R T,k F E F,k G D D,k D R O,k J F R,k E K G,k G O B,k J O J,k J F J,k D S O,k K G Q,k J F E,k J G D,k E A Q,k I B F]),
  ([P M O Q,P L O Q,N A B D,P M Q R,P F K R,N D F J,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B S S,k B J G,k E D B,k E D S,k E G S,k A A F,k B S G,k B S I,k B S O,k A A I,k B O S,k F T T,k A S T,k E I R,k G R O,k B R I,k G B G,k G B I,k E I F,k B R G,k J B L,k J B M,k F R S,k E A E,k G R T,k G S B,k G A L,k G A M,k A K T,k F A R,k F A S,k E K B,k D T E,k F B F,k B Q G,k J T E,k K A A,k E K D,k E B Q,k E K K,k E K R,k J J K,k F S E,k I G F,k D B Q,k F B M,k G D M]), ([P K M Q,P J M O,P D E L,P E L M,P B D G,P K O T,P G I L,P I L M,P M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E D B,k F R Q,k J B L,k G A D,k A S T,k B D M,k F E D,k J L I,k F S I,k G L L,k E I I,k G T I,k G B Q,k F S K,k E L B]),
  ([N M O Q,P G I L,P M Q R,N A B D,N D F O,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B E,k B T B,k K G D,k E D B,k E D S,k A A F,k B S G,k B S J,k B S L,k F A I,k A S T,k E B G,k E J T,k G R O,k A G E,k I D L,k G S M,k A O Q,k B D B,k D R T,k A L B,k I A A,k B T D,k K I J,k E I D,k F S F,k G A A,k G A B,k D O Q,k E L B,k K A K,k F B G,k G B F,k K D S]), ([P G I L,N D F O,P M Q R,N D F J,P F O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k K I F,k E G R,k A A F,k A A I,k B S G,k B S I,k B S J,k B S S,k K I K,k K I G,k G B I,k K I I,k B D J,k J B L,k B L D,k E A E,k E K F,k G S B,k J T F,k F A R])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P J M O,N E M O,P M O Q,N L O Q,P D E L,N D F J],[k A A J,k A A L,k A A M,k A A O,k A A I,k G A Q,k J S E,k G S M,k G A K,k A S Q,k J T F,k E B K]), ([N O Q S,P F K R,P A E G,N J M O,P M Q R,P K M Q,N A B D,P B D F,N F K M,N E M O,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k K B I,k E B K,k E L I,k E D B,k B S L,k A A I,k B L R,k B J K,k A S Q,k A S T,k I B R,k B J Q,k G S T,k E J F,k F A S,k F S O,k K A A,k I B J,k E J D,k F B R,k F L G,k G D M,k D T F]),
  ([P F K R,P A E G,P M O Q,P I L O,N J M O,P M Q R,N A B D,P B D F,N L O Q],[k A A A,k A A J,k A A L,k A A M,k A A O,k B R J,k B S L,k B S M,k A A I,k B O S,k G D D,k F I L,k G B I,k K I O,k J T F,k F A R,k G A K,k G S T,k J M R,k A S Q,k E B L]), ([P K R S,N A B D,N B K M,P J O R,P A E G,N D F J,N F K R,N F M O,N O R S,P I L Q,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D L,k E D B,k B S L,k A A I,k G A K,k B S E,k A S T,k J M R,k J M S,k J F I,k E B L,k E B M,k I A S,k I B I,k J G B,k D T I,k I G K,k G D M,k G E E,k G R E,k G G G,k E Q M]),
  ([N A B D,P M O Q,N D F J,P M Q R,N L O Q,N G I L],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k B S S,k B R J,k E E J,k E D S,k B S G,k B S L,k B S M,k A A I,k F T T,k G D D,k G R O,k F E F,k F I L,k B J K,k D B O,k D S J,k K I M,k B K F,k K I Q,k E J G,k J G E,k K I R,k E I M,k B B G,k B B I]), ([P J K R,N F K R],[k A A M,k B B G,k B B I]),
  ([N B D F,N F M O,N A K M,P J O R,N J M O,N G I L,N D F J,N F K R,N E K M,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A O,k D F L,k D F O,k D G A,k K I T,k B J G,k E D B,k E D S,k A A F,k A A I,k E I M,k B A E,k A S T,k G K L,k E E G,k J G B,k J O B,k J F I,k A F L,k D A J,k D L F,k I Q J,k D L M,k D M A,k D T I,k J F O,k D D K,k G E D,k G K J,k D M D,k A B O,k D I T,k E S K,k G R O,k I Q T,k D E A,k G I D,k I S O,k G D T,k I L A]), ([N F K R,N O R S,N D F J,P I L O,P A B D,N G I L,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K I T,k E D S,k A A I,k E I M,k J M R,k F A B,k F Q T,k G B I,k J G E,k J O B,k J S E,k E G I,k D E M,k J D G,k F I I,k E J G,k J A Q,k K J A,k D E T,k G G Q,k A G L,k I R A,k I R B,k D E A,k D E E,k G R O,k I B G,k D S O,k E A Q,k J F E]),
  ([P K R S,P A B D,N G I L,N D F J,P M O Q,P I L O,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D Q B,k E D S,k A A F,k A A I,k B A B,k G A K,k G D D,k B L D,k F Q T,k G B I,k A T B,k J M R,k J M T,k J O B,k K J B,k D E M,k F T A,k E G I,k E T S,k F K M,k F O M,k F I I,k B I S,k A D B,k I O J,k J A Q,k I O I,k G E M,k D E E,k D E A,k D I E,k G S S,k G R O,k A R O,k D S L,k E A Q,k G T A,k I I M,k D G G,k G F M]), ([N E G J,N J M O,P K M Q,P Q S T,P M Q R,P J K R,N I J M],[k A A B,k A A G,k D T F,k E D I,k D T B,k A S T,k F S J,k F S M,k K A A,k E J D]),
  ([N B D F,P J M Q,P B G J,P G L O,N J M O,P Q S T,P F K R,P D E F,P K Q R,N F K M,N D F J,N G I L,N I M O,P E G J],[k A A A,k A A B,k A A J,k B M R,k G K J,k E D S,k A A I,k D I T,k G K L,k B R L,k G R O,k D A J,k D L J,k B R K,k D E A,k I O G,k I R I,k E Q S,k F I A,k G D T]), ([P J M Q,N I M O,N D F J,N F K M,P D E K,P A B D,P F K R,P G L O,N J M O,P Q S T,P K Q R,N G I L,P E G J,P M Q R],[k A A A,k A A B,k A A G,k A A J,k D O I,k F Q F,k E D S,k A A F,k E T K,k F O G,k D L S,k D O S,k B I S,k D D L,k G E L,k K J F,k D G G,k E L M,k A G I,k G T A,k I O I,k D S L,k D E A,k G R O]),
  ([N J M O,P A B D,P F K R,N F K M,N D F J,N G I L,P J K R,P K M Q,P Q S T,P D E K,P G L O,P K Q R,P M Q R,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A M,k K B I,k B K E,k E D S,k A A F,k B J K,k B I S,k K J E,k K J G,k E J D,k K A A,k E T I,k F O D,k F Q D,k D D L,k D O Q,k F F D,k G E L,k I O I,k D G G,k D E A,k G R O,k D B O,k D S L,k G E E,k G T A,k E S A]), ([P G I M,P D G J,P A B D,P J K R,P K M Q,P Q S T,N G I L,N E I M,N F K M,N D F K,P M Q R],[k A A G,k A A M,k G T A,k F S D,k D G G,k E A L,k G E L,k K A A,k E T I]),
  ([N G I M,N E G I,P A B D,P B D F,P D E I,P Q S T,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D S L,k D S M,k B J G,k D T S,k A A F,k A A I,k J M M,k B L G,k B J F,k J O O,k J T B,k G A J,k F S E,k D S D,k I J R,k D S R,k F R M,k E M E,k J Q L,k J K R,k E L D,k J R L]), ([P M O Q,N L O Q,P M Q R,N D F J,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B R B,k B R J,k E E J,k K I S,k E D B,k E D S,k A A F,k A A I,k B O S,k B A B,k E E I,k G D D,k K J D,k A S T,k F Q T,k G B I,k J T B,k B O Q,k K J B,k E I M,k J T F,k D E M,k F T G,k E G G,k E L I,k B J L,k B I S,k K J I,k F Q O,k G A Q,k D E J,k D F M,k A G E,k E L M,k I O D,k I O E,k D E A,k D E E,k G R O,k G S L,k K J K,k F S D,k K J J,k E A L,k D O Q,k K A A,k F S J])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N D G J,P D E I,P G I M,P Q S T,N M O Q,N E J M,P K O T,P D E J],[k A A A,k A A B,k A A G,k K B E,k D O Q,k E D B,k A A F,k A S T,k E K T,k F S I,k E I G,k G B O,k J D D,k J D E,k E A J,k G T G]), ([N E G J,P G I O,P B D F,P M Q R,P A B D,P G I M,N D F J,P O Q S,P Q S T,N G I L,P D G J,N G J M],[k A A A,k A A B,k K G D,k D T G,k D T B,k E M G,k F L F,k D G G,k E I G,k G S O,k G B O,k J G A,k I B B,k E L M]),
  ([P D F K,P D E I,N D F J,P J M O,P F O R,P F M O,P O S T,P G I M,P A B D,P B D F,N D F O],[k A A G,k A A O,k E L K,k E L M,k E L O,k J D D,k J K D,k J K G,k E A K,k E K O,k G S L,k J F T]), ([N I M O,N J M Q,P J M O,N G I L,N E G I,P F O R,P A B D,P D G J,P Q S T,N D F O,N D F K,N M O S],[k A A B,k A A J,k A A L,k A A M,k A Q M,k D O A,k I E D,k E A K,k A Q L,k D T G,k E F R,k D E E,k G R R,k G S S,k G B K,k E F F,k E T B,k G A B,k I E G,k G E L,k J R R,k D I F,k D G G,k D S T,k E M Q,k I G J]),
  ([P I M O,P D G J,P A B D,N G I L,P K O T,P G I M,N D F O,N G J K],[k A A M,k I E A,k J L J,k D G G,k E T E,k G E L]), ([N E G I,P B D F,P A B D,P G I M,P F O R,P M Q R,N D F O,P Q S T,N D F J,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K G D,k K I F,k K B E,k D S B,k B J G,k F S D,k A A F,k D D S,k B S D,k A Q M,k B F K,k F R D,k B J F,k B L I,k E K T,k E L A,k A Q L,k A Q T,k B K G,k D S D,k D S O,k B S A,k A R J,k D E E,k D E I,k E J I,k F R L,k D E L,k A G E,k I D L,k I D M,k A O Q,k K J M,k D R T,k I E D,k K J Q,k K J O,k G R R,k K J S,k E A J,k G S L,k G S S,k G B A,k B D K,k K J R,k G B O,k B O D,k G B D,k E F G,k G B E,k E B F,k J K Q,k G A D,k K F D,k E M E,k G T M,k E J O,k I K K]),
  ([P J M Q,N D E G,P Q S T,P G I M,N G I L,P M Q R,P O Q S,P F O R,N I J Q,N D F O,P B D F,P A B D,P F J M],[k A A A,k A A B,k A A J,k A A L,k E T K,k G B D,k J G A,k B J G,k D Q B,k A D L,k G D B,k E L M,k B J F,k G E M,k D G G,k J E A,k D G T,k G T A,k I E F,k B D K,k E J K,k G B O,k K E T,k E I G]), ([N J K O,P F J M,P J M O,P F O R,P A B D,P B D F,P G I M,P D G I,P E G I,P Q S T,P M Q S,P O Q S],[k A A A,k A A O,k B L Q,k E L T,k E I D,k I E A,k G B K,k G T A,k E L M,k E L O,k J F T,k J K G,k E K O]),
  ([P B D F,P Q S T,N D F O,P M Q R,P F O R,P A B D,P G I M,N D F J,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K G D,k K I F,k K B E,k K J T,k B J G,k D Q B,k E D S,k F S D,k A A F,k B S D,k B F L,k I E E,k G R O,k E K T,k B K G,k A D L,k D E A,k D G G,k D G K,k G S O,k I D S,k I E A,k I E D,k B D B,k K K A,k D D I,k E F R,k K K B,k F A A,k K E T,k E F F,k G A A,k G A B,k K B F,k E K O,k K A J,k I S M,k G B F,k E E K,k E G K,k J O E]), ([P J K O,P Q S T,N L M Q,P M Q R,N D F O,P G I M,N I J M,N G I L,P O Q S,N B D F,N D F J],[k A A B,k A A G,k A A J,k A A L,k B F O,k D G D,k G O K,k A E A,k D F O,k K G A,k B L R,k A T A,k G K L,k F O O,k J L F,k D I F,k B B B,k G O L,k F S I,k D A J,k D D Q,k I E G,k A K Q,k D L Q,k D T B,k D M R,k D F S,k G K J,k G B K,k D I T,k D M T,k I O S,k F G O,k D E J,k G D T,k J A E,k E R F]),
  ([P F K R,P K R T,N D F J,P A B G,P D F K],[k A A A,k A A B,k A A G,k A A O,k E S A,k E D B,k F K M,k G E D,k A S T,k E I M,k D L Q,k F S J]), ([P Q S T,P A B D,N D F J,P M Q R,N L M Q,P G I M,P F O R,N D F O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k K I F,k K B E,k K K D,k B J G,k D Q B,k E D B,k E D S,k A A F,k D F L,k D F M,k D F O,k D G D,k B F L,k I E E,k G K L,k G R Q,k E K T,k B A D,k B D A,k A F L,k D A J,k D L F,k A D R,k F O O,k J K F,k K K E,k F T L,k D G K,k D D Q,k E I G,k D M E,k I E D,k G B O,k K A D,k B D K,k D F T,k K K F,k J G A,k D L T,k D T G,k G K J,k D I T,k G R O,k I O G,k D E A,k E Q T,k I S M,k G D T,k I D L]),
  ([N J M Q,N F K R,N Q S T,N D F J,N I M O,N G I L,N M O Q,N I M Q,P A B D,P D F K,P F O R,P K O R,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D O J,k B M Q,k E E M,k K B E,k B D S,k D Q B,k E D B,k E D S,k I D R,k D O K,k B G F,k J F T,k A J I,k A S T,k B D A,k E K O,k J D E,k A L B,k F O Q,k J K G,k D L T,k D T G,k D D Q,k E L O,k D F I,k G K J,k G K L,k G M D,k D I T,k D A J,k D L F,k G R O,k I O G,k J F O,k D E A,k E Q T,k D M D,k G D T,k I S M,k I D L]), ([N F K R,P D F K,P A B D,P F L R,N D F J,P G I M,P M Q R,N Q S T,N M O Q,P F O R,P K O R,N D F O],[k A A G,k A A J,k B D S,k K I F,k F S D,k A A F,k J D D,k E B G,k E A J,k K K I,k J G A,k G S L,k G S M,k G S O,k D E E,k D G G,k A Q L,k A D L,k A I F]),
  ([P F R S,N B E I,N D F G,N G I L,P I L O,N F K O,P G I M,N F K M,P F K R,P D F R,P D E F],[k A A O,k B G J,k E S E,k F F G,k A Q A,k I O G,k I O J,k D I T,k D A A,k G D G]), ([P D F K,P K O S,N D F J,N Q S T,P M Q S,P I L O,P G I M,N D F O,P A B D,P M Q R,N M O Q,P F O R,P K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A K Q,k K B E,k K I F,k D Q B,k D T S,k E D B,k E D S,k F S D,k I D R,k J D D,k A J I,k A S T,k G R Q,k B L I,k J D E,k D O F,k B A M,k B E K,k K K J,k A K T,k E L M,k F K M,k D F I,k D F M,k G K K,k G K L,k B Q L,k A F L,k D A J,k D L F,k E K O,k F O E,k D D L,k K K K,k J J D,k J J M,k D M E,k D L T,k D T G,k G K J,k D I T,k G R O,k I O G,k D E A,k E Q S,k I S M,k G D T,k F G S])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N J M Q,P F R T,P A B D,N D F K,P E J K,P J M O,P M O R,N E J M,N B D J],[k D J R,k D I J,k G L G,k I K L,k E M E]), ([N D F R,P E G L,N M O Q,P M O R,N Q S T,N A D E,P B G M,N I M R,N M R S,N G I L,N B D J,P G I M,P J M Q,P M Q R],[k B G F,k I K M,k G M I,k G M J,k D A J,k D L F,k G G I,k J Q S,k I K A,k D M E,k I T A]),
  ([P E G I,N D F K,N D F J,P A B D,N M O Q,N Q S T,P G I M,P M Q R,N G I L,P K O Q,P K O R,P M Q S,N J K M,N D F O],[k A A A,k A A G,k A A J,k A A L,k A A O,k K B E,k A Q Q,k B O R,k I O S,k E D T,k E I E,k A A F,k B F K,k G R O,k E L A,k A D L,k D E A,k D G G,k D G K,k G T A,k G T Q,k I E A,k I E D,k B D M,k E T Q,k F O K,k G B L,k J J O,k G B Q,k J L E,k G F O,k D D M,k E K O,k F F G,k I T R,k I T T,k J A D,k D M J,k D E J,k K K M,k A F M,k G F Q,k K K O,k E M D,k E S E,k G K L,k G E D,k D A J]), ([N B D F,P D F R,P B E G,N E I L,P M Q S,P J M Q,N D F J],[k A A A,k A A B,k A A G,k A A O,k D F M,k D T S,k E D S,k J J M,k G K K,k G R Q,k E S E,k D A A,k G D G]),
  ([N F R S,N D F K,P G I M,N M O Q,P D E I,P K O Q,P M Q S,P K M Q],[k A A G,k J J O,k A A F,k G S S,k E K T,k E A J,k J J Q,k J D D]), ([P D F R,P J M Q,P B E G,N E I L,P M Q S,P F R S,N D F J],[k A A O,k K K R,k F B F]),
  ([N F K O,N D F K,N M O Q,P D E I,P G I M],[k A A G,k A A L,k J D D,k B D M,k E A J,k G S S]), ([P J M Q,P B E G,N M O Q,N B D J,P M O R,P D G M,P M Q R,N E I L,P M Q S,P F R S,N D F J],[k B M R,k K K T,k I K G,k I K L,k D T Q,k G M E]),
  ([N J K O,P M Q S,N M O Q,P M Q R,N D F J,P G I M,P A B D,N Q S T,N D F O,P I L O,P F O R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K B E,k K I F,k D Q E,k E D E,k E I G,k E I I,k E I J,k F S D,k A A F,k A A I,k B L S,k A S T,k B O O,k K K L,k K K Q,k A Q M,k D I T,k A Q L,k D E E,k K K S,k K L A,k E T R,k G B Q,k A D B,k E L B,k G E M,k F S A,k F S K,k D I D,k E A J,k G T G,k G T M,k G E L,k G F O,k D G G,k A L F,k K L B,k D I J,k D T G,k I K L,k G K J,k E M D]), ([P D F R,P F R S,N D F J,P B G J,N G I L],[k A A A,k A A B,k A A O,k E D S,k E S E,k F B F,k G E D,k G K L,k D A J]),
  ([N B D F,N E F R,P F O R,P M Q R,P J K O,N D F O,N I K O,P G I M,N D F J,N D F R,N D F M,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k G O K,k A E A,k D F O,k K G D,k K I L,k G M B,k E D B,k G T T,k D I F,k B B B,k D A J,k A S T,k A D R,k I E G,k I K K,k A K Q,k F S I,k D G G,k D M R,k D M S,k D F S,k D L Q,k D T B,k I K E,k J A F,k G B L,k G K J,k D E M,k B L O,k D I T,k B L M,k I O S,k D L O,k F G O,k I T M,k G D T,k E R K]), ([N D E G,P B D F,N I K O,P A B D,P J O T,N G I L,N J M Q,N D F O,P J M O,P M Q R,P J K O,P F O R,N I J Q,N B D I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k B J M,k K E T,k A A F,k D E A,k B B D,k B S E,k E I D,k G A A,k G A B,k I E G,k K B F,k E L B,k K A K,k D I F,k I S M,k G B F,k E E L,k E M S,k E G K,k I J J,k J O E,k D I B]),
  ([P J K M,N E G I,P A B D,P J O T,P D G I,P F J O,N I M O,N D F O],[k A A B,k A A L,k A A M,k A A O,k I E G,k G A A,k G A B,k D I F,k E K O,k J R S,k E M S,k G B F,k D T A,k I J G]), ([P F R S,N J M Q,P J K O,P M Q R,P A B D,N D F O,P E I M,N D F J,P F O R,P J M O,P G I M,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K G D,k K I F,k B J G,k D Q B,k E D B,k E D S,k B B D,k B M K,k E T E,k F O B,k J S J,k B J F,k A S T,k B B B,k B D A,k B M J,k G E M,k D D L,k F R I,k F S I,k A K Q,k A L B,k D G T,k F F G,k D L Q,k D O Q,k I E F,k K L E,k G E L,k K J S,k D G G,k B K M,k G T A,k K L F,k K L G,k A G R,k A I A,k G R O,k F G O,k K L I,k E A S,k E A T,k G T M,k G B L,k I K K,k K F D,k E J O]),
  ([N F R S,P M Q S,P F O R,P F K M],[k A A A,k A A G,k A A L,k A A M,k J J O,k A A F,k E I D,k G A A,k E L B,k B F F,k B F I]), ([P J K M,N K O S,N Q S T,N B D I,N E K M,N J O R,P I L R,P A B D,P J O T,N D F J,P D G I,P F J O,N I M O,N D F O,P M Q R],[k A A A,k A A B,k A A J,k A A L,k A A O,k K D L,k K L I,k J S G,k E D S,k I E G,k B S E,k F K S,k G R O,k D I F,k D E A,k E M S,k I S Q,k I J J,k E G K,k D I B,k J O E])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P O R S,P J K O,P F O R,N M R S,P M Q R,P A B D,P B D F,N D F O,N E J K,P G I M,N Q S T,N E K M,P I L R,N D F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k B R O,k K G D,k K I F,k D Q B,k E D B,k A A F,k B B D,k B M K,k E T E,k A S T,k E L D,k G B F,k B M J,k G E M,k F S I,k G A G,k D O Q,k G E L,k K J S,k D G G,k K L L,k E A S,k I O S,k K F D]), ([P A B D,P G I M,P F O R,P M Q R,N D F O,N D F J,N M O Q,P I L O,N L M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K G D,k K I F,k K B E,k K K G,k E D B,k A A F,k B G F,k B G J,k E L G,k A S T,k E B G,k K L D,k B B D,k E T E,k F O B,k F S I,k J S J,k B B B,k B D A,k D D L,k D L Q,k D O Q,k A K Q,k A L B,k G E L,k K J S,k D G G,k B K O,k E A J,k G S O,k G T A,k K L K,k F F G,k K L E,k K L J,k I K E,k K L F,k B O D,k J A E,k G B E,k A S E,k D E J,k J Q R,k A R S,k F G O,k B R F,k D E L,k E E L,k I D M,k K L M,k E J O,k E K O,k I K K,k G A A,k G T Q]),
  ([P E G M,P F R S,P D M O,P M O R,P A E G,N B F J,N A B D,N E J M],[k A A O,k G G E,k A R A,k G R A,k G D S,k E Q I]), ([N D F R,N B F J,P D J K,P M Q R,N G I L,N A B D,P D I M,P M O R,N M O Q,P A E G,N E J M,P K M Q,P I L Q,N M R S,P E I M,P G I M,P K O R,P F K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k I K I,k K B E,k I K K,k A K T,k E D B,k B S I,k B S L,k E K M,k I K L,k E I G,k A S T,k G S S,k I J S,k K L A,k B T K,k F S K,k F E B,k J Q S,k G B O,k J J Q,k G T G,k E B O,k I G M,k K L Q,k D T Q,k I K G,k A L F,k B T F,k D B E,k G L L,k G D R,k J L S,k E Q I,k G Q T]),
  ([P B D G,N F R S,P D E L,P F J M,N L Q S,N L M Q,P O Q S,P D J K,P J M O,P M O R,P K O R,P D K R,P D G J,P D G K],[k A A A,k A A B,k A A G,k A A J,k A A O,k K D L,k G A R,k J J L,k E T J,k F D T,k F K D,k A E G,k A E I,k E D S,k A A F,k E L F,k G E L,k G K I,k F B J,k F B O,k F D B,k G L B,k E B G,k E L D,k K G D,k B S I,k E I G,k E I M,k G T F,k B Q Q,k J J Q,k F B L,k F S D,k K L A,k K A D,k F A T,k E B O,k E K Q,k I G I,k J I S]), ([N Q S T,P M O R,P J M O,N A B D,P A E G,N F R S,P F J M,N L Q S,N L M Q],[k A A A,k A A B,k A A G,k A A J,k E B O,k E L G,k E D B,k B S L,k J J M,k A S T,k I G I,k F S K,k F B O,k D T G,k G D M]),
  ([P K O Q,P F K R,P B D F,P D G I,P G I O,P O Q S,P Q S T,N F R S],[k G B O,k K A D,k I B B,k F A S]), ([N O R S,N I M O,N A B D,N D F O,P A E G,P B D F,P G I O,P F J M,N L M Q,N G I L,N E G L,P I L Q,P D J K,P M Q R,N M O Q,P K M Q,P G I M,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E K O,k D Q J,k E A J,k E K M,k K B E,k B G D,k E J O,k B J G,k E D B,k B S I,k B S J,k B S L,k B O B,k F D T,k J F T,k A T D,k B F L,k A S T,k F G S,k G B E,k F S S,k F S K,k K L R,k G T J,k G T G,k A K S,k F B F,k J J L,k J Q Q,k K L S,k K L T,k B T D,k K M A,k E I G,k F B J,k K F I]),
  ([N B D J,N D F R,N G J L,P J M O,P M Q R,N A B D,P A E G,N D F O],[k B T J,k B T K,k G D M,k A L G,k I K M,k A L I,k D T G,k I E D]), ([N I M O,P D J K,P G I M,P F J M,P M Q R,N M O Q,P K O T,N A B D,P A E G,N D F O,P B D F,P I L Q,P F O R,P G I O,N L M Q,N G I L,N E G L,P K M Q,N I K O],[k A A A,k A A B,k A A J,k A A O,k E K L,k K B E,k K M B,k B J G,k B S L,k B S O,k G D E,k B F I,k F E E,k G A S,k B F L,k F I M,k B F F,k J O K,k A S S,k F B F,k E B M,k K M D,k A S R,k F B K,k G Q D,k E I I,k I G I,k G B Q,k J G A,k I B A,k A K T]),
  ([N J K M,N A B D,P K O T,P G I M,N D F O,P F J M,P M Q R,N M O Q,P A E G,P B D F,P I L Q,P F O R,P G I O,N L M Q,N G I L,N E G L,N I K O],[k A A A,k A A G,k A A J,k A A O,k D T T,k E I D,k F S D,k A A F,k B S I,k B S L,k E B G,k G T O,k K M E,k F S A,k I D I,k J D D,k E L B,k D B R,k G B Q,k G D O,k E I I,k F B K]), ([P G I M,N M O Q,P M Q R,N D F O,P F O R,N L M Q,N D F J,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B E,k K G D,k K I L,k K L O,k B J G,k E D S,k F S D,k A A F,k B S G,k B S J,k B S L,k B S S,k B J F,k B L I,k E B G,k G R O,k A G E,k I D L,k G S M,k A Q M,k D B O,k D S D,k D S J,k D S O,k A O Q,k B D B,k F R L,k D R T,k K M F,k G A A,k G A B,k G A D,k E L B,k K A K,k G B F,k K D Q]),
  ([N A B D,P B D J,N L M Q,P M Q R,N M O Q,N G I M,N D F J,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K B E,k A E A,k K G D,k B J G,k D Q B,k D T S,k E D S,k A A F,k B S G,k B S I,k B S L,k B J F,k A J I,k E B G,k E K T,k E L A,k G R O,k I D F,k G S K,k G S M,k G T F,k B Q K,k A Q R,k D S D,k D S M,k B D B,k D T Q,k F L A,k F L D,k J O A,k J O F,k J O I,k B J R,k B K S,k G B F,k B K I,k G A D,k E L B,k F E A,k G T O,k G L B,k F B J,k F B L,k B T F,k E I G,k I K G,k K A D,k F B F,k E L G,k J J E]), ([N J K M,P D E L,P A B D,P F O R,P B D F,P E L M,P M Q R,P I M O,P B D J],[k A A A,k A A G,k A A O,k G T O,k E I D,k A A F,k E M L,k G F O,k J M T,k E T Q,k E L B,k G S T,k J K G,k E L O]),
  ([P D E L,P B D J,P A B D,P F O R,P E L M,P M Q R,P I M O,N D F O,P J M O,N G I M,N D F J],[k A A A,k A A B,k A A L,k A A M,k A A O,k K D L,k I D O,k G T F,k A E A,k G S M,k K G D,k K I F,k D Q B,k E D S,k B S E,k K M J,k B D B,k B Q B,k I D S,k E T B,k G A A,k G A B,k B M E,k J S I,k G E M,k E L B,k K A K,k B M J,k G B F,k E E L,k E M S,k B O G,k I J J,k I G K,k D I B,k E B M,k J O E]), ([P J K M,N E K M,N D F J,P E L Q,N G I M,P M Q R,P B D J,P A B D,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K G D,k B L Q,k E D S,k A A F,k A A I,k G A A,k G A D,k J B T,k B S E,k B M K,k J S J,k G A E,k E L B,k A S K,k B M J,k G B F,k A S L,k E M S,k F R G,k B O G,k D F D,k J O F,k A I T,k D S M,k I T L,k G R O,k E G K,k D E A,k I S O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J K O,P O R S,N D F J,P M Q R,P K M Q,P F O R,N D F O,P B D F,N G I M],[k A A A,k A A B,k A A G,k A A M,k A A O,k K D L,k K G D,k K I L,k E D S,k B B D,k B M K,k J S J,k G B F,k B M J,k F R I,k F R G,k K E T,k J O F,k G R O,k D S M]), ([P O R S,P K M Q,N G I M,P M Q R,P G L M,N D F J,P F O R,N D F O,P B D F,P D E K,P A B D],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k K M M,k E D S,k J K G,k E I I,k E I J,k E L O,k G B Q,k B Q L,k A G I,k B D M,k G A K,k I O I,k J O A,k D E A,k D S M,k G R O]),
  ([P D G I,N F K O,P O Q S,N K R S,P F I O,N E G I,N D F K,P B D F],[k A A O,k B A L,k D B B,k I B B,k D S F,k D S O,k J J F,k J Q O,k E S E,k I K D]), ([P D G I,P F I O,P A B D,P O Q S,N K R S,P O Q T,N E G I,P B D F,N D F K,N D J K,N J K O],[k A A A,k A A L,k K M Q,k D Q K,k I B L,k J M J,k J J Q,k D S O,k D S E,k E M D,k J Q O,k I K D]),
  ([P J R S,P B D G,P A B D,P J K R],[k A A A,k A A B,k A A G,k A A M,k A A O,k E D B,k B B I,k A S T,k E T M,k F S R,k G E L,k B I L,k D O Q]), ([P G J K,N J R S,P D E I,P I M Q,P B D F,N L M Q,P O Q S,P K O Q,P J K R],[k A A A,k A A B,k A A G,k A A O,k D T S,k E D B,k A S T,k F S J,k K A D,k E L G,k J Q B,k J Q I,k J J B,k I J R,k F B F]),
  ([P F J O,N J K O,N L M Q,P O Q S,P G M O,P J K R,P A B D,P D E I,P B D F,N G I M,P O Q T,N E G I,N D J K,N I J O],[k A A B,k A A G,k A A M,k A A O,k D S M,k D Q K,k B A J,k A A F,k A J Q,k G A K,k K M R,k D G I,k K M S,k K M T,k D O Q,k E M I,k G E L,k J M G,k E T I,k E L D,k K A D,k E T L,k E L G,k J Q F]), ([P M Q S,P D G J,P O Q S,N K R S,N F K O,N E G I,N D F K,P B D F,P O Q T,N G I L,P A B D,N D F I,P D E I,P I M Q,N J R S],[k A A A,k A A B,k A A G,k A A M,k A A R,k J Q I,k D O D,k D S B,k J Q B,k B J G,k D T S,k E Q B,k B F S,k B J F,k I J R,k B F R,k D S D,k E M D,k E M E,k E M I,k J J A,k J K T,k D G G,k J R O,k K M Q,k D K M]),
  ([N J R S,N F J O,N D F J,N E G I,N G I L,P O Q S,P A B D,P J K R,P K O Q,N L M Q,P B D F,P O Q T,P D E I,P I M Q],[k A A A,k A A B,k A A M,k A A O,k D O K,k K I T,k A A R,k K M T,k D M K,k D Q B,k D T S,k B B A,k G A K,k E L M,k E Q E,k D O Q,k A J I,k A F E,k K O B,k E L G,k J S R,k K A D,k F G F,k E T I,k J Q J,k G E L,k D K M,k D G G,k K M Q]), ([N J K O,N E G I,P O Q S,N D F J,N G I L,P A B D,P J K R,P A D J,N L M Q,P B D F,P O Q T,P D E I,P G M O,N G I M,N D J K,N I J O],[k A A M,k A A O,k D S M,k D I G,k D Q K,k B J O,k K O A,k G A K,k D S F,k K O D,k E O A,k K M S,k A K G,k D G G,k I A T,k I K D,k D S O,k J Q O]),
  ([P B D J,N L M Q,N D F J,N G I M,N M O Q,P M Q R,P F O R,N D F O,P J L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K D L,k A E A,k E E M,k K B E,k K G D,k K I L,k K M I,k B J G,k E D B,k E D S,k A A F,k A D M,k A A I,k E E I,k A B B,k B J F,k A S T,k E B G,k E F T,k E K T,k E L A,k I D K,k A B A,k K M K,k B Q K,k A R S,k D E S,k B Q R,k D E L,k I D M,k K M L,k E I D,k E I E,k K M O,k E L B,k B L K,k B O B,k B O T,k J M T,k B L J,k B M T,k E M L,k F R F,k A I Q,k I O T,k I Q A,k D E A,k D E E,k G R O,k G T L,k D S D,k D T Q,k F R M,k K O E,k E T D,k F S G,k G A E,k J K Q,k D O Q,k B L A,k E M E,k G E L,k D S O,k D G G,k I K F]), ([P J K O,P K O R,P A B D,P D J K,P B D F,P K O T],[k A A M,k I K K,k J K Q,k E M E]),
  ([P D F R,P D E I,P O Q S,P B D F,P O Q T,N G I L,P A B D,N D F J,P D G J,N L M Q,N B D I,P G L M,P K O Q,P I M O,P J K R],[k A A A,k A A B,k A A J,k A A M,k A A O,k E M D,k E M E,k A K I,k A D T,k K I T,k E D S,k G A K,k J J Q,k J K S,k J L D,k A G B,k E L M,k K A D,k I B D,k E L G,k D I D,k J J E,k J Q I,k K O B,k I O A,k F F L,k D E A]), ([P D E I,P B D F,P D G I,N D F J,P G L M,P O Q S,P O Q T,P A B D,P D G J,N L M Q,N B D I,P I M O,P D J K,N G I M,P M Q R,P F O R,N D F O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B G E,k K G D,k A L M,k D G S,k B J G,k E D S,k A A F,k I E G,k A I K,k A I J,k B J F,k E I D,k E I E,k K M O,k E L B,k B L K,k B O T,k J M T,k B L J,k K O G,k F L M,k E I G,k K O I,k I J T,k I K F,k I O T,k D E A,k G R O,k D S D,k D S O,k I K D,k J Q O]),
  ([P J K R,N D F R,P J M O,P O Q S,P K O Q,P I L O,P E I L,P K O S,P D E F,P E J K],[k A A G,k A A J,k A A O,k K I T,k I J T,k A A F,k F Q M,k I J Q,k D E J,k B Q L,k I Q Q,k E L B,k J J Q,k J A D,k F F G]), ([N J K R,P B D F,N G I M,P M Q R,P G L M,N D F J,P F O R,N D F O,P D J K,P A B D,P I M O],[k A A A,k A A G,k A A J,k A A L,k E E B,k J M T,k J O A,k A A F,k I E G,k D L K,k E L B,k E I D,k G K G,k K M O,k A I O])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P B D F,P A B D,P O Q S,P I M O,P J M O,P I L O,N G I M,P M Q R,P G L M,N D F J,P F O R,N D F O,P D J K,P D G I,P O Q T,P D G J,N L M Q,N B D I],[k A A A,k A A B,k A A J,k A A L,k B G E,k B G G,k K O L,k K O J,k E D S,k A D J,k A A I,k I E G,k K I T,k A G R,k D E E,k B F D,k E I D,k E L M,k I Q A,k E M B,k I G O,k K E T,k E I G,k E I J,k K O K,k E M D,k J J Q,k I Q Q,k A G I,k A G J]), ([P M Q S,P D F R,N B D F,P J M Q,N D F J,N G I L,P E L M,P I M O,P M O R,P D E F,P I M Q,N K R S],[k A A A,k A A B,k A A O,k D F M,k J Q M,k B J G,k E D S,k J J M,k B J F,k G K L,k F F G,k D L B,k J A A,k I T Q,k A R K,k D I T,k K K R]),
  ([P G J K,P Q S T,P O Q S,P J K R,P K O T],[k A A A,k A A B,k A A G,k E D B,k A S T,k F S I,k F S J,k E I G,k K A D]), ([P Q S T,P J K R,P O Q S,N D F O,P G L M,N J K M,P D E F,P I O R,N D F J,N G I L,N B D F,P K O T],[k A A A,k A A B,k A A G,k A A J,k A A O,k B M B,k D F O,k D G D,k K O Q,k E D D,k E D T,k A A F,k J L F,k D L Q,k D T B,k B A I,k G K L,k G K J,k F T R,k F T S,k D A J,k D I T,k D L M,k E L B,k G R O,k I T S,k B O T,k D E A,k E R F,k I O T,k G D T,k F G M,k F G Q,k E F G,k K A D]),
  ([N B D F,P D G I,N D F J,N G I L,P E L M,P I M O,N L M Q,P O Q S,N D F O,P G L M,N J K M,P M Q R,P K Q R,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A E A,k D F M,k D F O,k K G A,k B J K,k D M L,k E D T,k A A F,k D I F,k B A G,k B J J,k G O J,k G K L,k D L D,k D L K,k D L L,k F L B,k F M S,k J O A,k J O F,k B J R,k D D K,k F L M,k G B F,k B K I,k E L B,k B L J,k K O R,k E L G,k J Q M,k K O O,k I K D]), ([N B D G,N L M Q,P O Q S,N B D J,N D F O,N D F J,P M Q R,P I M O,P J M O,P I L O,N G I M,P G L M,P F O R,P O Q T,P E L M],[k A A A,k A A B,k A A J,k A A L,k A A O,k K D L,k K G D,k D G I,k B G E,k B J G,k D I F,k D M K,k D Q B,k E D S,k B Q K,k B F L,k I E G,k A E J,k A L E,k B Q R,k K O S,k K O M,k B S G,k B S I,k B T G,k B T I,k G D Q,k G R O,k D D B,k D D E,k D B O,k I M K,k I K J,k J O A,k G D M,k K F I,k F B F,k D T B,k E I G,k B D I,k K M T]),
  ([N L O Q,N D F O,P M Q R,N D F J,P F O R],[k A A A,k A A B,k A A G,k A A J,k K G D,k K I L,k B J G,k D M K,k E D B,k E D S,k A A F,k E E J,k K J L,k E I S,k A S T,k B R A,k E E G,k E B G,k E F T,k E K T,k E L A,k K B E,k K M G,k E E M,k K O F,k A E J,k G L A,k K O T,k A D K,k A D O,k A E D,k A E E,k A E F,k G K T,k D L K,k G T F,k D L Q,k I O L,k J O A,k B S L,k F S I,k D E E,k K M S,k E I G,k K M T]), ([P O Q S,N G I L,N D F J,P L O Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B J G,k D Q B,k E D S,k E G S,k A A F,k A A I,k B A B,k J T E,k E E G,k E I R,k B R I,k F T I,k G A K,k G B T,k J O Q,k J O R,k J M Q,k J O B,k J S D,k B R D,k B G L,k D L E,k D S I,k K A G,k D O G,k F A B,k G B I,k E E T,k G K L,k G R O,k G I M,k B S G,k G E M,k G G Q,k D I A,k D I E,k G T E,k I I D,k E L O,k J K E]),
  ([N J K R,N G I L,N O Q S,P L O R],[k A A A,k A A J,k J M R,k A A I,k B G L,k J O B,k E E S]), ([N I L O,P B D F,P K M Q,N J K M,P J K R,P D E K,N O Q S,P M Q R,N D F J,N G I L],[k A A A,k A A G,k A A J,k A A L,k A A M,k B M B,k K I T,k B G L,k D S I,k D M L,k D Q D,k E D T,k A A F,k A A I,k B Q D,k B G K,k A J I,k G R O,k E E G,k E K T,k D O E,k A D L,k B S G,k D E D,k G B I,k F T J,k D G M,k E L M,k G T D,k G T E,k E G E,k D I A,k A E J,k G E M,k E M L,k E T F,k E T I,k A I Q,k K A A,k I S I,k E G Q]),
  ([N D E G,P I L O,P B D F,N F K M,P L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k J M L,k D T S,k E D S,k E G S,k F R R,k A A F,k A D L,k B S G,k D E A,k A A I,k B L E,k B B F,k D G G,k F Q G,k F Q J,k J O M,k J T A,k J O B,k B B E,k D G M,k D E E,k I K B,k B M L,k E L L,k E M D,k E M E,k F G E,k G T D,k J J I,k J K R,k E G B,k E G D,k J T S,k J T J,k E G J,k J L B,k J Q G]), ([P B D F,P L O Q,N D F J,P M Q R,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K Q B,k B J G,k D Q B,k D T S,k E D S,k E G S,k E G T,k A A F,k A A I,k B J F,k A J I,k B O M,k E K T,k B R I,k F Q S,k J T A,k B O O,k F T T,k G B I,k K Q D,k D E L,k E I F,k K Q E,k F Q J,k F T K,k J M L,k J O M,k K Q F,k D E E,k D A T,k B B F,k F F L,k I J R,k B B E,k D S D,k E S E,k E R T,k F R M,k J J I,k G S S,k B Q F,k E J S,k E A L,k F S D,k D S L,k K J K,k F T O,k J Q L,k B S L,k E B J,k G S K]),
  ([N D F O,P F O R,P M Q R,N D F J],[k A A A,k A A B,k A A J,k K I L,k K Q A,k D Q B,k E D S,k A A I,k K Q G,k A J I,k G K L,k D F I,k D L E,k F T K]), ([N E G I,P F K R,P D F O,P O Q S,N L M Q,P K O T,P D F R,N B D F,N D F J,N G J M,N G I L],[k A A A,k A A B,k A A G,k A Q M,k D I T,k D S B,k D T S,k A Q L,k G K J,k A T A,k G R Q,k G K K,k D T B,k D T G,k D A A,k F S I,k K K R,k G D G,k E I G,k E L G,k F M G,k K A D,k A K L,k E S A]),
  ([P Q S T,P A B G,N D F J,P D F O,P F K R,P O Q S,P K O Q],[k F M G,k K A D,k A K L,k K K F]), ([P F R S,N M O Q,P E G M,P M O R,N D F J,P D F R,N G I L,P D E F],[k A A A,k A A B,k A A G,k A A O,k K B E,k K L E,k E D B,k F F G,k A S T,k I T T,k F S K,k D M J,k A F M])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N G I L,N L O Q,P F O R,N B D F,N D F J,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A E A,k D F L,k D F M,k K F M,k K J L,k K Q A,k B J G,k E D B,k E D S,k A A F,k D I F,k K B E,k A L D,k F K R,k B A E,k A S T,k G K L,k B R A,k E F T,k E K T,k E L B,k A F L,k D A J,k D L F,k B Q A,k F L L,k F O E,k F S K,k J F T,k D M B,k B O T,k D D L,k K Q J,k G R O,k D E A,k D E B,k K F L,k K Q L,k E I G,k J J D,k J J Q,k K Q K,k D M E,k I Q O,k E L G,k E Q S,k J J M,k D L T,k I S M,k G D T,k F G S]), ([P I L O,N B D F,N D F J,P M Q R,P F O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A E A,k D F L,k K Q I,k B J G,k D Q B,k E D B,k A A F,k A A I,k D I F,k A L D,k F K R,k B A E,k A S T,k B L D,k A L L,k E L B,k F T K,k B Q A,k F L J,k F L L,k K Q M,k B O T,k B J I,k B G I,k F M L,k J B L,k J D B,k J D I,k J L I,k J L K,k F S A,k F S D,k D D J,k F K J,k G B I,k A K M,k F S G,k F F E,k G L I,k E I T,k E K M,k E I G,k I Q B,k F S K,k F M G,k D D S,k B I M,k D L T,k E K Q,k G R R,k D J D,k I O M,k K K R]),
  ([P J M O,P B I L,N B D F,P G I L,P M Q R,P M O R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B S S,k D F M,k E D B,k A A F,k A A I,k G A A,k K G I,k A S T,k G A Q,k F K J,k F S K,k E J T,k G M T,k J L I,k G L I]), ([P M O Q,N B G I,P L O R,P F J L,P F I O,P K M Q,P K M S,N D F J,P A B D,P G I L,P M Q R,P F G L,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k D L A,k B J G,k D T S,k E G R,k A A F,k A A I,k A T A,k E I R,k B R G,k F L T,k F Q T,k G A Q,k G B I,k B B Q,k G A L,k F R S,k I Q K,k B D J,k J B L,k J B M,k A O G,k D D L,k E K B,k K I D,k I A G,k D D S,k D E D,k I M S,k K I E,k J F Q,k J F S,k D L M,k E F M,k I Q S,k J G D]),
  ([N B D F,P F O R,N D F J,P M Q R],[k A A A,k A A B,k A A G,k A A L,k A A O,k A E A,k B S S,k D F L,k D F M,k D F O,k K Q I,k K Q O,k B J G,k E D B,k E D S,k E G S,k A A F,k D I F,k F K R,k B A E,k B A I,k G K L,k B K L,k E I R,k E K G,k E L B,k A T E,k D L E,k B K Q,k G A L,k F L L,k B J I,k E I D,k E I F,k K Q R,k B R D,k E I T,k D M O,k K Q Q]), ([P G I L,P I L M,N D F M,N A B D,P K M Q,P J M O,P K O T,P E L M,P M Q R],[k A A J,k I A A,k B S L,k B T D,k K I J]),
  ([P J K O,P A E G,N A B D,P K O T,P D J K],[k A A A,k A A B,k A A G,k F B K,k E D B,k G D M,k A S T,k D T B,k F S I]), ([N M O Q,N A B D,N D F J,P M O R,N F R S,P B D F,P D F O,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K B E,k A K F,k K G D,k E D S,k A A F,k B S G,k B S L,k G A A,k B D A,k B R E,k E B G,k E J T,k E K T,k G R O,k E I D,k F B A,k G S M,k G T O,k K Q T,k J F T,k J J L,k D B O,k D S J,k E L D,k K R A,k F B E,k E I G,k E I J,k J I T,k B E D,k A K R,k F A S,k K A D,k K L T,k J O T,k B B J,k B B K]),
  ([N G I L,P B D F,P M Q R,N D F J,P M O Q],[k K Q G,k K J L]), ([P L O Q,N F O Q,P F L O],[k B E I,k B E J]),
  ([P F O R,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K G D,k K Q I,k K Q S,k B J G,k A A F,k A A I,k B Q B,k A K F,k A L D,k F K R,k E L T,k E I R,k F B B,k F B F,k E L B,k B S I,k B S J,k G A A,k K R B,k E I D,k B E L,k F E F,k F L T,k G B I,k K R D,k B O Q,k B D O,k B E M,k I A L,k J B L,k B D R,k B B T,k J D I,k E A E,k A K R,k B B Q,k E K G,k G R T,k G O B,k J J J,k A L A,k E K E,k K R E,k B Q I,k E B D,k E K F,k F A T,k J F S,k J T F,k B E G]), ([N O R S,N I J O,N F O R,N D F J],[k E J G,k D O O,k B D F,k A K F,k B D G]),
  ([P G I L,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K G D,k K R F,k B J G,k E D B,k E D S,k E G T,k A A F,k A A I,k B S E,k B J F,k A S T,k G R Q,k B F E,k B G A,k J E F,k F R J,k F R L,k E K I,k B J I,k B J L,k J I G,k K R G,k G D D,k E J A,k E K A,k F M L,k J B J,k J B L,k D D J,k B D B,k J I I,k F E S,k B D A,k G B F,k E I D,k I M S,k F S F,k G A B,k D D S,k D O Q,k D T B,k K A K,k A I A,k F G B,k F G L,k K D S,k D J O,k K E E,k K E A]), ([P J K M,N I J M,N D F J,P M Q R,P D F K],[k A A A,k A A B,k A A G,k A A L,k K B I,k K R I,k E D B,k E D S,k E R R,k F A O,k A S T,k G K L,k F S F,k D A J,k D L Q,k G E D]),
  ([N E G J,P O R S,P J M O,P K O T,N J M Q],[k A A A,k A A B,k A A G,k A A O,k D T G,k D T B,k E D B,k A S T,k F S I,k J D E,k E I I,k G B Q]), ([N J K O,P E F O,P A B G,N J M Q,P G L O,P F G L,P J M O,P E J M,P O R S,N F O R],[k A A A,k A A G,k A A J,k A A O,k E D E,k E I I,k A S T,k F A F,k F M I,k F R B,k G B Q,k I F A,k I R M,k J D E,k D D J,k D L T,k G J S,k G D T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N B D F,P F J O,P J M O,N F K M,N D F J,P M Q R,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k D F L,k D F M,k K G D,k K Q S,k K R I,k B J G,k E D B,k E D S,k A A F,k A A I,k J I E,k J I F,k B A E,k B A F,k G K L,k B F E,k E L B,k K A F,k A T E,k J G S,k A F L,k D A J,k D L F,k K R K,k D L K,k D M B,k J G R,k G K J,k D M D,k D I T,k G R O,k I O G,k D E A,k I R T,k I S M,k K R L,k B B B,k F O B,k F F A,k D D L]), ([P D F O,P J M O,P A B D,P D F K,N D F J,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A O,k A K F,k K R F,k E D B,k E D S,k A A I,k B A I,k F R D,k J G T,k K R J,k E I D,k F K K,k K R M,k E L K,k G J M,k B B B,k J D A,k E I I,k K R G,k F A F]),
  ([P F J M,P D G J,N I M Q,N D F J,N J K R,N F O R,N D F O,N G I L,P A B D,N F K O,P J M O,N A K O,N F K T],[k A A A,k A A G,k A A J,k A A O,k K D L,k D G E,k G K D,k J K A,k D Q F,k E E B,k A A F,k A A I,k B S E,k A D J,k G E L,k G E M,k K A K,k B F E,k I I E,k D G G,k E E L,k A Q I,k I I I,k I I K,k D F E,k D I B,k A G O,k J M S,k E G K,k I R T,k D E A,k G R O,k D S M,k D T A,k I E A,k J R S]), ([N F J M,N F K O,N I M Q,N M O Q,N D F J,N E F J,P I L M],[k A A A,k A A B,k A A G,k A A J,k I O E,k E D S,k A A F,k D E E,k E F T,k G S L,k I O D,k E A J,k D E A,k J D D,k G R O,k D S M]),
  ([N M O Q,P A B D,N D F J,P M Q R,P D F K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D L,k K B E,k K G D,k K R F,k K R I,k A J O,k D Q B,k E D B,k A A F,k A A I,k B S E,k K R O,k A S T,k E E G,k B F E,k A K Q,k D G E,k D O O,k I I G,k I I L,k I F O,k J D E,k A D J,k E L O,k J O A,k E J I,k I F K,k J J T,k A Q F,k E I I,k D F D,k F A F,k A G O,k I T K,k D E K,k A G E,k K R R,k J G A,k K R Q,k D O T]), ([P M O Q,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B R J,k K R F,k E D S,k A A I,k G D D,k J I K,k K R G,k J D G]),
  ([N O R S,N F O R,N D F J],[k A A A,k A A B,k A A G,k K R G,k E D S,k A A F,k J D G,k E L B,k B E O,k B E R]), ([N E G I,P D G I,P M Q R,N F O R,P A B D,P F J O,P J O T,N D F O,N D F K,N I M Q],[k A A A,k D S M,k G T A,k I E A,k J I I,k K L I,k E I D]),
  ([P A B D,N D F O,N E J K,N D F J,P M Q R,P F J O,P J O T,N D F K,N A F J,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K Q I,k K R I,k K R T,k G E L,k D O B,k D Q B,k E D S,k A A F,k A A I,k B S E,k D O O,k K B E,k D G G,k I I F,k G E M,k F R G,k E E G,k E F T,k B F E,k G B F,k B D A,k I F M,k A S G,k J O F,k A L B,k E F A,k D F E,k K S B,k A G O,k G R O,k I T J,k D E A,k D E G,k I O T,k I R T,k G T S,k G A B,k E G K,k K A K,k J O E,k E A I,k D I B,k I I K]), ([N D F O,N D F K,P M Q R,N D F J,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D L,k K G D,k K Q I,k K R I,k E D B,k E D S,k A A I,k B B D,k B S E,k B M K,k E T E,k F O B,k J S J,k D O O,k A S T,k B F E,k B M J,k D D L,k G B F,k F S I,k F R G,k I F K,k D O Q,k A Q F,k D F D,k A G O,k I T K,k D E K,k F G O,k K S D,k B S G,k B S L,k G R O,k I F L,k D S J,k E B M,k J O E]),
  ([P B D F,P J K O,N D F J,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K G D,k K R F,k K R I,k K R T,k B J G,k E D B,k E D S,k A A F,k B L R,k B B D,k B M K,k J K J,k K S A,k B J F,k A S T,k F A G,k E B G,k B B B,k B D A,k J J R,k G B F,k F S I,k F A Q,k B S B,k D T B,k K S E,k G A G,k E M A,k B S G,k B S L,k F G B,k G R O,k G S T,k D S D,k D S K,k J I I,k F R L,k K D S,k J Q K]), ([P J K O,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G D,k K R F,k K R I,k K R T,k K S F,k E D B,k E D S,k B L R,k B B D,k K S A,k B S S,k D F L,k D F M,k D G E,k A S T,k G K L,k F R D,k B D A,k K R S,k B A D,k J I F,k F S I,k D L G,k D F S,k K R K,k F T M,k J I I,k G K J,k E F F,k D I T,k K E M]),
  ([P D F O,P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A O,k K D L,k A K A,k K R F,k K R I,k K R T,k K S G,k E D B,k E D S,k A A F,k A A I,k B S E,k K S A,k K B E,k E I G,k E I I,k A S T,k E B G,k F L S,k J I J,k B D T,k F E J,k B M G,k A K R,k J D E,k K R O,k B S G,k B S L,k G R O,k G S M,k D B O,k D S J,k J G A,k J M S,k D T G,k E B M,k G D M,k I G I,k G Q I]), ([N E G I,P M Q R,N D F J],[k A A A,k A A J,k A A O,k K D L,k K R F,k K R I,k K R T,k K S G,k K S I,k A A I,k B S E,k A Q M,k D S J,k E I G,k E I I,k B F E,k A Q L,k J I J,k B D T,k D E E,k K I T,k J M S,k J O A,k E B M,k D S M,k I F L,k K L A,k B S L,k K R S]),
  ([P M Q R,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K R F,k K R T,k K S G,k K S J,k E D S,k A A F,k K S A,k B L S,k E I I,k G R O,k E F T,k E I D,k F R B,k B S G,k D E A,k J I I,k D E O,k K R S,k I O I,k A G I]), ([N M Q R],[k A A G,k A A J,k K D L,k A A F,k A A I,k E L F,k B R K,k B R E,k B R L])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P F J O,N A K O,N I M Q,N E K O,N M O Q,P A B D,P D F O,N D K O,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A K B,k I E Q,k E D B,k E D S,k A A F,k A S J,k G J Q,k D D J,k D D K,k B A I,k E F T,k G L A,k I Q F,k I Q G,k E E M,k D A G,k I R O,k G J R,k D K L]), ([P G L Q,N B F G,P B F I,P D E J,N A K O,N D K O,P I M O,N J O Q,N F J O,P E G L,N I M Q],[k J D O,k I S O,k I S D,k D A G,k G J T,k I E T,k G D J]),
  ([P D J O,N D E L,P G L M,N E K M,N J O R,N F J O,P D E J,N A K O,N D K O,P I M O,P E G L,N I M Q,P A B D,N I J O],[k A A G,k A A J,k A A O,k K D L,k A K D,k G J Q,k A L O,k B K E,k E E E,k J B S,k A A I,k B S E,k G J M,k G J O,k I F A,k G L A,k B I A,k B O I,k D I D,k E F A,k G K B,k J E O,k D F K,k A B M,k I F E,k D K L,k K S O,k D K E,k E G K,k I Q E,k J E R,k D D J,k D B D,k A G K]), ([N D E L,P D E J,P E G L,N J O R,P G L M,N E K M,N F J O,N A K O,N D K O,P I M O,N I M Q,P A B D,N I J O],[k A A J,k A A O,k K D L,k K S Q,k D E S,k A A I,k B S E,k I J B,k B O I,k A S G,k D F E,k A I T,k I S O,k I T L,k E G K]),
  ([N D J O,P D F L,N B K M,P G L M,N E K M,N A K M,P E L M,N L R S,N J O R,P F L M,P D G L,P D E L],[k I J F,k I J I,k I J D,k D R S,k E B T,k D K A,k G O G,k I Q G,k G I B,k B T O]), ([N G L Q,P E F I,N D K M,P G L M,N E K M,P F L M,N A K O,P A B D,N B K M,P E L M,N L R S,N J O R,P D G L,P D E L,N F J O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K D L,k E M J,k D O L,k E D M,k E D B,k E D S,k J E L,k A A F,k A D G,k B B D,k J E Q,k E G L,k E L J,k G D D,k I Q I,k D G J,k G I F,k E I I,k J E R,k J M S,k E K A,k E J A,k F M I,k D G B,k I A R,k K S S,k D D A,k G J Q,k G E A,k G K S,k G L A,k I F A,k D I S,k D K E,k I A G,k I Q E,k D A L]),
  ([N G I M,N D K O,N A K O,N F J O,N I M Q,N E K M,P A B D,N B K M,N J O R,N D E G,N I J O,P D E K,P I L M,N M O Q],[k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k B I A,k D L K,k D O L,k E E E,k E E M,k K B E,k A A F,k D E A,k A A I,k A M G,k B B A,k E F B,k E L J,k G K G,k E B G,k E D O,k E F T,k B O I,k B D M,k J E O,k K S R,k K A Q,k D F K,k A I E,k K A K,k I F E,k D K L,k D R D,k K S T,k I S D,k K S O,k I E T,k G K E]), ([N J O R,N I J O,N I M Q,P A B D,N D E G,P I L M,N M O Q,P D F O,P K O R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k E J G,k K B E,k B M I,k A A F,k D E A,k A A I,k B S E,k K S I,k F A F,k F E J,k F M I,k F R B,k E F T,k B O I,k E L J,k A F Q,k A M G,k I F F,k A S J,k D E O,k I O D,k K S M,k J D M,k K T A,k E F A,k A T L,k I A M,k I Q F,k J E O,k A T K,k D F F,k D D J,k D F K,k J D O,k I A E,k I A O,k E G K,k D Q T,k J M S]),
  ([N F G L,N E K M,N J K R,P A B D,N M O Q,P J O R,N G L Q],[k A A A,k A A G,k A A M,k A A O,k K S L,k D K E,k D Q L,k E E B,k A A F,k K S K,k I Q F,k G L A,k A J R,k E E M,k A J Q,k J M T,k E M O,k E L B,k J S Q]), ([P E F I,N E F G,P B E J,P E J K,P A B D,P F I M],[k A A A,k A A J,k A A L,k A A M,k K S L,k D D J,k F D O,k B A B,k I A E,k E I D,k E O B,k E S I,k G L J,k G F E,k B T O]),
  ([N G L Q,P E F J,P A B D,P E J K,N F O R,N M O Q,N J K R,P J O R,N G I L],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k K B E,k B G M,k E E B,k A A F,k A A I,k F M T,k E G L,k K S K,k B M S,k B M O,k E E G,k E F T,k E I D,k J M S,k A J R,k E L J,k J S D,k D L F,k E E K,k A J Q,k E E J,k G K G,k J M R,k A I O,k F I E,k K T D,k I Q G,k D D J,k F E Q,k J S O,k J S Q,k E L B,k B E O,k F G S,k J M T,k J S L,k E D K,k E E M,k K A L,k G M O,k E F D,k K T E,k J I O,k D Q T,k D B K,k D F K,k G F J,k I A O,k E S G]), ([N E F I,P G L Q,N M O Q,N F O R,P J O R,N B D F,N D E G],[k A A G,k A A J,k A A M,k A A O,k K B E,k B D F,k A M S,k A A F,k D D K,k D E A,k B M S,k A F S,k E F T,k B D D,k D F F,k I O D,k J D T,k F E Q,k J S Q,k E L B,k B E O,k B E R]),
  ([P D E F,P F M O,P E F M,P J O R,P E F J],[k A A G,k A A O,k F F E,k I E J,k A A F,k F L S,k E L B]), ([P F G L,P J O R,N F O R,P G L O,P E F M,P E F J,N M O Q,P G L Q],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k B D F,k J D T,k A A F,k F M T,k B D G,k K T I,k B I S,k E I D,k D D J,k I Q G,k I R K,k F I E,k F Q R,k G L E,k D K T,k A F K]),
  ([N J K O,N M O Q,N D E G,N F O R,P A B D,N G I L],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K B E,k B J Q,k D M M,k E E A,k E I G,k E I I,k A A F,k D E A,k A A I,k B L S,k K S K,k B O O,k B D T,k B R E,k E E G,k E F T,k B F E,k A J R,k E L J,k K I T,k B R D,k I O T,k A J Q,k D G D,k E I M,k J O A,k K T B,k B D F,k B M S,k B D D,k I O D,k K T F,k B I T,k I S D,k K T G,k A O J,k K T J,k A O A,k D F F,k A O D,k G R L,k A I O,k F I E,k F I F,k F I I,k I Q F,k E E M,k I R O,k J A M,k D K L,k E L B,k A F E,k F L S,k J S Q,k I E K,k E Q F,k G K E,k D A G]), ([N F G L,P J K O,N D E G,N B F G,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k D A G,k D K E,k D F F,k D M K,k E D S,k A A F,k D E A,k A A I,k B B D,k K S G,k E Q D,k A F R,k A F S,k F I Q,k G R L,k A J R,k F J M,k F J O,k F J R,k F K G,k I B T,k A F E,k D D K,k A J Q,k E I D,k E I E,k I S O,k A I O,k B O T,k J T Q,k F I E,k E L B,k I Q F,k F I B,k F I M,k E E R,k J O F,k J A T,k D K L])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N M O Q,N D E G,N F O R,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K B E,k D O A,k K T K,k E D B,k E D S,k A A F,k D E A,k K S K,k B B D,k J I B,k A S T,k F O R,k E F T,k A J R,k E L J,k F J M,k F J R,k I B T,k B B B,k A J Q,k E I D,k E I E,k E M K,k F K K,k B O T,k J T Q,k G L A,k I O I,k E L B,k E J E,k K T L,k F I M,k J G M,k J B B,k I Q G,k D D J,k F E L,k I O D,k F K F,k I M G,k D L T,k E O G,k E S L,k G O Q,k G J A,k G K O,k G E G,k D A J]), ([N E F G,P F G L,N D K M,N G I L,N F O R,N J K R,N O R S,N J M O,N A K M,P A B D,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B F J,k D S A,k K S A,k E A A,k E D G,k B J G,k A A F,k D D J,k A A I,k B F G,k E L J,k E E G,k E I R,k F E Q,k I A F,k I B O,k D G F,k J R D,k J B Q,k J B R,k G G S,k E E T,k E G I,k B A Q,k J M R,k A J L,k D R F,k E E J,k A G A,k G K S,k J S D,k I A K,k B T O,k D I I,k D J I,k G I J,k G E K]),
  ([P F G L,P D G O,P A B D,N A K M,N O R S,N G O Q,N D K M,N G I L,N J K R,N I M O,N E K O,N E K M,N E M O,N F O R,N J M O,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D K T,k K S A,k K T O,k E E B,k B J G,k A A F,k A A I,k A J R,k A M S,k I Q F,k I Q G,k I R M,k E E G,k E I R,k A J Q,k D L J,k E G I,k I Q J,k J M Q,k G K G,k J M R,k E G F,k I A L,k E D J,k J S D,k I R E,k A F D,k E D A,k G L A,k E M O,k G G S,k J S O,k I J A]), ([N D J M,N J K T,P O Q S,N L M R,P D G O,N F G L,N O R S,N J M O,P E G L,P D F G,P D E M],[k A A O,k I B S,k A I R,k E D A,k I R I,k I J A,k E B S,k J S O,k K A G]),
  ([N B F G,P I O R,P B F I,P K R S,P D E J,N A K M,P E G L,N I O Q,N J M O,P E F G,N F G L,N G O Q],[k A A A,k A A M,k A A O,k D A G,k D K D,k D K E,k B A B,k I R I,k I S F,k G F F,k G I E,k E S K,k G D J,k I K T]), ([N D E G,N G I L,P A B D,N F O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K T M,k E D S,k A A F,k A D L,k D E A,k D E D,k A A I,k K S K,k B O S,k B R J,k J G F,k E E G,k F A B,k F L T,k F Q T,k J I K,k J S T,k A J R,k E L J,k B O Q,k G D D,k J O O,k D E M,k J D G,k B D T,k A J Q,k D K T,k D S A,k F I F,k E J G,k K I T,k B D F,k E I M,k J M Q,k J O B,k J S E,k B D G,k F I I,k A O S,k J A L,k J A Q,k D G R,k D E T,k K T Q,k A O A,k A T E,k D F F,k A O D,k A O I,k G R L,k I R L,k E E S,k E E T,k J A I,k A F G,k K T S,k G L A,k E M O,k G G S,k K T R]),
  ([N J M O,P E F L,P O Q S,P D G O,N G I L,P D E M,P D E G,P B D J,P A B D],[k A A A,k A A G,k A A L,k A A M,k A A O,k K S L,k K B E,k A A F,k K S K,k B R J,k F A D,k J T F,k E E G,k A J R,k G D D,k G G S,k F J T,k A J Q,k A I R,k I B Q,k J M Q,k E M O,k I R G,k D T R,k E D Q,k I J A,k J M R,k J S O,k E E J,k K A G]), ([P E F L,P B D J,N B D G,P A B D,N F G L,P D E I,N G I M,N G I L,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k A B B,k A O D,k E D S,k A A F,k A A I,k B S E,k K S K,k A B A,k A M S,k F M J,k E B R,k A J R,k F J M,k A M R,k E J I,k A J Q,k E I D,k E M T,k A B R,k E M K,k E M L,k E M M,k E M O,k A M B,k I G Q,k E S I,k E I G,k E I I,k J O A,k J O B,k I A J,k A M J,k B G T,k B I E,k I E S,k D G Q,k D G R,k E E S,k A I G,k L A A,k J S E,k E E M,k I E T,k J M T,k J R A,k I S B,k E L B,k K A K,k E D R,k F A F,k J Q E,k J S Q,k D T M,k G J Q,k J L Q,k I J I,k D G O]),
  ([P O R S,P F G R,P D F G,P B D J,P A B D],[k A A A,k A A G,k A A M,k A A O,k A J D,k B A B,k A J K,k A J Q,k E M K,k E M O,k E I I,k J S Q,k F A F,k I J E,k G J Q]), ([P B F G,N F G L,P A B D,P D E G,N G I L,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k A G T,k E D S,k A F A,k A A I,k B A B,k B S E,k K S K,k A G S,k E R G,k F D R,k G L A,k A F F,k A J R,k E L J,k F J M,k E M F,k E J I,k A B B,k A F I,k A J Q,k D F F,k E I D,k E M T,k A B I,k A E K,k E M K,k E M L,k E M M,k E M O,k I G Q,k E Q K,k E I G,k E I M,k J O A,k J O B,k E I Q,k J R D,k G O I,k E Q L,k E Q M,k B G T,k B I E,k E O F,k L A B,k I M L,k D A O,k B I F,k F E K,k D Q M,k D Q O,k D Q Q,k G Q K,k G R G,k L A D,k D T R,k E G O,k J M T,k E E M,k F A B,k J S E,k G G S,k I B Q]),
  ([N O R S,N F G L,P A B D,P D E G,N F O R,P E G I,N B F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D K T,k D S A,k K S A,k A G T,k A F B,k D A G,k D K E,k E D B,k E D S,k A A F,k A A I,k A F D,k F J M,k E R G,k F F J,k E L B,k A O F,k J I R,k E I E,k E J G,k B J E,k B O T,k B D F,k D K G,k F J O,k B B I,k B D G,k B A A,k E I G,k E I M,k J M T,k J O B,k A F K,k J M I,k E Q F,k G F G,k D K R,k J R D,k E S G,k E S J,k E S K,k I A I,k I E S,k E E M,k E E T,k F A B,k J S E,k B A Q,k I K T,k I B Q,k D R F,k I S E,k G G S,k D A O,k G K S,k F E K,k D I O]), ([P G I M,P A B E,P B E F,P E G I,P D E G],[k A A A,k A A L,k A A M,k K S L,k I A I,k K S K,k A J R,k F J M,k E I D,k E S I,k F K K,k G F B,k I O G]),
  ([N E F L,P K R S,P D F I,P O R S,P E G I,P D E G,N J O R,N F G L,N B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k A O A,k D T S,k E D B,k E D S,k D D O,k A A I,k B A B,k G A K,k G D D,k K S K,k B T S,k F E K,k B O I,k A J K,k J O A,k B R J,k F J M,k D I O,k A J Q,k F K M,k E I E,k E O J,k E O K,k L A G,k D R D,k D R L,k E E M,k I F E,k F M I,k E I I,k B B B,k F J R,k E O L,k J T Q,k E E R,k I L E,k I T D,k E S K,k D J K,k A B R,k G E K]), ([P K R S,N B E G,P A B F,P O R S,N B F L,P G L Q,N I R S,N F G L,P D F I,P E G I,P D E G,N J O R,N E O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k A G T,k L A I,k D M K,k D Q B,k A T E,k A A F,k B A B,k G A K,k G D D,k K S K,k A O D,k A I J,k A O I,k D K O,k A J K,k J O A,k B R J,k F J M,k J A R,k A J J,k E I D,k E I E,k I O R,k J M F,k A I K,k J B B,k D K R,k F I I,k I Q F,k I S B,k E E M,k I E T,k F M I,k E I I,k E Q D,k F G O,k A F E,k J T Q,k D K L,k E E R,k J A G]),
  ([N B D J,N E O R,P E G I,N F G L,P O R S,N F O R,P A B F,N B F L,P G L Q,N I R S,P D F I,P D E G,N J O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k D I K,k D T S,k E D B,k E D S,k A T E,k B A B,k K S K,k F F J,k G K T,k B A D,k A J K,k F J M,k J O F,k L A J,k E I D,k E I F,k B Q L,k E I M,k F K K,k B Q G,k B Q O,k I M F,k J B A,k J F B,k E S L,k A O O,k D B L,k D I Q,k A B S,k A O A,k G J A,k B T S,k I O G,k G E K,k G I R,k E E R,k D J K,k I T I]), ([N J K T,N B F G,P A B D,P E G I,N F G L,N F O R,P D E G],[k A A A,k A A G,k A A J,k A A M,k A A O,k K D L,k K S L,k A F B,k D A G,k D K E,k A G T,k L A F,k E A B,k E E D,k A T E,k A A I,k J R D,k B S E,k K S K,k A G S,k J S Q,k A Q J,k F F K,k E L J,k E M F,k B O I,k E J I,k D F F,k D F I,k F G D,k B I O,k D G R,k A I I,k F I M,k L A K,k L A D,k A T O,k D K G,k J I L,k B I F])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N J O R,N F G L,P D F I,P O R S,P E G I,P D E G,N F O R,P A B F,N B F L,P G L Q,N B D J,N B F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k A G T,k D I K,k D I F,k D M K,k D Q B,k D T S,k E D B,k E D S,k A T E,k A A F,k G D D,k K S K,k A L M,k A F E,k A I J,k A Q J,k G K R,k E Q A,k F F J,k F F M,k G K T,k D K O,k B R J,k F J M,k A I K,k D K J,k A I S,k A A S,k J O F,k E I D,k E I E,k J O E,k F I M,k L A L,k D K L,k F I E,k D K Q,k L A K,k B B M,k B M D,k F G A,k B K K,k F J L,k B D E,k F K I,k B A O,k B B I,k B F A,k E F K,k B R Q,k L A I,k F J K,k A O D,k I O R,k I S B,k B L M,k I Q F,k J T Q,k E E M,k F G O,k I E T,k E F I,k F M I]), ([N F G L,N G I L,P E G I,P A B D,N F O R],[k A A A,k A A B,k A A L,k A A M,k A A O,k K S L,k A T G,k K T T,k D M K,k E D S,k K S K,k L A E,k F F I,k A J R,k E L J,k A F B,k D A G,k D K E,k L A F,k L A L,k A J Q,k D F I,k G D D,k E Q F,k E M O,k B R J,k E J A,k A F E,k L A M,k B D F,k F L S,k B B I,k A M D,k J O A,k I A B,k D K L,k E E M,k I E O]),
  ([P J O R,P D E F,P E G I,P O R S,N F O R],[k A A A,k A A L,k A A M,k A A O,k K S L,k B D F,k F L S,k G B F,k G D D,k J S Q,k B B I,k B B D,k B O A,k B R J,k F E Q,k J O A,k A L T,k B D D,k K B M]), ([P D F I,P G L Q,N B E G,N I M Q,P A E F,P O R S,P K R S,P F I M,N G I M,P F G L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K D L,k K S L,k D T S,k A A F,k B A B,k G D D,k J T I,k K S K,k A J K,k E E O,k E G A,k F J M,k A J Q,k F K M,k I F E,k E I D,k E I E,k F M I,k F K K,k B Q J,k E I I,k J D S,k F J R,k J T Q,k E E R,k I L E,k I M E,k E S K,k E S L,k A B R,k G J A,k I O I,k I T D,k B T S,k D J K,k G E K]),
  ([N E I M,N D F I,N A D F,N B E G,P G L Q,N I M Q],[k D J K,k I S D,k G D L,k B T S]), ([P G L Q,P A E F,P O R S,P D E I,N G I M,P I L R,N A D F,N B E G,N I M Q,N B D F,P K R S,P F I M,P F G L],[k A A A,k A A L,k A A M,k A A O,k K S L,k L A R,k G D D,k K S K,k D A T,k L A S,k E E O,k A J R,k F J M,k I E T,k F K M,k E I E,k F M I,k E I I,k J F A,k F J R,k J T Q,k E E R,k I M A,k I T D,k E S L,k G J A]),
  ([P E G L,P A G I,P D E F,P O R S,P D E G],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k E D S,k G S E,k A A F,k G D D,k K S K,k E G A,k A J M,k F J M,k I A J,k E I D,k A M G,k F K K,k I M J,k F M I,k I O I,k E S L,k E I I,k B B D,k F E L,k B B B,k G E I,k G J A]), ([P B D J,P D J O,P O R S,P A B D],[k A A A,k A A M,k A A O,k K S L,k G J Q,k K S K,k F A F,k A J R,k E I I,k A J Q,k E M K]),
  ([P K O R,N B E G,P G L Q,N I M Q,P F J O,P I M O,P F I M,P D E I,P O R S],[k A A O,k K S L,k F A F,k F M I,k K S K,k I E T,k I F E,k G K A,k L A S]), ([N G I M,P K R S,P O R S,P F G L,P E G I,P A B D,P D F O,N J O R,P D E G,N G I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k A G T,k E D S,k A A F,k B A B,k G A K,k G D D,k K S I,k B F M,k E E G,k A T B,k J O A,k E E O,k E G A,k A J R,k E L J,k F J M,k E F Q,k D D E,k A J F,k E I D,k A I B,k F K K,k F I E,k K A Q,k I Q G,k K A K,k A F T,k E E L,k L B A,k D T M,k J E M,k A K B,k L B B,k G K T,k D J E,k J D K,k L B D,k E I I,k E R M,k F E L,k L A T,k G E I]),
  ([P G I M,P D E F,N G I L,P D E G,P O R S,P E G I],[k A A A,k A A B,k A A L,k A A M,k A A O,k K S L,k I A I,k D T S,k E D S,k K S K,k A M G,k A Q J,k A J R,k F J M,k F M I,k E I D,k E I I,k F K K,k I M J,k B B D,k F E L,k F F S,k I O G,k E S L,k F D D,k B B B,k D L Q,k G J A,k G O Q,k G E G,k G K O,k D A J]), ([P O R S,N G I L,P E G I,P A B D,N F O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K T T,k L A O,k D T S,k E D S,k A A F,k A A I,k B A B,k G D D,k K S K,k F F J,k B F E,k A T B,k E G A,k A J R,k E L J,k F J M,k A J F,k A J Q,k D G D,k E I D,k E I F,k A I B,k F I E,k I Q G,k A F T,k L A Q,k L B F,k J O F,k L B E,k D D E,k D L K,k B Q G,k E I M,k L B A,k E E R,k E M L,k F E M,k I J K,k I M F,k G K T,k G K O,k E S L,k B T S,k A B S,k G I R,k G E K,k I T I,k D J K]),
  ([N E G L,N G I L,P A B D,N F O R,P E G I],[k A A A,k A A B,k A A G,k A A L,k A A M,k K S L,k A Q L,k K T T,k L A O,k L B G,k E D S,k A A F,k K S K,k A M T,k D S A,k J I Q,k F F J,k E L B,k A J R,k E L J,k A O B,k A Q B,k D J F,k D T O,k E J G,k A J Q,k A O E,k J B D,k A E R,k G K F,k G K T,k A R F,k E A G,k E M L,k E M O,k E M R,k G E R,k J M T,k J Q T,k I E M,k E Q J,k J B O,k D R A,k G O F]), ([P B D J,N G I L,P A B D,N F O R,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A B B,k K T T,k L A O,k L B G,k L B I,k E D S,k A A F,k A D M,k A A I,k A B A,k D S A,k G S D,k G S E,k F F J,k E E G,k E L B,k E M F,k A B R,k A I O,k E M K,k E M L,k G F K,k E J G,k E S G,k F I D,k E I G,k E I M,k J M Q,k J M T,k B D F,k I A I,k I A J,k E S R,k E S S,k B D G,k E E M,k J M D,k A O S,k F A B,k J A Q,k J S E,k D G R,k K T Q]),
  ([P M O Q,P F G L,P A B D,N O R S,N G O Q,P D G O,N G I L,N J K R,N F O R,P E F J],[k A A A,k A A J,k A A L,k B J B,k K T T,k B K A,k A A I,k B O S,k B J D,k F A B,k F L T,k F Q T,k J O O,k J S E,k B O Q,k A L K,k D E M,k A I G,k F I F,k F I L,k K T Q]), ([N G I L,N F O R,P A B D,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T T,k L A O,k L B G,k L B I,k L B J,k E D S,k A A F,k A A I,k D K T,k D O O,k D S A,k G S E,k F F J,k G L A,k G R K,k E L B,k E J G,k A F D,k A I O,k B E O,k B D F,k A J G,k J G Q,k F I D,k B E R,k B B I,k B D G,k A Q D,k A O S,k A O T,k L B K,k A O K,k J D T,k K T F])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F O R,P A B D,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L B L,k B J G,k E G R,k A A F,k A A I,k K S K,k A T I,k E I R,k A J R,k F J M,k A T F,k E I D,k F K K,k J B L,k E J T,k E K A,k F L T,k F Q T,k J S T,k G D D,k A M E,k I A Q,k A S I,k B D T,k I M R,k I M T,k K I T,k D D J,k J S E,k F E Q,k G S G,k I A F,k J R D,k J B Q,k D R F,k E E T,k B A Q]), ([P G I L,P E F J,N O R S,P A B D,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k E I M,k B J G,k E G R,k A T I,k A A F,k A A I,k A O L,k K R I,k A T F,k E I R,k E L B,k J O B,k F O M,k E L J,k F O J,k J B L,k E J T,k F L T,k F Q T,k J S E,k A M E,k I A Q,k A S I,k G S J,k I M T,k D F G,k D D J,k J F M,k F E Q,k G S G,k I A F,k D R E,k J B Q,k B I D,k D D F,k D L M,k E E S,k E E T,k G G A,k G L M,k G D B,k J E I,k J E J,k E S K,k E F D,k J S K,k J S O,k I L F,k E K D,k D F K,k I L K,k J I M,k D R O,k I K Q]),
  ([P D E F,N A K M,P A B D,N D K M,P F O R,N J K R,N O R S,P F G L,N J M O,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K S L,k I A F,k L B O,k E A A,k E D G,k E E B,k B J G,k A A F,k A A I,k F E Q,k K R F,k J B Q,k J B R,k F E K,k E E G,k E I R,k J O B,k E L J,k E E T,k E G I,k J M Q,k E E S,k J M R,k E E J,k J S D,k K A G,k J S O,k J E J,k J E K,k D F J,k D R E,k D G D,k A G A,k I I T,k I A K,k G G S,k D J I,k D I I,k G K S,k G I J,k B T O,k G E K]), ([P M O Q,P F G L,P A B D,N J K R,N O R S,P F O R,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L B O,k B K A,k E E B,k E I M,k E I O,k B J G,k A A F,k A A I,k B O S,k K R F,k B Q S,k E E G,k E I R,k F A B,k F L T,k F Q T,k J O B,k J O O,k J S E,k B O Q,k A J R,k E L J,k F K B,k J M Q,k D E M,k L B Q,k A J Q,k F I F,k F I I,k D D J,k D D K,k D D Q,k D D R,k I Q F,k I Q G,k I R M,k I Q J,k I T O,k J A K,k A Q G,k D L J,k E G F,k J M D,k E G I,k D G D,k G K G,k J Q D,k J M R,k I A L,k I I R,k E D J,k G G R,k J A O,k J S D,k D I E,k D E R,k I R E,k G I F,k D B T,k D K F,k G D K,k G L A,k A I M,k E M O,k G G S,k J S O,k I I S]),
  ([P E K M,N D K M,P M O R,P B G M,P K R S,N M O Q,N G I L,P G I K],[k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K B E,k A T D,k E S Q,k F I D,k K S K,k F S S,k D E Q,k G L E,k G L F,k F K D,k G F L,k A F O,k A S O,k D A J,k A F J,k G E Q,k G G J,k D K S,k E R L,k I J M]), ([N B G I,P E G L,P M O R,N M O Q,P B G M,N A D E,N D K M,N J K R,N G I L],[k A A A,k A A O,k A F L,k D A J,k D L F,k E I M,k G G I,k G G M,k J M S,k E S K,k D M D,k I L D,k I T A]),
  ([N D K M,N M O Q,N J K R,N G I L,P E G I,P M O R,P A B D,P E F J,P F G L],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k K B E,k B R M,k B K A,k E I M,k J M T,k A A F,k A O L,k B S E,k K S K,k B O B,k J O L,k E D K,k E E M,k B M O,k E E G,k F O M,k E L J,k A T J,k B G B,k I A I,k J S D,k J F K,k D E A,k E E J,k D M J,k J M R,k L B S,k I Q F,k D D J,k E Q Q,k F E Q,k I A E,k L B T,k J S L,k J S O,k G L S,k G M B,k G M M,k E O D,k I L D,k I L M,k I L R,k I S T,k I T A,k D R T,k E G K,k I K R,k J M S,k D Q T,k E E K,k I A D,k K A L,k D F K,k E F D,k J I O]), ([P B G I,N A D K,P E J K,N B E F,P G I M,P F G L,P G L M,P M O R,P J M O],[k A A A,k A A B,k A A G,k A A J,k E D S,k G K G,k F G S,k G M O,k I Q D,k G F E,k B T O]),
  ([P F G L,P E F J,N J K R,P A B D,P E G I,N O R S],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L B M,k L B O,k E I M,k E I O,k A A F,k A A I,k A O L,k B A B,k F M T,k K S K,k L B R,k B Q S,k E E G,k E L B,k J O B,k A O K,k F O M,k A T B,k E I E,k E D O,k E F T,k K B E,k F K B,k J M T,k L D A,k F S S,k A T T,k J O S,k E E M,k E O B,k E S G,k F M B,k F M E,k I J O,k J F K,k G L K,k G F J,k B R F,k D M J,k L D B,k A F O,k A F L,k D A J,k D L F,k D L I,k D L M,k D M G,k G G O,k J M S,k J F E,k B J A,k J R T,k J D T,k D M I,k F F E,k J A J,k D D J,k F I I,k J B E,k G E Q,k E R L]), ([P J M O,P E F J,P A B D,N F G L,P M O R,N J K R],[k A A A,k A A G,k A A J,k A A L,k A A M,k K S L,k E E B,k J M T,k A A I,k K S K,k J S E,k E L J,k E E M,k D F F,k G R L,k I A M,k F G S,k E S G,k I Q D,k G F J,k D B J]),
  ([N E F G,N J M O,P A B D,P E G I,N F G L,P E F J,N G O Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k K S L,k K B E,k A O D,k D I O,k D Q O,k E D S,k A A I,k K S K,k A O A,k E O K,k F A B,k E L J,k B T S,k D F F,k G K T,k I B S,k G G S]), ([P B F G,N F G L,N L M R,P D G O,P O Q S,N J M O,N O R S,P D E M,P A B D,N G I L,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S L,k K B E,k L A E,k E D S,k K S K,k F A D,k A D L,k D E A,k G L A,k A J R,k A D Q,k G G S,k A J Q,k K T R,k E M O]),
  ([P E F J,N J K R,N O R S,P A B D,P E G I],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L B O,k L D D,k E E B,k E I M,k A A F,k A A I,k B A B,k F M T,k J O A,k K S K,k A T E,k E E G,k E L B,k J O B,k A T B,k B J K,k A J R,k E L J,k J M Q,k J M T,k L D E,k F T A,k A J Q,k D F F,k D F I,k E I T,k G R L,k A J B,k F A B,k F L T,k J M E,k A I O,k E M F,k I A M,k F I I,k B G Q,k B I A,k J A Q,k E E S,k E E T,k B I E,k D E T,k D G R,k L D F,k L D G,k A M Q,k E S M,k D A G,k D K F,k J A I,k A B D,k I R D,k I R F,k D K M,k G I A,k G I E,k G F F,k D J M,k G D J,k E S K,k I K T]), ([P J M O,N E F J,P E G I,P M O R,N J K R],[k A A A,k A A J,k K S L,k J M T,k A A I,k K S K,k J S E,k F K D,k E E M,k I O B]),
  ([P E G L,P K R T,P A B D,P J O R,N D K M,N E F J,P G L O,N F M O],[k A A A,k A A B,k A A G,k K S L,k I Q M,k I R A,k B J G,k A A F,k K S K,k E I R,k I L I,k I A Q,k E O E,k D I Q,k G M K]), ([N A D K,N I O Q,N F K R,P I O R,P A B E,P B E F],[k A A A,k A A B,k A A M,k K S L,k G F B,k D T S,k K S K,k I T E,k A J R,k D J M,k A J Q,k G E K,k A B R])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N J K R,N O R S,P E G I,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L D I,k E A A,k E E B,k E I M,k E I O,k B J G,k A A F,k A A I,k K S K,k D D L,k A O G,k B Q M,k E I R,k E L B,k J O B,k A J R,k F J Q,k L D J,k D R E,k F K M,k B J Q,k D R J,k K B E,k E J G,k A J T,k F A B,k F L T,k J G E,k A J S,k G I G,k I A Q,k G G S,k A B K,k D I Q,k D R G,k I M R,k G K T,k J S D,k E E J,k J M R,k E G I,k L D K,k A Q K,k B T S,k D A R,k G G T,k I Q T,k E E T,k L D L,k E S K,k I K T,k I L F,k D J M,k G D L]), ([P A B E,N I L O,P I L M,N D F I,N A D F,P F K R,P B E F],[k A A A,k A A L,k A A M,k K S L,k G D L,k E O M,k K S K,k D J I,k A J R,k F J M,k I O J,k E I D,k F K K]),
  ([N J M Q,N E F J,P J M R,P A B D,N B E G,N E J L,P I L M,N A D F,P F K R,N D K M,N O Q S,N K R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k B O E,k E I O,k D T S,k E D S,k A A F,k K S K,k A O G,k F R E,k F R I,k E B B,k E K T,k F J M,k E J D,k I A Q,k B O S,k B L T,k D I Q,k K A A,k E G Q,k E J J,k E L I,k J M L,k D Q S,k I A O,k L D O,k B T T,k D A E,k I R R,k I S I,k I M O,k G Q M,k E O I]), ([N A B E,N D J M,N B D J,N L M Q,N O Q S,N E I O,N K R T,N E F J,N F J M,N F J O,N B E G],[k A A A,k A A G,k A A J,k A A L,k A A M,k K S L,k B T S,k B T T,k A A F,k A A I,k B A T,k K S K,k I O D,k I Q M,k E K T,k E I D,k E G E,k E G G,k J T B,k K A A,k F J S,k E G Q,k J M L,k I S S,k A R M,k G M G,k D A F]),
  ([N I L O,P I L M,N D K M,P A B E,N A D F,P F K R,P B E F,N E F I],[k L D O,k D Q S,k I A O]), ([N E F J,N O Q S,N K R T,N A D F,P F K R,N B D J,N F J O,P M O Q,P E G I,P J M R,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S L,k D B A,k D B M,k D I R,k I Q L,k B J G,k D T S,k E D S,k A A F,k A A I,k B O S,k A G F,k A B J,k E E S,k A O G,k G K T,k E I R,k F L T,k J T B,k I A L,k I A Q,k F J S,k I M R,k J M M,k E E G,k D R B,k J M K,k L D Q,k F K F,k D R J,k I O B,k I O E,k F L Q,k D A R,k F G K,k L D R,k L D S,k J M L,k E L I,k K A A,k E E Q,k F G J,k F J J,k D J J,k G D L]),
  ([N L O Q,N I M O,P D F I,P J K R,N G I M,N B F G,N E K O,P E F G,N O Q S],[k A A A,k A A B,k A A L,k A A M,k K S L,k E E M,k E G G,k E L I,k D M K,k K S K,k B O S,k I R M,k F K A,k D A G,k K A A,k E Q E,k E E Q,k A F E,k F J J,k D K K]), ([P M O Q,P J K R,P E G I,P A B D,P K O Q,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K I T,k D M K,k E D B,k E D S,k E G R,k A A F,k A A I,k B O O,k F T T,k G A K,k K R T,k A S T,k F Q T,k J T B,k B M A,k J T F,k A J R,k E R O,k F K A,k A S I,k D E M,k F J S,k E J F,k A J Q,k F I F,k J M M,k F K G,k E M L,k G L A,k L D T,k F E M,k D D J,k D D K,k F M O,k I M T,k I Q F,k E E G,k I Q J,k J M K,k D A T,k L E A,k J L M,k J M L,k D K D,k D K I,k I Q G,k A F E,k E G E,k E Q E,k K A A,k D A I,k E G Q,k F M Q]),
  ([N G I M,P E F G,N B F G,P M O R,P J K R,P E J K,P D F I,P E I M,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k E E M,k K B E,k E D B,k E D S,k A A F,k B Q A,k B B I,k K S K,k B L K,k F G G,k F J G,k A S T,k F M K,k B R E,k E F T,k E K T,k B O T,k F K A,k F K I,k B L J,k F M O,k F J O,k J Q J,k F M M,k E F G,k D L M,k K A D,k G K G,k E L G,k E R I,k F G S,k J Q I,k I Q E,k D K L,k D A G,k G D J]), ([P E F J,P A B E,N B F G,P J K R,P D F I,N M O Q,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K B E,k D M K,k E D B,k E D S,k A A F,k B Q A,k A O L,k B B I,k F E M,k F M T,k F O D,k K S K,k F O E,k A S T,k B R E,k E J T,k E K T,k B O T,k A O K,k F O I,k D D J,k E I D,k I J L,k J B J,k F J O,k E O R,k F M K,k F M O,k E I G,k A E T,k D L Q,k K A D,k E L G,k J Q I,k D J K,k L E D,k I Q D,k I Q F,k F G S,k J B F,k G K G,k E R L,k D A J,k G D T]),
  ([N E F J,P D F I,P M Q S,P M O R,N J R S,P E G I,N M O Q],[k A A A,k A A B,k A A G,k A A J,k K S L,k K B E,k D T S,k E D S,k A A F,k K S K,k A O G,k E F T,k F K D,k I O B,k I O D,k E E M,k D E A,k F J G,k F F L,k D R D,k J Q I]), ([P D F I,N B F G,P J K R,N M O Q,P M O R,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K B E,k E D S,k A A F,k B Q A,k B B I,k K S K,k B R E,k E F T,k E J T,k E K T,k B O T,k F K A,k F K D,k F K I,k F J O,k J B J,k E I G,k K A D,k E L G,k L E F,k E S O,k F D F,k F E M,k L E E,k A E Q,k D D J,k A B D,k A B G,k D A G,k D A J,k I Q E,k G K G,k F G S]),
  ([N A B E,P G L M,P F G L,P M O R,P J M O,P J K R,N G I L,N B E G],[k A A A,k A A B,k A A J,k A A M,k K S L,k A B G,k B T S,k E D S,k K S K,k D A J,k F K D,k G K G,k I O D,k F G S,k F D F,k I Q E,k B T O]), ([P E F G,N G I L,P M O R,P J M O,P M Q S,P G L M,P F G L,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k I Q E,k I Q G,k E D B,k E D S,k G A A,k K S K,k F G S,k A S T,k E I D,k I J L,k G K G,k F M O,k J B F,k D A J,k D L Q,k E R L,k G D T]),
  ([N O R S,P A B D,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L D M,k E D S,k A A F,k A A I,k K S K,k B B I,k K I T,k E L B,k A J R,k E R O,k F J M,k F K A,k F K I,k B Q A,k A J Q,k F K J,k B J K,k B M A,k B O T,k E M L,k B M T,k F J O,k G K T,k G L A,k F O S,k E I G,k F K L,k L E B,k B R E,k E D O,k E F T,k E I T,k E J T,k E K T,k L E G,k F K D,k J B L,k K A D,k A J D,k B B O,k E L G,k D A S,k L E I,k L E J,k G D L,k D D J,k A B K,k F E M,k D I Q,k I O B,k I O D,k E O M,k E E M,k D A Q,k I Q R,k F F L,k D J K,k J Q I]), ([P A B D,P E G I],[k A A A,k A A J,k A A L,k A A M,k A A O,k K S L,k L B M,k L E K,k A A I,k K S K,k F K R,k F O Q,k G D D,k A J R,k E L J,k A K E,k I D Q,k D D Q,k B E Q,k B R J,k A K K,k D G D,k E I I,k B E S,k J E S,k K A E,k B B S,k J S Q,k F K A,k F E Q,k J O A,k K B M])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P B D F,N E F J,P O R S],[k A A A,k A A M,k A A O,k K S L,k K S K,k F A J,k F A L,k E I I,k J S Q,k F E J,k D R M,k G Q F]), ([N E F J,N D K R,N G I M,P I M O,P O R S,N A B D,N I M Q],[k A A A,k A A B,k A A L,k A A M,k A A O,k K S L,k L E M,k D D E,k D T S,k E D S,k K S K,k B S R,k B S T,k A O G,k G D Q,k F J M,k A J Q,k D R D,k E I E,k I F E,k I L E,k A M K,k E E R,k E I I,k J T Q,k F B K]),
  ([N J K R,P I M O,P E G I,P O R S,P G L M,P J M O,P I L M],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k L E L,k E E B,k E I M,k A A F,k B S E,k J O A,k K S K,k A A Q,k B S F,k B S G,k B S K,k B S L,k J T I,k A J R,k F J M,k F E K,k F F O,k F F R,k A J Q,k E I D,k B T O,k J S B,k B I A,k D D E,k F K K,k E F A,k G D Q,k L B A,k K A Q,k A E L,k K A K,k F D B,k D T M,k A M L,k L E O,k F D E,k F D G,k E I G,k E I I,k J S Q,k A M J,k F E J,k I E Q,k I E S,k J E M,k J E O,k D B J,k D Q L,k J L Q,k E B M,k I F G,k I F S,k I F E,k G Q G,k D R D,k G D I]), ([N M O R,P J M O,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K S L,k L E L,k D T S,k E D S,k A A F,k B R J,k K S K,k B S F,k B S G,k A Q J,k E G A,k E K A,k E L B,k A J R,k F F J,k F F Q,k A J Q,k L B F,k E E M,k L E Q,k B B I,k F F T,k F J T,k I M F,k F K I,k B Q L,k F D D,k B O J,k E F J,k B O K,k G O O,k J O F,k G D Q,k D D E]),
  ([N M O Q,N L M Q,N K R T,P M O R,N E F J,N J R S,P E G I,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S L,k L E L,k L E F,k E I O,k D T S,k A A F,k B Q A,k K S K,k B S G,k E L G,k A Q J,k E K T,k B O T,k F F T,k K A D,k F J O,k E F G]), ([P J K R,N G I M,P M O R,P E G I,N F J L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L E L,k D T S,k A A F,k A A I,k B Q A,k B B I,k G A A,k G A K,k K S K,k B S F,k B Q D,k E I D,k F A K,k F K A,k F K I,k F E M,k F J S,k B S R,k B T A,k A O G,k A O O,k I M R,k D R O,k E E G,k F K O,k L E S,k F L T,k J M M,k J T F,k I A O,k D R B,k D Q S,k F J J,k J M L,k E E Q,k E L I,k K A A]),
  ([N G I M,P J M O,P E G I],[k A A A,k A A B,k A A G,k A A J,k K S L,k L E R,k B J G,k A A F,k A A I,k K S K,k E I R,k F K D,k B B R,k L E T,k J M T,k J S E,k E E M]), ([P J M O,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S L,k L E L,k L E R,k L F A,k E D S,k K S K,k A A Q,k B S F,k B S G,k F K D,k F E K,k I A I,k I O B,k B T O,k F B S,k G L K]),
  ([N B D F,P E F I,N G I R,N A B D,P I O R,P E F J,N D K O,N O R S,N J K R,N G I L,P F G O,N D J L],[k A A A,k A A G,k A A J,k A A M,k A A O,k B S Q,k B T A,k E E B,k E I M,k B S F,k A A I,k B A B,k I B M,k F E K,k F E Q,k G S F,k J O B,k J S D,k J R D,k E D J,k J M R,k E D Q,k E G I,k I E R,k I F D,k D B J,k D Q L,k G D I,k G E T,k J M F,k E Q M,k D R R,k G R B,k I G A]), ([N F G L,P B D I,N I O Q,P I O R,P D E L,N Q S T,P K R S,N G I R,N I R S,P E F J,N E F G],[k A A M,k A A O,k D B J,k D Q L,k G F A,k J M F,k E Q M,k E B O,k G R B,k I F T]),
  ([P D F I,P E F J,N O R S,P O Q S,N G I L,N J K R,N I M O,P I O R,N Q S T,N G I R,P F G O,N B K M,N A B D,N D K O,N D J L,N D K R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k B R R,k I L F,k E E B,k E I M,k A A F,k B S F,k B S G,k B S L,k A M G,k J O B,k E E G,k F E K,k F E O,k F E Q,k D K M,k D R E,k J M Q,k J R D,k I A E,k L F D,k A D S,k G O D,k L F E,k J B O,k E G I,k J M R,k D Q I,k I B K,k K A G,k D T R,k J Q D,k J E G]), ([P E F J,N J M O,N J K R,P B D J,N G I L,P O Q S,P I O R,N I M O,N G I R,P F G O,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k K B E,k E I M,k B J G,k A A F,k B S F,k B S I,k B S L,k A A I,k B L R,k B R J,k F E G,k F M A,k G D B,k E E G,k E I R,k F E Q,k J O B,k E I G,k G D D,k B T M,k I A F,k I A K,k J M Q,k G O E,k F D A,k F D B,k I K T,k L F F,k D B S,k A G B,k D O F,k A D A,k J E J,k G F A,k J S O,k E Q M,k K A G,k G R D,k E A F,k I B R,k J M R,k E B L]),
  ([P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K S L,k L E L,k L F B,k B J G,k D T S,k E D S,k E G R,k A A F,k A A I,k K S K,k B S F,k B S G,k K B E,k E I R,k F E K,k F F J,k B R J,k F E F,k F L T,k B K E,k G D D,k A M E,k B T M,k I A I,k I A Q,k G S I,k B G R,k D D D,k L E T,k E E T,k G D Q,k E I M,k J O A,k J O B,k F D B,k B I A,k E E S,k I K S,k B I E,k D Q O,k L F G,k A O G,k D R J,k D R E,k G O A,k I L F,k B S R]), ([N B D F,N A B D,P G I O,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L F I,k B S Q,k B S S,k B S T,k E D B,k E D S,k A T L,k A A F,k A A I,k F I T,k I A M,k I F B,k F J M,k A J Q,k A S T,k F I O,k F L T,k E I D,k E I T,k E J T,k F B T,k F J E,k F I S,k A E L,k D B O,k G D M,k A R B,k D T B,k D T Q,k F J D,k F J F,k E I I,k E K O,k F M I]),
  ([P J M O,N A B D,P K R S,N E F J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k L F I,k A A F,k B S L,k A A I,k G A K,k B S E,k K S K,k A M R,k J O A,k J O B,k J S E,k A J R,k F J M,k D R D,k D S M,k D S O,k E J T,k F K M,k E I D,k A T J,k L F J,k F K K,k F A M,k L E M,k J B L,k A O R,k E L B,k D B O,k D S J,k D R T,k J F K,k J M S,k F B A,k D T Q,k E B M,k G G E,k G G K,k I G M,k G E S,k G R F,k E Q M]), ([N A B D,P K R S,N E F J],[k A A A,k A A J,k A A L,k A A M,k A A O,k K S L,k L F I,k L F K,k A A I,k G A K,k K S K,k D R J,k K B E,k J O A,k J O B,k F E F,k D S M,k D S O,k G O A,k L F J])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P B E I,P J O R,N E F J,P K R S,N D K M,P E I M,N B D J,P E I O],[k A A J,k K S L,k L F L,k G M L,k G O M,k A A I,k K S K,k E O D,k I L I,k I L T,k D R L]), ([N G I L,N B E I,N A D F,N D F G],[k L F I,k A Q M,k D I T,k A Q L,k G D G,k D A A]),
  ([N D K R,N A D F,N L O Q,N B D J,P E G L,P L O R,P F L O,P D E L,P J L Q,P L Q R],[k L F I,k I L L,k I L B,k I L Q,k D J T,k G L O,k G F S,k B T R]), ([P M O Q,P K R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k L F I,k L F L,k B J G,k E G R,k A A F,k A A I,k B O S,k F T T,k G A K,k B S E,k J T I,k B R J,k K R T,k A M R,k D D S,k E I R,k F A B,k F E F,k F L T,k F Q T,k B O Q,k B J K,k J O A,k J O B,k J S E,k G D D,k A J R,k E L J,k A M E,k I A Q,k D E M,k D S M,k D R E,k D S O,k B K F,k D R J,k F K L,k F K M,k A O O,k D I Q,k D R G,k D R I,k F I I,k G O I,k I A M,k A T M,k E J G,k A J T,k G I G,k B E F,k J F E,k J S D,k J A Q,k A D O,k D F F,k J F M,k A J S,k E A Q,k D R Q,k D G R,k G G S,k A R O,k L F M,k L F O,k J D B,k J E B,k E K G,k E K I,k J F J,k A L J,k D T K,k A I D,k L F Q,k E O D,k E S K,k G L R,k B T R,k G F B,k G F T,k I T F,k D J T]),
  ([P A B E,N A D K,N M O Q,P G I O,P F G M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L F I,k D T S,k E D B,k A A F,k K S K,k A M R,k A S T,k E J T,k A J R,k F J M,k G F I,k D D K,k A J Q,k E I D,k A G G,k A B R,k F K K,k F I E,k G E K,k J B L,k D I T,k L F O,k G E J,k G F D,k I F B,k D T B,k A R D,k F J D,k D T Q,k E I I,k F J F,k F M I,k E L B]), ([P D F G,P O R S,P B E I,N E F J,N B D R,N M O Q,P G I O,P G I M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k L F I,k E D B,k A J D,k F I T,k I A M,k I E L,k I F B,k A A F,k B A B,k K S K,k A S T,k E A J,k F L S,k F M I,k E J T,k A J K,k F J M,k D R M,k E I I,k F I S,k E I D,k B B B,k F J D,k D B O,k F K K,k I M J,k D T B,k G M R,k A E O,k E S L,k G O R,k G I S,k G D S]),
  ([N K O R,P O R S,P A E G,N B D R,P B E I,N B D K,N F K R,N I M R,P F G L,P G L R],[k A A A,k A A B,k A A L,k A A M,k A A O,k K S L,k G Q O,k J E T,k E I I,k D T S,k K S K,k B L R,k G K Q,k A J R,k F J M,k F J R,k F D K,k E I D,k E I E,k F K K,k J T Q,k E A M,k E J E,k G M L,k G M R,k J F G,k I M J,k G M S,k A E O,k E S L,k G O R,k G O S,k G I S,k D T B,k G D S]), ([P O R S,N B D K,P B E I,N M O Q,P G I M,N F K R,N B D R,P G L R,N B D F,N E F J,P G I O],[k A A A,k A A G,k A A L,k A A M,k A A O,k K S L,k L F I,k D G A,k L F T,k J F D,k A A F,k K S K,k D F F,k E J T,k F J M,k E I D,k F K K,k G Q S,k J B L,k A E M,k D B O,k D I M,k L G A,k B E A,k F M I,k J D D,k A M F,k E A J,k G M L]),
  ([P D K R,P K R S,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L F I,k A M O,k L F L,k L F R,k B J G,k E D B,k A A F,k A A I,k B Q T,k E S K,k F D B,k G A K,k K S K,k A M R,k A M M,k K B E,k A S T,k E I R,k E J T,k B Q S,k J O A,k J O B,k A J R,k E L J,k F J M,k E O I,k F K B,k D R D,k D S M,k D S O,k F K M,k E I D,k A T J,k J F D,k J F E,k F K K,k L F S,k J B L,k J B M,k A Q M,k D B O,k D S K,k A Q L,k A Q T,k J Q A,k D A A,k D A E,k D T M,k L G B,k E A Q,k E L B,k B L K,k F D Q,k F K D,k J F K,k A R Q,k A O Q,k D T Q,k G M Q,k D R T,k G F G,k G Q R,k G G F]), ([P M O R,N B D F,N M O Q,N D K R,P F M O,N F K R,P F G M],[k A A G,k L F I,k K B E,k I L M,k J F K,k A A F,k J F T,k D T Q,k E J T,k G L T,k J B J,k D I T]),
  ([P K O R,P D F O,N E F J,P O R S,P A B D,P E I M,P B E I,N D K R,P J M O],[k A A M,k A A O,k K S L,k A M K,k F A F,k K S I,k A K L,k I F F,k A J Q,k D R K,k I L S,k G M F,k E M O,k G J Q,k J S Q,k A K B,k D R M]), ([P E I M,P B E I,N D K R,N E F J,P A B D,P O R S,P J M O,P F M O],[k A A A,k A A B,k A A L,k A A M,k A A O,k K S L,k L E M,k D T S,k K S K,k G M A,k F D K,k A J R,k F J M,k A L B,k A J Q,k E I E,k L G F,k E I I,k E M K,k F J R,k G M F,k J T Q,k I L S,k E J E,k D R K,k I L G]),
  ([N E I M,P O R S,P G I M,N I M R,N M O Q],[k A A A,k A A G,k A A L,k A A M,k A A O,k K S L,k E A M,k E A J,k K S K,k J D D,k F J M,k G B Q,k E I E,k E I I,k J T Q,k F J R]), ([P K R S,N E F J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k L F I,k L F L,k L F R,k L G D,k A A F,k G A K,k J T I,k K S K,k A M R,k D D S,k K B E,k E F T,k E J T,k J O A,k A M L,k A J R,k E L J,k F J M,k D R D,k D S M,k F K M,k I L J,k E I D,k A T J,k J F D,k A M I,k B D Q,k I A J,k I A M,k J B L,k D F F,k D S J,k J M S,k D T L,k J D T,k L G E,k E L B,k L G I,k L G G,k L F O,k E R M,k E R Q,k E I I,k J S Q,k F A F,k D R M,k G K A]),
  ([P O R S,P J K R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k L F I,k K I T,k E D B,k A A F,k B B I,k G A K,k G D D,k K S K,k A S T,k B Q L,k E K A,k A J R,k F J M,k F K A,k F K I,k I M F,k B Q O,k E I J,k A J Q,k B M B,k E I D,k B O J,k E S L,k F D D,k B E B,k I D Q,k I E I,k K A B,k F K K,k B O K,k G I T,k G O R,k F K R,k F L K,k J B L,k J G L,k D S Q,k A Q M,k D B O,k D I T,k D T B,k A Q L,k G D S,k G E J,k G J B,k G I S,k D A A,k B F Q,k G M R,k J O F,k E A M,k D S M,k J G J]), ([P G I M,P B E I,N E F J,N E I M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L F I,k L G J,k B J G,k A A F,k A A I,k F S D,k K S K,k E I M,k E I R,k E A L,k A J R,k F J M,k E R O,k F A K,k F K A,k L G K,k A J Q,k B M B,k E I D,k E L B,k B Q D,k K A B,k K A A,k F S A,k F J S,k E A M,k A R Q,k E A J,k E T A,k F J A,k F L T,k J T F,k A B L,k B S Q,k I A Q,k E A O,k E L I,k E M L,k D R G,k F S E,k J M L,k F L O,k D B F,k D S I,k G L Q,k I A R,k E A E])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P B E I,N E I M,N E F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k L F I,k L G J,k L G L,k D T S,k E D S,k A A F,k K S K,k E I M,k D S L,k D S M,k F J M,k B B I,k F A K,k F K A,k L G K,k B L B,k B M B,k F K I,k E L B,k B L D,k B Q D,k B O T,k F J S,k F J O,k J M K,k J M M,k E I G,k E K T,k K A D,k E L G,k J Q B,k J Q I,k I M M,k F I R,k G Q L,k B S Q,k E O I]), ([N E I M,N E F J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K S L,k L F I,k L G J,k L G M,k E D S,k A A F,k K S K,k E I M,k A E S,k D A B,k D J J,k D J K,k D J L,k F J M,k B B I,k E R O,k L G K,k F S D,k B M B,k F K I,k E L B,k D J A,k B Q D,k B L J,k G D G,k F J S,k F I R,k F J B,k J M M,k D L M,k E K T,k J Q J]),
  ([N G I M,P E I M],[k L F I,k A Q O,k A Q R]), ([N M O Q,N B E I,N E F J],[k A A A,k A A G,k A A L,k A A M,k K S L,k L F I,k K B E,k L G J,k L G O,k A A F,k K S K,k A E S,k E I M,k L G Q,k E J T,k A J R,k F J M,k E R O,k L G K,k A T L,k F S D,k E I D,k E L B,k B L I,k F K K,k F K D,k D L M,k J B L,k I O E,k L F O,k D A A,k I A M,k L F S,k E S G]),
  ([P A B E,P D E L,N A D F,P F L M,N I L M,N K R T,N O Q S,N D F G],[k A A G,k A A J,k A A L,k K S L,k L F I,k G D G,k A A F,k A A I,k D J B,k E J T,k F S E,k B O S,k E K R,k K A A,k E K B,k F I J,k F K O,k D J S,k G F S]), ([N B E I,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S L,k L F I,k L G J,k L G O,k L G R,k B J G,k A A F,k A A I,k K S K,k D D S,k E I M,k L G Q,k B O S,k J T F,k E I R,k F A B,k F L T,k G B I,k A J R,k E R O,k F A K,k F K A,k B O Q,k G I L,k I A M,k I A Q,k A J Q,k F K L,k A B L,k B S Q,k D A S,k L F O,k A O O,k D R G,k E M L,k J B L,k J D B,k D R O,k E K F,k F L O,k F T D,k D B G,k A I D,k F I K,k L G S,k B T R,k D A D,k G L O,k A R E,k D T J,k A Q S,k F L I,k F S E,k E K B,k E K R,k K A A]),
  ([P M O Q,N B D J,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S L,k L F I,k L F R,k L G O,k L G T,k B J G,k A A F,k A A I,k B O S,k F T T,k K R T,k E I M,k J T F,k L G Q,k G M F,k E I R,k F A B,k F L T,k J T B,k B J K,k E R O,k F K A,k F L Q,k G I L,k I A Q,k F J S,k D R J,k A B L,k D R G,k F K F,k E J D,k K A A,k E K R,k E L I,k F S E,k F L O,k J M L,k D B F,k G L Q,k D S I,k A R L,k I A R]), ([P A B D,N E F J],[k A A A,k A A G,k A A L,k A A M,k A A O,k K S L,k L G J,k L G O,k L G T,k A A F,k K S K,k E I M,k F D M,k A J R,k F J M,k F K A,k L G K,k A J Q,k B J K,k B M B,k E L B,k E M L,k B O T,k F D L,k G M F,k L I A,k F J O,k E I T,k E K M,k E I G,k F K D,k K A D,k D R K,k G M Q,k E K Q,k G Q Q,k I M Q,k E O I]),
  ([N E F J],[k A A A,k A A G,k A A J,k A A L,k A A M,k K S L,k L F I,k L G J,k L G O,k L G T,k L I B,k A A I,k K S K,k E I M,k L G Q,k F D M,k F A K,k B S Q,k L F J,k I A M,k D S O,k F L T,k B L I]), ([P M O Q],[k A A A,k A A G,k A A J,k A A L,k A A M,k L F I,k L I D,k A A I,k A M R,k F L T,k D D K,k F E M,k I A F,k J O B,k J S E,k D S O,k J B Q]),
  ([N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D L,k K S L,k L F I,k L I D,k L I E,k E D S,k A A F,k A A Q,k B S F,k B S L,k A A I,k B S E,k A M R,k A O L,k E J T,k F E K,k F E L,k F E M,k F E Q,k B T Q,k F E S,k E I G,k E I M,k J O A,k J R D,k G L K,k J B L,k F D I,k F D J,k D R D,k D S M,k D T A,k F D A,k F D B,k D B O,k D S J,k A T J,k J D D,k I E Q,k A B T,k J M S,k J F L,k J E L,k G F A,k E B M,k J S Q,k E Q M,k I F R,k I G M,k E K O,k G R F,k I L O,k G G E,k D T Q]), ([],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k K S L,k L F I,k L I D,k L I E,k L I F,k A A F,k A A I,k K S K,k A M R,k A O L,k F M T,k K B E,k E J T,k E L J,k A M S,k D D K,k E I D,k F E L,k F E M,k F E Q,k F E R,k E I G,k E I M,k J O A,k J R D,k J B J,k F E T,k D S M,k D T A,k A Q M,k D B O,k D I T,k D S J,k J D D,k B G O,k A Q L,k A B T,k A E R,k J M S,k E A J,k G F A,k G F J,k E O K,k B J A,k E Q L,k E S I,k E S K,k D A A,k G Q J,k I A M,k G M A,k J E L,k D F F,k J S Q,k J D T,k E K O,k I L M])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15)))) (.node (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18))) (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have he11 : EvalCl fn [N R S T] := ⟨N R S T, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 13 14 15 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2.main
