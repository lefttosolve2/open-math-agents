import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2473 original clauses, 450
learned clauses, 14101 unit-propagation hints, max 85 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [P O R S], [P R S T], [P J K M], [P M Q R]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D G, .m3T A B D G, .m1F A B E F,
  .m2T A B E F, .m3T A B E F, .m1F A B E G, .m3F A B E G, .m1F A B E I, .m1F A B E L, .m2F A B E L, .m3F A B E L,
  .m2T A B F G, .m1F A B F I, .m1F A B F L, .m3F A B F L, .m3F A B I L, .m1T A D E F, .m2F A D E F, .m3F A D E F,
  .m3T A D E F, .m3F A D E G, .m3T A D E G, .m3F A D E I, .m2F A D E L, .m3F A D E L, .m3F A D F G, .m3F A D F I
]
private def sp1 : List (OrigSpec) := [
  .m1F A E F I, .m2F A E F L, .m3F A E F L, .m3F A E G I, .m3F A E G K, .m3F A E G L, .m2F A E I L, .m3F A E I L,
  .m3F A E K L, .m1F A F G I, .m3T A F G I, .m3T A F G J, .m3T A F G M, .m3F A F I L, .m1F A G I L, .m3F A I J L,
  .m3F A I K L, .m3T A J K M, .m1F B D E F, .m2F B D E F, .m2T B D E F, .m3F B D E F, .m1F B D E G, .m2F B D E G,
  .m3F B D E G, .m2F B D E I, .m3F B D E I, .m1F B D E L, .m2F B D E L, .m3F B D E L, .m2F B D E Q, .m3F B D E Q
]
private def sp2 : List (OrigSpec) := [
  .m1F B D F G, .m1T B D F G, .m3F B D F G, .m3T B D F G, .m1F B D F I, .m3F B D F I, .m3T B D F I, .m1T B D F J,
  .m1T B D F K, .m3T B D F K, .m2F B D F L, .m2F B D G I, .m3F B D G I, .m2F B D G J, .m3F B D G J, .m3T B D G K,
  .m3T B D I J, .m3F B D I K, .m3F B D I L, .m2T B E F G, .m3T B E F G, .m2T B E F I, .m1F B E F L, .m3F B E F L,
  .m2F B E G I, .m2T B E G I, .m3F B E G I, .m3F B E G L, .m1F B E I L, .m2F B E I L, .m3F B E I L, .m3F B E I Q
]
private def sp3 : List (OrigSpec) := [
  .m3F B E L Q, .m1F B F G J, .m3T B F I J, .m3F B F I K, .m2F B F I L, .m3F B F I L, .m3F B G I K, .m1F B G I L,
  .m3F B G I L, .m3F B I J K, .m3F B I J L, .m3F B I L Q, .m3F B L M Q, .m1F D E F G, .m1T D E F G, .m2F D E F G,
  .m2T D E F G, .m3F D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2T D E F I, .m3F D E F I, .m3T D E F I,
  .m1F D E F J, .m1T D E F J, .m2F D E F J, .m2T D E F J, .m3F D E F J, .m3T D E F J, .m1T D E F K, .m2F D E F K
]
private def sp4 : List (OrigSpec) := [
  .m3F D E F K, .m3T D E F K, .m1T D E F L, .m3F D E F L, .m3T D E F L, .m1F D E F O, .m2T D E F O, .m3T D E F O,
  .m3F D E F Q, .m1F D E G I, .m1T D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m1F D E G J,
  .m1T D E G J, .m2T D E G J, .m3F D E G J, .m3T D E G J, .m1T D E G K, .m3T D E G K, .m2F D E G L, .m3F D E G L,
  .m3T D E G L, .m1F D E G O, .m1T D E G O, .m2T D E G O, .m3T D E G O, .m3F D E G Q, .m1T D E I J, .m2T D E I J
]
private def sp5 : List (OrigSpec) := [
  .m3T D E I J, .m1T D E I K, .m2F D E I K, .m2T D E I K, .m3T D E I K, .m1F D E I L, .m3F D E I L, .m3T D E I M,
  .m1F D E I O, .m3T D E I O, .m3F D E I Q, .m3F D E J K, .m1F D E J L, .m3T D E J L, .m2T D E J O, .m3T D E J O,
  .m3T D E K M, .m1F D E L Q, .m2F D E L Q, .m3F D E L Q, .m3T D E M O, .m1F D F G I, .m1T D F G I, .m2F D F G I,
  .m3F D F G I, .m3T D F G I, .m1F D F G J, .m1T D F G J, .m2F D F G J, .m2T D F G J, .m3F D F G J, .m3T D F G J
]
private def sp6 : List (OrigSpec) := [
  .m1T D F G K, .m2T D F G K, .m3F D F G K, .m2F D F G L, .m3F D F G L, .m3T D F G L, .m3T D F G M, .m2T D F G O,
  .m3T D F G O, .m1T D F I J, .m2T D F I J, .m3F D F I J, .m3T D F I J, .m1T D F I K, .m2F D F I K, .m3T D F I K,
  .m2F D F I L, .m3F D F I L, .m2F D F J K, .m2F D F J L, .m3T D F J M, .m1T D F J O, .m2T D F J O, .m3T D F J O,
  .m3T D F K M, .m2T D F L M, .m2T D G I J, .m3T D G I J, .m2T D G I K, .m3F D G I K, .m2F D G I L, .m3F D G I L
]
private def sp7 : List (OrigSpec) := [
  .m3T D G I L, .m3T D G I O, .m1T D G J K, .m3T D G J L, .m2T D G J O, .m3T D G J O, .m2F D I J K, .m3F D I J K,
  .m2F D I J L, .m2T D I J M, .m3F D I K L, .m1T D I K M, .m2T D I K M, .m3F D I K M, .m3T D I K M, .m2T D I L M,
  .m2T D I L O, .m3F D I L Q, .m2F D J K L, .m3F D J K L, .m1T D J K M, .m3T D J K M, .m3T D J K O, .m3T D J L M,
  .m1F E F G I, .m1T E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I, .m3T E F G I, .m1F E F G J, .m1T E F G J
]
private def sp8 : List (OrigSpec) := [
  .m2T E F G J, .m3T E F G J, .m1F E F G K, .m2T E F G K, .m1F E F G L, .m2F E F G L, .m3F E F G L, .m2T E F G O,
  .m3T E F G O, .m1F E F I J, .m1T E F I J, .m2F E F I J, .m2T E F I J, .m3F E F I J, .m2F E F I K, .m2T E F I K,
  .m3F E F I K, .m3T E F I K, .m1F E F I L, .m1T E F I L, .m2F E F I L, .m3F E F I L, .m3T E F I L, .m2F E F J K,
  .m3F E F J K, .m3T E F J K, .m3F E F J L, .m2T E F J M, .m2T E F J O, .m3F E F K L, .m3T E F L M, .m1F E F L Q
]
private def sp9 : List (OrigSpec) := [
  .m2F E F L Q, .m2T E F L Q, .m3F E F L Q, .m2F E F L R, .m3F E F L R, .m2F E F Q R, .m1F E G I J, .m2T E G I J,
  .m3T E G I J, .m1F E G I K, .m1T E G I K, .m2F E G I K, .m3F E G I K, .m1F E G I L, .m2F E G I L, .m2T E G I L,
  .m3F E G I L, .m3F E G I R, .m1F E G J K, .m2F E G J K, .m1T E G J L, .m3T E G J L, .m2T E G J O, .m3T E G J O,
  .m3T E G K M, .m2F E G L Q, .m3F E G L Q, .m2F E G L R, .m1F E I J K, .m1T E I J K, .m2F E I J K, .m3F E I J K
]
private def sp10 : List (OrigSpec) := [
  .m1T E I J L, .m2F E I J L, .m3T E I J L, .m2T E I J M, .m2T E I J O, .m2F E I K L, .m3F E I K L, .m1T E I K M,
  .m3F E I K M, .m3F E I K Q, .m3T E I K Q, .m2F E I K R, .m3F E I K R, .m2T E I L M, .m3F E I L M, .m2T E I L O,
  .m1F E I L Q, .m1T E I L Q, .m2F E I L Q, .m2T E I L Q, .m3F E I L Q, .m3T E I L Q, .m2F E I L R, .m3F E I L R,
  .m2F E I Q R, .m3F E I Q R, .m2F E J K L, .m3F E J K L, .m1T E J K M, .m3T E J K M, .m2T E J K O, .m3F E J K Q
]
private def sp11 : List (OrigSpec) := [
  .m1T E J L M, .m3T E J L M, .m3T E J M O, .m1F E J M Q, .m2T E K L M, .m3F E K M O, .m3F E L M Q, .m2F E L Q R,
  .m3F E L Q R, .m3T E O Q R, .m3F E Q R S, .m1F F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m1T F G I K,
  .m1F F G I L, .m1T F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M, .m1T F G I M, .m2T F G I O, .m3F F G I Q,
  .m1F F G J K, .m1T F G J K, .m3F F G J L, .m1T F G J M, .m1F F G J O, .m2F F G J O, .m2T F G J O, .m3F F G J O
]
private def sp12 : List (OrigSpec) := [
  .m3T F G J O, .m1F F G K L, .m1T F G K M, .m1T F G L Q, .m2T F G M O, .m1F F G O Q, .m1T F I J K, .m2F F I J K,
  .m3F F I J K, .m2F F I J L, .m1T F I J M, .m2F F I J O, .m2T F I J O, .m1F F I K L, .m2F F I K L, .m2F F I K M,
  .m2T F I K M, .m3F F I K M, .m3T F I K M, .m3F F I K O, .m3F F I K Q, .m2T F I L M, .m3F F I L M, .m2T F I L O,
  .m3T F I L O, .m2F F I L Q, .m3F F I L Q, .m2F F I L R, .m3F F I L R, .m2F F J K L, .m3F F J K L, .m1T F J K M
]
private def sp13 : List (OrigSpec) := [
  .m3T F J K M, .m1F F J K O, .m2T F J K O, .m3T F J K O, .m2T F J L M, .m2T F J M O, .m3F F J M O, .m1F F J M Q,
  .m2T F K L M, .m2T F K L Q, .m2T F K M O, .m3F F K M O, .m1F F K M Q, .m3F F K M Q, .m3F F L M Q, .m2T F L Q R,
  .m1T F O Q R, .m3T F O Q R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J M, .m3T G I J M,
  .m1T G I J O, .m2T G I J O, .m3T G I J O, .m3T G I J R, .m1F G I K L, .m2F G I K L, .m3F G I K L, .m1T G I K M
]
private def sp14 : List (OrigSpec) := [
  .m2T G I K M, .m3T G I K M, .m2T G I L M, .m3T G I L M, .m2T G I L O, .m3T G I L O, .m2F G I L Q, .m2T G I L Q,
  .m3F G I L Q, .m3T G I L R, .m2T G I M O, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m3T G J K M, .m1F G J K O,
  .m2T G J K O, .m3T G J K O, .m2F G J K Q, .m1T G J L M, .m3T G J L M, .m2T G J M O, .m1T G J M R, .m2F G K L Q,
  .m3F G K M Q, .m3F G K Q R, .m3T G K Q R, .m2T G L M O, .m2F G L Q R, .m3F G L Q R, .m3T G L Q R, .m2F G L R S
]
private def sp15 : List (OrigSpec) := [
  .m3F G L R S, .m3T G M Q R, .m3T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M, .m1F I J K Q, .m2F I J K Q,
  .m3F I J K Q, .m1T I J L M, .m2T I J M O, .m2F I J M Q, .m3F I J M Q, .m2F I J M R, .m2F I J Q R, .m2T I K L M,
  .m1T I K L Q, .m2F I K L Q, .m2T I K L Q, .m2T I K M O, .m3T I K M O, .m1F I K M Q, .m2F I K M Q, .m3F I K M Q,
  .m2F I K M R, .m3F I K O Q, .m2F I K R S, .m3F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m3F I L M Q
]
private def sp16 : List (OrigSpec) := [
  .m3F I L M R, .m1T I L O Q, .m1F I L Q R, .m1T I L Q R, .m2F I L Q R, .m3F I L Q R, .m3T I L Q R, .m2F I L Q S,
  .m3F I L Q T, .m2F I L R S, .m3F I L R S, .m2F I L S T, .m3T I M O Q, .m3T I M Q R, .m2F I M R S, .m3F I M R S,
  .m3T I O Q R, .m1F J K L M, .m1F J K L O, .m2F J K L Q, .m3F J K L Q, .m2T J K M O, .m1T J K M R, .m3T J K M R,
  .m1T J K Q R, .m1T J M O Q, .m3T J M O Q, .m1T J M Q R, .m2T J M Q R, .m3T J M Q R, .m1T J O Q R, .m3T J O Q R
]
private def sp17 : List (OrigSpec) := [
  .m2T K L M O, .m3T K L M Q, .m2F K L Q R, .m2T K L Q R, .m3T K L Q R, .m1F K L Q S, .m1F K M O S, .m2F K M R S,
  .m2F K Q R S, .m3F K Q R S, .m2T L M Q R, .m2F L Q R S, .m3F L Q R S, .m2T L R S T, .m1T M O Q R, .m2F M O Q R,
  .m3T M O Q S, .m2T M O R S, .m3T M O R S, .m2F O Q R S, .m3F O Q R S, .m2T O R S T, .m3T O R S T, .k5 A B D F G,
  .k5 A B D F I, .k5 A B D F J, .k5 A B D F K, .k5 A B D F M, .k5 A B D F O, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K
]
private def sp18 : List (OrigSpec) := [
  .k5 A B D G L, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I K, .k5 A B D I L, .k5 A B D J M, .k5 A B D J O,
  .k5 A B D K M, .k5 A B D L M, .k5 A B D L O, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J, .k5 A B E F K, .k5 A B E F O,
  .k5 A B E G J, .k5 A B E G O, .k5 A B E I J, .k5 A B E J M, .k5 A B E J O, .k5 A B F G J, .k5 A B F G M, .k5 A B F G O,
  .k5 A B F I J, .k5 A B F I K, .k5 A B F I O, .k5 A B G I J, .k5 A B G J O, .k5 A B I J M, .k5 A B I L M, .k5 A D E F G
]
private def sp19 : List (OrigSpec) := [
  .k5 A D E F I, .k5 A D E F J, .k5 A D E F K, .k5 A D E F O, .k5 A D E G J, .k5 A D E G K, .k5 A D E G M, .k5 A D E G O,
  .k5 A D E I J, .k5 A D E J M, .k5 A D E J O, .k5 A D E K M, .k5 A D E L O, .k5 A D E M O, .k5 A D F G J, .k5 A D F G O,
  .k5 A D F I J, .k5 A D F I M, .k5 A D F J M, .k5 A D F J O, .k5 A D F K M, .k5 A D F M O, .k5 A D G J M, .k5 A D G J O,
  .k5 A D I J O, .k5 A D J M O, .k5 A D J O T, .k5 A E F G I, .k5 A E F G J, .k5 A E F G O, .k5 A E F I J, .k5 A E F I M
]
private def sp20 : List (OrigSpec) := [
  .k5 A E F J M, .k5 A E F M O, .k5 A E G I J, .k5 A E G J O, .k5 A E G M O, .k5 A E I J M, .k5 A E I J O, .k5 A E I K M,
  .k5 A E I L M, .k5 A E I L O, .k5 A F G I J, .k5 A F G J M, .k5 A F G J O, .k5 A F G K M, .k5 A F G L M, .k5 A F G M O,
  .k5 A F I J M, .k5 A F I K M, .k5 A F I L O, .k5 A F J K M, .k5 A F J M O, .k5 A F M Q R, .k5 A G I J O, .k5 A G I L Q,
  .k5 A G I M O, .k5 A G J M O, .k5 A J K M O, .k5 A J M O T, .k5 A J M Q R, .k5 B D F G I, .k5 B D F G J, .k5 B D F G K
]
private def sp21 : List (OrigSpec) := [
  .k5 B D F G M, .k5 B D F G O, .k5 B D F I J, .k5 B D F J M, .k5 B D F J O, .k5 B D F K M, .k5 B D F K O, .k5 B D F L M,
  .k5 B D F L Q, .k5 B D F M O, .k5 B D G I J, .k5 B D G J M, .k5 B D G J O, .k5 B D G K M, .k5 B D G L O, .k5 B D G M O,
  .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I L O, .k5 B D I M O, .k5 B D J K M, .k5 B D J M O, .k5 B D K M O,
  .k5 B D M O T, .k5 B E F G J, .k5 B E F G O, .k5 B E F I J, .k5 B E F K M, .k5 B E F L Q, .k5 B E G I J, .k5 B E G J M
]
private def sp22 : List (OrigSpec) := [
  .k5 B E G J O, .k5 B E G L Q, .k5 B E I J L, .k5 B E I J M, .k5 B E I J O, .k5 B E I K M, .k5 B E I L O, .k5 B E I L Q,
  .k5 B E J M O, .k5 B F G L M, .k5 B F G M O, .k5 B F I J M, .k5 B F I K M, .k5 B F I L O, .k5 B F I M O, .k5 B F J K M,
  .k5 B F J K O, .k5 B F J M O, .k5 B G I J O, .k5 B G I K M, .k5 B G I M O, .k5 B G J M O, .k5 B I J M O, .k5 B J K M O,
  .k5 D E F G J, .k5 D E F G K, .k5 D E F G M, .k5 D E F G O, .k5 D E F I J, .k5 D E F I K, .k5 D E F I L, .k5 D E F I M
]
private def sp23 : List (OrigSpec) := [
  .k5 D E F I O, .k5 D E F I Q, .k5 D E F I R, .k5 D E F J K, .k5 D E F J L, .k5 D E F J M, .k5 D E F J O, .k5 D E F K M,
  .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F M O, .k5 D E F Q R, .k5 D E G I J, .k5 D E G I M,
  .k5 D E G J K, .k5 D E G J M, .k5 D E G J O, .k5 D E G K M, .k5 D E G K O, .k5 D E G L M, .k5 D E G L O, .k5 D E G M O,
  .k5 D E I J L, .k5 D E I J M, .k5 D E I J O, .k5 D E I J R, .k5 D E I K M, .k5 D E I K Q, .k5 D E I K S, .k5 D E I L M
]
private def sp24 : List (OrigSpec) := [
  .k5 D E I L O, .k5 D E I L Q, .k5 D E I M O, .k5 D E I Q R, .k5 D E J K M, .k5 D E J K O, .k5 D E J M O, .k5 D E J M R,
  .k5 D E J O T, .k5 D E K M O, .k5 D E L Q R, .k5 D E L Q T, .k5 D E M O T, .k5 D E M Q R, .k5 D F G I J, .k5 D F G J O,
  .k5 D F G K M, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F I J M, .k5 D F I J O, .k5 D F I K M, .k5 D F I K O,
  .k5 D F I K R, .k5 D F I K S, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F J K M, .k5 D F J K O
]
private def sp25 : List (OrigSpec) := [
  .k5 D F J M O, .k5 D F J O Q, .k5 D F J O T, .k5 D F J Q R, .k5 D F K L M, .k5 D F K M O, .k5 D F K M S, .k5 D F L M O,
  .k5 D F M O T, .k5 D F M Q R, .k5 D G I J M, .k5 D G I J O, .k5 D G I J R, .k5 D G I K M, .k5 D G I K O, .k5 D G I K S,
  .k5 D G I L M, .k5 D G I L O, .k5 D G I L Q, .k5 D G I L R, .k5 D G I M O, .k5 D G J K M, .k5 D G J K O, .k5 D G J L M,
  .k5 D G J L O, .k5 D G J M O, .k5 D G J O R, .k5 D G K M O, .k5 D G M O T, .k5 D G M Q R, .k5 D G O Q S, .k5 D I J M O
]
private def sp26 : List (OrigSpec) := [
  .k5 D I J Q R, .k5 D I K L M, .k5 D I K M O, .k5 D I K Q R, .k5 D I K Q T, .k5 D I M O T, .k5 D J K M O, .k5 D J K Q R,
  .k5 D J M O T, .k5 D J M Q R, .k5 D J O R S, .k5 E F G I J, .k5 E F G J O, .k5 E F G K M, .k5 E F G L M, .k5 E F G L O,
  .k5 E F G M O, .k5 E F I J M, .k5 E F I J O, .k5 E F I K M, .k5 E F I K O, .k5 E F I L O, .k5 E F I M O, .k5 E F J K M,
  .k5 E F J K O, .k5 E F J M O, .k5 E F K M O, .k5 E F M Q R, .k5 E G I J M, .k5 E G I J O, .k5 E G I K M, .k5 E G I L M
]
private def sp27 : List (OrigSpec) := [
  .k5 E G I L O, .k5 E G I L Q, .k5 E G I L R, .k5 E G I M O, .k5 E G J K M, .k5 E G J M O, .k5 E G K L M, .k5 E G K M O,
  .k5 E G L M O, .k5 E G M Q R, .k5 E I K L M, .k5 E I K M O, .k5 E I K Q R, .k5 E I L M O, .k5 E I L Q R, .k5 E I M Q R,
  .k5 E J K M O, .k5 E J K M R, .k5 E J K Q R, .k5 E J M O T, .k5 E J M Q R, .k5 E J O R S, .k5 E K L Q R, .k5 E O R S T,
  .k5 F G I J M, .k5 F G I J O, .k5 F G I J Q, .k5 F G I K M, .k5 F G I K O, .k5 F G I K S, .k5 F G I L M, .k5 F G I L O
]
private def sp28 : List (OrigSpec) := [
  .k5 F G I L Q, .k5 F G I M O, .k5 F G J K M, .k5 F G J K O, .k5 F G J L O, .k5 F G J M O, .k5 F G J Q R, .k5 F G K L M,
  .k5 F G K M O, .k5 F G K Q R, .k5 F G L M O, .k5 F G L Q R, .k5 F G M O T, .k5 F G M Q R, .k5 F G R S T, .k5 F I J M O,
  .k5 F I K L M, .k5 F I K M O, .k5 F I K Q R, .k5 F I K Q S, .k5 F I L M O, .k5 F I L Q R, .k5 F I M O T, .k5 F I M Q R,
  .k5 F I R S T, .k5 F J K M O, .k5 F J K M R, .k5 F J K M S, .k5 F J K Q R, .k5 F J M O Q, .k5 F J M O S, .k5 F J M O T
]
private def sp29 : List (OrigSpec) := [
  .k5 F J M Q R, .k5 F J O R S, .k5 F J O S T, .k5 F K L Q R, .k5 F K O S T, .k5 F L M Q R, .k5 F M O Q S, .k5 F M Q R T,
  .k5 F O R S T, .k5 G I J M O, .k5 G I J Q R, .k5 G I K L M, .k5 G I K M O, .k5 G I K M R, .k5 G I K Q R, .k5 G I L Q R,
  .k5 G I L Q S, .k5 G I L R S, .k5 G I L S T, .k5 G I M O T, .k5 G I M Q R, .k5 G I R S T, .k5 G J K M O, .k5 G J K M R,
  .k5 G J K Q R, .k5 G J L R T, .k5 G J M O T, .k5 G J M Q R, .k5 G J O Q S, .k5 G J O R S, .k5 G J R S T, .k5 G K L Q R
]
private def sp30 : List (OrigSpec) := [
  .k5 G K M Q R, .k5 G K R S T, .k5 G L Q S T, .k5 G L R S T, .k5 G M O Q S, .k5 G M O R S, .k5 G M Q R T, .k5 G M R S T,
  .k5 G O R S T, .k5 I K L Q R, .k5 I K M Q R, .k5 I L M Q R, .k5 I L Q S T, .k5 I L R S T, .k5 I M R S T, .k5 I O R S T,
  .k5 J K M O Q, .k5 J K M O T, .k5 J K M Q R, .k5 J K M R T, .k5 J K O Q S, .k5 J K O R S, .k5 J K R S T, .k5 J L M R T,
  .k5 J M O Q S, .k5 J M O R S, .k5 J M O S T, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T, .k5 J O R S T, .k5 K L M O T
]
private def sp31 : List (OrigSpec) := [
  .k5 K L M Q R, .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 M O R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F K,
  .k6 A B D E F L, .k6 A B D E F Q, .k6 A B D E F R, .k6 A B D E F S, .k6 A B D E G I, .k6 A B D E G K, .k6 A B D E G L, .k6 A B D E G Q,
  .k6 A B D E G S, .k6 A B D E I J, .k6 A B D E I K, .k6 A B D E I L, .k6 A B D E I Q, .k6 A B D E I S, .k6 A B D E J K, .k6 A B D E J L,
  .k6 A B D E K L, .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E S T, .k6 A B D F G I
]
private def sp32 : List (OrigSpec) := [
  .k6 A B D F G L, .k6 A B D F I L, .k6 A B D F I Q, .k6 A B D F J L, .k6 A B D F K L, .k6 A B D F L Q, .k6 A B D F Q R, .k6 A B D G I L,
  .k6 A B D G K L, .k6 A B D G L Q, .k6 A B D G S T, .k6 A B D I K L, .k6 A B D I L S, .k6 A B D J K L, .k6 A B D L Q R, .k6 A B D Q R S,
  .k6 A B D Q S T, .k6 A B E F I L, .k6 A B E F K L, .k6 A B E F L Q, .k6 A B E F S T, .k6 A B E G I L, .k6 A B E G I Q, .k6 A B E G I S,
  .k6 A B E G K L, .k6 A B E G S T, .k6 A B E I K L, .k6 A B E I L Q, .k6 A B E I R S, .k6 A B E I S T, .k6 A B E J K L, .k6 A B E L M R
]
private def sp33 : List (OrigSpec) := [
  .k6 A B E L Q S, .k6 A B E L R S, .k6 A B E L S T, .k6 A B E Q R S, .k6 A B E Q S T, .k6 A B F G I L, .k6 A B F I K L, .k6 A B F I L Q,
  .k6 A B F J K L, .k6 A B F L Q R, .k6 A B F L R S, .k6 A B F L R T, .k6 A B F L S T, .k6 A B F Q R S, .k6 A B F Q S T, .k6 A B G I K L,
  .k6 A B G I L Q, .k6 A B G L Q R, .k6 A B G L R S, .k6 A B G L S T, .k6 A B G Q R S, .k6 A B G Q S T, .k6 A B I J K L, .k6 A B I L R S,
  .k6 A B I L S T, .k6 A B I Q R S, .k6 A B I Q S T, .k6 A B L M O Q, .k6 A B L Q R S, .k6 A D E F G I, .k6 A D E F G J, .k6 A D E F G L
]
private def sp34 : List (OrigSpec) := [
  .k6 A D E F G Q, .k6 A D E F G R, .k6 A D E F G S, .k6 A D E F I L, .k6 A D E F I Q, .k6 A D E F I R, .k6 A D E F I S, .k6 A D E F J L,
  .k6 A D E F K L, .k6 A D E F L Q, .k6 A D E F L R, .k6 A D E F L S, .k6 A D E F Q R, .k6 A D E F Q S, .k6 A D E F S T, .k6 A D E G I K,
  .k6 A D E G I L, .k6 A D E G I Q, .k6 A D E G I S, .k6 A D E G K L, .k6 A D E G L Q, .k6 A D E G L S, .k6 A D E G Q S, .k6 A D E G R S,
  .k6 A D E G S T, .k6 A D E I K L, .k6 A D E I L Q, .k6 A D E I L S, .k6 A D E I Q R, .k6 A D E I Q S, .k6 A D E I R S, .k6 A D E I S T
]
private def sp35 : List (OrigSpec) := [
  .k6 A D E J K L, .k6 A D E K L Q, .k6 A D E L Q R, .k6 A D E L Q S, .k6 A D E L R S, .k6 A D E L S T, .k6 A D E Q R S, .k6 A D E Q S T,
  .k6 A D F G I L, .k6 A D F G K L, .k6 A D F I K L, .k6 A D F I L Q, .k6 A D F J K L, .k6 A D F K M Q, .k6 A D F L R S, .k6 A D G I K L,
  .k6 A D G I L Q, .k6 A D I L R S, .k6 A D I Q S T, .k6 A D L Q R S, .k6 A E F G I L, .k6 A E F I K L, .k6 A E F I L Q, .k6 A E F I L S,
  .k6 A E F J K L, .k6 A E F K L Q, .k6 A E F L R S, .k6 A E F Q R S, .k6 A E G I K L, .k6 A E G I L Q, .k6 A E G I L S, .k6 A E G J K L
]
private def sp36 : List (OrigSpec) := [
  .k6 A E G L R S, .k6 A E G Q R S, .k6 A E I J K L, .k6 A E I K L Q, .k6 A E I L R S, .k6 A E I Q R S, .k6 A E L M O R, .k6 A E L Q R S,
  .k6 A F G I K L, .k6 A F G I L Q, .k6 A F G I L S, .k6 A F G I Q R, .k6 A F G I Q S, .k6 A F G J K L, .k6 A F G L Q R, .k6 A F G Q R S,
  .k6 A F I J K L, .k6 A F I K L Q, .k6 A F I L R S, .k6 A F I Q R S, .k6 A F L M O Q, .k6 A F L Q R S, .k6 A G I L R S, .k6 A G L Q R S,
  .k6 A I J K L Q, .k6 A I L Q R S, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G R, .k6 B D E F G S, .k6 B D E F I K, .k6 B D E F I L
]
private def sp37 : List (OrigSpec) := [
  .k6 B D E F I Q, .k6 B D E F I R, .k6 B D E F I S, .k6 B D E F I T, .k6 B D E F J L, .k6 B D E F J M, .k6 B D E F K L, .k6 B D E F L Q,
  .k6 B D E F L R, .k6 B D E F L S, .k6 B D E F O R, .k6 B D E F Q S, .k6 B D E F R S, .k6 B D E G I L, .k6 B D E G I Q, .k6 B D E G I S,
  .k6 B D E G K L, .k6 B D E G L Q, .k6 B D E G L S, .k6 B D E G O Q, .k6 B D E G O R, .k6 B D E G Q S, .k6 B D E G R S, .k6 B D E I J K,
  .k6 B D E I K L, .k6 B D E I K Q, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L R, .k6 B D E I L S, .k6 B D E I L T, .k6 B D E I M Q
]
private def sp38 : List (OrigSpec) := [
  .k6 B D E I O Q, .k6 B D E I O R, .k6 B D E I Q R, .k6 B D E I Q S, .k6 B D E I R S, .k6 B D E I S T, .k6 B D E J K L, .k6 B D E J L Q,
  .k6 B D E K L Q, .k6 B D E K L S, .k6 B D E K R S, .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L R S, .k6 B D E L S T, .k6 B D E Q R S,
  .k6 B D E Q S T, .k6 B D F G I K, .k6 B D F G I L, .k6 B D F G I Q, .k6 B D F G I S, .k6 B D F G J K, .k6 B D F G K L, .k6 B D F G L Q,
  .k6 B D F G L S, .k6 B D F G O R, .k6 B D F G Q S, .k6 B D F I K L, .k6 B D F I K M, .k6 B D F I K Q, .k6 B D F I L Q, .k6 B D F I L R
]
private def sp39 : List (OrigSpec) := [
  .k6 B D F I L S, .k6 B D F I M Q, .k6 B D F I O Q, .k6 B D F I Q S, .k6 B D F I R S, .k6 B D F J K L, .k6 B D F J L Q, .k6 B D F K L Q,
  .k6 B D F K M Q, .k6 B D F L Q S, .k6 B D F L R S, .k6 B D F Q R S, .k6 B D G I K L, .k6 B D G I L Q, .k6 B D G I L R, .k6 B D G I L S,
  .k6 B D G J K L, .k6 B D G K L Q, .k6 B D G K M Q, .k6 B D G Q R S, .k6 B D I J K L, .k6 B D I K L Q, .k6 B D I K L R, .k6 B D I K M Q,
  .k6 B D I K R S, .k6 B D I L M Q, .k6 B D I L Q R, .k6 B D I L Q S, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I Q R S, .k6 B D J K L Q
]
private def sp40 : List (OrigSpec) := [
  .k6 B D J K L S, .k6 B D K Q R S, .k6 B D L M R S, .k6 B D L Q R S, .k6 B E F G I L, .k6 B E F G I Q, .k6 B E F G L Q, .k6 B E F I K L,
  .k6 B E F I L Q, .k6 B E F J K L, .k6 B E F K L Q, .k6 B E F K M Q, .k6 B E F L R S, .k6 B E G I K L, .k6 B E G I L Q, .k6 B E G I M Q,
  .k6 B E G I R S, .k6 B E G J K L, .k6 B E G K L Q, .k6 B E G L R S, .k6 B E G Q R S, .k6 B E I J K L, .k6 B E I K L Q, .k6 B E I K L S,
  .k6 B E I K M Q, .k6 B E I K R S, .k6 B E I L Q R, .k6 B E I L R S, .k6 B E I L S T, .k6 B E I Q R S, .k6 B E L Q R S, .k6 B F G I K L
]
private def sp41 : List (OrigSpec) := [
  .k6 B F G I L Q, .k6 B F G J K L, .k6 B F I J K L, .k6 B F I K L Q, .k6 B F I K R S, .k6 B F I L R S, .k6 B F I Q R S, .k6 B F J K L Q,
  .k6 B F K Q R S, .k6 B F L Q R S, .k6 B G I K L Q, .k6 B G I K L S, .k6 B G I K M Q, .k6 B G I K R S, .k6 B G I L Q R, .k6 B G I L R S,
  .k6 B G I L S T, .k6 B G I Q R S, .k6 B G K Q R S, .k6 B G L Q R S, .k6 B I J K L Q, .k6 B I J K R S, .k6 B I K M O R, .k6 B I K Q R S,
  .k6 B I K Q R T, .k6 B I L Q R S, .k6 B J K Q R S, .k6 D E F G L Q, .k6 D E F J K L, .k6 D E I J K L, .k6 D E I L R S, .k6 D E I Q R S
]
private def sp42 : List (OrigSpec) := [
  .k6 D E L Q R S, .k6 D F G I K L, .k6 D F G I L Q, .k6 D F G J K L, .k6 D F G J L Q, .k6 D F G L Q S, .k6 D F I J K L, .k6 D F I L M Q,
  .k6 D F I L R S, .k6 D F J K L Q, .k6 D F J K L R, .k6 D F J K L S, .k6 D F J M R S, .k6 D F L Q R S, .k6 D G I K M Q, .k6 D G I L Q S,
  .k6 D G I L R S, .k6 D G I Q R S, .k6 D G J K L Q, .k6 D G L Q R S, .k6 D I J K L Q, .k6 D I K Q R S, .k6 D I L Q R S, .k6 E F G I K L,
  .k6 E F G I K Q, .k6 E F G I L Q, .k6 E F G I L S, .k6 E F G I M Q, .k6 E F G I O R, .k6 E F G I R S, .k6 E F G J K L, .k6 E F G K L Q
]
private def sp43 : List (OrigSpec) := [
  .k6 E F G L M Q, .k6 E F G L Q S, .k6 E F G L R S, .k6 E F G Q R S, .k6 E F I J K L, .k6 E F I K L Q, .k6 E F I K L S, .k6 E F I K M O,
  .k6 E F I K M Q, .k6 E F I K O Q, .k6 E F I K R S, .k6 E F I L M Q, .k6 E F I L Q S, .k6 E F I L R S, .k6 E F I Q R S, .k6 E F J K L Q,
  .k6 E F J K L S, .k6 E F J K R S, .k6 E F J Q R S, .k6 E F K M O Q, .k6 E F K M O R, .k6 E F K M O T, .k6 E F K Q R S, .k6 E F L Q R S,
  .k6 E G I K L Q, .k6 E G I K L S, .k6 E G I K M Q, .k6 E G I K R S, .k6 E G I L Q R, .k6 E G I L Q S, .k6 E G I L R S, .k6 E G I Q R S
]
private def sp44 : List (OrigSpec) := [
  .k6 E G J K L Q, .k6 E G J K L S, .k6 E G K M O Q, .k6 E G K M O R, .k6 E G K Q R S, .k6 E G L M O Q, .k6 E G L Q R S, .k6 E I J K L Q,
  .k6 E I J K L S, .k6 E I J K R S, .k6 E I K M O R, .k6 E I K M O T, .k6 E I K Q R S, .k6 E I K Q R T, .k6 E I L Q R S, .k6 E J K Q R S,
  .k6 F G I K L Q, .k6 F G I K M Q, .k6 F G I K O R, .k6 F G I K Q T, .k6 F G I L M Q, .k6 F G I L Q R, .k6 F G I L Q S, .k6 F G I L R S,
  .k6 F G I Q R S, .k6 F G J K L Q, .k6 F G J K L R, .k6 F G J K L S, .k6 F G K M O R, .k6 F G K Q R S, .k6 F G L Q R S, .k6 F I J K L Q
]
private def sp45 : List (OrigSpec) := [
  .k6 F I J K L R, .k6 F I J K L S, .k6 F I J K R S, .k6 F I J M O Q, .k6 F I K Q R S, .k6 F I L Q R S, .k6 F J K Q R S, .k6 G I K Q R S,
  .k6 G I K Q R T, .k6 G I L Q R S, .k6 I J K L Q R, .k6 I J K L Q S, .k6 I J K L R S, .k6 I J K Q R S, .k6 I J L Q R S, .k6 K M O Q R S,
  .j35 A F B B D E, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D F G,
  .j44 A I B E D F, .j44 A I B E D G, .j44 A I B F D E, .j44 A I D E F G, .j44 A I E F B D, .j44 A I E F B G, .j44 A I E F D G, .j35 A I B D E F
]
private def sp46 : List (OrigSpec) := [
  .j35 A I B D E G, .j35 A I B D F G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E D F G, .j35 A I F B D E, .j35 A I F D E G, .j35 A I G B D E,
  .j44 A J B D F G, .j44 A J B E D F, .j44 A J B F D E, .j44 A J B G D E, .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I F G, .j44 A J D E F G,
  .j44 A J D I B F, .j44 A J D I E F, .j44 A J D I F G, .j44 A J E F B D, .j44 A J E G B D, .j44 A J E I B D, .j44 A J E I D F, .j44 A J E I F G,
  .j44 A J F G D E, .j44 A J F I B D, .j44 A J F I D E, .j44 A J G I B D, .j44 A J G I D E, .j35 A J E B D G, .j35 A J I B D E, .j35 A J I B D F
]
private def sp47 : List (OrigSpec) := [
  .j35 A J I B D G, .j35 A J I D E G, .j44 A K B D F G, .j44 A K B D G I, .j44 A K B E D F, .j44 A K B E D G, .j44 A K B F D E, .j44 A K B G D F,
  .j44 A K E F B D, .j44 A K E F D G, .j44 A K E G D F, .j44 A K E G D J, .j35 A K I B E G, .j44 A L B D J K, .j44 A L B E D F, .j44 A L E G J K,
  .j35 A L B B D E, .j35 A L B D E F, .j35 A L B D E G, .j35 A L B D E I, .j35 A L B D E K, .j35 A L B D F I, .j35 A L B D F K, .j35 A L B D G I,
  .j35 A L B D G K, .j35 A L B D I K, .j35 A L B D J K, .j35 A L B E I K, .j35 A L B F G K, .j35 A L B F I K, .j35 A L B F J K, .j35 A L B G I K
]
private def sp48 : List (OrigSpec) := [
  .j35 A L E B D E, .j35 A L E B D F, .j35 A L E B D G, .j35 A L E B D I, .j35 A L E B D J, .j35 A L E B D K, .j35 A L E B F K, .j35 A L E B G I,
  .j35 A L E B I K, .j35 A L E D F I, .j35 A L E D G K, .j35 A L E D I K, .j35 A L E D J K, .j35 A L E E G I, .j35 A L E E I K, .j35 A L E F G I,
  .j35 A L E F I K, .j35 A L E F J K, .j35 A L E G I K, .j35 A L E G J K, .j35 A L F B D E, .j35 A L F B D K, .j35 A L F B E I, .j35 A L F B I K,
  .j35 A L F D E I, .j35 A L F E I K, .j35 A L G B D E, .j35 A L G B D K, .j35 A L G D E F, .j35 A L G D E I, .j35 A L G D F I, .j35 A L G E I K
]
private def sp49 : List (OrigSpec) := [
  .j35 A L I B D E, .j35 A L I B D F, .j35 A L I B D G, .j35 A L I B D J, .j35 A L I B D K, .j35 A L I B E G, .j35 A L I D E J, .j35 A L I E F G,
  .j35 A L I E F K, .j35 A L I E G K, .j35 A L I E J K, .j35 A L I F G K, .j35 A L I I J K, .j44 A M D G I J, .j44 A M I L B D, .j44 A M I L E G,
  .j44 A M I L F G, .j35 B G D D E F, .j44 B I E F D G, .j35 B I D D E F, .j35 B I E D E G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F,
  .j44 B J D I F G, .j44 B J E F D G, .j44 B J E G D F, .j44 B J E I D F, .j44 B J E I D G, .j44 B J E I F G, .j44 B J F G D E, .j44 B J F I D E
]
private def sp50 : List (OrigSpec) := [
  .j44 B J F I D G, .j44 B J G I D E, .j44 B J G I D F, .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G, .j44 B K E F D G, .j44 B K E F D J,
  .j44 B K E G D F, .j44 B K E G D J, .j44 B K E I D J, .j44 B K F G D E, .j44 B K F G D J, .j44 B K F I D E, .j44 B K F I D J, .j44 B K G I D J,
  .j35 B K I D E F, .j44 B L D F J K, .j44 B L E F J K, .j44 B L E G D K, .j35 B L D D E I, .j35 B L D D F I, .j35 B L D D F J, .j35 B L E D F G,
  .j35 B L E D F I, .j35 B L E D F J, .j35 B L E D F K, .j35 B L E D G I, .j35 B L E D I K, .j35 B L E D J K, .j35 B L E E F I, .j35 B L E E I K
]
private def sp51 : List (OrigSpec) := [
  .j35 B L E F I K, .j35 B L E F J K, .j35 B L E G I K, .j35 B L E G J K, .j35 B L E I J K, .j35 B L F D E F, .j35 B L F D E G, .j35 B L F D E I,
  .j35 B L F D E J, .j35 B L F D E K, .j35 B L F D G I, .j35 B L F D I K, .j35 B L F D J K, .j35 B L F E G I, .j35 B L F E I K, .j35 B L F E J K,
  .j35 B L F G I K, .j35 B L F I J K, .j35 B L G D E F, .j35 B L G D E I, .j35 B L G D E K, .j35 B L G D F I, .j35 B L G D F J, .j35 B L G D F K,
  .j35 B L G D I K, .j35 B L G D J K, .j35 B L G E F I, .j35 B L G E I K, .j35 B L G F I K, .j35 B L I D E F, .j35 B L I D E G, .j35 B L I D E J
]
private def sp52 : List (OrigSpec) := [
  .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G K, .j35 B L I D J K, .j35 B L I E F G, .j35 B L I E F K,
  .j35 B L I E G K, .j35 B L I E J K, .j35 B L I F G J, .j35 B L I F J K, .j35 B L I I J K, .j44 B M E G D J, .j44 B M E I D F, .j44 B M E I D G,
  .j44 B M E I D J, .j44 B M E J D G, .j44 B M F I D J, .j44 B M F J D G, .j44 B M F K D G, .j44 B M F L D G, .j44 B M G I D J, .j44 B M I J D F,
  .j44 B M I J D G, .j44 B M I K D G, .j44 B M I L D E, .j44 B M I L D F, .j44 B M I L D G, .j44 B M I L D J, .j44 B M J K D G, .j44 B M J K F J
]
private def sp53 : List (OrigSpec) := [
  .j35 B M I E G J, .j35 B M L D E F, .j35 B M L D E G, .j44 B O D F F K, .j44 B O I L D E, .j44 B O I L D F, .j35 B Q D J K L, .j35 B Q E D E L,
  .j35 B Q E D F I, .j35 B Q E D F O, .j35 B Q E D G L, .j35 B Q E D G O, .j35 B Q E D I L, .j35 B Q E D K L, .j35 B Q E J K L, .j35 B Q F D G I,
  .j35 B Q F D G L, .j35 B Q F D I L, .j35 B Q F J K L, .j35 B Q G D E I, .j35 B Q G D F I, .j35 B Q G D F L, .j35 B Q G D I L, .j35 B Q G E F L,
  .j35 B Q I D F G, .j35 B Q I D F K, .j35 B Q I D F L, .j35 B Q I D G K, .j35 B Q I D G L, .j35 B Q I D K L, .j35 B Q I E F L, .j35 B Q I F G K
]
private def sp54 : List (OrigSpec) := [
  .j35 B Q L D E F, .j35 B Q L D E G, .j35 B Q L D E I, .j35 B Q L D E K, .j35 B Q L D E O, .j35 B Q L D F G, .j35 B Q L D F I, .j35 B Q L D F J,
  .j35 B Q L D F K, .j35 B Q L D F M, .j35 B Q L D F O, .j35 B Q L D G I, .j35 B Q L D G K, .j35 B Q L D I K, .j35 B Q L D I M, .j35 B Q L D J K,
  .j35 B Q L D K M, .j35 B Q L E F I, .j35 B Q L E F K, .j35 B Q L E F M, .j35 B Q L E G I, .j35 B Q L E I K, .j35 B Q L E I M, .j35 B Q L E J M,
  .j35 B Q L E K M, .j35 B Q L F G I, .j35 B Q L F G K, .j35 B Q L F G M, .j35 B Q L F I K, .j35 B Q L F I M, .j35 B Q L F J M, .j35 B Q L F K M
]
private def sp55 : List (OrigSpec) := [
  .j35 B Q L G I K, .j35 B Q L G J M, .j35 B Q L G K M, .j35 B Q L I J K, .j35 B Q L I M O, .j44 D J E F F G, .j44 D J E I F G, .j44 D J F I E G,
  .j44 D J G I E F, .j44 D J G I E G, .j44 D J G I F G, .j44 D K E F F G, .j44 D K E F G I, .j44 D K E F G J, .j44 D K E G F J, .j44 D K E I F J,
  .j44 D K E I G J, .j44 D K E I I J, .j44 D K F I G J, .j44 D L E F F G, .j44 D L E F F I, .j44 D L E F G I, .j44 D L E F G J, .j44 D L E F I K,
  .j44 D L E F J K, .j44 D L E G F G, .j44 D L E G J K, .j44 D L E I F G, .j44 D L F G G I, .j44 D L F G J K, .j44 D L G J J K, .j35 D L E F G I
]
private def sp56 : List (OrigSpec) := [
  .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G J K, .j35 D L F I J K,
  .j35 D L G F J K, .j35 D L I F J K, .j35 D L I G J K, .j44 D M E F G I, .j44 D M E F G J, .j44 D M E I F G, .j44 D M E I F J, .j44 D M E I G J,
  .j44 D M E J F G, .j44 D M E K F G, .j44 D M E K F I, .j44 D M E K F J, .j44 D M E K F K, .j44 D M E K G I, .j44 D M E K G J, .j44 D M E K I J,
  .j44 D M E L F G, .j44 D M E L F I, .j44 D M E L F J, .j44 D M E L G J, .j44 D M F I G J, .j44 D M F K G J, .j44 D M I J E G, .j44 D M I J F G
]
private def sp57 : List (OrigSpec) := [
  .j44 D M I K E G, .j44 D M I K F G, .j44 D M I K F J, .j44 D M I K G J, .j44 D M I L F G, .j44 D M J K F G, .j35 D M L F G I, .j44 D O E M I K,
  .j44 D O F J L M, .j44 D O I K K M, .j44 D O I L G J, .j44 D O I L K M, .j44 D O I L L M, .j44 D Q E F G O, .j44 D Q E F J M, .j44 D Q E G F O,
  .j44 D Q E I J M, .j44 D Q E I K M, .j44 D Q E K F J, .j44 D Q E K G M, .j44 D Q E K I M, .j44 D Q E K J M, .j44 D Q E L F G, .j44 D Q E L F K,
  .j44 D Q E L F M, .j44 D Q E L F O, .j44 D Q E L G K, .j44 D Q E L G M, .j44 D Q E L G O, .j44 D Q E L I K, .j44 D Q E L I M, .j44 D Q E L J M
]
private def sp58 : List (OrigSpec) := [
  .j44 D Q E L J O, .j44 D Q E L K M, .j44 D Q E L M O, .j44 D Q F G J M, .j44 D Q F G J O, .j44 D Q F I J O, .j44 D Q F I K M, .j44 D Q F J G O,
  .j44 D Q F K G O, .j44 D Q F K I M, .j44 D Q F K J M, .j44 D Q F L G O, .j44 D Q F L J K, .j44 D Q F L J M, .j44 D Q F L J O, .j44 D Q F L K M,
  .j44 D Q G I J O, .j44 D Q G K F M, .j44 D Q G K F O, .j44 D Q G K J O, .j44 D Q G L F O, .j44 D Q G L J M, .j44 D Q G L K M, .j44 D Q I K F O,
  .j44 D Q I K G M, .j44 D Q I K G O, .j44 D Q I K J O, .j44 D Q I L F M, .j44 D Q I L F O, .j44 D Q I L G M, .j44 D Q I L G O, .j44 D Q I L J M
]
private def sp59 : List (OrigSpec) := [
  .j44 D Q I L J O, .j44 D Q I L K M, .j44 D Q J K F M, .j44 D Q J K F O, .j44 D Q J K G O, .j35 D Q E F G I, .j35 D Q E F G L, .j35 D Q E F G O,
  .j35 D Q E F I L, .j35 D Q E F I O, .j35 D Q E G I L, .j35 D Q E G I M, .j35 D Q E J K L, .j35 D Q E J M O, .j35 D Q E K M O, .j35 D Q F G I L,
  .j35 D Q G K M O, .j35 D Q K F J M, .j35 D Q L F G I, .j35 D Q L F G J, .j35 D Q L F G K, .j35 D Q L F G O, .j35 D Q L F I K, .j35 D Q L F I M,
  .j35 D Q L F J M, .j35 D Q L F K M, .j35 D Q L G I K, .j35 D Q L G I O, .j35 D Q L G J K, .j35 D Q L G J M, .j35 D Q L G J O, .j35 D Q L G K M
]
private def sp60 : List (OrigSpec) := [
  .j35 D Q L G M O, .j35 D Q L J M O, .j44 D R E I F O, .j44 D R F G J O, .j44 D R F I G O, .j44 D R F I J O, .j44 D R F J G O, .j44 D R F K G O,
  .j44 D R F K J O, .j44 D R F L J O, .j44 D R F M G O, .j44 D R G I F O, .j44 D R G I J O, .j44 D R G K F O, .j44 D R G L J O, .j44 D R I J F O,
  .j44 D R I K F O, .j44 D R I K G O, .j44 D R I K J O, .j44 D R I L J O, .j44 D R I M F O, .j44 D R I Q F O, .j44 D R J K F O, .j44 D R J K G O,
  .j44 D R K L F O, .j44 D R K M F O, .j44 D R K M G O, .j44 D R L Q F O, .j35 D R Q G I M, .j35 D R Q J K L, .j35 D S E F L R, .j35 D S E G I R
]
private def sp61 : List (OrigSpec) := [
  .j35 D S E G L R, .j35 D S E I K R, .j35 D S E I L R, .j35 D S G I K R, .j35 D S Q G I R, .j44 E K F I G J, .j44 E K G I F J, .j44 E L F G J K,
  .j35 E L F F J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L G I J K, .j35 E L I F G I,
  .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j35 E L I I J K, .j35 E L K I J K, .j44 E M F I G K, .j44 E M F K G I,
  .j44 E M F K G J, .j44 E M F K I J, .j44 E M F L G J, .j44 E M G K F J, .j44 E M I J F G, .j44 E M I K F G, .j44 E M I K F J, .j44 E M I K G J
]
private def sp62 : List (OrigSpec) := [
  .j44 E M I L F G, .j44 E M I L F I, .j44 E M I L G I, .j44 E M I L G J, .j44 E M I L G K, .j44 E M J K F G, .j35 E M I F G J, .j35 E M K F G J,
  .j44 E O I K F G, .j44 E O I L F G, .j44 E O I L F J, .j44 E O I L G I, .j44 E O I L G J, .j44 E O I L J M, .j44 E O I L K M, .j44 E Q F G K M,
  .j44 E Q F I J O, .j44 E Q F I K M, .j44 E Q F J G M, .j44 E Q F K G I, .j44 E Q F K G M, .j44 E Q F K G O, .j44 E Q F K I J, .j44 E Q F K I M,
  .j44 E Q F K J M, .j44 E Q F L G I, .j44 E Q F L G J, .j44 E Q F L G K, .j44 E Q F L G M, .j44 E Q F L G O, .j44 E Q F L I K, .j44 E Q F L I M
]
private def sp63 : List (OrigSpec) := [
  .j44 E Q F L I O, .j44 E Q F L J K, .j44 E Q F L J M, .j44 E Q F L J O, .j44 E Q F L K M, .j44 E Q F L L M, .j44 E Q F L M O, .j44 E Q G I F L,
  .j44 E Q G I K M, .j44 E Q G K F M, .j44 E Q G K F O, .j44 E Q G K J M, .j44 E Q G K J O, .j44 E Q G L F M, .j44 E Q G L F O, .j44 E Q G L I K,
  .j44 E Q G L J M, .j44 E Q G L K M, .j44 E Q I J G M, .j44 E Q I K F J, .j44 E Q I K F M, .j44 E Q I K F O, .j44 E Q I K G M, .j44 E Q I K G O,
  .j44 E Q I K J M, .j44 E Q I K J O, .j44 E Q I L F K, .j44 E Q I L F M, .j44 E Q I L F O, .j44 E Q I L G M, .j44 E Q I L G O, .j44 E Q I L J K
]
private def sp64 : List (OrigSpec) := [
  .j44 E Q I L J M, .j44 E Q I L J O, .j44 E Q I L K M, .j44 E Q J K G O, .j44 E Q J L F O, .j44 E Q J L M O, .j44 E Q K L F M, .j44 E Q K L F O,
  .j44 E Q K L I K, .j35 E Q F G I L, .j35 E Q F G I M, .j35 E Q F I M O, .j35 E Q F J K L, .j35 E Q F J M O, .j35 E Q G F I L, .j35 E Q G F I M,
  .j35 E Q G F L M, .j35 E Q G J K L, .j35 E Q G K M O, .j35 E Q I F G K, .j35 E Q I F G L, .j35 E Q I F G M, .j35 E Q I F I L, .j35 E Q I F K L,
  .j35 E Q I F K M, .j35 E Q I G I O, .j35 E Q I G J K, .j35 E Q I G K L, .j35 E Q I G K M, .j35 E Q I G L M, .j35 E Q I J K L, .j35 E Q L F G I
]
private def sp65 : List (OrigSpec) := [
  .j35 E Q L F G K, .j35 E Q L F G L, .j35 E Q L F G M, .j35 E Q L F G O, .j35 E Q L F I K, .j35 E Q L F I L, .j35 E Q L F I M, .j35 E Q L F I O,
  .j35 E Q L F J K, .j35 E Q L F J M, .j35 E Q L F J O, .j35 E Q L F K M, .j35 E Q L F K O, .j35 E Q L F M O, .j35 E Q L G I K, .j35 E Q L G I M,
  .j35 E Q L G I O, .j35 E Q L G J K, .j35 E Q L G J M, .j35 E Q L G J O, .j35 E Q L G K M, .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I J M,
  .j35 E Q L I J O, .j35 E Q L I K M, .j35 E Q L I M O, .j35 E Q L J K L, .j35 E Q L J M O, .j35 E Q L K M O, .j44 E R F L I M, .j44 E R F Q G O
]
private def sp66 : List (OrigSpec) := [
  .j44 E R F Q J O, .j44 E R G I J O, .j44 E R G K F O, .j44 E R G L F O, .j44 E R G L I M, .j44 E R G L J K, .j44 E R G L J O, .j44 E R G Q I L,
  .j44 E R G Q J O, .j44 E R I J L Q, .j44 E R I K F O, .j44 E R I K G O, .j44 E R I K J O, .j44 E R I L F O, .j44 E R I L G O, .j44 E R I L J O,
  .j44 E R I Q F O, .j44 E R I Q J O, .j44 E R J K F O, .j44 E R J L F O, .j44 E R K L F O, .j44 E R K L L Q, .j44 E R K M F O, .j44 E R K Q F O,
  .j44 E R L Q F L, .j44 E R L Q F O, .j44 E R L Q G L, .j44 E R L Q J O, .j35 E R F G I O, .j35 E R F I M O, .j35 E R F J K L, .j35 E R G F I M
]
private def sp67 : List (OrigSpec) := [
  .j35 E R G K M O, .j35 E R I F G M, .j35 E R I K M O, .j35 E R L F I M, .j35 E R L F I O, .j35 E R L F J K, .j35 E R L F J M, .j35 E R L F J O,
  .j35 E R L G I M, .j35 E R L G I O, .j35 E R L G J M, .j35 E R L G J O, .j35 E R L G K M, .j35 E R L I K O, .j35 E R Q F G I, .j35 E R Q F G L,
  .j35 E R Q F G M, .j35 E R Q F I M, .j35 E R Q F J M, .j35 E R Q F J O, .j35 E R Q G I M, .j35 E R Q G I O, .j35 E R Q I J O, .j35 E R Q I K M,
  .j35 E R Q I K O, .j35 E R Q I L M, .j35 E R Q J K L, .j35 E R Q K M O, .j35 E S F G I R, .j35 E S F G L R, .j35 E S F I K R, .j35 E S F I L R
]
private def sp68 : List (OrigSpec) := [
  .j35 E S F L Q R, .j35 E S G F I R, .j35 E S G F L R, .j35 E S G I K R, .j35 E S G I L R, .j35 E S G L Q R, .j35 E S I F G R, .j35 E S I F K R,
  .j35 E S I F L R, .j35 E S I G I L, .j35 E S I G K R, .j35 E S I G L R, .j35 E S I J K R, .j35 E S I J Q R, .j35 E S I L Q R, .j35 E S L F G R,
  .j35 E S L F I R, .j35 E S L F J R, .j35 E S L F K R, .j35 E S L F M R, .j35 E S L G I R, .j35 E S L G K R, .j35 E S L I J R, .j35 E S L I K R,
  .j35 E S L I M R, .j35 E S L I Q R, .j35 E S L J Q R, .j35 E S L K M Q, .j35 E S L K M R, .j35 E S L K Q R, .j35 E S Q F G R, .j35 E S Q F I R
]
private def sp69 : List (OrigSpec) := [
  .j35 E S Q F K R, .j35 E S Q F L R, .j35 E S Q G I R, .j35 E S Q G K R, .j35 E S Q G L R, .j35 E S Q I K R, .j35 E S Q I L R, .j35 E S Q I Q R,
  .j35 E S Q J K R, .j44 E T I L L Q, .j35 E T S F Q R, .j35 E T S I Q R, .j35 E T S L Q R, .j44 F L G I J K, .j35 F L G I J K, .j35 F L I G J K,
  .j35 F L K G J K, .j44 F M I K G I, .j44 F M I K G J, .j44 F M I L G J, .j44 F O I L G L, .j44 F O I L G M, .j44 F O I L J M, .j44 F O I L K M,
  .j44 F Q G I J M, .j44 F Q G I J O, .j44 F Q G K J O, .j44 F Q G L I M, .j44 F Q G L J M, .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G L K O
]
private def sp70 : List (OrigSpec) := [
  .j44 F Q I J G O, .j44 F Q I K G M, .j44 F Q I K G O, .j44 F Q I K J M, .j44 F Q I K J O, .j44 F Q I L G M, .j44 F Q I L G O, .j44 F Q I L J K,
  .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L K M, .j44 F Q I L M O, .j44 F Q J K G O, .j44 F Q J L G O, .j44 F Q J L M O, .j44 F Q K L I M,
  .j35 F Q G I K M, .j35 F Q G J K L, .j35 F Q G K M O, .j35 F Q I G I L, .j35 F Q I J K L, .j35 F Q J I M O, .j35 F Q K I J M, .j35 F Q K I M O,
  .j35 F Q L G I K, .j35 F Q L G I L, .j35 F Q L G I M, .j35 F Q L G J K, .j35 F Q L G J M, .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L G M O
]
private def sp71 : List (OrigSpec) := [
  .j35 F Q L I J K, .j35 F Q L I J M, .j35 F Q L I J O, .j35 F Q L I K M, .j35 F Q L I M O, .j35 F Q L J M O, .j35 F Q L K M O, .j44 F R G I J O,
  .j44 F R G K J O, .j44 F R G L J O, .j44 F R G Q J K, .j44 F R G Q J O, .j44 F R I J G O, .j44 F R I J J O, .j44 F R I K G O, .j44 F R I K J O,
  .j44 F R I L J O, .j44 F R I M J O, .j44 F R I Q G O, .j44 F R I Q J O, .j44 F R J K G M, .j44 F R J K G O, .j44 F R J L G O, .j44 F R J Q G O,
  .j44 F R K M G O, .j44 F R K M J O, .j44 F R K Q G O, .j44 F R K Q J O, .j44 F R L Q G O, .j44 F R L Q J O, .j44 F R M Q G O, .j44 F R M Q I O
]
private def sp72 : List (OrigSpec) := [
  .j44 F R M Q J O, .j35 F R G J K L, .j35 F R I J K L, .j35 F R L G J M, .j35 F R L G J O, .j35 F R L I J K, .j35 F R L I J O, .j35 F R L I K O,
  .j35 F R L I M O, .j35 F R L K M O, .j35 F R Q G J O, .j35 F R Q G L M, .j35 F R Q I J K, .j35 F R Q I J M, .j35 F R Q I J O, .j35 F R Q I K O,
  .j35 F R Q J K L, .j44 F S G Q K R, .j44 F S I L Q R, .j35 F S G I L R, .j35 F S G L Q R, .j35 F S I G L R, .j35 F S I J K R, .j35 F S I L Q R,
  .j35 F S L G I R, .j35 F S L G Q R, .j35 F S L I K R, .j35 F S L I L R, .j35 F S L I Q R, .j35 F S L J Q R, .j35 F S L K M R, .j35 F S L K Q R
]
private def sp73 : List (OrigSpec) := [
  .j35 F S Q G I R, .j35 F S Q G L R, .j35 F S Q I K R, .j35 F S Q I L R, .j35 F S Q I Q R, .j35 F S Q L Q R, .j35 F S R L Q R, .j35 F T I K Q R,
  .j35 F T S I Q R, .j35 F T S L Q R, .j44 G O I J K M, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M, .j44 G Q I J M O, .j44 G Q I K J M,
  .j44 G Q I K J O, .j44 G Q I K M O, .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L M O, .j44 G Q J K M O,
  .j44 G Q J L M O, .j44 G Q K L J O, .j44 G Q K L M O, .j35 G Q I J K L, .j35 G Q I J M O, .j35 G Q I K M O, .j35 G Q L I K M, .j35 G Q L I M O
]
private def sp74 : List (OrigSpec) := [
  .j35 G Q L J K L, .j35 G Q L J M O, .j35 G Q L K M O, .j44 G R I J J O, .j44 G R I K J O, .j44 G R I L J K, .j44 G R I L J M, .j44 G R I L J O,
  .j44 G R I Q J O, .j44 G R I Q K O, .j44 G R I Q M O, .j44 G R J K M O, .j44 G R J L M O, .j44 G R J Q M O, .j44 G R K L M O, .j44 G R K M J O,
  .j44 G R K Q J O, .j44 G R K Q M O, .j44 G R L M J O, .j44 G R L Q J O, .j44 G R L Q M O, .j44 G R M Q J O, .j35 G R L I K O, .j35 G R L K M O,
  .j35 G R Q J K L, .j35 G R Q J M O, .j35 G R Q K M O, .j44 G S I L K R, .j44 G S K L J O, .j35 G S I L Q R, .j35 G S L I K R, .j35 G S L I Q R
]
private def sp75 : List (OrigSpec) := [
  .j35 G S L K M R, .j35 G S L K Q R, .j35 G S Q I L R, .j35 G S Q I Q R, .j44 G T I S Q R, .j44 G T L S Q R, .j44 G T Q R M O, .j44 G T R S M O,
  .j35 G T S I Q R, .j35 G T S L Q R, .j35 I O L J K L, .j44 I Q K L J M, .j35 I Q K J M O, .j35 I Q L J K L, .j35 I Q L J M O, .j35 I Q L K M O,
  .j35 I Q M J K L, .j44 I R K M J O, .j44 I R K Q J M, .j44 I R K Q J O, .j44 I R L M J O, .j44 I R L Q J K, .j44 I R L Q J M, .j44 I R L Q J O,
  .j44 I R L Q K O, .j44 I R M Q J O, .j35 I R K J M O, .j35 I R L J M O, .j35 I R L K M O, .j35 I R Q J K L, .j35 I R Q J M O, .j35 I R Q K M O
]
private def sp76 : List (OrigSpec) := [
  .j44 I S L Q K R, .j44 I S L Q Q R, .j35 I S L J K L, .j35 I S L J K R, .j35 I S L J M R, .j35 I S L J Q R, .j35 I S L K M O, .j35 I S L K M R,
  .j35 I S L K Q R, .j35 I S L L Q R, .j35 I S Q J K L, .j35 I S Q J K Q, .j35 I S Q J K R, .j35 I S Q J L R, .j35 I S Q L M R, .j44 I T L S J O,
  .j44 I T L S M O, .j44 I T Q R M O, .j44 I T Q S L R, .j44 I T Q S M R, .j44 I T R S J O, .j44 I T R S M O, .j35 I T L K Q R, .j35 I T S K M O,
  .j35 I T S K Q R, .j35 I T S L Q R, .j44 J R K M M O, .j44 J R K Q M O, .j44 J T R S M O, .j44 K R L Q M O, .j44 K S L Q M R, .j44 K T L Q M O
]
private def sp77 : List (OrigSpec) := [
  .j44 K T L S M O, .j44 K T L S Q R, .j44 K T Q R M O, .j44 K T Q S M O, .j44 K T R S M O, .j44 L T Q S M O, .j44 L T Q S M R, .j44 L T R S M O,
  .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28))))) (.node (.node (.node (.leaf sp29) (.leaf sp30)) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33)))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))))))) (.node (.node (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.node (.leaf sp56) (.leaf sp57)))))) (.node (.node (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62)))) (.node (.node (.leaf sp63) (.leaf sp64)) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67))))) (.node (.node (.node (.leaf sp68) (.leaf sp69)) (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72)))) (.node (.node (.leaf sp73) (.leaf sp74)) (.node (.leaf sp75) (.node (.leaf sp76) (.leaf sp77)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N A B D,N I K M,P K Q T,P F G I,P G I L,N B F L,N B D J,N D G J,N D I J],[k A A A,k A A B,k A A G,k A A M,k A A O,k D G G,k D F Q,k D G B,k B T D,k D F B,k E S Q,k I J K,k B T B,k D F D,k E E O,k I J L,k D D R,k G M B,k J I K]), ([P G J K,P A B D,N G J O,P F G J,N E F L],[k A A B,k A A K,k F L O,k J O K,k G Q F,k E A A]),
  ([P E K M,N I K M,P A F G,N E L S,P M R S,N E L Q],[k A A A,k A A B,k A A D,k A A M,k A A O,k K M M,k B T D,k E S Q,k E O O,k B T B,k L J T,k F L I,k E K J]), ([P K M O,P B E L,P E K M,N K L Q],[k A A G,k A A M,k A A O,k A A R,k E T D,k D E Q,k L M O,k K F O,k G D Q]),
  ([N E F J,N G J O,N D E F,P D F G],[k D T F,k I T E,k B K Q,k B K S]), ([N F J O,P F J K,N E I K,P I L T,N B D F,N D E F],[k A A B,k A A K,k D O D,k D T F,k I T R,k J Q A,k F Q Q]),
  ([P E I L,P K M O,N E I K,P I L T,P L Q R],[k A A G,k A A K,k A A M,k A A O,k A A R,k G L Q,k F Q Q,k E T D,k E A M,k D E Q,k L J R]), ([N E I L,N D G O,N B I L,N A F I,P E G M,N I L Q],[k A A E,k A A K,k A A R,k E A T,k K A O,k E S S,k G R E,k E F O,k D A R,k D G A,k I M M]),
  ([N A B D,N B D F,P I L S,P L S T,N I L Q,N D I J],[k A A G,k A A M,k A A O,k D F M,k D G B,k D F B,k E O I,k G A O,k D F D,k J I M,k B O T]), ([N D E F,N E I L,N I L Q,N E F G,N F L M],[k A A G,k A A M,k A A O,k D S L,k D T J,k D F B,k E R I,k B D D,k D F D,k K R F,k B T A]),
  ([N J M Q,N D F K,P A B D,N E F G,P D G I,N G J O,P F K L,P F I K,P E G J,P K M O,P L Q R,N D E F,N D K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k B T D,k A A T,k E T D,k E G J,k E Q L,k B T B,k D E Q,k B A D,k J A I,k G K G,k K T F,k D T G,k J D O,k F D A,k D O M,k G Q B,k I F A,k F K E]), ([N E I J,N G J M,N I K Q,N D E I,P D F G],[k A A M,k A A O,k A A R,k E A J,k I T F,k E T D,k E L E,k D E Q,k L J M]),
  ([P E F G,N D F G,N I K Q,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k B T D,k G I Q,k E B Q,k D F B,k E S Q,k B T B,k E B R,k D F D,k G I G,k D D R,k L E S]), ([N E G L,P E F I,N D E F,N I K Q,P F J K],[k A A A,k A A B,k A A G,k A A M,k A A O,k B T D,k J O O,k D F B,k E S Q,k B T B,k D T F,k D F D,k J O M,k D D R,k K R D]),
  ([N I J M,P E F G,N I K Q,N A B D,N E I J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k E A J,k J Q M,k B T D,k E I M,k E K I,k D F B,k E O I,k E T D,k E L O,k B T B,k F M K,k D F D,k E S D,k D E Q,k F Q I,k G I G,k B O T,k D A J,k K A F,k L E T,k K A E,k J R I,k E A G,k A L G,k D J B,k B L D,k A L F,k G Q S,k D T M,k D F M,k F F F,k K A D,k I M G,k E E J]), ([P B D F,N B E G,P D F G,N F J O,P E I K,P F J K,P F G I],[k A A B,k A A E,k F R T,k I F E,k F T E,k E O L,k D K B,k F D K,k G O T])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P F G O,P D E I,N I J M,N A B D,P L Q R,N I K Q,N G M O,P E G I,P B D F,N J K Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B T D,k E O J,k D F B,k E R I,k B T B,k D F D,k E R D,k F Q I,k B T A,k K A G,k K R A,k K R M,k F S L,k E D D,k G E A,k I F F,k A M M,k D J G,k E A G,k A M L,k G Q K,k K A F,k D G A,k F E I,k E F O,k I M B,k I M I,k K T E,k I J T,k F E J]), ([P F I J,N F J M,P B D G,N I K Q,N E I K,N G M O,N F I O,P E G I],[k A A A,k A A B,k A A K,k A A R,k B L I,k G E A,k B L G,k D I K,k I F F,k F E I,k E A G,k I M B,k K A F,k E F O]),
  ([P D E I,N I J M,N I K Q,P B D F,N G M O,P E G I,N A B D,N D F G,N G J O,N E F G,P L Q R,N J K Q],[k A A A,k A A B,k A A D,k A A K,k A A R,k E D B,k E B R,k L Q J,k B T D,k B Q I,k E O J,k A F K,k A R I,k B B I,k B K M,k D J R,k D S L,k B T B,k B K F,k G A D,k A R G,k B B G,k B O F,k F Q I,k D G A,k L Q K,k E D D,k E G T,k F J K,k K Q T,k E F O,k E J J,k I M I,k J D Q,k F F F,k D J G,k G Q R]), ([N F I J,N A E I,N E F G,P B D F,N I K Q,N I J M],[k A A A,k A A B,k A A G,k A A M,k A A O,k D L S,k E D D,k B T D,k D F B,k E R I,k A D S,k B T B,k D F D,k D K O,k F S L,k B T A,k K R A]),
  ([N B F L,P D J K,N A B D,P G I L,N I K M,P F G I,N D G J,P K Q T],[k A A B,k A A D,k I J M,k A S K,k L O J]), ([P B F L,N B F I,N A B D,N D G I,P E J M,N E F K,P F G I,P I R S,P K Q R,P I M O,P A B F,P L S T,P L Q R],[k A A G,k A A M,k A A O,k A A R,k F E M,k D E O,k E S Q,k E T D,k L D I,k L D R,k F E L,k J L M,k J S I,k L B I,k D G G,k E G J,k I M A]),
  ([N E G O,P D G O,N D E G],[k A M L,k A M M]), ([P K Q R,N I K M,P D E F,P E G M,P B D G,N F I T,P Q R T,P I K Q],[k A A K,k A A R,k L E G,k G F I,k I G S,k I M J,k J S D,k E F O]),
  ([P D E I,P E F K,P D G O,P K R S,P B D F,P F K Q,P L S T,P L Q R,P E I L,P A D E],[k A A G,k A A M,k A A O,k A O F,k I A B,k E R I,k F J E,k F F M,k K M A,k I R I,k J L G]), ([P F I L,N I K M,P B D F,P E F I,P K M O,P F L Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k B D E,k B T D,k E T D,k G K G,k B T B,k L M O,k G J E,k L J O,k E D F,k F S Q]),
  ([P D F I,P E I L,P A D E,P L Q R,N I K M,P F K Q,P E F K,P K R S,P D G J,P B D G,P F J K,P J K Q,P F G O,P F I L,P B D F],[k A A A,k A A G,k A A M,k A A O,k I I I,k B T I,k E R I,k G D Q,k B T G,k K E I,k K F F,k F S O,k I F J,k I F M,k K T Q,k I S A,k G D J,k F F M,k E A M,k I A B]), ([P L Q R,P B D G,P D G J,P E F K,P F J K,P I L Q],[k A A B,k A A G,k B M Q,k G F J,k G L Q,k B M O,k J Q A,k I L G,k I F J]),
  ([P F G O,N F J K,P B D F,P L Q R,N D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k B L G,k B T D,k B O B,k E D R,k D F B,k E R I,k E T D,k B M S,k E M J,k B L I,k G O Q,k B O A,k D F D,k L A E,k D E Q,k A R M,k D T I,k B T A,k K Q S,k K R M,k K R O,k G O O,k I I J,k I L A,k L A K,k G D Q,k G F J,k K E B,k K F F,k K A K,k K R F,k D I R,k F S S,k L L B,k L L E,k L O D,k L A G,k E M R,k I R G,k L J Q,k F F M,k E A J,k I A B]), ([N K R S,P D G I,P B D F,N G K M,P E F G,N E L Q,N D L Q,N I L Q,N F I K,P K M O,P K M S],[k A A G,k A A M,k A A O,k A A R,k D E G,k D E I,k E Q T,k E T D,k L O D,k E R G,k D E J,k E M B,k D E Q,k B S T,k B S K,k J K K,k L J R,k K E A,k K D S,k E K L,k E L M,k E B S,k L F F,k F S A]),
  ([N M O T,N F M O,N I L Q,P E F G,N E L Q,P B D F,N F I M,N F J M],[k A A A,k A A B,k A A D,k A A G,k A A M,k E E I,k E M F,k E M R,k D F B,k E O F,k K F K,k L J Q,k I L Q,k E K I,k G D E,k J Q M,k A R F,k E L M,k F S A,k L F F]), ([P G M O,P D G J,N A B D,N D L Q,N J K R],[k A A B,k A A M,k A A O,k A A R,k E T D,k D E Q,k L G L,k J K S,k F T S,k D F T])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N A D E,P F G J,N J K R,P A F G,N D E F],[k A A B,k A A K,k A A M,k A A O,k G R R,k D J B,k E O I,k F R F,k K I A]), ([N F G M,N G M O,N I L S,P L Q R,P E I L,N J K R,N D E F,P B D F,N I K M,P D G J],[k A A A,k A A B,k A A D,k A A G,k A A Q,k A A R,k D L R,k D R K,k E D B,k B T D,k A S L,k E L O,k A F S,k A Q K,k B T B,k F T S,k F T E,k F T M,k E L A,k E I Q,k E K L,k I G E,k L R J,k I F E,k A J J,k F F F,k G D E,k G Q S,k I T F,k E A G,k F I J,k I A B,k K A F,k F F M,k G F G,k I T B,k E M M]),
  ([N E I J,P M R S,P J M Q,P D F J,P F I L,P D F I,N F G O,P L Q R,P E I K,P F G J,P E F G,P F G M,P B D F],[k A A A,k A A B,k A A G,k A A K,k B F O,k J Q M,k F S S,k I F L,k B T D,k F R F,k L L D,k B T B,k E B G,k F D K,k F Q I,k I T F,k D J R,k G R J,k I A E,k I S G,k F F M]), ([P D G J,P F I L,P B D F,P L Q R,N F J K,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k L R E,k B L G,k B T D,k A S L,k G O E,k D R S,k E D R,k E T D,k B M S,k E M J,k E M L,k D S L,k B L I,k D S O,k B L J,k D E Q,k E M S,k A J A,k A R M,k B L K,k B D E,k F B B,k I I F,k I I J,k I K F,k L J R,k A G D,k F S S,k B D D,k G B B,k G D Q,k G F B,k G A D,k L G A,k L R F,k L L B,k L R I,k L R K,k B K E,k B K L,k J Q O,k J R E,k K E A,k L A D,k E F O,k E R G,k L R L,k G D E,k K F G,k I F E,k E F R,k A R I,k D J R,k K F M,k A R G,k G Q I,k D G A,k F D Q,k I L T]),
  ([P E I J,P D F G,P B D F,N E L Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k G D E,k D F B,k E S Q,k I F E,k D F D,k E K J,k D D R,k K F I]), ([P E I K,P G I K,P B G I,N F I K,P L Q R,P D E G,P J M Q,N E G K,N G L Q,N J M O,N E I J],[k A A B,k A A E,k A A G,k A A K,k A J F,k B E J,k B F O,k E L S,k A I J,k F R F,k F Q I,k E B F,k D J I,k J T L,k J T S,k G F A,k I A A,k E M A,k F F M,k I S E]),
  ([N F G I,P E F M,P L Q R,N I L S,P E I L,N D E F,P J M Q,N I K M,N F I K,N G L Q,N E I J,P G K L,P B D F,P D F J,N E L Q,N F G J,P K R S,N I L Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k E K L,k A Q R,k E K I,k I G A,k E L S,k E L B,k E O I,k E S Q,k E T D,k A G A,k G E O,k F E R,k F T S,k L K K,k E F J,k K F A,k I F K,k A B L,k G B O,k D T Q,k F O S,k L R Q,k E A M,k K G K,k K G M,k D J B,k D I D,k I A B,k F F M,k I S G,k I S T,k E B F,k G R L]), ([N G I L,N A B D,P E F G,N E I J,N I L S,N I L Q,N F J K,N D G J],[k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k E F F,k E T D,k B M S,k L F A,k D E Q,k E M S,k E M M,k L F B,k L L I,k E F J,k L Q G,k L J M]),
  ([P F I L,N F J K,N D E F,P B D F,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k L R E,k L R M,k B L G,k B T D,k G O E,k B O B,k D D A,k E D R,k E T D,k B M S,k E M J,k D S L,k A S K,k D S O,k B L J,k E F I,k A Q L,k A Q M,k D E Q,k E M S,k A R J,k B D E,k F B B,k I I J,k I K F,k B R L,k L J R,k F S S,k B D D,k G D Q,k G F B,k L R O,k L R S,k F S A,k E K I,k L J Q,k B O E,k E M R,k D T M,k L O D,k L R R]), ([P G I L,N J M O,P J M Q,N D E F,P L Q R,N I L S,N I K M,N F I K,P K R S,N E I J,P B D F,P D F J,N F I L],[k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k D D K,k B K A,k B Q D,k I G A,k E L S,k G O J,k L D A,k E O I,k B K B,k B K K,k B R L,k A J I,k K R L,k B O S,k E K L,k E L E,k G F B,k D T M,k F E R,k I J A,k G D Q,k L R R,k K A M,k K A S,k D J B,k E B F,k G R L,k G S M,k I S T,k I A R,k F F M]),
  ([N E I L,P E G I,N G M O,P F G J,P B D F,N I L Q,N D E F,P E F G,N I L M],[k A A A,k A A B,k A A O,k A A Q,k A A R,k J Q S,k G I Q,k D L R,k E D B,k E L M,k E L O,k E Q F,k I G E,k K A O,k L O D,k F F F,k E A G,k G F E,k G Q S,k L R J]), ([N J M O,N I L S,P D F J,N E I J,N F G O,P L Q R,N D E F,P B D F,N F I K,N F I L,P K M O,N F J M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A R,k D S L,k I F L,k E M O,k E M Q,k E M R,k E L S,k L L J,k E M S,k E S S,k L L F,k L O D,k D A R,k L L B,k L S A,k E I R,k L F B,k L F F,k E F J,k E L E,k L S B,k L R K,k J Q O,k J R E,k F D K,k F Q I,k F R F,k I T F,k E B F,k D J R,k G R J,k G S F,k I S G,k I A L,k F F M]),
  ([P D G J,P E I L,P L Q R,N F G M,N J K R,N D E F,P B D F,N I K M,N I L S,N A B D,N D L Q],[k L R K,k L R I]), ([P E I L,N I L S,N E I J,P B D F,N F J K,P L Q R,N D E F],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k D T B,k L R E,k L R T,k B L G,k G L Q,k E D R,k E T D,k B M S,k E M J,k B B L,k D S L,k I F L,k D E Q,k L S D,k B L K,k A I Q,k K R L,k L J R,k L J Q,k A F L,k G D Q,k E A J,k E K I,k J Q M,k G B B,k L R G,k F A B,k L O D,k L L B,k L S E,k A Q L,k L R S,k F S A]),
  ([N I L S,N E I J,N D E F,P B D F,N F J K,P L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k L R E,k L R T,k L S F,k B L G,k L L J,k E D R,k E O I,k E T D,k B M S,k E M J,k E S S,k D S L,k L D A,k D E Q,k L S D,k D A R,k B O S,k K R L,k L J Q,k J Q S,k K A M,k D T M,k E I M,k E K I,k E L O,k D J B,k K A L,k J O R,k K A O,k E E J,k L F F,k I M G,k E A G,k F F F,k G Q S]), ([N I L Q,N G I L,N E I L,N D E F,P E F G,N I L M,P B D F,P J M Q,N F I L],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k E I T,k J Q S,k L F B,k D F B,k E O I,k E T D,k E L O,k D F D,k D E Q,k K A O,k B O T,k K R L,k L F F,k K A M,k D T M,k E A G,k L S B,k D J B,k K A L,k E L E,k G Q S,k E E J,k L J Q,k F F F,k I M G])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N D F G,N E I L,P E F G,N J L Q,N F G M,P D F J],[k A A M,k A A O,k A A R,k E D B,k A Q R,k E T D,k J O S,k D E Q,k L F I]), ([P F G J,N E I L,P L Q R,N D E F,P E F G,N I L M,P B D F,P J M Q,N F I L,P I L S,P D F G],[k A A A,k A A B,k A A D,k A A G,k J O S,k I G E,k B Q D,k I L M,k L S I,k G F J]),
  ([P I L Q,P D F G,P L Q R,N D E F,P B D F,P B E G,P G K L,P D F J,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B T D,k G F J,k G O J,k L J K,k E T D,k G O Q,k I L A,k I L I,k E K R,k L E M,k D D S,k D E Q,k F S D,k E A B,k D A Q,k K R Q,k L I O,k I K Q,k I M L,k D T M,k E E J,k J T O]), ([N E I L,P I L S,P K M O,P E F G,P B D F,N F I M,N F J M,N D E F,N F I L,P L Q R,P D F J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B T D,k F T E,k I G A,k D E M,k E A S,k L J K,k E T D,k E M S,k B T B,k G O Q,k D M B,k D B G,k D D S,k D E Q,k F R B,k D A Q,k J Q S,k L S J,k L S K,k A E L,k B K J,k E L A,k E L G,k J Q B,k I F K,k L S L,k B I B,k K R L,k L J R,k L S I,k L R G,k F L K,k G E S,k E K L,k L M S,k G E L]),
  ([N E I J,N F J K,P L Q R,N D E F,P B D F],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k D T B,k L R E,k L R T,k L S G,k B L G,k E D R,k E T D,k B M S,k E M J,k B B L,k D S L,k E L S,k I F L,k D E Q,k B L K,k L S M,k A I Q,k F Q O,k G D K,k G D M,k G D Q,k K R L,k L J R,k L R G,k E A M,k L M S,k G D G]), ([P D F G,P B G I,N I K M,P L Q R,P B D F,P E I J],[k A A A,k A A B,k A A G,k L R O,k B T D,k G D E,k G D Q,k B T B,k I F E,k I J A,k E K L]),
  ([P E L Q,P D F J,P A D F,P B I K,P L Q R],[k A A A,k A A B,k A A G,k B T D,k F L G,k G D Q,k B T B,k I J D,k I B I,k G R O]), ([N F J K,P B D F,P L Q R,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k A A R,k L R E,k L R T,k L S O,k L J K,k E D R,k E T D,k B M S,k E M J,k D R O,k E D K,k B F R,k F L A,k G D E,k J O Q,k J Q D,k I G A,k D E Q,k E M S,k D D S,k A G D,k B F Q,k G L K,k G R A,k G L Q,k G L E,k G A D,k L S Q,k A R I,k D J R,k E B T,k A R G,k G Q I,k B K A,k D G A,k F D Q,k L F F,k E D B,k K R E,k E F O,k I L T,k I M J,k L S R,k K F G,k K F M,k E F R]),
  ([P B D G,N E J M,P E J K,N E L Q,P F G M,P A D F,N B E I,N A E I,P B D F,N I J M,N I K Q,N I J O,P D G I,N B E F],[k A A A,k A A B,k A A R,k I F A,k G J D,k E D D,k L Q M,k G Q I,k K E A,k F D Q,k E F O,k I L T]), ([P E F G,N B D G,N A E I,P B D F,N I J O,N D F O,N E L Q,P F G I],[k A A A,k A A B,k A A G,k A A M,k A A O,k B A M,k D F B,k E R I,k G J D,k D F D,k E D E,k B T A,k G R A,k K E B,k D G A,k A R G]),
  ([P A B D,N I M O,N F K Q,P I M Q,N A E F,N E F I,P B D F,P F K L],[k G Q M,k F B D,k D Q D,k J G J]), ([N F J M,P E F K,P B D F,P K M O,N G I M,N D E F,P F G I,P F G M,P D G I,N E L Q,P F J K,P E I J],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k D T E,k B D G,k B F R,k K F F,k B M Q,k F L A,k F T E,k G D E,k G L I,k D F B,k E R I,k E S Q,k E T D,k E M S,k E Q D,k F K I,k G B J,k B M O,k D K A,k E D S,k D F D,k D E Q,k K F G,k A D E,k L M L,k B T A,k D D R,k K F M,k G K F,k G L M,k K E K,k K F I,k A S G,k L S T,k L T A,k L Q M,k G J D,k D K R,k K S G,k E Q B,k L T B,k L M M,k L M S,k D G A,k J F M,k J L F,k F J E,k K L T]),
  ([N B D G,N A B D,P F M Q,P L Q R,P M R S,P L S T,P A D E,N D E F,P G J M,N E L M,N E K M,P B D F,N G J O],[k A A A,k A A B,k A A G,k A A M,k A A O,k D F Q,k D G A,k G O K,k E R I,k J B M,k J D F,k J D L,k K B F,k F J E,k I A D,k K M B,k F F M,k J L K,k I R J]), ([P B D G,N B E I,P D G I,N G J O,P E F K,P F K L,P G J K,N E F I],[k A A B,k I F A,k F T S,k F D A,k D K G,k G Q J]),
  ([P E I J,N I K M,N D E F,P B D F,N G J O,P D G I,P F G J,P L Q R,P K M O,N G I M,N E L Q,P F G I,P F G M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k L S S,k B Q S,k B T D,k G D E,k G L I,k J O L,k J Q E,k D F B,k E R I,k E T D,k E S S,k B M Q,k B T B,k G K G,k E Q M,k D E Q,k B J F,k B M O,k K F I,k K F O,k K T F,k D T G,k L T D,k K T E,k B T K,k E O J,k E Q B,k K F G,k L M S,k D D O,k E Q L,k E S O,k B R O,k J R G,k K Q A,k D I R,k D S L,k F S L,k L A Q,k E D E,k G J D,k L T F,k D O M,k L T E,k J D F,k F A I]), ([P F L Q,P A B D,N E I J,N J M O,P E I K,P J M Q,N D E F,P L Q R,N E L Q],[k A A A,k A A B,k A A G,k B D S,k B T D,k F M E,k J E Q,k B T B,k D Q F,k I D J,k G S E])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P A B D,P D G J,N E L Q,N D E F,N E I J,P L Q R,N I K M,P B D F,N I L Q,N G I K,P E I L],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A B B,k L S O,k E O M,k B F S,k E O L,k F A B,k E T D,k B M Q,k F E I,k B I K,k E A J,k E A M,k D E Q,k B M O,k F A I,k K F O,k L J Q,k F B D,k J D F,k D R T,k E Q L,k K E J,k K R I,k L T I,k F A T,k K S T,k K T F,k E D F,k D S M,k D T G,k F K E,k K E D,k G S B,k E O Q,k D Q F,k G K F,k J G K]), ([N D F I,P M O T,P K M O,P B E L,N E F J,P E F I,P I R S,P D G O,N I K M],[k A A A,k A A B,k A A M,k A A O,k E D F,k B T D,k E R I,k B T B,k J L D,k G B G,k G J F,k K L S,k D G O,k L M S,k F E A]),
  ([N J M O,P J M Q,P L Q R,P D G O,P B D F,P E I L,N G I L,P B E L,P E F I,P I R S,N D E F,P E G J,N I K M,N E L Q,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k L S S,k K F A,k B T D,k D F B,k E R I,k F T E,k B Q E,k E Q K,k B T B,k D F D,k E D S,k E Q D,k B Q Q,k B T A,k K E J,k K R I,k K E F,k E O M,k J F M,k B A Q,k D I T,k B L S,k L O D,k L T K,k D S L,k D T G,k F S L,k F S S,k K R A,k K T Q,k E Q A,k L L I,k F J E,k L A K,k K M G,k L Q T,k E A M]), ([P J M O,P F J Q,P F J K,N E L Q,P E I L,N D E F,N E I J,N F L Q,N I L Q],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k B G A,k E T D,k B T B,k D E Q,k K T E,k L J Q,k D T E,k E A J,k K E I,k F Q I,k F Q O,k L M L,k K A B,k L L I]),
  ([P D F I,P D G O,P L Q R,P B D F,P E I L,N G I L,P B E L,N J M O,P I R S,N D E F,P E G J,N I K M,N E L Q,N I L Q,P F G J],[k A A A,k A A B,k A A R,k F T D,k B T D,k D T A,k B T B,k L T L,k F S L,k E Q L,k K Q A]), ([N B D G,N I K M,P B D F,P E I L,N G I L,N D E F,P E G J,P L Q R,N E L Q,N I L Q,N E I J,P F G J],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k L S S,k E O S,k B G A,k B T R,k D F B,k E R I,k E S Q,k F T E,k D E L,k B T B,k B R B,k D F D,k A K J,k B Q Q,k E Q D,k B T A,k D D R,k A M R,k K F B,k D O M,k L T J,k D G A,k D G B,k J E O,k J F M,k J G G,k J I Q,k B D S,k A F O,k G A M,k L T M,k A F M,k B R J,k E Q E,k L T O,k A K D,k E A K,k K T A,k D S M,k K E F,k L T L,k J D M,k E Q L]),
  ([N J M Q,N E I M,N G J O,P E I K,P B D G,N A E F,N B E F,N D E I,P F G J,N E K M],[k A A A,k A A B,k A A R,k B T D,k E G J,k E Q L,k B T B,k J B R,k J R F,k A T E,k D G L,k G Q B,k A T D,k F D K,k D G G,k I L S]), ([P E F I,P E I K,N J M O,P F J M,N E L Q,P E G J,N G J O,P B D G,N D E I,P F G J,N E K M,N D F I,P F I K,P I M Q],[k A A A,k A A B,k A A G,k A A M,k B S E,k K E F,k B T D,k D F B,k E D M,k B T B,k E R D,k F K E,k G B G,k K F K,k L T R,k K E J,k K F A,k I F J,k E F J]),
  ([N D F I,N J M O,P B D G,P E G J,P L Q R,N D E F,N E I J,P F J M,N E L Q,N G J O,P F G J,N E K M,P I M Q,N I K M],[k A A A,k A A B,k A A G,k A A M,k A A Q,k A K D,k E D F,k B T D,k D F B,k E A K,k E A M,k B T B,k E Q M,k L T S,k D S M,k K T A,k G E J,k G K G,k I J Q,k J O K,k I F M,k E F E]), ([N J M O,N I K M,P L Q R,P B D G,P E I L,P B D F,N D E F,P E G J,P K M O,N E L Q,N I L Q,P F G J,P I M Q,N E I J,N G J O],[k A A B,k A A G,k A A M,k A A O,k A A R,k L S S,k B G A,k B S E,k D F B,k E R I,k F T E,k B T B,k E R D,k E D S,k K F O,k L T T,k F S L,k F S T,k K Q A,k B L S,k E F J,k E Q K,k E Q L,k D T G,k F T S,k L O D,k K E J,k K R B,k K R I,k B A Q,k D I T,k F S S,k D S L,k L L I,k E Q I,k L A K,k L R B]),
  ([N I K M,P F G M,P E I L,N D E F,N I L Q,P L Q R,N E L Q,P B D F,P E G J,P F G J,N G I L,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k L S S,k E F A,k B T D,k B T R,k D F B,k E R I,k E S Q,k E T D,k F T E,k B T B,k B R B,k D F D,k D E Q,k A K J,k B Q Q,k E Q D,k B T A,k D D R,k E O M,k K F B,k L T G,k L T Q,k M A A,k K F M,k L J Q,k D J J,k E A J,k J Q M,k A K D,k F I L,k I D I,k D S L,k A R L,k F M E,k K Q S,k L T M,k L L E,k E E B]), ([N D G J,N I L S,P D G K,N E L Q,N K M O,N D E F,P I K M,P F I L,P B D F,P F K Q,N A B D,P L Q R,N G J O,N G I L,N J M O],[k A A B,k A A G,k A A Q,k A A R,k A T A,k D F Q,k D K G,k E S A,k J A I,k J A Q,k G K G,k B R L,k K T B,k I A I,k D S O,k F F M,k I R I,k A K Q,k E E E,k E B J,k K E L,k I S I,k I G F,k G T E,k F B T]),
  ([P D F I,P A D E,P B D F,P E I L,P L Q R,N D E F,P D G K,N E L Q,N K M O,P I K M,P F I L,N G J O,N G I L,N J M O,P F G O,P I K Q],[k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k F A T,k F S R,k F S S,k E R I,k E Q F,k E S A,k E Q A,k L L I,k L G E,k K F J,k L A K,k E S F,k M A D,k F T S,k I T O,k I T S,k D G A,k L Q T]), ([N G I L,P E I L,N D E F,P B D F,P L Q R,N E L Q,N I L Q,N D F G],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A Q,k A A R,k E K S,k A J Q,k D F B,k E R I,k E S Q,k E T D,k E S A,k E S S,k D F D,k D E Q,k L F E,k D A R,k D D R,k L F F,k B R B,k L F D,k E D B,k E Q D,k E A A,k E B R,k M A B,k B T E,k D A E,k L J R,k L J Q,k E F L,k E G F,k E Q F,k J A I,k B R M,k G I Q,k K O R,k G K G,k B R L,k D I R,k D S L,k K T B,k L A Q,k M A E,k D S O,k A R R,k J A A,k E E E,k D K G,k D O M,k B O M,k K E L,k F B I,k G T J,k M A D,k F K G]),
  ([P G J O,N E F K,N K M O,N D F I,P E F I,P F G I,P G I L,N E L Q,N D E F,N F L Q],[k A A G,k A A M,k A A O,k A A Q,k A A R,k D F B,k E S Q,k E G F,k E S A,k D F D,k D D R,k K S O,k D S I,k F K D,k G B D,k K D R,k I G G,k L G I,k G J Q,k J G E,k J G F,k D G G,k D Q G,k G T I]), ([P I K M,N D F I,N D F G,P L Q R,P G I L,N E L Q,N D E F,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k A A R,k A J Q,k A K D,k E D L,k B Q D,k E B Q,k D F B,k E S Q,k E T D,k E S A,k B R L,k D F D,k D E Q,k K F J,k D D R,k L J R,k A O D,k B F R,k E G F,k E Q F,k A O B,k E B J,k E A K,k J A I,k I T S,k A R O,k G K G,k E E E,k K T A,k K E L,k D S M,k M A G,k B R R,k D K G,k D O M,k E A D,k K F D,k E F L,k I A I,k I G F,k F F M,k F B T,k I S I,k G T E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P E F I,P F I M,N E L Q,N D F I],[k A A A,k A A B,k A A M,k A A O,k A A R,k K E F,k G J D,k E S Q,k E D E,k L K J]), ([N K M O,N G J O,N D E F,N E L Q,P B D F,P L Q R,N D F I,P F G J,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k D A D,k E O M,k B T D,k D D E,k D F B,k E R I,k E G F,k E Q F,k E R K,k D A B,k B T B,k E O J,k E Q M,k J A I,k G I Q,k G M L,k K O S,k E D M,k G K G,k D S L,k M A J,k L A Q,k D S M,k K S T,k K T A,k D D O,k E Q L,k E S L,k D M F,k D S A,k E E L,k E S O,k I A R,k I J A,k F J R,k F T M,k I T M,k F F M,k D K G,k K E L,k I R J,k J B M,k E E E,k I S B,k F B D,k I R I,k D G L,k D G A,k L A K,k J L K,k L M T,k K M B,k F E A]),
  ([N I J O,N K L S,P K M O,P B D F,P F M Q,P L Q R,P A D E,N D E F,N G J O,N E L Q,N I K M,P E G I,P F G J,P F G I,P F G M,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k E A K,k B T D,k D M F,k E E L,k L E K,k E T D,k E S S,k J Q E,k B T B,k L T G,k D E Q,k B J F,k B Q E,k B Q R,k J B L,k K E R,k K F O,k F T M,k I A R,k K E O,k D B O,k J D E,k F F M,k E R Q,k F A I,k I R J,k L T E,k E E I,k L M S]), ([N E F L,P E G J,P G J L,N D E F],[k A A B,k A A Q,k J A F,k J O K,k E F E]),
  ([N E F I,P K M O,P B D F,P L Q R,N D E F,N G J O,N E L Q,N I K M,P E G I,P F G J,P F G I,N D E I,N F L Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k D I S,k D S M,k D S R,k D S S,k D F B,k E R R,k G M T,k B K D,k E Q M,k L A R,k K T A,k M A L]), ([N A B D,P K M O,N D F I,P E F I,N E F J,P M O T,P I R S,N I K M,N I K Q,N D I J,N B D G],[k A A A,k A A B,k A A M,k A A O,k E D F,k D G B,k D G A,k B T D,k E R I,k L O D,k L T K,k B T B,k G J K,k I I M,k J L T]),
  ([N G J O,N D F I,P B D F,N E L Q,P L Q R,P E I L,N D E F,N I L Q,N D F G],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k A K D,k L S S,k A J Q,k E B R,k M A F,k B T D,k E B Q,k D F B,k E Q O,k E T D,k B M Q,k F T E,k D T Q,k E A A,k B Q D,k M A I,k B T B,k E Q M,k D E Q,k B M O,k M A M,k E D F,k M A K,k G K G,k K T F,k M A O,k D T G,k F K E,k G J D,k K E D,k M A J,k A R K,k E D D,k E D E,k E D M,k E D O,k L J M,k K F I,k L K B,k K F K,k E D S,k M A A,k G K F,k D O M,k J B R,k E Q K,k E Q L,k L M E,k K E J,k M A Q,k F B D,k G S B,k J G K,k D Q F]), ([P E F I,P G J O,N D E F,N D F G,P L Q R,N E L Q,P F I K,P E I L],[k A A G,k A A L,k A A M,k A A O,k K E D,k B D A,k B R T,k D F B,k E S Q,k G K G,k L Q E,k D F D,k D S I,k D D R,k K S O]),
  ([N D F I,P E I L,P L Q R,N D F G,N E L Q,N D E F,P B D F,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A J Q,k M A F,k M A R,k B T D,k D F B,k E R R,k E S Q,k D T Q,k M A I,k B T B,k D F D,k E D F,k D B S,k D D R,k M A S,k K E S,k D S M,k B Q J,k K T A,k G K G,k J A E,k J O J,k E E O]), ([P G J O,N A B D,N D F G,P B E L,N E L Q,N I L S,P L Q R,P D F I,P G I L,N D E F,N D L Q,N F L Q],[k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k A Q F,k A Q J,k B R T,k D F B,k E R R,k E S Q,k E T D,k E S A,k J A M,k D F D,k L I E,k D E Q,k B K A,k D B S,k D D R,k J K L,k J K Q,k K S O,k D F Q,k D J Q,k D S I,k I A E,k G B D,k K D R,k K E A,k L Q E,k F F M,k E D B,k L L I,k B R K,k L G S,k I R M,k K D S,k A Q S,k E B S,k L F O,k E E E,k E G F,k E R T,k K E L,k L J G,k L L S,k D G Q,k I G G,k F E A,k D G G,k K L R,k J L B]),
  ([P B D G,P D G K,P F I L,N K M O,N E L Q,N D E F,P B D F,P F K Q,P I K M,P D F I,P L Q R,P G K L,P F G J,N G J O],[k A A B,k A A D,k A A G,k A A Q,k A A R,k F S M,k F S Q,k J A D,k B J O,k E Q F,k E S A,k D S O,k B D D,k A Q G,k F S E,k F T S,k M A F,k D K G,k I A G,k F F M,k I R I,k A K Q,k E E E,k E B J,k K E L,k I S I,k I G F,k G T E,k F B T]), ([N K M O,N K Q R,P L Q R,N E L Q,P E I L,N D E F,N G J O,P F I L,P D F I,P G K L,P F G J,P B D F,N G K M,N G I K],[k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k F A T,k E F L,k E O M,k E R I,k E Q F,k E Q S,k G I Q,k K F J,k D I R,k D S L,k L A K,k M B B,k D F Q,k I T O,k I T S,k K E L,k I A B,k E E E,k F F M,k I R I]),
  ([N B D G,N K Q R,P B D F,P E I L,P L Q R,N D E F,N E L Q,P F J Q,N I L Q,N D F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k A F S,k L S S,k A J Q,k M A F,k M A T,k B T D,k D O K,k E B Q,k D F B,k E R I,k E S Q,k E T D,k E S A,k F T E,k D T Q,k B Q D,k A G E,k B T B,k A S R,k J A E,k J A M,k D F D,k D E Q,k B R L,k F S L,k A S Q,k G K G,k B K A,k B T A,k E M A,k A I A,k F A T,k F S S,k I I I,k D A F,k K E Q,k G B B,k A B F,k D F Q,k D F R,k D F T,k D G A,k L L A,k K E R,k M B A,k A B S,k A Q O,k J K R,k J K S,k J F M,k M B D,k D L R,k K T F,k L J R,k D T G,k K Q A,k L T G,k E Q L,k L T M,k E D S,k E Q K,k K E J,k L M S,k L O D,k D I T,k D T F,k F R Q,k K T R,k L A L,k K M G,k L Q T,k E A M]), ([N J M O,P J M Q,N E L Q,P L Q R,P E G J,P E I L,P B D F,N D E F,P K M O,N I L Q,P F G J,P I M Q,P B D G,N G J O],[k A A D,k D D K,k E O J,k L J R,k K F G,k M A A]),
  ([P I K Q,P E I L,N E L Q,N D E F,N I L Q,P L Q R,P B D F,N D F G],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k B T S,k L S S,k A J Q,k M A F,k M A T,k B T F,k E B Q,k E T D,k E S A,k F T E,k D T Q,k B Q O,k A Q F,k F S L,k B K B,k D E Q,k D A F,k K E Q,k J A E,k B K A,k G K G,k F A T,k F S S,k I I E,k I I I,k L L E,k L L I,k G B B,k E E B,k M B A,k M B E,k B R S,k E A A,k E B R,k E A D,k K F D,k M B D,k L J R,k K Q A,k E Q L,k M B F,k K T E,k L M L,k D T E,k K E I]), ([P E I L,N I L Q,N D E F,P B D F,P L Q R,N E L Q,N D F G],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k A A R,k A J Q,k M A F,k M A T,k M B G,k B T D,k E B Q,k D F B,k E R I,k E T D,k E S A,k A Q F,k B T B,k B K B,k D F D,k D E Q,k D A G,k J A E,k F S L,k B K A,k G M Q,k B T A,k G K G,k B M A,k E L T,k K O T,k F A T,k F S S,k I I E,k I I I,k K R A,k E M G,k L G A,k G B B,k A R I,k D S L,k M B A,k A R G,k G I G,k L Q E,k E A A,k E B R,k D G A,k L E T,k B R O,k E D B,k E Q L,k L T G,k M B F,k J Q M,k L J M])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N I L Q,N D F G,N D E F,P B D F,P L Q R,N E L Q],[k A A B,k A A G,k A A I,k A A M,k A A O,k L S S,k M B I,k D F B,k E S Q,k E A S,k J Q A,k D F D,k A K G,k D T F,k D D R,k K R J,k B D D,k B D E]), ([P D G O,P M O T,P I L Q,P L Q R,P K M O,P E F K,N D F K],[k A A G,k A A I,k A A M,k A A O,k G K E,k A K R,k G L Q,k D F B,k E R I,k L O D,k D K D,k A K S,k E A S,k D F D,k J L G,k A D I,k B T A,k K L G,k J G I,k F I R,k G K F,k L M J,k L O A]),
  ([N G J K,P I L Q,P B D F,P L Q R,N D E F],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A R,k L S S,k F M J,k G F J,k G L Q,k G O E,k E F F,k B R Q,k E Q F,k B M Q,k J Q A,k B M I,k E Q L,k K Q G,k B M O,k D T E,k B M G,k D T G,k I L B,k K Q F,k D T K,k I E I,k L R D,k E Q K,k G K G,k M B K,k D G A,k G S B,k I D T,k D Q F,k J G O]), ([N B D G,N A I L,N E L Q,N K M O,N D G K],[k A A K,k A A Q,k A A R,k A G R,k D F R,k E S A,k D Q G,k I D S,k J F T]),
  ([P A B D,N K M O,N G L Q,N E F K,N A E F,P B D G,N A I L],[k A A Q,k A A R,k G T I,k I E A,k E S A,k D Q G,k J I F]), ([N D F G,N E L Q,P L Q R,N D E F,P B D F],[k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k A J Q,k L S S,k M B J,k D F B,k E S Q,k E S A,k D T Q,k B M Q,k B I A,k D A T,k F M J,k G F J,k G L Q,k G O E,k G O J,k M B L,k D F D,k B M O,k K D J,k D R F,k J Q A,k B R M,k J Q B,k K O R,k D D R,k I L B,k B R D,k B R L,k E A A,k D S I,k E A F,k E D A,k L I E,k J O T,k G L F,k I E G,k I L F,k K D E,k A Q T,k E B S,k D G O,k E D B,k K D M,k L E M,k I E E,k E E E,k E G F,k E R T,k M B M,k K D I,k I G J,k L J G,k M B O,k D G G,k J G D,k J L B,k G J B,k K L F,k L J F,k F D O,k L M J]),
  ([P I L Q,P F K O,P L Q R,P D F G,P B D F],[k A A G,k A A I,k A A L,k A A M,k G F J,k G O J,k D F B,k I K T,k E K R,k E S D,k F S D,k K Q R,k L I O]), ([P G L Q,N F I M,P M O T,P E F I,P L Q R,N A B D,P B D F,P F I L,P D J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k G F B,k G I B,k G L F,k F M R,k D F B,k E S Q,k I K E,k I K J,k I K K,k D F S,k J A K,k L R T,k D F D,k E D M,k D G G,k A F G,k J O O,k D D R,k L M E,k J L E,k D G O,k J G E,k K K T,k G J Q,k F D J,k L L T,k L J J]),
  ([N B L Q,P Q R T,P D E L,P M O T,N G L S,P E F I,P D J O,N F I M,P F J O,P B D F,P F I Q,P D F G],[k A A K,k A A M,k A A O,k I R F,k I R E,k F M S,k E S Q,k D J T,k E D M,k J L E,k K T L,k A D I,k L M E,k L J E,k K L S,k F J E]), ([N A B L,P A E L,N F G I,P G I R,N E L Q,P I M Q,N E G J,P E G L,P A D E,P M O T],[k A A D,k A A O,k A B O,k I A A,k D G S,k D T Q,k G B R,k G B S,k E K T,k L M E]),
  ([P D J O,N I Q R,P M O T,N G L S,P E F I,P F J O,P B D F,P D F G,P L Q R,N F G I,P G I R,N E L Q,P I M Q,N E G J,P E G L,P A D E],[k A A D,k A A G,k A A M,k A A O,k K E F,k B Q L,k E S Q,k B T Q,k L A B,k D D Q,k J F S,k A D O,k A D M,k M D A,k F F M,k I R F,k M B T,k E D M,k L L T]), ([N E F K,N A B D,P L Q R,P B D F,N E L Q,N K M O,N D E F],[k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k E I K,k A K T,k D J A,k D T I,k L S S,k M B Q,k D F B,k E S Q,k E G F,k E Q F,k E R T,k E S A,k E B J,k B O A,k B D I,k I T L,k M B R,k D F D,k F S E,k B B B,k E L I,k K R K,k D D R,k B A S,k B J M,k L F E,k D S M,k F S A,k E K J,k K Q J,k K T G,k L K J,k K E F,k M B S,k J T T,k K Q O,k F S I,k L I R,k L A B,k M D B,k D G G,k I G G,k I G J,k I R T,k F F M,k I A A,k I A K,k D T Q,k D K K,k G B S,k L M D]),
  ([N A B L,N F G I,N E L Q,N E G J,P M O T,N D E F,N G L Q,N F M O,N D F J,P F K L,P D F K],[k A A D,k A A G,k A A M,k A A O,k A A R,k D T M,k I A F,k E K J,k D F B,k E S Q,k D K B,k D K E,k D F D,k L K J,k K T G,k L A S,k D D R,k J F I,k J T O,k K E K,k D I T,k A D O,k M D A,k A D M]), ([P F J O,N F K Q,P D F G,P B D F,P G K Q,N G L Q],[k A A G,k A A M,k A A O,k D F B,k E S Q,k D F D,k L A L,k D D R,k L I T,k K Q O,k F S I]),
  ([N K M R,N B L Q,P D F K,P A D F,P G I L,P B E G,P E F J,P F J K,N G L Q,P I J O],[k A A B,k A A M,k A A O,k A A Q,k A A R,k G B J,k E O I,k E S Q,k E S A,k L J T,k L F Q,k J O F,k F D E,k D G R,k G T D,k K I F,k I S I]), ([P E F K,N K M O,N D E F,P B D F,P L Q R,N E L Q],[k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k L S S,k M B Q,k D D E,k D F B,k E J S,k E Q F,k E R T,k E S A,k B M Q,k F T E,k E S D,k B R M,k K E L,k B M O,k E D S,k K E M,k B R L,k E E E,k B O K,k F S F,k I K G,k I L B,k E L I,k G F B,k G F J,k B S I,k K F D,k L F E,k B F A,k I G I,k F S A,k E K J,k M D E,k F F M,k I R I,k I T A,k M D F,k D K B,k D T F,k E E A,k A D I,k G T G,k G T K,k J O O,k K E J,k M D G,k D D O,k E S O,k L I S,k F F B,k F I E,k L L R,k D T Q,k F K Q])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N K M O,N E L Q,P L Q R,P B D F,N D E F],[k A A B,k A A G,k A A K,k A A Q,k A A R,k M B Q,k M D I,k E G F,k E S A,k D T G,k M D D,k B A B,k F A S,k B A A,k K Q Q,k F M G,k I D K,k I D L,k J F T,k D Q G]), ([P G L Q,P K M O,P L Q R,N F K M,N D E F,P B D F,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k L S S,k F S G,k B T D,k F M G,k G F B,k G L F,k L I O,k D F B,k E S Q,k E T D,k B M Q,k K O Q,k B T B,k J O O,k F S D,k D F D,k D E Q,k B M O,k D S M,k D T F,k E K R,k D D R,k I K G,k J O M,k G O J,k D K D,k K R J,k L J R,k I D Q,k E D F]),
  ([P F J O,N E L Q,P B D F,P L Q R,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A R,k L S S,k M B Q,k M D J,k G O K,k D F B,k E R I,k E R R,k E S Q,k E T D,k F T E,k D F D,k F S J,k D E Q,k A Q Q,k D B S,k D D R,k B K Q,k B J M,k K E K,k L F J,k D S M,k D I T,k F S F,k K E G,k K Q K,k B L M,k B M G,k D T K,k G K G,k K T F,k D T G,k M D K,k K Q O,k M D F,k B B E,k F S I,k I K T,k G K F,k G F J,k L K B,k L F D,k L J R,k K E D,k F S A,k E D F,k E K L,k K Q J,k K E Q,k L I R,k D T Q,k L A B,k I A A,k I R F,k F F M]), ([N F G I,N D J O,N E L Q,P B D F,P D F G,P A D F,P E F J,N I K M,N G K M,N D F J,N I L Q],[k A A A,k A A B,k A A D,k A A M,k A A O,k A A R,k A D Q,k E K L,k A K K,k E K S,k B T D,k E K I,k E K J,k E G K,k E T D,k A K M,k B Q D,k B T B,k L K J,k D E Q,k A D I,k B R L,k F J R,k L J Q,k E D S,k J Q L,k J Q Q,k K E J,k F I B,k E G J,k D T Q,k F K M,k G B O,k K E R,k G Q E,k G O T,k E F D,k D G G,k F D K,k K F K,k I L S]),
  ([N D E G,N E L Q,P F J K,N D E F,N F L Q,N I L Q,N I K M,N I L S,P D F G,P B D F,N F J O,P F G I,P G M Q],[k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k L R O,k D T F,k F S A,k F T E,k E T D,k J Q A,k A Q K,k E D T,k D E Q,k E F E,k L F D,k L F F,k E A A,k E A G,k G B T,k K A A,k L Q I,k L L E,k J Q Q,k E E B,k E D S,k L T M]), ([N E L Q,P B D F,N D E F,P L Q R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k L S S,k M B Q,k M D J,k M D L,k L J K,k D F F,k E R I,k E T D,k D B T,k B M Q,k F T E,k B M T,k D T F,k D D S,k D F E,k F S J,k D E Q,k A Q K,k A S G,k D K B,k B O L,k B D K,k F K I,k G J S,k J Q A,k K E I,k J E I,k E O D,k D S L,k E F G,k A S F,k A D I,k M D K,k G K G,k G L Q,k D E F,k B R L,k L G A,k L J R,k F J J,k M D M,k B L A,k A Q I,k B J Q,k F A R,k F J I,k G Q T,k I F E,k E L O,k A Q G,k D G J,k L F F,k A I Q,k G B B,k B L D,k E L M,k A I O,k L R F,k D K T,k L M S,k F F I,k L I L,k M D O,k F I B,k J Q L,k A S D,k E D S,k E E J,k L M L,k J T J,k B S J]),
  ([P D F G,P F G I,P L Q R,N D E F,P B D F],[k A A B,k A A G,k A A M,k A A O,k F S D,k I F E,k L S S,k M D Q,k D F B,k E S Q,k L I O,k G D Q,k D F D,k A I Q,k I I G,k D D R,k J Q A,k K Q O,k D T F]), ([N M O T,N B F K,N G J O,N F K M,N D F K,N G M O,N J M O],[k E F M,k E Q K,k I M D,k J D O,k D O M]),
  ([P E F I,N A B D,N G I L,N K Q R,N E F J,N B E L,N I L Q,N D I K,P F I K,P K M O,N D F K,N J M O,P F K L,N A E L,P E I K,P F I L],[k A A B,k A A E,k A A G,k A A M,k A A O,k A A Q,k B B O,k D M G,k E O S,k B B S,k G J G,k D F K,k I I Q,k E F T,k D F B,k E S J,k E R I,k E S Q,k D E L,k L R A,k I B S,k I I S,k E S I,k G K D,k G J O,k A E J,k D I I,k L F F,k L G G,k I B F,k D L M,k M D S,k L O D,k G J K,k J L T,k J M A,k D G A,k D G G,k I F J,k I I O,k E F E,k E G G,k K S L]), ([N A B D,P E G J,N B E I,N E I J,N J M O,N D E F,P K M O,P L Q R,P I J O,N G I L,N K Q R,N E F J,N B E L,N I L Q,P F I K,N D F K,P F K L,N A E L,P E I K,N D I J],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k D R A,k B L O,k D G B,k D F B,k E S J,k E R I,k E S Q,k B T B,k D F D,k G L K,k I I M,k D D R,k A T Q,k M D T,k A T M,k D S M,k K T A,k G K G,k J A I,k J O K,k B A D,k E F E,k E G I,k I F M,k L O D,k D G A,k G O A,k J M G]),
  ([N G I L,P K M O,N D E F,P F I K,P L Q R,N E I J,P B D F,N K Q R,N E F J,N I L Q,P E I K,N D F G],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k M D Q,k D E A,k A K O,k D I T,k D T D,k E F A,k E I T,k B T D,k D F B,k E S Q,k E T D,k B J I,k F L G,k G D Q,k K I E,k A M R,k B M O,k B E J,k B T B,k D F D,k D E Q,k B J G,k A E I,k I I K,k F I J,k I B Q,k I I R,k D D R,k F J F,k A E D,k E A J,k E A K,k L F D,k J J Q,k L J Q,k D L B,k B A Q,k M E A,k G S E,k I A T,k L Q B,k D Q E,k D Q F,k J A I,k J G O,k G K G]), ([N E F L,P G I L,N I K M,N D E F,P E G I],[k A A A,k A A B,k J A E,k B T D,k E E O,k B T B,k J O J]),
  ([P A B D,P J K Q,N F L Q,N A E I,N E I J,P B D F,N A E L],[k A A Q,k G S E,k I A T,k D Q E,k J G M]), ([N I K R,N B D G,N B E L,N D I J,N F L Q,N A E I,N E I J,P B D F,N A E L,N K Q R,N A B G,N G I K],[k A A B,k A A E,k A A M,k A A O,k E O L,k E R I,k E S Q,k L G D,k D I M,k I J B,k E Q I,k M E E,k D G A,k D G B,k J L T,k I I M]),
  ([P K M O,N E I J,P B D F,N D E F,P F G I,P I K Q,P L Q R,N I K M,N E F J,N I L Q],[k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k M D Q,k M D R,k A K O,k D T D,k D T F,k D F B,k E S Q,k E T D,k B I B,k F L G,k G D Q,k K G J,k A J Q,k A M R,k B M O,k D F D,k D E Q,k B I E,k D T Q,k I I K,k D D R,k A E G,k K R J,k D L E,k D L F,k D L G,k I I I,k L J Q,k G L M,k E D F,k B M D,k M E B,k M E D,k A E A,k G K G,k K S I,k K T A,k K T F,k D S B,k E E O,k D K Q,k I B G,k I I L,k G J Q,k M E F,k B T Q,k G J K,k E S F,k L O D,k D D I,k E Q K,k M E E,k J D O,k D F Q]), ([N K M O,P I K Q,P F G I,P L Q R,N D E F,N I K M],[k A A B,k A A G,k A A Q,k E O M,k E G F,k K S I,k J A I,k G K G])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P I K Q,N I K M,N E F J,P B D F,N D E F,P F G I,P L Q R,N I L Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k A K O,k M D Q,k M E I,k D F B,k E S Q,k E B D,k F L G,k G D Q,k M E G,k D F D,k B B J,k B B M,k B F M,k J O L,k D D R,k B J L,k G L M,k A E A,k G K G,k K S I,k K S O,k K S S,k D S B,k E Q I,k G Q O,k I J B,k D I M]), ([P E F L,P J M Q,N D E F,N D F G,N I K Q,P K Q R,P B D G,N E F J,P K M O,N B E L,P L Q R],[k A A G,k A A M,k A A O,k A A Q,k A A R,k A G B,k D T E,k A I G,k G K G,k E T D,k M B Q,k I F J,k D E Q,k F L G,k E F E,k K T E,k A E A,k L Q E,k E F J,k D K M,k K S M]),
  ([N A B D,P K M O,N I K Q,N B E I,N D E I,N D E F,N D F G,N E F J,N I L Q,N B E L,P L Q R,N D K M,N D I J],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k A J Q,k D F G,k D R G,k D G B,k B T D,k D F B,k E R I,k E S Q,k E T D,k D T Q,k M B J,k B T B,k D F D,k D E Q,k F L G,k I I M,k B T A,k D D R,k A E G,k E G B,k J I J,k J I K,k D G A,k D G G,k I I O,k B A D,k E G J,k M E K,k B D A,k J O J,k J O L,k D S M,k L E R,k D L E,k I F M,k G O B,k E F J]), ([N E F L,P A B D,N A E I,N D E F],[k A A A,k A A B,k A A Q,k J A I,k J O L,k D Q E,k G S E]),
  ([P K M O,N I K Q,N D F G,N D E F,N E F J,P L Q R,P B D F,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k A J Q,k D I T,k D T D,k D T E,k M B Q,k B T D,k D F B,k E S Q,k E T D,k D T Q,k B M O,k B I B,k B J I,k F J A,k F L G,k G D Q,k B T B,k D F D,k D E Q,k B G K,k B J G,k J B E,k I I K,k D D R,k B E J,k F I J,k I B Q,k I I R,k F J F,k G L A,k J J Q,k M E L,k I A T,k M E M,k A E A,k G K G,k G S B,k K T E,k K T F,k D Q F,k J G O,k E Q L,k B R O,k J D O,k L Q E,k D K M,k G Q B,k K S O,k D O M]), ([N I K M,N I L Q,N E F J,P L Q R,P B D F,N D E F,P F G I],[k A A A,k A A B,k A A D,k A A G,k D I T,k M D Q,k M D R,k M E J,k B T D,k F J A,k F L G,k G D Q,k M E O,k B T B,k J B E,k E G A,k E O M,k I I M,k J A G,k G I G,k J B B,k D G B,k A E A,k D O K,k G Q B]),
  ([N E F G,N K M O,N A E L,N D G J,N F L Q,N D E F],[k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k D S I,k D S J,k D D A,k D F B,k E S Q,k E S A,k E F I,k D F D,k K S Q,k B R L,k D D R,k E F L,k K S O,k I B K,k D K G]), ([P A B D,N K M O,N F L Q,N A E L,P B D F],[k A A B,k A A Q,k A A R,k I A T,k E G F,k E S A,k B A B,k J G R,k B A A,k D Q G,k I B E]),
  ([N I L Q,N E F J,P B D F,P F G I,N D E F,P L Q R],[k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k A A R,k D I T,k M D Q,k M D R,k M E Q,k D F B,k E S Q,k E T D,k E S A,k B I B,k F J A,k F L G,k G D Q,k A J Q,k D F D,k D E Q,k D A G,k B I E,k D T Q,k D D R,k L J R,k D A F,k A E G,k E G F,k E Q F,k E R T,k A E B,k I I O,k J A I,k J B D,k G K G,k K S K,k M E R,k M E S,k B A Q,k D F Q,k D G G,k D L B,k L F D,k I I L,k E F D,k J L M,k L M E,k G I O]), ([N E F J,P F G I,N D E F,P B D F,P L Q R],[k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k D I T,k D T E,k M D Q,k M D R,k M E T,k E S Q,k E S A,k F L G,k K L Q,k A J Q,k D B E,k G L Q,k G M E,k G O E,k M B L,k D B D,k D L J,k E A S,k B R E,k K Q F,k B R M,k J Q B,k K O R,k F L E,k F I R,k B R D,k B R L,k E A A,k D S I,k L M J,k E A F,k L I E,k J O T,k E S L,k A E E,k K D E,k E B S,k E D B,k K D M,k L E M,k E G F,k E R T,k G T L,k L J F,k D K J,k G J B,k J G B]),
  ([N K M O,P E F G,P F G I,N B E L,N F L Q,N I L Q,N D F G,N D E L,N A E L,P B D F],[k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k M E S,k D F B,k E S Q,k E G F,k E Q F,k E R T,k E S A,k D F D,k I I O,k G I Q,k J B D,k L Q E,k D D R,k D G G,k E B R,k D F Q,k D A F,k L F D,k G I L,k I I L,k E F D,k J L M,k L M E,k G I O]), ([N B D J,N A B D,P D G I,N D F K,N F K M,P L Q R,P K M O,P E F I,N B E L,P B D F,N I L Q,P E Q R,N F L Q,N D I K],[k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k D G F,k D G G,k A S I,k D K D,k E E F,k D G D,k B O I,k D E M,k F R R,k D F B,k E O I,k E S Q,k E T D,k A S J,k D E L,k D F D,k J M A,k D E Q,k D G J,k B O T,k D D R,k J J O,k L J R,k A F M,k J G Q,k J I S,k J F S,k G T Q,k G A M,k F L G,k F E B,k I O J,k A S F,k K R J,k I B J,k E D F,k G J K,k D E G,k L O D,k E S O,k E Q K,k J D O,k L G F,k D F Q,k I I L]),
  ([N D G J,N A B D,N D F G,N B E L,P D G I,P E F G,N I L Q],[k A A B,k A A G,k A A L,k A A M,k A A O,k D F Q,k E F F,k D F B,k E S Q,k I I L,k G I Q,k D F D,k E B R,k D D R,k L F D]), ([P B D G,P J M Q,N I L Q,N B F J,N B E L,P B D F,N I K M,N D F G,N F I J,P D G J,P D G I],[k A A A,k A A B,k A A M,k A A O,k A A R,k A G Q,k I F S,k I I L,k B T D,k E T D,k A G O,k B T B,k D E Q,k A I T,k I I S,k L F F,k E D F,k D R K,k I I I,k K R E,k K R I,k E F O,k I M B]),
  ([N A B D,P K M O,N B E L,P B D F,P F J K,P E F J,N D F G,P D G I,P E F G,P L Q R,P E F I,P E Q R,N D I J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k B D I,k D G B,k B M Q,k B T D,k F T E,k G F M,k G J D,k I I T,k J O I,k J Q A,k F R R,k D F B,k E R I,k E T D,k B M O,k B T B,k M B Q,k G K G,k G L Q,k D F D,k D E Q,k G K D,k I I K,k I I M,k F L G,k M F E,k B T A,k J J Q,k L J R,k D K D,k M F D,k J D O,k I I O,k E Q L,k B A D,k B A F,k M F F,k A S E,k D G A,k A R G,k J M G,k K R F,k G J T,k I B J,k L O D,k E D D,k E G I,k L J Q]), ([P E F G,P E F J,N A E L,P B D F,N B E L,P F J K,N D F G,P L Q R,P E Q R,P F G I,N D E L],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k B D I,k B A M,k B M Q,k B T D,k I B T,k J B E,k J O I,k J Q A,k E S Q,k E T D,k G J D,k B M O,k B T B,k G K G,k A E G,k G L Q,k D E Q,k I I K,k G I G,k M F B,k G K B,k L J R,k A S I,k E E O,k E E J,k M F G,k G R A,k G R B,k I A T,k E D D,k E D F,k L J Q,k I B S,k D M D,k G S J,k B O G,k D Q E,k D Q F,k G K A,k J G M,k J G O,k D D I,k E Q L,k E S F,k J D O,k G J K,k D O M,k L G D])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N I J M,P A B D,N A E F,N D F I,N D I J],[k A A A,k A A B,k E D D,k D O S,k G J D,k G Q M]), ([P A B D,N F L Q,N I L Q,N A E F,N E F G,P E G J,P L Q R,N D E F,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k D K L,k D K M,k G Q B,k L S S,k M D Q,k B T D,k D F B,k E S Q,k E T D,k E S A,k M E T,k D O K,k B M Q,k F A J,k F L G,k B T B,k D F D,k D E Q,k J Q A,k B M O,k J B E,k I A T,k M E S,k D D R,k A E G,k F B D,k J G R,k L J R,k K S O,k G R A,k E D F,k M F J,k I B S,k L Q B,k L J Q,k J G O,k K S T,k D Q F,k G S J]),
  ([N B D G,P I J M,N D E F,P K M O,N F L Q,P F I K,N J M O,N D I K,N D F K,N F K M,N A B D,N G J O],[k A A M,k A A O,k A A R,k D F Q,k D G A,k E R I,k J D O,k J L T,k E Q K,k E Q L,k L O D,k K S T,k G J K,k D S M]), ([P I J M,N D K M,P F G J,N F L Q,N B E L,N A B D,N B E Q,N D E F,P K M O,P F I K,N D I K,N D F K,N F K M,N I L Q],[k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k E F T,k D F B,k E R I,k E S Q,k E T D,k I I S,k D F D,k D E Q,k B T A,k D D R,k L J Q,k K S O,k M F L,k I O L,k A T D,k D G G,k I I O,k B A D,k E G J,k K S M,k K S T,k E F J,k I F S]),
  ([P K M O,N A B D,N B E L,N B E F,N F L Q,N D F I,P F G J,N B E Q,N D E F,N D I K,N D F K,N I L Q,P E F K,N D E Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k E F T,k D F B,k E R I,k E T D,k D F D,k D E Q,k G K D,k B T A,k J J Q,k L J R,k A T L,k E D F,k I I S,k M F M,k A T J,k D R L,k E E K,k D G F,k G J D,k K S S,k I I O,k I F A,k J J D,k D G A]), ([P F G I,P B D F,P L Q R,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k L S S,k M D Q,k M D R,k M F A,k B T D,k D F B,k E R I,k B M Q,k B J I,k F L G,k F R L,k G D Q,k B D I,k F K I,k G B J,k J O I,k J Q A,k B T B,k D F D,k B M O,k B J G,k J B E,k G K G,k G L Q,k B T A,k I I K,k F R R,k M F I,k B A R,k B A T,k D G L,k D K O,k M F K,k F E B,k K R F,k D G B,k I I I,k I I M,k M F O,k E Q F,k M E R,k J B D]),
  ([N K M O,P B D I,P B D F,N F L Q,P I M Q,P E F I,P L Q R,N A B D,P E Q R,N I L Q,N F G L,N B E L,N D F K],[k A A B,k A A G,k A A Q,k A A R,k E E E,k D M K,k E G F,k E R T,k E S A,k K Q Q,k K R K,k B S O,k G L F,k M B S,k B S M,k G T R,k K B R,k F K T]), ([N A B D,P B D F,N D E F,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k L S S,k M D Q,k M F Q,k D F B,k E S Q,k E T D,k B M Q,k F T E,k B J I,k F L G,k F R L,k G D Q,k B J O,k E B Q,k E K I,k E K J,k E K R,k D F D,k D E Q,k B M O,k B J G,k I B T,k J B E,k B J M,k I I G,k L K J,k G O J,k D D R,k I I K,k F R R,k D G B,k D S M,k B I B,k L J Q,k B I E,k D M D,k B D A,k G K G,k B L B,k M F R,k J J Q,k K S A,k M D K,k K Q M,k K Q O,k E G J,k A S G,k B A D,k A S F,k I I O,k D G G]),
  ([P B D F,P L Q R,N D E F],[k A A D,k A A G,k A A I,k A A K,k M D Q,k M F Q,k M F S,k F L G,k K L E,k E B Q,k E K R,k E T S,k G Q E,k D T Q,k I B O]), ([P B D J,N A E L,P A B D,N I L Q,P D F G,N I K M,N B E L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k I B D,k B T D,k F B O,k G S L,k I A S,k E T D,k A T I,k B T B,k J E E,k D E Q,k I D A,k E L O,k E E O,k E I Q,k E K L,k J I O,k E T M,k J A R,k L F F,k D O R,k E A G,k G R B,k K A O,k A E G]),
  ([P B D I,N A E L,P A B D,N I L Q,P D F G,N I K M,N B D F,P D F L,N B E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k I B B,k M G A,k B T D,k B T R,k D F B,k E S Q,k E T D,k A R S,k D Q E,k B T B,k J E D,k D F D,k D E Q,k I B M,k A T K,k E L O,k D D R,k K R L,k J I O,k K R J,k D O J,k D O D,k J I L,k J E A,k D M E,k E M S,k A E M,k J I R,k D K J,k L J Q,k E E K,k E I M,k E K I,k E T M,k I B R,k L F F,k D O R,k E A G,k G R B,k K A O,k A E G]), ([P D G J,N A D I,P K M O,N B D I,P D F G,N J M O,N D E L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A Q K,k J B D,k J B E,k A F K,k D F B,k E R I,k E S Q,k J B A,k E L A,k D G B,k D K I,k D F D,k D R R,k I F I,k I T F,k B T A,k G R S,k K K F,k D I G,k F A M,k J J G]),
  ([P F G I,N D G J,N B D I,N I L Q,P D F I,N D E L,P D F G],[k A A G,k A A M,k A A O,k A Q G,k J A R,k D F B,k E S Q,k A G M,k D F D,k D O M,k D D R,k L F D]), ([P J M Q,P D I K,P A B D,P L Q R,P D J M,N D G L,N D E L],[k A A A,k A A B,k A A G,k A A K,k J I E,k J F R,k A T F,k G L F,k K L E,k J A K,k E T S]),
  ([N A E L,P D F G,N I L Q,N B D F,P A B D,P L Q R,P K M O,N F L Q,N B E L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k D O I,k B T D,k I A S,k D F B,k E S Q,k E T D,k B T B,k J B E,k D F D,k D E Q,k D D R,k K T F,k L J R,k M G A,k M G B,k D Q E,k D O S,k D O T,k D Q A,k I B M,k L J Q,k K T A,k I B L,k D K J,k D O A,k M G D,k A D R,k J A T,k M G E,k E K L,k J B B,k D O K,k I B A,k A R B,k M G F,k D D O,k E M S,k E S L,k D D F,k B M R,k E S F,k J B A,k D K B,k K Q O,k K T R,k L J J,k J O B,k F B K]), ([P F J O,P G I K,N F K Q,N F I K],[k A A G,k A A M,k A A O,k D F B,k E S Q,k D F D,k L A L,k D D R,k G O G,k K R D])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N F G I,N D E L,P L Q R,P A B D,N E L Q,N B E L,N E L M,N B D F,N F K Q,N I L Q,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D M O,k E K L,k B T D,k G O K,k B J O,k E K I,k E T D,k B Q A,k B T B,k B O J,k B J M,k D E Q,k I J B,k I J A,k D O A,k L J Q,k I F T,k J A T,k D S E,k E B F,k E L T,k M G I,k M G G,k D O D,k J D K,k E M S,k J F R,k K A S,k K F A,k D Q F,k A E F,k G S D,k G S L,k F K M,k A E Q,k D Q Q,k F M G,k A I L,k J T S]), ([N D E L,N E L M,N B E L,N I L Q,P A B D,P D F G,N D E F,P L Q R,N E L Q,N I K M,P D F K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k J D I,k M F T,k J F F,k J F G,k D F B,k E O I,k E S Q,k E T D,k D S K,k E L O,k M G J,k D F D,k D E Q,k J F L,k A Q I,k B A M,k J A R,k B O T,k D D R,k A Q G,k B A K,k L F F,k B L E,k L F D,k E T M,k D O R,k B K Q,k E A A,k E A G,k G R B,k D O D,k K A O,k F L A,k J D K,k A I Q,k E M S,k D R B,k I F M,k K F A,k L J Q,k E F J]),
  ([P D E L,N B E L],[k A A K,k A F M,k A F O]), ([P D F G,N B E L,N I L Q,P A B D,N D E F,P L Q R,P K M O,N F L Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k M G L,k M F T,k L J K,k E T D,k M G G,k D D S,k D E Q,k F L G,k F L F,k K T F,k L J R,k D O E,k M G K]),
  ([N F J K,P D I L,P L Q R,P K M O,N I L Q,P A B D,P D J L,P D F K,N D E L,P F G O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k A O M,k B L G,k J B E,k D F B,k E R I,k E T D,k B M S,k E B D,k D F D,k K T Q,k D E Q,k B T A,k L J R,k K R M,k G L R,k L A K,k J F G,k F L G,k I B B,k D O S,k D Q A,k L J Q,k E M R,k L O A,k L O D,k K O M,k J M T,k F A Q]), ([N B E L,N I L Q,P A B D,P K M O,N F L Q,P L Q R,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k M G L,k M F T,k M G M,k B T D,k I J D,k D F B,k E R I,k E S Q,k E T D,k D O I,k A G B,k D M Q,k D M R,k D M T,k B T B,k G O Q,k D F D,k D E Q,k G M M,k B T A,k D D R,k K T F,k L J R,k K R F,k K R O,k K S O,k D O E,k A R S,k A S B,k D O M,k M G O,k J B D,k A S A,k J B A,k B R O,k F B O,k D O B,k E Q L,k K T E,k D Q F,k D S F,k E Q K,k J F R,k K S T,k L O D,k F L G,k D O A,k I B B,k J A T,k D Q A,k K R A,k K T Q,k G I E,k J M T,k L O A,k F A Q,k K O M]),
  ([N D F I,N D I J,N F L Q,N B D F],[k A A G,k A A M,k A A O,k A G F,k D O A,k D F B,k E S Q,k D O T,k D F D,k K T A,k D D R]), ([N B D I,N D E L,N E L Q,N B D F,N F I K,N I L Q,N D I M,N I K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D Q D,k D Q A,k J B E,k A F K,k D F B,k E S Q,k E T D,k J F O,k A G S,k D O S,k D F D,k D E Q,k D D R,k K F K,k L J M,k K R D,k D Q F,k D O D,k J F R,k J B Q,k E M S]),
  ([P F J O,P B D I,P A B D,P D F L,N F I K,N F K Q,N I L Q],[k A A G,k A A M,k A A O,k D F B,k E S Q,k D F D,k L A L,k D D R,k K R D,k K R J,k L L I,k A R S,k F B M]), ([P K Q R,P G M Q,N I L Q,P A B D,P K M O,P L Q R,P E F G,P Q R T,P I K Q],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k G L O,k G O I,k L M F,k L M I,k L L I,k A A T,k E T D,k L O R,k D E Q,k D R F,k K A O,k L J R,k F D O,k E I Q,k E T M,k K L J,k E A G,k L F F]),
  ([N E I L,P D F G,N D E L,N I L Q,P A B D,N I K M,N B L Q,P I K Q,P G M Q,P J K Q],[k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k K A O,k K A R,k E T D,k E B D,k D E Q,k I F T,k I S S,k E I Q,k E K L,k E T M,k J A R,k E A G,k L F F]), ([N J M O,P I K Q,N D E L,N E L Q,N I L Q,P L Q R,P A E L,N B L Q,P A B D,P K M O,N D E F,P J M Q,N F J O],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k B T S,k M D Q,k D D K,k J F R,k B O E,k E O J,k E R I,k E S S,k A F A,k L J R,k D Q F,k D O J,k K F G,k B J F,k F B O,k G S L,k J F I,k E O G,k L A Q,k D M T,k D Q K,k J D I,k E L O,k M I A,k E G G,k M I B,k A E F,k A O F,k A E Q,k E A M,k I T F,k F M G,k E L A,k J T R,k K E T,k L F A,k A M G,k G S D,k J A R,k D T Q,k E K L,k F K M]),
  ([N D E I,P J M O,N E L Q,P I K Q,N I J M,N I K M],[k A A A,k A A G,k A A M,k A A O,k E A J,k E A M,k E T D,k K F F,k G L M,k L M L]), ([P I K Q,N D E L,N D E F,N F L M,N I L Q,N E L Q,P A B D,P L Q R,P A E L,N B L Q,P K M O,P J M Q,N F J O],[k A A D,k A A K,k A A M,k A A O,k A A R,k M I D,k E T D,k E O E,k D E Q,k D A R,k L J Q,k L J R,k B Q G,k E I M,k M I E,k B R A,k E T M,k A O F,k E T T,k E A E,k L Q A,k B E Q,k J Q M,k L F F,k E L O,k E A G,k K A O]),
  ([N I J M,N E G M,N I K Q,P A B D,N D E L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k B T D,k E E K,k E I M,k E T D,k B T B,k E T M,k D E Q,k J B B,k E A G,k L E T]), ([N E I K,N I K Q,P A B D,N I K M,N D G M,N I L Q,N D E L,P G M Q,P J M Q],[k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k K A F,k K A I,k E J K,k E T D,k M I G,k D E Q,k L J M,k E B F,k G S Q,k I F T,k I E O,k A B E,k F E R,k E I Q,k L E T,k E T M,k E A G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P I J M,P J M Q,P K Q R,P A B D,N I K Q,N K L Q,N E L Q,P D F G,N D E I,N D E J,N D J M,N I L Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k L J L,k K F G,k E A O,k A A T,k E B E,k E S Q,k E T D,k E A K,k L Q D,k F D Q,k D E Q,k L K G,k K F A,k L E R,k L J M,k D Q F,k D R I,k G S D,k G S E,k F K M,k I D R,k D T Q,k F M G,k E T Q,k J T S]), ([N D E L,N I L Q,P A B D,N D E F,P L Q R,P K M O,N F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k M F T,k M G Q,k B T D,k G O K,k J B E,k A A T,k D F B,k E R I,k E T D,k D E K,k E S S,k D O I,k G D Q,k B T B,k M G R,k A B R,k D F D,k D E Q,k F D R,k B O Q,k J A T,k A B Q,k F F M,k B T A,k K T F,k L J R,k J D J,k D O E,k E M G,k J F G,k J F Q,k M G S,k F B L,k M G T,k D O D,k J D K,k E M S,k J F R,k M I F,k E G B,k K R A,k D M T,k J D I,k E L O,k J F L,k M I I,k A O A,k B F Q,k F A A,k F D K,k A O L,k M I J,k D R B,k E E K,k M I G,k F L A,k K F E,k G R B,k D O R]),
  ([N D E I,N G M O,N E L T,P E F K,P A B D,P D F K,N I K Q,N E L S,N E K M,P D F J,N B D F,N E L Q,N I J M,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k E A O,k E A J,k B T D,k B Q G,k E E K,k E O J,k D F B,k E R E,k E R I,k B F Q,k F L A,k J Q E,k K F F,k B T B,k B Q F,k E Q D,k D F D,k E R D,k F A F,k G R B,k F A I,k L M L,k B T A,k K F M,k D O R,k K M O,k J F A,k J F B,k J F D,k B S T,k E L O,k B S F,k J B S,k E Q Q,k D M T,k K M F,k K R A,k K R M,k K T M,k A R Q,k F J M,k G G F,k F B L,k D J T,k D Q D,k K S E]), ([P E G M,N I K Q,N D E F,N F L M,N I L Q,N I L M,P A B D,N E L T,P E F K,P D F K,N E L S,N E K M,P D F J,N B D F,N E L Q,N I J M],[k A A K,k A A M,k A A O,k A A R,k E T D,k D E Q,k K F E,k M I L,k E T T,k F A A,k F A B,k K A F,k L Q A,k E L O,k J Q M]),
  ([N I K Q,N I J M,N D E F,N I L Q,N I L M,P A B D,N E L T,P E F K,P D F K,N E L S,N E K M,N B D F,N E L Q,N F L Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k B T D,k E I M,k E K I,k E O J,k E T D,k E R L,k B T B,k E T M,k D E Q,k B O Q,k K T E,k D O B,k M I M,k E A G,k K S R,k L E T,k D M S,k G F T]), ([N I J M,N I L Q,N I L M,N D E F,P A B D,N E L Q,N I K M,P E F K,P D F K,N E K M,N B D F,N F L Q,P D E L],[k A A D,k A A K,k A A M,k A A O,k A A R,k E I M,k E O J,k F A K,k F A L,k E T D,k E R L,k E T M,k M I O,k D E Q,k B O Q,k A M I,k M I E,k E T T,k F A B,k B E Q,k L Q A,k L F F,k J Q M,k E A G,k E L O,k K A O]),
  ([P D E I,P E F G,N I L Q,P A B D,N I K M,N B L Q,P I K Q,N J M O,N D E F,P E F L],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B T S,k A F K,k F A A,k F A B,k D F B,k E S Q,k F B L,k J Q O,k B D D,k E J Q,k D F D,k E S I,k E L O,k M F T,k D D R,k K A O,k K R J,k D O D,k J E A,k E M S,k K A S,k E B F,k I F T,k I S S,k E I Q,k E K L,k E T M,k J O R,k E A G,k L F F]), ([P E F G,P I K Q,P I J M,N E K M,N B D F,N I K M,N E L Q,P A B D,N E L S,N G L Q,N I L M,N I L Q,N B L Q,N D E F,P E F L],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B T S,k B T T,k A A T,k D F B,k E R I,k E S Q,k E T D,k D F D,k D E Q,k B T A,k L J Q,k K E B,k M I R,k D M T,k E A M,k B G J,k F D K,k J T R,k K B I,k K M J,k E T Q,k F A I,k D T Q,k J B T,k A I K,k K E Q,k E K L,k K D R,k L G I,k L G K,k B K Q,k D Q S,k D R K,k D O D,k J D B,k E M S,k K F A,k K F G,k E L E,k I F O]),
  ([P I K Q,N E L S,N D L Q,P K M O,N F L Q,N B D F,P I J M,N E K M,P A B D,N D E F,N I L Q,N E L Q,N G L Q,N B L Q],[k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A F D,k D T L,k B T S,k D F B,k E R I,k E S Q,k E T D,k E S S,k D F D,k D E Q,k B O Q,k D A R,k D D R,k L J Q,k L J R,k M I S,k A I D,k D Q J,k D Q K,k L Q A,k A I B,k K S O,k B G E,k F A B,k A F T,k F A I,k E A M,k D O M,k J D G,k J D F,k M G R,k E Q K,k J K F,k L O D,k K T Q,k K M G]), ([N E F G,N D E K,N E L S,N I K Q,N J M O,N D I J,N E K M,P A B D,P D F K,N B D F,N F L Q,N J K Q,N D E F],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k A K A,k D S I,k D S L,k B T D,k D F B,k E R I,k E S Q,k A J S,k B T B,k D F D,k A G B,k B T A,k D D R,k K R A,k K R M,k K S O,k A R Q,k A S A,k D O M,k F B L,k F B O,k J D F,k D O T,k D Q F,k E Q L,k L K B,k J F E,k K M O]),
  ([P J M Q,N D E K,P I J M,P A B D,N I K Q,N K L Q,N E L Q,P D F G,N D E I,N D E J,N I L Q,N E L S],[k A A G,k A A M,k A A O,k K F G,k E S Q,k E A K,k L K B,k K M O,k M I J,k J F E]), ([N D E I,N E L S,P A B D,N B D F,N I K Q,N D E F,N E K M,P I J M,N K L Q,N E L Q,N I L Q,P D F K,N F L Q,N I K M,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k E A O,k E A T,k B T J,k A A T,k D F B,k E R I,k E S Q,k E T D,k B F Q,k B F T,k B T B,k D F D,k D E Q,k F A F,k F D Q,k B I K,k B T A,k D D R,k L J M,k F A I,k D R I,k A O S,k J D D,k J D G,k E B O,k M G R,k B J B,k A K E,k J D A,k K M K,k E F S,k B T G,k M J A,k K E B,k D M T,k M J B,k D D L,k E M S,k E S O,k B M R,k J D B,k L Q F,k D O D,k E T Q,k B K Q,k K T T,k D T Q,k L E S,k D B R,k G F T,k D B Q,k K T G,k K M D]),
  ([N I L Q,N F L Q,N D E F,P A B D,P K M O,P L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k M F T,k M G Q,k M I K,k B T D,k G O K,k D F B,k E S Q,k E T D,k E S S,k A F A,k A F L,k G D Q,k F A K,k G T S,k I D K,k B T B,k L O M,k D F D,k D E Q,k B O Q,k D A R,k F B Q,k F F M,k F M G,k D D R,k K T F,k L J R,k D O E,k D Q M,k M I Q,k L J Q,k M I T,k M J D,k A F K,k F A A,k F A B,k F B L,k B B Q,k L Q A,k K R D,k J Q O,k D O D,k E L O,k J E A,k J I I,k K A F,k E M S,k K A I,k E B F,k G S Q,k I F T,k I E O,k A B E,k F E R,k E I Q,k L E T,k E T M,k E A G]), ([N G M O,N J M O,P J M Q,N E L Q,P A B D,N A I L,N I L M,N D G M,N D E G],[k A A A,k A A B,k A A K,k D O R,k E A G,k I E M,k I D S,k I E R,k G S S,k J F R,k E F J,k D Q F,k K F A,k G S D]),
  ([N J M O,N D G M,N A I L,P E G K,N E L Q,N K L Q,P J M Q,N I L M,P A B D,N D E G],[k A A K,k D D J,k D D K,k M J F,k I D S,k B S E,k L F K,k J F R,k K F B,k I E J,k D Q F,k G S D]), ([N D G M,P J M Q,N J K R,N E I L,N B E G,N G L Q,N A I L,P E G K,N E L Q,N K L Q,P A B D,N I L M,N D E G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k D Q T,k M J G,k I E M,k E T D,k B E Q,k G S Q,k L E L,k E B D,k D Q R,k I E K,k J Q B,k E F E,k L G L,k G S O,k D O R])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P J M Q,N F L Q,N B D F,P A B D,N A I L,N J K R,N J L Q,N E K M,N E L Q,N E I L,N B E G,N G L Q,P E G K,N K L Q,N I L M,N D E G],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k D O I,k M J I,k B J D,k A F A,k I D S,k D F B,k E R I,k D Q O,k J F L,k J F R,k D F D,k B D D,k E L O,k B T A,k J D I,k D M T,k K R O,k L A E,k A S B,k J B A,k I E B,k D O B,k D Q F,k K Q F]), ([N F L Q,P K M O,P A B D,N D E F,P L Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J E,k B T D,k G O K,k L J K,k A A T,k E S Q,k E T D,k F M J,k G L Q,k G O E,k G O J,k B T B,k G O Q,k D D S,k D E Q,k A E R,k I D S,k E A S,k J R Q,k K Q G,k E I S,k L E M,k A E S,k B G F,k D A Q,k L E O,k G S Q,k F A E,k E T M,k I E Q,k E B D,k K L Q,k E A B,k E A E,k E B L,k J G A,k G T M,k G L F,k D B I,k D Q I,k L O D,k K L K,k K L M,k M J J,k E M S,k E Q L,k B M R,k B S B,k K Q B,k L O Q,k B R L,k D M Q,k K T I,k J A S]),
  ([P F L Q,P L Q R,N D E F],[k A A B,k A A G,k A A Q,k M F T,k G G O,k G K G,k D B T,k D O G,k I G T,k J A I,k B O D,k D Q E,k I M R,k A G G]), ([N A I L,N E L Q,N K M O,P D K L,P A B D],[k A A K,k A A Q,k A A R,k I E D,k I D S,k E S A,k D Q G,k J F T]),
  ([N D E L,N E L Q,N K M O,N B D F,P F J K],[k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k J B A,k D F B,k E O I,k E S Q,k E S A,k D O D,k D F D,k J F T,k L A S,k B O T,k D Q G,k J F I,k J F J,k A G I,k D O J,k I O B,k B O K]), ([P E G K,N D G J,N B D F,N K M R,P A B E,P G K L,N E L Q,N E F K],[k A A M,k A A O,k A A Q,k A A R,k F D I,k B B A,k E S Q,k E S A,k A I B,k K F D,k A F T,k L G R,k D O M]),
  ([P F J O,N D L Q,N B D F,P K R S,N F L Q,N D E G,N K M R,P A B E,P G K L,N E L Q,N E L S,N E L T,P Q S T,N D E I,N D E F,N K M O,P G J K],[k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k D T Q,k E S E,k E S Q,k E S A,k L A J,k J K J,k K E L,k A G J,k I T O,k D Q G,k M J Q,k J E T,k B E J,k E A B,k E A D,k K M J,k E A Q,k K S Q,k L G J,k D A K,k D M R,k K M D,k J K A,k K T G]), ([N E L Q,P A B D,N D E F,N J M Q,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k M D Q,k M J L,k B T D,k A A T,k E R I,k E S Q,k D B T,k D D O,k E G J,k E K D,k E M S,k E Q L,k E S A,k M J K,k B T B,k A A S,k D D F,k E S O,k B A G,k B I T,k B M S,k B R Q,k B S D,k E S F,k B A A,k B I K,k M J O,k B R L,k M J M,k F A I,k A D O,k F A K,k F A L,k I D K,k F M J,k E B J,k F K B,k F M G,k K B A,k K M L,k K M M,k J T T,k F A B,k E S M,k E T Q,k M J R,k B M T,k D O D,k D O F,k F J M,k I T R,k J K J,k K F J,k L A I,k E O M,k L J T,k D J R,k E K J,k G F T]),
  ([P A B D,N J M Q,N D E F,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J L,k M J S,k B T D,k E S Q,k D B T,k D D O,k E G J,k E M S,k E Q L,k E S A,k E S L,k M J K,k F A J,k F L G,k K L E,k K L Q,k B T B,k D D F,k B A E,k B A G,k B M S,k B R Q,k K O M,k J B E,k E T S,k F A E,k E S F,k B A A,k J B A,k J B D,k F A Q,k M G R,k J A K,k E A S,k I B E,k D O D,k M E R,k J A T,k G L F,k G L Q,k D Q G,k G I Q,k K T R,k J I F,k J I T,k D M Q,k D A L,k I B A,k I B B,k D A K,k D O K,k M G E,k J M R,k K T G]), ([N D E G,N F G I,N F L Q,N K M O,N E L Q,P F J K,P D F J],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k I T Q,k G G K,k J B A,k D T Q,k E K J,k E R R,k E S Q,k E S A,k E T B,k B A L,k L K J,k K F D,k F R O,k K E R,k E L I,k K J D,k E K T,k B J R,k D A B,k B M B]),
  ([N F G I,N K M O,N G L Q,P F J M,P E F J,P G K L,N F L Q,P M R S,N E L Q,P D F J],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k E K J,k E K R,k E S Q,k B M S,k E S A,k J O O,k M K A,k F O O,k F O S,k F Q A,k J O F,k E J G,k L F Q,k L I S,k L J T]), ([P D E G,P E G I,P E F J,N I L Q,P G K L,P F J M],[k A A K,k A A Q,k A A R,k F O O,k F O S,k E S A,k J Q L,k L F E]),
  ([N K M O,P G K L,P L Q R,N A B D,N F G J,P D F J,P E F J,P F J M,P D F O,P M R S,P E F G,P E F I,N F L Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k A Q R,k G G M,k B T D,k F O E,k E O I,k E S Q,k B M S,k D M K,k E S A,k D D M,k B T B,k M F S,k J B A,k J B I,k J B J,k J Q A,k G T O,k D D Q,k A B D,k F R L,k G I B,k G I F,k G B B,k D I E,k K E J,k K E K,k M K B,k E S L,k B A K,k G D R,k M K D,k E O M,k I T Q,k D A G,k K F J,k K F D,k I T R,k L O Q,k E L I,k F Q O,k L M F,k J K D,k L L G,k L G S,k J M J,k D L M,k G T A,k I A M,k I R S,k F F M]), ([P F G I,P D F O,P L Q R,P E K L,P D E K,P M R S,P E I M,N D E I,N A B D,P D E L,N F G J,N K L S,P K M O,N I K R,P E F G,P D F G,N D L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A Q I,k D G J,k J E F,k B T D,k G F S,k D E T,k D F B,k E O I,k E S Q,k G B B,k E Q D,k B T B,k D E S,k J K G,k G F T,k K F K,k L G D,k E M F,k D L M,k L M S,k G Q G,k G Q L,k F R Q,k I A D,k K M I,k F F M,k J M D,k I R Q]),
  ([N J M Q,P L Q R,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J L,k M J T,k B T D,k E O I,k E S Q,k E T D,k D B T,k D D O,k D E K,k D M M,k E K D,k E M S,k E Q L,k A F A,k A B D,k D F G,k D F I,k D F J,k D F M,k B T B,k D E Q,k D D F,k E S O,k A E T,k B I O,k B I T,k B M S,k B R Q,k B S D,k A B I,k G G F,k E S F,k G T O,k F R F,k B I K,k G G L,k J B A,k J B I,k J B J,k G G B,k B R L,k D K Q,k G B A,k A K L,k F R L,k G I B,k G I F,k D K M,k M K E,k K F O,k L G A,k L J R,k J D B,k J Q L,k J Q Q,k F R K,k F O S,k F Q I,k D T Q,k J B Q,k J L A,k K F K,k B G L,k M K F,k E K J,k E K T,k L K J,k K E R]), ([N E L Q,P E G I,P D F O,P G I K,N A B D,P K M O,N F G I,N J M O,P J M Q,P E F J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k B E M,k D D K,k K E J,k B Q B,k B T D,k B J O,k E K I,k E K K,k E O I,k B E L,k G O R,k E M R,k B F B,k B T B,k E L E,k K F G,k B T L,k B O T,k F R F,k F Q I,k G K J,k K F A,k K E R,k J F J,k D J I,k L M S,k A L T,k E K T,k F J E,k D F Q,k L M E,k F T M,k K M D,k J L L])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P E G I,N F G I,P D F O,N A B D,P D F J,P L Q R,P K M O,P J M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B T D,k B J O,k E G L,k E K I,k E K R,k E O I,k E T D,k B T B,k E L A,k B E S,k F O O,k G K M,k D E Q,k B B D,k G L F,k L J Q,k L J R,k G K G,k L G A,k E K L,k K T F,k E A B,k B F B,k F R F,k A K L,k M K I,k F R L,k G D Q,k J B A,k J B E,k B M R,k D G B,k E M R,k I I M,k L O D,k J L S,k G K L]), ([P G L Q,P E I K,P K M O,P M O T,P B E G,P L Q R,N E I J,P D F O,P B D I],[k A A A,k A A B,k A A G,k A A M,k A A O,k B T D,k G F B,k D F B,k E O I,k L O D,k B T B,k D F D,k I K I,k I K L,k B O T,k J L S,k D I A,k J I G,k K L B,k G L M,k F D J,k L O A,k L J J]),
  ([N D E I,P B D I,P A F G,P D F O,P L Q R,P G I K,P D E G,P J M Q,P K M O,P M O T,P B E G,N E I J,N E G K,N J M O,N I K M],[k A A G,k A A M,k A A O,k A M S,k D J I,k E A K,k E A M,k E O I,k E S Q,k L O D,k E B F,k M K K,k J T L,k J T S,k F I E,k I A A,k L I Q,k L I T,k F F M,k J L S,k L K B,k I R O]), ([N E F O,P D F O,N D E F],[k A L F,k A L G]),
  ([P D E G,N E I K,P E F O,P K R S,P D F J,P K M O,P L Q R,P E G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A M G,k F Q A,k I K Q,k D F B,k E O I,k E T D,k A M F,k G F J,k D F D,k K G K,k D E Q,k B O T,k L I Q,k L J R,k K A M,k E A M,k E I Q,k F Q O,k F O O,k L L B,k L I L,k K I A,k K G A,k F R F,k F O S,k A L R,k B R L,k A T B]), ([P J M O,P D J K,N B L Q,N A B D,N K Q R,N D L Q],[k A A M,k A A O,k A A R,k E T D,k D E Q,k L M L,k J K T,k I R R,k D G F]),
  ([N G K Q,N K Q R,P D J K,N B L Q,P E F G,N A B D,N J M O,P J M Q,N E L Q,N F G M,N D E G],[k A A B,k A A M,k A A O,k E S J,k E S Q,k L G T,k L G S,k D L R,k E A A,k K F A,k E L E,k F L O,k G R I,k E Q I,k I R R]), ([P E I L,N E L Q,N A B D,N E K M,N G K M,P D F G,N D L Q,P J M Q,N F G M,N D E G,P D F O,P E F O,P M O T,P K M O,P L Q R,P I K Q,P D E I,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A J O,k A J S,k E A B,k A O F,k F I L,k I A B,k E O I,k L O D,k M D Q,k L L A,k L L I,k F F M,k L L B,k A B D,k L M S,k K I G,k J M F,k D I F,k F J E,k I R B,k M K Q,k K M E,k M K R,k J L O,k I S K,k I R M,k D L O,k D F Q,k J D F,k E L E,k B K I,k G R I,k E M M,k I R R]),
  ([P G K Q,N B D J,N A B D,N D I L,N G K M,N B I Q,P D G K,P D F G,N D L Q],[k A A B,k A A Q,k I Q L,k J K D,k D F Q,k D L O,k J B K,k G R I,k E L A]), ([N K Q R,N F J K,N F G M,N A B D,N G K M,N B I Q,P D F G,N D L Q,P D F O,P E J K,P E G K,P D E I,P L Q R,P I L Q,P K M O,P M O T],[k A A B,k A A G,k A A K,k A A M,k A A O,k E M M,k A J L,k L O A,k G I F,k E O I,k E T D,k L O D,k B I R,k L M J,k F R E,k K L K,k K L M,k K L O,k J L O,k J M F,k I L E,k M K T,k B S A,k L G T,k E L F,k D L R,k G R I]),
  ([N F G J,N B I L,P D G K,N A B D,N D I L],[k A A B,k A A L,k D D A,k E L B,k E L D,k J B K,k B R L,k D F Q,k I L D]), ([N E L Q,P A D E,N F L Q,N A B D,N D L Q,P D F O,N G K M,P D F G,P E J K,P D E I,P L Q R,P K M O,P M O T,P E F O,P E F J,N E K M,P J M Q,N D E G,P I K Q,N F G M],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k A D L,k A J O,k E A B,k M K S,k D E M,k L J K,k D F B,k E O I,k E T D,k M D Q,k B G T,k J Q A,k D E L,k D D S,k D F D,k K G O,k D E Q,k A B D,k K G S,k D A Q,k B O T,k F J T,k D I F,k K A M,k G F J,k D I Q,k F F J,k M L A,k G L D,k G L R,k J I A,k J J B,k M L B,k I L E,k G D T,k G R I,k L F G,k D L R]),
  ([P E L Q,N F G M,N D L Q,N F L Q,N A B D,P D F O,P E G K,P K M O,P M O T,P L Q R,P D E I,P B E I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A Q A,k B D T,k G O K,k G D Q,k G F S,k K L Q,k E T D,k A O K,k A L I,k L M R,k A I M,k A I Q,k A O E,k F R E,k D E Q,k B I B,k M F S,k K O J,k L M J,k A B D,k D F L,k D B L,k E O G,k L O A,k D I F,k L M S,k G L D,k G O O,k J G T,k J J A,k M L B,k G A S,k G D T,k G R I,k L F G,k D L R]), ([N A D E,P A F G,P F G J,P M O T,P K M O,P E K L,N D E F,N E K M],[k A A A,k A A K,k A A O,k L R J,k D J L,k L O D,k F R J,k I K S,k G F E,k L L B,k L M S,k G R Q,k F F I]),
  ([P A D E,N D L Q,P E F O,N A B D,N E K M,N G K M,P D F G,P L Q R,P J M Q,N F G M,N D E G,P D F O,P M O T,P K M O,P I K Q,P D E I,N E L Q,N F L Q,P E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k M K S,k M L D,k B T D,k D F B,k E O I,k E B D,k G O Q,k D F D,k B O T,k K A M,k K B D,k F M J,k I E F]), ([N I K M,N E K M,P M O T,P K M O,N D E F,P I K Q,N D I J,P L Q R,N D E G,N G K M,P D E I,P B E I,N D I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J L,k M K G,k E A B,k A T Q,k G O K,k B T R,k F Q J,k D F B,k E O I,k E T D,k A F A,k M J K,k A T R,k D F D,k D E Q,k A B D,k D F G,k D F J,k D F M,k D G J,k B O T,k A B I,k J D T,k J E A,k M K M,k G B B,k D K S,k K B G,k M L E,k M L G,k A D K,k D J D,k D J F,k D J L,k J Q R,k K F E,k F R J,k I K S,k D K F,k D L R,k L M S,k G F J,k M L F,k L O T,k E L A,k E L E,k L L I,k J K M,k L M L])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P D E I,N D E G,P L Q R,P K M O,P M O T,N G K M,P I K Q,N D E F,N D I K,P I R S,P B D I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J L,k M K G,k A F J,k A T G,k B T D,k G O K,k L J K,k F R D,k D F B,k E O I,k E T D,k A F A,k M J K,k G O Q,k D D S,k D F D,k D E Q,k K J A,k D F G,k D F J,k D F M,k D A Q,k B O T,k K T F,k M L I,k A J S,k M K M,k D Q M,k L J R,k L M G,k K B D,k K B G,k F Q L,k G A K,k G F J,k F R E,k J Q S,k J B J,k J E M,k I K R,k I K S,k K L Q,k B D J,k D G J,k E B D,k D J L,k G B B,k M L D]), ([N E I K,P B D I,P L Q R,P M O T,N G K M,P I K Q,N D E F,P K M O,P E G L],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k M F T,k M J L,k L J K,k E O I,k E T D,k L O D,k M J K,k D D S,k D E Q,k D F J,k D F M,k D A Q,k M K M,k K G K,k M K O,k D A L,k G A I,k D A K,k M L J,k E A M,k E A R,k L J R,k G L Q]),
  ([P K L S,P G J K,N I L Q,N D E G,P E F G,P F G I,P J M Q],[k A A A,k A A B,k G K T,k L L A,k D T T,k G I K,k L F B]), ([N F G J,N E L Q,P J M Q,N D E G,P E I K,P I K Q,P D E L,P M O T,P K M O,N I L Q,P E F G,P F G I],[k A A G,k A A K,k A A L,k A A M,k A A O,k G I I,k G L M,k E L B,k E S Q,k E T D,k L O D,k M L L,k L M S,k F R Q,k K M G,k L G D,k E A A,k K E T,k K F A,k L M L,k E L E]),
  ([N E L Q,N D E G,P E F G,P J M Q,P D F G,P E I K,P I K Q,P M O T,P K M O,N I L Q,P F G I,P D F O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k G L M,k F Q J,k D F B,k E O I,k D F D,k B O T,k J F J,k M L M,k G G B,k I T F,k E Q I,k K F F]), ([N D E G,P B D I,P D F G,N A B D,P D F O,P D F J,P L Q R,P E F G,P J M Q,P E I K,P I K Q,P M O T,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k G L L,k B T D,k D T Q,k G L M,k F Q J,k E O I,k E T D,k L O D,k B T B,k M K J,k E A S,k D E Q,k G L Q,k M L O,k F L G,k F R L,k G D Q,k A E G,k J A R,k J B A,k I I M,k L F F,k E M M,k J D T,k L F A,k D L R,k E L A,k G R I,k G S G,k I I O,k G L J,k J M F]),
  ([P B D I,N G K M,P K M O,P M O T,P I K Q,N D E F,P L Q R,P E G L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k M F T,k M J L,k M K G,k M L K,k B T D,k G L F,k D F B,k E O I,k E R I,k E T D,k A G F,k M J K,k B F Q,k F Q J,k G L L,k B T B,k D F D,k D E Q,k D F G,k D F J,k D F M,k F R F,k E A S,k B O T,k B T A,k M K M,k G L Q,k J I D,k J I M,k A I A,k G B B,k J K E,k J K F,k B B I,k D L T,k M L Q,k A F I,k A L J,k A M A,k A F G,k A Q G,k A S S,k E E K,k E E O,k B E G,k A E K,k B Q O,k L J Q,k F O S,k M K L]), ([N B D I,P I K Q,P D F G,P J M Q,P M O T,P K M O,P D F O,N A B D,P D F J,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k D G B,k D G E,k A F K,k A S K,k J B E,k G I F,k I T T,k A S L,k F R L,k A L J,k A L M,k A J S,k M K J,k M L O]),
  ([P E G L,P I K Q,P M O T,P K M O,N D E F,P L Q R],[k A A G,k A A M,k A A O,k A A R,k M F T,k M J L,k M K G,k G L F,k E T D,k M J K,k D E Q,k D F G,k D F J,k D F M,k L G A,k M L S,k M L R]), ([P I K Q,P M O T,P L Q R,P K M O,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k M F T,k M J L,k M K G,k M L T,k G O K,k D E M,k L J K,k D F B,k E O I,k E T D,k M J K,k J O Q,k D E L,k D D S,k D F D,k D E Q,k D F G,k D F J,k D F M,k G O M,k D A Q,k B O T,k M K M,k M L S,k J M I,k J T Q,k K B G,k K G B,k F M G,k G F B,k G I B,k L I O,k B S M,k I K D,k D F S,k G A B,k J J S,k D G I,k I I B,k G D D,k M K K,k J E R,k K D A,k F O R,k D J L,k E I R,k G O J,k K A M,k L J R,k I D O,k E A M]),
  ([P D E G,P M O T,P K M O,P L Q R,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J L,k M K G,k M M A,k B T D,k G O K,k A F I,k D F B,k E O I,k E T D,k E S A,k E S S,k M J K,k B T B,k D A A,k A F G,k D F D,k D E Q,k D A G,k D F I,k D F M,k D A R,k B O T,k M K M,k K A E,k B F Q,k F Q I,k F R F,k A L J,k A L R,k A M A,k A Q G,k E E K,k E E O,k E E S,k A S K,k B E G,k D L K,k L J M,k B Q O,k D G B,k F O S,k M K L]), ([P B D I,P M O T,P L S T,N I K Q,N D E I,N G J M,P D F G,P D F O,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L Q D,k B T D,k G A D,k D F B,k E O I,k E Q L,k B T B,k D F D,k J L R,k B O T,k J I G,k I I M,k G D Q,k J F J,k K F G,k F R Q,k E F R,k K M F,k L M M]),
  ([P M O T,P K M O,P L Q R,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k M F T,k M J L,k M K G,k M M A,k M M B,k B T D,k D F B,k E O I,k E T D,k M J K,k D T Q,k B T B,k D F D,k D E Q,k D F G,k D F I,k D F J,k D F M,k B O T,k G G F,k M K J,k M K M,k G F T,k K A E,k L E R,k L E T,k B F Q,k F Q I,k F R F,k L Q D,k G L I,k L M S,k M M D,k D G B,k G Q G,k J B E,k D L R,k F R L,k J B S,k K F G,k K F M,k E L R]), ([P E G J,N D E I,P D F G,P L Q R,N M O T,N I K Q,P J M Q,P K M O,P D F O,N A B D,P D F J,P E J K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k B F A,k B T D,k B E I,k E T D,k B T B,k M K J,k D E Q,k G L B,k G F T,k B Q R,k L E R,k L E T,k E Q B,k E Q K,k E L M,k L J M,k J B O,k J D R,k K F K,k J B E,k F R L]),
  ([N I K Q,N M O T,P J M Q,P L Q R,N A B D,P D F G,P K M O,P D F O,P D F J,P E F O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B T D,k D F B,k E O I,k E S Q,k E T D,k B T B,k D F D,k D E Q,k B O T,k J I G,k K A E,k B F Q,k F Q I,k F R F,k M M F,k A L T,k B E G,k A S K,k E A J,k E A K,k D G B,k L J M,k L K B,k A G T,k E M R,k G A T,k J J T]), ([N J M O,N A B D,P L Q R,P J M Q,P D F J,N M O T],[k A A B,k A A G,k A A Q,k D M L,k E M R,k A E T,k J K I,k G T O,k G B B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I L Q,P E F O,P L Q R,P D F O,N A B D,N M O T,N A B F,P J M O,P D F G,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k B T D,k F M J,k G F J,k G I F,k G L Q,k G O J,k D F B,k E O I,k E T D,k G O Q,k I M K,k J E D,k J R O,k E I R,k L E L,k D F D,k D E Q,k E B M,k D I F,k E L M,k B O T,k K B E,k L F I,k I K R,k I L K,k E B D,k E L A,k I L J,k J Q B,k D I B,k D Q R,k F D G,k I E E,k L I O,k J T Q]), ([P D E I,P D F G,N I L Q,N M O T,P J M O,P L Q R,P I K Q,P E I L,P D I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k B T F,k G F O,k A F K,k F Q M,k F Q O,k I I D,k I K B,k E T D,k G A D,k L L E,k L L I,k G B B,k G F B,k D E Q,k L K L,k L M L,k L F T,k D L E,k E I M,k E K I,k J D R,k J K A,k E L M,k L F F,k L G K,k L G O,k F O O,k F L E,k J K B,k D T T,k E L A,k K D K]),
  ([P K M O,P L Q R,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k M F T,k M J L,k M K G,k M M E,k D F B,k E O I,k E T D,k M J K,k E S R,k D F D,k D E Q,k A B D,k D F G,k D F J,k D F M,k D A Q,k B O T,k M M I,k M K M,k M M G,k M M J,k J I M,k K A M,k L J Q,k L J R,k M M K,k E K I,k M I E,k F R L,k J A R,k J B E,k L F F,k J D R,k E L M]), ([P E L Q,P L Q R,N D E F],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k B J I,k M F T,k M J L,k M K G,k M M L,k F L G,k G F S,k K L E,k K L Q,k E S Q,k B J G,k D D E,k E G F,k E M J,k E Q F,k E R T,k F R R,k E O J,k I B M,k I B T,k J B A,k I D B,k B T M,k D K J,k D M D,k D F J,k D O D,k D M J,k B T L,k E T S,k F A E,k K S M,k J A K,k E A S,k D M Q,k G L F,k G L Q,k J I E,k L F B,k I B A,k J A R,k D O K,k K Q I,k K T G,k J J L,k G G T,k E K T,k L L T,k L M E,k K O M,k J M R,k F A Q]),
  ([P A B D,P D F G,N B D F,N E L Q,N D E I,N K M O,P J M Q,P E F I,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k B T D,k G J D,k G O K,k E A S,k A A T,k D D E,k E S Q,k E G F,k E J S,k E M J,k E Q F,k E R T,k E S A,k B T B,k D O A,k G L Q,k A A S,k E L R,k F B O,k F A F,k M J O,k G G B,k B G E,k B T M,k D Q F,k E B F,k A D O,k F A K,k I D K,k E L E,k F A I,k B T L,k J E S,k F K B,k F M G,k K F A,k M J B,k K M J,k J T S,k J K F,k E T Q,k E L T,k D T Q,k E A A,k K F J,k K E R,k L G I,k I T R,k J K A,k D O D,k E K T,k K T G,k L M E,k K M D]), ([P D F G,N D E I,N D E F,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J L,k M K G,k M M L,k M M M,k B T D,k D F B,k E O I,k E S Q,k E S A,k A F A,k D D E,k E J S,k E M J,k E Q F,k B T B,k D F D,k E O J,k F R F,k M J O,k B R M,k G G B,k B O T,k K F G,k K S T,k A F O,k B R L,k D J I,k E A K,k D O A,k D Q L,k G B B,k M M O,k A B D,k D F J,k D F M,k D I E,k A K L,k I T R,k M K M,k J O O,k K F J,k E L T,k E O M,k J K F,k G D R,k L K B,k M K A,k F I B,k F I E,k J T K,k L I T]),
  ([N D E I,P L Q R,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k M F T,k M J L,k M K G,k M M L,k M M M,k M M Q,k B T D,k E A S,k E S Q,k E S A,k D D E,k E G F,k E M J,k E Q F,k A G B,k D F G,k D M O,k D M Q,k B T B,k E O J,k M J O,k F B O,k K S M,k B G E,k K F G,k F A K,k D Q F,k D O L,k F A I,k E A K,k I T S,k J F E,k K F J,k K M O,k M E I,k L K B]), ([N D F G,P E F L,P G J K,P D E I,N B D F],[k A A B,k A A K,k D F G,k D M Q,k F A B,k K O R,k B D D]),
  ([P A B D,P L Q R,N K M O,P D E I,N E L Q],[k A A B,k A A G,k A A K,k A A Q,k A A R,k F A B,k E G F,k E J S,k E S A,k B A B,k B I L,k B A A,k B I K,k M J M,k F A I,k F M J,k E B J,k K B A]), ([P L Q R,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A R,k M F T,k M J L,k M K G,k M M L,k M M M,k M M R,k B T D,k E S A,k A F A,k D T L,k D D E,k D M K,k E G F,k E J S,k E M J,k E Q F,k A F K,k M M T,k B T B,k F R F,k M M S,k D F J,k G T O,k F Q I,k E B F,k G G B,k A K L,k J B I,k J B J,k G B B,k E J L,k K A I,k D Q J,k E L E,k J Q A,k K E J,k G I B,k G A K,k J K O,k F Q O,k B K L,k D M D,k L F Q,k L F B,k D F Q,k L L I,k I A Q,k J O F,k F F M,k F O O,k I R A,k I T Q,k M K R,k K D M,k I R M,k E F L]),
  ([P F J K,P D F G,N L Q R,P D E I,P A D E,N F J O,P E F J,P B D F],[k A A B,k A A D,k A A M,k F T E,k J Q A,k E M T,k D K B,k F I K,k E O R,k L K G,k F J I,k E K J]), ([P D F G,P B D F,N L Q R,P D E I,P A D E,N F J O,P E F J],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k M O B,k B T D,k E T D,k E D Q,k E M J,k B T B,k I G A,k L M O,k G E K,k G F D,k I G E,k E L A,k L F L,k F S B,k G E T,k E K L,k L K R]),
  ([N E L Q,N A B D,N D E F,P D E I],[k A A B,k A A M,k A A O,k A A Q,k M O A,k E O I,k E R I,k E S Q,k E T D,k E B K,k K I J,k A L A,k A L D,k D J B,k M K M,k K I I,k D F M,k B O R,k D T O,k B D S,k L A M,k L A O,k D S L,k D T F,k M O D,k A R E,k K D T,k L I B,k L I D,k E B R,k E D B,k G I Q,k J R E,k E Q F,k K F L,k L M O]), ([P E F G,N E Q R,P F G L,N D F G,N I L M,N E I L,P K L Q,P F G K],[k A A A,k A A B,k A A M,k A A O,k K J R,k J Q S,k G I R,k E T D,k E R B,k E D B,k G O M,k L G Q]),
  ([P I Q R,P A D E,P K L Q,P B I Q,P D E I],[k A A A,k A A B,k A A G,k A A Q,k F I M,k G F D,k F F J,k K D Q,k G R M,k E B D]), ([N I Q R,P J L R,P D F I,P B D F,P F G O],[k A A A,k A A B,k A A M,k A A O,k B T D,k L K O,k E R I,k E T B,k L A A,k L L O,k F T B])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P F G O,P A D E,P K L Q,P E F K,P B D F,P D E I,P D F I,N F J L],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k D D D,k E R I,k G O O,k L A F,k L A K,k M O I,k F I M,k M O G,k K D G,k I Q J,k E E D]), ([P E F G,P F G L,P D E I,N L Q R,N D F G,N I L M,P K L Q,P F G K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k D D D,k L J O,k E T D,k G O O,k F Q L,k J Q S,k M O F,k E D B,k F R R,k L G T,k A O K,k K D B]),
  ([P K M O,N D F G,N D E F,P D E I,N A B D],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k A J Q,k M M L,k A K D,k D F G,k L J K,k A F K,k E R I,k E T D,k A L Q,k D D S,k A F J,k L M O,k D A Q,k D D D,k L J O,k D D B,k F Q L,k F S Q,k J R A,k K Q G,k B R A,k D T G,k E A E,k E B T,k B E Q,k L E M,k E B S,k M O K,k D I R,k D S I,k D S L,k G M J,k K Q B,k M O J,k E F E,k B M O,k F T F,k F K J,k F T G,k G B K,k K D G,k E D Q,k D G L,k A I R,k F I O,k G J R,k L L L,k D K S,k I F J,k K Q F,k D G A,k E Q K,k J L G,k L O B,k L O D,k F E D,k K M S]), ([N I L M,P F G R,P E F G,P M O T,P D E Q,N D F G,N L Q S,N E I L],[k A A K,k A A O,k E J O,k J Q S,k L O E,k E D B,k F R S,k L J G,k K M Q]),
  ([P K L Q,N D F G,P D E I,N D E F,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A J Q,k M O L,k G O L,k L J O,k E B Q,k D D T,k A F K,k E S Q,k A L Q,k E G F,k E J S,k E M J,k E Q F,k E R T,k F Q L,k A F J,k G A R,k J A O,k J J M,k K D Q,k G J R,k G K S,k G M J,k L F L,k J R L,k D G G,k F R R,k F R B,k E A A,k D S I,k J L B,k G B E,k G I S,k K J Q,k M O M,k D G O,k L I A,k E Q E,k D A M,k L L Q,k F D M,k B R K,k E R G,k E D B,k K I T]), ([P I L M,P F G L,P D E I,N E I M,N D E F,N D F G,P G J K,P F J K,N F I M],[k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k B G Q,k M O A,k A J Q,k B M F,k D A Q,k E S Q,k E S S,k D R F,k J Q A,k J Q B,k K O R,k K Q D,k D I T,k E A A,k D S I,k B S L,k L I B,k G I S,k E D B,k G B F,k K D D,k L I A,k D G O,k A I R,k F I O,k F E B,k L L Q,k K J S,k E R G]),
  ([P E F G,P D J K,N A B D,P E G L,N D F G,N I L M,P M O T,P F J K,P D E I,N K L Q,N L Q R,P G J K],[k A A B,k A A D,k A A M,k A A O,k A J R,k E Q R,k G I Q,k J A O,k E B Q,k E R R,k E S Q,k A J T,k A L Q,k D J Q,k E B R,k G I M,k A D I,k L I B,k B Q J,k G B F,k G I T,k K D D,k L K G,k A O K,k F I M,k F I K,k L G I,k J O T,k J Q A,k M O M,k E B S,k D G O,k J L B,k J R D,k F D F,k D G G,k I G J]), ([N D F G,N A B D,N D E F,P D E I],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k D F G,k A J Q,k M O A,k A K D,k M O L,k M O O,k E R I,k E S A,k E G F,k E M J,k E Q F,k E R T,k D E D,k E R J,k J A K,k J A O,k D E B,k F Q I,k F S L,k E J M,k D A F,k F Q R,k F S T,k M O Q,k M O R,k D S I,k D S L,k K O R,k K T Q,k L A M,k A R T,k F S Q,k F T J,k L K E,k L K S,k E S F]),
  ([N E F G,P D F G,N D E F],[k A J S,k A K A]), ([P E I L,N D I K,N A B D,P D F G,N G I K,P E L Q,N L Q R,P D E I],[k A A A,k A A K,k A A L,k A A M,k A A O,k A O F,k F Q L,k E S E,k E O I,k F R M,k E O R,k L K E,k L K I,k E S F,k E K M,k L K S,k F S A,k J L S,k D F M]),
  ([N K M O,P B G I,N A B D,N D E F,P D E I,P F G L],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k M O A,k M O E,k M O S,k B T D,k A F K,k E S Q,k E J S,k E M J,k E S A,k B T B,k F R F,k F Q I,k E J L,k G A G,k G E M,k M Q A,k J Q A,k A K L,k L O O,k D F J,k L I B,k F S G]), ([P G J O,P K M O,P D F G,N A B D,P E G L,P F G I,N D E G,P F G L,N E I L,N L Q R],[k A A A,k A A B,k A A I,k A A M,k A A O,k A J S,k B E Q,k J A L,k D R F,k J R M,k J R Q,k E O I,k E S Q,k E T D,k L E M,k A M B,k B F D,k B F E,k D J D,k D T T,k L I B,k L M O,k E A B,k A L T,k B I K,k B R L,k L E L,k F S G,k K D D,k D D D,k D F Q,k F I T,k G D A,k D F J,k D F M,k A I R,k F I O,k F T T,k D G S,k J D B,k L L L,k J L O,k E M R,k L O B,k L O D,k F E D,k K O B]),
  ([P G L Q,P K L Q,P K M O,N A B D,P F G J,N F G M,P F G L,P E F G,P D E I,P D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k G F L,k K D D,k F S G,k J J F,k B T D,k D D D,k L J O,k E O I,k E T D,k F R A,k F R B,k D F M,k F R R,k D D B,k F Q L,k L K O,k M K M,k K K L,k G G D,k E T B,k K G O,k K I D,k L L O,k F R I,k E Q J,k K I B,k L G M,k D J L,k L M A,k F R G,k D L R,k E L M,k F J G,k E B D,k G R I,k L O D,k G A R,k K O I,k J M F]), ([N D E G,P F G L,N A B D,P D E I,N I L M,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A L K,k M O A,k M O E,k M O S,k B T D,k A F K,k E O I,k E T D,k A J S,k J A B,k J A J,k B T B,k A G L,k M Q B,k L M O,k D D D,k G A E,k G E K,k G F D,k G O L,k G O O,k M Q A,k B D D,k J Q S,k B J T,k M Q D,k E A A,k G K S,k E L A,k I G E,k M Q E,k D F M,k B S G,k B S Q,k E R A,k L I D,k B S K,k E L J,k E R B,k D L R,k E Q T,k G O M,k G R I,k G R Q,k G T A,k J M I,k G A R,k I Q O,k J M F,k F F K,k L L M]),
  ([P K L Q,P D E G,N G L Q],[k A A A,k A A B,k A A K,k A A Q,k G F D,k L F S,k I G D,k E J D]), ([P F G L,N I L M,P D E I,N D E F,N A B D],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k M O A,k M O S,k M Q F,k B T D,k A F K,k E S Q,k E T D,k E S A,k J A B,k B T B,k A F J,k B B E,k F Q I,k F O T,k L I B,k M Q G,k L O O,k L M O,k E J L,k E M J,k M Q B,k L F Q,k A I I,k J O F])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P E F J,N E L M,P I K M,N A B D,P D F G,P E L Q,N L Q R,P D E I,P G L Q,P F J K],[k A A B,k A A K,k A A Q,k A A R,k J O O,k J Q A,k A F K,k E S A,k F O T,k G A G,k A L K,k M Q A,k G G Q]), ([N D E G,P B D F,P D F G,P F J O,P G J O,P Q R T,P D E I,N E G K,P G L R,P L R S,P I L R,P D J K],[k A A B,k A A G,k A A I,k A A M,k A A O,k A G A,k A L K,k D J E,k G F Q,k J A K,k E S Q,k F T Q,k D L J,k J R M,k G D B,k K L L,k E K R,k D G S,k F I R,k F S B,k F S D,k A B M,k L G I,k L J D,k F F J,k K T L,k I Q I]),
  ([P E G I,P Q R T,P D E I,P E F L,P L R S,P F J O,P D F G,P B D F,P F L Q,N A B D,P D J K,P G J O,P I L R,P D E G,P A D E],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k G F Q,k F G T,k F I A,k G Q S,k I F D,k E S Q,k J R K,k F F G,k L G I,k I L E,k F F J,k D G G,k I Q I,k I Q K,k I Q Q,k K T L,k J L J,k D G O,k L J D,k K L I,k F D O]), ([N K L Q,N I L M,N A B D,P D E I,N D E F],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k A K D,k M O A,k M O E,k M O S,k M Q I,k D F B,k E R R,k E S Q,k E T D,k E S A,k D E D,k E O B,k E R J,k E S T,k E L L,k D F D,k L M O,k D E B,k E T B,k B K T,k F Q I,k D B S,k E G F,k E J S,k E M J,k E L I,k E J L,k E J M,k J A I,k F R F,k D A F,k F Q R,k B G O,k M Q J,k A K L,k D I T,k D T F,k L O O,k A Q K,k D F J,k K T J,k L A O,k D F Q,k F T A,k B L M,k L K G,k F I K,k F S Q,k J R D,k K T S,k M Q K,k A F G,k M Q L,k E I R,k J T G,k G E R,k L J A,k D I L,k F S K,k F F A,k K T L,k I K J,k F F D,k D G G,k I Q D,k I Q E,k I Q G,k L A B,k J L J,k D G O,k L J I,k K L A,k F D J]),
  ([N E F J,P B D F,P D F G,P G I L,P E F I,N F I L,P K L Q,N D E F],[k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k F S A,k D T B,k D T F,k I T E,k E S Q,k D L K,k K R T,k E L A,k K T S,k F L R,k F S K,k L I I,k L J A,k E T B]), ([P B D F,P G I Q,P G I L,N D E F,P D E I,P D F G,N E G L,N F I L,P K L Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k A K G,k A G A,k B T D,k L J O,k E T D,k M Q O,k B T B,k F T O,k G J R,k E D Q,k E M J,k I G A,k G E K,k G E T,k E E O,k L K R]),
  ([P I Q R,P G I Q,P D E I,P K L Q],[k A A B,k A A D,k A A G,k A A K,k A A Q,k G E T,k G F R,k I F T,k K D Q,k E B D]), ([P D E G,N I L M,N D E F,N A B D,P D E I],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A J Q,k M O A,k A K G,k M Q I,k M Q M,k E O I,k E T D,k E L L,k G F D,k G O L,k L J O,k F O T,k I G D,k F Q L,k E J D,k E J O,k J Q T,k L F L,k B M E,k F O Q,k M Q R,k D T J,k E I M,k E I R,k L K O,k B D D,k L K Q,k E T B,k M Q Q,k D F J,k D F M,k G G J,k M K M,k B M S,k K G O,k K G S,k E M R,k G E R,k L J A,k I Q B,k L O E,k D I L,k F F E]),
  ([P G J O,P E G K,P D E Q,P K M O,P L M O,P D F O,N F J M,P K L Q,N G Q R,N A B D,N D E G,N D I L,P J O S,N K L S,N E I L],[k A A I,k A A K,k A A M,k A A O,k D E E,k L I M,k J E K,k J R M,k A F R,k E O I,k E T D,k G D A,k D F Q,k D T T,k A F Q,k D G S,k F T T,k L I J,k J L O,k E M R,k L O B,k L O D,k F E D,k K O B]), ([P G I Q,P L R S,P K L Q,N A B D,P A F G,N F G L,N D E G,P L M O,N E I L,P B D I,N F G M,P F G I,N D E F,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k B K B,k B K G,k F L M,k F S B,k J J E,k B T D,k D F F,k E O I,k E T D,k F L R,k L L K,k D F J,k D F M,k L L O,k D F E,k G G J,k M K M,k B M S,k B O B,k E M J,k K G O,k E O A,k L E M,k G A M,k E A B,k M Q T,k E A A,k G K S,k E L A,k B K K,k G R I,k L G M,k G A R,k E L M,k J M F,k L O D,k L L M]),
  ([N I Q R,P K L Q,N A B D,P L M O,P A F G,P D F G,N F G M,N F G L,N D E G,N E I L,P B D I,P F G I,N D E F],[k A A A,k A A B,k A A M,k A A O,k A A Q,k G A D,k G F D,k G O L,k L K O,k E O I,k E T D,k E T B,k M R A,k L F L,k L G K,k E L A,k E Q F,k E L M,k G R I,k G S A,k I G E,k L O D,k L O E,k G A R,k D F M,k J M E,k J M F,k F K A,k L L M]), ([N I L M,N A B D,P D E I,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M O S,k M Q I,k M Q M,k M Q S,k A F K,k E O I,k E T D,k M O T,k D D D,k G F D,k L J O,k A L Q,k G O O,k F Q L,k D L I,k E J O,k J Q S,k J R A,k B R A,k D L Q,k D R J,k E A E,k B E Q,k E K Q,k M R B,k F L E,k F L L,k G A Q,k K D Q,k L F L,k A T T,k E J S,k E L A,k J E L,k L E M,k G R Q,k I G E,k D G I,k E A B,k F F J,k D F M,k K D L,k I Q O,k E L G,k J M I,k I Q R,k G O M,k L G T,k L O G,k E L M]),
  ([P K L Q,P D F G,P B D F,N E F J,P E F I,N F I L,N D E F,P G J K],[k A A B,k A A I,k M Q O,k L F L,k E K R,k F S B]), ([P G I L,P B D F,P F L Q,P E F L,P F J O,P D F G,P D E I,P L R S,P I L R,P I L M,P B D G],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k G E R,k G G S,k L J A,k D A Q,k E S Q,k E S S,k D I L,k A L K,k F S K,k F Q E,k K T L,k K B S,k F F D,k E E G,k I Q E]),
  ([N A B D,P D E I,N D E F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k A K D,k A K G,k M O A,k M O S,k M R D,k L J K,k A F K,k E S Q,k E S S,k D A Q,k F Q K,k G A J,k G G G,k D D S,k E G F,k E M J,k E Q F,k J A I,k J B J,k J Q A,k J B K,k D F J,k D I T,k D T F,k L O O,k D F Q,k M R E,k K T S,k L A O,k L I B,k D E D,k E S T,k F S G,k E T B,k E L K,k D B K,k M R F,k D B J,k B R E,k E I S,k E K R,k F I Q,k B R D,k M Q L,k F S B,k E A F,k L G I,k K D O,k B I J]), ([P K L Q,P A B D,N E I Q],[k A A A,k A A B,k A A K,k A A Q,k F M I,k K D Q,k G S Q,k E B D])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D E I,N D E F],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k A K G,k M O A,k M R G,k E S Q,k E T D,k F A B,k F A D,k F A E,k G R G,k E J Q,k M R I,k K D F,k D E D,k L M O,k E T B,k E M J,k E Q F,k J Q A,k K O R,k D T F,k D S I,k K T S,k J R J,k F M F,k B K Q,k B R E,k E I S,k L I B,k B R D,k E T M,k K D D,k E A F,k K T J,k K L L]), ([P G L R,P F J O,P Q R T,P L R S,P G J O,P D F G,P E G I,P E I L,P A B D,N L Q R,N F I J,P E G L],[k A A I,k A A K,k A A M,k A A O,k F K S,k K I K,k K O D,k E R R,k E S Q,k L O I,k G Q E,k B G S,k F A O,k D B S,k D O A,k J J J,k B L M,k L K G,k J J I,k K T S,k F L D,k G K Q,k B R E,k E E T,k E K R,k B R D,k G R B,k J J E,k D O Q,k L G I,k J M S,k K O L,k F A Q]),
  ([P F J O,P A B D,P E F G,N L Q R,P G J O,P E I L,P E G I,P E F I,N K L Q,P D F G,P E G L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k B D A,k D E D,k E R J,k E S T,k G J D,k E S Q,k E T D,k E T B,k K T O,k L A O,k L I B,k L M O,k M R K,k B E A,k E R T,k K T J,k B D S,k A R D,k G G E,k J J F,k F A J,k A R B,k E T A,k A F R,k F A O,k F B J,k F B R,k F B S,k K O F,k D O K,k L G G,k J B B,k J A R,k E K O,k K T G,k J O D,k D A K,k L M E,k E S F,k E K T,k D D F,k J M M,k B T O]), ([P A B D,P G J O,N L Q R,P D F G,P E F G,P E G I,P E I L,P E F I,N K L Q,P E G L],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k M R L,k E S Q,k E T D,k L I B,k L M O,k B F K,k E M J,k B F J,k F A J,k J B A,k D O D,k F A R,k G Q E,k E K J,k E K R,k L K G,k F K O]),
  ([P B D F,P G I L,P E I L,P L R S,P D F G,P E G I,N A B D,N L Q R,N F J O,N K M O,P G K L],[k A A B,k A A D,k A A L,k A A M,k A A Q,k A A R,k A G A,k F S A,k F S F,k E M T,k E S E,k E G F,k E M J,k E S A,k E K J,k E L I,k F T E,k L K G,k A S G,k D K B,k F T O,k G B Q,k A S F,k G O T,k D G G,k F D L,k I G J,k I I O,k I G K,k F D T,k K J M,k K J O,k L J T,k E E Q,k G K K]), ([P G I L,P E F J,P G J O,P E F G,N A B D,N L Q R,N K L Q,N D E G,N D E I,N F J O,P D F G],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k D E D,k E Q R,k B K O,k D T Q,k E A S,k E M T,k E S E,k E O I,k E R R,k E T D,k E S A,k E T B,k B K R,k B E S,k L I B,k L M O,k B F K,k E J S,k E M J,k M R O,k B F J,k F R F,k A B D,k D F J,k D F M,k D I E,k I T Q,k I T R,k J B A,k A Q B,k F R M,k F R O,k E T A,k K J E,k K J J,k K J L,k K J O,k F R S,k E S F,k B Q J,k A L T,k D A B,k K O B,k L K G,k D F Q,k J L O,k G D S,k G A A,k E K T,k L G R,k K J I,k L M Q,k E R Q]),
  ([N F J O,P G J O,P D F G,N K L Q,N D E G,N D E F],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A J S,k D T F,k M O A,k M R J,k D T Q,k E M T,k E T D,k D E D,k E A S,k B A I,k L M O,k E T B,k B E O,k E M J,k M R M,k M R Q,k E K R,k L G G,k B I G,k F L D,k B I F,k G R D,k F R O,k D K B,k J B A]), ([N G I L,N A B D,P L R S,P F J K,P D F G,P E I L,P G J O],[k A A B,k A A K,k A A M,k A A O,k K O O,k E S Q,k L G G,k B I G,k G D L,k B I F,k I F E,k F R O,k D F J,k J B A]),
  ([P D F J,P F J O,P L R S,N D E J,P F J K],[k A A B,k A A K,k A A M,k A A O,k A K L,k J B A,k E S Q,k F R O,k K J G]), ([P G J O,N D E G,N K L Q,P D F G,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A J S,k M O A,k M R J,k M R R,k D T Q,k E S Q,k E T D,k D E D,k E A S,k B O B,k B A I,k L I B,k L M O,k E T B,k B E O,k G J D,k E G F,k E J S,k M R L,k F R F,k M R S,k M R T,k G K Q,k A R K,k D F J,k K T S,k D G B,k F S A,k F S G,k E K J,k K T G,k K T J,k L K G,k B E T,k G D B,k K O D,k F S Q,k G J M,k B F L,k D J S,k E T A,k G O T,k F D T,k F E D,k I I O,k I O M,k D G G,k J M B]),
  ([N D F J,P E G I,P D F G,N L Q R,P L R S,P E I L,N F J O,N K M O,P G K L,N B E G,N A E G],[k A A I,k D K B,k D O D,k G O T,k G Q E,k M R O,k E K R,k E O R,k I F E,k F D L]), ([P F G I,P D I K,N K M O,P A F G,N A B D,P D F G],[k A A A,k A A B,k A A Q,k A A R,k G Q G,k B T D,k E S A,k B T B,k G A G,k F L I,k E O M]),
  ([N A B D,P E G I,P A F G,P D F G,P K R S,P E I K,N K L Q,P M R S,P D E L,N D E F,N B D F],[k A A D,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k M O A,k D F M,k E S E,k E O I,k E S Q,k E T D,k E S A,k D E D,k M K M,k J M L,k L M O,k E T B,k K I J,k A O T,k F R O,k F R M,k K J O,k E T A,k L M Q,k F R S,k K O E,k J L S,k M S D,k E K J,k E K M,k L J T,k G K K]), ([N D E G,P D F G,N K L Q,N D E F],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k M O A,k M R J,k M S A,k D T Q,k E T D,k E S A,k D E D,k E K F,k E Q R,k E A S,k E A A,k L O O,k L M O,k E T B,k D D E,k E M J,k E Q F,k F K R,k G B T,k G G B,k B K S,k D L M,k E L E,k B K Q,k M S B,k F T E,k I T R,k J B A,k F R O,k K J E,k K J K,k E S F,k E S O,k M S E,k F A I,k F A J,k F A K,k E B J,k K F J,k L O L]),
  ([P A B D,P F J O,P I L Q,P E F I,P E I L,P L R S,P D E G],[k A A K,k A A M,k A A O,k E T R,k E T S,k E S Q,k K B Q,k K L D,k K T S]), ([N A B G,P I L Q,P E F I,P F J O,N E F J,P L R S,P G I L,P A E G],[k A A D,k A A M,k A A O,k A B K,k D I L,k E S Q,k D G O,k G E R,k G B I,k K T S])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P F I L,P I J R,P E F I,P M O T,P D J O,N F I K,N K L Q,N E G R,P D E G,P I L Q,P B D F],[k A A K,k A A M,k A A O,k A A Q,k G J M,k K B Q,k F S Q,k E S Q,k E T A,k A M O,k E D J,k J L E,k F R S,k K M R,k D A K,k L M E,k E S F,k E D M,k D D F,k K I R,k B T O]), ([P D F G,N K L Q,N D E F],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M O A,k M R J,k M S F,k E S Q,k E T D,k D E D,k E R J,k E S T,k E A S,k A L J,k A L O,k L M O,k E T B,k E E L,k E E M,k E E T,k I T J,k I T K,k D L A,k E G F,k E J S,k E M J,k E R T,k L K G,k B E G,k B J M,k J A I,k F R F,k B R I,k D J I,k D S M,k B R F,k F I D,k B B E,k J O M,k J O O,k A K L,k D T F,k K T J,k M S G,k M S I,k B S S,k D F J,k F F A,k B S R,k I K J,k F I G,k D G G,k M S J,k E D K,k K T S,k K L D,k L J A,k F I I,k F I F,k L J I,k K G G,k L A B,k F F D,k I Q D]),
  ([N F I L,P F J O,N K L Q,N D E F,N A B D],[k A A B,k A A I,k A A M,k A A O,k A A Q,k M O A,k M R J,k M S K,k D R O,k E D K,k E S Q,k E T D,k D E D,k E A S,k D F G,k K T S,k L M O,k E T B,k A G D,k B I G,k E G F,k E Q F,k G D L,k K O F,k G A M,k B I F,k J A O,k K O R,k J B K,k D J Q,k D S I,k E B R,k D F Q,k G Q I,k G J A,k L I B,k F D T,k G I T,k I I O,k E T A,k D G G,k F E D,k J L Q,k I O K]), ([P I L R,P F I L,P G J K,P E F L,P L R S,P E G I,P E I L,N A B D],[k A A B,k A A I,k B M M,k G G I,k G J O,k G K Q,k B M L,k D F I,k E E T,k G B M,k F T K,k I F A,k J B F,k D F Q]),
  ([N D G J,P D G I,N D E I,P F I J,P F L Q,P E F L,P L R S,N E F I,N G J O,N A B D],[k A A A,k A A B,k D K G,k D O M,k E F K,k G Q Q,k I F A,k F K K,k F D B,k L B F,k G Q J,k E A K,k G D E]), ([N G I L,N E F I,P E L Q,N A B D,N D E F,P F L Q,N K L Q,N I L R],[k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k A K G,k D I S,k D S M,k D S R,k M M M,k M S K,k E F B,k E J A,k E O T,k E R I,k E S Q,k E T D,k E S A,k E Q R,k D F G,k B A I,k L G G,k L M O,k B Q M,k E G F,k E Q F,k E O M,k J A I,k L G E,k B L R,k M S O,k E S F,k F T I,k F T S,k I T O,k J B D,k D G A,k G B L,k F J B,k I O G,k J L G,k D G L,k E T A,k K M S,k F E D]),
  ([N B D G,P F I J,N K L Q,P F J O,N D E F,P G I L,P I L Q,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k A A R,k M O A,k M S K,k D F O,k D F Q,k D G A,k G J D,k B J M,k E R I,k E T D,k E S A,k D F G,k G G R,k J J K,k J J R,k D I S,k B K M,k L M O,k E T A,k F T L,k D D E,k E Q F,k F J G,k L B M,k E O J,k I T O,k E S F,k L B O,k K M S,k E S O,k J L G,k L M Q,k F T I,k L A I]), ([N E F I,P F J O,P I L Q,N K L Q,N A B D,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k A K G,k D S M,k D S Q,k D S T,k M O A,k M S K,k E S Q,k E T D,k E A S,k G M S,k B M J,k A J Q,k E B Q,k L M O,k B I D,k E T B,k D T Q,k B A M,k E G F,k E Q F,k B I A,k J A I,k M S M,k M S Q,k M S R,k F T O,k F T S,k E E L,k A S K,k L B F,k L B Q,k D G B,k B E D,k G B M,k B E B,k B E E,k D G L,k F D T,k F E B,k I I O,k I O M,k D G G,k J M B]),
  ([N B E Q,N I L R,N A B D,P D J K,P I L Q,P B D I,P E L Q],[k A A B,k A A M,k A A O,k I O M,k A I S,k E S Q,k I I O,k J M B,k D G G]), ([P G I L,P B D G,N K L Q,N L Q S,N A B D,P B E Q,P I L Q,N B E F,N D E F,P I J O],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k A A R,k E T A,k F T O,k M O A,k M R G,k M S K,k E S E,k E R R,k E S Q,k E T D,k E S A,k A S L,k D E D,k E A S,k A J Q,k A Q F,k E B Q,k L M O,k E T B,k D T Q,k G I J,k D D E,k D S G,k E G F,k D G L,k D Q J,k E F J,k I I A,k F D L,k F E B,k F E D,k K K E,k K M T,k A S T,k L B B,k L B D,k L B F,k E S O,k A T D,k D Q L,k L M Q,k D G G,k L J T,k I G K,k G J I,k K K I,k E D G]),
  ([P B D G,P F J O,P I L Q,N A B D,N K L Q,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k A A R,k M O A,k M R G,k M S K,k M S L,k M S S,k B O B,k E S E,k E S Q,k E T D,k E S A,k D E D,k E Q R,k E A S,k A G B,k G B I,k G J D,k G J M,k K E E,k L M O,k E T B,k F S Q,k F T E,k E G F,k E Q F,k G J O,k E D E,k A R K,k F T S,k D G B,k M S T,k M T A,k B Q M,k L G G,k E O M,k A T E,k E B R,k G J I,k A T D,k G I Q,k E D G,k D G G,k D G L,k F D L,k F E B,k I G K,k K K I]), ([P F J O,N A B D,N K L Q,P I L Q,N D E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k M O A,k M S K,k M S L,k M S S,k M T B,k D F B,k E S Q,k E T D,k E S A,k D E D,k D F G,k G J D,k G J M,k D F Q,k E S D,k L M O,k E T B,k F S Q,k E Q F,k E D E,k J A A,k J B D,k G J I,k G J J,k F R O,k L J T,k D A B,k L M Q,k E D M,k E R Q,k K J B]),
  ([N B D G,P B D F,N K L Q,P E F K,P F J M,P E F J,P G J K,N B E F,P E L Q,P A D E,P L R S,N D F O,N D E G,N D F J,N D E J,N A B D],[k A A B,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k D F Q,k D G A,k E D R,k E R I,k E S Q,k E S A,k A Q O,k J B D,k A R G,k G I Q,k F J B,k F J D,k I O G,k D G L,k E T A,k K J E,k K J F,k K J G,k F E D,k E S F,k E S O,k D K B,k K M S,k L M Q,k J L G,k L A I,k F J O]), ([P I J O,N I K O,P I L Q,N I L R,N D E F,N K L Q,N A B D,N L Q S,N K M R],[k A A B,k A A D,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k D B A,k M R J,k M S K,k M T D,k E R O,k E S Q,k E T D,k E J T,k E M K,k E Q G,k E S A,k E B B,k A J Q,k D F G,k E B Q,k B L L,k B O A,k D T F,k L J T,k L M K,k F R F,k B I A,k F T E,k D S S,k D T I,k F K I,k G B J,k G L T,k A S G,k D K B,k E D S,k G J I,k E E Q,k A D E,k E D G,k M T E,k F J L,k F T O,k K O R,k L G G,k E B R]),
  ([N I J O,N G I O,P B D F,P G J K,N D F G,N B E F,P B D G,P I L Q],[k A A A,k A A B,k A A D,k B Q J,k E E L,k E B R,k I F A,k K O R,k G J D,k F S Q,k E D E]), ([N E Q S,N L Q S,N D E F,N K L Q,N A B D,P I L Q],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k M O A,k M R J,k M S K,k M T D,k B J K,k E S E,k E R R,k E S Q,k E T D,k D E D,k E A S,k A J Q,k D F G,k B O A,k D T F,k L M O,k E T B,k B I D,k D T Q,k D T I,k D D E,k E G F,k E J S,k E M J,k E Q F,k K O F,k B I A,k K K E,k F R F,k F K I,k F T E,k G B J,k A S G,k D K B,k E D S,k A S F,k A D E,k K K A,k D G G,k M T E,k E S O,k I I O,k M T G,k L M Q,k A I S,k M T F,k M T A,k K K I,k L G G,k I G K,k E B R,k F D L,k G I Q,k D G L])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N A B E,P A D F,P E I L,P L R S,N D F G,P I L Q,P G J K,N B E F],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A B J,k D G L,k D G M,k E B Q,k E S Q,k G I Q,k G J D,k G I J,k E B R,k D I I,k L G G,k G D L,k G E E,k G Q I,k E D K]), ([N A B D,P I L Q,N K L Q,N D E F],[k A A B,k A A I,k A A M,k A A O,k A A Q,k M O A,k M R G,k M S K,k M T D,k E T D,k D E D,k E A S,k D F G,k D T F,k L M O,k E T B,k B I D,k E G F,k E M J,k E Q F,k B I A,k F T E,k G B J,k A S G,k D K B,k A S F,k M T J,k D G G,k I I O,k A I S,k F D S,k E T A,k M T I,k F E D]),
  ([N F G J,P B D F,P A B D,P L R S,P I L Q,N D E F,N D F G],[k A A D,k A A I,k A A M,k A A O,k D S I,k M R J,k E B R,k B J M,k E B Q,k E S Q,k E A S,k D S M,k G I J,k L G G,k F L D,k G J O,k G R A,k E D K]), ([P G J O,N G I L,P A B D,P F I L,P E F Q,P Q R T,P L R S,P F G J],[k A A G,k A A I,k A A K,k A A M,k A A O,k E S Q,k L B K,k L G G,k F K L,k K O K,k G J O,k F A Q,k G Q M,k J O A,k D Q B]),
  ([N G I L,P F I L,P I L Q,N B E F,P A B D,N E F G,N D G J,P E F Q,P Q R T,P L R S,P F G J],[k A A I,k M T M,k E E T,k D O M,k G Q B,k I F A,k F K F]), ([N G J O,P Q S T,P E F Q,N D E F,P I L Q,P F I L,P B D F,P G J K,N D F G,N B E F,P A B D,N E F G],[k A A B,k A A D,k A A M,k A A O,k B M K,k E B R,k B Q I,k E Q O,k B M J,k G M K,k L O K,k F B E,k E T B,k J B F,k D O M,k G Q B,k M T G,k F K F,k F K K,k D Q L,k L B F]),
  ([P B D F,N B E F,N D E F,P I L Q,N K L Q],[k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k M F T,k M R J,k M S K,k M T K,k E S Q,k E T D,k D E D,k E S T,k E A S,k A J Q,k L M O,k E T B,k B I D,k D T Q,k D S G,k E Q F,k M T L,k B I A,k I I A,k G I Q,k K O R,k F A J,k B D R,k J B D,k M T O,k G K O,k E T A,k M T Q,k L B D,k L B K,k F K K,k F B F,k G Q B,k J J R,k D O K]), ([N B D F,P A B D,P E F Q,P Q R T,N L Q R,N D G J,P B J K,N D F G],[k A A B,k A A K,k A A L,k A A M,k A A O,k A G B,k D M Q,k I G T,k E F F,k E S Q,k D O M,k G M K,k L B D,k L B K,k E T B,k K O K,k J M Q,k F A Q]),
  ([P I L Q,N K L Q,N D E F],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k M O A,k M R J,k M S K,k M T K,k E T D,k D E D,k E S T,k E A S,k A A T,k L M O,k E T B,k B I D,k D S G,k E G F,k E Q F,k B I A,k J A I,k F A J,k B D R,k J B D,k M T S,k M T L,k M T R,k K O R,k F D B,k B M K,k B M J]), ([P A B D,N G J O,P G J K,P D G I,P G I L,P E L Q],[k A A B,k A A K,k F B G,k F A J,k D O M,k J B D]),
  ([N D G J,P F G O,N I L Q,P K R S,P D G I,N K M O,P F L Q,P E F L,P G I L,N B E I,N G J O],[k A A A,k A A B,k A A M,k A A O,k A A Q,k A A R,k B E A,k D K G,k D O M,k B T D,k E R I,k E S A,k B D S,k G Q J,k I I L,k B T B,k F D B,k F D S,k F J R,k I F A,k L K S,k E O M,k K T Q,k G J I]), ([N K L Q,N D E F],[k A A A,k A A B,k A A D,k A A L,k A A M,k A A O,k A A Q,k A A R,k M O A,k M R J,k M S K,k M T T,k E R I,k E S Q,k E T D,k E S A,k E O R,k L K E,k L K G,k L M O,k E S F,k B Q K,k E A K,k E E L,k D D E,k E Q F,k B Q J,k G D E,k J O L,k E O J,k E B R,k L K F,k G I Q,k E S O,k D I R,k D S L,k L A M,k B E A,k O A B,k B D S,k F T S,k I T O,k J B D,k O A A,k A Q B,k F J B,k D F G,k D G A,k E R M,k L M Q,k F J G,k L A I,k K M S,k F T I,k J L G]),
  ([P I Q R,P B D F,P K L Q,P E I Q,P E F I],[k A A A,k A A B,k A A G,k A A Q,k G L G,k G D O,k G J Q,k I F L,k K S D,k E D Q]), ([N A B D,P D G J,P K L Q,N D E I,P E F I],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A Q,k B T D,k G I A,k G I D,k G L G,k G O L,k L J O,k E A S,k L J K,k E R I,k E T D,k B T B,k B R Q,k E L A,k E Q F,k D G B,k E A J,k B I D,k G J E,k I T F,k D D S,k G A E,k D F G,k O A E,k L K Q,k L K R,k E Q K,k E A M,k E D F,k L O D,k L O E,k G D F,k D I A,k I F L,k I F M,k E D Q,k D G A,k K S D,k J L T,k I O I,k K O E,k F E D]),
  ([P B D F,P A B D,P K L Q,P K M O,P E I Q,P E F I],[k A A A,k A A B,k A A M,k A A O,k A A Q,k O A E,k B T D,k F M I,k E T D,k B T B,k G S R,k L K R,k G J E,k E D Q,k E D F,k K S D,k F B A]), ([P E I K,N G J M,P K M O,P I J M,P I K R,P A B D,P K L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k B G M,k B T D,k G L G,k E T D,k B T B,k F L B,k G S E,k D Q E,k J J M,k F A M,k F A O,k B I I,k K O E,k L K Q,k L O D,k E Q K])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P D G J,P K L Q,N D E I,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k O A F,k B T D,k G I A,k G L G,k L J O,k E A S,k E R I,k E T D,k A A T,k M R I,k B T B,k B R Q,k E L A,k E Q F,k E A J,k F D L,k G J E,k I T F,k O A G,k D M T,k K T Q,k O A I,k D R E,k L K R,k F L E,k K O G,k G S E,k F A O,k D Q E,k J J M]), ([P I Q R,P E G Q,N E I J,P G I Q,P E I Q],[k A A D,k A A G,k A A K,k G K R,k L J B,k D T Q,k F Q E]),
  ([P A B D,N I K M,P L R S,P E I L,P K L Q,N F G J,N E G J,N A E I,P K M O,P E F I,P E G Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k M R I,k B T D,k G L G,k L J O,k E T R,k E S Q,k O A G,k B T B,k G S E,k D T Q,k E A A,k D M Q,k D Q E,k G K I,k J J M,k E K L,k F A O,k G G A,k K O F,k L G G]), ([N B D F,P E I K,P K M O,P K L Q,N J M O,N K L R,N I K M,N A B D],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A Q,k D F J,k D F M,k B T D,k G I D,k G L G,k G O L,k L J K,k E O I,k G G J,k B T B,k D G B,k D D S,k J M I,k B M S,k G D F,k G A E,k E M R,k D I A,k A T Q,k J L S,k L O D,k L O E,k A T M,k K O E,k D G I,k F E D,k I O O]),
  ([P K M O,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k M R J,k O A D,k B T D,k E T D,k D B T,k E A S,k G I D,k G L G,k G M R,k L J O,k B T B,k A M Q,k E A J,k D S M,k B I D,k E B D,k G J E,k O A J,k K B T,k E F E,k E F G,k G K S,k G M J,k L F L,k B R L,k D S I,k O A K,k G I R,k L K O,k L K Q,k L K R,k E T B,k E A M,k E D F,k F L B,k G D F,k O A L,k O A M,k F S Q,k I F L,k E D Q,k G J R,k K R T,k M R E,k G J B,k E B S,k L I K]), ([P E I K,P B D F,P F J O,P I M Q,P D E Q,P F I Q,N F I K,P I K M],[k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k B B R,k A F R,k F R R,k E S E,k E S Q,k E S A,k B B T,k A F Q,k K K G,k K K I,k K K B,k K T R,k G D I,k D D G,k E S B,k E D G,k B B J,k E S F,k F S T,k F T B,k D I A,k K O E,k K T T,k F E D,k L M B]),
  ([P D F I,N Q S T,P B D F,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k M R J,k O A D,k O A O,k E S Q,k D B T,k E A S,k G L G,k G O L,k L J O,k L J S,k E G F,k E M J,k E R T,k D J I,k F S Q,k F S T,k J J M,k G J R,k K S D,k L O E,k F J F,k D T F,k F T B,k E M D,k K T T,k K K J,k L M B,k E S G]), ([N Q S T,P B D F,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A Q,k A A R,k M R J,k O A D,k O A O,k O A R,k B T D,k E S Q,k E S S,k G L G,k G M R,k G O L,k E G F,k E R T,k E D K,k B T B,k D J I,k E A K,k D S M,k J J M,k L O E,k G J E,k G J L,k F J F,k D A O,k E D I,k L K D,k E D M,k L O F,k K J T,k E S B,k D A I]),
  ([N A B D,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k M R G,k O A D,k O A O,k B T D,k E S Q,k E A S,k G I D,k G L G,k G M R,k L J O,k L J S,k E G F,k E J S,k E M J,k E R T,k B T B,k D G B,k D J I,k E A L,k D S M,k G A R,k J J M,k G G J,k G J R,k K S D,k G A E,k G J E,k D G G,k F J F,k D F J,k D T F,k E G A,k K K K,k O A S,k O A Q,k E T B,k F J G,k E A Q,k K O F,k K T S,k F S Q,k J L E,k K M R,k D A K,k L M E,k E S F,k E D M,k D D F,k K J T,k B T O]), ([N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k M R J,k O A D,k O A O,k O A T,k B T D,k E S Q,k E A S,k G L G,k L J O,k D S G,k E G F,k E J S,k E M J,k E Q F,k E R T,k A A T,k B T B,k E A L,k I O F,k I O Q,k J J M,k K B T,k G J R,k G K S,k G M J,k F B R,k F E B,k F A O,k E T R,k D T F,k D S I,k J M O,k D T Q,k E A A,k E T B,k G K I,k K O F,k L G G,k G I J,k E K O,k K T G,k K O A,k D A K,k L M E,k E S F,k E K T,k D D F,k K K D,k B T O]),
  ([P K L Q,N F I Q],[k A A A,k A A B,k A A K,k A A Q,k O B A,k G F D,k K S D,k I G B,k E I G]), ([P E F G,P A D E,P I L Q,P B G I],[k A A I,k O B A,k F F O,k G Q D,k E K R,k F E S]),
  ([N K M O,N F K M],[k A A B,k A A K,k A A Q,k O B A,k E I K,k E M J,k F O F,k B M Q,k B M O]), ([P E F G,N D F J,N I L Q,N F I L,P B G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k B T D,k D F B,k E O I,k E S Q,k E T D,k E S A,k A J T,k F M K,k F M M,k B T B,k D F D,k F O K,k D E Q,k K R K,k E K I,k E K R,k E L Q,k D D R,k O B E,k L J Q,k F O O,k F Q F,k K R J,k L J R,k E D S,k K I S,k B D M,k E I Q,k K R I,k F E R,k E K D,k G Q D,k B I M,k D J K,k F R F]),
  ([P F J K,N I L Q,P E F I],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k B M Q,k D F B,k E R I,k E S Q,k E T D,k E S A,k E S S,k A F E,k A K F,k E T F,k F M Q,k F M R,k F O B,k I F G,k B M O,k D F D,k D E Q,k D A R,k F T E,k E M E,k K R G,k K R K,k F O F,k B T A,k D D R,k O B F,k O B E,k K R F,k K R J,k B A J,k L J R,k A S G,k J Q G,k A R G,k B R A,k D G A,k E G Q,k B K A,k L F D,k L F F,k E G M,k E G S,k A Q Q,k K O R,k K Q A,k K R E,k E Q I,k E Q L,k E J J,k E R F,k K R I,k L Q S,k E D S,k L Q L,k L J M]), ([N I L Q,P E F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B G,k B T D,k L J K,k D F B,k E O I,k E R I,k E T D,k A F E,k F M R,k I F B,k E I G,k E M J,k B T B,k D F D,k F O K,k D E Q,k D M A,k G A D,k I G B,k I T I,k D D S,k B T A,k L J R,k F F F,k K R F,k A B T,k G Q R,k B B G,k D I G,k D J G,k A F S,k F T M,k E I Q,k E K L,k F O O,k F M K,k L F F,k D K O,k E G S,k G R T,k K R E,k E J J,k I O A,k J D S,k F F L,k I A J])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N F J K,P I L Q,N K L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k O B A,k B T D,k E I I,k E T D,k E M J,k I G B,k L M O,k A J K,k G F J]), ([P F G M,N E J M,P A D E,N D F G,N F I L,N B F J,N E G M,N A I L,N I L M,N F I Q],[k A A A,k A A B,k A A I,k A A Q,k I E S,k I E M,k K Q E,k E A G,k G S T,k E J D,k K O R,k B K L,k G S I,k K Q F,k E B F]),
  ([P K M O,N F I L,N F I Q,N F I S,N A B D,P I R S,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k O B A,k O B B,k E I E,k L J K,k D F B,k E R I,k E S Q,k E T D,k A F E,k O B J,k I F G,k D D S,k D F D,k D E Q,k L M O,k B M Q,k D A Q,k B T A,k D D R,k F M J,k G E Q,k G F J,k L D G,k B M O,k E K Q,k L E M,k I K O,k I L L,k I M K,k I O D,k I L B,k F M K,k J S O,k J T B,k J T F,k E G O,k A M L,k A O Q,k D J O,k E B M,k A R A,k D G A,k D G G,k L O D,k I M M,k I M O,k L D F,k E F O,k E G J,k J S M,k J T A,k O B K,k E D B,k L F K,k L G L,k I E L,k K O R,k D L L,k G S I,k L E L,k E B F]), ([P A D E,P E F I],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B I,k E S Q,k E S A,k A F E,k A K F,k E T F,k F G B,k F G D,k F G E,k F G F,k G Q R,k I F G,k F I K,k O B B,k E M I,k O B D,k O B J,k O B L,k B A O,k L B A,k E G F,k E J S,k E Q F,k K S B,k E T B,k B I L,k F I S,k J O G,k J Q B,k K O R,k B I K,k L D E,k A L T,k E G M,k D F Q,k L G G,k F F G,k I K O,k I K S,k I L E,k I O E,k E B J,k D G G,k J T D,k A S F,k J L Q,k L D G,k L A B,k L I B,k F F J,k I Q M]),
  ([P E F I],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B A,k O B I,k O B M,k D F B,k E R I,k E S Q,k A K F,k E T F,k F M R,k F M S,k F M T,k F O A,k I F G,k D F D,k F Q L,k O B B,k E M I,k B T A,k O B J,k O B L,k L B A,k E J S,k E Q F,k E T B,k F R F,k J Q B,k D J K,k D J D,k K G R,k F Q B,k G E R,k B F F,k B R E,k E K R,k B R D,k F M K,k E G R,k L D E,k K G F,k F O T,k I K Q,k L I B,k G F J]), ([N K M O,P D E L,N L Q R,N E I L,N A D E],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B A,k O B O,k E S Q,k E J S,k E Q F,k E I E,k F R F,k J Q B,k D J K,k D J D,k K G R,k K I L,k A Q B,k F R R,k K K K,k E T B,k G E E,k L D B,k I F F,k F M O,k E I S,k E G L,k G M G]),
  ([N A D E,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k O B A,k O B O,k B T D,k D A T,k E T D,k A F E,k E I E,k B T B,k B M K,k F S Q,k G O E,k B M J,k F O G,k J O L,k D J I,k F Q L,k F Q S,k B G R,k D J M,k O B Q,k J R Q,k L M O,k D J L,k G M R,k F R I,k B I K,k A O O,k I F R,k G E B,k G E F,k E D F,k L K R]), ([P D E J,N B F J,P I L Q,N F I J],[k A A I,k A A K,k O B O,k O B R,k I F R,k E I E,k G R K,k F E G]),
  ([N B D G,P K M O,N F Q S,P F I K,N J M O,N D I K,N I K M,N A B D],[k A A M,k A A O,k D F Q,k D G A,k E R I,k J E B,k J L T,k E Q K,k L E A,k L O D]), ([P K M O,P I L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B A,k O B O,k O B R,k B T D,k E S Q,k E T D,k A F E,k E I E,k B T B,k B L J,k B M K,k F S Q,k G O E,k F G G,k L M O,k E I G,k G I D,k G M R,k G E G,k K R T,k E D D,k O B S,k F F S,k E B D,k E G L,k K B M,k G L S,k E T J,k F G M,k F G O,k D G B,k L B S,k L E D,k G A E,k E T B,k L K Q,k L K R,k L E B,k E D F,k E E O,k E I Q,k F L T,k G E B,k O B T,k G R F,k F T O,k I F S,k L G G,k E F E,k E A A,k G K S]),
  ([N I K M,P B D I,P I L Q,P B D G],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k O B A,k O B O,k O B R,k O D A,k B T D,k E S Q,k E I E,k D A D,k E G A,k E J L,k E O M,k B T B,k B M K,k D A B,k A T K,k B Q Q,k F I J,k F T M,k G A E,k G A F,k I J L,k I K I,k B M J,k G A L,k B R I,k E B A,k E E L,k E T B,k F G J,k B R F,k L J T,k J O J,k L M Q,k D T Q,k E R Q,k F I D,k K F Q,k K G D,k F E K,k F F A,k G Q A,k G Q D,k G D R,k E G L]), ([P F I K,P A B F,N I L R,P I L Q,N A B D,P L R S,P I K O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k O D A,k A B A,k E S E,k E S Q,k E G F,k L B G,k L B R,k F E K,k F J Q,k F E O,k I J M,k J B G,k D G G,k D G B,k J M B,k I O T]),
  ([P D E G,P Q S T,P F G L,P L R S,P F G I,P I L Q,N D G I,N I L R,N A B D,P G L Q,N B F G],[k A A D,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B O,k O B R,k O D A,k D F O,k A S L,k F O T,k E S Q,k E S A,k E I E,k G Q A,k E G F,k E J S,k A S K,k F E G,k D G B,k O D B,k G L T,k E E Q,k E E R,k O D D,k I G Q,k D G G,k J L M,k J M B,k I O T,k F E Q,k L D S,k L D T,k D A K,k K G E,k E S F]), ([N D E G,P G I L,N A B D,P I L Q,P F G I],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A Q,k O B A,k O B R,k O D A,k K S J,k B T D,k D T Q,k E S E,k E S Q,k E G F,k E J S,k E Q F,k E R T,k F G J,k B T B,k B E S,k F K O,k G B Q,k K B J,k F I S,k J O K,k J O J,k B E Q,k A L I,k F G O,k A L T,k D G S,k D L B,k F J F,k D F Q,k F D L,k L G B,k F T O,k E E Q,k E E R,k K K I,k I G K,k D G G,k J L M,k L D S,k D A K,k L M E,k E S F,k E F D,k D D F,k K K D,k B T O]),
  ([P G I L,P F G L,P F G I,P I L Q,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A Q,k A A R,k B R I,k G D S,k G M F,k O B R,k O D A,k O D F,k E S Q,k E S S,k B R F,k G M I,k D S G,k E R T,k A D J,k F G S,k G Q A,k G M D,k F I D,k L K O,k F J S,k E I O,k E T B,k L K D,k G M G,k O D E,k E T A,k L O E,k I Q A,k E J I,k F E O,k L B L]), ([P D E G,N E F G,P I L Q,P E G I],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B A,k O B O,k O B R,k O D A,k A L O,k F O Q,k I F F,k E S Q,k A F E,k E I E,k G R F,k E Q F,k A L L,k B M K,k F E G,k F S Q,k F M B,k G Q A,k A Q E,k L G I,k G D T,k E B R])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N A B F,P I L R,P A D E,P G J K,P E G Q,N E G J,N E I J],[k A A B,k A A G,k A A I,k A A O,k O B A,k O B O,k A D G,k E I E,k A D F,k A B G,k D G S,k D I A,k G D D,k L I I,k E T B,k G D L,k G E E,k E A S,k G Q K]), ([N B F Q,P Q R T,P F I Q,P E G L,P L R S,P G J O,P D J O,P D G I,P B D G,P G L Q],[k A A M,k A A O,k O B A,k I O R,k I O S,k E S Q,k B R G,k J L Q,k L G I,k O B R,k K K O,k L E I,k F G Q]),
  ([P L R S,N D E G,P A B F,P F I Q,P G J O,P D G I,P B D G,N L Q R,N A B D,P E J K,P D J K,P I L R],[k A A B,k A A G,k A A I,k A A M,k A A O,k O B A,k O B O,k D B F,k J A K,k E R I,k E S Q,k E I E,k O B R,k L I B,k B M M,k L E B,k B M L,k F G O,k F E K,k K B M,k I J M,k E S T,k D G G,k O D K,k F E O,k K F R,k K F S,k A M M,k A O Q]), ([N E F G,N A B D,P I L Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A Q,k O B A,k O B O,k O B R,k O D A,k E G L,k E S Q,k E I E,k E G F,k E J S,k E Q F,k B J S,k B M K,k G O E,k F I S,k O D G,k B M J,k B R E,k E E T,k E I S,k F G J,k B R D,k O D I,k J O K,k J O L,k E A F,k A L T,k E A A,k D F Q,k L G G,k L I B,k B F K,k O D J,k O D L,k E T B,k D E D,k K K K,k J J M,k F J F]),
  ([P D J O,N F G Q,P A B G,P I L Q,P B D I,N I L R],[k A A B,k A A G,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B R,k O D A,k E S Q,k E S A,k A D G,k E M J,k O B E,k J M B,k K R T,k F J O,k G A L,k I Q F,k J L I,k E T A,k F F D,k F F E,k K T K,k L B T,k E S F]), ([N A B D,P I L Q],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O B R,k O D A,k O D M,k E S E,k E S A,k A F E,k E I E,k A D G,k E G F,k E M J,k F F Q,k F F S,k F F T,k F G A,k G Q D,k I E T,k O B D,k F S Q,k F J M,k B J M,k L A T,k A R K,k E T B,k D G B,k L D B,k O D B,k O D O,k K R S,k D G G,k E D G,k I G R,k I K J,k L I F,k F F A]),
  ([P G I L,P I L Q],[k A A D,k A A K,k O B A,k O D Q,k E T E,k E T J,k E G L,k K B J,k F L J,k D T Q,k G Q F]), ([P I L Q],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B A,k O B O,k O D A,k O D Q,k O D R,k E S Q,k E I E,k E J S,k E Q F,k E T I,k E T K,k E T L,k E I S,k J O K,k K I Q,k E T M,k E T B,k E A A,k L G G,k F M A,k K K R,k G R E,k E A S]),
  ([P I L R,P A B D],[k A A E,k A A G,k A A I,k A A K,k A A R,k O B A,k O B O,k O D S,k E S S,k E T L,k E I E,k D B B,k D A R,k L K T,k D E L,k F M A,k K K R,k G R E,k E A R]), ([N G J K,N D E I,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O D S,k O D T,k B Q B,k B T D,k E A S,k E T D,k B R Q,k E Q F,k E T I,k E T L,k L J O,k E O L,k B F T,k D E Q,k E Q L,k L K M,k J O L,k L M O,k F A G,k E A M,k E A J,k K K S,k L J Q,k E B F,k J T A,k F M E,k I D D,k I D J,k J F R,k G S E,k D Q F]),
  ([P K M O,N D E I,N D E G,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k O B A,k O D S,k O D T,k O E A,k B T D,k D T Q,k E A S,k D F B,k E S Q,k E T D,k E T I,k E T L,k L J O,k E R O,k B T B,k B E O,k D F D,k L K M,k J O K,k L M O,k J O J,k K K O,k D D R,k E A M,k E A A,k K K S,k E E O,k L I G,k L E S,k L F D,k G L M,k J S Q,k F B G,k L G S,k F M E,k D O O,k I D D,k J F K]), ([N D E I,N D E G,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O D S,k O E B,k B T D,k E A S,k E S Q,k E S A,k E T I,k E T L,k E G F,k B T B,k J O L,k B A B,k B G E,k E A K,k B A A,k F A I,k L K G,k E B J,k K K S,k J T D,k F M E,k I D D,k I D E,k J F T,k D Q G]),
  ([N D E G,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k O B A,k O B O,k O D S,k O E D,k B T D,k D T Q,k D F B,k E R R,k E S Q,k E T D,k A F E,k E T G,k E T I,k E T K,k G O S,k E I E,k F A B,k F A D,k G R E,k B T B,k D F D,k D E Q,k K I M,k F A T,k E J Q,k B I B,k A E O,k F L S,k D D R,k B R D,k M M T,k F M E,k E D D,k E A F,k L J R,k K T F,k L J Q,k B E Q,k E D F,k L F D,k F E F,k E A A,k I F R,k J Q I,k E B F,k E Q L,k J T A]), ([P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O E E,k B T D,k E S Q,k E T D,k E S A,k E T E,k E T L,k E I E,k A F I,k E T M,k E T O,k E T Q,k G Q F,k B T B,k D E Q,k E G L,k E I O,k E J F,k B J S,k F L I,k L K G,k F B I,k E I Q,k F L Q,k K K S,k A S M,k L J R,k J T T,k M M T,k E B J,k A M T]),
  ([N F L Q,N E F L,N D E I,N K M O,P I M Q],[k A A Q,k A A R,k J S R,k E R S,k E S A,k A O G,k E B A,k J T F,k J T D,k D A B,k E B J,k J E G,k A M T]), ([P F L Q,N K M O,P E J K,P L Q R,P D E G,P E K L],[k A A B,k A A G,k A A K,k A A Q,k A A R,k O B A,k G E J,k L D D,k E S A,k I J F,k I J J,k F M O,k E B J,k J O G,k J T T,k G M Q])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N K M O,P D E G,P L Q R,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O E F,k O B E,k A L J,k A L O,k B T D,k E A S,k D F B,k E K G,k E S Q,k E G F,k E J S,k E S A,k A S L,k E E L,k E E T,k I T J,k B T B,k D F D,k B O O,k A S K,k L K J,k B E G,k B G E,k B Q O,k B J J,k D G B,k D J I,k O E I,k F O S,k O E G,k E J G,k F G L,k G T T,k I D M,k K S Q,k L D R,k F F M,k F M G,k L K B,k I Q T,k I R D,k K Q Q,k I R O,k F F R,k A M T,k E G L,k E B J,k J R R,k J T I,k L D J,k I S J,k K G I,k I G M,k A O Q,k D G G]), ([N E F G,N D G K,N E G K,P E J M,P F I K,N F L Q,N F L R,P A D E,P D E G,N E G I,P I J O,P G I K,N G K M],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k O E F,k A S O,k E G O,k B T D,k E G L,k D F B,k E S Q,k E T D,k B T B,k K S I,k D F D,k L K J,k D E Q,k G D R,k L K B,k D D R,k K S K,k G Q A,k G M O,k E F D,k F E F,k J I B,k J T L,k K T D,k D G G,k E G J,k I M A]),
  ([P E F G,N G L Q,N D F O,P G I K,P F J M,P I M Q,P A D E],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k O B A,k O B O,k O E F,k B T D,k D F B,k E S Q,k E T D,k F F R,k G Q D,k B T B,k D F D,k D E Q,k K Q L,k K Q M,k F E R,k D D R,k E I F,k E G J,k K Q O,k L F R,k A S F,k I M F,k D G G]), ([P E F L,P F I K,N E G K,P E J M,P A D E,P D E G,N E G I,P G I K,P I J O,P F J M,P K M O,P L Q R,P L R S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k O B A,k O E F,k A D J,k B T D,k G K G,k A F I,k D F B,k E K G,k E O I,k E S Q,k E T D,k A F E,k F G K,k G T T,k I D M,k B T B,k D F D,k L K J,k D E Q,k F F M,k F M G,k F J R,k B J J,k B O T,k D D R,k L G A,k I R D,k I R K,k O E L,k E G L,k O E K,k G D R,k K S K,k I R M,k G Q A,k E F D,k J T L,k J T M,k F E F,k K T D,k E G J,k A O Q,k I M A,k D G G]),
  ([N F L Q,N B F I,N D E I,N D E J,P E J M,N E F L,P I M Q],[k A A G,k A A M,k A A O,k A A R,k O E F,k J T A,k J S R,k D F B,k E S Q,k E T D,k E G J,k A O G,k E B A,k D F D,k D E Q,k D D R,k J T F,k K T D,k J T B,k A Q D,k I M A,k A O Q,k D G G]), ([N E F G,N I K M,P D E G,P L Q R,N D E I,N E F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k O B O,k O D S,k O E F,k A L J,k E A M,k O E J,k B T D,k J O L,k E G L,k E S E,k E S Q,k E T D,k E I B,k E I E,k A S L,k E E K,k E E L,k E E O,k E E T,k B T B,k A M S,k D J I,k D E Q,k B J S,k A S K,k L K J,k G M A,k G D R,k L J Q,k G M Q,k D G B,k G Q A,k E B F,k F E F,k O E O,k F E J,k I J F,k I J L,k J T R,k J T S,k J E J,k E G D,k E G J,k L Q O,k B A D]),
  ([P D E G,P L Q R,N D E I,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k O B A,k A L J,k A L O,k O E J,k B T D,k D F B,k E R O,k E R R,k E S Q,k E T D,k A K B,k A S L,k E E K,k E E L,k E E T,k I T I,k I T J,k B T B,k D F D,k L K M,k A S K,k L K L,k L K J,k B E G,k B Q O,k D B S,k E D F,k E E O,k A M Q,k E I J,k D J I,k F O S,k E B F,k O E M,k O E Q,k F G A,k G Q D,k L D D,k J S S,k O E O,k A O J,k I K M,k A L E,k F E T,k O E L]), ([N E F L,N F L Q,N D E G,N D E I,N I L R,P E J M,P I M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k J T A,k O E G,k B T D,k D T Q,k D F B,k E S Q,k E T D,k E S S,k E Q L,k B T B,k D F D,k L K M,k B O Q,k J O J,k D D R,k E A M,k J Q K,k J S Q,k E A A,k L E S]),
  ([N I K M,P B F I,N D E G,N B L Q,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k O B A,k O B O,k O D S,k E A M,k B T D,k G E A,k D T Q,k D F B,k E R I,k E S Q,k E T D,k A I E,k E I B,k E I E,k B F Q,k B T B,k E G T,k E I A,k D F D,k D E Q,k I S E,k A J B,k F R F,k B L Q,k F D K,k L K J,k B T A,k D D R,k L J Q,k L K B,k F O F,k I S F,k E B F,k G E I,k E B A,k J S E,k J S I,k I T D,k D G T,k E Q L,k G B O,k I M S,k L E S,k E A A]), ([P B F I,P L Q R,N I L R,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O E F,k O E R,k B T D,k G E A,k E S Q,k E T D,k E S A,k E S S,k A F E,k A I E,k E I E,k A J O,k D T Q,k B T B,k E G T,k E I A,k D E Q,k A G D,k G D E,k A J E,k E B Q,k B L Q,k L K L,k L K J,k A M S,k D J I,k G E J,k F O F,k E B F,k O E S,k F G L,k G T T,k F F M,k A J M,k I R Q,k I S F,k I S O,k O E T,k I M T,k E B A,k A T O,k B G I,k B L T,k L J R,k E I L,k A M T,k E G F,k E I K,k E Q F,k E R T,k E B J,k B O M,k I T S,k J O E,k L M E,k J R T,k L D R,k D F Q,k E A A,k L D I,k G E F,k L G S,k L G I,k I R M,k I R L,k I S D,k E F L,k J L M,k J Q F,k D G G,k I G J]),
  ([P I K M,N K M O,P L Q R,N D E G,N G I M,P E F L,N B F I,N D E I,N F L Q],[k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O E F,k D T R,k E S Q,k E G F,k E Q F,k E R T,k E S A,k A K B,k F O J,k I J E,k B A L,k K T B,k D I J,k I G O,k I G Q,k J A A,k J O E,k A D B,k E B J,k D G G,k D F Q,k E A A,k F F M,k J R T,k L D M,k L G I,k I R L,k E F D,k J L M,k L M E,k L D I]), ([N K M O,N G I M,P L Q R,P I J M,N F L Q,N D E G,P E F L,N B F I,N D E I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O E F,k O B E,k D T R,k O F B,k B T D,k E R I,k E R S,k E S A,k F O J,k B A L,k B L S,k E O M,k B T B,k B O O,k K T D,k K S I,k L D R,k D M I,k E F D,k L K A,k G T B,k I A R,k F T M,k E S O,k F F M,k D G A,k L D Q,k I R S,k J M K]),
  ([N I M O,N B L Q,N B F I,N D E G,N F L Q,N J M O,P B D I,N F L S,P F I K,P I M Q,P K M O,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O B A,k O D S,k O E F,k D R Q,k D B M,k I R Q,k E B A,k D T Q,k E O J,k E R I,k E S Q,k I Q S,k L J O,k K T F,k E G E,k I S F,k K B K,k K R R,k L O D,k A I K,k D S D,k F O F,k L D K,k J Q J,k J S G,k D R D,k L D R,k L K B,k I R O,k I S S,k J L T,k L G D,k D G A,k D Q S,k I F M,k J Q I,k E F J]), ([N G J M,N B L Q,P B D I,P I J O,P F I K,N F L S,P K M O,N F I J,N B F I,P E J M,N J M O],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k O B A,k O E F,k B L F,k E F J,k E Q K,k E R I,k E S Q,k E Q L,k B M Q,k I F S,k L O D,k B M O,k D G A,k L D K,k F O F,k J L T,k J S I,k I R O,k L D R,k L K B]),
  ([P I K Q,P G J O,P B D G,N B L Q,N F L S,N I K M,P F I K,N F L Q,P F G I],[k A A G,k A A M,k A A O,k B M D,k K S I,k E S Q,k L D M,k E E O,k L G I,k I R L]), ([P I M Q,P E F L,N F L Q,N D E I,P L Q R,P E J M,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O E F,k O E R,k O F A,k B T D,k D F B,k E S Q,k E T D,k B I O,k A L B,k F O J,k B D F,k A J O,k D T Q,k B T B,k D F D,k D E Q,k F R F,k F R L,k E B Q,k B L Q,k D D R,k K E R,k K F M,k F O F,k E O J,k O F D,k K T F,k L J R,k J Q J,k D R M,k A M R,k D J I,k E A K,k D G B,k G T T,k K T A,k F F M,k I Q S,k O F E,k O F F,k K B L,k J Q I,k J B R,k E A A,k D F Q,k L I E,k O F G,k L E S,k L K B,k F T M,k G B O,k L D R,k J S B,k J S D,k J S I,k J G S,k E G J,k D G G,k I L O])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P E F L,N F L Q,P L Q R,N D E I,P E J M,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O E F,k O E R,k O F I,k B T D,k E R I,k E S Q,k E S A,k F O J,k B D F,k D T Q,k D B O,k E Q D,k B T B,k L K J,k D A F,k E R Q,k B L Q,k D M F,k E E L,k D A G,k F O F,k B Q T,k J Q G,k F T M,k G T B,k I A R,k L D Q,k D G A,k F F M,k J M K,k I R S]), ([N F L Q,P E J M,N I L R,N D E I,P L Q R],[k A A A,k A A B,k A A M,k A A O,k A A R,k O E R,k O F J,k E S Q,k J O L,k O E S,k E A K,k L K J]),
  ([N I K Q,N E F L,N D E G,N B F L,N D I K,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A Q,k O E F,k E A O,k J O L,k D T Q,k E F T,k D F B,k E R I,k E S Q,k I J Q,k J O J,k D F D,k A I K,k B T A,k D D R,k J I J,k L E S,k D G A,k D Q S,k I F M,k J O K,k E F E]), ([N G J K,P B D G,N B F L,N I L R,N D E I,N E I J],[k A A B,k A A L,k A A M,k A A O,k A A Q,k E A I,k E F F,k E T D,k E Q F,k B T B,k I F M,k L K M,k I J Q,k E A M]),
  ([N D G I,P F L Q,P L Q R,P E G I,N I L R,N G I M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O D S,k O E F,k A L L,k E F B,k E F D,k B T D,k A S L,k F M E,k G E J,k G K G,k L E F,k D F B,k E S Q,k E T D,k A F E,k E A S,k B T B,k E F E,k I J O,k F O M,k D F D,k D E Q,k A F B,k J O J,k J O K,k K I O,k D D R,k E E O,k D G S,k B G I,k L J R,k I D F,k E G F,k E R T,k I G K,k L M E,k D G G,k J G S,k J L M,k G K R,k K K M,k L L T,k F D D,k L E J]), ([P G J K,N B F L,P D G I,N I L R,N D E G,N D F L,N E F L],[k A A B,k A A M,k A A O,k O E F,k J B F,k J O K,k E S Q,k D F Q,k E A A,k I J K,k L G G]),
  ([P E J M,P L Q R,N D E I,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O E F,k O E R,k O F K,k B T D,k E R I,k E S Q,k E T D,k E I E,k D T Q,k F M E,k F O G,k G E J,k G G O,k L E E,k B T B,k D E Q,k A E O,k J O L,k J B G,k F O L,k D J I,k E A K,k D G B,k K B O,k L K J,k I J L,k K B K,k O F L,k O F O,k O F Q,k B R Q,k E Q F,k O F M,k E Q K,k L J R,k D G A,k L O D,k D L T,k E A M,k J L T,k G O D,k K K Q,k L O A,k F G Q,k L E J]), ([N B F L,N E J M,N D E I],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k O B A,k O D S,k B T D,k E A S,k E T D,k I J E,k B F T,k D E Q,k J O L,k I J I,k E A J,k E B F,k L J Q]),
  ([N E I J,N E J M,N D E I],[k A A M,k A A O,k A A R,k O D S,k A M S,k E A J,k E T D,k E B F,k D E Q,k L J Q]), ([P L Q R,N I L R,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k O B A,k O B O,k O E F,k O E R,k O F R,k B T D,k D F B,k E K G,k E R I,k E T D,k A F E,k E I E,k D T Q,k E K D,k O F S,k O F T,k B T B,k D F D,k D E Q,k A F B,k B L J,k B E F,k B F R,k F L A,k G D E,k J O L,k B L Q,k B J J,k B T A,k A I F,k F O D,k B F Q,k A E B,k F O J,k F O F,k G D Q,k F R F,k K F A,k K F F,k D J J,k E B F,k B Q E,k G T T,k L M L,k E Q D,k F F M,k L D R,k I R D,k J S E,k J S F,k J S G,k A M L,k E O K,k L E Q,k D G A,k L D O,k D L D,k I L R,k J S A,k E F O]),
  ([N L Q R,N D E I],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k O B A,k O D S,k O E F,k B T D,k E S E,k E R I,k E S Q,k E T D,k E S A,k A K B,k L J O,k B T B,k L K I,k L K G,k L M O,k E D G,k E A K,k E E L,k J O L,k A Q E,k F O G,k K T B,k L A M,k E O M,k A R I,k F T M,k A R G,k D G A]), ([N D E I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k O B A,k O B O,k O D S,k O E F,k O G B,k E A S,k D F B,k E R I,k E S Q,k E I E,k D E M,k O G A,k D F D,k D E L,k B I G,k B T A,k D D R,k G D L,k L D B,k L D L,k B I F,k F M O,k F O J,k F R O,k E G L,k J O L,k J B E,k G M G,k D G B,k B E R,k L F D,k G A M,k A M G,k J I Q,k E A A,k D G A,k J O K,k I F M,k E F E]),
  ([P I L R,P L R S,P B D G,N D G O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O G D,k D F B,k E S Q,k E T D,k E S S,k E I E,k F Q M,k D F D,k E F Q,k D E Q,k D A R,k B M M,k F M A,k G E E,k L D B,k B D B,k D D R,k K A Q,k B M L,k F M O,k E G L,k G M G,k E I R,k L F D,k L F F,k I F F,k D J G,k E A A,k E A G,k G Q K,k J O K,k J R B,k L O S,k F E K,k E F E,k E Q L,k F F G,k I J T,k I F S,k K A S,k D I O,k G R M,k G O B,k E B F]), ([N B F L,N E J M,P L M R,P B D G,N I L R,N D E G,N E F L,P B D L],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k O D S,k O G D,k D A S,k A G K,k B T D,k I J T,k E R I,k E T D,k A L K,k I J G,k B T B,k D E Q,k I J K,k O F Q,k E J O,k K G Q,k L F F,k E Q F,k D J G,k E A G,k L J R,k K A O,k E F O,k I L T,k I M E,k I M J,k I J R,k F M D,k E B D,k I D G,k G R M]),
  ([N D E J,P B I K,N E F G,P E G I,N G M O,N G J O,N D F G,P L Q R,N E F L,N F L Q,N E J M],[k A A G,k A A K,k A A L,k A A M,k O B A,k O D S,k O E F,k O G D,k E B F,k E B E,k D F B,k E R E,k A F E,k J S T,k E R D,k L M L,k L J Q,k G F G,k L Q L]), ([P I K Q,P D E J,P L Q R,P A D E,N F L Q,N G J K,P B I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k O B O,k O D S,k F I S,k G F G,k E T D,k E Q F,k B T S,k E K A,k G F F,k K S S,k E I B,k G S K,k I F R,k I A O,k I S M,k F F M])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N G M O,N G J K,N F L Q,P L Q R,N E F L,N E J M,P B D G,N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O E F,k O G D,k E A G,k B Q B,k J O L,k D T Q,k B R T,k D F B,k E R I,k E Q F,k E K D,k A F E,k A J O,k A J T,k J S M,k E O L,k B B K,k D F D,k E R D,k E F O,k F Q I,k E I G,k B T A,k K T F,k L J R,k I M Q,k F T E,k J S O,k I M D,k E I B,k I M J,k D J G,k O G G,k O G I,k E J M,k G E I,k G F K,k L Q L,k K S F,k L J M,k G S K,k I F R,k E D S,k I A O,k F E F,k F F M,k G R K,k I S Q]), ([N G J K,N F L Q,P L Q R,N E F L,N E J M,P B D G,N D E G],[k A A D,k A A G,k A A M,k A A O,k A A R,k O D S,k O G D,k D T S,k O G J,k E T D,k A L K,k J S K,k D E Q,k L G O,k L E Q,k L F F,k L L E,k F T R]),
  ([N E J M,N D E G,N E F L,P L Q R,P B D G,N I L R,P B D L],[k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k D T Q,k E T D,k D E K,k D E Q,k O G F,k G E J,k J S J,k O G K,k F T S,k J O K,k A L S,k D T T,k E B F,k L F M]), ([P G J O,N D E G,N E F L,P L Q R,P B D G,N I L R],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A Q,k A A R,k O G D,k B T D,k D T Q,k D F B,k E S Q,k E T D,k E S A,k A L K,k B T B,k D F D,k L G G,k D E Q,k F T M,k D D R,k F T R,k I J K,k L E S,k G E J,k L L I,k J S J,k J T D,k L G S,k J S L,k A M E,k E A B,k E B J,k L F O]),
  ([N D E G,P L Q R,N E F L,P B D G,N D G O],[k A A B,k A A G,k A A I,k A A K,k A A Q,k A A R,k O D S,k O E F,k O G D,k A M K,k D E M,k A O I,k D E L,k A T S,k O G E,k D G K,k O G M,k O G L,k E A A,k J O K,k B R Q,k E Q L,k J T A,k K A S,k G E J,k I J G]), ([P E J M,N B F L],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O D S,k O E F,k O G D,k D F B,k E S Q,k B I O,k I J G,k D F D,k F R F,k K A S,k D D R,k E G J,k K A T,k B A E,k A O R,k I J M,k A O Q,k D G G]),
  ([N B F L,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B O,k O D S,k O G Q,k B T D,k A F I,k E T D,k E S S,k E I E,k B T B,k D E Q,k D A R,k A J E,k I F F,k E I M,k E I R,k L J Q,k I J K,k D R I,k E B F,k I J R,k I F T,k E J S,k I J S,k L J R,k E E O]), ([N E G I,P D E J,N F L Q,P J M Q,N G L Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O G D,k B T D,k B E I,k D Q Q,k E I M,k F R F,k E T D,k F Q G,k B T B,k E J D,k A F F,k E J S,k D E Q,k B B K,k F T S,k L J Q,k L J R,k E F J,k E I J,k E I Q,k K S M,k K Q M,k I F Q,k F M L,k G D R,k E G L]),
  ([P D E J,P J M Q,P D E G,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O G R,k B T D,k F R F,k I F T,k E T D,k A F E,k E I E,k G E J,k B T B,k E J S,k D E Q,k A J D,k L J R,k A J G,k E I B,k G F B,k F S L,k O G S,k F O O,k I F F,k L F B,k G E A,k E D D,k I T G,k L J Q,k E J E]), ([N E J M,P D E G,N E J O,P L Q R],[k A A A,k A A B,k A A D,k A A M,k A A O,k A A R,k O B O,k O D S,k E T D,k E K D,k D E Q,k O G T,k D J J,k E B F,k L J Q,k E G T,k E I M,k F L S,k G R F]),
  ([P E G I,P D E G,P A D E,P G J K,N E G K],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B O,k O D S,k O G R,k F G R,k F G S,k G Q S,k I F F,k E T D,k E S A,k B A I,k E I E,k E O L,k E O R,k D E Q,k L F E,k A J D,k L F F,k B F I,k E J G,k A D D,k E G S,k E J J,k L J R,k F F M,k E I B,k I S L,k F E F,k G Q A]), ([N I K M,P Q R T,N K L S,P E J M,P I R S,P L Q R,P D E G,P A D E,N E G I,P I M Q,N D F O,N G L Q,P F J M,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A I,k O B A,k O B O,k O E F,k O G D,k O G Q,k A D J,k E I Q,k B T D,k E I B,k E I E,k G E J,k O E L,k B T B,k E G L,k B L Q,k F I J,k F J R,k G D R,k K S I,k K S K,k F G I,k G Q A,k E J M,k E F D,k F E F,k L M T,k L Q Q]),
  ([P L Q R,N D G O,N E F L,P B D G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O E F,k O G D,k O G O,k B T D,k D F B,k E S Q,k E T D,k D B T,k E S A,k E S S,k E I E,k O G R,k B T B,k D F D,k D E Q,k D A R,k G E J,k B L Q,k F Q I,k D D R,k B O Q,k J T D,k J T E,k B D O,k J T B,k B D Q,k B G G,k O I A,k E J R,k B D L,k B I M,k B I S,k J T A,k F R F,k B I K,k E G J,k E Q L,k E S L,k A O R,k D J K,k E B I,k B A E,k B R Q,k B S D,k A L E,k A O Q,k B R L,k D G G,k F I B,k G A S,k I K J,k O I B,k G F B,k E I O,k E I R,k L M D,k O I D,k L J R,k E B J,k E I K,k E J G,k I A D,k K Q Q,k K S Q,k F F M,k B B F,k I G L,k I S R,k E G L,k G T F,k F E E]), ([N L Q R,N E F L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k O D S,k E S Q,k E T D,k E O R,k L J O,k L K G,k L M O,k B Q K,k E I O,k E Q F,k B Q J,k F O O,k J O K,k E A A]),
  ([N D E G,N E F L,P B D G],[k A A G,k A A K,k A A M,k A A O,k O D S,k O G D,k O I F,k D F B,k E R I,k O G O,k D F D,k L Q R,k B T A,k J S O,k K A Q,k G E J,k I J G]), ([N E F L,P B D G],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O I F,k O I G,k D F B,k E S Q,k E S A,k O I E,k O G R,k D F D,k A M J,k G E J,k D D R,k J T D,k J T B,k A O R,k O I A,k F R F,k B I M])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P E G I,N D E J,P D E G],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A Q,k O D S,k A L R,k F O O,k D D A,k D F B,k E R I,k E S Q,k E F E,k E F I,k D F D,k F Q D,k B R L,k D D R,k F O S,k L F D,k O I B,k B F F,k D J K]), ([P E J O,P M O S,N E G I,N F L S,N F L R,N F L Q,N G L Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O D S,k O G D,k B T D,k E I O,k D F A,k E O I,k E S Q,k B T B,k D E Q,k D E R,k F O K,k K F T,k L K J,k F Q I,k D D R,k B D M,k K A J,k K Q O,k F M L,k E G L,k K S I,k K S K,k L D I,k E I Q,k E J B,k L J R,k L M E,k E R T]),
  ([N K M O,P A D E,N E G I,N B L Q,P B D J,N F L Q,N G L Q,N E G K],[k A A D,k A A I,k A A Q,k A A R,k O B A,k O B E,k E J G,k E I S,k E G F,k E S A,k I S R,k K Q Q,k K S Q,k F F R,k I G M,k E G L,k F E E,k I S J,k G T F,k J T I,k E B J]), ([P E J M,P L Q R,P D E G,P E F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O E F,k O G D,k B T D,k D E M,k G K G,k D F F,k E T D,k B I O,k A L B,k F O I,k F O J,k I K A,k B T B,k D E L,k D F E,k D E Q,k F R F,k F R L,k G F B,k F Q I,k A K I,k O I J,k K F M,k B E K,k E I O,k E D S,k E S K,k O I K,k A O R,k D J K,k A O Q,k G T T,k D G G,k F F M,k O I L,k L J R,k E I B,k E I Q,k O E M]),
  ([P L Q R,P D E G,P E F L],[k A A D,k A A M,k A A O,k A A R,k O D S,k O I M,k E T D,k E K D,k O I A,k D E Q,k O G T,k B J A,k O I J,k L J Q,k E I M]), ([P D E G,P E F L],[k A A D,k A A K,k A A M,k A A O,k O D S,k O I O,k E S Q,k E O R,k L K G,k F O O,k E I O]),
  ([N L Q R,N F L Q],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A O,k A A Q,k A A R,k O B O,k O D S,k O G D,k B T D,k E S E,k E T D,k E S A,k L J O,k B T B,k L K I,k L M O,k F Q I,k E I D,k E J L,k K T B]), ([N K M O,N E J O,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A A R,k O B A,k O B O,k O E F,k O G D,k O B E,k O I I,k B T D,k E K E,k E G F,k E J S,k E Q F,k E S A,k F O G,k F O J,k O I Q,k B T B,k F R F,k B O O,k O I R,k A L K,k F Q I,k A O R,k D J K,k L D R,k E J L,k A O Q,k G T T,k K T B,k D G G,k F F M,k J O E,k I G Q,k I R L,k E A A,k L G I,k L G S,k G E F,k I R M,k J R T,k A M D,k E B J]),
  ([P G J O,N B L Q,N I K M,P B D G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O B A,k O B O,k O G D,k O I I,k B T D,k D F B,k E S Q,k E I B,k F O G,k F O J,k O I Q,k B T B,k D F D,k A J O,k A L K,k D D R,k E B Q,k F T M,k O F G,k L E S]), ([P E J M,N B L Q,P F I K,P B D G,N G J M,N E I M],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O G D,k O I I,k B G B,k B T D,k E T D,k E Q L,k E S A,k I Q S,k A F K,k F O G,k F O J,k B T B,k D E Q,k K S T,k K T B,k F Q I,k K B O,k E I A,k E J L,k K A I,k O F F,k I S M]),
  ([N D E J,N E J O,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k O B A,k O B O,k O D S,k O E F,k O G D,k D J K,k O I I,k O I S,k B T D,k B I Q,k E T D,k A F E,k E I E,k L J O,k A D G,k F G J,k F G K,k G T T,k O I Q,k B T B,k B J E,k D E Q,k L M O,k L B J,k A J O,k A J T,k A L K,k A L Q,k B L Q,k F I J,k L J R,k F F M,k F T M,k F G I,k B G G,k E I B,k O I T,k F J K,k E A A,k J Q I,k O J A,k E B F,k L J Q,k E D D,k K S S,k L M L,k G O D,k L E T,k L Q L]), ([N I K Q,N B L Q,P F I K,P D E J,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O E F,k O G D,k O I I,k B L G,k B T D,k F R F,k D F B,k E R I,k E T D,k E S A,k A F E,k F O G,k F O J,k O I Q,k B T B,k B F Q,k B I O,k D F D,k D E Q,k D A G,k F T E,k O I R,k A J O,k A J T,k A L K,k A L Q,k E J M,k E K D,k B T A,k O I T,k F T M,k G O F,k L D R,k K A G,k L E T,k D J G,k L Q L,k K S F,k L J M,k I F R,k E D S,k F E F,k I S Q,k G R K]),
  ([N B L Q,P D E J,N G J K,P F I K,P B D G],[k A A A,k A A B,k A A G,k A A K,k O B A,k O I I,k O J D,k F R F,k F O G,k G O D,k I S M,k E K A,k I F R,k K S S]), ([N E J O,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O G D,k O I I,k O I S,k O J B,k B T D,k D F B,k E R I,k E T D,k L J O,k F Q G,k F O G,k F O J,k O I Q,k F R F,k B T B,k D F D,k D E Q,k L M O,k A L S,k B F O,k B I O,k B T A,k L J R,k F T S,k E I B,k O J E,k F F M,k G T T,k I A O,k D J G,k K B B,k K G L,k K S S,k L D K,k D L S,k L O D,k L J Q,k E K B]),
  ([P B D G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O B O,k O D S,k O G D,k O I I,k O J F,k B T D,k D F B,k E R R,k E S Q,k E T D,k E S A,k A L B,k F O G,k F O J,k O I Q,k B T B,k D F D,k F Q T,k D E Q,k O I R,k F Q I,k D D R,k B G D,k F R L,k K G M,k J R S,k K T A,k L D M,k D K Q,k E G T,k K G T,k A E A,k L J Q,k I R A,k A D T,k F F M,k A D A,k G T T,k D I I,k A D K,k D J D,k D J E,k K F B,k K F D,k D K G,k F T S,k B R O,k E Q F,k E Q K,k L J R,k L O D,k E I B,k G E D]), ([N F L Q,P F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B A,k O D S,k O E F,k O G D,k O J G,k O I R,k B L G,k B T D,k D F B,k E R I,k E S Q,k E T D,k E S A,k A F E,k A F I,k D F Q,k D G A,k D E M,k B M Q,k B T B,k D F D,k D E Q,k K T B,k F T E,k L Q R,k D E L,k B M O,k F Q I,k F S L,k B T A,k D D R,k A Q O,k F O F,k E J L,k K G L,k J G L,k J S O,k K S O,k K T F,k F T K,k F O J,k B F G,k L D K,k J Q I,k E S F,k L O D,k L B E,k E Q K,k E D D,k L J Q])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P F L Q],[k A A G,k A A K,k A A M,k A A O,k O B A,k O D S,k O E F,k O G D,k O J G,k D F B,k E R I,k F O G,k A F I,k D G A,k D F D,k O I F,k L Q R,k B T A,k G E J,k K A Q,k I J G]), ([],[k A A B,k A A K,k A A M,k A A O,k A A Q,k A A R,k O B O,k O D S,k O E F,k O J G,k O J J,k E T D,k D F Q,k O J I,k D E Q,k E I B,k L J R,k E J S,k E Q F,k F R F,k J O E,k A L T])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))) (.node (.node (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16))) (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20)))) (.node (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24))) (.node (.node (.leaf rs25) (.leaf rs26)) (.node (.leaf rs27) (.leaf rs28)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [N B D E,N O R S] := by by_contra hne; exact p7 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne)⟩
  have he8 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [P J K O] := ⟨P J K O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p10.1⟩
  have he11 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p10.2⟩
  have he12 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p11.1⟩
  have he13 : EvalCl fn [P M Q R] := ⟨P M Q R, List.Mem.head _, p11.2⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
    · exact he13
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1.main
