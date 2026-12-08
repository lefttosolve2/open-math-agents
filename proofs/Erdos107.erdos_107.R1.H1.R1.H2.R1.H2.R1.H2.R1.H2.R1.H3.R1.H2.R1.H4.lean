import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (2371 original clauses, 509
learned clauses, 15038 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [P F G I], [P L M O], [P G J K], [N B D E,N D J K], [P B D E], [N R S T,N I L O], [N R S T], [N J K Q]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m2T A B D E, .m3T A B D E, .m3T A B D F, .m1T A B D J, .m2F A B D J, .m3T A B D J, .m2F A B D M,
  .m2T A B D M, .m3F A B D M, .m3T A B D M, .m1F A B D O, .m1T A B E F, .m3T A B E F, .m3T A B E G, .m1F A B F J,
  .m3F A B F J, .m3F A B F M, .m3T A B F O, .m3F A B F Q, .m3F A B J M, .m1F A B J Q, .m3F A B J Q, .m3F A B M O,
  .m3F A B M Q, .m1T A D E F, .m2F A D E F, .m3F A D E G, .m1F A D E J, .m3F A D E J, .m3F A D E K, .m1T A D E M
]
private def sp1 : List (OrigSpec) := [
  .m2F A D E M, .m3F A D E M, .m3T A D E M, .m3F A D E Q, .m1F A D F G, .m1F A D F J, .m3F A D F J, .m3F A D F K,
  .m3F A D F M, .m3F A D F Q, .m1F A D G J, .m3F A D G M, .m2F A D J K, .m3F A D J K, .m1F A D J M, .m1T A D J M,
  .m2F A D J M, .m3F A D J M, .m3T A D J M, .m2F A D J O, .m3F A D J Q, .m3F A D K M, .m3T A D K M, .m3F A D K Q,
  .m2F A D M O, .m3F A D M O, .m1F A D M Q, .m3F A D M Q, .m1F A E F J, .m2F A E F J, .m3F A E F J, .m1F A E G J
]
private def sp2 : List (OrigSpec) := [
  .m1F A E G K, .m3T A E G L, .m3T A E G M, .m3T A E L M, .m1T A F G I, .m3T A F G I, .m1F A F G J, .m3T A F G L,
  .m3F A G J M, .m1F A I J O, .m2F A J K M, .m3F A J K Q, .m2F A J L M, .m3F A J M O, .m3F A M O Q, .m1T B D E F,
  .m3T B D E F, .m3T B D E G, .m1F B D F J, .m2T B D F J, .m3F B D F J, .m3F B D F K, .m1F B D F L, .m3F B D F M,
  .m3F B D F Q, .m3F B D F R, .m1F B D G J, .m3F B D G K, .m1F B D G L, .m2F B D J K, .m3F B D J K, .m1T B D J L
]
private def sp3 : List (OrigSpec) := [
  .m1T B D J M, .m2F B D J M, .m3F B D J M, .m3F B D J Q, .m3F B D K Q, .m1F B D M O, .m3F B D M O, .m3F B D M Q,
  .m3F B D M R, .m3F B D O Q, .m3F B D O R, .m3F B D Q R, .m1F B E F G, .m2F B E F G, .m2T B E F G, .m3F B E F G,
  .m3T B E F G, .m2T B E F I, .m3T B E F I, .m3T B E G I, .m1F B E G J, .m3T B E G M, .m1F B E I M, .m1F B E J M,
  .m1F B E K M, .m3T B F G I, .m1F B F G J, .m3F B F G L, .m3T B F J L, .m3T B F L O, .m3F B G J M, .m3F B J K O
]
private def sp4 : List (OrigSpec) := [
  .m3F B J L M, .m3T B K M Q, .m3T B M O Q, .m1F D E F G, .m2T D E F G, .m1F D E F J, .m2F D E F J, .m3T D E F J,
  .m1F D E G J, .m3F D E G J, .m1F D E G K, .m1F D E G L, .m1F D E G M, .m1F D E J K, .m3F D E J K, .m1F D E J M,
  .m1F D E J O, .m1F D E J Q, .m1F D E M O, .m2F D E M O, .m1F D E O Q, .m3F D E O Q, .m2T D F G I, .m3T D F G I,
  .m1F D F G J, .m3F D F G J, .m1F D F G K, .m3T D F G K, .m1F D F G L, .m3F D F G L, .m1F D F G M, .m1F D F G Q
]
private def sp5 : List (OrigSpec) := [
  .m1F D F I J, .m1F D F I L, .m3F D F I L, .m2T D F J K, .m3T D F J L, .m1F D F J M, .m2T D F J M, .m1F D F K M,
  .m1F D F K Q, .m1F D F M O, .m1F D F O Q, .m2F D G I L, .m3T D G I L, .m1F D G J K, .m2T D G J K, .m1F D G J M,
  .m2T D G J M, .m3F D G J M, .m1F D G J Q, .m1F D G K M, .m3T D G L O, .m3T D G L R, .m2T D G M O, .m1F D G M R,
  .m1F D I J K, .m1F D I J M, .m1F D I J Q, .m1F D I K Q, .m1F D J K M, .m2F D J K M, .m2T D J K M, .m3F D J K M
]
private def sp6 : List (OrigSpec) := [
  .m1F D J K O, .m3F D J K O, .m1F D J K Q, .m2F D J K Q, .m3F D J K Q, .m3F D J K R, .m2F D J L M, .m3F D J L M,
  .m3F D J L O, .m2F D J L Q, .m1F D J M O, .m2F D J M O, .m3F D J M O, .m2F D J M Q, .m3F D J M Q, .m3T D J M Q,
  .m3F D J M R, .m2F D J O Q, .m3F D J O R, .m2F D J Q R, .m1F D K L M, .m3F D K L M, .m3F D K L O, .m2F D K M O,
  .m2T D K M O, .m3F D K M O, .m3T D K M Q, .m3T D K O Q, .m3T D K O S, .m3F D K Q S, .m1F D M O Q, .m2F D M O Q
]
private def sp7 : List (OrigSpec) := [
  .m3F D M O Q, .m1F D M O R, .m3F D M O R, .m2F D M O T, .m3F D M O T, .m2T D M Q R, .m2F D M R S, .m3F D M R S,
  .m1F D O Q R, .m3F D O Q R, .m3F D O Q S, .m3F D O R S, .m3T D O R T, .m2F D Q R S, .m3F D Q R S, .m1F E F G I,
  .m2T E F G I, .m3T E F G I, .m1F E F G J, .m1F E F G L, .m2T E F G L, .m3F E F G L, .m3T E F G L, .m1F E F I J,
  .m1F E F I L, .m3F E F I L, .m3T E F I L, .m1T E F J K, .m2F E F J K, .m1T E F J L, .m2T E F J L, .m3T E F J L
]
private def sp8 : List (OrigSpec) := [
  .m2T E F L O, .m3T E F L O, .m1F E G I L, .m2F E G I L, .m2T E G I L, .m3T E G I L, .m2T E G J K, .m3T E G J K,
  .m2T E G J L, .m1F E G J M, .m2F E G J M, .m3F E G J M, .m2F E G J O, .m3F E G J R, .m3T E G K L, .m3F E G K M,
  .m1T E I K L, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m2F E J K M, .m3F E J K M, .m2F E J K O, .m3F E J K O,
  .m1F E J K Q, .m2F E J K Q, .m3F E J K Q, .m1F E J L M, .m2F E J M O, .m2F E K L Q, .m2T E K M Q, .m3T E K M Q
]
private def sp9 : List (OrigSpec) := [
  .m3T E K O Q, .m3T E L M O, .m3T E L M Q, .m2F E M O Q, .m3F E M O Q, .m1F E M Q R, .m3F E O Q R, .m1T F G I K,
  .m3T F G I K, .m1T F G I L, .m2F F G I L, .m2T F G I L, .m3T F G I L, .m2T F G I O, .m2T F G J K, .m3T F G J K,
  .m2T F G J L, .m1F F G J M, .m2F F G J M, .m2T F G J M, .m3F F G J M, .m2F F G J O, .m2T F G J O, .m3F F G J O,
  .m2F F G J Q, .m3F F G J Q, .m1T F G K L, .m2T F G K L, .m1F F G K M, .m1T F G K M, .m3F F G K M, .m1F F G L M
]
private def sp10 : List (OrigSpec) := [
  .m2F F G L M, .m3F F G L M, .m1T F G L O, .m2F F G M O, .m1F F I J K, .m2T F I J K, .m3T F I J K, .m2T F I K L,
  .m3T F I K L, .m3T F I K M, .m1T F I L O, .m2T F I L O, .m3T F I L O, .m3T F I O R, .m2T F J K L, .m3T F J K L,
  .m1F F J K M, .m2T F J K M, .m3F F J K M, .m3F F J K O, .m1F F J K Q, .m2F F J K Q, .m3F F J K Q, .m2F F J K R,
  .m3F F J K R, .m1F F J L M, .m3F F J L M, .m1T F J L O, .m2F F J L O, .m3F F J L O, .m2F F J L Q, .m3T F J M O
]
private def sp11 : List (OrigSpec) := [
  .m2F F J M Q, .m3F F J M Q, .m2F F J M R, .m2F F J O Q, .m2F F J Q R, .m1F F K L M, .m2F F K L M, .m3F F K L M,
  .m2F F K L O, .m3F F K L O, .m1F F K L R, .m3F F K M O, .m3T F K M O, .m3T F K M Q, .m2T F L M O, .m3T F L M O,
  .m1T F L O Q, .m3T F L O Q, .m3F F L O R, .m2F F M Q R, .m3F F M Q R, .m3F F O Q R, .m2F G I J M, .m2F G I J Q,
  .m2F G I J R, .m3T G I K L, .m1F G I K M, .m2F G I K M, .m1F G I K Q, .m2F G I K Q, .m3F G I K Q, .m3F G I K R
]
private def sp12 : List (OrigSpec) := [
  .m3F G I L M, .m1T G I L O, .m3F G I L Q, .m2T G J K L, .m3T G J K L, .m1T G J K M, .m2T G J K M, .m3T G J K M,
  .m2T G J K O, .m3T G J K O, .m1T G J K R, .m1F G J M O, .m2T G J M O, .m3F G J M O, .m3T G J M O, .m3F G J Q R,
  .m2F G K L M, .m1F G K M O, .m1T G K M O, .m2T G K M O, .m2F G K M Q, .m2T G K M Q, .m3T G K M Q, .m2T G K O Q,
  .m3T G K O Q, .m2T G K O S, .m3T G K O S, .m2T G K Q S, .m3T G K Q S, .m2T G L M O, .m3T G L M O, .m2F G L M R
]
private def sp13 : List (OrigSpec) := [
  .m3F G L M R, .m1F G L M S, .m2F G L O Q, .m2F G L Q R, .m1F G M O Q, .m3F G M O S, .m2T I J K L, .m3T I J K L,
  .m2T I J K M, .m3T I J K M, .m2T I J K O, .m3T I J K O, .m1T I J K Q, .m1T I J K S, .m2T I J L O, .m2T I J M O,
  .m3T I J M O, .m1T I J M Q, .m2T I J O S, .m1T I K L M, .m1T I K L O, .m2F I K L O, .m1T I K L Q, .m2F I K L Q,
  .m2T I K M O, .m3T I K M O, .m2F I K M Q, .m3T I K M Q, .m3T I K M S, .m2T I K O Q, .m3T I K O Q, .m1T I K O S
]
private def sp14 : List (OrigSpec) := [
  .m2T I K O S, .m3T I K O S, .m2T I K Q S, .m3T I K Q S, .m2T I K R S, .m3T I K R S, .m1T I L M O, .m2T I L M O,
  .m3T I L M O, .m1T I L O Q, .m2F I L O Q, .m3T I L O Q, .m2T I L O S, .m3T I L O S, .m2F I M O Q, .m2F I M Q R,
  .m2T I M R S, .m2F I O Q R, .m3F I O Q S, .m3T J K L M, .m1T J K L O, .m1T J K L Q, .m1F J K M O, .m1T J K M O,
  .m2T J K M O, .m3F J K M O, .m3T J K M O, .m1T J K M Q, .m2F J K M Q, .m3T J K M Q, .m1F J K M R, .m2F J K M R
]
private def sp15 : List (OrigSpec) := [
  .m3T J K M R, .m3T J K M S, .m2F J K M T, .m3F J K M T, .m2F J K O Q, .m1F J K O R, .m3T J K O R, .m1F J K Q R,
  .m2F J K Q R, .m3F J K Q R, .m3F J K Q S, .m2F J K Q T, .m3F J K Q T, .m2F J K R T, .m1F J L M O, .m2F J L O Q,
  .m2F J M O Q, .m3F J M O Q, .m3T J M O Q, .m1F J M O R, .m2F J M O R, .m3F J M O R, .m2T J M O S, .m1F J M Q R,
  .m2F J M Q R, .m3F J M Q R, .m1F J O Q R, .m2F J O Q R, .m3F J O Q R, .m3T J O Q R, .m2F K L M R, .m2F K L O Q
]
private def sp16 : List (OrigSpec) := [
  .m2F K L O R, .m2F K L O S, .m2F K L Q R, .m2F K L Q S, .m2F K L R S, .m1T K M O Q, .m2F K M O Q, .m3F K M O Q,
  .m1F K M O R, .m2F K M O R, .m2T K M O R, .m3F K M O R, .m3F K M O S, .m1T K M Q R, .m2F K M Q R, .m3F K M Q R,
  .m1F K M Q S, .m1T K M Q S, .m2F K M Q S, .m2F K M R S, .m2T K M R S, .m1T K O Q R, .m2F K O Q R, .m3F K O Q R,
  .m2F K O Q S, .m3F K O Q S, .m1T K O R S, .m2F K O R S, .m3F K O R S, .m1T K Q R S, .m2F K Q R S, .m2T K Q R S
]
private def sp17 : List (OrigSpec) := [
  .m3F K Q R S, .m3T K Q R S, .m2T K Q R T, .m3T K Q R T, .m2T K Q S T, .m2F K R S T, .m1T L M O Q, .m3T L M O Q,
  .m2T L M O R, .m2T L M O S, .m3T L M O S, .m2F L M Q R, .m3T L O Q R, .m1F L O Q S, .m1T L O Q S, .m3F L O Q S,
  .m3F L O Q T, .m1T L O R S, .m2T L Q R S, .m2F M O Q R, .m2T M O Q R, .m3T M O Q R, .m1F M O Q S, .m3F M O Q S,
  .m1T M O R S, .m2F M O R S, .m2T M O R S, .m3F M O R S, .m2F M O S T, .m3F M O S T, .m2F M Q R S, .m2T M Q R S
]
private def sp18 : List (OrigSpec) := [
  .m3F M Q R S, .m3T M Q R S, .m3T M Q R T, .m2T M Q S T, .m2F M R S T, .m1F O Q R S, .m2F O Q R S, .m2T O Q R S,
  .m3F O Q R S, .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m3F O Q S T, .m3T O Q S T, .m2F O R S T, .m3F O R S T,
  .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K,
  .k5 A B D E L, .k5 A B D E M, .k5 A B D E O, .k5 A B D F J, .k5 A B D G I, .k5 A B D G L, .k5 A B D J K, .k5 A B D J L
]
private def sp19 : List (OrigSpec) := [
  .k5 A B D J M, .k5 A B E F G, .k5 A B E F I, .k5 A B E F K, .k5 A B E F L, .k5 A B E F O, .k5 A B E G I, .k5 A B E G L,
  .k5 A B E I L, .k5 A B E I O, .k5 A B E J L, .k5 A B E K L, .k5 A B E M Q, .k5 A B F G I, .k5 A B F I L, .k5 A B F I M,
  .k5 A B F I O, .k5 A B F K L, .k5 A B F L O, .k5 A B G I L, .k5 A B J K L, .k5 A D E F I, .k5 A D E F L, .k5 A D E G I,
  .k5 A D E G L, .k5 A D E L O, .k5 A D F G I, .k5 A D F I L, .k5 A D F J L, .k5 A D F L O, .k5 A D G I L, .k5 A D G I O
]
private def sp20 : List (OrigSpec) := [
  .k5 A D G L O, .k5 A D J K L, .k5 A D J K M, .k5 A D J K O, .k5 A D J L O, .k5 A D K O R, .k5 A D M O R, .k5 A E F G I,
  .k5 A E F I L, .k5 A E F I O, .k5 A E F K L, .k5 A E F K O, .k5 A E F L O, .k5 A E G I L, .k5 A E G K L, .k5 A E G L O,
  .k5 A E G M O, .k5 A E I K L, .k5 A E J K L, .k5 A E J K M, .k5 A E J K O, .k5 A E J M O, .k5 A E L M O, .k5 A F G I L,
  .k5 A F G I R, .k5 A F G K L, .k5 A F G Q R, .k5 A F I K L, .k5 A F I L O, .k5 A F I L Q, .k5 A F I L R, .k5 A F I L S
]
private def sp21 : List (OrigSpec) := [
  .k5 A F I R S, .k5 A F J K L, .k5 A F J O R, .k5 A F L O R, .k5 A G I M O, .k5 A G J K L, .k5 A G K M Q, .k5 A G K Q R,
  .k5 A I J K L, .k5 A I L R S, .k5 A J M R S, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F L, .k5 B D E G I,
  .k5 B D E G K, .k5 B D E G L, .k5 B D E J L, .k5 B D E J M, .k5 B D E J O, .k5 B D E J Q, .k5 B D E K L, .k5 B D E K M,
  .k5 B D E K O, .k5 B D E M O, .k5 B D E M Q, .k5 B D F G I, .k5 B D F I L, .k5 B D F J L, .k5 B D F L O, .k5 B D G I L
]
private def sp22 : List (OrigSpec) := [
  .k5 B D G J K, .k5 B D G L M, .k5 B D G L O, .k5 B D G M O, .k5 B D J K L, .k5 B D J K M, .k5 B D J K O, .k5 B D J M O,
  .k5 B D K M O, .k5 B D L M O, .k5 B D M O R, .k5 B D M O S, .k5 B E F G I, .k5 B E F I L, .k5 B E F J O, .k5 B E F K L,
  .k5 B E G I K, .k5 B E G I L, .k5 B E G I M, .k5 B E G I O, .k5 B E G J K, .k5 B E G K L, .k5 B E G L O, .k5 B E G L Q,
  .k5 B E G M O, .k5 B E G M Q, .k5 B E G O Q, .k5 B E I K L, .k5 B E J K L, .k5 B E J M O, .k5 B E K M O, .k5 B E L M O
]
private def sp23 : List (OrigSpec) := [
  .k5 B E M O S, .k5 B F G I L, .k5 B F G I O, .k5 B F G I Q, .k5 B F G I R, .k5 B F G K L, .k5 B F G L O, .k5 B F G L R,
  .k5 B F G M O, .k5 B F G O S, .k5 B F G Q S, .k5 B F I K L, .k5 B F I L M, .k5 B F I L O, .k5 B F I L R, .k5 B F I L S,
  .k5 B F I O S, .k5 B F I R S, .k5 B F J K L, .k5 B F J L O, .k5 B F J M O, .k5 B F J O R, .k5 B F J Q R, .k5 B F L M O,
  .k5 B F L O R, .k5 B F L O S, .k5 B F L R S, .k5 B G I L O, .k5 B G J K L, .k5 B G K O S, .k5 B G K Q S, .k5 B G K R S
]
private def sp24 : List (OrigSpec) := [
  .k5 B G L M O, .k5 B I J K L, .k5 B I K M O, .k5 B I K R S, .k5 B I L O Q, .k5 B I L Q S, .k5 B I L R S, .k5 B J K L O,
  .k5 B J K M O, .k5 B J M Q R, .k5 B K M O Q, .k5 B K Q R T, .k5 B K Q S T, .k5 B L M O S, .k5 D E J K L, .k5 D F G I K,
  .k5 D F G I L, .k5 D F G I O, .k5 D F J K L, .k5 D G J K L, .k5 D G L M O, .k5 D I J K L, .k5 D I J K O, .k5 D K O Q R,
  .k5 D K O Q T, .k5 D K Q R T, .k5 D M O R S, .k5 E F G I K, .k5 E F G I L, .k5 E F G I M, .k5 E F G I O, .k5 E F G K L
]
private def sp25 : List (OrigSpec) := [
  .k5 E F G L O, .k5 E F G L Q, .k5 E F G M O, .k5 E F G M Q, .k5 E F G O R, .k5 E F I K L, .k5 E F I L R, .k5 E F J K L,
  .k5 E F J M O, .k5 E F K Q S, .k5 E F L M O, .k5 E F L O R, .k5 E F L O S, .k5 E G I K L, .k5 E G I L O, .k5 E G J K L,
  .k5 E G J M O, .k5 E G J R S, .k5 E G K M O, .k5 E G K O R, .k5 E G K O S, .k5 E G K Q S, .k5 E G K R S, .k5 E G L M O,
  .k5 E G L M R, .k5 E G L O Q, .k5 E G L O R, .k5 E G L O S, .k5 E G L Q R, .k5 E G L Q S, .k5 E G L R S, .k5 E G M Q S
]
private def sp26 : List (OrigSpec) := [
  .k5 E I J K L, .k5 E I J K M, .k5 E I K R S, .k5 E I L M O, .k5 E I L O S, .k5 E I L R S, .k5 E I L S T, .k5 E I O R S,
  .k5 E I O S T, .k5 E J K L O, .k5 E J K L R, .k5 E J K L S, .k5 E J K M O, .k5 E J K M R, .k5 E J K M S, .k5 E J K O R,
  .k5 E J K O S, .k5 E J K R S, .k5 E J M O S, .k5 E J M Q R, .k5 E K M O Q, .k5 E K M Q R, .k5 E K M R S, .k5 E K Q R S,
  .k5 E K Q R T, .k5 E L M O S, .k5 E L O R S, .k5 E L O S T, .k5 E O Q R S, .k5 E O Q R T, .k5 F G I K L, .k5 F G I K M
]
private def sp27 : List (OrigSpec) := [
  .k5 F G I K O, .k5 F G I K R, .k5 F G I L O, .k5 F G I L Q, .k5 F G I L R, .k5 F G I M O, .k5 F G I M Q, .k5 F G I O Q,
  .k5 F G I O R, .k5 F G I O S, .k5 F G I Q R, .k5 F G I Q S, .k5 F G I R S, .k5 F G J K L, .k5 F G J M O, .k5 F G K M O,
  .k5 F G K M Q, .k5 F G K O R, .k5 F G K O S, .k5 F G K Q R, .k5 F G K Q S, .k5 F G K R S, .k5 F G L M O, .k5 F G L O Q,
  .k5 F G L O R, .k5 F G L O S, .k5 F G L Q R, .k5 F G L Q S, .k5 F G L R S, .k5 F G M O R, .k5 F G M R S, .k5 F I J K L
]
private def sp28 : List (OrigSpec) := [
  .k5 F I J K M, .k5 F I J M O, .k5 F I K M O, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I K O R, .k5 F I K O S,
  .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R S, .k5 F I L M O, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T,
  .k5 F I L Q R, .k5 F I L Q S, .k5 F I L R S, .k5 F I L S T, .k5 F I M Q R, .k5 F I M Q S, .k5 F I M R S, .k5 F I O Q R,
  .k5 F I O R S, .k5 F I Q R S, .k5 F J K M O, .k5 F J K M R, .k5 F J K O R, .k5 F J K R S, .k5 F J L M O, .k5 F J M O Q
]
private def sp29 : List (OrigSpec) := [
  .k5 F J M O R, .k5 F J M O S, .k5 F J M Q R, .k5 F J M R S, .k5 F K M O Q, .k5 F K M O R, .k5 F K M R S, .k5 F K O Q R,
  .k5 F K O Q S, .k5 F K O S T, .k5 F K Q R T, .k5 F K Q S T, .k5 F L M O Q, .k5 F L M O R, .k5 F L M O S, .k5 F L M R S,
  .k5 F L O Q R, .k5 F L O Q S, .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L Q R S, .k5 F L Q R T, .k5 F L Q S T,
  .k5 F M O Q R, .k5 F M Q R T, .k5 F O Q S T, .k5 G I J K L, .k5 G I J K M, .k5 G I L O R, .k5 G J K M O, .k5 G J K M R
]
private def sp30 : List (OrigSpec) := [
  .k5 G J K M S, .k5 G J K O R, .k5 G J K O S, .k5 G J K R S, .k5 G J K R T, .k5 G J K S T, .k5 G J L R S, .k5 G J M O Q,
  .k5 G J M O R, .k5 G J M O S, .k5 G J M Q R, .k5 G J M Q S, .k5 G J M R S, .k5 G J O Q R, .k5 G J O Q S, .k5 G J O R S,
  .k5 G J O R T, .k5 G J Q R S, .k5 G J Q R T, .k5 G K M O Q, .k5 G K M O R, .k5 G K M O S, .k5 G K M Q R, .k5 G K M Q S,
  .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q S, .k5 G K O Q T, .k5 G K O R S, .k5 G K Q R S, .k5 G K Q R T, .k5 G K Q S T
]
private def sp31 : List (OrigSpec) := [
  .k5 G L M O Q, .k5 G L M O R, .k5 G L M O S, .k5 G L M R S, .k5 G L O Q S, .k5 G L O R S, .k5 G M O R S, .k5 G M Q R S,
  .k5 G M Q R T, .k5 G M Q S T, .k5 G O Q R S, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S,
  .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J L M O,
  .k5 I J L O R, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M R S, .k5 I J O Q S, .k5 I J Q R S, .k5 I J Q R T
]
private def sp32 : List (OrigSpec) := [
  .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M O T, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M R S, .k5 I K M S T,
  .k5 I K O Q R, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T,
  .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M R S, .k5 I L M S T,
  .k5 I L O Q R, .k5 I L O Q S, .k5 I L O R S, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I M O R S
]
private def sp33 : List (OrigSpec) := [
  .k5 I M Q R S, .k5 I M Q R T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 J K M Q R, .k5 J K M R S, .k5 J K O R S,
  .k5 J M O Q S, .k5 J M O R S, .k5 J M O S T, .k5 J M Q R S, .k5 J M Q R T, .k5 J O Q R S, .k5 K M O Q R, .k5 K M O Q S,
  .k5 K M O R S, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K O Q R S, .k5 K O Q R T,
  .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T
]
private def sp34 : List (OrigSpec) := [
  .k5 L M Q S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k6 A B D F K Q, .k6 A B D F M O, .k6 A B D F M Q, .k6 A B D F M R,
  .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F O R, .k6 A B D F Q R, .k6 A B D F Q T, .k6 A B D F R T, .k6 A B D G J M, .k6 A B D G J Q,
  .k6 A B D G K Q, .k6 A B D J K M, .k6 A B D J K Q, .k6 A B D K M Q, .k6 A B D K Q R, .k6 A B D K Q T, .k6 A B D M O Q, .k6 A B D M O R,
  .k6 A B D M O T, .k6 A B D M Q R, .k6 A B D M Q T, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D O Q R, .k6 A B D O Q S
]
private def sp35 : List (OrigSpec) := [
  .k6 A B D O R S, .k6 A B D O S T, .k6 A B D Q R S, .k6 A B D Q R T, .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F J K, .k6 A B E F J M,
  .k6 A B E G J M, .k6 A B E G J Q, .k6 A B E J K Q, .k6 A B E J M R, .k6 A B E J O Q, .k6 A B E J Q R, .k6 A B E K Q R, .k6 A B E M O Q,
  .k6 A B F J K Q, .k6 A B F K Q R, .k6 A B J K M Q, .k6 A B M R S T, .k6 A B O Q S T, .k6 A B O R S T, .k6 A B Q R S T, .k6 A D E F G J,
  .k6 A D E G J M, .k6 A D E G J O, .k6 A D E G J Q, .k6 A D E J K Q, .k6 A D E K M Q, .k6 A D E K O Q, .k6 A D E K Q R, .k6 A D E K Q T
]
private def sp36 : List (OrigSpec) := [
  .k6 A D E M O Q, .k6 A D E M O R, .k6 A D E M Q R, .k6 A D E M Q T, .k6 A D E M R T, .k6 A D E O R S, .k6 A D E Q R S, .k6 A D E Q R T,
  .k6 A D E Q S T, .k6 A D E R S T, .k6 A D F J K Q, .k6 A D F K Q R, .k6 A D F K Q T, .k6 A D F R S T, .k6 A D G K O Q, .k6 A D J K M Q,
  .k6 A D J K M T, .k6 A D J K O Q, .k6 A D J K O S, .k6 A D J K O T, .k6 A D J K Q R, .k6 A D J K Q S, .k6 A D J K Q T, .k6 A D J K R S,
  .k6 A D J K R T, .k6 A D J K S T, .k6 A D J L M Q, .k6 A D J M O Q, .k6 A D J M O R, .k6 A D J M O S, .k6 A D J M Q R, .k6 A D J M Q T
]
private def sp37 : List (OrigSpec) := [
  .k6 A D J O Q R, .k6 A D J O Q T, .k6 A D J Q R S, .k6 A D J Q R T, .k6 A D J R S T, .k6 A D K M O Q, .k6 A D K R S T, .k6 A D M O Q R,
  .k6 A D M O Q T, .k6 A D M O R S, .k6 A D M O S T, .k6 A D M Q R S, .k6 A D M Q R T, .k6 A D M Q S T, .k6 A D M R S T, .k6 A D O Q S T,
  .k6 A D O R S T, .k6 A D Q R S T, .k6 A E F J O Q, .k6 A E F J Q R, .k6 A E G I O Q, .k6 A E G J M Q, .k6 A E G M Q R, .k6 A E J M O Q,
  .k6 A E J M O S, .k6 A E J M Q R, .k6 A E K R S T, .k6 A E Q R S T, .k6 A F G J M Q, .k6 A F G J M R, .k6 A F G J Q R, .k6 A F G K M T
]
private def sp38 : List (OrigSpec) := [
  .k6 A F G M Q T, .k6 A F J M O Q, .k6 A F Q R S T, .k6 A G J M S T, .k6 A G M O S T, .k6 A I O R S T, .k6 A J M Q S T, .k6 A J M R S T,
  .k6 A J O R S T, .k6 A K M Q R S, .k6 A M O R S T, .k6 A M Q R S T, .k6 B D F J K Q, .k6 B D F K Q R, .k6 B D F K Q T, .k6 B D F M O Q,
  .k6 B D F M Q T, .k6 B D F R S T, .k6 B D G K M T, .k6 B D J K M O, .k6 B D J K M Q, .k6 B D J K M S, .k6 B D J K M T, .k6 B D J K O Q,
  .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K Q T, .k6 B D J L M Q, .k6 B D J M O Q, .k6 B D J M O R, .k6 B D J M O S, .k6 B D J M Q R
]
private def sp39 : List (OrigSpec) := [
  .k6 B D J M Q T, .k6 B D J M R S, .k6 B D J O Q R, .k6 B D J O Q T, .k6 B D J Q R S, .k6 B D J Q R T, .k6 B D J R S T, .k6 B D K L O Q,
  .k6 B D K R S T, .k6 B D M O Q R, .k6 B D M O Q T, .k6 B D M Q R T, .k6 B D M R S T, .k6 B D O Q S T, .k6 B D O R S T, .k6 B D Q R S T,
  .k6 B E F G J M, .k6 B E F G J Q, .k6 B E F G K M, .k6 B E F I J Q, .k6 B E F I K M, .k6 B E F J K M, .k6 B E F J K Q, .k6 B E F J M Q,
  .k6 B E F L O R, .k6 B E G I L M, .k6 B E G I L O, .k6 B E G J M O, .k6 B E G J M Q, .k6 B E G J M R, .k6 B E G J Q R, .k6 B E G K Q R
]
private def sp40 : List (OrigSpec) := [
  .k6 B E G K Q T, .k6 B E G M O R, .k6 B E G M Q R, .k6 B E J K Q R, .k6 B E J K Q T, .k6 B F G J Q R, .k6 B F G L M Q, .k6 B F I K M Q,
  .k6 B F J K Q R, .k6 B F J L M Q, .k6 B F Q R S T, .k6 B J K M O Q, .k6 B J K M Q R, .k6 B J K Q S T, .k6 B J O R S T, .k6 B M O Q S T,
  .k6 B M Q R S T, .k6 D E F G J M, .k6 D E F G J O, .k6 D E F G J Q, .k6 D E F G J R, .k6 D E F G J S, .k6 D E F G J T, .k6 D E F G K M,
  .k6 D E F G K O, .k6 D E F G K Q, .k6 D E F G K R, .k6 D E F G L M, .k6 D E F G M Q, .k6 D E F G O Q, .k6 D E F G Q R, .k6 D E F I J Q
]
private def sp41 : List (OrigSpec) := [
  .k6 D E F I J T, .k6 D E F I K M, .k6 D E F I K Q, .k6 D E F I L M, .k6 D E F I L Q, .k6 D E F J K M, .k6 D E F J K Q, .k6 D E F J Q R,
  .k6 D E F K M Q, .k6 D E F K M R, .k6 D E F K M T, .k6 D E F L M Q, .k6 D E G I J Q, .k6 D E G I K M, .k6 D E G I K O, .k6 D E G I K Q,
  .k6 D E G I K R, .k6 D E G I K S, .k6 D E G I M Q, .k6 D E G I O Q, .k6 D E G I Q R, .k6 D E G J M O, .k6 D E G J M Q, .k6 D E G J M R,
  .k6 D E G J M T, .k6 D E G J O Q, .k6 D E G J Q R, .k6 D E G J Q T, .k6 D E G J R T, .k6 D E G K M O, .k6 D E G K M Q, .k6 D E G K M R
]
private def sp42 : List (OrigSpec) := [
  .k6 D E G K O Q, .k6 D E G K O R, .k6 D E G K Q R, .k6 D E G L M Q, .k6 D E G L M R, .k6 D E G L Q R, .k6 D E G M O Q, .k6 D E G M O R,
  .k6 D E G M O S, .k6 D E G M O T, .k6 D E G M Q R, .k6 D E G M Q T, .k6 D E G R S T, .k6 D E J K M Q, .k6 D E J K M T, .k6 D E J K O Q,
  .k6 D E J K O S, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J K Q T, .k6 D E J L M Q, .k6 D E J M O Q, .k6 D E J M O R, .k6 D E J M Q R,
  .k6 D E J M Q T, .k6 D E J O Q R, .k6 D E J O Q T, .k6 D E J Q R S, .k6 D E J Q R T, .k6 D E J R S T, .k6 D E K L O S, .k6 D E K M O Q
]
private def sp43 : List (OrigSpec) := [
  .k6 D E K R S T, .k6 D E M O Q R, .k6 D E M O Q T, .k6 D E M O S T, .k6 D E M Q R T, .k6 D E M Q S T, .k6 D E M R S T, .k6 D E O Q S T,
  .k6 D E O R S T, .k6 D E Q R S T, .k6 D F G J M O, .k6 D F G J M Q, .k6 D F G J M T, .k6 D F G J O Q, .k6 D F G J O R, .k6 D F G J Q R,
  .k6 D F G K M O, .k6 D F G K M Q, .k6 D F G K M R, .k6 D F G K M T, .k6 D F G K O Q, .k6 D F G K Q R, .k6 D F G L M Q, .k6 D F G L Q R,
  .k6 D F G M O R, .k6 D F G M Q R, .k6 D F I J M R, .k6 D F I K M T, .k6 D F I K O Q, .k6 D F I K O R, .k6 D F I K Q T, .k6 D F J K M Q
]
private def sp44 : List (OrigSpec) := [
  .k6 D F J K M R, .k6 D F J K O Q, .k6 D F J K Q R, .k6 D F J K Q T, .k6 D F J L M Q, .k6 D F J M O Q, .k6 D F J M Q R, .k6 D F J O Q T,
  .k6 D F J Q R T, .k6 D F K L O Q, .k6 D F L M Q R, .k6 D F M O Q R, .k6 D F M O Q T, .k6 D F M Q R T, .k6 D F O Q S T, .k6 D F O R S T,
  .k6 D F Q R S T, .k6 D G I K M Q, .k6 D G I K M R, .k6 D G I K M T, .k6 D G I K O Q, .k6 D G I K O R, .k6 D G I K Q R, .k6 D G I K Q T,
  .k6 D G I L M Q, .k6 D G I L O Q, .k6 D G I M Q R, .k6 D G I O S T, .k6 D G I R S T, .k6 D G K M O Q, .k6 D G K M Q R, .k6 D G K M Q T
]
private def sp45 : List (OrigSpec) := [
  .k6 D G K M S T, .k6 D G M Q S T, .k6 D G Q R S T, .k6 D I Q R S T, .k6 D J K M O Q, .k6 D J K M O R, .k6 D J K M O S, .k6 D J K M O T,
  .k6 D J K M Q R, .k6 D J K M Q T, .k6 D J K M R T, .k6 D J K M S T, .k6 D J K O Q R, .k6 D J K O Q T, .k6 D J K O R S, .k6 D J K O S T,
  .k6 D J K Q R T, .k6 D J K Q S T, .k6 D J K R S T, .k6 D J L M Q R, .k6 D J M O Q R, .k6 D J M O Q S, .k6 D J M O Q T, .k6 D J M O R S,
  .k6 D J M O S T, .k6 D J M Q R S, .k6 D J M Q R T, .k6 D J M Q S T, .k6 D J M R S T, .k6 D J O Q S T, .k6 D J O R S T, .k6 D J Q R S T
]
private def sp46 : List (OrigSpec) := [
  .k6 D K L O Q R, .k6 D K M R S T, .k6 D K O R S T, .k6 D M O Q S T, .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G J M O, .k6 E F G J M Q,
  .k6 E F G J M R, .k6 E F G J O Q, .k6 E F G J Q R, .k6 E F G J Q T, .k6 E F G K M O, .k6 E F G K M Q, .k6 E F G K O Q, .k6 E F G M O R,
  .k6 E F G Q R T, .k6 E F I K M Q, .k6 E F I K Q R, .k6 E F I L M Q, .k6 E F I L O Q, .k6 E F J K M Q, .k6 E F J K O Q, .k6 E F J K Q R,
  .k6 E F J K Q T, .k6 E F J L M Q, .k6 E F J M O Q, .k6 E F J M Q R, .k6 E G I K M Q, .k6 E G I K Q R, .k6 E G I L O Q, .k6 E G I R S T
]
private def sp47 : List (OrigSpec) := [
  .k6 E G L O Q T, .k6 E J K M Q T, .k6 E J K Q S T, .k6 E J L M Q R, .k6 E J L Q S T, .k6 E J Q R S T, .k6 E K L O Q R, .k6 E K M R S T,
  .k6 E K O R S T, .k6 E M O Q S T, .k6 E M O R S T, .k6 E M Q R S T, .k6 F G K M O Q, .k6 F J L M Q R, .k6 F J Q R S T, .k6 F K M R S T,
  .k6 F K O R S T, .k6 F L O R S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 F O Q R S T, .k6 G I M Q R T, .k6 G J Q R S T, .k6 G K Q R S T,
  .k6 I K Q R S T, .k6 I L O R S T, .k6 J K M Q R T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J L O Q S T, .k6 J M Q R S T, .k6 K L O Q S T
]
private def sp48 : List (OrigSpec) := [
  .k6 K L O R S T, .k6 K L Q R S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G B D E F, .j44 A G D E B F, .j44 A J B D E F, .j44 A J B D E G,
  .j44 A J B D E I, .j44 A J B D F G, .j44 A J B D F I, .j44 A J B E F G, .j44 A J D E B F, .j44 A J D F B E, .j35 A J B E F G, .j35 A J D B D G,
  .j35 A J D B E F, .j35 A J D B E G, .j35 A J D B F G, .j35 A J D D E G, .j35 A J D D F G, .j35 A J D E F G, .j44 A K B E F G, .j44 A L B D E F,
  .j44 A L B J E F, .j44 A L D E B F, .j44 A L D J B E, .j44 A L D J B F, .j44 A L D J E F, .j44 A L E J B F, .j44 A L F J B E, .j44 A M B D G J
]
private def sp49 : List (OrigSpec) := [
  .j35 A M B D G K, .j35 A M D B D K, .j35 A M D B E F, .j35 A M D B E J, .j35 A M D B F J, .j35 A M D D G K, .j35 A M D D J K, .j35 A M D D K L,
  .j35 A M D E F J, .j35 A M D E F L, .j35 A M D E G J, .j35 A M D E J K, .j35 A M D F G J, .j35 A M D F G K, .j35 A M D G I L, .j44 A O B D G J,
  .j44 A O D M E G, .j44 A O D M G K, .j44 A O E K D M, .j44 A O F J I L, .j44 A O G J D M, .j35 A O B D F M, .j35 A O B E G J, .j35 A O D B E F,
  .j35 A O D B E J, .j35 A O D D E M, .j35 A O D E F J, .j35 A O D E K M, .j35 A O D F G J, .j35 A O M D J K, .j44 A Q D M B D, .j44 A Q D M F J
]
private def sp50 : List (OrigSpec) := [
  .j44 A Q D M G J, .j35 A Q B D F K, .j35 A Q B D J K, .j35 A Q B D M O, .j35 A Q B E F J, .j35 A Q B E G J, .j35 A Q D B E F, .j35 A Q D B E J,
  .j35 A Q D B E K, .j35 A Q D B F J, .j35 A Q D B F L, .j35 A Q D B J K, .j35 A Q D D F K, .j35 A Q D D J K, .j35 A Q D D M O, .j35 A Q D E F J,
  .j35 A Q D E G J, .j35 A Q D E J K, .j35 A Q D F G J, .j35 A Q D F I J, .j35 A Q D F J K, .j35 A Q D G I K, .j35 A Q E D J K, .j35 A Q E D M O,
  .j35 A Q F D J K, .j35 A Q F D M O, .j35 A Q F E G J, .j35 A Q M B D F, .j35 A Q M B D K, .j35 A Q M B D L, .j35 A Q M D E K, .j35 A Q M D J K
]
private def sp51 : List (OrigSpec) := [
  .j44 A R D G L M, .j44 A R M Q D M, .j44 B G D E E F, .j44 B I F G D F, .j44 B I F G E F, .j44 B J D E E F, .j44 B J D E E G, .j44 B J D E F G,
  .j44 B J D E F I, .j44 B J D F E G, .j35 B J D E F G, .j35 B J D E F I, .j35 B J D E G I, .j44 B L D J E F, .j44 B L D J E G, .j44 B L D J F G,
  .j44 B L D J F I, .j44 B L D K E G, .j44 B L D K F G, .j44 B L E J F G, .j44 B L F J E G, .j44 B L F K E G, .j44 B L J K E F, .j44 B L J K E G,
  .j44 B L J K E I, .j44 B L J K F G, .j44 B L J K F I, .j35 B L J E F G, .j35 B L J E F I, .j44 B M D E F J, .j44 B M D E G J, .j44 B M D E G K
]
private def sp52 : List (OrigSpec) := [
  .j44 B M D E I J, .j44 B M D E I K, .j44 B M D E I L, .j44 B M D J E G, .j44 B M D J F I, .j44 B M D J F L, .j44 B M D K F I, .j44 B M E G F K,
  .j44 B M E J F I, .j44 B M E J F K, .j44 B M E K F I, .j44 B M J K F I, .j44 B M J K F L, .j35 B M D D J K, .j35 B M D E F J, .j35 B M D E G J,
  .j35 B M D E G K, .j35 B M D E G L, .j35 B M D E I J, .j35 B M D E I K, .j35 B M D F G J, .j35 B M D F G K, .j35 B M D F I J, .j35 B M D F I K,
  .j35 B M D G I K, .j35 B M F D J K, .j35 B M K E F G, .j35 B M K E F I, .j44 B O D E G J, .j44 B O D E I L, .j44 B O D M E J, .j44 B O D M G I
]
private def sp53 : List (OrigSpec) := [
  .j44 B O D M J K, .j44 B O J K E G, .j35 B O D E F J, .j35 B O D E G J, .j35 B O D E G K, .j35 B O D E G L, .j35 B O D E G M, .j35 B O D E J M,
  .j35 B O D F G J, .j35 B O D F G K, .j35 B O D F I J, .j35 B O D F I K, .j35 B O D G I K, .j35 B O M E G L, .j44 B Q D E F J, .j44 B Q D E G J,
  .j44 B Q D E I J, .j44 B Q I M F K, .j44 B Q M O J K, .j35 B Q D D J K, .j35 B Q D E G J, .j35 B Q D E G K, .j35 B Q D E J K, .j35 B Q D E K M,
  .j35 B Q D F G J, .j35 B Q D F G O, .j35 B Q D F I J, .j35 B Q D F I K, .j35 B Q D F J K, .j35 B Q D F L M, .j35 B Q D F L O, .j35 B Q D G I M
]
private def sp54 : List (OrigSpec) := [
  .j35 B Q D J K M, .j35 B Q D J K O, .j35 B Q D J L M, .j35 B Q F D J K, .j35 B Q J D J K, .j35 B Q M D J K, .j35 B Q O D J K, .j35 B Q O F G K,
  .j44 B R F J D F, .j35 B R D E G J, .j35 B R D E G K, .j35 B R D E I K, .j35 B R D E J M, .j35 B R D E J Q, .j35 B R D E K M, .j35 B R D E K O,
  .j35 B R D E K Q, .j35 B R D E M O, .j35 B R D E M Q, .j35 B R D F G J, .j35 B R D F G K, .j35 B R D F I K, .j35 B R D F J Q, .j35 B R D G J Q,
  .j35 B R D G M O, .j35 B R D I K Q, .j35 B R D J K Q, .j35 B R D L M Q, .j35 B R D M O Q, .j35 B R M D J K, .j35 B R O D J K, .j35 B R Q D F K
]
private def sp55 : List (OrigSpec) := [
  .j35 B R Q D G M, .j35 B R Q D J K, .j35 B R Q D J L, .j35 B R Q D J M, .j35 B R Q D L M, .j35 B R Q D M O, .j35 B R Q E J M, .j35 B R Q J M O,
  .j35 B R Q K M O, .j44 D I F G E F, .j35 D J E E F G, .j35 D J F E G I, .j44 D K E J F G, .j44 D L F J E G, .j44 D L F J E I, .j44 D L F K E G,
  .j44 D L F K E I, .j44 D L J K E G, .j44 D L J K F G, .j35 D L J E F G, .j35 D L K E F G, .j35 D L K E F I, .j44 D M F J J K, .j44 D M F K E G,
  .j44 D M F K G L, .j35 D M E F G K, .j35 D M F E G J, .j35 D M F E G K, .j35 D M F E J K, .j35 D M J E F I, .j35 D M J E F L, .j35 D M J E G I
]
private def sp56 : List (OrigSpec) := [
  .j35 D M J F G K, .j35 D M J F G L, .j35 D M K E F I, .j44 D O F J E K, .j44 D O F L E I, .j44 D O F M J K, .j44 D O G M E L, .j44 D O J L E I,
  .j44 D O J M E I, .j44 D O J M E L, .j44 D O L M E I, .j35 D O E F G K, .j35 D O F E G J, .j35 D O F F J K, .j35 D O F G K M, .j35 D O F J K M,
  .j35 D O K J K M, .j35 D O M E F K, .j35 D O M E F L, .j35 D O M E G I, .j35 D O M E G J, .j35 D O M E G K, .j35 D O M E I K, .j35 D O M E I L,
  .j35 D O M E J K, .j35 D O M F G J, .j35 D O M F G K, .j35 D O M F J K, .j35 D O M G I K, .j35 D O M G I L, .j44 D Q F J E K, .j44 D Q F J G K
]
private def sp57 : List (OrigSpec) := [
  .j44 D Q F J J K, .j44 D Q F M J K, .j44 D Q F O G K, .j44 D Q F O J K, .j44 D Q K M J K, .j44 D Q M O E K, .j44 D Q M O G K, .j44 D Q M O J K,
  .j35 D Q E E J K, .j35 D Q E E M O, .j35 D Q E F J K, .j35 D Q E J K M, .j35 D Q E J L M, .j35 D Q E J M O, .j35 D Q F E G J, .j35 D Q F E L M,
  .j35 D Q F G K M, .j35 D Q F G K O, .j35 D Q F J K M, .j35 D Q F J K O, .j35 D Q F J L M, .j35 D Q F J M O, .j35 D Q M E F G, .j35 D Q M E G I,
  .j35 D Q M E G J, .j35 D Q M E G L, .j35 D Q M E J K, .j35 D Q M F G J, .j35 D Q M F G K, .j35 D Q M F G L, .j35 D Q M F G O, .j35 D Q M F J K
]
private def sp58 : List (OrigSpec) := [
  .j35 D Q M G I K, .j35 D Q M G I L, .j35 D Q M G I O, .j35 D Q M J K O, .j35 D Q M J M O, .j35 D Q M K L O, .j35 D Q O E G I, .j35 D Q O E G K,
  .j35 D Q O E I K, .j35 D Q O F G K, .j35 D Q O F J K, .j35 D Q O G I K, .j44 D R F J G K, .j44 D R F J J Q, .j44 D R F K G L, .j44 D R F K M O,
  .j44 D R F M G L, .j44 D R F M J K, .j44 D R F O G K, .j44 D R F O J K, .j44 D R F Q J K, .j44 D R F Q M O, .j44 D R M O J K, .j44 D R M Q G I,
  .j44 D R M Q J K, .j44 D R M Q J O, .j44 D R O Q J K, .j35 D R E J K Q, .j35 D R E J M Q, .j35 D R F J K Q, .j35 D R F J M O, .j35 D R F J M Q
]
private def sp59 : List (OrigSpec) := [
  .j35 D R K E L M, .j35 D R K F L M, .j35 D R K G I M, .j35 D R K J M O, .j35 D R M E G I, .j35 D R M F G L, .j35 D R M J K Q, .j35 D R M J O Q,
  .j35 D R O E G J, .j35 D R O E G K, .j35 D R O F J K, .j35 D R O J K Q, .j35 D R O J M Q, .j35 D R Q E F I, .j35 D R Q E G I, .j35 D R Q E G J,
  .j35 D R Q E G K, .j35 D R Q E G L, .j35 D R Q E G M, .j35 D R Q E J K, .j35 D R Q E J M, .j35 D R Q E K O, .j35 D R Q E L M, .j35 D R Q E M O,
  .j35 D R Q F G J, .j35 D R Q F G K, .j35 D R Q F G L, .j35 D R Q F G M, .j35 D R Q F I K, .j35 D R Q F J K, .j35 D R Q F J L, .j35 D R Q F J M
]
private def sp60 : List (OrigSpec) := [
  .j35 D R Q F L M, .j35 D R Q F L O, .j35 D R Q G I K, .j35 D R Q G I M, .j35 D R Q G I O, .j35 D R Q G K M, .j35 D R Q G L M, .j35 D R Q G L O,
  .j35 D R Q I M O, .j35 D R Q J K M, .j35 D R Q J K O, .j35 D R Q J K Q, .j35 D R Q J L M, .j35 D R Q J M O, .j35 D R Q K L O, .j35 D R Q K M O,
  .j44 D S K Q Q R, .j44 D S O Q Q R, .j44 D S Q R J K, .j35 D S M J O Q, .j35 D S O J K Q, .j35 D S Q J K O, .j35 D S Q K L O, .j35 D S R E M O,
  .j35 D S R G M O, .j35 D S R J K M, .j35 D S R J K O, .j35 D S R J K Q, .j35 D S R J M O, .j35 D S R J M Q, .j35 D S R J O Q, .j35 D S R K L O
]
private def sp61 : List (OrigSpec) := [
  .j35 D T F Q R S, .j44 E L G K F I, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K G I, .j44 E M G I F L, .j44 E M G K F L, .j44 E M J K F G,
  .j44 E M J K F I, .j44 E M J K F L, .j44 E M J K G I, .j44 E M J K G L, .j35 E M J F G J, .j35 E M J F G K, .j35 E M J F I K, .j35 E M J F I L,
  .j35 E M J G I K, .j44 E O F M G J, .j44 E O F M I K, .j44 E O G I F L, .j44 E O G L F I, .j44 E O G M F K, .j44 E O G M F L, .j44 E O I K F L,
  .j44 E O J K F I, .j44 E O J K F L, .j44 E O J K G I, .j44 E O J K G L, .j44 E O J K I L, .j44 E O J M F I, .j44 E O J M F L, .j44 E O J M G I
]
private def sp62 : List (OrigSpec) := [
  .j44 E O J M G L, .j44 E O J M I K, .j44 E O J M I L, .j44 E O K M F L, .j44 E O K M G L, .j44 E O L M F I, .j35 E O J F I K, .j35 E O M F G J,
  .j35 E O M F G K, .j35 E O M F I J, .j35 E O M F I K, .j35 E O M F I L, .j35 E O M G I K, .j35 E O M G I L, .j44 E Q F J G K, .j44 E Q F M G J,
  .j44 E Q F O G K, .j44 E Q G I F L, .j44 E Q G K F L, .j44 E Q G K I L, .j44 E Q G K I O, .j44 E Q G M F L, .j44 E Q G O F L, .j44 E Q I K F L,
  .j44 E Q I K F O, .j44 E Q J M F I, .j44 E Q J O F L, .j44 E Q J O G I, .j44 E Q K M F L, .j44 E Q K M F O, .j44 E Q K O F I, .j44 E Q K O F L
]
private def sp63 : List (OrigSpec) := [
  .j44 E Q K O G L, .j44 E Q M O F K, .j44 E Q M O F L, .j44 E Q M O G I, .j35 E Q J F G M, .j35 E Q J F I K, .j35 E Q J F I M, .j35 E Q J F L M,
  .j35 E Q J F L O, .j35 E Q J G I K, .j35 E Q J G I M, .j35 E Q J G L M, .j35 E Q J G L O, .j35 E Q K F G J, .j35 E Q K F G M, .j35 E Q M F G J,
  .j35 E Q M F G K, .j35 E Q M F G O, .j35 E Q M F I L, .j35 E Q M F L O, .j35 E Q M G I K, .j35 E Q M J K O, .j35 E Q M J L O, .j35 E Q M K L O,
  .j35 E Q O F G J, .j35 E Q O F G K, .j35 E Q O F I K, .j35 E Q O G I K, .j35 E Q O G I L, .j44 E R F Q G K, .j44 E R F Q G M, .j44 E R F Q J K
]
private def sp64 : List (OrigSpec) := [
  .j44 E R F Q L M, .j44 E R J M G I, .j44 E R J M G K, .j44 E R J M G L, .j44 E R J O G I, .j44 E R J O G K, .j44 E R J O G L, .j44 E R J Q G I,
  .j44 E R J Q G K, .j44 E R J Q G L, .j44 E R M O F I, .j44 E R M O K L, .j35 E R J G I K, .j35 E R K G I M, .j35 E R M J K Q, .j35 E R O G K M,
  .j35 E R O J K Q, .j35 E R Q F G J, .j35 E R Q F G K, .j35 E R Q F I K, .j35 E R Q F I L, .j35 E R Q F J K, .j35 E R Q F J L, .j35 E R Q F J M,
  .j35 E R Q F L M, .j35 E R Q F L O, .j35 E R Q G I L, .j35 E R Q G L M, .j35 E R Q J K M, .j35 E R Q J L M, .j35 E R Q J L O, .j35 E R Q J M O
]
private def sp65 : List (OrigSpec) := [
  .j35 E R Q K L O, .j44 E S Q R G L, .j35 E S Q K L O, .j35 E S R J K O, .j35 E S R J K Q, .j35 E S R J M Q, .j35 E S R K L O, .j44 F M J K G L,
  .j44 F M J K I L, .j44 F O J K I L, .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I J, .j44 F O J M I L, .j44 F O K M I L, .j44 F Q G K I L,
  .j44 F Q G K I O, .j44 F Q J M G K, .j44 F Q J M L O, .j44 F Q J O G K, .j44 F Q K M L O, .j44 F Q L O G J, .j44 F Q M O G K, .j35 F Q J I L M,
  .j35 F Q J I L O, .j35 F Q K G L M, .j35 F Q K J K M, .j35 F Q K J L M, .j35 F Q M G K M, .j35 F Q M J K O, .j35 F Q O J K M, .j44 F R G L L O
]
private def sp66 : List (OrigSpec) := [
  .j44 F R J K L O, .j44 F R J M G L, .j44 F R J O G K, .j44 F R J O G L, .j44 F R J Q G K, .j44 F R J Q G L, .j44 F R J Q L M, .j44 F R J Q L O,
  .j44 F R K Q L O, .j44 F R M O J K, .j44 F R M Q G K, .j44 F R M Q J K, .j44 F R O Q J K, .j35 F R M G K Q, .j35 F R M J K Q, .j35 F R M J O Q,
  .j35 F R O J K Q, .j35 F R O J M Q, .j35 F R Q G K Q, .j35 F R Q G L M, .j35 F R Q G L O, .j35 F R Q G M O, .j35 F R Q J K M, .j35 F R Q J K O,
  .j35 F R Q J L M, .j35 F R Q J L O, .j35 F R Q J M O, .j35 F R Q K L O, .j35 F R Q K M O, .j35 F S R J K Q, .j35 F S R K L O, .j35 F S R K M O
]
private def sp67 : List (OrigSpec) := [
  .j44 F T L O O Q, .j35 F T M J K M, .j35 F T M J K Q, .j35 F T M J O Q, .j35 F T M J Q R, .j35 F T M K R S, .j35 F T M Q R S, .j35 F T Q J K M,
  .j35 F T Q J K Q, .j35 F T Q J M O, .j35 F T Q J M R, .j35 F T Q J R S, .j35 F T Q K R S, .j35 F T Q L R S, .j35 F T Q M R S, .j35 F T Q O R S,
  .j35 F T R J M Q, .j35 F T R J Q S, .j35 F T R M Q S, .j35 F T R O Q S, .j44 G L J K I K, .j44 G M J K I L, .j44 G M J K K L, .j44 G O J K I L,
  .j44 G O J K K L, .j44 G O J M I K, .j44 G O J M I L, .j44 G O K M I L, .j44 G O L M I L, .j35 G O J I K M, .j44 G Q J M I K, .j44 G Q J M I L
]
private def sp68 : List (OrigSpec) := [
  .j44 G Q J M I O, .j44 G Q J M K O, .j44 G Q J M L O, .j44 G Q J O I K, .j44 G Q J O I L, .j44 G Q K M I L, .j44 G Q K M I O, .j44 G Q K M L O,
  .j44 G Q K M M O, .j44 G Q M O I K, .j44 G Q M O I L, .j35 G Q J I K M, .j35 G Q J I K O, .j35 G Q J I L M, .j35 G Q J I L O, .j35 G Q M I L O,
  .j44 G R J K I L, .j44 G R J K I M, .j44 G R J K I O, .j44 G R J K L M, .j44 G R J K L O, .j44 G R J K M O, .j44 G R J M I K, .j44 G R J M I L,
  .j44 G R J M I O, .j44 G R J M I Q, .j44 G R J M K Q, .j44 G R J M L O, .j44 G R J M L Q, .j44 G R J M O Q, .j44 G R J O I K, .j44 G R J O I L
]
private def sp69 : List (OrigSpec) := [
  .j44 G R J O I M, .j44 G R J O I Q, .j44 G R J O K Q, .j44 G R J O L Q, .j44 G R J Q I K, .j44 G R J Q I L, .j44 G R J Q I M, .j44 G R J Q I O,
  .j44 G R J Q L M, .j44 G R J Q L O, .j44 G R K M L O, .j44 G R K M L Q, .j44 G R K O I L, .j44 G R K O L Q, .j44 G R M O I L, .j44 G R M Q I L,
  .j35 G R J I K M, .j35 G R J I K Q, .j35 G R J I L O, .j35 G R J I L Q, .j35 G R J L M Q, .j35 G R Q I J O, .j35 G R Q I L O, .j35 G R Q I M O,
  .j44 G S J K I M, .j44 G S J O I L, .j44 G S J O I R, .j44 G S J Q I L, .j44 G S J Q L O, .j44 G S J R I L, .j44 G S J R L O, .j44 G S J R M O
]
private def sp70 : List (OrigSpec) := [
  .j44 G S K M L Q, .j44 G S K O I L, .j44 G S K Q I L, .j44 G S K Q L O, .j44 G S K Q M O, .j44 G S K Q O R, .j44 G S K R I L, .j44 G S K R L M,
  .j44 G S K R L O, .j44 G S K R L Q, .j44 G S K R M O, .j44 G S L R I O, .j44 G S M Q I L, .j44 G S Q R I L, .j35 G S J I L O, .j35 G S R I K Q,
  .j35 G S R I L O, .j35 G T J I K Q, .j35 G T J M Q R, .j35 G T J Q R S, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I Q K O L O, .j44 I R J K L O,
  .j44 I R J K M O, .j44 I R J M L Q, .j44 I R J O L Q, .j44 I R J O M Q, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K M L Q
]
private def sp71 : List (OrigSpec) := [
  .j44 I R K Q L O, .j44 I S J R L O, .j44 I S K M L Q, .j44 I S K O L Q, .j44 I S K O O R, .j44 I S K Q L O, .j44 I S K Q M O, .j44 I S K Q O R,
  .j44 I S K R L O, .j44 I S K R L Q, .j44 I S K R M O, .j44 I S K R M Q, .j44 I S K R O Q, .j44 I S L O L Q, .j44 I S M R L O, .j44 I T K Q R S,
  .j44 I T K R O S, .j44 I T M Q R S, .j44 I T Q R O S, .j35 I T J O R S, .j44 J R M Q L O, .j44 J S M O K Q, .j44 J S M Q K M, .j44 J S M R K Q,
  .j44 J S M R L O, .j44 J S M R L Q, .j44 J S M R O Q, .j44 J S O R K Q, .j44 J S Q R K M, .j44 J S Q R K O, .j44 J S Q R M O, .j44 J S Q R M Q
]
private def sp72 : List (OrigSpec) := [
  .j44 J T M O Q R, .j44 J T M O Q S, .j44 J T M O R S, .j44 J T M Q R S, .j44 J T M R O S, .j44 J T M R Q S, .j44 J T Q R O S, .j35 J T M O Q R,
  .j35 J T M Q R S, .j35 J T Q L M Q, .j35 J T Q O R S, .j44 K R M Q L M, .j44 K R M Q L O, .j44 K R O Q M O, .j35 K R M L M Q, .j35 K R M L O Q,
  .j35 K R Q L M Q, .j35 K R Q L O Q, .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O,
  .j44 K S M R L Q, .j44 K S O Q L R, .j44 K S Q R L O, .j44 K S Q R M O, .j44 K S Q R M Q, .j35 K S Q O Q R, .j35 K S R L O Q, .j35 K S R M O Q
]
private def sp73 : List (OrigSpec) := [
  .j44 K T M O R S, .j44 K T M Q L S, .j44 K T M Q O S, .j44 K T M Q R S, .j44 K T M R L S, .j44 K T M R O S, .j44 K T M R R S, .j44 K T O Q L S,
  .j44 K T O Q R S, .j44 K T Q R L O, .j44 K T Q R L S, .j44 K T Q R O Q, .j44 K T Q R O S, .j44 K T Q R R S, .j44 K T Q S L O, .j44 K T Q S M O,
  .j35 K T M L R S, .j35 K T M O R S, .j35 K T O L R S, .j35 K T Q L R S, .j35 K T Q M O S, .j35 K T Q M Q R, .j35 K T Q M R S, .j35 K T Q O R S,
  .j35 K T R M O S, .j44 L T M O Q S, .j44 L T M Q R S, .j44 L T Q S O Q, .j44 M T Q R O S, .j44 M T Q R R S, .j35 M T O Q R S, .j35 M T Q O R S
]
private def sp74 : List (OrigSpec) := [
  .j35 M T R O Q S, .j44 O T Q R R S, .j44 O T Q S R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))) (.node (.node (.leaf sp13) (.leaf sp14)) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))))) (.node (.node (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))))) (.node (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31)))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))))))) (.node (.node (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))))) (.node (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.node (.leaf sp49) (.leaf sp50)))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.node (.leaf sp54) (.leaf sp55)))))) (.node (.node (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))) (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.node (.leaf sp63) (.leaf sp64))))) (.node (.node (.node (.leaf sp65) (.leaf sp66)) (.node (.leaf sp67) (.node (.leaf sp68) (.leaf sp69)))) (.node (.node (.leaf sp70) (.leaf sp71)) (.node (.leaf sp72) (.node (.leaf sp73) (.leaf sp74)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,N O Q R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k B O F,k F F G,k E E Q,k A A K,k B O E,k G R A,k G T I,k G O S,k E I O,k D D G,k D D I,k E Q T,k F B G,k A Q S,k J R L,k G Q M,k D O Q,k E R M,k J D B]), ([P O Q T,P B E F,N E G I,P G J O,P G J M,P M O Q],[k A A B,k A A J,k A A L,k E E Q,k D O Q,k J A J,k J D B,k G L L,k F O G,k F T J,k J O S,k I L Q,k I D T,k D J E]),
  ([P A B E,P J K R,N F Q R,P E J M,P B E F,P Q R S,P D F M,P D M O,P F J M,N A D E],[k A A B,k A A G,k A A I,k A A J,k A A O,k A O I,k F J F,k A A R,k E D A,k A A E,k E E F,k F F G,k K G L,k A S R,k F G I,k D Q K,k A M G,k J K M,k F O S,k A F K,k I G E,k I E A,k K A Q,k D S L]), ([N A D M,N D Q R,P J K R,P A E F,P F J M,P D F M],[k A A B,k A A G,k A A J,k I E G,k A E G,k E D A,k E E F,k D K J,k J K M,k A M G]),
  ([N E F G,N E G I,P Q R S,P G J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E D D,k D L F,k D R L,k E A L,k E E Q,k D O Q,k A A K,k A A E,k F K I,k G F I,k J B L,k J D B,k F F G,k B T B,k A S R,k B T R,k A S Q,k G R D,k A O J,k E I A,k E M T,k E R J,k G L R,k J A J,k L G B,k L E G,k E R A,k L G D,k D J E,k I L Q,k A J F,k F I E,k F T Q,k L G E,k I G A,k F K E,k I S S,k A I J,k I B E,k D I L,k E E F,k A M E,k J K M,k A M R]), ([N E G I,P G J O,P Q R S],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G F,k E D A,k E E Q,k E J M,k D O Q,k A A K,k A A E,k A T T,k G B T,k G R I,k J R F,k A L G,k J D B,k A R B,k F F G,k D I A,k B T B,k A L S,k A S R,k B T R,k F I E,k G J I,k G R D,k A R Q,k E B I,k E M T,k E R J,k A L Q,k I L Q,k I M B,k G I T,k D J E,k D J M,k L E G,k F J Q,k E R A,k A K F,k K D D,k D S L,k D T T,k J K A,k I E B,k F O S,k A F K]),
  ([P G J O,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G G,k E F R,k E A L,k E J M,k A A E,k A T R,k I M L,k B F F,k F F G,k A T S,k B A F,k B F D,k G B T,k G R I,k J R F,k D I A,k B T B,k B T R,k A M A,k B E B,k B T S,k A S R,k F I E,k B E A,k B I Q,k B L O,k A M D,k I K O,k I M B,k G J I,k F K R,k G I T,k D J M,k D S S,k L E G,k J O B,k E R A,k K D D,k D T T,k I B L,k I E B,k J K A,k A F K,k F O S]), ([P G J M,P E G I,P D E M,P M O Q,P B F J,N D Q R,P J K R,N E Q R,P A M O,N M Q R,N B D M,P E F G],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k A T Q,k E T L,k E J M,k G R F,k I M B,k B S L,k A K I,k D J M,k D S S,k D T B,k L B L,k J O B,k K D J,k G S Q,k J K A,k D T O,k D T S,k I B L,k F K R,k J R K,k K B J,k F D J,k F R J]),
  ([N G J M,N J M R,P D M O,P A D M,N J M O],[k A A O,k E R L,k E R G,k F O O,k A S T]), ([N B D M,P J K R,N D Q R,N E Q R,P M O Q,P G J M,P A M O,N M Q R,P I J M,P E F J,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K D D,k I L O,k E A S,k E K Q,k B L B,k E D A,k E J M,k A A K,k D T T,k A G Q,k D R L,k I K R,k I M E,k B L A,k I M B,k G O T,k D Q K,k G B S,k L G J,k D S S,k D T D,k D O L,k D O Q,k J K I,k A L G,k K R E,k J K A,k D T Q,k J O A]),
  ([P J K R,P G J M,P E F J,P D M O,P M O Q,N D Q R,N E Q R,P A M O,N M Q R,P F J M,N B Q R],[k A A B,k A A G,k A A J,k A A L,k K D D,k E J M,k A A K,k D T T,k I S S,k A G T,k D Q K,k G J K,k F A K,k L G L,k F I E,k D I A,k I B E,k G B S,k D L F]), ([N A B D,P G J M,P E F J,N B D J],[k A A B,k A A G,k A A J,k A A L,k I B E,k E J M,k D I A,k D L F,k G B S]),
  ([P E F J,P F J M,P M O Q,P D M O,P A D M,N D Q R,N E Q R,N M Q R,N B Q R,N G J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k G S J,k A F I,k F O G,k K D F,k I F B,k E K Q,k E A L,k E D A,k E J M,k A A K,k A F G,k L G K,k A O M,k B L D,k I K O,k L G M,k G M M,k J L D,k E R A,k L D R,k L E E,k L E G,k A T B,k D G B,k A T A,k F R A,k G M R,k D D B,k F O O,k A S S,k A S T,k A T L,k D B J,k F A I,k D G O,k E Q S,k F O J,k F S F,k G S E,k D A E,k L G O,k D T T,k F I E,k I L O,k I M B,k I M E,k D R L,k D J M,k D S S,k D T B,k G B S,k K L R,k K Q J,k D O L,k D T O,k D T S,k J O A,k K B J,k G G Q,k F K R,k I B L]), ([P A B D,N K M S,P A D M,P D M O,P Q R S,P F J M,P G J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A F I,k L G I,k E F R,k B L D,k E D A,k E E Q,k A A K,k A A E,k A F G,k B B K,k A O M,k F F G,k B B J,k A G O,k F I E,k F O G,k I G A,k I G O,k I I F,k I I I,k F R K,k I L Q,k F K E,k F O S,k F Q K,k F Q T,k J L D,k L G Q,k A T T,k B A F,k E E F,k D R L,k A T R,k D J E,k D O Q,k F K G,k J A J,k A I F,k L G D,k D Q K,k E R A,k A M G,k D D B,k L E G,k F O O,k G K S,k A S T,k E Q S,k D B J]),
  ([P K R S,P D F M,P B E G,P F J K,P J K O,N K M Q,N O Q T],[k A A B,k A A J,k A A O,k E E Q,k L E A,k L E G,k G K S,k K F M,k I J I,k F R R]), ([P G J M,P F J M,P A D M,P Q R S,P D M O,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G I,k A F I,k D F R,k E F R,k B L D,k B L F,k D O D,k E D A,k E E Q,k A A K,k A A E,k B L K,k A O M,k F F G,k F O G,k I G A,k I G O,k I I F,k F K E,k F O S,k F Q K,k J L D,k L G Q,k B A F,k E E F,k A T R,k D O Q,k F K G,k G F E,k J A J,k B S L,k L A E,k L G R,k A A R,k I D Q,k D J E,k I T D,k D B J,k E T E,k E Q S,k F O R,k L G S,k E R A,k J J J,k K G I,k D I K,k F R Q])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P J K R,P D E G,N D Q R,N F Q R,P D M O,P A D M,P G I L,N G J M,P F J M,P F M Q,P F O Q,N B Q R,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k B F A,k B I G,k J K M,k E D D,k E T L,k E A L,k E D A,k E E Q,k A A K,k B I F,k A M R,k A L G,k A M G,k J J Q,k I S S,k J I B,k A M E,k J K A,k D Q K,k A I J,k D S L,k I S Q,k D I L,k F G E,k F G I,k F G L,k J G S,k J I A,k K J K,k K J O,k K J Q,k E R L,k F F K,k I T E,k K I D,k K I J,k A Q E,k E G T,k K K J,k F O J,k F D J,k F D K,k K I K,k K Q O,k L D F,k I T Q,k A Q B,k J L I,k E F F,k E G L,k J A G,k K I L]), ([P M O R,P B D F,P A B D,P K R S,P D M O,N D F K,N F Q R],[k A A O,k J G Q,k J I D,k K J L,k F G L]),
  ([P B D F,P A B D,P F J M,P K R S,P K O Q,P M O Q,P G I L,N G J M,P D M O,N F Q R,P F K Q],[k A A I,k A A J,k A A L,k A A O,k F G B,k A A K,k L I B,k E R G,k F B S,k K K D,k A Q Q,k G O B,k J F D,k L D R,k F G L,k K J I]), ([P D F J,N G J M,P A D M,P D M O,P F J M,N D Q R,P M O Q],[k J K Q,k G L D,k L G K]),
  ([P F J M,P D M O,P A D M,P Q R S,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G I,k D F R,k L G T,k E D D,k E F R,k E T O,k B L B,k E A L,k E D A,k A A K,k A A E,k E R J,k E R M,k F F G,k B I S,k F O G,k I G A,k I G O,k I I F,k I I I,k B I D,k B I R,k B J A,k F K E,k F O S,k F Q K,k F Q T,k L I E,k L G Q,k A M G,k A M R,k E B T,k B A F,k D Q K,k E B R,k E B S,k A M E,k A T R,k D O Q,k L I A,k E R A,k K L R,k K L T,k L E G,k L I D,k D I D,k D I L,k A I J,k F S F,k F S J,k E Q S,k K K F,k L F A,k L F F,k E G D,k E R E,k E G F,k F D J,k I T O,k I S T,k K I I,k J B F]), ([N D F J,P D E I,N F J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k B O F,k E B T,k E D A,k F A F,k B G T,k A M G,k B I J,k E B R,k I T O,k K K D,k E G A]),
  ([N B D M,N A B D,P A D M],[k A B J,k A B G]), ([P B D F,P K O Q,P O R S,P D F J],[k A A L,k A A O,k A A Q,k A I B,k A A K,k F R L,k F S F,k F S J,k E M L,k L F F]),
  ([N J K O,N F J K,P I L M,P O R S,P J M O,N A B D],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k E M L,k B S E,k E J M,k A A K,k L F F,k K K D,k F S J,k D M F,k I B I]), ([N F J K,P K O Q,P M O Q,P I L M,N A B D,N M O S,P O R S,P J M O],[k A A B,k A A G,k A A J,k A A L,k D F K,k L I K,k E E F,k B L B,k E J M,k D I A,k A A K,k B L A,k F L S,k F S F,k A B B,k I B E,k I B I,k D K B,k D L F,k D M F,k D M I,k K K D,k G D F,k G B K,k E S B]),
  ([P K O Q,P O R S,P D F J,P M O Q,P I L M,N A B D,N M O S,P J M O],[k A A J,k A A O,k A A Q,k L I L,k G K S,k G L A,k E Q S,k L F F]), ([N A B D,N B Q R,N F J M,N M Q R,N O Q R,P D M O,P A D M],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L I I,k F F G,k B L B,k E J M,k D I A,k D I D,k A A K,k I T D,k F O G,k B L A,k L I G,k E M R,k F B S,k F F K,k F F L,k D G O,k F O J,k L I M,k D B E,k L E G,k B S M,k E S E,k E R A,k B G T,k I S S,k E E F,k I B I,k I B E,k D M I,k D L F,k G D F]),
  ([P E F G,P A B F,P B F J,P D E M,P M O Q,P J M O,P G K O,P F G K,P G K M],[k J R G,k J O M,k F K R,k G I D,k I B L]), ([P F G K,P E F J,N A D J,P B F J,P D E M,P M O Q,P J M O,P G K O,P G K M,N B D M,N K R S,P D F G,N D Q R],[k A A G,k G T L,k I M D,k J A R,k J K I,k B E G,k D J M,k J L M,k E F E,k L I Q,k F A S,k I L R,k A L B,k D R L,k G E M,k I B R,k D J E]),
  ([N K O Q,N D Q R,N B D J,N B D M,N G J O,P A D O,N F J M,N M Q R,N O Q T,N O Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E M T,k E D G,k E S K,k F B J,k B O F,k D R B,k F F G,k B L B,k E E Q,k E J M,k L E G,k B O E,k A Q R,k D B E,k B L A,k E I O,k A F A,k B S M,k D B F,k E S E,k F B B,k A Q Q,k B G T,k J A E,k D T T,k E E F,k A I B,k D Q K,k G J K,k K K I,k F M K,k J L M,k F E R,k F O R,k F R G,k K M O,k E B A,k E L J,k I K S,k L I R,k D T D,k E D Q,k E K D,k I J F,k I J J,k A D M,k G I D,k J O O,k J O R,k D I T,k D K F,k I B S,k J J I,k D S D]), ([N K M O,N K O R,P K O Q,N G J O,N E J K,N E J M,N B E F,P G K O,N M O S,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E G Q,k F A T,k F E R,k B O F,k D L T,k E G J,k B L B,k E D A,k E E Q,k A A K,k B O E,k L D A,k B L A,k A O M,k A Q S,k F L S,k E I O,k F L O,k G Q O,k A D L,k J O R,k D K F,k G F R,k D S D,k I B S,k D I T,k J M S,k J O O,k E L T,k E L E,k K M Q,k G M B,k D K O])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P G K O,P G L M,N B E F,P K O Q,P M O Q,N G J O,P D M O,P A D M,N D Q R,P J M O,P D E J],[k A A B,k A A I,k A A J,k A A L,k A A O,k B L G,k G I D,k B L B,k E E Q,k A A K,k G G Q,k B L A,k F L S,k J L J,k A D M,k A E T,k J L M,k E O M,k F F L,k D G O,k F O J,k L I T,k G O B,k J O I,k J O K,k D J B,k D K G,k I B S,k G F R,k D S D]), ([N A D J,N B E G,P D E J,P K O R,N D Q R,P J M O,P A D M,P D M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k A E Q,k A E T,k D K S,k D O G,k A G M,k J L M,k J L J,k A G I,k F B S,k F F K,k B S E,k F R D,k L F F,k K K D,k E J G,k G I A,k D R S,k J Q J]),
  ([P D E G,P M O R,N B E G,N F G K,N D Q R,P G M R],[k A A B,k A A J,k A A L,k A A O,k J J T,k B L B,k A A K,k D S G,k B L A,k K M D,k D S D,k G O T,k J J R,k E K D]), ([N B E G,P G L M,N D Q R,N B D J,N E Q R,N F G K,N F G M,P K O R,P J M O,P M O Q,P A D M,P D M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D R B,k B E O,k B L B,k E J M,k J L J,k A O A,k B L A,k B S E,k A M K,k D T D,k E M K,k I J F,k A L M,k G I D,k L J B,k J K D,k F M E,k F M K,k I E T,k L F E,k L F F,k E K O,k F F K,k L J D,k A L A,k D O Q,k D O S,k D O L,k J O K,k K D K,k F K K,k J K A,k F D E,k I B D,k E M M,k K S G,k J O Q,k F Q J,k E J D,k D J O,k K B M,k I L B,k E M E]),
  ([P E J K,N D J M,N B D J,N E G M,N B E F,P A D M,P D M O,P M O R,P G L M,P B E J,N D Q R,P D E J],[k A A J,k A A O,k A A Q,k D I R,k A F I,k A S T,k J K A,k F J J,k A B K,k F O O,k K M A,k K M D,k A B M,k D J B,k E O Q,k A B T,k J Q E,k I L D,k A K M]), ([N J K R,N D J M,N M R S,N B E F,N J K M,N F J K,N E J K,P M O R,P G L M],[k A A A,k A A G,k A A J,k K S G,k K M A,k E J D,k F D E,k K L S,k K E G,k E M E,k D R M,k J O G]),
  ([N L M R,N M R S,N J Q R,P M O R,N D J M,P E F G,N B E F,N J K M,N F J K,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k E O Q,k F D E,k E K R,k E J M,k J O I,k K E G,k D O O,k D R M,k G D A,k G D Q,k J A M,k K S M,k E M E,k E J D,k K O E]), ([P M O R,N J K O,P A D M,P D M O,N E Q R,P E F G,P G L M,N D Q R,N J Q R,N F J K,N B D J,P D E J,P B E G,P J M O],[k A A B,k A A I,k A A J,k A A O,k A S T,k D R E,k B S E,k J L M,k E A L,k E E Q,k E J M,k F O O,k A E T,k I L A,k A I J,k A K B,k I J J,k K B S,k L J F,k L J G,k L J I,k A R D,k J L E,k K O G,k F O B,k D Q T,k F J I,k K Q O,k D J B,k J O I,k J Q I,k E O O,k E Q B,k F O J]),
  ([N F G K,P E F G,P D M O,N E Q R,P A D M,N D Q R,N J Q R,N B D J,P J M O,P M O Q,P K O Q,N G J O,N F K L],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k B L M,k B F J,k D R B,k B E O,k B L B,k E E Q,k E J M,k E K E,k J L K,k D M S,k B L A,k I J J,k E K A,k F Q S,k D T D,k I J F,k L J A,k E J S,k J L J,k B S E,k B G S,k B L E,k B F M,k L J E,k L J J,k E O M,k F F K,k L F F,k F M E,k G A R,k I B S,k J O E,k D J B]), ([N M O R,N E J K,P M O Q,N M Q R,P A D M,P K O Q,P E F G,N B E F,N B D G,N F J K,P D M O,N G K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E S B,k E K Q,k E O M,k E S S,k F B S,k F F K,k E E Q,k E J M,k A A K,k G O B,k J O F,k J O I,k J O K,k K E G,k K K D,k E K M,k D J B,k D O O,k D O S,k D R M,k F K F,k G G E,k G D R,k J O G,k A D Q,k L A A,k E M B,k A F T,k E J G,k B R O,k F Q B,k D R S,k I B S,k F L S,k F M E,k E G Q,k L F F]),
  ([N E J K,P E F G,P A D M,N J Q R,P D M O,N E Q R,N D Q R,N B D J,P J M O,P M O Q,N M Q R,P K O Q,P F G K,P E F K],[k A A B,k A A I,k A A J,k A A L,k A A O,k G R O,k K B T,k B A L,k D L T,k D R B,k E B O,k J M T,k B E Q,k E A L,k E E Q,k B L J,k F Q F,k E K E,k I J J,k A I J,k J O M,k L J L,k A S T,k F O I,k J L M,k F O O,k E S L,k A E T,k A Q Q,k J L J,k J O F,k J O K,k L J G,k L J I,k L J J,k E K O,k D O S,k A R D,k K O G,k J J T,k F O B,k F K J,k A K D,k D S G,k A D T,k K Q Q,k J K F,k D S R]), ([P L M R,P F I R,N D Q R,N A D E,N J K R,N D K R,N B D J,N D J L,N D K L,P E F G],[k A A B,k A A G,k A A I,k A A J,k A A L,k E J M,k K M A,k I J J,k E D B,k E K E,k A G Q,k I J Q,k J A A,k D Q K,k D J M,k D S T,k D K D,k A M L,k K L T,k J I S,k B G M,k E A F,k J R D,k I D I,k J I R]),
  ([P M O R,P E F G,P D M O,N E Q R,P A D M,N D Q R,N J Q R,N B D J,P J M O,P E J K,N G K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k A S T,k F O I,k J L M,k K D Q,k B O F,k D R B,k E T K,k E A L,k E J M,k F O O,k E S L,k A E T,k B D D,k D Q A,k F A F,k A Q L,k I J J,k J L J,k A E M,k F K K,k J K A,k A R F,k A S D,k A G Q,k E R A,k E R B,k K S G,k D Q K,k F O E,k D E D,k E J D,k F M I,k K L S,k K Q G,k E M E,k B R R,k I L B,k D T S,k L J O,k E T A,k F D E,k J A S,k K K D,k B E K,k D S S,k D J O,k A K J,k I B D,k F J R,k J A Q,k L J J,k D R S]), ([P D E J,P O R S,P E J K,P K O Q],[k A A J,k A A O,k A A Q,k G G Q,k G I A,k E Q S,k L F F]),
  ([P E F G,P J M O,N F J M,P M O Q,P K O Q,P D M O,N E Q R,P A D M,N D Q R,N J Q R,N B D J,N M Q R,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B O F,k D R B,k E J M,k F A F,k I J J,k B I J,k A G Q,k B G O,k D Q K,k D R Q,k L J K,k G K B,k L J M,k L J Q,k F B S,k F F K,k L J R,k D Q B,k I J F,k B D L,k D J M,k D S S,k K K D,k B G T,k G O B,k D T T,k E S B,k I B L,k J A I,k F K R]), ([N G L M,N D F L,N F J L,P D E G,N B D J],[k A A G,k A A I,k E D B,k E F F,k A M L,k I T M,k D Q K,k A I B])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P M O R,P D E G,N F J L,N D Q R,N B D J,P D M O,P A D M,P B E F,P G I L,N G Q R,P G I M,P J M O],[k A A B,k A A I,k A A J,k A A O,k A S T,k K Q F,k J L M,k D R B,k E M O,k E A L,k E E Q,k F O O,k A E T,k A Q Q,k A R F,k A I J,k J J Q,k K K D,k I J M,k B R E,k F B T,k F D E,k E E J,k F O J,k J K R,k F D K,k L J T,k J L E,k K M A,k D Q T,k A R D,k K Q O,k F O B]), ([P J M O,N B D M,P K O Q,N B D J,P M O Q,N F J M,P D M O,P A D M,N D Q R,N G Q R,N E Q R,N J Q R,N M Q R,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k L J S,k B O F,k D R B,k B L B,k A T S,k D R L,k E D L,k E D M,k F A F,k B L A,k A T R,k B I J,k E D Q,k D O Q,k L K A,k F B S,k F F K,k K K D,k A Q Q,k B G T,k B S E,k G O B,k J A E,k F M K,k E E F,k G O O,k E S B,k A I B,k I B R,k D Q K,k D J E,k G K B,k I L R,k E F A]),
  ([P J K M,N D Q R,N B D J,N J K O,N O S T,N M R S,N F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D R E,k B G T,k E O A,k B O K,k E T L,k E A L,k E J M,k J L I,k B S O,k B O J,k A I J,k F B E,k L D F,k G O T,k E I R,k F D K,k K E I,k K K F,k D Q Q,k D S S,k E D L,k J K T,k I J F,k I J J,k E L J,k J K B,k D R M,k J O O]), ([N G I L,N B E F,N O S T,N D K M,N M R S,N D Q R,P J M R,N J M O,P G I M,N B D G],[k A A B,k A A G,k A A J,k A A L,k D Q Q,k B E L,k D S S,k E I T,k E J M,k J L A,k B E K,k I J F,k E M E,k K T O,k D R M,k J K B,k E Q B,k J A T,k J Q O,k D O O]),
  ([P E F I,N B E F,N B F I,P F I L,N J M O,N E J M],[k A A B,k A A Q,k D S M,k J Q M,k J O A,k D J R,k F J J,k A B M]), ([N B E F,N J M O,N J Q R,N D Q R,P J M R,N B D J,N E Q R,N M R S,N J K M,N O S T,N D K M,P G I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B O F,k D R L,k E A L,k E J M,k F A F,k A I J,k L K E,k K K D,k E L K,k F D E,k J L L,k K D M,k I J R,k D O T,k J K B,k L K F,k D O L,k G D A,k J A A,k K O G,k E K E]),
  ([P D M O,P A D M,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k A F I,k L G I,k B O F,k E K Q,k E A L,k E D A,k E J M,k A A K,k A A E,k A F G,k B O E,k F A F,k A R B,k F F G,k E I O,k A O T,k G Q Q,k A G O,k A S R,k F O G,k I G A,k I G O,k I I F,k G M T,k F R K,k F O M,k F K E,k F O S,k F Q K,k L I F,k E M T,k L I O,k F G T,k F I E,k A I J,k L I S,k L K B,k B L L,k E A B,k E M R,k E M S,k K E L,k D R A,k A G T,k A S T,k F O I,k F O J,k B O Q,k D Q K,k A Q F,k F O O,k E J D,k G J K,k E O A,k K K I,k F B K,k J L J,k L K D,k E Q O,k J L Q,k L K G,k I J J,k E D L,k E D T,k K K D,k J K K,k F D E,k B M Q,k J L L,k A Q D,k I J M,k A M L,k E E J,k J K R]), ([N G L M,P L M R,N E G I,P Q R S,N D Q R,N B D J,N D F L],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k B O F,k D R B,k E D B,k E F F,k D O Q,k F A F,k A L K,k L J T,k J L L,k J K E,k K I G,k I J O,k D S Q,k F Q T,k D J E,k I I G,k I D J]),
  ([N M R S,P L O S,N B D J,P D J M,N D Q R,P F G M,P Q R S,P B E F,N I L M,N I J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k F D E,k F A L,k B O F,k D R B,k E K Q,k E A L,k E E Q,k A R R,k F A F,k A O O,k I J K,k A I J,k A S A,k J L L,k A T R,k D I Q,k I J M,k D O Q,k E E J,k J J Q,k J K R,k L K J,k B M R,k J L E,k K M A,k K O G,k B M Q,k D Q T,k G O T,k J E O,k J K K,k K Q O,k K R G,k D Q K,k A I B,k F G L,k J G L,k K J K]), ([P G L M,P K Q T,P F G L,P L M Q,N F K M,P D G L],[k A A G,k G K E,k K F I,k J A G,k D K J,k F L L]),
  ([N D F L,P K Q T,P D F K,P L M Q,N G L M,P D E G,N B D J,P D G L],[k A A A,k A A B,k A A G,k A A I,k L J T,k A M L,k B O F,k D K J,k F A F,k F L L,k K F K]), ([P F J L,P K Q T,P D F K,P L M Q],[k A A B,k A A G,k A A J,k A A Q,k B G Q,k E D A,k B I E,k G L A,k B I D,k A M G,k F L L,k D K J]),
  ([P M R S,N B D J,P B E F,N D K L,P L M Q,P L O R,N G J M,P A J M,P K M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D R B,k E K Q,k E T K,k E A L,k E J M,k F R F,k G T Q,k L F E,k A R B,k I J K,k A I J,k I J J,k K M K,k B J F,k F M E,k A R A,k A T R,k D L F,k D Q T,k E D R,k D O Q,k L K L,k E F F,k I T Q,k L K M,k L K O,k A O B,k G L A,k E E F,k I B E,k I B R,k F I D,k D J E,k I J S]), ([N B D J,N I L O,N D Q R,P K M O,P B E F,P Q R S,N I L M,N I J M,N D K L,P L M Q,N G J M,P K M R,P A D M,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k L G I,k D R F,k E E R,k E J O,k E K S,k E R G,k E R I,k B O F,k D R B,k B L L,k A E R,k I J J,k I J K,k I A T,k F A F,k A R B,k E D T,k A T R,k F D J,k G Q Q,k D O Q,k L K Q,k F D E,k L K K,k J L L,k F D K,k I J M,k L F B,k E E J,k B T L,k J K R,k B T K,k L K J,k G F K,k K O G]),
  ([P G L M,P B D J,P Q R S,P A E L,P L M R,P L M Q],[k A A B,k A A J,k A A L,k A A O,k A A Q,k E E Q,k K M A,k A A K,k A R B,k F G T,k I S S,k F T B,k D I B,k F K E,k K O G,k G G A,k I G D,k A F S]), ([P G I L,N J M O,P Q R S,N D K L,P B E F,P A D M,N J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B S F,k B O I,k E T R,k E T S,k E T T,k B O F,k E T O,k B L F,k K K D,k A A K,k B S K,k K K F,k F A J,k I B A,k F A F,k E G A,k A R B,k F D B,k A R M,k G Q Q,k A F K,k F O S,k L K R,k F G T,k F S J,k F S K,k I R A,k D I A,k D I B,k D I D,k D I G,k D I I,k L F A,k L F B,k L F E,k G B J,k A D R,k E R L,k F D E,k J K E,k K I G,k A G A,k I T O,k L K S,k J K Q,k E F F,k E K E,k E E G,k J J S,k J A A,k D L F,k E D O,k K R K,k E G G,k J B G,k I T A,k F K E,k I F T,k I G B,k I D L,k K G E,k E E J])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N J M O,N D K M,P Q R S,P B E F,N D K L,P A D M,N J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k A F E,k B S F,k L K T,k B O I,k E T R,k E T T,k E E Q,k E J M,k A A K,k B S K,k B O K,k B E L,k E D L,k E I T,k F A J,k A E L,k A R B,k B O Q,k B E K,k A T T,k F T S,k I J J,k A G K,k G Q Q,k E J D,k G A F,k F G T,k F S J,k K O E,k D I A,k D I G,k L F B,k L F E,k E M E,k E O A,k K T O,k J A T,k E I K,k D L G,k J B I,k I B O,k I T A,k A D D,k F K E]), ([P B D J,P G L M,N M R S,N O R S,N D J M,N D K M,N J K M,N B Q R],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A Q,k E T R,k F F K,k A A K,k I T G,k F G T,k I S S,k A A T,k D I A,k D I G,k K M A,k K M D,k K S G,k E O Q,k F D E,k E J D,k J A O,k K K D,k K L S,k D J B,k B E L,k E D L,k E I T,k E M E,k B E K,k I M J,k K S F,k I M K,k E K O,k E I J,k D L G,k J B E,k I B B,k I S R]),
  ([P G L M,P A D J,N D Q R,N J K M,N J K O,N D M O,N B J M,P B E F,N D J M,N B Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k A Q O,k E K R,k E T R,k E T T,k F A D,k E A L,k E E Q,k E J M,k A A K,k F M E,k L F E,k L F F,k L L B,k A I J,k A I R,k I J J,k I J K,k D R K,k E D L,k A T R,k L F B,k K K D,k K K F,k D O Q,k F D E,k F D K,k J J Q,k J L E,k K M A,k D Q T,k A R D,k K Q O,k F O B]), ([N B D J,P L M R,N D Q R,N G L M,P Q R S,N E G I,N D J L,P B E F],[k A A I,k L K J,k I J M,k J K R,k E E J]),
  ([N J K M,P B E F,P Q R S,N D M O,P A D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E T R,k E T T,k B O F,k E T L,k E T O,k A A K,k B S K,k A S F,k F A F,k A R B,k A S E,k A S I,k A R M,k A F E,k L L A,k A F K,k A R K,k B T O,k F O S,k A Q S,k A R L,k A R G,k E Q S,k A E T,k F M E,k I F T,k L F A,k L F E,k L F F,k F K E,k E D J,k I T F,k A K R,k L L D,k E A R,k E D B,k E F F,k E K E,k E S T,k E T A,k B E I,k B E L,k I K K,k L F B,k I K L,k A O K,k D L F,k E D O,k A T R,k D O Q,k L L E,k J J S,k F G T,k I S S,k K R K,k D I D,k E R A,k E G G,k F O E,k J B J,k I T B,k A I L,k I D F,k D I L,k E E J,k A M E,k J I S,k A M S]), ([P O R S,P M O R,N M R S],[k D F K,k D F I]),
  ([P G I L,P B F G,N K M Q,N E I L,N M Q R,P I L R,N J M O,P I L O,N G J R,N J R S],[k A A A,k A A B,k A A L,k B B A,k K O Q,k K K J,k E E S,k K Q M,k E T Q,k D O S,k B B K,k E G E,k G G K,k L D S]), ([N M R S,P B D J,N D M O,P Q R S,P A D M,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D F O,k L L F,k B O F,k E T L,k E T O,k E D A,k E E Q,k E J M,k A A K,k D F R,k B O E,k A O M,k A Q Q,k F G S,k F S B,k F S D,k I Q A,k I R A,k I R B,k I R D,k J E F,k E I O,k D I B,k D I D,k E S E,k F B B,k L B L,k L D D,k D D B,k F T Q,k F S L,k E R A,k J J Q,k A R D,k I S S,k J I E,k F T E,k F K E,k L L G,k A D A,k A D E,k A D G,k F D J,k D J M,k I D R,k J D F,k E G D,k L L I,k B E L,k D K O,k E D L,k B E K,k J K T,k I B O,k E L J,k D L G,k G A B]),
  ([N G I L,P B D J,P Q R S,N K M Q,P D J M,N J M R,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k A I T,k E T S,k B O F,k B E L,k E D L,k E E Q,k E J M,k A A K,k A I S,k B O E,k B E K,k A T T,k F T R,k I R D,k E I O,k G A D,k E R L,k G B R,k K M E,k E R J,k F B B,k F S R,k L E A,k E L J,k E M M,k G A B,k I S M,k D L G,k F K A,k I B O,k A D B]), ([N O R S,P G I L,P B E G,P B D J,N M Q R,N D Q R,N J M O,N D M O,N L O R,N G J O],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k F E I,k F D J,k E R Q,k E T Q,k E E Q,k A A K,k D F A,k G A J,k K K F,k F G T,k D A M,k D O Q,k A Q S,k F S F,k D I D,k J J Q,k A R T,k F T A,k J D F,k F T E,k L E F,k K Q M,k E G E]),
  ([P B D J,P B E F,P Q R S,N D M O,P A D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k L G I,k L L F,k L L J,k B O F,k E T L,k A A K,k A A E,k B O E,k A I O,k A Q Q,k F G S,k F S B,k F S E,k I Q A,k I R D,k J E F,k E R M,k E I O,k A I M,k F S S,k A A T,k D I B,k D I D,k F T Q,k G B R,k F S L,k L L K,k F B B,k L B L,k G E M,k D J E,k L L L,k L E S,k E Q S,k A K Q,k A Q S,k F S F,k G B O,k F T A,k F B G,k K M O,k L E G,k J D E,k E F T]), ([N B D M,N A D J,N E G I,P B E F,P G K M,N K O R,N D M O,P J K O,P F G K,P D F M],[k A A B,k A A G,k A A J,k A I F,k E D A,k D Q K,k A M G,k J D J,k J D K,k E F A,k E E F,k I L R,k I B R,k D J E]),
  ([P J K R,P G K M,N B D J,P B E F,N D Q R,N D M O,P O R S,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A O,k D R B,k E D D,k E K Q,k B L B,k E A L,k E J M,k G O T,k J I E,k J I G,k I J K,k B L A,k A I J,k I J J,k D D K,k F R J,k G T T,k L F Q,k A T R,k D L F,k E D Q,k D D L,k E Q T,k I F M,k J B D,k L L O,k F I J,k D I L,k I B E,k A M E,k E E F,k A M R,k J D K]), ([N A B D,P J K O,N D M O,N B D J,P A E F],[k A A A,k A A B,k A A G,k A A J,k I B E,k E D D,k E A L,k E E F,k A I J,k J D K,k D I L,k A M R,k A M E]),
  ([P J K O,P B D M,N I L R,N D M O,P F G K,P D E G,P K R S,N O Q S,N O Q R,N M Q R,P J O Q,P M Q T,N B D J,P A E F],[k A A B,k A A G,k A A J,k A A O,k A A Q,k L L R,k D R B,k E E Q,k F I J,k A Q S,k A R B,k J G A,k J I I,k A R M,k E S I,k L E G,k E R J,k J D J,k F M S,k J A J,k D K J,k D Q K,k A E D,k F G G,k D M T,k K J A]), ([P K O R,N K M Q,P A J M,P Q S T,P D E G,N M Q R,P O R S],[k A A B,k A A J,k A A O,k F E D,k L D E,k E E Q,k L E S,k F R E,k B T A,k E R J,k B S T,k G F G])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N K M Q,N D Q R,N D M O,P O R S,N O Q R,N M Q R,P J O Q,N B D J,P A J M,P Q S T,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E S E,k L G A,k D R B,k E K Q,k B L B,k E J M,k L L Q,k I J K,k B L A,k I J J,k E R A,k A T R,k D L F,k E D L,k E D Q,k L E A,k D O Q,k K L R,k L L T,k E Q S,k L L S,k D R J,k F R J,k G T T,k I F M,k J B D,k L L O]), ([P K M Q,N J M O,P O R S,P D E G,P J K M],[k A A B,k A A J,k A A L,k A A O,k A A Q,k E E Q,k A A K,k B S L,k G O I,k G F E,k L F Q,k E R G]),
  ([P D Q R,N M Q R,P A D M,P Q R S],[k A A O,k A T D,k F O S,k I I S,k A F J]), ([P J M O,P D J M,N D M O],[k A R L,k A R K]),
  ([P O R S,N D Q R,N D M O,N O Q R,N M Q R,P J O Q,N B D J,P A J M,P Q S T,P B E F,P J K M],[k A A A,k A A B,k A A G,k A A L,k L M A,k D R B,k E K Q,k A Q Q,k I J K,k L M E,k A T R,k L M B,k D O Q]), ([P I L O,N M Q R,P F G K,N D M O,P D E G,N O R S,P J O R,N B D J,P A E F,N D Q R,N J M O,P G I L],[k A A B,k A A G,k A A J,k A A O,k K K J,k D R B,k E E Q,k K K F,k J A J,k B T D,k J L J,k L L R,k G O T,k E S L,k J D D,k J D J,k E F E,k D Q K,k K G J,k F G E]),
  ([P G K M,P D F M,P A B D,P K M Q,P F G K],[k A A G,k G J S,k K F L,k D Q K,k F G E]), ([N D F G,P D F M,N M Q R,P J K R,P A B D,N A D J],[k A A B,k A A G,k D K J,k D Q K,k A E D,k F G E,k D M S,k K G K]),
  ([P D F M,N B D K,N A D J,P B E F,N E G I,P J K R,N D Q R,N M Q R,P A B D,N E F G,P A D M,N K M R,P L O R],[k A A A,k A A B,k A A J,k A A O,k L M J,k B S R,k D K S,k E T L,k E T Q,k B L B,k E D A,k G O T,k J L O,k L B L,k B L A,k A M G,k D B B,k E D Q,k G K Q,k G J S,k E E F,k E S G,k K O J,k I B R,k F O O,k E D R,k D J E,k J J D,k I J S,k E F O]), ([P A B D,P J K R,P K O S,N I L O,P D F Q,N K M R,P D J M,N A D J,P B E F,N E G I,N D Q R,N M Q R,N E F G,P A D M,P L O R,P D K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D K S,k E T L,k E D A,k E E Q,k D O Q,k L B L,k A O Q,k B S L,k F I A,k G F E,k L M K,k A M O,k A O E,k J G S,k D Q K,k F G L,k K J O,k E R L,k L D F,k K J J,k F D K,k L E D]),
  ([N A B D,P K M Q,P J K M,N B D J,P A E F],[k A A A,k A A B,k A A G,k A A J,k I B E,k E D D,k E A L,k E E F,k A I J,k G K Q,k D I L,k A M R,k A M E]), ([P D F G,P F G L,N E G I,P J K M,P K M Q,P B E F,P A B F,N D Q R],[k A A B,k A A I,k A A J,k A A O,k J K J,k I T T,k E D A,k F L Q,k G O I,k A M G,k G K Q,k D M S,k E E F,k A B Q,k I B R,k F J T,k D J E,k I K F,k E F F,k E F O,k G K E,k L F J]),
  ([N M Q R,P B E F,P A D M,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G I,k L M D,k L K I,k B O F,k E K Q,k E T L,k E T O,k B L B,k D O D,k E D A,k E J M,k A A K,k A A E,k L L F,k L L M,k B O E,k B L A,k E R M,k A Q Q,k J L I,k I J J,k I J K,k A E R,k A Q M,k L M E,k D L F,k E D L,k E D Q,k A T R,k L M F,k D O Q,k E R Q,k A L G,k L M G,k B Q B,k F D J,k F B K,k J L O,k L B L,k J L J,k F L Q,k G G M,k J E T,k L M M,k E Q T,k A E J,k G L R,k F I A,k L M L,k K I K,k E G S,k K M B,k D K R,k E D R,k I J T,k D J M,k L M O,k D K J,k D Q K,k A E D,k A I D,k F G L,k D M S,k I T Q,k K J L,k K J F,k J G O,k L E R,k E F O]), ([N I L O,N K Q T,N D M Q,N O Q R,N L O R],[k A A A,k A A B,k A A J,k A A L,k A A O,k F D G,k F D J,k E T M,k A A K,k L F F,k D A Q,k E Q S,k J G A]),
  ([N D F G,N D M Q,P G I L,N B D G,P D E G,P Q R S,P D F M,N A M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k L G I,k E T O,k A M F,k D K J,k D Q K,k D O D,k D Q R,k E E Q,k A A K,k A A E,k B S D,k A M E,k A L G,k J F G,k A R B,k I I Q,k E R M,k D I L,k J F J,k A R A,k A R I,k A R M,k G Q Q,k A E D,k A E J,k F G G,k I I K,k I I M,k B S K,k K O D,k D M S,k K J E,k A O G,k A I E,k K I S,k K I T,k J I B,k L E R,k E G S,k D O I,k E A J,k E G D,k K J D,k B J J,k I T Q,k E F O,k J G O,k D K R,k K M B,k L M R,k I F A,k J Q L,k K J A,k J F A,k L E G]), ([P B E F,P A D M,P Q R S,N L Q R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k L K I,k L M Q,k E K Q,k E T L,k B L B,k E A L,k E D A,k E E Q,k E J M,k A A K,k A A E,k L L M,k F O K,k F R K,k I A A,k B L A,k A R B,k G O S,k A I J,k I J J,k I J K,k I I Q,k J D S,k A R A,k G Q Q,k D L F,k E D L,k E D Q,k A T R,k D O Q,k J F G,k L M S,k K O D,k A M G,k J D J,k J F L,k E E E,k J F Q,k E S I,k E E F,k J G A,k I B E,k I B R,k K E I,k I I L,k D J E,k F D G,k J G D,k I J S,k E F L,k B M T,k J F M,k J F O,k E D R,k E E B,k K O I,k K R D,k F D J])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P K O R,P O R S,P E F G,P K O Q,N L O R,P L O Q,P A J M,P Q S T,N J M O,P D F G],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k B O F,k E D A,k E J M,k A A K,k L E S,k L F F,k F A G,k A M G,k B T L,k G L A,k B S T,k G J L,k E R G,k G T J,k I A T,k L F Q,k D Q I,k E M J,k G O I,k L D E,k F R E,k G J D,k K K T,k K A E,k E K G,k D O T,k J M T,k G G O]), ([P D E M,P E K L,P O R S,P E M Q,P A D E,P M O Q],[k A A A,k A A B,k A A O,k F L A,k F K R,k E T O,k L F Q,k K B K]),
  ([P E J K,P O R S,N J M O,P D F G,P M O Q,P K O Q,P Q S T,P B F J,P J K O],[k A A B,k A A G,k A A J,k A A L,k A A O,k L J R,k B D F,k K A D,k E J M,k B D E,k I J F,k D J M,k I B L,k F K M,k D Q E,k L O B,k D Q I,k I K M,k G T J,k E M R]), ([N L O R,N A D J,N D M O,N J M O,N B E F,P Q S T,P B F J,P Q R S,P A J M,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k E L M,k E Q M,k F D J,k D K S,k E T L,k D R L,k B L B,k E E Q,k A G Q,k A A E,k J E F,k B Q D,k B L A,k D Q K,k F D G,k F B G,k L O A,k E Q S,k B S F,k J G A,k L O D,k G R D,k J O A,k J O B,k D I T,k D O L,k D O Q,k I B S,k L M B,k D S D,k E S E,k G F R,k G D F,k E J S]),
  ([P J K O,P K O R,P A D M,P K O Q,P Q R S],[k A A L,k A A O,k A A K,k J G A,k J L J,k A F K,k F O S]), ([N E J K,N D M Q,P G I L,N J Q R,N O R S,N L Q R,N J K O,N B E F,N A D J,N G L O],[k A A B,k A A G,k A A J,k A A L,k J O B,k D R L,k D O D,k E E Q,k D O Q,k J M T,k A E J,k J F G,k E K J,k J F I,k D S E,k I B S,k D I T,k J O A,k J Q B,k E L R,k E M G,k J F S,k K O F,k D K Q]),
  ([P M Q R,N J K O,P G I L,N L Q R,P B F J,N B E F,N A D J,P L O R,P L O Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D L A,k E T L,k D R L,k E J M,k F R K,k G R D,k G T K,k A R B,k I A R,k J T Q,k K A F,k G Q Q,k D Q E,k K O I,k L O G,k B D J,k J F J,k B D I,k I J F,k I I O,k D J M,k I B L]), ([N D E J,N A D E,P B F J],[k A A B,k A A G,k A A J,k A A L,k I B L,k E J M,k D J M,k I J F]),
  ([N A D E,P E J K,N J M O,N B D J,N D Q R,P G I M,N D M O,P K M Q,N B E F,P B F J,P Q R S,P A J M],[k A A B,k A A G,k A A J,k A A O,k A A Q,k L O J,k D R L,k E J M,k B D J,k B S L,k G G M,k G I A,k J E G,k G I K,k G R F,k E Q O,k E Q Q,k G J I,k E R G,k E R I,k L F E,k J L Q,k L F B,k E R L,k L K G]), ([P L M R,P D F L,N A D J,P A B F,N D Q R],[k A A A,k A A B,k A A I,k J K R,k B O F,k E A F,k F A F,k I D K,k J L L]),
  ([N J K M,N L M R,P E K Q,P A D E,P G I L],[k A A A,k A A J,k A A L,k A A O,k E T T,k K K D,k F D E,k G T F,k L F E,k D Q F,k F K Q]), ([P J K M,P A D E,P K M Q,P L O R,P Q R S,P E J M],[k A A A,k A A B,k A A L,k B D B,k E T L,k A A K,k F K L,k J E K,k D Q E,k F L E,k K D R]),
  ([P E J K,P D L M,N A D J,N D Q R,P G I L,P K M Q,P L O R,P Q R S,N J M O,N B D J,P G I M,N D M O,N B E F,P B F J,P A J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k L G I,k A G T,k L O K,k B O F,k D O D,k E J M,k B D J,k B L L,k D Q K,k A D L,k A D M,k F A F,k A E J,k B D I,k D M D,k I J F,k A G L,k L O O,k D J M,k D T G,k L O M,k J K K,k I I R,k L O L,k B M Q,k A M L,k A Q D]), ([N J K M,P L O R,N J Q R,N A D J,N B E F,N E J K,P G I L],[k A A B,k A A G,k A A I,k A A J,k D M A,k D R L,k E E Q,k E J M,k K K D,k A D L,k J M T,k E L K,k E K E,k J O A,k J O K,k D I T,k D K D,k I B S,k G D A,k D S E,k K O I]),
  ([P E G L,N M Q T,N F G L,P D E G,N D Q R],[k A A I,k A A O,k J J S,k E K E,k E K L,k G G A,k L F J]), ([N E F I,N E G L,N J Q R,P L O R,N A D J,N B E F],[k A A B,k A A G,k A A J,k A A L,k D I T,k D R L,k E E Q,k E J M,k D O L,k I B S,k G D A,k D S E,k K O I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N A D J,P B F J,P Q R S,N B D J,N I L O,P A D M,N L Q R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k A G T,k A E Q,k A E T,k L K I,k L M T,k B O F,k D K S,k E T L,k E T O,k E I T,k B R F,k D O D,k E J M,k A A E,k D Q K,k L M E,k D R L,k F A F,k A R B,k B Q D,k E J D,k A E J,k F D G,k L O E,k A R E,k G Q Q,k F B G,k D A R,k I A R,k L O F,k L O I,k L B L,k L M D,k B S L,k L O Q,k G J K,k J M T,k J O B,k L O R,k D O Q,k G O I,k J L I,k L O S,k L O T,k J O A,k J Q G,k E L K,k E L O,k E M G,k L D F,k F R F,k K M F,k K M G,k E L T,k D K Q,k L F J,k G M G]), ([P G L M,P A D J,N G J R,P L O S,N B D G,P L M R,N D Q R],[k A A J,k A A L,k A A O,k J L E,k K M A,k A A K,k D Q T,k A R D,k K Q O,k F O B]),
  ([P A D J,N I L O,N B D J,P D F G,P E F G,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B O F,k D R B,k E T L,k E T O,k E I T,k E A L,k E J M,k A A E,k F A F,k F M E,k I G M,k I I E,k I I Q,k B Q D,k A I J,k L F A,k F O S,k F Q K,k F R K,k F B G,k J K G,k F L S,k E Q S,k L F F,k F D J,k L B L,k F L Q,k E Q O,k E Q Q,k K K D,k L F E,k E L K,k F B T,k F D B,k F D E,k L F B,k F M J,k K D M,k F D K,k I J R,k D O T,k L Q B,k D Q S,k E K E,k A M L,k I J Q,k J A A,k J K J,k J M T,k J K R,k D J M,k D S T,k D O L,k F K K,k E A F,k K R K,k I D I,k D T R,k J K E,k J R D]), ([N I L O,N B D J,P Q R S,P A D M,N L Q R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k L K I,k L M T,k E T L,k E T O,k B L B,k E D A,k E E Q,k A A E,k A G Q,k D R L,k B Q D,k D Q K,k A T T,k F B G,k A M G,k L Q D,k A E T,k L Q A,k L M E,k D T T,k E A B,k G E E,k G K S,k G L A,k J E J,k J F Q,k D O O,k E Q S,k L F A,k G J I,k F O K,k L F F,k E R E,k K D F,k F D J,k K D E,k K D I,k L B L,k A K L,k E A A,k G K Q,k E A I,k E Q Q,k L A G,k L F E]),
  ([P L O R,N J M O,P I L O,P Q R S,N A D J,N B E F,N B D G,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k L G I,k K S R,k K S F,k B O F,k D K S,k E A S,k E Q K,k E T L,k D R L,k D O D,k D Q R,k E J M,k A G Q,k I A I,k B O E,k A R B,k G O T,k A E J,k D Q K,k E R Q,k E I O,k A O T,k G Q Q,k B K O,k G M T,k K S L,k K Q D,k K Q E,k B K F,k I O R,k B O O,k D K O,k D M F,k D S S,k G D A,k J F K,k G J I,k G M F,k I G T,k I J F,k D O O,k G R D,k F O S,k K D I,k L A B,k L B L,k J K A,k J K T,k F Q L,k G L S,k K T G,k E R I,k K S O,k E Q B,k J L I,k L F B,k E G L]), ([N J K M,N A D J,N B E F,N B D J,N D M O,P Q R S,N L O R,P A D M,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A E Q,k A E T,k B O I,k E T R,k E T S,k B L F,k E A L,k E E Q,k E J M,k K K D,k L M E,k I B A,k D S S,k B O R,k B S F,k E R G,k L M D,k A K J,k I J F,k B O Q,k I A T,k A D M,k E J D,k E O T,k L O K,k J O J,k J Q I,k D R S,k D J B,k I B S]),
  ([P K M Q,N D Q R,N A D J,N B E F,P J K M,P A D M,P Q R S,N L O R,N J M O,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k A E T,k B O F,k D K S,k E D D,k D R L,k D O D,k E E Q,k E J M,k B S L,k B O E,k G O I,k J L I,k A Q I,k A E J,k G R F,k E I O,k E R G,k K K J,k K K I,k J L G,k L F Q,k D K O,k D S S,k E J D,k E O T,k E T D,k F B K,k G L S,k I J F,k J L J,k F B E,k A D M,k G G M,k F O O,k J Q I,k J Q K,k D J B,k D K G,k I B S,k D R S,k G E T,k J J B,k K T S,k E J L]), ([N E J K,P I K M,N G I L,N A D J,N B E F,N J K O,P G L O,P F L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k J Q K,k J Q I,k B O K,k E E Q,k D O S,k D J B,k B O J,k I B S,k E I R,k D R S,k G E M]),
  ([P J M Q,P F L O,P J K M,N D Q R,N G I L,N A D J,N B E F,N J K O,P G L O,N K M Q,P Q R S],[k A A B,k A A G,k A A J,k A A L,k A A O,k D S S,k E J M,k I A O,k I J F,k E I D,k F B B,k L Q J,k B D A,k J K A,k G I G,k E R A,k L E A]), ([P E J K,N J M Q,P A B D,P B F G,N K M Q,P Q R S,N D Q R],[k A A B,k A A J,k A A L,k A A O,k A A Q,k E J M,k I J F,k J F J,k J K A,k G R D,k E R A,k E R J,k L E A,k I M B,k F I J]),
  ([P F L O,N G I L,P Q R S,N A D J,N K M Q,N B E F,N J K O,P G L O,P A B D,N D Q R,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D L A,k L Q K,k E D E,k D S S,k E E Q,k A R B,k L Q L,k A Q J,k J Q I,k J Q K,k L Q J,k G O A,k D J B,k D O S,k F B B,k E J J,k I B S,k G R D,k D R S,k J F F]), ([N J K O,N K M Q,P A J M,P Q S T,N J M O,P Q R S,N A D J,N L O R,N B E F,P A B D,N D Q R,P J K M,P I L O],[k A A A,k A A G,k A A J,k A A O,k F A B,k F A D,k D R L,k K K F,k A A E,k B E L,k E B R,k E K G,k L Q M,k E O R,k E O T,k L O A]),
  ([N G I L,N F G L,N K M Q,P A B D,P Q R S,P J K O,N K O R,N A D J,N D M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B E K,k B O F,k D K S,k D S S,k D O D,k E J M,k A A E,k B O E,k A E J,k I B T,k I J F,k E I O,k D K O,k D J O,k J D G,k J D L,k E L E,k F B G,k F B K,k J G A,k G R D,k F B B,k I M F,k F I J,k L E A,k L F Q,k E G S,k J I E]), ([P L R S,P J K O,P A D M,P Q S T,N O Q S,N K M Q],[k A A A,k A A B,k A A L,k E T O,k A A K,k L D D,k L D I,k F O M,k J G A]),
  ([N I L R,P E F I,P I L O,N D M O,N L R S],[k A A L,k E B E,k E L T,k I M M,k J R K,k A M A]), ([P G I L,N K M Q,P E F G,P I L O,P Q R S,N D Q R,P D F G,N D M O,N L R S,N J M O],[k A A A,k A A B,k A A J,k A A L,k A A O,k L G I,k K K J,k E T Q,k B L B,k E A L,k E J M,k K K F,k A A K,k B L L,k B L A,k I K O,k B F B,k G B S,k G J K,k G J L,k J K G,k J L J,k D O L,k L B G,k L Q S,k K O D,k K O L,k K O O,k J F K,k J D J,k J K F,k G R D,k D M I,k J R K,k K O Q,k F Q R,k L B A,k L D S,k K Q M,k E M A])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N D Q R,N A D J,P Q R S,P A B D,P I L O,P A D M,P Q S T,N L O R,N B E F],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A E Q,k A E T,k L K I,k D K S,k D R L,k B R G,k A G Q,k A A E,k L M E,k F G T,k D Q K,k L G A,k L Q G,k L Q I,k L Q O,k J L J,k L Q R,k L Q T,k B E L,k L Q Q]), ([N G I L,N L O R,N B E F,N K Q S,N A D J,N D M Q,P G I Q,N O Q R,N D M O,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k D Q Q,k B O F,k D K S,k B E L,k D S S,k E E Q,k E J M,k B O E,k B E K,k E K G,k I J F,k E I O,k D R M,k A D M,k J F J,k J D L,k J F R,k F B G,k J G A,k J Q G,k J Q K,k E M F,k D K G,k J F T,k J F F,k E J G,k D R S,k K T F,k I B S,k E O T,k D J B,k J Q A]),
  ([N A D J,P A B D,P Q S T,P Q R S,P A D M,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k A E Q,k A E T,k L K I,k D K S,k E D D,k E T M,k E D A,k E J M,k A A E,k L M E,k A R B,k F G T,k G O S,k I A S,k I B Q,k L G A,k A Q J,k G Q Q,k L M T,k L Q E,k G O A,k A G Q,k D R L,k B R G,k L Q F,k E J J,k D Q K,k L Q G,k L R A,k A G J,k F O S,k L M D,k A F K,k F R I,k J F K,k L R B,k K K F,k K K J,k K O D,k L Q R,k G B S,k L Q S,k D O L]), ([P G I L,P I L O,P E F G,P Q R S,P D F G,N D M O,P A D J],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k E T O,k B R G,k K K F,k A A K,k K K D,k A Q S,k F M A,k I G M,k F L Q,k A R K,k L E T,k F O S,k L Q T]),
  ([N D M Q,N K Q T,P D G I,N M Q R],[k A A A,k A A B,k A A G,k A A O,k J I F,k B O F,k E J L,k B O E,k K T Q,k E I O,k J F R]), ([P F I K,N K M Q,P A B D,N D Q R,P Q R S,P B F G,P F L O,N J K O,P E F I,P I K M],[k A A B,k A A J,k A A L,k A A O,k G D S,k J O O,k E J M,k D O O,k I J F,k J Q I,k J K A,k L Q L,k E R A,k G I G,k L E A]),
  ([N K M Q,P D M Q,P A B D,P A D J,N I K R,P Q R S,P B F G,N J K O,P E F I],[k A A A,k A A B,k A A J,k A A L,k A A O,k E T S,k F A D,k E T L,k E J M,k A A K,k G R D,k A Q Q,k F L R,k I E E,k F B B,k L B L,k L E S,k L M D,k E O T,k L R G,k E L J,k L E A,k F I J,k F M Q,k I M B,k E R J]), ([P K R S,P F L O,N G I L,N B D J,P A D J,P M O Q,N D Q R,N E J M,N D K M,P E F I,N J K M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D R D,k E T T,k B E L,k D S S,k E A L,k D Q A,k A E M,k F M E,k F M F,k B E K,k A I J,k F O E,k L F E,k K M D,k K S G,k D Q Q,k E J D,k J I T,k E M E,k J A T,k J O G,k D O O,k F K K,k J Q E,k J Q O,k F M K,k I L A,k I L B,k D R S,k D J O,k J A Q,k I B D]),
  ([P F L O,N D Q R,N J Q R,P E F I,N J K M,N J K O,P I L O,N G I L,N B D J,P A D J,P M O Q,N E J M,N D K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D R D,k E K R,k E T T,k F A D,k B J Q,k E A L,k D Q A,k F M E,k A I J,k L F E,k L F F,k D Q Q,k F F K,k L R J,k E R A,k J K A,k J O G,k J O I,k E M E,k D O O,k J L A,k G D Q,k E J D,k K S M]), ([P A B D,P A D M,P Q S T,P Q R S,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k L K I,k L R D,k B O F,k E T M,k E A L,k E J M,k A A K,k A A E,k B O E,k I A S,k A E M,k A R B,k F G T,k F M E,k I G M,k I I Q,k J E F,k E I O,k L M T,k F M T,k A I J,k L Q E,k F O S,k F R K,k A G Q,k D R L,k D Q K,k L R E,k B E L,k D M F,k D Q Q,k D S S,k B E K,k J D L,k J K T,k L R F,k I J F,k D R M,k F B G,k F L S,k E Q S,k L R I,k L F F,k B S L,k F L Q,k F Q L,k E Q O,k E Q Q,k F O D,k L F E,k E R L,k J K B,k L R K,k B G J,k E O T,k E M G,k K S F,k J L B,k F M F,k F M G,k E J I,k K T G,k K T R,k E Q B]),
  ([N G I L,P K O Q,N F L O,N A B D,N J Q R,N I J Q],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D M F,k E D L,k E I T,k E E Q,k E J M,k D I A,k A A K,k K S L,k A T T,k I B I,k E O T,k G E E,k F S F,k F S J,k E M L,k L F F]), ([P A D M,P Q R S,P Q S T,N K Q R],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k L K I,k L R L,k E K Q,k E T L,k E T M,k E T O,k E J M,k A A K,k A A E,k A A T,k D I A,k I A S,k A R B,k L M T,k G Q Q,k D I S,k D I T,k D J A,k D J B,k G D A,k G D Q,k J B S,k J B T,k E O F,k E O R,k L R M,k K L O,k K O D,k L Q E,k A I O,k F S J,k F T F,k L F A,k J A D,k E L T]),
  ([P B D J,P E F I,N J Q R,P G I L,P L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k E T L,k E T O,k A T S,k E J M,k A A K,k A I O,k F G T,k F S J,k F T F,k D I A,k L F A,k G D A,k J A D,k K O D,k E L T]), ([N A B D,P E F I,P Q R S,P G I L,P L O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B O F,k E K Q,k A T S,k E A L,k E J M,k A A T,k D I A,k D I E,k A A K,k F A F,k G D A,k G D E,k A R B,k K L O,k K S A,k G Q Q,k L R Q,k A I J,k I B I,k I B J,k D I L,k D M G,k D M J,k D M L,k G M L,k J F E,k G E A,k J O A,k D M R,k G R D,k J J M,k F D B,k F T Q,k G I B,k I Q E,k D J J]),
  ([N G J Q,N M Q T,N F I L,P G I L,N J Q R],[k A A I,k A A O,k K O D,k E L K,k E L T,k K L M,k L F J]), ([N I L O,N F I L,P G I L,P Q R S,P I L Q,N A D M,N F I O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D M L,k E L M,k E L O,k E T L,k E L K,k D O D,k E J M,k A A K,k A G D,k I A R,k K K D,k A R B,k I E L,k E M G,k A Q Q,k I E E,k G Q Q,k K K Q,k A E J,k G Q I,k L B L,k G O I,k L R S,k I G T,k F O S,k J L I,k L D F,k G Q L,k K M F,k K M G,k E L T,k D K Q,k L F J,k G M G])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N F I L,P A B D,P G I L,P Q S T,N A D M,N F L O,P Q R S,N L Q R],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k B E J,k B G J,k L G I,k E L R,k E T O,k B J O,k E L K,k E D A,k E J M,k A A K,k A A E,k L R T,k K K D,k A R B,k E Q G,k K K F,k A Q Q,k A O T,k G O B,k A Q S,k G M T,k K Q E,k D O A,k E O T,k E Q A,k A G F,k G Q O,k D G O,k I E L,k K M Q,k K K J,k E L T,k G Q G,k L D A]), ([P L R S,P J K M,N J Q T],[k A A A,k A A B,k A A O,k E T O,k L E R,k L F A,k B T A,k B T K]),
  ([P O R S,N A D E,N F J O,P E J K,P K O Q,N J Q T],[k A A O,k L J R,k L B J,k L O J,k E A D]), ([P I L M,N M Q R,P E J K,P E F J,N I L O,P K O Q,N J Q T,N A D M,N F L O,N E Q R,N I L R,P G I L],[k A A A,k A A B,k A A J,k A A L,k E T L,k B L B,k K K D,k I E K,k L S B,k A F O,k E B E,k E R E,k I K T,k K D E,k A D S,k B I K,k A D I,k L S D,k D K L,k E O T,k L B L,k G G M,k G K Q,k L O J,k D T T]),
  ([P J K M,P K M Q,P L O R,P Q R S,P E F J,P E J K],[k A A B,k G S D,k B D D,k G G M,k D T T,k L O O,k L O J]), ([N B F J,N I L M,N E Q R,P E F L,P K M R,P D F J,N F J L],[k A A B,k A A I,k A A O,k A A Q,k A K L,k D T T,k E A F,k G L A,k K D G,k L F E,k F D E]),
  ([N D Q R,P L M R,N B D J,N A D J,P D F L,P E J K,P D E J],[k A A A,k A A B,k A A G,k A A I,k A A J,k L O L,k J K A,k B O F,k D J M,k K M A,k F A F,k E K E,k J L L,k I J Q]), ([P D Q R,P G J Q,P B F J,P Q R S],[k A A B,k A A G,k A A J,k A A O,k E J M,k F O S,k F T Q,k B F I,k I Q G,k B F G,k D J M,k I G I]),
  ([P D E J,N I L M,P K M R,N B D J,N A D J,P D F L,P E J K,N D Q R],[k A A O,k A A Q,k L S I,k G I A,k F D E,k L F E]), ([P G J Q,P F I L,P Q R S,N A D M,N F L O,P G I L,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k B A I,k B O F,k E F R,k E T L,k J O A,k A T S,k D O D,k E A L,k E D A,k E J M,k I A E,k A A E,k B O E,k F A F,k B A F,k B J G,k I F R,k I O Q,k F T S,k G R K,k J T M,k K F D,k E O F,k G R D,k G J I,k A G Q,k G S B,k L R Q,k K D B,k D Q K,k D Q O,k L S E,k A M G,k L Q D,k B Q A,k F B S,k F D B,k F B B,k G L B,k L B I,k L F Q,k E O T,k L S F,k E Q Q,k L S G,k L S J,k L S K,k D O T,k L O J,k K D M,k L O M]),
  ([N D E J,P B F J,P Q R S,P E F J,P E J K,P G I M,P G I L,P D F G,N A D J,P D F L,N D Q R,N A D M,N F L O],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L O J,k D K S,k B J O,k B L B,k E J M,k D Q A,k D Q D,k A A E,k A D S,k B L A,k I J F,k B D I,k E Q G,k D Q I,k D Q J,k D J M,k D T D,k G T K,k L O L,k J A I,k L O M,k E S E,k G O B,k L O O,k E S B,k E O T,k G T J]), ([P D E J,N D Q R,N A D J,P D F L,P E J K,N B D J,P G I L,P Q R S,P E F J,N I L O,P K O Q],[k A A A,k A A B,k A A J,k A A O,k A A Q,k L J R,k E T L,k J F J,k F D J,k G R D,k L B L,k G G M,k E Q Q,k K K D,k L S K]),
  ([N D Q R,P E F J,N I L O,P Q R S,P E J K,P G I L,P D F G,N A D J,P D F L,N A D M,N F L O,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E T L,k E T O,k B R F,k B L B,k E D A,k A A E,k B J G,k E J D,k A M G,k E O F,k L S O,k D O T,k L S M,k D T T,k G K S,k G L A,k J E J,k E Q S,k L F A,k G J I,k L F F,k E R E,k E O T,k J K O,k K D O,k E A A]), ([N B F J,P K M R,P D F J,P Q R S,P E F L,N I L M,N F J L],[k A A B,k A A O,k A A Q,k L S G,k D T T,k G J I,k J E J]),
  ([N J K M,N D E J,P E K Q,P G I L,N A D Q,N A D J,P D F J,P Q R S,P E F L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k E T S,k E T T,k B O F,k E J M,k K K D,k D Q D,k I B A,k F A F,k I J F,k G T D,k F D B,k D J M,k G L B,k L S R,k I B L,k I G I,k A E A,k L O M,k J E L,k K G E,k I D K,k E A F]), ([P A D E,P J K M,P Q R S,P F G K,P D F G,N A D Q,N A D M],[k A A L,k A A O,k A E A,k A D S,k A A K,k D Q J,k J A I,k J E K,k G T K,k E S E])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N D E J,P E F J,P Q R S,N F L O,P D F G,N A D Q,N A D M,P E K Q,P G I L,N A D J,P E F L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k E T L,k B L B,k E D A,k E J M,k D Q D,k B S D,k B L A,k A M G,k I J F,k G T D,k L S S,k D J M,k D T D,k L S T,k I B L,k D T T,k E A E,k G K Q,k J F Q,k B I O,k G R D,k I G J,k L B L,k E A G]), ([P E F I,N F L O,P Q R S,P G I L,N A D M,P Q S T,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B O F,k E F R,k E T L,k A T S,k D O D,k E J M,k A A K,k A A E,k F A F,k B A F,k B J G,k A R B,k E O R,k E O F,k G Q Q,k L R R,k L R Q,k L S A,k I J J,k B A I,k G S B,k J O A,k L S L,k A G Q,k B D J,k D Q K,k D Q O,k B D I,k L Q D,k L S Q,k F I T,k F O S,k I Q E,k I G S,k L T A,k A F Q,k A L S,k G I A,k J F J,k L J R,k G J I,k G R D,k E O T,k K O I,k L B L,k D L Q,k G G M,k E Q Q,k K K D,k L F E,k F D B,k F D E,k G I B,k K D G,k K D K,k E A F,k E K E,k I D M,k I K A,k D J M]),
  ([P E J K,P F G L,N E J L,P B F L,N B D Q,N A D Q],[k A A G,k A A Q,k I G S,k I Q E,k I D M,k I K A,k D J M]), ([N F G L,N B D J,N E F I,P L O R,N A D J,N J Q R,P L M Q,N G L O],[k A A B,k A A G,k A A I,k A A J,k A A L,k E D R,k A T R,k E K E,k E J M,k D O Q,k I J J,k G G A,k L O T]),
  ([N E J K,N B J L,N F L O,P B F J,N A D Q,P E G L,N B D K,P D R S,N E G I,P E F J,N B D J,N A D J,N J Q R,P G I L,N J K M,P F G L],[k A A B,k A A G,k A A I,k A A O,k A A Q,k A I Q,k E G M,k J O K,k J M T,k D R I,k D L F,k D R L,k I G Q,k I B R,k D J E,k I J S,k I K F,k A S B,k I G K,k G Q S,k I D G,k E T A,k E E J,k K G E]), ([P D Q R,P B F J,N F L O,N A D J,P G I L,N J K M,N E F I,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D K T,k A T O,k L S J,k E T R,k E T S,k B O F,k A T R,k E D A,k K K D,k D O L,k F O S,k F T Q,k A R B,k A T M,k I B A,k F A F,k D O Q,k F B S,k I Q A,k I Q L,k A R A,k G Q Q,k F D B,k A L G,k I A T,k A G T,k D M S,k E E F,k A J B,k I Q T,k G I B,k E O T,k D Q K,k K O I,k L T E,k G K E,k E F F,k L T F,k I G S,k L T D,k A F L,k E A F,k D L L,k G E K]),
  ([P A B F,P B E F,N A D J,N D Q R,N E G I,N F J L,N I L M,P F G L,N J K M,P B F J],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k D K T,k A B R,k E T R,k E T T,k E T K,k F B S,k D O Q,k F J R,k A R B,k A B B,k A B D,k J L Q,k E E F,k K E F,k A R A,k A S D,k I B R,k E F F,k L J T,k D J E,k L O L,k I J S,k E T A,k F I D,k L F E]), ([P K Q T,P A E F,P D F J,P B D K],[k A A B,k A A L,k A A Q,k A A K,k G L A,k A R B,k F S J,k E E F,k A R A,k I B E,k F I D]),
  ([P F G L,N D Q R,N A D J,N I L M,N F L O,P L M Q,N E G I,N J K M,P B F J,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k E T R,k E T T,k B O F,k E T K,k F B S,k D O Q,k F A F,k J L Q,k G B I,k A S D,k J A B,k D L F,k D R L,k L T I,k D J M,k G B E,k I J T,k E F F,k I T M,k A E E,k L T J,k D K M,k L F E,k E T A,k J K R,k J L L,k E E J,k I D L]), ([N K Q T,P B F J,N D Q R,N G J R,N A D G,P D E F,P G L M,N J Q R,N I L M,P K M O,P K M R],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k B R G,k F B T,k B L B,k E J M,k A A K,k L F E,k L F B,k B L A,k F D E,k F D K,k J L E,k K M A,k K O G,k D K R,k A R D,k G O T,k G D A,k K Q O,k K R G,k E D Q,k F T E,k J K I,k A G T,k D Q K]),
  ([P B F J,N A D J,N E F I,N F L O,N J K M,P G I L,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D K T,k L T G,k E T R,k E T S,k E T T,k A T R,k D O D,k E E Q,k K K D,k D O L,k A R B,k I B A,k D O Q,k A E J,k F B S,k G Q Q,k F D B,k J J Q,k I A T,k L T K,k E O T,k E K E,k L T L,k B T L,k F S J,k B T K,k L T E,k G F K,k K O I]), ([N D Q R,N B D G,P D F Q,N F J L,P G L O,P L O S,P L O R,P F J K,P D E G],[k A A B,k A A J,k A A O,k J L F,k E E Q,k K M B,k D I M,k J J Q,k B I G,k J K M,k K Q O,k D Q M,k K J K,k F G L]),
  ([P D Q R,P G K R,P B E F,N E G I,P G J Q,P Q R S],[k A A B,k A A J,k A A L,k A A O,k B L B,k E E Q,k D O Q,k F O S,k F T Q,k B L A,k J E O,k I G R,k I Q B,k G L R,k D L O,k D J E,k K A M,k I G E]), ([N F G L,P L O S,P L O R,P F J K,P B E F,N E G I,P Q R S,N B F G],[k A A B,k A A J,k A A L,k A A O,k A A Q,k D T E,k B L B,k E A L,k E E Q,k D O Q,k A A K,k B I E,k K M B,k B E R,k G T O,k A R D,k G O T,k K O I,k K R G,k J E O,k L T Q,k J J Q,k L T O,k K Q O,k A I J,k F T E]),
  ([P D F J,N D Q R,N A D J,P A B F,N I L M,P K M R,N F L O,P F J K],[k A A O,k A A Q,k A E E,k G L A,k D K M,k L F E,k L O L,k F D E]), ([P M R S,P B D F,P F G L,N F K M,P L O R,P D E G,N F K L,P F K Q,P L M Q,P K M S,P K M R],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k D D A,k D O D,k A A K,k L F E,k G O T,k F M E,k F R O,k K M B,k A E J,k I T Q,k D K R,k E F F,k J A G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N D Q R,P F G L,P Q R S,P D E G,N F L O,N A D J,P D E L,N I L M,N F K M,P L O R,P F K Q,P L M Q,P K M S,P K M R,P A B F,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k B I B,k L T S,k B O F,k E Q K,k E T K,k E D A,k E E Q,k F J R,k G T O,k F A F,k I T K,k B J F,k A M G,k D Q K,k L T T,k F D E,k J K E,k J L L,k D M E,k D S Q,k D L B,k I D J,k B I L,k D J E,k B I M,k I K B,k A F S,k E F F,k K I A,k K O G,k F Q T,k I I J]), ([N D F G,P F G L,N I L M,P D E G,N F K L,N J Q R,N F K M,P L O R,P F K Q,P L M Q,P K M S,P K M R,N A D Q],[k A A B,k A A G,k A A I,k A A J,k D K J,k D Q K,k E E Q,k A E I,k I G L,k L T T,k J E O,k I T Q,k F D E,k E F F,k K O G]),
  ([N A D J,N J K M,N F L O,N E F I,P Q R S,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D K T,k L T M,k E T R,k E T S,k E T T,k F A A,k B O F,k E T L,k A T R,k E A L,k E D A,k E E Q,k K K D,k D O L,k A R B,k D T T,k I B A,k F A F,k B J G,k D O Q,k A K J,k F B S,k A O T,k G Q Q,k B I E,k G E E,k F D B,k B J I,k B J K,k A L G,k I D A,k D J M,k I A T,k B I D,k A T T,k G I B,k E O T,k D R L,k B A M,k B A S,k E E L,k B A R,k L T R,k D K I,k M A A,k F O S,k I I B,k M A B,k A M G,k A M Q,k G K E,k G L A,k G L B,k G L R,k E F F,k L F E,k I K B,k E T A,k D J E,k I D O,k I G E,k D S Q,k K A R]), ([N G L M,N D Q R,P L M R,N B Q R,N F L O,N O S T,N L R S,N E G I,P Q R S,N D J L,P D E F,N D K L],[k A A G,k A A I,k A A L,k A A Q,k E F F,k E K E,k D O Q,k A A K,k J A A,k J J S,k D L F,k D R L,k E D O,k L L E,k K R K,k F G T,k E G G,k D I D,k J B B,k J B J,k J K R,k I T B,k E E J,k I D F]),
  ([N J K M,N F L O,P Q R S,N A D M,N E F I,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A D,k E T R,k E T T,k B O F,k E T K,k E T O,k A T R,k E A L,k E E Q,k K K D,k D O L,k A A K,k A E S,k F A F,k D O Q,k F B S,k F B T,k A E M,k F M E,k I F T,k I G M,k A Q L,k A R F,k I A T,k I E F,k L F A,k L F B,k L F E,k F K E,k F O S,k E Q B,k F D E,k J J Q,k M A E,k L L B,k L Q B,k A I J]), ([P L M R,N A D J,N E F I,P Q R S,P J K M,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D E K,k B S A,k D K S,k E T O,k A T R,k E D A,k L B K,k A R B,k D A O,k D O Q,k J E T,k G Q Q,k J L I,k A L G,k G L R,k F T Q,k G G M,k K I E,k I Q R,k D T T,k E E F,k L S J,k K O G,k E F F,k E K E,k I K F,k J M T,k D J E,k D R L,k I B R]),
  ([P K M Q,N B D Q,N E G I,P E G L,P F G L,P J K M,N A D J,P D F J],[k A A B,k A A G,k A A J,k A A L,k I Q R,k G K Q,k E D A,k D O Q,k I K F,k E E F,k A L G,k D J E,k G G M,k I B R,k J M T,k D R L]), ([N B D Q,P E G L,N E G I,N A D J,P F G L,P L O Q,P D F J,P Q R S,N G K M,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M A I,k D K S,k E T L,k E D A,k D O Q,k E S E,k A R B,k A L G,k G R D,k A R A,k J F J,k J F Q,k J G D,k A J B,k J M T,k E E F,k I J S,k D R L,k D J E,k I B R]),
  ([P A B D,P B E G,N J M O,P D E G,N F L O,N G K M,P Q R S,P J K M,P E G L,N A D M,P B D Q],[k A A A,k A A B,k A A O,k F I T,k I F O,k E T L,k I T S,k G R D,k A Q Q,k E S E,k A Q M,k L M B,k F I A,k E O T,k I J S,k J L O]), ([P K M Q,N A B D,P J K M,P F G L,P D E J],[k A A B,k A A G,k A A L,k G G M,k A A K,k J M T,k F S B,k D L F,k L M M]),
  ([P E F J,P B E F,P Q R S,N G K M,P J K M,P F G L,N J M O,N F L O,P E G L,N A D M,N E G I],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k G A D,k E J M,k D O Q,k I J D,k A A K,k A A E,k E B T,k I E E,k E O R,k I B R,k M A J,k D J E,k M A K,k M A L,k E S E,k G B R,k I R D,k I B E,k I J J,k D L F]), ([P F J K,N G K M,P Q R S,P J K M,P D F J],[k A A O,k A A Q,k G K Q,k J F Q,k E S E,k G R D]),
  ([N G L M,P F G L,P Q R S,P G I L,N E F I,N F L O,N A D M,N L M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M A F,k E F G,k E T A,k E T K,k E T L,k A T R,k E S S,k K K L,k E D A,k E E Q,k A A K,k A A E,k B L R,k B J G,k D O Q,k A Q Q,k I E E,k E O R,k B J I,k E O F,k A L G,k A Q M,k G Q L,k I D A,k I T Q,k A F D,k D A D,k A E F,k D K J,k D K M,k A M G,k M A J,k M A O,k F T Q,k E E F,k M A M,k D I T,k D R L,k A A R,k J M T,k F G S,k L S O]), ([P B D J,P L O R,P Q R S,P J K M],[k A A A,k A A B,k A A L,k A A O,k A A Q,k E T L,k A A K,k F S B,k I R D,k L B L,k G B R]),
  ([P M Q R,P A E F,P D K M,N E G I,N A D M,N B D J,P B E F,N A D J,N L Q R,P F G L,P G I L,P Q R S,P L O Q],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k D K S,k E T L,k E A L,k E D A,k D O Q,k F R K,k G R D,k I A A,k A I J,k J G D,k J D S,k L M S,k A M G,k J F M,k J F Q,k E F L,k E E F,k I B E,k I B R,k I D S,k D J E,k I J S]), ([P E G L,P E F J,P Q R S,P B E F,P J K M,P F G L,P M O R,N F L O,N G K M,N A D M,N E G I,P K M Q,P D F J],[k A A L,k M A M,k I J D,k A A K,k M A L,k A Q Q,k F L Q,k J L M,k M A I,k F I T])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N F J K,P A E F,P Q R S,P F G L,P B E F,P J K M,P M O R,N F L O,N A D M,N E G I,P K M Q,P G L M],[k A A B,k A A G,k A A L,k A A O,k A A Q,k B G Q,k D M S,k E B T,k E E F,k A A K,k B G O,k I J D,k A Q Q,k A R B,k F L Q,k G O I,k B F J,k M A L,k A O D,k G Q Q,k A E D,k L M I,k D K J,k M A T,k G K E,k L F J,k E F O,k J K J,k K G D,k F O S,k I G Q]), ([P F G L,N F L O,P Q R S,N A D M,N L Q R,P G I L,N E F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M A F,k E T L,k E T O,k A T R,k D O D,k E D A,k D O L,k A A K,k A A E,k B J G,k D O Q,k A Q Q,k I E E,k E O R,k B J I,k A Q M,k A E J,k M A G,k A F D,k M A Q,k B F S,k G D K,k B F R,k D L F,k D R L,k I E I,k E E K,k E E L,k D E G,k M A R,k M A S,k L B L,k J E T,k L M M,k M B A,k G L R,k G K Q,k K I B,k K I E,k A M G,k D K R,k L D F,k D K J,k D Q K,k A E F,k A E G,k F G L,k I T Q,k K J F,k K J O,k L E R,k J G R,k E F O]),
  ([P F J K,N F G L,P Q R S,N E G I,P J K M,N F L O,P D E F],[k A A B,k A A J,k A A L,k A A O,k A A Q,k L G I,k B F T,k G E D,k B L B,k E A L,k E E Q,k D O Q,k B I E,k B F E,k B E R,k A T T,k G T O,k D R O,k B A Q,k E D R,k E E K,k E E L,k K O I,k M A R,k L T R,k J E O,k A I J,k A K J,k L T O,k L S J]), ([N E F G,P D F G,P B F J,P Q R S,N F L O,N F G L],[k A A B,k A A J,k A A L,k A A O,k A A Q,k B A E,k E D R,k B L B,k A A K,k E E K,k E E L,k B L A,k A R B,k K M B,k E D Q,k G Q Q,k G O T,k K O I,k K R G,k L S J,k J K I]),
  ([P L O R,N B E F,P G I L,N L Q R,N A D J,P J K M,P B F J,P L O Q,P Q R S,N F G L,N D Q R,N E F I],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k D K S,k E T L,k E T O,k A T R,k A R B,k D A R,k D O Q,k G Q Q,k J L J,k L O T,k L O I,k L O S,k L B L,k G O I]), ([N K M Q,P A F G,N A D M,N G K O,N M Q R,N M Q S,P O R S],[k E S E,k L D E,k I E M,k E J S]),
  ([N B D J,N D Q R,P Q S T,P Q R S,N F L O,P G I L,N L Q R,N A D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k L T B,k D R B,k E T L,k B J O,k B L B,k E E Q,k E J M,k A A E,k A T R,k D O L,k M A F,k M B B,k B J G,k B L A,k E O R,k E Q G,k D O Q,k A Q Q,k I E E,k M B D,k B J I,k E O F,k G O B,k D M S,k D T T,k A E D,k D K J,k M B E,k G B S,k I D D,k I J J,k D L J,k D I T,k M B F,k I B S,k D O A,k E K G,k E O T,k D S D,k A G F,k K K T,k G F R,k G Q I,k G Q K,k M B G,k G E G,k G O I,k E O D,k L F Q]), ([P B D J,N F L O,P Q R S,P J K M],[k A A A,k A A B,k A A J,k A A L,k A A O,k M A R,k E T L,k A A K,k A A E,k E O T,k B J G,k F S E,k E O F,k L E S,k F S F,k E Q S]),
  ([N L O R,N K M Q,N G K O,N A D M,P D J M,P Q S T,P Q R S,N G J M,N F G L,N F L O],[k A A O,k E K G,k D O A,k E O T,k A A E,k A G F,k E O R,k K K T,k G Q I,k G Q K,k M B G]), ([N K M Q,P G L Q,P Q R S,N E F I,N A D J,N B E F,N A D M,P D J M,P Q S T,N G J M,N F G L,N F L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D I T,k D K S,k E T L,k A T R,k B L B,k E E Q,k A A E,k A R B,k B J G,k D O Q,k B L A,k I B S,k G Q Q,k E O F,k D S D,k G F R,k M B K,k L B L,k L O T,k G R D,k J F I]),
  ([N F L O,P G I L,P Q R S,P Q S T,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L R O,k E T L,k E T M,k B J O,k E D A,k E J M,k A A K,k A A E,k B J G,k I A S,k A R B,k E Q G,k B J I,k L T B,k G Q Q,k A T R,k D O L,k M A F,k M B B,k D O Q,k A Q Q,k G O B,k I E E,k M B J,k E K J,k M B D,k A L G,k M B I,k D M S,k D T T,k F O S,k A E D,k L S J,k D K J,k M B E,k G B S,k I D D,k I J J,k D L J,k D I T,k M B L,k G E G,k G G M,k G O I,k E O D,k D S L,k L F Q,k I G F,k E O T,k K O I,k L O T,k L T E,k K B I,k L F J,k E K L]), ([N F J K,P G L O,P L O R,P F G K,P K M Q,P A B D,P J K M,P Q R S],[k A A B,k A A G,k A A L,k A A O,k A A Q,k M A R,k D T T,k A A K,k A G T,k A R B,k D Q K,k G Q Q,k G J S,k K O I,k K O J,k L S J,k J L I]),
  ([P J K M,N F G L,P K M Q,P L O R,P Q R S,N I L O,P F L O,N A D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M A R,k B G K,k E T L,k E T O,k B L B,k E E Q,k E J M,k A A K,k B S L,k B G L,k D A R,k B E R,k B L A,k A Q Q,k A R B,k F L Q,k J E K,k J E T,k G Q Q,k G J I,k G L R,k K D I,k B A B,k B A I,k B A O,k D O S,k L O T,k D O T,k G F E,k I J J,k G G M,k D L F,k E D Q,k E D R,k L M M,k K M K,k M B O,k G Q L,k B G T,k G K Q,k K I E,k K I F,k D Q M,k L D F,k E G R,k F G L,k F D K,k K J J,k L E D]), ([N D Q R,N B D G,P D F Q,P K M O,P M O S,N F J L,P F J K,N I L O,P G L M,P L M R,P G L O,P L O R,P D E G],[k A A J,k A A Q,k J L E,k L T O,k K M A,k D I M,k F D K,k J K M,k L F B,k D Q M,k K J G,k F G L]),
  ([P D Q R,P G M R,N F Q R,P B E F,N E G I,P M O S,N K R S,P G J Q,P Q R S],[k A A B,k A A J,k A A O,k L T Q,k E E Q,k F O S,k F T Q,k K R J,k I G R,k I Q B,k D L R,k D J E,k K A O,k I G E]), ([P B E F,P F J K,P K M O,P L O R,P Q R S,N I L M,N G J M,N F G L,P G I L,P F L O,P L O Q],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k G A G,k K F Q,k B R G,k E G A,k E K E,k F B T,k B L B,k E D A,k E E Q,k A A K,k B I E,k G A E,k B A B,k D B L,k B E R,k G T O,k A T T,k B A T,k D O S,k E D R,k K M B,k K O I,k G O T,k J E O,k D D A,k G L R,k F D E,k B M Q,k M B S,k J K M,k M B R,k I T O,k F G Q,k D I D])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F J K,P K M O,P L O R,P Q R S,P F L O,N I L M,N G J M,N F G L,P G I L,P L O Q],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M B T,k B L B,k E E Q,k A G Q,k D R L,k B E R,k A T T,k D Q M,k G E E,k J E J,k D O O,k G J I,k K D I]), ([N F G L,P L O R,P F L O,P Q R S,P G I L,P L O Q,P K M Q,N A D M],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k K F Q,k E K E,k B L B,k E D A,k E J M,k A A K,k B L A,k A R B,k A O T,k G Q Q,k G M T,k K G F,k K Q E,k M B Q,k B L F,k E Q O,k E Q R,k K K D,k F B T,k M D A,k D T T,k E E F,k K F R,k I O O,k G O T,k G J I,k D D A,k K D I,k F D E,k D O O,k B M Q,k K O G,k G D A,k L S J,k D L F,k E D Q,k I G B,k F K E,k I S S,k A G T,k D Q K,k J K I,k J K K,k K R J,k E D T]),
  ([N F J K,P A D F,P Q R S,P B D F,P F L O,P L O R],[k A A B,k A A L,k A A O,k A A Q,k K F R,k D M S,k D T T,k A A K,k A E D,k A G T,k I F T,k I S S,k F K E]), ([P B D J,P J K R,P F K Q,P L O R,P Q R S,P G I L,P A D F,P K M Q],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M A R,k E T L,k A A K,k K K D,k F G T,k I R A,k I S S,k E G A,k D I D,k G B J,k F K E,k K I K,k I F S,k I T R]),
  ([P L M R,N B D J,P F G L,N D Q R,N E G I,P Q R S,P B E F],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k B O F,k D R B,k E E Q,k D O Q,k F A F,k A R B,k J L L,k G Q Q,k L L E,k K I A,k K O G,k G L R,k J E O]), ([N J K M,N L M R,N K R S,P G I L],[k A A A,k A A J,k F A A,k K K D,k D D A,k F D E]),
  ([P J K R,P B D F,P L O R,P F G L,P Q R S,N D Q R,P K M Q,P G I L,N E G I,P F K Q,N D G I,P A D F,N D F M],[k A A A,k A A B,k A A J,k A A L,k A A O,k M D E,k E T L,k E A L,k A G Q,k D O Q,k A A K,k A I J,k M D F,k G O T,k J G S,k D I L,k M D G,k F G B,k J E T,k J L I,k F G K,k F G L,k K I B,k K I K,k K J O,k I T Q,k L D F,k E F K]), ([P J K M,P D E G,P K R S,P F L R,P L O R,N G L O,P B D F,P Q R S,N D F M,P K M Q,P A E F,N A D M],[k A A A,k A A B,k A A J,k A A L,k A A O,k M A R,k E T L,k E A L,k A A K,k L M M,k A I J,k A Q Q,k J E T,k D Q T,k A Q M,k F G K,k F G L,k A O F,k K I K,k K J L,k K J M,k I T Q,k J G O,k E F O]),
  ([P M R S,P B D F,P F G L,P L O R,P D E G,P F K Q,P L M Q,P K M S,P K M R],[k A A A,k A A B,k A A O,k E T K,k G T Q,k B J F,k L T T]), ([N D Q R,P F G L,P Q R S,P L O R,P F K Q,P G I L,P K M Q,N A D M,P F L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B E J,k B J T,k J K S,k B O F,k A A K,k I B A,k A M M,k A M T,k F A F,k D K J,k D Q K,k A M E,k A E G,k A G Q,k A G R,k M D D,k A D J,k I T I,k F L J,k A T R,k D O Q,k M D I,k E R A,k K M B,k M D J,k E Q Q,k E Q R,k K K D,k F D B,k M D K,k F D E,k K M A,k M D F,k E F F,k I R A,k I T M,k G B J,k K I G]),
  ([P B D F,N E G I,N A D K,P L M R,P D E G,P Q R T,N J Q R,P L M Q,P D F T,P L O Q,N B D Q,N B F L,P F I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A Q,k A I G,k B O F,k E E Q,k A A K,k F A F,k J E O,k A E M,k I Q A,k J F B,k K O G,k E D B,k E F F,k A L K,k I J O,k J E Q,k D J E,k D S Q,k I D J]), ([P D E G,P L M R,N A D Q,P Q R S,P L M Q,P F G L,P Q R T,P D F T,N B D Q,P F I L,P F L O,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B O F,k B J Q,k D E E,k E D A,k A A K,k F A F,k I Q M,k A L G,k A R B,k A K K,k A L S,k A O T,k A R A,k G Q Q,k D J M,k G J I,k A F F,k K G E,k K D G,k I G I,k B A D,k B A I,k D T T,k D R L,k A T R,k I I B,k M D M,k D Q K,k A M G,k A M Q,k G K E,k G L B,k G L R,k E F F,k I K B,k D J E,k I D O,k I G E,k D S Q,k K A R]),
  ([N J K M,N M R S,N A D Q,P F G L,P Q R T,P D F T,N B D Q,P F L O,P L O R,P Q R S,N M Q R,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k F E E,k B E J,k E F S,k B O F,k B J Q,k K K D,k A A K,k F A F,k E G A,k F D B,k F D E,k A R B,k I Q M,k M D O,k G Q Q,k A K K,k D O Q,k K G E,k D J M,k A T R,k I G I,k B A F,k B A G,k I J B,k G S I,k A G Q,k L S R,k D Q M]), ([P J K M,N A D Q,P F J K,P K M Q],[k A A B,k A A G,k A A J,k A A L,k G K Q,k E D A,k A A K,k A M G,k J E T,k D K J,k A E I]),
  ([P L O R,P K M Q,P F L O,P Q R S,P G I L,P Q R T,N A D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E F R,k B J Q,k E D A,k A A K,k I B A,k A A E,k I A L,k A R B,k D E L,k K G G,k A R A,k G Q Q,k M D B,k K G F,k M D L,k F O S,k F T Q,k J M R,k A F F,k I Q O,k A K K,k D J M,k I G I,k D T T,k M D R,k E Q Q,k E Q R,k K K D,k M D Q,k F D B,k G T F,k G T Q,k L F E,k D Q F,k B J D,k G L A,k G S G,k A D O,k A M G,k B A F,k M A B,k A T R,k D K F]), ([N J K M,N L O R,P G I L],[k A A A,k A A I,k A A J,k A A O,k E T R,k K K D,k B R G,k F B S,k F D J,k I A T])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P E G I,N L O R,P G I L,N E Q R,N K M O,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M D T,k B O F,k J O B,k A T R,k B L B,k E J M,k B O E,k G G M,k G S S,k A T S,k B L A,k B K I,k I J F,k G S L,k D T D,k F A S,k G R M,k L F Q,k K K K,k F D J]), ([N F I L,P B F J,P G I L,P Q R S,P D E G,N G J M,N M Q T,N L O R],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G I,k E L M,k M D T,k E E Q,k A A K,k A A E,k K K F,k K K J,k A Q Q,k A R B,k F F G,k A Q S,k G Q Q,k G O B,k L R S,k G F K,k L S J,k L S B,k J L M,k E L T,k F E R,k K M Q,k G Q O]),
  ([P I L O,N F K L,N B D J,P K M Q,P D E F,P D F G,P F I L,N K M O,P G I L],[k A A A,k A A B,k A A J,k K E O,k K K K,k E T R,k D R B,k B L B,k E J M,k G E G,k G J S,k F L Q,k B L A,k D L J,k E D Q,k I D D]), ([P D F J,P K M Q,N L O R,P G I L,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M D T,k B O F,k B L B,k D O D,k E D A,k E J M,k A A K,k A A E,k B S L,k G K Q,k B O E,k B L A,k F L Q,k F S B,k G O I,k J E K,k F F G,k B G Q,k D T T,k B K I,k A E E,k A E J,k G J I,k G O B,k B G O,k D K J,k M E A,k G J K,k D O Q,k A D K,k A L G,k M E B,k G G M,k J O A,k D K D,k M E D,k F D J,k L F Q,k E S B,k F A S,k G J S,k K L K,k E D Q,k G D A]),
  ([P O R S,P F J M,P A B D,P K O Q,P M O Q,P G I L,N G J M,P B D F,N F Q R,P F K Q,N D F O,N A D M,N F Q T,N M Q T],[k A A J,k A A L,k A A O,k A A K,k K J Q,k L F Q,k J I A,k D L E,k E R A,k L I D]), ([P K M Q,P G I L,N A D M,P Q R S,P F L O,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M D S,k E D D,k E A L,k E D A,k E E Q,k A A K,k A A E,k B S L,k M D T,k M E E,k F F G,k A Q Q,k F S B,k G O I,k J E K,k J E T,k A M G,k A M R,k E B T,k J A E,k D B E,k G O B,k A I J,k G J I,k G L R,k D Q K,k A M E,k K F J,k K F O,k M D R,k M E A,k D I L,k F O S,k D O Q,k F G I,k F G L,k G F E,k M E F,k F D J,k F E R,k K K J,k J L M]),
  ([N E F G,N B D M,P G K M,N K R S,N E G I,N J Q R,N A D J,P E F J,N A D Q],[k A A B,k A A G,k A A J,k D L F,k D R L,k B L B,k I G Q,k I B R,k B L A,k D J E,k E D Q,k I L R,k K G B,k E F E]), ([P J M O,N K R S,N A D J,P G K M,P Q R S,P M O R,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k D A D,k E T S,k B O F,k D K S,k B L B,k E E Q,k E J M,k A A E,k I A L,k B O E,k A Q Q,k A R B,k B L A,k D F D,k D B M,k E I O,k F S M,k G Q L,k J L M,k G Q Q,k J E M,k J F D,k J G B,k E I E,k E O E,k F B E,k F O S,k F T Q,k G J I,k G L R,k A J F,k K D Q,k K I J,k B D A,k J O R,k B G R,k D S L,k D T T,k E E F,k L S J,k M E I,k K O B,k I J J,k J O M,k E L J,k E K D,k J O O,k D I T,k I B S,k I G F,k D S D,k K B G]),
  ([P E F G,P D E J,P F G K,P G K M,P J K O,P M O Q,N A D M,P F J M,N A F I,P G I L,P J K R,N E Q R],[k A A B,k A A G,k A A L,k A A O,k G D F,k K B T,k A A K,k A L F,k D I A,k D O L,k G O T,k K D D,k K R E,k D T T,k D M Q,k I E B,k J O A,k D J M,k J D G,k I M D,k F I E]), ([N E G I,P G J M,P J K R,P Q R S,P J K O,N A D M,P G K M,P G I L],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k B L B,k E D A,k E E Q,k E J M,k D O Q,k A A K,k A A E,k B L A,k B B K,k I E J,k B F B,k I E L,k A L G,k F K G,k J A J,k A R B,k F F G,k J I J,k B B J,k D L O,k B E T,k A G D,k D M I,k A E G,k A L S,k A O T,k D K J,k G J I,k A M G,k A M Q,k M E K,k G L R,k D L F,k D R L,k I E G,k L G E,k E E F,k F T Q,k G K S,k J D K,k A J I,k E S I,k L G D,k I O B,k D J E]),
  ([P I L O,P M O R,P G I L,P Q R S,N A D M,N K M Q,P J O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k E T S,k E F R,k B R G,k B L B,k E A L,k E J M,k K K F,k A A K,k A A E,k I E O,k B L A,k B T D,k G O D,k I E E,k D F D,k G O T,k K K K,k M E J,k K K J,k B F B,k I E L,k I K O,k M E L,k B E T,k A G B,k D M I,k A D S,k A T R,k J R M,k A T S,k B A F,k J E I,k G J I,k K D D,k M E K,k D T T,k L O J]), ([N O R S,P F L O,N A D M,P Q R S,N K M Q,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G I,k E T L,k F F K,k E D A,k A A K,k E R Q,k A R B,k M E M,k G Q Q,k F D J,k K G F,k L B L,k G R D,k I A A,k I F Q,k J D S,k D M S,k A E G,k J F Q,k D K J,k A M G]),
  ([N D F M,N F M O,N K M Q,P O R S,P Q R S,P D E G,P Q S T],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k E T S,k E E Q,k A A K,k J A J,k A Q Q,k J B D,k J D S,k E Q S,k I A A,k L D E,k E R J,k G Q K]), ([P M O R,P G K M,P F J K,P F G K,P O R S,N A D M,N K M Q,P Q R S,P D E G,P Q S T],[k A A B,k A A G,k A A J,k A A O,k E D A,k G R B,k G T T,k M E Q,k A E G,k D K J,k A M G,k G K A,k J D K,k L E S,k E Q S]),
  ([P D F J,P J K O,P Q R S,N E G I,N A D M,P G K M,P G I L,N M O R,P F J K,P F J M],[k A A I,k A A J,k A A O,k L G I,k B I A,k G K S,k A A E,k E R M,k F F G,k G L F,k G L D,k L E G,k E R G,k E R A,k M E L]), ([P G K M,P F O Q,P O R S,N K M Q,N A D M,P Q R S,N E G I,P G I L,P F J K,N K M R,P F G K,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k E T S,k B L B,k E D A,k E E Q,k D O Q,k A A K,k I A B,k B G T,k B L A,k M E R,k A O M,k A Q Q,k F F G,k D B J,k D B F,k E Q S,k M E S,k A M G,k D K J,k D Q K,k A E G,k J A J,k J A K,k E R G,k D L O,k F S L,k J F D,k I B F,k F G I,k F G L,k K J I,k K J Q,k L D R,k J G T,k E F E])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N E F J,N E G I,P Q R S,N K M Q,P O R S,N A D M,P G I L,N K M R,P F G K,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G G,k E T S,k E E F,k E D A,k D O Q,k A A E,k B I E,k E R M,k F F G,k B J A,k D B F,k M E T,k E S B,k M A O,k G T T,k A M G,k M E Q,k D K J,k A E G]), ([N G K M,N F J M,P F L O,P Q R S,P G I L,N K M Q],[k A A A,k A A L,k A A O,k E S E,k E T S,k A A K,k A A E,k I A O,k L F O,k K E T,k G O F,k F D G,k K K K]),
  ([P M Q R,P F G K,N F J M,P J K O,P D J M,P O R S,P Q R S],[k A A L,k A A O,k A A Q,k G Q I,k A A K,k D G T,k G R D,k A A E,k I A L,k K E S,k D G S,k J G A,k D F B,k D O F,k L R O,k E S I,k G R B,k I E S]), ([P M O R,P A E F,N A D M,P E F J,P B E F,N E G I,N A D J,P G K M,P F G K,P D J M,P J M Q,P O R S],[k A A G,k A A O,k A F O,k I E G,k I B R,k A R O,k G Q F,k L F Q,k A F M,k D J E,k A R M,k K E J,k F S R,k A E D,k I B E,k D K J,k F I J,k G K A,k I L R,k L E S,k E F A]),
  ([N E F G,P F L O,P Q R S,N A D M,P G I L,N K M Q,N K M R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G I,k M E O,k E T S,k A T S,k D L F,k D R L,k B L B,k E D A,k A A K,k A A E,k A T R,k B L A,k A Q Q,k I E E,k J E B,k E R M,k F F G,k D O Q,k E D Q,k A F D,k A L G,k M F A,k A F O,k A L E,k F O T,k I B R,k I E G,k I E K,k A E E,k D J E,k M F B,k D K J,k G K A,k L E S,k D L D,k E G Q,k A Q R,k M F D,k G Q O,k E M T,k K F T,k M F E,k D L E,k E M R,k F S L,k G Q E,k I B E,k F I E,k I L R,k E F A,k E F E,k G K B,k L E G]), ([N K O Q,N M O R,N A D M,P E F G,P F G K,P G K M,N E Q R,N O Q T,N O Q R],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k D L E,k G D F,k K B T,k E S K,k F F G,k L E G,k D I A,k D O M,k E A Q,k E R A,k F I E,k I K Q,k K D D,k I M D,k D T T,k D J M,k I E B,k L I Q,k E M R]),
  ([P K O Q,N A D E,P D F J,P J K O,P O R S,P E J K],[k A A B,k G K S,k G G Q,k D T T,k L O J]), ([P F G K,P J K O,N A D M,P E F G,P G K M,P O R S,P Q R S,N I L R],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k F T T,k G D F,k G R L,k I E M,k L G I,k E D A,k A A K,k A A E,k A G Q,k D O L,k A G D,k A R B,k E R M,k F E O,k D Q K,k D M O,k A R S,k A M G,k J A I,k J O A,k A D S,k M F I,k E S I,k J B K,k J D J,k J R G,k A M B,k G R B,k G I T,k G J I,k M F G]),
  ([N K O Q,N J O R,P J O Q,N A D J,N F G K,P E F G,P D J M,N I L R,N G J M,N K M O,N O Q S,N O Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E O G,k F B I,k F E Q,k B O F,k E T L,k E T O,k E J B,k B E O,k B L B,k E E Q,k E J M,k B J L,k B Q I,k B O E,k B Q D,k L D I,k B G Q,k B L A,k K K J,k E L T,k B G O,k D T D,k F S L,k G Q E,k B G G,k I B T,k I J F,k I J J,k L E G,k D J S,k G I D,k E K D,k I L I,k J O O,k D I T,k F J L,k I B S,k K B D,k D S D]), ([P J K O,P G K M,P Q S T,P E F G,P G I L,P O R S,N A D M,N K M Q,P Q R S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k L G I,k E T S,k E T O,k B L B,k E E Q,k E J M,k A A K,k I A K,k A A E,k B L A,k A Q Q,k A Q S,k I E E,k E R M,k F F G,k L G A,k G Q O,k D B F,k K M Q,k M F J,k D M I,k D T D,k E J S,k I E L,k I J F,k M F K,k A D M,k F S F,k G G Q,k K K S,k I J J,k J O B,k G Q K,k D K F,k L D D,k G F R,k E L T,k D S D,k J M S,k I B S,k D I T]),
  ([P G K M,P F L O,N A D M,P Q S T,P E F G,N K M Q,P G I L,P Q R S],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k M E O,k E T S,k E J M,k A A K,k A A E,k I A L,k M F L,k I E E,k J E B,k D B M,k E Q S,k K K F,k I D D,k A F D,k D B J,k G T G,k G T R,k L D E,k L E S,k F D G,k G T J,k D Q G,k D L K,k K F B,k D Q I,k A D O,k G E J,k G J D,k D K E,k K A A]), ([P G I L,P Q R S,P Q S T,P Q R T],[k A A I,k A A J,k A A L,k A A O,k A A Q,k A A K,k A A E,k I A L,k A R B,k F F G,k L R O,k M B M,k A R A,k M E G,k A S J,k D B F,k D B M,k M E O,k A Q L,k M F F,k G T S,k M F M,k B L D,k E S E,k K K K,k G Q I,k G T K,k F D G,k K A A,k K K T,k B A A,k E F J]),
  ([N K M O,P K M Q,P O R S,P D E G,N J K O],[k A A A,k B S G,k E T R,k L M B]), ([N J K O,P F I K,P O R S,N G K M,N G I L,N O Q R,N K Q S,P D F I,N E J K],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D M B,k E G Q,k E G I,k B E L,k E D L,k E E Q,k E J M,k A A K,k L F F,k I A R,k B E K,k F M E,k F S J,k G K O,k E K G,k A D L,k I D D,k I J J,k K T F,k J Q K,k D L G,k E J G,k D K G,k J Q G,k J Q J,k E M F,k D R S,k K L E,k I B S,k M F Q,k D J B,k B S I,k I A T,k J O I,k E O M]),
  ([P K M O,N A D J,N G I L,P G I O,N B E F,P M O Q,N E J K,N M Q R,P O R S],[k A A B,k A A G,k A A I,k A A J,k A A O,k B K S,k D K S,k D L T,k B E L,k E E Q,k I A T,k B M O,k G O B,k A D L,k B E K,k E O M,k J O K,k D R M,k J O I,k D K G,k J O G,k D J B,k E M B,k I B S,k B R O,k D R S,k G F A]), ([P F I K,P K O Q,N G K M,N G I L,P Q R S,P O R S,N K Q S],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k L D M,k B E L,k D S S,k E B R,k E D L,k E D A,k E J M,k A A K,k D G Q,k F F G,k B E K,k A M G,k I J F,k D G O,k L I J,k L J R,k D Q L,k G K L,k M F R,k F L S,k F S F,k G O Q,k J G A,k I J J,k K T B,k G R D,k E J G,k E S E,k M F S,k B S J,k E S B,k G O I,k L F Q])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P K O Q,N G K M,P O R S,N K Q R,N G I L,P Q R S,N K Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k L D M,k M F T,k B O F,k D S S,k E D L,k E J M,k A A K,k F F G,k B E F,k E L G,k B O E,k I J F,k E J Q,k E I O,k L J R,k G O B,k I A T,k E O M,k J O I,k D O O,k G D A,k G D E,k K L L,k K R S,k E L E,k L F F]), ([N G K M,P O R S,N K Q R,N G I L,P Q R S,N K Q S],[k A A I,k A A O,k M G A,k A A E,k E S I,k F F G,k B L T,k D B E,k K L G]),
  ([N K O Q,P E F I,N G J O,P D J M,P D E J,P O R S,N G J M,N K M O,N O Q R],[k A A A,k A A B,k A A G,k A A L,k A A O,k E D F,k F B G,k F E O,k B O F,k A A K,k B Q I,k B O E,k A Q R,k E I O,k G Q O,k K K I,k K M O,k G I D,k G Q E,k J O O,k L E G,k E L J]), ([N F I K,P O R S,P D G I,N I K O,N K M O],[k A A G,k A A O,k E L E,k E K T,k E I R,k L E S,k G M A]),
  ([P K O R,P O R S,P Q R S,N G I L,N K Q S,N A D J,N E J K,P J K M,P G K M,P D F I,P F I K],[k A A B,k A A G,k A A J,k A A O,k D D R,k G K M,k D K S,k E G I,k D M F,k E D L,k E J M,k G Q T,k L E S,k A A E,k E I R,k A O O,k I A R,k J B R,k F Q Q,k F S E,k G K K,k F R T,k A S G,k E K A,k I J J,k F A S,k B K L,k L F Q,k L R B,k G M Q,k G R D,k F B B]), ([N K M Q,P A B D,P F I K,N G I L,N A D J,P Q R S,N K O R,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k F B B,k F A D,k B E L,k D S S,k E J M,k A A E,k B E K,k L Q Q,k I B T,k F F G,k D J O,k F I E,k I M F]),
  ([P O R S,N G I L,P Q R S,N K Q S,N A D M,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k L G I,k M G B,k B O F,k B E L,k D M F,k D S S,k E D L,k E D A,k E J M,k A A K,k A A E,k B O E,k B E K,k I E L,k I J F,k A O M,k F F G,k E I O,k B L E,k I E D,k G M M,k A Q Q,k I E E,k A E B,k D K O,k I B T,k I D D,k D K K,k D J O,k D L G,k M G D,k G M B,k L J R,k M G E,k M G F,k E G Q,k F S F,k J G A,k I B I,k G R D,k M G G,k G B F,k G M Q,k F A S,k L F Q]), ([P A B E,P G I R,N J Q R,N G I L,P B E J,N A D Q,N A D J],[k A A B,k A A J,k I G F,k E E Q,k K B F,k I B S,k D R S]),
  ([P J K O,N K M O,P K M Q,N G I L,N A D J,N O R S,N I K R,P Q R S],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k B S J,k D B D,k L G I,k D K S,k B E L,k D M F,k D S S,k E D L,k E I S,k E I T,k D O D,k E A L,k E J M,k E R Q,k A R B,k F S B,k A E J,k A K J,k I J F,k B T D,k G Q Q,k I B I,k I J J,k D K O,k G G M,k G O T,k G M B,k B B T,k D S L,k B R D,k K T G,k F B K,k B B S,k B R B,k E K I,k J L J,k E J L,k F I T,k F O S,k L S J,k M G J,k K O I,k D J B,k D J K,k E O T,k I Q F,k J R A]), ([N K M O,P F I K,N G I L,N O R S,N K Q R,P K M Q,P Q R S,N A D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D B D,k E T R,k B E L,k D M F,k D S S,k E D L,k E I T,k D O D,k E A L,k E E Q,k E J M,k A A K,k B E K,k A G E,k I J F,k A R B,k F L Q,k F S B,k G O I,k J E K,k G G M,k G Q Q,k A D M,k A E D,k I D D,k A I J,k I J J,k G J I,k D S L,k D K K,k D L G,k G K L,k K D A,k B Q G,k M G K,k E J D,k B S E,k L Q F,k E K G,k E O T,k J Q K,k J Q I,k D K G,k D J B,k I B S,k D R S,k G E T,k K T S,k E J L,k J J O,k M G J,k F O S]),
  ([P E J K,P E G I,P B F I,N D Q R,P D E J,N G J M,P M O R,P K M R,P A B E],[k A A A,k A A G,k A A J,k A A O,k A A Q,k A L O,k J K A,k F J J,k G I A,k E R A,k K S G,k L F E,k G I R,k E J D,k E R L,k K B M,k J K B,k E M E,k I L G]), ([P A B E,N D Q R,P M O R,N J K M,N J Q R,N G J M,P K M R,N G I L,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k E Q L,k B E L,k D S S,k E E Q,k E J M,k B E K,k E K E,k I B S,k I B T,k I J F,k D R S,k D J O,k A D M,k M G M,k J O J,k J O K,k E J D,k D K G,k K S M,k G E L]),
  ([P I M O,N E J K,N J K M,N A B E,N I K R,P E F I,N J Q R,P M O R],[k A A A,k A A I,k A A L,k A A O,k K S M,k E K R,k K S G,k A A K,k G A A,k G O T,k D J B,k K T J,k J O I,k E O O]), ([N E J K,N A B E,N O R S,N J K O,N K Q R,P I L O,P E F G,P D F I,P F I K,P K M R,N D Q R,P D G I,N J K M,N I K R,P E F I,N J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E G O,k J O G,k J Q G,k F F K,k E J M,k A A K,k E M G,k M G Q,k J L B,k E J D,k J L A,k J O J,k E M E,k D D A,k L F E,k G O T,k F S J,k K S F,k I J J,k E O T,k D J B,k J Q A]),
  ([N D Q R,N J K O,N G J M,N O R S,N K Q R,P F I K,N J K M,N I K R,N J Q R,N G I L,N A D J,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D K T,k E T T,k B E L,k D M F,k D S S,k E B R,k E D L,k E I T,k F F K,k D O D,k E J M,k B E K,k J L Q,k M G O,k A E J,k I B T,k I D B,k I D D,k I J F,k A A S,k I B K,k D K O,k D J O,k D K K,k D L G,k M G R,k G B B,k J K A,k L F E,k E R A,k K S F,k K S G,k E R L,k E O T,k E J D,k J K B,k J L A,k E M E,k I L E,k J A T,k F T G,k D I A,k D K E,k F G T,k J Q O,k I L B,k J J A]), ([N A B E,P F L O,N J K O,N B D Q,N B E F,P A F G],[k A A B,k A A J,k A A Q,k D J B,k E J M,k J Q I,k I B K,k I Q E])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N J K O,N A D J,N G I L,N O R S,P Q R S,N G J M,N K Q R,P F I K,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D L A,k F E F,k D G E,k B S I,k B G E,k B E L,k D M F,k D S S,k E D L,k E I T,k F F K,k E A L,k E E Q,k E J M,k A R B,k D B G,k F F I,k B E K,k A K J,k I B T,k I D D,k I J F,k G Q Q,k D J O,k D L G,k A L M,k A L S,k G I Q,k G J I,k K D A,k M G S,k F O S,k F T Q,k L S J,k A J A,k I Q J,k I J J,k K S L,k K S M,k E O T,k E J D,k M G T,k K O E,k I B S,k D R S,k J O J,k B D J,k G I A,k B D I,k L F E,k I G G,k E M E,k I L J]), ([N A D J,P F I K,N G I L,N O R S,N G J M,N K Q R,P Q R S,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k L G I,k M I A,k B G E,k D K S,k B E L,k D S S,k E D L,k F F K,k E A L,k E J M,k A A E,k E R Q,k A R B,k B E K,k D B K,k G O D,k A K J,k I B T,k I D D,k I J F,k L B M,k B T D,k G Q Q,k D B I,k E Q R,k D J O,k D L G,k G G Q,k G O T,k J L J,k J O G,k D D A,k F T Q,k L S J,k E M E,k I Q J,k K O E,k K S M,k E J D]),
  ([P F I K,P K M Q,N G I L,P Q R S,N A D M,N K Q R,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k D G E,k M G L,k B E L,k D M F,k D S S,k E D L,k E I T,k F F K,k E A L,k E J M,k A A K,k A A E,k F F I,k B E K,k E K E,k D B K,k A K J,k I E L,k I J F,k A R B,k G O D,k L B M,k M I B,k G Q Q,k A E M,k A E O,k A E S,k A F B,k F L S,k F M E,k I F T,k A F D,k F O S,k L F E,k F K E,k D O J,k L L B,k J K B,k A G T,k A I J,k I J J,k D Q L,k D Q Q,k D R M,k J K L,k L R K,k B G J,k E O T,k E M G,k K S F,k J L B,k F M F,k F M G,k E J I,k K T G,k K T R,k E Q B]), ([P L O R,P G K Q,N G I L,N F I K,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k B G D,k B O F,k E K Q,k E I T,k E D A,k A A K,k D T T,k B O E,k K S F,k A R B,k E E D,k E I O,k G O T,k G Q Q,k E L J,k K S L,k K O B,k G D Q,k L S J,k D I A,k J K T,k F G Q,k D Q Q]),
  ([P D G I,N D Q R,P M O R,N F I K,P I K Q,P K M Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k B O F,k A A K,k B O E,k E I O,k G L S,k G M F,k J K T,k B G I,k E L B,k E L J,k L F E,k G O T,k E M E,k K S G,k J L A,k E J D]), ([N D G I,N F G K,P Q R S,N O R S,N A D M,P G K Q,P K M Q,N G I L],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k A O L,k D K O,k D Q Q,k B E O,k D O D,k E A L,k E D A,k A A K,k E D B,k A E K,k A E J,k A I J,k A O M,k A O Q,k F L Q,k F M E,k I F T,k A Q A,k E M K,k F K E,k L F E,k L L B]),
  ([P K M Q,P Q R S,N O R S,N A D M,N G I L,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M I D,k B O F,k E K Q,k D S S,k F F K,k E A L,k A A K,k B E F,k E L G,k B O E,k A K J,k A R B,k E K A,k D M K,k E I O,k G Q Q,k M I G,k G L S,k G M F,k M I F,k B G I,k E L B,k F O S,k L S J,k L F E,k I I A,k I I D,k E M E,k K S M,k K O E,k D O B]), ([P B D M,P A B D,N A D M],[k A B I,k A B F]),
  ([N D M Q,N L O R,N K Q S,N A D J,N G I L,P G I Q,N O Q R,N B E F,N B D G,P D O Q],[k L R B,k A S O]), ([P D Q R,N G I L,N K M Q,P Q R S,N K Q S,N A D M,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k L G I,k J L R,k D G E,k E T S,k B O F,k E D D,k E K Q,k B E L,k D M F,k D S S,k E D L,k E I T,k E D A,k E J M,k A A K,k F O S,k F T Q,k A A E,k E R Q,k J L S,k B O E,k B E K,k I E L,k I J F,k A O M,k A Q G,k A Q T,k I E E,k I G T,k A J B,k I Q A,k E I O,k A Q K,k G Q Q,k I B T,k A I K,k I B I,k I J J,k G O A,k K O B,k D J O,k M I J,k E J J,k I Q J,k K S L,k E K G,k E O T,k M I K,k G R D,k E I D,k E R J,k F B B,k I M F,k E L J,k G O T,k L E A,k B T D,k G I G,k L Q J,k B D A]),
  ([N F I K,N G I L,N K M Q,N A D J,N D Q R,P Q R S,N O R S,N G J M,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k E L G,k E T S,k B O F,k D K S,k B E F,k B E L,k E D L,k F F K,k D O D,k E J M,k B O E,k A Q Q,k E K A,k A E J,k E I O,k J L M,k M I E,k D K O,k K K O,k K K I,k E K G,k E O T,k J K T,k E L E,k E L J,k J L J,k L E A,k L Q K,k F S R,k I J J]), ([N B E F,P G L O,N G J M,N G I L,N K M Q,N A D J,N D Q R,P Q R S,P F L O,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k D L A,k E T S,k D M F,k E J M,k L Q K,k L Q M,k E R J,k I B I,k G B R,k I R D]),
  ([P B E F,P Q R S,N K M Q,P F I K,P E F I],[k A A A,k A A L,k A A O,k A A Q,k G A B,k B G E,k A A K,k F B B,k I J K,k G B R,k I R D]), ([P B D J,N G J M,N G I L,N K M Q,N A D J,N D Q R,P Q R S,N B E F,N J K O],[k A A A,k A A G,k E T S,k B E L,k M A R,k M B J,k E K G,k M I O]),
  ([P Q R S,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M F O,k B O F,k E A L,k E J M,k A A K,k I A L,k B E L,k D M F,k E D L,k E I T,k B O E,k A R B,k G O S,k L R O,k B E K,k E I O,k A R A,k I E L,k M G I,k F F K,k M I I,k A S J,k B S M,k M I L,k A Q L,k I E E,k J L M,k I D D,k M I M,k K K I,k D L G,k F B K,k M I Q,k J L J,k M I R,k A I J,k I B I,k L Q F,k E K G,k E O T,k L Q M]), ([N K M Q,N B D J,P Q R T,P D F G,P D J R,P E F G,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k F F A,k E T S,k B O F,k D R B,k E T L,k E T O,k B L B,k D O D,k E A L,k E E Q,k E J M,k B O E,k A Q Q,k A R B,k G O R,k B L A,k A T T,k E I O,k G Q J,k D A T,k E S M,k F B M,k L D J,k F D L,k K K O,k G B S,k G J J,k G J L,k I K O,k L G O,k D O L,k G J B,k J T Q,k J T R,k J T T,k K A B,k E R S,k D M I,k D T D,k E L O,k D O Q,k F O A,k L A R,k I E L,k I M B,k A E J,k F O L,k F I G,k J F R,k J D B,k D K O,k K L A,k K L O,k L B F,k F F S])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N F I K,N B D Q,P K M Q,N K M O],[k A A A,k A A B,k A A G,k A A J,k E K T,k B O F,k B E F,k B L B,k E J M,k B O E,k B L A,k E I O,k D T D,k K L K,k I Q G]), ([P G J Q,N B F I,P B F J,P J K M,P K M Q,P Q R T,P F I K,N Q R S,P G I L,P E F G],[k A A B,k A A J,k A A L,k I A J,k E A L,k E J M,k D F S,k I O Q,k B F I,k G D A,k D F Q,k G R R,k D O L,k K R M,k G R S,k D T Q,k F B E,k J O A,k G G M,k K D L,k L O J,k F L F]),
  ([P E F I,P K M R,P Q R T,P B F J,P J K M,P D E Q,P J Q R,P F I L,P I K Q,P F I K],[k A A B,k J T D,k J O A,k G I L,k K D L,k L O J,k F L F]), ([N B D Q,P J K M,P Q R T,N A D J,N B E F,P K M Q,P G I L,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k I A J,k B O F,k D K S,k D R L,k B L B,k E E Q,k D F S,k F F O,k B O E,k G O R,k J E K,k B L A,k A T T,k D F Q,k D E F,k B K I,k E S M,k F B M,k G S D,k G O B,k D T T,k M J A,k I Q K,k M J B,k E R S,k K L K,k K L M,k F B E,k D T L,k M J D,k A T Q,k D I T,k D O L,k D O Q,k I B S,k G D I,k D S D,k E J Q,k G F O]),
  ([N A B D,N B D J,P E F G,P G K Q],[k A A B,k A A J,k A A L,k B L B,k E J M,k D I A,k B L A,k I B I,k G D I,k D M I]), ([P J K M,P K M R,P Q R T,N B E F,P K M Q,N Q R S,P A B D,P F I K],[k A A B,k A A G,k A A J,k A A L,k A A Q,k E J M,k A A K,k F L Q,k G O R,k J L I,k F B M,k F J A,k I Q K,k M J E,k B E L,k D S S,k B E K,k I B T,k D J O]),
  ([P E F I,P F I K,P Q R T,N Q R S,P J K R,N B E F,P K M Q,P A B D],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k G R S,k E J M,k A A K,k G O R,k F B M,k L D L,k G D T,k J T D,k D F Q,k D O O,k F B E,k M J G,k E Q O,k L D K,k E O O,k F B T,k J O I,k K K D,k D S S,k I J F,k G I L,k J K A,k E R S,k F J A,k I Q G]), ([P F I K,P K M Q,P Q R T,N B E F,N Q R S,P A B D,P J K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M J I,k B O F,k D R L,k E E Q,k E J M,k A A K,k A T R,k D O L,k D R M,k B O E,k A T T,k G O R,k G D A,k G D E,k I T J,k E E M,k E I F,k E S M,k L D L,k E R S,k K L K,k B M B,k D F Q,k G E F,k G I L,k K R T,k F B E,k B D G,k F F O,k M J G,k K F F,k E G L,k F B T,k L D K]),
  ([P G I L,P A B D,P Q S T,P Q R T,N B E F,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M F O,k B O F,k E T L,k D R L,k E J M,k A A K,k B S L,k B O E,k G O R,k G O S,k G R F,k F B M,k L D J,k D D Q,k B Q J,k E R A,k M J J,k B G G,k E L K,k E L O,k B K R,k K K D,k K K J,k I A D,k A Q Q,k F L Q,k F F O,k M J E,k D E E,k D E F,k F J A,k D E Q,k G O B,k J L M,k D G F,k F E R]), ([N B D J,N B E F,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M I S,k B O F,k D R B,k E K Q,k D R L,k E A L,k E E Q,k E J M,k A G Q,k B O E,k A R B,k G O R,k G O S,k A I J,k D Q K,k E I O,k E S M,k F B M,k D D Q,k M J F,k E R A,k A R D,k M I T,k M J J,k M J K,k D T K,k E L J,k D Q Q,k D S S,k I J G,k G L S,k G M F,k J K T,k E K T,k L F D,k F J A,k L D K,k F F O,k I Q G,k E O O,k E R S,k F O A,k G I L,k J T F,k J T I,k D J B,k D R S,k I B S]),
  ([N B E F,P Q R T,P Q S T],[k A A B,k A A G,k A A J,k A A L,k A A Q,k M I S,k M J L,k D R L,k E J M,k A A K,k A R B,k F G T,k F T D,k D I A,k E R S,k G D A]), ([N G I L,N A B D,P Q R T,P B E F,N Q R S],[k A A B,k A A G,k A A J,k A A L,k A A Q,k D M F,k E D L,k E J M,k A A K,k F T S,k I B I,k A R B,k E R S,k F T D]),
  ([P J Q R,N A B D,P I K Q,P Q R T,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k E D D,k B L B,k E A L,k E E Q,k E J M,k A A K,k D G S,k B L A,k A R B,k G O R,k M I S,k F T D,k E S M,k A I J,k I B F,k I J J,k D I L,k D L O,k D L F,k A M E,k I B E,k A M R,k J R O,k G L G]), ([N J K M,P G I L,N Q R S,N K Q R],[k A A A,k A A I,k A A J,k E T R,k K K D,k L D K,k F B T]),
  ([N B D J,P D M Q,P Q R T,N Q R S,N A B D,P A E F,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A Q,k D I O,k D I R,k L M M,k B O F,k D O D,k G O R,k F F A,k B O E,k F B M,k F T K,k G Q J,k E I O,k I D Q,k K K O]), ([N A B D,N Q R S,P Q R T,P B E F],[k A A B,k A A G,k A A J,k A A L,k A A Q,k M J O,k E E Q,k E J M,k D I B,k A A K,k G O R,k F B M,k M J R,k M J Q,k A Q Q,k E R S,k F T S,k J F G,k D L F,k M J S,k A I T,k F S B,k F T K,k F F A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P G J Q,P G J M,P B E F,P M Q R,P Q R T,P A B D],[k A A B,k A A G,k A A J,k A A L,k E E Q,k E J M,k F T R,k A T S,k A T R,k D O Q,k J A J,k J F G,k G L M,k F I I,k F O L,k J R Q,k I L Q,k I D T,k D J E]), ([N B D M,P J Q R,P Q R T,P B E F,P F J M,P D F M],[k A A B,k A A G,k A A J,k A A Q,k I L O,k A I F,k E D A,k E E F,k D Q K,k B I E,k A M G,k G L G]),
  ([P M Q R,P Q R T,P B E F,P D J R,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M J T,k B O F,k E K Q,k B L B,k E D A,k E E Q,k E J M,k A A K,k B O E,k B L A,k A O M,k A R B,k F G T,k G O R,k E I O,k I J J,k I J K,k D B O,k E I F,k E S M,k F B M,k E D Q,k A T R,k E Q Q,k D O Q,k A Q Q,k A L J,k G Q J,k K E S,k K K O,k J A J,k M K A,k E R S,k F O A,k M K B,k F I I,k J F L,k D K J,k D Q K,k A E E,k F G G,k J D O,k K J B]), ([N D Q R,P A B D,P F G K,P K M Q,N M R S,N L O S,N O R S,P G I L,N G J M,P J K M],[k A A G,k A A I,k A A J,k A A L,k E R L,k B E G,k F F K,k A A K,k A Q Q,k J E T,k J L I,k J L M,k E S G,k K K I,k K K J,k G J S,k L M I,k F B K,k F D K,k D Q K,k A O E,k J L J,k F G L,k E Q T,k K J J,k L E D]),
  ([P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M I S,k M J M,k E K Q,k E T L,k B L B,k E D A,k E E Q,k E J M,k A A K,k M J T,k B L A,k G O R,k G O S,k F G T,k E S M,k L D J,k D D Q,k I J J,k I J K,k E R A,k E D L,k E D Q,k A T R,k A R D,k M J R,k D O Q,k M K D,k D F S,k F E K,k F F A,k F F O,k D F Q,k G F E,k F L Q,k J E T,k D E E,k D E F,k D E Q,k G O B,k D G F,k M K E,k F J A,k A I G,k D Q K,k A M G,k G J S,k G K Q,k E E T,k E E F,k I Q D,k I B R,k D J E]), ([P D F G,N M Q R,P Q S T,P J K M,P B E F,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M K F,k E K Q,k E T L,k B L B,k E D A,k E J M,k A A K,k D G R,k F F B,k F F Q,k B L A,k A M G,k A Q Q,k F G S,k G O S,k F L Q,k D E F,k G K Q,k A Q M,k I J J,k I J K,k G O B,k E E F,k F I A,k E D L,k E D Q,k A T R,k I B R,k G J S,k D J E,k E E T,k E S D,k K K K,k L F L,k F D K,k L D J,k G A Q,k K R A,k E D R,k G K E,k E F F,k I J S,k M A I,k J M E,k F J B]),
  ([N M Q R,N G J M,P A B D,P Q S T,P J K M,P B E F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k M K F,k M K G,k E T L,k A A K,k D G R,k E Q I,k F F B,k F F Q,k L F M,k D Q K,k E B R,k A Q Q,k F G S,k J E T,k D E E,k D E F,k F G E,k A G T,k F G K,k I A Q,k G O B,k A O E,k D T T,k D G F,k K I E,k F E R,k L D F,k K I J,k E R I,k K K J,k L F L,k F D K]), ([N K Q R,N L O S,N K M Q,N D F M,N G J M,P D J M,N G J Q,P G I L,P Q S T,P A B D,P M Q R,P A E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k D B M,k A O D,k A O E,k A O R,k M K F,k E K Q,k E T K,k E T M,k E T Q,k E D A,k A A K,k E B T,k A M O,k E I G,k E R T,k E S O,k F B O,k L B O,k L E J,k A O M,k A R B,k J D R,k B G B,k D Q K,k E B Q,k B D M,k B M E,k B Q K,k J G M,k A G Q,k K K O,k B D T,k B J B,k G A B,k F Q I,k J I Q,k K G S,k F G K,k A T R,k B D K,k F G M,k F G J,k D O Q,k B B S,k K J R,k K J S,k J B O,k J D T,k J A K,k K Q K,k K K A,k E G E,k F E Q,k B B R,k J F D,k J Q S,k J Q T,k B Q O,k F D K,k J E S,k L D T,k E F B]),
  ([N L O S,N D F M,P G I L,N G J M,P D J M,P D E G,N K M Q,P Q S T,P A B D,P M Q R,P A E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k A O D,k A O E,k A O R,k E T S,k E D A,k E E Q,k A A K,k E B T,k A M O,k A O M,k J D S,k D Q K,k E B Q,k B K B,k B K A,k F G K,k J E O,k M K J,k J I M,k K G R,k F G M,k F G J,k K J T,k J B Q,k J E A,k E R K,k E S F,k K K A,k K J R,k J A K,k F E Q,k J F D,k K K I,k K K J,k F B I,k F D K,k J E S,k L D T,k E F B]), ([N D F M,N G J M,P Q S T,P G I L,P A B D,P D E G,P M Q R,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k E T L,k E D A,k A A K,k D G R,k A L G,k A Q Q,k G O G,k J D S,k J A L,k A O D,k D L T,k A M G,k M K K,k D Q K,k L D B,k L D J,k K J T,k J I M,k F G M]),
  ([P B D F,P J M R,P D F M,P A B D,P D F R],[k A A L,k A A Q,k F G F,k A A K,k B I T,k F G T,k I R G,k A G T]), ([P L O S,N G J M,P J K M,P A B D,P B E F,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M K I,k E K Q,k E T L,k E T Q,k E D A,k E J M,k A A K,k D G R,k A Q Q,k A R B,k F G S,k G O G,k G O S,k L D J,k A R A,k I J J,k I J K,k L D B,k D B A,k B T I,k F M B,k J I M,k F I B,k E D L,k E D O,k A T R,k G Q K,k D E O,k D O Q,k K K Q,k K K R,k K K T,k M K L,k F D L,k F D T,k E D R,k G Q R,k L B Q,k B S Q,k M K M,k D Q K,k A M G,k G K F,k G K R,k E F M,k E E F,k I J S,k I B R,k D J E]),
  ([P L O Q,P O Q R,P B E G,N L O S,N B D K,N G J M,N J M Q],[k A A A,k A A B,k K K T,k E T L,k E F K,k G Q R,k I J S]), ([P M O Q,P B J K,P A B D,P D M R,P O Q S,P Q S T],[k A A J,k A A Q,k G R A,k L F R,k G B M,k F I L,k D D G,k I M R,k E Q T]),
  ([N G L O,N L O Q,P A B D,P B E G,P D M R,P Q S T,P D O R],[k A A B,k A A I,k A A L,k A A Q,k E F I,k E T B,k B M M,k A A K,k I K F,k M K R,k E S R,k I O T,k J E F,k I L S,k A J D,k F I F,k F I R,k E T E]), ([P E G L,P D M O,P A B D,P D O R,P B E G,P G L O],[k A A I,k I O D,k B M O,k F I R,k I L S,k F F K,k F I F])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P B D M,P D M O,P A B D,P D O R],[k A A I,k A J E,k F I F,k F I R,k F F K]), ([N M O Q,P L Q R,P B E G,P D O R,P J K M,P E G K,P A B D,P G L O,P Q S T,N G J M],[k A A A,k A A B,k A A I,k A A L,k A A Q,k E R F,k E T Q,k F F J,k A A K,k B S E,k D G J,k G O S,k J E F,k G O Q,k D B A,k M K T,k M L A,k E F M,k I L R,k E S A,k G O D,k F F K,k D D L,k F I R,k K O M,k I O B]),
  ([N J M Q,P E G K,P B E G,P D M R,P A B D,P J K M,P Q S T,P G I L,N G J M,P D O R,N L O S,N B D K,P G I O],[k A A A,k A A B,k A A L,k A A Q,k M K F,k K K Q,k K K R,k E T Q,k A A K,k F D M,k F E A,k G O S,k M K Q,k D B A,k M K S,k M L B,k B T S,k K K J,k F D I,k G B Q,k L F R,k I O M,k F I L,k G O J,k E F M,k I L R,k K O K]), ([P K Q R,P D F G,P Q S T,P J K M,N G J M,P B E F,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K G,k M K O,k E K Q,k B L B,k E D A,k E J M,k A A K,k B L A,k A M G,k A Q Q,k A R B,k F G S,k F M B,k G O G,k G O S,k J J E,k J J K,k G K T,k A R A,k I J J,k I J K,k E E F,k F I B,k E D L,k E D O,k E D Q,k A T R,k I B R,k G K D,k D J E,k E F D,k M L D,k A R M,k G Q K,k F I I,k E S F,k I L R]),
  ([N L O Q,P I K Q,P D J M,P E G M,P B E G,N F J M,P F I L,P D O Q,P A B D,P I L Q,N Q R S],[k A A A,k A A B,k A A G,k B R K,k F F S,k B O F,k K E M,k F I O,k B O E,k G Q B,k I O E,k E I O,k K L I]), ([P D F G,N G J M,P B E F,P J K M,P Q S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M K G,k M K O,k M L E,k B O F,k E K Q,k E T M,k B L B,k E D A,k E J M,k A A K,k D G R,k E O J,k E S O,k F B O,k B O E,k B L A,k A M G,k A Q Q,k A R B,k F G S,k G O G,k B Q F,k E I O,k I J J,k I J K,k B J M,k B M E,k B Q K,k K K O,k D L F,k E D L,k E D Q,k A T R,k E E D,k A R M,k D A I,k F M O,k G L E,k G Q K,k B F L,k J G I,k F I I,k D A G,k B G R,k G K I,k I M F,k E E F,k E F Q,k K R L,k F Q A,k I B R,k D T Q,k D J E,k I L R,k M L F,k D A Q,k K F G,k G K B,k F D K,k E F B,k L E L]),
  ([N G J M,P B E F,P A B D,P J K M,P Q S T],[k A A A,k A A B,k A A G,k A A L,k A A Q,k M K F,k M K I,k M L G,k E K Q,k A A K,k D G R,k D Q K,k E B Q,k E B R,k F G S,k A G T,k A I B,k I J K,k D T T,k J D R,k A T R,k D O Q,k M K L,k F G E,k F G F,k B I R,k K G O,k K K O,k F B M]), ([N K Q R,N I L O,N Q R T,P K O S,N Q R S],[k A A A,k A A B,k L E L,k E T L,k F D K,k L D J]),
  ([P L O Q,P B D M,N K M R,P A B D,N Q R T,N Q R S,N D M Q,P G I L,N G J Q],[k A A A,k A A B,k A A J,k A A L,k A A Q,k K L O,k E T L,k E T M,k A A K,k D A Q,k J G A,k E Q T,k M L J,k J J E,k F I K,k F I L,k L D F,k L E D,k F D K]), ([P K Q R,N L O Q,P D F M,P A B D,P D E G,P G I L,P F G K,P Q S T,P B D M],[k A A G,k A A J,k A A L,k A A Q,k M K F,k A A K,k F F T,k G O S,k J J E,k J J K,k F I L,k M L A,k J E F,k L F R,k F D I,k K K F,k G O L,k E S J,k J D D,k J D J,k E F D,k D Q K,k K G M,k F G F]),
  ([P B D M,P D E G,P A B D,P D F M,P F G K,P D E F,P G I L,P Q S T,N K M R,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k M K F,k F I I,k E T T,k B E G,k E D A,k E E Q,k A A K,k D G R,k A L G,k J F G,k F G S,k A L M,k M L K,k F F S,k M L L,k D D E,k E I F,k E S M,k F B M,k D D F,k J F L,k B D R,k D Q K,k A I B,k F G D,k F G F,k J B A,k K F E,k K G Q,k A S R,k K L A,k J D B]), ([P M O Q,P I K O,P A B E,P E I K,P B E F,P D M O,P O Q R,P D F M],[k F O F,k G L K,k I D T,k J O T]),
  ([N L O Q,P E I K,P B E F,P A B E,P Q S T,P D F M,P F J K,P D F J,P G I L],[k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k F J E,k B L B,k E E Q,k A A T,k F L J,k G K T,k J G J,k D G R,k F F T,k D O M,k B L A,k D K J,k E S O,k F B O,k M J R,k D D E,k A L A,k M L G,k D D F,k E Q S,k F J G,k G F D,k B Q O,k J B M,k J D K,k D S D,k M L O,k F E G,k F O Q,k G L O,k I F F,k J R R]), ([P B E F,P A B D,P Q S T,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M L I,k B O F,k E T M,k B L B,k E D A,k E E Q,k E J M,k A A K,k D G R,k B O E,k B L A,k B B K,k B F B,k F T R,k G O S,k B E T,k A T S,k D O K,k E D L,k E D Q,k D D Q,k A T R,k E R A,k D O Q,k G F E,k G F F,k J A J,k F E K,k B S Q,k G G J,k M L M,k A I F,k I L O,k I L Q,k D Q K,k E E F,k A K A,k D J E,k A M G,k D S K,k G K T,k M L Q,k D A Q,k K L Q,k G K S,k M L J,k E Q T]),
  ([P M Q R,P F G K,P D F G,P G K Q,P E M Q,P A D E,P J K M],[k A A L,k F K T,k A A K,k J A I,k G O G,k B M E]), ([P F G K,P F I L,N Q R T,P O S T,N Q R S,P D F G,P G K Q,P J K M,P K O R,P J K O,P E F G],[k A A B,k A A I,k A A L,k A A O,k G K D,k G D I,k J T R,k A A K,k I A K,k D D D,k D O L,k D O M,k F F K,k J O A,k G S E,k G O D,k G G Q,k D T T,k L O J,k M L S,k F F A,k L F L,k G J S,k E S D])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N I L O,P G I L,N B E F,P K O Q,N Q R T,N Q R S,P J K M,N O R S,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k F D J,k E S M,k M L J,k E T L,k E T O,k D R L,k B L B,k E E Q,k E J M,k A G Q,k A A K,k E Q T,k B Q D,k L D J,k D A R,k B L A,k D Q K,k F L S,k F B L,k E L O,k M L T,k D T D,k E J T,k I J F,k A D M,k G G Q,k J O A,k J O B,k D I T,k D K F,k I B S,k G F R,k D S D]), ([P G I L,N K Q R,N Q R T,P L O Q,N B E F,P J K M,N O R S,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k B O F,k E T L,k E T M,k E T Q,k D R L,k F F K,k B L B,k E D A,k E E Q,k E J M,k A G Q,k A A K,k B S D,k B O E,k D A Q,k L E J,k B L A,k D Q K,k A O M,k G O D,k B T Q,k B K I,k M M A,k A M J,k G J M,k G S O,k K K F,k K L O,k K L Q,k G L I,k D O Q,k G D A,k G J Q,k D R Q,k D O L,k L A M,k G S B,k E M A,k K Q I,k K Q S,k L B E,k G F R,k E O I,k F B L,k F E T,k D L O,k L A O,k B L L,k K K I,k J Q D,k F Q D,k F Q E,k F E K]),
  ([P M Q R,P F I K,P B F I,P L O Q,P I L O,P A B D,P D M Q,P J K M],[k A A L,k F I I,k A A K,k I M F,k G O G,k K S D]), ([N K O S,P I L O,N Q R T,N Q R S,P L O Q,N K M O,P A B D,P D M Q,P J K M,N F I L,P B F G,N I K O],[k A A A,k A A B,k A A J,k A A L,k E L F,k F B L,k K S E,k F A E,k E J M,k A A K,k F L S,k I B T,k D J O,k M M D,k F F A,k L F L,k G B F,k F A T]),
  ([P K M Q,P K O S,P F L O,P A B D,P Q S T,P I K Q,N F I L,N K M O,P B F G,P D G I,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k M L R,k B O F,k E J M,k A A K,k D R M,k B O E,k I J F,k F L Q,k E I O,k G G M,k A D M,k I B T,k G L S,k D J O,k E K T,k G D T,k I Q K,k D K E,k F J B,k J Q I,k J M D]), ([N K Q R,P L O Q,P A B D,P J K M,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M K F,k M L R,k B O F,k E T L,k E T M,k E D A,k E E Q,k E J M,k A A K,k D G R,k E I G,k E S O,k F B O,k B O E,k I A Q,k D A Q,k A O M,k A Q Q,k L D J,k E I O,k D G F,k F F I,k F G R,k M M B,k G O B,k B E L,k D Q Q,k D S S,k E I T,k B E K,k E K I,k G M B,k J F R,k I J F,k B Q G,k M M E,k E J D,k L E L,k E Q B,k M M F,k B D Q,k B Q K,k F F A,k F I I,k G M J,k I M B,k B K E,k K K O,k B O S,k F M O,k G I F,k F A O,k B D A,k J O R,k D S L,k L Q J,k D R S,k J M J,k I B S,k F J D,k D J B,k I R M,k J T G]),
  ([P I L O,N F I L,P L O Q,P A B D,P D M Q,P J K M,N K Q S,P M Q R,P K Q R,N G J Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k F I I,k K L O,k B O F,k E A L,k E J M,k A A K,k D S S,k B O E,k F G S,k F M B,k G O G,k E I O,k A I J,k I B T,k K S D,k D Q Q,k D J O,k G M E,k I M F,k E L I]), ([N F I L,P M Q R,P Q S T,P L O Q,P A B D,P D M Q,P J K M,N B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M L R,k M M G,k E T L,k E T Q,k E J M,k A A K,k A G Q,k B T I,k A Q Q,k G O G,k G O S,k D Q K,k B T G,k D B A,k G J Q,k E L S,k M M I,k D T M,k E I T,k E L O,k A K I,k L D B,k I M B,k G Q K,k K K Q]),
  ([P B F G,N J M Q,P I O Q,N B F I,N B D M,P G O Q,N B D Q,N A D J],[k A A B,k A A J,k I Q I,k E J M,k I B T,k I M B,k D J R,k K K R,k B E M]), ([P M Q R,N B D M,P I O Q,P G O Q,N B D Q,P D M Q,P Q S T,N O S T,N B J K,P L O Q,N F J Q,P A B D,P J K M],[k A A B,k A A G,k A A J,k A A L,k A A Q,k M M G,k M M J,k E B F,k E D A,k A A K,k B I E,k I K J,k K F G,k A Q Q,k F M B,k G O G,k D T T,k F D K,k A O Q,k L D B,k F O M,k G M S,k G Q K,k B O B,k M M K,k D J M,k D S T,k D T G,k I E B,k K K R,k B E T]),
  ([P E J K,P K O S,P B F J,P J K O,P K Q R],[k A A L,k A A O,k A A Q,k G G R,k K E A,k A A K,k L O J,k J I K,k F L I]), ([N B F G,N F G M,P E F G,P K O Q,N K M O],[k A A B,k A A J,k D T G,k B L B,k B M A,k B L A,k G R O,k D T D]),
  ([N B F I,N E G L,P K Q R,N K Q S,N O S T,N B E F,P L O Q,N F J Q,P I M Q,N E J Q,N A B F,N I M O],[k A A B,k A A J,k A A L,k A A Q,k D J O,k D J Q,k B L B,k E E Q,k D O S,k A A K,k K F G,k J T E,k B L A,k F M B,k F D K,k D I T,k I B S,k D S D,k D S E,k G F T,k K R A]), ([P K O S,P J K O,P L O Q,P Q S T,P A B D,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M K F,k M L R,k M M G,k B O F,k B S B,k E T M,k E E Q,k E J M,k A A K,k D G R,k D R L,k B O E,k I A M,k D A Q,k F L T,k G O Q,k G O S,k J M D,k J M J,k L A M,k A T T,k E I O,k F F I,k G O L,k J G A,k F J B,k F J D,k G R J,k G S E,k G O B,k E T J,k F D T,k A J F,k I Q S,k K L L,k D T T,k B Q G,k I S E,k M M M,k E J D,k M M L,k D S L,k J M T,k E T F,k F D R,k F F A,k F F O,k I R M,k E K E,k I Q Q,k K L K,k J T B,k J T J,k J T K,k E A T,k M M O,k I S I,k I B T,k M M Q,k I K J,k E L K,k K L M,k D R S,k E A K,k I B S,k K T D,k D J B,k E Q B,k J T G]),
  ([N F I L,P B F G,N Q R S,P L O Q,N K M O,P A B D,P D M Q,P J K M,N K O S,N Q R T,N I K O],[k A A A,k A A B,k M M E,k E T Q,k E L O,k D A S]), ([P B F G,N K O S,P J K M,P Q S T,P I O Q,P L O Q,P A B D,P D M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M K F,k M L R,k M M G,k F A E,k B O F,k E T L,k E T M,k B L B,k E E Q,k E J M,k A A K,k D G R,k D R L,k B T I,k B O E,k I A Q,k D A Q,k B L A,k I J F,k A Q Q,k F M B,k B T G,k E I O,k F F I,k G G Q,k A D M,k G B D,k G O B,k J M T,k K L L,k B Q S,k F B L,k M M S,k B Q R,k B E K,k J O A,k E J I,k J O B,k D I T,k D K D,k D K F,k I B S,k G B S,k D S D,k K K R,k G F R,k G Q K,k E J T,k G D F,k E S D,k E S F,k L F L,k G O G])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N M Q R,P F I L,P E F I,N Q R T,P O S T,N Q R S],[k A A I,k F F Q,k L F L,k G S A,k F B T]), ([P J K O,P L O Q,P J K M,P Q S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M L R,k M M G,k M M R,k B O F,k E T M,k B L B,k E E Q,k E J M,k A A K,k D G R,k A G Q,k D R L,k B T I,k B O E,k D A Q,k B L A,k D Q K,k A T T,k B T G,k E I O,k G O L,k J G A,k G S E,k G J Q,k E T J,k F D T,k D T T,k K L L,k M M T,k F B L,k A K I,k D J M,k D S S,k D S T,k D T D,k K L O,k G K B,k D T M,k B M J,k E A M,k B M I,k D T I,k G D M,k J T S,k D O L,k J O A,k M O A,k G G Q,k G O G,k I B L,k K L E,k F K T,k I K Q]),
  ([P E J K,P F G K,P D F G,N K M Q,P G I O,P M Q R,N Q R S,P L O Q,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k G K D,k E T L,k B E Q,k A A K,k B D J,k G G S,k A M I,k J I K,k B D I,k I J F,k G K T,k D J M,k D T T,k I B L,k F K O,k F L I,k D Q E,k K E B,k G T E,k K A F,k E A O,k F D T,k F K T,k K L E,k I K Q]), ([N B F G,P F I L,P L O Q,N K M Q,P E F G,P D F G,P M Q R,N Q R S,P K Q R],[k A A B,k A A G,k A A J,k A A L,k D S T,k B L B,k B L A,k D T D,k M O D,k J M T,k J O A,k D T E,k D O L,k K L F,k G D F]),
  ([P F I L,N K M Q,N Q R S,P L O Q,N K Q S,P K Q R,N B E F,P M Q R,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k E T L,k E T Q,k D R L,k E E Q,k E J M,k A G Q,k A A K,k K K G,k D B A,k A T T,k D Q K,k F M B,k G S F,k M O E,k K E I,k I J F,k E I T,k A D M,k G G S,k J M T,k J O A,k J O B,k E K K,k D I T,k D K D,k D K F,k I B S,k D S D,k G F T,k E K B,k G D F,k K L D,k K L F,k F D L,k D S E,k G G D]), ([N I L O,P M Q R,P A B D,N G J Q,P L O Q,P D J M,P Q S T,P K Q R,N K M Q,N F I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D M L,k E L O,k E T L,k E T Q,k E I T,k E J M,k A A K,k B T I,k A G D,k L D B,k G O S,k J J E,k G Q K,k D B A,k E L S,k K K Q,k F Q M,k I E L,k B S Q,k F O O,k L D F]),
  ([P M Q R,P L O Q,P A B D,P J K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M L R,k M M G,k M O B,k B O F,k E K Q,k E T Q,k D O D,k E J M,k A A K,k D G R,k A G Q,k B T I,k B O E,k A Q Q,k A R B,k F M B,k G O G,k G O S,k J J E,k D Q K,k B T G,k E I O,k A E J,k D B A,k M O F,k G J Q,k B E I,k D Q L,k E L S,k M O G,k B R J,k K K F,k K S D,k M M I,k D K O,k D S S,k A R M,k G M E,k J F T,k I B T,k I J F,k K S B,k B R A,k K T D,k E J I,k D J O,k G G S,k G K J,k B O M,k E K I,k I M E,k B O T,k L Q J,k F I L,k E Q B,k L B B]), ([N F I L,P I M Q,P G I M,N B E F,N J K O,P K Q R,N O S T,N K Q S,P F I K,N G J Q,P L M Q],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k D R M,k B E I,k E L K,k E E Q,k E J M,k A A K,k G R T,k K L M,k F M B,k D S S,k E I T,k I J F,k K T D,k A D M,k G G S,k E K I,k E Q B,k J Q K,k J Q I,k D K G,k D J B,k G E T,k I B S,k D R S]),
  ([P B F G,P K Q R,N K Q S,N O S T,N B E F,P L O Q,P I M Q,N I M O,P J Q R,P L M R,P G I L,P F I L],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k D R L,k E E Q,k E J M,k A A K,k A T T,k I J F,k F M B,k G G S,k A D M,k I B T,k D S L,k J M T,k J O A,k J O B,k E K E,k A J T,k D I T,k D K D,k D K F,k A J S,k F J M,k G E F,k G G B,k M M Q]), ([P L O Q,P A B D,P J K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M K F,k M L R,k M M G,k M O B,k M O I,k B O F,k E T L,k E E Q,k E J M,k A A K,k A G Q,k D R L,k B T I,k B L I,k B O K,k B S E,k B S I,k E T G,k F D S,k F E L,k F F B,k F F Q,k L F M,k B O E,k F M B,k G O S,k D Q K,k A T T,k B T G,k B L L,k B O Q,k G R F,k J E K,k E I O,k I D D,k G S D,k G J Q,k E J D,k E R I,k D T T,k K L K,k L F L,k E K T,k M O J,k K E I,k E I T,k F D K,k K L M,k F D E,k M O K,k D J M,k D T G,k A B L,k G D L,k J T O,k D O L,k F J O,k J O A,k D S O,k G G M,k I B L,k F K L,k F L G,k D Q E,k K D T]),
  ([P M O Q,P O Q S,P A D E,P E M R,P Q S T],[k A A L,k G T I,k L F R,k D Q I,k F L B]), ([N I L O,P A D E,P E O R,P G I Q,P E G I,P E M R,P Q S T,N L O Q],[k A A I,k A A L,k A A Q,k E B B,k F D I,k B R F,k A A K,k M O M,k F B R,k J E F,k J T A,k I K T,k A L T,k F K S,k F L D,k F D Q]),
  ([P D E M,P A D E,P D O R,P E M O],[k A A I,k A A O,k F K S,k I F I,k F F K,k F O R]), ([N D E J,P G I L,N K M Q,P F G K,P D F G,P F I L,P G I Q,P Q S T,N L O Q,P K Q R],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k I T L,k G K D,k B E Q,k E D A,k D O T,k A A K,k B S D,k G S T,k K B O,k K B R,k A M I,k I J F,k A L G,k J J K,k G T B,k E A O,k A L D,k G K T,k D J M,k D O Q,k D O L,k D T T,k I B L,k M O O,k B R G,k J R K,k M O Q,k I K Q,k I K T,k K L D,k E B D]),
  ([N B F G,P K Q R,P E F G,P F I L,N K M Q,P D F G,P Q S T,N L O Q],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k D S S,k D T A,k B L B,k A A K,k I A L,k B L A,k F M B,k G O S,k D T D,k G K D,k M O R,k B M L,k A D M,k G G S,k B M K,k J M T,k J O A,k D T J,k D T F,k D K D,k G D F,k G D O,k K L D,k B O A,k F D L]), ([P I L O,P K O R,P J K M,P G I L,N G K M],[k A A I,k A A J,k A A L,k A A O,k K K K,k K K F,k A A K,k I A K,k G O D,k F F K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P K Q R,P F I L,P Q S T,N L O Q,N B E F,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M K F,k E T Q,k D R L,k D E E,k B L B,k E E Q,k E J M,k A G Q,k A A K,k I A L,k F F Q,k B L A,k A T T,k D Q K,k F M B,k G O S,k G O G,k G S F,k I D D,k D B A,k M O S,k B G Q,k I J F,k B G O,k A D M,k G G S,k D L J,k J M T,k J O A,k B E K,k E K K,k A T Q,k D I T,k D K D,k D K F,k I B S,k D S D,k G F T,k E K B,k G D F,k G D G,k K L D,k F D L,k K O K,k K O M,k G E I,k G O J,k M O T,k B R F,k F D I,k D D G,k L F R,k D D L,k E O B,k F D Q,k G O D]), ([P D E F,P D J O,P O Q R,P D J M,P Q S T,P I K O,P I K Q,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k B O F,k E J M,k B O E,k G B S,k G B T,k E I O,k K K I,k K L A,k G Q B,k G Q M,k F F I]),
  ([P O Q S,P G I L,P I L Q,P D F G,P E O Q,P Q S T,P D J O],[k A A B,k A A J,k A A L,k G J F,k G Q M,k E A L,k K L B,k I M L]), ([P G I L,P I L O,P D F G,P O Q R,P E M O,P D J M,P I L Q,P E O Q,P Q S T,P D J O],[k A A B,k A A I,k A A J,k A A L,k M Q D,k E A L,k F F I,k G I S,k G Q B,k I K O,k K K J]),
  ([P F I L,N L O Q,P Q S T,N B E F,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k M K F,k M Q A,k B O F,k E T M,k D R L,k A G Q,k A A K,k F F T,k F B O,k B O E,k D Q K,k A Q Q,k D D E,k B Q F,k B G G,k D D F,k E Q S,k B R K,k B Q O,k A Q S,k M Q B,k D O L,k J R J,k K A J,k M Q E,k B E K,k B E L]), ([P I K Q,N J M Q,P A B D,P M Q R,P B F G,P D G I],[k A A A,k A A B,k A A G,k A A J,k B O F,k E J M,k B O E,k E I O,k J F R,k K K O,k F I I,k I M B]),
  ([P E F L,P F L O,P O Q R,N O Q S,P E F I,N E M O,N Q R S,N K Q S,P A B D,P M Q R,P B F G,P D G I,N J M O],[k A A A,k A A B,k A A J,k A A L,k A A Q,k J Q O,k E K Q,k E J M,k A A K,k J R I,k I J F,k F A M,k G I F,k G I I,k M Q G,k E L I,k F B M,k J R E,k G G S,k F B I,k J Q I,k G O L]), ([N O Q S,P D J O,P Q S T,P E F I,N K M Q,N G I L,N B E F,P A B D,P D J M,N L O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M K F,k E O S,k E T S,k B O F,k A T S,k D S S,k F F I,k E A L,k E E Q,k E J M,k A A K,k D G R,k F F B,k F F T,k B O E,k I J F,k F G S,k G O S,k D G F,k G Q B,k E I O,k A L Q,k A I J,k G I S,k D Q Q,k J R F,k M Q I,k E R O,k B A A,k D J B,k D O O,k F M R,k D O S,k G B S,k I B S,k K K I,k D R S,k F B I,k F B K,k G E S,k G O L,k D D E,k B Q T,k G G S,k E J K,k J Q G,k G F B,k E M G,k B R S]),
  ([N E F L,P B E J,P Q S T,P O Q S,P G I Q,N J O Q,N G I L,N A D J,N B E F],[k A A B,k A A G,k A A J,k A A L,k D J B,k E B R,k E E Q,k D O O,k I B S,k A L A,k D R S,k J G E,k J S K,k F O Q,k I F G]), ([N M O Q,P E F L,P B E J,P B F G,P D O R,P D J O,P J K M,P Q S T,P B F I,P F I K,P A B D],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M K F,k M L R,k M O L,k D E F,k E J M,k A A K,k D G R,k M Q F,k F F Q,k A Q Q,k G O S,k J E F,k B A J,k G O G,k M L A,k D B S,k I M B,k I M F,k E R F,k B Q L,k F A R,k F B D,k B Q T,k G O D,k G Q K,k E J K,k F F K,k F I R,k G Q O,k I O F,k I O G,k J S I,k K M S,k E M I]),
  ([N I K Q,P D J O,P J K M,P Q S T,P A B D,N G I L],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M K F,k M L R,k M O L,k D S S,k E J A,k E J M,k A A K,k D G R,k F B O,k D E E,k M Q F,k I J F,k A Q Q,k G O S,k F M B,k J J E,k J J K,k F F O,k D R M,k G G S,k B R A,k E L I,k I B T,k G O G,k D S L,k B Q T,k D J O,k M Q J,k E J K,k G Q M,k M Q K,k M Q L,k G R A,k L F R,k F I L,k G O J,k I M F,k I M O,k K S Q,k J S J,k E Q D]), ([P D J O,N G I L,P J K M,P Q S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k M K F,k M L R,k M O L,k M Q M,k B O F,k D S S,k E A L,k E J M,k A A K,k D G R,k D E E,k F F T,k M Q F,k B O E,k A Q Q,k F G S,k F F O,k D R M,k E I O,k A I J,k G O G,k D Q Q,k M Q J,k J G K,k G Q M,k F I O,k K L A,k I O G]),
  ([N G I L,P A B D,P Q S T,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M L R,k M O L,k M Q O,k B O F,k B E L,k D S S,k E A L,k E E Q,k E J M,k A A K,k D G R,k F F T,k M Q F,k B O E,k E K F,k I J F,k A Q S,k F G S,k G O S,k D R M,k E I O,k E Q S,k E Q T,k A I J,k D D Q,k D D E,k D D G,k D Q Q,k D D K,k F M B,k G G S,k E O S,k G M E,k A D M,k J Q G,k J Q K,k J Q I,k B R A,k E M G,k D K G,k D J B,k B Q T,k B R S,k I B S,k E J K,k D R S,k G F B]), ([N O Q S,P G I L,N F I L,P Q S T,P A B D,P O Q R,P E F G,P I L O,P D J M],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A Q,k D G D,k D G G,k E T Q,k F F I,k B L B,k E A L,k E J M,k K K F,k A A K,k G Q B,k B L A,k A Q S,k G O L,k G O S,k K K J,k E S J,k D D Q,k G R G,k I K O,k E R A,k G I S,k B S Q,k J R F,k J R G,k E R O,k E R Q,k D M I,k D T D,k J J F,k D A K,k I M B,k F Q O,k F I L,k L B D,k L E B,k K Q K,k E M A]),
  ([P B D M,N G J Q,P G I L,P Q S T,N F I L,P D E G,P A B D,P D M O,P M Q R],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A Q,k M K F,k F I G,k M L A,k F I I,k E T Q,k E E Q,k A A K,k L F I,k A R B,k J J K,k E L S,k A R M,k L E J,k K K Q,k E M A,k G F D,k K Q K,k L A S]), ([N D O R,N B D M,P E F G,N E O Q,P I L Q,P G I L,N Q R T,P M Q R,P D J M],[k A A B,k A A J,k A A L,k A A O,k A A Q,k K A L,k E I M,k J J L,k B L B,k E E Q,k A A K,k D G T,k D O Q,k A T I,k K K Q,k B L A,k J J K,k I L Q,k E S M,k D S D,k J G F])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N B F G,P G I L,N K Q S,P E F G,N E O Q,N F I L],[k A A B,k A A G,k A A J,k A K I,k B L B,k D T Q,k B L A,k K Q T,k D T D,k K A I]), ([P A B D,P J K M,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M K F,k M L R,k M O L,k M Q Q,k E T Q,k E J M,k A A K,k D G R,k A G Q,k D R L,k D E E,k F F T,k M Q F,k A Q Q,k G O S,k D Q K,k F F O,k E L L,k D B A,k K K F,k M Q R,k D E T,k E L S,k A Q S,k D G L,k E L T,k G Q M,k M Q D,k D G J,k K L B,k K A G,k K A L,k M R A,k G J O,k J D I,k D O Q,k I O G,k M Q S,k F I S,k I M B,k M Q T,k K M F,k A T K,k D A B,k F F K]),
  ([N F I L,P E F G,P J K M,P Q S T,P G I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A Q,k M K F,k M R B,k E T Q,k E L K,k B L B,k E J M,k A A K,k D G R,k D I A,k B L A,k A Q Q,k G O S,k G B S,k G D A,k D B A,k K L M,k E L S,k F F O,k K K Q,k G O G,k F S Q,k K L D,k I B I,k G D F,k D M I]), ([P I L Q,P E F G,P D J M,N Q R S,N E O Q,N A B E,N Q R T,P D E F,P F I L,P G I L],[k A A B,k A A J,k A A L,k A A Q,k E I L,k G E B,k E J M,k A A K,k D I T,k G B T,k G D A,k I J J,k K L B,k E R S,k F S G,k F S T,k B T F,k D D E,k A Q S,k B T E]),
  ([P E F G,N E O Q,P G I L,P J K M,P Q S T],[k A A A,k A A B,k A A J,k A A L,k A A Q,k M K F,k M R B,k M R D,k B O F,k E J M,k A A K,k D G R,k A A T,k D I A,k D I E,k B O E,k A Q Q,k M R E,k B Q E,k F B M,k F S G,k G G S,k I J J,k J O A,k D I T]), ([P K Q R,P A E F,N A B D,P B F J],[k A A B,k A A L,k A A Q,k A A K,k G B G,k F S G,k E E F,k I B E]),
  ([N B D J,P B D O,P Q S T,P I K Q,P B D M,P O Q R,N A B D,P J K O,P A E F],[k A A A,k A A B,k A A I,k A A L,k L L R,k B O F,k E F R,k D I D,k F T I,k B O E,k I B G,k F F I,k D L S,k F T M,k J G G]), ([N E O Q,P B F G,P Q S T,P G I L,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k M K F,k M R B,k M R F,k E T L,k B L B,k E A L,k E E Q,k A A K,k D G R,k E I M,k D I B,k A J O,k D L F,k E D K,k B L A,k A K J,k A Q Q,k E D Q,k M R G,k D D E,k E S M,k F B M,k L B S,k D D F,k E Q S,k I R F,k D E E,k B M G,k A Q S,k F F O,k I O I,k G O G,k B M E,k I M D,k M R I,k F S Q,k F S T,k K K O,k K L A,k G A K,k J A J,k J D B,k F T I,k F E G,k K F E,k F K B,k F T M,k I F D,k J G I,k D K J]),
  ([P O Q R,P B D J,P I K Q,P D E G,P M O Q,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k F T I,k B O F,k E E Q,k A A K,k B O E,k J D B,k F S G,k E I O,k D D E,k K L A,k E Q S,k F S T,k A Q S]), ([P B D J,P M O Q,N Q R S,P G I L,P D E G,N Q R T,P J K M],[k A A J,k A A L,k A A Q,k A A K,k F S G,k I L M,k F B M,k M R K,k F F E,k F S F,k E Q T,k K K F,k M L J]),
  ([N K Q R,P K O Q,N B D J,N A B D,P D F J,N Q R T,N I L O,N Q R S],[k A A B,k A A G,k A A J,k E S O,k M L J,k M J F,k E Q T,k D L F,k G K S,k I B E,k E E F]), ([N O Q R,N B D J,N A B D,P B F J,N Q R T,N Q R S,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k A I A,k F F F,k F F T,k E K Q,k E A L,k E J M,k A A T,k D I E,k I B J,k A I J,k D I L,k G M I,k D M L,k M R M,k G G S,k M R G,k J O A,k D L F,k D I T,k I J J]),
  ([P K Q R,N B D J,P G I L,N K Q S,N A B D,P B F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k E K Q,k B L B,k E A L,k E E Q,k E J M,k A A T,k D I B,k D I E,k I B J,k B L A,k A K J,k I B F,k G G S,k M R G,k D L O,k D L F,k G F T,k I J J,k K Q T,k D I T,k D M Q,k J O A]), ([P B F G,P G I L,P Q S T,P J K M],[k A A B,k A A I,k A A J,k A A L,k A A Q,k M K F,k M R B,k M R J,k B L B,k E A L,k E E Q,k E J M,k A A K,k D G R,k D I B,k D I J,k B L A,k A K J,k G O S,k G J F,k D G F,k F F I,k F F K,k M R L,k A B E,k I B F,k I B I,k M R O,k M R Q,k D K B,k D L O,k D M I,k D F A,k D D E,k E S M,k G B L,k E S L,k B M E,k J D D,k I M D,k F T I]),
  ([P G I L,P J K M,P Q S T],[k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M R B,k M R R,k E A L,k A A K,k D G R,k D I B,k D J M,k A B A,k I J A,k A M E,k D I L,k A I J,k F S A,k I M I,k I R D,k I R E,k M R L,k A B S,k A K T,k F E Q,k A D F,k F K B]), ([P J K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M K F,k M R B,k M R S,k B O F,k E J M,k A A K,k D G R,k D I A,k D M F,k E D L,k B O E,k A Q Q,k I B I,k G B S,k E I O,k F S B,k F S G,k F F A,k F B M,k F S Q,k K K O])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P B D J,N Q R T,N Q R S,P K M O,P K M R],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A Q,k E T M,k A A K,k F S G,k D B O,k L D K,k F F O,k F F M,k D E E,k L E L,k D A Q,k E Q T,k F S F]), ([N K Q R,N J K M,N Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k F B O,k M J R,k B O I,k E T R,k E T T,k E T M,k E A L,k E J M,k A A K,k B E L,k D S S,k E D L,k B O G,k L D K,k D B O,k M S A,k B E K,k I J F,k E I Q,k E O O,k F F M,k F F O,k A I J,k I J J,k L E L,k D E E,k D Q Q,k D R M,k E Q T,k D A Q,k F L S,k G G Q,k G M B,k A D M,k J O I,k E L F,k D K E,k G D T]),
  ([N M O S,P I O Q,P G I Q,N Q R T,N G I L,P J Q R,N A D J,N B E F,N J K M,N E J K],[k A A B,k A A G,k A A I,k A A J,k D M A,k E O O,k E S T,k F F M,k E E Q,k A D L,k J O I,k J O K,k D J B,k D K G,k I B S,k D R S,k G F A,k G F B,k E J I,k K T T]), ([N M Q R,N G I L,N J K M,N K Q S,N Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k F D S,k F F Q,k D D Q,k M S B,k B O I,k E T R,k E T T,k B E L,k D S S,k E D L,k E I T,k E J A,k E A L,k E E Q,k E J M,k A A K,k D E E,k E R A,k B O G,k M S A,k E K E,k I J F,k F M B,k B R J,k B T G,k E I Q,k A I J,k I J J,k G G S,k A D M,k D Q Q,k J O K,k G M E,k D K G,k B R A,k K T D,k B Q T,k E J K,k M S D,k K T E,k L F L,k E J D,k E Q B,k G E T,k B J Q,k D R S,k J O I,k I B S,k D J B]),
  ([N G I L,N J K M,N K Q S,N Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k D D Q,k M S B,k M S E,k B O I,k E T R,k E T T,k F A A,k B E L,k D S S,k E D L,k E A L,k E E Q,k E J M,k A A K,k B O G,k M S A,k D B T,k D D A,k B E K,k E K E,k I J F,k F M B,k E I Q,k A I J,k I J J,k G G S,k A D M,k D Q Q,k D R M,k J O K,k G M E,k J O G,k D K G,k B R A,k E M D,k E M E,k B Q T,k G M J,k B R Q,k E J K,k E J D,k G F B,k K T E,k D R S,k E O O,k I B S,k J O D,k D J B]), ([N E J K,N B E F,N I L O,P K Q R,N Q R T,P M O S,P L M Q,N K Q S,P F I L,P G I L],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k J O A,k J O B,k D R L,k B L B,k E E Q,k E J M,k A A K,k D I T,k D O L,k D O Q,k J M T,k B L A,k F M B,k G D B,k E K E,k I B S,k G G A,k K Q B,k D S D,k D S E,k L F L,k G F T,k F D K,k K R A]),
  ([N B E F,P K M O,P M O S,P K Q R,N I L O,N Q R T,P L M Q,N K Q S,P F I L,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S G,k B O F,k E T L,k D R L,k E E Q,k E J M,k A A K,k B D J,k G G S,k F A F,k A T T,k J I K,k B D I,k D O T,k I J F,k G S F,k G T A,k D J M,k D T T,k L F L,k I B L,k F D K,k F K O,k F L I,k D Q E,k K E E]), ([P A B E,P D E G,P K M O,P M O S,P K Q R,N K Q S,P B E F],[k A A B,k A A J,k A A L,k A A O,k A A Q,k B L B,k E D A,k E E Q,k A A K,k B L A,k A L G,k F M B,k J I M,k G G S,k I B R,k I B S,k D S L,k B A K,k E E F,k D S D,k E E I,k G K T,k G F T,k I B M,k K R B,k F L K,k F L M,k D S G,k K I Q,k J A F]),
  ([P F J K,P D G L,P D E G,P L O S,P K M O,P M O S,P K Q R,P B E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E T L,k E A L,k E E Q,k A A K,k B I E,k G B G,k G K T,k J I M,k B I D,k A K J,k I J I,k D J M,k F R M,k F R S,k F J S,k K I O,k K I Q,k I K D,k J A G,k E F F]), ([N G L O,P L O S,P K Q R,P B E G,N J K M,P D E G,P M O S,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k E D R,k E T R,k E T L,k D L F,k D O D,k A A K,k A R B,k F M B,k A R A,k A E J,k D K R,k M S K,k D T T,k K E F,k M R G,k E F F,k F I B,k I K F,k I J S,k I S J,k J M Q,k F J D]),
  ([P L O S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M K F,k M R T,k E K Q,k E T K,k E T L,k E D A,k E E Q,k E J M,k A A K,k D G R,k E Q O,k E Q Q,k E Q R,k K K E,k A O M,k G O S,k L D J,k M S A,k D B T,k M S F,k B T I,k F M B,k J I M,k K K D,k B T G,k B R G,k E L K,k F B T,k F D D,k M S I,k I J J,k I J K,k E D Q,k A T R,k D O Q,k G F J,k M S J,k D J E,k M S L,k K Q L,k K R A,k G A Q,k G K D,k D L O,k D K J,k D Q K,k I B F,k A E E,k F G M,k J D Q,k K J S]), ([P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k M K F,k M R T,k M S M,k B O F,k E K Q,k E E Q,k A A K,k D G R,k E Q O,k E Q Q,k E Q R,k F A F,k G O S,k M S B,k M S A,k D B T,k M S F,k K K D,k B R G,k E L K,k F B T,k F D D,k F D K,k M S I,k L F B,k L F G,k L F L,k I J K,k B T L,k G Q A,k G T M,k A T R,k B T M,k I J M,k D O Q,k E E J,k G F L,k G L J,k K Q B,k L J T]),
  ([N K Q S,N J K M],[k A A A,k A A I,k A A J,k A A O,k M S O,k E T R,k D G S,k L E Q,k D G T,k F D A,k M S F,k K K D]), ([N I L M,P K M O,N K R S,N L O S],[k A A I,k M S O,k B R G,k F B R,k F D K,k L D Q,k D G K,k D G M]),
  ([N J K M,N L O S,N K R S,N E J K,N A B E,N B D J],[k A A B,k A A G,k A A I,k A A J,k M S O,k E G L,k E J M,k M S R,k K K D,k E D L,k I J J,k D J B,k J O I,k B J Q,k E O L,k E Q B,k L D Q,k D G K,k D G M]), ([P M R S,P M O R,P E F L,P O Q R,N B D O,P B E G,P A E G,N B M O,N B D M,N B J K,N I J M,P I L Q,P K Q R,N G J M,P D J M],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k A I T,k D K B,k E Q K,k I K E,k I K F,k B L B,k E E Q,k A A K,k G Q L,k A A E,k A B E,k I J L,k B B G,k F M B,k J J E,k K M J,k K M M,k K S I,k B B S,k I B S,k A T F,k F O O,k E Q D,k D I T,k D J K,k A T E,k J R S,k J R T,k J S E,k F J D,k K M I,k I O B,k I E R,k I M S,k E M I,k G R B,k G O L,k E S L,k J S O,k I R Q])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P O S T,N G J R,P I L Q,P E F L,N B D R,N I J M,P B E G,P A E G,P K Q R,N G J M,P J K M,P G L O,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M S O,k D F M,k B O F,k E T L,k E T M,k D O D,k E A L,k A A K,k B T I,k I S J,k D G K,k D G S,k D F L,k B O E,k A K B,k A Q Q,k F M B,k J J E,k J J K,k G O T,k D G M,k D G I,k G O K,k E I O,k G Q G,k A E J,k A J G,k A J J,k L D O,k E R F,k E R G,k B R K,k I S L,k K K J,k M S T,k D K O,k E R L,k I R L,k J Q O,k B J S,k E Q F,k K S T,k L D G,k G L T]), ([N M R S,N I K Q,P E F L,P B E I,N B D M,N K M R],[k A A A,k A A B,k M S O,k F B E,k E T M,k I M A,k L D G,k J S F,k E Q F]),
  ([N G I L,N L O S,P K Q R,P B E G,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M S O,k B O F,k E F R,k E Q K,k B E L,k D M F,k E D L,k E J A,k D O D,k E A L,k E E Q,k E J M,k A A K,k B T I,k I A L,k B O E,k E K I,k A K B,k F M B,k F S G,k J J E,k J J K,k B T G,k G O T,k E I O,k G B A,k A E J,k I B S,k I B I,k I J J,k I J L,k B B T,k D K O,k M S S,k D J B,k B B D,k D L M,k B B S,k G M E,k A Q Q,k G O E,k B B B,k D J K,k F B Q,k D J G,k J M K,k F J D,k A J G,k A J J,k I R I,k I R M,k I S J,k I L Q,k I L T,k I O A,k M T A,k D G O,k E Q B,k E R R,k F E S,k J R A,k J T G,k I R O,k F F S,k M T B,k G Q L,k M S T,k D A A,k I S L,k E R F]), ([N A B D,P A E F,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k M R G,k E D D,k E A L,k A A K,k D T T,k F S G,k G K T,k A I J,k A M R,k D I L,k A M E]),
  ([P M R S,P G I L,P K Q R,P B E G,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k E T Q,k E A L,k E E Q,k E J M,k A A K,k G Q L,k B T I,k I A L,k A K B,k F M B,k F S G,k J I M,k J J E,k B T G,k G O T,k G B A,k I B S,k A T F,k F O O,k F T L,k D A F,k D B B,k A T E,k I L Q,k K K Q,k K M F,k F D L,k E L T,k K M L,k J O A,k D I T,k I J J,k D L F,k E D S,k M T E,k F J D,k A I I,k I S J,k I J I,k I K F,k I K I,k G K T,k E F O,k D J M,k D T T,k K F S,k I E B]), ([P L Q S,N F J M,N K R S,P G L O,N E F G,N B D R,P B E G,P D J M,N K M O,P D F G,N M R S,N L O S],[k A A A,k A A B,k A A G,k A A J,k A A O,k M S O,k D E M,k E T M,k E D K,k B L B,k E E Q,k D G S,k L D G,k B L A,k I R I,k F F T,k E D Q,k K O R,k G J T,k F A R,k E E T,k G Q B,k I R J,k K E K,k K R I,k E D S]),
  ([N G K M,P I L Q,P J K M,N L O S,P G I L,P M O S],[k A A L,k A A O,k M S O,k K L D,k A A K,k D G S,k G O E,k G O G,k K K K,k L F L,k F D K]), ([N B D R,N E F G,P B E G,P M O S,P G L O,N L O S,P K Q R],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M S O,k A J R,k M T D,k B L B,k E A L,k E E Q,k A A K,k B T I,k I A L,k B L A,k A K B,k I R I,k F M B,k F S G,k J I M,k J J E,k B T G,k G O T,k E D Q,k G B A,k I B S,k A I I,k A J G,k B L Q,k M S S,k D Q K,k I J I,k I L Q,k A Q Q,k G O E,k G K D,k G K T,k M T F,k E E F,k D F G,k I L O,k M T G,k F D O,k M T I,k B F O,k I L R,k G K G,k J S A,k K L J,k E G B,k K K J,k K L O,k G Q B,k F F S]),
  ([N E F G,P G L O,N L O S,P M O S,P K Q R,P B E G,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M S O,k M T D,k M T J,k E T Q,k A T S,k E D K,k B L B,k E D A,k E E Q,k A A K,k F J D,k A T R,k B L A,k A O M,k J M K,k D O Q,k E D Q,k D B A,k E S Q,k F B Q,k M S Q,k F D O,k G K D,k K G M,k K G T,k A Q Q,k M T I,k D Q K,k F G F,k F G K,k J A J,k J E R,k K K O,k F F D,k J M M]), ([N D R S,P I L Q,P G I L,P E F G,P O Q S,P D J O,P M O S,P D E M],[k A A B,k A A J,k J M O,k J M F,k E J M,k K L B,k J R F]),
  ([P I L Q,P I L O,P G I L,P D J M,N K M Q,P B E G,P K Q R,P A B D,P E F G,P M O S],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k M S O,k G A J,k M T F,k E T S,k E A L,k E D A,k E E Q,k E J M,k K K F,k A A K,k B T I,k I A L,k D O Q,k D F G,k A K B,k A O Q,k A Q S,k F G S,k F M B,k J J E,k B T G,k G B A,k A L L,k I J J,k I B S,k G A O,k B B T,k D J B,k K L O,k B B S,k F F S,k F G A,k D J K,k M T L,k F J D,k A J G,k I R I,k I R R,k I L Q,k K Q A,k B D O,k K K J,k E Q D,k D J L,k G Q B,k I R S,k J S T]), ([P E F G,P A B D,P B E G,P K Q R,P M O S,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k M T D,k B O F,k E T M,k E A L,k E D A,k E E Q,k E J M,k A A K,k B S D,k B T I,k I A L,k B O E,k A K B,k A O M,k F G T,k F M B,k B T G,k G O T,k G B A,k I J J,k I B S,k G A O,k B B T,k D I T,k M S S,k B B S,k J O A,k A Q Q,k G O E,k D J K,k E L K,k E L O,k M T F,k K L M,k K K K,k K L O,k F F O,k F F S,k G M O,k M T M,k B Q E,k D M M,k E L S,k F B Q,k A G D,k L A I,k L D G,k J M K,k F Q M,k F J D,k K K J,k I R O,k G Q B,k E I B]),
  ([P A B D,N L O S,P B E G,P K Q R,P M O S],[k A A B,k A A J,k A A L,k A A O,k A A Q,k M S O,k M T O,k B L B,k A A K,k M T K,k B L A,k E F K,k B B O,k I K F,k G A Q,k I S J,k E S Q,k F J D,k J M K]), ([N L O S,P B E G,P K Q R,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M T D,k M T Q,k E K Q,k B L B,k E J M,k A A K,k B T I,k A A T,k D I A,k D I E,k M T E,k B L A,k F S G,k G O T,k G G S,k D L F,k I B I,k I B J,k M S S,k I J J,k D M I,k G O E,k D I T,k G D F,k J O A,k K K K,k D M L]),
  ([N A B D,N F I L,P L O S,P E F G,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k E K Q,k E J M,k D I A,k I B J,k I B I,k G D D,k D M L,k D M F,k K R O]), ([P I L O,P G I L,P L O R,P D E G,P L O S],[k A A B,k A A J,k A A O,k K O T,k K R R,k E E Q,k G G L,k B B M])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P G I L,P E F O,P A B D,N F I L,P L O S,P K Q R,P B E G],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k E T L,k E T Q,k E L K,k E E Q,k A A K,k B T I,k I A L,k G A I,k K K D,k I J E,k F M B,k B T G,k G O T,k D O Q,k A Q Q,k A L M,k I B S,k G A O,k D B B,k M T F,k G I O,k K L M,k D E S,k L D F,k D J K,k F F O,k M T T,k G O G,k E L L,k E L Q,k L D O,k L E O,k E Q J,k J M K,k J S M,k F J D,k I R O]), ([P J K M,N G J R,P L O S,N F I K,P J M R,P M O S],[k A A A,k A A B,k A A G,k A A L,k A A O,k B O F,k E T L,k A A K,k B O E,k A Q Q,k G O E,k E I O,k G Q L,k E K T,k L D F,k K O R]),
  ([P E F G,P B E G,P M O S,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k A J M,k M T R,k B O F,k E Q K,k E T Q,k D O D,k E A L,k E E Q,k E J M,k A A K,k B T I,k B O E,k D A S,k A K B,k F M B,k F S G,k J J E,k G O T,k E I O,k G B A,k A E J,k I B S,k I B T,k I J J,k I J L,k D D J,k D I T,k D J B,k D J D,k J O A,k D J O,k M T S,k O A A,k B B D,k D K O,k E E O,k B B B,k G M D,k G M E,k K T G,k D J G,k F B Q,k J M K,k F J D,k A J G,k I R I,k I R K,k I S D,k I S J,k I L Q,k J Q F,k J S G,k K M E,k D J T,k E Q J,k O A B,k E B G,k I L L,k L D Q,k E O L]), ([N J K M,P B E G,P K Q R,P M O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k M S Q,k M T R,k O A D,k E T R,k E T K,k E E Q,k A A K,k B T I,k A T S,k D L F,k E D L,k K K E,k F M B,k J I M,k J M K,k G O T,k A T R,k M T E,k K K D,k E D Q,k I B S,k D O Q,k F J D,k E G A,k F B R,k M S L,k A I I,k I S J,k L D Q,k K R G,k D Q K,k I K G,k F E B,k I R J,k G K D,k D J I,k J S B]),
  ([N B D R,P J K M,P L O S,N E F G,P B E G,N K M O,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k E T L,k E D L,k E D O,k B L B,k A A K,k B T I,k I A L,k I S J,k B L A,k A Q Q,k J I M,k G O T,k I K F,k E D Q,k M T F,k A I I,k E F F,k L D F,k D Q K,k G J T,k E E T,k I R J,k K R G,k E D R,k E F I,k G K E,k L D O,k F F O,k F E B,k G O G,k K L E]), ([P B E G,P K Q R,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M S O,k M T R,k O A D,k O A E,k E T L,k B L B,k E D A,k E E Q,k A A K,k B T I,k D L F,k E D K,k E D L,k B L A,k A O M,k A Q Q,k G O E,k M T E,k E D Q,k M T F,k O A F,k L D F,k F J D,k B S Q,k J M K,k G A M,k E S Q,k F B Q,k G A Q,k G K D,k K G T,k K K O,k E E T,k D Q K,k J M M,k F G K,k F F D,k J E R]),
  ([N E F G,P K Q R,N B E G],[k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k M S O,k A T S,k D R L,k B L B,k E D A,k A A K,k A T R,k B L A,k F M B,k J I M,k D J E,k D O Q,k D S D,k I B R,k A L G,k G F T,k E E F,k G G S,k E S Q,k G K T,k D S L,k K I M,k I B M,k F L M]), ([P K M Q,P F G K,N K R S,P G L M,N B D R,N G M O,P G I L,N G J Q,P E F G,N E J Q,P J K M,P K Q S],[k A A L,k D B R,k D D O,k A A K,k G O G,k G O K,k E T F,k F F O,k J T B,k K L M,k D T G,k F D F,k I S B,k K R F]),
  ([N G K M,N I L O,N E J K,N K R S,P L O S,P E F G,P G I O,N B D R,N G M O,P G I L,N G J Q,N E J Q,P J K M,P K Q S,N K M O],[k A A B,k A A I,k A A L,k A A Q,k M S O,k D D M,k E J Q,k D L T,k E G I,k J M T,k A A K,k E K E,k F M B,k O A J,k A D L,k K L E,k F E B,k L D O,k E K F,k E L L,k K R G,k J O A,k G D J,k D K D]), ([P G I L,P D E G,P E F G,P D M R,P L O S,N K R S,N E J K,N B D R,N G J Q,N E J Q,P J K M,P K Q S,N K M O,N B E G],[k A A B,k A A J,k A A L,k A A O,k D S L,k E G I,k E G K,k J O B,k B L B,k A A K,k D A S,k D B B,k D J E,k D S A,k B L A,k A Q Q,k D D J,k D E S,k D S D,k M T T,k G F S,k B M A,k O A K,k G F Q,k L D F,k F O O,k G Q L,k I E A,k J O M,k K A T,k E K D]),
  ([P D E G,N B D R,N B E G,P L O S,P J K M,P K Q S,N K M O,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k O A I,k B O F,k D S B,k A A K,k B T I,k B O E,k A L I,k J J E,k B T G,k G O T,k E I O,k G G S,k G F J,k D S L,k I R M,k O A L,k D R S,k E I T,k G E R,k K T G]), ([N G I L,P E G I,P L O S,N B D R,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B O F,k D S S,k E I T,k E J M,k B O E,k K T G,k I J F,k I S A,k E I O,k B K Q,k K B L,k B K G,k G I M,k K S S]),
  ([P E J K,P K Q S,P B F J,P K Q R],[k A A L,k A A O,k A A Q,k A A K,k G G S,k K E B,k J I K,k L O J,k F L I]), ([P J K M,P D E G,N B D R,P K Q S,P L O S,P K Q R,P M O S],[k A A L,k O A G,k A A K,k O A M,k G O E]),
  ([P G I L,N B D R,P L O S,P K Q S,P K Q R,P M O S],[k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k O A G,k B L B,k E E Q,k E J M,k A A K,k B T I,k I S J,k O A I,k B L A,k F M B,k G O T,k A T T,k D S D,k I D D,k G S F,k D T T,k O A Q,k D L T,k J M T,k J O B,k A D L,k E K E,k D O Q,k G F T,k O A R,k E B G,k J O K,k K K D,k D S E,k E L K,k F B R,k K R G,k J O A,k L D Q,k D K D,k D L I,k F E B,k G D J,k K E R]), ([N B D R,P K Q S,P L O S,P K Q R,P M O S],[k A A L,k A A O,k A A Q,k O A G,k O A S,k A A K,k B T I,k D R S,k G O T,k O A O])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P K Q S,P L O S,P K Q R,P M O S],[k A A B,k A A L,k A A O,k A A Q,k O A G,k O A T,k A A K,k O A I,k F S G,k J M K,k A J Q,k F J D,k A A T,k D I E,k M T S,k D I T,k G G S,k J O A]), ([N K Q S,P K Q R,P E G K],[k A A A,k A A B,k A A G,k A A L,k M S O,k B O F,k E S Q,k F B Q,k B O E,k G F T,k E I O,k D O Q,k G S M]),
  ([N A B D,N E J K,N B E G,N B D J],[k A A B,k A A G,k A A J,k A A L,k E J M,k A A T,k I B I,k D J E,k D M F,k J O B]), ([P D E G,P E G I,N B E G,N B D R,N E J K,N K R S,P M O S,N E J Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k M S O,k B B T,k B O F,k D S L,k J O B,k A A K,k D G S,k B B S,k B O E,k D S S,k E I T,k E J A,k D G T,k E I O,k A J L,k G E M,k G E O,k G E R,k K T I,k K T J,k E Q F,k E J D,k G E T,k J A Q,k J O J,k F D R,k G O E,k G O G,k F A R,k F A S,k K S D,k F F S,k F G A,k G Q B,k K T L,k E J F,k J D A,k J Q J,k J Q Q,k F O F,k G R B,k G O L,k I E A,k F B K,k D J B,k D J K,k J S Q,k I R Q]),
  ([N A B E,P E F L,N B D R,N K O Q,N K M O,N B D O,N B D M,P G I O,P E K M,N G I L,N E K L,N B E G],[k A A A,k A A B,k A A G,k A A O,k D J K,k A B O,k D J F,k B O F,k B E L,k E J A,k I R O,k D K A,k B O E,k I M Q,k E I O,k I M G,k I O L,k F A S,k K S Q,k G R B,k E K J,k F B K,k J S R,k I R Q]), ([P I K M,N G J M,N K O Q,P A E J,P M O S,P B F I,N B D M,P E G I],[k A A A,k A A B,k A A G,k I M F,k B O F,k E L D,k B O E,k E I O,k J O R,k K K I,k F Q G]),
  ([P E G I,P K Q R,P M O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k O A G,k B O F,k E F R,k A T R,k B L B,k E J M,k A A K,k B T I,k I A L,k O A I,k B O E,k B A F,k B L A,k F M B,k F S G,k J J E,k J J K,k B T G,k G O T,k A J Q,k E I O,k G S F,k D S D,k A G Q,k G S M,k D T T,k O B B,k D Q K,k J M K,k O A Q,k O B A,k B B T,k D L T,k D S L,k J M T,k J O A,k J O B,k O B D,k B B S,k A D L,k E K E,k E K I,k D S S,k F J D,k I B T,k A J G,k A J J,k I R M,k D J O,k I M B,k O B E,k A L A,k D K G,k D K E,k J O K,k J Q K,k J T L,k A Q Q,k G O E,k F F S,k J R B,k G O L,k B Q M,k O B G,k E J F,k F A R,k O B F,k G Q B,k J Q Q,k F J K,k I E A,k E R L,k F O O]), ([P E J M,P D M R,P K Q S,P B E J,P A B E,N B D R],[k A A O,k A A Q,k F J K,k I E A,k L A F,k F O O]),
  ([P K M O,P G I L,N K R S,N L O S,P M O S],[k A A J,k A A L,k M S R,k A A K,k K K D,k G O E]), ([P J M O,P M O Q,N G J Q,N L O S,P D J M,P G I L,P M O S],[k M S O,k G Q D,k G Q G,k F G A,k F D K,k K L O]),
  ([N I K M,P D E G,N G J M,N L O S,N B E G,P G I L,P G L O,N E J M,N G J Q,P M O S,N K M O],[k A A A,k A A B,k A A J,k A A L,k A A O,k M S O,k F A R,k F B A,k E T R,k B L B,k A A K,k D G S,k B L A,k A Q Q,k D G T,k D S D,k O B L,k J Q R,k K K J,k D S F,k B R M,k F D K,k B R L,k D F L,k D G K,k G O K,k D G M,k B R T,k B R I,k F D L,k F D O,k K M L,k K Q R,k G Q L,k G F Q,k F B E]), ([P K Q R,P M O S],[k A A A,k A A B,k A A J,k A A L,k A A O,k A A Q,k M S O,k O A G,k O B I,k E T M,k B L B,k E D A,k E E Q,k E J M,k A A K,k B T I,k O A I,k D J E,k D O Q,k D R S,k D R T,k B L A,k A R B,k J J E,k B T G,k G O T,k A A T,k A L G,k D S D,k A R A,k G F J,k G G S,k G F T,k O B B,k F I B,k D S L,k J M T,k J M K,k O B A,k F J D,k E K I,k O B K,k O B J,k D R G,k J O L,k A Q L,k O B M,k B K K,k B B Q,k G F Q,k J O M,k G G G,k E K D,k K A T,k G Q L,k L D G,k F D O,k K E Q,k K L J,k E L O,k O B L,k K K J]),
  ([P G J M,N E J M],[k A A B,k A A J,k B B J,k E E Q,k B B K]), ([N G J M,N J M O,N L O S,P I K Q,P G I L,N K Q S],[k A A A,k A A B,k M S O,k K K J,k E T L,k E T M,k F D K,k L E O,k B Q F,k D G K,k B R K,k D E R]),
  ([N I L O,N K R T,P I L Q,N L O S],[k M S O,k B R K,k F D K,k K T M,k D G K,k L F K]), ([N B E G,N E M O,P G K O,P G J M,P I K O,P M O Q,P O Q R,P M Q R,P G K Q,N E G I],[k A A B,k A A G,k A A J,k A A L,k A K A,k D J E,k D R R,k B L B,k D S B,k E J M,k D O Q,k A A T,k K K B,k B L A,k J A J,k D S K,k D S D,k J D D,k F I E,k M L O,k I M B,k D R L,k D T D,k J R G])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P O S T,P G I L,P G J M,P M O S],[k A A A,k A A B,k A A J,k A A L,k A A O,k M S O,k D F M,k O B O,k B O F,k B L F,k D O D,k E A L,k E E Q,k A A K,k D G K,k D G S,k D F L,k B O E,k A G G,k I K O,k D G M,k D G I,k D G T,k E D I,k E S O,k F B O,k L E K,k L F L,k B K I,k F R B,k G J A,k A S K,k B M G,k B Q O,k K L I,k A Q R,k J R L,k D O Q,k O B T,k M R L,k I L Q,k A I J,k F T I,k J D B,k J D L,k K L A,k D I L,k J M A,k F I M]), ([P B E G,P M O Q,P G I L,P I L O,P I K Q,P J K M,P G J M],[k A A A,k A A B,k A A J,k A A L,k A A O,k M S O,k G A J,k O B Q,k B O F,k E A L,k E E Q,k K K F,k A A K,k D G S,k D O Q,k B O E,k B B I,k G A L,k G A M,k I L Q,k A Q S,k D G T,k B K I,k F E L,k M R L,k G A T,k A I J,k K L Q,k F F S,k F G A,k F T I,k J D B,k J D M,k K L A,k D I L,k J J F,k L A J,k F I K]),
  ([P D E G,P M O Q,P G J M,N O R S,N K Q R,P G I L],[k A A A,k A A B,k A A J,k A A L,k A A O,k M S O,k O B Q,k B O F,k E T L,k E T O,k B L F,k E A L,k E E Q,k D G S,k B O E,k D A T,k I K O,k B B I,k G F E,k D E A,k D G T,k E S O,k F B O,k B K I,k F D M,k F E L,k D D T,k L D J,k G E Q,k G G J,k O B S,k K L Q,k O D B,k F F S,k D D E,k G I S,k E S L,k F B K,k O B T]), ([P M O Q,P G I L,P G J M,N O R S,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M S O,k O D D,k E K Q,k E T L,k E T O,k B L F,k E A L,k A A K,k D G S,k D I B,k D O Q,k D A T,k I K O,k D E A,k D G T,k F G S,k A T R,k F D M,k D D T,k L D J,k I J K,k O B S,k M M B,k J R M,k F F S,k G I S]),
  ([P G I L,P G J M,P M O S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k M S O,k O B Q,k O B O,k O D A,k B O F,k E A L,k E D A,k E E Q,k D G S,k D G O,k B O E,k A K O,k A O S,k B B I,k F B O,k D G Q,k F F L,k B K I,k O D E,k K L I,k G G F,k I S G,k J M G,k D I B,k F J D]), ([P G J M,P M O S],[k A A B,k A A G,k A A J,k A A L,k A A O,k M S O,k O B O,k O D F,k E D A,k E J M,k D G S,k D M F,k D S S,k E D L,k D G T,k F B O,k F Q L,k G B S,k F E K,k D I A,k F G O,k M Q G,k D Q Q]),
  ([P M Q R,P E G I,N M R S,P J M Q,P D E J,N K Q R],[k A A A,k A A B,k A A G,k G I F,k D B O,k B O F,k F B E,k B O E,k J O R,k E I O]), ([N D E G,P D E J,P J M Q,N K Q R,P G L S],[k A A A,k A A B,k A A G,k A A L,k A A O,k M S O,k B O F,k D I B,k D O Q,k D O S,k A A K,k D G S,k B O E,k D G T,k F B O,k E I O,k K D S,k M S B,k J T I,k K A B,k A Q Q,k B E D,k A L Q,k G J E,k O D I,k D F T,k F F A,k D G A,k G G M,k G S L,k D S L,k F B F,k J M I,k L A L,k F J D,k I R M]),
  ([N M Q R,N G I L,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M S O,k O B O,k B O F,k B E L,k D M F,k D S S,k D O D,k E J M,k A A K,k D G S,k B O E,k B E K,k D E A,k D F T,k D G T,k F B O,k F F B,k E I O,k D E B,k D G A,k L D K,k M S B,k E R D,k F L Q,k F S B,k J L T,k A E J,k I B T,k I B I,k D K O,k D J O,k G L S,k E K T,k F B F,k I Q K,k J M I,k A J K,k F J D]), ([P F L O,P M O Q,P D J M,N E J M,P E F L,N E M Q],[k M S O,k J Q O,k K A A,k G Q D,k F G A]),
  ([N G I L,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M S O,k O B O,k O D G,k O D K,k B O F,k E T K,k E T L,k E T O,k B E L,k D M F,k D S S,k E D L,k D O D,k E E Q,k E J M,k A A K,k D G S,k D B O,k B O E,k L B R,k D A T,k B E K,k I J F,k D G T,k E O J,k E S O,k F B O,k L E I,k D B Q,k E Q Q,k E I O,k F F R,k E Q E,k B G F,k L D J,k B M E,k B Q K,k A Q Q,k K K O,k B K J,k D A I,k F M O,k F S Q,k G I F,k J M M,k G Q L,k A E J,k I B T,k I D D,k I B I,k I J J,k J O R,k D F G,k D K O,k D J S,k D L J,k F J D,k B B D,k D R S,k G M J,k B B B,k I B S,k I O S,k D J B,k D J G,k A K E,k I R S,k I R T,k J S S,k O D L,k B J R,k E Q B,k K I R,k D G K]), ([N B D R,P B K M,P F K M,P M O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M S O,k O B O,k O D G,k O D M,k B O F,k E T K,k E T L,k E T O,k B L B,k E A L,k E E Q,k E J M,k A A K,k D G S,k B O E,k B J E,k D A T,k B L A,k D E A,k D G T,k E O J,k F B O,k B K I,k F D M,k D D T,k D D S,k L D J,k L D K,k M J R,k K K O,k O B R,k O B S,k A Q Q,k L A O,k K K L,k F M M,k G Q G,k I S F,k D G O,k E I K,k O B L,k F E S,k B D S,k K L I,k J I O,k B O D,k A I I,k B M S,k D Q K,k G K G,k B F L,k B F Q,k D T D,k E D Q,k B F K,k I B T,k I J F,k I D D,k D J S,k G I E,k O D J,k D L J,k B D K,k G G F,k J S S,k B B S,k I L F,k I R S,k I B S,k A K G,k D J K]),
  ([N A B D,P M O S],[k A A A,k A A B,k A A J,k A A L,k A A O,k M S O,k O B O,k O D G,k O D M,k B O F,k E T L,k E T O,k B L B,k E E Q,k A A T,k D I B,k A A K,k D G S,k B O E,k D A T,k B L A,k D G T,k F B O,k B K I,k F D M,k D D S,k L D J,k L D K,k M J R,k G E Q,k O B R,k A Q Q,k M T I,k D J E,k L A O,k F S O,k G Q G,k G A O,k I B F,k D G O,k O B L,k D L O,k F E S,k K L I,k B B Q,k G A S]), ([P M O S],[k A A A,k A A B,k A A J,k A A L,k A A O,k M S O,k O B O,k O D G,k O D M,k O D Q,k E T L,k E A L,k A A K,k D G S,k D G T,k F B O,k D D S,k L D J,k L D K,k M J R,k O B R,k A Q Q,k L A O,k J M L,k F J D,k I S F,k O B L,k E B J,k E O B,k O D O]),
  ([P F G K,P J Q R,P D J O,P G K Q,P E F J,N B D O,P G M O,P D F G,P G K M,N E J M],[k A A G,k A A O,k B F O,k G J R,k J O M,k G K G,k D R L,k F E R,k I M T,k G Q O,k K F A,k D A J]), ([P D E G,N B D R,P B K M,P F K Q,P I K Q,N B D J,P J K M,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k M S O,k O D R,k B S E,k B O F,k D R B,k B L B,k E D A,k E E Q,k E J M,k D G S,k E I I,k E O O,k F F M,k B O E,k A Q Q,k A Q S,k B L A,k A L G,k G F D,k D G T,k D G K,k E I O,k G Q E,k B K O,k K K O,k D E F,k K L I,k B K M,k F F O,k F F R,k F M O,k G I F,k G O G,k J I Q,k J J L,k L A Q,k B D K,k B J M,k B M E,k B Q K,k A I I,k A J J,k B B S,k D Q K,k A M G,k G L E,k B G R,k B I I,k E E F,k B G O,k O D S,k D T D,k E D Q,k I B T,k I O G,k I D D,k D J S,k K K M,k K L A,k D L J,k D A J,k J S S,k G Q O,k F E R,k G G F,k I R S,k I L F,k A K G,k I B S,k D J K])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P E G I,P J M O,P I K Q,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M S O,k O D R,k B O F,k E F R,k A T R,k E J M,k A A K,k D G S,k F F M,k B O E,k A T S,k B A F,k A Q Q,k D G T,k D G K,k E I O,k G R E,k G Q E,k G S M,k K K O,k D E F,k F F O,k F F R,k D A I,k G O G,k G S K,k J I L,k G Q L,k B Q K,k B G T,k O D I,k J O R,k D T T,k K E D,k L O J,k F L I]), ([P J M O,P B K M,P I K Q,P A B D,P F K Q,P J K M],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k M S O,k O D R,k O E A,k B O F,k E E Q,k A A K,k F F M,k D O Q,k B O E,k A Q Q,k F G S,k D G K,k G F D,k E E M,k O D T,k G Q E,k K K O,k F J D,k D E F,k J M M,k F F R]),
  ([N D O S,N J R S,P G J M,P G I L,N L S T,P D E G,P G K Q,P D F G,P O R S],[k A A B,k A A J,k A A O,k M S O,k A T K,k B L B,k E E Q,k E J M,k L F T,k B L A,k F K G,k J J G,k A T J,k K Q M,k J G F,k J G I,k E M A,k E D Q,k J M S,k G B S,k D K D]), ([N E G I,P D Q R,P G K Q,P A B D,P G I L,N L S T,N J M O,P G M O],[k A A B,k A A G,k A A J,k A A L,k A A O,k O D R,k B L L,k B L B,k E A L,k E E Q,k E J M,k D O Q,k E G T,k E R I,k F E J,k L G G,k B L A,k I M L,k B F F,k G F I,k J B L,k B B I,k J A J,k B G A,k F E M,k G G F,k G G I,k F G D,k F E I,k L A T,k D Q K,k G J G,k G L Q,k O E D,k B E E,k B K D,k F I S,k I O A,k I O G,k D J E,k D S D,k D T D,k J G F,k J R R,k K A I,k A T G,k D R L,k F O R,k I F F]),
  ([N K Q R,P I K Q,P A B D,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M S O,k O D R,k B O F,k E T L,k E T Q,k E A L,k E J M,k A A K,k D G S,k F B T,k F F M,k B O E,k D E A,k D G T,k E B K,k E O J,k E S O,k L E I,k L E J,k K K D,k D G K,k B K I,k D E B,k D E R,k D G I,k D G M,k E R D,k D E E,k D F F,k J L T,k F F O,k K L I,k G O G,k A K S,k O E B,k B L L,k E M Q,k O E E,k I M L,k B E S,k A T R,k K A K,k A T S,k B E E,k G R Q,k G J G,k F E I]), ([P I K Q,P A B D,P G I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k O D R,k O E F,k B O F,k E T M,k B L B,k E D A,k E E Q,k A A K,k D E J,k F B T,k F F M,k I A G,k B O E,k B Q F,k B L A,k A O M,k J J K,k D E I,k K K D,k D G K,k B K I,k B K T,k D G M,k G S M,k K O S,k B K M,k D E Q,k D F F,k D O Q,k B B M,k D E E,k J E E,k G F T,k G G L,k F F O,k M L A,k D S D,k K R Q,k G O G,k I L Q,k E B L,k E O K,k E R F,k A K S,k O E B]),
  ([P G K Q,N B D R,P J K M,P K Q R,N B D J,N B D O,P K Q S,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k M S O,k O D R,k G F T,k D R B,k E T M,k B L B,k E E Q,k E J M,k I A F,k F F M,k L A D,k B B E,k A Q Q,k F M B,k J I M,k B L A,k D G K,k B B T,k A R L,k A I I,k D S D,k G Q E,k B B S,k D Q K,k I B S,k I O A,k D E F,k G K D,k D J K,k K M T,k F F O,k E D Q,k I R R,k G Q O,k G O G,k I J J,k F F K,k B D O,k D J B,k G O D,k D J L,k L B T,k I R S,k E Q F,k J S T]), ([P M O R,N B D J,N A D J,N G M Q,P D F G,P D E G,P G I L],[k A A A,k A A B,k A A I,k A A J,k M S O,k O D R,k D K S,k E T M,k E E Q,k E J M,k E T I,k F B T,k D F E,k K K D,k G O D,k L B T,k E Q F,k F D O,k K L J,k G G F,k G K G,k D S I,k J S D,k E E A,k I B S,k I J J,k D J B]),
  ([P B E G,N B E F,N E J K,P G I L,N J O R,N L R S,N B D O,N A D J],[k A A B,k A A J,k E E Q,k I B S,k I O A,k D I T,k K M Q,k J O A,k E L T]), ([P E F G,N K O R,N K R S,N J O Q,P G I L,N J O R,N A D O,N G O Q,N E J K,N B D O,N A D J,N B D J],[k A A B,k A A J,k A A O,k M S O,k D S L,k E G K,k J M T,k J O B,k E J M,k D G S,k D B B,k I J J,k D G T,k E K L,k O E K,k D J E,k D S J,k I F G,k B B L,k K B E,k K L B,k D S F,k F D L,k K O A]),
  ([P A B D,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k O D R,k O E G,k E T Q,k E D A,k E E Q,k A A K,k D G S,k F B T,k F F M,k B O L,k F B Q,k F G T,k D G T,k F B O,k K K D,k D G K,k F A Q,k F M D,k J M B,k J M K,k L A D,k B T I,k J I M,k J J K,k A Q Q,k D G I,k F I S,k F J D,k B S E,k G O T,k A R L,k G Q E,k A I I,k I S J,k G O L,k G O Q,k D B B,k D E F,k D Q K,k F F O,k A M G,k G O G,k G K T,k D T T,k E E F,k O A Q,k J O B,k D O Q,k O E I,k B M D,k B M F,k O E J,k F F K,k D D L,k F O R,k G Q O,k D A J,k O E L,k D L F,k O A I,k I F J,k I K F,k I O A,k E F O,k K L B,k K G A,k F D L,k E D S,k K O A]), ([P J O Q,P G M O,P G K M,P D J O,N A B D],[k A A B,k A A I,k A A J,k A A L,k A A O,k M S O,k O D R,k B L S,k B L B,k E E Q,k D I B,k D I E,k D G S,k F F M,k B L A,k G F I,k D G K,k B L G,k D G I,k F T A,k G I J,k D A L,k I B F,k B D F,k G Q O,k D L O,k O B D,k F F K,k B B Q,k G A S]),
  ([N B D J,P B D O,P D Q R,P G K M,P I K Q,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k M S O,k O D R,k B O F,k E F R,k B L B,k E E Q,k A A T,k D I B,k D I D,k F F M,k B O E,k I B G,k B L A,k I B F,k D G K,k E I O,k D L S,k D L O,k D G M,k G E Q,k J G G,k B B Q,k G F M,k D F F,k D J E,k A T G,k K L I,k F T O,k G A S,k F E R]), ([N K Q R,P D J M,N A B D,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k M S O,k O D R,k B O F,k B L B,k D O D,k E E Q,k A A T,k D I B,k D I F,k A A K,k D G S,k F F D,k B O E,k B L A,k D E A,k D G T,k E I G,k E S O,k F B O,k F F B,k L E M,k D F E,k E I O,k D E B,k B M E,k E R A,k J E D,k G E Q,k K L I,k E R D,k A R J,k D J E,k J L T,k O E O,k K L A,k I E Q,k O E Q,k F S Q,k I S O,k K K O,k B B K,k G A K,k G A S,k F E I,k F K D,k F T O,k I F E,k A T G,k D L O,k J G F]),
  ([P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k O D R,k O E M,k E K Q,k B L B,k E J M,k A A K,k D G S,k D E J,k F B T,k F F M,k A A T,k D I A,k B L A,k D G T,k D E I,k K K D,k D G K,k A Q Q,k D G M,k D E Q,k D E E,k F F O,k G O G,k O E R,k F S G,k M T E,k I B I,k I B J,k D L F,k D M I,k I J J,k G D F,k D I T,k K L D,k G E A,k D M M]), ([P B D O,P E G K,P D E G,P O R S,P A B D],[k A A L,k A A O,k A A Q,k M S O,k F I R,k A A K,k D G S,k L F T,k J J K,k F I Q,k E S O,k J G F])
]
private def rs31 : List (List Lit × List Cid) := [
  ([N K Q R,P J M O,P A B D],[k A A A,k A A B,k A A I,k A A L,k A A O,k M S O,k O D R,k E T L,k A A K,k D G S,k F F M,k D G T,k E B K,k E O J,k F B O,k L E I,k D G K,k M S B,k D E R,k O E B,k D E E,k A K S,k F F O,k G O G]), ([P E G I,N K M Q,P F L Q,N B D R,N B E F,N G K M,P B E J,N A D O,P D J M,N J O R,P G I R,N E J M],[k A A G,k A A O,k O E S,k E J R,k K B B,k K A S,k D M F,k I F G,k G Q L,k D J B,k I D E,k E S G,k J S L,k I R O]),
  ([P J K M,N B D O,P K M O,N B E F,P E G K,N A D J,N B D R,N G K M,P B E J,N A D O,N J O R,P G I R,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k M S O,k O E S,k D K S,k E K Q,k B B F,k E J M,k D G S,k B E L,k D S S,k E J A,k A Q Q,k G O B,k D G T,k B E K,k I B T,k D E F,k D J O,k F F O,k I O J,k G O G,k K S J,k D O E,k E Q D,k O F B,k D L M,k D R S,k A F R,k I B S,k I F K,k D J B,k J S L]), ([P E G K,P O R S,P D E G,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k M S O,k O D R,k O E S,k B O F,k D R B,k E K Q,k B B F,k E J M,k D G S,k L F T,k B E L,k D M F,k D S S,k E D L,k B O E,k A R B,k A L I,k D G T,k D F F,k B E K,k I B I,k I J J,k E I O,k A R A,k D E F,k J E F,k O E T,k F F O,k A J E,k I O G,k I M B,k E R F,k O F A,k B T I,k F M B,k G G S,k J J K,k O B B,k G O T,k I B T,k D S L,k F O R,k A S M,k B T J,k J M K,k D D K,k D J O,k I O F,k F J D,k A S L,k I O J,k I S J,k A Q R,k G Q O,k K M O,k K S K,k B R D,k E L J,k E J E,k B R B,k I M F,k K M R,k E J L,k F A R,k G F M,k O F D,k B S S,k I L K,k D D A,k E M E]),
  ([N J K M,P B E G,N B E F,N E J K],[k A A B,k A A I,k A A J,k A A L,k A A Q,k O D R,k M S Q,k E E Q,k A A K,k E O O,k F M D,k J O I,k I B S,k D J B]), ([P K Q S,N J O R,N E G K,N B D J,P D E G,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k O E S,k D D M,k D D O,k D R B,k E K Q,k B L B,k E E Q,k E J M,k L A K,k B E L,k D M F,k D S S,k E D L,k E J A,k F M B,k J J K,k B L A,k B E K,k I J J,k I B T,k F O R,k F T O,k D S D,k D J O,k I F L,k I B S,k I O J,k K M T,k D J B,k K S J,k J R T,k E Q D]),
  ([P O R S,P D E G,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k M S O,k O D R,k O E S,k O F E,k B O F,k D R B,k B L B,k E A L,k E D A,k E E Q,k E J M,k D G S,k L F T,k D M F,k E D L,k B B E,k B O E,k B L A,k A I J,k A L G,k D G T,k L F S,k D F F,k I B I,k I J J,k E I O,k D S D,k D Q Q,k J E F,k O F F,k A Q Q,k A L Q,k A R J,k A L T,k G Q O,k G J G,k D A L,k B E E,k K A G,k E R S,k B T F,k G O T,k O F G,k F B Q,k J G K,k K L A,k F I O,k I O A]), ([P J K M,P D E G,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A Q,k M S O,k O D R,k O E S,k O F I,k B O F,k D R B,k E A L,k E E Q,k E J M,k F F M,k D M F,k E D L,k D F J,k F F K,k B O E,k A Q Q,k A I J,k D G K,k I B I,k I J J,k G O D,k E I O,k D Q Q,k D G M,k F A T,k D F F,k G E M,k G L T,k J E F,k B B D,k D R S,k F I F,k B B B,k I L Q,k E R F,k F M L,k O F A,k I B S,k G M E,k D J B,k D J G,k M T B]),
  ([P D E G,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k M S O,k O D R,k O E S,k O F I,k O F J,k B O F,k D R B,k E D A,k E J M,k D G S,k E B M,k F F M,k D M F,k E D L,k F F K,k M S Q,k B O E,k A L G,k D G T,k D G K,k I B I,k I J J,k J M K,k E I O,k G G T,k D D S,k D G I,k F J D,k O F F,k B T I,k D F A,k D R S,k G O T,k I S K,k G E R,k J O J,k F F R,k E J E,k K T K]), ([N J K M,P E G L],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k O D R,k O E S,k M S Q,k E J M,k E S T,k D S S,k J O K,k I J F,k G G T]),
  ([P K Q S,P E G K,N B E F,P E G L,P D G I,P E G I,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k M S O,k O D R,k O E S,k O F L,k B O F,k E T Q,k E A L,k E J M,k A A K,k D G S,k F F M,k L A D,k B E L,k D S S,k E J A,k B O E,k A Q Q,k F M D,k J M B,k J M K,k D G T,k D G K,k B S E,k O E A,k O F A,k B E K,k A K J,k I J F,k E I O,k A R L,k I B T,k F I S,k F J D,k G Q E,k G O M,k G O Q,k B T I,k J J K,k O A Q,k A L R,k D J O,k D E F,k B Q M,k G O T,k D S L,k F F O,k E J F,k D B B,k I O F,k G O G,k G M K,k E K L,k J O R,k K B A,k E L A,k F A R,k G Q L,k I O K,k G O D,k F B E,k B Q Q,k K T A,k F F K,k B R B,k E Q F,k F O R,k G J G,k G Q O,k E J L,k K B Q,k O F B]), ([N B D J],[k A A G,k A A I,k A A L,k A A O,k M S O,k O D R,k O E S,k O F K,k D G S,k D E J,k F F M,k B E L,k D S S,k E D L,k A G S,k D I B,k D O Q,k D O R,k D O S,k D G T,k D E I,k D G K,k I I T,k D Q Q,k O F L,k E K I,k D G M,k O F M,k G S R,k D F F,k F B Q,k D E E,k O E A,k F F O,k B T T,k M Q G]),
  ([],[k A A L,k A A Q,k O F O,k A A K,k F G T,k F S G,k F S I,k M S Q,k A Q Q,k F S B,k O E R])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.leaf rs15))))) (.node (.node (.node (.node (.leaf rs16) (.leaf rs17)) (.node (.leaf rs18) (.leaf rs19))) (.node (.node (.leaf rs20) (.leaf rs21)) (.node (.leaf rs22) (.leaf rs23)))) (.node (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.leaf rs27))) (.node (.node (.leaf rs28) (.leaf rs29)) (.node (.leaf rs30) (.leaf rs31)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [P F G I] := ⟨P F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 9 10 11 <;> first | rfl | exact absurd hv p6⟩
  have he7 : EvalCl fn [P G J K] := ⟨P G J K, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [N B D E,N D J K] := by by_contra hne; exact p8 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 2 7 8 <;> first | rfl | exact absurd ⟨N D J K, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [N R S T,N I L O] := by by_contra hne; exact p10 ⟨(by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne), (by cases hv : fn 6 9 11 <;> first | rfl | exact absurd ⟨N I L O, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N R S T] := ⟨N R S T, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 13 14 15 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N J K Q] := ⟨N J K Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 12 <;> first | rfl | exact absurd hv p12⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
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
    · exact he11
    · exact he12
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4.main
