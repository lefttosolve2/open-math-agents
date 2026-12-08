import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1908 original clauses, 317
learned clauses, 10385 unit-propagation hints, max 87 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [N K M O,N F J M], [N K M O], [P F J K], [N R S T]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m1T A B D F, .m2T A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D J, .m3F A B D J,
  .m3T A B D J, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m2F A B E J, .m3F A B J K, .m3F A B J O, .m1F A D E F,
  .m2F A D E F, .m1F A D F J, .m3F A D J K, .m3F A D J O, .m3T A E F G, .m1F A E F I, .m3T A E F L, .m3T A E G L,
  .m3T A E G Q, .m3T A E I L, .m3T A G I L, .m3T A G I Q, .m3F A J K M, .m3F A J K O, .m3F A J M O, .m1T B D E F
]
private def sp1 : List (OrigSpec) := [
  .m2T B D E F, .m3T B D E F, .m1T B D E J, .m3T B D E J, .m2T B D E L, .m3T B D E L, .m1T B D F G, .m3T B D F G,
  .m1F B D F J, .m3F B D F K, .m3F B D F L, .m1F B D G I, .m1F B D G M, .m1F B D I J, .m3F B D I M, .m2F B D J K,
  .m3F B D J K, .m3F B D J O, .m3F B D J R, .m3F B D K O, .m1F B E F J, .m3F B E F L, .m3T B E I L, .m2F B F G J,
  .m3T B F G L, .m1F B F J O, .m1F B F J R, .m3T B G I L, .m3F B J K M, .m3F B J K R, .m3T B J K R, .m3F B J M R
]
private def sp2 : List (OrigSpec) := [
  .m3F B J O Q, .m3F B J O R, .m3F B J Q R, .m3F B O Q R, .m3T D E F G, .m1F D E F I, .m2F D E F I, .m2T D E F I,
  .m3F D E F I, .m3T D E F I, .m1F D E F J, .m2F D E F K, .m1F D E F L, .m1F D E G I, .m2F D E G I, .m1F D E G M,
  .m1F D E I J, .m1F D E I K, .m3T D E I O, .m1F D E J K, .m2F D E J K, .m3F D E J K, .m3F D E J L, .m1F D E J O,
  .m2F D E J O, .m1T D E K L, .m3T D E K L, .m1T D E K M, .m3F D E K O, .m1F D E L M, .m2F D F G I, .m3F D F G I
]
private def sp3 : List (OrigSpec) := [
  .m2T D F G L, .m3T D F G L, .m1F D F G M, .m3F D F G M, .m2F D F I K, .m3F D F I K, .m2T D F I L, .m3T D F I L,
  .m3F D F I M, .m3F D F I O, .m2T D F J K, .m3T D F J K, .m1F D F K M, .m3F D F K M, .m1F D F K O, .m2F D F K O,
  .m3F D F K O, .m1F D F L M, .m1T D G I K, .m2T D G I L, .m1F D G I M, .m2F D G J K, .m2T D I J K, .m1F D I K M,
  .m2F D I K M, .m3T D I K M, .m2F D I K O, .m3F D I K O, .m2T D J K L, .m3T D J K L, .m1F D J K M, .m2F D J K M
]
private def sp4 : List (OrigSpec) := [
  .m3F D J K M, .m3T D J K M, .m1F D J K O, .m2T D J K O, .m3F D J K O, .m1T D J K R, .m3F D J K R, .m3T D J K R,
  .m1F D J L M, .m3F D J M O, .m3T D J M R, .m2F D J O R, .m3F D K M O, .m3F D K O Q, .m3F D K Q R, .m3T D L M O,
  .m1T E F G I, .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J, .m1T E F G L, .m2F E F G L, .m2T E F G L,
  .m3T E F G L, .m2T E F I L, .m3T E F I L, .m1T E F I M, .m1F E F J L, .m2T E F J L, .m2F E F J O, .m3F E F J O
]
private def sp5 : List (OrigSpec) := [
  .m3F E F J R, .m2T E F K L, .m2F E F L M, .m3F E F L M, .m1T E F L O, .m2T E F L Q, .m2F E F O R, .m1T E G I K,
  .m2T E G I L, .m3T E G I L, .m2T E G I M, .m3F E G I Q, .m1T E G L Q, .m2T E G L Q, .m3T E G L Q, .m3T E G M O,
  .m1F E I J L, .m2T E I J L, .m2T E I K L, .m1T E I K M, .m2F E I K O, .m1T E I L O, .m2F E I L O, .m2F E I L Q,
  .m2T E I L Q, .m3T E I M O, .m2T E J K L, .m3T E J K L, .m1T E J K Q, .m3F E J K R, .m1F E J L M, .m2T E J O R
]
private def sp6 : List (OrigSpec) := [
  .m3F E K M R, .m3F E K Q R, .m3T E L M O, .m2T E L M Q, .m3T E L M Q, .m2T E L O Q, .m3T E L O Q, .m3F E O Q R,
  .m1F F G I J, .m1F F G I K, .m2F F G I K, .m1F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M,
  .m3F F G I Q, .m2F F G J K, .m2F F G J O, .m2F F G J R, .m1T F G K L, .m1F F G L M, .m1T F G L M, .m3F F G L M,
  .m1F F G L Q, .m1T F G L Q, .m2T F G L Q, .m3T F G L Q, .m3T F G M R, .m2F F I J R, .m1F F I K L, .m3T F I K L
]
private def sp7 : List (OrigSpec) := [
  .m1T F I K M, .m2F F I K M, .m3F F I K M, .m3T F I K M, .m3F F I K O, .m3F F I K R, .m1F F I L M, .m1F F I L O,
  .m2T F I L O, .m1T F I L Q, .m2T F I L Q, .m3T F I L Q, .m1T F I M Q, .m3T F I M R, .m1F F I O R, .m2T F J K L,
  .m3T F J K L, .m3T F J K M, .m1T F J K O, .m1T F J K R, .m3T F J K R, .m3T F J K T, .m3T F J M R, .m3F F J O R,
  .m3T F J O R, .m3F F J O T, .m2F F K M O, .m1T F K M Q, .m1T F L M O, .m3T F L M O, .m3T F L M Q, .m3T F L O Q
]
private def sp8 : List (OrigSpec) := [
  .m2F F M O R, .m3F F M O R, .m1F G I J K, .m2T G I J K, .m3T G I J K, .m1F G I J T, .m2T G I K L, .m1T G I K M,
  .m3F G I K M, .m3T G I K M, .m1T G I K O, .m1T G I K Q, .m3T G I K Q, .m2T G I L M, .m1T G I L O, .m2T G I L O,
  .m3T G I L O, .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m1T G I M O, .m2T G I M O, .m3T G I M O, .m1T G I M Q,
  .m2T G I M Q, .m3F G I M Q, .m3T G I M Q, .m1T G I O Q, .m2T G I O Q, .m2T G I O R, .m2T G I O T, .m2T G I Q S
]
private def sp9 : List (OrigSpec) := [
  .m2T G I R S, .m2T G I R T, .m1T G J K M, .m2T G J O T, .m3T G J O T, .m2T G J R S, .m2T G J R T, .m2F G K M O,
  .m3F G K M O, .m1T G K M Q, .m2T G K M Q, .m3T G K M Q, .m2T G L M O, .m3T G L M O, .m1T G L M Q, .m3T G L M Q,
  .m2F G M O Q, .m2T G M O Q, .m3T G M O Q, .m2F G M O R, .m2T G O R S, .m2T I J K L, .m3T I J K L, .m1T I J K M,
  .m2T I J K M, .m3T I J K M, .m1T I J K O, .m1T I J K R, .m2T I J L O, .m1T I J L Q, .m2T I J L Q, .m2T I J M O
]
private def sp10 : List (OrigSpec) := [
  .m2T I J M Q, .m2T I J O Q, .m2T I J O T, .m3T I J O T, .m2T I J R T, .m1T I K L Q, .m1T I K M O, .m2F I K M O,
  .m3F I K M O, .m2T I K M Q, .m3F I K M Q, .m3T I K M Q, .m1T I K O Q, .m2T I K O Q, .m3F I K Q R, .m2T I K Q S,
  .m2T I K R S, .m3T I K R S, .m3F I K R T, .m1F I L M Q, .m2F I L M Q, .m3F I L M Q, .m1F I L M R, .m1F I L Q R,
  .m2F I L Q R, .m2T I M O Q, .m3T I M O Q, .m2F I M O R, .m3F I M O R, .m3T I M O T, .m3F I M Q R, .m2F I M Q S
]
private def sp11 : List (OrigSpec) := [
  .m2T I M Q S, .m3F I M Q S, .m2T I M Q T, .m3F I O Q R, .m3F I O S T, .m1T J K L R, .m1F J K M O, .m2F J K M O,
  .m3F J K M O, .m2F J K M Q, .m3F J K M Q, .m2F J K M R, .m3F J K M R, .m3T J K M R, .m1T J K M T, .m3F J K M T,
  .m2T J K O Q, .m2F J K O R, .m2F J K O T, .m3F J K O T, .m1F J K Q R, .m3F J K Q R, .m1F J K Q T, .m2F J K R S,
  .m3F J K R S, .m2F J K R T, .m3F J K R T, .m1F J L Q R, .m2F J L Q R, .m2F J M O R, .m2T J M O R, .m3T J M O R
]
private def sp12 : List (OrigSpec) := [
  .m2F J M O T, .m1F J M Q R, .m2F J M Q R, .m3F J M Q R, .m3F J O Q R, .m2F J O Q T, .m3F J O Q T, .m2F J O R S,
  .m3F J O R S, .m1F J O R T, .m2F J O R T, .m2T J O R T, .m3F J O S T, .m3F J Q R T, .m2F J Q S T, .m3F J R S T,
  .m2F K L Q R, .m2F K L R S, .m1F K M O Q, .m2F K M O Q, .m3F K M O Q, .m2F K M O R, .m3F K M O R, .m3F K M O S,
  .m2F K M O T, .m3F K M O T, .m1F K M Q R, .m2F K M Q R, .m3F K M Q R, .m2F K M Q S, .m2F K M R S, .m1F K O Q R
]
private def sp13 : List (OrigSpec) := [
  .m2F K O Q R, .m3F K O Q R, .m2F K O R S, .m3F K O R S, .m3F K R S T, .m1T L M O Q, .m2T L M O Q, .m3T L M O Q,
  .m3T L M O R, .m3T L M O S, .m2F L M Q R, .m3F L M Q R, .m2T L M Q S, .m2T L M R S, .m3T L M R S, .m2F L O Q R,
  .m3F L O Q R, .m1T L Q R S, .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m3F M O R T, .m1F M Q R S, .m1T O Q R S,
  .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m3F O Q S T, .m3T O Q S T, .m2F O R S T, .m3F O R S T, .m1F Q R S T
]
private def sp14 : List (OrigSpec) := [
  .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E K, .k5 A B D E L, .k5 A B D E M, .k5 A B D E O,
  .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D F L, .k5 A B D G L, .k5 A B D I K, .k5 A B D I L, .k5 A B D I M,
  .k5 A B D J K, .k5 A B D K L, .k5 A B D K M, .k5 A B E F G, .k5 A B E G L, .k5 A B E I L, .k5 A B E K L, .k5 A B E L Q,
  .k5 A B F G L, .k5 A B F G O, .k5 A B F I L, .k5 A B F L Q, .k5 A B G I L, .k5 A B J K L, .k5 A D E F L, .k5 A D E G L
]
private def sp15 : List (OrigSpec) := [
  .k5 A D E K L, .k5 A D F G L, .k5 A D F I L, .k5 A D F K L, .k5 A D F K Q, .k5 A D F L Q, .k5 A D J K L, .k5 A E F G L,
  .k5 A E F G O, .k5 A E F G Q, .k5 A E F G T, .k5 A E F I L, .k5 A E F I O, .k5 A E F K L, .k5 A E F L Q, .k5 A E F M O,
  .k5 A E F O Q, .k5 A E G I L, .k5 A E G K L, .k5 A E G L Q, .k5 A E G L S, .k5 A E G Q R, .k5 A E L M O, .k5 A E L M Q,
  .k5 A E L Q S, .k5 A E Q R S, .k5 A F G L Q, .k5 A F I K M, .k5 A F I O R, .k5 A F J K L, .k5 A G I L Q, .k5 A G L M O
]
private def sp16 : List (OrigSpec) := [
  .k5 A G Q R S, .k5 A I J K L, .k5 A J K L Q, .k5 A J K M Q, .k5 A J M O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F L,
  .k5 B D E F M, .k5 B D E F O, .k5 B D E G L, .k5 B D E G M, .k5 B D E G O, .k5 B D E I K, .k5 B D E I L, .k5 B D E I M,
  .k5 B D E I Q, .k5 B D E J L, .k5 B D E K L, .k5 B D E K M, .k5 B D E L O, .k5 B D E L Q, .k5 B D E O R, .k5 B D F G L,
  .k5 B D F G M, .k5 B D F I L, .k5 B D F I M, .k5 B D F I Q, .k5 B D F K L, .k5 B D F L O, .k5 B D F L Q, .k5 B D F O Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B D G I K, .k5 B D G I L, .k5 B D G K L, .k5 B D G L O, .k5 B D G L Q, .k5 B D G M O, .k5 B D G M Q, .k5 B D G O Q,
  .k5 B D I K L, .k5 B D I L Q, .k5 B D I M Q, .k5 B D J K L, .k5 B D J K M, .k5 B D J L O, .k5 B D J O R, .k5 B D J O T,
  .k5 B D L O Q, .k5 B D L Q T, .k5 B D M O Q, .k5 B E F G L, .k5 B E F G O, .k5 B E F I L, .k5 B E F K L, .k5 B E F L O,
  .k5 B E G I L, .k5 B E G L Q, .k5 B E I K L, .k5 B E I L O, .k5 B E I L Q, .k5 B E I M Q, .k5 B E I O T, .k5 B E J K L
]
private def sp18 : List (OrigSpec) := [
  .k5 B E M O Q, .k5 B F G K L, .k5 B F G L O, .k5 B F G L Q, .k5 B F G M Q, .k5 B F G O Q, .k5 B F G O T, .k5 B F I K L,
  .k5 B F I L Q, .k5 B F I M O, .k5 B F I M Q, .k5 B F I O Q, .k5 B F J K L, .k5 B F K M Q, .k5 B F L M O, .k5 B F L Q R,
  .k5 B F L Q S, .k5 B F L R S, .k5 B F M O Q, .k5 B G I K L, .k5 B G I L Q, .k5 B G I L R, .k5 B G I M O, .k5 B G L M O,
  .k5 B G L R S, .k5 B G M O Q, .k5 B I J K L, .k5 D E F G L, .k5 D E F I L, .k5 D F G K L, .k5 D F G L Q, .k5 D F G O Q
]
private def sp19 : List (OrigSpec) := [
  .k5 D F I K L, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O Q, .k5 D F J K L, .k5 D F J O T,
  .k5 D F K M Q, .k5 D F K M T, .k5 D F K O Q, .k5 D F K R S, .k5 D F L M O, .k5 D G I K L, .k5 D G I L Q, .k5 D G I M O,
  .k5 D G I M Q, .k5 D G I O Q, .k5 D G I Q S, .k5 D G I R S, .k5 D G K M Q, .k5 D G L Q T, .k5 D I J K L, .k5 D I M O Q,
  .k5 D J K L M, .k5 D J K L O, .k5 D J K L Q, .k5 D J K M Q, .k5 D J K M R, .k5 D J K M S, .k5 D J K O Q, .k5 D J K O R
]
private def sp20 : List (OrigSpec) := [
  .k5 D J K O S, .k5 D J O Q T, .k5 D K M Q S, .k5 D L M O Q, .k5 D L O R S, .k5 E F G K L, .k5 E F G K M, .k5 E F G L M,
  .k5 E F G L O, .k5 E F G L Q, .k5 E F G M O, .k5 E F G M Q, .k5 E F G M R, .k5 E F G O Q, .k5 E F G O R, .k5 E F G O T,
  .k5 E F G Q S, .k5 E F G R S, .k5 E F G R T, .k5 E F I J K, .k5 E F I K L, .k5 E F I K M, .k5 E F I K R, .k5 E F I L O,
  .k5 E F I L Q, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q, .k5 E F I O R, .k5 E F I O T, .k5 E F I Q S
]
private def sp21 : List (OrigSpec) := [
  .k5 E F I Q T, .k5 E F I R T, .k5 E F J K L, .k5 E F J O T, .k5 E F K M Q, .k5 E F L M O, .k5 E F L O R, .k5 E F L Q S,
  .k5 E F L R S, .k5 E F M O Q, .k5 E F M O T, .k5 E F O Q S, .k5 E F O R S, .k5 E G I K L, .k5 E G I K M, .k5 E G I K S,
  .k5 E G I L Q, .k5 E G I L R, .k5 E G I L S, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M S, .k5 E G I O Q, .k5 E G I O T,
  .k5 E G I Q R, .k5 E G I Q S, .k5 E G I R S, .k5 E G K M Q, .k5 E G L M O, .k5 E G L M Q, .k5 E G L Q R, .k5 E G L Q S
]
private def sp22 : List (OrigSpec) := [
  .k5 E G L Q T, .k5 E G L R S, .k5 E G L S T, .k5 E G M O Q, .k5 E G M Q S, .k5 E G M R S, .k5 E G O Q S, .k5 E G O Q T,
  .k5 E G O R S, .k5 E G Q R S, .k5 E I J K L, .k5 E I J K M, .k5 E I K M Q, .k5 E I L M O, .k5 E I L O Q, .k5 E I M O Q,
  .k5 E I M Q S, .k5 E I M R S, .k5 E I O Q S, .k5 E I O R S, .k5 E I Q R S, .k5 E I Q R T, .k5 E J K O Q, .k5 E J K Q R,
  .k5 E J Q R S, .k5 E K Q R S, .k5 E L M O Q, .k5 E L M O R, .k5 E L M O S, .k5 E L M O T, .k5 E L M Q S, .k5 E L O Q S
]
private def sp23 : List (OrigSpec) := [
  .k5 E L O R S, .k5 E L Q R S, .k5 E L Q R T, .k5 E L Q S T, .k5 E M Q S T, .k5 E O Q S T, .k5 F G L M O, .k5 F G L O Q,
  .k5 F G L Q R, .k5 F G L R S, .k5 F G M O Q, .k5 F G O R S, .k5 F G Q R S, .k5 F I J K L, .k5 F I J K M, .k5 F I J K R,
  .k5 F I J O R, .k5 F I K M Q, .k5 F I K O R, .k5 F I L M O, .k5 F I L O Q, .k5 F I L Q S, .k5 F I L R S, .k5 F I M O Q,
  .k5 F I M O R, .k5 F I M Q S, .k5 F I O Q T, .k5 F I O R S, .k5 F I Q R S, .k5 F J K M Q, .k5 F J K M R, .k5 F J K M S
]
private def sp24 : List (OrigSpec) := [
  .k5 F J K O Q, .k5 F J K O R, .k5 F J K O S, .k5 F J K Q S, .k5 F J K R S, .k5 F J M Q S, .k5 F J O Q S, .k5 F J O Q T,
  .k5 F J O R S, .k5 F J Q R S, .k5 F K Q R S, .k5 F L M O Q, .k5 F L M O R, .k5 F L O Q S, .k5 F L O R S, .k5 F L Q R S,
  .k5 F L Q R T, .k5 F O Q S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K Q, .k5 G I J K R, .k5 G I J O R,
  .k5 G I J R T, .k5 G I K M Q, .k5 G I K M R, .k5 G I K O Q, .k5 G I K O R, .k5 G I K O T, .k5 G I K R S, .k5 G I L M O
]
private def sp25 : List (OrigSpec) := [
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L Q S, .k5 G I L R S, .k5 G I L S T, .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q S,
  .k5 G I M Q T, .k5 G I M R S, .k5 G I O Q S, .k5 G I O Q T, .k5 G I O R S, .k5 G I Q R S, .k5 G I Q S T, .k5 G J M O Q,
  .k5 G K M R S, .k5 G K O Q T, .k5 G K Q R S, .k5 G L M O Q, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q S,
  .k5 G L M Q T, .k5 G L M R S, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q R T
]
private def sp26 : List (OrigSpec) := [
  .k5 G L Q S T, .k5 G M O R S, .k5 G M Q S T, .k5 G O Q S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R,
  .k5 I J K L S, .k5 I J K M Q, .k5 I J K O R, .k5 I J K R S, .k5 I J K R T, .k5 I J L M O, .k5 I J M O Q, .k5 I J O Q T,
  .k5 I J O R S, .k5 I J Q R S, .k5 I K M Q S, .k5 I K M R S, .k5 I K Q R S, .k5 I L M O Q, .k5 I L M O R, .k5 I L Q R T,
  .k5 I M Q R S, .k5 I O Q S T, .k5 K M Q R S, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T
]
private def sp27 : List (OrigSpec) := [
  .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L O Q S T, .k6 A B D F G I, .k6 A B D F I J, .k6 A B D F I K, .k6 A B D F J O,
  .k6 A B D F J R, .k6 A B D F J T, .k6 A B D F M O, .k6 A B D G I J, .k6 A B D I J O, .k6 A B D I J R, .k6 A B D I J T, .k6 A B D I M O,
  .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J K Q, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T, .k6 A B D J M O, .k6 A B D J M R,
  .k6 A B D J M T, .k6 A B D J O R, .k6 A B D J O T, .k6 A B D J Q R, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D K M O, .k6 A B D K R S, .k6 A B D O Q R, .k6 A B D O R S, .k6 A B D O S T, .k6 A B D R S T, .k6 A B E F I J, .k6 A B E F J O,
  .k6 A B E F J R, .k6 A B E J K R, .k6 A B E J O R, .k6 A B E J R T, .k6 A B F G I J, .k6 A B F I K R, .k6 A B F J R T, .k6 A B F J S T,
  .k6 A B F K O T, .k6 A B F O Q R, .k6 A B F R S T, .k6 A B J K M O, .k6 A B J K R S, .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J R S T,
  .k6 A B K O Q R, .k6 A B K R S T, .k6 A B O R S T, .k6 A D E F I J, .k6 A D E F J O, .k6 A D E J K O, .k6 A D E J K R, .k6 A D E J K T
]
private def sp29 : List (OrigSpec) := [
  .k6 A D E K M O, .k6 A D E O R S, .k6 A D F G I J, .k6 A D F I J R, .k6 A D F I J T, .k6 A D F J M O, .k6 A D F J O R, .k6 A D F J O T,
  .k6 A D F K M O, .k6 A D F R S T, .k6 A D J K M O, .k6 A D J K M Q, .k6 A D J K O R, .k6 A D J K O T, .k6 A D J K Q R, .k6 A D J K R S,
  .k6 A D J K R T, .k6 A D J M O R, .k6 A D J M O T, .k6 A D J M Q R, .k6 A D J O Q R, .k6 A D J O R S, .k6 A D J O R T, .k6 A D J R S T,
  .k6 A D K O Q R, .k6 A D K R S T, .k6 A D O R S T, .k6 A E F G I J, .k6 A E F I J R, .k6 A E F I O R, .k6 A E F J M O, .k6 A E F J O R
]
private def sp30 : List (OrigSpec) := [
  .k6 A E F J O T, .k6 A E F J R T, .k6 A E F K M O, .k6 A E G I J O, .k6 A E G I J R, .k6 A E G I J T, .k6 A E G I M O, .k6 A E G J R T,
  .k6 A E I J R T, .k6 A E J K M O, .k6 A E J K O R, .k6 A E J R S T, .k6 A F G I J O, .k6 A F G I J R, .k6 A F G I J T, .k6 A F J R S T,
  .k6 A G I J R T, .k6 A G O R S T, .k6 A I J R S T, .k6 A J K M O R, .k6 A J K M O T, .k6 A J K M Q R, .k6 A J K R S T, .k6 A J O R S T,
  .k6 A K M O Q R, .k6 A K O R S T, .k6 B D F G I J, .k6 B D F I K O, .k6 B D F J M O, .k6 B D F J O R, .k6 B D F J O T, .k6 B D F J R T
]
private def sp31 : List (OrigSpec) := [
  .k6 B D F K M O, .k6 B D F K O R, .k6 B D F R S T, .k6 B D G I J O, .k6 B D G I J R, .k6 B D G K M O, .k6 B D I K M O, .k6 B D I K O R,
  .k6 B D I K Q R, .k6 B D I M O R, .k6 B D I M Q R, .k6 B D J K M O, .k6 B D J K O R, .k6 B D J K O T, .k6 B D J K Q R, .k6 B D J K R S,
  .k6 B D J K R T, .k6 B D J M Q R, .k6 B D J O R S, .k6 B D J R S T, .k6 B D K M O Q, .k6 B D K M O R, .k6 B D K M O T, .k6 B D K M Q R,
  .k6 B D K O Q R, .k6 B D K R S T, .k6 B D O R S T, .k6 B E F G I J, .k6 B E F G L R, .k6 B E F J M O, .k6 B E F J O T, .k6 B E F K M O
]
private def sp32 : List (OrigSpec) := [
  .k6 B E G I J O, .k6 B E G I J Q, .k6 B E G I J R, .k6 B E G I M O, .k6 B E G K M O, .k6 B E G K O R, .k6 B E I J O R, .k6 B E I J R T,
  .k6 B E I K O T, .k6 B F G I J R, .k6 B J K M O R, .k6 B J K M Q R, .k6 B J K Q R T, .k6 B J K Q S T, .k6 B J K R S T, .k6 B J M Q R T,
  .k6 B J O Q R T, .k6 B J O Q S T, .k6 B J O R S T, .k6 B K M O Q R, .k6 B K O Q R T, .k6 D E F G I J, .k6 D E F I J O, .k6 D E F I J Q,
  .k6 D E F I J R, .k6 D E F I J T, .k6 D E F I L M, .k6 D E F I M O, .k6 D E F I O R, .k6 D E F J M O, .k6 D E F J O R, .k6 D E F J O T
]
private def sp33 : List (OrigSpec) := [
  .k6 D E F J R T, .k6 D E F K M O, .k6 D E F K O R, .k6 D E F K O T, .k6 D E F L M R, .k6 D E G I J O, .k6 D E G I J Q, .k6 D E G I J R,
  .k6 D E G I J T, .k6 D E G J K R, .k6 D E G K O R, .k6 D E G K O T, .k6 D E I J Q R, .k6 D E I K M O, .k6 D E I L M R, .k6 D E I L Q R,
  .k6 D E I M O R, .k6 D E I M Q R, .k6 D E I O Q R, .k6 D E I Q R T, .k6 D E J K M O, .k6 D E J K O R, .k6 D E J K O T, .k6 D E J K Q R,
  .k6 D E J K R S, .k6 D E J K R T, .k6 D E J M O R, .k6 D E J Q R T, .k6 D E J R S T, .k6 D E K M O R, .k6 D E K M O T, .k6 D E K M Q R
]
private def sp34 : List (OrigSpec) := [
  .k6 D E K R S T, .k6 D E L M Q R, .k6 D E M Q R T, .k6 D E O Q R T, .k6 D E O R S T, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q,
  .k6 D F G I J R, .k6 D F G I J T, .k6 D F G I K R, .k6 D F G I M O, .k6 D F G I O R, .k6 D F G J O R, .k6 D F G K M O, .k6 D F G K O R,
  .k6 D F G M O R, .k6 D F G M Q R, .k6 D F G O Q R, .k6 D F G O S T, .k6 D F I K M O, .k6 D F I K O R, .k6 D F I K Q R, .k6 D F I K R T,
  .k6 D F I L M Q, .k6 D F I M O R, .k6 D F I M Q R, .k6 D F I O Q R, .k6 D F K M O R, .k6 D F K M O T, .k6 D F K R S T, .k6 D F L M Q R
]
private def sp35 : List (OrigSpec) := [
  .k6 D F O Q R T, .k6 D G I K M O, .k6 D G K Q R T, .k6 D G L M O R, .k6 D G L M Q R, .k6 D G M Q R T, .k6 D I K M O R, .k6 D I K M O T,
  .k6 D J K M O Q, .k6 D J K M O R, .k6 D J K M O T, .k6 D J K M Q R, .k6 D J K O Q R, .k6 D J K O R S, .k6 D J K Q R T, .k6 D J K R S T,
  .k6 D J M Q R T, .k6 D J M R S T, .k6 D J O Q R T, .k6 D J O R S T, .k6 D K L Q R T, .k6 D K M O Q R, .k6 D K M Q R T, .k6 D K O R S T,
  .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J T, .k6 E F G I M O, .k6 E F G J K R, .k6 E F G M Q R, .k6 E F L M Q R
]
private def sp36 : List (OrigSpec) := [
  .k6 E F M O Q R, .k6 E G L M Q R, .k6 E I K M Q R, .k6 E I L R S T, .k6 E J K M O Q, .k6 E K L Q R T, .k6 E K M O Q R, .k6 E K M O Q S,
  .k6 E L O Q R T, .k6 F G I J O R, .k6 F G I J O T, .k6 F G I J Q R, .k6 F G I J R T, .k6 F G I K M O, .k6 F G I K O R, .k6 F G I K O T,
  .k6 F G I K Q R, .k6 F G I M O R, .k6 F G I M Q R, .k6 F G I O Q R, .k6 F G K M O R, .k6 F G K M O T, .k6 F G K M Q R, .k6 F G L M Q R,
  .k6 F G L Q R T, .k6 F G L R S T, .k6 F G M Q R T, .k6 F I K M O R, .k6 F I K R S T, .k6 F I M O S T, .k6 F I M Q R T, .k6 F I O R S T
]
private def sp37 : List (OrigSpec) := [
  .k6 F J O R S T, .k6 F K L Q R T, .k6 F K M Q R T, .k6 G K L Q R T, .k6 G K M O Q S, .k6 I K M O Q R, .k6 I K M O Q S, .k6 I L Q R S T,
  .k6 J K M O Q R, .k6 J K M O Q S, .k6 J K M O Q T, .k6 J K M O R T, .k6 J K M O S T, .k6 J K M Q R T, .k6 J K M Q S T, .k6 J K M R S T,
  .k6 J K O Q R T, .k6 J K O Q S T, .k6 J K O R S T, .k6 J M O Q R T, .k6 K L M R S T, .k6 K L O Q R T, .k6 K L O R S T, .k6 K L Q R S T,
  .k6 K M O Q R T, .k6 K M O Q S T, .k6 K M O R S T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G, .j44 A I B D F G, .j44 A I D E B F
]
private def sp38 : List (OrigSpec) := [
  .j44 A I D F B E, .j44 A J B D E F, .j44 A J B D G I, .j44 A J D E B G, .j35 A J B D F I, .j35 A J B E F I, .j35 A J B E G I, .j35 A J D B E F,
  .j35 A J D B E I, .j35 A J D B F I, .j35 A J D E F I, .j35 A J E B F I, .j35 A J E D F I, .j35 A K J B D F, .j35 A K J B D G, .j35 A K J B D I,
  .j35 A K J B F I, .j35 A K J D E F, .j35 A K J D E I, .j35 A K J D F I, .j35 A K J E F I, .j35 A K J E G I, .j35 A K J F G I, .j44 A L F G D F,
  .j44 A L J K B D, .j44 A L J K F I, .j44 A M B D E F, .j44 A M B D E G, .j44 A M D E B F, .j44 A M D E B G, .j44 A M D F B E, .j44 A M D J E L
]
private def sp39 : List (OrigSpec) := [
  .j44 A M F G B D, .j35 A M J B D F, .j35 A M K B D F, .j35 A M K B D J, .j35 A M K D E J, .j35 A M K D J L, .j44 A O B D F J, .j35 A O B B D J,
  .j35 A O B D F J, .j35 A O B E F J, .j35 A O D B E J, .j35 A O G B D J, .j35 A O J B D F, .j35 A O J B D I, .j35 A O J B D K, .j35 A O J D E K,
  .j35 A O J D F I, .j35 A O J D F K, .j35 A O J E F I, .j35 A O J E F K, .j35 A O J E I K, .j35 A O K B D J, .j35 A O K D E J, .j44 B I D E F G,
  .j44 B I D F E G, .j44 B J D E G I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j44 B K D J E I, .j35 B K J D F I, .j35 B K J D G I
]
private def sp40 : List (OrigSpec) := [
  .j35 B K J E G I, .j35 B K J F G I, .j44 B L F G E J, .j44 B L J K D F, .j44 B M D F E G, .j44 B M D F G I, .j44 B M D I E G, .j44 B M D I F G,
  .j44 B M D I F L, .j44 B M D K E G, .j44 B M D K E I, .j35 B M J E G I, .j35 B M K D I L, .j35 B M K D J L, .j44 B O D E D J, .j35 B O D D J K,
  .j35 B O D E F J, .j35 B O D E I K, .j35 B O D E K M, .j35 B O J D F K, .j35 B O J D G I, .j35 B O J D G K, .j35 B O J D G M, .j35 B O J D I K,
  .j35 B O J D J K, .j35 B O J D K M, .j35 B O J E F J, .j35 B O J F G K, .j35 B O K D I M, .j35 B Q O F G L, .j35 B R D G I J, .j35 B R J D F J
]
private def sp41 : List (OrigSpec) := [
  .j35 B R J D F K, .j35 B R J D I K, .j35 B R J D M O, .j35 B R J E I K, .j35 B R J E I M, .j35 B R J F I K, .j35 B R J F I M, .j35 B R K D I M,
  .j35 B R K D I O, .j35 B R O D I M, .j35 B R O D J K, .j35 B R O D J M, .j35 B R O D K M, .j35 B R O E F J, .j35 B R O E F M, .j35 B R O E I M,
  .j35 D J E E F I, .j35 D J E F G I, .j35 D K F E G I, .j35 D K J E F I, .j35 D K J E G I, .j35 D K J F G I, .j44 D L J K E F, .j44 D L J K E G,
  .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K I K, .j44 D M F G E L, .j44 D M F I E G, .j44 D M F I E L
]
private def sp42 : List (OrigSpec) := [
  .j44 D M F K E G, .j44 D M F K E I, .j44 D M F K E L, .j44 D M F K G L, .j44 D M G I E L, .j44 D M G K E I, .j44 D M G K E L, .j44 D M I K E L,
  .j44 D M I K F G, .j44 D M I K F L, .j44 D M I K G L, .j44 D M J K E F, .j44 D M J K E G, .j44 D M J K E I, .j44 D M J K E L, .j44 D M J K F G,
  .j44 D M J K F I, .j44 D M J K F L, .j44 D M J K G L, .j35 D M F E G I, .j35 D M J E F I, .j35 D M J E G I, .j35 D M J F G I, .j35 D M K E F I,
  .j35 D M K E F J, .j35 D M K E I L, .j35 D M K E J L, .j35 D M K F G I, .j35 D M K F G L, .j35 D M K F I L, .j44 D O F K E G, .j44 D O F M E G
]
private def sp43 : List (OrigSpec) := [
  .j44 D O I L E G, .j44 D O I M E L, .j44 D O J K F G, .j44 D O J L E F, .j44 D O J M E F, .j44 D O J M E G, .j44 D O J M F G, .j44 D O J M G L,
  .j35 D O E F K M, .j35 D O E J K M, .j35 D O F E G I, .j35 D O F E I M, .j35 D O J E F I, .j35 D O J E F J, .j35 D O J E F K, .j35 D O J E G I,
  .j35 D O J E I K, .j35 D O J E I M, .j35 D O J E J M, .j35 D O J E K M, .j35 D O J F G I, .j35 D O J F G M, .j35 D O J F I K, .j35 D O J F I M,
  .j35 D O J F K M, .j35 D O J G I J, .j35 D O J G I M, .j35 D O J G K M, .j35 D O J I K M, .j35 D O J J K M, .j35 D O K E F I, .j35 D O K E I M
]
private def sp44 : List (OrigSpec) := [
  .j35 D O K F I M, .j44 D Q F I E L, .j44 D Q F K E G, .j44 D Q F K E I, .j44 D Q F K E L, .j44 D Q F L E F, .j44 D Q F M E L, .j44 D Q G I E L,
  .j44 D Q G I E M, .j44 D Q G I E O, .j44 D Q G K E L, .j44 D Q G M E L, .j44 D Q I K E L, .j44 D Q I K F G, .j44 D Q I L E G, .j44 D Q I L E O,
  .j44 D Q I M E G, .j44 D Q I M E L, .j44 D Q I M F K, .j44 D Q I O E L, .j44 D Q J K E G, .j44 D Q J K E L, .j44 D Q J M E K, .j44 D Q J M F I,
  .j44 D Q J O F G, .j44 D Q J O F I, .j44 D Q J O F L, .j44 D Q J O K M, .j44 D Q K M E I, .j44 D Q K M E L, .j44 D Q K M I K, .j44 D Q K O E L
]
private def sp45 : List (OrigSpec) := [
  .j44 D Q M O E I, .j44 D Q M O E L, .j35 D Q J E F I, .j35 D Q J E G L, .j35 D Q J F G I, .j35 D Q O E F J, .j44 D R F K G O, .j44 D R F K L O,
  .j44 D R F K M O, .j44 D R F O G I, .j44 D R F O G M, .j44 D R F O I L, .j44 D R I O F G, .j44 D R I O F L, .j44 D R I O G L, .j44 D R J K E Q,
  .j44 D R J K G O, .j44 D R J K I K, .j44 D R J K I M, .j44 D R J M F G, .j44 D R J M F L, .j44 D R J M F O, .j44 D R J M G L, .j44 D R J M G O,
  .j44 D R J O E J, .j44 D R J O F G, .j44 D R J O F L, .j44 D R J O G L, .j44 D R K O F L, .j35 D R F E G J, .j35 D R F E I J, .j35 D R J E F J
]
private def sp46 : List (OrigSpec) := [
  .j35 D R J E F M, .j35 D R J E G I, .j35 D R J E I J, .j35 D R J E I K, .j35 D R J E J K, .j35 D R J E J M, .j35 D R J E L Q, .j35 D R J E M O,
  .j35 D R J F G K, .j35 D R J F G M, .j35 D R J F G O, .j35 D R J F I K, .j35 D R J F I M, .j35 D R J F I O, .j35 D R J F I Q, .j35 D R J F K O,
  .j35 D R J F M O, .j35 D R J G L Q, .j35 D R J G M O, .j35 D R J I K O, .j35 D R J I L O, .j35 D R J I M O, .j35 D R J I M Q, .j35 D R J K M Q,
  .j35 D R K E F J, .j35 D R K E I J, .j35 D R K E I M, .j35 D R K E I O, .j35 D R K E L Q, .j35 D R K F I O, .j35 D R K I L O, .j35 D R O E F J
]
private def sp47 : List (OrigSpec) := [
  .j35 D R O E F K, .j35 D R O E G K, .j35 D R O E I L, .j35 D R O E J K, .j35 D R O E L Q, .j35 D R O F I M, .j35 D R O F I Q, .j35 D R O F K M,
  .j35 D R O F K Q, .j35 D R O F L Q, .j35 D R O F M Q, .j35 D R O I M Q, .j35 D R O J K M, .j35 D R O J K Q, .j35 D R O J M Q, .j44 D S J O L Q,
  .j35 D S J F G I, .j35 D S O F G I, .j35 D S R E G J, .j35 D S R F I Q, .j35 D S R J K Q, .j44 D T J K K R, .j44 D T J O F G, .j35 E K J F G I,
  .j44 E L J K F G, .j44 E M F I G L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M I K F G, .j44 E M I K F L, .j44 E M J K F G
]
private def sp48 : List (OrigSpec) := [
  .j44 E M J K F L, .j44 E M J K G L, .j44 E M J K I L, .j35 E M J F G L, .j35 E M K F G I, .j35 E M K F G L, .j44 E O F M I J, .j44 E O I M F L,
  .j44 E O J K F L, .j44 E O J L F G, .j44 E O J M F G, .j44 E Q F I G O, .j44 E Q F K G L, .j44 E Q F M G L, .j44 E Q F M G O, .j44 E Q I K F L,
  .j44 E Q I L F O, .j44 E Q I M F L, .j44 E Q I M G L, .j44 E Q I O F L, .j44 E Q J K F L, .j44 E Q J K G L, .j44 E Q J O F L, .j44 E Q J O G L,
  .j44 E Q K M F L, .j44 E Q K M G L, .j44 E Q K M I L, .j44 E Q K O I L, .j44 E Q M O F L, .j44 E Q M O G L, .j35 E Q J F G L, .j35 E Q K F G L
]
private def sp49 : List (OrigSpec) := [
  .j35 E Q M F G L, .j35 E Q O F G K, .j35 E Q O F G L, .j44 E R J O F L, .j44 E R J O I L, .j44 E R J O I Q, .j35 E R J F L Q, .j35 E R J G M Q,
  .j35 E R J I M O, .j35 E R J I M Q, .j35 E R K F I M, .j35 E R K F I O, .j35 E R K I M O, .j35 E R O F G L, .j35 E R O F I M, .j35 E R O F L Q,
  .j35 E R O K L Q, .j44 F L J K G I, .j44 F L J K I K, .j44 F M I K G I, .j44 F M I K G L, .j44 F M J K G I, .j44 F M J K G L, .j44 F M J K I L,
  .j35 F M J G I K, .j44 F O I K G L, .j44 F O J K G I, .j44 F O J K G L, .j44 F O J K G M, .j44 F O J K I L, .j44 F O J K I M, .j44 F O J K K M
]
private def sp50 : List (OrigSpec) := [
  .j35 F O J G I J, .j35 F O J G I K, .j35 F O J G I M, .j35 F O J G K M, .j35 F O J G L M, .j35 F O J I K M, .j44 F Q I L G I, .j44 F Q I L G O,
  .j44 F Q I M G L, .j44 F Q I O G L, .j44 F Q J K G I, .j44 F Q J K G L, .j44 F Q J K G O, .j44 F Q J K I M, .j44 F Q J K L M, .j44 F Q J M G I,
  .j44 F Q J M G K, .j44 F Q J M G L, .j44 F Q J M I L, .j44 F Q J O G I, .j44 F Q J O G K, .j44 F Q J O G L, .j44 F Q J O G M, .j44 F Q J O I L,
  .j44 F Q J O I M, .j44 F Q J O K M, .j44 F Q K M G I, .j44 F Q K M G L, .j44 F Q K M I L, .j44 F Q K O G I, .j44 F Q K O G L, .j44 F Q L M G O
]
private def sp51 : List (OrigSpec) := [
  .j44 F Q M O G L, .j44 F Q M O I L, .j35 F Q J G I J, .j35 F Q O G I J, .j35 F Q O G I K, .j44 F R I K G L, .j44 F R I K L O, .j44 F R I M G L,
  .j44 F R I O G I, .j44 F R I O G L, .j44 F R I O L Q, .j44 F R J K G L, .j44 F R J K G O, .j44 F R J K G Q, .j44 F R J K I L, .j44 F R J K I M,
  .j44 F R J K I O, .j44 F R J K I Q, .j44 F R J K K O, .j44 F R J K L Q, .j44 F R J K M Q, .j44 F R J K O Q, .j44 F R J M G I, .j44 F R J M G L,
  .j44 F R J M I L, .j44 F R J O G I, .j44 F R J O G L, .j44 F R J O G M, .j44 F R J O I L, .j44 F R J O I M, .j44 F R J O I Q, .j44 F R J O L Q
]
private def sp52 : List (OrigSpec) := [
  .j44 F R K O G I, .j44 F R K O G L, .j44 F R K O I L, .j44 F R K O I Q, .j44 F R K O L Q, .j35 F R J G I J, .j35 F R J G I K, .j35 F R J G I M,
  .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G K O, .j35 F R J G K Q, .j35 F R J G L M, .j35 F R J G L Q, .j35 F R J G M O, .j35 F R J G M Q,
  .j35 F R J G O Q, .j35 F R J I K M, .j35 F R J I K O, .j35 F R J I K Q, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I M Q, .j35 F R J I O Q,
  .j35 F R J K M O, .j35 F R J K M Q, .j35 F R J K O Q, .j35 F R J L M Q, .j35 F R J M O Q, .j35 F R O G I J, .j44 F S J K G I, .j44 F S J R G L
]
private def sp53 : List (OrigSpec) := [
  .j44 F S K O I Q, .j44 F S K R G L, .j44 F S K R I Q, .j44 F S M R I L, .j44 F S M R I Q, .j35 F S J G I Q, .j35 F S R G I J, .j35 F S R G I M,
  .j35 F S R G I Q, .j44 F T I O K R, .j44 F T J M M O, .j44 F T J O G I, .j44 F T J O G J, .j44 F T J O I J, .j44 F T J O I K, .j44 F T J O I O,
  .j44 F T J O K R, .j44 F T J O M Q, .j44 F T J R I J, .j35 F T J G I J, .j35 F T J G Q R, .j35 F T J I K O, .j35 F T J I K R, .j35 F T J I R S,
  .j35 F T J K M O, .j35 F T J K Q R, .j35 F T J K R S, .j35 F T J L Q R, .j35 F T J M Q R, .j35 F T J O Q R, .j35 F T J O R S, .j44 G M J K K L
]
private def sp54 : List (OrigSpec) := [
  .j44 G O L M I J, .j44 G Q I K L O, .j44 G Q I L K L, .j44 G Q I M L O, .j44 G Q J K L O, .j44 G R I K L O, .j44 G R I K L Q, .j44 G R I K M O,
  .j44 G R I K M Q, .j44 G R I K O Q, .j44 G R I O L Q, .j44 G R I O M Q, .j44 G R J K L Q, .j44 G R J K M O, .j44 G R J K M Q, .j44 G R J K O Q,
  .j44 G R J O L Q, .j44 G R J O M Q, .j44 G R K O L Q, .j44 G R L M O Q, .j35 G R J L O Q, .j44 G S I O M Q, .j44 G S I R M Q, .j44 G S J R M Q,
  .j44 G S K O L Q, .j44 G S K Q I K, .j44 G S K R L Q, .j44 G S K R M Q, .j44 G S L Q I M, .j44 G S M R L Q, .j44 G T I O Q S, .j44 G T K O Q S
]
private def sp55 : List (OrigSpec) := [
  .j44 G T M O Q R, .j44 G T M O R S, .j44 I O J K K M, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q J O K M, .j44 I R J K L M,
  .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J O K M, .j44 I R J O K Q, .j44 I R J O L Q,
  .j44 I R J O M Q, .j44 I R K M L Q, .j44 I R K M M Q, .j44 I R K O L Q, .j44 I R K O M Q, .j44 I R M O L Q, .j35 I R J K M O, .j35 I R J K M Q,
  .j35 I R J K O Q, .j35 I R J L M Q, .j35 I R J L O Q, .j35 I R J M O Q, .j35 I R K L O Q, .j35 I R K M O Q, .j44 I S J R L M, .j44 I S J R L Q
]
private def sp56 : List (OrigSpec) := [
  .j44 I S J R M O, .j44 I S J R M Q, .j44 I S K O L Q, .j44 I S K Q L O, .j44 I S K Q M O, .j44 I S K R L Q, .j44 I S K R M Q, .j44 I S M O L Q,
  .j44 I S M O L R, .j44 I S M Q L Q, .j44 I S M R L Q, .j44 I S O R L Q, .j44 I T J K M O, .j44 I T J K Q R, .j44 I T J K R S, .j44 I T J O L Q,
  .j44 I T J O M O, .j44 I T J O M R, .j44 I T J O O Q, .j44 I T J O Q R, .j44 I T J O Q S, .j44 I T J O R S, .j44 I T J R K O, .j44 I T J R L S,
  .j44 I T J R O Q, .j44 I T J R Q S, .j44 I T J S M O, .j44 I T M O L Q, .j44 I T M O Q R, .j44 I T M O Q S, .j44 I T M O R S, .j44 I T M R Q S
]
private def sp57 : List (OrigSpec) := [
  .j44 I T O R L S, .j44 I T O R Q S, .j44 I T Q R R S, .j44 I T Q S M O, .j35 I T J K M O, .j35 I T J K Q R, .j35 I T J K R S, .j35 I T J L Q R,
  .j35 I T J L R S, .j35 I T J M O S, .j35 I T J M Q R, .j35 I T J M R S, .j35 I T J O Q R, .j35 I T J O Q S, .j35 I T J O R S, .j35 J R K K M O,
  .j35 J R K L O Q, .j35 J R K M O Q, .j35 J R M K M O, .j35 J R M K M Q, .j35 J R O K M O, .j35 J R O K M Q, .j35 J R Q K M Q, .j35 J S R K M O,
  .j35 J S R K M Q, .j35 J S R K O Q, .j35 J T K K R S, .j35 J T K M R S, .j35 J T K O R S, .j35 J T M O R S, .j35 J T O K M O, .j35 J T O K M Q
]
private def sp58 : List (OrigSpec) := [
  .j35 J T O K M R, .j35 J T O K Q R, .j35 J T O K R S, .j35 J T O L R S, .j35 J T O M Q R, .j35 J T O M Q S, .j35 J T O M R S, .j35 J T O O Q S,
  .j35 J T O Q R S, .j35 J T Q O R S, .j35 J T R K M O, .j35 J T R K M Q, .j35 J T R K O S, .j35 J T R K Q S, .j35 J T R K R S, .j35 J T R L O Q,
  .j35 J T R M Q S, .j35 J T R M R S, .j35 J T R O Q S, .j35 J T R O R S, .j35 K R M L O Q, .j35 K R Q L M Q, .j35 K R Q M O Q, .j44 K S M R L Q,
  .j44 K S O R M Q, .j35 K S R L M Q, .j35 K S R L O Q, .j35 K S R M O Q, .j35 K S R M O R, .j44 K T M R L S, .j44 K T O R Q S, .j44 K T Q R L S
]
private def sp59 : List (OrigSpec) := [
  .j44 K T Q R R S, .j35 K T O L Q R, .j35 K T O M O Q, .j35 K T O M Q R, .j35 K T O M R S, .j35 K T R L Q R, .j35 K T R L Q S, .j35 K T R M O Q,
  .j35 K T R M O S, .j35 K T R M Q R, .j35 K T R M Q S, .j35 K T R M R S, .j35 K T R O Q S, .j35 K T R O R S, .j44 L S M R O Q, .j44 L T M O Q R,
  .j44 L T M O Q S, .j44 L T M O R S, .j44 L T O R Q S, .j44 L T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55))) (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P M O S,P O S T,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D T L,k E B S,k A A F,k F O K,k D J D,k D S I,k E E T,k I F B,k I F D,k E E B,k F M L,k J E G,k F G G,k I O T,k B S R,k D D E,k E O A,k E J G,k G F O,k B R B]), ([P F J T,N F I M,P Q R T,P A D F,P E L Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D T L,k E B S,k E G B,k A A F,k A A I,k A T Q,k D J D,k E M S,k F Q B,k F Q F,k A A E,k A T O,k E J G,k B O B,k E E T,k D D E,k D D F,k D D I,k D D K,k E I Q,k I F D,k A R M,k E O A,k F R K,k E O F,k F M I,k F O L,k E R G,k B D E,k I I J,k I A F,k E E L,k E F M,k D B B,k J E E,k A G B,k A Q F,k F E T]),
  ([N F I M,P A D F,P Q R T,N D E L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D T L,k E B S,k A A F,k B R B,k D D A,k D D B,k A A I,k E M S,k A A R,k J K B,k F L F,k F Q F,k A A E,k I O T,k B O B,k E E T,k E I Q,k J E I,k D G I,k D J A,k F R J,k E J B,k D D E,k I F D,k I G F,k E R G,k E F M,k I A F,k I Q J,k D B B,k D D M,k A G K]), ([N B D F,P A D F,P Q R T,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A T,k E B S,k E G B,k E G D,k A A F,k A A I,k A T Q,k E M S,k B Q G,k F Q B,k F Q F,k A A E,k A T O,k D D E,k B Q F,k B O B,k E E T,k D D K,k E I Q,k I F D,k E O F,k B J F,k F O J,k F O L,k A S Q,k E I L,k D G L,k I I I,k I I J,k F O S,k E E L,k E F M,k J I R,k J J O,k E L Q,k E S A,k I K T,k F R T,k D D J]),
  ([N F L Q,N D F L,P D E F,P E L Q],[k G L B,k A O B]), ([P F G L,N K M Q,P A E F,P A D F,N F J T,P Q R T,N F K Q,P F L Q],[k A A J,k A A L,k A A O,k A S F,k I Q J,k A A I,k I Q A,k A A E,k D R G,k E F M,k I I J,k E O F,k E Q S,k G K S,k I B K,k D B I]),
  ([P F K M,P D E I,N F K Q,N I M O,P Q R T,P A D F,N F J T],[k A A J,k A A L,k A A O,k A A I,k E O F,k I Q F,k A A E,k G K T,k J D K,k D S A]), ([P J K M,P B D F,P A B D,P Q R T,N F K Q,P A D F,N I M Q,N E F L,P F L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A B A,k B F D,k D T L,k A D O,k A A I,k D A L,k D J D,k I E R,k B F B,k E J B,k A B I,k A A E,k A B R,k E J E,k E J G,k D I Q,k E I F,k E O I,k I G B,k F O L,k E D G,k J K G,k A M E,k A O F,k D B I,k D B M,k G F A,k D Q A,k I F S,k J K I,k D J F,k I I I,k F R L,k D Q F,k E S A,k J D K]),
  ([P A D F,N D E L,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J K D,k B F D,k D T L,k E B S,k A A F,k A E B,k B R B,k D D A,k D D B,k A A I,k D G K,k D J D,k I E R,k A R L,k J K E,k B F B,k E M S,k A E A,k F L F,k F Q F,k A A E,k A D O,k A D R,k A E F,k A E I,k E J B,k E J E,k E J G,k B B D,k B O B,k E E T,k A F B,k J K F,k D I Q,k D I L,k E I Q,k I F T,k F M I,k F M M,k B E G,k E E S,k I Q G,k J K J,k E A L,k I F B,k I F D,k J I T,k D Q A,k E E B,k A M E,k I Q B,k I F M,k D B I,k E J R,k F O Q,k G F A,k E D J]), ([P F I M,N E G L,N F G L,N J K M,P E G I,P D E J,P K O T,P A B D,P J K T,P I M O,P D F I],[k A A A,k A A B,k A A G,k A A M,k G G Q,k E B T,k A R L,k D M S,k I F M,k E K B,k E O L,k F F D,k G A J,k I A O,k B S A,k D E T,k F R E]),
  ([P D J K,N A D E,N I M Q,P F L Q,P I M O,P D E I,P Q R T,N F G L,P E F I,P A D J,P K O T,P A B D,P J K T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A B S,k E O L,k E K B,k D T L,k E B S,k A A I,k E A Q,k G A I,k E Q F,k D E T,k G K O,k F D B,k I B R,k B S M]), ([N D J K,N J K M,P F L M,N G M Q,P D E K,P D F G],[k A A A,k A A G,k A A J,k A I A,k G G O,k E B T,k I A Q,k D L J,k D B E,k F D B]),
  ([P A D J,P I M O,P F L Q,N I M Q,P D J K,P Q R T,N F G L,P K O T,P A B D,P J K T,P D E J,P F G M,N J K M],[k A A A,k A A G,k A A M,k E O L,k E K B,k D T M,k E B T,k I F M,k G A K,k D G I,k D M I,k B S F,k G A I,k D E T,k I A O,k E M O,k F Q O,k J K M]), ([P K M Q,P F L Q,P A B D,P D F I,N I M Q,N F G L,P Q R T,P D E K,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D T L,k E B S,k A A F,k A A I,k G E R,k D T D,k F Q F,k A A E,k E B J,k E I F,k F K D,k F O L,k J I T,k G I J,k B D I,k D Q A,k E E B,k B D F,k E E L,k J K O,k J B L,k E K B,k G A K,k B S F,k D G A,k J K Q,k F R G,k D G I,k I F M,k J K L,k F F D,k I A R]),
  ([P D J K,P F L Q,N F G L,P Q R T,N I J O,N I M Q,N E J K,P G L Q,P K Q R,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F J M,k E B S,k A A I,k E O I,k E T J,k F J I,k D A L,k D M S,k I D A,k I D B,k I G I,k A A E,k A B R,k D B E,k E E L,k B S R,k F D B,k J D K,k D E T,k F G J,k F R E,k D Q A,k B S A,k G A J]), ([P F L Q,P D F G,P Q R T,P D E K,P A B D,N F G L,P K Q R,P D F I,N F J T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I Q J,k B F D,k E B S,k E G B,k A I M,k A R K,k A A F,k A A I,k D T F,k B F B,k F G D,k F G G,k G E R,k E J J,k F Q B,k A A E,k B B D,k J E B,k B O B,k D D S,k E I Q,k F I S,k J E I,k J K R,k B E I,k E A L,k F F A,k J K S,k D E J,k G F B,k B B J,k E D G,k E E L,k J E A,k J B T,k E K I,k G J T,k G K K,k I D F,k G L L,k D B E,k D T K,k F D B,k I S Q,k D L J,k G K B])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N F G L,P K Q R,P Q R T,N F J T,N D E L],[k A A A,k A A B,k A A G,k A A J,k A A O,k J K K,k E B S,k A R J,k B R B,k D D B,k A A I,k B S R,k I O T,k B S S,k A A E,k G E R,k A I D,k A Q I,k D B S,k J K T,k A S G,k A T G,k E B O,k A R Q,k E A K,k J E E,k A Q F,k B B S,k F E T,k D F T,k G A E]), ([P B D J,P K Q R,P Q R T,N F J T,N D E L],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I Q G,k J K K,k J L A,k A A F,k A D S,k B R B,k D D A,k A A I,k B T A,k A B E,k F L F,k F Q F,k A A E,k A B K,k B O B,k E E T,k E I Q,k I F D,k E R G,k F O L,k I A F,k D B B,k A G K,k B T B,k I Q J,k E F M,k I G J,k I I J,k J F R,k G K F,k E K I]),
  ([P K Q R,N F J T,P Q R T,N D E L],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L A,k J L B,k A A F,k A A I,k D E J,k F Q F,k A A E,k F J M,k E E T,k I G J,k I F D,k E F M,k F J I,k J J O]), ([P F G L,P G L Q,P Q R T,P J M O,N F J T,N J O Q,N E J Q],[k A A B,k A A G,k A A J,k A A M,k A A O,k I I B,k I D M,k A A F,k A A I,k D M S,k B A G,k D B B,k F O T,k A A E,k F D L,k B O E,k I G R,k E I Q,k J G A]),
  ([N F J T,N D E L,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J K K,k J L D,k B F D,k E B S,k E G E,k A A F,k B R B,k D D A,k A A I,k A T Q,k I E R,k B F B,k I O T,k B L Q,k B M Q,k F L F,k I Q L,k A A E,k A T O,k B B D,k J E K,k E A R,k B O B,k I I T,k E B I,k E E S,k E F M,k E I A,k B S T,k B J E,k E I Q,k E G R,k B G K,k I J A,k B M J,k I Q K,k J E I,k B G E,k D G T,k D J L,k B M K,k B A J,k G L S,k G A G,k B E J,k G K F,k A K A,k F F J,k F J S,k F J B,k J L E,k B S R,k F G D,k F G J,k F G M,k B D E,k D F R,k E E L,k G A K,k J B T,k E K I]), ([P B D J,P G L Q,P D F G,P Q R T,P D E K,P D F K,P A B D,P D F I,P J K T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E K B,k B F D,k E B S,k E G B,k A A F,k A A I,k G F B,k B F B,k F G B,k F G D,k F G E,k F G G,k F Q B,k F Q F,k A A E,k B O B,k E B J,k E G M,k E G R,k E I Q,k E K D,k E K J,k J E I,k G I D,k G O A,k E E B,k B B S,k B D F,k E E L,k J E E,k J K O,k J B T,k E B O,k F O L,k E K I,k E D G,k G J T,k G K K,k J E A,k I D F,k I D G,k D E F,k D B E,k D B I,k E J O,k F D B,k G L Q,k D L J,k D R G,k G K B,k I S Q]),
  ([P G L Q,N F G L,P Q R T,P A B D,P D F I,P D E K,P D F G,P D F K,P J K T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L G,k B F D,k D I I,k E B S,k E G B,k A I M,k A R K,k A A F,k A A I,k D E J,k B F B,k A E L,k F G D,k F G G,k G A K,k G E R,k F Q B,k A A E,k B B D,k A F F,k B O B,k D F R,k E I Q,k F G M,k J E I,k D E I,k A K A,k F J B,k B E G,k E E S,k F J M,k I G I,k B B S,k J E E,k D G O,k J K R,k E A L,k F F A,k J K S]), ([N F G L,N D E L,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J K K,k J L F,k E B S,k A R J,k A R K,k B R B,k D D B,k A A I,k A T Q,k B S R,k B A B,k B S S,k A A E,k A T O,k F G G,k G E R,k B S T,k A I D,k A Q I,k D B S,k J L I,k B B R,k D F T,k D T F,k E E L,k G A E,k J E E,k F E T,k A Q F]),
  ([P L Q R,N D E L,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J K K,k J L J,k E G D,k A A F,k D D B,k A A I,k F M F,k F L B,k F M R,k J I R,k J J O,k B Q G,k F Q F,k A O L,k D B S,k B S T,k B Q F,k E E T,k A O M,k F F M,k F I L,k I F D,k I B B,k I A J,k B J F,k F O J,k D B B,k E I L,k A G K,k F D T,k F O S,k B T B,k I L A]), ([N D E L,P Q R T],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J K K,k J L J,k J L K,k A A F,k D D A,k A A I,k A T Q,k D M S,k F L F,k F Q F,k A A E,k A T O,k B O B,k E E T,k E F M,k B S T,k E I Q,k I F D,k B J F,k F O L,k B J E,k I I J,k G J F,k G K F,k F F T,k F J S,k I D S,k I I B,k D B B,k F D L,k F D O,k I G R,k J G A]),
  ([N L Q R,P F G L,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k E G B,k A A F,k A A I,k A T Q,k D J D,k D M S,k F Q B,k F Q F,k A A E,k A T O,k B O B,k D K T,k E B J,k E E T,k D S R,k E F M,k A S A,k E I Q,k A I L,k A S B,k I F D,k F F S,k F M I,k B J F,k F O L,k I D Q,k B J E,k G M L,k I I J,k D B B,k F D L,k F D R,k I G R,k B T L,k F B O,k F J Q,k J G A,k A F K,k A K M,k A L F,k E Q Q,k B S L,k B T D,k A K K,k I F T,k I I B,k B E G,k E M B,k E Q A,k E E S,k G D G,k G K F,k B R R,k D D K,k G L A,k E J G,k I Q G]), ([N I J T,P A E G,N A J K,N K M Q,P L Q R,P Q R T],[k A A B,k A A G,k A A L,k A A M,k J E E,k A A F,k I E R,k J J O,k D O Q,k J E A,k F S B,k E D G]),
  ([N A B D,N K O R,P L Q R,P E G K,N A J K,N K M Q,P Q R T,N G L Q,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k D A T,k D A S,k E B S,k A A Q,k B Q S,k B Q T,k I E R,k A K Q,k J I R,k G F E,k G F F,k B T T,k B S B,k J L O,k E R B,k A O E,k D O Q,k F B F,k I T T]), ([P I J T,N D J M,P I Q R,N K O R,P L Q R,N D J O,P D E F,N F J O,N K M Q,P M O T,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k E G G,k B F D,k D K D,k D T L,k E B S,k B M G,k A T Q,k D J D,k A K Q,k B F B,k E J M,k F D G,k I O T,k B M F,k A T O,k D E F,k E J G,k F J E,k D D K,k E D G,k F I L,k F L O,k D O A,k I T T,k F D T,k D M F,k I K T,k G F J,k D D J]),
  ([P D F K,P I Q R,N K O R,N D J O,P D E F,N D F I,N K M Q,N A J K,P A B D],[k A A L,k F R L,k G K F,k D D J,k D O A,k I K T,k G J M]), ([P F G L,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L M,k E G B,k E G D,k A A F,k A A I,k D J D,k D M S,k I E R,k F M F,k F K A,k F M R,k F Q E,k J J O,k B Q G,k F Q B,k F Q F,k B B R,k A I G,k A S A,k B Q F,k B O B,k E E T,k E E L,k F F M,k A R R,k F M B,k E I Q,k I F D,k I B B,k B D S,k B J F,k E S A,k F J I,k F O J,k F O L,k J F M,k D B B,k E E O,k B T D,k D E J,k E I L,k D Q J,k F D O,k E O S,k F O S,k J L Q,k E K I,k J L R,k J E A,k J E E,k D T R,k G E T,k D M F,k G F J,k J L S,k D D K,k D J F,k E J G,k I Q F])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N D F K,P M O T,P A B D,N K M Q],[k A A B,k A A L,k A A M,k D J F,k A T Q,k D J D,k I Q F,k A T O,k E J G,k D D K]), ([P M O T,P A B D,N F G L,N K M Q],[k A A A,k A A B,k A A G,k A A L,k J M A,k E G G,k E B S,k E S A,k F J I,k F R L,k D D E,k F G G,k G F B,k J E A,k E D G]),
  ([P D F K,P A B D,P Q R T,P G L Q,P J K M,P D K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L T,k E B S,k A A F,k A A I,k A L K,k E K Q,k A R J,k F K B,k A A E,k A J M,k A E G,k B O E,k F I Q,k D D E,k D D G,k E I Q,k I I T,k G E R,k F K D,k E G R,k F F A,k J M B,k B L L,k A Q J,k J J O,k A Q I,k E B O,k A I I,k J L I,k B A B,k B K D,k J K T,k D S E]), ([P A B D,N K M Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L T,k E G G,k A A F,k A A I,k B L S,k A T Q,k D J D,k J M B,k A A E,k A T O,k J J O,k E I I,k D S R,k D T F,k G M L,k J M D,k D D K,k D J I,k E J G,k B A I,k I Q K,k E J I,k G L D]),
  ([N J O T,P J K Q,P F G K,N F J M,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A O,k J F R,k E G B,k A A F,k A A I,k F Q B,k A A E,k B O B,k E E S,k E I Q,k I G Q,k J G A]), ([P L Q R,P E G K,P D E G,N K O R,P G L Q,P Q R T],[k A A A,k A A B,k I R S,k E G D,k F E J,k J I R]),
  ([P J O T,N K M Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L T,k J M E,k E G G,k B F D,k E B S,k A A F,k A A I,k D M S,k I E R,k A A Q,k B Q R,k B Q S,k B J F,k B F B,k F L I,k B Q G,k A A E,k F D B,k F D O,k B B D,k B Q F,k E I I,k A M F,k B T E,k D L G,k D L B,k F O J,k A M E,k F Q R,k I F T,k E I L,k B S A,k E T J,k B E J,k D Q J,k F O S,k A K L,k E E S,k J M G,k A K K,k D S R,k B R R,k G M B,k G M L,k F B K,k F A D,k G D G,k F B Q,k F B S,k I G T,k I T M,k I T Q,k E E L,k G L K,k I K M,k J D K,k G K R,k I F S,k D Q A,k G A Q,k E D G,k E T D,k F I A,k F Q K,k D M A]), ([N K M Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L T,k J M E,k J M I,k E G G,k B F D,k E B S,k A A F,k A A I,k D M S,k I E R,k B Q R,k B J F,k J F M,k B F B,k A A E,k F D B,k B J E,k J J O,k B B D,k B T E,k F D L,k D S R,k D L B,k F Q R,k J M F,k E T J,k G M B]),
  ([N A B D,P E L Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L T,k J M J,k E B S,k E G B,k A A F,k B Q R,k A A I,k D M S,k F D B,k F Q B,k F Q F,k A A E,k B T E,k B O B,k D S I,k F Q R,k E I Q,k F O L,k J I T,k J J G,k G G M,k I F B,k E T L,k E T Q,k E E B,k E A Q,k I T J,k I F M,k F D A,k G L R,k D M I,k G D K,k F Q K]), ([N L Q R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L M,k J M J,k E G B,k A A F,k A A I,k D G K,k A R J,k D T F,k F Q B,k F Q F,k A A E,k B O B,k D K T,k D S I,k D S R,k E I Q,k A I L,k J M K,k B M K,k F K D,k F M S,k F O L,k B M J,k A I J,k G F S,k G G M,k F J M,k I G I,k E E L,k J B L,k E K B,k A E F,k D D E,k D D G,k J L I]),
  ([P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L T,k J M E,k J M L,k E B S,k E G B,k E G D,k A A F,k A A I,k D G K,k A R J,k F K A,k F Q E,k J J O,k F Q B,k F Q F,k A I G,k B O B,k D S I,k E I Q,k F M S,k F O L,k G F S,k G G M,k I F B,k E E B,k J B K,k E K B,k A E F,k G A K,k D D E,k D D G,k D F T,k J L I]), ([P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J L L,k J L T,k J M J,k J M L,k J M M,k E B S,k E G B,k E G D,k A A F,k A A I,k D M S,k B Q R,k F M T,k F Q E,k J J B,k F Q B,k F Q F,k F D B,k B O B,k D S I,k B T E,k D L B,k D L G,k E I Q,k F Q R,k A R R,k F O L,k I R K,k G G M,k E T Q]),
  ([N O Q S,P I M Q,N A B D,P A E G,N G I M,N J K Q,N L O Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k J M O,k D S O,k E D B,k A A F,k B Q R,k B R B,k I G L,k B Q Q,k B O B,k E I J,k F D B,k E I Q,k I T B,k A D A,k D M G,k G I R,k F Q K,k E T I]), ([P D F G,N E L Q,P B D J,N K R T,N A B D,N L O Q,N E G L,P D J K,P I L Q,N J R S,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E B S,k E G E,k A A F,k B Q R,k E T J,k F O E,k E S I,k F G D,k F G F,k B L Q,k B O B,k F D B,k A T R,k E A L,k I F B,k B R J,k I T O,k J A O,k E T M,k E I Q,k A M B,k D A F,k D S T,k E A T,k D O E,k A D E,k J J I,k D S M,k E B B,k E E E,k E T R,k J M Q,k F S O,k J J K,k B J Q,k E A Q,k G M I,k E O K,k E Q D,k J I M]),
  ([P O Q S,P A D J,P D J K,P B D J,N K R T,N E L Q,P I L Q,N J R S,P L Q R,P B D G,P D E L,N K R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k E B S,k E G E,k A A F,k E O I,k J I J,k B L Q,k I F B,k D S I,k E O M,k G G A,k E A T,k E S T,k E T A,k I T O,k J A O,k D S T,k J J K,k E A Q,k A L A,k E O K,k E Q D,k J I M]), ([N E L Q,P L Q R,P D J K,N A B D,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k B F D,k E B S,k E G E,k A R J,k A R K,k A A F,k B Q R,k B R B,k D A L,k D M S,k B Q Q,k B F B,k B L Q,k F D B,k B B D,k A M F,k B T E,k D L F,k D L G,k D L B,k A M E,k D O B,k F Q R,k A R R,k E T J,k E T M,k I R K,k E A L,k I F B,k I G I,k I G M,k I R A,k A L D,k E T O,k E T Q,k B B S,k E I Q,k A R B,k E T T,k J M R,k A I R,k B S R,k A I Q,k A J D,k A B R,k B R K,k B R M,k J M S,k D S O,k D T B,k E I J,k J J I,k I T B,k E E E,k G I R,k E T I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N O Q S,N J K Q,N A B D,P A E F,P E L O,N G I M,P K M Q,N K R T,N L O Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k J M O,k E I T,k A A F,k B R B,k B Q Q,k J J I,k B O B,k E I J,k E E E,k E I Q,k I T B,k I G L,k G I R,k D M G,k E T I,k F Q K]), ([P J K O,P D O R,P D J K,P B D J],[k A A G,k A A L,k A A M,k A A O,k E T K,k G B O,k A A F,k E T J,k F A I,k E A M,k E I L,k B M B]),
  ([P I J R,P D F I,N F G L],[k A A A,k A A B,k A A G,k D T L,k E B S,k E M T,k F G F,k B S R]), ([P L Q R,N F G L,N A B D,P D J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M T,k B F D,k E B S,k E G E,k A R K,k A A F,k B Q R,k B R B,k D M S,k B F B,k B L Q,k F D B,k G R D,k G S K,k G T A,k B B D,k A M F,k B T E,k D L F,k D L G,k D L B,k D O B,k F Q R,k A R R,k A E Q,k E T J,k E T M,k E T T,k J O B,k I R K,k F A G,k E A L,k I F B,k I G M,k I R A,k E A Q,k E A S,k E T Q,k A R A,k A R D,k B M S,k J O A,k E I L,k J I J,k J J K,k E E B,k E I S,k I F M,k G F O,k J O D,k J A R,k D M I,k G L R,k F Q K,k E T G]),
  ([N J K O,P D I M,P I M O,P A E F,N A B D,N I M Q,N K R T,P F G M],[k A A A,k A A M,k A A O,k E G I,k I F K,k I F M,k J J L,k D M I,k E F R,k F Q K,k E T G]), ([N I M Q,P I M O,P D J K,P A E F,N A B D,N K R T,N G I Q,P E L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B D F,k E G K,k D T L,k E B S,k B R B,k D M S,k A L D,k E Q J,k G L R,k F Q R,k D L J,k E T J,k G E I,k J O F,k B J L,k E A L,k I F B,k E T K,k G D F,k J O B,k J J J,k E E E,k A L J,k E E G,k J I F,k E M I,k A B M,k F T G,k F R B,k I K L,k D M I]),
  ([N K R T,P O Q S,P D J K,N L M Q,N I J R,P A E F,N A B D,P E L Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J M O,k E G K,k E B S,k A A F,k D M S,k B O A,k E I R,k A L D,k F Q R,k J I J,k E T J,k E T T,k G E I,k B J L,k I F B,k B M J,k E E B,k E T M,k I G I,k J O G,k J A R,k E I S,k J J K,k E A Q,k E T K,k J O B,k B M B,k A L J,k E I L,k I T Q,k E M I,k I F Q,k F T G]), ([P I M R,P D I M,P B J K,P A E F,N A B D,N I M Q,N J K R],[k A A A,k A A M,k A A O,k D T O,k E G J,k I J O,k D M I,k F Q K,k F R B,k G E E,k A B L,k E M G]),
  ([P E F I,N G I O,P D I M,P D I O,P K O Q,P K R S,P B J K,N D K M,P A E F,N A B D],[k A A A,k A A B,k A A J,k A A L,k A A O,k B R S,k F Q K,k D T L,k B Q R,k A A I,k F R B,k G I E,k F A F,k A B L,k G K M,k E M F,k E M G,k G D K,k G E F,k E A F,k E A J,k F Q I]), ([N J K R,P A E F,N A B D,P D J K,P E L Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k E G J,k I T J,k B R B,k A A I,k D M S,k B Q Q,k J I Q,k G L R,k I T K,k F Q R,k B K B,k G L T,k A E Q,k E T J,k I G I,k A E O,k F A G,k E A L,k E A M,k I F B,k E E L,k J O J,k A L M,k F A E,k I J R,k E E G,k G K R,k J J A,k E T L,k E A Q,k I F I,k A L L,k J O K,k D M I,k D M K,k G K Q,k G S L,k E E D,k E E K,k F Q I]),
  ([N F G L,P D J K,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J O E,k E B S,k A A F,k B Q R,k B R B,k A A I,k D M S,k B Q Q,k D S S,k F D B,k B O O,k B T E,k B O Q,k F Q R,k A R D,k B O B,k E T J,k A Q S,k E I Q,k E A L,k E A M,k I F B,k J O L,k B M J,k E T O,k E T Q,k E T M,k I G I,k J O A,k J I J,k J O I,k E E B,k J O D,k J O G,k G F O,k I G L]), ([P I L O,P M O Q,P D J K,P B D J,N G L O,P L O R],[k A A A,k A A J,k A A L,k I T F,k A A I,k E T O,k J I D,k J I J,k E T M,k E F I,k I T A]),
  ([N K R S,N I J R,P D E O,N D I L,N G L Q,P B D J,P M Q S,P D J K,P L O Q],[k A A A,k A A B,k A A L,k A A M,k A A O,k E G J,k E G B,k E T J,k A L D,k E T Q,k J I I,k E A L,k E T T,k J J I,k D T B,k E F Q,k G L O,k J A O]), ([P A E F,P D J K,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J O M,k D T L,k E B S,k A A F,k B Q S,k B Q T,k B R E,k A A I,k A T Q,k D M S,k I E R,k E Q J,k A T O,k F Q R,k E D O,k A S A,k A E Q,k E T J,k A R R,k A E O,k I F D,k I F E,k B E L,k D Q K,k E E T,k E F A,k A O G,k F A A,k F B T,k J I D,k B O T,k F Q I,k F E E,k G I G,k E T M,k E F K,k J A G,k I G J,k J O O,k E F E,k D M E,k D R M,k F Q K,k F R B,k G B K,k G I Q,k J O Q,k D R F,k E M A,k I J K,k I R O,k D L L]),
  ([P K R S,P D J K,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J O M,k J O R,k B F D,k E B S,k A A F,k B Q R,k B Q S,k B Q T,k A A I,k I E R,k F J O,k B Q Q,k J I Q,k E G L,k F D B,k E D O,k I K B,k B K B,k A D A,k B T G,k B T Q,k I G I,k I G J,k I S T,k I J L,k E F M,k E I Q,k D A B,k D A Q,k I T G,k A D J,k G L M,k F Q S,k A E Q,k E T J,k F A G,k E A L,k I F D,k F A E,k B E L,k E E T,k E F A,k G I G,k F B T,k F Q I,k G B L,k E F K,k G I T,k G S M,k J E Q,k D R M]), ([P B D J,P F G O,N I J R,P D J K,N K R S,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G J,k A A F,k A A I,k E T J,k I E R,k E T Q,k E A L,k I F D,k E D O,k E E T,k E F A,k J I D,k J I J,k B O T,k E T M,k J A G,k I G K,k E F E,k E F T,k J J I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D J K,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J O M,k J O R,k J O S,k D T L,k E B S,k A A F,k A A Q,k B Q R,k B Q S,k A T Q,k D G K,k I E R,k B Q Q,k F D B,k A T O,k E D O,k A D A,k B R T,k B T F,k B T L,k B T R,k F A O,k F E E,k J O T,k A B F,k A E F,k F Q S,k G A I,k B S L,k B R I,k D A M,k B T J,k F I F,k I F E,k I I K,k E I Q,k F B J]), ([N J R S,P K O R,P M Q R,P D E L,P D E F,P B D F,P K M Q,P F G L,N E G L,N L M Q,N I J R],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D Q L,k A A F,k A A I,k D J D,k I E R,k I F D,k E D O,k B J F,k F O F,k J F B,k J F F,k J A M,k F O S,k D S I,k E I J,k E S L,k E I S,k B O K,k E I L,k J F G,k D Q O,k I I B,k I I M,k J G S,k E S R,k E S O,k G F S,k I M F]),
  ([P M O R,N I J R,P F G L,N K R S,P D E G,N D J M,P B D F,P D E L,P K M Q,P M Q R,P D E F,N L M Q,N E G L],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B M K,k J A E,k D Q L,k A A F,k A A I,k D A L,k I E R,k B M B,k I F A,k I F D,k J Q B,k F B I,k F O F,k F O J,k E R O,k B S L,k G A M,k D S I,k I M F,k E M E,k G F O,k G F S,k I M B,k I M D,k G D Q,k E E B,k B I G,k I M R,k G I B,k D Q S,k D O S,k D Q D,k J D Q,k I L F]), ([P O R S,P K M Q,P D E L,P B D F,P E L M,P M Q R,P F G L,P G L R,P D E F,P J K O,P J O R],[k A A B,k A A M,k A A O,k D J D,k F B S,k F O S,k J G T,k I K R,k E S O,k G B T,k I M G,k G F S]),
  ([P K M Q,P F G L,N E G L,N L M Q,P B E I,N K R S,P D E G,P B D F,P D E L,P M Q R,P D E F,P B D K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D Q L,k F A E,k D A R,k D R I,k E G F,k A A F,k A A I,k D J D,k I F D,k B L R,k A K O,k B J F,k F O F,k J F B,k D Q R,k D S I,k E I J,k E S L,k J Q E,k E I L,k J Q D,k E R S,k F B E,k J F E,k J F F,k B O G,k E I S,k B O K,k J G S,k D Q O,k I I B]), ([P I J R,P O S T,P F G L,N F J M,N E L Q,N E G L,P K O R,P M Q S,P D E G,P B E I],[k A A A,k A A B,k A A G,k A A L,k A A M,k B F D,k D R I,k E B S,k A A F,k I E R,k B F B,k F B E,k F E E,k D Q K,k D O L,k D O Q,k I F D,k F L M,k B J F,k J G K,k J A S,k D Q O,k D S T,k I G R,k J G Q]),
  ([N L Q S,P M Q S,P B D F,P F G L,N F J M,N E L Q,N E G L],[k A A B,k A A M,k J M O,k D A F,k D S T,k A M D,k D Q O,k D M S,k D S S,k A D D,k I G R,k I L L,k J G Q,k E Q R]), ([P J R T,P L Q S,N K R S,N D J K,P D E G,N K M Q,P M O R,P D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k E B S,k D M S,k I E R,k F L K,k F D Q,k J A D,k E D G,k G F A,k I L D,k D O Q,k J B B]),
  ([P M O R,N K M Q,P D E G,N D J K,P F G L,P B E I,N K R S,P D E F,P B D F,P D E L,P B D K],[k A A B,k A A G,k A A L,k A A M,k A A O,k D K J,k G F E,k A A F,k B M D,k F A B,k A T Q,k D M S,k I E R,k B J F,k E R T,k B M B,k D K S,k G M L,k A T O,k G I F,k A S A,k J Q I,k F M A,k J Q J,k D Q J,k B L O,k F E I,k J F E,k E I O,k J G K,k J Q G,k I S F,k J A D,k J A O,k B T T,k E D G,k D O Q,k F S B]), ([N J R T,N I J R,N K M Q,N A B D,P F G L,P O R S,P G L R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E D F,k J Q A,k E G G,k E G F,k B Q R,k B Q S,k D A L,k D J D,k D M S,k I E R,k B L O,k B Q M,k J G T,k B R Q,k G F I,k B J F,k F D B,k G F E,k B L I,k I K I,k B R G,k B J E,k F T D,k E S K,k F A I,k I K E,k G S O,k J G D,k I M O,k D A A,k D Q S,k A D A,k J D E,k F T G,k D O S,k E M I,k E Q T,k G F A,k G E J,k E D G,k G I B,k I T L,k E E G,k J I L,k J B R]),
  ([P G L Q,N F J R,N A B D,P O R S,P F G L,P G L R,N K M Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J Q A,k I L L,k I I J,k B F D,k E B S,k A A Q,k B Q S,k B R B,k A T Q,k D J D,k I E R,k A K L,k G F I,k D S S,k I F O,k B F B,k G F E,k A T O,k A K K,k B R G,k G M L,k B J E,k B B D,k B S A,k B R R,k E S Q,k E S K,k G D G,k B S T,k I K E,k F B S,k I K I,k E O E,k F T F,k J G D,k E M I,k G E K,k E E Q,k E G T,k F B A,k B G F,k F L L,k B T S,k B G E,k D O L,k E Q T,k E R D,k F Q L,k I T Q,k E E G,k G L R,k G E G]), ([P M R S,P I K M,P D E F,P F G L,P G L R,P B D J,P J M R,N I J T],[k A A A,k A A B,k A A L,k A A M,k A A O,k B F D,k B G F,k D M S,k J E J,k J G D,k B F B,k B G E,k I J E,k F D O,k F D J,k I G B,k D M A]),
  ([P E G I,N F J R,P O R S,P B E F,P L Q S,P D E F,P F G L,P G L R,N K M Q,N D J K,P D E G],[k A A A,k A A B,k A A L,k A A M,k A A O,k F A K,k D K J,k G F A,k B F D,k D E J,k D K I,k E B S,k G F E,k D M S,k F M G,k B J F,k E D G,k B F B,k F E B,k F E F,k B O R,k B J E,k J E M,k I L L,k F A L,k I J G,k B T T,k I K E,k A D A,k J Q O,k J I E,k I L R,k I T L,k D M A,k E S E,k F T S]), ([N F J R,P F G L,N K R S,N K M Q,N A B D,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k J Q A,k B F D,k E B S,k E G F,k A A F,k A A Q,k B Q R,k B Q S,k B Q T,k B R B,k I E R,k A K L,k G F I,k B F B,k B L R,k F D B,k G F E,k G F F,k A K K,k B R G,k B R T,k D Q R,k B S B,k B R R,k J Q K,k E I L,k J Q M,k D Q O,k J Q Q,k D O L,k D O Q,k I L D,k J B B]),
  ([P F G L,N L M Q,N A B D,P M Q R,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J Q A,k E B S,k E G F,k A A F,k A A Q,k B Q R,k B Q S,k B Q T,k B R B,k B R E,k D J D,k D M S,k A K L,k G F I,k B L R,k G F E,k G F F,k A K K,k B R G,k D Q R,k B S B,k B R R,k J Q F,k J Q K,k J Q R,k E I L,k A M Q,k E S O,k F G A,k J Q L,k A O D,k I M L]), ([P O R S,P F J R,P A E F,P B O R],[k A A B,k A A M,k A A O,k D M S,k E M I,k E Q R,k F T G,k J G T,k B A F])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N E G I,P M O R,N M O T,P Q S T,N I M Q,N G I Q],[k A A G,k D Q A,k D Q G,k F L R,k J D L]), ([P F J R,N K M Q,N D J K,P D E G,N F J M,P G L Q,P D E L,P B D K,P F G K,P A E F,P M Q R,P B E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D K J,k B A D,k E B S,k G F E,k A A F,k D A L,k D M S,k B J F,k B K S,k E R O,k E L F,k E Q R,k G E L,k F L J,k J F E,k B S A,k J G I,k J Q T,k E I O,k E I L,k J G K,k B M D,k E R T,k F A B,k F M A,k B M B,k D K S,k G M L,k D Q J,k F B B,k I S F,k D A F,k D S T,k A D E,k J G Q,k B F Q,k I G O,k J R A,k E R A,k F S B,k J A D,k E D G]),
  ([P M O R,N F J R,N K R S,N D J K,P D E G,P G L Q,N K M Q,P D E L,P B D K],[k A A A,k A A B,k A A G,k A A L,k D K J,k E B S,k B L S,k F A B,k I M F,k F O J,k I L B,k G M L,k I I I,k J A D,k B B S,k B G J,k E D G,k B G L,k G F A,k I L D,k D Q D,k D Q G,k J B B,k I L F,k D S T,k J D R]), ([P L Q R,P M R T,P J K M,P A D F,P G I M,N I K M,P I L Q,N M O R],[k A A B,k A A G,k A A M,k I T R,k J A B,k D J D,k J F Q,k I F S,k E O E]),
  ([N G I Q,P Q S T,P B D G,P D E L,N D J K,P J K M,P A D F,P G I M,N M O R,N I M R,N I K S,N E G I],[k A A B,k A A G,k A A L,k A A M,k J M O,k D O O,k D Q G,k I E R,k B Q O,k F L L,k B G O,k J D O,k D O Q,k J R E,k D S R,k G L E,k G M B,k G A O,k F B L]), ([P Q S T,P B D F,P D E I,N K M Q,P D E F,P B D K,N F J R,P B D G,P D E L,N D J K,P A D F,P G I M,N M O R,N I K S,N E G I],[k A A B,k A A G,k A A L,k A A M,k J M O,k D K J,k D O O,k I L E,k A A F,k B M A,k D J D,k B Q O,k B J F,k F L L,k J R F,k E I J,k B J E,k E G S,k I L G,k E O B,k D S A,k I G O,k G M K,k J G B,k G D G,k E O E,k F B R,k I G T]),
  ([N E G I,N K M Q,N F J R,N A B D,N K R S,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J Q A,k E G G,k B F D,k A L R,k A R J,k A R K,k A A F,k B Q R,k B Q S,k B Q T,k B R B,k D J D,k D M S,k B Q Q,k A K L,k B J F,k B F B,k A L S,k B T J,k D M F,k A K K,k B J E,k B B D,k D O L,k D L G,k B R R,k E Q M,k D L B,k F L L,k G F B,k I L D,k J R D,k B G J,k A I R,k B R G,k B S R,k B G R,k J B B,k E I L,k B G G,k E I A,k A I Q,k B G Q,k D Q A,k I L J,k B R K,k D Q I,k J R G,k I K D,k D S T,k G L I,k G M L,k E T B,k G D G,k F B S,k I K G,k E O E,k F T F,k J G D,k E M I,k E E Q,k G E K]), ([P F J O,P B D I,N F J M,P F G K,N G I M,N I J O,P J Q R,P D E L,N D I K,P O R S,P I L Q,P M Q R,P A E F,P A D F,N F J R],[k A A B,k A A M,k A A O,k J M O,k B A E,k D J D,k B Q Q,k I T O,k I T Q,k E O E,k F T F,k D S R,k E M I,k G L K,k G L R,k I T M,k G E G,k E E S,k E E G,k I G Q,k J G D,k B K R]),
  ([P E L Q,P K Q R,P O R S,N I J O,P B D K,P D E L,N D I K,N K M Q],[k A A L,k A A O,k G L K,k G M L,k I T M,k G D G,k F B S]), ([P A D F,P O R S,N I J O,N K M Q,N G I M,P J Q R,P M Q R,P I K M,N A B D,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k B B F,k J Q A,k B F D,k D T L,k E B S,k A R J,k A R K,k A A F,k A A Q,k B Q R,k B Q S,k B R B,k B M A,k I S S,k D J D,k B Q Q,k A K L,k B F B,k E M S,k A B Q,k F D B,k D S I,k B J E,k A K K,k B B D,k D J L,k D O L,k A I R,k D I M,k B R T,k G F L,k E O B,k B R R,k D I L,k F E F,k A I Q,k A J D,k J R B,k J E M,k B R K,k B R M,k I L O,k E T D,k B D E,k B E R,k B B S,k D I O,k J R J,k A R S,k I F T,k I G B,k B E G,k D I Q,k E E S,k F R A,k J R K,k D S R,k I R I,k I R Q,k G D A,k E M D]),
  ([N K M Q,N F G L,N A B D,P M Q R,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J O M,k E G G,k B F D,k E B S,k E G F,k A R J,k A R K,k A A F,k A A Q,k B Q R,k B Q S,k B R B,k B L S,k D M S,k B Q Q,k A K L,k B J F,k B F B,k B L R,k F D B,k G F D,k G F E,k A K K,k B J E,k B B D,k B R T,k B T E,k D L G,k D O F,k B S A,k B R R,k F D L,k D L B,k J R B,k J R D,k J R I,k E I L,k F A Q,k F A R,k G F A,k F O S,k E G R,k E D G,k E D J,k B G E,k F A T,k J R L,k B S R,k B S S,k E S I,k F G M,k F I A,k B R J,k B E J,k D Q J,k D M A,k G Q K,k E E S,k F Q K,k A E T,k E T D,k F A I,k J R K,k G S R,k D S R,k I S I,k G T G,k D O E]), ([P O R S,P L Q R,P G L Q,N A B D,P K M Q,P M Q R,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J Q A,k B M S,k B F D,k E B S,k A A F,k B Q R,k B R B,k J I K,k I E R,k B T D,k B M T,k B F B,k F D B,k D S J,k I R S,k B B D,k G G M,k D L B,k J F B,k F M D,k B L F,k F B S,k G G D,k B L E,k G D B,k E Q E,k B R K,k G R R]),
  ([P D G L,N B J O,N A B D,N E L Q,P K M Q,P M Q R,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M O,k J Q A,k A I Q,k B F D,k E B S,k A R K,k A A F,k B Q R,k B Q S,k A A I,k D S S,k B T D,k A I R,k B F B,k D T D,k F D B,k G F D,k G F E,k E M S,k F G F,k G F B,k B B D,k G G S,k D L G,k D O B,k A O K,k A A S,k J A E,k D O L,k D L B,k B J F,k F O F,k G R R,k B S F,k G G G,k A O J,k E I J,k E Q E,k G D J,k B B S,k J F G,k I R S,k J A O,k E D J,k D A F,k E T E,k A D E,k F Q L]), ([P J K M,P B J R,P K O Q,P K M Q,P M Q R],[k A A B,k A A G,k A A J,k A A L,k A A O,k F B J,k A A F,k A A I,k B J F,k B S L,k F O F,k E M E,k E I J,k J F G]),
  ([N G I K,P D I K,N D J K,P D E L,P K M Q,P M Q R,N K R S,P B D I,N I K O,P G L O],[k A A G,k A A L,k B M K,k E D M,k E D J,k A A F,k B M J,k G D R,k E T F,k J R R,k I Q R,k G G M,k A Q S,k D S I,k D S O,k J I J]), ([N J K M,P A D F,P D E O,P K M Q,P D E I,P B D G,P G I K,P B D I,P D I K,N K R S,N L M Q,N E G I,N D J K,P D E L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D K L,k G G M,k B B A,k D R J,k G F F,k A A F,k A A I,k I F B,k D A E,k D S M,k D S I,k D O T,k D Q B,k A D G,k B M L,k J I J,k I T B,k J A J,k B I O,k E R F,k E T A,k G Q M,k J G L,k E O G,k D T B,k I O F,k G L G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N B J R,N O R T,N E L Q,N D G I,P I L Q,N K R S,P G I O,P B E I,P E I K,P B D F],[k A A B,k A A G,k A A M,k J M O,k A Q E,k G D T,k D J D,k D S B,k J B B,k G D O,k D S T,k I L F,k I L G,k J D R,k D J S]), ([P D I K,N B J O,N E L Q,N K R S,P M Q R,N A B D,N L M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J Q A,k A Q T,k J Q S,k E B S,k E G F,k A A F,k A A Q,k B Q R,k B Q S,k B Q T,k B R A,k B R B,k B R E,k A A I,k D G K,k D M S,k I E R,k D S S,k A R J,k J R M,k B L R,k B S E,k F D B,k G F F,k F F O,k J R Q,k E A D,k B R T,k D L F,k D L G,k A F D,k A J T,k B R K,k B I F,k G D I,k J R O,k B R M,k E I L,k G D E,k J R S,k G F A,k G F B,k D O Q,k A E E,k B S R,k J R T,k F B I,k F O F,k F O J,k B S L,k G A O,k G A R,k D S I,k E I J,k B S F,k G G A,k F L R,k F L S,k D R O,k B I G,k A O T,k D J R,k J S A,k A F I,k E M E,k E L S,k J F F,k I O E,k D T A,k B I Q,k D J S,k I G T,k I L G,k J G S,k E L M]),
  ([P E L M,P B D G,P M O R,N D I K,P D E L,N G K M],[k A A A,k A A B,k A A L,k G G E,k G G D,k E B S,k J A D,k A J S,k E T A]), ([N B J O,N E L Q,N K R S,N L M Q,N A B D,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J Q A,k J Q S,k J S B,k E G J,k B F D,k D T L,k E B S,k A A F,k B Q R,k B Q S,k B Q T,k B R B,k B R E,k A A I,k D M S,k I E R,k D S S,k J R M,k B F B,k A R F,k F D B,k G F D,k G F E,k G F F,k J R Q,k B B D,k A M A,k D L F,k D L G,k D O B,k B R K,k D L B,k F E G,k J R O,k F M D,k E I L,k J S D,k A Q S,k D A D,k D S I,k D S K,k D S M,k A Q B,k A D E,k F O B,k F O F,k J I J,k B M E,k G G G,k I F B,k D R S,k D S O,k B M L,k B R J,k F L T,k I Q T,k I R A,k I S A,k B B O,k B I R,k E R E,k G Q L,k J A I,k B I O,k J G L,k E S S,k E T A,k D T B,k I O F,k G L G]),
  ([N E L M,P B F O,P G L O,N F G L,N K R S,N E I L,N L M Q,P F L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A M S,k E B S,k A A F,k A A I,k A M T,k A Q S,k D S I,k A O A,k A Q B,k J I J,k D O J,k D R S,k D S O,k E L R,k F L T,k B S F,k B B O,k F B G,k J A I]), ([P I J R,N G K Q,N G I Q,P Q S T,P J K Q,P D E G,P B E I],[k A A A,k A A B,k B F D,k D R I,k E B S,k B F B,k F B E,k F E E,k J G L,k D O L,k D Q G,k I S G,k B G O]),
  ([P E G I,P K O R,P D I K,N K O Q,N A B D,P A E G],[k A A J,k J Q A,k F Q L,k B Q S,k E T E,k G F A,k E D J]), ([N E L Q,N L M Q,N A B D,P M Q R,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k A Q T,k J Q A,k J Q S,k J S E,k E G J,k B F D,k D R I,k E B S,k A A F,k A A Q,k B Q R,k B Q S,k B Q T,k B R B,k A A I,k D G K,k D M S,k I E R,k D S S,k J R M,k B J B,k B F B,k B S E,k F D B,k G F D,k G F E,k G F F,k A F G,k B M K,k B K K,k B B D,k B T E,k D L F,k D L G,k D O B,k A F D,k B J J,k F E K,k D L B,k J R O,k J S F,k E I L,k G G M,k B K L,k B M B,k B J I,k F B I,k F O J,k A F R,k E Q O,k F B D,k B S L,k J R R,k E M B,k E M E,k B F R,k I G T,k I I A,k I T D,k J F E,k J F F,k G G E,k B O G,k D T A,k B O K,k J S G,k D A F,k A D E,k J S I,k D Q D,k D Q G,k J D G,k J D R,k E Q R,k I L F]),
  ([P F J R,P J O Q,N L M Q,P K M Q,P J K M,P A E F],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A F,k A A I,k D A L,k D M S,k F O F,k E R O,k E Q R,k E I J,k J F F,k J G S,k E I S]), ([N E G I,P K M Q,P M Q R,N L M Q,P E L Q,N A B D,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k A R A,k J Q A,k B F D,k A L R,k A R J,k B Q T,k B R B,k A A I,k D M S,k B F B,k B T J,k G G M,k D O L,k B J F,k F B J,k F O F,k J F B,k G F B,k B S L,k G M R,k E Q O,k A I R,k B R G,k G F L,k A I Q,k A J D,k B R K,k B R M,k G A O,k G G A,k G L E,k F L S,k I F S,k I G T,k G L R,k D R O,k E M B,k J S K,k A E M,k I L G,k I L O,k I M G,k J D S,k G L J,k G F R,k D J T,k G D D,k G B T,k I I L,k I K Q,k J R R,k F O S,k G D S,k E F R]),
  ([P K O Q,P I M O,N A B D,P D I K,P I K R,P J K M,P K M Q,P M Q R],[k A A B,k A A G,k A A J,k A A L,k A A O,k J Q A,k J R R,k A A F,k A A I,k B J F,k B T D,k G D R,k B M R,k F O F,k B R O,k F O S,k E I J,k E I L,k J F G,k G S B,k E Q E]), ([N B J R,P I K R,N F I L,P A E F,N A B D,P D I K],[k A A B,k J O R,k G D R,k G F K,k G O R,k B R M,k F Q K,k A F L,k A J D,k D M A,k G A T,k G E B,k A B B,k B S I]),
  ([N B D I,P K M R,P I K O,P B D O,N F I L,P I M Q,P M Q R,P A E F,N A B D],[k A A B,k A A G,k A A O,k B R L,k B R M,k B R O,k F Q K,k J O R,k A A F,k A J D,k G T J,k G F K,k A J E,k F A I,k D M A,k E I L,k F I B,k B M B]), ([N L M Q,P M Q R,N A B D,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J Q A,k J Q S,k J S J,k E B S,k A A F,k B Q R,k B Q S,k B R B,k A A I,k A K L,k B T D,k A R J,k J R M,k A R A,k F D B,k G M B,k A K K,k B M K,k J S L,k G G M,k B T E,k B J G,k B R R,k F E E,k G F A,k F B J,k F O F,k J F B,k E O T,k J A E,k E D M,k B S L,k G I B,k G G E,k E E B,k J S O,k J S M,k E M E,k E D J,k G M O,k J F F,k A E T,k E E E,k J S Q,k E T E,k G D E,k B M B,k E M D,k E I L]),
  ([P M Q R,N K R S,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J Q A,k J S R,k B F D,k D R I,k E B S,k E G A,k A A F,k A A Q,k B Q R,k B Q S,k B Q T,k B R B,k B R D,k A A I,k D G K,k I E R,k B F B,k J I B,k J I G,k B O E,k G F D,k G F E,k G F F,k F F R,k E D O,k F O F,k D O B,k B S A,k D Q K,k B S B,k D S K,k D S L,k I S T,k J A G,k I F B,k F I O,k F J A,k F M E,k F A S,k F B E,k F B G,k G Q M,k B R J,k B R K,k D O L,k D O T,k B S F,k E S S,k E T A,k F L Q,k I O D,k J B A,k J D I,k J G L,k E L O,k D T A,k J D T,k G L F,k I O B]), ([N M Q R],[k A A G,k A A J,k J M O,k A A F,k A A I,k E I R,k B O T,k B O E,k B Q A])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P I M Q,P B D F,P F I K,P E L M,P D E L,N K O R,N F J R],[k J S T,k I M D,k J A A,k G F O,k E S J]), ([N J K R,P I L Q,N D J K,P D E L,P J Q R],[k A A A,k J M O,k B K A,k I T G,k G M B,k D S S]),
  ([P J K R,P B J R,P K R S],[k A A B,k A A O,k B K F,k F B M,k B K E,k B S L,k E M E]), ([P B J R,P J K M,N D J K,P D E G,P D E L,P J Q R,P D E Q,P K R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J M O,k J T D,k E B S,k I E R,k B Q Q,k A F M,k B K A,k G O O,k J T B,k E L T,k G M A,k D A G,k D O Q,k A D F,k F R D]),
  ([N I L Q,N K M Q,P B E F,P O R S,P D E F,N F J R,N D J K,P D E G,N G I Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B B S,k E B S,k G F E,k A A F,k I E R,k F A J,k B T T,k D Q O,k D O Q,k D L G,k E R B,k G F A,k J Q Q,k E D G,k D Q R,k J E A,k J J R]), ([P I K M,N I K R,N A B D,P G L R,N F J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M O,k J S T,k E B S,k B Q R,k B R B,k F L L,k I G B,k B Q Q,k J S S,k F D B,k D M D,k I J B,k J I Q,k B T E,k D L G,k B G M,k F Q K,k I R D,k E T D,k D S R,k G L K]),
  ([N F G L,P I M R,N I M Q,N B D I,N A B D,P D G L],[k A A A,k A A B,k A A G,k A A J,k J S T,k D E I,k J O M,k A I Q,k E B S,k A R J,k F Q M,k B Q R,k J S S,k G O S,k F S E,k F D B,k J T D,k A A S,k B T E,k B S I,k F Q K,k G E D,k D M I]), ([P E G I,P I L Q,P O R S,P E L M,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J Q A,k B F D,k E B S,k A A Q,k B Q R,k B Q S,k B R B,k B R F,k D M S,k B Q Q,k J S S,k A K L,k B F B,k F D B,k F E D,k F E F,k G F A,k G F E,k G G M,k J I Q,k A K K,k B R T,k E G R,k J E D,k D G T,k B S A,k B J F,k B R R,k J T B,k J T E,k B G M,k F O S,k F A G,k J F S,k B B K,k E D K,k A L B,k F A M,k E E L,k B G E,k B I E,k F A T,k J E F,k D Q R,k J T G,k E D G,k E D I,k G G E,k J F B,k F O O,k A F R,k E E G,k G D E,k A E J,k B R O,k B R K,k G S D,k J T I,k G F I,k J Q E,k B R G]),
  ([P F G L,P B D F,P O R S,P E L M,P G L R,N A B D,P G L Q],[k A A B,k A A J,k A A L,k A A M,k A A O,k J S T,k J Q A,k A D R,k B R B,k D J D,k I J J,k J S S,k G G M,k J F S,k J G M,k B J F,k E S M,k E S O,k I K I,k J Q M,k J Q E]), ([P I L Q,P O R S,N A B D,P E L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J Q A,k J T J,k B F D,k E B S,k B Q R,k B Q S,k B R A,k B R B,k B R F,k D M S,k I E R,k B Q M,k B Q Q,k J S S,k A K L,k A L R,k B F B,k F D B,k G F E,k A I A,k F F R,k G G M,k B T R,k D O R,k B Q L,k F F Q,k J I Q,k A K K,k D M A,k D O L,k B J F,k A D A,k F O K,k A Q R,k B R R,k G F B,k F O S,k A Q K,k F A G,k B R G,k D S F,k G S F,k J T B,k J T E,k J T A,k F B M,k J F S,k A F S,k D Q A,k G A T,k E Q Q,k I F R,k I F S,k I T T,k J B F,k D Q M,k D S R,k D Q R,k J T K,k A I Q,k J S L,k B R K,k G M L,k G A O,k G D G,k G L E,k A F Q,k I G T]),
  ([N M O R,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J Q A,k B F D,k E B S,k A A F,k A A Q,k B Q R,k B Q S,k B R B,k B R F,k D M S,k I E R,k B Q Q,k J S S,k A K L,k B F B,k D S J,k E I L,k F D B,k G F E,k A K K,k G G M,k J T L,k B R T,k B R R,k B J F,k B B T,k B F L,k B G B,k D O Q,k F A G,k F O S,k B B S,k E G R,k G F A,k G S F,k B T T,k J T E,k E D K,k J T F,k F Q L,k B G I,k J F B,k G G E,k A F R,k G D E]), ([P F G L,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J Q A,k J T M,k D R I,k A A F,k A A Q,k B Q R,k B Q S,k B Q T,k B R B,k A A I,k D M S,k I E R,k B Q Q,k J S S,k A K L,k G F I,k B M D,k G F D,k G F E,k G F F,k A K K,k B R G,k D O B,k B S A,k D Q K,k B S B,k B R R,k A S B,k I F D,k F A G,k B J K,k F B I,k F O F,k F O O,k J E S,k G S F,k G S G,k J T D,k I L M,k J A D,k A F O,k D Q T,k I F A,k G A M,k G F M,k I M B,k D R O,k E E B,k G E A,k G B J,k B T R,k D O Q,k F S J,k J B I,k G D S,k D Q O,k G M R,k I L L,k D S R]),
  ([P E L M,N E G I,N F J R,P D E I,P D E L,P M O R,P B D G,P K R S,P I L Q,P A B F,P B D K,N D G I,N D F I,N D J K],[k A A G,k A A J,k A A L,k A A O,k J M O,k J S T,k G G A,k G G M,k A A I,k B M D,k B Q Q,k A R O,k F L S,k I L E,k F O J,k J E O,k F O F,k F O O,k I L M,k J T D,k B I G,k J B I,k D I G,k D J R,k A E K,k I L F,k G D S,k G M Q,k G M R,k D S A,k D S T,k I L G,k J D R,k D J S]), ([N E G I,P I L Q,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J Q A,k J T M,k J T O,k B F D,k A L R,k A A F,k B Q R,k B Q T,k B R A,k B R B,k A A I,k D M S,k B Q Q,k J S S,k A K L,k B F B,k A I A,k F F Q,k J I Q,k A K K,k D M A,k D O L,k A Q R,k B R R,k F M K,k G F B,k A Q K,k F A G,k B F J,k A I R,k B S R,k D S F,k G S F,k A I Q,k J T B,k B R K,k E S D,k F B M,k F R T,k G A O,k G A R,k B S F,k J T Q,k D S I,k F O F,k J A J,k I F B,k D J O]),
  ([P I L Q,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M O,k J S T,k J Q A,k J T M,k J T O,k J T R,k E B S,k A A F,k B Q R,k B Q S,k B R B,k A A I,k B Q Q,k J S S,k A K L,k F Q I,k F D B,k F E D,k F E F,k G F A,k A K K,k B T E,k D L F,k D L G,k E G R,k J E D,k B R R,k J T B,k I R B,k I R D,k I R E,k F A G,k J T D,k D L A,k D S Q,k D S R,k A L B,k A L O,k A Q S,k G G M,k F O F,k D I G,k G M R,k G D S,k A E K,k F S I,k B R K,k D O G,k A I Q,k G R Q,k A J R]), ([N A B D],[k A A A,k A A B,k A A G,k A A J,k A A M,k J T O,k J T S,k E B S,k B Q R,k I E R,k F D B,k B B T,k D L G,k B B S])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P M O R,P I M O,P B D J,P B F L,P J K M,P M Q T,N G I K,P D G L,P G L M,N I J R],[k A A J,k A A L,k J T T,k F I T,k A A I,k E R T,k J A D,k F O F,k E D G,k G G I,k E B J,k J G J,k F R O,k E K M,k G B F,k G S B]), ([P K M Q,P I K O,P D E I,P B D J,P E F L,P J K M,N I J R],[k A A G,k A A J,k A A L,k J S T,k J T T,k A A F,k A A I,k J A E,k J F B,k F O F,k E K G,k E B J,k G J Q,k I A M]),
  ([P D J O,P J M R,P L Q S,P I K M,N I J O,P B D J],[k A A A,k A A B,k A A O,k J T T,k E G D,k E K G,k E K I,k I T L,k J G D,k J I E]), ([N D J K,N I J O,P L Q S,P D G L,P B D J,N F G L,P D E I,P E F L,N I J R,N I J T,P B F L,N I M Q,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J T T,k B F D,k G F B,k A A F,k A A I,k B F B,k D T D,k G G S,k B J F,k F O F,k B J E,k E K D,k G I D,k E E B,k E E F,k K A A,k E I L,k F O S,k J E M,k E D K,k K A B,k E D G,k J M B,k J J R,k D T G,k G O M,k G Q D,k K A D,k G K K,k G Q J,k D E F,k E S E,k F T L]),
  ([N O R S,N J K T,P D G O,P O Q S,N F G L,P D F G,P D G L,P B D J,N J K R,N G I M],[k A A A,k A A G,k A A L,k A A O,k J T T,k B Q E,k A R J,k A A F,k D T T,k E I L,k I T E,k I T I,k E E B,k E S F,k J E R,k F S T,k G J D,k G J E,k D T J,k D T E,k G Q E,k J J M,k J F J]), ([N F G L,N B D G,N G I Q,P L Q S,N I M Q,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k A S J,k D A I,k D E A,k D F T,k D I M,k D L G,k E B S,k A A F,k A A I,k A S I,k G A E,k E L K,k E Q J,k E R K,k E R L,k E R M,k G A K,k B S J,k B T M,k K A E,k E J Q,k E J R,k E J T,k E K B,k I F B,k E A R,k I F I,k I T K,k B D K,k E E I,k D E E,k K A F,k E S G,k F Q I,k J F K,k G A B,k E E D,k G Q J,k J B K,k D T G,k J J R]),
  ([N L R S,N J O R,N D J O,N I L Q,N F J O,N E F L],[k A A A,k A A B,k A A G,k A A M,k J M O,k J T T,k D O F,k D T L,k I E R,k E I E,k G Q I,k E D T,k I K O,k I K K,k D D M,k D I S,k E J B]), ([N J O R,N D J O,N D J K,N I L Q,P G L M,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k D E M,k D K I,k E B S,k A A F,k D M S,k I E R,k F Q I,k B Q Q,k E I E,k A D T,k B B T,k D J M,k E D O,k E D S,k I Q S,k B O S,k G F G,k B B S,k E E L,k E J J,k B G T,k A Q I,k D D S,k D E A,k K A G,k D B S,k A K B,k G K J,k G G S,k A I A,k B D S,k B J F,k J F B,k I A F,k E E O,k F O S,k D B B,k A L G,k G F D,k G J L,k I K O,k K A I,k B T M,k J J R,k E S A,k J L R,k J M A,k J E A,k J L S,k D T R,k G F J,k F S A,k D M F]),
  ([P D F I,N D J O,P G L M,P O R S,N D J K,N I L Q,N D J R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J T T,k K A J,k B F D,k D E J,k D T L,k E B S,k G F J,k A I M,k A A F,k F Q I,k E S E,k B F B,k A D T,k E J B,k A T J,k D M F,k E A B,k I G D,k E J J,k D T T,k B K M,k A T I,k B B S,k B G T,k G R B,k D D M,k K A G,k I A T,k D B B,k F D G,k G E T,k G F D,k J E M,k I F A,k G K K,k J E A,k D E F,k J J R,k F T L,k D O F,k G O L]), ([N B D F,N E F K,P G L M,N G L Q,N D J O,N D F I,P E G I],[k A A B,k A A L,k A A M,k G A F,k A T Q,k D F G,k A T O,k I A J,k D D K,k G K F]),
  ([P I L R,P D I L,P O R S,N A J O,P G L M,N G L Q,N D J O,N D F I,P E G I,P D E F,P F I L,N K O R],[k A A B,k A A M,k A A O,k J T T,k I K S,k D J D,k G J M,k K A L,k E J G,k F T K,k I Q M,k G O J]), ([N D J O,P I M O,P G L M,N I L Q,P B D J,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J T T,k B F D,k E B S,k E G E,k A A F,k A D T,k D M S,k I E R,k B Q Q,k E I E,k B F B,k B B T,k D J M,k D O Q,k E D O,k E D S,k B L Q,k B B S,k E E L,k E J J,k G K G,k G K I,k B G T,k D E A,k B F O,k K A G,k A L G,k G J S,k I F D,k I A T,k A K Q,k B J D,k D B B,k K A J,k F O S,k G J L,k E S E,k J G T,k A D L,k E K M,k K A K,k D I Q,k D I S,k I G B,k G G I,k F R O,k D E G,k K A M,k B I D,k E D T,k E E G,k J J R,k F O O,k B M I,k J L S,k J M A]),
  ([N D F I,N D O R,P G L M,N J O T,N F J M,N J O R,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k D I S,k E B S,k E G D,k A A F,k A T Q,k D J D,k I E R,k A R J,k A T O,k B B T,k D I A,k E D S,k I F D,k G A G,k J F B,k J F M,k F F A,k J J Q,k J J R,k I A F,k E E M,k E D T,k D B B,k I J M,k I K F,k I K K,k J F S,k J G D,k E J E,k J I E,k D D J,k D D K,k I M S,k G T E,k G S Q,k D O A]), ([P D J O,P G L M,P B D J,N I L Q,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k A E R,k E T S,k D T L,k E B S,k E G D,k A A F,k G B M,k D M S,k I E R,k B Q Q,k E I E,k E K I,k G A B,k E K T,k F G A,k B B T,k D J M,k E D O,k E D S,k E S G,k I E Q,k B B S,k E E L,k E J J,k B G T,k E A R,k D B S,k K A G,k B J E,k E J R,k I F D,k E K D,k A I A,k J F B,k J F M,k I A F,k J J R,k D B B,k F D L,k G F D,k K A Q,k D O F,k E J B,k G F J,k G T D,k D M F,k A T I,k F D D,k G E T,k D D M,k D T R,k G Q A,k K A D]),
  ([N M O R,P B D J,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k E B S,k E G D,k E G E,k A A F,k A D S,k I E R,k B Q Q,k E I E,k B O S,k A B E,k E F A,k E I D,k E I L,k E I M,k B B T,k D J M,k D O Q,k E D S,k I Q S,k B L Q,k A B K,k B G T,k K A R,k B Q L,k B B S,k E E L,k E J J,k K A O,k J K A,k D D S,k K A G,k B G E,k D K E,k E A E,k E E B,k B O G,k G K J,k I F D,k B G F,k B B E,k B J F,k E J Q,k E R G,k A K G,k A S T,k F O S,k K A J,k I A E,k E S E,k J G T,k D B B,k A D L,k E K M,k G E T,k F R O,k K A K,k D M F,k D E G,k K A M,k E D T,k B O L,k J J R,k F O O,k B M I,k J L S,k J M A]), ([N D F K,P G L M,P D G L,P M O R],[k A A B,k A A L,k A A M,k J T T,k G F T,k A T Q,k D J D,k I M F,k A T O,k E J F,k D D K])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N D J R,P D E F,N M O Q,N M R S,P F I Q,P M O R,N G I Q,N B D F,P B G I,P L Q S,N O R T,P D I L,P I L O,P D I M],[k G S A,k G S B,k J J S,k E E B,k E E M,k G B B,k I O A,k G R Q,k G Q Q,k D O G]), ([N D F I,P B D J,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k D I S,k K A S,k B F D,k E B S,k A A F,k A D S,k A A I,k I E R,k A B E,k A R J,k B M D,k B F B,k B B T,k D I A,k D J M,k D O Q,k E D O,k E D S,k A B K,k B M B,k A S O,k B B S,k E J J,k B G T,k B I B,k I F E,k F M J,k D E A,k B J F,k E R G,k E R T,k F O F,k F O J,k F O O,k J F A,k I A F,k B O D,k E E T,k E K G,k D B B,k E D Q,k G G I,k K A T,k F R O,k F R L,k D E G,k D E I,k D D J,k K A L,k K B A,k F D S,k E K L,k E K M,k J F E,k J G I,k E I O,k J J Q,k J G K,k E E M,k I M Q]),
  ([P G L M,P D E F,N I L Q,P B D J],[k A A A,k A A B,k A A G,k A A L,k A A M,k J T T,k K A S,k K B B,k D T L,k E B S,k I E R,k F D B,k B B T,k B B S,k D L G,k I F D,k E J Q,k G F J,k D M F,k F D F,k G E T,k J A D,k I F A]), ([N D J K,P D E F,N J K M,P D F L],[k A A B,k A A G,k G G R,k G F D,k A A F,k D O B]),
  ([P D E F,P B D J,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k K A S,k K B B,k K B D,k D T L,k A A F,k A A I,k I E R,k F Q I,k E J B,k E E T,k E D O,k E S F,k F K B,k F O F,k F S T,k G I L,k A T J,k A T I,k D D M,k K B E,k E J T,k E K B,k I K B,k I T E,k J E R,k D D O,k E F G,k G J A,k J F J,k D O K,k G Q B]), ([P B D J,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k K A S,k K B B,k K B F,k B F D,k E B S,k A A F,k A D S,k A D T,k A A I,k A T Q,k I E R,k A B E,k B M D,k F Q I,k A I M,k D B B,k E G L,k A T O,k B B T,k E D O,k E D S,k A B K,k B M B,k E J J,k F K F,k B B S,k B G T,k E G Q,k K A G,k E K G,k A S A,k I A F,k A R R,k A I B,k E R G,k E R I,k A I A,k I F D,k I F E,k A K T,k I F J,k E J T,k E K B,k E E T,k A L K,k E F K,k I R O,k I T E,k E S F,k G I I,k I T F,k D E E,k E F G,k F S T,k E A A,k J F J,k J E Q,k G Q E,k I B G,k D T J]),
  ([P M R S,P L O Q,P E F G,N B F G,P D E J,P E J K,N G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B F D,k E G A,k E G B,k A A F,k A A I,k F Q A,k E E T,k E G L,k J I A,k I R T,k F K B,k J J J,k D G B,k G I I,k F F G,k I B G,k J E Q]), ([P L M R,P E F O,N I L Q,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K B G,k E B S,k E G D,k A A F,k I E R,k D E J,k G A K,k B O F,k B B T,k D I A,k E D O,k E D S,k F J G,k B B S,k G A G,k I T E,k I F E,k D F T,k E M M,k F F F,k F F G,k D G F,k I F D,k J J D,k E E T,k J I J,k E B R,k E F T,k I B Q,k I G E,k F E M,k B S G,k F Q O]),
  ([N D E F,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B G,k E B S,k A A F,k D B B,k D B G,k I E R,k G A K,k B B T,k D I A,k E D O,k B B S,k G A G,k D F T,k I A F,k F F A,k K B J,k E A O,k I F D,k I F E,k B E L,k E F A,k E F G,k F Q I,k B M M,k K B I,k E F K,k F F F,k E A A,k I T F]), ([N J K R,N F I L,P J L O,P L O R],[k A A A,k A A J,k I T F,k A A I,k E A A,k J E Q]),
  ([N G L M,N I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K B G,k K B K,k B F D,k D R I,k D T L,k E B S,k E G D,k A A F,k A A I,k D G K,k I E R,k D E J,k F D B,k B E L,k E E T,k E F A,k E G L,k A E F,k E D O,k E D S,k E S F,k F J F,k F K B,k F Q I,k I F E,k E F K,k D D G,k D M F,k A G B,k G A I,k G I G,k B R T,k D F A,k D F K,k I G E,k F R F,k F T B,k D E L,k K B L,k E O O,k E O Q,k J I J,k J J D,k E F T]), ([P E F I,N I L Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K B G,k K B K,k K B M,k D R I,k D T L,k E B S,k A A F,k I E R,k D E J,k A G F,k G A I,k G E Q,k F D B,k E D O,k B R T,k D E T,k F D I,k I F D,k E O I,k F F A,k F J G,k F J I,k G K L,k F R F,k D F O,k E I L,k J J R,k D F K,k F J T,k E A D,k G S S,k I E A,k E Q I,k F T I]),
  ([N I L Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J T T,k K B G,k K B K,k K B O,k E G D,k A A F,k D J D,k D M S,k I E R,k D E J,k A L S,k D M F,k A G I,k E D O,k E D S,k I F E,k A K Q,k B J F,k F F A,k F J G,k F J I,k G K L,k B J E,k D F O,k E I L,k J J R,k F D L,k F J T,k E D T,k I K F,k I K K,k F J R,k A M O,k J I E,k A M M,k G T K,k E K T,k E Q I,k G B Q,k F T I,k B R T]), ([P F I L,P D J K,P D E F,P O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J S T,k J T T,k K B Q,k E G B,k A A F,k A T Q,k D M S,k I E R,k F Q D,k A T O,k E D O,k E D R,k I F E,k I F L,k A K Q,k F J I,k F J J,k G K L,k B J E,k J J R,k I I K,k F J T,k F D L,k E D T,k F D R,k I G S,k I K K,k D F D,k G T M,k G B Q,k E K T]),
  ([N B D O,N I M Q,N M O T,N B D J,N A B E,N K M Q,N K O R,N J O R,P E I K,P B E I,P B E K,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k K B Q,k G A L,k G B R,k E G G,k E B S,k A A I,k G B S,k D A L,k D M S,k B Q Q,k I T T,k E O I,k B L A,k G B Q,k E F M,k A B R,k I K G,k I D G,k I I B,k B S A,k B S R,k G A J,k D Q A,k D Q I,k F G J,k J D M]), ([P B E F,N F J M,N B D J,N E J K,P J K M,P O R S,N F I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k A Q J,k B F D,k D E J,k D T L,k E B S,k B J F,k D A L,k D G K,k D M S,k B Q Q,k A Q I,k B F B,k A K Q,k E O I,k F J I,k F J J,k G K L,k G A I,k F J L,k A E F,k A B R,k F R E,k F J T,k A M I,k D M A,k D D G,k B S D,k A M G,k F I A,k B S B,k B G J,k D R K,k B G G,k E I A,k K B S,k E K T,k G T K,k G T L,k E G T,k I T R,k F J R,k E F M,k I K D,k I D B,k I G J,k B S A,k B S R,k G A J,k D Q A,k D Q I,k F G J,k J D M])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J K M,N B D J,P D E F,P O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J M O,k J S T,k K B Q,k D E J,k D T L,k E B S,k B J F,k A T Q,k D J D,k D M S,k B Q Q,k F J J,k G K L,k K B R,k F D B,k B J E,k A T O,k A G I,k F J T,k F D L,k F F A,k K B T,k D E T,k D F B,k D F D,k F D D,k F D R,k I T O,k I I J,k E F M]), ([N J O R,N G I M,P K M R,P B E F,N E G L,N B D J,P I M O,N I J O],[k A A B,k A A M,k A A O,k J S T,k D T Q,k E D E,k D E J,k D M S,k I T Q,k G A I,k D Q A,k D M I,k G A J,k I F M,k B S A,k E L E,k F R E,k I K L,k E O L,k E E G,k J J A]),
  ([N B D J,P O R S,P D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J S T,k K D A,k D E J,k D T L,k E B S,k A A F,k D G K,k F Q I,k E A M,k I F B,k K B R,k F D B,k A E F,k E F A,k E E D,k D D G,k I F D,k A M F,k D D E,k D E T,k A M E,k F G D,k G A I,k K D B,k F J T,k A L A,k G K E,k E A S,k D M I,k B M S,k I T J,k F J O]), ([N J K O,P G M O,N D J K,P F I K,N E F G,P O R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k J S T,k J T T,k D K Q,k E D A,k A A F,k D J D,k I F I,k I F K,k B M S,k B E K,k D L J,k F M K,k I F J,k I R J,k I R F,k J E M,k G F B,k I O T,k D D E,k E J G]),
  ([P I M Q,N D F O,N D J O,P D E G,N I O R,N F O R,N E G M,N A J O,P F I K,N F J O,N I J T,N K O R],[k A A A,k A A B,k A A G,k A A M,k A A O,k J S T,k J T T,k E B S,k I E S,k B I M,k J A A,k J E J,k I F R,k D R B,k D J L,k D O L,k G O I,k E J J,k G J I,k D E D,k I R J]), ([P B D F,N E G M,P K M R,P F I K,N K O R,N D J K,P D E G,N G I M,N D J O,N I O R,N A J O,N F J O,N F J R,P D E I,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J T T,k D K O,k E B S,k A A I,k D J D,k F T K,k A D L,k B M R,k E J G,k F R L,k I O T,k I Q M,k K D F,k B D I,k D J Q,k D Q A,k B D F,k E J J,k G E S,k D E D,k E D J,k G O I,k I Q B,k D R B,k J J A]),
  ([N J K M,N F I L,N D J O,N D J K,N A J O,N F J O,N F J R,P D E I,P O R S,N E F I,N E F G,N E J K],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k D K K,k B F G,k A A F,k I F B,k F Q I,k B M J,k B F F,k B O S,k E F A,k D M B,k I A R,k I F D,k I L T,k D B I,k G G K,k D Q T,k K D E,k F O S,k B M O,k B G L,k D M K,k F M O,k K D G,k D D E,k D D G,k G F B,k G K D,k E D J]), ([N B D F,P F I O,N A J O,P D E F,N D J O,N D J R,N D J K,N M O Q,N K O R,N E I L,P F I M,P F I K,N F I L],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k G J K,k A S M,k D D G,k A A I,k I E R,k B Q Q,k B T J,k D D K,k A J G,k F T Q,k G K D,k G K E,k B M R,k G K F,k E D K,k I T T,k D R O,k E E B,k G F B,k E F M,k B S R,k I I J,k I I M,k G S E,k A J O,k F T T,k F T M,k I A I,k G B I,k D F F,k B S B,k F Q J]),
  ([N E G I,N D F O,N F O R,N F J T,N A J K,N D F K,P D E I,N G K M,N M O Q,N F J O,N I M Q],[k A A B,k A A G,k A A L,k A A M,k A A O,k J T T,k D Q A,k I E R,k I F S,k D R O,k G F R,k G G B,k I Q F,k F R M,k J D M,k D D R,k D Q I,k G O G]), ([P G I M,N E F K,N F J R,N M O R,N E K M,P E G I,N D F M,N F J O],[k A A G,k A A J,k A A O,k J M O,k J S T,k K B Q,k I A I,k G G T,k I F S,k B Q Q,k I M G,k D B I,k J A B,k I D G,k E F M]),
  ([P G I K,N E I M,N I M Q,N K O R,N D J K,P E G I,N F J O],[k A A G,k A A J,k A A O,k J M O,k K B Q,k G F A,k I F R,k B Q Q,k D B I,k I T T,k I B S,k E F M]), ([N I M Q,N E I L,N D J K,N F J O,N D J O,P O R S,N A J M,N A J O,P D E F,N D J R,N F J R,N F I L,N E F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k D M I,k B F D,k E B S,k A L S,k A A F,k D B M,k D J D,k I E R,k F Q I,k A R L,k A O R,k B F B,k B O S,k D B A,k E F A,k I L O,k A Q I,k B B D,k D M A,k B I G,k D B S,k D L B,k I G B,k D M K,k A I A,k G J T,k I F T,k K D I,k A D K,k B J D,k F O S,k K D J,k E J G,k F R L,k F S R,k F T K,k I Q M,k A G J,k K D K,k A G M,k K D L,k E J J,k E E B,k D E D,k G J J,k G O I,k K D M,k E D G,k E D I,k I M G,k F O O,k I A J,k D R B,k D B I,k G F Q]),
  ([N F I L,N E F I,N D J O,N A J O,N F J O,N F J R,P O R S,N D J K,N A J M,P D E F,N D J R,N E F L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J S T,k K D D,k A M G,k B F D,k A L S,k A A F,k F Q I,k A D T,k D B M,k K D O,k B F B,k D B A,k E F A,k F L S,k I M D,k I T J,k D M A,k I A G,k G R A,k A S S,k D B I,k K D I,k I T S,k B J D,k F O S,k J A A,k A T A,k G K D,k F M O,k D D G,k G F M,k K D G]), ([P B D F,P D E G,N F K M,P F I K,N K O R,N D J K,P K M R,N G I M,N D J O,N I O R,N A J O,N F J O,N F J R,P D E I,P O R S,N A J K],[k J T T,k K D G,k F R L,k G F Q]),
  ([P D E G,N G I M,N A J O,P F K O,P F I K,N K O R,N D J K,N D F I,N D J O,N I O R,N F J O,N F J R,P O R S,N A J K,N I M Q,N D J Q,P G L Q],[k A A B,k A A L,k A A M,k A A O,k J S T,k D J Q,k D Q A,k G M T,k I G B,k A T Q,k F Q I,k A G L,k G F A,k A T O,k E E D,k E D G,k E D I,k G J R,k I M G,k D F L,k K D R,k D D K,k G A F,k F T R,k B S A,k F Q Q]), ([P E G L,N E F K,P G L M,N F J R,N E K M,P G L Q],[k J S T,k I A J,k I D G,k I M G])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N D F K,N E G I,N A J K,P D E I,N G K M,N F J O,N I M Q,P O R S,N A J O],[k A A B,k A A L,k A A M,k A A O,k J S T,k J T T,k A T Q,k D J D,k F Q I,k A T O,k B O S,k D D K,k E J G,k F T K,k I Q M,k K D K]), ([N E F I,N A J O,N D J R,N D J O,N F J O,P O R S,N D J M,N D J K,N F J R,N D J Q,P D E F,N A J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k B F D,k D K G,k G F D,k A L S,k A A F,k A T Q,k I E R,k F Q I,k B Q Q,k B F B,k F Q D,k K D Q,k D O B,k A M L,k E D O,k B O S,k E F A,k B B D,k D M A,k D O D,k E D R,k A R J,k G F J,k I M A,k A T D,k A Q I,k I F E,k D L B,k A T E,k I F L,k G F I,k E F M,k J J T,k I M D,k D B S,k A D K,k I F T,k F M O,k F O S,k E D T,k G J T,k I K S,k G J M,k K D T,k A O F,k D B I,k D B M,k K D S,k G I B,k I F S,k D F F,k K E A,k D R O,k A J Q,k F T R,k G K F,k A J O,k F Q J,k D O A,k F T M,k B S B,k G S E,k G B I]),
  ([P K M Q,P I K O,N A J O,P E G M,P B E G,P F G M,P D F G,N D J R,N I J R],[k J S T,k J T T,k G S E,k J A E,k G B G,k G G F,k F T M,k A K J,k A K I]), ([N E G L,N A J O,N I O R,N E F G,N D J O,N D J R,N I J R,N F I K,P O R S,N D J K,P E F I,N B D F,N F I O,N L R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J S T,k J T T,k A L Q,k D A K,k D Q R,k B F D,k D T L,k I J F,k D B I,k F Q I,k I J G,k B F B,k B D L,k G J O,k B O S,k B T E,k D D E,k D E T,k D L M,k I R J,k A D B,k E L D,k G I S,k D L J,k B S A,k F O S,k G K B,k D T S,k D Q T,k G A A,k K E D,k D R K,k J M B,k G K K,k I S R,k D E F,k D L R,k F T L,k G O K]),
  ([P J O R,P O R S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J T T,k K B Q,k K D D,k B F D,k D T L,k E B S,k A A F,k A A I,k D M S,k E S E,k F J T,k F M Q,k F Q I,k J F K,k J F L,k J G G,k J G T,k B Q Q,k B F B,k F D B,k B K M,k E F A,k E K B,k E K F,k E K K,k E K M,k F D Q,k F L K,k B K O,k G F D,k A D M,k K E B,k A G F,k F D G,k G E T,k G J K,k G M S,k A G D,k J E M,k E A K,k E J B,k B I T,k B I E,k J E F,k D O F,k K E E,k A M E,k I F A,k I G G,k G K K,k E F M,k D E F,k I J I,k F T L,k D D M,k G O L]), ([P D J K,N J O R,P B D J,P O R S,N E F G],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J S T,k J T T,k D T L,k A A F,k E T J,k F Q I,k E J R,k E J T,k E K A,k E K B,k I F B,k E F A,k E A R,k I T J,k I M M,k J B M,k E E D,k I F D,k E S G,k B D Q,k I F M,k G A B,k D L R,k D J A,k G Q G,k E J B,k D D E]),
  ([P D F G,N F G L,N E F G,N J O R,N D J O,P F G M,N D J K],[k A A O,k J S T,k J T T,k G Q G,k G K B,k G G O,k D L R,k J F B,k I S R,k J M B]), ([N K M Q,N F J O,N G I R,N I M Q,N D J K,P D E G,N I K M,N F G L],[k A A G,k A A O,k J T T,k E D G,k J M B,k G F A,k D Q A,k D Q I,k I F S,k J D M]),
  ([N D J O,P O R S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k K D D,k K E F,k B F D,k D T L,k E B S,k A A I,k D J D,k D M S,k I E R,k F Q I,k B Q Q,k A D T,k B F B,k F D B,k B L A,k G J L,k B O S,k G Q F,k B B D,k K E G,k I F Q,k I G T,k I K G,k A Q O,k D L B,k I T O,k I T Q,k D D D,k I I A,k E F M,k B D F,k A I F,k E E S,k I I B,k D L J,k I D E,k I K J,k K E I,k D B I,k D D E,k E J B,k E J G,k D I Q,k I G B,k K E J,k B M I,k J F B,k G G K,k I F B,k D Q T,k D R B,k D Q A,k I F K,k J J A,k G F A,k F O S,k I Q B,k E D K]), ([N F J O,P K M R,N J O T,N E G M,N K O R,N J O R,N D J K,P D E G,N E F G,N G I M,P F G O],[k A A O,k J S T,k D K O,k A R S,k I R R,k D L J,k I K J,k D R B,k J J A,k B J S,k B J T]),
  ([P K M Q,N F G L,N D J Q,N D J K,P F L M,P D E K,N J O R,N J O T,N K O R,P D E G,N E F G,P F G O],[k A A A,k A A B,k A A G,k A A M,k J S T,k J T T,k E B S,k D J D,k B M K,k J F B,k G G K,k I F B,k K E L,k E J E,k D D E,k F G D,k G O A,k J K O,k I T Q,k B D F]), ([P D F G,N K M Q,N D J M,N E F G,N J O R,N J O T,N D O S,N D J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B F D,k E B S,k G F B,k G T R,k I E R,k B F B,k F G D,k E D G,k B B D,k J D B,k I T L,k D L B,k B D Q,k F G M,k D L R,k E E Q,k G O T,k J G D]),
  ([N F G L,N D J K,N J O R,N D J M,N E F G,N J O T,N D O S,N D J Q,P F L M,P D E K,N K O R,P F G O,N E F L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J S T,k J T T,k A M E,k B F D,k D T L,k E B S,k D J D,k D B I,k B F B,k K E M,k K E O,k D D E,k E J B,k E J E,k D I Q,k I F Q,k I K G,k I G B,k I T Q,k K E J]), ([N I J O,N B O R,N D O R,N D J M,N J O T,P D E F,P F G L,N K M Q,N F J M,N J O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k B F D,k E G F,k A A I,k A T Q,k D J D,k D M S,k I E R,k B Q Q,k I T Q,k I T O,k B F B,k A F T,k B L A,k A T O,k E F M,k G D L,k I G F,k I G R,k I I B,k I I J,k G I A,k B K T,k E J E,k F D R,k D M A,k J G D,k A E D,k D D K,k D F D,k D D R,k A J L,k E O F,k G T E,k E L E,k G T I,k E G T,k F I A,k F I R,k B S S,k D O L,k G A F,k B S A,k I B K,k I B L,k G T F,k G E M,k J I O,k I M T,k E E A]),
  ([P I K M,P F I M,N D O R,N J O T,P I L R,N F J M,P I J O,P D E F,N B O R,P D I M,N D J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k A S R,k A K F,k G I A,k B F D,k E B S,k E G F,k I F F,k A T Q,k D J D,k D M S,k I E R,k B Q Q,k F D R,k B F B,k I F Q,k A T O,k G S O,k D M A,k D O L,k E J E,k E M K,k D F D,k F I A,k F E B,k D D K,k D D G,k B S O,k A J K,k I K F,k I M A,k G T I,k J G D,k E F M,k I B K,k I B L,k G T F,k G E M,k J I O,k I M T,k E E A]), ([P F I L,N I K M,N D O R,P D F K,N J O T,N K M Q,P I L R,N F J M],[k A A O,k K B Q,k I K F,k I I K,k J G D,k G T E,k E G T])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N M R S,P D F I,N D O R,N E F I,N I M R,N K M Q,P F G L,N J O T,P J K M,P D F K,N I K M],[k A A G,k A A O,k J M O,k K B Q,k E G T,k B Q Q,k J B I,k G T E,k J F Q,k I I I,k I I J,k E E L,k E F Q,k G T D,k J D O,k D M O]), ([N I M Q,P F G L,N F J M,P J Q R,N J O T,P J K M,N D O R,N K M Q,P I L R,P I J O,P D E F,N B O R,N D J M],[k A A A,k A A B,k A A G,k A A M,k A A O,k J T T,k K B Q,k D K D,k D T L,k E B S,k A T Q,k D J D,k J G F,k E J K,k F D D,k I F Q,k A T O,k D E I,k D M I,k E J E,k K E S,k D D K,k K E T,k D D G,k G T B,k K F A,k F O O,k J G D,k I T R,k B K R,k E F M,k I G R]),
  ([P O R S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k K D D,k K E F,k K E K,k B F D,k D K D,k E B S,k A A F,k A A I,k A T Q,k D M S,k I E R,k B Q M,k F Q I,k B Q Q,k A E R,k E K I,k F T E,k F T J,k G A B,k B F B,k F D B,k A T O,k B Q L,k E B K,k E F A,k E K S,k E K T,k E M I,k E R R,k E S G,k K E G,k E L A,k G O B,k D L M,k E A R,k G F D,k E B G,k I I S,k B J E,k A M R,k E K J,k B F M,k E K D,k F D L,k D B S,k B K J,k K E Q,k J F T,k I F D,k E D T,k J F B,k K E R,k E J K,k K F B,k D E F,k B G G,k G T J,k G M M,k A K E]), ([P F G L,N D J M,N E F I,N A J K,N J O T,N I J O,P M Q S,P M O R,P G L M,N L Q S,N B D G,N J O Q,N F J O],[k J T T,k K B Q,k I I B,k I I E,k D E A,k E F Q,k K A T,k J D A,k J G B,k F R L,k D M O,k D D G,k G M E]),
  ([N K M Q,N I K M,P D E F,N J O T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J T T,k K B Q,k D T R,k E D G,k E G S,k K F D,k B F E,k E G G,k E B S,k A A F,k B M A,k D J D,k D M S,k A R G,k J F M,k E I L,k E E T,k E G M,k E I K,k B Q B,k E R T,k F J G,k F M A,k J F A,k B L D,k B L J,k F S F,k B T D,k D E J,k G E T,k G F B,k D K A,k F D M,k F L G,k B L O,k E O R,k E K G,k F R M,k J B O,k J F E,k D E R,k E I O,k B L K,k G T O,k K F E,k D D E,k E J F,k F R L,k I M F,k D J F]), ([P J K M,N D F K,P D E G,N I K O,N J O T,N L M Q,P K M T,P K M Q,N J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J S T,k B J O,k J F F,k B F I,k A A F,k A A I,k A T Q,k D J D,k J F B,k B J S,k E I S,k F O F,k A T O,k E D L,k J D A,k E I J,k B S T,k G E S,k J G E,k E O D,k D Q G,k I G T]),
  ([N M Q S,P O Q S,N I K O,N J O T,P D E G,N D F K,N G I Q,N L M Q,N G I M],[k A A A,k A A B,k A A M,k A A O,k J S T,k E I S,k E E E,k B F I,k A T Q,k D J D,k I T J,k I T Q,k J D A,k A T O,k J F S,k D Q G,k B S T,k D J J,k G E S,k E O D,k E D J,k I O Q,k J J K]), ([N J O Q,N G I M,N O R S,N J O T,P D E G,N E F I,N D F K,N L M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k B F D,k E B S,k A A F,k A J I,k A T Q,k D J D,k I E R,k B F B,k E I L,k D E J,k G F E,k A T O,k D M A,k B M D,k A O F,k D D K,k A J B,k B M B,k D B M,k E J E,k E J F,k E B D,k E B E,k E B F,k I F Q,k I G T,k I L B,k I L S,k I M F,k B L G,k E K G,k J B S,k K F I,k G F R,k B L O,k D J B,k J A R,k D J A,k D Q A,k I M B,k G J O,k D R O,k E E K,k J I J,k I J Q,k J F S]),
  ([N D F K,N E F I,N O R S,P D E G,N J O T,P K M Q,P F L M,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k D L T,k B F D,k E B S,k A L S,k A A F,k A A I,k A T Q,k D J D,k I E R,k B M K,k A R F,k B F B,k E I L,k A T O,k B B D,k D M A,k B M B,k B S T,k D D K,k D L B,k A A R,k E J E,k E J F,k E L K,k E B F,k I O K,k I L I,k I L S,k I M F,k I M J,k B L G,k B D T,k D J G,k B L O,k D G D,k K F G,k I L Q,k I F B,k K F J,k B L D,k D R E,k E E R,k G I M,k I M I]), ([N F J R,N O Q T,N G I M,P F I O],[k A A A,k A A B,k A A G,k A A J,k E B S,k A A F,k A A I,k I L B,k E I K,k I M E,k J A J,k E E J,k B D D]),
  ([N O Q T,P M Q S,P K M Q,P F I O,N F I L,N J O T,N F J O,P D F K,N G I M],[k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k D J E,k K F L,k A A F,k A A I,k A T T,k E J F,k E I K,k F I M,k I O Q,k D D G,k J I J,k J J I,k F I J,k E I G]), ([P F J R,P M Q S,P M O R,N J R S,N E F I,N G I M,P O Q S,N F G L,P D F K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J T T,k E B S,k A R J,k A J J,k A T T,k E J F,k F I M,k D D E,k D D G,k J I J,k F G F,k E E B,k J A R,k F I G,k D M I]),
  ([P M Q S,N G I M,N O R S,N J O T,N E F I,N F G L,P D F K,N F J O,P K M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E B F,k D L T,k E B S,k A L S,k A R J,k I O J,k A A F,k B L G,k I O L,k B B B,k E I L,k B L O,k B F S,k B G A,k B E D,k D M M,k D M R,k D L S,k K F M,k B L D,k E B D,k K F O,k A R T,k A S L,k I S E,k J A R,k D L J,k D M I,k I L M,k I M B,k B D A,k E E B,k E E K,k J I J,k I J Q,k J F S]), ([N B D J,P O Q S,P Q S T,P K O R,P J K R,P B E F,N E G L,P E G I],[k A A A,k A A B,k A A M,k D E J,k E B S,k D G K,k D M S,k G A J,k A F A,k B S A,k E L G,k F R E,k E O K,k E O Q,k D S D,k J J K]),
  ([N F J R,N M Q S,P D F K,N F G L,P J O R,P K O R,N E F G,N J O T,P F I R,P I O R,N G I M,P F I O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J S T,k J T T,k B A E,k A M F,k B T E,k D E T,k D L E,k A S L,k K F L,k B F D,k I L F,k I J Q,k I O O,k A M E,k E Q L,k B B L,k B L D,k B F B,k J F S,k D Q E,k D B I,k J A G,k E B D,k D M A,k E I S,k I L S,k I O M,k K F R,k E J T,k G F A,k E D J,k E D M,k J J K,k B G S]), ([N G I M,N F J O,N J O T,N F G L,N O R S,N E F I,N E F G,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k J S T,k J T T,k D J E,k D M T,k E B F,k A M F,k D E T,k D L E,k D L T,k B F D,k E B S,k A R J,k A A F,k A A I,k B M K,k B L G,k A M E,k A M K,k B B L,k I O L,k B F B,k D O B,k E I L,k D B I,k A Q I,k B F S,k B G A,k D M A,k B M B,k D B S,k D M M,k D M R,k K F K,k K F Q,k B Q D,k E E E,k E E G,k I T J,k B I J,k K F S,k A T T,k E J F,k E L F,k I O Q,k D D E,k D D G,k B S A,k F G F,k F G K,k F I B,k F I J,k J A G,k D Q E,k E E I,k E I S,k G A J,k J J K,k E J T,k E D J,k G F A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P G I M,P D F K,N F G L,P M O R,N G K M],[k A A G,k A A L,k A A M,k J T T,k B B E,k I F B,k E R T,k F J G,k F R L,k G F B,k D D E]), ([N E F I,N F G L,N J O T,P D E F,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J S T,k K F D,k B F D,k A L S,k A R K,k A A F,k A T Q,k D M S,k B M K,k B F B,k A M F,k B T E,k E I L,k A T O,k B B D,k A M E,k D O B,k B M B,k A M R,k D L B,k D B I,k D B S,k F M A,k K F K,k K G A,k K F T,k A T S,k E Q O,k I J S,k B J R]),
  ([P O Q T,N D J K,P F L M,P D E K,P D F G,N G I O,P K M Q,N J R S,N I J O,N J O T,N G J O,N I J R,N E F G,N G I M,N D J O,N K R T],[k A A G,k A A L,k B F T,k B L D,k A A F,k J J E,k B F S,k G M F,k B O E,k E E B,k D L Q,k J A Q,k I S M,k E I O,k E I S,k B J A,k J F F,k I S B,k J K O]), ([P F J R,P D F G,P F L M,P D E K,N G I O,P K M Q,N J R S,N I J O,N J O T,N G J O,N I J R,N E F G,N G I M,N D J O,P B D J,N I O T,N F I O],[k A A B,k A A G,k A A J,k A A M,k J S T,k J T T,k B E A,k I A D,k A A F,k A A I,k A T T,k B A A,k I E R,k B D T,k B T I,k I O G,k E J T,k E D O,k D L O,k K G D,k J A G,k F G S,k D K R,k E I K,k J S K,k B E Q,k J K O]),
  ([N O Q T,P B D J,P D F G,P F L M,P D E K,N G O Q,N F I O],[k A A A,k A A G,k A A J,k A A L,k J T T,k E A I,k A A F,k A A I,k E I K,k I T K,k B E Q,k F O F,k E J T,k J K O]), ([N F G L,P K M Q,N J O T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k K F D,k K G B,k B F D,k D T L,k E B S,k A R J,k A R K,k A A F,k A A I,k A T Q,k D M S,k A G F,k A L R,k B F B,k A R F,k E M J,k F D D,k F D F,k F D G,k F D B,k D T T,k E I L,k A T O,k A G D,k B B D,k E G Q,k B F S,k A M F,k D E T,k J A G,k E J B,k D L B,k B L G,k F D M,k A M E,k A M R,k D O B,k G A I,k D D E,k D D K,k F M A,k B G A,k B L O,k I O J,k B S O,k B S Q,k E K G,k F G L,k K G A,k B D M,k B D R,k G J K,k G J O,k D L O,k D L S,k K G E,k F G S,k A R T,k K G F,k B L D,k G M F,k G M J,k D L Q,k G I E,k I S M,k E I S,k I S E,k J F F,k J K O,k E J T,k I J K,k I T I,k D R F,k E A E,k E S F,k J E R,k F S T,k G J B]),
  ([N G L M,P O Q T,N J O T,N O R S],[k A A A,k A A G,k A A J,k A A L,k K B Q,k A A F,k A A I,k B E L,k E E T,k E F K,k J I S,k J J E,k B O O,k B J S,k I T G,k B K I]), ([P O Q T,N G I M,P D E F,N J O T,N I K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k K B Q,k K F D,k B L D,k K F F,k E B S,k A A F,k D M S,k K G I,k K G G,k E I L,k I F A,k I F D,k F J G,k J F A,k J F O,k G E T,k F D M,k F L G,k E E F,k I I B,k J B O,k I I F,k D Q Q,k I A G]),
  ([N L M Q,N E F M,P E G O,N O Q S,N J O T,N F J O,P K M Q,N K R T,N G L M],[k E F E,k E F F,k J J I,k I O R,k E F T,k I B M]), ([N D J K,N O Q S,N J O T,P K M Q,N K R T,N F M O,P D E F,N J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J S T,k J T T,k K B Q,k K G G,k G G J,k K B E,k D R J,k D T M,k A A F,k B A I,k D J D,k I E R,k I F D,k B T O,k D O I,k I B D,k D J K,k A T S,k E D O,k D Q K,k J B Q,k I F E,k G F E,k D B K,k K G K,k B I A,k I M J,k J A G,k E J F,k E Q K,k D D G,k D M G,k F I I]),
  ([N O Q T,P K M Q,N J O T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k K G G,k D R I,k D T L,k E B S,k E G B,k A A F,k A A I,k D G K,k D M S,k I E R,k F D B,k E I K,k E D O,k F K B,k F O F,k G I F,k I F D,k I F E,k B E L,k E F D,k I Q Q,k B B M,k E F J,k B K Q,k B F T,k E G O,k E E J,k B J M,k I O I,k B F S,k I T K,k B K I,k J F I,k J I I,k K G L,k E J T,k A E F,k D E O,k D D G,k E Q A,k A G B,k F I J,k F E S,k D M M,k D F M,k G A I,k F R F,k B R T]), ([N I K M,N J O T,P D E F],[k A A B,k A A G,k A A L,k A A M,k J T T,k K B Q,k K F D,k K F F,k A A F,k D M S,k K G G,k K G M,k E I L,k B L D,k K G I,k K G J,k I F A,k I F D,k F L R,k E R T,k F J G,k J F A,k J F M,k J F O,k D E J,k G E T,k F D M,k B I L,k J D J,k E K G,k I I B,k I I E,k I I G,k B I S,k D K B,k D M Q,k G F T,k G M G,k F R L,k D D G]),
  ([P I K M,P D E F],[k A A A,k A A B,k A A G,k A A L,k J T T,k K F D,k B F D,k D K D,k A A F,k B F B,k E I L,k F J D,k J A D,k D E F,k E J L]), ([N G I M,N G L Q,P J K M,P J L Q,P B D J,P A D J,P K M Q,P D F I,P F I O,N E F I,P G L M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J T T,k K B Q,k B F D,k A A F,k A A I,k B J F,k B M D,k B F B,k F O F,k B M B,k F O O,k D M A,k E E B,k E E G,k F I B,k F I G,k B I J,k I A G,k G R L,k D Q O,k E K L,k E K M,k J A S,k J F E,k J G K,k E I O]),
  ([P L Q S,P F I O,P K M Q,P J K M,P D F I,P A D J,N I M Q,N O R S],[k A A B,k J T T,k K B Q,k E O J,k J B G,k J B J,k D E J,k J F F,k G R L,k E K L]), ([N J O Q,P D F I,P J K M,P K M Q,P A D J,N O R S,P B D J,N E F I,P G L M,N D J O,N F J O,P F G L,N I J Q],[k A A G,k K B Q,k G M G,k I G A,k I I B,k B F R,k I G T,k B F M,k D M O,k E I L,k D M K,k K G R,k B D G,k K G S,k E F Q,k I S K,k F O M,k B I Q])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P Q S T,P F I O,N E F I,N O R T,P K O R,P D F K,P D F I,P B D J,P J K O,P O Q S,P J O Q],[k A A G,k J M O,k J T T,k F O R,k J G S,k B Q O,k E K M,k G R L,k G R O,k J D R,k I I L,k D M O,k E E L,k G R M]), ([P F I O,N L Q S,N O R S,P D F I,P B D J,P F G L,P K M Q,P J K M,N E F I,P D F K,P J O Q],[k A A G,k A A J,k A A L,k J S T,k J T T,k A A F,k A A I,k B J F,k B M K,k E I L,k F O F,k B M B,k F O J,k B O E,k E I J,k K I A,k E F Q,k E I S,k I I Q,k J F F,k B A R,k E K L,k B A Q,k G R L,k G R Q,k A T M,k B I J,k A J F,k A T L]),
  ([N L Q S,P D G M,P E G M,P F G L,N E F I,P G L M,P B D J,P D F I,P O Q T,N I J R,N O R S,P K M Q,P J K M,P D F K,P J O Q],[k A A G,k A A L,k J S T,k J T T,k A G E,k K I B,k A A F,k F O I,k E S B,k J A E,k B T K,k D M K,k E I L,k D M B,k B I G,k J D F,k A J A,k F R T,k B I I,k F E R,k F I I,k E K M,k F R O,k A B O,k A M J,k I A G,k G S B,k D O G,k B S O,k G B D,k G R Q,k A G O,k B S A,k G R E,k F S M,k D F Q]), ([N F I L,P F G L,P G L M,P B D J,N E F I,P O Q T,N O R S,P K M Q,P J K M,N B D G,P A D J,N D J O,N F J O,N I J Q,N B D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J S T,k J T T,k K B Q,k A S E,k B T J,k D I K,k I G A,k D D G,k E B S,k F O I,k A T Q,k B M K,k E S B,k F M E,k K G Q,k E I L,k K G T,k A T O,k F O O,k D M B,k J S K,k D D K,k I L B,k I L K,k I L M,k A J A,k B O M,k D E B,k D Q T,k F R O,k B O L,k K I D,k B O R,k J A O,k J B I,k I L L,k E K L,k I L E,k G R K,k E E B,k I A G,k G S B,k D F G,k G B D]),
  ([N D J R,P F I L,P D E F,N A J K,N D J K,N B D F,N M O Q,P F G M],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k K B Q,k K F D,k K G Q,k F S G,k G F J,k A A F,k D M S,k I E R,k B Q Q,k I I R,k D A J,k D D I,k E I L,k G Q O,k A R G,k G R Q,k I L M,k I M A,k I M B,k I M F,k F M A,k D I G,k D Q T,k E F M,k E E B,k G B A,k B B E,k G B B,k D F F,k B S K,k G F A,k I A I,k D B I,k F R R,k I D L,k F S L,k G R E]), ([P F G L,N B D F,P J K M,P D E F,N D J K,P K M Q,P G L M,N E F I,P O Q T],[k A A A,k A A B,k A A G,k A A L,k A A M,k J S T,k J T T,k K B Q,k K F D,k A S E,k B T D,k D E J,k E B S,k G F I,k A A F,k F O I,k D M S,k E S B,k F M E,k J F B,k J F D,k A E E,k E I J,k E K G,k F D M,k F L J,k K I E,k I I E,k K I F,k E K L,k E K M,k J F F,k J G S,k E I S]),
  ([N B D F,P J K M,P O Q T,N D J K,N E F I,P D E F,P K M Q,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k J S T,k J T T,k K F D,k K G Q,k K I G,k D E J,k E B S,k G F D,k A A F,k B J F,k F O I,k J E T,k J F B,k D M B,k A R J,k D D E,k E I L,k E I J,k E K E,k E K G,k A M G,k D D G,k G F B,k G I D,k D B M,k A I M,k G K D,k E E B,k E J J,k E D J,k F E Q,k J F G,k A M J,k E K L,k D O G,k G R J,k G R Q,k I R E,k A I S,k D E B]), ([N G I K,P M Q S,P G M Q,N F J T,P F I K,P D E G,N D J R,P M O R,P G M O],[k A A L,k A A O,k I R E,k F M J,k A T B,k D O M,k I Q E,k G Q R,k I S D]),
  ([P M Q S,N D J R,N D F K,N F J T,N M O Q,P I M Q,N F J R,N A J K,P G M Q,P F I K,P D E G,P M O R],[k A A G,k A A O,k J S T,k J T T,k B E S,k I L O,k K I J,k F S D,k I L D,k F S Q,k J B D,k D E S,k I Q I,k G O F]), ([P Q S T,P D E G,N D J K,N I K O,N G I O,P J K O,P O Q S,N I J T],[k F O R,k J E L,k E D J,k D Q D,k G F A]),
  ([P J K M,P O Q T,N D J K,N E F I,P G L M,P K M Q,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k K F D,k K G Q,k K I I,k D E J,k E B S,k G F D,k A A F,k B J F,k F O I,k A T Q,k D J D,k B M K,k E S B,k D M B,k A B A,k E I L,k B O E,k E I B,k E I J,k A M L,k E J F,k E J G,k F O O,k F R L,k E L K,k F R Q,k B M B,k A Q I,k I L B,k I M F,k I O T,k I L S,k D B S,k A G J,k I A J,k I A K,k D B I,k D B M,k G F Q,k G F R,k D Q T,k D R O,k D R R,k I L M,k I M B,k B I J,k D G A,k D G I,k I L F,k K I L,k E I S,k J A R,k K I K,k E K L]), ([N F G M,P M Q S,P F G R,N J R S,N F G L,N E F I,N E F G],[k A A A,k A A B,k A A G,k A A M,k J T T,k D L J,k E B S,k A R L,k D J D,k I S E,k D M I,k A R T,k J A R,k E J F,k F G F,k D D E]),
  ([N Q S T,P F G R,P M O R,N F G L,N J R S,N E F I,N E F G,N E G M,N K R S,N L M Q,P O Q T],[k A A B,k A A L,k A A M,k J T T,k E I S,k B Q K,k D J D,k K I O,k J I J,k D Q T,k F G Q,k I L M,k D D E,k E J F]), ([P K R T,N J R T,N D J K,P D K R],[k B K G,k I A B]),
  ([N B D F,P Q S T,P D E G,N D J K,P J K O,P O Q S,P K O R,P F I K,N D J O,N F I L,N F G M],[k A A G,k F O R,k D D G,k D D F,k F I B,k G F B,k E D J]), ([P D J R,P D E G,N D J K,N D J O,N F I L,N F J O,N E G M,P K M Q,P O Q T,P M O R,N F G L,N E F I,N E F G,N G I M,P J L O,N D J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J T T,k A L B,k A L E,k D I K,k A O I,k A L I,k D L T,k B T D,k D E J,k A A F,k B M D,k D J D,k D M S,k K G Q,k E Q E,k A E S,k E K M,k B M B,k A L T,k D M B,k E L B,k J G M,k J G O,k J G R,k K I R,k G T S,k B O B,k D R R,k J J E,k B E B,k B I J,k E I J,k D L R,k K I Q,k J G S,k J J I,k J J K,k D R A,k D K M,k I I D,k K I S,k E J F,k I L F,k I L S,k I O S,k K I L])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N F J T,P G M O,P M O R,P F I K,P Q S T,P O Q S,N D J K,P D E G,N G I O,N I K O],[k A A A,k A A B,k A A G,k E B S,k I O T,k J E L,k K I L,k D Q D,k D K M,k G F A,k J J K,k I R E,k I Q D]), ([N F G M,P Q S T,N D J R,N D J K,N F I L,P M O R,P D E G,N F J R,N E F I,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J T T,k A M I,k D I K,k D L I,k E B S,k A R L,k A A F,k A A I,k B M D,k D J D,k K G Q,k I L B,k D M G,k D M J,k D O B,k B M B,k D M B,k J A J,k B I J,k A S B,k I L S,k E I J,k I L F,k K J A,k E J G,k D D E,k D D G,k G F B,k G R J,k I R E]),
  ([P Q S T,P D E G,N D J K,N I J R,P O Q T,N F G L,P M O R,N F J R,N J K M,N D J R,N E F I,N E F G],[k A A B,k A A G,k A A J,k A A L,k A A M,k J T T,k G G K,k A R J,k A A I,k J A D,k D J D,k I F B,k K J B,k D M B,k G G O,k I L M,k D D E,k A O O,k D Q T,k E J G,k F Q G,k J A J,k J J E,k D R D,k D O T,k I Q D,k G F A,k I R G]), ([P F G M,P D E G,N D J K,P F I K,N O R S,P O Q S,N I J R,P O Q T,N F G L,N F J R,N J K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J T T,k B Q E,k G G K,k G G O,k E B T,k A A F,k D J D,k I F B,k D D E,k E I L,k E J G,k I L M,k A O O,k D Q T,k D R F,k J A J,k J I J,k D J O,k D O T,k F M K,k I Q I,k E J J,k G F A,k I R G,k D E E,k G O D,k G O Q,k F R L,k E S D]),
  ([P B D F,N D J R,P M Q S,P I M Q,N F J R,P G M Q,P F I K,P D E G,P M O R,P J K R,P G M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J S T,k J T T,k E B S,k A A I,k D J D,k I M D,k E J D,k I L B,k E J G,k D I T,k K I J,k J A J,k I L D,k J B D,k E S D,k F R L,k K I K]), ([P O Q T,N D J K,N E F I,P D E F,P K M Q,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k J S T,k J T T,k K F D,k K G Q,k K I M,k D E J,k D R I,k E B S,k G F D,k A L S,k A A F,k D M S,k I E R,k D M B,k K G O,k A K R,k I F B,k I F D,k D O B,k E I L,k A R G,k E K I,k F D O,k F L I,k A M E,k A R J,k A R R,k A O F,k D B I,k D M E,k D B M,k G G K,k B F K,k K I T,k G Q O,k G Q S,k I M J,k K J D,k B Q K,k E I S,k K J E,k A R L,k D L I,k D L J,k D M I,k I R L,k K J F,k D D E,k D D G,k G F B,k G R J,k I R E]),
  ([N B D F,P M O Q,N E F G,P F I K,P K Q R,N D J K,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k D D E,k D I J,k E B S,k A A I,k A I O,k G E T,k F G F,k F O F,k J A J,k G G Q,k D M G]), ([N D J K,P G L M,N E F I,P K M Q,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k K G Q,k K J G,k D L T,k E B S,k G F D,k A L S,k A A F,k A A I,k D J D,k I E R,k B M K,k D M B,k E I K,k E D O,k B M J,k E S F,k F O F,k I F B,k I F D,k I F E,k A M E,k K J I,k A M G,k D M E,k D B I,k E J B,k E J F,k E J G,k F S S,k D B M,k I L B,k I M K,k G G L,k J A I,k J A J,k G I O,k D I T,k D O T,k D R E,k I M D,k G F A,k D R Q,k I R G,k F M K,k I Q D,k J I J,k J J I,k E I T]),
  ([P B D J,P D J K,N E F I,N O R S],[k A A A,k A A G,k A A J,k A A M,k J T T,k A A I,k E J R,k E J T,k I F I,k I T K,k E E K,k D M K,k I J Q]), ([N J K R,P I O R,N E F I],[k A A A,k A A J,k A A M,k A A I,k I J Q,k I T K,k D M K]),
  ([N Q S T,N D K O,P D F I,N G I M,N E F I,N K R S,N I J R,N J R S,N L O Q],[k A A G,k A A L,k E I T,k A A F,k J I J,k B O B,k E E B,k E I S,k G K Q,k J A R,k D M I]), ([N G I K,N I J R,N E F I,P K M Q,N E G L,P D J K,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J S T,k K J K,k B A T,k E B S,k E G A,k A L S,k A A F,k A A I,k D G K,k D M S,k I E R,k B M K,k F J J,k J A E,k G A K,k D Q K,k E I L,k A E F,k E D O,k B M J,k I F B,k I Q O,k D M B,k D O M,k I F D,k B M B,k I F E,k D F R,k G A J,k B S F,k D D E,k D E T,k D D G,k D M E,k B S A,k F G O,k F I B,k J A I,k F R E,k B B I,k E D J,k A B S,k E O M,k E E K,k E Q F,k K J L,k A L D,k E O O,k E O Q,k E Q E,k E D M,k K J M,k E L L,k J J I,k J J K,k E E E,k E I J,k F I I,k I T B,k D G G]),
  ([N I M O,P Q S T,P K M Q,P D J K,N E G L,N E F I,N O R S],[k A A A,k A A B,k A A G,k A A M,k J S T,k D M G,k K J K,k E B S,k A L S,k A A F,k D G K,k D M S,k I E R,k F J J,k D Q K,k A E F,k E D O,k I F B,k I F D,k I F E,k B D D,k D O T,k D E T,k D D G,k E E K,k G A J,k F I I,k K J L,k B S A,k E E E,k F R E,k J J I,k E O Q]), ([P Q S T,P D F G,N E G L,P K M Q,P D J K,N E F I,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k J S T,k K J K,k K J Q,k E B S,k A L S,k A A F,k A A I,k B M K,k F J J,k F G F,k F G G,k D Q K,k E I L,k J A J,k I F D,k B I K,k B M B,k I T I,k E I J,k D E T,k B I J,k J E L,k K F R,k F G K,k D Q D]),
  ([N K R S,P D F I,P M O R,N G I M,N E F I,P O Q S,N I K R,P M Q S],[k A A L,k J B D,k J I J,k D M I,k E E B,k F I G]), ([N B D F,P G L Q,N K M Q,P M O R,N D F G],[k A A B,k A A L,k A A M,k D D E,k A T Q,k I I J,k A T O,k F I K,k D D K])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P B D F,P E I M,P D E I,P M O R,N A J K],[k A A B,k A A L,k A A M,k J T T,k D J D,k F R L,k E J F,k G F R,k I M F]), ([N I O R,P O Q S,N E F I,P D E F],[k A A B,k A A G,k A A J,k A A L,k A A M,k J T T,k K B Q,k D M L,k K F D,k K G Q,k A A F,k A T Q,k D J D,k D M S,k I E R,k D R T,k E E K,k J B J,k D M B,k K G O,k E I L,k A T O,k A G I,k B B M,k B B Q,k I F I,k A R G,k F D O,k B I J,k B M D,k B E L,k A Q D,k B J E,k F M A,k E B F,k B I K,k B M B,k A Q S,k F F I,k A Q G,k B D D,k A Q M,k B B E,k I F B,k A Q I,k E R T,k F J G,k F O J,k D B S,k D E J,k G F B,k K J J,k F F L,k E K G,k I D I,k D B M,k K K A,k D D K,k K J T,k F I K,k E F Q,k I I K,k J D R,k D D G,k D M O,k K I A,k G M G]),
  ([N K M Q,N B D F,P O Q S,P J O R,P I O R,P M O R,N E F I,N I K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k J T T,k K B Q,k B G J,k E D G,k E G S,k B F E,k E G G,k B L S,k B M A,k A T Q,k B G G,k F J G,k B G L,k E G M,k A T O,k D M I,k B T D,k D E J,k G F B,k D M K,k D D K,k E O R,k K J T,k F I K,k I I K,k D D G,k F I G,k G R L,k E K L,k E K M,k J F E,k J G I,k J B E,k E F Q,k J D L,k J G Q,k D M O,k G M E]), ([P G L M,P F G L,P K M Q,N E F I,P D E F],[k A A M,k J S T,k K J J,k I F D,k F J J]),
  ([P M O Q,N B D F,N E F I,P J K R,P O Q S],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A F,k A A I,k F O D,k F O G,k J I J,k I E R,k D M B,k F J O,k E D O,k F M K,k I F E,k J A L,k D D G,k D M G,k G G Q]), ([N B D F,P O Q S,N E F I,P D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K F D,k K G Q,k K K B,k E B S,k A L S,k A A F,k A T Q,k D M S,k D M B,k K G O,k K J L,k E I L,k A T O,k A R G,k F D O,k K K F,k D D K,k F M A,k E B F,k B O E,k E E T,k E I K,k K K D,k K J G,k K K E,k F J O,k A M F,k A R J,k D D E,k K G A,k A M E,k D D G,k F G F,k K J R,k K J O,k E I S,k F G I,k K J S]),
  ([N G L M,P B D F,N E F I,P J K R,P O Q S,N O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J T T,k B Q E,k D L T,k E B S,k A A F,k D J D,k I E R,k E J B,k B E L,k E E T,k E J F,k E J G,k E D O,k E F K,k F O F,k J I J,k I L B,k I F E,k E S D,k I Q I,k D I R,k F R L,k F S F,k J A I,k G O E,k D E Q]), ([P O Q S,N E F I,P D E F],[k A A B,k A A G,k A A L,k A A M,k J T T,k K F D,k K K B,k K K G,k A A F,k D G K,k D J D,k K J L,k E I L,k A E F,k E J F,k K K I,k E J T,k I M F,k K J J,k D J F,k D K J,k F R L,k E R T]),
  ([N D J K,N E F I,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k K G Q,k K K J,k D R I,k E B S,k G F D,k A A F,k A A I,k D J D,k I E R,k D M B,k E I J,k E D O,k B M A,k F O F,k J I D,k K J J,k I F E,k B E L,k D A O,k D I E,k D Q K,k E F B,k E F D,k A M G,k D M E,k E F I,k A D I,k A F J,k G F E,k D B M,k I T A,k J A I,k D B K,k E R Q,k G D M,k G S G,k I L B,k E L B,k K I R,k E J F,k J J F,k D D G,k E F L,k F I D,k G G Q,k J A T,k D M G,k J G L,k E F T,k J D T,k I B J,k G T T]), ([N G L M,N I K Q,P I L O,P D J K,P D F I,P F I K,N O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T T,k E B S,k A A F,k A A I,k I E R,k B E L,k D I E,k E F B,k E F I,k A F J,k I T A,k J A I,k J A K,k G D M,k F I E,k E L B,k J J F,k I A A,k E F L,k J A T]),
  ([N E F I,P D E F],[k A A B,k A A G,k A A J,k A A L,k A A M,k K F D,k K G Q,k K K J,k K K K,k A A F,k A A I,k D G K,k I E R,k D M B,k K J K,k E I J,k E D O,k A E F,k B M A,k F J F,k J I D,k I F E,k A M I,k D D G,k D M E,k F I D,k K K L,k I F D,k A M E,k D D E,k J O D,k K J R,k J A I,k E I T]), ([N F G L,P D J K,N E F G,N O R S,P J O R,P E F I,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J T T,k B T E,k D E T,k D D E,k D T L,k A A F,k A A I,k F R I,k G A I,k E I L,k E O I,k E J S,k E J T,k I F B,k I G I,k I T I,k I T K,k E E B,k B D K,k E S F,k J E R,k D L L,k F S T,k G J D]),
  ([P D J K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k K F D,k K K M,k D R I,k D T L,k E B S,k A A F,k A A I,k I E R,k B Q Q,k A G F,k F D D,k F D F,k F D B,k E I L,k E D O,k A G D,k E G Q,k F J G,k J A G,k E J B,k E A L,k E A O,k K K O,k I F D,k B E L,k B E O,k E E T,k E F E,k B B M,k E F M,k E E K,k F E O,k I T G,k F D K,k E J T,k F J O,k G A I,k B M M,k J I J,k B R T,k D F A,k E F G,k E F I,k J A I,k A T F,k D F J,k D F E,k F R F,k F E A,k E O Q,k I I O,k J J I,k E F T]), ([N O Q S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k J T T,k K G Q,k K K M,k K K Q,k D T L,k E B S,k A A F,k A A I,k K G O,k A G F,k D E J,k G E T,k G F D,k F D F,k F D B,k E I J,k A G D,k E K I,k I E T,k D O B,k F O F,k J A J,k E J B,k G J K,k G G R,k B D D,k B G D,k D D L,k B D B,k A T F,k D L I,k J A I,k G G O,k E F I,k D D E,k I F G]),
  ([P M O Q,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J S T,k J T T,k K F D,k K K M,k K K Q,k K K R,k D T L,k E B S,k A A F,k A A I,k B M A,k A G F,k G E T,k G F D,k F L E,k F O A,k F O G,k J I J,k F D F,k F D G,k F D B,k B L T,k A G D,k D O B,k D B T,k K B E,k J E D,k D L D,k J A F,k E J B,k A R I,k D D L,k I R F,k I J D,k J K O,k E F K,k D D E,k I F G]), ([P M Q S,P I M Q,P F G K,P D F G,N I J R,P B D J,P G M Q,N K R S],[k J T T,k J A R,k I S J,k E K L,k G R F])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N J K M,N E F G,P D F G,N D J O,P O Q S,N I J R,N D J K,P D E G,N I J T,N G I Q,P M O R,N G I K,P F L M,P D E K],[k A A A,k A A B,k A A G,k A A O,k J S T,k J T T,k D E K,k D K K,k G G O,k A G A,k J K O,k B A T,k D K F,k G K A,k A A F,k B M B,k D L K,k K K S,k B D F,k I R F,k I Q O,k B E T,k B O E,k J E D,k D L B,k F G O,k K K T,k E I S,k J E L,k B D K,k D L L,k G I S,k G R I,k K I L,k E K M,k J D D,k J G S,k I S O,k G M F,k D L Q]), ([N J R T,N G I S,P D F G,N D J O,N E F G,P O Q S,P Q S T,N I J R],[k J G S,k J D G,k G M F,k B D O,k D L Q]),
  ([P Q S T,N E F G,N I K M,P D F G,P M O R,N D J O,P O Q S,N I J R,N G I Q,N D J K,P D E G,P J K O,N I J T,P J Q T],[k A A B,k A A G,k A A L,k A A O,k J T T,k B Q J,k F O R,k J E L,k B L M,k D E J,k G F B,k B M D,k F Q I,k B Q I,k B D K,k E K O,k E D J,k B M B,k D L L,k G T Q,k F G T,k K L B,k B F A,k E K M,k D L R,k G R I,k G R T,k B E T,k G G F,k A S K]), ([P G M Q,N I J T,P M Q S,N G K R,N G I K],[k A A O,k J S T,k I S J,k I R F,k J E D]),
  ([P D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J M O,k J T T,k K F D,k K G Q,k K K M,k K K Q,k K K R,k K K S,k B F D,k D T L,k E B S,k A A F,k A T Q,k I E R,k B Q Q,k B F E,k K G O,k A G F,k A L R,k D E J,k G E T,k G F D,k B F B,k E M J,k F D E,k F D F,k F D G,k F D B,k B O E,k E B J,k E E T,k E I K,k E I L,k A T O,k E G M,k A G D,k A G M,k E K I,k A S T,k D T R,k B B D,k E G R,k I F A,k B L B,k A M R,k E J B,k E J J,k E A E,k D L B,k E K J,k A M E,k D E T,k B S Q,k D D E,k A R I,k B S O,k E L D,k G O A,k B S A,k K L A,k B J D,k E R T,k K L D,k E I S,k J F F,k E K L,k G R F,k G S B,k K L E,k D E D,k D L J,k G R S,k G G F,k D Q T,k F R O,k G B D]), ([P M O R,P F G M,N G I K,N F G L,N Q S T,P B D J,P I M O,P A E J,P J K M,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J S T,k J T T,k K L F,k A S D,k A I T,k E B S,k A A I,k B M D,k E R T,k F G R,k D B B,k D B E,k F G F,k F O F,k F O O,k E F S,k J A D,k E D G,k G G F,k I A L,k J F F,k F R O,k E K L,k E R J,k G R G,k G R Q,k G S B,k I E F,k D G S,k G B E,k G B F,k D B O,k B S F,k D F T,k F R S,k I S L,k F S K,k D G Q,k G R E,k I D K]),
  ([P K M Q,P D E O,P D E K,N F G L,P I K O,P B F I,P O R S,P B D J,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A O,k J S T,k K L F,k E B S,k J F B,k D B B,k D B E,k E S E,k F K I,k K A B,k A G S,k G A E,k A Q A,k B S F,k F T O,k F Q O]), ([N K M Q,N G M O,N B D G,P G L R,N M O R,N D J O,N E K M,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M O,k J T T,k K B Q,k K L F,k E F R,k D D Q,k E D G,k B F D,k E B S,k B E E,k B Q Q,k D B B,k D B E,k G K K,k B F B,k G K G,k B B I,k F K J,k I D F,k D E F,k J E M,k E B O,k I R I,k I T O,k D E A,k E S E,k G O M,k F T L]),
  ([P F G M,N D J O,N Q S T,P D F G,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M O,k J S T,k J T T,k K B Q,k K L F,k G K B,k G G O,k B F D,k B T D,k D E J,k E B S,k G F I,k A I O,k G F B,k G K A,k A A I,k B Q Q,k F G R,k D B E,k B E E,k B J F,k B F B,k A B D,k A D S,k A D T,k F G F,k F G G,k A I M,k F O F,k B E F,k A B K,k G F G,k E J J,k B E R,k B B E,k B E G,k A Q I,k B D J,k E E B,k E E S,k D B S,k E E L,k K L G,k G J T,k B I E,k E F R,k J E F,k F O S,k D T G,k B M O,k E D K,k K L J,k G K D,k K A B,k D G E,k D B M,k K L I,k I D J,k A I K]), ([N D E I,P K M Q,P M Q S,P A E J,N F G M,N E J K,P D G I],[k A A B,k A A G,k A A J,k A A M,k A A O,k J S T,k A G L,k A A F,k D B M,k G A E,k I E R,k D B J,k D G A,k E D O,k I E E,k I A S,k E R J,k J F F]),
  ([P J K M,P D E I,N G I K,P B D J,N F G M,P K M Q,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J S T,k J T T,k K L F,k J F F,k D A R,k A A F,k A A I,k B J F,k D B E,k E K L,k E R S,k F O F,k J A E,k K A B,k D T I,k E B J,k E D K,k I A M,k F O S,k G Q T,k E I L,k I R E]), ([N J K M,N G I K,P O Q S,N B D G,N E J K,N D J K,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k K L F,k G G S,k E B T,k A A F,k I E R,k B Q Q,k D B B,k D B E,k D E A,k E D O,k F K I,k F K J,k I A Q,k J A G,k E B J,k B A M,k J I J,k E B O,k J E D,k I R D]),
  ([P D E I,P K M Q,P D F G,N D J K,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k J S T,k J T T,k K L F,k B F D,k D E J,k E B S,k G F F,k G F I,k A I O,k G F B,k A A F,k D B E,k B F B,k F G F,k A I M,k D R L,k D T D,k A O S,k E J J,k J A G,k D B S,k A I A,k K L O,k B J F,k J F B,k K A B,k E K G,k E D J,k F O R,k E I S,k K L K,k K L M]), ([N Q S T,P K M Q,N D E I,N D J O,P D F G,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k J S T,k J T T,k K L F,k K L K,k B T D,k D E J,k E B S,k G F I,k A I O,k G F B,k A A F,k D B M,k G A E,k I E R,k E J A,k A B D,k A D S,k A I M,k B A S,k D T D,k B S F,k D G A,k A O F,k A D Q,k A B K,k I R M,k F K R,k A B J,k E I S,k E L G,k K L L]),
  ([P K M Q,N D J K,P D F G,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J S T,k J T T,k K L F,k K L Q,k D E J,k E B S,k G F I,k A I O,k G F B,k A A F,k A A I,k I E R,k D B B,k D B E,k D B L,k D B M,k D B O,k G A E,k A D S,k E Q J,k F K S,k A O F,k A F F,k B S F,k D F T,k G A S,k B B G,k D G M,k A B G,k A Q I,k D B S,k A I A,k I A Q,k F O F,k J F B,k E E B,k E K G,k E L I,k G K E,k K L R,k I D E,k F O M,k J G S,k E A G,k E L J,k I E G]), ([N D E I,P B F I,P D E K,N F G L,N K M Q],[k A A G,k A A J,k A A L,k K B Q,k D B M,k G A E,k I D I,k B S F,k E M Q,k F Q O])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D J O,N D J M,P D E K,N G I M,P D E I,N E I K,P O R S,P A D J,P B D J],[k A A A,k A A B,k A A G,k A A J,k A A O,k J M O,k J S T,k J T T,k K B Q,k K L F,k E Q B,k B F D,k E B S,k B Q Q,k E K I,k F T E,k D B B,k D B E,k B F B,k E M I,k F K F,k F K G,k D F I,k I T O,k I T Q,k E G R,k E B O,k I B O,k I B R,k I T M,k G E O,k D S G,k E E G,k G M D,k J G D,k B K R]), ([N D J K,P D F G,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M O,k J T T,k K B Q,k K L F,k K L S,k B F D,k B T D,k D E J,k E B S,k G F I,k A I O,k G F B,k A A F,k B Q Q,k D B E,k B L S,k B M A,k B F B,k A D T,k F G B,k F G D,k F G F,k F G G,k J M B,k A I M,k E D G,k E D J,k G F G,k E G M,k J J R,k E J J,k F I A,k J A D,k B G E,k A Q I,k E K D,k D T G,k D G E,k E I L,k F G J,k D B S,k J E M,k K L T,k F E L,k K M A,k G J T,k G K A,k G K K,k I D F,k D E F,k E B O,k I R I,k I T O,k D E A,k E S E,k G O M,k F T L]),
  ([P B D J,N G I M,N G I O,N D J O,P D E I,P D J K],[k A A A,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K B Q,k K L F,k A E Q,k A A I,k B Q Q,k E J T,k D B E,k E B A,k I T G,k I T J,k I T K,k E K R,k E B O,k I B R,k I B T,k G J R,k G S J,k E E D,k E E K,k F Q I]), ([P O R S,N D J O,P D E I,P D J K,N G I M],[k A A A,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k K B Q,k K L F,k A L A,k F Q I,k B Q Q,k D B E,k E A S,k E E D,k B M S,k G J R,k F J O,k I T G,k I T J,k E B O,k I B R]),
  ([N F L Q,N B F G,P D F G,N D K M,N J K M,P O Q S],[k A A A,k A A G,k A A J,k A A L,k A A O,k J M O,k K B Q,k K L F,k K M B,k E B T,k A A F,k E B Q,k D B E,k F G F,k G E R,k I T G,k F J O,k J I J,k E B J,k E E T,k I A Q,k G I K,k A Q L,k A F F,k F F K,k D G Q,k J A O]), ([P L Q R,P F L Q,N D J O,P D E I,P O Q S,P D E J,P D J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k K L F,k A L A,k E B S,k E G B,k A A F,k G K L,k I E R,k I J T,k D B B,k D B E,k E A Q,k I F B,k E D O,k F J O,k F K I,k I E D,k K M E,k J I I,k J I J,k J A G,k F F K,k E I L,k B A O,k E E B,k I B F,k F E Q,k F F G,k I B R,k J J K,k J A R,k E I S]),
  ([P J K R,P F L Q,N D J O,P D E I,P D E J,P O Q S,P D J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k K L F,k A L A,k K M G,k E B S,k E G B,k G K L,k F J O,k D B B,k D B E,k E A Q,k B O I,k I F B,k J I I,k J I J,k F K I,k B O J,k B A O,k E E B,k I B F,k G J R,k A Q L,k F F G,k I B R,k F F K,k J J K,k J A R,k E I S]), ([N D J O,P D E I,P O Q S,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k K L F,k K M B,k D K D,k D T L,k E B S,k G K A,k A A I,k B Q Q,k D B E,k A K S,k G K L,k A G Q,k F G E,k A L K,k I F B,k E G R,k K M D,k K M E,k G A K,k E E K,k K M F,k K M G,k K M I,k E F M,k B K A,k E B A,k I J Q,k I T K,k I G J,k D G J,k I B T,k B S F,k G S J,k F R G,k E Q G,k A B S]),
  ([N O R S,P E I O,P D E I,P D J K,N J K R,N G I M,P D J O],[k A A A,k A A G,k A A J,k A A M,k A A O,k J M O,k J T T,k K B Q,k K L F,k A K D,k D T O,k E D D,k E G J,k A A F,k A A I,k B Q Q,k I T G,k A G G,k D B B,k A G R,k J I Q,k E I L,k F E S,k E F M,k F K F,k F F Q,k B K B,k I T I,k E G Q,k I G J,k B D D,k E K G,k E E K,k G A K,k G S J,k I E J,k B S F,k E Q G,k D G J,k A B S,k F R G]), ([N J K R,N G I M,P D E I,P D J O,P D J K,P D E J,P F L Q],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k J T T,k K L F,k A G T,k D T O,k E D D,k E G J,k A A I,k I J T,k I T J,k A G G,k D B B,k D B E,k F F Q,k J I Q,k I T K,k E F O,k I B R,k A Q R,k B K B,k I B T,k I D O,k I D A,k K M K,k F F A,k F Q I,k E A M,k E E D,k G K O,k F K E,k E A R,k E J R,k F F D,k G A K,k J J A,k B S F,k E E G,k G S I,k I E I,k E Q G,k D G I,k A B S,k F R G]),
  ([P E J K,P A B F,N G I M,P D J O,P O R S,P D E J,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J S T,k K L F,k A I E,k F F G,k G S T,k D T L,k E B S,k F F A,k F J T,k D B B,k D B D,k F G A,k E Q I,k B J L,k F K F,k A B T,k J J J,k I T Q,k F R G,k E E G,k D G I,k I E M]), ([P O R S,N G I M,P D J K,P D J O,P D E J,P D E I,P F L Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J M O,k J T T,k K L F,k A I E,k K M L,k B F D,k E B S,k A A I,k I E R,k F J T,k B Q Q,k D B B,k D B E,k F G A,k E J T,k B F B,k B L A,k E Q J,k A R E,k I E O,k G A K,k B B D,k I D D,k E F M,k D F R,k I D S,k I D R,k B S F,k E E S,k A B G,k K M M,k D F O,k I D A,k F T I,k G T L,k E Q I]),
  ([N G I M,P F L Q,P D E J,P O Q S,P D E I,P D J K,P D J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k K L F,k K M L,k K M O,k E B S,k A A F,k I E R,k D B B,k D B E,k F J O,k E I L,k E D O,k F K I,k J I J,k B M D,k F J G,k J A G,k E B J,k E E B,k B M B,k I A Q,k F E Q,k A Q L,k F F B,k F F G,k I B R,k F F K,k E A Q,k J A R,k J J K,k E I S]), ([P G I M,P D J K,P D E J],[k A A G,k A A J,k A A L,k A A M,k K L F,k A A I,k I F B,k D B B,k B J F,k F F A,k F K K,k F J K,k I A E,k B G E,k E D J]),
  ([P J K M,N F G L,P D F I,N G I K,P D J K],[k A A A,k A A B,k A A G,k A A L,k J S T,k B F D,k D T L,k E B S,k E O I,k E T J,k F J J,k B F B,k G A K,k E D G,k B S F,k F I A,k F R G,k D G E]), ([N F L M,P D J K,P O Q S],[k A A A,k A A G,k A A J,k A A L,k A A O,k K B Q,k A A F,k A A I,k B A L,k E B J,k E B K,k J I J,k F Q I,k F J O,k E B M,k I T G,k B O O])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P D J O,P E J K,P D E J,P O Q S,P D F I,P K M R,P A B F,P D J K,P F L Q,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k K L F,k K M R,k K M T,k A Q L,k E M M,k F F F,k F F G,k E B S,k A A F,k D B B,k D B E,k K M M,k K M Q,k F F K,k J I J,k F K I,k F K O,k E I L,k F Q O,k E E B,k B M B,k F I G,k F F B,k D G I,k E A Q,k J A R,k J J K,k E I S]), ([N J K M,P J K R,P D F G,P O Q S],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k K B Q,k K L F,k B J L,k K M B,k E B T,k A I O,k A A F,k I F B,k D B E,k E J T,k F J O,k K M T,k F G F,k G E R,k G A K,k J I J,k F K O,k I A Q,k E E B,k E E T,k A Q L,k E M M,k F F G,k I F D,k F F K,k A F F,k B S F,k J A O,k D G Q,k K O A,k A L A,k G K E,k K M I,k E A Q,k F Q O,k J J K,k D G I,k E I S,k J A R]),
  ([P J K M,P D F I,P D J K,P D E J],[k A A B,k A A G,k A A J,k A A L,k K L F,k F F A,k D B B,k I A E,k I A F,k K M S]), ([P F I M,P I M O,P D E J,P E J K,N G I M,P K M R,N E K R],[k A A J,k A A M,k A A O,k K L F,k I F M,k D B D,k F F D,k I E I,k J J A,k E E G]),
  ([P I M O,N D E I,P E J K,P D E J,N G I M,P K M R,N E K R,P D J O,N J K R],[k A A A,k A A G,k A A J,k A A M,k A A O,k J M O,k J S T,k K L F,k A Q Q,k K O E,k I T I,k A A F,k D B Q,k G A E,k B Q Q,k I K A,k I T J,k D B B,k E F A,k E I L,k A T K,k D G I,k I B B,k F J T,k E A K,k B S F,k I E B,k F Q O,k E M L,k G A D,k E A R,k E S G]), ([P D J O,P D E J,N J K R,P E J K,P K M R,P D J K],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k K B Q,k K L F,k A I B,k K M R,k E G J,k A A I,k B Q Q,k B M J,k I T J,k I T G,k D B B,k D B D,k F F Q,k I T K,k B K B,k B D I,k E B O,k E F M,k B D K,k K M L,k I G J,k G A E,k K O F,k B S F,k D G B,k B D D,k E E B,k E E D,k E S F,k J E R,k F Q I,k I B I,k E E K,k F T A,k I E J,k F Q O,k D G J]),
  ([N I M O,N D E I,P A B F,P D E J,N J K R,P F G O,N G I O,N G I M],[k A A A,k A A J,k A A L,k A A M,k A A O,k K L F,k E E B,k E E D,k A A I,k D B B,k F Q I,k E S F,k I T K,k J E R,k E E K,k I B I,k I J Q,k F T A,k D G J,k F Q O]), ([P D F G,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J M O,k J S T,k K B Q,k K L F,k K M B,k E B S,k A I O,k A A I,k B Q Q,k D B E,k K M T,k F G E,k G E R,k E G R,k A G T,k K M R,k K O D,k E A M,k I A Q,k K O B,k B K A,k E B A,k I T G,k I T J,k I T K,k K O G,k I G I,k F F Q,k E B O,k E F M,k J J T,k A L A,k G K A,k K M J,k B D F,k B D K,k I B R,k I G J,k E A R,k G A E,k A F F,k B S F,k D G A,k D G B,k D G R,k G K B,k K O I,k G K E,k I E K,k D G I,k E F R,k F Q O,k E S G,k E M O,k G A D,k J F K,k I D T]),
  ([P D E J,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J M O,k J S T,k K B Q,k K L F,k K O J,k A A F,k B Q Q,k A D R,k D B B,k D D E,k D D F,k I A F,k F K M,k F F A,k I F D,k B E M,k E E T,k E F M,k J I J,k I T G,k F F F]), ([P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K L F,k K O J,k K O K,k D R I,k D T L,k E B S,k A A F,k D G K,k I E R,k A D R,k D B B,k A D T,k D B R,k A R F,k G A G,k D D E,k D E J,k A O Q,k A F E,k A F J,k B S K,k D I B,k D I E,k F Q T,k F K T,k I F D,k D I F,k F J G,k G J G,k I E L,k E I L,k E M R]),
  ([P F G L,N K R T,N L Q S,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K L F,k K O L,k A A F,k A A I,k I E R,k I G J,k D B B,k E I J,k E D O,k E F Q,k B M A,k F L D,k I S T,k J J I,k I B B,k E F E]), ([P E J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J S T,k J T T,k K B Q,k K L F,k K O L,k D T L,k E B S,k A A F,k A A I,k I E R,k A D R,k D B B,k D B E,k A R F,k E I J,k E D O,k F K I,k B M A,k F L A,k F L D,k J I D,k J A J,k I F B,k I F E,k D B T,k B D D,k D I D,k D D G,k A I A,k E E I,k G A G,k I T K,k F F E,k A Q L,k E J T,k E M M,k F F G,k F K L,k F F K,k G A K,k J A O,k K O M,k A F F,k B S F,k D F S,k D G Q,k I R A,k B A O,k E I T,k I B E,k J J I,k E E E,k F E R,k F I I,k F Q O,k D G G]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A L,k J T T,k K L F,k K O L,k K O O,k B F D,k E B S,k A A F,k A A I,k D B B,k D B E,k D B F,k B F B,k E I J,k F K I,k I A E,k I A F,k F K Q,k F L D,k F O F,k J A J,k D J L,k D T D,k I B A,k I A Q,k E J J,k B D D,k B A K,k D G M,k E E I,k E B L,k A F F,k I T K,k J A I,k G A K,k B B O,k E J T,k D D T,k G G S])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have he10 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2.main
