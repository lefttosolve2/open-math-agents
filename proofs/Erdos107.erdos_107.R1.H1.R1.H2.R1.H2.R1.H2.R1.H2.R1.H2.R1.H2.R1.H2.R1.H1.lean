import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2125 original clauses, 401
learned clauses, 12692 unit-propagation hints, max 90 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [N K M O,N F J M], [P K M O], [P E G I]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2T A B D E, .m3T A B D E, .m1F A B D F, .m1T A B D F, .m2F A B D F, .m3F A B D F,
  .m3F A B D G, .m2F A B E G, .m3F A B E G, .m1T A B E I, .m3T A B E I, .m3T A B E J, .m2T A B G I, .m3F A B M O,
  .m3T A D E J, .m1T A D F G, .m1F A D F J, .m3T A D F J, .m1F A D F M, .m3F A D F M, .m1F A D G J, .m3F A D J M,
  .m1T A E F G, .m3T A E F G, .m3T A E G I, .m3F A E G J, .m2F A F G J, .m1T A F G O, .m3F A F J K, .m2F A F J M
]
private def sp1 : List (OrigSpec) := [
  .m3F A F J M, .m3F A F J O, .m3F A F K M, .m3F A F K O, .m3F A F M O, .m1T B D E F, .m3T B D E F, .m1T B D E G,
  .m2T B D E G, .m3T B D E G, .m2T B D E I, .m3T B D E I, .m3T B D E J, .m3T B D E M, .m1T B D F G, .m3T B D F G,
  .m1F B D F J, .m1T B D F J, .m3T B D F J, .m2F B D F M, .m3F B D F M, .m3T B D F M, .m1F B D G I, .m3T B D G I,
  .m1F B D G J, .m3F B D G L, .m1F B D G M, .m3F B D G M, .m1F B D I J, .m3F B D I M, .m1F B D J K, .m3F B D J L
]
private def sp2 : List (OrigSpec) := [
  .m1F B D J M, .m3F B D J M, .m3F B D J O, .m3F B D K M, .m3F B D L M, .m2F B D M O, .m3F B D M O, .m1T B E F G,
  .m3T B E F G, .m1T B E F J, .m1F B E G I, .m3T B E G I, .m1F B E G J, .m2F B E G J, .m3F B E G J, .m3T B E G J,
  .m2F B E G M, .m3T B E I L, .m2F B F J K, .m3F B F J K, .m3F B F J M, .m3T B G J L, .m3T B I K L, .m3T D E F I,
  .m2F D E F J, .m2F D E F M, .m2F D E F R, .m1F D E G I, .m2T D E G I, .m3T D E G I, .m1F D E G J, .m2F D E G J
]
private def sp3 : List (OrigSpec) := [
  .m3F D E G J, .m1F D E G K, .m2F D E G K, .m3F D E G K, .m1F D E G L, .m2F D E G M, .m1F D E G O, .m2F D E G O,
  .m3F D E G O, .m1F D E G R, .m1F D E I J, .m3F D E I L, .m2F D E I O, .m2F D E J M, .m1F D E K M, .m2F D E K M,
  .m3F D E K M, .m1F D E K R, .m1F D E M O, .m2F D E M O, .m3F D E M O, .m2F D F G I, .m3F D F G I, .m1F D F G J,
  .m2F D F G J, .m3F D F G J, .m2T D F G L, .m2F D F G M, .m1T D F G R, .m1F D F I J, .m2F D F I M, .m1F D F J K
]
private def sp4 : List (OrigSpec) := [
  .m2F D F J K, .m3F D F J K, .m1F D F J M, .m1T D F J M, .m2F D F J M, .m2T D F J M, .m3F D F J M, .m3T D F J M,
  .m1T D F J R, .m3F D F J R, .m3T D F J R, .m1F D F K M, .m3F D F K M, .m3F D F L M, .m1F D F M O, .m2F D F M O,
  .m3F D F M O, .m1T D F M R, .m2F D F M R, .m2T D F M R, .m3F D F M R, .m3T D F M R, .m1F D F M S, .m3F D F O R,
  .m1F D G I J, .m2T D G I L, .m3T D G I L, .m2T D G I O, .m3T D G I O, .m3T D G I R, .m2F D G J K, .m2T D G J K
]
private def sp5 : List (OrigSpec) := [
  .m3T D G J K, .m1F D G J M, .m3T D G J M, .m1F D G J R, .m2T D G K L, .m1F D G K M, .m1F D G K R, .m2T D G K R,
  .m3F D G K R, .m3T D G L O, .m3T D G L R, .m2F D G M O, .m1F D G M R, .m2F D G M R, .m3F D G M R, .m1F D I J R,
  .m2T D I M R, .m3T D I M R, .m3T D I O R, .m2T D J K L, .m3T D J K L, .m1F D J K M, .m2F D J K M, .m3F D J K M,
  .m2F D J K O, .m3F D J K O, .m3F D J K R, .m3T D J K R, .m3T D J L R, .m1F D J M R, .m2F D J M R, .m2T D J M R
]
private def sp6 : List (OrigSpec) := [
  .m3T D J M R, .m3T D J O R, .m2F D K L R, .m2T D K M O, .m1F D K M R, .m2T D K M R, .m3T D K M R, .m3T D K O R,
  .m2F D K Q R, .m3T D L M R, .m2T D M O R, .m3F D M O R, .m3T D M O R, .m3F D M O S, .m3F D M Q R, .m3F D O Q R,
  .m2F E F G I, .m3F E F G I, .m2F E F G J, .m1T E F G L, .m1T E F J L, .m1F E F J M, .m2F E F J M, .m3F E F J M,
  .m1T E F J O, .m2T E F M O, .m1T E G I K, .m1T E G I L, .m2T E G I L, .m3T E G I L, .m1T E G I O, .m2T E G I O
]
private def sp7 : List (OrigSpec) := [
  .m3T E G I O, .m2T E G I Q, .m3T E G I Q, .m3T E G J K, .m1F E G J L, .m2T E G J L, .m3F E G J L, .m3T E G J L,
  .m3F E G J M, .m1F E G J Q, .m2T E G K L, .m3T E G K L, .m1F E G L O, .m2T E G O Q, .m3T E G O Q, .m2T E I J K,
  .m3T E I J K, .m2T E I J L, .m2F E I J M, .m1F E I J O, .m3T E I J O, .m3F E I J Q, .m3F E I K L, .m3T E I K L,
  .m3T E I K O, .m2T E I K Q, .m3T E I K Q, .m2T E I L O, .m3T E I L O, .m1T E I L Q, .m1T E I O Q, .m3T E I O Q
]
private def sp8 : List (OrigSpec) := [
  .m2T E I O R, .m3T E I O R, .m2T E J K L, .m3T E J K L, .m3F E J K O, .m3T E J K O, .m2F E J L O, .m3F E J L O,
  .m2T E J O Q, .m3T E K M O, .m3T E K O R, .m1T E L O Q, .m3T E L O Q, .m1T E L O R, .m3T E L Q R, .m1F F G I J,
  .m3F F G I J, .m1F F G I K, .m3F F G I K, .m3F F G I L, .m3F F G I M, .m1F F G I O, .m3F F G I O, .m3F F G I Q,
  .m1F F G J K, .m2F F G J K, .m1F F G J M, .m1F F G J O, .m3F F G J O, .m1F F G K M, .m1F F G K O, .m1F F G M O
]
private def sp9 : List (OrigSpec) := [
  .m2T F I J K, .m1F F I J M, .m1F F I J O, .m2T F J K L, .m3T F J K L, .m2F F J K M, .m1F F J K O, .m2F F J K O,
  .m3F F J K O, .m2F F J K R, .m3F F J L O, .m1F F J M O, .m2F F J M O, .m3F F J M O, .m1F F J M R, .m1T F J M R,
  .m2F F J M R, .m2F F J M S, .m3F F J M S, .m2F F J O R, .m2F F J R S, .m3F F J R S, .m1F F K L O, .m3F F K L O,
  .m1F F K M O, .m2T F K M O, .m3T F K M O, .m2F F K M R, .m2T F K M R, .m3F F K M R, .m2F F K M S, .m3F F K M S
]
private def sp10 : List (OrigSpec) := [
  .m3F F K O Q, .m2F F K O R, .m3T F L Q R, .m2T F M O Q, .m3F F M O Q, .m3T F M O Q, .m1F F M O R, .m2F F M O R,
  .m2T F M O R, .m3F F M O R, .m3T F M O R, .m2F F M O S, .m3F F M O S, .m3F F M Q R, .m3F F M Q S, .m1F F M R S,
  .m2F F M R S, .m3F F M R S, .m2F F M S T, .m3F F O Q R, .m2T G I J K, .m2T G I J L, .m1F G I J M, .m2F G I J M,
  .m1T G I K L, .m2T G I K L, .m3T G I K L, .m1F G I K M, .m2F G I K M, .m3F G I K M, .m1F G I K O, .m3F G I K O
]
private def sp11 : List (OrigSpec) := [
  .m3F G I K Q, .m3T G I K R, .m1F G I L M, .m2F G I L M, .m1F G I L O, .m1T G I L O, .m1F G I L Q, .m3T G I Q R,
  .m1T G J K L, .m2T G J K L, .m3T G J K L, .m1F G J K M, .m2F G J K M, .m3F G J K M, .m3F G J K O, .m3T G J K O,
  .m3F G J K Q, .m2T G J K R, .m1F G J L M, .m2F G J L M, .m2T G J L O, .m1T G J M Q, .m2T G J M S, .m2F G K L M,
  .m1T G K L O, .m3F G K L O, .m2T G K M O, .m3T G K M O, .m3T G K O Q, .m1T G L O Q, .m3T G L O Q, .m2T G L Q R
]
private def sp12 : List (OrigSpec) := [
  .m3T G L Q R, .m2F G L R S, .m2F G M O R, .m3F G M O R, .m2F G M O S, .m3F G M O S, .m2F G M R S, .m3F G O Q R,
  .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K O, .m2F I J K O, .m2T I J K O, .m3T I J K O,
  .m2T I J K Q, .m3T I J K Q, .m2T I J L O, .m1T I J L Q, .m2T I J L Q, .m3T I J M O, .m1T I J M Q, .m1T I J M R,
  .m2T I J M R, .m1T I J O Q, .m2T I J O Q, .m2F I J O R, .m3F I J O R, .m1F I J Q R, .m1T I J Q R, .m2T I J Q R
]
private def sp13 : List (OrigSpec) := [
  .m2F I K L M, .m2F I K L O, .m2T I K L O, .m1T I K L Q, .m2T I K M O, .m3T I K M O, .m2T I K M Q, .m1T I K M R,
  .m2T I K O Q, .m3T I K O Q, .m2T I K O R, .m3T I K O R, .m1T I K O S, .m1T I K Q R, .m2T I K Q R, .m2T I K Q S,
  .m2T I K R S, .m1T I L M O, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m1T I L O R, .m2F I L O R, .m3T I L O T,
  .m1T I L Q R, .m2T I L Q R, .m3T I L Q R, .m2T I L Q S, .m3T I L Q S, .m2T I L Q T, .m2T I M O Q, .m3F I M O R
]
private def sp14 : List (OrigSpec) := [
  .m2T I M Q R, .m2F I O Q R, .m3F I O Q R, .m2T I O R S, .m3T I O R S, .m2F I Q R S, .m1T J K L M, .m1T J K L O,
  .m3T J K L O, .m1T J K L R, .m1F J K M O, .m2T J K M O, .m3T J K M O, .m1F J K M Q, .m1F J K M R, .m2F J K M R,
  .m3F J K M R, .m2F J K M S, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m2F J K O R, .m3F J K O R, .m1F J K Q R,
  .m1T J K Q R, .m2F J K Q R, .m2F J K R S, .m3F J K R S, .m1T J M O Q, .m2T J M O Q, .m3F J M O Q, .m2F J M O R
]
private def sp15 : List (OrigSpec) := [
  .m3F J M O R, .m3F J M O S, .m3F J M Q R, .m1F J M Q S, .m1F J M R S, .m2F J M R S, .m2T J M R S, .m3F J M R S,
  .m1F J O Q R, .m2F J O Q R, .m3F J O Q R, .m3T J O Q R, .m2F K L M R, .m2F K L M S, .m2F K L O Q, .m2F K L O R,
  .m2F K L Q R, .m1T K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m1F K M Q R,
  .m2T K M Q R, .m2T K M R S, .m3F K M R S, .m3T K M R S, .m1F K M R T, .m2F K O Q R, .m3F K O Q R, .m2F K O R S
]
private def sp16 : List (OrigSpec) := [
  .m3F K O R S, .m2F K O R T, .m2T K O R T, .m2F K Q R S, .m2F K Q R T, .m3F K Q R T, .m1T L M O Q, .m1T L M O R,
  .m2F L O Q R, .m3F L O Q R, .m2T L Q R S, .m3T L Q R S, .m1F M O Q R, .m2F M O Q R, .m2T M O Q R, .m3F M O Q R,
  .m1T M O Q S, .m2F M O Q S, .m3F M O Q S, .m3T M O Q S, .m3F M O Q T, .m1F M O R S, .m1T M O R S, .m2F M O R S,
  .m3F M O R S, .m2F M O S T, .m3F M O S T, .m2F M Q R S, .m2T M Q R S, .m2F M R S T, .m2T M R S T, .m3F M R S T
]
private def sp17 : List (OrigSpec) := [
  .m3T M R S T, .m1F O Q R S, .m2F O Q R S, .m3F O Q R S, .m1F O Q R T, .m2F O Q R T, .m2T O Q R T, .m3F O Q R T,
  .m2F O Q S T, .m3T O Q S T, .m2F O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2F Q R S T, .m2T Q R S T,
  .m3F Q R S T, .m3T Q R S T, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O,
  .k5 A B D E Q, .k5 A B D F G, .k5 A B D F J, .k5 A B D F M, .k5 A B D G I, .k5 A B D G J, .k5 A B D G L, .k5 A B D I L
]
private def sp18 : List (OrigSpec) := [
  .k5 A B D I O, .k5 A B D J L, .k5 A B D K L, .k5 A B D M O, .k5 A B D M R, .k5 A B D O R, .k5 A B E F I, .k5 A B E G I,
  .k5 A B E G J, .k5 A B E G Q, .k5 A B E I K, .k5 A B E I L, .k5 A B E I O, .k5 A B E I Q, .k5 A B E J L, .k5 A B E K L,
  .k5 A B E M O, .k5 A B F G L, .k5 A B F J L, .k5 A B F K L, .k5 A B I K L, .k5 A B J L Q, .k5 A D E I Q, .k5 A D E K L,
  .k5 A D F G L, .k5 A D F I L, .k5 A D F I O, .k5 A D F J L, .k5 A D F M O, .k5 A D G I L, .k5 A D G I Q, .k5 A D G J L
]
private def sp19 : List (OrigSpec) := [
  .k5 A D G K O, .k5 A D G L Q, .k5 A D J K L, .k5 A E G I L, .k5 A E G I O, .k5 A E G I Q, .k5 A E G K L, .k5 A E G L O,
  .k5 A E G L Q, .k5 A E G O Q, .k5 A E I K L, .k5 A E I L O, .k5 A E I L Q, .k5 A E I O Q, .k5 A E I O R, .k5 A F J K L,
  .k5 A F J M R, .k5 A F M O Q, .k5 A G I K L, .k5 A G J K L, .k5 A I J K L, .k5 A I K O R, .k5 B D E F I, .k5 B D E G I,
  .k5 B D E G J, .k5 B D E G K, .k5 B D E G L, .k5 B D E I K, .k5 B D E I L, .k5 B D E I O, .k5 B D E I Q, .k5 B D E J L
]
private def sp20 : List (OrigSpec) := [
  .k5 B D E K L, .k5 B D E K Q, .k5 B D E M O, .k5 B D E O Q, .k5 B D F G L, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M,
  .k5 B D F J O, .k5 B D F K L, .k5 B D F M O, .k5 B D F O Q, .k5 B D G I K, .k5 B D G I L, .k5 B D G I O, .k5 B D G I Q,
  .k5 B D G J K, .k5 B D G J L, .k5 B D G J M, .k5 B D G J O, .k5 B D G K L, .k5 B D G K Q, .k5 B D G L O, .k5 B D G L Q,
  .k5 B D G L R, .k5 B D G M O, .k5 B D G O Q, .k5 B D I K L, .k5 B D I L O, .k5 B D I L Q, .k5 B D I O Q, .k5 B D J K L
]
private def sp21 : List (OrigSpec) := [
  .k5 B D K L O, .k5 B D K L Q, .k5 B D K M R, .k5 B D L O Q, .k5 B D M O Q, .k5 B E F J L, .k5 B E G I K, .k5 B E G I L,
  .k5 B E G I M, .k5 B E G I O, .k5 B E G I Q, .k5 B E G I S, .k5 B E G I T, .k5 B E G J K, .k5 B E G J L, .k5 B E G K L,
  .k5 B E G L O, .k5 B E G L Q, .k5 B E G M O, .k5 B E G O Q, .k5 B E G Q R, .k5 B E I K L, .k5 B E I L Q, .k5 B E I M O,
  .k5 B E I O Q, .k5 B E J K L, .k5 B E J L R, .k5 B E L O Q, .k5 B F J K L, .k5 B F J O Q, .k5 B G I K L, .k5 B G J K L
]
private def sp22 : List (OrigSpec) := [
  .k5 B G J L Q, .k5 B G L Q T, .k5 B G M O Q, .k5 B G M O R, .k5 B I J K L, .k5 B I K O R, .k5 B I K Q R, .k5 B I L Q R,
  .k5 B I L R S, .k5 B J M O Q, .k5 D F J K L, .k5 D F J M R, .k5 D F J M S, .k5 D F K O Q, .k5 D F L O Q, .k5 D F M O Q,
  .k5 D F M O R, .k5 D F M O S, .k5 D F M R S, .k5 D G I J K, .k5 D G I K L, .k5 D G I L O, .k5 D G I L Q, .k5 D G I O Q,
  .k5 D G I Q S, .k5 D G J K L, .k5 D G J K R, .k5 D G J M O, .k5 D G J M Q, .k5 D G J M R, .k5 D G M O Q, .k5 D I J K L
]
private def sp23 : List (OrigSpec) := [
  .k5 D J K L O, .k5 D J K M O, .k5 D J K O Q, .k5 D J M O Q, .k5 D K M O Q, .k5 D K M R S, .k5 D M R S T, .k5 E F G K L,
  .k5 E F I K L, .k5 E F I K O, .k5 E F I O Q, .k5 E F I O R, .k5 E F J K L, .k5 E F J L Q, .k5 E F J O Q, .k5 E F L O Q,
  .k5 E F L Q R, .k5 E F L R S, .k5 E F M O Q, .k5 E F O Q S, .k5 E F O Q T, .k5 E F O R S, .k5 E F R S T, .k5 E G I K L,
  .k5 E G I K O, .k5 E G I K Q, .k5 E G I L O, .k5 E G I L Q, .k5 E G I L R, .k5 E G I L S, .k5 E G I M O, .k5 E G I M Q
]
private def sp24 : List (OrigSpec) := [
  .k5 E G I M R, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G I Q S, .k5 E G I Q T, .k5 E G I R S, .k5 E G J K L,
  .k5 E G J L Q, .k5 E G J M O, .k5 E G J M Q, .k5 E G J M R, .k5 E G J O Q, .k5 E G K M O, .k5 E G K O Q, .k5 E G K Q R,
  .k5 E G K Q S, .k5 E G L M O, .k5 E G L O Q, .k5 E G L Q R, .k5 E G L Q S, .k5 E G L Q T, .k5 E G L R S, .k5 E G L S T,
  .k5 E G M O Q, .k5 E G O Q S, .k5 E G Q R S, .k5 E I J K L, .k5 E I K M O, .k5 E I K O Q, .k5 E I K O R, .k5 E I K Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 E I K Q S, .k5 E I K R S, .k5 E I L M O, .k5 E I L O Q, .k5 E I L O R, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L Q T,
  .k5 E I L R S, .k5 E I L S T, .k5 E I M O Q, .k5 E I O Q S, .k5 E I O Q T, .k5 E I O R S, .k5 E I O R T, .k5 E I Q R S,
  .k5 E I Q R T, .k5 E I R S T, .k5 E J K L O, .k5 E J K L Q, .k5 E J K L R, .k5 E J K M O, .k5 E J K O Q, .k5 E J K Q R,
  .k5 E J K Q S, .k5 E J M O Q, .k5 E K M O Q, .k5 E K O R S, .k5 E K Q R T, .k5 E K Q S T, .k5 E K R S T, .k5 E L O Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 E L O Q S, .k5 E L O Q T, .k5 E L O R S, .k5 E L Q R S, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 E O Q S T,
  .k5 E Q R S T, .k5 F I J K L, .k5 F I K O R, .k5 F J K L O, .k5 F J K L Q, .k5 F J K Q S, .k5 F J K R S, .k5 F J M O Q,
  .k5 F J O R S, .k5 F K M O Q, .k5 F M O Q R, .k5 F M Q R T, .k5 F M R S T, .k5 G I J K L, .k5 G I K M O, .k5 G I K O R,
  .k5 G I O R S, .k5 G J K L O, .k5 G J K M O, .k5 G J K O Q, .k5 G J K Q S, .k5 G J K R S, .k5 G J L M O, .k5 G J L O Q
]
private def sp27 : List (OrigSpec) := [
  .k5 G J M O Q, .k5 G J M O R, .k5 G J M R S, .k5 G J M S T, .k5 G J O Q T, .k5 G J O R S, .k5 G J Q R S, .k5 G J Q R T,
  .k5 G J R S T, .k5 G K M O Q, .k5 G K M O R, .k5 G K M R S, .k5 G K M S T, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O Q,
  .k5 G L M O R, .k5 G L O Q S, .k5 G L O R S, .k5 G L Q R S, .k5 G M O Q R, .k5 G M R S T, .k5 G Q R S T, .k5 I J K L M,
  .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S
]
private def sp28 : List (OrigSpec) := [
  .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K R T,
  .k5 I J L M O, .k5 I J L O Q, .k5 I J L O R, .k5 I J L Q R, .k5 I J L Q S, .k5 I J L Q T, .k5 I J L S T, .k5 I J M O Q,
  .k5 I J M R S, .k5 I J M S T, .k5 I J O Q S, .k5 I J O Q T, .k5 I J O R S, .k5 I J Q R S, .k5 I J Q S T, .k5 I J R S T,
  .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q S, .k5 I K M R S, .k5 I K M S T, .k5 I K O Q S, .k5 I K O Q T
]
private def sp29 : List (OrigSpec) := [
  .k5 I K O R S, .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q,
  .k5 I L M O R, .k5 I L M S T, .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T,
  .k5 I L R S T, .k5 I M O Q S, .k5 I M R S T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 J K M R S, .k5 J L O R S,
  .k5 J M O Q R, .k5 J M O Q S, .k5 J M O Q T, .k5 J M R S T, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O R T
]
private def sp30 : List (OrigSpec) := [
  .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M R S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M Q R S, .k5 L M Q S T,
  .k5 L M R S T, .k5 L O Q R S, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k6 A B D F J K, .k6 A B D F J M, .k6 A B D F K M,
  .k6 A B D F M O, .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F O R, .k6 A B D F O S, .k6 A B D F R S,
  .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G J M, .k6 A B D G J O, .k6 A B D G K M, .k6 A B D G K R, .k6 A B D G M O, .k6 A B D G O R
]
private def sp31 : List (OrigSpec) := [
  .k6 A B D G O S, .k6 A B D G R S, .k6 A B D I K O, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J M O, .k6 A B D J M R, .k6 A B D J M S,
  .k6 A B D J M T, .k6 A B D J R S, .k6 A B D K R S, .k6 A B D M O R, .k6 A B D M O S, .k6 A B D M O T, .k6 A B D M R S, .k6 A B D M R T,
  .k6 A B D M S T, .k6 A B D O R S, .k6 A B D R S T, .k6 A B E F K M, .k6 A B E F M R, .k6 A B E F M S, .k6 A B E F O S, .k6 A B E G J M,
  .k6 A B E G J R, .k6 A B E G J S, .k6 A B E G O S, .k6 A B E G R S, .k6 A B E J L O, .k6 A B E J M S, .k6 A B F J K M, .k6 A B F K M R
]
private def sp32 : List (OrigSpec) := [
  .k6 A B F K M S, .k6 A B F K R S, .k6 A B F M O Q, .k6 A B F M O R, .k6 A B F M O S, .k6 A B F M R S, .k6 A B F M S T, .k6 A B F R S T,
  .k6 A B G J K M, .k6 A B G J M S, .k6 A B G J R S, .k6 A B M O Q R, .k6 A B M O R S, .k6 A B M O S T, .k6 A B M R S T, .k6 A B O Q R S,
  .k6 A B O R S T, .k6 A D F I J M, .k6 A D F I K M, .k6 A D F J K M, .k6 A D F J K O, .k6 A D F J M O, .k6 A D F K M R, .k6 A D F K M S,
  .k6 A D F K M T, .k6 A D F M O Q, .k6 A D F M O R, .k6 A D F M O S, .k6 A D F M O T, .k6 A D F M Q S, .k6 A D F M R S, .k6 A D F M R T
]
private def sp33 : List (OrigSpec) := [
  .k6 A D F M S T, .k6 A D F O Q R, .k6 A D F O S T, .k6 A D F R S T, .k6 A D G J M O, .k6 A D J K O S, .k6 A D J M R S, .k6 A D M O Q R,
  .k6 A D M O R S, .k6 A D M O S T, .k6 A D M R S T, .k6 A E F J M O, .k6 A E F J M T, .k6 A E F J O R, .k6 A E F J R S, .k6 A E F M O S,
  .k6 A E F M R S, .k6 A E G J K M, .k6 A E G J M S, .k6 A E G J M T, .k6 A E J Q R T, .k6 A F G I J M, .k6 A F G I K M, .k6 A F G J K M,
  .k6 A F J K M R, .k6 A F J K M S, .k6 A F J K M T, .k6 A F J K O R, .k6 A F J K O S, .k6 A F J K R S, .k6 A F J M O R, .k6 A F J M O S
]
private def sp34 : List (OrigSpec) := [
  .k6 A F J M O T, .k6 A F J M R S, .k6 A F J M R T, .k6 A F J M S T, .k6 A F K L Q R, .k6 A F K Q R S, .k6 A F M O Q R, .k6 A F M O R S,
  .k6 A F M O R T, .k6 A F M O S T, .k6 A F M R S T, .k6 A F O Q R S, .k6 A F O R S T, .k6 A G O Q R S, .k6 A J M O R S, .k6 A M O Q R S,
  .k6 A M O Q R T, .k6 A M O R S T, .k6 B D F I K M, .k6 B D F J K M, .k6 B D F J K R, .k6 B D F J M O, .k6 B D F J M R, .k6 B D F J M S,
  .k6 B D F J M T, .k6 B D F J O R, .k6 B D F J R S, .k6 B D F K M R, .k6 B D F K M S, .k6 B D F K M T, .k6 B D F K R S, .k6 B D F M O Q
]
private def sp35 : List (OrigSpec) := [
  .k6 B D F M O R, .k6 B D F M O S, .k6 B D F M O T, .k6 B D F M Q R, .k6 B D F M Q S, .k6 B D F M R S, .k6 B D F M R T, .k6 B D F M S T,
  .k6 B D F O Q R, .k6 B D F O R S, .k6 B D F O S T, .k6 B D F R S T, .k6 B D G I J M, .k6 B D G I K M, .k6 B D G J K M, .k6 B D G J O R,
  .k6 B D I J M S, .k6 B D I M Q S, .k6 B D J K M R, .k6 B D J K M S, .k6 B D J K M T, .k6 B D J K O Q, .k6 B D J K O R, .k6 B D J K O S,
  .k6 B D J K O T, .k6 B D J K Q R, .k6 B D J K R S, .k6 B D J K R T, .k6 B D J M O R, .k6 B D J M O S, .k6 B D J M R S, .k6 B D J O R T
]
private def sp36 : List (OrigSpec) := [
  .k6 B D J O S T, .k6 B D K O Q R, .k6 B D M O Q R, .k6 B D M O R S, .k6 B D M O S T, .k6 B D M R S T, .k6 B E F G I J, .k6 B E F J K M,
  .k6 B E F J M O, .k6 B E F J M Q, .k6 B E F J M R, .k6 B E F J M S, .k6 B E F J O R, .k6 B E F J Q R, .k6 B E F M R S, .k6 B E F M R T,
  .k6 B E G J K M, .k6 B E G J K O, .k6 B E G J L M, .k6 B E G J M R, .k6 B E G J M S, .k6 B E G J O R, .k6 B E I J M O, .k6 B E J L O R,
  .k6 B E J O Q R, .k6 B F G I K M, .k6 B F G I L Q, .k6 B F G J K M, .k6 B F J K M R, .k6 B F J K M S, .k6 B F J K Q R, .k6 B F J K R S
]
private def sp37 : List (OrigSpec) := [
  .k6 B F J M O R, .k6 B F J M R S, .k6 B F K L Q R, .k6 B F M O Q R, .k6 B F M R S T, .k6 B F O Q R S, .k6 B F O R S T, .k6 B M O Q R S,
  .k6 B M O Q R T, .k6 B M O R S T, .k6 D E F J K M, .k6 D E F J M O, .k6 D E F J M R, .k6 D E F J M S, .k6 D E F J M T, .k6 D E F M O R,
  .k6 D E F M O S, .k6 D E F M R S, .k6 D E G J K M, .k6 D E G J K R, .k6 D E G J L M, .k6 D E G J L R, .k6 D E G J M R, .k6 D E G J M S,
  .k6 D E G J M T, .k6 D E G J O R, .k6 D E G K M R, .k6 D E G K M S, .k6 D E G K O R, .k6 D E G M O R, .k6 D E I J M R, .k6 D E I J M S
]
private def sp38 : List (OrigSpec) := [
  .k6 D E I L Q R, .k6 D E J K M R, .k6 D E J K M S, .k6 D E J K M T, .k6 D E J K O R, .k6 D E J K O S, .k6 D E J K Q R, .k6 D E J K R S,
  .k6 D E J M O R, .k6 D E J M O S, .k6 D E J O Q R, .k6 D E K L Q R, .k6 D E K M R S, .k6 D E L Q R S, .k6 D E M O R T, .k6 D F G I J M,
  .k6 D F G I K M, .k6 D F G I L M, .k6 D F G I L O, .k6 D F G J K M, .k6 D F J K M R, .k6 D F J K M S, .k6 D F J K M T, .k6 D F J K O R,
  .k6 D F J K O S, .k6 D F J K O T, .k6 D F J K Q R, .k6 D F J K Q S, .k6 D F J K R S, .k6 D F J L O R, .k6 D F J M O R, .k6 D F J M O S
]
private def sp39 : List (OrigSpec) := [
  .k6 D F J M O T, .k6 D F J M R S, .k6 D F J M R T, .k6 D F K L Q R, .k6 D F K O Q R, .k6 D F K R S T, .k6 D F M O Q R, .k6 D F M O Q T,
  .k6 D F M O R S, .k6 D F M O R T, .k6 D F M O S T, .k6 D F M Q R S, .k6 D F M Q R T, .k6 D F M Q S T, .k6 D F M R S T, .k6 D F O Q R S,
  .k6 D F O Q R T, .k6 D F O R S T, .k6 D G I K M R, .k6 D G I K M S, .k6 D G J K M R, .k6 D G J K M S, .k6 D G J K R S, .k6 D G J M S T,
  .k6 D J K M R S, .k6 D J K M S T, .k6 D J K R S T, .k6 D J M O Q R, .k6 D J O R S T, .k6 D K O Q R S, .k6 D M O Q R S, .k6 D M O Q R T
]
private def sp40 : List (OrigSpec) := [
  .k6 D M O R S T, .k6 E F G I J M, .k6 E F J K M R, .k6 E G J K M R, .k6 E I K M Q R, .k6 F G I J M S, .k6 F G I J M T, .k6 F G I J R S,
  .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M S, .k6 F G I K M T, .k6 F G I K O R, .k6 F G I K O S, .k6 F G I K Q R, .k6 F G I K R S,
  .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I L O R, .k6 F G I L Q R, .k6 F G I M O Q, .k6 F G I M O R, .k6 F G I M Q R, .k6 F G I M R S,
  .k6 F G I O Q R, .k6 F G I O Q S, .k6 F G I O R S, .k6 F G I O S T, .k6 F G I Q R S, .k6 F G I Q R T, .k6 F G J K M Q, .k6 F G J K M R
]
private def sp41 : List (OrigSpec) := [
  .k6 F G J K M S, .k6 F G J K M T, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K Q R, .k6 F G J K Q S, .k6 F G J K R S, .k6 F G J L O R,
  .k6 F G J L Q R, .k6 F G J L Q S, .k6 F G J M O R, .k6 F G J M O S, .k6 F G J M O T, .k6 F G J M Q R, .k6 F G J M R S, .k6 F G J M R T,
  .k6 F G J M S T, .k6 F G J O Q R, .k6 F G J Q R T, .k6 F G K L Q R, .k6 F G K L R S, .k6 F G K L S T, .k6 F G K O Q R, .k6 F G K Q R S,
  .k6 F G L O Q R, .k6 F G L Q R S, .k6 F G L Q R T, .k6 F G M O Q R, .k6 F G M O R S, .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S
]
private def sp42 : List (OrigSpec) := [
  .k6 F G M Q R T, .k6 F G M Q S T, .k6 F G M R S T, .k6 F G O Q R S, .k6 F G O R S T, .k6 F I M O Q R, .k6 F I M Q R T, .k6 F I M R S T,
  .k6 F I O Q R S, .k6 F J K M Q R, .k6 F J K M Q S, .k6 F J K M R S, .k6 F J K M R T, .k6 F J K M S T, .k6 F J K O Q R, .k6 F J K O Q S,
  .k6 F J K O R S, .k6 F J K O R T, .k6 F J K Q R S, .k6 F J K Q R T, .k6 F J K R S T, .k6 F J M O Q R, .k6 F J M O R S, .k6 F J M O R T,
  .k6 F J M O S T, .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J M R S T, .k6 F J O Q R S, .k6 F J O Q R T, .k6 F J O Q S T, .k6 F J O R S T
]
private def sp43 : List (OrigSpec) := [
  .k6 F K L O Q R, .k6 F K L Q R S, .k6 F K L Q R T, .k6 F K L R S T, .k6 F K O Q R S, .k6 F K O Q R T, .k6 F K O R S T, .k6 F M O Q R S,
  .k6 F M O Q R T, .k6 F M O Q S T, .k6 F M O R S T, .k6 G J K M R S, .k6 G L O Q R S, .k6 G M O Q R T, .k6 I K O R S T, .k6 I M O Q R S,
  .k6 J K M R S T, .k6 J K O R S T, .k6 J L O Q R S, .k6 J M O Q R T, .k6 J M O R S T, .k6 K L O Q R S, .k6 K L O Q R T, .k6 K L O R S T,
  .k6 M O Q R S T, .j44 A G D F B E, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B D E I, .j44 A J B F D G, .j44 A J B F E G, .j44 A J B F E I
]
private def sp44 : List (OrigSpec) := [
  .j44 A J D E B I, .j44 A J D F B E, .j44 A J D F B I, .j44 A J D F E G, .j44 A J D F E I, .j44 A J D G B E, .j35 A J D B E G, .j35 A J D F G I,
  .j35 A J F B D G, .j35 A J F B D I, .j35 A J F B E G, .j35 A J F B E I, .j35 A J F D E G, .j44 A K B D E G, .j35 A K F B E G, .j44 A L D F B E,
  .j44 A L D J B E, .j44 A L F J B E, .j44 A L G J B D, .j44 A M B D E I, .j44 A M B D I K, .j44 A M B E I J, .j44 A M D F I J, .j35 A M B D F K,
  .j35 A M B D J K, .j35 A M B E F J, .j35 A M B E G J, .j35 A M B G I K, .j35 A M D B E F, .j35 A M D B F K, .j35 A M D E F J, .j35 A M D E G J
]
private def sp45 : List (OrigSpec) := [
  .j35 A M D F J K, .j35 A M F B D G, .j35 A M F B D J, .j35 A M F B D K, .j35 A M F B E G, .j35 A M F B E J, .j35 A M F B I J, .j35 A M F D E G,
  .j35 A M F D G K, .j35 A M F D J K, .j35 A M F E G J, .j35 A M F E G K, .j35 A M F E G L, .j35 A M F E I K, .j35 A M F F J K, .j35 A M F G J K,
  .j44 A O D F E G, .j35 A O B D F M, .j35 A O B E F J, .j35 A O F B D G, .j35 A O F B D J, .j35 A O F B D M, .j35 A O F B E G, .j35 A O F D E G,
  .j35 A O F E G J, .j35 A O M B D F, .j35 A O M B D J, .j35 A O M B D K, .j35 A O M D F I, .j35 A O M D F K, .j35 A O M D J K, .j35 A O M E F J
]
private def sp46 : List (OrigSpec) := [
  .j35 A O M F J K, .j44 A R G I D F, .j44 B I D E F G, .j44 B J D E E G, .j44 B J D E E I, .j44 B J D F E G, .j44 B J D F E I, .j44 B J D G E I,
  .j35 B J D F G I, .j35 B J F D G I, .j35 B J F F G I, .j44 B L D F E G, .j44 B L D G E I, .j44 B L D J E G, .j44 B L D J E I, .j44 B L D K E G,
  .j44 B L D K E I, .j44 B L F J E G, .j44 B L F J E I, .j44 B L F K D I, .j44 B L F K E I, .j44 B L G J E I, .j44 B M D E I J, .j44 B M D E I K,
  .j44 B M D F E G, .j44 B M D F E J, .j44 B M D F E K, .j44 B M D F I J, .j44 B M D F I K, .j44 B M D F I L, .j44 B M D G E K, .j44 B M D G I J
]
private def sp47 : List (OrigSpec) := [
  .j44 B M D G I K, .j44 B M D J I K, .j44 B M E F I K, .j44 B M E G I J, .j44 B M E G I K, .j44 B M E J I K, .j44 B M F G I K, .j35 B M D E F J,
  .j35 B M D E G J, .j35 B M D E G K, .j35 B M D E G L, .j35 B M D E I J, .j35 B M D E I K, .j35 B M D E I L, .j35 B M D E J K, .j35 B M D F G I,
  .j35 B M D F J K, .j35 B M D G J K, .j35 B M F D G J, .j35 B M F D G K, .j35 B M F D I K, .j35 B M F D J K, .j35 B M F D J L, .j35 B M F E G J,
  .j35 B M F E G K, .j35 B M F E G L, .j35 B M F E I K, .j44 B O D F E G, .j44 B O D G E J, .j44 B O D G I K, .j44 B O D J E I, .j44 B O D K E I
]
private def sp48 : List (OrigSpec) := [
  .j44 B O D M E K, .j44 B O D M J L, .j44 B O F J E G, .j44 B O F J E I, .j44 B O F K D I, .j44 B O F K E I, .j44 B O F M D K, .j35 B O F D J K,
  .j35 B O F D J M, .j35 B O M D F J, .j35 B O M D F K, .j35 B O M D F L, .j35 B O M D J K, .j35 B O M D J L, .j35 B O M E F J, .j35 B O M E G J,
  .j35 B O M F J K, .j44 B Q F J E I, .j35 B Q O D F L, .j35 B Q O D J K, .j44 B R F M D F, .j35 B R D E M O, .j35 B R F D J O, .j35 B R F D K M,
  .j35 B R F D K O, .j35 B R F D M O, .j35 B R F E I K, .j35 B R M D J O, .j35 B R M D K O, .j35 B R O D J K, .j35 D J F F G I, .j44 D L F J E G
]
private def sp49 : List (OrigSpec) := [
  .j44 D L F J E I, .j44 D L F J G I, .j44 D L F K E G, .j44 D L F K E I, .j44 D L F K G I, .j44 D L G J E I, .j44 D L G K E I, .j44 D L J K E G,
  .j44 D L J K E I, .j44 D L J K G I, .j44 D L J K G K, .j44 D M G J E K, .j44 D M G J I K, .j35 D M F E F J, .j35 D M F E G J, .j35 D M F E G K,
  .j35 D M F E G L, .j35 D M F E I J, .j35 D M F E I K, .j35 D M F E I L, .j35 D M F E J K, .j35 D M F E J L, .j35 D M F G I K, .j35 D M F G J K,
  .j35 D M F G J L, .j35 D M J E I K, .j35 D M J F J K, .j44 D O F I E L, .j44 D O F I G L, .j44 D O F J E I, .j44 D O F J E L, .j44 D O F J G L
]
private def sp50 : List (OrigSpec) := [
  .j44 D O F J J K, .j44 D O F K E I, .j44 D O F K E L, .j44 D O F K G I, .j44 D O F K I L, .j44 D O F M E F, .j44 D O F M E G, .j44 D O F M E I,
  .j44 D O F M E K, .j44 D O F M E L, .j44 D O F M G I, .j44 D O F M G K, .j44 D O F M G L, .j44 D O F M I L, .j44 D O F M J K, .j44 D O F M J L,
  .j44 D O F M K L, .j44 D O G I E L, .j44 D O G J E L, .j44 D O G K E I, .j44 D O G K E L, .j44 D O G M E K, .j44 D O G M I K, .j44 D O G M I L,
  .j44 D O G M J K, .j44 D O J K E I, .j44 D O J K E L, .j44 D O J K I L, .j44 D O J M E I, .j44 D O J M G I, .j44 D O J M G K, .j44 D O J M G L
]
private def sp51 : List (OrigSpec) := [
  .j44 D O K M E I, .j44 D O K M I K, .j35 D O F E G J, .j35 D O F E G K, .j35 D O F E G L, .j35 D O F E G M, .j35 D O F E I L, .j35 D O F E J M,
  .j35 D O F F J K, .j35 D O F G I L, .j35 D O J E F J, .j35 D O K F G I, .j35 D O M E F J, .j35 D O M E G J, .j35 D O M E G L, .j35 D O M E I L,
  .j35 D O M E J K, .j35 D O M E J L, .j35 D O M F G I, .j35 D O M F J K, .j35 D O M F J L, .j35 D O M G I L, .j44 D Q F G E L, .j44 D Q F I E L,
  .j44 D Q F J E I, .j44 D Q F M G I, .j44 D Q F M G L, .j44 D Q F O E G, .j44 D Q F O E L, .j44 D Q F O G I, .j44 D Q F O G K, .j44 D Q F O G L
]
private def sp52 : List (OrigSpec) := [
  .j44 D Q G I E L, .j44 D Q G J E I, .j44 D Q G J E L, .j44 D Q G O E G, .j44 D Q G O E K, .j44 D Q G O I K, .j44 D Q G O J K, .j44 D Q I L E O,
  .j44 D Q J K E I, .j44 D Q J K E L, .j44 D Q J K E O, .j44 D Q J M E L, .j44 D Q J O E L, .j44 D Q J O G K, .j44 D Q J O G L, .j44 D Q K M E L,
  .j44 D Q K O E L, .j44 D Q M O E G, .j44 D Q M O E K, .j44 D Q M O E L, .j44 D Q M O G K, .j44 D Q M O G L, .j44 D Q M O K L, .j35 D Q M E G J,
  .j35 D Q M G I L, .j35 D Q O F J K, .j44 D R F M E Q, .j44 D R F O E L, .j44 D R F O G I, .j44 D R F O G L, .j44 D R G I E Q, .j44 D R G M I O
]
private def sp53 : List (OrigSpec) := [
  .j44 D R G M L O, .j44 D R G O I K, .j44 D R I K E Q, .j44 D R J K E L, .j44 D R J K E Q, .j44 D R J L E Q, .j44 D R J M E L, .j44 D R J O G I,
  .j44 D R J O G L, .j44 D R M O E L, .j35 D R F E G K, .j35 D R F E G M, .j35 D R F E G O, .j35 D R F E G Q, .j35 D R F E I K, .j35 D R F E I Q,
  .j35 D R F E L O, .j35 D R F E M O, .j35 D R F G I M, .j35 D R F G I Q, .j35 D R F G K M, .j35 D R F G K O, .j35 D R F G K Q, .j35 D R F G L M,
  .j35 D R F G L O, .j35 D R F G L Q, .j35 D R F G M O, .j35 D R F G M Q, .j35 D R F G O Q, .j35 D R F J K M, .j35 D R F J K O, .j35 D R F J L O
]
private def sp54 : List (OrigSpec) := [
  .j35 D R F J M O, .j35 D R F K L Q, .j35 D R F K O Q, .j35 D R F M O Q, .j35 D R J E J Q, .j35 D R J G K O, .j35 D R M E F J, .j35 D R M E G K,
  .j35 D R M E G Q, .j35 D R M E I J, .j35 D R M E I K, .j35 D R M E I L, .j35 D R M E I Q, .j35 D R M E L O, .j35 D R M E L Q, .j35 D R M F G I,
  .j35 D R M F J K, .j35 D R M F J M, .j35 D R M F J O, .j35 D R M F K O, .j35 D R M F K Q, .j35 D R M F L O, .j35 D R M F M O, .j35 D R M F O Q,
  .j35 D R M G K O, .j35 D R M G L Q, .j35 D R M I L Q, .j35 D R M J L Q, .j35 D R M J M O, .j35 D R M J O Q, .j35 D R M K L Q, .j35 D R M M O Q
]
private def sp55 : List (OrigSpec) := [
  .j35 D R O F J K, .j44 D S F M K R, .j44 D S F M M R, .j44 D S G L K R, .j44 D S G M M O, .j44 D S G M M R, .j44 D S J M M R, .j44 D S M O F R,
  .j35 D S F E M O, .j35 D S F G K O, .j35 D S F G K R, .j35 D S F G M O, .j35 D S F G M R, .j35 D S F J K R, .j35 D S F J M O, .j35 D S F J M R,
  .j35 D S F M O R, .j35 D S M G K R, .j35 D S R F O Q, .j44 D T F M Q R, .j35 E J G F G I, .j44 E L J K G J, .j44 E M G I F J, .j44 E M G I I J,
  .j44 E M G I I K, .j44 E M G J I K, .j44 E O F J I K, .j44 E O F J I L, .j44 E O F M G K, .j44 E O F M I L, .j44 E O F M J K, .j44 E O F M J L
]
private def sp56 : List (OrigSpec) := [
  .j44 E O F M K L, .j44 E O G I I K, .j44 E O G J I K, .j44 E O G K I L, .j44 E O G K J L, .j44 E O G M I K, .j44 E O G M I L, .j44 E O G M J L,
  .j44 E O J K I L, .j44 E O J M I K, .j44 E O J M I L, .j44 E Q F K I L, .j44 E Q F O J K, .j44 E Q G K I L, .j44 E Q G M I J, .j44 E Q G M I K,
  .j44 E Q G M I L, .j44 E Q G O I L, .j44 E Q J K I L, .j44 E Q J M I K, .j44 E Q J M I L, .j44 E Q J O I L, .j44 E Q M O I L, .j44 E Q M O J L,
  .j44 E Q M O K L, .j44 E R F M I Q, .j44 E R F M L O, .j44 E R G K I Q, .j44 E R G M I L, .j44 E R G M I Q, .j44 E R J K I L, .j44 E R J K I Q
]
private def sp57 : List (OrigSpec) := [
  .j44 E R J K L Q, .j44 E R J K O Q, .j44 E R J M I Q, .j44 E R J M L O, .j44 E R K M I Q, .j44 E R K O I Q, .j44 E R M O I L, .j35 E R F J L O,
  .j35 E R F J L Q, .j44 E T L Q I L, .j44 F L J K G I, .j35 F M G G I J, .j35 F M G G I K, .j44 F O J K G I, .j44 F O J K G L, .j44 F O K M G I,
  .j44 F O K M J K, .j44 F O L M G I, .j35 F O G G I K, .j35 F O J G I K, .j35 F O K G I L, .j35 F O K G J L, .j35 F O M G I J, .j35 F O M G I K,
  .j35 F O M G I L, .j35 F O M G J K, .j35 F O M G J L, .j35 F O M G K L, .j44 F Q J K G I, .j44 F Q J K G L, .j44 F Q J O G I, .j44 F Q J O G L
]
private def sp58 : List (OrigSpec) := [
  .j44 F Q K O G I, .j44 F Q K O G L, .j44 F Q L O G I, .j44 F Q M O G I, .j44 F Q M O G L, .j44 F Q M O I L, .j44 F Q M O I M, .j44 F Q M O J K,
  .j35 F Q M G I J, .j35 F Q M G I K, .j35 F Q M G I L, .j35 F Q O G I K, .j35 F Q O G I L, .j35 F Q O G J K, .j35 F Q O G J L, .j35 F Q O G K L,
  .j44 F R J K G I, .j44 F R J K G L, .j44 F R J O G I, .j44 F R J O G L, .j44 F R J O I Q, .j44 F R M O G I, .j44 F R M O G L, .j44 F R M O G Q,
  .j44 F R M O J K, .j35 F R J G I J, .j35 F R J G I K, .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G L O, .j35 F R J I O Q, .j35 F R K G I L
]
private def sp59 : List (OrigSpec) := [
  .j35 F R K G I O, .j35 F R K J L Q, .j35 F R M G I J, .j35 F R M G I K, .j35 F R M G I L, .j35 F R M G I O, .j35 F R M G I Q, .j35 F R M G J K,
  .j35 F R M G J O, .j35 F R M G K O, .j35 F R M G K Q, .j35 F R M G L O, .j35 F R M G L Q, .j35 F R M G O Q, .j35 F R M I K O, .j35 F R M I O Q,
  .j35 F R M J K O, .j35 F R M J K Q, .j35 F R M J L O, .j35 F R M J L Q, .j35 F R M J M O, .j35 F R M J O Q, .j35 F R M K L Q, .j35 F R M K O Q,
  .j35 F R M L O Q, .j35 F R O G I K, .j35 F R O G I L, .j35 F R O G I Q, .j35 F R O G J K, .j35 F R O G J Q, .j35 F R O G K Q, .j35 F R O J K Q
]
private def sp60 : List (OrigSpec) := [
  .j35 F R O J M Q, .j44 F S J O I Q, .j44 F S J Q G L, .j44 F S M O J R, .j44 F S M R G I, .j44 F S M R G L, .j44 F S M R J K, .j35 F S M G I O,
  .j35 F S M G I R, .j35 F S M G L Q, .j35 F S M G L R, .j35 F S M G Q R, .j35 F S M J K M, .j35 F S M J K O, .j35 F S M J K R, .j35 F S M J L R,
  .j35 F S M J M R, .j35 F S M J Q R, .j35 F S M K L R, .j35 F S M O Q R, .j35 F S O G I R, .j35 F S O J K R, .j35 F S O J M O, .j35 F S R G I K,
  .j35 F S R G I L, .j35 F S R G J L, .j35 F S R G L Q, .j35 F S R G O Q, .j35 F S R J K M, .j35 F S R J K Q, .j35 F S R J M Q, .j35 F S R J O Q
]
private def sp61 : List (OrigSpec) := [
  .j35 F S R K L Q, .j35 F S R M O Q, .j44 F T R S G I, .j35 F T M J K M, .j35 F T M J K O, .j35 F T M J K R, .j35 F T M J Q R, .j35 F T M O R S,
  .j35 F T R J K M, .j35 F T R J M R, .j35 F T R M O Q, .j35 F T R M Q S, .j35 F T R M R S, .j35 F T R O Q S, .j35 F T R O R S, .j35 F T S G K R,
  .j35 F T S J M O, .j35 F T S J M R, .j35 F T S M O Q, .j35 F T S M R S, .j35 F T S O Q R, .j44 G O J K I L, .j44 G O J M I K, .j44 G O J M I L,
  .j44 G O K M I K, .j44 G O K M I L, .j44 G O L M I K, .j44 G Q J K I L, .j44 G Q J M I K, .j44 G Q J M I L, .j44 G Q J O I K, .j44 G Q J O I L
]
private def sp62 : List (OrigSpec) := [
  .j44 G Q K M I L, .j44 G Q K O I L, .j44 G Q M O I K, .j44 G Q M O I L, .j44 G Q M O J K, .j44 G Q M O J L, .j44 G Q M O K L, .j44 G R J K I Q,
  .j44 G R J K L Q, .j44 G R J K O Q, .j44 G R J M I K, .j44 G R J M I L, .j44 G R J M I O, .j44 G R J M I Q, .j44 G R J M L O, .j44 G R J M L Q,
  .j44 G R J M O Q, .j44 G R J O I Q, .j44 G R J O L Q, .j44 G R K M I Q, .j44 G R K M L Q, .j44 G R K O I Q, .j35 G R O J M Q, .j44 G S K M L R,
  .j44 G S K R L Q, .j44 G S O R J L, .j44 I Q J K L O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K O Q
]
private def sp63 : List (OrigSpec) := [
  .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R K M L Q, .j44 I R K M O Q, .j44 I R K O L Q, .j44 I R K O O Q,
  .j35 I R M L O Q, .j44 I S J K O Q, .j44 I S J M L Q, .j44 I S J M Q R, .j44 I S J O Q R, .j44 I S K M L Q, .j44 I S K M L R, .j44 I S K M O Q,
  .j44 I S K O L R, .j44 I S K O Q R, .j44 I S K Q Q R, .j44 I S K R L Q, .j44 I S K R O Q, .j44 I S O R L Q, .j44 I T K M O R, .j44 I T K M Q R,
  .j44 I T K M Q S, .j44 I T K O Q R, .j44 I T K O R S, .j44 I T K R O Q, .j44 I T K R Q S, .j44 I T M R Q S, .j44 I T O R L S, .j44 I T O R Q S
]
private def sp64 : List (OrigSpec) := [
  .j44 I T O S Q R, .j44 I T R S O Q, .j44 J R M O K Q, .j35 J R M K O Q, .j44 J S M O K R, .j44 J S M Q K R, .j44 J S M R K O, .j44 J S M R K Q,
  .j44 J S M R O Q, .j35 J S M K O R, .j35 J S M K Q R, .j35 J S M O Q R, .j44 J T K M Q R, .j44 J T M R O S, .j44 J T M R Q S, .j44 J T M S K R,
  .j44 J T M S O Q, .j44 J T M S O R, .j44 J T M S Q R, .j44 J T Q R K M, .j35 J T M K O R, .j35 J T M K O S, .j35 J T M K Q R, .j35 J T M K R S,
  .j35 J T M O Q S, .j35 J T M O R S, .j44 K Q M O L M, .j44 K Q M O L O, .j44 K R M O L O, .j44 K R M O L Q, .j44 K R M O O Q, .j35 K R M L O Q
]
private def sp65 : List (OrigSpec) := [
  .j35 K R O L O Q, .j44 K S M O L R, .j44 K S M O Q R, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S O R L Q, .j35 K S M L O Q, .j35 K S M L Q R,
  .j35 K S M O Q R, .j35 K S R L O Q, .j44 K T M O Q R, .j44 K T M O R S, .j44 K T M R L S, .j44 K T M R O Q, .j44 K T M R Q S, .j44 K T M S L O,
  .j44 K T M S L Q, .j44 K T M S O Q, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q L S, .j44 K T O R L S, .j44 K T O R Q S, .j44 K T O S Q R,
  .j44 K T Q R L S, .j44 K T Q R O R, .j44 K T R S L Q, .j44 K T R S O Q, .j35 K T M L O R, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S
]
private def sp66 : List (OrigSpec) := [
  .j35 K T M O Q R, .j35 K T M O Q S, .j35 K T M O R S, .j44 L S M O Q R, .j44 L T M R Q S, .j35 M S O O Q R, .j44 M T Q R O Q, .j44 M T Q R R S,
  .j44 M T R S O Q, .j35 M T R O Q R, .j35 M T R O Q S, .j35 M T R O R S, .j35 M T S O Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))))) (.node (.node (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.node (.leaf sp48) (.leaf sp49)))))) (.node (.node (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.leaf sp53))) (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57)))) (.node (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.leaf sp61))) (.node (.node (.leaf sp62) (.leaf sp63)) (.node (.leaf sp64) (.node (.leaf sp65) (.leaf sp66)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N E G L,N G L Q,N F M O,P E I L,N F K L,P K M T,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k D J E,k D O Q,k A S J,k E B R,k E G F,k E K J,k A A K,k J E G,k B B M,k B E A,k F F G,k F S B,k J M S,k G D Q,k D S F,k E B D,k G K S,k G R A,k F D E,k I D S,k D E S,k E R S,k G L E,k I G J,k D M D]), ([P L R S,N F M O,N L O Q,N J M O,N J M R,N K M R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E K L,k B L F,k E G F,k E K G,k A A I,k A A K,k A R O,k D K D,k B L E,k B B M,k G I S,k K F M,k A A E,k B E A,k D K B,k E A D,k B R T,k G D Q,k D B G,k G B I,k B R S,k D S F,k E B D,k D B I,k F O L,k A I L,k F Q E,k J S T,k D T J,k F Q S,k J R M,k E A I,k F S B,k D Q F,k J F E,k E D S,k K G K,k I D R,k F D E,k F I K,k G K Q,k G R A,k D G D]),
  ([P E G L,N D M O,N Q R S,P Q R T,N G J L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A T D,k E K E,k E K F,k A A I,k E K J,k A A K,k A S K,k D K D,k G K B,k B E A,k J E G,k A I O,k I J L,k B K L,k E J S,k G I R,k K F K,k I D R,k F Q S,k F S B,k F D E,k F I K,k D Q F,k G R A,k G K Q,k D G D]), ([P G I L,P G L Q,N Q R S,P Q R T,N F M O],[k A A A,k A A B,k A A G,k A A J,k E K E,k B B S,k J F E,k A A I,k G F G,k G K B,k E O K,k B O T]),
  ([P E I Q,P D F M,P E G J,P B D F,P A E G,N B M O,P J K O,P J Q R,P Q R T,P D E I,N J K Q,N B F J,P B E I],[k I L E,k I B Q,k I B J,k J O B,k G K I,k E R S]), ([P D F M,P J K O,P E L Q,N J K Q,P A E G,P E G J,P B D F,P F J K,N I K O,P Q R T,N Q R S,N B M O,P J Q R,P D E I,P B E I],[k A A J,k I B O,k K G Q,k E E M,k K A F,k J M T,k E R S,k D F B,k G K I,k I L F,k F K E]),
  ([N K M T,P J Q R,P Q R T,N F M O,P E L Q,P A E G,P E G J,P B D F,P F J K,N B M O,N Q R S,N E I L,N E J Q,P B E G,N A M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k K B J,k B L F,k D K J,k A A I,k F E Q,k B L E,k K F O,k E A D,k E I I,k J F D,k B E E,k G Q O,k B O F,k E D K,k G I K,k G L G,k E M S,k B B E,k D G I,k G G S,k K G R,k I E R,k I G D,k K A D,k B A L,k E E M]), ([N D F M,N A F J,P D G J,N G I L,N F M O,P G I O,P E L O],[k A A J,k I G G,k I G F,k D L K,k D F B,k G L E]),
  ([P D F M,P E L Q,P A E G,P E G J,P B D F,P F J K,P Q R T,N F M O,N B M O,N E I L,P B E G,N A M O,P D E J,P M R S,P R S T,P A D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A D I,k D D M,k B L F,k E I A,k A A I,k E K J,k D D K,k B L E,k A A E,k F D O,k E A D,k D D J,k B G L,k J G E,k J G F,k E M A,k E M S,k F E T,k G G S,k K G S,k J M S,k E R S,k D F B,k G K I,k I L F,k F J T]), ([P E L Q,N G I L,P F J K,N F M O,P Q R T,P E G J,P B D F,N B M O,N E I L,N A M O,P D E J,P M R S,P R S T,P A D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A I M,k D E L,k E D I,k E G F,k E K E,k D K J,k A A I,k E K J,k A A K,k D I S,k D K D,k D O D,k B B M,k G K B,k A A E,k G I I,k K I A,k B D G,k B B J,k D D J,k I E L,k I E Q,k I G B,k G F Q,k J R O,k J S R,k B K A,k A T L,k E A Q,k E J B,k A T F,k K G T,k K G S,k F F G]),
  ([N G I L,P E G J,N F M O,P Q R T,N B M O,N A M O,P M R S,P R S T,N D F J,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A S J,k A S T,k B L F,k D R G,k E K F,k A A I,k E K J,k D I S,k D O D,k E A I,k D K M,k B L E,k A A E,k G G I,k G K S,k G R A,k E A D,k K I B,k E F S,k J S T,k K F K,k G B I]), ([P G I L,N F M O,N E G L,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A J,k K G O,k E K E,k E K F,k J F E,k A A I,k E B S,k G K B,k G I R,k K F K,k E D S,k K G K]),
  ([P K M T,N F M O,P Q R T,N B M O,N A M O,P M R S,P R S T,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G F,k A A I,k E K J,k A A K,k A R O,k B B M,k A A E,k B R T,k D K B,k G D Q,k K I E,k B R S,k E B D,k F O L,k K I D,k D T J,k F S B]), ([P M O R,P M R S,P O R S,P R S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k F G Q,k F O F,k G A O,k G J G,k G J T,k B L F,k E G F,k E K E,k E K F,k A A I,k E K J,k A A K,k A R O,k B L E,k B B M,k G K D,k G K B,k A A E,k G J O,k G I I,k A R Q,k E A D,k E L G,k K G L,k J F D,k J F G,k K G M,k E D B,k K I E,k K I F,k D I S,k K F K,k K F O,k K F R,k A D F,k B K O,k E F S,k B O F,k E K O,k J T D,k E M S,k J F F,k D T G,k E A Q,k E B D,k I J R,k K I D,k I J S,k D T J,k F E J,k G Q M,k K D B,k K D F,k J F J,k J F K,k E A S,k D I E,k D K T,k J G T,k G Q J,k E R L,k I K D,k D F B]),
  ([N F M O,P G L R,P R S T,N M O Q,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D R M,k E G R,k J I B,k B L F,k E K F,k J F S,k J I A,k E M E,k A A K,k K D L,k A A E,k B L E,k K D K,k A S R,k E B B,k E K O,k E A D,k E F S,k E D G,k F R O,k J F D,k J I D,k D K T,k K A G,k I K B,k D F B,k E R L,k E R S,k D R G,k J M T]), ([P D F M,P A D F,P Q R T,P F M O,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A L O,k F D J,k B L F,k A A I,k K E G,k B L E,k F D Q,k E M S,k E A D,k J G I])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N I K Q,P B D G,P E L Q,N D G I,P Q R T,P J M O,N Q R S,N E I K],[k A A A,k A A G,k A A J,k A A L,k E M S,k B A G,k D R S,k A A I,k A A K,k K E G,k B A F,k E E M,k B B O,k G J S,k F F O,k D K Q,k G D K,k G E J,k E F G,k I K O,k I E I,k D F B,k G L E]), ([N D F M,N G I L,P Q R T,N Q R S,P E L Q,N M O Q,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k E D I,k E G F,k B T S,k A A K,k A S K,k B L E,k B B M,k E Q Q,k B D Q,k A S J,k E A D,k G I G,k G G B,k D K J,k I F B,k I E Q,k I E R,k D I K,k D L K,k B M B,k E L M,k E M A,k K I K,k G E R,k B L O,k J Q J,k B J O,k F D T,k D S F]),
  ([N G I L,N M O R,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k E D I,k E K F,k A A I,k E M F,k A A K,k A S K,k D O D,k B L E,k K D K,k D B M,k A A E,k A S J,k E A D,k B T S,k D B I,k E F S,k F R O,k E Q Q,k D B G,k K I L,k E D B,k F T J,k K I I,k J G F,k A L O,k K I J,k E M S,k A L M,k G K F,k K E G,k D G I,k F I R,k D F F,k G R B,k E T K,k F S O,k G T I,k E L M]), ([N M O R,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K I M,k E D I,k E G F,k E K F,k A A F,k A A I,k E K J,k A A K,k D K D,k B B M,k K D K,k E O E,k D B M,k A A E,k B D G,k G B O,k E J S,k E O K,k E R B,k B J B,k J G G,k J G J,k J Q S,k G F O,k G I G,k G D K,k F T J,k F T O,k J Q K,k E E M,k I J A,k I E L,k J B L,k J B O,k E B D,k E M A,k D K J,k I F D,k G E R,k I K Q]),
  ([N M O Q,P G I L,N Q R S,N G M O,P Q R T],[k A A A,k A A B,k A A G,k A A L,k J Q S,k B L F,k E K F,k E M E,k E O K,k B L E,k K F K,k B I G,k G B I]), ([P G I L,P Q R T,N Q R S,N G M O],[k A A A,k A A B,k A A G,k A A J,k K I Q,k B L F,k E G F,k E K E,k A A I,k B B M,k G A M,k G J E,k G K B,k K I E,k E L F,k K G M,k J F G]),
  ([P I K M,N D F M,P Q R T,P D E I,N I K O],[k A A G,k A A J,k A A M,k I E R,k A A I,k E A E,k E D K,k G B I,k K F O]), ([N D F M,N B M O,P Q R T,N A M O,N F M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D R M,k D R O,k B L F,k A A I,k E K J,k A A K,k B L E,k D E D,k G J K,k G K E,k K G F,k A L B,k E A D,k D E A,k K I R,k D R G,k J F D,k A S K,k G G J,k A S J,k D K J,k I G D,k K I S,k E M J,k K I F,k K I G,k K A B,k E E K]),
  ([N K M T,N I K M,P R S T,P Q R T,N I K O,P K R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K I O,k D A J,k A A I,k A A K,k A R O,k E M J,k D E D,k K F O,k D K B,k K I G,k D E A,k E K O,k E M O,k G G Q,k K B T,k D T J,k F O L]), ([N I K M,N B M O,P Q R T,N A M O,N F M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K I O,k K I T,k A A I,k B O A,k E I B,k E K J,k E M E,k A A K,k A R O,k D B K,k A A E,k G J K,k K G F,k A R Q,k F T J,k K I R,k J G F,k A S K,k D I S,k E M S,k A D F,k D B A,k D A T,k K J A,k B R T,k K I F,k B R S,k E M J,k F E J,k G G J,k D T J]),
  ([P K O R,P J K O,P O R T],[k A A B,k A A G,k A A J,k A A L,k A A M,k G G Q,k K B T,k A A K,k A R O,k D T J,k D K B,k F O L]), ([P M O Q,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k K I O,k B L F,k A A I,k B L E,k D E D,k F G O,k F O E,k G J E,k E A D,k D E A,k K J B,k J F D,k G B I,k K F O,k E K O,k E M L,k K J D,k D B R,k E M O,k D D D,k K I G]),
  ([P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K I O,k K J E,k B L F,k E G F,k E K F,k A A I,k A A K,k B T S,k E M E,k E Q K,k B L E,k B B M,k A A E,k B T R,k D E A,k E A D,k B D G,k E K O,k G B I,k G F K,k K J D,k K F K,k K I Q,k E F S,k K I L,k F T F,k J F D,k E M O,k D D E,k K I G,k D D D]), ([N M O R,N F M O,P R S T,P M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K I O,k D B J,k E K F,k D E O,k J F S,k K I I,k K D K,k A S R,k B K M,k E D G]),
  ([N B D J,P A B D,P R S T,N I K O,N F M O,N M O Q,N K O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K J F,k B G A,k D J Q,k D R M,k E I D,k E M O,k B L J,k E K Q,k D M M,k E G F,k E K E,k E K F,k E K G,k J F S,k E J F,k E M E,k A A K,k E G S,k A Q F,k B B M,k K D I,k A S R,k D O G,k F R O,k G B I,k A D M,k K J G,k A Q E,k G A J,k J F F,k A S Q,k K F M,k F G L,k F G Q,k G A O,k A M M,k E B D,k E I O,k G Q I,k G Q L,k I M B,k E S J,k F A D,k G R M,k D L M,k D G K,k E D B,k G R O,k E D S,k I K A,k E A I,k J S S,k B K O,k J F T,k D I E,k D K T,k A B R,k E R S,k G Q F,k D J M,k J O D,k J M T,k I M J,k K A G,k E B B]), ([P A B D,N M O Q,N F M O,N I K O,P R S T,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B G A,k D R M,k K J F,k E I D,k E M O,k K J I,k E K Q,k E G F,k E K G,k J F S,k E M E,k A A K,k D K D,k E G S,k E S T,k B B M,k F R O,k G B I,k A K T,k K J G,k I E D,k J F F,k K F M,k E T A,k E T E,k F G Q,k D S F,k E D B,k E I O,k K D F,k G Q G,k E S G,k I O E,k D L M,k D M D,k I O D,k J F T,k E B B,k D K T,k K A G,k E R L,k E R S,k D R G,k J M T])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N M O Q,N F M O,N I K O,P R S T,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B G A,k E G R,k K J F,k D K A,k E M O,k K J J,k E K Q,k E G F,k E K E,k J F S,k E M E,k A A E,k E G S,k D E S,k D F B,k B B M,k K D I,k D J A,k G L T,k K J G,k J F F,k F K S,k F O F,k E B D,k I L S,k G K I,k E F S,k I B J,k J T B,k I E E,k E A I,k E D S,k J F E]), ([N D J K,P B D F,P R S T,N F M O,P D E L,N K O R,N I K O,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k B O I,k E M O,k E M Q,k K J K,k B L J,k D S O,k I E E,k A A I,k A A K,k D E O,k B O G,k D E G,k G K D,k D A L,k D B M,k J T D,k K D O,k E A R,k E D T,k B O F,k D D E,k F O F,k B M F,k G D I,k J F E,k E M S,k D D D,k E M A,k B O J,k E A I,k J T B,k E F S,k B B J,k I L F,k I G F,k B S D,k F J A,k J J Q,k D R G,k F I E,k I B F,k K D D,k K D F,k B O O,k J G R,k E B B]),
  ([N A B D,N F M O,P R S T,N K O R,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k K J F,k B O I,k E M O,k E M Q,k K J K,k E K Q,k E G F,k E K F,k D E S,k D F B,k A A I,k D E O,k B O G,k D E B,k B B M,k D B M,k E A R,k K G B,k J F F,k D D E,k F O F,k G A O,k D Q M,k E B D,k D D D,k D F S,k I J R,k F L A,k D F F,k A R L,k K J L,k A Q F,k I B J,k I G L,k I S K,k A E O,k A F E,k G K I,k F J A,k D Q K,k D F J,k D I S,k B E D,k I M E,k I B G,k E O K,k I D T,k J K B]), ([P B D F,P D G L,N L R S,P O R S,P R S T,N F K L,P A B D,P D F M,N A M O],[k A A A,k A A J,k A A L,k A A M,k E R S,k G Q F,k E K J,k A A K,k D K D,k J O D,k B E A,k I M K,k E R M,k E D B,k I D R]),
  ([P L Q R,P D F M,N A M O,P E G J,N L R S,P O R S,P R S T,P A B D,P B E J,P J K O,N D M O,N A D G,N J O R,N I J O,N F M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k J S S,k E K F,k D K D,k E A I,k J K B,k I J K,k J E G,k J R R,k B E E,k I J S,k D I Q,k B E D,k K J O,k D L F,k G R A,k G Q K,k D G D,k G K Q]), ([N B D F,P A E F,N A M O,N D M O,P J K O,N J O Q,P G L Q,P B E I,N D F G],[k A A A,k A A B,k D K T,k E D I,k J F M,k G R B,k G Q M,k I J S,k D T J]),
  ([P D J K,P A B D,P R S T,P O R S,P J K O,N I K O,N A M O,N D M O,N D F G,N G O Q,N L R S,P J Q R,P M R S,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k K J F,k A Q F,k E S T,k B L K,k G Q L,k I G L,k E G F,k E I A,k D K D,k D E O,k K G D,k G A J,k F T L,k B B M,k G L D,k B T E,k B G K,k J F F,k D J S,k D S F,k E B D,k A D B,k A I L,k I J O,k D Q F,k K J Q,k E J S,k E O K,k B K K,k J G G,k I J L,k D I K,k D I S,k D O D,k A S J,k A D E,k G L B,k D G I,k K J R,k A E O,k E R S,k G Q F,k D Q J,k J O D,k J M T,k I M J,k K A G,k E B B]), ([P B D F,P A B D,P R S T,P J K O,N I K O,N D J O,N F M O,P G I O,N G J O,N L O Q,P G L R,P J Q R,P O R S,N A M O],[k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k A Q F,k B J L,k G J Q,k A A I,k J E M,k A A K,k D E O,k D M M,k D S F,k D A L,k E R M,k E R L,k A E J,k D R K,k D R G,k B E B,k G Q O,k G I M,k G L E,k A Q Q,k B T E,k I O E,k I Q T,k D M D,k B B E,k J R R,k E F S,k E O K,k B B I,k J Q M,k D L K,k K G T,k I O D,k E R S,k E B B,k J M T,k K A G]),
  ([N F M O,N I K O,P R S T,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k B O I,k E M O,k K J K,k K J M,k B L J,k E K Q,k E G F,k E K E,k A A I,k B T T,k A A K,k A R O,k D K D,k D E O,k B O G,k B B M,k D B M,k J T D,k K D O,k G I A,k D K B,k D T I,k E A R,k J F F,k D D E,k F G Q,k F O F,k G A O,k B M F,k B D A,k E B D,k D D D,k I J R,k E M A,k G F T,k I J K,k G I I,k B L D,k K G L,k K J S,k D M M,k I E D,k G Q G,k E D B,k K J T,k A E Q,k D K T,k D L G,k I B O,k A K T,k D T J,k E T E,k I J G,k K D F,k J G S]), ([P D F J,P M R S,P F J K,P A B D,P D M O,P R S T,P I K M,P E I K,N E I L,P B E G],[k A A A,k A A G,k A A L,k A A M,k B A B,k E K J,k E A D,k F B S,k F R O,k G K F,k D G I,k G T J,k E T K,k E T L,k K E I,k I R O,k E L B]),
  ([P M R S,P F J K,P F M O,P D F M,P B E G,N E I L,N B D F,P R S T,P I K M,P E I K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A L O,k F T L,k B A B,k A T O,k E G F,k A L M,k E A D,k B B M,k F R O,k D F F,k K K B,k G R A,k G R B,k E B D,k D G I,k J J D,k G K F,k E L B,k F D J,k K E I]), ([P F J K,N B D F,P O R S,P R S T,P E I K,N K M S,P F M O,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k G J G,k A L O,k E K M,k B L F,k E G F,k E K F,k A A I,k D E O,k E M F,k A L M,k F T Q,k B L E,k B B M,k K D K,k B G S,k E A D,k E O K,k F R O,k J G J,k D F F,k A S K,k D O D,k A S J,k K K D,k D A F,k E L B,k J K J,k E B D,k G R A,k F B S,k I S O,k G K F,k E T Q,k D G I,k A G B,k G T J]),
  ([N B D F,P K Q R,P O R S,P R S T,P E I K,N K M S,P F M O,P B I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k G J G,k B L F,k E K F,k A A K,k A R O,k D E O,k E M F,k B L E,k K D K,k D K B,k G S J,k E A D,k E J S,k K K E,k F R O,k D T J,k D K T,k F O I,k J F K,k K A R]), ([N F J K,P K Q R,P R S T,P O R S,P F M O,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k G J G,k D Q J,k D R G,k D T J,k E G J,k E I A,k J E G,k A E A,k A A K,k D E O,k A E O,k K D K,k D I S,k F L B,k A L B,k B E I,k E R L,k F I A,k E F S,k A D F,k F I R,k D F B,k K A R,k G O R,k K E I,k I L F,k F B O,k E G L,k I D K]),
  ([P D F M,P O R S,P R S T,P F M O,P K Q R,P B D F,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k A L O,k F T E,k E R O,k F I R,k K K G,k F I S,k E G F,k E K F,k E K J,k D E O,k F J F,k D F B,k K E I,k B B M,k K D K,k F G S,k J K M,k E L B,k E F S,k E O K,k J K J,k I L F,k J G G,k E B D,k D I S,k G K I,k G K S,k I D K,k G O Q,k F B O]), ([N I K O,N K O R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D R A,k E D L,k E G G,k E I D,k E M O,k K J F,k K K A,k E K F,k A A F,k A A I,k D K D,k B B Q,k D E O,k B F F,k G J G,k D A L,k B D L,k D B M,k E J G,k E J O,k E M F,k K D K,k B O F,k B T Q,k G F T,k G B G,k E O K,k E M S,k E Q Q,k B L D,k K K F,k K K I,k I E M,k I E O,k I E R,k D E S,k D K J,k A S J,k J B K,k J B Q,k J G J,k J Q S,k J K L,k A J E,k E R T,k F G J,k J O L,k A J D,k I J A,k E S E,k G O S,k J B O,k G S O,k I Q I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P E I L,P K Q R,P I K M,P I L Q,P M Q R,N D F M,P B D F,P A B D,P O R S,P R S T,N M O Q,N J O Q,N G O Q,N E G K,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k J B Q,k A S J,k B L F,k D Q T,k E G F,k D K F,k A A I,k E K J,k J G J,k J Q M,k J Q S,k B L E,k B B M,k A J E,k B G S,k E R T,k A J D,k F G J,k J O L,k I I R,k I J A,k G O S,k G Q D,k E S E,k E B D,k J B O,k G D T,k I Q I,k J B R,k G S O,k I E T,k D G T,k G K O]), ([P G J K,P D I K,N G O R,N E I K,P A B D,N A F O,P R S T,P J M O,N D F M,P G K M],[k A A A,k A A B,k A A G,k A A L,k B J I,k B L F,k E D I,k E G F,k E K J,k B L E,k B B M,k I F D,k D Q A,k G E J,k G R D,k K E I,k G O S,k E D Q,k I M Q]),
  ([P F O R,N E I K,N D G I,P A B D,N G O R,P I L Q,P R S T,P J M O,N D F M,P G K M,P F J O,P O R S],[k A A A,k A A B,k A A J,k A A M,k F G J,k G I M,k B L F,k D S M,k A A I,k A D Q,k B L E,k B T G,k G L F,k D J G,k D M I,k A D G,k K K L,k D S F,k E B D,k G L E,k G Q E,k D L K,k J Q M]), ([N E I L,N G O R,P R S T,P M Q R,P A B D,P I L Q,N D F M,P G K M,P F J O,P O R S,N M O Q,P I K M,N L R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E E E,k B L F,k E D I,k E G F,k D K J,k A A K,k B L E,k B B M,k I E Q,k I E R,k E A D,k E L M,k I F B,k K K M,k J K F,k J K G,k J K O,k E D Q,k D L K,k K E I,k F F O,k G E J,k G L E,k D S J]),
  ([P O R S,P A B D,P M Q R,P B D F,P I K M,P I L M,P R S T,N D F M,N E G L,P G K M,P F J O,N L R S,P F M O,P F G O],[k A A A,k A A B,k A A G,k A A J,k A A L,k K J F,k G I M,k G J G,k G F T,k B L F,k D Q T,k E G F,k E K F,k D K G,k A A I,k D E O,k D B J,k B L E,k B B M,k K D K,k I E M,k B L D,k B T G,k E O K,k K K O,k A S J,k B A D,k J B Q,k K K K,k J G J,k J Q M,k J Q S,k A J E,k E M S,k B G S,k E R T,k A J D,k F G J,k J O L,k I I R,k I J A,k G O S,k G Q D,k E S E,k J A F,k J B M,k G E K,k I Q I,k J B S,k G S M,k G S O,k E L M,k D G T,k I J D,k G K O]), ([P J M O,P I L Q,P A D F,P R S T,P D K M,P F J O,N B D G,P E I L,P M Q R,P G I L,P M O R,P E I K,P I K M,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B E J,k B S O,k G A T,k B I R,k E G F,k J E G,k A A I,k B R I,k A A K,k D K D,k F D G,k B S M,k J Q O,k G D A,k B B M,k F B T,k G I A,k I E R,k I E M,k G E G,k E O Q,k J Q S,k D E S,k B J R,k J A F,k B J F,k F Q F,k D L T,k D O M,k J Q M,k A O A,k G R A,k J M M,k I Q G,k E S D]),
  ([N M O Q,P G J L,P A D F,P R S T,P M O R,N K O R,N J M O,P G I L,P I L Q,P E I L],[k A A A,k A A B,k A A G,k A A J,k E L M,k J D B,k B L F,k D Q T,k E G F,k E K I,k G S B,k B B M,k F R L,k I O Q,k K F A,k F D S,k E L L,k J M F]), ([P D F R,P M O Q,P F M O,N K O Q,P G J L,P B D F,P A B D,P R S T],[k A A A,k A A B,k A A G,k E S D,k E S E,k B L F,k E G F,k E K I,k J O G,k B B M,k K E T,k J M F,k E L L]),
  ([P L S T,P G K Q,N D F R,N B D G,N Q R T],[k A A A,k A A B,k A A G,k A A M,k B L F,k E K I,k A R O,k B L E,k K F E,k D T E,k I Q B,k B B Q,k D L T,k G F A]), ([P I L Q,N B D G,P B D F,P A B D,P R S T,N K O R,N D F M,P E I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A B D,k K J F,k K K J,k B L F,k D Q T,k E G F,k E K D,k E K G,k A E B,k A A I,k E K J,k A A K,k D K D,k A B B,k D E O,k B O A,k J A Q,k B L E,k B B M,k D A L,k I E K,k B M O,k I E R,k J A E,k B D B,k E A D,k B D G,k B T Q,k J A G,k A E I,k A I I,k D K J,k B I J,k B I S,k G B I,k J F D,k E Q Q,k D M I,k D L K,k I E M,k I E O,k K F M,k I I Q,k J B K,k K K Q,k E Q L,k K K R,k J Q B,k I E L,k E B D,k J A R,k I F D,k G E Q,k D L Q,k J D A,k K K S,k F G B,k G F I,k K K T,k J B A,k K L A,k G O D,k E L L,k J S F,k I O J,k J B Q,k I Q J,k I A J,k I A K,k D Q F,k D G T,k I E T,k G K O]),
  ([N B D G,P E I K,P A B D,N K O R,N D F M,P R S T,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k K K J,k A B D,k K L B,k B L F,k E G F,k E K E,k E K F,k E K G,k A A I,k E K J,k A A K,k D K D,k B O A,k E A I,k E O L,k B L E,k B B M,k B M Q,k J A E,k J E G,k B T O,k K D K,k B I G,k J F E,k J Q F,k B D E,k G D A,k B G F,k F A S,k G J G,k I E M,k G E S,k B G D,k K E A,k D L T,k D O M,k E S A,k E L J,k E O M,k G E E,k D L Q,k I F D,k E B D,k I A D,k J Q B,k G I A,k G I D,k E O Q,k K F B,k E B O,k I K L,k I Q B,k J O K,k E S E]), ([P J M O,P D I K,P I K M,P B D G,P A B D,P M O R],[k A A A,k A A B,k A A G,k A A L,k E G F,k A A K,k B B M,k F F L,k G E G,k G L E,k I E J]),
  ([N I L Q,N O R T,N K O R,P G J K,N Q R S,N L Q S],[k A A A,k A A B,k A A G,k E O K,k E O M,k E G F,k E K G,k K F B,k B B M,k B T O,k E L A,k G D T]), ([P M O Q,P B D G,P A B D,P I K O,P D I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k E S R,k B L F,k E G F,k A A I,k A A K,k A F B,k B L E,k B B M,k D Q L,k B D G,k J F D,k G F I,k F G B,k I I B,k G M Q]),
  ([N G M O,P B D G,P A B D,P M O R,N K O R,P G J K,N Q R S,N L Q S,P I K O,P D I K,P G I L],[k A A A,k A A G,k I I B,k K L G,k B G T,k G M Q,k J Q S,k J F D,k K L F,k F G E]), ([P E I K,P A B D,P R S T,N K O R,N D F M,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k K K J,k K L D,k B L F,k D Q T,k E G F,k E K D,k E K F,k E K G,k A E B,k A A I,k A A K,k D K D,k D E O,k B O A,k J A Q,k B L E,k B B M,k D A L,k I E K,k B M O,k I E R,k J A E,k B D B,k E A D,k B D G,k B T Q,k J A G,k A E I,k D K J,k B I J,k B I S,k G B I,k J F D,k E Q Q,k D M I,k I E O,k K F M,k K L G,k A S J,k K K Q,k E Q J,k E Q L,k K E A,k K L E,k E I O,k E L M,k E S G,k G S B,k D S F,k K L I,k B K S,k G F K,k B K R,k K L F,k E S M,k J D B,k A J T,k I O Q,k A J D,k E S D,k J B Q,k J M I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N M O Q,P A D F,P R S T,P M O R,P I L Q,P E K M,N D G I,P A B D,N E I L,P B E I,N K O R,N I J M],[k A A A,k A A B,k A A G,k A A L,k E L M,k B L F,k D S M,k E D I,k E K I,k E M E,k A A K,k A T Q,k B L E,k F D A,k F F L,k G I D,k B A R,k G R B,k G L F,k G L I,k K F A,k D M I,k D G M,k E E F,k K L E,k D L K,k G S L,k J M E,k J Q S,k E S D,k I Q G]), ([P A B D,N D F M,P R S T,N K O R,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k K K J,k A B D,k K L J,k B L F,k E D I,k E G F,k E K D,k E K F,k E K G,k A A I,k E K J,k A A K,k D E O,k B O A,k A B B,k A S G,k A T M,k D K I,k B L E,k B B M,k D A L,k B M O,k E B K,k B A S,k I E Q,k B A D,k D J G,k D Q A,k E A D,k B D G,k B T Q,k B A R,k A S I,k A D G,k G B I,k I F B,k J E R,k J E S,k J F D,k E Q Q,k D K O,k K F M,k K K Q,k E F I,k E Q L,k K E A,k B B F,k E E B,k K L K,k F G B,k G F I,k G I A,k I I A,k J Q B,k G M Q,k G O G,k G R D,k E B D,k I F D]),
  ([P M O Q,P B D J,P D E L,P R S T,P A E I,N K O R,P B D G,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K J,k B L F,k E D I,k E G F,k E K F,k E K G,k A A I,k A A K,k B L E,k B B M,k B T M,k D B M,k G I A,k E A D,k B M A,k J F D,k J Q B,k F M S,k G J G,k A G T,k G T R,k E F R,k E L T,k K E A,k G K M,k I G R,k G E Q,k E L R,k G J F,k J M Q,k E G A,k F B D,k I L J,k I D B]), ([N Q S T,P A B F,P R S T,P M O R,P B D M,P D E L,N M O Q,N D J M,N L Q S,N L M Q],[k A A L,k E G A,k E R D,k A A K,k I L I,k I L S,k J M L,k I D F,k F B D]),
  ([P M O R,N E I K,N K O R,P R S T,N M O Q,P B D G,N A B D,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B S O,k G J T,k B L F,k E D I,k E G F,k E K D,k E K F,k D F A,k D F B,k E F G,k E J F,k E Q J,k A A K,k B S M,k B L E,k B B M,k K D G,k K E A,k B E K,k F M O,k G I D,k D J G,k E A D,k G E G,k G K J,k G K M,k B I I,k I E I,k F K J,k G D A,k F J M,k E E G,k G L S,k K L O,k G I L,k K F B,k J Q L,k E D O]), ([P I K Q,P E G J,P A D F,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k B L F,k A A I,k D K D,k B L E,k E A D,k J G I,k J Q L,k F D Q,k I I R]),
  ([P E G J,P O R S,P R S T,N J O R,P G I Q,N E I K,P A D F],[k A A A,k A A B,k A A G,k A A J,k A A M,k K J F,k A T M,k A A I,k A S G,k D E O,k J A A,k B T G,k B J F,k K L R,k D J B,k B A G,k E E M,k J K I,k J R Q,k F G J,k G Q E]), ([N D F M,P B D F,N K O R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k K K J,k K L L,k B L F,k E D I,k E G F,k E K F,k A A I,k E K J,k A A K,k D E O,k B O A,k D E S,k D F B,k B L E,k B B M,k D A L,k A L B,k I E Q,k I E R,k E A D,k B T Q,k D J G,k B I K,k I F B,k J E S,k J Q E,k E Q Q,k G K J,k G K T,k D F J,k G D B,k K L M,k B M B,k E L M,k E M A,k K L Q,k E Q L,k K D K,k G I M,k E F S,k I K O,k K L S,k E B D,k B J I,k F J L,k G E K,k I K R,k I L I,k J K K,k I B E,k F O B]),
  ([P B D F,N K O R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k K K J,k K L T,k B L F,k A A I,k D E O,k B L E,k D A L,k E A D,k B T Q,k J F D,k E Q Q,k F I O,k F I S,k E Q L,k J G F,k K K I,k E M S]), ([N E I K,P G J M,P A B D,N M O Q,P R S T,P O R S,P F J K,P J K O,P F M O,N B D F,P M Q R,N G O R,P G K M,P F J O,P I L Q,P I K M,N L R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k B L F,k E D I,k A A K,k B L E,k B A D,k D Q A,k E A D,k K K O,k G R B,k A L O,k I J S,k F T Q,k J K F,k E D Q,k K E I,k E T K,k F S O,k G T I,k E L M]),
  ([N E G J,P O R S,P R S T,P I L Q,N L R S,N M O Q,N B D G,P M Q R,P A B D,N G O R,P G K M,P F J O,P I K M,N B D F,P I L M,P F M O,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k B L F,k D Q T,k E B D,k D K E,k A A I,k A A K,k B L E,k B G T,k B J I,k B L D,k B B R,k G B G,k J S B,k B D F,k K M B,k K K E,k A L B,k G S I,k G S J,k G S K,k I F B,k K K O,k E L M,k D G T,k D R E,k D L K,k J B Q,k J B T,k G K R,k J G J,k J K G,k F D Q,k F G J,k I J D,k G Q D,k G K O]), ([N D F M,P E G J,N B D F,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k A A F,k A A K,k D K D,k E L E,k A L B,k I E M,k F O T,k G R A,k B J F,k D O M]),
  ([N F J K,N M O R,P K Q R,P A E F,P F G L,P G L Q],[k A A B,k A A L,k J F K,k D T J,k A A K,k K A R,k F E I]), ([N M O R,P A B D,P R S T,P J K O,P F M O,N B D F,P M Q R,P G K M,P F J O,P I K M,N L R S,P F G L,N B D G,P I L M,P F G O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K I O,k D B J,k D B L,k B L F,k E K F,k E Q L,k A A K,k D E O,k B L E,k K D K,k G F T,k E A D,k E J S,k E O K,k F F B,k G B G,k K M D,k K M E,k A L O,k F T Q,k B G S,k J K F,k J G I,k J G J,k E M S,k D I S,k D O D,k A D E,k G R A,k K M F,k K K E,k E D Q,k K M B,k K E I,k E I O,k F S O]),
  ([P J M O,N A D F,P I K M,P M O R,N B D F,P D G M,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k D Q T,k E G F,k A A K,k D K D,k B L E,k B B M,k F S L,k G E G,k G K R,k A M R,k B J I,k D G T,k A I L,k E B D,k F R E,k G R A,k G T A,k D G D,k G K Q]), ([P E G J,N A D F,P F J K,N K O R,N O R T,N L Q S,N Q R S,N M O Q,P M O R,P G J M,N B D M],[k A A A,k A A B,k A A J,k A A L,k A A M,k A T E,k G T E,k E K J,k D K D,k D G D,k D O B,k D O D,k A I O,k F O R,k F Q K,k J Q R,k J Q S,k E M S,k E O M,k K F B,k E I J,k F R B,k F S G,k D Q F,k G K Q])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N B E G,N M O Q,P M O R,P I L Q,P I J M],[k A A A,k A A B,k A A J,k A A M,k D Q T,k D K D,k D O D,k G S S,k J Q S,k F Q K]), ([P D F M,N K O R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k K K J,k K M A,k E K Q,k B L F,k D J T,k E D I,k E G F,k E K D,k E K F,k E K G,k A A F,k A A I,k A A K,k A R O,k D E O,k B O A,k B L E,k B B M,k D A L,k D K B,k B M O,k E A D,k B D G,k B T Q,k F M F,k F R O,k G B I,k J E R,k J E S,k J F D,k J Q E,k J Q G,k A K I,k E Q Q,k A E L,k D F F,k D K T,k K F M,k A L O,k F T B,k K M G,k A L M,k E Q J,k F D G,k F O M,k F T E,k F T F,k E T I,k K M I,k A S D,k K E A,k E I O,k E L M,k D T J,k G T I,k K M J,k E B D,k K L F,k K M K,k G K F,k G T G,k D G I,k G M A,k A S J,k J D B,k J G J,k I D A,k I T R,k E T R]),
  ([N K O R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K J F,k K K J,k K M A,k K M L,k E K Q,k B L F,k D Q T,k E D I,k E G F,k E K D,k E K G,k A A I,k E K J,k A A K,k D K D,k D E O,k B O A,k D F I,k D L G,k B L E,k G S I,k B B M,k D A L,k A L B,k B M O,k G S J,k B E I,k E A D,k B D G,k B T Q,k A K F,k G R B,k D G T,k B D I,k G B I,k J Q E,k E Q Q,k A E M,k D K T,k D Q A,k K F M,k K M E,k K M G,k J A F,k G E G,k E L M,k J B F,k F G B,k G F I,k G S F,k J B A,k D Q F,k G O D,k I E T,k G K O]), ([N D F M,N B E I,N G K O,P I L O,P M O Q,P G J K,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D L G,k D Q T,k E G F,k E K E,k A A I,k E K J,k A A K,k D K D,k G S I,k B B M,k B K F,k F G B,k B J K,k I F D,k G I A,k F M I,k B J J,k B M A,k A E L,k I E M,k B L R,k D L T,k J A S,k J A T,k G O E,k D G I,k D K M,k G L A,k I E T,k D Q F]),
  ([N F M R,P F J O,P J O R,N E G J],[k A A A,k A A B,k A A G,k A A J,k E G F,k A A I,k B B M,k J K A,k J J E,k E B J]), ([P A D F,N B D F,N E G J,P I L O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k K M M,k E B D,k E D I,k E G F,k E K E,k A A I,k E K J,k B G T,k B B M,k D A K,k B B R,k G B J,k G D L,k G D M,k G D Q,k G D R,k G D T,k B D F,k B L J,k K D M,k K F R,k E K O,k E L A,k F B S,k E L T,k B T R,k G F B,k D L E,k G R B,k K M Q,k K M O,k F D L,k F D M,k K D T,k K E L,k E R G]),
  ([P F M R,P B E I,P A B D,P G J M,N K M R,P K Q S,P K O Q,P D F M,P R S T],[k A A A,k A A B,k A A J,k A A L,k A L T,k E R Q,k F T L,k E D I,k E K E,k A A I,k A A K,k A L R,k K D T,k G R B,k K D M,k E R G,k K E L,k E T M,k F S R,k G T I,k E L O]), ([P D F M,N B D F,N E G J,P R S T,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M L,k K M R,k E B D,k E D I,k E G F,k A A I,k E K J,k B G T,k B B M,k D A K,k B J K,k B B R,k G B J,k F F D,k F R S,k G D L,k G D M,k G D O,k G D Q,k G D R,k G D T,k B D F,k B L J,k A B Q,k D F F,k K F R,k E K O,k E L A,k E L T,k B T R,k G F B,k F T B,k D I O,k J F E,k A M L,k A S K,k D O D,k E S S,k A S J,k G K F,k D G I,k G R B,k K M S,k A K M,k J J D,k J J E,k K M Q,k E L B,k J S M,k E B J,k D A F,k F T A,k E A Q,k J I O,k E E K,k I A L,k I A S,k I S K,k G T O,k E T L]),
  ([P M R S,P I O R,P A B D,P B D G,N I J M,P F M R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k F G G,k D S M,k E G F,k A A I,k A A K,k G M Q,k B B M,k A D O,k G I I,k B D G,k G L F,k J S R,k G F R,k D M L,k I M M]), ([N M R S,N I J M,P K Q S,P G J M,N K M R,P K O Q],[k A A A,k A A B,k A A G,k A A J,k E L O,k K D T,k E G F,k E K E,k A A I,k B B M,k K D M,k G E M,k E R G,k K E L]),
  ([P F M R,P M R S,P B D G,N I J M,P R S T,N O R S,N G K O,P E L O,P D E I,P G K M],[k A A J,k F M T,k G T S,k I G S,k I G T,k E E K,k D F B,k K O A]), ([N D F M,P B E I,P I L O,P R S T,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k K M M,k B G T,k D S M,k E D I,k E G F,k A A I,k E K J,k A A K,k B B R,k G Q T,k B B M,k D A K,k B J K,k I F D,k A L B,k I E T,k G D M,k G D Q,k G D R,k G D T,k B J J,k A M E,k G R D,k A I E,k K F R,k B B A,k E F B,k J B E,k E F E,k A S E,k G F B,k D K J,k E A A,k I E Q,k K O B,k G E L,k J S O,k J S R,k E F R,k D S D,k K O D,k B G B,k J J A,k I G D,k E E K]),
  ([N F M R,P D E I,N D F J,N O R S,P J O R,N E G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k K M Q,k E B D,k E G F,k A A I,k I F K,k B B M,k E E K,k J J D,k J J A,k J S M,k E A Q]), ([P D F M,P I L O,N E G J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M L,k K M T,k E B D,k E G F,k E K E,k A A I,k E K J,k B G T,k B B M,k D A K,k B B R,k G B J,k G D M,k G D Q,k G D R,k G D T,k B D F,k B L J,k D A A,k K D M,k K F R,k E K O,k E L A,k F G S,k F I O,k E L T,k J F E,k A S K,k A S J,k D K J,k K O F,k F J A,k F J B,k K D T,k K E L,k E R G]),
  ([P I L O,N E G J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k K M M,k K O G,k E B D,k E D I,k E G F,k E K E,k D K E,k A A I,k E K J,k A A K,k B G T,k K O E,k B B M,k D A K,k B J K,k I F D,k A L B,k B B R,k G B J,k G D M,k G D Q,k G D R,k G D T,k B J J,k B L J,k K D M,k K F R,k E K O,k E L A,k I E M,k B L R,k E L T,k G F B,k B K F,k J A S,k J A T,k A G Q,k D G I,k D K J,k D K M,k D Q I,k I E Q,k K O F,k I E T,k K O B,k D Q F,k F G G,k K O D,k G L A,k D L T,k G O E]), ([N E G J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O I,k B L F,k E B D,k E G F,k E K E,k A A I,k E K J,k A A K,k E A G,k B B M,k B B S,k B D G,k G D M,k G D Q,k G D R,k K D M,k K F R,k E K O,k E D S,k E L F,k E O G,k E O J,k K D T,k G E D,k G F R,k A T D,k E B R,k J J I,k F G G,k F T L,k G O M,k I F D,k D L Q,k I E A,k D E S,k G L R,k G M Q,k D M S,k I M O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D F R,N A D J,P E G L,N B D J,N L O Q,P L O R,P D E L],[k A A A,k A A B,k A A M,k I O O,k B L F,k D Q I,k E L F,k I Q M,k G L O,k G R K,k D G D]), ([N D E I,N O R S,N D F J,P F R S,P R S T,P F R T,N L O Q,N A F M,N G J M,N J M R,P B E J,N J M O],[k A A A,k A A B,k A A J,k A A L,k A A M,k K O J,k D R I,k D S K,k D E S,k A A I,k E K J,k A I J,k D K D,k A D O,k J R O,k G L E,k D L K,k D M G,k J Q D,k E O J,k J R L,k A O F,k E B R,k A I T,k I E D,k E S S,k G O F,k K O K,k E S D,k F D S,k G R A,k G K Q,k D G D]),
  ([P D F R,P B E J,N D F J,P F R S,P R S T],[k A A M,k F D S,k F J I,k K O J,k G K Q,k G R A,k D G D]), ([N I L O,P D E I,N L O Q,N B F M,N D F R,N G J M,N J M R,P B E G,N O R S],[k A A A,k A A B,k A A L,k E D S,k E O J,k B L F,k E K J,k I E E,k J R L,k E L F,k I A A,k E B R,k I Q M,k G R K]),
  ([N B D J,P E I O,P B E I,P F S T,P B D F,P D K M,N A F M,N D F R,P K O R,P E G J,P A E G],[k A A A,k A A B,k A A J,k G K I,k D M M,k A A I,k G M S,k I Q L,k I A M,k E K O,k I Q R]), ([N O R S,N A B E,N A F M,P F S T,P F R S,P R S T,N K M R,N B F M,N D F O,N J M R,N D F M,P F R T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K J F,k K M M,k K O J,k E K L,k E D I,k E K E,k A A I,k E Q L,k A A K,k D G D,k D E O,k B R B,k K D M,k B S O,k A D O,k A G T,k A L B,k A G L,k I A D,k D J M,k G R A,k K O M,k K O L,k I E Q,k K O O,k J S R,k I J B,k J Q D,k E A Q,k D G I,k D I S,k E A I,k J R J,k G K L,k J S Q,k E E K,k F B D,k E F S,k I I J,k I I O,k K O Q,k G M R,k I A A,k I A B,k D F B,k I I F,k A O S,k G G L,k D F R,k I L O,k I D E]),
  ([N G I L,N E O Q,N Q R S,N K M R,N I K M,P D G J,N D F M,N A F J,P G I O,N F M O],[k A A M,k K G T,k E A I,k B B I,k J S T,k E F S]), ([P O R S,N J M R,N K M R,N D F M,N A F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k D J O,k K J F,k K M M,k K O J,k E K L,k D J M,k E K E,k A A I,k D K D,k D E O,k D A A,k D A O,k G J B,k G J L,k K F R,k B E A,k K D M,k A I O,k F O R,k G J G,k D A M,k B F D,k E A E,k K B S,k A L J,k A I M,k F Q S,k G G T,k G B I,k I D R,k B S D,k J D Q,k J S M,k E A Q,k K O S,k J E T,k J Q I,k E D S,k E O K,k K G K,k J R E]),
  ([P M R S,P F M R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B G Q,k F G G,k F M T,k F T L,k J O J,k J O S,k K M M,k K O J,k B L F,k E G F,k E K E,k A A F,k A A I,k E K J,k A A K,k D K D,k B G O,k E L E,k G J O,k A D O,k A L B,k B D Q,k G I I,k A I O,k I E L,k F O T,k B F J,k D A A,k K D M,k G L J,k G G D,k K O T,k I E T,k B F Q,k B S O,k E I M,k E A O,k D Q F,k B I D,k K O L,k K O M,k J S R,k A M D,k E A Q,k K O R,k J R J,k A A Q,k G L G,k G O A,k E E K,k D O D,k I I J,k J Q D,k G M R,k E O J,k D M M,k I Q M,k J D S,k G O F,k D Q I,k G L O]), ([N K M R,P J M R,P D G J,N G J K,N M R S,N I K Q,N I K O,P D E I,N D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E M J,k B L F,k E I F,k A A I,k A A K,k E A E,k I E R,k B L E,k K D M,k A L B,k I F B,k B A E,k E D K,k E D O,k B A D,k D R G,k K D T,k E D S,k G G L,k E E I,k E F O,k E R G,k J Q A,k G D E,k K E L,k D L K,k I G Q,k F F R,k D F B,k G L E]),
  ([P O Q S,P I O Q,P B E J,P R S T,P D E I,N K R S,N D F J,N I K M],[k A A A,k A A B,k A A L,k J T T,k J T M,k D R G,k E D J,k E K J,k I O L,k J M J,k K O M]), ([N A B D,N J K O,P K M R,P E L O,P E G J,P A E G],[k A A A,k A A J,k A A L,k G K I,k D F B,k E K J,k I I G,k F J R]),
  ([N F R T,P D G I,N D F M,P Q S T,N I K M,P M Q S],[k A A A,k A A B,k A A L,k A A M,k J O I,k E K J,k A A K,k I K F,k A L B,k E A T,k D R G,k K A E,k J O E]), ([N G I O,N G I L,N D F M,P K M R,N L O Q,P R S T,P D E I,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k B L F,k D S M,k A A I,k D A B,k E K J,k A A K,k D I S,k D O D,k E A Q,k E A R,k B L E,k A J G,k D A K,k D B K,k A L B,k A G L,k B Q Q,k E A D,k A I M,k D R G,k G R A,k B I M,k G B F,k G B L,k F F E,k G G F,k G G J,k B M T,k K Q D,k B O E,k E M I,k E A L,k E F O,k E R G,k G G L,k K Q E,k G L E,k D L K,k K Q F,k E S E,k I O R,k I O S,k K A K,k E A T]),
  ([P A B D,P G I O,P R S T,P K M R,N L O Q,N D F M,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K O J,k B L F,k A A I,k D A B,k E K J,k A A K,k D O D,k B L E,k G D E,k D B K,k B R O,k G A S,k A L B,k E A D,k B R M,k D S F,k D R G,k G R A,k G B F,k F F E,k G G F,k E M E,k G L E,k E M I,k G I A,k D L K,k I G G,k I I K,k B F T,k E T B,k D M M,k I Q K,k E S D,k E S E,k J M Q,k J O I,k E O S]), ([N O Q S,N A B D,P K M R,P F J K,P E G J,P A E G,N I K O,N L O Q],[k A A J,k E M L,k E F O,k A A I,k K Q E,k G G L])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F R S,N Q S T,P D E L,N D J K,N I K M,P I L Q,P F J K,P K Q S],[k A A L,k J M K,k D S Q,k I L F,k J M J,k E G A,k J T K]), ([N G I L,N L O Q,P K M R,P D E I,P R S T,N K R S,N D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K Q G,k B L F,k A A I,k D A B,k E K J,k A A K,k A S K,k D I S,k E A I,k K Q I,k B L E,k D A K,k D B K,k A L B,k A S J,k A A S,k D F B,k G K I,k E A D,k D R G,k D G I,k F J R,k G B F,k G B J,k G B L,k F M J,k G G F,k G G J,k A O T,k E D J,k E M E,k K Q J,k G K L,k A O S,k K G G,k D F R,k E O A,k K Q K,k F B D,k I D D,k I D G,k I L M,k J T S,k E G A]),
  ([N L O Q,P K M R,P R S T,P D E I,N K R S,N D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K O J,k K Q L,k B L F,k D S M,k E K F,k A A I,k E K J,k A A K,k A I K,k J E G,k B L E,k A J G,k A L B,k B E A,k I E L,k G G J,k B I G,k F Q Q,k A L J,k G B F,k D Q F,k E M E,k G I A,k J Q D,k B O T,k E D S,k E O G,k I D S,k I E E,k K G G,k I Q K,k E O M,k K O M,k J M O]), ([N D F M,P D E I,P R S T,N M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k B L F,k D S M,k E D I,k E K E,k A A F,k A A I,k E K J,k A A K,k A I K,k B L E,k A J G,k I E Q,k D A K,k A L B,k B E A,k F O R,k E A D,k A I M,k E L O,k D R G,k A L J,k G B J,k G B L,k B R L,k K Q B,k G G T,k D A B,k F F E,k F M J,k G B F,k G G J,k K Q M,k D B K,k D B F,k G I O,k K E F,k G G F,k D B E,k I D S,k J S J,k E D R,k B A J,k D J I,k E A G,k E E I,k G K M,k G B Q,k G B S,k I D T,k G D E,k F A M,k E E B,k A M J,k D L L,k K F T,k A M I,k G L E,k E G D,k D F D,k D F O,k I L D,k G R S]),
  ([N O Q S,N J K Q,P K M R,P E G J,P D F M,P F M R,N E G L,N J M Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G D,k E O S,k E R G,k A A I,k E K J,k J S G,k G D E,k E A G,k D I T,k D O F,k J E G,k F R T,k G R A,k E R Q,k D F D,k G K I,k I L G,k F J R]), ([N A E G,N F M S,N Q S T,N J M Q,N G J M,N E G L],[k A A G,k A A M,k D J E,k D I S,k B B S,k J Q K,k J L F,k E O M]),
  ([N A B D,N L O Q,N F R S,N Q S T,P K Q S,P D E I,P K M R,P E G J,N E G L,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k A A F,k A A S,k D F B,k A A I,k E K J,k A A K,k A R O,k B L E,k D B B,k D G D,k B R O,k D G B,k E A D,k E R D,k B R M,k G B F,k J M L,k F L G,k F L S,k E M E,k D T J,k F T B,k F R T,k J M J,k D F G,k E M K,k F J D,k K Q R,k G K I,k F J R,k I E E,k K Q K,k E D S,k E A I,k J F E]), ([N Q S T,P K M R,N E G L,N F R S,P E G J,P D F M,P F M R,P D E I,N K R S,N I K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A S T,k E O A,k E L B,k E K E,k D K G,k E K J,k A A K,k A R O,k D K M,k B R M,k F O S,k A I D,k A I M,k F O J,k D T J,k F R T,k J M J,k J M K,k A K D,k B R K,k K Q Q,k K E B,k K Q S,k E R Q,k D K T,k G R A,k D O D,k D O Q,k J Q I,k J M G,k E O M]),
  ([N I L Q,P Q S T,P D E I,P K M R,P E G J,N E G L,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A T B,k E K E,k A A F,k D K G,k A A I,k E K J,k A A K,k E A I,k B J F,k B R O,k B E A,k B B S,k J E G,k B I E,k B R M,k F R T,k G G J,k G B F,k F Q B,k E M E,k B S L,k K G G,k J Q D,k E O G,k G F E,k G I O,k D J D,k G K S,k F D B,k I D S,k E D R,k E E B,k G B Q,k K F T]), ([P K M R,P D E I,P F M R,N E G L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K Q A,k B L F,k D S M,k E D I,k A A I,k D A B,k E K J,k A A K,k A R O,k K Q O,k B L E,k A J G,k D A K,k D B K,k B R O,k A I D,k A L T,k E A D,k F Q Q,k B R M,k G B F,k G B J,k G B L,k D Q F,k F O J,k F Q L,k E M E,k D T J,k F R T,k G G F,k G G J,k G G T,k K O M,k E M I,k K Q T,k J M L,k F T K,k K G G,k K R A,k J G G,k D I S,k D O D,k E A G,k G R A,k J S I,k E R Q,k K Q J]),
  ([P J M R,P D F J,P K Q R,N K M R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A K,k A R O,k F S R,k D K B,k K E L,k F O J,k E L A,k D T J,k F S G]), ([P B E G,P A B D,P K Q R,N E G L,P Q S T,N K M R,P J Q R,P D M R,P E G J,N M R S,N B D F],[k A A A,k A A B,k A A G,k A A M,k E Q B,k G R A,k E I A,k E K I,k A R O,k F L O,k K R D,k A R Q,k E I R,k E L O,k A G E,k G T E,k F R M,k E T M,k D K T,k K B L,k K E J,k K E L,k E D D,k E I J,k J K R,k F S G,k F L K,k D T J]),
  ([N B E G,P I L Q,P K O R,N G J K,P I L O,N G K L],[k A A B,k A A G,k A A J,k A A M,k D O M,k A A I,k D K D,k D O D,k F Q J,k J E G,k J Q A,k J Q Q,k G G L]), ([P B D F,P F J K,N I K O,P K Q R,P Q S T,P E G J,P I L O,N K M R,P D F M,P F M R,P M O R],[k A A A,k A A G,k A A J,k A A M,k B M R,k E R Q,k F J B,k F I O,k A A I,k D F B,k K E L,k J F E,k K D M,k E L A,k D I S,k J G D,k G K I,k K G G,k F K F,k E F O,k E M L,k I I G,k G G L]),
  ([N B D F,P B E G,N E G L,P Q S T,N K M R,P J Q R,P D M R,P E G J,N M R S,P K Q R],[k A A A,k A A B,k A A G,k G R A,k K R E,k E I A,k K R D,k D F F,k E L O,k F R M]), ([P I L Q,P Q S T,N K M R,P D F M,P F M R,P R S T,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A L T,k F T L,k K M L,k K O J,k E K L,k B L F,k E K E,k D K G,k A A I,k A A K,k A L R,k D A I,k D A A,k A T B,k B L E,k F O R,k D A K,k K D M,k D A F,k B J F,k E A D,k B O T,k E I K,k G B J,k K R F,k B S A,k B S F,k K R I,k E R Q,k F J B,k F J I,k K R G,k D F B,k K E L,k J M D,k D Q J,k D R G,k E G K,k B O M,k A E O,k F I B,k F I F,k E A T,k F K F,k J F L,k K B E,k E F O,k E M L,k I I G,k K A S])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P B D F,P Q S T,P G I Q,N I K O,P K Q R,P E G J,P F J K,N K M R,P D F M,P F M R,P M O R],[k A A A,k A A B,k A A G,k A A J,k F J B,k F I O,k K R G,k E K E,k A A I,k J F S,k K D M,k K G G,k E O G]), ([N M R T,P Q S T,P E I L,P D F M,P M O R,P F M R,P A B E,P D E J,P K Q R,P F J K,N K M R],[k A A A,k A A B,k A A J,k K E L,k E K E,k A A I,k E L A,k K D M,k F M L,k F R B,k F S G,k D Q F,k A G F,k G K Q,k E T T,k F D G,k D T R,k J A K,k K G G,k E O G]),
  ([P J K O,P A B E,N A D F,P K O R,P D E J,P F J K],[k A A B,k F Q T,k F S D,k D Q F,k G K Q]), ([P Q S T,N K M R,P F M R,P D F M,N E G L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A L T,k F T L,k K J F,k K M L,k K O J,k K R J,k E K L,k B L F,k E K E,k E K F,k D K G,k A A I,k A L R,k D E K,k D A A,k E A I,k B L E,k B L S,k K D S,k A I O,k F O R,k D A K,k K D M,k J E G,k B I G,k E M A,k E B T,k E E B,k G B J,k B J B,k K R K,k K R I,k D G D,k K R L,k F D M,k K R M,k E I I,k J Q A,k K D T,k E O G]),
  ([P F J K,P J K O,P E L Q,N G J O,P I L Q,P K Q S,P D F M,P F M R,P O Q S,P R S T,P B E G],[k A A G,k A A J,k A A L,k A A M,k A L T,k G G M,k K J F,k K M L,k K O J,k B T Q,k F S D,k A G L,k E Q R,k G R A,k K O M,k E R Q,k F I S,k J M K,k D F B,k J G G,k I L F,k D I S,k F K B,k G K I]), ([P D E I,N E G L,P R S T,P F M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K Q A,k K R B,k B L F,k E G F,k E K E,k E K F,k D K G,k A A I,k E K J,k A A K,k A T B,k K Q O,k D A I,k E M J,k B L E,k K D S,k D A K,k K D M,k F O R,k B J F,k K R O,k D A F,k E A D,k E B T,k E G A,k E O M,k E R G,k E I K,k F M F,k F R O,k G B J,k G B L,k B O T,k K D T,k B S A,k E O A,k K R F,k E I I,k F Q F,k A G D,k K R Q,k D R G,k D T J,k A S D,k F L G,k F L J,k F L M,k E L O,k K B B,k K B D,k E M R,k J F J,k J F K,k K B K,k E A T,k D I E,k D K T,k J K Q,k F B Q,k E R L,k I K D,k D F B]),
  ([N K M R,N Q S T,N G J M,P E I L,P R S T,P M O R,N B D G,P F J O,P M Q R,P A D F,P E I K,P G L M,N L O Q,P G I L,N M R S],[k A A A,k A A B,k D T A,k E M J,k E K F,k K D S,k E O M,k B O T,k K K R,k J Q D]), ([N D F R,P L Q S,N K R S,N B D G,P K M R,P D G K,P G L O,P L O R],[k A A J,k A A L,k A A M,k I O T,k I Q E,k D K D,k E B K,k D M D,k I O G,k J S E]),
  ([N Q S T,N B D G,N D F M,P G L O,P F G L,P O Q T,N D F J,P B E J,P R S T,P A B D,P B D F,N K R S,N L O Q,N O R S,P G I L,P E I L,P M O R,P F J O,P M Q R,P E I K,P G L M,N M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D E F,k K O J,k A B D,k B I T,k K Q O,k E L B,k A A I,k A A K,k D K D,k A B B,k G D F,k A I J,k B R F,k I E L,k D L J,k F Q A,k K R S,k B J F,k G B F,k D L T,k E M E,k G I A,k J Q D,k B O R,k E O J,k E O M,k K R T,k E S D,k J M G,k J M Q,k D M D,k I G J]), ([P K M R,P Q S T,P O Q S,P F J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k B L F,k E K J,k B L E,k G G J,k E A D,k K G G,k G B F,k E M E]),
  ([P J K O,P B E G,P F M R,N E G L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K Q A,k K R R,k B L F,k E K F,k A A F,k D K G,k A A I,k A A K,k B S B,k G J Q,k A G L,k A T B,k F L Q,k A I J,k D E S,k D K I,k D K J,k B L E,k E B Q,k B E L,k B S A,k E Q L,k B J F,k D S F,k A S J,k D R T,k B E S,k D B K,k B B S,k J E G,k G B J,k B E E,k F F I,k F S D,k G G L,k G G T,k G L E,k G R A,k B T L,k E M L,k E M M,k D L T,k E R Q,k E S A,k E B R,k I E L,k K S A,k E I R,k K S B,k E J I,k I E M,k E B L,k I Q A,k E S E,k J O F,k J O K,k K E L,k I K L,k E B O]), ([N K M R,N I L O,N M R S,P K O Q],[k A A A,k A A B,k A A J,k K D T,k E K E,k A A I,k E O G,k K D M]),
  ([N F R T,P D G L,N D F M,N E G L,P Q S T,P M Q S,P F J K],[k A A A,k A A B,k A A L,k J O I,k E K F,k E K J,k I K G,k J O E,k E B T,k K F L]), ([N O Q S,N M R T,N E G L,P L Q R,P A B D,P B D F,N D F M,P M Q S,P F J K,N B D G,P F G L,N I O Q,N I L O],[k A A G,k A A J,k E O S,k E O G,k A A F,k A A I,k E B Q,k G F E,k D M B,k K S F,k E S E,k I Q D,k I Q F,k K F T,k E B T]),
  ([P B E G,N E G L,P R S T,P F M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K O J,k K Q A,k K R R,k K S D,k B L F,k E K E,k A A F,k A A I,k E K J,k A G L,k A T B,k G Q S,k A I J,k D E S,k D K I,k D K J,k E K O,k B L E,k E B Q,k F L O,k B J F,k A I M,k A S J,k K D L,k D R T,k B B S,k J E G,k J Q A,k D B K,k K S E,k G G F,k B R O,k F F E,k F R T,k G B F,k G G J,k B T R,k G G T,k G L E,k G R A,k E M I,k K G I,k D L L,k D L T,k E R Q,k E O J,k G D E,k D B E,k B O R,k K S G,k K E F,k K G G,k E B R,k E O I,k E O M,k K S A,k K R T,k I F M,k E S D,k D M D,k J M G]), ([P K M R,N Q S T,P G L Q,P F G L,N B D G,P G L O,P R S T,P G I L,N K M Q,P E G K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K O J,k E K K,k J E G,k D A B,k D K D,k B R O,k F R T,k G G J,k A I O,k A I S,k F Q G,k G G T,k K G I,k F Q Q,k A I R,k J Q F,k J Q O,k D Q F,k E O J,k E O M,k J M G,k K R T,k K O M])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N Q S T,P G I L,N M R S,P G L Q,P F G L,N B D G,P G L O,P R S T,N K M Q,P E G K],[k A A A,k A A B,k A A G,k A A J,k A A M,k B I T,k K M M,k K S J,k E K F,k A A I,k D K D,k K D S,k G D E,k F Q J,k E O M,k E O S,k J Q Q,k K D T]), ([N K M R,N E G L,P F M R,P R S T],[k A A B,k A A G,k A A J,k A A M,k K O J,k K Q A,k K S I,k D K G,k A T B,k E J I,k E M J,k A E D,k D O B,k D O D,k D O O,k D O Q,k B J F,k G B E,k B B S,k D O M,k I E M,k K S K,k K R O]),
  ([N E G L,P F M R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K O J,k K S I,k K S L,k D K G,k A A I,k E K J,k A T B,k A E D,k D O B,k D O D,k D O O,k D O Q,k D A B,k B J F,k G B F,k B B S,k J E G,k D B K,k D O M,k E M E,k G F E,k G G J,k G G F,k F Q G,k K S J,k J Q F,k K G G,k E O G]), ([P K M R,P Q S T,P E G L,P E G J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E K E,k A A I,k E K J,k A A K,k A S K,k D K D,k B R O,k B E A,k J E G,k A I O,k I E D,k B R M,k F R T,k K S B,k F Q Q,k A Q D,k F Q B,k E Q J,k D Q F,k G A I,k J Q D,k E O G,k G I O,k I D R,k F D B,k F I I,k G K Q,k G R A,k D G D]),
  ([N O Q S,N L O Q,P G I L,N G J K,N I K O],[k A A B,k A A G,k A A J,k E O G,k E M L,k J E G,k A A I,k J Q A,k G G L]), ([P Q S T,P F M R,P E G J,P K O R,N M R S,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S O,k B L F,k E K D,k E K E,k E K F,k A A F,k A A I,k E K J,k A S I,k A S K,k D K D,k D A A,k E J I,k B L E,k K D S,k E L E,k D A K,k K D M,k J E G,k A I O,k F O R,k B K D,k B I G,k F O T,k I E O,k G B J,k B J F,k K S Q,k A T I,k K D T,k F Q J,k E I I,k J Q Q,k F Q T,k F S D,k B Q J,k D Q F,k B Q I,k E A T,k K R K,k G R A,k D G D,k G K Q,k K R L,k F D M]),
  ([N K M R,P O Q S,N G K O,N Q S T,N M R S,P G I L],[k A A A,k A A B,k K D T,k E K F,k J Q Q,k K D S,k E O M]), ([P O Q S,P E G L,N Q S T,P R S T,N M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k B L F,k E K E,k E K F,k A A F,k E K J,k A A K,k A S K,k D K D,k E L E,k B E A,k J E G,k A I O,k I E D,k F O T,k B J F,k A T I,k F Q J,k K S S,k B R O,k F Q G,k F Q Q,k F R T,k I Q K,k G A G,k J Q F,k D Q F,k K E F,k K O M,k B O T,k E O M,k J M O,k I D R,k F D B,k F I I,k G K Q,k G R A,k D G D]),
  ([P F M R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K Q A,k K S M,k E K E,k A A I,k E K J,k A A K,k D K D,k A S K,k K S R,k B E A,k J E G,k K S T,k E O S,k E R G,k G D E,k G I O,k K D M,k D I T,k I D R,k F R T,k F D B,k G K S]), ([P K M R,N F M R],[k A A A,k A A L,k B F I,k E K J,k A A K,k B F K,k B E A]),
  ([N F J K,P I K M,P E L O,N F M R,P G L O,P K O Q,P K Q R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T B,k B L F,k D R G,k A A I,k A A K,k A R O,k B L E,k K R D,k D T E,k E A D,k K A S,k F R O,k J E K,k J E L,k E A Q,k D I E,k D K T,k J J M,k F B R,k E R L,k I F I,k D F B]), ([P D F J,N M R S,N E G L,P B E G,P J Q R,P Q S T,P E G J,P K Q R,N K M R,P F J K,P J K R],[k F G T,k I R O,k K R I]),
  ([N M R S,P Q S T,N F M R,N O R S,N F J O,P D E I,P E L O,N E G L,P B E G,P J Q R,P E G J,P K Q R,P G L O,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D R R,k K T B,k E G O,k B L F,k A A I,k E K J,k D A I,k E M J,k F M A,k B L E,k F L O,k D A F,k K T D,k B J T,k E A D,k E I K,k B E G,k J I S,k K T E,k D L B,k I F K,k I F L,k E E K,k D F B,k B Q Q,k E R S,k J J B,k J O A,k E A T,k K A J]), ([N D F J,P F J K,N F M R,P E G J,N J M R,N O Q S,N F J O,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A M,k K T B,k D L E,k I F K,k B L F,k D S M,k E D I,k E K E,k A A I,k E E I,k B L E,k A K K,k K D M,k B Q R,k J J M,k J S M,k J S R,k E A D,k E F O,k E R G,k B Q Q,k I E Q,k J I S,k I F I,k J J B,k D F B,k E A T,k E R S,k K A J,k J O A]),
  ([N B D M,P F J K,N J M R,N F J O,P B E G,P E G J,N O Q S],[k A A A,k A A J,k A A L,k G T E,k A A I,k E K J,k J R O,k G T O,k E D F,k I A R]), ([P F J K,N O Q S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K T A,k B D O,k E K E,k A A I,k E K J,k A A K,k A R O,k D K D,k J J O,k K T B,k J J L,k D A K,k D D Q,k D K B,k A I O,k F O R,k B L M,k E K O,k K D M,k F O G,k E L R,k E L T,k E F O,k E J Q,k E O G,k E R G,k K S Q,k F R G,k J K A,k B T F,k A S K,k D I S,k D O D,k A S E,k J A I,k D T S,k D K J,k K T F,k G I I,k K T G,k K T I,k F B S,k F L A,k I R O,k I S D,k J R F,k G O O,k E D F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N O Q S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K T A,k K T J,k B L F,k E K E,k A A I,k A A K,k A R O,k K T B,k D T J,k B L E,k D A K,k D K B,k K D M,k D T E,k F O J,k E F O,k E J Q,k E R G,k J J L,k E M L,k K A S,k K T D,k J E K,k J T A,k E A Q]), ([P Q S T,N F J O,N F J K,N F M R,P K O R,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T B,k D T J,k E I A,k A A I,k A A K,k A R O,k D A A,k D K B,k D B K,k F O L,k B G K,k K D E,k J G E,k J F L,k B M G,k E A T,k E A Q,k J E K,k J J A,k K B T,k K A M]),
  ([P I O Q,N J M T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k K T A,k K T K,k B L F,k A A I,k B L E,k J S M,k E A D,k K D D,k J I S,k J T T]), ([P A B D,P A D M,P R S T,P G L Q,N K O Q,P G L S,P G I O,P B E G,P B D M,P D F J],[k A A A,k A A B,k A A G,k A A L,k K M M,k K T A,k E K O,k A A K,k K T B,k F S D,k E R L,k D A A,k B D T,k E T I,k B D S,k I J R,k D L F,k D K T,k J F Q,k J L A,k I R S,k E T L]),
  ([N F J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K T A,k K T K,k B L F,k D R G,k D T J,k J E G,k A A I,k A A K,k A R O,k B L E,k A S K,k D I S,k D O D,k E A I,k E A K,k D A K,k A R Q,k D K B,k B I F,k A D F,k A G E,k F O J,k F O L,k D T D,k G M F,k G M L,k G T D,k K T M,k J J F,k J J G,k E A Q,k J E K,k J J A,k B S B,k G J Q,k K A S,k K B T,k B S A,k K A A,k E B L,k K A L,k F E K,k E B T,k E D D,k K T L,k K T O,k E G A,k E J K,k D F B,k G K G,k G L K,k I L O,k F K B,k I D J,k I L F,k F B L,k K B D]), ([P D F J,N O R S,N J M O,P J L O,P E G J,N A B D,P F J K,P M O Q,P K O Q,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A K Q,k E I A,k E K E,k A A I,k E K J,k F S T,k F B S,k F G S,k B F D,k A B A,k D F F,k D G S,k F R M,k A G R,k J S R,k E A Q,k I J I,k I J R,k F K Q,k F K R,k A F L,k G T O,k G K I,k D G R,k D I S,k F S K,k F R R,k E O J]),
  ([P G I L,P G L O,N F M R,N O R S,N F M O],[k A A G,k B B S,k J F E,k J J I,k E O J]), ([N G I L,N J O Q,P R S T,P J O R,P D F K,N A B D,N O R S,N I O R],[k A A A,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K T A,k K T K,k K T Q,k B T I,k B M I,k E I E,k D F B,k E K J,k E Q L,k A A K,k D I S,k E A G,k E A I,k K T B,k A K O,k J J O,k D A K,k B M J,k J E M,k J J T,k G K I,k K A A,k A Q D,k E K O,k D A D,k B L R,k F J T,k K D T,k B T R,k K F Q,k F K L,k E G A,k K T R,k I L J,k G K S,k I D I,k G M D,k F B L]),
  ([P G I L,N D F J,P D E I,N F M R,N O R S,N L R S,N F M O],[k A A A,k A A B,k A A G,k A A J,k K T B,k K T S,k B L F,k E K E,k J I T,k A A I,k E J R,k E E E,k K D M,k I D O,k E L F,k J J R]), ([P L O R,P I L R,P R S T,P I L O],[k A A A,k A A B,k A A G,k A A M,k B Q B,k K T A,k K T K,k K T Q,k J S K,k B L F,k J J A,k G G T,k B L E,k E A Q,k E A D,k J T T,k J I S]),
  ([N O R T,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D E I,k K M M,k K O J,k K T A,k K T K,k K T Q,k B L F,k D S M,k E K E,k D E S,k D F B,k A A I,k E Q M,k A A K,k K T B,k J J O,k D A K,k B G F,k J J T,k K D M,k B L M,k E K O,k D A D,k E L F,k E L T,k J K D,k K D T,k B T R,k G I I,k K G L,k K T R,k A K K,k L A A,k E A G,k E A J,k L A B,k E F R,k I F I,k I F L,k I F R,k J J M,k J K A,k E A Q,k K T T,k J J A]), ([N O R S,P I L Q,N Q R S,N F M R,P B D J,N J K O,P O R T,N L O R,N J M O,P E G J,N A B D,P F J K,P M O Q,N J M R,N I J O],[k A A A,k A A J,k E F R,k E Q D,k E L T,k E K O,k E K S,k D F B,k A A I,k F K M,k K T R,k D A Q,k I I G,k I F L,k F K I,k J K A,k J S L,k I L J,k E F S]),
  ([N G I L,N A B D,P R S T],[k A A A,k A A J,k A A L,k A A M,k K J F,k K M M,k K O J,k K T A,k K T K,k K T Q,k L A D,k D F B,k E K J,k A A K,k D I S,k E A G,k E A I,k E A J,k D E O,k K T B,k J J O,k K F F,k G K I,k L A B,k B L M,k B R G,k E K O,k E K R,k D A D,k J J Q,k K D T,k B T R,k G I I,k L A E,k D A M,k K F R,k G G T,k F J T,k J S L,k I L F,k E F S]), ([P K M T,P B E G,P E G J,P D F K,P F J K],[k A A A,k A A L,k E K J,k A A K,k F S B,k B E A,k G R A,k F I K]),
  ([N A B D,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K M M,k K O J,k K T A,k K T Q,k L A D,k L A F,k E K E,k A A S,k D E R,k D E S,k A A I,k E K J,k K T B,k J J O,k D G D,k F O R,k K D M,k E K O,k J Q A,k J K D,k E D S,k B F D,k I D S,k L A G,k K F J,k K F R,k E O J]), ([P G I L,N O R S,N F M R,N D F J,N F M O],[k A A A,k A A B,k A A J,k A A M,k K T B,k K T S,k B L F,k E K E,k A A I,k D K D,k E J R,k K D M,k E B R,k E L F,k I D M,k J J R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P I O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k K T A,k K T K,k K T M,k K T Q,k E I A,k A A I,k A A K,k J T F,k G B B,k J L B,k J S R,k G I I]), ([N O R S,N D F J,P A B D,P E G J,N F K O,N I O R,N F M R,N F M O],[k A A G,k A A J,k A A L,k A A M,k E E K,k E I E,k L A J,k J E M,k A S K,k D O D,k A S J,k G R A,k D K J,k E R M,k I F Q]),
  ([N D F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K T A,k K T K,k K T Q,k L A I,k L A K,k E K E,k A A I,k E K J,k A A K,k D K D,k K T B,k J J O,k E A Q,k B E A,k A I O,k D A A,k E K O,k J J A,k B G F,k J K D,k K D T,k B F D,k L A L,k G I I,k K F R,k F F G,k F Q S,k J M S,k K O T,k D Q F,k E R S,k D L F,k G R A,k F D E,k D G D,k G K Q]), ([P B E L,P L O R,P R S T,P F L O,P A B E],[k A A A,k A A B,k A A J,k A A L,k K M M,k K T A,k K T K,k K T Q,k L A M,k B L F,k A A I,k E K J,k K T B,k J J O,k J K E,k F B S,k E K O,k E L F,k G L M,k K D T,k F S K,k I S A,k G L Q,k F E G,k G M O]),
  ([N B E G,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K T A,k K T Q,k L A M,k B L F,k E K E,k A E D,k A A I,k E K J,k A R O,k D G D,k D K D,k D O D,k D O F,k D O G,k D O I,k K T B,k J J O,k F S B,k D K B,k F O R,k B D B,k J K T,k D A A,k K D M,k K F R,k F O G,k J Q A,k J J K,k B G F,k E L F,k J F R,k E O J,k D M G,k K T S,k F S K,k L A O,k A O F,k D O A,k D Q I,k A I T,k J D G,k I R K,k G M J,k F E G]), ([P L O R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K T A,k K T K,k K T Q,k L A I,k L A K,k L A M,k L A Q,k B L F,k E K E,k A A I,k E K J,k A R O,k K T B,k J J O,k E A Q,k E R K,k A G L,k G K D,k K D J,k D K B,k K D M,k E K O,k J J A,k B G F,k F O G,k E L F,k K D T,k B Q B,k F M D,k F S K,k E A J,k A R T,k K T S,k D T M,k E B R,k G R I,k G R Q,k I S A,k G T O,k E T L]),
  ([N D M R,N B D J,P E I O,N E I L,N A D F,P B E G,N E F J,P G I R,P D F J,P J O R],[k A A G,k A A J,k I R R,k I R M,k A A I,k D T L,k G K F,k I S K,k D G I,k I A L]), ([P R S T],[k A A A,k A A G,k A A J,k A A L,k A A M,k K M M,k K O J,k K T A,k K T K,k K T Q,k L A I,k L A K,k L A M,k L A Q,k L A R,k A A I,k E K J,k A A K,k A R O,k K T B,k J J O,k E A Q,k A K Q,k F B S,k F L O,k F S B,k I F G,k B E A,k D K B,k D A A,k E K O,k J J A,k A K O,k B J M,k K F R,k F O G,k B G F,k F S T,k K D T,k E S S,k B Q T,k E E K,k E J A,k E J R,k B Q S,k K T S,k E B B,k A S K,k D I S,k A S J,k L A S,k E T L,k F E G,k G T O,k A D D,k G K L,k G L B,k G M K,k D G I,k I B A]),
  ([N O R S,P D F M,P F J K,N A B E,N K M R,N F M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k B L F,k D S M,k E K E,k A A I,k E O T,k E Q T,k E R I,k B L E,k K D M,k J J A,k J J O,k E A D,k E L F,k E A Q,k E K O,k J I S,k J J R,k J J M,k J S M,k J T A,k E O B,k G B G,k F S J,k J L L,k A K K,k D I I,k D L B,k F D O,k E R R,k K E Q,k D F B,k E F Q,k I F I]), ([P I O R,P B D F,N L O Q,P D F M,P D E L,N D F I,P F J K,N J M R,N F M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k B L F,k E I A,k J J A,k A A I,k B L E,k J I R,k E A Q,k B Q Q,k E A D,k J J M,k J S M,k J S R,k B M K,k J I S,k D I G,k I F I,k G B A,k B M G,k E O B,k E F Q,k J L L,k K B O,k F D O]),
  ([N J K O,N B F K,P D I O,N A B D,N F M R,N D J K,P I L O],[k A A J,k D S R,k I I I,k A A I,k D F M,k J K D,k I A T]), ([P J K R,N F M O,P F J K,N E L Q,P O R T,P D I O,N A B D,N F M R,N L O Q,P D E I,P A E G,P B D F,P D F M,P B D J,P D E J,P F J R],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k J I E,k F G T,k B E F,k B E M,k B L F,k E G F,k A A I,k D E J,k G I D,k B L E,k B B M,k E A D,k J J D,k J F D,k J I S,k E B D,k E O B,k G K S,k F K G,k F M M,k J L L,k I E E,k G K L,k F D O,k E D S,k F A Q,k J F E,k L B D,k E A I,k G G O,k J T B,k E F T,k K G J,k E I O,k J G D,k F E R,k B S E,k K B R]),
  ([P J K O,P L R S,P A D F,P D F M,P I R S,P D J K,P B D J,N E G O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E S T,k F K A,k F K D,k I B J,k B L F,k E K F,k E K G,k B R J,k A A K,k D E S,k B L E,k B T L,k K D Q,k B E A,k E A D,k F D I,k J F D,k E M R,k J T O,k D D G,k F B K,k E A J,k D D F,k G M D,k J F E,k F D O,k E D S,k J L R,k I D S]), ([N E L O,P B D J,P D J R,P O R T,N D F J,P A D F,P I R S,P D F M,P O Q T,N F M R,N E G O,P F J K,P D I O,N A B D,N L O Q,P D E I,P A E G,P B D F,P D E J,P F J R,N E O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A L D,k B B J,k E F M,k E F O,k A I E,k B B K,k B L F,k E K G,k D F E,k E K J,k E G B,k E L F,k B E A,k K D Q,k B B B,k D B Q,k F D I,k B B D,k G G G,k L B E,k A R T,k A Q I,k D T M,k F J S,k L B F,k E K O,k B T R,k J K D,k K E E,k K E Q,k B F B,k E F S,k E G E,k F D O,k J S L,k J L E,k E A I,k I M L,k I D Q,k I D T,k J L M,k G M D,k A Q J,k F B I,k I B K]),
  ([N J K O,P I L O,P B D J,N F M R,P D E L,P E L O],[k A A A,k A A G,k A A J,k A A L,k A A M,k L A T,k I I G,k B L M,k E K O,k A A I,k E K J,k B L L,k J K D,k F J S,k E A E,k J E T,k K E E,k J I S,k E A I,k E R J,k E O B,k J S L,k F K G]), ([N G I R,P Q R S,P B D F,P D F M,P G L Q,N E J K,P D J K,P B D J,P F L Q,P B M O,N A B D,P A D F,P D F R,P D G R],[k A A A,k A A B,k A A J,k A A L,k A A M,k G Q Q,k A M K,k B L F,k A A I,k B L E,k F O D,k E A D,k E M E,k F J K,k G M I,k D F L,k A B M,k F B M,k I B R,k I B S,k A K G,k E F D,k J F T,k K D R,k F D I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D J K,P B D F,P A D F,P I R S,N E J K,P B D J,N A B D,P D F R,P D G R,P O R T,N E G L,N E F L,N F M R,P J K O,N E G O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A M A,k I B D,k I B J,k B L F,k D F B,k A A I,k D E J,k A D A,k L B F,k B L E,k D T Q,k E D B,k E G B,k E O O,k E A D,k J I T,k J I S,k E A I,k E O B,k F K G,k J S L,k B B L,k B F R,k B K O,k E R J,k F O A,k F O D,k L B J,k I K J,k I L S,k J L T,k F E E,k F D R,k J I A,k E Q O,k F D I]), ([N M O S,P B D F,P D F M,P F O S,P J R S,P F J R],[k A A L,k J K S,k E Q O,k A L O,k F J G]),
  ([N E I O,N D F J,N F M R,N L O Q,P D J R,P D F R,P D G R,P F J K,P D I R,P F R S,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k K T B,k A L G,k A M A,k D G J,k B L F,k D S M,k E D I,k E G F,k E I A,k D K K,k A A I,k A S L,k B E O,k L B A,k B L E,k E L F,k A K K,k A T S,k G Q T,k G R B,k B B M,k J I R,k E A D,k B B D,k A I E,k E S D,k I B T,k E M D,k J I S,k A R T,k D F B,k E O B,k L B B,k A O R,k B A Q,k B Q R,k D J L,k E E L,k B A O,k E E Q,k B A M,k E E J,k A D G,k G K J,k G K T,k A D A,k L B G,k A T J,k B A I,k I F L,k L B I,k J K A,k B A T,k L B K,k A Q I,k F M M,k G E B,k J L L,k J M A,k G K M,k E B D,k F D O,k L B L,k K L R,k F A T,k B A F,k J I E,k L B E,k F E E,k I L F,k I L S,k J J Q,k K G J,k E F J]), ([N D J K,P M O S,N F M R,N L O Q,P D F M,P F J R,P O R S,P E I O,P F J K,P D J R,N D F J,N A D E],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k A Q I,k A K S,k B L F,k D I R,k D M M,k E I A,k A A I,k B L E,k A B O,k A B S,k A D D,k A E R,k J I R,k D D Q,k E A D,k F D I,k E M D,k D B Q,k J I S,k J F D,k J I E,k E T F,k F D K,k E O B,k F E E,k D E S,k D F B,k D F D,k J G F,k J L L,k I E E,k I I F,k A J J,k F D O,k B A J,k G G O,k J F E,k E M Q,k D I S,k L B E,k I L F,k I L S,k J J Q,k K G J,k E M T]),
  ([P B D J,P D E L,P E L Q,P J K O,P D E J,P B D M,P M O S,N I K O,P D J K,P K R S],[k A A J,k L A T,k F K D,k I B J,k F K G,k A A I,k E M R,k F K T,k I J O,k I L S,k J D O,k F O D,k E R J]), ([N F M O,P E L Q,P F K O,N F M R,P J K O,P M O S,P D J K,P M Q S,P D F R,P F R S,P B E G,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k K T B,k I G L,k A L E,k B L F,k B R E,k D R G,k D S M,k E G F,k E I A,k E K G,k A A I,k D K D,k B L E,k A O M,k B B M,k I D L,k K D M,k E A D,k J F F,k A K J,k J F D,k J I S,k D S F,k E B D,k E O B,k A I L,k G R A,k A E T,k E S D,k F I T,k A A S,k D E S,k D F B,k L B M,k L B Q,k G K I,k D I S,k D J A,k J F E,k J G G,k J I T,k J F S,k J J B,k B A J,k E O O,k E Q A,k F O D,k F R K,k I B G,k E O L,k I D S,k K G J,k J L R,k F J D]),
  ([P F M O,P J K O,N A B E,P B E G,N D F J,P D F M,P M O S,N F M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A L O,k F I Q,k F T G,k B G B,k B G F,k E D I,k E G F,k E K F,k A A F,k A A I,k A L M,k D F G,k G R A,k G R B,k B B M,k K D K,k E J O,k B G S,k E T J,k E B D,k D G I,k G T G,k G D S,k J G K,k A S J,k E K T,k J G J,k K F D,k E O L]), ([N B D J,P B D F,P D F M,N E L Q,P F K O,N F M O,N F M R,P E G J,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k G K I,k E K F,k E K G,k D E S,k A A I,k A D G,k D I S,k D J A,k J F E,k J I T,k J F S,k J J B,k D J I,k E O O,k E Q A,k F O D,k I B G,k I D S,k G I Q,k J L R,k E F T,k F J D,k K G J]),
  ([P Q R S,N F M O,P B M O,N J O S],[k A A A,k A A B,k A A G,k A A J,k A A M,k E I A,k A A I,k J F B,k F O D,k J T J,k J F S,k E A S]), ([P J K O,P D J K,N F M R,N D F J,P M O S,P D F R,P F R S,P B E G,P M Q S,N A B E,P F J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k L A T,k A Q F,k I F O,k A M A,k B L F,k E G F,k E K F,k B R J,k J E O,k B E D,k L B S,k B L E,k B B M,k L B R,k E A D,k J F F,k J F D,k J I S,k D J S,k E B D,k E O B,k G R A,k E S D,k L B T,k F K D,k F K G,k I B J,k E M R,k F B K,k F K O,k G M E,k L D A,k A D B,k E F S,k E Q A,k J K B,k J S L,k J J B,k E A I,k D I L,k D J A,k I D T,k G K S,k G M D]),
  ([N Q R S,P M O S,N D F J,P D J R,N L O Q,N F M R,P D F M,P K O Q,P F J R,N I J O,P E I O,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k E R F,k K T B,k A L D,k B E O,k A T T,k B L F,k D R G,k E G F,k A A R,k E K J,k E Q A,k E R A,k E R J,k J K D,k K A S,k E L F,k L B A,k B B M,k B E A,k J J B,k D A D,k E K R,k J F A,k A S R,k D J A,k B T R,k D A M,k A S Q,k D G K,k D I B,k G R B,k I F K,k I F Q,k J K A,k E R M,k F I J,k F I L,k E L S,k B E F,k K E Q,k J S L,k F J D,k E A I,k J E T,k J I M,k B A J,k E O O,k I D O,k J I Q,k J L M,k E B E,k A Q J,k G K I,k G K S,k I B K,k G M D,k F B I]), ([P M O S,P F R S,P D F R,P B E G,N D F J,P D J R,N L O Q,N F M R,P E I O,N A B E,P F J K,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A L G,k A M A,k E G F,k A A R,k A A I,k E K J,k A A K,k B B M,k L B O,k D D Q,k B E A,k D B Q,k L D B,k B L M,k E K O,k J K D,k L D D,k K E E,k G D O,k J L J,k E B D,k G R A,k E R R,k F I J,k D E S,k I F Q]),
  ([N D F J,P D F R,P F J K,N A B E,N F M R,P O R S,P B E G,P D J R,N L O Q,P D G R,P D K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A L G,k A M A,k B L F,k D S M,k E D I,k E G F,k E I A,k E K F,k E K G,k A A I,k E G T,k B L E,k A O M,k B B M,k J I R,k E A D,k E M D,k J I S,k B F A,k E O B,k B E T,k L B M,k L D E,k D D A,k E Q O,k I T D,k J K S,k K D Q,k B G E,k K D K,k A L L,k E O O,k B G S,k E R J,k J I T,k K D R,k A S K,k D I S,k E K T,k A S J,k J G K,k D G I,k E B D,k G R B,k G K S,k E R O,k F J G,k G O Q,k G K I,k J M A,k F B M,k A Q I,k I B S]), ([N M O S,P I K M,N A B E,N B D M,N J K R,N E J K,N I K Q,P Q R S],[k A A B,k A A L,k L A T,k E E T,k K D R,k K D Q,k E D M,k E O O,k G T J,k J D L,k D G I]),
  ([P Q R S,N F M R,P F J K,N A B E,P B E G,P D M R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k K T B,k A L S,k B L F,k E D I,k E G F,k E K E,k E K F,k A A F,k A A I,k E K J,k A A K,k A R A,k A M A,k B L E,k B B M,k G K A,k A K T,k L B A,k E A D,k B D G,k A Q K,k J I S,k A K I,k E O B,k A O J,k L D F,k F B S,k F G S,k F S A,k F S J,k K E D,k K E E,k E L D,k E L I,k E K O,k F S E,k F S F,k I J E,k I J S,k D A R,k F T M,k G A L,k D D T,k J G I,k J G L,k E J M,k E M E,k F R O,k D F F,k D I E,k E T L,k G T G,k A T A,k E B S,k D G L,k J F T,k G T L,k L D G,k F S M,k F T G,k E L M,k D E E,k G T I,k E O A,k D G I,k F S I,k E F D,k J B R,k K F D,k E O L]), ([N B D M,P B F K,P A E G,P D F J,P J L O,P B E I,P E I L,P B G J,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k G T K,k A A F,k A A I,k E K J,k A A K,k E O D,k G T O,k G T Q,k B E A,k G R R,k E B D,k I J T,k G K L,k F E D,k G M K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F M R,P M R S,P D M R,P F J K,N A B E,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k K T B,k A L S,k L D I,k B L F,k E G F,k E K E,k E K F,k A A I,k E K J,k A A K,k A R A,k A M A,k E Q A,k E R J,k B L E,k B B M,k K D M,k A K T,k L B A,k J J B,k J K B,k K D K,k E A D,k B D G,k E L F,k A Q K,k A S R,k D J A,k B G F,k J I S,k A K I,k A S Q,k J F G,k E O B,k A O J,k D G K,k L D F,k F G S,k F S J,k J S L,k J S M,k E A I,k E A Q,k J F E,k E D S,k G R T,k G S A,k L D J,k E T L,k F K S,k D F F,k I J R]), ([P D F J,P G I O,P B D M,N A B D,P M O R,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k E I A,k A A I,k E K J,k A A K,k F G S,k F S L,k D F F,k F R M,k I J R,k E L M,k F K R]),
  ([N F M O,P B E I,P O Q T,N B F J,P F M S,P E I L,N I O Q,N D F M,P J L O,P D E I],[k A A A,k A A B,k A A L,k I G M,k I E S,k I G D,k E D I,k E K D,k I E E,k E K J,k G R L,k D J K,k B M O,k F J S,k I A A,k G K M,k E M K,k F B B]), ([N E G J,N J M R,P D G K,P B E I,N D F M,N B F M],[k A A A,k A A B,k A A L,k E B I,k E B D,k E D I,k E K J,k B J J,k I F D,k G T S,k G R D]),
  ([N J K R,N B D J,P I Q R,N A B D,P D G K,P B E I,N D F M,N B F M],[k A A A,k A A L,k A A M,k E K J,k A G I,k B R L,k L D O,k F L O,k G K I,k J R D,k D J A]), ([N A E G,N D F M,N K M R,P I Q R,N G K L],[k A A J,k A A M,k D J B,k D J A,k D K D,k J R S,k I E M]),
  ([P B E I,P K R S,P A E G,N A B D,P I Q R,P D G K,N D F M,P O Q T,N B F J,P F M S,P E I L,N I O Q,P J L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G F,k A A F,k D E S,k A A I,k E K J,k B B M,k I E E,k I E S,k L D M,k E O D,k F M S,k I A A,k G K I,k L D Q,k E B D,k G E B]), ([P E I L,N A B D,P I Q R,N A B E,P F J K,P L Q R,N I M O,P M R S,P F M R,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B G Q,k B D O,k B L F,k E G F,k E K E,k E K F,k D E S,k D E T,k A A I,k E K J,k E A L,k B B Q,k B L E,k B B M,k K D K,k F Q O,k I E E,k G G I,k G D D,k G E S,k B A D,k A Q D,k K D M,k I E B,k A Q B,k B O S,k E L F,k E A Q,k L D L,k D F G,k F J A,k A L I,k I E R,k I E S,k I E T,k L D R,k I D S,k B O D,k B O Q,k F M R,k E O B,k E O I,k A G S,k L D S,k D G K,k J D M,k F K G,k G E B,k G K I,k E B D]),
  ([P D J K,P J K R,P M R S,P B D J,N G J M],[k A A A,k A A B,k A A L,k A A M,k L A T,k F K G,k B L F,k E K J,k E O B,k B L E,k A Q D,k E A D,k F K L,k J R G]), ([P I K O,N G J M,P M O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k L A T,k B L F,k A A K,k B L E,k E A D,k G B J,k J Q B,k E Q T,k G I B]),
  ([N K R S,N D J K,P D E L,N L O Q,P F J K,N I K O,P D E I,N D F M,N I M R],[k A A J,k L A T,k A A I,k E O B,k B O D,k I E R,k E D K,k G G L,k K F I,k I I G,k E F Q]), ([N O Q T,N D J K,P D E L,P F J K,N I K O,N L O Q],[k A A J,k E M M,k E F Q,k A A I,k I I G,k G G L]),
  ([N I K M,N G J M,P I L O,N K M R,P L Q R],[k A A J,k A A L,k A A M,k J S T,k A A I,k E M E,k A A K,k E A I,k G I A,k J Q D]), ([P E G J,N D F M,P M R S,P F M R,P F J K,P E Q R,N I M R,P A E G,N A B D,P L Q R,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G K I,k B L F,k E D I,k E K F,k D E R,k D E S,k D E T,k D F B,k D F E,k A A I,k E K J,k A A K,k B L E,k K D K,k I E L,k I E Q,k A I M,k J T E,k F E Q,k G G I,k E A D,k L E B,k L E F,k I E R,k I F B,k E D K,k G G L,k J Q A,k A M G,k D I K,k D S B,k A M F,k J S L,k J S Q,k D F M,k L E A,k F M Q,k L E D,k G K K,k G B M,k F B A,k I M R,k G T T]),
  ([N D F M,P A E G,N E I L,P L Q R,P D M R,P M R S,P F M R,P F J K,P E Q R,N I M R,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k D S M,k E D I,k E G F,k E K E,k E K F,k D E S,k A A I,k E K J,k B B M,k K D K,k I E Q,k G G I,k K D M,k E D S,k L E G,k E B D,k B J K,k I F D,k G E G,k G E L,k A M E,k E L M,k A Q M,k J S Q,k D J J,k D S B,k E E D,k G K J,k J F E,k K F G,k F M S,k G E B,k I A A,k A Q I]), ([N B D F,P B D M,N A B D,P M O R,P F J K,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D F F,k D F G,k E I A,k A A I,k A A K,k L D L,k F R M,k F S Q,k E A Q,k J S R])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P B D M,P L Q R,P D M R,P M R S,P F M R,P F J K,P E Q R,N I M R,P I Q R,N A B E,N I M O],[k A A A,k A A B,k A A G,k A A L,k E T L,k B D O,k E K F,k E K J,k L D T,k B B Q,k K D K,k G G I,k G E S,k L E J,k F J A,k L D R,k L E I]), ([N A B D,P A E G,P F M R,P M R S,N B D L,N G K L,N B D K],[k A A A,k A A B,k A A G,k A A L,k D F R,k E G F,k E K J,k A M T,k A O S,k B B M,k A F F,k A F M,k D F K,k G K I,k E B D,k F R S,k I F D,k D F F,k F J A]),
  ([N E I L,P D I L,P A B D,N J M O,N D G J,N D F M,N A B E,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k D G I,k E D S,k E D I,k E G F,k D K J,k A A I,k A A K,k I G K,k G R D,k B B M,k I E Q,k B D G,k E L M,k F G B,k G F I,k G M Q,k I I D]), ([N J K R,N E G K,P L Q R,N E F R,P A B D,P B D F,N A B E,P I Q R,N B D M,N B D K,N D K L,N J M O,N D G J,N L O Q,N B D I],[k A A A,k A A B,k A A G,k A A L,k L A T,k A E T,k D M Q,k D S G,k E L D,k J S L,k B L F,k E K J,k K D K,k B G T,k D M K,k E L F,k B B R,k L E M,k G R O,k D G K,k J D I,k J D M,k J O M,k G T L,k E S F,k A B K,k D G L,k J E D,k J E E,k E R I,k D I A,k I T O,k I A Q]),
  ([N G M O,P D I L,N L O Q,P D J K,N D G M,N K R S],[k A A A,k L A T,k I I D,k I I E,k E O I,k E K O,k K F I]), ([P G M O,P G J K,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k B G T,k E G F,k A A I,k B K G,k A A K,k B B R,k B B M,k G F B,k B D G,k E K O,k G F J,k G D R,k E Q T]),
  ([N E G J,P D J K,N B D I,N L O Q,P L Q R,P D E M,N B D M,N E F R,P A B D,P B D F,N A B E,P I Q R,N B D K,N D K L,N J M O,P M R S],[k A A A,k A A B,k A A G,k A A L,k L A T,k A E T,k D G E,k D M Q,k E B F,k B L F,k E B D,k E D I,k E G F,k E K J,k E A B,k K D K,k B B M,k B J J,k I F D,k E S D,k L E R,k G E L,k G T F,k I O Q,k L E O,k D G O,k G E B,k K F G,k E L K,k G E E,k D L Q,k A F G,k A F I,k A G O,k L E Q,k D M J,k D M K,k J B B,k J S Q,k D G I,k G T I]), ([P I L O,N B D G,N D F M,N G J M,N J M O,N K M R,P L Q R],[k A A M,k E I Q,k J Q D,k L E F,k L E B,k D L K,k E A E,k I F B]),
  ([N B D J,P B D F,P A B D,N K M R,P M R S,N D F R,P I Q R,N E G Q,N A B E,N B D K,P L Q R,N B D M,P B E K,N B D I,P D E M,N E F R],[k A A A,k A A B,k A A J,k A A L,k D G F,k D M R,k A E T,k E K L,k D M M,k E K E,k E K F,k A A I,k A A K,k A Q A,k I Q Q,k K D K,k K D M,k I Q O,k L E S,k A G L,k G T E,k A G K,k G T L,k E I O,k A F E,k I Q S,k L E T,k I A O,k E D S,k E O I,k G R O,k D G K,k A S Q,k J E A,k J R K,k I Q L,k I T M,k E F B,k E S F,k K E K,k J O Q]), ([P K O Q,P G K R,P B D F,P J M R,P D G K,P A B D,N K M R,P O Q T],[k A A L,k L A T,k K E K,k A A K,k K F I,k J O Q,k I T G,k E S F]),
  ([P G K O,N D J R,P M O R,P D G K,N D J M],[k A A L,k L A T,k I R A,k I I L,k A A K,k E Q T,k G I B]), ([P J M O,N D F M,N G K O,P F J K],[k A A J,k A A L,k A A M,k A A I,k B R I,k A A K,k D K D,k G G L,k G I A,k E B L,k E J F,k I E M]),
  ([P B D F,P A B D,P I Q R,P L Q R,P F J K,P M R S,P D M R,N B D M,N A B E,N B D I,P B E G,P G Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A E T,k A A O,k B D O,k E G F,k E K E,k E K F,k A A I,k E K J,k A A K,k D K D,k I S R,k B B Q,k B B M,k K D K,k G G I,k B G O,k G E S,k A R A,k K D M,k E S D,k A R B,k I O K,k I Q Q,k A F S,k G R M,k A T G,k E B R,k D G M,k D I D,k A J L,k A J Q,k A I G,k L F A,k A F Q,k I T B,k B T A,k E T F,k A Q M,k F F Q,k G E L,k B J K,k D S F,k G L E,k D L T,k L F D,k L F E,k I I M,k L E T,k D M D,k E D S,k E O I,k J R T,k G R J,k G T F,k D G K,k E B L,k J D I,k L F B]), ([N D F M,N B D F,P I Q R,N K M R,N A B E,P B E K],[k A A A,k A A B,k A A L,k G S G,k E D I,k A A K,k J D T,k A L B,k D G K,k G R B]),
  ([P B E I,N G J L,N B D M,P A E G,P J L O,P F J K,P L Q R,N B D F,P E I L],[k A A A,k A A B,k G S A,k E D I,k E K F,k G R B,k A K Q,k L D J,k F S S,k G R T]), ([P K O Q,P E I L,N B D F,P F J K,P I Q R,N A B E,N B D M,P A E G,P J L O,P L Q R,P B E G,N E F M,P D F M,P O Q T,N K M Q],[k A A A,k A A B,k A A G,k L A T,k B T R,k E K K,k E G F,k E I A,k K F I,k F T D,k K G E,k G T O,k B B M,k J A M,k G R G,k J F G,k D G L,k A E L,k L F I,k G T L,k D L Q,k D G K,k J D F,k J D M,k F D L,k F S J,k G A B,k G K S,k E B D])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P G J K,P J K O,P D F M,P M O R],[k A A A,k A A B,k A A G,k L A T,k E G F,k B B M,k G D R,k J F F,k E Q T,k F T E]), ([N I L O,P A E G,P I Q R,P L Q R,P M R S,P F M R,P F J K,N A B E,N B D M,P B E G,N B D F,P D F M,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k F D L,k B D O,k E K K,k B L F,k E K E,k E K F,k A A I,k A R O,k B B Q,k G G I,k B M Q,k K D K,k D G B,k G E S,k K D M,k F L L,k E D S,k E L F,k E O I,k L F J,k E K O,k L F K,k B J E,k D Q M,k E B D,k L F I,k A G J,k G K S,k D G K,k G T L,k F S D,k J D M,k B O I,k F S J,k E O B]),
  ([P E I L,P D F M,P M O R,P I L O,N E F M,N E G L],[k A A G,k L A T,k J A K,k A S J,k F T E,k G B R,k E R I]), ([P A E G,P L Q R,P M R S,N B D M,N A B E,P B E G,P G I M,P I Q R,P F J K,N K M Q,P D M R,P G Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D K,k B D O,k E K K,k E D I,k E K F,k E K G,k G D D,k G T M,k A A I,k A A K,k D K D,k B B Q,k G G I,k K D K,k A O O,k A G D,k G E S,k A R A,k B T J,k B Q M,k A O Q,k F L L,k A Q R,k A R B,k A F K,k A R F,k A F S,k A F T,k L E L,k L F F,k A E L,k D L T,k A I Q,k F R I,k D G M,k L F G,k L F L,k B O Q,k B I S,k G T G,k L F M,k D G I,k G R B,k G T I,k F S L,k F S Q,k E L M,k J S Q,k F T B,k E A I,k J F E]),
  ([N Q R S,P M R S,P B E G,N A B E,P F J K,P D M R],[k A A A,k A A B,k A A G,k A A L,k A A M,k L A T,k D D J,k L D K,k B D O,k B L F,k E K F,k E K J,k E G E,k E K B,k E Q A,k E R A,k E R J,k B B Q,k B L E,k G G G,k G G I,k K D K,k G E S,k E A D,k G B L,k B O B,k E A M,k G D A,k G D D,k L E K,k L F O,k D J A,k D J B,k J R S,k G T F]), ([P D F J,N D M O,P F J K,P Q R S],[k A A A,k A A J,k A A L,k I J S,k A A I,k E K J,k E K O,k F S A,k K E E]),
  ([N F M O,N B D F,P B E G,P Q R S,P F J K,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k D T R,k E G F,k A A I,k E K J,k B B M,k G A L,k L F R,k G R A,k E B D,k G D O,k J F F,k K E E,k E K O]), ([N D F J,P D F M,P F M O,P Q R S,N E G L,N A B E,P B E G,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A L O,k G R A,k E D I,k E G F,k E K F,k A A I,k B F F,k E K J,k E B D,k G R B,k B B M,k F T M,k G I T,k D G I,k G D O,k J G K,k E K O,k A S J,k K E D,k E K T,k G D S,k J G J,k K D R,k E O L,k F T G,k K F D]),
  ([N I L Q,P D F J,P F J K,N I K Q,N K O S,P D F M,P F M O,N L Q R],[k A A A,k A A B,k A A J,k A A L,k L A T,k B Q G,k E O L,k E K G,k A A I,k E O O,k D E D,k K D Q,k F T G,k D E E,k K F D,k E O A,k E K T,k F S I]), ([P D F M,P M R S,P F J K,P B E G,P D M R,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D K,k L F Q,k B L F,k E D I,k E K F,k A A F,k A A I,k E K J,k A A K,k A R O,k F J A,k B L E,k D D S,k B E A,k D G B,k E A D,k D D R,k F L L,k L F S,k A L O,k B F E,k F T B,k F T E,k F T M,k G I T,k E J M,k E M E,k K D K,k J G I,k E K O,k F R O,k D F F,k E T L,k G T G,k L F T,k F S E,k L G A,k J G J,k A S J,k D G I,k G T I,k G T J,k E L M,k E D M,k F S M,k K D R]),
  ([N B D F,P I K M,N D F M,N A B E],[k A A A,k A A B,k A A L,k G S J,k B L F,k E D I,k A A K,k B L E,k A L B,k D G T,k G R B,k A B J]), ([P I L Q,P E I L,P M R S,P B D F,P A B D,P Q R S,P B I K,P D E O,P G I L,N M O Q,N G O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k J D B,k J Q S,k J B Q,k E K G,k F M G,k J G J,k A A I,k B T S,k E M E,k D K D,k A J D,k E R T,k F G I,k G S D,k G T B,k I J A,k G O S,k J B O,k G S O,k G F M,k E Q R,k J O T,k E S F,k I T E,k I T J,k K D Q,k J D J,k E O O]),
  ([N B D G,P J K Q,N B D M,P B E G,P M O S,N D F S,P A B D,N A F O,N M O Q,N J O Q,P G K Q,N G K L,P B I K],[k A A B,k A A L,k D M T,k D L T,k D S T,k E J F,k E M E,k A R K,k I L K,k A O A,k G T F,k A M B,k G O T,k I T I,k D J B,k D R M,k G S Q,k J Q T,k A D T,k I T L,k E B D,k E I O,k G O G]), ([N K Q R,N M O R,P D E K,N G O Q,P M O S,P A B D,N A F O,N A F J,N B D M,P B E G,N D F S,N M O Q,N J O Q,N G K L,P B I K,N E G K],[k A A A,k A A B,k A A G,k A A L,k E B M,k E K T,k E G F,k E Q K,k A A K,k L G F,k B B M,k A F G,k G L E,k G O S,k B D G,k D Q R,k D S F,k I K T,k G F L,k G E A,k D E E,k E F K]),
  ([P B D G,P K Q R,P Q R T,P J K O,P M O S,N M O R,P A B D,N A F J,N B D M],[k A A A,k A A B,k A A G,k A A L,k G L E,k A F G,k E G F,k A A K,k D S F,k D Q S,k B B M,k B D G,k G D S,k G F L,k K F D]), ([P F O Q,P M O S,N M O Q,N D F M,P Q R T,P G K O,N G K L,P B I K,P J K O,P A B D,N B D M,N G O Q,P B E G,P B D F,P F J O,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D B S,k D R M,k B K E,k D M T,k E R T,k B L F,k E K F,k A A I,k B K I,k B R J,k E M E,k A A K,k D K D,k D D R,k B L E,k F G I,k G I J,k J O T,k G T F,k I I T,k E A D,k A D Q,k A D T,k E S F,k D J B,k A T G,k G B G,k I T O,k D K O,k K E D,k L G G,k E L I,k L G I,k D L T,k G S O,k G O E,k I T F,k I T I,k K F D,k J R A,k F E F,k G I E,k D I M,k E I O,k I F D,k G M M,k E B D])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N B D G,P Q R T,P G K O,P M O S,P B D F,P A B D,N M O Q,N D F M,N B D M,P B E G,P D K R,N D F O,N F O Q,N G J L,N G K L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A E E,k D L Q,k D L T,k B L F,k E K J,k E M E,k A A K,k I I S,k I K L,k B L E,k I F D,k E B M,k E A D,k E B D,k A R E,k G B G,k G T E,k I T S,k K E S,k E I O,k B G R,k G I E,k E S F,k K F D,k I T F]), ([N G J K,P K R S,P F J K,P G K R,P A B D,P B D G,P J R S],[k A A B,k A B E,k D Q M,k D S F,k F B G,k G L E,k B J Q,k F F K]),
  ([N B E I,P J K O,P F J K,N M O Q,P G K O,P B E G,P D M R,P M R S,N G O Q,P F J O,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A G G,k A B J,k D G G,k D G I,k L D K,k L F Q,k L G B,k B D O,k B L F,k E G F,k E K F,k E K G,k A A F,k B R J,k D S T,k E G Q,k E M E,k D K D,k A B L,k B G Q,k B B Q,k B L E,k B B M,k E J M,k A Q T,k I E R,k L G D,k B D K,k D G T,k D J R,k I E O,k D E S,k G S D,k G B G,k A S J,k E T L,k K E D,k D M T,k E B S,k E L I,k A J R,k B J B,k L G E,k G D J,k B L S,k B M S,k B Q G,k E O L,k B M L,k B O K,k E O O,k E M D,k E O B,k G E T,k K D Q,k B G I,k L G J,k E S B,k J G L,k I K M,k A T A,k L G K,k I S S,k D G L,k A F G,k B K Q,k G T L,k D Q R,k E S Q,k G F L,k A O D,k L G L,k G D S,k J G K,k K F D,k E F D]), ([P A B D,P G J K,P B D G,P Q R S,N G O Q,N M O Q,P B E I,P D M R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k E T L,k B G T,k B L F,k E D I,k E G F,k A A I,k E J F,k E M E,k B L E,k G T I,k B B M,k B I I,k B J I,k G T J,k E L M,k G D D,k G E I,k A O O,k K D R,k A O Q,k E D M,k A F K,k J G I,k D M I,k F G I,k I L A,k G O S]),
  ([P G J K,P B D G,N M O Q,N D F M,P Q R S,N G O Q,P B E I,P D M R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G O,k B G T,k B L F,k E D I,k E G F,k A A I,k E J F,k E M E,k D E S,k B L E,k B B M,k B J I,k I E Q,k I E R,k G E L,k E L M,k D J G,k A Q M,k G E I,k G K J,k A Q O,k K D R,k I B E,k E D M,k F O A,k J G I]), ([N A B D,P B D J,P J M O,P Q R S,N K M R,N I K Q,N K O Q,N D F M,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E K F,k D E S,k D F B,k A A K,k E A F,k I E R,k G B G,k E D K,k E D M,k K E D,k G B K,k D A E,k K D R,k G I F,k F K K,k G I E,k I L I,k K F D,k E F T]),
  ([P B D G,N K O Q,P D M R,P Q R S,N K M R,P M R S,N D F M,N J O Q,N M O Q,N G O Q,P B E I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L G Q,k B L F,k E D I,k A E F,k E J F,k E M E,k A A K,k B J G,k D Q M,k D S F,k E B D,k B L E,k I E M,k A L B,k B J F,k A F E,k I E L,k E A D,k D J B,k E I O,k B I I,k G K S,k F M B,k G D D,k K L R,k B M D,k L G R,k E M D,k G L E,k E T F,k F F Q,k A Q M]), ([P F M O,P M R S,P D M R,P F J K,P B E G,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L F Q,k L G B,k B D O,k B L F,k E D I,k E K F,k A A F,k A A I,k B F F,k E K J,k D K D,k B B Q,k B L E,k G J D,k B E B,k G I T,k G G I,k B D L,k E A D,k E J F,k E M E,k E O D,k G I J,k E K O,k G F S,k I E M,k G B G,k I F B,k L G D,k E B L,k K E D,k L G M,k L G S,k A F D,k D F J,k D L K,k G R D,k A E G,k A B D,k I F D,k I E R,k I E S,k A B B,k E B D,k E E A,k K L R,k J Q I,k E D M,k G G R]),
  ([P I K M,N G K O,N D F M,P Q R S,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A M,k B I J,k B L F,k A A I,k D K D,k B L E,k I E M,k E A D,k E B L,k G B G,k K E E]), ([N B D G,N D F M,P Q R S,P F J K,P M O Q,N F M O,P B E G,N J M Q,P D K R,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k D I J,k A E E,k B D O,k E K L,k B L F,k E G F,k E K E,k A A I,k E Q S,k B B Q,k B B M,k I G O,k D D S,k G J M,k G K A,k J F I,k D D R,k E A L,k E L F,k D L T,k G D D,k J F G,k A O B,k I G I,k D L Q,k L I A,k I F D,k B O D,k J T A,k E B D,k E O B,k E A Q,k I E L,k I S Q,k G D G,k I G G,k D F J,k D L K,k A A T,k E T G,k B B S,k J F E,k J Q K,k G R M,k B Q A,k E B R,k E O O,k I G J,k A O G,k D M D,k G F F,k E O L,k K G J,k F B B,k G G K,k J S D,k K E E,k I A E,k E B L]),
  ([P G J K,P Q R S,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G F,k A A I,k E K J,k B B M,k G D O,k J F F,k K E E,k E K O]), ([P J K O,P A E G,N D K L,P M R S,P F M R,P B D G,P D G J,P E G J,N F M O,P D K R,N A M O,P F J K,N B M O,P O R S],[k G Q O,k I B O,k G G O,k G L E,k G K L,k A R D,k D F R,k F B A,k I B B]),
  ([P G I O,N D F M,N F M O,P M R S,P F M R,P B D G,P F J K,P Q R S,P D K R,P D I R],[k A A A,k A A B,k A A G,k A A J,k A A L,k D R M,k L I D,k E K E,k B D B,k A A F,k A E F,k A A I,k E K J,k J E M,k D S F,k E B D,k I G O,k J E Q,k I G B,k D D S,k F G M,k F O D,k G F S,k G K A,k A L J,k A I L,k A L K,k D D R,k D J F,k I E T,k D R L,k G D G,k L I E,k A O R,k E F B,k G I T,k K E E,k B F B,k F F F,k F M K,k G L E,k G K L,k D E S,k F A O,k I D S,k I A T,k E D S,k D F M,k I F T]), ([P M R S,P F J K,P B E G,P D M R,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D K,k L F Q,k L G B,k L G T,k B L F,k A A I,k E K J,k A A K,k B G G,k D R M,k B L E,k G G I,k D B K,k G J M,k E A D,k A R A,k G I F,k E A L,k L I B,k G D D,k A O O,k L I F,k B I L,k E A Q,k L I A,k J T A]),
  ([P B D G,P L M R,N O Q T,P F J K,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k E G F,k E I A,k A A F,k A A I,k B T T,k D A B,k E K J,k B L E,k B B M,k D B K,k F F E,k F M J,k E A D,k G D M,k G G F,k G R F,k G B F,k G B J,k D Q M,k D S F,k A F E,k G L E,k F J R,k D E S,k D F B,k I E E,k L E E,k E D R,k J S J,k G B Q,k D S A]), ([P L O Q,P D G I,N D F K,N K M Q,N I K M],[k A A A,k A A B,k A A J,k A A M,k J S J,k E K E,k A A I,k E A G,k G I O,k I D T])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N A B D,N D F O,P K M R,N J K O,N O Q T,N D F K,N K M Q,N B D G],[k A A A,k A A B,k A A M,k D F J,k D F K,k B L M,k E K K,k B L L,k F T T,k E A E,k E B D,k F T R,k L I J,k E F Q,k E O I,k K Q E,k I J F,k D I S]), ([P F J K,N A B E,P D M R,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L I G,k B L F,k E G F,k A A F,k A A I,k E K J,k A A K,k D K D,k D D O,k E O R,k E Q I,k E Q S,k E R E,k B L E,k B B M,k B E A,k D D L,k B R L,k B T T,k D A B,k F R T,k G A R,k D B D,k E A D,k G D M,k B S A,k D B K,k G B F,k G B J,k D Q M,k E B D,k G G F,k E M E,k E M K,k B M T,k A G J,k F M A,k G R A,k K G E,k J M J,k E A L,k F I I,k E I T,k E M M,k L I I,k F M E,k G G L,k A S E,k D T T,k F J E,k L I K,k E S D,k I O R,k I Q K,k D L K,k I E D,k B B S,k G B R,k E B Q,k E O I,k I Q D,k G F E,k D M B]),
  ([N I K M,P E F J,P B D M,P I L Q],[k A A A,k A A G,k A A J,k A A L,k A A M,k L A T,k B L G,k A A I,k E M E,k A A K,k A R O,k F K R,k D K B,k F O J,k F O K,k I J J,k J S Q,k E R J,k J T I,k K B I,k E A S,k J F L]), ([P M O Q,P D G L,N E G L,P I L Q,N K O R,P B D F,P E F J,P A B M,P B D M,P A F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k E I A,k E K E,k A E A,k A A I,k A A K,k B L E,k F L B,k F B I,k F G B,k K D O,k F L I,k E A D,k A R S,k I B L,k J F D,k D T M,k J T B,k I B I,k E B S,k E R J,k A K G,k K B I,k J F M]),
  ([P Q R S,N M O Q,P D J R,P B D J,N J M O,N F J K,P D G L,P B D F,N J O Q,N K M S],[k A A A,k A A B,k A A G,k A A M,k L A T,k D S S,k E F F,k E G M,k E I O,k E L M,k E Q E,k B L F,k D R G,k D T J,k E G F,k E G J,k E I A,k J E G,k B L E,k A K R,k F I B,k A S A,k B B M,k K E D,k F F A,k G A Q,k A S K,k D I S,k E A D,k E Q I,k A R R,k A R S,k E B S,k A D E,k F J A,k G M G,k D T O,k I L L,k I M A,k J I S,k A F R,k E O B,k A G A,k A B M,k F B M,k I B R,k A K G,k J F K,k J F T,k I B S,k F E M,k A Q I,k K A T]), ([P D G L,P B D F,P D J R,P B D J,N J M O,N F J K,N J M Q,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k D J M,k D R G,k D T J,k E G I,k E G J,k E I A,k J E G,k A E A,k A A I,k A A K,k A R O,k B L E,k A M G,k A S K,k D I S,k E A I,k F L B,k A D O,k A S D,k F I B,k F I D,k D T E,k E A D,k L I M,k A D F,k E Q I,k F G R,k F T R,k F T S,k G M F,k F E O,k K D M,k J I R,k E B R,k E M D,k I F J,k F E L,k J J M,k E A Q,k J E K,k J I I,k E O T,k K B F,k L I O,k B S K,k L I Q,k E R J,k J T B,k K D K,k J F D,k B G F]),
  ([N M O Q,P E F M,P G I R,N K M S,P I L Q,N J M S,N F M R,N D G I,P D E L,N F M O,N I M Q,N K M Q],[k A A A,k A A B,k A A G,k L A T,k D R M,k J G A,k B Q L,k B T R,k D R S,k B L F,k A K A,k J F S,k D S D,k E K O,k J I R,k B L E,k D I F,k B J D,k D S E,k I K O,k J J A,k D R T,k B M M,k E O T,k J F D,k K B F,k J T B,k E F S,k E F T,k B R A,k K B R,k J L E,k F D O]), ([P Q R S,P B F M,P G I R,N K M S,N B F G,N I K R,N F J O,P D F J,N D F G,N E G L,P A D J,N J M S],[k A A A,k A A B,k A A G,k A A J,k A A M,k B I Q,k E K F,k J G R,k A A I,k J E S,k K E D,k D D S,k K B I,k K E E,k E B S,k D D R,k J F L,k E K O,k J F M,k E A T,k K B F,k D G Q,k B R A,k E M Q,k J L E,k K B Q,k F B B]),
  ([P G I O,P K O R,N F J K],[k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k D T J,k J E G,k J E K,k A A K,k A R O,k D I S,k A S D,k A R Q,k D K B,k A D F,k F O J,k F O K,k E Q I,k K B F,k F E O,k E O T,k J J A]), ([N F J K,P D M R,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k D J M,k D Q J,k D R G,k D T J,k E G F,k E I A,k J E G,k A A I,k A A K,k B L E,k B B M,k F L B,k A S K,k D I S,k E A G,k E A I,k A G T,k A L B,k A S D,k B D Q,k F L E,k F L F,k F L G,k F L I,k G T D,k J A B,k E A D,k A D J,k A K E,k A D F,k A K L,k A Q M,k E Q I,k L I M,k G M F,k A M S,k E T L,k F E O,k G D D,k F F B,k F M F,k F R O,k G B E,k G B G,k D F B,k G K G,k J I S,k J T E,k D F F,k E O B,k L I R,k A M F,k D F L,k D F M,k F J K,k A M K,k D I K,k J G O,k A B Q,k A D B,k K A T,k K B A,k F D I,k F D K,k F J Q,k J F D,k J G E,k L I S,k F B I,k I B F,k L I T,k E R J,k J T B,k L J A,k D S D,k I G Q,k B M G,k E F Q,k K A Q,k K B O,k J L E,k F D O]),
  ([P I K M,P D E I,P B E G,P A B E,P G I M,N J M S,P I O Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k B L F,k E D I,k E G F,k A A I,k B L E,k B B M,k J S M,k E A D,k F R O,k G B F,k G K F,k E Q S,k B T D,k J S R,k B I D,k I E Q,k F A D,k F D L,k E B D,k J J D]), ([N G I O,N J M S,P F J K,P B E G,P A B E,P G I M,N Q S T],[k A A A,k A A J,k A A L,k A A M,k L A T,k A A I,k E K J,k A S O,k E A Q,k A S M,k D K K,k L J D,k B L G,k J T A,k E L Q,k G G J,k D D L]),
  ([N F M O,P D E I,N B F J,P F M S,N I O Q,N D F M,N L O Q,P G I L,P D E L],[k A A A,k A A B,k A A G,k I G D,k B L F,k J F E,k D Q E,k E E J,k E L F,k E D S,k L D M]), ([P E J L,N E F M,P A B E,P M O Q,P J L O,P B E G],[k A A B,k A A J,k F A J,k J A M,k A A I,k A G J,k D B M,k F G B,k D Q M,k G M T,k L E R,k J B D]),
  ([P F M O,P D E J,P A B E,N J M R,P I Q R,N I L Q,P B E G,N G K L,P M O Q],[k A A A,k A A B,k A A J,k A A L,k E D I,k A A I,k B F F,k E K J,k A A K,k F G B,k F T B,k B F G,k A D O,k I E T,k A D R,k G L G,k G L I,k D Q F,k G L L,k E B D,k D Q B,k G O A,k E B K,k I F D,k J D R,k G L A,k D K L,k G O E,k I E B]), ([P D F G,P G I O,P A B E,P B E G,P M O Q,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G F,k I J R,k A A I,k E K J,k B B M,k F E D,k F R S,k G M O,k E B D,k G L G])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P E G J,N F M O,P L Q R,P D M R,N J M S,P B E G,N D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k L A T,k D R J,k G R A,k D R G,k E K E,k E K F,k A A I,k E K J,k D K D,k L I L,k B E A,k A A S,k F A D,k F A E,k F A F,k G L G,k E R M,k E I S,k E J E,k B K B,k A D L,k F F E,k D D L,k B S T,k B T B,k F F T,k K D M,k E T M,k J R M,k I T A,k I D R,k A E T,k A F I,k E B R,k D M D,k I G J]), ([N D E I,N D G M,P D J K,N G M O,P G J K,N B D I,P I Q R,N E J K,P L Q R,N E G R],[k A A A,k A A B,k A A G,k A A J,k A A L,k I I E,k E E R,k E G F,k D K J,k D K L,k A A I,k E F A,k B B M,k J B E,k J D M,k G D M,k D M J,k G E B,k K D M,k L E Q]),
  ([N D F M,N F M O,P L Q R,N J M R,P D J K,N G M O,P G J K,N B D I,P I Q R,P B E G,P D M R,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k D L G,k I G L,k L I D,k B G T,k B L F,k E D I,k E G F,k E K E,k A A I,k E K J,k D K D,k E Q I,k A E A,k E K O,k B B R,k B B M,k I F D,k I E M,k G A E,k L J B,k G F B,k K D M,k L F Q,k E L F,k A A S,k J A T,k J F G,k E T L,k D K M,k D L Q,k I E T,k A F I,k I T A,k B L B,k F A I,k L J L,k I E A,k I E Q,k E D S,k J S Q,k I G K,k D M K]), ([N F M O,P A D F,P L Q R,N G M O,P I Q R,P B E G,P D M R,N J M S,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k D Q T,k E G F,k E K E,k A A I,k E K J,k A R O,k B B M,k A R Q,k A G E,k L J B,k F B S,k L I L,k L J K,k A A S,k A B G,k E B D,k E B G,k F B E,k G D M,k B J J,k E Q S,k K D M,k B T D,k E T L,k I T B,k E L F,k A F Q,k J F G,k A F J,k D M M,k D Q O,k L J M,k A E T,k F D L,k D L B,k J J S]),
  ([N J M S,P M O Q,P I Q R,P B E G,P L Q R,P D M R,N Q S T,P G I M,P J Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B S S,k B L F,k E D I,k E G F,k E K E,k E K F,k B B T,k G B T,k A A I,k E K J,k A A K,k A R O,k B L E,k B B M,k G F I,k A R Q,k D T E,k A G E,k B B Q,k L J B,k G E S,k L I L,k L J E,k L J J,k G K F,k L J O,k F D F,k F G B,k A D O,k G M T,k G L G,k G L I,k E B D,k D Q D,k G D M,k E Q S,k K D M,k B T D,k E L F,k J B D,k D K M,k I E T,k L J I,k D Q F,k J S Q,k G O A,k A T R]), ([P G J K,N D F M,P L Q R,P D E I,P J M S],[k A A A,k A A B,k A A G,k A A L,k L A T,k E D I,k E G F,k E K F,k E K I,k E K J,k F Q M,k B B M,k B J K,k G D M,k G D O,k G E O,k E Q S,k B T K,k K E O,k G E L,k E O F,k J S Q,k I E S,k E E D]),
  ([N D F M,P D E I,P J M S,P F J K,P A B E,P B E G,P L Q R],[k A A A,k A A B,k A A L,k A A M,k L A T,k A B G,k L J R,k E K F,k E K J,k A A K,k A I K,k D Q M,k E B D,k B E A,k F B F,k G L G,k A L J,k A D L,k F F E,k F F F,k F F S,k F F T,k E Q S,k K E O,k I D R,k F F Q,k E D A,k J R M]), ([P E G J,N B D F,P B E G,P F J K,P J M S,P A B E],[k A A A,k A A B,k A A G,k A A L,k A A M,k G R A,k G L G,k B L F,k E K J,k A A K,k B L E,k F B S,k F F F,k F F S,k E A D,k G K F,k E M K,k F R O]),
  ([P D F M,P J L O,P F J K,P A B E,P B E G,P J M S,P L Q R,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k A B G,k E G F,k E I A,k E K F,k A A S,k A A I,k E K J,k A A K,k B B M,k F T B,k A K T,k B E R,k G I A,k J F G,k E T D,k B E Q,k G R E,k E R R,k A E L,k L J T,k D L Q,k E B D,k E B F,k F B E,k F R S,k F T T,k G A A,k G A D,k A I A,k D K T,k G K F,k E Q S,k K E O,k F D L,k D Q Q,k J J J]), ([N L O Q,P M O Q,P B E G,P A B E,P I Q R,P J M S,P F J K,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k E G F,k A A I,k E K J,k A A K,k A R O,k E L F,k B B M,k B E R,k G I A,k A R Q,k L K A,k B E Q,k A G E,k L J S,k F A A,k D K J,k D K L,k L J G,k D K M,k I E T,k D Q F,k F A K,k J B G,k J D R,k E O I,k K G E,k F F Q,k G E L,k G L G,k E B F]),
  ([P K M R,P A B E,P B E G,P F J K],[k A A A,k A A B,k A A G,k A A L,k E G F,k E K J,k B B M,k F F E,k G D M,k G L G,k E B D]), ([P J M S,P D G K,N B D G,N B D M,P B E G,P F J K,P E G J,P A B E],[k A A A,k A A B,k A A J,k A A L,k A A M,k L A T,k A G L,k F L T,k G L G,k L J T,k L K D,k B L F,k E K G,k A A I,k E K J,k A A K,k F A K,k A E T,k E Q S,k B L E,k F F F,k G O L,k F F S,k F F Q,k E A D,k E J J,k E M K,k B I I,k I F B,k D L K,k D L M,k J R I,k J R K,k E O O,k E Q A,k K D Q,k L I A,k F F M,k I G I,k E F F,k F G B]),
  ([N M O Q,N D F M,N G J M,N B D G,N J M S,N J M R],[k A A A,k A A B,k A A L,k A A M,k L A T,k E I O,k B L F,k E K G,k E M E,k B S Q,k B L E,k K D Q,k E A D,k E O O,k I F B,k J R I,k D L K]), ([N D F M,P E G J,P D M R,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A G L,k B L F,k A A F,k A A I,k A A K,k D K D,k A G K,k E L E,k A L B,k I E L,k F L R,k D R G,k B J F,k L I L,k A A S,k F A E,k G L G,k L K D,k E J E,k A D O,k A R A,k E Q S,k E T L,k F F Q,k A Q M,k E T F,k A F E,k D L T,k L K E,k L K F,k D B M,k F G B,k D B K,k L J K,k B S R,k E R J,k L I B]),
  ([P E G J,P D M R,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K G,k B L F,k E I A,k A A I,k E K J,k A A K,k A R O,k B L E,k A K T,k A R Q,k E A D,k A G E,k L J B,k L I L,k A A S,k F A D,k F A E,k G L B,k L K D,k E J E,k E Q S,k G B D,k E T L,k F E B,k A E T,k B M E,k G R A,k E A O,k F B S,k B I D,k G K F,k J S R,k F R O,k E A Q,k E M E,k L J J]), ([P D F M,P J K O,P A D F,P G J K,P D M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k L F K,k A L L,k E G F,k E K F,k A A I,k B B M,k K D K,k F D Q,k J F F,k E R J,k J G K,k F D I,k E K T,k K D R])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P A F J,N M O Q,P A B E,P D M R,P B E F,N K M R,N D F M,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k L J B,k D R M,k B G T,k E K L,k B L F,k E G F,k E K F,k A A S,k A A I,k B T S,k E G Q,k E M E,k E Q S,k A D L,k B F F,k G M O,k I F D,k B L E,k B B M,k B T R,k E T S,k F F B,k E T L,k A D S,k E K O,k D M T,k A D K,k F F I,k F F J,k E Q T,k F E E,k K D K,k E L I,k E R J,k F G I,k F G K,k J G K,k J G L,k E K T,k D L Q,k F G A,k K D R,k L G O,k F E F,k D Q A,k K F D,k I E R,k E O L,k D K J,k J B I]), ([P B D G,N M O R,N A F J,P M O S,P J K O,N L Q R,P E I L,P B E G,P D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k D D B,k A R J,k L K I,k D J M,k E G F,k A A I,k E J G,k A A K,k E R J,k E B D,k B E E,k L I G,k B B M,k D B M,k B J I,k A A S,k B D G,k B D I,k G D S,k G E I,k E T J,k G F S,k D R F,k A F G,k A F I,k A F O,k D Q R,k I S T,k D M M,k G F L,k B K T,k E S O,k F A G,k I L B,k J B Q,k E K T,k E O L,k K F D]),
  ([P G J L,P M O S,N G O Q,P B E G,P A B E,P Q R S,P E I L,P J L Q,N M O Q],[k A A A,k A A B,k A A G,k A A L,k J R A,k B J G,k E G F,k E M E,k E Q K,k B L A,k B G T,k B B M,k B K T,k J E J,k G E F,k F A G,k G F L,k J B Q,k D E E,k E O M]), ([P M O S,N L Q R,N M O Q,P B E G,P D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k D B O,k D B S,k L K I,k B L F,k E D I,k E G F,k E I A,k A A I,k B T S,k E J F,k E K J,k A A K,k E R J,k E B D,k E L I,k B B M,k I T T,k B T R,k D D I,k D D R,k B J I,k L I D,k A R R,k B D G,k F R S,k G D M,k A G E,k E K O,k G E I,k D T J,k B D M,k E L M,k L G T,k G F S,k A A S,k G K F,k E T L,k F D I,k I E Q,k I F D,k L K K,k D K J,k L K M,k D L Q,k A F G,k L K L,k D Q R,k G F J]),
  ([N L Q R,N M O Q,P B E G,P D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k L K I,k L K O,k B L F,k E D I,k E G F,k E K G,k A A I,k E M E,k E Q J,k A A K,k E R J,k E B D,k B L E,k B B M,k K D Q,k D D R,k K D R,k L I D,k A R R,k B D G,k E O O,k D D E,k E K T,k B E I,k D T J,k B D M,k B Q G,k A R J,k J G K,k L I L,k G F S,k F G I,k F T M,k A D Q,k G Q B,k A L L,k G L I,k J B Q,k D Q A,k D K J,k I E R]), ([N M O Q,P D M R,P B E G],[k A A A,k A A B,k A A G,k A A L,k L A T,k L K I,k L K Q,k E G F,k E K F,k B T S,k E B D,k B B M,k K D K,k B T R,k A R R,k L E R,k E K O,k D T J,k E D E,k G D R,k J F F,k L I L,k E Q T,k G M T,k F G D]),
  ([P L Q R,P D M R,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k L K I,k L K R,k E G F,k E I A,k E K E,k E K F,k E K G,k A A I,k E K J,k E B D,k B B M,k B T O,k B J K,k A R R,k G D M,k G D O,k G D Q,k G D T,k B I B,k D T J,k K D M,k K E D,k K F K,k B L Q,k L I L,k E Q A,k D E M,k L K B,k E M B,k L J Q]), ([P D M R,P B E G],[k A A B,k A A J,k L A T,k L K I,k L K R,k L K S,k A A I,k E B D,k E R J,k G J D,k L I D]),
  ([P K O Q,N L Q R,P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k B L F,k E K E,k A A I,k E K J,k A A K,k A R O,k E R J,k D T B,k B L E,k D A L,k B E A,k A R Q,k G I T,k G J D,k G K A,k K E E,k E A D,k D A K,k A G E,k L I D,k B R R,k G B G,k D S F,k E B D,k B R Q,k F L I,k D T J,k F F F,k F S A,k G G I,k G G K,k G G R,k G R A,k J T A,k K G J,k F I J,k E A Q,k E F T,k E O L,k I F S,k B B J,k J Q I,k I F R,k D L K,k D F B,k G L E]), ([P K M S,P B D F,P J K O,P G I O,P F J K,N L Q R,N I K Q,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B E E,k B R D,k E G F,k A A I,k B R J,k A A K,k D K D,k E R J,k B B M,k B R R,k F F F,k G G K,k J L J,k G I A,k G I J,k G J D,k G J R,k G D O,k B R Q,k K G J,k B S J,k D S F,k E B D,k E F T,k E M T,k E O L,k F Q D,k B B J,k G G R,k J Q K,k D I S,k K G T,k E R R,k D F B,k G K I,k I L F,k F J S]),
  ([P F M S,N J K Q,P J K O,P E L Q,N I K O,P E G J,P A E G,P M O T,P B D F,P D F M],[k A A J,k E R R,k F J D,k D F B,k G K I,k D D F,k I L F,k E M R,k F K D]), ([N Q R T,N G I L,P F J K,P J K O,P M O T,P B D F,N F M O,N D F J,N A F J,P G I O,N G J Q,N L Q R,N I K Q],[k A A B,k A A G,k A A J,k A A M,k L A T,k B J A,k E J D,k E F T,k E M T,k A A I,k A S K,k D I S,k E A F,k E R J,k A S J,k J F D,k G G R,k G J J,k L I D,k D K J,k B B J,k D S F,k E B D,k K G T,k L L D,k J L K,k J L Q,k J T Q,k I K E,k E E O]),
  ([P A B D,N F O Q,P G I Q,N G I L,N A M O,P B D F,P D G J,N A F J],[k G Q F,k G L E,k I K K,k D L K]), ([P E L Q,N G I L,P J K O,P K R S,P M O S,N A M O,P B D F,P Q R S,P F J K,P A D F,P M S T,N F M O,P G I O,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k G Q O,k L I D,k B B J,k B L F,k A A I,k D I S,k E A J,k D S F,k E B D,k B L E,k K G T,k E A D,k F D O,k J F D,k J L K,k J L L,k J L S,k J T O,k J T Q,k E G B,k E A S,k J F S,k L L F,k F O D,k D F B,k G K I,k I M S,k I B J]),
  ([N G I L,P B D F,P E I K,P F J K,P J K O,N L Q R,P M O S,P G I O,P M O Q,P M O T,N D F J,N G J Q,N I K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k B J A,k L L B,k E G F,k A A I,k A S K,k D I S,k D O D,k E A F,k E A J,k E R J,k B B M,k A S J,k L K T,k F G M,k F O D,k G J D,k G J J,k D K J,k G Q O,k I B O,k J F D,k J F F,k I R G,k L L E,k E B D,k E O B,k K G J,k G K L,k G K S,k G L G,k L L G,k D G I,k B B L,k E G B,k J T L,k J T O,k I A G,k J L K,k F B B]), ([N F M S,P B D F,N A M O,P D G J,N A F J,N L Q R,N D F K,P E I L,P F G L,P L R S],[k A A A,k A A B,k A A J,k A A M,k L A T,k J L G,k E K G,k A A I,k D K D,k E R J,k J L R,k J L S,k I D R,k I D S,k E B S,k D E S,k G L E,k G Q F,k D M E,k I K M])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P F J K,N L Q R,P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k L K T,k L L A,k B D O,k B L F,k E G F,k E I A,k E K E,k E K F,k A A I,k D K D,k E R J,k E K O,k B B Q,k B L E,k B B M,k B T L,k D B E,k D B M,k I S M,k F G M,k F O D,k G J D,k K G A,k B E E,k E A D,k E R I,k D B K,k I J S,k G Q O,k I B O,k J F B,k J F F,k J F I,k B D I,k B D R,k B E D,k G I J,k J F D,k G G O,k A R L,k D S F,k E B D,k G F S,k G G E,k E L S,k B O F,k E D K,k B O I,k G R A,k I B M,k I M D,k E A Q,k D B T,k B O G,k I B G,k L L B,k L L I,k B B S,k J F E,k J Q M,k B Q A,k E D S,k E O L,k E O O,k K G J,k L L J,k F J D,k I G B,k I G L,k D J F,k I E D,k I E E,k G K L,k E B R,k D E S,k F B B,k I G J,k G L E,k D L T,k D M E,k I G I,k J S D,k E B L,k I A E]), ([N L Q R,P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L L A,k L L K,k B L F,k E I A,k A A I,k A A K,k A R O,k E R J,k E K O,k D J M,k D Q J,k D R G,k D T J,k J E G,k B L E,k D B E,k I S M,k A R Q,k D K B,k G J D,k A G T,k A S K,k E A I,k E A D,k E R I,k A G E,k F O K,k F O L,k I J J,k I R B,k E B S,k J F D,k G T D,k K B F,k K B I,k J I F,k J I G,k L I M,k J T D,k J F L,k J F M,k F M F,k F R O,k E A Q,k E A S,k D G Q,k D I E,k D K T,k B M M,k B O L,k J T Q,k A B R,k E R L,k K B G,k K D A,k F E A,k D F B,k I L F,k E F T,k K A O,k K B R,k J L D,k F B B]),
  ([P K M S,N F M S],[k A A A,k A A L,k B F L,k E K J,k A A K,k B F M,k B E A]), ([N G I L,N A B D,N F M S,P B D F,P K R S,P L Q R,N K M R,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L L M,k E D I,k E I A,k E K E,k E K F,k D E S,k D F B,k D F E,k A A I,k A A K,k A R O,k A S K,k D O D,k E A I,k E Q S,k K E D,k K D M,k D T F,k L K S,k J S L,k J S T,k J T B,k J L O,k E G E,k E B R,k I R F,k J L L,k F G R,k J S Q,k E M D,k D R G,k L J A,k F I G,k E A Q,k J I L,k I F I,k I F J,k E F Q,k D F L,k K A Q,k F J J,k J L E,k I M L]),
  ([N A B D,N F M S,P M O R,P B D F,P L Q R,N D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L L M,k B L F,k E G F,k E K E,k E K F,k A A S,k D E S,k D F E,k A A I,k E K J,k A A K,k D T B,k B L E,k B B M,k K E D,k B E A,k B G Q,k D A G,k E A D,k E G E,k E Q A,k B G F,k J K B,k K D M,k J I S,k I M G,k J J B,k J F D,k E L F,k E O B,k D J A,k J F G,k L L O,k J E G,k J F E,k J I T,k F G S,k L B A,k E D S,k E O O,k I D O,k I D S,k J J S,k J L M,k E B E,k I O A,k G K I,k G K S,k I B K,k G M D,k F B J]), ([N F M S,P B D F,P L Q R,P M O R,N D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L L M,k L L Q,k B L F,k E K E,k E K F,k A A I,k E K J,k A A K,k D K D,k D T B,k B L E,k K E D,k B E A,k E R L,k B G Q,k D A G,k E A D,k E K B,k E Q A,k E R M,k D R G,k B G F,k J K B,k K D M,k J I S,k I R E,k J J B,k E O B,k A S Q,k J L L,k D K L,k J S L,k I D S,k E A I,k E D S,k J F E]),
  ([N G I L,P A B D,N J M O,P M R S,P L Q R,N D F M,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k E D I,k E G F,k A A K,k A S K,k E A I,k B L E,k B B M,k A S J,k J S T,k E A D,k D K J,k I F B,k I E Q,k D L K,k J S Q,k F F Q,k G E L,k G L E,k D S I]), ([N E I L,P A B D,N D F M,N L O Q,P B E G,P M O Q,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k E D S,k L L L,k D S M,k E D I,k A A I,k E K J,k A A K,k J F E,k G B S,k G I A,k F G B,k F M S,k D Q B,k J Q D,k A D O,k I A D,k G L F,k G L I,k E B D,k D M K,k I F D,k L E M]),
  ([P D E I,N E G J,N D F M,N J M R,P F M O,N I L Q,P B E G,P M O Q,P E I L],[k A A A,k A A B,k A A G,k A A J,k L A T,k L K T,k L L L,k D S M,k E B D,k E K F,k A A I,k A L Q,k A J G,k B G T,k F M S,k G J D,k B B R,k E Q A,k G E S,k I O M,k I E B,k L J I,k L D O,k D G K]), ([P D G K,N A B E,P A B D,P L Q R,P G K R,N B D I,P D J K,P D E M,P B D F,P I Q R,N B D K,N D K L,N J M O,P M R S,N D F R,N D G J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A O E,k E S K,k D M O,k D M Q,k A M O,k B L F,k E G F,k A A I,k E K J,k D G D,k D K D,k D L Q,k B B M,k G A E,k F L O,k A J F,k G D O,k G E E,k K D M,k A I G,k E L K,k L E S,k K E O,k K F G,k E T O,k I T Q]),
  ([N D G M,P E I Q,P I Q R,N D F M,P G J K,N G M O,N L O Q,P D J K,P D I L,P D E M],[k A A A,k A A B,k A A G,k A A J,k A A L,k L E Q,k A J A,k B L F,k E G F,k E K J,k E L F,k B B M,k J B D,k G E B,k D K M,k J D M,k I E T]), ([N D G J,P F M O,P A B D,P B D F,P B E G,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k A B D,k E R O,k L K T,k L L L,k B L F,k D S F,k D S M,k E G F,k E K E,k E K F,k A A F,k A A I,k E K J,k A A K,k F A R,k A L Q,k D T B,k B G T,k B B M,k I S L,k K D K,k E L E,k F G B,k G J D,k B J K,k F L O,k G I A,k G J I,k B B R,k L E R,k A D O,k E Q A,k B J J,k B J S,k G E L,k K D M,k L L S,k G E S,k G L F,k I A E,k I A F,k G B S,k L L T,k A T G,k D M K,k L M A,k D K O,k D K L,k J D I,k J D R,k J D T,k A J O,k A J K,k A J M,k G M R,k G M S,k D M M,k L M D,k G M Q,k D L T,k A O E,k L M B,k A O K,k G M T,k J D K]),
  ([P D J K,P K R S,N D K L,N A B E,P A B D,N A F M,P I Q R,N E J K,P E I L,N D F S],[k A A L,k I T K,k E F A,k J D M,k A Q D,k D G K,k A Q B,k G R O,k G M S]), ([P K R S,P I Q R,N K M R,N D F M,N B D G,P G I L,P E I L,N D K L,N A B E,P A B D,N A F M,N E J K,N D F S,P D G K],[k A A B,k A A O,k L M F,k I T G,k I E E,k I E F,k I E G,k D I B,k D L M,k L D R,k J D I,k J R S,k G O I]),
  ([P F M O,P A B D,P B D F,P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A B D,k E R O,k L K T,k L L L,k L M E,k B L F,k E K E,k E K F,k A A F,k A A I,k E K J,k A A K,k D K D,k F A R,k A L Q,k D T B,k B L E,k I S L,k E L E,k F G B,k G J D,k I F D,k A L B,k G I A,k A I L,k E A D,k I F E,k A D O,k E Q A,k E B D,k D R G,k I E T,k B J F,k G L E,k G L G,k I A D,k G G I,k D L T,k J Q B,k K D M,k L E T,k L L S,k E D S,k E O I,k J O R,k E S F,k L M G,k E J L,k E O B,k K F I,k I O G,k B O I,k E B L,k I Q A]), ([N K R S,P A B D,N G K L,N D M R,P F J K,N F M O,N E K O,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k E G F,k D K D,k E F L,k E J L,k K F I,k B B M,k B B G,k I R D,k E K O,k E B L,k F F I,k G D R,k I S E,k D S F,k D L T,k G L E])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P I Q R,P B D G,P A B D,P F J K,P K R S,P E I Q,N E J K,N E G K],[k A A A,k A A B,k A A G,k J D M,k J D I,k E G F,k B S I,k B B M,k B S G,k G E B,k L G L]), ([N D G K,P A B D,P F J K,N F M O,P L Q R,P K R S,N E J K,P E I L,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k A I R,k B D O,k E E S,k E F A,k B B Q,k G E S,k D L T,k I E B,k D K L,k L M K,k E Q A,k K E D,k L I D,k F F F,k D S F,k G L E]),
  ([P Q R S,P D G J,N F M O,N L O Q,P A B D,N D F M,N D F K,P F J K,P L Q R,P F G L],[k A A A,k A A B,k A A J,k A A L,k A A M,k G F F,k E K F,k E K J,k D K D,k G I Q,k K E D,k I D R,k F F F,k E B R,k G L E,k I G J,k D M D]), ([P G I Q,P I Q R,P B D F,P D G K,P A B D,P O Q T,P E I L,N G K O,N D F M,N D M R,N G J K],[k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A L Q,k J R D,k E B D,k J I J,k E I G,k A A K,k D K D,k D T B,k A L F,k I E L,k D R G,k J R K,k G G I,k A Q L,k F F Q,k J R S,k A Q G,k G L J,k I E M,k I E E,k E B L,k D I B,k L F B,k J D I]),
  ([P D E I,N D F M,N F M O,N B F J,P G I L,N L O Q,N I O Q,P F M S,P E I L],[k L J F,k A J I]), ([N G J K,P E I Q,P B D F,P A B D,P O Q T,P E I L,N D F M,N D M R,N F M O,P L Q R,P F G L],[k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A L Q,k B J G,k D S F,k E I F,k A A F,k A A I,k E I G,k A A K,k D K D,k D T B,k B J F,k E I L,k A L B,k B E A,k A I L,k D R G,k A L J,k I E T,k I F A,k G G I,k B A R,k K D M,k D K O,k L M M,k I G E,k E K B,k E Q A,k L M J,k I O K,k L M L,k A S Q,k I G I,k L M O]),
  ([P A B D,P B D F,P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A B D,k L K T,k L L L,k L M I,k B L F,k E G F,k E K E,k E K F,k A E B,k A A I,k E K J,k A A K,k A R O,k D T B,k B L E,k B B M,k K D K,k E R L,k G I A,k D T E,k L L R,k D R G,k B B Q,k E R R,k F A L,k G G I,k G E S,k I G A,k K D M,k L L S,k A S F,k E L F,k B B S,k G B S,k J F E,k L L T,k D K R,k J F G,k B O S,k E O I,k A I F,k L M Q,k J A M,k J A O,k D K L,k D K M,k D K O,k L M R,k I E T,k I G E,k B J K,k I F D,k L M J,k B J J,k D L Q,k L M L,k E S J]), ([N D F M,P E Q R,P M O Q,N A B D,P L Q S,P L Q R,P M R S,P I Q R,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k D S M,k E D I,k E G F,k E K E,k E K F,k A A S,k D E S,k D F E,k A A I,k E K J,k A A K,k A R O,k B L E,k B B M,k I E Q,k I M G,k A L B,k B D Q,k D T E,k D R G,k G G A,k B B Q,k G G I,k E A L,k L D T,k G E S,k K D M,k G D D,k L D R,k E D S,k L E G,k E B D,k I F D,k L J R,k A M E,k J T G,k D J J,k D S B,k E E D,k G K J,k J F E,k K F G,k F M S,k G E B,k I A A,k I M T]),
  ([P F J K,N O R T,P D E I,N D J K,P D F M,P B D F,N D F I,N J M R,P D E L,N F M R,P K O R,N A B E,N K M R],[k A A B,k A A J,k J J O,k D S O,k A A I,k I I F,k K D M,k E E L,k L B B]), ([N E I L,P D F M,P B D F,N M S T,N A B D,P L Q R,N D M R,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k D S M,k E D I,k E I A,k E K E,k E K F,k A A S,k D E S,k D F B,k A A I,k A A K,k A R O,k A S I,k D T B,k B L E,k I R L,k A K T,k F J A,k D T E,k E A D,k B A K,k K T B,k J F D,k J I S,k B A A,k K D M,k E O B,k E D S,k J F E,k E A I,k B L T,k I S G,k J S L,k J S T,k J T B,k I S I,k D F M,k F G R,k G B G,k D F Q,k K E O,k K E R,k F K G,k F K L,k E D A,k J S Q,k L O A,k I S F,k F J O,k L J A,k D F L,k K B M,k E A Q,k F J J,k K A I,k I G Q,k E F Q]),
  ([N Q R S,P B D F,N D M R,N A B D,P L Q R,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k D F T,k E K E,k E K F,k D E S,k D F B,k A A I,k E K J,k A A K,k D E Q,k D T B,k E G E,k E Q A,k K D K,k I R L,k F K R,k B E A,k D E M,k L L Q,k E G A,k L M T,k F I M,k F J A,k F J D,k J J B,k J K B,k L O B,k E B A,k I D S,k I J M,k F I J,k K E M,k K E O,k B Q D,k B Q K]), ([P B D F,P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L L L,k L M S,k B L F,k E K E,k E K F,k A A I,k E K J,k A A K,k D T B,k D E S,k L O D,k B L E,k B E A,k G I Q,k G J D,k G K A,k K E D,k E A D,k L I D,k B R R,k F I J,k G B G,k E B D,k B R Q,k I D S,k F I D,k F L T,k E D S,k D R G,k L E F,k G G I]),
  ([P D F G,N J M R,N D M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k E I A,k I J R,k A A I,k F R M,k E A Q,k J S R]), ([N F J K,P F G L,P L Q R,N I K O,N I M R,P M R S],[k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k D T J,k J E G,k A A I,k A A K,k A R O,k A S K,k D O D,k E A G,k E A I,k D K B,k L K S,k J T E,k J T B,k F O K,k I R B,k E B R,k J E L,k J I K,k K B F,k E R I]),
  ([P D F J,P D E I,P B E G,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L L L,k L O E,k B L F,k E D I,k E K E,k E K G,k A A I,k E K J,k A A K,k A R O,k D T B,k B L E,k I R F,k B T O,k I S M,k A L B,k I R Q,k A R Q,k E A D,k F T B,k B M E,k L O F,k A G E,k J F D,k D F F,k D K T,k L O G,k A K Q,k F B S,k F L D,k F R T,k I J S,k I R O,k L F R,k A K O,k I R T,k G K F,k K D M,k E K O,k J S L,k E Q A,k E S S,k E L F,k B F O,k E A I,k I R J,k I J T,k J E T,k D G K,k D T K,k E D S,k I S I,k G R L]), ([P D E I,P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k L K T,k L L L,k L O E,k L O I,k B L F,k D S M,k E D I,k E G F,k E I A,k E K E,k E K F,k A A I,k E K J,k A A K,k D T B,k D L A,k D L B,k G R A,k B L E,k A J G,k G R B,k B B M,k I D L,k G I A,k G G I,k E B D,k D Q A,k B D E,k E B F,k K D M,k G D O,k I R G,k G E S,k G E L,k E L F,k K E D,k E O B,k E Q A,k G E B,k I R J,k J S L,k D G K,k A B G,k G K F,k L J I,k F B E,k D L G,k J F G,k F D L,k D Q O,k J J S])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P G M R,P D G M,N D M R],[k A O L,k A O K]), ([P I Q R,N B D F,P B E G,P E I Q,N G M R,P G I Q],[k A A G,k L K T,k J D K,k J J B,k G S E,k A L R,k A L T]),
  ([P M O Q,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O E,k L O J,k E G F,k A A I,k A A K,k A I J,k D K L,k G Q R,k B B M,k I S M,k A E L,k B D G,k D L K,k D L M,k G F I,k J E G,k D M F,k L O K,k L O L,k E Q A,k G J D,k L F R,k L I D,k G R A,k E B D]), ([P D F M,P G I L,P B E G,N B D F,N I Q R,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k B L F,k E K F,k E K G,k A A F,k A A I,k E A S,k E Q A,k B T S,k B L E,k E J M,k E O D,k J F S,k B T R,k B I G,k F R Q,k A L O,k I S B,k E K O,k D F F,k A L M,k F T M,k K D K,k J G I,k J G J,k B Q E,k E O O,k K D Q,k E T J,k F D I,k G T G,k G K F,k L F T,k F S E,k L G A]),
  ([N D E I,P F J K,P B E G,N I Q R,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L O M,k B D O,k B L F,k E K F,k A A F,k D K J,k G Q R,k A A I,k A I J,k E A S,k E Q A,k E G Q,k E M E,k B B Q,k B L E,k E O D,k A E L,k A K A,k J F S,k B D K,k D R T,k D L K,k A K B,k B D M,k G B G,k L O O,k G F S,k K E D,k G S K,k L G D,k D R D,k G K F,k J B Q,k J G J,k I A I,k F D Q]), ([N D F M,P D E I,P I K M,N B D F],[k A A A,k A A B,k A A L,k I E R,k B L F,k E D I,k A A K,k B L E,k A L B,k D Q A,k G R B]),
  ([N D F J,P D F M,P B E G,P Q R S,P F M O,N E G L,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A L O,k G R A,k L F T,k E I A,k A A I,k B F F,k A L M,k E B D,k I D L,k G I T,k G K F,k E K O,k L K J]), ([P F J K,N I Q R,N B D F,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k L O Q,k B L F,k E D I,k A A I,k E K J,k A A K,k E A S,k E Q A,k E M E,k B L E,k J F S,k L O R,k E A D,k A L O,k I S B,k L O O,k F R O,k A L M,k A R G,k A S K,k D F F,k A R M,k A S J,k L O S,k F B S,k I M F,k G K F,k E K T,k D G I,k K D R,k E T J,k F S M,k G T I,k E L M]),
  ([N I Q R,N B D F,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k L O T,k B L F,k E K G,k A A K,k A R O,k E A S,k E M E,k D T J,k J E G,k B L E,k D K B,k J F S,k A S D,k A S K,k E A D,k F O I,k I R B,k F O O,k F R O,k J I G,k K D Q,k D K T,k E O B,k E D B,k K A T,k J G Q]), ([P Q R S,N B D F,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k L Q A,k B L F,k E D I,k E K F,k A A K,k D T B,k E J F,k E M E,k G D J,k B L E,k A S R,k E A D,k A S Q,k B I I,k B I O,k F R O,k G B G,k D K L,k G D D,k J T R,k D F F,k D K T,k K E D,k L O R,k B Q O,k D A S,k B Q F,k F T I,k G B M,k I R I,k B F S,k B O L,k A S I,k D L I,k K D R,k E B S,k J F T,k A L M,k F D I,k L O S,k E T J,k G K F,k F S M,k D G I,k E L M,k G T I]),
  ([N B D F,P B E G],[k A A A,k A A B,k A A G,k A A L,k A A M,k L A T,k L K T,k L O M,k L Q B,k B L F,k E K F,k D T B,k B T S,k E J F,k E M E,k E R J,k B L E,k B T R,k K D K,k E A D,k E K O,k A R I,k B I I,k F R O,k D M T,k G D D,k D K T,k A F A,k I S B,k L F K,k J F D,k E B D,k L O G,k G R A,k I J S]), ([P D F M,P L Q R,N D M R,P B D F,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B L F,k E K F,k E M E,k B L E,k K D K,k E A D,k A R I,k F I O,k L L R,k G B G,k J F S,k E R R,k F J D,k E B A,k D F B,k K E O,k L O B,k I L S,k B Q K,k J E F]),
  ([P D E I,P M O R,N M O Q,N D F M],[k A A A,k A A B,k A A G,k A A L,k E D I,k E G F,k B T S,k E M E,k I E Q,k B B M,k B T R,k I E R,k E L M,k E D K,k G E G,k L E B]), ([P J M O,N G K L,P M O R,P G K O,N D M R,P A B D,P I K M,P D I K],[k B S O,k I S J,k K L E,k A Q L,k D L T,k L F D]),
  ([N Q R S,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k L Q D,k B L F,k E G F,k E K F,k E K J,k A R O,k D K D,k E Q A,k E R J,k D T B,k B T S,k D S T,k E J F,k E M E,k B L E,k B B M,k I S L,k K D K,k L Q E,k B T R,k D T E,k A R I,k A L Q,k D R M,k I E M,k L Q F,k E K O,k B B Q,k D M T,k E B L,k A E I,k D E S,k D K L,k G E S,k A E K,k D M I,k A B D,k J D I,k L Q G,k F A S,k D S S,k E I O,k I A D,k E B D,k G D R,k I F D,k L E R,k E Q T,k D S L,k E D E,k F G D,k G M Q,k G M R,k G M S,k G M T,k D L T,k D M M,k L M B]), ([P M O R,N D F M,N M O Q,P J L Q,P O R S,N D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D R M,k L Q F,k E G F,k E K J,k A A K,k D K D,k F G D,k D E S,k B B M,k G I B,k B D G,k E I O,k G F J,k I E L,k D S L,k J R A,k E B D,k G M Q,k I F D,k D L Q])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N B D G,P I J M,P A B D,P B E G,N D F M,N D G J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A E E,k L K T,k L O M,k L Q D,k L Q I,k D L O,k D L Q,k D L S,k B L G,k B L F,k D Q T,k E D I,k E G F,k E K F,k E K G,k A A I,k A A K,k D T B,k B T S,k D R M,k B G T,k B I A,k B L E,k G S M,k I E Q,k J A D,k B B M,k B T R,k B E I,k B B R,k G B G,k L O K,k D K J,k L I A,k B D J,k E K O,k K E D,k G F S,k E L I,k D M G,k J G L,k J R A,k A J B,k E R T,k F G I,k A O I,k I J A,k A D T,k G Q A,k J D J,k G O B,k E O O,k D G T,k G E T,k K D Q,k L G E,k L G J,k E O L]), ([N A F M,P G M O,P A B D,P B E G,P B D G,P D M O,N D F M,P I J M,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k L K T,k L O M,k L Q D,k L Q I,k A B E,k E S L,k A K R,k A L A,k B L F,k D Q T,k E D I,k E G F,k E I A,k E K F,k E K G,k A A F,k A A I,k A Q S,k B K G,k A R I,k D T B,k D J Q,k A B F,k A M Q,k D R G,k A D O,k B L E,k G O B,k G S B,k I E Q,k B B M,k J E I,k E J M,k G A K,k K D K,k B E I,k D S F,k D G T,k A J R,k D K J,k B D E,k B D M,k G O J,k E K O,k G F S,k A S J,k L G E,k B Q G,k E O L,k E O O,k G E T,k K D Q,k E T J,k L G I,k L G J,k E K T,k J G K]),
  ([P G M O,P D M O,P A B D,P B E G,P G J K,N D F M,P I J M,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L O M,k L Q I,k L E R,k B L I,k D J T,k E D I,k E G F,k E K F,k A A F,k A A I,k D K D,k D R M,k I F D,k G M B,k I E Q,k B B M,k K D K,k E J M,k K D L,k L Q K,k D K J,k I E O,k E K O,k L Q L,k A S J,k G D S,k A B T,k A D T,k F G I,k J G J,k J G K,k E O L,k E K T,k K D R,k K F D,k F E F]), ([P D M O,P G J K,P B E G,P A B D,N D F M,P I J M,P D J M],[k A A A,k A A L,k L O M,k L Q I,k L Q M,k B L I,k D Q R,k J Q T,k I F D,k E K T,k L Q K,k K D R,k A F G,k E T J]),
  ([N G M O,P Q R T,P M O S,P F M O,P A B D,P B D G,N M O Q,P G J K],[k A A A,k A A B,k A A G,k A A L,k D S L,k E J T,k J Q T,k E G F,k B F F,k G M Q,k E K T,k B B M,k G J A,k F G F,k E K O,k K F D,k G D S]), ([N J M O,P A B D,P B E G,N D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k L Q I,k B L F,k E D I,k E G F,k E I A,k E K F,k E K G,k A A I,k E K J,k A A K,k D K D,k B T S,k D R M,k D S S,k E I O,k E L M,k E M E,k E Q F,k E Q G,k B L E,k B B M,k B T R,k B E I,k I E L,k I E Q,k J E I,k D D R,k E A D,k E K O,k B D I,k E B D,k D K J,k G B G,k G F S,k G D S,k I F D,k L Q O,k K E D,k L Q K,k I L Q,k E L I,k A T K,k L Q J,k D K S,k A J S,k J D B,k J D D,k J D E,k J E B,k E O L,k D K M,k D K O,k E O O,k I E T,k I L R,k K D Q,k L Q Q,k G F L,k D E E,k K F D,k E F K,k E F D,k G E A]),
  ([P M O S,P B D G,P A B D,P J M O],[k A A A,k A A B,k A A G,k A A L,k E G F,k E K J,k A A K,k B B M,k F F M,k G E I,k G L E,k B J K,k D S F]), ([N G J K,N K Q R,P I K M,N E G L,P I L Q,N J O Q,P A B D,P J M O,P A D F,P B D G],[k A A B,k A A J,k D Q M,k D S F,k E B D,k A F E,k E S I,k K L R,k E T A,k J Q M,k E D M,k A S J,k I F F,k D K J]),
  ([P B D G,P J M O,P I K M,N G O Q,P A B D,P F J O,P Q R S,N E G L,P A D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k L A T,k L Q S,k B E J,k B L F,k D S M,k E G F,k E K G,k A A F,k A E D,k A E F,k A A I,k K D R,k B L E,k B B M,k K D Q,k K F S,k L Q B,k G I J,k E K T,k E O O,k E R O,k B Q G,k L Q T,k J G K,k F G I,k A D Q,k G O S,k G L F,k I K S,k D M I,k A T K,k I L A,k D K S,k E D M,k A J D,k I E R,k J B Q,k D K J]), ([N M O S,P A B D,P B E G,N D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k L Q D,k L Q I,k D R Q,k L Q R,k B L F,k E D I,k E G F,k E K G,k A A F,k A A I,k E K J,k E M G,k A A K,k D K D,k D T B,k A B D,k B L E,k B B M,k K D Q,k E J M,k K F S,k B E I,k A B B,k E A D,k E O O,k I E O,k B D I,k G I J,k I F B,k B Q G,k G F S,k L R A,k D L K,k D M G,k J G J,k J Q M,k A J B,k E R T,k F G I,k I I R,k A D T,k E B D,k I F D,k G R D,k D Q A,k G O K,k I E R,k D K J,k J B Q,k L G E,k G Q B,k D G T,k A B I]),
  ([P G K Q,P A B D,N D F M,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L O M,k L Q D,k L Q I,k L Q R,k L R B,k B L F,k E G F,k A A F,k A A I,k A A K,k A R O,k B T S,k E J F,k A B D,k B R I,k L Q S,k B L E,k B B M,k E J M,k B E K,k J M B,k B T R,k A B B,k D T E,k G E I,k B D I,k G I J,k E S B,k B K J,k B B Q,k B J I,k B J R,k G F S,k G F D,k E B D,k B J F,k K L R,k D L T,k D R B,k E M T,k I K L,k I L T,k L G J,k E T J]), ([P A B D,N D F M,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L O M,k L Q D,k L Q I,k L Q R,k L R B,k L R D,k B L F,k E G F,k E K F,k A A K,k D K D,k B T S,k E J F,k E M E,k E Q J,k L Q S,k B L E,k B B M,k A L B,k G I E,k B T R,k I E M,k D D R,k D M A,k E A D,k G E I,k D R G,k E B L,k E B M,k G I B,k I F B,k B J I,k G G R,k K D K,k D L K,k J Q I,k E O L,k K E G,k K F D,k J O O,k I T F,k E S F]),
  ([N D F M,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L K T,k L O M,k L Q I,k L R E,k B L F,k E D I,k E G F,k E K G,k A A I,k A A K,k D T B,k B T S,k D R M,k E F G,k E J F,k E M E,k D E S,k D F A,k D F B,k B L E,k B B M,k A L B,k B T R,k B E I,k I E Q,k I E R,k F R J,k E A D,k G I J,k E L M,k D J G,k G K J,k G K T,k L G R,k J G I,k K L R,k F O A,k E B D,k I B E,k B J I,k G E I,k G E L,k K D Q,k I O B,k E G B]), ([P J M O,P B D J,P J K Q,P Q R S,P D E L,P E L R,P D F M,P F M O,N F O S,P K R S,P E G J,P A E G,P B D F],[k A A B,k A A J,k A A L,k A A I,k A A K,k F I A,k D R G,k G K S,k J M A,k G O Q,k I M S,k F B M,k I B S]),
  ([N M O S,N A B D,N M O Q,P D F M,P B D F,P Q R S,N D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k B L F,k E G F,k E K G,k D F B,k A A I,k E Q O,k K D R,k D T B,k B L E,k B B M,k K D Q,k E K T,k D D A,k F J A,k E A D,k E G B,k E O O,k A R G,k B G E,k J I S,k I O F,k J I T,k D G A,k B G S,k I M I,k B O L,k E O B,k D I S,k A G A,k J G K,k F J G,k E A S,k E B D,k J F S,k G K I,k L R G,k E I O,k K A T,k G M G,k I M S,k A B M,k I B S,k F B M]), ([N A B D,P Q R S,N M O Q,P B D F,P D F M,N D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k A E T,k L Q E,k L R I,k B L F,k E D I,k E G F,k D E S,k D E T,k D F B,k B T S,k E M E,k A A K,k D T B,k A E S,k F I Q,k B L E,k I R F,k B T R,k B D Q,k F J A,k D T R,k J F S,k L I D,k E A D,k E K O,k J G B,k A S B,k D J A,k E A S,k E B D,k F M F,k J F D,k J I S,k B Q L,k F R F,k B M M,k B Q F,k G K I,k J T Q,k B O L,k E A Q,k E I O,k I R I,k F K D,k F E R,k F E S,k A S I,k K B G,k K D A,k E B S,k I L F,k J F T,k E F T,k D G Q,k K A O,k K B R,k J L D,k F B B])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P B E G],[k A A A,k A A B,k A A G,k A A L,k A A M,k L K T,k L O M,k L Q D,k L Q I,k L R F,k B L F,k A A K,k B T S,k L R J,k B L E,k B T R,k E R L,k E R O,k E R R,k E A D,k E K O,k D R G,k J F S,k J F D,k J L K,k E A S,k J T Q]), ([P B D F,N A M O,P Q R S,P D F M],[k A A G,k A A J,k A A M,k L R K,k A A I,k D K D,k D G D,k D O G,k A A S,k B D D,k E R R,k G Q F,k J L I,k J L S,k D O T,k I K I]),
  ([N F M S,N A M O,N D F J,N E J L,N B D F,P Q R S,P L R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k L R K,k L L M,k D L B,k E K G,k A A I,k D G D,k D O G,k J L M,k J L R,k K E E,k D Q G,k D L F,k J F O,k G K Q,k G Q K]), ([N K M S,P F M S,P D F M,P M O Q,P D E J,N I L Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k L R K,k E K F,k A A I,k E A I,k D G D,k K E D,k G A L,k K E E,k J E G,k E O L,k E K O,k L F R,k K G J,k I J O,k F D O,k D Q F,k G K Q]),
  ([N F M O,P Q R S,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k L I D,k E K E,k E K F,k A A I,k E K J,k A A K,k D K D,k D G D,k D O D,k D O G,k B J G,k D O K,k G K A,k B E A,k J E G,k J F E,k G D J,k J F S,k A I O,k E I M,k B O T,k F G M,k G A L,k B Q E,k L R L,k I J Q,k L F R,k E O O,k A E R,k L R M,k D M M,k L R O,k F Q R,k G A F,k D Q F,k K G J,k G K Q,k E O L,k F D D,k G I Q,k D L F]), ([P E J K,N O S T,P Q R T,P J K O,P D E J,N F O Q,N E F O],[k A A A,k F R A,k J B J,k K F D,k E K T]),
  ([P Q R S,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k L R Q,k B L F,k E G F,k E K F,k E K G,k A A I,k A R O,k D K D,k A E D,k D G D,k D O B,k D O D,k D O G,k A L O,k B F F,k B L E,k B B M,k D D S,k F T B,k D K B,k J E G,k G D J,k F T M,k G I T,k D D R,k E M E,k J G I,k J G J,k E K O,k F T E,k B Q E,k K D K,k E O O,k D R D,k E L I,k E O L,k K D Q,k A I B,k J G L,k B G J,k F D I,k F O O,k F T G,k D L Q,k B G I,k G S R,k A I L,k F A B,k L R R,k D Q F,k G K Q,k F S E,k L G A]), ([N M O Q,P D F J,P D F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k L A T,k L R K,k L R S,k E K F,k B T S,k D O D,k D O G,k E R J,k B T R,k J E G,k J F S,k K D K,k E K O,k F T E,k F S D,k E Q T]),
  ([P D F J,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k L R S,k L R T,k B L F,k E G F,k E K E,k E K F,k A A I,k E K J,k A R O,k D K D,k D O B,k D O D,k D O G,k E Q A,k E R J,k B B M,k F T B,k D K B,k B B R,k J E G,k J J B,k J F E,k G E S,k F R T,k D O M,k E Q S,k K D M,k F O Q,k E L F,k E O I,k J A J,k J F G,k J S A,k D O L,k F S D,k F O R,k E K O,k J R D,k K F I,k F S J]), ([N K M S,P K O Q,P D F M,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k L R K,k L R S,k L S A,k E K M,k B L F,k E G F,k E K E,k A A I,k D K D,k A E D,k D G D,k D O D,k D O F,k D O G,k D O J,k D E Q,k E Q A,k B B M,k F T B,k G D E,k J M R,k D E M,k J J B,k J F E,k E O S,k B G M,k K E B,k E L F,k E O I,k J F G,k K E Q,k K F I,k D L Q,k D O L,k F D O,k A I L,k F O R,k G K Q,k J R D,k D Q F,k F R D]),
  ([P K M S,N I L O,N D F J,N B D F,P M O Q,P I Q R,P E G K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k A E R,k D L D,k E G F,k E K E,k A A I,k E K J,k D K D,k D G D,k D O G,k D M M,k B B M,k B E A,k F Q I,k G D O,k J R S,k A S S,k G A E,k A I O,k K G E,k F Q Q,k E O I,k D Q F,k G I O,k G K Q,k D L F,k F D B]), ([P M O Q,P D F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A T,k L R K,k L R S,k L S A,k E K E,k E K F,k A A I,k A R O,k D G D,k D O B,k D O D,k D O F,k D O G,k D E Q,k E Q A,k E R J,k F T B,k D K B,k A A S,k B B R,k G D E,k D E M,k J J B,k J F E,k G E S,k E O S,k E R Q,k D O M,k L S D,k K E B,k L S B,k E O I,k E K O,k K G E,k F D L,k F O Q,k G K Q,k J A L,k D Q F]),
  ([P D F M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k L R S,k L S A,k L S E,k E K F,k D K D,k A E D,k D G D,k D O B,k D O G,k E R J,k D R G,k B T S,k B B R,k J F S,k K D K,k B T R,k G E S,k F D G,k F T E,k E K O,k D L T,k E Q T,k L F K,k K R M,k A M O,k A I L]), ([N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k L S F,k B L F,k D Q T,k E K F,k A A F,k A A I,k E J F,k E K J,k E M E,k D K D,k D O B,k D O F,k B L E,k E J M,k I E M,k B B R,k B D B,k I E O,k D O M,k B J F,k G E S,k J G M,k J R B,k A T B,k E R J,k A G M,k F G I,k F T M,k G F S,k D Q F,k I J A,k D O S,k I E T,k G S T,k G Q D,k D G T,k G K O]),
  ([N D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k L S F,k L S G,k B L F,k E G F,k E K E,k E K F,k A A I,k E K J,k D K D,k A E D,k D O B,k B B M,k A I L,k B B R,k D L O,k D L Q,k D L R,k G D M,k B J J,k K D M,k I E M,k E L F,k D O M,k J F G,k G E S,k G J D,k E R J]), ([P I Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A T,k L R K,k L S F,k L S G,k L S I,k E K F,k A A I,k E K J,k A A K,k D K D,k D G D,k D O B,k D O D,k D O E,k D O G,k D O J,k I E T,k A L B,k G I A,k A A S,k B B R,k J E G,k B B T,k G D J,k J M R,k D Q F,k G F I,k E R J,k A G M,k D O R,k G E S,k I E L,k D O M,k J Q D,k I E M,k J R S,k G G I,k G G J,k E K A,k D D L,k I O I,k E J J,k E S D,k L S D])
]
private def rs25 : List (List Lit × List Cid) := [
  ([],[k A A G,k A A J,k A A M,k L A T,k L R K,k L S F,k L S G,k L S J,k A A I,k D K D,k D O F,k E Q A,k B D B,k G J D,k G F S,k I G B,k D O S])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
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
  have he9 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p9⟩
  have he10 : EvalCl fn [P E G I] := ⟨P E G I, List.Mem.head _, p10⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.main
