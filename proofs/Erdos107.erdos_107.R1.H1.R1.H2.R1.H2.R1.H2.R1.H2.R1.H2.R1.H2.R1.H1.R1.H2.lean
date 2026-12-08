import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1944 original clauses, 323
learned clauses, 11784 unit-propagation hints, max 103 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [P K M O], [P F J M], [N R S T]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m3F A B D F, .m1F A B D J, .m3F A B D J, .m3T A B D J, .m1T A B E F, .m2F A B E F,
  .m3F A B E F, .m3T A B E F, .m3T A B E G, .m2F A B E J, .m3T A B F G, .m1F A B F J, .m3F A B J M, .m3F A B J O,
  .m2F A D E F, .m1F A D E J, .m2F A D E J, .m3F A D E J, .m1T A D F G, .m1F A D F J, .m3F A D J M, .m3F A D J O,
  .m3T A E F G, .m3T A E G L, .m3T A G I L, .m3F A J K M, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G
]
private def sp1 : List (OrigSpec) := [
  .m3T B D E I, .m1T B D E J, .m3T B D E J, .m1F B D F G, .m1T B D F G, .m1F B D F I, .m2F B D F I, .m3T B D F I,
  .m1F B D F J, .m3F B D F J, .m1F B D I J, .m2F B D J M, .m3F B D J M, .m3F B D J O, .m1F B D J R, .m3F B D J R,
  .m1F B D K M, .m3F B D K O, .m2F B D O R, .m3F B D O R, .m1T B E F G, .m3F B E F G, .m1F B E F J, .m3T B E F L,
  .m1F B E G I, .m2T B E G I, .m1F B E I J, .m1F B E K M, .m3T B F G L, .m1F B F I J, .m1F B F J R, .m2F B F J R
]
private def sp2 : List (OrigSpec) := [
  .m3F B F J R, .m3T B G I L, .m2F B I J R, .m3F B I J R, .m3F B J K M, .m3F B J M O, .m3F B J M R, .m3F B J O Q,
  .m3F B J O R, .m1T D E F G, .m2T D E F G, .m1F D E F I, .m2T D E F I, .m1F D E F J, .m2F D E F M, .m2F D E F O,
  .m1F D E G I, .m3F D E G I, .m1F D E G K, .m3T D E G L, .m3T D E I L, .m2F D E I M, .m2F D E I O, .m1T D E J K,
  .m2F D E J K, .m1F D E J M, .m2F D E J M, .m1F D E J O, .m2F D E J O, .m2F D E J R, .m1F D E K M, .m3F D E K M
]
private def sp3 : List (OrigSpec) := [
  .m3F D E M O, .m2F D F G I, .m3F D F G I, .m2T D F G K, .m2T D F G L, .m3T D F G L, .m2T D F G O, .m3F D F I J,
  .m3T D F I K, .m2T D F I L, .m2F D F I M, .m2T D F J K, .m2T D F J M, .m3T D F J M, .m2F D F J O, .m1F D F J R,
  .m2F D F J R, .m3F D F J R, .m1F D F K M, .m2F D F K M, .m1F D F K O, .m3F D F K O, .m1F D G I J, .m3T D G I O,
  .m2F D G J M, .m2T D I J K, .m1F D I J M, .m2F D I K M, .m3F D I K M, .m1F D I K O, .m2F D I K O, .m2T D J K L
]
private def sp4 : List (OrigSpec) := [
  .m3T D J K L, .m1F D J K M, .m2F D J K M, .m3F D J K M, .m3T D J K M, .m1F D J L M, .m3F D J L M, .m1T D J M O,
  .m2F D J M O, .m3F D J M O, .m3T D J M O, .m2F D J M Q, .m3F D J M Q, .m3F D J M R, .m3T D J M R, .m3F D J O R,
  .m3F D J Q R, .m2F D J R S, .m3F D J R S, .m3F D O Q R, .m2F E F G I, .m3F E F G I, .m2F E F G J, .m2T E F G L,
  .m3T E F G L, .m2T E F G O, .m1T E F I K, .m2T E F I L, .m3T E F I L, .m2T E F I O, .m3T E F I O, .m1F E F J K
]
private def sp5 : List (OrigSpec) := [
  .m2T E F J L, .m2F E F J O, .m3F E F J O, .m3F E F J R, .m2T E F K L, .m1F E F K M, .m1T E F K O, .m3T E F K O,
  .m1T E F L O, .m3T E F L O, .m1F E G I J, .m3T E G I K, .m1F E G I L, .m2T E G I L, .m3T E G I L, .m2T E G I M,
  .m3T E G I M, .m1T E G I O, .m2T E G I O, .m1T E G L O, .m2F E G L O, .m3F E G L O, .m2T E G L Q, .m3T E G L Q,
  .m1F E I J L, .m2T E I L O, .m1T E I L Q, .m1F E I O R, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m3F E J K M
]
private def sp6 : List (OrigSpec) := [
  .m1F E J L M, .m3F E J L M, .m1F E J L O, .m2T E J M O, .m2T E J M Q, .m2T E J O R, .m2T E J R S, .m2F E K L M,
  .m1T E L O Q, .m3F E L O Q, .m3T E L O Q, .m2T E M O Q, .m1F F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K,
  .m1F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M, .m1F F G I O, .m3F F G I O, .m3F F G I T,
  .m3T F G J K, .m2F F G J M, .m2F F G J T, .m1T F G K L, .m1F F G K M, .m2F F G K M, .m3F F G L M, .m1F F G L O
]
private def sp7 : List (OrigSpec) := [
  .m2T F G L Q, .m3F F G L Q, .m3T F G L Q, .m1T F G L R, .m1T F G M O, .m3T F I J O, .m2T F I K L, .m3T F I K L,
  .m1F F I K M, .m2F F I K M, .m3F F I K M, .m1F F I K O, .m1T F I K O, .m3F F I K O, .m1F F I K Q, .m3F F I K Q,
  .m2T F I L O, .m2T F I L Q, .m1T F I M O, .m2F F I M O, .m2F F I M Q, .m3F F I M Q, .m2T F J K L, .m3T F J K L,
  .m1F F J K M, .m3F F J K M, .m1F F J L M, .m3F F J L M, .m1T F J M O, .m2T F J M O, .m3T F J M O, .m3T F J M Q
]
private def sp8 : List (OrigSpec) := [
  .m3T F J M R, .m1T F J O R, .m1F F K L O, .m1T F K M O, .m2T F K M O, .m3T F K M O, .m3F F K M R, .m3T F L M O,
  .m1T F L O Q, .m3T F L O Q, .m3T F L Q R, .m3F F O Q R, .m2T G I J K, .m3T G I J K, .m3F G I J Q, .m2T G I K L,
  .m3T G I K L, .m2F G I K M, .m3F G I K M, .m3F G I K O, .m3T G I K O, .m1F G I L M, .m1F G I L O, .m2T G I L O,
  .m3T G I L O, .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m2T G I L R, .m1T G I M O, .m2T G I M O, .m3T G I M O
]
private def sp9 : List (OrigSpec) := [
  .m1T G I O Q, .m2T G I O Q, .m3T G I O Q, .m2T G I R S, .m3T G I R S, .m2T G J K L, .m3T G J K L, .m2T G J M O,
  .m2F G K L M, .m2F G K L O, .m3F G K L Q, .m1T G K M O, .m3T G K M O, .m3T G K O Q, .m3T G L M O, .m1F G L M Q,
  .m1F G L O Q, .m1T G L O Q, .m2F G L O Q, .m2T G L O Q, .m3F G L O Q, .m3T G L O Q, .m2F G O Q R, .m3F G O Q R,
  .m2T I J K L, .m3T I J K L, .m3T I J K R, .m2T I J L Q, .m1F I J L S, .m2F I J M O, .m2T I J M O, .m2T I J M Q
]
private def sp10 : List (OrigSpec) := [
  .m2T I J O R, .m1F I K L O, .m2F I K L O, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m2F I K M R, .m3F I K M R,
  .m2F I K M T, .m3F I K M T, .m1T I K O Q, .m2T I K O Q, .m3T I K O Q, .m3F I K O R, .m1F I K Q R, .m1F I K Q S,
  .m1T I L M O, .m2F I L M O, .m3T I L M O, .m2F I L O Q, .m3T I L O Q, .m2F I L Q R, .m2F I L Q S, .m2T I L Q S,
  .m3F I L Q S, .m3F I M O Q, .m3T I M O Q, .m3F I M O R, .m3F I M O T, .m2T I M Q S, .m2F I M R T, .m1F I O Q R
]
private def sp11 : List (OrigSpec) := [
  .m2F I O Q R, .m3F I O Q R, .m1T J K L M, .m2T J K M O, .m1F J K M Q, .m2T J K M Q, .m1F J K M R, .m3F J K M R,
  .m2F J K M T, .m3F J K M T, .m2F J K Q R, .m1F J L M Q, .m2F J M O Q, .m3F J M O Q, .m1T J M O R, .m2F J M O R,
  .m3F J M O R, .m3T J M O R, .m1F J M O T, .m2F J M O T, .m3F J M O T, .m1F J M Q R, .m2F J M Q R, .m3F J M Q R,
  .m2F J M Q T, .m3F J M Q T, .m2F J M R S, .m3F J M R S, .m1F J M R T, .m3F J M R T, .m1F J O Q R, .m3F J O Q R
]
private def sp12 : List (OrigSpec) := [
  .m2F J O Q T, .m3F J O Q T, .m2T J O R S, .m3T J O R S, .m2F J O R T, .m2T J Q R T, .m3T J Q R T, .m2F J R S T,
  .m3F J R S T, .m2F K L M Q, .m2F K L O Q, .m2F K L Q R, .m2F K L Q S, .m1T K M O Q, .m2T K M O Q, .m3T K M O Q,
  .m1T K M O R, .m3T K M O R, .m1T K M O S, .m3T K M O T, .m1F K M Q S, .m2T K M Q S, .m3T K M Q T, .m1F K O Q R,
  .m2F K O Q R, .m3F K O Q R, .m3T K O Q R, .m2T K O Q S, .m3T K O Q S, .m2T K Q S T, .m1T L M O Q, .m2F L M O Q
]
private def sp13 : List (OrigSpec) := [
  .m2T L M Q S, .m1F L O Q R, .m2F L O Q R, .m3F L O Q R, .m2T L O Q S, .m3T L O Q S, .m3T L Q R S, .m3T L Q R T,
  .m2T L Q S T, .m3T L Q S T, .m1F M O Q R, .m2F M O Q R, .m3F M O Q R, .m2F M O Q T, .m2F M O R S, .m3F M O R S,
  .m3F M Q R S, .m2F M Q R T, .m2T M Q R T, .m3F M Q R T, .m3F M R S T, .m1F O Q R S, .m1T O Q R S, .m2F O Q R S,
  .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m3F O Q S T, .m3F O R S T, .m1F Q R S T, .m3F Q R S T, .k5 A B D E F
]
private def sp14 : List (OrigSpec) := [
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O, .k5 A B D F G, .k5 A B D F I, .k5 A B D F L,
  .k5 A B D G L, .k5 A B D G O, .k5 A B D I L, .k5 A B D J M, .k5 A B D K L, .k5 A B E F G, .k5 A B E F O, .k5 A B E G L,
  .k5 A B E G O, .k5 A B E I L, .k5 A B E I O, .k5 A B E K L, .k5 A B E L O, .k5 A B F G L, .k5 A B F G O, .k5 A B F K L,
  .k5 A B G I L, .k5 A B G K L, .k5 A B G L O, .k5 A B G L Q, .k5 A B J K L, .k5 A D E F G, .k5 A D E F L, .k5 A D E G L
]
private def sp15 : List (OrigSpec) := [
  .k5 A D E G O, .k5 A D E I L, .k5 A D E L O, .k5 A D F G L, .k5 A D F G O, .k5 A D F I L, .k5 A D F I O, .k5 A D F K L,
  .k5 A D G I L, .k5 A D I K L, .k5 A D J K L, .k5 A D J M O, .k5 A E F G L, .k5 A E F K L, .k5 A E F L O, .k5 A E F L Q,
  .k5 A E F M O, .k5 A E G K L, .k5 A E G L O, .k5 A E G L Q, .k5 A E I L O, .k5 A E J K L, .k5 A E L Q S, .k5 A F G K L,
  .k5 A F G K Q, .k5 A F G L O, .k5 A F G L Q, .k5 A F G O Q, .k5 A F J K L, .k5 A F J M O, .k5 A F J M R, .k5 A F J M T
]
private def sp16 : List (OrigSpec) := [
  .k5 A G I K L, .k5 A G I L O, .k5 A G L O Q, .k5 A I J K L, .k5 B D E F G, .k5 B D E F I, .k5 B D E F K, .k5 B D E F L,
  .k5 B D E F O, .k5 B D E G L, .k5 B D E G O, .k5 B D E I L, .k5 B D E I O, .k5 B D E J L, .k5 B D E J M, .k5 B D E J O,
  .k5 B D E K L, .k5 B D E L O, .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q, .k5 B D E O Q, .k5 B D E O R, .k5 B D E R S,
  .k5 B D F G L, .k5 B D F G O, .k5 B D F I K, .k5 B D F I L, .k5 B D F I O, .k5 B D F K L, .k5 B D F L O, .k5 B D F L Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B D F M O, .k5 B D G I K, .k5 B D G I L, .k5 B D G K L, .k5 B D G L O, .k5 B D G L Q, .k5 B D G L S, .k5 B D G M O,
  .k5 B D G O Q, .k5 B D I K L, .k5 B D I L O, .k5 B D I M O, .k5 B D I O R, .k5 B D J K L, .k5 B D J K Q, .k5 B D J M O,
  .k5 B D J M Q, .k5 B D J R T, .k5 B D L O Q, .k5 B D O Q S, .k5 B E F G L, .k5 B E F G O, .k5 B E F I L, .k5 B E F K L,
  .k5 B E G I L, .k5 B E G K L, .k5 B E G L O, .k5 B E G L Q, .k5 B E G L T, .k5 B E I K L, .k5 B E I L O, .k5 B E I L Q
]
private def sp18 : List (OrigSpec) := [
  .k5 B E I O Q, .k5 B E J K L, .k5 B E J M T, .k5 B F G K L, .k5 B F G K Q, .k5 B F G L O, .k5 B F G L Q, .k5 B F G O Q,
  .k5 B F G R S, .k5 B F I K L, .k5 B F I O Q, .k5 B F J K L, .k5 B F J M O, .k5 B F J M T, .k5 B F K M O, .k5 B F L O Q,
  .k5 B F L O T, .k5 B F L S T, .k5 B G I K L, .k5 B G I L O, .k5 B G I L Q, .k5 B G I M O, .k5 B G I O Q, .k5 B G I R S,
  .k5 B G L O Q, .k5 B I J K L, .k5 B K M O Q, .k5 D E F G L, .k5 D E L O Q, .k5 D F G K L, .k5 D F G K Q, .k5 D F G L O
]
private def sp19 : List (OrigSpec) := [
  .k5 D F G L Q, .k5 D F I J K, .k5 D F I K L, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O Q,
  .k5 D F J K L, .k5 D F J M O, .k5 D F J M Q, .k5 D F J M T, .k5 D F J R S, .k5 D F K M O, .k5 D F K M R, .k5 D F K O Q,
  .k5 D F K Q R, .k5 D F M O Q, .k5 D G I K L, .k5 D G I L Q, .k5 D G I M O, .k5 D G I O Q, .k5 D G K M O, .k5 D G K O Q,
  .k5 D G L O Q, .k5 D I J K L, .k5 D I K M O, .k5 D J K L O, .k5 D J K L Q, .k5 D J K M O, .k5 D J M O Q, .k5 D J Q R S
]
private def sp20 : List (OrigSpec) := [
  .k5 D K M O Q, .k5 D K M Q S, .k5 D K O R S, .k5 D L M O Q, .k5 E F G K L, .k5 E F G K Q, .k5 E F G L O, .k5 E F G L Q,
  .k5 E F G L R, .k5 E F G M O, .k5 E F G O Q, .k5 E F G O R, .k5 E F G Q S, .k5 E F G R S, .k5 E F I J K, .k5 E F I K L,
  .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O Q, .k5 E F I O S, .k5 E F J K L, .k5 E F J M O,
  .k5 E F J M Q, .k5 E F J M R, .k5 E F J M T, .k5 E F K M O, .k5 E F K O Q, .k5 E F K Q S, .k5 E F L M O, .k5 E F L O Q
]
private def sp21 : List (OrigSpec) := [
  .k5 E F L Q S, .k5 E F L R S, .k5 E F O Q S, .k5 E G I K L, .k5 E G I K O, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O,
  .k5 E G I O Q, .k5 E G I O R, .k5 E G I O S, .k5 E G I Q S, .k5 E G I R S, .k5 E G K O Q, .k5 E G K Q R, .k5 E G K Q S,
  .k5 E G K R S, .k5 E G L M O, .k5 E G L O Q, .k5 E G L O S, .k5 E G L O T, .k5 E G L Q R, .k5 E G L Q S, .k5 E G L Q T,
  .k5 E G O Q S, .k5 E G O R S, .k5 E G Q R S, .k5 E G Q S T, .k5 E I J K L, .k5 E I K M O, .k5 E I K O Q, .k5 E I K O R
]
private def sp22 : List (OrigSpec) := [
  .k5 E I K Q S, .k5 E I L O S, .k5 E I L O T, .k5 E I L Q S, .k5 E I O Q S, .k5 E I O R S, .k5 E I Q R S, .k5 E J K L O,
  .k5 E J K L Q, .k5 E J K O Q, .k5 E J K Q S, .k5 E J M R S, .k5 E K M O Q, .k5 E K M Q S, .k5 E K O Q S, .k5 E K O R S,
  .k5 E K Q R S, .k5 E L O Q S, .k5 E L O Q T, .k5 E L O R S, .k5 E L O S T, .k5 E L Q R S, .k5 E L Q R T, .k5 E L Q S T,
  .k5 E O Q S T, .k5 F G K M O, .k5 F G K O Q, .k5 F G K Q S, .k5 F G L M O, .k5 F G L O Q, .k5 F G L O T, .k5 F G L Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 F G L Q S, .k5 F G L R S, .k5 F G O Q S, .k5 F I J K L, .k5 F I K M O, .k5 F I K Q S, .k5 F I L O S, .k5 F I L Q R,
  .k5 F I L Q S, .k5 F I L Q T, .k5 F I M O Q, .k5 F I M Q S, .k5 F I O Q S, .k5 F I Q R S, .k5 F J K O Q, .k5 F J K O R,
  .k5 F J K O S, .k5 F J K Q S, .k5 F J K R S, .k5 F J M O Q, .k5 F J M O R, .k5 F J M O S, .k5 F J M R S, .k5 F J M R T,
  .k5 F J Q R S, .k5 F K M O Q, .k5 F K M O R, .k5 F K M Q S, .k5 F K M Q T, .k5 F K Q R S, .k5 F L M O Q, .k5 F L M O R
]
private def sp24 : List (OrigSpec) := [
  .k5 F L O Q S, .k5 F L O R S, .k5 F L Q R S, .k5 F L Q R T, .k5 F L Q S T, .k5 F O Q S T, .k5 G I J K L, .k5 G I J K Q,
  .k5 G I K M O, .k5 G I K M R, .k5 G I K O Q, .k5 G I K Q S, .k5 G I K R S, .k5 G I K S T, .k5 G I L M O, .k5 G I L O Q,
  .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q S, .k5 G I L Q T, .k5 G I L R S, .k5 G I L S T, .k5 G I M O Q,
  .k5 G I M O R, .k5 G I M O S, .k5 G I M Q S, .k5 G I M R S, .k5 G I O Q R, .k5 G I O Q S, .k5 G I O R S, .k5 G I O S T
]
private def sp25 : List (OrigSpec) := [
  .k5 G I Q R S, .k5 G I Q R T, .k5 G I Q S T, .k5 G K M O Q, .k5 G K M Q S, .k5 G K M R S, .k5 G K O Q S, .k5 G K O R S,
  .k5 G K Q R S, .k5 G K Q R T, .k5 G K Q S T, .k5 G L M O T, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T,
  .k5 G L Q R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G M Q S T, .k5 G O Q S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q,
  .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q
]
private def sp26 : List (OrigSpec) := [
  .k5 I J K O R, .k5 I J K Q S, .k5 I J L M O, .k5 I J L O Q, .k5 I J O R S, .k5 I J Q R S, .k5 I K M O Q, .k5 I K M O R,
  .k5 I K M O S, .k5 I K M O T, .k5 I K M Q S, .k5 I K M R S, .k5 I K M R T, .k5 I K O Q S, .k5 I K O R S, .k5 I K Q R S,
  .k5 I L M O Q, .k5 I L M O T, .k5 I L O Q S, .k5 I L O R S, .k5 I M O Q S, .k5 I M O Q T, .k5 I M O R S, .k5 I M Q S T,
  .k5 I O Q S T, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 L M Q R S
]
private def sp27 : List (OrigSpec) := [
  .k5 L M Q R T, .k5 L M Q S T, .k5 L O Q S T, .k6 A B D F G I, .k6 A B D F I J, .k6 A B D F I O, .k6 A B D F J O, .k6 A B D F J R,
  .k6 A B D F J T, .k6 A B D F K M, .k6 A B D F M O, .k6 A B D G I J, .k6 A B D G K Q, .k6 A B D I J R, .k6 A B D I M O, .k6 A B D I M R,
  .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T, .k6 A B D J O R,
  .k6 A B D J O T, .k6 A B D J Q R, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T, .k6 A B D K M R, .k6 A B D M O Q
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D M O R, .k6 A B D M Q R, .k6 A B D M R S, .k6 A B D O R S, .k6 A B D R S T, .k6 A B E F G I, .k6 A B E F I J, .k6 A B E F J O,
  .k6 A B E F J R, .k6 A B E G I J, .k6 A B E J K M, .k6 A B E J M O, .k6 A B E J M R, .k6 A B E J M T, .k6 A B E J O R, .k6 A B E J R S,
  .k6 A B F G I J, .k6 A B F J O T, .k6 A B F J R T, .k6 A B F R S T, .k6 A B J K M R, .k6 A B J M Q R, .k6 A B J M R T, .k6 A B J O Q R,
  .k6 A B J O R T, .k6 A B J Q R T, .k6 A B J R S T, .k6 A B M O Q R, .k6 A B M R S T, .k6 A B O R S T, .k6 A D E F J R, .k6 A D E G I J
]
private def sp29 : List (OrigSpec) := [
  .k6 A D E J K M, .k6 A D E J M T, .k6 A D E K M R, .k6 A D E K M T, .k6 A D F I J R, .k6 A D F I J T, .k6 A D F J O R, .k6 A D F J R S,
  .k6 A D F J R T, .k6 A D J K M Q, .k6 A D J K M R, .k6 A D J K M T, .k6 A D J K O R, .k6 A D J K Q R, .k6 A D J M O Q, .k6 A D J M O R,
  .k6 A D J M O T, .k6 A D J M Q R, .k6 A D J M Q T, .k6 A D J M R T, .k6 A D J M S T, .k6 A D J O Q R, .k6 A D J O R S, .k6 A D J R S T,
  .k6 A D M R S T, .k6 A D O R S T, .k6 A E F G I J, .k6 A E F G K M, .k6 A E F I J T, .k6 A E F I K M, .k6 A E F J O R, .k6 A E F J O T
]
private def sp30 : List (OrigSpec) := [
  .k6 A E F J R S, .k6 A E F J R T, .k6 A E F J S T, .k6 A E F K M R, .k6 A E F M Q R, .k6 A E F R S T, .k6 A E G I J R, .k6 A E G I J T,
  .k6 A E G I M T, .k6 A E I K M R, .k6 A E J M O T, .k6 A E J Q R T, .k6 A E J R S T, .k6 A F G I J R, .k6 A F G I J T, .k6 A F J R S T,
  .k6 A G I J O R, .k6 A I J R S T, .k6 A J K M R T, .k6 A J K R S T, .k6 A J M O Q R, .k6 A J M O R T, .k6 A J M Q R T, .k6 A J M Q S T,
  .k6 A J M R S T, .k6 A J O Q R T, .k6 A J O Q S T, .k6 A J O R S T, .k6 A K M R S T, .k6 A M O Q R T, .k6 A M O R S T, .k6 B D F G I J
]
private def sp31 : List (OrigSpec) := [
  .k6 B D F J Q R, .k6 B D F J R T, .k6 B D F O Q R, .k6 B D F R S T, .k6 B D G I J R, .k6 B D G I J T, .k6 B D I K M R, .k6 B D I K Q R,
  .k6 B D I M O R, .k6 B D I M O T, .k6 B D I M Q R, .k6 B D J K M R, .k6 B D J K M T, .k6 B D J K O R, .k6 B D J K Q R, .k6 B D J M O Q,
  .k6 B D J M O R, .k6 B D J M O T, .k6 B D J M Q R, .k6 B D J M R S, .k6 B D J M R T, .k6 B D J O R S, .k6 B D J R S T, .k6 B D K M Q R,
  .k6 B D K O R T, .k6 B D O R S T, .k6 B E F G I J, .k6 B E F I J R, .k6 B E F J O R, .k6 B E F J R T, .k6 B E F O Q R, .k6 B E G L Q R
]
private def sp32 : List (OrigSpec) := [
  .k6 B E I J R T, .k6 B E J K M R, .k6 B E J K M T, .k6 B E J M Q R, .k6 B E J R S T, .k6 B F G I J R, .k6 B F J R S T, .k6 B F K M Q R,
  .k6 B F K O Q R, .k6 B G I M O R, .k6 B J K O Q R, .k6 B J M O Q R, .k6 B J M Q R T, .k6 B M O Q R T, .k6 B M O R S T, .k6 D E F G I J,
  .k6 D E F I J O, .k6 D E F I J Q, .k6 D E F I J R, .k6 D E F I J T, .k6 D E F I K M, .k6 D E F I K R, .k6 D E F I L M, .k6 D E F I M O,
  .k6 D E F J O R, .k6 D E F J R T, .k6 D E F J S T, .k6 D E F K M R, .k6 D E F K M T, .k6 D E F K Q R, .k6 D E F L Q S, .k6 D E F M O R
]
private def sp33 : List (OrigSpec) := [
  .k6 D E F M Q R, .k6 D E F R S T, .k6 D E G I J O, .k6 D E G I J Q, .k6 D E G I J R, .k6 D E G I J T, .k6 D E G I K M, .k6 D E G I K R,
  .k6 D E G I M O, .k6 D E G I Q R, .k6 D E G J L M, .k6 D E G J M T, .k6 D E G K M T, .k6 D E G L Q R, .k6 D E G L Q S, .k6 D E G O Q R,
  .k6 D E I J R T, .k6 D E I K M R, .k6 D E I K O R, .k6 D E I K Q R, .k6 D E I L M R, .k6 D E I L O R, .k6 D E I L Q R, .k6 D E I M O R,
  .k6 D E I M O T, .k6 D E I M Q R, .k6 D E I R S T, .k6 D E J K M R, .k6 D E J K M T, .k6 D E J K O R, .k6 D E J K Q R, .k6 D E J M O R
]
private def sp34 : List (OrigSpec) := [
  .k6 D E J M O T, .k6 D E J M Q R, .k6 D E J M R S, .k6 D E J M R T, .k6 D E J O Q R, .k6 D E J R S T, .k6 D E K M R T, .k6 D E K O Q R,
  .k6 D E L O Q R, .k6 D E M O Q R, .k6 D E O Q S T, .k6 D E O R S T, .k6 D F G I J R, .k6 D F G I J T, .k6 D F G I K M, .k6 D F G I K R,
  .k6 D F G I M O, .k6 D F G I M R, .k6 D F G I Q R, .k6 D F G I Q S, .k6 D F G J K M, .k6 D F G K M T, .k6 D F I K M R, .k6 D F I K M T,
  .k6 D F I K O R, .k6 D F I K Q R, .k6 D F I L M R, .k6 D F I L Q R, .k6 D F I M Q R, .k6 D F I M R T, .k6 D F I Q R T, .k6 D F J R S T
]
private def sp35 : List (OrigSpec) := [
  .k6 D F K M Q R, .k6 D F K M R T, .k6 D F K O Q R, .k6 D F K O R T, .k6 D F K O S T, .k6 D F K Q S T, .k6 D F M O Q R, .k6 D F M Q R T,
  .k6 D F O R S T, .k6 D G L Q R T, .k6 D I K M Q R, .k6 D I K O Q R, .k6 D I L M Q R, .k6 D I L O Q R, .k6 D I M O Q R, .k6 D J K M Q R,
  .k6 D J K M R S, .k6 D J K M R T, .k6 D J K O Q R, .k6 D J K O R T, .k6 D J K Q R T, .k6 D J K Q S T, .k6 D J K R S T, .k6 D J M O Q R,
  .k6 D J M O R S, .k6 D J M O R T, .k6 D J M O S T, .k6 D J M Q R T, .k6 D J M Q S T, .k6 D J M R S T, .k6 D J O Q S T, .k6 D J O R S T
]
private def sp36 : List (OrigSpec) := [
  .k6 D K L O Q R, .k6 D M O Q R T, .k6 D M O R S T, .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J T,
  .k6 E F G I K M, .k6 E F G I L O, .k6 E F G I L Q, .k6 E F G I M O, .k6 E F G J M R, .k6 E F G J M T, .k6 E F G K M R, .k6 E F G K M T,
  .k6 E F G L Q R, .k6 E F G L Q S, .k6 E F I J M T, .k6 E F I K M R, .k6 E F K O Q R, .k6 E G I O Q R, .k6 E G L O Q R, .k6 E I L O Q R,
  .k6 E J K O Q R, .k6 E J K Q S T, .k6 E J M O Q R, .k6 E K L O Q R, .k6 E M O Q R T, .k6 F G I J M O, .k6 F G I J M R, .k6 F G I J M T
]
private def sp37 : List (OrigSpec) := [
  .k6 F G I J O R, .k6 F G I J R T, .k6 F G I J S T, .k6 F G I K M R, .k6 F G I K M T, .k6 F G I K Q R, .k6 F G I L Q R, .k6 F G I L Q S,
  .k6 F G I M Q R, .k6 F G I M R T, .k6 F G I O Q R, .k6 F G I Q R T, .k6 F G J R S T, .k6 F G K O R T, .k6 F G L O Q R, .k6 F G M O Q R,
  .k6 F G O Q R T, .k6 F I K M Q R, .k6 F I K O Q R, .k6 F I K O S T, .k6 F I K R S T, .k6 F I L M Q R, .k6 F I L O Q R, .k6 F I L Q R T,
  .k6 F I M R S T, .k6 F I O R S T, .k6 F K L O Q R, .k6 F L O Q R T, .k6 G L O Q R T, .k6 I M O Q R T, .k6 I M O R S T, .k6 J K M Q S T
]
private def sp38 : List (OrigSpec) := [
  .k6 J K M R S T, .k6 J K O Q R T, .k6 J K O Q S T, .k6 J K O R S T, .k6 J M O Q R T, .k6 J M O Q S T, .k6 J M O R S T, .k6 J M Q R S T,
  .k6 K L O Q R T, .k6 K L O Q S T, .k6 K L O R S T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G, .j44 A I B F E G, .j44 A I D E B F,
  .j44 A I D E F G, .j44 A I D F B E, .j44 A I D F B G, .j44 A I D F E G, .j44 A J B D E F, .j44 A J B D G I, .j35 A J B D F I, .j35 A J B E F I,
  .j35 A J B E G I, .j35 A J D B E F, .j35 A J D B E I, .j35 A J D B F I, .j35 A J D B G I, .j35 A J D F G I, .j35 A J E F G I, .j35 A K J B D F
]
private def sp39 : List (OrigSpec) := [
  .j35 A K J B D I, .j35 A K J E F I, .j35 A K J E G I, .j44 A L J K B D, .j44 A L J K D E, .j35 A M J B D F, .j35 A M J B D I, .j35 A M J B D K,
  .j35 A M J B E I, .j35 A M J B F K, .j35 A M J D E K, .j35 A M J D F I, .j35 A M J D F K, .j35 A M J D F L, .j35 A M J E F I, .j35 A M J E F K,
  .j35 A M J E G I, .j35 A M J F G L, .j35 A M J F I K, .j35 A M K B D J, .j44 A O F I B D, .j35 A O B B D J, .j35 A O B E F J, .j35 A O B G I J,
  .j35 A O D B E J, .j35 A O D B F J, .j35 A O D G I M, .j35 A O J B D F, .j35 A O J B D I, .j35 A O J D I M, .j35 A O J F I M, .j35 A O M B D J
]
private def sp40 : List (OrigSpec) := [
  .j35 A O M D J K, .j44 A Q F I E G, .j44 B I D E F G, .j44 B I D F E G, .j44 B J D E E F, .j44 B J D E G I, .j35 B J D D G I, .j35 B J D E F I,
  .j35 B J D E G I, .j35 B J D F G I, .j35 B J G D F I, .j35 B K J D F I, .j35 B K J D G I, .j35 B K J F G I, .j44 B L D K E F, .j44 B L J K D F,
  .j44 B L J K D G, .j44 B L J K D I, .j44 B L J K F G, .j44 B M D E G I, .j44 B M D F G I, .j44 B M D I F K, .j44 B M D J F K, .j44 B M E J F K,
  .j44 B M E J G K, .j44 B M F J D J, .j35 B M D E F L, .j35 B M D E I K, .j35 B M J D F I, .j35 B M J D F K, .j35 B M J D I K, .j35 B M J D J K
]
private def sp41 : List (OrigSpec) := [
  .j35 B M J E F I, .j35 B M J E G I, .j35 B M J E G K, .j35 B M J E I K, .j35 B M J F G K, .j35 B M J F G L, .j35 B M J F I K, .j35 B M J G J L,
  .j44 B O D F E I, .j44 B O D F G I, .j44 B O D K E G, .j44 B O D K E I, .j44 B O D K G L, .j44 B O F I E G, .j44 B O F K E I, .j44 B O J M E F,
  .j35 B O D E F J, .j35 B O J D F I, .j35 B O J D I M, .j35 B O J D J M, .j35 B O M D I K, .j35 B O M D J K, .j35 B O M D J L, .j44 B Q D I F L,
  .j35 B Q J E G I, .j35 B R D E F J, .j35 B R D E I J, .j35 B R D E I K, .j35 B R D E M O, .j35 B R D G K M, .j35 B R D G L Q, .j35 B R D J M Q
]
private def sp42 : List (OrigSpec) := [
  .j35 B R J D G K, .j35 B R J D I M, .j35 B R J D I O, .j35 B R J D K M, .j35 B R J D K O, .j35 B R J D M O, .j35 B R J F G K, .j35 B R M D I O,
  .j35 B R O D I K, .j35 B R O D J M, .j35 B R O E F J, .j35 B R O E F M, .j35 D J E F G I, .j35 D J F E G I, .j35 D K F E G I, .j35 D K J E F I,
  .j35 D K J E G I, .j35 D K J F G I, .j44 D L F K E I, .j44 D L I K E F, .j44 D L I K E J, .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I,
  .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I, .j35 D L J E G I, .j44 D M F I E K, .j44 D M F J E K, .j44 D M F J G K, .j44 D M F J J K
]
private def sp43 : List (OrigSpec) := [
  .j35 D M F E G I, .j35 D M F E G K, .j35 D M F E I K, .j35 D M J E F I, .j35 D M J E F K, .j35 D M J E F L, .j35 D M J E G I, .j35 D M J E G K,
  .j35 D M J E G L, .j35 D M J E I J, .j35 D M J E I K, .j35 D M J E J K, .j35 D M J E J L, .j35 D M J F G I, .j35 D M J F G K, .j35 D M J F G L,
  .j35 D M J F I K, .j35 D M J F K L, .j35 D M J G I K, .j35 D M J G K L, .j44 D O F G E L, .j44 D O F I E G, .j44 D O F I E L, .j44 D O F K E I,
  .j44 D O F K E L, .j44 D O F K G L, .j44 D O F M E G, .j44 D O F M E I, .j44 D O F M E K, .j44 D O F M E L, .j44 D O F M G I, .j44 D O F M G K
]
private def sp44 : List (OrigSpec) := [
  .j44 D O F M G L, .j44 D O G I E L, .j44 D O I K E G, .j44 D O I K E L, .j44 D O I K G L, .j44 D O I M E K, .j44 D O I M E L, .j44 D O I M F G,
  .j44 D O I M F L, .j44 D O I M G L, .j44 D O J K E L, .j44 D O J K F G, .j44 D O J M E F, .j44 D O J M E G, .j44 D O J M E I, .j44 D O J M E J,
  .j44 D O J M E K, .j44 D O J M E L, .j44 D O J M F G, .j44 D O J M F I, .j44 D O J M F K, .j44 D O J M F L, .j44 D O J M G I, .j44 D O J M G J,
  .j44 D O J M G K, .j44 D O J M G L, .j44 D O J M I J, .j44 D O K M E I, .j44 D O K M E L, .j44 D O K M F G, .j44 D O K M F L, .j35 D O J E F I
]
private def sp45 : List (OrigSpec) := [
  .j35 D O J E F J, .j35 D O J E F M, .j35 D O J E G I, .j35 D O J E I M, .j35 D O J F G I, .j35 D O J F G K, .j35 D O J F I K, .j35 D O J F I M,
  .j35 D O M E F J, .j35 D O M E G I, .j35 D O M E G L, .j35 D O M E I L, .j35 D O M E J K, .j35 D O M F G K, .j35 D O M F I K, .j44 D Q F G E O,
  .j44 D Q F I E L, .j44 D Q F K G L, .j44 D Q F L E O, .j44 D Q F M I L, .j44 D Q F O G K, .j44 D Q F O G L, .j44 D Q G I E O, .j44 D Q G L E O,
  .j44 D Q I K E L, .j44 D Q I K E O, .j44 D Q I L E O, .j44 D Q I M E K, .j44 D Q I M E L, .j44 D Q I M K O, .j44 D Q I O E L, .j44 D Q I O G K
]
private def sp46 : List (OrigSpec) := [
  .j44 D Q J M E J, .j44 D Q J M E L, .j44 D Q J M F G, .j44 D Q J M F K, .j44 D Q J M F L, .j44 D Q J M G K, .j44 D Q J M G L, .j44 D Q J M I J,
  .j44 D Q J O F K, .j44 D Q J O G K, .j44 D Q K O E L, .j44 D Q K O F L, .j44 D Q M O E L, .j35 D Q J E F I, .j35 D Q J E G I, .j35 D Q J F G I,
  .j35 D Q J F G L, .j35 D Q J F M O, .j35 D Q O E G I, .j44 D R F M G O, .j44 D R F M L O, .j44 D R F M O Q, .j44 D R F O E K, .j44 D R F O G K,
  .j44 D R J M G O, .j44 D R J O E J, .j44 D R J O F G, .j44 D R J O F L, .j44 D R J O G L, .j35 D R J E F I, .j35 D R J E F J, .j35 D R J E F K
]
private def sp47 : List (OrigSpec) := [
  .j35 D R J E F M, .j35 D R J E F O, .j35 D R J E I M, .j35 D R J E I O, .j35 D R J E K M, .j35 D R J E L Q, .j35 D R J E M O, .j35 D R J E M Q,
  .j35 D R J E O Q, .j35 D R J F G I, .j35 D R J F G K, .j35 D R J F G M, .j35 D R J F G O, .j35 D R J F G Q, .j35 D R J F I M, .j35 D R J F I Q,
  .j35 D R J F K M, .j35 D R J F K O, .j35 D R J F K Q, .j35 D R J F L M, .j35 D R J F L O, .j35 D R J F L Q, .j35 D R J F M O, .j35 D R J F M Q,
  .j35 D R J F O Q, .j35 D R J G I J, .j35 D R J G I O, .j35 D R J G K M, .j35 D R J G K O, .j35 D R J G K Q, .j35 D R J G L M, .j35 D R J G L Q
]
private def sp48 : List (OrigSpec) := [
  .j35 D R J I K M, .j35 D R J I K O, .j35 D R J I K Q, .j35 D R J I L M, .j35 D R J I M Q, .j35 D R J I O Q, .j35 D R J J K M, .j35 D R J J K O,
  .j35 D R J K O Q, .j35 D R J M O Q, .j35 D R M E I O, .j35 D R M E J K, .j35 D R M E O Q, .j35 D R M F I O, .j35 D R O E F J, .j35 D R O E I M,
  .j35 D R O E J K, .j35 D R O E J M, .j35 D R O F M Q, .j35 D R O J M Q, .j44 D S J R E J, .j44 D S J R I Q, .j35 D S J I M Q, .j35 D S R E K M,
  .j35 D S R F I M, .j35 D S R F I Q, .j35 D S R F K Q, .j35 D S R F M Q, .j35 D S R J K M, .j35 D S R J M O, .j35 D S R J M Q, .j35 E K J F G I
]
private def sp49 : List (OrigSpec) := [
  .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K G I, .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F G L, .j44 E O F I G L, .j44 E O F I I L,
  .j44 E O F K G I, .j44 E O F K G L, .j44 E O F K I L, .j44 E O F M G L, .j44 E O F M I L, .j44 E O I K F L, .j44 E O I K G L, .j44 E O I M F L,
  .j44 E O I M G L, .j44 E O J K F G, .j44 E O J K F L, .j44 E O J M F G, .j44 E O J M F L, .j44 E O J M G L, .j44 E O J M I L, .j44 E O K M G L,
  .j35 E O J F G I, .j35 E O J F G L, .j35 E O M F G K, .j44 E Q F K G L, .j44 E Q F K G O, .j44 E Q F M G L, .j44 E Q F O G L, .j44 E Q F O I L
]
private def sp50 : List (OrigSpec) := [
  .j44 E Q I K F L, .j44 E Q I K F O, .j44 E Q I K G L, .j44 E Q I L F O, .j44 E Q I M F K, .j44 E Q I M F L, .j44 E Q I O F L, .j44 E Q J K G L,
  .j44 E Q J M F L, .j44 E Q J M G L, .j44 E Q J O F L, .j44 E Q J O G L, .j44 E Q J O I K, .j44 E Q J O I L, .j44 E Q K M F L, .j44 E Q K M F O,
  .j44 E Q K M G L, .j44 E Q K O G L, .j44 E Q K O I L, .j44 E Q L O G L, .j44 E Q M O F L, .j44 E Q M O G L, .j35 E Q J F G I, .j35 E Q O F G K,
  .j35 E Q O F G L, .j44 E R J O I K, .j35 E R J F G K, .j35 E R J F O Q, .j35 E R J G L Q, .j35 E R J G O Q, .j35 E R J I K M, .j35 E R J I L O
]
private def sp51 : List (OrigSpec) := [
  .j35 E R J M O Q, .j35 E R O F I K, .j44 E S J R F L, .j44 E S K R G L, .j44 E S O R F L, .j44 F L J K G I, .j35 F M J G I J, .j35 F M J G I K,
  .j35 F M J G I L, .j35 F M J G J L, .j35 F M J G K L, .j44 F O I K G L, .j44 F O I M G K, .j44 F O I M G L, .j44 F O J K G L, .j44 F O J M G I,
  .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I J, .j44 F O J M I K, .j44 F O J M I L, .j44 F O J M J K, .j44 F O J M K L, .j44 F O K M G I,
  .j44 F O K M G L, .j44 F O K M I L, .j35 F O J G I K, .j35 F O J G I L, .j44 F Q I K G L, .j44 F Q I L G I, .j44 F Q I L G O, .j44 F Q I M G K
]
private def sp52 : List (OrigSpec) := [
  .j44 F Q I M G L, .j44 F Q I M K L, .j44 F Q I O G K, .j44 F Q I O G L, .j44 F Q J K G L, .j44 F Q J K I O, .j44 F Q J M G I, .j44 F Q J M G K,
  .j44 F Q J M G L, .j44 F Q J M G O, .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q J M K L, .j44 F Q J O G K, .j44 F Q J O G L,
  .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q K M G L, .j44 F Q K M G O, .j44 F Q K M I O, .j44 F Q K O G L, .j44 F Q M O G L, .j35 F Q J G I K,
  .j35 F Q K I L O, .j44 F R I K L O, .j44 F R I M L O, .j44 F R I M L Q, .j44 F R I O G K, .j44 F R I O L Q, .j44 F R J M G I, .j44 F R J M I J
]
private def sp53 : List (OrigSpec) := [
  .j44 F R J M I K, .j44 F R J M I L, .j44 F R J M I O, .j44 F R J M I Q, .j44 F R J M L O, .j44 F R J M L Q, .j44 F R J O G K, .j44 F R J O I K,
  .j44 F R K M L O, .j44 F R K M L Q, .j44 F R K O L Q, .j35 F R I G K M, .j35 F R I K O Q, .j35 F R J G I J, .j35 F R J G I K, .j35 F R J G I M,
  .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G K M, .j35 F R J G K O, .j35 F R J G K Q, .j35 F R J G L M, .j35 F R J G L O, .j35 F R J G L Q,
  .j35 F R J G O Q, .j35 F R J I K M, .j35 F R J I K O, .j35 F R J I K Q, .j35 F R J I L M, .j35 F R J I L O, .j35 F R J I L Q, .j35 F R J I M O
]
private def sp54 : List (OrigSpec) := [
  .j35 F R J I M Q, .j35 F R J I O Q, .j35 F R J J K O, .j35 F R J K M Q, .j35 F R J K O Q, .j35 F R J L O Q, .j35 F R J M O Q, .j44 F S J M G I,
  .j44 F S J M L Q, .j44 F S J R G L, .j44 F S J R G Q, .j44 F S J R I K, .j44 F S J R I L, .j44 F S J R L Q, .j44 F S J R O Q, .j44 F S K Q I O,
  .j44 F S K R L Q, .j44 F S M Q I L, .j44 F S M R I L, .j44 F S M R L Q, .j44 F S O Q I L, .j44 F S O R I L, .j35 F S J I L Q, .j35 F S J L O Q,
  .j35 F S R G I M, .j35 F S R G L M, .j35 F S R I K O, .j35 F S R I L Q, .j35 F S R I M O, .j44 F T J M G L, .j44 F T J M L O, .j44 F T J R K Q
]
private def sp55 : List (OrigSpec) := [
  .j35 F T J G I J, .j35 F T J G K M, .j35 F T J G Q R, .j35 F T J I K M, .j35 F T J I M O, .j35 F T J I M R, .j35 F T J I Q R, .j35 F T J K M R,
  .j35 F T J K Q S, .j35 F T J K R S, .j35 F T J M O R, .j35 F T J M Q R, .j35 F T J M Q S, .j35 F T J M R S, .j35 F T J O Q S, .j35 F T J O R S,
  .j44 G O I K K L, .j44 G O I M K L, .j44 G O J M K L, .j44 G Q I M K L, .j44 G Q I M L O, .j44 G Q I O K L, .j44 G R I K L Q, .j44 G R I K O Q,
  .j44 G R I L L Q, .j44 G R I M L O, .j44 G R I M L Q, .j44 G R I M O Q, .j44 G R I O L Q, .j44 G R J K L Q, .j44 G R J M L Q, .j44 G R J M O Q
]
private def sp56 : List (OrigSpec) := [
  .j44 G R K M L Q, .j44 G R K M O Q, .j44 G R K O O Q, .j44 G R L O O Q, .j35 G R I L O Q, .j35 G R J M O Q, .j44 G S I L L Q, .j44 G S I R K L,
  .j44 G S K O L Q, .j44 G S K R L Q, .j44 G S K R O Q, .j44 G T J M L O, .j44 G T K M Q S, .j44 G T M R Q S, .j35 G T I L Q R, .j35 G T J L Q R,
  .j44 I Q J M K M, .j44 I Q J M K O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K O Q, .j44 I R J M K O, .j44 I R J M K Q, .j44 I R J M L O,
  .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O K Q, .j44 I R J O M Q, .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M O Q, .j44 I R K O L Q
]
private def sp57 : List (OrigSpec) := [
  .j44 I R M O L Q, .j35 I R J K M Q, .j35 I R J K O Q, .j35 I R J L O Q, .j35 I R J M O Q, .j35 I R K L O Q, .j44 I S J M O Q, .j44 I S J R K M,
  .j44 I S J R K O, .j44 I S J R K Q, .j44 I S J R L Q, .j44 I S J R M O, .j44 I S J R M Q, .j44 I S J R O Q, .j44 I S K M L Q, .j44 I S K M O Q,
  .j44 I S K Q L O, .j44 I S K R L Q, .j44 I S K R O Q, .j44 I S M Q L O, .j44 I S M R L Q, .j44 I S M R O Q, .j44 I S O Q K O, .j44 I S O R L Q,
  .j35 I S J K O Q, .j44 I T J M Q R, .j44 I T J M Q S, .j44 I T J M R S, .j44 I T J O Q R, .j44 I T J R K M, .j44 I T J R K R, .j44 I T J R L Q
]
private def sp58 : List (OrigSpec) := [
  .j44 I T J R L S, .j44 I T J R M O, .j44 I T K M O R, .j44 I T K M Q R, .j44 I T M Q O S, .j44 I T M R Q S, .j44 I T M S O Q, .j35 I T J K M R,
  .j35 I T J K O R, .j35 I T J K O S, .j35 I T J K Q R, .j35 I T J K Q S, .j35 I T J K R S, .j35 I T J L Q R, .j35 I T J L R S, .j35 I T J M O R,
  .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O Q R, .j35 I T J O Q S, .j35 I T J O R S, .j35 J R M K O Q, .j35 J R Q M O Q,
  .j35 J S R K M Q, .j35 J S R K O Q, .j35 J S R M O Q, .j44 J T Q R R S, .j35 J T M K R S, .j35 J T M M Q R, .j35 J T M O R S, .j35 J T M Q R S
]
private def sp59 : List (OrigSpec) := [
  .j35 J T O M Q R, .j35 J T O M Q S, .j35 J T O M R S, .j35 J T R K M Q, .j35 J T R K M R, .j35 J T R K M S, .j35 J T R K Q S, .j35 J T R K R S,
  .j35 J T R L Q S, .j35 J T R M O Q, .j35 J T R M O S, .j35 J T R M Q S, .j35 J T R M R S, .j35 J T R O Q S, .j44 K Q M O L O, .j44 K R M O L O,
  .j44 K R M O L Q, .j44 K R M O O Q, .j35 K R M L O Q, .j35 K R Q L O Q, .j44 K S M O L Q, .j44 K S M Q L O, .j44 K S M R L Q, .j44 K S M R O Q,
  .j44 K S O R L Q, .j35 K S M L O Q, .j35 K S R L O Q, .j44 K T M O L Q, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q L O
]
private def sp60 : List (OrigSpec) := [
  .j44 K T M Q O S, .j44 K T M R L O, .j44 K T M R Q S, .j44 K T M R R S, .j44 K T M S L O, .j44 K T O Q L S, .j44 K T O R Q S, .j44 K T O S L Q,
  .j44 K T Q R L S, .j44 K T Q S L O, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q R, .j35 K T M O Q S, .j35 K T M O R S,
  .j35 K T R L Q S, .j44 L S M R O Q, .j44 L T M Q O S, .j44 L T M R Q S, .j44 M T Q R R S, .j35 M T R O Q R, .j35 M T R O Q S, .j35 M T R O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))) (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56))) (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P I J T,P K M T,N F I L,N K M R,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k E F J,k B F F,k D S S,k E B B,k B A F,k B F E,k F L D,k I S O,k D J E,k D A T,k F B S,k D L M,k D L Q,k J D K,k F I D,k F M T,k D D I,k D M S,k E J E,k F E A,k B Q O]), ([N G L Q,N A D J,N D M O,P I L O,N B D J,N F I L,N E J K,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D A A,k D Q J,k D S S,k E B B,k A A I,k D A L,k A B Q,k F S K,k I J B,k A A E,k A D A,k D A G,k E E O,k B T A,k I D O,k J D E,k B S K,k D L Q,k A G I,k G B D,k G O I,k B R K,k D F M,k F S G]),
  ([P K M T,P J M T,N J M O,N J K Q,N J M Q,N D M O,P I L O,N B D J,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D E L,k E B D,k A A I,k E F G,k D M D,k I J M,k I J T,k I L B,k F M M,k B A F,k E O I,k J D F,k F S K,k B D Q,k D I B,k D O E,k D A I,k G B A,k G B E,k F F J,k D F Q,k J M F,k I G D,k I K T,k B R M,k E L K,k F S F,k I E S,k D E T]), ([N B D J,N J M O,N A M O,P Q R T,N D M O,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D E M,k B F F,k D E K,k D S S,k E B B,k E F B,k E F D,k A A I,k E F G,k D G J,k D T T,k I J M,k F K K,k B F E,k G B F,k I J B,k F R E,k A A E,k B A F,k A E E,k B O I,k J D F,k I J A,k B K D,k B D R,k J A A,k E B M,k E D O,k D F S,k I J T,k J F F,k I L D,k D D I,k E E E,k F J T,k J M G,k J F S,k J L G,k J L K,k I J D,k E E O,k D T L,k E B G,k I K T,k G A O,k G O L,k B S A,k D G F,k F S I]),
  ([N A B D,P I K O,N B M O,P E L Q,N I K Q,P A E F,P E F I],[k A A J,k F R J,k B Q S,k G E T,k G Q E]), ([N E F G,P J M T,N F G L,P B D J,N J M O,N B M O,P Q R T,N K M T,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A M E,k B T J,k B F F,k D S S,k E B B,k E F D,k A R Q,k A A I,k I J M,k A M D,k B F E,k J L G,k B M F,k A A E,k D B F,k B B M,k D S A,k D K T,k I J O,k B E K,k D O K,k J A R,k E E E,k B D O,k D L G,k E D O,k J F S,k I J D,k A O I,k E B G,k F E A,k I J S,k J G G,k D I R,k D L M,k J M J,k E I T,k E K B,k D D E,k G L R]),
  ([P J M T,N K M T,P B D J,N F G L,N B M O,P Q R T,N J M O,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J M K,k E B B,k E F B,k E F D,k A A I,k D T S,k F B M,k J L G,k F R E,k A A E,k F M J,k B Q M,k D B D,k E A R,k D B S,k E K B,k B B F,k A I G,k I E T]), ([N J M T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E B B,k E F B,k A A F,k A A I,k I J B,k F R E,k A A E,k J F F,k B M L,k E D O,k E I M,k I L B,k J I K]),
  ([N J M O,N F G L,N K M T,P B D J,P Q R T,N D J M,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J M M,k D K L,k G L O,k B F F,k E B B,k E F D,k A R O,k A A I,k I J M,k B F E,k J L G,k B Q F,k F B K,k J L K,k D S M,k D T D,k B Q E,k J M L,k I G Q,k I G R,k J L M,k D B F,k D B I,k E D L,k J F R,k G J G,k I J D,k D Q L,k D M S,k J G E,k F E A]), ([N E F G,N M O Q,P Q R T,N D J M,N D J Q,P A B D,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A M E,k B F F,k D S S,k E B B,k A R Q,k A A I,k B L M,k E A F,k E D S,k E G B,k A M D,k B F E,k A A E,k B A E,k I J D,k D B F,k B B M,k E I J,k D J E,k D M S,k D K T,k F E A,k G J B,k G R L,k G J L,k J G O,k E D D,k E D O,k D D E,k E I T,k E J E,k E J F,k D I R,k D J B,k I T B,k I S T,k A T L,k J K J,k D J O]),
  ([N F G L,N K M T,P B D J,P Q R T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J M M,k A A T,k E F L,k B F F,k E B B,k E F B,k E F D,k A R Q,k A A F,k A D Q,k A D R,k A A I,k E K B,k B I R,k B F E,k J L G,k A B I,k F R E,k A A E,k G J J,k B B M,k B M L,k E A R,k A Q J,k E I M,k D B O,k B O S,k J M O,k B K E,k F Q T,k E K G,k D K O,k E D S,k D K M,k J M Q,k A I L,k E R I,k F B M,k F K T,k F L D,k A I G,k I I B,k D B D,k J G O,k I D S,k I D T,k E D O,k I G A,k E D D,k D F S,k J F J,k G A R,k E K E,k G M S]), ([P D E G,N D J O,P A B D,P Q R T,P G L Q,P F G L,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A S Q,k B F F,k D S S,k E B B,k E F B,k A A F,k A A I,k E F G,k I L E,k B F E,k A R J,k E F R,k F R E,k A A E,k A K S,k B A F,k I J F,k B F A,k B M L,k B T G,k G I F,k D J E,k D M B,k B E A,k I J Q,k E I M,k A A S,k A G F,k F Q T,k B K D,k E S B,k G M O,k E D S,k E G B,k B K B,k I L M,k G J D,k I J D,k E M F,k E S F,k B T Q,k D F F,k D M S,k E R D,k F T O,k G F E,k J G O,k E D D,k E D O,k I K O,k G A L,k G O D,k G A S,k E J E,k I S R,k I T B,k D Q G,k G A Q]),
  ([N K M T,P B D J,P Q R T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M M,k J M R,k E F L,k E F B,k E F D,k A A F,k A D R,k A A I,k E K B,k B A F,k J L G,k F R E,k A A E,k G J I,k B A D,k D J E,k B M L,k E E O,k I D O,k B A B,k E I M,k B F A,k I L E,k D A T,k I J Q,k J I O,k F Q T,k E K E,k D K O,k I M B,k J M S,k G M Q,k D B F,k I F K,k F J D,k I T I,k A J R,k E J E,k D D K]), ([P G L Q,P E G L,N D J O,N F M Q,P D E F,N M O Q,P F G L],[k I F K,k I M B,k G M Q]),
  ([P L Q R,N K M R,P K M T,P Q R T,N K O R,P J M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k E F J,k E F D,k B A F,k J J O,k I J A,k F R B,k J K E,k E B S,k F Q D,k J G K,k J M E]), ([N M O Q,P D E F,N D J O,P F G L,P A B D,P Q R T,N D J M,P K M T,N E K L],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D K L,k A A F,k D B O,k A A I,k B L M,k D K O,k D R J,k E A F,k E D S,k E I G,k E A L,k A A E,k B L L,k B M B,k E M S,k G I K,k F D J,k B Q E,k B A G,k E I J,k B O Q,k D M J,k B A B,k F G B,k A S I,k I S Q,k E J E,k D D K,k A J R,k F I S,k F J D,k J O B,k E E O,k J M S,k J O A,k B S M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N B D F,P O Q S,N D J R,N I M O,P D E F,P L Q R,P K M T,P Q R T,N D J M,N J M O,P I Q R,N D F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D K L,k D D L,k D D M,k D S S,k A A I,k E F G,k F Q I,k J M A,k B A F,k I J A,k E B M,k I J T,k D D I,k F I L,k G L S,k A T Q,k J G K,k F B S,k J M E,k D L R,k D L T,k F Q O,k F I K,k J F A]), ([P F G L,N D J R,P A B D,P Q R T,P K M T,N D J M,N D J O,N E K L,N D J K,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D K I,k D S S,k E B B,k I D O,k A A I,k D K K,k D A T,k F R E,k A A E,k B A F,k G I A,k J O D,k D J E,k I J A,k D M M,k F Q K,k F Q T,k E B M,k A S M,k G M A,k I J M,k I J Q,k I J T,k F O O,k B F A,k E E J,k B D O,k E E O,k E D O,k J O E,k E I T,k E J E,k D I T,k I S O,k J G K]),
  ([N E F G,P L Q R,P Q R T,N F G L,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k D L D,k E B B,k A R Q,k E F G,k J B L,k J B M,k J A E,k B A F,k A S D,k B I A,k D J E,k A S G,k F O I,k E J E,k B D G,k D D E,k J G K,k F G K]), ([P L Q R,N F G L,P A B D,P Q R T,N E J Q,N E J K,N D J M,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A K,k J O G,k B F F,k D R D,k D R E,k E B B,k A A I,k I D M,k I I B,k B F E,k J J O,k F A G,k F L D,k B Q F,k F R E,k D J R,k A D J,k J G K,k B Q E,k D S K,k E J I,k D D E,k B D G,k J G M,k G J K,k D E A,k E D D,k G M F,k F Q T]),
  ([N J M O,N I O Q,P A B D,N F G L,N D J M,N D J K,P F L O,P K M T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D K L,k G M A,k B F F,k D S S,k E B B,k A A I,k D J F,k I J M,k A I T,k B F E,k F M J,k F Q I,k B D R,k D O E,k D B S,k D K E,k B D Q,k A I G,k I E T,k I F A,k D B D,k D B F,k F B M,k G G O,k D L G,k E B E,k G L R,k D D E,k E I T,k E J E,k D I R,k I S S]), ([N I J T,N D J O,P F L Q,P K M T,P Q R T,N D J M,N D J Q,P A B D,N F G L,P D E J,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B F F,k B T G,k D K I,k E B B,k G I E,k A R Q,k A A F,k A A I,k B L S,k B F E,k A B R,k A Q J,k F R E,k J G S,k A A E,k B B M,k D B O,k B B F,k B M L,k J O J,k E I M,k E R G,k F Q T,k J G O,k D R J,k E D S,k J M Q,k E M S,k F B M,k F L M,k I D S,k B S L,k D A D,k E D D,k I G A,k F R O,k F F E]),
  ([P B D J,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A T,k J M M,k J M T,k B F F,k E B B,k A A F,k A D Q,k A D R,k A A I,k E F G,k E K B,k B L S,k E F R,k A B I,k B Q F,k A A E,k B A F,k E J O,k F A R,k B J S,k G J J,k B Q E,k D J E,k B K O,k E K E,k A Q J,k B K T,k E K G,k D B O,k E K J,k D K M,k J O F,k E R I,k J O I,k E A R,k J O K,k F G K,k I S O,k D D E,k E J E]), ([N G K M,N B D J,P Q R T],[k A A A,k A A B,k A A J,k A A K,k D E K,k A A I,k E D S,k E F G,k E S K,k F K Q,k F Q T,k J M A,k J M I,k F J Q,k E E A]),
  ([N J M O,N K O R,P Q R T,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k E F O,k B F F,k E B B,k A A I,k D T S,k E A A,k I K A,k B F E,k G B F,k E S K,k F K Q,k I J A,k J M I,k B B M,k B O L,k D F S,k E E D,k I J O]), ([N F G L,N B D J,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J O M,k B F F,k D E K,k E B B,k E F B,k A R Q,k A A F,k A A I,k E F G,k B F E,k G B F,k B Q F,k F R E,k A A E,k A K S,k B A F,k G I M,k B B M,k D G B,k B Q E,k B M L,k D M B,k A E F,k D F S,k E I M,k D D E,k F K I,k F I A,k G G J,k I L B,k I L D,k J L K,k E D O,k E E E,k D T L,k J F S,k J K J,k F J S,k F G L,k J O O,k D M S,k E O O,k F F O,k G B E,k I D T,k I G F,k D E T,k B R M,k F S F]),
  ([N B D J,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J O M,k J O Q,k D E K,k E F A,k E F B,k E F D,k A A F,k A A I,k E F G,k B E E,k B Q F,k F R E,k A A E,k A K S,k B A F,k A S L,k B Q E,k B M L,k A J I,k A S K,k E I M,k B O S,k F K I,k B O Q,k I L E,k F I Q,k E E O,k J J O,k F K F,k D T S,k I J Q,k J O O,k E S K,k F K Q,k E E J,k F J S,k J M I,k D T L,k J K D]), ([N G L O,P Q R T],[k A A A,k A A B,k A A J,k A A K,k A A M,k J O R,k E F B,k E F D,k A A I,k E F G,k J O L,k F R E,k A A E,k B Q O,k B F A,k D O R,k E E O,k G I B,k J L G,k E T J]),
  ([N K M T,N J M O,P Q R T],[k A A A,k A A B,k A A J,k A A L,k A A M,k J M M,k J O R,k J O S,k B F F,k E F D,k A A I,k D T S,k J M T,k I J Q,k J L G,k B Q F,k F Q J,k J L K,k A A E,k F B K,k B Q S,k B Q E,k E F S,k D S A,k J M L,k G F B,k G R G,k A K M,k F A E,k B R J]), ([P E L Q,N J M O,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M M,k J O R,k J O S,k J O T,k B F F,k E B B,k A A I,k E F G,k D T S,k D T T,k I J M,k J O L,k I J Q,k B F E,k F M M,k F Q J,k A A E,k E T J,k F B K,k J M A,k B O I,k B D B,k B Q M,k B Q O,k B Q S,k A R G,k B T G,k B B M,k F B M,k G L G,k G L Q,k B T J,k D K T,k F Q Q,k E O Q,k E O S,k I L B,k I L D,k J D F,k E D O,k E E E,k D O E,k I M S,k J D B,k G G O,k G O O,k E B E,k E B G,k F I D,k J M J,k D L M]),
  ([N J M O,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M M,k J O R,k J O S,k J O T,k J Q A,k D S S,k E B B,k A A I,k E F G,k D M D,k D T S,k I J M,k J O L,k I J Q,k D B R,k A R J,k F Q J,k A A E,k E T J,k F Q K,k J M A,k B Q M,k B Q O,k B Q Q,k A R O,k A M B,k D S A,k B T G,k F B M,k G I D,k F E I,k D L D,k A Q G,k F J F,k J A L,k D R B,k B R E,k E O S,k F O I,k G L Q,k B D G,k D R Q,k J G K,k E T A,k J M E,k D J T,k D K A,k F Q O,k F O F,k J F A]), ([P K M T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J O R,k J O S,k J Q B,k B F F,k D S S,k E B B,k A A F,k A A I,k B L S,k J O L,k B I S,k B F E,k A R J,k E F R,k B Q F,k F Q J,k F Q T,k A A E,k B Q M,k B Q O,k B Q R,k B Q S,k F Q Q,k I J F,k B O K,k B Q E,k B M L,k D R J,k E D S,k E G B,k F B M,k B E A,k B O Q,k E I M,k F E J,k B G F,k F M T,k D K T,k F G B,k B T Q,k D O K,k B G E,k D M S,k F O K,k E R D,k E R E,k F R K,k J O B,k J G O,k E D D,k D S A,k E T F,k G Q J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N D J M,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J O R,k J O S,k J Q B,k J Q D,k B F F,k D S S,k E B B,k E F D,k A A F,k A A I,k E F G,k J O L,k B F E,k A R J,k J L G,k E F R,k F Q J,k F Q T,k A A E,k B A F,k B Q M,k B Q O,k B Q S,k B A I,k I J F,k B M L,k E A F,k E D S,k E G B,k D S A,k D M B,k F B M,k B A B,k B E A,k E I M,k G I T,k G J D,k I J D,k G Q Q,k D K T,k B T K,k B T Q,k D M S,k B K D,k F B J,k J I O,k E R D,k F R K,k F S E,k G J B,k B K B,k E Q M,k J G O,k G D L,k E D D,k E M F,k G Q J,k G Q E,k G E R,k J G G,k A G D,k D O L,k I L L]), ([P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J O R,k J Q B,k J Q E,k B F F,k D S S,k E B B,k A A F,k A A I,k J O L,k E T M,k E T Q,k A R J,k E F R,k A A E,k B Q M,k B L M,k J K J,k I J F,k F B M,k E I J,k E E E,k B E A,k E T R,k D K T,k I L D]),
  ([N A B O,N J O R,P I K R,P A E F,P B J O],[k A A A,k A A B,k A A K,k A A L,k A B M,k B F F,k D S S,k E F G,k B F E,k F S D,k B A F,k D L M,k D M B,k I O D,k G A B]), ([P J M O,P B D J,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k A L F,k E J R,k E T M,k E T O,k E T Q,k G E S,k B F F,k D S S,k E B B,k E F D,k A A F,k B Q L,k B Q M,k B Q O,k B Q S,k B L M,k E G B,k E I I,k J K L,k B F E,k A R J,k J J O,k E F R,k F B M,k E I J,k I J D,k F A A,k D S A,k E E O,k I J F,k E T R,k D M S,k E B J,k B E A,k I L E,k F D R,k D K T,k B T J,k I L D,k J Q G,k E E E,k E M K,k J D G,k G G F,k G Q E,k I M O,k G G E,k D L M,k F R J]),
  ([P K O Q,N M R T,N G I K,N K M R,P B D I,P K Q R,P D E L,P E L O,N M R S,N I J R],[k A A J,k J K D,k A A I,k F G E,k J D R,k E I R,k G K S,k J K R,k E T D,k E B I]), ([N K O Q,P A E F,P B D J,P D J M,N A B D,N I J R,P E L Q,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k A E J,k J Q I,k E B G,k B B J,k B F F,k D S S,k E B B,k A A I,k B L K,k B Q L,k A E I,k D T S,k I J S,k B E B,k B F E,k E Q G,k I J B,k E I K,k B E A,k D L M,k E T R,k D K T,k F S D,k I J O,k I L D,k A B L,k E E B,k E E E,k E M I,k J M J,k J D B,k A G B,k E M B,k E M G,k J M B,k J E F,k E E G]),
  ([N G I K,N M R T,N I K R],[k A A K,k A A M,k E B J,k E B E,k J K S,k B G D]), ([N M R T,N I K R,P D E G,P E G I,P B D J],[k A A A,k A A K,k A A M,k J Q L,k E F G,k B O T,k F E B,k G G O,k E G I,k E T I]),
  ([P I O R,P D J K,P D I O,N A B D,P A E F,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D S S,k E B B,k A A I,k E F G,k D M F,k E A B,k I M R,k I J B,k F R T,k J D F,k G D M,k D L T,k F R J,k F S D,k G G D,k A B L,k E M J]), ([P D J K,P D I O,P M O R,N G I O,P B D J,N A B D,P A E F,N J M R],[k A A A,k A A K,k A A L,k A A M,k J Q O,k E F G,k E D L,k B A F,k E T J,k F B L,k J L M,k G F A,k D T M]),
  ([N J M R,P L Q R,P D E G,N J M O,N E F G,P B D J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k E B B,k E F B,k A A I,k E F G,k D T T,k E A B,k I J M,k I J B,k B A F,k F Q O,k J D E,k J D F,k I J A,k J J R,k B D R,k E B M,k B D G,k J D D,k D L D,k I J Q,k D O R,k E E L,k G I B,k F B L,k E T J,k G F A,k J L M,k D T M]), ([P D J K,N M R T,N E L Q,N M R S,P B D J,P K Q R],[k A A A,k A A B,k A A K,k E T L,k E F D,k E F G,k E F Q,k E T I,k J K B,k J K R,k D S D]),
  ([N K M R,N M R T,N M R S,N G I K,P K Q R,N G K O,N A B D,P E G I,P M O Q,N E G L,N E L Q],[k A A A,k A A B,k A A J,k E B B,k E F B,k E F D,k B Q O,k B Q S,k A A I,k J K B,k F D T,k J J R,k D A B,k D S D,k A D F,k J M B,k F R K,k D R Q,k E E B,k J Q J]), ([N L O Q,N I K O,P K M R,P I K M,N A B D,P E G I,N E G L,N M R T,N E L Q,N J R S,N G I Q,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k D O R,k E B B,k B Q M,k B Q O,k B Q S,k D T S,k I J Q,k F B M,k F D T,k D L D,k B D G,k J E G,k D A B,k D S D,k A D F,k J M B,k F R K,k D R Q,k E T B,k G K S]),
  ([P L O Q,N M R T,P K M R,N A B D,P D J M,P B D J,P E G I,N D J K,N K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q I,k A K T,k B T G,k D K I,k D K J,k E B B,k A A F,k B Q M,k B Q O,k B Q Q,k B Q S,k B Q T,k A A I,k B L Q,k G D F,k I J M,k J K F,k F B M,k F D T,k G G O,k G I B,k G I D,k F G E,k B O I,k J D S,k E B E,k D O Q,k A O S,k E O Q,k B D D,k D Q R,k D Q E,k B T R,k D L B,k J K T,k I L F,k F S E,k G I F,k I L E,k E O T,k E L T,k B R A,k D Q B,k G B R,k G B M,k I R E,k B S B,k G O R,k D S E,k J L I,k J L S,k J F K,k I Q A,k E L R]), ([N E L Q,P E G I,N A B D,P D J M,P B D J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J Q I,k B F F,k D Q J,k E B B,k E F E,k A A F,k B Q M,k B Q O,k A A I,k D S B,k D T S,k D T T,k A O G,k I J B,k E F R,k F B M,k F D T,k B L I,k B O I,k F E G,k J Q R,k E T R,k B E A,k A L K,k E T S,k E T T,k I L B,k D K T,k F A B,k J Q M,k J Q S,k I J O,k F E D,k G I B,k E B E,k J Q T,k J E D,k J R B,k D O R,k J R A,k I J Q,k J B Q,k J E E,k D L D,k E E B,k J B E,k J M B,k D S D])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P K M R,N M R T,P B D J,P D J M,N D J K,N A B D,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q I,k J R D,k B F F,k B T G,k E B B,k B Q M,k B Q O,k B Q S,k A A I,k B L Q,k E A D,k I J M,k B F E,k I J B,k F B M,k F D T,k G G O,k G I B,k B O I,k A L K,k E B E,k E O Q,k E Q D,k J E D,k J R B,k A R G,k D O R,k G L G,k I J Q,k B T J,k J Q K,k J B Q,k J I F,k G K S,k E D K,k E T B,k I L J,k F R J,k G K B,k D L M,k F I B]), ([N M R T,N D J K,P B D J,P D J M,N A B D,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J Q F,k J Q I,k J R D,k J R E,k A K O,k B F F,k B T G,k D K I,k E B B,k B Q M,k B Q O,k B Q S,k A A I,k E A D,k B O T,k B Q L,k D T T,k B F E,k J K Q,k F B M,k F D T,k G G O,k G I B,k G I I,k J J R,k A L K,k B O I,k D O T,k B B M,k A R G,k E Q D,k E O Q,k I J Q,k D K T,k G L G,k B T J,k I L D,k J Q K,k E E E,k J I F,k J Q J,k E I R,k F R J,k J K R,k D L M,k E B I,k I L G]),
  ([N D J K,P E G I,P D J M,N A B D,P B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J Q F,k J Q I,k J R D,k J R F,k B T G,k E B B,k B Q M,k B Q O,k B Q S,k B Q T,k A A I,k B O R,k E T T,k A D B,k F B M,k F D T,k G G O,k G I B,k E O R,k E A B,k J Q R,k E Q E,k D Q A,k I B J,k I L E,k A R E,k B T J,k G L G,k J Q K,k J I B]), ([P J K O,P D J K,N G K O,P B D J,P M O R],[k A A M,k E T K,k G F A,k E E D,k F B L]),
  ([N J M R,P D J K,P B D J,N A B D,N J M Q,P E L Q,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J Q F,k E B B,k B Q M,k B Q O,k B Q S,k A A I,k D T T,k I J M,k B Q L,k I J B,k F B M,k J D F,k J Q R,k G Q L,k E E O,k J Q Q,k I L E,k B T J]), ([P E G I,N A B D,P B D J,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J Q I,k J R D,k J R G,k B F F,k D Q J,k E B B,k E F B,k A A F,k B Q M,k B Q O,k A A I,k E F G,k B Q L,k D T T,k A O G,k E F R,k F B M,k B A F,k E T I,k B O I,k F E G,k J J R,k E T R,k B E A,k J R J,k D K T,k E T S,k E T T,k I J O,k I L D,k J R I,k E E E,k D T L,k E T L,k J K D,k D T Q,k E I R,k J K R]),
  ([P J K O,P D E L,N G I O,P G I K,P B D G,N L O Q,P K O Q,N J R S],[k A A J,k J I F,k A A I,k D R Q,k F B G,k G K Q,k G B J]), ([N A B D,P B D J,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q I,k J R K,k B F F,k D K F,k E B B,k B Q S,k A A I,k E F G,k D J F,k D T S,k D T T,k I J M,k A L T,k B F E,k A K G,k I J B,k B A F,k B O I,k D O E,k D L M,k D M S,k F J L,k I J A,k E T R,k J D F,k I J D,k D O D,k A O L,k D O A,k I L G,k A L K,k J D L,k J B R,k B G I,k A J M,k F A B,k E T I,k D O R,k B T G,k G G Q,k I J Q,k B R A,k A J A,k E S S,k A I T,k I S E,k B R E,k J R L,k G L G,k D R Q,k D R R,k J E B,k J G B,k E O T]),
  ([P K M T,N J M T],[k A A A,k A A K,k B J E,k E F G,k B J F]), ([P K O Q,N D J K,N G O Q,P A B D,N E J K,N J M O,N J M R,N J M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J R O,k D K I,k D S S,k E B B,k A A I,k D K K,k E A B,k I J M,k I J B,k B M F,k J I B,k B A F,k F Q O,k J D F,k J L M,k I J A,k J J R,k E D L,k E B M,k I M R,k J D D,k D J D,k E A Q,k E E L,k E I T,k I E R,k I J L,k D B D,k D D E,k F B M,k G L I,k D L G]),
  ([N E F G,P D F G,P B D J,P A B D,N J M T,N K O R,N J M O,N G R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k D L K,k E F O,k B F F,k D T T,k I K A,k B F E,k I J A,k B B M,k D K T,k I J O,k E E D,k E S L,k J I L,k G A M,k G S G]), ([P O R S,P I K O,N D M O,P E F L,N J M R,N G I O,N G R S,P D F G,P G L R,P J Q R,P B D J,P A B D,N J M T,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D S S,k E B B,k A I R,k A D R,k E S L,k J I L,k J I M,k I M M,k A I Q,k G A M,k B K L,k B F O,k E J I,k G S F,k G S J,k A R A,k D E A,k D D B,k J A J,k A I J,k E A R,k I G G]),
  ([P I K O,N F G L,N J M R,N J M O,N D M O,N G R S,P J Q R,P B D J,P A B D,N J M T,N D M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J R O,k B F F,k D S S,k E B B,k E F D,k E F E,k A R O,k A R Q,k A A I,k D T T,k I J M,k I J S,k J I M,k B F E,k I J B,k J L J,k B B M,k D I R,k J D A,k J D F,k D S Q,k E I T,k D D E,k J R R,k F B M,k D B D,k J R S,k E D L,k E E D,k J K E,k G O K,k D T E,k D F S,k J D E,k G A R,k E A R,k I B G,k I G B]), ([N F G L,N K O Q,N J M R,N J M O,N D M O,N G R S,P J Q R,P B D J,P A B D,N J M T,N D M R],[k A A A,k A A G,k A A J,k A A L,k J R T,k E F M,k A D R,k I J M,k B G J,k E B G,k E J Q,k G O J,k B G I,k I D M,k D O E,k A M E,k G G O,k A M D,k D B F]),
  ([P B D J,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k A E J,k J Q I,k J R M,k D S S,k E B B,k E F B,k E F E,k A D R,k A A I,k E F G,k B Q L,k D T S,k D T T,k E J S,k E J T,k E K A,k E K B,k F T S,k I J B,k B A F,k E J O,k E K M,k B A M,k I L B,k E A B,k I R D,k J R O,k J D F,k J F I,k I J A,k G I E,k E A E,k E K R,k E S J,k J L J,k B D Q,k B D S,k A Q J,k J J R,k E D A,k D B O,k E B M,k I M Q,k A I E,k J D D,k J R Q,k J S A,k I D O,k I J Q,k I L E,k D A T,k E E L,k E E O,k G I A,k E S L,k J I L,k I O A,k J D E,k D M Q,k G A M,k D I T,k G S I,k E I T,k D D M]), ([P F G L,N J M O,N J M R,P D E J,N K M T,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E F L,k D E K,k E B B,k E F B,k E F E,k A A I,k D T T,k E A B,k I J Q,k B A F,k I J B,k J L J,k B O I,k F J O,k I J A,k B K D,k J J R,k E D A,k I L E,k E B M,k I M Q,k J D D,k E E L,k E S L,k F K R,k J L M,k D T M,k G A O,k G O J,k J M F])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P O R S,N F G L,N B E G,N J M O,P A B F,P D E J,P D J K,P K Q R,N K M T],[k A A A,k A A B,k A A G,k A A L,k A A M,k E F L,k B F F,k D S S,k E B B,k A R O,k D G J,k D M D,k D T T,k J L M,k A K S,k B F E,k E L O,k E S L,k F K R,k B M D,k E F O,k J S B,k D G A,k G A O,k G O J,k A E E,k F S I,k D D E,k D D I,k D G F,k G O L,k E B G,k I D M,k A G G,k D E T,k G O G,k F S F,k B R M]), ([N J M O,P F G O,P D J M,N J M R,N K M T,N I R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J Q F,k J S B,k E F L,k D S S,k E B B,k E F F,k A A I,k B A L,k D T T,k E A B,k I J M,k I M L,k B Q L,k D E K,k G B F,k I J B,k B A K,k B O I,k B D T,k D I D,k D O J,k J B D,k J D F,k A S T,k B K D,k B D S,k G B A,k G B E,k D F S,k A S F,k D G E,k J S D,k I J O,k I L D,k A S S,k B S A,k D G B,k E E E,k J A L,k J S E,k B B G,k E D L,k E E D,k I M R,k D G G,k D L T,k F S I,k G B D,k A D B,k E O J,k D E T,k E Q E,k F B M,k I E Q,k D B D,k E M O,k I G B,k F R M,k I B G]),
  ([N J M R,N J M T,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J R O,k J S B,k B F F,k D S S,k E B B,k E F D,k E F F,k A A I,k E F G,k E A B,k I M L,k B Q L,k B F E,k G B F,k I J B,k B A F,k J L T,k J D F,k J F I,k B K D,k D I D,k J B D,k I L B,k G B A,k D F S,k B D Q,k D G D,k J S F,k B J K,k B J O,k B J T,k E D S,k E G B,k J J O,k J K L,k I J D,k E E O,k D T R,k E B J,k I L E,k I M O,k B S A,k D G F,k D L M,k F S I,k G B D,k A D B,k A B F,k D E T,k E Q E,k I D T,k I B I,k E L I,k D F Q]), ([P E F G,P A B F,P I K R,P D J O,P J M R,P D E J,P J M O,P F G K,P G K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A I I,k I D T,k B F F,k D S S,k A M A,k F F M,k I B Q,k B F E,k E I I,k E Q F,k F G I,k A D D,k I I Q,k F S I,k D G F]),
  ([N F G L,P I K R,P J M O,P D J M,P J M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A L F,k J Q I,k B F F,k D S S,k E B B,k A R Q,k A A I,k E F G,k A J J,k B F E,k G B F,k F K D,k B A F,k A J K,k B B M,k B S A,k E D S,k E G B,k D M B,k A E F,k D F S,k I J D,k D D E,k D M S,k G G J,k G B E,k J S I,k A M E,k D E T,k A M D,k G B D,k B R M,k D L M,k E L D,k F S F,k I O D,k E O M,k E Q B,k E I I]), ([N M O R,N E F G,N J M T,P D J M,P M Q R,P D E J,N J O Q,P E G L,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k J Q F,k J S B,k B F F,k E B B,k E F D,k E G D,k E I I,k D M G,k B Q L,k B F E,k J J O,k I J D,k E E O,k D A O,k I G I,k I L E,k I L M,k F S A,k F F Q,k I B S,k D F R,k E K S,k E Q F,k G E O,k G A E,k B R K]),
  ([N B E F,P D E I,N M O T,N G I K,P K Q R,N G L Q,N J R S,N A D J,N E F G,N F I L],[k A A A,k A A B,k A A J,k A A K,k B R K,k D F B,k B F F,k D Q J,k D S S,k E F D,k D A T,k E B E,k B F E,k F S G,k J K I,k F B R,k F B T,k D F K,k D T F,k F E S,k J E G,k D T A,k E E R,k J K K]), ([N E F G,P J M O,P D J M,N J M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k A L F,k J Q I,k B J R,k B J T,k J S G,k B F F,k D S S,k E B B,k E F D,k A A F,k D A T,k A A I,k D A M,k D J I,k D M G,k B Q L,k A L E,k E G F,k J K L,k B K J,k F K K,k B F E,k A R J,k G B F,k J K I,k E F R,k E G Q,k F K D,k A G K,k I J D,k B L E,k I J F,k I J E,k B L M,k E I G,k D A O,k D M S,k E B J,k B E A,k E B T,k E I J,k B K Q,k F S A,k G B E,k J S J,k D F S,k I S K,k D F J,k J S K,k B J M,k E K O,k E O M,k F D E,k A D A,k I L L,k I L M,k I L Q,k E E E,k E E O,k B T A,k A G I,k F F B,k J S L,k F S F,k G B D,k B R Q,k D L M,k G D I,k F I B,k F I F,k J K B,k D Q O,k E E R,k J K K]),
  ([P J M O,N J M T,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k B J T,k J S G,k J S M,k B F F,k E B B,k E F D,k A A F,k A A I,k B Q L,k E G F,k J K L,k B F E,k E E I,k F K D,k F L E,k B L M,k D G R,k E B J,k E I J,k G B A,k J S J,k I E A,k F F M,k F F Q,k J J O,k I L E,k E E O]), ([P F G L,P D E J,P K O R,N M R T,P E F G,N J M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k E F B,k I D O,k A A I,k E F G,k I J Q,k B O T,k F F K,k F F I,k E F M,k J J R,k J K D,k E E J]),
  ([P D E J,P E F G,P J M R,N J M O,N J M T,N B F G,N M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J L,k B K K,k D S S,k E B B,k E F B,k A A I,k E F G,k I J M,k J I L,k A R J,k E Q G,k F B M,k F L B,k B A F,k F L J,k D B D,k I T R,k D F S,k I J O,k E E D,k B M E,k J S Q,k A F J,k B S A,k D G A,k A B B,k B D D,k J B I,k J D S,k D G O,k I E T,k E L J,k D F Q,k F F I,k F F K,k F F L,k D T L,k D T Q,k J K D,k J K R,k E I R]), ([N D E J,N J M O,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D Q J,k E B B,k D B K,k A A I,k E F G,k G B A,k G G J,k A Q E,k B A F,k D D E,k I J A,k I J Q,k A F Q,k D G S,k D I E,k F M D]),
  ([N B E F,N E I L,P L Q S,N J R S,N A D J,N E F G,N F I L],[k A A A,k A A B,k A A J,k B R K,k D F B,k D Q J,k D S S,k D A T,k F S G,k F B R,k D F M,k J E G]), ([N L O Q,N G L O,N J R S,N B D J,N E F G,N M R S,N M R T,N J M O,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B F A,k E E J,k B F F,k D E K,k D Q J,k D S S,k E F D,k D A T,k E F G,k D G J,k D M D,k D T S,k D T T,k B F E,k B A F,k A E E,k J M B,k J M D,k I J A,k E E R,k E E L,k E B M,k J K B,k I J T,k E O G,k D D I,k A G I,k F F A,k J S T,k F S F,k G B D,k B R Q,k D L M,k D L Q,k F I B,k J E G,k J E L,k G F G,k I D J,k E K T]),
  ([P L Q S,P F G O,N O Q S,P D J M,N D R S,N K M T,N K M Q],[k A A A,k A A B,k A A L,k B M T,k E F B,k E F D,k J K A,k J L I,k I D L,k E E T,k I L F]), ([N Q S T,P F G O,P D J M,N D R S,N O Q S,N L M Q],[k A A L,k E E T,k E I Q,k I L F,k I D L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N J M Q,P I L Q,N E F I,P L O Q],[k A A A,k A A B,k A A G,k A A L,k E B B,k I L I,k I J B,k D L O,k J B R]), ([P I J R,P B E F,P D J M,N J M T,P A B D,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J S B,k J R O,k J S G,k J S O,k B F G,k D A S,k D S S,k E B B,k E F B,k E F D,k A A I,k E F G,k D G K,k D M G,k D E K,k B K K,k F K K,k B J Q,k J I J,k E R Q,k F A I,k F A G,k F G J,k I O K,k B A F,k A E E,k B O I,k J T A,k G F F,k I J A,k D D F,k F J M,k B L G,k J K G,k E K T,k B L F,k F J R,k J T B,k J T D,k D T O,k E B S,k J T E,k B K F,k F K J,k J K O,k J K A,k E E M]),
  ([P B E F,N G L O,P D J M,P A B D,N J M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J S B,k J R O,k J S G,k J S O,k J T F,k D S S,k E B B,k E F B,k E F D,k A A I,k E F G,k D M G,k D E K,k B K J,k B K K,k F K K,k B J Q,k G B D,k F A G,k A K R,k B A F,k B J B,k B L E,k B O I,k I J A,k F K B,k J T A,k F J M,k F K O,k J D S,k J J R,k J K G,k D L O,k D O A,k E B R,k E K L,k E O G,k G B E,k I S L,k J K M,k G B L,k F S F,k B K F,k A O F,k B R O,k I L I,k A M F,k E B S,k I L F,k J L I,k E E T]), ([N G L O,N J M T,P D J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J R O,k J S B,k J S G,k J S O,k J T G,k D Q J,k E B B,k E F B,k E F D,k A A I,k E F G,k D A M,k D E K,k B K J,k B K K,k F K K,k B J L,k B J Q,k I J M,k A D J,k F M L,k G B F,k I K B,k B A F,k B J B,k B L E,k J I L,k B O I,k J S S,k D F D,k I J A,k F K B,k E E L,k F J M,k J S R,k B M R,k B R K,k D A T,k D F A,k J T A,k J J R,k J K G,k E O G,k F D I,k E D K,k A D A,k F S G,k E A J,k I L S,k I L T,k B K F,k E E T,k B T B,k J B R,k J L I,k A G I,k D F L,k E B S,k F F B]),
  ([P Q S T,N M R T,P K Q R,P B E F,N E G L,N B D J,N G I Q,N J M T],[k A A A,k A A B,k A A G,k A A K,k A A L,k D E K,k E B B,k E F G,k D G K,k D M G,k I J B,k A F B,k J F G,k D O I,k G B E,k B R M,k E L G,k F S F,k E O G,k E O K,k J K R,k D R G]), ([N J M T,P A B D,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J S B,k J S G,k J S O,k J T I,k B F F,k E B B,k A A I,k E F G,k D G K,k D M G,k D E K,k B K J,k B K K,k F K K,k B J L,k I J M,k I J Q,k B F E,k G B F,k A E E,k B L E,k J I L,k B D B,k B D D,k D D E,k J S S,k E D L,k B B M,k F G J,k J S R,k B I O,k D F S,k J D S,k A M E,k D E T,k F G R,k I J O,k A M D,k A F B,k E E D,k B M E,k J T J,k E I R,k J E K,k D O E,k G B E,k B R M,k E L G,k F S F,k E O G,k E O J,k J K D,k D R F]),
  ([N M R T,N J M Q,P F I K,P D J M,N Q S T,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G J,k E F B,k E F D,k A A I,k E A D,k B O T,k J K S,k I J D,k J J R,k J K B,k E B J,k E I R,k E E R,k J K D,k I L E,k E B G,k J S J,k I J S]), ([P J M O,N I K R,P A D J,P D J M],[k A A G,k A A K,k A A L,k A A M,k E O L,k E O O,k E G B,k J K L,k I J D,k E B J]),
  ([P A B E,P B E F,N Q S T,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k A B E,k J S B,k B F F,k D S S,k E B B,k E F E,k E L A,k A A Q,k A A I,k E F G,k A J J,k B Q L,k D E K,k B F E,k E L B,k I J B,k D A T,k J T K,k B A F,k A J K,k D L M,k D G I,k D M B,k I J A,k A E F,k A G K,k A R K,k A F B,k F S F,k E L K,k A D B,k E O F,k E O G,k E O I,k E I J,k J L J,k E O Q,k E D A,k I L D,k J T L,k E E E,k E O S,k D R I,k I M O,k I M Q,k J D F,k E Q E,k J T M,k D D I,k D L T,k I J M,k J S D,k I B K,k D O E,k E D L,k E L F,k J S E]), ([P A D J,N J M O,N E F I,N A B E,P D E J,P D J M,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J S B,k B F F,k E B B,k E F B,k A A I,k E F G,k D T T,k I J M,k D E K,k B F E,k I J B,k B A F,k B O I,k E O G,k E O I,k D L M,k I J A,k E O Q,k J J R,k J T L,k E B M,k E O S,k I J T,k J D F,k J S D,k A M J,k D O E,k A M D,k G B E,k B R M]),
  ([N K M R,N J M Q,N Q S T,P D J M,P E G L,N E F I,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J Q F,k J S B,k D L L,k E F J,k B F F,k E B B,k E F B,k A A I,k D G J,k B Q L,k I J R,k B A F,k B F E,k I J B,k J J R,k A E E,k B F L,k I J A,k D L M,k D L R,k E B M,k J T L,k I J T,k A M J,k D D I,k D L Q,k A M D,k F I K,k I L E,k E E O,k E E R,k J D E,k J E T,k F K K]), ([N L O Q,P L Q S,N A B E,P A B D,P L Q R,P K M R,N E F I,P D E J,N J M O,N B D J,N E F G,N G L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k B F F,k D E K,k E F G,k D A K,k E A A,k B F E,k B A F,k B J D,k F F I,k F J O,k F J Q,k I B B,k D L M,k I J A,k F K B,k D A A,k B O L,k J T A,k E B M,k E E L,k A L R,k E R J,k E R M,k I J T,k A L Q,k I I M,k I Q F,k D L Q,k E K T,k B R Q,k D Q K,k J E Q,k G F I]),
  ([P L O Q,N J M Q,P E G O,N Q S T,P B E F,N B D K,N K R S],[k A A A,k A A B,k A A J,k A A L,k E F B,k A A I,k J K G,k E B A,k E E T,k F A L,k I L F,k A M F]), ([N J M Q,P E G L,N J M O,N Q S T,P A B D,P E G O,P B E F,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J S B,k J T O,k D S S,k E B B,k E F G,k D M D,k B Q L,k D E K,k G B D,k F A G,k A K R,k B A F,k G A T,k J T R,k I J A,k B J D,k E K L,k F K B,k J T T,k E B M,k I J T,k A M J,k A M D,k I J Q,k I L E,k E E O,k E E R,k J T S]),
  ([N B E G,N J M O,P A B D,N Q S T,P B E F,P D J M],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A F A,k J S B,k J T O,k D S S,k E F B,k E F D,k A A I,k E F G,k D G J,k D M D,k D T T,k E A A,k D E K,k A B G,k B R M,k B R O,k G B D,k A F B,k G A T,k B O I,k K A A,k F J M,k B K D,k F A S,k E I L,k B J B,k F K K,k I F A,k I D L,k F K B,k B O L,k B S G,k E K T,k E E L,k G F F,k G F M,k B M R,k G E M,k G F L,k A M F,k E E R,k I Q E,k J K B,k E E T,k J T S,k J K G]), ([N J M O,P B E F,P D J M,P A B D,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J S B,k J T O,k K A B,k B F F,k D S S,k E B B,k A A I,k E F G,k D A K,k D M D,k D T T,k I J M,k D E K,k B F E,k G B D,k G B E,k B A F,k G A T,k B O I,k D M S,k D O E,k I J A,k J T Q,k F J M,k I J D,k J B T,k A O L,k D O A,k A D A,k F K B,k J B S,k D O R,k E I R,k I J Q,k J E R,k B S S,k F G M])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N F G L,P E G L,N E F G],[k A M D,k A M E]), ([P J M Q,P B E F,N Q S T,P A B D,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k A L J,k E J S,k J T O,k K A D,k B F F,k D S S,k E B B,k E F D,k A A F,k A A I,k E F G,k B Q L,k A L I,k D E K,k A L F,k B F E,k G B D,k E F R,k F K D,k B A F,k D L M,k B A I,k B L M,k D I G,k E A L,k E D S,k E G B,k D M B,k A R K,k B A B,k E I J,k E I L,k I J D,k B K D,k E K Q,k I B S,k I D L,k D M S,k B J B,k F K K,k G D G,k E K T,k G B E,k F K B,k A M T,k A E S,k G F F,k B R M,k E B J,k B R S,k G E O,k I O R,k A F I,k I O D,k J K B,k F K M,k E E R,k E I I,k I I A,k G F J]),
  ([P B E F,N Q S T,P D J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J S B,k J T O,k K A D,k K A F,k B F F,k D S S,k E B B,k E F D,k A A I,k B Q L,k D E K,k B I S,k B J K,k D M E,k B F E,k G B D,k F A G,k F J R,k E G B,k D L M,k I J D,k D M S,k E B G,k G B E,k B R M,k K A E,k I L E,k E E O,k E E R,k J J O,k J J T,k F K E,k I D K,k J K E,k E K T,k I Q G,k G F F]), ([P J M O,P L Q S,P E F K,P D J M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J O,k E O M,k B F F,k D S S,k E B B,k E F D,k A A F,k A A I,k F K K,k A R J,k F S K,k E F R,k F K D,k J K B,k I J F,k E A F,k E D S,k B E A,k F D I,k D A D,k D A T,k F L L]),
  ([N M R S,N E F G,N J M O,N G L O,N B D J,P L Q S,P A B D,P J M T,P A B E,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B F F,k D E K,k D Q J,k E F B,k E F D,k D A T,k E F G,k D J F,k D M D,k E A B,k B F E,k J K B,k B A F,k A G K,k B J B,k E O G,k F J Q,k I J A,k F F I,k F K B,k F S F,k F S G,k D F Q,k J K G,k D F K,k E L J,k E B M,k J T A,k I F B,k I J T,k E L M,k D F M,k D F B,k I I L,k J E Q,k D S T,k F D A]), ([N E F G,N J M Q,N Q S T,P D J M,P E G L,P F G L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J S B,k J T K,k K A G,k E B B,k E F B,k E F D,k A A F,k D A T,k A A I,k E F G,k D J G,k I L E,k D E K,k B R K,k D F A,k F M M,k I L K,k B A F,k A G K,k E E Q,k E E R,k I L F,k D F D,k I J A,k J J O,k E E T,k E B L,k K A I,k I J Q,k K A J,k F J O,k F K K,k J J R,k J T R,k J S D,k E B M,k F D B,k E O I,k F F J,k J D D,k J M F,k E E L,k F K R]),
  ([N J M Q,P E G L,P F G L,N Q S T,P D J M,P A B D],[k A A A,k A A B,k A A J,k A A K,k A A L,k J Q F,k J S B,k K A G,k K A K,k E F D,k E F G,k D M E,k I L E,k A D J,k I D O,k E E Q,k E E R,k A M M,k A Q M,k J J O,k K A I,k J S S,k F F I,k F F J,k J K B,k J S D,k F F R]), ([P L Q S,P F G O,N Q S T,P E F K,N J M O,N G L O,N B D J,N M R S,P A B D,P J M T,P A B E,N E F G],[k A A A,k A A B,k A A J,k A A K,k A A L,k K A J,k D E K,k E F D,k D A T,k A A I,k E F G,k D T T,k E E T,k J K B,k B O I,k F D I,k F J M,k I L S]),
  ([N J M O,P J M Q,N Q S T,P A B D,P D J M,P F G L],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k E J S,k J T K,k K A D,k E F B,k A A I,k E F G,k D T T,k I J Q,k D E K,k A D J,k I K B,k B O I,k J S S,k D F D,k B K D,k E O Q,k F J M,k F F Q,k F K K,k A B S,k A Q M,k I D O,k B R K,k B S K,k D F A,k K A M,k E E R,k B F A,k I L R,k J J R,k F D I]), ([P J M Q,P F G L,N Q S T,P A B D,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k E J S,k K A F,k K A O,k B F F,k D Q J,k D S S,k E B B,k E F D,k A A F,k A A I,k E F G,k B Q L,k D E K,k A L F,k B F E,k A R J,k E F R,k F K D,k B A I,k I J F,k B L M,k D R J,k E D S,k E G B,k B A B,k B E A,k E I J,k E I L,k I J D,k A S I,k D F D,k B K D,k E O Q,k I B S,k I D L,k D G R,k A O A,k B J B,k F K K,k E K T,k F S J,k G B A,k F K B,k B S F,k A B S,k F F Q,k E B J,k G F K,k G D E,k I D T,k J K B,k B R K,k B S K,k E E R,k F S G,k I M B,k D F K,k F D M,k E I I,k E Q F,k F K M,k G A E,k I I F]),
  ([P F G L,N Q S T,P D J M,P A B D],[k A A A,k A A B,k A A G,k A A L,k J S B,k K A G,k K A Q,k E B B,k I L E,k K A L,k G B F,k D F I,k A E T]), ([P L Q S,P E F G,P F G K,P G L Q,P D J K,P D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k J Q F,k F L Q,k D S S,k E B B,k E F G,k B Q L,k A R Q,k A R J,k F G J,k G G J,k B O B,k J B B,k F G T,k B I B,k J A K,k F G S,k F K B,k B D G,k J B F,k J E G,k I I G,k F G A]),
  ([N J M O,N B E G,P D J M,N F G L,P J M T,P A B E,P E F L,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J S B,k A M E,k J T O,k B F F,k D I F,k D S S,k E B B,k A R Q,k A A I,k E F G,k D T T,k I J M,k B Q L,k D E K,k A D J,k B F E,k A R J,k F K S,k F L B,k G B F,k B A F,k B O I,k D D E,k J S S,k B B M,k F L K,k A F J,k B S A,k D G A,k D G B,k D F S,k B D D,k I J O,k K A S,k J D S,k B O F,k D G M,k E I R,k B O E,k I E T,k D G Q,k E L K,k E M Q,k F F Q,k A F G,k D F Q,k I L D,k F F I,k F F J,k E E E,k J S E,k E D L,k E E D,k I I T,k F F K,k D T L,k J K D,k F F R,k I M R,k J A M,k J D F,k D G D,k D F O,k D G G,k J S F,k A Q I,k F R M,k F F G]), ([N Q S T,P A B D,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J S B,k J T K,k K A G,k K A R,k B F F,k D S S,k E B B,k A A I,k E F G,k A D J,k A R O,k A R Q,k D E T,k B F E,k G B F,k B A F,k D D E,k D F B,k E Q G,k F B M,k B B M,k A E T,k B S A,k G G J,k D B D,k D F S,k A B B,k K A T,k A L F,k F K D,k A I I,k E D S,k E G B,k I D T,k F G L,k E L I,k F F M,k F F O,k D F Q,k E I I,k J K L,k F G I,k D T R,k E B J,k I B O,k I I Q,k E Q F,k D G F,k A D D,k F S I]),
  ([P E F G,P A B F,P Q S T,P J M O,P D E J,P F G K,N E O Q,P G K M],[k A A A,k A A B,k A A K,k A A L,k J Q F,k I I D,k E Q I,k I D T,k E F G,k E E F,k A B B,k F F O,k B A F,k E L I,k J K K,k D F Q,k D T Q,k F F L]), ([N F G L,P J M O,P Q S T,P D J M,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A L F,k J Q I,k B F F,k D S S,k E B B,k A R Q,k A A I,k E F G,k A I I,k B F E,k G B F,k F K D,k B A F,k B B M,k B S A,k E D S,k E G B,k E I F,k D M B,k D F S,k I J D,k F G G,k F K L,k D M S,k K B B,k G B E,k D E T,k K A E,k G B D,k B R M,k D L M,k E L D,k F S F,k I L O,k E O O,k E B I,k J K K])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P O R S,P A B F,P D J M,P F G L,N J O Q,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k J Q F,k F K E,k E F D,k A A I,k E F G,k B Q L,k J J O,k B O J,k B A F,k E E O,k B L M,k D G I,k I L E,k I L M,k E I J,k G A F,k I B S,k E Q F]), ([P M O R,P A B E,P D E F,P Q S T,P J M O,P D E J,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B J O,k F F M,k A L F,k E O M,k F K F,k B F F,k D Q J,k E F D,k A A I,k B I S,k E F G,k B J M,k A B S,k B T G,k B F E,k F S G,k F K D,k A Q M,k B A F,k F J R,k D F K,k E G B,k E I F,k E I G,k D F Q,k I J A,k I J D,k F K L,k B Q G,k E L L,k E B G,k F K G,k I G J,k J J T,k E B I,k E B S,k J L B,k I G K,k F E R,k B S Q]),
  ([P A B E,P D E F,P D J M,P D E J,P Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k A L F,k K B D,k K B F,k E F D,k A A F,k A A I,k E F G,k B Q K,k E A G,k E I I,k J J O,k E A M,k B O J,k B A F,k B Q A,k E E O,k B A G,k B L M,k D M B,k F K L,k I L E,k B A B,k E I J,k I L M,k K B E,k F F Q,k I B S,k A M R,k B S D,k E Q F,k A M Q,k G D D,k G A E]), ([P O R S,P B E F,P D J M,P A B D,P F G L,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k J Q F,k A L F,k F K E,k E F D,k A A I,k E F G,k B Q L,k F K M,k J J O,k B O J,k B A F,k B K M,k E E O,k B L M,k D M B,k I L E,k I L M,k E I J,k G E O,k I B S,k E K S]),
  ([N E F G,P J M O,P D J M,P A B D,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A L F,k J Q I,k K B A,k B F F,k D S S,k E F D,k D A T,k A A I,k B I S,k E F G,k D E K,k K B D,k B F E,k K B G,k F K D,k B A F,k F J R,k B R K,k E G B,k E I F,k E I G,k D A J,k D M B,k I J A,k G B D,k K B I,k I J D,k F K L,k B Q G,k D L M,k E I I,k E B G,k F K G,k B J O,k E O M,k F K F,k J J T,k B J M,k A D A,k E B S,k F A J,k I L O,k I L Q,k E B I,k B T A,k J L B,k F I E]), ([P J M O,P D E J,P D J M,P A B D],[k A A A,k A A B,k A A J,k A A K,k A A M,k J Q F,k A L F,k K B A,k K B J,k E F D,k A A I,k E F G,k B Q L,k A I I,k K B D,k F K D,k I D O,k E I F,k A Q M,k F G G,k F F M,k I I E,k J J O,k E E O]),
  ([P O R S,P F G L,N J M O,P D E J,P D J M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J S B,k E F B,k A A I,k E F G,k D T T,k E A A,k I J Q,k D E K,k F R G,k B A F,k F K R,k B O L,k B M S,k I J A,k F K K,k B F A,k E B M,k J S D,k I J T,k E O I,k F F J,k J M F]), ([P O Q S,P F G L,N J M O,P D E J,P D J M,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k J S B,k K B L,k B F F,k D Q J,k D S S,k E B B,k E F B,k E F G,k D G J,k D T S,k I J Q,k D E K,k B F E,k G B F,k I J B,k F R F,k B A F,k A E E,k J M B,k B E F,k E E L,k B F A,k I J A,k F J Q,k E E D,k B E S,k E B M,k D G D,k I J T,k J D D,k J D J,k D D I,k E O S,k F F S,k F K K,k I J D,k A B S,k I E S,k I F B,k J K D,k B S Q,k E B G,k F E R,k F I E,k D F K,k D L M,k F S G,k G B D,k B R K]),
  ([N D F I,P I O Q,P D J M,P Q S T,N K M Q,P L O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k J S B,k E F I,k E F B,k A A I,k A J J,k B A F,k A J K,k I J A,k A E F,k D D I,k D D J,k F Q B,k I L J,k E B Q,k F K J,k J K A]), ([P F I L,N M R T,P Q S T,P D F I,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k F I I,k A A F,k E F G,k B A F,k I J A,k E B L,k E B S,k F I G,k J L S]),
  ([P E I L,N M R T,P Q S T,P L Q R,P D E I],[k A A A,k A A B,k A A G,k A A K,k A A L,k F F B,k A A F,k E F G,k B A F,k I J A,k E B L,k E B S,k F E T,k J L S]), ([N E F I,P L O Q,N K M Q,P D F I,N F I L],[k A A A,k A A B,k A A J,k D L O,k B F F,k E F B,k A A I,k J B S,k B F E,k J J R,k D L M,k F I B]),
  ([P F G L,P D E J,P D J M,P Q S T,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J S B,k K B L,k K B M,k D Q J,k D S S,k E F B,k A A I,k E F G,k D T T,k I J M,k I J Q,k D E K,k B O I,k E D K,k E E J,k E E L,k F J M,k J J R,k B M R,k K B O,k E O G,k F F I,k F J Q,k A B S,k I D O,k K B Q,k B S K,k K B S,k A G I,k F B R,k G B D,k K B R,k J D S,k B R K,k D F L,k F S G]), ([P E F I,P D E J,P Q S T,N J M O,N F G L,P J M T,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k D E M,k B F F,k D E K,k D S S,k E B B,k A L T,k A R Q,k A A I,k E F G,k D T S,k D T T,k I J M,k B Q K,k A I F,k B F E,k F L R,k G B D,k G B F,k G B E,k B A F,k B O I,k F G F,k B B M,k D E T,k A F J,k B S A,k D G A,k D F S,k F B M,k F L B,k A B F,k B D D,k I F G,k D B D,k J D S,k D G M,k I E T,k E L K,k F F Q,k D F Q,k I L D,k F F I,k F F J,k E E E,k F F L,k J S E,k D T Q,k E D L,k E E D,k J K R,k F F K,k F F S,k D T L,k I M R,k J D F,k J L L,k D T J]),
  ([P A D J,P K O R,N G I O,P Q S T,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J S B,k E B B,k A A I,k E F G,k D E K,k I J B,k B M E,k B A F,k E O G,k E O I,k E O J,k E O K,k D T L,k D T Q,k J L L,k J K R,k E D K,k E O S,k J D F]), ([N O R S,P D F G,P Q S T,N G I O,N I M O,N E G L,P B E F,P D J M,N G K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k E D L,k J S B,k E E D,k B F F,k E B B,k A A I,k E F G,k D E K,k K D B,k B F E,k B I O,k B A F,k F G R,k D M B,k F S F,k B R M,k G B E,k D M S,k D O D,k D O E,k D O I,k F G L,k F G Q,k J D L,k J G A,k F J Q])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D E J,P A B D,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k J S B,k J T K,k K B A,k K B K,k B F F,k D K F,k E B B,k A A I,k E F G,k B Q L,k D E K,k D G J,k D M D,k D T S,k I J M,k K B T,k B F E,k A K G,k G B F,k A E E,k A R O,k A R Q,k K D A,k F J L,k B S A,k D D E,k B B M,k A M A,k D F B,k D L M,k F G K,k D F S,k K A E,k I J S,k I J O,k K D D,k B Q A,k J I A,k J G T,k D O F,k B G G,k G B E,k E G M,k B R M,k J S E,k F S F,k E O I]), ([N D E J,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J S B,k B F F,k E B B,k A A I,k A J J,k B F E,k G B A,k A J K,k D G R,k A E F,k I J D,k J S S,k E G B,k F K D]),
  ([P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J S B,k K D F,k B F F,k D I F,k E B B,k A A I,k E F G,k K D E,k B F E,k A E G,k G B F,k B A F,k A B A,k F S A,k B R G,k D A J,k I J A,k B S J,k D A O,k A B K,k A D G,k D A Q,k A F T,k I J D,k B S A,k F J K,k E G B,k D A R,k F B I,k I J Q]), ([N A B F,P F O Q,P G I O,N B J M,P E I O,P Q S T,P J M Q,N I K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k B F F,k A A F,k A A I,k B G A,k E B E,k E F G,k E G B,k E G D,k I K D,k I J M,k E F R,k B F T,k A F T,k A K S,k B A F,k B O I,k F M G,k B A I,k B D M,k G B K,k D E K,k G G Q,k I J A,k B A B,k I D S,k A B J,k B D E,k B S D,k D A T,k B S E,k F B D,k F B E,k G I T,k E G G,k I E E,k I E G,k J J I,k A F F,k D B I,k G K D,k G D K,k B R A,k G E E,k E K J,k I A E]),
  ([P D F K,P E I O,N D F G,N B F K,N E F K,P G I O,P K O Q,N A J M],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A I,k D G L,k F I R,k B A E,k F T J,k G E L,k I E E,k I J A,k A O L,k D F E,k A O K,k F R I,k B R Q]), ([P D E I,P E I O,P Q S T,P J M Q,P K O Q,N I K M,N D F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k G K D,k B F F,k A A F,k A A I,k D J K,k E G D,k G M I,k E F R,k F L T,k I Q T,k B A E,k B O I,k A L B,k B A I,k D B B,k D J E,k D M B,k A K M,k B A B,k F D F,k D D K,k J J I,k E J D,k E G G,k B R J,k F A D]),
  ([N I O Q,P J M Q,P Q S T,N I K M,N A J M,N B J M,N O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k D Q T,k E D K,k B F F,k A A F,k A A I,k B G A,k E B E,k E F G,k E G B,k I J M,k I K D,k E F R,k B F T,k E G K,k A K S,k B A F,k F M G,k B A I,k B D M,k G G Q,k D J E,k I J A,k A Q Q,k B A B,k I D S,k B D E,k A Q J,k D A T,k D B O,k G I T,k F G D,k A O B,k D M R,k K D I,k F T F,k K D J,k D D K,k K D K,k B Q Q,k D B I,k E J D,k I E G,k I Q T]), ([N E G I,N M R T,P Q S T,N F J R,N G I Q,N I M O],[k A A G,k D O I,k D O D,k J G A,k I O M]),
  ([P B D F,P A B D,N O Q S,P K M R,P Q S T,P J M Q,N I K M,P I Q R,N A J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k A A R,k F T A,k B F F,k A A F,k A D J,k A A I,k B G A,k B L Q,k D K G,k D S T,k E B E,k E F G,k E F R,k A B D,k B F T,k E G K,k B O I,k A R K,k A D I,k A K S,k B A F,k B A I,k F S M,k F S O,k F S Q,k B T G,k D E K,k D J E,k I J A,k B A B,k D J K,k A A S,k E J D,k E J E,k E B L,k E Q S,k E M A,k I O Q,k I O R,k I Q S,k I Q T,k I T D,k K D L,k E D T,k A O D,k K D M,k I Q Q,k I T J,k J J I,k G G L,k A M K,k E K J,k D B F,k D B J,k I E B,k G G R,k E E J,k J B S,k D E G,k G O S,k I A S,k D Q S,k J L S]), ([N F J R,N B D F,N O Q S,P G I K,N E F I,P I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k B B K,k A A I,k E F G,k I O K,k I Q Q,k A K S,k A M L,k D D J,k G G Q,k A M K,k G I G,k D D F,k D L O,k I Q E,k J D S,k D Q E,k E E J,k A O Q,k I E B,k G G O,k D B F]),
  ([N B D F,N I K M,P Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k B F F,k A A F,k A A I,k B G A,k D S T,k E B E,k E F G,k E G B,k E G D,k E G E,k E F R,k A K S,k B A F,k B J K,k E R T,k F B I,k F M G,k F R A,k B O I,k F R B,k B A I,k G G Q,k D M B,k I J A,k B I T,k B J I,k A Q M,k K D L,k E G L,k B A B,k D D E,k I D M,k F O G,k B M E,k D D K,k D A T,k F O A,k G G M,k K D Q,k F D F,k J J B,k J J E,k J J G,k J J I,k E B S,k E D M,k E G G,k F I O,k D M I,k I K E,k F D K,k E E L,k E E M,k I R M,k B M R,k J E O,k D D J,k D L O,k F I I]), ([N J R T,N I K M,P Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K D R,k B F F,k A A F,k A A I,k E B E,k E F G,k E G B,k E G D,k E G E,k E F R,k A K S,k B A F,k B J K,k E R T,k F B I,k F R A,k J I D,k B O I,k J J G,k A L B,k D J E,k I J A,k B I T,k J J I,k K D L,k A K M,k E S O,k J J B,k E G G,k B I Q,k J D L,k I M D,k B I O,k K D O,k B Q O,k B Q S,k B R J,k G G O,k F A D,k D O A,k G M J,k J E O,k D R T]),
  ([N I K M,P Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K D R,k K D S,k E B B,k A A I,k D S T,k E B E,k E F G,k E G B,k F M Q,k A K S,k B A F,k B J K,k E R T,k F B I,k F R A,k D J E,k I J A,k A F T,k K D L,k E S Q,k G B I,k B I Q,k J D L,k I Q Q,k B I O,k K D O,k B Q O,k B Q S,k G G O,k G K B,k D O A,k D R Q,k J D S]), ([N O Q S,P D E L,P I K M,P B D F,P D E G,P B E G,N F J R,P J M O,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D R Q,k B F F,k E B B,k A A I,k E I F,k I J D,k B F E,k E S M,k I O K,k F B I,k B B O,k D M S,k G J T,k J D T,k B B M,k G D Q,k I Q E,k D I K,k B D M,k D Q E,k E D K,k I Q Q,k G E K,k G K A,k A E A,k G D J,k G D L,k I J J,k G K R,k E E B,k J D R]),
  ([P K Q S,P D E L,N D I K,N I J T,P I M O,P Q S T,N K O R],[k A A A,k A A B,k A A K,k J Q F,k J G I,k J L B,k E F D,k B Q K,k G Q E,k J G M,k D S A,k J J O]), ([P D F I,P G K Q,N I J O,P M Q R,P A B J,P B D F,P F I O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A T A,k G E Q,k G D J,k B F F,k E B B,k A A F,k A A I,k A J D,k G B G,k A T R,k E S M,k E F R,k E M D,k B A T,k B A I,k G E D,k B B A,k B A B,k B E A,k G D K,k D I K,k B T D,k I K M,k I L L,k J D I,k E O B])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N A B D,P B D F,P J M Q,N F J R,P Q S T,P J M O,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k K D T,k B F F,k E B B,k A A F,k A A Q,k B Q O,k B Q R,k B Q S,k B I S,k E F G,k B Q K,k I J D,k B F E,k E S M,k B M L,k A K S,k B A F,k B B O,k D M S,k E I M,k G I B,k D G I,k B B M,k F D R,k F E A,k G J B,k B R M,k D I K,k K E A,k F Q R,k F R A,k J G T,k D R J,k E D D,k E D S,k G J D,k B T Q,k D O K,k F R K,k F S E,k I O S,k E M A,k G D L,k B T F,k K E B,k D O M,k I K R,k I O T,k K E D,k D R O,k D I R,k G I J,k G E B,k I Q O,k F R L,k E D G,k G Q I,k J I Q,k G A K,k E L Q,k E S G,k I L L]), ([P O Q S,P G K Q,P A B D,P B D F,P D G K,P Q S T,P J O Q],[k A A A,k A A B,k A A K,k A A L,k E S G,k E F G,k G A I,k B A F,k G O T,k D J E,k I T L,k E J E]),
  ([N O Q S,N I O Q,P B D F,P D G I,N F J R,P J M O,P A B D],[k A A J,k A A K,k E D K,k A A I,k E I F,k E R T,k I R B,k F T A,k G K L]), ([P G K Q,P O Q S,P B D F,P D G K,P Q S T,P A B D],[k A A A,k A A B,k A A K,k A A L,k K D G,k E J J,k K E F,k E F A,k E F G,k A D S,k G J S,k B A F,k D F S,k D J E,k I L L,k E J B]),
  ([P O Q S,P A B D,P B D F,P Q S T,P J M Q,N F J R,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k B Q I,k F R A,k K D T,k B F F,k D S S,k E B B,k E F D,k A A F,k A D K,k B I S,k E F G,k B Q K,k B Q G,k D R J,k E A F,k E D S,k I J D,k B F E,k E I T,k E A L,k F Q R,k B A F,k G I T,k B B O,k D J R,k D M S,k D I R,k B A G,k G J A,k E B G,k D J E,k B B M,k E J I,k A R K,k A T E,k B A B,k F O S,k I Q G,k E J E,k D D S,k A M T,k B L R,k I S Q,k K E I,k D B O,k J L I,k E E E,k E B S,k I Q I,k E B I,k B M A,k I T E,k J K K,k J L B,k E S D,k I S T,k F T A,k F T G,k E D D,k D J Q,k G I O,k I T G,k B S M,k J D O,k I F I,k E E O]), ([P B D F,P J M Q,N F J R,P J M O,N L O Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D T,k K E E,k B F F,k D S S,k E B B,k A D J,k A A I,k E F G,k I J D,k A A R,k K E J,k B F E,k E I T,k B A F,k A B D,k B Q A,k E E J,k E G R,k E I F,k B B O,k D J R,k D M S,k D I R,k D J E,k E R T,k I R B,k B B M,k E J I,k K E G,k A T G,k E Q K,k I Q F,k E J E,k F T A,k F T R,k D D S,k I Q Q,k G K M,k F T T,k I E B,k I E D,k E E D,k D E S,k D B F,k D B I,k B M E,k G S A,k G I O,k G I R,k I Q I,k I T K,k D Q O,k E D I,k J K R,k I T A]),
  ([N G O Q,P B E G,N A J M,N D K O,P A B D,P D F G,N O Q S],[k A A K,k D Q E,k D S R,k G E G,k G M K,k F T D]), ([P D E G,N D J R,P Q S T,P D F G,P I K M,N A J M,N D K O,P A B D,N O Q S,P E F I,N F G L,N G M O,P F L O,N I K O],[k A A A,k A A B,k A A G,k A A J,k K D G,k D S S,k E B B,k E F B,k A L T,k F G L,k A A F,k A A I,k F G K,k A G Q,k E M M,k I T O,k D S J,k G J G,k G J E,k I E K,k B S L,k F B M,k D E T,k D K T,k D L F,k E L B,k G J L,k G T I,k B R M,k K E L,k B F D,k J A Q,k B F B,k J G D,k G T K,k J B K,k D L J]),
  ([P K Q S,N G M O,P I K M,P G L O,P Q S T,P A B D,N O Q S,N A J M,P F L O,N L Q S,N B D F,N F I K,N I J R,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k B M I,k F K A,k F M F,k J J B,k B F F,k A A I,k B M J,k D E K,k A Q K,k B F E,k J D R,k E K J,k A Q J,k D G F,k D L M,k I J I,k I B E,k D B O,k D D E,k K E M,k D B F,k I E L,k I F D,k G J G,k F T G,k G A R,k F R M,k B S A]), ([N M Q S,P E F G,P M Q R,N E J M,P E I M,N G I M,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A O M,k E D G,k D R K,k E D T,k B F F,k A O O,k F F F,k A Q L,k I D T,k B F E,k G A R,k I D R,k D F S,k B B M]),
  ([N D J R,P D I K,N O R S,P I K Q,P I O Q],[k A A J,k I A R,k A A I,k B M E,k I B A,k D K R,k A K K]), ([N D E I,N A D E,N E J O,P B F I,P G L O,P D F I],[k A A G,k A A J,k F R M,k A G I,k G A R,k B S K,k B S A,k I F F]),
  ([P E G L,P D F I,N A J M,P M Q R,P I K M,N E J O,P G L O,N B J M,P Q S T,P J M Q,P A B D,N O R S,P I K Q,P I O Q,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k A Q A,k I E O,k B F F,k D B M,k E F G,k I F D,k G J O,k A O T,k B F E,k F F Q,k A K S,k A Q R,k D G F,k D L M,k D E K,k A Q J,k D B O,k A I M,k F T G,k A I A,k K E S,k F T B,k F F F,k G J G,k D E F,k D F K,k K E R,k F T E,k E K J,k J J I,k D T I,k E D G,k G D O,k I D S,k B R K]), ([N M Q S,P D E I,N I M O,P G L O,P F L O,N F J R,P M Q R,N B D F,N G I M,N K M Q],[k A A A,k A A B,k A A G,k A A J,k K D G,k E D G,k E D T,k E B B,k E F B,k F F F,k I Q O,k I T Q,k I E M,k I J K,k D B D,k D D E,k F B M,k G J L,k D K T]),
  ([P I O Q,P A B D,P I K M,N A J M,P Q S T,N O Q S,P F L O,N B D F,P G L O,P J M Q,N F J R,P M Q R,N B J M,N L Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k B F F,k E B B,k A A I,k E F G,k E I F,k I J D,k B F E,k I O K,k B Q A,k F O G,k I Q Q,k A K S,k B I T,k B J J,k I R B,k D G R,k D M S,k J D Q,k J D T,k D D J,k D E K,k D D O,k G B A,k B D L,k G J O,k F F T,k G I E,k D L M,k K E O,k A Q J,k D T A,k D B O,k K E T,k A O J,k D B F,k D B I,k F E A,k G J B,k K F A,k J G Q,k J J I,k E K J,k K E R,k D E F,k F T B,k A J G,k G L A,k I J K,k D R L,k D D E,k G Q K,k J D R,k K E M]), ([N I O Q,N O Q S,N F J R,N B D F,P I K M,N D J O,N E J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k D T J,k E D K,k B F F,k E F F,k A A I,k E F G,k I J D,k G M T,k I F E,k B F E,k A K S,k B B T,k B R A,k D A T,k B B O,k D G R,k D E K,k J F B,k G M M,k G E F,k B M I,k D L M,k E B I,k G J O,k I Q I,k D D I,k J L E,k E D B,k I R J,k I R T,k E K I,k I A E])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N O Q S,P J M Q,P Q S T,N F J R,P J M O,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k K D T,k B O A,k D R Q,k E A O,k E E J,k K E K,k B F F,k E B B,k A A F,k A A I,k E F G,k E I F,k B Q K,k I J D,k B M T,k B F E,k I O K,k B M L,k A K S,k B J J,k E R T,k F B I,k F M G,k B B O,k E I M,k B T G,k D B L,k B B M,k E Q A,k F F T,k K F D,k I Q Q,k K F B,k D D J,k B Q M,k B Q S,k B R A,k G J O,k F B M,k G I F,k D L M,k D K T,k B T J,k G O A,k F R J,k E E B,k G D L,k J D R,k G K S]), ([N A B D,P G K M,N B D F],[k A A A,k A A B,k A A G,k A A J,k K D G,k B R A,k B F F,k E B B,k E F A,k B Q M,k G J K,k G J L,k B F E,k B E E,k F B M,k B D A,k D K T,k B B M]),
  ([N J R T,N I J O,P D F K,P A B D,P M Q R,N E F K,N G I M,P Q S T,P J M Q,P O Q S],[k A A A,k A A B,k A A K,k K D G,k J J I,k J J K,k E F G,k E D G,k A K S,k B I T,k J D I,k D E K,k J J B,k E K D,k D M K,k G R E]), ([N M Q S,N I O Q,P F G K,P E F I,P D E F,P A B D,N D J R,P D F K,P M Q R,N E F K,N G I M,N K M S],[k A A A,k A A B,k B O O,k E D G,k B M A,k D S S,k D M K,k F B O,k G T R,k J D I,k E E E,k A L M,k I K R,k G M M]),
  ([P E F I,P F G K,P D F K,P Q S T,P F G L,P D E F,P A B D,P M Q R,P F K O,P J M Q,P O Q S,N M O Q],[k A A A,k A A B,k A A K,k A A M,k K D G,k B Q I,k D S S,k E F D,k B B A,k D K O,k F R D,k G I S,k B Q G,k F B O,k F B S,k A S J,k G I T,k A K Q,k D T G,k F I T,k J G T,k A R S,k D E K,k B L R,k K F G,k E K J,k G T Q,k K F I,k J G Q,k I K M,k I K O,k E E E,k E E O,k G T R,k J J O,k D M K,k J G M,k J L B]), ([P L Q R,N K O R,P J M O,P F I L,N F J R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k I Q L,k E F D,k E F G,k J J O,k B A F,k F R B,k I J A,k J K E,k E B S]),
  ([N E F G,P J M Q,P Q S T,P M Q R,N F J R,P J M O,N B D F,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K D T,k F R A,k B F F,k E F F,k A A F,k D A T,k B I S,k E F G,k F R D,k I J D,k D K O,k E A F,k E D S,k B F E,k E A L,k F Q R,k A K S,k G I T,k K F F,k B B O,k D M S,k B A G,k E B G,k D E K,k D M J,k B B M,k B A B,k D K T,k D D K,k G J L,k A J R,k D D E,k K F J,k D L M,k G J O,k I Q G,k D D I,k G A S,k K F K,k D F F,k E E O,k G J D,k D B F,k I F I,k F J A,k E B I,k I Q I,k J L E,k E D B,k I R J,k E K I,k I A D,k I R Q,k J O A,k J I Q,k E K E]), ([P D J O,N G I M,P Q S T,P J M Q,N I J O,P M Q R,P A B D],[k A A A,k A A B,k A A K,k K D G,k E F G,k A K S,k D E K,k E K D,k E K E,k J D I,k J I Q,k E D G]),
  ([N M Q S,P F K M,P M Q R,P A B D,P Q S T,P O Q S,N D J O,P D G K,N I O Q,N F G K,N G I M,N K M S],[k A A A,k A A B,k A A G,k K D G,k A I S,k E D G,k B M A,k E F K,k E B B,k E F A,k D S I,k A K S,k G J Q,k G J S,k G Q M,k G R F,k D E K,k D F S,k E S G,k J J K,k E L O,k G A J,k E K J,k B S D,k I A T,k G D A]), ([P J M Q,N F J R,P Q S T,P J M O,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k K D T,k K E K,k K F E,k B F F,k E B B,k E F D,k A A F,k B I S,k E F G,k B Q K,k I J D,k B Q I,k F R A,k B F E,k B M L,k E F R,k F Q R,k A K S,k B Q G,k E A F,k E D S,k B B O,k D G R,k D J R,k E I M,k B A I,k E B G,k D E K,k K F F,k B B M,k G B A,k K F L,k B A B,k E J I,k F F Q,k E Q G,k F B M,k F K T,k F L D,k D D S,k I D S,k I D T,k B T K,k D B D,k J G F,k J G T,k E D D,k K F M,k D F S,k D S G,k B L R,k G A R,k K F O,k G M S,k J G Q,k J J I,k I F T,k I G A,k E K J,k E A K,k E A R,k I A J,k I A K,k J J O,k D S I,k J G M,k J L B]),
  ([N F G K,P I M O,P Q S T,P A B D,N I J R,P I K M,N G K Q,N K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k J Q F,k K D G,k D A E,k D F T,k D I L,k D L A,k D S I,k D S G,k E B B,k E F D,k B Q K,k G A R,k A I R,k J K K,k E R L,k F B M,k G B F,k B E G,k G J G,k A I Q,k J F Q,k J G I,k D B D,k E J I,k E K J,k I F O,k D D S,k E A R,k I A J,k J J O,k J L B,k J G M]), ([P M O R,P K Q S,P Q S T,P F K O,P I M O,P I R T,P A B D,P D E F,N I M Q,N F J R],[k A A A,k A A B,k A A G,k A A K,k K D G,k I Q M,k D S S,k E B B,k E F D,k E F G,k J K K,k D J B,k D L S,k I O K,k I K Q,k A K S,k E I T,k F B S,k J F Q,k D E K,k D D K,k J G M,k E K J,k J L B,k G T Q]),
  ([P K Q S,P I M O,P D G K,P G K M,P A B D,N D F G,N J M Q,P Q S T,P F K O,P D E F,N F J R,N K M R],[k A A A,k A A B,k A A K,k A A L,k J Q F,k K D G,k J K R,k D K F,k D S S,k E F D,k J K K,k D J G,k B Q K,k G R D,k B I J,k B F M,k B I L,k K F S,k J J O,k E E O,k I L E,k D D E,k E I T,k E J E,k D J B,k I S T]), ([P I M O,P A B D,N J M Q,P G K M,P Q S T,N F J R,N K O Q,P F K M,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k K D G,k B F F,k D S S,k E B B,k E F D,k B A E,k I J D,k D E O,k B F E,k I O K,k I L K,k I J A,k A D R,k D J R,k B B M,k G Q O,k E J I,k A Q T,k D D S,k D B T,k G R A,k A I G,k K F R,k G J L,k I D T,k I O R,k D A T,k G I T,k D M J,k K F T,k D M K,k E B I,k G Q S,k I L G,k D D K,k D I R,k E I T]),
  ([P A B D,N F J R,P Q S T,P J M O,N J M Q,N K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k K D T,k B J K,k B F F,k E F D,k D J G,k B Q K,k I J D,k E A F,k E D S,k B F E,k E B G,k K G A,k D G R,k D M S,k D T G,k E D D,k G B S,k G J B,k A I G,k D B F,k I D S,k I G F,k D A T,k E E O,k G I S,k J J O,k D L M,k G J O,k I L G,k I Q G,k E B I,k K F K,k J L B,k D D I,k E S A,k E J E,k F T A,k I T G,k D J Q]), ([N F J R,P I L O,P J M O,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k K D T,k B F F,k E B B,k E F D,k A A I,k B Q K,k I J D,k B F E,k F M K,k I O K,k B B O,k D M S,k J D S,k B B M,k K F Q,k B J K,k J B O,k E D S,k B L L,k K G B,k B Q M,k B Q O,k B Q S,k F B M,k F E A,k G J B,k G J D,k G Q Q,k D K T,k E D D,k D O K,k D S A,k I L D,k I O S,k J J O,k D O M,k J G M,k J L B])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P K Q S,N G I M,P J M O,P Q S T,N J R T,N I J R,N K M S],[k A A K,k J J B,k B L T,k J K K,k B J A,k J F Q,k B J K,k E D D]), ([N I M O,N A B D,P Q S T,N J R T,N L O Q,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J Q F,k K D G,k K D S,k B F F,k E B B,k A A F,k A A Q,k B Q O,k B Q S,k A A I,k E F G,k B Q K,k I J D,k B F E,k B M L,k A K S,k B B O,k D M S,k E I M,k G I B,k B B M,k F D T,k G J B,k B R M,k J D Q,k E D D,k B J K,k F B I,k F R A,k J J I,k D R Q,k E D G,k E D T,k G L B,k G D R,k E T G,k B T Q,k F R K]),
  ([N A B D,P I L O,P J M O,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K D T,k K G D,k B F F,k E B B,k A A F,k A A Q,k B Q M,k B Q O,k A A I,k E F G,k B Q K,k I J D,k B F E,k E F R,k F B M,k B A F,k B B O,k D M S,k B A I,k B R K,k D A J,k D M B,k B B M,k F D R,k F D T,k G J B,k B A B,k E R M,k F A K,k D K T,k J D S,k J E D,k B M L,k K G F,k K G E,k E I M,k J D T,k E A F,k E D S,k E I F,k G I T,k G J D,k J J K,k B T K,k D O M,k I L D,k I L L,k J J I,k E Q L,k E D G,k J D I]), ([P D E F,P M Q R,P A B D,P A G I,N G I M,P Q S T,P J M Q,P O Q S,P F K M,P F J R],[k A A A,k A A B,k A A K,k A A L,k A A M,k K D G,k B K D,k E B B,k B A E,k G I T,k B A D,k D J E,k D M B,k B A B,k E J D,k F D F,k D F D,k D D K,k G G G,k K F G,k E R O,k G A D,k B J M,k E M K,k E I I]),
  ([N M O Q,N G I M,P Q S T,P D G K,P A B D,P J M Q,P A G I,P F J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k E B B,k B L M,k D K O,k E A F,k E D S,k E G B,k E I F,k E I K,k A K Q,k G I L,k K G I,k D E K,k A J Q,k F I M,k D A T,k A D Q,k A J O,k F K T,k F L B,k F A S,k E K J,k K F M,k J E D,k J E K,k I D T,k J J I,k K F O]), ([P M O Q,P I M O,P A B D,P I K M],[k A A A,k A A B,k A A J,k B F F,k D K F,k A A I,k B F E,k F J L,k J D T,k A K J,k E J K,k D E F]),
  ([P G I M,P I M O,P B G I,P F J R,P A G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k F B F,k G A G,k F L I,k E F G,k E I I,k D A T,k B A F,k E Q F,k D M B,k I B L]), ([P D E F,N G I M,P Q S T,N J R T,P J M O,N K M S,N F K Q,P E F I,P F K M],[k A A A,k A A B,k K D G,k D S S,k G I T,k F B R,k D M K,k K G E]),
  ([P I M O,P A B D,P Q S T,P J M O,P F J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K D T,k B F F,k E B B,k E F D,k A A F,k E F G,k I J D,k K G K,k B F E,k E F R,k A K S,k B A F,k B L M,k D K O,k D R J,k E A F,k E D S,k E I G,k B B O,k D A O,k D G R,k D J R,k B A I,k D E K,k D G I,k D J E,k B L L,k B Q G,k B B M,k G B A,k K G L,k E J I,k B A B,k A F O,k A J Q,k E J D,k G I E,k D D S,k A F M,k A J O,k D D K,k A Q J,k K G J,k A E L,k E K J,k D B O,k G Q S,k G R A,k E K T,k J J G,k A I L,k I D D,k J J T,k A I G,k E B S,k I L I,k D D I,k G J O,k D L M,k K G M,k D A T,k F L B,k I D T,k K F R]), ([N D E F,N E J M,N I M O,N G I M,N M Q S,N O Q S,P I K M,P I L O],[k A A A,k A A B,k A A G,k A A J,k E D E,k E B B,k D A T,k D B D,k A A I,k F L B,k B O I,k J D S,k J D Q,k E A O,k K E Q,k I E M]),
  ([N I J R,P D E F,P M Q R,P I M Q,N B D F,P F J R,N I M O,P M O Q,N M Q S,N O Q S,P I K M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k J D Q,k B G Q,k B F F,k E B B,k E F B,k F O E,k A A I,k E F G,k D K Q,k E A I,k E D T,k E F R,k F B M,k D O D,k I T Q,k J D S,k B A F,k G I T,k B A I,k D K T,k E E J,k D M B,k B A B,k G J L,k B T K,k D D K,k D F D,k D D E,k A J R,k E L E,k I J K,k F J B,k B A A,k F I J,k A T T,k G A S,k E Q T,k B R M,k I E I]), ([N G I M,P I L O,P Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K D T,k K G D,k K G G,k B F F,k D K F,k D S S,k E B B,k E F B,k A A F,k A A I,k E F G,k B B R,k K G O,k B F E,k E F R,k A K S,k B A F,k D O D,k E D D,k E D E,k E D F,k B A I,k D E K,k D J E,k D M B,k B J K,k F M G,k F R A,k B O I,k B A B,k A J Q,k E J D,k B I T,k A J O,k D D K,k E K J,k J J B,k J J G,k J J I,k E B I,k E D G,k K G Q,k E M L,k K G R,k E J K,k F B R,k F D T,k D E F,k D E I,k D L M,k B S M,k F J G,k A K I,k A T M,k J K A,k A J R,k A T T,k E E M,k F J B,k F D O,k I E I]),
  ([P M O Q,P F I L,P D F K,N D J Q,P D E F,P E G L,N E F K,P Q S T,N J R T,N L O Q,P D F M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k J Q F,k B M M,k G R Q,k B J K,k F R A,k J J F,k E F F,k A A I,k E I O,k B A J,k J J I,k E E J,k E G R,k I E F,k I E I,k I K I,k F I R,k F D O,k J L A,k I R Q,k E D B]), ([P I L O,P Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K D T,k K G D,k K G G,k K G S,k B F F,k E F D,k A A F,k A A I,k E F G,k B Q K,k I J D,k B A O,k K G O,k A R T,k B B Q,k B F E,k E F R,k A K S,k B A F,k B F K,k A R S,k A S K,k B B O,k D G R,k D M S,k B A I,k D E K,k D G I,k D J E,k D M B,k G B S,k G J B,k B A B,k A F O,k A J Q,k E J D,k A I G,k D B F,k A F M,k A J O,k D D K,k G B T,k I D S,k A E L,k E K J,k D A T,k G I S,k G I T,k I B L,k D L M,k B T K,k A E R,k G J O,k D D I,k F Q B,k B M L,k E I M,k B K B,k E K F,k K G T,k E G T,k E I A,k J J K,k B Q G,k J J G,k J J T,k E B S,k I L Q,k E Q L,k G A B,k E F T,k E M K]),
  ([P K M Q,P D E F,P I K M,P M Q R],[k A A A,k A A B,k F O Q,k J D Q,k B F F,k D S S,k B F E,k F B R,k D L M]), ([P A B D,N M R T,P Q S T,N E F L,P L Q R,N F L O,P D F I,P J R T],[k A A A,k A A B,k A A G,k A A K,k K D G,k D S S,k A A F,k E F G,k E I T,k D M L,k A K S,k D D L,k D E K,k E K J,k G T S,k I A A,k J L S,k D M O])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D E F,P Q S T,P L Q R,P I K M,P L O Q,P J M Q,P L O S,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k B M Q,k B F F,k D S S,k E B B,k E F B,k A A F,k A A I,k E F G,k B F E,k F B M,k J J M,k J J R,k A K S,k B A F,k D L B,k B O I,k G I A,k D M B,k K I B,k J K A,k J J I,k F D F,k I Q D,k I Q F,k I R A,k D I R,k D L M,k F B S,k J G D,k K I D,k B Q O,k G I B,k D O Q,k D Q B,k I Q A,k J L S]), ([P Q S T,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K D T,k K I A,k B F F,k E B B,k E F B,k A A F,k A A I,k B I S,k E F G,k I J D,k B F E,k B F R,k A K S,k B B O,k D J R,k B B T,k E B G,k D E K,k E B M,k E B O,k E B Q,k B D D,k F M E,k J J Q,k J J L,k J J R,k B M R,k B O I,k B J K,k K I E,k B Q M,k D A T,k E J I,k F L B,k F L D,k I D O,k D D T,k J D Q,k J G D,k D S J,k J K A,k J J I,k E K J,k I A L,k I A M,k J L S,k D S O]),
  ([P L O Q,N D J R,P E F O,N K M Q,N I J T,N Q S T,P I K M],[k A A A,k A A B,k A A J,k A A M,k E F B,k A A I,k F M I,k J J R,k D B O,k B G D,k G S T,k J G J,k I G M,k J K G,k E B A]), ([P K M R,P G L O,N B D G,N D J R,N Q S T,P E F L,N K M Q,N I J T,P J K O,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B G D,k I A O,k E F I,k B F F,k E B B,k F M S,k A A I,k B G B,k J G J,k A K F,k B A F,k B F E,k D D Q,k D E K,k G I A,k B A D,k I J A,k D E F,k I A F,k A D Q,k A D R,k A D K,k B Q M,k D A T,k B A B,k B B M,k F A Q,k G G T,k E J M,k D D K,k D D S,k I D O,k A Q J,k G T O,k I A I,k D D E,k D B O,k E A F,k D S F,k G S T,k J D T,k G T G,k I G L,k G L F,k E A T,k D E A,k J B F]),
  ([P L Q S,P G L O,P E F L,P I K M,P A B D,N D J R,N B D G,N F G L,N G I M,P J M O,N I J T,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J Q F,k K D G,k B F F,k E F D,k B Q L,k B F E,k J K B,k B O B,k J G R,k J J O,k J A F,k J A G,k B I I,k B J O,k F R B,k D E A,k D G B,k E S E,k E A Q,k J K E,k G L F,k G A R,k F T B,k G J G,k D E F,k I E K,k I A Q]), ([P M O Q,N D J R,P E F L,P F L Q,P F L O,P A B D,P I K M,P G L O,P D F I,N G I M,P E K M,P J M O],[k A A A,k A A B,k A A J,k A A M,k K D G,k K G K,k B J K,k B F F,k E B B,k E F A,k A A I,k G J O,k B D M,k D I A,k E D E,k I E M,k B J J,k B F E,k A R D,k E R T,k F M G,k G B A,k F R B,k D G F,k A Q O,k F F T,k E D L,k A Q J,k D B O,k A I M,k F T G,k A I A,k K E S,k F T B,k G J G,k G S S,k D E F,k I F O,k I G B,k K E R]),
  ([N B D I,P J M R,P A B D,N G I M,P I M O,P D E I,P B E I,P E F L,P F L Q,P M Q S,N D J S,N D J R,P I K S,P F K M,P B F K],[k A A M,k K D G,k G D A,k G D B,k I D B,k I G A,k G M S,k G S R,k E K E,k E D I,k J I R]), ([P J R T,P M Q R,N I J O,P E F L,P A B D,P M Q S,P I Q S,P I K M,N I J T,P D F G,P D F I,P J M O,N K M Q,N B D G,N F G L,P E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J Q F,k K D G,k K I F,k E F I,k B F F,k E B B,k A R O,k A R Q,k F G S,k B I S,k B L D,k B L A,k G J K,k A K S,k B F E,k G G J,k E D Q,k B L B,k D E K,k A T B,k B B M,k G I E,k E K J,k E K K,k A Q J,k K I G,k D B O,k D S K,k K I I,k K I J,k E A T,k B B F,k I G L,k A I M,k K I K,k A I G,k E A F,k E D D,k E D S,k I G T,k I G E,k G J L,k A I O,k G T B,k B K A,k D F S,k E I I,k E L O,k G A R,k J I A,k B S D,k G J G,k B I M,k D F K,k I F O,k I G B,k B G M,k A I B,k K I L,k E J L,k G A J,k A I A,k E S I,k I G A,k J D I]),
  ([N D J R,N I M Q,P E F L,P A B D,N G I M,P J M O,P I K M,N B D G,N F G L,N I J T,N K M Q,N K M T,N J R T,P I Q S,P E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K D G,k K I F,k A M E,k D E Q,k E F I,k E B B,k B I S,k B L E,k K I G,k A D R,k A K S,k F L B,k I D A,k D S K,k E I R,k I B T,k G I E,k K I I,k J I G,k A R B,k A Q J,k K I J,k D K O,k E D D,k D D D,k D B O,k B I D,k E A T,k A I K,k A I L,k J F O,k I G A,k I I R,k A I A,k D G Q,k E J L,k G F D]), ([P I M O,P I M R,P E F L,N I M Q,N Q S T,P D F G,N J R S,N I J R,P A B D,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k B I F,k J E I,k E F D,k F G O,k E F G,k E D S,k J J T,k I T S,k A K S,k G J L,k E A T,k D E K,k D F S,k I G A,k G A R,k F F D,k G M S,k I B M,k E I I,k A E K,k E K S]),
  ([P M Q R,P E F O,N I J R,P I K M,N F G L,P J M O,P E F L,P D F G,P A B D,N B D G,N I J T,P I Q S,N I J O,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A M,k K D G,k J D Q,k K I F,k B F F,k E B B,k E F B,k A A F,k A A I,k G J K,k E I L,k G G J,k E F R,k K I M,k G J J,k B L E,k J F K,k A Q J,k J E J,k D B O,k K I O,k A L L,k J J J,k E D I,k K I Q,k E D D,k E R T,k J I G,k E B A,k E I R,k I G M,k I T T,k J J R,k F T G,k D A F,k D S L,k F R O,k J L F,k F E Q,k J E F,k I F Q]), ([N M Q R],[k A A J,k A A K,k J Q F,k A A I,k E I K,k B O I,k B L M,k B O J]),
  ([P E F L,P A B D,P J M O,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K I F,k B F F,k E B B,k E F G,k I J D,k B Q L,k B F E,k A K S,k D G R,k D J R,k D E K,k G I A,k G B A,k E J I,k A D K,k D A T,k D B A,k D B E,k G J I,k F K T,k F L A,k F L B,k F L D,k I D O,k I D Q,k E G A,k D D E,k D D I,k E K F,k K I R,k G R M,k E D R]), ([N F G L,P A B D,P D G K,P I M O,P G K M,P E K M,N E F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k A M D,k D S S,k E B B,k E F A,k D B D,k G I L,k D B F,k G J S,k F B M,k A G R,k G J D,k D K T,k G J L,k D D E,k E I T,k E J B,k E J D,k E J E,k G I J,k I Q M,k I S T,k E I I,k J K L,k I T M,k D O O,k G S D,k I O B,k G A I,k E S I]),
  ([P B D F,P D F O,P G L Q,P F G L,P O R S,P A B D],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k G A I,k A A I,k E F G,k E S I,k B A F,k B K M,k D J E,k I L M,k E J B]), ([P D J O,P E G L,P G L Q,P D E F,P F I L,P I L S,P D F M,P J M R,P O R S,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K D G,k K I S,k B F F,k A A F,k E F G,k F K M,k E F R,k A K S,k B J M,k B A I,k B T G,k D E K,k E A G,k B A B,k A D D,k E K E,k G A A,k G I T,k E Q F,k J I R,k E M K,k D F D,k I B R,k I R R,k I F K,k G G I])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N B D F,P O R S,P A B D,P G L Q,N M O Q,P F G L,P I L S,N D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K I S,k A E D,k D D G,k D D I,k D D J,k B F F,k E F A,k A A F,k B L M,k D K O,k E D S,k E G B,k D T S,k I L E,k A R K,k F Q F,k B F E,k E A L,k B L L,k A K Q,k I J D,k K I T,k B K D,k I J G,k D E J,k B A G,k D E K,k D M S,k E B G,k D B D,k B A B,k G A S,k A K L,k D D K,k D F F,k A J R,k A J T,k G J D,k F J E,k D B F,k K J D,k A J L,k J O A,k B A Q,k I A D,k I R J,k E K I]), ([N M O R,N D F I,P A B D,N M O Q,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k D I Q,k B F F,k E B B,k E F D,k A A F,k A A I,k B F T,k D R J,k E A F,k E D S,k E G B,k E I I,k D T S,k B Q L,k A R J,k B F E,k J J O,k E A L,k E F R,k E G O,k B A E,k I J D,k K I F,k K I T,k D I R,k B O D,k E E O,k B A G,k I J F,k I J E,k D J E,k D J R,k A T E,k A T K,k B O E,k A M O,k B E A,k E J I,k A T S,k E D B,k A Q J,k D D S,k D B O,k K J A,k K J E,k E J E,k E J G,k K J B,k I S T,k I T M,k J K L,k B B I,k G S B,k G S D,k G Q A,k D O O,k D E B,k G I Q,k I I S,k D B F]),
  ([N D F I,P A B D,P I M O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K J F,k B F F,k E F D,k A A F,k B F T,k B L M,k D K O,k E A F,k E G B,k D T S,k B F E,k E A L,k B A E,k I J D,k K I F,k K I T,k D I R,k B A G,k D J E,k D M B,k D M S,k E I L,k D B D,k A T E,k A T K,k B A B,k G I T,k I Q M,k A T S,k B T K,k D F D,k A M S,k E J D,k F D M,k E L E,k G F F,k E R A,k D D K,k G A S,k E K T,k I S J,k A J R,k B R M,k J J T,k I D I,k E E R,k I F K]), ([N G L Q,P F K O,P D F K,P I M O,N I J R,P J M O],[k A A A,k A A B,k A A K,k A A M,k J Q F,k K D G,k K I F,k E F D,k E F G,k E E Q,k E E R,k A K S,k J J O,k J J T,k B T G,k F Q L,k J E I,k J K E,k E Q D,k G T Q]),
  ([P A B D,P I M O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K J G,k B F F,k D S S,k E B B,k A A F,k B L M,k D K O,k D R J,k E A F,k E D S,k E G B,k D T S,k B Q L,k A I Q,k B F E,k A R J,k E I T,k E A L,k E F R,k B L L,k A K Q,k G J O,k K I F,k K I T,k E J I,k B A G,k I J F,k D E K,k D L M,k E I L,k D B D,k B A B,k B E A,k F B O,k F B Q,k F B R,k F B S,k F D D,k G I T,k D D K,k D D S,k E G A,k D M J,k A J R,k K J A,k E K F,k K J I,k G R K,k I K O,k I M B,k D T K,k J D I,k J E J,k E K D,k E K I,k G M M,k I A B,k I K S,k E I I,k B I M,k J I A]), ([P D F I,P I K Q,N I J O,P O R T,P A B J,P B D F,P F I O,N B J M],[k A A M,k J Q F,k K I S,k G E Q,k B Q L,k K E D,k E M E,k E E E,k J D G]),
  ([P O R S,P D E F,P B D I,P I M O,P D E L,P E K M,P B D F,N E G K,P D E G,P I K M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K I F,k B F F,k E B B,k E F D,k A A F,k A A I,k E F G,k I J D,k B Q J,k F Q L,k B Q L,k B F E,k E S M,k E F R,k B A F,k B O G,k J J O,k J J Q,k B B O,k D M S,k A L B,k D G I,k D M B,k K J J,k D S A,k B B M,k F D R,k F E A,k F E E,k A K M,k B Q R,k G Q Q,k G R G,k B T Q,k D I K,k J I A,k B R J,k B K D,k F S E,k A E Q,k E M A,k F A F,k G D L,k A L S,k I B L,k B T F,k G Q E,k G R R,k E D O,k E D R,k B G L,k B G M,k J G J,k D O O,k I M J,k K J K,k D I R,k G I J,k G E B,k I R I,k I Q O,k F R L,k E M G,k G Q J,k G A K,k G F Q,k E S I,k E D I,k I O B,k J I R,k E L Q]), ([N J R S,P D E L,N Q S T,N D I M,P I M O,N I J R,P M Q S],[k A A A,k A A B,k A A K,k J E I,k J E J,k E F D,k G Q J,k J J T,k D S D]),
  ([P I M O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K J J,k B F F,k D S S,k E B B,k E F D,k A A F,k B L M,k D I G,k D K O,k D R J,k E D S,k E G B,k D T S,k B Q M,k B Q O,k B Q S,k B F E,k A R J,k D K S,k E F R,k K F F,k I J D,k K I F,k G J D,k A L A,k I J F,k D M S,k E I L,k A K M,k B E A,k F D T,k F E A,k B R J,k B T Q,k A E O,k F R K,k F S E,k K J L,k E I I,k B I I,k E T E,k J G R,k K J M,k E M G,k G F S,k G G A,k J K B,k G R J,k D S D]), ([N O R S,N D J R,N M O Q,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K J O,k B F F,k E F D,k E G B,k E I I,k D T S,k E D D,k B F E,k J K E,k I J D,k K I F,k D G R,k D M S,k E E R,k G B S,k G J B,k G T B,k D B F,k I I A]),
  ([N D J R,P B D F,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K J O,k B F F,k E F D,k A A F,k A D K,k A A I,k B L M,k E A F,k E G B,k D T S,k B Q L,k D T G,k E D D,k B F E,k E A L,k B L L,k B A E,k I J D,k G I S,k G J A,k D J E,k D M B,k D G R,k D M S,k E B G,k D L M,k G S L,k G B S,k G J B,k I Q G,k G T D,k B Q O,k D B F,k K J Q,k A R I,k E J E,k A M D,k F R B,k D D A,k I T M,k J J O,k B B I,k E E O,k I F L,k K J B,k A G M]), ([P B D F,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K J O,k K J R,k B F F,k E F D,k A A F,k A D K,k D K O,k E A F,k E D S,k E G B,k D T S,k D T G,k E D D,k A L L,k B F E,k E A L,k A K Q,k B A E,k I J D,k K I F,k G I S,k G J A,k B T G,k D E K,k D J E,k D M S,k D L M,k E Q D,k G J B,k A R K,k A D M,k B Q O,k D B F,k E J D,k E J F,k E K J,k A M D,k I O R,k I R I,k J J J,k I R F,k E B K,k J K B,k D E B,k B M K,k E E R,k I S M,k G O Q]),
  ([P O R S,P G L Q,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K J O,k K J S,k B F F,k E F D,k A A F,k E D S,k E G B,k D T S,k D T G,k E D D,k B F E,k E G O,k K F F,k F R B,k K I F,k G J K,k I J E,k K I T,k J J O,k D D E,k D B D,k B O D,k G I S,k B O E,k D L M,k E D B,k G J O,k K J E]), ([P G L Q,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K J O,k K J S,k K J T,k B F F,k D K O,k E D S,k E G B,k D T S,k B I G,k E D D,k E I B,k B F E,k A K Q,k K F F,k I J D,k B F K,k K I F,k G J K,k D E K,k K I T,k D G R,k D M S,k E F T,k E I D,k D D E,k D B D,k G B T,k G J B,k E K D,k I M B,k D B F,k I A B,k J O A,k A E M,k I D I,k E K T]),
  ([N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K J O,k K J S,k K K A,k B F F,k E F D,k A A F,k B L M,k E A F,k E D S,k E G B,k D T S,k D T G,k E E Q,k B F E,k E A L,k E G O,k B L L,k B A E,k K F F,k I J D,k K I F,k J J O,k B A G,k I J E,k D M B,k K I T,k E B G,k E E R,k F R B,k B A B,k D B D,k J J T,k J K E,k G I S,k G I T,k D L M,k B T K,k F I E,k I Q G,k D D I,k A M S,k E Q Q,k E R A,k J J G,k I S G,k I S I,k J L D,k E B T]), ([N D F I,P D E F,P G O Q,P K M R,N F K Q,P I O Q,N G L Q,N J R S,N B D F,N Q S T,P L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K I S,k B E O,k A E D,k D D I,k D D J,k A A F,k A A I,k E F G,k I M E,k A S A,k I Q Q,k A K S,k B A F,k D E G,k D M B,k I J A,k E M L,k D O A,k E B L,k G A S,k F J J,k D F G,k E I Q,k G I B,k J I E,k B S O,k I L S,k I F J,k F D I])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P D E F,P L O Q,N J R S,N D J O,N Q S T,P G O Q,N D R S,P K M R,P I O Q,N G L Q,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k B E O,k E E R,k B F F,k D K F,k D S S,k E B B,k E F B,k E F D,k E F F,k A A I,k E F G,k B F E,k F B M,k B L G,k B L J,k F Q G,k A K S,k B A F,k D L B,k D D K,k I J A,k G I F,k I D G,k B D F,k B R A,k D D F,k K K D,k E D R,k G I G,k I K L,k J E G,k E J K,k F B R,k D E F,k K B S,k F J I,k J I E,k B F T,k B I K,k D L R,k I D E]), ([P J M O,N J R S,P A B D,N D J O,N B D F,N D R S,P K M R,N G L Q],[k A A A,k A A G,k A A J,k A A K,k K K B,k K I F,k A A I,k E F G,k J I G,k F M G,k E E T,k E I E,k E I R,k A Q M,k K K E,k D A T,k D B D,k I D M,k K I T,k E B E]),
  ([N D E F,N K R S,N Q S T,N J M O,N G L Q,P A B D,N J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k E E R,k E B B,k E F B,k A D K,k D A T,k D B E,k E F G,k J S S,k F L B,k A K S,k B A F,k G J I,k J E G,k I J A,k I D M,k I D O,k D J S,k E B E,k D G B,k E J I,k J E D,k G A R,k D E A,k G I D,k G M F,k I F S,k D S K,k E B A,k J K F]), ([P L O Q,N J R S,N D J O,N Q S T,P D E F,N D R S,P K M R,N G L Q,N B D F,N K R S],[k A A A,k A A B,k E F B,k J K G,k E E T,k E I E,k K K E]),
  ([P D J R,N Q S T,N B D F,N G L Q,P A B D,P K O R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K D G,k K I S,k K K B,k E E R,k B F F,k D S S,k E B B,k E F D,k E F G,k A L L,k B O G,k B F E,k A K S,k B A F,k B J B,k B J M,k B T G,k D E K,k I J A,k F M O,k E Q D,k A E M,k E K D,k E K J,k B D F,k E K T,k J J D,k J J J,k E D R,k J K B,k K K F,k B F L,k K K G,k F B M,k G I A,k K K I,k D L D,k D M M,k E B M,k I J Q,k G M A,k I J T,k E E K,k D D M,k D D I,k G L S,k I D F,k A T Q,k J E G,k F B R,k D L M,k D L R,k D L T,k F I B,k I D E,k J E L,k J G B,k J J A]), ([N J R S,P O Q S,N E F L,N D J R,N B D F,P L Q S,N F J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K D G,k K K B,k I R K,k E F B,k A A F,k A A I,k E F G,k J I G,k D D M,k D M L,k G M A,k G T S,k D M M,k J J R,k J L Q,k F Q O]),
  ([P L O Q,P F L M,N D J R,P O Q S,N B D F,N F J S],[k A A A,k A A B,k A A J,k A A K,k A A M,k I S D,k E F B,k A A I,k E F G,k D D L,k J J R,k G T S,k F Q O,k J L Q]), ([P K M R,P F L O,P D E F,N D J R,P L Q S,N B D F,P I Q R,N O R S,P I L O,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K K B,k D S S,k E B B,k A A F,k A A I,k E F G,k B B D,k B A F,k B J D,k F Q O,k B A G,k D M B,k B A B,k G S L,k D D K,k I O K,k I R B,k G T O,k J D T,k D M I,k I K E,k I K F,k G S M,k E E L,k D D I,k G T T,k G T M,k D D M,k A T Q,k I R O,k I R S,k J E T,k E R S,k G S O,k G T L,k B T O,k D L R,k E Q J,k F S Q,k J G J,k I M F]),
  ([P D F I,N E F I,N K M R,P L Q R,P F I K],[k A A A,k A A B,k K D G,k E F J,k G J O,k A K S,k J D K,k G I G,k D L Q]), ([N D F I,N D K O,N G L Q,N B D K,N A D F,N O R S,N F J R,P I L O,N F J S,P L Q S,N B D F],[k A A G,k A A L,k B T A,k A A F,k I Q K,k I S B,k B G R,k E E L,k I J E,k G E J,k D G T,k B S I,k F R R]),
  ([P F L Q,P D E F,N O R S,N D J R,N G L Q,P L Q S,N B D F,P O Q S,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k J Q F,k K D G,k K K B,k A S O,k F D L,k B Q B,k B Q D,k B F F,k D S S,k E F D,k A A F,k E F G,k E E Q,k A S R,k B F E,k J K E,k D M L,k B A F,k I A A,k I O A,k B A G,k D M B,k I J A,k D D L,k B A B,k G S L,k B D F,k D D K,k I R A,k I R B,k I R K,k E D O,k G T Q,k E B M,k D D O,k B L E,k K K M,k B L D,k I O F,k J K B,k F D G,k A J S,k G I T,k E S E,k B T K,k D M J,k F T D,k F T J,k I B E,k K K Q,k G T M,k A T Q,k J D K,k G J O,k D L M,k E Q J,k F T L,k J G R,k I M I]), ([P D E F,N Q S T,N O R S,N B D F,P A B D,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K K B,k E E R,k B F F,k E B B,k E F D,k A A F,k A A I,k E F G,k B Q L,k E E Q,k B F E,k F B M,k J K E,k E F R,k A K S,k B A F,k D L D,k K K J,k B A I,k G I A,k D M B,k I J A,k G I F,k B A B,k D M L,k G S L,k B D F,k D D F,k D D K,k I O K,k E D O,k I Q E,k G T Q,k J D T,k E E T,k K K K,k K K R,k B L E,k B T M,k D D M,k B L D,k E Q R,k K K L,k D M M,k E B M,k G M A,k G M L,k G T T,k K K M,k E R T,k E E L,k F T D,k F T K,k I J K,k I K E,k F T L,k F T M,k D L M,k D M J,k K K O,k I B E,k K K Q]),
  ([N Q S T,N B D F,P A B D,N O R S,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k K I S,k E E R,k K K S,k B F F,k E B B,k E F D,k E F G,k D A T,k D B D,k D B E,k B F E,k J K E,k A K S,k F L B,k F L D,k K K J,k D E K,k A D R,k G J I,k I D M,k I D O,k D J R,k E B E,k E J I,k J D Q,k K I T,k D E A,k K I G,k G M F,k D S K]), ([N K M R,P F L O,P L O R,P O Q S,N B J M,P D E F,N F K O,P D F I,P I L O],[k A A A,k A A B,k A A M,k K D G,k I O E,k B A R,k J D J,k B F F,k D S S,k G I T,k G J O,k B F E,k B T K,k D F D,k D M J,k D L M,k J K D,k E Q J,k G D O,k J G R,k I M G]),
  ([N F I K,P M R T,P K M R,P D E F],[k A A A,k A A B,k A A K,k B F F,k D S S,k D S T,k B F E,k J G D,k D L M,k F B S]), ([N L O Q,N B D F,N O R S,N G L Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K K B,k K K T,k D K F,k E B B,k E F B,k E F G,k K I F,k I J B,k A K S,k B A F,k B T I,k G M G,k I K B,k J S S,k I J A,k A A S,k B F L,k D D K,k G J I,k E B M,k G L T,k I J T,k D D I,k A I Q,k G L S,k E J I,k D E A,k G M F,k D S K,k E E J,k E E L,k I D O,k J M B,k J D D,k D A T,k E M B,k G I A,k D M M,k K L A,k F Q O,k K L B,k G G M,k D L R,k D L T,k F I K,k J F A])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P D F I,N E F I,P L O Q,P Q S T,N G L O,P D E F],[k A A A,k A A B,k A A J,k A A K,k A A L,k K D G,k K I S,k A G J,k K I F,k D L L,k D Q J,k A A I,k E F G,k G L S,k I J R,k A K S,k D M A,k B F L,k G I G,k D L R,k D L O,k K B S,k F I J,k J D S,k F Q M,k F E O,k J E S,k J I S,k E E M,k J F T]), ([P D E F,P F I K,N D J Q,P Q S T,P L Q R,P L O Q,N G L O,N B D F,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K I S,k K I F,k E F B,k A A F,k A A I,k E F G,k D M D,k I J M,k F R F,k I K B,k A K S,k B A F,k E D K,k D D K,k G G M,k I J A,k K L E,k E B L,k D D I,k D D J,k F Q A,k F Q B,k I L A,k I L J,k I Q Q,k E B Q,k F D F,k K I E,k J J B,k J J I,k E G G,k F I O,k J I S,k D M I,k J L R,k F D K,k E D M,k I R M]),
  ([P F I K,P Q S T,N D J Q,P L Q R,P L O Q,N G L O,N B D F,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k K I F,k K L F,k E F B,k A A I,k E F G,k J S S,k D A T,k D B A,k J J R,k G J I,k F L S,k I D M,k E B E]), ([P E F G,P D G L,P A B D,P I K M,P Q S T,N G L Q,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k K I F,k E B B,k E F D,k A A F,k B L O,k D E M,k F L B,k F L D,k A D R,k J G D,k J S Q,k D S J,k D S O,k J L I,k J L S,k J F K,k I A L,k E K J]),
  ([N B D F,N O R S,N G L Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k J Q F,k K D G,k K K T,k K L D,k B F F,k D S S,k E B B,k E F B,k E F D,k A A I,k E F G,k E E Q,k K I F,k B E T,k B F E,k B L G,k F Q G,k J J R,k J J S,k A K S,k D E M,k D D K,k B J D,k F I R,k B J G,k E K F,k K L G,k A J E,k A T J,k D L M,k D S T,k A I Q,k E J I,k D D T,k K L I,k D A T,k A G I,k F B R,k G I A,k K L B,k G I D,k J D S,k A T O,k D Q Q,k D D L,k K I D,k K I E,k J F K,k G Q T,k J L I,k D M O]), ([N Q S T,N D F K,N O R S,P A B D,N G I K,N K M R,N G L Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k K D G,k D J L,k E E R,k K K T,k E F J,k B F F,k D S S,k E B B,k E F B,k E F D,k A A I,k B A E,k A D K,k A K S,k B F E,k E I T,k J K B,k J K E,k J J R,k D J E,k G I A,k D J R,k D I R,k E J D,k E J E,k D M M,k E J I,k I Q G,k I T K,k D E A,k E B G,k I Q T,k G K F,k E E L,k I M T,k E S E,k A D I,k F T A,k F S S,k G R T,k D E R]),
  ([P I K M,N O R S,P A B D,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K K B,k K L J,k B F F,k D S S,k E B B,k E F B,k A A I,k E F G,k I J D,k K G K,k B F E,k E I T,k B A F,k D J R,k D I R,k D J A,k D J E,k E J I,k A T F,k E J D,k E J E,k D E A,k E J F,k I Q F,k I S S,k J J R,k K L K,k K I F,k G M F,k I J S,k E E J,k E B G,k J L L]), ([N K M R,P L O R,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k J D J,k E F J,k E F B,k A A I,k B A F,k J J R,k I J A,k E B M]),
  ([P M R T,P K M R,P B D F,P A B D],[k A A A,k A A B,k A A K,k A A L,k E F G,k B A F,k E R R,k D J E,k F S M,k E J E,k D J K,k I T D]), ([P Q S T,P B D F,P L Q R,P A B D,N I K M,N O R S,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K K B,k K I F,k D S S,k E B B,k A A F,k A A I,k E F G,k D J F,k I J Q,k E I T,k B A F,k E J D,k E E L,k I J A,k I O K,k K L M,k E B L,k K L O,k J M B,k E E J,k J D S,k D I S,k I Q J,k I Q L,k J L S,k E B S]),
  ([P L O Q,N E F O,N Q S T,N F J R,N M R S,P G I K,N E F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k I O L,k A A F,k A A I,k E F G,k J E A,k A K S,k B A F,k D L O,k I J A,k D O A,k E B L,k G G O,k I Q J,k D B G,k J L Q,k A M F,k E E T,k I Q E]), ([P K R S,P K M R,P B D F,P A B D],[k A A A,k A A B,k A A K,k A A L,k A A M,k E F G,k B A F,k B J D,k D J E,k E R S,k E J E,k F S M,k I T F,k D J K,k B B B]),
  ([P I L O,P D G L,P B D F,P A B D,N O R S,P F I L],[k A A A,k A A B,k A A J,k A A K,k A A L,k K K B,k A A I,k E F G,k I J T,k B A F,k E R T,k D J E,k F T A,k E J D,k I Q K,k I R B,k E E L,k G K O]), ([P K M R,N O R S,P A B D,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K L J,k K L L,k D S S,k E B B,k A A I,k E F G,k E E Q,k A D K,k E I S,k K L S,k D S T,k E B E,k E I T,k A K S,k B A F,k F Q O,k D I O,k G G M,k G I A,k D J E,k I J A,k K L Q,k E J D,k E E R,k I O L,k J E Q,k D I T,k D J S,k E J I,k D E A,k K L T,k E B M,k I R A,k K L R,k A O F]),
  ([N O R S,P A B D,N G L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k J Q F,k K L J,k K L L,k K M A,k D S S,k E B B,k E F G,k E E Q,k K L M,k E I T,k B A F,k J D K,k E G S,k I J A,k D I T,k D J S,k K L T,k E J I,k D E A]), ([P B D F,P O R S,P L Q R,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K I S,k K K B,k B F F,k D S S,k E F B,k E F G,k B O G,k B F E,k E I T,k F R G,k B A F,k F R B,k J M D,k D I R,k B M Q,k D J E,k I J A,k K L O,k I J S,k E J E,k E B M,k I J T,k D I T,k J D K,k J D M,k I S S,k J L M])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P A B D,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K K B,k K M B,k E B B,k E F B,k E F G,k E E Q,k B O G,k F R G,k A K S,k B A F,k K M D,k B O M,k F R B,k B M Q,k I J A,k B O L,k I K B,k J S S,k E B M,k F Q O,k D D K,k G J I,k I J T,k G L T,k D D I,k A I Q,k G L S,k E J I,k D E A,k G M F,k D S K,k I D O,k D A T,k G I A,k D M M,k G M A,k D D M,k I M K,k I O G,k J I A,k J L M,k J M E]), ([N K M R,P L Q R,P B E G,P D E L,P D E F,P F G L,P L Q S,P B D F,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K I S,k K K B,k E F J,k B F F,k D Q J,k E F B,k E F D,k A A I,k B O G,k B A F,k B F E,k J K B,k J J R,k B A D,k D J E,k I J A,k D O R,k B A B,k A O K,k I J Q,k I K E,k A G T,k B J O,k E R T,k F B I,k F R B,k J J J,k A D I,k G D K,k J K E,k E S Q,k F E O,k F S T,k B T D,k I Q B,k I Q D,k J D T,k D R S,k B T S,k K M B,k I J K,k G K E,k A A O,k F T I,k I Q T,k B R Q,k D I R,k I Q G,k D Q L,k E B G,k G D S,k F S R,k J D K,k D O B]),
  ([N L O Q,P J M O,N O R S,P B D K,P K M R,P F G L,P D E L,N E G L],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k K K B,k K I F,k D O R,k A A I,k E F G,k E I R,k F B I,k B A F,k J I G,k A F T,k D A J,k B S J,k E R M,k E M G,k I Q B,k G F S,k D R S,k G M J]), ([N F J R,P G Q S,P D E O,N Q S T,P L O Q,N M R S,P F G L,P G L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k K D G,k I Q A,k A A I,k E F G,k G J M,k J L Q,k A K S,k D S E,k B T G,k G O M,k G T E,k I R G,k E Q D]),
  ([N F I L,P L O Q,N K M Q,P D E G,P D E F,P L Q T,N J R T,P G O Q,P F G O],[k A A A,k A A B,k A A G,k A A J,k I K L,k B F F,k D S S,k E B B,k E F B,k A A I,k J F M,k B F E,k J J R,k F B R,k F D T,k D L O,k D M S,k J B S,k F M S]), ([P J M O,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K K B,k K I F,k K M E,k B F F,k E B B,k E F D,k A A F,k A A I,k B I S,k E F G,k E E Q,k B O G,k E E R,k A A Q,k B Q M,k B Q O,k B Q S,k B Q T,k E F R,k F B I,k A K S,k B A F,k F R B,k F B M,k A L B,k A F T,k G I A,k G I B,k D J E,k D M B,k I J A,k D L D,k A K M,k A Q D,k B R M,k B T S,k D O Q,k D Q D,k G I F,k B R J,k A Q B,k D Q I,k A D E,k B E M,k B R A,k E E S,k K M F,k F Q O,k K M G,k A R F,k B L G,k K M I,k A O E,k A O S,k A J Q,k E Q O,k E Q Q,k E S S,k J I E,k J I F,k D M R,k D Q E,k D S E,k E S R,k G Q D,k G B O,k B R F,k A J B,k K M J,k F Q B,k I S I,k D O A,k G Q G,k F R K,k G B Q]),
  ([P F I L,P L Q S,P L O Q,P K M R,N A B D,P A E G,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k B F F,k E B B,k E F B,k E F D,k E F F,k B Q O,k B Q T,k E F G,k D J F,k I J T,k B F E,k B L J,k A K S,k B A F,k A T D,k G I G,k I J A,k D O A,k E R B,k F R K,k F R S,k G G O,k E B E,k B G D,k E T B,k I Q F,k F O T,k E O D,k E O E,k J K G,k J E F,k J F K,k G Q F,k J L I,k D S E]), ([N I L Q,N O Q S,P D E O,P L Q S,P K M R,N J R T,P A D F,P D E G,P B D G,N F I L],[k A A A,k A A B,k A A G,k A A K,k D I T,k D L Q,k D S S,k E B B,k E F D,k I K K,k E F G,k A I Q,k A L T,k E M T,k F S B,k B D G,k J I T,k G B B,k E L T,k J Q M,k G B O,k J F L,k G Q D,k J L O,k D S E]),
  ([P F J R,N G I Q,P L Q S,P L Q T,P K M R,N F I L,N A B D,P L O Q,N E G O,N E F O,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k E B B,k E F B,k A A F,k A A Q,k B Q M,k B Q O,k B Q T,k A A I,k E F G,k B B L,k B R L,k A K S,k B A F,k B J D,k G I B,k G I F,k D A J,k D J E,k D M B,k D O Q,k B R A,k E R M,k A J Q,k F A K,k E S S,k J J D,k I S F,k J K G,k B M O,k D M R,k D Q E,k J I E,k E S R,k K M J,k A J B,k B S T,k B R F,k K M M,k B F I,k J E G,k J J E,k E S T,k D S E,k G Q B]), ([N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K M E,k K M K,k E B B,k A A F,k A A I,k E F G,k E E Q,k A A Q,k B Q M,k B Q O,k B Q S,k B Q T,k A K S,k B A F,k F B M,k G L J,k G L K,k G I B,k I J A,k D L D,k B R O,k A Q D,k B T S,k D O Q,k D Q B,k D Q D,k B D F,k G I F,k I J Q,k B R A,k D O R,k K M F,k F Q O,k K M L,k K M O,k I O K,k I Q A,k J D S,k D L O,k G G M,k K L B,k J L S,k D Q I,k K M I]),
  ([N F J R,P L Q S,P L O Q,P D E G,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K M Q,k E B B,k A A I,k E F G,k B Q L,k B E R,k F E L,k I O K,k A K S,k B A F,k B O B,k I Q E,k J D S,k D E K,k I J A,k I Q D,k A S B,k D O A,k J A E,k B D D,k F E A,k G G O,k B I A,k D F G,k D L B,k E B E,k F E F,k E L F,k F A G,k F B M,k J D Q,k B D G,k B R L,k B Q M,k J E G,k K I G,k E K I]), ([N I L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k K M Q,k E F G,k B D G,k B A F,k B D I,k I J A]),
  ([P L Q S,P D E G,P L O Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K M S,k K M R,k B F F,k E B B,k E F B,k A A I,k E F G,k B G S,k B I E,k F O D,k B F E,k J J R,k B A F,k F O G,k B I B,k D A J,k D M B,k E R M,k A M S,k J E G,k F D T,k F G J,k D M S,k D O A,k A G F,k B B S,k F M S,k F D Q,k B F T,k J B S,k D O D,k J I E,k I S E,k B I K]), ([N E G I,N J R S,N Q S T,P L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K I S,k B F F,k E F B,k E F D,k A L T,k A A I,k E F G,k B F E,k B L G,k J J R,k B A F,k D L M,k D M S,k I J A,k F O R,k F M S,k D O A,k B F T,k J B S,k D O D,k J I E,k F O E,k E I D]),
  ([P F J R,P D E G,P L O Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K M Q,k K M S,k K M T,k E B B,k E F B,k A A I,k E F G,k B E R,k B G S,k D S D,k E A T,k J J R,k A K S,k B A F,k F E M,k F O G,k G I B,k D A J,k D J E,k I J A,k A O R,k E R M,k A O K,k D B J,k K O A,k E M M,k F D T,k G G O,k J D S,k E B E,k A Q F,k B D D,k D Q R,k F E Q,k B S R,k B T R,k D F G,k J L F,k E L F,k J E F,k B R T,k G Q E,k I F O,k E T B,k A F D,k F R K,k F A G,k E J D,k D L B,k G A S,k I K J,k F I B]), ([P D E G,P L O Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K M Q,k K M S,k K M T,k K O B,k E B B,k E F B,k A A I,k E F G,k B E R,k B G S,k D S D,k E A T,k I O K,k B M S,k I R A,k J J R,k A K S,k B A F,k F E M,k F O G,k J D S,k B M R,k B T G,k G I B,k I J A,k A O R,k B D D,k I Q D,k A O K,k D O A,k E B R,k A Q F,k D L B,k B T T,k G G O,k J L F,k D B Q,k E Q G,k E B E,k G T A,k B T L,k E R F,k E Q D,k I F O,k J E F])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F J R,P I K M,P E G L,N G L O,P K Q S,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k K M Q,k E B B,k E F B,k A A I,k B F A,k I I J,k I Q D,k I O K,k J J R,k D A F,k D G A,k F S L,k G A R,k E R J,k F E Q,k J E F,k I F R]), ([N I J R,P E F K,N G L O,P I K M,P E G L,N J R S,P K Q S],[k A A A,k A A B,k A A G,k A A J,k K D G,k K I S,k K M Q,k J E F,k E F B,k A A I,k J D Q,k B E Q,k B F A,k I F R,k I G O,k J A S,k F M I,k J J R,k G J G,k B M R,k D B O,k G A R,k E M R,k D G A,k F L O,k I L R,k B S K,k F D I]),
  ([P I K M,P K Q S,P E G L,N G L O,P A B D,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K I S,k K M Q,k K O E,k B F F,k D K F,k E B B,k E F B,k A A I,k E F G,k B F A,k F A M,k B F E,k A K S,k B A F,k F Q G,k J J R,k A D L,k D E K,k D A J,k D J E,k D D T,k E R M,k E J D,k I A M,k D D K,k A E M,k E K T,k I D G,k I F I,k K O F,k E J K,k E R K,k F L B,k D E F,k D A F,k D A T,k F J G,k F D I,k I L R]), ([N I L O,P E G L,N Q S T,P A B D,P L Q R,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K I S,k K M Q,k K M S,k E B B,k E F B,k A A F,k A A I,k E F G,k B F A,k F A M,k I I J,k F O B,k A K S,k B A F,k F M I,k F Q G,k J J R,k A D L,k D G S,k E B L,k E B R,k B T G,k D E K,k D J E,k D B O,k D D T,k G B A,k J L F,k A A S,k A I E,k I A M,k F G A,k K O G,k E L T,k A E M,k D S T,k E B E,k E K T,k G B K,k I D M,k D G A,k D A T,k I Q D,k G G M,k E J D,k D L O,k D D K,k F Q A,k I D G,k E I Q,k I F I,k J I E,k F D I,k I L R]),
  ([P L O Q,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K I S,k K M Q,k K O D,k B F F,k D K F,k D S S,k E B B,k E F B,k E F D,k A A I,k E F G,k B E R,k B Q O,k D B F,k D B G,k B F E,k B L G,k B M S,k F M I,k A K S,k B A F,k F M B,k I I K,k B M R,k D B O,k D J E,k K O I,k A I D,k F Q B,k J D S,k F G A,k E J K,k F L B,k I O K,k D E F,k D A T,k E J D,k F J I,k F B R,k D D I,k B F T,k K B S,k D L R,k J I E,k F I J,k E I D]), ([P I J R,P D E F,P O Q S,P F J R,N I M O,N G I O,N F G L,N L O Q,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K K B,k B F F,k D A S,k D I F,k E B B,k E F G,k B F E,k E R Q,k A F S,k F B A,k F D T,k F G J,k F M Q,k B A F,k J I G,k A F R,k B S A,k D M S,k D O D,k D O E,k D D E,k D G I,k D J E,k I J D,k A F L,k E J D,k J E M,k E L S,k B Q S,k J J A,k I S E,k G L Q,k J G B,k D R R]),
  ([N E F G,P F J R,N Q S T,N J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K I S,k K K B,k K M Q,k K M S,k K O J,k E B B,k D A T,k E F G,k B A O,k B O G,k B F A,k E I R,k A K S,k B A F,k B J M,k J I G,k G I A,k D J E,k D M B,k F M O,k I J M,k I J Q,k E M L,k B F L,k A M D,k B S M,k K O K,k J E G,k J E K,k D S D,k B D R,k A R G,k B D Q,k G L Q,k D L G,k B Q S,k G L R,k E J D,k D D E]), ([P E F G,N J R S,N Q S T],[k A A A,k A A B,k A A G,k A A J,k K D G,k K K B,k K M S,k K O J,k E B B,k E I R,k F A G,k F B M,k F L B,k J I G,k A D J,k D B D,k J E G,k J S S,k E A T,k G L M,k B B F,k A Q S,k I E T,k D B S,k A I G]),
  ([N J R S,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K K B,k K M Q,k K M S,k K O J,k K O M,k B F F,k D S S,k E B B,k E F G,k B F A,k E I R,k D A T,k K O L,k B F E,k A K S,k J I G,k D J J,k I O K,k I R L,k G L J,k I J M,k I J Q,k J E G,k J E K,k I F L,k I F M,k D S D,k B D R,k D K A,k D O E,k D B F,k D B I,k A R G,k B D Q,k G G O,k G L K,k G L Q,k D L G,k E B E,k B Q S,k G L R,k G J G,k E J I,k D D E,k D E E,k E I T,k E J E,k D I R,k I J S,k I Q F,k I S S,k D Q L,k D Q M,k J K D,k J L M,k B K G,k D Q F,k B K I,k G S E]), ([N J M O,P F I O,P B D F,P A B D,P D G O,N G I O,N K M T,N K M R,P O Q S,N G I K,P D E G],[k A A A,k A A B,k A A L,k A A M,k K D G,k E J A,k A K D,k E B F,k B F F,k D J F,k G L K,k A G O,k B F E,k E J E,k G J G,k D I R,k I J S,k D Q L,k D Q M,k J K D,k J L M,k I T K,k D Q F,k G R S,k G S E,k F T A,k E S E]),
  ([N I O Q,N K M R,P O Q S,N G I K,N F J R,P D E G,P A B D,P B D F,N G I O,N K M T,N G I Q],[k A A A,k A A B,k A A M,k K D G,k K I S,k K K B,k E B F,k D K A,k D O E,k E D J,k B D Q,k B F F,k D S S,k E B B,k E F D,k B O G,k A G O,k I R B,k B F E,k E I T,k E J I,k G G K,k J A A,k G J G,k D I R,k D J D,k D E E,k E J E,k D D S,k K O Q,k A G R,k E R T,k F R B,k F T A,k G K G,k G K J,k D Q F,k D R M,k G R S,k I Q G,k I T K,k D Q L,k J K D]), ([P I K M,P B D F,P A B D,P O Q S,P D E G,N F J R,N D J Q,N D J O,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K K B,k B F F,k D Q J,k D S S,k E B B,k A A I,k E F G,k I J D,k B Q L,k K G K,k B F E,k G J F,k E I T,k B A F,k D J R,k D M S,k D I R,k D J A,k D J E,k E J I,k F E A,k G J B,k G M R,k G R L,k I Q F,k A T F,k E J E,k E D O,k E J F,k I S S,k K O R,k B I M,k I Q Q,k J D F,k J I A,k A T I,k G K A,k D J M,k D Q F,k J K D,k E S E,k F Q E,k I T K,k F T A,k J A I,k G R S,k D E E]),
  ([P I O Q,N I M R,P O Q S,N I K M],[k A A A,k A A J,k A A K,k A A M,k J F A,k A A I,k E F G,k J D L,k F Q O]), ([P B D F,P A B D,P D E I,N F J R,P O Q S,N I M O,P D E G,N D J Q,N D J O],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K I S,k K K B,k K O S,k A A I,k E F G,k B O G,k E B E,k I R B,k A K S,k G G O,k D O D,k I O M,k K O T,k D O E,k I J M,k I O O,k E R T,k F R B,k F T A,k D R A,k G K I]),
  ([P F G O,P B E G,N D J R,N G K O,P A B D,N I M O,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K D G,k K I S,k K K B,k G L D,k G T J,k B F F,k A A I,k E F G,k G M K,k G J K,k G L R,k B O G,k B F E,k A K S,k D I A,k E R T,k F B I,k F R B,k G G Q,k A F E,k F T B,k F T D,k D Q F,k E E D,k E B E,k D E F,k G E G,k G D S,k I A Q,k I B E,k D Q L]), ([P A B D,N F G L,N E F G,N D J R,N I M O,P F G M,P O Q S,N F J R,N D J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K D G,k K K B,k A M E,k D E T,k K A E,k B F F,k D S S,k E B B,k A R O,k A R Q,k A A I,k E F G,k D B F,k B F E,k A M I,k I B F,k A K S,k B B M,k D B I,k A L D,k D K T,k K Q A,k D D E,k D D I,k F G K,k G G Q,k G O A,k G T G,k E B E,k G J O,k D L M,k E L B,k B R M,k K Q B,k D L G,k J A D,k J B G,k J G J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N B D F,N G I M,P I K M,P J R S,N A B D,P A E F,P F L O,P F G K,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K D G,k K I S,k K K B,k K M Q,k B R A,k B R B,k B R D,k K F F,k B F F,k D A S,k D S S,k E B B,k A A F,k B Q S,k A A I,k B R I,k B O G,k G J O,k G M A,k B E J,k B F E,k E R Q,k E Q G,k F G K,k E F R,k F A B,k F B I,k F R B,k D L M,k J D T,k A M E,k D L E,k A L B,k G T F,k G T T,k E E D,k F R J,k F S D,k G L E,k A K M,k B D J,k D R S,k G D L,k E M G,k B R J,k J G L,k G K S,k G F Q,k G F T,k D M Q,k J D R,k J A G,k G R I,k B B G]), ([N K O Q,N B J R,N Q S T,P B D G,N I J T,P K O R,N D K O,P D E L,N G K O,N G I K],[k A A M,k K M Q,k G R G,k D K D,k E B G,k D S D,k G F O,k B G K,k J B F,k J G J]),
  ([N B J M,P D F I,P F G K,N Q S T,P D E G,P D E F,N F K O,N G I K,N E O Q,N O R S,P D E L,N I K O,P B D I],[k A A A,k A A B,k A A G,k A A K,k A A M,k J Q F,k K M Q,k K M S,k K O J,k K O O,k D S E,k B B T,k D M T,k A E B,k B F F,k D I F,k E B B,k B F T,k E B E,k E F G,k B F A,k B G T,k J I I,k B F E,k A E G,k A F K,k F B M,k F E A,k B D L,k G D L,k G E B,k A F T,k F A B,k F B B,k D L F,k G G S,k G K S,k G K T,k D L M,k I J I,k B S J,k A L O,k D M M,k A R E,k D R S,k G S K,k E M G,k K Q D,k D S D,k I M F,k K L A,k B R E,k J G J,k I O I,k J B F,k D K B,k G F O]), ([N F I K,N O R S,P D E L,P F G K,N Q S T,P D E G,P D E F,N G I K,N E O Q,P B D I,P B D G,P B D K,P A D F],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k K D G,k K K B,k K O J,k K O O,k B F F,k D A S,k D I F,k D S S,k A A I,k E F G,k B K R,k B F E,k E R Q,k A E G,k A K S,k B K S,k D I R,k D L M,k J D T,k F A B,k G I A,k E O A,k F S B,k G I S,k G S K,k D M M,k E M G,k I J J,k A G E,k E E D,k G F T,k K Q F,k I O J,k J D R,k K Q G,k A G A,k A G B,k G L Q,k I M T,k D R S]),
  ([P K O Q,N O R S,P B D I,P D E L,P I K M,P G L O,N G I M,N I J T,N F J R,P F I K,P O Q S],[k A A M,k K D G,k K K B,k A T G,k I Q F,k B Q B,k G J O,k A T F,k J K D,k I Q T,k A E D,k F Q E,k J A F,k D R S,k G K E,k G L Q,k G D K,k F B I]), ([N O R S,P B D I,P D E L,N Q S T,N G I K,P F G K,P D E G,P D E F,N E O Q,P B D G,P B D K,P A D F],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k K D G,k K K B,k K M Q,k K O J,k K O O,k D S E,k A B O,k K Q I,k B B J,k B F F,k E B B,k E F D,k A D O,k A A I,k E B E,k E F G,k B F A,k A S E,k B F E,k E Q K,k G J G,k B A F,k F O J,k D J R,k D M S,k A M G,k D A J,k J B A,k E T A,k G J B,k E R M,k B D K,k K Q J,k E D L,k D M J,k D Q L,k A T I,k I J S,k I Q G,k I Q Q,k F B I,k J K E,k A F T,k D S D,k B S J,k G Q L,k E M G,k G F R]),
  ([N G I K,P D E G,P F G K,N Q S T,P D E F,N A B D,N F G L,P A E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J Q F,k K D G,k K I S,k K K B,k K M Q,k K O D,k K O O,k B F F,k E B B,k A R O,k A A F,k B Q S,k B Q T,k A A I,k E B E,k B Q L,k B R I,k B O G,k B F E,k E Q G,k E F R,k F A B,k D M S,k A M E,k A L B,k G T E,k I B F,k F E A,k G J B,k D M M,k A K M,k G O F,k K Q E,k B R J,k E S M,k A J A,k B S S,k A I T,k A J F,k B R E,k B R G,k K Q K,k F R B,k J I A,k G L Q,k J A J,k A R E,k D S A]), ([N F G L,N E F G,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K K B,k K M S,k A M E,k B T J,k D I I,k K A E,k K O J,k K O O,k B F F,k D A S,k D S S,k A R O,k A R Q,k A A F,k A A I,k E F G,k B O G,k D B F,k E I R,k J I I,k B F E,k E R Q,k A R J,k A M I,k E F R,k A K S,k B A F,k B B M,k J D T,k F O J,k D B I,k A L B,k B T G,k D A J,k D M B,k D K T,k J B A,k A K M,k E Q D,k E R M,k D L F,k A L O,k I B F,k K Q D,k G O E,k B Q S,k B R J,k K Q L,k G G O,k G G Q,k I J D,k I K G,k D O D,k B S S,k I O M,k K O T,k D O E,k I J M,k I K D,k I O O,k E R T,k F B I,k F R B,k F T J,k A F T,k D R A,k E G L,k J F D,k B S J,k G K D,k D S D,k E M G,k I Q T,k G F T,k G R G]),
  ([N K O Q,P K O R,P O Q S,N I M O,N D J Q,N B J R,N F J R,N D J R,P D E L,P F G L],[k A A A,k A A B,k A A L,k A A M,k J Q F,k K K B,k K M Q,k B M G,k E F M,k E F D,k B Q L,k I M A,k I Q D,k I R B,k F Q S,k I B D,k I Q R,k B L G,k G T Q,k B M R,k D S A,k A K O,k B A D,k B F A,k D R S,k G R G,k A K M,k B A B,k I J Q,k G K K,k G F T,k D D K,k E R T,k B R J,k F T A]), ([P G I K,P D E L,N D J R,N E F K,P I L O,P E L O,N F J R,P G L O,P O Q S,N I M O,N D J Q,N B J R,P F G L],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K I S,k K K B,k K M Q,k B G O,k B G Q,k A A I,k D M I,k E F G,k G M J,k I J D,k I J Q,k B O G,k G R O,k I J E,k B E L,k A K S,k B F S,k E R T,k F B I,k F R B,k F T Q,k E G L,k K Q O,k I B E,k I Q T,k G K E,k I E F,k I E G,k F T J,k G D K,k G T O,k A G S,k A B T,k B R A,k J D L,k G G O,k B T E,k F T D,k D F E,k D O E,k F R I,k I A G,k B R Q,k D R A,k G E I]),
  ([P K O Q,N D F I,N D J R,N A J M,P F K M,N B J M,N O R S,N E F K,P I L O,P E L O,P D E L,P G L O,N G I K,N F J R,P O Q S,N I J S],[k A A K,k K D G,k B Q B,k J F E,k E B E,k I Q T,k B F Q,k D M T,k G K E,k I E F,k I E G,k F T J,k G D K,k A G T,k G A S,k G J G,k B R M,k D F K,k F R Q]), ([N B D F,P G K O,P D E F,N D J R,P I L S,N O R S,P F K O,N D F I,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K M Q,k D D G,k D D I,k G A S,k B F F,k E F A,k A A F,k A A I,k B E J,k A R K,k I S A,k E F R,k I J G,k G S Q,k B A I,k D F F,k B A B,k G J D,k D D K,k D B F,k A K A,k I F L,k I A E]),
  ([P D E L,N B J R,P D E F,N D J R,P I L S,P O Q S,N I M O,N D J Q,N F J R,P F G L,P I L O,P E L O,P G L O,N I J S],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K K B,k K M Q,k B G O,k I J K,k B F J,k A A I,k I K E,k I J Q,k B Q L,k B O G,k I Q D,k I J E,k A R R,k G I S,k B F E,k I B F,k I R B,k G I T,k E R T,k F B I,k F R B,k D S A,k F O M,k B B M,k D L M,k A L D,k G K K,k K Q Q,k D M S,k E B E,k G J O,k G K B,k K Q R,k I Q Q,k D M J,k K Q O,k G Q L,k E E D,k B E I,k K Q S,k F T A,k B Q O,k G J D,k G M R,k B T Q,k E D L,k F R K,k G F R]), ([P B D F,P A B D,N F J R,P O Q S,N I M O,N D J Q,N D J O,P I L O,P G L O,P D E M,N A J M],[k A A J,k K K B,k F T A,k A A I,k A G L,k I R B,k I E I,k I E J,k D B F,k D B I,k K Q A]),
  ([P F K O,P D E F,N D J R,P I L S,N O R S,N B D F,P F I K,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k K D G,k K K B,k B A S,k B F F,k A A I,k B A J,k B A E,k B F E,k I B F,k B A D,k A L D,k B A B,k D D K,k G T Q,k E E D,k E G L,k G O B,k I K G,k K Q S,k D M S]), ([P E G I,N A D F,N E G L,N B D F,P D E I,P F I K],[k A A A,k A A B,k A A J,k A A K,k K D G,k B F F,k D B F,k E F G,k B F E,k A K S,k G G O,k E B E,k G J G,k G J O,k D F K,k G A S,k F R Q,k B R M])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N E F G,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K I S,k K K B,k K M Q,k K M S,k K O J,k K O O,k K Q M,k B F F,k D A S,k E B B,k A A F,k D A T,k A A I,k E F G,k B O G,k B F A,k B G T,k E I R,k B L E,k J I I,k I L E,k B F E,k E R Q,k E F R,k A K S,k B A F,k B E L,k I J Q,k I K E,k B L D,k B J J,k J D T,k B A I,k B T G,k D E K,k G I F,k D A J,k I J A,k E R T,k F B I,k F R B,k G I T,k F M R,k I J K,k B A B,k E Q A,k E Q D,k A D Q,k E R M,k A F T,k G E A,k G I S,k A L O,k F A T,k I Q B,k I Q D,k I R B,k B S J,k D L M,k I I O,k D R S,k B O D,k E M G,k D B S,k B O E,k E D B,k K Q T,k B Q S,k K R A,k A D T,k D D K,k D D O,k K R B,k D D R,k F T J,k G T O,k A J S,k D M J,k I E F,k I E G,k F T D,k I B E,k D B I,k K R D,k D F E,k D M S,k F R I,k G J R,k B R Q,k J D L,k G E I,k D O E,k D R A,k I A G]), ([N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J Q F,k K D G,k K K B,k K M Q,k K M S,k K O J,k K O O,k K R E,k B F F,k E B B,k E F D,k A A I,k E F G,k B Q L,k F L G,k B F E,k F A G,k F B M,k F L D,k A K S,k B B M,k A D J,k B Q M,k D B D,k D B E,k B T G,k D E K,k A A S,k E Q D,k A D Q,k A D R,k E M G,k F A T,k G J I,k I I I,k I I O,k I D M,k I D O,k D B S,k D J R,k E B E,k D D E,k A I G,k E J I,k K I T,k G J K,k D D S,k I E T,k B B E,k D G M,k E A R,k E A T,k A F J,k J A B,k J A G,k J G J,k J G R,k J B F,k J K B,k G G B,k I A I,k D S F]),
  ([N L O Q,N G K O,N I J T,P A B J,P I K M,N G I M,N G J M,N F G L,N F L O],[k A A M,k J Q F,k K K B,k K M Q,k K R F,k B B F,k D G M,k E A O,k E A S,k A F J,k J M B,k J A G,k J A L,k J G D,k J G R,k E M B,k J A O,k J K D,k G D T,k D S G]), ([N D E F,N D J R,P I K M,N B D F,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k K K B,k K M Q,k K M S,k K R F,k B F F,k E B B,k B Q M,k D A T,k D B D,k A A I,k E F G,k K I F,k B F E,k E J I,k K G K,k F L D,k F L G,k B T I,k G M B,k J S S,k B B M,k A A S,k B D L,k G J I,k G L M,k D D S,k D E D,k I D O,k A Q S,k G M E,k A K E,k D D E,k D B S,k G J K,k G T F,k A I G,k I E T,k K R G,k B M S,k J A T,k B M R,k D D T,k I A M]),
  ([P L O Q,N E F G,N F J R,N I J R],[k A A G,k A A J,k K M Q,k K M S,k A A I,k B G S,k B M S,k J D S,k F O G,k B M R,k B D D,k I Q D,k D L B]), ([N D J R,N B D F,P I K M,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k K D G,k K M Q,k K R F,k K R I,k B F F,k D K F,k E B B,k A A I,k I J D,k K I F,k B F E,k A K B,k F B M,k I A F,k D M D,k B B O,k G M D,k G S L,k B B M,k B E D,k K R J,k D K T,k D L F,k B F A,k I J Q,k D D E,k F G K,k G J L,k G L R,k G T I,k D L G,k D L I,k J A Q,k B F B,k J G D,k G T K,k J B K,k D L J]),
  ([N E F G,N L O Q,P D J R,N B D F,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K I S,k K M Q,k K R F,k B F F,k E B B,k D A T,k E F G,k I J D,k B F A,k K I F,k B F E,k K I B,k A K S,k D E M,k I J Q,k B B O,k G I A,k D D E,k B B M,k D M M,k F G J,k D K T,k G M A,k G J L,k B R D,k E D T,k E K J,k J F K,k J J I,k J B J,k G Q R,k D L J]), ([N L O Q,N B D F,P D G I,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k K D G,k K M Q,k K M S,k K R F,k K R K,k B F F,k D S S,k E B B,k B F A,k B G T,k K I F,k A L L,k K R L,k B F E,k A R J,k B T I,k I J Q,k J S S,k F B M,k F L D,k F L F,k F L J,k D D E,k G L M,k B Q M,k D B D,k B B M,k G J K,k A Q S,k A A S,k E J I,k D B S,k D D S,k A I G,k G M E,k I E T,k K R G]),
  ([N F G L,N B D F,P I K M,P D G I],[k A A A,k A A B,k A A G,k A A J,k K D G,k K I S,k K M Q,k K R F,k D D E,k K R K,k K R M,k E B B,k E F B,k A R O,k A A I,k K I F,k F G J,k D E M,k G M B,k J D Q,k J D S,k B D D,k D T B,k D L B,k J K A,k F B M,k B Q M,k E J I,k E K J,k D D T,k J J I,k G R B]), ([N B D F,P I K M,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K I S,k K M Q,k K R F,k K R K,k K R M,k K R O,k B F F,k D S S,k E F B,k A A I,k E F G,k I J D,k K I F,k A L L,k I L E,k B F E,k B M S,k F O L,k J J S,k A K S,k D E M,k B K B,k B B O,k B M R,k G I F,k F L O,k B R A,k D A T,k E K F,k K I E,k K L F,k E B Q,k D L M,k J D S,k F B R]),
  ([P F G L,P L O Q,P I K M,P B D F],[k A A J,k A A L,k K M Q,k K R F,k A D K,k A A I,k I L E,k K I F,k B M S,k F O L,k D J F,k B M R,k I Q D,k K I E,k E J D,k D O S,k B Q O,k F E K]), ([P L O Q,P E G I,P I K M,P B D F],[k A A A,k A A B,k A A G,k A A J,k K M S,k K R R,k E B B,k A D J,k A A I,k B G S,k E S M,k F A G,k F M A,k D I M,k K A E,k B D D,k D B F,k J D S,k F D T]),
  ([N E L O,N G K O,N I J T,N G I M,P I K M,N L O Q],[k A A M,k J Q F,k K D G,k K K B,k K M Q,k K R F,k A R G,k D I J,k D R Q,k I G S,k D S B,k J M B,k A G S,k J A G,k J G D,k J G R,k J A O,k J K D,k G J D,k D O K]), ([N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J Q F,k K D G,k K M Q,k K M S,k K R F,k B B J,k B F F,k D K F,k D S S,k E B B,k A A I,k E B E,k E F G,k B Q L,k K I F,k B E B,k B F E,k A K S,k A L G,k D E M,k D J F,k G M G,k B E A,k D J R,k D M S,k B F L,k K R Q,k A D K,k E S M,k K R S,k G I A,k D I K,k B F A,k B G T,k I J O,k I J Q,k I J T,k A M D,k A M I,k D B F,k D B I,k F D S,k F E A,k G J B,k G L K,k G J G,k E G A,k K R T,k G L Q,k B Q S,k E I T,k E J D,k E J E,k E K F,k D I R,k D J A,k K O S,k I J S,k I Q F,k D Q E,k D Q M,k J A I,k J A Q,k B M E,k I T A,k G J D,k I O T,k J K R,k D O M]),
  ([P A B D,N E G I,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k K D G,k K R F,k K S A,k D K F,k A A I,k K I F,k I J D,k D J F,k G M G,k I J M,k E J D,k B F L,k D O E,k D O F,k J D L,k B I O,k K L O,k I O Q,k K D M]), ([N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K D G,k K K B,k K M Q,k K R F,k K S A,k D K F,k A A I,k E F G,k B F A,k K I F,k I J D,k A K S,k D E M,k G M G,k I J M,k I J Q,k G G Q,k A D R,k B F L,k D D E,k G J I,k I D M,k K A E,k D B F,k G G O,k D O D,k D O E,k K S B,k J D L,k B Q S,k F Q O,k G L Q,k D R Q,k J F A,k J M B,k F O F])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K I S,k K R F,k K S A,k K S D,k D K F,k D Q J,k A A Q,k B Q O,k B Q Q,k B Q S,k A A I,k E F G,k K I F,k I J D,k F G E,k A K S,k B A F,k G L L,k G M G,k I J M,k G G O,k I J A,k B R R,k B F L,k D O G,k D O A,k D O D,k J B S,k J D S,k F O E,k F Q M,k F A O,k J E S,k J I S,k D R T,k J F T]), ([N F J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k K D G,k K S A,k K S D,k E B B,k E F B,k A A I,k E F G,k I O K,k F M I,k A K S,k K R J,k D B O,k I D M,k A I E]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K D G,k K I S,k K R F,k K S A,k K S D,k K S E,k K S F,k E F B,k A A I,k E F G,k K I F,k A R M,k B A O,k B M S,k J J S,k A K S,k D E M,k D J F,k A R L,k B K B,k B M R,k G G Q,k E J D,k E K F,k D D E,k K L G,k F O L])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17))) (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p8.1⟩
  have he9 : EvalCl fn [P F J M] := ⟨P F J M, List.Mem.head _, p8.2⟩
  have he10 : EvalCl fn [N R S T] := ⟨N R S T, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 13 14 15 <;> first | rfl | exact absurd hv p9⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.main
