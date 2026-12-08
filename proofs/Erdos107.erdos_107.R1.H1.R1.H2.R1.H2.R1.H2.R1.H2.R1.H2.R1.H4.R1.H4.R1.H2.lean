import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2083 original clauses, 445
learned clauses, 14229 unit-propagation hints, max 99 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [N D E F,N O Q R], [N D E F], [N O Q R], [N J K M]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D G, .m3T A B D J, .m1F A B E F, .m3F A B E F, .m1F A B E J, .m3F A B E J, .m3F A B E O, .m1T A B F G,
  .m1T A B F J, .m3T A B F J, .m1F A B F M, .m3F A B F M, .m3F A B F O, .m2F A B G M, .m2F A B J M, .m3F A B J M,
  .m3F A B J O, .m1F A D E F, .m2F A D E F, .m3F A D E F, .m1T A D E G, .m3F A D E G, .m3T A D E G, .m3T A D F G,
  .m2F A E F M, .m3F A E F M, .m3F A E F O, .m1F A E G J, .m1F A F I J, .m3F A F M O, .m3T A G I L, .m2T A K M O
]
private def sp1 : List (OrigSpec) := [
  .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m1F B D E J, .m3F B D E J, .m2F B D F M,
  .m1F B D G J, .m2F B D G L, .m3F B D G L, .m1F B D J K, .m3F B D J M, .m1F B D K M, .m2T B E F J, .m1F B E F O,
  .m1F B E G J, .m2T B E G J, .m1F B E G L, .m1F B E I J, .m2F B F G J, .m1T B F G M, .m1F B F I J, .m1F B F J K,
  .m1T B F J K, .m3F B F J K, .m1T B F J M, .m3F B F J M, .m3T B F J M, .m1T B F J O, .m2F B F J O, .m3F B F J O
]
private def sp2 : List (OrigSpec) := [
  .m3T B F J O, .m1F B F K M, .m3F B F K M, .m1F B F K O, .m3F B F K O, .m3F B F M O, .m3F B F M R, .m3T B G J K,
  .m3F B J K M, .m3F B J K O, .m2T B K M O, .m3T B K O R, .m3F D E F J, .m1F D E F L, .m3F D E F M, .m3F D E F O,
  .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m1F D E G J, .m1T D E G J, .m3F D E G J, .m3F D E G K,
  .m2F D E G L, .m2T D E G L, .m3F D E G L, .m3T D E G L, .m1T D E G M, .m1F D E G O, .m2T D E G Q, .m3T D E G Q
]
private def sp3 : List (OrigSpec) := [
  .m1F D E I J, .m2T D E I L, .m3T D E I L, .m2T D E I Q, .m3T D E I Q, .m3F D E J K, .m1F D E J L, .m1T D E J L,
  .m2T D E J L, .m3T D E J L, .m3T D E K L, .m1F D E L M, .m2T D F G L, .m1F D F I J, .m2T D F J L, .m3T D F J L,
  .m3F D F K M, .m2T D F M O, .m3F D F O R, .m1F D G I J, .m2T D G I L, .m3T D G I L, .m2T D G I Q, .m3T D G I Q,
  .m1F D G J L, .m2T D G J L, .m3F D G J L, .m3T D G J L, .m1F D G J O, .m3T D G J O, .m1T D G K L, .m3T D G K L
]
private def sp4 : List (OrigSpec) := [
  .m1T D G K O, .m3T D I K O, .m2T D J K L, .m3T D J K L, .m2F D J L M, .m3F D J L M, .m1T E F G S, .m2T E F I L,
  .m2T E F I M, .m1T E F J K, .m2F E F J K, .m2F E F J M, .m1T E F J O, .m3F E F K M, .m3F E F K O, .m3F E F L M,
  .m1F E F M O, .m1T E F M O, .m2F E F M O, .m3F E F M O, .m3F E F M Q, .m3T E F M R, .m3F E F R S, .m1F E G I J,
  .m1F E G I K, .m3F E G I K, .m1F E G I L, .m2T E G I L, .m3F E G I L, .m3T E G I L, .m2T E G I O, .m2T E G I Q
]
private def sp5 : List (OrigSpec) := [
  .m1T E G J K, .m2T E G J K, .m1T E G J L, .m2T E G J L, .m3T E G J L, .m2F E G J M, .m1T E G J O, .m2F E G J O,
  .m1T E G K L, .m2T E G K L, .m1F E G K M, .m2T E G K Q, .m3T E G K Q, .m3T E G L Q, .m3T E G O S, .m2T E I J K,
  .m3T E I J K, .m2F E I J M, .m1T E I K L, .m2F E I K M, .m3F E I K M, .m2F E I L M, .m2F E I L O, .m2F E I L Q,
  .m3F E I L Q, .m2T E J K L, .m1F E J K M, .m2F E J K M, .m3F E J K M, .m1F E J K O, .m2F E J K O, .m3F E J K O
]
private def sp6 : List (OrigSpec) := [
  .m2F E J L M, .m3F E J L M, .m3F E J L O, .m2F E J M O, .m3T E J M O, .m2F E J M R, .m2T E J O Q, .m3T E J O Q,
  .m2F E K L M, .m2F E K L R, .m3F E K L R, .m3T E L O Q, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m3F F G I K,
  .m1F F G I L, .m3F F G I L, .m1F F G I M, .m3F F G I M, .m1F F G I O, .m3F F G I O, .m1F F G J M, .m1F F G J O,
  .m1F F G K M, .m1F F G K O, .m2T F I J K, .m1F F I J L, .m2T F I J L, .m1F F I J M, .m1F F I J O, .m1F F I K O
]
private def sp7 : List (OrigSpec) := [
  .m1F F I M O, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m1F F J K Q, .m2F F J K R,
  .m3F F J K R, .m3F F J K S, .m2F F J L M, .m2F F J L O, .m1F F J M O, .m2F F J M O, .m2F F J M R, .m3F F J M R,
  .m2F F J M S, .m2F F J O S, .m3F F J O S, .m2F F J R S, .m1F F K L O, .m3F F K L O, .m1F F K L Q, .m1F F K M O,
  .m2T F K M O, .m3T F K M O, .m1F F K M R, .m1F F K M S, .m2F F K O Q, .m3F F K O Q, .m2F F K R S, .m1F F M O Q
]
private def sp8 : List (OrigSpec) := [
  .m2F F M O Q, .m3F F M O Q, .m3T F M O Q, .m1F F M O R, .m3F F M O R, .m2F F M O S, .m3F F M O S, .m2F F M O T,
  .m3F F M O T, .m3F F M Q R, .m2F F M R S, .m2T F M R S, .m3F F M R S, .m2F F M R T, .m3F F M R T, .m2F F M S T,
  .m3F F M S T, .m1F F O Q R, .m2F F O Q R, .m3F F O Q R, .m3F F O Q S, .m3F F O Q T, .m2F F O R S, .m2T F O R S,
  .m3T F O R S, .m2F F O S T, .m3F F O S T, .m2F F R S T, .m3F F R S T, .m2T G I J K, .m3T G I J K, .m1F G I J M
]
private def sp9 : List (OrigSpec) := [
  .m2F G I J M, .m3F G I J O, .m1T G I K L, .m3T G I K L, .m2F G I K O, .m3F G I K O, .m3T G I K O, .m1T G I K Q,
  .m1T G I L O, .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m1F G I L R, .m3T G I O Q, .m2T G J K L, .m3T G J K L,
  .m1F G J K M, .m2F G J K M, .m3F G J K M, .m1F G J K O, .m2F G J K R, .m3F G J K R, .m1F G J L M, .m2F G J L M,
  .m1F G J L O, .m2T G J L O, .m2F G K L M, .m2F G K L O, .m3F G K M O, .m3T G K M O, .m3T G K M R, .m3T G K O R
]
private def sp10 : List (OrigSpec) := [
  .m3F G K Q R, .m1T G L M O, .m2T G L M O, .m1T G L O Q, .m2T G L O Q, .m3T G L O Q, .m1T G L O R, .m3T G L O R,
  .m3T G L Q R, .m2T G M O Q, .m3F G M O Q, .m2F G M O R, .m3F G M O R, .m2F G O Q R, .m3F G O Q R, .m2T I J K L,
  .m3T I J K L, .m1T I J K M, .m1T I J K O, .m2T I J K O, .m3T I J K O, .m3T I J K Q, .m2T I J L O, .m2T I J L Q,
  .m2T I J M O, .m3T I J M O, .m1T I J M Q, .m2T I J M Q, .m1T I J O Q, .m2F I K L Q, .m2T I K M O, .m3T I K M O
]
private def sp11 : List (OrigSpec) := [
  .m1T I K M Q, .m2T I K M Q, .m2T I K O R, .m3T I K O R, .m3T I L M O, .m3T I L M Q, .m1T I L O Q, .m2F I L O Q,
  .m2T I L O Q, .m3T I L O Q, .m1T I L Q R, .m2T I L Q R, .m3T I L Q R, .m2T I M O Q, .m2F I O Q R, .m1T J K L M,
  .m1T J K L O, .m3T J K L O, .m3T J K L R, .m1F J K M O, .m2F J K M O, .m3F J K M O, .m1F J K M Q, .m1F J K M R,
  .m2F J K M R, .m3F J K M R, .m2F J K M S, .m3F J K M S, .m1F J K M T, .m2F J K M T, .m3F J K M T, .m1F J K O Q
]
private def sp12 : List (OrigSpec) := [
  .m2T J K O Q, .m3F J K O R, .m3T J K O R, .m3T J K O S, .m3T J L O Q, .m2T J M O Q, .m3F J M O Q, .m1F J M O R,
  .m1T J M O R, .m3F J M O R, .m3T J M O R, .m2F J M O S, .m3F J M O S, .m3F J M Q R, .m3F J M R S, .m2T J M S T,
  .m2F J O Q R, .m3F J O Q R, .m2F K L M Q, .m2F K L M R, .m2F K L M S, .m2F K L O Q, .m2T K L O Q, .m2F K L O R,
  .m2F K L Q R, .m2F K L R S, .m2T K M O Q, .m3F K M O Q, .m3T K M O Q, .m1T K M O R, .m2F K M O R, .m2T K M O R
]
private def sp13 : List (OrigSpec) := [
  .m3F K M O R, .m3T K M O R, .m2T K M O S, .m2T K M Q S, .m3T K M Q S, .m1F K M R S, .m2T K M R S, .m3F K M R S,
  .m2T K M R T, .m3T K M S T, .m2F K O Q R, .m3F K O Q R, .m2F K O Q S, .m2T K O Q S, .m2F K O R S, .m1T K O R T,
  .m2T K O S T, .m2F K Q R S, .m2F K Q R T, .m2T K R S T, .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R,
  .m3T L M O R, .m3F L M R S, .m1F L O Q R, .m2F L O Q R, .m3F L O Q R, .m3T L O Q T, .m2F L O R S, .m2T L O S T
]
private def sp14 : List (OrigSpec) := [
  .m2T L Q R S, .m3T L Q R S, .m2T L Q S T, .m3T L Q S T, .m1F M O Q R, .m1T M O Q R, .m2F M O Q R, .m3F M O Q R,
  .m1F M O Q S, .m1T M O Q S, .m2F M O Q S, .m3F M O Q S, .m1T M O Q T, .m2F M O Q T, .m3T M O Q T, .m1F M O R S,
  .m2F M O R S, .m2F M O S T, .m3F M O S T, .m1F M Q R S, .m2T M Q R S, .m3T M Q R S, .m2F M Q R T, .m3T M Q R T,
  .m2F M Q S T, .m3F M Q S T, .m2T M R S T, .m3T M R S T, .m1F O Q R S, .m2F O Q R S, .m1F O Q R T, .m2F O Q R T
]
private def sp15 : List (OrigSpec) := [
  .m3F O Q R T, .m2F O Q S T, .m3F O Q S T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m2F Q R S T,
  .m2T Q R S T, .m3T Q R S T, .k5 A B D G I, .k5 A B D G K, .k5 A B D G L, .k5 A B D G O, .k5 A B D G Q, .k5 A B D I K,
  .k5 A B D I L, .k5 A B D I O, .k5 A B D I Q, .k5 A B D J L, .k5 A B D J O, .k5 A B D K L, .k5 A B D M O, .k5 A B E G I,
  .k5 A B E G L, .k5 A B E I L, .k5 A B E J L, .k5 A B E J O, .k5 A B F G L, .k5 A B F G O, .k5 A B F I L, .k5 A B F J L
]
private def sp16 : List (OrigSpec) := [
  .k5 A B F J M, .k5 A B F J O, .k5 A B F K L, .k5 A B F M O, .k5 A B G I L, .k5 A B G I O, .k5 A B G J L, .k5 A B G K L,
  .k5 A B J K L, .k5 A D E G I, .k5 A D E G L, .k5 A D E G Q, .k5 A D E I L, .k5 A D E I O, .k5 A D E I Q, .k5 A D E J K,
  .k5 A D E J L, .k5 A D E K L, .k5 A D E L O, .k5 A D F J L, .k5 A D F K L, .k5 A D G I L, .k5 A D G I O, .k5 A D G I Q,
  .k5 A D G J L, .k5 A D G K L, .k5 A D G L O, .k5 A D G O Q, .k5 A D I K L, .k5 A D I L T, .k5 A D I O Q, .k5 A E F K L
]
private def sp17 : List (OrigSpec) := [
  .k5 A E F M O, .k5 A E F O Q, .k5 A E G I L, .k5 A E G I Q, .k5 A E G J L, .k5 A E G L Q, .k5 A E G L R, .k5 A E J K L,
  .k5 A E J L Q, .k5 A F I L O, .k5 A F M O Q, .k5 A G I K L, .k5 A G I L O, .k5 A G I L Q, .k5 A G I L R, .k5 A G I O Q,
  .k5 A G J K L, .k5 A G L O Q, .k5 A G L O R, .k5 A G L O T, .k5 A G L Q R, .k5 A I J K L, .k5 B E G I T, .k5 B E G J L,
  .k5 B E G L R, .k5 B E G O Q, .k5 B E I L Q, .k5 B E I L R, .k5 B E J K L, .k5 B F I L R, .k5 B F J M Q, .k5 B F J M R
]
private def sp18 : List (OrigSpec) := [
  .k5 B F J O Q, .k5 B F J O R, .k5 B F J S T, .k5 B F K O Q, .k5 B F M O Q, .k5 B F M O R, .k5 B F M S T, .k5 B G I K L,
  .k5 B G J K L, .k5 B G J L Q, .k5 B G L O Q, .k5 B I J K L, .k5 B K M O Q, .k5 D E G I J, .k5 D E G I K, .k5 D E G I L,
  .k5 D E G I M, .k5 D E G I O, .k5 D E G I Q, .k5 D E G I S, .k5 D E G I T, .k5 D E G J L, .k5 D E G K L, .k5 D E G K O,
  .k5 D E G L O, .k5 D E G L Q, .k5 D E G L R, .k5 D E G M O, .k5 D E G M Q, .k5 D E G O Q, .k5 D E G O R, .k5 D E I J K
]
private def sp19 : List (OrigSpec) := [
  .k5 D E I K L, .k5 D E I K O, .k5 D E I L O, .k5 D E I L Q, .k5 D E I L R, .k5 D E I M O, .k5 D E I M Q, .k5 D E I O Q,
  .k5 D E I O R, .k5 D E I O S, .k5 D E I Q S, .k5 D E J K L, .k5 D E J L O, .k5 D E J L Q, .k5 D E J M O, .k5 D E K Q S,
  .k5 D E L O Q, .k5 D E L O S, .k5 D E L Q S, .k5 D E M O Q, .k5 D E O Q S, .k5 D F G L Q, .k5 D F I L Q, .k5 D F I O Q,
  .k5 D F I O S, .k5 D F J O Q, .k5 D F L Q S, .k5 D F M O Q, .k5 D G I J K, .k5 D G I K L, .k5 D G I K O, .k5 D G I L O
]
private def sp20 : List (OrigSpec) := [
  .k5 D G I L Q, .k5 D G I M O, .k5 D G I M Q, .k5 D G I O Q, .k5 D G I O S, .k5 D G I Q R, .k5 D G I Q S, .k5 D G I R S,
  .k5 D G J K L, .k5 D G J M O, .k5 D G J O Q, .k5 D G K M O, .k5 D G K M Q, .k5 D G K M R, .k5 D G K O Q, .k5 D G K O S,
  .k5 D G K Q R, .k5 D G K Q S, .k5 D G L M O, .k5 D G L O Q, .k5 D G L O R, .k5 D G L O S, .k5 D G L Q R, .k5 D G L Q S,
  .k5 D G L R S, .k5 D G O Q S, .k5 D G O R S, .k5 D I J K L, .k5 D I J K O, .k5 D I J K Q, .k5 D I J K R, .k5 D I K O Q
]
private def sp21 : List (OrigSpec) := [
  .k5 D I K Q R, .k5 D I K R S, .k5 D I L M O, .k5 D I L O Q, .k5 D I L S T, .k5 D I O Q S, .k5 D I O R S, .k5 D J K L O,
  .k5 D J K O Q, .k5 D J K O T, .k5 D J K Q R, .k5 D J L R S, .k5 D J O R S, .k5 E F G M Q, .k5 E F I L Q, .k5 E F I O Q,
  .k5 E F K O Q, .k5 E F K O R, .k5 E F K Q T, .k5 E F L O Q, .k5 E F L O S, .k5 E F M O Q, .k5 E F M O R, .k5 E F M O S,
  .k5 E F M Q T, .k5 E F M R S, .k5 E F M S T, .k5 E F O Q S, .k5 E G I J K, .k5 E G I K L, .k5 E G I K O, .k5 E G I L Q
]
private def sp22 : List (OrigSpec) := [
  .k5 E G I M O, .k5 E G I O Q, .k5 E G I Q R, .k5 E G J K L, .k5 E G J K O, .k5 E G J L Q, .k5 E G J M O, .k5 E G J M Q,
  .k5 E G K M O, .k5 E G L O Q, .k5 E G L Q T, .k5 E G M O Q, .k5 E G O Q S, .k5 E G O R S, .k5 E I J K L, .k5 E I J K O,
  .k5 E I J K R, .k5 E I J M R, .k5 E I J O R, .k5 E I K Q R, .k5 E I K R S, .k5 E I L O Q, .k5 E I O R S, .k5 E J K L O,
  .k5 E J K O Q, .k5 E J K O R, .k5 E J K Q R, .k5 E J L O Q, .k5 E J M O Q, .k5 E K M O Q, .k5 E K M R S, .k5 E K O Q S
]
private def sp23 : List (OrigSpec) := [
  .k5 E L M O Q, .k5 E L M O T, .k5 E L Q R S, .k5 E O Q S T, .k5 F I J K L, .k5 F I J K O, .k5 F I J K R, .k5 F I L O Q,
  .k5 F I L Q R, .k5 F K L Q S, .k5 F K Q R S, .k5 F K R S T, .k5 F L M O Q, .k5 F M O R S, .k5 F O R S T, .k5 G I J K L,
  .k5 G I J K O, .k5 G I J K Q, .k5 G I J K R, .k5 G I J M R, .k5 G I J O R, .k5 G I K M O, .k5 G I K M R, .k5 G I K O Q,
  .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T
]
private def sp24 : List (OrigSpec) := [
  .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I L R S, .k5 G I O Q S, .k5 G I O Q T, .k5 G I O R S, .k5 G I Q R S,
  .k5 G I Q R T, .k5 G I R S T, .k5 G J K L O, .k5 G J K O Q, .k5 G J K O R, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S,
  .k5 G J L O R, .k5 G J L Q S, .k5 G J M O Q, .k5 G J O Q T, .k5 G K M O Q, .k5 G K M O R, .k5 G K M Q R, .k5 G K M Q S,
  .k5 G K M R S, .k5 G K O Q S, .k5 G K O R S, .k5 G K O S T, .k5 G K Q R S, .k5 G K Q R T, .k5 G K Q S T, .k5 G K R S T
]
private def sp25 : List (OrigSpec) := [
  .k5 G L M O Q, .k5 G L M O S, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L Q R S,
  .k5 G L Q R T, .k5 G L Q S T, .k5 G L R S T, .k5 G M O S T, .k5 G O Q S T, .k5 G O R S T, .k5 G Q R S T, .k5 I J K L M,
  .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S,
  .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L O Q, .k5 I J L O R, .k5 I J L O S
]
private def sp26 : List (OrigSpec) := [
  .k5 I J L Q R, .k5 I J L Q S, .k5 I J L Q T, .k5 I J L R S, .k5 I J L S T, .k5 I J M O Q, .k5 I J M O R, .k5 I J M O S,
  .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S, .k5 I J M S T, .k5 I J O Q S, .k5 I J O Q T, .k5 I J O R S,
  .k5 I J O S T, .k5 I J Q R S, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O T, .k5 I K M Q R,
  .k5 I K M Q S, .k5 I K M R S, .k5 I K M R T, .k5 I K M S T, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S, .k5 I K O R T
]
private def sp27 : List (OrigSpec) := [
  .k5 I K O S T, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L O Q S,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M Q R T,
  .k5 I M R S T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 J K O Q S, .k5 J L Q S T, .k5 J M O Q S, .k5 J M Q R S,
  .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T
]
private def sp28 : List (OrigSpec) := [
  .k5 K M R S T, .k5 K O Q S T, .k5 K O R S T, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T,
  .k5 L M Q R S, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O R S T, .k5 M Q R S T,
  .k6 A B D E F M, .k6 A B D E F O, .k6 A B D E F S, .k6 A B E F M O, .k6 A B E F M T, .k6 A B E F O Q, .k6 A B E F O S, .k6 A B E F R S,
  .k6 A B E F R T, .k6 A B E F S T, .k6 A B E K M O, .k6 A B F J K M, .k6 A B F K M O, .k6 A B F K M R, .k6 A B F K M S, .k6 A B F K M T
]
private def sp29 : List (OrigSpec) := [
  .k6 A B F K R S, .k6 A B F M O R, .k6 A B F M O S, .k6 A B F M O T, .k6 A B F M Q R, .k6 A B F M Q S, .k6 A B F M R S, .k6 A B F M R T,
  .k6 A B F M S T, .k6 A B F O Q R, .k6 A B F O R S, .k6 A B F O R T, .k6 A B F O S T, .k6 A B F R S T, .k6 A B J M R S, .k6 A B M O Q R,
  .k6 A B M O R S, .k6 A B M O S T, .k6 A B M R S T, .k6 A B O Q R S, .k6 A B O R S T, .k6 A D E F K M, .k6 A D E F L M, .k6 A D E F M O,
  .k6 A D E F M Q, .k6 A D E F M R, .k6 A D E F M S, .k6 A D E F M T, .k6 A D E F O R, .k6 A D E F O S, .k6 A D E F O T, .k6 A D E F Q R
]
private def sp30 : List (OrigSpec) := [
  .k6 A D E F Q S, .k6 A D E F R S, .k6 A D E F R T, .k6 A D E F S T, .k6 A D E G I J, .k6 A D E G O R, .k6 A D E J M R, .k6 A D E K M T,
  .k6 A D E M R S, .k6 A D F M O R, .k6 A D F R S T, .k6 A D G J K M, .k6 A D G M O S, .k6 A E J K M O, .k6 A E J K M T, .k6 A E J M R S,
  .k6 A E O Q R S, .k6 A F G I K M, .k6 A F G J K M, .k6 A F J K M O, .k6 A F J K M R, .k6 A F J K M S, .k6 A F M O Q R, .k6 A F M O R S,
  .k6 A F M Q S T, .k6 A F M R S T, .k6 A F O Q R S, .k6 A F O Q S T, .k6 A F O R S T, .k6 A G I K M O, .k6 A G I K M R, .k6 A G J O Q R
]
private def sp31 : List (OrigSpec) := [
  .k6 A G M R S T, .k6 A J M R S T, .k6 A K O Q R T, .k6 A M O Q R S, .k6 A M O Q R T, .k6 A M O Q S T, .k6 A M O R S T, .k6 B D E F G I,
  .k6 B D E F I J, .k6 B D E F I L, .k6 B D E F J K, .k6 B D E F K M, .k6 B D E F K O, .k6 B D E F K R, .k6 B D E F K S, .k6 B D E F L M,
  .k6 B D E F M O, .k6 B D E F M Q, .k6 B D E F M R, .k6 B D E F M S, .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F O R, .k6 B D E F O S,
  .k6 B D E F O T, .k6 B D E F R S, .k6 B D E F R T, .k6 B D E F S T, .k6 B D E G I J, .k6 B D E G J M, .k6 B D E G K M, .k6 B D E G K O
]
private def sp32 : List (OrigSpec) := [
  .k6 B D E G L M, .k6 B D E G L Q, .k6 B D E G M O, .k6 B D E G O R, .k6 B D E G Q R, .k6 B D E I J M, .k6 B D E I J R, .k6 B D E I K M,
  .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J L M, .k6 B D E J L O, .k6 B D E J M O, .k6 B D E J M R, .k6 B D E J M T, .k6 B D E J O R,
  .k6 B D E J O S, .k6 B D E K M O, .k6 B D E L R S, .k6 B D E M O R, .k6 B D E M O S, .k6 B D E M R S, .k6 B D E M R T, .k6 B D E O Q R,
  .k6 B D E O S T, .k6 B D F G I J, .k6 B D F J K M, .k6 B D F K M R, .k6 B D F K M S, .k6 B D F K M T, .k6 B D F M O R, .k6 B D F M Q R
]
private def sp33 : List (OrigSpec) := [
  .k6 B D F M R S, .k6 B D F M S T, .k6 B D F O S T, .k6 B D F R S T, .k6 B D G I J M, .k6 B D G J K M, .k6 B D G J L M, .k6 B D G J M O,
  .k6 B D G J M R, .k6 B D G J M S, .k6 B D G J M T, .k6 B D G K M O, .k6 B D G L M O, .k6 B D G L Q S, .k6 B D G M O R, .k6 B D G M O T,
  .k6 B D G M Q R, .k6 B D J K M O, .k6 B D J K M R, .k6 B D J K M S, .k6 B D J K M T, .k6 B D J K O S, .k6 B D J M O R, .k6 B D J M O T,
  .k6 B D J M Q R, .k6 B D M O R T, .k6 B D M O S T, .k6 B D M Q R T, .k6 B E G I J M, .k6 B E G J K M, .k6 B E G M O R, .k6 B E J K M O
]
private def sp34 : List (OrigSpec) := [
  .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K O R, .k6 B E J K R S, .k6 B E J M O S, .k6 B E J O Q R, .k6 B E M R S T,
  .k6 B F G I J M, .k6 B F G I K M, .k6 B F G I K R, .k6 B F G I Q R, .k6 B F G J K M, .k6 B F J K M O, .k6 B F J K M Q, .k6 B F J K M R,
  .k6 B F J K M S, .k6 B F J K M T, .k6 B F J K O R, .k6 B F J K O S, .k6 B F J K Q R, .k6 B F J K Q S, .k6 B F J K R S, .k6 B F J K R T,
  .k6 B F J L O R, .k6 B F J M O R, .k6 B F J M O S, .k6 B F J M O T, .k6 B F J M Q R, .k6 B F J M R S, .k6 B F J M R T, .k6 B F J O Q R
]
private def sp35 : List (OrigSpec) := [
  .k6 B F J Q R T, .k6 B F J R S T, .k6 B F K L O R, .k6 B F K L Q R, .k6 B F K L Q S, .k6 B F K O Q R, .k6 B F K O R S, .k6 B F K Q S T,
  .k6 B F K R S T, .k6 B F M O Q R, .k6 B F M O R S, .k6 B F M O R T, .k6 B F M O S T, .k6 B F M Q R S, .k6 B F M Q R T, .k6 B F M Q S T,
  .k6 B F M R S T, .k6 B F O Q R S, .k6 B F O Q R T, .k6 B F O Q S T, .k6 B F O R S T, .k6 B G J K O S, .k6 B G J K Q S, .k6 B G M Q S T,
  .k6 B J K M R S, .k6 B J O Q R T, .k6 B J O R S T, .k6 B K L O Q R, .k6 B K O Q R T, .k6 B K O Q S T, .k6 B M O Q R S, .k6 B M O Q R T
]
private def sp36 : List (OrigSpec) := [
  .k6 B M O Q S T, .k6 B M O R S T, .k6 D M O Q R S, .k6 E F O R S T, .k6 E G I J M R, .k6 E G I J M T, .k6 E G I K M O, .k6 E G I K M R,
  .k6 E G I K M S, .k6 E G I K M T, .k6 E G I K O R, .k6 E G I O Q R, .k6 E G J K M R, .k6 E G J K M S, .k6 E G K M O R, .k6 E G K Q R S,
  .k6 E G L O Q R, .k6 E G L O R S, .k6 E J K M O S, .k6 E J K M R S, .k6 E J K Q R T, .k6 E J M O R S, .k6 E J M R S T, .k6 E J O R S T,
  .k6 E K O Q R T, .k6 E M O Q S T, .k6 F G I J M O, .k6 F G I J M R, .k6 F G I J M T, .k6 F G I K M O, .k6 F G I K M R, .k6 F G I K M S
]
private def sp37 : List (OrigSpec) := [
  .k6 F G I K M T, .k6 F G I K O Q, .k6 F G I K O R, .k6 F G I K O T, .k6 F G I K Q R, .k6 F G I L O R, .k6 F G I L Q R, .k6 F G I L Q T,
  .k6 F G I M O R, .k6 F G I M Q R, .k6 F G I M Q S, .k6 F G I O Q R, .k6 F G I Q R S, .k6 F G J K M O, .k6 F G J K M Q, .k6 F G J K M R,
  .k6 F G J K M S, .k6 F G J K M T, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K Q R, .k6 F G J K R S, .k6 F G J K R T, .k6 F G J L O R,
  .k6 F G J L Q R, .k6 F G J M O R, .k6 F G J M O S, .k6 F G J M O T, .k6 F G J M Q R, .k6 F G J M R S, .k6 F G J M R T, .k6 F G J O Q R
]
private def sp38 : List (OrigSpec) := [
  .k6 F G J R S T, .k6 F G K L O R, .k6 F G K L Q R, .k6 F G K L Q S, .k6 F G K O Q R, .k6 F G K Q R S, .k6 F G K R S T, .k6 F G L O Q R,
  .k6 F G L O R T, .k6 F G L Q R S, .k6 F G L Q R T, .k6 F G M O Q R, .k6 F G M O R S, .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S,
  .k6 F G M Q R T, .k6 F G M Q S T, .k6 F G M R S T, .k6 F G O Q R S, .k6 F G O Q S T, .k6 F G O R S T, .k6 F I K Q R S, .k6 F I L O Q R,
  .k6 F I M O Q R, .k6 F I M Q R T, .k6 F I O Q R S, .k6 F I O Q R T, .k6 F I O Q S T, .k6 F I O R S T, .k6 F J K M O Q, .k6 F J K M O R
]
private def sp39 : List (OrigSpec) := [
  .k6 F J K M O S, .k6 F J K M O T, .k6 F J K M Q R, .k6 F J K M Q S, .k6 F J K M Q T, .k6 F J K M R S, .k6 F J K M R T, .k6 F J K M S T,
  .k6 F J K O Q R, .k6 F J K O R S, .k6 F J K O R T, .k6 F J K O S T, .k6 F J K Q R S, .k6 F J K Q R T, .k6 F J K Q S T, .k6 F J K R S T,
  .k6 F J L M R S, .k6 F J L O Q R, .k6 F J M O Q R, .k6 F J M O R S, .k6 F J M O R T, .k6 F J M O S T, .k6 F J M Q R S, .k6 F J M Q R T,
  .k6 F J M Q S T, .k6 F J M R S T, .k6 F J O Q R S, .k6 F J O Q R T, .k6 F J O Q S T, .k6 F J O R S T, .k6 F K L O Q R, .k6 F K L O R S
]
private def sp40 : List (OrigSpec) := [
  .k6 F K L Q R S, .k6 F K L Q R T, .k6 F K L R S T, .k6 F K O Q R S, .k6 F K O Q R T, .k6 F K O Q S T, .k6 F K O R S T, .k6 F M O Q R S,
  .k6 F M O Q R T, .k6 F M O Q S T, .k6 F M O R S T, .k6 J M O Q R T, .k6 K L M Q S T, .k6 K L O Q R S, .k6 K L O Q R T, .k6 K L O Q S T,
  .k6 K L O R S T, .k6 M O Q R S T, .j44 A G B F D E, .j44 A I B F D E, .j44 A J B D G I, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E G I,
  .j44 A J B F D E, .j44 A J B F D G, .j44 A J B F D I, .j44 A J B F G I, .j44 A J B G D E, .j44 A J D E G I, .j44 A J D F E G, .j44 A J E G D I
]
private def sp41 : List (OrigSpec) := [
  .j35 A J B D E G, .j35 A J B D E I, .j35 A J B F G I, .j35 A J F D E G, .j35 A J F E G I, .j44 A K B F E G, .j44 A L B F D E, .j44 A L B J D E,
  .j44 A L B J D G, .j44 A L E J D I, .j44 A L F J D E, .j44 A M B D I J, .j44 A M B F D E, .j44 A M B F I J, .j44 A M D E I J, .j44 A M E F G L,
  .j44 A M E F I J, .j35 A M B D E F, .j35 A M B D E J, .j35 A M B D F K, .j35 A M B F J K, .j35 A M B G I J, .j35 A M F B E G, .j35 A M F B E K,
  .j35 A M F B G K, .j35 A M F B J K, .j35 A M F D E J, .j35 A M F D E K, .j35 A M F D G J, .j35 A M F D I J, .j35 A M F E G K, .j35 A M F E J K
]
private def sp42 : List (OrigSpec) := [
  .j35 A M J D E F, .j44 A O F G D E, .j44 A O F M E G, .j35 A O B D E F, .j35 A O F B E G, .j35 A O F D E J, .j35 A O F D E L, .j35 A O F D G J,
  .j35 A O F E G M, .j35 A O M B F K, .j35 A O M B J K, .j35 A O M D E F, .j35 A O M D E J, .j35 A O M D E L, .j35 A O M E J K, .j35 A O M F J K,
  .j44 B J E G D I, .j35 B J E D G I, .j35 B J F D E G, .j35 B J F D E I, .j35 B J F D F I, .j35 B J F D G I, .j35 B J F E G I, .j35 B J F F G I,
  .j35 B K F D E G, .j35 B K F D E J, .j44 B L E G D I, .j44 B L E J D G, .j44 B L E J D I, .j44 B L E K D G, .j44 B L E K D I, .j44 B L F I D F
]
private def sp43 : List (OrigSpec) := [
  .j44 B L F J D E, .j44 B L F J D G, .j44 B L F J D I, .j44 B L F K D E, .j44 B L F K D G, .j44 B L F K E G, .j44 B L G J D E, .j44 B L G J D I,
  .j44 B L G K D I, .j44 B L J K D E, .j44 B L J K D G, .j35 B L K D E G, .j35 B M E F J K, .j35 B M F D E F, .j35 B M F D E G, .j35 B M F D E J,
  .j35 B M F D E K, .j35 B M F D E L, .j35 B M F D F K, .j35 B M F D G J, .j35 B M F D G K, .j35 B M F D G L, .j35 B M F D I J, .j35 B M F D I K,
  .j35 B M F D I L, .j35 B M F D J K, .j35 B M F D J L, .j35 B M F E G K, .j35 B M F E I K, .j35 B M F E J K, .j35 B M F F J K, .j35 B M F G I J
]
private def sp44 : List (OrigSpec) := [
  .j35 B M F G I K, .j35 B M F G J K, .j35 B M G F J K, .j35 B M J F J K, .j44 B O E J D G, .j44 B O E J D I, .j44 B O E K D I, .j44 B O F J D E,
  .j44 B O F J D I, .j44 B O F M D E, .j44 B O F M D F, .j44 B O F M D G, .j44 B O F M D I, .j44 B O F M E G, .j44 B O F M E I, .j44 B O F M E J,
  .j44 B O F M J K, .j44 B O F M J L, .j44 B O G J D E, .j44 B O G K D I, .j44 B O J M D E, .j44 B O K M D E, .j35 B O F D E F, .j35 B O F D E G,
  .j35 B O F D E J, .j35 B O F D E K, .j35 B O F D E L, .j35 B O F D F L, .j35 B O F D G J, .j35 B O F D G K, .j35 B O F D G L, .j35 B O F D G M
]
private def sp45 : List (OrigSpec) := [
  .j35 B O F D J M, .j35 B O F D K M, .j35 B O F E G M, .j35 B O F F J K, .j35 B O F J K M, .j35 B O J F J K, .j35 B O K D E F, .j35 B O M D E F,
  .j35 B O M D E G, .j35 B O M D E I, .j35 B O M D E J, .j35 B O M D E L, .j35 B O M D F K, .j35 B O M D F L, .j35 B O M D J K, .j35 B O M E G I,
  .j35 B O M E J K, .j35 B O M F G I, .j35 B O M F I L, .j35 B O M F J K, .j35 B O M F J L, .j35 B O M G J L, .j35 B Q O D E L, .j35 B Q O D J M,
  .j35 B Q O E J K, .j35 B Q O F J K, .j35 B R F D G K, .j35 B R F D G O, .j35 B R F D J O, .j35 B R F D M O, .j35 B R F E L O, .j35 B R F J K M
]
private def sp46 : List (OrigSpec) := [
  .j35 B R F J K O, .j35 B R F J L O, .j35 B R F J M Q, .j35 B R K F J K, .j35 B R M D E F, .j35 B R M D G O, .j35 B R M D I J, .j35 B R M D J O,
  .j35 B R M E I O, .j35 B R M E L O, .j35 B R M F I O, .j35 B R M F J O, .j35 B R M F J Q, .j35 B R M F L O, .j35 B R O D J M, .j35 B R O F J K,
  .j44 D L E J G I, .j44 D L E K G I, .j44 D L F J E G, .j44 D L F J E I, .j44 D L F K E G, .j44 D L F K E I, .j44 D L F K G I, .j44 D L J K G I,
  .j44 D M E G I J, .j44 D M E G I K, .j44 D M E J G K, .j44 D M E J J L, .j35 D M F G I K, .j44 D O E G I J, .j44 D O E G I K, .j44 D O E I G L
]
private def sp47 : List (OrigSpec) := [
  .j44 D O E I I L, .j44 D O E J G L, .j44 D O E K G L, .j44 D O E K I L, .j44 D O E K J L, .j44 D O E M G L, .j44 D O E M I K, .j44 D O F J E G,
  .j44 D O F J G L, .j44 D O F J I L, .j44 D O F K E I, .j44 D O F K J L, .j44 D O F M G L, .j44 D O F M I L, .j44 D O F M J K, .j44 D O F M J L,
  .j44 D O G I I L, .j44 D O G J E I, .j44 D O G K I L, .j44 D O G K J L, .j44 D O G M I J, .j44 D O J K G L, .j44 D O J M G L, .j35 D O F G I K,
  .j44 D Q E I G L, .j44 D Q E K I L, .j44 D Q E O G L, .j44 D Q F I G L, .j44 D Q F J G L, .j44 D Q F K G L, .j44 D Q F K J L, .j44 D Q F O G L
]
private def sp48 : List (OrigSpec) := [
  .j44 D Q G M I K, .j44 D Q G M I L, .j44 D Q G O I L, .j44 D Q I O G L, .j44 D Q J K G L, .j44 D Q J K G O, .j44 D Q J K I L, .j44 D Q J M G L,
  .j44 D Q J O G L, .j44 D Q M O G L, .j44 D Q M O I L, .j35 D Q M G I J, .j44 D R E I G L, .j44 D R E J G Q, .j44 D R G K I O, .j44 D R G K I Q,
  .j44 D R G M I L, .j44 D R I K G O, .j44 D R I K G Q, .j44 D R I O G L, .j44 D R J K G L, .j44 D R J K G Q, .j44 D R J K I O, .j44 D R J K I Q,
  .j44 D R J M G L, .j44 D R K M G L, .j44 D R K M G Q, .j35 D R F G I K, .j35 D R F G O Q, .j35 D R F J O Q, .j35 D R F K O Q, .j44 E L F J G I
]
private def sp49 : List (OrigSpec) := [
  .j44 E L F K G I, .j44 E L J K G I, .j44 E M F G J K, .j44 E M G J I K, .j44 E M G J J K, .j35 E M F G I J, .j35 E M F G I K, .j35 E M F G I L,
  .j35 E M F G J K, .j35 E M F G J L, .j35 E M J G I J, .j35 E M J G I K, .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G I,
  .j44 E O F K G L, .j44 E O F K I L, .j44 E O F K J L, .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M I K, .j44 E O F M I L,
  .j44 E O F M J K, .j44 E O F M J L, .j44 E O F M K L, .j44 E O G J I L, .j44 E O G K I L, .j44 E O G K J L, .j44 E O G M I J, .j44 E O G M I K
]
private def sp50 : List (OrigSpec) := [
  .j44 E O G M I L, .j44 E O G M J K, .j44 E O G M J L, .j44 E O J K G I, .j44 E O J K G L, .j44 E O J K I L, .j44 E O J M F M, .j44 E O J M G I,
  .j44 E O J M G K, .j44 E O J M G L, .j44 E O J M I K, .j44 E O J M I L, .j44 E O K M G L, .j44 E O L M I L, .j35 E O F G I J, .j35 E O F G I K,
  .j35 E O F G I L, .j35 E O F G I M, .j35 E O F G K M, .j35 E O F I K M, .j35 E O F J K M, .j44 E Q F J G I, .j44 E Q F J G L, .j44 E Q F J I L,
  .j44 E Q F K G I, .j44 E Q F K G L, .j44 E Q F M G I, .j44 E Q F M G K, .j44 E Q F M G L, .j44 E Q F M I L, .j44 E Q F M I O, .j44 E Q F M J K
]
private def sp51 : List (OrigSpec) := [
  .j44 E Q F M J L, .j44 E Q F M J O, .j44 E Q F M L O, .j44 E Q F O G I, .j44 E Q F O G K, .j44 E Q F O G L, .j44 E Q F O I K, .j44 E Q F O I L,
  .j44 E Q F O J K, .j44 E Q F O J L, .j44 E Q G K I L, .j44 E Q G M I K, .j44 E Q G M I L, .j44 E Q G O I K, .j44 E Q G O I L, .j44 E Q G O J K,
  .j44 E Q J K G I, .j44 E Q J K G L, .j44 E Q J M G I, .j44 E Q J M G L, .j44 E Q J M I K, .j44 E Q J M I L, .j44 E Q J O G I, .j44 E Q J O G K,
  .j44 E Q J O G L, .j44 E Q J O I K, .j44 E Q J O I L, .j44 E Q M O G I, .j44 E Q M O I L, .j35 E Q F J K M, .j35 E Q O G I K, .j35 E Q O J K M
]
private def sp52 : List (OrigSpec) := [
  .j44 E R F K O Q, .j44 E R F M G I, .j44 E R F M G K, .j44 E R F M G L, .j44 E R F M G Q, .j44 E R F M I L, .j44 E R F M I O, .j44 E R F M I Q,
  .j44 E R F M J L, .j44 E R F M L O, .j44 E R F M O Q, .j44 E R F O G I, .j44 E R F O G L, .j44 E R F O G Q, .j44 E R F O I K, .j44 E R F O I L,
  .j44 E R F O I Q, .j44 E R F O J L, .j44 E R F O L Q, .j44 E R G M I O, .j44 E R G M J O, .j44 E R G M L O, .j44 E R G M O Q, .j44 E R G O I K,
  .j44 E R G O K Q, .j44 E R I O G Q, .j44 E R J K G Q, .j44 E R J K I Q, .j44 E R J M G K, .j44 E R J M G L, .j44 E R J M G O, .j44 E R J M G Q
]
private def sp53 : List (OrigSpec) := [
  .j44 E R J M I L, .j44 E R J M I O, .j44 E R J M I Q, .j44 E R J O G I, .j44 E R J O G L, .j44 E R J O I L, .j44 E R J O I Q, .j44 E R K M G O,
  .j44 E R K M G Q, .j44 E R K M I L, .j44 E R L M G O, .j35 E R F G I J, .j35 E R F G I K, .j35 E R F G I M, .j35 E R F G I O, .j35 E R F G I Q,
  .j35 E R F G K M, .j35 E R F G K O, .j35 E R F G K Q, .j35 E R F G L M, .j35 E R F G L O, .j35 E R F G L Q, .j35 E R F G M O, .j35 E R F G M Q,
  .j35 E R F G O Q, .j35 E R F I K M, .j35 E R F I K O, .j35 E R F I K Q, .j35 E R F I L M, .j35 E R F I L O, .j35 E R F I L Q, .j35 E R F I M Q
]
private def sp54 : List (OrigSpec) := [
  .j35 E R F I O Q, .j35 E R F J K M, .j35 E R F J K O, .j35 E R F J L O, .j35 E R F J M O, .j35 E R F J M Q, .j35 E R F J O Q, .j35 E R F K L O,
  .j35 E R F K L Q, .j35 E R F K O Q, .j35 E R F L O Q, .j35 E R F M O Q, .j35 E R M G I J, .j35 E R M G I K, .j44 E S F M I R, .j44 E S J K M O,
  .j35 E S F F M O, .j35 E S F G K M, .j35 E S F G K O, .j35 E S F G K R, .j35 E S F G M O, .j35 E S F G M Q, .j35 E S F G M R, .j35 E S F G O Q,
  .j35 E S F I K M, .j35 E S F I K O, .j35 E S F I K R, .j35 E S F J K O, .j35 E S F J K R, .j35 E S F J M O, .j35 E S F J M R, .j35 E S F J O R
]
private def sp55 : List (OrigSpec) := [
  .j35 E S F K L R, .j35 E S F K Q R, .j35 E S F L O R, .j35 E S O K L R, .j35 F M G G I J, .j35 F M G G I K, .j35 F O K G I L, .j35 F O M G I J,
  .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G J K, .j35 F O M G J L, .j35 F O M G K L, .j35 F O M J K M, .j44 F Q M O G I, .j44 F Q M O G K,
  .j44 F Q M O G L, .j44 F Q M O I L, .j44 F Q M O J K, .j44 F Q M O J L, .j44 F Q M O K L, .j35 F Q K G I L, .j35 F Q M G I J, .j35 F Q M G I L,
  .j35 F Q M G J K, .j35 F Q M G J L, .j35 F Q M J K M, .j35 F Q O G I J, .j35 F Q O G I K, .j35 F Q O G I L, .j35 F Q O G J K, .j35 F Q O G J L
]
private def sp56 : List (OrigSpec) := [
  .j35 F Q O G K L, .j35 F Q O J K M, .j44 F R K M M Q, .j44 F R M O G I, .j44 F R M O J Q, .j35 F R K G I O, .j35 F R K J K M, .j35 F R M G I J,
  .j35 F R M G I K, .j35 F R M G I L, .j35 F R M G I O, .j35 F R M G I Q, .j35 F R M G J K, .j35 F R M G J O, .j35 F R M G L O, .j35 F R M G L Q,
  .j35 F R M G O Q, .j35 F R M I L O, .j35 F R M I O Q, .j35 F R M J K M, .j35 F R M J K O, .j35 F R M J K Q, .j35 F R M J L O, .j35 F R M J L Q,
  .j35 F R M J O Q, .j35 F R M K L Q, .j35 F R M K O Q, .j35 F R M L O Q, .j35 F R M M O Q, .j35 F R O G I K, .j35 F R O G I L, .j35 F R O G I Q
]
private def sp57 : List (OrigSpec) := [
  .j35 F R O G J K, .j35 F R O G L Q, .j35 F R O I K Q, .j35 F R O I M Q, .j35 F R O J K M, .j35 F R O J K Q, .j35 F R O J L Q, .j35 F R O J M Q,
  .j35 F R O K L Q, .j35 F R O M O Q, .j44 F S M R G I, .j44 F S M R J Q, .j44 F S O Q M O, .j44 F S O R G I, .j44 F S Q R M Q, .j35 F S K J K M,
  .j35 F S M G L R, .j35 F S M I O R, .j35 F S M I Q R, .j35 F S M J K M, .j35 F S M J K O, .j35 F S M J K Q, .j35 F S M J K R, .j35 F S M J M O,
  .j35 F S M J M R, .j35 F S M J O R, .j35 F S M K L R, .j35 F S M K Q R, .j35 F S M O Q R, .j35 F S O G J K, .j35 F S O G L R, .j35 F S O G O R
]
private def sp58 : List (OrigSpec) := [
  .j35 F S O J K M, .j35 F S O J K R, .j35 F S O J M O, .j35 F S O J M Q, .j35 F S O J M R, .j35 F S O K L R, .j35 F S O M O Q, .j35 F S O M Q R,
  .j35 F S O O Q R, .j35 F S R G I L, .j35 F S R G J L, .j35 F S R G L Q, .j35 F S R G M Q, .j35 F S R I O Q, .j35 F S R J K M, .j35 F S R J K Q,
  .j35 F S R J M O, .j35 F S R J M Q, .j35 F S R J O Q, .j35 F S R K L Q, .j35 F S R K O Q, .j35 F S R M O Q, .j35 F S R M O R, .j44 F T M R G I,
  .j44 F T M S J K, .j44 F T M S K L, .j44 F T Q S G I, .j44 F T R S G I, .j44 F T R S M O, .j35 F T M J K M, .j35 F T M J K O, .j35 F T M J K R
]
private def sp59 : List (OrigSpec) := [
  .j35 F T M J O R, .j35 F T M J O S, .j35 F T M J Q R, .j35 F T M J R S, .j35 F T M K Q S, .j35 F T M K R S, .j35 F T M O Q R, .j35 F T M O Q S,
  .j35 F T M O R S, .j35 F T O G I J, .j35 F T O J K M, .j35 F T O J K O, .j35 F T O J M R, .j35 F T O J M S, .j35 F T O J Q R, .j35 F T O K Q S,
  .j35 F T O K R S, .j35 F T O M Q S, .j35 F T O M R S, .j35 F T R J K M, .j35 F T R J M O, .j35 F T R J M Q, .j35 F T R J M S, .j35 F T R K O S,
  .j35 F T R M O S, .j35 F T R M Q S, .j35 F T R O Q S, .j35 F T R O R S, .j35 F T S G I L, .j35 F T S G K L, .j35 F T S G O Q, .j35 F T S G O S
]
private def sp60 : List (OrigSpec) := [
  .j35 F T S I O Q, .j35 F T S J M O, .j35 F T S J M R, .j35 F T S K O Q, .j35 F T S M O Q, .j35 F T S M O R, .j35 F T S O Q R, .j35 F T S O R S,
  .j44 G O J K I L, .j44 G O J M I K, .j44 G O J M I L, .j44 G O K M I L, .j44 G O K M J K, .j44 G Q J K I L, .j44 G Q J M I L, .j44 G Q J M L O,
  .j44 G Q J O I L, .j44 G Q J O K L, .j44 G Q K M I L, .j44 G Q M O I L, .j44 G Q M O J K, .j44 G Q M O J L, .j44 G R J K I Q, .j44 G R J K L Q,
  .j44 G R J K O Q, .j44 G R J M I Q, .j44 G R J M L O, .j44 G R J M L Q, .j44 G R J M O Q, .j44 G R J O I Q, .j44 G R J O L Q, .j44 G R K M I Q
]
private def sp61 : List (OrigSpec) := [
  .j44 G R K M L Q, .j44 G R L M I O, .j44 G R L M I Q, .j44 G R L O I Q, .j44 G R L O K L, .j44 G R M O I L, .j35 G R M J O Q, .j44 G S K M L R,
  .j44 G S K O L R, .j44 G S K R L Q, .j44 G S M Q J K, .j44 G S O Q J L, .j44 G S O R J L, .j44 I Q J K K L, .j44 I Q J M L O, .j44 I Q K M L O,
  .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K O Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R J O L Q, .j44 I R J O M Q,
  .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M O Q, .j44 I R L Q O Q, .j35 I R J L O Q, .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J M L Q
]
private def sp62 : List (OrigSpec) := [
  .j44 I S J M L R, .j44 I S J M Q R, .j44 I S J O L R, .j44 I S J O Q R, .j44 I S J R L Q, .j44 I S J R O Q, .j44 I S K M L Q, .j44 I S K M L R,
  .j44 I S K M O Q, .j44 I S K M Q R, .j44 I S K O L R, .j44 I S K O Q R, .j44 I S K R L Q, .j44 I S K R O Q, .j44 I S M R O Q, .j44 I T K M O S,
  .j44 I T K M Q R, .j44 I T K M Q S, .j44 I T K M R S, .j44 I T K O Q R, .j44 I T K O Q S, .j44 I T K O R S, .j44 I T K R O S, .j44 I T K R Q S,
  .j44 I T M O Q R, .j44 I T M O Q S, .j44 I T M O R S, .j44 I T M R O S, .j44 I T M R Q S, .j35 I T J L Q S, .j44 J R M O L Q, .j35 J R O M O Q
]
private def sp63 : List (OrigSpec) := [
  .j44 J T M O K M, .j35 J T M L Q R, .j44 K R M O L Q, .j35 K R M L O Q, .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M O Q R, .j44 K S M Q L O,
  .j44 K S M Q L R, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S O R L Q, .j44 K S Q R L Q, .j44 K S Q R O Q, .j35 K S M L O R, .j35 K S M L Q R,
  .j35 K S M O Q R, .j35 K S O L Q R, .j35 K S R L O Q, .j44 K T M O O S, .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q O S,
  .j44 K T M R O Q, .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S L Q, .j44 K T M S O Q, .j44 K T M S Q R, .j44 K T O R L Q
]
private def sp64 : List (OrigSpec) := [
  .j44 K T O R Q S, .j44 K T O S Q R, .j44 K T Q R L S, .j44 K T Q R R S, .j44 K T Q S L O, .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S O Q,
  .j44 K T R S Q R, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q R, .j35 K T M O Q S, .j35 K T M O R S,
  .j35 K T O L Q S, .j44 L R M O O Q, .j44 L S M O O R, .j44 L S M O Q R, .j44 L T M O Q R, .j44 L T M O Q S, .j44 L T M O R S, .j44 L T M R O S,
  .j44 L T M R Q S, .j44 L T O Q Q S, .j35 M S O O Q R, .j35 M S R O Q R, .j44 M T O Q Q S, .j44 M T O S Q S, .j44 M T R S O Q, .j35 M T O O Q R
]
private def sp65 : List (OrigSpec) := [
  .j35 M T R O Q S, .j35 M T S O Q R, .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))))) (.node (.node (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))) (.node (.node (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56)))) (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))) (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P L R S,N F M O,N L O Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k D R O,k D T B,k E E T,k E F A,k A D S,k A A D,k A A E,k A S T,k E F M,k A R L,k G A T,k K B L,k B M I,k B Q R,k A S S,k F G S,k F O S,k J I M,k F T Q,k B Q S,k E T K,k F D M,k G I A,k D R A,k F A B,k J M F,k J O S,k G G T,k I F I,k D J A,k D I I,k I F F,k I F D,k E A L,k D M A,k G S E,k I D R,k B T J,k D B I,k G I K,k G J B,k F F T,k E M Q,k D J K,k G D G]), ([P K M T,N E G I,N B F J,P D E J,P B F K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k D Q L,k A S T,k A R M,k A S S,k F O S,k E M Q,k D R A,k G D G,k G G T,k D B I]),
  ([N E G I,P B F K,N F M O,N Q R S,P Q R T,N B F J,P D E J,N A M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E B,k D Q L,k D R O,k E E R,k E E S,k E T J,k F B G,k K B M,k A R M,k G I A,k G B O,k K B J,k A L I,k D S G,k A G S,k E J K,k D O R,k I T J,k B J I,k G G I,k D L G,k I T I,k G D I,k D D D]), ([N K M T,N B E G,N E J O,P A E J,P Q R T,N A M O,P B J K,N Q R S],[k A A A,k A A B,k A A O,k E E S,k K B M,k K B J,k E F D,k E E F,k A G I,k G G J,k F K I,k A B B,k I K G,k D A G]),
  ([P B F K,N B F J,P D E J,N F M O,P Q R T,N A M O,N Q R S,N B M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k A F G,k K E D,k D R O,k D T Q,k E E R,k G O J,k A S T,k F B G,k G I A,k G I E,k G B O,k A S S,k D E F,k I D S,k K E E,k E A L,k E M Q,k J I M,k G D G,k F A B,k D B L,k I F F]), ([N A D E,N E F M,N F M O,N L O Q,N E J K,N D E I,N D E G],[k A A B,k D B L,k D B I,k I F F,k I D S,k E A L]),
  ([P E G I,N I J M,N J M R,N Q R S,N E J M,N B F J,N F M O,N E F M,N L O Q,N J M Q,N E J K],[k A A B,k A A J,k A A M,k A A O,k D R S,k E A A,k I F A,k I J T,k I D S,k A A D,k J Q D,k G I A,k E B F,k E A L,k D L A,k I M T,k I F F,k G I D,k D J A,k B T L,k J Q B,k I A G,k E E F]), ([P K M T,N B F K,N F M O,P Q R T,N Q R S,N J M R,N B F J,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D F Q,k D R O,k D T B,k D T Q,k E E R,k E E S,k A A F,k G I I,k A A D,k B K O,k J I M,k G I A,k A R L,k G B O,k B K M,k F A B,k A S E,k F O S,k B Q B,k F B O,k F M L,k D Q D,k D R A,k E L G,k F R K,k G G T,k B L M,k D I K,k K E I,k A O D,k A G S,k D G Q,k B T J,k A R S,k J L O,k E J K,k F R J,k G A S,k D I I,k G J B,k I F D,k D M A]),
  ([N B F J,P D E J,N F M O,N Q R S,N B M O,N J M R,P Q R T,N A M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K E F,k B G R,k D T B,k D T Q,k E E R,k E E S,k G O J,k A S J,k A D S,k G O F,k A A D,k F B G,k K E J,k B G Q,k A R L,k G B O,k A D R,k K B J,k K B M,k D S T,k E E F,k E J K,k D G A,k D S G,k A R K,k B J I,k A S Q,k A T A,k I T J,k G O K,k I T I,k F S K,k G A K,k D R A,k I K G,k G G T,k A I I,k D G Q,k B T L,k G I E,k I K E,k G I D,k D A G,k E B F,k D K M,k D L A,k I G Q,k I F A,k J S A,k E M B,k J I O]), ([P D E J,N B M O,P Q R T,N F M O,N Q R S,N J M R,N A M O],[k A A J,k A A K,k A A O,k A A Q,k K E K,k F B G,k F G S,k G Q A,k K B M,k D S G]),
  ([P B F J,N B M O,P Q R T],[k A A A,k A A K,k A A O,k A A Q,k G Q A,k F G S,k E F D,k K B M]), ([N K M T,N F M O,P Q R T,N Q R S,N B M O,N A M O,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B G R,k D T B,k D T Q,k E E R,k E E S,k G O F,k A A D,k K B M,k B G Q,k A R L,k G B O,k K B J,k E F D,k D S T,k E E F,k E J K,k G G O,k G O R,k I F G,k I T J,k A R K,k B J I,k F A B,k D E R,k G O K,k I T I,k J I O,k J J E,k A D K,k I J D,k D D T,k A I I,k I J A,k B T L,k E B F,k G G S,k J S A,k D K M,k I G Q]),
  ([P E G I,N I J M,N J M R,N Q R S,N J K Q,N D J K,N D E I,N F K O,N B F J,N L O Q],[k A A B,k A A J,k A A M,k A A O,k A A Q,k E A A,k D F Q,k D O F,k A A D,k J Q D,k A S S,k B A D,k E T K,k I D R,k I E Q,k E A L,k D L A,k I E S,k G I D,k D J A,k B T L,k J Q B,k I B B,k E E F]), ([P M O R,N J M O,N J M R,P Q R T,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E T E,k F K S,k G B J,k B G R,k D R O,k D T B,k D T Q,k E E R,k A A D,k B S L,k A A E,k A S T,k K E M,k A R L,k G B O,k K E L,k A S S,k G I A,k E F M,k D J K,k E T K,k K E O,k B K O,k E R O,k F F T,k F O S,k J I M,k B K M,k D E R,k F A B,k F M L,k A D K,k I F G,k I F I,k E B K,k A J I,k G B B,k J T M,k A J G,k F M B,k D A A,k F F B,k K E Q,k A G S,k D D T,k B T J,k A R S,k J L M,k G I K,k E J K,k D M A,k F R J,k I E R,k D E D]),
  ([P M O S,N K M O,P O S T,P Q R T,N J M R,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R R,k B G R,k D F D,k D M K,k D T Q,k E E S,k A A D,k B S L,k A A E,k A S T,k F T D,k B G Q,k B R J,k G A D,k B S D,k K E R,k B M Q,k B R B,k E G E,k J S T,k E F E,k G E K,k E E F,k E J K,k F F J,k I B I,k I B J,k B T L,k B T R,k F E B,k G K E,k D K M,k F J L,k D Q D,k I T G,k I T O,k F A B,k D L D,k J I O,k J S A]), ([N E G I,N G I L,N M O S,P J K O,N J M Q,P M O T,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A M M,k D G Q,k D Q L,k D M K,k D R O,k A A D,k A M K,k G G T,k A R M,k G I F,k G I A,k D R A,k D R F,k A I T,k D B L,k I T J,k F Q K,k A I S,k G B T,k E G F,k B T R,k E O A,k G K E])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P G I K,P E G I,N Q R S,P J K O,N M O Q,P M O T,P I K M,P Q R T],[k A A G,k A A J,k A A K,k A A M,k I E E,k E T R,k F A B,k I T G,k I T O,k J I O,k E B F,k J S A]), ([P E G I,N B F J,P M O T,N Q R S,N M O S,P Q R T,N M O R,P J K O,N M O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B R L,k B G R,k D T Q,k E E S,k A D S,k A A D,k A S T,k F S S,k F T B,k B G Q,k F D J,k E I B,k J S T,k E K M,k K F A,k E E F,k G A F,k D E K,k D G F,k D K M,k G D B,k G D K,k G I D,k B T L,k I A L,k I B F,k A E L,k F F F,k F F K,k E G D,k I B K,k G K Q,k E G S,k E O A,k J B B]),
  ([N B F J,N M O S,P M O T,P Q R T,N M O Q,P J K O,N Q R S,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B R L,k K F B,k D M K,k D R O,k D T B,k E E S,k A A D,k A S T,k F S S,k F T B,k G I A,k A R L,k J S T,k E K M,k A G S,k A S E,k E J K,k G A F,k B T J,k F R R,k K E T,k J A F,k J L O,k J M A,k F J O,k F Q K,k F E Q,k E G D,k I A S,k G K E,k B T R]), ([P M O T,P M R S,N K M S,P Q R T,P O S T,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D R O,k D T Q,k E E S,k E T J,k A A E,k A S T,k F S S,k B S B,k G A I,k B S D,k K E S,k B M T,k B R G,k B R Q,k E F F,k J S T,k K F D,k E E F,k E J K,k A F K,k E M K,k F I K,k F J O,k E G D,k J A E,k J A F,k F B D,k F G G,k E G S,k D A L,k F I R,k I T R,k I I F,k E T R,k D B L,k I E D,k G B T,k D G Q]),
  ([P B F J,N M O T,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A Q,k D T Q,k F G M,k F G O,k G K O,k K A B,k E K M,k D T J,k F J O,k A T E,k J A E,k F I R,k E G S]), ([P D E G,P G I K,N Q R S,N M O T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K F F,k B D O,k B G R,k D R O,k A A F,k K D Q,k A S T,k G G T,k A R M,k B G Q,k G I A,k B Q E,k D R A,k A S E,k D I R,k E L G,k F O M,k F R R,k K A B,k E F G,k E I S,k J M B,k I J K,k F A T]),
  ([N E G I,N M O T,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F F,k D Q L,k B G R,k D M K,k D R O,k E E R,k A A F,k A A D,k K D Q,k A S T,k A R M,k B G Q,k G I A,k G B O,k K D B,k B Q E,k A S E,k D Q M,k A G S,k E J K,k E L G,k K F G,k B T J,k B J I,k F R R,k G A F,k D B I,k D G Q,k D I L,k I T I,k J A F,k J A M,k J L O,k J M A,k E Q F,k F J O,k F J T,k G K A,k G M Q,k G M T,k D L G,k I A S,k I E G,k B T R,k G G R]), ([N E F O,N J K Q,P Q R T,N Q R S,N D E L,N M O T,P K M O],[k A A A,k A A G,k A A J,k A A M,k A A Q,k K F F,k K F I,k B I D,k D T S,k A A F,k A A D,k B K E,k I I B,k K D B,k B I K,k I J R,k E E F,k E B F,k I J S,k J S G,k A I I,k I G S,k B T L,k D K T,k G I D]),
  ([N I K M,N D E L,P Q R T,P J Q R,N Q R S,N M O T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E I E,k K F I,k D T B,k A A F,k E T J,k K D Q,k A S T,k B Q E,k A S M,k E L G,k F S I,k B I R,k E I S,k F T M,k K F J,k F A G,k J J J,k J J O,k J R R,k I I D,k E B F]), ([N D E L,N E F M,P Q R T,N Q R S,N M O T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F F,k K F I,k B G R,k D T B,k D T Q,k A A F,k A D S,k A A D,k K D Q,k A S T,k B G Q,k I E D,k K D B,k F D J,k B Q E,k A S M,k E G D,k E E F,k E L G,k F S I,k G A F,k B I J,k E G S,k K F K,k I E E,k D E K,k D K M,k G D B,k G D K,k G I D,k B T L,k A I I,k I A L,k I B F,k J J O,k G M R,k F A G,k E O I,k I J D]),
  ([N E F M,N M O T,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A O,k K F I,k K F L,k D T Q,k A A F,k K D Q,k F A L,k D S S,k K D B,k B Q E,k A I K,k G J S,k E E F,k E L G,k I I L,k F J O]), ([N M O T,P Q R T,P R S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S J,k K D Q,k A A E,k A R O,k K F M,k E T R,k I T M,k I T Q,k K A B,k E D L]),
  ([P E F M,N K M S,P Q R T,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F O,k D T B,k D T Q,k E T R,k E T S,k F A B,k B S R,k A A E,k A S T,k A R L,k I T F,k J A E,k J I M,k B S Q,k A S S,k E G S,k K B M,k E T K,k J I T,k E F D,k A T E,k A T D,k I T J,k D O T,k J I R,k B O T,k E G Q,k J I Q,k K F E,k E B Q,k B O E]), ([N F M O,P J K O,P Q R T,P R S T,N E F M],[k A A A,k A A B,k A A J,k A A K,k A A O,k D Q D,k I F G,k B G R,k D R O,k A T D,k B S R,k A A E,k E T B,k F K Q,k G B K,k D J K,k B G Q,k B S Q,k G Q A,k K E L,k F T J,k G I A,k B L G,k D I R,k G A M,k I F E,k E I O]),
  ([P J M O,N B F J,P Q R T,N M O Q,P J K O,N Q R S,P M O T,P O S T],[k A A K,k A A Q,k B R O,k A S T,k B S Q,k G A D,k G A B,k K F D]), ([N M O R,N B F J,P Q R T,P R S T,N M O Q,P J K O,P O S T],[k A A G,k A A K,k A A O,k A A Q,k K F O,k A A F,k A A E,k F S S,k E L D,k K F D,k K F S,k K E S,k B L J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N B F J,P J K O,P R S T,P Q R T,P O S T,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K F O,k K F R,k B G R,k D F D,k D M K,k D T Q,k E E S,k A A D,k B S R,k A A E,k G B G,k B S Q,k K F S,k K F T,k F T J,k E G D,k F J K,k G B J,k F M L,k G E K,k G K E,k J T K,k F F I,k B T R,k E F S,k I B J,k J S S,k E J K]), ([P J K O,N E F M,P Q R T,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K F O,k K F R,k K G A,k D R O,k D T Q,k E E S,k A A E,k A S T,k G B G,k E M K,k F G O,k F G S,k G K O,k F I K,k E K M,k K B J,k E G D,k F J O,k E J K,k F B D,k F G G,k I E D,k I I M,k J A F,k D B L,k D G Q,k G B T]),
  ([N E G I,N K M S,P Q R T,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F O,k K F Q,k D Q L,k B G R,k D R O,k E E R,k A A D,k B S R,k A A E,k A S T,k F S S,k K G B,k A R M,k B G Q,k G B O,k B R M,k B S Q,k A S S,k E F D,k D Q M,k E F M,k B S E,k A L M,k E S T,k F K L,k G B B,k K B M,k F T E,k A D Q,k A G J,k B A F,k I E T,k F G S,k F M R,k F O S,k G I A,k E I I,k D R A,k A G S,k G A I,k K F E,k G G T,k B T J,k K E K,k D G Q,k D J K,k A R S,k I T E,k F F T,k E J I,k G I K,k F R G,k D M A]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K F O,k B G R,k D R O,k D T Q,k E E R,k A D S,k A A D,k B S R,k A A E,k A S T,k B J Q,k B G Q,k G B O,k B R M,k B S S,k A S S,k A T J,k E F M,k B S E,k B S G,k E T K,k E T Q,k F T E,k F T F,k D Q A,k K F Q,k K G D,k K G B,k I E D,k E F D,k E F E,k F M G,k G B B,k K B M,k B O J,k B A B,k F D M,k F G S,k F T M,k I D R,k G T K,k G I A,k E A L,k D A A,k I E S,k F F B,k D B L,k K E Q,k G A I,k D S O,k E I I,k J T J,k E R F,k F L I,k E D T,k D K M,k G S T,k G I D,k B T L]),
  ([N D G I,N M R S,P O S T,N E F R,P E G I,N E F M,N G I O,N I M Q],[k A A A,k A A B,k A A K,k A A Q,k D L B,k D K T,k B G R,k I O M,k B G Q,k J S K,k D K M,k F T E,k I E E,k E I I]), ([P G I K,P D G L,P O S T,N D E I,N E F R,N G I O,P E G I,P M O Q,P Q S T,N M R S,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A M I,k I E E,k A A F,k B R F,k A S T,k B G S,k E I I,k B R E,k F T E,k I O R,k I Q S,k F S T,k K D R,k I D S,k E D F,k E B B,k E A K,k G A G,k I Q R,k G S Q,k E D T,k J O O,k D I T,k E A O,k I Q L,k K D F]),
  ([N M R S,P K M T,N J K O,P O S T,N G I O,P E G I,P M O Q,P Q S T,N B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B I B,k D R Q,k D T R,k E F D,k B G R,k E E R,k A A D,k B R F,k B K A,k B K D,k J I M,k J K A,k B I A,k G I A,k B G Q,k B R E,k B I G,k F A B,k F A J,k D I S,k D J D,k I Q Q,k K G F,k G I D,k B T L,k K G G,k D E K,k E A D,k G D B,k I Q I,k F F B,k J T A,k J T J,k I A D,k E D T]), ([P K M T,N F M O,N B F J,P Q S T,P R S T,N J K O,P O S T,P M O Q,P E G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D R Q,k D T R,k E F D,k E F F,k E E R,k A A D,k G B S,k A S T,k B K A,k B K O,k J I M,k G I A,k J S R,k B K M,k F A B,k B R S,k F L D,k I F A,k F T F,k K G I,k B O F,k G A I,k J T A,k J Q D,k D E Q,k E B B,k G D B,k B O L,k G B D,k F F B,k F T O,k K E Q]),
  ([N E F M,N J M R,N O Q S,P E G I,N F M O],[k A A A,k A A B,k A A O,k I F A,k D T Q,k E B B,k I E D,k J Q D]), ([P M R S,N O Q S,P O S T,P R S T,N B F J,P E G I,P J O Q,P K O Q,N F M O,P M S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k D T Q,k E E R,k A D S,k E T J,k A A D,k A S T,k F T D,k B G Q,k F D J,k G A I,k J T A,k K G K,k E D T,k E T T,k F A B,k G J M,k J D G,k D A S,k G T G,k I E L,k A B K,k B T L,k E B B,k E O T,k G I D,k J O T,k G R B,k D K M,k D L B,k J I Q,k I O L,k J S E]),
  ([P E F M,N M R S,P O S T,P E G I,N O Q S,P J K R,P J O Q,P K O Q,P F L O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k D M K,k D T Q,k A T G,k A D S,k A G O,k E L R,k E T J,k E T T,k F A B,k F T G,k B G Q,k F D J,k A T O,k J D A,k J D G,k J D K,k J I Q,k E F F,k A J M,k E G K,k I E L,k E D T,k K A I,k E B B,k G T G,k F D E,k J B T,k B T L,k D K G,k F E B,k J S E,k D K M,k I R M]), ([N D G I,N K M T,P O S T,P E G I,N E F M,N G I O],[k A A A,k A A B,k D L B,k B G R,k J R Q,k B G Q,k I E E,k D K M]),
  ([P G I K,P I O Q,N E F M,P Q S T,N D E I,N K M T,P O S T,P D G L,N G I O,P E G I,P M O Q,N M R S],[k A A J,k A A K,k A A M,k A A O,k A A Q,k I E E,k K G G,k B R F,k J R Q,k F A J,k B R E,k D J I,k F S T,k I I O,k E I G,k J K I]), ([N F M O,P E G I,P O S T,P Q S T,P M O Q,N B F J,P R S T,P M S T,N J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G J,k B I B,k D R Q,k D T R,k E F D,k E F F,k E E R,k A S J,k A A D,k B R F,k A S T,k B J Q,k F T F,k G I A,k K B O,k K B I,k A R O,k B R E,k A T J,k E G M,k I T L,k F S T,k E T Q,k K G L,k K A F,k D Q B,k B O E,k E F J,k K G M,k I E D,k I F A,k E B B,k K G O,k G I D,k B T L,k K G Q,k B D T,k E A O,k I F F,k A I T,k D B L,k A I I,k D J S,k I F D,k E D T,k I R J,k J O O,k E Q T,k J K D]),
  ([N G I K,N O Q S,N J K O,N B F M,N E F R,N B F J,N K M O],[k A A A,k A A B,k A A J,k A A M,k A A O,k E A D,k B I B,k D R Q,k D T R,k E E R,k A A D,k B I A,k G I A,k B E E,k D K O,k D I S,k E B B,k G I D,k I Q I,k I Q R,k B T L,k J T A,k G S Q,k E D T]), ([N M R S,P D G L,P E G I,N E F R,P O S T,N D E I,P G I K,P M O Q,P Q S T,N J K O,N E F M],[k A A Q,k I E E,k K G G,k E I I,k I G A,k I Q S])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D G L,N B F M,N J K O,N O Q S,P R S T,P F M S,P E G I,N E F R,P O S T,N D E I,P G I K,P M O Q,P Q S T,N E F M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G T,k B I B,k E E R,k A D S,k A A D,k B B J,k F T D,k E G M,k F E A,k J T A,k I D M,k E D T,k D A B,k I A D,k G K I]), ([P M R S,N B F M,N E J O,P B D G,N J K O,P E G I,N O Q S,N D G I,N G J M,N I K M,P R S T],[k A A K,k A A O,k A A Q,k A S T,k F T D,k G A I,k J Q J,k J M L,k D L A,k D M I,k I G A,k G L B,k G K M]),
  ([P E G I,N J K O,P O S T,P R S T,N B F J,P M O Q,P Q S T,P M S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G R,k B I B,k D R Q,k D T R,k E F F,k A A D,k B R F,k B K A,k B K D,k F T F,k E T R,k F J I,k G B I,k A M F,k G I A,k B R E,k B I G,k B A G,k B M T,k E G M,k I E G,k D J D,k J K F,k B B E,k D L G,k F A J,k I Q Q,k I R E,k K G S,k I E E,k K I A,k B T L,k G I D,k G K A,k K I B,k E I I,k K G F,k I Q S,k I G A]), ([N D G L,P E G L,P O S T,N M R T,N G L O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A I G,k D D J,k D M D,k E E R,k A A F,k A I J,k K D F,k K B I,k D L T,k A D E,k J K A,k I Q A,k E Q T]),
  ([P K M R,N O Q S,N E F M,N B F J,P Q S T,P O S T,N J K O,N E G I,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B I B,k D Q L,k D R Q,k E E R,k A A D,k A S T,k F T E,k B I A,k E G M,k A R M,k G I A,k A S S,k D Q O,k F O Q,k A G S,k F M O,k D R A,k B T J,k E I G,k G G T,k D B I,k D G Q,k A D A,k A R S,k J L G,k A B T,k E J F,k F R F,k G A O,k D I G,k K I E,k G J B,k A F T,k E M M,k F J Q,k A A T,k G D G,k I I S,k D J K,k D A K,k F F R]), ([P B F M,P I L O,N D E I,N E G I,N E F M,N B F G,P F M R,P M R T,P M O Q],[k A A G,k A A O,k E O F,k F J I,k I F F,k I T I,k D B L,k D G Q,k G B T]),
  ([N O Q S,N E F M,N E G I,N J K O,P M O Q,N M R S,P O S T,N B F J,P Q S T,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E K B,k D Q I,k D O D,k B I B,k D Q L,k D R Q,k E F F,k E E R,k A S J,k A A D,k B R F,k B I A,k G I F,k G I A,k A R O,k B R E,k A K S,k A G S,k F R B,k F S T,k B T J,k K I F,k E D G,k E I I,k J T A,k K A I,k E J F,k K I G,k G K B,k G K F,k G T T,k B T R]), ([P O Q S,N M R S,P Q S T,P M O Q,P K O Q],[k A A K,k A A Q,k K D R,k J T J,k F T E]),
  ([P K M R,N O Q S,N B F J,P Q S T,P O S T,N J K O,N E G I,N K M Q],[k A A J,k A A K,k A A M,k A A Q,k K I F,k J D A,k E T T]), ([P E F M,P J K R,N E G I,N B F J,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k D Q L,k E T R,k E T T,k A R M,k I T I,k J B L,k D G Q,k D R A,k G G T]),
  ([N M R S,N E G I,N B F J,P M O Q,N J K O,P O S T,P Q S T,N K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B O E,k D M L,k D Q L,k D R Q,k E F D,k E F F,k E E R,k A A D,k B R F,k B K A,k E F J,k A R M,k G I F,k G I A,k K I J,k B R E,k A G S,k F S T,k K I K,k J T A,k K A I,k E J F,k K I L,k D Q I,k K I I,k K I G,k F O K,k D G S,k G T R,k G G T,k B T R,k D R E,k G K E,k F Q O,k E G K]), ([N G J K,P I L O,N B F J,N J K O,N E G I],[k A A J,k D R B,k J L G,k G G T,k D G Q]),
  ([N B F M,N O Q S,N G M R,N G J O,P D E G,P G J K],[k A A J,k A A O,k A A Q,k G J O,k G K S,k I M E,k G L T,k D K B]), ([N O Q S,N E F M,N B F J,P M R S,N G M R,N J K O,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E K B,k B I B,k D Q L,k D R Q,k E E R,k A A D,k F T D,k E G M,k A R M,k G I A,k J T A,k J O E,k A G S,k E D T,k E J F,k E L K,k B T J,k B F G,k K I O,k E R T,k F E D,k F O S,k I E G,k A K M,k K B M,k D I D,k I F K,k D M I,k B T G,k K I Q,k D B L,k F J R,k I L J,k J B R,k D K B,k G F S]),
  ([N E F M,N E G I,N B F J,N J M R,N Q R S,N J K O,P Q S T,P M O Q,P M R S,N G M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k D F Q,k K I R,k D Q L,k D R Q,k E F D,k B G R,k E E R,k A A D,k A S S,k A R M,k G I A,k G B D,k K B O,k G B Q,k A L M,k A G S,k B A D,k B K O,k F O S,k E F M,k B T J,k B K M,k D L G,k D R A,k K I O,k I E T,k F E J,k G G T,k B J I,k E J K,k J M K,k D I I,k I E R,k D M A,k G I K,k G J B,k F F T,k K E B,k D J K]), ([N J K O,P M S T,P Q S T,P M O Q,P R S T,P O S T,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K I D,k B I B,k D T D,k E F D,k E E R,k G B S,k A S T,k F T F,k A R L,k A S S,k K I M,k A S E,k E T K,k B O F,k G A I,k F R T,k J T A,k K I S,k E T T,k F A B,k J I M,k K B O,k E G M,k E J F,k J D G,k K I L,k G L F,k E F J,k D K B,k J J D,k I K R])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E F M,N O Q S,P F J O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D T Q,k E T R,k E T T,k I T F,k J D G,k E G M]), ([P E G I,P F M O,P O S T,P E J O,N J M O,N O Q S,N E F M,N E F O],[k A A A,k A A B,k A A J,k A A M,k A A O,k D T Q,k I E D,k I G O,k E G F,k E G M,k J K G,k I R E,k F A J]),
  ([N O Q S,P J K O,N Q R T,N D E I,P O S T,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k D M K,k D T B,k E F A,k A T D,k F T K,k A A D,k F T G,k A S T,k B G Q,k A R L,k K J A,k B O M,k D S Q,k E D I,k E I L,k F T T,k D I R,k A S E,k E F I,k I F E,k I G J,k F R K,k F J I,k J E I,k I F Q,k G J Q,k F A E,k G J O,k D J K,k A Q M,k K J B,k A G S,k D B I,k D G O,k B T J,k J L I,k G K A,k D L G,k B F A,k F Q B,k I E G,k F Q Q,k K A T,k D I D,k E G M,k E G B,k G S M,k J G J,k J O K,k E Q S,k I Q G]), ([N B F M,P L Q R,P R S T,N K M R,N D E G,P B D G,P D G K,P D E J,P J K O,N F M O],[k A A B,k A A J,k A A M,k A A O,k G K B,k G L R,k B J S,k G J M,k J M R,k G J J,k J T A,k D I I,k D M A,k I F D]),
  ([N E G I,N E F M,N F M O,N B F K,N D E G,P J K O,P A B F,P M R T,P R S T,N J O Q,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D G O,k D G Q,k D G S,k I F G,k A G S,k B J S,k E E S,k A A D,k F T G,k A A E,k F T E,k A R Q,k A R S,k I T I,k F O K,k D J K,k B T J,k B M D,k I T L,k B J E,k D I E,k E J K,k I F B,k D L O,k K J E,k E O F,k J B Q,k J D I,k D I I,k G J B,k I F D,k D M A]), ([N E F M,N J O Q,N A M O,N F M O,N B F J,N I O Q,P J K O,P M R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D F R,k I F G,k B G R,k D R O,k D T B,k D T Q,k E E S,k A A D,k F T G,k A A E,k A S T,k F T E,k A T B,k D J K,k B G Q,k G I A,k A R L,k B M D,k D I R,k D J F,k I T J,k I F E,k D R A,k E A F,k G G T,k K E G,k G D G,k G G L,k G G I,k K J F,k I D S,k I E D,k I E E,k I F A,k E A L,k E I I,k D L A,k A Q E,k I F F,k G A I,k G I D,k G G M,k D J A,k B T L,k J Q B,k A I I,k E E F,k I K G]),
  ([P E G I,N E M O,N B F J,N K O T,P Q S T,N J K Q,N D J K,N Q R S,N E F O,N F O R,N J O R,N I J O,N L Q S,N F O Q,N F K L],[k A A A,k A A J,k A A M,k D O I,k D F S,k D R T,k E A B,k I J A,k D T I,k A A D,k A T B,k G I A,k E B F,k J O M,k A L O,k I L R,k I D R,k D J J,k E A S,k J S B,k J Q E,k I G Q,k E E F,k D K M,k I A G,k G I D,k B T L]), ([P J K O,P M O Q,P Q S T,P R S T,N B F J,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G E,k B G R,k B J R,k D R O,k D T B,k D T Q,k E E S,k A T D,k A D S,k A A D,k G B S,k B G Q,k G I A,k A R L,k A S O,k A T B,k A T K,k D I R,k K J D,k E T D,k F K R,k F M I,k F S L,k G A L,k G B I,k K D R,k G G Q,k G O F,k G O L,k G O M,k I T F,k I T J,k I T K,k K J G,k D R A,k E T T,k F A B,k G G T,k J D B,k J I M,k J I O,k J J F,k K B K,k I J E,k D K J,k E B S,k E I S,k J D D,k E B O,k J J B,k K A R,k B A E,k I A O,k J I R,k D A A,k E G Q,k G O O,k J J G,k K J I,k D B I,k D G Q,k J A D,k E J K,k I L T,k J D F,k D J T,k G E J]),
  ([P M O Q,P O S T,P Q S T,P R S T,N B F J],[k A A A,k A A K,k A A Q,k K J J,k F S O,k E F F,k K I T,k K A A,k B R S]), ([P E F M,N E G I,P Q S T,P J K O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k D Q L,k A T D,k E T R,k A R M,k A T M,k I T O,k I T J,k E B T,k D G T,k D R A,k F A M]),
  ([P D E G,P L Q R,P Q S T,P R S T,P F M O,P J K O,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k D T B,k E E S,k E E T,k G G T,k A S T,k A R L,k B M G,k D R A,k A S E,k F O M,k F O T,k F Q A,k F Q B,k J S T,k E F I,k B O M,k K A R,k G B I,k F J K,k F R M,k G J O,k D R K]), ([N B F M,P O R T,P D G J,P B D G,P R S T,P F G L,P L Q R,N L Q S,N M O Q],[k A A G,k A A K,k A A Q,k G K A,k D G B,k A A F,k A S T,k E B T,k E D R,k A T L,k G A B,k G K D,k E L D,k D M F,k G A M,k J D S,k J M O,k F K B,k G M L]),
  ([N F O R,N L Q S,P B D G,N B F J,P L Q R,P F G L],[k A A A,k A A B,k J D S,k B G R,k D M F,k E F S,k G I S,k J E E]), ([P D G L,N K O R,P A D E,N B F J,P Q S T,P F M O,P F O R,P R S T,P O Q S,P B D G,P G L O,P G L M],[k A A A,k A A B,k A A M,k G M O,k F E L,k G K D,k E Q L,k F K A,k F K B,k E L D,k E M S,k F J K,k G D G,k K A R,k D J K,k E F I,k I J G]),
  ([P B F M,N K O R,P A D E,N B F J,P Q S T,P F M O,P F O R,P R S T,P O Q S],[k A A A,k A A B,k A A G,k A A M,k A G D,k A A F,k E Q L,k F K A,k F K B,k E L D,k E M S,k F J K,k G D G,k K A R,k D J K,k E F I,k I J G]), ([P I K O,P F G L,P B D G,N M O Q,P R S T,P Q S T,P L Q R,P A D E,N B F J,N E F M,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D Q D,k B E D,k B D O,k B G R,k E E R,k E E S,k E E T,k A R Q,k F M S,k F M T,k F O A,k A A F,k A D S,k A S T,k B E B,k A R M,k B M G,k F Q T,k E F D,k K B R,k E D R,k E L A,k A D R,k B F K,k K J M,k E F S,k K J Q,k D I E,k F Q G,k E Q L,k K J R,k K J S,k D I D,k I G Q,k D M F,k I E G,k D L G,k G K A,k K J O,k J M K,k E L E,k K A R,k G A I,k B M O,k E D G,k G K B,k G K K,k D L S,k D A F,k I J B,k I O T,k J K J,k E M G])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N B F M,N K M O,N E F O,P E G K,P Q S T,P K O R,N K O Q,N M O Q,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k E D B,k E K G,k E F D,k D T B,k A S T,k G K B,k A R L,k D L O,k F O T,k I O S,k D L G,k F A J,k G K A,k J K J,k E B T,k I J B,k J K B,k D L S,k K A D]), ([N O R T,N E F O,N B F J,P A D E,P Q S T,P F M O,P E G K,N K O Q,N M O Q,P B D G,P G I K,N I K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k A M A,k E I Q,k B D O,k E F D,k A A F,k A D A,k A R M,k E L E,k A B T,k F O T,k F S Q,k D G G,k E I B,k K K A,k I E E,k E M S,k A A T,k G D G,k D A F,k D J K,k A E R,k F G A]),
  ([P F O R,P F G L,P R S T,P B D G,P L Q R,N M O Q,P Q S T,P F M O,N I K O,P A D E,N B F J,P G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k B D O,k E E S,k A R Q,k A A F,k E Q L,k A S T,k A R M,k F Q T,k E L A,k A S S,k B A F,k G B D,k E F D,k K J M,k D I E,k K K B,k F T J,k E I O,k K J S,k G B J,k J S T,k F O M,k F S S,k D L G,k K D D,k K J O]), ([P L Q R,N E G I,P R S T,N B F J,N M O Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k D R O,k E E S,k A A F,k A A D,k A A E,k B G Q,k G I A,k B Q E,k D Q M,k A G S,k E L G,k B T J,k F S T,k B M J,k E F D,k K J L,k D Q D,k K J M,k D B I,k D G Q,k D I A,k A R S,k K J T,k K K D,k J E M,k K J Q,k G B J,k K D D,k J S T,k F S S]),
  ([N F O R,N E G I,P Q S T,N B F J,N M O Q,N Q R S,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D Q L,k B G R,k D M K,k D R O,k A A F,k A A D,k B D A,k A S T,k A R M,k G I F,k B G Q,k G I A,k B Q E,k J A M,k J A S,k D Q M,k A G S,k E L G,k A M M,k D G Q,k B M J,k J A L,k A K D,k J E F,k A M K,k G G T,k E F D,k E I S,k A K B,k D B L,k D R A,k D R F,k J E D,k B T R,k G B T,k F O M,k I T J,k E F I,k K A D,k E O A,k F Q K,k G K E,k E G D]), ([P D E G,P M O T,N M O Q,N B F M,P I L Q,N G O Q,P I K M,N B F O,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k D M K,k D T B,k A A F,k G G T,k G M F,k A A D,k A R L,k D S R,k D R A,k I J O,k G J S,k B E T,k A I S,k F Q K,k B T R,k E G D,k G K E]),
  ([P M O T,N E F R,P I L Q,P M Q R,N B F M,N M O Q,N B F O,N J O Q,N E G I,N G O Q,P I K M,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K K G,k D Q L,k D M K,k A A D,k F S S,k A I A,k D G Q,k A R M,k E D B,k A G S,k J L R,k J M A,k B T J,k F E Q,k G M L,k D L G,k B E R,k F Q K,k E G D,k G K E,k G S G,k B T R,k I Q F,k I A S]), ([P I J M,P I K Q,N D G M,N E F R,P M Q R,N D E G,N A F M],[k A A A,k A A B,k B G R,k D M K,k B G Q,k G F M,k G S G,k D D L,k I Q F,k I A R]),
  ([N D E G,N B F O,P I L Q,P E I K,P Q S T,N E F R,N A F M,N Q R S,P J K Q,N E F O,P B D G,N M O Q,N E G I],[k A A A,k A A B,k A A G,k A A K,k A A Q,k D E J,k D G M,k D G Q,k D G R,k B G R,k D M K,k A A F,k A S T,k A M A,k A R M,k J A M,k J M A,k A S A,k B G Q,k B Q E,k E L A,k A T L,k G M Q,k E L G,k E S K,k G A L,k F S T,k J L R,k J L T,k G M L,k D L G,k B E R,k F Q B,k I E G,k F Q L,k E I S,k K K J,k E G J,k F R S,k D I L,k I A R,k G G G,k D D L,k G D Q]), ([P O R S,N B F M,N M O Q,N E G I,N K M O,P Q S T,N B F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D G B,k B M L,k D S M,k E I B,k E K G,k K G E,k K K E,k B G R,k D R O,k A S J,k A A D,k A A E,k A S T,k B A G,k G J R,k E K O,k E J L,k B G Q,k G I A,k A R O,k A T L,k K K F,k A G S,k D I R,k A S I,k G A L,k E S L,k F A E,k F K B,k J K K,k B T J,k F S B,k F S D,k A D M,k F A J,k K K I,k K A D,k D J Q,k E F I,k K K K,k G M F,k I J M,k I M G,k E I S]),
  ([P D E G,N B F M,P A D E,N G O Q,P M O R,P Q S T,N M O Q,P J K O,P I K M,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k D T B,k G G T,k G J O,k A S T,k A R L,k D R A,k D R K,k A S E,k B E T,k F O T,k B G L,k F R M,k F Q I,k B G K,k K A R,k D S L,k E R D,k E F I,k G J Q,k I J Q,k D J K]), ([N B F M,P A D E,N M O Q,N E G I,P Q S T,N B F J,N K M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D G B,k B M L,k E I B,k E K G,k K G E,k K K E,k K K L,k B G R,k D R O,k A S J,k A A D,k A A E,k A S T,k B A G,k B M J,k E K O,k E J L,k E K J,k B G Q,k G I A,k A R O,k A T L,k E F D,k K K F,k A G S,k D I R,k A S I,k G A L,k E Q L,k B T J,k F S B,k K K M,k D G Q,k J A M,k E S K,k F K A,k J K J,k A D M,k E Q T,k K K I,k K K K,k K A D,k E F I]),
  ([P A D E,N K M O,P Q S T,N B F J,P R S T,N M O Q,N E G I],[k A A A,k A A B,k A A G,k A A O,k K G E,k B M L,k E I B,k E K G,k K K E,k K K O,k D Q L,k B G R,k A A E,k B M J,k E J L,k G I F,k B G Q,k E F D,k K K F,k D Q M,k K J L,k F M O,k D Q D,k A G D,k K J S,k F K A,k B M Q,k J A M,k E M S,k D G Q,k G B T]), ([N A D E,P I L Q,P Q S T,P O Q S,N E F O,N G O Q,N D E I,N E G I],[k A A J,k D B L,k D B I,k I J F,k I J O,k F K A,k G M F]),
  ([N E G I,N M O Q,N B F J,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G E,k K K E,k D Q L,k B G R,k D R O,k A A F,k A S J,k A A D,k A A E,k A S T,k E J L,k A R M,k B G Q,k G I A,k B Q E,k E L A,k A R O,k A S S,k K K F,k D Q M,k A G S,k E L G,k E T K,k F A E,k B T J,k F S T,k B M J,k D O R,k E F D,k A S I,k F S B,k K K R,k K K Q,k B K B,k E S A,k F M M,k F O M,k E I G,k D L G,k D R A,k G A G,k F E F,k G E A,k J L O,k D G Q]), ([P K M O,N B F O,N E F O,P Q S T,N B F J,P E G I,P I L Q,N K M Q,P R S T,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B M K,k K G E,k B K B,k B G R,k D R O,k D T Q,k A A F,k A T D,k A A D,k A A E,k A S T,k F S Q,k F S S,k G O B,k I I B,k E K O,k B G Q,k G I A,k I G O,k E L A,k E L D,k D B G,k D J K,k D I R,k G A L,k G A M,k A A S,k G M G,k I I A,k J Q E,k J Q F,k G M R,k I K E,k E I G,k E E F,k E B F,k G A G,k I O E,k I B F,k D J J,k B T L,k J S I,k G I D,k I G S,k D K T])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D G I,P I K M,P J K O,N M O Q,P E G I,N E F O,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k B G R,k B G Q,k D K M,k I E E,k I G Q,k A L R,k F A B,k I K K,k J I O,k D L E,k J S B]), ([N F M O,P F G L,N I J O,P Q S T,N Q R S,N M O Q,P I L Q],[k A A A,k A A J,k A A K,k A A M,k A A Q,k B A T,k D Q D,k I T R,k I T T,k A D S,k J A J,k E T T,k F A B,k E E F,k B K E,k E F I,k F D J,k B M J,k J Q E,k B L D,k E F D,k D K I,k J D B,k J I R,k K A R]),
  ([P I K Q,P K Q R,P Q S T,P E I K,P O Q S,N E F O],[k A A J,k A A M,k I Q K,k I J E,k F A J,k J K J]), ([P L Q R,P J M O,P E I K,P I K O,N K M O,P Q S T,N G I K,P O Q S,N E F O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k E E S,k E E T,k A S T,k J S T,k B M G,k G A B,k K L D,k E A I,k K A D,k K A R,k J K B,k I Q J,k F A J]),
  ([N B F O,N E F O,P Q S T,N M O Q,P I L Q,N B F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K K S,k B G R,k D R O,k D T Q,k A A F,k A S J,k A D S,k A A D,k A A E,k A S T,k B G Q,k G I A,k I G O,k B Q E,k D T L,k E L A,k A S S,k D I R,k B Q D,k E L G,k E T Q,k E T K,k B J I,k F S T,k D Q A,k I G R,k B M J,k G M K,k D O R,k E F D,k A S Q,k A T A,k K K T,k F S L,k G A L,k E D B,k E I B,k D J F,k K L A,k A Q E,k G I D,k G M J,k A A R,k B T K,k B T L,k D B B,k A I I,k A J L,k K L B,k A G D,k G K Q,k G K R,k E G D,k D E K,k E A F,k G D B,k K L E,k G M R,k E E F,k I B F,k I J D,k I K G,k J K J,k G M G,k F A J,k G S J,k I R D]), ([N D G I,N E F O,P E G I,P Q S T,N M O Q,N I M Q,N G I Q,P J K O],[k A A K,k A A Q,k D K T,k D L E,k K L A,k I G S,k E I B,k J S I,k F S S]),
  ([N E F O,P I L Q,N M O Q,P R S T,P Q S T,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K K S,k K L F,k B G R,k D R O,k D T Q,k A A F,k A A D,k A A E,k A F M,k B G Q,k G I A,k I G O,k B Q E,k E L A,k D I R,k E L G,k F K A,k F S T,k D D S,k I J A,k I J E,k I J F,k B M J,k B I S,k A I T,k D B L,k E F D,k A G M,k A B S,k K L G,k G I D,k B T L,k A I I,k A J L,k I J D,k K L B,k E E F,k A M A,k J Q E,k I E D,k F K J,k E G D,k E L D,k E R I,k F S Q,k E I B,k G S L,k E A F,k K L E]), ([N F M O,P D G L,P Q S T,N Q R S,N M O Q,P I L Q,P J L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J A A,k D T Q,k A D S,k I T F,k F D J,k K L B,k A J Q,k A J L]),
  ([P D G L,P I L Q,N F O T,N Q R S,P Q S T,N F O R,N D E I,P E G I,N M O Q,P J L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K L J,k D I Q,k B G R,k D T Q,k A A F,k A S T,k J E B,k E T R,k A M F,k B G Q,k B Q E,k I E D,k I E G,k D I R,k E L G,k A M G,k J E F,k E G J,k J J S,k I I K,k I I M,k E D L,k A I T,k J E D,k A I I,k E B O,k I I L,k K A J,k E E F,k J J L,k J Q B]), ([P I L Q,N M O Q,N B F J,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K K S,k K L I,k B G R,k D R O,k D T Q,k A A F,k A D S,k A A D,k A A E,k A S T,k A G Q,k F A D,k F A E,k F A G,k G O E,k B G Q,k G I A,k G I E,k E L A,k A D R,k A S S,k F D F,k J A K,k J J I,k J J J,k F K M,k E T K,k B I F,k J S M,k E F D,k K L K,k J J K,k B T L,k D M F,k G I D,k D K M,k I K O,k E I S,k J E D,k E F I,k J J Q,k I I G,k I I I,k D L E,k D A G,k J R S,k J S B,k I E E,k I T G,k E M A]),
  ([N E F M,P O S T,P Q S T,N I L Q,N M O Q,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A Q,k D T Q,k E E S,k A A F,k A S T,k I E D,k E J B,k E G D,k I E F,k G A D,k E A S,k J T B,k K D D,k F S S]), ([P O S T,N B F J,P Q S T,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k K J K,k E E S,k A S T,k K K S,k K L L,k A S S,k K L M,k E T K,k E T R,k F A B,k J A B,k J I M,k I D R,k K B K,k E A S]),
  ([P E F M,N B F J,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L O,k B G R,k D T Q,k E E R,k A D S,k E L R,k E T T,k F A B,k A S T,k B S S,k B T A,k B G Q,k F D J,k J D A,k A S S,k B S T,k B T D,k J T A,k E T K,k K J A,k E D T,k E J F,k G L F,k G T G,k G T I,k D K B,k B T L,k B T R,k I K R,k G I D,k G L G,k J J D,k D K M,k D O E,k E F J,k J B G,k B J O,k J I Q,k J B K,k J S F,k D L E]), ([P I Q S,P G I M,P E G I,N M R T,P Q S T,N I K M],[k A A J,k A A K,k A A M,k A A Q,k J S L,k J R S,k I O M,k J K A,k F A J]),
  ([N D G I,P I Q R,N E F M,P E G I,P Q S T,P I O Q,N K M Q,N I M O],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k A G R,k D K S,k B G R,k F L K,k A G T,k B G Q,k D D E,k D K M,k A D E,k I E E,k E I G,k J Q J,k F T E,k K L R,k D L E,k I I J,k I O Q,k J K I,k E Q T]), ([P M Q S,N F R T,N I J M,N D E I,P D G L,P I O Q,N E F M,P I L Q,N O Q S,P Q S T],[k A A K,k A A Q,k J K I,k A S T,k I I M,k I I O,k G A G,k D I T,k G S Q,k J O O,k E D T])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N M Q S,P B D J,P D G L,N J M O,P M Q R,N O S T,N I J M],[k A A A,k A A B,k A A K,k A A Q,k E G J,k E E R,k F S T,k F F G,k J T F,k I A E,k E E E]), ([P I K M,P D G L,N D E I,P I O Q,N E F M,P I L Q,P Q S T,P M Q R,N O S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S S,k I E E,k B G R,k D T Q,k E E R,k A A F,k A A D,k A S T,k B S T,k B G Q,k I E D,k E L B,k D E K,k D I R,k F T T,k G D B,k K M A,k K L T,k F A J,k I Q I,k I Q R,k J T A,k G S Q,k E D T]),
  ([N F M O,P I L Q,N E F M,P Q S T,P M Q R,N O S T,P E G I,N B F J,N O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D Q D,k B S S,k I F A,k D R O,k D T B,k D T Q,k A A D,k A S T,k F S T,k B S R,k B S T,k E B D,k E B E,k G I A,k I E D,k A S M,k B T G,k K G K,k B J O,k F S G,k G A I,k K L S,k G I D,k B T L,k K M B,k E I G,k E I I,k G A G,k K L T,k F A J,k I Q R,k I Q S,k D B M,k G S Q,k D J K,k E D T,k E R E,k J O O,k I K D,k D I T]), ([N G L O,N E F R,P I L Q,N D E I,N J M Q,N I J M,N O R S,N O Q S],[k A A O,k E E B,k E D T,k B Q K,k J O O,k I Q O,k D I T]),
  ([P K M R,P G L O,N E F M,P E G I,P Q S T,N K M Q,N Q R S,N B F J,N D J K,N J M Q,N O Q T,N E F R,N K M O],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k D F O,k B S T,k E K I,k D T B,k D T Q,k A A D,k B K I,k I Q S,k B L E,k A S M,k F A L,k B K G,k D J K,k F S G,k F B M,k I G F,k I G I,k I J T,k E B B,k A I K,k E B F,k A I I,k K L S,k B T L,k G I D]), ([P B D G,N E J O,N B F M,P E G I,N O Q S,P R S T,N K M R,N O Q T,N E F M,N B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k D R O,k D T Q,k E T J,k B G Q,k A M F,k G I D,k A L L,k I E G,k D K M,k D L G,k I E E,k I G Q,k G K A,k E I I,k E I L,k K I B,k F T G]),
  ([P M Q S,P I L Q,P R S T,N B F J,P Q S T,P E G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S I,k K G E,k K L L,k K L O,k K L Q,k D R O,k D T B,k D T Q,k E E Q,k A A D,k A A E,k A S T,k F T A,k B S F,k F S O,k B S S,k B T A,k A M F,k G I A,k I E D,k G B L,k A S M,k F T T,k G A G,k B S T,k B T D,k I E G,k B J D,k F S G,k B I I,k K M D,k D E R,k D J D,k E G M,k B A S,k F J I,k A Q D,k E S Q,k J K I,k G J S,k F A J,k I R E,k K M E,k B F I,k A Q T,k A J G,k D A A,k G K I,k K M F,k K M G,k B T L,k A I I,k G S S,k I G I,k G J Q]), ([N M Q S,P E G I,P M Q R,N O S T,N B F J,N E F M,N J M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B G R,k D T Q,k A A D,k F S T,k B G Q,k I E D,k E I G,k I E E,k D E K,k D K M,k G D B,k G I D,k K M A,k B T L]),
  ([P G L O,P E G I,N I L Q,N O Q T,P Q S T,P M O S,N E F M,P E G L],[k A A J,k A A M,k A A O,k B S T,k I F D,k F L R,k J E L,k E J F,k K D I,k F A D,k E A S,k I G R]), ([P E G I,N B F J,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L O,k K L Q,k D R O,k E E R,k E E S,k A A F,k A S T,k B S S,k B T A,k G I A,k E L F,k A S S,k B S T,k E L B,k E L E,k A L M,k F T T,k B R E,k K M J,k K M I,k D J A,k A M J,k K M K,k E D T,k G A O,k J T A,k I D R,k F T E,k E A K,k E A S,k K B K,k K D G,k J K A,k I Q L,k F A J]),
  ([N F R T,P A D E,N B F J,P L O Q,P B D G,N E F M,P E G L,P Q S T,P M Q S],[k A A A,k A A B,k A A K,k A A O,k A A Q,k J K I,k B G R,k E E R,k E E S,k A S T,k J K A,k I I L,k G A O,k J T A,k A S S,k K B K,k D M F,k E F S,k G I S,k G J B,k I I R,k F T S,k E M M,k D J L,k G D G]), ([N G L O,N B F J,P Q S T,N E F M,N E G I,N K M Q,N O S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S S,k E E E,k E E B,k D Q L,k D R O,k E E R,k A A F,k A A D,k A S T,k E E A,k B Q K,k A R M,k G I A,k J T F,k A S S,k G A O,k J T A,k A G S,k F O Q,k F T E,k B T J,k D R A,k G G T,k D B I,k D I G,k K M M,k E Q T,k I Q D,k I Q S,k D J K,k G D G,k E M M,k G J B,k D L T,k D M F,k I Q A,k K D G]),
  ([P K M R,N J M Q,N E G I,N O Q T,P G L O,N B F J,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k E K I,k D Q L,k D R O,k A A D,k B K I,k B L E,k A R M,k G I A,k B K G,k F O Q,k A G S,k D L G,k D R A,k B T J,k G G T,k F E G,k D G Q,k J L Q,k J L J,k E J G]), ([N I L Q,N B F M,N E G J,N G M O,P I L O,P J L Q,N D E I,N Q R S],[k A A A,k A A B,k A A G,k A A J,k D J A,k E J K,k D T B,k I F R,k A R L,k G J O,k F Q G,k D I D]),
  ([N G J L,N B F M,P Q S T,N K M R,P G J K,N Q R S,N O Q T,N G M Q,P E I K,N A F M,N E G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B S T,k D I D,k A O R,k D M K,k D T B,k E E R,k A A F,k E T F,k A A D,k B S R,k B E T,k G K S,k G J O,k A R L,k J T A,k E L A,k D O M,k B T G,k G J E,k I J K,k E J F,k B G J,k E I S,k I F O,k I F R,k F Q B,k E G M,k A I S,k E F I,k F Q Q,k B T R,k K A J,k K I Q,k G K E,k F Q O,k F R T,k E G K]), ([P F M Q,P G J K,P J L S,P G L O,P Q S T,N K M R,N E F R,N Q R S,N O Q T,P E I K,N E G J,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A O,k B S T,k B S D,k E S G,k F J Q,k K D L,k A O R,k B D M,k D M K,k D T B,k J A T,k A R Q,k A R L,k A S G,k F R K,k F R S,k K M S,k B F G,k J O K,k F Q Q,k I Q G,k E G M,k G S M,k I F O,k G J O])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N B F M,N J M R,N O Q S,P B D I,N F M O],[k A A A,k A A B,k A A O,k G L L,k D M K,k D O D,k G K E,k J Q D]), ([P G J K,N E F R,P R S T,P Q S T,N B F J,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L O,k K L Q,k K M L,k B G R,k D R O,k D T B,k D T Q,k E E R,k E E S,k A A D,k A A E,k B E T,k F T A,k B S S,k B T A,k I E G,k K K S,k B G Q,k G I A,k A R L,k G I F,k B S T,k B T D,k I R K,k A G S,k D I R,k F O Q,k F O S,k K M O,k A L S,k B T J,k J T A,k K B K,k D Q K,k F E D,k B Q M,k E J F,k E F S,k B Q Q,k E G B,k K M T,k B A Q,k J A G,k J A I,k I F F,k I T I,k I T J,k E F I,k A K K,k D I D,k D B L,k K A J,k A K B,k G B T,k F Q O,k B T R,k K O A,k A B K,k A F D,k E O F,k A B M,k D Q I,k E S R,k K I R]),
  ([N G J K,P I L O,P M O Q,N E G I,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D L G,k D R A,k D R O,k A A D,k A S T,k G G T,k G I A,k F T T,k D G Q,k A G S,k I T I,k J L J,k B T J,k F J I,k G K A]), ([P M Q S,N B F J,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L O,k K L Q,k K M L,k D T B,k E E R,k A S T,k F T A,k B S S,k B T A,k K D M,k K K S,k A R L,k G A G,k B S T,k B T D,k F S R,k K M O,k K M Q,k J T A,k E J F,k K O D,k K O B,k A M D,k F A J,k J K I,k J A G,k E F I,k K A J,k B B M,k B B O]),
  ([N B F J,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L O,k K M L,k K O E,k D M K,k D R O,k D T B,k E E R,k A A F,k A A D,k A A E,k A S T,k B S S,k B T A,k K K S,k G I A,k A R L,k B S B,k B S T,k E L E,k A G S,k A S E,k B R E,k B T J,k F R K,k F S T,k B O B,k J T F,k B O A,k B O E,k E J J,k E F I,k E F J,k K O D,k B F D,k F Q B,k F Q E,k B F B,k B O J,k B F Q,k B O Q,k B F A,k B O R,k F Q Q,k E F L,k E G M,k J O J,k I A B,k F E R]), ([N M Q S,P G J K,P Q S T,P B F J,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k B S A,k D T B,k D T Q,k A F I,k A S T,k F G R,k G K O,k A R L,k F I L,k B O A,k B O E,k E G J,k E F I,k E F J,k F M J,k F I B,k J A O,k G R A,k B O J,k A G K,k B K T,k A G A,k I T J,k F K A,k F J I,k E K E]),
  ([N M O Q,N G J L,N Q R S,N A B F,N K M O,P Q S T,P B F M,P G J K,P K Q S,N G M Q,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k E I B,k E K G,k K A D,k B G I,k B M J,k B D M,k D R O,k D T B,k D T Q,k E E S,k B E T,k E F D,k F G I,k F M R,k A R L,k K B K,k F O T,k F Q K,k I T J,k E B S,k K A R,k E G D,k B B G,k E T R,k F J K,k F B D,k B B F,k I E D,k I E G,k J S O,k F A G,k D I D,k E J K,k G B T,k K K R]), ([P G J K,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O F,k B G R,k D R O,k D T B,k D T Q,k E E R,k E E S,k A D S,k E T J,k A A E,k A S T,k A F I,k E M K,k F G M,k F G O,k F G Q,k F G S,k G K O,k G K T,k A R L,k A D R,k A E O,k A S S,k E K M,k J T A,k K B K,k F G L,k A B A,k E T K,k K O G,k E F S,k D A M,k F J Q,k F K F,k J A G,k J A I,k E F I,k F J F,k K A J,k K O I,k F I O,k B A S,k I T F,k I T J,k E F D,k B A M,k K B O,k E D T,k E G M,k E J F,k I E R,k F G E,k I E S,k D A G,k F F M,k A O E,k D I D,k D R L,k G B T,k J B R,k D B L,k F J R,k F B D,k E G K]),
  ([P D E G,N O Q S,N J M R,N F J O,P E G J],[k A A J,k A A K,k A A M,k A A O,k A A Q,k F A M,k A D S,k J M L,k F D J,k D R L,k G T F]), ([N O Q S,N F M O,P B F J,P Q S T,P E G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D T Q,k E E R,k A D S,k E T J,k A S T,k E M K,k F G Q,k I T F,k A D R,k A S S,k J T A,k E G M,k A B A,k E T K,k E D T,k E J F,k F I Q,k I T I,k A T A,k I E M,k D O S,k D A G,k B O J,k F F M,k F I B,k E B O,k K A J,k F I O,k K O K,k D G Q,k F F L,k I E L,k J Q D,k E B B]),
  ([P M O Q,P B F J,P Q S T,P E G J],[k A A A,k A A K,k A A O,k A A Q,k F G S,k G K O,k F J I,k K O L,k F K R,k K B O,k G Q A,k E F D]), ([N F M O,N M O Q,P Q S T,N Q R S,N A B F,N L Q S,P J K O,P F J O],[k A A A,k A A B,k A A G,k A A J,k A A M,k D Q D,k A T B,k A T M,k D T Q,k E E S,k K J L,k E T L,k E G D,k I T F,k J A B,k F G G,k I D R,k D A L,k E A S,k K L B]),
  ([P E G I,P Q S T,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M L,k K O J,k D T Q,k E E S,k A S J,k A D S,k A A E,k A S T,k A F I,k E M K,k F G M,k F G O,k F G S,k G K O,k B E Q,k D R A,k F A L,k F D J,k A S S,k E K M,k K B K,k B E O,k K O M,k E T K,k F I L,k D I E,k B M J,k E I B,k B L D,k D O R,k E B K,k D K I,k A G B,k K O O,k E T R,k I E D,k I E E,k E G D,k E G J,k F I I,k F I K,k F J Q,k E K J,k K A D,k I I K,k F K B,k E A I,k E D L,k J D T]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O F,k K O J,k K O Q,k B G R,k E E S,k A D S,k A A E,k A S T,k A F I,k E M K,k F G M,k F G O,k F G S,k G K O,k B E Q,k D R A,k B G Q,k F D J,k A S S,k E K M,k K B K,k K O M,k D Q M,k E T K,k F I L,k E B S,k B M J,k E K G,k B L D,k D O R,k E B K,k D K I,k A G B,k F G T,k K O O,k F K A,k J A L,k E I S,k F I B,k E B O,k F J F,k K A D,k K A R,k F I K,k F J K,k E B T,k J S O,k F A M,k E J K,k D G Q,k J A D]),
  ([N I L Q,P B M O,P R S T,N K O R,N K M O],[k A A A,k A A B,k A A O,k K O R,k E E S,k A A E,k E J M,k E J K,k J T K,k J S T,k F K S]), ([N D E G,P M O R,P B E G,N M O Q,P I L Q,P I J M,N E G I],[k A A A,k A A B,k D G Q,k D M K,k J M A,k G S G,k F F O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P M O R,P I L Q,N M O Q,N E G I,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B G R,k D F D,k D R O,k A D S,k A S T,k E M K,k F G M,k B G Q,k A D R,k F I I,k E I B,k D Q M,k A B A,k E G D,k F G I,k D A F,k F B D,k K O T,k G B T,k D B L,k G E O,k I K L,k F D A]), ([P B F J,N M O Q,P R S T,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B G R,k D R O,k A S T,k E M K,k F G M,k F G O,k B G Q,k E I B,k B M J,k D Q M,k E F D,k F G I,k F G T,k G O A,k G Q A,k K O S,k K Q A,k E K J,k F K B,k B D A,k J D M,k J A M,k A M M,k D G Q,k A M K,k G B T,k D B L,k F B D,k F B F,k E G D,k D S B,k F I K,k K A E]),
  ([N K R S,P I K M,P I L Q,P E I K,N G O R,P F M O,P D E G,P E L O,P O R S,P R S T,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E F J,k D T B,k A A D,k B G O,k A R L,k J D R,k F K B,k A G D,k G M F,k G M J,k I J O,k I M F,k A I S,k D M S,k B T R,k G K F]), ([P D E G,P O R S,N M O Q,P R S T,P I L Q,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k B G R,k D M K,k D R O,k D T B,k D T Q,k E E R,k A A F,k G G T,k A S J,k A A D,k A A E,k A S T,k B T F,k B G Q,k G I A,k A R L,k G I F,k G B R,k B Q E,k D R A,k A R O,k A S S,k D I R,k B Q L,k E L G,k B E T,k F O M,k F O O,k E T K,k B J I,k B D Q,k B E S,k E I B,k B M J,k F O I,k F A O,k D O R,k E F D,k B J M,k A S I,k I T J,k D J F,k F S D,k A Q E,k K Q D,k F R E,k K A E,k K B A,k F Q K,k B F R,k E G D,k I J J,k A I T,k D B L,k A I S,k G B T,k B T R,k E O A,k G K E]),
  ([N B D I,N E F S,P M Q S,P I L Q,N D G M,N D E G,P I K M],[k A A J,k A A M,k A A D,k B T Q,k B T R,k G S I,k I A S,k I S D]), ([P O R S,P I L Q,N M O Q,P R S T,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K Q B,k D Q L,k B G R,k D M K,k D R O,k A A F,k A A D,k A S T,k K Q E,k A R M,k B G Q,k G I A,k B Q E,k D B I,k D G Q,k D G S,k D G T,k A G S,k E L I,k J A F,k J A M,k J M A,k A S D,k I T O,k B T J,k E Q G,k B D A,k F S D,k A T L,k E S L,k F K B,k J L F,k D I O,k G A M,k A G D,k G M Q,k E R A,k B L S,k J L R,k A O F,k G M L,k G G D,k D L G,k D J K,k F O M,k I E G,k G K M,k E I B,k K Q F,k G G R,k G K F,k G G B,k D D L,k G D E]),
  ([N B F M,P B D I,P M O R,P G M O,P G I L,N M O Q,N L S T,N D E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D M K,k D T B,k A A F,k G J M,k F S Q,k G K E,k A R L,k E D R,k E J B,k D S M,k E G D,k G K G,k I E F,k F Q I,k D O B,k D B I,k B F E,k J G I,k B E O,k E Q S,k D I E,k I Q E,k A O J]), ([P B F M,N D E G,P I K M,P M O R,P G M O,N E G I,N B F J,P E M O,P F M Q,P M Q R],[k A A A,k A A B,k A A J,k A A M,k E O B,k B G R,k D M K,k A D S,k B G Q,k G D J,k A D R,k D D L,k A B A,k G S I,k D A F,k F F O]),
  ([N D E G,P I L Q,P R S T,N M O Q,N E G I],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k A I A,k D B I,k D G Q,k D G R,k K Q B,k K Q G,k A A F,k A A D,k A A E,k A G S,k F O F,k J A F,k J M A,k A S A,k B Q E,k E L D,k B T J,k B Q T,k E L G,k E L I,k F S Q,k F E O,k E I B,k A I L,k D K A,k K Q J,k K Q I,k B T Q,k B T R,k G S I,k I A S,k I Q E,k J G L,k E Q S]), ([N B F M,P B F R,P I L Q,P M Q S,P R S T,P D I L,P I J M,P D E G,P E L M],[k A A A,k A A B,k A A G,k A A J,k D F D,k D T Q,k G J O,k G J S,k G E M,k I T B,k A I S,k E O M,k I J L,k J G L]),
  ([N B D I,P M O R,N M O Q,P I L Q,P I J M,P D E G,N B F G,P R S T,N D F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B R D,k K O R,k D K K,k D F D,k A A F,k A E B,k A A D,k F S T,k E T R,k D S R,k B T R,k G E K,k E K Q,k G E R,k I B J,k G Q M,k K Q L,k E M S,k A A T,k G B T,k D A I,k G E O,k I K L,k F D A]), ([P I L Q,N M O Q,P R S T,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k K Q B,k K Q G,k K Q K,k D Q L,k D F D,k D M K,k D R O,k A A F,k A D S,k G G T,k A R M,k G I F,k G I A,k E L D,k D R A,k B E T,k F O O,k F Q I,k B M J,k E G D,k E F D,k I T J,k F D O,k K Q M,k G K E,k E M S,k G B T,k D B L,k G E O,k I K L,k F D A]),
  ([P G J K,P L Q S,P R S T,P L Q R,P J K O],[k A A A,k A A B,k A A G,k A A Q,k D T B,k E E S,k A R L,k F O M,k F O T,k I T J,k J S T,k J T K,k G B J]), ([P M O R,N M O Q,P B D G,P D G J,P R S T,P L Q S,P G I K,P F M O],[k A A A,k A A B,k A A G,k A A K,k A A Q,k B B B,k G B J,k E E S,k A S T,k F S Q,k J T K,k E I B,k F M T,k F M O,k B G T,k J T I,k E G Q,k F J R,k G A I,k G K A,k B L F,k E B T]),
  ([N F O R,P G L R,P R S T,N E F M,N D E G,P L Q S,P L Q R,P F G L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k J D S,k E E S,k J E B,k D I I,k J T I,k I L A,k I L L,k J J T,k F A G]), ([P G L R,N J O R,N D E G,P L Q R,P D G J,P B D G,P K M O,P O R S,P R S T,N E F M,P L Q S,P F G L],[k A A B,k A A J,k A A M,k A A Q,k K Q S,k F A E,k F K B,k I I B,k G M L,k D J K,k J M O,k G M G,k D I I,k I O B])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N M O Q,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K Q B,k K Q O,k B G R,k D R O,k E E S,k A A F,k A A D,k A A E,k A S T,k D Q Q,k E J M,k B G Q,k G I A,k B Q E,k E D R,k E J K,k A S S,k A R S,k B E A,k A G S,k E L G,k E T K,k B T J,k F S T,k B M J,k D O R,k E F D,k A T A,k K Q Q,k D G G,k D L G,k D R A,k A E G,k G G T,k D B I,k D G T,k I T O,k E Q F,k K Q R,k E L D,k J S T,k G A M,k F E S,k F S S,k K Q T,k A L A,k K D E,k A K T,k D M G,k D O K,k A K O,k G I S,k G J J,k G K D,k F E K,k G O B,k F K B,k J E B,k J E E,k J E G,k E D G,k G J B,k F J R,k E M L,k I L G,k G D G,k D J M]), ([P J K O,N E F M,N A M O,N F M O,N I O Q,P M R T,P R S T,N J K Q,N B M O],[k A A K,k B K Q,k G Q A,k K J G]),
  ([P K M T,P B E J,N E G I,P B F K],[k A A B,k A A K,k A A Q,k F F T,k F G S,k D J K,k K E B]), ([N F O R,N F K L,P O R S,P R S T,N E G I,P B D G,P A D E,N L R S,P E G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K R A,k B Q O,k D Q L,k B G R,k A S T,k B R F,k J E I,k A R M,k E F Q,k E G A,k A S S,k E T E,k F K S,k I T K,k E Q D,k G G K,k I L L,k I L S,k D M G,k A K K,k G I K,k G J B,k F E D,k K R D,k K B Q,k D O S,k E B L,k G G I,k G O R,k G Q A,k D J K,k G D G]),
  ([N F M R,P O R S,P R S T,N E G I,N D E G,P L Q R,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R A,k A I A,k D B I,k D G M,k D G Q,k D G S,k D I B,k B G R,k E E R,k E E S,k J D D,k A A D,k J D A,k B R F,k J D L,k A G S,k A R M,k A R S,k F O K,k J I F,k G B R,k J D I,k J T A,k E T E,k F K S,k B T J,k J B Q,k E F O,k K E A,k D I I,k I T K,k K R E,k A O B,k J J G,k E Q K,k I E G,k I F D,k I F I,k K R B,k D M A,k E B L,k G I K,k G J B,k K B Q,k K R D]), ([P O R S,P L Q R,N D E G,P R S T,N E G I,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A I A,k D B I,k D G M,k D G S,k K R A,k K R F,k B G R,k E E R,k A A D,k B S L,k A S T,k A G S,k A R M,k A S D,k B R F,k E Q I,k G B R,k B R K,k B T J,k F S D,k G B J,k B Q J,k E F O,k B R R,k B G O,k D I O,k I T K,k E S I,k F J R,k G A I,k D I D,k G F T,k G L K,k G L S,k I E G,k D D K,k D L G,k G F L,k J M K,k D E D,k I F D,k D M A,k G E G,k G J J,k G F I]),
  ([N B F M,P E G O,P L Q S,P D G L,N G O Q,N O R S,P F R S,P R S T,P B E J,N F M O,P B D G,P J L O],[k A A A,k A A B,k A A J,k A A Q,k D B A,k G K D,k G L K,k G L S,k E E Q,k G J J,k G K M,k E O M,k D D K,k D M J,k B F J,k A G G,k D J K,k G Q Q,k G E G,k G J Q,k E D G,k I M O,k E O O]), ([N B F K,P F M R,P R S T,P L Q S,P A D E,P D G L,N O R S,N F M O,P B D G,N D E G,N E F M],[k A A A,k A A B,k A A K,k A A O,k A A Q,k F E M,k G J B,k B G R,k E E R,k E E S,k A F I,k G A O,k J I A,k B G B,k E F M,k D I M,k I F I,k G I K,k K R I,k A G E,k F J R,k E O M,k J T I,k G D G,k F F R,k D J K]),
  ([P F M R,P D G L,P B D G,P A D E,N E F M,N F M O,P L Q S,P O Q S,P R S T,N O R S,N D E G],[k A A A,k A A B,k A A K,k A A Q,k D D R,k K R J,k B G R,k E E R,k E E S,k A S T,k A S S,k A F T,k B A J,k F J R,k F J G,k J T I,k J T T,k E M M,k F G Q,k E F M,k A A T,k G D G,k I F I,k D J K,k D A J,k F F R]), ([N F M R,P L O R,P R S T,P A D E,N E F M],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k D Q I,k I L I,k B G R,k E E R,k A S T,k B J Q,k J D A,k A T J,k J T A,k A L Q,k D J R,k E F M,k D Q A,k J D E,k G E J,k G I R,k G F B,k E M K,k E O T,k G E E,k G R M]),
  ([P M R S,P D G J,N D G L,P B D G,P L O R,P F M R,P R S T],[k A A A,k A A B,k A A K,k A A O,k A A Q,k F J R,k E E R,k A S T,k F T D,k G K A,k G A I,k J T A,k J M J,k D M A]), ([P K M R,N F M O,P A D E,P B D G,N K M Q,P L Q S,P F G L,N D E G,P R S T,N E F M,N D G L,P O Q S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k E E R,k E E S,k A S J,k B K I,k F G Q,k I T M,k A R O,k F T Q,k F R A,k J T T,k D I E,k D M A,k I F D,k D I I,k J G K,k J O I,k E Q S,k I O R,k I Q S,k D L K,k D J K,k G Q J,k G D G,k E O M]),
  ([N F M O,N E F M,N D E G,P B D G,P R S T,P L Q S,P A D E,N K M Q,P O Q S,N O R S,P G I L],[k A A A,k A A B,k A A G,k A A O,k A A Q,k B G R,k D T B,k E E R,k E E S,k A R S,k I T I,k A R L,k E J I,k K R L,k K R K,k K R O,k J T A,k J T I,k E F M,k K R M,k F Q F,k D L G,k D I D,k I E G]), ([N D G J,P J L O,N O R S,N B F M,N E K O,P E G K,N D E G,N J M O,N E F M,N J M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k A I D,k D L I,k D L G,k D M K,k D T B,k A A D,k D J O,k B E S,k I E G,k A R L,k A Q K,k G K K,k D I D,k G J R,k G G R,k F Q F,k B T R,k E J I,k G T A]),
  ([N K M R,N D G L,P G I L,N J K O,N O R S,P B D G,P F M R,P R S T,N B F M,N E K O,N D E G,N J M O,N E F M,P L Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k B G R,k E E R,k E E S,k A S J,k A S T,k J T A,k J T I,k A R O,k E F M,k G A I,k F R A,k D I E,k K R R,k F E D,k K R M,k J L G,k E J I]), ([N D G L,P F R S,P B D G,N D E G,P L Q S,P R S T,P A D E,N O R S,P O Q S,N K M Q,P G I L,N J K O,P F M R,N B F M,N J M O,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B S M,k E F D,k E E R,k E E S,k A S J,k E Q S,k B K D,k G K O,k B Q S,k A R O,k I R I,k F Q T,k K R S,k D I E,k B K I,k I Q S,k I O R,k F T Q,k D J K,k D L K,k J T T,k G D G,k D M A,k E O M,k I G B,k G Q J,k D I I,k J O I])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N E F M,N J K O,N E G I,N D E G,P L Q S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A I A,k D B I,k D G Q,k D G R,k D G S,k D I A,k K O R,k K R A,k E F D,k E F E,k B G R,k E E R,k A A D,k A A E,k A S T,k B K A,k A G S,k A S A,k F O K,k B R F,k B O J,k B Q S,k A S S,k B T J,k F R K,k E J S,k B R E,k K R G,k F S T,k J E M,k K R Q,k B A F,k B B A,k E S E,k F J I,k J I D,k F J D,k A F K,k E Q S,k K R T,k A E J,k G J B,k G J J,k G K D,k A E I,k G A O,k G F I,k B F S,k E F M,k E E B,k I R A,k G I K,k A B D,k G K M,k D A F,k D J K,k A E T,k G D G,k E O M,k G Q O,k G Q S,k D J R,k G E F]), ([P E F M,N O R S,P A D E,P B D G,N D E G,P R S T,P L Q R,P G I S,P G I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k B G R,k E E R,k E E S,k A R S,k A D A,k E Q F,k E Q I,k G E S,k A S T,k B J Q,k A B T,k I T I,k J D A,k J D I,k J E J,k A S S,k A T J,k E J I,k J T A,k E O T,k E Q D,k E Q E,k J B O,k E F M,k I D R,k D Q A,k D G J,k D M A,k J D E,k G R M,k G I S,k E M K,k A A T,k G E E,k D A F,k D J R,k A E T,k G R I]),
  ([P L Q S,N D E G,P R S T,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k A I A,k D B I,k D G O,k D G Q,k D G S,k D I A,k K R A,k E E S,k A A D,k A A E,k A S T,k A G S,k A R Q,k F O K,k B R F,k B Q S,k J T L,k F T T,k B T J,k F R A,k E J S,k B R E,k K R G,k D I E,k F S T,k J T K,k K S B,k K R Q,k K S A,k E S E,k J I D,k B K S,k F G T,k F T G,k E Q S,k F T Q,k B M D,k I O S,k I Q T,k D L O,k D J K,k G D G,k G F J,k E O M,k G Q J,k G Q R,k J O I,k G J J,k D I I,k D M A,k I G I]), ([N B D I,P I K O,N E F S,P I L Q,N D G O,N D E G,P O Q S],[k A A J,k A A M,k A A D,k B T Q,k B T R,k G S O,k I A T,k I S F]),
  ([P I K O,N D G O,P E G M,N A F M,N E G J,N B F M,N E F S,P I L Q,N B E J,N D E G,P O Q S,N K M O],[k A A A,k A A B,k K S E,k B I Q,k B G R,k D M K,k G K F,k B G Q,k G G R,k D D L,k G F E,k G D E]), ([P K O Q,N O R S,P J L O,N B F M,N D G J,N D E G,N J M O,N E F M,P R S T,P O Q S,N E F R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A I D,k A S J,k I R I,k D J K,k D J O,k A R O,k I Q S,k F R B,k J T J,k D I F,k F M E,k K R R]),
  ([N D E G,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A I A,k D B I,k D G M,k D G Q,k D G R,k D G S,k D I B,k K O R,k K R A,k K S D,k B G R,k D M K,k A A D,k A S T,k A G S,k A R M,k A S A,k F O K,k J I J,k B R F,k F S O,k B R A,k E J M,k E K D,k B G Q,k F T T,k B T J,k F R K,k E J S,k E Q R,k B Q T,k B J E,k B J F,k J A F,k D I K,k E G B,k I T I,k J L J,k B L B,k A M B,k E S E,k F J I,k G B J,k J I D,k A O D,k A F K,k G K A,k B D L,k E Q S,k G F J,k K O D,k B D K,k I R K,k K S G,k D J K,k I E G,k E R A,k E F D,k G K M,k D I D,k F O T,k J O L,k E I O,k K S F,k G Q K,k E O M,k G D J,k G E L,k D D L,k G T E]), ([N B F M,P D G O,N G M O,N K M O,P M O R,P R S T,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k A I M,k B G R,k D R O,k D T B,k A E A,k G J O,k A D S,k G K O,k F D F,k G L I,k G M D,k B G Q,k A R L,k D R K,k G G T,k G I A,k D T A,k G B J,k A F S,k D R A,k D I R,k J I D,k G I G,k I F Q,k F E A,k D R G,k E I O,k G K B,k F O T,k A K R,k E F D,k I D O]),
  ([P G J K,P J O R,P R S T,P O Q S,P B F M,P D G O,N F M O,P B D G],[k A A A,k A A B,k A A G,k A A Q,k D T B,k F E D,k A R L,k A K M,k F O Q,k I T J,k J B M,k E F D,k F J R,k J T J]), ([N A B M,N E I L,P E I O,N F K O,P D E G,P E G J,P A D F,P B J M],[k A A K,k A A Q,k A B Q,k A S T,k G D R,k A S S,k D B L,k G F A,k G T J]),
  ([P A B M,N O R S,P D G O,P D E G,P M R S,P R S T,P M O Q],[k A A J,k A A O,k E O T,k A E A,k E O Q,k G R D,k G O G,k D R M]), ([P A D F,N J M R,N O R S,N E J K,N J K O,P D E G,P E I O,P E G J,N A B M,P B J M],[k A A B,k A A J,k A A K,k A A O,k A A Q,k D S G,k D S F,k F A M,k G G T,k A L J,k A S T,k A F I,k F G Q,k A S S,k F J D,k J T A,k G F A,k B A D,k K S L,k G S B,k I E S,k D R I,k E J I,k J M J]),
  ([N O R S,P D G O,N E G I,P R S T,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R A,k K S I,k D Q L,k B G R,k D T B,k E E R,k A D S,k A S T,k B J Q,k B R F,k F S O,k A E A,k A I M,k A R M,k B G Q,k F D J,k A S M,k F T T,k A S E,k D Q M,k F S G,k G M B,k F R K,k D Q R,k K S J,k F J I,k I T F,k I T G,k E G Q,k E I O,k K S K,k D L G,k D R A,k A I B,k F A M,k G G T,k F B G,k F B J,k B D R,k A F I,k F G Q,k F G T,k J T A,k D S G,k D S K,k F J D,k J T J,k F I M,k F J R,k K S M,k J Q D,k D Q S,k J B J,k D S E,k K S O,k D D A,k G D O,k F I G,k D D T,k E J I,k I T E]), ([N A D F,N G J L,P B D G,P A E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D T Q,k A D S,k F D I,k F D J,k A D F,k G D O,k D D G,k D R A,k F E D]),
  ([P G J K,P O R S,P R S T,N F M O],[k A A A,k A A B,k A A G,k A A Q,k D T B,k A R L,k F O S,k I T J,k K B Q,k E F E]), ([P D G O,P O Q S,N E G I,P R S T],[k A A B,k A A J,k A A K,k A A O,k A A Q,k K R A,k K S I,k K S Q,k B R F,k F K S,k G B J,k K S S,k D L G,k D R A,k A I B,k G G T,k F B G,k F G S,k G Q A,k K B Q,k D S I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P O R S,P B F J,P R S T,P M O R],[k A A A,k A A K,k A A Q,k F K S,k F G S,k G Q A,k K B Q,k E F E]), ([N G J K,P O Q S,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K R A,k K S I,k K S T,k D Q L,k B G R,k D L G,k D R A,k D T B,k E B J,k A D S,k E T J,k A S T,k B J Q,k B R F,k B G Q,k A I B,k A K L,k F A M,k G G T,k F D I,k F D J,k A S M,k F T T,k D Q M,k F B G,k F B J,k A F K,k E M K,k F G Q,k G L A,k K T A,k F S G,k J L I,k J T A,k D O L,k D Q R,k E I O,k D S K,k B D R,k F G T,k D S G,k J T J,k F I M,k F J R,k J M L,k J Q D,k D D K,k D Q S,k A D F,k J B J,k D S E,k K S O,k E O Q,k E O T,k G O I,k G O S,k G Q B,k G R K,k D A L,k G B T,k G R T,k D B L,k D R I,k I E O,k J B O,k E J I]),
  ([P B F M,P G I O,P B D I,P O Q S,N O R S,N D G J,N B F J,P J O R,P A B F,P M R S,P R S T],[k A A A,k A A B,k A A G,k A A O,k E O E,k D T B,k J B J,k A R L,k D O E,k J B M,k G L G,k D L J,k J D G]), ([P E I O,P A D E,P M O Q,P B D I,N G K O,N O R S,P J O R,P G J K,P D E G,P O Q S,N B F J,P M R S,P R S T,N E G O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A D D,k A M O,k D T B,k D T Q,k A S T,k B E T,k E R K,k A R L,k G I F,k B E S,k A S E,k G B T,k F R T,k K T D,k G J O,k G K S,k I M A,k I M B,k D O E,k G L D,k G L L,k G M A,k G K M,k E S E,k D J K,k G F G,k G D L]),
  ([N E I L,N B F J,P G J K,P O Q S,P M O Q,N G K O,N O R S,P J O R,P D E G,P R S T,P M R S,N E G O,N B M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D M K,k D R O,k D T B,k A A D,k G I A,k A R L,k A I T,k D B L,k A I S,k B T R,k G R E,k K T E,k D J F,k J O T,k J R D,k B F D,k F Q R]), ([P E I L,P M R S,P D E G,P G J K,P R S T,N O R S,N G K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k D T B,k E E R,k A S T,k B E T,k B J Q,k F T D,k A R L,k B E S,k A T J,k B F F,k J T A,k A S E,k F A O,k E T Q,k F A R,k E F M,k F R T,k I F L,k A L F,k D R I,k E J I,k A R R,k F Q F,k J B O,k F J R,k G J O,k G K S,k I M D,k G J E,k D J R]),
  ([N B F J,N G K O,P M O Q,N O R S,P J O R,P G J K,P D E G,P O Q S,P M R S,P R S T,N E G O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T G,k D M K,k D R O,k D T Q,k A A D,k A S T,k K T F,k G I A,k G I F,k G A I,k E O T,k A I T,k D B L,k A I S,k G B T,k B T R,k A B K,k K T E,k G K E,k D J F,k J Q D]), ([N J K O,N O R S,N E G I,P R S T,P O Q S],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k K R A,k K S I,k K S Q,k K T B,k B I B,k D M L,k D Q L,k E F D,k A S J,k A S T,k A E A,k D M J,k E G Q,k A R M,k A R O,k F E D,k F B A,k F G L,k F O Q,k F R B,k A K A,k J T J,k K T G,k K T I,k A F I,k A F K,k E M K,k F J R,k G B T,k J B L,k J B M,k D B L,k E F J,k J O T,k G T S,k F J G,k D L A,k D S E,k J B D]),
  ([N O R S,P O Q S,P R S T,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K R A,k K S I,k K T B,k K T J,k D Q L,k B G R,k D R O,k A S T,k A R M,k B G Q,k A S E,k F O T,k I T J,k F R K,k E I O,k F J I,k A F K,k G J O,k G I A,k I F Q,k D I R]), ([P O Q S,N E G I,P R S T],[k A A O,k K R A,k K T B,k K T K,k B R F,k K S S,k G B J]),
  ([N E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O R,k K S I,k K T L,k D Q L,k E E R,k E L K,k A R M,k J T A,k F G Q,k F O Q,k G G T,k D R A]), ([P I L O,P M Q S,N K M Q,P L O Q,N I J M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k J O Q,k J O O,k B G R,k D R O,k E E R,k J Q L,k A S T,k B G Q,k J T A,k F B E,k J G S,k D I R,k F A I,k I Q I]),
  ([N O Q S,N G J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k D T Q,k E B J,k A A F,k A D S,k A A D,k B S L,k A S T,k E E L,k E L K,k E L D,k A S S,k J M G,k G A O,k J T A,k B R E,k E T K,k B K G,k F D K,k F G Q,k F S T,k I D R,k F L B,k D D B,k E K Q,k K T O,k D E L,k D K Q,k E A Q,k G D B,k G I D,k K B B,k F E T,k B T M,k I B D,k I D L,k J G Q,k E R J]), ([P K M R,N I L O,P R S T,P O Q S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k K O R,k K T M,k E E R,k E E S,k B K I,k J B E,k F T Q,k E T M,k J T T,k B J I,k E A L,k E J M,k I D R,k I D S,k J I A,k I Q S,k F A I]),
  ([N I L O,N D E I,P O Q S,N O R S,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D I T,k E J I,k K O R,k K T K,k K T R,k B G R,k E E R,k E E S,k E T J,k A A D,k A S T,k A M J,k J T A,k A S S,k B J I,k E A L,k E F M,k E T K,k E J M,k I D Q,k I D S,k I D R,k J T I,k J D E,k F B G,k J I A,k F J R,k F A I,k G K M,k I Q B,k I R A,k D M A,k G R R,k G I K,k B T J]), ([N I L Q,P G L O,N B F M,N E F R,P E J K,N O R S,N B F J,N G I L],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D E M,k D K R,k E A S,k D T Q,k E E S,k A A D,k G I D,k J T K,k G D B,k B T L,k I Q T,k G K I,k I A D])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P D G L,P G L Q,P R S T,N B F J,N O R S,P E J K,P F R S,N D E K,P G L O],[k A A A,k A A B,k A A J,k A A M,k A A O,k K T M,k B D F,k A J D,k G S T,k B G R,k D T Q,k F A I,k A A D,k F A F,k G S S,k B G Q,k I R I,k I G O,k I R E,k E F D,k E G Q,k I B G,k I Q T,k E I O,k I G Q,k D E K,k G D B,k G D K,k G Q L,k E O M]), ([N J M R,P E J K,N O R S,P D G J,N B F J,P R S T,P F R S,N B F M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K T M,k B D F,k B G R,k D T Q,k A A F,k F A I,k G J M,k A A D,k A A E,k A Q L,k G K M,k F A F,k B G Q,k E L D,k I E D,k A Q K,k I G R,k B L I,k J Q A,k J Q D,k G J R,k E G D,k E E B,k K T T,k J Q B,k E E F,k L A A,k A K B,k A K G,k B T L,k B T R,k D A A,k G G S,k G K I,k D D D,k D K M,k D L A,k G D D,k I G Q,k I F A,k I O O,k E I O,k E S E,k D O E,k I Q T,k G F F,k D O G,k G L E,k I R I]),
  ([P E J K,N B F M,P R S T,N O R S,P F R S,N K M R,P D G J,N B F J,P I L O],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k K O R,k K T M,k L A B,k B G R,k D T Q,k E E R,k E E S,k G J M,k A A D,k A Q L,k G K M,k B G Q,k J T A,k A Q K,k F M E,k G J R,k E I I,k J T I,k I E E,k E E I,k D K M,k B G D,k G G S,k L A A,k B T L]), ([N D G I,N E J M,P E G I,N K M R,N K M O,N E F M],[k A A A,k A A B,k A A K,k A A O,k A A Q,k B G R,k A S T,k B G Q,k D K M,k I E E,k E I B,k J Q J,k F T T,k D L A,k I G F]),
  ([N I K M,N E J M,N O R S,P R S T,N D E I,N K M R],[k A A G,k A A K,k A A O,k A A Q,k K T M,k E I I,k A A F,k J Q J,k A S T,k E L D,k D J F,k G A I,k B L I,k I M S,k I G F,k E B E]), ([N J M O,N I J M,P I L O,P R S T,P O Q S,N K M R,N O R S,N G I K,N E J M,P E G L,P E I K],[k A A K,k A A Q,k I G I,k I G J,k A S T,k E E B,k E A F,k J Q A,k J T J,k G A I]),
  ([N B F M,P F R S,P R S T,P O Q S,N O R S,N K M R,N B F J,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k B D F,k B G R,k D R O,k D T Q,k E E S,k A A F,k G J M,k A A D,k A S T,k B J Q,k F A F,k B G Q,k G I A,k E L D,k I E D,k I G O,k D I R,k K T S,k B M R,k E G Q,k B J B,k L A D,k D F L,k D J K,k A E D,k G J Q,k G K J,k L A E,k L A F,k A K T,k G I D,k A Q B,k I E E,k D A D,k B T L,k A Q D,k D E K,k G J S,k G D K,k A I I,k E O M,k L A G,k B L F,k F T T,k G A I,k D G L,k J T I,k A E M,k E E I,k G Q M,k I B I]), ([N E J M,P I K M,N B F J,N L O Q,P B F M,P M O R,P F R S,P R S T],[k A A A,k A A B,k A A O,k A A Q,k A F J,k A F L,k K T M,k B G R,k D T Q,k B R E,k A A E,k A Q L,k A L K,k I E K,k B G Q,k I E J,k D E K,k G D K,k A B K,k E M S,k E O M,k A B O,k A G E,k G Q T,k D Q I,k K E I,k E S S]),
  ([N M R S,N J M R,P F R S,P E G I],[k A A A,k A A B,k A A J,k A A M,k E G K,k B B K,k D T Q,k F A A,k I E D]), ([N E G L,P D G L,N D E G],[k A I I,k A I K]),
  ([N F M R,N E J O,P E G L,N Q S T,N O R S,P J K O],[k A A A,k A A B,k A A K,k A A O,k E E S,k A T D,k J D B,k J D G,k J T K,k I K G,k E E I]), ([P D E J,P J K O,P B F M,P F R S,P R S T,N K M R,P E G L,N O R S,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O R,k K T M,k B D F,k B J S,k D T Q,k A A F,k F A F,k J T A,k E L D,k I G O,k E G Q,k F B Q,k L A M,k F J R,k E I I,k L A K,k L A J,k F B M]),
  ([P J K O,P D G L,P R S T,N O R S,N B F J,P F R S,P B F M,N K M R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K O R,k K T M,k B D F,k B G R,k D R O,k D T Q,k E E S,k E E T,k A D S,k F A I,k F T G,k B D G,k F A F,k B G Q,k G I A,k F A L,k F E A,k E K S,k L A L,k A J T,k K T S,k L A O,k I G R,k D J K,k A K D,k A Q Q,k I Q T,k A Q O,k B M F,k E I O,k J T K,k E E B,k I A F,k E E I,k D E K,k I A Q,k L A A,k G D K,k G M I,k E O I]), ([P D G L,P B F M,N O R S,P R S T,P O Q S,N K M R,N B F J,P F R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k A F L,k L A Q,k D R O,k D T Q,k E E R,k F A I,k A S S,k E F D,k G I A,k F A L,k J T A,k I O K,k E T K,k J T J,k K T S,k L A L,k F J R,k J D J,k I E R,k I E S,k B G D,k E E B,k D B L,k D J A,k E E I,k J O R,k K R L,k J R B,k A T G,k E Q K,k J J A]),
  ([P F R S,N K M R,P O Q S,N O R S,P D G J,N B F J,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B D F,k K T K,k L A I,k B G R,k D R O,k D T Q,k F A I,k A A D,k A S T,k F A F,k L A R,k B G Q,k G I A,k A S S,k B T L,k K T S,k E T K,k F E D,k G I D,k I G R,k D K M,k D D D,k I G Q,k I O L,k G D I,k E I O,k E O M,k A G E,k J D B,k E B K,k J D J,k I E Q,k D L A,k J O T,k J R M,k F T Q]), ([N D G I,N F M R,P O Q S,P R S T,N G I O],[k A A A,k A A B,k A A G,k A A K,k A A O,k D L A,k B G R,k J O T,k B G Q,k F T Q,k D K M,k J R M,k J B G])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P K O Q,N F R S,N O R S,N B F J,P O Q S,P R S T,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J I B,k K O F,k K T K,k J T J,k D R O,k D T Q,k E E R,k A A D,k A S T,k B B J,k G I A,k J T A,k A S S,k B B L,k K T S,k E T K,k J B F,k I E Q,k I E S,k L A T,k A I T,k D J A,k G I D,k B T L,k A I I,k I E R,k B G D,k E E I,k J Q M,k J R B,k A T I,k B A A]), ([N F M R,P E G L,P R S T,N B F J,N J O Q,P E G K,N O R S,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O R,k D F R,k B G R,k D T B,k D T Q,k E E S,k A A F,k J D B,k E T J,k A A D,k B G Q,k A S O,k E L D,k E D J,k E I O,k J T K,k J B T,k B B B,k E E I,k I F B,k I T F,k I T G,k I I E,k G J M,k B I L,k E G Q,k D E K,k D K M,k E G T,k G D B,k G D K,k G I D,k J E K,k A B K,k B T L,k E O T,k I B G,k G R F]),
  ([P G L Q,P D G L,P E G I,N E F M,N F R S,P O Q S,P E G L,P M O R,N J M Q,N L O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k I B F,k B G D,k B G R,k D T Q,k A A D,k F S Q,k I F D,k B G Q,k I E D,k J I D,k E G D,k E I B,k F F E,k I E E,k G D B,k D E K]), ([P M R S,P F M R,N F R S],[k B B L,k B B J]),
  ([P E G L,N F R S,N B F J,P O Q S,N K M R,P R S T,P E G K,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O F,k K T L,k L B A,k B G R,k D T Q,k E E R,k E E S,k A A F,k A A D,k A S T,k E F D,k B G Q,k J T A,k E L D,k A T D,k B Q B,k J G T,k E L I,k L B B,k J G S,k E T T,k L B E,k E I I,k J T I,k I E E,k E E I,k D K M,k L B D,k G I D,k B T L]), ([P E F M,P J K O,N O R S,P G I K],[k A A G,k A A J,k A A K,k A A M,k E T R,k E T T,k I T G,k J D B,k E I O]),
  ([N K M R,N B F J,N O R S,P O Q S,P R S T,P E G K,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K T K,k L A S,k B G R,k D T B,k D T Q,k A A F,k A A D,k L B A,k L B F,k B G Q,k F A L,k E L D,k E F D,k L A L,k B M R,k A T D,k B T L,k A S O,k G I D,k J G M,k D K M,k D L A,k L B G,k I E E,k I F A,k E I B,k J I D]), ([P G I O,P M O Q,P K M R,P O Q S,P E G I],[k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S T,k B K I,k J D A,k F T T,k B K G,k E T T,k I G F,k I F A,k F B M,k J I D,k D J K,k F A I,k I Q S]),
  ([N D G I,N M R S,P O Q S,P E G I,P K M R,N K M O],[k A A A,k A A B,k A A K,k A A M,k A A Q,k B M M,k D K L,k B G R,k E S B,k B G Q,k G E B,k D K M,k F L F,k F L J,k E I B,k B I O,k L B J,k D K S,k D D E,k D L A,k A D B,k J R G,k J R O,k J G O,k I O M,k E Q S]), ([P F R S,N L O Q,N D E I,P E G L,P I L O,P D G I,N K M Q,N K M O,P K M R,P E G K,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k B G R,k D T Q,k A D S,k F A I,k A A D,k A S T,k B K I,k F G Q,k B G Q,k F E A,k I O R,k I Q S,k B K G,k F T Q,k G I D,k D I R,k E D B,k D J K,k B T M,k I Q I,k F T T,k F B M,k I D L,k E A D,k I G I,k I G K,k I D K,k B G A,k D J A,k E E I,k J R L]),
  ([N B F J,N O R S,P E G K,P R S T,P O Q S,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O F,k K T M,k L B I,k B G R,k D R O,k D T Q,k E E R,k E E S,k A A F,k A A D,k A S T,k B K I,k F T D,k J D A,k J E B,k K T R,k B G Q,k G I A,k F A L,k E L D,k B K G,k F T Q,k E T T,k F A E,k D I R,k B R E,k F S Q,k F L B,k J T T,k I G R,k F S T,k L B K,k E K Q,k G I D,k B T L,k L A L,k L B L,k J G O,k J G S,k L B D,k E E I,k J T B,k J G R,k E G D,k J I D,k I F D,k I F E,k I F F,k D E S,k E E A,k D B L,k D J A,k A D O,k J Q Q,k J R E,k E S O,k I Q I,k E A F,k E Q T,k K A M,k J K E]), ([N E F M,N F M O,P B F J,N O R S,P E G L,P R S T],[k A A A,k A A B,k A A K,k A A O,k A A Q,k I F D,k K O R,k K T M,k D T Q,k E E R,k E E S,k A F I,k A S T,k F G Q,k E E B,k I E D,k A S S,k J T A,k F I T,k A L M,k B G D,k I D R,k E E I,k E A L,k J T I,k J Q A,k F I M]),
  ([N G L Q,P M R S,P R S T,P B F J,N O R S,P E G L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k D M K,k D T Q,k E E R,k E E S,k A F I,k A D S,k A S T,k F G Q,k G J L,k G K O,k E E I,k F D J,k A S S,k J T A,k F G F,k F J R,k F J B,k J T K,k A J M,k E T K,k I R L,k F G T,k I D R,k E F D,k E A L,k F J D,k I E R,k E E B,k J B S,k J O R,k D K E,k A T G,k J R B,k F I S]), ([P M R S,P J O R,N O R S,P E F M,P E G L,P R S T,P B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L B Q,k B G R,k D T Q,k E E R,k A F I,k E T J,k B L R,k A S T,k F G Q,k B G Q,k I I E,k A S S,k J T A,k G R L,k E T K,k B G D,k E O T,k I E M,k I E R,k G E S,k F I Q,k F J D,k I K G,k E F D,k F B Q,k L B G,k G D M,k D E K]),
  ([N F M O,P E G L,N O R S,P R S T,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O R,k L B O,k D T Q,k E E S,k E T J,k F G Q,k E T S,k E T T,k I T F,k J A E,k E G Q,k E G T,k L B R,k J E K,k J T I,k I I E,k E E I]), ([N E F M,N F M O,P O Q S,P B F J,N O R S,P R S T,P E G K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T K,k L B O,k I F B,k D M K,k D R O,k D T Q,k A D S,k A S T,k E M K,k F G Q,k G K O,k G L A,k I F A,k E D J,k F A L,k I E D,k F D J,k E B E,k F G T,k D B J,k A J M,k E F D,k J T J,k F I M,k F J R,k J Q D,k I L E,k D K F,k D J F,k G D A,k G D S,k G R J,k A B Q,k E O T])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N F M O,N O R S,P O Q S,P R S T,P B F J,P E G K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D T M,k K T K,k L B S,k L B T,k D M K,k D R O,k D T Q,k A D S,k A S T,k E M K,k F G Q,k A M J,k A M F,k F A L,k A D R,k F D J,k F I I,k D B J,k A B A,k A J M,k G E S,k G F R,k D A G,k D A I,k F F L,k F F M,k E G D,k E O Q,k G O Q,k G Q A,k E B E,k E B K,k J T J,k E O T,k E S S,k G R G,k J Q D,k D J F,k D K F,k G D A,k G R J]), ([N O R S,P O Q S,P R S T,P E G K,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T K,k L B M,k D T Q,k A A F,k A S T,k G K O,k L D A,k E L D,k E T R,k F J I,k F I I,k I E D,k E G D]),
  ([P A D E,N F O R,P I K R,N A B J,N A B O],[k A A A,k A A B,k A A M,k B G R,k D R O,k G G A,k B G Q,k G D S,k I L O,k D I R]), ([P B F J,N E F M,P R S T,P O R S,N M O R,P F J O],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k K T M,k A F Q,k B G R,k D R O,k D T Q,k E E S,k B R F,k A A E,k A S T,k F G M,k F G O,k A F O,k F K B,k B G Q,k A M F,k F A L,k I E D,k E I B,k J S T,k E K M,k I E G,k E G D,k I E E,k E E F,k F I L,k F I K,k D E K,k K A E,k E A J,k E B Q,k G R Q,k E Q B,k A B R,k L D D,k D B J,k G D M,k I K A,k F B L]),
  ([N F O R,P I K R,P J M O,P E G L,P G L Q,N A D E,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k B G R,k D T Q,k J D M,k A S T,k B G Q,k J E F,k D E K,k I K A,k G D M,k F B L]), ([P I K R,P E J O,N A D E,P O R S,P R S T,P J M O,P G L Q,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k F M F,k K T M,k B J A,k B G R,k D T Q,k A A F,k A A E,k J S Q,k B G Q,k F A L,k B Q E,k D B J,k E L G,k L D F,k F A E,k F K B,k I G Q,k G M G,k D E K,k G D M]),
  ([P F O R,P E J O,N M O R,N A D E,N E F M,P O R S,P R S T],[k A A A,k A A B,k A A J,k A A O,k A A Q,k F K B,k F L A,k K T M,k B G R,k D T Q,k B R F,k G M G,k B G Q,k D B Q,k G D M,k I I B,k D E K,k E I B,k I E E]), ([P G L Q,N A D E,P R S T,N M O R,N E F M,P O R S,N K O R,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k D T Q,k A A F,k A D S,k B R F,k A A E,k A S T,k F A L,k I E D,k E J D,k B Q E,k A S S,k A D E,k D B J,k E G D,k I E F,k E L G,k E L I,k I I L,k I K G,k D D D,k B B I,k F D Q,k J E O,k L D G,k L D I,k B A J,k B B S,k J E B,k I J D,k F A G,k J J R,k J J T,k E A J,k E I I,k G S L]),
  ([N A D E,N M O R,P R S T,N E F M,P O R S,N J O R,N K O R,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k D B O,k E E S,k A A F,k B L S,k A A E,k E J D,k L D J,k I E F,k E E I,k B E I,k E B F,k I L F,k I O E,k L D I,k I L R,k J E B,k F A G,k J T I,k J J T]), ([N G L Q,N F O R,P R S T,N E F M,N D E I,N M O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k D Q E,k D T Q,k E E S,k A A F,k A A E,k A S T,k J E B,k E E I,k I E D,k E J D,k E L D,k E E F,k A T L,k B M Q,k J T I,k I E F,k J S T,k G A M,k G A I,k F S S,k L D K,k J Q B,k K D E,k D J A,k E B A,k I L D,k I L Q,k J J T,k E Q O]),
  ([N F M R,N K M T,P R S T,N E F M,N B F J,P G L Q,P I L R,P M Q R],[k A A A,k A A B,k A A J,k A A M,k K T M,k B B I,k B G R,k D T Q,k A A D,k I K S,k I I L,k B G Q,k F A L,k L A L,k B T L,k G I D,k D K M,k D L F,k I E E,k J R T]), ([P E F O,P G L Q,N J M Q,N B F J,N E F M,N K M R,P R S T,N G I L,P O R S,P A D E],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T M,k B G R,k D T Q,k E E T,k E L S,k E Q O,k G G A,k A A E,k B G Q,k I E D,k J J J,k E Q B,k E K F,k K B L,k E B A,k L D M,k J J T,k E G K,k E I I,k I E E,k D E K,k D K M,k G D B,k G I D,k G R O,k B T L,k I B F]),
  ([N F O R,N E F M,P R S T,N B F J,P O R S,P A D E,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T M,k B G R,k D R O,k D T B,k D T Q,k A A F,k A A D,k B D A,k B R F,k A A E,k A S T,k J E B,k B G Q,k G I A,k E R B,k E J D,k J A S,k A S M,k L D L,k I E F,k E K M,k J E A,k J E F,k L D O,k I J D,k I L K,k L A L,k B T L,k G I D,k D K M,k D K T,k D L F,k I E E,k I G S,k E I B,k J S J,k F S S]), ([P K M O,P G L Q,N E F O,N I M Q,N B F J,N D E L,P R S T,N J O R,N B F O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T M,k D T Q,k A A D,k B L S,k F S S,k I I B,k D J K,k G M G,k I K G,k I O A,k A I I,k B T L,k G I D,k D K T,k D L F,k I G S,k J S J]),
  ([P G L Q,N B F O,P M Q S,N E F S,N B F J,N E F M,N M O R,N E F O,N I M Q,N D E L,P R S T,N J O R],[k A A A,k A A B,k A A J,k A A M,k A A O,k K T M,k L D R,k B G R,k D T Q,k A A D,k B L S,k B R F,k A A E,k B M S,k E D D,k E I D,k E K J,k B G Q,k I E D,k B S D,k B M Q,k I E E,k E G D,k L D J,k D E K,k D K M,k L D Q,k G D B,k G I D,k E S L,k J K K,k G M R,k B T K,k B T L,k E Q T,k A I I,k I B F,k I K G,k I R D,k G G D,k G S J]), ([P F M O,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G B J,k K O R,k K T M,k D R O,k D T B,k D T Q,k E E S,k A A F,k E T R,k A A E,k A S T,k B R F,k E J D,k K B S,k A S M,k A S S,k A T L,k B Q E,k I E F,k A S R,k B A F,k G A M,k L D E,k E L G,k E L I,k E A L,k F S M,k G B E,k G I A,k D J G,k L D K,k A Q E,k L D Q,k E Q L,k E S L,k F K B,k J L F,k I G O,k G G E,k E R A,k J Q F,k L D S,k E E F,k J Q E,k J S T,k D J A,k F S S,k I I B,k K D E,k D J K,k E B A,k G G D,k I O D])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N E F M,N D E I,N L O Q,N F M O,P E G I,N J M R,P L Q R,P J L O],[k A A A,k A A B,k A A J,k A A O,k A A Q,k I F A,k I F I,k D T Q,k I E D,k J Q B,k J Q D,k D J A,k D L A,k I F F,k E A L,k G R R,k I D S,k F B G]), ([N G L Q,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k L D T,k B G R,k D R O,k D T Q,k E E R,k E E S,k A A E,k A S T,k E E I,k I T M,k I T F,k G B R,k E E F,k A S S,k J T B,k B Q L,k E F O,k J S T,k E T K,k B R R,k K E A,k F K S,k K T A,k G A I,k G O F,k G I A,k L E A,k E T T,k F A B,k J D I,k J I M,k J J G,k I D R,k K B Q,k E B A,k D O S,k I L Q,k A T A,k D J A,k G A M,k J Q E]),
  ([N D G I,N G I R,P R S T,N F M O,N K O T],[k A A A,k A A B,k A A G,k D L F,k B G R,k J S D,k B G Q,k I T G,k D K M]), ([N E F O,N J M O,P R S T,P O R S,N K O T,N F O R],[k A A A,k A A B,k A A J,k A A M,k A A O,k K T M,k L D T,k L E B,k D T Q,k A A D,k B D A,k I L K,k F A L,k I J D,k L E D,k L A L,k B T L,k F E B,k G I D,k E G E,k K T A]),
  ([P E F M,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L D T,k L E B,k D T Q,k A D S,k E L R,k E T S,k F A B,k A A E,k K S S,k F D J,k J A E,k J I M,k J J G,k E G S,k K B Q,k E B L,k A T D,k J I O,k A T M,k L E E,k G O F,k F K S,k E G E,k J B A,k J B B,k L E D,k I A L,k F E B,k B T L]), ([P O R S,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K T M,k L D T,k L E B,k L E F,k D T Q,k E E R,k A A D,k A S T,k D Q E,k D Q F,k I F A,k F A L,k I E D,k G B R,k K T A,k B R R,k B Q L,k G A I,k B G D,k J Q D,k I F D,k D L A,k L A L,k G I D,k B T L]),
  ([N G J K,P E G K,P R S T],[k A A B,k K T Q,k L E G,k D L G,k L D B]), ([N F M O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O R,k K T M,k L E G,k D M K,k D R O,k D T B,k D T Q,k E E R,k A S J,k A S T,k A M F,k A R L,k F A L,k A R O,k A S S,k I T L,k E T K,k D I E,k L E I,k F L L,k I E G,k I T J,k J T A,k E T T,k E F D,k E L K,k J B L,k J D J,k L D B,k J O T,k I E Q,k A K A,k D L A]),
  ([P R S T],[k A A A,k A A B,k A A J,k A A M,k A A Q,k K T M,k L E J,k D R O,k D T Q,k B J Q,k E T R,k A M F,k F A L,k I E G,k I E I,k L E I,k B E O,k D I E]), ([N D G I,P I O R,P E G I,P F M O,N K M O,N E F O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k A M A,k B G R,k B G Q,k D K M,k I E E,k I G Q,k E I E,k B I O,k J I L,k D K S,k F A I,k I O M,k I O O,k E J R,k D L A,k F T D,k J Q J]),
  ([N K M R,P D G Q,P G Q R,P M O R,P F M O,P I O Q,N B F J,P L O R,P E G L,P K Q R,P E G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k L E K,k B M R,k B B B,k B G R,k D R O,k D T Q,k E E R,k E E T,k A S J,k E T R,k A A D,k B Q K,k J Q J,k E K R,k B A G,k B G Q,k G I A,k J T A,k B M F,k I E E,k L B E,k A S Q,k D I R,k B J G,k D E K,k F A I,k B J I,k G D K,k I Q B,k I Q J,k I Q O,k I Q R,k E M S,k E E A,k E A F,k D B L,k G S R,k J K R,k K B F,k B T R,k E R A,k G K F,k I S J,k I B T]), ([N E F R,N D E I,N K M Q,P M Q S,N I J M,P E G I,N K M O,P K M R,P L O R,P E G L],[k A A A,k A A B,k A A G,k A A K,k A A Q,k L E K,k I Q B,k B G R,k A A F,k F T D,k I Q S,k B G Q,k E L J,k I D S,k D I R,k I Q A,k E A K,k I Q I,k E D R,k I Q L,k K D O,k D I T,k E E A,k J O Q]),
  ([N F R S,P M O S,N I J M,P F M O],[k A A K,k A A Q,k L E K,k A S T,k J I L,k J G R,k E G G]), ([P K M R,N K M Q,P M Q S,N I J M,P E G I,N K M O,N E F R,P L O R,P D G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k D R O,k D T Q,k A A D,k F G Q,k F A L,k G I A,k G I D,k L E O,k B T L,k L A L]),
  ([N E G L,P M R S,P D G I,N I J M,P L O R,N L O Q,P E G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k A M J,k D T Q,k A A D,k A S T,k D S D,k F A L,k J Q A,k L A L,k F I M,k B T L,k G I D]), ([P B F J,P K O S,P F K O],[k A A A,k A A K,k A A O,k A F I,k F I A,k F J D,k E F D])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N O R S,P E G I,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k B G R,k D R O,k D T Q,k E E R,k E E T,k A A F,k A S J,k A D S,k E T R,k A A D,k A S T,k B T E,k D T O,k E E M,k E J T,k E K T,k E L L,k E L O,k K D T,k B G Q,k F A L,k A R O,k A D R,k I E D,k A S S,k B T B,k F A E,k B G M,k B O J,k B Q K,k B R E,k F S Q,k B T G,k F Q S,k B A F,k E L F,k F S T,k L E L,k D I E,k L E Q,k E K Q,k F A I,k I O O,k I O S,k I R F,k L E R,k E D K,k B M A,k E K R,k J T A,k L E T,k L E S,k G I A,k G I D,k G I E,k I Q B,k I Q D,k D I R,k A A R,k B T M,k B T O,k E E A,k B G B,k I Q J,k D B D,k L E M,k D F I,k D E Q,k I O F,k I O J,k G D K,k E M S,k G J R,k G J S,k G R S,k E A L,k I Q M,k J Q G,k A I S,k G K L,k G K R,k B T R,k D A I,k E A F,k G K F,k J L A,k K B F,k I B S,k E M I,k I S J]), ([P L O R,P E G L,P F M O,N I J M,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F L S,k D T B,k E E R,k E E T,k A A F,k A S T,k A R L,k G A Q,k J T O,k B M F,k K B T,k A S S,k F O R,k F T I,k B R R,k B A F,k E B K,k F T D,k F J E,k J T A,k G J A,k E E A,k D J R,k J L A,k I S T,k F A K]),
  ([N F S T,N E F O,P E I K,N K M O,N G L Q,P E G I,P F M O,P O R T,P O Q T],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A M A,k J L D,k J L B,k D T Q,k E E S,k A S T,k E I D,k I E D,k J S T,k I E E,k E G D,k E E G,k J K S,k J L E,k K A B,k I J E,k E A G]), ([P J M O,N G I K,N E F S,P E I K,N G K O,P M O S],[k A A K,k A A O,k A A Q,k A S T,k B K A,k G A D,k F T G,k E D K,k E A F,k I S I]),
  ([P I K M,N E F S,N D E L,P K R S,P D G Q,P F M O,N G K O,P M O S,N B F J,N L O R,P E G I],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k L E K,k B B E,k I R R,k L F A,k B G R,k D R O,k D T Q,k E E S,k A A D,k B Q L,k B B D,k I E E,k B G Q,k G I A,k I E D,k B D E,k B E A,k D E K,k D I R,k A M E,k E A L,k G D B,k G D K,k A Q B,k I S J,k L F E,k E M T,k A Q A,k E G D,k G K I,k G J R,k E S E,k G B F,k E E O,k E L M,k I B T,k I D D,k I R G,k G K F,k I S L,k D B S,k B T R,k D J K,k A I S,k G F J,k I G K]), ([P I L O,P G Q R,P D G Q,N E F S,P K R S,N B F M,P A G L,P E I L,N J M O,P E G I,N E F O],[k A A A,k A A B,k A A J,k A A M,k A A Q,k I G K,k I G R,k D T Q,k A A D,k G J Q,k A D O,k D J K,k G D B,k I S L,k G K I,k I D D]),
  ([P M O S,P D G I,P E G I,P K R S,P A G L,P F M O,N D E L,N G K O,N B F J,N L O R,P L R S,N G L Q,P O R T,P O Q T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k B B E,k L F A,k B G R,k D R O,k D T Q,k E E T,k A A D,k B Q L,k A S T,k F S R,k B B D,k B R R,k B G Q,k G I A,k G I D,k F A F,k F T D,k D I R,k B T O,k L F D,k F A K,k I S R,k L F F,k E I B,k F J I,k F T T,k G B F,k E E F,k E E O,k J Q I,k D J A,k L F G,k E A L,k G R S,k I D S,k G J R,k A Q L,k A Q K]), ([P G Q R,P O S T,P A B F,P K R S,P K M O,N D J K,P D G Q,N K M R],[k A A B,k A A J,k A A K,k A A M,k I D D,k I D J,k A L A,k A A D,k J F S,k A K T,k E O L,k D A D,k G M S]),
  ([P J K R,P E J O,P O S T,P A B F,N E F S,P K R S],[k A A B,k A A J,k A A K,k I S L,k J F S,k D J K,k E O L,k G M G]), ([P D E J,P E I L,P Q R T,P I L Q,N G K M,P E J O,P J M O],[k A A J,k A A K,k A A O,k A A Q,k L E K,k F B L,k G M G,k A S T,k B T I,k I K D,k F J T,k G A E,k J A S,k E D E]),
  ([P E I L,N E O Q,N G K M,P O S T,P Q R S,P K M O,P Q R T,P I L Q,P J M O,N E F M,N J O Q],[k A A B,k A A J,k A A M,k A A Q,k I I M,k I K J,k L F L,k D J K,k I I B,k I K Q,k F A F,k E D E,k J G F]), ([P I L R,P K M O,P E I K,N K M R,N G I O,P L R S,N K O S],[k A A A,k A A B,k A A J,k A A K,k A A M,k J R J,k J Q O,k D T Q,k B E D,k A T I,k B D S,k E A E,k J Q T,k I I A,k A T S,k F A F]),
  ([P D G I,N G L O,N B F J,P E G I,P F M O,N D E L,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k B G F,k D E T,k E E D,k B G R,k D R O,k D T Q,k E E R,k E E S,k E E T,k E F A,k A A F,k E T R,k A A D,k B Q L,k A S T,k E E J,k B S O,k B G Q,k G I A,k G I D,k B F K,k B F T,k B Q F,k I E D,k B G D,k A T L,k B M I,k D I R,k B T O,k E L J,k L F I,k F T D,k E D S,k E E K,k E G F,k E J E,k J T D,k G E Q,k B K A,k I E F,k B F L,k F T K,k A D O,k B E G,k G D B,k G D K,k L F O,k F E S,k D J B,k L F J,k E E O,k G A J,k J T S,k E A R,k E E G,k I K J,k L F M,k L F L,k E R R,k D J K,k A D J,k I I B]), ([N G L O,N D E L,P F M O,N B F J,P E G I,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L E K,k L F A,k D M B,k L F Q,k D R O,k E E S,k E E T,k A A F,k E T R,k A A D,k B Q L,k B S L,k A K D,k A M F,k J O B,k B Q F,k B T J,k B G D,k I D S,k I E F,k I E G,k A K Q,k E L J,k A Q L,k E J B,k D L G,k F M A,k A Q K,k E S E,k F J I,k G B F,k J I D,k G K B,k G K M,k E E F,k E K A,k F A I,k J M Q,k I R G,k D D F,k G I M,k G D D,k G F F]),
  ([P G I L,N E K L,P E K M,N A F M,N G I Q,N B E J,N D E K,P E G I,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k G R S,k I E F,k D R O,k A A F,k A A D,k A K F,k D D F,k A M F,k D M T,k A K E,k I E G,k B T T,k D L G,k G I O,k G D D,k G F F]), ([N D G I,P L Q R,N K M R,P E G I,N E F M,N G I L],[k A A A,k A A B,k D K R,k B G R,k J Q I,k B G Q,k I E E,k D K M])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N Q R S,N K M O,P M R S,N D E J,P G L O,N B F J,P E G I,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L F A,k D J K,k D T Q,k E E S,k E T R,k A A D,k F T D,k E E O,k E K A,k E L M,k A Q L,k I E D,k J S T,k A Q K,k E S F,k F J J,k F M D,k J I E,k G J R,k G K M,k B I I,k E G D,k F A I,k I O Q,k I R G,k I R K,k D B S,k L F S,k L F T,k G G S,k B T L,k B T O,k G S S,k G T D,k I B M,k I R E,k E R G,k E G O,k A R D,k J L B,k J Q B,k E R A,k D E M,k E A T,k G D B,k K B E,k G K I,k I S L,k I D D]), ([N E F O,N F S T,P D G L,P Q R S,P E G L,P E I K,N K M O,P E G I,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k A M A,k L F A,k B G R,k D T Q,k A A D,k G B F,k A S T,k B G Q,k I E D,k B M L,k E I B,k E K I,k E G D,k I E E,k G A A,k D E K,k E K K,k G D B,k L F D,k I J D,k F J S,k J L E,k G M R,k E K O,k I B F,k G A E]),
  ([P E F O,P Q R S,N I J M,P B D J,P A B F,N E F M,P E J K,P D G L,P E G L,N K M O,P M R S,P J M O,P A D E],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A Q,k L E K,k E E T,k E Q M,k G G A,k A S T,k E Q A,k J F T,k J G B,k J T D,k J T E,k E E J,k E F G,k I D G,k I I Q,k G Q F,k J G F,k E G I]), ([N K M O,N D E J,P E G I,P F M O,N B F J,P E G L,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L E K,k L F A,k I G L,k B G R,k D J K,k D T Q,k E E T,k A A F,k E T R,k A A D,k F L S,k B G Q,k A O Q,k A Q J,k I E D,k B Q F,k E L J,k L G A,k G B F,k E G D,k E I B,k I E E,k D E K,k D K M,k G D B,k G D K,k G D M,k G I D,k B T L,k L G D,k L G B,k E R A,k I S M,k I S O,k J T D,k E E J,k I D G,k I L L,k G M R,k E O J]),
  ([P L R S,N L Q R,N I J M,N F O T,N D E I,N E F M,P E J K,P E G L,P I L Q,P Q R S,N F O S,N K M Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k B G R,k D T B,k E E T,k J G G,k A S T,k J F R,k E F R,k A R L,k J T G,k J A Q,k J G A,k A O B,k E G I,k I E G,k J G F,k I I L,k I I M,k I I Q,k E E G,k D J B,k E B M,k J Q R,k K A O,k J J M]), ([P Q R S,P E J K,N E F M,P E G L,N F O S,N J M R,P B F O,N B F J,P E G I,N K M Q,N F O T,N G I L,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L E K,k A F R,k D Q F,k B G R,k D R O,k D T B,k D T Q,k A A F,k A D S,k A A D,k F B G,k L F A,k B G Q,k G I A,k A R L,k I E D,k K D A,k A D R,k A S F,k E A R,k A E Q,k J F Q,k L G F,k E E J,k B G E,k B G G,k L G E,k I I L,k F F Q,k J G F,k E G I,k E I F,k F L E,k D E K,k D K M,k G D B,k G D F,k G G S,k A B E,k B T L,k E Q A,k I D G,k G Q F]),
  ([N D E J,P G L O,P E G I,P E G L,P F M O,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k L F A,k L G E,k D J K,k D T Q,k E E S,k A A F,k E T R,k A A D,k A S T,k F L S,k F S O,k F S R,k F F Q,k I I B,k I E D,k B Q F,k E J B,k E L F,k F A D,k F A E,k F A F,k F A G,k G M E,k E L J,k I E F,k J A S,k J E B,k J G B,k L G G,k E E O,k E L M,k J Q B,k L F T,k D E M,k E A T,k G G S,k G D B,k G D K,k K B E,k B T O,k F E S,k L F J]), ([N E G Q,P D G Q,N D E G],[k A I O,k A I Q]),
  ([N F O S,P G Q R,P D E J,P E G Q,N I J M,P M R S,P F M O,P O Q S],[k A A J,k A A K,k A A Q,k J G E,k A S T,k E G D,k J G B,k F B L,k I M Q]), ([N J M R,P F M R,P M R S,N B F J,P D E J,N G I L,P G Q R,P E G Q,N I J M,P L Q R],[k A A J,k I M Q,k E A A,k J Q B,k G J Q,k D E M,k E O E,k G D K]),
  ([N Q R S,P D E J,N B F J,P B D K,P G L O,P M R S,P F M O,P E G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L F A,k D T Q,k E E S,k E T R,k A A D,k A S T,k B J Q,k F B G,k F T D,k E E O,k E L M,k B S L,k F A L,k I E D,k F B J,k D E F,k I D S,k A Q I,k L F T,k G I D,k B T L,k B T O,k L A L,k I D J,k L G J,k I L B,k I O G,k L G K,k L G L,k F A F,k E R Q,k I L M,k I G I,k G A A,k J S T,k F B S,k G M S,k D B S,k E O J,k G D G]), ([P L Q R,N M O R,P Q R S],[k A A A,k A A B,k A A G,k A A K,k A A Q,k E E S,k A A F,k J S T,k K D A,k F S R]),
  ([N A B F,P K M O,N K M R,N D F O,N G I L,N B F J,P D E J],[k A A A,k A A B,k A A J,k A A Q,k G D G,k D R O,k D T Q,k B J Q,k G I A,k G D K,k F B J,k D B L,k D E O,k A Q I,k I O I,k D B S,k F B S]), ([P K M O,P J K R,N K M R,P I L Q,N J O Q,P B D K,P D G L,P F O S,N B F J,P D E J,P E G I,P J K O,P E G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k B G R,k D R O,k A A F,k F B I,k A D S,k F A F,k F S R,k B G Q,k G I A,k I D S,k I G T,k E L F,k D I R,k A K D,k B F O,k B D J,k F D T,k F T K,k I I A,k E D Q,k B D I,k L G Q,k E A E,k F A K,k E O L,k I A F,k L F K,k G M S,k I K J,k I D I,k D J B,k E E J,k J R J]),
  ([N M O S,N G I K,P E I K,P D E J,N J O Q,P F O S,P A B F,N K M O,P Q R S],[k A A J,k E K L,k J T E,k E O L,k E A G,k G M G,k I K I]), ([P J M R,P D G L,P D E J,P Q R S,N B F J,P E G I,P E G L,P F M O,P B D K,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L F A,k B G R,k B J R,k D R O,k D T Q,k E E T,k A A F,k F B I,k F B M,k A T D,k A D S,k F T G,k G B F,k A S T,k B K F,k F T I,k B G Q,k F B K,k G I A,k I D S,k G A J,k D S L,k A T Q,k B M F,k A Q I,k D I R,k A K D,k G A A,k A T O,k B Q F,k A O G,k L G O,k E L J,k E A R,k B L O,k F D R,k F T D,k J G B,k F A F,k L G R,k E I B,k L G B,k G S L,k F A K,k D E K,k E A F,k G D K,k I S I,k L G S,k B L K,k G A D,k F B R,k I K G,k I K I,k E E G,k E A G,k K A S])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P M O S,P D G L,N K O R,P E G L,P Q R S,P E I K,P E G I,P F M O,P D E J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B E,k L F A,k E F E,k D T Q,k E E S,k E T R,k B O K,k G B F,k A S T,k F S R,k B B D,k A T D,k I E D,k E I B,k F A F,k G A J,k E G D,k I E E,k L G B,k B L L,k G A A,k G A D,k E A F,k F A K,k B L K,k J S T,k I S I,k F B R,k I K G,k I K I,k E E G,k E A G,k K A S]), ([P F O S,P L R S,N J O Q,P I L Q,N K O S,P D E J,P E G I,P O S T,N K M R,P K M O,N B F J],[k A A A,k A A B,k A A J,k A A M,k A A Q,k B G R,k D R O,k A D S,k F A F,k F B G,k B G Q,k G I A,k F D T,k I D S,k D I R,k L G Q,k I I A,k E O L,k E A E,k G M G,k I G Q,k I K J,k J R J,k D J B]),
  ([P D G L,N D E L,P E G L,P E G I,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L F A,k B G R,k D R O,k D T Q,k E E T,k A A F,k E T R,k A A D,k A S T,k B S L,k B G Q,k G I A,k I E D,k A T L,k D I R,k L F B,k B Q F,k L F R,k E L J,k L G I,k F T D,k A J E,k F B G,k A K T,k I D S,k I G B,k D A D,k F T I,k L G M,k G A J,k G B F,k L G T,k L I A,k E G D,k E L F,k K D A,k F B L,k F T K,k E A R,k I M M,k E E J,k J T D,k L I B,k B D B,k J F R,k J A S,k J T G,k J G A,k I K A,k I K B,k I K D,k D F B,k E E G,k D B L,k D J B,k A D O,k J Q R,k J R F,k E S M,k I I A,k E A G,k E Q O,k K A O,k J J M]), ([N D E L,P E G L,P E G I,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k A I J,k L F A,k L I D,k B G R,k D R O,k D T Q,k A A F,k E T R,k A A D,k A S T,k B J Q,k B G Q,k A M F,k I E D,k B T L,k A T L,k I E I,k L F B,k G I D,k A K I,k B Q F,k D M B,k D K M,k A K T,k E L J,k L G I,k I E E,k D A D,k F T D,k F B G,k L G M,k I D S,k G A J,k G B F,k D D D,k L F T,k E G D,k A D E,k D M E,k F B L,k I K G,k I K A,k G G D,k G A E,k E S J,k E I F,k J A S]),
  ([N L Q R,P D E J,P E G L,N B F J,P E G I,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I E,k D R O,k D T Q,k A E E,k E T R,k B Q K,k A S T,k F B G,k E L M,k A I G,k G J I,k G I A,k I E D,k B Q L,k A T L,k I D S,k G B F,k A E K,k A I T,k G A J,k E A L,k E A R,k E G D,k I G D,k A Q G,k I K J,k F B L,k L G T,k A Q F,k G M G,k I M R,k G Q E,k D E O,k E Q A,k G D K,k A B L]), ([P D E J,P E G L,N B F J,P E G I,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k L E K,k L F A,k L I E,k L I F,k D R O,k D T Q,k E E S,k A A F,k E T R,k A A D,k B J Q,k F B G,k A I G,k G J I,k G I A,k F A L,k I E D,k F B J,k I D S,k A I T,k L F B,k A Q I,k A K D,k B Q F,k E A M,k A J J,k G I D,k E L J,k I G M,k B T O,k F K G,k G J S,k L G J,k F J J,k J S T,k L G O,k F B S,k E E O,k I O G]),
  ([P E G L,N B F J,P F M O,P E G I],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k L E K,k L F A,k L I E,k L I G,k D R O,k D T Q,k E E T,k E T R,k B J Q,k A J F,k A J I,k L G I,k A M F,k I E D,k A L D,k G S K,k I E I,k L F B,k A L B,k A Q K,k A Q R,k B G F,k E B R,k A J K,k G J S,k E E J,k A Q T,k F J I,k F B T,k E G D,k A R I,k A R A,k A R J,k F D B,k A J J,k J T D,k F B S]), ([N M R S,P O R S],[k A A G,k L E K,k B R R,k A A F,k E L J,k K B T,k B Q F]),
  ([N B F J,P E J K,P E G I,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L F A,k L I I,k B G R,k D T Q,k A D S,k E T R,k A A D,k L I J,k A M L,k B G Q,k F A L,k G I E,k A D R,k F M A,k L A L,k D A G,k B T L,k G I D,k D K M,k L F T,k I E E,k E L M,k G B F,k E I B,k I I B,k E M D,k E M E,k J A S,k J F R,k E I F,k J R I,k J G F,k D L D,k I I J]), ([N D E J,P E G I,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L F A,k B G R,k D J K,k D R O,k D T Q,k E E S,k A G L,k E T R,k A S T,k B G Q,k A O Q,k A Q L,k L I K,k A M F,k I E D,k A T L,k A E O,k A F K,k F G M,k I E G,k A F Q,k F J I,k F J J,k E G D,k E I B,k J S T,k F G D,k I E E,k E L M,k D E K,k F J S,k J T E,k G D M,k E A G,k E B M,k I J E,k G Q G,k G G A,k E Q A]),
  ([P B F J,N J O Q,P D E J,P Q R S,P E G I,N E F M,N M O Q,P J K O,P M R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k B G R,k D R O,k D T Q,k E E T,k F B I,k G O A,k G O D,k A S T,k F G M,k B G Q,k F A L,k I E D,k F J S,k F I M,k E I B,k E G D,k I E E,k F B L,k F I J,k J T D,k J T E,k E E J,k D S J,k E A G,k I M M,k G Q I,k D B J,k E Q A,k A B R,k G G A,k G D S,k I J E,k D I R]), ([N E F O,P Q R S,P D E J,P E G I,N J O Q,N D G I,N K O S],[k A A A,k A A B,k A A J,k A A O,k A A Q,k A G R,k B G R,k F B G,k A G T,k B G Q,k I D S,k D K M,k D D D,k I G Q,k A D E,k J R K,k D L D,k I J A,k I K E,k E S J,k G G D]),
  ([P Q R S,P E G I,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L F A,k L I L,k B G R,k D T Q,k A A F,k A D S,k E T R,k A A D,k G B F,k A S T,k L I J,k B G Q,k F A L,k A D R,k I E D,k A T L,k F T D,k E G D,k G A J,k B K A,k F B L,k L I M,k G I E,k L I G,k D A G,k L A L,k B T L,k G I D,k D K M,k L A E,k I E E,k F S R,k E L F,k F T K,k L I O,k E M D,k E M E,k J A S,k J F R,k J G B,k E I F,k J R I,k B L M,k D L D,k I J T]), ([N I K M,P E G I,P F M O],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k L E K,k L F A,k L I L,k L I Q,k D T Q,k A S T,k L I J,k F B G,k E L M,k F A L,k F T D,k I D S,k J Q I,k B E K,k B E J,k D I I,k L I G,k A F K,k F G M,k F J I,k E I B]),
  ([P B F J,P L Q R,P F M O,P O R S],[k A A A,k A A B,k A A K,k A A Q,k E E S,k F G M,k G K O,k J S T,k F J J]), ([P E G I,P F M O],[k A A A,k A A B,k A A J,k A A M,k L E K,k L F A,k L I L,k L I Q,k L I R,k B G R,k D T Q,k E T R,k A A D,k E L M,k B G Q,k F A L,k I E E,k L I S,k D K M,k L I G,k G I D,k L A L,k B T L])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P O R S,N D G K,P I Q R,P E G K,N B E G,N E G L,P F M O,P M O R,N G J M,N E J M,P E I L,P F G L,P G L O,P G I O],[k A A J,k A A K,k A A M,k A A O,k A A Q,k D A G,k A D S,k A A D,k F R F,k A S T,k F S Q,k A D R,k G A A,k B A G,k I G G,k I G K,k D L O,k D L Q,k D O A,k E J G,k B O O,k G I J,k J L A,k B T T,k E M I,k I B Q,k I S A]), ([P G K M,P E G K,N E G L,P E I L,N E F R,P I Q R,P F M O,P M O R,N G J M,N E J M,P F G L,P G L O,P G I O,N B F M,P B D G],[k A A G,k A A J,k A A M,k A A O,k L E K,k A M J,k A M K,k F L O,k G K K,k G K B,k A D S,k A A D,k F R F,k B A G,k D A F,k L J A,k A D R,k E J T,k E K T,k E L L,k I O S,k F O D,k D L O,k D O A,k E J G,k G I J,k J L A,k K B F,k B T S,k E M I,k I B O,k I S A]),
  ([N D E G,N E G L,N K M O,P L Q R,P I Q R,P F M O,P D E J,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k D B J,k D I G,k L A L,k L I T,k A I D,k E E S,k A A D,k G D G,k A I A,k D G Q,k D G S,k D G T,k D I B,k A K J,k J S T,k B T L,k A R S,k F O E,k J I K,k B E O,k E M S,k F R F,k D J A,k E Q S,k D I E,k G J Q,k G K A,k L J B,k E D B,k J L K,k J M Q,k E J G,k F T D,k K D O]), ([N E J M,P G K M,P D E J,N J M O,P G J K,N D E I,P F M O,P L Q R,P I Q R,P E I M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L E K,k D S L,k B E R,k I G E,k A O S,k B D M,k D T B,k E E R,k E E S,k A A D,k E S E,k F J I,k A O D,k A L G,k A R Q,k A R L,k G K S,k A R T,k F Q T,k F O Q,k F R K,k E K R,k J T A,k F Q M,k I M T,k J Q B,k A J B,k D B O,k D J A,k A J A,k G D L,k I F R,k B T T,k G F G,k D O A,k G J G]),
  ([N E G J,N K M O,P F M O,P D E J,N D E I,P L Q R,P I Q R,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k L E K,k D R A,k D T B,k D T Q,k E E S,k F B G,k B E T,k A R L,k J S T,k B D Q,k B E S,k F Q I,k F O G,k D J D,k L J E,k G J Q,k F J I,k F J J,k B M J,k E K T,k D S G,k F O T]), ([P G L O,P M O R,P E G L,N E J M,N E F R],[k A A K,k A A Q,k L E K,k I G I,k I Q B,k A S T,k E L L,k G A A]),
  ([N M O Q,N G L O,P B D G,N B F M,N L M Q],[k A A G,k B Q D,k A A F,k D M A,k E D R,k G K D]), ([N L O Q,P G I O,P I O R,P M O Q,P B D G,N B F M,N B F J,N G L O],[k A A B,k A A Q,k L E K,k D M A,k E E A,k B J Q,k G I S,k G K D,k K D O,k J M S,k F T R]),
  ([N K M O,P I Q R,P F M O,N B F J,P D E J,P L Q R,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k B A G,k L I T,k B G R,k D R O,k E E R,k E E S,k E E T,k A A F,k A A D,k B A I,k B G Q,k G I A,k B L T,k J S T,k B M G,k D Q M,k A G S,k L J F,k F O B,k B T J,k G G T,k B I S,k D B I,k D G S,k D G T,k D I B,k L J D,k D J E,k G D G,k J I K,k E M S,k E Q S,k A F T,k G J Q,k A O S,k L J G,k J O A,k L J I,k L F B,k E J T,k L J J,k G A O,k J T A,k G J B,k F T D,k D L T,k E L J,k I Q A]), ([N Q R S,P L Q R,P F M O,P D E J,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k L I T,k D T B,k E E S,k A A F,k A S J,k E K A,k E L Q,k A R L,k A R O,k F S T,k F Q T,k L J K,k F O M,k F S Q,k D R A,k B Q G,k G G T,k E L J,k D B I,k D G T,k D I E,k F T D,k J D Q,k J M Q,k E Q L,k I G T]),
  ([P L Q R,P D E J,P F M O,N B F J],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k L I T,k L J L,k B G R,k E E S,k G B F,k L G O,k B G Q,k J T Q,k F S Q,k D Q M,k E I B,k F M Q]), ([P M O R,P D E J,N M O Q,P F M O,P O R S],[k A A J,k A A K,k A A Q,k F J J,k A S T,k G J Q,k G A A,k D S L]),
  ([P E G L,P G I L,N K M Q,P G L Q,P O R S,P A B F,P Q R S,P D E J,N J O Q,N E J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k I K G,k I K A,k B G R,k E E T,k F A S,k A Q L,k A S T,k A R B,k G M G,k B G Q,k I D S,k G A E,k E O I,k E O J,k B E A,k D B I,k E I F,k I J D,k J D O,k F M M,k E Q M,k E J O,k J F T,k J T D]), ([P E F O,P G L R,P G I L],[k A A G,k A A J,k A A M,k L E K,k A R S,k F A E,k F A F,k J D O,k J F O,k E J O]),
  ([N F O R,P E G K,P G K O,P D E J,P J M O,N K M S,P G L R,N G J M,N K M O,N L Q R,N D G K,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k B E L,k L J R,k E E T,k J D O,k F A Q,k B D A,k A S T,k I L K,k E J O,k I J B,k J A M,k D B I,k J T D,k D L R,k E J L,k G A D,k K A B,k K A S,k J K S,k I R T,k E R A]), ([N D E G,P G K O,P D E J,P J M O,N K M S,N K M O,N L Q R,N D G K,N J O Q,P B D G,P O R T,P A B F,N K M Q,P G L Q,N B F M,N E G I],[k A A B,k A A J,k A A K,k A A M,k A A Q,k L E K,k A I D,k B F M,k D G Q,k F B L,k A D S,k A S T,k B J Q,k B T E,k E L M,k F E F,k A D R,k F E E,k L J Q,k B E O,k D I J,k D I E,k G K K,k L J S,k D A F,k E O J,k G M G,k G M L,k I K F,k J L R,k D L R,k E J L,k J T E,k K A B,k G A D,k J K S,k K A S,k E M I,k I R T])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N K M O,N B F M,N J O Q,P D E J,N B F J,N L Q R,P O R T,N E G I,N K O R,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L E K,k D F R,k B M M,k B M L,k D S M,k E D B,k E I B,k D Q L,k B G R,k D R O,k E E Q,k E E T,k A E E,k G J Q,k A A D,k B O K,k B J Q,k E L M,k E K R,k G J R,k A R M,k B G Q,k G I A,k A R G,k B F J,k G K I,k D S L,k A Q S,k A S F,k D Q M,k A G S,k D I R,k G J S,k A Q I,k F S A,k F M Q,k B T J,k D B S,k G K B,k G K D,k G D G,k D L O,k D M E,k L J T,k G G T,k D R A,k I E A,k F Q J,k F Q M,k J T D,k J T E,k E J O,k D O J,k I M R,k J A O,k A I S,k E O I,k B T R,k G M F,k G K F,k I J M,k D M R]), ([P F O R,N K O S,N D E G,P B D G,P G L Q,N J O Q,N K M R,P G I L,P D E J,P K M O,P O R T,P A B F],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k L E K,k A I D,k E O K,k E E S,k F A E,k E M K,k I T M,k G M G,k G M L,k L J M,k I K G,k J L R,k J L S,k D I J,k B J L,k D I E,k E J O,k I G T,k J O G,k D L M,k G M M]),
  ([N B F M,P D E J,N J O Q,P O R T,N B F J,N E G I,P J K O,N L Q R,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k D Q L,k D R O,k A A F,k G J Q,k F T J,k A A D,k B T E,k E L M,k A R M,k G I A,k E D R,k L K A,k L I J,k A G S,k F O M,k F S R,k F T D,k B T J,k B E Q,k D R A,k E L F,k G K D,k B E O,k G G T,k F T K,k D M E,k D B I,k D G Q,k D I E,k G D G,k A R S,k L K B,k B D A,k J D O,k J A S,k E J O,k L J Q,k D I J,k J F O,k J O G,k L J R,k E O L,k I G T,k G M M,k D L L]), ([P K M O,N F O R,P D E J,N B F J,P B F O,N E G L,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k L E K,k D Q L,k A A F,k F S R,k A R M,k E L F,k F O M,k D R A,k G G T,k D B I,k D G Q,k D I J,k G D G,k A R S,k J D O,k E O L,k E J O,k J F O]),
  ([P M O S,N E F O,N B F J,P D E J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k L E K,k L I T,k L J M,k B G R,k D R O,k D T B,k A S T,k F B G,k F S R,k B Q K,k E L M,k B G Q,k E F R,k G I A,k A R L,k A T L,k B A G,k E L L,k G B F,k D Q M,k D I R,k G A J,k G B A,k E I B,k E K I,k L J O,k D S G,k E R S,k E K K,k L K D,k A G D,k E M T,k F J L,k F J S,k A B F,k G D G,k B S S,k I J E,k J A Q,k D B I,k D B L,k E I T,k D B E,k G G T,k I J F,k D R A,k E J L,k F K D,k F K E,k K A S,k D S J]), ([N A D E,N M O S,N L Q R,N E F O,N F O Q,N B F J,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A Q,k L E K,k D B I,k D Q L,k E L M,k G G T,k A R M,k D R A,k F O M,k J A O,k J T E,k E F G]),
  ([N E F O,N E G L,P D E J,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k L E K,k L I T,k L J M,k L K F,k D T B,k E E T,k A A F,k A S T,k F B G,k B Q K,k E L M,k A R L,k E L F,k A S S,k A T L,k B Q F,k E L L,k G B F,k B T B,k B A F,k G A J,k E L J,k G B A,k D S G,k L K D,k A G D,k F J S,k L K G,k G D G,k E O E,k E O J,k L K E,k J T D,k J T E,k E J O,k D S J,k J B I,k J A O,k D G Q,k D R A,k G G T]), ([P G J K,N K M O,P Q R S,P E M O,N E J K,N F O S,N F O Q],[k A A A,k A A B,k A A G,k D T B,k A R L,k J A O,k J F M,k D S J,k I R Q,k J T E]),
  ([N E G L,P D E J,N B F J,P F M O],[k A A B,k A A J,k A A M,k A A Q,k L E K,k L I T,k L J M,k L K I,k F B G,k E L M,k A L T,k F A D,k F A E,k F A F,k G M E,k L K E,k L K J,k D R A,k G G T,k D G Q,k D I J,k L J R]), ([P D E J,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I T,k L J M,k L K K,k D R O,k E E T,k A A F,k E T R,k A A D,k A S T,k B J Q,k F B G,k B Q K,k E L M,k G I A,k A S S,k A T L,k F B J,k B Q F,k E L L,k G B F,k A G S,k B A F,k G A J,k A M T,k E L J,k L J O,k B T J,k G B A,k G G T,k E L E,k D S G,k D B I,k L K D,k G D G,k A G D,k E M T,k E O E,k E O I,k E L F,k I L A,k J A S,k E O L,k E E J,k J G D,k J T D,k J T G,k E M L,k E O D,k G J B,k I I L,k D M E]),
  ([P K M O,P B D G,N E F M,N E G I,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k D Q L,k B G R,k E E S,k E E T,k A A F,k A Q L,k E R M,k F F Q,k F L T,k I I B,k A R M,k B G Q,k A Q K,k E L F,k A G Q,k F A D,k F A E,k F A F,k F O M,k D Q M,k F B S,k F D G,k J A S,k J F R,k A M S,k D E R,k D G G,k F M M,k A I F,k A D K,k A E R,k E I F,k D G Q,k D G T,k D A F,k J D O,k L J R,k J D Q,k E M J,k E J O,k D E E,k E K A,k I T A,k J G F,k J T Q,k G I M,k I I L,k D M E]), ([P D G J,N L Q R,P F M O,N F O Q,P B D G,N D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I T,k A I B,k D J K,k E E T,k E T R,k F E D,k J A S,k E L M,k D B I,k D G O,k D G Q,k A Q L,k L K M,k G B F,k J A M,k B M J,k E I B,k B J L,k E J L,k E B K,k F M Q,k E J O,k J T D,k B B E,k B B D,k E Q M,k I J G,k E B M,k K A B,k K A O,k B B G,k B B Q,k E R A,k I S K,k I S M,k K A S,k E B T,k F J L,k G K A]),
  ([N L Q R,N F O Q,N B F G,N D E J,P F M O,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I L,k L K O,k B G R,k D J K,k D M K,k D T B,k A S J,k E T F,k E T R,k A A D,k J A S,k E L M,k D L G,k E F R,k A Q L,k A R L,k A R O,k I D T,k L K M,k G B F,k B E T,k I E G,k A Q K,k J A O,k J A Q,k B M J,k E D B,k E F G,k A O B,k D I D,k E F D,k F R D,k J T E,k A O A,k F A O,k F Q A,k F Q J,k D B R,k A O L,k E G D,k G B T,k A O K,k E M T,k G J O,k G J R,k G K E,k D R K,k B T R,k F R O,k I A I,k K A S,k E J L]), ([P K O Q,N F O Q,P F K O],[k B A L,k B A M]),
  ([P D E G,P J K O,P M O R,P F M O,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k L E K,k L K L,k D T B,k G G T,k E T F,k D J K,k A R L,k D R A,k I D T,k F O T,k E K T,k F J J,k F R L,k G J O,k I F S]), ([P G J K,P E G K,P F M O,P M O S,P L Q R,P B D G,N B F M,N D E G,P J K O,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k L E K,k L I T,k J L L,k B G R,k D M K,k D T B,k E E S,k A D S,k E T R,k A A D,k G K B,k G K K,k A R L,k J S T,k A D R,k I E G,k D A F,k F O R,k F O T,k D F F,k G G R,k J T Q,k F Q G,k B T T,k E K A,k E F T,k I B Q,k K A Q,k K B E,k J L D,k I S A,k E M I])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N F O Q,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k L I T,k L K L,k D M K,k D T Q,k E E S,k A S J,k E T R,k A A D,k A S T,k D J K,k A I R,k G I F,k A R O,k A S S,k A Q L,k A G S,k J A R,k B A F,k B T J,k L K R,k L K M,k L K Q,k E F D,k J S T,k L K S,k D B I,k D I B,k D I E,k J I K,k E Q S,k I Q S,k I Q T,k I R B,k E K R,k E K T,k B R Q,k F J J,k L K T,k D L G,k G K A,k E B T,k B A R,k B A S]), ([P M O Q,N G J O,P O R S,P G I Q,P E J O,P F M O,P O Q T],[k A A J,k A A M,k A A O,k L E K,k J L B,k G B F,k F A K,k E K A,k I S Q,k J M M]),
  ([N B F M,P D G J,P O R S,P G I Q,P E J O,P F M O,P G I L,N J O Q,P F O Q,P B D G,P B G J,P E J K],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k L E K,k L I T,k G K A,k E E S,k E E T,k A D S,k E T R,k A Q L,k G K M,k A D R,k L K M,k A E R,k D A F,k A B A,k E O I,k G M L,k E D A,k J L R,k L L B,k E B T,k F M D,k J S T,k B J L,k E J L,k E J O,k J L E,k J T D,k E M I,k I S M]), ([P B F M,P O R S,P F O Q,P F M O,N K M O],[k A A A,k A A B,k A A O,k L E K,k A G D,k F J J,k E E S,k F J S,k J S T,k E L M]),
  ([N E F S,P M O S,P J L Q,N M O Q,N E F M,N D E G,N B F M,P B D G,P E J M],[k A A A,k A A B,k A A Q,k I S M,k D M K,k E B T,k E G D,k G K A,k G S G,k D L G,k I S B,k I E G,k J M D,k D I D]), ([P M O S,N M O Q,N E G I,N J O Q,P I K M,N G O Q,N B F M,N B F J,P E J M,P G K M,N L Q R,N L M Q,N D E G,P F O Q,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L E K,k B R I,k D G B,k A I A,k D B I,k D G O,k D G Q,k D G R,k B G R,k D M K,k E F B,k A A D,k E L M,k A G S,k A R Q,k I T D,k F O J,k E F R,k E S J,k B T J,k A D M,k G K B,k L L F,k E R A,k J K L,k J K M,k J L E,k D D I,k D I E,k E J L,k E J Q,k G F O,k J L R,k J M A,k F R Q,k G G F,k E R L,k D L G,k I A S,k I E G,k D D M,k G D Q]),
  ([P E G M,N E G J,P I L R,N D G M,N B F O,P G M O,P M R S,N E F S],[k A A A,k A A B,k A A J,k A A M,k G M T,k I S E,k D M K,k A A D,k I B R,k G G R,k B T R]), ([N L Q R,N J O Q,N D E G,P O R S,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k L E K,k L I J,k L I T,k L K L,k L L A,k B G R,k D M K,k E E T,k A A F,k E T R,k A A D,k B Q K,k E L M,k A I A,k D B I,k D G Q,k D G S,k D G T,k D J K,k F A D,k B G Q,k B Q L,k E S J,k F J S,k G B F,k A G S,k A S D,k F O L,k A Q L,k I I B,k B Q B,k A G D,k E L B,k B T J,k F S A,k E D B,k E I B,k G K M,k B D D,k D I M,k L L G,k B R Q,k E K L,k J T D,k B D I,k E J O,k E R A,k B J J,k J O D,k J L R,k G M Q,k G M L,k D L G,k I E G,k L L I,k G S I,k B T Q,k D D L,k G G R,k G D E,k G G B]),
  ([P J K O,N D E G,P F M O,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I T,k L K L,k L L A,k E E S,k A S J,k A A D,k A I A,k D B I,k D G Q,k D G T,k D I B,k D J K,k F A D,k A R O,k A G S,k J I K,k A Q Q,k I I B,k B T J,k E Q S,k I Q S,k I Q T,k I R E,k E K R,k E K T,k L L E,k L L J,k F Q T,k J S T,k D I E,k B R Q,k L K T,k D G G,k D L G,k L L D]), ([N J M R,P I Q R,N D J K,N B E G,P K O S,N E F M,P E G K,N B F M,P J L O,N D E G,N J M O,N E K O,P B D G,P G I Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k J M I,k D M K,k D T B,k A A D,k G K A,k A R L,k D L G,k K R R,k I E G,k B O O,k G G R,k F Q D,k B T T,k I D F]),
  ([N D E G,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I T,k L K L,k L L A,k L L K,k B G R,k D T B,k E E R,k A S J,k A D S,k E T R,k A A D,k A I A,k D B I,k D G Q,k D G T,k D I B,k D J K,k B D A,k B K A,k B K D,k E F D,k E F F,k A R L,k A R O,k A D R,k A G S,k J I K,k A Q L,k B B T,k B A G,k F R B,k B T J,k E Q S,k A Q K,k E Q Q,k G B A,k D I F,k I Q S,k I R I,k I K M,k E K A,k E K R,k J T A,k B M J,k J M Q,k E F M,k E S E,k F J I,k G F K,k G K K,k G T B,k D A F,k D A A,k G K I,k L L L,k F Q M,k I S O,k J L J,k E M I,k E J G,k J L A]), ([P M O Q,P E I L,N E G M,N L O Q,P F M O,N F S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k J L B,k D T B,k A S T,k E J G,k A R L,k I F R,k A S E,k F R K]),
  ([P E I L,N Q R T,N K M O,N E G O,P O R S,N F S T,N E G M,N L O Q,P F M O],[k A A A,k A A B,k A A G,k A A K,k A A Q,k B A G,k L L O,k D T B,k E E S,k A S T,k A T A,k D R K,k E K I,k A R L,k A S E,k A S F,k F R L,k J K O,k J S T,k I J O,k E J L]), ([P E F S,P O R S,N J M R,N B F M,N D E I,N D E L,N K M O,P F M O,N L O Q,P G J M,P D E G,P F O Q,N B F G,N D E K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k B A G,k A I J,k D G K,k D M K,k D T B,k E F B,k G J O,k A S J,k E L T,k E T F,k F A D,k F A K,k G K O,k A T A,k A R L,k A R O,k A L E,k J L E,k L K I,k A S F,k J K M,k D J K,k A O I,k G K M,k D B S,k A F A,k G B T,k E O I,k G M F,k A O O,k L L Q,k J K Q,k A I S,k D F J,k E K L,k B T R,k F Q J,k G K E,k E G D,k J Q B,k G B F,k E L M]),
  ([P M O Q,P O R S,N B F M,P F M O,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I J,k L K L,k L L M,k B G R,k D M K,k D T B,k E E R,k E T F,k A A D,k B R F,k E S E,k G B F,k F T D,k D J K,k A I B,k A I E,k G J O,k A I R,k A R L,k J I E,k L K S,k E K A,k E L M,k J T A,k A Q L,k G F Q,k G K M,k I D T,k D L G,k F A I,k E F D,k E F F,k E F M,k A Q K,k F R K,k I R I,k B O O,k G J R,k I F T,k F Q D,k G T B,k D E G,k J O S,k D A A,k K M R,k G K I,k D O A,k I D F,k G I L,k B T T]), ([P O R S,N B F M,P F M O,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I J,k L K L,k L L A,k L L M,k L L S,k D M K,k D T B,k D T Q,k E E R,k E E S,k A A F,k E T F,k A A D,k A S T,k F T D,k D J K,k F A D,k A I B,k A I E,k G J O,k A I R,k A R L,k G I F,k D S R,k A T L,k J T A,k A Q L,k I D T,k I I B,k D L G,k I E B,k D R K,k G J S,k A S F,k A Q K,k B M L,k F Q M,k F R L,k G J R,k B M J,k J S T,k L L R,k E F D,k E L M,k F Q A,k F J S,k F S A,k G M F,k I J Q,k E F G,k I S S,k J T E,k F Q J,k F R O,k E G D,k K A S,k G K E,k E J L,k B T R,k I A I])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P I L Q,N B F M,N J K Q,N D J K,P L Q R,N J M R],[k A A A,k A A J,k A A M,k I B E,k J Q B,k D M M,k A A D,k G K E,k B T R]), ([N B F M,N B F J,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L K L,k L L M,k L L T,k B G R,k D M K,k D T B,k E E R,k E E S,k A S J,k E T F,k A A D,k A S T,k D J K,k A E A,k A I B,k A I E,k E J T,k E K T,k E L L,k E L O,k A I R,k A R L,k A R O,k A S S,k G K M,k I D T,k D L G,k I E B,k B O J,k B Q K,k L K S,k A F T,k A E S,k F O O,k F O Q,k F O R,k B E S,k F Q B,k E F D,k G I G,k E K R,k J T A,k J T Q,k G K B,k B M J,k F R B,k F Q M,k E F M,k E S E,k F R K,k F Q F,k I A A,k I F M,k G F Q,k D G I,k D A A,k G K I,k L M A,k B J G,k K M R,k D O A,k E J G,k G E I,k K B F,k D D O,k F Q D,k I D E]),
  ([N B F J,P F M O],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k L K L,k L L A,k L L M,k L M B,k D J K,k F A D,k F J I,k I I B,k B M L,k L L E,k B M J,k E K J,k E F D,k L K S]), ([N I L Q,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L I T,k L M D,k B G R,k E E S,k E E T,k A D S,k D Q Q,k A F I,k E M K,k F G M,k G K O,k B G Q,k B I M,k A D R,k B A G,k F J I,k B E A,k A B A,k F J D,k L E T,k E I B,k E K I,k D A F,k E F D,k F G I,k A D T,k F G T,k E K T,k L I S,k L L E,k B J L,k E J L,k L K Q,k E J O,k F B G,k J T D,k F J L,k B S S,k K A S,k E I T,k D S J,k F I D]),
  ([P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k L E K,k L I T,k L M D,k L M E,k B G R,k D R O,k E E S,k A S T,k E M K,k F G M,k G K O,k B G Q,k F J I,k D Q M,k E I B,k K Q A,k F G I,k E K J,k J S T,k L L E,k E L M,k J A L,k J A M,k A M M,k D G Q,k A M K,k G B T,k D B L,k F B D,k F B F,k E G D,k D S A,k F I J,k J T E]), ([P B F J,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k B G R,k D T B,k D T Q,k E T J,k E M K,k F G M,k F G R,k E L M,k E F R,k A R L,k J T R,k E F D,k A T D,k F I A,k G Q A,k I T J,k A T M,k F K O,k D R A,k E B T,k E G D,k I T O,k I T T,k J A A,k F A M,k F G G,k E B M,k D G T,k D A L,k J T E,k I D Q,k I T R,k D F B,k E E G,k A D O,k K A S,k G F D,k E O S]),
  ([P O S T,P I J M,N J K R,N G I Q,P B D J,P J K O,P Q R S,P I L R,P A B M,P M O S,N F M T],[k A A A,k A A G,k A A J,k A A K,k A A M,k L E K,k L M F,k E O S,k D T T,k A T D,k A A D,k G O O,k I T F,k J I S,k J Q T,k J R A,k E E J,k D L D,k I D B,k F E B,k B T L]), ([N M O Q,P I L Q,P B F M,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k L M F,k L M G,k B G R,k D G K,k D T B,k D T Q,k A D S,k A A D,k A S T,k E L M,k B A T,k D E J,k D Q D,k I T M,k I T O,k I T S,k I T T,k B G Q,k A F E,k G I B,k J A J,k F A A,k F A B,k A S K,k E F G,k E F I,k D A O,k D F M,k G I Q,k B M J,k J T E,k B O S,k A B J,k A J O,k E F D,k J F F,k J F E,k D A A,k J F B,k E G D,k L M I,k E I R,k K A S,k I T G,k E B G,k E E G,k D K M,k J E T,k F E B,k I A K,k B T L]),
  ([P I J M,P J K O,N B M O,N O S T,P I L Q,N L Q R,P E G I],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k L E K,k B G R,k D R O,k D T Q,k A T D,k A D S,k G O F,k A A D,k E L M,k B G Q,k F B D,k I E D,k A T B,k D I R,k F A A,k G O L,k J F B,k J F L,k E I R,k I J E,k I G Q,k D K M,k E A G,k F E B,k J F K,k K A S,k B T L,k E E G,k I A M]), ([N K O S,N I K Q,N I J M,P F J S,P Q R S,P E G K,N O S T,P K Q R],[k A A G,k A A J,k A A M,k L M F,k E D K,k E I R,k F L Q,k K A S,k I F B,k I T G,k F A A,k B E F,k A T R,k E B G,k J Q S]),
  ([P K Q R,P J K O,P M O Q,P B F M,N L Q R,N D E L,P E G I,N I J M,N O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E K,k L M F,k L M G,k B G R,k D R O,k D T B,k D T Q,k A S J,k A T D,k A A D,k E L M,k B G Q,k G I A,k I T F,k A S O,k F S E,k F T L,k D I R,k E G R,k F S J,k A M G,k A T T,k L M L,k J F B,k F A A,k I F A,k D E Q,k D L A,k G D B,k G D K,k G I D,k F F D,k E O G,k B T L,k K D S,k I B B,k E E G]), ([P F M S,N K Q R,P M O Q,N B F J,P B F M,N L O Q,N F M Q,P E G K,P J K O],[k A A A,k A A B,k A A J,k A A M,k A A O,k L M F,k D R O,k F A A,k G I A,k I F G,k I I K,k A M R,k D J K,k E D M,k G G T,k K D S,k K E G,k E O G,k G D G]),
  ([P J K O,N O S T,N L Q R,P B F M,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E K,k L M F,k L M G,k L M J,k B G R,k D R O,k D T B,k D T Q,k A T D,k B Q K,k E L M,k B R F,k B G Q,k G I A,k A R L,k I T F,k A S O,k B Q L,k F K O,k G A J,k B R E,k D I R,k I T J,k F S J,k B J I,k G O F,k E G O,k F J M,k D J F,k K O D,k B S S,k A Q E,k A M G,k L M K,k G O K,k L M M,k E B M,k L M O,k J F D,k J F L,k E D O,k I J B]), ([N J K O,P M O Q,N L Q R,P B F M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M G,k B I B,k D T D,k D T R,k E F D,k E F E,k B G R,k A D S,k A A D,k A S T,k E L M,k B I E,k A R L,k B O J,k B G Q,k A S S,k G B A,k J T R,k K D K,k F T L,k E T K,k F D L,k F O R,k F T F,k F T D,k G T K,k K I O,k K D S,k D A A,k I E Q,k E E G,k F F A,k I B B,k B T L,k G I D,k D K M,k D L A,k F L G,k J Q J]),
  ([P F M S,N I O Q,N B F J,P E G I,P B F M,P M S T],[k A A A,k A A B,k A A J,k A A M,k L M F,k E O G,k D T Q,k F A A,k G D K,k I F A,k D E Q]), ([N E F M,N D J K,N F M S,N B F J,N I O Q,N K O S,P I L R,N F M R,P E G I],[k A A A,k A A B,k A A J,k A A M,k L E K,k L M F,k I K S,k B G R,k D R O,k D T Q,k A A D,k I F A,k E B I,k B G Q,k G I A,k D L A,k I R O,k D I R,k G I D,k I F E,k B T L,k J R J,k I B L,k E E J])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P I L Q,N L Q R,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E K,k L M F,k L M G,k L M J,k B G R,k D R O,k D T B,k D T Q,k A A D,k B Q K,k E L M,k E F R,k G I A,k A R L,k I T F,k B Q L,k F K O,k K D J,k K D K,k B J I,k G O F,k L M R,k A T D,k I T J,k L M Q,k A S O,k K O D,k B R T,k F T K,k F S J,k B R S,k D J F,k L M S,k A Q E,k B B L,k J F L,k G O K,k I J A,k I J F,k I J I,k D B L,k D J B,k A J G,k D A A,k G O O,k L M T,k E Q K,k J I S,k J Q T,k J R A,k E E J,k D L D,k B G G,k G I D,k I J D,k B T L,k A I I]), ([P E G I,P Q R T,N B F J,N I O Q,P B F M,P L R S,P G I L],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k L M F,k A F L,k E E S,k E E T,k A S S,k E T K,k I D R,k J A B,k J F J,k K D S,k L M S]),
  ([P F M S,N B F J,P A D E,P J K O,P B F M,P M S T],[k A A B,k A A M,k L M F,k E O G,k E Q J,k G D G,k I F G,k D J K]), ([N L Q R,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L M G,k L O A,k B G R,k D R O,k D T B,k E E T,k A A D,k A S T,k E L M,k B J L,k D T G,k E A R,k E J L,k J Q K,k E F R,k G I A,k A R L,k A S S,k B J K,k E J O,k A R R,k E T K,k L O B,k A G S,k D Q T,k B T J,k I T O,k E T A,k F K O,k K D S,k G O F,k F T F,k J T R,k D O R,k E F D,k I T J,k D R A,k G G T,k D B I,k L O D,k J E R,k J F J,k J F L,k D I J,k I J I,k I J D,k D M E,k G I K,k G J B,k G O R,k G G I,k D J K,k G D G]),
  ([P M R T,N E G I,N B F J,P L Q R,N F M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k D Q L,k B G R,k D R O,k E E R,k E E S,k A A D,k F T E,k J F A,k B S K,k A R M,k B G Q,k G I A,k J T A,k J T Q,k B B L,k D Q M,k A G S,k E F M,k E K A,k J B G,k I T K,k J B K,k E J A,k A K F,k D G T,k J F E,k A K E,k G G T,k J O S,k B T T,k D R D,k D K R,k J D F,k I T I,k G I T,k D O A]), ([N E G I,N B F J,N F M S,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k L O F,k B G R,k J F A,k B S J,k B G Q,k B O I,k D Q J,k D Q M,k B O G,k E T T,k E F K,k J B G,k J F E,k E J A]),
  ([P K O Q,N L O Q,P E G L,N K R S,N F M R],[k A A J,k A A M,k A A O,k L E K,k J D J,k D T K,k K B F,k E T M,k E E A,k I E R]), ([N M S T,N B F J,N F M S,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k D Q J,k L O G,k B G R,k D R O,k D T Q,k E E R,k E E S,k E E T,k E F B,k J I G,k A A D,k A S T,k J F A,k E T T,k B G Q,k G I A,k I T F,k B M G,k J I I,k B K L,k A S S,k K A L,k J B F,k J D A,k D I R,k J D D,k B L Q,k E T K,k E F T,k E I A,k J T A,k D F T,k I D R,k J D F,k A T R,k B A A,k E A T,k G I R,k E G L,k F A I,k J O S,k J Q E,k J F E,k E J A,k I O L,k D K M,k F E B,k B T L,k A I I,k L O I,k B K R,k E A F,k D F R,k I Q J,k J F I,k E K T]),
  ([P J K O,N B F J,N F M S,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k A F L,k L O E,k B J R,k D R O,k D T Q,k E E S,k A T D,k J F B,k A A D,k F T G,k I T M,k A S S,k L O G,k L O J,k G I A,k I T F,k J T S,k B M D,k J S T,k E T K,k B S J,k E E O,k B S K,k B B L,k J F G,k J D B,k J D I,k L E A,k E K T,k D D Q,k I D R,k J F I,k A D I,k J Q E,k A D G,k D E M,k D K R,k E A T,k G D B,k G D K,k G I D,k K B E,k A B J,k B T O,k J F E,k E O R,k I D D,k G O O]), ([N B F J,N F M S,P B F M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k A F L,k L O E,k L O K,k B G R,k D R O,k D T Q,k E E R,k E E S,k A A D,k A S S,k L O G,k L O J,k E F D,k B G Q,k G I A,k E T K,k B S J,k B S K,k F T E,k B B L,k J F G,k J T A,k J D I,k J D J,k E F M,k I D R,k L E A,k E A L,k A G O,k I E S,k F D D,k A I T,k D J A,k J O S,k J Q B,k J F E,k E J A,k L O I,k I R M,k A I I,k D K M,k B T L,k F E B]),
  ([N K R S,P B D G,N J M R,P L Q R,N G I Q,N E G L,N F M R],[k A A A,k A A B,k A A G,k L E K,k B G R,k D T Q,k E E S,k E J A,k B G Q,k K B E,k J B G,k D R J,k D K M,k B E J,k F E B,k J Q B]), ([N A B M,P D E G,N A B F,N E I Q,P E I L,N F K L,P A D F],[k A A A,k A A B,k A A G,k A A K,k A A Q,k D T B,k A S T,k G F B,k A R L,k A S S,k A B G,k G F A,k G S D,k D B O,k G B T,k G D R,k F G L,k D R A]),
  ([N E G L,P B F J,P L Q R,N F M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k B G R,k D T B,k D T Q,k E E R,k E E S,k A F I,k A D S,k A S T,k E M K,k F G M,k F G Q,k F G R,k A R L,k F J A,k A D R,k F D I,k F D J,k J S T,k E K R,k J T A,k J T Q,k A B A,k B B L,k F I M,k D R I,k E F M,k E K A,k D A G,k I T K,k J B K,k A D T,k L O M,k F I E,k J O S,k J O T,k B E J,k A O M,k D E D,k D I I,k D K D,k A M Q,k K S R,k F A L,k J B O,k D Q Q,k D Q S,k E L L,k I T I,k D S D,k L O O,k E O R,k G O S,k G Q B,k G B T,k G S A,k D B O]), ([P D E G,P A B M,P B F J,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B G R,k E E R,k A A F,k F A R,k G J K,k A D S,k E D R,k F K K,k F D J,k E O Q,k E F M,k G R T,k G Q B]),
  ([P B M O,P A B M,P B F J,P M O R],[k A A A,k A A K,k A A O,k A A Q,k L E K,k E O R,k E O Q,k F G O,k E K T,k B M J,k F G T,k E F D]), ([P A B M,N F M S,P L Q R,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L O Q,k B G R,k D M K,k E E R,k E E S,k A F I,k A D S,k E T J,k A S T,k E M K,k F G M,k F G Q,k F G R,k L O R,k F D J,k A S S,k J S T,k E K R,k J T A,k J T Q,k A J M,k E T K,k L O S,k B B L,k E F M,k E E O,k E K A,k G Q A,k G Q B,k J B K,k E F D,k D G T,k F J D,k L O I,k I D Q,k I E R,k F I E,k E A L,k J O S,k J O T,k I E S,k J O R,k D K E,k D K F,k D J A,k E E B,k G O T,k G O I,k J E S,k G D A,k I M I,k D B K])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P D E I,N D E G,N J K R,P G Q R,N A B J],[k A A A,k A A J,k A A Q,k D M O,k D R R,k A I R,k G D S,k F B G,k D B K,k I M J]), ([N D E G,N J K R,P G Q R,N A B M,P L Q R,N L O Q,N J M R,N A B J,N F K L,N G I Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k L M F,k L Q A,k D G T,k D T T,k J O S,k B G R,k A S T,k E F M,k A S S,k L E A,k E T K,k G E S,k I D R,k D B K,k D E M,k I M J,k G D M,k F B G]),
  ([P D E G,N G J L,N A B M,N G I Q,N F K L,P E G L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k A O B,k G S B,k D T Q,k A D S,k A S T,k F A L,k F D J,k A S S,k D E A,k G F A,k G D O]), ([N F M S,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L O E,k L O L,k B G R,k D T B,k D T Q,k E E R,k E E S,k A S T,k J F A,k A F I,k F G Q,k G L A,k L O Q,k L O T,k B G Q,k A R L,k A S S,k J T Q,k F J A,k E K R,k J T A,k A B Q,k E T K,k E E O,k E K A,k B B L,k F I M,k E F M,k J B K,k I T K,k L Q D,k D G T,k L Q B,k I D R,k F I E,k E J A,k K B E,k J B G,k E A T,k D E K,k J Q B,k G F D]),
  ([N K R S,N G L O,P M O Q,N A B F,P J M R,N G I L,N K M Q,N I J M,P K Q R],[k A A A,k A A B,k A A K,k A A Q,k L E K,k D T Q,k E E R,k A S T,k K B G,k K B D,k B T G,k D F A,k E A Q,k E K Q,k A D O,k K T O,k G D K,k E E A,k F I M,k K D O]), ([N G L O,P J M R,N E F M,P E G I,N G I L,N A B F,P J K R,N K M Q,P K Q R],[k A A A,k A A B,k A A K,k A A O,k L M F,k D G K,k D T Q,k D Q D,k F L B,k L Q F,k F I E,k A F E,k G D K,k D A O,k A D O,k D E L,k D E S,k F S F]),
  ([P J M R,P J K R,N A B E,N E F M,N G I L,N A B F,P E G I,N K M Q,P K Q R],[k A A A,k A A B,k A A K,k A A Q,k L E K,k L M F,k L Q G,k D T Q,k A S T,k I F D,k D A G,k G I E,k F G Q,k F I M,k E K R]), ([P J K R,N G I L,N A B F,P L Q R,N A B E,N E F M,P E G I],[k A A A,k A A B,k A A K,k A A O,k A A Q,k L E K,k L M F,k B J T,k D T Q,k E E S,k D Q E,k B M G,k I E D,k B R E,k F S T,k L Q I,k J Q B,k D E M,k E A T,k G D K,k K B E,k F I E]),
  ([P E G I,N F K L,N A B F,N D E G,N A B M,N A B J,P L Q R,N A B E,N E F M],[k A A A,k A A B,k A A K,k A A O,k A A Q,k L E K,k D R O,k D T Q,k E E R,k E E S,k A S T,k A M F,k A S S,k I E G,k A L M,k I D R,k L Q J,k B K F,k B K I,k J M F,k J O S,k J T A,k B E I,k D E M,k L Q B,k G D K,k E E O,k F G R,k J T Q]), ([N J K R,P A D E,N A B F,P L Q R,P G I Q,N E F M,N A B E,N D E G],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k L E K,k L M F,k D T E,k B G R,k E E R,k E E S,k J O T,k B K I,k A R L,k B E M,k J T A,k I F A,k E F M,k D A F,k I F I,k I T K,k D A J,k D I D,k F F M,k J M E,k E K A,k J T Q,k F F S,k F G R,k D J K,k G D G]),
  ([P E J K,P J K R,N A B E,N I L O,P B F K,N E F R,N E F M],[k A A A,k A A B,k A A O,k A A Q,k L E K,k L M F,k B G R,k E E R,k I Q S,k I F G,k J T A,k E F D,k E F M,k E J G,k I F I,k K B F,k D A J,k F G B]), ([N F K L,N A B M,N A B F,N A B E,N E F M,P L Q R,N D E G,N A B J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A Q,k L E K,k L M F,k D A T,k L Q K,k E E S,k A S J,k A S T,k D B I,k D G Q,k D G T,k D I B,k A R O,k I T I,k L Q L,k J I K,k F Q T,k E Q S,k D I E,k L Q M,k D J K,k G D G,k G E T,k F G Q,k F I E,k E K R,k E D Q,k F I M,k I M L]),
  ([P G I L,P J K R,P B E J,N E F M,N A B F,N B F J,N D E G,N L O Q,P L Q R],[k A A A,k A A B,k A A G,k A A Q,k L E K,k L M F,k B G R,k D T B,k D T Q,k F O E,k I T I,k E F M,k A R L,k G D K,k B J G,k E J G,k I T K,k D E Q,k D I D,k I F A,k I E G,k D B I,k G D G,k D J K,k F G B,k I F G,k K B F,k E B K]), ([P J K R,N A B F,P L Q R,N A B E,N E F M,N D E G,N B F J,N L O Q],[k A A A,k A A B,k L M F,k B G R,k E F M,k I F I,k D A J,k L Q Q,k D G Q,k L Q J]),
  ([N A B M,N D E G,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k A B K,k L O E,k L Q E,k B G R,k D R O,k D T B,k E E R,k E E S,k A S J,k A D S,k G F B,k F A A,k A R L,k A R O,k A D R,k A B G,k F Q T,k A B A,k D B G,k D I E,k L Q O,k F J A,k G A O,k G A R,k A F F,k G E D,k E F M,k E K A,k G I A,k L Q R,k I T K,k B K F,k D E B,k L E A,k I E G,k D E A,k J M E]), ([N B F J,N J K R,P L Q R,N D E G,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k D R R,k D T E,k B G R,k E E R,k E E S,k A A D,k A S T,k B K F,k B K I,k G I A,k A R L,k A S S,k J T A,k E F M,k I F I,k I T K,k L E A,k D I D,k A G S,k D B I,k D G T,k I E G,k B T J,k J M E,k J M F,k E K A,k D I I,k G A R,k J T Q,k I F D,k D M A,k G I K,k G J B,k F F S,k E M O,k D J K,k G D G])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N J K R,N D E G,N B M O,P L Q R,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L Q T,k D M O,k D T E,k J O S,k B G R,k E E R,k E E S,k E T J,k B K F,k B K I,k E M K,k F G R,k A R L,k E T G,k J T A,k J T Q,k A F B,k D O O,k E F M,k E E O,k E K A,k G Q B,k G Q D,k D I D,k I E G,k J M E,k D G T,k I D Q,k L E A,k E A L,k A I R,k G O T,k F B G,k G D A,k I M J,k D B K]), ([P B F J,N B M O,N E F M,N D E G],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k L E K,k L M F,k L M G,k E E R,k G Q A,k E M K,k F G Q,k D D R,k L R A,k E F D,k E F F,k J T A,k A A T,k F I E,k B O O,k K B F,k E L L,k E J G,k F O D,k D G Q,k L Q J]),
  ([N A B F,N B F J,N D E G,P L Q R,P J K R,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k L M F,k A B I,k D A Q,k D A R,k B G R,k D T B,k D T Q,k E E R,k E E S,k A S J,k D D R,k A S S,k A S L,k A R L,k G D K,k G D T,k A R O,k A A T,k A L M,k A B F,k F Q T,k L Q R,k D B F,k F S F,k G A O,k J T A,k D E L,k F O Q,k I D R,k A G F,k D A F,k D B I,k A E R,k G D G,k F F R,k D J K]), ([P L O Q,N E F R,P B D G,N D E G,P A B F,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k L E K,k E E R,k A A F,k F R F,k A S T,k G A O,k J T A,k D I G,k A S S,k F T D,k E M M,k E L J,k G J B,k I Q A,k D L T]),
  ([N E G I,N D E G,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L E K,k L M F,k A I A,k D B I,k D G O,k D G Q,k D G T,k D I B,k L O E,k L Q E,k L Q S,k E E S,k A A D,k A G S,k A R Q,k A R S,k I T I,k I T O,k J I K,k E Q J,k B T J,k F Q T,k E O Q,k E Q S,k D I E,k L R A,k L R B,k A T G,k L R D,k A T F,k L R E,k E J G,k K D O,k E O E,k I K T,k J B Q,k J D I,k E D Q,k D I I,k E M R,k I F D,k G J B,k D M A]), ([N L O Q,N D E G,P B F M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L O E,k L Q E,k L Q S,k L R F,k B G R,k D R O,k D T Q,k E E S,k A A D,k I T M,k F A A,k E F M,k J S T,k D Q D,k I F A,k B R E,k E O Q,k L R A,k L R B,k A T G,k G I A,k L R D,k L E A,k E O B,k E O G,k A T O,k D Q G,k E O E,k B S G,k E K R,k K D O,k E L K,k E B D,k E E A,k L B K,k I I O,k G I D,k G S Q,k B T L]),
  ([N D E G,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L O E,k L Q E,k L R F,k L R G,k D R O,k D T Q,k E E R,k A A F,k A S T,k F A A,k G A O,k G B M,k G B O,k J T A,k A S S,k I E D,k E L Q,k B T G,k B K I,k F G Q,k F T D,k F T E,k A L M,k F S T,k G I A,k L R D,k E L J,k B S J,k I D R,k E K Q,k E M M,k E O B,k E A K,k K T O,k G J A,k I I T,k D I T,k E A Q,k D B T,k I Q L,k K A K,k E Q S,k J G O]), ([P A B F,P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k L E K,k L O E,k L Q E,k L R I,k D T B,k E E S,k B J Q,k E M K,k E O G,k A R L,k G G T,k D R A,k B E T,k F O Q,k F O R,k B F F,k E K R,k J T Q,k K A L,k F A R,k E O E,k E K A,k D R J,k J B L,k J B K,k J O S,k B E J]),
  ([N B F J,P D E G,P L Q R,N E F M,N A B F],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k L E K,k L M F,k B G R,k D R O,k D T B,k D T Q,k E E R,k E E S,k G G T,k G I A,k A R L,k G I F,k D R A,k G B T,k F O Q,k F O R,k I T J,k D B L,k D B O,k J T A,k J T Q,k E F D,k I F F,k E F M,k E K A,k E J G,k I F I,k K B F,k D B R,k F Q D,k F B G,k I M K]), ([N A D E,N D E I,P I Q R,N E J L,N J K R],[k A A J,k A A Q,k D B O,k D B R,k I M K,k F B G]),
  ([P A D E,P E I L,N A B F,P D E G,N F K L,P B F J,P M O R,N E G Q,P G I O,P I Q R],[k A A G,k A A M,k G B T,k A D A,k F G K,k G O S,k A M Q,k L O S,k L O O]), ([N J K R,P F M S,N A B F,P D E G,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k D T T,k J O S,k B G R,k E E R,k E E S,k A D S,k F A A,k J O T,k A S T,k B K I,k F A L,k D Q E,k I F J,k L R K,k A S S,k J T A,k D Q Q,k D Q S,k A F I,k F G R,k E F M,k I T I,k F J A,k J T Q,k I F I,k D S D,k E E O,k E K A,k A O T,k F B B,k L R M,k L R L,k F B F,k G S D,k E I K,k A J R,k F D S]),
  ([P B F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L O E,k L Q E,k L R I,k L R J,k B G R,k D R O,k D T Q,k E E R,k A S T,k F A A,k L R O,k B G Q,k F A L,k A S S,k L R K,k D Q M,k A L M,k F G Q,k F I E,k F I F,k I T G,k E K R,k J T A,k E J A,k B Q A,k F I M,k B J A,k F G J,k E F L,k F G T,k G B T,k B L A,k E F D,k B O O,k L E T,k K B F,k E L L,k E J G,k I E S,k J Q A,k D B L,k F B D]), ([N E G J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L R Q,k B G R,k D R A,k D R O,k D T B,k E E R,k A D S,k A A D,k A S T,k D G B,k G K O,k B E T,k G K S,k A R L,k G L J,k G I A,k A S E,k F O Q,k F O R,k I T J,k A J S,k F R K,k E K R,k J T A,k E F D,k E F E,k D A E,k F Q M,k E F M,k J T R,k B O J,k A E F,k I T K,k E K A,k E L M,k F Q B,k G T Q,k D G I,k D A A,k G K I,k L M A,k K M R,k D O A,k E J G,k G J F,k K B F,k B T T,k F Q D,k I D F]),
  ([N I L O,N L Q R,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L M G,k B J I,k D T F,k E A L,k E E R,k A S J,k A A D,k E L M,k D G B,k G J M,k G G T,k B J G,k B J L,k E J L,k E T I,k A R O,k F K T,k I E G,k E J O,k K D S,k D O Q,k I T L,k D A E,k F T F,k A S B,k D I E,k A E F,k J T R,k F S A,k I F B,k E B K,k D I M,k D L O,k G L R,k G T O,k G L M,k G S F,k B T J,k G J J,k G K B,k D M A,k J O F,k I F D,k D F G]), ([N J K R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L R Q,k L R R,k D R R,k D T T,k B G R,k E E R,k A D S,k A A D,k J O T,k B K I,k D G B,k G J M,k G K O,k B G Q,k G L J,k J T A,k I E G,k G G T,k G I A,k A J S,k E F M,k L Q T,k D I R,k D J F,k D A E,k E L M,k L R S,k I F E,k G L O,k A E F,k I F F,k K O D,k G T M,k G T Q,k D F K,k I F A,k B T R,k D A A,k D L A,k G L L,k G K I,k G I D,k B T L,k I B A,k I D B,k E E G,k E E J,k K D S,k F T F,k J R F,k J T R,k G K F,k D M Q])
]
private def rs27 : List (List Lit × List Cid) := [
  ([N K O Q,N L Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L M G,k E F D,k B G R,k D R O,k D T Q,k E E S,k A A D,k B Q K,k E L M,k I T M,k D G B,k G J M,k G L I,k A T D,k G L R,k B G Q,k G I A,k B M D,k E L L,k K D K,k I E G,k I F G,k G A J,k G J I,k D I R,k L R S,k F T I,k F T D,k D F L,k D J K,k I F E,k I F F,k K O D,k G L Q,k G J Q,k B J A,k E A F,k A I S,k D J B,k A R F,k L A E,k B I T,k I E E,k B T R,k A R E,k G I D,k G L L,k B T L,k I A J,k I D A,k E E G,k E E J,k K D S,k J R F,k F T F]), ([N L Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L M G,k L S A,k B G R,k D T Q,k A D S,k A A D,k B Q K,k A S T,k E L M,k D G B,k G J M,k B O K,k F T G,k B G Q,k B Q L,k E F O,k A S S,k G B A,k J T R,k K D K,k I E G,k B O J,k L R S,k A L M,k G J T,k F T F,k F T D,k F T L,k K I O,k G T K,k K D S,k I E Q,k D A A,k E E G,k F F A,k I B B,k B T L,k G I D,k D K M,k D L A,k F L G,k J Q J]),
  ([P I L O,N K M R,P K O Q,N L O Q,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L M F,k L R Q,k L R R,k L S B,k B G R,k D R O,k D T Q,k A D S,k A A D,k F T G,k A S T,k F G R,k I T I,k G J M,k F L M,k B G Q,k E F M,k G L J,k G I A,k I F F,k K I O,k A J S,k D I R,k D B L,k D J A,k L E A,k L F T,k D A E,k J Q I,k G I D,k A E F,k I S G,k B T L,k E R A,k G T L,k J K T,k E E A,k K A G]), ([P Q R S,N L O Q,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L M F,k L R Q,k L R R,k L S B,k B M E,k D F D,k A D S,k A A D,k G B A,k J T R,k A S T,k D G B,k G K O,k G A R,k E S D,k J E Q,k A S S,k K D K,k G G T,k A D L,k E T O,k A F T,k F D L,k F T D,k L S D,k D E I,k E A L,k A R R,k G S E,k F R I,k B T J,k D I I,k G J B,k I E R,k D M A]),
  ([N I L O,P K M S,P I Q R,N D G I,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L S B,k D K Q,k B J I,k E J G,k B G R,k E E S,k A S J,k A A D,k A S T,k B K K,k F G R,k D G B,k G J M,k F L M,k B J G,k B G Q,k A R O,k B T J,k B K J,k G G T,k K D O,k D L G,k D L A,k B E A,k F Q T,k F T D,k F E I,k I F A,k F M Q,k D I E,k D B I,k D G T,k E I J,k J M I,k J M Q,k J K T,k I R S,k E R A]), ([P K M S,N D G I,P K O Q,N L O Q],[k A A K,k A A O,k A A Q,k L E K,k L M F,k L R R,k L S E,k F T G,k F G R,k I T M,k F L M,k B T I,k E K A,k B T G,k L S F,k E L K,k K I O,k L S D,k F T D,k L B K]),
  ([P E G I,N K M S,P O Q S,N D G I],[k A A A,k A A B,k A A J,k A A M,k L M F,k L R Q,k B G R,k G J M,k B G Q,k I F A,k D K M,k D L A,k I E E,k J R G]), ([N D G I,N L O Q,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L S B,k B M E,k L S E,k L S G,k E F A,k A S J,k A A D,k F T G,k D G B,k G J M,k G K O,k B T I,k E K A,k B M B,k A R O,k B T J,k I E G,k G G T,k B T G,k F Q T,k E L K,k D I E,k L S I,k D B I,k D G T,k K I O,k L O G,k D O A,k E J G,k K A M,k K B F,k K D O,k B B R,k B O D,k B Q I,k B B Q,k J M Q,k J M T,k E R A,k G K B,k G K K,k G K D,k I S A,k D M A,k I B Q,k I F D,k B T T,k G I J]),
  ([N L O Q,P K O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L S B,k L S E,k L S J,k B G R,k D R O,k D T Q,k A D S,k A A D,k A S T,k D G B,k G J M,k G K O,k E E O,k B G Q,k E F M,k G L J,k G G T,k G I A,k G I D,k A J S,k A G S,k D I R,k B T L,k B T O,k D A E,k L E A,k L A L,k A E F,k I F D,k G T Q,k E E A,k D A A,k K B F,k K D O,k G K I,k F T D,k G S F,k K A G,k E A L,k J K T,k G T M,k I F F,k F A K,k B T R,k D J A,k I S J,k J Q I,k I B T,k G K F]), ([P E G I,N I L O,P L O R,P K M R,P M Q S,P E G L,N F K L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k L E K,k L M F,k L R Q,k D R O,k D T Q,k E E R,k A S T,k F G Q,k F T A,k F T E,k J B E,k I T M,k G J M,k A S S,k G I A,k B S J,k E T M,k I E D,k D G E,k I D R,k L E O,k B A K,k E A Q,k F A I,k K B D,k B A O]),
  ([P L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L R T,k D F D,k D R O,k D T Q,k E E R,k A D S,k A A D,k B Q L,k A S T,k D B A,k D G D,k G K O,k G A O,k G B O,k J T A,k A D R,k A S S,k B R E,k G G T,k G I A,k B T G,k B K G,k E S B,k A F T,k F S T,k F M K,k A D L,k E K Q,k K T O,k D E I,k A R R,k F R F,k D I G,k G J D,k L S L,k A G S,k D A F,k D F E,k B T J,k J I K,k L R E,k E M F]), ([P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k L E K,k L M F,k L R Q,k L R R,k L S B,k L S M,k B G R,k D R O,k E E S,k A S J,k D G B,k G J M,k G K O,k L S K,k B G Q,k A R O,k G G T,k G I A,k E F D,k F Q T,k D I R,k G L R,k D I E,k I F E,k G J J,k I F B,k E I M,k D M A,k D L O,k K D O,k I F D,k G K B,k F T D,k D I I,k J M R]),
  ([],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k L E K,k L M F,k L R Q,k L S B,k L S M,k L S O,k B G R,k D R O,k A A D,k D G B,k G J M,k G K O,k L S K,k A E A,k B G Q,k A A R,k B T J,k B T L,k G I A,k E F D,k L A L,k A G S,k D I R,k I F G,k I F D,k I F A,k I F E,k I D S,k E E A,k D B D,k E A F,k E A L,k K D O,k G K R,k I F F,k F T D,k D J A,k J Q I])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))) (.node (.node (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16))) (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20)))) (.node (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23))) (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.leaf rs27)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N D E F,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N D E F] := ⟨N D E F, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 3 4 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [N O Q R] := ⟨N O Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 12 13 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2.main
