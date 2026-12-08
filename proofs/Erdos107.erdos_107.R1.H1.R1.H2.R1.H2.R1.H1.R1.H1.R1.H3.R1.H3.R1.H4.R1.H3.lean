import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H4.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (2467 original clauses, 582
learned clauses, 18134 unit-propagation hints, max 83 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [N K O R], [N I L S,N D F G], [N I L S], [P M O R]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1T A B D G, .m3T A B D G, .m1F A B D I,
  .m1T A B D I, .m3T A B D J, .m2T A B E F, .m2T A B E G, .m3F A B E G, .m1F A B E I, .m3F A B E I, .m1F A B F I,
  .m1F A B G I, .m1T A B I M, .m1F A D E F, .m1T A D E F, .m3F A D E F, .m3T A D E F, .m3T A D E G, .m1F A D E I,
  .m3T A D E I, .m3T A D E J, .m1T A D G J, .m1F A E F G, .m1F A E F I, .m3F A E F I, .m1F A E F J, .m3T A E F J
]
private def sp1 : List (OrigSpec) := [
  .m1F A E G I, .m3T A E G M, .m2T A E I J, .m2T A E I M, .m3T A E I M, .m3F A F G I, .m3T A F G J, .m3T A F G M,
  .m1F A F I J, .m3T A F I J, .m3F A F J K, .m3F A I J K, .m3F A I J L, .m3T A J K M, .m1F B D E F, .m2F B D E F,
  .m2T B D E F, .m3F B D E F, .m1F B D E G, .m1F B D E I, .m2F B D E I, .m3F B D E I, .m1F B D E J, .m3F B D E J,
  .m2F B D F G, .m1F B D F I, .m1T B D F I, .m3F B D F I, .m3T B D F I, .m1F B D F J, .m3T B D F J, .m3F B D G I
]
private def sp2 : List (OrigSpec) := [
  .m3T B D G I, .m3F B D G J, .m1T B D I J, .m2T B D I J, .m2F B D I L, .m3F B D I L, .m1T B D K M, .m1F B E F G,
  .m1F B E F I, .m2T B E F I, .m3F B E F I, .m3T B E F I, .m1F B E F J, .m3F B E F L, .m3F B E F Q, .m3T B E G I,
  .m1F B E G J, .m3T B E I J, .m3F B E I K, .m3T B E I K, .m3T B E J L, .m1F B E K L, .m3T B E K M, .m3F B F G I,
  .m1F B F G J, .m1T B F I J, .m3T B F I J, .m1T B F I L, .m2F B F I L, .m3F B F I L, .m2T B G I J, .m3T B G I J
]
private def sp3 : List (OrigSpec) := [
  .m3F B I J K, .m3F B I J L, .m3F B I J O, .m3F B I K L, .m3T B I L O, .m3F B I L Q, .m3T B J K M, .m3F B K M O,
  .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I,
  .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2T D E F J, .m3T D E F J, .m1T D E F K, .m2T D E F K, .m1T D E F L,
  .m2T D E F M, .m3T D E F M, .m3F D E F Q, .m1F D E G I, .m3T D E G I, .m1F D E G J, .m2T D E G J, .m1F D E G K
]
private def sp4 : List (OrigSpec) := [
  .m1T D E G M, .m2T D E G M, .m3T D E G M, .m3F D E G Q, .m3F D E G T, .m1T D E I J, .m2T D E I J, .m3T D E I J,
  .m1F D E I K, .m2T D E I K, .m3F D E I K, .m3T D E I K, .m1T D E I M, .m3T D E I M, .m1T D E J K, .m3T D E J L,
  .m1T D E J M, .m2T D E J M, .m3T D E J M, .m3F D E K L, .m1T D E K M, .m3T D E K M, .m3T D E L M, .m2F D E O T,
  .m1F D F G I, .m2F D F G I, .m3F D F G I, .m3T D F G I, .m1T D F G J, .m3F D F G J, .m3T D F G J, .m3F D F G K
]
private def sp5 : List (OrigSpec) := [
  .m3F D F G L, .m2T D F G M, .m3T D F G M, .m2F D F G Q, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m1T D F I K,
  .m3F D F I K, .m2F D F I L, .m3F D F I L, .m3F D F I Q, .m2F D F J K, .m2T D F J M, .m3T D F J M, .m2F D F K L,
  .m1T D F K M, .m3T D F K M, .m3F D F K Q, .m2T D G I J, .m3T D G I J, .m1T D G I K, .m2F D G I L, .m2T D G J M,
  .m3T D G J M, .m3F D G J R, .m1T D G K M, .m2T D G K M, .m3T D G K M, .m2F D G O R, .m2F D I J K, .m2T D I J M
]
private def sp6 : List (OrigSpec) := [
  .m3T D I J M, .m3F D I K L, .m1T D I K M, .m2T D I K M, .m2T D I K O, .m3T D I K O, .m3F D I K Q, .m2T D I L M,
  .m3T D I L M, .m3F D I L Q, .m3F D I M O, .m2F D J K L, .m1T D J K M, .m3T D J K M, .m1T D J K O, .m3T D J K O,
  .m3T D J K Q, .m3T D J K R, .m2T D J O R, .m3F D K M O, .m3T D O Q T, .m1T E F G I, .m2F E F G I, .m1F E F G J,
  .m1T E F G J, .m2T E F G J, .m3F E F G M, .m2F E F G Q, .m3F E F G S, .m1T E F I J, .m1F E F I K, .m1T E F I K
]
private def sp7 : List (OrigSpec) := [
  .m2T E F I K, .m3F E F I K, .m1F E F I L, .m1T E F I L, .m2F E F I L, .m2T E F I L, .m3F E F I L, .m1T E F I Q,
  .m1F E F I S, .m2F E F I S, .m3F E F I S, .m2F E F I T, .m3F E F I T, .m1F E F J K, .m2F E F J K, .m2T E F J K,
  .m3F E F J K, .m2F E F J L, .m2T E F J M, .m1T E F K M, .m3T E F K M, .m1T E F K O, .m2T E F K O, .m2T E F L M,
  .m2F E F L Q, .m3T E F L S, .m2F E F S T, .m1T E G I J, .m2T E G I J, .m3T E G I J, .m1F E G I K, .m2F E G I K
]
private def sp8 : List (OrigSpec) := [
  .m2T E G I K, .m3F E G I K, .m2F E G I L, .m3F E G I L, .m1T E G I Q, .m2F E G I Q, .m2T E G J K, .m1F E G J L,
  .m2T E G J M, .m3T E G J M, .m2T E G M O, .m3F E G Q S, .m2F E I J K, .m3F E I J K, .m1T E I J L, .m2F E I J L,
  .m1T E I J O, .m1F E I K L, .m2F E I K L, .m3F E I K L, .m2T E I K M, .m3T E I K M, .m2T E I K O, .m3T E I K O,
  .m3F E I K Q, .m3F E I K S, .m1T E I L M, .m3T E I L O, .m2F E I L Q, .m3F E I L Q, .m1T E I L S, .m2F E I L S
]
private def sp9 : List (OrigSpec) := [
  .m3F E I L S, .m3F E I L T, .m2T E I M O, .m2F E I Q S, .m2F E I Q T, .m2F E I S T, .m2F E J K L, .m3F E J K L,
  .m1T E J K M, .m3T E J K M, .m1T E J K O, .m2T E J K O, .m3T E J K O, .m1T E J L M, .m3T E J L M, .m2T E K L M,
  .m3T E K L M, .m2T E K L O, .m2F E K L T, .m3F E K L T, .m2T E K M O, .m3F E K M O, .m3T E M O R, .m1T F G I J,
  .m2T F G I J, .m3T F G I J, .m1F F G I K, .m1F F G I L, .m1T F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L
]
private def sp10 : List (OrigSpec) := [
  .m3F F G I Q, .m2F F G I S, .m2F F G I T, .m3F F G I T, .m1F F G J K, .m1T F G J K, .m2F F G J K, .m3F F G J K,
  .m2F F G J L, .m1T F G J M, .m2T F G J M, .m2F F G K L, .m3F F G K L, .m1T F G K M, .m3T F G K M, .m2F F G Q T,
  .m2F F G S T, .m1F F I J K, .m2F F I J K, .m3F F I J K, .m2F F I J L, .m3T F I J L, .m1F F I K L, .m2F F I K L,
  .m3F F I K L, .m1T F I K M, .m2T F I K O, .m3F F I K Q, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L Q
]
private def sp11 : List (OrigSpec) := [
  .m3F F I L Q, .m2F F I L S, .m3F F I L S, .m3F F I L T, .m2T F I M O, .m2T F I M Q, .m2F F I Q S, .m3F F I Q S,
  .m2F F I S T, .m3F F I S T, .m2F F J K L, .m3F F J K L, .m1T F J K M, .m3T F J K M, .m1T F J K O, .m2T F J K O,
  .m3T F J K O, .m1T F J K R, .m1T F J L M, .m3T F J L M, .m2F F J L Q, .m3F F J L Q, .m3T F J L R, .m2T F J M O,
  .m2T F J M Q, .m2T F J M R, .m2T F J O Q, .m2T F J O R, .m2T F K L Q, .m1F F K M O, .m3F F K M O, .m3F F L O Q
]
private def sp12 : List (OrigSpec) := [
  .m3F F L Q R, .m2F F L Q S, .m3T F M O Q, .m3T F M O R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M,
  .m2F G I J M, .m2T G I J M, .m3T G I J M, .m1T G I J O, .m2T G I K L, .m3F G I K L, .m2T G I K M, .m2T G I K O,
  .m1T G I L M, .m2T G I L M, .m3T G I L M, .m1T G I L O, .m2T G I L O, .m3T G I L O, .m1F G I L Q, .m2F G I L Q,
  .m3F G I L Q, .m2F G I L S, .m3F G I L S, .m3F G I L T, .m2F G I O Q, .m3F G I O Q, .m2F G I Q S, .m3F G I Q S
]
private def sp13 : List (OrigSpec) := [
  .m2F G I S T, .m3F G I S T, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2T G J K M, .m3T G J K M, .m1T G J K O,
  .m3T G J K O, .m3T G J K R, .m3T G J L M, .m3T G J L O, .m2T G J M O, .m2T G J M Q, .m3T G J M Q, .m2T G J M R,
  .m3T G J M R, .m2T G J O Q, .m2T G J O R, .m2T G J Q R, .m2T G K L M, .m2T G K L O, .m1F G K M O, .m3F G K M O,
  .m3F G K M R, .m2F G K O R, .m2T G K Q R, .m1F G L M O, .m3F G L M O, .m1F G L O Q, .m3F G L O Q, .m2F G M O Q
]
private def sp14 : List (OrigSpec) := [
  .m3F G M O Q, .m3T G M O Q, .m1T G M O R, .m2T G M O R, .m3T G M O R, .m2F G O Q S, .m2F I J K L, .m3F I J K L,
  .m1F I J K M, .m3F I J K M, .m1F I J K Q, .m2F I J K Q, .m3F I J K Q, .m1F I J L M, .m3F I J L M, .m2F I J L O,
  .m2F I J L Q, .m3F I J L Q, .m1F I J M O, .m2F I J M O, .m3F I J M O, .m3T I J M O, .m1F I J M Q, .m3F I J M Q,
  .m1F I K L Q, .m2T I K L Q, .m1F I K L S, .m2T I K L S, .m1F I K M O, .m3F I K M O, .m2T I K M Q, .m2F I K O Q
]
private def sp15 : List (OrigSpec) := [
  .m3F I K O Q, .m2F I K O R, .m3F I K O R, .m2T I K Q R, .m3T I K Q R, .m3T I K Q S, .m1F I L M O, .m3F I L M O,
  .m3F I L M Q, .m2F I L M S, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m1T I L O S, .m3T I L O S, .m3F I L Q R,
  .m1T I L Q S, .m2F I L Q S, .m3T I L Q S, .m2F I L S T, .m3F I L S T, .m3T I O R T, .m1F I Q R S, .m3F I Q R S,
  .m3T I Q S T, .m1F J K L O, .m1F J K L Q, .m2F J K L Q, .m3F J K L Q, .m2F J K L S, .m3F J K L S, .m2F J K L T
]
private def sp16 : List (OrigSpec) := [
  .m3F J K L T, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m2T J K M Q, .m3F J K M R, .m2F J K M T, .m1T J K O Q,
  .m3T J K O Q, .m3T J K Q R, .m2F J K Q S, .m1F J L M O, .m3F J L M O, .m2T J L Q S, .m3F J L Q S, .m3T J L S T,
  .m2T J M O Q, .m3T J M O Q, .m2T J M O R, .m3T J M O R, .m3T J M O T, .m2T K L M R, .m1T K L M T, .m2T K L O Q,
  .m2T K L O R, .m1F K L Q R, .m2F K L Q R, .m2T K L Q R, .m1F K L Q S, .m1T K L Q S, .m2T K L Q S, .m3F K L Q S
]
private def sp17 : List (OrigSpec) := [
  .m3T K L Q S, .m1F K L Q T, .m1T K L Q T, .m3F K L Q T, .m3T K L Q T, .m1F K L R S, .m3F K L R S, .m2T K L R T,
  .m3F K L R T, .m1T K L S T, .m2T K L S T, .m3F K L S T, .m3T K L S T, .m2T K M O Q, .m2T K M O R, .m3T K M O R,
  .m1T K O Q R, .m2F K O Q R, .m2F K O Q S, .m3F K O Q T, .m2F K O R S, .m3F K O R S, .m2F K O R T, .m3F K O R T,
  .m2F K O S T, .m1F K Q R S, .m1T K Q R S, .m2F K Q R S, .m3F K Q R S, .m2F K Q S T, .m3F K Q S T, .m3T K Q S T
]
private def sp18 : List (OrigSpec) := [
  .m2F L O Q R, .m2F L O Q S, .m2F L O R S, .m2F L O S T, .m2F L Q R S, .m3F L Q R S, .m3F L Q R T, .m2F L Q S T,
  .m2T L Q S T, .m3F L Q S T, .m3T L Q S T, .m2T L R S T, .m2T M O Q R, .m3F M O Q R, .m2T M O R T, .m3T M O R T,
  .m3F O Q R S, .m2T O Q R T, .m2F O R S T, .m3F O R S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G,
  .k5 A B D F I, .k5 A B D F J, .k5 A B D F M, .k5 A B D G J, .k5 A B D G L, .k5 A B D G M, .k5 A B D I J, .k5 A B D I K
]
private def sp19 : List (OrigSpec) := [
  .k5 A B D I L, .k5 A B D J M, .k5 A B D K M, .k5 A B D L M, .k5 A B D O R, .k5 A B E F G, .k5 A B E F J, .k5 A B E F M,
  .k5 A B E G J, .k5 A B E G M, .k5 A B E I J, .k5 A B E I K, .k5 A B E J M, .k5 A B E K M, .k5 A B F G J, .k5 A B F G M,
  .k5 A B F I J, .k5 A B F J M, .k5 A B G I J, .k5 A B G I O, .k5 A B G J M, .k5 A B G J O, .k5 A B G K M, .k5 A B I J M,
  .k5 A B I K M, .k5 A B I L O, .k5 A B J K M, .k5 A B M O R, .k5 A D E F G, .k5 A D E F J, .k5 A D E F M, .k5 A D E G J
]
private def sp20 : List (OrigSpec) := [
  .k5 A D E G M, .k5 A D E I J, .k5 A D E I K, .k5 A D E J M, .k5 A D E K M, .k5 A D E K O, .k5 A D E L M, .k5 A D E O Q,
  .k5 A D F G J, .k5 A D F G M, .k5 A D F I J, .k5 A D F I K, .k5 A D F J M, .k5 A D F K M, .k5 A D F K O, .k5 A D F O R,
  .k5 A D G J M, .k5 A D G K O, .k5 A D G M Q, .k5 A D I J M, .k5 A D I K M, .k5 A D J K M, .k5 A D J M Q, .k5 A E F G J,
  .k5 A E F G M, .k5 A E F I J, .k5 A E F I K, .k5 A E F J K, .k5 A E F J M, .k5 A E F M Q, .k5 A E G I J, .k5 A E G J M
]
private def sp21 : List (OrigSpec) := [
  .k5 A E G M Q, .k5 A E I J M, .k5 A E I J O, .k5 A E I K M, .k5 A E I K O, .k5 A E I L M, .k5 A E I L O, .k5 A E J M Q,
  .k5 A E J M R, .k5 A E M O R, .k5 A F G I J, .k5 A F G J M, .k5 A F G K M, .k5 A F I K M, .k5 A F I K O, .k5 A F I L M,
  .k5 A F I L O, .k5 A F J K O, .k5 A F M O Q, .k5 A F M O R, .k5 A G I J M, .k5 A G I K O, .k5 A G I L O, .k5 A G J K O,
  .k5 A J M O R, .k5 B D F G J, .k5 B D F G M, .k5 B D F I J, .k5 B D F I K, .k5 B D F I M, .k5 B D F I O, .k5 B D F J M
]
private def sp22 : List (OrigSpec) := [
  .k5 B D F K M, .k5 B D F K O, .k5 B D F L M, .k5 B D G I J, .k5 B D G J M, .k5 B D G K M, .k5 B D G K O, .k5 B D G L M,
  .k5 B D G O R, .k5 B D I J M, .k5 B D I K O, .k5 B D I L M, .k5 B D I L O, .k5 B D J K M, .k5 B D J K O, .k5 B D J L M,
  .k5 B D J O R, .k5 B D K O Q, .k5 B D M O R, .k5 B E F G J, .k5 B E F G M, .k5 B E F G O, .k5 B E F I J, .k5 B E F I K,
  .k5 B E F J M, .k5 B E F M Q, .k5 B E G I J, .k5 B E G O R, .k5 B E I J M, .k5 B E I K M, .k5 B E I K O, .k5 B E I K Q
]
private def sp23 : List (OrigSpec) := [
  .k5 B E I L M, .k5 B E I L O, .k5 B E J K M, .k5 B E J K O, .k5 B E J L M, .k5 B E J L O, .k5 B E K O Q, .k5 B E M O R,
  .k5 B F G I J, .k5 B F G J M, .k5 B F G O R, .k5 B F I J L, .k5 B F I J M, .k5 B F I J O, .k5 B F I K M, .k5 B F I K O,
  .k5 B F I L M, .k5 B F I L O, .k5 B F I M Q, .k5 B F J K M, .k5 B F J K O, .k5 B F J M T, .k5 B G I J M, .k5 B G J K M,
  .k5 B G J K O, .k5 B I L O S, .k5 B J M O R, .k5 D E F G J, .k5 D E F G K, .k5 D E F G L, .k5 D E F G M, .k5 D E F G O
]
private def sp24 : List (OrigSpec) := [
  .k5 D E F I J, .k5 D E F I K, .k5 D E F I L, .k5 D E F I M, .k5 D E F J K, .k5 D E F J M, .k5 D E F J O, .k5 D E F K M,
  .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F M Q, .k5 D E F M R, .k5 D E F O Q, .k5 D E F O R,
  .k5 D E G I J, .k5 D E G I K, .k5 D E G J K, .k5 D E G J L, .k5 D E G J M, .k5 D E G K M, .k5 D E G L M, .k5 D E G M Q,
  .k5 D E G M R, .k5 D E G O R, .k5 D E I J M, .k5 D E I J O, .k5 D E I K L, .k5 D E I K M, .k5 D E I K O, .k5 D E I K Q
]
private def sp25 : List (OrigSpec) := [
  .k5 D E I K R, .k5 D E I L M, .k5 D E I L O, .k5 D E I M Q, .k5 D E I O Q, .k5 D E J K M, .k5 D E J K O, .k5 D E J K Q,
  .k5 D E J L M, .k5 D E J L O, .k5 D E J M Q, .k5 D E J M R, .k5 D E J O R, .k5 D E K O Q, .k5 D E M O R, .k5 D F G I J,
  .k5 D F G J M, .k5 D F G K M, .k5 D F G K O, .k5 D F G K Q, .k5 D F G L M, .k5 D F G L O, .k5 D F G L Q, .k5 D F G M O,
  .k5 D F G O Q, .k5 D F G O R, .k5 D F G O S, .k5 D F G Q R, .k5 D F I J M, .k5 D F I J O, .k5 D F I J Q, .k5 D F I K M
]
private def sp26 : List (OrigSpec) := [
  .k5 D F I K O, .k5 D F I K Q, .k5 D F I L M, .k5 D F I L O, .k5 D F I M Q, .k5 D F I O Q, .k5 D F J K M, .k5 D F J K O,
  .k5 D F J L M, .k5 D F J L O, .k5 D F J M Q, .k5 D F J M R, .k5 D F J O R, .k5 D F K L M, .k5 D F K O Q, .k5 D F K Q R,
  .k5 D F M O Q, .k5 D F M O R, .k5 D F O Q R, .k5 D G I J M, .k5 D G I K M, .k5 D G I K O, .k5 D G I L M, .k5 D G I L O,
  .k5 D G I L Q, .k5 D G I Q R, .k5 D G J K M, .k5 D G J K O, .k5 D G J K Q, .k5 D G J L M, .k5 D G J L O, .k5 D G J M Q
]
private def sp27 : List (OrigSpec) := [
  .k5 D G J M R, .k5 D G J O R, .k5 D G K L M, .k5 D G K O Q, .k5 D G K Q R, .k5 D G K R T, .k5 D G M O Q, .k5 D G M O R,
  .k5 D G O Q R, .k5 D G O R T, .k5 D I K L M, .k5 D I K O Q, .k5 D I K Q R, .k5 D I L O R, .k5 D I L Q R, .k5 D I M O R,
  .k5 D J K O Q, .k5 D J K O S, .k5 D J K Q R, .k5 D J M O R, .k5 D J M R T, .k5 D J O Q R, .k5 D J O R T, .k5 D M O R T,
  .k5 E F G I J, .k5 E F G J K, .k5 E F G J M, .k5 E F G K M, .k5 E F G L M, .k5 E F G O R, .k5 E F I J M, .k5 E F I J Q
]
private def sp28 : List (OrigSpec) := [
  .k5 E F I K M, .k5 E F I K O, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I L Q, .k5 E F J K M, .k5 E F J K O,
  .k5 E F J O R, .k5 E F K L M, .k5 E F K O Q, .k5 E F L Q S, .k5 E F M O Q, .k5 E F M O R, .k5 E F M Q R, .k5 E F O R T,
  .k5 E G I J M, .k5 E G I J Q, .k5 E G I K M, .k5 E G I K O, .k5 E G I K Q, .k5 E G I L M, .k5 E G I L O, .k5 E G J K M,
  .k5 E G J K O, .k5 E G J M O, .k5 E G J M Q, .k5 E G J M R, .k5 E G J M T, .k5 E G K O Q, .k5 E G K Q R, .k5 E G M O R
]
private def sp29 : List (OrigSpec) := [
  .k5 E G O Q R, .k5 E I K L M, .k5 E I K M Q, .k5 E I K O Q, .k5 E I K O T, .k5 E I K Q R, .k5 E I L O Q, .k5 E I L O R,
  .k5 E I L Q T, .k5 E I M O R, .k5 E I O R T, .k5 E J K O Q, .k5 E J K Q R, .k5 E J L O R, .k5 E J L S T, .k5 E J M O Q,
  .k5 E J M O R, .k5 E J M R T, .k5 E J O R T, .k5 E K L O Q, .k5 E K L O R, .k5 E K L Q R, .k5 E K L S T, .k5 E M O Q R,
  .k5 E M O R T, .k5 E M R S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I K M, .k5 F G I K O, .k5 F G I L M, .k5 F G I L O
]
private def sp30 : List (OrigSpec) := [
  .k5 F G I L Q, .k5 F G I M Q, .k5 F G J K M, .k5 F G J K O, .k5 F G J L M, .k5 F G J L O, .k5 F G K L M, .k5 F G K O Q,
  .k5 F G K Q R, .k5 F G M O Q, .k5 F G M O R, .k5 F G O Q R, .k5 F G O R T, .k5 F G R S T, .k5 F I K L M, .k5 F I K O Q,
  .k5 F I K O S, .k5 F I K O T, .k5 F I K Q R, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R,
  .k5 F I L Q T, .k5 F I M O Q, .k5 F I M O R, .k5 F I O Q R, .k5 F J K O Q, .k5 F J K O S, .k5 F J K O T, .k5 F J K Q R
]
private def sp31 : List (OrigSpec) := [
  .k5 F J K Q T, .k5 F J K S T, .k5 F J L Q R, .k5 F J M O Q, .k5 F J M O R, .k5 F J M R T, .k5 F J O Q R, .k5 F J O R T,
  .k5 F J Q R T, .k5 F J R S T, .k5 F K L Q R, .k5 F K L S T, .k5 F K M O R, .k5 F K Q S T, .k5 F L Q S T, .k5 F M O Q R,
  .k5 F M O Q S, .k5 F M O R T, .k5 F M Q R T, .k5 F M R S T, .k5 G I J M O, .k5 G I J M Q, .k5 G I J M R, .k5 G I J O Q,
  .k5 G I K L M, .k5 G I K O Q, .k5 G I K Q R, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L Q R, .k5 G I L Q T
]
private def sp32 : List (OrigSpec) := [
  .k5 G I M O R, .k5 G I M Q R, .k5 G I M R T, .k5 G I O Q R, .k5 G I O R T, .k5 G J K O Q, .k5 G J K O S, .k5 G J K Q R,
  .k5 G J K Q S, .k5 G J K S T, .k5 G J L Q R, .k5 G J L Q T, .k5 G J M O Q, .k5 G J M O R, .k5 G J M Q R, .k5 G J M Q T,
  .k5 G J M R T, .k5 G J O Q R, .k5 G J O R T, .k5 G J R S T, .k5 G K L Q R, .k5 G K L S T, .k5 G L M O R, .k5 G L Q S T,
  .k5 G M O Q R, .k5 G M O Q S, .k5 G M O Q T, .k5 G M O R T, .k5 G M O S T, .k5 G M Q R T, .k5 G M R S T, .k5 G O Q S T
]
private def sp33 : List (OrigSpec) := [
  .k5 I K L S T, .k5 I K O Q R, .k5 I L O R T, .k5 I L Q S T, .k5 I M O Q R, .k5 I M O R T, .k5 J K O Q T, .k5 J K Q R T,
  .k5 J K Q S T, .k5 J K R S T, .k5 J L Q R T, .k5 J M O Q R, .k5 J M O Q S, .k5 J M O R T, .k5 J M Q R T, .k5 J M R S T,
  .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M Q R, .k5 K L Q R T, .k5 K L Q S T, .k5 K M O Q R, .k5 K M O Q S,
  .k5 L M O Q R, .k5 M O Q R T, .k5 M O Q S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F L, .k6 A B D E F Q, .k6 A B D E F S
]
private def sp34 : List (OrigSpec) := [
  .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I K, .k6 A B D E I L, .k6 A B D E I Q,
  .k6 A B D E I S, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E J M, .k6 A B D E J T, .k6 A B D E K L, .k6 A B D E K S, .k6 A B D E L Q,
  .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E S T, .k6 A B D F G I, .k6 A B D F G T, .k6 A B D F I L,
  .k6 A B D F I Q, .k6 A B D F I S, .k6 A B D F I T, .k6 A B D F J L, .k6 A B D F K L, .k6 A B D F L S, .k6 A B D G K L, .k6 A B D I K L
]
private def sp35 : List (OrigSpec) := [
  .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D I S T, .k6 A B D J K L, .k6 A B D K L T, .k6 A B E F G S, .k6 A B E F G T, .k6 A B E F I S,
  .k6 A B E F I T, .k6 A B E F L S, .k6 A B E F Q S, .k6 A B E F Q T, .k6 A B E F S T, .k6 A B E G Q S, .k6 A B E G Q T, .k6 A B E G S T,
  .k6 A B E I K S, .k6 A B E I L Q, .k6 A B E I L S, .k6 A B E I Q S, .k6 A B E I Q T, .k6 A B E I S T, .k6 A B E J K L, .k6 A B E K L S,
  .k6 A B E L Q S, .k6 A B E L S T, .k6 A B E Q S T, .k6 A B F G L S, .k6 A B F I L Q, .k6 A B F I L S, .k6 A B F I S T, .k6 A B F L Q S
]
private def sp36 : List (OrigSpec) := [
  .k6 A B F L S T, .k6 A B G I K L, .k6 A B G I L Q, .k6 A B G I L S, .k6 A B G I S T, .k6 A B G L Q S, .k6 A B G L S T, .k6 A B I J K L,
  .k6 A B I K L Q, .k6 A B I K L S, .k6 A B I K L T, .k6 A B I L Q S, .k6 A B I L R S, .k6 A B I L S T, .k6 A B I Q S T, .k6 A B L O R S,
  .k6 A B L Q R S, .k6 A B L Q S T, .k6 A D E F G I, .k6 A D E F G S, .k6 A D E F G T, .k6 A D E F I L, .k6 A D E F I S, .k6 A D E F I T,
  .k6 A D E F J K, .k6 A D E F L Q, .k6 A D E F L S, .k6 A D E F Q S, .k6 A D E F Q T, .k6 A D E F S T, .k6 A D E G I S, .k6 A D E G K L
]
private def sp37 : List (OrigSpec) := [
  .k6 A D E G L S, .k6 A D E G L T, .k6 A D E G M T, .k6 A D E G Q T, .k6 A D E G S T, .k6 A D E I L S, .k6 A D E I Q S, .k6 A D E I S T,
  .k6 A D E J L Q, .k6 A D E J L S, .k6 A D E K L S, .k6 A D F G I Q, .k6 A D F G I S, .k6 A D F G I T, .k6 A D F G L S, .k6 A D F G Q S,
  .k6 A D F G Q T, .k6 A D F G S T, .k6 A D F I K L, .k6 A D F I L S, .k6 A D F I S T, .k6 A D F J K L, .k6 A D F J L T, .k6 A D F K L Q,
  .k6 A D G I L S, .k6 A D G K L S, .k6 A D I L Q S, .k6 A D I L S T, .k6 A D J K L S, .k6 A E F I L Q, .k6 A E F I L S, .k6 A E F J K L
]
private def sp38 : List (OrigSpec) := [
  .k6 A E F K L Q, .k6 A E F K L S, .k6 A E F K Q S, .k6 A E F K Q T, .k6 A E F L Q S, .k6 A E F L S T, .k6 A E F Q S T, .k6 A E G I L Q,
  .k6 A E G I L S, .k6 A E G I Q S, .k6 A E G I Q T, .k6 A E G I S T, .k6 A E G K L S, .k6 A E G K L T, .k6 A E G L Q S, .k6 A E G L S T,
  .k6 A E I J K L, .k6 A E I K L Q, .k6 A E I K L S, .k6 A E I K L T, .k6 A E I K Q S, .k6 A E I L Q S, .k6 A E I L S T, .k6 A E I Q S T,
  .k6 A E J K L S, .k6 A E J K Q S, .k6 A E L O R S, .k6 A E L Q R S, .k6 A F G I L S, .k6 A F G I S T, .k6 A F G J K L, .k6 A F G K L T
]
private def sp39 : List (OrigSpec) := [
  .k6 A F I J K L, .k6 A F I K L S, .k6 A F I K L T, .k6 A F I K Q S, .k6 A F I L Q S, .k6 A F I L S T, .k6 A F K O R S, .k6 A F L O R S,
  .k6 A F L Q R S, .k6 A G I K M O, .k6 A G I L Q S, .k6 A G I L S T, .k6 A G I O R S, .k6 A G I Q S T, .k6 A G J K L S, .k6 A I J K L Q,
  .k6 A I J K L S, .k6 A I J K L T, .k6 A I J K Q S, .k6 A I J L Q S, .k6 A I J L S T, .k6 A I J M O Q, .k6 A I J O Q S, .k6 A I J O R S,
  .k6 A I K O R S, .k6 A I K Q R S, .k6 A I L Q R S, .k6 A I L Q S T, .k6 A L O Q R S, .k6 B D E F G I, .k6 B D E F G Q, .k6 B D E F G S
]
private def sp40 : List (OrigSpec) := [
  .k6 B D E F G T, .k6 B D E F I L, .k6 B D E F I Q, .k6 B D E F I R, .k6 B D E F I S, .k6 B D E F I T, .k6 B D E F J L, .k6 B D E F J R,
  .k6 B D E F K L, .k6 B D E F K S, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T, .k6 B D E F M O, .k6 B D E F Q S, .k6 B D E F Q T,
  .k6 B D E F S T, .k6 B D E G I Q, .k6 B D E G I S, .k6 B D E G I T, .k6 B D E G J L, .k6 B D E G K L, .k6 B D E G L S, .k6 B D E G Q S,
  .k6 B D E G Q T, .k6 B D E G S T, .k6 B D E I K L, .k6 B D E I K Q, .k6 B D E I K S, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I M S
]
private def sp41 : List (OrigSpec) := [
  .k6 B D E I O S, .k6 B D E I Q S, .k6 B D E I Q T, .k6 B D E I S T, .k6 B D E J K L, .k6 B D E J L Q, .k6 B D E J L S, .k6 B D E J L T,
  .k6 B D E J Q S, .k6 B D E K L Q, .k6 B D E K L S, .k6 B D E K L T, .k6 B D E L O R, .k6 B D E L Q S, .k6 B D E L S T, .k6 B D E M O Q,
  .k6 B D E Q S T, .k6 B D F G I L, .k6 B D F G I Q, .k6 B D F G I S, .k6 B D F G I T, .k6 B D F G J Q, .k6 B D F G J R, .k6 B D F G K L,
  .k6 B D F G L S, .k6 B D F G Q S, .k6 B D F G S T, .k6 B D F I K L, .k6 B D F I K S, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I M S
]
private def sp42 : List (OrigSpec) := [
  .k6 B D F I Q S, .k6 B D F I Q T, .k6 B D F I S T, .k6 B D F J K L, .k6 B D F J L Q, .k6 B D F J L S, .k6 B D F J L T, .k6 B D F J Q S,
  .k6 B D F K L Q, .k6 B D F K L S, .k6 B D F K L T, .k6 B D F K Q S, .k6 B D F K Q T, .k6 B D F L O R, .k6 B D F L Q S, .k6 B D F L S T,
  .k6 B D F Q S T, .k6 B D G I K L, .k6 B D G I L Q, .k6 B D G I L S, .k6 B D G I Q S, .k6 B D G I Q T, .k6 B D G I S T, .k6 B D G J K L,
  .k6 B D G J L Q, .k6 B D G J L T, .k6 B D G K L S, .k6 B D G K L T, .k6 B D G Q R S, .k6 B D G Q S T, .k6 B D I J K L, .k6 B D I K L Q
]
private def sp43 : List (OrigSpec) := [
  .k6 B D I K L S, .k6 B D I K L T, .k6 B D I K Q S, .k6 B D I L Q S, .k6 B D I L Q T, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I M O Q,
  .k6 B D I O R S, .k6 B D I Q S T, .k6 B D J K L Q, .k6 B D J K L S, .k6 B D J K L T, .k6 B D J K Q S, .k6 B D L Q R S, .k6 B E F G I T,
  .k6 B E F G J L, .k6 B E F G L Q, .k6 B E F I K L, .k6 B E F I L Q, .k6 B E F I L S, .k6 B E F K L T, .k6 B E F L Q S, .k6 B E F L S T,
  .k6 B E G I L Q, .k6 B E G I L S, .k6 B E G I Q S, .k6 B E G I S T, .k6 B E G J K L, .k6 B E G J R S, .k6 B E I J K L, .k6 B E I K L Q
]
private def sp44 : List (OrigSpec) := [
  .k6 B E I K L S, .k6 B E I K L T, .k6 B E I K O R, .k6 B E I K Q S, .k6 B E I L Q S, .k6 B E I L Q T, .k6 B E I L S T, .k6 B E I O R S,
  .k6 B E I Q S T, .k6 B E J K L Q, .k6 B E J K L S, .k6 B E J K L T, .k6 B E J K Q S, .k6 B E K O R S, .k6 B E L O R S, .k6 B E L Q R S,
  .k6 B E L Q S T, .k6 B F G I L S, .k6 B F G I Q S, .k6 B F G I Q T, .k6 B F G I S T, .k6 B F G J K L, .k6 B F G Q S T, .k6 B F I J K L,
  .k6 B F I K L Q, .k6 B F I K L S, .k6 B F I K L T, .k6 B F I K Q S, .k6 B F I L Q S, .k6 B F I L S T, .k6 B F I O R S, .k6 B F I Q S T
]
private def sp45 : List (OrigSpec) := [
  .k6 B F J K L Q, .k6 B F J K L S, .k6 B F J K L T, .k6 B F J K Q S, .k6 B F L O R S, .k6 B F L Q R S, .k6 B F L Q S T, .k6 B G I K L Q,
  .k6 B G I K L S, .k6 B G I K L T, .k6 B G I K Q S, .k6 B G I L Q S, .k6 B G I L Q T, .k6 B G I L S T, .k6 B G I M O Q, .k6 B G I O Q S,
  .k6 B G I O R S, .k6 B G I Q R S, .k6 B G I Q S T, .k6 B G J K L Q, .k6 B G J K L S, .k6 B G J K Q S, .k6 B G K O R S, .k6 B I J K L Q,
  .k6 B I J K L S, .k6 B I J K L T, .k6 B I J K M R, .k6 B I J K Q S, .k6 B I J L M S, .k6 B I J L Q S, .k6 B I J L S T, .k6 B I J M O Q
]
private def sp46 : List (OrigSpec) := [
  .k6 B I J O Q S, .k6 B I J O R S, .k6 B I J Q S T, .k6 B I K M O Q, .k6 B I K O R S, .k6 B I K Q R S, .k6 B I K Q S T, .k6 B I L Q R S,
  .k6 B I L Q S T, .k6 B I O Q R S, .k6 B J K L Q S, .k6 B K O Q R S, .k6 B K O R S T, .k6 D E F J K L, .k6 D E F L Q S, .k6 D E I L Q S,
  .k6 D E J K L Q, .k6 D E J K L S, .k6 D E J K L T, .k6 D F G I K S, .k6 D F G I L Q, .k6 D F G I L S, .k6 D F G I Q S, .k6 D F G I S T,
  .k6 D F G J K L, .k6 D F G K L S, .k6 D F G K L T, .k6 D F I J K L, .k6 D F I L Q S, .k6 D F I L S T, .k6 D F J K L S, .k6 D F J K L T
]
private def sp47 : List (OrigSpec) := [
  .k6 D F J K Q S, .k6 D G I K Q S, .k6 D G J K L Q, .k6 D G J K L S, .k6 D G J K L T, .k6 D G J K Q S, .k6 D G J Q R S, .k6 D I J K L Q,
  .k6 D I J K L S, .k6 D I J K L T, .k6 D I J K Q S, .k6 D I J M O Q, .k6 D I J O R S, .k6 D I K O R S, .k6 D I L Q S T, .k6 D J K L R S,
  .k6 D K O R S T, .k6 E F G I K L, .k6 E F G I L S, .k6 E F G I Q S, .k6 E F G I Q T, .k6 E F G I S T, .k6 E F G J K L, .k6 E F G J L T,
  .k6 E F G K L Q, .k6 E F G K L S, .k6 E F G K L T, .k6 E F G K Q S, .k6 E F G M O Q, .k6 E F I J K L, .k6 E F I K L Q, .k6 E F I K L S
]
private def sp48 : List (OrigSpec) := [
  .k6 E F I K L T, .k6 E F I K Q S, .k6 E F I L Q S, .k6 E F I L Q T, .k6 E F I L R S, .k6 E F I L S T, .k6 E F I O Q S, .k6 E F I O R S,
  .k6 E F I Q S T, .k6 E F J K L Q, .k6 E F J K L S, .k6 E F J K L T, .k6 E F J K Q S, .k6 E F J L S T, .k6 E F K M O Q, .k6 E F K M R S,
  .k6 E F K O R S, .k6 E F K Q R S, .k6 E F L O R S, .k6 E F L Q R S, .k6 E F L Q S T, .k6 E F O Q S T, .k6 E G I K L S, .k6 E G I K L T,
  .k6 E G I K Q S, .k6 E G I L Q R, .k6 E G I L Q S, .k6 E G I L S T, .k6 E G I O Q S, .k6 E G I O R S, .k6 E G I Q S T, .k6 E G J K L Q
]
private def sp49 : List (OrigSpec) := [
  .k6 E G J K L S, .k6 E G J K L T, .k6 E G J K Q S, .k6 E G J O Q S, .k6 E G K O R S, .k6 E G L O R S, .k6 E G L Q R S, .k6 E I J K L Q,
  .k6 E I J K L S, .k6 E I J K L T, .k6 E I J K M R, .k6 E I J K Q S, .k6 E I J L Q S, .k6 E I J L S T, .k6 E I J M O Q, .k6 E I J O R S,
  .k6 E I K L Q T, .k6 E I K L R S, .k6 E I K M R S, .k6 E I K O R S, .k6 E I K Q R S, .k6 E I K Q S T, .k6 E I L Q R S, .k6 E I L Q S T,
  .k6 E J K L R S, .k6 E J K L S T, .k6 E K L R S T, .k6 E K O Q R S, .k6 E K O R S T, .k6 E K Q R S T, .k6 E L O Q R S, .k6 E L Q R S T
]
private def sp50 : List (OrigSpec) := [
  .k6 F G I K L Q, .k6 F G I K L S, .k6 F G I K L T, .k6 F G I K Q S, .k6 F G I K R S, .k6 F G I K S T, .k6 F G I L Q S, .k6 F G I L Q T,
  .k6 F G I L R S, .k6 F G I L S T, .k6 F G I M O Q, .k6 F G I O R S, .k6 F G I Q S T, .k6 F G J K L Q, .k6 F G J K L S, .k6 F G J K L T,
  .k6 F G J K Q S, .k6 F G J M O Q, .k6 F G K L Q T, .k6 F G K M R S, .k6 F G K O R S, .k6 F G K Q S T, .k6 F G L M O Q, .k6 F G L M R S,
  .k6 F G L Q R S, .k6 F I J K L Q, .k6 F I J K L R, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K Q S, .k6 F I J K R S, .k6 F I J L Q S
]
private def sp51 : List (OrigSpec) := [
  .k6 F I J L S T, .k6 F I J M O Q, .k6 F I J O Q S, .k6 F I J O R S, .k6 F I K M O Q, .k6 F I K M R S, .k6 F I K O Q S, .k6 F I K O R S,
  .k6 F I K Q R S, .k6 F I L Q R S, .k6 F I L Q S T, .k6 F J K L R S, .k6 F J K L S T, .k6 F J K Q R S, .k6 F K O Q R S, .k6 F K O R S T,
  .k6 F L Q R S T, .k6 G I K O R S, .k6 G I K Q R S, .k6 G I K Q S T, .k6 G I L Q R S, .k6 G I L Q R T, .k6 G I L Q S T, .k6 G I O Q R S,
  .k6 G J K L R S, .k6 G J K L S T, .k6 G K O Q R S, .k6 G K O R S T, .k6 G K Q R S T, .k6 G L O Q R S, .k6 G L Q R S T, .k6 I J K L Q S
]
private def sp52 : List (OrigSpec) := [
  .k6 I J K L Q T, .k6 I J K L R S, .k6 I J K L S T, .k6 I J K M R S, .k6 I J K Q R S, .k6 I J K Q S T, .k6 I J K R S T, .k6 I J L Q R S,
  .k6 I J L Q S T, .k6 I J M O Q S, .k6 I J M Q R S, .k6 I J O Q R S, .k6 I J O R S T, .k6 I K O Q R S, .k6 I K O Q S T, .k6 I K O R S T,
  .k6 I K Q R S T, .k6 I L Q R S T, .k6 J M O Q R S, .k6 K O Q R S T, .k6 L O Q R S T, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D,
  .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G, .j44 A I B F D E, .j44 A I E F B D
]
private def sp53 : List (OrigSpec) := [
  .j44 A I E F D G, .j35 A I B B D E, .j35 A I B D E F, .j35 A I B D E G, .j35 A I B E F G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E B F G,
  .j35 A I E D F G, .j35 A I F B D E, .j35 A I F D E G, .j35 A I G B D E, .j35 A I G B D F, .j44 A J B E D F, .j44 A J B F D E, .j44 A J B G D E,
  .j44 A J B I D E, .j44 A J B I D F, .j44 A J D I B F, .j44 A J E F B D, .j44 A J E G B D, .j44 A J E I B D, .j44 A J E I D F, .j44 A J E I F G,
  .j44 A J F I D E, .j44 A J F I D G, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I B E F, .j35 A J I D E F, .j35 A J I D E G
]
private def sp54 : List (OrigSpec) := [
  .j35 A J I D F G, .j35 A J I E F G, .j44 A K B I D E, .j44 A K E F B D, .j44 A K E I B D, .j35 A K I D E G, .j44 A L D E J K, .j44 A L E F B I,
  .j35 A L B D E K, .j35 A L B I J K, .j35 A L E D F K, .j35 A L E I J K, .j35 A L F D E K, .j35 A L F E J K, .j35 A L I B D E, .j35 A L I D F G,
  .j35 A L I E G K, .j44 A M B I D E, .j44 A M E I B D, .j44 A M I J B D, .j44 A M I J D E, .j44 A M I L B D, .j44 A M I L G J, .j44 A O I K E F,
  .j35 A O L I J M, .j44 B G E F D E, .j44 B I E F D E, .j44 B I E F D G, .j35 B I D D E F, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F
]
private def sp55 : List (OrigSpec) := [
  .j44 B J D I F G, .j44 B J E F D G, .j44 B J E G D F, .j44 B J E I D F, .j44 B J E I D G, .j44 B J E I F G, .j44 B J F G D E, .j44 B J F I D E,
  .j44 B J F I D G, .j44 B J G I D E, .j44 B J G I D F, .j35 B J F D E G, .j35 B J G D E F, .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G,
  .j35 B J I E F G, .j44 B K E I D F, .j44 B K E I D G, .j44 B K E I D J, .j44 B K E I F J, .j44 B K E I I J, .j44 B K F I D E, .j44 B K F I D G,
  .j44 B K F I D J, .j44 B K F I E J, .j44 B K G I D E, .j44 B K G I D J, .j35 B K I D F G, .j44 B L D F J K, .j35 B L E D F J, .j35 B L E D F K
]
private def sp56 : List (OrigSpec) := [
  .j35 B L E D G J, .j35 B L E D G K, .j35 B L E D J K, .j35 B L E F I K, .j35 B L E F J K, .j35 B L E I J K, .j35 B L F D E K, .j35 B L F D G J,
  .j35 B L F D G K, .j35 B L F D I K, .j35 B L F D J K, .j35 B L F E G J, .j35 B L F E I K, .j35 B L F E J K, .j35 B L F I J K, .j35 B L G D E K,
  .j35 B L G D F K, .j35 B L I D E F, .j35 B L I D E G, .j35 B L I D E J, .j35 B L I D E K, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J,
  .j35 B L I D G K, .j35 B L I D I K, .j35 B L I D J K, .j35 B L I E F K, .j35 B L I E J K, .j35 B L I F G K, .j35 B L I F J K, .j35 B L I I J K
]
private def sp57 : List (OrigSpec) := [
  .j44 B M E I D F, .j44 B M E I D G, .j44 B M E J F G, .j44 B M E K D F, .j44 B M F I D E, .j44 B M F J D E, .j44 B M G J D F, .j44 B M I J D E,
  .j44 B M I J D F, .j44 B M I J D G, .j44 B M I J D I, .j44 B M I K D E, .j44 B M I K D F, .j44 B M I K D G, .j44 B M I L D E, .j44 B M I L D F,
  .j44 B M I L D G, .j44 B M J K D E, .j44 B M J K D F, .j44 B M K L D E, .j35 B M K D E F, .j44 B O E F D G, .j44 B O F J D G, .j44 B O I K D E,
  .j44 B O I K D G, .j44 B O I K D J, .j44 B O I K E F, .j44 B O I L D F, .j44 B O I L D G, .j44 B O I L G I, .j35 B O I D E F, .j35 B O L E I M
]
private def sp58 : List (OrigSpec) := [
  .j44 B Q E L D K, .j44 B Q E L D O, .j44 B Q E L M O, .j44 B Q F L J K, .j35 B Q I D F K, .j35 B Q I D G K, .j35 B Q I D G O, .j35 B Q L I J K,
  .j35 B Q L I M O, .j44 B S F I I L, .j44 D J E I F G, .j44 D J G I E F, .j44 D K E F G J, .j44 D K E I F G, .j44 D K E I F J, .j44 D K E I G J,
  .j44 D K E I I J, .j44 D K G I F J, .j44 D L E F I K, .j44 D L E F J K, .j44 D L E I G K, .j44 D L F G J K, .j35 D L E F G J, .j35 D L E F G K,
  .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L I E F I
]
private def sp59 : List (OrigSpec) := [
  .j35 D L I E J K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F J K, .j35 D L I G J K, .j35 D L I I J K, .j44 D M E G F J, .j44 D M E I G J,
  .j44 D M E K G J, .j44 D M I J E F, .j44 D M I J F G, .j44 D M I K F G, .j44 D M I K F J, .j44 D M I K G J, .j44 D M I L E F, .j44 D M I L E G,
  .j44 D M I L E J, .j44 D M I L F G, .j44 D M I L F J, .j44 D M I L G J, .j44 D M J K F G, .j44 D O E I G M, .j44 D O E I J M, .j44 D O E K F J,
  .j44 D O E K F M, .j44 D O E K G M, .j44 D O E K J M, .j44 D O E L G M, .j44 D O F I G M, .j44 D O F I J M, .j44 D O F J E G, .j44 D O F K G M
]
private def sp60 : List (OrigSpec) := [
  .j44 D O F K J M, .j44 D O F L G M, .j44 D O F L J M, .j44 D O G I E M, .j44 D O G I F M, .j44 D O G I J M, .j44 D O G J F M, .j44 D O I J E G,
  .j44 D O I J F M, .j44 D O I J G M, .j44 D O I K E G, .j44 D O I K F M, .j44 D O I K G M, .j44 D O I K J M, .j44 D O I K K M, .j44 D O I L F G,
  .j44 D O I L F J, .j44 D O I L F M, .j44 D O I L G M, .j44 D O I L J M, .j44 D O I L K M, .j44 D O J K F M, .j44 D O J K G M, .j35 D O I G J M,
  .j44 D Q E F J K, .j44 D Q E K J O, .j44 D Q E K M O, .j44 D Q E L G K, .j44 D Q E L G O, .j44 D Q E L I K, .j44 D Q E L J K, .j44 D Q E L M O
]
private def sp61 : List (OrigSpec) := [
  .j44 D Q E O F M, .j44 D Q F L J K, .j44 D Q I K G M, .j44 D Q I L E F, .j44 D Q I L F K, .j44 D Q I L G O, .j44 D Q I L J K, .j44 D Q I L M O,
  .j44 D Q J K F M, .j35 D Q E F I L, .j35 D Q E J K L, .j35 D Q G F M O, .j35 D Q L G I O, .j44 D R E G F M, .j44 D R F L K O, .j44 D R F O G M,
  .j44 D R G O F M, .j44 D R J K F M, .j44 D R J Q G J, .j44 D S F G E F, .j44 D S K Q O R, .j35 D S E F I L, .j35 D S E F J L, .j35 D S E F K L,
  .j35 D S E F L Q, .j35 D S E G K L, .j35 D S E G K Q, .j35 D S E I K Q, .j35 D S E I L Q, .j35 D S E J K L, .j35 D S E J K Q, .j35 D S E K O R
]
private def sp62 : List (OrigSpec) := [
  .j35 D S I F K R, .j44 E K F I G J, .j44 E K G I F J, .j44 E L F I J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K,
  .j35 E L G F J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F I K, .j35 E L I F J K, .j35 E L I G J K, .j44 E M G J I J, .j44 E M G J I L,
  .j44 E M I J F G, .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L F J, .j44 E M I L G J, .j44 E M J L F G, .j44 E O F I G M, .j44 E O F K G J,
  .j44 E O F K G M, .j44 E O F K J M, .j44 E O F L G M, .j44 E O F L I M, .j44 E O F L J M, .j44 E O G I F M, .j44 E O G I J M, .j44 E O G K F M
]
private def sp63 : List (OrigSpec) := [
  .j44 E O G K J M, .j44 E O G L K M, .j44 E O I J F G, .j44 E O I J F M, .j44 E O I J G M, .j44 E O I K F G, .j44 E O I K F M, .j44 E O I K G J,
  .j44 E O I K G M, .j44 E O I K J M, .j44 E O I K K M, .j44 E O I K L M, .j44 E O I L F G, .j44 E O I L F I, .j44 E O I L F J, .j44 E O I L F M,
  .j44 E O I L G M, .j44 E O I L J M, .j44 E O I L K M, .j44 E O I L L M, .j44 E O J K F G, .j44 E O J K F M, .j44 E O J K G M, .j44 E O J K K M,
  .j44 E O K L G M, .j35 E O L F I M, .j35 E O L F J M, .j35 E O L G I M, .j44 E Q F K M O, .j44 E Q F L G K, .j44 E Q F L G M, .j44 E Q F L G O
]
private def sp64 : List (OrigSpec) := [
  .j44 E Q F L I K, .j44 E Q F L J K, .j44 E Q F L K O, .j44 E Q F L M O, .j44 E Q G K M O, .j44 E Q G L F O, .j44 E Q G L I K, .j44 E Q G L J K,
  .j44 E Q G L K O, .j44 E Q G L M O, .j44 E Q I K F G, .j44 E Q I K G O, .j44 E Q I K M O, .j44 E Q I L F G, .j44 E Q I L F K, .j44 E Q I L F M,
  .j44 E Q I L F O, .j44 E Q I L G K, .j44 E Q I L G M, .j44 E Q I L G O, .j44 E Q I L J K, .j44 E Q I L J O, .j44 E Q I L M O, .j44 E Q J K M O,
  .j44 E Q J L F G, .j44 E Q J L G O, .j44 E Q J L M O, .j44 E Q K L M O, .j35 E Q F G I O, .j35 E Q F G M O, .j35 E Q F I K L, .j35 E Q F I M O
]
private def sp65 : List (OrigSpec) := [
  .j35 E Q F J K L, .j35 E Q F J M O, .j35 E Q F K M O, .j35 E Q G F I L, .j35 E Q G I K L, .j35 E Q G J K L, .j35 E Q G K M O, .j35 E Q I F G L,
  .j35 E Q I F G O, .j35 E Q I F I L, .j35 E Q I F K L, .j35 E Q I G K L, .j35 E Q I G M O, .j35 E Q I J K L, .j35 E Q J F G L, .j35 E Q K I M O,
  .j35 E Q L I J K, .j35 E Q L I M O, .j44 E R G Q K O, .j44 E R I L G K, .j44 E R I L K O, .j44 E R I L O Q, .j44 E R I Q F G, .j44 E R M O K M,
  .j44 E S F I I L, .j44 E S G I I L, .j44 E S I Q G R, .j44 E S K L I K, .j35 E S F G I L, .j35 E S F G K Q, .j35 E S F I K L, .j35 E S F I K Q
]
private def sp66 : List (OrigSpec) := [
  .j35 E S F I L Q, .j35 E S F I O R, .j35 E S F J K L, .j35 E S F J K Q, .j35 E S F J L Q, .j35 E S F K O R, .j35 E S F L Q R, .j35 E S G F G Q,
  .j35 E S G F I L, .j35 E S G F K Q, .j35 E S G I K Q, .j35 E S G I L Q, .j35 E S G J K L, .j35 E S G J K Q, .j35 E S G K O R, .j35 E S G L Q R,
  .j35 E S I F G L, .j35 E S I F G Q, .j35 E S I F I L, .j35 E S I F K L, .j35 E S I F K Q, .j35 E S I G I Q, .j35 E S I G J R, .j35 E S I G K L,
  .j35 E S I G K Q, .j35 E S I G O Q, .j35 E S I G O R, .j35 E S I J K L, .j35 E S I J K Q, .j35 E S I J L Q, .j35 E S I K O R, .j35 E S I L Q R
]
private def sp67 : List (OrigSpec) := [
  .j35 E S I M O Q, .j35 E S I O Q R, .j35 E S K J K L, .j35 E S Q F I L, .j35 E S Q I K L, .j44 E T K L L S, .j35 E T F I L S, .j35 E T F J K L,
  .j35 E T G I L S, .j35 E T G J K L, .j35 E T I J K L, .j35 E T I J L S, .j35 E T I L Q S, .j35 E T J I L S, .j35 E T L I L S, .j35 E T O I L S,
  .j35 E T Q I L S, .j35 E T Q J K L, .j35 E T S F I L, .j35 E T S F I S, .j35 E T S F L Q, .j35 E T S F L R, .j35 E T S I K R, .j35 E T S I L Q,
  .j35 E T S I L S, .j35 E T S J K L, .j35 E T S L Q R, .j44 F L G I J K, .j44 F L G J J K, .j44 F L I J G I, .j35 F L G I J K, .j35 F L I G J K
]
private def sp68 : List (OrigSpec) := [
  .j35 F L I I J K, .j44 F M I K G J, .j44 F M I L G J, .j44 F O G I J M, .j44 F O G L J M, .j44 F O I J G M, .j44 F O I K G M, .j44 F O I K J M,
  .j44 F O I K K M, .j44 F O I K L M, .j44 F O I L G M, .j44 F O I L J M, .j44 F O I L K M, .j44 F O I L L M, .j44 F O J K G I, .j44 F O J K G M,
  .j44 F O J K K M, .j44 F O J K L M, .j35 F O I G J M, .j35 F O K G J M, .j35 F O K I J M, .j35 F O L G J M, .j35 F O L I J M, .j44 F Q G K J O,
  .j44 F Q G L I K, .j44 F Q G L J O, .j44 F Q G L M O, .j44 F Q I K M O, .j44 F Q I L G J, .j44 F Q I L G M, .j44 F Q I L G O, .j44 F Q I L J K
]
private def sp69 : List (OrigSpec) := [
  .j44 F Q I L J M, .j44 F Q I L J O, .j44 F Q I L M O, .j44 F Q J K G M, .j44 F Q J K G O, .j44 F Q J K M O, .j44 F Q J L G K, .j44 F Q J L G M,
  .j44 F Q J L G O, .j44 F Q J L M O, .j44 F Q K L G O, .j44 F Q K L M O, .j44 F Q K O I M, .j44 F Q K O J M, .j35 F Q G I K L, .j35 F Q G J K L,
  .j35 F Q G J M O, .j35 F Q G K M O, .j35 F Q I G K L, .j35 F Q I J K L, .j35 F Q I J M O, .j35 F Q L G I K, .j35 F Q L G I L, .j35 F Q L I J K,
  .j35 F Q L I M O, .j44 F R I K M Q, .j44 F R I L M Q, .j44 F R J K G M, .j44 F R J K M Q, .j44 F R K L M Q, .j44 F R K Q I M, .j44 F R M O K M
]
private def sp70 : List (OrigSpec) := [
  .j35 F R I J K L, .j35 F R I J K M, .j44 F S G I I L, .j44 F S I Q M R, .j44 F S I Q O R, .j44 F S J L M R, .j44 F S J L O R, .j44 F S K L I L,
  .j44 F S K L M R, .j44 F S K L O Q, .j44 F S K Q M O, .j44 F S K Q M R, .j44 F S L Q I L, .j35 F S G I K L, .j35 F S G I K Q, .j35 F S G I L Q,
  .j35 F S G I O R, .j35 F S G J K L, .j35 F S G J K Q, .j35 F S G K O R, .j35 F S G L Q R, .j35 F S I G I L, .j35 F S I G K Q, .j35 F S I G K R,
  .j35 F S I J K L, .j35 F S I J K Q, .j35 F S I J L Q, .j35 F S I K O R, .j35 F S I K Q R, .j35 F S I L Q R, .j35 F S I M Q R, .j35 F S I O Q R
]
private def sp71 : List (OrigSpec) := [
  .j35 F S K G I L, .j35 F S L G I L, .j35 F S L I L Q, .j35 F S L J K L, .j35 F S L K O R, .j35 F S Q G I L, .j35 F S Q G K L, .j35 F S Q I K L,
  .j35 F S Q I L Q, .j35 F S Q J K L, .j35 F S Q K O R, .j44 F T G I I L, .j44 F T I S L R, .j44 F T I S L S, .j44 F T Q S I L, .j35 F T G I L S,
  .j35 F T G J K L, .j35 F T I G K L, .j35 F T I J K L, .j35 F T I J L S, .j35 F T I L Q R, .j35 F T I L Q S, .j35 F T L G K L, .j35 F T L I L S,
  .j35 F T Q I L S, .j35 F T Q I Q S, .j35 F T Q J K L, .j35 F T S G I L, .j35 F T S I K R, .j35 F T S I L Q, .j35 F T S I L S, .j35 F T S J K L
]
private def sp72 : List (OrigSpec) := [
  .j35 F T S L Q R, .j44 G O I K J M, .j44 G O I K K M, .j44 G O I K L M, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M, .j44 G O J K J M,
  .j44 G O J K K M, .j44 G O J K L M, .j44 G Q I K M O, .j44 G Q I L J K, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K M, .j44 G Q I L K O,
  .j44 G Q I L M O, .j44 G Q J K M O, .j44 G Q J L M O, .j44 G Q K L M O, .j35 G Q I J K L, .j35 G Q I J M O, .j44 G R I K M Q, .j44 G R I L J O,
  .j44 G R I L M Q, .j44 G R I L O Q, .j44 G R J K M Q, .j44 G R K L O Q, .j44 G R M O K M, .j44 G S I Q M R, .j44 G S I Q O R, .j44 G S J L M R
]
private def sp73 : List (OrigSpec) := [
  .j44 G S J L O R, .j44 G S J Q O R, .j44 G S K L I K, .j44 G S K L O Q, .j44 G S K L O R, .j44 G S K L Q R, .j44 G S K Q M R, .j44 G S K Q O R,
  .j44 G S L Q O R, .j35 G S I J K L, .j35 G S I J K Q, .j35 G S I J L Q, .j35 G S I K O R, .j35 G S I K Q R, .j35 G S I L Q R, .j35 G S I M Q R,
  .j35 G S I O Q R, .j35 G S L J K L, .j35 G S Q J K L, .j35 G S Q K M R, .j44 G T K L Q R, .j44 G T L S Q R, .j44 G T Q S J K, .j35 G T I J K L,
  .j35 G T I J L S, .j35 G T I L Q S, .j35 G T L J K L, .j35 G T M J K L, .j35 G T Q I L S, .j35 G T Q J K L, .j35 G T S I K R, .j35 G T S I L Q
]
private def sp74 : List (OrigSpec) := [
  .j35 G T S I L S, .j35 G T S J K L, .j35 G T S K O R, .j35 G T S L Q R, .j35 I O K J K L, .j35 I O K J L M, .j35 I O L J K L, .j35 I O L J L M,
  .j44 I Q K O J M, .j35 I Q K J K L, .j35 I Q K J M O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J M O, .j35 I Q L K M O, .j44 I R K Q J M,
  .j44 I R L O K M, .j44 I R L O K O, .j44 I R L Q J M, .j44 I R L Q K M, .j44 I R L Q K O, .j44 I R M O J M, .j44 I R M O K M, .j44 I R O Q J M,
  .j44 I R O Q K M, .j35 I R K J K L, .j35 I R Q J K M, .j44 I S K Q O R, .j44 I S L O O R, .j35 I S K J K L, .j35 I S K J K Q, .j35 I S M J K L
]
private def sp75 : List (OrigSpec) := [
  .j35 I S Q J K L, .j35 I S Q J K Q, .j35 I S Q J K R, .j35 I S Q J L M, .j35 I S Q J L R, .j35 I S Q J M R, .j35 I S Q J O R, .j35 I S Q K M R,
  .j35 I S Q K O R, .j44 I T K L L S, .j44 I T L Q J K, .j44 I T L Q J M, .j44 I T L Q Q S, .j44 I T L R O Q, .j44 I T O R J M, .j44 I T O R M Q,
  .j44 I T Q S J K, .j44 I T Q S L S, .j44 I T R S J K, .j35 I T L J K L, .j35 I T L K O R, .j35 I T L K Q R, .j35 I T O J K L, .j35 I T Q J K L,
  .j35 I T Q J L S, .j35 I T Q K O R, .j35 I T S J K L, .j35 I T S J K R, .j35 I T S J L Q, .j35 I T S J Q R, .j35 I T S K O R, .j35 I T S K Q R
]
private def sp76 : List (OrigSpec) := [
  .j35 I T S L Q R, .j44 J R M O K L, .j44 J R M O K M, .j44 J S L Q K L, .j44 J S L Q M R, .j35 J S L O Q R, .j44 J T Q S K L, .j44 K S L M O R,
  .j44 K S L M Q R, .j44 K S L Q M R, .j44 K S L Q O R, .j35 K S L M O Q, .j35 K S L M Q R, .j35 K S L O Q R, .j44 K T L O O R, .j44 K T L Q O R,
  .j44 K T L S M R, .j44 K T L S O R, .j44 K T L S Q R, .j44 K T Q S M R, .j44 K T Q S O R, .j44 K T R S O R, .j35 K T L M O Q, .j35 K T L O Q R,
  .j35 K T L O Q S, .j35 K T L O R S, .j35 K T Q O R S, .j44 L T Q S M O, .j44 L T Q S O R, .j35 L T Q O Q S, .j35 L T Q O R S, .j35 L T S M O Q
]
private def sp77 : List (OrigSpec) := [
  .j35 L T S O Q R, .j35 L T S O Q S, .j35 L T S O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28))))) (.node (.node (.node (.leaf sp29) (.leaf sp30)) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33)))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))))))) (.node (.node (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))))) (.node (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.node (.leaf sp51) (.leaf sp52)))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.node (.leaf sp56) (.leaf sp57)))))) (.node (.node (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62)))) (.node (.node (.leaf sp63) (.leaf sp64)) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67))))) (.node (.node (.node (.leaf sp68) (.leaf sp69)) (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72)))) (.node (.node (.leaf sp73) (.leaf sp74)) (.node (.leaf sp75) (.node (.leaf sp76) (.leaf sp77)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k I M E,k I M F,k L G I,k I F Q,k L M L,k E Q E,k E E R,k G E O]), ([P F G I,N A B D,P R S T,N J K Q,P M O Q,P G M O,P D F G,P G I T],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A S,k G F F,k B R J,k L M L,k G S G,k D I L,k B R I,k L D A,k G S T,k B S K,k E S T,k I M A]),
  ([N A B D,P G K L,P M O Q,P R S T,P E M O,P K Q S,P G M O,P D F G,P G I T],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k B R J,k D I I,k I F Q,k I L T,k L M L,k B R I,k D I G,k B F F,k G T L,k I L G,k B S R,k D I S,k L O F,k G J B,k E Q Q,k I D J,k I K E,k D M S,k E J Q,k F R R,k I K Q,k K B F]), ([P I K Q,P D G M,P E I T,P R S T,P K Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A T,k D I I,k I M A,k I L T,k L M L,k D E S,k D I G,k D E T,k G R I,k I F G,k I L G,k B S R,k E D S,k F B J,k J E R,k F G L,k G T F,k D I O]),
  ([N F G K,P B D F,P R S T,N G K Q,P J O Q],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k A A T,k E F E,k K M J,k B R J,k I L T,k L M L,k D E S,k B R I,k G Q L,k D E T,k I T T,k B S R,k E R E,k L F J,k G F F,k E Q O,k E Q Q,k I L Q,k G O L,k E G Q,k I T M]), ([P G I K,P F G K,P K L T,N K L S],[k A A D,k A A S,k D E L,k B S O,k I G G,k L E D,k D O M,k F S T]),
  ([P G K L,N G J M,N I K O,P K L T,P B D G,P G M O,P F G K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A T,k G I O,k F S T,k I A M,k L A B,k B R J,k G Q L,k I I Q,k B L J,k I I F,k F B R,k D O O,k B R I,k F B A,k D M B,k D B B,k I G T,k B S Q,k E I M,k E M J,k I Q L,k I T S,k F T D,k A D I,k E L A,k K L I,k F M J,k E A S]), ([N M O Q,P G M O,N D E K,P R S T,N J K Q,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k L O E,k B R J,k F F B,k L G I,k D I E,k I A A,k I F Q,k I L T,k L M L,k E T T,k F E F,k F E O,k B R I,k L G J,k D I D,k L L S,k D L G,k J K L,k G Q L,k I E L,k I I Q,k J K K,k B S Q,k J K M,k D G E,k D I R,k D I M,k D J B,k I L D,k G J Q,k A R S,k E K D,k E K G,k I K Q,k I M A,k L O J,k L O K,k L B B,k L O L,k B O D,k E J D,k L E F,k E I R,k E R F,k A K T,k I T F,k I T K,k I T T,k E D L,k G L B,k G M M,k E F L,k K B O,k E L A,k K L I,k J T G,k E J K,k E A S,k J F K,k I O D,k F L M]),
  ([P G M O,N A B D,P K Q S,P R S T,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A T,k B R J,k D I I,k I F Q,k I K O,k L M L,k B R I,k D I G,k J K L,k B Q I,k I L G,k D I R,k A Q O,k D A Q,k L O M,k A M F,k L D B,k L D E,k E E S,k L F J,k G I O,k L O G,k E E T,k E F B,k I G D,k I I G,k L B M,k E J F,k I M A]), ([N A B D,P K Q S,P R S T,N D E K],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A T,k L O E,k L O O,k B R J,k D I I,k I A A,k L M L,k D E S,k E J J,k F D K,k B R I,k D I G,k G T L,k I E L,k D E T,k I L G,k D I S,k A S E,k G J B,k A M F,k A R D,k E E S,k E J T,k K D J,k K J M,k L O I,k E J Q,k K B Q,k I F R,k A L M,k G L B,k K E T,k E D M,k J E B,k L G M,k D I O,k F B R,k J J J]),
  ([P K Q S,N D E K,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k L O E,k L O Q,k B R J,k D F O,k D I I,k D A L,k G R Q,k I F Q,k I L T,k L M L,k D E S,k F F D,k B R I,k I L I,k D I G,k G A B,k I E L,k I I Q,k D E T,k D B Q,k D B G,k I Q M,k A J J,k B S R,k E E G,k K J J,k K J M,k F G A,k F G L,k E B A,k E D O,k E D R,k I B A,k I L Q,k F S E,k I F G,k E F T,k I Q G,k E S D,k I O G,k D R T,k D S A,k I F R,k A R O,k J M L,k F J F,k E T I,k A G I,k J K J,k D S D,k D Q T,k J M M,k K L J,k F E O]), ([P A B D,N G I L,P R S T,N K Q S,P D G I,P E L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B R J,k D F Q,k D I I,k F A Q,k F I B,k I K O,k I L T,k L M L,k D E S,k F F D,k B R I,k D I G,k L M S,k L O D,k G A B,k I E L,k I I Q,k D E T,k B T J,k I L A,k I Q M,k B Q J,k B S R,k D B E,k L L M,k E E I,k K J J,k K J M,k F G A,k F G L,k E B A,k E D R,k E E B,k I B A,k I B G,k F S E,k I F J,k E F T,k I O I,k I Q G,k E S J,k I O G,k D R G,k D R R,k I F T,k J M O,k J M S,k E R K,k F B J,k B O E,k I G T,k B O D,k D Q L,k G S M]),
  ([P E I K,N E F G,P F L T,P R S T,N G I L,P A D F,P E K L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B D B,k B R J,k D I I,k F A Q,k D F G,k L M L,k D E S,k B E A,k B R I,k D I G,k L M S,k L O D,k D F F,k G E O,k I E L,k I I Q,k D E T,k B D T,k B S M,k F S E,k G L B,k I F A,k L O R,k D B E,k I Q I,k D J M,k L L M,k B T G,k D F L,k E G I,k F K L,k I F J,k F A S,k I K A,k K B A,k A G R,k D S E,k D S I,k I G T,k I B G,k F B J,k K M T]), ([P E F I,P B D F,P R S T,P F K Q,N E I L,N E F G,P F I T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B R J,k D I I,k E E D,k E O J,k G B G,k I J T,k I L T,k L M L,k L M M,k D E S,k F F D,k B R I,k D I G,k A J R,k L M S,k E A O,k E B K,k D B A,k G G Q,k D E T,k B T J,k I B A,k G F S,k I L A,k F R E,k K B S,k D A T,k D L S,k D B E,k K L D,k L L M,k I M B,k F B R,k I L K,k K L J,k E T D,k D M Q,k F Q I,k I B O,k E G I]),
  ([P G K L,P F G K,N A B D,N G I L,P E K L,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B G Q,k B L Q,k L O E,k D I I,k F A Q,k D F G,k I A A,k I F Q,k I J T,k I L T,k L M L,k D E S,k F F D,k B G O,k D I G,k L M S,k L O D,k D F F,k G E O,k G S M,k I A M,k I I Q,k L A B,k L A I,k D E T,k B T J,k I I D,k D L G,k L O Q,k D I J,k A S E,k B K S,k B S R,k D B E,k L L M,k D F L,k G G M,k A M F,k D L R,k E G T,k E E S,k L O T,k D O E,k F S I,k L Q A,k E L A,k E L E,k F T D,k I J M,k I Q K,k K D I,k E E G,k F D K,k K D F,k L O M]), ([N E F I,P D G J,N E K O,N D E K,N A B D,N O Q R,P K L T,P J M O,N I L Q,N I K M],[k A A A,k A A B,k E L A,k B R J,k I I Q,k B R I,k E K S,k G M M,k L G R,k I T K,k F D K,k D I R,k J K L])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N M O Q,N I L Q,P L S T,N G Q R,P D F J,N E I J,N B I J,P F G J,N D E F,N A B D,N F I K,N I K O,N E K O,N D E K,N O Q R],[k A A S,k E T T,k F D K,k J K K,k K L I,k D I M,k E A S,k I T E,k I T T,k G L I,k E F O,k K B R]), ([P F G K,N A B D,P R S T,N G I L,P E K L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L O E,k L Q B,k B R J,k F A Q,k D A L,k I A A,k I F Q,k I L T,k L M L,k D E S,k F F D,k B O D,k B R I,k L M S,k L O D,k G A B,k G E O,k G Q L,k I E L,k D E T,k D B Q,k B O E,k E I S,k E R G,k I L A,k I L D,k D L G,k L O Q,k A S E,k B S R,k D B E,k B O M,k F D F,k L E G,k F B K,k A M F,k F B R,k I M B,k E E S,k L Q D,k I B A,k I B G,k K M T,k E G I,k E L I,k I Q S,k L Q E,k K D I,k L G R,k F S I,k D O B]),
  ([P M O Q,N A B D,P Q S T,P L Q S,N G L M,P D F G,P F G I,P E G I,P K L T,P G M O,P B D G,N G I L],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k L D A,k B R J,k D B A,k D E S,k I F J,k I L K,k D A T,k D E T,k K A A,k L D D,k D B E,k G I L,k E I M,k I E B,k L F J,k G D E,k G F F,k E D F,k D I L,k L B F,k J J I,k E T F]), ([N G I K,P E K L,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L O E,k D I I,k L G I,k D I E,k I F Q,k I J T,k I K O,k I L T,k L M L,k B T S,k D E S,k F F D,k D I G,k D I D,k L L S,k D Q G,k E I G,k E M E,k E Q R,k B F E,k G E O,k G Q L,k D G D,k D E T,k L B E,k D G E,k B F D,k L O R,k I F M,k B K S,k B Q J,k D B E,k F T O,k D D K,k L O S,k L M S,k L Q F,k I L A,k B G R,k E F B,k L L M,k E R M,k J K L,k D I R,k L Q G,k E T T,k J K K,k D I M,k G F F,k I T T,k L F J,k E R D]),
  ([P E K L,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q I,k B R J,k D I I,k L G I,k D I E,k I A A,k I F Q,k L M L,k D E S,k B L F,k B R I,k D I G,k D I D,k L L S,k G E O,k G T L,k D E T,k L F M,k L F O,k L F R,k B L R,k G O L,k I D J,k D G E,k D L G,k A S E,k D B E,k I T L,k E D A,k A M F,k E E G,k F O B,k F O D,k F O E,k E E S,k K J L,k E M T,k K E G,k F G F,k L L M,k D I S,k I K I,k G J I,k E J S,k I K S,k K B J,k K B L,k L O M]), ([P D F G,P B D F,P F G I,P K L T],[k A A A,k A A B,k A A L,k G F F,k G Q L,k L F J,k I T T,k E R E]),
  ([N M O Q,P K L T,N I K O,N O Q R,N I L Q,N F I L,N K L S,N G J M,N G K M,N E K L],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k E T T,k F D K,k F E F,k F E O,k B E I,k B R J,k G A B,k G Q L,k L G F,k D A L,k B S Q,k D B B,k B R I,k K A K,k D T G,k E E L,k A F I,k I Q M,k I T L,k G J Q,k G O L,k J M G,k J M I,k E Q Q,k D I M,k D I R,k L Q K,k E F A,k E F B,k I G T,k L O L,k E M J,k L E F,k I T S,k E F L,k D L A,k K M S,k I Q A,k E J K,k F L M,k J F K]), ([P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L O E,k L Q J,k B R J,k L G I,k D A L,k I K O,k I L T,k L M L,k D E S,k F F D,k B E I,k B R I,k E Q F,k G Q L,k I I Q,k D E T,k D B Q,k B B T,k E E L,k L M S,k L O D,k B Q J,k B E S,k I T J,k I T L,k I L A,k I L D,k E Q A,k G M R,k G O L,k E Q G,k L B B,k I M B,k L Q L,k K D I,k L G R,k E E S,k J E J]),
  ([N E K L,N I L Q,P M O Q,N B I J],[k A A A,k A A B,k A A E,k A A K,k A A T,k B E I,k L G O,k B F A,k B E J,k K D O,k B E K,k E E S,k E Q A,k J E J,k L G R]), ([N I J M,N I L Q,P M O Q,N E I J,N B I J],[k A A K,k A A S,k A A T,k E D M,k J E J,k G D S,k E E S,k K D I]),
  ([N A B D,P A B E,P K L T,P M O Q,N I L Q,N I K O],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A Q,k A A S,k A A T,k B R J,k G Q L,k G T L,k I E L,k I I Q,k D A L,k D E S,k F F D,k B R I,k D I S,k L Q Q,k D E T,k D B Q,k G J B,k L G R,k B S R,k D B E,k J L S,k E T F,k F B R,k B J R,k B K E,k J J Q,k B O M,k J J R,k L A A,k B J M,k D I L,k B O D,k D I O,k G G M,k G I O,k A Q A,k A Q M,k E I B,k E J J,k K O D,k L D A,k G F S,k G I E,k E F T,k E I F,k I B A,k I G D,k D S I,k E K K,k F J I]), ([P E I K,N I L Q,P M O Q,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B B Q,k B R J,k G Q L,k I E L,k I I Q,k D A L,k I F E,k D E S,k F F D,k K J J,k K J L,k K K L,k B R I,k L Q Q,k D E T,k D B Q,k G L B,k L G R,k D B E,k D J M,k E K E,k F B R,k L Q R,k A R R,k B O I,k B O M,k F G A,k F G F,k F I F,k I G T,k B O D,k E B A,k E D A,k J Q R,k E A O,k A S S,k D E Q,k I A M,k I B S,k I D O,k B G R,k L D A,k E R M]),
  ([N I L Q,P M O Q,P K L T],[k A A A,k A A B,k A A K,k A A Q,k A A S,k A A T,k L Q S,k G Q L,k D E S,k L Q O,k D E T,k G E O,k L G S,k B D G,k E D R,k B D F,k G D S,k A M G,k K D I,k E E S]), ([N I K O,N E F G,N B I J,P D E J,P K L Q,P D E M,P J M O,N F I K],[k A A B,k A A E,k A A K,k A A L,k K L J,k E R S,k D B B,k D B D,k J E G,k B S R,k G O A,k J E O,k E L I,k F L K,k I T R,k I Q A,k D K Q]),
  ([N E F G,P K L Q,N B I J,P D E J,P Q S T,P B F I,P B I Q,P D E M,P J M O,N F I K],[k A A B,k A A K,k A A L,k A A O,k A A Q,k L R A,k D B B,k L J K,k F L S,k G M T,k I Q A,k K Q E,k D K Q,k E L I,k I T R]), ([N E M O,P I L Q,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k B R J,k G Q L,k I I Q,k L K J,k B T S,k B F I,k D E S,k D O L,k D T J,k E E S,k E Q K,k F F D,k B R I,k D G D,k E Q L,k K F J,k J F E,k B T J,k I L B,k I L E,k A I I,k A M G,k B E T,k J E S,k D D K,k J F B,k A I G,k G E O,k A M I,k A J G,k G R J,k B D D,k B E I,k E Q G,k A I F,k A L T,k B E R,k G R M,k A F I,k I T J,k I T L,k E Q A,k L M Q,k G J M,k G M K,k G O J,k L R B,k J S D,k E R M,k J M I,k K A A,k A L A,k A E B,k I T S,k E M J,k L D F,k F R M,k G Q D,k E M D,k L J J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P Q S T,P I Q S,P B D G,P G O Q,P K L Q,P E F G,N E I Q,N A B D,N B I J,P D E J,N E G M,P J K Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k L Q M,k K E K,k I L G,k L G O,k I T L,k D E S,k G Q D,k D E T,k B M K,k L D F,k L B G,k E M K,k E R E,k I T S,k D L A,k E D G,k E D K,k I Q A,k K E O,k F L S,k E J D,k J G I,k J G G,k L E I,k L E J,k F A E,k E F L,k J Q A,k I T T,k D I M]), ([N Q S T,P K L Q,P D E J,P I L Q,P K L T,N G L M,P E F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A T,k D A Q,k F T T,k G Q J,k G T J,k I K T,k I L A,k L L I,k A F J,k I T L,k D A L,k D E S,k F D I,k D A O,k I Q M,k A L G,k F D J,k D G K,k G E K,k G J M,k D E T,k B T J,k G E G,k G D R,k D E Q,k K E S,k D B E,k E O R,k E F F,k L M Q,k F A B,k J M G,k J T T,k D I M,k I T T,k L Q K,k E R D,k E Q S,k G Q E,k L F D,k F L D,k G F L,k I O T,k K O T,k D K S,k E L I,k I T Q]),
  ([P K L Q,P G O Q,P E F G,P K L T,P D E J,P J K Q,P I L Q,N G L M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k L Q M,k D A O,k L R F,k B R J,k D B A,k F T T,k G Q J,k G S A,k G T J,k I E J,k L K J,k A F J,k I T L,k D A L,k D E S,k F D I,k G E G,k B R I,k L K D,k I Q M,k K A F,k A L G,k G J M,k D E T,k D B Q,k B B S,k G O J,k G E D,k D B E,k J S G,k E R M,k J M I,k K A A,k D I R,k L R E,k D A I,k L J K,k K F I,k E I G,k E R R,k G I G,k K F M,k L D F,k L D S,k E M J,k E R D,k E F L,k I T S,k I T T,k E D K,k D I M,k L D R,k J O R,k F A E]), ([P D E J,P E F G,P K L T,P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k L Q T,k B R J,k D B A,k G A B,k G S D,k G T L,k I E L,k L K M,k A F J,k I T L,k D A L,k D E S,k D G R,k F F D,k L R D,k D A T,k I Q M,k B E Q,k K A F,k A L G,k G J Q,k D E T,k B T J,k D B Q,k K D J,k G E J,k B D A,k E R O,k G E E,k D B E,k K A J,k I L F,k J S G,k K D M,k B E D,k E R M,k I L J,k G O S,k J M I,k B M B,k D I R,k L R G,k D E D,k D E F,k E Q G,k F D F,k L L M,k G O Q,k G E O,k G I O,k I L K,k E I I,k L B G,k D L F,k E J F,k D F T,k G I I,k K I K,k L E M,k E D G,k E M J,k I Q T]),
  ([P D E G,N A B D,P E F G,P K L T,N K L Q,P M O Q,N Q S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k D E D,k L Q T,k L R I,k F F G,k D B A,k D E S,k F F D,k D F T,k L R D,k A K R,k E E I,k D G F,k D E T,k B T J,k K D O,k E I O,k I F K,k G E O,k L F I,k L F J,k L G B,k G D J,k G D E,k G D L,k K E I,k E M G,k K G J,k K G R,k D L F,k I K F,k K Q B,k D D O,k E T M,k E S T,k G S T,k L A A,k D I L,k F M F,k G G M,k E B J,k E G T,k K G L]), ([N E G J,N A B D,P K L T,N D I L,P E F G,N G I L,N D E G],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k A A T,k E D D,k E D E,k E D F,k L K M,k E Q T,k F F D,k L F J,k B O D,k L B F,k I A G,k B T J,k I A M,k E T F,k L E Q,k J K D,k E F D,k D I L,k G F F]),
  ([P D F G,N G J L,P L Q S,P E J L,P M O Q,P I S T,N E I J,P F G J,N D I L],[k A A E,k A A I,k A A K,k A A T,k J G M,k F F D,k G E E,k B T J,k K I R,k J K B,k L D D,k E R M]), ([N A B D,N Q S T,N K L Q,P M O Q,P K L T,P E F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A Q,k A A T,k F F G,k L Q T,k L R I,k L R J,k D B A,k G T L,k I E L,k L K M,k D A L,k D E S,k F F D,k E D A,k D A T,k D I S,k E E L,k D E T,k B T J,k I D M,k G J E,k D B E,k L B G,k L R K,k A S J,k I E B,k I B O,k E R D,k E G I,k I A J,k L R L,k D I J,k E F B,k I T E,k I A M,k G L F,k L D E,k J S D,k E F J]),
  ([N Q S T,N K L Q,P K L T,P E F G,P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k F F G,k D E D,k L Q T,k L R I,k L R M,k D E S,k F F D,k D G F,k D F T,k E E I,k D E T,k B T J,k I L B,k K J L,k K J M,k K K L,k F G F,k F G L,k F I F,k E D A,k E E B,k I D M,k F S G,k I F I,k E I I,k L B G,k D D O,k F D F,k I O I,k I A M,k D R G,k E R K,k J Q M]), ([N K L Q,P E F G,P M O Q,P K L T],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k L Q T,k L R I,k L R O,k L L M,k D E S,k F F D,k E E I,k G T S,k I F J,k I K I,k D E T,k B T J,k K J M,k E E D,k E M I,k E Q T,k L B I,k L B G,k J S D,k F G L,k E R M,k J M D,k L D E,k D I R,k I A M,k L Q G,k E F B]),
  ([P B E I,P Q S T,P E I Q,P K L T],[k A A A,k A A B,k A A K,k A A O,k A A Q,k G L K,k B R J,k L K J,k L J K,k B R I,k G E D,k G L B,k E D S]), ([N G J K,N B E I,N A B D,P K L T,N D E I,P E F G],[k A A A,k A A B,k A A L,k I E L,k E M K,k E R E,k A S J,k J G M,k I B O,k D I J,k E G J,k I T E]),
  ([P Q S T,N A B D,P E F G,P E G Q,P K L Q,P K L T,P E I Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A S,k A A T,k L R R,k I E J,k L K J,k F F D,k D J M,k G E D,k B T J,k L R S,k L D F,k L F R,k I A F,k F J S,k E Q S,k D S M,k I D O,k I D S,k D E Q,k L J A]), ([N B E I,N A B D,P K L T,P F M O,P J M O,P I O R,P E F G,P I Q S,P E G Q,P K L Q,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A T,k L R S,k I E J,k L G O,k D B B,k F F D,k G T D,k I D T,k L D F,k L F R,k D J M,k B T J,k D I O,k I A E,k G D K,k F J S,k G I F,k D O M,k E Q S,k E D A,k F R J,k I D R,k A D O,k J L F,k K L E,k D I M,k D M Q,k I T D,k I B L,k E G I]),
  ([P G J K,P I Q S,P E G Q,N A B E,P K L Q,P K L T],[k A A B,k A A D,k A A K,k I D T,k L D F,k L F R,k D J K,k G D K,k G K M,k E D A]), ([N A B D,P E F G,P K L T,P M O Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q T,k L R I,k L R Q,k D B A,k I E L,k L K I,k L K J,k D D I,k B T S,k D E S,k F F D,k E E I,k I K T,k D B I,k D G D,k D E T,k B T J,k G L L,k K E G,k K E R,k I F K,k D B E,k G E D,k L R T,k D D K,k E E B,k D A K,k L M O,k L M Q,k D D F,k D A G,k F A B,k F D O,k L S A,k I A Q,k F K B,k L S B,k E M J,k E R D,k A S J,k J G M,k I B L,k D L L,k E G I,k I O R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N G J K,P A B D,N F G M,P K L T,N D E I,P E F G],[k A A A,k A A B,k A A L,k G A B,k I E L,k E M K,k E R E,k A S J,k J G M,k I B O,k D Q M,k E G J,k I Q O]), ([P E F G,P M O Q,P K L T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L R I,k L R Q,k L S D,k B R J,k I E L,k L K J,k B T S,k D E S,k E E I,k I K T,k A B B,k B R I,k D G D,k D E T,k K E G,k K E R,k K K B,k I F K,k D B E,k F G D,k F G J,k F K F,k F I E,k D D K,k E D A,k J O M,k D R R,k I Q G,k F S B,k D S S,k L J K,k F S J,k L M Q,k F D O,k I A Q,k L S E,k I D T,k L D F,k I Q F,k F R L]),
  ([P A B D,P D E F,P K L T],[k A A A,k A A B,k A A K,k A A L,k G A B,k F G A,k I Q M,k K J J,k E E I]), ([N D E I,N E F Q,P I L Q,N E F S,N D I J],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A L G,k E E D,k E E I,k K G A,k K E A,k L L M]),
  ([N K L Q,P G K Q,N E I S,P G I T,P I L Q,P F I L,P F G I,P K L T],[k A A I,k A A K,k A A O,k A A Q,k A A S,k D E D,k D E F,k L R D,k K I S,k L L M,k B J D,k I G J,k B F F,k I J M,k A T L,k E M I,k L B G,k D F T,k G D E,k K F R,k E D G]), ([P G J K,P I L Q,P K L T,N E F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B O E,k G T F,k G T L,k I G T,k L F J,k L F R,k L G B,k L K J,k L K M,k E K K,k B T S,k D E S,k F F D,k B O D,k E A O,k B G E,k D G D,k D E T,k B T J,k L S G,k B G D,k B G T,k B I A,k I K K,k D B E,k D I O,k G B G,k G B T,k G D A,k G I O,k E L E,k L S I,k I J L,k G E E,k D D O,k E J F,k L S J,k K E A,k L D F,k E E G,k G M E,k I T I]),
  ([P F I L,P A D E,P D E J,P K L Q,P J L S,P B D F,P I L Q,N F I J],[k A A B,k A A K,k A A L,k G F R,k I T J,k A O I,k F K Q,k E G J,k I O S,k G O A]), ([N Q S T,P D E J,P K L Q,P M O Q,P K L T],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k L Q T,k L R I,k D A Q,k D B A,k F T T,k G Q J,k G T J,k I I L,k I K T,k L L I,k D A L,k D E S,k F F D,k L S K,k D A O,k L K A,k I Q M,k A L G,k D B R,k D E T,k B T J,k E M K,k G E G,k G D R,k D B E,k I T S,k E O R,k A J L,k L M Q,k D I J,k F D O,k K A A,k D L A,k L S L,k E G D,k K L M,k G G A,k E A S,k K Q E,k I Q S,k E L I]),
  ([N I Q S,N B I K,P B D F,N E I K,N D E F,P M R S,N F I Q],[k A A O,k A A Q,k A A T,k K R E,k L J K,k D E S,k E B R,k L J J,k J T I,k J E Q,k E I B]), ([N F I L,N E I L,P I L Q,P Q S T,N E I K,P K L T,N E I Q,P K L Q,N E F G],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k L Q M,k L S K,k D A Q,k F T T,k G Q J,k K E R,k L K J,k E O B,k E G E,k D E S,k F F D,k E M K,k I L G,k E E I,k D E T,k B T J,k I T S,k I Q M,k D B E,k K L Q,k A J L,k D I J,k G G B,k K Q E,k E L I,k I T R,k D K Q,k E A S,k E B J,k I Q A,k K L M,k K E M,k F L K,k B R F,k E G R,k F D S,k L S O,k F L S,k A J G,k J G F,k J E T,k K R O,k E I B,k E B R,k J T T]),
  ([P D E I,P K L Q,P K L T,P M O Q],[k A A A,k A A B,k A A K,k A A L,k A A S,k L Q T,k L S F,k I I L,k L G L,k L K J,k G D S,k G D O,k G E D,k K E R,k E E I,k I T J,k L S M,k L S Q,k B J A,k G M R,k G M T,k D E Q,k L J A]), ([P B D F,N I K M,P K L T,P E F Q,P K L Q,N B E I],[k A A A,k A A B,k A A L,k B R J,k I E J,k I I L,k L K J,k B R I,k D J M,k I T E,k E G J,k K Q E,k L A M,k G G B,k F J O,k E F T,k D S I,k I A S]),
  ([N I Q S,P K L Q,P E Q T,N D F G,P K L T,P E F Q,P E I L,P E I Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k A A T,k D B A,k I E J,k L J A,k D A J,k L J K,k D E S,k L K A,k D E Q,k D E T,k L I M,k L R R,k F S I,k B S R,k L S S,k D I J,k F I E,k I Q G,k J O M,k D R R]), ([N B D F,P E I Q,P I Q S,N E I J,P I L Q,P K L Q,P E Q T,N D F G,N F I J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A T,k D I J,k D Q M,k D Q O,k I K T,k F I E,k J O L,k J O M,k E S F,k K L M,k D R S,k F D O,k I Q G,k L M Q,k F S J]),
  ([P A B D,P G M O,P K L T,P I L Q,P K L Q,N E F G,P B D F,P E Q T,P E F T],[k A A A,k A A B,k A A I,k A A K,k A A L,k L S G,k I I L,k F I E,k E A S,k E B A,k J O M,k K L M,k K L T,k D R S,k F Q R,k I B L,k I Q E]), ([P F I L,N A B D,P G M O,P D G J,P I O R,P I Q S,P K L T,P E F Q,P J L Q,P B D F,N Q S T,P I L Q],[k A A A,k A A B,k A A K,k A A L,k A A O,k G F R,k G T L,k I I Q,k L K E,k A O F,k K T S,k E G J,k G B S,k I B O,k E B A,k G K E,k I B J,k I T B,k J K Q,k D I R])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N Q S T,N D E I,N E F G,P K L T,P I L Q,P K L Q],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L S K,k D A Q,k D B A,k G T J,k I E J,k I I L,k I K T,k L K E,k L K I,k L K J,k E E D,k B T S,k E I O,k E K L,k D A O,k L K A,k A L G,k D L B,k E T S,k B D R,k B E B,k D G D,k J G M,k E E I,k B E F,k I L B,k K E A,k K J J,k L T A,k D D K,k L M Q,k D A G,k F D O,k L T B,k L T D,k A T G,k K L M,k F M L,k E A S]), ([P K L Q,P M O Q,P K L T],[k A A A,k A A B,k A A I,k A A L,k A A Q,k A A S,k A A T,k L Q T,k L S F,k L S R,k G T J,k I E J,k I I L,k L K E,k L K J,k D E S,k L S K,k E E D,k L T E,k A L G,k D E T,k E K L,k B D R,k B E A,k B E B,k E E I,k D B E,k J G M,k L R R,k B E F,k K E A,k D J M,k L S T,k B E E,k L T A,k F K M,k I T E,k A G S,k E G I,k D S I,k K Q E,k I B K]),
  ([P Q S T,P B D F,P K L T,P M O Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k L Q T,k L S F,k L T F,k B R J,k D B A,k D E S,k F F D,k L R D,k L S K,k L L M,k D A T,k D E T,k B T J,k D Q J,k G A O,k G R K,k I F J,k I J M,k I L K,k D B E,k I S I,k J E T,k E L E,k K D M,k F B R,k E I B,k G E J,k K A B,k K L O,k K O L,k E E G,k G G I,k G L O,k E G I,k D J Q,k I B O,k L A D,k D S K,k F J K]), ([P D E F,P K Q S,P K L T,P I L Q,P L Q T,P J M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L S G,k G Q L,k G T L,k I I Q,k I L A,k D B B,k B T S,k F F D,k I T R,k D I S,k L L M,k D G D,k B T J,k E L I,k G J F,k I L B,k L A D,k L A T,k J M E,k G B G,k G D A,k D J B,k E L E,k G J Q,k G M Q,k I J L,k I T J,k D D O,k E E G,k E K D,k K G E]),
  ([P B D F,P M O Q,P K L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k L Q T,k L S F,k L T F,k L T G,k I E L,k I I Q,k L K M,k D E S,k F F D,k L R D,k L S K,k D E D,k D E F,k L L M,k D E T,k B T J,k D F T,k D B E,k B O I,k F B R,k L T I,k D K Q,k E A T,k E B A,k I B D,k K L O,k K L Q,k E B G,k E B J,k I B O,k E G I,k I T E,k G L F,k E E B,k F O J,k K I F,k K J A,k F D T,k K O F,k K O M,k I L F,k G G M,k E G T]), ([P M O Q,P K L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q T,k L S F,k L T F,k L T J,k G A B,k I E L,k I I Q,k B T S,k D E S,k F F D,k L S K,k D E D,k L L M,k A E S,k D Q O,k D G D,k D E T,k B T J,k E K L,k I S L,k G S Q,k I L B,k D B E,k A J L,k K L D,k D I J,k F B R,k I Q M,k K L O,k E E G,k D Q T,k K J M,k K K L,k G S T,k F G L,k F I F,k E E B,k F S G,k I F I,k I F J,k I Q G,k D D O,k D F T,k D R R,k E S T,k J Q S]),
  ([P A B D,P K Q S,N F J K,P I L Q,P L Q S,P K L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k G A B,k I E L,k D G F,k D E S,k F F D,k I Q M,k I L B,k D E T,k B T J,k E E I,k D B E,k K J M,k K K L,k F G L,k F I F,k E E B,k F S G,k I F I,k I Q G,k D D O,k D R R,k E S T,k J Q S]), ([P O Q S,N F J K,N B D F,P I L Q,P K L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T K,k B I D,k G A B,k G T L,k L K M,k B T Q,k E S Q,k E S R,k B T S,k D E S,k F F D,k E R S,k D F D,k D G B,k D E T,k B T J,k B S K,k L T L,k D B E,k D I J,k D I M,k D I S,k G J E,k J K B,k J M B,k E R L,k B L D,k E T T,k J M D,k D F B,k I L R,k L L R,k D I R,k G R G,k I F F,k I K D,k I L D,k J F J,k E D S,k J T K,k E I G,k L O A,k G E E,k G I I,k F A D,k K J B,k L E L,k L E T,k D L J,k E M J,k E D J,k I Q T]),
  ([N A B D,P Q S T,P I L Q,P F M O,P K L T,N B D F],[k A A A,k A A B,k A A I,k A A S,k D I M,k G T L,k J M B,k D I S,k A R L,k G J I,k G J L,k D E Q,k L J A]), ([N F J K,N F I L,P I L Q,N B D F,N D E F,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A F A,k L T K,k L T M,k B I D,k G A B,k F F D,k F A A,k F D L,k F E Q,k F F M,k E R S,k B T J,k K L M,k D B B,k L T O,k D S F,k I Q M,k E E G,k K J L,k K J M,k F G F,k F G L,k E D A,k E E B,k L S E,k I D J,k I F J,k I E B,k L L M,k E D F,k L D F,k L B B,k I D S,k L J K]),
  ([N F I L,N B D F,P K L T,P I L Q,N D E F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A T,k L T K,k E B D,k L T Q,k E S F,k F F D,k G S T,k L A D,k B T J,k D I L,k D Q T,k A T Q,k K L O,k A T O,k F E O,k F G L,k D G A,k E E B,k I F I]), ([N B D F,N D E F,P K L T,P I L Q],[k A A A,k A A B,k A A I,k A A K,k A A S,k A F A,k L T K,k L T R,k I I Q,k B T S,k D Q O,k D S I,k G S Q,k J O L,k K J E,k D G B,k G F A,k F F M]),
  ([P F I L,P E F I,N M O Q,N F I K,P I L Q,P B D F],[k A A I,k A A O,k A A Q,k A A S,k B J A,k I B D,k G F R,k B T S,k E G A,k D G B,k L J K,k F F M,k I B K]), ([P K L Q,N G I K,N E I Q,P E F G,P Q S T,P G O Q,P B D G,N A B D,N E G M,P K L T,P I L Q],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A Q,k A A T,k D A Q,k G Q J,k K E R,k F F D,k E E I,k L R E,k L R G,k L J K,k L B E]),
  ([N O Q S,P Q S T,P I L Q,P K L T,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A T,k L T K,k L T S,k B R J,k G A B,k I E L,k I I Q,k D I A,k F F D,k F D L,k F E Q,k F F J,k B R I,k E B A,k B T J,k D B B,k I B A,k L T T,k K L M,k K L O,k E A S,k E B G,k I B O,k E A E,k E G I,k A F R,k I Q O,k I T E,k I T M,k G J Q,k L R R,k G O L,k J M I,k B D R,k D I R,k J T Q,k K A A,k E R O,k M A A,k D E F,k D G J,k G O Q,k I L D,k E Q S,k L B G,k L Q K,k E F B,k E F L,k I A M,k L E F]), ([N F J K,N A B D,N D E G,P F G K,P K L T,N D E F,N K L S,P O Q S,P Q S T,N F I L,N D F O,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A T,k B G G,k L T K,k L O K,k G T L,k B K A,k E S Q,k F F D,k F A K,k D I S,k B J T,k I L S,k L L R,k B T J,k G J B,k E B K,k E I D,k F D K,k K L D,k I D G,k K R L,k J L Q,k G K G,k D I R,k J F G,k L O L,k E J K,k L E E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P F J K,N K L S,N F I L,P B D F,P K L T,N D E F],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k L T J,k B J O,k I B O,k L K M,k E G E,k B J M,k E B G,k G G D,k G G M,k K L O,k K S O,k F E O,k E G S,k L L R]), ([P Q S T,N D E F,P K L T,P I L Q],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A Q,k A A S,k A A T,k L T S,k M A B,k I I Q,k B T Q,k D F G,k B T S,k D E S,k F F D,k E B A,k L M R,k L O B,k D F D,k D G B,k D E T,k B T J,k I B E,k I L D,k G R K,k I K I,k M A E,k J F O,k E Q S,k L B G,k L T L,k L Q K,k A J K,k E F B,k M A D]),
  ([N K L S,N D F G,P F G K,P K L T,N E I L,N D E F,N F I L,P K O Q],[k A A G,k A A I,k A A O,k L T K,k L L R,k F D K,k K L M,k E A S,k I A M,k J T Q,k L E F,k E F L]), ([P E F G,N L S T,N M O Q,N D F G,N J L Q,N E J L,P F G L,N E I S,N E I L],[k A A G,k A A I,k A A S,k K D K,k K I A,k J T Q,k E F O,k B M L,k E F K,k L F G,k L F A,k F F L]),
  ([N F J K,N D E F,P I L Q,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L T K,k L T S,k M A F,k B I D,k B R J,k D B A,k I E L,k L K M,k B T Q,k B K A,k E G J,k E S Q,k B T S,k D E S,k F F D,k F F M,k E B B,k D A T,k B J T,k I T E,k I T M,k D G D,k D E T,k B T J,k D G B,k L T T,k G G I,k E B K,k I L B,k D B E,k G L F,k G O O,k I K T,k E E B,k E Q S,k L B G,k L B I,k G E E,k L Q K,k E F B,k E F F,k M A G,k D A S,k I L D,k K I E,k K I O,k D A R,k E T M,k E E G,k G R J,k I L J,k G E I,k J E T,k M A I,k E I A,k E A S,k J T T,k K L M,k K O J,k E B Q,k F D K,k K Q R,k L O A,k F D R]), ([N D E F,P I L Q,P K L T],[k A A A,k A A B,k A A E,k A A I,k A A S,k A A T,k L T K,k L T S,k M A F,k M A J,k I I Q,k L K M,k B T S,k F F D,k F F M,k E B A,k B T J,k D G B,k I B D,k E G D,k M A E,k G G D,k K S K]),
  ([P I L Q,P K L T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L T K,k M A K,k G Q L,k G T L,k I I Q,k B T S,k D E S,k F F D,k L S G,k I T R,k D G D,k D E T,k B T J,k E L J,k I L B,k D B E,k G O D,k L A A,k L A D,k L A M,k L A T,k D D K,k G B A,k G B G,k G B T,k G D A,k L S K,k E L E,k L S I,k E I M,k E M J,k I J L,k G D R,k I T O,k D G A,k F D K,k K A A,k A L D,k D L A,k A L B,k D I R,k I T K,k F K Q,k G M Q,k I O S,k L L M,k E E G,k K E A]), ([P K L S,P G M O,P K L T,N B F J,P F I L,P F G I,N E F S],[k A A A,k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k I I O,k K G D,k L K M,k D E S,k E E I,k K A I,k D E T,k I T J,k D B E,k F K R,k I O S,k D L A,k I T O,k E M J,k I G S,k L E L,k D J S,k G M F]),
  ([N O Q R,N A B D,P K L T,N D F G,P F I L,P F G I,N B F J,N E F S],[k A A A,k A A B,k A A I,k A A L,k A A S,k L T K,k G T L,k I I Q,k F D K,k F E O,k D I S,k M A M,k D B B,k D E Q,k F T G,k G J I,k G M R,k I G L,k A E G,k J M D,k L B F,k D I R,k D O O,k I T K,k I G T,k E I M]), ([N K L S,N D I K,N E K O,P F I L,P O Q R,P K L T],[k A A G,k A A K,k A A O,k A A Q,k A A S,k D E Q,k L L R,k G M R,k E E R,k E J O,k J A I,k I J J]),
  ([P D E F,P F I L,P K L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L S G,k B R J,k G Q L,k G T L,k I I Q,k L K E,k L K M,k A F B,k D E S,k B R I,k I T R,k D I S,k B J E,k G F S,k D E T,k E L J,k G J B,k B J K,k D B E,k G O D,k L A A,k G D A,k G B A,k K G G,k E K K,k A M M,k M A O,k M A Q,k K G D,k E E G,k E O O,k I T J,k I L R,k G M L,k E G A]), ([P G J K,P F G I,N D E F,P K L S,P K L T],[k A A A,k A A B,k I G S,k L E L,k L K M,k E A O,k I A G]),
  ([N D F G,P O Q R,P F I L,P K L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A S,k M A R,k B R J,k I I Q,k L K E,k E E T,k B R I,k E B A,k I B A,k I B G,k K K D,k D E Q,k M A S,k F B G,k I L R,k E G A,k G F S,k J Q G,k D I J,k F I F]), ([P O Q R,P F I L,P K L T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k M A R,k M A T,k B R J,k I E L,k I I Q,k L K E,k L K M,k D E S,k B R I,k E B A,k D E T,k I B G,k K G K,k K I D,k K K D,k D B E,k D E Q,k G E E,k D L B,k J G M,k E R D,k L G B,k M A S,k F O F,k E D A,k I D I,k E Q R,k I L R,k E K A,k E S Q,k J Q R,k G S S,k K S B,k F I F,k G F M,k D I L]),
  ([N F G I,P F I L,P K L T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T K,k M A L,k M A R,k M B A,k B R J,k D B A,k I I Q,k L K E,k L K M,k B F L,k E Q T,k D E S,k E T T,k F E O,k B I F,k B R I,k D A T,k L J M,k E B A,k K T O,k E R E,k D B B,k F Q S,k I B G,k K G K,k K K D,k B O A,k G T F,k D B T,k D E Q,k D G J,k G D L,k F F M,k E D A,k I D I,k E Q Q,k L I K,k I D Q,k K L E,k D M Q,k I B M,k E G I,k G G G,k J Q I,k F I F,k D I M,k D I O,k J L F,k G I E]), ([N A B D,P F I L,P K L T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A S,k L T K,k M A L,k M A R,k M B A,k M B B,k B R J,k D B A,k I E L,k I I Q,k L K M,k F D K,k F E O,k B I F,k D A T,k L J M,k E B A,k D B B,k G K F,k I B G,k K I D,k D B T,k D E Q,k D G J,k G E E,k M A S,k F F M,k B O K,k E I M,k E R D,k B L O,k J G M,k F B E,k D I J,k I B I,k G F S,k G G G,k J K Q,k E G I,k D I R,k I B M,k I T B])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P F I L,P K L T],[k A A A,k A A B,k A A K,k A A L,k A A S,k L T K,k M A R,k M B A,k M B D,k B R J,k D B A,k I I Q,k L K E,k F E O,k B I F,k D A T,k E B A,k D B B,k F Q S,k I B G,k K K D,k D B T,k D E Q,k F I F,k J Q I,k J Q R,k E G I,k D R R,k I B M,k I Q E]), ([P F J K,P A B D,P K L T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k L S G,k L T K,k M B E,k B J O,k I B O,k L A D,k L A T,k D E S,k F F D,k E B D,k E G E,k B J M,k E B G,k D E T,k K L R,k A T Q,k F I M,k K L O,k K L Q,k B A M,k D R D,k F E O,k D R A,k F I F,k A O T,k J Q J,k J Q T,k F J F,k L L R,k D S B]),
  ([N K L S,P A B D,P K L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k D E Q,k L S G,k L T K,k M B E,k M B F,k G A B,k A B B,k E B F,k E S Q,k I Q M,k I Q R,k L L R,k E E I,k F D K,k F E O,k K J L,k K J M,k K L M,k F G F,k F G L,k D S F,k E D A,k L S E,k I D O,k I E B,k L B F,k E D F]), ([P A B D,P K L T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L T K,k M B E,k M B F,k M B G,k B R J,k G A B,k I E L,k L K M,k A B B,k D E S,k D Q B,k E S Q,k B R I,k I Q M,k D E T,k E E I,k D B E,k F S K,k K G Q,k K I O,k K K L,k A D S,k F G E,k F G K,k F K G,k F I F,k E D A,k J Q R,k D R R,k I Q G,k F S D,k D S S,k I L R,k F D K,k K L M,k D M K,k L S E,k I E A,k L E L,k I Q F,k F R O]),
  ([P B D F,N B G J,P K L S,N D E F,P G S T,P F M O,P G I S,P I S T,P I O Q,P O Q S,P D F J,N E G J],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k I T D,k I T M,k D E S,k G K O,k F L F,k G O T,k D E T,k E D A,k J S R,k D B E,k G D L,k D K S,k K G Q,k I O T,k E E G]), ([P G J K,P I O Q,P K L S,P K L T,P F M O,N D E F,P D F J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L T K,k M A L,k M B E,k M B I,k M A S,k G Q F,k G T E,k I E A,k I K L,k L E L,k L G B,k L K M,k D E S,k E S K,k E Q T,k D I O,k D E T,k D G J,k G I E,k D B E,k F F M,k M B J,k D I M,k J L F,k G O T,k I D Q,k I T L,k E D A,k E E G,k G D L,k K G Q]),
  ([N B D F,P J M O,P K L T,P F M O,P F G J],[k A A A,k A A B,k A A I,k A A K,k A A S,k M B I,k I E L,k A F B,k D I J,k D I M,k J G M,k G D S,k J T T,k A K K,k A K L]), ([P E J K,P B E I,P D F J,P A D F,P K L S,P K L T],[k A A A,k A A B,k G L M,k K I O,k L K M,k I O R,k F K G]),
  ([N O Q R,P K L S,P K L T,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A S,k A A T,k L T K,k M A L,k M B E,k B R J,k D A S,k G A A,k G Q K,k G T K,k I E K,k I L D,k L K M,k F F D,k E T T,k F D K,k F E O,k B I S,k E S J,k D A R,k K L M,k D B B,k K L O,k E S O,k I L J,k E A S,k E B G,k I B M,k E G I,k M B K,k E R D,k L B L,k I R B,k M B L,k I T E,k I T T,k D L L,k E F F,k A D E,k M B M,k E E G,k A L G,k F O L,k F O G,k F O J,k M A I]), ([P B D F,P K L S,N D E F,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L T J,k M A K,k M B E,k M B O,k B R J,k D A S,k G Q K,k I E K,k I L D,k L I T,k L K M,k B T S,k D E S,k F F D,k E G E,k E S E,k E S J,k B R I,k D A R,k D G D,k D E T,k G F T,k G G D,k I K R,k L O A,k I L J,k I L B,k D B E,k K L Q,k E S L,k K S K,k K S T,k B Q Q,k E B J,k E G I,k E S Q,k E B S,k I T E,k I T M,k I L R,k G L A,k G O K,k B S Q,k E D S,k E Q R,k G D S,k G E E,k L Q K,k K I E,k K I O,k E F F,k E E G,k G E I,k M A I,k D K Q,k E A S,k I Q A,k K M R,k F L L,k F D R,k J E Q,k J F M,k K Q R,k E I A,k D S L,k J T I]),
  ([N E J K,P K L S,N D E F,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k L T K,k M A K,k M B E,k M B I,k M B O,k M B Q,k B B Q,k G Q K,k I L D,k L K M,k D T E,k E E I,k E O O,k E S E,k D F B,k D I J,k D I M,k E O B,k A F I,k I T L,k D E R,k I L R,k L O A,k I L F,k G J O,k G O K,k L G Q,k J O K,k E Q R,k J K F,k F A D,k G S J,k M A S,k E R L,k L E T,k E M J,k J T K,k I T S,k E D J]), ([P K L S,N D E F,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L T K,k M B E,k M B I,k M B O,k M B Q,k M B R,k B R J,k I E K,k L K M,k D E S,k F F D,k D I J,k D I L,k K G Q,k K I O,k B R I,k D E T,k B T J,k G S S,k G E E,k D B E,k B I Q,k E S Q,k D L B,k J G M,k E S L,k I L R,k E R D,k B S Q,k L G B,k M A S,k F O F,k E Q Q,k E D A,k I D I]),
  ([N B D F,N K L S,P K L T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A S,k D E Q,k L T K,k M B G,k G T L,k D I L,k D I M,k D I S,k G S T,k G J I,k E S Q,k J M B,k L L R,k E T T]), ([N D E F,P K L T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A Q,k A A S,k A A T,k M B E,k M B S,k I E L,k D E S,k F F D,k D E Q,k M B T,k D E T,k B T J,k M A E,k E G J,k E S Q,k I T E,k I T M,k G L I,k G O R,k E Q S,k L B G,k L Q K,k E F B,k M A G]),
  ([P K L T],[k A A A,k A A B,k A A I,k A A K,k A A L,k M B E,k M D A,k G Q L,k E L F,k I T R,k G B G,k E L J,k L A D]), ([N M O Q,N J L S,N J L Q,N O Q R,N D E J,P D E F,P L S T,N F I L,N D F G],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k E T T,k F D K,k F E O,k E E T,k E L F,k E E I,k G B R,k K L M,k D B B,k K L O,k I G L,k F F Q,k G B F,k A O D,k B A D,k L B F,k A O B,k D L E,k E F A,k D I R,k I O D,k K K T,k F L R,k E A J,k E I M,k J D B,k J D Q,k J F Q,k J D J,k A I A,k E J K,k F B M,k L E A,k K S R,k D S O,k K A T])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N G J K,N D I L,N J L Q,P L Q S,N E I S,P E J K,P M O Q,P D E F,P L S T,N E F K,P E F I,N E I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A T T,k J I T,k B E J,k J J A,k F F Q,k G B E,k G B F,k G B G,k E I O,k K I S,k D E S,k F F D,k B E I,k K S O,k K R B,k B T J,k B O I,k J J S,k F B R,k E L R,k J M E,k J S L,k K L O,k K O D,k A M A,k D L E,k E E S,k I O D,k K A Q,k F L O,k K S Q,k J D B,k J D F,k J D S,k F B J,k K B E,k D K B,k K I Q,k K S R,k L A G,k F K T,k F B M,k L M F,k J B J,k F D O,k D I R,k J K L]), ([N B I L,P O R T,P F G K,N F I S,N F I T,P L Q S,P M O Q,N E F K,P G K L,P B D G,P D E F],[k A A E,k A A G,k A A I,k A A K,k A A Q,k A A T,k J D K,k J D B,k F F D,k B T J,k J E S,k E E S,k K A Q,k K B E,k K S Q,k L A G,k E J F,k L M F,k K S I]),
  ([P L S T,P E J K,P L Q S,N D F G,N F I L,N E I S,P D E F,N O Q R,P F J L],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A S,k A A T,k B E J,k B J M,k I F L,k J R E,k E E T,k D G F,k G E F,k B E A,k D E S,k F F D,k K I R,k G B K,k F F Q,k G B F,k G B G,k I S Q,k I G L,k D E I,k D E T,k B T J,k L A E,k G J I,k L B G,k M D D,k J J S,k E F B,k M D E,k E L R,k B O E,k J J F,k J R R,k K K T,k K O D,k B O D,k D I O,k E F A,k L B F,k F E R,k M D F,k F L O,k G R J,k G R K,k I O D,k D D O,k L M F,k D K T,k K S I,k G D G,k E M S]), ([P M O Q,P B D G,P D G J,P A B I,P L Q S,P G M O,N J L Q,P F M O,N F I L],[k L D D,k K O D,k J D J,k F L O]),
  ([P E J K,N E I S,P L Q S,N K L S,N O Q R,N F I L,P D E F,N D F G,P F J L],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M D G,k B E J,k J R E,k E E T,k G B I,k G E F,k D F G,k B E A,k D E S,k L M B,k K I R,k F F Q,k G B E,k G B F,k E L J,k F A B,k F D O,k F E R,k K S G,k K R B,k K L M,k K A B,k L B F,k A O D,k D L E,k E F A,k A O B,k I O D,k K K T,k D I R,k E I M,k M D I,k F F L,k L M D,k F B J,k K D F,k K I Q,k F L O,k D F D,k J D J,k F F M,k F B O,k D G J]), ([N B I L,P Q R T,N K L S,P B D G,P F J L,N F I T,N J L Q,N G K M,N O Q R,P E G J,P D E J,P D G J],[k A A A,k A A B,k A A I,k A A K,k A A O,k J D J,k J D T,k J F Q,k J D E,k F B M,k I T S,k E J K,k B A B,k L A F,k E D G,k K D L,k K A R,k E D L,k L E A,k L E F,k L A E,k J D K,k L M D,k E J F]),
  ([N G J L,N E G M,N F I L,N O Q R,N D F G,P D E F,P B I L,N K L S,P Q R T,N G J K,P F J K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k B J O,k E L F,k A F B,k B O K,k G B D,k G B F,k G B G,k G G E,k F D B,k K Q E,k L L M,k K S M,k F B M,k G R J,k K M T,k K O B,k F B J,k L M D,k F L R,k L A E,k I O D,k L E A,k D L A,k E F L,k J K S,k K M S,k E O A]), ([N M O Q,N G J K,P F J K,N F I L,N K L S,P D E F,N O Q R,N D F G,P D E J,N D F M],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k F D K,k F F I,k F F L,k B J O,k E L F,k G E F,k E I O,k E M K,k K L M,k L B K,k F F Q,k G B D,k G B F,k G B G,k K A I,k A O B,k K Q E,k D I R,k L L M,k K S M,k M D K,k M D L,k G D F,k D L A,k I O D,k F L O,k F L R,k K M T,k L M D,k E O Q]),
  ([P B I L,N G J K,P F J K,N E I L,P E F I,P D E F,P I L Q],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k B J O,k G R J,k G B D,k G B E,k G B F,k E M K,k B J M,k K Q E,k K R A,k K S O,k G B K,k L L M,k D D O,k F L O,k G R K,k K S M,k F B J,k I O D,k F B M,k K S L,k G D F,k L M F,k D L A,k F D O,k J S K]), ([N E J K,N F I L,P D E F,P F J K,N K L S,N O Q R,N D F G],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A T S,k B J O,k E E T,k E G E,k E L F,k A F B,k B E Q,k E E I,k D E S,k F F D,k A J O,k G B D,k G B E,k G B F,k G G E,k B E O,k D E T,k B T J,k G D S,k K Q E,k K R B,k K S G,k B F G,k L L M,k B E L,k B A E,k K S M,k E Q A,k E L R,k K L O,k L B F,k A O S,k E F A,k K K T,k M D M,k K O D,k M D O,k J D E,k J E S,k K D M,k E E S]),
  ([N B I L,P E J K,N K L S,N J L Q,N O Q R,N I S T,P L Q S,P F M O,N F I L,N D F G,P E F S,N E L M,P D E F],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M D B,k J Q E,k B E J,k J R E,k E E T,k A J F,k D K L,k F F T,k J D B,k D F G,k D E S,k B E I,k G B F,k J F S,k B A L,k D F F,k D E T,k J D F,k B G B,k K S G,k K S O,k K T R,k D B E,k L E Q,k B A I,k F D G,k L M B,k E F D,k F D O,k F E R,k J D R,k K S J,k J K L,k L B F,k D I R,k D T L,k J D K,k K K T,k E J G,k B B I,k E I M,k D E J,k J D J,k M D I,k K T Q,k F B M,k F F L,k B L A,k L M D,k K A R,k E J F]), ([N M O Q,N F I L,P F J K,N K L S,P D E F,N D F G,N O Q R],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k E T T,k F E O,k F F K,k F F L,k M D Q,k B J O,k E E T,k E G E,k E L F,k G B R,k K L O,k K L R,k G E F,k A J O,k G B D,k G B F,k B A D,k B A J,k G D S,k K Q E,k K S G,k D L E,k L L M,k L B F,k I O D,k K S M,k M D J,k E F A,k A T K,k F O J,k K K T,k M D R,k F L O,k F L R,k K D F,k L M D,k F B J]),
  ([N F I L,N O Q R,P D E F,P F J K,N D F G,N K L S],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M D Q,k M D S,k B J O,k E G E,k E L F,k D E S,k F F D,k G E F,k B J M,k A J O,k G B D,k G B F,k D E T,k G B K,k G D S,k K Q E,k K S O,k K L Q,k K A E,k L L M,k B A F,k K S M,k M D J,k E L R,k A T K,k B D S,k G E E,k K O D,k M D R,k F L O,k I O D,k D L E,k D L I,k J S L,k G E S,k F E R,k L M B]), ([N E I L,P E G J,P G J L,P L Q S,P F L Q,N E G M,N B F I,P A D E,N A B I],[k A A I,k D O I,k E E D,k A B R,k I M S,k D J L,k F K T,k J B O]),
  ([P I L Q,N D G M,P D E F,P L Q S,P G J L,P F L Q,N E G M,N A B I,P J M O,P F I L,P F G I],[k A A A,k A A B,k A A I,k A A K,k A A L,k G R S,k G M Q,k I G I,k D B B,k J R I,k E M I,k L B F,k I S S,k D L A,k E D F,k J R G,k M E A,k E I M,k G L F,k K G A,k I T F,k F F T,k D I R]), ([N O R T,P L Q S,P D E F,P M O Q,N A B I,P F I L,P F G I,N J L Q],[k A A A,k A A B,k A A K,k A A S,k A A T,k B J D,k D A B,k E Q K,k F D O,k F E R,k B J B,k B J I,k G E T,k L D D,k G B O,k G B S,k J R I,k K B E,k K D R,k A L B,k M E B,k K D I,k L G R,k G D S,k E D M])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P E I L,N E F S,N A B I,P M O Q,N E I M,P L S T,N G I L,N E I J,P L Q S],[k A A G,k A A S,k A A T,k K G A,k B E A,k F S I,k G L I,k F A S,k B D T,k A E F,k D J M,k K G I,k A E E,k F K L,k A D B,k J G D,k D K O]), ([N I L Q,N B F I,P M O Q,N E K M,N G I L,N E I L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A T,k F A S,k K D I,k B E T,k E E S,k B D M,k A M G,k J E F,k E O L,k K Q K,k G O G,k J B I,k J B S,k L Q O]),
  ([P G J M,P L S T,P F L S,N B F I,P G K L,P D G K,N D E G,N A B D,N E I L],[k A A E,k A A I,k A A K,k A A S,k A A T,k J I F,k F F D,k A F G,k B T J,k G J I,k J S F,k J K E,k D K T,k D I O,k I M S,k J B K,k F L A]), ([P L Q S,N J L Q,P F I L,P M O Q,N A B I,P D E F,P F G I,N K L S,P B I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k B F O,k M E D,k D D T,k D G F,k B J D,k D A B,k D E S,k F F D,k L M B,k D E I,k B J B,k B J I,k D E T,k B T J,k I I I,k G M R,k I G L,k L A S,k G B O,k G B S,k D B E,k B M A,k E M G,k L B G,k G D A,k J R I,k K E D,k F B A,k I S S,k K D T,k E D G,k M E E,k E E B,k M E F,k I O B,k G R J,k G R K,k D D O,k F D F,k L M F,k K F R,k E J F,k M E G,k E D F,k J R G,k F B J,k I I R,k K G E,k I T J,k E E G]),
  ([N J L Q,N A B I,P M O Q,P F I L,P D E F,P F G I,N K L S,P B I L],[k A A B,k A A O,k A A Q,k M E I,k L L M,k D A O,k D A Q]), ([P D E J,P K L Q,N K L S,N E K M,P F I L,N A B I],[k A A A,k A A B,k A A K,k A A S,k G Q J,k I I L,k I Q A,k I T J,k D L F,k G M R,k G E L,k E Q I]),
  ([P K L Q,N E I L,N K L S,P F I L,P D E F,N A B I],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k D O I,k D E S,k A B R,k D E T,k D B E,k K A D,k M E K,k E E G,k G L L,k K E A,k D J Q,k G B T,k K A B,k L A K,k F E R,k L M B]), ([N E I L,P F L Q,P F I L,P F G I,P J L Q,N K L S,P D E F,N A B I],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M E L,k B R J,k D O I,k D A L,k D E S,k F F D,k L L M,k B S B,k A B R,k D E T,k D B Q,k I I T,k B S A,k D B E,k G M Q,k D K A,k I T J,k F K T,k E E G,k E E K,k J B R,k K G F,k D J Q,k G D A,k K A B,k L A R,k F E R,k L L T]),
  ([N K L Q,P I L Q,P D E F,P F L Q,N A B I,P F I L,P F G I,P M O Q,N D I J,P E I L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k G B M,k D A L,k L L M,k F F D,k J R I,k G L F,k K G A,k K T K,k D B Q,k F F T,k G D A,k G B S,k D I S,k L A R,k G J E,k L L T,k F D O,k F E R,k J M D,k K D R,k D I R,k M E B,k I T F,k E I R]), ([N A B I,P M O Q,P F G I,P F I L,P D E F,N K L S,P F J L,P B I L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M E J,k B J M,k B R J,k B J D,k D E S,k F F D,k B K G,k G B K,k B R I,k B S B,k B J B,k D E T,k B T J,k B K F,k B S A,k G B O,k D B E,k M E M,k J R I,k B B T,k G D R,k G E G,k D L B,k E D O,k A L I,k E E G,k M E O,k I G A,k K E A,k F M O,k F M Q,k B J I,k K T G,k K T M,k L A K,k L J I,k L J K,k E I I,k L M B,k A K O,k F D D,k F E R,k J S J,k L B B,k E D F]),
  ([N D E I,N O R T,N E F K,P F G I,P F I S,P D E F,P B I L,P A B I,P M O Q],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B R J,k E L L,k B J B,k F E R,k B R I,k G B O,k D B B,k I R J,k J R I,k A L J,k D L B,k E D M,k E D O,k E E G,k A D D,k L G R,k F L O,k L L M,k F L K,k F Q J,k K E A,k F F S,k F M O,k B J I,k K T M,k L J I,k L J K,k J L A,k E K I,k D J B,k J F L]), ([P E I Q,N O R T,N B I K,P I J O,N D J M,P D E I],[k A A K,k A A O,k A A Q,k F G J,k G E B,k D J B,k L J I,k L J K,k E K I,k J F L]),
  ([P M O Q,P B I L,P F J K,P F I L,P F G I,P D E F,N K L S],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B J O,k B R J,k A F B,k B J D,k K R J,k D E S,k M E Q,k B R I,k G F S,k G B K,k D E T,k F L R,k D B E,k E Q I,k L M B,k E Q K,k F E R,k M E R,k G E T,k G D S,k K A B,k K A D,k K D I,k A M B,k F L O,k L L M,k D A Q,k F L K,k G E L,k I I L,k D A O,k D L F,k E F R,k M E S,k K E R,k E E G,k F O K,k L S L,k E O S]), ([N I Q S,N O R T,N D F G,P K L Q,P J M O,P I J O],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A Q,k B R J,k E E T,k L J I,k L J K,k B R I,k F D D,k I G A,k B O K,k L B B,k I G R,k E F A]),
  ([P I Q S,P K L Q,P D E F,P Q S T,P F I Q,P F I S],[k A A A,k A A B,k A A K,k A A L,k G M T,k L A L,k I I L,k G B T,k I T J,k K E A,k E E I]), ([P A B D,P L S T,P D E F,N A B I],[k A A I,k A A K,k A A S,k F G A,k I O B,k K J I,k E E D])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P L S T,P G M O,P J M O,P D E F,P B I L,P F G I,P F I L],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A S,k A A T,k A F B,k D B B,k B J D,k F L R,k G M R,k I G L,k L A J,k F F D,k B J B,k M F D,k E M I,k L B F,k G B Q,k B T J,k G G T,k I S S,k J R I,k J I S,k E D F,k D I S,k J R G,k G J I,k E I M,k J M D,k D I R,k I T F,k A B S,k G L I,k E E B,k K A A,k K A B,k D L A,k D J Q,k I M S,k F L A,k J B R,k J B S,k E E G,k I Q A]), ([N E G J,N B F I,N K Q R,P F G L,P J M R,P I J M,P L Q S,P F G I,N A B D,P E I L,N G J M,N D E J],[k A A G,k A A K,k A A L,k A A Q,k A A S,k L G T,k E D F,k E M L,k E M Q,k J R S,k J R T,k A K S,k E E I,k D F A,k G D S,k I S S,k A Q K,k D L B,k E M G,k K F L,k A Q J,k I G I,k I G L,k B M L,k D J B,k L G R,k L I D,k L J O,k F O A,k I I K,k D G J,k K B I,k K B J,k F F M,k E D S,k E K D,k I J I,k J A K]),
  ([P A B F,P J M R,P D E F,P L Q S,P G M O,N D E J,N A B D,N O R T,N K Q R,P Q R T,P F G I,P E I L,N G J M,P F I L],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A K B,k B F O,k G A R,k E E I,k D F B,k B J D,k D A B,k F K R,k G D S,k D D E,k E G J,k E K M,k B J B,k B J I,k D B B,k B G F,k G B O,k G B S,k I I F,k J R I,k A L I,k D L B,k E D M,k E D O,k D I S,k L I J,k M F F,k B A O,k J R G,k K D Q,k B O J,k E I M,k F B J,k F B F,k F D D,k K B B,k I J E,k I T K,k D I R,k J K G,k J M D,k K G B,k G J E,k F M R,k L I D,k L B A]), ([N G J M,N E G J,N K Q R,N I L Q,P J M O,P L Q S,P D E F,P G M O,N D E J,N A B D,N O R T,P Q R T,P F I L,N L S T,N D F G,N D G M,N M R T],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k B B L,k E D F,k E M O,k A K S,k E F A,k A Q J,k E E T,k D A L,k E E I,k E M K,k D F A,k E Q K,k F E G,k B B K,k D M A,k D J B,k E E L,k G M G,k B T I,k D L E,k B E I,k I M I,k F K R,k M F G,k I S S,k B D B,k E O K,k K D F,k K D I,k E M G,k E O G,k D G J,k E K D,k F Q K,k F E K,k F F M,k J A K,k I G E,k I J I,k E I G]),
  ([N E I L,N B F I,P F G I,N D G I,N A B D,N L S T,N K Q R,N D E M,N I L Q,P E J K,P J M O],[k A A B,k A A D,k A A I,k A A K,k A A Q,k E O K,k K D F,k E I E,k K A B,k G E F,k D F A,k D G J,k E K D,k L G R,k A M B,k E E O,k F E K,k F F M,k D J B,k L G T,k J A K,k I G E,k I J I,k E I G]), ([N E I K,P D J K,P J M O,N A B D,P F G I,N D G I,N B F I,N D E I],[k A A O,k A A Q,k E D S,k E E A,k I J J,k B T B,k J A K,k I G O,k D J B,k J L G]),
  ([N J K Q,N B F I,P F G I,N M R T,P J M O,P I Q S,P G K L,N D G I,N E F L,N E F K,N A B D,N K Q R,N D E I],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k L Q M,k D B L,k E K D,k E O Q,k B R J,k J R I,k E I E,k F E L,k M F K,k G E F,k B R I,k D L B,k A T A,k I F E,k B F M,k E I G,k I I F,k I G F,k J R F,k B T E,k E D A,k E I L,k F M T,k I G Q,k J T A,k F E K,k E E O,k I G E,k L G T]), ([P K Q S,P B D I,P J M O,N A B D,N I K O,P J K Q,P D J K],[k A A A,k G J R,k B R Q,k D J B,k B R O,k J L R,k G J D]),
  ([P D J M,N O Q S,P F L Q,P F J K,P F I L,P F G I,P D E F,P B D I,N I K O,P J M O],[k A A A,k A A B,k A A O,k A A Q,k J L R,k B R J,k B R I,k G I T,k G J A,k J B L,k J D L,k L L M,k M E T,k G O I,k F F M]), ([N E F L,P D J K,P F I L,P F G I,P F J K,N A B D,N I K O,P J M O,P J K Q,P E J K],[k A A A,k A A B,k A A K,k A A O,k A A Q,k K B B,k J I E,k J R I,k G E F,k D F G,k A L I,k D I S,k M F M,k D F D,k M F O,k D J B,k G J M,k G J O,k J B M,k J D M,k L L M,k M E T,k G O I,k F F M]),
  ([P Q S T,P B F L,N D E F,P J K Q,P L Q S,P F I Q],[k A A A,k A A S,k G O I,k D A B,k K Q J,k I B K,k E B A]), ([N F L Q,P M O Q,N B F I,P J M O,P J K Q,P F I Q],[k A A A,k B I T,k K Q J,k L G R,k D T Q]),
  ([P B D J,P E F L,N B F G,N B F I,P J M O,P J K Q,P F I Q,P D J K],[k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k G J R,k G J M,k J B D,k J B M,k J D M,k D F G,k L L M,k J G L,k D F D,k B J B,k G B O,k J M K,k M F R,k F F M,k L M F,k M F S,k F D O,k B A K,k F K T,k G K I,k F K K,k D J T,k D J G,k I A Q]), ([P L Q S,P E L Q,N A B D,P F I K,P D F L,P F L Q],[k A A A,k A A B,k A A K,k G G S,k B I D,k G E R,k D I L,k J I L]),
  ([P K L Q,P D I K,N A B D],[k A A A,k A A B,k B R J,k G T J,k B R I,k D I S,k G I T]), ([P F L Q,P D F L,P F I K,N A B D,P L Q S,P E F Q],[k M G A,k B A K])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D J K,P J K Q,N B F I,P J M O,N A B D,N I K O,P F G I,P E J K],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k D T T,k A I J,k B R Q,k E A B,k D B B,k D F G,k B T S,k B I D,k B R O,k B J D,k D G D,k M F Q,k B I O,k B J B,k G T T,k M F T,k G B O,k D D K,k A B L,k D J B,k J M K,k I D D,k D K M,k J L R,k J L D,k M G B,k L L M,k M G D,k J G E,k K Q J,k M F S,k M F R,k E B A,k F F M,k I B B,k D F D]), ([N F L Q,P J K Q,N B F I,P J M O,P F I K,P E J K],[k A A A,k A A I,k A A K,k A A O,k A A Q,k A A S,k K B B,k B R Q,k K Q J,k E A B,k D F G,k B R O,k B J D,k K R Q,k B I O,k B J B,k D A B,k M F S,k G B O,k E B A,k I B B,k I B K,k D F D,k F F M]),
  ([N M O Q,N Q S T,P J M O,P F I K,P E I K,P J K Q,P F G I,N A B D,N D J K,P F L S],[k A A A,k A A G,k A A L,k A A O,k A A Q,k F F M,k A Q S,k B R Q,k I L F,k D B B,k E K B,k I F E,k B R O,k D F B,k D F D,k F D K,k F T E,k G L E,k I E O,k I G E,k J L Q,k A E G,k L B B,k D I R,k D O O,k I T F,k I I A,k E I M]), ([P K Q S,P M O Q,P F G I,N A B D,P J M O,P E I K,N B F I,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B B Q,k B R Q,k I E O,k I I R,k I L G,k L I S,k L J B,k B R J,k I L F,k E A B,k I F E,k F S L,k G E F,k K G E,k B R O,k D K A,k D T Q,k G D Q,k B R I,k B J D,k D T T,k G L E,k I G E,k L G R,k E E D,k B J I,k I B B,k D J M,k L B B,k I J L,k D S I,k E B A,k F J M,k F J Q,k K D S,k K E B,k L A R,k F F F,k F F G,k D O K,k L L T,k F D O,k M F G]),
  ([P D E F,N O R T,P J M O,P J M R,N A B D,N K Q R,P F G I,P E I K,N B F I,P J O R,P M O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B B Q,k B R J,k E A B,k F D O,k G E F,k B R I,k B J D,k B D E,k G D M,k B J B,k G B O,k J R I,k D L B,k E D M,k E D O,k I J B,k L G R,k L J I,k D K A,k I F I,k B J I,k F M O,k K D S,k F F F,k L L M,k I G I,k M F G,k L B F]), ([N F I J,P L Q S,P M O Q,P J M O,N D E F,N B F I],[k A A I,k E B A,k D T Q,k E A B,k L G R,k I B D]),
  ([P L Q S,P B D G,P F L Q,N D E I,P J O R,P M O Q,P J M O,N D E F,N B F I],[k A A A,k A A B,k A A D,k M G K,k I A R,k I J B,k E D M,k E I E,k J R I,k I S O,k G K I]), ([N Q S T,P J K Q,N B F I,N A B D,P F G I,P E I K,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B B Q,k B R Q,k B R J,k I L F,k E A B,k D B B,k I F E,k D E S,k B R O,k B R I,k B J D,k D T T,k M G E,k G D O,k B J B,k M G F,k A Q S,k A R R,k A R T,k M G G,k M G I,k L M E,k L M F,k E K F,k E K I,k F D O,k M G J,k J L Q,k D I R,k M G L,k F F G,k I A S,k I I L,k E B A]),
  ([P K L Q,N D F G,P J M O,P F I L,P Q S T,P F I Q,P F I K,P E I K],[k A A A,k A A B,k A A K,k A A Q,k A A S,k B B Q,k B R J,k I E J,k I I L,k L G L,k B J D,k K E A,k B R I,k G D O,k G K T,k I A S,k E D O,k D J M,k D M L,k D S I,k E B A,k F R I,k F J O,k M F B,k K T J,k L A K,k M F A,k L M B]), ([P J K Q,P J M O,N A B D,P F G I,P E I K,N B F I],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k M G M,k B B Q,k B R Q,k B R J,k I L F,k E A B,k D B B,k I F E,k B R O,k B R I,k D F B,k D T T,k M G E,k B D K,k B D E,k B F M,k B I D,k B I O,k M G F,k A Q S,k A O Q,k A M T,k M G O,k L L M,k D A B,k D G L,k I D F,k I F J,k F S J,k G L K,k D G J,k J R I,k I G L,k D O B,k L B O,k L G R,k E I M,k F D K,k I T F,k J L Q,k D I R]),
  ([P L S T,N E G J,P E I L,P J M O,P E L S,P A D E,P F G I],[k A A I,k A A S,k F S I,k I G L,k D Q I,k L B F,k A E A,k D M T]), ([N G I L,N E G J,N D E I,P J M O],[k A A I,k E I J,k L B F,k A K O,k E D F]),
  ([P B D G,P K Q R,N M O Q,P K O Q,P F G I,N I K O,N D E I,P J M O,P E I L,P E L S,P A D E,N E F L,N F I J,N B F I],[k A A B,k A A G,k A A L,k A A S,k D T O,k I T K,k D B D,k B R I,k E I O,k B S R,k J R G,k M G R,k M G S,k G I E,k E I F,k I G B,k L L R,k L M D,k F F L]), ([P F L Q,N M O Q,P J M O,N A B D,P F G I,N F I J,N B F I,P E I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M D B,k A I M,k D K A,k D T O,k D T Q,k M G Q,k B B Q,k D B D,k I F E,k B T S,k E A F,k A B D,k B R I,k D A Q,k B S R,k D G D,k F Q G,k B D E,k G D M,k B K Q,k L L M,k I F B,k A O G,k B E A,k F K T,k D I S,k B D T,k J B L,k D M F,k E J O,k J L R,k A D K,k D J B,k J B M,k E K D,k D D O,k I D B,k I F F,k F T K,k I D E,k I R R,k M G T,k D I R,k J L Q,k J O D,k F D K,k I J S,k L M J,k J S L,k F D R,k D O J,k I L M]),
  ([N B D G,N E F L,N M O Q,N F L Q,P I J M,N D E J,N D E I,P J M O,P I M O,N K L Q,N I K O,N A B D],[k A A B,k A A G,k A A L,k M D B,k D I O,k D I R,k A K S,k J R G,k F B G,k D D J,k B K T,k J S O,k J S Q,k A L R,k E E M,k A L B,k I L M,k J S M,k K A S,k F D K,k F D R,k L M J]), ([N E F L,P G I L,P F G I,N I K O,N D E I,P J M O,P E I L,P E L S,N F I J,N B F I,N J K Q,N A B D,N M O Q,N F L Q,N D E J],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K K R,k D T Q,k D T R,k D T T,k E B O,k E L O,k D A Q,k J R I,k B L I,k D B D,k I G L,k K T A,k D E S,k B R I,k B S E,k B F M,k D A B,k D L B,k B O D,k B S R,k G B L,k M I B,k I I F,k G I E,k E I F,k I G B,k J R F,k L M A,k E D A,k M F L,k F M T,k M G T,k E M R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P B D G,N K L S,N M O Q,P F G I,N F L Q,N I K O,N G J M,P G I L,N F I J,N B F I],[k A A G,k A A S,k D T Q,k I T K,k G I E,k I G L,k E I T,k E J A,k E I G,k L G K,k K Q G,k L L R,k L G T,k F F L,k L M D]), ([P G I L,N M O Q,N A B D,N I K O,P F G I,N F L Q,N F I J,N B F I,P J M O,N D E I,P E I L,P E L S,N J K Q,N D E J],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K Q I,k K K R,k A I M,k D K A,k D T Q,k D T R,k D T T,k E D S,k M I D,k E A B,k B T S,k I A D,k I G L,k K T B,k D E S,k B R I,k E A F,k A B D,k B S E,k D G D,k G B O,k B I J,k F Q D,k F Q G,k I F B,k E A O,k E B A,k A O G,k D D K,k A S S,k I A T,k D I S,k I D D,k I D A,k L M A,k L M B,k K M G,k F D O,k F D A,k M I E,k L I D,k A G A,k D I Q,k D I R,k A Q I,k J K Q,k J K T,k A G G,k I B J,k I R M,k G J S,k F B F,k L J S,k F S M,k J O Q,k E A G,k K A L,k L I J,k E A D,k L L R,k L J T,k K O R,k F B T]),
  ([N B D G,N G I O,N D F I,P F I L,P F I K,N F I J,N M O Q,N F L Q,P I J M,N D E J,N D E I,P J M O,P I M O,N K L Q,N I K O,N A B D],[k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k B I G,k D I R,k M I B,k B J D,k B R I,k B J B,k G B O,k E B A,k I A T,k I B G,k L M B,k F B F,k F D O,k I B J,k J K Q]), ([N M O Q,N F I J,N B F I,P J M O,N A B D,P F G I,P E I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k D K A,k D T O,k D T Q,k D T R,k M G Q,k M I A,k F F B,k E A B,k L G I,k I T J,k D B B,k I F E,k A B D,k B R I,k B S E,k D A Q,k B T J,k B J D,k K R Q,k D T T,k F Q E,k B D E,k G D M,k B J B,k B F M,k B E A,k I I F,k B D T,k B Q G,k M I F,k B L R,k B M E,k E I I,k L B F,k M G S,k F A L,k M I G,k A K O,k I T K,k D M A,k E I M,k A D I,k I E A,k J R G,k L L R,k F M M,k F F L,k E B A,k I B D,k I B G,k F A T,k L M D,k D G J,k F A M,k F E K,k I B B]),
  ([N F I J,P J M O,P F G I,N B F I,N A B D,P E I K],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k D T O,k D T Q,k M G Q,k M I I,k E A B,k B R I,k D A Q,k I E S,k L G M,k L G R,k B J D,k G D M,k L L M,k I F F,k B J B,k D L B,k I G I,k M G K,k F B J,k M G S,k F M M,k J R G]), ([P M O Q,N J K Q,P B D F,P F L S,N D E I,P J M O,P F I J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A T,k I J B,k D A Q,k I A R,k I I M,k B F K,k B L M,k E D M,k E I E,k L L M,k I I B,k F B A,k J R I,k G B O,k E B E,k K Q K,k F R F,k G G S,k I D E,k I O A,k A K J,k D D O,k D M A,k F B J,k J I O]),
  ([N K Q R,P D G M,N J K Q,P F I M,N G I M,P B D F,N K L S,P F L S,N D E F,P D G J,N M O Q],[k A A B,k A A O,k A A Q,k A A T,k F B J,k D A Q,k D F B,k D E S,k J G Q,k J I R,k L L M,k F D K,k I D A,k G G T,k B L B,k J K T,k L M A,k F B D,k K Q S,k A Q D,k G G O,k G I A,k F E K]), ([N O Q R,P K Q R,P B D F,N K L S,P F L S,N F L O,P D G M,N M O Q],[k F D K,k F F L,k J L B,k L M D,k G G T]),
  ([N B D G,N D E F,P F I M,P I M Q,N K L S,P B D F,P F L S,N F L O,N M O Q,N J K Q,N G I M,N A B D],[k A A G,k A A L,k A A O,k A A Q,k D I O,k D I R,k M I L,k M I M,k L L R,k F B G,k K O Q,k J G Q,k I D A]), ([N I J M,N J K Q,N K L S,N M O Q,P F L S,N I K O,N E F I,P B D F,N A B D,N D E I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k E K S,k E D M,k B R J,k B L M,k E I E,k F A G,k I I M,k G K S,k J R I,k B R I,k B L L,k D B F,k D D K,k G B O,k L L Q,k I D D,k E B E,k F B B,k M I O,k G I B,k I S O,k F A L,k F J L,k G K J,k L L R,k I M R,k F F L,k D M A,k L M D,k G I J,k F B J]),
  ([P J M O,P F G I,N A B D,P E I K,N B F I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M G Q,k M I J,k B R J,k E A B,k I F E,k G S O,k I A R,k I I M,k I I O,k B R I,k B J D,k D I K,k D D K,k B D E,k G D M,k B J B,k M I K,k M I Q,k B S F,k K M F,k K M I,k I J E,k G G R,k G O F,k I D D,k J I S,k J B Q,k J R I,k D I S,k J B L,k A R G,k E J O,k J L R,k A R F,k I J S,k D J B,k F D K,k F F L,k J B M,k J L Q,k A R S,k E K D,k D I R,k E K G,k D D O,k L M D,k I T F,k I F I,k I G L,k E J B,k L B R]), ([N K L S,P O Q R,P F G I,N I K O,P O R T],[k A A A,k A A B,k A A G,k A A Q,k A A S,k B R J,k L L R,k L M B,k B R I,k F A L,k I G L,k B L R]),
  ([N M O Q,P F G I,P F K L,N A B D,P E I K,P F I K,N J M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A T,k L Q M,k M D B,k B F M,k D D B,k F B Q,k F E O,k B R J,k F F B,k I F E,k D D E,k D E S,k F E R,k B R I,k L G J,k F E T,k L L D,k D F J,k M I S,k B O M,k I I E,k B O I,k D F I,k G L A,k I A T,k I E K,k I G B,k I I O,k K F S,k B O D,k G T E,k D J M,k B B A,k F A L,k D M L,k D S I,k D I O,k F R Q,k I J S,k L M J,k F R B,k F J Q,k G I M,k F E S,k L A Q,k A Q Q,k L D I,k E J I,k D O A,k J S K]), ([P K L S,P M O Q,P F I L,P O R T,P E I K,P G K L,N A B D,P G J K,P F I K,P F G I],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k B F M,k B B Q,k B R J,k G T E,k I G S,k I F E,k D E S,k I A L,k I I F,k K T I,k K G D,k B R I,k D I O,k D E T,k E A O,k I G B,k G I M,k B Q J,k G B S,k G D A,k E I G,k A Q Q,k K D S,k G I E,k E J J,k L L T,k L D A,k L A R]),
  ([P F G I,N B F I,P E I K,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M I R,k B R J,k E A B,k D A L,k I F E,k D E S,k F F D,k D Q K,k E K E,k F B R,k F E R,k B R I,k B J D,k D T T,k L L D,k B T J,k D B Q,k B D E,k B I J,k G D M,k B J B,k B I D,k A E R,k A R R,k B O I,k B O M,k B E A,k M I T,k B O D,k B D T,k M J A,k L M B,k G E S,k I B G,k I G L,k L A K,k L A S,k I R I,k J I O,k J I Q,k E I I,k D I O,k I S O,k G K J,k J I E,k F M Q,k F M R,k M E T,k L S I,k J F A,k L D A,k E J J]), ([P D E F,P M O Q,P I J M,P F I L,N K L S,P F I K,P E F G],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k B I D,k G A S,k G A T,k G B A,k K O T,k K T T,k L L M,k L M B,k K R T,k F E R,k L G R])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P M O Q,N K L S,N B F I,N F I J,P F I K,P I J M,P E F G],[k A A B,k A A I,k A A O,k A A Q,k A A S,k A A T,k D T O,k E A B,k B R I,k M J D,k E B A,k I A S,k I B G,k L L M,k L M B,k M G K,k F E R]), ([P E F I,N L S T,N K L S,P I J M,N M O Q,P F I K,N F G L,N I K O,N D F J,P G I L,P J M O,P G L S],[k A A G,k A A I,k A A O,k A A Q,k E T O,k F E A,k L M B,k B I I,k I A S,k J R J,k F E D,k L L M,k I E G,k I B D,k K L F,k E G M,k E G O,k L G K,k L I D,k L L R,k I E I,k F F L,k K M K,k L M D,k L G T]),
  ([N L S T,P J M O,P E I K,N K L S,N M O Q,P F I L,P I J M,P F I K,P E F G,N F I J,N F G L,N D F J,P G I L,P G L S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k A A S,k E T O,k F E A,k B B Q,k I F E,k B J D,k G E F,k M J F,k B J B,k E B A,k G A S,k G A T,k G B K,k G B O,k K O S,k K S E,k L L M,k E L M,k J S L,k K R T,k L L R,k E E O,k F F L,k L I D,k L M D,k K S F,k L G T,k K B A]), ([P L S T,P E F G,N F I J,P F I L],[k A A K,k A A S,k I B G,k K T T,k E B A,k G B A]),
  ([N K L S,P I J M,P E I K,P E F G,N F I J,N F G L,N D F J,P G I L,P G L S,N B F I],[k A A I,k A A O,k A A Q,k A A T,k E A B,k I F E,k M J I,k D T T,k L M B,k M J E,k F E R,k M J G]), ([N B F I,N A B D,P E I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k M J B,k B R J,k E A B,k I F E,k B F L,k D T K,k E K K,k E Q M,k E Q T,k B R I,k K R D,k D T T,k B F K,k B M L,k B I D,k D K A,k A B D,k F K O,k F Q G,k M J J,k I A T,k K R R,k E B A,k G A T]),
  ([P F I L,P E F I,N D E J,P E F L,P A B E,P E G S,P K L S,N D E I,N B E F,N I K O,N A B D,P D F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A Q,k A A S,k A A T,k M D B,k E D S,k B R J,k G T K,k I E K,k D A L,k E E I,k G F S,k D E S,k F F D,k M J K,k B R I,k D I S,k E D M,k F S K,k D I J,k D I L,k D I M,k D E T,k D B Q,k G M L,k G J A,k J G M,k G S S,k B S R,k E R T,k J L O,k E R E,k E R F,k D Q B,k J J Q,k F A B,k I E A,k L F D,k B O D,k A E I,k E T F,k M G S,k F S Q,k E Q Q,k I D I,k D M S,k D S M,k F R Q,k F J R,k F J T,k K E E,k L G D,k L G R,k J T A,k B L D,k E T T,k D O J,k L M J,k I L M,k F A D]), ([P J M O,N M O Q,N D E J,N E G K,P L O Q,N G S T,P I J M,N I K O,N A B D,N B E I,P K L S,N D E F,N F I K],[k A A A,k A A B,k A A E,k A A G,k A A L,k M D B,k E R T,k K L J,k G T K,k I E K,k E R S,k D B B,k E E I,k E B G,k D I S,k F S K,k I B M,k G J A,k E G I,k I T E,k D I M,k J L O,k B L D,k E T T,k I K M,k L M J,k J T A,k F A D,k D O J,k I L M]),
  ([N M O Q,N E G K,N B E F,N B E K,N F I K,P G I K,N G S T,N A B D,P L O Q,N D E J,P I J M,N I K O,N B E I,P K L S,N D E F],[k A A A,k A A B,k A A E,k A A G,k A A Q,k A A T,k M D B,k D O S,k E R T,k E S B,k D S S,k M J M,k G T K,k E R S,k D E S,k D D B,k E T E,k F E O,k F E R,k D I S,k F S D,k D E T,k I F O,k I K M,k L M J,k D F I,k G J A,k A D Q,k B S R,k B F G,k F E S,k L F S,k J J Q,k K Q L,k D I L,k D M R,k J E E,k J S T,k E I A]), ([P O R T,N G S T,N F I L,P G L Q,P G I L,N O Q T,N K L Q],[k A A Q,k D I B,k L L T,k L G E,k L F T,k E S J]),
  ([N O R T,P K L S,N B E I,N D E F,N A B D,N F I K,N I K O],[k A A A,k A A B,k A A E,k A A L,k A A T,k E B B,k G T K,k I E K,k E R S,k F A B,k F E R,k A G M,k D I S,k D B B,k K L J,k G J A,k D S K,k J L O,k I B M,k D I M,k E G I,k I T E]), ([P J M O,N F I L,P E J K,N B E F,N B E K,N F I K,N A B D,N I K O,N B E I,P K L S,N D E F,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A Q,k A A S,k K L J,k D S S,k M J R,k G S B,k G T K,k I E K,k K G Q,k E R S,k E S E,k D B B,k D B D,k D S K,k D I S,k D J M,k D S Q,k B S R,k I B M,k G J A,k E G I,k J L R,k I T E,k D J B,k D I J,k G J O,k J G M,k D M G,k B G G,k E R D,k E R I,k F T S,k I E A,k L F D,k A D M,k M G S,k F Q K,k E I F,k I D I,k D M S,k D S M,k F R Q,k F J R,k F J T,k K E F,k M J M,k L L T,k L G R,k L F T]),
  ([P G I L,N B E F,N B E K,N F I K,N A B D,N D E J,P I J M,N I K O,N B E I,P K L S,N D E F,P G K L,N F I L,P F M O,P L Q T,P F G S,P B D F,P D J K,P E F G],[k A A B,k A A D,k A A E,k A A I,k A A S,k B F R,k E R S,k E S E,k I A D,k J I G,k E Q R,k G F M,k I D I,k L F T,k D M S,k K O D,k F R Q,k M J O]), ([P K L S,N A B D,P E I K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M J K,k B B Q,k B R J,k G T K,k I E K,k L I R,k L J A,k D A L,k I F E,k D E S,k F F D,k B E J,k G E F,k K G Q,k B R I,k D I S,k G D Q,k D E T,k B T J,k D B Q,k B E I,k B D E,k F S D,k G L A,k G M L,k G J A,k E D M,k B S R,k D B E,k A G K,k A G L,k D J M,k E G A,k K L K,k K L L,k J L S,k A D R,k A J T,k A T D,k F K J,k M J R,k M J L,k M J S,k E K E,k E T F,k F B R,k A R Q,k B J Q,k B K D,k J J Q,k B O I,k B O M,k K L B,k K S B,k B J M,k D I L,k L E L,k B O D,k D M J,k G G A,k G G L,k I A L,k K Q E,k A Q A,k D L R,k L L T,k E I B,k M J T,k E Q S,k L B G,k F O Q,k E F B]),
  ([N J M O,P F G K,P O R T,P E I K,P B D F,N A B D,N D F G,N O Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k L Q M,k M J K,k M K A,k F E O,k B R J,k D A L,k D D E,k D E S,k E T F,k F B R,k F F D,k A F L,k B S O,k L M B,k B R I,k F E T,k D E T,k L L D,k B T J,k D B Q,k B D L,k G J I,k G M R,k B D E,k B J R,k B K E,k B O M,k B D T,k J K E,k J M F,k B I K,k E G D,k K L D,k G L I,k M D T,k B J M,k B O D,k D I O,k D L K,k E A O,k I M Q,k I A K,k F K L,k L L L,k J A T,k J B B,k A Q A,k E I B,k K M O,k K O D,k I F F,k I F J,k E J F,k L M F,k I A O]), ([P K Q S,P J K Q,P B D F,N B E I,N F I S],[k A A A,k A A L,k K S L,k I E O,k E G J,k I T E])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P K L Q,P B D F,N B E I,P E F J],[k A A A,k A A B,k A A L,k I B L,k I E J,k E G J,k I T E]), ([P M O Q,P F M O,N B E I,N F I S,P O R T,N G J K,P L Q S,P E I K,N F I L,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A Q,k K O D,k I K T,k D T B,k B S L,k I F J,k I F F,k L M F,k F B J,k M K D]),
  ([N D F J,N D F G,N O Q R,N A B D,P O R T,N G J K,P E I K,P B D F,N F J M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M J K,k M K A,k A O S,k D L Q,k B L G,k D A L,k E A K,k E G J,k E I O,k I F E,k F F D,k B S O,k L M B,k E I B,k F A K,k E G L,k B T J,k B D L,k D A F,k G M R,k B D E,k B J M,k B D T,k D A E,k B I S,k D O T,k E G D,k M D T,k G L I,k B I M,k F Q F,k E B G,k I M Q,k I B L,k I B R,k F K L,k L L M,k J A T,k J B F,k D B S,k M K F,k A I K,k D K B,k F D K,k A B T,k J K T,k F L R,k D I R,k J B A,k J F Q,k F B M,k L E A,k E J K,k I F I,k D T M,k K M S]), ([P G M O,N D F G,N F I L,N O Q R,P E I L,P L S T,N J L Q,P D F J,P D G J,P B D F,P E L S,N A B D,N I K O],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A S,k B R J,k E G E,k K L M,k G L I,k A O D,k D L L,k I T E,k A O B,k I M Q,k I E R,k D I R,k F K L,k J A S,k J B A,k J B G,k E T D,k L E A,k I Q B,k I F I,k E F L,k F L R,k K M S,k J F Q,k E J K]),
  ([P B D F,P O R T,P E I K,N A B D,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M J K,k M K A,k B R J,k B M G,k E Q T,k I F E,k D E S,k F F D,k L M G,k B S O,k L M B,k B R I,k B L T,k M I S,k D E T,k B T J,k D E G,k B D L,k D A F,k G M R,k B D E,k B L R,k B Q J,k D B E,k B M D,k B D T,k D A E,k B I K,k D O T,k E G D,k F S I,k G L I,k F B A,k G G D,k A D Q,k I S R,k E F B,k M K B,k K L J,k L B B,k D M Q,k E F A,k M K E,k K K T,k L L M,k E I M,k M K G,k G G E,k I T E,k I E Q,k M K I,k F D K,k I E S,k M K F,k E I B,k J E A,k J E K,k K F B,k J B G,k G L T,k G M A,k D D O,k L M F,k E S T,k G Q O]), ([P K Q S,P A F G,N A E I,P J K Q,N G I S],[k A A A,k A A L,k L E M,k I E O,k E R E,k I Q J]),
  ([P O R T,N G I L,N A B D,P E I K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M J K,k M K A,k M K J,k B R J,k E Q T,k I F E,k D E S,k F F D,k B S O,k L M B,k D I J,k D I L,k D I M,k B R I,k M I S,k D E T,k B T J,k B D L,k G D Q,k D A F,k G M R,k G S E,k B D E,k D B E,k B D T,k D A E,k K L Q,k F S I,k G E S,k G S J,k J I L,k J I Q,k B J Q,k D I S,k E T F,k G J I,k M G S,k J K B,k J M B,k E R M,k B L E,k D Q E,k E T T,k F A E,k A E J,k L B M,k L D A,k I F F,k E S T,k M K K,k L M F,k I F J,k L L L,k I D T,k I E J,k E R D,k I Q J]), ([N G J K,P D F M,P L Q S,N D E I,P D F G,N O R T,N K Q R],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A T,k F B J,k B O K,k E R E,k F A B,k F D D,k J G M,k I E T,k K F A,k J L K,k G E R,k J I Q]),
  ([N B D F,N K Q S,N G I L,N A B D,N D E I,N O R T,N I K O],[k A A B,k A A G,k A A I,k A A O,k A A Q,k A A S,k A A T,k D I J,k D I M,k D F Q,k B M G,k E Q T,k F A B,k F E R,k F B F,k J L O,k J M B,k L B F,k L I O,k M G B,k A R I,k L L M,k D A B,k M K M,k G S K,k D O O,k I M O,k G J E,k G J L,k L B O,k F E K]), ([P B E I,P G J K,N K Q S,N G I L,P E I Q,P L Q S,P E I L],[k A A S,k G L F,k D A B,k L B O,k G L K,k F E K]),
  ([P G J K,P B D F,N G I L,N I K O,P B F I,N G J M,N K Q S,P E I Q,P E I L,P E G J],[k A A B,k A A I,k A A O,k A A Q,k A A S,k I D T,k E Q T,k L L M,k M K Q,k I S R,k E F A,k K K T,k G M Q,k G M R,k F A T,k L B O,k D G J,k F E K]), ([N I L Q,P I Q S,N O Q R,P E I L,P D G J,P B D F,P E L S,N A B D,N I K O,P J K Q,P B F I,P E I Q,P G M O,N O Q S,N G I L,P I J Q],[k A A A,k A A S,k F E B,k E R A,k F A T,k L D A,k B S A,k D E R,k F F M,k L G Q,k D G J,k G L K,k G M R,k I S R,k K M T,k M K I,k E G I]),
  ([P L Q S,P D G J,N A B D,P G M O,P B D F,P E I L,P E I Q,P B F I,N O Q R,P E L S,N I K O,P J K Q,N O Q S,N G I L,P I J Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A S,k A A T,k A F L,k B R J,k E Q T,k D A B,k F F D,k M K S,k B T J,k B D Q,k G J E,k G L F,k G M Q,k I F I,k J M D,k I S R,k E G D,k K L M,k D I R,k D L L,k I T F,k I M Q,k I E Q,k F K K,k F B M,k J B A]), ([N K Q S,N G I L,P E I K,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M J K,k M K A,k M K L,k B R J,k D F Q,k D F G,k I F E,k B S O,k F D O,k F E R,k B R I,k D F B,k D F D,k B D L,k B T G,k G D Q,k D B B,k L B F,k B D E,k B D T,k B D K,k B R M,k M G S,k M K O,k A F L,k M K R,k E I M,k F B J,k M K T,k L L M,k G I T,k G K T,k I E J,k J L Q,k I T F,k D I R]),
  ([P J K Q,P B D I,P G M O,N B E I,P J M O,N I K O,P K Q S,N A B D,P F G J],[k A A A,k A A L,k M F M,k I I A,k I E O,k J M I,k E I O,k D I R,k I T F]), ([N G J K,N D F G,P E L S,N B E I,N A B D,N D E F,N O R T,N O Q R,P E I L,P B D F,N I K O,P B F I,N K L S,N J K Q],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A S,k A A T,k D S S,k A F L,k A G L,k E I Q,k F B J,k D A M,k D A Q,k B O K,k D A L,k F D O,k F E G,k F E R,k I F F,k F D B,k L D B,k B T I,k D B B,k D B O,k B S L,k F F L,k L M D,k F S I,k G J I,k G M R,k A D R,k J M D,k E G D,k K L M,k K L O,k K O B,k M K I,k D I R,k D L L,k D M Q,k E G I,k E G K,k I M Q,k I B R,k F K L,k J B A,k J B F,k L E A,k J F I,k E J L])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P B D F,N B E I,P B F I,P K Q S,N G I L,N I K O,P E L S,N K L S,N A B D,N D E F,N O R T,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A S,k A A T,k A F L,k A G K,k D D S,k B R J,k E Q T,k F D O,k F E R,k B R I,k I S R,k L B F,k B L R,k E F A,k F A L,k M L B,k L L R,k M L D,k I A I,k K K T,k D S F,k G M Q,k G M R,k K L I,k L D A,k G M O,k F F L,k F A M,k L M D]), ([P B D I,P D I L,N O Q R,N G I K,P G M O,N K L S,P K Q S,P D I K],[k A A S,k G J D,k G J I,k F A M,k L B M,k L M D,k F F L]),
  ([N B D F,P I M O,N K L S,P E L S,N G J M,P K Q S,N A B D,P F G I,N G I K,P G M O,P D M O,P I O R,P F M O,N D E I,N I K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k D I J,k D I M,k F A L,k J L O,k J M B,k L L R,k M L F,k D I S,k I M O,k G T M,k J I Q,k D O O,k G E S,k G S K,k F B J,k L D B,k L M D,k F F L]), ([P L S T,P K Q S,P B F I,N G I L,N I K O,P E L S,N K L S,N A B D,P B D F,N O R T,P E I L],[k A A S,k G L I,k A G K,k M L E,k A E T]),
  ([N B E I,P B D F,P B F I,P K Q S,N G I L,N I K O,P E L S,N K L S,N A B D,N O R T,P E I L],[k A G K,k M L E,k A E T]), ([N G I L,N A B D,P E I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M J K,k M K A,k M K L,k M L A,k B R J,k B M G,k E Q T,k I F E,k B S O,k E K J,k F A B,k F D O,k F E G,k F E R,k B R I,k F B F,k B D L,k G D Q,k L B F,k B D E,k B L R,k B D T,k F A L,k M L G,k L L R,k M L I,k M L J,k G L E,k F A M,k L B M,k L M D,k F F L]),
  ([N K Q R,N A B E,N F I J,N E L O,P J M O,N F L O,N M R T,P F K L,N I K Q,P I J M],[k A A A,k A A B,k A A K,k A A S,k E S D,k L G T,k B R J,k B I I,k E Q B,k E T G,k B R I,k B J D,k J S Q,k K A M,k B J B,k D J I,k G B O,k G K D,k E B A]), ([P B E I,P B D F,N K L S,P B F I,P E I K,P K Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k A I D,k G L E,k B R J,k G K S,k G M J,k D F O,k L G I,k G L D,k B S O,k D E S,k G L R,k B R I,k D E G,k F K A,k G D Q,k K F O,k B F B,k B D E,k J B Q,k D D K,k D L B,k E D M,k G L I,k G O F,k E T O,k L M A,k L M B,k F E G,k F E R,k L G M,k M L L,k L M D,k F F L,k L L R,k E E R,k L G K,k I R K,k F E S,k F L T,k L L Q,k J F T,k B S S,k E E E]),
  ([P M O Q,P J M O,P B D F,N I L Q,N F I J,P F M O],[k A A S,k L G R,k K O D,k E F Q,k G F S]), ([N I J M,P B D F,P G I L,N F I J],[k A A D,k A A S,k E F Q,k E Q M,k G F S,k B F T,k B F R]),
  ([P J M O,P K Q R,P G I L,N K L S,P B D F,N D E F,N O Q R,N F I L,P I J M,N I K Q],[k A A B,k A A D,k A A I,k A A L,k A A S,k L G M,k K L O,k D B B,k B M M,k F F L,k E B G,k B M L,k L M D,k G O R,k I D O,k I T M,k D M S,k E G I,k F R T,k J R K]), ([P K Q R,N F I L,P G I L,P B D F,P B D I,N K L S,N D E F,P I J M,P E I K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A S,k A A T,k I F F,k L L K,k E G E,k I F E,k B M M,k B S O,k D E S,k F F D,k B T L,k B M L,k G F Q,k D E T,k K L R,k G F T,k E R T,k B S R,k E S M,k L L R,k M L R,k E T F,k F E O,k F E R,k B K D,k G J J,k K M O,k L M B,k B J M,k A R E,k E I B,k G O R,k A Q A,k D K D,k J D A,k F L I]),
  ([N F I L,N B E F,N K L S,P G I L,P B D F,P E I K,P K Q S,P B D I,P I J M],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B F R,k A E T,k D Q A,k E G E,k I F E,k B M M,k B S O,k D E S,k B F T,k M L S,k B M L,k G F Q,k D E T,k E Q R,k E S D,k D B E,k F S F,k G O M,k I D K,k K G M,k A D Q,k I T M,k E D A,k E G I,k G D I,k G D L,k J R K,k L G A,k D M Q,k L M B,k K L J,k F E R]), ([P B D F,P K Q S,P G I L,P B F I,N K L S,P E I K],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A Q,k A A S,k A A T,k A F L,k M L M,k B R J,k G M J,k D F O,k I F E,k B M M,k D E S,k G I S,k A G K,k A G L,k B R I,k M L Q,k D E G,k B M L,k D E T,k A S S,k M L T,k D D K,k B S R,k I D A,k F K R,k G F S,k G M R,k A O F,k D L M,k E F T,k L M A,k L M B,k G M O,k J B E,k F E G,k F E R,k G L S,k L G M,k K A L,k M J F,k E G F,k F O S,k B S S,k E E T,k L L Q,k G M B,k D J S,k K M E,k F B S,k F D A,k L G K,k L G T,k L L R,k L M D,k F F L]),
  ([P K Q R,N M O Q,N K L S,P G L S,P D F J,N F G I,N L S T,P E I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k F E A,k L M D,k B B Q,k B F L,k E Q M,k I F F,k I F E,k L M B,k F F L,k G E F,k B F K,k F E D,k F E G,k L L R,k A K E,k A O I,k E R T,k E S Q,k L G K,k J I K,k J R K,k F E S,k G E Q,k G D I,k L L Q,k E D A,k B S S,k K A O,k E R B]), ([N I K Q,P J M O,P E F J,N M R T,P B F I,N K Q R,P I J M],[k A A A,k A A B,k A A O,k A A Q,k B T F,k E S D,k L G T,k B R J,k L I L,k E T G,k B R I,k D D K,k K A M,k J B E,k G L S])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P F I L,P K Q S,N A B D,P E I K],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k A A T,k M J K,k M K A,k M L K,k B B Q,k I F E,k D E S,k G M R,k D D S,k B M M,k M M A,k G E F,k D E T,k L M A,k L M B,k G M Q,k B M L,k D I J,k D I L,k D I M,k B S R,k F A B,k F E R,k G S G,k A K E,k J L O,k E Q M,k E Q Q,k L G R,k M M B,k M M D,k G J D,k G T B,k D I S,k A Q F,k A Q E]), ([P I K Q,P K Q S,N A B D,P E I K],[k A A D,k A A K,k A A O,k A A Q,k A A S,k A A T,k K G M,k M J K,k M K A,k M L K,k M M E,k I F E,k M M A,k B F R,k D I M,k B F T,k E Q R,k G T B,k I D K,k A Q F,k E D A,k A Q E,k G D L,k D I S,k L G A,k G J D,k L M B,k J L O,k F A B]),
  ([N L S T,N F I L,N I L Q,N K L S,P G L S,P D F J,N F G I,P K Q R,P E I K],[k A A Q,k A A T,k M M B,k L M B,k K O D,k F A B]), ([P K Q S,N A B D,P E I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M J K,k M K A,k M L K,k M M E,k M M F,k B R J,k I F E,k D E S,k B S O,k D D Q,k B M M,k M M A,k B F R,k B R I,k D E T,k B D L,k B S L,k B M L,k D I L,k D I M,k B F T,k B I K,k K L Q,k B D T,k E Q M,k E R T,k E S D,k L L R,k M M G,k G E S,k J I L,k J I Q,k B J Q,k D I S,k E T F,k G J I,k L G M,k J M B,k E T T]),
  ([P L S T,N A B D,N K Q S,N I K O,P E I L,P E L S,P E J K,P G I L,P B F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M D B,k D F Q,k G E S,k B M M,k F S I,k G L I,k G M R,k I D O,k K J K,k K J T,k L F Q,k L G A,k D E S,k K J G,k L J L,k D F B,k J I Q,k B M L,k D O F,k A G L,k B A R,k D M S,k E D A,k D E T,k A M E,k B I K,k D I S,k A D R,k B A Q,k F R T,k A L F,k G D K,k G D L,k D B E,k G J I,k D J M,k A M J,k K E F,k K G S,k J M F,k F K L,k L L M,k D J D,k K G O,k E J S,k K G T,k J G A,k J Q F,k D J F,k J G B,k A S F,k L M I,k E T T,k F E O,k J K K,k K L J,k D I M,k D M Q,k I T E,k J R K,k E G I]), ([P K L Q,N A B D,P E I K],[k A A A,k A A E,k A A O,k A A Q,k A A S,k A A T,k M G B,k M J K,k M K A,k M L K,k M M I,k B B Q,k I F E,k E J M,k B S O,k B D E,k F S B,k G K T,k G M K,k B D L,k A G L,k B D T,k A D R,k M M J,k L M B,k F A B,k F E R,k J L O,k K L J,k D I M,k D M Q,k M K E]),
  ([P Q S T,P L Q S,N L S T],[k D G L,k D G J]), ([P B D F,P J M O,P B F I,P L Q S,N D E I,P G I L,P E I L,P E I Q,P M O Q,P F M O],[k A A A,k A A B,k A A D,k A A I,k A A L,k G M J,k D B B,k M L O,k B M K,k G L F,k G M Q,k G O O,k I D M,k B M J,k A G K,k K L O,k I T M,k D M S,k D S K,k E G I,k F R S,k J R K]),
  ([N A B D,P E I K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M J K,k M K A,k M L K,k M M I,k M M K,k B B Q,k B R J,k D F G,k I F E,k B S O,k L L M,k B R I,k D F D,k B D L,k B T G,k G D Q,k B D E,k B D T,k B D K,k M M J,k L M B,k M M L,k F A B,k F E R,k F F M,k M M M,k D I J,k D I M,k G S G,k J M B,k E Q M,k G T O,k L G R,k D I S,k G J E]), ([N E I J,N K L Q,P E I L,P I L Q,P A B D,N L S T,N F I L,N B D F,N A E I,N D E I,P F G J],[k A A G,k A A I,k A A K,k A A Q,k A A T,k J G M,k I F I,k D E S,k D Q M,k E T M,k D E T,k K L M,k K L Q,k F D O,k D R A,k L L T,k L M B,k K K J,k J Q J,k F I F]),
  ([P L Q S,N L S T,N I K O,N F I K,N D E L,N B D F,P E I L,P I L Q,P A B D,N D E I,P J M O,P E F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k F S G,k K G O,k I B D,k B R J,k I K T,k I F I,k D B B,k F F D,k F G E,k B T J,k E D A,k I D M,k E I I,k L B F,k I O I,k D R F,k J I O,k E R D,k M M Q,k I E K,k I E Q,k L M B,k F B M,k F D O,k J I I,k K L I,k D Q M]), ([N L S T,N F I K,P J M O,P E I K,N B D F,P I L Q,P E F I],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A T A,k M M O,k E R S,k D B B,k I F E,k I D A,k F G G,k B D E,k K L J,k B D R,k B E A,k D Q T,k B D Q,k F G T,k J I L,k M M R,k B J S,k L L M,k F S B,k I E J,k D O D,k I Q G,k D R R,k J O M,k F I D,k B E E,k K J F,k L J I,k L M B,k E T J]),
  ([N E I J,N F I L,P E I L,P I L Q,P J K Q,N D E S,N D E Q,N B D F,N D E I,P F G J,P A B D,N A E I],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A T,k J G M,k I Q G,k D Q M,k D R S,k K L M,k J O M,k J Q S,k F D O,k L L M,k L M F,k I F J]), ([N B D F,P B F I,P J M O,P I L Q,P E I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M M O,k B R J,k G M J,k A E S,k D B B,k D B D,k I F E,k F F D,k F G G,k B R I,k D Q O,k D S I,k B S R,k B T J,k E E D,k B S K,k B D R,k I F I,k I F F,k B D Q,k F G T,k J I K,k D O R,k K L J,k M M S,k D Q T,k F S I,k F T G,k K J K,k K K A,k K K K,k J I L,k F G F,k F I E,k F I F,k E S T,k E D A,k I D O,k E I I,k L B F,k I O I,k D R F,k J I O,k E R D,k M M T,k I E J,k I E O,k I E R,k L L M,k D B S,k I F J,k F B M,k L M F,k J I I,k F D O,k D Q M,k K L I]),
  ([P A E I,P I L Q,P E I K],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k M M O,k B R J,k F G G,k B R I,k E E D,k F S B,k F S G,k L L M]), ([P F I L,P L Q S,P I L Q,P A B D,P E I L,P E F L,P I J M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k B J A,k I B D,k I K T,k D G F,k F F R,k F F D,k B I T,k I L B,k E B A,k B T J,k F R F,k D D K,k I M T,k I D D,k D R O,k K M I,k J Q Q,k F E R,k F I F,k L L T,k K K F])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N K L Q,P I J M,P E I K,P I L Q,P D J K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A T,k M M O,k B S L,k M O B,k I F E,k L L M,k D E S,k F F D,k B D K,k I F F,k D O I,k D E T,k B T J,k B D Q,k I F I,k I F J,k K G A,k K G O,k B S R,k F G T,k E T M,k F D F,k F F T,k F G E,k J I E,k E D A,k M O D,k I D M,k B I I,k E A A,k E G D,k E I I,k L B G,k I O G,k I O I,k M O A,k D R G,k F B R,k F E R,k K L B,k L L T,k L M F,k D Q L,k K K J,k J I J,k F I F,k E R K,k J Q M]), ([N E I J,P I L Q,P E I K],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M M O,k M O B,k B R J,k I F E,k D E S,k D O B,k D O I,k I Q G,k B R I,k D E T,k D R S,k B S R,k M O E,k I I L,k J O M,k K D S,k F I D,k F I E,k F F S,k K J F,k K K A,k E B A,k L M B,k I A S,k F E R,k E F T,k M M S,k I O G]),
  ([N B D F,P J M O,P I L Q,P E I K],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k M M O,k M O A,k M O B,k M O F,k A F M,k E A B,k D O I,k I E J,k J R I,k D R Q,k B D R,k L L M,k B D Q,k F Q M,k M O D,k F G T,k D M E,k J I Q]), ([P J M O,P I L Q,P E I K],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A Q,k M M O,k M O B,k M O F,k M O G,k I F E,k D O I,k I E J,k J R I,k I O G,k B D R,k B S L,k L L M,k E G A,k E G E,k B D Q,k B I O,k I B D,k M O D,k F G T,k B I T,k J I Q,k F R F,k D R L,k I M T]),
  ([P I L Q,P E I K],[k A A A,k A A B,k A A D,k A A Q,k A A T,k M O F,k M O I,k D E S,k I E J,k E K E,k F A F,k I E M,k M O E,k A R R]), ([N G I L,P G M O,P A B D,P E I L,N J M Q,P K O Q,N I K O,N J M O,N A E I,N I L Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k M D B,k B O Q,k D O F,k E I K,k L B T,k L D A,k B R J,k F A O,k D A L,k B E A,k F E R,k I O I,k F E O,k B R I,k B O O,k B D T,k D F J,k D R I,k I F S,k L L R,k L M J,k B L R,k B O D,k F I A,k D F I,k F E S,k F Q L,k J Q L,k J K O,k F I F,k D M D,k K K I,k L D I]),
  ([P K L S,P G I K,P A B D,P E J K],[k A A A,k A A B,k A A D,k A A K,k B R J,k K G Q,k B R I,k F G E,k I D I,k E D A]), ([N F I L,N A E I,P E I L,P E J K,N I K O,N J M O,P A B D,N I L Q,N D E L,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L Q M,k D O F,k E L G,k B R J,k D A L,k D D E,k D E S,k E T F,k F B R,k F E R,k F F D,k A S S,k B R I,k F E T,k K O A,k B T J,k D B Q,k B I K,k I B T,k I F D,k K L D,k B O M,k E R T,k D Q L,k B O D,k J I J,k B G R,k E R M,k M O K,k G S G,k E Q Q,k M O L,k L M B,k I D O,k K J K,k E D A,k F G F]),
  ([N K L S,P F I L,P L Q S,N B D F,P A B D,N J M O,P E I L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k A A T,k L Q M,k D D E,k D E S,k E A M,k F E R,k L L B,k F E T,k L L D,k L M B,k D D G,k A J I,k G S R,k K J K,k K K K,k J A R,k D Q O,k D Q Q,k D Q R,k F G F,k F I F,k B F K,k K K S,k I J J,k E D A,k J Q K,k B F L,k I I J,k I D O,k M I S,k B M A,k F E O,k F B A,k K Q K]), ([N A E I,N B D F,P E I K,N J M O],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M M O,k M O J,k B B Q,k D O I,k D A L,k I F E,k D D E,k D E S,k F B R,k F F D,k D A D,k B E A,k F E T,k D E T,k L L D,k D B Q,k B D T,k I F D,k B O I,k B O M,k F I A,k B O D,k M O M,k M O O,k I G S,k M O L,k D Q L,k E Q Q,k F A L,k L B D,k G S L,k G S G,k B G S,k L B Q,k E R M,k M O K]),
  ([P A E I,P O R T,P E I K],[k A A A,k A A B,k A A I,k A A K,k A A Q,k A A S,k M M O,k B R J,k F G G,k B R I,k E E D,k F S D,k F S I,k L M B]), ([N K L S,N J M O,N I L Q,N I K O,P A B D,P B D F,P F I L,P E I L],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A Q,k A A S,k A A T,k D E S,k E K E,k F E R,k F F D,k L L D,k L M B,k B T J,k A R R,k I B G,k K J I,k K J K,k K T T,k F G A,k F G F,k F I I,k E B E,k J I E,k E D A,k E E T,k I D O,k M I S,k B M D,k F A S,k F E O,k F B A,k I D E,k K Q K]),
  ([N J M O,P E I K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A T,k L Q M,k M M O,k M O J,k B R J,k I F E,k D D E,k D E S,k F E R,k F F D,k F G G,k B R I,k F E T,k M O R,k B T J,k E E D,k I F D,k M O Q,k I O G,k E F T,k E G D,k M O S,k I A T,k I I O,k K F S,k E B A,k F F T]), ([P K L S,P E I K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k M D B,k M K A,k M O J,k M O T,k B B Q,k B R J,k I E K,k I I O,k I F E,k F G G,k D B B,k D B D,k K G D,k K G Q,k K J D,k M O L,k B R I,k E D M,k B S R,k F F T,k F G E,k F G S,k F A L,k L B B,k F S D,k L G R,k E B A,k E D F,k I Q G,k I A T,k I E A,k D R R,k E F T,k E R D,k F Q Q,k I O G,k J G M,k D Q M,k K L I,k B R B,k F D K,k I F O,k L M J,k J K M,k F D R,k D M I,k I L M]),
  ([P M O Q,P L Q R,P I M O,P A B D,N A E I,N I L Q,P L S T,N D I J,P J M O],[k A A A,k A A B,k A A G,k A A S,k A A T,k L G R,k D M E,k F Q O,k J O J,k D S D,k I S D,k I S E,k K F B,k I R O,k F S O]), ([N D I L,P D F G,N O Q R,N I L Q,P D G O],[k A A I,k J O G,k J L T,k E R O])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P L S T,P B F J,P A B D,N O Q R,N I L Q,N D E I,N D E L,N B D F,P I M O,N A E I,P J M O,P J O Q,P B F I,P E I L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A S,k B R J,k J I Q,k B T I,k D B B,k G M R,k K J K,k E S J,k F G F,k M Q B,k E D A,k F D K,k I D O,k K L M,k E I I,k L B F,k D Q M,k I O I,k D R F,k J I O,k E R D,k J G M,k J I I,k I E R,k L E A,k D R K,k M Q D,k F J B,k F Q O,k I T A,k I Q D,k D J T]), ([N B D I,N F I K,N D E L,P A B D,N K L S,N L S T,N I L Q,P J M O,N I K O],[k A A A,k A A B,k A A G,k A A K,k A A Q,k A A S,k A A T,k D R M,k E R T,k E S A,k K L J,k J I Q,k D A D,k D E S,k L L R,k D R L,k M M L,k L M A,k L G R,k E T G,k F F L,k F F M,k L I D,k L M D,k D F D,k E S D,k J M R,k J Q O,k K K M,k F I F]),
  ([P E F I,N A E I,N B D F,P E I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A S S,k M M O,k M O J,k M O Q,k M Q A,k B R J,k I A R,k D O I,k I F E,k I D A,k F G G,k D A D,k D B B,k D B D,k B R I,k D Q O,k B E A,k D R B,k B K S,k B S R,k B D T,k F I A,k J I K,k B I L,k D T S,k E R T,k K L J,k E S M,k L L R,k D Q T,k J I L,k B J S,k E A E,k E T I,k M Q E,k L M B,k M M L,k M Q F,k E K J,k F J B,k J O F,k J O J,k E T R,k F F L,k L M D,k E S T,k I E O,k J O I,k I Q G,k D R R]), ([N E F I,N B D F,N I K O,N D I J,P J M O,N D E I],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A J S,k B R J,k A F B,k A F Q,k D Q O,k B R I,k D R L,k D R M,k I I M,k K M I,k J I D,k D D K,k I D D]),
  ([N B D F,P E I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M M O,k M O J,k M O T,k M Q A,k B R J,k D F G,k I F E,k A B B,k F G G,k D A D,k B S O,k B R I,k E E D,k B D L,k F K A,k B D T,k F I A,k J I Q,k M Q I,k I A R,k M Q G,k D Q O,k F S A,k F S I,k J I K,k D S Q,k M M L,k E R T,k M Q F,k L G R,k L L R,k F I T,k F F M,k F F L,k D F D,k L M D,k F S F,k E J Q]), ([P A E I,P J M R,N K Q R,P E I K,P K Q S],[k A A A,k A A B,k A A K,k M M O,k F S F,k F S A,k F G G,k L G T,k E D M]),
  ([P E F I,N K Q R,P K Q S,P E I K,N M R T,N D F K],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A S S,k M M I,k M O T,k M Q J,k I A R,k I F E,k I D A,k D B D,k J L A,k B S R,k E K F,k M Q K,k I O G,k E F Q,k E F T,k L G T,k I B B]), ([N E F S,P I J M,N K Q R,N M R T,P E I K,P K Q S],[k A A K,k A A O,k A A Q,k A A S,k M M O,k M O T,k M Q A,k K F T,k K G G,k B S O,k L G T,k K F O,k E K F,k F G R,k J K M]),
  ([P I J M,N K Q R,P K Q S,N E F I,N M R T,P E I K],[k A A A,k A A B,k A A K,k A A O,k A A Q,k D F M,k M M I,k M O T,k M Q A,k M Q M,k D E G,k F F T,k D D K,k E B A,k I I R,k K M I,k E K D,k I D D,k J I E]), ([N L S T,N M O Q,P E I K,P Q R T],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k A A T,k M M O,k M O J,k M Q A,k M Q J,k D F G,k D E S,k A B B,k D A D,k B S O,k E T O,k L M D,k L M A,k M M L,k B D L,k F K A,k F I Q,k F F M,k B D T,k D F D,k F I A,k M Q L,k M Q O,k B L M,k D S Q,k E I E,k B L L,k F S A,k I E O,k I O I,k F B J,k D R F,k J I O]),
  ([N I J M,P L S T,P F L S,P A B D,N E F I,N D I J,N D E I],[k A A A,k A A B,k D R L,k E D M,k I M T,k J R I,k F R G]), ([P L S T,N M Q R,N D I J,N D E I,P A B D,P J M O,N I L Q,P B D F,P E I L],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k L Q M,k M D B,k F F E,k D B B,k F S I,k K J I,k D G O,k B T K,k I O G,k F G A,k D E K,k E G D,k D D K,k B J D,k I B G,k B J B,k E B A,k M Q R,k K M I,k I D D,k J I E,k J R I,k D R R,k I Q G]),
  ([N M O Q,N O Q R,P E I K],[k A A A,k A A B,k A A I,k A A K,k A A S,k A A T,k F E F,k F E O,k F F L,k M M O,k M O J,k M Q J,k D G Q,k B T I,k M Q Q,k F G G,k E E B,k K J S,k M Q S,k F I B,k J I Q]), ([N O Q R,P E I K],[k A A A,k A A B,k A A I,k A A K,k A A Q,k A A S,k A A T,k M M O,k M O J,k M O T,k M Q A,k M Q J,k M Q T,k D G Q,k F G G,k B S O,k L G R,k E E D,k B D L,k B D T,k F I A,k J I Q,k D R L,k M Q S,k F J B,k L M B,k J O J,k E K J]),
  ([P E I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A S,k M M O,k M Q A,k M R A,k B R J,k I F E,k B S O,k L L R,k B R I,k B D L,k K F O,k F A L,k B D T,k F G R,k L E D,k F I A,k E E R,k J I M,k K G S,k D R E,k F G E,k F I S,k E D A,k E J E,k B A S,k I E F]), ([P E I L,P O Q R,P B D F,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k A B B,k F G I,k B T S,k F F D,k F K D,k E D S,k E E A,k D G D,k B T J,k A I E,k J A B,k I J J,k I L R,k B T B,k B I E,k D T I,k E G S,k E K A,k F E I,k K G G,k I D A,k K S O,k K T F,k F F T,k F I L,k F I R,k E B A,k J I E,k E G D,k I B J,k F Q S,k I B F,k E G G,k I R E,k L J R,k D S B,k J O S,k J Q T,k K K G,k F I F])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P O Q R,N L S T,P A B D,P I J M,P J M O,P B D F],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k M R D,k D A L,k D B B,k E E D,k E O I,k D B O,k F G K,k G A Q,k K I S,k I S K,k I Q M,k E E G,k E E K,k K I O,k B E I,k L L R,k F G R,k E E R]), ([P E F J,N O R T,P A B D,P B D F,P I J O,N E I L],[k A A B,k A A I,k A A L,k A A O,k J R Q,k J T S,k E G J,k E T J,k I Q O,k G A J]),
  ([P A I J,P J M R,N E I S,P A F I,P I J M,P A B D,N D F K,N L S T,N K L S,N O Q R,P F J K,P J M O],[k A A A,k A A B,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k A E K,k E Q I,k G A G,k A E O,k F T T,k D F G,k B E A,k L I G,k B B R,k A E M,k F G R,k E T T,k F F L,k G A K,k L L M,k J R Q,k A E D,k F T I,k A L L,k L M D,k B S Q,k M M L,k A D T,k B K R,k E G T,k E J Q,k F F M,k D F D,k F R D,k F T E,k E B J,k E L A,k F F Q]), ([P E F I,N E F J,P J M O,N E I S,P A B D],[k A A I,k A A K,k A A S,k F F Q,k K I D,k E B G,k K L O]),
  ([N G J M,P G J K,P A B D,N E F G,N E G J],[k A A B,k A A K,k E K M,k E D F,k F S S,k I M M]), ([N K L S,N E I L,P A B D,P J M O,N L S T,P I J M,P B D F],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k E T O,k B S F,k M R E,k B D O,k D T B,k E E D,k K A B,k D B B,k L M B,k D E S,k F F D,k F I Q,k A F E,k F G J,k F G K,k I O L,k I O O,k E K J,k E O M,k F D O,k M R F,k L M A,k B T J,k F J B,k F T Q,k E L I,k M R I,k E Q B,k B M F,k A K A,k A T E,k A T J,k E L E,k M R G,k B Q O,k F F O,k I Q M,k E K K,k E E G,k K E A,k L L M,k F T F,k J O J,k K D F,k F F L,k L M D,k F B J,k J R G,k M R J,k L B F,k B B D,k F S Q,k E D I,k I M M]),
  ([N E I L,N L S T,P J M O,P A B D,P I J M,P B D F],[k A A A,k A A B,k A A I,k A A K,k A A L,k M R K,k E E D,k D B B,k G A A,k F G K,k I Q M,k K I O,k E E G]), ([P D E F,N D E I,P A B D,P J M O,P E J K,N L S T,N O Q R,P I J M,N D I J,N D E Q,N D E L],[k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k M R B,k A J T,k A K M,k F F O,k F F T,k D F G,k E D S,k K E A,k E K K,k K G D,k L S I,k I J J,k L L M,k L G R,k M M L,k F F L,k F F M,k L M D,k D F D,k K G E,k F B J,k J R B,k M G S,k F S Q,k K F Q,k I M M,k E D A]),
  ([P E G I,P G I L,N K Q R,P A B D,N D I J,P J M O,N D E F,P B D F,P L Q R,P E I L],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k B B E,k D D M,k I D L,k D G G,k A B B,k F G I,k D B B,k D B D,k D F A,k F R K,k I D O,k F F D,k E O G,k I E I,k D D K,k F K D,k E D R,k E D S,k I M L,k M M L,k B S T,k I E G,k J A G,k L G S,k I J J,k E E T,k E F I,k B Q Q,k F F M,k E B B,k I A D,k K T B,k B F R,k A T D,k I B I,k E A O,k F I R,k F Q S,k I D E,k K M D,k I M J,k D R F,k D R J,k J G T,k A Q I,k F B J,k F J B,k J O B,k A G D,k D R R]), ([N E G I,P E F I,P J M O,N D E F,P A B D,N G I K,P F J K],[k A A I,k A A K,k A A S,k E D B,k J R D,k F G E,k E B G,k K G K,k K L O]),
  ([N F I L,N L S T,P B D F,P J M O,N D I J,P A B D,P I J M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k M R E,k M R L,k E A B,k E G E,k E L F,k K L O,k A B B,k D B B,k D B D,k F F D,k B B R,k F G I,k A F L,k I O G,k I O Q,k F F Q,k F K D,k B T J,k E D R,k F J B,k E B G,k I T E,k F T L,k M K E,k A O S,k E G I,k L L M,k E I B,k F Q T,k I B M,k J R D,k F S G,k L M B,k E J S,k K M T,k K O D,k F D O,k F F L,k K L M,k L M D,k D M K,k F B J,k M R O,k I A I,k E Q S,k L B F,k F I G,k E F A]), ([P G J K,N G J M,N A E F,P A B D,P F G J,N D E I],[k A A B,k M R B,k I A I,k J G T,k I M J,k D R F]),
  ([P L Q S,P J K Q,P A B D,P F J K,N D F L,P E F L,P I K O,P J M O,N D E F,N B F I,P F I L,N L S T],[k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k M M L,k D B B,k D F G,k I J J,k D E S,k B I B,k D T S,k E B B,k M G K,k F Q S,k I B D,k F F M,k L I E,k D F D,k I D E,k I B Q,k J O B,k I Q E,k D R R]), ([P K L Q,N A E F,P A B D,P B D F,N B E I,N D E Q],[k A A B,k A A L,k M K E,k J O M,k I Q E,k D R S]),
  ([P K Q R,P D J K,P E F I,P F I S,P A B D,P Q R T,P I K Q,N L S T],[k A A B,k A A K,k L K T,k L M D,k K K E,k J Q R,k F I F]), ([N E F J,N A E F,P A B D,P J M O,N J K Q,N D I J,N D E F,P B D F,P L Q R,P E I L,P F I S,P Q R T,N L S T],[k A A I,k A A K,k A A L,k A A O,k A A Q,k M R B,k D M O,k I Q E,k F G I,k D R S,k E D S,k E D T,k I J J,k I K B,k D M M,k M R Q,k M S B,k F B J,k M R O,k L B F,k M G S,k M R S,k A S L])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N L S T,N D I J,P J M O,P A B D,P B D F,P I J M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k A B E,k M R E,k M R L,k M R R,k A B B,k D B B,k D E S,k B E A,k F G I,k B J D,k F I J,k F K R,k F K D,k B D T,k A L G,k E D R,k E D S,k B J B,k A O F,k F I A,k E E G,k I J J,k I K B,k L J K,k F I R,k E G I,k B I E,k B E E,k F I D,k M R M,k E B A,k A T D,k F Q S,k M R Q,k M S A,k L L M,k I B D,k M G K,k M R T,k L I E,k F F L,k M S D,k I B M,k L M D,k F B J,k M R O,k B F S,k L B F,k A O A,k M R S,k E F A]), ([P E F J,P F J K,P B D F,P L S T,P A B D],[k A A B,k A A E,k A A I,k A A S,k A A T,k M R B,k B A A,k J R Q,k F F D,k A S T,k F S I,k B T J,k I B G,k I O G,k E G D]),
  ([P E F I,N E F J,P J M O,P L S T,P A B D],[k A A I,k A A K,k A A S,k F F Q,k I B G,k E B G,k K L O]), ([N E F I,N F I J,P A B D,P L S T],[k A A E,k A A I,k A A K,k A A S,k A A T,k E B A,k E L F,k F F D,k F G A,k F T G,k B T J,k K J I,k I O L,k E E B]),
  ([P E F I,P L S T,P I J M,P A B D,P B D F,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A B E,k B S F,k M S G,k B R J,k I L D,k F F Q,k D B B,k I B G,k M S F,k D Q A,k E G E,k B K A,k E G I,k E S Q,k A B T,k I O G,k F I O,k I Q O,k L L R,k F L R,k F S I,k A E Q,k F T T,k G A F,k G A G,k E T I,k J F O,k L L M,k K R I,k G A I,k E I D,k E B T,k F F M,k K D A,k G A O]), ([P L S T,P B D F,P I J M,P A B D,P J M O],[k A A A,k A A I,k A A K,k A A O,k A A Q,k A A S,k M R B,k M S J,k E L F,k M S I,k F T G,k B I E,k I O L,k I J J,k E D S]),
  ([P B D F,P J M O,P A B D,P I J M],[k A A A,k A A K,k M R B,k M S K,k M R L,k M S E,k F G I,k J I A]), ([N E F I,N B E F],[k A A O,k A A Q,k M R B,k A G O,k D S J,k D S S,k I J J]),
  ([N G J K,P D J K,N D E L,N I L T,P I K Q,P L Q R,N E S T,N M O Q,P I K O],[k A A G,k A A L,k F B G,k I L R,k F F L,k K K M,k L K G,k J M S,k F B J]), ([P F G I,N D G J,N F I O,P J M O,N B D F,N B D I],[k A A I,k A A S,k D Q S,k A M L,k A F T,k D R F,k K M D,k L B F,k D Q L,k G S G]),
  ([P F I L,N D E I,P J M O,P A B D,P I J M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k M S L,k E E D,k A B B,k D B B,k D E S,k E D R,k E D S,k E D T,k E E A,k A E S,k B E A,k F K D,k I J J,k L J K,k B T B,k M S M,k B D T,k J A G,k D Q Q,k B E E,k I B J,k K G K,k F I A,k A O M,k F Q E,k J Q G,k F I D,k F G E,k A O L,k F I F,k J O L,k E D A,k F J B,k K K D,k L G R,k L I E,k I D R,k A G D,k D R R,k M S O,k J G T,k M S Q,k K L E,k D L Q,k J G S,k E S Q,k I L R,k F F L,k K K M,k L K G,k J M S,k E S T]), ([P L Q R,P J K Q,P A B D,P Q R T,N D E L,P G I L,P G J K,P E J K,N M O Q,N L S T],[k A A A,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k D G I,k I K G,k D B K,k D F G,k D G J,k D E R,k F F M,k L G Q,k D F D,k I E D,k K G R,k F G E,k E D A,k F R K,k I Q F,k D R R,k J M S,k J Q S,k K K M,k F I F]),
  ([P L Q S,P I L Q,P G I L,P A B D,P E I L],[k A A D,k A A K,k I D M,k K G O,k E D A,k F G E]), ([P I L Q,N M O Q,P E J K,P I Q S,P G I L,P A B D,P E I L],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k B M K,k M S T,k B T S,k L L M,k D G B,k K E G,k F F M,k F G D,k I D S,k E D A]),
  ([N M O Q,P G I L,P A B D,P G J K,P E J K,P I K Q,N L S T,N F J K,P I K O,P E I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k F G I,k E S Q,k L J K,k B E A,k D E S,k E D R,k D E R,k I L R,k M T A,k B D T,k F F L,k L G Q,k L I E,k F I A,k M S S,k E S T,k L K G,k L K T,k L M D,k B E B,k I E A,k K G Q,k B E G,k F G E,k F I F,k E D A,k J Q R,k F R K,k D R R,k I Q F]), ([P G I L,P G J K,P A B D,P E J K,P E I L,P I K M,P I K Q,N L S T,N F J K,P I K O],[k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M T B,k L J K,k B E A,k D E S,k B E E,k D E T,k F I D,k D B E,k L G S,k M S T,k L L M,k I D T,k J O M,k K E G,k D R R,k A L E,k I Q F,k E D A,k F R J])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P G J K,N D E I,P I J M,P J M O,P A B D,N L S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k M R B,k M S L,k M S R,k E E D,k D B B,k F F D,k B B R,k E D R,k E D S,k E D T,k J G T,k K K T,k K L O,k B T J,k A L J,k B G L,k D Q T,k E E G,k E R M,k J G S,k E S Q,k M T D,k I L R,k E I I,k L B F,k M G S,k D R F,k I D T,k I E A,k I O I,k L L M,k F S G,k L B O,k L D A,k E S T,k F F L,k L M D]), ([N D E I,N L S T,P A B D,P I J M,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M R B,k M S L,k M S R,k M T E,k E E D,k D B D,k B B R,k E D S,k K L A,k E R E,k F B G,k K L Q,k L J K,k J G M,k I L R,k D R A,k D Q M,k K L M,k F D K,k F D O,k L G R,k L K F,k L K L,k L K S,k L M B,k B D R,k I F I,k B E B,k B E F,k B E G,k L T A,k F I F,k E T M,k J Q J]),
  ([P M O Q,P I L Q,P J M O,P A B D,N L S T,P I J M],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k G A G,k I J B,k M S L,k M T F,k D A L,k D B B,k F F D,k I Q M,k A E S,k A F G,k F G I,k F G J,k F G K,k I O O,k B T J,k E E G,k E E L,k D S I,k F J A,k K E R,k K I O,k K E L,k L L M,k L M B,k F T M,k K I R,k F D O,k E M G,k L B F,k K L M,k L D D,k F G B,k D Q M,k E D F,k J J B,k J R R,k E R D]), ([P E J K,P K Q S,N M O Q,N F J K,N E I S,N L S T],[k A A B,k A A G,k A A L,k K I Q,k K I O,k E S Q,k E S T,k L L R,k L M D,k F F L]),
  ([P L Q S,P I L Q,P A B D,N M O Q,N F J K,N E I S,N L S T,P A B I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A A T,k M M L,k I K T,k E S R,k D E S,k F F M,k B S L,k D E T,k D F D,k D B E,k M T I,k D T D,k E E G,k A F I,k I Q M,k F J E,k A E O,k G A D,k G A L,k E K D]), ([P K L Q,N E I Q,P A B D],[k A A A,k A A B,k A A K,k A A L,k F T T,k K E R,k I Q M,k E E I]),
  ([P A I J,N F J O,N L S T,P I J O],[k A A A,k A A B,k A A O,k A A Q,k G A A,k G A J,k L M B,k E T J]), ([N M O Q,P E J K,N F J K,N E I S,N L S T,N Q S T],[k A A L,k M T I,k F F M,k E S R,k D F D]),
  ([N L S T,P J M O,P A B D,P I J M],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B S F,k M S L,k M T F,k D B B,k A E S,k A F G,k F G I,k F G J,k F G K,k I S M,k F J B,k M T K,k M R I,k J M E,k L L M,k J R Q,k J T S,k M M L,k M T L,k I Q M,k A M A,k E E G,k E E S,k M T M,k K D I,k M T G]), ([P G M O,N D I L,P F G J,N B D F,P M O Q,N J L Q,N F I L],[k A A I,k L D D,k K L M,k J J B,k D Q M]),
  ([N E I S,N F J K,P G O Q,P E J K,N Q S T,N B D F,P M O Q,P A B D,P J M O,P L S T,P E J L],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k A T T,k D G K,k B E I,k A B B,k D B B,k D B D,k K I S,k B E A,k F F D,k A S T,k D G M,k F G R,k A B A,k F K I,k B F G,k D O I,k E E D,k K A B,k B T J,k I B G,k K I R,k A M G,k A D J,k I O O,k E E S,k F Q O,k F T O,k E M G,k L B F,k F G B,k E D F,k J R R,k E R D,k M T Q,k B B M,k E R M,k F D O,k K I M,k J E D,k L M F,k D T M,k K I Q,k K O F]), ([P E I L,P I L Q,P J M O,P L S T,N B D F,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k A A T,k L Q M,k M D B,k M R B,k I F I,k A E S,k F G I,k D B B,k F S I,k K J K,k K K A,k K K K,k F F D,k D G O,k B B R,k M S M,k F G F,k F I E,k F I F,k B T J,k D E K,k I B G,k E D A,k D D O,k K L O,k I D O,k D Q T,k E I I,k L B F,k J G S,k I O I,k E S T,k D R F,k M M T,k J G T,k E R D]),
  ([P Q S T,P M O Q,P A B D,P L Q S,N E I T,P I L Q],[k A A E,k A A I,k A A K,k A A T,k K J Q,k G A O,k F F D,k I R S,k B T J,k J M T,k I S G,k D S D]), ([P M O Q,P J M O,P A B D,P I J M],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k G A G,k I J B,k I L L,k L G R,k M S L,k M T O,k A B B,k D A L,k D B B,k I Q M,k D A F,k M S I,k M T S,k E E G,k E E L,k D A E,k M S G,k D T B,k E E D,k J R Q,k F K G,k F G J,k F G L,k K E R,k L L M,k M T T,k F D T,k M T R]),
  ([P E I L,N B D F,P A B D,P L S T,P I M O,P J M O],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M R B,k M T S,k B T I,k A E S,k F G I,k D B B,k F S I,k K J R,k K J S,k K K K,k M S M,k E D S,k I R F,k F G Q,k F I B,k F I F,k I B G,k M S G,k E E G,k J Q T,k E A A,k K L O,k A T R,k D S B,k D Q T,k I D A,k I L R,k J G S,k B J S,k E A E,k E T I,k M Q E]), ([P G O R,P L S T,P A B D,N E I T,P I J O,N G J L,N G J R],[k A A I,k A A K,k A A O,k B Q D,k B R T,k L E A,k G A J,k K J O,k I Q M,k E E L])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P J M O,P A B D,P I J M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M D B,k B S F,k M S L,k M T O,k O A A,k B R J,k A B B,k D B B,k D B D,k D F G,k F F D,k B S E,k A E S,k D A F,k D E O,k A B A,k D F F,k B T J,k O A B,k M S M,k D A E,k D O G,k D T A,k E E B,k I B G,k M S G,k A D J,k A F E,k F K G,k F G J,k F G L,k I O O,k K L Q,k J R Q,k F Q O,k F J D,k M T K,k F T O,k D R A,k E S Q,k L L M,k E M G,k L B F,k J R A,k L L R,k F G B,k B K B,k F D K,k E D F,k E T L,k K L M,k J R R,k K I I,k D Q M,k E I M,k E R D,k J L T,k J J B,k E R O,k O A D,k E D L,k K D E,k K I L,k F F M,k G A O,k K J Q,k A E Q,k I R S,k I Q Q,k J M Q,k D R K]), ([N E I L,P L S T,N J M O,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k I L D,k E E D,k D A L,k D D E,k D E S,k E Q A,k E T F,k F B R,k F E R,k F F D,k F G J,k F G K,k F G L,k I O B,k I O L,k I O O,k D D D,k F E T,k D E T,k F G O,k B T J,k D B Q,k M T K,k K I S,k F L R,k F T A,k F T G,k F T O,k E E L,k J S E,k B O M,k L L L,k J E S,k M S I,k K L D,k E M G,k L B G,k B E I,k E L K,k B O D,k E E S,k F F Q,k F G B,k F G R,k E A O,k E D G,k E E R,k J R M,k L L R,k F E O,k K D I,k K J A,k M T T,k F F A,k L M F,k K M J,k K I K]),
  ([P L S T,P A B D,N J M O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M R B,k O A F,k D D E,k D E S,k E K E,k F B R,k F E R,k F F D,k L L B,k F G I,k F S I,k K J I,k K J K,k K K A,k K K K,k F E T,k D E T,k L L D,k B T J,k E D R,k E D S,k I R F,k F G A,k F G F,k F I E,k F I F,k A R R,k B O I,k I J G,k E D A,k J Q T,k J O M,k E B B,k I D O,k D S B,k L L L,k I B G,k E I I,k L B G,k I L R,k E G D,k K K T,k I O I,k F E O,k I O G,k D R G,k L G S,k D Q L,k I F I,k I F J,k J G R,k D D O,k L M F,k E R K,k J Q M]), ([P A B D,P I J M],[k A A A,k A A B,k A A K,k A A Q,k A A T,k M R B,k O A E,k D E S,k E K E,k E Q A,k E T F,k F E R,k O A G,k L L D,k L M B,k A R R,k B E L,k B J R,k I I O,k J Q R,k K G D,k K I O,k K S K,k F I F,k F F T,k F G K,k E B A,k E D S,k K K E,k L K S]),
  ([N J M O,N D E F,P B D F,P F J K,P I K O,N L S T],[k A A B,k A A D,k A A O,k A A Q,k A A T,k I J J,k D E S,k F B R,k F E R,k B I B,k L L D,k L K S,k L M B,k B O I,k K S B,k K S K,k I G S,k L E L,k G G D,k E A O,k B O B,k D L M,k I A G,k B O A,k E E T,k F Q B]), ([N F G J,P F G S,P B D F,P E F I,P J M O,P I J M,N D E I,P K L S,N E F J],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k A J T,k A S L,k E R E,k D E S,k E D Q,k E D R,k E E A,k E A O,k E B G,k M G S,k L F B,k L F D,k I A T,k B T B,k K L O,k I A D,k I B J,k G F S,k E E T,k K L E,k E G G,k G F K,k G F L,k G F M,k B M R,k I K J,k K L F,k K Q A,k B M Q,k F F L,k L T T,k B Q R,k L I E,k L G E]),
  ([P K L S,P E F I,P J M O,P I J M,N D E I,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A E,k A J T,k G S S,k I B M,k K S B,k L J A,k D B B,k D E S,k E D R,k E D S,k E E A,k D I L,k E B G,k L I A,k B T B,k O A K,k K L O,k I B J,k I G S,k G F S,k G K F,k E I M,k F B G,k I T B,k I L R,k D I R,k J K Q,k F D K,k F D O,k K Q F,k L G R,k I B K,k I B D,k L M Q]), ([P F I L,P D G J,P F J K,N A B D,N F I O,P G M O,P E F I,P I L Q,P B D F],[k A A B,k A A O,k A A Q,k G K E,k I B D,k G F R,k L L M,k J K Q,k I B L,k D I R,k I T B]),
  ([P D G J,N D F M,P I L Q,N A B D,P F J K,P E I L,P B D F,P I Q S,P G M O,N F I O,P E F I],[k A A A,k A A B,k A A I,k A A O,k A A Q,k M R B,k O A M,k B B R,k E G E,k K L M,k G G A,k A O B,k K Q E,k D I R,k L L M,k I T F,k G L F]), ([P G J K,P F G J,P I L Q,P E F I],[k A A B,k A A O,k A A Q,k I G R,k K K T,k L L M,k I B D]),
  ([P F G J,P I L Q,P G M O,N A B D,P F J K,P E F I,N D E I],[k A A I,k A A L,k A A O,k A A Q,k M R B,k B G F,k O A Q,k E E D,k E D S,k E E A,k J G S,k J G R,k E I O,k L J K,k B T B,k D I L,k I B J,k O A M,k O A O,k K L M,k A O D]), ([N F I L,N F G J,P J M O,P E I L,P I L Q,P F J K,N G I K,N D F J,N D E F,P B D F,P I Q S],[k A A B,k A A E,k A A I,k A A O,k A A Q,k A A T,k E G E,k K L O,k F F D,k G G A,k D L Q,k E B G,k B T J,k K Q E,k J R D,k L L M,k F S G,k I D M,k E Q S,k L B F,k I O K,k E F A]),
  ([P I L Q,P J M O,P G K L,P F J K,P E F I,P G M O,N A B D,N D E I],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k M R B,k A J T,k O A R,k I A R,k E E D,k E D S,k J G S,k E A O,k E R E,k I K B,k L J K,k D I L,k O A S,k G F R,k I B D,k D L M,k L L M,k K O T,k L D F,k B M T,k I A E,k B M S,k E E T,k F O T]), ([N E F J,N F G L,P L Q R,N M O Q,P I O R,P I O Q,P J M O,P E G S,N F G I,N B E F,N D E F],[k A A D,k A A G,k A A I,k A A O,k D J I,k D S K,k E Q T,k K L E,k K L F,k I K F,k I D R,k I K J,k B T O,k D S M,k F F L,k B Q S,k F J T,k L G E]),
  ([P D F G,P B D J,N K L S,N L S T,N M O Q,P E I L,P I K O,P F J K,P K Q S,P E J K,P L Q R,P I O R,P I O Q,P E G S,N B E F,N D E F,P B D F,P F I L],[k A A E,k A A G,k A A I,k A A O,k A A Q,k A A S,k M R B,k O A J,k F F B,k G T R,k I J J,k I K B,k G F S,k B T J,k A M K,k A M M,k A O J,k D L O,k E I I,k K R D,k B M L,k F O S,k O B A,k A T R,k I B Q,k J R D,k I D A,k G K L,k E G S,k I M G,k I L R,k F K D,k F F L,k J A E,k L M D,k E K D]), ([P E F J,N D F G,P J M O,N B E F,P L Q R,N D E I,P B D J,N L S T,N K L S,N M O Q,N D F K,P F J K,P K Q S],[k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A S,k M R B,k B A A,k I B Q,k J R Q,k E E T,k E D S,k I D A,k E G S,k I L R,k F F L,k L M D,k E K D,k F B J,k J A E,k F K D,k D J G,k I A D,k I A I,k L B F,k E F A])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P F I L,N K L S,N L S T,N M O Q,N D E I,P F J K,N A B D,P E F I],[k A A A,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k F D G,k A J T,k E E D,k D F G,k L M B,k F Q S,k G K F,k K G K,k D E S,k A L O,k B B R,k E D R,k E D S,k E E A,k J G S,k F D O,k F E R,k A L L,k A L J,k B T B,k D I L,k D B B,k O A T,k E E I,k I B J,k G F S,k D A D,k L I E,k A O J,k E G G,k J K Q,k J K R,k M M L,k D I R,k D J B,k F F M,k D F D,k O B B,k E E T,k O B D,k D J I,k I T B,k F K D,k E I M,k J A E,k E K A,k I L R,k F F L,k L M D,k E K D,k I I A,k L B O,k D M J,k I A D]), ([N G J K,N M O Q,N L S T,N K L S,P I K O,N J K Q],[k A A G,k A A L,k F B J,k F B G,k L M D,k I L R,k F F L]),
  ([N G I L,N A B E,P A D F,P G J K,N F G J,N D E I,P J M O],[k A A B,k A A I,k M G S,k L B F,k G K Q,k E F A,k I M G]), ([N A B E,P A D F,P E G I,P E F G,P G J K,N F G J,N D E I,P J M O],[k A A D,k A A S,k O B G,k G K L,k I A D,k I M G,k E E T]),
  ([P E F I,N D E I,N L S T,P F J K,P I J M],[k A A B,k A A G,k A A I,k A A O,k A A Q,k A A S,k A A T,k M R B,k A J T,k O A I,k E E D,k D E S,k E D S,k J G S,k D E T,k I K B,k D I L,k O A J,k O A L,k F D G,k L M B,k F D O,k O A T,k L G R,k O B E,k K L M,k K L O,k K L Q,k K M T,k E A S,k A O S,k D L Q,k E B G,k E B J,k O B F,k A O R,k J R D,k I D A,k I A I,k D J B,k O B I,k F K D,k J A B,k J A E,k E G S,k E K D,k I L R,k L M D,k F F L]), ([N F G S,P J M O,P E J K,N E F L,N B E I,P I K O,P I J M,N L S T,N E F K,N D F K,P L Q S,P F I L,P F J K],[k A A B,k A A G,k A A O,k A A Q,k M R B,k O A E,k K R T,k K S B,k K S E,k L G R,k L I F,k E G S,k J L A,k K S F,k I L R,k D J B,k K B B,k F F L,k J A E,k L M D,k E K D]),
  ([P J K Q,P L Q R,P D E F,P Q R T,P K Q S,P E J K,N E F L],[k A A K,k K G E,k K B B,k G D A,k L B A]), ([P J M O,N B E I,P I J M,N D E I,N L S T,P F J K,P B D G,N E G J],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A E,k O B J,k M G S,k B A Q,k D T B,k D B B,k D F G,k D E S,k A L O,k D J O,k D S R,k D S S,k D S T,k A G L,k A S T,k E L F,k M S M,k G I E,k A I B,k K F K,k I J J,k L J K,k A K I,k D T D,k B J B,k E B B,k B J I,k F J L,k F J M,k K E A,k L L M,k M M L,k O B K,k F J G,k E K K,k I G I,k M F K,k L G R,k L I E,k E K A,k F F M,k I L R,k D F D,k F F L,k O B L,k E K D,k L K G,k L M D,k L A O,k K G D,k F J Q]),
  ([P O R T,P D E F,P F I L,P E J K,P I K O,N L S T],[k A A B,k A A K,k A A Q,k L K F,k L K S,k L M B,k B J E,k K G D,k B J K,k G D A]), ([P D J M,P Q R T,N F S T,P I K O,P B D I,P L Q S,N E F L,P K O Q,P J M O,N D E K],[k A A I,k A A Q,k J K M,k J M E,k K B D,k G J E,k L B A,k L I F]),
  ([P I S T,N F S T,P F I S],[k B J K,k B J L]), ([P Q R T,P K L S,N A B D,N F S T,P I K O,P B D I,P L Q S,N E F L,N D E K,N J K Q,N I S T,P I K Q,N O R T],[k A A B,k A A Q,k A A T,k L K T,k F E R,k D F A,k E K D,k O B Q,k G J O,k D J B]),
  ([P K L S,N J K Q,N E F I,P I J M,N D E I,N O R T,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A I,k D A M,k G T K,k I I O,k K S B,k K S K,k K T E,k E E D,k F E R,k A L O,k D L D,k E D S,k E D T,k E E A,k L L E,k A L G,k D I S,k E B A,k B T B,k E E I,k F M E,k F M M,k K G D,k E K K,k F M R,k I G O,k O B R,k O B S,k F E M,k I F I,k L G R,k F F L,k I L R,k E K A,k F B G,k G J O,k G T E,k I E A,k D J B,k D I O,k M G S,k J L G,k G I E]), ([P D J M,N J K Q,N D E I,N L S T,P F J K,P I J M],[k A A A,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A I,k O B J,k E E D,k D E S,k B B R,k D L D,k E D R,k E D S,k E E A,k J I A,k E L F,k K F K,k A L J,k L I I,k I J J,k L J K,k B T B,k D I S,k E E I,k E B B,k B J I,k G J K,k O B O,k F M O,k A R M,k F E R,k O B T,k A L Q,k J K I,k A M B,k G L J,k K E B,k O B F,k J G T,k J R B,k D I O,k O B M]),
  ([P O Q R,N A B E,N D E K,N E G L,P I K O,P L O Q],[k A A G,k A A O,k A A Q,k A A T,k I K R,k I L R,k D E S,k E E R,k D E T,k G L R,k J T B,k D J R]), ([P G J K,N J K Q,N L S T,P I J M,N D E I,P F J K],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A I,k O B J,k O D A,k D A Q,k E E D,k A L O,k B B R,k D L D,k E D S,k E E A,k J G T,k E L F,k D J B,k E K E,k L L M,k A L J,k I J J,k I K B,k B T B,k D I O,k E E I,k E B B,k J R B,k O B O,k M G S,k O B M,k O B T,k B M M,k F K D,k G L F,k G L J,k B M L,k D J K,k L G R,k E E F,k G K L,k B T O,k E D A,k F O A,k O D B,k F F L,k L M D,k E K D,k J A K,k J A O,k F K R,k F L E,k I M I,k I M K,k G M B,k E K K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N J K Q,N D E I,P I J M,N L S T,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O B J,k O D A,k O D D,k E E D,k B T S,k B B R,k E D S,k E L F,k E K E,k F B J,k D G D,k A L J,k I J J,k I J O,k E E I,k E B B,k D D O,k O B O,k I F I,k O B T,k L G R,k O B F]), ([P M O Q,N D E I,P I J M,N L S T,P F J K],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A I,k O B J,k E E D,k D E S,k B B R,k D L D,k E D R,k E D S,k J I A,k E L F,k K F K,k D E T,k A L J,k L I I,k I J J,k L J K,k D I S,k D B E,k L G S,k E E I,k E B B,k B J I,k G J J,k O B O,k F M O,k A L Q,k F D O,k F E R,k K E A,k K D R,k L L M,k A L B,k G L F,k D I R,k I T F,k O B M,k E I M,k J R B]),
  ([N D E I,P F J K,P I J M,N L S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A I,k O B J,k O D E,k O D F,k E E D,k D F G,k D E S,k A L O,k B B R,k D L D,k E D R,k E D S,k J I A,k E L F,k D B J,k D B K,k I J R,k K F K,k A L J,k I J J,k L J K,k D I S,k D D A,k I L R,k B J B,k E E I,k B I B,k E B B,k B J I,k D D B,k F D K,k F F L,k F M M,k O B O,k F M O,k D G T,k K E A,k D G S,k L L M,k M M L,k F F M,k D F D,k K G E,k K S D,k O B L,k F M R,k F M E,k L I E,k O B Q,k E K K,k G M Q,k E K F,k I G I,k D K A,k L B F,k M F G]), ([P L Q S,P J K Q,P I L Q,N E F J,N F I J,P F J K,P J M O,N M O Q,P G I L,N L S T],[k A A D,k A A I,k A A K,k A A O,k A A Q,k F T M,k G O O,k I G I,k I K I,k D F G,k D Q F,k I T L,k E K K,k F F M,k M T O,k O D G,k A K E,k D F D,k D I L,k K S D,k G A T,k A J Q,k E B G,k G F R,k K L O]),
  ([N L Q S,P G Q S,P G J K,P F J K,N E I Q,N M O Q],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k L L M,k B T S,k I G R,k K E R,k K O T,k D G B,k E E I,k F F M,k I T I,k G M I]), ([P J K Q,P G I L,P J M O,N F I J,P F J K,N E I L,P I J Q,P G J K,P L Q S,N M O Q,N L S T],[k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k M M L,k J R Q,k D B B,k D F G,k F F M,k O D I,k D F D,k K D F,k G T A,k I I A,k K S D,k E E G,k A K D,k I T I,k G A T,k G M B,k E K K]),
  ([P F I L,P E F G,P G I L,N J K Q,N L S T,N M O Q,P I K O,N A B D,P J M O,P F J K,P D E I,P B D F],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k B T D,k G T R,k I K B,k G D S,k G F S,k B T B,k K A B,k A J Q,k A O J,k G A T,k K S A,k K S B,k K S E,k J K R,k E G S,k D J B,k I L R,k F F L,k L M D,k E K D,k E O Q,k J A O,k G E F,k F L E,k D L E,k I M K]), ([P E F G,N J K Q,N L S T,N M O Q,P I K O,P G I L,P F J K,P J M O,N A B D,P D E I,P B D F],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k O D L,k B J O,k G D S,k E L F,k K L O,k B J M,k J R Q,k K A B,k E B G,k G A T,k G B K,k I S T,k K S B,k K S E,k F L E,k E L M,k I M K,k I L R,k D L E,k F F L,k G E F,k L M D,k E O Q]),
  ([P D E J,P G J M,P J M O,P I O R,N B F G,N F I J],[k A A K,k A A O,k I T I,k I T J,k K M D,k G M S]), ([P G J M,P I K O,N L S T,N M O Q,P D E I,N A B D,P J M O,P I O R,P E M O,P F J K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k F F B,k L B F,k A F G,k D B B,k L B J,k L I Q,k I J J,k I K B,k L J K,k G D S,k B T J,k B M M,k A F F,k G J K,k D G D,k B I B,k G E B,k B B D,k K A B,k B M S,k J M J,k B B E,k O D J,k D I O,k A K Q,k E M B,k E M F,k G I E,k O D K,k J I B,k D I L,k O D M,k A S G,k E K K,k E L E,k G M B,k I G I,k I G K,k I G O,k O D O,k K F F,k J L E,k D L E,k E E G,k I M I,k F K R,k J A I,k J A L,k M F J,k E E R,k D J Q,k I L R,k F F L,k L K T,k L M D,k F K G,k K I O]),
  ([P G I L,P K Q R,N M O Q,N L S T,P I K O,N G J M,P E J L,P F J K,P J M O,N A B D,P D E I,P B D F,P B D G],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A Q,k A A S,k I J R,k D B B,k G T R,k G I E,k O D M,k B O G,k A Q F,k A Q G,k E K M,k E K O,k E I M,k I I F,k I G S,k E J E,k L M D,k I L R,k F F L]), ([N K O Q,N G K O,P A D E,N A I K,N E I L,N G J M],[k A A B,k A A L,k E M R,k F B G,k I R G,k J R R,k E D F]),
  ([P K O Q,P K Q R,P E J K,P D E I,N L S T,N M O Q,P I K O],[k A A B,k A A G,k A A K,k B T A,k I L R,k F F L,k L K T,k L M D,k G E E,k K I O]), ([P K Q R,P A D E,N G J M,P E J K,P D E I,N L S T,N M O Q,P I K O,P E J L,P F J K,P J M O,N A B D,P B D F,P B D G],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k O D T,k O D R,k G A K,k F O G,k F B G,k E M I,k O D S,k J R R,k L E Q,k E D F,k F M S]),
  ([P G I L,N J K Q,N O R T,N D E J,N L S T,N M O Q,P I K O,N A B D,P F J K,P D E I],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k E E J,k D A Q,k F F B,k A F G,k B T D,k G D S,k D G T,k E Q K,k F D O,k F E R,k B E J,k L L M,k B T J,k A F F,k B T B,k B B D,k J R Q,k D G S,k K A A,k K A B,k O D Q,k B B E,k B B J,k A K E,k A M D,k A G T,k A K Q,k D I L,k A L B,k A F D,k O D M,k O D R,k A J M,k A S G,k E K K,k F E J,k E L E,k G F B,k I G I,k M F I]), ([N E F G,N E G J,N G J M,N O R T,P L Q S,N D E J,N K Q R,P Q R T,N A B D,N L S T,N I L Q,N D G M,P G J K,N D F J],[k A A B,k A A T,k E D F,k E K M,k E M L,k D G T,k E J J,k A J M,k A M R,k K K T,k D G S,k M F I])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N J K Q,N D E J,N O R T,N A B D,N L S T,N M O Q,P I K O,P F J K,P D E I],[k A A B,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k E E J,k O E B,k D A Q,k G D S,k F A B,k F D O,k F E R,k B E J,k E M I,k E Q T,k L L M,k J R Q,k J T T,k K A A,k K A B,k L B F,k A K E,k A M D,k D L E,k D I L,k A L B,k A M B,k D I R,k D J B,k O E A,k E K D,k F B J,k F E J,k J D M,k J R R,k E D F,k I O E,k F L O,k O E D,k A S M,k F M D,k B G M,k E B G]), ([P E F G,P F G I,N G J M,N E F J,N E F M],[k A A K,k A S M,k G A R,k B G M,k E B G]),
  ([N D E J,P I K O,P F J K,N M O Q,N L S T,N O R T,N A B D,P D E I],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O E E,k F F B,k E E I,k B T D,k D F G,k I J J,k L J K,k G D S,k E Q K,k F A B,k F D O,k F E R,k B T J,k B T B,k B I B,k G E B,k J R Q,k K D F,k J T T,k K A A,k D B B,k K A B,k O D Q,k K E R,k A M D,k L L M,k A L B,k M M L,k O D I,k D I R,k F F M,k E Q S,k D F D,k O E F,k G L Q,k K S L,k E K M,k D J Q,k I I A,k E I M,k I T B,k I T K,k F J J,k G M Q,k E L E]), ([P K Q S,P A D E,P D E F,P D E J,P B F I,P F J K,P J K Q],[k A A I,k A A S,k G O E,k K S L,k I O S,k F M I,k F K R,k E L F]),
  ([P Q S T,P B F I,P F J K,P I Q S,N L S T],[k A A B,k A A O,k A A Q,k G M T,k M M L,k K Q E,k L L M]), ([P J K Q,P F G J,N E G M,P K Q S,N B I J,P D E F,P D E J,P B F I,P F J K],[k A A K,k A A L,k I I A,k G O E,k O E I,k E M K,k D L A,k I T O]),
  ([P F G J,P D E J,N E G M,N F I J,P F J K,P Q R T,P I K Q,N L S T,P K Q S,N B I J,P D E F],[k A A B,k A A K,k A A L,k A A Q,k A A T,k G E F,k I T J,k D E S,k O E K,k D E T,k E O Q,k D B E,k L K T,k L M D,k G O B,k I G S,k K S K,k E M J,k F K S,k I T O,k I O S,k D L A]), ([P I K O,N O R T,N M O Q,P F J K,N A B D,P D E I,N L S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O E G,k F F B,k B T D,k D F G,k G R F,k I J J,k L J K,k G D S,k E Q K,k F D O,k F E R,k G E F,k B T J,k B T B,k A J A,k B I B,k J R Q,k K A A,k E O O,k O D Q,k I T J,k A K F,k B T A,k I L R,k O E J,k A F B,k F F L,k F F M,k D F D,k O E L,k E K M,k G A R,k G A T,k E Q S,k K S D,k O D M]),
  ([N K L S,P K Q R,P K O Q,N L S T,N M O Q],[k A A G,k L M D,k L L R,k F F L]), ([P D E J,N J K Q,P F J K,N L S T,N M O Q,N I K O,N E F J,N F I J],[k A A B,k A A E,k A A K,k A A Q,k A A T,k M R B,k A K F,k G E F,k I T J,k D E S,k E O B,k E O E,k E O Q,k D E T,k O E O,k B S R,k G M L,k K S K,k E L A,k G B F]),
  ([N F I K,P F I S,P A D E,N E F J,N I K O,P J M O],[k E L B,k K L J,k F M I,k E B G]), ([P K L S,P B D F,N I K O,N F G J,P D E I,P J M O,P A D E,P F J K],[k A A B,k A A D,k A A E,k M R B,k I B M,k K S B,k K S K,k E O B,k O E R,k G F O,k A J Q,k F M E,k E K K,k E K M,k I G B,k L B B]),
  ([N E F G,P I K Q,N I K O,P J M O,P K Q S,N F G J],[k A A D,k E K M,k E K K,k L B B,k I G E]), ([P D E F,P K Q S,N I K O,P I K Q,P A D E,P E F G],[k A A E,k A A K,k M R B,k F M D,k F M E,k I M K,k E O B,k E Q R,k K R S,k F L B,k E L B,k I S T]),
  ([N D E F,N F I J,N I K O,N E I L,N E F J,P J M O],[k A A E,k M R B,k E B A,k E B G,k E O B,k K L J,k J R O]), ([N F I K,N F I J,N L S T,N M O Q,N I K O,N E F J,P F J K,N E J M,P D E F,P G K L,P I M O,P F O R,P I O R],[k A A B,k A A G,k A A K,k A A O,k M R B,k D T T,k E L B,k E R T,k E S A,k E O T,k B S Q,k A F B,k G B B,k G B D,k G B F,k I S T,k G G E,k K R F,k K S K,k O E J,k L L R,k O E O,k F F M,k M D S,k E O G,k D F D,k A M R,k G O M,k O E T,k E Q Q,k G A R])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P D E J,P F I K,N L S T,N M O Q,P I J Q,P F J K,N I K O,N E F J,N F I J],[k A A E,k A A K,k A A O,k A A Q,k M R B,k O E Q,k I T J,k D F G,k E O B,k B R O,k G M K,k G M O,k L L M,k D F D,k M M L,k F F M]), ([P K Q S,P I K Q,P J M O,N I K O,N F G J,P D E F,P A D E],[k O E T,k O F A]),
  ([N F G J,N O R T,P I J O,P D E I,N L S T,N M O Q,N I K O,P F J K],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k B J O,k K K Q,k B F K,k D F G,k G D S,k F E G,k F E R,k B D J,k E O B,k E O E,k B J M,k B O D,k J R Q,k D B B,k J T L,k B D I,k E O M,k O F B,k A F B,k G B K,k B A G,k E L T,k O F D,k A T B,k B I I,k E K T,k O F E,k A M D,k D L E,k E E G,k A M B,k O E S,k O E O,k E O G,k O F F,k D F D,k F F M,k M M L,k L L M,k K E R,k M E L,k M E S,k F L K]), ([P Q S T,P D E F,N O R T,P I J O,N D F G,P F J K,N L S T],[k A A B,k A A O,k A A Q,k A A T,k M M L,k F E R,k L L M,k K Q E,k M F A,k B J J,k M F B]),
  ([P F I K,P B D G,P K Q S,N E I L,N G J M,P E G I,P I K Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A T,k G M O,k I B B,k I J K,k F B R,k I S S,k A T E,k D B B,k E D F,k J R G,k E I M,k F B J,k I T K,k I I R]), ([N F I K,P A D E,N L S T,P F J K,N E F J,N I K O,P J M O,N M O Q,N E J M,P D E F,P I M O,P F O R,P I O R],[k A A B,k B I B,k O E R,k O F D,k K S K,k F D G]),
  ([P K L S,P B D G,N F I J,P F I K,P F G J],[k A A B,k A A E,k A A L,k M R B,k I G S,k E O B,k E I O,k G M L,k I T K]), ([N F I J,P F I K,N E I L,P K Q S,P J M O,N I K O,N L S T,N M O Q,P F G J,N A B D,N E G M,P F J K,N D F I],[k A A B,k A A I,k A A L,k M R B,k B F J,k E F S,k J R Q,k K A B,k D B D,k E O E,k O F E,k B S R,k A M D,k A L B,k D I R,k O F L,k O E O,k E O G,k I G E,k E M D,k L B B,k O F J]),
  ([P A D E,P K Q S,N L S T,N M O Q,P J M O,P I J M,N I K O,P F G J,N E G M,P F J K,P D E F,P F O R,P I O R],[k A A A,k A A B,k A A E,k A A I,k A A O,k A A S,k M R B,k B S F,k M T O,k O D G,k A D F,k F M K,k B D J,k E O B,k E O E,k J T L,k B S E,k F O G,k B D I,k O F K,k E O J,k F Q D,k O F M,k I I O,k I I R,k K M I,k E Q I,k O E O,k F T J,k G O F,k E K D,k I R Q,k J B M,k J K M,k D J B]), ([P D E F,N O R T,N L S T,N M O Q,P F J K,P I J M],[k A A B,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k O A I,k O D G,k B J O,k G R R,k A F B,k D F G,k B T R,k F D O,k F E G,k F E R,k G D S,k O E M,k B J M,k G G E,k G E A,k B S D,k K A A,k K A B,k G B K,k B D I,k E O M,k O F G,k B A G,k A M R,k E L T,k O F I,k F F M,k D F D,k O F O,k D L E,k G E F,k B E M,k E Q D,k G R B,k I J E,k I T J,k O E Q,k O E K]),
  ([N O R T,N M O Q,N L S T,P F J K,P I J M],[k A A A,k A A B,k A A K,k A A S,k A A T,k O A I,k O D G,k O F Q,k F E R,k G D S,k O E M,k A J Q,k J R Q,k G S O,k O F B]), ([P J M O,N I K O,N M O Q,N L S T,P F J K,P I J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k M D B,k M R B,k M T O,k O D G,k O F R,k B J O,k F F B,k D B B,k D B D,k B D J,k E O B,k E O E,k J T L,k A F G,k G D S,k L M B,k B J M,k B T J,k B S R,k B D I,k J R Q,k G J A,k G S S,k I I O,k K S B,k K S K,k K T L,k J L R,k D I L,k O F B,k D J B,k G G L,k G A T,k G B F,k G B S,k G J O,k E K K,k E K T,k E L A,k E L E,k D M G,k I G B,k A O K,k O F E,k L B B,k A D L,k A L S,k E E G,k E E M,k E K M,k K E A,k K G D,k I L M,k O F L,k D D R,k L L T,k F M R,k D I R,k O F M,k L A R,k J K L,k K D D,k F D K,k F D R,k L M J]),
  ([P D E F,P A D E,N E G M,N I K O,P M Q R,P K L S,P K R T,P E F S,P F I S,P F G S],[k A A D,k A A E,k M R B,k F M R,k F M I,k F M E,k E O B,k E L B,k E K K,k F T B,k L A Q,k I G B,k E M E,k L D I,k I O M,k E D J]), ([N I K O,N M O Q,N L S T,P F J K,P I J M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A Q,k A A T,k M D B,k M R B,k O A I,k O D G,k O F R,k O F S,k B J O,k B R J,k F F B,k D E S,k E O B,k E O E,k E O F,k A F G,k L M B,k D D B,k E O T,k F B Q,k F E O,k B J M,k J T O,k L G G,k D E T,k L L D,k D F I,k G J A,k G S S,k K S B,k K S K,k I J S,k I K M,k L M J,k B E R,k B O M,k B S R,k J T M,k B E L,k B O I,k J L S,k D I L,k B K S,k B Q J,k F E S,k B E I,k B O D,k J J R,k K G D,k I G S,k L E L,k G G L,k G E M,k D I O,k A Q A,k D L R,k D L F,k G I M,k E I A,k A Q M,k J T I,k E J I,k J T K,k O F T,k A J Q,k E A O,k E B Q,k A O K,k I A L,k K Q L,k E F B,k F O Q,k F Q B,k E Q Q,k L F S]),
  ([N M O Q,P F J K,N L S T,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O A I,k O D G,k O F R,k O G A,k D E S,k G D S,k L M B,k B T D,k I J J,k L J K,k L K S,k D E T,k G Q K,k G S S,k I I O,k K S B,k K S K,k B T B,k G E E,k D B E,k K A D,k D I L,k A T L,k K I O,k G G D,k A S Q,k A T M,k B E K,k E E G,k E O O,k A J Q,k E G B,k E K K,k E O T,k I T J,k I L R,k A M M,k G M S,k O E J,k E Q J,k F D K,k F F L,k L M F,k O D Q,k J S I,k E F A,k O E L]), ([P J M O,P F G I,N F G J,N E I Q,P I L Q,P I Q S,P G J M,P M O Q],[k A A B,k A A I,k A A K,k A A L,k L D G,k L B F,k D B B,k B B G,k B G A,k G M D,k I G Q,k I G I,k A S O,k I T I,k F F G,k E E G,k K E A])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P K L S,N F G J,P I K O,N L S T,P D E F,N E I Q,P M O Q,P F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A T,k K S B,k K S K,k K T L,k L J A,k I J J,k D E S,k G A T,k G B F,k G B S,k D E T,k E K K,k E K M,k E L A,k E L F,k K E D,k L G S,k O G D,k E Q A,k F E R,k B E K,k O B O]), ([P G J M,P L Q S,P I L Q,P D E F,N F G J,N E I Q,P I Q S,P J M O,P M O Q],[k A A D,k A A E,k A A I,k A A K,k A A T,k O G D,k L B F,k F F D,k E K K,k G O O,k B T J,k G A T,k I S T,k K R T,k E L E]),
  ([P E J K,P I L Q,P D E F,N E F J,N E F M,N F G J,N E I Q,P I Q S,P J M O,P M O Q,N E J M],[k A A B,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A T,k K E R,k G E F,k F F D,k L L M,k D L E,k B T J,k O G F,k E K M,k F M D,k F M E,k I M K,k E Q S,k K R T,k F L D,k E L E,k I S T]), ([N F G I,P I L Q,P F J K,P B G I,P D E F],[k A A B,k A A D,k A A K,k A A O,k A A Q,k K K O,k E K K,k G O O,k G A S,k L L M,k K O T]),
  ([N F G J,N E I Q,P M O Q,P D E F,P F J K,N E I L,N L S T,P I K O],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k O G E,k G R R,k L J K,k D E S,k L M B,k D E T,k E Q K,k F A B,k F E R,k D B E,k K D I,k G B R,k K A B,k O G G,k E E G,k I T L,k O G I,k G A R,k O G D,k E K M]), ([N K L S,P B F I,P F J K,P M O Q,P D E F,P F G I,N D F G],[k A A T,k D G R,k M D T,k A I R,k M E T,k A I Q]),
  ([P D E J,P I L Q,N E I L,N B I J,P D E F,P F G J,P F J K,P M O Q,P I Q S,N L S T,N F I J],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M R B,k B F J,k E O J,k A F B,k I T J,k D E S,k F F D,k E O B,k I T T,k O E J,k D E T,k B T J,k O G K,k D B E,k G M L,k G O B,k I G S,k K S K,k E M J,k G B F,k I T O,k E L D,k E L E,k B T B,k F K Q,k G M Q,k G M S,k I O S,k L M Q,k D L A,k F D O,k J S I]), ([P K L S,P I L Q,N A B D,P I K O,P D E I,P D E F,P E J K,P F G J,P B D J,P F J K],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k G J O,k I G S,k I I O,k K I O,k K S K,k K T L,k E I O,k G E E,k G B F,k G B S,k L K S,k E L F,k K E A,k F D O,k D E A,k J M I,k G M Q,k D I R,k I T K]),
  ([N G J M,P I K O,P D E F,N L S T,P F J K,P I J M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O A I,k O D G,k O G B,k A F B,k G R F,k I J J,k L J K,k F B R,k F F D,k G D S,k D G R,k G G E,k A J A,k B I B,k G E B,k D B B,k L G R,k B T J,k D O I,k K A B,k O G J,k A M R,k B F J,k O G L,k A M D,k D L E,k E E G,k A M B,k A D J,k K E R,k D J B,k L L M,k O G M,k F Q M,k I G I,k L M B,k M D T,k O G K,k E M G,k F D O,k F M G,k I S S,k J M D,k E D F,k D I R,k J R B,k I T K,k E I M]), ([P I K O,P D E F,N L S T,P F J K,P I J M],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O D G,k O G B,k O G O,k L J K,k D E S,k G D S,k G E B,k D E T,k O G J,k D B E,k I I B,k B O I,k F E R,k I G S,k L M B]),
  ([P F G J,P I L Q,N E I L,P B D G,N F I J,P F J K,P M O Q,P D E F,N K L S,P J M O,N B I J],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k B F J,k I I B,k I M D,k A F B,k D B B,k F F D,k I T T,k B T J,k M D T,k O G K,k A T F,k I T K,k E I M,k I G R,k J R G,k L L M,k E D F,k I G I,k I S S,k E M G]), ([P F G I,P I L Q,P J M O,N I K O,N F G J,P D E F],[k A A E,k A A I,k A A K,k A A O,k A A Q,k M R B,k G A R,k E O B,k E K M,k L B B,k L B F,k I G A,k I G I,k L L M]),
  ([N K L S,P D E F,P F J K,P I J M,N L S T],[k A A D,k A A E,k A A I,k A A K,k A A Q,k A A S,k A A T,k M R B,k O A I,k O D G,k O G B,k O G Q,k L M B,k F F D,k G D S,k E Q K,k F D O,k F E G,k F E R,k B T J,k G E T,k K D I,k J T K,k B S Q,k G Q T,k I J B,k A L B,k D I R,k O G R,k O G S,k E K K,k O G I,k I S T,k E L A,k E L E,k M J D]), ([P D E F,P F J K,P I J M,N L S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k M R B,k O A I,k O D G,k O G B,k O G Q,k O G T,k D A L,k D E S,k F F D,k E O B,k G D S,k B D J,k I I O,k K S B,k K S K,k K T L,k D E T,k B T J,k D B Q,k B D I,k G A T,k G B F,k G B S,k B S R,k D B E,k J T M,k E K K,k E L B,k E L E,k I G B,k G M L,k E M D,k L B E,k I T J,k I S S,k E E G,k E E K,k E D I,k K E A,k K G D,k B E I,k B B D,k D D R,k G D A,k G E M,k M E F,k B S K,k L A R,k L L T,k F D O,k F E R,k J K L,k L B B,k D I R,k O F J]),
  ([P F G I,N F G K,N I K M,P G I S,P B D F,P I M O,P M O Q],[k G F E,k I G M,k E F B,k B L S]), ([P F J K,N L S T,P I J M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O A I,k O D G,k O G B,k O I A,k B J O,k D A L,k L L J,k D E S,k F F D,k G D S,k A J Q,k A K A,k B J M,k B T L,k D E T,k B T J,k D B Q,k J R Q,k J T R,k G D T,k D B E,k K A D,k A K F,k D K R,k E B G,k B I R,k E O L,k A K E,k E E K,k E B M,k D I L,k B E I,k A T F,k K L O,k K L Q,k F B R,k F E R,k O A J,k E B J,k B O I,k B O M,k K L D,k L M B,k B S Q,k B O D,k E A O,k F O M,k G G L,k K S B,k L E L,k L J A,k I A L,k A M G,k D L R,k F O I,k O I B,k E E S,k K E M,k A M O,k E Q S,k K D I,k L L T,k F Q B,k L F T])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P K L S,N O Q T,N F I L,P G L Q,P G I L,N E J M,N I K O,N A B D,P D F J,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A T,k M R B,k G T K,k L J A,k E Q A,k B A T,k E D S,k E O B,k D I S,k D B B,k B B B,k G E B,k G O K,k G J A,k A K Q,k B B F,k I T L,k I T M,k D L E,k E E G,k D I M,k K E G,k K G Q,k J L O,k F O F,k F A B,k M J Q]), ([P M O Q,P I L Q,P G I L,P D F J,P E F K,N A B D,P I J O,N F J O,N L S T,N F I L,N E J M,N I K O,P G I K],[k A A D,k A A E,k A A K,k A A O,k A A Q,k A A T,k M R B,k B M K,k F F D,k E D S,k B M J,k L M T,k O I E,k E T O,k L M B,k E Q K,k E T J,k F A B,k G E T,k L J I,k J T I,k G E B,k A K K,k K E M,k D I M,k L L M,k I T M,k G O O]),
  ([P I L Q,P G I K,P G I L,P D F J,N A B D,N D E F,P E F K,P I J O,N F J O,N L S T,N F I L,N E J M,N I K O],[k A A D,k A A E,k A A G,k A A I,k A A O,k A A Q,k M R B,k O I F,k I K F,k E S F,k E O B,k D G A,k E T T,k J T I,k A K L,k A K K,k D I M,k I T M,k G O J,k G O O,k L L M]), ([P B G I,N M O Q,N L S T,P K O Q,P G I K,P K Q S],[k A A E,k M R B,k G O M,k E O B,k E O G,k G O K,k O E O]),
  ([N I K O,N F G I,P I J M,N L S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k M D B,k M R B,k E Q R,k O A I,k O I D,k E Q O,k E Q T,k D E S,k F F D,k D S S,k E D S,k E O B,k E O E,k B A T,k B I D,k B K A,k E G J,k E L J,k D E T,k B T J,k K M B,k G D S,k B B B,k K L K,k J S E,k A G T,k E T F,k A F D,k J T L,k G I B,k J G O,k E B J,k E B L,k A T F,k O I G,k D A D,k K B S,k L G R,k M M L,k E T R,k O I I,k I T L,k I T M,k A M D,k E E M,k D I M,k I L M,k A K K,k J T I,k K B T,k E T T,k F A D,k L M J]), ([N M O Q,P E J K,P I K M,P B D I,P K O Q,P G Q S,P G L S,P I O R,N D G I,P D F M,N D E K,N O Q R],[k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A T,k E T T,k F F L,k D E S,k J K K,k J L F,k J M B,k K G S,k I D R,k E D A,k G D I,k G D J,k G D L,k K B K,k K E G,k L G E,k L L M,k L I E,k G J E]),
  ([P F M O,P B D G,P G Q S,P I O R,P D F M,P M O Q,N D G I,N D E K],[k A A D,k A A G,k A A K,k A A O,k A A Q,k J O O,k J L F,k J K K,k G I Q,k I D R,k K F D,k E D A,k G D J]), ([N B G I,P G I L,P I K O,N L S T,P I J M,P I K M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O A I,k O I D,k D K D,k I T L,k B T D,k G T R,k I K B,k L I B,k L J K,k B M M,k D E S,k E G J,k E S Q,k A B G,k A B I,k E E I,k B T B,k D I T,k J A M,k B M L,k B M S,k D E T,k I T M,k I L R,k F Q K,k D I M,k O I K,k L G S,k O I L,k B M K,k F A B,k L K F,k L K S,k L M B,k B M O,k K G Q,k B O A,k G D L,k E D A,k I D M,k I D S,k L M Q]),
  ([N F M O,P I Q S,P B G I,P G I L,P I J M,P J M O,N O Q R],[k A A A,k A A B,k A A I,k A A O,k A A Q,k A A S,k A A T,k E T T,k B T S,k F A B,k L G R,k D G D,k B M K,k G O O,k I L B,k G Q D,k D D K,k L M Q]), ([P K L Q,N A B G,N D E F,P G Q S,N G I O,P F M O,P G I L,P D F J,N A B D,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A Q,k A A T,k D K E,k G Q E,k G T D,k I D T,k L D F,k L G O,k D E S,k D I O,k G Q B,k G I D,k L I M,k J L F,k D I M,k I T D,k G K K,k E D A,k J S R,k G D J,k D K S,k K E G,k I O T,k E E G]),
  ([P B G J,N M O Q,N L S T,N F J K,P K Q S,P G J K],[k A A B,k A A L,k G Q G,k G Q F,k E S Q,k E S T,k O E O]), ([N F G I,N L S T,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k O A I,k O I D,k O I J,k B F L,k E Q T,k D F G,k D E S,k B K A,k E G J,k E L J,k E S Q,k B T D,k G R F,k G T R,k I K B,k L J K,k E R E,k B M M,k D E T,k I L R,k B T B,k A J A,k D I T,k E Q Q,k B M S,k D B E,k E T I,k I T R,k G J K,k O I M,k B J R,k F L E,k G Q A,k E T F,k O I O,k O I Q,k L L M,k G O O,k M M L,k L G R,k F F L,k F F M,k D F D,k O I R,k D K F,k D K G,k J M J,k I E E,k D I O,k G I E,k J L F,k D I M,k I T D,k A B Q,k G K L,k J S R,k J S S,k D K S,k D J Q,k I O T,k E E G,k G L M,k G L Q,k L M D,k E S T]),
  ([P G I L,P D F I,N A B D,P F G I],[k A A S,k B F T,k G S G,k B F R,k D I J,k G F S]), ([N K L S,N I L Q,P B D F,N G I L,P K Q S,P I J O,N F I L,N F J K,N L S T,N M O Q],[k A A A,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k F D G,k B K A,k E G J,k E L J,k E S Q,k L M B,k B B R,k D E R,k O E O,k E T J,k F A B,k F D O,k I T E,k L B S,k L G Q,k E S T,k G R B,k K L M,k L B O,k I T R,k E R D,k E A S,k I T T,k J A A,k D L L,k E F B,k J R M,k F K D,k D J J,k I O R,k K A G,k G L Q]),
  ([N K Q R,P J L S,P K Q S,N I L Q,P K L S,P B D F,N F I L,N G I L,N M O Q,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k M D B,k E S J,k E S T,k B R J,k G Q K,k I E K,k E G J,k E L J,k E S Q,k D F B,k L B O,k I L J,k I T E,k I T R,k D E R,k F D K,k F F L,k E R E,k L B S,k L G Q,k K L M,k I T T,k E A S,k D L L,k E F B,k A D G,k I A L,k L F F,k E F O,k K B R,k K D K,k F K D,k F O L,k I O R,k E E G,k G L M]), ([N A B E,N B E J,N F I L,P K O Q,N D F G,P F M O,P D F J,N M O Q,N B E F],[k A A G,k A A I,k M R B,k I O R,k D J J,k D L L,k J T I,k K L M,k I L R,k F D K])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N O Q R,N I S T,N D J Q,P D G J,N D E F,N D F G,P I J Q,P K Q R,N F I L,N M O Q],[k A A I,k M R B,k F D K,k F F L,k K L M,k L K R,k L K T,k E A S,k J Q D,k K B M,k B Q E,k E F O]), ([P E J K,N D F G,N I L Q,N F I L,N G J Q,N L S T,N D J Q,P D G J,P K Q R,N M O Q,P I J M,P B E I,P F M O,N Q S T,P K L S],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A S,k M D B,k M R B,k O G B,k F S K,k G L M,k G S B,k K I O,k F F B,k B I S,k B K A,k D Q B,k E A F,k E G J,k E S Q,k B T J,k B J F,k B K J,k A D S,k A G Q,k A K B,k B S D,k O J D,k F K D,k F K G,k E E B,k K A B,k O D T,k D O J,k B S J,k I L M,k O J E,k I L O,k L M J,k B Q B,k F D R,k E F K,k K M R,k J T G,k D M K]),
  ([P O Q R,N E I L,N D E F,N F I L,N I L Q,N D F G,N M Q R,N G J Q,P L O Q,N L S T,P I J O],[k A A G,k A A I,k L O A,k I L O,k F D R,k B Q B,k K M R,k E F K,k E A S,k J T Q]), ([N G J K,N I L Q,N L S T,N M O Q,P I J M,P F M O,N Q S T,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k M D B,k M R B,k O A I,k O G B,k O I S,k F F M,k B R J,k L G O,k F F B,k E I O,k E R E,k F B G,k F B I,k D A A,k D E M,k B B R,k B I D,k B K A,k E A F,k E G J,k E L J,k L B L,k D D J,k D E R,k D F D,k E T B,k B I E,k B K J,k A F R,k I T E,k L G Q,k D B M,k A O I,k B S F,k A F E,k G G J,k G F S,k G G A,k O I T,k G I S,k E S J,k K M Q,k O J A,k I L J,k D A R,k G J O,k G Q K,k O J B,k I T R,k I T T,k I L F,k E F F,k A S A,k O J F,k E E G,k K A G,k A L G,k G E I,k D K S,k E B Q,k G D S,k B J G,k B K K,k B S I,k I L M,k O J G,k F D K,k O J E,k K L M,k F O J,k E A S,k M A I]),
  ([N I L Q,N Q S T,N L S T,N M O Q,P I J M,P F M O,P B D F],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A S,k F F M,k O A I,k O G B,k O I S,k O J I,k D F G,k B I D,k B K A,k E G J,k B G I,k D F D,k B I E,k B K J,k B G J,k A O I,k B S F,k A M S,k G F S,k O I T,k G F E,k O J A,k L E L]), ([P D F G,N B I J,N L S T,N M O Q,P K Q S,P F G I,P B D F,N F J K],[k A A B,k A A L,k G F E,k I T T,k E S Q,k E R E,k L E L,k L E M,k O E O,k E S T]),
  ([N O Q R,P I L Q,N G K M,N L S T,N M O Q,P F G I,P B D F,N F J K,P O Q S,N F I L,P I J O],[k A A A,k A A B,k A A I,k A A K,k A A L,k M D B,k M R B,k E T T,k F D K,k F F L,k E S G,k B K A,k E G J,k E L J,k E S R,k B B R,k K L M,k D G B,k E T I,k D F D,k I T E,k I K T,k G R A,k G L F,k I T R,k O J K,k J T T,k E A S,k A M S,k E F B,k J T Q,k J A A,k J R M,k E F M,k D J J,k F D F,k L F F,k B R G,k L L A,k E F O,k F K G,k K I B]), ([N Q S T,P B D F,N L S T,N M O Q,P I J M,P F M O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M D B,k M R B,k F F M,k O G B,k O I S,k O J J,k D F G,k B T S,k D E S,k D E M,k B B R,k E O B,k B K A,k E G J,k E L J,k E S Q,k B T M,k D F D,k D G B,k D E T,k E T B,k B S K,k B K J,k I T E,k A S R,k I G I,k D B M,k B S F,k G L F,k I B D,k L B G,k G G J,k J T T,k O J L,k D F B,k G R L,k I L O,k I L R,k L M J,k G A L,k I L F,k A J D,k B K M,k E T K,k I T R,k O J K,k E B Q,k E B S,k A M Q,k B K K,k I S J,k G T I,k I L M,k B Q B,k F D R,k E F K,k K O E,k J T G,k D M K]),
  ([P I Q S,N O Q R,P Q S T,P E F G,P B D G,N A B D,P K L Q,P J K Q,P G M O,P B E I],[k A A A,k A A B,k A A L,k G L K,k G Q J,k K E R,k E E I,k K A F,k K A I,k E R O,k L R E]), ([P B D F,P F M O,N M O Q,P I J M,N L S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k M D B,k M R B,k O A I,k O G B,k O J M,k D E M,k B B R,k B K A,k E A F,k E G J,k E L J,k E S Q,k D I F,k M M L,k D F R,k B K J,k A F R,k I T E,k L M K,k L M J,k L L M,k E T A,k B S F,k F D L,k G J M,k G Q J,k K L T,k A R T,k J M I,k I T R,k D I R,k E A S,k O J O,k L J A,k L J I,k L M B,k E K I]),
  ([P Q S T,P I Q S,P D I L,P B D I,N L S T],[k G J L,k D G J,k A R L,k L J Q]), ([N K L S,P D F G,P D F M,N M O Q,N L S T,P F M O,N G I L,N A B D,P I J O,N F J K],[k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k F A R,k J M B,k B K A,k E S Q,k E S R,k J M G,k L M B,k D G D,k B K J,k O E O,k E T J,k D B B,k E S T,k G T Q,k L J I,k D I S,k G J G,k O J R,k L D J,k F F M,k J L I,k D F D,k D G B,k G J R,k G T G,k G J E,k A F I,k M K M,k D T D,k G D S,k K D F]),
  ([P F M O,N M O Q,N L S T,P I J M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A I,k O G B,k O I S,k O J Q,k B R J,k F F B,k B T S,k D E S,k B B R,k B K A,k D I J,k D I M,k L G J,k D G D,k D E T,k B K J,k G S G,k J M B,k J M G,k D B E,k B S F,k L B F,k O J S,k G J O,k G T K,k A F I,k D J B,k D I S,k D T F,k A Q J,k G J G,k B E I,k A Q K,k G E M,k G T E,k J K K,k E R D,k K F F,k J G M,k G D S]), ([N M O Q,N L S T,P I J M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A T,k M D B,k M R B,k O A I,k O G B,k O I S,k O J T,k D E S,k E O B,k E S Q,k B L D,k E I A,k E L Q,k E T T,k D E T,k K Q T,k G R O,k I L R,k L L R,k L M J,k B J Q,k A J J,k B S R,k D S S,k G Q K,k I G B,k F A D,k E T E,k J F F,k A F E,k I L M,k J T L,k L B B,k G J A,k E E M,k B O S,k E M M,k B O R,k I T S,k E D J,k J T K,k E R L,k J J O,k J S B,k D I J,k D K Q,k J E Q,k I Q A,k F L L]),
  ([N F M O,P K L S,P B D F,P I L Q,N Q S T,N F K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k B T S,k E I B,k E T Q,k F A B,k F F D,k D G D,k A Q B,k D B E,k B T J,k I L B,k G G L,k J F D,k J E T,k D D K,k G R J,k L M Q,k E T M,k G R M]), ([P L Q S,P J L Q,N F I L,N D E F,P K L S,P E F K,P F G K,P M O Q,P F M O,P B E I,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A Q,k A A T,k G L F,k B R J,k I K T,k E E D,k J T T,k I L J,k K O O,k D K S,k F D F,k F R B,k K I E,k I A L,k F O J,k D M K,k L K Q,k K L M,k L L T,k F D O])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P K L S,P F G L,N D F G,N D E F,N F J K,N Q S T,N F I L,P F G K,P M O Q,P I L Q,P B D F,P J K S],[k A A A,k A A B,k A A I,k A A L,k A A Q,k A A T,k D A R,k I E K,k L J A,k E S F,k B K A,k E G J,k D E S,k B J T,k G G G,k I T E,k D E T,k E B K,k B K S,k O K B,k K O L,k O K D,k D E A,k F D J,k L M Q,k F D O,k K L M,k D L L,k E A S,k G K B,k K E J,k F K E,k D J J,k I O R,k K A G,k G L L]), ([N D F G,N Q S T,N D E F,N F J K,N L S T,P I L Q,P M O Q,P D F I,N G K M,N G L O,N A B D],[k A A A,k A A I,k A A L,k A A Q,k A A T,k M D B,k M R B,k E F B,k E F G,k D I J,k E G J,k D E M,k B B R,k G F R,k E T B,k O K E,k F D G,k L M B,k F D O,k K L M,k D L L,k E A S,k I Q I,k I A K,k J R M,k F F G,k F S G]),
  ([P L Q S,P F M O,P D F J,P E G I,P M O Q,P I L Q,N G J M,N D E F,P F G I,P D F G,N B I J,N A B D,P B D I],[k A A B,k A A I,k A A L,k A A T,k G J E,k D A L,k F B R,k J M B,k D B B,k D B O,k D I M,k G F E,k I S R,k I T T,k G L F,k E R D,k E R F,k J T T,k J R R,k L E O,k D K S,k E D F,k K O L,k I O E,k J D G,k F L O]), ([N K L S,P D F G,P E F K,P D F J,P E G I,P M O Q,P I L Q,N G J M,N D E F,P F G I,N B I J,N A B D,P B D I,P I J O,N F J O,N L S T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A T,k M R B,k E T O,k L M B,k F B R,k B B R,k E T J,k F A B,k D B B,k L J I,k O K G,k G S I,k L L M,k K E M,k L D F,k G E B,k E R D,k J G M]),
  ([N L Q S,P D F G,N A B D,N B I J,P M O Q,N G I Q,N Q S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A T,k M R B,k F D J,k F E E,k F F G,k B B R,k B M I,k L D F,k F A Q,k E R E,k L M Q,k I T T,k J G M,k E Q K,k F A B,k D I M,k G D R,k G E T,k J T T,k A K K]), ([N G J K,P D E I,P K L S,P G K L,P L Q T,N G K M,P M O Q,N D I L,P G M O,N B D F,N F I L,N B I J],[k A A A,k A A B,k A A K,k A A L,k B R J,k E M K,k E R E,k I T S,k M T Q,k E D G,k L K Q,k K I J,k G E E]),
  ([P D E I,P K L S,P E G I,N G J M,P G K L,P L Q T,N G K M,P M O Q,N D I L,P G M O,N B D F,N F I L,N B I J],[k A A B,k A A K,k O K K,k I E A,k L E L,k E D F,k G D D]), ([N Q S T,P M O Q,N B I J,N A B D,P I L Q,P F G I,P B D I,P B F I,P I J O,N L S T,N F J K,P D F I,N O Q S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k M R B,k O I T,k G M J,k B K A,k D Q B,k E G J,k E L J,k K L S,k D E S,k F F D,k B B R,k E M I,k B J T,k A E L,k I T R,k B M F,k D E T,k B T J,k E B K,k B K S,k D B E,k L B G,k B J Q,k O K F,k E T F,k L B F,k O K I,k L J A,k G S I,k O K J,k F T F,k G J E,k I K T,k O K G,k J K B,k F A B,k O K B,k E R M,k L L T,k L D E,k O K L,k J G M,k M G S,k E R D,k I E A]),
  ([N B D F,P Q S T,N A B D,P J K Q,N D E F,P B D I,P F G I,N L S T,P E F K,P D F J,P E G I,P M O Q,P I L Q,N G J M,N B I J,P I J O,N F J O],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A T,k M R B,k A B F,k D I J,k A F A,k M M L,k D G R,k F B R,k F F D,k B B R,k G S F,k O K I,k A B M,k L L M,k D B B,k B T J,k D Q I,k L J A,k F T R,k O J R,k L D F,k J K B,k E R D,k D J T,k D M K,k E R M,k I T G,k J M D,k O J O,k D I R]), ([P G M O,N E I Q,P Q S T,P I Q S,N A B D,N B I J,P K L Q,P J K Q,P M O Q,N D I L,N F J K],[k A A B,k A A I,k A A K,k A A L,k B R A,k K E Q,k K E R,k J M D,k E L J,k K L T,k B Q T,k E E I,k D I R,k I T R,k L R E,k E A S]),
  ([P I Q S,N D I L,P B D F,P K L Q,P Q S T,N B I J,N O S T,N A B D,P J K Q,P M O Q,N K Q S,N F J K,P I L Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k I E J,k B K A,k E G J,k E L J,k D E S,k F F D,k B J T,k I T E,k I T R,k D E T,k B T J,k G L K,k E B K,k D B E,k B D R,k K E R,k O K Q,k K E M,k E E G,k E R M,k F D Q,k E G R,k J S D,k D K Q,k I Q A,k F L S,k A J G,k J G F,k J E T,k K R M,k E I B]), ([N I Q S,N D J O,N L S T,P I J O],[k A A A,k A A B,k A A O,k A A Q,k L J A,k L J I,k L M B,k E K I]),
  ([N L S T,P I J M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k M D B,k M R B,k O A I,k O I D,k O I S,k O K A,k D E S,k D E M,k B B R,k B I D,k B K A,k E A F,k E G J,k E L J,k E S S,k D E T,k B I E,k A S R,k D F K,k D B E,k K M A,k A I M,k A O I,k A S I,k B J R,k O I T,k E T F,k B S F,k G Q T,k G T O,k I L L,k L B F,k L G R,k I T R,k D I S,k E B J,k O K M,k D F R,k M M L,k D F S,k E T A,k L L M,k O K O,k A F R,k G J M,k A R T,k O K S,k O J R,k O K R]), ([P K L Q,N D E F,P L S T,P M O Q,N B I J,P B D F,P Q S T,P I Q S,N A B D,N D I L],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A Q,k A A S,k A A T,k L Q M,k D A Q,k I I L,k I L D,k D E S,k F F D,k E B A,k D E T,k B T J,k I B G,k I B K,k D B E,k K L Q,k K Q E,k E B J,k E B F,k M K E,k G L I,k G L K,k K E M,k K E R,k O K Q,k E E G,k B R F,k E R M,k F D S,k J S D,k K R K,k D K Q,k E B R,k I Q A,k J T T,k F L R,k E I B,k J E T]),
  ([N F J K,P L Q S,P B D F,P Q S T,P M O Q,P I J M],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A Q,k A A T,k B R J,k B K A,k E G J,k D E S,k F F D,k I L K,k B J T,k D E T,k B T J,k B K S,k B J Q,k E T F,k L G R,k G R K,k J D G,k J E T,k K O L,k E I B]), ([P I L Q,P D G M,N D E F,N A B D,P F J K,N D I L,P Q S T,P L Q S],[k A A B,k A A E,k A A I,k A A Q,k A A T,k G R K,k I F J,k I J M,k B J O,k J J E,k D E S,k F F D,k J R Q,k B J M,k D I L,k D E T,k B T J,k E B G,k J D I,k K A D,k J F A,k K L O,k A K G,k D I O,k F B R,k J J K])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N G M O,N D E F,P M O Q,P I J M,P F J K,N D I L,P Q S T,P L Q S],[k A A B,k A A Q,k A A S,k A A T,k M R B,k O A I,k J J E,k D E S,k E J J,k E R M,k D I L,k D E T,k L D Q,k O L D,k L G R,k L G S,k F B R,k E D R,k J S B,k B O F,k A J Q,k E A O,k G F S,k K K T]), ([N I L Q,P E K L,P L S T,P M O Q,P G M O],[k A A D,k A A K,k A A Q,k A A S,k A A T,k M R B,k L D A,k D A A,k D E S,k B M M,k G O R,k I D O,k D E T,k B M L,k B M S,k D K D,k E D A,k L G S,k F L I,k G D J,k D O E,k J B T,k K E I,k F S I,k A M G,k K D I,k E E S]),
  ([N D E F,P Q S T,P M O Q,P B D F,P I J M,N D I L,N B I J,P I Q S],[k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A T,k O A I,k O K T,k D A L,k D E S,k F F D,k O L A,k D E T,k B T J,k D B Q,k L L M,k O L B,k B J O,k G G E,k O L E,k B J M,k A K D,k L D E,k E E K,k B E I,k O L F,k G A O,k G R K,k I F J,k I J M,k I K I,k J D I,k J E T,k K L M,k K L Q,k E Q S,k L B G,k E I B,k E A S,k D L R,k J R M,k E F B,k F O R,k I R T,k L F L,k K M M]), ([P L Q S,P I L Q,P D E F,P M O Q,P Q S T],[k A A E,k A A I,k A A K,k A A T,k G R K,k I J M,k F F D,k J D B,k E L F,k B T J,k G B G,k J E S,k L A G,k E E S,k K B E]),
  ([P K L Q,P Q S T,P I Q S,P D E F,P F J K],[k A A B,k K Q E,k B J J,k M F B]), ([P Q S T,P B D F,P M O Q,N B I J,P I J M,P I Q S,N D I L],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O K T,k O L G,k D E S,k F F D,k I T R,k D E T,k B T J,k E L J,k J J S,k O L J,k E L R,k L L M,k O L I,k J O E,k K O D,k L G S,k K E D,k G M R,k K T T,k D O E,k G B A,k F S I,k E K K,k M E F,k I G L]),
  ([N I L Q,P J O Q,N D I K,P M O Q,P I J M],[k A A E,k A A I,k A A Q,k A A S,k A A T,k M R B,k L G R,k O A I,k O K T,k D E S,k F F D,k D D E,k E Q A,k D I T,k D E T,k B T J,k D D D,k G J I,k L G S,k J K A,k D O E,k E E Q,k F S I,k K D G]), ([P D E F,P K Q S,P I J M,P M O Q,N D I L,P I L Q,P D G M,P F G I,N D F G,N B I J],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k M D B,k O A I,k O K T,k D F O,k J M D,k I T R,k D E S,k D G R,k F F D,k D E O,k E M T,k E L J,k D E T,k L D Q,k B T J,k D D Q,k D D S,k D E G,k M D T,k O G K,k D B E,k A Q Q,k J J T,k A O L,k F T F,k I J L,k K T D,k K T K,k L A S,k M E T,k D D O,k E Q G,k F D F,k G B S,k G D A,k J F A,k J D F,k K E D,k K G A,k D I O,k D L F,k M E G,k J I R,k F B R,k F B J,k I J B,k K G E,k I Q K,k E E G]),
  ([P D E I,P F K L,P I L Q,N B I J,P B D F,P L Q S,P K Q S,P F G O,P G O Q,N D E F,P L S T,P F G M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k G R T,k A J Q,k D A F,k D E S,k F F D,k J T Q,k G F R,k D A E,k D E T,k B T J,k D K Q,k E A O,k G E E,k D B E,k K L Q,k K L D,k E B J,k F B R,k K I F,k K L O,k E B G,k J R Q,k K O F,k I L F,k K I Q,k E G T,k E E G,k J D I,k I Q A,k F L O]), ([N G M O,P B D F,N D I L,N B I J,P I J M,P M O Q,N Q S T],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A Q,k A A S,k A A T,k L Q M,k M D B,k M R B,k O A I,k O K T,k E J R,k B R F,k D E S,k E J J,k E R M,k F D O,k F F D,k B B R,k E O B,k D A F,k D E O,k D G K,k D G O,k B R E,k F D S,k D E T,k L D Q,k L M F,k L M Q,k B T J,k A R B,k D A E,k D E E,k D E K,k I L E,k L L O,k A Q Q,k J K B,k F D T,k F F A,k E E T,k E F L,k O L L,k K O M,k O L M,k O L O,k E D R,k E E B,k I J F,k G L F,k I F I,k E B B,k I T E,k J A D,k D D O,k I B D,k E G I,k D I O,k E G D,k J G T,k G G D,k F B J,k K S L]),
  ([P F G I,N F G K,P B D F,N B E I,P L S T],[k A A I,k A A Q,k A A S,k A A T,k I S R,k I G L,k D E S,k E F B,k D E T,k L B G]), ([P G I L,P E G S,P L S T],[k A A D,k A A K,k A A S,k I D O,k L G A,k E D A,k G D L]),
  ([N F I L,P G K Q,N Q S T,P F G K,P G M O,P G K L,N D E I,P F J K,N A B D,P I L Q,P I S T,P B D F],[k A A I,k A A Q,k A A T,k E G E,k E L F,k G G D,k O A T,k K S I,k F E R,k L M F]), ([N D E I,N Q S T,P L S T,P G M O,P G K L,N A B D,P I L Q,P B D F,P B D G],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M D B,k M R B,k D G K,k E E D,k D A F,k F F D,k D G O,k B B R,k E D S,k D G M,k G L G,k I F I,k D A E,k B T J,k D E K,k I J J,k K G A,k K G O,k D J M,k I T E,k J A D,k D D O,k B I E,k O L S,k E G J,k E J F,k E Q S,k O L R,k O L T,k I B D,k L A R,k D S I,k F J Q]),
  ([P F I L,P B D G,P I L Q,P M O Q,N B I J,P I J M,N Q S T,P G K L,P D E I],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L Q M,k M D B,k O K T,k I J L,k G D R,k D E S,k F F D,k D E O,k D G K,k D G O,k F T G,k G M R,k G S R,k K T T,k L A S,k D E T,k B T J,k D G M,k D E K,k A I L,k A J Q,k D D O,k E A F,k G B A,k G D A,k E K K,k A E G,k I G I,k M E T,k E M G,k L B G,k J D K,k I S S,k E J F,k E D G,k K F R,k L M F,k F E R,k I J B,k L B F,k O G R,k D O O]), ([P D E F,P F J K,P I L Q,P L S T,P B D F,P G K L,N F I L,N O Q R],[k A A B,k A A I,k A A K,k A A Q,k A A S,k A A T,k I J Q,k E L F,k D E S,k M D T,k I S T,k D E T,k G F J,k G O R,k O G I,k L B G,k G A R,k E K O])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P F G I,P F K L,P B D F,P L S T,P A D E,N F K Q,N E G K,P G K Q,P E F G,P E F I],[k A A G,k A A I,k A A Q,k A A S,k A A T,k A S I,k D A F,k I A D,k D E S,k D A E,k D E T,k I A G,k L B G,k L E R,k E D G,k E G T,k I O E,k J D I,k F L R]), ([P F J K,P B D F,P L S T,P I L Q,N E I S,N Q S T,P J O Q,N E I L,P G K L,N F I L,N F G M,N O Q R],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A Q,k A A T,k L Q M,k M D B,k D G K,k O M D,k B J O,k J R Q,k E L F,k D E S,k F F D,k D G O,k D G M,k E A S,k B J M,k D K R,k E B G,k E B I,k D E T,k B T J,k D E K,k J R M,k K L O,k K L Q,k K M J,k F E R,k E B J,k L M F,k K I F,k K I K,k O M E,k B F Q,k E Q S,k K M L,k G O O,k I K F,k D K D,k D D O,k F L G,k E G T,k J D A]),
  ([P B D F,N B I J,P M O Q,P I J M,N D I L,P I Q S],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L Q M,k M D B,k M R B,k O A I,k O K T,k O L K,k D R Q,k D E S,k D G R,k F F D,k E O B,k D A F,k D E O,k D G O,k D G K,k O L Q,k D E T,k B T J,k A R B,k D A E,k D E K,k D E E,k D G M,k J M D,k D B E,k L L O,k L D E,k D I R,k F F A,k O L L,k O M A,k G D R,k G E E,k O M B,k K L M,k K L Q,k O M F,k B J Q,k E G I,k E L I,k E T F,k I T M,k I T R,k G O O,k E A S,k E M G,k E Q S,k L B F,k L B G,k J R M,k E F B,k I T T,k O K G,k E R D,k E I B,k F A B,k J E I,k J E T,k L M F,k G R J,k G Q G,k D D O,k E S T]), ([P K Q S,P G K Q,N G K M,N E I S,N B I J,P J K Q,N G I S],[k A A K,k A A L,k K I K,k L E M,k E D G,k E M K,k I T S]),
  ([P Q S T,P J K Q,P E G I,N G J M,N E I L,N D I L,N B D F,N F I L,P I L Q,N A B D,P B E I,P M O Q,P I Q S],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k L Q M,k D I J,k D I M,k B R J,k A E S,k D E S,k D G R,k F B R,k F F D,k J L T,k J M B,k D B B,k B T J,k D S G,k B L E,k J K B,k F A E,k E R M,k J M D,k D I R,k O J O,k L L L,k G R K,k I L K,k J E S,k M T Q,k E E S,k E R D,k K D M,k J R R,k J D E,k E D F,k E E G,k G D E,k J D D,k L F L,k K B J]), ([N K Q R,N E I S,P M O Q,N G K M,N D I L,N B I J,N G I S,P L S T,P E G I,N G J M,N E I L,N B D F,P I L Q,N A B D,P B E I,P I Q S],[k A A B,k A A E,k A A I,k A A Q,k A A S,k A A T,k M D B,k D I J,k D I K,k D I L,k D I M,k F F D,k G S R,k J J E,k J M B,k B T J,k E S T,k F A B,k J K B,k O M J,k E R M,k D G K,k L M F,k D E E,k O M I,k L D E,k E R K,k J J D]),
  ([P D E I,N G J M,P M O Q,P I L Q,N G I S,N G K M,N D I L,N B I J,P L S T,P E G I,N B D F,N A B D,P I Q S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A S,k A A T,k L Q M,k M D B,k D I J,k D J A,k G D R,k D A F,k F F D,k D G O,k A F F,k D A E,k B T J,k D E K,k G E E,k J K B,k O M K,k E R M,k D D L,k D D O,k I L F,k L E R,k L D E,k G A M,k G R J,k L D B,k J E S,k J R R,k E E S,k D M T,k K B F,k I S A]), ([P F G I,P I L Q,P M O Q,N D I L,N B I J,P L S T,N B D F,N A B D,P I Q S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k L Q M,k M D B,k M R B,k D I J,k D I L,k D I M,k D A F,k I G L,k D E S,k F F D,k D G O,k B B R,k J M B,k D A E,k E M I,k D E T,k B T J,k D E K,k B L E,k F A B,k G S J,k D B E,k L B G,k J K D,k F A E,k E T F,k J M E,k L B F,k D J B,k O M L,k E E B,k J G M,k M G S,k G L I,k I F I,k E R D,k J A E,k D D O,k I D T,k E K D,k L L L,k I E D,k I F J,k L M F]),
  ([N B I J,N D I L,P M O Q,P I Q S,P I J M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L Q M,k M D B,k M R B,k O A I,k O K T,k O M G,k D E S,k D G R,k F F D,k E O B,k D G O,k D I L,k D I M,k D E T,k B T J,k A R B,k D E K,k J J E,k J M A,k J M B,k D B E,k E T I,k B L E,k F A B,k O L L,k F A E,k O M M,k E Q S,k B M M,k G O R,k I K F,k O L S,k B M S,k I T L,k D D O,k B B O,k E E G,k E S T,k K E G,k K G R,k L L L,k L M F,k I K I]), ([N F I L,N E F G,P L S T,N E I S,P E J K,N D F G,P L Q S,N O Q R,P F J L,P G J M],[k A A E,k A A I,k A A T,k M D G,k F F D,k E A O,k B T J,k K L D]),
  ([P F I L,P D E I,P M O Q,P B I L,P F J K,P F G I,P L S T],[k A A B,k A A S,k I J Q,k G S R,k M E T,k A J Q]), ([N F G M,P F J K,P L S T,N E I S,P B D F,N F I L,N E I L,P G K L,P B I L,P L Q S,P M O Q,N G I L],[k A A B,k A A Q,k A A T,k I J Q,k D E S,k D G R,k E R M,k D E T,k L D A,k L L O,k G R K,k F F A,k O M F]),
  ([N D I L,P I Q S,P I J M,P M O Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k O K T,k O M O,k B R J,k J J G,k L L J,k D E S,k D G R,k F F D,k E O B,k D A F,k A I S,k A J A,k G Q J,k G Q T,k J A G,k J D T,k A G E,k G Q Q,k D E T,k G Q M,k B T J,k A R B,k D A E,k A I T,k G R F,k L L M,k E Q A,k E T F,k F B R,k G L I,k G R E,k G O R,k E D S,k B E L,k B J R,k B K E,k J K D,k B O M,k E Q S,k G E E,k A F S,k B O D,k O M R,k O M S,k J J O,k J S B,k O M Q]), ([N B D I,N A B D],[k A A A,k A A K,k M R B,k D I S,k A F G,k J I A]),
  ([N I Q S,P B D F,P L S T,N F I L,P F J K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M D B,k M R B,k B J O,k B R J,k K L A,k D A J,k B I S,k E G E,k E L F,k L J K,k L L J,k D A B,k L K B,k D E S,k F F D,k L J L,k B J M,k B I M,k D O F,k L J E,k L L M,k D E T,k L I M,k B T J,k B I K,k F S I,k G G K,k I B L,k K O T,k K Q E,k B K S,k B S R,k J T M,k D L S,k A O O,k F I K,k G B D,k A O E,k A K G,k E B J,k O F B,k F R A,k D D E,k F B R,k F E T,k B O I,k B O M,k J J K,k K L B,k L D F,k B O D,k D I O,k D M J,k G I R,k I A K,k L F E,k E F B,k F O O,k F Q A,k E Q S,k L F Q]), ([N J M O,N E F J,P L S T,N D I L,P F K L,N F K O,N E K O,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k M R B,k O A G,k F E O,k I L D,k E L J,k L L R,k J J E,k E E R,k E G S,k E L M,k E O E,k D I L,k G B K,k G R F,k J D I,k D K R,k F L R,k I R D])
]
private def rs32 : List (List Lit × List Cid) := [
  ([P D E I,P F J K,N F I L,P L S T,N F K O,N D I L,N M O Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k B J O,k I J Q,k J J E,k F F B,k E L F,k D A F,k G D S,k B J M,k B T J,k D A E,k J R Q,k G E E,k K I S,k O O D,k K L O,k E B G,k G B K,k I S T,k E L M,k G O R,k L L R,k E Q S,k L B F,k M D S,k G A R,k A M R,k E K M]), ([P F J K,N F I L,P I J M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O A I,k O I D,k D Q A,k E G E,k D E S,k F F D,k B B R,k O O A,k D A F,k D E T,k B T J,k G J I,k D A E,k D B E,k J J E,k D I L,k G G D,k O O B,k K S O,k O M T,k O O E,k E D S,k E E B,k I K B,k F S I,k G L I,k A D Q,k J A B,k J A F,k E G S,k I L R,k F D K,k F E O,k J K T,k K L M,k K L O,k D I R,k D M K,k D K B,k D M Q,k I T F,k J R D,k E I M,k I D O,k I A I,k E Q S,k L B F,k I O J,k D T L]),
  ([P E F G,N D F G,N K L S,N E I L,P F G K],[k A A I,k A A O,k J R M,k J T Q,k L E F,k E F L]), ([N D F G,N E G M,N D I L,P E F I,P I J O,P L S T,N F G M,N E I L,N F J K,N F I S,N G K M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k M D B,k E F B,k B R J,k I L D,k B Q F,k E L J,k E S Q,k L J L,k O O G,k E F F,k L L R,k A R B,k E A S,k G B I,k I T R,k B G K,k A J A,k F L J,k G Q J,k G Q S,k G R F,k I O D,k L L M,k L E A,k D L A,k D B S,k E F L,k J L M,k K O K,k E O A]),
  ([P D E F,N F G O,P E F J,P I J O,P B F G,P F G I,P B D F],[k A A K,k A A O,k L Q M,k A E T,k G A R,k G B J,k I T R,k A G J,k A S K,k E K R,k E T L,k G R B,k G K R,k B Q D]), ([P B I J,P G O R,P J R S,N G J M,N E I S,P A D E,P E G I,P I J O],[k A A A,k A A B,k A A O,k F L J,k G R B,k I O E,k B Q D,k E D F,k K I I]),
  ([N F G J,N G I S,N D E F,N O Q R,P D F J,P B D F,P L S T,P A D E,N G J M,N G I T,N G I Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M R B,k D A L,k E R E,k B M M,k B B R,k E R G,k L D F,k E M I,k I T E,k L F K,k L L M,k G L I,k D B S,k J R R,k E D F,k I O E,k F L R,k J D D,k J D G,k J F O,k E T D,k K R I,k E I D,k L E S,k E B T,k K B G]), ([N M O Q,N F J K,P L S T,P I J O,N A B D,N F I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M R B,k O O A,k B R J,k I L D,k F F B,k E G E,k E L F,k B K A,k E G J,k E L J,k E S Q,k D A F,k D E S,k B B R,k G J I,k B T J,k L L R,k D A E,k D E T,k E T I,k E T T,k F D K,k F E O,k J M B,k J M D,k K L M,k D I M,k D I R,k G G D,k I T E,k I T M,k G L I,k G O R,k E E B,k J T T,k K A A,k E I I,k E M G,k E Q S,k L B F,k L B G,k G E E,k G I I,k O O I,k A F K,k G F D,k G F F,k J L T,k E R O,k O O J,k D K S,k O O L,k G F I,k I T T,k F D E,k A J B,k F L J,k G Q J,k G R A,k O O K,k I O E,k L L M,k F F M,k E D L,k G R K,k K D E]),
  ([N A B I,P A D E,N E J M,N B I J,P K L Q,P B E I],[k A A B,k A A L,k I Q A,k A B S,k E E I,k D J Q,k G L L]), ([P B D F,P A D E,N D E F,N G J M,N A I J,P E F I,N F J K,N G O R,N I Q S,P I J M,N B I L,N B I K,P D F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M R B,k O A I,k O K T,k A F O,k B R J,k L J A,k E A L,k J F O,k E G J,k E S Q,k E S R,k B Q L,k L J K,k D E S,k F B R,k F F D,k D A F,k G J I,k D G D,k I T M,k J D G,k L L R,k D F F,k D O F,k B Q K,k B S F,k B T J,k D A E,k L J F,k G O R,k L J D,k F S I,k L J I,k J E T,k G G D,k B K I,k E I I,k E Q S,k E I B,k B K O,k J T I,k D L T,k E B R,k B K L,k L J G,k F D S,k B R D,k J O T,k K Q O,k J T K,k D I R,k O O I,k G I I,k F O O,k F O R,k I R A,k O O L]),
  ([N B D F,N G J M,N B I J,N I Q S,P I J M,N D J K],[k A A A,k A A G,k A A K,k A A O,k A A Q,k A A T,k L Q M,k M R B,k O A I,k A Q S,k D A J,k L J K,k D E S,k D I J,k D I M,k L I M,k J L O,k J K F,k B L E,k E R M,k F A E,k J T K,k L J G,k B Q A,k E M O,k B O T,k I T S,k E D K]), ([P D F G,P F G I,P K L Q,P B D F,N B I J],[k A A B,k A A L,k G F D,k I T T,k L D F,k E R E]),
  ([N G J M,N G O R,P E F I,N F J K,N A I J,N I Q S,P I J M,P D F I,N B I J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k B L K,k O A I,k O K T,k L J A,k E G J,k E L J,k B Q L,k L J K,k D A B,k D E S,k F B R,k E O B,k F B A,k O O A,k I T R,k D O F,k D S S,k L L M,k B Q K,k J T L,k B S Q,k G J I,k F S I,k J M E,k D J B,k G J M,k O O R,k I T M,k G O J,k E Q Q,k O O S,k E F B,k O O G,k D K Q,k O O O,k F L K,k F L R,k O O Q]), ([P G I L,P K L Q,P L S T],[k A A B,k A A D,k A A K,k A A L,k A A S,k G O R,k I D O,k L F Q,k I T L,k E D A,k E E I,k G D K,k K E G]),
  ([N F I L,P I J M],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k O A I,k O K T,k O O F,k E G E,k E L F,k D F G,k F F D,k O O A,k E G J,k D F F,k B T J,k G J I,k B I Q,k J K D,k E S M,k E T F,k B S D,k J M E,k O O M,k D J B,k G A G,k G Q T,k O M T,k D A B,k L J D,k L J I,k L L M,k G J M,k O Q A,k A S B,k E Q S,k L B F,k A S D,k O O R,k O O T,k O O S,k A Q R,k B Q D,k A M Q,k A Q L]), ([P K L Q,P F Q T,N B F I,N E F I],[k A A A,k A A B,k A A K,k A A L,k I I L,k E B A,k I T J,k G B T,k E E I,k K E A])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N G J M,P F G I,P F I L,P L S T,N M O Q,P I J O,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M R B,k F B Q,k O O A,k I L D,k F F B,k D F G,k B J D,k F T G,k G M R,k G S R,k I B G,k I G L,k L A K,k B B R,k D B B,k G J I,k B T J,k D F F,k B J B,k A E G,k M S M,k E M I,k O Q D,k B O G,k G K J,k I S S,k L L M,k D O Q,k E D F,k I I F,k J R G,k B O J,k E I M,k F B G,k L L R,k F D B,k F D K,k J M D,k D I R,k I T F,k I T K,k G L I,k I I S,k I J D,k I J E,k E E B,k B O L,k F F M,k A J Q,k B Q D,k I J M,k M F E,k E D L,k J F Q,k K D E,k E J K]), ([P F G I,N A B D,N M O Q,P F I L,P L S T,P I J O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A Q,k A A S,k A A T,k O O A,k O Q E,k I L D,k F F B,k F T G,k G M R,k I G L,k D E S,k G J I,k B T J,k A E G,k L B F,k D E T,k J K E,k F E O,k F E R,k L B G,k D I O,k L L R,k M I S,k D O Q,k I J J,k I I F,k J A J,k E J E]),
  ([P I J M],[k A A D,k A A E,k A A I,k A A O,k A A Q,k A A S,k A A T,k O A I,k O K T,k O Q B,k F F D,k O O A,k G M R,k I B G,k L A K,k B T J,k G J I,k O Q D,k A R K,k L L M,k E J T,k D A B,k B S D,k O M T,k O Q F,k B F L,k E K K,k B F K,k M J I]), ([P I J O,P L S T,P F I K,P D E F,P F I L,P F J K,P F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M D B,k M R B,k O Q G,k F T A,k G M J,k I I L,k I I O,k I J E,k I J J,k D E S,k L J L,k B L M,k B S G,k D Q F,k E M A,k E Q M,k L L M,k D O F,k D S S,k E D S,k D E T,k B L L,k F T O,k I S S,k F S I,k A F E,k I O L,k J T M,k E D F,k G J I,k O Q E,k J T J,k J M E,k M E F,k M E T,k F D D,k D J B,k B S K,k I J M,k J D M,k I J K,k L M F,k E K D,k I I R]),
  ([P M O Q,N D I K,P F I J,P D G J,P F I K,P F I L,P D E F,P F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A Q,k A A T,k M R B,k O Q G,k B R J,k F T A,k G M J,k I I L,k I I O,k E J M,k I J J,k B B R,k E Q M,k F A F,k B R R,k L L M,k B D J,k E D S,k M E T,k J L R,k I I T,k B D I,k I O L,k A I O,k A J B,k J E S,k D J B,k L Q Q,k E E S,k J B M,k B S K,k I J L,k I J M,k K D O,k I J K,k F B M,k J B I,k E K D,k J B J,k I I R,k D I R,k L M F,k J K L,k F D O]), ([P L S T,P F I L,P D G J,P D E F,P F I J,P F I K,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M D B,k M R B,k O Q G,k O Q I,k B R J,k F T A,k G M J,k I I L,k I J J,k L J L,k E M A,k E Q M,k F A F,k F A J,k I J A,k L L M,k D O F,k D S S,k E D S,k I S S,k L L G,k D B S,k F S I,k A F E,k I O L,k G I S,k G J I,k A R B,k O Q J,k F D K,k J L L,k M F E,k D I R,k J D J,k J F Q,k F B M,k L E A,k E J K,k I J L,k E D L,k K D E]),
  ([N B I L,P F I L,P F I J,P D G J,P F I K,P D E F,P F J K],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k M R B,k O Q G,k A I Q,k O Q K,k F T A,k I I L,k I I O,k J D T,k D F G,k I J J,k F A F,k L L M,k E Q I,k J E J,k E D S,k E O E,k J T L,k M M L,k J B I,k I O L,k A M B,k A L K,k D J B,k O Q J,k J B M,k F F M,k O E O,k D F D,k E K D,k I I R]), ([N E F I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k M R B,k O Q G,k E L F,k D F G,k B B R,k B L M,k B R K,k B R L,k E K S,k E M A,k E Q M,k B J D,k A S R,k E D M,k B L L,k E L A,k G M J,k I I L,k I I O,k B J B,k E L I,k A K A,k I J J,k I S S,k L L M,k G B O,k E O E,k E D F,k J R G,k E I M,k O Q K,k O Q L,k M M L,k M E T,k F F M,k O E O,k D F D,k F B J,k I I R]),
  ([P F I L],[k A A A,k A A K,k A A S,k M R B,k O Q G,k O Q M,k B B R,k A T I,k E D M,k A T F,k G D S]), ([N K L S,N G J K,N A B D,N D E F,N M O Q,N L S T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q O,k F D G,k E R E,k F B G,k F B I,k L M B,k B B R,k B L M,k B R K,k O E O,k F A B,k F D O,k E D M,k B L S,k E O G,k F B J,k K L M,k G D S,k B R M,k E A S,k J T T,k J R M,k J T Q,k A K L,k E F B,k E R Q,k A K K,k D I M,k G F G,k I T T,k L E B,k G Q O,k G R D,k D F D,k F F M]),
  ([N K Q R,P E F G,P B I L,N E I Q,P F G J,N B I J,N A B D,N D J K,N M O Q,N G K R],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k M R B,k O Q G,k B Q M,k I A I,k F F B,k D F B,k B B R,k D K J,k L B L,k E T T,k E D M,k J M G,k G D S,k D I M,k J T Q,k I T T,k E F F,k E F L,k E F O,k K E J,k K B R,k L E K,k F L O]), ([N O Q R,P E F G,N F G Q,P F G J,N B I J,N A B D,N D J K,N M O Q],[k A A A,k A A B,k A A K,k A A L,k A A S,k M D B,k M R B,k O Q G,k E T T,k F F I,k F F L,k I A I,k B B R,k J M G,k L B K,k E D M,k D I M,k G D S,k I T T,k E F B,k E F O,k J R M,k L F F]),
  ([P B D G,P D G J,N M O Q,P B I L,N D E F,N L S T,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M D B,k M R B,k O Q G,k O Q O,k A G B,k G I J,k A Q F,k B T S,k B B R,k E O B,k B L M,k B R K,k E M K,k E R E,k F B G,k O Q Q,k G I E,k D G D,k E D M,k B L S,k G J O,k G Q K,k L J A,k I L B,k G D S,k D K J,k I T S,k J E L,k G E B,k F L L,k F L Q,k E D G,k E J I,k K F E,k K A A,k K L M,k E D J,k E A S,k L D K,k J T Q,k O Q R,k D D O,k B T T,k K B R,k O Q S,k I L R,k K F G,k L D L,k L M J,k J F J,k E F K,k F A D,k I T T,k J O A,k D I M]), ([N B D G,N A B D,N D E F,N M O Q,P B I L,N L S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M D B,k M R B,k O Q G,k O Q O,k A B I,k D I R,k O O A,k A F D,k B T S,k B B R,k B L M,k G I S,k A B O,k D G D,k E D M,k B L L,k A R A,k G D S,k D M T,k A Q T,k J R R,k D J B,k F B G,k O Q Q,k G J O,k G Q K,k J M I,k D K J,k B R B,k E R L,k F D K,k F L Q,k J J M,k I L R,k L M J,k D I J,k F D R,k J E K,k K Q M,k E I A,k E B Q,k J T I]),
  ([P G J K,N L S T,N F J K,N M O Q],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A S,k M R B,k O Q G,k E S Q,k E S R,k B B R,k B L M,k E M A,k E D M,k B L L,k G D S,k J R R,k E D F,k G D B,k G D D,k L D F,k L E L,k L L M,k O E O,k M M L,k E S T,k F F M,k L E M,k D F D]), ([N K L S,N K Q R,N L S T,N M O Q,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k M R B,k O Q G,k O Q O,k E T O,k F D G,k D F B,k B B R,k B L M,k B R K,k E M A,k F A F,k F D K,k F F I,k D S Q,k E D M,k B L S,k K L O,k K L M,k K L Q,k A F E,k G D S,k E B G,k E A S,k E B J,k G I S,k J R Q,k J R M,k D M E,k O R B,k E R K,k O Q Q,k A B J,k F G B,k F G J,k F G K,k E D G,k K E M,k K D B,k L L M,k M T J])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P A B D,P K L S],[k A A A,k A A B,k A A K,k O Q G,k G A A,k I E K,k B R L,k I Q M,k E D M,k E E G,k F G K,k K I O]), ([N A B D,N L S T,P B I L,N D E F,N M O Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A S,k M R B,k O Q G,k O Q O,k O R A,k B B R,k B R L,k F A F,k O Q T,k E D M,k K L O,k E I M,k G D S,k E B G,k O R B,k J R Q]),
  ([N L S T,N M O Q,N D E F,P B I L],[k A A A,k A A K,k A A O,k A A Q,k M R B,k O Q G,k O R F,k B B R,k O R E,k E D M,k E Q I,k O R D,k F G K,k F G R,k O E O,k K I S,k E E R]), ([N M O Q,P B I L,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M D B,k M R B,k O Q G,k O Q M,k O Q O,k O R G,k B R J,k B B R,k B L M,k B R K,k B R L,k E I E,k E M A,k E Q M,k F A F,k I A R,k D A F,k D E O,k F L R,k D O B,k D S Q,k E D M,k B L L,k K L O,k D A E,k D K J,k D K K,k A B R,k F S I,k A F E,k I O B,k E B G,k G E E,k G Q J,k G Q S,k G R F,k G I S,k J R Q,k L L M,k E O E,k E G I,k O O M,k D A B,k D B S,k L L R,k K I G,k E T T,k F D K,k J L K,k J T E,k J L L,k K L G,k D I M,k D J J,k D K S,k D I R,k E A S,k I O E,k G I I,k G J T,k J T D,k O O L,k E R O,k G K A,k F B M,k L E A,k G R J,k E D L,k K D E]),
  ([P E F G,P F G J,N J L Q,P M O Q],[k A A A,k A A K,k A A S,k A A T,k M R B,k O Q G,k B B R,k E D M,k J S A,k G D S,k E R M,k J R L,k L D D]), ([N E F G,P B L Q,P L Q S,P B I L,N K Q S,N D E F],[k A A A,k A A B,k A A I,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q O,k D K Q,k E A S,k O R I,k B B R,k K L M,k E D M,k F D O,k F O G,k L M F,k F M B,k G R K,k I R L,k K D I,k I S F,k E E S]),
  ([P J K Q,N A B I,N D E F,P B I L,N G I L,N J L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O R I,k D A O,k D Q I,k E M I,k B B R,k B L M,k B R K,k B R L,k D K J,k L L M,k A D A,k E D M,k B L L,k B L S,k G Q O,k J G J,k G D S,k D K I,k O R K,k G Q I,k J S A,k O R J,k E R M,k E R D,k L D A,k L D E,k J R R,k G R K,k E D F,k L M F,k G D G,k I O E,k F A B,k D K S,k J S T]), ([P L S T,N G I L,P B I L,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A S,k A A T,k L Q M,k M D B,k M R B,k O Q G,k O Q O,k O R I,k B R J,k F L R,k D G O,k L J L,k B B R,k B L M,k B R K,k F A F,k D K J,k D E K,k B L R,k D O B,k F B A,k D K K,k K L O,k G Q J,k G Q S,k F S I,k E B G,k L L M,k J R Q,k D B S,k O R L,k E S T,k D D O,k G R G,k K B Q,k L B M,k E E S,k E R M,k J S A,k D K Q,k I S B,k I S F,k J G K,k I R L,k F M A]),
  ([N E F G,N A B D,N D E F,P B I L],[k A A A,k A A B,k A A D,k A A I,k A A Q,k A A S,k A A T,k M D B,k M R B,k O Q G,k O Q O,k A J M,k D K Q,k E A O,k E A Q,k E A R,k E A S,k O R I,k B B R,k F A F,k A J L,k K K T,k B F R,k K L M,k E D M,k K L O,k D I J,k O R M,k F D O,k F O G,k E B G,k D E M,k L M B,k J R Q,k F B L,k G Q K,k L J A,k D K J,k L Q Q,k A J G,k O K E,k F L S]), ([P I Q S,N L Q S,N D E F,P M O Q,N A B D,N L S T,P B I Q,P A B I,P E F G],[k A A A,k A A B,k A A D,k A A K,k M R B,k O Q G,k F L S,k B R J,k F L J,k B B R,k B L M,k E Q M,k F D J,k B R R,k E D M,k I A E,k B M B,k G E B,k O K J,k K E J,k E F F]),
  ([P A B I,N A B D,N D E F,P B I L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O R I,k O R O,k F L J,k B T S,k F L R,k B B R,k B L M,k B R K,k E Q M,k D G D,k E D M,k L Q Q,k B L S,k F L Q,k G D S,k A J G,k F L O,k K F F,k L L M,k O R Q,k L J A,k E Q I,k F D G,k L M B,k G E L,k I A K,k F A B,k E F B,k J K K,k O O S,k D I M]), ([N A B D,P B I L,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q O,k O R I,k O R O,k O R R,k B R J,k B B R,k E O B,k B R K,k E Q M,k F A F,k D K J,k E D M,k J S A,k D K K,k I A B,k I A D,k I O F,k K L O,k G Q J,k G D S,k E R M,k D M Q,k L L M,k L B M,k J R Q,k G Q R,k G R G,k O R L,k E S T]),
  ([P B I L,N D E F],[k A A A,k A A B,k A A K,k A A O,k A A Q,k M R B,k O Q G,k O R I,k O R S,k B B R,k A B B,k D O B,k E D M,k A B R,k F G J,k F L J,k M T K,k L Q Q,k L L M,k F L O]), ([P J L Q,P A B D],[k A A A,k A A B,k A A K,k A A O,k A A Q,k M R B,k O Q G,k B R J,k B B R,k B R S,k E D M,k F G J,k F G K,k M T K,k L L M,k G A E,k K I R,k I Q M,k E E K]),
  ([P A B D,P M O Q,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q O,k O R E,k O S A,k O R T,k A B B,k D E S,k B B R,k B L M,k B R L,k E M A,k F A F,k J D T,k D E T,k D S Q,k E D M,k B L L,k F G B,k K L O,k J E J,k L Q Q,k L L O,k F K D,k F G J,k F G K,k F G L,k E D F,k E B G,k E E S,k M T K,k J R R,k J R Q,k K D M,k L L M,k E R D,k F G M,k M T T,k O R J,k E E G,k F D T,k E A S,k E A T,k K L M,k K O F,k F D O,k K I Q,k L M F]), ([N E F G,N K L Q,P M O Q,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q O,k A J M,k D K Q,k E A S,k O R T,k O S B,k B R J,k L L M,k D E S,k B B R,k B R L,k F A F,k A J L,k K L M,k J D T,k D E T,k D S Q,k E D M,k K L O,k D I J,k F D O,k K L Q,k F O G,k E B G,k J E K,k L L T,k E B J,k J R Q,k E I B,k E G I,k K O G,k K O O,k J D G,k I L F,k J D I,k J D O,k K O L,k E G T,k D J G,k I L K,k L K Q,k L M F,k F K G,k K I F])
]
private def rs35 : List (List Lit × List Cid) := [
  ([N K L Q,P M O Q,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q O,k O R T,k O S B,k O S D,k L L M,k B B R,k B L M,k B R K,k B R L,k E M A,k E Q M,k F A F,k D K L,k J D T,k O O A,k D A B,k E D M,k J S A,k B L L,k B L S,k K L O,k A B K,k L Q Q,k G D S,k E R M,k E B G,k F Q M,k L D E,k J R Q,k J R M,k E G I,k E F B,k O K G,k E I B,k F A B,k J E K,k L L T,k O M M,k O K L,k L M B]), ([N D E G,P M R S,P L S T,N B I L,P B D G,P E F G,N I Q S],[k A A A,k A A B,k A A D,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k B R J,k J D T,k L J K,k D A B,k B L M,k B R L,k E I E,k F A I,k J E L,k L L M,k B L L,k L L F,k E J J,k E D F,k J T K,k I D T,k E D K,k E I M,k L D R,k G I K,k G I G,k L D T,k L K K]),
  ([P D E G,P K L Q,N B I J],[k A A B,k A A D,k A A K,k A A L,k O Q G,k I T S,k E M A,k E M K,k G D B,k L D F]), ([N I Q S,N G I Q,N B I J,P K L Q,N D J K,N F G O,N A B D,P G M R],[k A A B,k A A L,k A A O,k A A Q,k A A T,k L Q M,k M G B,k L D R,k L D F,k L D S,k L J K,k F A E,k E R E,k E F L,k B L E,k I T T,k J L O,k D I M]),
  ([N G I Q,P E F G,P M O Q,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A T,k M D B,k M R B,k O Q G,k O Q O,k O R T,k O S B,k O S E,k D G R,k B B R,k B L M,k B R K,k E A I,k F A F,k E G E,k J D T,k O O A,k D A Q,k D E E,k I K T,k L G O,k D S Q,k E D M,k J S A,k B L S,k J F R,k K L O,k J E J,k O S G,k J E M,k G D R,k E R M,k B M F,k E B G,k A Q T,k J T Q,k K A A,k I B L,k D J B,k A L B,k E D K,k G J M,k D I R,k O S I,k O J O,k D G K,k O K J,k O K F]), ([N D F G,P E F G,N K L S],[k A A A,k A A D,k A A K,k A A S,k M R B,k O Q G,k B B R,k B L M,k B R K,k E D M,k B L S,k G D S,k E F B,k O O G]),
  ([P E F G,P M O Q,N D E F],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A T,k L Q M,k M R B,k O Q G,k O R T,k O S B,k O S E,k O S J,k D F G,k B B R,k E M A,k E Q M,k J D T,k O O A,k M G B,k D F F,k J S A,k G D B,k I A E,k J E M,k E R M,k L J A,k L J D,k L J K,k A Q T,k O S K,k J L Q,k D J B,k G F D,k D I R,k G J M,k D I M,k J L O,k J Q B,k F A B,k F A E,k L M B,k O S F]), ([N I Q S,P B D F,P O R T,N D E F,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q O,k O R T,k B R J,k L J A,k L J K,k D A B,k E O B,k B R L,k F A I,k E G E,k J D T,k L M B,k A J E,k L L F,k J E K,k O O B,k L S O,k E I B,k E G I,k G G B,k J T I,k G G F,k L K K,k E B R,k K R G]),
  ([P M O Q,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A T,k L Q M,k M D B,k O Q G,k O Q O,k O R T,k O S B,k O S E,k O S L,k B R J,k F A F,k E S F,k E S I,k J D T,k O O A,k D A Q,k D E B,k I K T,k L G O,k A J M,k E A S,k B R R,k K L O,k J E M,k A J L,k K L M,k E B G,k A R J,k D I J,k B R F,k F D O,k I B L,k D J E,k F D S,k L M Q,k A G F,k O S M,k D F S,k O L A,k O K R,k D G E]), ([N G M O,P B D F,P F M Q,N F J L,P K O Q,N M O Q],[k A A A,k A A B,k A A G,k A A I,k A A T,k M D B,k O Q O,k B R B,k F D K,k F D M,k B J O,k F D O,k E G E,k L M J,k D F E,k F D R,k D F I,k K Q Q,k K S S,k L K O,k G G D]),
  ([P D F G,P B D F,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A Q,k A A S,k M R B,k O Q G,k O Q O,k O R T,k O S O,k B B R,k E O B,k B L M,k B R L,k E Q M,k F A F,k J D T,k E D M,k A J E,k B L L,k G F D,k G F E,k G F F,k K L O,k I T T,k J E K,k G D S,k J A Q,k L E Q,k E B G,k E R D,k E I A,k E R J,k J R Q,k L E L,k J T T,k E G I,k O R B,k L L R,k D K S,k O O L]), ([P B D F,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A S,k M D B,k M R B,k O Q G,k O Q O,k O R T,k O S O,k O S R,k B R J,k B T S,k B B R,k B L M,k B R K,k B R L,k F A F,k J D T,k A J K,k B R R,k D G D,k D S Q,k E D M,k B L L,k B L S,k K L O,k J E K,k B M B,k I L B,k G D S,k E D F,k E F A,k E F B,k E B G,k E I A,k E F F,k J R R,k J R Q,k J T T,k F B G,k E A E,k E G I,k E B Q,k A F R,k J D G,k J D M,k O S Q,k K L M,k E A S,k J A A,k J R M,k J T Q,k O O G,k D J J,k E F K,k E F L,k E F M,k D E O,k L J A,k O R E,k L D O,k F K E,k F F L,k O Q S,k K E J,k K B R,k L E K,k I K T,k M M L,k F D F,k F F M,k L L A,k B R G,k F K G,k K I B]),
  ([N D F G,N M O Q,P K O Q,N B D F],[k A A G,k A A I,k O Q O,k D I J,k D Q M,k O R E,k K L M,k L L R,k F D K]), ([N L S T,N K L S,N D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A S,k M R B,k O Q G,k O Q O,k O S O,k O S S,k B B R,k F A F,k O R D,k A E S,k E D M,k K L O,k O E O,k G D S,k D S K,k E S Q,k J R Q]),
  ([P J L S,P A B D,P L S T],[k A A A,k A A B,k A A K,k M R B,k O Q G,k B R J,k B B R,k B R S,k G A F,k E D M,k I Q M,k F G L,k E E K,k K J O]), ([N K L S,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M R B,k O Q G,k O Q O,k O S O,k O S S,k O T A,k B R J,k B B R,k B L M,k B R L,k E M A,k F A F,k A E S,k D A F,k D O B,k D S Q,k E D M,k B L L,k K L O,k D A E,k F S I,k A F E,k D S K,k G E E,k G J I,k J R Q,k E S Q,k L L R,k O S T,k E T T,k J L T,k J M B,k E R O,k D I M,k F G B,k O S A,k O T B,k E D F,k J R R,k E I M,k E R D,k J J B,k F B M,k L E A,k K I T,k E D L,k K D E,k G A M,k A E Q,k I R S,k I Q Q,k J M Q,k D R K])
]
private def rs36 : List (List Lit × List Cid) := [
  ([N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k A A T,k M D B,k M R B,k O Q G,k O R T,k O S O,k O S S,k O T D,k B B R,k B R L,k E Q M,k J D T,k D E O,k G T K,k O R E,k E D M,k J E J,k D I J,k D I L,k D I M,k G D S,k J J M,k G S S,k A K K,k E R L,k E S Q,k E S S,k O R B,k J T T,k K A A,k E M J,k B L D,k D Q D,k E T T,k F A B,k I T S,k A E J,k L M J,k D F I,k E D J,k F A D,k L D M,k L E T,k L K O,k F S R]), ([P K L S],[k A A A,k A A B,k A A K,k O Q G,k O Q M,k O T E,k G Q K,k B R L,k G B F,k I T R,k K S K,k E L I]),
  ([N L S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A Q,k A A T,k O Q G,k O Q M,k O Q O,k O T E,k O T F,k B R J,k B L M,k B R K,k B R L,k E Q M,k A F B,k G B D,k G B F,k E T O,k F D G,k L M B,k B L S,k G A R,k K S O,k G B K,k F A B,k F D O,k E K O,k E L M,k J S K,k G F J,k K Q D,k L L R,k L L M,k M D T,k E L I,k G B I,k I T R,k F L J,k G Q R,k I O D,k K O I,k K O L,k D L A,k O E O,k G D G,k E M S]), ([N M O Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k M R B,k O Q G,k O Q M,k O Q O,k O T E,k O T F,k O T G,k B R J,k B B R,k B L M,k B R K,k B R L,k E Q M,k A F B,k A J T,k F F Q,k G B F,k I S Q,k B R R,k E O D,k G A R,k K S O,k G I S,k G J I,k B M B,k L L Q,k J J L,k O O E,k E K Q,k E L S,k E L I,k E S Q,k O O M,k G B I,k I T R,k L L R,k B G K,k O S Q,k F L J,k G Q J,k G Q S,k J T F,k I O D,k L L M,k L E A,k D L A,k D B S,k E K R,k J L J,k K O K,k E O A]),
  ([P B I J],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A Q,k A A S,k A A T,k M R B,k O Q G,k O Q M,k O Q O,k O T E,k O T G,k O T I,k B R J,k G Q J,k J D T,k J A G,k B L M,k B R L,k E Q M,k I S Q,k G Q S,k L L M,k G L I,k B L L,k G A R,k G I S,k D B S,k E K M,k J J L,k K K T,k E L R,k K O D,k K O L,k M D O,k G B I,k E L I]), ([],[k A A A,k A A D,k A A K,k A A T,k O Q G,k O Q O,k O T E,k O T F,k O T I,k O T J,k B L M,k B R L,k E Q M,k A F B,k D G R,k I T R,k B L L,k G A R,k E L I,k E K M,k M D T,k I T T])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))) (.node (.node (.leaf rs13) (.leaf rs14)) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))))) (.node (.node (.node (.node (.leaf rs18) (.leaf rs19)) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.node (.leaf rs25) (.leaf rs26))))) (.node (.node (.node (.leaf rs27) (.leaf rs28)) (.node (.leaf rs29) (.node (.leaf rs30) (.leaf rs31)))) (.node (.node (.leaf rs32) (.leaf rs33)) (.node (.leaf rs34) (.node (.leaf rs35) (.leaf rs36))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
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
  have he10 : EvalCl fn [N O R S,N R S T] := by by_contra hne; exact p10 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [N O R S] := ⟨N O R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 13 14 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [N K O R] := ⟨N K O R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 13 <;> first | rfl | exact absurd hv p12⟩
  have he13 : EvalCl fn [N I L S,N D F G] := by by_contra hne; exact p13 ⟨(by cases hv : fn 6 9 14 <;> first | rfl | exact absurd ⟨N I L S, by simp, hv⟩ hne), (by cases hv : fn 2 4 5 <;> first | rfl | exact absurd ⟨N D F G, by simp, hv⟩ hne)⟩
  have he14 : EvalCl fn [N I L S] := ⟨N I L S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 14 <;> first | rfl | exact absurd hv p14⟩
  have he15 : EvalCl fn [P M O R] := ⟨P M O R, List.Mem.head _, p15⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact he15
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3.main
