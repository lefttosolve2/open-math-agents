import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H3.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (3566 original clauses, 651
learned clauses, 19867 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4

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

private def initClausesT : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [P K O R], [N I K M,N I K O], [N I K M], [N F G I], [P E F G]]
private def initClausesF : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [N O R S], [P K O R], [N I K M,N I K O], [N I K M], [N F G I], [N E F G]]

private def spT0 : List (OrigSpec) := [
  .m1F A B D F, .m2F A B D F, .m3F A B D F, .m1F A B E F, .m3F A B E F, .m1T A B F G, .m1F A B F I, .m3F A B F L,
  .m3F A B F M, .m3F A B L O, .m2F A D E F, .m3F A D E F, .m3T A D E G, .m1F A D E I, .m1T A D F G, .m3T A D F G,
  .m3T A E F G, .m3F A E F L, .m3F A E F M, .m1F A E G I, .m3F A E L M, .m3F A E L O, .m3F A F I M, .m3F A F L M,
  .m3F A F L O, .m1F B D E F, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m3F B D E L
]
private def spT1 : List (OrigSpec) := [
  .m3F B D E Q, .m3T B D F G, .m1F B D F I, .m1T B D F I, .m3T B D F I, .m1T B D F K, .m3T B D F K, .m1F B D F M,
  .m3F B D G K, .m1T B D I K, .m1F B D I L, .m3F B D I L, .m1F B E F I, .m2T B E F K, .m3T B E F K, .m3F B E F L,
  .m1F B E G K, .m2T B E I K, .m1F B E J K, .m3F B E L M, .m3F B E L Q, .m3F B F G I, .m3F B F I K, .m3T B F I K,
  .m3F B F I L, .m3F B F I M, .m3F B F I O, .m1F B F K L, .m3F B F L M, .m3F B F L O, .m3F B F L Q, .m3F B I L M
]
private def spT2 : List (OrigSpec) := [
  .m3F B I L Q, .m3F B L M O, .m3F B L M Q, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m3T D E F I,
  .m1T D E F J, .m2T D E F J, .m1F D E F K, .m1T D E F K, .m2T D E F K, .m3T D E F K, .m1F D E F L, .m1T D E F L,
  .m3F D E F M, .m1F D E G I, .m1T D E G I, .m2F D E G I, .m3F D E G I, .m2T D E G J, .m3T D E G J, .m1F D E G K,
  .m1T D E G K, .m3F D E G K, .m3T D E G K, .m3F D E G L, .m2T D E I J, .m1F D E I K, .m1T D E I K, .m3T D E I K
]
private def spT3 : List (OrigSpec) := [
  .m3F D E I L, .m1F D E I M, .m2T D E J M, .m3T D E J M, .m1F D E K L, .m2T D E K M, .m3T D E K M, .m1F D E L M,
  .m1F D E M O, .m2F D F G I, .m3F D F G I, .m2T D F G J, .m3T D F G K, .m2T D F I J, .m2T D F I K, .m3T D F I K,
  .m2F D F I L, .m3F D F I L, .m3F D F K L, .m2F D F L M, .m3F D F L M, .m2F D F L O, .m2F D F L Q, .m3F D F L Q,
  .m2T D G I J, .m3T D G I J, .m1T D G I K, .m2F D G I K, .m2T D G I K, .m3T D G I K, .m1F D G I L, .m1T D G J K
]
private def spT4 : List (OrigSpec) := [
  .m3T D G J K, .m2T D G J M, .m3T D G J M, .m2T D G J Q, .m3T D G J Q, .m2F D I J K, .m3F D I J K, .m2F D J K L,
  .m3F D J K L, .m1T E F G I, .m2F E F G I, .m2T E F G J, .m3T E F G J, .m2T E F G K, .m1T E F G L, .m3T E F G L,
  .m1T E F I K, .m2T E F I K, .m3F E F I K, .m3T E F I K, .m1F E F I L, .m1T E F I L, .m2F E F I L, .m2T E F I L,
  .m3F E F I L, .m2F E F I M, .m2F E F I O, .m3F E F I O, .m3F E F I Q, .m1F E F K L, .m1F E F L M, .m2F E F L M
]
private def spT5 : List (OrigSpec) := [
  .m2T E F L M, .m3F E F L M, .m3T E F L M, .m1F E F L O, .m2F E F L O, .m3F E F L O, .m2F E F L Q, .m3F E F L Q,
  .m3F E F L S, .m2F E F M S, .m3F E F M S, .m2F E F O Q, .m2F E F Q S, .m2T E G I J, .m3T E G I J, .m1F E G I K,
  .m3F E G I K, .m3T E G I K, .m1F E G I L, .m2F E G I L, .m3F E G I L, .m2F E G I M, .m2F E G I O, .m3F E G I O,
  .m2T E G J M, .m3T E G J M, .m3F E G K L, .m2F E G K M, .m2T E G K M, .m3T E G O Q, .m1F E I J K, .m1T E I J L
]
private def spT6 : List (OrigSpec) := [
  .m1T E I K M, .m3F E I K M, .m3F E I K O, .m2F E I L M, .m1F E I L O, .m2F E I L S, .m3F E I L S, .m2F E J K L,
  .m3F E J K L, .m3F E L M O, .m3F E L M Q, .m3T E L O Q, .m2T E M O S, .m3F E M Q R, .m1F F G I J, .m1F F G I K,
  .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M,
  .m3F F G I M, .m1F F G I O, .m2F F G I Q, .m1F F G J K, .m3T F G J L, .m1F F G L M, .m3F F G L M, .m1F F I J K
]
private def spT7 : List (OrigSpec) := [
  .m3F F I J K, .m2T F I J Q, .m2T F I J R, .m2F F I K L, .m2F F I K M, .m3F F I K O, .m2F F I K Q, .m3T F I K Q,
  .m2T F I K R, .m3T F I K R, .m1F F I L M, .m2F F I L M, .m2T F I L M, .m3F F I L M, .m1T F I L O, .m2T F I L O,
  .m3T F I L O, .m1F F I L Q, .m2F F I L Q, .m2T F I L Q, .m3F F I L Q, .m2F F I L S, .m3F F I L S, .m1F F I M O,
  .m2F F I M O, .m3F F I M Q, .m3T F I O Q, .m2F F J K L, .m3F F J K L, .m3T F J Q R, .m2T F K L M, .m1F F K L Q
]
private def spT8 : List (OrigSpec) := [
  .m2T F K M R, .m3T F K M R, .m3T F K O S, .m2T F K R S, .m1F F L M O, .m2F F L M O, .m2T F L M O, .m3F F L M O,
  .m3T F L M O, .m1F F L M Q, .m2F F L M Q, .m3F F L M Q, .m3T F L M Q, .m2F F L M S, .m3F F L M S, .m2F F L O Q,
  .m3F F L O Q, .m3T F L O Q, .m2F F L O S, .m3F F L O S, .m3F F L Q R, .m2F F L Q S, .m3F F L Q S, .m2F F L Q T,
  .m3F F L Q T, .m2F F M O Q, .m3F F M O Q, .m3F F M Q R, .m3T F M Q S, .m2F F Q S T, .m3F F Q S T, .m2F G I J K
]
private def spT9 : List (OrigSpec) := [
  .m1T G I J L, .m1T G I J R, .m1F G I K L, .m2F G I K L, .m3F G I K L, .m2F G I K M, .m3F G I K M, .m1T G I K O,
  .m3T G I K Q, .m2T G I K R, .m2F G I L M, .m3T G I L M, .m2T G I L O, .m3T G I L O, .m2F G I L Q, .m3F G I L Q,
  .m2F G I L S, .m3F G I L S, .m2T G I M O, .m3F G I M O, .m2F G J K L, .m3F G J K L, .m3T G J K O, .m3T G J O Q,
  .m3T G J O R, .m3T G J Q R, .m2T G K L M, .m3T G K L M, .m1F G K M O, .m3F G K M O, .m1T G K O Q, .m3T G K O Q
]
private def spT10 : List (OrigSpec) := [
  .m2T G K O R, .m3T G K O R, .m2T G L M O, .m2F G L M Q, .m3F G L O Q, .m2T G L Q R, .m1F I J K M, .m1F I J K O,
  .m1F I J K Q, .m2T I J K Q, .m2F I J L M, .m3F I J M Q, .m1F I J M R, .m2F I J O Q, .m2F I J R S, .m1T I K L M,
  .m3T I K L M, .m1T I K L O, .m1F I K M O, .m2F I K M O, .m3F I K M O, .m2F I K M Q, .m3F I K M Q, .m1F I K M R,
  .m3F I K M R, .m1T I K O Q, .m2F I K O Q, .m3F I K O Q, .m3T I K O Q, .m2T I K O R, .m3T I K O R, .m2F I K O S
]
private def spT11 : List (OrigSpec) := [
  .m2F I K Q R, .m2T I K Q R, .m3T I K Q R, .m2F I K R S, .m3F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O,
  .m2F I L M Q, .m2T I L M Q, .m3F I L M Q, .m3F I L M S, .m3T I L M S, .m1T I L O Q, .m3T I L O Q, .m2T I L O R,
  .m3T I L O R, .m1T I L O S, .m3T I L O S, .m3F I L Q S, .m3F I L Q T, .m3F I L R S, .m2F I L S T, .m2F I M O Q,
  .m2T I M O Q, .m2T I M O R, .m2T I M Q R, .m3T I M Q R, .m3F I O Q R, .m1F J K L M, .m1F J K L O, .m1F J K M O
]
private def spT12 : List (OrigSpec) := [
  .m2T J K M O, .m3F J K M O, .m2T J K M R, .m3T J K M R, .m2T J K O Q, .m3T J K O Q, .m2T J K O R, .m3T J K O R,
  .m1T J K O S, .m2T J K Q R, .m2T J K R S, .m1T J L O Q, .m1T J M O Q, .m1T J M O R, .m3T J M O R, .m1T J M Q R,
  .m3T J M Q R, .m2F J Q R S, .m3F J Q R S, .m2T K L M O, .m1T K L M Q, .m3T K L M Q, .m1F K L O Q, .m2T K L O Q,
  .m2T K L Q R, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m1F K M O S, .m3F K M Q R, .m2T K O Q R, .m3F K O Q R
]
private def spT13 : List (OrigSpec) := [
  .m1F L M O Q, .m2F L M O Q, .m1F L M O R, .m2F L M Q R, .m3F L M Q R, .m1F L M R S, .m1F L M S T, .m1F L O Q R,
  .m2F L O Q R, .m2T L O Q R, .m3F L O Q R, .m1T L O Q S, .m2F L O Q S, .m3T L O Q S, .m2F L O Q T, .m3F L O Q T,
  .m2F L O R S, .m3F L O R S, .m2F L O R T, .m3F L O R T, .m2F L O S T, .m3F L O S T, .m1F L Q R S, .m2F L Q S T,
  .m3F L Q S T, .m1F M O Q R, .m2T M O Q R, .m2F M O Q T, .m2F M O R S, .m2F M O R T, .m2F M O S T, .m2F M Q R S
]
private def spT14 : List (OrigSpec) := [
  .m2F M Q S T, .m3F O Q R S, .m2T O Q R T, .m2F O Q S T, .m3T O Q S T, .m2F O R S T, .m3F O R S T, .m1F Q R S T,
  .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F J, .k5 A B D G I, .k5 A B D G J, .k5 A B D I J, .k5 A B D J M,
  .k5 A B D J Q, .k5 A B D K M, .k5 A B E F G, .k5 A B E G J, .k5 A B E I J, .k5 A B E I K, .k5 A B E K M, .k5 A B F G J,
  .k5 A B F G K, .k5 A B F I J, .k5 A B F I K, .k5 A B G I J, .k5 A B I L O, .k5 A D E F G, .k5 A D E G J, .k5 A D E I J
]
private def spT15 : List (OrigSpec) := [
  .k5 A D E J M, .k5 A D E K M, .k5 A D E K O, .k5 A D F I K, .k5 A D F R S, .k5 A D G I J, .k5 A D G I O, .k5 A D G J M,
  .k5 A D G J Q, .k5 A D G J R, .k5 A D G K M, .k5 A D J M R, .k5 A E F G J, .k5 A E F G K, .k5 A E F I K, .k5 A E F L Q,
  .k5 A E F M Q, .k5 A E F O Q, .k5 A E G I J, .k5 A E G K R, .k5 A E I L O, .k5 A F I L O, .k5 A G I L O, .k5 A G J O Q,
  .k5 A G J O R, .k5 A G J Q R, .k5 A G J R S, .k5 A G K M O, .k5 A J K O R, .k5 A M O Q T, .k5 B D F I J, .k5 B D F I K
]
private def spT16 : List (OrigSpec) := [
  .k5 B D F K Q, .k5 B D F L M, .k5 B D F L Q, .k5 B D F O Q, .k5 B D G I J, .k5 B D G J M, .k5 B D G J O, .k5 B D G J Q,
  .k5 B D G J R, .k5 B D I K Q, .k5 B D I K R, .k5 B D I L O, .k5 B D J M R, .k5 B D K M Q, .k5 B D K M R, .k5 B D K O R,
  .k5 B E G I J, .k5 B E G K R, .k5 B E I K Q, .k5 B E I K R, .k5 B E I L O, .k5 B E J M R, .k5 B E K M Q, .k5 B E L M O,
  .k5 B F G K R, .k5 B F G M O, .k5 B F I K O, .k5 B F I K Q, .k5 B F I K R, .k5 B F I K S, .k5 B F I L O, .k5 B F I M O
]
private def spT17 : List (OrigSpec) := [
  .k5 B F I M Q, .k5 B F I M R, .k5 B F I O Q, .k5 B F K M R, .k5 B F K O R, .k5 B F L O Q, .k5 B F L O R, .k5 B G K M R,
  .k5 B G K O R, .k5 B I L M O, .k5 B I L M Q, .k5 B I L O Q, .k5 B I M O R, .k5 B J K O R, .k5 B K L M Q, .k5 D E F G J,
  .k5 D E F G K, .k5 D E F G M, .k5 D E F G O, .k5 D E F I J, .k5 D E F I K, .k5 D E F I M, .k5 D E F I O, .k5 D E F I R,
  .k5 D E F J M, .k5 D E F J Q, .k5 D E F J R, .k5 D E F K R, .k5 D E F L M, .k5 D E F L Q, .k5 D E F M O, .k5 D E F M R
]
private def spT18 : List (OrigSpec) := [
  .k5 D E G I J, .k5 D E G I K, .k5 D E G J M, .k5 D E G J O, .k5 D E G J Q, .k5 D E G K M, .k5 D E G K Q, .k5 D E G K R,
  .k5 D E G L O, .k5 D E G M O, .k5 D E G O R, .k5 D E I J Q, .k5 D E I K Q, .k5 D E I K R, .k5 D E I K S, .k5 D E I L M,
  .k5 D E I L O, .k5 D E I M O, .k5 D E I M Q, .k5 D E I O Q, .k5 D E J M R, .k5 D E J O R, .k5 D E K M Q, .k5 D E K M R,
  .k5 D E K M S, .k5 D E K M T, .k5 D E K O R, .k5 D E L M O, .k5 D E L M Q, .k5 D E L O Q, .k5 D E L Q R, .k5 D F G J M
]
private def spT19 : List (OrigSpec) := [
  .k5 D F G K O, .k5 D F G K Q, .k5 D F I J R, .k5 D F I K O, .k5 D F I K Q, .k5 D F I K R, .k5 D F I K S, .k5 D F I L O,
  .k5 D F I O R, .k5 D F I Q R, .k5 D F I R S, .k5 D F J M Q, .k5 D F J M R, .k5 D F J O Q, .k5 D F J O R, .k5 D F J Q R,
  .k5 D F J R S, .k5 D F K M Q, .k5 D F K M R, .k5 D F K O Q, .k5 D F K O R, .k5 D F K Q R, .k5 D F L M O, .k5 D F L M R,
  .k5 D F L O Q, .k5 D F L Q R, .k5 D F M Q R, .k5 D G I J Q, .k5 D G I J R, .k5 D G I K Q, .k5 D G I K R, .k5 D G I K S
]
private def spT20 : List (OrigSpec) := [
  .k5 D G I L O, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R, .k5 D G I O Q, .k5 D G I O R, .k5 D G I Q R, .k5 D G I R S,
  .k5 D G J K O, .k5 D G J K Q, .k5 D G J L O, .k5 D G J M O, .k5 D G J M Q, .k5 D G J M R, .k5 D G J O Q, .k5 D G J O R,
  .k5 D G J Q R, .k5 D G J R S, .k5 D G K M O, .k5 D G K M Q, .k5 D G K M R, .k5 D G K O Q, .k5 D G K O R, .k5 D G K Q R,
  .k5 D G L M O, .k5 D G M R S, .k5 D G O Q R, .k5 D I K O Q, .k5 D I K O R, .k5 D I K Q R, .k5 D I L M O, .k5 D I L M R
]
private def spT21 : List (OrigSpec) := [
  .k5 D I L M S, .k5 D I L O Q, .k5 D I L O R, .k5 D I L Q R, .k5 D I M R S, .k5 D J K M R, .k5 D J K O Q, .k5 D J K O R,
  .k5 D K L M O, .k5 D K L M S, .k5 D K M Q R, .k5 D M O Q R, .k5 E F G J M, .k5 E F G J Q, .k5 E F G K M, .k5 E F G K R,
  .k5 E F G M O, .k5 E F G O Q, .k5 E F G Q R, .k5 E F I J Q, .k5 E F I K O, .k5 E F I K Q, .k5 E F I K R, .k5 E F I K S,
  .k5 E F I L M, .k5 E F I L O, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O Q, .k5 E F K M O, .k5 E F K M Q, .k5 E F K M R
]
private def spT22 : List (OrigSpec) := [
  .k5 E F K O Q, .k5 E F K O R, .k5 E F L M O, .k5 E F L M Q, .k5 E F L M R, .k5 E F L O Q, .k5 E F L O R, .k5 E F L Q R,
  .k5 E F L Q T, .k5 E F M O Q, .k5 E F M O R, .k5 E G I K O, .k5 E G I K Q, .k5 E G I K R, .k5 E G I K S, .k5 E G I L M,
  .k5 E G I L O, .k5 E G I L S, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R,
  .k5 E G K M O, .k5 E G K M Q, .k5 E G K M R, .k5 E G K O Q, .k5 E G K O R, .k5 E G L M O, .k5 E G L M Q, .k5 E G L O Q
]
private def spT23 : List (OrigSpec) := [
  .k5 E G L O R, .k5 E G M O Q, .k5 E I K O Q, .k5 E I K O R, .k5 E I K Q R, .k5 E I L M O, .k5 E I L O Q, .k5 E I L O R,
  .k5 E I L O S, .k5 E I L Q S, .k5 E I L Q T, .k5 E I M O R, .k5 E J K O Q, .k5 E J K O R, .k5 E K L M O, .k5 E K L M Q,
  .k5 E K M Q R, .k5 E K O Q R, .k5 E M O Q R, .k5 F G K O R, .k5 F I K O R, .k5 F I K Q R, .k5 F I L M O, .k5 F I L M R,
  .k5 F I L M S, .k5 F I L O Q, .k5 F I L O R, .k5 F I O Q R, .k5 F J K M R, .k5 F J K O Q, .k5 F J K O R, .k5 F K L M O
]
private def spT24 : List (OrigSpec) := [
  .k5 F L M O Q, .k5 F L M O R, .k5 F L M O T, .k5 G I J O R, .k5 G I J Q R, .k5 G I J R S, .k5 G I K O Q, .k5 G I K O R,
  .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L M S, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S,
  .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L S T, .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q R, .k5 G I M Q S,
  .k5 G I O Q R, .k5 G I R S T, .k5 G J K O Q, .k5 G J K O R, .k5 G J L M Q, .k5 G J M R S, .k5 G J O Q R, .k5 G J O S T
]
private def spT25 : List (OrigSpec) := [
  .k5 G J Q R T, .k5 G J Q S T, .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M S, .k5 G K L Q R, .k5 G K M O Q,
  .k5 G K M O R, .k5 G K M Q R, .k5 G K M R S, .k5 G K O Q R, .k5 G K Q R T, .k5 G L M O R, .k5 G L M Q R, .k5 G M O Q R,
  .k5 G M R S T, .k5 G O Q S T, .k5 I K L M O, .k5 I K L M Q, .k5 I K L M R, .k5 I K L M S, .k5 I K O Q R, .k5 I L M O Q,
  .k5 I L M O R, .k5 I L M O T, .k5 I L M Q R, .k5 I L M Q T, .k5 I L M S T, .k5 I L O Q R, .k5 I L O Q T, .k5 I L O R T
]
private def spT26 : List (OrigSpec) := [
  .k5 I L O S T, .k5 I L Q S T, .k5 I M O Q R, .k5 I M R S T, .k5 J K M O Q, .k5 J K M O R, .k5 J K M Q R, .k5 J K M Q S,
  .k5 J K M R S, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O Q T, .k5 J K O R T, .k5 J K O S T, .k5 J K Q R T, .k5 J K Q S T,
  .k5 J K R S T, .k5 J L M Q R, .k5 J L Q R T, .k5 J M O Q R, .k5 J M O S T, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T,
  .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M S T, .k5 K L Q R T
]
private def spT27 : List (OrigSpec) := [
  .k5 K L Q S T, .k5 K L R S T, .k5 K M O Q R, .k5 K M O S T, .k5 K M R S T, .k5 M O Q S T, .k6 A B D E F I, .k6 A B D E F L,
  .k6 A B D E F M, .k6 A B D E F O, .k6 A B D E F Q, .k6 A B D E F S, .k6 A B D E F T, .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E K L,
  .k6 A B D E L M, .k6 A B D E L O, .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E M O, .k6 A B D E M Q, .k6 A B D E M S,
  .k6 A B D E O Q, .k6 A B D E O S, .k6 A B D E Q S, .k6 A B D E S T, .k6 A B D F I L, .k6 A B D F L M, .k6 A B D F L Q, .k6 A B D F M O
]
private def spT28 : List (OrigSpec) := [
  .k6 A B D F M Q, .k6 A B D F O Q, .k6 A B D G K L, .k6 A B D I L M, .k6 A B D I L Q, .k6 A B D I L S, .k6 A B D J K L, .k6 A B D L M O,
  .k6 A B D L M S, .k6 A B D L O S, .k6 A B D L Q S, .k6 A B D Q S T, .k6 A B E F I L, .k6 A B E F L M, .k6 A B E F Q S, .k6 A B E F Q T,
  .k6 A B E F S T, .k6 A B E I L M, .k6 A B E I L Q, .k6 A B E I L S, .k6 A B E K O Q, .k6 A B E L M O, .k6 A B E L M Q, .k6 A B E L M S,
  .k6 A B E L M T, .k6 A B E L O Q, .k6 A B E L O S, .k6 A B E L Q S, .k6 A B E M R S, .k6 A B E M S T, .k6 A B E Q S T, .k6 A B F G I L
]
private def spT29 : List (OrigSpec) := [
  .k6 A B F I L M, .k6 A B F I L Q, .k6 A B F I L S, .k6 A B F I O Q, .k6 A B F K O Q, .k6 A B F L M O, .k6 A B F L M Q, .k6 A B F L M S,
  .k6 A B F L M T, .k6 A B F L O Q, .k6 A B F L O S, .k6 A B F L Q S, .k6 A B F L Q T, .k6 A B F L R S, .k6 A B F L S T, .k6 A B F M Q R,
  .k6 A B F M Q S, .k6 A B F M S T, .k6 A B F O Q R, .k6 A B F Q S T, .k6 A B I L M Q, .k6 A B I L M S, .k6 A B I L Q S, .k6 A B I L Q T,
  .k6 A B I L S T, .k6 A B I Q S T, .k6 A B L M O Q, .k6 A B L M O S, .k6 A B L M O T, .k6 A B L M Q S, .k6 A B L M Q T, .k6 A B L M S T
]
private def spT30 : List (OrigSpec) := [
  .k6 A B L O Q R, .k6 A B L O S T, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B O Q R S, .k6 A D E F I L,
  .k6 A D E F I O, .k6 A D E F K L, .k6 A D E F K S, .k6 A D E F L M, .k6 A D E F L O, .k6 A D E F L S, .k6 A D E F L T, .k6 A D E F M Q,
  .k6 A D E F M S, .k6 A D E F M T, .k6 A D E F O Q, .k6 A D E F O S, .k6 A D E F O T, .k6 A D E F Q S, .k6 A D E F Q T, .k6 A D E F S T,
  .k6 A D E G I L, .k6 A D E G K L, .k6 A D E I L M, .k6 A D E I L S, .k6 A D E I L T, .k6 A D E I O Q, .k6 A D E J K L, .k6 A D E L M O
]
private def spT31 : List (OrigSpec) := [
  .k6 A D E L M Q, .k6 A D E L M S, .k6 A D E L M T, .k6 A D E L O Q, .k6 A D E L O S, .k6 A D E L Q S, .k6 A D E L Q T, .k6 A D E L S T,
  .k6 A D E M S T, .k6 A D E Q S T, .k6 A D F G I L, .k6 A D F I K L, .k6 A D F I L M, .k6 A D F K O Q, .k6 A D F L M O, .k6 A D F L M Q,
  .k6 A D F L M S, .k6 A D F L O Q, .k6 A D F L O S, .k6 A D F L S T, .k6 A D G I L Q, .k6 A D I L Q S, .k6 A E F I K L, .k6 A E F I L M,
  .k6 A E F I L Q, .k6 A E F I L S, .k6 A E F I L T, .k6 A E F K O Q, .k6 A E F L M O, .k6 A E F L M Q, .k6 A E F L M S, .k6 A E F L M T
]
private def spT32 : List (OrigSpec) := [
  .k6 A E F L O Q, .k6 A E F L O S, .k6 A E F L Q S, .k6 A E F M O T, .k6 A E F M S T, .k6 A E F Q S T, .k6 A E G I L M, .k6 A E I L M Q,
  .k6 A E L O R S, .k6 A E L Q R S, .k6 A E M O R S, .k6 A E M Q R S, .k6 A E O Q R S, .k6 A F G I K L, .k6 A F G I K M, .k6 A F G I L Q,
  .k6 A F G I L S, .k6 A F G J K L, .k6 A F G K O Q, .k6 A F G L Q S, .k6 A F I L M Q, .k6 A F I L M S, .k6 A F I L Q S, .k6 A F I L Q T,
  .k6 A F I L S T, .k6 A F I M O Q, .k6 A F L M O Q, .k6 A F L M O S, .k6 A F L M O T, .k6 A F L M Q S, .k6 A F L M Q T, .k6 A F L M S T
]
private def spT33 : List (OrigSpec) := [
  .k6 A F L O S T, .k6 A F L Q R S, .k6 A F L Q S T, .k6 A F M Q R S, .k6 A F O Q R S, .k6 A G I Q S T, .k6 A G K L Q S, .k6 A J K L Q S,
  .k6 A L M O R S, .k6 A L M Q S T, .k6 A L O Q R S, .k6 A L O Q R T, .k6 A L O R S T, .k6 A M O Q R S, .k6 A M O R S T, .k6 A M Q R S T,
  .k6 A O Q R S T, .k6 B D E F I L, .k6 B D E F I M, .k6 B D E F I O, .k6 B D E F I Q, .k6 B D E F I S, .k6 B D E F I T, .k6 B D E F J K,
  .k6 B D E F K L, .k6 B D E F K M, .k6 B D E F L M, .k6 B D E F L O, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T, .k6 B D E F M O
]
private def spT34 : List (OrigSpec) := [
  .k6 B D E F M Q, .k6 B D E F M S, .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F O S, .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E F S T,
  .k6 B D E G I L, .k6 B D E G I M, .k6 B D E G I O, .k6 B D E G I S, .k6 B D E G K L, .k6 B D E G K M, .k6 B D E G L M, .k6 B D E G L Q,
  .k6 B D E G L S, .k6 B D E I K L, .k6 B D E I K M, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I L T, .k6 B D E J K L,
  .k6 B D E K L Q, .k6 B D E K O Q, .k6 B D E L M O, .k6 B D E L M Q, .k6 B D E L M S, .k6 B D E L M T, .k6 B D E L O S, .k6 B D E M S T
]
private def spT35 : List (OrigSpec) := [
  .k6 B D F G I L, .k6 B D F I K L, .k6 B D F I K M, .k6 B D F I L M, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I M O,
  .k6 B D F I R S, .k6 B D F J K L, .k6 B D F J R S, .k6 B D F K O Q, .k6 B D F L M O, .k6 B D F L M Q, .k6 B D F L M S, .k6 B D F L M T,
  .k6 B D F L O Q, .k6 B D F L O S, .k6 B D F L Q S, .k6 B D F L Q T, .k6 B D F L S T, .k6 B D F M Q R, .k6 B D G I L M, .k6 B D G I L Q,
  .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I M Q, .k6 B D G I S T, .k6 B D G J K L, .k6 B D G K L Q, .k6 B D G K M O, .k6 B D G K O Q
]
private def spT36 : List (OrigSpec) := [
  .k6 B D G L O S, .k6 B D G L Q S, .k6 B D I L Q S, .k6 B D M Q R S, .k6 B E F I K M, .k6 B E F I L M, .k6 B E F I L Q, .k6 B E F I L S,
  .k6 B E F L M O, .k6 B E F L M Q, .k6 B E F L M S, .k6 B E F L M T, .k6 B E F L O Q, .k6 B E F L O S, .k6 B E F L Q S, .k6 B E F Q S T,
  .k6 B E G I L M, .k6 B E G I L Q, .k6 B E G I L S, .k6 B E I K M Q, .k6 B E I K O S, .k6 B E I L M Q, .k6 B E I L M S, .k6 B E I L Q S,
  .k6 B E L Q S T, .k6 B E M Q R S, .k6 B F G I K L, .k6 B F G I K M, .k6 B F G I L M, .k6 B F G I L Q, .k6 B F G I L S, .k6 B F G I L T
]
private def spT37 : List (OrigSpec) := [
  .k6 B F G I M Q, .k6 B F G I O Q, .k6 B F G I Q S, .k6 B F G J K L, .k6 B F G K O Q, .k6 B F G K O S, .k6 B F G L O Q, .k6 B F G L Q S,
  .k6 B F I K M O, .k6 B F I K O Q, .k6 B F I K O S, .k6 B F I L M Q, .k6 B F I L M S, .k6 B F I L M T, .k6 B F I L Q S, .k6 B F I L Q T,
  .k6 B F I L S T, .k6 B F I Q R S, .k6 B F I Q S T, .k6 B F K M O Q, .k6 B F K M O S, .k6 B F L M O Q, .k6 B F L M O S, .k6 B F L M O T,
  .k6 B F L M Q S, .k6 B F L M Q T, .k6 B F L M R S, .k6 B F L M S T, .k6 B F L O Q T, .k6 B F L O R S, .k6 B F L O S T, .k6 B F L Q R S
]
private def spT38 : List (OrigSpec) := [
  .k6 B F L Q S T, .k6 B F M O R S, .k6 B F M O S T, .k6 B F M Q R S, .k6 B F O Q R S, .k6 B G I M Q S, .k6 B I L M Q S, .k6 B I L M Q T,
  .k6 B I L M R S, .k6 B I L M S T, .k6 B I L Q S T, .k6 B I M Q R S, .k6 B I M R S T, .k6 B L M O R S, .k6 B L M O S T, .k6 B L M Q S T,
  .k6 B L O Q R S, .k6 B L O Q R T, .k6 B L O R S T, .k6 B L Q R S T, .k6 B M O Q R S, .k6 B M O R S T, .k6 B M Q R S T, .k6 B O Q R S T,
  .k6 D E F I L Q, .k6 D E F I L S, .k6 D E F L M O, .k6 D E F L M Q, .k6 D E F L O S, .k6 D E F L Q S, .k6 D E L Q R S, .k6 D F I L Q S
]
private def spT39 : List (OrigSpec) := [
  .k6 D F L M O Q, .k6 D F L M O T, .k6 D F L M R S, .k6 D F L M S T, .k6 D F L O R S, .k6 D F L O S T, .k6 D F L Q R S, .k6 D G I L S T,
  .k6 D G I M O Q, .k6 D G I O Q T, .k6 D G J K L Q, .k6 D G J L M T, .k6 D I K M O Q, .k6 D I K O Q S, .k6 D L O Q R T, .k6 D O Q R S T,
  .k6 E F I J K L, .k6 E F I K M O, .k6 E F I K M Q, .k6 E F I K O Q, .k6 E F I K O S, .k6 E F I L M Q, .k6 E F I L M S, .k6 E F I L M T,
  .k6 E F I L Q S, .k6 E F I L Q T, .k6 E F I L R S, .k6 E F I L S T, .k6 E F I M O T, .k6 E F I O Q S, .k6 E F I Q R S, .k6 E F I Q S T
]
private def spT40 : List (OrigSpec) := [
  .k6 E F K M O Q, .k6 E F K M O S, .k6 E F K O Q S, .k6 E F K Q R S, .k6 E F L M O Q, .k6 E F L M O S, .k6 E F L M O T, .k6 E F L M Q S,
  .k6 E F L M Q T, .k6 E F L M R S, .k6 E F L M S T, .k6 E F L O Q S, .k6 E F L O Q T, .k6 E F L O R S, .k6 E F L O S T, .k6 E F L Q R S,
  .k6 E F L Q S T, .k6 E F L R S T, .k6 E F M O R S, .k6 E F M Q R S, .k6 E F M R S T, .k6 E F O Q R S, .k6 E G I K M O, .k6 E G I K O Q,
  .k6 E G I L M Q, .k6 E G I L M S, .k6 E G I L Q S, .k6 E G I L Q T, .k6 E G I L S T, .k6 E G I M O Q, .k6 E G I M O T, .k6 E G I M Q T
]
private def spT41 : List (OrigSpec) := [
  .k6 E G I O S T, .k6 E G K Q R S, .k6 E G L Q S T, .k6 E I K M O Q, .k6 E I K M O T, .k6 E I K M Q S, .k6 E I K M Q T, .k6 E I O Q R S,
  .k6 E L M O R S, .k6 E L M Q R S, .k6 E L M R S T, .k6 E L O Q R S, .k6 E L O R S T, .k6 E L Q R S T, .k6 E M O Q R S, .k6 E M Q R S T,
  .k6 E O Q R S T, .k6 F G I K M O, .k6 F G I K M Q, .k6 F G I K O Q, .k6 F G I K R S, .k6 F G I L M Q, .k6 F G I L M S, .k6 F G I L M T,
  .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I L S T, .k6 F G I M O Q, .k6 F G I M O S, .k6 F G I M O T, .k6 F G I M Q S, .k6 F G I M Q T
]
private def spT42 : List (OrigSpec) := [
  .k6 F G I M R S, .k6 F G I O Q T, .k6 F G I Q R S, .k6 F G I Q S T, .k6 F G J K L Q, .k6 F G J K L T, .k6 F G J K M Q, .k6 F G J M O Q,
  .k6 F G J O S T, .k6 F G J Q R S, .k6 F G K M O Q, .k6 F G K M O S, .k6 F G K M Q S, .k6 F G K O Q S, .k6 F G K O Q T, .k6 F G K Q R S,
  .k6 F G L M O Q, .k6 F G L M O S, .k6 F G L M O T, .k6 F G L M Q S, .k6 F G L M Q T, .k6 F G L M R S, .k6 F G L M S T, .k6 F G L O Q R,
  .k6 F G L O Q S, .k6 F G L O R S, .k6 F G L O S T, .k6 F G L Q R S, .k6 F G L Q S T, .k6 F G M O R S, .k6 F G M Q R S, .k6 F G M Q S T
]
private def spT43 : List (OrigSpec) := [
  .k6 F G O Q R S, .k6 F I K M O Q, .k6 F I K M O T, .k6 F I K M Q S, .k6 F I K O Q S, .k6 F I K Q R S, .k6 F I L M Q S, .k6 F I L M Q T,
  .k6 F I L M R S, .k6 F I L M S T, .k6 F I L Q R S, .k6 F I L Q S T, .k6 F I M Q R S, .k6 F I M R S T, .k6 F I O Q R S, .k6 F I O R S T,
  .k6 F L M O Q R, .k6 F L M O Q S, .k6 F L M O R S, .k6 F L M O S T, .k6 F L M Q R S, .k6 F L M Q S T, .k6 F L O Q R S, .k6 F L O Q R T,
  .k6 F L O R S T, .k6 F L Q R S T, .k6 F M O Q R S, .k6 F M O R S T, .k6 F M Q R S T, .k6 F O Q R S T, .k6 G I L Q S T, .k6 I J K L Q S
]
private def spT44 : List (OrigSpec) := [
  .k6 I J M R S T, .k6 I J Q R S T, .k6 I K M O Q R, .k6 I K M O R S, .k6 I K M O S T, .k6 I K M Q R S, .k6 I K O Q R S, .k6 I M O Q R S,
  .k6 I M O R S T, .k6 I M Q R S T, .k6 L M O Q R S, .k6 L M O R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j35 A F B B D E,
  .j44 A G B F D E, .j44 A G E F B D, .j35 A G F B D E, .j44 A I B F D E, .j44 A I E F B D, .j35 A I B D E F, .j35 A I F B D E, .j35 A I F D E G,
  .j44 A K B E D G, .j44 A K B F D E, .j44 A K B F D G, .j44 A K E F B D, .j44 A K E F B G, .j44 A K E F D G, .j44 A K F I D E, .j35 A K I D E F
]
private def spT45 : List (OrigSpec) := [
  .j44 A L B F J K, .j44 A L D F J K, .j44 A L E F J K, .j35 A L B D E F, .j35 A L B D E I, .j35 A L B D E K, .j35 A L B D G K, .j35 A L B G J K,
  .j35 A L E B D F, .j35 A L E B D I, .j35 A L E B D K, .j35 A L E D G K, .j35 A L F B D E, .j35 A L F B D I, .j35 A L F B D K, .j35 A L F D E I,
  .j35 A L F D E K, .j35 A L F D J K, .j35 A M B B E L, .j35 A M B D E F, .j35 A M B D E L, .j35 A M B D G K, .j35 A M B E F L, .j35 A M B F I L,
  .j35 A M E B D F, .j35 A M F B D E, .j35 A M F D E I, .j35 A M F D E K, .j35 A M L B D E, .j35 A M L B F I, .j35 A M L D E F, .j35 A M L D E I
]
private def spT46 : List (OrigSpec) := [
  .j35 A M L D E K, .j35 A M L E F I, .j35 A O B D E F, .j35 A O E B D F, .j35 A O F B D E, .j35 A O L B D E, .j35 A O L B D F, .j35 A O L B E F,
  .j35 A O L B E I, .j35 A O L B E K, .j35 A O L B F I, .j35 A O L D E F, .j35 A O L D E I, .j35 A O L D E M, .j35 A O L D F K, .j35 A O L E F I,
  .j35 A O L F G I, .j35 A O L I K M, .j35 A O M B D E, .j35 A O M B E F, .j35 A O M B E L, .j35 A O M B F L, .j35 A O M D E F, .j35 A O M D E L,
  .j35 A O M D F I, .j35 A O M E F L, .j35 A O M F G I, .j35 A Q M B L O, .j35 A Q M D E L, .j35 A Q M D F L, .j35 A Q O B L M, .j35 A Q O F L M
]
private def spT47 : List (OrigSpec) := [
  .j44 B I E F D G, .j35 B I F D E G, .j44 B K E F D G, .j44 B K E F D I, .j44 B K E F G I, .j44 B K E I D G, .j44 B K E I D J, .j44 B K F G D E,
  .j44 B K F G D J, .j44 B K F I D E, .j44 B K F I D G, .j44 B K F I D J, .j44 B K F I E G, .j44 B L D F J K, .j44 B L E F J K, .j35 B L E D F I,
  .j35 B L E D G I, .j35 B L E D G K, .j35 B L E D I K, .j35 B L E D J K, .j35 B L F D E F, .j35 B L F D E G, .j35 B L F D E I, .j35 B L F D E J,
  .j35 B L F D E K, .j35 B L F D G I, .j35 B L F D G K, .j35 B L F D I K, .j35 B L F D J K, .j35 B L F E G I, .j35 B L F E J K, .j35 B L F F G I
]
private def spT48 : List (OrigSpec) := [
  .j35 B L I D E F, .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D G K, .j44 B M E L F I, .j44 B M F I J K, .j44 B M F L D E, .j35 B M E D I K,
  .j35 B M E D I L, .j35 B M F D E G, .j35 B M F D E K, .j35 B M F D G I, .j35 B M F D G K, .j35 B M F D I K, .j35 B M F D I L, .j35 B M F F I L,
  .j35 B M I D E F, .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D F I, .j35 B M L D F K, .j35 B M L D G I, .j35 B M L D G K,
  .j35 B M L E F I, .j35 B M L F G I, .j35 B M L F I K, .j44 B O F L D E, .j44 B O F L D K, .j44 B O L M D G, .j44 B O L M F I, .j35 B O F D E G
]
private def spT49 : List (OrigSpec) := [
  .j35 B O L D E F, .j35 B O L D E G, .j35 B O L D E K, .j35 B O L D E M, .j35 B O L D F G, .j35 B O L D F I, .j35 B O L D F K, .j35 B O L D F M,
  .j35 B O L D G I, .j35 B O L D K M, .j35 B O L E F I, .j35 B O L E G I, .j35 B O L E K M, .j35 B O L F G I, .j35 B O L F G K, .j35 B O L F I K,
  .j35 B O L F I M, .j35 B O L F K M, .j35 B O L F L M, .j35 B O M D E L, .j35 B O M D F I, .j35 B O M D F K, .j35 B O M D F L, .j35 B O M E F L,
  .j35 B O M F G I, .j35 B O M F I K, .j35 B Q E D I L, .j35 B Q E F I L, .j35 B Q E G K O, .j35 B Q F D G L, .j35 B Q F D I L, .j35 B Q I D G L
]
private def spT50 : List (OrigSpec) := [
  .j35 B Q L D E F, .j35 B Q L D F K, .j35 B Q L D G I, .j35 B Q L E G O, .j35 B Q L E I M, .j35 B Q L E K O, .j35 B Q L F I M, .j35 B Q L F I O,
  .j35 B Q L F K O, .j35 B Q M D E L, .j35 B Q M D F K, .j35 B Q M D F L, .j35 B Q M D G I, .j35 B Q M E F L, .j35 B Q M E K O, .j35 B Q M F I L,
  .j35 B Q M F K O, .j35 B Q M F L O, .j35 B Q O D E F, .j35 B Q O E I K, .j35 B Q O F I K, .j35 B Q O F L M, .j44 B R L O D F, .j44 D K E F F J,
  .j44 D K E F G I, .j44 D K E F G J, .j44 D K E F I J, .j44 D K E I G J, .j44 D K F G G J, .j44 D K F G I J, .j44 D K F I G J, .j44 D L E F G I
]
private def spT51 : List (OrigSpec) := [
  .j44 D L E F G J, .j44 D L E F G K, .j44 D L E F J K, .j44 D L E G J K, .j44 D L G J J K, .j35 D L E F I K, .j35 D L E G I K, .j35 D L E G J K,
  .j35 D L E I J K, .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j44 D M E F F L, .j44 D M E F I K, .j44 D M E F I L, .j44 D M E G J K,
  .j44 D M E I J K, .j44 D M E L F I, .j44 D M E L I K, .j44 D M E L J K, .j44 D M F I J K, .j44 D M F L E I, .j44 D M F L E K, .j44 D M F L I K,
  .j44 D M F L J K, .j44 D M G I J K, .j44 D M G L J K, .j44 D M I L J K, .j35 D M E F I L, .j35 D M E G I K, .j35 D M E G I L, .j35 D M E G J K
]
private def spT52 : List (OrigSpec) := [
  .j44 D O E F I K, .j44 D O E F K M, .j44 D O E L F I, .j44 D O E L F K, .j44 D O E L I K, .j44 D O E L J M, .j44 D O E L K M, .j44 D O E M F K,
  .j44 D O E M F L, .j44 D O E M I K, .j44 D O F I J M, .j44 D O F L I K, .j44 D O F L K M, .j44 D O F M I K, .j44 D O G I J M, .j35 D O E F L M,
  .j35 D O E I K M, .j35 D O F I K M, .j35 D O L F I M, .j35 D O L I K M, .j44 D Q E F F L, .j44 D Q E L I K, .j44 D Q E L K O, .j44 D Q E M F L,
  .j44 D Q E M I K, .j44 D Q E M K O, .j44 D Q E O F L, .j44 D Q E O I K, .j44 D Q E O K M, .j44 D Q F L I K, .j44 D Q F L K O, .j44 D Q F M I K
]
private def spT53 : List (OrigSpec) := [
  .j44 D Q F M K O, .j44 D Q F O I K, .j44 D Q F O K M, .j44 D Q G I J M, .j44 D Q G K J M, .j35 D Q E F I L, .j35 D Q E F I O, .j35 D Q E G I L,
  .j35 D Q E I K O, .j35 D Q E I L M, .j35 D Q E J K L, .j35 D Q M I K O, .j35 D Q O F L M, .j44 D R F I J M, .j44 D R G I J M, .j44 D R I L J M,
  .j44 D R K O J M, .j35 D S E F L M, .j35 D S E F L Q, .j35 D S E I L M, .j35 D S Q F L M, .j44 E K F G G J, .j44 E K F G I J, .j44 E K F I G J,
  .j44 E L F G J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G I J K, .j35 E L I G J K, .j44 E M F G J K, .j44 E M F I J K
]
private def spT54 : List (OrigSpec) := [
  .j44 E M F L G I, .j44 E M F L G K, .j44 E M F L I K, .j44 E M F L J K, .j44 E M G I J K, .j44 E M G L J K, .j44 E M I L G K, .j35 E M F G I K,
  .j35 E M F G I L, .j35 E M L G I K, .j44 E O F I J M, .j44 E O F I K M, .j44 E O F L G I, .j44 E O F L G K, .j44 E O F L I K, .j44 E O F L J M,
  .j44 E O F L K M, .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M I K, .j44 E O G I J M, .j44 E O G I K M, .j44 E O G L J M, .j44 E O G L K M,
  .j44 E O I L G K, .j44 E O I L K M, .j44 E O I M F J, .j44 E O I M G J, .j44 E O J K K M, .j44 E O L M F J, .j44 E O L M F K, .j44 E O L M G J
]
private def spT55 : List (OrigSpec) := [
  .j44 E O L M I K, .j35 E O F G I M, .j35 E O F G K M, .j35 E O F I K M, .j35 E O I F J M, .j35 E O L F I M, .j35 E O L F J M, .j35 E O L F K M,
  .j35 E O L G J M, .j35 E O L G K M, .j35 E O L I K M, .j35 E O M F I K, .j35 E O M F L M, .j35 E O M G I K, .j44 E Q F I G O, .j44 E Q F I J O,
  .j44 E Q F I K O, .j44 E Q F L K O, .j44 E Q F M G I, .j44 E Q F M I K, .j44 E Q F M J O, .j44 E Q F M K O, .j44 E Q F O G I, .j44 E Q F O G J,
  .j44 E Q F O G K, .j44 E Q F O G M, .j44 E Q F O I K, .j44 E Q F O K M, .j44 E Q F O L M, .j44 E Q G I J M, .j44 E Q G I J O, .j44 E Q G I K O
]
private def spT56 : List (OrigSpec) := [
  .j44 E Q G L K O, .j44 E Q G M J O, .j44 E Q G M K O, .j44 E Q G O I K, .j44 E Q G O J M, .j44 E Q G O K M, .j44 E Q I L K O, .j44 E Q I M G O,
  .j44 E Q I M J O, .j44 E Q I M K O, .j44 E Q I O F J, .j44 E Q I O F M, .j44 E Q K M J O, .j44 E Q L M F J, .j44 E Q L M G J, .j44 E Q L O F I,
  .j44 E Q L O F J, .j44 E Q L O F K, .j44 E Q L O G J, .j44 E Q L O G K, .j44 E Q M O F L, .j35 E Q F G I L, .j35 E Q F G I M, .j35 E Q F G I O,
  .j35 E Q F G K O, .j35 E Q F G L M, .j35 E Q F I K O, .j35 E Q F I L M, .j35 E Q F I M O, .j35 E Q F J K L, .j35 E Q F K M O, .j35 E Q F L M O
]
private def spT57 : List (OrigSpec) := [
  .j35 E Q L F I K, .j35 E Q L F I L, .j35 E Q L F I M, .j35 E Q L F I O, .j35 E Q L F K O, .j35 E Q L G K O, .j35 E Q L I K O, .j35 E Q M F I K,
  .j35 E Q M F I L, .j35 E Q M F K O, .j35 E Q M F L O, .j35 E Q M G K O, .j35 E Q M I K O, .j35 E Q O F I K, .j35 E Q O F L M, .j44 E R F L J M,
  .j44 E R F O G I, .j44 E R F Q G I, .j44 E R G Q J M, .j44 E R I O F J, .j44 E R L O F I, .j35 E S F G I L, .j35 E S F G I O, .j35 E S F G I Q,
  .j35 E S F G L M, .j35 E S F I K O, .j35 E S F I L M, .j35 E S F I L Q, .j35 E S F K O Q, .j35 E S F L M O, .j35 E S F L M Q, .j35 E S F L O R
]
private def spT58 : List (OrigSpec) := [
  .j35 E S F L Q R, .j35 E S F M Q R, .j35 E S F O Q R, .j35 E S L F I L, .j35 E S L G K O, .j35 E S L O Q R, .j35 E S M F K O, .j35 E S M F L M,
  .j35 E S M F L O, .j35 E S M F L Q, .j35 E S M G I O, .j35 E S M G I Q, .j35 E S M G J K, .j35 E S M I L M, .j35 E S M L Q R, .j35 E S M O Q R,
  .j35 E S O F L M, .j35 E S O F L Q, .j35 E S O M Q R, .j35 E S Q F I L, .j35 E S Q F I R, .j35 E S Q F L M, .j35 E S Q F L O, .j35 E S Q F L Q,
  .j35 E S Q I K R, .j35 E S Q L M R, .j35 E S Q L O R, .j35 E S Q M O R, .j35 E S Q M Q R, .j35 E T F G I L, .j35 E T F I L Q, .j35 E T F I L S
]
private def spT59 : List (OrigSpec) := [
  .j35 E T F I M O, .j35 E T F K O Q, .j35 E T F L M O, .j35 E T F L M Q, .j35 E T F L M S, .j35 E T F L O S, .j35 E T F L Q S, .j35 E T L M Q S,
  .j35 E T S F L M, .j35 E T S F L Q, .j35 E T S I O R, .j35 E T S O Q R, .j35 F L I G I K, .j35 F L I G J K, .j35 F L K G J K, .j44 F M I L J K,
  .j44 F M K L I K, .j44 F M K L I L, .j35 F M L G I K, .j35 F M L G I L, .j35 F M L G J K, .j44 F O I L G K, .j44 F O I L K M, .j44 F O I L L M,
  .j44 F O I M G J, .j44 F O K M G J, .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M G K, .j44 F O L M I J, .j44 F O L M I K, .j35 F O L G I M
]
private def spT60 : List (OrigSpec) := [
  .j35 F O L G J M, .j35 F O L G K M, .j35 F O L I J M, .j35 F O L I K M, .j35 F O M G I K, .j44 F Q I K G J, .j44 F Q I L K O, .j44 F Q I L L M,
  .j44 F Q I M G J, .j44 F Q I M K O, .j44 F Q I O G J, .j44 F Q I O J M, .j44 F Q K L I L, .j44 F Q K M G O, .j44 F Q K M J O, .j44 F Q K O G J,
  .j44 F Q L M G I, .j44 F Q L M G J, .j44 F Q L M I K, .j44 F Q L M K O, .j44 F Q L O G I, .j44 F Q L O G J, .j44 F Q L O I J, .j44 F Q L O I K,
  .j44 F Q L O I M, .j44 F Q M O G I, .j44 F Q M O G J, .j35 F Q I G I L, .j35 F Q I G J M, .j35 F Q I G L M, .j35 F Q I J K L, .j35 F Q K I J O
]
private def spT61 : List (OrigSpec) := [
  .j35 F Q L G I K, .j35 F Q L G I L, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J M, .j35 F Q L G J O, .j35 F Q L G K M,
  .j35 F Q L G K O, .j35 F Q L I K O, .j35 F Q L I M O, .j35 F Q L L M O, .j35 F Q M G I L, .j35 F Q M G I M, .j35 F Q M G I O, .j35 F Q M G J O,
  .j35 F Q M G K O, .j35 F Q M I K O, .j35 F Q O G I K, .j35 F Q O G I M, .j35 F Q O G L M, .j44 F R I K G J, .j44 F R I O G J, .j44 F R I O G M,
  .j44 F R I O J M, .j44 F R K M G J, .j44 F R K M J Q, .j44 F R K O G I, .j44 F R K O G J, .j44 F R K O G M, .j44 F R K O I J, .j44 F R K O J Q
]
private def spT62 : List (OrigSpec) := [
  .j44 F R L M G J, .j44 F R L O G J, .j44 F R L Q G J, .j44 F R L Q I J, .j35 F R I G J M, .j44 F S I O J R, .j44 F S K M J O, .j44 F S K M J Q,
  .j44 F S K M J R, .j44 F S K O J Q, .j44 F S K O J R, .j44 F S K Q I R, .j44 F S K Q J R, .j44 F S L M J R, .j44 F S L Q J R, .j44 F S M O J R,
  .j44 F S M Q L M, .j35 F S I G L M, .j35 F S I G L R, .j35 F S I K M Q, .j35 F S I K O Q, .j35 F S I L M Q, .j35 F S I L M R, .j35 F S I M Q R,
  .j35 F S K G I L, .j35 F S L G I L, .j35 F S L G I O, .j35 F S L G I Q, .j35 F S L G I R, .j35 F S L G K Q, .j35 F S L G M O, .j35 F S L G M Q
]
private def spT63 : List (OrigSpec) := [
  .j35 F S L I K O, .j35 F S L I K R, .j35 F S L I L Q, .j35 F S L I M O, .j35 F S L I M Q, .j35 F S L I M R, .j35 F S L I Q R, .j35 F S L K O Q,
  .j35 F S L O Q R, .j35 F S M G I L, .j35 F S M G K R, .j35 F S M G L O, .j35 F S M G L Q, .j35 F S M I K R, .j35 F S M I L Q, .j35 F S M I Q R,
  .j35 F S M O Q R, .j35 F S O G I L, .j35 F S O M Q R, .j35 F S Q G I L, .j35 F S Q G I M, .j35 F S Q G I O, .j35 F S Q G K R, .j35 F S Q G L M,
  .j35 F S Q G L O, .j35 F S Q I K R, .j35 F S Q I L M, .j35 F S Q I L Q, .j35 F S Q I M R, .j35 F S Q I O R, .j35 F S Q L M O, .j35 F S Q L O R
]
private def spT64 : List (OrigSpec) := [
  .j35 F S Q M O R, .j35 F S Q M Q R, .j35 F T I L M Q, .j35 F T I L M S, .j35 F T I L Q S, .j35 F T L G I L, .j35 F T L I L S, .j35 F T L I M O,
  .j35 F T L I M Q, .j35 F T L I M S, .j35 F T L I O S, .j35 F T L I Q S, .j35 F T L L Q S, .j35 F T L M O R, .j35 F T L M O S, .j35 F T L M Q R,
  .j35 F T L M Q S, .j35 F T M G I L, .j35 F T M I L M, .j35 F T M I Q S, .j35 F T M L M S, .j35 F T M L O S, .j35 F T M L Q S, .j35 F T O L M Q,
  .j35 F T O L O S, .j35 F T O Q R S, .j35 F T Q I M S, .j35 F T Q L M O, .j35 F T Q L M S, .j35 F T Q L O S, .j35 F T Q O R S, .j35 F T S I L R
]
private def spT65 : List (OrigSpec) := [
  .j35 F T S I L S, .j35 F T S I O R, .j35 F T S L M O, .j35 F T S L M Q, .j35 F T S L M R, .j35 F T S L O R, .j35 F T S L Q S, .j35 F T S O Q R,
  .j44 G M I L I K, .j44 G M I L J K, .j44 G M K L I K, .j44 G O I K J M, .j44 G O I L J M, .j44 G O I L K M, .j44 G Q I L J M, .j44 G Q I L J O,
  .j44 G Q I L K O, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q I O J M, .j44 G Q K O J M, .j44 G Q L M K O, .j35 G Q I J K L, .j35 G Q L J M O,
  .j44 G R I L J M, .j44 G R I L K Q, .j44 G R I O K M, .j44 G R K O J M, .j44 G R L M K Q, .j44 G R L M O Q, .j44 G R L Q J M, .j44 G S I J J R
]
private def spT66 : List (OrigSpec) := [
  .j44 G S I K K R, .j44 G S I L K Q, .j44 G S I L Q R, .j44 G S I M K O, .j44 G S I M K R, .j44 G S I O K R, .j44 G S I Q K R, .j44 G S I Q O R,
  .j44 G S L M K R, .j44 G S L Q K O, .j44 G S L Q K R, .j44 G S M Q K R, .j35 G S I K M Q, .j35 G S I O Q R, .j35 G S L K O Q, .j35 G S L M O R,
  .j44 I M K L J K, .j44 I O L M K M, .j35 I O L J K L, .j35 I O L J K M, .j44 I Q L M J O, .j44 I Q L M K O, .j44 I Q L O J K, .j44 I Q L O J M,
  .j44 I Q L O K M, .j44 I Q L O K O, .j35 I Q L J M O, .j35 I Q L K M O, .j44 I R L M K Q, .j44 I R L M O Q, .j44 I R L O J K, .j44 I R L O J M
]
private def spT67 : List (OrigSpec) := [
  .j44 I R L O K M, .j44 I R L O K Q, .j44 I R L O M Q, .j44 I R L O O Q, .j44 I R L Q J M, .j44 I R L Q K M, .j44 I R L Q M O, .j44 I R M O K Q,
  .j44 I R O Q K M, .j44 I S K Q J R, .j44 I S L M J R, .j44 I S L M K O, .j44 I S L M K Q, .j44 I S L M K R, .j44 I S L M O R, .j44 I S L M Q R,
  .j44 I S L O J R, .j44 I S L O K Q, .j44 I S L O K R, .j44 I S L O O R, .j44 I S L Q J R, .j44 I S L Q K M, .j44 I S L Q K O, .j44 I S L Q K R,
  .j44 I S M O K R, .j44 I S M O Q R, .j44 I S M Q K R, .j44 I S M Q O R, .j44 I S O Q J R, .j35 I S L J M R, .j35 I S L J O R, .j35 I S L J Q R
]
private def spT68 : List (OrigSpec) := [
  .j35 I S L K M O, .j35 I S L K M Q, .j35 I S L K M R, .j35 I S L K O Q, .j35 I S L K Q R, .j35 I S L M O R, .j35 I S L M Q R, .j35 I S L O Q R,
  .j35 I S Q K M R, .j35 I S Q M Q R, .j44 I T L M O S, .j44 I T L O K M, .j44 I T L Q O R, .j44 I T M O Q R, .j44 I T M O R S, .j44 I T M Q O R,
  .j44 I T M Q R S, .j44 I T M S O R, .j44 I T O Q R S, .j44 I T O S Q R, .j44 I T Q S O R, .j35 I T L J R S, .j35 I T L K M O, .j35 I T L K M Q,
  .j35 I T L K M S, .j35 I T L K O Q, .j35 I T L K O S, .j35 I T L K Q S, .j35 I T L O R S, .j35 I T L Q R S, .j44 J R K O K L, .j44 J R K O O Q
]
private def spT69 : List (OrigSpec) := [
  .j44 J S K M Q R, .j44 J S L O Q R, .j44 J S M O Q R, .j44 J T L M R S, .j44 J T O Q R S, .j44 K R L M O Q, .j44 K S L M O Q, .j44 K S L M Q R,
  .j44 K S L O Q R, .j44 K S L Q M O, .j44 K S L Q M R, .j44 K S M O Q R, .j44 K T L M O Q, .j44 K T L M O S, .j44 K T L M Q S, .j44 K T L M R S,
  .j44 K T L Q R S, .j35 K T L Q R S, .j35 L R M M O Q, .j35 L S M O Q R, .j35 L S O M Q R, .j35 L S Q M O R, .j44 L T Q S O R, .j35 L T M O Q R,
  .j35 L T M O R S, .j35 L T Q M O R, .j35 L T Q M R S, .j35 L T Q O R S, .j35 L T S M O R, .j35 L T S M Q R, .j35 L T S O Q R, .j35 M S R O Q R
]
private def spT70 : List (OrigSpec) := [
  .j44 M T O Q R S, .j44 M T O S Q R, .j44 M T Q S O R, .j44 M T R S Q R, .j35 M T O Q R S, .j35 M T Q O R S, .j35 M T S O Q R, .j35 M T S Q R S,
  .j35 O T S Q R S
]

private def origSpecsT : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spT0) (.leaf spT1)) (.node (.leaf spT2) (.leaf spT3))) (.node (.node (.leaf spT4) (.leaf spT5)) (.node (.leaf spT6) (.leaf spT7)))) (.node (.node (.node (.leaf spT8) (.leaf spT9)) (.node (.leaf spT10) (.leaf spT11))) (.node (.node (.leaf spT12) (.leaf spT13)) (.node (.leaf spT14) (.node (.leaf spT15) (.leaf spT16)))))) (.node (.node (.node (.node (.leaf spT17) (.leaf spT18)) (.node (.leaf spT19) (.leaf spT20))) (.node (.node (.leaf spT21) (.leaf spT22)) (.node (.leaf spT23) (.node (.leaf spT24) (.leaf spT25))))) (.node (.node (.node (.leaf spT26) (.leaf spT27)) (.node (.leaf spT28) (.leaf spT29))) (.node (.node (.leaf spT30) (.leaf spT31)) (.node (.leaf spT32) (.node (.leaf spT33) (.leaf spT34))))))) (.node (.node (.node (.node (.node (.leaf spT35) (.leaf spT36)) (.node (.leaf spT37) (.leaf spT38))) (.node (.node (.leaf spT39) (.leaf spT40)) (.node (.leaf spT41) (.node (.leaf spT42) (.leaf spT43))))) (.node (.node (.node (.leaf spT44) (.leaf spT45)) (.node (.leaf spT46) (.leaf spT47))) (.node (.node (.leaf spT48) (.leaf spT49)) (.node (.leaf spT50) (.node (.leaf spT51) (.leaf spT52)))))) (.node (.node (.node (.node (.leaf spT53) (.leaf spT54)) (.node (.leaf spT55) (.leaf spT56))) (.node (.node (.leaf spT57) (.leaf spT58)) (.node (.leaf spT59) (.node (.leaf spT60) (.leaf spT61))))) (.node (.node (.node (.leaf spT62) (.leaf spT63)) (.node (.leaf spT64) (.leaf spT65))) (.node (.node (.leaf spT66) (.leaf spT67)) (.node (.leaf spT68) (.node (.leaf spT69) (.leaf spT70)))))))

private def rsT0 : List (List Lit × List Cid) := [
  ([P M O S,N L M Q,P O S T,N M O Q],[k A A E,k A A K,k A A L,k A A Q,k A A S,k A B A,k E I M,k E D Q,k G L G,k F R T,k G K F,k E G G,k D R F,k J K G,k D F A,k F F T,k I D D,k K B T,k D R M]), ([N I L T,P E F L,P M O T,P E F M,P G I L,N F L M,N G I Q,N M O Q,P R S T],[k A A G,k A A K,k A A L,k A A Q,k A A S,k A B A,k E B B,k K M S,k E D Q,k K M J,k D S K,k E G G,k F G L,k J K G,k A L R,k D F A,k A L Q,k I D D,k B S T,k E Q R,k G O F]),
  ([N F M O,P M O T,N M O Q,P R S T,N L M Q,N L O Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k D R M,k E I M,k D T J,k E B S,k B L K,k E D Q,k J M M,k B B I,k B B K,k D R I,k K R O,k F I J,k K B I,k F F T,k D F A,k G G I,k J K G,k J M D,k K Q D,k E G G,k B L M,k G E G,k D M B,k I I Q]), ([P K M O,P M O T,P L M O,N L M Q,P G I L,P R S T,N I M Q,P E I L],[k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k D T S,k E A T,k E D Q,k B I G,k G E G,k G J E,k K M J,k B I F,k A Q T,k A T A,k F I J,k G F S,k D G Q,k D I E,k I I Q,k D L E,k G L D,k J J B,k F K M,k D M B,k B R S,k E J R,k D F A,k D F F,k J L L,k G A R]),
  ([N D G I,P E G I,N M O S,P M O T,N G I Q,N I M Q],[k A A G,k D L J,k D L E,k K K M,k G D T]), ([P F L M,N L M Q,P L M O,P M O T,P G I L,N M O S,N I M Q,N F M Q,P F M O],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k F D R,k F Q K,k F T D,k G B J,k D A R,k D O K,k E D Q,k A S I,k G O E,k I J E,k I J O,k G I E,k F B F,k D S T,k I A I,k D G B,k J A E,k K R S,k I A M,k B R S,k E J R,k G O R,k J J E,k D I R]),
  ([P M Q R,N M O Q,P R S T,N L O Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k E I M,k G K R,k G L M,k G L R,k K R G,k D T J,k E A M,k E B S,k E F S,k D T S,k E D Q,k K R Q,k K R R,k K R L,k F I K,k E G G,k K R M,k K R T,k D R F,k J K G,k J M B,k A L R,k D F A,k A G M,k A L Q,k E J K,k F F D,k F F T,k A J Q,k D Q Q,k K B I,k B R S,k K B K,k K M S,k E D G,k D L J,k D S K,k I D J,k F G L,k E Q R,k B S T,k G O F]), ([P F L M,P D G I,P L M Q,P J K M,N F O Q,P G I L,N E O Q,N D O Q,N B O Q,N A O Q],[k A A B,k A A K,k A A L,k A A Q,k J E T,k I O R,k I I I,k G T A,k D O K,k E D Q,k I J A,k I A M,k I J O,k B R S,k E J M,k G O R,k J A R,k I K F]),
  ([P D G I,N A O Q,P R S T,N M Q R,N L O Q,N F O Q,N E O Q,N D O Q,N B O Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k E I S,k E A M,k E B S,k D T S,k E D Q,k K I L,k F I K,k E G J,k K S B,k I R F,k J K G,k A L R,k D F A,k A G M,k A L Q,k E J K,k F F D,k F F Q,k F F T,k A J Q,k I R A,k J M G,k K B I,k B R S,k J M L,k K M S,k E D J,k D S K,k I D J,k F G L,k G S T,k B S T,k G O F]), ([P E F L,P J K M,P F L O,N E O Q,P L M Q],[k A A K,k A A L,k A A Q,k A B A,k J E T,k F F Q,k E D Q,k D F A,k J K G]),
  ([P O Q R,P R S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k F F B,k F S K,k G A A,k G F B,k G K S,k G L S,k G L T,k D O K,k D T S,k K I L,k K S A,k I Q L,k E G J,k E I S,k K S D,k J Q G,k B T I,k I K M,k I R I,k J Q F,k B K Q,k B K O,k D L J,k J M G,k K S E,k I J E,k I R F,k I I E,k I I I,k I A I,k A B R,k D G B,k J A J,k E S G,k K D K,k K D M,k K M B,k J F D,k D L K]), ([P E G I,P G I O,N I M O,P R S T,P F L M,P D E F,N D G I,N E F M],[k A A D,k A A E,k A A K,k A A L,k A A O,k A A S,k K S F,k I S D,k B T I,k F G O,k I R K,k E G E,k E G M,k G K Q,k A B R,k D K S,k B D O,k E I O,k B I O,k B D M,k J D K,k E S E,k E S J,k K D Q,k K D T,k K L T,k J F B,k D L K]),
  ([P L M O,P D E G,P J K M,P M O Q,P F L M],[k A A I,k A A K,k A A L,k A A Q,k A A T,k F Q I,k J K K,k D T S,k I A I,k A S E,k I R I,k G I B]), ([P D E G,N I L M,P L M Q,P F L M,P R S T,P J K M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A B A,k K S F,k K I F,k D T S,k E J E,k I Q L,k K S I,k E F L,k K R I,k F Q M,k G I G,k I A I,k D S S]),
  ([N D G I,P L M Q,P F L M,P D E F,P R S T,P J K M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k B B Q,k K S F,k B R M,k D L B,k K I F,k D O K,k A J M,k B B O,k B R L,k G F I,k E J E,k I K M,k I K G,k F G B,k G K I,k K S J,k G F Q,k D G B,k K S G,k D L I,k G K A,k K K Q,k B A K,k G E A,k D R O,k K R I]), ([N L M O,P L M Q,P D E F,P D G I,P F L M,P R S T],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k E I O,k A D Q,k E D Q,k K R I,k F J S,k F D T,k F Q M,k K B E,k I J O,k F F J,k D Q M,k G J K,k E B M,k I A M,k B R S,k E J R,k G O R,k J J F,k D I Q])
]
private def rsT1 : List (List Lit × List Cid) := [
  ([P L M Q,P J K M,P D E F,P F L M,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k K S F,k K S K,k K I F,k A D Q,k D O K,k E D Q,k K S L,k E J E,k F J S,k B J K,k F D O,k F Q I,k I J O,k K E M,k I A M,k B R S,k E J O,k G O R,k J E A,k I K F]), ([N B F L,P D G I,N L M Q,P R S T,P D E F,N E F L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k K S F,k D E T,k E A A,k E F F,k E I S,k A D Q,k D A R,k D T S,k E D Q,k E G M,k A F Q,k I A L,k F F A,k G K R,k G L M,k G O B,k F I K,k I Q O,k D E G,k D I O,k A B D,k A I I,k J L M,k J A D,k J A I,k F F E,k G S S,k E J L,k F G E,k D Q M,k I J M,k B R S,k E B K,k I A M,k K I I,k E B T,k K D E,k K Q L]),
  ([P D G I,N L M Q,P F L M,P R S T,P D E F],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k K S F,k B A T,k E F F,k E I S,k A D Q,k F F O,k E F S,k E G M,k F F M,k F S J,k G K R,k G L M,k K S O,k D R D,k I I D,k J L M,k D R J,k F F E,k K Q L,k D Q M,k E O L,k F K A,k I J M,k E B K,k J Q D,k K I I,k B S O,k F O S]), ([P B F L,N L M Q,N B F K,P A D G,P G I L,P F L M,P R S T,N E F L],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A T,k A F R,k K S F,k E I S,k D O K,k E F S,k E G M,k F R F,k F S J,k I J E,k I I D,k K S Q,k D R J,k A J M,k K Q L,k E O L,k G F K,k G M O,k K I I,k D M J,k D J F,k J Q B,k A S A]),
  ([N L M Q,P D E F,P F L M,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k K S F,k K S Q,k B A T,k E A A,k E E G,k E I S,k F F O,k E G M,k A J M,k B T I,k D B G,k D L B,k F F M,k F S J,k G K R,k D J K,k D R D,k A M L,k I I B,k K S R,k I A L,k I A O,k D I O,k D M J,k J A B,k J A I,k J Q B,k F G E,k A S A,k K D D,k A T K,k K M R,k B I O,k D L I,k J O T]), ([N L O R,N B I M,P R S T,P I M Q,N D G I,P I O Q,P F I M,N J K M],[k A A I,k A A O,k A A S,k A A T,k B K B,k K J B,k B K A,k E G L,k D L I,k G J S,k G G D,k D L F,k K R B,k G G A,k G F Q,k K R I,k D E R]),
  ([N L M O,N D G I,P I M Q,P R S T],[k A A E,k A A I,k A A O,k A A T,k E I O,k B J J,k K R I,k D L D,k G G A]), ([N D G I,P I O Q,P R S T,N J K M,P I M Q,P I K O,P F L M],[k A A I,k A A O,k A A S,k A A T,k K T A,k B B K,k B J K,k G K E,k B A A,k G K L,k A T R,k E G I,k G K A,k K J B,k K S T,k B I F,k D L I,k E G L,k G G D,k F R R,k K R B,k D L F,k G F Q]),
  ([P G I M,P D G I,P I O Q,P M R S,P R S T,P I M O],[k B F F,k F T L,k F T M,k K R B]), ([P I L Q,N D G J,P D E F,P D G I,P G I L,P E G I],[k A A K,k F K K,k J D I,k B R S,k E J O]),
  ([P D E F,P F L M,P R S T],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K S F,k K S S,k A D Q,k E D Q,k E F S,k E G M,k G K G,k K S M,k F J S,k E G J,k I J O,k B I J,k G F E,k B I I,k B I O,k E B K,k K T B,k K S L,k B B K,k B J K,k G K E,k G K L,k A T R,k E G I,k E B T,k K J B,k B I F,k E G L,k G J S,k K T D,k D S G,k K T E,k K I Q,k K R B,k F Q R,k K M M,k I A M,k J I S,k B R S,k E J R]), ([P L M O,P F L M,P R S T],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k B B K,k K S F,k K T F,k D O K,k E D Q,k G K L,k E F S,k E G M,k D F A,k I J E,k K J B,k G B G,k G B R,k B M M,k K R B,k G G J,k E G L]),
  ([P D G J,P I O Q,N L O R,N L M Q,N D E F,N J L M,P R S T,P E L M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k E D R,k E I D,k K S F,k E F F,k B K B,k E A O,k E G A,k E D Q,k A G G,k B S S,k D F A,k I J B,k F F A,k G F A,k E F S,k E G M,k B K A,k B R I,k I I M,k I J K,k A G F,k J E O,k J E M,k E K B,k E T E,k G S R,k J R D,k B R O,k K O F,k K O S,k K Q A,k D A O,k E B I,k B B E,k G O K,k J Q T,k B B F,k G S Q,k D F F,k I I J,k J E F,k B T G,k D J L,k E T Q,k E T R,k E A G,k K I I]), ([N D G J,N G J R,P R S T,P F G J,N F M Q,N O Q T],[k A A L,k A A Q,k D M D,k B L K,k K O G,k B L J,k J Q A,k D M A]),
  ([P I O Q,N L O R,N L M Q,N D E F,P D G J,P R S T,P E L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k K S F,k K T I,k E I S,k B K B,k E A O,k E B T,k D T S,k E D Q,k B G J,k A G G,k B S S,k E G M,k B K S,k F F A,k G F A,k K R K,k B K A,k B E B,k F I K,k I I M,k I J K,k B G O,k A G F,k I L A,k F T Q,k A I I,k J E M,k E K B,k G S R,k E T L,k K Q A,k B R O,k J G R,k F J F,k B L O,k D J L,k E B I,k J E F,k J Q T,k D F F]), ([N L O R,N O Q T,N A M O,P R S T,N L M Q,N D E F,P E L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A B A,k D A S,k K S F,k E I S,k E F T,k K I T,k E G Q,k D O K,k E D Q,k A G G,k B S S,k D F A,k B M T,k B Q M,k G F A,k G K R,k I J E,k A G F,k B L M,k F S I,k J E O,k E B G,k J R D,k K T J,k I I M,k I J K,k K T K,k J E M,k E K B,k E T F,k B G S,k E A Q,k K M E,k B R O,k K O G,k I F G,k E B I,k D J O,k J Q T,k J F G,k D F F])
]
private def rsT2 : List (List Lit × List Cid) := [
  ([P L M T,P D G I,P K O Q,N F M Q,N L M Q,N D E F,P E L M],[k A A B,k A A E,k A A K,k A A L,k A A Q,k A B A,k E F F,k F I S,k E D Q,k D F A,k I J J,k J J S,k E B K,k J Q D,k K I I,k D F G,k G A K]), ([N L M T,N A M O,P R S T,N L M Q,N D E F,P E L M],[k A A E,k A A L,k A A O,k K S F,k K Q L,k E G M,k K T L,k K O R]),
  ([P F L M,P R S T],[k A A B,k A A D,k A A E,k A A L,k A A O,k A A Q,k A B A,k K S F,k K T F,k K T G,k D O K,k E G M,k D F B,k E E F,k E I O,k E I Q,k I J E,k F E T,k K R I,k B Q R,k A O D,k G B L,k A O A,k G D G,k E I S,k K T O,k B D Q,k F L Q,k J Q B,k K T M,k B S E,k D M J,k D B G,k E M L,k I A D]), ([P I L M,P F I L,N F L M],[k A T S,k A T Q]),
  ([P E L M,P F G J,P R S T,N D F G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k K S F,k K T Q,k B R J,k B L K,k E D Q,k B G J,k E F S,k E G M,k A O B,k J K E,k B R I,k B L J,k F D D,k G G G,k J J S,k J K G,k A O E,k E B K,k K T R,k A L T,k K I I,k F I Q,k A I Q,k I J K,k D G B,k D M A,k G G L,k J K Q,k B L L,k A R M,k G E L,k G E R,k E G I,k E B T,k K J A,k K J B,k D L S,k E G L,k G E O,k D K K,k J R B,k B T M,k D M D,k A B T,k B L O,k F A D,k K Q B,k J L B,k G D Q,k E I F,k K I Q]), ([N M O Q,P G J M,P E F L,P F G J,P M R S,P R S T],[k A A I,k K R B,k K S F,k E F S,k E I F,k G B R,k J L B]),
  ([N D G J,P G I L,P F G J,P R S T,N K M R,P F G K,P E F L,N J M R],[k A A L,k A A O,k A A Q,k A A S,k A A T,k K T Q,k D L S,k D L L,k B L K,k J K G,k B L J,k E G L,k D M A,k K T T,k J K Q,k G L Q,k E G I,k F T R,k G G O,k K I Q,k D M G,k G F M,k A K O,k K Q O,k F A G,k J R B,k B T M]), ([P K M O,P M O Q,P D G J,P E I L,N E L O],[k A A K,k A A L,k A A Q,k A A S,k E D Q,k G E F,k K I Q,k I I Q,k F I G]),
  ([P M O R,P D G J,P E I L,P K M Q,N E L M,P R S T],[k A A K,k A A L,k A A O,k A A Q,k A A S,k K R I,k E D Q,k G E J,k K M K,k I I Q,k F I J]), ([N L O R,P A D E,P R S T,N E L M,P F G J,P F G K,P E F L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k K S F,k K T Q,k D T K,k E A O,k E B T,k E D Q,k B G J,k K J B,k E F S,k E G M,k J K E,k K T R,k J K G,k K J A,k E B K,k E G L,k L A A,k K I I,k I J K,k G L R,k E T F,k E G J,k L A D,k E G I,k I T O,k L A B,k I I Q,k K R B,k E S R,k K M M]),
  ([P D G J,N M O Q,P R S T,N D E F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k K S F,k K T Q,k E I M,k D T S,k E A T,k E D Q,k B G J,k A G G,k B S S,k D F A,k D F B,k B M T,k E A E,k E F S,k E G E,k E G M,k E I F,k E J E,k D F R,k J K E,k F I K,k I I M,k I J K,k A G F,k J J S,k B I E,k E B L,k A I I,k E T A,k E T F,k A M J,k B I O,k L A E,k I T L,k I T O,k F E R,k K Q Q,k A M B,k I I Q,k G R S,k E T J,k E J S,k E S R,k E S S,k A J D,k J E F,k B R O,k K M M,k K M R,k F J M,k K R B,k D O G,k E D S,k B G R,k J Q L,k K M I,k D F L,k D K B,k J F F]), ([N M O Q,N D E F,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k K S F,k K T Q,k L A F,k E D Q,k B G J,k A G G,k B S S,k D F A,k D F B,k D F D,k B M T,k E G M,k E I F,k D F R,k J K E,k A G F,k J J S,k E B L,k K T S,k B I O,k L A E,k B Q D,k G B S,k K Q Q,k B Q B,k J L B,k J L E,k G D D,k A L E,k B T K,k D L S,k D F F,k G L B,k G A M,k D M M,k K J G,k J Q S,k B D G,k G E S,k J O L,k J E F,k J E G,k D M J,k J Q K,k G M S,k K M R,k F A O]),
  ([P K M O,P L Q T,N D E F,P M O Q,N F L O],[k A A B,k A A L,k A A Q,k A A S,k A B A,k E D Q,k G J D,k K I Q,k D F A,k D F G,k J J S,k G A M]), ([N D E F,P R S T],[k A A B,k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k K S F,k K T Q,k L A G,k B L K,k E D Q,k A G G,k B S S,k D F A,k D F B,k E G M,k D F R,k J K E,k B L J,k A G F,k J J S,k J K G,k E B K,k K T S,k A M J,k K T R,k L A E,k K I I,k G B S,k K Q Q,k G L R,k L A I,k E G J,k E G I,k G L Q,k L A D,k J K Q,k D M A]),
  ([P F G J,N K M O,P R S T,P G J O],[k A A L,k A A O,k K T Q,k B F J,k J K Q,k J K G,k G L Q,k E G I]), ([P M O R,N E G J,P R S T,N D G J],[k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k K S F,k K T Q,k L A J,k G L L,k G L Q,k K R I,k E G M,k D R E,k E B A,k J K O,k E J K,k F F T,k I B B,k F F L,k B R S,k D R D,k J M F,k F R K,k G L R,k E A J,k E B M,k F F D,k K B I,k D Q O,k K M R,k K B L,k D L I,k D S J,k E D J,k F G L,k I D J,k B S T,k E Q T,k G O F])
]
private def rsT3 : List (List Lit × List Cid) := [
  ([N K M O,N D G J,P R S T,P M O Q],[k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K S F,k K T Q,k L A J,k D L L,k B L K,k D T S,k E A T,k B M T,k E G M,k J K E,k B L J,k F F K,k E B L,k D M A,k B I O,k L A K,k A L Q,k L A L,k E B D,k E G I,k B J K,k I R F,k J K A,k K E M,k E J K,k F F R,k F F T,k F F D,k B R S,k J O F,k K B I,k I R A,k K M R,k J O O,k D L I,k D S J,k E D I,k F G L,k I D J,k B S T,k E Q O,k G O F]), ([N L Q T,P L M R,P R S T,N J K M],[k A A I,k A A O,k A A S,k K Q O,k K Q Q,k E G L,k K J B]),
  ([P F I L,P I L Q,N D G J,N F I J,P K M O,P R S T],[k A A A,k A A I,k A A K,k A A O,k A A Q,k A A S,k A A T,k B A G,k K T Q,k L A J,k K I F,k B A E,k K T R,k F F R,k D R G,k L A O,k F D K,k F Q A,k G F M,k D S A,k E B T,k K E S,k G T D,k G K L,k D G I,k J L F,k I R S,k D M J,k G T O,k B R S,k E J R,k G M J,k J I T,k D I A]), ([N D G J,P M O Q,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L A J,k L A M,k K I E,k B K T,k D L L,k D T S,k E A T,k B L D,k G J D,k K I Q,k B M F,k D L O,k I Q L,k F F K,k A T A,k B J K,k B F G,k L A Q,k A S F,k D Q L,k E A K,k J J S,k K E S,k E J J,k L A O,k A L Q,k D O T,k B R S,k J K I,k D M J,k D S R,k I B F,k F G R,k E Q K,k B S T,k G M I]),
  ([P D G J,P K O Q,P I K O,P D E F],[k A A B,k A A K,k A A L,k A A Q,k A D Q,k D T S,k E A T,k E D Q,k F I K,k F J M,k A I I,k A J Q,k I Q O,k J J S,k F F R,k F F D,k J O M,k I Q K]), ([P E F L,P F G J,P K O Q,P J M O,N E F I,P K M O,P D E F],[k A A B,k A A K,k A A L,k A A Q,k A A S,k F F Q,k F F R,k E A T,k E D Q,k J L B,k J L F,k A S Q,k B F I,k I Q K,k J O L,k B F G,k D G E,k D S R,k F G R]),
  ([P G K O,P F G K,P R S T,P F I L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K S F,k K T Q,k L A J,k D T S,k B G J,k E G M,k J K E,k J K R,k G G T,k J O L,k E B K,k G L Q,k F F R,k G K M,k L A S,k I R F,k L A R,k E G I,k E I F,k K R B,k E G L,k K J B,k K J I,k G K L,k L A Q,k J L E]), ([P F G J,P F I L,P R S T],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K S F,k K T Q,k L A J,k B L K,k E A T,k E D Q,k E F S,k E G M,k J K E,k F F D,k B L J,k A S Q,k B F I,k E B K,k L B A,k B F G,k L A S,k D M J,k D S R,k D M A,k L A R,k A K S,k A Q D,k F G R,k L A K,k E I F,k B F S,k L A T,k I Q O,k D G E,k J L B,k K E R,k G K L,k K J B,k E E O,k K R B,k F Q R,k K M M,k I A M,k J I S,k B R S,k E J R]),
  ([P I L T,P E G I,N D G J,P G I L,P D E F,P D G I],[k A A K,k J I S,k F K M,k E J R,k B R S]), ([N G K O,N I L Q,P R S T,N E F I,P G J M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k K S F,k K T Q,k L A J,k D M J,k D S R,k D T S,k K F Q,k E E Q,k J K E,k F I K,k A K S,k A Q D,k B E K,k E B K,k D I G,k E D L,k L A S,k L A R,k E F A,k E I F,k E J E,k B F R,k I R O,k K E R,k L B D,k K M M,k K R B,k E E O,k K J B,k K J I,k G K L,k F S F,k I S A,k J L F,k I G K,k E J K,k G T O,k B R S]),
  ([P A B D,N I L Q,P R S T],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k K S F,k K T Q,k L A J,k D T S,k E G M,k J K E,k E J K,k E J R,k A R L,k E B K,k I R F,k A R K,k L A S,k E K A,k L A R,k D I O,k J A D,k J J D,k G K M,k K R B,k K J I,k E G L]), ([P K M R,N F G K,P G I L,N E F I,P R S T,N I L Q],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k K S F,k L B F,k B M Q,k D O K,k K J B,k K J I,k D O T,k K J L,k K I Q,k F S E,k G K M,k E A E,k E I F,k J O F,k I E F,k K F O,k G K A,k K M R,k I R O,k F O A,k A J E,k G T L,k B S A]),
  ([P F I L,P R S T],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k K S F,k K T Q,k L A J,k L B B,k B L K,k D T S,k B M T,k E G M,k J K E,k F F D,k A R T,k D O R,k F I K,k E B K,k E B L,k L A S,k B I O,k L A R,k E I F,k E J E,k B L A,k K E R,k L A Q,k L B E,k L B F,k L B A,k B R S,k L B G,k B L E,k E G L,k D I G,k K R B,k I R O,k G G D,k K M M,k G K A,k F K M,k D L I]), ([P R S T],[k A A B,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k K S F,k K T Q,k L A J,k L B I,k D T S,k E D Q,k E G M,k J K E,k I Q L,k J J S,k E B K,k A S F,k D O R,k L A S,k K E R,k L A R,k E I F]),
  ([N M O Q,P K O Q,N G I L,P D E F],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A B A,k B M M,k D S B,k B O A,k D T S,k E D Q,k B M O,k E I F,k F I K,k B F I,k K E R,k B F G,k D O R,k F O F,k J J S,k F F D,k L A T,k I Q O,k A Q M,k D G E,k A Q L,k F G R,k G T D,k B T B,k D S R,k G M B,k K F B,k E O D]), ([P J M O,P M O Q,P D E F,N G I L],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k D S B,k K E R,k B L B,k D T S,k E D Q,k D O R,k G J D,k K I Q,k F I K,k F O F,k J J S,k F F D,k I Q K,k A Q M,k D G E,k A Q L,k G T D,k B T B,k E O D,k G M B])
]
private def rsT4 : List (List Lit × List Cid) := [
  ([P D E G,N G K M,N K L Q,P I L Q,P F I L,P M R S,P E G I],[k A A G,k A A K,k G J O,k G T D,k E E J,k F O T,k F G R,k K O O,k D S O]), ([P B F I,P A D E,P M O Q,P K M O,N E F K,N E F L,P M R S,N K L Q,P L O R,P I L Q,P F I L],[k A A O,k A F L,k E O D,k F O T,k F Q S,k K O O,k I S B,k D R A,k D I K,k F Q F,k G M M]),
  ([N K M R,P K M O,N D G J,P M O Q,P D E F,N B F I,N G K M],[k A A K,k A A S,k D M G,k G J D,k G T M,k G T O,k D I K,k B R S,k J D T,k E J O]), ([P K M O,N K L Q,P D E F,P K O Q,P F I L,P I L Q,N G I L],[k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k L B J,k B M J,k B A G,k F S L,k J L R,k L B K,k D S B,k E B T,k K E S,k A D Q,k E D Q,k B I G,k G L F,k B M F,k B A E,k F F L,k G J D,k L B L,k A D O,k L A S,k B J K,k F F R,k I Q K,k B L T,k E I K,k L B M,k B S T,k D G I,k L B O,k G T R,k L B Q,k B S F,k K O O,k F D J,k K A Q,k E L T,k J D L,k D M J,k G T O,k B R S,k E J Q,k G M J,k J F Q,k D I A]),
  ([P L Q S,P A B D,P I L Q,N E F S,P F I L],[k A A I,k A A K,k J F Q,k F D J,k D I B,k G M J]), ([P D E I,P F I M,P I L M,P F I L,P K O Q,P A B D],[k A A E,k A A G,k A A I,k A A K,k A A Q,k B J K,k E J T,k G M J,k D T T,k A M M,k A D J,k F D G,k E K A,k E I S,k D I O,k F E F,k J A I]),
  ([P A B D,P M O R,P F I L,N G I L,P K O Q,P I L Q,P D E F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k B A G,k A D Q,k E J L,k E J O,k E J Q,k G M A,k D O K,k D T S,k B A E,k L B S,k E O D,k A L L,k A R L,k E K T,k K Q I,k A L K,k A R K,k B J J,k D K J,k E B M,k E K A,k D E A,k D I O,k L B T,k J A I,k D I B,k J D Q,k E I S,k F E F,k J G D,k A D K,k G Q M,k G O T,k I M M,k D D A]), ([N D E I,P F M Q,P B F L,N G I L,N E F L,P D E F,P M O R,P F I K,P I L Q,P B E I],[k A A E,k A A G,k A A I,k A A O,k D I B,k F M K,k K Q I,k D R E,k E B M,k A F R,k F M I,k F R F,k E I S]),
  ([N G K M,N B F I,N K L Q,N G I L,P D E F,P I L Q,P K O Q,P F I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k B A G,k L B R,k B F O,k G J O,k D S B,k E B T,k E D Q,k B E I,k B A E,k D M E,k E E L,k E E J,k G T D,k B E J,k F F R,k L D A,k E B K,k I Q O,k L A S,k B S T,k B R S,k G T O,k I A O,k J Q D,k A F T,k F Q S,k I R T,k G T I,k L D B,k G M F,k E O Q,k E J B,k K Q I,k E Q F,k D R E,k K B D,k E O J,k E E T]), ([N A F M,N I M Q,P K O Q,P A D E,P E K M,P D E I],[k A A Q,k G Q Q,k G Q O,k D I O,k J B M]),
  ([N F M Q,P B D G,N B F I,P K O Q,P I K O,P F G K],[k A A Q,k J Q D,k J Q B,k G T O,k D M J]), ([N L M Q,P I M Q,P F I L,N E F L],[k A A E,k A A G,k D R F,k E I S,k A T O,k G J R]),
  ([P G K R,P L M Q,N L Q S,P B D G,P E G L,N K M O,P Q S T,P A B F,P D E F,P F G K],[k A A K,k A A L,k A A O,k A A Q,k L B J,k A D Q,k B L K,k D O K,k A B D,k E I B,k A B O,k K A J,k K G O,k E Q F,k F B I,k I F S,k J D M,k D M L,k I K O,k K Q I,k E G I]), ([P L M Q,N L Q S,P A B F,N E I L,P G K M,N E F L,N D E G,P B D G,N K M O,P Q S T,P D E F,P F G K],[k A A B,k A A E,k A A I,k A A L,k A A Q,k B F Q,k D O K,k I J F,k L D I,k D G K,k I R D,k I S L,k E O J,k D M J,k I A O]),
  ([N L M Q,P F M Q,P K O Q,P D E I,N D E G,P G K M,N G L O,P F I L,N E F L,P L O Q],[k A A B,k A A E,k A A G,k A A L,k A A Q,k L D G,k B O B,k E I S,k E D Q,k B G E,k F E F,k I Q O,k D G M,k B S T,k A Q Q,k L D E]), ([N L Q S,P B D G,N E I L,P G K M,N E F L,N D E G,P A B F,N K M O,P L M Q,P D E F,P F G K,N K L Q],[k L D J,k E J B])
]
private def rsT5 : List (List Lit × List Cid) := [
  ([N L M O,P L M Q,P F I L,N Q S T,N G I L],[k A A E,k A A L,k A A Q,k E B M,k E I O,k E G R,k G J J,k K R E]), ([P B D G,P D E I,N G I L,P F I L,P I L Q,P D E F,N K L Q,P K O Q,P F G K,N B F I],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k F S L,k B M K,k L B R,k L D D,k G J O,k B E S,k D S B,k E B T,k F I G,k D O K,k E D Q,k E G R,k F I E,k B E R,k G T D,k A M I,k D A G,k I Q S,k D T F,k B S T,k L D F,k A B S,k G M F,k L D K,k L D L,k F A I,k G J Q,k L D M,k B J K,k B O E,k I K Q,k B O F,k E G I,k E G J,k K R E,k G G R]),
  ([P D E I,N B F I,P F I L,N G I L,P K O Q,P D E F,N K L Q,P F G K,P I L Q],[k A A B,k A A K,k A A L,k A A Q,k L B K,k L B R,k L D O,k F I G,k D E S,k D T S,k E D Q,k F I K,k I Q S,k A I I,k B R S,k E J T,k G M J,k L D A,k D T Q,k E G I,k F D M,k I B I]), ([P L M O,P G K M,P F I L,P I L Q,P F G K,N K M O,N G I L],[k A A G,k A A I,k A A L,k A A O,k A A Q,k G J O,k B J K,k E D Q,k E G R,k E B Q,k K E M,k B O F,k E G I,k E G J,k K Q I,k G G R,k G J Q,k K R E]),
  ([P L M Q,N E F M,N D E G,P B D G,P F G K,P E L M,P D E F,N E I J,P E I L,P F I L,N L M O,N G I L],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k L B J,k A M T,k E B M,k E E F,k D A J,k E B T,k B L K,k F B K,k F M I,k J D Q,k E I B,k A D F,k B S G,k F G I,k E M J,k K A J,k K B A,k I A D,k D A F,k D M J,k I R S]), ([N B F I,P F G K,P F I L,P K O Q,P D E F,N G I L,P I L Q,N K L Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k B A G,k L B R,k L D D,k L D Q,k D L B,k E D Q,k B I B,k B A E,k L D R,k D I B,k A I D,k B E G,k F F R,k B J J,k E B M,k E I O,k E B K,k I Q O,k I Q Q,k D I D,k L D A,k L A S,k B S T,k A R F,k B R S,k L D F,k E S A,k L D S,k E I S,k L D G,k F R F,k I B Q,k I B R,k K F E,k D M J]),
  ([N L M O,P F G K,P D E F,P F I L,P K O Q,P B M Q,P B F I,N G I L,N E F L],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k E B M,k E E F,k E D Q,k F O Q,k I D A,k B E E,k I Q O,k E I S,k E B K,k E R I,k F R F,k F O M,k G Q K,k J Q B,k D S R,k F G R,k B S T,k G M T,k G Q F,k D I O,k J A I]), ([P F G J,P F I L,P I L Q,N G I L,P D E F,P K O Q],[k A A B,k A A K,k A A L,k A A O,k A A Q,k B A G,k E A T,k E D Q,k B A E,k A S Q,k G G G,k F F R,k L B R,k L D T,k F O T,k I I A,k L E A,k K Q I,k L D R,k E E L]),
  ([P K M O,P F G K,P I L Q,P F I L,P D E F,P K O Q,N G I L],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k L B J,k B A G,k L B K,k L B R,k D A J,k E B T,k D T S,k E D Q,k E G R,k G L F,k B A E,k L B L,k G L A,k A R L,k J D S,k K F J,k F F R,k B L T,k K Q J,k A R K,k F G I,k E I K,k F E I,k F I L,k K B A,k K L L,k I S B,k D I K]), ([P F G K,P L M O,P K O Q,P D E F,N G I L,P I L Q,P F I L],[k A A B,k A A O,k A S G,k L E B,k L E D,k A S R,k L D R,k B F G,k D A Q,k E E L,k K Q I,k F E J,k F O T,k L D D]),
  ([P L M O,P F I L,P I L Q,P D E F,N G I L,P K O Q],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k L E E,k G J O,k B J K,k D L B,k A D Q,k E D Q,k E G R,k A S A,k D O T,k E B Q,k F J G,k K E M,k K E S,k B O F,k I I T,k E G I,k E G J,k K Q I,k K Q M,k K Q R,k L D A,k G J Q,k B K G,k B R S,k K R E,k B K J,k K G R,k F K Q]), ([P L Q S,P A B F,P G K O,P K O Q,P E K O,P F I L,P D E F,N G I L,P I L Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k E O D,k F T A,k G J Q,k J T E,k J T T,k L E F,k G L A,k D L B,k E D Q,k E G R,k A J O,k F F S,k F G D,k E I O,k L D M,k L D T,k J A I,k K R E,k L D A,k L D G,k I I R,k E Q B,k K F E,k B R S,k I B Q]),
  ([N L M Q,P Q S T,P F I Q,P G K R,P D G I,P B D G,P D E F,P K O Q,P E K O,P A B F,P G K O,P F I L,N E F L],[k A A E,k A A G,k A A K,k A A L,k A A Q,k L B J,k L D G,k E I S,k B L K,k K F E,k E I B,k I B Q,k A B L,k E Q A,k E R I,k J A I,k I G R,k F G E,k K G J,k K D F]), ([N L M S,P E G L,P D E F,P L M Q,P F I M,P I M S,P G K R],[k A A E,k A A K,k A A L,k A A Q,k L B J,k E I T,k B L K,k K D O,k E I B,k F G J,k K G L,k J D M]),
  ([N B F I,P G K R,P F I L,P D E F,P I L Q,P K O Q,P G K O,N G I L,N F I K],[k A A E,k A A I,k A A K,k A A L,k A A Q,k L B J,k B A G,k F S L,k L E F,k B S O,k D D O,k B E S,k D L B,k D S B,k E B T,k G T M,k B L K,k E D Q,k E G R,k B A E,k B J J,k E B M,k E I O,k L A S,k B E R,k G T D,k D I O,k E I B,k I Q K,k F F R,k D E A,k L D A,k D G L,k L E G,k B S T,k B R S,k K G O,k K Q J,k L E I,k B J L,k F K O,k K G G,k L E J,k K A O,k E Q F,k E S I,k I F S,k J D M,k D M L]), ([N F G K,P F I L,P K O Q,P D E F,P I L Q,N G I L],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k L B J,k B A G,k L E F,k D S B,k E B T,k B L K,k E A F,k E D Q,k E G R,k A S A,k D Q A,k B A E,k E B M,k E I B,k I Q I,k L E K,k F F R,k F O Q,k F O T,k I D A,k I I A,k E I S,k L D G,k K Q J,k E R I,k F R F,k K F E,k F Q E,k F G M,k K G J,k B S T,k J A E,k G Q F])
]
private def rsT6 : List (List Lit × List Cid) := [
  ([P B F I,P F I L,P D E F,P K O Q,N G I L,P I L Q],[k A A K,k B A G,k I I A,k L E F,k L E L,k B A E,k L E A,k F F R]), ([P F I L,P I L Q,N G I L,P K O Q,P D E F],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k B A G,k L E B,k L E F,k L E L,k L E M,k B E S,k D S B,k E B T,k D A R,k D T S,k E D Q,k B A E,k A R T,k E E F,k E I O,k L E D,k L D T,k B E R,k G T D,k F F R,k B S M,k L D A,k B M I,k F E K,k F T O,k J D S,k D G L,k L D M,k B R S,k F G I,k F K S,k L D I,k K B A,k D M J,k D G K,k I R S]),
  ([N G K O,P Q S T,P I M Q,N F I L,N G I L,P D E F,P M R S,P I L Q,P B D G],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k D J K,k D Q M,k D M J,k D S R,k E A T,k E D Q,k A G I,k F F G,k B A R,k F F K,k B F I,k J J S,k F I G,k J M T,k B A Q,k B F G,k A L Q,k F F L,k F G R,k I B F,k B S T,k A G B,k F R O,k G M I,k K O O,k E Q M,k D R A,k K L M,k J K J,k E I S,k E Q G,k D T I,k I R J,k K Q I,k E E L]), ([P L Q S,P Q S T,P D E F,N F I T,P K O Q,P I L Q],[k A A B,k A A K,k A A L,k A A Q,k K B G,k F R O,k D T S,k I B B,k A R L,k J A D,k A R K,k D I O,k I B D]),
  ([P L M O,N K M O,N G I L,N L Q S],[k A A I,k A A L,k A A O,k A A Q,k B J K,k K Q I,k E D Q,k E G I,k K E M]), ([N G L M,P I Q S,P E F I,N E G J,P D E F,P Q S T,P G L Q,P B D G,N L M O],[k A A K,k D M L,k D S S,k I G A,k F I A,k E Q M,k B S T,k G M I]),
  ([P Q S T,P I L Q,P D E F,N G I L,P K O Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A B A,k L B J,k L B K,k L E O,k E D A,k A D Q,k B L K,k D T S,k E A T,k E D Q,k L B L,k D J K,k D Q M,k B Q B,k B L J,k E I B,k A R L,k I Q L,k B A R,k F F K,k F J M,k J J S,k A G I,k E J J,k F F E,k F F G,k F F I,k F F J,k B L S,k A R K,k B A Q,k A J Q,k A L Q,k F I G,k J M T,k J S E,k L E R,k E I K,k F F L,k B R S,k B Q J,k K O O,k D R D,k B G I,k D R A,k J L M,k D Q E,k J K J,k L E Q,k A S O,k L E S,k J K I,k D T I,k D Q A,k K G J,k K G O,k L E T,k J M S,k E I S,k F R Q,k J S K,k A G A,k I D B,k I B D,k J A I,k D I O]), ([P M Q R,P J O Q,P D E F,P I M Q,N F I S],[k A A B,k A A G,k A A K,k A A L,k A A Q,k F R Q,k J S K,k B L K,k D T S,k I D B,k B L J,k F I K,k J A G,k D I I]),
  ([N L M O,N M Q R,P D E F,N Q S T,N F I L],[k A A E,k A A I,k A A K,k A A L,k A A Q,k E A J,k E I O,k E I S,k D Q M,k E G R,k F F I,k K R E,k F R J,k J S I,k I B B,k D R E]), ([N K M O,N Q S T,N F I S,P K M Q,N J K M,N E F K],[k A A L,k A A Q,k E G I,k D Q S,k E G R,k J S F,k K R E]),
  ([P I L Q,P K O Q,N G I L,P D E F],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A B A,k L E O,k L F A,k E B T,k A D Q,k D O K,k E A T,k E D Q,k E G R,k D D T,k D Q M,k B A R,k F F K,k F J M,k B F I,k J J S,k K Q J,k A E E,k E J J,k F F E,k F F I,k B A Q,k B F G,k A J Q,k A L Q,k F L E,k F F L,k B R S,k D R D,k J L M,k J S G,k E I L,k L F B,k L F D,k B J K,k I K Q,k E G J,k L F E,k K E S,k D O T,k J K I,k D M J,k D S R,k I B F,k F G R,k E Q J,k B S T,k G M I]), ([P O Q S,P L S T,P D E F,P F I L,P K O Q,P I K O],[k A A K,k A A Q,k G J G,k K L F,k F Q B,k K E B,k G T M,k F G K,k D I O,k J F R]),
  ([P A B D,P Q S T,P L Q R,P K O Q,P L Q S,P D E F],[k A A B,k A A G,k A A K,k A A L,k A A Q,k E J K,k E J Q,k D O K,k D T S,k J G B,k A L L,k A R L,k A L K,k A R K,k E K A,k D I O,k J A D,k F E D,k G O R,k G O T,k I M J,k D D A]), ([N A B L,N F L Q,P K O Q,P A D E,P D E F],[k A A B,k A A L,k A A Q,k G O F,k D T S,k J A D,k A R L,k D I O,k A R K,k G O I]),
  ([P L M O,P K O Q,P D E F,N G I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k L B K,k L F F,k B J K,k B L K,k E A T,k E D Q,k E G R,k E D D,k E D E,k K F B,k K I Q,k B E Q,k K E L,k B L J,k B A R,k B F I,k K E M,k D M J,k D S R,k E B K,k B A Q,k B F G,k E G I,k L A S,k F F L,k F G R,k F E L,k F R S,k K Q R,k D M A,k D R D,k I D D,k K F A,k J L J,k F F D,k L F G,k E I L,k L F I,k B R S,k I A O,k F R A,k J O M,k G T O,k I Q K,k F Q B,k B S T,k K L I,k L F J,k D Q O,k E R E,k A F M,k G Q S,k I G J,k I G L,k E D J,k G M M,k F R F,k D I O,k J A I]), ([P Q S T,P A D E,P K O Q,P F I L,P I L M,P L Q S,P D G K,P D E F,P I K O,P L Q R],[k A A E,k A A G,k A A I,k A A Q,k A A T,k K T R,k G J Q,k A B Q,k L A S,k L F I,k J K D,k B J K,k E R Q,k B J O,k E T R,k B R S,k E R M,k E E F,k E I S,k A J O,k F L A,k D R D,k I A O,k D J B,k A F R,k F R A,k F R F,k J A D,k L F J,k L D F,k D I O,k E R E,k E O B,k I G L,k G M M])
]
private def rsT7 : List (List Lit × List Cid) := [
  ([P K O Q,N G I L,P D E F],[k A A B,k A A E,k A A K,k A A L,k A A Q,k A A S,k L F F,k L F K,k B L K,k E D Q,k B I B,k E D D,k E D E,k K F B,k E B A,k E B M,k E E F,k B L J,k B E G,k D M J,k D S R,k F F L,k B J O,k E B K,k F G R,k D R D,k L A S,k J L J,k J M F,k D M A,k F F O,k K F A,k I Q O,k B S T,k L F L,k E I L,k G J G,k K O J,k F D I,k F O R,k G M T,k G T O,k D I O,k B R S,k J F R,k E J Q]), ([P A B D,P I L M,P L M S,N A F I,P D E F],[k A A I,k A A K,k E J Q,k G M J,k J F O,k D I B]),
  ([P G K Q,P E G L,P D E F,P F I L,P K Q R,N L M R,N G I L],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k K F R,k K F M,k K O K,k E D B,k E G R,k J F L,k B Q E,k F G K,k K E A]), ([P I L M,P A D E,P D E F,P F I L,N G I L,N D G J],[k A A E,k A A G,k A A I,k A A L,k A A S,k K T R,k L F M,k B E S,k B J K,k D S B,k E B S,k B I B,k E R Q,k B L I,k E G M,k B E R,k E E F,k E I M,k B E G,k G K J,k K Q F,k K R A,k E B J,k F D I,k F O R,k G J M,k G J L,k I R T,k G M K,k L F O,k K R J,k D G L,k B R S,k E G T,k L F Q,k D G J,k I R S,k D M I,k G T I,k I A O,k F M J,k E O K,k D I B,k G M F]),
  ([N B F I,N G K Q,N E F I,N F L O,P D E F,N G K M,N F I K,P B D G,P E G I],[k A A G,k A A I,k A A K,k A A Q,k D D Q,k G T O,k D D T,k G T D,k B T O,k D M J,k D M K,k D G I,k A B R,k K L G,k I R S,k B A J,k E R S,k B A I]), ([N D G K,P B F I,P A D E,P L O Q,P O Q R,N E G J,P F I L,P I K R,P I K Q,N G K Q,N G K M],[k A A G,k A A Q,k A A S,k A B A,k D M K,k D M F,k F S B,k D M J,k D O T,k B J B,k K L G,k G L I,k I E T,k F Q D,k E O E,k F Q B,k B S K,k G M B,k K Q T,k D G E,k E I I,k J M R]),
  ([P I L S,N J M Q,P K M O,N D E K,P D E F,P L O Q,P O Q R,P F I L,P B F I],[k A A G,k A A K,k A A S,k B A J,k F Q B,k G K J,k B A I,k K Q T,k F F S,k E I I,k I S B,k G L I,k D I J]), ([N G K Q,P B D G,P K M O,N D E K,P D E F,P F I L,N Q S T,N G I L,P A D E,P I M O,N J K M],[k A A G,k A A I,k A A L,k A A Q,k A A S,k L F M,k E R K,k D S B,k E B S,k E B T,k K E S,k E D Q,k E G M,k B O L,k F S B,k G K J,k G J O,k J L F,k D Q I,k D Q J,k I Q K,k L F S,k I F B,k L F T,k D Q Q,k A E L,k A I K,k I E M,k D G E,k K E T,k E I J,k L G A,k K L D,k K L J,k D O O]),
  ([P G K Q,N G K M,P F I L,P D E F,P K Q S,N G I L],[k A A G,k A A I,k A A K,k A A L,k A B A,k K G D,k L F M,k D S B,k E B S,k D O T,k B G A,k B L I,k E G M,k G I A,k J S S,k G K J,k E G T,k F F S,k K Q T,k I R S,k F Q B,k D G I,k G T D]), ([P A D E,P F I L,N D E K,P D E F,N G I L,N D G J,N Q S T],[k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k E R K,k L F M,k L F R,k E B S,k E B T,k D L L,k D I O,k B L I,k E G M,k B E Q,k E B M,k K E M,k E I A,k B O L,k F E O,k G K J,k G L O,k G J O,k E D G,k E G G,k J L F,k K E S,k I Q K,k L G D,k L G B,k A D R,k B R S,k D B I,k B S F,k E J K,k E J R,k K E T,k G R M,k I S B,k E I J,k D D J,k G L I,k K L D,k E I I,k K Q T,k F D L,k J J A,k G M J,k D I A]),
  ([N D E G,N A D E,P D E F,N E F O,N D G J,P O Q R],[k A A B,k A A G,k A A K,k A A L,k A B R,k B S T,k D L L,k B T L,k I Q O,k J A K,k F F S,k J T L]), ([N I L M,N K M O,P O Q R,N G I L],[k A A G,k A A L,k A A Q,k E B M,k E D Q,k G L O,k K E M,k E G G]),
  ([P I L M,N F I L,P O Q R,N J K Q,P L M S,P B D G,P D E F,N G I M,P A B I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k E Q I,k B J I,k B J K,k D Q M,k A D Q,k B O A,k D T S,k I B B,k E D G,k E E F,k F F I,k F F J,k I Q L,k D R E,k K R A,k I B F,k I B E,k J S D,k K B F,k J S J,k D M I,k K R J,k J K I,k E G T,k D J D,k K F R]), ([P D G J,N G I L,P D E F],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L F M,k E B S,k A D Q,k D T S,k E A T,k E D Q,k E G M,k F I K,k F J M,k I J O,k G K J,k K Q F,k A I I,k A J Q,k F J T,k J J S,k F F D,k K T R,k I Q K,k L G G,k J L F]),
  ([P A B D,P L S T,P F I L,P M R S,N F L O,P K M O,P D E F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k K I E,k E J K,k E J R,k D T S,k B M F,k I S B,k A R L,k B J K,k A R K,k E K A,k D I K,k K L E,k F D L,k J J A,k G M J,k D I A]), ([P I L S,N D E K,P D E F,P B D G,P F I L,P L S T,P E G K,P L O Q,P O Q R,P K M O,N J M Q],[k A A D,k A A G,k A A K,k A A Q,k A A S,k F S M,k F Q B,k K B J,k A I M,k G E Q,k G K J,k B O A,k F F T,k D G B,k I T M,k J L F,k I R S,k L F S,k B G A])
]
private def rsT8 : List (List Lit × List Cid) := [
  ([N D E K,P B D G,P E G K,P K M O,N G K M,P O Q R,P M R S,P D E F,P F I L,P L S T,P L O Q,N J M Q],[k A A G,k A A K,k A A L,k A A Q,k A A S,k L G L,k F E O,k F S B,k G K J,k F F D,k E D Q,k K L E,k K L K,k J L F,k D E K,k D I K,k D M G,k D Q R,k B T T,k I Q K,k I E R,k G T O,k A F B,k G R O,k B S F,k A B F]), ([P L S T,P A D E,P K M O,P O Q R,P M R S,P F I L,P E G K,N G K M,P D E F,P L O Q,N J M Q,N D G J],[k A A G,k A A K,k A A Q,k A A S,k A B Q,k E R K,k F E O,k F S B,k G K J,k B O A,k G S D,k J L F,k L G K,k G O A,k B R S,k D R B,k L G M,k G R T,k G M T,k G T M,k F D L,k K L E,k K L K,k D K E,k D Q R,k I F D,k G R O,k G M M]),
  ([N D E G,P F I L,P K M O,P D E F,N G I L],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L B J,k L F M,k L G J,k E B S,k E B T,k E D B,k K E S,k A D Q,k F F D,k B L K,k E D Q,k B I B,k E G M,k E G Q,k D G I,k B L J,k A T F,k B O L,k F S B,k G K J,k B O T,k F F L,k G J O,k I E B,k J L F,k D R B,k L G F,k I Q K,k I E J,k D G E,k K E R,k K E T,k B L S,k E I K,k L G O,k B Q G,k B Q K,k E D F,k K Q T,k E I G,k L G E,k E I I,k G T M,k G L I,k E O E,k D K D,k G M M,k F Q G]), ([N L S T,N E K O,N B F G,P D E G,N K O Q,P F I L,N M Q R,N G I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k E A D,k E D F,k D S B,k E B S,k D T R,k F G Q,k G T D,k F S B,k K Q T,k F I K,k K G S,k E O E,k I E D,k E I I,k G M B,k J B G,k B T B]),
  ([N I L S,P D E G,N B F G,N E G Q,N E F I,P O Q R,P K M R,N G I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L B J,k D S D,k K G E,k K L K,k E B S,k D T S,k K L E,k G T D,k D Q R,k F E O,k F I K,k E I K,k G R O,k J F E,k G M B,k B T B]), ([P F I L,P K M O,N G I L,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A S,k A B A,k L F M,k L G J,k L G Q,k D S B,k E B S,k K E S,k K I E,k F F D,k B K T,k E G M,k F G Q,k G T D,k D O T,k B M F,k D L O,k F S B,k K G S,k B F G,k A G D,k I E D,k F G R,k I D E,k A Q S,k D S M,k D S O,k D S Q,k A Q R,k G L I,k I E T,k L G S,k E O E,k F Q B,k G M B,k L G R,k B T D,k I E E]),
  ([P K M O,N G I L,P D E F],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L B J,k L F M,k L G J,k L G T,k E B S,k K E S,k B K T,k E A T,k E D Q,k E G M,k D Q M,k J K J,k D O T,k D L O,k B A R,k F F K,k J J S,k E J J,k J K I,k B F G,k B A Q,k A L Q,k D O R,k B R S,k D M I,k D S Q,k F F L,k K F G,k K F Q,k I B F,k F G R,k D Q T,k D R A,k E I K,k B S T,k G L I,k K L E,k G M I,k E I I,k E Q L,k K Q T]), ([N F I L,N J K Q,P O Q R,P D E F,N E F O,N D G J,P I L M,P L M S,P M R S,P F G M],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k D L M,k B J K,k D A I,k D Q M,k E A M,k A D Q,k B O A,k D T S,k E A T,k J J S,k E E F,k E I M,k E I R,k E J J,k F F E,k F F I,k F S B,k I Q L,k F F K,k B R S,k A S K,k J S D,k A L Q,k L G I,k A B J,k B S R,k G M I,k B S K,k F R L,k F R M,k B S T,k K F S,k B Q T,k K R J,k F G R,k D Q D,k E G S,k E G T,k D S Q,k I E G,k K F R,k F O I,k D J D]),
  ([N G I L,P D E F],[k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k L B J,k L F M,k L G J,k L I A,k B E S,k D S B,k E B S,k B L I,k E G M,k B M Q,k F S B,k K Q F,k L G G,k E J G,k I E B,k B J I,k B F E,k D Q B,k L I B,k F O R,k L F R,k G T D,k L G F]), ([P E G J,P O Q R,P D E F],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k B O A,k E A T,k E D Q,k A S I,k F F K,k I Q O,k A S F,k A L Q,k F F O,k F F Q,k F F D,k J K E,k J K G,k I Q K,k E B J,k J L F,k J K T,k E G G,k G L O]),
  ([N M O Q,P L S T,P E G K,N E F O,P O Q R,N K M O,P D E F,P A D F,N B L O,N F L O,N E L O],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k E E K,k E G G,k L I E,k E I M,k B O A,k D O K,k D T S,k F G S,k A G D,k A R M,k B B K,k F I K,k B S T,k I D D,k I K F,k I K L,k I R D,k A I I,k D R M,k E T K,k F A F,k E J K,k E R T,k J T L,k B R S,k J A L,k I D K,k D M I,k D M K,k J G G,k K O Q,k E G S,k K B T]), ([N F L M,P B D G,N B F I,N L M O,N K O Q,P F G K],[k A A S,k A A T,k J K R,k J K E,k D M I,k E B J,k G T O,k J K T]),
  ([P B D G,P M O Q,P O Q R,N B F I,P A D E,P L M S,P L M T,N F L O,N I O Q,P E G K,P E G I,P D E F],[k A A E,k A A G,k A A Q,k A A S,k A A T,k D E E,k L I D,k G L O,k B O A,k B I B,k A S M,k E B A,k G J B,k E R M,k A L S,k L I G,k E R Q,k I Q M,k I R R,k I R S,k E B J,k D L G,k B F T,k D M I,k I R T,k I A M,k G T O,k E O K,k F Q Q,k G M F,k K R J,k D G R,k E E R,k G J I]), ([P L S T,P E G K,P O Q R,N I L S,N F L O,N A L O,P E G I,P E I L,P D E F,N B F I,P A D E,P L M S,N K M O,N B L O,N E L O],[k A A E,k A A G,k A A K,k A A Q,k A A S,k A A T,k L I E,k A B Q,k G R Q,k B O J,k K L K,k G T D,k B O A,k B I B,k L I F,k D E E,k A I J,k G L O,k L I I,k A S M,k A I I,k A D R,k G J B,k B R S,k B S F,k E J K,k E J R,k E J S,k D R E,k I Q M,k I R S,k D I F,k E B J,k B F T,k G R L,k I R T,k D D E,k K L G,k E E R,k K R J,k F E A,k J J G,k G O R,k D I Q]),
  ([P F L M,N I K Q,P E I L,N B F I,P A D E,P L M S,N F L O,P E G I,P D E F],[k A A E,k A A K,k A A Q,k A A S,k E R Q,k B I B,k I Q M,k E B K,k I R T,k D G R,k G M F,k I A J,k E O K]), ([N L S T,P L O Q,P O Q R,P D E F,P E I L,N B F I,P A D E,P E G I,N I L S,N K M O],[k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k B O O,k K Q T,k G K J,k K Q F,k G T D,k B O A,k E G R,k B L I,k B Q F,k E G T,k B Q G,k K L G,k E G S,k D D Q,k L I K,k A S A,k J K E,k G I A,k E B J,k D G J,k J K T,k J T B,k G L O,k E R S,k E E K,k I R D])
]
private def rsT9 : List (List Lit × List Cid) := [
  ([N O S T,N B L M,P B D G,N I O Q,N M O Q,N F L S,P F I M,P I K S,N J M O],[k A A L,k A A T,k E I G,k E G S,k J T F,k B J A,k E D G,k J S O,k I D J,k D L G]), ([N M O Q,N F L M,N B L O,P G K R,N I O Q,P I K S,N E F O,P O Q R,P D E F,P L S T,N D E G,N E L O,N K M O],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L B J,k E B B,k L I E,k E G G,k D G B,k A D Q,k B L B,k B L K,k D O K,k D T S,k E A T,k A G D,k B J K,k A I J,k B S T,k E I B,k I K A,k I K L,k I R F,k I D D,k J K A,k A I I,k B J F,k F K G,k E J K,k E R T,k D R M,k E R K,k J S R,k J T L,k B R S,k D Q R,k I R A,k B E M,k J A M,k L I M,k K G Q,k K B O,k K B T,k J T G,k K G I,k K K L,k I E L,k I T D,k D L E]),
  ([N F L M,P G K Q,P L M S,P O Q R,N I L S,P D E F,P G K R,N B F I,P I K O,N B L O,P I K S,N E F O,P L S T,N D E G,N E L O,N K M O],[k A A G,k A A K,k A A L,k A A Q,k A A T,k L B J,k L I E,k G L J,k K L K,k B G D,k B L K,k A I J,k B S T,k B L I,k D E E,k L I O,k E I B,k A I I,k B K K,k G L O,k D E B,k D R E,k J K O,k J K T,k E J K,k E R T,k G O F,k D L G,k K G I,k D D Q,k B R S,k K B O,k K L G,k E G S,k E G T,k K R J,k E R A,k K B M,k I D J,k K G F]), ([P L O Q,N B F I,P O Q R,N I L S,P D E F,N D E G,N K M O],[k A A D,k A A G,k A A K,k A A L,k A A Q,k L B J,k L I D,k L I E,k D G B,k F E O,k F S B,k G E Q,k G K J,k K L K,k K Q F,k B L K,k B O A,k A I J,k B S T,k A Q G,k I E B,k B J Q,k E I B,k B L I,k A I I,k A Q F,k L I L,k L I J,k A Q A,k A Q B,k D G J,k D G K,k D T E,k K G B,k L I Q,k B B K,k E R Q,k L I K,k E F K,k I R R,k K L G,k D L G,k E G T,k K R J,k F E A,k F Q Q,k I A M,k B R S,k E J R,k G O R,k J J G,k D I Q]),
  ([P A B D,P F L M,P O Q R,P M O Q,N I L M,N I L S,P I K O,P E I L,P D E F],[k A A G,k A A K,k A A L,k A A Q,k L B J,k G K B,k G K O,k G L J,k E J L,k E J R,k E J S,k B L K,k B L I,k I S F,k E I B,k D G R,k D G S,k K L G,k K J S,k E G T,k K R J,k F E A,k J J G,k G O R,k D I Q]), ([P L M S,P M S T,N F M O,N I O Q,P D E F,P B D G,P E G I,P F L M],[k A A K,k L I D,k F Q Q,k K D G,k I A M,k F G E,k D L G,k I S D]),
  ([P I K Q,P F L O,P A D E,P O Q R,N B F I,P B D G,N I L M,P D E F,P E G I,P F L M,P M O Q,N I L S],[k A A A,k A A G,k A A I,k A A L,k A A Q,k A A S,k L B J,k E R R,k L I D,k F E S,k G K J,k G K O,k K L G,k K L K,k B L K,k B I A,k G S J,k K I J,k E I B,k I Q M,k E G T,k K R J,k L I T,k K J S,k D K T,k I A M,k A F S,k G S I,k F R G,k G M F,k J A O,k D G S]), ([P F L M,P M O Q,N B F I,P A D E,P O Q R,N I L M,P E G I,P D E F,N I L S,P E I L,N L O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B Q,k E R Q,k L I D,k L I E,k F E S,k K I E,k G T D,k B O A,k B I A,k A B O,k D R I,k I Q Q,k A I J,k I Q M,k A I I,k E B J,k L I S,k B R S,k L J A,k D K S,k E B L,k I A M,k K O L,k G S I,k F Q T,k A B F,k G M F,k E G S,k B S G,k D G R,k F M G]),
  ([P M O Q,N B F I,N I L M,N I L S,P O Q R,P D E F,P A D E,P E G I,P E I L,N L O Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I E,k B O D,k L J B,k G L K,k G L O,k K L K,k K I J,k G T D,k B L K,k B O A,k A F I,k D R F,k J K E,k D E A,k J K O,k A I J,k E I B,k E J K,k E R T,k G O F,k E B J,k D L G,k A I I,k J K T,k B R S,k D D Q,k D D R,k L I G,k K L G,k K J S,k D D L,k E G T,k K R J,k E R A,k K B M,k I D J,k K G G]), ([P O S T,P I K S,P O Q R,N I L S,P D E F,N B F I,P L M S,N F L M,P G K Q,N D E G,N E L O,N K M O,P A B L,P L O S],[k A A K,k A A Q,k A A S,k A A T,k L I R,k B Q I,k E R D,k B O A,k J K E,k J D F,k B Q G,k I E B,k E B J,k D G K,k L I Q]),
  ([P I K Q,N F L M,P O Q R,N I L S,P D E F,N B F I,P L M S,N M O Q,N D E G,N K M O],[k A A G,k A A I,k A A K,k A A L,k A A Q,k L B J,k L I E,k E B B,k E G G,k L I R,k K L G,k K L K,k B L B,k B L K,k D E S,k D O K,k D T S,k A I J,k B S T,k E I B,k I B I,k I K L,k I R F,k A I I,k A G T,k E J K,k E R R,k E R S,k G O F,k B R S,k J M K,k D D R,k D D S,k G T O,k K K E,k D M K,k E T G,k L J E,k E I G,k L I M,k E Q Q]), ([N F L M,P L M S,N K M O,P O Q R,N I L S,P D E F,N B F I,N M O Q,N D E G],[k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I E,k E B B,k E G G,k L J F,k D E S,k D T S,k J K E,k A I J,k B S T,k I B I,k I R F,k D K S,k E B L,k A I I,k E J K,k E R S,k G O F,k K O Q,k B R S,k E Q Q,k J T F,k I D J,k E D G]),
  ([N D G I,P F L M,P O Q R,P L M O,P E G I,P D E F,P F L S,N I L S,P J K M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k L B J,k A I F,k F S O,k L I D,k L I E,k B T I,k K I B,k K L K,k A D Q,k B L K,k B O A,k D O K,k A I G,k I Q M,k D L G,k A D O,k E I B,k B L I,k I K M,k A B R,k D K S,k D K T,k D L A,k K L G,k K K E,k E G T,k B D E,k E S F,k I T D,k K K L,k F Q J,k G K F,k I A S,k E G S,k B S F,k B J A,k J F J,k E M B,k K E E,k K E K,k K L S,k J A J,k D L J]), ([P M O S,P A B D,P J K M,P L M O,N E F S,P F L M],[k A A K,k A A L,k A A Q,k J F S,k F D Q,k D O K,k G O R,k I K F]),
  ([N I K R,N E O Q,P I K Q,P D I L,P A B D,P F L O,P O Q R,N E F O,N D E I],[k A A G,k A A K,k D G S,k J A O,k F E G,k A D L,k G R G,k G O S,k I M Q,k D B O]), ([N B F L,P I K Q,N L O Q,P O Q R,N K M O,P J K M,P L M O,P F L M,P Q R T,P D E F,P D G I,P E I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k L B J,k D E I,k L I D,k D O D,k A D Q,k I A J,k B L A,k B L K,k E D Q,k I A M,k F J R,k E I B,k I J O,k B R S,k E J M,k E J Q,k E J R,k J G E,k L J J,k L J K,k E I G,k K K E,k F E B,k J J I,k G O R,k D I S])
]
private def rsT10 : List (List Lit × List Cid) := [
  ([P I K Q,P F L M,P A D E,P O Q R,N K M O,N B F I,P L M O,P D E F,N L O Q,P J K M,P D G I,P E I L,N I L S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k L B J,k B B K,k A B Q,k E R Q,k K L G,k K I J,k B L A,k B L K,k A B O,k I Q Q,k E G T,k E I B,k L J L,k A F S,k E O I,k F Q J,k F R G,k A B F,k G M F,k E I G,k B S G,k F Q T,k K K E,k D G S,k I I F,k J A O,k E R J,k G R E]), ([P L M S,N B F I,N K M O,P O Q R,P D E F,N I L S,N M O Q,N D E G],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L I D,k L I E,k E G G,k L I R,k L J G,k D G B,k E I M,k B O A,k B I B,k A I J,k B S T,k D T J,k B B T,k F F O,k A I I,k L J I,k I Q M,k L J M,k E B J,k E B L,k K O Q,k F D Q,k F Q J,k G K F,k G Q A,k I A M,k E G S,k D G R,k B R S,k J F M,k E J Q]),
  ([P F L M,N B F I,P O Q R,N K M O,P A D E,P L M O,P D E F,N L O Q,P J K M,P E I L,N I L S,N I K R,N K Q R,P E G I],[k A A A,k A A E,k E R Q,k K I B,k I Q M,k D K T,k E B L,k L J M]), ([N B F I,N I L M,P O Q R,N K M O,N I L S,P D E F,N D E G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I E,k L I R,k D G B,k B L K,k K M T,k B S T,k D T J,k E I B,k E J D,k L J D,k E F K,k E G G,k L J O,k B O I,k K J S,k K O K,k D D R,k L J Q,k D R G,k J K E,k E R R,k E B L,k J M K]),
  ([P F I K,P A B L,P O Q R,P I K Q,N F L O,P B F I,P I K O],[k J M K,k I F A,k E R B]), ([P B L M,P A B L,N K M O,P L O S,P L M O],[k A G D,k E Q Q,k E R D,k E J F]),
  ([P L M O,P I K Q,N I O Q,P D E F,N K M O,P O Q R,P B F I,P A D E,N F L M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L B J,k B I M,k L I D,k L I E,k G L O,k B L B,k B L K,k D T S,k A S I,k E G G,k E I B,k E S T,k A S F,k I R F,k A I I,k E R K,k E J K,k E R R,k E R S,k G O F,k I R A,k B R S,k L J S,k A F M,k D Q J,k D Q K,k K K E,k L J T,k I D D,k L I M,k D R M,k E R D,k F R E,k I F B,k K K L]), ([P I K Q,N F L M,P D E F,P A D E,P O Q R,P B F I,N I L M,N K M O,N I L S],[k A A G,k A A L,k A A Q,k A A T,k L B J,k L I D,k K L G,k K L K,k B L K,k B O A,k A S I,k B I M,k L K A,k E I B,k B L I,k A S F,k D R E,k E B B,k J K T,k E G T,k E R K,k G O F,k K R J,k D Q J,k D Q R,k K J S,k I D T,k E R A]),
  ([N F L M,P B F I,N K M O,P D E F,P A D E,P O Q R,N I L M,N I L S],[k A A G,k A A L,k A A Q,k A A S,k A A T,k L I D,k L K B,k B O A,k J K E,k A S I,k E B J,k E B L,k A S F,k K O Q,k E R K,k D Q I,k F O O,k I D O,k J K T,k E G S,k F R T]), ([P L M O,N F O Q,P E I L,P A D E,P D E F,P O Q S,P B F I,N J K Q,N G I K,N K M O,P F L M],[k A A G,k A A I,k A A L,k A A Q,k L B J,k A B Q,k B B K,k G K D,k J K K,k B L B,k B L K,k E T T,k E J E,k A F L,k E I B,k A K D,k F Q J,k I F E,k E I G,k K O Q,k F Q T,k E B L,k K K E,k D J I,k I I G,k E R J,k A B M,k G R E,k G O G,k J A O,k D G S]),
  ([N I L M,N I L S,P O Q R,P D E F,N K M O,N D E G],[k A A D,k A A G,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I D,k L I E,k L J R,k D G B,k B R D,k K L K,k B L K,k B M Q,k B O A,k B I A,k A S I,k B S T,k A Q G,k E I B,k E J G,k B L I,k A S F,k A B Q,k L K D,k A Q F,k A F L,k E R K,k E R Q,k F Q O,k D Q R,k I Q M,k A F O,k E B J,k F R G,k L K E,k E F K,k F E S,k F S G,k G S L,k I F M,k D J G,k D J I,k K I R,k K J S,k E G T,k F Q Q,k K R J]), ([N I L S,N D E G,P O Q R,N K M O,P D E F],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I D,k L I E,k L K F,k D G B,k K L K,k A D Q,k B L K,k B O A,k B I B,k A I J,k B S T,k B J K,k B J Q,k J K F,k F M B,k I R L,k A D O,k E I B,k B L I,k A I I,k E I M,k E I T,k K O K,k K Q F,k E R Q,k B S F,k A I B,k E J L,k E S B,k E S D,k F E S,k E G T,k D R I,k I Q M,k E T L,k B R S,k K A B,k G S F,k F K J,k J A J,k D K T,k D L G,k D L J,k K K E,k J G O,k K D I,k K M F]),
  ([N L M O,N D G I,P O Q R,N I L M,P E G I,N E F M,N F S T,N E F L],[k A A G,k A A L,k A A Q,k E F K,k E F M,k D R E,k E G R,k G K O,k B Q S,k I S D,k K E G,k D L G,k K I S]), ([N D E G,N K M O,P O Q R,P D E F],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k L I E,k L K G,k D G B,k B O A,k D O K,k D T S,k E G R,k B I B,k A I J,k B S T,k G F O,k J S M,k J T M,k K A D,k J F I,k B L I,k A I I,k E R S,k E S B,k E S F,k E J Q,k E S K,k I Q M,k I R L,k B R S,k F K L,k D K S,k L K I,k G L O,k K Q R,k E G G,k I K M,k I R F,k I T D,k K E E,k K J K,k E G T,k K E K,k K L S,k J A J,k D L J]),
  ([P M O S,P F L M,P D E G,P L M O,P J K M],[k A A I,k A A K,k A A L,k A A Q,k A A T,k F Q J,k J K K,k D T S,k I A I,k A S E,k I R I,k G I D]), ([P L O S,N L O Q,P D E G,P O S T,P F L O],[k A A I,k A A K,k A A T,k F Q T,k E A M,k I A I,k A S E,k D T A,k G I O])
]
private def rsT11 : List (List Lit × List Cid) := [
  ([N B F L,P G I K,P D E G,P O Q R,N G O Q,N K Q R,N I K R,N E I J,P E I L],[k A A B,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k A R A,k I A J,k D A R,k B I B,k F B T,k I A K,k D G S,k G O B,k G M E,k A I R,k B R T,k I A Q,k D M S,k J B F,k J Q E,k I E A,k E Q E]), ([P F L M,P L M O,P D E G,P O Q R,N E I J,N E G I,N K M O],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k B B K,k G K B,k B L B,k B L K,k B I B,k B A A,k G K J,k E G G,k E I B,k A S M,k D T J,k L K K,k G J B,k E I G,k K O Q,k L K L,k K K E,k D R S,k F M O,k L K M,k A F S,k E O I,k F R G,k G M B,k J Q E,k B T A,k D T G,k F I D]),
  ([P L M O,N K M O,P D E F,P O Q R],[k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k L B J,k L I D,k L I E,k L K J,k G L O,k B L K,k D T S,k A O S,k F G L,k E G G,k E I B,k L K O,k I Q T,k I R G,k I R F,k J K E,k F F Q,k F F R,k F F S,k D R S,k D R T,k J L A,k J O E,k K K L,k B K L,k J S T,k D S I,k D T D,k J S O,k I D E,k B J A,k F R T,k E G S]), ([N F L M,N E G I,P O Q R,P D E F,N L M O],[k A A G,k A A K,k A A T,k L I D,k D R E,k J K O,k F F S,k D S I,k J S M,k K L K]),
  ([P L M S,P M S T,P D E G,N L M O,P F L M],[k A A B,k A A K,k A A L,k A A Q,k A B A,k F Q Q,k D T S,k I A I,k I Q L,k D S S,k G I J]), ([N G I K,N I L S,N E I J,N E F L,P O Q R,N L M O,P F L M,P D E G,N E G I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L B J,k D R R,k D R S,k D S D,k E I M,k K L K,k B J J,k B L K,k B O A,k D T S,k K L G,k A S I,k F E S,k F S G,k D S I,k D S E,k E I B,k B L I,k F I K,k G S O,k I F L,k K K E,k E G T,k A I R,k G M E,k K R J,k B R T,k L K S,k K J S,k K Q F,k B E O,k D O D,k D T J,k F G T,k I B T,k F I F,k D T A,k B T A,k J T Q,k G M B,k E Q D]),
  ([N I L S,N E F L,P O Q R,P F L M,P D E G,N E I J,N L M O,N E G I],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L K T,k E F E,k E I M,k B O A,k D T S,k F B T,k F M Q,k F E S,k G K O,k F I K,k G M E,k J L G,k A I R,k D M Q,k D T E,k B R T,k F I D,k I A Q,k B T A,k G M B,k E O K,k G S I,k K Q F,k D R I]), ([N L M S,P D E G,N B F G,P F M S,N E I J,P B D I,P I L S,P O Q R],[k A A E,k A A G,k A A I,k A A K,k B J R,k E I T,k K Q F,k D O D,k D T J,k I B T,k F I F,k E Q D,k B T A,k G M B]),
  ([N K M O,P O Q R,P D E F],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I D,k L I E,k L K J,k L K Q,k B M Q,k B O A,k D T S,k B I B,k A S I,k A O S,k F G L,k E I M,k E J G,k B L I,k F I K,k L K R,k G K O,k A I R,k F F O,k L L A,k B F D,k F D B,k F M T,k J T M,k B F B,k G M E,k F G D,k F I B,k B R T,k D S S,k L L B,k G I I,k G F J,k G I J,k D T I,k K R J,k F I I,k E G T,k B T A,k K I R,k G M B,k D G R,k E O K,k I S F,k I A Q,k D M Q]), ([P F L M,N E G L,P I K Q,P L O S,N J K M,P L M O,P D E G,P O Q R,P F M O],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B B K,k G K B,k B J K,k J K K,k A D S,k B O A,k G K J,k E G G,k A T R,k A S E,k B I R,k B L I,k D O D,k D T A,k K I L,k L K L,k B I F,k F L B,k G I M,k E G J,k A K T,k K J D,k G J R,k E G T,k D L E,k K R D,k G F R]),
  ([N L O Q,N L S T,P I K Q,N J K Q,P L M Q,N J K M,N E G L],[k A A I,k A A O,k A A S,k A A T,k D T A,k E A M,k K I L,k A S E,k E G J,k G I M,k K Q S,k K J D,k E G T]), ([N K M Q,N B F G,P K M O,N F L O,N E K M,N E G K],[k A A K,k D I J,k D S M,k G T K,k J L D]),
  ([P I L S,P D E G,P O Q R,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k L L D,k B K E,k K I E,k A D S,k B O A,k D O K,k D T S,k A S I,k B F D,k F D B,k F G L,k F M T,k G F O,k J S M,k J T M,k B L D,k G F D,k G L E,k B M F,k F K L,k B L I,k F I K,k A S F,k B F B,k G M E,k F F S,k F G D,k A Q D,k D R R,k D R S,k F I B,k D R M,k L L E,k D R F,k L L F,k G I K,k G K J,k K Q T,k I S K,k J L F,k E G T,k L L G,k B J B,k G L I,k G G E,k E I I,k I O F,k J A S,k B S A,k B T B,k G T Q,k G M B,k E O E]), ([N B F I,N E G L,N M Q R,N G L Q,N I L S,N E K M,N A B D,N F I K],[k A A I,k A A K,k A A L,k A A Q,k A A S,k L B J,k E A B,k G T M,k B L K,k D O K,k K I L,k A J J,k D I K,k B L J,k G T Q,k B G G,k K L E,k B S A,k E I K,k A J E,k B L S,k I S J]),
  ([N E G L,N M Q R,N I L S,N G L Q,N D G K,P K M Q,N B F G,P D E G,P L Q R,P F I O,N A L O,P F I L,N E K M,N A B D,N F I K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L L J,k B L K,k D T S,k K I L,k A L T,k A F L,k G R O,k B L J,k F I K,k B O K,k F R A,k B S L,k G M B,k F Q S,k J O K,k B T B,k D M G,k I S A,k K L E,k B L S,k E I K]), ([N A D E,N D G K,N I L S,P K M O,N F L O,N M Q R,N B F G,N E G O,N G O Q],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k L B J,k K I F,k D T S,k E G J,k F I K,k J B I,k B T B,k B T D,k J B G,k G T K,k B M B,k J L D,k E I K,k D M G,k K L E])
]
private def rsT12 : List (List Lit × List Cid) := [
  ([P L O Q,P G I O,P I R S,P F I O,P D E G,N I L S,P K M O,P F I L,P O Q R,P Q R T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k B O O,k F E Q,k F S D,k F T T,k G K K,k K Q T,k K I F,k A D S,k D O K,k B I G,k A S E,k A S M,k B O L,k G S B,k I E D,k I E S,k I M F,k J L F,k I E L,k B I F,k G J B,k G I Q,k G M E,k A K O,k J L A,k D L E,k K L J,k E G J,k L L L,k J B I,k G M B,k L L K,k G R O,k I A I,k G T M,k G T Q,k E O T,k D I K,k B S A,k J S R,k K L E,k I O T,k E I K]), ([P D E G,P O Q R,P D E F],[k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k L B J,k L I D,k L L D,k L L I,k B L K,k B O A,k A S I,k F G L,k B I G,k B L D,k G F D,k K L B,k K L K,k E I B,k B L I,k A S F,k A L M,k B I F,k D R R,k D R S,k D R T,k D S I,k D Q R,k K L G,k K K E,k B J F,k E G T,k L L M,k K I L,k E G J,k K L J,k K R D,k D S F,k L K L,k J L A]),
  ([P D E K,P O S T,P L O S,P I M O,P F I M,P A D E,N F I K],[k A A B,k A A K,k A A L,k A A Q,k G T M,k D T S,k I F B,k A R L,k E R D,k A R K,k G O I]), ([P M Q R,P F I O,N F L O,P K M O,P D E F,P A D E,N D G J,P Q R T,N I L S],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L B J,k A T T,k E R L,k K L J,k B L K,k B I G,k G L F,k G L I,k J L F,k K L B,k K R F,k D Q Q,k E I B,k B I F,k B Q O,k D Q J,k K R D,k J L A,k L L O,k K K E,k D L E,k B Q I,k L L Q,k B Q G,k D I J,k L G K,k I S B,k B R S,k E R T,k G O F,k K B O,k E R D,k I E B,k I E L,k I F B,k K G I,k G T O,k D G K,k D M F,k I T E]),
  ([P E K M,P Q R T,P O Q R,P D E F,N F L O,P K M Q],[k A A G,k A A I,k A A K,k A A S,k L I E,k L L D,k L L O,k K I L,k I S B,k B S T,k F E O,k F F S,k G R Q,k J T L,k J A Q]), ([P J M Q,N B L O,P O Q R,P Q R T,N A L O,P D E F,N F L O,N I O Q],[k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k L I E,k L L D,k L L O,k I E B,k D O K,k A I J,k B S T,k D G B,k D G E,k I T F,k A I I,k K F F,k A Q K,k I E Q,k I R R,k A Q J,k B S F,k E J K,k E R S,k G R L,k B R S,k J T L,k G T J,k I E L,k J A J,k B S A,k I O F]),
  ([N I L S,N F L O,P D E F,P O Q R],[k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I D,k L I E,k L L D,k L L O,k K L K,k B O A,k E A T,k A S I,k B L D,k J L F,k A I J,k B S T,k B L I,k A S F,k A T A,k A I I,k E R K,k D Q F,k D Q I,k D Q R,k K L A,k K L G,k E G T,k L L R,k E G J,k K I L,k L L S,k F E O,k F S B,k K Q T,k L L T,k B M A,k E I K,k K L E,k L G K,k D I K,k B R S,k A I L,k A I O,k F K T,k L G O]), ([N F L O,P O Q R,P D E F],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k L I E,k L L D,k L L O,k L M A,k D O K,k K O A,k J L F,k A I J,k B S T,k D G B,k G F O,k J S L,k J S M,k I J F,k A I I,k F M E,k J F I,k E R O,k E R S,k A Q F,k B S F,k E J Q,k A M D,k D R I,k I R R,k I S B,k E S Q,k E M F,k B R S,k K Q T,k A J A,k G T J,k F K L,k D I J,k B S A,k G L I,k I L T,k E I I,k B L R]),
  ([P I L S,P K Q R,P F L O,P D E F,N E I K,P E G I,P E I L],[k A A I,k A A K,k A A L,k A A Q,k L I D,k F I I,k E G R,k J F I,k D G R,k F G K,k K J D,k K E I]), ([P K Q R,P F L O,P A D E,P E I L,P K M O,P D E F,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A S,k A B Q,k E R R,k K I E,k A M K,k K O L,k B D F,k F A E,k B D E,k A K D,k E S F,k I T F,k L M D,k K L G,k D G R,k D J G,k I A J,k F O L,k E O O,k G M F]),
  ([P D E I,P O S T,P K M O,P I K Q,N E F I,P M Q R,P F L O,P A D E,P E I L],[k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L B J,k A G K,k E S O,k G Q A,k I A J,k B L K,k E R R,k K I D,k F E B,k E I B,k K Q G,k K K E,k D R F,k D Q J,k E O I,k F O L,k G M F]), ([N L O S,N D E I,P D E F,P I K Q,P K M O,N J K Q,P M Q S],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k L B J,k A G I,k B K E,k K I F,k K K F,k B L K,k B I G,k K L D,k D J L,k E I B,k B I F,k E G J,k K K E,k B A L,k D G S,k F G A,k I T F,k J A F,k F G G,k K A E]),
  ([N I L S,N L O Q,P D E F,N D G J,P E G I,P F L O,P K M O,N J K Q,P A D E,P E I L],[k A A A,k A A G,k A A I,k A A K,k A A S,k L I D,k E R R,k L M E,k K I F,k B I G,k G D J,k K I L,k K L B,k A M G,k E G T,k B I F,k E B L,k E G J,k E G K,k K L J,k K R D,k L M F,k L M G,k F E B,k F Q T,k K D L,k E S G,k I T D,k D L E,k I A M,k B R S,k E J R,k G O R,k J J I,k D I S]), ([P O Q R,P D E F],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k L I E,k L L D,k L L O,k L M B,k B O A,k B I G,k B L D,k A I J,k B S T,k D G B,k G K J,k B L I,k B I F,k A I I,k B J T,k D T J,k K I L,k L M E,k L M I,k E G J,k E G T,k G D R,k J F I,k K A D,k K Q S,k E J Q,k E S F,k B J M,k B R S,k I T D,k F K L,k D L E]),
  ([P E G I,P I L S,N D G J,P F I O,P F L Q,P D E F,N E G J,P I O Q],[k A A K,k A A L,k A A Q,k A A T,k L I D,k E G R,k J F I,k K A F,k E J Q,k F G K,k F G I,k B R S,k K E D,k J D K,k F K L,k D L I]), ([N F S T,N D E K,P K M O,N E F Q,P L O Q,P F Q S,N E G L,P F L O],[k A A B,k A A I,k A A L,k A A Q,k A A S,k A B A,k D T S,k E G R,k I Q L,k K E I,k D T B,k K J B,k G I L,k D I K,k J D T,k E J I,k B D S,k B D T])
]
private def rsT13 : List (List Lit × List Cid) := [
  ([P E K M,P A B F,P K M O,P F Q S,P B D I,P G L Q,N O Q S,P L O S,N E F Q,N E G L],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k L B J,k J D T,k I S K,k I S M,k I S R,k B L K,k G F D,k E J I,k A Q E,k I Q L,k E I B,k E Q F,k D R S,k G I M,k G I R,k D O E,k K K K,k I F T]), ([N B F L,N E G L,P K M O,N L S T,P F Q S,P L O S,P D E F,P F L O,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L I A,k L M J,k A D Q,k F G I,k D A R,k D O K,k D T S,k A S I,k E F S,k E G M,k F K D,k G O B,k I A R,k A R L,k J D S,k I J Q,k B S A,k A R K,k B R T,k I A L,k D I O,k L M L,k J B B,k F G K,k G I Q,k J F R,k L M M,k A J J,k D I K,k D I M,k A J E,k K J B,k K J I,k K L Q,k G I M,k G F L,k B Q G,k I S J,k K O M,k E I G]),
  ([P I L S,P L O S,P F L O,P K M O,P D E F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k F S R,k L I A,k L M J,k B A A,k E D Q,k B I G,k G F D,k I Q Q,k B F D,k F D B,k F M T,k G F O,k K A F,k B M T,k E F S,k E G M,k I Q O,k B F B,k E B L,k B D B,k L A S,k B I O,k L M K,k D G B,k F I B,k G M E,k L M O,k E O M,k F Q S,k G M B,k D T K,k B T A,k F I I]), ([N E G L,P J M O,N E I J,N O Q S,P G J M,N A B F,P L O Q,N G I K,N L Q R,N L O R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k L B J,k K E Q,k D T B,k D T K,k E A O,k K I T,k D A R,k D O K,k A L T,k A Q E,k A S E,k E I B,k G O B,k I J F,k D R J,k D R K,k D R S,k F O J,k K K E,k B S K,k G M B,k F Q T,k G G K,k B T A,k E G S,k E J I,k F I G,k F R B,k K K J]),
  ([N E G I,P B F L,P F L Q,N O Q S,P J M O,P G J M,P K O S,P E G L,N G I K],[k A A K,k A A Q,k A Q D,k D G D,k D S R,k F I A,k K F K,k K G M,k E J I,k F R B]), ([N A B F,N O Q S,P K M O,P G I L,N E I J,P L O Q,N E G J,N M O S,P F L O,P L O S,P A E F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k B D B,k A B F,k F B B,k E G O,k D A R,k D O K,k B G J,k B I G,k G F D,k B S F,k G O B,k I J E,k F Q S,k F Q T,k F R A,k L A S,k K J A,k E G S,k E I G,k D L S,k B M R,k L M R,k L M S,k F M D,k K I O,k K K I,k E J I,k F R B]),
  ([N L O R,P Q S T,P L Q S,N A F L,P D E F,N D G J,N B F L,N G I O],[k A A I,k A A K,k L I D,k L M J,k B K B,k B O M,k B K A,k D L I,k I A M,k B R S,k E J R,k G O R,k J J J,k D I T]), ([P D J M,N A F L,N D G J,P G I L,N B F L,P J M O,N E L O,N G I O],[k A A K,k I L I,k I L T,k G O R,k I A M,k B R S]),
  ([P L Q S,P G J M,P D E F,N B F L,P F L Q,P E G I,N O Q S,P K M O,P F L S],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k L I D,k L M J,k F S S,k B D I,k A D Q,k E G O,k D O K,k E D Q,k B I G,k A Q G,k G D O,k I A S,k F G I,k A D O,k I A R,k I Q O,k B I Q,k L A S,k K I Q,k B S F,k B I O,k E I F,k E J I,k J D K,k F E E,k G E E,k K E J,k G Q D,k L O A,k E M B,k J G A,k L O B,k B S A,k B T Q,k L F I,k K F T]), ([P E G L,P L O S,P F L O,P D E F,P K M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L B J,k B D F,k F S R,k L I D,k L M J,k L M Q,k B A A,k A D Q,k B L K,k D A R,k E D Q,k B I G,k B D E,k I Q Q,k A Q F,k E F S,k E G M,k K L B,k A D O,k E I B,k G O E,k I Q O,k F G G,k B D B,k K L F,k L A S,k I T F,k L M T,k E O M,k I A I,k I A J,k D G B,k D G E,k D G S,k D G T,k I A S,k L O D,k B S F,k K K K,k J D I,k K T E,k E L T,k E M A,k K A S,k K D S,k D L I,k E G S,k K A I,k B J A]),
  ([N L O R,P B D I,P A B F,P K M O,N O Q S,P L O S,N E G L,P D E F,N D E K],[k A A I,k A A K,k A A S,k A A T,k B O S,k D T B,k L I A,k K J B,k B G G,k A S I,k D I K,k K A L,k F G I,k L M M]), ([N L Q S,P L O S,P F L O,P K M O,P D E F],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L B J,k B O Q,k B O R,k F S R,k L I A,k L M Q,k L O E,k A D Q,k B Q B,k B L K,k D A R,k D O K,k D T S,k E D Q,k E G R,k G F D,k I Q Q,k A S I,k K L B,k A Q G,k F K B,k B K I,k E I B,k G O E,k I J F,k A R L,k I Q O,k D R S,k I J Q,k A R K,k L M T,k K K K,k E O M,k F D A,k I A L,k I A R,k G M E,k B R T,k B S A,k L O F,k G I M,k K B A,k K Q J,k I S K,k E Q F,k D I K,k I F T,k K L E,k I Q A,k E I K]),
  ([P L O S,P F L O,P K M O,P D E F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k F S R,k L I A,k L M J,k L M Q,k L O E,k L O G,k D A R,k D T S,k E D Q,k B I G,k I Q Q,k A S I,k E F S,k E G M,k K L B,k B K F,k G O E,k A R L,k I Q O,k K L F,k K I Q,k A R K,k L M T,k E J I,k E O M,k G I R,k I A L,k J B B,k D I O]), ([P F L O,P K M O,P D E F],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I A,k L M J,k L O I,k B A A,k F F Q,k B L K,k E D Q,k G F D,k E F S,k D T L,k F F F,k E I B,k I Q O,k B D B,k K K E,k B D A,k D Q J,k D R S,k F G F,k F O L,k F G L,k I T F,k B S T,k D G S,k G M F,k I A J,k E O M]),
  ([P I L Q,P E G L,P G I L,P B E G],[k A A D,k A A K,k B F A,k F M D,k B E T,k D G B,k F I A]), ([N E G I,N F L Q,N A B F,P D E F,N I L Q,P K M O],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k L B J,k L I D,k L M J,k L O J,k D A E,k A D Q,k B L K,k D T S,k E A T,k K I Q,k A L O,k G F D,k A S I,k E G M,k J L F,k A D B,k F J B,k E I B,k F I K,k E I F,k A Q D,k D R R,k D R S,k A M F,k A B F,k D S R,k B I O,k K K K,k D R D,k J O L,k J O F,k A S Q,k B S L,k I S G,k I S I,k D J A,k F O K,k B T B,k D I G,k B S J,k L F J,k K F T,k E R E,k I G I,k I G L,k D I O,k G M M])
]
private def rsT14 : List (List Lit × List Cid) := [
  ([N I L Q,N O Q S,N A B F,P D E F,P B F L,P K M O],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I D,k L O J,k A D Q,k E G O,k B L K,k E A T,k E D Q,k B I G,k K I Q,k A S I,k J L F,k A D O,k E I B,k B A R,k B I Q,k E J I,k A S F,k B S O,k A B G,k B A Q,k B I O,k F F D,k F F L,k D Q J,k I Q K,k D R D,k K K K,k F R B,k L O L,k F G L,k B S T,k L F J,k E R F,k I G K,k I G L,k I R Q,k G M M,k B S J,k D I O,k I G I]), ([P I L Q,N A B F,P K M O,P D E F],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I A,k L M J,k L O J,k A D Q,k G M A,k B L K,k D T S,k E D Q,k B I G,k G F D,k F M S,k G F L,k J M Q,k J O D,k E G M,k J L F,k A D O,k B L J,k F I K,k B S K,k B S L,k F F G,k F F R,k L A S,k B S O,k A B G,k G G G,k J L D,k I Q K,k B R S,k E J B,k B S F,k F K K,k F Q E,k F M D,k A K S,k D G B,k D M G,k G M B,k K L L,k B T B,k E I K,k I S A,k B L S]),
  ([N A B F,P B F L,P D E F,P K M O],[k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k L M J,k L O O,k G M A,k B I G,k E G M,k L O M,k L A S,k F T S,k K L F,k B R S,k F M T,k F K L,k B S L,k A K O,k G G S,k D M J]), ([N E G I,N F L Q,P D E F,N B F G,P J M O,N G I O,N G I K],[k A A B,k A A K,k A A L,k A A Q,k L M J,k I S G,k A Q D,k D O K,k D T S,k E G M,k D S R,k F I K,k J O L,k A J F,k G T K,k G T L,k A J E,k D I O,k B S A,k J A D,k E J K]),
  ([N F G K,N B L Q,N G I O,P J M O,P B D G,N A B D,N I Q S,N B F G],[k A A L,k A A Q,k L B J,k D D L,k B L K,k D O K,k E I B,k G T L,k K G J,k B S A,k I G E,k I L T]), ([P E K O,P G J M,P A B F,N F I K,P I O Q,N F L Q,P A B L,P L Q S,N M O Q,N D G J,P D E F],[k A A K,k A A L,k A A Q,k A A T,k L I D,k L M J,k D E S,k J O F,k A S I,k E O A,k E G M,k E I F,k A S F,k F I M,k J A D,k F F D,k A G O,k E J K,k F F S,k F F T,k J A B,k D K G,k B R S,k J T K,k E J I,k E R F,k K B Q,k I G I,k L O S,k A F E,k J O L,k D M J,k K F Q,k G T O,k D D I,k E O F,k I R O]),
  ([N I L Q,P B F L,P D E F,P K M O],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I D,k L M J,k L O J,k L O Q,k B L K,k D T S,k E D Q,k B I G,k K I Q,k G F D,k A S I,k B M T,k E G M,k J L F,k A B K,k E O A,k E I B,k F I K,k E I F,k A S F,k E B L,k L A S,k F F D,k B I O,k D Q J,k I Q K,k K K K,k E O Q,k J O F,k L O R,k F G L,k D G E,k L O T,k D I O,k G T K,k G T M,k J O L,k E O F,k K F Q,k I R O,k D I G]), ([P B F L,P K M O,P D E F],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I A,k L O J,k L O Q,k L Q A,k D O K,k E G R,k K M T,k A S I,k J L F,k B F A,k F D A,k G F L,k J O D,k E J D,k A S F,k F F R,k E O S,k E O D,k D R J,k I S B,k G T M,k G T Q,k K Q J,k A J J,k D I K,k G G F,k K L L,k E I K,k J F A,k A J E,k B S A,k E J O,k G M E,k J D I,k D G B]),
  ([N E G I,P F G K,N F L O,N B F L,P G I L,N D K M,P K O Q,P K M R,N G I K],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k D E J,k A Q D,k D G D,k D O K,k D T S,k E G R,k A S I,k D S R,k I A I,k I A R,k A R L,k F D E,k A R K,k G M E,k I A L,k B S A,k B S D,k D I O,k I D R,k J B A,k J B B,k I Q B,k G I Q,k E I K,k K J I,k K L L,k G F L,k G G F,k K Q J]), ([P F G K,P K M O,P D E F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I A,k L M J,k L O J,k L Q B,k K I E,k D T S,k E D Q,k B I G,k G F D,k E G M,k J L D,k I A G,k I D Q,k B M F,k A R L,k I A T,k L A S,k I Q O,k I S B,k I M B,k B B K,k A R K,k I B J,k I A L,k A J I,k B T D,k D I K,k L Q D,k E S L,k D G E,k D G I,k I R S,k D M J,k K F Q,k A K O,k D D I,k K T E,k I S A,k K I Q,k E I F]),
  ([N I L Q,P K M O,P D E F],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I A,k L M J,k L O J,k L Q A,k L Q E,k D O K,k K I Q,k E G M,k I A G,k I B A,k I D Q,k I A R,k D O Q,k E I F,k I S B,k G T K,k A J L,k I S A,k D I K,k D I L,k D I O,k A J E,k K J I,k K K I,k B S A,k E J Q,k L F I,k J F R,k E J I]), ([P K M O,P D E F],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A S,k A A T,k L B J,k L I A,k L O J,k L Q B,k L Q E,k L Q F,k B L K,k D O K,k E G R,k D E J,k I A G,k I B A,k B F A,k F D A,k G F L,k B L J,k I A R,k I S B,k G T K,k K Q J,k A J J,k D I K,k G G F,k K L L,k E I K,k B L S,k I S A,k A J E,k B S A,k E J O,k G M E,k J D I,k D G B]),
  ([P M O R,P G M Q,P Q S T,P I L Q,P B D I,P I K R,P G I L,P A B F,N E G I],[k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A T,k L B J,k G K T,k D D B,k B L K,k A S I,k K Q I,k L O K,k E I B,k D S S,k A S T,k G I T,k E I S,k G F I,k D M T,k K J S,k I F T,k K A K,k E Q F]), ([N M O R,N E G L,P M O Q,N K M O],[k A A B,k A A E,k A A L,k A A Q,k A B A,k E G I,k E I O,k D O K,k D T S,k A L T,k I J F,k I R F,k K S I]),
  ([N G M Q,P E K O,P D E G,P G L Q,P K O Q,P F M Q],[k A A E,k A A G,k A A K,k B G F,k J B E,k E I S,k I B M,k F R F]), ([N B F L,P M O R,P F G M,P I L Q,P B D I,P G I L,N E G I,P K O Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k B F A,k D D B,k D G B,k D A R,k D T S,k E G R,k B I B,k A S I,k G F L,k J O R,k B E T,k A D R,k L O K,k G O B,k A R L,k I A Q,k K Q I,k F K K,k A R K,k D M R,k D S S,k I A L,k G F F,k D I O,k D K T,k L Q K,k G I T,k L Q I,k E I S,k K R E,k G I F])
]
private def rsT15 : List (List Lit × List Cid) := [
  ([N E G I,P I L Q,P G I L,P K O Q,N E F L,P M O Q,N K M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k I Q Q,k D D B,k D G B,k D T S,k A S I,k F D A,k F M S,k G F L,k J O R,k L O K,k F I K,k G M E,k L Q J,k A I R,k K Q I,k B R T,k D R E,k A S S,k L Q L,k A F R,k F R F,k E I S,k E O J,k G F I,k G M B,k D T I,k B T A,k F I G]), ([N F L M,N L Q T,N K M O,N E F L],[k A A L,k A A Q,k D R E,k D T S,k E G R,k I R F,k K Q M,k E G I]),
  ([P I L Q,P D E F],[k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L B J,k L I D,k L M J,k L Q G,k B L K,k D T S,k E D Q,k E G R,k B I B,k A S I,k G F M,k J O D,k J O R,k E G M,k B M Q,k E J E,k E I B,k F I K,k A S F,k F F R,k F G B,k E J G,k I Q O,k L Q M,k L Q O,k A I I,k I Q M,k I R L,k J D I,k A T O,k K T E,k F G I,k F G J,k D K T,k K A R,k K J S,k D L F,k K A K,k K D R,k G D S,k K A G,k K K L,k K M D,k K A T,k D L I,k E E S,k I S D,k K B B]), ([P I K R,P L M Q,N L M O,P D E F,N D G J,P I O Q,P E G I,P F L M,P M O R,N L Q T,N I L M],[k A A B,k A A K,k A A L,k A A Q,k L B J,k L I D,k L Q Q,k F S Q,k D L L,k B L K,k E G R,k F G L,k I Q O,k E I B,k K L R,k B S T,k K J S,k K K K,k B B T,k B Q L,k B D I,k K R E,k E S I,k F D S,k F Q L,k J D K,k D L I,k I A M,k B R S,k E J Q,k G O R,k J F T,k D I Q]),
  ([N B F L,N I K R,P I K O,N D G J,P D E F,P D G I,P E I L],[k A A K,k A A L,k L I D,k L M J,k I A J,k I A M,k E G M,k D G S,k B R S,k J D O,k E J O]), ([N E F M,N L Q T,P A D E,P F L M,N D G J,P D E F,N G I K,N L M O,P E G I,P M O R],[k A A L,k A A O,k A A Q,k A O D,k L I D,k L M J,k L Q Q,k E B K,k I R L,k B M T,k E G M,k D T O,k E B L,k K I I,k A M G,k B I O,k L Q R,k D K T,k D Q J,k L Q S,k F O M,k A F R,k E O J,k F R D,k G M F,k I S F,k D G S]),
  ([N L Q T,N E F L,N L M O,P E G I,P M O R,P D E F],[k A A B,k A A E,k A A K,k A A L,k A A Q,k A A T,k D R L,k D R E,k L I D,k L M J,k L Q Q,k E F E,k D T S,k E D Q,k E G R,k F G L,k B M T,k E G M,k I Q M,k F I K,k I Q O,k K L R,k E B K,k E B L,k A I I,k B S T,k B I O,k L Q T,k E J L,k E S A,k B R S,k B B O,k J O T,k K I I,k D L I,k F K J]), ([P I L M,P D G I,P D E F,N D G J,P E G I],[k A A K,k L I D,k F K J,k I R L,k B R S,k E J L]),
  ([P L M Q,P B F L,P I K O,P A D E,P M O R,P D E F,P F L M],[k A A L,k A A O,k A A Q,k L B J,k A B Q,k L M J,k L Q Q,k A F R,k B B Q,k E O J,k F Q L,k B L K,k E G R,k F A A,k E G M,k J L K,k F R D,k B B O,k E I B,k K R E,k A K D,k E S A,k F R B,k I S F,k K K K,k D G S,k D J I,k G M F,k F O M]), ([P B F L,N E F L,P L Q T,P E G I,P M O R,P D E F,P F L M],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k L I D,k L M J,k A F R,k A D Q,k D A R,k E D Q,k B I B,k A Q G,k F G L,k E G M,k A E K,k G O E,k I Q O,k I Q M,k A Q F,k B S T,k E B K,k L R D,k E I S,k K I I,k F L F,k E S O,k F M B,k I O Q,k B S F,k A I T,k A B F,k D I O,k E O R,k J A D]),
  ([P I L M,P F I Q,P F L Q,P L Q S,N G I O,P D E F,N D G J,P E G I],[k A A E,k A A G,k A A K,k A A L,k A A Q,k L I D,k L R B,k E G R,k G D M,k I R L,k D L I,k E I T,k A I B,k F G D,k F G E,k F J A,k K A A,k K D J,k D L J,k K M G,k J G Q]), ([N D G I,P F L M,P D E F,P E G I,P L M Q,N E F Q,N G I O,N I M O],[k A A G,k A A K,k A A L,k A A O,k A A Q,k L I D,k B T J,k D L I,k D L D,k G K G,k E G R,k F G L,k J D J,k A B R,k B K Q,k K K Q,k K M A,k B K O,k G K I,k K E F,k D L J,k K M G,k E S K,k J F K]),
  ([N Q S T,P D G I,P A B D,P G J O,P L M Q,N E F S,P F L M,P E I M,N O Q S,P M O R],[k A A K,k A A L,k A A O,k A A Q,k G K E,k E G R,k K R E,k F D S,k J F T,k G O R,k D I Q]), ([N E F L,N L M O,P M O R,P E G I,P D E F],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k L B J,k D R E,k L I D,k L M J,k L Q Q,k L R A,k D T T,k E F E,k B J J,k A D Q,k B L K,k D T S,k E D Q,k A Q G,k F G L,k B M T,k E G M,k L R E,k I Q M,k A D O,k E I B,k F I K,k I Q O,k A Q F,k I A L,k I A S,k E B K,k E B L,k A I I,k D G F,k A M G,k I A J,k D I O,k B S F,k B I O,k D I D,k J A B,k J A D,k B D L,k B D K,k E M A,k J D K,k J D O,k D G S,k K K K,k L R F,k K I I,k L R G,k I A M,k B R S,k E J Q,k E J R,k J F R,k L R I,k F E E,k J J J,k L F I,k G O R,k D I T]),
  ([N D E I,N G I M,N E I K,N F L M,N L M O,N B L Q,P B D G,N G I Q,N F L T,P Q R T,P Q S T,P K O Q,N E F M,N E F I],[k A A I,k A A L,k A A Q,k L B J,k A J A,k B B L,k B J J,k B L K,k D I O,k B B J,k D I D,k D L D,k E I B,k J A B,k J A I,k A I D,k K B Q,k K D A,k K G J,k E D J,k D G K,k I G G,k I S E,k G T I,k D M J]), ([N I Q S,N E I M,P F I M,N B L Q,N F L M,N L M O,P G O Q,P B D G,N D E G,N G I Q],[k A A L,k A A O,k A A Q,k A A S,k L B J,k A M M,k B B L,k K G K,k B L K,k A R D,k B B J,k D G O,k E I B,k D T F,k I G F,k J B K,k K G J,k J K T,k I G J,k D D D,k G T O,k I S E,k D M J])
]
private def rsT16 : List (List Lit × List Cid) := [
  ([P D G I,P G O Q,P K O Q,N E F I,N D E G,N F L T,P Q S T,N B L Q,N F L M,N L M O,P B D G,N B L M,N E I K,P Q R T,N E F M],[k A A I,k A A K,k A A Q,k I G E,k I D J,k B J J,k L R K,k D Q O,k I D F,k L R L,k K B Q,k B A M,k I T T,k K F E,k D G O,k B G D,k B G B]), ([P Q S T,N F L T,P E G I,N E I K,N F L M,N L M O,P B D G,P D E F,P A B L],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k L B J,k D R E,k L I D,k L M J,k L Q Q,k E B A,k B R K,k B J J,k A D Q,k B L K,k D T F,k A M A,k F G L,k J K F,k E G M,k F F L,k E I B,k J K T,k A S F,k K I I,k D R D,k F F D,k F J Q,k D Q J,k A J T,k K K K,k E R F,k A G E,k I G B,k I D D,k I D S,k D M O,k L R M,k A I E,k D L D,k A I T,k J D J,k D I O,k K K O,k J A I,k K D B]),
  ([N L M O,P E G I,P M O R,P D E F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k L M J,k L R J,k E B A,k B J J,k B L K,k D T S,k E D Q,k E G R,k A S I,k F G L,k E G M,k E J K,k F F O,k F F S,k F F T,k F F L,k B L J,k F I K,k A S F,k J K E,k J K O,k D R D,k D I I,k F F D,k E B K,k J M F,k J T K,k D Q O,k J K T,k L A S,k A M D,k I Q K,k B R S,k D M A,k B S T,k G O F,k L R O,k E I L,k K R E,k J A A,k E Q S,k J T G,k J T J,k K F D,k I D J,k D L I,k D L J,k K M G,k J S Q]), ([P G I M,P B D G,P F I Q,P Q R T,N G I O,P D E F,N B L M,N Q S T,P E G I,N F L M],[k A A G,k A A K,k A A L,k A A Q,k A A T,k I D J,k I R B,k E G R,k D L I,k F F S,k K M G,k J T J,k J S Q,k D L J]),
  ([P I M Q,N K M Q,P D E F,N F L M,P F I M,P M Q S],[k A A G,k A A K,k A A L,k A A Q,k J T G,k G J R,k D T S,k F F S,k E G J,k I R F]), ([N Q S T,P E G I,P D E F,P M O R],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L I D,k L M J,k L R Q,k B L K,k D T S,k E G R,k A S I,k B M T,k E G M,k F R S,k G E L,k G K E,k B L J,k F I K,k K Q R,k K R E,k A S F,k I R M,k D I I,k G D R,k F F D,k E B K,k E B L,k K L D,k K L I,k K L F,k L A S,k B I O,k D Q O,k B R G,k E I L,k D M A,k L R S,k B R E,k J A A,k K F D,k I R B,k E J K,k F F R,k B R S,k J O F,k L R R]),
  ([P A B D,P Q S T,P L Q S,P D E F],[k A A K,k A A L,k L M J,k E J K,k E J R,k E G M,k J J J,k L F I,k D I T,k D R K,k G O R,k F E E]), ([N E F L,N A L M,P Q S T,P L Q S,P D E F,N I M O,P E G I,N F L M],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k L I D,k L M J,k L S A,k I R B,k D T S,k E D Q,k I R E,k A Q G,k F G L,k E G M,k D L D,k A R L,k F I K,k I Q O,k D T F,k A Q F,k A R K,k A I I,k B S T,k A M G,k A M S,k B R S,k D Q O,k D R D,k I A M,k F R B,k D R K,k J A D,k J O M,k L F J,k D I O,k E R E,k G T M,k I G L,k G Q S,k G M M]),
  ([N I M Q,N G I M,N B F K,N A L M,P F I M,P B D G,N F I K,P K O Q,N E F M,P Q S T,N F L T,P A D E],[k A A Q,k E D K,k K F E,k K D B,k D M J,k J A I,k G T O,k D I O,k G Q S,k G M M]), ([N G I M,N E F Q,P K O Q,N D E G,P B D G,N F I K,P Q S T,N F L T,P F I M,N B L Q,N B F K,N A L M,N E F M,P A D E,N I M O],[k A A L,k A A Q,k L B J,k L S D,k D L D,k E D I,k B L K,k E G R,k B A M,k I G J,k I G E,k E I B,k K B S,k K B Q,k G T O,k K G J,k D M J,k D G K,k I S E]),
  ([P E G I,P M O R,P D E F],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L B J,k L I D,k L M J,k L R Q,k L R T,k A D Q,k B L K,k E A T,k E D Q,k E G R,k A S I,k F G L,k E G M,k F E L,k F R S,k G E L,k G K E,k K Q I,k A D O,k E I B,k B A R,k K Q R,k A S F,k I D D,k I R M,k L S A,k B A Q,k G D R,k F F D,k E B K,k F F L,k K L I,k L A S,k D R D,k D Q O,k L S B,k B R S,k A S J,k I D G,k A F A,k F F R,k F F T,k G I S,k F M L,k J O M,k D G M,k J E J,k D J I,k I Q K,k B S T,k G O F,k E R F,k I G B,k I G L,k L S E,k A Q I,k J D J,k A R B,k K K O,k G R B,k K D B,k D I O,k J A I]), ([P D E K,N F G K,P G I L,P A D E,N B F K],[k A A K,k A A T,k G M M,k G T K,k E O A]),
  ([N F L T,P A D E,P D E F,P Q S T,P L Q S,P G K O,P M Q S],[k A A L,k A A Q,k A A T,k A B Q,k L I D,k L M J,k K B R,k K D B,k E T O,k E G M,k J O L,k L F J,k A J R,k E R F,k D K G,k I G L,k L S G,k D I O,k J A D,k J A I,k E R Q,k G Q T,k J M F,k F E M]), ([P E K O,N E F L,P Q S T,P L Q S,P K O Q,P D E G],[k A A B,k A A K,k A A L,k A A Q,k A B A,k J A D,k D T S,k F R B,k I Q L,k I A I,k G I R,k J B B]),
  ([P A D E,P L Q S,P Q S T,P D E G,P D E F,P M Q S],[k A A B,k A A E,k A A L,k A A Q,k A A S,k L I D,k L L O,k D T S,k E A T,k B I B,k E G M,k A R L,k B A R,k B E F,k A R K,k B A Q,k E S M,k E R M,k D S R,k D R D,k L S I,k E R T,k L S J,k D I O,k G O I,k G Q B,k E R F,k F E E,k I G L,k J O L,k L S G]), ([P B F G,P M Q S,P Q S T,P K O Q,P I K O,P G I M,P G I L],[k A A T,k F M R,k I D M,k K I I,k F S A])
]
private def rsT17 : List (List Lit × List Cid) := [
  ([P D E K,P L Q S,P G K O,P Q S T,P K O Q,N B F G],[k A A B,k A A K,k A A L,k A A Q,k G T K,k D T S,k J O L,k A R L,k F R B,k A R K,k I A L]), ([N F I K,N I M Q,P Q S T,P G I M,N E I J,P D E G,P D E F],[k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k L B J,k L I D,k L L O,k L Q Q,k F G M,k B L K,k E A G,k B E I,k A S L,k A S I,k E G M,k A L M,k E I B,k F G S,k D Q J,k D S R,k K K K,k K K O,k G I R,k G J A,k L S K,k L S L,k L S M,k B T E,k J B B,k J B E,k F G T,k I D E,k K F I,k F S A]),
  ([N D E K,N B F G,P Q S T,P F M Q,P B D I,P K O Q,N E F L,N E G I,P M O R,N I L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k L B J,k I Q Q,k D G B,k B L K,k D I O,k B I B,k E I B,k L S J,k K K K,k K Q I,k D R S,k D R E,k G F F,k D M R,k A I S,k I A Q,k I B S,k B T A,k F R F,k G M B,k E I S,k E O J]), ([P F G K,P Q S T,P M O R,P D E F],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k L B J,k L I D,k L M J,k L Q Q,k L S F,k B L K,k D T S,k B I B,k E G M,k A O T,k D G B,k E I B,k A R L,k F I K,k B E F,k A O S,k A R K,k F G R,k A I R,k D S R,k F D E,k F O G,k J O L,k J Q B,k G M E,k F F R,k B R T,k L S Q,k I A L,k L S M,k K K K,k K Q I,k D R S,k D R E,k G F F,k A F R,k D T F,k F R F,k F I D,k E I S,k B T A,k E O J,k G M B]),
  ([P Q S T,P M O R,P D E F],[k A A A,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k L B J,k L I D,k L M J,k L Q Q,k L S F,k L S R,k A D Q,k B L K,k E G M,k A L M,k D G B,k A S A,k B T S,k I Q J,k F J B,k E I B,k D Q J,k I I S,k K K K,k B Q L,k L S A,k B Q K,k B R T,k G F O,k K L I,k D S E,k L S O,k F O B,k J O E,k J O S,k G T K,k F B E,k L S Q]), ([P F G K,P D E K,P M Q S,P L Q S,P B D F,N Q S T,P G K M,P K O Q,P G K O],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k G G R,k G G S,k J O L,k J Q B,k B L K,k D T S,k E I L,k F K E,k B L J,k A R L,k F I K,k A R K,k D I I,k I A L,k J B R,k I B O,k I K J,k F R F,k F Q L,k E I S]),
  ([P D E K,N Q S T,N E G I,P K O Q,P G I L,N E F I,P M Q S,P L Q S,P B D F,P G K M],[k A A B,k A A D,k A A K,k A A L,k A A Q,k A A T,k D G B,k B L K,k D T S,k E G R,k F G S,k B L J,k F I K,k D S R,k D I I,k L S T,k A S A,k G T K,k D Q G,k D Q I,k F M T,k B I O,k K L F,k F O D,k E I L,k D S J,k J A T,k K M G,k F O E]), ([P B F G,N E G I,P K O Q,N Q S T,N K Q R,P G I Q],[k A A L,k A A Q,k A A S,k A A T,k E G R,k F M Q,k F O E,k B E L,k K M G,k B I O,k D S J,k F O D]),
  ([N E G L,P I K O,P I K Q,P A B F,P D E F,P M O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k L I D,k L M J,k L Q G,k L Q Q,k L S F,k L S S,k I Q R,k B I D,k A D Q,k D O K,k D T S,k E G R,k A L T,k A S I,k E G M,k A L M,k D D B,k D G B,k E G D,k B E F,k F I K,k K R E,k A S F,k A D R,k A Q O,k A I R,k D S L,k L T A,k D I O,k J A D,k J B B,k E O Q,k F D F,k F L D,k G I Q,k J T R,k A F L,k I A M,k G M E,k D O F,k K J J,k F G D,k B R T,k D E A,k D L D,k J A I,k A S J,k G F T,k E Q B,k L Q K,k B I I,k I B T,k G I T,k K I I,k E G J,k G I F,k I K O]), ([N F G K,P M O R,P D E F],[k A A B,k A A D,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k L I D,k L M J,k L Q Q,k L S F,k L S S,k A D Q,k B L K,k D T S,k E A F,k E A T,k E G R,k A S A,k A S D,k D O T,k B M T,k E G M,k A L M,k D G B,k E G D,k B L J,k F I K,k A S Q,k K R E,k E A G,k D R R,k D I I,k L T A,k D I O,k J B A,k L T B,k B S K,k L T D,k F G T,k F I B,k I A I,k K F I,k K G T,k K I A,k A B K,k E O Q,k E I L,k D D M,k E Q S,k J A D,k I D E,k F F S,k J B D,k J T A]),
  ([P A B F,P I K O,P D E F,P M O R],[k A A D,k A A I,k A A K,k A A L,k A A Q,k L I D,k L M J,k L Q Q,k L S F,k L S S,k L T E,k B I D,k E G M,k D G B,k E G D,k B E F,k B I Q,k F G R,k L T D,k D S R,k I A I,k J O L,k E O Q]), ([P I K O,P M O R,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k L I D,k L M J,k L Q G,k L Q Q,k L S F,k L S S,k L T E,k L T F,k B G K,k B I D,k A D Q,k B L K,k D A R,k D T S,k E G R,k E G M,k A L M,k A O T,k D G B,k E G D,k B E F,k B L J,k G O B,k F I K,k K R E,k A O S,k F G R,k D I I,k D S L,k D S R,k L T A,k F D E,k F O G,k G G S,k J O L,k D I O,k A B I,k G M B,k E I L,k F K E,k F R A,k J B J,k B S Q,k B T A,k K J J,k F I F,k D S E,k K I G,k F R I,k F Q L,k J B L,k I K I]),
  ([P M O R,P D E F],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A A T,k L I D,k L M J,k L Q Q,k L S F,k L S S,k L T E,k L T G,k D T S,k B I B,k E G M,k A O T,k D G B,k E G D,k D M R,k D R Q,k D T F,k F I K,k B E F,k A O S,k F B S,k F M O,k F I D,k F G R,k A I R,k G M E,k B T A,k D S R,k B R T,k G M B,k J O L,k I A Q,k E O Q]), ([P G I K,P D E F],[k A A D,k A A E,k A A K,k A A S,k A A T,k L M J,k L Q G,k L T I,k B I B,k J K E,k E J E,k E G I,k E I O,k F F O,k K S I,k I Q M,k D G B]),
  ([P F L Q,P L Q S,N D E G,P D E F],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k B D J,k F S S,k L I D,k L M J,k L Q G,k L T I,k L T J,k D G B,k D O K,k D T S,k E D Q,k B D I,k B M T,k E G M,k E J E,k B Q O,k E G I,k E I O,k E B K,k A Q G,k I Q O,k F G I,k E B L,k E I S,k I R F,k L A S,k A Q F,k B S T,k J E A,k B I O,k F D O,k F Q I,k I K F,k J D K,k G Q A,k G O R,k I K B,k B R S,k J D R,k I A M,k L R G]), ([N F L Q,N D E G,P D E F],[k A A E,k A A K,k A A L,k A A Q,k A A T,k L B J,k L I D,k L M J,k L Q G,k L T I,k L T J,k D T S,k E D Q,k A S I,k B M T,k E G M,k B M Q,k E J E,k E G I,k E I O,k E B K,k A S F,k E B L,k E J G,k J O Q,k J O M,k L A S,k F F D,k B I O,k I R F,k I Q K,k I R A,k J O F,k E J K,k F F S,k B S T,k J O O,k B R S,k J T I,k G O F,k E D I,k B K M,k E Q O,k D L I,k I D J])
]
private def rsT18 : List (List Lit × List Cid) := [
  ([N D E G,P D E F],[k A A E,k A A K,k A A L,k A A Q,k L B J,k L M J,k L Q G,k L Q Q,k L T I,k L T J,k L T L,k B L K,k D T S,k E G M,k E J E,k E G I,k E I O,k E B K,k F F R,k L T K,k E I B,k L A S,k I R F,k D T M,k K K K,k F Q I,k D K T,k L Q S]), ([P D E F],[k A A E,k A A K,k A A L,k A A Q,k A A T,k L B J,k L I D,k L M J,k L Q G,k L T I,k L T J,k L T M,k D T S,k B M T,k E G M,k B M Q,k E J E,k E G I,k E I O,k F G L,k E B L,k E J G,k K S I,k I R G,k B I O,k I R F,k G G B,k F F R,k B K M,k J O F,k D S J]),
  ([P I L Q,N F L Q],[k A A B,k A A L,k A A Q,k A B A,k L T O,k B A E,k E D Q,k D F A,k B A G,k J J S]), ([P D G J,P L Q S,N M O Q,P K O Q,P I K O,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k B I Q,k G L J,k K I M,k D O K,k E A T,k E D Q,k B G J,k A G G,k B S S,k D F A,k D F D,k B I O,k E I F,k I J E,k I I M,k I J K,k A G F,k J J S,k E T F,k E T I,k A M J,k I T O,k J E G,k I I Q,k D K G,k J Q R,k J Q S,k E J S,k E S Q,k E S R,k E S S,k G O G,k E E E,k E F B,k B R O,k K L F,k K K S,k F J M,k E J I,k D J R,k E R F,k K M Q,k I T G,k I G D,k D F O,k J R R]),
  ([P I L S,P B E I,P E F I],[k A A B,k A A L,k A A Q,k A B A,k L T O,k D O K,k E D Q,k D F A,k I J E,k J J S,k A M J,k F L K,k E M F,k B S E]), ([N D G J,P D G K,P K O Q,P E F I,P I K O,N G J M,N I L Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k L T O,k A L A,k A L B,k A L E,k B T K,k D B I,k D L Q,k D L S,k B G J,k D O R,k D F D,k I J G,k B L B,k K J A,k K J G,k F D D,k J J S,k B F G,k A B T,k G O J,k G O Q,k E R E,k F B L,k F B M,k I T O,k G T I,k L T S,k K K S,k D M M,k J Q S,k E T S,k J E G,k A G Q,k G T E,k D I O,k E L R,k I G I,k G M L]),
  ([P K O Q,P K M O,N F L Q,P I K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k L T Q,k B I Q,k J O M,k G L J,k K I M,k B L K,k E A T,k E D Q,k K M T,k B G J,k A G G,k B S S,k D F A,k D F B,k D F S,k K I Q,k B I O,k D F G,k B D B,k E I B,k E J D,k A G F,k J J S,k J O L,k E I F,k A M J,k D M J,k J L B,k L T T,k I I M,k I J K,k L T R,k E T F,k B Q J,k K K I,k K K K,k I T K,k I T O,k J R E,k K J G,k D G S,k E E E,k E J S,k E S S,k J R L,k B R O,k D F O,k F J M,k I T G,k D J R]), ([P D F I,P A B L,P E F K,N L O Q,P B D F,P D E L,P O S T,N K Q R,P F J R,P J R S,P I K O,P I R S],[k A A I,k A B A,k L T O,k F J L,k E A M,k B S S,k A T E,k F J J,k K K B,k K M O,k E R D,k E T G,k J R O,k J D D,k I E J,k D K I]),
  ([P F I K,P O S T,P M Q R,N F L M,P I K Q,P K M O],[k A A G,k A A S,k L T O,k J M E,k J L F,k D F R,k K Q G,k G B T]), ([P I K Q,P I R S,P B D F,P F J R,P J R S,N L O Q,P D G J,N F L M,P K M O,N J K Q,N I L S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A B A,k L T O,k B G M,k K L G,k K I F,k E D Q,k B I G,k K I L,k K L B,k D F A,k K L A,k E G T,k I I M,k I J K,k B I F,k E G J,k K L J,k K R D,k M A D,k I I T,k F J K,k M A B,k J L L,k G O K,k D A M]),
  ([N I K Q,P F J R,P B D F,P J R S,N M O S,P M Q R,P F J Q,N K M R,P E G J,N L O Q,P E F K,P K M O,P D E L,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A Q,k A A S,k A B A,k L T O,k B M S,k E B L,k D T J,k K I E,k E B K,k B S S,k K O L,k E T G,k I T K,k I T O,k J D E,k D K D,k J Q O,k D G R,k E E B,k E S R,k G O G,k K R D,k E R D,k K M O,k I E J,k J R O]), ([N I R S,P J R S],[k A A D,k L B J,k B G T,k E D M,k K G A,k B E D]),
  ([P F J R,P J R S,P B D F,N L O Q,P K M O,P D G J,N F L M,N J K Q,N I L S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k L T O,k M A G,k F J O,k K I E,k K I F,k E D Q,k B G J,k K I L,k K L B,k G F D,k B S S,k M A E,k A G L,k I I M,k I J K,k K I K,k E G J,k E G K,k E B L,k A I I,k D J Q,k B R A,k K O L,k K L E,k E T G,k M A F,k B A S,k D F M,k K O E,k I T J]), ([N E L O,P E F J,N D F J,N M O S,N L O Q],[k A A A,k A A G,k A A I,k A A S,k J D B,k B G J,k D K A,k K I K,k K O E,k D J Q,k I T J]),
  ([P E F J,P M Q R,N D F J,N E L M,P D E L,N M O S,N L O Q],[k A A B,k A A G,k A A K,k A A L,k M A J,k B K T,k F I T,k K O D,k K Q G,k D K A,k J B S]), ([N L O Q,N I L S,P K M O,P B D F,P D G J,N J K Q,N F L M,N E L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k K I F,k D T S,k E A T,k E D Q,k K I L,k K L B,k B S S,k D F A,k F I K,k F J M,k I I M,k I J K,k E G J,k E G K,k A I I,k M A K,k B R A,k D F O,k K L E,k M A I,k B M D,k E E E,k B M E,k J Q M,k B F M,k I T K,k J B T,k E T G,k K Q G])
]
private def rsT19 : List (List Lit × List Cid) := [
  ([N E F J,N M O S,N I O Q,N E I O,P I K O,N I L T,N B L O,P B D F,N F K M,N I L S,N F I O],[k A A G,k A A S,k A B A,k L B J,k L T O,k B A O,k D F A,k D F L,k D F M,k D F O,k J L O,k J L Q,k A T D,k K L A,k B F M,k B M A,k E E B,k E E E,k E I K,k J S A,k K L E,k I E K,k B B D,k D K E,k B B B,k I E J,k D G A,k J R O,k J B Q,k K M O,k D K O,k K R D]), ([N I L S,P B D F,P D G J,P K M O,N F L Q,N F L M,N E L M],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A A S,k A B A,k L T O,k E A T,k E D Q,k B G J,k B I G,k K L B,k B S S,k D F A,k F J M,k I I M,k I J K,k M A A,k J J S,k J O G,k E G M,k M A L,k K L K,k B D B,k E T F,k F E O,k F S B,k J L F,k I T K,k I T O,k I I T,k I I Q,k F J J,k I E I,k G R R,k M A M,k J B O,k D K A,k K L A,k K O E,k B G Q,k I T G,k D J Q]),
  ([P I L S,P D G J,P K M O],[k A A B,k A A I,k A A L,k A A Q,k A A S,k A B A,k L T O,k B K E,k D O K,k E D Q,k B S S,k D F A,k I J E,k I J K,k J J S,k E T G,k A M J,k I T O,k E S Q,k I I Q]), ([P D G J,P K M O,N F L Q,N F L M,P L M O],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k M A Q,k E D Q,k A G G,k B S S,k D F A,k D F R,k I J K,k A G F,k J J S,k E T A,k A M J,k M A O,k B R O,k E J S,k E K D,k I I Q,k I T O]),
  ([N E L O,P G J Q,N J K M,P I M O,P O Q R,P K M O,N K M R,N J K Q,N B D F,N I L S,P F K M],[k A A B,k A A G,k A A I,k A A K,k A A S,k A B A,k L B J,k L T O,k B L F,k D O I,k E A R,k I T K,k J K J,k I T O,k D F A,k D F B,k E I B,k I J E,k A G S,k I I K,k A M J,k A G R,k B R Q,k A E J,k E J S,k D B T,k D G S,k I L D,k I L J,k K K E,k A O G,k A E A,k E K F,k J L D,k J L F,k J M I,k E L M,k J G I,k D B A,k F E O,k I M E,k G R I,k J L L,k I M R,k K L J,k E E M]), ([N B D F,N I L S,P K M O,N F L M,N F L Q,N D G J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k A B A,k L B J,k L T O,k D B D,k K I F,k D L L,k B I G,k K L B,k A G G,k D F A,k D F R,k B I F,k M A A,k A G F,k J O G,k E G M,k A E D,k B R O,k D B I,k D B K,k D B L,k J O I,k G G M,k J M D,k B M A,k E I K,k K L E,k J Q M,k M A S,k A O F,k E K D,k G E Q,k G D I,k D E Q,k J M I,k K I L,k D B F,k F T G,k E G J,k A K I,k G E M,k K J E,k K Q G,k I K E,k J L L,k E L M,k F A E,k F T I,k I K D,k A E O,k K R D,k B T F,k D B M,k E G T,k G J I]),
  ([P G J Q,N D E L,P K M O,N I L S,N J K Q,P E L O,N D G J,N L O Q,N F L M],[k A A A,k A A G,k A A I,k A A O,k A A S,k A A T,k A B A,k L T O,k E B S,k K I F,k K I L,k K L B,k G F D,k D F A,k D F R,k E G J,k J M D,k J M I,k K L J,k G E M,k K Q G,k G B S,k J L L,k I K E,k F B D,k F L S,k G B T,k B S E,k K R D,k E M O,k E G T,k I B G,k K J D,k D B M,k D D Q,k D K S,k G A D,k I A B,k G M G,k B R S]), ([N G J Q,P E L O,P G I L,P G J M,N I L S,N M O S,N D G J],[k A A B,k A A D,k A A G,k A A L,k A A Q,k A B A,k L T O,k D B K,k D M B,k B K T,k D O K,k D O S,k K L A,k K O E,k K O D,k I J E,k D K Q,k J L B,k I A B,k F L S,k E M O,k B S E]),
  ([P E L O,P B D F,P K M O,N I L S,N J K Q,N D G J,N F L M,P O Q R],[k A A A,k A A G,k A A I,k A A S,k A B A,k L T O,k G E Q,k K I F,k B G J,k K L B,k B S S,k D F A,k E B S,k K I L,k K I K,k E G J,k D L R,k M B B,k J M D,k M B A,k K Q G,k E T G]), ([P F L O,N E L O],[k A A B,k A A L,k A A Q,k L T O,k A O G,k D O K,k A O I,k I J E]),
  ([N K M R,P K M Q,N F O Q,P B D F,N A L O,N A E F,N D G J,N E L O,P K M O,N B E I,N D F K],[k A A S,k A B A,k D A D,k M B E,k D K E,k I T O,k B T S,k I T K,k B S I,k J L D,k G R K,k D M G,k G T E,k B R S,k G M Q,k G R J,k D B T,k I O E]), ([P G J Q,N I L S,N D G J,P B D F,N E L O,P K M O,N J K M,N F I M,N K O Q],[k A A G,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k M B E,k D O J,k E G M,k B L K,k I T O,k D F A,k D F B,k D F I,k K L K,k B L J,k J L L,k J M A,k J M I,k J L D,k J L O,k K L J,k F E O,k F S B,k A M Q,k E E M,k G S A,k I E J,k I E O,k A M O,k G D I,k B S E,k G R L,k G T J,k M B F,k K L E,k E I K,k B L S,k J L B,k A L E,k D B I,k A L D,k G M D,k B S A]),
  ([N I L S,N D G J,P K M O,N F L M,N F L Q],[k A A A,k A A G,k A A I,k A A L,k A A S,k A B A,k L T O,k M A T,k K I F,k D L L,k B G J,k B I G,k K L B,k A G G,k D F A,k B I F,k M A A,k J O G,k E G M,k M B D,k M B E,k J L F,k D F G,k I T I,k M B G,k D G G,k D M B,k K L A,k K O E,k B G Q,k I T L,k D L R]), ([N G J Q,N B D J,N A E F,N D G J],[k A B A,k A L G,k D B K,k A L F,k G M D,k B S B]),
  ([P B D G,N Q R T,N G K Q,N G K M,N B E I,N E I K,N A E F],[k A A G,k A A L,k A A Q,k A A S,k A B A,k G T I,k D O K,k G M D,k D M F,k G T J,k G L I,k B S A,k E I I,k I O G]), ([N E L O,P K M O,N F L Q,N D G J,P O Q R,P O Q T,P I L S],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k M B E,k D L L,k B O A,k D O K,k I T O,k A G G,k D F A,k D F B,k J L F,k B L I,k J J S,k J L D,k D F G,k D G I,k F A M,k G A Q,k J G F,k L T S,k D D F,k G T J,k M B J,k J M A,k J M I,k B Q A,k K Q T,k B Q G,k E G T,k B J B,k G E D,k G A T,k M B K,k B R S,k D B I,k E K F,k J L B,k J M R,k I L F,k I L J,k E I G,k E I I,k G L I,k D B S,k D K D,k G M Q,k G B D])
]
private def rsT20 : List (List Lit × List Cid) := [
  ([N B D G,P K M O,N J K Q,P I L S,N L O Q,N F L M,N D G J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A O,k A A S,k A B A,k L T O,k B R S,k D B K,k D B G,k D O D,k D T J,k E B S,k K I F,k K I L,k D F A,k D F R,k E L I,k A R J,k F T K,k E G J,k J M D,k J M I,k A R I,k G E M,k K Q S,k G B S,k E K F,k E G T,k I K E,k K J D,k D B M]), ([P K M O,P L M O,N F L Q,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k L T O,k M A R,k K I F,k E D Q,k B I G,k G F D,k A G G,k D F A,k D F B,k D F R,k M B I,k M A A,k D G B,k J J S,k J O G,k B K D,k E G M,k E G Q,k A M J,k M B L,k A R G,k G E Q,k G E K,k E B S,k K I L,k M B M,k E G J,k F K L,k A K S,k D K S,k D L G,k D M F,k G E B,k G G Q,k J L D,k K R D,k G B S,k E G T,k K J D]),
  ([P B D G,P K O Q,P L Q S,P E F I,N B L M,N O Q S,N I M O,N K M O,N F L Q],[k A A B,k A A L,k A A Q,k A B A,k L T O,k B L K,k E D Q,k A G G,k D F A,k D F B,k B L J,k B F I,k F K R,k A G F,k J O L,k B F G,k D M A,k A E D,k D M J,k J K L,k J K M,k J O J,k I A D,k I D L,k I D I,k E I L,k G T E,k D K G,k F M L,k J E G]), ([P B D K,P F K O,P K O Q,P L Q R,N A E F,P A B D],[k A A B,k A A G,k A A L,k A A Q,k G M Q,k D O K,k J E G,k A L L,k F B M,k A L K,k G O O]),
  ([P E L Q,P A B D,N F I K,P D F L,P F I M,N E L M,P L Q R],[k A A A,k A A G,k A T B,k F B M,k F S T,k G O L,k I K D,k D A T]), ([N D G J,P K O Q,N F I K,N E L M,N F L Q,N A L M,N O Q S,N I M O,N B D G],[k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k B R S,k D B J,k D B L,k B L K,k D F A,k D F G,k G Q R,k E I B,k J K L,k J O J,k J Q I,k J Q R,k J R E,k G R D,k E I L,k M B R,k D D A,k I M M,k I M T,k M B S,k I M J,k J E E,k E K G,k K K O,k J J K]),
  ([P L M O,N F L M,N F L Q],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k L B J,k L T O,k M B O,k B L K,k D T S,k E A T,k E D Q,k E G R,k J K E,k A G G,k B S S,k D F A,k D F R,k B L J,k F I K,k E B K,k A G F,k J J S,k J K G,k A M J,k E G G,k E G I,k G L O,k F E L,k F R S,k G E L,k K Q I,k K Q R,k B M T,k E G M,k E B L,k J O M,k D F G,k G A Q,k K L F,k K L I,k M B Q,k M B T,k A I I,k I I M,k I J K,k E T I,k J E G,k J E J,k D K G,k J Q R,k I I Q,k E E E,k E J S,k E S R,k G O G,k G R A,k B R O,k I S Q,k F J M,k I D I,k E D T,k D J T,k I S O,k J L T,k D F O,k K L D,k K R E,k E R F,k K M Q,k I G D,k J R R]), ([P Q S T,P D F K,P B D F,P J R S,P F J R,P L Q S,P A B L,P I K Q,N I L T],[k E R F,k K M Q,k I G D,k J R R]),
  ([P K O Q,N E L Q,N I L S,P M O R,N I L T,N F L Q,P B D F,N G J O,P I K O,N I L M],[k A A A,k A A B,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k B I Q,k K L F,k K I I,k B G K,k E A T,k E D Q,k E G R,k D F E,k A R O,k B B Q,k K K T,k F J M,k M D A,k B F L,k D A L,k D M A,k D J T,k E E E,k G O K,k I I M,k I S S,k I S T,k D F O,k D K G,k J R T,k M D B,k E F D,k K R E,k E Q S,k K L D,k I D I,k J L S]), ([P I K Q,P J Q S,P B D F,N I L T,P A B L,N L M O,P E F K,P O Q R,P D E L,N J K Q,N I L S,N I L M,P K Q S],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k B G M,k E F K,k K J R,k K L G,k B O A,k E A T,k K L A,k F I R,k E G T,k F J M,k I S T,k K R J,k D K A,k D K F,k E R A,k K M L,k I D I,k J R K]),
  ([N Q S T,P O Q R,N I L T,P A B L,P B D F,N G J Q,N L M O,P E F K,P D E L,N G I K,N J K Q,N I L S,N I L M],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k A B A,k L T O,k E E D,k E I A,k E F K,k B O A,k E A T,k E B K,k K O A,k A G G,k B S S,k M D E,k F J M,k D G G,k E B L,k D J S,k K O K,k E T D,k I S S,k I S T,k I T A,k D F M,k D K F,k J R A,k J R M,k E E B,k K M O,k K R J,k E E A,k E R A,k K M L,k I D I,k J R J]), ([N E L M,N K O S,P J R S,N L M O,P F J O,P E F K],[k L T O,k I S S,k I S T,k D F O,k J R O]),
  ([N K O Q,P B D F,N L M O,N F L M,N J K Q],[k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k L B J,k L T O,k E B B,k E B E,k B L G,k E A S,k E D O,k E G M,k E G Q,k B L K,k J K E,k B S S,k D F A,k F J M,k F E S,k B Q Q,k B L J,k E B J,k J J S,k J K G,k J K Q,k D J S,k J K T,k K T R,k B F K,k B F L,k D A K,k D L T,k E E E,k G O K,k I I M,k I I T,k I J K,k F J I,k F J J,k G S K,k M D F,k B R B,k B R F,k K M L,k K M O,k K O B,k M D G,k D K A,k E T D,k J R S,k K Q F,k D F O,k J D B]), ([P B D F,N F L M,N F L Q],[k A A B,k A A L,k A A Q,k A A S,k A A T,k A B A,k L B J,k L T O,k L T Q,k M D A,k B L K,k E A T,k E D Q,k J K E,k B S S,k D F A,k E B D,k B L J,k F J M,k E B K,k J J S,k J K Q,k J O G,k D J T,k J K T,k K T R,k B F L,k D M A,k M D I,k E E E,k I I M,k I I T,k I J K,k K I I,k F J I,k F J J,k E T B,k M D D,k M D G,k E T I,k K K J]),
  ([N F L M,N F L Q],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k L T O,k M D A,k M D J,k B L K,k E D Q,k J K E,k A G G,k D F A,k D F R,k B L J,k E B K,k A G F,k J J S,k J K Q,k B R O,k A M J,k D M A,k E J S,k I J K,k I I Q,k E K B,k I T B]), ([P O Q R,N B D I,P I K Q,P A B D,P O S T,P I L M,P D G I,P G J Q,N L M S,P M O Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k F E S,k K Q F,k B L K,k D O K,k D F A,k G S E,k E B S,k E I B,k I J E,k J M I,k I K T,k G B T,k E K K,k K K E,k J I A,k D B O,k I M Q])
]
private def rsT21 : List (List Lit × List Cid) := [
  ([P I L M,P O S T,P E F K,N F L Q,N B D F,N L M S,P M O Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A B A,k L T O,k M D K,k D B E,k E F I,k K O K,k E D Q,k A G G,k D F A,k I J R,k A G F,k J J S,k A O A,k A E D,k B R O,k A K B,k D B G,k E K B,k E L F,k I J J,k I J K,k E B K,k E B L,k D B K,k D B L,k M D L,k J Q R,k E G M,k J E M,k J O M,k E K J,k D B A,k I K R]), ([P O S T,P E F K,P M O Q,N B D F,N F L Q,P M O T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k D B E,k M D K,k B Q T,k B L K,k E D Q,k B I B,k A G G,k D F A,k B B Q,k I J R,k F T F,k E I B,k A G F,k A O A,k K O K,k M D M,k A E D,k B R O,k K J S,k D B G,k E K B,k I J J,k I J K,k E B K,k E B L,k D B K,k D B L,k K I I,k J Q I,k J R E,k E G M,k I J I,k G E T,k K Q F,k A E G,k J M I,k D B O,k I L L,k I M I,k E K K,k J G T]),
  ([P O Q R,P E F K,N J K Q,P F L M,P M O Q,N B D F,N D E M,P D F L],[k A A B,k A A G,k A A L,k A A Q,k A B A,k L T O,k A K G,k G E T,k B O A,k E D Q,k A G G,k D F A,k A K F,k I L L,k A G F,k A J K,k A E D,k I J K,k D B K,k J M A,k J M I,k I L K,k K Q F,k D B B,k F T F,k G B F,k K R J,k E G T]), ([P E F K,P M O Q,N F L Q,N B D F,P M O T],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k M D K,k D B E,k M D O,k E D Q,k B I B,k A G G,k D F A,k B B Q,k I J R,k E G S,k A G F,k J J S,k J O G,k A O A,k A E D,k B R O,k D B G,k E K B,k I J J,k I J K,k E B K,k D B L,k J Q R,k J G J,k E K K,k M D Q,k E G M,k J O M,k K I I,k D B A,k I K R]),
  ([P K O Q,P D K O,N B D F,N F L Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k D B E,k M D K,k E D Q,k B I B,k A G G,k D F A,k B B Q,k I J R,k A G F,k J J S,k A O A,k A E D,k B R O,k D B G,k E K B,k I J J,k I J K,k I M J,k E B K,k D B L,k J O M,k K I I,k J R E,k D B A,k J G T,k I K R,k E K K]), ([N E M S,P I L M,P A B D,P O Q R,N B D I,P D G I,P G J Q,P M O Q,P F L M],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k G K O,k A D T,k D O K,k B I B,k D F A,k D F T,k D D G,k I J E,k A O A,k J G S,k E K B,k K O K,k K Q F,k I J J,k J M I,k E B L,k J G L,k M D L,k E G B]),
  ([P I L M,P M O Q,P O Q R,N J K Q,P F L M,N B D F,P D I L],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k G E T,k B O A,k D E S,k E D Q,k B I B,k A G G,k D F A,k I J T,k G T S,k A G F,k J J S,k A O A,k A E D,k B R O,k D B G,k E K B,k E L F,k I J J,k I J K,k E B J,k D B K,k M D T,k E K K,k I K R,k I K T,k I L M,k D B A,k E B S,k D B M,k K Q F,k G J I,k F T F,k E G T,k K R J]), ([N D E M,P M O Q,N J K Q,P O Q R,N L M R,P F L M,N B D F,P D F L],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A Q,k A B A,k L T O,k K Q E,k A K G,k M D Q,k K O I,k G E T,k E A T,k E D Q,k A G G,k D F A,k A K F,k I L L,k I I K,k I I M,k A G F,k J J S,k A J K,k B R Q,k A E D,k A K B,k D B G,k D B K,k M E A,k I I L,k J M I,k D E M,k K I S,k E B J,k G E Q,k K Q F,k J L O,k I L M,k E L L,k F A B,k F T F,k I L E,k A E O,k K R J,k B T F,k D B M,k E G T,k G J I]),
  ([N L M O,N B D F,N F L Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A B A,k L B J,k L T O,k D B E,k M D K,k E I M,k E I Q,k E I R,k A D M,k B L K,k E D Q,k A G G,k D F A,k D F S,k I J R,k B Q R,k M D R,k E I B,k A G F,k J J S,k J O G,k A O A,k F T E,k A E T,k I I M,k A E D,k B R O,k A K B,k A E S,k D B G,k D B L,k E K B,k A E I,k I I L,k J R E,k D D A,k M D S,k E G M,k M E A,k M E B,k E K K,k J G K,k J G T,k K J S,k K O K,k J Q I,k E B L,k A F J,k I M I,k A E F,k D B O]), ([N B D F,N F L Q],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k D B E,k M D K,k M E D,k B L K,k B I B,k A G G,k B S S,k D F S,k A K G,k B B Q,k I J R,k B J K,k E T T,k I M A,k E I B,k A G F,k I T R,k A K F,k E I S,k A O A,k D E O,k A D A,k B R O,k E T A,k B T I,k E K I,k E K M,k E L K,k I J J,k J I B,k J I E,k A E O,k K J S,k K O K,k D B O,k E B L,k I M L]),
  ([P I K Q,P A B D,N L M S,N I L M,N F L Q],[k A A G,k A A L,k A A Q,k A A T,k L B J,k L T O,k D O B,k E A L,k M D K,k M E E,k B L K,k J O B,k D F S,k B B Q,k E K R,k E K S,k E I B,k E B K,k D K M,k I M S,k K J S,k K I I,k D B O,k D J I,k E G M,k G O M,k K Q F,k F B M,k D K L,k J E B,k G M G,k F A R,k G S M,k E F K,k F E S]), ([P A B D,N L M S,N F L Q,N I L M],[k A A D,k A A E,k A A G,k A A L,k A A Q,k A B A,k L T O,k M D K,k M E E,k M E F,k E E I,k E F I,k K O K,k D F B,k D F S,k E K S,k E B L,k I J M,k D B G,k E L E,k G M D,k D M J,k F A R,k J O L,k E F K,k E G M,k F E S,k K Q F,k G S M,k D K L]),
  ([N D F L,N A M O,P D I K,N B M O,N L O Q,N A B D],[k A A A,k A A B,k A A E,k A A S,k A B A,k L T O,k D K L,k A L I,k I J Q,k B I B,k M B E,k I J E,k B R T,k I F K,k I A E,k B S E,k G S G]), ([N F L O,N L O Q,N L M S,N D F I,N I L M],[k A A D,k A A E,k A A G,k A A L,k A A Q,k A B A,k L B J,k L T O,k K O K,k B L K,k D F A,k B L M,k J M I,k E B G,k B F M,k J M J,k E E E,k D J E,k K J O]),
  ([P D E L,P O Q R,P E L O,P E L M],[k A A E,k A A G,k A A K,k F I O,k I F F,k E I M,k F S G]), ([P M O Q,N L O Q,P D I K,N A B D,P B D F,P F L O,P O Q R],[k A A G,k F E S,k F S G,k I F J,k M E I])
]
private def rsT22 : List (List Lit × List Cid) := [
  ([P O Q R,P D I K,P F L M,N A B D,P B D F,N L M S,N D F I,N I L M],[k A A A,k A A B,k A A E,k A A G,k A A S,k A B A,k L T O,k A L I,k E F I,k K Q F,k I J S,k I J E,k M E J,k A O A,k M B E,k M E L,k M E K,k E F K,k I J L,k F L L,k B R T,k B S E,k I A E,k E M I]), ([N D E L,P D G K,P F L M,P K O Q,P M Q R,N I L M,N L M S,N A B D,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A Q,k A A S,k A B A,k L T O,k A K Q,k B E A,k I J L,k D O M,k E E I,k E F I,k B E J,k D F A,k I J K,k B R T,k A J G,k I J D,k I J J,k B E I,k B R S,k I B K,k D I O,k B T I,k D K R,k F M M,k G Q I,k K J O,k E R I,k D M D,k I G T,k J Q R,k G M L,k J E M,k E L S,k G T E]),
  ([N F K O,N D F I,N I L M,N L M S,N K Q S,N B M Q,P B D F],[k A A A,k A A B,k A A G,k A A Q,k A A T,k A B A,k L B J,k L T O,k K K A,k D K G,k J Q Q,k D F A,k D J M,k I G O,k E D M,k J Q R,k A T J,k J R Q,k E E E,k D F K,k K J M,k G A B,k D J E]), ([N I K Q,N L M S,N I L M,N F L Q],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k M D K,k M E E,k M E G,k E F I,k K O K,k B L K,k A G G,k B S S,k D F B,k D F S,k B B Q,k D M S,k E A I,k E B L,k B L J,k D G B,k E F O,k F J D,k E B F,k I R M,k M E M,k K I G,k E G M,k J O L,k K O J,k D M J,k E I L,k M E O,k E T E,k G Q G,k K O T,k E R I,k I G M,k M E Q,k F J Q,k J E G,k A G Q,k I I L,k D I O,k B R R,k B T I,k I G T,k G T E,k G M L,k E L S]),
  ([P D E L,N L M S,P B D F,N I L M,P I K Q,P O S T,P O Q R,P E L M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k B J R,k M E K,k B G L,k K Q F,k F I O,k F I S,k E A T,k D F A,k M B E,k K L A,k E F K,k K L O,k F J M,k J M I,k M E J,k F S G,k D K A,k B F M,k I F G,k J D B,k E E E,k D F O,k J R I]), ([P D F I,P O Q R,P F L M,P B D F,P F I O],[k A A E,k A A G,k A A I,k I F G,k B A B,k F S G,k A K D,k E I M,k F J R]),
  ([N L M S,N I L M,N F L Q],[k A A B,k A A E,k A A G,k A A L,k A A O,k A A Q,k A A T,k A B A,k L B J,k L T O,k E B R,k M D K,k M E E,k M E G,k M E R,k K O K,k K J T,k B L K,k E D Q,k D F A,k D F S,k B B Q,k J O B,k B L M,k E I B,k A O D,k E F O,k E B K,k K J S,k A O A,k K I I,k K J Q,k D K T,k E G M,k E G S,k B K R,k K Q F,k M E S,k I J K,k B R S,k D M B,k I A B,k J L O,k J M I,k A F F,k M E T,k F M M,k D J I,k J E K,k G T B,k F L L,k I F K,k E F K,k F S G]), ([N A B D,N F M O,N I K Q,N B E L,P G I L,P M O Q,P B D F,P F L O,P O Q R,N D G J],[k A A D,k A A G,k A A Q,k A B A,k L T O,k B R S,k G E T,k G K J,k B O A,k A G G,k I A B,k M E L,k D G B,k D K S,k D M Q,k I T S]),
  ([N L M O,P F L O,P B D F,P F M S,N B E L,P G I L,N A E F,P O Q R,N D G J,N J K Q,N M S T,N F M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k B B L,k M B E,k D D K,k B D R,k D A B,k E F E,k E I M,k E I R,k E I T,k B A A,k B O A,k D A R,k M E K,k B R A,k A O O,k B D O,k G E T,k K R J,k B Q T,k G F J,k M E T,k G O E,k A O M,k E G T,k E G S,k G B M,k K I R,k D J G,k M F B,k E K K,k G M D,k D B G,k I J J,k E B J,k G A G,k I L M,k G M G,k D B M]), ([N I K Q,N D I K,P A B D,N M O S,N A E F,N G I K,P G J Q],[k A A G,k A A S,k A B A,k D B M,k D M S,k B T R,k G M G,k K O Q,k J L I,k G A D]),
  ([P I K Q,N M O S,P M Q R,P F L O,N J K Q,P K Q S,N L M R,N I L M],[k A A B,k A A I,k A A L,k A A Q,k L T O,k K I R,k K K D,k D O K,k E G T,k I J E,k K R D,k G B T]), ([P A B D,N M O S,N I K Q,N A E F,P G J Q,P E O S,P B D F,P F M S],[k A A D,k A A G,k A A K,k A A S,k A B A,k A R R,k E K M,k G M D,k E K K,k D B G,k I K S,k E B L,k M F E,k K O Q,k I M B]),
  ([P F L O,P O Q R,P G I L,N D I J,N D G J,N A E F,P E O S,P B D F,P F M S,P M Q R,N J K Q,P K Q S,N L M R,N I L M,P F L M,N B E L,N M S T,N F M Q],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A Q,k A A S,k A B A,k M F D,k E F G,k D A R,k D O K,k A D B,k G O E,k I A F,k D A E,k G B I,k M B J,k M F F,k M F G,k B R S,k B R T,k I A B,k I A E,k D K S,k D M S,k G D J,k K O Q]), ([N D I K,N I K Q,N B E L,P G I L,N A E F,N D G J,N E M O,N F M O],[k A A B,k A A L,k A A Q,k A A T,k A B A,k D B M,k D M R,k D O K,k B T R,k J L G,k I A F,k D K S,k M B J,k I A B,k J L I,k B R S,k I T Q,k G M G]),
  ([P O Q R,N A E F,N D E L,N B E L,P G I L,N L M R,N I L M,N J K Q,N M S T,P F L M,P E O S,P B D F,P F M S,P M Q R,P K Q S,N F M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A Q,k A B A,k E F R,k I J L,k E F G,k K O I,k D O K,k E D Q,k B T R,k F J T,k I A F,k I J K,k M B J,k M F I,k B B G,k D K L,k J M O,k G E Q,k G E T,k K R J,k E G T,k K I R,k M F J,k I A E,k I L G,k B R T,k E B J,k G M D,k I J J,k D B G]), ([N I L M,N F L Q],[k A A B,k A A D,k A A G,k A A L,k A A Q,k A B A,k L T O,k M D K,k M E E,k M F A,k B L K,k E D Q,k D F A,k D F B,k D F S,k B B M,k B B Q,k B B T,k F J T,k B L J,k J J T,k J O G,k A O D,k F A T,k F L O,k G B O,k J I B,k J S B,k E B O,k E F O,k E F Q,k B B S,k A I A,k E B F,k A K E,k A O A,k B S E,k B R A,k B R B,k K I G,k D K G,k E M K,k G B M,k E I A,k E I L,k M F K,k E G M,k G B E,k G G S,k K I I,k D E L,k E B K,k G M R,k G T G,k B S Q])
]
private def rsT23 : List (List Lit × List Cid) := [
  ([P K O Q,N E M Q,P A D G,N A E F,N I O Q,P I J R,N L M S,N F L Q],[k A A E,k A A Q,k A B A,k L B J,k K O J,k B T R,k B T S,k K K R,k J O L,k E E E,k D M J,k J Q R,k G M S,k J E M]), ([N A E F,P G J Q,P D I K,N L M T,P A D G,N I O Q,P I J R,N L M S,N F L Q,N D I J,P B D G],[k A A E,k A A G,k A A I,k A A L,k A A S,k A B A,k M D K,k M E E,k M F A,k B T R,k G M D,k B B Q,k B J K,k B R T,k E I S,k E I M,k I B K,k F M M,k M F M,k E G M,k K Q F,k J M I,k M E L]),
  ([P O Q R,N A B D,P D I K,P B D F,P M O Q,P G J Q,N L M T,P Q R T],[k A B A,k L T O,k K Q K,k D F A,k M E L,k J M I]), ([N A B D,P A D G,P D I K,P A E F,P F K O,N F L Q,P G J Q,N L M T,P Q R T,N D I J],[k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A B A,k L T O,k M D K,k M E E,k M F L,k B R T,k D F B,k D F S,k B B Q,k B J K,k G Q J,k E I S,k E I M,k E I O,k E R I,k M F Q,k E R G,k E G M,k I F I,k F A Q,k J O L,k A G Q,k G T F,k D M J,k D I O,k E L S,k I G T,k G M L]),
  ([N D G I,N L M T,N F L Q,P D I K,P F I K,N L M S,N I O R],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k L B J,k L T O,k M D K,k M E E,k M F L,k D L I,k A K M,k B T I,k D B G,k D K R,k E E I,k E F I,k E I T,k K O K,k D L B,k B L K,k E D Q,k A S A,k A G G,k D F A,k D F S,k I J S,k B J K,k J O F,k A K L,k B L M,k E I B,k D G B,k J O G,k E I M,k E I O,k D M B,k F B J,k E G T,k M F O,k A D D,k A D E,k F A J,k F B G,k F B O,k D F F,k J T O,k J T S,k J Q T,k J R F,k D A F,k D K T,k M F R,k F B M,k I T S,k E K S,k E L E,k D M J,k J E I,k E F J,k F E S,k K Q F,k G S M,k D K L]), ([N L O Q,N F L O,P I J Q,P F I Q,N E L O],[k L T O,k J M J,k J D A,k D F F]),
  ([N E F I,N L M T,N O Q S,P I R S,N F K Q,N F L Q],[k A A D,k A A E,k A A L,k A A Q,k L T O,k B L K,k D F F,k D F K,k B L J,k J R Q,k E B F,k K O T,k J O A,k E I L]), ([P G I K,N F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k L B J,k L T O,k M D K,k M E E,k M F L,k B L K,k B I B,k A S D,k J O B,k A G G,k B S S,k D F A,k B B M,k B B Q,k B J K,k E I B,k B E G,k J J R,k A S B,k D G B,k E I S,k E I M,k E I O,k G F G,k G F J,k G F K,k F J F,k I R M,k B D O,k B I S,k K O K,k J L G,k D J L,k B J D,k B L M,k D M S,k D J M,k E B G,k M F S,k I I L,k I J J,k I J M,k G Q G,k E R G,k E R I,k I F F,k I F J,k I G M,k M F T,k K Q F,k E F J,k J E G,k K O J,k D K G,k J Q Q,k J Q R,k I G O,k E D M,k E E E,k M G A,k G A B,k J E F,k D J E,k K K R]),
  ([P B D G,P L Q S,P A B E,P I K O,P K O Q,P D G K,N B E I],[k A A B,k A A L,k A A Q,k G T I,k E D Q,k J E J,k B F I,k E M Q,k B F G,k I A D]), ([P K O Q,N A E F,N F L Q,P A B E],[k A A B,k A A L,k A A Q,k A B A,k L B J,k D A A,k L T Q,k M D K,k M E E,k M F L,k M G B,k B L K,k E D Q,k B T R,k B T S,k E B K,k E I B,k J J S,k J O L,k J O M,k A M J,k F J F,k D M J,k E M D,k A K A,k D J I,k I I T,k D K G,k K K K,k M G D,k B R S,k D B L,k E K S,k J R E,k I M T,k M B R,k D D A]),
  ([P E F I,N L M T,N F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A B A,k L B J,k L T O,k M E E,k M F L,k M G B,k G A B,k B L K,k E A T,k E D Q,k B S S,k D F A,k D F S,k B J K,k E B K,k E I B,k F J M,k J J S,k E I M,k A J S,k F A K,k F J F,k F L I,k G A J,k B S E,k E I T,k K O K,k M G E,k B L M,k E G M,k G E T,k K Q F,k I T Q,k D O D,k E B S,k D J I,k I I T,k K K E,k D M B,k J M I,k J G L,k E M S,k E T L,k I B L,k I K T,k B R T,k D B G,k G M D]), ([P A B E,P B D I,P I L M,P O Q R,N G I K,N E F I,P B D G,P F L M],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A B A,k L B J,k L T O,k B L K,k D O K,k A G G,k D F G,k E I B,k I J E,k D G B,k E L S,k G T B,k D K T,k D L B,k J T D,k J T S,k G D M,k A O L,k E I T,k K Q F,k A O M,k D O D,k E M S,k I B L]),
  ([P B E F,P F I K,N G I K,P O Q R,P F L M,N B M O],[k A A B,k A A E,k A A G,k A A L,k A A Q,k L T O,k D O K,k I J E,k F L O,k I F K,k K O K,k K Q F,k E B L,k J M K]), ([P B D G,N D I J,N A E F,P I L M,P O Q R,N G I K,N E F I,P F L M],[k A A E,k A A G,k A A I,k A B A,k B T T,k B J K,k G M D,k E I M,k B R T,k F S G,k M G G,k M G I,k B S E]),
  ([N L O Q,P O Q R,P I L M,P F L M,N E F I,N G I K,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k L T O,k B J K,k D O D,k E B S,k B L K,k D O K,k E D Q,k D F G,k E I M,k G F J,k I J E,k F E S,k F S G,k K O K,k B L M,k E B L,k J M K,k G S M,k I F J,k I J O,k I J Q,k D M B,k M G J,k B R S,k D B G,k E L F,k I K T,k M D T,k E K K]), ([N L M T,N F L Q],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A B A,k L T O,k M D K,k M E E,k M F L,k M G B,k M G F,k E D Q,k B S S,k D F A,k D F S,k E B K,k D F G,k J O G,k A O D,k J O M,k A O A,k E G M,k M G K,k G E Q,k K Q F,k K Q K,k E T D,k F A T,k E G T,k I J K,k I J L,k I L G,k G J I,k M G J,k D B M,k B R S,k G M G])
]
private def rsT24 : List (List Lit × List Cid) := [
  ([N F L Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k L T O,k M D K,k M E E,k M F L,k M G L,k E D Q,k D F A,k D F S,k B B M,k B B Q,k F K A,k G F K,k J J S,k A O D,k F B A,k F L Q,k J J L,k I J O,k D L B,k E B S,k G A K,k A O A,k G T B,k K T M,k B R S,k E G M,k E K Q,k G M G,k K Q F,k D B Q,k I Q F]), ([P I L M,P F L M,P O Q R,N E F I,N G I K],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k L T O,k M G M,k B J K,k B O A,k D O K,k D F J,k E I M,k B L I,k I J E,k G J T,k G D A,k B J S,k B O L,k D O F,k B O O,k M E A,k M G K]),
  ([P M O Q,P D I K,P I K Q,P O Q R,P M S T,P A B D,P F L M,N B D F],[k A A G,k A A K,k A A Q,k F E S,k G E T,k B O A,k G S E,k B I R,k I M Q,k I L M,k J I A,k E K K]), ([N L M S,N B D F,P I K Q,P A B D,P O Q R,P F L M,N B D I,N I L M],[k A A B,k A A G,k A A K,k A A L,k A A Q,k L B J,k M G M,k E F R,k A D M,k B L K,k D E S,k E I B,k G T S,k G T T,k K J S,k D B O,k M G Q,k E F K,k J D G,k I M A,k E K I,k E K L,k E K M,k I M K,k J E T,k J I E,k E F O]),
  ([N B D F,P F L M,P A B D,P O Q R,P I K Q,N B D I,N I L M],[k A A B,k A A G,k A A K,k A A L,k A A Q,k M G M,k M G R,k A D M,k B K T,k D E S,k K O A,k G T S,k G T T,k B L Q,k F T J,k I Q D,k J I B,k E I E,k E K Q,k E K M,k J J Q,k I M O]), ([P D I K,N D E O,P B D F,P A B D,P I K Q,P O Q R],[k A A G,k A A Q,k L T O,k I M Q,k B O A,k F B R,k B I R,k G R F,k I L B,k I O D,k G D I]),
  ([N O S T,N M O S,N K M Q],[k A A B,k A A E,k A A G,k A A L,k A A Q,k L T O,k M G M,k E I G,k B M G,k D O K,k B L A,k I J E,k E G J,k G D A,k K R D,k E J A]), ([N M O Q,P F L M,P O Q R,P B D F,P A B D,P I K Q,N B D I],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k L B J,k L T O,k E I M,k B L K,k D O K,k B B K,k B J K,k E I B,k I J E,k B B I,k G K J,k A O D,k G B I,k E L A,k K I L,k M I A,k G B T,k K K E,k D B O,k I O A,k M G T,k G D F,k E K L,k E F O,k J E T]),
  ([P F L M,N E F I,P O Q R,N B D I,N B D G],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k L B J,k L T O,k M G M,k D B G,k B K T,k B L K,k D O K,k E D Q,k K M T,k K O A,k B I B,k E I B,k I J E,k B L Q,k A O D,k A O K,k G D A,k A O A,k A O J,k B M L,k B O L,k E I E,k B O O,k A R Q,k M E K,k I J J,k I J K,k E B L,k M G O,k B R S,k M G S,k M I B,k F E S,k K R J,k G S E,k G B O,k M G T,k K J S,k D B O]), ([N F L M,N K M Q],[k A A G,k A A L,k A A Q,k A B A,k L T O,k M G M,k E D Q,k D F A,k D F R,k B B R,k J K G,k G D A,k E G J,k B O F,k B O G]),
  ([N D I K,P L M O,P O Q R,P F I K],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k L B J,k L T O,k M G M,k B L K,k D M R,k D O K,k E D Q,k K M T,k B S S,k E I B,k A T I,k I J E,k G J T,k A O K,k G D A,k B J S,k A O J,k B M L,k B O L,k D O F,k E D D,k D M S,k B O O,k A R Q,k B D D,k K I L,k A O F,k M I E,k G D I,k A O D,k F A R,k F L L,k G B I,k J Q E,k A O A,k B S E,k M I A,k E T A,k E M I,k G B T,k I J K,k K K E,k D B O,k D K T,k I A B,k B R S,k G M G,k G O M,k J E S,k A D I,k F B R]), ([N M O Q,P B D F,P O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k E I M,k B L K,k D O K,k E D Q,k K M T,k B I B,k D F A,k E I B,k I J E,k J J S,k G D A,k B A D,k B M L,k B O L,k B O O,k K J F,k B D D,k K I L,k B A O,k M I E,k A O D,k F A R,k F J R,k F L L,k G B I,k M E T,k A O A,k A I A,k I J Q,k B S E,k M I A,k E M I,k G B T,k K K E,k D J I,k M I F,k I A E,k B R T,k G M D,k M I B,k D B G,k E B L,k I J J]),
  ([P D I K,P B D F,P O Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k M G M,k M I G,k A L I,k K M T,k B I B,k B S S,k F E S,k I J E,k A O K,k G D A,k A O J,k B M L,k B O L,k B O O,k A R Q,k B D D,k G S K,k G S M,k M E L,k G M D,k G S E,k D B G,k M G T,k I J J,k E B L]), ([P I K R,P A B D,P G I L,P D G I,P F L O,N L M S],[k A A I,k A A K,k A A L,k A A Q,k L B J,k L T O,k B L K,k I J A,k E I B,k K J S,k K K E,k I K T,k J G L,k E K K]),
  ([P A B D,N A E F,N E M O,N D I K,N D F I,P G I L,P F L O,N L M S],[k A A D,k A A Q,k A B A,k D M R,k G M D,k D B G,k M I J,k D B O,k D J I,k G M G,k I T Q]), ([P B D F,P O Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A T,k A B A,k L B J,k L T O,k M G M,k M I G,k M I I,k B K T,k B L K,k B O A,k D O K,k E D Q,k K O A,k B S S,k D F A,k F E S,k F S G,k G E T,k G K O,k G L O,k A L J,k D M R,k E I B,k B L I,k I J E,k B L Q,k J J S,k J L G,k M D I,k A O K,k G D A,k B A D,k A O J,k B O L,k E I E,k B O O,k D O E,k E B T,k K J F,k K R J,k A R Q,k B D D,k B A O,k G B O,k G S K,k G S M,k I F K,k I F G,k I J K,k B S E,k M I K,k G S G,k B R S,k B R T,k I A B,k D K T,k K J S,k K K E,k I B L,k J G L,k E M S])
]
private def rsT25 : List (List Lit × List Cid) := [
  ([P I K R,P O Q R],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k M G M,k M I L,k B R D,k B K T,k B L K,k D E S,k D O K,k K O A,k A G G,k E I B,k G T S,k I J E,k B L Q,k A G F,k K K E,k F T J,k B R O,k B O R,k E I E,k I Q E,k J I D,k E K Q,k E K M,k J J Q,k I M O]), ([P O Q R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k M G M,k M I L,k M I M,k D E S,k E D Q,k B I B,k A G G,k D F A,k G T S,k A G F,k F T J,k I M G,k A E D,k B R O,k B O L,k A O J,k B O O,k E K E,k K I L,k I J K,k M I E,k D B L,k J Q I,k I J I,k A E G,k D A T,k M I D,k G A B]),
  ([N B D F,N B D I,N I K R],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k D B O,k A D T,k D E S,k E D Q,k B I B,k B I K,k A G G,k D F A,k E F S,k E G M,k D D F,k G T S,k E G F,k A G F,k B D A,k I M G,k A E D,k B R O,k A O J,k A O Q,k D B G,k E K E,k E K L,k I J J,k I J K,k I K E,k I M B,k E B K,k D B L,k E J E,k I O L,k J E R,k E K O,k E K J,k J I M,k I L M,k J R B,k J I Q,k F T B,k E I O]), ([P I K O,P A B D,P B D F,P D I K,P F I K],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A S,k A A T,k L T O,k M G M,k M I O,k A L I,k I J S,k E K T,k E F S,k E G M,k I J E,k I K K,k I L Q,k B D A,k G F F,k J Q D,k G B S,k J E O,k E L D,k A K R,k E L B,k E B T,k E K J,k I M D,k A K S,k I L S,k E J E,k I K T,k G D E,k G B G,k E F L]),
  ([P A B D,P B D F,P D I K,P F I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A Q,k A A S,k A B A,k L T O,k M G M,k M I O,k M I R,k A L I,k B I B,k A G G,k I J S,k E K T,k E G M,k D T F,k E B K,k I J E,k D G B,k I K K,k I J M,k K E O,k A Q A,k D B G,k E L E,k G M D,k D M J,k A D E,k F A S,k J E Q,k E I S,k F B Q]), ([P F L M,P D E L,P B D F,P D F L,P E F M],[k A A E,k A A G,k A B A,k L T O,k M G M,k F J S,k A O A,k B S S,k I G Q,k E I S,k G Q G,k E R I]),
  ([N B D I,N I K R],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k L T O,k M G M,k M I O,k D B O,k M I Q,k B L K,k D O K,k E A T,k E D Q,k B I K,k B S S,k D F A,k E F S,k I J S,k A E E,k B L J,k I J E,k F J M,k D D R,k D E D,k E B F,k A O K,k M I S,k A T G,k A O J,k B R T,k A J S,k I I O,k I J L,k I J Q,k E T F,k E T I,k M I T,k I T K,k J K G,k J K S,k E G I,k K Q I]), ([P F I K,N L Q T,N F L O,N F L M],[k A A L,k A A Q,k A A S,k A A T,k A B A,k L T O,k M I E,k E D Q,k E G R,k J L F,k J K E,k D F A,k E B K,k G G J,k J K T,k E G I,k K Q M]),
  ([P D E L,N F L M,P B D F,N I K R],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k L B J,k L T O,k M G M,k M I O,k M I E,k B L K,k E A T,k E D Q,k B I L,k J K E,k A I A,k B S S,k D F A,k B B R,k E F S,k B L J,k F J M,k B L E,k E B K,k F K E,k F K F,k G G J,k J J S,k E T B,k E T F,k F K B,k D J T,k D J R,k M J B,k A T M,k D J I,k J Q I,k A T L,k F J G,k E E E,k D F Q,k K K J,k K K G,k M D G,k A T E,k K Q I,k D F O,k E G I,k I T J,k K I Q,k E I F]), ([N F I K,N J K M,P E I K,P L M O,P B D F,N B E I,N I K R],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k L T O,k M G M,k M I O,k D D R,k D J I,k E D Q,k D F A,k E F S,k A E R,k J J S,k B S E,k A K D,k I A A,k F K E,k E M M,k K Q I,k I T O,k E G I]),
  ([P F L O,N D G J,P D G I,N E F I,P B D I],[k A A B,k A A I,k A A L,k A A Q,k L T O,k M I O,k D O K,k E F S,k I J E,k F B B,k F L R,k G M G,k G T B,k B R S]), ([N F L M,P B D F,N I K R],[k A A B,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k L T O,k M G M,k M I E,k M J A,k M J D,k B L K,k E D Q,k E G R,k J K E,k D F A,k D F R,k B L J,k I J K,k D K T,k G G J,k J J S,k D M A,k A M J,k J K Q,k A J B,k D G S,k F M F,k G E I,k M J E,k G A E,k M J F,k J L F,k E G I,k K Q I,k K R E,k G D B]),
  ([N D F L,P D G I,N E F I,P B D I,P F L M,P F I K],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k L T O,k M I O,k D O K,k E D Q,k B I B,k E G M,k I J E,k I J O,k I J M,k A O D,k E B K,k J Q D,k G D F,k E I S,k F A S,k F L M,k G M G,k G T B,k B R S]), ([P D G I,N E F I,P B D F,P F L M,P F I K,P B D I],[k A A E,k A A L,k A A Q,k A A S,k L T O,k M I O,k M J I,k B I B,k E G M,k A K G,k F J S,k I J R,k E I S,k M I T,k F K I,k I J J,k J Q D,k E B K]),
  ([P E F I,P F I K,P M R S,P E L M,P B D I,P B D F,P E I K],[k A A E,k A A G,k A A L,k A A Q,k A A S,k A B A,k M G M,k M I O,k A M E,k B I B,k F L G,k J K B,k E G M,k B S E,k B B A,k G A F,k D M R,k I A E,k I B K,k E M J,k G Q E,k E M R,k E I S,k A R S,k E R I,k J E M,k I G O,k D K G]), ([P M Q R,P G K M,P A D G,P B D I,P D I K,P F K O,P E F M],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A A S,k A B A,k L T O,k M G M,k M I O,k A L I,k G D F,k I B K,k D F B,k E G M,k I J E,k F M M,k J Q B,k J E M,k D M J,k G T F,k G Q I,k I G S,k E R I])
]
private def rsT26 : List (List Lit × List Cid) := [
  ([P F I K,P B D F,N I K R],[k A A B,k A A D,k A A E,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k M I O,k M J A,k M J G,k D O K,k B I B,k B I K,k F J E,k A G G,k E G M,k I J E,k E G F,k A G J,k D G B,k A O D,k D G S,k A O A,k M J K,k D F F,k M J J,k B T I,k D K R,k D K T,k D L F,k J Q T,k G D K,k B E I,k D M R,k I A E,k M J L,k E I S,k E M J,k F L M,k B S E]), ([P B D F,N I K R],[k A A B,k A A L,k A A Q,k A B A,k L T O,k M I O,k M J G,k M J M,k E D Q,k D F A,k E G M,k D J I,k E A G,k J J S,k A K D,k F J F,k F J S,k K I I]),
  ([N I K R],[k A A B,k A A E,k A A K,k A A L,k A A Q,k A A S,k A B A,k L T O,k M G M,k M J A,k M J O,k D E S,k E D Q,k B I B,k A G G,k D F A,k A E G,k G T S,k A G F,k I M G,k A E D,k B R O,k A O J,k E K E,k I J I,k I J K,k J Q I,k D B L]), ([P B D I,P A B D,P D L Q,P D I L],[k A A L,k A A Q,k L B J,k M J Q,k A E Q,k E L G,k B L K,k E L O,k E I B,k K K K]),
  ([P E I K,P A B D,P D F L,P G J R,P D F I],[k A A B,k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k B L K,k E D Q,k E G R,k D F A,k B M T,k E G M,k B I T,k E I B,k J J S,k B J E,k A R E,k J I L,k B I O,k E K O,k I O I,k I O J,k K K K,k J Q J,k I Q E,k J J O,k E K Q]), ([N D E Q,P A B D,P D F L,P G J R,P D F I],[k A A B,k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k B L K,k D O K,k E D Q,k E G R,k D F A,k B M T,k E G M,k E I B,k I J E,k J J S,k B J E,k I O I,k B I O,k K K K,k I O J,k I Q E,k J Q J,k E K Q,k K L R,k J J M]),
  ([N B D F,N F I K],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k D B A,k A D M,k B L K,k D E S,k D T S,k E D Q,k A G G,k D F A,k D F G,k E G M,k B S E,k E I B,k G T S,k G T T,k A R L,k A G F,k G G G,k J J S,k B J G,k K K E,k A K K,k I M G,k A R K,k A E D,k B R O,k A K B,k B J F,k A K J,k A O J,k E K A,k M J R,k E K E,k D I O,k I J K,k E M G,k D B I,k D B J,k D B L,k M J S,k M J T,k A F D,k A E B,k E K O,k A E M,k J I F,k J I G,k J I J,k J I K,k J R G,k J R D,k E J B,k K K K,k E I K,k J I O,k E L Q,k J E L,k K L E,k E K J,k D B T,k I K R,k I L J,k K J S,k I Q G,k J K G,k J K Q,k E G I,k K Q I]), ([P D E Q,N J K M,P A B D,P E F I,P L M O,P B D F],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k A B E,k E K O,k B L K,k D O K,k E D Q,k D F A,k E K T,k E G M,k E I B,k I J E,k J J S,k J J T,k I J O,k B J G,k K K E,k J I K,k J I F,k A K E,k B J F,k J I J,k K K K,k K Q I,k D K G,k J I G,k F A L,k E G I,k E O G,k G M D,k I L R,k D B I,k J L B,k J R G,k E I F,k E I K,k K L E,k D B T,k D E F,k G M Q,k G B B]),
  ([N L Q S,N D E Q,N D F L,P A B D,N J K M,P E F I,P L M O],[k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k K Q I,k B L K,k D A R,k D O K,k E D Q,k K M T,k D F A,k E G M,k B I T,k E G I,k E I B,k G O D,k I J E,k I O O,k I J O,k E J D,k J J S,k G A F,k K K K,k A B B,k E J B,k B A D,k G A O,k F A L,k E O D,k G B A,k G M D,k A F K,k D B G,k D B I,k I O K,k E B T,k K E R,k K F L,k G B S,k E I F,k E I K,k I L R,k K L L,k D B T,k D E F,k G M Q,k G B B]), ([P M O R,P K M Q,P E F I,N Q S T,P L M O],[k A A B,k A A L,k A A Q,k A A S,k A B A,k L T O,k E D Q,k E G R,k D F A,k K Q R,k K R E,k J J S,k K L D,k G A Q]),
  ([N F L M,P A B D,P E F I,P B D F],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A A S,k A B A,k L T O,k M G M,k M I O,k M I E,k D O K,k E D Q,k B G J,k D F A,k D F R,k E K T,k E G M,k B I J,k E L J,k G G J,k J J S,k G D A,k D K J,k B I O,k A K D,k M K B,k M K D,k G A L,k G D B,k K J G,k M K E,k D B R,k E G I,k K I Q,k E I F,k E J I,k I L O,k G A S]), ([P L M O,P A B D,P F L M],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A Q,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k B B K,k B J K,k B L K,k D O K,k E F S,k B I T,k E I B,k I J E,k K J S,k K K E,k F A R,k G B G,k G B Q,k G B S,k J I I,k G B T,k G M D,k E J I,k E B T,k E K O,k E G S,k D B G,k G D B,k I O K,k K K J]),
  ([P I L Q,N D E Q,P B D F,P E F I,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A Q,k A B A,k L T O,k M G M,k M I O,k M K F,k D O K,k E D Q,k D F A,k E K T,k E G M,k M K G,k I J E,k J J S,k A I A,k D O L,k A O D,k F A L,k J E L,k D I Q,k G M D,k D B G,k I O K,k E B M,k G A I,k E I S,k F B Q,k G D F,k A D G,k G Q L,k G O O,k I O B,k D D A]), ([N I L Q,P F L M,P A B D],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k M K G,k B L K,k D O K,k E G R,k E G M,k B I T,k E I O,k E I B,k I J E,k K K K,k G D A,k F B E,k G D B,k J G M,k E D D,k G M D,k K R E,k E K K,k D B G,k G B K,k I K T,k K I I]),
  ([P A B D,P E F I,P B D F],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A B A,k L B J,k L T O,k M J Q,k M K F,k B L K,k D O K,k E D Q,k D F A,k M K J,k E I B,k I J E,k J J S,k M K I,k J E L,k E K O,k J I I,k J I R,k K J S,k E I S,k G A I]), ([N E Q S,P K M O,N D F I,N A B D,N L Q S,P B D G,N B E I,P E F I],[k A A I,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k M J Q,k D D G,k D J K,k B L K,k D O K,k G A D,k D F B,k A M G,k J I F,k E I B,k D J J,k J I L,k K K E,k B J F,k G T I,k G T J,k J I J,k J I G,k B S A,k J L D,k I O S,k D M G,k E I K,k K L E])
]
private def rsT27 : List (List Lit × List Cid) := [
  ([P K M O,P I L Q,N F I K],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k M K A,k A T B,k D O K,k E A T,k E D Q,k K M T,k D F A,k D F B,k D F G,k E G M,k I J E,k F J M,k B F I,k E J D,k G G G,k J J S,k M K K,k A J S,k B F G,k A M J,k B A D,k F J G,k F L J,k G A L,k G A O,k J E D,k B R T,k I I T,k B S E,k E J B,k B R S,k E M E,k G B A,k M K L,k E M T,k A F G,k I F O,k I A D,k I A F,k D O E,k D M J,k B S A,k G B S,k I F R,k I Q A,k J L D,k E I K,k D E K,k K L L]), ([N F L M,N L Q S,N K M O,P G J O],[k A A L,k A A O,k A B A,k L T O,k M I E,k B F J,k D F A,k G G J,k J K Q,k E G I,k K Q I]),
  ([N B E Q,P E F M,P E F I,P B D G,N L M R,P I L Q,P B D I],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A B A,k L T O,k M I O,k M J Q,k I F O,k E D Q,k D F A,k D F B,k E G M,k B I T,k D O A,k J J S,k G A I,k I F Q,k E I S,k L D F,k G D F]), ([P I L Q,N F I K],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A Q,k A B A,k L B J,k L T O,k M J Q,k M K A,k M K M,k A T B,k B L K,k D O K,k E A T,k E D Q,k D F A,k D F G,k B M Q,k B L J,k E I B,k I J E,k F J M,k G G G,k J J S,k M K K,k E J G,k A J S,k F J G,k F L J,k G A L,k J E L,k B R T,k I I T,k B S E,k E J B,k B R S,k D M A,k M K O,k A O D,k G B M,k M K Q,k E M T,k J I I,k J I R,k K J S,k E I S,k G A I]),
  ([P F L M,P L M Q,N Q S T,P M O Q],[k A A B,k A A E,k A A L,k A A Q,k L T O,k D O K,k E G R,k I J E,k G B G,k G B K,k E I O,k K R E]), ([N F L M,P E F I,N Q S T,N K M O,P G J O],[k A A L,k A B A,k L T O,k M I E,k B F J,k D F A,k G G J,k J K Q,k E G I,k M K E]),
  ([N F I K],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k M K A,k M K R,k B L K,k D O K,k E D Q,k D F B,k D F G,k E G M,k B A F,k B L J,k E I B,k I J E,k B F I,k M K K,k A M R,k K K K,k G D A,k B F G,k A O J,k F K E,k F L T,k G D B,k K J I,k I J O,k B S E,k B R S,k D M A,k E M Q,k I A D,k D M G,k D M J,k G G S,k J Q B,k E J I,k G G O,k M K T,k A O D,k M K S,k G D F,k E I S]), ([N Q S T,P F L M],[k A A B,k A A E,k A A G,k A A L,k A A Q,k L T O,k M I O,k M J Q,k M L A,k D O K,k E G M,k B I T,k I J E,k G J G,k J Q D,k A O D,k E J I,k G D F,k M K S,k E I S]),
  ([P B D G,N L M R,P L M Q,N B E Q,P I L Q,N D I J,N B E F,N A E F],[k A A D,k A A I,k A A L,k A A Q,k A B A,k M I O,k M J Q,k M L A,k A D B,k G M D,k E G M,k B I T,k D A E,k B R T,k G A F,k I F O,k G T B,k D O A,k D L B,k G D L]), ([N K M O,P F L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A Q,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k M L A,k M L B,k B L K,k B M Q,k D O K,k E D Q,k B S S,k E G M,k E J E,k B I T,k E I B,k E J G,k I J E,k G A F,k J Q D,k J T D,k K A M,k A O D,k A O K,k G B G,k G B M,k G D B,k A O L,k A O A,k G D F,k F B I,k F M A,k K K K,k A O R,k E I S,k B S E,k E T M,k E T B,k E M T,k I J K,k I J L,k M L D,k B R S,k D B G,k G M G,k I O K,k D B Q,k E B M,k I O M]),
  ([P F L M],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k M L A,k M L B,k M L E,k K I E,k B L K,k D O K,k B S S,k E F S,k J L F,k B M F,k E I B,k I J E,k M B E,k M K G,k K K E,k F L L,k G B S,k G D B,k E T F,k J I J,k B S E,k D O E,k K K K,k I J L,k E M T,k B R T,k I F O]), ([P K M O,P I L Q],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A Q,k A A S,k A B A,k L B J,k L T O,k M I O,k M J Q,k M L A,k M L F,k B J T,k B L K,k B I G,k B S S,k E G M,k G J D,k J L F,k D F R,k E I B,k G J G,k M B E,k F B B,k F L R,k G B S,k K K E,k E J I,k E T F,k B S E,k D O E,k E B T,k J I J,k I J L,k E M T,k E T M,k I F O,k I O K,k B R T,k D B G,k G M D]),
  ([P M O R],[k A A L,k A A O,k A A Q,k A A S,k L T O,k M G M,k M J Q,k M L A,k M L F,k E G R,k B I T,k D F R,k M I E,k J K T,k G J F,k K Q I,k K R E,k G D B]), ([],[k A A L,k A A Q,k A A S,k A B A,k L B J,k L T O,k M G M,k M I O,k M J Q,k M L A,k M L F,k M L I,k B L K,k E D Q,k D F A,k E G M,k B I T,k D F R,k E I B,k J K G,k G J G,k E G I,k G J D,k M L G,k E J I,k K K K,k G D B])
]

private def rupStepsT : StepTree := .node (.node (.node (.node (.leaf rsT0) (.node (.leaf rsT1) (.leaf rsT2))) (.node (.node (.leaf rsT3) (.leaf rsT4)) (.node (.leaf rsT5) (.leaf rsT6)))) (.node (.node (.leaf rsT7) (.node (.leaf rsT8) (.leaf rsT9))) (.node (.node (.leaf rsT10) (.leaf rsT11)) (.node (.leaf rsT12) (.leaf rsT13))))) (.node (.node (.node (.leaf rsT14) (.node (.leaf rsT15) (.leaf rsT16))) (.node (.node (.leaf rsT17) (.leaf rsT18)) (.node (.leaf rsT19) (.leaf rsT20)))) (.node (.node (.leaf rsT21) (.node (.leaf rsT22) (.leaf rsT23))) (.node (.node (.leaf rsT24) (.leaf rsT25)) (.node (.leaf rsT26) (.leaf rsT27)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_T : checkProof initClausesT origSpecsT rupStepsT = true := rfl

private def spF0 : List (OrigSpec) := [
  .m1F A B D E, .m3F A B D E, .m1F A B E I, .m1F A B F I, .m3F A B L M, .m1T A D E F, .m3T A D E F, .m3T A D G K,
  .m3F A E L M, .m3F A E L O, .m1F A I L M, .m1F B D E G, .m1F B D E I, .m1F B D E L, .m2F B D E L, .m3F B D E L,
  .m3F B D F G, .m2T B D F J, .m1F B D G I, .m3T B D G K, .m2F B D I L, .m2F B E I L, .m3F B E I L, .m3F B E I Q,
  .m3F B E L M, .m3F B E L O, .m1F B I L M, .m3T B I L Q, .m2F D E F G, .m2T D E F J, .m1F D E G I, .m2T D E G J
]
private def spF1 : List (OrigSpec) := [
  .m1T D E I K, .m2T D E I K, .m3T D E I K, .m1F D E I L, .m3F D E I L, .m3F D E I M, .m3F D E L O, .m3F D E L Q,
  .m2F D F G I, .m3F D F G I, .m2T D F G J, .m3T D F G J, .m1T D F G K, .m3T D F G K, .m2F D F G O, .m3F D F G Q,
  .m1T D F I K, .m3T D F I K, .m1T D G J K, .m2F D J K L, .m3F D J K L, .m2F E F G I, .m3F E F G I, .m1F E F G J,
  .m1F E F G K, .m2F E F G K, .m3F E F G K, .m1F E F G M, .m1F E F G O, .m1F E F I L, .m2F E F I L, .m1F E F I M
]
private def spF2 : List (OrigSpec) := [
  .m1F E F I O, .m2T E G I L, .m1F E I J K, .m2F E I K M, .m3F E I K M, .m2F E I L M, .m3F E I L M, .m2T E I L O,
  .m2F E I L Q, .m3F E I L Q, .m2F E I L S, .m3F E I L S, .m3F E I M Q, .m1F E I O Q, .m2F E I Q S, .m2F E K O Q,
  .m1F E L M O, .m3F E L M O, .m2F E L M Q, .m3F E L M Q, .m3T E L M Q, .m3F E L O Q, .m3T E L O Q, .m1F F G I K,
  .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L, .m2F F G I M, .m3F F G I M, .m2T F G J M, .m3T F G J M
]
private def spF3 : List (OrigSpec) := [
  .m1F F G K L, .m2T F G K M, .m3T F G K M, .m2T F G K Q, .m3T F G K Q, .m2T F G K R, .m3T F G L Q, .m2T F G O Q,
  .m2T F G Q R, .m3T F G Q R, .m2F F J K L, .m3F F J K L, .m1T F J M R, .m1T F J O R, .m3T F J O R, .m1T F J Q R,
  .m3T F J Q R, .m2T F K M R, .m3T F K M R, .m2T F K O R, .m3T F K O R, .m3F F L M Q, .m3F F L O Q, .m2T G I J R,
  .m2F G I K L, .m3F G I K M, .m2T G I K Q, .m2T G I K R, .m3T G I K R, .m1F G I L M, .m3T G I L M, .m2T G I L O
]
private def spF4 : List (OrigSpec) := [
  .m3T G I L O, .m1T G I L S, .m3T G I L S, .m2T G I M O, .m3F G I M O, .m2T G I M Q, .m2T G I O Q, .m3T G I O Q,
  .m2T G I O R, .m3T G I O R, .m2T G I Q R, .m3T G I Q R, .m2T G I R S, .m3T G I R S, .m2F G J K L, .m3F G J K L,
  .m2F G J K M, .m3F G J K M, .m2F G J M O, .m2F G K M O, .m2T G K M O, .m2F G K M Q, .m2T G K M R, .m3T G K M R,
  .m2F G K O Q, .m2T G K O Q, .m3T G K O Q, .m2T G K O R, .m3T G K O R, .m2F G K O S, .m2T G K Q R, .m2F G K R S
]
private def spF5 : List (OrigSpec) := [
  .m3F G L M Q, .m2F G L M S, .m2T G M Q R, .m1F I J K M, .m1F I J K O, .m1F I J K Q, .m2F I J L M, .m1F I J M Q,
  .m1F I J M R, .m3T I K L M, .m1F I K M O, .m2F I K M O, .m3F I K M O, .m2F I K M Q, .m3F I K M Q, .m2F I K O Q,
  .m3F I K O Q, .m2F I K O S, .m2F I K R S, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m2F I L M Q, .m2F I L M S,
  .m2F I L M T, .m3F I L M T, .m1T I L O Q, .m2T I L O Q, .m3T I L O Q, .m2T I L O S, .m3T I L O S, .m1F I L Q R
]
private def spF6 : List (OrigSpec) := [
  .m2F I L Q S, .m3F I L Q S, .m3F I L Q T, .m2F I L S T, .m2T I M O Q, .m2F I M Q R, .m2T I M Q R, .m3F I M Q R,
  .m2F I O Q R, .m3F I O Q R, .m1F J K L O, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m1T J K M Q, .m3T J K M Q,
  .m1T J K O Q, .m3T J K O Q, .m2T J K O R, .m3T J K O R, .m1T J M O R, .m1T J M Q R, .m3T J M Q R, .m2F J O Q R,
  .m1T K L M O, .m2T K L M O, .m2T K L Q R, .m1F K M O Q, .m3F K M O Q, .m1T K M O R, .m2F K M O R, .m3F K M Q R
]
private def spF7 : List (OrigSpec) := [
  .m2T K O Q R, .m3F K O Q R, .m1F L M O Q, .m3F L M O R, .m1T L M O S, .m2F L M Q R, .m3F L M Q R, .m2F L O Q R,
  .m3F L O Q S, .m2F L O Q T, .m2F L O R S, .m3F L O R S, .m2F L O R T, .m2F L O S T, .m2F L Q S T, .m3F L Q S T,
  .m2T L R S T, .m2T M O Q R, .m3F M O Q R, .m2F M O Q T, .m2F M O R T, .m3F M O R T, .m2F M O S T, .m2F M Q R S,
  .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m3T M R S T, .m3F O Q R S, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T
]
private def spF8 : List (OrigSpec) := [
  .k5 A B D F G, .k5 A B D F J, .k5 A B D F M, .k5 A B D G J, .k5 A B D I J, .k5 A B D J M, .k5 A B D L O, .k5 A B E F J,
  .k5 A B E F K, .k5 A B E G J, .k5 A B F G J, .k5 A B F J M, .k5 A B I L O, .k5 A D E F J, .k5 A D E G J, .k5 A D E G K,
  .k5 A D E J M, .k5 A D E L Q, .k5 A D F G J, .k5 A D F G K, .k5 A D F G O, .k5 A D F J M, .k5 A D F O Q, .k5 A D G L O,
  .k5 A D G O Q, .k5 A D J O R, .k5 A D K O R, .k5 A E F K R, .k5 A E G K Q, .k5 A E I L O, .k5 A E I M O, .k5 A F G J M
]
private def spF9 : List (OrigSpec) := [
  .k5 A F G K M, .k5 A F G M R, .k5 A F G O Q, .k5 A F G O R, .k5 A F I L O, .k5 A I L M O, .k5 A J K O R, .k5 B D F G J,
  .k5 B D F G K, .k5 B D F J M, .k5 B D F O Q, .k5 B D G J M, .k5 B D G K M, .k5 B D G K Q, .k5 B D G K R, .k5 B D G L O,
  .k5 B D I K R, .k5 B D J M R, .k5 B D K M O, .k5 B D K M Q, .k5 B D K M R, .k5 B D K O R, .k5 B E G K M, .k5 B E G K R,
  .k5 B E I J Q, .k5 B E I K Q, .k5 B E I K R, .k5 B E I L O, .k5 B E I M O, .k5 B E L M O, .k5 B E L O Q, .k5 B F G J M
]
private def spF10 : List (OrigSpec) := [
  .k5 B F G K R, .k5 B F I M R, .k5 B G I L O, .k5 B G I L Q, .k5 B I L O Q, .k5 B J K O R, .k5 D E F J M, .k5 D E F J O,
  .k5 D E F K M, .k5 D E F K Q, .k5 D E F K R, .k5 D E G I J, .k5 D E G J M, .k5 D E G J Q, .k5 D E G J R, .k5 D E G K M,
  .k5 D E G K Q, .k5 D E G K R, .k5 D E G L O, .k5 D E G M O, .k5 D E G M R, .k5 D E G O Q, .k5 D E I J Q, .k5 D E I K Q,
  .k5 D E I K R, .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I M Q, .k5 D E I O Q, .k5 D E K M Q, .k5 D E K M R
]
private def spF11 : List (OrigSpec) := [
  .k5 D E K O R, .k5 D E K Q R, .k5 D E L M O, .k5 D E L M Q, .k5 D E L M R, .k5 D E L O Q, .k5 D E L Q R, .k5 D E M O R,
  .k5 D F G J M, .k5 D F G K M, .k5 D F G K O, .k5 D F G K Q, .k5 D F G K R, .k5 D F G K S, .k5 D F G L M, .k5 D F G L O,
  .k5 D F G M O, .k5 D F G M Q, .k5 D F G M R, .k5 D F G O Q, .k5 D F G O R, .k5 D F G Q R, .k5 D F G R S, .k5 D F I K Q,
  .k5 D F I K R, .k5 D F I K S, .k5 D F I L M, .k5 D F I L O, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O R, .k5 D F I Q R
]
private def spF12 : List (OrigSpec) := [
  .k5 D F J L O, .k5 D F J M R, .k5 D F J Q R, .k5 D F K M Q, .k5 D F K M R, .k5 D F K O Q, .k5 D F K O R, .k5 D F L M O,
  .k5 D F L M Q, .k5 D F L O Q, .k5 D F L Q R, .k5 D G I K R, .k5 D G I L O, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R,
  .k5 D G I O Q, .k5 D G I O R, .k5 D G I Q R, .k5 D G J M R, .k5 D G J Q R, .k5 D G K M Q, .k5 D G K M R, .k5 D G K O Q,
  .k5 D G K O R, .k5 D G L M O, .k5 D I K Q R, .k5 D I L M O, .k5 D I L O R, .k5 D I M O Q, .k5 D J K O R, .k5 D K L M Q
]
private def spF13 : List (OrigSpec) := [
  .k5 E G I L M, .k5 E G I L O, .k5 E G K M Q, .k5 E G K M R, .k5 E G K O R, .k5 E G L M O, .k5 E G M O Q, .k5 E I K Q R,
  .k5 E I L M O, .k5 E I L O Q, .k5 E I M Q R, .k5 E I M R S, .k5 E J K O R, .k5 E L M O Q, .k5 F G J M Q, .k5 F G J M R,
  .k5 F G J M T, .k5 F G J O Q, .k5 F G J O R, .k5 F G J Q R, .k5 F G J R S, .k5 F G K M O, .k5 F G K M Q, .k5 F G K M R,
  .k5 F G K O Q, .k5 F G K O R, .k5 F G K Q R, .k5 F G L M O, .k5 F G M O Q, .k5 F G Q R T, .k5 F G R S T, .k5 F I K O R
]
private def spF14 : List (OrigSpec) := [
  .k5 F I K Q R, .k5 F I L M O, .k5 F I L O Q, .k5 F I L O R, .k5 F I L O S, .k5 F J K O R, .k5 F J M R S, .k5 F J O Q R,
  .k5 F J Q R T, .k5 F J Q S T, .k5 F J R S T, .k5 F K L M O, .k5 F K M Q R, .k5 F M R S T, .k5 G I K O Q, .k5 G I K O R,
  .k5 G I K Q R, .k5 G I L M O, .k5 G I L M R, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q R,
  .k5 G I L Q S, .k5 G I L S T, .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q R, .k5 G J K M O, .k5 G J K O R, .k5 G J K O S
]
private def spF15 : List (OrigSpec) := [
  .k5 G K L M O, .k5 G K L M Q, .k5 G K L O Q, .k5 G K M O Q, .k5 G K M O R, .k5 G K Q R T, .k5 G L M Q R, .k5 G L Q R T,
  .k5 G M O Q R, .k5 G O Q S T, .k5 I L O Q R, .k5 I L Q S T, .k5 I M O Q R, .k5 J K M O Q, .k5 J K M O R, .k5 J K M Q R,
  .k5 J K M Q S, .k5 J K M R S, .k5 J K M S T, .k5 J K O Q R, .k5 J K O Q T, .k5 J K O R T, .k5 J K O S T, .k5 J K Q R T,
  .k5 J K Q S T, .k5 J K R S T, .k5 J M O Q R, .k5 J M O Q T, .k5 J M O S T, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T
]
private def spF16 : List (OrigSpec) := [
  .k5 J O Q S T, .k5 K L M O Q, .k5 K L M O R, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M S T, .k5 K L Q S T,
  .k5 K L R S T, .k5 K M O Q R, .k5 K M O S T, .k5 K M Q S T, .k5 K M R S T, .k5 M O Q S T, .k6 A B D E G I, .k6 A B D E G L,
  .k6 A B D E I L, .k6 A B D E I M, .k6 A B D E I Q, .k6 A B D E I S, .k6 A B D E I T, .k6 A B D E K L, .k6 A B D E L M, .k6 A B D E L O,
  .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E Q S, .k6 A B D E Q T
]
private def spF17 : List (OrigSpec) := [
  .k6 A B D E S T, .k6 A B D F G I, .k6 A B D F I L, .k6 A B D F K L, .k6 A B D G I L, .k6 A B D G I S, .k6 A B D G K L, .k6 A B D I M S,
  .k6 A B D J K L, .k6 A B D L O S, .k6 A B E G I L, .k6 A B E G I M, .k6 A B E I L M, .k6 A B E I L Q, .k6 A B E I L S, .k6 A B E I O Q,
  .k6 A B E I S T, .k6 A B E L M O, .k6 A B E L M Q, .k6 A B E L M S, .k6 A B E L O Q, .k6 A B E L O S, .k6 A B E L Q S, .k6 A B E L Q T,
  .k6 A B E L S T, .k6 A B E M S T, .k6 A B E Q S T, .k6 A B F G I L, .k6 A B I L M Q, .k6 A B I L M S, .k6 A B I L Q S, .k6 A B I L Q T
]
private def spF18 : List (OrigSpec) := [
  .k6 A B I L S T, .k6 A B I Q R S, .k6 A B I Q S T, .k6 A B L M Q R, .k6 A B L M S T, .k6 A B L O Q R, .k6 A B L O R S, .k6 A B L Q R S,
  .k6 A B L Q S T, .k6 A B M Q R S, .k6 A B O Q R S, .k6 A D E G I L, .k6 A D E G I Q, .k6 A D E G K L, .k6 A D E G M S, .k6 A D E I L Q,
  .k6 A D E I M O, .k6 A D E I Q S, .k6 A D E I S T, .k6 A D E L O Q, .k6 A D E L O S, .k6 A D E L Q S, .k6 A D E M S T, .k6 A D F G I L,
  .k6 A D F G M S, .k6 A D F I L T, .k6 A D G L S T, .k6 A D L Q R S, .k6 A E F G I L, .k6 A E F G L M, .k6 A E I L M Q, .k6 A E I L M S
]
private def spF19 : List (OrigSpec) := [
  .k6 A E I L M T, .k6 A E I L Q S, .k6 A E I L Q T, .k6 A E I L R S, .k6 A E I L S T, .k6 A E L M O Q, .k6 A E L M O S, .k6 A E L M O T,
  .k6 A E L M Q S, .k6 A E L M Q T, .k6 A E L M S T, .k6 A E L O R S, .k6 A E L O S T, .k6 A E L Q R S, .k6 A E L Q S T, .k6 A E M Q R S,
  .k6 A E O Q R S, .k6 A F G I Q S, .k6 A I L M Q S, .k6 A I L M Q T, .k6 A I L M S T, .k6 A I L Q R S, .k6 A I L Q S T, .k6 A I M Q R S,
  .k6 A L M O R S, .k6 A L O Q R S, .k6 A M O Q R S, .k6 A O Q R S T, .k6 B D E F G I, .k6 B D E G I L, .k6 B D E G I S, .k6 B D E G K L
]
private def spF20 : List (OrigSpec) := [
  .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I L T, .k6 B D E I M O, .k6 B D E I M Q, .k6 B D E I M T, .k6 B D E I O Q,
  .k6 B D E I Q T, .k6 B D E J K L, .k6 B D E L M O, .k6 B D E L M Q, .k6 B D E L M S, .k6 B D E L M T, .k6 B D E L O Q, .k6 B D E L O S,
  .k6 B D E L O T, .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L Q T, .k6 B D E L R S, .k6 B D E L S T, .k6 B D E M Q R, .k6 B D E O R S,
  .k6 B D E Q S T, .k6 B D F G I L, .k6 B D F G I M, .k6 B D F G I Q, .k6 B D F G I S, .k6 B D F G I T, .k6 B D F G K L, .k6 B D F G L M
]
private def spF21 : List (OrigSpec) := [
  .k6 B D F G L Q, .k6 B D F G R S, .k6 B D F I L Q, .k6 B D F J K L, .k6 B D G J K L, .k6 B D G K O Q, .k6 B D I K M O, .k6 B D I L M S,
  .k6 B D I L Q T, .k6 B D L M O S, .k6 B D L M Q T, .k6 B D L O S T, .k6 B E F G I L, .k6 B E F G L Q, .k6 B E G J K L, .k6 B E G K O Q,
  .k6 B E G K O S, .k6 B E G L M Q, .k6 B E I K M O, .k6 B E I K M Q, .k6 B E I K M R, .k6 B E I K O Q, .k6 B E I K O S, .k6 B E I L M O,
  .k6 B E I L M Q, .k6 B E I L M S, .k6 B E I L Q S, .k6 B E I L Q T, .k6 B E I L R S, .k6 B E I L R T, .k6 B E I L S T, .k6 B E K M O Q
]
private def spF22 : List (OrigSpec) := [
  .k6 B E K M O S, .k6 B E L M O Q, .k6 B E L M O S, .k6 B E L M O T, .k6 B E L M Q S, .k6 B E L M Q T, .k6 B E L M R S, .k6 B E L M S T,
  .k6 B E L O Q R, .k6 B E L O R S, .k6 B E L O S T, .k6 B E L Q R S, .k6 B E L Q S T, .k6 B E M Q R S, .k6 B E O Q R S, .k6 B I L M Q S,
  .k6 B I L M Q T, .k6 B I L M S T, .k6 B I L Q R S, .k6 B I L Q S T, .k6 B I M Q R S, .k6 B L M O R S, .k6 B L O Q R S, .k6 B M O Q R S,
  .k6 B O Q R S T, .k6 D E L M S T, .k6 D F G I K M, .k6 D F G I L M, .k6 D F G I L T, .k6 D F G I M O, .k6 D F G I M Q, .k6 D F G I O Q
]
private def spF23 : List (OrigSpec) := [
  .k6 D F G J K L, .k6 D F G L S T, .k6 D F I L Q S, .k6 D I L M Q T, .k6 D I L Q R S, .k6 D L O Q R S, .k6 E F G I K M, .k6 E F G I L M,
  .k6 E F G I L Q, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G I M O, .k6 E F G I M Q, .k6 E F G I M S, .k6 E F G I M T, .k6 E F G I O Q,
  .k6 E F G I O S, .k6 E F G I Q S, .k6 E F G I R S, .k6 E F G I S T, .k6 E F G J K L, .k6 E F G J M O, .k6 E F G K L Q, .k6 E F G K O Q,
  .k6 E F G K O S, .k6 E F G K R S, .k6 E F G L M O, .k6 E F G L M Q, .k6 E F G L M S, .k6 E F G L Q S, .k6 E F G L S T, .k6 E F G M O Q
]
private def spF24 : List (OrigSpec) := [
  .k6 E F G M Q T, .k6 E F G M R S, .k6 E F I K M O, .k6 E F I K O Q, .k6 E F I K O S, .k6 E F I K R S, .k6 E F I L M Q, .k6 E F I L M S,
  .k6 E F I L Q S, .k6 E F I L Q T, .k6 E F I L S T, .k6 E F I M O Q, .k6 E F I M O T, .k6 E F I M Q T, .k6 E F I M R S, .k6 E F I O R S,
  .k6 E F K M O Q, .k6 E F K M Q S, .k6 E F L M O Q, .k6 E F L M O S, .k6 E F L M O T, .k6 E F L M Q S, .k6 E F L M Q T, .k6 E F L M S T,
  .k6 E F L O S T, .k6 E F L Q R S, .k6 E F L Q S T, .k6 E F M Q R S, .k6 E F M Q S T, .k6 E F O Q R S, .k6 E G J K L Q, .k6 E G L M S T
]
private def spF25 : List (OrigSpec) := [
  .k6 E G L Q R S, .k6 E I K M O Q, .k6 E I L M O R, .k6 E I L M Q S, .k6 E I L M Q T, .k6 E I L M R S, .k6 E I L M S T, .k6 E I L Q R S,
  .k6 E I L Q S T, .k6 E I M Q R S, .k6 E I M Q S T, .k6 E I O R S T, .k6 E L M O Q R, .k6 E L M O R S, .k6 E L M O S T, .k6 E L M Q R S,
  .k6 E L M Q S T, .k6 E L O Q R S, .k6 E L O R S T, .k6 E L Q R S T, .k6 E M O Q R S, .k6 E M Q R S T, .k6 E O Q R S T, .k6 G M O R S T,
  .k6 I K M O R S, .k6 I K M Q R S, .k6 I K M Q S T, .k6 I L M Q R S, .k6 I L M Q S T, .k6 I M O R S T, .k6 I M Q R S T, .k6 K M O R S T
]
private def spF26 : List (OrigSpec) := [
  .k6 L M O Q R S, .k6 L M O Q R T, .k6 L M O R S T, .k6 L M Q R S T, .k6 L O Q R S T, .k6 M O Q R S T, .j44 A G B E D F, .j44 A I B D F G,
  .j44 A I B E D F, .j44 A I D E F G, .j35 A I B D E G, .j35 A I E B D F, .j35 A I E B D G, .j44 A K B D F G, .j44 A K B E D F, .j44 A K B I D F,
  .j44 A K E F B D, .j44 A K E F D J, .j44 A K E I D F, .j44 A K F G B D, .j44 A L B D J K, .j44 A L D E J K, .j35 A L B D F I, .j35 A L B D F K,
  .j35 A L B F G I, .j35 A L B F G K, .j35 A L D F G I, .j35 A L E B D F, .j35 A L E B D I, .j35 A L E B D K, .j35 A L E D F I, .j35 A L E D F K
]
private def spF27 : List (OrigSpec) := [
  .j35 A L E D G I, .j35 A L E F G I, .j35 A L I B D E, .j35 A L I B D K, .j35 A M E B D F, .j35 A M E D G I, .j35 A M I B D E, .j35 A M L B E I,
  .j35 A M L D E K, .j44 A O I L E F, .j44 A O I L E G, .j35 A O B E L M, .j35 A O E B D F, .j35 A O L B D E, .j35 A O L B D G, .j35 A O L B E I,
  .j35 A O L D E G, .j35 A O L D E K, .j35 A O L E I K, .j35 A O M B E I, .j35 A O M B E L, .j35 A Q O B F I, .j35 A Q O E L M, .j44 A R L M I L,
  .j35 B I D D F G, .j35 B I E D F G, .j44 B K E F D J, .j44 B K E G D J, .j44 B K E I D F, .j44 B K E I D G, .j35 B K I D F G, .j44 B L D G J K
]
private def spF28 : List (OrigSpec) := [
  .j35 B L E D F G, .j35 B L E D F I, .j35 B L E D F K, .j35 B L E D G I, .j35 B L E D G K, .j35 B L E D J K, .j35 B L E F G I, .j35 B L E F G K,
  .j35 B L I D E G, .j35 B L I D F G, .j35 B L I D F K, .j35 B L I D G K, .j44 B M E L J K, .j35 B M E D F I, .j35 B M E D G I, .j35 B M E E I L,
  .j35 B M I D F G, .j35 B M L D E I, .j35 B M L D G K, .j35 B M L E I L, .j44 B O I L D F, .j44 B O I L D G, .j44 B O I L E G, .j44 B O I L I K,
  .j44 B O L M D G, .j35 B O L D E I, .j35 B O L D G K, .j35 B O L E I M, .j35 B O L E K M, .j35 B O L I K M, .j35 B O M D E I, .j35 B O M D E L
]
private def spF29 : List (OrigSpec) := [
  .j35 B O M D I K, .j35 B O M E I K, .j44 B Q I L D F, .j35 B Q E D G L, .j35 B Q I D F G, .j35 B Q I D F L, .j35 B Q L D G K, .j35 B Q L D K O,
  .j35 B Q L E K O, .j35 B Q L I K O, .j35 B Q M E I L, .j35 B Q O D E L, .j35 B Q O E I K, .j35 B Q O E L M, .j44 B R L M I L, .j44 D K E F F J,
  .j44 D K E G F J, .j44 D K E I F G, .j44 D K E I F J, .j44 D K F G G J, .j44 D L E F J K, .j44 D L F G J K, .j44 D L G J J K, .j35 D L E F G I,
  .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L I F J K, .j44 D M E G J K, .j44 D M E I J K
]
private def spF30 : List (OrigSpec) := [
  .j44 D M E L J K, .j44 D M F G J K, .j44 D M F I J K, .j44 D M F L G I, .j44 D M F L J K, .j44 D M I L J K, .j35 D M E F G I, .j35 D M L F J K,
  .j44 D O E I G K, .j44 D O E I J M, .j44 D O E L G K, .j44 D O E L J M, .j44 D O E L K M, .j44 D O F G J M, .j44 D O F I J M, .j44 D O F L J M,
  .j44 D O F L K M, .j44 D O G I J M, .j35 D O L G K M, .j44 D Q E I K O, .j44 D Q E L K M, .j44 D Q E L K O, .j44 D Q E M K O, .j44 D Q E O G K,
  .j44 D Q F G J O, .j44 D Q F L K O, .j44 D Q F M G L, .j44 D Q F M K O, .j44 D Q F O I K, .j44 D Q I K F J, .j44 D Q L O I K, .j35 D Q E F G L
]
private def spF31 : List (OrigSpec) := [
  .j35 D Q E G K O, .j35 D Q E G L M, .j35 D Q L G K O, .j44 D R E G F J, .j44 D R G J F M, .j44 D R G K F M, .j44 D R G O F J, .j44 D R I K F J,
  .j44 D R K O F M, .j35 D S E G L M, .j35 D S E K M Q, .j35 E L F F G I, .j35 E L G F G I, .j35 E L I F G I, .j35 E L I F G K, .j35 E L I F J K,
  .j35 E L I G J K, .j35 E L K F G I, .j44 E M G K F G, .j44 E M I L F G, .j44 E M I L J K, .j35 E M I F G I, .j35 E M I F G L, .j35 E M L F G I,
  .j35 E M L F G K, .j35 E M L F J K, .j44 E O I L F G, .j44 E O I L F K, .j44 E O I L G K, .j44 E O I L L M, .j44 E O I M F G, .j44 E O I M F J
]
private def spF32 : List (OrigSpec) := [
  .j44 E O I M G J, .j44 E O K M F G, .j44 E O L M F G, .j44 E O L M F J, .j44 E O L M G J, .j44 E O L M G K, .j44 E O L M I K, .j35 E O I F J M,
  .j35 E O L F G I, .j35 E O L F G K, .j35 E O L F G M, .j35 E O L F I M, .j35 E O L F J M, .j35 E O L F K M, .j35 E O L G J M, .j35 E O L G K M,
  .j35 E O L I K M, .j35 E O M F G I, .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F I K, .j44 E Q G O F J, .j44 E Q I M F G, .j44 E Q I M F J,
  .j44 E Q I M G J, .j44 E Q I O F G, .j44 E Q I O F J, .j44 E Q I O G J, .j44 E Q I O G M, .j44 E Q K O F G, .j44 E Q L M F G, .j44 E Q L M F J
]
private def spF33 : List (OrigSpec) := [
  .j44 E Q L M G J, .j44 E Q L O F G, .j44 E Q L O G J, .j44 E Q L O G K, .j44 E Q L O G M, .j44 E Q L O I K, .j44 E Q L O I M, .j35 E Q I F G L,
  .j35 E Q I F G M, .j35 E Q I F K O, .j35 E Q I F L M, .j35 E Q I G L M, .j35 E Q L F G I, .j35 E Q L F G K, .j35 E Q L F G M, .j35 E Q L F G O,
  .j35 E Q L F I O, .j35 E Q L F K O, .j35 E Q L G K O, .j35 E Q L I K O, .j35 E Q L I M O, .j35 E Q M F G I, .j35 E Q M F G L, .j35 E Q M F K O,
  .j35 E Q M G K O, .j35 E Q M I K O, .j35 E Q O F G I, .j35 E Q O F I K, .j35 E Q O F I M, .j35 E Q O F L M, .j44 E R I K F J, .j44 E R I O F G
]
private def spF34 : List (OrigSpec) := [
  .j44 E R I O G J, .j44 E R I O J M, .j44 E R L O F G, .j44 E R L Q F G, .j35 E R L F G I, .j35 E R O F G I, .j44 E S L O G R, .j44 E S M O L Q,
  .j35 E S I F G I, .j35 E S I F G Q, .j35 E S I G L M, .j35 E S I G L Q, .j35 E S I L M Q, .j35 E S I M Q R, .j35 E S L F G I, .j35 E S L F G O,
  .j35 E S L F G Q, .j35 E S L G K R, .j35 E S L G O R, .j35 E S L I L M, .j35 E S L I L Q, .j35 E S L I M O, .j35 E S L I M Q, .j35 E S L I O R,
  .j35 E S L I Q R, .j35 E S L O Q R, .j35 E S M F G Q, .j35 E S M I L Q, .j35 E S Q F G M, .j35 E S Q I L M, .j35 E S Q I L Q, .j35 E S Q L O R
]
private def spF35 : List (OrigSpec) := [
  .j35 E S Q M Q R, .j35 E T I L M Q, .j35 E T I L M S, .j35 E T I L Q S, .j35 E T L I M O, .j35 E T L I M Q, .j35 E T L I M S, .j35 E T L I O S,
  .j35 E T L I Q S, .j35 E T M I Q S, .j35 E T Q I M S, .j35 E T S I L Q, .j35 E T S I L R, .j44 F M G L J K, .j44 F M I L J K, .j44 F O G L K M,
  .j44 F O I L J M, .j44 F O I L K M, .j44 F Q G K J M, .j44 F Q G L J O, .j44 F Q G L K M, .j44 F Q G M J O, .j44 F Q G M K O, .j44 F Q G O J M,
  .j44 F Q I L J M, .j44 F Q L O I M, .j44 F R G K J M, .j44 F R I L J M, .j44 F S G K K R, .j44 F S G L K R, .j44 F S L Q K R, .j44 G M I L J K
]
private def spF36 : List (OrigSpec) := [
  .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M, .j44 G Q I L J M, .j44 G Q I L J O, .j44 G Q I L K O, .j44 G Q I M K O, .j44 G Q I O J M,
  .j44 G Q I O K M, .j44 G Q K M J O, .j44 G Q L M K O, .j35 G Q I J K L, .j35 G Q I K M O, .j44 G R I L J M, .j44 G R I L K Q, .j44 G R I O J M,
  .j44 G R I O K M, .j44 G R I Q J M, .j44 G R K M J Q, .j44 G R K M O Q, .j44 G R K O J M, .j44 G R K Q J M, .j44 G R L M K Q, .j44 G R L M O Q,
  .j44 G R L O J M, .j44 G R L Q J M, .j44 G S I K M R, .j44 G S I L J O, .j44 G S I L J R, .j44 G S I L K O, .j44 G S I L K R, .j44 G S I L Q R
]
private def spF37 : List (OrigSpec) := [
  .j44 G S I M J R, .j44 G S I M K R, .j44 G S I O J R, .j44 G S I O K Q, .j44 G S I O K R, .j44 G S I Q K R, .j44 G S K M J R, .j44 G S K O J Q,
  .j44 G S K Q J R, .j44 G S K Q M R, .j44 G S L M K R, .j44 G S L O K R, .j44 G S L O Q R, .j44 G S L Q K R, .j44 G S L Q O R, .j44 G S M O K R,
  .j44 G S M O Q R, .j44 G S M Q K R, .j44 G S M Q O R, .j35 G S I K M Q, .j35 G S I K O Q, .j35 G S I K Q R, .j35 G S I L M Q, .j35 G S I M O R,
  .j35 G S I M Q R, .j35 G S I O Q R, .j35 G S L K M Q, .j35 G S L K O Q, .j35 G S L M O R, .j35 G S L O Q R, .j44 G T M O R S, .j44 G T M Q O R
]
private def spF38 : List (OrigSpec) := [
  .j44 G T M S O R, .j44 G T O Q R S, .j44 G T O S Q R, .j44 G T Q S O R, .j35 G T I L M Q, .j35 G T I L M S, .j35 G T I L Q S, .j35 I O L J K L,
  .j44 I Q L M K O, .j44 I Q L O J K, .j44 I Q L O K M, .j35 I Q L J K M, .j35 I Q L K M O, .j44 I R K O L Q, .j44 I R L M K Q, .j44 I R L O J M,
  .j44 I R L O K M, .j44 I R L O K Q, .j44 I R L Q J M, .j44 I R L Q K M, .j44 I S L M K O, .j44 I S L M K Q, .j44 I S L M K R, .j44 I S L M Q R,
  .j44 I S L O K Q, .j44 I S L O K R, .j44 I S L O Q R, .j44 I S L Q J R, .j44 I S L Q K M, .j44 I S L Q K R, .j44 I S M O K R, .j44 I S M Q O R
]
private def spF39 : List (OrigSpec) := [
  .j35 I S L J M R, .j35 I S L J O Q, .j35 I S L J Q R, .j35 I S L K M O, .j35 I S L K M Q, .j35 I S L K M R, .j35 I S L K O Q, .j35 I S L K Q R,
  .j35 I S L M O R, .j35 I S L M Q R, .j35 I S L O Q R, .j35 I S Q K M R, .j44 I T L M O S, .j44 I T L O M O, .j44 I T L O M S, .j44 I T L O R S,
  .j44 I T L Q M O, .j44 I T L Q M S, .j44 I T L S J M, .j44 I T L S O R, .j44 I T L S Q R, .j44 I T Q S O R, .j35 I T L J R S, .j35 I T L K M O,
  .j35 I T L K M Q, .j35 I T L K M S, .j35 I T L K O Q, .j35 I T L K O S, .j35 I T L K Q S, .j35 I T L M O S, .j35 I T L M Q S, .j35 I T L O R S
]
private def spF40 : List (OrigSpec) := [
  .j35 I T L Q R S, .j35 I T M L Q S, .j35 I T Q L M S, .j35 I T S L M Q, .j35 I T S L M R, .j35 I T S L Q R, .j44 J R K O K L, .j44 J R K O M Q,
  .j44 J R K O O Q, .j44 J S K O Q R, .j44 J S K Q Q R, .j44 J S L M Q R, .j44 J S L O Q R, .j44 J S M O Q R, .j44 J T O S Q R, .j44 K S L M O Q,
  .j44 K S L M Q R, .j44 K S L O Q R, .j44 K S L Q M R, .j44 K S M O Q R, .j35 L S M O Q R, .j35 L S O M Q R, .j35 L S Q M O R, .j44 L T Q S O R,
  .j35 L T M O R S, .j35 L T O Q R S, .j35 L T Q M O R, .j35 L T Q O R S, .j35 L T S M O R, .j35 L T S O Q R, .j35 M S R O Q R, .j44 M T O Q R S
]
private def spF41 : List (OrigSpec) := [
  .j44 M T O S Q R, .j44 M T Q S O R, .j35 M T O Q R S, .j35 M T Q O R S, .j35 M T S O Q R
]

private def origSpecsF : SpecTree := .node (.node (.node (.node (.node (.leaf spF0) (.leaf spF1)) (.node (.leaf spF2) (.node (.leaf spF3) (.leaf spF4)))) (.node (.node (.leaf spF5) (.leaf spF6)) (.node (.leaf spF7) (.node (.leaf spF8) (.leaf spF9))))) (.node (.node (.node (.leaf spF10) (.leaf spF11)) (.node (.leaf spF12) (.node (.leaf spF13) (.leaf spF14)))) (.node (.node (.leaf spF15) (.node (.leaf spF16) (.leaf spF17))) (.node (.leaf spF18) (.node (.leaf spF19) (.leaf spF20)))))) (.node (.node (.node (.node (.leaf spF21) (.leaf spF22)) (.node (.leaf spF23) (.node (.leaf spF24) (.leaf spF25)))) (.node (.node (.leaf spF26) (.leaf spF27)) (.node (.leaf spF28) (.node (.leaf spF29) (.leaf spF30))))) (.node (.node (.node (.leaf spF31) (.leaf spF32)) (.node (.leaf spF33) (.node (.leaf spF34) (.leaf spF35)))) (.node (.node (.leaf spF36) (.node (.leaf spF37) (.leaf spF38))) (.node (.leaf spF39) (.node (.leaf spF40) (.leaf spF41))))))

private def rsF0 : List (List Lit × List Cid) := [
  ([P M O S,N M O Q,N I L T,P O S T],[k A A E,k A A T,k A B A,k G A S,k D B D,k B S O,k E E T,k F A K]), ([P M O T,N E L M,N G Q R,N L O Q,P I M O,N M O Q],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k B O M,k B S F,k F T S,k B M T,k B O R,k B R I,k D T O,k D L M,k G A K,k B T S,k E R B,k F A M,k D M B,k A D S,k F E D,k B K I,k D M M,k B B D,k D D B,k D D O,k E R A,k F J G]),
  ([P E L O,N E L Q,N G I Q,P G I L,N D F J,P R S T,P D E L],[k A A G,k A A I,k A A K,k A A O,k A A T,k A B A,k A E J,k D D K,k D M B,k D M K,k B B D,k G A A,k G D M,k F G I,k D M M,k F G F,k A L S,k B K J,k A L R]), ([N E L M,N G I M,N G I Q,P R S T,N B O Q,N L O Q,N M O Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k B S O,k B O M,k B S F,k B M T,k B O R,k B R I,k F R O,k D T O,k D L M,k G B B,k A L Q,k A L O,k G E J,k G E E,k B S R,k D A A,k E R B,k F A M,k E O Q,k A D S,k G E K,k F E D,k F E J,k B K I,k E R A,k D M M,k D D B,k B B D]),
  ([P B E L,P E L M,P R S T,N B O Q,N G L M,P L M O],[k A A G,k E O S,k D R F,k B T J,k G E E]), ([N M Q R,N D F I,N E O Q,N G I M,N K M Q],[k A A L,k A A Q,k A A T,k A B A,k B S R,k D A A,k B M T,k A F J,k E R E,k F F R]),
  ([N G I M,N E O Q,P R S T,N B O Q,N L O Q,N M O Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k B S O,k D B D,k B R E,k B S F,k B T O,k B S T,k F R O,k A F J,k F F O,k A K S,k D T O,k D K Q,k E A G,k G E L,k G B B,k D L O,k G E M,k E Q K,k E L J,k B E K,k B B O,k E L D,k B L A,k G E O,k E K I,k A R I,k G E E,k B G D,k E B R]), ([P M Q R,P B D F,P A B D,P L M O,P E L M,P R S T],[k A A G,k A A I,k A A T,k A B A,k E F A,k G E E,k F A S,k A F J,k D J K,k A F S,k E I Q,k E D G,k B L L]),
  ([P O Q R,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k D K Q,k D S L,k E F J,k E G G,k E G I,k B M T,k B S T,k D K R,k F F O,k B R E,k B S F,k D B D,k G E Q,k E A G,k E Q G,k A I M,k D T O,k F A K,k E A O,k G B B,k D L O,k G E M,k B M E,k E Q K,k E Q Q,k E L F,k B E K,k B B F,k G E R,k B T J,k E K J,k F F S,k E I Q,k E R F]), ([P G I M,P D G I,P B D F,N D G J,P G I L,P L M O,P E L M,N O Q R],[k A A T,k A B A,k D T Q,k E T Q,k B T R,k D J I,k D R D,k E D E,k E L F,k E R F,k B B F,k E I Q]),
  ([N M O Q,N K M R,N O Q T,P R S T],[k A A L,k D A Q,k G E A,k A R Q,k D A D]), ([P L M O,P B D F,P R S T,P E L M,N D E L],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k A I D,k E E S,k B M T,k B S T,k A F J,k D T J,k A T B,k D A F,k A G K,k E F E,k E A G,k E Q Q,k B S A,k B S B,k E E Q,k B R F,k B S G,k F S B,k A Q A,k D M M,k D T L,k D T O,k E A A,k B D E,k G A O,k B M D,k G F A,k G E T,k D J I,k F R R,k B S Q,k E I T,k B T T,k E B Q,k E R E]),
  ([N D F G,N F G O,N M Q S,N G M O,P M Q T],[k A A O,k A B A,k B K G,k B K B,k F Q E,k E B B]), ([P D F G,N L M O,P L M Q,P M Q T,P B D F,N B E L],[k A A T,k E L B,k D M S,k B Q Q,k F R G]),
  ([P B D F,P E L M,P L M Q,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k B B A,k D L Q,k B M T,k B S T,k D K R,k D T J,k A T B,k D A F,k B A T,k G F B,k E Q Q,k E Q G,k B S B,k E F B,k D B E,k A Q A,k E F K,k G E F,k E A A,k D J M,k D R I,k E D J,k G F E,k B L K,k G F D,k E I Q,k F A O,k B B F,k E E G,k B S D,k D T O,k E L F,k G B A,k B M D]), ([P E L M,P L M Q,P R S T],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k A I F,k G F F,k D L Q,k B R I,k B S T,k A I E,k E Q O,k E A G,k B B D,k B E K,k D D Q,k E Q K,k B S G,k E F E,k A I B,k A I D,k B J K,k B S D,k G E F,k E E G,k F J D,k B I O,k D D G])
]
private def rsF1 : List (List Lit × List Cid) := [
  ([P I L M,P D E L,N B D F,P L M Q,P M Q T],[k A A B,k A A K,k A A L,k A A Q,k D K F,k D T F,k B R I,k E J E,k E Q S,k B B D]), ([N L M O,N B D F,N M Q R,P R S T],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k D B E,k D B G,k A Q G,k B R I,k B S T,k G E F,k G F G,k E A G,k B F S,k B J E,k F A K,k B E K,k A B S,k G F I,k B S R,k D O O,k B O L,k B S D,k D S R,k G A L,k D A A,k E R K,k B B D,k D D B,k D D O,k B I Q,k F J I]),
  ([P G I L,N E I M,N M O R,P A B D,P M O Q],[k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k B M T,k D T L,k E T S,k F R R,k D D B,k B T T,k E R A]), ([N D E L,N G K M,P A B D,P L Q T,N E L O,N G I L,P K O Q,P D F G],[k A A B,k A A I,k A A K,k A A L,k A A Q,k B L R,k B O D,k B S T,k D B T,k A M A,k B I A,k A L T,k E Q L,k B Q M,k E R O,k F A R,k F L I,k B E R,k D J E,k E G R]),
  ([N G I L,P A B D,P D F G,N M O R,P R S T,N I L M],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A B A,k G E S,k B O B,k B S G,k B S T,k D A F,k D B T,k E F E,k G D Q,k A M A,k F L A,k A L T,k B T T,k F D B,k F L D,k B I A,k G F L,k D D L,k F F E,k B Q M,k E Q D,k E T T,k D D B]), ([P A B D,N M O R,P I M O,P R S T,P D F G,N I L M],[k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k G F M,k A B D,k A O O,k A F J,k D A F,k D S R,k E Q K,k E T S,k A F I,k G A O,k G B A,k D D K,k D D L,k D D B,k D E O,k F B L,k F F F,k E Q D,k B Q M,k F F E,k B F J,k F M B,k G F A,k F F G,k G F K]),
  ([N B D F,P D F G,P R S T,N M Q R],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k G F J,k D B G,k B O R,k B R I,k B S T,k A O F,k D S O,k A F J,k A T B,k B T O,k D A F,k A Q I,k E G E,k G F G,k D L M,k A M A,k D T B,k B S A,k A F I,k B S B,k F A K,k A L T,k A Q A,k B S Q,k D T A,k G F O,k B B D,k A D S,k E Q O,k F A A,k F A M,k D L T,k B T T,k F D B,k E Q E,k D L D,k D L F,k D L G,k D L K,k F R R,k G A O,k G B A,k D A O,k G E A,k F B K,k B O Q,k B R J,k A O L,k F G D,k F M A,k G A J,k B D B,k B Q G,k F G B,k B G R,k D G Q,k D G S,k F L I,k B O G]), ([P K M O,P B D F,P I L Q,P L Q T,N E I L,N E G K,N G I L],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k B O D,k F L D,k B R I,k D K R,k B I A,k F A E,k A J Q,k F A A,k A J D,k A J O,k B B S,k B G L,k E G O,k F A Q,k D G A,k B L J,k E L O]),
  ([N M O R,N D I L,N K M O],[k A A E,k A A I,k A A L,k A A Q,k B T T,k D B E,k B M T,k A Q I,k E R I]), ([P D F G,N M Q R,P R S T],[k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A T,k G E S,k G F Q,k D B G,k B S T,k D A F,k D M M,k D M S,k E K L,k E K M,k A M A,k B S G,k A L T,k G D Q,k D M T,k B Q M,k F L I,k D O L,k D Q Q,k F A R,k G F R,k G F S,k E G E,k G E F,k B M Q,k F R G,k D S B,k B Q Q,k E L M]),
  ([P M O R,P L M Q,P I M Q,N D F G,P R S T],[k A A G,k A A O,k A A T,k A B A,k G F G,k B B A,k E F K,k E F S,k E G E,k G E F,k A F J,k B A T,k F B E,k E B S,k B D G,k G F D,k B K R,k E F R,k G A T,k B R D,k D I M]), ([N G I L,N D F G,N M O R,P R S T],[k A A B,k A A E,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k D B E,k B S G,k B S T,k A F J,k D A F,k A Q I,k E F E,k G D Q,k A M A,k E A G,k F L A,k A L T,k A E Q,k B E K,k B J L,k B T T,k A E O,k F L B,k F D B,k F L D,k D A O,k B J M,k F R R,k E A K,k E T T,k E B M,k B M L,k D J E,k D Q Q,k B K O,k E K S,k E G Q,k B B F]),
  ([P K M O,N I O R,N D F G,N O Q T,P R S T,N B E F,N I L Q],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k D A G,k E G A,k B M T,k B S T,k A O R,k F R R,k A D R,k A F J,k G G B,k E Q I,k E A G,k A Q B,k D A O,k G F A,k A I O,k A E Q,k B E K,k B J L,k A Q A,k F S B,k F S F,k A E O,k E A A,k E F E,k E F F,k A L M,k F M A,k F M B,k F D B,k F F B,k A L L,k B L D,k B I A,k B K T,k B K G,k F B R,k F F E,k D E E,k F F A,k B B K,k B M L,k B B F,k F R D,k E K S,k B K J,k D F A,k F G A]), ([N M Q R,P R S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k G F T,k D B G,k B G I,k B M T,k B R I,k B S T,k D K R,k D T J,k A T B,k B T O,k D A F,k G F G,k E A G,k B S A,k B S B,k F A K,k B D E,k A Q A,k B S R,k A B J,k E A A,k G G A,k B S Q,k G G B,k D O R,k D T L,k D T O,k G A O,k G B A,k G B B,k A L M,k G G D,k A L L,k A L O,k B T G,k B T T,k D B M,k B K G,k B K I,k F A L,k E L R,k E R B,k E R D,k F A M,k A J G,k D I F,k E B A,k B B K,k A M L,k F F A,k D F K,k G A B,k G D Q,k F Q T,k F G E,k B K J]),
  ([P R S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G E S,k G G E,k B S T,k D T J,k D A F,k E F I,k E F T,k E G F,k E A G,k B S A,k B T D,k F F M,k F R L,k D T K,k B S G,k G D L,k A Q M,k A Q L,k D T T,k F L J,k B O G,k B Q M,k A F L,k E T T,k F F K,k D J B,k D L B,k B L J,k E Q D,k E I E,k B D E]), ([P E L Q,P L Q R,P B D F,N D G J,P D G K,P K O Q],[k A A B,k A A G,k A A K,k A A Q,k A A T,k A B A,k A F E,k D J S,k D R Q,k D K R,k A F G,k E Q J,k E Q G,k A F F,k A L T,k E D M,k E L G,k B B F,k E I Q,k E I S,k E S M,k B F I])
]
private def rsF2 : List (List Lit × List Cid) := [
  ([P L Q R,P I L M,P A D F,P K O Q,P E I L,P B D F,P E F K,N D G J,P D G K],[k A A E,k A A G,k A A I,k A A K,k A A Q,k A A S,k A A T,k A B A,k G G G,k A Q I,k D L B,k D T J,k F F D,k B R Q,k B S A,k B L J,k F F F,k E I K,k A E E,k E K R,k D G K,k B J B,k D E R,k E O L,k E G T]), ([P B E I,P I L M,P K O Q,P E F K,P E I L,P A D F,P I L Q],[k A A E,k A A G,k A A Q,k D Q K,k D Q L,k E M A,k E M F,k E O O,k B R Q,k D B G,k D G M,k D R S,k A B G,k F F K,k E I K,k B L J]),
  ([P D F K,P E L M,P K O Q,P A D F,N B E I,P B D F],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k E K R,k B R I,k A F J,k D T J,k A J Q,k B S A,k A J O,k E B F,k F F M,k E J A,k E L E,k A F D,k A B L,k E G L,k D K A,k D F E,k D B G]), ([P M Q R,P E L M,P B D F,N D G J,P D G K,P K O Q,P E M Q,P E F M],[k A A E,k A A G,k A A Q,k D K A,k D R S,k E D Q,k E F A,k A B L,k A D L,k B O A,k B T D,k E L G,k B B F,k E I S,k E J G,k B F I,k E S Q]),
  ([P I L M,N D G J,P D G K,P A D F,P B D F,P E I L,P K O Q,P E F M,P E F K,N G I L,P F G O],[k A A E,k A A I,k A A Q,k A A T,k A B A,k A G J,k G G I,k A Q I,k A F J,k A G I,k B S K,k B T B,k G G J,k G G K,k B L J,k F F K,k G G L,k D B G,k D I T,k E B J,k B K Q,k E G L,k E G Q,k D F E,k B B F,k E L G]), ([N D F K,P M O R,P E F K,N J K M,P E I L,P L Q S,P L M R,N G I L,P B D F,N D G J,P D G K,P K O Q,N K M R],[k A A L,k A A Q,k B L G,k B L J,k D A I,k F F D,k G G G,k A T I,k B S K,k D A A,k E E L,k E D D,k G E D]),
  ([P I L Q,P A D F,P D F I,P L S T,P B E L,P L Q S,P E I L],[k D Q O,k F I G,k E G L,k D F L]), ([N D F G,N K M O,P D G K,P K O Q,N G I L,P E F K,P E I L,P E F M,N G O R],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k B K G,k A S S,k B R I,k B S T,k D A I,k A F J,k D K R,k D T J,k F B D,k A J Q,k E A G,k B S A,k A J O,k A E Q,k B D E,k B E K,k E B F,k A E O,k A B J,k G G M,k B S D,k B S E,k F L A,k B T T,k D K L,k G D J,k G D R,k E J L,k G G O,k B J B,k A F D,k E I K,k E J A,k E L E,k E L O,k G G Q,k B S K,k D G K,k D J S,k E O L,k E O M,k F F F,k E G T,k E I A,k E K R,k D G B,k E J K,k F T L,k F A T]),
  ([N I L Q,N K M O,N G I L,P F G K,P K O Q],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k B S K,k F L I,k A S F,k A T D,k B O R,k B S T,k A F O,k D T J,k A M G,k A M R,k B M L,k B O G,k A S E,k D L M,k A M A,k E A G,k B S A,k A M Q,k A L T,k B Q E,k D L A,k E T T,k F L G,k B I F,k B R K,k A F Q,k G G R,k D M T,k E Q L,k D M D,k F F F,k E Q D,k D D B,k D L B,k D L E,k B B D,k B S D,k F L A,k A D S,k B T T,k D S I,k F T L,k E M D,k F B A]), ([N K M O,P F G K,P K O Q,N G I L],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G S,k B S T,k A F O,k D T J,k E A K,k A M A,k A F M,k B S A,k A M G,k A M R,k B M L,k A L T,k A M Q,k D L A,k E A J,k E T T,k B I F,k A G M,k D L D,k A F Q,k A G L,k G G R,k E Q D,k E Q L,k F F M,k A E K,k D M E,k D B K,k D M L,k F J B,k D B G,k D L Q,k F A L,k F B J,k B T G,k G D J]),
  ([P D F G,N D E I,P L O Q,P K M O,P F G K],[k A A B,k A A K,k A A L,k A A Q,k A A S,k E Q D,k B S T,k F D B,k A M A,k D L T,k A L T,k E Q L]), ([P B E I,P M O Q,P K M O,P A D F,N F K M,N K L Q,P M R S,P I L Q,P E I L],[k A A K,k A A S,k D E S,k D Q O,k D L D,k D Q E,k G D E,k A E E,k B L G,k B J A,k E G T,k D R A]),
  ([P I L Q,P K M O,N O Q R,N G K O,N G I L,P F G K],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k A Q R,k F R K,k B M L,k B S T,k A F J,k A F O,k A S M,k A M A,k E A G,k A Q I,k A L T,k E A J,k E T T,k D L D,k G I A,k A E Q,k B D E,k B E K,k B J L,k A E O,k F L B,k F M G,k D A O,k D B A,k E D B,k E E D,k G I B,k E K R,k E K S,k B L G,k B B F,k G D E,k D J D,k E B L,k E G Q,k B K O]), ([P F G K,P K O Q,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k G G F,k G G T,k B S F,k A T D,k B S T,k A O F,k E A K,k A M A,k E A G,k G I D,k A L T,k B S K,k F R R,k E T T,k D A O,k F L B,k B E A,k B J L,k B Q A,k E I M,k D M T,k G I A,k D G K,k D D B,k D L E,k B B E,k E G S,k F T B,k E O K,k B R S,k E T L]),
  ([P B E I,P K M R,P I L Q,P D F G,N B E G,P A D E,P L O R,P E I L,P K O Q],[k A A B,k A A L,k A A O,k A A Q,k A A S,k A A T,k G G F,k D E S,k D I A,k D Q O,k A T Q,k B R I,k B S T,k D Q G,k A E M,k A B B,k B B M,k E G J,k A T O,k E Q E,k E D T,k D Q R,k B B D,k B D I,k G D E,k D O E,k D B A,k F K Q]), ([P D F J,P K M O,P L O Q,N D E I],[k A A B,k A A K,k A A L,k A A Q,k A A S,k B R I,k E Q E,k E Q O,k F D B,k D L T])
]
private def rsF3 : List (List Lit × List Cid) := [
  ([P K M O,P E I L,P K O Q,N G I L],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k G G F,k G I E,k B L R,k B S F,k B S G,k F L D,k A S F,k B S T,k B Q M,k A J E,k B E B,k B J M,k B Q K,k A S E,k F L I,k D L D,k A D T,k E G M,k G I G,k B I A,k D Q A,k G I F,k E K M,k B B D,k B E M,k A I T,k F L B,k A S G,k D B A,k F T I,k F T Q,k A G Q,k D K D,k A G T,k F L Q,k D D T,k G D E,k E T B,k D J D,k B E R,k E G R]), ([N M O R,N F I L,N K M O],[k A A E,k A A I,k A A L,k A A Q,k B T T,k D B E,k B R I,k A Q I,k F J T]),
  ([P L M O,P D K M,P M Q S,P A B D,P I L Q,P E I L,N G I L,P M O R],[k A A G,k A A K,k A A L,k A A Q,k A T F,k E E E,k E E K,k B S T,k D A I,k A T I,k F L A,k G D O,k D A A,k F J Q,k E T O,k D E B]), ([P L Q S,P D F G,P A B D,N G I L,P K O Q,P E I L],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k G I E,k G I I,k B L R,k D A I,k A E M,k B Q M,k F L I,k D J D,k D T E,k E E L,k F I Q,k F I T,k E G R,k G I J,k D D R,k D D T,k G E D,k E R J,k E T B,k F L J,k A D F,k B F E,k G I K,k A Q G,k B R D,k B D T,k E E F,k E E M,k D B G]),
  ([P M Q S,P E I M,P E I Q,P Q S T,P G K O,P K O Q,P A B D,P D F G,N D E G,P I L M],[k A A D,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k E E O,k B G Q,k A B D,k A S F,k F L J,k D A M,k D E Q,k E R J,k D D Q,k D D S,k F F I,k F F L,k F J M,k B F K,k F O I]), ([P D E Q,P I M S,P E I M,P I L M,P E I L,P A B D,P Q S T],[k A A E,k A A K,k D D T,k D E A,k F I S,k F J O,k D B J]),
  ([P G K R,N L M O,P D F G,P L M Q,P D G L,P E I M,P I L M,P E I L,P A B D,P Q S T,N L Q S,N G I M],[k A A L,k A A Q,k G G F,k A S F,k D A M,k F O D,k F O S,k G I O,k E T A,k E T D,k B Q Q]), ([P M O R,P D F G,P K O Q,P E I L,P A B D,N G I L],[k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A G D,k G I E,k G I L,k A L B,k B L R,k B S G,k A B D,k D A I,k D D A,k B Q M,k B S L,k G D J,k A L A,k G D K,k A G M,k D E S,k A Q G,k B S D,k A G L,k B F R,k D D L,k G I M,k D B I,k A Q J,k D I T,k D S T,k E G R,k B F A,k G I Q,k B E T,k E R O,k E T B,k F J A,k D D T]),
  ([N M O R,N K M O,N G I L],[k A A E,k A A I,k A A L,k A A Q,k B T T,k D B E,k B S T,k A Q I,k F L A]), ([N I L M,P G K M,P M O R,P I L Q,P E I L,N G I L],[k A A G,k A A L,k A A O,k A A Q,k A A T,k A B A,k B S D,k B S E,k E E K,k B S T,k D A I,k G D J,k A T I,k F L A,k G D O,k G D R,k E E L,k D A A,k A R E,k G E D,k A R F,k F Q F,k E A F]),
  ([N Q S T,P I L M,P G K O,P K O Q,P E I L,P I L Q,P M O R,P L O R],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k A G J,k A G M,k B E J,k B S T,k D A I,k A F J,k A G L,k E A G,k G D K,k G E D,k A R D,k D M E,k D Q O,k E B L,k F I Q,k E E F,k E I I,k B K Q,k D B G,k E E M,k F L J,k A I S,k D T S,k A I R,k A Q K,k D B J,k D I J,k E R J,k B D E,k B E K,k E G L,k E L S,k D F M]), ([N D F G,N F M Q,N G L O,P D G I,P G I M,P M Q R,N L Q S,N F G K],[k A A G,k A A L,k A A Q,k A B A,k G G F,k B K A,k B E L,k B J R,k A S F,k B S T,k D A M,k E Q F,k F O S,k F F J,k D K A,k D R S,k E J I,k E L T,k B D K,k B B F,k E S O,k E J G]),
  ([P M Q S,P E I L,P K O Q,N G I L],[k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G I E,k G I I,k A L B,k B L R,k B S G,k B R I,k A F J,k B Q M,k B Q I,k G I S,k A L A,k F L I,k A G M,k D L D,k G I T,k A D T,k A G J,k E E F,k G J A,k A G A,k D B G,k E E L,k E E O,k E D R,k F L J,k G J B,k D M O,k E R J,k G I M,k D M J,k B B D,k F F L,k E Q B]), ([P D F G,P E I L,P K O Q,N G I L],[k A A B,k A A E,k A A K,k A A L,k A A Q,k A A T,k G I E,k G I I,k G J D,k B R I,k B Q M,k B Q I,k G I S,k D B I,k F L I,k G I R,k G I T,k A G J,k D Q L,k A G I,k E K M,k D L Q,k B B D,k E Q O]),
  ([P E I L,P K O Q,N G I L],[k A A B,k A A E,k A A I,k A A L,k A A Q,k A A T,k A B A,k G G F,k G I E,k G I I,k G J D,k G J E,k A S F,k B M T,k B S T,k D A I,k A F J,k B Q M,k B Q I,k G I S,k D B I,k B D F,k B E L,k B J R,k D A M,k E Q I,k E Q F,k F L I,k G E D,k E A Q,k G I T,k E E L,k F O O,k A Q I,k D I T,k D Q L,k E B J,k F O S,k F I S,k B M M,k B K Q,k E G L,k E G Q,k D F O,k B B F,k E O F]), ([N L Q S,P I L M,P G K R,P F G L,P G O R,P F G M,N E F J,P D E I,P B E I,P L O R],[k A A E,k A A G,k A A K,k A A L,k A A O,k A A Q,k A B A,k G G F,k F O T,k A S F,k D A I,k D O S,k F E K,k F F J,k D A M,k G D K,k B B K,k A D K,k D L L,k D F O,k F I R,k F J B,k F R B,k D B G,k G B E,k E A Q,k F O O])
]
private def rsF4 : List (List Lit × List Cid) := [
  ([P Q S T,P M Q S,P K O Q,P G K O,P D E I,P F G L,P I L M,P I L Q,P L Q S],[k A A K,k A B A,k E F R,k G B D,k F L O,k D L J,k F A J]), ([P G L M,P G Q S,N D F G,N Q S T,N E F K,P K O Q,P D E I,P F G L],[k A A E,k A A L,k A A Q,k A B A,k A S F,k B M T,k A D R,k A F L,k D I S,k E A R,k F A J,k A S E,k B D A,k E I D,k D B J,k G D A,k A E I,k B D M,k D B B,k D I J,k E S L,k F I O]),
  ([P I L M,N D F G,P D E I,P K O Q,P G K O,N E F K,P G O R,P I L Q,P G K R,P I L S,N E F J,P B E I,P L O R,P M R T,N G I O],[k A A G,k A A I,k A A L,k A A Q,k A B A,k G G F,k A L A,k A Q F,k A S F,k D A I,k A D R,k A F K,k B A Q,k B K A,k A L F,k D A M,k B B T,k B K B,k E B D,k G J G,k A R B,k D I D,k F E L,k F Q D,k F R A,k G J I,k F R F,k G J J,k F L O,k E F Q,k G B F,k A O E,k D I E,k B K I,k F G M]), ([N D F G,P M O R,P K O Q,N G I L],[k A A B,k A A I,k A A L,k A A O,k A A Q,k A B A,k G G F,k G I E,k G J F,k A L B,k B S G,k A S F,k B M T,k B R I,k D A I,k A E S,k B J O,k B J R,k B F Q,k B I O,k F A O,k D A M,k E Q I,k F A A,k B A I,k B L J,k F L I,k B K G,k F M T,k B A G,k F A Q,k G J K,k B O L,k F A F,k G D R,k B K B,k E A T,k F Q R]),
  ([N I L M,P F G L,P K O Q,N Q S T,P M O R,N G I L],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A T,k A B A,k B S D,k G I E,k G J F,k G J L,k A S T,k B O R,k B R I,k D A I,k D K R,k B Q M,k F A F,k B Q K,k F A G,k F A A,k G D R,k G E D,k B G K,k D T D,k A L D,k F Q O,k F Q Q,k D A A,k D B B,k F Q L,k F K I]), ([P L M Q,P F G L,P D E I,N D F J,P D F G,P M Q S,P I L M],[k A A I,k A A K,k D K E,k D S A,k A Q I,k E L M,k B B D,k D D F,k E J E,k F G R,k B J E]),
  ([P F G L,N Q S T,P K O Q,P M O R,N G I L],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A B A,k G I E,k G J F,k G J L,k G J M,k B O R,k B R I,k D A I,k B Q M,k B I O,k D L M,k F A A,k G E D,k A D S,k G J O,k F L O,k D O A,k F A J,k B B D,k D D D]), ([P B D F,P M Q R,P D F G,N Q S T,P F J O,P K O Q,P G K O],[k A A G,k A A T,k D M O,k D M R,k F L J,k F Q G,k F Q L,k D S G,k D B B,k E M B,k F K I]),
  ([P A B D,N F G L,P F J O,N Q S T,P L Q S,P K O Q,N G L O,P D E I],[k A A I,k A A K,k A A Q,k A A T,k A B A,k D D F,k A I Q,k F G L,k B O D,k G I E,k D B T,k B Q M,k B I E,k F Q G,k F G Q,k D B B,k F K F]), ([N Q S T,P M O R,P K O Q,N G I L],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G I E,k G J F,k G J L,k G J Q,k A L B,k B S G,k A S T,k B O R,k B R I,k D A I,k D K R,k B Q M,k B I O,k A L A,k B Q K,k D L M,k F A A,k G D K,k G E D,k A D S,k B G K,k G J S,k B B D,k D M R,k G J R,k F Q F,k D B G,k D A A,k F Q J,k F J S]),
  ([P B D F,P K M Q,N F G L,N K M R,P Q S T,P L Q S,N B I L,P D F G],[k A A B,k A A L,k A A Q,k A A T,k B R I,k D M S,k A J Q,k F R J,k A J O,k F K G,k E L O,k B L G]), ([N I L M,N M Q R,N F G L,P K O Q,P M O R,N G I L],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k B S D,k G I E,k G J F,k G J L,k G J T,k A S T,k B M T,k B O R,k B R I,k E F L,k G D J,k B Q M,k B I M,k A F G,k D L M,k F A G,k F A A,k F L I,k A F F,k D A A,k A D S,k D K J,k D S F,k G K A,k B B D,k D D G,k E J E,k E J F,k F J F,k B F E,k E S G]),
  ([P A B D,P L M Q,P G L M,N G L O,P D E I],[k A A K,k A A T,k A B A,k D D E,k A F J,k F E Q,k A F I,k B I E,k D B T]), ([N B I L,N L M O,P B D F,P L M Q,P Q S T,P D F G,N F G L,N E I L],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k B Q Q,k B R Q,k B B R,k B I O,k A S F,k B M T,k B R I,k D M Q,k D M S,k D K R,k A O B,k A J B,k E L O,k D A M,k F A A,k E Q G,k F R J,k B L J,k B B S,k F A Q,k B G O,k F K R,k F K T,k A O A,k D O D,k A J I,k F O I,k D G E,k D I D,k E O I,k F E O,k B L K]),
  ([N M Q R,N F G L,P K O Q,P M O R,N G I L],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G J F,k G J L,k G J T,k G K B,k D B G,k A L B,k B O D,k B O R,k B R I,k B S T,k D K R,k B D S,k B I O,k A Q I,k A L A,k D L M,k F A A,k F A B,k B Q Q,k A D S,k B B S,k G K D,k B B D,k G K E,k D F R,k A B E,k E G O,k B B M,k B I E,k D Q D]), ([P B D F,P M Q R,P I L Q,P K O Q,P D F G,P G K O],[k A A B,k A A G,k A A L,k A A Q,k A A T,k B R I,k D M O,k D M R,k A J Q,k F L J,k F Q L,k A J O,k A R K,k D S G,k A R I,k E M B,k A R A,k F K J,k B L J,k E L O,k A D O,k D S E,k E O T,k A T I])
]
private def rsF5 : List (List Lit × List Cid) := [
  ([P M Q R,P D F G,P K O Q,P D E I,N D F J,P I L Q,P G K O],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A T,k A B A,k G K G,k B M T,k B B D,k A F G,k D D D,k D D F,k A F F,k F A I,k F G S,k F L J,k A R K,k D K K,k A R I,k E J J,k A R A,k E S J,k B F I,k E J F,k A B O,k D K I,k E K K,k A T I]), ([P A B D,P Q S T,P K O Q,P I L Q,P F G L,N E G K,P D E I],[k A A B,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k D D E,k D D G,k A S F,k B M T,k A F J,k F E K,k D A M,k A F G,k A F I,k A F F,k D B T,k B I D,k F O S,k D K J,k F J F,k E J E,k E J F,k E S I,k B F I]),
  ([P M O R,P K O Q,N G I L],[k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k G G F,k G I E,k G J F,k G J L,k G J T,k B O D,k A S F,k B O R,k B R I,k D K R,k B Q M,k B I O,k D A M,k D L M,k F A A,k F A R,k F L I,k A D S,k B B S,k G K I,k D B G,k G K F,k G K J,k B B D,k D O B,k E L M,k D S F,k F O S,k G D J,k B I D,k B O L,k E G O,k D F R]), ([P K O Q,N G I L],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G I E,k G J F,k G K K,k B O D,k A S F,k B M T,k B O R,k B R I,k B S T,k D K R,k B Q M,k G I S,k A S E,k D L M,k A J Q,k F A A,k E Q G,k F A R,k F L I,k F L D,k A J O,k A D S,k B B S,k B G J,k A F T,k B I A,k B O F,k F K B,k F K D,k D B T,k D G R,k E G O,k A S G,k B G L,k B B D,k F L Q,k D B A,k F A Q,k G D E,k B L J,k D F T,k E L O]),
  ([P D E G,P F K Q,P O Q R,N J K Q,P B D F,P L M S,P F K R,P M O R,N B I Q,N B I L,P A D E],[k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k G G F,k E L L,k A S F,k A D R,k D A M,k D M R,k D M S,k E L M,k E O G,k F Q K,k F K S,k A J F,k A O D,k F Q I,k D G T,k D A K,k B O J,k E G B,k G E G,k B O I,k F R I]), ([P D F G,P M Q T,P B D F,P O Q R,P E G L,P L Q R,P I L Q,P L O Q,N J K Q,P M O R],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k G G F,k A D B,k D K I,k D S E,k E E B,k E E K,k G D G,k A S F,k A T D,k B R I,k B S T,k F R S,k D M R,k E K M,k E L L,k E L M,k E M G,k E M I,k D A M,k A J Q,k F A B,k E M K,k F Q K,k F Q M,k A J J,k A J O,k E K T,k B D L,k B I I,k A J K,k E L O,k B Q L,k A F R,k E J O,k E M J,k B D J,k B L I,k F A R,k E J M,k B B M,k F A Q,k B D R,k B D Q,k F Q I,k F K S,k D A K,k A O D,k G B I,k G D S,k D I L,k D F B,k D I O,k B Q R,k F G O,k E G B,k B M M]),
  ([P I L Q,P B D F,N G I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G K L,k A L B,k A Q O,k A Q R,k B S G,k B S J,k B R I,k B S T,k D A I,k D K R,k A S D,k D A F,k D A G,k A L A,k A J Q,k A M A,k A R M,k A T K,k G D G,k A T M,k A J O,k A L T,k A R L,k D K I,k D S E,k D T G,k E E K,k B B R,k E L O,k E T T,k F A A,k F A O,k D G D,k B L I,k B Q L,k B B S,k F A Q,k F A R,k B G M,k B G O,k G F R,k G F S,k B A I,k G K M,k B A F,k B A G,k B I E,k G K O,k B K A,k B K F,k E A R,k F Q M,k F Q S,k F M K,k E A F,k E A T,k G B G,k G D R,k B E I]), ([P G I S,P I L M,P G K Q,P M R T,P F G L,N G I L],[k A A G,k A A I,k A A L,k A A T,k A B A,k A L D,k G K L,k B S F,k E A F,k E A T,k A S D,k D A F,k G B G,k G D G,k G D S,k E A R,k D A K,k F M J]),
  ([N L M O,N D F G,P G K Q,P M R T,N G I L],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A B A,k B S D,k G K L,k D B D,k B S F,k B M T,k A S D,k D A F,k E Q I,k G D G,k G K R,k F Q I,k F Q M,k D A K,k B K F,k G E G,k F A O,k E E J]), ([N D F G,N F G K,N G I L],[k A A G,k A A I,k A A L,k A A Q,k B J M,k B J Q,k G K L,k B S T,k D A I,k F L D,k D A F,k G I S,k B A I,k B A G,k G K S,k A Q I,k E G B,k F L A,k B T S]),
  ([P E I L,P B E I,N B I L],[k A D J,k A D I]), ([N B I L,P B D F,N G I L,P B D G],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k G G F,k G K L,k G K Q,k A L B,k B G G,k E M G,k E M I,k A S F,k B R I,k B S T,k D K R,k A S D,k D A F,k A D Q,k E O E,k A L A,k D A M,k A J Q,k A M A,k D T I,k E F D,k G D G,k A J O,k A L T,k E L O,k E L Q,k B L I,k B M K,k F B M,k G K T,k A F A,k D E D,k D M R,k E K M,k E L M,k B B J,k F Q M,k G L A,k A D G,k A J K,k B D L,k F A A,k F A Q,k B D J,k B B S,k B G L,k B G M,k B G O,k F K A,k A J F,k F K S,k G F S,k F Q I,k A O D,k F Q K,k G K M,k D A K,k D I L,k B I E,k G D S,k B Q R,k D I O,k E G B,k G E G,k B M M,k E E A]),
  ([N L M O,N G I S,N E G K,P A D E,P B I L,N G I L],[k A A E,k A A G,k A A I,k A A L,k B S D,k G K L,k D B D,k B O D,k B S F,k A S D,k D A F,k G D G,k D F S,k D S D,k E G O,k G E G,k B I B,k D A K,k F Q I]), ([N E I L,P B I L,N G I L,P B D F],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G K L,k G K Q,k B O D,k B O M,k A S F,k B M T,k B O R,k B R I,k B S T,k D K R,k D A F,k A S E,k F A A,k A M A,k E Q G,k D S J,k B B S,k B G J,k A L T,k A F T,k E T T,k F K B,k F K L,k B Q L,k G K T,k A S G,k F A R,k A D B,k D M R,k D B A,k E M O,k G L D,k A Q I,k E G B,k F A G,k B T S,k F L D,k B I A,k B M I,k B M J,k E G O,k E F M,k F T I,k D A S,k D G B,k G D S]),
  ([P D F G,P L S T,N G I L,P E I L,N G O Q,N G K M,P B D F,N B I K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G K L,k E K T,k B S F,k A S F,k B R I,k B S T,k E K M,k D K R,k B A B,k D A F,k B Q K,k B Q L,k D A M,k D O F,k D Q T,k D Q S,k D K M,k F M S,k F M T,k F T I,k F T O,k G B M,k D B A,k B L E,k F K O,k F L S,k B D I,k B G J,k A B J,k F D I,k F D O,k E K B,k E K A,k B G R,k E G J,k D O T]), ([P L S T,N G O Q,N G I L,P I M O,P B D G,P K M O,N J K M,P B D F],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G K L,k G L B,k B S F,k F L D,k A S F,k B S T,k D K R,k D A F,k G L E,k A S E,k E A G,k D K M,k D S J,k E F D,k E M S,k F D B,k G L F,k B D E,k B J L,k B J M,k A B J,k F L B,k A F O,k F B M,k A S G,k F B S,k B M K,k D B A,k E K S,k D Q T,k F O A,k F T I,k F T O,k B K I,k B L G,k F D M,k F D S,k E K A,k E K D,k E G T,k B J A,k E M R])
]
private def rsF6 : List (List Lit × List Cid) := [
  ([N D F G,P I L S,P E I L,P K M O,N F K M,P B D G,N Q R T,N O S T,N G I L,N I L Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k G I I,k G K T,k B G F,k B S F,k D L E,k D A J,k B S T,k D A F,k A D E,k E A L,k E A G,k E F D,k D O J,k B M K,k B D E,k B J L,k F D B,k A E B,k F L B,k F L F,k E K S,k D A R,k D A S,k D E T,k E F M,k B I T,k B L F,k D R B,k E G T]), ([N G I S,P K M O,P B D F,P B D G,N G I L,P I M O,N J K M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G K L,k G K Q,k G L B,k B L R,k B S F,k B S J,k F L D,k B R I,k B S T,k A S D,k D A F,k G L E,k D O F,k A M A,k E F D,k F Q M,k A L T,k G L G,k A T S,k B S M,k G D S,k D A J,k D L E,k D A K,k A D T,k F Q I,k B I A,k A F L,k F B S,k G L I,k D M T,k E K M,k B Q J,k B Q L,k D E T,k E F M,k D Q B,k D A S,k E G J,k F K E,k B D I]),
  ([P L M O,P B D G,N G I L,P B D F],[k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G K L,k G K Q,k G L B,k A Q I,k B O D,k B S F,k B S J,k F L E,k B S T,k D A F,k G L E,k A K T,k F L A,k E F D,k E G B,k B S O,k B T S,k F L D,k G L J,k A L D,k A L E,k D K T,k D M R,k B I A,k B J T,k A F L,k E A T,k F B S,k A T S,k G D S,k G L I]), ([P B D F,N A B D,N G I L],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A T,k A B A,k G K L,k B S F,k B R I,k B S T,k A F J,k D A F,k D O F,k A M A,k E A G,k G D G,k A L T,k A E O,k B B F,k G L B,k G L K,k G L E,k B S D,k A G J,k D F S,k D Q M,k E B K,k A G I,k E K M,k B E G,k B K Q,k B D E,k G K T,k A B F,k E G L,k B B O,k D F F,k E L K]),
  ([P B D G,P D F M,N G I L,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A B A,k G G F,k G K L,k B G E,k B S F,k B O R,k B R I,k B S T,k A O F,k D A F,k A D E,k D L M,k E Q O,k E Q S,k A M A,k D O G,k D S J,k G D G,k A D S,k A L T,k D L R,k D O K,k F A A,k F A M,k B S D,k E G B,k B T S,k F L D,k G I G,k D L E,k E M M,k F O A,k F T F,k F T O,k F D M,k F D O,k A J M,k A J L,k A K A,k B R O,k F M R,k E T G,k B R S,k F T B,k F T I,k B M F,k B O F,k F L B,k D L A,k G B S,k B G T,k B M G,k F D Q]), ([N A B D,N G I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G K L,k G L L,k B S F,k A S F,k B O R,k B R I,k B S T,k D T J,k D A F,k B B D,k B B E,k A S E,k D L M,k E A G,k B R T,k D S J,k G D G,k E Q O,k G L M,k A D S,k B Q E,k D L R,k B B F,k F A A,k F A M,k A E A,k F B G,k E G B,k B T S,k G I G,k D L E,k D L F,k E M M,k F M Q,k F O A,k F T O,k F D M,k F D Q,k B Q S,k B Q F,k G B M,k G B T,k G A Q]),
  ([N K M R,P K M O,P L O Q,N D E I,P A B D,N F K M,N G K M],[k A A B,k A A L,k A A Q,k A B A,k G I G,k B L G,k B Q K,k A R O,k B S T,k G I A,k B L B,k E A G,k A J O,k B E K,k D E F]), ([P K M O,N B D G,N G I L,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G K L,k G L O,k B S F,k B S G,k F L D,k F R K,k A B Q,k A S F,k B R I,k B S T,k A F J,k D A F,k D D B,k B E R,k A S M,k B F J,k A S E,k A J Q,k E A G,k A T K,k E F D,k G I G,k A Q I,k A F L,k A J O,k E E K,k F D B,k A E O,k F B S,k B E Q,k G L Q,k F L B,k F L F,k A S G,k D B A,k F T I,k A G Q,k A G O,k D D M,k E R O,k B Q L,k E Q D,k B E K,k D E F,k B L F,k E F M,k D A S,k G D S,k D J G,k E B O,k E G Q,k B K O]),
  ([P I L M,P B D F,P A B D,P L M S,P E I L],[k A A I,k A A T,k A B A,k D J A,k A F J,k E G Q,k E B K,k B K Q]), ([N I L M,N K M O,N G I L],[k A A G,k A A L,k A A Q,k B S D,k G K L,k B S T,k D A F,k F L A,k E G B,k B T S]),
  ([N B D G,P E I L,N G I L],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A B A,k G G F,k G J F,k G L O,k G L R,k B S F,k B S J,k B G I,k B S T,k D A I,k A S D,k D A F,k A S S,k G L T,k E L A,k A M A,k E A G,k A T R,k E F D,k G D G,k D B R,k A Q I,k A L T,k E E J,k F I F,k G L S,k E E I,k D B D,k D D M,k B E K,k G E G,k E Q L,k D A K,k B Q L,k E R O,k B E S,k F L T,k F M J,k F J R,k E T M,k D E B]), ([P E I L,N G I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k A G D,k G J F,k G L O,k G M A,k B L R,k B S F,k B S I,k B R I,k B S T,k D T J,k D A F,k D D A,k D D B,k D E I,k E G R,k A T O,k A M A,k B R T,k D K M,k E F D,k G D G,k F Q M,k D J F,k A L T,k E J T,k E K E,k D J A,k B I I,k D E J,k E Q E,k B S D,k G L T,k A F R,k B M K,k G L K,k F L D,k E D S,k A M F,k B E M,k B M I,k B M J,k B E O,k F B O,k E F M,k A E T,k A I T,k F K K,k F L S,k D A S,k D B A,k G D S,k F T I,k D J G]),
  ([N G I L],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G K L,k G L O,k G M B,k B O D,k B S F,k A S F,k B S T,k A S D,k D A F,k B F Q,k B I O,k D B T,k D A M,k A M A,k G D G,k A B R,k D D D,k D D F,k D D G,k A L T,k F A I,k F G L,k E T T,k B Q L,k F A R,k B I A,k B I B,k B I D,k F L D,k F Q I,k F O D,k G L T,k D A K,k D E K,k A Q F,k A Q I,k B M S,k G E G,k D K G,k F J E,k E J E,k B J E]), ([P D E L,P M S T,P G K O,N L M O,P A B D,P L M S],[k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k D S M,k A Q G,k D D O,k A S F,k E T R,k E T S,k F A K,k F B I,k D A M,k D D A,k D D B,k B I D,k B I Q,k F O D,k F J J]),
  ([P M S T,P L M S,P A B D,N L M O,P G K O],[k A A B,k A A L,k A A Q,k A A T,k A B A,k G M D,k G M E,k B S T,k E T Q,k B J E,k E Q K,k E A G,k E D K,k D J O,k B E K,k B L K,k E I Q]), ([N I K Q,N F G K,N L M O,P A B D,N B E I,N G I Q],[k A A K,k A A Q,k A A T,k G M D,k B F M,k A K O,k A I K,k B J Q,k B R A,k E Q K,k F B J,k D D J])
]
private def rsF7 : List (List Lit × List Cid) := [
  ([N F G K,N L M O,P A B D,P O Q R],[k A A E,k A A G,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k D B D,k A B D,k A S F,k A T D,k B Q M,k A I L,k D T K,k D T M,k E T S,k D K O,k E F G,k D A M,k A S D,k F T O,k D D B,k F D D,k B I S,k A L K,k E K F,k G M G,k F T K,k D A K,k G E G,k G M F,k F S J,k G D G,k A K R,k B F O,k A K Q,k F E I,k B G B,k E K G,k E L J]), ([N D E L,N L M O,P A B D,P O Q R],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k B J E,k G M I,k D B D,k A S F,k A T D,k B S T,k A F J,k D T J,k A I Q,k D T K,k D T M,k E Q K,k E T Q,k E F G,k D A M,k E A G,k B R T,k A I O,k F D E,k B E K,k F D G,k A M O,k D E E,k B K K,k B K L,k F T K,k F S J,k B T I,k G E G,k D J O,k E D K,k E I Q,k B L K]),
  ([N L M O,P A B D,P O Q R],[k A A E,k A A K,k A A Q,k A A S,k A A T,k A B A,k G M D,k G M I,k G M J,k D B E,k A T D,k D T J,k E T S,k D D J,k A S T,k B R T,k D D B,k F A L,k F B E,k F B J,k F M F,k E Q D,k B K F]), ([P D E L,P A B D,P O Q R,N K M O],[k A A G,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k G M K,k A B D,k D D J,k D D K,k D D M,k D D O,k A R R,k A S F,k B M T,k A F J,k D T M,k E T S,k E G B,k F A K,k F B L,k F I M,k D A M,k A F I,k F T O,k D D B,k B T F,k B T S,k B S O,k D E O,k B M B,k B I S,k F A L,k E R A,k D E G,k F I I,k D A R,k G D F,k F J K,k B Q O,k F O G,k B E T,k B F K,k E S K,k F E F,k E J S,k D K M]),
  ([P A E L,P L O S,P L M O,P E L M,N K M O],[k A I D,k D J J,k D J R,k D B O]), ([P L O S,P L M O,N K M O,P J K M,N L O Q,P A B D,P B D F,P E L M],[k A A L,k A A Q,k A A T,k A B A,k G M D,k G M M,k A R Q,k B M T,k E T Q,k E I Q,k B L M,k E R G,k E D L,k E D F,k D A R]),
  ([P A B D,P O Q R,N K M O],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G M K,k G M L,k A S L,k A S F,k B M T,k B S T,k A F J,k D T J,k A I Q,k D T K,k D T M,k E T S,k E G B,k E Q K,k D A M,k E A G,k A I O,k F T O,k A E G,k B T S,k B E K,k B I S,k E R B,k E R I,k D E E,k A G B,k A I D,k E D S,k E F D,k G M O,k F S M,k G D D,k B K L,k B S B,k F F Q,k D K B,k A B M,k E J R,k E I R,k E S R,k B F B]), ([N L O S,N D F I,P L M O,P E L M,P B D G,P O Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k A I D,k F R K,k A S F,k A F J,k D T J,k G D D,k D A M,k B S B,k F S M,k B K L,k B L Q,k F F Q,k E L F,k D R T,k A D M]),
  ([P O S T,P I K R,N L O Q,P F I M,P B D G,P E L O,P L O S,N M O Q],[k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k D R O,k A S F,k D T O,k E T Q,k E L F,k D A M,k G E I,k E D L,k F S T,k F K M,k D T Q,k B L T]), ([N F I K,P L O S,P B D G,P L M O,P E L M,N K M O,N L O Q,N I O Q,N M O Q,N D F I],[k A A L,k A A Q,k A A T,k A B A,k G M D,k A I D,k B T S,k B K L,k B K M,k A R R,k B M T,k E R E,k G M S,k D A J,k D A R,k A Q D,k D R E,k E A B,k E L F,k B M B]),
  ([N D F I,P L M O,P E L M,N K M O,P O Q R],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k A I D,k E E R,k G M Q,k D L O,k A S F,k A T D,k B S T,k A F J,k D T J,k D T M,k E F D,k D A M,k E Q Q,k B R T,k F T O,k B B F,k G M R,k G M T,k E B G,k E B I,k D A J,k B L Q,k D R O,k E L F]), ([P L M O,P E L M,N K M O,P O Q R],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G M Q,k G O A,k F A S,k D L O,k E E S,k A S F,k B S T,k A O M,k A E G,k E Q K,k G I J,k D A M,k E A G,k E Q M,k B B B,k B D E,k E L D,k E I T,k D F D,k D R E,k E J Q,k G M M,k E G L,k G D F,k D G O,k F S M,k B R B,k B I L,k E O R]),
  ([P E L O,P B E L,N B M O,N I K R,N A M O,P D F I],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k E K G,k A G K,k E O A,k B S T,k D T J,k E M T,k E Q K,k E A G,k B S A,k B I L,k B D E,k E O D,k E G L]), ([N E L O,N L O S,N A B D,N G Q R,N K Q S,N L O Q,P E G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k G G F,k G M D,k A Q T,k F R K,k F R M,k A T Q,k B S T,k F B L,k F E D,k A Q S,k B T E,k G B O,k F G E,k E A G,k B K I,k D L A,k B Q T,k B Q F,k D M M,k F G J,k F E E,k B B D,k B G T,k E T F,k F O E,k B R O]),
  ([N L O S,N B M O,N A B D,N A M O,N F I K,N G L O,N L M O,P O Q S],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k A T G,k A T L,k F O R,k B R G,k A S F,k A F J,k D T K,k G D B,k D A M,k A F I,k B R B,k F O Q,k F S J,k D K S,k F S I,k B K L,k B I D,k G O E,k E O A,k G O D,k E Q K,k E L D,k B B B]), ([N B E L,P D G I,N A B D],[k A A B,k A A L,k A A Q,k G M D,k B E J,k B S T,k E L F,k E I G,k B B F,k A B T,k E Q Q])
]
private def rsF8 : List (List Lit × List Cid) := [
  ([P E L O,P A D F,N D E I,P O Q R,P M O Q,P B E L,P E L M,P L O S],[k A A A,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k D R L,k D F I,k D R O,k G D T,k A T D,k A F J,k D T J,k D T K,k F R M,k D A J,k D R J,k B R T,k E B G,k F S G,k D R K,k G E G,k D A K,k F R T,k B I K,k B K K,k D Q J,k E G L]), ([N D E L,P M O Q,P O Q R,P E L M,P B E L,P L O S],[k A A B,k A A E,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k E E R,k E F G,k G D T,k A T D,k B S T,k A F J,k D T J,k D T K,k E Q K,k E T S,k D B F,k D R J,k A S D,k E A G,k B R T,k A E G,k B D E,k F D G,k G O I,k B J I,k G D G,k D F F,k D R K,k B A J,k G E G,k D A J,k D A K,k F R T,k B I K,k B K K,k D Q J,k E G L]),
  ([P E L M,P O Q R,N K M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G M Q,k G O B,k B A R,k A S F,k A T D,k B E J,k B S T,k G B J,k A O F,k A F J,k D T J,k A I Q,k D T K,k D T M,k D B D,k D A M,k E I G,k E A G,k D B L,k A F I,k B R T,k A O J,k F T O,k D K O,k D S K,k E F G,k D K S,k F D D,k F D F,k F D G,k B M B,k G O F,k G O G,k G O J,k D L R,k D L S,k D M A,k D M G,k F S G,k F S J,k F S K,k G B Q,k G D B,k G D G,k F G G,k D A J,k B Q F,k B R B,k F E D,k A L O,k D O Q,k F T R,k F E E,k B K I,k E S T,k B G T,k D M M,k F O E,k B B D,k B R O,k E T K]), ([P M O Q,N L O Q,N J Q R,N E L M,N E L O,N A B D,P O Q R,P Q R T],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k A I J,k A S K,k E G D,k G E G,k A Q R,k A T D,k B O R,k B R I,k B S T,k G B L,k A F J,k D T O,k F E R,k F B E,k A Q Q,k D L M,k E A G,k A F I,k G A M,k A L J,k B Q D,k D K S,k B K F,k F B G,k D M M,k B G T,k B B D,k A D S,k E Q B,k F B F,k F B I,k A J T,k B Q L,k B R O,k F A L,k F O J]),
  ([N L O Q,P Q R T,P D E L,N E L O,N K M O,N J Q R,P O Q R],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k A I J,k B F T,k G M L,k G O K,k A Q R,k A S F,k B M T,k B O R,k B R I,k G B J,k A F J,k F E D,k D O R,k D T M,k D T O,k F E R,k F A K,k G O L,k A Q Q,k D A M,k D L M,k D B L,k A F I,k B S O,k B T F,k B T S,k A L J,k D M G,k D K S,k F A L,k F A M,k F G G,k E Q T,k A D S,k B B K,k F E G,k B B D,k D M M,k B J R,k B K D,k B K F,k B K I,k F B O,k A L O,k F Q A,k G A G,k G A S,k D F L,k F R E,k F I A]), ([N M O Q,N E L S,N E L O,N G O Q,N A B D,N E L M,N B L O,N K M O],[k A A B,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k B T F,k B T S,k A S F,k B M T,k B O R,k B R I,k F A K,k D T O,k F A L,k D A M,k D L M,k F A M,k B S O,k A D S,k B B D,k D M M,k B J R,k B J S,k B K F,k E R D,k F I A,k F B O,k A M S,k F Q A,k D A J,k G A S]),
  ([P I K Q,P D E L,N E L O,N K M O,P O Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G M L,k G O K,k A O I,k A T D,k B O R,k B R I,k B S T,k G B L,k A F J,k F B L,k D T M,k D T O,k A S D,k D L M,k E A G,k A F I,k F T E,k F T K,k F T O,k B Q D,k D K S,k D A K,k A L K,k G O M,k A L J,k D S J,k G D G,k G D S,k B I I,k D M I,k F I E,k G O O,k E G B,k G E G,k F B E,k F B G,k G A M,k B E E,k B K F,k A E A,k B G T,k E I L,k D M M,k B B F,k D G G,k B B D,k E M L,k E Q B,k E T J,k F B I,k B R O,k B M K,k F O J,k E M E]), ([P M O Q,N I K Q,P O Q R,N A B D,N E L M,N G O Q,P E G K],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k B A E,k D S K,k E G B,k A T D,k B S T,k G B L,k D T J,k D T O,k A S T,k B T B,k F B E,k F B I,k E A G,k B R T,k D L A,k B E E,k B K F,k B Q L,k B Q D,k E G K,k D M M,k F A L,k F B G,k E O B,k B B D,k B G S,k B G T,k E S S,k F M E,k A K B,k B R L,k B R O,k G E G,k F O J,k G A M]),
  ([N I K Q,N G I Q,P O Q R,N K M O],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k A K O,k G M Q,k G O K,k A T D,k B E J,k B R I,k A F J,k D T J,k A M M,k E I G,k A F I,k B S B,k D K S,k G D F,k B I B,k G O R,k B O S,k B T F,k B T S,k D O M,k F A L,k E R K,k B J Q,k B B D,k D M M]), ([N D E L,P O Q R,N K M O],[k A A G,k A A L,k A A Q,k G O K,k B M T,k B J E,k E R B,k E G B,k B T S]),
  ([P M O Q,P O Q R,N K M O],[k A A G,k A A K,k A A T,k A B A,k G M D,k G O T,k D S K,k E F G,k D T M,k E O A,k F D D,k F T O,k G O Q,k A L K,k G O S]), ([P O Q R,N K M O],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k G M Q,k G O K,k G O T,k G Q A,k A S F,k B O R,k B R I,k G B J,k D O R,k D T L,k A D A,k B T F,k B T S,k D A M,k D L M,k D B L,k A B T,k F A L,k F A M,k D M G,k A D S,k B B K,k F G G,k B B D,k D M M,k B J Q,k B J R,k A K Q,k F S M,k F S S,k D F I,k D F J,k G O Q,k F E R,k A K O]),
  ([P J K M,P G O R,N E L S,P I M Q,N D F G,P G K R,N E L Q,P M R S],[k A A G,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k A S F,k B M T,k D A I,k D T M,k D T O,k D A M,k E R D,k F T M,k E B D,k F E T,k A O E,k F Q D,k B K I,k G A T,k F I B,k F R F]), ([N F G K,N D F G,N K M O,P D E L,N G I M],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k G G F,k G M D,k A E S,k B D F,k B J O,k B J Q,k B J R,k G Q B,k A D A,k A S F,k A S S,k D A I,k G B J,k D K R,k D O R,k D T L,k D T M,k B L J,k D A F,k A B T,k D A M,k D B R,k D B L,k A B J,k A M L,k F L J,k D M G,k F T M,k F G G,k A K Q,k F S S,k D I I,k F F A,k F F D,k B K G,k B B L,k A L L,k G A F,k D F L,k F G T,k G Q D,k B T T,k D A A,k F Q K,k A M I,k B K B,k F E T]),
  ([N D F G,P D E L,N K M O,N E L M],[k A A B,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G Q B,k A S F,k B R I,k B S T,k D T J,k F A K,k D I R,k D T M,k D A F,k D A M,k A J Q,k E A G,k B S A,k G Q E,k A J O,k B D E,k B E K,k F T J,k A F O,k E A M,k F A L,k A B I,k A M Q,k B T G,k B K G,k F T L,k F B D,k F B E,k F A T,k D K L,k G D J,k E J L,k D I I,k B J B,k F F A,k F F D,k F F F,k B T M,k B L J,k E I K,k E K R,k D G L,k E J K,k E O L,k E G T]), ([P F G O,P D E I,P M O R,N E L M],[k A A K,k A A O,k A A T,k A B A,k G M D,k F B E,k D T M,k D S I,k F T L,k E M D,k F A T])
]
private def rsF9 : List (List Lit × List Cid) := [
  ([N E I M,N G K Q,P M O R,N G K M,N O Q R,N F O R,P E F J],[k A A B,k A A E,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k A S F,k A S T,k A T B,k B S T,k D A I,k A G G,k A O M,k D T M,k D T O,k A S E,k B O F,k E A G,k B O K,k A K L,k F T L,k B Q E,k D L A,k F B A,k F B B,k A J S,k B R K,k B G T,k B R O,k F L M,k F O L,k F T G,k G A R,k G E D]), ([N E L Q,P F G K,N O Q R,N G O R,N E L M,P D F G,P M O R,P E F K],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k D A F,k B O R,k D S O,k F A K,k F A L,k F E S,k D M M,k D S Q,k E T S,k F F D,k D L M,k B S A,k A K G,k F F F,k F R L,k A K F,k E Q D,k D D B,k G Q G,k B B D,k B E F,k A D S,k E I L,k G Q I,k D L I,k E M D,k B S R,k D G F]),
  ([P E L Q,N J K M,N E L M,P M O R,N B D F,P D E L],[k A A B,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k D D L,k D M E,k D M F,k A S F,k B O R,k B S T,k A F J,k D T J,k F A K,k D T L,k B B D,k G D J,k A S E,k D A M,k D L M,k E A G,k A F I,k B S A,k F S R,k F S S,k A D S,k B Q E,k D K S,k F B J,k D A E,k F B G,k F F T,k G A D,k B G T,k B R O,k F O B]), ([P D F J,N E L Q,N O Q R,N E L M,P D F G,P M O R],[k A A K,k A A L,k A A Q,k A A T,k A B A,k G M D,k D A F,k B R I,k A F J,k D K R,k A F I,k E Q A,k D K S,k E Q B,k F F E,k A M R,k B Q M,k A M Q,k G Q J]),
  ([N J K M,P D E L,N E L M,N K M O],[k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k B T T,k G Q B,k G Q F,k A S F,k D A I,k A F J,k D T J,k F A K,k D T M,k E T S,k D A F,k D M M,k D A M,k A F I,k B S A,k F T L,k G Q K,k F E R,k F F F,k G Q L,k B B D,k A B D,k D D B,k D D M,k D D O,k D E O,k B I Q,k E Q D,k B Q M,k F F E,k F L J,k B F K,k A G R,k F I J,k F O I,k G E D,k F J L]), ([P D E L,N E L M,N K M O],[k A A A,k A A B,k A A K,k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k G Q B,k G Q F,k G Q M,k A S F,k B M T,k B O R,k B R I,k B S T,k A F J,k F A K,k D O R,k D T L,k E T S,k D A F,k D M M,k D A M,k D L M,k F A M,k A M D,k A F I,k F R Q,k A D S,k B B K,k A M B,k B B D,k D E O,k F A L,k D D B,k D D L,k D D M,k D D O,k B Q M,k E R A,k F E R,k F F E,k F L J,k B F K,k A G R,k F I J,k F O I,k D B Q,k F J L]),
  ([N F G K,N G M Q,N J K M,P K O Q,N G I M,N K Q R],[k A A G,k A A Q,k A A T,k A B A,k G M D,k B Q O,k B Q M,k D T M,k A M I,k F L J,k D A A,k F T M]), ([N E L Q,N A L M,P K O Q,P E I M,N J K M,N G I M,N K Q R,P F G M,N D E L],[k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k B D D,k B J J,k B R I,k B S T,k A G F,k A K M,k F E T,k E Q K,k A J Q,k E A G,k E J L,k B S A,k G Q Q,k A J O,k B D E,k B E K,k B J B,k F F F,k A F O,k F F D,k B L J,k E I K,k E K R,k D G K,k E J K,k E O L,k E G T]),
  ([N L Q R,P B D F,P D G I,P L Q S,P E L Q,P M O R,N J K M,P L M R],[k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k A T I,k D A I,k D T M,k E T Q,k D A A,k F T G,k G E D,k D J T,k D R R,k E D O,k G O G,k B L O,k E I Q]), ([N E L M,N K M O],[k A A B,k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G M D,k G Q B,k G Q O,k B M T,k B S T,k D T J,k F A K,k D T M,k E T Q,k E T S,k A T B,k D A F,k B J E,k B J G,k E Q K,k E R B,k E A G,k E Q Q,k A E G,k B S B,k B T T,k B E K,k A Q A,k D K L,k F T L,k G D J,k E A A,k B I Q,k B L S,k A L F,k B K B,k G Q R,k G Q S,k D J S,k D R Q,k E D M,k G G G,k E J B,k G O G,k A B K,k E I Q,k B D O,k E S M]),
  ([P A B D,N L M O,P B D F,P L M Q,P Q S T,P E L Q,N F I K],[k A A L,k A A Q,k A A T,k A B A,k G G F,k G M D,k A S F,k A I Q,k D T L,k E T Q,k D A M,k A I O,k D E E,k B K L,k F S S,k D J T,k E D O,k E I Q,k A K I,k B L K]), ([N J K M,N K M O],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k B S S,k B T T,k G Q B,k G Q T,k A S F,k D A I,k A F J,k D T J,k D T K,k D T L,k D T M,k E A G,k A T B,k D A F,k E E S,k D A M,k B S A,k F T L,k B S B,k B M Q,k E B F,k F R L,k A I F,k D L Q,k E F A,k A E F,k E Q K,k D A A,k B D E,k B E K,k A O S,k F T G,k D T R,k G E D,k B L S,k G R A,k G O G,k D F E,k D R R,k F S S,k B I L,k B K L,k D Q F,k E G L]),
  ([P B E L,P K O Q,N K M Q,P E L M],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k A S Q,k A S F,k B M T,k B S T,k A F J,k D T J,k D T K,k D T L,k G R B,k D A M,k E A G,k B S A,k E R I,k E B F,k F R L,k A I F,k D F E,k D L Q,k D R G,k A E F,k E Q K,k D B Q,k B D E,k D R R,k F S S,k B I L,k B K L,k D Q I,k E G L]), ([N D G I,P L M Q,P E L M,N G I O,N I M R],[k A A G,k A A L,k A A O,k A A Q,k A A T,k A B A,k B M D,k B M A,k E F A,k D A I,k D T R,k A R J,k F T A,k B M E,k E F B,k E A D,k G A I]),
  ([P Q S T,P J K M,P B D F,P A B D,P L M Q,P L Q S,P E L Q],[k A A L,k A A Q,k A A T,k A B A,k G M D,k D J T,k B M T,k E T Q,k E I Q,k E D O,k E R G,k A K I]), ([N K M O],[k A A A,k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G Q B,k G Q T,k G R B,k A S F,k A S S,k B M T,k B S T,k A F J,k D T J,k A I Q,k D T K,k D T L,k E T Q,k A T B,k D A F,k D A M,k D B R,k E A G,k B S A,k A I O,k F R Q,k B S B,k E B F,k F R L,k G R D,k A Q A,k A I F,k D L Q,k E A A,k E Q K,k B E K,k E L D,k B K L,k E R E,k F S S,k E B T,k G R E,k G O G,k G R F,k D B Q,k D J L,k E D I,k E I Q,k E R G])
]
private def rsF10 : List (List Lit × List Cid) := [
  ([P K M Q,P G J M,N Q S T],[k A A G,k A A I,k A A L,k A A S,k A A T,k A B A,k G M D,k G R G,k F R O,k D T L,k D T M,k A O R,k F R R,k F T G,k D B S,k D A T,k F T J,k D A F,k E F D,k F T O,k F B L,k F L K]), ([P L M Q,P M Q R,N J K Q,N K M R,P B D F,P E L Q],[k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k A T J,k A T A,k E F A,k G D I,k B M T,k A F J,k A I Q,k D T M,k E T Q,k A T I,k F A K,k A F G,k E B E,k A I O,k F T F,k F T M,k D J S,k D R Q,k A F F,k B L T,k E L D,k G O G,k B K K,k E I Q,k E I S,k F T K,k B F F,k D A K,k E S B,k G E B,k E D L]),
  ([P A B D,N L O Q,P B D F,P E L O,P M Q R,N J K Q,P K Q S],[k A A G,k A A I,k A A S,k A A T,k A B A,k G M D,k G R G,k B R E,k A F J,k D T M,k E T Q,k D E E,k E B E,k F T F,k B K K,k F S L,k F T K,k D A K,k G E B,k D J R,k E D L,k E I Q,k B L M]), ([P E L Q,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k F R K,k B S T,k G B J,k A I Q,k D T L,k D T M,k A O R,k A R S,k A S M,k E A G,k B T Q,k F R R,k F T F,k A O G,k A O Q,k D M E,k E A S,k D B S,k F G K,k D T Q,k E Q K,k E Q R,k F T D,k B E K,k B J L,k A S B,k G R I,k D A L,k D A A,k D A B,k F T M,k B A K,k B L T,k F T I,k G R J,k A I G,k A T E,k A I B,k G R K,k B B G,k G O G,k D O J,k D R Q,k A S O,k B T K,k B M O,k G E B,k F S L,k D R O]),
  ([N E L O,N L O Q,N D F G,P F G M],[k A A G,k A A S,k A A T,k A B A,k G M D,k G R G,k F B O,k F E D,k D T M,k B K I,k F T F,k F Q B]), ([P I K Q,P E L O,P B E L,P M Q R,N J K Q,P K Q S],[k A A I,k A A O,k A A S,k A A T,k A B A,k G M D,k G R G,k F S L,k D R M,k D T M,k D R O,k F S D,k F T F,k D A K,k G E B]),
  ([P E L O,P A D F,P B E L,P M Q R,N J K Q,P K Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A S,k A A T,k A B A,k G R G,k G R O,k F R K,k D R M,k A F J,k D K R,k D T J,k B M R,k E B E,k A B J,k B S B,k B K K,k G D D,k D F I,k D I G,k E G L,k A E F,k D Q E,k B I K]), ([P B D F,P B E L,N Q S T,N A B D],[k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k G R L,k B R I,k B S T,k D M M,k D T L,k D T M,k A O R,k A R S,k F E R,k D O F,k E A G,k F R R,k F T F,k A O Q,k A E O,k B D E,k B J L,k D B S,k B B F,k G R I,k F T J,k A S A,k D A A,k D A F,k D A L,k F T M,k G R Q,k A L I,k F D B,k B K D,k F B O,k G R M,k A M F,k F Q B,k D S J,k B M K,k B K I,k E K S,k F D J,k E M Q]),
  ([N K O S,N G K O,P J Q S],[k A A B,k A A G,k A A L,k A B A,k F O K,k B T A,k G B M,k E A G,k B Q F]), ([P M Q R,N G K M,P D E I,N Q S T,N E L O,P E F J],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k B A L,k B S T,k G B K,k A O M,k E F M,k D T M,k D T O,k A O R,k B A K,k E A G,k A K L,k B O E,k B Q J,k F T F,k F T M,k A O Q,k F T I,k B O T,k D L A,k F B M,k D L G,k F D K,k B R M,k G R S,k G A Q,k D A R,k G E B,k F B T,k B R L,k B G S,k F M E]),
  ([N E L O,P D F J,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k B O R,k B R I,k B S T,k A O F,k A F J,k D K R,k D T L,k D T M,k A O R,k F D B,k D L M,k E A G,k A F I,k E Q A,k F R R,k A O Q,k E Q E,k A D S,k D K S,k F B S,k D B S,k D L G,k E Q B,k F T J,k F D A,k D A F,k G R T,k F T O,k B O O,k B R R,k A O K,k F R O,k G R I,k F T E,k D S J,k B G R,k B Q F,k E M M,k F D Q]), ([N L O S,P K Q S],[k A A A,k A A B,k A A G,k A A I,k A A S,k A A T,k A B A,k F R K,k F S L,k D T J,k G D D,k B S B]),
  ([P E L O,P M Q R,N J K Q,P K Q S,P O Q R],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k G S B,k E F D,k B S T,k D T M,k A O R,k D M A,k E A G,k F T M,k A O Q,k E Q K,k D T Q,k B D E,k B E K,k B L T,k G R Q,k G R K,k G O G]), ([N A B D,P B E L,N Q S T,N D F J],[k G R R,k B B D]),
  ([N L O Q,P M Q R,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k A Q R,k B O M,k B R E,k B T O,k F R M,k B S T,k A F J,k D T M,k A O R,k A Q Q,k D A L,k E A G,k F T F,k F T M,k A O Q,k G S D,k B F T,k B J I,k F B L,k F B Q,k F D B,k G S A,k B K S,k G S E,k D D B,k D D O,k D E E,k B I K,k B I S,k B E K,k F T K,k E Q D,k D A K,k B Q O,k G E B,k F O F,k F J K]), ([P A B D,N G I O,P K Q S,P M Q R,N J K Q,N E I K,N I O Q,P D F I],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k B S T,k A I Q,k D T M,k E T S,k E A G,k A I O,k F T F,k D D B,k D E E,k B I K,k B I S,k B E K,k F T K,k E Q D,k E Q K,k D A K,k B Q O,k D D O,k G E B,k F O F,k F J K])
]
private def rsF11 : List (List Lit × List Cid) := [
  ([P M Q R,N Q S T],[k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k G R L,k G S F,k G B K,k E F M,k A F J,k D T M,k A O R,k A R S,k A I I,k A S R,k F T M,k A O Q,k A R T,k F B L,k F D B,k G S A,k A R G,k F B Q,k D A L,k B M B,k B K S,k G S G,k G O G,k G S E]), ([N Q S T],[k A A B,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k G R L,k G S I,k B S T,k A R S,k E A G,k D A A,k F R O,k G R I,k A I I,k A J A,k B J L,k G S A,k A I T,k D I K,k B D I]),
  ([P O Q R,P B D G,N D F G,N E L O,N M Q R,P B E L],[k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k A S F,k A T D,k B S T,k A D R,k F B L,k D I R,k D T M,k A R S,k F D B,k D A M,k E A G,k F T O,k D A A,k B D E,k B J L,k A O T,k F L L,k F R O,k A B I,k F L K,k F T K,k B I A,k B J M,k D K M,k D S J,k A S J,k A F L,k E A M,k F B M,k D B A,k F B S,k A M T,k B M K,k F T I,k B K I,k E K S,k B L G,k F D M,k F D S,k E K A,k E K D,k E G T,k B J A,k E M R]), ([N G K Q,P G M R,N K Q S,P G J M,N K Q R],[k G G F,k F O M,k F M I,k D B A]),
  ([P J M R,P K O Q,N A B D,P J M O,N D F G,P G O Q,P B E L],[k A A A,k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k B B B,k B M T,k B R I,k B S T,k A O F,k D O R,k D T L,k D O F,k E A G,k F S E,k A E O,k B J L,k D R Q,k B B F,k F M G,k F F A,k D O I,k E R S,k A E R,k B B I,k B L J,k E K O,k F F D]), ([N A B D,N D F J,N E L O,P B E L,N M Q R],[k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k B B D,k A S F,k B M T,k B S T,k A F J,k D T J,k D O R,k D T L,k D T M,k D T O,k A R S,k D M M,k D A M,k E A G,k A F I,k F R R,k D A A,k A E O,k B J L,k A O T,k B B F,k F T K,k G A R,k G S K,k B T L,k D A F,k D A O,k F B O,k B K E,k G S L,k A M L,k G S M,k B L D,k D B A,k F B R,k F M O,k F T I,k B B K,k A Q E,k A M J,k D E O,k E A E,k A M K,k A K Q,k F D A,k F S S,k E K Q,k D F J,k B B I,k F F A,k E R S]),
  ([P G K M,P D J M,N E L O,P A B D,N G I Q,P K M Q],[k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k A S F,k A O T,k F B L,k D T M,k E T R,k E T S,k F A D,k F D A,k F L R,k D A M,k F L L,k F T K,k D D A,k D D B,k D D I,k F T O,k B I D,k B J D,k D A F,k D A O,k F O I,k A I A,k E R M,k E R Q,k A G S,k D D O,k F J L]), ([N J M R,N E L Q,P K M Q,P A B D,N E L O],[k A A B,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k A B D,k B M T,k F R O,k A F J,k F E R,k D B A,k D T M,k E T S,k D E L,k A F I,k F T I,k D D B,k B F D,k D E O,k G S Q,k B F J,k G L Q,k A F L,k F B S]),
  ([P G J M,N D I K,N E L Q,P A B D,N E L S,P J M Q,N G I O,P J M R],[k A A G,k A A K,k A A L,k A A O,k A A Q,k A A T,k A B A,k G M D,k F L K,k F M A,k F M G,k F E R,k D I R,k D T M,k E T S,k F I K,k F M D,k F T O,k D D B,k F I L,k D A F,k E R L,k E S F,k B F I,k A D F,k E I B,k D E G,k F E M,k A E L,k B L J,k A F B]), ([N D F J,P B E L,N E L O,N M Q R],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G S O,k A S F,k B M T,k B O R,k B S T,k F B L,k D T L,k D T M,k E T S,k F A D,k A R S,k F D B,k A B D,k A S E,k D A M,k D E L,k E A G,k D D B,k D D I,k D A A,k A G E,k A D D,k B Q E,k B I L,k A E D,k B I J,k F S S,k F T E,k B A A,k D F J,k A T T,k G S R,k D F L,k A S G,k A S I,k A M E,k G S S,k F B O,k B G A,k A I T,k D F Q,k B B Q]),
  ([N G J M,P E G K,P G J Q,P D F M,P D E I,P B E L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k A S F,k B S T,k A O F,k A O M,k D T L,k D T M,k E T S,k D A M,k E A G,k A K L,k A E G,k D D B,k B E A,k B Q A,k B Q B,k D L A,k E I L,k E I O,k F S A,k F S E,k F T B,k G A E,k B G R,k D G J,k D G K,k D I Q,k B R S,k D M I,k E M M,k E T L,k F I D,k F D Q,k E T I,k F T O,k D A F,k E O K,k E T E,k E G S,k B Q M]), ([P J M R,P E G K,P B E L,P G J M,N G I O,N J Q R],[k A A A,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k A S I,k F M G,k A O F,k D T L,k D T M,k F L K,k F S E,k F T O,k D R Q,k D A F,k F F E]),
  ([P O Q R,P E G M,N J Q R,N M Q S,P E F J,P D E I,P L O Q],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k B A L,k D S J,k B S T,k A F J,k D T M,k D T O,k A R S,k E M M,k E A G,k A F I,k F T O,k D A A,k B Q F,k D K S,k F D O,k F D R,k A O T,k F D Q,k A K B,k A M I,k G A R,k B G T,k B R O,k F O L]), ([P B E L,N E L O,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G S T,k B O R,k B R I,k B S T,k G B J,k A F J,k D K R,k F B L,k D T L,k D T M,k D T O,k E T S,k A R S,k F D B,k D L M,k D O F,k E Q O,k E A G,k D B L,k A F I,k E Q A,k F R R,k D A A,k E Q E,k A D S,k D M G,k D K S,k F B S,k A O T,k E F O,k F R O,k D D B,k F G G,k E Q B,k A O I,k G A R,k B B E,k F D A,k F T E,k B Q F,k G T A,k G T B,k D B A,k F T I,k A K E,k A M K,k B M J,k A K D,k A M J,k B I G,k G T D,k B T L,k D A O,k F B O,k F B R,k F B T,k B E D,k A J R,k A E A,k B G T,k E I L,k B R O,k B B F,k A K K,k F O L,k F S Q,k E O J,k D G L]),
  ([P D E L,N B E L],[k A A K,k A B T,k A D A]), ([N J M R,N E L O,P K M Q,N D F K,N D E L,N B D J],[k A A G,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k B F D,k E F M,k F B L,k D B A,k D I R,k D T L,k D T M,k E R R,k E R Q,k G T E,k F R R,k F T I,k D A O,k B F G,k B L G,k F T O,k F B S,k B M B,k E I B,k G O G])
]
private def rsF12 : List (List Lit × List Cid) := [
  ([N E L Q,P A B D,N D E L,P K O Q,P F K O],[k A A Q,k A A T,k A B A,k G M D,k E S I,k F F D,k D I R,k B F I,k E I B]), ([N E L O,N M Q R],[k A A B,k A A G,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G T E,k A S F,k B M T,k B O R,k B S T,k F B L,k A I Q,k D T L,k D T M,k E T Q,k E T S,k A R S,k F D B,k E L J,k G T F,k A S E,k D A M,k A F G,k E L I,k E A G,k A D J,k D A A,k A G E,k E Q K,k A F F,k B G A,k B F O,k B F L,k B E K,k F S S,k F T E,k E K R,k E A S,k E D O,k B L J,k G T G,k A S G,k A S I,k F M M,k E R Q,k F L K,k B B I,k F T O,k D A F,k G T I,k D J S,k E I Q,k E I S,k E S M,k B F I]),
  ([P J M R,P K O Q,P B D F,P J M O,P E L O,P G J M,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G M D,k F M A,k A L A,k B M T,k F M G,k A O F,k A F J,k E A I,k A I Q,k D M M,k D T L,k E T Q,k F M L,k E A K,k E D A,k A I O,k B D E,k F S E,k D J Q,k D R M,k E D M,k E I T,k E J D,k E L I,k E R T,k B B I,k E I F,k E I Q,k B F I,k E S M]), ([P A B D,P J M O,P B D F,P L O Q,P E L Q,N J M R],[k A A B,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k A S F,k B M T,k A F J,k A I Q,k D T L,k E T Q,k D A M,k D E L,k E B E,k A I O,k B F D,k D E E,k B K L,k F S S,k D J T,k E D O,k E I Q,k A K J,k E S A]),
  ([P B E L,P L O Q,P E L O],[k A A B,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k A I I,k D F G,k D L T,k A S F,k B S T,k A F J,k D T L,k E T S,k D R R,k E Q K,k D A M,k E A G,k E B E,k A E G,k F S S,k B D E,k B I L,k B K L,k D Q E,k E G L]), ([N M Q R],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k G T J,k B M T,k B S T,k D T L,k A R S,k E A G,k F R R,k D A A,k A O T,k F R O,k A I I,k D L T,k E F D,k G T M,k E Q K,k D A F,k D A O,k E L I,k B E K,k B J L,k A Q A,k E A A,k G T K,k B F D,k G T L,k E S D,k G O G]),
  ([N B E L],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G T O,k G T F,k A S F,k B S T,k A F J,k A I Q,k D T M,k E T Q,k A O R,k E F L,k B A S,k E Q K,k D A M,k E A G,k E B E,k A I O,k F T F,k F T M,k A O Q,k B A D,k B E K,k G E B,k D T Q,k E L D,k B L T,k B K L,k B K S,k G O G,k F S M,k F B Q,k E D L,k D J R,k E F D,k E I Q,k B L M]), ([P E L O,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k G R G,k G T O,k G T Q,k F R K,k A B D,k D D K,k A S M,k D F I,k D F D,k G D I,k B J F]),
  ([P A B D],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G T O,k G T Q,k G T R,k A S F,k B S T,k A F J,k A I Q,k D T L,k D T M,k E T S,k A O R,k B A S,k E F M,k A B S,k F B L,k F D B,k D A M,k E A G,k A I O,k F R R,k F T M,k D D B,k A O Q,k B A M,k A R G,k B I L,k B I R,k A L G,k F B Q,k B A O,k B M B,k F S M,k B K S,k D E G,k D E M,k D E E,k B E K,k E Q D,k E Q K,k B Q J,k D D O,k E S E,k F J J,k B E T,k F O D]), ([P D F J,N E L O],[k A A B,k A A G,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G T O,k B O R,k B R I,k B S T,k A F J,k D T M,k D T O,k A O R,k F D B,k B A S,k D L M,k E A G,k A F I,k F T F,k F T M,k A O Q,k E Q E,k B A M,k A D S,k D K S,k G E B,k D L G,k B A O,k E Q B,k G A Q,k F D K,k G A M,k F D A,k G B M,k A K B,k B Q F,k B R O,k F D L,k F O J,k B G T]),
  ([N E L O],[k A A B,k A A G,k A A L,k A A O,k A A Q,k A A S,k A A T,k A B A,k G M D,k G R G,k G T O,k G T S,k G T T,k B S T,k A F J,k F B L,k A I Q,k D T L,k D T M,k A O R,k E F L,k F D B,k E F M,k B B D,k E A G,k A I O,k F R R,k F T F,k F T M,k A O Q,k B A D,k A S Q,k D M M,k A E O,k A R G,k F B Q,k B D E,k B B F,k A L K,k B K S,k A L I,k E I J,k B K D,k F B O,k G R M,k A M F,k F Q B,k D G I,k B M K,k B K I,k E K S,k F D J,k E M Q]), ([N D F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G T O,k G T Q,k I A A,k F R K,k A S F,k B S T,k A F J,k D T J,k D I R,k D T M,k A O R,k B A S,k A S M,k D A M,k E A G,k E B E,k F T F,k F T M,k A O Q,k B D E,k G E B,k A B I,k D R O,k F S M,k F S O,k G D I,k A K R,k B K L,k A L O,k B K I,k F D J,k F D T,k D I B,k D F D,k B I L,k E G L,k D Q E]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A Q,k A A S,k A A T,k A B A,k G G F,k G M D,k G R G,k G S J,k G T O,k G T S,k I A A,k I A B,k F R K,k A R O,k B O R,k B S T,k A F J,k A O R,k B A S,k D M M,k E Q K,k A S M,k D L M,k D T B,k A F I,k A O Q,k B A M,k B B D,k D M A,k D M B,k D L O,k D K S,k D S S,k B A O,k A D S,k G B R,k G D I,k F T T,k B Q F,k F E A,k F E B,k A K B,k B G T,k B R O,k F O B])
]

private def rupStepsF : StepTree := .node (.node (.node (.leaf rsF0) (.node (.leaf rsF1) (.leaf rsF2))) (.node (.leaf rsF3) (.node (.leaf rsF4) (.leaf rsF5)))) (.node (.node (.leaf rsF6) (.node (.leaf rsF7) (.leaf rsF8))) (.node (.node (.leaf rsF9) (.leaf rsF10)) (.node (.leaf rsF11) (.leaf rsF12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_F : checkProof initClausesF origSpecsF rupStepsF = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have he12 : EvalCl fn [P K O R] := ⟨P K O R, List.Mem.head _, p12⟩
  have he13 : EvalCl fn [N I K M,N I K O] := by by_contra hne; exact p13 ⟨(by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne), (by cases hv : fn 6 8 11 <;> first | rfl | exact absurd ⟨N I K O, by simp, hv⟩ hne)⟩
  have he14 : EvalCl fn [N I K M] := ⟨N I K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 8 10 <;> first | rfl | exact absurd hv p14⟩
  have he15 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 5 6 <;> first | rfl | exact absurd hv p15⟩
  cases hsp : fn 3 4 5 with
  | true =>
    have hspE : EvalCl fn [P E F G] := ⟨P E F G, List.Mem.head _, hsp⟩
    have hinitT : ∀ cl ∈ initClausesT, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesT, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitT cert_ok_T
  | false =>
    have hspE : EvalCl fn [N E F G] := ⟨N E F G, List.Mem.head _, hsp⟩
    have hinitF : ∀ cl ∈ initClausesF, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesF, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitF cert_ok_F

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4.main
