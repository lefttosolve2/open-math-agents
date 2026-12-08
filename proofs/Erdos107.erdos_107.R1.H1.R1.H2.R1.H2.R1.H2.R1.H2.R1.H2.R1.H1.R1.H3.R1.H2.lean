import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (967 original clauses, 181
learned clauses, 5684 unit-propagation hints, max 78 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [N D J K], [P J K M], [N D F J], [P E F J]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m3T A B D F, .m1F A B E F, .m3F A B E F, .m2F A B E G, .m3F A B E G, .m3T A B E I, .m1T A B F G,
  .m2T A B G I, .m1F A D E F, .m3F A D E F, .m3F A D E J, .m3F A D E K, .m1T A D F G, .m3F A D F K, .m3F A D J K,
  .m3F A D J Q, .m3T A E F G, .m3F A F G I, .m3T A G I L, .m3F A K M Q, .m3T B D F G, .m3F B D F J, .m3F B D F K,
  .m3F B D J K, .m3F B D J Q, .m3T B E F G, .m2T B E F J, .m3T B E F J, .m2T B E G I, .m3F B E G I, .m3T B E G I
]
private def sp1 : List (OrigSpec) := [
  .m3F B E G J, .m3T B E G J, .m1F B E I J, .m1F B F I J, .m3F B F I K, .m3F B K M Q, .m1F D E F I, .m2T D E F J,
  .m1F D E G L, .m1F D E G M, .m1F D E J K, .m2F D F G I, .m3F D F G I, .m2F D F G L, .m1F D F I L, .m3F D F I M,
  .m1F D F J K, .m2F D F J M, .m3F D F J M, .m1F D F J Q, .m2F D F J Q, .m3F D F J Q, .m2F D F L M, .m3F D F L M,
  .m3F D G I M, .m2T D I J K, .m1F D I K R, .m3T D I M R, .m1F D J K M, .m3F D J K Q, .m1F D J K R, .m2F D J L M
]
private def sp2 : List (OrigSpec) := [
  .m3F D J L M, .m1F D K L M, .m3F D K L M, .m3F D K L R, .m3F D K M Q, .m3F D K M R, .m3F D K O Q, .m2F D K Q R,
  .m3F D K Q R, .m2F E F G I, .m2T E F G J, .m1T E F G L, .m1F E F I J, .m2T E F I L, .m1T E F J K, .m1T E F J L,
  .m2T E F J L, .m3T E F J L, .m1T E F J M, .m3T E F J M, .m1F E G I J, .m2T E G I L, .m3T E G I L, .m2T E G I M,
  .m3T E G I M, .m1F E G I O, .m2T E G I O, .m3T E G I O, .m1T E G J L, .m2T E G J L, .m3T E G J L, .m1T E G K L
]
private def sp3 : List (OrigSpec) := [
  .m3T E G K L, .m1T E G K M, .m3T E G K M, .m3T E G L O, .m3F E I L M, .m1T E I M O, .m3T E I M O, .m1F F G I J,
  .m3F F G I J, .m1F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M, .m1F F G J K, .m3F F G L M,
  .m1F F I J K, .m1F F I J M, .m3T F J K M, .m1F F J K Q, .m2F F J K Q, .m3F F J K Q, .m2F F J K R, .m3F F J K R,
  .m2F F J K S, .m3F F J K S, .m3F F J L M, .m3F F J M R, .m3F F J Q R, .m3F F K L M, .m3F F K M Q, .m3F F K M R
]
private def sp4 : List (OrigSpec) := [
  .m1F F K Q R, .m3F F K Q R, .m3T F K Q R, .m2T F L M O, .m3F F M O Q, .m2F G I J Q, .m3F G I J Q, .m1F G I L M,
  .m2F G I L M, .m3F G I L M, .m2T G I L O, .m3T G I L O, .m2T G J L M, .m3T G J M R, .m2F G K M O, .m3F G K M O,
  .m3F G L M O, .m3T G L M O, .m3T G L Q R, .m3F G M Q R, .m1T G O Q R, .m3T G O Q R, .m2T I J K L, .m3T I J K L,
  .m3T I J K M, .m3T I J K Q, .m3T I J K R, .m2T I J L O, .m3T I J L O, .m1T I J M O, .m3T I J M R, .m2F I K O R
]
private def sp5 : List (OrigSpec) := [
  .m1T I L M O, .m2T I L M O, .m3T I L M O, .m1T I L M R, .m3F I L M R, .m2F I L O Q, .m2F I L O R, .m2T I M O R,
  .m1T I M Q R, .m2T I M R S, .m3T I M R S, .m3T I O Q R, .m1T J K L Q, .m3T J K L R, .m3T J K M Q, .m1T J K M R,
  .m3T J K M S, .m3F J K Q S, .m2F J M Q R, .m2F J M Q S, .m3F J M Q S, .m2F J M R S, .m2F K L O R, .m2F K L Q R,
  .m2F K M O Q, .m2F K M O R, .m2F K M Q R, .m2F K M R S, .m2F K M S T, .m2F K O S T, .m2F K Q R S, .m2T K Q R S
]
private def sp6 : List (OrigSpec) := [
  .m3F K Q R S, .m2T K Q R T, .m2F K Q S T, .m1T L M O R, .m2T L M O R, .m3T L M O R, .m1F L O Q R, .m2T L O Q R,
  .m3T L O Q R, .m2T L O R S, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O R S, .m3F M O R S, .m2F M Q R S,
  .m2T M Q R S, .m3T M Q R S, .m2T O Q R S, .m3T O Q R S, .m2F O R S T, .m3T Q R S T, .k5 A B D E G, .k5 A B D E K,
  .k5 A B D E L, .k5 A B D E O, .k5 A B D F G, .k5 A B D F I, .k5 A B D J L, .k5 A B E F J, .k5 A B E G I, .k5 A B E G L
]
private def sp7 : List (OrigSpec) := [
  .k5 A B E G O, .k5 A B E I L, .k5 A B E I M, .k5 A B E I O, .k5 A B E J L, .k5 A B F I L, .k5 A B F J L, .k5 A B G I L,
  .k5 A B G L O, .k5 A D E G I, .k5 A D E G L, .k5 A D E I L, .k5 A D F G L, .k5 A D F G M, .k5 A D G L O, .k5 A E F J L,
  .k5 A E F M Q, .k5 A E G I L, .k5 A E G I O, .k5 A E G L O, .k5 A F I L O, .k5 A G I L O, .k5 A G I O R, .k5 A G L M O,
  .k5 A G L M Q, .k5 B D E F J, .k5 B D E F K, .k5 B D E G I, .k5 B D E G O, .k5 B D E I L, .k5 B D E I O, .k5 B D F G L
]
private def sp8 : List (OrigSpec) := [
  .k5 B D F I L, .k5 B D F M O, .k5 B D G I L, .k5 B D G I O, .k5 B D J L O, .k5 B E F J L, .k5 B E F J M, .k5 B E F K M,
  .k5 B E G I J, .k5 B E G I L, .k5 B E G I M, .k5 B E G I O, .k5 B E G I S, .k5 B E G J L, .k5 B E G L O, .k5 B E G O R,
  .k5 B E I L O, .k5 B E I L R, .k5 B E I M O, .k5 B E I M R, .k5 B E I O R, .k5 B E L M O, .k5 B E L O R, .k5 B F I L O,
  .k5 B F I L R, .k5 B F I M O, .k5 B F I M R, .k5 B F I O R, .k5 B F J K L, .k5 B F J M O, .k5 B F J Q R, .k5 B F L O R
]
private def sp9 : List (OrigSpec) := [
  .k5 B G I L O, .k5 B G J K L, .k5 B G J M O, .k5 B I J K L, .k5 B I J K Q, .k5 D G L M O, .k5 D I L M O, .k5 E F I L M,
  .k5 E F I L O, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M R, .k5 E F I O R, .k5 E F J K L, .k5 E F J L O, .k5 E F J L Q,
  .k5 E F J M O, .k5 E F J M Q, .k5 E F J M R, .k5 E F J M S, .k5 E F J O R, .k5 E F J Q R, .k5 E F L M O, .k5 E F L O R,
  .k5 E F L Q R, .k5 E F M O R, .k5 E F M O S, .k5 E F M Q R, .k5 E G I J K, .k5 E G I K L, .k5 E G I L O, .k5 E G I L R
]
private def sp10 : List (OrigSpec) := [
  .k5 E G I M O, .k5 E G I M R, .k5 E G I O R, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K L, .k5 E G J M O, .k5 E G L M O,
  .k5 E G L O R, .k5 E G M O R, .k5 E G M O S, .k5 E I J K L, .k5 E I J K Q, .k5 E I J K R, .k5 E I L M O, .k5 E I M O R,
  .k5 E I M O S, .k5 E I M Q R, .k5 E I M R S, .k5 E I O Q R, .k5 E J K O R, .k5 E L R S T, .k5 E O Q R S, .k5 E O R S T,
  .k5 F I J K L, .k5 F I J K Q, .k5 F I J K R, .k5 F I L M O, .k5 F K Q R S, .k5 G I J K L, .k5 G I J K Q, .k5 G I L M O
]
private def sp11 : List (OrigSpec) := [
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q R, .k5 G I M O R, .k5 G I M O S, .k5 G I M Q R,
  .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G J K O R, .k5 G J M Q R, .k5 G J O R T, .k5 G J R S T, .k5 G L M O R,
  .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q S, .k5 G L M R S, .k5 G L O Q R, .k5 G L R S T, .k5 G M O Q R,
  .k5 G O Q R S, .k5 G O Q R T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L R, .k5 I J K M O, .k5 I J K M Q
]
private def sp12 : List (OrigSpec) := [
  .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S,
  .k5 I J K Q T, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L M Q, .k5 I J L M R, .k5 I J L R S,
  .k5 I J M O R, .k5 I J M O S, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S, .k5 I J O Q R, .k5 I J Q R S,
  .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K Q R S, .k5 I K R S T, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T
]
private def sp13 : List (OrigSpec) := [
  .k5 I L M Q R, .k5 I L M Q S, .k5 I L M R S, .k5 I L M S T, .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L Q R S,
  .k5 I L Q R T, .k5 I L R S T, .k5 I M O Q R, .k5 I M Q R S, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R S, .k5 I O Q R T,
  .k5 I O R S T, .k5 J K Q R S, .k5 K O Q R S, .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S,
  .k5 L M Q R T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 M O Q R S, .k5 M O R S T
]
private def sp14 : List (OrigSpec) := [
  .k5 M Q R S T, .k5 O Q R S T, .k6 A B D F J K, .k6 A B D J K Q, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T, .k6 A B D J Q R,
  .k6 A B D J R S, .k6 A B D K M O, .k6 A B D K Q R, .k6 A B D K Q S, .k6 A B D K R S, .k6 A B D K R T, .k6 A B D K S T, .k6 A B D Q R S,
  .k6 A B D Q R T, .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F K Q, .k6 A B E F K R, .k6 A B E F K S, .k6 A B E F K T, .k6 A B E G I J,
  .k6 A B E I J Q, .k6 A B E I M Q, .k6 A B E J K Q, .k6 A B E J K T, .k6 A B F J K Q, .k6 A B F J K R, .k6 A B F J K S, .k6 A B F J K T
]
private def sp15 : List (OrigSpec) := [
  .k6 A B F K Q R, .k6 A B K M O Q, .k6 A B K Q R S, .k6 A B K R S T, .k6 A D F J K Q, .k6 A D F J K R, .k6 A D F J K S, .k6 A D F J K T,
  .k6 A D F J M Q, .k6 A D F J R S, .k6 A D F K Q R, .k6 A D F K R S, .k6 A D F M O Q, .k6 A D J K O Q, .k6 A D J Q S T, .k6 A D K L M R,
  .k6 A D K M O Q, .k6 A D K M R S, .k6 A D K Q R S, .k6 A D K Q R T, .k6 A D K R S T, .k6 A D Q R S T, .k6 A E F K S T, .k6 A E G L M R,
  .k6 A K M O R S, .k6 A K M Q R S, .k6 A K M Q R T, .k6 A K M R S T, .k6 A K Q R S T, .k6 B D F I L M, .k6 B D F J K Q, .k6 B D F J K R
]
private def sp16 : List (OrigSpec) := [
  .k6 B D F J K S, .k6 B D F J K T, .k6 B D F J L M, .k6 B D F J M R, .k6 B D F K M O, .k6 B D F K Q R, .k6 B D F K R S, .k6 B D F L M Q,
  .k6 B D F L M R, .k6 B D F M O Q, .k6 B D J K O Q, .k6 B D J K Q S, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J L O Q, .k6 B D J M O Q,
  .k6 B D J Q R T, .k6 B D J Q S T, .k6 B D K L O Q, .k6 B D K M O Q, .k6 B D K M O S, .k6 B D K M R S, .k6 B D K O R S, .k6 B D K Q R S,
  .k6 B D Q R S T, .k6 B E F K Q R, .k6 B E G I J O, .k6 B E G I J Q, .k6 B E G I J R, .k6 B E G J K Q, .k6 B E I M O R, .k6 B E J M O Q
]
private def sp17 : List (OrigSpec) := [
  .k6 B F I M O Q, .k6 B F J K O Q, .k6 B F J K Q S, .k6 B F J K Q T, .k6 B F J M O Q, .k6 B F K R S T, .k6 B G J K Q T, .k6 B K M O R S,
  .k6 B K M Q R S, .k6 B K M R S T, .k6 B K Q R S T, .k6 D E G I J Q, .k6 D E G J K Q, .k6 D E G J K R, .k6 D E I M O Q, .k6 D E J L M R,
  .k6 D E J L M S, .k6 D E J L O Q, .k6 D E K L M Q, .k6 D E K L O Q, .k6 D E K M O Q, .k6 D E K Q R S, .k6 D E M O R S, .k6 D F G I J Q,
  .k6 D F G I K Q, .k6 D F G I K R, .k6 D F G I L M, .k6 D F G I M R, .k6 D F G I O Q, .k6 D F G J K Q, .k6 D F G L M Q, .k6 D F G L M R
]
private def sp18 : List (OrigSpec) := [
  .k6 D F G L M S, .k6 D F G M O Q, .k6 D F I L M R, .k6 D F I M O Q, .k6 D F I M R S, .k6 D F J K O Q, .k6 D F J K Q R, .k6 D F J K Q S,
  .k6 D F J K Q T, .k6 D F J K R S, .k6 D F J K R T, .k6 D F J K S T, .k6 D F J L M Q, .k6 D F J L M R, .k6 D F J L M S, .k6 D F J L O Q,
  .k6 D F J L O R, .k6 D F J M O Q, .k6 D F J M Q R, .k6 D F J M Q S, .k6 D F J M R S, .k6 D F J O R S, .k6 D F J Q R S, .k6 D F J Q R T,
  .k6 D F J Q S T, .k6 D F J R S T, .k6 D F K L O Q, .k6 D F K M O Q, .k6 D F K M O R, .k6 D F K M R S, .k6 D F K O R S, .k6 D F K Q R S
]
private def sp19 : List (OrigSpec) := [
  .k6 D F K Q R T, .k6 D F K R S T, .k6 D F L M R S, .k6 D F M O R S, .k6 D F M Q R S, .k6 D F Q R S T, .k6 D G L M Q S, .k6 D J K R S T,
  .k6 D J L O R S, .k6 D J L Q R S, .k6 D J M O Q S, .k6 D J M O R S, .k6 D J Q R S T, .k6 D K M O R S, .k6 D K M O S T, .k6 D K M Q R S,
  .k6 D K M R S T, .k6 D K Q R S T, .k6 E K M Q R T, .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I L O Q, .k6 F G I M O Q, .k6 F G I M O R,
  .k6 F G I M R S, .k6 F G L M Q R, .k6 F G L M R S, .k6 F G M R S T, .k6 F K M O R S, .k6 F K Q R S T, .k6 G I M O R S, .k6 I L M Q R T
]
private def sp20 : List (OrigSpec) := [
  .k6 I L M R S T, .k6 J K Q R S T, .k6 K M Q R S T, .j44 A G D F B E, .j44 A I B D E G, .j44 A I B E F G, .j44 A I D F B E, .j44 A I D F B G,
  .j44 A I D F E G, .j44 A J B D E G, .j44 A J B D G I, .j44 A J B E G I, .j44 A J B F E G, .j44 A J E F B G, .j35 A J D B E G, .j35 A J D B E I,
  .j44 A K B D E G, .j35 A K B D F J, .j35 A K D B E F, .j35 A K D B E G, .j35 A K D B F J, .j44 A L B D E G, .j44 A L B F E G, .j44 A L D F B E,
  .j44 A L D F E G, .j44 A L D K B E, .j44 A L F J B E, .j44 A M B D E G, .j44 A M B F E G, .j44 A M D F E G, .j44 A M D K E F, .j44 A M D K F I
]
private def sp21 : List (OrigSpec) := [
  .j44 A M D K G I, .j35 A M K B D J, .j35 A M K B E F, .j35 A M K B F I, .j35 A M K B F L, .j35 A M K D F J, .j35 A M K F I L, .j35 A Q D B E F,
  .j35 A Q D B F K, .j35 A Q D B G J, .j35 A Q D D J K, .j35 A Q D E F K, .j35 A Q D F J K, .j35 A Q D G I J, .j35 A Q K B D J, .j35 A Q K B F J,
  .j35 A Q K D F J, .j44 B I D F E G, .j44 B J E F E I, .j44 B J E F G I, .j35 B J D E G I, .j35 B J F E G I, .j44 B K I J E F, .j44 B L D F E G,
  .j44 B L D F E I, .j44 B L D J E G, .j44 B L D J E I, .j44 B L D K E G, .j44 B L D K E I, .j44 B L F J E G, .j44 B L F J E I, .j44 B L F K E I
]
private def sp22 : List (OrigSpec) := [
  .j44 B M D F E G, .j44 B M D F E I, .j44 B M D J E I, .j44 B M D J F I, .j44 B M D J G I, .j44 B M D K E F, .j44 B M D K E G, .j44 B M D K E I,
  .j44 B M D K E J, .j44 B M D K F L, .j44 B M D K G I, .j44 B M D K G L, .j44 B M F J E G, .j44 B M F J E I, .j44 B M F K E I, .j44 B M G J E I,
  .j44 B M J K E I, .j35 B M K D F I, .j35 B M K D F J, .j35 B M K E F L, .j35 B M K E G I, .j35 B M K E J L, .j35 B M K F J L, .j44 B O D J E I,
  .j44 B O D K E I, .j44 B Q D F J K, .j35 B Q D D J K, .j35 B Q D E F K, .j35 B Q D E G O, .j35 B Q D E I J, .j35 B Q D E J K, .j35 B Q D E J L
]
private def sp23 : List (OrigSpec) := [
  .j35 B Q D E J M, .j35 B Q D F J K, .j35 B Q D F L M, .j35 B Q D F M O, .j35 B Q D G I J, .j35 B Q D G J K, .j35 B Q K D F J, .j35 B Q K D I M,
  .j35 B Q K D L M, .j35 B Q K D M O, .j35 B Q K F I M, .j35 B Q K F J M, .j35 B R D E J K, .j35 B R D E J M, .j35 B R D F J K, .j35 B R D F J Q,
  .j35 B R D F L M, .j35 B R K D I M, .j35 B R K D L M, .j35 D L J F G I, .j35 D L K E G I, .j35 D L K F G I, .j35 D M J F G I, .j35 D M J F I L,
  .j35 D M K E G I, .j35 D M K E G J, .j35 D M K E G L, .j35 D M K E I L, .j35 D M K E J L, .j35 D M K F G I, .j35 D M K F I L, .j35 D M K F J L
]
private def sp24 : List (OrigSpec) := [
  .j35 D M K G I L, .j44 D O J M F I, .j44 D O J M G I, .j35 D O K E G I, .j35 D O K E I J, .j44 D Q I M E O, .j44 D Q J M F L, .j44 D Q L M E O,
  .j35 D Q F F J K, .j35 D Q K E I M, .j35 D Q K E J M, .j35 D Q K E L M, .j35 D Q K F G I, .j35 D Q K F I M, .j35 D Q K F I O, .j35 D Q K F J K,
  .j35 D Q K F J M, .j35 D Q K F J O, .j35 D Q K F K M, .j35 D Q K F L M, .j35 D Q K F L O, .j35 D Q K F M O, .j35 D Q K G I O, .j35 D Q K J L O,
  .j35 D Q K J M O, .j44 D R I M E O, .j44 D R L M E O, .j44 D R M O E L, .j35 D R K F J K, .j35 D R K F J M, .j35 D R K F J Q, .j35 D R K F K M
]
private def sp25 : List (OrigSpec) := [
  .j35 D R K F L M, .j35 D R K F L O, .j35 D R K G L M, .j35 D R K J L O, .j35 D R Q E I M, .j35 D R Q F G I, .j35 D R Q F I M, .j35 D R Q F J K,
  .j35 D R Q F J L, .j35 D R Q F J M, .j35 D R Q F L M, .j35 D R Q F M O, .j35 D R Q J L O, .j35 D R Q J M O, .j35 D R Q K M O, .j35 D S K F J R,
  .j35 D S K F K R, .j35 D S K J O R, .j35 D S Q F J K, .j35 D S Q F J R, .j35 D S Q J M R, .j35 D S R F J Q, .j35 D S R F K Q, .j35 D S R K M O,
  .j35 E J F F G I, .j44 E L F J G I, .j44 E L F K G I, .j44 E M F J G I, .j44 E M F J G L, .j44 E M F J I L, .j44 E M F J J L, .j44 E M F K G I
]
private def sp26 : List (OrigSpec) := [
  .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L, .j44 E M J K G I, .j35 E M K G I L, .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L,
  .j44 E O F K I M, .j44 E O F M G I, .j44 E O F M G L, .j44 E Q F J G O, .j44 E Q F J I O, .j44 E Q F K I M, .j44 E Q F K I O, .j44 E Q F K L M,
  .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M G O, .j44 E Q F M I O, .j44 E Q F M L O, .j44 E Q G M I O, .j44 E Q J K G O, .j44 E Q J K I M,
  .j44 E Q J K I O, .j44 E Q J M G O, .j35 E Q K G I O, .j44 E R F J G O, .j44 E R F J I O, .j44 E R F K L M, .j44 E R F M I O, .j44 E R F Q I M
]
private def sp27 : List (OrigSpec) := [
  .j44 E R F Q L M, .j44 E R G L I O, .j44 E R J K G O, .j44 E R J K I O, .j44 E R J M G O, .j44 F L J K G I, .j44 F M J K G I, .j44 F M J K I L,
  .j35 F M J G I L, .j35 F M K G I L, .j35 F M K G J L, .j35 F M K G K L, .j44 F O L M G I, .j35 F O K G I L, .j35 F O M G I J, .j35 F Q J G I L,
  .j35 F Q J G I O, .j35 F Q K G I L, .j35 F Q K G I M, .j35 F Q K G I O, .j35 F Q K G J O, .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q K G M O,
  .j35 F Q K I L O, .j35 F Q K K M O, .j35 F Q M G I L, .j35 F R J G I M, .j35 F R K G I L, .j35 F R K G I M, .j35 F R K G I O, .j35 F R K G L M
]
private def sp28 : List (OrigSpec) := [
  .j35 F R K I L M, .j35 F R K L M Q, .j35 F R Q G I K, .j35 F R Q G I M, .j35 F R Q G J M, .j35 F R Q G L M, .j35 F R Q G M O, .j35 F R Q K M O,
  .j44 F S Q R G I, .j35 F S K G L R, .j35 F T K M R S, .j44 G Q J K I M, .j44 G Q J K I O, .j44 G R I M L O, .j44 G R I Q L O, .j44 G R J K I O,
  .j44 G R L M I O, .j44 G S L Q Q R, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q,
  .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J Q L M, .j44 I R J Q M O, .j44 I S J K L O, .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J K M R
]
private def sp29 : List (OrigSpec) := [
  .j44 I S J K O R, .j44 I S J K Q R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S K Q M R, .j44 I S K R M O, .j44 I S M Q Q R, .j35 J S K L M R,
  .j35 J S K L O R, .j35 J S K L Q R, .j35 J S K M O R, .j35 J S K M Q R, .j35 J T K M O S, .j35 J T K M R S, .j35 J T K Q R S, .j44 K R O Q M O,
  .j44 K S Q R L O, .j44 K S Q R M O, .j44 K S Q R M Q, .j44 K S Q R M R, .j35 K S Q L M R, .j35 K S Q L O R, .j35 K S Q M O R, .j35 K S Q M Q R,
  .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S M O, .j44 K T Q S O R, .j44 K T R S M O, .j35 K T Q L R S, .j35 K T Q M O S, .j35 K T Q M R S
]
private def sp30 : List (OrigSpec) := [
  .j35 K T Q O R S, .j35 K T R M Q S, .j35 K T R M R S, .j35 K T S M O R, .j35 K T S M Q R, .j35 K T S Q R S, .j44 L S M Q O R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))

private def rs0 : List (List Lit × List Cid) := [
  ([P A B F,P B F J,P Q R S,P R S T],[k A A A,k A A B,k A A Q,k B E M,k B S L,k B S Q,k B L E,k E O O,k D A L,k B F D,k D O Q]), ([N J K T,N D K Q,N A B E,N F J M,N B K Q,N G M O,P O S T,P Q R S,P R S T],[k A A G,k A A J,k A A O,k A A Q,k E O O,k A A F,k B K F,k A I A,k B E R,k B F D,k E O L,k D T E,k B F J,k B G J,k B J R,k E D D,k E F L,k D Q R,k A S Q]),
  ([N B E G,N J K Q,N M Q R,N F J M,N F J L,N A B E],[k A A A,k A A G,k A A Q,k A S O,k A S Q,k A A F,k E F I,k E F L,k B I Q,k B J T,k E L T]), ([N G L M,P F L M,N D K Q,N B D F,P B E G,N M Q R],[k A A G,k B J T,k A A F,k E D A,k B G F,k D Q F]),
  ([P L M Q,P G L M,N F K Q,N J K Q],[k A A A,k A A G,k E K D,k E L T,k A A F,k A J I,k B I K]), ([P F I L,N D J M,N I M O,P J K T,N A B F,P B E G,N A K M,P G L M,N D K M,P I L M],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k D O E,k E A F,k B O J,k B K O,k E J F,k A E R,k A B T,k A E L,k D A S,k D I K,k A B F,k A S J,k D O S,k E J I,k B R E,k B F R,k A T F,k D R B]),
  ([P K Q R,P B F J,P Q R S,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k D A L,k D E J,k D J S,k D K M,k D K S,k E R F,k A M F,k B G K,k A A F,k A M G,k B K Q,k A D K,k B E M,k A G L,k B L L,k B Q A,k A D B,k A E D,k A G B,k D K T,k A D L,k E M B,k D S D,k D S E,k B M A,k A B A,k B E I,k A G Q,k D T K,k A J K,k B F E,k B E R,k E R I,k E K F,k E D G,k E R G,k D A S,k E R J,k E R K,k B M R,k E R L,k A T D,k D R A,k D T J,k B R E,k B J F,k A S J,k E A E]), ([P B F J,P O S T,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E R F,k E R M,k A A F,k A M G,k B K O,k B K Q,k A D K,k B E M,k B L E,k B Q A,k A D L,k D A O,k D E A,k D S S,k A Q G,k A B A,k E Q O,k D D G,k D D S,k B L S,k B M O,k E E F,k B L A,k D D Q,k D E B,k E Q R,k A G T,k E F M,k B Q B,k B F J,k A S S,k E M G,k E E K,k B G R,k D Q S]),
  ([P J K Q,P B E G,P Q R S,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E R O,k B E A,k B I M,k A A F,k A F M,k A M G,k A O O,k B K O,k B E M,k A E A,k B Q A,k A F A,k D J L,k B T B,k D G G,k A Q G,k D J D,k E Q O,k D G D,k B L S,k B L A,k D G S,k E Q R,k D R L,k B Q B,k B G J,k E L E,k A J K,k A T M,k B D I,k D F F,k E M K]), ([P B E G,N G I L,P Q R S,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E R O,k E R Q,k B E A,k B I M,k A A F,k A M G,k B K Q,k A E R,k B E M,k B L E,k A E A,k D Q D,k B Q A,k D K T,k D I Q,k D J S,k A I E,k E M B,k B M A,k A G B,k A I D,k B D I,k B F R,k E B R,k A J K,k E A M,k E J T,k B D M,k D R L,k E K F,k B G S,k B G J,k D R M,k E O L,k A S S,k B T F,k D L A]),
  ([N J K Q,P I L M,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k E R O,k B E B,k B L E,k E L T,k A M F,k A A F,k A M G,k B K Q,k A E R,k B E M,k A E A,k D J S,k B L M,k B Q A,k D K T,k A G B,k E B T,k E M B,k B M A,k E A Q,k E J I,k B D I,k E B R,k E R R,k B D M,k E F M,k B B I,k E R I,k B A M,k E F K,k B J E,k B J F,k E O L,k E B I,k E B M,k B T F,k B B T,k D L E]), ([P I L M,P G L M,P Q R S,P R S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k E R S,k B I M,k A A F,k A M G,k B K O,k B K Q,k A E R,k B A I,k B E M,k A F M,k E R Q,k B Q A,k B T B,k D G G,k D J L,k A Q G,k D I K,k A B J,k E Q O,k D G D,k E J I,k B L S,k B L A,k B B I,k D G S,k E Q R,k E F K,k E F L,k B Q B,k B J E,k A T J,k E M K,k D E K]),
  ([P G L M,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k E R T,k A A F,k B K O,k B K Q,k A E R,k B E M,k B I K,k B M O,k D K T,k A J I,k E Q O,k B M R,k D G G,k E K D,k B L E,k D I Q]), ([P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k E R O,k E S A,k A M F,k A A F,k A M G,k B K O,k B K Q,k A E F,k B E M,k B E D,k B G F,k B J R,k B L L,k D K T,k D J O,k E Q O,k B J T,k B M A,k E A L,k E A Q,k D G G,k A G Q,k D Q M,k B L E,k E L T,k B F E,k D J S,k B I Q,k E B R,k E D A,k E F I,k B D M,k E R I,k B A K,k E O L,k A E G,k B T F,k E B K,k D M F,k B D D]),
  ([P A D F,N B F J,P Q R S,P R S T,N A K Q],[k A A B,k A A O,k B D L,k D O R,k B T F,k B D O,k E O O]), ([N I L M,P A B E,N D K Q,N A D F,P F L M,N J K Q,N F K Q,N F J L,N M Q R],[k A A G,k A A Q,k B M R,k A A F,k A T Q,k E D A,k E R K,k B I Q,k A B I,k D M F,k B E D,k E F I,k B D D,k A T I,k E B K,k A E G])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N E G I,P A B E,N D K Q,N A D F,N I Q R,N G I L],[k A A G,k B G A,k B B I,k E B L,k D L A]), ([P A B E,N J K Q,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B G L,k B L E,k A M F,k A A F,k A M G,k B K Q,k A E F,k B E M,k A G L,k D A L,k D J S,k D K M,k E R D,k B L L,k B Q A,k D K T,k A G B,k D G K,k E M B,k B M A,k E A L,k E A Q,k E M S,k B E I,k E B R,k A G Q,k A T Q,k B F E,k A A T,k E R F,k E S D,k A B I,k E S E,k E F M,k E J G,k A T K,k E S F,k E F K,k B J F,k E B I,k E B M,k B B T,k D L E]),
  ([P E G I,N J K Q,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E S G,k B G L,k B L E,k A M F,k A A F,k A M G,k B K Q,k B E M,k A G L,k D E J,k D J S,k B L L,k B Q A,k D K T,k A G B,k E M B,k B M A,k E A Q,k B E I,k E B R,k E F K,k E R I,k B J F,k E B M,k D O S,k D A S,k D T E,k E O O,k B F D]), ([P F J Q,P B D J,N A K Q,N D F G,N B K Q],[k A A O,k A F D,k D T E,k A F B,k A S J,k D O O]),
  ([P B D J,N D F G,P Q R S,P R S T,N A K Q,N B K Q],[k A A B,k A A L,k A A O,k A A Q,k E S J,k B E M,k B F D,k E O O,k B R E,k D A S,k A S J]), ([N J K Q,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E S G,k E S I,k B L E,k A M F,k A A F,k A M G,k B K Q,k A E F,k A S O,k D A L,k D E J,k D J S,k D K M,k B L L,k B Q A,k D K T,k A G B,k E M B,k B M A,k E A L,k B F R,k E B R,k A G Q,k E A M,k E J T,k B E R,k B F E,k E S K,k B G S,k E D G,k A D E,k D Q T,k B A Q,k E R J,k A S S,k E K D,k E F M,k B M R]),
  ([N E G J,P D J M,P R S T,P Q R S,P B G J],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k E S B,k E S L,k B G D,k A A F,k A M G,k B K R,k A S B,k D E E,k D T D,k B Q D,k E Q Q,k D D G,k B M D,k E E M,k E E I,k B E R]), ([N D Q R,P D J M,P M O R,P J M R],[k A A O,k A A Q,k E E M,k E E I,k B E R]),
  ([P E I M,P B E I,P Q R S,P R S T,P A E G,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E S B,k E S L,k D Q T,k B I G,k A A F,k A M G,k B K O,k B K R,k D R R,k A D E,k A E R,k B E M,k A S B,k A J F,k B Q A,k D S I,k A K D,k D G G,k B Q D,k D I K,k D J D,k A K B,k E Q Q,k D R O,k B M D,k E L B,k E S O,k D R Q,k D A D,k D D G,k E S M,k D O G,k D S S,k D L L]), ([P I M O,N I K R,P R S T,P M O S,P M O R],[k A A A,k A A L,k E O D,k E M G,k D J F]),
  ([P B E I,N B F J,N A D Q,N E G I,P Q R S,P R S T,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E S B,k E S L,k A M F,k B D L,k A A F,k B K O,k B K Q,k B K R,k A E R,k A S B,k A M E,k A K D,k D G G,k E B G,k B L L,k B Q A,k B Q E,k D K T,k B Q D,k B F M,k A K B,k E Q Q,k D J D,k D I K,k E K T,k E S R,k B F R,k E L A,k B G T,k D R O,k E S Q,k D O G,k A T S,k A T E,k E J I,k D G L,k B M R]), ([P D Q R,P E G J,N E G I,P Q R S,P R S T,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k D A D,k D D G,k E S L,k A D R,k A M F,k A A F,k B K O,k B K Q,k B K R,k A E R,k B E M,k A O L,k D O J,k D S J,k D S O,k B L L,k B Q A,k D K T,k D G G,k D S S,k E B G,k D S Q,k D L O,k A G O,k D I K,k E Q Q,k E S S,k D J D,k A G Q,k A S S,k A G M,k E F S,k A J I,k B M R,k B M T,k D G L,k E L D,k D Q M,k B G F]),
  ([N D Q R,P E I M,P B E G,P J K Q,P R S T,P M O R,P G I R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k A M F,k E E D,k A A F,k A M G,k B K R,k A E R,k B E M,k B L L,k B T B,k D A O,k D G G,k E E F,k A T L,k D L A,k A S J,k E Q Q,k B L I,k B R A,k B M D,k D I S,k E E I,k E S O,k A F R,k D Q T,k D Q I,k A S S,k B G F,k E F M,k E K Q,k B M T]), ([N E G I,P B E G,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E S B,k E S L,k B F L,k A M F,k A A F,k A M G,k B K O,k B K R,k A E R,k B E M,k A S B,k A F M,k A J G,k A M E,k B L L,k B Q A,k B Q E,k B T B,k D G G,k E B G,k B Q D,k B F M,k D I K,k E Q Q,k D J D,k E J J,k B M D,k E K T,k E L B,k E S R,k B F R,k E L A,k A O J,k B G T,k A O I,k B G B,k E T A,k D A D,k D D G,k E S T,k A D I,k D S S,k A I O,k B G D,k B G E,k E S S,k B G F,k D F M,k D G S,k A T L,k D L A,k E L D,k A S S,k B M T,k E F M]),
  ([P B E G,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k E S B,k E S L,k E T B,k B G K,k B I M,k A A F,k B K O,k B K R,k B E M,k A S B,k A F M,k A G L,k D D K,k D Q B,k B Q A,k D A O,k D G G,k B Q D,k D J L,k A D G,k A D I,k B R A,k D O S,k E Q Q,k E M K,k D D A,k D D G,k A S E,k B E I,k E A G,k E E E,k B J G]), ([N D Q R,P B E I,N A D F,N B E G,N M R S,P M O R,P J L R],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k A D Q,k B G K,k A A F,k A M G,k E E G,k B E M,k A G L,k B M D,k E F I,k E E F,k E E I,k B I Q,k E M G,k E F K,k E M D,k B E I,k B J G,k B K B,k E E E,k E F L,k D L E,k A S Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P B E I,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E S B,k E S L,k E T D,k A M F,k B G K,k B K K,k B K M,k A A F,k B K O,k B K R,k A E R,k B E M,k A S B,k A F M,k A D Q,k D O T,k B Q A,k A K D,k B T B,k D G G,k B Q D,k D J L,k D I K,k A K B,k E Q M,k E Q Q,k A K M,k B L Q,k E T E,k D A D,k D D G,k A B R,k D S K,k D S M,k D L Q,k E F J,k A S Q,k B I Q,k E F R,k E M J,k B K B]), ([N A B E,P I L M,N B D Q,P F K Q,N B E I],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k A S S,k A A F,k B K O,k A E R,k A S M,k B Q A,k D S K,k D I K,k E F S]),
  ([N G L M,P I L M,N A D Q,N J Q R,N M R S],[k A A A,k A A B,k A A G,k A L G,k B K B,k B I M,k A A F,k A L I,k E M J,k B A F,k D O M,k A D A]), ([P I J Q,P G L M,N A D Q,N G J M,N G I L,N A D E,N B D Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k B I M,k A A F,k A L E,k D E K,k D T B,k B Q A,k A L D,k A T J,k A T F,k E F L,k D O I,k D G S,k B D T]),
  ([P E G L,N G I L,N G J M,P F K Q,P A B E,N A D Q,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k B I M,k A A F,k B K O,k A E R,k E F L,k B Q A,k D G S,k D I K,k B D T,k E F R,k B S A,k D O K,k D Q A,k D L M,k A T F]), ([N B E F,P B G J,N G I L,N A D Q,P F K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k B I M,k A A F,k B K O,k A E R,k D Q A,k B Q A,k A T F,k D I K,k D L M,k B B F,k D O K]),
  ([P I L M,P E G I,N F Q R,N M R S,N A D Q,N B D Q,P J K Q,P E G J,N B E I,N J Q R,P M O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k E T I,k D O J,k A M G,k B K O,k A E F,k A G J,k B F D,k B M D,k E L F,k A B K,k A K B,k E L B,k E J I,k E T G,k E T J,k E T K,k E M K,k A T J,k B B T,k D E L,k B D S,k E T L,k B S A,k D O F,k E F Q,k E I Q,k B J G]), ([P E G I,N A D Q,N F Q R,N M R S,N M Q R,N B D Q,P J K Q,P E G J,N B E I,N J Q R,P M O R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k E T M,k A M F,k A A F,k B M R,k B I Q,k B L L,k E F I,k D G L]),
  ([P D Q R,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k D A D,k D D G,k E S B,k E S L,k E T D,k E T F,k A M F,k B I G,k A A F,k B K O,k B K Q,k B K R,k A E R,k B E M,k A S B,k A F M,k A J F,k B L L,k B Q A,k D K T,k D G G,k D O L,k E B G,k B Q D,k D J L,k D I K,k E Q Q,k D J D,k E J J,k B B M,k E T O,k A S O,k B B I,k E J I,k B M R,k B M T,k D G L,k B B D,k D M J,k D O F,k B D D,k E I R]), ([P G I L,N F K R,N A D F,P F K Q,N D Q R,P F L M,N B E G,N M R S,N F J L],[k A A A,k A A G,k A A M,k A A Q,k A A F,k B K R,k B B D,k E F I,k A K Q,k A S O,k E J I,k B S A,k B M T,k E E J,k E I M,k D M F,k B D D]),
  ([P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k E S B,k E S L,k E T D,k E T F,k E T Q,k A M F,k A A F,k A M G,k B K O,k B K R,k A E R,k A E F,k B A I,k B E M,k A S B,k B L L,k A K D,k B T B,k D G G,k E E F,k B Q D,k A K B,k A B J,k E Q Q,k B L I,k E E O,k E M G,k B M D,k D I S,k E A L,k E A Q,k B B T,k E E I,k A G Q,k B F E,k E T R,k B B I,k B I Q,k E F K,k E F M,k B J G,k A T K,k E E B]), ([N K Q R,N E F K,N Q R S,P F J Q,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k B O S,k B I M,k A A F,k B A J,k B O T,k B Q O,k B K O,k A E R,k B E M,k E O S,k D I K,k B T B,k D G D,k B J R,k B Q E,k A B J,k B L B,k E F R,k E Q G,k A T J,k D I F,k D E K,k B M F]),
  ([P A B E,P B E F,P F K Q,N Q R S,P E G I,P I L M],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k A A Q,k A B A,k B S A,k B I G,k B I M,k B K L,k B Q J,k B Q O,k B Q S,k B K O,k B K S,k A E R,k B E M,k B S F,k D I J,k D I K,k A J R,k A K A,k E F J,k E F S,k E T T,k A K S,k B S R,k B T J,k D G E,k D I S,k A E B,k E M A,k A Q K,k A L K,k B B R,k B D F,k A L J,k D L E,k B B O,k D F T,k E F R,k B K B]), ([N E F K,P E G O,P F K Q,P I L M,P R S T,N M R S,N A B E,P E G L,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k A M F,k B G K,k A A F,k B K O,k A E R,k B E M,k B K G,k B Q J,k B Q O,k A G L,k B L L,k A K A,k D I K,k E T T,k E F R,k E F T,k D B D,k D G E,k B K B,k A T B,k B L F,k E I E,k E M A,k E M D,k E F E,k B E G,k D T L,k D F T,k B R T,k A S K]),
  ([P B E F,N B E G,P I L M,P R S T,N M R S,P E G I,P F K Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k E T S,k A A F,k A M G,k B K O,k B Q O,k F A A,k A S Q,k A S R,k F A B,k D D I,k E O S,k B J R,k B L S,k E F L,k D G S]), ([N B E F,N G I L,P L O Q],[k A A A,k A A B,k A A O,k A A Q,k A M F,k B I M,k B B D,k D Q A,k D G Q,k B D R,k A M L,k A M K])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N M R S,P A D K,P R S T,N F K R,P E G L,N L M R],[k A A A,k A A M,k A A O,k A A Q,k B K B,k A M G,k E F L,k B M D,k A K K,k E D M,k A K E,k D A B,k B L I]), ([P E F K,P A B E,P R S T,N I L O,P I L M,P I O R,P B E F,P E G L],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k E T S,k B S B,k B S E,k D L T,k D Q E,k B G K,k B K O,k B K R,k A G O,k B Q O,k A G L,k B T R,k B E G,k E A O,k E K R,k F A F,k D A K,k E L J,k D M T,k E I O,k B A O,k E A K,k B B R,k A D T,k D L E,k B S K,k D O D,k E O M,k B E T]),
  ([P A B E,P E G I,P I L M,P B E F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k B G K,k B I M,k B K O,k B K R,k A E R,k B E M,k A S A,k B O O,k B Q J,k B Q O,k F A A,k A G L,k B S F,k A R T,k D I K,k B I L,k E K A,k D G E,k B J J,k E M A,k A L J,k B E G,k B B O,k F A G,k E F R,k E F S,k B B R,k D L Q,k A B Q,k B T R,k E A O,k D L E,k B T D,k B T F,k E M D,k B K B,k D A K,k E O M,k D O D,k B E T]), ([P B D F,P M R S,P R S T],[k A A A,k A A B,k A A M,k A A O,k A A Q,k B K R,k B E M,k D E I,k D A S,k D R T,k E O M,k B E T]),
  ([P M R S,N A B E,P I L M,P R S T,P E G I],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k D K R,k E T S,k F A J,k A M F,k B G K,k B K R,k B K S,k A E F,k B E M,k A R R,k B K G,k B Q J,k B L O,k A G L,k D J R,k E Q A,k A Q K,k E A L,k D G E,k A T B,k A M I,k E M A,k B M F,k B E G,k E A O,k A S K,k D O S,k A S R,k E G K,k A K L,k E D O,k D I I,k B R L,k A Q D,k D R G,k A Q B,k E I I]), ([N G L M,P J M S,P B E F,P I L M,P E G I,N B D F,P F I L,P R S T,N L M Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k A L G,k E T S,k F A I,k B A G,k B K A,k B I M,k B K Q,k E J F,k A L I,k B K G,k F A K,k A Q A,k E O T,k A D A,k B K B,k D G E,k D L K,k D F T,k E M D,k A S K,k D O S,k A S R,k E G K,k E I E,k E F D,k D T L,k B R T]),
  ([N F J M,P F I L,P I L M,P E G I,N B D F,P B E F,P R S T,N L M Q],[k A A A,k A A B,k A A J,k A A Q,k E T S,k F A I,k B I M,k B E R,k B F A,k B Q O,k F A L,k E F L,k A S Q,k D O S,k D Q B,k E A F,k D B Q]), ([P D K M,N J M Q,P J M R,P R S T,N A B E,P A G I,P E G I,P M O S],[k A A A,k A A B,k A A J,k A A L,k A A M,k E T S,k B I M,k B K O,k B K G,k D L K,k D D B,k E F F,k A D G,k D L J,k D Q B,k B R T,k A S R,k D T M,k E I I]),
  ([N I L O,N B D F,P R S T,P E G I,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E T S,k B A D,k B I R,k B I T,k B G K,k B I M,k B K L,k A A F,k A M G,k B K Q,k B E M,k B K G,k B Q O,k F A E,k A G L,k E O R,k B I Q,k B E G,k D G E,k F A I,k A M I,k E L T,k D L K,k F A K,k B Q F,k F A M,k B M D,k D G S,k D G T,k E D M,k B L S,k B M B,k F A O,k E A O,k A S K,k D O S,k A S R,k E G K,k E I I,k D R G,k D T M,k B R M,k B R T,k E Q S,k E F D,k B M I]), ([P J K Q,P E G I,P I L M,P R S T,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A I,k B I M,k A A F,k A F M,k B K O,k B E M,k B O T,k F A K,k A K D,k D G E,k D G D,k A K B,k E O S,k B L B,k F A D,k B Q E,k D D K,k D Q B,k E Q G,k B M F,k D B R]),
  ([P E G I,N G I L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k B G K,k A A F,k A M G,k B K O,k A E R,k B E M,k B I E,k B Q J,k B Q O,k A G L,k B I Q,k F A E,k F A I,k F A R,k F A K,k E L T,k E M A,k B M D,k B Q F,k A L K,k B E G,k F A Q,k A L J,k A D F,k B Q T,k D A M,k D A Q,k D B A,k D D A,k A S E,k A S I,k B L I,k E M D,k E M I,k E F K,k B K B,k E B D,k B J G,k E A J,k B A A,k D L B,k D L G,k D T S,k D L S,k B T A]), ([N G I L,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E T S,k F A S,k A M F,k B G K,k A A F,k B K O,k B E M,k B O T,k B Q J,k A I E,k B B I,k B F O,k A M E,k D G D,k A I D,k E M A,k B F M,k B L B,k A K D,k B T B,k D A O,k D G E,k D G F,k B M K,k E O S,k A Q Q,k D F G,k B Q E,k B L I,k A S J,k D L A,k E Q G,k E E F,k A S S,k D I F,k B R R,k B M F,k D S M]),
  ([P L M Q,P J K R,P B E J,P A B D,P R S T,P G L M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k A M F,k A A F,k B K O,k A E R,k B A I,k B E M,k A J J,k A L F,k D K A,k B L L,k B T D,k D F O,k D K I,k E K D,k B G O,k B M O,k D G L,k A B J,k B O K,k E O S,k E F I,k D G E,k A T I,k B L F,k E L K,k E F E,k D E M,k B R T,k A D S,k D T L,k D T O,k D L A,k E I F,k D Q O,k A S T]), ([P L M R,P B E J,N A B E,P A B D,P R S T,P F J Q,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k A M F,k A A F,k B K O,k B K Q,k A E R,k B E M,k B O O,k A J J,k D K B,k B L L,k E K Q,k B G O,k B M O,k D G M,k D I S,k E O S,k B L I,k D G E,k D G J,k F B A,k A M I,k B M S,k E Q S,k B M I,k E F D,k B R T,k D T L,k D T O,k E I G,k D Q O,k A T A]),
  ([N E G L,P F J Q,P A B D,P R S T,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k A S Q,k A M F,k B I G,k B K K,k A A F,k B K O,k B K R,k B K S,k A E R,k B E M,k B O O,k B Q O,k A J J,k A J F,k B G F,k B L L,k D I K,k A J Q,k E J I,k E J J,k B G O,k B M O,k A I M,k E O S,k A T B,k D G E,k F B B,k A M I,k B M T,k B M F,k A Q K,k A R R,k D J R,k D K K,k E D O,k A R S,k A F T,k B R L,k A M A,k D Q L,k D R E,k A T A,k E I D]), ([P M R S,P E G L,P B E G,P A B D,P D K R,P R S T],[k A A A,k A A B,k A A M,k B K K,k B K R,k D J R,k E Q T,k A F T,k B R M,k D Q K])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P F J Q,P A B D,P B E G,P R S T,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T D,k F A T,k F B D,k A M F,k A A F,k B K O,k A E R,k A F D,k B E M,k B Q J,k B Q O,k B L L,k A F B,k D I K,k E J I,k B M O,k E O S,k D G E,k A M I,k B M F,k B R F,k E D O,k D Q I,k F B E,k A F R,k B M T,k A F Q,k D G M,k B E O,k D Q M,k E D F,k D T Q,k B R J,k B R T,k D Q K,k E F F,k A F S]), ([P B D K,P J L O,P E G L,P A B D,P L O Q,P B E G,P K Q R,P D K R],[k A A A,k A A L,k B R J,k B R L,k E D F,k B L I,k D Q I,k B R B]),
  ([P L M R,P E G L,P A E G,P A B D,P R S T,P B E G,P D F L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D A F,k E T S,k A M F,k B K K,k A A F,k B K O,k A E F,k B E M,k B Q J,k B J R,k B L L,k E O S,k D E Q,k D G M,k A G Q,k B E O,k D Q M,k B F E,k A F F,k E D R,k A F E,k F B G,k D Q K,k A F S,k B T Q,k E F F,k D M B,k B R T,k D M E,k D T R]), ([P E G L,P A B D,P R S T,N B D F,P B E G,P D F L,P L Q R,P A E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k F B I,k A M F,k B K M,k A A F,k A R F,k B K O,k B K R,k A E R,k B Q J,k B Q O,k B L O,k A Q F,k D I K,k E J I,k B M T,k D A K,k D J R,k F B E,k E A Q,k A G G,k E D S,k B E O,k A L A,k E D F,k B A S,k D Q I,k B R E,k D M S,k E O M,k A E S,k B E T]),
  ([N D K R,P D F M,P R S T,P A B D,P B E I,P D G L,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k E D T,k A M F,k A A F,k B K R,k A E R,k A S A,k B Q J,k B L O,k A G D,k E D Q,k A R T,k D K D,k E A Q,k E J I,k B O D,k B E O,k B G O,k B M T,k E E A,k D A K,k D Q J,k B R E,k D M S,k E O M,k A E S,k B E T]), ([N D K M,P A B D,P E I L,P B E I,P L O Q,P K Q R,P D K R],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A Q,k A M F,k B K K,k A A F,k A F T,k B L L,k D Q L,k E A Q,k B R J,k B R L,k B E O,k B L I,k E D F,k B R B,k D Q J]),
  ([P A B D,N B D F,P R S T,N E G I,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k A S O,k B F L,k A M F,k B K L,k A A F,k B K O,k B K R,k A E R,k B E M,k B O O,k B Q J,k B Q O,k A J J,k F B F,k E F G,k B L L,k D I J,k D I K,k A K A,k E G L,k E J Q,k E J R,k E J I,k B I L,k A T A,k B O F,k A T T,k B G O,k B M O,k D Q G,k D Q Q,k A E M,k F B J,k A G K,k B G F,k B F E,k A F F,k F B K,k F B L,k D J R,k E F F,k B M T,k B R T,k D G M,k E K Q,k D Q O,k D E D,k D T O,k B L I]), ([N B D F,N A B E,P R S T,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k E T S,k F A T,k F B M,k B K K,k B K L,k A A F,k B K R,k B O O,k B Q J,k A J J,k A S F,k A S J,k D F A,k D F J,k D F L,k E A D,k A T T,k A F T,k D B T,k D J R,k D L R,k B M T,k A I Q,k D F Q,k B G F]),
  ([P B D F,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A J,k F A T,k A M F,k A A F,k B K O,k A E R,k B E M,k B I E,k B O O,k B Q O,k A J J,k B L L,k D B B,k B Q T,k D A O,k D A Q,k D A T,k E J I,k A S I,k B L E,k E M B,k B L I,k A G S,k B M T,k D B D,k B F R,k D B E,k B F E,k E K A,k E J T,k E K Q,k D B G,k A T T,k B O K,k B G F,k E K S,k D M D,k D M G,k E B F,k D L S,k D T T,k B T A]), ([P L M R,P B E G,N B D F,N F K R,P F G L,N D K R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k E K Q,k A M F,k A A F,k A E F,k B G F,k B L L,k D Q F,k D E Q,k E D R,k A G Q,k B F E]),
  ([N D K R,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k F B Q,k B K M,k A A F,k B K O,k B K R,k A E R,k B E M,k B O O,k A J J,k F B O,k A G A,k E D Q,k E D L,k E A D,k E J I,k B L I,k B M O,k D I S,k E O S,k A K S,k E K A,k B B K,k D L A,k F B R,k B T F,k B M T,k D A K,k E O M,k D O D,k B E T]), ([P M R S,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E T S,k F A J,k F A T,k F B S,k B K K,k B K R,k B K S,k A E R,k B O O,k F B O,k D J R,k E Q A,k A Q K,k A F T,k D A B,k D I S,k E A D,k A B O,k A K S,k D L A,k E K A,k B B K]),
  ([N B E G,N E G I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k B B G,k B B I,k B B K,k B B L,k E T S,k A M F,k A A F,k B A K,k B K O,k A E R,k B E M,k A J G,k B O O,k B Q O,k E L G,k B L L,k E K A,k D I K,k A K R,k E J I,k E J J,k D I S,k B M O,k B B M,k B L I,k E O S,k D E M,k D G E,k E L L]), ([P J K R,P L M R,P F G L,P B E G,P A B E],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A B D,k A M F,k B I M,k A A F,k B E M,k A B B,k E F G,k B L L,k B T D,k A B S,k D G M,k D L A,k A A T,k D F Q,k B S M,k B G F,k D Q M]),
  ([N E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k F B Q,k F B S,k F B T,k F D A,k B K L,k A A F,k B K O,k A E R,k A E F,k B Q J,k B Q O,k A J J,k F B O,k A E J,k D I K,k D F A,k E J I,k B M T,k F D B,k B L I,k D A B,k D I S,k D M A,k E K Q,k A I Q,k B G F]), ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k E T S,k F A T,k F D D,k A M F,k A A F,k B K O,k B K R,k A E R,k B Q O,k E F I,k B L L,k D I K,k D G M,k E A Q,k E J I,k D J R,k B M T])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P I L O,P M O R,N J K R,P L O Q],[k A A A,k A A B,k A A M,k A A O,k A A Q,k F D E,k E M A,k E M E,k B K O,k B E M,k B Q M,k D G F,k E Q E]), ([N G L M,N A B D,P I L M,N D K M,N J K R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k B G M,k A A F,k B K Q,k B E M,k B Q S,k A G L,k A L S,k B J Q,k B K D,k F D F,k B E G,k E A O,k A S K,k D A O,k D A R,k E L T,k B J T,k D E G,k E O K,k D R T,k B E S]),
  ([N I L O,P D I R,P E G I,P B D K,P M R S,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k F D E,k B G K,k B K L,k A A F,k A S E,k B O B,k B K O,k B K R,k B K S,k B E M,k B Q S,k A G L,k B Q A,k D B T,k D D D,k A Q K,k B E G,k E A B,k E A G,k D G I,k A L K,k B I Q,k A L J,k E A O,k F D G,k A S K,k E A J,k D A O,k D A R,k B A A,k B L E,k E M Q,k D L B,k D L G,k A F K,k D L S,k B S S,k B S T,k D R T,k D T F,k B E S,k B J F,k E O K]), ([P B D F,P O R S,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A A F,k B K O,k B E M,k B Q A,k D A O,k D A R,k E M B,k B J D,k D E F,k E O J,k D R T,k B E R]),
  ([N J K Q,P O R S,P B D J,N G I M,P D F I,P I O Q,P I L O],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A Q,k F D E,k B G L,k B L E,k E M A,k A A F,k A D G,k B K Q,k B Q S,k A G L,k B Q K,k B Q A,k D D F,k E M B,k E B O,k B E I,k B E L,k E B M,k E M R,k B J F,k D B M,k E R B]), ([P D K R,P B E G,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k F D E,k B G K,k B I M,k A A F,k A F I,k A F O,k B K O,k B K Q,k B K S,k A G L,k D D K,k D D L,k D Q B,k B Q A,k A F J,k A Q K,k B M J,k A D G,k A Q G,k D B L,k B R G,k D D A,k D B J,k A S E,k F D I,k B L A,k E A G,k A M T,k E M E,k B Q M,k D D E,k F D J,k E B A,k A A S,k A S K,k B J I,k E A O,k F D K,k A T D,k A F M,k D B K,k E Q E,k B J D,k B Q D,k D D R,k E Q K,k B E K,k D B S,k E O A]),
  ([P J K Q,P B E G,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F D L,k A M F,k B G K,k B I M,k A A F,k A F M,k A O O,k B K O,k B K R,k B E M,k A G L,k A I B,k D D K,k D Q B,k D Q D,k B L L,k B Q A,k A G D,k D A O,k D G F,k E D L,k D D M,k B R A,k B S L,k A Q G,k E A Q,k D O S,k A S E,k D B J,k E F I,k E A G,k B J K,k B I Q,k E A O,k A T D,k B E G,k E M E,k B Q M,k E Q E,k B J D,k B Q D,k D D R,k E Q K,k B E K,k D B S,k E O A]), ([P D F I,P B E G,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k F D L,k F D M,k A M F,k B G K,k B I M,k A A F,k B K O,k B K R,k B E M,k B L E,k A G L,k D D J,k D Q B,k B L L,k B Q A,k A G D,k E D L,k A G G,k B M E,k E M B,k E A Q,k E B S,k B E I,k E F I,k E G D,k D G B,k B I Q,k B J I,k E A O,k E B O,k B E G,k B E L,k E M E,k A O F,k B Q M,k D E F,k F D K,k D S B]),
  ([P B E G,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k F D E,k F D L,k F D M,k F D O,k A M F,k A A F,k B K O,k B K R,k B E M,k B Q S,k B L E,k D O S,k B L L,k B Q A,k A G D,k E D L,k B Q T,k D A R,k D A T,k A S E,k A S I,k E M Q,k E F I,k E A G,k B I Q,k F D J,k F D G,k B I F,k B Q M,k E A J,k E D I,k E L M,k B A A,k D L B,k D L G,k D L S,k B S S,k B S T,k D R T,k D T F,k B E S,k B J F,k E O K]), ([P B D F,P I L M,P E G L,N J K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k A A F,k B K O,k A D E,k B E M,k B Q A,k A D G,k B Q T,k D D A,k A S E,k F D G,k E A J]),
  ([N D K M,P G L M,P A B D,P K Q R,N G J M,N G L O,P B G I,N D F I,N I J Q,P J R S,P G O R,P E G L],[k A A A,k A A I,k A A J,k A A M,k A A O,k A A Q,k F D E,k A L L,k A L R,k E A J,k A M D,k B K Q,k A E F,k E F L,k B Q S,k E A Q,k B A K,k B A L,k E F I,k E G K,k E I K,k B I Q,k D I E,k B T I,k E E Q,k B M G,k E M J,k D L F,k B Q I,k A T G,k D I B,k D R K,k E J B,k B R J,k B R O,k E B J,k E R B,k B J L]), ([P G L M,P A B D,P A G I,N B E G,P G O R,P M O R,P K Q R,N G J M,N G L O,P B G I,N D F I,N I J Q,P M R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k B B O,k B I M,k A R L,k B K O,k B K Q,k A E R,k B Q S,k E F L,k D Q A,k D I K,k D I B,k E F R,k A L M,k B J O,k F D S,k B T R,k D J Q,k E E O,k D L T,k B J L,k B R Q,k A S R,k D L K,k E J B,k D S R]),
  ([N E F M,N A D F,P I L M,N D K M,N D F I,N I L O,N B E G,N F M Q,P I O Q,P G O Q],[k A A I,k E I A,k E G T,k B A O,k A S R,k E A K,k D L E,k B B R]), ([P E F M,P M Q R,P A B D,N I J Q,P J R S,P G O R,N B E G,P B E F],[k A A A,k A A J,k A A M,k A A O,k A A Q,k F D E,k A M D,k B K Q,k B Q S,k D A I,k D J Q,k D M T,k D R D,k A S R,k E G K,k E I K,k D I E,k E E Q,k B M G,k B R O,k E R B]),
  ([P E G O,P M Q R,N E F M,P G O Q],[k A A J,k A A O,k A A Q,k F D E,k E G T,k E G K,k B Q S,k D I E,k D J B,k A O T,k A E T,k B E T]), ([P I L M,N D F I,N I L O,P E G I,P G O R,P A G I,P M O R,N G J M,N G L O,P B G I,P M R S,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k F D E,k F D Q,k A M I,k B I O,k B L E,k E L T,k A E L,k A M D,k B K Q,k B K S,k B E M,k B Q S,k B B O,k D Q A,k A Q K,k D G I,k A M J,k F D R,k B M J,k A S J,k F D T,k B J T,k D A I,k D J Q,k F E B,k F E D,k A I I,k A S R,k B A O,k E A K,k B B R,k D L E,k B T E,k D O D,k E O K,k B E S])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N I L M,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k A M F,k A A F,k B K Q,k B Q S,k B I Q,k B L L,k E F I,k D G L,k E A Q,k B M R,k D J Q]), ([P L O R,P A B E,N A D K,P I L M,N J K R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k B G M,k E M D,k E M E,k A R G,k A B Q,k B K O,k A E R,k A R B,k D L Q,k D I L,k B B R,k E J I,k E F S,k F A E,k D L T]),
  ([P A B E,P D K M,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F E F,k B G K,k B I M,k A A F,k A M G,k B K O,k B K Q,k B K R,k B K S,k A E R,k A E F,k B E M,k B Q A,k B T S,k A Q K,k A E J,k A Q G,k A B Q,k D G I,k A B L,k D G D,k D L Q,k F E G,k B L A,k B Q M,k D I O,k D J M,k B J Q,k B L R,k B Q D,k D G S,k B B E,k E F K,k E F L,k D L T,k B J D,k A T J,k E G G,k E M B,k D E K,k B D A,k A K D,k D G F,k E O A,k E Q K,k D I G]), ([P F J M,N A B E,N G I L,P E G O,P D K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F D E,k B I M,k A A F,k A M G,k B K O,k B K Q,k B K R,k D I B,k B Q S,k B Q A,k D D D,k A O Q,k D J Q,k D G S,k A D G,k B M A,k B L R,k D J M,k E E O,k B K J,k B Q M,k E J B,k E M E,k B A D,k D L J,k D L K,k B R Q,k D S R]),
  ([P D K M,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F E F,k F D Q,k F E I,k A M F,k B I M,k A A F,k A F L,k B K Q,k B K R,k B K S,k A E R,k B E M,k B Q S,k A S Q,k A S R,k B L L,k D D D,k A Q K,k D I M,k D J Q,k A D G,k D G I,k E J I,k F E J,k A K J,k B E R,k E F L,k E F O,k E R I,k B A F,k B J Q,k A T B,k A D A,k D J K,k E E M,k D L J,k B K J,k B R Q,k E I T,k D S O]), ([N O R S,P J K Q,P I L M,N D K M,N B D F,P B E J,N J K R,P E G O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k F D E,k A M J,k B G M,k B K L,k B K O,k A E R,k B E M,k B K J,k B Q M,k B Q Q,k B M J,k A G L,k D G F,k E I K,k E I T,k E M E,k D I L,k E F A,k D S O,k B E G,k E J I,k E A O,k B J A,k A S K,k E Q I,k B R S]),
  ([N M O R,P E G L],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k A A F,k A M G,k B J Q,k B Q A,k B L R,k E F L,k D G S]), ([P J K Q,P M O R,P I L M,N D K M,N B D F,P B E J,N J K R,P E G O],[k A A A,k A A B,k A A M,k A A O,k A A Q,k F E L,k B K O,k B E M,k E Q E,k D G F]),
  ([P G L O,P A B D,P K Q R,N D K M,P E G L,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k F D E,k E G J,k A M F,k B I M,k A A F,k E G E,k B Q S,k E J O,k B L L,k B M E,k E A Q,k E B S,k A T Q,k B T T,k D M O]), ([N Q R T,P E G O,N I J Q],[k A A J,k A A O,k A A Q,k F D E,k B M G,k B K I,k B Q S,k E G K,k D I E]),
  ([P F J M,P A B D,N L M Q,P O R S,N G I L,N J K Q,N D K M,P E G L,P Q R T],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k F E M,k B L E,k A M F,k A J T,k A M G,k B K Q,k A E T,k B L M,k D J A,k E A Q,k F E Q,k B E O,k B K D,k E M A,k B I S,k E O G,k E R E,k D G K,k D I A,k E R B,k B M A]), ([N A B D,P E G L,N D K M,P I L M,N J K R],[k A A I,k F D G,k A S E,k E A J]),
  ([P F J M,P A B D,N D K M,P B E J,P E G O,N L M Q,N G I L,N J K Q,P E G L,P M R S],[k A A A,k A A M,k A A O,k A A Q,k F D E,k A M I,k B L E,k A M G,k B K Q,k D I B,k A E F,k F E R,k A M O,k F E S,k B M J,k B K J,k E I K,k E J B,k E E Q,k D R G,k B R J,k B R O,k E B J,k E R B,k B M A]), ([N A B E,N B E G,N D K M,P M R S,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A S Q,k A S R,k A M F,k A A F,k B K Q,k B K R,k B K S,k A E R,k A E F,k B E M,k B Q S,k F E M,k B L L,k A Q K,k D I M,k E A L,k E A Q,k D G I,k E J I,k A T B,k F D R,k F E T,k F E O,k A M I,k E L T,k F E R,k F F A,k B E S,k E R I,k E O K,k E R B,k D G K]),
  ([P E G L,P I L Q,P I L M,N D K M,N E F M,N F M Q,N B E G,N A D F,P I O Q,P K Q S,P A B E,N J K R,N L Q S,N L M Q,P F J M,P Q R T],[k A A A,k A A G,k A A M,k A A O,k F D E,k A T R,k B F K,k E G S,k F E T,k B I J,k E M F,k E K J,k A J T,k B K Q,k A S D,k A A T,k A J S,k A L T,k D G F,k D A J,k E R B,k E L S,k B K E,k F E S,k D O A,k D G K,k A R I,k B K J,k E M O,k E M L,k A M B,k B D G,k F E A,k E A O]), ([P Q R T,P M Q R,N B E G,N D K M,N J K R,P E G I,P A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F E F,k B G M,k E M I,k A M F,k A A F,k B K Q,k B K R,k B E M,k A S D,k D K Q,k A G L,k B L L,k B Q A,k D A J,k D J T,k E R B,k A Q J,k E Q F,k B E J,k E A Q,k E G B,k D G K,k A T Q,k B B D,k B E Q,k E M S,k E O K,k A A T,k D M T,k E O I,k B E S,k D O A,k B J B,k A E T,k D O D,k E M M,k D J B,k A L B,k E G R,k E G I,k B J I,k E I A,k F F D,k B B O,k E L O,k B Q M,k E M R,k B D B,k B D K,k D L E,k D L Q,k E B O,k A B Q,k B T T])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P M Q R,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F E F,k F D Q,k F E K,k A M F,k B G K,k A A F,k A R K,k B K O,k B K Q,k B K R,k B K S,k A E R,k A E F,k B E M,k B Q S,k F F B,k A G L,k A I B,k B L L,k B Q A,k A Q J,k A Q K,k D I L,k A E J,k D A I,k E A Q,k D G E,k D G I,k E J I,k D F D,k A T Q,k A M I,k E M B,k F F E,k A A T,k B E I,k B O Q,k B Q K,k F E R,k D O A,k E I J,k E M A,k B A L,k B B Q,k A L J,k B A D,k B D F,k B D R,k E A I,k E A O,k F E E]), ([N Q R T,P I L M,N M Q R,P K R T],[k A A A,k A A B,k A A O,k A A Q,k B Q G,k A Q S,k B E M,k E L T,k D G G]),
  ([P J K S,N D F I,N F K Q,P E G I,N I M O,P A B E,P B E F,N M Q R],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k B O J,k B K O,k B E M,k E K I,k A K I,k B T E,k A K G,k D L E,k B S D,k B B T,k E F Q,k E G M,k B J F]), ([N E F K,N D F I,P A B E,N I M O,N F K Q,P O R S,N J K S,N M Q R,P E G I],[k A A A,k A A J,k A A M,k A A O,k A A Q,k B O J,k A M G,k B K O,k B M A,k E K I,k E F Q,k B J D,k B J F,k E O J,k E G M,k B E R,k B B T,k B T G,k D L E]),
  ([N D F I,P O R S,N I M O,P E G I,P K Q R,P A B E,P B E F,N M Q R],[k A A A,k A A L,k A A M,k A A O,k A A Q,k F D E,k A M G,k A E R,k B Q R,k B M A,k D I Q,k F F I,k F F J,k D L T,k B T T,k E B R,k B E R,k E F K,k E O J,k B J D]), ([N D K Q,P D F I,P E G I,P F I M,N M Q R],[k A A A,k A A M,k A A O,k A A Q,k E B M,k A M G,k B J F,k B M A,k E F K,k E B R]),
  ([N A D K,N F K Q,N M Q R,N I M O,P E G I,P A B E,P B E F],[k A A A,k A A B,k A A J,k A A L,k A A M,k D L T,k B G K,k B O J,k A B Q,k B K O,k D L Q,k E K I,k B B T,k E F Q,k E G M,k B J F]), ([N J K Q,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F E F,k F D Q,k F E K,k F F F,k B G L,k B L E,k A M F,k A A F,k A M G,k A E R,k B Q S,k E L T,k F F B,k A G L,k B L L,k B Q A,k B M A,k D I Q,k B J T,k E A Q,k E M B,k B B D,k B E I,k F F M,k B T T,k E B R,k F F L,k E F K,k E F L,k F F I,k F F K,k B B O,k E M Q,k B Q M,k E L M]),
  ([N B E I,P E G I,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A D O,k F E F,k F E K,k F F O,k A M F,k B I M,k A A F,k B K O,k B K Q,k B K R,k B K S,k A E R,k B A I,k B E M,k F F B,k B L L,k B Q A,k A Q K,k D I M,k A K D,k B T B,k D G F,k E A Q,k A Q G,k D G I,k A K B,k A B J,k B B D,k D G D,k B S A,k B L A,k E F Q,k E F S,k A T K,k B B R,k E M E,k B Q M,k E Q E,k B J D,k B Q D,k F E M,k D E O,k E Q K,k A T J,k B D A,k D I G,k D E K,k E O A]), ([P E G I,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F E F,k F D Q,k F E K,k F F F,k F F O,k F F Q,k B E A,k B G K,k A A F,k B K O,k B K Q,k B K S,k B E M,k F F B,k A F M,k A D T,k A G L,k D O T,k B Q A,k A Q K,k B T B,k D G F,k B S G,k D L Q,k B S J,k A B A,k A Q G,k D G I,k D L E,k E G A,k B S L,k B T M,k E A O,k B J F,k A E A,k B I B,k B E G,k B S I,k E M E,k B Q M,k E Q E,k B G Q,k B Q D,k D G A,k E Q K,k B D J,k B T O,k E O A]),
  ([N G I M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F F R,k A M F,k B G K,k A A F,k B K Q,k B K S,k B E M,k A I G,k B B J,k B F R,k B F S,k A M E,k B Q A,k A Q K,k A I F,k A M S,k E M Q,k B F M,k A Q G,k E M B,k D G I,k A M T,k B T E,k D A R,k D G K,k E E T,k D G D,k A K D,k D G F,k E M G,k A J B,k B L A,k B L D,k E O B,k B Q D,k A Q M,k D F G,k E Q K,k B Q E,k A S J,k D L A,k D I G,k B R S,k A S S,k E M T,k D S M]), ([N A B D,P A E G,N M O R,P G I M,N B D F],[k A A A,k A A G,k A A I,k A A J,k A A M,k A S J,k A J M,k A A F,k A S F,k B K O,k E A M,k B Q A,k D D A,k D F B,k D F S,k D L R,k B G I,k A I S]),
  ([P J K Q,P D Q S,P A B D,P O R T,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k A A F,k A O O,k B E M,k B Q A,k D D T,k D S S,k A Q G,k B R S,k D D S,k E Q K,k B L A]), ([P K Q R,P A E G,N M O R,P A B D,P B F J,P F G M,P D K Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A G G,k D A A,k A A F,k A M G,k A E R,k A D K,k B E M,k A S D,k A G F,k B Q A,k B L R,k D I R,k D M B,k B R Q,k D D Q,k E K F,k A G T,k B G I,k B F I,k D M L,k D T A]),
  ([N M O R,P D F M,P B E I,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F F R,k F F S,k B E A,k A A F,k A R K,k A M G,k B K R,k B K S,k A E R,k B E M,k A J M,k A D T,k B M M,k B Q A,k B Q D,k B L R,k A Q K,k D I M,k D K E,k D D Q,k D G S,k D G I,k E J I,k B G Q,k A G T,k B E T,k B L J,k A T S,k D R M,k B F I,k F F G,k D B I,k E D D,k F F T,k F G B,k B L E,k B R A,k F G A,k D Q T,k E F B]), ([P K S T,N D K Q,P O R S,P B E I,P A B D,P D F I,P M O R],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k A A Q,k B G K,k B K O,k B A I,k B E M,k A G L,k D A G,k E O Q,k A E E,k D G K,k A G E,k E M R,k E O J,k E B B,k B E L,k B M E,k E A S,k E B O,k E B S,k D M S,k B I A,k B F B,k D S F,k D S G,k E E S,k B R O])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P L O Q,N B D J,N D K M,P B E I,P D F I,N D K Q,N J K Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k B G L,k E M A,k A M F,k A A F,k A G L,k B L L,k B E G,k E A Q,k E A O,k B E O,k B G O,k E D F,k D Q J]), ([N D K Q,P M O R,P O R S,P B E I,N I M Q,P D F I,P A B D],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k A A Q,k F G E,k A R L,k A M G,k B K O,k B K Q,k B E M,k B L K,k D J M,k E B Q,k B R D,k B L G,k F G F,k A Q T,k B Q K,k B O L,k B Q L,k E R B,k B G S,k B M A,k D Q T,k D I A,k D J J,k B E R]),
  ([P D F I,P B E I,P O R S,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F F R,k F F S,k B K K,k A E K,k A A F,k B K O,k B K Q,k A E R,k B E M,k B Q S,k B A K,k A J M,k A F G,k A J L,k A E I,k A E Q,k F G D,k D E F,k D F E,k D J M,k E Q E,k D R S,k A F T,k E A M,k D G F,k A S J,k B L E,k D I Q,k E J T,k F G G,k B R J,k B T T,k D Q L,k D R F,k D M Q,k D M R,k B G O,k A J D,k B G S,k E A O,k B I A,k B A B,k E K A,k E M A,k B A E,k B Q K,k E M R,k E R B,k D G K]), ([P M O R,P D K Q,N J K R,N E G I,P G I M,P B E I,P O R S,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F D E,k A R O,k D K O,k B K K,k A A F,k B K O,k B K Q,k E J E,k A E R,k B Q S,k A R M,k D J M,k D K L,k E Q E,k B Q T,k F G I,k A F T,k B R K,k D G F,k B A R,k D Q L,k D R F,k D R J,k B L E,k B G O,k A J E,k B T T,k D I Q,k E J I,k B I A,k D M R,k E J T,k B D R,k E K A,k B G S,k E K G,k B A E,k B Q K,k E M R,k E R B,k D G K]),
  ([N M O R,N B D F,P B E I,P M R S],[k A A G,k A A J,k F F S,k F G D,k A A F,k D Q S,k B Q A,k B G Q,k D K E]), ([P J K S,P E I M,P M O R,P O R S,P B E I,N D K Q,P Q R T,P A B D],[k A A A,k A A B,k A A L,k A A M,k A A O,k A A Q,k B R D,k A M G,k B K Q,k B E M,k D Q T,k D G K,k D J K,k E R B,k B E R,k B M A,k E B R]),
  ([P E I M,P D G I,P A B D,P B E I,P O R S,N E G I,P M O R,N D K Q,P Q R T],[k A A A,k A A J,k A A M,k A A O,k A A Q,k D D O,k F G L,k A M G,k B K O,k B L K,k E M R,k E O J,k A M M,k D A G,k D J M,k B F T,k B M E,k D R F,k E A T,k E D E,k E B S,k B R O,k D M S,k B I A,k B F B,k D S F,k E E S]), ([N L O Q,N I M Q,N E G I,P O R S,N I M O,P A B D,P B E I,P M O R,N D K Q,N B D G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B O B,k B Q K,k B K O,k B K Q,k B E M,k A M R,k D K L,k E J I,k B A T,k F G M,k A J E,k B G S,k B I A,k E R B,k E D E,k D G K,k B F T,k E M R]),
  ([P A B D,P B E I,P O R S,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F F R,k F F S,k F G I,k A M F,k B E A,k A A F,k B K O,k B K R,k B K S,k A E R,k B E M,k B Q S,k A E L,k A D T,k B L L,k B Q A,k A Q K,k D I M,k B Q T,k D K E,k D G I,k A D D,k B A R,k F G K,k D E F,k D J M,k E Q E,k F G J,k D S D,k E A Q,k D G F,k A G Q,k B E O,k B L E,k D I Q,k E J T,k F G O,k E D F,k E K G,k B F O,k E J I,k B G O,k D Q G,k D Q J,k E D B,k B R D,k B F F,k E O G]), ([P M O R,P B D F,P O R S],[k A A A,k A A B,k A A M,k A A O,k A A Q,k B K O,k B E M,k D E F,k D A R,k D R T,k E O J,k B E R]),
  ([P B E I,P O R S,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F F R,k F F S,k F G I,k F G Q,k A A F,k B K R,k B K S,k A E R,k B E M,k B Q S,k A J M,k A S G,k A S K,k B Q A,k A Q K,k D I M,k D A O,k D A R,k F G R,k D B E,k B L E,k B M M,k F G D,k A K S,k E J I,k E K F,k A T S,k B F Q,k B G I,k E M O,k D M K,k D M M,k B I D,k D L S,k E D K,k B S T,k D T I]), ([N M O R,P E I L],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k F E M,k A A F,k B K O,k A E R,k A I D,k B M M,k B Q A,k E J I,k D I K]),
  ([P L O Q,P F L O,P K Q S,P B E G,N B D F,N D K L,N I O Q,N L O R,N J K S,P J L O,P F G L],[k A A A,k A A G,k A A J,k A A L,k A A O,k A O D,k A R E,k A O S,k B O O,k A E R,k B J B,k B L E,k E A D,k D I Q,k A S J,k E K E,k B G G,k D Q F,k D Q K,k E D B,k B R J]), ([N J K S,P E I L,P A B D,P B E G,P F G L,P O R S,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F G T,k B F L,k E M R,k A M F,k B K K,k A A F,k B K O,k B K R,k A E R,k B Q S,k E O J,k F G R,k E F G,k B F T,k B L L,k D E F,k D J M,k E Q E,k A Q I,k B E R,k A D J,k E J L,k A F T,k E A Q,k A O S,k D I O,k A E T,k D S A,k B E O,k B L E,k D J A,k E O G,k D I Q,k B F F,k E K A,k F I A,k B K D,k B O B,k F E Q,k E J M,k A I D]),
  ([P O R S,N A B E,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F F R,k F F S,k F G S,k A M F,k B I G,k A A F,k A M G,k B K O,k B K Q,k B K R,k A E R,k B E M,k B Q S,k A S O,k A B E,k A D M,k A S S,k A T A,k D L D,k A J F,k B L L,k B Q A,k D I M,k A B G,k F G T,k D K E,k D J M,k E Q E,k F G R,k A M M,k E A M,k E A Q,k D G F,k B M E,k A S J,k B A Q,k B E O,k B L E,k B L G,k F I B,k D I Q,k B R D,k B T E,k D G K,k E J T,k E K B,k A B M,k A Q T,k E R A,k B O L,k B J M,k D I D,k E G F,k B A D,k B O B,k B O E,k E J I,k E K E,k D J G,k A T O,k D Q I,k A J A,k B G F,k A I J,k D J E,k E K A,k B M R,k B O Q,k E R B]), ([N F K Q,N B D J,N A B E,N K S T,N E G I,P G L M,P F G L,P G I L,P I O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k E K D,k A M F,k E J S,k E K A,k A A F,k B K Q,k B K T,k B Q S,k B L M,k A I K,k A K O,k A Q L,k A I J,k E J I,k A T A,k B G O,k B M R,k B O A,k D Q J,k E R B,k D G O,k B O G,k B E Q,k D J I])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P G L M,P J K S,N J K R,P I O R,N E G I,P F G L,P G I L,N A B E,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A M F,k E J D,k A A F,k A O K,k B K O,k B K T,k A E R,k A E F,k B Q S,k D G K,k E E T,k B L L,k B Q A,k A Q L,k D I K,k E J I,k B G O,k B M Q,k B O A,k D E R,k D F R,k D G O,k A T B,k A S J,k B R D,k F I E,k D I Q,k B L E,k D G F,k E Q J,k B R S,k D S O,k D S S,k E J A,k D Q O,k A T A]), ([N A B D,P J L O,P L O Q,P G I L,P A E G,P E G J,N B D F],[k A A G,k D L I,k A S J,k D B O,k E A A]),
  ([P J K S,N B D F,N L M R,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A M F,k B G K,k B I G,k A A F,k A O R,k B K Q,k B K R,k B K T,k A E R,k A E F,k B E M,k B Q I,k B Q S,k B L O,k A G L,k A J F,k D G K,k A Q K,k D I M,k F F R,k F I D,k A Q L,k D G I,k E J J,k A S O,k B O R,k B Q M,k A R G,k E M E,k B E G,k B F O,k A J I,k E J I,k F I F,k B O A,k B G F,k E L R,k D E R,k D G O,k A I O,k A T T,k A G Q,k B E O,k D Q M,k B F E,k F I G,k B S O,k B R D,k D M E,k D Q I,k E E A,k E E L,k B R L,k B R Q,k D R I,k D S T,k D J Q,k B J T]), ([P J K Q,N B D Q,N J K R,P I O R,P E I L,N F J L,N A B E,P B E J],[k A A B,k A A Q,k D S O,k B E M,k E J A,k D S S,k A T A,k D Q O]),
  ([P D J L,P J L O,N A B E,N E G I,N J K R,P I O R,P G O Q,P A B D,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A S O,k D J G,k E E A,k E E L,k E M E,k A A F,k A O K,k A R G,k B K O,k B K Q,k A E R,k D G R,k A E F,k B E M,k B Q S,k B Q Q,k B F O,k E D F,k A G S,k D E S,k B R Q,k D I L,k A J J,k B F E,k A T B,k D S L,k E J I,k B G O,k F I J,k B L E,k B T T,k D I Q,k E K A,k A I J,k A T T,k A T A,k D Q O,k F B L,k D M B,k D J Q,k B M R,k D S T,k E K D,k D M E,k B G F]), ([P J L O,N B D J,P K S T,P L R S,P I O R,N J K R,N A B E,P A B D,N E G I,P G O Q,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A S O,k F I K,k A M J,k E M E,k A A F,k A O K,k A R G,k B K O,k A E R,k D G R,k A E F,k B E M,k B Q S,k D Q I,k B M J,k B F O,k B Q A,k A T Q,k D E S,k D G K,k A J J,k D I K,k A T B,k E J I,k B G O,k B M Q,k D Q J,k A T A,k E I L,k E I S,k E J A,k E F A,k E L I,k D A E,k E G O,k D I Q,k B L E,k A O S,k D S O,k E Q J,k B R S]),
  ([P F J L,N I L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k F D E,k A M F,k A A F,k B K Q,k B Q S,k B L L,k D G L,k E A Q,k B M R,k D J Q]), ([P D J L,P I O R,N E G I,P G I M,N A B E,N J K R,P G O Q,P L O R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k E M E,k A A F,k A O K,k A R G,k B K O,k B K Q,k A E R,k B Q S,k B F O,k B Q A,k A J J,k D I K,k E J I,k F I M,k A G S,k B E O,k A G R,k D B O,k F I K,k A D E,k A S J,k D F L,k E A M,k A T T,k D J Q,k D L I,k B M R,k A I L,k D F O,k B G F]),
  ([N B D K,N A B E,N L M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k A D G,k B K R,k B K S,k A E R,k B E M,k B Q I,k A D E,k A Q K,k D I M,k F F R,k F F S,k F I D,k F I I,k D G I,k D K G,k B K J,k B O R,k B Q M,k B L K,k A M D,k E M E,k F I O,k B F O,k A S L,k B B B,k E J I,k F I L,k A O A,k B O I]), ([P A B D,N A B E,N L M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F I Q,k A M F,k A A F,k B K O,k B K Q,k B K R,k B K S,k A E R,k A E F,k B E M,k B Q I,k B Q S,k B L O,k B R I,k B Q T,k A Q K,k D I M,k F F R,k F I D,k E A L,k E A Q,k F I I,k B R L,k D G I,k B K J,k B O R,k B Q M,k A G Q,k B E O,k B E Q,k B L K,k A M J,k A M D,k E M E,k B F E,k E O I,k B R O,k B M J,k B F O,k B F G,k E E R,k E E Q,k E J I,k E K L,k E I L,k B G O,k B O I,k A T A,k F I L,k D Q G,k B R A,k B L E,k A G G,k E D A,k B M R,k D A I,k E O K,k D M S,k E B E]),
  ([P M Q R,P B D F],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k F D E,k B K Q,k B E M,k B Q S,k D A R,k D E G,k E O K,k D R T,k B E S]), ([N A B E,N L M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F I Q,k F I R,k A M F,k B G K,k A A F,k B K R,k B K S,k A E R,k A E F,k B E M,k B Q I,k B Q S,k A S I,k B L O,k A G L,k A Q K,k D D D,k D I M,k F F R,k F F S,k F I D,k D G I,k E A L,k E A M,k B I F,k B O R,k B Q M,k A G Q,k A S J,k E D J,k E M E,k B F E,k D A O,k D B E,k F I S,k B E G,k B F O,k B L E,k E K O,k A J I,k E J I,k A K S,k A T T,k B M R,k D B F,k E K D,k B G F,k D M D,k D M G,k D T G,k D L S,k B S T]),
  ([P K Q R,P B E G,P A B E,N M Q R,P F L M,P L M Q,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A Q,k F D E,k B K K,k A A F,k A A R,k A E R,k A E F,k B E M,k B Q R,k A E J,k B Q T,k D I Q,k D E T,k E K D,k B G F,k E R J,k A I Q,k B T T,k D M A]), ([P B E G,P F G L,P L M Q,N F J L,P A B E,N M Q R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k A A F,k A G S,k A T Q,k B E M,k B F E,k A A T,k F J A,k B L E,k B S L,k B T B,k D Q M,k D L A,k B G F,k D F O]),
  ([N B E G,P I O R,N J K R,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k F D E,k B B G,k B B K,k A M F,k A A F,k B A K,k A O K,k B K O,k A E R,k B Q S,k A J G,k E L Q,k B L L,k B Q A,k E K A,k D I K,k D I Q,k E J J,k B L E,k B B M,k D E L]), ([P J K Q,P B E G,P A B E,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B I G,k A A F,k B K O,k E J E,k A J F,k B Q A,k B T B,k D L A,k D F M,k E A M,k B G D,k B T R,k D L O,k A B Q])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D K M,N J K Q,N M Q R,P A B E,N J K R,P B E G,P M O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k F D E,k A R J,k B I I,k B L E,k B K K,k A A F,k B K O,k A E R,k B E M,k B Q R,k A J F,k B T R,k D J M,k D I K,k D I Q,k A J O,k D M A,k B Q M,k E J K,k F E G,k A I R,k B M R,k B G F,k E R K]), ([P I O R,N M Q R,N E G I,N J K R,P A B E,P G I M,N I M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k F D E,k F J D,k A O F,k A M F,k A A F,k A A R,k A O K,k E J E,k A E R,k B Q R,k F J E,k B L L,k B Q T,k B L E,k F J F,k D I Q,k E A M,k E A Q,k E K A,k A D D,k B A Q,k D L A,k B B A,k F J B,k B T E,k B M R,k E M R,k E A R,k B Q M,k B F O,k E M E]),
  ([N D F G,P I L R,N G M O,P O R S,P B E G,P K Q R,P J M Q,P A B E],[k A A B,k A A I,k A A J,k A A O,k A A Q,k D L A,k A A R,k B K F,k B E M,k B T G,k B Q T,k B T E,k A I A,k B E R,k E O J,k B F I,k B G I,k B T L,k D Q R]), ([P D K M,P B E G,P A B E,N G M O,P O R S],[k A A A,k A A J,k A A M,k B K F,k B K O,k A L O,k B T R,k D J M,k A L Q,k D M A,k B G I,k A I T]),
  ([P B E G,P K Q R,N E G I,N B E I,P O R S,P J M Q,P A B E,P G I M],[k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k F D E,k A J M,k A A F,k A A R,k E J E,k A E R,k B Q S,k B Q A,k B Q T,k D I Q,k E K F,k F J J,k E A M,k B A Q,k D L A,k F J I,k B T E,k B B S,k F I B]), ([P A D F,P M O R,P O R S,P J M Q],[k A A B,k A A O,k A A Q,k B T G,k B E M,k B E R,k B T E,k E O J]),
  ([N J K Q,N M Q R,P A B E,P F L M,P O R S,N E G I,N B E I,P G I M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k B L E,k B K K,k A A F,k A M G,k B K O,k A E R,k B Q R,k B Q A,k B M A,k D I Q,k D I K,k F J K,k B B I,k E J I,k B M M,k B M R,k F I M,k D J M,k F J L,k B B D,k A F T,k E S E,k B T T,k D L T,k D M I,k E G Q,k B D D]), ([N M Q R,P A B E,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k F D E,k F F R,k F F S,k A A F,k A A R,k B K O,k B K R,k B K S,k A E R,k B E M,k D K G,k A Q K,k D I M,k D G I,k F J G,k B F T,k B O R,k E J L,k F G Q,k F J M,k D G F,k F J E,k E Q E,k B B I,k B M M,k E J I]),
  ([N B E G,P O R S,P M Q R,P A B E,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k B B I,k B B J,k B B K,k A M F,k B K K,k A A F,k A R K,k B K O,k B K Q,k B K R,k A E R,k B E M,k B Q S,k B L L,k E J L,k D K F,k D A G,k D J M,k D K L,k A Q J,k A F T,k E A Q,k E J I,k D I Q,k A T Q,k B B D,k B E O,k A M R,k E K A,k A A T,k D M T,k B O B,k B O Q,k D O B,k E R B,k D G K,k E O G,k E O J,k B D Q,k B E R,k A E T,k D O D,k D J B,k E I B,k B D E,k D M F,k D M I,k E D B,k B T T]), ([P O R S,P A B E,P M R S],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k F F R,k F F S,k F G S,k F J O,k B K Q,k B K R,k B Q S,k F J Q,k A Q J,k D A I,k D J Q,k F J K,k E A M,k B E S,k D L A,k D O D]),
  ([N L M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k F I T,k B K Q,k B K S,k B E M,k B Q I,k B Q S,k A Q K,k F F R,k F F S,k F J O,k F J R,k D G I,k D A I,k D J Q,k B O R,k E A M,k F J D,k D L A,k B T E,k D O D,k E O K,k B E S]), ([P A D F,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k F D E,k F J S,k A M F,k A A F,k A E R,k B E M,k B L L,k B Q A,k B T B,k B T D,k B T E,k E M B,k B L I,k E O F,k B F R,k B T K,k B O M,k E K M]),
  ([P B E G,P A B E],[k A A A,k A A B,k A A G,k A A O,k A A Q,k F D E,k F J S,k A M F,k B I M,k A A F,k A E F,k B E M,k A M E,k B S F,k A R D,k B L L,k B F M,k F J T,k D E Q,k D L A,k A G Q,k A E L,k D F I,k B F E,k B M L,k D G I,k E M D,k E M G,k B E E,k B F R,k A E O,k D F K,k D I T,k B O M]), ([N E G I,N B E G,P I O R],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k F D E,k F J S,k B B I,k F J D,k A A F,k B K O,k B E M,k D K B,k D G I,k B M Q,k E Q L]),
  ([P A B E,P I O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k F D E,k F J S,k F K A,k A M F,k B I M,k A A F,k B K O,k A E R,k B E M,k B Q S,k F K B,k A R D,k B L L,k F E F,k D I L,k D G M,k E M D,k A T Q,k B B D,k A K F,k B T D,k D G I,k A K E,k A B I,k A Q O,k E Q L,k B S B,k B L F,k B J S,k A K D,k E F R,k D I E,k A T J,k E M J,k D E K]), ([P E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k F J S,k F E F,k B I M,k A A F,k A M G,k B K O,k B E M,k B Q S,k A O B,k E M D,k A R A,k B Q A,k D G I,k A O E,k A Q O,k E Q L,k F K D,k B L F,k B J S,k B L T,k A K D,k D G S,k D I E,k E F L,k E M J,k A S Q,k D D K])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P J K R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k F D E,k F J S,k F K E,k A M F,k A O M,k B G K,k A A F,k B K O,k B E M,k B Q S,k A M E,k A R A,k A K F,k D A Q,k D G I,k E E F,k B F M,k A Q E,k A K E,k A Q O,k B M L,k E Q L,k A Q R,k B L F,k A M Q,k D F I,k B M Q,k A K T,k A K D,k F K D,k A S J,k D I E,k B R Q,k E M J,k E T G,k D S M]), ([P J K Q,N A B E],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k F D E,k F J S,k F K E,k F K F,k A M F,k B K K,k B K L,k A A F,k B K O,k A E F,k B E M,k A M J,k E M D,k A R A,k A R D,k B L L,k D A O,k D G F,k B M J,k B G O,k B M Q,k F I M,k E M G,k D E Q,k E Q B,k E Q D,k E Q J,k B F R,k A T B,k B O M,k B O R,k D F K,k E K K,k F I J,k A S J,k E F A,k B R S]),
  ([N M R S,N I M Q],[k A A J,k F D E,k B O M,k B Q S,k A O G,k A R Q,k E O E]), ([N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k F D E,k F J S,k F K E,k F K F,k F K G,k A M F,k A A F,k A E R,k B E M,k B Q S,k A G I,k A S O,k E M D,k B L E,k A R D,k B L L,k B E F,k F I M,k D I Q,k E M G,k A J I,k A G S,k B F R,k B F E,k E J T,k F K I,k D I T,k D K J,k E O F,k B G F,k D A R,k D Q F]),
  ([],[k A A A,k A A G,k F D E,k F J S,k F K F,k F K J,k A A F,k E M D,k F K D,k B M O,k B O R,k A R M,k F J R])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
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
  have he10 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p9⟩
  have he11 : EvalCl fn [N D F J] := ⟨N D F J, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 4 7 <;> first | rfl | exact absurd hv p10⟩
  have he12 : EvalCl fn [P E F J] := ⟨P E F J, List.Mem.head _, p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2.main
