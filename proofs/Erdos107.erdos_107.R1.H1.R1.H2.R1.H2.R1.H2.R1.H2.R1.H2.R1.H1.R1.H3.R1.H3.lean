import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (1656 original clauses, 297
learned clauses, 10088 unit-propagation hints, max 83 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [N D J K], [P J K M], [N D F J], [N E F J]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m3T A B D E, .m1T A B D F, .m3T A B D G, .m1F A B D J, .m2F A B D J, .m3F A B D J, .m1F A B D K,
  .m3T A B D L, .m1T A B E F, .m3T A B E F, .m3T A B E G, .m3T A B E J, .m1T A B F G, .m3F A B F J, .m1F A B G J,
  .m1F A B G K, .m1F A B G L, .m1F A B J K, .m2F A D E F, .m3F A D E F, .m3F A D E J, .m3T A D E J, .m1T A D F G,
  .m1F A D F J, .m2F A D F J, .m3F A D F J, .m1F A D I J, .m2F A D J K, .m3F A D J K, .m3T A E F G, .m3T A E F I
]
private def sp1 : List (OrigSpec) := [
  .m3F A E F J, .m3T A E F L, .m2F A F G J, .m3T A F G L, .m3F A F J K, .m3T A G I L, .m3T A G I O, .m1F A G J K,
  .m3T A G J L, .m3T A G J O, .m3T A G K L, .m3T A G K O, .m3F A K L Q, .m3F A K M Q, .m1T B D E F, .m2T B D E G,
  .m3T B D E G, .m1T B D E J, .m3T B D E J, .m3F B D F I, .m1F B D F J, .m2F B D F J, .m3F B D F J, .m1F B D G M,
  .m1F B D I J, .m2F B D J K, .m3F B D J K, .m3T B E F G, .m3T B E F I, .m2F B E F J, .m3F B E F J, .m1F B E G J
]
private def sp2 : List (OrigSpec) := [
  .m1F B E I J, .m3F B E J K, .m2T B E J L, .m3T B E J L, .m2F B F G I, .m3T B F G L, .m3T B F G O, .m1F B F I J,
  .m3T B F I L, .m1T B F J L, .m3T B F J L, .m3T B F J M, .m1F B G I J, .m3T B G I L, .m3T B G I M, .m3T B G I O,
  .m3T B G J L, .m3T B G J M, .m3T B G K M, .m3T B G K O, .m3T B G M O, .m3F B K M Q, .m2T D E F G, .m3T D E F G,
  .m1F D E F I, .m3F D E F I, .m1F D E F J, .m1F D E F Q, .m3F D E I M, .m1F D E J K, .m3F D E J K, .m2F D E J M
]
private def sp3 : List (OrigSpec) := [
  .m3F D E J M, .m1F D E J Q, .m2F D E K L, .m2F D E K M, .m2F D E K Q, .m3F D F G I, .m3T D F G O, .m1F D F I M,
  .m2T D F I O, .m3T D F I O, .m1F D F J K, .m1F D F J Q, .m1F D F K Q, .m2T D F L O, .m2T D G I M, .m1F D J K L,
  .m1F D J K M, .m3F D J K Q, .m3F D J K R, .m3F D J L M, .m3F D K L M, .m3F D K L Q, .m3F D K L R, .m3F D K M Q,
  .m3F D K O Q, .m3F D K Q R, .m2F D K R S, .m3F D K R S, .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J
]
private def sp4 : List (OrigSpec) := [
  .m2T E F G L, .m3T E F G L, .m2T E F G O, .m3T E F G O, .m1T E F I L, .m2T E F I L, .m3T E F I L, .m1F E F I M,
  .m2F E F J K, .m3F E F J K, .m3F E F J Q, .m1F E G I J, .m1T E G I L, .m2T E G I L, .m3T E G I L, .m2T E G I O,
  .m3T E G I O, .m3T E G L O, .m3T E G M O, .m3F E J K Q, .m3F E J K R, .m2T E J M O, .m1F E K L M, .m3F E K L M,
  .m3F E K L Q, .m3F E K M O, .m3F E K M Q, .m3F E K M R, .m2F E K Q R, .m3F E K Q R, .m1F F G I J, .m3F F G I J
]
private def sp5 : List (OrigSpec) := [
  .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M, .m1F F G I O, .m3F F G I O,
  .m1F F G I Q, .m2F F G J K, .m2F F G J Q, .m1T F G K L, .m2F F G K L, .m2F F G K M, .m3F F G K O, .m1F F G L M,
  .m2F F G L M, .m1F F G L O, .m1T F G L O, .m3T F G L O, .m3T F G M O, .m2F F G O Q, .m2T F I J K, .m1F F I J O,
  .m1T F I K M, .m2F F I L M, .m3F F I L M, .m2T F I L O, .m3F F I L O, .m3T F I L O, .m2T F I L Q, .m3T F I M Q
]
private def sp6 : List (OrigSpec) := [
  .m2T F I O R, .m3T F I O R, .m3T F I Q R, .m2T F I R S, .m3T F I R S, .m3T F J K L, .m3F F J K O, .m3F F J K Q,
  .m2T F J L Q, .m3F F J M O, .m3F F K R S, .m3T F L O R, .m1T F O Q R, .m3T F O Q R, .m2T G I J L, .m1F G I J M,
  .m3F G I J Q, .m1T G I K L, .m2T G I K L, .m3T G I K L, .m3T G I K M, .m1T G I L M, .m2F G I L M, .m3F G I L M,
  .m3T G I L M, .m2T G I L O, .m3T G I L O, .m1T G I M O, .m2T G I M O, .m3T G I M O, .m2F G I M Q, .m2T G I M R
]
private def sp7 : List (OrigSpec) := [
  .m3T G I M R, .m1F G I O Q, .m1T G I O R, .m2T G I O R, .m2T G I Q R, .m3T G I Q R, .m2T G I Q S, .m3T G I Q S,
  .m2T G I R S, .m3T G I R S, .m2T G J K L, .m2F G J M Q, .m3F G J M Q, .m1T G K M Q, .m2T G K O R, .m1T G L M O,
  .m2T G L M O, .m3T G L M O, .m1T G L M Q, .m1T G L M R, .m2T G L O Q, .m1T G L Q R, .m2F G M O Q, .m3F G M O Q,
  .m1T G M O R, .m2T G M O R, .m3T G O Q R, .m2T I J K L, .m3T I J K L, .m2T I J K M, .m3T I J K M, .m1T I J K O
]
private def sp8 : List (OrigSpec) := [
  .m3T I J K O, .m1T I J K Q, .m3T I J K Q, .m1T I J K R, .m2T I J K R, .m3T I J K R, .m1T I J M O, .m2T I J M O,
  .m2T I J M Q, .m1F I J O Q, .m2T I J Q R, .m3F I K O R, .m2F I K Q R, .m2T I K Q R, .m2T I K Q S, .m1F I L M O,
  .m1T I L M O, .m2T I L M O, .m3F I L M O, .m3T I L M O, .m1F I L M Q, .m2F I L M Q, .m3F I L M Q, .m2T I L O R,
  .m3T I L O R, .m1T I M O Q, .m2F I M O Q, .m3F I M O Q, .m1F I M O R, .m3T I M Q R, .m1T I M Q S, .m3F I M Q S
]
private def sp9 : List (OrigSpec) := [
  .m3T I O Q R, .m2F I O R S, .m3T J K L Q, .m1T J K M Q, .m3T J K M Q, .m1T J K M R, .m3T J K M R, .m1F J K Q R,
  .m2F J K Q R, .m2T J K Q R, .m3F J K Q R, .m3T J K Q R, .m2F J K Q S, .m3F J K Q S, .m3T J K Q S, .m1F J L M Q,
  .m3F J L M Q, .m1F J L M R, .m3F J L M R, .m1F J L O R, .m1F J M O Q, .m2F J M O Q, .m1F J M O R, .m3F J M O R,
  .m1F J M Q R, .m2T J O Q R, .m3T J O Q R, .m3F J Q R T, .m2F J Q S T, .m2F J R S T, .m3F J R S T, .m2F K L O Q
]
private def sp10 : List (OrigSpec) := [
  .m2F K L Q R, .m2F K M O Q, .m2F K M Q R, .m2T K M Q R, .m2F K M Q S, .m2F K M R S, .m2F K M S T, .m2T K O Q R,
  .m3T K O Q R, .m2F K O R S, .m2F K O S T, .m1T K Q R S, .m2F K Q R S, .m3F K Q R S, .m3T K Q R S, .m3F K Q R T,
  .m2F K Q S T, .m2T K R S T, .m1T L M O Q, .m3T L M O Q, .m1T L M O R, .m2T L M O R, .m3T L M O R, .m1T L M Q R,
  .m3T L M Q R, .m1F L M Q S, .m2T L M Q S, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m2T M O Q R, .m3T M O Q R
]
private def sp11 : List (OrigSpec) := [
  .m2F M Q R S, .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m2T O Q R S, .m3T O Q R S, .m3T O Q R T, .m2T O Q S T,
  .m3F O Q S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E L,
  .k5 A B D E O, .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D I O, .k5 A B D J L, .k5 A B D L O, .k5 A B E F G,
  .k5 A B E F I, .k5 A B E G L, .k5 A B E G O, .k5 A B E I L, .k5 A B F G L, .k5 A B F G O, .k5 A B F I L, .k5 A B F L O
]
private def sp12 : List (OrigSpec) := [
  .k5 A B G I L, .k5 A B G I O, .k5 A B G L O, .k5 A D E F G, .k5 A D E F I, .k5 A D E F L, .k5 A D E F O, .k5 A D E G L,
  .k5 A D E G O, .k5 A D E I L, .k5 A D F G L, .k5 A D F G M, .k5 A D F G O, .k5 A D F I L, .k5 A D F I M, .k5 A D F I O,
  .k5 A D F L R, .k5 A D F O R, .k5 A D G L O, .k5 A D I L O, .k5 A D I M O, .k5 A D J L O, .k5 A E F G L, .k5 A E F G O,
  .k5 A E F I L, .k5 A E F L O, .k5 A E F R S, .k5 A E G I L, .k5 A E G I O, .k5 A E G L O, .k5 A E G O R, .k5 A E I L O
]
private def sp13 : List (OrigSpec) := [
  .k5 A E J K L, .k5 A E L M O, .k5 A F G K L, .k5 A F G L M, .k5 A F G L O, .k5 A F G M O, .k5 A F G M Q, .k5 A F G O R,
  .k5 A F J K L, .k5 A F L M O, .k5 A G I K L, .k5 A G I L O, .k5 A G I M O, .k5 A G I O R, .k5 A G I R S, .k5 A G L M O,
  .k5 A G O Q R, .k5 A I J K L, .k5 A I J K Q, .k5 B D E F G, .k5 B D E F I, .k5 B D E F K, .k5 B D E F L, .k5 B D E F O,
  .k5 B D E G O, .k5 B D E I L, .k5 B D E I O, .k5 B D E J M, .k5 B D E K L, .k5 B D E K M, .k5 B D E K O, .k5 B D E K Q
]
private def sp14 : List (OrigSpec) := [
  .k5 B D E M O, .k5 B D F G L, .k5 B D F G O, .k5 B D F G Q, .k5 B D F I L, .k5 B D F I O, .k5 B D F I R, .k5 B D F L O,
  .k5 B D F O R, .k5 B D G L O, .k5 B D G O R, .k5 B D I L O, .k5 B D I M O, .k5 B D J L O, .k5 B D J M O, .k5 B E F G L,
  .k5 B E F G O, .k5 B E F I L, .k5 B E F I O, .k5 B E G I L, .k5 B E G I O, .k5 B E G L O, .k5 B E I K L, .k5 B E I L O,
  .k5 B E I M O, .k5 B E I M R, .k5 B E I O R, .k5 B E J K L, .k5 B E J L O, .k5 B E L M O, .k5 B F G K L, .k5 B F G L O
]
private def sp15 : List (OrigSpec) := [
  .k5 B F G L R, .k5 B F G M O, .k5 B F G O R, .k5 B F G R S, .k5 B F I K L, .k5 B F I L O, .k5 B F I L Q, .k5 B F I M O,
  .k5 B F I M R, .k5 B F I O R, .k5 B F J K L, .k5 B F L M O, .k5 B F L O R, .k5 B F L O S, .k5 B F L R S, .k5 B F M O R,
  .k5 B F O R S, .k5 B G I J K, .k5 B G I K L, .k5 B G I L O, .k5 B G I L R, .k5 B G I M O, .k5 B G I O R, .k5 B G I Q R,
  .k5 B G I R S, .k5 B G J K L, .k5 B G L M O, .k5 B G L R S, .k5 B G M O R, .k5 B G M Q R, .k5 B G O Q R, .k5 B G O S T
]
private def sp16 : List (OrigSpec) := [
  .k5 B I J K L, .k5 B I J K Q, .k5 D F G L O, .k5 D F G O R, .k5 D F I L O, .k5 D F I M O, .k5 D F I O R, .k5 D F I Q R,
  .k5 D G I L O, .k5 D G I M O, .k5 D G I O R, .k5 D G I R S, .k5 D J L M O, .k5 D J M Q R, .k5 D K M Q R, .k5 E F G K L,
  .k5 E F G K M, .k5 E F G K Q, .k5 E F G L O, .k5 E F G L R, .k5 E F G O Q, .k5 E F G O R, .k5 E F G Q R, .k5 E F G Q S,
  .k5 E F G R S, .k5 E F I K L, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I L Q, .k5 E F I L R, .k5 E F I M O
]
private def sp17 : List (OrigSpec) := [
  .k5 E F I M R, .k5 E F I O R, .k5 E F I Q R, .k5 E F I R S, .k5 E F L M O, .k5 E F L O R, .k5 E F L R S, .k5 E F M O R,
  .k5 E F O Q R, .k5 E G I K L, .k5 E G I L O, .k5 E G I L R, .k5 E G I M O, .k5 E G I M R, .k5 E G I O R, .k5 E G I O S,
  .k5 E G I Q R, .k5 E G I Q S, .k5 E G I R S, .k5 E G L M O, .k5 E G L R S, .k5 E G M O R, .k5 E G M Q R, .k5 E G O Q R,
  .k5 E G O R S, .k5 E G O R T, .k5 E G O S T, .k5 E G Q R S, .k5 E I J K L, .k5 E I J K Q, .k5 E I L O R, .k5 E I L Q S
]
private def sp18 : List (OrigSpec) := [
  .k5 E I M Q R, .k5 E J K O S, .k5 E L M O R, .k5 E L M O S, .k5 E L M Q R, .k5 E L O Q R, .k5 E L O R S, .k5 E L O S T,
  .k5 E L R S T, .k5 E O Q R S, .k5 E O Q R T, .k5 E O R S T, .k5 F G L M O, .k5 F G L R S, .k5 F G O Q R, .k5 F I J K L,
  .k5 F I J K Q, .k5 F I J K R, .k5 F I J K S, .k5 F I L M O, .k5 F I L M R, .k5 F I L O R, .k5 F I L O T, .k5 F I L Q S,
  .k5 F I M O R, .k5 F I M Q S, .k5 F I O Q R, .k5 F J K L R, .k5 F J K M O, .k5 F J K M Q, .k5 F J K M R, .k5 F J K M S
]
private def sp19 : List (OrigSpec) := [
  .k5 F J K O R, .k5 F J K O S, .k5 F J K O T, .k5 F J K Q R, .k5 F J K Q S, .k5 F J K Q T, .k5 F J K S T, .k5 F J L M O,
  .k5 F J M Q R, .k5 F J Q R S, .k5 F J Q R T, .k5 F L M O R, .k5 F L M O S, .k5 F L M Q R, .k5 F L M R S, .k5 F L O Q R,
  .k5 F L O R S, .k5 F M O Q R, .k5 F O Q R S, .k5 F O Q R T, .k5 F O Q S T, .k5 F O R S T, .k5 G I J K L, .k5 G I J K Q,
  .k5 G I J K R, .k5 G I J K S, .k5 G I J K T, .k5 G I K O R, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L O R
]
private def sp20 : List (OrigSpec) := [
  .k5 G I L O S, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L R S, .k5 G I M O R, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R,
  .k5 G I M Q S, .k5 G I M R S, .k5 G I M S T, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G I O S T, .k5 G I Q R S,
  .k5 G I R S T, .k5 G J K M Q, .k5 G J K O R, .k5 G J K Q R, .k5 G J M O R, .k5 G K Q R S, .k5 G K Q S T, .k5 G L M O Q,
  .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q S, .k5 G L M Q T, .k5 G L M R S, .k5 G L O Q R
]
private def sp21 : List (OrigSpec) := [
  .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G L R S T, .k5 G M O Q R,
  .k5 G M O Q S, .k5 G M O S T, .k5 G M Q S T, .k5 G M R S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O Q S T, .k5 G O R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S,
  .k5 I J K M T, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S
]
private def sp22 : List (OrigSpec) := [
  .k5 I J K S T, .k5 I J L M O, .k5 I J L M Q, .k5 I J L M R, .k5 I J L O R, .k5 I J M O R, .k5 I J M Q R, .k5 I J M Q S,
  .k5 I J M R S, .k5 I J O Q R, .k5 I J O R S, .k5 I J Q R S, .k5 I J Q R T, .k5 I J R S T, .k5 I K Q R S, .k5 I K Q S T,
  .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M R S,
  .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 I M O R S, .k5 I M Q R S, .k5 I M Q R T, .k5 I M R S T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T,
  .k5 J K Q R S, .k5 J M Q R S, .k5 J Q R S T, .k5 K L M Q R, .k5 K O Q R S, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S,
  .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T,
  .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O Q R S, .k5 M O R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D F I J
]
private def sp24 : List (OrigSpec) := [
  .k6 A B D F J K, .k6 A B D G I J, .k6 A B D J K Q, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T, .k6 A B D J M Q, .k6 A B D J Q R,
  .k6 A B D J S T, .k6 A B D K M O, .k6 A B D K Q R, .k6 A B D K R S, .k6 A B D K S T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B D R S T,
  .k6 A B E F I J, .k6 A B E F J K, .k6 A B E F J Q, .k6 A B E I M Q, .k6 A B E I M S, .k6 A B E J K Q, .k6 A B E J K S, .k6 A B E J Q S,
  .k6 A B E J S T, .k6 A B F J K Q, .k6 A B F J K S, .k6 A B F J K T, .k6 A B F J Q R, .k6 A B J K R T, .k6 A B J R S T, .k6 A B K M O Q
]
private def sp25 : List (OrigSpec) := [
  .k6 A B K Q R S, .k6 A B K R S T, .k6 A B Q R S T, .k6 A D E F J K, .k6 A D E J K Q, .k6 A D E J K R, .k6 A D E J K S, .k6 A D E J K T,
  .k6 A D E Q R S, .k6 A D E Q S T, .k6 A D E R S T, .k6 A D F G I J, .k6 A D F I J Q, .k6 A D F J K Q, .k6 A D F J K S, .k6 A D F L M Q,
  .k6 A D J K O Q, .k6 A D J K O R, .k6 A D J K Q R, .k6 A D J K Q S, .k6 A D J K Q T, .k6 A D J K R S, .k6 A D J K R T, .k6 A D J K S T,
  .k6 A D J L M Q, .k6 A D J M O Q, .k6 A D J M Q R, .k6 A D J M Q S, .k6 A D J M R S, .k6 A D J M S T, .k6 A D J Q R S, .k6 A D J Q R T
]
private def sp26 : List (OrigSpec) := [
  .k6 A D J Q S T, .k6 A D J R S T, .k6 A D K L O Q, .k6 A D K M O Q, .k6 A D K O R S, .k6 A D K Q R S, .k6 A D K Q R T, .k6 A D K Q S T,
  .k6 A D K R S T, .k6 A D Q R S T, .k6 A E F G I J, .k6 A E F G O Q, .k6 A E F I L M, .k6 A E F J K Q, .k6 A E F J K R, .k6 A E F J K S,
  .k6 A E F J Q S, .k6 A E F Q R S, .k6 A E J K Q S, .k6 A E J R S T, .k6 A E K L O Q, .k6 A E K M O Q, .k6 A E Q R S T, .k6 A F K Q R S,
  .k6 A F Q R S T, .k6 A G I K S T, .k6 A K M O R S, .k6 A K M Q R S, .k6 A K M Q S T, .k6 A K M R S T, .k6 A K Q R S T, .k6 B D F I J Q
]
private def sp27 : List (OrigSpec) := [
  .k6 B D F I K Q, .k6 B D F I L M, .k6 B D F J K R, .k6 B D F J K S, .k6 B D F J K T, .k6 B D I L M Q, .k6 B D I M O Q, .k6 B D I M Q S,
  .k6 B D J K O Q, .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K Q T, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J L M Q, .k6 B D J M Q R,
  .k6 B D J Q R S, .k6 B D J Q R T, .k6 B D J Q S T, .k6 B D J R S T, .k6 B D K L O Q, .k6 B D K M O Q, .k6 B D K M O R, .k6 B D K Q R S,
  .k6 B D K Q R T, .k6 B D K Q S T, .k6 B D K R S T, .k6 B D Q R S T, .k6 B E F G I J, .k6 B E F G O Q, .k6 B E F J K Q, .k6 B E F J K S
]
private def sp28 : List (OrigSpec) := [
  .k6 B E F J R S, .k6 B E K L O Q, .k6 B F J K Q S, .k6 B G I L M Q, .k6 B K M O R S, .k6 B K M Q R S, .k6 B K M Q S T, .k6 B K M R S T,
  .k6 B K Q R S T, .k6 D E F G I J, .k6 D E F G I L, .k6 D E F G K Q, .k6 D E F G O Q, .k6 D E F G O S, .k6 D E F I J Q, .k6 D E F I J R,
  .k6 D E F I J S, .k6 D E F I K R, .k6 D E F I L M, .k6 D E F I M Q, .k6 D E F J K Q, .k6 D E F J K R, .k6 D E F J K S, .k6 D E F J K T,
  .k6 D E F J L M, .k6 D E F J M Q, .k6 D E F J M R, .k6 D E F J O Q, .k6 D E F J Q R, .k6 D E F J R S, .k6 D E F K M O, .k6 D E F K Q R
]
private def sp29 : List (OrigSpec) := [
  .k6 D E F K R S, .k6 D E F K S T, .k6 D E F L M Q, .k6 D E F L M R, .k6 D E F M O Q, .k6 D E G I J Q, .k6 D E G I J S, .k6 D E G J K Q,
  .k6 D E G J K T, .k6 D E G L O Q, .k6 D E I K Q R, .k6 D E I K R S, .k6 D E I L M Q, .k6 D E I L M R, .k6 D E I M O Q, .k6 D E I M Q S,
  .k6 D E J K O Q, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J K Q T, .k6 D E J K R S, .k6 D E J K R T, .k6 D E J K S T, .k6 D E J L M Q,
  .k6 D E J L M R, .k6 D E J M O Q, .k6 D E J M Q R, .k6 D E J M Q S, .k6 D E J M R S, .k6 D E J Q R S, .k6 D E J Q R T, .k6 D E J Q S T
]
private def sp30 : List (OrigSpec) := [
  .k6 D E J R S T, .k6 D E K L O Q, .k6 D E K L R S, .k6 D E K M O Q, .k6 D E K M O R, .k6 D E K M R S, .k6 D E K O R S, .k6 D E K Q R S,
  .k6 D E K Q S T, .k6 D E K R S T, .k6 D E Q R S T, .k6 D F G I J Q, .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I J T, .k6 D F G I K Q,
  .k6 D F G I K R, .k6 D F G I K S, .k6 D F G I O Q, .k6 D F G I Q R, .k6 D F G I Q S, .k6 D F G I R S, .k6 D F G J K Q, .k6 D F G J K S,
  .k6 D F G K Q R, .k6 D F G K R S, .k6 D F G L O Q, .k6 D F G M R S, .k6 D F G O R S, .k6 D F I K O Q, .k6 D F I K Q R, .k6 D F I K Q S
]
private def sp31 : List (OrigSpec) := [
  .k6 D F I K Q T, .k6 D F I K R S, .k6 D F I M O Q, .k6 D F I M Q R, .k6 D F I M Q S, .k6 D F J K O Q, .k6 D F J K Q R, .k6 D F J K Q S,
  .k6 D F J K Q T, .k6 D F J K R S, .k6 D F J K S T, .k6 D F J L M Q, .k6 D F J L M R, .k6 D F J Q R S, .k6 D F J Q R T, .k6 D F J Q S T,
  .k6 D F K L O Q, .k6 D F K M O Q, .k6 D F K M O R, .k6 D F K O R S, .k6 D F K Q R S, .k6 D F K Q R T, .k6 D F K Q S T, .k6 D F Q R S T,
  .k6 D I L M Q S, .k6 D J K Q R S, .k6 D J K Q R T, .k6 D J K Q S T, .k6 D J K R S T, .k6 D J Q R S T, .k6 D K M O Q S, .k6 D K M O R S
]
private def sp32 : List (OrigSpec) := [
  .k6 D K M Q R S, .k6 D K M Q S T, .k6 D K M R S T, .k6 D K Q R S T, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S,
  .k6 E F G I J T, .k6 E F G I K Q, .k6 E F G I L M, .k6 E F G I L Q, .k6 E F G I L R, .k6 E F G I M Q, .k6 E F G I O Q, .k6 E F G I O R,
  .k6 E F G J K Q, .k6 E F G J K S, .k6 E F G J L M, .k6 E F G J M Q, .k6 E F G K Q R, .k6 E F G L M Q, .k6 E F G L M R, .k6 E F G M O Q,
  .k6 E F G M Q R, .k6 E F G O Q S, .k6 E F G O R S, .k6 E F I L M Q, .k6 E F I M O Q, .k6 E F I M Q S, .k6 E J L M Q R, .k6 E J M O Q S
]
private def sp33 : List (OrigSpec) := [
  .k6 E K L O R S, .k6 E K M O Q S, .k6 E K M O Q T, .k6 E K M O R S, .k6 E K M Q R S, .k6 E K M Q S T, .k6 E K M R S T, .k6 E K O R S T,
  .k6 E K Q R S T, .k6 F G I K R S, .k6 F G I L M Q, .k6 F G I M O Q, .k6 F G J L M R, .k6 F I M O R S, .k6 G K M Q R S, .k6 J M Q R S T,
  .k6 K L M Q R S, .k6 K L O R S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B F, .j44 A I D E B G,
  .j44 A I D F E G, .j44 A J B D E F, .j44 A J B D G I, .j44 A J B E G I, .j44 A J D E B F, .j44 A J D E B G, .j35 A J B E F I, .j35 A J B E G I
]
private def sp34 : List (OrigSpec) := [
  .j35 A J B F G I, .j35 A J D B E F, .j35 A J D B E I, .j35 A J D B F I, .j35 A J D B G I, .j35 A J D D E F, .j35 A J D E F I, .j35 A J D F G I,
  .j44 A K D E B G, .j35 A K B D F J, .j35 A K B E F I, .j35 A K B E F J, .j35 A K D B E J, .j35 A K D B F J, .j35 A K D E F J, .j35 A K D F G I,
  .j35 A K E D F J, .j44 A L B D B G, .j44 A L B D E G, .j44 A L D E B G, .j44 A L D F B G, .j44 A L D J B G, .j44 A L D J E G, .j44 A L D J G I,
  .j44 A L D K B G, .j44 A L D K G I, .j44 A L E F B G, .j35 A L K B D J, .j44 A M B D E G, .j44 A M B K D J, .j44 A M D E B G, .j44 A M D F B G
]
private def sp35 : List (OrigSpec) := [
  .j44 A M D J B G, .j44 A M D J E F, .j44 A M D J E G, .j44 A M D J G I, .j44 A M D K B G, .j44 A M D K G I, .j44 A M E F B G, .j35 A M J G I L,
  .j35 A M K B D J, .j35 A M K B E I, .j35 A M K B J L, .j35 A M K D E J, .j35 A M K D F L, .j35 A M K D J L, .j35 A M K E F L, .j35 A M K G I L,
  .j35 A Q B D J K, .j35 A Q D D J K, .j35 A Q D E F J, .j35 A Q D G I J, .j35 A Q E D J K, .j35 A Q F D J K, .j35 A Q K B D J, .j35 A Q K B E I,
  .j35 A Q K B J M, .j35 A Q K D E J, .j35 A Q K D J M, .j35 A Q K D J O, .j35 A Q K D K L, .j35 A Q K D K M, .j35 A Q K F J M, .j35 A Q K J M O
]
private def sp36 : List (OrigSpec) := [
  .j44 B I D E F G, .j44 B I D F E G, .j44 B J D E F I, .j44 B J D E G I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j44 B K D E D J,
  .j44 B K D E F J, .j44 B K D E G I, .j35 B K D D F J, .j35 B K D E F J, .j44 B L D E G I, .j44 B L D F E G, .j44 B L D F G I, .j44 B L D J G I,
  .j44 B L D K G I, .j44 B L E J G I, .j44 B M D E G I, .j44 B M D F E G, .j44 B M D F E I, .j44 B M D F G I, .j44 B M D F G L, .j44 B M D J F L,
  .j44 B M D J G I, .j44 B M D J G L, .j44 B M D K G I, .j44 B M D K G L, .j44 B M E J F I, .j44 B M E J F L, .j44 B M E J G I, .j44 B M E J G L
]
private def sp37 : List (OrigSpec) := [
  .j35 B M K D F I, .j35 B M K D F L, .j35 B M K D I L, .j35 B M K D J L, .j35 B M K E F J, .j35 B M K E G L, .j35 B M K F G L, .j44 B O J L G I,
  .j44 B O J M G I, .j44 B Q J L E G, .j35 B Q D E I K, .j35 B Q D F I M, .j35 B Q D F J K, .j35 B Q K D I M, .j35 B Q K D I O, .j35 B Q K D J M,
  .j35 B Q K D L M, .j35 B Q K D M O, .j35 B Q K F I M, .j35 B R D E I K, .j35 B R D E J Q, .j35 B R D J L M, .j35 B R J D I M, .j35 B R J D L M,
  .j35 B R K D I M, .j35 B R K D L M, .j35 B R K E I M, .j35 B R Q D I M, .j35 B R Q D J K, .j35 D J E F G I, .j35 D L F E G I, .j35 D L J E F I
]
private def sp38 : List (OrigSpec) := [
  .j35 D L J E G I, .j35 D L K E F I, .j35 D L K E G I, .j35 D L K F G I, .j44 D M F I E L, .j35 D M J E F I, .j35 D M J E F L, .j35 D M J E G I,
  .j35 D M J E G L, .j35 D M J F I L, .j35 D M K E F I, .j35 D M K E F J, .j35 D M K E F L, .j35 D M K E G I, .j35 D M K E G L, .j35 D M K E I L,
  .j35 D M K E J L, .j35 D M K F G I, .j35 D M K F G L, .j35 D M K F I L, .j35 D M K F J L, .j44 D O I M E G, .j44 D O I M E L, .j44 D O J L E F,
  .j44 D O J L E G, .j44 D O J M E G, .j44 D O J M E L, .j44 D O J M F G, .j44 D O J M F I, .j44 D O J M F L, .j44 D O L M G I, .j35 D O K E G I
]
private def sp39 : List (OrigSpec) := [
  .j35 D O K F G I, .j44 D Q F I E O, .j44 D Q F L E O, .j44 D Q I L E O, .j44 D Q I M E O, .j44 D Q J M F G, .j44 D Q J M F O, .j44 D Q J M G O,
  .j44 D Q L M E O, .j35 D Q E E F J, .j35 D Q E F J K, .j35 D Q E F K M, .j35 D Q E F L M, .j35 D Q E F M O, .j35 D Q E I L M, .j35 D Q E J M O,
  .j35 D Q E K M O, .j35 D Q J E I M, .j35 D Q J E J O, .j35 D Q J F G O, .j35 D Q J F L M, .j35 D Q J F M O, .j35 D Q J I L M, .j35 D Q K E F I,
  .j35 D Q K E F J, .j35 D Q K E F L, .j35 D Q K E F M, .j35 D Q K E F O, .j35 D Q K E G I, .j35 D Q K E G O, .j35 D Q K E I M, .j35 D Q K E I O
]
private def sp40 : List (OrigSpec) := [
  .j35 D Q K E J M, .j35 D Q K E J O, .j35 D Q K E K L, .j35 D Q K E K M, .j35 D Q K E L M, .j35 D Q K E M O, .j35 D Q K F G I, .j35 D Q K F G O,
  .j35 D Q K F I L, .j35 D Q K F I M, .j35 D Q K F I O, .j35 D Q K F J K, .j35 D Q K F J M, .j35 D Q K F J O, .j35 D Q K F K M, .j35 D Q K F L M,
  .j35 D Q K F M O, .j35 D Q K G L M, .j35 D Q K I L M, .j35 D Q K J L M, .j35 D Q K J L O, .j35 D Q K J M O, .j35 D Q K K L M, .j35 D Q K K M O,
  .j44 D R I L E O, .j44 D R I M E L, .j44 D R I M E O, .j44 D R I O E L, .j44 D R J M F G, .j44 D R J M G L, .j44 D R J O F I, .j44 D R J Q E F
]
private def sp41 : List (OrigSpec) := [
  .j44 D R J Q F G, .j44 D R J Q F I, .j44 D R J Q F L, .j44 D R J Q G L, .j44 D R J Q L M, .j44 D R L M E O, .j44 D R M O E L, .j35 D R E F L M,
  .j35 D R E J K Q, .j35 D R K E F J, .j35 D R K E F L, .j35 D R K E F M, .j35 D R K E L M, .j35 D R K F L M, .j35 D R K F L Q, .j35 D R K F M Q,
  .j35 D R K J L M, .j35 D R K K L M, .j35 D R Q E I M, .j35 D R Q F G M, .j35 D R Q F G O, .j35 D R Q F I K, .j35 D R Q F I M, .j35 D R Q F J K,
  .j35 D R Q G M O, .j35 D R Q I L M, .j35 D R Q K M O, .j35 D S J F M R, .j35 D S K F M R, .j35 D S K J M Q, .j35 D S K J M R, .j35 D S Q E K R
]
private def sp42 : List (OrigSpec) := [
  .j35 D S Q J K R, .j35 D S R J K Q, .j44 E L J K F G, .j35 E L J F G I, .j35 E L K F G I, .j44 E M F I G L, .j44 E M J K F G, .j44 E M J K F L,
  .j44 E M J K G L, .j44 E M J K I L, .j35 E M G F I L, .j35 E M J F G I, .j35 E M J F G L, .j35 E M J F I L, .j35 E M K F G I, .j35 E M K F G L,
  .j35 E M K F I L, .j44 E O I M F G, .j44 E O I M F L, .j44 E O J K F G, .j44 E O J L F G, .j44 E O J M F G, .j44 E O J M F L, .j44 E O L M F G,
  .j35 E O K F G I, .j35 E O K F G L, .j44 E Q F M G O, .j44 E Q I K G O, .j44 E Q I L F O, .j44 E Q I M F O, .j44 E Q J K F O, .j44 E Q J L F O
]
private def sp43 : List (OrigSpec) := [
  .j44 E Q J M F O, .j44 E Q L M G O, .j35 E Q J F G K, .j35 E Q J F G O, .j35 E Q J F I K, .j35 E Q J F J K, .j35 E Q K F G I, .j35 E Q K F G J,
  .j35 E Q K F G L, .j35 E Q K F G O, .j35 E Q K F I M, .j35 E Q K F I O, .j35 E Q K F J M, .j35 E Q K F J O, .j35 E Q K F M O, .j44 E R F M G O,
  .j44 E R I K G O, .j44 E R I M F L, .j44 E R I M F O, .j44 E R I O F L, .j44 E R I Q F G, .j44 E R J M F G, .j44 E R J Q F G, .j44 E R L M G O,
  .j44 E R M O G I, .j44 E R M O G L, .j35 E R J G I K, .j35 E R K F G O, .j35 E R Q F I M, .j35 E R Q K L O, .j35 E R Q K M O, .j35 E S J I K Q
]
private def sp44 : List (OrigSpec) := [
  .j35 E S Q K L R, .j35 E S Q K M R, .j35 E S Q K Q R, .j35 E S R J K Q, .j35 E S R K L Q, .j44 F L J K G I, .j44 F M J K G I, .j44 F M J K G L,
  .j44 F M J K I L, .j35 F M J G I L, .j35 F M K G I L, .j44 F O I M G I, .j44 F O I M G L, .j44 F O I M I L, .j44 F O J K G I, .j44 F O J K G L,
  .j44 F O J K I M, .j44 F O J M G I, .j44 F O J M G L, .j44 F O J M I L, .j44 F O L M G I, .j35 F O G I L M, .j35 F O K G I L, .j35 F O M G I J,
  .j44 F Q I J G O, .j44 F Q I J J K, .j44 F Q I K G O, .j44 F Q I L G O, .j44 F Q I M G L, .j44 F Q I M G O, .j44 F Q J K G I, .j44 F Q J K G J
]
private def sp45 : List (OrigSpec) := [
  .j44 F Q J K G L, .j44 F Q J K G O, .j44 F Q J K I M, .j44 F Q J K I O, .j44 F Q J K L O, .j44 F Q J L G O, .j44 F Q J M G I, .j44 F Q J M G L,
  .j44 F Q J M G O, .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q L M G O, .j35 F Q J G I J, .j35 F Q J G I L, .j35 F Q J G I M, .j35 F Q J G I O,
  .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J G M O, .j35 F Q K G I L, .j35 F Q K G I M, .j35 F Q K G I O, .j35 F Q K G J O, .j35 F Q K G L M,
  .j35 F Q K G L O, .j35 F Q K G M O, .j35 F Q K I L O, .j44 F R I K G O, .j44 F R I M G O, .j44 F R I M G Q, .j44 F R I Q G I, .j44 F R I Q G L
]
private def sp46 : List (OrigSpec) := [
  .j44 F R I Q G O, .j44 F R I Q L O, .j44 F R J K G I, .j44 F R J K G L, .j44 F R J K G O, .j44 F R J K I M, .j44 F R J M G I, .j44 F R J M G O,
  .j44 F R J M I O, .j44 F R J M I Q, .j44 F R J O G I, .j44 F R J O I L, .j44 F R J Q G I, .j44 F R J Q G L, .j44 F R J Q G O, .j44 F R J Q I L,
  .j44 F R J Q I M, .j44 F R J Q I O, .j44 F R J Q L O, .j44 F R L M G I, .j44 F R L M G O, .j44 F R L Q G O, .j44 F R M O G I, .j44 F R M O G L,
  .j44 F R M O I L, .j44 F R M Q G O, .j44 F R O Q G O, .j35 F R J G I O, .j35 F R J G L M, .j35 F R K G I M, .j35 F R K G L M, .j35 F R K I L Q
]
private def sp47 : List (OrigSpec) := [
  .j35 F R K K M O, .j35 F R Q G I J, .j35 F R Q G I K, .j35 F R Q G M O, .j35 F R Q I M O, .j44 F S I M G I, .j44 F S I R G I, .j44 F S J K G I,
  .j44 F S J K O R, .j44 F S J K Q R, .j44 F S J R G O, .j44 F S L Q I O, .j44 F S L Q I R, .j44 F S L R I M, .j44 F S M Q I O, .j44 F S M Q I R,
  .j44 F S M R I O, .j35 F S K G O Q, .j35 F S K G O R, .j35 F S K I O Q, .j35 F S K M O R, .j44 G M J K K L, .j44 G O L M K L, .j44 G Q I M L O,
  .j44 G Q J K L O, .j44 G R I M L O, .j44 G R I Q L O, .j44 G R J K L O, .j44 G R J Q L O, .j44 G R O Q I L, .j44 G R O Q K L, .j44 G R O Q K M
]
private def sp48 : List (OrigSpec) := [
  .j44 G R O Q K O, .j44 G R O Q K Q, .j44 G R O Q L M, .j44 G S I M O R, .j44 G S I O O R, .j44 G S I R L O, .j44 G S J K L R, .j44 G S J K O R,
  .j44 G S J K Q R, .j44 G S J M O R, .j44 G S K O O R, .j44 G S K Q M O, .j44 G S M R L O, .j44 G S O Q L R, .j44 G T J K R S, .j44 G T L M R S,
  .j44 I M J K K L, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J K M O,
  .j44 I R J K M Q, .j44 I R J Q L M, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L O, .j44 I R K Q M O, .j35 I R J L M Q, .j44 I S J K L M
]
private def sp49 : List (OrigSpec) := [
  .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J K M Q, .j44 I S J K M R, .j44 I S J K O Q, .j44 I S J K O R, .j44 I S J K Q R, .j44 I S J Q L R,
  .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J R L O, .j44 I S J R L Q, .j44 I S J R M O, .j44 I S K Q L O, .j44 I S K Q M O,
  .j44 I S K Q M R, .j44 I S K R L O, .j44 I S K R M O, .j35 I S J L M Q, .j35 I S J L O R, .j35 I S J L Q R, .j35 I S J M O Q, .j35 I S J M O R,
  .j35 I S J M Q R, .j35 I S K L M Q, .j44 I T J K L M, .j44 I T J K M Q, .j44 I T J K M R, .j44 I T J K M S, .j44 I T J K Q S, .j44 I T J K R S
]
private def sp50 : List (OrigSpec) := [
  .j44 I T Q R O S, .j44 I T Q S O R, .j35 I T J M O Q, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O R S, .j35 J R K L M Q, .j35 J S K L M Q,
  .j35 J S K L M R, .j35 J S K L O R, .j35 J S K L Q R, .j35 J S K M O Q, .j35 J S K M O R, .j35 J S K M Q R, .j35 J T K L M S, .j35 J T K L Q R,
  .j35 J T K L Q S, .j35 J T K L R S, .j35 J T K M O Q, .j35 J T K M O S, .j35 J T K M Q R, .j35 J T K M Q S, .j35 J T K M R S, .j35 J T K O R S,
  .j35 J T K Q R S, .j44 K S Q R M O, .j35 K S Q L O R, .j35 K S Q M O R, .j35 K S R M Q R, .j44 K T Q R M O, .j44 K T Q R O S, .j44 K T Q S L O
]
private def sp51 : List (OrigSpec) := [
  .j44 K T Q S M O, .j44 K T Q S O R, .j44 K T R S L O, .j44 K T R S M O, .j44 K T R S Q R, .j44 K T R S Q S, .j35 K T Q M O Q, .j35 K T Q M O S,
  .j35 K T Q M R S, .j35 K T Q O R S, .j35 K T R M Q S, .j35 K T R M R S, .j35 K T S M O R, .j35 K T S M Q R, .j35 K T S Q R S, .j44 L S M Q O R,
  .j44 L T M Q R S, .j44 L T M R Q S, .j44 L T O Q R S, .j44 L T Q R O S, .j44 L T Q R R S, .j44 L T Q S O R, .j44 M T Q R O S, .j44 M T Q S O R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))))) (.node (.node (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15))) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))) (.node (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25)))))) (.node (.node (.node (.node (.leaf sp26) (.node (.leaf sp27) (.leaf sp28))) (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31)))) (.node (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38))))) (.node (.node (.node (.leaf sp39) (.node (.leaf sp40) (.leaf sp41))) (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44)))) (.node (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P G I M,P J K T,N E K M],[k A A G,k A A I,k A A M,k A A Q,k G G O,k G L E,k B Q A,k E M F]), ([P O Q T,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D K E,k A A F,k B A O,k D Q B,k D M G,k D T O,k D R D,k F D T,k I J E,k I G T,k I K G,k D L B,k I D A,k I F T,k E F B,k E T G,k E R O,k A D J,k G L F,k B L J]),
  ([P K Q T,N A D J,N F G L,P G L M,P F L M,P E G I,P J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k D K E,k E J K,k A D J,k F L D,k B L J,k F Q M,k A D D,k E Q A,k G G F,k G G G,k B L D,k B K I,k E L I,k F F S,k B R Q]), ([N A D J,N F G L,P O R S,P R S T,P J K Q,P I O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k D G Q,k D K E,k A A F,k B E B,k D Q B,k A D J,k A M O,k D G L,k D T O,k F E T,k B L J,k B F S,k D J K,k E R O,k E R T,k E S E,k F Q M,k I G D,k A D D,k D E O,k I K J,k I J I,k D L T,k E J G,k E O R,k F L D,k G G F,k G G G,k B L D,k B K I,k E L I,k F F S,k B R Q]),
  ([N F J K,P O R S,P R S T,N M Q R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A F,k D I L,k D I M,k G L E,k D T O,k F E T,k D L F,k B F S,k D L B,k D M G,k B D J,k I D A,k G L F,k I K K,k E E R,k E F B,k D I R,k I J I]), ([P O R S,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k D O S,k A A F,k B A O,k D Q B,k D Q D,k A J J,k F E S,k D T O,k F E T,k F F A,k B F S,k E T S,k D R D,k D R T,k I K I,k D R E,k I K L,k G L J,k B F D,k E T D,k D K Q,k D Q I,k D Q J,k F E F,k I J I,k B G I,k A M I,k B Q O,k E T G,k E R I,k D Q L,k I B T,k I D A,k A M M,k E I O,k F B A,k I J T,k D I G,k D L B,k G J M,k G D D,k D L A,k G G O,k I K G,k B Q A,k I F Q,k I I F,k F R D,k G R J,k G R K,k D E A,k B O O,k D E T,k F J A,k F R F,k F K K,k B J M,k G D O,k E A R,k B R B]),
  ([P G I M,P F J K,P R S T,N J Q R,P J O R,N F J M,N O R S,N A K Q,N J K T,N D K M,N D J M,N D K Q,N E K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I F Q,k B A L,k A O D,k G G O,k A A F,k D Q D,k G B K,k A O B,k B Q A,k D Q S,k D T O,k A E M,k B A T,k F R D,k G A G,k D R K,k D E A,k G R L,k F F A,k B O O,k D A G,k D B K,k D E T,k D B M,k F J A,k F M G,k F R F,k B J M,k A B B,k E A R,k F K E,k F J J,k F K G,k G D S,k B R B,k B R D,k G R Q,k G R S,k D L L,k F O F,k F O G,k F S O,k B F A,k B F E,k F K Q,k G E B,k I G S,k I I E,k D L A,k D S F,k F J F]), ([P F G L,P B D J,N J Q R,N A K Q,P F L R,P F J K,N D K M,P G L M,N F J Q,N L R S,N O R S,N F I Q,N I Q R,N F I M,N I M O],[k A A A,k A A B,k A A I,k G R M,k D B F,k G L L,k D G Q,k D F B,k D M R,k F R O,k G Q S,k B J M,k E A Q,k F K E,k B R F,k G D T]),
  ([P A B D,N F G L,N J Q R,P F G R,N A K Q,P B D J,P F J K],[k A A O,k F K E,k E A R,k G D R,k B Q S]), ([P B D J,N O S T,N B K Q,N I M O,N J Q R,N A K Q,P F J K,P I M Q,N I R S,N E F G,P F L R,N D K M,P G L M,N F J Q,N L R S,N O R S,N F I Q,N I Q R,N F I M],[k A A G,k A A I,k A Q T,k D D T,k I K Q,k G Q O,k G T E,k B M E,k D B T,k A T G,k I B D,k D D G,k D G F,k I K R,k B J Q,k F F B,k F S E,k F O M]),
  ([P J M O,P D E F,N D J M,N B K Q,N A K Q,P F J K,N D K M,N O R S,N I Q R,N J Q R,N M Q R,N J K Q,N D K Q,N G I M,N J K T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A Q,k D L F,k D G R,k D K F,k I F Q,k B A L,k A A F,k G A G,k E L I,k D Q S,k D T O,k D T Q,k A K A,k I D A,k B F F,k D L D,k B E S,k I I E,k I I A,k I G S,k D L I,k G R R,k D D Q,k F Q Q,k G A F,k D I A,k I B S,k D J M,k D M K,k F R E,k D E E,k I K S,k F L B,k F M I,k B R Q,k D A K,k G Q Q]), ([P A B D,N F L O,P D E F,N M Q T,P R S T,N M Q R,N J K Q,N D K L,N I R S,N J Q R,N D J M,N F I O,N A K Q,P B D J,P F J K],[k A A A,k A A B,k A A G,k A A M,k A A O,k F K E,k D O T,k A A F,k D Q D,k E A R,k G D Q,k A E L,k A E M,k B R D,k B R F,k F I K,k G D S,k G D T,k A R B,k D E A,k A R A,k F Q Q,k B M J,k D I A,k I B S,k D J M,k I J R,k F J O,k D E E]),
  ([P F G L,P D E F,N M Q T,P R S T,N M Q R,N J K Q,N D K L,P E G I,N D J M,N I R S,N J Q R,N F I O,N A K Q,P F J K,N F J Q,N O R S,N F J M,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A Q,k D J I,k G R M,k B R O,k G L T,k D Q L,k B A L,k A A F,k D Q D,k E E A,k D M R,k E L G,k D Q S,k G R T,k A I D,k A K A,k I L A,k A A R,k B J M,k F Q R,k F S I,k D K M,k B K J,k I B S,k D M K,k I J R,k F O D,k D F B]), ([P D E F,P F J K,N O R S,N J Q R,N A K Q,N D J M,P R S T,N M Q R,N J K Q,N F J M,N B K Q,N D K M,N I Q R,N D K Q,N G I M,N J K T],[k A A A,k A A B,k A A G,k A A I,k A A Q,k D L F,k I K T,k D K F,k I F Q,k D O R,k G A G,k I F K,k B R O,k G L S,k E L I,k A K B,k G R L,k D L L,k A T B,k A T I,k D E T,k G R S,k D D E,k A T G,k I L B,k A O J,k D D G,k D B T,k I K R,k I A L,k B J Q,k D G E,k F S J]),
  ([P B D J,P E F L,N I M O,N O R S,P I M Q,N D K Q,N J Q R,N G J Q,N B D G,N G R S,P G L R,P A B D,N A K Q,N F G L,P F J K],[k A A G,k A A I,k F K E,k I K R,k G E A,k B T A,k B R I,k F K R,k I A L,k F T S,k D J R,k G G T]), ([P F J K,N J Q R,N A K Q,N I Q R,N D K Q,N O R S,P R S T,N M Q R,N J K Q,N I Q S,N E K Q,N D J M,N F J M,N B K Q,N D K M,N J K T],[k A A A,k A A B,k A A G,k A A I,k A A J,k D B M,k D B O,k D G R,k D K F,k D Q L,k I F Q,k D O T,k A A F,k A M J,k A M O,k B B L,k B G F,k A M G,k D T O,k B B K,k I D A,k B A Q,k D R J,k I K O,k D A D,k D B I,k D L F,k I L D,k F L A,k I F K,k B J L,k B Q A,k B Q B,k B Q E,k G A R,k E A S,k G G B,k G J E,k G J F,k G J J,k D K M,k A T F,k B T F,k I B S,k A T G,k D J M,k D M K,k I J R,k G G L,k D G M,k I L E,k F L E,k F M F,k B K L,k B S Q,k B T A,k B T O,k I A J,k G K E,k A R K,k F K I,k G G T,k F F E,k G A O])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N B D J,P I M Q,N D K Q,N I M O,P B F I,N A K Q,P D E J,N I Q R,N J Q R,N F G L,N G R S,P E F I],[k A A A,k A A B,k A A G,k D G Q,k D K E,k F L B,k F L E,k B R Q,k B K L,k B T A,k A B J,k G K B,k G K E,k F K F,k F K I,k B S G,k F F E,k G A O]), ([P A B D,P I M Q,N O R S,N I M O,N D K Q,N J Q R,N G J Q,N G R S,P G L R,N F G L,N A K Q,P B D J,P D F I,P D G I],[k A A A,k A A B,k A A G,k A A I,k F K E,k D G Q,k D K E,k G E A,k E A Q,k E A S,k B Q S,k B R I,k G D R,k I A L,k B T A,k D D G,k D J R,k F K R,k E L I,k F T S,k B Q E,k G G T]),
  ([N J K T,N J K Q,P R S T,N J K S,N D J M,N F J M,N D K M,P Q S T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k I I G,k I K M,k D G R,k D K F,k D Q L,k I E E,k I F O,k I F Q,k A A F,k D Q D,k A M O,k E I O,k E L G,k F B A,k F E G,k D T O,k F F A,k I D A,k I L F,k G L D,k G L E,k G M O,k G M Q,k G T F,k D K M,k D A D,k D B I,k D L F,k A T G,k I B S,k F L A,k G M T,k I F K,k D M K,k B T F,k D B D,k D D Q,k I J R,k G L F,k D G M,k I L G,k I L I,k B J L,k B J Q,k E L I,k B M E,k D B T,k F F B,k I A J,k F O M,k D G E,k F S E]), ([N A B D,P I M Q,N O R S,N B K Q,N I Q R,N M Q R,N J K Q,N D K L,P E G I,N D K Q,P J K T],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A Q,k D F M,k D K F,k A A F,k B J L,k B J M,k B J Q,k A L K,k D T O,k E L I,k E M F,k F Q T,k E O G,k I D A,k G M T,k D K M,k D D Q,k I B S,k D M K,k G L F,k B M E,k D B T,k F F B,k I A G,k F O M,k D G D,k F S E]),
  ([N F G L,P I M Q,N D K Q,N I M O,P J K T,P D E J,P F G M,N B D J,N O R S,N I Q R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k D G Q,k D K E,k A M R,k A F E,k F L E,k B Q S,k B R B,k A G D,k B K L,k B S Q,k G B E,k G B I,k I A J,k B T F,k D D Q,k B T L,k F L B,k B R Q,k E L I,k G G E,k B Q E,k E E F,k G G T,k F F E,k G A O]), ([N J K Q,P A D J,P Q S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I K M,k D K F,k D Q L,k B A L,k D O T,k A A F,k A D M,k B A O,k D Q D,k A D I,k E I O,k E L G,k F B A,k F E G,k I J O,k D Q S,k D T O,k F F A,k A E M,k F K L,k F K M,k A M J,k E F F,k I D A,k D R E,k F J M,k I E E,k F K J,k F K O,k I L J,k I K G,k A S M,k D A D,k D E L,k D L F,k A S L,k F L A,k I L K,k G A R,k E B D,k F L E,k F L Q,k B S S,k D K M,k I L L,k I B S,k D M K,k G G L,k G L F,k B Q A,k E M F]),
  ([P F J K,P F G L,N E K M,N M R S,N D Q R,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k D O R,k A A F,k G F F,k E M B,k A M F,k B Q A,k G G B,k G G Q,k D K M,k D M O,k I D B]), ([P F G L,N I J R,P R S T,N D Q R,P A D J,N B Q R,N E K M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D A R,k A A F,k E F B,k B E B,k D Q B,k D Q E,k D T O,k I J G,k B F S,k I L O,k E E R,k G L D,k G L F,k G L Q,k D K M,k D M I,k D M O,k I J F,k G F I,k I D B,k D M T,k A J T,k F Q L,k E F S,k A F G,k I E K,k B R K]),
  ([N B D J,N I M O,P I M R,N D Q R,P J K Q,P D E J,N F G L,N M R S,N G M O],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k D G Q,k D K E,k A M R,k A F E,k F L E,k B Q S,k B R B,k A G D,k B K L,k B S Q,k B S S,k G F E,k G F A,k B T F,k D D Q,k I B L,k F L B,k B T M,k B R Q,k E L I,k G G E,k B Q E,k E E B,k G G T,k F F E,k G E T]), ([N I M O,N F J K,N B Q R,N F G L,P J K Q,N O R S,N D Q R,N M R S,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A Q,k A S L,k D G Q,k D K E,k G L E,k A M O,k D A D,k D L I,k A K Q,k F L A,k I L R,k E A T,k F Q L,k B J L,k B J M,k B J Q,k G R D,k E L I,k E O F,k D D Q,k B M E,k D B T,k F F B,k I A K,k F Q K,k D G E,k F S E]),
  ([P I M O,N F G L,N B Q R,P M O R,N J Q R],[k A A A,k A A B,k A A G,k A A L,k A A O,k I D K,k I D F,k D K E,k F Q L,k E R K,k A F E,k B Q S]), ([N B D J,N I M O,N D Q R,P J K Q,N F G L,N M R S,P M O R,N D K M],[k A A A,k A A B,k A A G,k A A O,k D A R,k D K E,k A F E,k A F G,k B Q S,k B R L,k F Q M,k F R S,k A J O,k D L I,k G F G,k I L R]),
  ([P A D J,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I K M,k I L M,k D K E,k A A F,k A D M,k D Q B,k D Q D,k D Q E,k A J S,k E F B,k F J R,k F J S,k F K B,k F K D,k D T O,k D T Q,k E F O,k I J G,k E D T,k E G I,k E I E,k E I G,k B F S,k E G A,k G K O,k G S S,k E E R,k I L Q,k I L T,k I M A,k E A T,k B J L,k E M B,k G L O,k I L S]), ([P B D J,N I M O,P Q R S,P R S T,N A D J,N F G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A B D,k D G Q,k D K E,k A M R,k D S Q,k A F J,k D Q B,k D Q D,k D Q E,k A D J,k A F D,k A B E,k E K D,k F F A,k B L J,k B L M,k A B O,k B J L,k F R S,k B K O,k E L I,k D L F,k B M E,k F F O,k D D Q,k F O K,k F O T,k E K K,k E L G,k G F E,k D Q L,k D L I,k E J K,k I J G]),
  ([P M R S,P J K Q,N F G L,N A D J,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k D K E,k A A F,k D Q E,k A D J,k F G F,k D G L,k F A T,k I J G,k B L J,k A E A,k E R O,k F R S,k B O I,k I G B,k I K J,k D E M]), ([N D K M,N M R S,P Q R S,P R S T,P F I M,N I M O,N B D J,N F G L,P J K Q,P D F G],[k A A A,k A A B,k A A G,k A A L,k A A Q,k I K M,k D K E,k A M R,k F R S,k A J S,k D S R,k F Q M,k D L I,k F A M,k I M A,k A I S,k G R R,k E G I,k E R J,k F J T,k G K L,k B M G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P I M R,N A D Q,N F I L,P F I M,N E Q R,N J Q R],[k A A Q,k G K L,k G R R,k B M G,k F J T]), ([P J K Q,N I M O,P R S T,P Q R S,N F G L,N A D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k I K M,k I M D,k I M E,k D G Q,k D K E,k A M R,k D S Q,k A J S,k D Q B,k A D J,k D S R,k F L E,k F A M,k B L J,k B K L,k F Q M,k F G A,k A I M,k A I S,k B T F,k E R A,k E R J,k I M F,k G F J,k E G I,k I M G,k D L I,k G G O,k G L E,k B M E,k E G M]),
  ([N I M O,N F G L,P R S T,P Q R S,N A D J],[k A A A,k A A B,k A A G,k A A M,k A A O,k I M D,k I M I,k D G Q,k D K E,k A M R,k D Q D,k A D J,k D Q L,k F L E,k F F A,k B L J,k B L M,k F B A,k B K L,k A K F,k F G A,k F R S,k B T F,k D L F,k G B I]), ([N F G L,P Q R S,P R S T,N A D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k I K M,k I M J,k D K E,k A A F,k A D J,k D T O,k D T Q,k B L J,k I D A,k E R K,k A J S,k I D K,k F A M]),
  ([P I M O,P Q R S,P R S T,P F G L,N A D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I K M,k B A L,k D G Q,k D K E,k A A F,k B A K,k B B S,k D T O,k D T Q,k B D A,k I D A,k I D F,k A J S,k F A L,k A J K,k F A M,k F A F,k I D K,k G T B,k F B D,k G O L,k A Q J,k B L O,k B Q A,k E L O,k E M B,k B M G,k D D I,k G L F,k F J T,k D M I,k E G I,k I E T,k G F D]), ([P I J Q,P E F I],[k A A A,k A A B,k A A G,k A A I,k D G Q,k D K E,k E L O,k F B D,k B Q A]),
  ([P E F G,N I J Q,N J Q R,P R S T,P J K Q,P D E J,P F G M,P F G L,N E K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k G F T,k G G B,k A A F,k B Q L,k D Q B,k D Q E,k E Q A,k D K M,k D T O,k I J G,k I D I,k E R A,k D M O,k G G Q]), ([N F I M,P J K Q,N A D J,P R S T,N J Q R,N M Q R,P F G L,N O R S,N I M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k B T F,k D B D,k D D Q,k G L L,k D F L,k D G Q,k D K E,k D O S,k G L K,k A A F,k D Q E,k I M M,k D M Q,k D M R,k F K T,k F G F,k A S L,k I D J,k A D D,k A I M,k B O D,k E Q S,k I M O,k B L A,k A I G,k E M B,k G L D,k G L F,k D K M,k D M K,k I D I,k E O L,k D M O,k B S F,k I J G,k F F T,k E J K,k B K F,k F L B]),
  ([P D E F,N I J Q,N J Q R,N O R S,P F I M,N G M O,N M Q R,P F G L,P J K Q],[k A A B,k A A G,k A A M,k A A Q,k A A F,k E M B,k G L D,k G L E,k G L F,k D K M,k D L F,k A T Q,k G L G,k E M A,k D M R,k D D L,k I D J]), ([P I L M,P L O R,P J K Q,N I J Q,P F G M,P F G L,P E F G,P R S T,P Q R S,P B G L,P D I L,P L M Q],[k A A A,k A A B,k A A G,k A A I,k F T O,k G A E,k D K E,k D O S,k F B J,k E R J,k F A M,k A G M,k G K M,k F L A,k I M O]),
  ([N G L M,P E F G,P R S T,P J K Q,P Q R S,N I J Q,P F G M,P F G L,N A D I],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k I K M,k D O S,k A A F,k A J S,k B E A,k A T S,k D A J,k F A M,k F E Q,k D M R,k D M K,k I D J,k B M A,k I M S,k D K M,k G G B,k G L D,k G K M,k F T J,k E R J]), ([N I J Q,P J K Q,P R S T,P Q R S,P F G L,N A D I,P F I M],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k I K M,k A O A,k A A F,k A J S,k B E A,k D Q B,k D T Q,k A J K,k F A M,k F E Q,k F A F,k G T A,k I M R,k B Q A,k I M T,k G G Q,k G L F,k G K O,k F T J,k E R J]),
  ([P J K Q,P Q R S,P R S T,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I K M,k I M K,k B O S,k D K E,k A A F,k A J S,k B E A,k D Q B,k D Q E,k A D J,k A J J,k A D K,k D T O,k F A M,k F E Q,k I M L,k E T S,k I M Q,k A Q G,k I O A,k B A S,k F B D,k B Q A,k E M B,k G L D,k G L E,k D K M,k B O L,k G L G,k F K A,k B L M,k E G I,k E S R,k G F E,k I J G,k D L I]), ([N F J K,N J K Q,N M Q R,P F G L],[k A A A,k A A B,k A A G,k A A M,k G L D,k A A F,k G L F,k D K M,k D M K,k I B S]),
  ([P I L M,P Q R S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I K M,k I M B,k D G Q,k A A F,k B A O,k D Q D,k A D J,k I M K,k I O B,k D T O,k F F A,k D Q L,k I B S,k D R E,k I O D,k F B A,k F E G,k I J O,k D J M,k D M K,k A K F,k G B L,k A M J,k E T J,k G G Q,k B Q A,k E M F,k F R L,k G A G,k I I G,k I L J,k G D D,k G L S,k G L T,k D L L,k D M Q,k D M R,k G R S,k I B T,k G R T,k B L Q,k B M I,k F S A,k F G E,k D D L]), ([P Q R S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k I M B,k I O E,k B A L,k D O T,k A A F,k D Q D,k A D J,k I M K,k I O B,k D K M,k D Q S,k F F A,k I M L,k D Q L,k D S D,k F B A,k F E G,k G D A,k A M G,k A M J,k F I F,k G G B,k B O L,k B Q A,k I K G,k G A G,k I F Q,k I I G,k B O O,k G R L])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D J L,N E F G,P B E J,P F J K,P K Q S,P Q S T,P K Q R,P A G I,P L M Q],[k A A A,k A A B,k A A G,k A A Q,k B A L,k A A F,k A L I,k D Q S,k A L G,k G D A,k E G F,k E K I,k F G L,k F L K,k B K F]), ([N M Q R,P G I L,P F J K,P R S T,N I M O,P F I L,P K Q S,P Q S T,P K Q R,P M O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k I O F,k B A L,k D K E,k A A F,k A J J,k D S S,k D T B,k D T I,k D T T,k D Q S,k F A E,k B E Q,k G Q A,k G Q B,k G Q D,k D S K,k B O L,k D A D,k D E L,k F L A,k E Q F,k F L S,k G G A,k B Q A,k I O G,k E M D,k E M F,k A J Q,k F Q Q,k F Q R,k D Q Q,k I G Q,k I G R,k F I I,k D D Q,k B J M,k I K E,k E G F,k E G G,k E A R,k D L O,k G B I,k F L O,k B R D,k G E O,k G T K]),
  ([P D E F,N I L M,P I O Q,P Q S T,P G O Q,P M Q R,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A Q,k B A L,k D O R,k A A F,k D Q D,k E M D,k E M F,k D K M,k D Q S,k I F O,k I G E,k D S E,k F A S,k I I D,k A K B,k F R K,k F R A,k G O E,k G O G,k D E S,k B Q T,k F Q T,k E A R,k B J M]), ([N I L M,N I M O,P F J K,P R S T,P Q S T,P K Q S,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k I O F,k B A L,k D O R,k A A F,k D Q D,k D O L,k D T B,k D I A,k D K M,k D Q S,k D S A,k I O I,k I O J,k B Q A,k G G A,k G G B,k F D O,k A M F,k D S E,k F E D]),
  ([N D E F,P I L M,P F J K,P Q S T,N I L O,N L M Q,N Q R S,N E K Q,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k B B T,k B A L,k D A R,k D K E,k B Q A,k B Q B,k B Q F,k B Q Q,k D J T,k D O L,k E A K,k D Q B,k D Q D,k D Q S,k F B J,k G F T,k G J G,k G J I,k E R A,k D A A,k D O A,k G G Q,k G G R,k F L A,k D M L,k B T D,k F A S,k I J J,k A G F,k F R R,k E Q D,k G I Q,k I D E,k D I F,k G I L,k I G R,k F R Q,k E D K,k F K R,k B K M]), ([P M Q S,N F I L,N J K T,P Q S T,N L M R,N Q R S,P E F I,N J K R,N I M S,P F G L,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A M,k D I B,k B D Q,k A I I,k D G S,k D K G,k I F O,k B A L,k D O L,k D Q D,k E L I,k D R A,k E I L,k F A S,k F R J,k F R Q,k G M L,k G M M,k G T D,k D O A,k A L A,k B M F,k B R R,k A T E,k I D E,k A K T,k F F O,k E B R,k D D F,k D F Q,k F J J,k B K J,k I G R,k I J S,k F O I,k I F L,k D F K,k G Q M]),
  ([N F I L,P B G I,P F J K,P D E F,P M Q R,N E K R,P Q S T,N L M R,N Q R S,P F G L,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B T D,k D D L,k D G Q,k D K E,k E A K,k B A O,k D Q B,k A I J,k A L I,k E M D,k E M F,k E L I,k A L G,k I D G,k I F O,k B D O,k I O M,k D I I,k D R F,k F R D,k F R J,k E Q J,k E J Q,k E G A,k F M L,k F L B,k F G L,k B K F]), ([P D K M,P B E J,P F J K,N E F G],[k A A A,k A A G,k A A J,k A A M,k A A Q,k A A F,k D Q B,k A L I,k D T O,k A L G,k E G A,k E K D,k F G L,k F L K,k B K F]),
  ([N M Q S,P M Q R,P B G I,P F J K,P K R S,P R S T,P I L M,P F I L,P E G I,P A G I,N E F G,N G I O,P L O S,N F K R,N J K T,N L M S,N I M Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k B I J,k D L G,k D K J,k B I O,k B A O,k D Q B,k F L A,k D R F,k G S R,k E Q J,k I I B,k G L J,k F M O,k D K T,k I O Q,k G S Q,k F J D,k F R M,k F S A,k I K A,k E G G,k B J M,k D L O,k E A R,k B R D,k F M D,k G T O,k G E Q]), ([N J K Q,P F G L,P F J K,P R S T,P Q S T],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I O F,k B A T,k D K F,k D Q L,k D Q M,k D Q O,k D Q B,k D Q D,k A J J,k A L I,k D G I,k D T B,k E A E,k E A K,k D R K,k B G R,k F A E,k I B T,k E T S,k I D A,k E T J,k G Q D,k I O K,k G L J,k I B S,k I D Q,k B O K,k D A A,k D E J,k D K R,k D T T,k F L A,k A I M,k E R G,k I O L,k E L I,k E M D,k E M F,k E M L,k E M S,k D Q Q,k I D B,k I D G,k A R J,k E R I,k I O O,k A Q J,k I O R,k A Q I,k E I L,k F A S,k I I D,k F R K,k F S A,k G O I,k G O J,k D K T,k B L Q,k B R D,k I G R,k F J L,k E A R,k A R G,k B J R,k F S T]),
  ([P F G L,P F J K,P R S T,P Q S T],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A Q,k I O F,k I O S,k A A F,k D Q B,k D Q E,k E M B,k E T E,k B Q A,k B F T,k I I I,k D T T,k D M I,k F D D]), ([P J K Q,P J Q R,N Q R S,P F J K],[k A A A,k A A G,k A A J,k A A M,k A A O,k A R F,k A A F,k D T L,k D Q B,k E T E,k E T O,k E T D,k I I I,k D Q J,k D T S,k I I O]),
  ([P E F G,N F G L,P Q S T,P F J K,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D K E,k A M R,k A A F,k D J T,k D T B,k E A E,k E A K,k D Q B,k D Q D,k E K L,k E L I,k F B D,k D I A,k F B O,k A E O,k B J L,k B Q F,k D R K,k B Q S,k I Q A,k F Q M,k I B S,k I B T,k A I M,k D T T,k A S I,k E R A,k B S Q,k G G O,k F K R,k F L E,k E B A,k E B D,k I D G,k D L G,k G I M,k E I L,k I I D,k A I L,k F J G,k G I R,k A I Q]), ([P F J K,P Q S T,P R S T],[k A A A,k A A G,k A A J,k A A Q,k I O F,k I O T,k E A E,k A M T,k I Q B,k B M E,k D B T,k E G M,k I B T,k A S I,k A S J]),
  ([N J K T,P M S T,N F I L,P Q S T,P F G L,N Q R S,P E F I,P M Q S,N J K R,N L M R,P D E F],[k A A A,k I O M,k I F M]), ([N J K Q,N E F G,N Q R S,N F J K,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D G R,k G L D,k G M O,k A A F,k B Q A,k D G I,k D O L,k E A E,k D I M,k D K M,k A S S,k G M S,k I B T,k G L G,k I B S,k B M F,k B R R,k A S I,k D D L,k D B T,k F F O,k F L B,k G L F,k G M R,k A F J,k D M L,k D M M,k D O A,k A F I,k E L E,k I J J,k B J A,k E D M,k I D B,k I D E,k I Q E,k E B D,k B J R,k F F B,k F T A,k F M T])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N I L O,N A D J,N E F G,N B D J,N E I L,N F I L],[k A A A,k A A B,k B S F,k D D L,k D F L,k D G Q,k F F T,k F L B,k B K F]), ([P E F I,P K Q R,P D E I,P I L O,N K Q S,N G L O,N A D J,P M O S,N Q R T,N E F G,P I L M,P L M Q,N B D J],[k A A A,k A A B,k A A I,k B A L,k D F L,k D G Q,k B Q A,k B A K,k F L B,k E L Q,k B K F,k I D O,k F F T,k I K E,k B S E,k D M T,k E O J,k I E O]),
  ([N G L M,P I M Q,N K Q S,N E F G,P I L M,N F I L,P J K Q,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k B A L,k A A F,k B Q A,k D Q B,k D Q F,k B A K,k A T S,k D M I,k A I J,k E M B,k B G B,k I I I,k B O G,k D M L,k E E T,k E J I,k E O S,k F A J,k A D D,k A D G,k G G I,k B L M,k B L I,k I Q G,k I Q I,k D D I,k E S O,k I E O,k I E Q,k D M T,k D D Q,k I K E,k E T A]), ([N E G I,P D F G,P J K Q,N K Q S,P M O R,N F J Q,N G I O,N G I M],[k A A A,k A A B,k A A G,k A A L,k D E Q,k D E L,k B A L,k A A F,k B A K,k D E I,k E R Q,k E R S,k I D M,k I E Q,k B B O,k F A J,k D T S,k D E S,k I F R,k E S A]),
  ([N B D J,P J K Q,N Q R S,P B E F,N E G L,N K Q S,P M O R,N G I M,P D E F,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k D K E,k A A F,k D T B,k D T L,k A J S,k D Q B,k A F E,k A F O,k F L E,k B Q S,k A F M,k B K L,k E R K,k E R T,k D R K,k E D L,k I Q K,k F L D,k B K I,k E D D,k F F S,k E E R,k E E T,k E F Q,k D F S,k I I I,k I I O,k D T S]), ([N E F G,N Q R S,N F J K,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I Q F,k D G Q,k D K E,k G L D,k A A F,k B Q A,k B J D,k D T L,k D I L,k D I Q,k G L E,k A J S,k F A K,k D K M,k B J B,k B G B,k G L G,k D T Q,k D L G,k I Q J,k G L F,k A K S,k B R Q,k A K R,k I Q L,k E A T,k E J G,k E J I,k B J Q,k D I S,k I I I,k D G A,k D L D,k D T S,k G L R,k I I O,k F R B,k E J S,k D R K,k E E L,k E R K,k B L J]),
  ([N K Q R,P F G K,P E F G,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k D M D,k D R O,k D T G,k B A L,k D K E,k A A F,k D T L,k D Q B,k E L K,k G I T,k F B I,k B A K,k F B D,k I I I,k B Q E,k B T T,k D R K,k D J L,k D T S,k F L A,k I Q A,k G G F,k E Q O,k E O R,k I I O,k D I S]), ([N M O S,P J K Q,N B D F,P K Q R,N F J K,P E F L],[k A A A,k A A B,k A A G,k A A L,k A A M,k B O G,k D K E,k A A F,k E E T,k D J L,k D M I,k A D G,k G G F,k G L F,k E O S,k B L J,k F Q M]),
  ([P J K Q,N F J K,N Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k I Q M,k B A L,k D G Q,k D K E,k G L D,k A A F,k F A K,k G L E,k B A K,k E K L,k E L I,k D K M,k A R T,k A E O,k B J L,k B Q E,k G L G,k E A T,k B R B,k F L E,k B S O,k I Q O,k E E T,k F D B,k I Q Q,k F G F,k I B K,k B O D,k G G E,k E O S,k F K T,k F L A,k B T B,k D A D,k E S O,k I E Q]), ([P F G L,P Q S T,N Q R S,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k I Q M,k I Q R,k A R D,k D K E,k G L D,k A A F,k D J T,k D O L,k E A E,k D I M,k G L F,k G F T,k G M R,k E L I,k D J F,k D K M,k G M S,k I B T,k D O A,k B Q F,k G L G,k I B S,k D A A,k B T D,k D M L,k F L A,k F A S,k I J J,k F R R,k E Q D,k G I Q,k I D E,k D I F,k G I L,k I G R,k F R Q,k E E F,k F K R,k F F E,k B K M]),
  ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I O F,k I Q D,k D K E,k A A F,k D Q D,k D J T,k D T B,k E A E,k G L D,k G L E,k I Q M,k I Q R,k I Q S,k D K M,k E L I,k F B O,k I B T,k I B S,k B J L,k B Q F,k A S I,k D T T,k B S Q,k F K R,k F L E,k E B A,k E B D,k I D G,k D L G,k G I M,k E I L,k I I D,k A I L,k F J G,k G I R,k A I Q]), ([N F G L,N J K Q,P R S T],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k I Q T,k D G R,k D K F,k A M R,k A M T,k A A F,k D Q B,k D Q E,k B J I,k D I A,k D T O,k B J K,k D K A,k E A F,k I B S,k I B T,k D T T,k A S J,k B T D,k D B G,k A S I,k F K T,k B O B,k B S Q,k D B T,k A I M,k F G F,k F K R,k F L E,k E L I,k E R A,k A D M,k B J L,k B Q F,k G G O,k E G A,k A B F,k E A S,k E B A,k E B D,k F R Q,k B R I,k D Q Q,k I D G,k B S F,k G I L,k E D S,k G I M,k I D E,k F Q J,k I K B,k D L I,k D G M,k E I M,k I I E,k F J G,k G D M]),
  ([P B D J,P E F G,P J Q R,P F G L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I Q T,k D K E,k D O S,k G F T,k A A F,k A E S,k A E T,k B F I,k F L F,k D Q B,k D Q E,k B J I,k E L I,k D T O,k A F S,k B F J,k D K A,k E A F,k B J L,k B Q F,k E R A,k E K S,k E B A,k E B D,k E B F,k G G Q,k G G B,k F T T,k D K M,k I D B,k D M O,k E I M,k I I E,k F J G,k B F E,k B F G,k A M D,k G I R,k B Q R,k A I Q]), ([N J K R,N J K T,P B F I,P E F G,N B F G,P I L M,P D E J,P R S T,N G L M,P L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I Q T,k D K G,k D Q Q,k I D B,k I D E,k I F J,k D Q A,k A I M,k D Q E,k B J I,k E L I,k D M O,k I B Q,k B F R,k E R I,k D K A,k D O M,k B Q F,k E I M,k F A T,k I I E,k B T A,k A M M,k G I L,k G K D,k G J I,k F R Q,k F J K,k B K M,k F F E]),
  ([N J K T,P B F I,N B F G,P I L M,P L Q S,N G L M,P D E J,P R S T,P E J K,P E F G,P L Q R],[k A A A,k A A G,k A A J,k A A M,k I Q T,k A I O,k I R D,k D K J,k A K M,k A A F,k D Q B,k B J I,k A M B,k B E D,k E E D,k E L I,k F B E,k D M F,k D K A,k D O M,k E Q R,k I I E,k B L E,k E R A,k I E L,k D M O,k G G R,k G I L,k G M K,k E O M,k B K M,k F F E]), ([P J K R,P B F I,N A D E,N B F G,P I L M,N F I L,P E F O,P L Q S,N I J R,N G L M,P D E J,P R S T,P E J K],[k A A J,k A A M,k I Q T,k A M B,k E Q D,k B E E,k B J I,k E Q R,k I J K,k D K A,k D O M,k I E L,k D M O,k G I L,k G M K,k E O M,k B K M,k F F E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P I L M,P E F G,P R S T,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I Q T,k I R A,k B A T,k D K F,k I B S,k A K M,k F B J,k A A F,k D Q B,k D Q E,k B J I,k G F T,k E L I,k F B E,k D T O,k B J K,k D K A,k D O M,k D R L,k D T D,k E A A,k E A F,k B Q F,k I D A,k I R B,k F B O,k I B T,k F L E,k A S L,k D A A,k B S S,k F L A,k F D G,k A I M,k E R A,k G G Q,k G G R,k A T T,k B T D,k D O A,k D O D,k I R E,k E E F,k I R F,k I D B,k I D E,k D M O,k G I L,k G M K,k F A T,k B K M,k F R Q,k F F E]), ([P E F G,N J K Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I Q T,k I R A,k I R G,k D G R,k B A L,k D O R,k D O S,k D O T,k A A F,k D Q E,k B J I,k A M O,k B A K,k D K M,k D Q S,k D T D,k E A F,k A S A,k F B K,k G G B,k G L D,k F B T,k F B O,k D S M,k A M F,k E I B,k E Q S,k G L B,k F E E,k F G R,k A I M,k F L G,k F L I,k D S F,k B K S,k E T L,k F D E,k A G J,k D A J,k B T K,k A G R,k F I B,k F F M,k G E F,k E E J]),
  ([P D K R,P L M R,P B G L,N G I O,P G I L,N E F G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A Q,k B A L,k G L D,k A A F,k B Q A,k B A K,k A L I,k D Q S,k A I J,k E E A,k E M D,k A S A,k A L G,k E Q G,k D Q Q,k A K K,k E G G,k E K J,k A K J,k F G O,k F G Q,k F L K,k B K F,k A A R,k F G L,k E B Q,k F L S,k F Q D,k B K S,k A B M,k F I J,k F G M,k E O A,k A G I,k B T K]), ([P F G O,N L M Q,P L M R,P A B L,P F J K,P B E G,P E G L,N D K R,P A B J,P R S T,N F J R,P G O S],[k A A I,k A A J,k A A O,k I Q D,k G T J,k B J I,k E D O,k D G J,k D O M,k G O K,k G E M,k F L M,k E A R,k A B G,k B J R,k F Q F,k F T G]),
  ([N B G I,P L M R,P F G L,P E G L,N D K R,P R S T,N F J R,P G I L,N J K R,N F J Q,P B G L,P A G L,N A D E,N I M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k I Q T,k G S L,k D A D,k B T S,k D Q Q,k B A L,k D O R,k D O S,k G L D,k A A F,k B J I,k G O O,k A M Q,k G E S,k D Q S,k I A E,k B J E,k D G J,k D O M,k D T D,k D S T,k F R A,k F E L,k G E R,k A E J,k B J F,k G O Q,k I G E,k A E G,k A G Q,k B K S,k D A Q,k A B Q,k A B R,k A B S,k F I A,k E D S,k G E L,k G I S,k B L G,k F Q R,k B S B,k I R K,k B Q T,k E A R,k A B G,k B J R,k F Q I,k F T G]), ([N F G O,P L M R,N I M O,N F J Q,N D K L,P G I L,P R S T,N E F O,N E F G,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k I Q T,k A K T,k B M F,k A O S,k B A L,k F R A,k G L D,k A A F,k B J I,k B Q G,k A J E,k B Q T,k E G O,k F G K,k D Q S,k B J K,k D G J,k F Q T,k A J M,k E A R,k D Q Q,k D E L,k B J R,k B K E,k E D S,k G O O,k F Q I,k D S S,k F T G,k I G E]),
  ([P L M Q,P B G I,P G I L,P D E F,N D K R,P R S T,P F I M,N L R S,N D J L,N I M O,N F J Q],[k A A B,k A A G,k A A I,k A A O,k A A Q,k I Q T,k F L Q,k G L D,k G O M,k A A F,k B J I,k E M D,k E M F,k D S M,k D B L,k B J K,k D J J,k B I I,k I G E,k I G O,k D S S,k G O O,k D E L,k D L J,k F Q R,k G T M,k B J M,k G E J,k E A R,k E B F,k D E B,k F L O,k G A B]), ([N M R S,P E G L,P R S T,N I M O,N F J Q,N E F G,P F G L,P B G L,P A G L,N I L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I Q T,k D S F,k B A L,k D Q A,k A A F,k B Q A,k D Q B,k B J I,k D I A,k D K M,k D Q S,k D S B,k D G J,k D K A,k D O M,k D T D,k G L D,k B E T,k I I M,k G O Q,k E E A,k E M D,k E M F,k I R J,k D Q Q,k I G S,k A K E,k A K I,k G E I,k G E R,k F Q S,k G A K,k I R L,k D D Q,k I R M,k F L L,k I R O,k G E L,k G O K,k B M S,k G I S,k E O A,k G E M,k B L G,k A D S,k F L O,k F Q O,k F G K,k E A R,k B M L,k E D S,k B J R,k F G T,k F T G,k F Q I]),
  ([P M R S,P G I L,P D E F,P F I L,P J Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I Q T,k D O R,k G L D,k D Q E,k B J I,k E M F,k F A T,k D O M,k I F Q,k I I E,k A K B,k F R K,k B F G,k F R A,k G R E,k G O G,k D E T,k B Q T,k F Q T,k E A R,k B J M]), ([N I L M,N I M O,P R S T,N E F G,P F G L,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A Q,k A A F,k B Q A,k D I A,k D K M,k E M L,k G L D,k I R R,k A L I,k E M D,k D S F,k D Q Q,k E M R,k G S O,k B O Q,k D A J,k D F A,k I R Q]),
  ([N F G O,P F I L,P E G I,P F J K,N M R S,N G L O,P I L M,N I M Q,P R S T,N E F G],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k G M D,k I Q D,k A L A,k B M F,k A O E,k D Q B,k D T O,k B J I,k A K T,k E G O,k F G K,k F G O,k D G J,k B Q G,k D Q Q,k E G A,k E D S,k F R M,k F S A,k D L I,k A J I,k B R D,k A J G,k E A R,k B J R,k B K B,k F T B,k F Q G]), ([N A B D,P G O S,P E G I,P F G O,P R S T,N M R S,N G L O,P D E F,P D E G,P G L M,P K R S,P M Q S,N I M Q,P A G I],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A Q,k A Q A,k E L M,k B I R,k D K E,k A A S,k B J R,k G L F,k D G I,k F F J,k F F K,k F T B,k A F J,k I O Q,k E K J,k F R M,k F R O,k G E I,k D L I,k B M M,k G T J,k F F D,k F F Q,k F Q E,k E D O]),
  ([P B E G,N B D F,P F I L,P F J K,N E F G,P I L M,P E G I,P B G J],[k F K S,k A F Q,k F S A,k I O Q]), ([P E G L,P D E G,P G L M,N E J M,P B G I,P F J K,N E F G,P M Q R,P J M Q,N G L O],[k A A A,k A A B,k F R G,k F R O,k D K E,k E F J,k I O Q,k F G B,k F M Q,k B K T]),
  ([P D E G,P F I L,P E G I,P R S T,N M R S,N G L O,P M Q S,P A G I,P F J K,N E F G,P I L M,P B G I,P M Q R],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k I Q T,k B I R,k A I F,k D A R,k B A O,k B J I,k D O L,k A I J,k E M D,k A G L,k D R G,k B J E,k D Q Q,k I D B,k I D G,k E M J,k B J F,k D M O,k I R T,k G O G,k E Q J,k I S D,k A L S,k B S D,k D F J,k I S B,k I S A,k E A R]), ([P A B G,N D K M,N I L O,P F J K,P I L M,N E F I,N B E G,N A D E],[k A A G,k A A Q,k A B K,k B L B,k E B S,k F R K,k A F L,k G L I,k B S F,k D A A,k F R Q,k F F F])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D K M,P E G O,P M Q R,P D E F,P R S T,N B D F,N G L O,N I L O,P F J K,P I L M,N B E G,N M R S,P I O S,P F I L],[k A A A,k A A J,k A A Q,k I Q T,k E L T,k F S A,k E E A,k E M D,k B J I,k B K A,k B R D,k I S F,k D Q Q,k I D B,k D O M,k G T R,k B K T,k D M O,k F M E,k F M K,k E B K,k G E K,k G E Q,k G I J]), ([P F I L,N M R S,P M Q R,P F J K,N E F G,P R S T,N I L O,P I L M,N G L O,P I O S,P M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k B I R,k D K E,k B Q A,k B I O,k B A O,k D Q B,k A J J,k D O L,k A I J,k E E A,k E M D,k D R G,k E T T,k I D B,k I D G,k E M J,k G L J,k D M O,k B O K,k D A A,k D E J,k I R T,k I S E,k G O G,k A E R,k B J M,k B L G,k E Q J,k A E Q,k E A R,k I S G,k A J R,k I O Q,k E F J,k F M Q,k F G B,k B K T]),
  ([P D K M,P F L M,P M Q S,P G O Q,N F J M,N F L O,N E F G,P B F I,P F J K],[k A A A,k A A B,k A A I,k A A Q,k I O Q,k D G Q,k B Q A,k A F O,k F K T,k E M E,k B R R,k I D T,k G O G,k G M M,k E Q K,k F M L]), ([N M R S,P F J K,P F G L,P M Q S,N E F G,N I L O,P M Q R,P R S T,P I L M,N G L O,P I O S],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A Q,k B I R,k I S I,k A Q E,k D G Q,k B Q A,k B A O,k D Q B,k D G I,k D O L,k E A K,k A Q M,k B T D,k D B B,k D D L,k E M D,k D R G,k A Q K,k I D B,k I D G,k E M J,k D J O,k D M O,k I S J,k F R J,k F R L,k F R T,k A Q Q,k G M L,k G M M,k B M I,k D O A,k B Q T,k F G J,k I D E,k E A Q,k E D Q,k A Q O,k B J R,k F M S,k F S T]),
  ([P B D F,N B K M,P I L M,P E O Q,N F I Q,N I L Q,N F G O,P F J K],[k A A I,k A A O,k E A R,k B J R,k F S S,k F T A,k A F A,k F M T]), ([P F J K,P I L M,N I L O,N E F G,P F G L,P J Q R,P R S T,P M Q S,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I O T,k D A R,k D K E,k B Q A,k B I O,k D S G,k D Q B,k D Q D,k D Q E,k A J J,k B J I,k E M D,k E M F,k E M L,k F F A,k E T T,k B J E,k D G J,k D O M,k D T D,k I F Q,k G O S,k G L J,k B J F,k G O Q,k D A A,k D E J,k D L O,k A G L,k I S K,k E I M,k E L F,k F A T,k I I E,k F R K,k B F G,k G R E,k G O E,k G O F,k G O G,k A T I,k D L Q,k D O A,k A L A,k B M F,k B R R,k A T G,k G R I,k I D E,k A K T,k E B S,k D D G,k I S L,k B K J,k B Q T,k F L D,k I S B,k G D L,k D D L,k F J G,k B J R,k F F B,k F T A,k F M T]),
  ([P I L Q,P B D J,P R S T,P L Q S,N I J R,P L Q R],[k A A A,k A A L,k I E L,k I D E,k E K A,k A J T]), ([N A B D,P I L M,N B K M,P E O Q,N I L Q,P E F I,P A E F],[k A A I,k F F B,k B J R,k F M T,k F T A]),
  ([N J K Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I Q T,k I R A,k I R I,k B A T,k D G R,k D O S,k A A F,k D Q B,k D Q E,k A J J,k B J I,k B Q A,k D T O,k B J K,k D G J,k D O M,k D R L,k E A F,k I D A,k E T R,k I B T,k I R S,k A O K,k I B S,k D T T,k E A B,k I S M,k A O I,k G L F,k G L G,k G M R,k G M S,k D B B,k D D L,k D O A,k D O D,k B M F,k B R R,k E L Q,k F F O,k F G E,k F L B,k A D M,k I S O,k A D L,k A B T,k E D Q,k I S Q,k E A Q,k E B A,k E B D,k B Q T,k I D B,k I B O,k D M O,k D D G,k E I M,k I I E,k F J G,k G D L]), ([N I L Q,N A D J,N B F G,N F I L,P G O Q],[k A A A,k A A B,k B T E,k G M K,k D G Q,k B K M,k F G A]),
  ([N F G O,P M O S,N K R S,P J K Q,P K Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A Q,k B A L,k D G Q,k D K E,k A A F,k E E T,k E J I,k E T E,k B A K,k A D J,k F L E,k G L D,k G L E,k B L L,k B K M,k D K M,k F Q M,k F G A,k G L G,k A D D,k E O S,k A G G,k B T K,k G G F,k B L D,k E L I,k A L A,k B R R,k A K T,k F F S,k B K J,k F L D,k D E I,k D E L,k E R R,k I E T]), ([N E G I,P D F G,N K R S,P M O S,N G I M],[k A A A,k A A B,k A A G,k D E L,k B A L,k I E T,k B A K,k E R R,k D E I]),
  ([P A B E,P I K R,P G O Q,P F G O,P D E F,P K Q S,N F I L,P B E J,P J S T,N A D J],[k A A A,k A A B,k A A Q,k E D G,k B A L,k D F L,k F F S,k B A K,k F F T,k B R S,k B S E,k E L S,k G K Q,k G M J]), ([P I M O,N B E G,N E F G,P K Q S,P R S T,N I J R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I Q T,k I S R,k B A L,k D G Q,k D K E,k A A F,k B Q A,k B J I,k E F A,k E J J,k E T F,k G F S,k B A K,k B B S,k A I J,k B J E,k B J K,k D O M,k A D J,k G L D,k B D A,k E O T,k B J F,k B G O,k B S A,k G L G,k B M R,k B S K,k G G I,k D T S,k B E J,k B L M,k I E M,k F A L,k B F O,k E I A,k I E T,k I S T,k B F M,k G K J,k I T B,k B O J,k B K F,k B K J,k B K K,k F F J,k F L B,k E B Q,k D D I,k F Q A,k E S O,k G I K]),
  ([P B E F,P I K R,P K Q R,P D F I,P G O Q,N B D R,N B E G,N E I L,N B D J,N A D J],[k A A A,k A A B,k A A Q,k B A L,k D G Q,k F F S,k B A K,k F L B,k B K J,k B K K,k D D I,k F Q A,k E S O,k G I K]), ([P I K R,N B D R,P F G O,P G O Q,N A D J,N F I L,N E F G,P K Q R,N B E G,N E I L,N B D J],[k A A A,k A A B,k A A I,k A A O,k B A L,k D F L,k B Q A,k B Q I,k A D J,k B A K,k B L M,k I T E,k B K F,k B R S,k F F T,k E L S,k B S E,k G M J,k E O J])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P D F G,N E F G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k A I E,k I Q T,k I S R,k D K E,k D O R,k A A F,k B Q A,k D Q B,k A K O,k B J I,k E R K,k E R L,k F Q M,k E M B,k E O F,k B J E,k B J K,k D O M,k E A F,k D R L,k G L D,k G L E,k I A D,k B J F,k B E F,k D K M,k D B Q,k D T S,k F A L,k G L G,k I I I,k I T A,k E E T,k E J I,k E O S,k E S G,k I S T,k F L D,k G G I,k D M E,k I Q G,k G F S,k I T D,k B O L,k F F J,k E B Q,k I T F,k I E S,k D M T,k E O I,k E S J,k B K I,k B R Q,k F F S]), ([N E F G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I Q T,k I S R,k I T G,k D K E,k A A F,k B Q A,k D Q B,k B J I,k A I J,k E M B,k B J E,k B J K,k D O M,k E A F,k B O G,k B T J,k G L D,k B J F,k D K M,k D T S,k G L G,k I I I,k B E J,k E E T,k E J I,k E O S,k B E G,k F A L,k A D G,k A F B,k G G I,k E M L,k I S T,k B L J,k B J T,k I Q G,k G L F,k G O S,k D F A,k D M J,k D M T,k A L L,k I I R,k I E S,k F L D,k G F S,k I T F,k E B Q]),
  ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I Q T,k I S R,k I T I,k D G Q,k D K E,k D O R,k A A F,k D Q B,k B J I,k A M O,k E L I,k F B D,k B J E,k B J K,k D O M,k F B R,k B J L,k D R L,k B J F,k I A D,k E A T,k B E F,k I Q A,k D T S,k F L E,k F A L,k B T J,k G L D,k I I I,k B S O,k D K M,k G E G,k I S T,k F D B,k G L G,k G J A,k D M E,k G F S,k E B Q,k F Q B,k B S K,k E O S,k G L A,k F K T,k E E J,k B K O,k F F L]), ([P E F G,P K Q R,N F I L,N A D J,P G O Q,P F G O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k G J I,k G M K,k D G Q,k D K E,k A A F,k B A O,k D Q B,k D Q D,k A D J,k E A O,k A M M,k F B K,k A M O,k D T O,k B G M,k E R F,k F A I,k A M L,k B G L,k A I M,k B Q M,k G M S,k F K T,k F L A,k F Q M,k F E B,k E T I,k B T D,k B K R,k B L K,k D R E,k I D D,k F D F,k F D A,k E A I,k F E A,k D A L,k D M B,k A G S,k F I R,k F F M,k F T Q,k E E G]),
  ([P I L O,N F M O,P F J K,N F I L,N E F G,P E F I,P F G L,N J K Q,N J K R],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I T J,k D K F,k I B T,k I D D,k B Q A,k D J S,k B A O,k D Q B,k G M F,k D M Q,k E A I,k A I J,k I D A,k D R I,k G L L,k E M K,k F R J,k E G A,k F A Q,k I O Q,k B T Q,k D R D,k A R I,k E Q I,k A G K,k F M L,k F G M,k B K O]), ([P A B E,P F L M,P F G O,P F J K,N E F G,N A D J,N F I L,N J K Q,N J K R],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I T J,k D F M,k D G R,k A A F,k B Q A,k B A O,k D Q B,k D Q D,k A D J,k E B S,k E A O,k F F T,k D I A,k D T O,k A I J,k B L M,k B R Q,k B R S,k I D B,k I D A,k A I G,k E A D,k B S G,k A L F,k E O B,k I T L,k A Q M,k B S F,k B T D,k D I D,k A Q K,k F R Q,k F G A,k B I D,k F A R,k I O Q,k B K Q,k F A Q,k D R E,k F M M,k D O Q,k E M I,k E Q L,k G R F]),
  ([N I L O,N E F L,N A D J,N F I L],[k A A A,k A A B,k A Q M,k D D L,k D G Q,k A Q K,k F G E,k B M I]), ([P K Q R,P F G O,N A D J,P G O Q,N F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k I T J,k I T K,k B O S,k A A F,k A D J,k E A O,k B Q A,k A D K,k D I A,k D T O,k B L M,k F A I,k G M S,k I B S,k I D A,k E M D,k E M E,k G O K,k B M B,k I T M,k A J F,k B K F,k A F O,k F L K,k I O Q,k E K F,k F R K,k F R L,k G B F,k G B R,k I T O,k B L J,k I B T,k I D D,k I T L,k D M Q,k E A I,k B M G,k G L T,k G D D,k I G L,k F I S,k D E F]),
  ([N G L M,P O R S,P D F I,P J K Q,N E F I,P I M Q,N J K R,N L O R],[k A A A,k A A G,k A A L,k A A M,k A A F,k D Q B,k A T S,k D M G,k D M S,k I D F,k I I K,k D D Q,k F A K,k E T B,k I K F]), ([N I M O,P B E G,P J K Q,P O R S,N G I M],[k A A A,k A A B,k A A L,k A A M,k D E L,k D L B,k D K E,k D Q B,k F L D,k I I K,k E J J]),
  ([P K Q S,P D F G,P O R T,N I Q R,N G I O,P B E G,P J K Q],[k A A A,k A A B,k A A G,k A A L,k D K E,k E J J,k F A K,k F L D,k D E O,k D E R,k I F S,k E S B]), ([N J K R,N E F I,P D F I,N A B E,N E F L,N A D F,N K Q R,P I L O,P F G O,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A Q,k I T J,k B K G,k B E I,k B B D,k D K G,k D Q L,k I D B,k I D D,k B A L,k A A F,k D Q D,k D Q E,k B B B,k B B J,k A J S,k E K O,k E A D,k E A I,k B A K,k D T O,k B F T,k D D J,k G L E,k B F S,k D L F,k E S M,k B D J,k I T R,k G L F,k A K R,k B L J,k B K I,k E R K,k E R T,k I T S,k E S T,k I D F,k D D R,k D T R,k I E I,k I T T,k I E R,k E R Q,k D E I,k D K K,k F L D,k I I S,k E J T]),
  ([N M O R,N F I M,N A B E,N A D F,N K Q S,N E F I,P J K R,N F J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k I T J,k D D R,k B A L,k D K E,k A A F,k D I Q,k B A K,k B I E,k D M G,k E A D,k G G D,k G L F,k B G D,k I E R,k B K I,k B L J,k E J L,k E R Q,k F L D,k D E I]), ([N E G I,P I K Q,N F J K,N A D F,N E I L],[k A A A,k A A B,k A A G,k A A M,k A L L,k B A L,k A A F,k B A K,k D F A,k D E I,k G L F,k E R Q,k B L J]),
  ([N D F G,P I K Q,P B E I,P G O R,P J K R,P D F I,P F I K,N A B E,N K Q S,P E G I,P J K Q,N F J K,N A D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k I T J,k E I R,k B L J,k D K E,k A A F,k D I L,k B J T,k G L F,k E A T,k D M J,k F L D,k I I R,k I J A,k B K J,k E S S,k G F R,k G J R,k E B O,k F O J]), ([P I M O,N K Q S,N E F I,N A B E,P A E F,P F G O,P J K R,P D F I,N A D F,N E I L,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A Q,k I T J,k B K K,k B E K,k B A L,k D K E,k A A F,k D Q B,k E G O,k D T M,k A J S,k B A K,k B B S,k D T O,k D D I,k E S T,k J A B,k I D M,k I I K,k J A D,k D O Q,k E A I,k J A E,k E R K,k G F B,k I D J,k E J R,k F F I,k F L D,k E B M,k B K I,k B K J,k F O J,k G G D,k G J R,k D M J,k E S S,k I J A])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N K Q S,N A B E,P A E F,N K Q R,P I L O,P J K R,P D F I,N E F I,P F G O,N A D F,N E I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A Q,k I T J,k B K K,k J A F,k B A L,k D K E,k D Q B,k E G O,k B A K,k G L E,k D D I,k D E L,k D L B,k D L E,k I I K,k I I R,k I J A,k D O Q,k E A I,k E J L,k E S S,k G F R,k I D L,k F F I,k F L D,k E B O,k B K J,k F O J,k G J R]), ([N G L M,P G I K,P I L M,N Q S T,N L O R,N M Q R],[k A A A,k A A G,k A A M,k A S E,k D M K,k A A F,k D Q B,k A S F,k A T S,k B O Q,k D M G,k D M S,k A E D,k I J L,k I K F,k E I I,k I F I]),
  ([N E F I,P I L O,N K Q R,P F G O,N F I L,N A D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k A L E,k B M G,k B R S,k D D K,k D Q L,k B A L,k D K E,k A A F,k D Q E,k A D J,k A L D,k A D R,k F F S,k E G M,k B A K,k D T O,k B F T,k B L M,k G L E,k D D I,k J A A,k D L F,k J A G,k B D J,k B E M,k B G K,k E G T,k E J J,k E S Q,k F A K,k B E L,k E S S,k D K L,k I D L,k E G R,k B B M,k E A I,k J A I,k G O Q,k G G G,k G L F,k B K I,k B L J,k F L D,k E S L,k I T T,k A L R,k D F I]), ([P K Q S,P G L M,P G O Q,P F G O,N A E F,N A D F,P E F I,P J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B E M,k D K E,k E J J,k E T F,k B E L,k F L E,k G L F,k B K L,k B L J,k B M E,k A B I,k F Q M,k G J A,k E O T,k E D F,k B S K]),
  ([N F J K,P D E J,N I J Q,P D F I,N K Q S,P I L O,P I L M,N A D J,P G O Q,P F G O,N B F G,N A E F,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k I T J,k A D D,k G M G,k D K E,k A A F,k D I L,k D I M,k G L E,k G L F,k E A O,k D T O,k A G D,k B K L,k B M E,k B F S,k B T K,k F G A,k E L I,k G J A,k B L D,k E Q M,k G G F,k I D I,k I D J,k E O R,k E A D,k E A I,k D I R,k I I K,k D L B,k D T R,k E S T,k I I S,k B T G,k E Q Q,k I E I]), ([P D E J,N B F G,P D F I,N K Q S,N A D J,N I J Q,P I L O,P I L M,P G L M,P J K Q,P G O Q,P F G O,N A E F],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k A D D,k G M G,k J A L,k A A F,k A I M,k B E B,k D Q B,k E A O,k A M O,k A L I,k A R F,k E M B,k G J D,k D T O,k A L G,k E T M,k B L A,k B F S,k E R A,k I D I,k I D J,k F B R,k E O R,k G G O,k G G Q,k E A D,k E A I,k D L T,k B K L,k I I K,k F G A,k D L B,k D T R,k E S T,k I I S,k B T G,k E Q Q,k I E I]),
  ([N D E J,N M Q S,P J K Q,P G L M,N G I L,N A D F],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k I T J,k D G Q,k D K E,k D Q E,k A I J,k A M O,k F L A,k F Q M,k B Q A,k B K R,k B L J,k F B R,k F D D,k F D E,k G G Q,k G L F,k D A I,k E A B,k E A D,k F T J,k F F M,k G K S,k E E I]), ([P G L M,P I L O,P D F I,N A D J,P J K Q,P I L M,P G O Q,P F G O,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I M M,k D G Q,k D K E,k A A F,k D Q B,k D Q F,k A D J,k A J J,k F G E,k D T O,k J A K,k E T S,k B G B,k G L J,k J A O,k J A M,k F L E,k E A T,k B J L,k E L I,k E M B,k B M E,k G L F]),
  ([N O R S,N F J K,N A D J,P F G O,P E F I,P F G L,P I L M,P D E J,P I L O,N K Q R,P K R S],[k A A A,k A A B,k A A L,k A A M,k I T J,k I M M,k A D D,k B A L,k D F L,k D G Q,k D O Q,k D T M,k E A I,k B A K,k G R B,k I D J,k I D L,k E J L,k E Q B,k E Q M,k F L B,k G F T,k G G I,k G J B,k B K F,k B L I,k G Q K,k F F T,k E O K,k B S E]), ([P O R S,N G L O,P M O R,P I L O,P I L M,P L M Q,P E F I,P F G O,P J K Q,P D E J],[k A A A,k A A B,k A A L,k A A M,k A Q A,k D G Q,k D Q B,k I I K,k E F A,k E O T,k F A K,k A D D,k G F T,k B L A,k E L R,k I F A,k I F B,k I K F,k D M S]),
  ([P I L O,P F G O,N A D J,P G O Q,N F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k I T Q,k D K E,k A A F,k D Q B,k D Q E,k A D J,k A J J,k D Q L,k J A J,k F G F,k B D A,k D T O,k B F T,k B L M,k E T S,k J A Q,k G L J,k A T S,k B O A,k D A J,k D M G,k D M J,k D M K,k A G M,k I J A,k F L A,k J A S,k D M R,k J A R,k I D D,k E T I]), ([P F J K,P D E J,P F G O,P L O T,P L O R,P J K Q,P B F J],[k A A A,k A A B,k A A I,k A A Q,k I T J,k E K T,k F O L,k D O S,k F L G,k E M B,k I I J,k I I Q,k I I T,k B J L,k B Q A,k D O Q,k E B O,k G K K,k G F Q]),
  ([P J K R,N I L O,N A D J,N F I L,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k I T J,k B T D,k D I E,k D G Q,k D O S,k A A F,k F K T,k I I T,k D I A,k E J L,k E Q B,k G F T,k G G I,k I Q G]), ([P F G O,N F I L,N A D J,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k I T J,k I T Q,k J A T,k D A R,k D G Q,k D O S,k A A F,k D Q L,k A Q M,k B T D,k D I D,k D I E,k D I A,k A Q K,k A G F,k F K T,k A O T,k J B A,k J B B,k G R B,k D O Q,k I I J,k E J J,k E O T,k G F T,k G G I,k I Q G]),
  ([P J K Q,P O R S,N F J K,N A D F,N E I L,P I O R,P B E G,P K O R,N G I O,P D F G,N I K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k I T J,k D K E,k A A F,k A J S,k G L E,k E A O,k E R K,k E R M,k I T S,k F A I,k I E J,k B D L,k I F F,k B B M,k B I E,k D T R,k E A D,k I T T,k I E R,k I I S,k J A D,k E J T,k F L D]), ([P O R S,P B E G,N F J K,N E F I,P I L O,N A D F,N E I L,P I O R,N G I O,P D F G,P G O R,P D F I,P F G K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A L B,k E S L,k I E D,k B A L,k D K E,k A A F,k D I M,k G L E,k A O O,k B A K,k E R M,k D T O,k I B J,k D D I,k I F B,k B G I,k D E D,k E S I,k E S S,k A T O,k J B E,k G O B,k I D A,k E A F,k D D Q,k D E L,k G M T,k F L D,k D L F,k E J M,k I J M])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N E F G,N F J K,N F I L,N A D J,N F G O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A A Q,k I T J,k A L A,k B M F,k B R R,k D D D,k B A L,k D G Q,k D K E,k A O E,k A O F,k G L D,k A D J,k E A O,k A K T,k F F S,k B A K,k F G E,k F G F,k B L L,k B L M,k B K J,k A R T,k A L E,k D D L,k D D M,k D D S,k E R K,k E R M,k B M T,k A L D,k I F D,k J B F,k E A I,k B I K,k I D J,k I B T,k A J S,k F A I,k E J R,k I D L,k F L D,k J A D]), ([P J K Q,P L O R,P E F I,N F I L,N A D J,N F G O,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k I T J,k I M M,k B A L,k D G Q,k D K E,k E A T,k A D J,k E A O,k B A K,k F L E,k B L L,k F A I,k B K M,k F Q M,k F G A,k B T B,k B T D,k I D J,k I D L,k E Q M,k G J B]),
  ([P B D J,P A B D,N A D J],[k A B E,k A B D]), ([N J K Q,P E J K,P D E J,P G O R,N G J K,N G I M,P E F I,N L Q R,N B F I,P I L O],[k A A A,k A A G,k A A J,k A A M,k I T J,k A I O,k D M A,k I B T,k A A F,k D L S,k E A J,k B I K,k E A F,k D T O,k E R F,k E A I,k I D A,k I B F,k B T F,k E Q E,k G J J,k I J M,k D L F]),
  ([N F J K,N F I L,N A D J,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k I T J,k J B D,k B A L,k D G Q,k D K E,k G L D,k A A F,k D I L,k D I M,k G L E,k A D J,k E A O,k A O E,k J B G,k B A K,k F G F,k D T O,k B L L,k A K M,k E L I,k F B D,k F B F,k A R T,k B O F,k B F S,k F Q M,k B J L,k B Q E,k B M T,k J B J,k A O I,k F L E,k B K M,k I S S,k F G A,k I F D,k A G G,k B T D,k B T I,k B T K,k G G F,k E O R,k J B K,k D I R,k A M A,k E O T,k J B I,k E A I,k I E J,k I I K,k E Q Q,k D T R,k I I S]), ([P J K Q,N F I L,N A D J,N F G O,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k I T J,k D G Q,k D K E,k A O E,k A A F,k D Q B,k A D J,k E T F,k E G M,k E M B,k G J D,k A Q F,k B L L,k B M G,k B J L,k A R E,k E R K,k F Q M,k E A T,k J B I,k D Q I,k F L E,k E A I,k B K M,k I I K,k F G A,k D T R,k B T I,k I I S,k I E J,k E Q Q]),
  ([N L O R,N F G O,N A D J,P F J K,N F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k D I D,k J B M,k D G Q,k D K E,k A O F,k A A F,k B I L,k D Q B,k A D J,k A L I,k E A I,k I B T,k A M O,k F G F,k B I B,k D T O,k B L L,k A L G,k D J Q,k B O F,k E A D,k I D A,k F Q M,k A O S,k I B B,k A S L,k B D S,k B O D,k E S D,k E S K,k A T A,k B A I,k I E D,k F A Q,k E G Q,k E M E,k E S F,k F R S,k B M G,k B J L,k J B K,k E B B,k F G A,k F L E,k B K L]), ([N F I L,N A D J,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k J B D,k J B L,k D G Q,k D K E,k J B M,k J B O,k B I M,k I B T,k B T D,k D D L,k F G A,k F G E,k B K M,k B M F,k F L E,k E L I,k J B J,k B J L]),
  ([N F G O,N D K M,P F I L,N D K L,N A D F],[k A A G,k B L L,k A A F,k A J D,k F R A,k F S A,k D K M]), ([N I L M,N F J R,P L O R,N J K S,N A D J,P B D J,N D K Q,P D G L,N M Q R],[k A A A,k A A B,k A A G,k A A I,k I T J,k J B J,k D S D,k B A L,k D O R,k A A F,k B J M,k G B S,k G D E,k D K M,k D Q S,k D F A,k F Q T,k E J O,k B M D,k F I E,k I G I,k B M L,k D T F,k G S K]),
  ([P B D J,P L O R,N A D J,P G O Q,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k A B D,k J B J,k J B Q,k B O T,k D K F,k D Q L,k D Q M,k D O S,k A A F,k B I M,k A F J,k D Q B,k A D J,k A J J,k E A O,k A A S,k B J L,k B J M,k A M R,k A D K,k F F R,k D T O,k I B T,k E K B,k B G L,k E K F,k F A B,k E L I,k A D F,k E K D,k B M A,k E J L,k G Q G,k B K F,k F R K,k J B R,k B B D,k B L T,k G B F,k G M S,k G O G,k D R M,k B J T,k E K Q,k E K R,k I G M,k J B S,k E I S,k G B T,k G L I,k D M K,k D E J,k F R O,k F F G,k B M M]), ([N D K M,P J M Q,P L O R,P D J M,P D E F,P A B D,P K Q R,N B D F,P B G L,P G L M,P F I L,P I L M],[k A A A,k A A G,k A A J,k A A M,k A A Q,k I T J,k F M K,k F S A,k A A F,k G L G,k E M I,k E B J,k B R D,k D T O,k E M B,k E M D,k E M E,k G D D,k I B S,k I D B,k D Q R,k G L S,k E A D,k E B L,k G F M,k G F O,k I J Q,k G R G,k D L L]),
  ([N M Q R,P F G O,P M R S,P D E J,P B G L,P M O R,P L O R,P A B D,P K Q R,P F I L,P I L M,N B D J],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A Q,k I T J,k B G A,k A I M,k B A O,k D Q B,k G L G,k A F E,k E A M,k E R D,k D R E,k E T E,k E R F,k G G R,k I B S,k G J L,k A K M,k B Q B,k D M K,k F M I,k J D A,k F A Q,k I O Q,k D O Q,k F M Q,k G R F,k E Q L]), ([P F G O,P M R S,P G O Q,P D E J,P B G L,P M O R,P L O R,P A B D,P K Q R,P F I L,P I L M,N B D J],[k A A A,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J D B,k B I Q,k A I M,k D Q B,k D Q D,k G L G,k E A O,k E R A,k F A R,k G G R,k B Q B,k E M E,k F R K,k I G M,k G O G]),
  ([P I L M,P L O R,P G O Q,N A D J,P K Q R,N B D J,P K R S,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J B Q,k B B Q,k D K E,k B I M,k D Q B,k A D J,k A J J,k E A O,k A M R,k G L G,k D S Q,k F A B,k E T I,k E T S,k G Q G,k I D B,k G L J,k B I D,k E A D,k B O K,k D A A,k F F J,k F G B,k F L A,k B K T,k A I M,k J D D,k E R A,k A O E,k G G R,k B L Q,k B R T,k F S A,k F L K,k E B I]), ([N F G O,P G I L,P L O R,N A D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A Q,k B L L,k D K E,k D O S,k G L D,k B I M,k F R A,k F Q M,k E F T,k A I M,k F G O,k E Q S,k B M F,k G G B])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D K M,N F J R,N F K Q,P F G L,N A F G,N I L M,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I T J,k B A L,k A A F,k B Q A,k D Q B,k D Q D,k E A O,k D K M,k D Q S,k D R S,k D R T,k A I J,k F A R,k G L D,k E G A,k F A Q,k D S D,k I O Q,k F G O,k D T F,k E Q F,k G Q F,k G S K,k A G A,k F L S,k D A J,k A F T,k B K S,k A B M,k F I J,k F G M,k E M T,k A G I,k B T K]), ([N B E J,P L M Q,P K Q R,N D K L,P B G L,N A D E,N F J R,P L O R,N J K S,P G I L,N E J L],[k A A G,k A A J,k I T J,k A G A,k B S L,k F L S,k A A F,k E A O,k I G I,k B S M,k D T F,k G S K,k B K S,k F I A,k F I G,k G B B,k E G D]),
  ([N D J L,N G I O,N A D J,P B G L,P G I L,N B D J],[k F I D,k F L Q,k B K S]), ([P D K Q,N E F G,P B E J,P F J K,P K Q R,P Q R T,P A B D],[k A A Q,k E G E,k E K G,k A L I,k F L K,k A L G,k B K F,k F G L]),
  ([N E F G,P A B D,N A D J,N B D J,P K Q R,P L O R,N I L M,P G O Q,P J R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k I T J,k J B Q,k B A L,k D K E,k D O R,k A A F,k B Q A,k A D J,k A J J,k E A O,k A M R,k F G F,k D K M,k D Q S,k A I J,k E M M,k F G D,k F A B,k G L D,k J D F,k E M G,k G Q A,k J D G,k E M E,k G O D,k A K B,k F R K,k F R R,k I G J,k G O G,k D S L,k I G M,k D S D,k G Q F,k D A J,k J D I,k J D K,k G D A,k B M D,k J D J,k I G I,k G S K,k D T F]), ([P E F G,N I L M,N F K Q,P F G L,N A D J,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k B A L,k D G Q,k D O R,k D O S,k A A F,k B I M,k D Q D,k A D J,k E A O,k B A K,k A M O,k D K M,k D Q S,k A S A,k G G B,k G L D,k F B T,k A M F,k E Q S,k F D R,k G K M,k F E B,k A I M,k F L G,k F L I,k D T F,k D S D,k F B Q,k E T K,k F D D,k B K S,k A G J,k D A J,k B T K,k A G R,k F I B,k F F M,k F T L,k E E G]),
  ([P L O R,N J K Q,P G O Q,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k A A Q,k I T J,k J B Q,k J B T,k D K F,k D Q L,k D Q M,k D O R,k D O S,k A A F,k B I M,k A J J,k E A O,k A M R,k A F E,k F G F,k I B T,k E T R,k B G L,k F A B,k A O L,k J D E,k D K M,k J D M,k A R S,k B Q A,k F E I,k B B A,k D R M,k E M M,k J D L,k J D G,k B J T,k A K B,k F R A]), ([P G I L,N D K M,N A D J,P G O Q,P K Q R,P F J K,N L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k B A L,k D O R,k A A F,k B G F,k D Q B,k A J J,k E A I,k E A O,k D R B,k A K B,k D T O,k F A A,k E T S,k G M E,k G L J,k B D G,k D S G,k D S J,k D R T,k B D F,k F E A,k I J L,k A M F,k E T J,k G G B,k I G L,k B Q A,k F R K,k G L S,k B O M,k F I F,k F I I,k G D B,k E G D]),
  ([N D K Q,P G I M,P G O Q,N A D J,N G O R,N G I L,P E G M,P B G M,P J M O],[k A A G,k A A I,k A A J,k A A F,k D T O,k G D D,k F I R,k F I T,k B K R,k B M K,k F M G,k F R F,k J B J,k B J M]), ([P D E F,N G I L,N D K M,P K Q R,P G O Q,N A D J,N I M O,P O R S,P I L O,P F J K],[k A A A,k A A G,k A A J,k A A Q,k I T J,k J B Q,k D S Q,k A L I,k E M E,k F R K,k E A O,k A Q L,k G L M,k E M Q,k D Q R,k G M A,k A O E,k A O A,k E M S,k I G L,k G Q I,k G T T,k D L B,k D A L,k D F D,k J D R,k E G D,k E K F,k F J B,k F M J,k B K R]),
  ([N D K M,N J K Q,N A D J,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k J B Q,k J D O,k D K F,k D Q L,k D O R,k A A F,k B A O,k D Q B,k A D J,k A J J,k E A O,k A M R,k E A I,k B G F,k A K B,k D T O,k F A B,k J B R,k I D A,k G M S,k J D Q,k D K M,k D K Q,k A Q J,k G Q J,k J D S,k A O A,k D M Q,k B Q A,k B Q B,k G Q I,k F D J,k G I I,k G G J,k G G R,k E R E,k F E A,k A I M,k D A L,k D L B,k D R D,k F L A,k J D R,k B K R,k E G D,k F J B]), ([N B G I,P D E Q,P Q S T,P K Q R,N A E F,P F I L,N M O R],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k I T J,k A M R,k A A F,k D Q B,k A J J,k B J J,k E A O,k D J K,k D R T,k D T O,k F A D,k A O Q,k E T S,k G Q I,k A O M,k G L J,k D A L,k B K R,k D A B,k A G T,k F J E,k G S G,k G J O,k E R F,k G K T,k F G G,k E E I]),
  ([N J K Q,N A D J,P G O Q],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J B Q,k J D O,k J D T,k D K F,k D Q L,k A A F,k B A O,k D Q B,k D Q D,k A J J,k E A O,k A M R,k E A I,k D T O,k F A B,k F A R,k F A Q,k E G A,k E T S,k F A O,k F T R,k I D A,k I O D,k D R D,k D R T,k D L B,k F G O,k G L J,k D K Q,k G Q J,k E A G,k J E A,k F L A,k E Q I,k F M O,k G G K,k I O Q]), ([N G I L,P J K Q,N A D F,P F I L],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k A A F,k D Q B,k D Q E,k D Q F,k E A O,k D K M,k D T O,k F A I,k G L G,k B F T,k E M B,k E T F,k B Q B,k B G B,k F D K,k G G R,k D M K,k E R A,k J A O,k A I M]),
  ([N A D J,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J B Q,k J E B,k B A L,k D G Q,k D K E,k D O S,k A A F,k D Q B,k D Q E,k A D J,k A J J,k E A O,k A M O,k D Q S,k D T O,k J E D,k F A I,k E T S,k G L D,k B F T,k G L J,k E M B,k E T F,k F T J,k B D A,k D R T,k D S D,k B Q A,k I I K,k F B R,k G G A,k G G B,k D S I,k D T F,k D A I,k E Q F,k G K M,k F B Q,k F L A,k E E G,k B K S,k F F M]), ([P J K Q,P G I L,P A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k B A L,k D Q A,k G L D,k A A F,k A D M,k E F A,k D Q B,k B A K,k E M B,k F T J,k D Q S,k D T O,k A S A,k B Q A,k E G A,k F B I,k F B L,k G G A,k G G B,k D R Q,k D S O,k F R R,k G K R,k A D E,k E E I])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N D E F,N D K Q,N F J L,N G L O,N D F G,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k I T J,k D A T,k D O R,k D O S,k D O T,k G L D,k A A F,k B Q A,k D M Q,k D Q B,k D Q D,k E A O,k A K D,k F B J,k G G B,k D R T,k A I T,k A M F,k A M G,k E I B,k E Q S,k F L L,k F E A,k F E B,k A J B,k F G R,k F L G,k D T F,k D S D,k A G J,k F B Q,k F D D,k B T K,k B K S,k D A J,k F T L,k F I B]), ([N A D F,P G O R,P L M Q,N L M R,N D K Q,P A B G,P B G L,N D K M,P F I L],[k A A A,k A A B,k F I B,k D O R,k G B Q,k A K B,k G S B,k J B R]),
  ([N A B D,N B K Q,P L M Q,N L M R,P E O R,P A B G,P B G L],[k A A I,k F G S,k B J R,k F O R,k G E D]), ([N O R S,N B G I,N D K M,P G I L,P K Q R,P A G K,N D K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k B A L,k D O R,k A M T,k G L D,k A A F,k D Q D,k A J J,k D G K,k D O Q,k D T F,k E A I,k E A O,k A K B,k A M S,k A L I,k E T E,k D Q S,k D T O,k G B O,k B A J,k B D R,k B I M,k B G M,k F A B,k F R A,k F S B,k I D A,k G L J,k J D O,k B G L,k G Q D,k G Q G,k D A D,k B K S,k J E G,k A B R,k E E A,k E M E,k E M R,k F R K,k G A G,k E D R,k I E E,k G S M,k D A F,k D T A,k G O E,k I G G,k I G M,k D S D,k E F G,k G O R,k D A J,k D F A,k F I A,k J E I,k J E J,k G B B,k E A R,k G K F,k B Q T,k B L G,k G S B,k F Q R,k E E Q,k B S B,k F L M]),
  ([N B G I,P G I L,N D K M,P K Q R,P A G K,N D K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E K,k B A L,k D O R,k A M T,k G L D,k A A F,k B G F,k D Q D,k A J J,k E A O,k A K B,k D Q S,k F A A,k G B O,k F A B,k F R A,k F S B,k G M E,k G L J,k D S G,k D R T,k G Q G,k J E G,k E M E,k F R K,k I E D,k I G L,k D A E,k G L S]), ([N B D F,P G O R,P D E F,P L M Q,N D K Q,P G I L,P B G I,N D F G],[k A A A,k A A B,k A A G,k A A J,k A A Q,k I T J,k F L O,k B Q T,k B A L,k G L D,k A A F,k E A O,k G B Q,k E M E,k D Q S,k D E B,k B E R,k G A I,k I G J,k G S D]),
  ([N M R S,P L M Q,P G I L,P D E F,N D K L,N D K Q,P B G I,N G M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k A A Q,k I T J,k B A L,k D O R,k F R A,k G L D,k A A F,k D O F,k G A G,k D O K,k D T A,k E A O,k E M B,k D Q S,k B A G,k F E R,k I D A,k G D A,k J E M,k B D M,k E A R,k G O O,k B J M,k D E L,k F Q R]), ([N O R S,N A B D,P L M Q,P F J K,P E G L,P K Q R,N E F G,N E G I,N F J R,N L M R],[k A A G,k A A I,k A A J,k A A Q,k I T J,k B J R,k D G K,k D T F,k E A O,k G E D,k G S K,k B M L,k A D O,k F G T,k F G K,k F O R,k E D R]),
  ([N A B D,P L M Q,N J K S,N F J M,P K Q R,N E F G,N F J R,N L M R,N J K T,N D J L,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k I T J,k A M T,k F E J,k G L D,k A A F,k B J M,k A J J,k E A O,k D R T,k F Q R,k F A B,k G Q F,k D F A,k J E Q,k I E D,k I G L,k D E O,k G L S]), ([P L M Q,N D K Q,P D E F,P G I L,P B G I,N F J M,P K Q R,N D K L],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k I T J,k E L A,k B A L,k D O R,k A M T,k E L J,k F R A,k G L D,k A A F,k G A G,k E A O,k A M S,k E M D,k E M E,k E M F,k B G T,k D Q S,k D R T,k F E R,k F Q S,k B B D,k G O S,k B E R,k G D A,k I G F,k D J G,k D R M,k A T R,k F L Q,k E M M,k J E O,k I G G,k J E R,k E A R,k E B E,k F L O,k J E M,k G B Q,k D O Q,k D E B,k G M B,k G S A,k I E D,k I G L,k G A I,k D L R,k D D S,k D L M,k F S L,k I K F,k B R E,k I G R,k G T L]),
  ([P G I L,P G O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E E,k B A L,k D G Q,k D O R,k A M T,k G L D,k A A F,k D Q B,k D Q D,k A J J,k E A O,k A D I,k A D M,k J E F,k A M O,k A M S,k D Q S,k D T O,k A E B,k A D L,k D Q L,k A D T,k E G A,k E T S,k I D A,k E G D,k E I F,k A E F,k A K B,k F S B,k G L J,k J E L,k F R A,k B B R,k D S G,k G Q G,k J E G,k E E A,k E M E,k F Q S,k F R K,k I E E,k J E S,k D D T,k D S D,k A O G,k E I K,k I G M,k A Q D,k F J M,k G O E,k G O G,k G A K,k D E R,k A K T,k F Q R,k B L G]), ([P O R S,N D F G,N L M Q,P B D J,N J K T,P K Q R,N G I M,P F J K,N J K S,N E F G,P G O Q,N F J M,N E G O,P D E L,N G I R,N G I O],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A Q,k I T J,k J E T,k A L Q,k I E D,k A A F,k A E S,k E J I,k E A O,k D K O,k B Q J,k A T A,k D T O,k I O Q,k B M O,k D B A,k I D A,k F R Q,k A D O,k G O G,k D L B,k F G K,k I G M,k I G L,k E D R,k D L F,k F O Q,k I D T,k F S J,k I J Q,k D G D,k D F O,k I B T]),
  ([P F G O,P D I M,P E G I,N A B D,P K Q R,N G L O,P F J K,P A E I,N L M Q,P G O R,P G O Q],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J E E,k J E T,k A A F,k B J L,k B J M,k D Q B,k E A O,k A D M,k D K O,k D T O,k E M D,k E M E,k E G D,k E G A,k I D B,k I E E,k F R K,k F R M,k E A D,k G Q R,k G O G,k G R F,k G A F,k I G M,k E F L,k A D Q,k D L F,k D M K,k F G K,k F R G,k E D R,k B M M,k F O M,k F F D]), ([N D F G,P E G I,N A B D,P F J K,P K Q R,N L M Q,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k B J T,k J E E,k J E T,k D K E,k A A F,k B J L,k B J M,k B J O,k B J Q,k B J R,k B G F,k D Q B,k E A O,k A F E,k E I T,k E J A,k E J B,k F L J,k A D M,k D K O,k D T O,k E L I,k B G G,k I E E,k E K F,k I D B,k E G A,k A K G,k G A L,k G A M,k E A D,k F R K,k F R M,k F R Q,k F S Q,k A T D,k I E A,k A T B,k J F A,k D F G,k D G K,k E A I,k G D J,k I A I,k I D D,k D A T,k B M Q,k J F B,k A J E,k A O E,k B L L,k A J G,k F G I,k B K B,k E D Q,k E D R,k F M T,k F O M,k G D G,k D L F,k I D S,k I G M,k D O E,k G O F,k B A D]),
  ([P E G I,N A B D,P F J K,P G O Q,P K Q R,N L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J E E,k J E T,k J F D,k D K E,k A A F,k B J L,k B J M,k B J R,k D Q B,k E A O,k A D M,k D K O,k A J D,k E E K,k D T O,k E L I,k E M D,k E M E,k E G D,k A A T,k E G A,k I D B,k I E E,k G A L,k G B F,k F R M,k F S A,k E A D,k A T D,k B K M,k B M F,k D D D,k I E A,k F G K,k A T A,k A S Q,k E D Q,k I E D,k D G K,k E A I,k I A I,k I D D,k D B T,k D D L,k F O E,k F F B,k B A A,k F M T,k D O E,k G D G,k I D S]), ([N A B D,P K Q R,P G O Q,P F J K,N L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E E,k J E T,k J F E,k D K E,k A A F,k B J L,k B J Q,k D Q B,k E T E,k E A O,k A D M,k A K L,k B M K,k D E J,k D E K,k D T O,k E L I,k E M D,k E M E,k E G D,k E G A,k I D A,k A D O,k I D D,k I D S,k G A G,k F R K,k D D Q,k F G K,k E A I,k D G G,k A O A,k E D R,k I E D,k G O T,k D E O,k G L S,k I G L,k D F D,k G E E,k F I L,k F O S])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E G I,N G O R,N J K S,P G O Q,P F J K,N F K Q,N B D F,N D K Q,N I M O],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A Q,k I T J,k J E E,k J E T,k D E L,k A K L,k D S Q,k D Q B,k D O Q,k E A O,k A L O,k B S A,k D E K,k G Q B,k A K M,k B Q B,k G D F,k I E D,k A L M,k I D S,k A F K,k D D D,k G A G,k F R K,k F R S,k D E O,k D F B,k E B S,k G O G,k B Q S,k G L S,k B K K,k I G M,k G R M,k I G L,k D F R,k E F O,k G S F,k F M B,k G A D]), ([N D E M,P B G M,N A D E,N G I L,P G I M],[k A A I,k F I O,k F L T,k B K R]),
  ([P G I O,P D E F,N D K Q,P E G I,N B D F,P G I M,N D K M,N G I L,N E F I,N J K S,N A D E,N G M O,P J M Q,N J K T,P O R S,N O Q S,N F K Q],[k A A A,k A A G,k A A O,k I T J,k F R M,k A S G,k D O G,k G Q D,k G B L,k B L F,k D T E,k G L S,k I I D,k G D D,k I G L,k D A L,k J F I,k G B D,k G K G,k G K I,k D L R,k D O E,k I D S,k D A B,k D D O,k F M D,k F R I,k G B R,k B R E,k D E F,k G T Q,k G A J]), ([N M O R,P J M Q,N J K T,N O Q S,P I R S,P F I R,N J K Q,N D K Q,P D E F,N G I L,N F M O,N L M R],[k A A A,k D E F,k B I D,k G A J,k D K Q,k G T Q,k I B T,k I I D,k E A G]),
  ([P D E F,P G I M,P O R S,N J K S,N J K Q,N D K Q,N L M R,N B D F,N L M Q,P E G I,N F K Q,P G O Q,P F G O,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k I T J,k J E T,k D Q R,k I E D,k B A L,k A O D,k A A F,k D Q D,k A L I,k E E A,k E M F,k G A G,k E A O,k D Q T,k A O B,k D T O,k A K F,k E M S,k E M G,k G O T,k F R J,k F R K,k G T S,k G T T,k G O D,k D D S,k G O G,k I G J,k J F J,k D K S,k A S T,k D A E,k D L K,k D L M,k I D R,k D L R,k F M D,k G B J,k G B R,k B R B,k B R E,k J F K,k I G L,k G M A,k D K Q,k I J Q,k I K D,k I I D]), ([P G I M,P F G O,P F J K,P O R S,P G O Q,N D K Q,N J K S,N J K Q,N L M R,N B D F,N L M Q,P E G I,N F K Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k J E T,k J F L,k D K F,k A O D,k A A F,k B A O,k D Q B,k D Q D,k B Q A,k D T O,k A K F,k F B B,k G G O,k G J I,k F D F,k D R I,k A J A,k E I D,k E R A,k F E A,k A J B,k G B M,k F L T,k F G R,k F L G,k D A L,k D R D,k B K R,k A R I,k F I Q,k A G K,k F T M,k B T Q]),
  ([P F G O,P O R S,N J K S,P G O Q,P F J K,P K Q R,N L M Q,P E G I],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E E,k J E T,k J F F,k D K I,k D Q R,k A A F,k D Q B,k A J J,k E T E,k E A O,k A D M,k D K O,k E A R,k B G S,k D T O,k F A B,k E G D,k E F E,k E G A,k I D A,k G B F,k I D B,k B Q S,k J F M,k D A D,k D L B,k F L A,k I G L,k A I M,k E R F,k G J I,k B Q A,k F R K,k G L T,k G O G,k D M Q,k I G M,k I B T,k D L F,k D K Q,k I D T,k I J Q]), ([N G O R,N J K S,N L M Q,P G O Q,P F J K,P K Q R],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k J E E,k J E T,k J F F,k D K I,k A A F,k D Q B,k A J J,k E T E,k D O Q,k E A O,k A D M,k D K O,k E A R,k D T O,k I E D,k F A B,k E G D,k E G A,k I D A,k J F G,k J F O,k A O E,k A O F,k B Q T,k B S T,k D D D,k D I J,k D B J,k E E K,k F R S,k F K R,k F L E,k E L I,k E A S,k D L B,k F R Q,k G A Q,k B Q E,k B R J,k E I J,k I G L,k G K A,k F J G,k B L R,k F T F,k F S M,k I G M,k D J Q,k D L F,k I B T,k I D T,k D F O,k I J Q]),
  ([N M Q R,P E I M,N G L O,N D K Q,N D K M,P D F G,N G I M,N L M Q],[k A A G,k A A I,k D L F,k D M K,k G A O,k F R T,k F K R,k B S Q]), ([N D E F,N I L O,P A B D,P D E J,N J K S,N G L O,N D K Q,N G I M,N L M Q,N B D F,N I M R,P F O R,P G O Q,N E K Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k I T J,k J E T,k D K I,k B Q A,k B Q B,k B Q F,k A R M,k D Q D,k E A O,k D K O,k E G J,k G J I,k G J T,k A K F,k A M J,k B Q T,k G G R,k J F R,k B T D,k E I K,k I G M,k G I R,k A I R,k F J K,k A I Q,k F J G,k F L E,k B K M,k A B I,k F F E,k F J I,k F R Q,k B S F]),
  ([P M Q R,P F G Q,P F J K,P A B D,P F G L,N E F O,N E F G,P G O Q,N F J M,N J K S],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I T J,k J E T,k D G T,k A A F,k B Q A,k D Q D,k E A R,k E A O,k D K M,k E M B,k E I K,k F A R,k I G M,k G O F,k G O G,k B A B,k A O E,k B Q T,k B R R,k I B T,k B R D,k F T D,k F S A,k F J G,k D D L,k F L B]), ([N G I M,N J K S,N L M Q,P G O Q,P F J K,P K Q R],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E E,k J E T,k J F F,k J F Q,k D K I,k D Q R,k A A F,k D Q B,k E T E,k E A O,k A D M,k D K O,k E A R,k B G S,k D T O,k I E E,k E G D,k E F E,k E G A,k I D A,k I D B,k D A D,k D E L,k E A D,k F L A,k I E A,k A I M,k A S R,k E R F,k A T A,k A T B,k I E D,k D K D,k E A I,k A R M,k I A I,k I D D,k J F S,k E E A,k E L I,k F R K,k G A G,k G A K,k D B T,k D D E,k J F T,k D L F,k D M K,k E A A,k I D T,k F R T,k E A B,k B Q T,k G Q L,k G R F,k G R O,k G S I,k E M A,k G B I,k E F L,k B F K,k G A J,k F K S,k B F L,k B S D,k I S F,k F R G,k B K T,k B L G,k F M E,k F M I,k G J Q,k E B G,k G F K]),
  ([P D E F,P F M Q,P A B D,P K S T,N D K M,P G I M,N B D F,N G I L,N J K R,N D K Q,P G O R,P E F K],[k A A A,k A A G,k A A J,k A A M,k A A Q,k I T J,k A S G,k G A J,k E M S,k F R S,k B A J,k G L E,k F R K,k I D B,k B Q T,k J E E,k E E A,k E A D,k G R F,k G T T,k E F L,k E A I,k I D D,k D A A,k D E J,k F M D,k F M J,k F R F,k E B L,k B L G,k G F L,k G J Q]), ([P E F G,P G O R,N J K R,N G I L,P F G O,P G I M],[k A A A,k A A G,k A A I,k A A M,k I T J,k F D J,k G G O,k B A O,k D Q B,k E A I,k E A L,k B A M,k I D D,k E R B,k A S B,k D A A,k F L I]),
  ([N J K S,P K Q R,P G O Q,N L M Q,P F J K],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E E,k J E T,k J F F,k J F Q,k J G A,k D Q R,k A A F,k D Q B,k A L I,k E A O,k A D M,k E A R,k B G S,k D T O,k E G D,k E F E,k E G A,k F R S,k B Q S,k B Q T,k B R A,k G S J,k J G D,k B Q A,k F R K,k G A K,k J G B,k J F T,k G S I]), ([P F G O,N Q S T,P K Q R,P G O Q,P E F G],[k A A A,k A A B,k A A I,k A A J,k A A L,k I T J,k J E E,k J E T,k F D I,k G J I,k D K E,k E A O,k E E T,k E A G,k E R F,k I B T,k A I M,k D A A,k F L A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P K Q R,P F J K,P G O Q,N L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E E,k J F F,k J G E,k D A R,k D G Q,k D K E,k D O T,k A A F,k D Q B,k E T E,k A L I,k E A O,k A D M,k E B B,k E E O,k E F F,k E M E,k A M O,k D T O,k B E O,k D Q O,k A L G,k E G D,k F L E,k B Q A,k B Q B,k E G A,k B G L,k B G R,k A K D,k F B S,k E F D,k J G F,k B K M,k B L L,k B S T,k J B R,k E D J,k F Q M,k F R S,k A G F,k B T D,k B T E,k J B K,k I D E]), ([P F J K,N L M Q,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J E E,k J E T,k J G G,k D A R,k D K E,k D Q A,k A A F,k D Q B,k D Q E,k D Q F,k D Q L,k B F R,k D T O,k B F T,k A J S,k E E M,k E F A,k E M B,k B I F,k D M K,k J E D,k B G B,k B J L,k B Q A,k E A D,k B L M,k E A B,k J A O,k E A T,k F B D,k E F R,k A I M,k F L E,k I E I,k E R A,k G G O,k G G Q,k B K L,k B S Q,k E D I,k I A I,k A G F,k E A I,k B T G,k I I K,k E S T,k D L B]),
  ([N K Q R,N F G O,N F J K,P A D J,N L M Q,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k I T J,k D J A,k D I K,k D K E,k D I O,k D I Q,k G L E,k A J S,k E F A,k B F R,k E L I,k F B D,k B F T,k B G B,k B I F,k B J L,k D M K,k E A B,k E A D,k E A T,k G L F,k E F R,k F L E,k I E I,k B S Q,k B S T,k A S R,k I A I,k A T A,k E A I,k I E J]), ([N O R S,N I Q R,N D K Q,N D K M,N M Q R,N G I M,N L M Q,N G I Q,P D F G,P E F O,N I M R],[k I T J,k D K D,k E A I,k G J T,k I A I,k J F R]),
  ([P Q S T,N M Q R,P E F L,N G I L,N L M Q,N D K Q,N J K Q,N G I M,N G I Q,P D F G,P E F O,P M R S,P A D J,N I J T],[k A A A,k A A G,k A A J,k A A L,k A A M,k D K O,k D T T,k D L F,k B A T,k D K F,k D Q O,k A J D,k A A F,k D Q D,k B D B,k I G A,k B B G,k F Q M,k B G R,k G B I,k D T O,k A K F,k G B G,k G A R,k E F F,k I D A,k I E A,k I E E,k D I G,k J G K,k I G L,k I J Q,k G I E,k D I D,k D J Q,k I B T]), ([N M Q R,N F G O,N A E F,P A B D,N L M Q,P E F L,N G I L,N D K Q,N J K Q,P D F G,P E F O,P M R S,P A D J,N I J T,N F J K],[k A A A,k A A G,k A A J,k A A L,k A A M,k D J M,k I O D,k D A S,k D K F,k A J D,k G B E,k A A F,k G L E,k G G F,k F Q M,k D T O,k D L F,k J G L,k I D A,k G B I,k E A B,k B T F,k I D T,k E B B,k E E E,k F L E,k B K L,k A B I,k F F E,k E D E,k E O Q,k A F R,k B S G]),
  ([N L O Q,N Q S T,P I O Q,P M Q R,P A D J],[k A A A,k A A J,k A A L,k A A M,k E A G,k E A F,k D Q D,k I E B,k I J M,k E F F]), ([P J K S,P B F I,P I L M,N I L O,N I M Q,P E F G,N G L O,N G M O,N F G O,P M Q R,P A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k D G Q,k D K E,k D O F,k A D M,k E F F,k D Q B,k D Q D,k D Q E,k D Q G,k E A O,k F K T,k E G J,k E L I,k E G A,k I J M,k B F T,k B G E,k F E B,k B J L,k B Q F,k D K A,k E E T,k G G O,k E B B,k G I M,k G I O,k D L J,k F L E,k E E E,k B K M,k A B I,k F F E,k E D B,k F R Q,k B S F]),
  ([N Q S T,N F G O,P G O Q,P E F G,N L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J E E,k J E T,k E A B,k J G I,k B A L,k D K E,k A O E,k A O F,k A A F,k D Q D,k D Q F,k E A O,k A D M,k D K O,k G L E,k J G J,k D Q T,k E G J,k E K L,k E L I,k F B G,k D I J,k D T O,k B G B,k B I R,k G L G,k E E T,k E G D,k A E O,k B J L,k B Q E,k B Q F,k B G L,k I D A,k B Q T,k E F D,k A S L,k E E K,k F Q M,k J G M,k A I M,k E I K,k I D G,k J G O,k E R F,k F J M,k I A F,k I B T,k B T D,k D I D,k J G Q,k I E A,k I E B,k I G M,k J F S,k D K B,k B L S,k D K D,k F T E,k I G I,k F J G,k B R M]), ([P B D J,N F Q R,N G I M,P E F O,N J M Q,N B D G,P D E M,P G O Q,P M S T,P A B D,N A K M],[k A A A,k A A L,k I T J,k F J G,k E B D,k A I Q,k F T F,k I F M,k G I R,k B R J,k A R L,k I B A,k D K D]),
  ([N F G O,P E F G,P G O Q,N L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J E E,k J E T,k J G I,k J G R,k D K E,k A A F,k D Q D,k E A O,k A D M,k D K O,k G L E,k J G J,k B J J,k E K L,k E L I,k F B B,k F B G,k D T O,k A R Q,k E E T,k E G D,k B G Q,k I J B,k A E O,k B J L,k B Q E,k B Q F,k D R I,k G M O,k I D A,k B G R,k E F D,k B Q T,k D B I,k E F F,k I D B,k F Q M,k E A S,k G T I,k E A D,k A I M,k G A S,k I E A,k J G L,k E R F,k B I T,k E I K,k I G M,k B J A,k B F B,k A M D,k B Q R,k J G S,k B R O,k F L E,k E F M,k A G E,k B S T,k I B I,k B T R,k E A I,k I A I,k I D D,k J F S]), ([P E F G,N L M Q,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J E E,k J E T,k J G I,k J G T,k D A R,k D K E,k A A F,k D Q B,k D Q E,k D Q F,k E A O,k D K O,k G L E,k E G K,k E K M,k E L L,k G M S,k G O K,k F B D,k D T O,k G L G,k A E O,k B J L,k B Q E,k A J S,k E E T,k E F A,k B R B,k E A T,k G G F,k E F O,k B F T,k B G B,k F L E,k I D I,k D M K,k E A B,k E A D,k G L F,k E F R,k A Q A,k B K L,k B Q S,k I E I,k A B I,k F Q M,k I A I,k E D D,k E E B,k E A I,k A F R,k I I K,k B S I,k D L B,k E O O,k E S T,k F F E,k B T G]),
  ([P F G O,N E F I,P M R S,P D F I,N L M Q,P O R S,P G O Q,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J E E,k J G I,k G A A,k D K E,k A A F,k D Q B,k D Q F,k G L E,k G M S,k E R K,k D T O,k E F A,k B G B,k I I K,k E A B,k D L B,k E F R,k E S T,k I E I,k D D R]), ([P Q S T,N K S T,P A D J,P J Q S],[k A A A,k A A L,k B G R,k E F R,k D Q O,k A J S]),
  ([N B D J,P I M Q,N L M Q,P M R S,P G O Q,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I T J,k J E E,k J E T,k J G I,k J I A,k B A L,k D G Q,k D K E,k A M R,k A A F,k D Q F,k A F E,k B R Q,k A R O,k F L E,k D T O,k B G D,k B Q S,k B R B,k F L B,k A T J,k E F D,k E R K,k D D L,k B S O,k I D D,k A O I,k E A I,k J I B,k A O E,k B S T,k D D S,k I B F,k I E J,k E F F,k J I D,k E A B,k B G B,k E T B,k E F A,k D D Q,k I D A]), ([P M Q S,P I M Q,P A E F,P G L O,N G J K,N F J K,P B D J,P A D J],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k I D T,k A A F,k D I Q,k E B B,k D T O,k B G B,k B J Q,k E F A,k G M T,k I A G,k I D A,k D G D,k D D Q,k F S E,k F F B,k E J F])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N J K Q,P O R S,N E F G,P Q S T,P G O Q,N F J K],[k A A A,k A A G,k A A L,k I T J,k J E B,k D J B,k D J D,k G M S,k I J D,k B G R,k D D D,k E F D,k E F F,k G Q T,k I E D,k A T A]), ([N J K S,P I M O,P A E F,N A B D,N F I M,P G L R,N G J K,P M R S],[k A A A,k A A G,k A A I,k A A J,k I T J,k I B E,k I E A,k A A F,k B J Q,k D G G,k D D R,k D T O,k G D I,k F F B,k E J E]),
  ([N M Q R,N L M Q,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k B I G,k D G B,k D M K,k D T K,k J E E,k J E T,k J G I,k J I A,k D G Q,k D K E,k A A F,k D Q B,k D Q D,k D Q F,k E A D,k I B R,k G L E,k G L F,k D T O,k B G D,k A R T,k D L F,k B M E,k D B T,k D D A,k B F S,k E F D,k D B Q,k J I E,k E E R,k A O I,k D I T,k I A K,k J I F,k E A I,k E A B,k J I G,k A J S,k E A T,k E F A,k E F R,k B J Q,k I I K,k D L B,k G L R,k F R B,k J I I,k E F F,k B G J,k D T S,k I E G,k E E L,k E R K,k B L J]), ([P J K S,N I J S,P I L M,P A E F,N F J K,P B E F,N E F G,P M Q R,P A D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k I T J,k D G Q,k E F F,k D I M,k D I O,k G L E,k G L G,k E A O,k I J M,k B F T,k E L D,k I F G,k I I L,k D G J,k E A F,k E E T,k E F D,k I A F,k I B T,k D B T,k D D L,k G M R,k F L B,k D O B,k E B B,k I D E,k I S Q]),
  ([N A B D,N B K M,P I L M,P E O R,N I L R,P A E F,P E F I],[k A A I,k F F B,k B J R,k F M T,k G D G]), ([N L M Q,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J E E,k J E T,k J G I,k J I A,k J I J,k D G Q,k D K E,k A A F,k D Q D,k D Q E,k E A O,k D K O,k G L E,k D T O,k B F T,k B I S,k E I K,k E L D,k F E O,k I I L,k G L G,k E E T,k B I R,k D B R,k E F D,k G M S,k I D A,k A O I,k A L A,k B M F,k B R R,k D D D,k D E L,k A K T,k B Q G,k E O E,k J I K,k I B F,k I B G,k I E A,k I G M,k D G K,k E A I,k D D E,k I A I,k I D D,k D B T,k D B B,k D D L,k G R A,k F L B,k D O E,k I D S,k J I L,k E A Q,k F J G,k B Q T,k F T D]),
  ([N B E F,N J K R,N F J K,N K Q S,N E F G],[k A A G,k A A M,k I T J,k B R Q,k B R R,k A A F,k D I L,k G L F,k G R B,k D M G,k D O Q,k I I K]), ([N J K S,N F J K,N B D J,N K Q S,N E F G,P I L M,P A D J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k I T J,k D J E,k D G T,k A A F,k D I L,k G L E,k G L G,k A F E,k B G S,k D T O,k B R B,k E F E,k I D B,k J I O,k E A D,k F L B,k I E A,k D D L,k D D R,k I D D,k E S T,k E A I,k D L B,k I I K]),
  ([N M O R,N K S T,P A D J,N B D F,N F J K,N K Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D J B,k D K E,k A A F,k D I M,k G L E,k A J S,k D M G,k D T O,k D T R,k D L B,k G L F,k B F S,k B Q S,k E E R,k E R K,k D I R,k D I T,k I I S,k B G J,k E F R,k D T S,k I E G]), ([P I M O,P A E F,N K Q S,N K Q R,N E I L,N B D F,N F I L,P M O R,N J Q R],[k A A A,k A A B,k A A G,k A A Q,k B R B,k I D K,k I D F,k D G Q,k D K E,k I M M,k E E L,k E R K,k G O L,k B R S,k B L L,k E B T,k J A F]),
  ([P A E F,N B D J,P A D J,P I L M,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k D G Q,k D K E,k A A F,k A D M,k A J S,k E E T,k E F A,k D Q B,k A F E,k E G M,k E A O,k E G J,k D T O,k G L E,k G L G,k E F O,k B Q A,k J I Q,k E G A,k B R B,k E F F,k A I G,k J I R,k F R Q,k I I K,k J I S,k E A I,k D L E,k I J A,k E F D,k I D D,k J I O,k D D L,k F L B]), ([P B E F,N A E F,P I L M,N B D J,P J K Q],[k A A A,k A A B,k A A M,k A A Q,k D G Q,k E K O,k F L B,k G L G,k B M G]),
  ([N E F I,N A E F,P J K Q,P I L M],[k A A I,k A A M,k A A Q,k B M G,k B Q B,k G L G,k E M B]), ([N I M O,N F J K,P I M Q,N A E F,N F I L,N B F G,P J K Q,P I L M,P E F G,P A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k B D I,k B M G,k D K E,k F B M,k A J S,k E F A,k D I L,k E A O,k F B O,k I M M,k E L I,k D A D,k D L B,k D L E,k E F O,k A S L,k B Q F,k F L A,k I I K,k I I R,k I J A,k I D I,k B S S,k D K D,k D O Q,k E A I,k E F R,k E F D,k E A D,k G G E,k B A J,k I D J,k G R B,k I E I,k E E B,k J I A,k B T D,k B K M,k G J T,k A B I,k F F E,k E D A,k E O L,k B S F]),
  ([N F J K,N B F G,P J K Q,N B D F,P A D J,P I M Q,N A E F,N F I L,P I L M,N B E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J E F,k B M G,k B R B,k B A L,k D K E,k A A F,k A J S,k E F A,k D I Q,k E A O,k I M M,k A R O,k D T O,k E F O,k A T J,k B D J,k I D I,k B S O,k B B I,k E A D,k A O I,k B G D,k E F D,k J I O,k E L I,k J J D,k B J L,k B Q E,k B B F,k E S T,k I D F,k E A T,k E F I,k D J K,k D M G,k J I R,k F M F,k G G F,k G L F,k E F F,k B K L,k B Q S,k B S R,k I E A,k F Q M,k I B E,k B T G,k E E B,k B T O,k F F E,k G J S,k E O O]), ([P I M O,P F J K,P J K Q,P M R S,N B F G,P A D J,P L M Q,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A Q,k I T J,k I M M,k B D T,k D A R,k D G Q,k A A F,k A J S,k E F A,k E M B,k E A O,k A M O,k B G T,k B I A,k B Q A,k E F O,k B F Q,k F D L,k F B R,k I D K,k E E R,k D M G,k D T R,k D L T,k F D D,k I I S,k B K L,k E F R,k E D I,k I E I,k A G F,k B T G])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N B D J,N G I L,P A D J,P L M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k D A R,k D K E,k A A F,k D Q B,k D Q F,k A F E,k E A O,k F L E,k D K M,k B D E,k I B S,k B D D,k A J S,k E F A,k J I T,k E F O,k J J A,k J J B,k F D K,k I M M,k J J E,k I D I,k E M B,k E A D,k B Q A,k B G D,k J J F,k F B M,k E F D,k D A D,k D L B,k F L A,k I I K,k E A I,k I D D,k B T D,k D I E,k A G F,k E D I,k J B A,k B K M]), ([N I M O,P I L M,P L M Q,N A B D,P A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k I B S,k D G Q,k D K E,k B J L,k B J M,k B J R,k D Q B,k E A O,k A J S,k E F A,k A M O,k E L I,k E M B,k E F O,k A K Q,k G L E,k G L G,k E O F,k D E L,k D L B,k D L E,k E O D,k I I K,k I I R,k I J A,k D G K,k D O Q,k E A I,k E F R,k E F D,k I D J,k G R B,k I A K,k D D L,k B M F,k D B T,k F F B,k G R A,k E J D,k D O E,k G D G,k I E F]),
  ([P M O R,N F I L,P A D J,P D E G,P I M O,N J Q R],[k A A A,k A A B,k A A G,k A A L,k A A Q,k I T J,k I D K,k I D F,k B A L,k D K E,k D T J,k I M M,k E F D,k B A K,k E O D,k G O L,k B M G,k D R R,k D E I,k A L J,k G S T,k E G S]), ([P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J E E,k J E T,k J I M,k D G Q,k D K E,k D O T,k A A F,k E A O,k J J G,k A M O,k B G T,k D K M,k A K Q,k B F Q,k I B S,k E E R,k A J S,k E A T,k E F A,k D Q I,k D Q K,k E F O,k B J L,k B J M,k B J Q,k J J I,k E L I,k E M B,k E O F,k G L G,k G L R,k J J J,k B I E,k D F T,k D M G,k D T R,k E A D,k F R B,k G L F,k I I S,k B M E,k D D A,k E F R,k J I I,k E F F,k B G J,k J I R,k D T S,k E I Q,k I E G]),
  ([P A E F,P A D J,P G L M,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A Q,k I T J,k J J K,k D K E,k D Q A,k A A F,k D Q D,k D Q E,k I A T,k E G J,k I A O,k B B S,k D T O,k I A Q,k E A D,k D B Q,k B D A,k B A E,k B D K,k B F S,k I D A,k A T M,k B A F,k A S O,k E E R,k A J S,k E F A,k E G M,k J I T,k A R R,k D Q K,k D M E,k A O I,k G L F,k G L R,k E A T,k E F R,k D D A,k I E G,k J I I,k D O I,k E F F,k B G J]), ([N F J K,N A E F,P J K Q,P A D J,P I M Q,N F I L,P I L M,P G L M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D K E,k G L F,k B M E,k E K L,k E L I,k A E O,k B J L,k J J E,k E A T,k F L E]),
  ([P A D J,P G L M,P I M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J J K,k J J L,k D A R,k D K E,k A A F,k D Q D,k D Q E,k D A O,k I A T,k B B S,k D T O,k I A Q,k E A D,k B D A,k B A E,k B D K,k B F S,k F E K,k I D A,k A T M,k B A F,k A S O,k E E R,k A J S,k E F A,k J J B,k A I B,k A R R,k B A R,k D M E,k F D L,k A G O,k B B F,k E F R,k A Q J,k F L A,k I E I,k J J M,k E Q I,k B T G,k E M B,k A G F,k B J L,k B Q A,k E D I,k E A T,k G G L,k F L E,k B K L]), ([P F J K,N A D J,N F I M,N I J Q,P J K Q,P G L M,N E K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J K,k A R F,k G M I,k D K E,k A A F,k D Q F,k E T F,k E M B,k I A T,k D T O,k B G B,k B J L,k B Q A,k E A D,k B A E,k E A T,k G G Q,k D O J,k F L E,k E T Q,k B K L,k I E I,k F G A,k B T G]),
  ([P G L M,P I M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k J J K,k J J O,k D G Q,k D K E,k A A F,k D Q B,k A J J,k E A O,k D A O,k D G O,k I A T,k A D J,k F G F,k B B S,k D T O,k E A D,k B D A,k B A E,k B D K,k E T S,k F E K,k I D A,k B A F,k B O E,k A S O,k G L J,k F A I,k A I B,k A R R,k J E D,k A G O,k B L M,k J A J,k F L A,k E S T,k F G E,k A I M,k E R A,k J J Q,k G L F,k B L J,k B M E,k E R M,k E L I,k G G E,k I F E,k B J L,k A M A,k D O O,k E A T,k E Q Q,k F L E,k I E I,k B K L,k B T G,k F G A]), ([P I M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J J K,k J J R,k D G Q,k D K E,k A A F,k D Q B,k E A O,k B A J,k D G O,k B B S,k D M F,k D M G,k D M J,k D O Q,k B D A,k I D A,k I D F,k I J A,k F E M,k I F F,k F A I,k E F D,k A Q J,k F B F,k J A J,k B Q A,k E L R]),
  ([N G L M,P J K Q,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k J J K,k J J S,k B O S,k D K E,k A A F,k D Q B,k D Q E,k A D J,k E A O,k B A J,k D G O,k D S Q,k A D K,k A T S,k D A J,k D M G,k F A I,k D O Q,k B A E,k B F T,k I I K,k D M K,k E T F,k F A K,k G L D,k D O J,k A G M,k D K M,k J E D,k F L A,k F A G,k B M A,k J A J,k J A S]), ([N E F I,N F I L,N K Q R,N A D J],[k A A J,k J J K,k D D L,k D G O,k J A J]),
  ([N F J K,N A E F,P J K Q,P G L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k I T J,k J J K,k J J S,k D K E,k D I L,k G L E,k G L F,k B A J,k D G O,k A S M,k D A D,k D L B,k B M E,k D O Q,k A S L,k F L A,k I I K,k A Q B,k E O T,k G G E]), ([N F I L,P J K Q,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J K,k J J S,k J J T,k D G Q,k A A F,k B E A,k D Q B,k D Q F,k A D J,k A J J,k E A O,k B A J,k D S Q,k D I A,k F A I,k D O Q,k B A E,k E T S,k J K A,k A T K,k G L J,k F G E,k A T L,k J K B,k E M B,k E T F,k B Q A,k B G B,k I I K,k J A O,k D L B,k D M B,k G G K,k E Q I]),
  ([P J K Q,N A D J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k I T J,k J J K,k J J S,k J J T,k J K D,k A A F,k D Q B,k A D J,k A J J,k B A J,k D S Q,k A M R,k J E D,k D O Q,k E T S,k G L F,k G L J,k E T F,k D R T,k I I K]), ([P M O R,N L M Q,P F I L,P G L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k I T J,k J J K,k D O R,k A M R,k D Q B,k E A O,k B A J,k B O R,k G L F,k D O Q,k A L I,k E I J,k F A Q,k F E A,k A K B,k G G Q,k B Q A,k E M E,k E M F,k F Q S,k F R K,k D Q R,k I E D,k I G L,k E M S,k D D S,k G L S,k G M A,k A E E,k D L K,k G O J,k I A A,k I G M,k D O O,k D S D,k I I D,k F J Q,k I J Q,k D K Q])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P B G I,N B D J,P K Q R,N E F G,P F J K,P J M O,N E J M,P G I M],[k A A J,k I T J,k J J S,k F M G,k F M O,k E A O,k D S Q,k I O Q,k G D D,k F M J,k E K F]), ([N B G I,N A E F,P D E F,P F I L,P K Q R,N M O R,P Q S T],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J K,k J J S,k A D A,k I K I,k J E A,k B T S,k A A F,k B I O,k B A O,k D Q B,k D Q D,k A J J,k B J J,k E A L,k D A O,k D A D,k D S Q,k A D B,k B J G,k A I K,k B J S,k F T I,k E L I,k D R T,k D R E,k F T K,k F A D,k A G Q,k A O D,k G L E,k F T R,k A J L,k A D O,k E L T,k G L J,k G O T,k E A R,k E M E,k E M F,k B M K,k J F J]),
  ([N A E F,N E F G,N A D J,P F J K,P D E F,P F I L,N M O R],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k J J K,k J J S,k A D O,k J K E,k A A F,k B A O,k D Q B,k A I J,k A L I,k E M E,k D L B,k D S Q,k D Q L,k D R T,k D R D,k E M O,k E Q I,k I G K,k G L J,k D O O,k B M K,k J K I,k F M O,k J K G,k I O Q,k J B J,k F R M,k B J M]), ([N E F I,P F J K,N A D J,P F I L,N M O R],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A Q,k I T J,k J J K,k J J S,k J K E,k A K M,k A A F,k B Q B,k B I O,k B A O,k D Q B,k A L I,k E A O,k D L B,k D S Q,k D Q L,k D R T,k J K J,k D R D,k E M O,k B A E,k F G O,k G L J,k D A M,k D F E,k E G D,k G D D,k F I R,k F I T,k B K R,k B M K,k F M G,k F R F,k J B J,k B J M]),
  ([P G L M,P F I L,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k J J K,k J J S,k J K E,k D K E,k A M R,k A A F,k B A O,k D Q B,k A J J,k E A O,k D A O,k D S Q,k D Q L,k G L F,k B A E,k E T S,k F A B,k B A F,k G Q F,k A I B,k J K F,k D R D,k D R T,k J K K,k G L J,k E G L,k G G M,k E Q I,k F D Q,k F L A,k D O O,k B K R,k J E A,k F I R,k F T Q]), ([N B G I,P M O R,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A Q,k I T J,k J J K,k J J S,k D A A,k D Q B,k B A J,k D A O,k D A D,k G L D,k D O Q,k A G Q,k F A Q,k F E A,k G G O,k B Q A,k E M E,k F R K,k I G L,k G L S]),
  ([P G I L,P F J K,P B G I,P K Q R,N G L M,P F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J J K,k D K E,k D O R,k D Q A,k A A F,k D Q B,k E A O,k B A J,k I A M,k F L A,k D M G,k D O Q,k D S O,k A I M,k F A Q,k E Q T,k A K B,k G G B,k F L R,k B Q A,k E K F,k E M E,k F Q S,k F R K,k I E D,k I G L,k J E S,k D D S,k G L S,k D M K,k D L K,k I G M,k G O J]), ([P F J K,N G L M,N A D F,P F I L,P B G I,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I T J,k J J K,k J J S,k J K O,k D K E,k A A F,k D Q B,k D Q D,k E T E,k A L I,k E A O,k B A J,k D O M,k A S D,k F L A,k D K M,k D M G,k A L G,k D O Q,k A S M,k I B S,k F A Q,k F E A,k D L K,k D M K,k F S A,k G G R,k I J M,k B L Q,k B Q B,k E Q E,k F R K,k I G M,k G O J]),
  ([P F I L,N A D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I T J,k J K E,k J K L,k A A F,k A D J,k A J J,k E A O,k D Q L,k A T S,k D M G,k F A B,k D M Q,k G Q J,k J K M,k J K Q,k G L D,k G L G,k D K M]), ([P B D J,P L O R,N A D J,P K S T,N B K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k I T J,k J J K,k B A L,k A A F,k E J M,k B A J,k D Q S,k D O Q,k F O A,k I G I,k B M D]),
  ([P D E F,N I L O,N A D J,N D K M,N B D J],[k A A A,k A A B,k A A G,k J K R,k D K E,k A A F,k D B B,k E L I,k D I A,k A I G,k I Q G,k F R Q]), ([N G L M,N D K M,N A D J,P D E J,N B K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k I T J,k J J K,k J J T,k J K R,k A D D,k B A L,k A A F,k D Q D,k B A J,k D G O,k D O M,k A T S,k D G L,k D I A,k D Q S,k D O Q,k D M Q,k I B S,k F R R,k I B T,k D M K,k D I D,k I J M,k J K S,k J K T,k B L A,k G F T,k G I B,k E Q E,k I G I]),
  ([N B D J,N F J K,P D E J,N A D J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k I T J,k J J K,k J J S,k J K E,k D G Q,k D K E,k D I L,k D I M,k G L E,k B A J,k D O M,k D S Q,k F G F,k F L E,k A S M,k D E L,k D L B,k D O Q,k B A E,k D L K,k F L D,k E L B,k F A Q,k B O E,k G O A,k J L A,k G L F,k B K L,k F G A,k B T F,k B T I,k G M T,k I E D,k D L F,k I J M,k E Q E,k G G E,k G G G,k B R Q,k B K I,k F F S]), ([N F J K,P D E J,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k J J K,k J J S,k J K E,k J K R,k J L B,k D G Q,k D K E,k D I L,k D I M,k G L E,k A D J,k E A O,k B A J,k D O M,k D S Q,k D J A,k A B D,k A F J,k J B J,k A S M,k D L B,k B L M,k D O Q,k E K D,k E K F,k B J L,k D L K,k E L B,k E L I,k G B J,k J L A,k G L F,k B M E,k F F O,k D D Q,k D D S,k G B I,k I E D,k D L F,k E J M,k I J M]),
  ([P M Q R,P B D J,N A D J,P D E J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J K,k A B D,k J B J,k J K E,k J K R,k J L D,k D G Q,k D K E,k B I O,k A F J,k D Q B,k D Q D,k A D J,k E A O,k B A J,k D F F,k B J L,k B J M,k D Q L,k E K E,k B L M,k E L D,k D O Q,k E L I,k E M E,k E K F,k F R K,k J L A,k I E D,k I G L,k F R O,k G L S,k A L S,k D L K,k G L T,k G B J,k B M E,k D D S,k F F O]), ([P E F I,N E F G,P F J K,N F M O,P I L O,N A D J],[k A A A,k A A B,k A A I,k A A Q,k J K E,k J K R,k D G Q,k B Q A,k F G E,k E M D,k B M E,k I T L])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P B D J,P D E J,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J K,k J J S,k J B J,k J K E,k J K R,k J L D,k J L E,k D K E,k A A F,k A F J,k D Q B,k A D J,k E A O,k D F F,k D S Q,k B J L,k B J M,k D Q L,k D I A,k B L M,k E K D,k E L I,k F S D,k E K F,k I B S,k A J F,k D J M,k G B R,k F R L,k I T O,k J L F,k B M G,k D D Q,k F G K,k G B I,k E D Q,k D L F,k F M R,k F R S,k B J T]), ([P B E F,N E F G,P B G I,P F J K,N B D J,P K Q R,P D F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A Q,k I T J,k J J K,k J J S,k D G Q,k B Q A,k A F O,k E K Q,k F L K,k E A O,k B A J,k D S Q,k F L B,k I O Q,k E K F,k D O Q,k B A E,k F R K,k I E D,k B A F,k D D S,k G B J,k D L K,k A S K,k G L S,k F M G,k G D D]),
  ([N F L M,P D E J,N A D J],[k A A A,k A A B,k A A G,k A A J,k A A M,k I T J,k J J K,k J J S,k D K E,k A A F,k D Q B,k B A J,k D S Q,k F G F,k D J K,k D O Q,k B A E,k E L B,k F A Q,k B O E,k J L A,k A O R]), ([N E F G,P B G I,N A D J],[k A A A,k A A B,k A A I,k A A O,k A A Q,k J J K,k J K E,k J K R,k D K E,k B Q A,k A D J,k D D B,k D Q L,k F L A,k B L M,k J L D,k J L G,k J L J,k E M D,k J L I,k I T M,k B K F]),
  ([P B G I,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J J K,k J J S,k J K E,k J L K,k D G Q,k D K E,k D Q B,k D Q D,k E A O,k B A J,k D O M,k D S Q,k D Q L,k A K M,k E L I,k F L A,k D O Q,k B G F,k B Q D,k A I M,k J L D,k J L G,k E R A,k E R E,k E R F,k A L G,k F L E,k G G O,k G I G,k D L B,k D L K,k E L B,k F A Q,k G J K,k J L A,k G G Q,k B K L,k F G A,k B T F,k B T I,k G J J,k I E D,k D L F,k E Q E,k I J M]), ([P E K M,P D J M,P A B G,P K Q R],[k A A A,k A A J,k A A M,k I T J,k J J K,k J J S,k B G F,k B A O,k D Q B,k D Q E,k E A O,k B A J,k D A O,k D S Q,k I A R,k A M K,k D O Q,k E R A,k A I A,k A M L,k F E A,k F G G,k D R D,k E E G,k F T Q]),
  ([N A D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J K,k J J S,k J K E,k J K R,k J L L,k D G Q,k A A F,k B A O,k D Q B,k A D J,k A J J,k E A O,k B O R,k D A O,k D G O,k D O M,k D S Q,k D Q L,k A G B,k D A D,k A M O,k D I A,k B B E,k A G Q,k B A E,k E T S,k B G F,k F A B,k I J B,k B K O,k G L E,k D R I,k G M B,k B A F,k G L J,k I A R,k A A T,k E T I,k G Q E,k A I B,k B K R,k A E K,k A E I,k F I R,k A B R,k A B Q,k J L M,k E D Q,k G G O,k I T M,k A B J,k A B L,k F O B,k J D K,k G L S,k G D D]), ([N A B D,N B K Q,N M O R,P E L R,P A B G],[k A A I,k A A J,k J J K,k J J S,k A B A,k B J Q,k B I O,k D S Q,k G E E,k B A E,k F O S,k D A M,k A F F]),
  ([N B G I,P F J K,P K Q R,N J K S,N J K T,N A D E,N F J M],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k I T J,k J J K,k J J S,k J L O,k B G F,k D Q B,k A J J,k E A O,k B A J,k B O R,k D A O,k D F F,k D A D,k D S Q,k A D M,k I A R,k F A B,k D O Q,k A G Q,k A O D,k E G A,k E G D,k A E K,k G L S,k G Q I,k F R S,k J E L,k E F I,k I G L,k A I B,k A L T,k A G M,k B K R,k D A B,k J F I,k A B R,k I D S,k G B D,k E D R,k D A K,k D G G,k G K I,k J L Q,k B L F,k E A R,k F R F,k B Q S,k B S A,k G S F,k F M A,k G B R]), ([N M O R,N B D F,N J K T,N J K Q,N D K Q,P D E F,P B G I,N F K Q,N J K S],[k A A A,k A A G,k A A J,k A A M,k I T J,k J J K,k J J S,k J L O,k A A F,k B I O,k B A O,k D Q D,k D I G,k D L B,k D S Q,k D R T,k D R D,k D R E,k A K F,k F M D,k E F I,k I G K,k F R J,k F R S,k G B R,k D O O,k B Q S,k D E F,k G S E,k I I D,k G S F,k G A J,k D L R,k D O E,k G T Q,k I D S,k B R E,k D D O,k F R I]),
  ([P L O R,P D F O,P A B D,N A K M,P D E F,P Q S T,N J K T,N J K S,N L M Q],[k A A A,k A A B,k A A J,k I T J,k J J K,k J L O,k B A L,k B A J,k D Q T,k D O Q,k F J M,k I G I,k I J Q,k B R M,k F S F,k I I D,k F J G,k D E G,k F T E]), ([N F I L,N G I L,N A K M,N J M O,N E F G,N F M O,P F J K,N J K Q,P A B D,N D K Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k A A Q,k I T J,k J J K,k D G R,k A A F,k B Q A,k D J S,k D Q B,k E A R,k B A J,k D D B,k D I A,k E M D,k E M E,k E M F,k G D F,k B R B,k D O Q,k I B S,k F R K,k A I G,k I E D,k G L S,k F R Q,k D L K,k G B J,k I E B,k A Q S,k D D S,k D O O,k A Q R,k B R G,k J L T,k D F O,k I T L,k B Q S,k B R Q,k F S K,k F L B,k F J G]),
  ([N G I L,P M O R,N E F G,P F J K,N J K Q,P A B D,N D K Q],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A Q,k I T J,k J J K,k A A F,k B Q A,k B I Q,k D Q B,k A L I,k E A O,k B A J,k D K M,k E M E,k G D F,k D O Q,k I B S,k D Q R,k F R K,k E I J,k I E D,k I G L,k E M S,k G L S,k I A B,k D L K,k J M A,k E L T,k J K F,k D D S,k D M K,k G O J,k I G M]), ([P A B D,P F J K,P K Q R,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J S,k J L O,k D O R,k B Q A,k D Q B,k E A R,k E T E,k A L I,k E A O,k D S Q,k A D M,k E E A,k E M E,k E M F,k E M Q,k E G A,k E G D,k A K B,k F R K,k J L R,k J L S,k J M B,k A M T,k J E S,k A M S,k J K F,k J K O]),
  ([N G L M,P D E G,N J K S,N F J M,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k I T J,k J J K,k J L O,k B A L,k A A F,k D Q B,k B A J,k D F F,k A T S,k D M G,k D Q S,k D O Q,k D M Q,k E I J,k I G L,k I B T,k F J M,k G L S,k F S G,k A L R,k I G I,k F Q R,k D K Q]), ([P M O R,N A B D,P K Q R,N J K S,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J J K,k J L O,k B A L,k A A F,k B J L,k B J M,k B J Q,k B I Q,k D Q B,k E A O,k B A J,k D F F,k A D M,k E E T,k D Q S,k D O Q,k E G A,k E I J,k E L B,k I E D,k I G L,k F R K,k F J M,k F S I,k G L S,k J M E,k B K D,k F I M,k D L K,k F R O,k E D R,k I E B,k A L S,k F O Q,k G L T,k G O J,k B M E,k D D A,k D D S,k I B M,k F F B,k D G G,k F O O,k G D K])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P F J K,N E F G,P K Q R],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A Q,k I T J,k J J K,k J J S,k J L O,k J M D,k A A F,k B Q A,k D Q B,k E A O,k D F F,k D S Q,k A D M,k B J M,k B J Q,k E M E,k B A E,k E G A,k J M F,k B A F,k F R K,k D L B,k D R T,k A L T,k F R M,k G L I,k B M K,k D E K,k A D O,k F I L,k I D S,k F G K,k D G G,k E D R,k G E E,k F O S]), ([N F G L,P A B D,N A K M,N J M O,P E F I,N B D F,N E F G],[k A A A,k A A B,k J J K,k B Q S,k B R Q,k D G Q,k D D B,k F L B,k F S K,k F J G]),
  ([N J K S,N E F G,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J J K,k J J S,k J L O,k J M G,k D G T,k B A L,k A A F,k B Q A,k D Q B,k B A J,k D S Q,k A D M,k E E T,k G L D,k G L E,k D Q S,k D O Q,k E G A,k D K M,k A S M,k D L B,k G T G,k I E D,k I B S,k D L K,k E I J,k I G L,k J M F,k G O A,k I E B,k F J M,k D B E,k D D S,k D O O,k A I G,k E A Q,k F R J,k F R Q,k B R G,k J M I,k G L L,k D M Q,k I B T,k D F O,k I G I,k J L T,k B R M,k E B D]), ([N E F G,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J J K,k J J S,k J L O,k J M G,k J M J,k D G Q,k D Q D,k D D B,k D O M,k I A S,k D S Q,k E E T,k G L E,k E F F,k B G Q,k D B S,k B A E,k I J M,k B G R,k A O I,k D L F,k I O D,k D O J,k G M T,k A Q A,k B M E,k B R Q,k D D Q,k J I F,k F L B]),
  ([P J K S,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J J K,k J J S,k J L O,k J M K,k D K E,k A A F,k B G F,k B A O,k D Q B,k D Q D,k D G O,k D O M,k D S Q,k E F F,k A K M,k E L I,k E E S,k G G S,k G I F,k B G Q,k B A E,k I J M,k B J L,k G I A,k B G R,k D R E,k E B B,k D O J,k D O O,k F L E,k E F K,k F D S,k B R O,k A M E,k G G O,k F D Q,k G G B,k D L F,k B Q K,k J J G,k E O Q,k F D M,k E E E,k D M K,k B T F,k G G L,k F F E,k B K L]), ([N F G L,P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T J,k J J K,k J J S,k J L O,k J M K,k J M L,k D K E,k A M R,k B G F,k D Q B,k E A O,k B A J,k D G O,k D S Q,k A D M,k E G J,k E K L,k E L I,k D O Q,k G G S,k E G A,k E G D,k A E O,k B J L,k E G B,k I E D,k B Q S,k B R B,k F Q M,k F R S,k F S R,k D L B,k D L K,k E I J,k I G L,k G B J,k F S K,k G I D,k B T I,k F J G,k F J K,k F L E,k B K L,k A B I,k F F E,k F J I,k G A Q,k B S J]),
  ([P D E J,N J K Q,N J K S,P E F G,P F G L,N D K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k I T J,k J J K,k B A L,k D O T,k A K M,k A A F,k A I M,k D Q D,k B A J,k D G O,k D Q S,k G A T,k A K F,k G B A,k D O Q,k G G B,k F R R,k G G Q,k D K M,k G I B,k A T S,k G G R,k I G I,k D M Q,k D I D,k I B T]), ([P K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k I T J,k J J K,k J J S,k J L O,k J M K,k J M L,k J M M,k D K E,k B G F,k D Q B,k E A O,k B A J,k B O R,k D A O,k D S Q,k A D M,k E E T,k I A R,k I E E,k D O Q,k B A E,k E G A,k E G D,k A E K,k B A F,k J M O,k A I B,k F L A,k A G O,k D A F,k J E L,k G G O,k G L E,k G J E,k A G M,k B K R,k D A B,k E I D,k F E A,k A J B,k I D S,k F G R,k D A K,k F I Q,k G S F,k F T M]),
  ([],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A Q,k I T J,k J J K,k J J S,k J L O,k J M Q,k A A F,k B A O,k D Q B,k D Q F,k B A J,k D S Q,k D Q L,k D O Q,k E F A,k J E F,k B G B,k I I K,k D L B,k D M G,k D R D,k G L E,k E E M,k E M B,k J A O,k B Q A,k E Q I,k G G K])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))))) (.node (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13)))) (.node (.node (.leaf rs14) (.leaf rs15)) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have he12 : EvalCl fn [N E F J] := ⟨N E F J, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 3 4 7 <;> first | rfl | exact absurd hv p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3.main
