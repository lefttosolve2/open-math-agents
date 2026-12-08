import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H3`

Verified kernel-checked V16 Trie-LRAT refutation (2444 original clauses, 542
learned clauses, 16578 unit-propagation hints, max 102 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [P O R S], [N I L Q,N F I K], [N I L Q], [P I L M]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1T A B D F, .m3T A B D F, .m3F A B D G, .m3T A B D G, .m1F A B D I, .m1F A B E F,
  .m1F A B E G, .m1T A B E G, .m1F A B E I, .m3F A B E Q, .m1F A B F Q, .m1F A B G I, .m1F A B G Q, .m1F A B L Q,
  .m3F A B L Q, .m2F A D E F, .m3F A D E F, .m3T A D E F, .m1F A D E G, .m3F A D E G, .m3T A D E G, .m3T A D E I,
  .m1F A D E J, .m2F A D E K, .m3F A D E K, .m3F A D E Q, .m1F A D F G, .m1T A D F G, .m3T A D F G, .m3F A D G I
]
private def sp1 : List (OrigSpec) := [
  .m1T A D G K, .m1F A E F G, .m2T A E F G, .m3F A E F G, .m1F A E F I, .m3F A E F I, .m3T A E F I, .m2F A E F Q,
  .m3F A E F Q, .m1F A E G I, .m3T A E G K, .m3F A E G Q, .m1T A E I J, .m3T A E I J, .m1T A E I K, .m3F A E I L,
  .m3F A E I Q, .m3F A E J Q, .m3F A E L Q, .m3F A F G I, .m3F A F I L, .m3F A F J Q, .m3F A F L Q, .m3F A G I L,
  .m2F A G L Q, .m3F A G L Q, .m3F A I J Q, .m2F A I L Q, .m3F A I L Q, .m3T A J M R, .m2T A J O R, .m1F B D E F
]
private def sp2 : List (OrigSpec) := [
  .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m3F B D E I, .m1F B D E J, .m3F B D E J,
  .m2F B D E L, .m3F B D E L, .m1F B D F G, .m1T B D F G, .m2T B D F G, .m3F B D F G, .m3T B D F G, .m1F B D F I,
  .m1T B D F I, .m3F B D F I, .m3T B D F I, .m1F B D F J, .m1T B D F J, .m1F B D G I, .m3F B D G I, .m1F B D G J,
  .m1F B D G K, .m3T B D G K, .m3F B D G L, .m3T B D G L, .m2F B D I J, .m3T B D I J, .m2F B D I L, .m3F B D J L
]
private def sp3 : List (OrigSpec) := [
  .m3F B D L Q, .m1F B E F I, .m3F B E F I, .m3F B E F L, .m3F B E F Q, .m1F B E G I, .m3F B E G I, .m1F B E G K,
  .m3F B E I Q, .m3F B E L Q, .m3F B F G I, .m3F B F G Q, .m2F B F I J, .m3F B F I L, .m3F B F J Q, .m3F B F L Q,
  .m3T B G I J, .m3F B G I K, .m3F B G I L, .m3F B G I Q, .m3F B G J K, .m3F B G J Q, .m3F B G L Q, .m3F B I J Q,
  .m2F B I L Q, .m3F B I L Q, .m1F D E F G, .m1T D E F G, .m2F D E F G, .m2T D E F G, .m3F D E F G, .m3T D E F G
]
private def sp4 : List (OrigSpec) := [
  .m1F D E F I, .m1T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2T D E F J, .m1F D E F K,
  .m1T D E F K, .m2T D E F K, .m3F D E F K, .m1F D E F L, .m1T D E F L, .m3F D E F L, .m3T D E F L, .m2T D E F M,
  .m3F D E F M, .m3T D E F M, .m1T D E F Q, .m3F D E F Q, .m1F D E G I, .m1T D E G I, .m2F D E G I, .m3F D E G I,
  .m1T D E G J, .m2T D E G J, .m3T D E G J, .m1F D E G K, .m1T D E G K, .m3T D E G K, .m1F D E G L, .m2F D E G L
]
private def sp5 : List (OrigSpec) := [
  .m3F D E G L, .m3T D E G L, .m2T D E G M, .m3T D E G M, .m1T D E I J, .m2T D E I J, .m3T D E I J, .m1F D E I K,
  .m1T D E I K, .m3T D E I K, .m1F D E I L, .m1T D E I L, .m2F D E I L, .m2T D E I L, .m3F D E I L, .m3T D E I L,
  .m1T D E I M, .m3F D E I M, .m3F D E I Q, .m3F D E I R, .m3T D E I T, .m1F D E J K, .m1T D E J K, .m2T D E J K,
  .m1F D E J L, .m2F D E J L, .m3F D E J L, .m3T D E J L, .m2T D E J M, .m3T D E J M, .m3F D E J R, .m1F D E K L
]
private def sp6 : List (OrigSpec) := [
  .m3F D E K L, .m3T D E K M, .m1T D E L M, .m3T D E L M, .m1F D E L Q, .m3F D E L Q, .m2T D E Q R, .m3T D E Q R,
  .m1F D F G I, .m1T D F G I, .m2F D F G I, .m2T D F G I, .m3F D F G I, .m1T D F G J, .m2T D F G J, .m3T D F G J,
  .m2T D F G K, .m3F D F G K, .m3T D F G K, .m2F D F G L, .m3T D F G L, .m2T D F G M, .m3T D F G M, .m2F D F G Q,
  .m3F D F G Q, .m1T D F I J, .m2T D F I J, .m3T D F I J, .m1T D F I K, .m3T D F I K, .m1T D F I L, .m2F D F I L
]
private def sp7 : List (OrigSpec) := [
  .m3F D F I L, .m3T D F I M, .m2F D F J K, .m3T D F J K, .m2F D F J L, .m3F D F J L, .m3T D F J L, .m2T D F J M,
  .m3T D F J M, .m1F D F K L, .m1T D F K M, .m3T D F K M, .m2F D F K Q, .m1T D F L M, .m1F D F L Q, .m3F D F L Q,
  .m1F D G I J, .m1T D G I J, .m2T D G I J, .m3T D G I J, .m1T D G I K, .m3T D G I K, .m2F D G I L, .m2T D G I L,
  .m3F D G I L, .m3T D G I M, .m2F D G I Q, .m3F D G I Q, .m1F D G J K, .m2T D G J K, .m3F D G J K, .m2F D G J L
]
private def sp8 : List (OrigSpec) := [
  .m3F D G J L, .m2T D G J M, .m3T D G J M, .m3T D G J O, .m2F D G K L, .m1T D G K M, .m3T D G K M, .m2T D G K O,
  .m3T D G K O, .m3F D G L Q, .m2F D I J L, .m3F D I K L, .m2T D I K M, .m3T D I K M, .m3T D I K O, .m2T D I L M,
  .m2F D I L Q, .m3F D I L Q, .m2F D J K L, .m3T D J K M, .m2T D J K O, .m3T D J K O, .m2T D K L M, .m1F E F G I,
  .m1T E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I, .m1F E F G J, .m2F E F G J, .m2T E F G J, .m3F E F G J
]
private def sp9 : List (OrigSpec) := [
  .m3T E F G J, .m1F E F G K, .m2F E F G K, .m2T E F G K, .m3F E F G K, .m3T E F G K, .m1F E F G L, .m2F E F G L,
  .m2T E F G L, .m3F E F G L, .m1F E F G M, .m1F E F G Q, .m2F E F G Q, .m3F E F G Q, .m1T E F I J, .m3T E F I J,
  .m1F E F I L, .m1T E F I L, .m2F E F I L, .m2T E F I L, .m3F E F I L, .m2T E F I M, .m3F E F I M, .m1F E F I Q,
  .m1T E F I Q, .m2F E F I Q, .m3F E F I Q, .m3T E F I Q, .m2F E F J K, .m2F E F J L, .m3F E F J L, .m1F E F K L
]
private def sp10 : List (OrigSpec) := [
  .m2T E F K M, .m2F E F K Q, .m2T E F L M, .m1F E F L Q, .m3F E F L Q, .m3T E F L Q, .m3F E F M Q, .m2T E G I J,
  .m3T E G I J, .m1F E G I K, .m1F E G I L, .m2F E G I L, .m3F E G I L, .m1F E G I Q, .m1T E G I Q, .m2F E G I Q,
  .m1F E G J K, .m2F E G J K, .m3F E G J K, .m3T E G J K, .m2F E G J L, .m3F E G J L, .m1F E G J M, .m1F E G K L,
  .m2F E G K L, .m3F E G K L, .m3T E G K M, .m2T E G K O, .m2F E G K R, .m3F E G K R, .m1F E G L Q, .m3F E G L Q
]
private def sp11 : List (OrigSpec) := [
  .m3F E G M R, .m2T E G Q R, .m3T E G Q R, .m1T E I J L, .m2F E I J L, .m1T E I J Q, .m2F E I J Q, .m2F E I K L,
  .m2F E I K R, .m3F E I K R, .m2T E I L M, .m3T E I L M, .m3T E I L O, .m1F E I L Q, .m2F E I L Q, .m3F E I L Q,
  .m3F E I L T, .m2T E I Q R, .m2F E I Q T, .m2F E J K L, .m3F E J K L, .m2T E J K O, .m3T E J K O, .m3F E J K R,
  .m1T E J L M, .m2F E J L Q, .m3F E J L Q, .m2F E J L R, .m3F E J M Q, .m2T E J Q R, .m3T E J Q R, .m2T E K L M
]
private def sp12 : List (OrigSpec) := [
  .m2F E K L Q, .m3F E K L Q, .m3F E K M T, .m2F E K Q T, .m1F E L M R, .m2F E L M R, .m2F E Q R S, .m3F E Q R S,
  .m3F E Q R T, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m1T F G I K, .m2T F G I K, .m3F F G I K,
  .m1F F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L, .m1F F G I Q, .m1T F G I Q, .m2F F G I Q, .m3F F G I Q,
  .m1F F G J K, .m1T F G J K, .m2F F G J K, .m2T F G J K, .m3F F G J K, .m3T F G J K, .m1T F G J L, .m3T F G J L
]
private def sp13 : List (OrigSpec) := [
  .m2T F G J M, .m3F F G J Q, .m3F F G J R, .m1F F G K L, .m2F F G K L, .m3F F G K L, .m1T F G K M, .m3T F G K M,
  .m2T F G K O, .m3T F G K O, .m1T F G K Q, .m3T F G K Q, .m2T F G L O, .m1F F G L Q, .m2F F G L Q, .m3F F G L Q,
  .m3F F G M R, .m1T F G Q R, .m3T F G Q R, .m1F F I J K, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m2F F I J L,
  .m1T F I J M, .m1T F I J O, .m1T F I J Q, .m1F F I K L, .m1T F I K M, .m1T F I K O, .m3T F I K O, .m2F F I K Q
]
private def sp14 : List (OrigSpec) := [
  .m2F F I K R, .m3F F I K R, .m2T F I L M, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m1F F I L Q, .m2F F I L Q,
  .m3F F I L Q, .m3F F I L R, .m3F F I L T, .m2F F I Q R, .m2F F I Q T, .m2F F J K L, .m3F F J K L, .m1T F J K M,
  .m3T F J K M, .m2T F J K O, .m3T F J K O, .m1F F J K R, .m2T F J Q R, .m3T F J Q R, .m2T F K L M, .m3F F L M O,
  .m1T F L M Q, .m2F F L M Q, .m1F F L M R, .m3F F L M R, .m2F F L O Q, .m1F F L O R, .m2F F Q R S, .m3F F Q R S
]
private def sp15 : List (OrigSpec) := [
  .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J O, .m1T G I J Q, .m1F G I K L, .m2F G I K L, .m3F G I K L,
  .m3T G I K L, .m1T G I K O, .m2F G I K Q, .m3F G I K Q, .m2T G I L M, .m3T G I L M, .m1T G I L O, .m2T G I L O,
  .m3T G I L O, .m1F G I L Q, .m2F G I L Q, .m3F G I L Q, .m3F G I L R, .m3F G I L T, .m1F G I M Q, .m2F G I M Q,
  .m2F G I M T, .m2F G I O Q, .m2F G I Q R, .m2F G I Q T, .m2F G J K L, .m3F G J K L, .m1T G J K M, .m2F G J K M
]
private def sp16 : List (OrigSpec) := [
  .m1T G J K O, .m2T G J K O, .m3T G J K O, .m2F G J K R, .m1T G J L M, .m3T G J L M, .m2T G J M O, .m3T G J M O,
  .m2T G J Q R, .m3T G J Q R, .m1T G K L M, .m2T G K L M, .m3T G K L M, .m2T G K L O, .m2F G K L Q, .m3T G K L R,
  .m2T G K M O, .m3F G K M O, .m2F G K M R, .m3F G K M R, .m2F G K O Q, .m2F G K O R, .m3F G K O R, .m2T G K R S,
  .m3T G K R S, .m1F G L M O, .m3F G L M R, .m1F G L O R, .m2F G L Q T, .m3F G L Q T, .m3T G M O T, .m2F G O Q R
]
private def sp17 : List (OrigSpec) := [
  .m2F I J K L, .m3F I J K L, .m2F I J K M, .m2F I J K R, .m2F I J L M, .m1F I J L Q, .m2F I J M R, .m3T I K L M,
  .m1F I K L Q, .m2T I K L Q, .m2T I K M O, .m2F I K M R, .m2T I K M S, .m1F I K O R, .m2F I K O R, .m3F I K O R,
  .m2T I K R S, .m3T I K R S, .m2T I L M O, .m1T I L M Q, .m3T I L M Q, .m1T I L O Q, .m3T I L O Q, .m1F I L Q R,
  .m2F I L Q T, .m3F I L Q T, .m3T I O R S, .m3F I Q R S, .m1F J K L M, .m1F J K L O, .m2F J K L Q, .m3F J K L Q
]
private def sp18 : List (OrigSpec) := [
  .m1F J K L R, .m3F J K L R, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m2F J K M Q, .m1F J K M R, .m3F J K M R,
  .m3T J K M R, .m2T J K M S, .m1T J K O R, .m2T J K R S, .m3T J K R S, .m2T J L M O, .m3F J L M O, .m2F J L M Q,
  .m1F J L M R, .m1T J L M R, .m3F J L M R, .m2F J M O R, .m2T J M O R, .m3T J M O R, .m2T K L M O, .m1T K L M Q,
  .m3T K L M Q, .m1T K L M R, .m2T K L M R, .m2T K L Q R, .m2T K L Q T, .m3T K L Q T, .m2T K L R S, .m3T K L R S
]
private def sp19 : List (OrigSpec) := [
  .m1F K M O Q, .m1F K M O R, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m1F K M O S, .m3T K M Q R, .m1F K M Q T,
  .m2T K M R S, .m3T K M R S, .m3T K O R S, .m2F K Q R S, .m1F L M O R, .m2F L M R S, .m2F L O R T, .m1T L Q R S,
  .m2F L Q R S, .m3F L Q R S, .m3F L Q R T, .m3F L Q S T, .m3T M O R S, .m2F M O R T, .m3F M O R T, .m2F M Q R S,
  .m2F O Q R S, .m3F O Q R S, .m3T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J
]
private def sp20 : List (OrigSpec) := [
  .k5 A B D F K, .k5 A B D F M, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D G M, .k5 A B D I J, .k5 A B D I L,
  .k5 A B D J M, .k5 A B D K M, .k5 A B D K O, .k5 A B D L M, .k5 A B E F G, .k5 A B E F K, .k5 A B E F M, .k5 A B E G J,
  .k5 A B E G M, .k5 A B E I J, .k5 A B E J M, .k5 A B E L M, .k5 A B F G J, .k5 A B F G K, .k5 A B F G M, .k5 A B F J M,
  .k5 A B F J O, .k5 A B G I J, .k5 A B G K O, .k5 A B I L M, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E F K
]
private def sp21 : List (OrigSpec) := [
  .k5 A D E F M, .k5 A D E G J, .k5 A D E G K, .k5 A D E G L, .k5 A D E G M, .k5 A D E I J, .k5 A D E I K, .k5 A D E J K,
  .k5 A D E J M, .k5 A D E K M, .k5 A D E K O, .k5 A D E L M, .k5 A D F G J, .k5 A D F G M, .k5 A D F G R, .k5 A D F I J,
  .k5 A D F J M, .k5 A D F K M, .k5 A D F K O, .k5 A D F L M, .k5 A D F M O, .k5 A D G I J, .k5 A D G J M, .k5 A D G K O,
  .k5 A D G M O, .k5 A D I J O, .k5 A D I K O, .k5 A D I L M, .k5 A D I L O, .k5 A D J M O, .k5 A D J M S, .k5 A D K L M
]
private def sp22 : List (OrigSpec) := [
  .k5 A D K M O, .k5 A E F G K, .k5 A E F I J, .k5 A E F I M, .k5 A E F J M, .k5 A E F K M, .k5 A E G I J, .k5 A E G J M,
  .k5 A E G K M, .k5 A E G K O, .k5 A E G M O, .k5 A E I L R, .k5 A E I Q R, .k5 A E J K O, .k5 A E J M O, .k5 A E J M S,
  .k5 A E K M O, .k5 A F G I J, .k5 A F G J M, .k5 A F G K M, .k5 A F G K O, .k5 A F G Q R, .k5 A F I K M, .k5 A F I L O,
  .k5 A F J K O, .k5 A F J M O, .k5 A G I L O, .k5 A G I M O, .k5 A G J K O, .k5 A G K M O, .k5 A I J M O, .k5 A J K M O
]
private def sp23 : List (OrigSpec) := [
  .k5 A J K R S, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F I J, .k5 B D F I K, .k5 B D F J M, .k5 B D F K M,
  .k5 B D F K O, .k5 B D F L O, .k5 B D F Q R, .k5 B D G I J, .k5 B D G I L, .k5 B D G J K, .k5 B D G J M, .k5 B D G J O,
  .k5 B D G J R, .k5 B D G K M, .k5 B D G K O, .k5 B D G L M, .k5 B D G L O, .k5 B D I J M, .k5 B D I J O, .k5 B D I K O,
  .k5 B D I L M, .k5 B D I L O, .k5 B D I Q R, .k5 B D J K M, .k5 B D J K O, .k5 B D J L M, .k5 B D J M O, .k5 B D K M O
]
private def sp24 : List (OrigSpec) := [
  .k5 B E F G J, .k5 B E F G M, .k5 B E F I J, .k5 B E F J M, .k5 B E F K O, .k5 B E F L M, .k5 B E F L O, .k5 B E G I J,
  .k5 B E G J L, .k5 B E G J M, .k5 B E G K O, .k5 B E G L M, .k5 B E G L O, .k5 B E I K M, .k5 B E I K O, .k5 B E I K R,
  .k5 B E I L M, .k5 B E I L O, .k5 B E I Q R, .k5 B E J K O, .k5 B F G I J, .k5 B F G J K, .k5 B F G J M, .k5 B F G K M,
  .k5 B F G K O, .k5 B F G L M, .k5 B F G Q R, .k5 B F I K R, .k5 B F I L O, .k5 B F J K O, .k5 B G I L M, .k5 B G I L O
]
private def sp25 : List (OrigSpec) := [
  .k5 B G J K O, .k5 B G K M O, .k5 B G K R S, .k5 D E F G J, .k5 D E F G K, .k5 D E F G L, .k5 D E F G M, .k5 D E F G O,
  .k5 D E F I J, .k5 D E F I K, .k5 D E F I L, .k5 D E F I O, .k5 D E F I Q, .k5 D E F J M, .k5 D E F J O, .k5 D E F K M,
  .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F M O, .k5 D E F Q R, .k5 D E G I J, .k5 D E G J K, .k5 D E G J L,
  .k5 D E G J M, .k5 D E G K M, .k5 D E G K O, .k5 D E G L M, .k5 D E G L O, .k5 D E G M O, .k5 D E G Q R, .k5 D E I J M
]
private def sp26 : List (OrigSpec) := [
  .k5 D E I J O, .k5 D E I J R, .k5 D E I K M, .k5 D E I K O, .k5 D E I L M, .k5 D E I L O, .k5 D E I L R, .k5 D E I Q R,
  .k5 D E J K M, .k5 D E J K O, .k5 D E J K R, .k5 D E J L M, .k5 D E J L O, .k5 D E J M O, .k5 D E J M S, .k5 D E K M O,
  .k5 D E K M S, .k5 D E K O S, .k5 D E L M O, .k5 D E L M R, .k5 D E L Q R, .k5 D E L Q T, .k5 D E L R S, .k5 D E M R S,
  .k5 D F G I J, .k5 D F G J L, .k5 D F G J M, .k5 D F G J O, .k5 D F G K L, .k5 D F G K M, .k5 D F G K O, .k5 D F G K R
]
private def sp27 : List (OrigSpec) := [
  .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F G Q R, .k5 D F G R S, .k5 D F I J M, .k5 D F I J O, .k5 D F I K M,
  .k5 D F I K O, .k5 D F I K R, .k5 D F I L M, .k5 D F I L O, .k5 D F I M O, .k5 D F I M S, .k5 D F I O S, .k5 D F I R S,
  .k5 D F J K M, .k5 D F J K O, .k5 D F J M O, .k5 D F J M S, .k5 D F K M O, .k5 D F K M S, .k5 D F K O S, .k5 D F K R S,
  .k5 D F L M O, .k5 D F L M R, .k5 D F L Q T, .k5 D F M R S, .k5 D F M R T, .k5 D G I J M, .k5 D G I J O, .k5 D G I J R
]
private def sp28 : List (OrigSpec) := [
  .k5 D G I J S, .k5 D G I K M, .k5 D G I K O, .k5 D G I K R, .k5 D G I L M, .k5 D G I L O, .k5 D G I L R, .k5 D G I M O,
  .k5 D G I M S, .k5 D G I O S, .k5 D G I R S, .k5 D G J K M, .k5 D G J K O, .k5 D G J K R, .k5 D G J L M, .k5 D G J M O,
  .k5 D G J M S, .k5 D G J O S, .k5 D G J R S, .k5 D G K L M, .k5 D G K M O, .k5 D G K M S, .k5 D G K O S, .k5 D G K R S,
  .k5 D G L Q R, .k5 D G M R S, .k5 D G O R S, .k5 D G O S T, .k5 D I K M O, .k5 D I K O S, .k5 D I K R S, .k5 D I L M O
]
private def sp29 : List (OrigSpec) := [
  .k5 D I L M R, .k5 D I L R S, .k5 D I M R S, .k5 D I O R S, .k5 D J K M O, .k5 D J K M S, .k5 D J K O S, .k5 D J K Q R,
  .k5 D J K R S, .k5 D J M R S, .k5 D J M S T, .k5 D J O S T, .k5 D K L Q R, .k5 D K L Q T, .k5 D K L R S, .k5 D K M R S,
  .k5 E F G I J, .k5 E F G I K, .k5 E F G J M, .k5 E F G K M, .k5 E F G K O, .k5 E F G L M, .k5 E F G L O, .k5 E F I J M,
  .k5 E F I J O, .k5 E F I J R, .k5 E F I K M, .k5 E F I L M, .k5 E F I L O, .k5 E F I L R, .k5 E F I Q R, .k5 E F J K M
]
private def sp30 : List (OrigSpec) := [
  .k5 E F J K O, .k5 E F J L M, .k5 E F J L O, .k5 E F J L R, .k5 E F K M O, .k5 E F K M S, .k5 E F K O S, .k5 E F K R S,
  .k5 E F L M R, .k5 E F L Q R, .k5 E F L Q T, .k5 E F M R S, .k5 E F O R S, .k5 E G I J M, .k5 E G I J O, .k5 E G I K M,
  .k5 E G I K O, .k5 E G I L M, .k5 E G I L O, .k5 E G J K M, .k5 E G J K O, .k5 E G J L M, .k5 E G J L O, .k5 E G J M O,
  .k5 E G K M O, .k5 E G K M S, .k5 E G K O S, .k5 E G K Q T, .k5 E G K R S, .k5 E G L M O, .k5 E G L M R, .k5 E G L Q R
]
private def sp31 : List (OrigSpec) := [
  .k5 E I K M O, .k5 E I K R S, .k5 E I L M O, .k5 E I L M R, .k5 E I L O Q, .k5 E I L R S, .k5 E I M R S, .k5 E I O R S,
  .k5 E I Q R T, .k5 E J K M O, .k5 E J K R S, .k5 E J L R S, .k5 E J M R S, .k5 E J M S T, .k5 E K L Q R, .k5 E K L Q T,
  .k5 E K L R S, .k5 E K M R S, .k5 F G I J M, .k5 F G I J O, .k5 F G I J R, .k5 F G I K M, .k5 F G I K O, .k5 F G I K R,
  .k5 F G I L M, .k5 F G I L O, .k5 F G I M O, .k5 F G I O S, .k5 F G I Q R, .k5 F G J K M, .k5 F G J K O, .k5 F G J L M
]
private def sp32 : List (OrigSpec) := [
  .k5 F G J L O, .k5 F G J M O, .k5 F G J M S, .k5 F G J O S, .k5 F G J R S, .k5 F G K L M, .k5 F G K M O, .k5 F G K M R,
  .k5 F G K M S, .k5 F G K O S, .k5 F G K Q R, .k5 F G K R S, .k5 F G L M O, .k5 F G L M R, .k5 F G L Q T, .k5 F G M O S,
  .k5 F G M R S, .k5 F G M R T, .k5 F G O R S, .k5 F G Q R T, .k5 F I K L M, .k5 F I K M O, .k5 F I K R S, .k5 F I L M O,
  .k5 F I L M R, .k5 F I L R S, .k5 F I M R S, .k5 F I O R S, .k5 F J K M O, .k5 F J K M S, .k5 F J K O S, .k5 F J K Q R
]
private def sp33 : List (OrigSpec) := [
  .k5 F J K Q S, .k5 F J K R S, .k5 F J L Q R, .k5 F J L R S, .k5 F J M O S, .k5 F J M R S, .k5 F J M S T, .k5 F J O R S,
  .k5 F J O S T, .k5 F K L Q R, .k5 F K L Q T, .k5 F K L R S, .k5 F K M Q R, .k5 F K M R S, .k5 F M O R S, .k5 F M O S T,
  .k5 G I J M O, .k5 G I J M R, .k5 G I J M S, .k5 G I J O S, .k5 G I J R S, .k5 G I K L M, .k5 G I K M O, .k5 G I K R S,
  .k5 G I L M O, .k5 G I L M R, .k5 G I L M S, .k5 G I L R S, .k5 G I M S T, .k5 G I O R S, .k5 G I O S T, .k5 G I Q R T
]
private def sp34 : List (OrigSpec) := [
  .k5 G J K M O, .k5 G J K M R, .k5 G J K M S, .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K R S, .k5 G J L Q R,
  .k5 G J L Q T, .k5 G J L R S, .k5 G J M O R, .k5 G J M O S, .k5 G J M R S, .k5 G J M S T, .k5 G J O R S, .k5 G J O S T,
  .k5 G K L M O, .k5 G K L M R, .k5 G K L Q R, .k5 G K L Q T, .k5 G K L R S, .k5 G K M O R, .k5 G K M O S, .k5 G K M Q R,
  .k5 G K M Q S, .k5 G K M R S, .k5 G K O R S, .k5 G K O S T, .k5 G K R S T, .k5 G M O R S, .k5 G M O S T, .k5 I K L M R
]
private def sp35 : List (OrigSpec) := [
  .k5 I K L Q T, .k5 I K L R S, .k5 I K M R S, .k5 I K O R S, .k5 I K R S T, .k5 I L M R S, .k5 I L M R T, .k5 I L O R S,
  .k5 I M O R S, .k5 J K M O S, .k5 J K M Q R, .k5 J K M R S, .k5 J K O Q R, .k5 J K O Q S, .k5 J K O R S, .k5 J K O S T,
  .k5 J M O Q S, .k5 J M O R S, .k5 J M O S T, .k5 K L M R S, .k5 K L R S T, .k5 K M O Q R, .k5 K M O Q S, .k5 K M O R S,
  .k5 K M R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F L, .k6 A B D E F Q, .k6 A B D E F T, .k6 A B D E G I, .k6 A B D E G K
]
private def sp36 : List (OrigSpec) := [
  .k6 A B D E G Q, .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E I Q, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E J Q, .k6 A B D E K L,
  .k6 A B D E L Q, .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E Q R, .k6 A B D E Q T, .k6 A B D F G I, .k6 A B D F G Q, .k6 A B D F I L,
  .k6 A B D F I Q, .k6 A B D F I T, .k6 A B D F K L, .k6 A B D F L Q, .k6 A B D F L T, .k6 A B D F Q T, .k6 A B D G I Q, .k6 A B D G I T,
  .k6 A B D G K L, .k6 A B D G L Q, .k6 A B D I L Q, .k6 A B D J L Q, .k6 A B D K L Q, .k6 A B D L Q T, .k6 A B E F K L, .k6 A B E F L Q
]
private def sp37 : List (OrigSpec) := [
  .k6 A B E G K L, .k6 A B E I L Q, .k6 A B E I Q T, .k6 A B E L M Q, .k6 A B E L Q T, .k6 A B E Q R S, .k6 A B E Q S T, .k6 A B F I L Q,
  .k6 A B F L M Q, .k6 A B F L O Q, .k6 A B F L Q T, .k6 A B F Q R S, .k6 A B G I L Q, .k6 A B G J K L, .k6 A B G K L Q, .k6 A B G L M Q,
  .k6 A B G L O Q, .k6 A B G L Q T, .k6 A B G Q R S, .k6 A B I J K L, .k6 A B I K L Q, .k6 A B I L Q T, .k6 A B I Q R S, .k6 A B L R S T,
  .k6 A B Q R S T, .k6 A D E F G I, .k6 A D E F G K, .k6 A D E F G L, .k6 A D E F G Q, .k6 A D E F G T, .k6 A D E F I L, .k6 A D E F I Q
]
private def sp38 : List (OrigSpec) := [
  .k6 A D E F I T, .k6 A D E F J L, .k6 A D E F J Q, .k6 A D E F K L, .k6 A D E F K Q, .k6 A D E F L Q, .k6 A D E F O Q, .k6 A D E F Q R,
  .k6 A D E F Q S, .k6 A D E F Q T, .k6 A D E G I L, .k6 A D E G I M, .k6 A D E G I Q, .k6 A D E G J Q, .k6 A D E G L Q, .k6 A D E G M Q,
  .k6 A D E G O Q, .k6 A D E G Q S, .k6 A D E G Q T, .k6 A D E I L Q, .k6 A D E I Q R, .k6 A D E I Q T, .k6 A D E J K L, .k6 A D E J M Q,
  .k6 A D E K L Q, .k6 A D E L M O, .k6 A D E L M Q, .k6 A D E Q R S, .k6 A D E R S T, .k6 A D F G I Q, .k6 A D F G I T, .k6 A D F G K L
]
private def sp39 : List (OrigSpec) := [
  .k6 A D F G Q T, .k6 A D F I L Q, .k6 A D F J K L, .k6 A D F J L Q, .k6 A D F K M Q, .k6 A D F Q S T, .k6 A D G I L Q, .k6 A D G J K L,
  .k6 A D G K L Q, .k6 A D G L M Q, .k6 A D I L Q T, .k6 A D J K L Q, .k6 A D Q R S T, .k6 A E F I L Q, .k6 A E F J K L, .k6 A E F K L Q,
  .k6 A E F L M Q, .k6 A E F L Q T, .k6 A E G I L Q, .k6 A E G J K L, .k6 A E G K L Q, .k6 A E G L M Q, .k6 A E G L Q T, .k6 A E I J K L,
  .k6 A E I K L Q, .k6 A E I L Q T, .k6 A E J K L Q, .k6 A E Q R S T, .k6 A F G I L Q, .k6 A F G I Q T, .k6 A F G J K L, .k6 A F G K L Q
]
private def sp40 : List (OrigSpec) := [
  .k6 A F I J K L, .k6 A F I L Q T, .k6 A F I Q R S, .k6 A F I Q S T, .k6 A F J K L Q, .k6 A F Q R S T, .k6 A G I L Q T, .k6 A G L R S T,
  .k6 A G Q R S T, .k6 A I J K L Q, .k6 A I J K M Q, .k6 A I J K M R, .k6 A I J K Q T, .k6 A I J L Q T, .k6 A I Q R S T, .k6 A L M O R T,
  .k6 B D E F G I, .k6 B D E F G J, .k6 B D E F G K, .k6 B D E F G L, .k6 B D E F G Q, .k6 B D E F G T, .k6 B D E F I L, .k6 B D E F I Q,
  .k6 B D E F I T, .k6 B D E F J K, .k6 B D E F J L, .k6 B D E F J Q, .k6 B D E F K L, .k6 B D E F L Q, .k6 B D E F L T, .k6 B D E F M Q
]
private def sp41 : List (OrigSpec) := [
  .k6 B D E F O Q, .k6 B D E F Q T, .k6 B D E G I L, .k6 B D E G I Q, .k6 B D E G I T, .k6 B D E G J L, .k6 B D E G K L, .k6 B D E G L Q,
  .k6 B D E G O Q, .k6 B D E G Q T, .k6 B D E I L Q, .k6 B D E I M Q, .k6 B D E I Q T, .k6 B D E J K L, .k6 B D E J L Q, .k6 B D E J M Q,
  .k6 B D E K L Q, .k6 B D E L M Q, .k6 B D E L M R, .k6 B D E L O R, .k6 B D E L Q R, .k6 B D E L Q T, .k6 B D E Q R S, .k6 B D E Q S T,
  .k6 B D F G I Q, .k6 B D F G I T, .k6 B D F G K L, .k6 B D F G L Q, .k6 B D F G O Q, .k6 B D F G Q T, .k6 B D F I J K, .k6 B D F I L Q
]
private def sp42 : List (OrigSpec) := [
  .k6 B D F I Q T, .k6 B D F J K L, .k6 B D F J L Q, .k6 B D F K L Q, .k6 B D F L M Q, .k6 B D F L O Q, .k6 B D F L Q T, .k6 B D F Q R S,
  .k6 B D F Q S T, .k6 B D G I K L, .k6 B D G I K Q, .k6 B D G I L Q, .k6 B D G I O Q, .k6 B D G I Q T, .k6 B D G J K L, .k6 B D G J L Q,
  .k6 B D G J M Q, .k6 B D G K L Q, .k6 B D I J K L, .k6 B D I K L Q, .k6 B D I K M Q, .k6 B D I K O Q, .k6 B D I L Q T, .k6 B D J K L Q,
  .k6 B D L R S T, .k6 B D Q R S T, .k6 B E F G L Q, .k6 B E F I L Q, .k6 B E F J K L, .k6 B E F L M Q, .k6 B E F L Q T, .k6 B E G I L Q
]
private def sp43 : List (OrigSpec) := [
  .k6 B E G J K L, .k6 B E G L M Q, .k6 B E I J K L, .k6 B E I K L Q, .k6 B E I L Q T, .k6 B E I L R T, .k6 B E I Q R S, .k6 B E J K L Q,
  .k6 B E Q R S T, .k6 B F G I K L, .k6 B F G I L Q, .k6 B F G J K L, .k6 B F G J L Q, .k6 B F G K L Q, .k6 B F I K L Q, .k6 B F I L Q T,
  .k6 B F I O R T, .k6 B F J K L Q, .k6 B F L R S T, .k6 B F Q R S T, .k6 B G I K L Q, .k6 B G I L Q T, .k6 B G J K L Q, .k6 B G L M O Q,
  .k6 B G L R S T, .k6 B G Q R S T, .k6 B I J K L Q, .k6 B I J K M Q, .k6 B I J K M R, .k6 B I J K Q T, .k6 B I J L Q T, .k6 B I L R S T
]
private def sp44 : List (OrigSpec) := [
  .k6 B I Q R S T, .k6 B L M O R T, .k6 D E G K L Q, .k6 D E I Q R S, .k6 D F G I L Q, .k6 D F G I Q T, .k6 D F G J K L, .k6 D F G K L Q,
  .k6 D F G K M Q, .k6 D F I J K L, .k6 D F I K L Q, .k6 D F I L Q T, .k6 D F I O R T, .k6 D F J K L Q, .k6 D F Q R S T, .k6 D G I L Q T,
  .k6 D G J K L Q, .k6 D G K O R T, .k6 D G Q R S T, .k6 D I J K L Q, .k6 D I J K Q T, .k6 D I L Q R S, .k6 D I Q R S T, .k6 D L M O R T,
  .k6 E F G I L Q, .k6 E F G I Q T, .k6 E F G J K L, .k6 E F G J L Q, .k6 E F G K L Q, .k6 E F G K M Q, .k6 E F G K O R, .k6 E F G L Q T
]
private def sp45 : List (OrigSpec) := [
  .k6 E F G Q S T, .k6 E F I J K L, .k6 E F I K L Q, .k6 E F I L Q R, .k6 E F I L Q T, .k6 E F I L R T, .k6 E F I M R T, .k6 E F I O R T,
  .k6 E F I Q R S, .k6 E F I Q S T, .k6 E F J K L Q, .k6 E F J K M Q, .k6 E F L M O Q, .k6 E F L O R T, .k6 E F Q R S T, .k6 E G I K L Q,
  .k6 E G I K O R, .k6 E G I L Q R, .k6 E G I L Q S, .k6 E G I L Q T, .k6 E G I M R T, .k6 E G I O R T, .k6 E G I Q R S, .k6 E G J K L Q,
  .k6 E G L M O Q, .k6 E G L R S T, .k6 E G Q R S T, .k6 E I J K L Q, .k6 E I J K M Q, .k6 E I J K Q T, .k6 E I J L Q T, .k6 E I J O R T
]
private def sp46 : List (OrigSpec) := [
  .k6 E I L Q R S, .k6 E I L R S T, .k6 E I Q R S T, .k6 E J K M O R, .k6 E J K R S T, .k6 E L M O R T, .k6 E L Q R S T, .k6 F G I K L Q,
  .k6 F G I K O Q, .k6 F G I L Q S, .k6 F G I L Q T, .k6 F G I L R S, .k6 F G I O R T, .k6 F G I Q R S, .k6 F G J K L Q, .k6 F G K O R T,
  .k6 F G K R S T, .k6 F G L R S T, .k6 F G Q R S T, .k6 F I J K L Q, .k6 F I J K M Q, .k6 F I J K Q T, .k6 F I J L Q T, .k6 F I J O R T,
  .k6 F I K O R T, .k6 F I L Q R S, .k6 F I L R S T, .k6 F I Q R S T, .k6 F L M O R T, .k6 F L Q R S T, .k6 G I L Q R S, .k6 G I Q R S T
]
private def sp47 : List (OrigSpec) := [
  .k6 G J K L Q T, .k6 G K M R S T, .k6 G L M O R T, .k6 G L M R S T, .k6 I J K L Q T, .k6 I J K R S T, .k6 I J L R S T, .k6 I J M R S T,
  .k6 I J Q R S T, .k6 I K M R S T, .k6 I K Q R S T, .k6 I L Q R S T, .k6 I M Q R S T, .j44 A F D E B D, .j35 A F B B D E, .j44 A G B E D F,
  .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D D E, .j44 A I B D F G, .j44 A I B E D F,
  .j44 A I B E D G, .j44 A I B E F G, .j44 A I B F D E, .j44 A I D E F G, .j44 A I E F B D, .j44 A I E F B G, .j35 A I B D E F, .j35 A I B D E G
]
private def sp48 : List (OrigSpec) := [
  .j35 A I D B D E, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E B F G, .j35 A I E D F G, .j35 A I F B D E, .j35 A I F B D G, .j35 A I F D E G,
  .j35 A I G B D E, .j35 A I G B D F, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B F D E, .j44 A J B G D E, .j44 A J B I D E, .j44 A J D I B G,
  .j44 A J D I F G, .j44 A J E F B D, .j44 A J E G B D, .j44 A J E I B D, .j44 A J E I D F, .j44 A J E I D G, .j44 A J E I F G, .j44 A J F G B D,
  .j44 A J F G D E, .j44 A J F I B D, .j44 A J F I D E, .j44 A J F I D G, .j44 A J G I B D, .j44 A J G I D E, .j44 A J G I D F, .j35 A J E B D F
]
private def sp49 : List (OrigSpec) := [
  .j35 A J F D E G, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G, .j35 A J I D E F, .j35 A J I D E G, .j35 A J I D F G, .j44 A K B D F G,
  .j44 A K B E D F, .j44 A K B E D G, .j44 A K B F D E, .j44 A K B G D E, .j44 A K E F B D, .j44 A K E G B D, .j44 A K E I B D, .j44 A K E I D F,
  .j44 A K F G D E, .j44 A K F G E J, .j44 A K F I D E, .j44 A L B E J K, .j44 A L D E G K, .j35 A L B D E K, .j35 A L B D G K, .j35 A L E B D K,
  .j35 A L E I J K, .j35 A L F B D K, .j35 A L F D E K, .j35 A L G B D K, .j35 A L G D E F, .j35 A L G D E K, .j35 A L G D F K, .j35 A L I D E K
]
private def sp50 : List (OrigSpec) := [
  .j35 A L I F J K, .j44 A M E I J K, .j35 A M L I J K, .j44 A O D I J M, .j44 A Q B D E F, .j35 A Q B B E L, .j35 A Q B B G L, .j35 A Q B D E F,
  .j35 A Q B D E G, .j35 A Q B D E I, .j35 A Q B D E L, .j35 A Q B D G K, .j35 A Q B D G L, .j35 A Q B E I L, .j35 A Q B F G K, .j35 A Q B F I L,
  .j35 A Q B G I L, .j35 A Q B G J L, .j35 A Q B G J M, .j35 A Q B G K L, .j35 A Q E B D F, .j35 A Q E B D G, .j35 A Q E B D I, .j35 A Q E B D L,
  .j35 A Q E D F I, .j35 A Q E D G I, .j35 A Q E D G L, .j35 A Q E D I L, .j35 A Q E E I L, .j35 A Q E F I L, .j35 A Q E G I L, .j35 A Q E G K L
]
private def sp51 : List (OrigSpec) := [
  .j35 A Q E J K L, .j35 A Q F B D E, .j35 A Q F B F L, .j35 A Q F B I L, .j35 A Q F D E G, .j35 A Q F D E I, .j35 A Q F D E J, .j35 A Q F D E L,
  .j35 A Q F D G I, .j35 A Q F E G L, .j35 A Q F E I L, .j35 A Q F G I L, .j35 A Q F G K O, .j35 A Q F I K O, .j35 A Q G B D E, .j35 A Q G D E F,
  .j35 A Q G D E I, .j35 A Q G D E L, .j35 A Q G E I L, .j35 A Q I B D E, .j35 A Q I B D K, .j35 A Q I D E F, .j35 A Q I D E G, .j35 A Q I D E J,
  .j35 A Q I D E L, .j35 A Q I E G L, .j44 A T O R D E, .j44 B I E F D G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F, .j44 B J D I F G
]
private def sp52 : List (OrigSpec) := [
  .j44 B J E F D G, .j44 B J E G D F, .j44 B J E I D F, .j44 B J E I D G, .j44 B J F G D E, .j44 B J F I D E, .j44 B J F I D G, .j44 B J G I D E,
  .j44 B J G I D F, .j35 B J F D E G, .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G, .j35 B J I E F G, .j44 B K E F D G, .j44 B K E G D F,
  .j44 B K E G D J, .j44 B K E I D F, .j44 B K E I D G, .j44 B K E I D J, .j44 B K F G D E, .j44 B K F G D J, .j44 B K F I D G, .j44 B K F I D J,
  .j44 B K G I D E, .j44 B K G I D F, .j44 B K G I D J, .j35 B L E D F I, .j35 B L E D F K, .j35 B L E D G J, .j35 B L E D G K, .j35 B L E D I K
]
private def sp53 : List (OrigSpec) := [
  .j35 B L E D J K, .j35 B L E F J K, .j35 B L E I J K, .j35 B L F D E K, .j35 B L F D G J, .j35 B L F D G K, .j35 B L F D I K, .j35 B L F D J K,
  .j35 B L F I J K, .j35 B L G D E K, .j35 B L G D F K, .j35 B L G D I K, .j35 B L G D J K, .j35 B L I D E K, .j35 B L I D F J, .j35 B L I D F K,
  .j35 B L I D G J, .j35 B L I D G K, .j44 B M D L G J, .j44 B M D L G K, .j44 B M E G D E, .j44 B M E J D F, .j44 B M G K D F, .j44 B M I J D F,
  .j44 B M I K D F, .j44 B M I L D F, .j44 B M I L D K, .j35 B M L I J K, .j44 B O I L D G, .j44 B O I L F J, .j44 B O J K D G, .j44 B Q E I I L
]
private def sp54 : List (OrigSpec) := [
  .j35 B Q D D E L, .j35 B Q E D F G, .j35 B Q E D F L, .j35 B Q E D G I, .j35 B Q E D G L, .j35 B Q E D I K, .j35 B Q E D I L, .j35 B Q E D K L,
  .j35 B Q E F I L, .j35 B Q E G I L, .j35 B Q E G J L, .j35 B Q E G K M, .j35 B Q E J K L, .j35 B Q F D E G, .j35 B Q F D E I, .j35 B Q F D E J,
  .j35 B Q F D E L, .j35 B Q F D G I, .j35 B Q F D I K, .j35 B Q F D I L, .j35 B Q F D I M, .j35 B Q F E I L, .j35 B Q F I J K, .j35 B Q G D E F,
  .j35 B Q G D E I, .j35 B Q G D F I, .j35 B Q G D I L, .j35 B Q G E I L, .j35 B Q I D E F, .j35 B Q I D E G, .j35 B Q I D E J, .j35 B Q I D F G
]
private def sp55 : List (OrigSpec) := [
  .j35 B Q I D F J, .j35 B Q I D G J, .j35 B Q I D I L, .j35 B R L D J K, .j35 B R L E K M, .j35 B R L G J K, .j35 B R Q D E F, .j35 B R Q D E G,
  .j35 B R Q D E K, .j35 B R Q D E L, .j35 B R Q D E M, .j35 B R Q D F I, .j35 B R Q D F K, .j35 B R Q D F L, .j35 B R Q D G I, .j35 B R Q D G K,
  .j35 B R Q D I K, .j35 B R Q D I L, .j35 B R Q D I M, .j35 B R Q D J K, .j35 B R Q D K M, .j35 B R Q E I K, .j35 B R Q E I L, .j35 B R Q E J K,
  .j35 B R Q E K M, .j35 B R Q F I L, .j35 B R Q F J K, .j35 B R Q F K M, .j35 B R Q G I K, .j35 B R Q G I L, .j35 B R Q G I O, .j35 B R Q G J K
]
private def sp56 : List (OrigSpec) := [
  .j35 B R Q G K M, .j35 B R Q G K O, .j35 B R Q G L O, .j35 B R Q I J K, .j44 D J E I F G, .j44 D J F I E G, .j44 D J G I E F, .j44 D K E F G J,
  .j44 D K E G F J, .j44 D K E G G J, .j44 D K E I F G, .j44 D K E I F J, .j44 D K E I G J, .j44 D K F I I J, .j44 D K G I F G, .j44 D K G I F J,
  .j44 D L E F F K, .j44 D L E F G I, .j44 D L E F G J, .j44 D L E F G K, .j44 D L E F J K, .j44 D L E G J K, .j44 D L G I J K, .j35 D L E F G J,
  .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G J K, .j35 D L F I J K
]
private def sp57 : List (OrigSpec) := [
  .j35 D L G F J K, .j35 D L G I J K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I F J K, .j35 D L I G J K, .j35 D L I I J K, .j44 D M E I F K,
  .j44 D M E K F J, .j44 D M E L F G, .j44 D M E L F I, .j44 D M E L F K, .j44 D M E L G J, .j44 D M E L G K, .j44 D M E L I K, .j44 D M E L J K,
  .j44 D M F I G K, .j44 D M F L I K, .j44 D M F L J K, .j44 D M G I E K, .j44 D M G I F J, .j44 D M G I J K, .j44 D M G K F J, .j44 D M G L F K,
  .j44 D M G L I K, .j44 D M I K F J, .j44 D M I L F G, .j44 D M I L F K, .j44 D M I L G J, .j44 D M I L G K, .j44 D M I L J K, .j44 D O E I F J
]
private def sp58 : List (OrigSpec) := [
  .j44 D O E I G J, .j44 D O E I J M, .j44 D O E J F M, .j44 D O E K F M, .j44 D O E K G M, .j44 D O E K J M, .j44 D O F I G M, .j44 D O F I J M,
  .j44 D O F K G M, .j44 D O F K J M, .j44 D O F L G M, .j44 D O F L J M, .j44 D O G I F M, .j44 D O G I J M, .j44 D O G K E G, .j44 D O G K F I,
  .j44 D O G K F M, .j44 D O G K J M, .j44 D O G L F M, .j44 D O I K F M, .j44 D O I K G M, .j44 D O I L F M, .j44 D O I L G M, .j44 D O I L J M,
  .j44 D O I L L M, .j44 D O J K E J, .j44 D O J K F M, .j44 D O J K K M, .j44 D O K M F I, .j44 D O K M F J, .j44 D O K M G J, .j44 D Q E F G I
]
private def sp59 : List (OrigSpec) := [
  .j44 D Q E F I L, .j44 D Q E I G L, .j44 D Q E I I L, .j35 D Q E F G I, .j35 D Q E F I L, .j35 D Q E G I K, .j35 D Q E G I L, .j35 D Q E G J L,
  .j35 D Q E G K L, .j35 D Q E G K M, .j35 D Q E G K O, .j35 D Q E I J K, .j35 D Q E I K M, .j35 D Q E J K L, .j35 D Q E J K M, .j35 D Q E L M O,
  .j35 D Q F G I L, .j35 D Q F G K O, .j35 D Q F I J K, .j44 D R E I K M, .j44 D R E L G M, .j44 D R E L J K, .j44 D R E L J M, .j44 D R E L K M,
  .j44 D R E M I K, .j44 D R E Q G K, .j44 D R E Q J K, .j44 D R E Q K M, .j44 D R F Q I L, .j44 D R F Q I O, .j44 D R F Q J K, .j44 D R F Q K M
]
private def sp60 : List (OrigSpec) := [
  .j44 D R F Q L M, .j44 D R G Q J K, .j44 D R G Q K M, .j44 D R I L J K, .j44 D R I Q G K, .j44 D R I Q J K, .j35 D R L G K O, .j35 D R L I J K,
  .j35 D R Q F G I, .j35 D R Q F I O, .j35 D R Q F K M, .j35 D R Q F K O, .j35 D R Q G I K, .j35 D R Q G J O, .j35 D R Q G K M, .j35 D R Q G K O,
  .j35 D R Q I J K, .j35 D T E I L Q, .j44 E K F G G I, .j44 E K F G I J, .j44 E K F I G J, .j44 E L F I J K, .j35 E L F G I K, .j35 E L F G J K,
  .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K, .j35 E L G I J K, .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K
]
private def sp61 : List (OrigSpec) := [
  .j35 E L J F G K, .j35 E L K F G K, .j44 E M F I J K, .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G L F K, .j44 E M G L J K,
  .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L F I, .j44 E M I L F K, .j44 E M I L G I, .j44 E M I L G J, .j44 E M I L G K, .j44 E M I L J K,
  .j44 E M J L G K, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F I J M,
  .j44 E O F K J M, .j44 E O F L G M, .j44 E O F L J M, .j44 E O F L L M, .j44 E O G I F M, .j44 E O G I J M, .j44 E O G K J M, .j44 E O G L J M
]
private def sp62 : List (OrigSpec) := [
  .j44 E O I L F G, .j44 E O I L F J, .j44 E O I L F M, .j44 E O I L G M, .j44 E O I L J M, .j44 E O I L K M, .j44 E O I L L M, .j44 E O J K G M,
  .j44 E O L M I J, .j35 E O G F I M, .j35 E O L F I M, .j35 E O L G I M, .j35 E O L G J M, .j35 E O L G K M, .j44 E Q F G G L, .j44 E Q F I G L,
  .j35 E Q F F I L, .j35 E Q F G I L, .j35 E Q F G K L, .j35 E Q F G K M, .j35 E Q F G K O, .j35 E Q F I K O, .j35 E Q F J K L, .j35 E Q F J K M,
  .j35 E Q G F I L, .j35 E Q G F I M, .j35 E Q G F K M, .j35 E Q G J K L, .j35 E Q G J K M, .j35 E Q G L M O, .j35 E Q I F G J, .j35 E Q I F G L
]
private def sp63 : List (OrigSpec) := [
  .j35 E Q I F I L, .j35 E Q I F K L, .j35 E Q I F K M, .j35 E Q I G I L, .j35 E Q I G K L, .j35 E Q I G K M, .j35 E Q I J K L, .j35 E Q I J K M,
  .j35 E Q J G I L, .j35 E Q J J K L, .j35 E Q L F G L, .j35 E Q L F I L, .j35 E Q L G I L, .j35 E Q L G K L, .j35 E Q L G K M, .j35 E Q L J K L,
  .j35 E Q M G I L, .j44 E R F I J K, .j44 E R F K L M, .j44 E R F L G K, .j44 E R F L G M, .j44 E R F L J K, .j44 E R F L J M, .j44 E R F L K M,
  .j44 E R F L K O, .j44 E R F L L M, .j44 E R F Q G K, .j44 E R F Q I L, .j44 E R F Q J K, .j44 E R F Q K M, .j44 E R F Q K O, .j44 E R G I K M
]
private def sp64 : List (OrigSpec) := [
  .j44 E R G K J M, .j44 E R G K J O, .j44 E R G L F M, .j44 E R G L J K, .j44 E R G L J M, .j44 E R G L J O, .j44 E R G L K M, .j44 E R G L K O,
  .j44 E R G M I O, .j44 E R G Q F K, .j44 E R G Q F M, .j44 E R G Q I K, .j44 E R G Q I L, .j44 E R G Q I M, .j44 E R G Q I O, .j44 E R G Q J K,
  .j44 E R G Q K M, .j44 E R G Q K O, .j44 E R I J L M, .j44 E R I K F M, .j44 E R I K G M, .j44 E R I L F G, .j44 E R I L F M, .j44 E R I L G K,
  .j44 E R I L G M, .j44 E R I L J K, .j44 E R I L J M, .j44 E R I L K M, .j44 E R I L K O, .j44 E R I Q F G, .j44 E R I Q F K, .j44 E R I Q F M
]
private def sp65 : List (OrigSpec) := [
  .j44 E R I Q G K, .j44 E R I Q G M, .j44 E R I Q J K, .j44 E R I Q K M, .j44 E R I Q K O, .j44 E R I Q L M, .j44 E R J K F G, .j44 E R J L F G,
  .j44 E R J L F M, .j44 E R J Q F G, .j44 E R J Q F M, .j44 E R J Q G K, .j44 E R J Q G M, .j44 E R J Q K M, .j44 E R L M F I, .j44 E R L M G I,
  .j44 E R L M G J, .j44 E R L M G K, .j44 E R L M I K, .j44 E R L M I O, .j44 E R L Q G K, .j44 E R L Q J K, .j44 E R L Q K M, .j44 E R L Q K O,
  .j35 E R F G I M, .j35 E R F G J M, .j35 E R F J K M, .j35 E R G F I L, .j35 E R G F I O, .j35 E R L F I O, .j35 E R L F K M, .j35 E R L G I O
]
private def sp66 : List (OrigSpec) := [
  .j35 E R L G K M, .j35 E R L I K M, .j35 E R Q F G I, .j35 E R Q F G K, .j35 E R Q F G L, .j35 E R Q F G M, .j35 E R Q F I K, .j35 E R Q F I L,
  .j35 E R Q F I M, .j35 E R Q F I O, .j35 E R Q F J K, .j35 E R Q F K M, .j35 E R Q F K O, .j35 E R Q F L M, .j35 E R Q F L O, .j35 E R Q G I K,
  .j35 E R Q G I L, .j35 E R Q G I M, .j35 E R Q G I O, .j35 E R Q G J K, .j35 E R Q G J O, .j35 E R Q G K L, .j35 E R Q G K M, .j35 E R Q G K O,
  .j35 E R Q G L M, .j35 E R Q G L O, .j35 E R Q I J K, .j35 E R Q I K M, .j35 E R Q I K O, .j35 E R Q I M O, .j35 E R Q J K L, .j35 E R Q J K M
]
private def sp67 : List (OrigSpec) := [
  .j35 E R Q K M O, .j35 E R Q L M O, .j44 E S L Q Q R, .j44 E S L R J M, .j44 E S L R K O, .j35 E S Q G I K, .j35 E S Q G J K, .j35 E S Q J K M,
  .j44 E T L Q Q R, .j44 E T L Q R S, .j35 E T F G L Q, .j35 E T F I L Q, .j35 E T F J K Q, .j35 E T F Q R S, .j35 E T G I L Q, .j35 E T G Q R S,
  .j35 E T I F L Q, .j35 E T I G K Q, .j35 E T I G L Q, .j35 E T I J L Q, .j35 E T I Q R S, .j35 E T L I L Q, .j35 E T L J K Q, .j35 E T L Q R S,
  .j35 E T Q F I L, .j35 E T Q F I Q, .j35 E T Q G I L, .j35 E T Q I L Q, .j35 E T Q I L R, .j35 E T Q I R S, .j35 E T Q K O S, .j35 E T Q L M R
]
private def sp68 : List (OrigSpec) := [
  .j35 E T Q L R S, .j35 E T Q M R S, .j44 F L G I G K, .j44 F L G I J K, .j44 F L G J J K, .j35 F L G I J K, .j35 F L I G J K, .j35 F L I I J K,
  .j35 F L J I J K, .j44 F M G I J K, .j44 F M G L J K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j44 F M J L G K, .j35 F M L G J K,
  .j35 F M L I J K, .j44 F O G I J M, .j44 F O G I K M, .j44 F O G K J M, .j44 F O G L J M, .j44 F O I J G M, .j44 F O I K G M, .j44 F O I K J M,
  .j44 F O I L G I, .j44 F O I L G K, .j44 F O I L G M, .j44 F O I L J M, .j44 F O I L K M, .j44 F O I L L M, .j44 F O J K G M, .j44 F O K M G I
]
private def sp69 : List (OrigSpec) := [
  .j44 F O K M G J, .j44 F O K M I J, .j44 F O L M G J, .j35 F O K I J M, .j35 F O L G J M, .j35 F O L I J M, .j44 F Q G I J K, .j35 F Q G G I L,
  .j35 F Q G J K L, .j35 F Q G J K M, .j35 F Q I G I L, .j35 F Q I G K L, .j35 F Q I G K M, .j35 F Q I J K L, .j35 F Q L G I L, .j35 F Q L G J M,
  .j35 F Q L J K L, .j35 F Q M G I L, .j35 F Q M J K L, .j35 F Q O J K L, .j44 F R G L K M, .j44 F R G L M O, .j44 F R G Q I K, .j44 F R G Q I L,
  .j44 F R G Q J K, .j44 F R G Q J M, .j44 F R G Q K M, .j44 F R G Q K O, .j44 F R G Q L M, .j44 F R G Q M O, .j44 F R I K G K, .j44 F R I K J O
]
private def sp70 : List (OrigSpec) := [
  .j44 F R I K M O, .j44 F R I L J K, .j44 F R I L J M, .j44 F R I Q G K, .j44 F R I Q J K, .j44 F R I Q K M, .j44 F R I Q K O, .j44 F R I Q M O,
  .j44 F R J L K M, .j44 F R J L M O, .j44 F R J Q K M, .j44 F R J Q M O, .j44 F R L M G J, .j44 F R L M I J, .j44 F R L Q G K, .j44 F R L Q G O,
  .j44 F R L Q J K, .j44 F R L Q K M, .j44 F R L Q K O, .j35 F R G J K M, .j35 F R L G J M, .j35 F R L I J M, .j35 F R Q G I K, .j35 F R Q G I L,
  .j35 F R Q G I M, .j35 F R Q G I O, .j35 F R Q G J K, .j35 F R Q G J M, .j35 F R Q G K M, .j35 F R Q G K O, .j35 F R Q G L M, .j35 F R Q I J K
]
private def sp71 : List (OrigSpec) := [
  .j35 F R Q I J M, .j35 F R Q I J O, .j35 F R Q I K M, .j35 F R Q I K O, .j35 F R Q I M O, .j35 F R Q J K M, .j35 F R Q K M O, .j35 F R Q L M O,
  .j44 F S I R K O, .j44 F S K R G O, .j44 F S K R I M, .j44 F S K R I O, .j44 F S K R J M, .j44 F S L Q Q R, .j44 F S L R I J, .j35 F S Q G J K,
  .j35 F S Q I J K, .j35 F S Q I Q R, .j35 F S Q L Q R, .j35 F S Q M Q R, .j44 F T L Q Q R, .j44 F T L Q R S, .j35 F T G I L Q, .j35 F T G Q R S,
  .j35 F T I G L Q, .j35 F T I J K Q, .j35 F T I J L Q, .j35 F T I K O R, .j35 F T I Q R S, .j35 F T L I L Q, .j35 F T Q G I L, .j35 F T Q G I Q
]
private def sp72 : List (OrigSpec) := [
  .j35 F T Q I L Q, .j35 F T Q I L R, .j35 F T Q I R S, .j35 F T Q J M R, .j35 F T Q J O R, .j35 F T Q J R S, .j35 F T Q K R S, .j35 F T Q L M R,
  .j35 F T Q L M S, .j35 F T Q L R S, .j35 F T Q Q R S, .j44 G M I L J K, .j44 G O I K J M, .j44 G O I L J M, .j44 G O I L K M, .j44 G O I L L M,
  .j44 G O J K J M, .j44 G O J K K M, .j35 G O L I K M, .j35 G Q I J K L, .j35 G Q L J K L, .j44 G R I K J M, .j44 G R I K K O, .j44 G R I K M O,
  .j44 G R I L J M, .j44 G R I L K M, .j44 G R I L K O, .j44 G R I L M O, .j44 G R I Q J K, .j44 G R I Q K M, .j44 G R I Q K O, .j44 G R I Q M O
]
private def sp73 : List (OrigSpec) := [
  .j44 G R J K K M, .j44 G R J L M O, .j44 G R J Q K L, .j44 G R J Q K M, .j44 G R J Q M O, .j44 G R K L L O, .j44 G R K L M O, .j44 G R L Q K M,
  .j44 G R L Q K O, .j35 G R I J K L, .j35 G R Q I K M, .j35 G R Q I K O, .j35 G R Q J K L, .j35 G R Q J K M, .j35 G R Q J M O, .j35 G R Q K M O,
  .j35 G R Q L M O, .j44 G S I R J O, .j44 G S I R K O, .j44 G S K R I K, .j44 G S L R K O, .j44 G S L R M O, .j35 G S Q J K L, .j35 G S Q L M R,
  .j44 G T K L O R, .j44 G T K L R S, .j44 G T L Q K L, .j44 G T L Q O R, .j44 G T L Q Q R, .j44 G T L Q R S, .j35 G T I J L Q, .j35 G T I K O R
]
private def sp74 : List (OrigSpec) := [
  .j35 G T I Q R S, .j35 G T Q I L Q, .j35 G T Q I L R, .j35 G T Q I R S, .j35 G T Q K O R, .j35 G T Q K R S, .j35 G T Q L M R, .j35 G T Q L R S,
  .j35 G T Q M R S, .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j35 I Q J J K L, .j35 I Q K J K L, .j35 I Q O J K L, .j44 I R K L J K,
  .j44 I R L M J K, .j44 I R L M J M, .j44 I R L M J O, .j44 I R L M K O, .j35 I R L J K L, .j35 I R L J K M, .j35 I R L J M O, .j35 I R L K M O,
  .j35 I R Q J K L, .j35 I R Q J K M, .j35 I R Q J L M, .j35 I R Q J M O, .j35 I R Q K M O, .j44 I S K R J M, .j44 I S K R J O, .j44 I S L M J O
]
private def sp75 : List (OrigSpec) := [
  .j44 I S L R J M, .j44 I S L R J O, .j44 I S L R K M, .j44 I S L R K O, .j44 I S L R M O, .j44 I S M R J O, .j44 I S M R K O, .j44 I S O R J M,
  .j35 I S Q J K M, .j35 I S Q J L R, .j44 I T M R O S, .j44 I T O R L Q, .j35 I T L J O R, .j35 I T L K O R, .j35 I T L K R S, .j35 I T M J O R,
  .j35 I T Q J K L, .j35 I T Q J L R, .j35 I T Q J O R, .j35 I T Q K O R, .j35 I T Q K R S, .j35 I T Q L R S, .j44 J Q K O K L, .j35 J R L K M O,
  .j44 J T L Q O R, .j44 J T M R O S, .j44 K R L M M O, .j44 K R L Q M O, .j44 K S L Q M R, .j44 K S L R M O, .j44 K T L O O R, .j44 K T L Q M R
]
private def sp76 : List (OrigSpec) := [
  .j44 K T L Q M S, .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L R O S, .j44 K T L R R S, .j44 K T M R O S, .j35 K T L M R S,
  .j35 K T Q M O R, .j35 L T Q M O R, .j35 L T Q M O S, .j35 L T Q M R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13)))) (.node (.node (.leaf sp14) (.leaf sp15)) (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18)))))) (.node (.node (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22))) (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))))) (.node (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32)))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37))))))) (.node (.node (.node (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))) (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.node (.leaf sp55) (.leaf sp56)))))) (.node (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.node (.leaf sp60) (.leaf sp61)))) (.node (.node (.leaf sp62) (.leaf sp63)) (.node (.leaf sp64) (.node (.leaf sp65) (.leaf sp66))))) (.node (.node (.node (.leaf sp67) (.leaf sp68)) (.node (.leaf sp69) (.node (.leaf sp70) (.leaf sp71)))) (.node (.node (.leaf sp72) (.leaf sp73)) (.node (.leaf sp74) (.node (.leaf sp75) (.leaf sp76)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N G L Q,N E G K,N D E L],[k A A G,k A A L,k A A O,k A A R,k F J R,k A A M,k G T M,k E M J,k L E J,k A M R,k E F L]), ([N F I L,N F G J,P J M O,P L Q T,N E F J],[k A A I,k A A K,k A A R,k A A S,k E Q O,k K M M,k E E Q,k I K R,k G K F,k F A J,k L B Q,k G B T,k E Q B]),
  ([P D F G,P F G K,P L Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k G T E,k A A M,k G T M,k F I B,k J D J,k J E D,k A G K,k G F F,k G I G,k A I R,k B J R,k A G E,k I Q S]), ([N F I L,N D F G,P K Q T,N B D G,N J K M,P F G J,P G M O],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k D E A,k K L G,k E J M,k K M L,k A A M,k D D T,k A S G,k D T D,k D E J,k A S F,k G T L,k D L F,k F G F,k F M A,k G B O,k L A K,k I E B,k E J T]),
  ([P J K Q,N E F I,P L Q T,N B D G,P K Q T,P G M O,N B F I],[k A A A,k A A I,k A A K,k A A L,k A A R,k G M E,k G S F,k E E J,k I L F,k E G K,k K J O,k F K Q,k D L F,k D L G,k J I G,k G I G]), ([P G J K,P E G J,P L Q T,P D G J],[k A A B,k A A K,k A A R,k J D O,k J M S,k G F F,k B J S,k B J R]),
  ([P F I L,N B D G,P L Q T,P K Q T,P G M O,P J K Q],[k A A R,k G J S,k G O E,k L L T]), ([N G J K,P D F G,P L Q T,P K Q T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L L R,k G T E,k D B B,k E S E,k F A R,k A A M,k B M M,k D E K,k D B A,k G T M,k G T L,k D S E,k F B L,k F D S,k G K Q,k G M E,k G Q Q,k I L M,k I L O,k I B T,k I D G,k J B E,k E F L,k F T L,k G A K,k K K A,k J O R,k F L E,k F B G,k D L A,k L K M,k J I F,k F E R]),
  ([P J M O,P D F G,P L Q T,P F J K,N F I L,N F G J],[k A A B,k A A D,k A A I,k A A K,k A A R,k A A S,k L L Q,k K M M,k J M L,k J M R,k B J S,k G A K,k B J R,k G F F,k A M T,k J D L,k E F F,k D O T,k G Q D,k I B E,k F A J]), ([N F G I,N E F I,P F G T],[k A A D,k A A K,k B L M,k E O T,k B L L,k G D F,k E E J]),
  ([P K M O,P K Q T,N B D G,P L Q T,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k G T E,k L G L,k A G B,k A A M,k D E K,k G T M,k G T L,k L K M,k F I Q,k F K A,k L B Q,k D T R,k E B K,k L M A,k F A Q,k F G F,k L M D,k L M B,k L L S]), ([N G J K,P F L Q,N F L M,P L Q T,N E F I,N B F I,P K Q T,N K M O],[k A A A,k A A K,k A A L,k F F T,k K L T,k D R B,k I L F,k G A A,k E G K,k J O F]),
  ([P A B D,N E F I,P F L Q,P L Q T,P O R T,N E L M,P I K M,P D J K,N A F I],[k A A B,k A A K,k A A L,k A A O,k A A R,k A A S,k I B F,k F J R,k E G E,k K J M,k K K F,k F K Q,k F L K,k E E K,k J D E,k J E R,k G S J,k G A A,k E A I,k I A O]), ([P F I L,P K Q T,N B D G,P O R T,N G I L,P L Q T],[k A A A,k A A B,k A A O,k A A R,k A A S,k D T O,k L M G,k D E A,k B R J,k G B A,k G J S,k G L M,k G O E,k F F J,k F K I,k D D T,k B R I,k A R J,k G R F,k G S O,k B T I,k L M I,k F F G,k L B M,k E O E,k L M J,k D K Q,k D L D,k G G G,k J D R]),
  ([P D G J,P G J K,P L Q T,N D E J],[k L M A,k A M K]), ([P G K O,P A B D,P D G L,P E G L,P L Q T,N G I Q],[k A A G,k A A K,k A A L,k A A O,k A A R,k F J R,k A A M,k L D R,k G T M,k G R B,k L E J,k J J A,k K K B,k F L E])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P G J K,P K Q T,N B D G,P L Q T,P F G I,N F I L],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k D A Q,k G S T,k K L G,k E J M,k E Q O,k K M J,k A G B,k A A M,k D F K,k G R L,k D F D,k D A O,k B T S,k G T M,k D F J,k L B M,k L M G,k G T O,k E A E,k E B O,k E T R,k E T K,k F J L,k G E Q,k D J I,k L M L,k D L D,k F K L,k F L I,k E E D,k E G S,k G M K,k B L B,k L M M,k B L D,k E A B,k F L O,k J J K,k F B G,k J M Q,k L L R,k G A K,k D T A,k I B A]), ([P A B D,P J K M,N E L M,P L Q T,P J K Q,P K Q T],[k A A A,k A A K,k A A L,k A A R,k A A S,k G B O,k G Q Q,k I E A,k E G K,k J O S,k K K G,k G A K,k F L K,k I D D,k J E S,k E A O]),
  ([P K Q T,N B D G,P L Q T,P F G I,P O R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k G T E,k D K L,k G R L,k D E K,k G T M,k F F J,k L M G,k L M K,k G T L,k F E K,k F I B,k F K I,k L M O,k G L A,k G R F,k D B B,k F F T,k F G F,k L M D,k D B A,k I Q M,k J Q G,k K L Q,k L M Q,k E I R,k B S B,k E K A,k E Q T,k D K Q,k B S A,k I L L,k I L B,k E E T,k G J E,k J M Q,k J O M,k J O S,k D M O,k E K E,k E G K,k I O S,k I B R,k F Q F]), ([N E I L,N B I J,P L Q T,N K M O,P B D F,P J K M,N F I J,P F G K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k G T E,k A A M,k J O S,k G T M,k E G K,k F E K,k F I B,k I L F,k J M Q,k G J S,k K L Q,k B S B,k E Q T,k B S A,k I L L,k D M O,k E E T,k I B R,k J O M,k F Q F,k E K E,k I O S]),
  ([P J K M,N F L M,P L Q T,P B D F,N K M O,P F G K,P D G K,N A B D,N A L M,N E L M,N B L M,N D L M],[k A A A,k A A L,k A A R,k A A S,k I G B,k I Q M,k J Q G,k K L T,k L M S,k B J S,k G A K,k G J E,k B J R,k A E O,k D M A,k I L B,k D R Q,k F O E,k E K A,k J O F,k K L Q,k A J D,k G O E,k E B B]), ([N K M O,P B D F,P D G J,P L Q T,P F G K,P D G K,N A B D,P L M O,P O R T],[k A A B,k A A K,k A A O,k F K I,k G B S,k G L A,k G M I,k G R F,k G S O,k L M T,k E T K,k F F T,k G E Q,k L M L]),
  ([P D I L,N A B D,P L Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A M,k B D A,k G I G,k G M G,k A G E,k D L G,k E D B,k J D Q,k B J R,k G F F]), ([N A B D,N B D G,P L M O,P O R T,P L Q T],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k D L D,k D L E,k D L F,k L O B,k G T E,k D K L,k J F Q,k J I G,k G T M,k F I Q,k F I B,k L K M,k F B G,k J E D,k L O A,k D K Q]),
  ([P J K M,N J M O,P A B D,P L Q T,N E L M,N A L M],[k A A A,k A A K,k A A L,k A A R,k A A S,k I G B,k J Q G,k I E A,k E G K,k J O S,k G A K,k K K F,k I D D,k F L K,k E A O,k J E S]), ([P F G J,N E L M,P L Q T,P O R T,P A B D,P I K M,P D J K,P G J R,P G J K],[k A A B,k A A R,k K L G,k B R J,k G B A,k G O E,k B R I,k L M J]),
  ([N K M O,N B D F,N B D G,P F G I,P L Q T,P O R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k D E A,k G T E,k A G B,k D G D,k D K L,k F K I,k D F K,k G R L,k D F D,k D D T,k G T M,k D F J,k B T Q,k F F J,k G T O,k B T I,k E T R,k B T O,k G B S,k G R F,k L O D,k F F G,k E A D,k E B M,k F L I,k L O E,k E O E,k F F T,k F J L,k A Q F,k L M L,k D T T,k L O F,k D T A,k G L F,k L L R,k L M M,k F B G,k E A B,k E B L,k J E Q,k J T R,k F L J]), ([P J L Q,P E J L,P F G J,P D F G,P A B D,P L Q T],[k A A A,k A A B,k A A K,k K K D,k D E A,k F L E,k G Q R,k J B E]),
  ([P G J L,P D F G,P L Q T,P F G J,P A B D,P E F G],[k A A K,k A A R,k J D I,k J M O,k F L K,k K K F]), ([N F G K,P F G J,P A B D,N J L M,P L Q T,N G K O,N G K M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k E I R,k E Q E,k D E A,k A A M,k L O J,k G T M,k F G I,k G B Q,k L O I,k I E A,k E G M]),
  ([N B D F,N B D G,P L Q T,P O R T,P F G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L M R,k L O G,k G T E,k L G K,k A G A,k A G B,k D K L,k F J I,k F J R,k G R L,k D G E,k L L J,k D I G,k G T M,k L B R,k D F O,k F I Q,k F K A,k L O D,k F I B,k E A A,k L B Q,k G M A,k J D D,k D T R,k E B K,k G O Q,k L M A,k D T K,k D A T,k F A Q,k F G R,k L O K,k L L R,k D T D,k K M L,k A S S,k B F B,k G L M,k F T L,k K K F,k D T E,k F L K,k G S I,k J D Q,k D Q K]), ([P F I L,P B D I,P D G K,P L Q T,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A R,k A A S,k G T E,k B R J,k G B A,k G O E,k G S K,k B R I,k I B F,k I A O,k F I B,k E G E,k G A A,k K J M,k J D D,k F K Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N F I L,P F G K,P O R T,P L Q T,P A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k G T E,k E J M,k E Q O,k D K L,k F J R,k F M A,k I B A,k F K L,k G T M,k L A M,k G A K,k F E K,k F I B,k E E T,k F M B,k J M Q,k J O M,k E E G,k E K E,k K M L,k L K M,k F I Q]), ([P F G K,P B D F,P L M O,P O R T,P L Q T,N G I K,N B D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L O D,k G T E,k D K L,k F J I,k F J R,k L O O,k G T M,k G R S,k G B A,k G O E,k L A Q,k F I B,k E A B,k I B F,k F M E,k L O M,k E G E,k J D S,k E A J,k K J M,k E A F,k F T L,k F K Q,k E E J,k E E K,k J D D,k G S J,k G O Q,k D Q L,k B S I,k K O F,k J F A,k F K A,k F F G,k L K M]),
  ([N B D G,P L Q T,P O R T,P F G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k L O L,k D E A,k A G B,k D K L,k F J R,k G R L,k A G L,k D D T,k G T M,k B T Q,k F F J,k B T I,k B T O,k L O D,k L O Q,k E B M,k E D K,k E D J,k L E J,k G M S,k K J L,k E E E,k F K Q]), ([P A B D,P L Q T,N G I L,P O R T,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A B E,k G T E,k D S L,k E L F,k E S B,k A B A,k D F Q,k D K L,k F J R,k F F J,k A B Q,k F M I,k I B B,k I B G,k F K R,k G T M,k D G R,k F Q F,k L F S,k G A K,k G B A,k F I B,k I Q O,k E F L,k E G E,k E Q M,k K M Q,k F M J,k E M L,k F M T,k J O R,k F L E,k F K L,k E M E,k E F A,k D G E,k L K M,k K J T,k F K A,k K R S,k L B Q,k E E I,k E B K,k J M Q,k J M S,k L O K,k F A Q]),
  ([N B D F,N J K M,N K L Q,N D I L,N A B D],[k A A B,k A A G,k A A I,k A A O,k A A R,k D K S,k D L A,k A A M,k J E E,k J I F,k G T M,k F D O,k F E R,k L K M]), ([N M O R,P B D F,P L Q T,P F J L,N D E F,N F I L,P D F G,N F G J,N G I L,N E I L],[k A A B,k A A I,k A A L,k A A O,k A A R,k A A S,k E S B,k F A R,k F E R,k F K A,k J M S,k L B M,k J R B,k L B Q,k L M E,k D M T,k E F J,k E J T,k I A S,k I O R,k F Q F]),
  ([N F G J,N G K O,P L Q T,N D E F,N E I L,N F G K,P F G I,N D I L,N A B D],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k E E D,k B O K,k E I R,k G T E,k D F Q,k F A R,k A A M,k G R L,k B D M,k B O J,k F A T,k G T M,k E S A,k L B M,k G O E,k E E T,k F E K,k L O T,k J O M,k G F K,k L F R,k F E B,k L Q A,k L K M,k E K E,k F B G,k F D O,k I O S,k J O R,k J M R,k F Q F,k E F L,k D M R,k I A S]), ([N G K O,N E I L,N F G K,N D I L,N A B D,P L Q T,N D E F,P F G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k E I R,k E Q E,k L Q B,k D E A,k G T E,k A A M,k B D S,k J E B,k G T M,k B D Q,k F G I,k G K R,k I L M,k I L O,k E F L,k L O T,k J O R,k D G E,k F B G]),
  ([P G K O,P E F G,P F G I,P L Q T,P O R T],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k L O R,k G T E,k D B A,k D K L,k F J R,k G M J,k D B B,k G T M,k L F S,k B T Q,k L O S,k L B M,k L E J,k B T O,k L O B,k G M S,k L O T,k E I T,k G F K]), ([N D E F,N F G K,P L Q T,P F G I,P O R T],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k E E E,k L O R,k G T E,k F B F,k D K L,k G R L,k D F D,k L Q E,k G T M,k L O S,k G T O,k B O K,k D S E,k E I R,k L O B,k B O J,k L Q D,k A O O,k G A K,k G J E,k E I E,k I B E,k I A K,k I K O,k D Q B,k F O E,k L O T,k J F M,k I M R,k L B M,k F E O,k D Q I,k E L O,k G Q O,k I D F]),
  ([N F G K,P L Q T,P O R T,P F G I],[k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k L O R,k L Q F,k D K L,k F J R,k D F K,k G R L,k G B T,k G T M,k D F J,k B T Q,k E L E,k E S A,k E Q E,k B T O,k G G Q,k L E J,k L F S,k E Q F,k L D R,k G E E,k L A J,k G S M,k E F M,k G D J,k J R S]), ([N D E G,N E G J,P D E F,P B D G,N G I L,N E I L,P L Q T,N G K O],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k D O A,k E F I,k E F J,k E F L,k G T E,k E G F,k A A M,k D A O,k L B Q,k J O R,k G T M,k F K A,k L K M,k E M E,k I O F,k I Q A,k F Q F,k I A R,k B F A,k E Q M,k E R K,k G J S,k F O L,k I A L]),
  ([P G J K,N E I L,P F G K,P D E F,P B D G,N G I L,P L Q T,N G K O],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k B M L,k D A Q,k G S T,k J M S,k E S B,k A A M,k G D K,k D A O,k L Q I,k G T M,k G E G,k I K Q,k G J S,k K L G,k K L O,k L L Q,k E S J,k F K A,k L K M]), ([P D E G,P E G J,P L Q T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k D E A,k G E F,k I L M,k A A M,k G K R,k G T M,k F G I]),
  ([P E F I,P D G J,N J L M,P B D G,P L Q T,P D E F,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k F Q T,k I A R,k A A M,k F Q D,k F Q F,k G T M,k I L L,k I O T,k E R A,k F G I,k L A L]), ([N E I L,P D E F,P L Q T,P B D G,N J K M,P F G K,N G I L,N G K O],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k L Q J,k D E A,k D F O,k G T E,k E G F,k A A M,k E L M,k E S D,k F F T,k G T M,k L Q K,k L K M,k F I Q,k J R D,k D O E,k L Q L,k B F A,k E Q M,k E R K,k G J S,k I A L,k I L G,k F O L,k G S G,k I O E,k F G I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D E F,N J K M,P B D G,P L Q T,N G I L,N G K O,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k L Q M,k G T E,k D S L,k A A M,k D F D,k B J S,k G A K,k G E L,k G J E,k G Q T,k G T O,k B J R,k A E K,k A K T,k F I B,k F J L,k G F F,k D R K,k E J L,k A L Q,k L A T,k J M J,k G E A,k D M A,k I L D,k J S D,k F O E,k E L M,k I M R,k J M I,k E M E,k D R I,k L K M,k L B Q,k F K A]), ([N E G J,P E L Q,P L Q T,P F G K,N D E F,P O R T,P B D G,N G I L,N B E G],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k D L S,k E B J,k E B K,k G T E,k E L F,k D K L,k F F J,k F O E,k D A O,k L B Q,k G R G,k I M R,k F K A,k G S O,k L K M,k E F A,k E M E,k A J D,k K L O,k I K M,k G O E]),
  ([N E F I,P E G J,N J K M,N D E F,P L Q T,P B D G,P D G I,P E I L],[k A A A,k A A B,k A A G,k A A R,k E E J,k E E O,k I K M,k D E A,k G Q T,k B R I,k G S G,k G I R,k F G I,k J M I,k J D B,k E L M]), ([N G J K,N B E I,P D F I,P E L Q,P L Q T,N D F G,P B D G,N F I J,P O R T,N J K M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k E L M,k F F T,k D E A,k G T E,k E D A,k D B B,k I L D,k G Q T,k F G R,k G Q R,k L K M,k G Q S,k F G I,k F I Q,k I M Q,k K M F,k F O E,k D O Q,k I A I]),
  ([P E I L,N J K M,P L Q T,N G I L,P O R T,P B D G,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k L L R,k G T E,k E D S,k E L F,k F J R,k B J S,k G J E,k G Q T,k G R S,k B J R,k A J F,k F I B,k L Q O,k L Q Q,k L Q R,k G O A,k G O E,k E J L,k K L O,k L Q S,k K L G,k D O O,k E I L,k I A I,k L B Q,k F O E,k F K A,k I M R,k L K M,k E M E]), ([N J K M,P L Q T,P F G K,N G I L,P O R T,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k L L R,k L Q T,k G T E,k D K L,k F J R,k A G R,k E G E,k G T M,k G R S,k F I B,k L Q M,k J M Q,k A L A,k E E D,k E E G,k G F S,k K L G,k K M L,k F F T,k F I Q,k L K M]),
  ([P L Q T,P F G I,P O R T],[k A A A,k A A L,k A A O,k A A R,k A A S,k L O R,k L Q G,k G R L,k L L R,k F F J,k L R A,k A G R,k D G B,k D G E,k L B M,k F K A,k E L O,k G L A,k G R F,k G S O,k I Q M,k J Q G,k K L T,k I L D,k L M S,k G J E]), ([P F I L,P D G J,P B D G,P K L Q,P B D F,P E F I],[k A A A,k A A B,k A A L,k A A R,k G M D,k G F S,k G I M,k A S K,k I K T,k E K A,k G O L]),
  ([N G J K,P B D G,N L Q T,P O R T,P E I L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k D E A,k L G K,k D B B,k E L O,k F A R,k F G D,k G E L,k D F E,k B J E,k B T D,k F G R,k B A D,k L K R,k L L A,k F F Q,k L K J,k G G M,k D J R,k G Q M,k G S D,k D G S,k G E R,k F F J,k E F T,k I L D,k J B E,k I L G,k G G T,k E G K,k L L K,k L K B,k F O A,k G J F,k A G R,k G J T,k G J I,k D J D,k F G L,k F I Q,k D M B,k L I F,k J Q I,k L R D,k E J L,k K M L,k G F T,k D O Q,k K O Q,k I B M,k E J T]), ([N G I L,P J M O,N D E I,N E G J],[k A A I,k E L F,k L B Q,k A M E,k E F J]),
  ([P G I L,N F G J,P E F Q,P O R T,P F G I,P B D G],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A R,k L R B,k D E A,k F J R,k G G M,k G M J,k D D T,k L L A,k E E D,k G R I,k G E A,k E L B,k L A R,k L J Q]), ([P B D G,P E I L,P F G I,P O R T],[k A A A,k A A B,k A A K,k A A L,k A A O,k A A R,k A A S,k L R B,k F J R,k G E L,k L R E,k L L A,k G M D,k G Q I,k G R R,k A O E,k E G K,k J S G,k L R G,k F F J,k L R F,k L L K,k F K A]),
  ([N D F I,N A E F,P E Q T,P K L Q,N B D G,N F I O,P G M O],[k A A A,k A A B,k A A K,k A A L,k J G G,k G M D,k D L F,k A S K,k F L O,k E K A,k J J Q,k G O L,k E A O,k I D A]), ([P F I L,P E Q T,N D F G,P K L Q,N B D G,P G M O,P I O R,P O R T,P E F Q,P I Q T,P I L T],[k A A A,k A A B,k A A K,k A A R,k B R L,k G S D,k B R O,k G E A,k E E J,k F T Q,k G O I,k L R J,k G F S,k J J E,k D K Q,k F L O]),
  ([N G I L,N B D G,P O R T,P E I L,N L Q T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k B T T,k D K L,k F J R,k B J S,k G E L,k F F J,k F F Q,k L L A,k G R B,k L L K,k G M D,k G Q M,k D J D,k F I Q,k F K A,k A O E,k E F T,k L I K,k L R F,k E G K,k G Q I,k G A L,k J S G,k D B B,k F A Q,k F G R,k J B E,k L J O,k L K B,k B J T,k B K B,k L R K,k E J L,k K M L,k K M M,k A K T,k A S G,k D T D,k E E Q,k A S F,k G O L,k D L F,k E J T,k I D S]), ([N G J K,P E F Q,P O R T,N B D G,P F G I,P G I L,P I J R,P I J O],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L O R,k B M D,k B T A,k D T M,k A G B,k D B B,k F G D,k F G E,k D K L,k G L E,k B M A,k B T J,k J J G,k E B I,k B T D,k F G R,k L L A,k F F Q,k G S I,k L I B,k L J O,k L J S,k L K B,k L L M,k D A F,k K K L,k L A R,k D A J,k F L O,k L R K,k G E A,k D K Q,k D D R,k F I Q,k E E J,k G F S,k D K F,k L L K,k G O B,k D F B,k E J J,k E J O,k L J G,k G O G])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P E I L,P F G I,P O R T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k L R B,k L R I,k F J R,k G E L,k A G B,k L R L,k L L A,k E B I,k G M J,k G Q M,k J S A,k E F T,k E G A,k L R M,k G L T,k G R R,k D L D,k E E D,k F K O]), ([P A B D,P K L Q,P D E I],[k A A A,k A A B,k A A K,k A A L,k G B K,k F L D,k I E A,k J T G,k E G K]),
  ([N B D G,N E G M,N A B D],[k A A K,k D L F,k A G B,k A O B,k I Q E]), ([P D E F,P E F Q,P O R T,N G J M,P F G I],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L R B,k L R O,k F K O,k G B T,k G E A,k F J R,k E T B,k E Q B,k L L A,k L L K,k G K L,k G R R,k G S D,k F I Q,k I L L,k D B B,k E L O,k J R D,k E Q T,k F G R,k L R R,k G K A,k K O Q,k L B E,k I L G,k G D I,k D M J,k E Q M,k F O I]),
  ([N G J K,P G L Q,P O R T,P E F G,N E I L,N G L M,P B D F,N B I J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A S,k E G F,k J Q T,k D B B,k F A R,k J O K,k F D B,k D B A,k G D A,k I L O,k D O Q,k E I R,k E I T,k A D D,k J M Q,k J S S,k L F J,k F S F,k L J T]), ([N D E F,P F G I,P O R T],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A R,k A A S,k L R B,k L R O,k F J R,k B J O,k E G E,k E T B,k L L A,k E T I,k A L A,k A L D,k L L K,k G K L,k L R Q,k G R O,k A R L,k G L O,k B D K,k F E R,k F I Q,k F K A,k B T S,k B R E,k J R B,k J R D,k D D K,k E F B,k A M A,k D M T,k L R R,k B F B,k A L S,k G G M,k K M L,k D L A,k L B Q,k E E G,k J Q T,k F D B,k L F M,k L R T,k G Q I,k L D D,k E F J,k F R O]),
  ([N F G J,P F G I,P O R T],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L R B,k L R O,k L S A,k F A R,k F J R,k E G E,k E T B,k G B T,k L L A,k L L K,k E Q B,k G L T,k L R Q,k F K A,k D L D,k D G B,k L B Q,k G J L,k L R G,k I L E,k J S G,k E G J]), ([P F G I,P O R T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L R B,k L R O,k L S A,k L S B,k F J R,k E G E,k E T B,k L L A,k L L K,k G K L,k G R R,k G S D,k L R Q,k F I Q,k F K A,k I L L,k E L O,k E S E,k J R D,k D G B,k L B T,k E Q T,k I L M,k L R R,k L R S,k G K A,k K O Q,k D O E,k I L G,k J S G,k B F L,k E G J,k E Q M,k I B O,k F O I]),
  ([N D E F,P D E I,P K L Q,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k A L D,k L R Q,k L S A,k G T E,k D K L,k F J R,k G E L,k B L M,k F A D,k F A J,k E T B,k J O L,k F A R,k D A D,k L L K,k B R B,k G K G,k G S S,k D J D,k F E R,k F K A,k E F A,k L I K,k J R B,k B F B,k A M A,k D M T,k K M M,k A L S,k E E Q,k D L A,k G O L,k J R A,k E J T,k F E I,k I L J,k L K B,k F O O,k F S F,k I B Q,k J T G,k E G J]), ([P D E I,P K L Q,P O R T],[k A A A,k A A B,k A A D,k A A K,k A A L,k L S D,k L S E,k G K L,k E O T,k I L L,k G D E,k E Q T,k K O J]),
  ([P D E F,P K L Q,P E F G],[k A A A,k A A B,k A A K,k A A L,k G K L,k G D E,k I L L,k K O J,k E Q T]), ([N A B D,P F M O,N G I O,P G I L,N B D F,N D G J],[k A A R,k D L A,k D L D,k J G O,k G G M]),
  ([P A B D,N A E G,N E G J,P K L Q,P E Q T],[k A A B,k A A K,k A A L,k I D B,k F L O,k E A O,k J J Q]), ([N F J K,P K L Q,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A R,k A A S,k L S D,k L S F,k B Q F,k G M D,k G Q M,k G S D,k G T E,k B S B,k E K A,k F D R,k D K L,k B L M,k F A D,k F A J,k E G E,k F D E,k A O E,k D O F,k B Q K,k F E I,k F A R,k E G K,k F D M,k L I B,k L J O,k L K B,k G L T,k G Q I,k J S M,k L L M,k B J T,k D A F,k B K B,k D A M,k F S B,k E F F,k G A B,k G I S,k G O S,k G Q F,k L S J,k I L A,k F A G,k D L D,k L S I,k L J G,k G G M,k F E R,k D K G,k L L K,k D K F,k D F B,k G Q E,k E L I]),
  ([P B D F,P K L Q,P O R T],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A R,k A A S,k L S D,k L S K,k D E A,k D F S,k G S D,k G T E,k L G R,k F J R,k D S A,k E I J,k E O T,k F A J,k B R R,k G O L,k K O J,k D D T,k K O G,k L S G,k B R Q,k G F Q,k B T G,k D A B,k D A K,k E E J,k E E Q,k G G D,k L G E,k G A S,k G F M,k G F O,k G O B,k K M D,k B O J,k F K A,k D Q B,k D K G,k L L K,k D K F,k F B O,k F D I,k L G G,k F T A,k L I D,k E J J]), ([P K L Q,P O R T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k L S D,k L S K,k L S L,k D E A,k G S D,k F J R,k E O T,k G K A,k G L Q,k K O J,k K O Q,k A F S,k D D T,k A I E,k D K S,k B E Q,k E B B,k E A O,k B E O,k J J Q,k F K T,k F L O,k E F F,k K K K,k G O S,k L K D,k F A G])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P A B D,P L Q T,P D E G,N A G I],[k A A K,k A A R,k A A S,k F L A,k I B J,k K J R,k E G E]), ([N B D F,N E G Q,P E J K,N D I L,N K L Q,N A B D],[k A A G,k A A O,k A A R,k A A S,k D K T,k L O T,k A A M,k D F D,k J F M,k J S O,k G T O,k F E O]),
  ([P J K M,P O R T],[k A A A,k A A D,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L S D,k L S M,k L G L,k F J R,k F A J,k F K I,k L L A,k D A D,k G B G,k G K F,k G Q D,k D A B,k I L I,k D R G,k E F F,k E G K,k G A G,k L S O,k J O I,k L O B,k G T B,k E M S]), ([N D E F,N E F K,N I Q R,P L Q T,P B D F,N F I J],[k A A L,k A A O,k A A R,k A A S,k E E T,k E E J,k F J R,k D F K,k G O E,k K R G,k D F J,k E J L,k G F T]),
  ([P D E F,P L Q T,N B G I,P E F G],[k A A K,k A A R,k A A S,k G D F,k I K R,k L A G,k E Q M]), ([P O R T],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k L S D,k L S M,k L S R,k D K L,k F J R,k D F D,k B L M,k E I J,k E O T,k F A J,k G T M,k L L A,k G T O,k B L L,k D A D,k F E K,k G B G,k G K F,k G Q D,k L G A,k F J L,k D A B,k G S S,k D M K,k L S T,k E F F,k F Q A,k E E J,k G E K,k L S O,k G O E,k L O B,k L O T,k I L J,k I O L,k L S S,k E J T,k J S L,k L M E,k E K E,k F K A,k L K M]),
  ([N B G I,N K M O,P K M Q,P B D F,N D E F,P L Q T,N F I J,P B D I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k G T E,k D M K,k E D S,k A A M,k D A D,k G Q D,k G S R,k L G A,k D A B,k G S S,k E F F,k F E K,k F Q A,k L S S,k G E K,k I O L,k J S L,k E K E]), ([P I Q R,P E F K,P B D F,P F K L,N K M O,P K M Q],[k A A G,k A A O,k A A R,k A A M,k G K T,k G R B,k A K K,k J T B,k I O S,k E K E]),
  ([N D F K,P E F K,P E F G,P B D G,P L Q T,N G K O,P L M R,P D F I,P F G I,N J K M,N F I Q,N I Q R,N K M O],[k A A B,k A A G,k A A O,k A A R,k A A S,k E K E,k F F T,k F I L,k A A M,k D F D,k J O M,k D A Q,k K R G,k G T O,k B J S,k G A K,k G J E,k D A O,k D Q B,k F J L,k B J R,k I A I,k I B E,k F O E,k E I R,k I M R,k G M Q,k E M E]), ([P E I L,P B E L,N F G J,P L Q T,P D F I,P F G I,P B D F],[k A A R,k B J S,k G J E,k B J R,k I K O,k F O E,k D O O,k I A I]),
  ([P E F K,P F G I,N A B D,P L Q T,N D E F,N D I L,P E F G,P D F I,P B D F,P L M R,N J K M,N K M O,N G I Q],[k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k F D O,k F F T,k F J R,k A A M,k D F K,k D F D,k B R R,k D A Q,k G M L,k J E F,k D F J,k G T O,k B R Q,k D A O,k D L D,k G F T,k F J L,k L T D,k L D R,k L T E,k I M O,k L T F,k J M Q,k L Q B]), ([N K M O,P E F G,P L Q T,P B D F,N F L M,N A B D,N D E F,N F I J,P D F I,P L M R,N J K M,P L M O,P B D I],[k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k L O B,k F F T,k F J R,k A A M,k D F K,k D F D,k J E F,k G T M,k D F J,k G T O,k D L D,k F J L,k L T B,k G K F,k E L E,k F A J,k L B S,k G G Q,k L T G,k B E A,k E E T,k K S B,k G G G,k A L O,k D Q D,k L L O,k D D Q,k G M S,k D D O,k E I T,k F S R,k F S T,k L F T,k K Q M]),
  ([P I Q R,P K M O,P B D F,N D I L,N A B D,N D E F,P L Q T,P E F J,P E F G,P E F K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k D E A,k G T E,k L G L,k D K J,k A A M,k D E F,k D F O,k F J Q,k G B R,k G K T,k G R B,k G S S,k G T M,k D I T,k A F L,k A K K,k B J S,k D A D,k F E K,k F I B,k J T B,k J M R,k F A J,k L B R,k I O S,k J M Q,k E J T,k D Q A,k E I Q,k I O R,k F S R,k I E G,k F E B,k F A S,k L F R]), ([N F G I,P J M O,P L Q T,N F I L,P B D F],[k A A D,k A A I,k A A L,k A A R,k B L M,k E I J,k F A K,k D G B,k L M E,k G K F,k E J T,k I L J]),
  ([P D F G,N G K O,P L Q T,N D I L,N A B D,N D E F,P F G I,P B D F],[k A A R,k L L R,k I K O,k L Q D,k G J E]), ([P E F G,N J K M,N F I L,N A B D,N D E F,P B D F,P L Q T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k L O B,k D E A,k G T E,k K L I,k E J M,k F J R,k A A M,k D F K,k B R D,k F D I,k F D J,k D L I,k G T M,k D F J,k B R B,k F I B,k L T I,k K M O,k L K M,k E E S,k F I Q,k F K A,k J I G,k K M L,k K M M,k L T K,k D L F,k E E Q,k G M J,k G M K,k L T J,k L B Q,k L B R,k L D R,k L T L,k D O Q,k E I L,k E I Q,k G M L,k J M Q,k E L M,k A O O,k G J E,k E I E,k I A I,k I L D,k F O E,k G Q R,k I M Q,k F G I])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N J K M,N A B D,N D E F,N F I L,P B D F,P L Q T],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k L T M,k G T E,k A A M,k E E D,k E E G,k G T M,k K L G,k K M L,k F F T,k F I Q,k L K M]), ([N A B D,N F I L,P B D F,P L Q T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k L O B,k L T O,k K L I,k A A M,k D F D,k D G E,k K L Q,k G T O,k E K A,k I L J,k G K F,k F A J,k L B M,k D B B,k D B A,k L T L,k E I R,k K L O,k F I I,k G K M,k G Q O,k L M S,k I L B,k G J E]),
  ([N F I L,N D E F,P L Q T,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L T Q,k G T E,k B R F,k E J M,k F J R,k A A M,k F D I,k A B A,k B R E,k I B A,k I B K,k G T M,k E F B,k G A K,k G B G,k F E K,k F I B,k E G E,k E S A,k F A J,k L B S,k F M B,k F L E,k F K R,k F L Q,k K J T,k E F M,k K S B,k K K B,k E E T,k L E J,k F M R,k J O M,k E I R,k E K E,k J M Q,k L K M,k E B A,k F I Q,k K M L]), ([P A B D,N G K O,P L Q T,N D E F,P B D F],[k A A A,k A A B,k A A G,k A A O,k A A R,k A A S,k L T A,k G T Q,k L T R,k G T E,k F I L,k A A M,k D F D,k L J M,k B R J,k F L S,k G O E,k G S K,k L A G,k L A Q,k L A T,k G T O,k B R I,k G S M,k A L A,k E E J,k E E K,k F I B,k L M F,k F M E,k F M F,k E G E,k E G I,k G R L,k J D S,k A M B,k G A K,k B J R,k B T F,k E D R,k E L E,k F F K,k I B B,k E A B,k J D D,k L O M,k B G D,k G A A,k E A F,k E A G,k E A J,k E A L,k G O R,k I A Q,k F T L,k J M A,k B B T,k J K Q,k J K T,k K S T,k K T A,k K T D,k D M L,k I K L,k F M Q,k D Q L,k A F R,k I Q D,k A F Q,k F I I,k I G D,k J J O,k F K A,k F F G,k L K M]),
  ([P K M O,N A B D,N E F I,P L Q T,N D E F,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k L O B,k A L D,k E E L,k G T E,k E L F,k L G L,k E G E,k G S K,k L K M,k F I Q,k F K A,k J I G,k L R F,k D L F,k L Q R]), ([N J K M,N A B D,P D G I,P L Q T,P F L Q,N E F I,N D E F,N D E J,N K M O],[k A A B,k L O B,k E O E,k F F T,k J D E,k J E F,k G I R,k D L D,k I K M]),
  ([N A B D,N D E F,N G I L,P L Q T,P F L Q,N E F I,N D E J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k E E J,k E E L,k L T T,k D E A,k E L F,k D K J,k F F J,k G S K,k G S G,k M A A,k F K G,k F G I,k K L T,k L B M,k G O O,k E L O,k J D B]), ([N D E F,P B D F,P L Q T],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k L T R,k D E A,k F J R,k A A M,k B R J,k G O E,k L A G,k B Q I,k B R I,k G S M,k E E K,k L M F,k G G G,k B L O,k G R L,k A T F,k E L E,k A L F,k M A B,k L T S,k K S Q,k L D R,k G O R,k J I S]),
  ([P A B D,P D E F,P L Q T],[k A A K,k A A R,k A A S,k F K L,k F K Q,k E Q M,k K J M,k G B A,k E G E,k I B F]), ([P J K M,N E I L,N K M O,P B D F,P L Q T,P F G K,P K M Q],[k A A A,k G K M,k G S E,k L M S]),
  ([N E I L,N K M O,N G I L,P L Q T,P B D F,N D F G,N D E G,N I Q R,P E G Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M A D,k E G F,k F J R,k A A M,k D F K,k D F D,k M A E,k D F J,k G T O,k L O B,k G E O,k B G S,k L D R,k E F L,k E I R,k J O R,k F I I,k M A F,k F F T,k L Q M,k J E F,k D L D]), ([N B D G,P E J K,N E F Q,N K M O,N D I L,N D F L,N A B D],[k A A B,k A A G,k A A O,k A A R,k A A S,k D L D,k D L E,k A A M,k D F D,k J D R,k J F Q,k G T O,k F F T,k F I I,k J S I]),
  ([N K M O,N G I L,P L Q T,N D F G,N I Q R,N E I J,N E F Q,N D F L,P B D F,N D E G,P E G Q],[k A A I,k A A L,k A A O,k A A R,k A A S,k M A D,k B E M,k M A G,k D S L,k E L F,k F J R,k D F K,k M A E,k G A K,k G J E,k D F J,k L O B,k A E K,k A E Q,k A E B,k D R Q,k M A I,k G G Q,k I L D,k L D R,k E L O,k D S E,k L B M,k L Q O]), ([N E F I,P B D F,P L Q T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M A D,k G T E,k E Q O,k D K J,k A A M,k M A E,k B R J,k G B A,k G F S,k G J S,k G S K,k L A G,k L A Q,k L A T,k F J Q,k L O B,k G S M,k L M F,k G D R,k G E A,k A S R,k A F D,k A R O,k B M E,k G R L,k J M J,k G S B,k E S A,k I K Q,k E F R,k M A J,k D G E,k L B R,k L K M,k D S D,k E F K,k F I Q,k J S E,k J I G,k L Q O,k D L F]),
  ([N J K M,N E I L,P L Q T,P D E F,N G I L,N G K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k M A E,k G T E,k F A K,k A A M,k L O B,k G B T,k G T M,k E Q E,k L Q M,k D L D,k D L F,k J E F,k J I G,k F F T,k F I Q,k L K M]), ([P B D F,P L Q T],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M A D,k M A K,k F J R,k A A M,k D F D,k A L B,k G D G,k G D J,k I K R,k G T M,k G T O,k G E L,k F D I,k G K F,k F A J,k L B S,k G B T,k E Q F,k L A J,k L E J,k E Q E,k M A L,k K L O,k D G E,k F I I,k M A F])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N G I L,N A B D,P L Q T,P J K M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k L O B,k M A M,k F A K,k A A M,k D F D,k L B M,k A G A,k D K Q,k D K T,k G T O,k D B B,k F A R,k L L R,k J F M,k D B A,k F E O,k D S E,k L Q D,k G Q O,k G A K,k I D G]), ([N A B D,P J K M,P L Q T],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k L O B,k M A M,k M A O,k A A M,k D F D,k D K T,k G K F,k G Q D,k L G A,k G T O,k J F M,k I L I,k E F F,k F E O,k E G K,k G E K,k J S O]),
  ([N D I L,P J K M,P L Q T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M A M,k M A Q,k D Q O,k A A M,k D F D,k J F R,k A B G,k G T O,k E A O,k F Q F,k A I E,k I Q Q,k B S A,k D T J,k J F M,k F E O,k G B L,k G Q O,k I E A,k I D D,k E G K,k G A K,k J O S]), ([P J K M,P L Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M A Q,k M A R,k D E A,k D G B,k D K J,k A A M,k D F D,k B D A,k F M L,k F T L,k B B L,k F J Q,k F J T,k G T O,k B B T,k A G E,k F M Q,k E B T,k A G K,k A I S,k K J R,k K K M,k J D Q,k E A O,k F L A,k F L O,k E F F,k J J R,k G Q D,k F I I,k F F J,k L B M,k J J S,k B A Q,k E D T,k I Q D,k J J L,k I B S,k D M L]),
  ([N G J K,N G K O,N F Q R,P I J O,P A B D,P L Q T,N G K M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k D A T,k M A M,k M A S,k G T E,k F A R,k A A M,k F G R,k D F O,k F F T,k G T M,k K T A,k L O K,k L K M,k D T E,k L L R,k F I Q,k G L M,k D T D,k K M L]), ([N G K O,N F Q R,P L Q T,N A D I,N D E Q,N B D G,N D E J,P I J O,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k A A S,k M A M,k M A S,k E A B,k G T E,k D T M,k D Q O,k F I L,k A A M,k D F D,k D E K,k A D S,k G L S,k B D A,k G M F,k G T O,k J J F,k B B T,k F I B,k F J L,k A R E,k J J K,k M A T,k J D O,k D Q G,k L B Q,k F K A,k L K M,k F B G,k F F G,k J D J,k J J O,k D T A,k D Q L,k K L G,k K T D,k G L M,k D T F]),
  ([P D I L,P L Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k L O B,k M A M,k D E A,k F J R,k A A M,k B D A,k D F K,k F T L,k J M A,k M A E,k B B L,k B B T,k G M G,k D F J,k I A T,k J I T,k F M Q,k A Q E,k E G E,k G O R,k A G K,k B K B,k K J R,k A Q J,k J D Q,k F L O,k F L A,k D Q K,k E F F,k G Q D,k B A I,k F A J,k A I L,k M B A,k K S Q,k L D R,k D T B,k G L F]), ([N G I L,P G K O,P L Q T,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M A M,k M A S,k M B B,k G T E,k E S B,k F A K,k F J R,k A A M,k D F K,k B T Q,k L O T,k G T M,k D F J,k B T O,k F K R,k L E J,k G M K,k E F M,k L D R,k K K B,k G R B,k F L E,k B J S,k E G E]),
  ([P G I L,P L Q T],[k A A A,k A A B,k A A D,k A A R,k M A M,k M A S,k M B B,k G T E,k G B G,k G Q D,k L O T,k E F F,k L S O]), ([P G K O,P L Q T],[k A A B,k A A K,k A A L,k A A R,k A A S,k M A M,k M B B,k M B E,k D B A,k A F S,k E A J,k M B D,k D B B,k A G T,k E A T,k G J S,k K L G]),
  ([N E I L,N F G K,P L Q T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M A M,k M A S,k M B B,k M B E,k M B F,k G T E,k F B F,k A A M,k D F O,k E S A,k L O T,k G T M,k A B A,k F K R,k E F L,k F M T,k J O R,k F B G,k L O K,k L K M,k F A Q,k F K A,k J M S,k L B Q,k E B K]), ([N F G K,P L Q T],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k M A M,k M A S,k M B B,k M B E,k M B F,k M B G,k G T E,k D F O,k E L E,k A O O,k G A K,k G Q T,k L O T,k I B B,k E A B,k J F Q,k F B G,k L O K,k L K M,k F A Q,k F K A,k J D O,k L B Q,k D T R]),
  ([P L Q T],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k M A M,k M A S,k M B B,k M B I,k G T E,k A A M,k E A J,k L L R,k G T M,k A G T,k D T A,k D T D,k G J S,k K L G,k K M L,k F F T,k F I Q,k L K M]), ([N F I L,N B E I,P J K R,N I Q R,P A B D,N D F G,P G M O],[k A A A,k A A B,k A A I,k A A L,k E J M,k K M L,k D T D,k F L T,k I B A,k K R E,k G A I,k E K A,k I L B]),
  ([P D E F,N A E I,P A B D,P J K R,P J K Q,P E J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k F K M,k F K O,k F K Q,k A A M,k J M J,k K A O,k K J Q,k I D D,k G B F,k E A O,k I J A,k J K L]), ([N A E Q,N F I J,P A B D,P J K R,N I Q R,P F I L,P B D I],[k A A L,k A A R,k I I G,k I I Q,k J L F,k I D K,k E A O])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N A E I,P F I L,N D I L,P A B D,P J K R,P J M R,N I Q R,P E L Q,P G K L,N G K O,P J K Q,P E J K,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M B J,k A S S,k M B L,k I B B,k J E G,k E A K,k A B A,k A A M,k E M T,k A S T,k E K L,k E A B,k L L M,k A S K,k J D D,k J F Q,k E K A,k B G D,k F M S,k F I K,k G O R,k L I K,k K S S,k E B B,k M B M,k A E F,k G A M,k K G I,k K G L,k J L D,k I D A,k E A M]), ([P E I L,N D I L,P J K R,P A B D,P J O R,P J M R,P G K L,N G K O,P J K Q,P D G I,N D F G,P G M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k A O O,k D B T,k D E A,k J E G,k A B A,k F L B,k A A M,k B J S,k E I F,k D G E,k F O A,k A O E,k G R B,k E G J,k M B K,k A S S,k B Q I,k M B O,k A T F,k A E T,k I J L,k E J T,k G A M,k G B F,k K G L,k K A O,k K S S,k F K O,k E E J,k F T Q,k K G I,k I D A,k J L D,k E A M]),
  ([N D E F,N E I Q,P G M O,N E F G,N F I J],[k A A I,k A A R,k E E G,k E E J,k K M L,k J S T]), ([N E I L,P J K R,P A B D,P G M O,P F G K,P G K L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k J M Q,k E G F,k F L D,k I B F,k G A T,k M B R,k F K L,k G T R,k E Q M,k B R J,k F O I,k G B B,k I L F,k K E B,k E G K]),
  ([P D E F,P E I L,P J K R,P A B D,P J K Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k D E A,k F K O,k A A M,k B J E,k F L F,k E G K,k K A O,k M B L,k G B F,k I J L]), ([N E Q R,P E L R,N G I L,P A B D,P F I L,P E F I,P J K R,P D J K],[k A A K,k A A O,k K G I,k J K L,k A A M,k F F M,k F L O,k K K T]),
  ([N K L Q,P K M O,N G I L,N G K O,P F G K,N G J K,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k D D A,k D A T,k E L F,k L G L,k A B A,k A A M,k D E K,k F F K,k F I D,k D A R,k F G R,k G T M,k L L D,k G T L,k L L M,k L K M,k F G G,k F G F,k F G O,k F I Q,k M B S,k B J S,k F O A,k M B T,k B J R,k G R B,k F L J,k J D J,k J D Q,k M B K,k M B Q,k F M L,k J I T,k A I Q,k G O R,k E A M,k K S S,k J K F,k J K R,k E E J,k M D A,k F L M,k G A M,k J J E,k I I E,k D T E]), ([P E Q R,P F I L,P K L Q,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k L R Q,k G Q M,k F L M,k A A M,k E G E,k J J Q,k G A M,k E A O,k I I O,k I D D]),
  ([N B D J,P F I L,N D F G,P I O R,N G J K,P J M R,P L R S,P A B D,P K L Q],[k A A A,k A A B,k A A E,k A A K,k A A L,k A A O,k A A R,k L R Q,k B T A,k G Q M,k G S D,k A G G,k E A O,k E D T,k A A M,k F F F,k E F S,k E D D,k F T M,k J J Q,k A I I,k G S L,k J S G,k J T S,k F L O,k A G O,k F K O,k F L J,k K K T,k E E J,k J K F,k J K G,k G O B,k K K J,k F G G,k D Q Q,k L J R,k L I G,k D E Q,k E D M,k F I Q,k F O I,k K M G,k D M G]), ([P F I L,P K L Q,P A B D,N D F G,N G J K,P J M R,N G I L],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k M D D,k D E A,k D F S,k G B K,k G S D,k B T T,k B Q I,k D F R,k I E A,k F F Q,k E G K,k J S G,k F K O,k E E J,k F T Q,k K G I,k F F M,k M D E,k F M M,k I D A,k A T E,k G O L,k A T F,k E K A]),
  ([N M O R,P K L Q,N B E I,N D E F,N D F G,N F I L],[k A A A,k A A B,k A A I,k A A L,k A A O,k E E L,k G Q M,k F I Q,k F K A,k A J B,k K M L,k D G B,k K M M,k D T D,k E B D,k I L B,k G O L,k E J T]), ([P K M O,N G J K,P A B D,N G I L,P F G J,N G K O,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k D D A,k M D B,k B T A,k L G L,k A B A,k A A M,k F F K,k D A R,k G B K,k G Q M,k L R Q,k F F F,k L L M,k I E A,k E F S,k E G E,k J B E,k F G O,k E G J,k B J S,k F O A,k M D F,k J S G,k J T S,k G R B,k F K O,k F L J,k L I J,k M D G,k L I M,k L I O,k F G M,k E B Q,k L K Q,k G A J,k I D D,k E A M,k E A R,k J J Q,k J K G,k F L O,k K K T]),
  ([N G K M,P J K M,P A B D,N M R S],[k A A A,k A A G,k A A K,k A A L,k A A O,k F I K,k D K I,k A A M,k G B M,k L I K,k F I J,k I E A,k G R B,k E G K,k J T I]), ([P G J M,P G K M,P L M O,P M O Q,P A B D,N G K O,P B G J,P M O R,P D G J,N D E L,N G L M],[k A A G,k A A K,k A A O,k A A R,k A A S,k J E O,k A A M,k J F O,k K J A,k B D A,k F L M,k G A M,k B B T,k J J S,k I I I,k I Q B]),
  ([P E Q R,P G K M,N G K O,P A B D,P B G J,P F I L,P J K R,P J M R,P G K L,P J K Q,P E J K,P D G I,P L M O,P M O Q,P E I Q],[k A A A,k A A G,k A A K,k A A O,k A A R,k F L M,k A A M,k B J R,k J J M,k J J S,k G A M,k G R B,k A E T,k M B O,k B D A,k I I M,k B B T,k I B S,k I I I,k D M L,k I Q D]), ([N G J K,N G K O,P A B D,P F G K,N G I L,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M D I,k B T A,k E L F,k E S B,k A B A,k D F Q,k E D T,k E L O,k D K J,k A A M,k B T Q,k F F J,k F F K,k F F T,k F K I,k F F F,k F K R,k F K G,k B T O,k D G R,k L L M,k D E J,k E F L,k M D J,k G T L,k D B L,k J O R,k J O T,k K L O,k F G F,k B J S,k F O A,k F L F,k B J R,k E G K,k F L J,k M D K,k F G O,k D G G,k M D L,k K I L,k K J A,k I L D,k J E Q,k E A B])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N G J M,P F I L,N E F G,P A B D,P D G I,P G J K,N D E G],[k A A B,k A A K,k A A R,k E F J,k A B A,k B R J,k J M I,k J M S,k B R I,k B J S,k F M S,k B J R,k F L J,k J D O,k D T R,k I A A,k I K M,k F T Q]), ([P D E Q,N E F K,N K M O,N G I L,P K M R,P A B D,P F I L,N E Q R,P E K M],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k D E A,k F L O,k I J A,k A A M,k G S K,k D D T,k G B F,k K F G,k B T I,k K A Q,k F L J,k F F G,k F K O,k K T B,k E E K,k F T Q,k K G I,k I E O,k F F M,k E A S,k K K T,k J K I]),
  ([N E Q R,P K M R,P A B D,P E K M,P F I L,N K M O,N G I L,P F G J,N D G J,P G K L,P E G K],[k A A G,k A A K,k A A O,k A A R,k A A S,k B T F,k K I G,k A A M,k B R J,k F F G,k E M E,k G S M,k K I M,k F M J,k K E D,k D T S,k F L D,k K M T,k E G E,k K G M,k M D Q,k J K M,k E A S,k I E O,k I E R,k F T Q,k I J L,k G B F,k K A Q,k K T B,k A M D,k E E K]), ([N G K O,P F G J,N G I L,P A B D,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k M D M,k D E A,k E L F,k E S B,k A A M,k F F K,k D A Q,k G M L,k G R R,k K L G,k L B M,k D D T,k F K R,k G T M,k L L M,k D A O,k E O Q,k E T S,k B T I,k E F L,k M D O,k F J M,k F L I,k L B Q,k F K A,k L K M,k E G S,k E O E,k F F G,k K F G,k F L J,k J D O,k M D R,k F L M,k G A M,k K J Q,k J J E,k A F B,k F K Q,k I F I,k J D E,k E A S,k B G D,k G O R,k J K S,k K T B,k I I E,k D T F]),
  ([P F G J,N G I L,P A B D,P F G K],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M D S,k B T T,k E L F,k E S B,k D K J,k F J R,k A A M,k F F K,k D B A,k K M K,k B T S,k F K R,k F J Q,k K S Q,k G T M,k L L M,k D B B,k B R J,k E F O,k G B F,k G O R,k L E J,k L B M,k G S M,k I J A,k J S E,k I J K,k F J M,k L D R,k E F K,k I E Q,k J I S,k L B R,k F K Q,k E A S,k K J Q,k J K M]), ([P F Q R,N D K M,P A B D,P M O R,P E J K,P F L Q],[k A A B,k A A G,k A A O,k A A M,k G B F,k G O R,k G S Q,k A F G,k J S G,k E O O,k L K M,k I F K,k E A S]),
  ([N K M O,N F Q R,P F I L,P A B D,P K M R,N E Q R,N F I J,N D K M,N D F K,N D E K],[k A A K,k A A R,k E A S,k E K E,k E G S,k K G M,k K A Q,k I E O,k F K O,k F T Q,k E E J]), ([N D E Q,P M O R,N F G J,P F G K,P A B D,P F I L,P K M R,N E Q R,N D E K,N D E G,P E J K],[k A A B,k A A D,k A A G,k A A R,k B M K,k J K M,k K I S,k B L L,k B R J,k G S K,k J J E,k B R R,k K L E,k B R I,k D T E,k B R Q,k D A O,k M E A,k F M B,k M E B,k L K M,k G A S,k J J Q,k I D I,k E A M]),
  ([P K L Q,P E G K,N F G J,P A B D,P F G K],[k A A B,k A A K,k B M K,k B M Q,k K L E,k B I A,k D A O,k J S G,k G M O,k F K O,k E E D]), ([P M O R,P F I L,P F G K,N E Q R,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k B M B,k M D T,k D E A,k B T T,k E S B,k A A M,k B R J,k G S K,k F F K,k B M Q,k B M R,k B M S,k D D T,k B T S,k F K R,k G S M,k L L M,k L B M,k B R Q,k D A O,k B T I,k E F O,k F J M,k B I E,k B I J,k F L F,k F L I,k E G J,k M E D,k I J A,k G B F,k K S O,k E F K,k M E E,k L K M,k E G S,k F F G,k K E D,k M D Q,k K I M,k F L D,k K G M,k J B L,k E K E,k D T A,k F M B]),
  ([P F I L,N E Q R,P F G K,N G I L,P A B D],[k A A B,k A A I,k A A K,k A A O,k A A R,k B M B,k M D T,k M E F,k E S B,k B M S,k F K A,k D A O,k L B Q,k E I L,k E Q B,k J D J,k B D I,k F L J,k J T M]), ([N E Q R,N G I L,P A B D,P F G K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M D T,k M E G,k E S B,k D F Q,k A A M,k F F K,k B M K,k E Q M,k K L O,k F K R,k F A T,k G T M,k L L M,k B R R,k F K L,k E F K,k D A O,k F I K,k B R Q,k E E D,k M E E,k B E A,k J M Q,k K G M,k B J S,k B J R,k F L J,k J D J,k D T A,k E I L,k F M B,k L B Q,k E K E,k F K A,k L K M]),
  ([N G I L,P A B D,P F G K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M D T,k M E I,k B T T,k E S B,k D F Q,k A A M,k F F K,k B M Q,k B T S,k F K R,k F A T,k D K O,k G A M,k G T M,k K J Q,k K K I,k L L M,k L B M,k E F O,k D A O,k K J J,k F K Q,k F L K,k F J M,k A F B,k B I R,k E E D,k J D J,k B E M,k G M O,k D T A,k E I L,k G O R,k E O O,k I I E,k L B Q,k I F I,k J K S,k F K A,k E A S,k L K M]), ([P E Q R,P A B D,P F G K],[k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k M E J,k F L M,k A A M,k B T B,k J J G,k G A M,k K J S,k K K I,k D A O,k D T M,k F L A,k F L K,k E F F,k J D J,k J S A,k E I J,k A E J,k G M J,k I A A]),
  ([P K M R,N K M O,P A B D,N F Q R,N D E L,N D E K,N I L R,N D E I,P F G J,N D E F,P F G K],[k A A A,k A A B,k A A D,k A A K,k A A O,k A A R,k M B J,k D J B,k E G G,k K S O,k M D T,k M E K,k L I F,k D E A,k L I E,k A B A,k A A M,k K S Q,k E M E,k F I G,k B T B,k E O E,k F D O,k F F T,k D D T,k D I L,k F O A,k D A O,k J D E,k J D O,k K L G,k F M J,k K G Q,k D T M,k D T S,k J D M,k J J G,k K M T,k K O B,k F F G,k F L O,k K G M,k L L L,k K I M,k K T B,k A L K,k F I M,k E B R,k B Q D,k L J D,k M E B,k K K T,k J K I]), ([P M R S,N B D I,N D E M,P I K R,N E Q T],[k A A L,k A A O,k A A S,k M B J,k F J R,k A A M,k K L A,k L L M,k J K J,k L I D,k E A I])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D G I,N E Q T,N K M R,N I L R,P F G J,N D E L,N E Q R,N D E M,P A B D,P G I L,N K R S,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k B A J,k J D A,k D E A,k J D Q,k B L M,k F J R,k A A M,k F T G,k J J T,k B A G,k D D T,k G M J,k D J D,k G L R,k F M L,k J D M,k E E E,k E A G,k F F I,k K S Q,k M E M,k D Q I,k E I I,k F I K,k F J F,k F J M,k J E Q,k K G Q,k B L E,k K J A,k K K S,k K L S,k K K T,k K O B,k F G E,k L J A,k L L G,k F G S]), ([P D E Q,N K M R,P E G K,N K R S,P F I L,P A B D,P G I L,N E F G,N E Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k E O T,k F K S,k F L O,k I J A,k A A M,k D F E,k G J L,k K O R,k E F F,k G B F,k J S A,k J T O,k J T T,k K G T,k F K O,k F L J,k F L L,k E E D,k J D Q,k M E O,k B A A,k D T M,k E L O,k A G M,k I A A,k K S L,k F M D,k E O J,k J D E,k F T T,k E K K,k J F B,k L L M,k F J M]),
  ([N K M R,N K R S,N E F G,P A B D,P G I L,P E G K,P F I L,N E Q R],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M E Q,k E O T,k F K S,k A A M,k D F E,k J J G,k G J L,k K O R,k E F F,k B A D,k D T M,k J S A,k E L O,k A G M,k I A A,k A M D,k G O R,k F M D,k E E D,k K S L,k E O J,k J D E,k F T T,k E K K,k J F B,k L L M,k F J M]), ([N D G I,N M R S,N D E F,N F Q R,P F I L,P J M O,N G K O,N E F G,P A B D,P G K L],[k A A D,k A A R,k D T M,k E K Q,k F M J,k I A A,k J I A,k F T Q,k E O K,k E E J,k K S T]),
  ([N K L Q,N E F G,P A B D,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k M E J,k M E K,k E O T,k F J I,k F J R,k A A M,k E T S,k F I D,k G S R,k B M D,k G A O,k G R K,k L L D,k F L I,k B M A,k I A E,k E F F,k G A B,k J S A,k J T D,k J T J,k J T O,k K G T,k F K O,k G O R,k F L D,k F L G,k F L J,k E E D,k K S Q,k E G K,k J D Q,k D R K,k M E R,k K I S,k L K O,k M E L,k L K M,k F K A,k M E S,k B A J,k J D A,k J J G,k B A G,k K G R,k F L O,k F M L,k K O E,k A I Q,k E A F,k M D O,k E A M,k F G B,k F G G,k L K T,k J K F,k F G Q,k K K T,k L I T]), ([P K M R,N D E K,N I L R,P K L Q,N D F G,P I O R,P A B D,N F Q R,N D E L,N D E I,P F G J,N D E F,P F G K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k M B J,k K S O,k M D T,k M E L,k L I F,k D F S,k G Q M,k G R R,k L I E,k B L M,k A A M,k B T B,k D F R,k E F S,k E F T,k D A R,k D B B,k E L M,k F G E,k D I L,k B M D,k B A T,k J J I,k L L M,k B M A,k B A S,k F L O,k F G O,k F M M,k E A M,k M D E,k F T M,k L I T,k L J A,k L K Q,k D Q R,k F G S,k F G M,k K K R,k J G F]),
  ([N E F G,P A B D,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M E J,k M E K,k M E T,k D E A,k E O T,k A B A,k F J R,k A A M,k B T B,k D A D,k D F S,k G B K,k G Q M,k L R Q,k D D T,k B M D,k G A O,k G L E,k D K O,k G R Q,k D F R,k I E A,k E F T,k E G E,k G R I,k B M A,k I A E,k D K M,k E G I,k E G K,k B J I,k E F F,k B J R,k J S G,k F L I,k G A B,k K G T,k F L J,k F K O,k G O R,k E E D,k K S Q,k G R R,k B T K,k D R K,k D A T,k E D T,k E L O,k F F Q,k F G R,k I R L,k J J I,k M F A,k L I B,k F O G,k F G A,k M E Q,k L L M,k K J I,k D J J]), ([P A B D,P F G K],[k A A B,k A A D,k A A K,k A A R,k M E J,k M F B,k B T B,k D A D,k G M J,k D A O,k D A B,k E I J,k B O F,k J D J,k J T L,k F L J]),
  ([P G I L,P E F G,N D E L,P F G K],[k A A B,k A A D,k A A R,k B T B,k G M J,k D A O,k E I J,k J D J]), ([N F G J,N D F I,P E L Q,P G K L,P F G K,P E F G,N G I L,N D F J,N D F G],[k A A D,k A A G,k A A I,k A A O,k A A R,k A A S,k M B J,k B M Q,k M F D,k B E E,k G M O,k J M Q,k B T F,k A R R,k E I L,k A A M,k D F D,k F F K,k L B M,k G Q T,k B A B,k D L D,k L B Q,k G T O,k L L M,k D L G,k F K A,k F J L,k F J M,k L K M,k G M Q,k F F G,k E M E,k G I E,k I M R,k A S O,k A J K,k E K E,k G J J,k K G M]),
  ([P F I L,P G K L,P E L Q,P E F G,P F G K,N G I L,N D F G,N D I J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k M B J,k G M O,k M F D,k K L B,k F J R,k A A M,k G S K,k D F D,k D K Q,k D L G,k B D M,k G M R,k L L D,k G T O,k G F S,k G O A,k A S K,k E K A,k M F F,k B D S,k G M L,k E L O,k F G G,k K G L,k G A M,k G J J,k I I Q,k I R G,k I R J,k I D M,k I L G,k D Q I,k D L F,k J F Q,k J I G,k F I I,k F I Q,k G O M,k L K M,k F F T]), ([P E Q R,P B D G,N K R S,P G K L,P F G K,N I Q R,P E L Q,P D F I,P A D F],[k A A G,k A A O,k A A M,k G A M,k G J J,k I I J,k A J K,k K R D,k I M R,k E M I]),
  ([P F G J,P E J K,P G K L,P F G K,P E L Q,N D F G,N F I L,N J K M,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k M B J,k M F D,k B D S,k G M O,k J M Q,k G M L,k E J M,k A A M,k B J Q,k G Q T,k E L M,k F F T,k L L D,k G R B,k L K M,k F G G,k F I Q,k K M L,k A S G,k D O Q,k A S F,k D L F,k M F I,k K G L,k K I L,k E J T,k I L D,k I D E,k F O A,k I G Q,k I B M,k F Q J,k J A I]), ([P G K L,N D F G,P F G K,P E F G,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k M B J,k B O F,k M F D,k B E E,k G M O,k J M Q,k J M T,k J O A,k M F E,k J D Q,k A A M,k E I F,k B O E,k D K Q,k B J S,k G Q T,k A Q L,k A Q T,k F F K,k L L D,k M F G,k G R B,k E G K,k L L M,k B Q M,k E J L,k K L O,k F I K,k L I K,k M F J,k A R S,k D O O,k E I L,k A R R,k L B Q,k D L D,k F K A,k M F I,k L K M,k K G M,k E G S,k F D F,k E K E,k K I M,k I E S,k I M A,k I G Q,k F O A,k F Q J,k I E J,k J A J]),
  ([P A B E,P L R S,P J K R,P E J K,P B E I,P E I Q],[k A A O,k A A R,k F O B,k A A M,k F O A,k L K F,k K D K]), ([N I Q R,P K M O,P E F G,N F I L,N D F G,P D F J,P J K R,P B E I,N D E L,P F G R,N G K L],[k A A A,k A A B,k A A I,k A A O,k M B J,k K D Q,k D E A,k L I J,k L G L,k A A M,k F I D,k D D T,k F I E,k G J D,k G T G,k K E I,k A Q L,k E G J,k G J I,k M F L,k I B M,k D O Q,k J O J,k K M L,k L I O,k F I Q])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P I Q R,P E J Q,P K L Q],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A M,k G K T,k G R B,k I S R,k J T G,k E G K]), ([N K R S,N G K R,N F I L,N D F G,P D F J,P B E I,N D E L,N G K L,P K M R,P E F G],[k A A A,k A A B,k A A G,k A A L,k A A R,k M B J,k D D J,k F B M,k F I O,k D E A,k J D L,k F I D,k D D I,k M F D,k D E F,k E D Q,k F E A,k E J E,k D K Q,k G T J,k A I D,k K E K,k G I I,k M F O,k L I K,k M F M,k E O E]),
  ([N E J K,N J K R,N B E F,P E F G,P F G L,P B E I,N G K L,N M R S,N D F G,N J K M],[k A A A,k A A B,k A A K,k A A O,k M B J,k E G L,k K E G,k G J B,k G D D,k A A M,k D O R,k E J E,k A O G,k A D D,k L F K,k L F Q,k L J T,k J S S,k F S F]), ([P A B E,P L R S,P E F G,N G K L,N D F G,P B E I,P E I Q],[k A A A,k A A B,k A A O,k A A R,k F O B,k A A M,k F O A,k L J T,k L K F,k L F K,k K D F,k E J E]),
  ([N J K R,N F I L,P E F G,N D F G,P D F J,N G K L,P B E I,N B E F,P F G L,N M R S,P J M R],[k A A A,k A A B,k A A G,k A A I,k A A O,k M B J,k A R S,k D G G,k D A O,k D E A,k D F T,k F I D,k G M L,k M F R,k D D T,k F G K,k F F T,k G J I,k J T G,k G J D,k G J G,k M F S,k I B M,k D O Q,k J O J,k K M L,k L I O,k F I Q]), ([N D F G,P E F G,P F G K,N D E L],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k A K O,k B E E,k M F D,k M F E,k M F K,k D E A,k J D Q,k A A M,k B E B,k D K Q,k B T Q,k F F K,k D A O,k D B O,k F I D,k D E F,k B T O,k L L M,k E F I,k E I K,k G K L,k G Q M,k G T J,k D B E,k E I T,k F I K,k B D O,k I L Q,k F G O,k G O L,k E K A,k A S K,k I L B,k G F S,k M F T,k G T F,k M F Q,k D B S,k K E M,k L I J,k M F O]),
  ([P E I Q,P G M R,N D E G,N G K L,P M O R,P D E I],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k G L D,k G E O,k A A M,k G E L,k L I J,k F I E,k L E G,k L K F,k E F Q,k K D J]), ([P E F G,N D E L,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M F E,k M G A,k D E A,k D F Q,k A A M,k F F J,k F F K,k J D J,k D E F,k D G R,k L L M,k D A O,k F I D,k G T J,k E S F,k F A S,k G K L,k G Q M,k I L M,k I L O,k J B E,k D L A,k A O L,k J F L,k J I F,k F B T,k F E R,k M G B,k J S R,k L E E,k E F Q,k K E A,k K E O,k M F O]),
  ([P I Q R,P B D F,N E I Q,N E F G,P K L Q,P A B I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F O,k F Q D,k G S D,k L G O,k F Q G,k A A M,k B J S,k A K K,k G S M,k G T J,k E T D,k I Q K,k K O Q,k L L M,k E K A,k E Q T,k E K M,k I S T,k I L L,k K E L,k M B R,k E F D,k F I Q,k K R M]), ([P D F J,N E F M,N B I J,N J L R,P M O R,P B D F,P J L Q,N D E L],[k A A K,k G G B,k E R D,k K R K,k I L L,k E F D]),
  ([P M O R,P K L Q,N J L R,P B D F,P J L Q,N D E L,N I Q R,N E I Q,P K M O],[k A A A,k A A B,k A A E,k A A K,k A A O,k M B J,k L I O,k L K I,k D E A,k G K L,k G S D,k J T G,k L K L,k A A M,k D D T,k E G J,k K E F,k L L M,k I L F,k D O M,k G J R,k I B R,k E Q L,k F Q E,k I Q J,k E K M,k K D S,k M G F,k A L F,k E J T,k F Q S,k K O Q]), ([N G K L,N E I Q,N E F G,N D E L,N A B D],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k D A O,k D E A,k D B O,k F G T,k F I A,k D F Q,k A A M,k B J S,k F I D,k F G J,k E S G,k L L M,k J R G,k G B K,k G K L,k G S D,k J T G,k F I K,k D O M,k I L M,k D R Q,k E G K,k A K Q,k A D J,k I B R,k I L F,k D K Q,k F T M,k M G E,k L I J,k L I K,k F I E,k E O E,k G T G,k M G G,k F I Q,k M B R,k I E E,k E Q S,k G K A,k K O Q,k I B O,k F Q S,k F O I,k E Q M]),
  ([P K L Q,P F J K,P D E F,P A D E,P F G K,P G K L,N E I Q],[k A A A,k A A B,k A A K,k A A L,k A A R,k A A S,k K O M,k G K A,k G S D,k J T G,k F Q S,k E G K,k E Q M,k I B O,k I L F,k F O I]), ([N F I J,P J K R,P F J K,P D E J,P A D E,P F I L],[k A A G,k A A K,k A A O,k A A R,k I D L,k I L F,k A A M,k I G S,k F O I,k F Q J,k I B O,k J A L]),
  ([P D E J,P F I L,P A D E,P G K L,P B D G,P K M O,P F L Q,P F J K,N K R S,N B I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k B R G,k F S G,k I D Q,k A G I,k A A M,k E T L,k A I O,k G S M,k M G K,k A O E,k A J O,k G A T,k K S S,k I B O,k G B F,k I J B,k I J F,k I J M,k I O F,k E S A,k L B R,k E M I,k I B I,k K D T,k E F K]), ([N E G I,P D E G,P B D J,P D J K,P F I L,P A D E,P K M R,N F Q R,P F G I,N G I K],[k A A I,k A A R,k E R S,k E S B,k K T B,k G J L,k I M I,k G T T,k F O I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P D E G,P G J K,P A D E,N E F G,P F I L,P J M O,N E I Q,P B D J,P D J K,P K M R,N F Q R,N G I K],[k A A B,k A A I,k A A K,k A A R,k A K S,k E Q A,k A D B,k M G M,k F T A,k F R L,k I K Q,k A R O,k L B Q,k F O I,k E I L,k G T T,k G J M]), ([P F I L,P I K R,N E I Q,P A D E,N E F G,P B D J,P K M R,P J M O,P F L Q,N K R S,N I Q R,P G K L,P B D G,P K M O,P F J K,N B I J],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k E G I,k M G L,k E O T,k A A M,k B J S,k E G K,k B F B,k K E B,k E O J,k F G G,k I O I,k J M I,k A J S,k G K D,k K S G,k M G O,k A M F,k E F J,k G G M,k L B Q]),
  ([N B I J,N I Q R,N E F G,P J M O,P D E F,N E I Q,P A D E,P B D J,P K M R,P F L Q,P G K L,P B D G,P K M O,N D I K,P F G K],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A S,k M B J,k A D B,k B O F,k L I K,k I L L,k A A M,k F S S,k E Q S,k M G J,k L L D,k E M R,k M G Q,k B M A,k E Q M,k L B Q,k F Q S,k E I L,k K R E,k K L G,k F G G]), ([P J K R,P F J K,P A D E,P F I L,N F Q R,N E I Q,N I Q R],[k A A A,k A A L,k K E B,k K S S,k E G K,k M G K]),
  ([N I Q R,P F L Q,P J M O,P A D E,N E F G,P B D J,P K M R,N D I K,N E I Q,P D E F,P G K L,P B D G,P K M O,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k A A S,k M B J,k D R O,k E G I,k E T J,k M G R,k L I K,k E O T,k A A M,k B J S,k G A I,k D K B,k F Q D,k G K L,k I O J,k A B L,k I A R,k L K M,k L L D,k A J S,k B E R,k E Q M,k F I Q,k E M R,k G K D,k E Q S,k J R D,k K S G,k M G S,k D L T,k E O J,k F G G,k G I T,k M G O,k A M F,k E F J,k G G M,k L B Q]), ([P D E F,P B D G,P J M O,P F G K,P K M R,N E I Q,P K M O,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k A L M,k M G D,k D E A,k L G K,k L G L,k A G A,k D K J,k A A M,k B J S,k E K L,k M G I,k D D T,k D E F,k D I G,k F J Q,k A O Q,k B O F,k G F L,k J R G,k D I T,k B B M,k J I I,k B O Q,k D O M,k D L J,k G S B,k M G T,k D A L,k D F I,k G B R,k G K T,k G S M,k D A E,k A F L,k A F O,k I K F,k A K K,k B R G,k K O M,k K O O,k L B Q,k I E E,k I Q A,k E Q M,k L L D,k E I L,k E Q S,k F Q T,k E M I,k K L G,k I F T,k L A O,k E S D,k K A L,k I D T,k E F K]),
  ([N M O R,N E I Q,P F G K,N D E L],[k A A A,k A A I,k A A L,k A A O,k A A R,k A A S,k M F D,k M G D,k F I Q,k F J R,k F K A,k F K I,k B J S,k M G I,k D J D,k E G E,k J R D,k J D J,k L R R,k D K Q,k M I A,k A L A,k M B R,k G F R]), ([P F I L,N D E K,N D E M,P A D E,P F G K,P G K L,N E I Q,P M O R,P K M R],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k D E A,k A A M,k B J S,k B R J,k G S K,k J S T,k B Q I,k B F B,k E G E,k G S M,k B F R,k A L D,k K E D,k E Q T,k E G S,k M G J,k L K M]),
  ([N D E G,P K M R,P B D G,N E I Q,P F G K,N D E L],[k A A D,k A A G,k A A I,k A A O,k A A R,k A A S,k M F D,k M G D,k M I B,k E F F,k A A M,k B J S,k M G I,k J T D,k G T M,k B J M,k E T B,k B J L,k L B S,k A R D,k D O M,k E F M,k B I J,k A Q T,k M I D,k K L O,k E F K,k J T E,k L K M,k E G S,k E M E,k K E D,k I Q A,k G K T,k A K K]), ([N F I L,N E G K,P F G K,P G K L,P M O R,P D E F],[k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k E Q O,k A A M,k K L O,k G D I,k G T M,k E S J,k K O M,k L K M]),
  ([P K M R,P B D G,N E I Q,N D E L,P F G K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M F D,k M G D,k M I B,k M I E,k J D Q,k A A M,k B J S,k M G I,k A K S,k G T M,k B J M,k G E G,k A L M,k B J L,k M I F,k A R D,k D O M,k A S T,k M I D,k A S K,k A Q S,k E K A,k E O O,k M G J]), ([N K M R,P A D E,N E I Q,P F G K,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k D I K,k D F Q,k A A M,k B J S,k E M S,k E M T,k G T M,k D G R,k L L M,k D I M,k D J K,k E O S,k F I K,k F J M,k D J J,k K L O,k K L R,k J F R,k J O S,k A S S,k B R J,k B D F,k E O I,k E O J,k E G K,k A T F,k G S M,k B D E,k E K A,k D L L,k M G S,k I Q L,k G B F,k G K D,k I J D,k I S G,k I B R]),
  ([N E I Q,N D E L,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k M F D,k M G D,k M I B,k D E A,k A A M,k B J S,k M G I,k D E F,k G T M,k A O Q,k B J M,k E T B,k G T J,k B J L,k J I J,k D O M,k D L M,k M I I,k M I G,k A I M,k D L D,k D L E,k L R R,k B B E,k J D O,k J E Q,k A Q S,k B I L,k J T E,k L K M,k E G S,k F F T,k K E D,k K E Q,k J O S,k G B R,k E G K,k I K I]), ([P M O R,N K L Q,N D E L,N E F G,N F I L,N A B D,N G K M,N I Q R],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k M B J,k E Q O,k A A M,k F D J,k E O Q,k F I D,k G T M,k L L M,k A Q S,k L K M,k F I K,k D S Q,k L I K,k I F E,k F F T,k K L G,k E E D,k A L I,k F Q S,k E K E,k K R F]),
  ([N K L Q,P A D E,N F I L,N I Q R,N E F G,N G I L,N D E L,N A B D,N G K M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k M B J,k E Q D,k M I K,k E Q O,k A A M,k F I D,k F I F,k F I Q,k F K A,k L L D,k J D J,k D G E,k K M L,k L B Q,k E E G,k E I L,k F Q S,k I A R,k K L G,k F Q D,k F G G,k I L L,k K R E,k E Q S]), ([P D E F,P K L Q,P A D E,P E F I],[k A A A,k A A B,k A A L,k F Q S,k G B K,k K O Q,k I E E,k E Q T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F I Q,P A D E,P K L Q,P B D F,N I K M,N D E M,N M R S,P M O R,P J M R,P E I Q,N D E F,P F G K],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k F J B,k K O M,k D E A,k G K L,k G Q M,k K O Q,k A A M,k D D T,k E K A,k G R B,k I L B,k K R I,k L I J,k L I K,k G J D,k E F D,k F I E,k E G B,k F S D,k F S F,k L K F,k K D G,k K D L,k E K M,k I Q F,k I Q J,k G J I,k F Q E,k E G J,k I B R]), ([P L R S,P D F J,P K L Q,N I Q S,P B D F,N I K M,N D E M,N M R S,P M O R,P J M R,P A D E,N D E L,N I Q T],[k A A A,k A A B,k A A G,k A A O,k F J B,k D E A,k D F S,k G K L,k G Q M,k D F M,k A A M,k D D T,k L J K,k D F R,k I L B,k L I K,k L K F,k M G F,k G J D,k E G B,k A O R,k K D G,k K D L,k E K M,k I Q F,k I Q J,k G J I,k F Q E,k E G J,k I B R]),
  ([P D F J,P K O S,N K L R,N G M O,N I Q T,P K M O,P K L Q,N I Q S,P B D F,N I K M,N D E M,N M R S,P J M R,P A D E,N D E L],[k A A A,k A A B,k A A O,k D E A,k D F S,k F I Q,k D F R,k M I Q,k G G B,k L K Q,k F E D,k F I R,k L K A,k L L E]), ([P A D E,N F I L,N D E L,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A S,k M B J,k M F D,k M G D,k M I J,k D E A,k J D Q,k D S I,k E J M,k E Q O,k K M K,k L G K,k A A M,k F D J,k K L O,k D D T,k D L G,k D B Q,k D K O,k G R B,k L L M,k E Q G,k D K M,k L I J,k F I K,k B M A,k L I K,k M I L,k G I D,k M I M,k A K S,k E E D,k E E G,k A K Q,k G R R,k K L M,k K M L,k D K Q,k F F T,k F G E,k F G O,k F I Q,k L I O,k B B Q,k B B S,k A R B,k M I O,k G B D,k G F T,k M I R,k E J T,k G O L,k E E Q,k K M M,k K R B,k F G M,k L K F,k L K Q]),
  ([N F I L,N D E L,P F G K],[k A A I,k A A S,k M G D,k M I S,k B R F,k F D I,k D M O,k D O M,k B R E,k A L Q,k J Q M]), ([N A D E,N D E L,N E F G],[k A A A,k A A B,k A A K,k A A R,k A A S,k D O M,k D M O,k D F D,k B J L,k A L Q,k G E M,k J M J,k D O F]),
  ([P J M R,N M R T,N I Q R,N J O S,N K M O,N D Q R,N D E L,N A B D,P G I L,N I M O,P F G I,N F Q R,P M O R,P I J R],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k D I D,k D E G,k B T B,k A A M,k K S J,k D S M,k E L I,k I I R,k B A J,k G G M,k G A M,k B A S,k D L D,k A Q J,k J D O,k J L Q,k E G K,k F F T,k F G E,k F G S,k K I S,k L L G]), ([N G J K,N M R T,N F Q R,P F G K,N J O S,P G J M],[k A A L,k D A R,k D B B,k F G E,k K S O,k F G S,k L L G]),
  ([P E L M,N M R S,N D E L,P F G K,P K L Q,P M O R,P D E F,N D E M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M F D,k M G D,k M I J,k M I T,k A L Q,k A L T,k D E A,k G M D,k G Q M,k G S D,k B K S,k F K D,k F J R,k A A M,k B J L,k E O T,k M J A,k G D G,k B G B,k D D T,k D L G,k B F T,k K A K,k K D B,k G R B,k A Q A,k B F F,k D R B,k E Q J,k G R I,k A O E,k E G K,k J S G,k F R I,k F R K,k I G E,k I G I,k K S Q,k K T E,k K T G,k K T I,k L B I,k L B K,k G I K,k F Q J,k E M S,k F F J,k F G T,k J A A,k L J A,k M J B,k F G O,k M J D,k G L T,k D L D,k G G M,k G I A,k E L B,k E M G,k L J D]), ([N L R S,P K O S,N K L R,P F I L,N F Q T,N J M O,N G I L,P K M O],[k F F M,k L K Q,k L B A,k F K B,k L L E]),
  ([P G J K,N M R S,P M O R,P F G K,P L M O,P D E F,P K L Q,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k B M L,k M F D,k L S G,k A L Q,k M I J,k M I T,k D A Q,k D E A,k G L T,k G R R,k L D D,k F J R,k A A M,k K O J,k E O T,k M J A,k D A O,k D D T,k D L D,k E Q B,k G R B,k G S B,k G A S,k G R I,k G I A,k L I J,k L E R,k I D J,k E G K,k J S G,k F R I,k F R K,k K S Q,k K T I,k D Q I,k E M G,k J O F,k F J M,k K S O,k B B G,k E M E,k E M K,k L I O,k E L A,k E R S,k F T G,k F R O,k M J F,k E F K,k G S L,k L B K,k G A E,k L D M,k K A E,k D R L]), ([N D E J,P L R S,P D E F,P J M R,N E F L,P K L Q,N J M O],[k A A B,k A A K,k A A L,k A A O,k E G Q,k E G K,k A A M,k K A G,k J S G,k L B K,k G E A]),
  ([P D E J,N F I J,P F I L,N B F J,P A D E],[k A A K,k A A R,k I B O,k I L F,k F O I]), ([N G J K,N J M R,N D E L,N E F K,P I J O,N F Q T,N J K R],[k A A L,k A A O,k A A S,k M B J,k E L Q,k F G G,k D B B,k A A M,k F G R,k L B G,k L I B,k K A B,k L L M,k J E O,k F G O]),
  ([N M R S,P M O R,N F L R,P F G K,P G J K,P D E F,P K L Q,N D E L],[k A A E,k A L M,k M J G,k F K D,k E K J,k B S M]), ([N J M O,P L R S,P D E F,P K L Q,N D E L,P F G K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k L S G,k A L M,k A L Q,k M F D,k M I T,k D E A,k G K L,k G S D,k L G Q,k F J R,k F K A,k A A M,k E O T,k M J A,k A S T,k B R J,k D D T,k I L L,k E J G,k B Q S,k G R I,k E Q T,k F R E,k G K A,k M J J,k E G K,k M J I,k J S G,k F R K,k L B K,k K A F,k M J K,k G L T,k M J L,k D L D,k L L M,k F F K,k L I D,k G G M,k E L B])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P L R S,P K L Q,N D E L,P D E F,P F G K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k A L M,k A L Q,k L S G,k M F D,k M I T,k M J M,k D E A,k G K L,k G S D,k D F Q,k F J I,k A A M,k D F G,k E K L,k E O T,k M J A,k A S T,k B F E,k D G B,k D D T,k I L L,k D G Q,k G S L,k B S O,k E J F,k D R B,k G R I,k E Q S,k D J O,k F R G,k L I G,k G K A,k L L M,k E R O,k F I Q,k M J J,k E G J,k G J I,k J S G,k F R K,k L B K,k B S Q,k K A F,k J G L,k J G M,k J Q L,k D L F,k D L J,k E O K,k D M B,k G I I,k A B I,k E O J,k F O I,k A J L,k I L G,k E L M,k G R R,k L D D,k E D G,k L A S,k L D F,k L K E]), ([P J M O,P K O S,N L R S,P F G I,N F Q R,P G J M,N G I K],[k A A I,k L B O,k L B Q,k L J D,k K S I]),
  ([P G J K,N D E M,P F G K,P K L Q,N D E L,P D E F,N M R S],[k A A A,k A A B,k A A D,k A A L,k A A O,k B M L,k M F D,k M G D,k M I T,k M J O,k D A Q,k D E A,k G L T,k G R R,k G S D,k F J R,k G K A,k E O T,k M J A,k D A O,k D D T,k D L D,k E Q B,k M J J,k G R I,k G I A,k E G K,k J S G,k F R I,k K S Q,k E M G,k M J Q,k F K A,k M J E,k M J G,k E I B]), ([N J M O,N D E M,P F G K,P K L Q,N D E L,P D E F,N M R S,N G J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k M G D,k M I J,k M I T,k A L Q,k M J M,k M J R,k D B I,k E S I,k F G L,k F G M,k G K L,k G S D,k A A M,k M J A,k D B A,k M J E,k I L L,k I L M,k G R B,k E I B,k E Q T,k E F L,k L I J,k G K A,k F I E,k L K Q,k M J J,k J S B,k F F T,k E G K,k F R I,k J O F,k K T I]),
  ([P B D G,P D G J,P F I L,N B Q R,N F I J,N L R S],[k A A D,k A A R,k I L G,k B A D,k J A K,k G G M,k F F M]), ([P J M R,P K L Q,P F G K,N D E L,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M F D,k M G D,k M I J,k M I T,k M J O,k D E A,k G K L,k G M D,k G S D,k A A M,k M J A,k G D G,k E I G,k D D T,k I L L,k D L G,k G R B,k E Q I,k E Q T,k G I D,k G T I,k L I A,k G K A,k B L F,k M J J,k E G K,k J S G,k F R I,k I G I,k F Q J,k I T L,k M J R,k B M Q,k E L O,k F G E,k K S M,k M J T,k M J S,k D L F,k L I M,k F I Q,k J I E,k J I G,k L J D,k J A A]),
  ([N B D G,P K L Q,P F G K,N D E L,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k M B J,k M F D,k M I T,k M J O,k M K A,k D F S,k G S D,k A A M,k D L D,k G D G,k E I G,k F F A,k D F R,k G L T,k E Q J,k D E E,k D B B,k D S O,k D I A,k F G R,k F G K,k D I E,k L I B,k I I A,k B L F,k L L M,k F Q J,k F G O,k I T L,k J E O,k M J E]), ([N M R S,P K L Q,P F G K,N D E L,P D E F],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k M G D,k M J O,k M K A,k M K B,k D F S,k D I I,k F K D,k A A M,k M J A,k E I G,k E T O,k F G O,k D G F,k B L F,k F S I,k G G T,k E G K,k E L O,k J S G,k M J R,k I G I,k I T L,k F Q J]),
  ([P K L Q,P D E F,N D E L,P F G K],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A R,k A A S,k M B J,k L S G,k M J O,k M K B,k M K D,k D E A,k F J R,k A A M,k E O T,k D J Q,k D D T,k L L M,k F F L,k G R I,k L I D,k G G M,k E L B]), ([N L M R,N K R S,P A D E,P F G I,N E F L,N A B D,N D E L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k E R J,k J D Q,k F I S,k F J R,k A A M,k D F E,k E M T,k F F K,k L G T,k D L G,k L I D,k G J L,k F G G,k I S D,k J D O,k G K D,k D L D,k G G M,k E L B,k J M G,k K S G,k E F F,k E M R,k G T T,k I O G,k F O J]),
  ([N F Q R,P A B F,P F G K,N E F L,N K L Q,N D E L,P I J M,P I J R,N E G M,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k M B J,k M F D,k M G D,k M I T,k J D Q,k A A M,k D F G,k E O Q,k F E L,k F I T,k E O T,k M J A,k G S K,k D L G,k L L D,k A Q S,k B O D,k J M G,k K S G,k M K F,k E F F,k D E D,k E M R,k L I Q,k K S R,k L L M,k A M M,k A M R,k E O J,k I O G,k J F J,k A Q F,k F O K,k F J B,k E G R,k K S O,k J Q L,k E M E,k F K A,k L K M]), ([N I K O,N B F G,N E F L,N K L Q,N D E L,P F G K,P G M Q,N D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k M B J,k M F D,k M G D,k M I J,k E L B,k J D Q,k E D E,k E K Q,k E K S,k E L F,k A A M,k D E K,k F I T,k M J A,k D L G,k K O I,k L L D,k J M G,k G S B,k E F F,k F R S,k G T T,k M K G,k F O M,k I R Q,k I R R,k I S B,k E G D,k E M R,k K B M]),
  ([P F Q R,P I K M,N D E K,P G O R,N A B D,N M R S,P F G L,P I K O,N K R S,P E L Q,N G Q R,N E I J,P A D E,P G I L,P B D I,P A D G,P E I Q],[k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k D D S,k B J F,k F J R,k A A M,k D A D,k D F D,k F J O,k D E S,k G B F,k G K D,k G O R,k D A B,k D E R,k I J F,k I J G,k I J Q,k I S D,k I S E,k J S A,k J S F,k E G E,k E G K,k E O B,k D R G,k E F F,k I J L,k I S F,k I J K,k I J E,k A E R,k K B O,k K B Q,k K B R,k K B S,k E O A,k D S T,k E O J,k G S A,k I G A,k I M D,k F J M,k D L J,k K B G,k J G A,k D R T,k F K A,k L I I]), ([P D J K,N B F G,P A D E,P G K R,N E F L,P F I L,P L R S,N F I K,N D G K,P I K M,N I Q R,N F Q R,P F G K,N M R S,N D G I,N G I M],[k A A B,k A A L,k A A O,k A A R,k B F E,k B A Q,k B L Q,k K Q R,k M F D,k J F F,k J D G,k F J R,k A A M,k J M E,k F J M,k G R M,k D E R,k K S O,k K S K,k E M E,k L I I,k F K A,k J G Q,k D L J,k E O K,k I M I,k I O I,k F O I,k G K B,k D M E,k G T T,k K S E,k E F J]),
  ([P G I L,P B D G,P F G K,N D E L,P D E F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M F E,k M I J,k M I T,k A L Q,k M K E,k J D Q,k D K J,k F J R,k A A M,k D A D,k G G M,k D F D,k E I F,k E O T,k M J A,k J M J,k E O Q,k D L G,k F J Q,k G R B,k L L D,k D Q F,k J B G,k D A I,k B L T,k B M I,k G J L,k A Q S,k M K F,k E Q T,k G S B,k M K I,k L L M,k G I F,k G R J,k B A E,k E L A,k E M I,k D D F,k M K J,k K S I,k K S Q,k K T D,k E M G,k B Q D,k L J D,k L J G,k K S J,k M K K,k E O J,k M G K,k E G K,k K A F,k K A O,k L B K,k F R K]), ([N D J K,P E J K,N F Q R,P B D G,P D G I,P F I L,P A D E,P D E F,N E F G,N E F L,N K L Q],[k A A A,k A A G,k A A L,k A A O,k A A R,k M B J,k A D B,k F Q R,k B D F,k E O G,k A A M,k F T A,k L L B,k L L D,k A R J,k E O M,k E O J,k K A A,k K A F,k K A O,k K S S,k F R K,k I G I,k L B B,k L B K,k F Q J,k I T R,k M J T,k L F A,k E L O,k E I M,k K S L])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P J K R,P D J K,P B D G,N M R S,N G K O,N K L Q,N A B D,P B D I,P F I L,N G I L,P F J R,P A D E,P D E F,N E F L,P E J K,N F Q R],[k A A A,k A A G,k A A I,k A A O,k A A R,k A A S,k B M B,k K A F,k K A O,k K S S,k A A M,k G S K,k B E K,k F R K,k I G I,k E Q E,k L B F,k L B K,k F Q J,k F F M,k J A D,k M J T,k J A A,k D L J,k E M B,k J F R,k J I I,k D B D,k D G J,k F K A,k I T S,k K S O,k L K M,k E M E]), ([N B F I,P K M R,N F Q R,P B D G,N G K M,N K L Q,N G I L,N E G J],[k A A G,k A A I,k A A K,k A A O,k A A R,k E D O,k E L F,k E S B,k D E K,k G S K,k I K Q,k G G L,k E F J,k L B Q,k F K A,k L K M,k E M E,k F F G,k I M G,k K T B]),
  ([N K M O,P K M R,P A D E,P D E F,P B E G,N F Q R,N G K M,N D E K],[k A A G,k A A O,k E E A,k E G S,k A A M,k A J I,k K A Q,k J A J,k I G I,k F Q J]), ([P G J K,N F Q R,N E F G,N G I L,N K L Q,P D E F,P A D E,N D E K,P F I L,P B D G,P F G K,N M R S,N E F L],[k A A B,k A A G,k A A I,k A A O,k A A R,k A A S,k A D B,k A L I,k J M I,k G S K,k L B M,k A D A,k A S A,k F J M,k K S O,k M K Q,k F O I,k A B I,k D L S,k M K R,k L K M,k F K A,k L B Q,k E F J,k E I L,k G T T,k G J M]),
  ([N F Q R,P B D G,N M R S,N K L Q,P B D I,P F I L,N G I L,P F J R,P A D E,P D E F,N E F L,N E F G,P F J K,N D E K,P F G K],[k A A A,k A A I,k A A L,k A A O,k M B J,k M E J,k M K S,k E L F,k F J R,k A A M,k K S Q,k L L D,k F G G,k K S S,k M G K,k E G K,k M K M,k M K O]), ([P B D G,P D E F,P F G K,N D E L],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k A L M,k A L Q,k M G D,k M I J,k M I T,k M K E,k M K L,k J D Q,k F J R,k A A M,k D F D,k E K L,k J M J,k M J A,k A S T,k G S K,k E O Q,k F I D,k E L E,k E S A,k F F K,k D L G,k G R B,k L L D,k G T O,k A S K,k A Q S,k A T K,k B G Q,k L L M,k E K A,k E K I,k B S D,k M K T,k F R I,k G B F,k G K D,k I J E,k I J F,k A J S,k I S A,k E G E,k I O F,k L D R,k I S F,k E F L,k I L D,k E L O,k J M I,k L B M,k L R F,k F J L,k F K A,k J S D,k L K M,k E M E]),
  ([P F Q R,N K L Q,N A B D,N B D G,N D F L,P B D I,P E J Q,P A D E],[k A A G,k A A I,k A A L,k A A O,k A A R,k D L F,k A A M,k G B F,k G K D,k G O R,k G T M,k I J G,k I S D,k E G K,k J I G,k M A I,k F I Q,k L K M]), ([P D E F,N D E L,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k A L M,k A L Q,k M F D,k M G D,k M I J,k M I T,k M K E,k M L A,k J D Q,k A A M,k J M J,k E O T,k M J A,k A S T,k G S K,k D L D,k D L E,k D L F,k D L G,k L L D,k B J F,k A S K,k J D O,k M K F,k M L B,k E K A,k D B B,k F G E,k F G G,k L L M,k L L B,k K S S,k F G S,k E J G,k M G K,k E G K,k K A F,k K A O,k F R K,k I G I,k L B K,k F Q J,k L J A,k I T G,k J A A,k J F Q,k J I G,k F I K,k F I Q,k K F L,k L K M,k F F T]),
  ([N K L Q,P D G K,P B D I,N D F I,N K M R,N D E F,N F Q R,N G J K],[k A A A,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k D B B,k F G E,k A A M,k L L B,k L L D,k F G S,k F G G,k K S S,k L G T,k E E J,k E J G,k L L M,k F I K,k L J F,k J E T,k J F Q,k K G J,k I R G,k G J J]), ([N B D G,N K M O,N D F I,N D E F,N F Q R,N I Q R,P A D E,N D E L,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k M B J,k A L A,k A B F,k D K R,k D L D,k D L E,k D E A,k J D Q,k E J M,k A A M,k A G L,k A G Q,k J D O,k D D T,k A S K,k D L G,k D B B,k E D F,k F F T,k F G E,k E K A,k D B A,k F G R,k L I K,k B M J,k D M L,k M L E,k M G A,k D I I,k G Q M,k G S D,k E F T,k E E J,k L I B,k G I M,k G O B,k L L M,k D L O,k E J J,k F I K,k L J G,k I R M,k J E T,k F O F,k K G J]),
  ([P K L Q,P B D G,P F I L,P B D F,N D E F,P F G J],[k A A A,k A A B,k A A L,k G R R,k G S D,k E L O,k E E J,k L R D]), ([N G J K,P B D G,P F J K,P F I L,N D E F,N F Q R,N K R S],[k A A A,k A A G,k A A L,k A A O,k A A R,k F G G,k E L O,k A A M,k K S S,k E E J,k I L G,k G I M,k I R J,k I K T,k G J J,k K G L]),
  ([P J K M,P L M R,P E F L,P B D I,P D J K,P G J K,P F G J],[k A A G,k A A O,k A A R,k A A S,k K L S,k A A M,k J F R,k K G Q,k I R G,k G J J]), ([N M R S,P I J O,P E F I,N K M O,N D E L,N F Q R,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M G D,k M I J,k M I T,k M L D,k J D Q,k F K D,k A A M,k D F E,k E I F,k M J A,k B F E,k G I M,k G O D,k A K S,k E E D,k E E I,k D L G,k G R B,k D L O,k A K Q,k D K Q,k G F S,k A S K,k M L F,k E K A,k M L G,k F I B,k L L D,k M L I,k G G R,k K S L,k E O J,k M L J,k F J K,k F J M,k K S O,k E M E,k I L R,k I M R,k A J K,k F O D,k I G F,k F O F,k E I B,k F Q J,k K G M,k L L L,k E K E,k K M T,k I T O,k B B D,k K T K,k E M M]),
  ([N F I J,N K M O,N D E L,N F Q R,P F G K],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M G D,k M I J,k M I T,k M L D,k D E A,k J D Q,k F J R,k A A M,k D F E,k M J A,k A K S,k E E D,k E E J,k D D T,k D L G,k G R B,k A K Q,k G I M,k D K Q,k D L O,k G F S,k E J G,k M L F,k M L K,k M L G,k L L M,k L L D,k E I D,k E M T,k L I D,k F O D,k I R G,k E J J,k I M S,k F O F,k E M R,k K G G]), ([N L M R,N E Q R,N K R S,P E G I,P B D I,N E F G,N I K O,P E F L,P B D G,P F G J,P G J R,N D E L],[k A A E,k A A R,k A A S,k K R O,k E I D,k F I S,k D F E,k F F K,k G I Q,k G G M,k D L O,k E L B,k F O D,k K G S,k I M S,k E M R])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N E Q R,N K M O,N F Q R,P F G K,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k M F D,k M G D,k M I J,k M I T,k M L D,k M L L,k D E A,k J D Q,k F J R,k A A M,k M J A,k B R J,k G S K,k A K S,k E E D,k B Q G,k G L K,k G S D,k K S S,k D D T,k D L G,k K S Q,k G R B,k B R I,k E F F,k K T D,k A L A,k D E K,k E O O,k L L D,k E F L,k M L F,k E G D,k A Q S,k D G O,k E O J,k F G G,k E G S,k D G M,k J D E,k G G R,k E M B,k M L M,k L L M,k M L J,k F J M,k K I G,k K I M,k E M E,k F F G,k B T M,k G G K,k B T L,k D Q F,k E K R,k I G M,k K O A,k F Q J,k K G M,k J A J,k I L R,k I E K,k F M S]), ([N K M O,N F Q R,P F G K,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k M F D,k M G D,k M I J,k M L D,k M L L,k M L O,k J D Q,k F J R,k A A M,k E O T,k M J A,k E F E,k B Q G,k G L K,k G O A,k G S D,k D L G,k G J J,k G R B,k K T D,k D E K,k L L D,k A J E,k M L F,k I R F,k I K M,k E M R,k E L B,k K S G]),
  ([P B D G,N K R S,N B E L,N D I L,N A B D,N F Q R,P F G J,P K M O,P F J K,P F I L,N D E F,P B D F],[k A A B,k A A G,k A A L,k A A O,k A A R,k M B J,k B M J,k M L I,k M L G,k F J R,k G S K,k K S L,k F I D,k K S Q,k L K M,k E O J,k I M R,k F K A,k I M T,k J I A,k D L J]), ([N K R S,N D I L,N F Q R,P K M O,N I Q R,N D E L,N D E F,N A B D,N B E L,P F G J,P F I L,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k I M M,k D E A,k J D Q,k L G L,k G S K,k D D T,k A S K,k E J T,k M L R,k D L D,k D L F,k J D O,k J I G,k F G G,k F I Q,k K S S,k L I O,k L K M,k E E J,k E J I,k G O B]),
  ([P E Q R,P K M O,N I Q R,N A B D,N D E F,P F I L,P B D F,P F G J,N F Q R,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k M B J,k E F E,k D E A,k J D Q,k L I J,k A A M,k E I F,k D D T,k D L G,k G A M,k G J J,k A E J,k I I Q,k A J K,k I R G,k M L S,k L L D,k L L F,k G S D,k M L G,k D R B,k D L F,k G O B,k G O F,k J I G,k D S G,k F I Q,k L I I]), ([P K L Q,P D G M,N I Q R,N D F I,P K M O,N E Q R,P I O R,N D E F],[k A A A,k A A B,k A A I,k A A O,k D E A,k G S D,k E J M,k D D T,k E E J,k G O B,k K G I,k K G K,k E J I,k J G G,k L I I,k F I Q]),
  ([N B D G,N E Q R,N D E F,N D F I,N F Q R,P K M O,N I Q R,N G K O,N D E L,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k M B J,k D L D,k D L F,k E J M,k A A M,k J D O,k G S K,k B S T,k B T K,k F F Q,k M M A,k L K M,k L L D,k F I Q,k F G G,k J G G,k K S S,k K G K,k E E J]), ([N F I J,P D J K,P B D J,P K M R,N E Q R,N D F I,N E F G,P F I L,N K R S,P J M S,N D E F],[k A A R,k A A S,k E J F,k A L A,k E E J,k L I Q,k E G E,k G I M,k K G G,k D L O,k E J I,k F O A,k K I M,k I M D]),
  ([N F Q R,N D E L,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k M B J,k M F D,k M G D,k M I J,k M I T,k M L D,k M L Q,k J D Q,k F J I,k F J R,k A A M,k B R J,k G S K,k A K S,k E E D,k D G E,k D J A,k K S Q,k G R B,k B R I,k A K Q,k D K Q,k G F S,k M L T,k A L A,k A S K,k M M B,k E J T,k M L G,k L K M,k L L D,k F K A,k M L I,k G G R,k K S L,k E O J,k J D E,k K G R,k K O E,k B B B,k D Q G,k E L T,k B B A,k D L J,k M M D,k G O A,k K O F,k E F S,k E K Q,k G J B,k I K M,k I A J,k F M S]), ([N D E L,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M G D,k M I J,k M I T,k M L D,k M M E,k D E A,k J D Q,k A A M,k E I F,k M J A,k B R J,k A K S,k D E F,k D L G,k G B F,k G K D,k G L R,k G O R,k G R B,k B R I,k E F F,k B J G,k I J F,k B F I,k B G D,k A T S,k J S A,k E G E,k E E J,k J D E,k J M J,k E L E,k I S F,k G S D,k J I S,k L L D,k M L B,k E O J,k I L D,k L D O,k E L O]),
  ([P J M O,P F I J,P F L Q,P B D G,N D G J,N D E I,N F L O,P E F L],[k A A A,k A A B,k A A D,k K O F,k G O A,k B L L,k E F S,k E K Q,k K O E,k G J B,k I K M,k D Q G,k F M S,k I A J]), ([P F I J,P F L Q,N D E F,N E Q R,P B D G,N K L Q,N D G J,N D E I,N F L O,N F Q R,P F G K,N F L M,P E L Q,N K R S,N F Q S,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k M B J,k E F B,k M F D,k M M E,k B S J,k B Q D,k K L T,k K T T,k G L K,k G O A,k B L L,k L A B,k E L O,k F J R,k A A M,k F I D,k F I T,k M M G,k A L O,k L A D,k D G M,k D K R,k D M Q,k G A R,k G L G,k K S Q,k K T D,k F K A,k F J L,k E M B,k I G L,k A K M,k E G D,k L K M,k K R O,k F Q J,k E F L,k L L M,k I T K,k I T Q,k F J M,k K F T,k K G A,k E M E,k F F G,k G G K,k D Q F,k E K R,k E K T,k A D Q,k I F G,k K O A,k K T R,k F T E,k K F R,k F Q I,k A L J,k I L R,k E G S,k F M S,k I T E,k I E K]),
  ([N K M O,P F G J,N K R S,P I J O,N D G J,P E G I,N E Q R,P K M R,N D G I,P B D G,N B E F,N G K M],[k E M E,k B A F,k I L R,k K G S,k K G M,k L I R,k K M T,k E M A]), ([N D G I,N D F I,N K R S,N D E F,N K L Q,P B D G,P F G K,P G J K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k A L A,k M F D,k M M F,k B M L,k G G R,k D Q F,k E K R,k E J M,k E L F,k F J I,k F J R,k A A M,k D F G,k D F E,k F E L,k F I D,k E G E,k D K R,k A L O,k A O M,k B A B,k B R J,k G S K,k D A D,k G F D,k D K O,k B O D,k B J S,k G F L,k G G E,k G G F,k J I T,k D L G,k B R I,k D A B,k D K M,k A S D,k B J R,k A D R,k A K M,k E I J,k G O R,k I R G,k A T S,k I G O,k E F F,k G M J,k K S Q,k G J J,k F T F,k F Q J,k E E D,k E F L,k M M I,k I T K,k K L S,k K S L,k K T S,k E E J,k E O J,k D G M,k G I M,k E M B,k K R O,k L L M,k F J M,k K F T,k M M J,k L K M,k F J J,k F K A,k J R M,k K O E,k B A K,k E L T,k B B A,k M M D,k D L J]),
  ([N D F I,P B D G,N K L Q,P F G K,N K R S,P G J K,N D E F],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k M F D,k M M F,k B M L,k A L A,k M M K,k G G R,k E J M,k A A M,k D E K,k D F F,k D F G,k D F E,k F I D,k D K R,k A L O,k A O M,k A O S,k A I G,k A R J,k G G M,k A T T,k B R J,k D K O,k G G L,k G G O,k G G E,k G G F,k J I T,k J J B,k I R G,k F F K,k L B M,k B R I,k D K M,k F F I,k F F Q,k G O R,k B J R,k G J J,k L L M,k A T S,k M F G,k F J M,k G G J,k D M O,k E E D,k K S O,k M M I,k I G L,k K S L,k E E J,k F Q J,k E O J,k G I M,k K G G,k K G I,k K G K,k I T K,k D L O,k E J I,k F O A,k K G A,k I M B,k I M D,k E M E,k D L J,k L I I,k J G I,k F K A]), ([P F G J,P D F I,N A B D,P G J K],[k A A B,k A A R,k G L G,k K L G,k D K Q,k G F S])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P D G I,P F M O,P D I L,P F G K,P G K L,N D E I,N F G J,N D G J,P J M O,N K R S,P B D G],[k A A G,k A A I,k A A L,k A A O,k A A R,k M F D,k M M F,k A M E,k A I G,k F J R,k A A M,k G G M,k J J B,k I R G,k B T F,k L B Q,k B J R,k G J J,k F F I,k D Q G,k E I L,k A D G,k G F L,k J B L,k I G L,k D L A,k K I O,k F Q J,k J I D,k I T T]), ([N M O R,N G K R,N K R S,N K L Q,P E G I,P F G K,P G K L,P D F I,P D I L,N D E I,N F G J,N D G J,P B D G],[k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k M B J,k E M I,k F I O,k M F D,k M M F,k B A B,k F E R,k F J I,k F J J,k F K A,k D L G,k G F D,k M M O,k I R G,k J R M,k A R K,k B A F,k E K Q,k G J J,k E L J,k G F L,k L F D,k K G S,k D K S,k D E O,k L I Q,k J F E,k L K T,k F E G]),
  ([N D G I,N E Q R,N K M O,P D F I,P B D K,N K L Q,N J K M,N K R S,P E L Q,N G K R,P F G K,P G K L,N D E G],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k A R K,k F I O,k M F D,k M M F,k D Q F,k E F F,k E K R,k F J R,k D F E,k A K Q,k G F L,k J B R,k A D G,k G F A,k D K S,k G O T,k K G S,k L F D,k I G L,k J Q A,k D E L,k L I R,k D E T,k F Q J,k E L I,k E L L,k I T K,k K I A,k K E S,k L L M,k F I K,k J A E,k L K S,k J I O,k J I Q,k F D M,k F E J,k K F S,k L J L,k E L K]), ([P B D G,N K L Q,P F G K,N K R S,N D E F,P G J K],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M M F,k M M L,k G G R,k A A M,k D F D,k D F E,k F I D,k F I T,k M M M,k B A B,k G T M,k G T O,k G F A,k E E D,k D L G,k B E E,k J M Q,k J Q A,k B E B,k A O O,k B J S,k G E L,k F I I,k G E G,k I R G,k B J R,k E F F,k G J J,k K G D,k E E B,k E M I,k M M Q,k A I J,k L K M,k D G D,k E L S,k D A S,k M M R,k G G K,k G G M,k F F G,k F F K,k G I E,k L L M,k A O J,k F I K,k E G S,k K G M,k K I M,k E K E,k D O G,k I M B,k J B L,k I G L,k F O A,k D O O,k F Q J,k I E J,k J A J]),
  ([N G I K,N F G J,N D E I,P E L Q,P E G J,N I K O,P D F M,N K L Q,N I K M,N K R S,P F G K],[k A A G,k A A I,k A A K,k A A O,k F A G,k F F G,k F F I,k M F D,k M M F,k F J I,k A A M,k G F E,k G F D,k L K M,k F E R,k F K A,k J I D,k J R O,k D S B,k I A G,k I A M,k I T T,k I G L,k F Q J]), ([N F G J,N K L Q,P D G J,N K R S,P F G K,N D Q R,P D G I,N D E I,P E L Q,P E G J,P E I K,N E Q R,N J K M,P F J K,N J R S],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k A R R,k M F D,k M M F,k B D R,k F B E,k F J I,k F J R,k A A M,k D E K,k D F E,k F I T,k F T B,k G G A,k G F E,k B D T,k G F D,k K I O,k G F A,k A B B,k D L A,k J Q A,k K E T,k D M E,k L L M,k F I K,k K I M,k M M T,k B T M,k G J K,k J L O,k B T L,k D S A,k F A B,k F A D,k I E I,k I G R,k L I Q,k L I R,k F Q J,k F B B,k F B D,k J A E,k J R O,k J I R,k F K A,k L K M]),
  ([N J M S,P I M O,N D F I,N E L O,N I K S,N D E F,N K L Q,N F K O,P J M O,N G J M],[k A A D,k M B J,k F G Q,k F F B,k L K T,k K O D,k D E O,k E E J,k E J Q,k J R L]), ([N M O R,N I K R,N D E F,N K L Q,N D F I,N J K S,N K R S,N E L O,N I K S,N F K O,P B D F,N B Q R,P E G J,P E G I,P D G M],[k A A A,k A A B,k A A O,k M B J,k E J K,k F I Q,k F J J,k F K A,k B Q F,k J G J,k J R M,k J R O,k I T O,k M O B,k D G K,k K T O,k L I Q,k L K T,k E E Q,k E J F,k F F O,k F T R,k G O A,k K T L,k D R D]),
  ([N F I J,N K M O,N E Q R,N D F I,P F G J,P E F K,N K L Q,N J K M,N K R S,N I K R,P F I M,N E L M,P F I R,N D E F],[k A A G,k A A I,k A A K,k A A O,k A A R,k M B J,k D O S,k E J G,k B L K,k F D O,k E J K,k F J E,k E E J,k E J M,k A D D,k L I R,k B M J,k J Q B,k K E R,k K G J,k J T M,k M M F,k L L M,k I G L,k F J B,k F Q J,k K G M,k L K S,k I T K,k K M S,k K M T,k F F Q,k F G S,k K F Q,k L J L,k E J R]), ([P G I K,P B D F,N K R S,N B Q R,P E F K,N E Q R,N K L Q,N J K M,N D E F,N F L M,N D F I,P F G J,N E L M,P D G J,N D Q R,N F Q R,N I K O,N J K S,N E L O,P E G J,P E G I,P D G M,N F Q S,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k D G M,k J Q E,k K G S,k A R M,k B T A,k E J M,k F J D,k A A M,k F F E,k D F A,k J D O,k J D R,k G S K,k K G O,k D E T,k I T K,k I T Q,k M O D,k E J S,k L K M,k D E L,k D G D,k E J O,k F E T,k M O E,k G O A,k K R Q,k K S F,k E E M,k L L M,k F J B,k K F R,k L K S,k E K E,k K M S,k K O A,k I T O,k F F D,k K T M,k L K K,k F F R]),
  ([N K L Q,P G J K,N D E F,N K R S,P F G K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k B M L,k M F D,k M M F,k M M S,k F J I,k F J R,k A A M,k D F E,k A G K,k A L O,k A G B,k D L B,k D L D,k D L F,k G F D,k D K O,k G T M,k G F A,k E B I,k J B I,k J E F,k D K M,k B F O,k B D A,k J I T,k G E Q,k B B T,k G O R,k A M K,k A I T,k A R E,k A T R,k J M S,k J Q F,k G I K,k G F G,k G F I,k B J S,k G E L,k K G O,k K J G,k B J R,k J B O,k D G M,k K I O,k M O A,k G L G,k G M L,k M M M,k D K Q,k D M O,k E J J,k G G E,k G G J,k I G L,k F Q J,k I T K,k M O F,k F F I,k B R A,k K F B,k B Q T,k L L M,k I T O,k F J M,k J G J,k K F R,k F I Q,k E K E,k L K M]), ([P G J K,N K R S,P F G K,N D E F],[k A A B,k M O G,k D A Q,k G R R,k D A O,k E E D,k G M O]),
  ([N D F I,P K L Q,N G J K,N M R S,P I O R,N D E F,N A B D,P D E L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A L A,k D K R,k B T A,k G M D,k G S D,k E J M,k F A R,k F G E,k A A M,k A O M,k F F F,k A O E,k D L G,k E E J,k B R J,k M L G,k E G K,k I R G,k G O B,k G O J,k D L E,k D L F,k G J J,k E J J,k M M A,k L J G,k F F T,k K G J,k K I S,k J E T,k F I K]), ([P I Q R,N J L M,P K L Q,N A B D,N M R S,P E G M,P J L Q],[k A A A,k A A B,k A A G,k A A O,k A A R,k A A S,k M F O,k G M D,k G Q M,k L G O,k A A M,k B K L,k D L G,k B J F,k G K T,k G T J,k B J D,k A K K,k I T B,k K E O,k D M M,k F B T,k J F L,k J O K,k D K Q,k M G E]),
  ([P G K M,P D F I,P F G K,P K M Q],[k A A R,k A A S,k M F D,k G L J,k K L O,k D K Q,k G F S]), ([N K M O,N J L M,N A B D,N M R S,P K L Q,P K M R,N G J K],[k A A A,k A A B,k A A K,k A A L,k F F T,k D F S,k G K L,k D B B,k D G D,k E S E,k L I K,k D F R,k D B G,k I L M,k M O K,k E F Q])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P I Q R,P D F M,N D E G,P F G J,P B F G,P K L Q,N A B D,N M R S,N J L M,P J L Q],[k A A A,k A A B,k A A G,k A A I,k A A O,k M F O,k G J O,k M O K,k G Q M,k L G O,k A A M,k B K L,k E L R,k A O D,k E F Q,k L R R,k G K T,k G T J,k B J D,k A L S,k I T A,k J R B,k L E E,k F E R]), ([N E G M,N E I L,P D F M,N G K L,N K L R,N D E G],[k A A I,k A A O,k A O D,k E F Q,k A L S,k L E G,k J R B,k F E R]),
  ([N B D F,N D E G,P F G J,P K L Q,N M R S,P J L Q,P F G K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k A A S,k M F D,k G Q M,k B L M,k D F Q,k A A M,k A B D,k D K Q,k D L A,k A K Q,k G L E,k G L I,k J B E,k F F J,k G E L,k D G R,k J O K,k D M G,k F B T,k M O O,k L I J,k F I E,k M O Q,k K D J,k K E A,k L K F,k G E O]), ([P D F M,P F G M,N D E F,P J K R,N I K M,P K L Q,P B D F,N J L M,N K L R,N D K M],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k A A S,k I Q J,k A T L,k L G S,k G K L,k G Q M,k B D G,k A A M,k I Q K,k G G D,k F Q E,k I Q I,k A T Q,k B R Q,k F E M,k D E B,k A T G,k G K S,k I L B,k G J D,k E G B,k J O J,k G E L,k D M O,k K D K,k I B R,k E G J]),
  ([P E J K,P A D E,N D E F,P J L Q,P B D F,P M O R,N G J M,N K L R,P K M O,P D E L,P K L Q,N E I L,P J K R],[k A A B,k A A G,k A A I,k A A K,k A A O,k G R D,k A L R,k A O S,k B K I,k K D K,k J T G,k A A M,k B F B,k F S F,k I G K,k K M O,k L K F,k F Q J,k E E S,k F E M,k L K Q,k I T K,k F T S,k G G D,k F G M,k B K M,k D Q A,k K M M,k F E D,k D R E,k F T D,k G O L,k E J T]), ([N L R S,N I Q T,N K L R,N G M O,P K O S,P K M O,N E J L],[k A A A,k A A B,k L K Q,k E T M,k D E A,k F I R,k L K A,k L L E]),
  ([N J L R,N F J L,P M O R,N D E F,P F M R,N E J L],[k K R K,k K E J,k E F D]), ([N E J L,N G M O,P B D F,P F G K,P K L Q,N K L R,P D F I,P K O S,P K M O,N D E F,P F M R],[k A A A,k A A B,k A A I,k A A K,k A A O,k A A R,k M M F,k D E A,k G M D,k F I Q,k A A M,k G F S,k A L R,k A Q M,k K M O,k B F Q,k A O E,k E E S,k M Q B,k G T G,k F E M,k M Q A,k J T A,k G E O]),
  ([N G M O,N I Q R,P K L Q,P B D F,N D E F,P J L Q,N G J M,P K M O,P J K R,P F G K,P D F I,P K O S,N D F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k M F D,k M M F,k A I A,k E J B,k D E A,k G Q M,k L I J,k L G L,k F I Q,k A A M,k G F S,k L G T,k D D T,k D F O,k L I O,k L L M,k G I D,k B B Q,k B B O,k D L K,k M O S,k E K M,k M Q D,k A Q K,k B K D,k B K L,k G E R,k B D B,k G E T,k B K K,k E G J,k I R I,k G J J,k K I T,k D O K,k I G L,k M O T,k F Q J,k A O O,k F S D,k J A A,k E G B,k K R A,k G J D,k E J T,k I L B]), ([P E G M,N D F G,N D E F,P K L Q,P F G K,N G J O,P B D F,P J L Q,N G J M,P K M O,P J K R,P D F I,P K O S],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k G Q M,k L G L,k A A M,k G F S,k L G T,k D F O,k L L M,k M O K,k M Q E,k D B G,k J R D,k J R I,k K M L,k K M M,k G E L,k G J I,k D O Q,k E E Q,k E F S,k G O L,k L I M,k E J T,k M D G,k I B M,k F O A]),
  ([N K L R,N E J M,P K L Q,N D F G,N G K L,P E F G,P B E I,P J L Q,N K R S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k M B J,k D B S,k E I O,k F I E,k L S G,k D E A,k L G O,k D B O,k F G T,k F I A,k A A M,k D D J,k M F D,k M O I,k L G M,k G T G,k G T J,k L L M,k D D I,k F G G,k F I K,k E J E,k M O M,k K E I,k K E K,k D G E,k G E R,k M F O,k E G J,k K D Q,k G J I,k M F L,k D M B]), ([P K L Q,N K R S,P F G K,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M M F,k M O I,k D F S,k G K L,k G Q M,k L G O,k D I I,k D F Q,k F J R,k A A M,k A L O,k B M Q,k B S T,k D B B,k E L O,k E S E,k F G E,k F G G,k D F R,k G T J,k F F I,k I L M,k L G T,k D E R,k L L M,k M O J,k M O R,k M O L,k G F S,k I L O,k D A R,k F I K,k F D I,k A S E,k D G R,k M O M,k M Q F,k B I G,k E F Q,k L R R,k K M L,k I L D,k E E G,k G M O,k M Q G,k L I J,k G J G,k M F O,k J S S,k K E K,k L F Q,k E J E]),
  ([N E F G,P G M O,P I O S,N A B D,N D E F,N G J K,N K R S,P D E L],[k A A A,k A A G,k A A I,k A A L,k A A O,k A A R,k A K S,k E E G,k F G G,k A L O,k D F L,k A A M,k A K Q,k K M L,k K M R,k G T M,k D K Q,k A S S,k K R T,k G F S,k J I T,k I R B,k G O R,k G J J,k K S S,k M L I,k E E J,k D L F,k K G K,k J G G]), ([P K M O,N K R S,N D E F,P F G K],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k M F D,k M M F,k M O I,k M Q I,k L G L,k A A M,k A G K,k B M Q,k D B B,k F G E,k F G G,k F I D,k G T M,k A G J,k B L M,k B T D,k L L B,k L K M,k F F R,k F I Q,k M Q J,k G M J,k J M Q,k B J S,k G E L,k B J R,k A J K,k I Q T,k G J J,k G I K,k K I L,k J L T,k A O G,k J B E,k E G J,k M F G,k M F J]),
  ([P E F G,P J K M,N M R S,P F G K,P G K L],[k A A A,k A A E,k A A G,k A A K,k A A O,k A A R,k M G D,k J M Q,k F K D,k A A M,k B J S,k G F B,k G R B,k J Q A,k L I K,k F I K]), ([P I Q R,N K M O,P E K L,P A D E,P F G K],[k A A G,k A A O,k A A R,k M M F,k A A M,k G B R,k G M G,k G R B,k G T M,k A F O,k I K J,k B D A,k I F S,k M I I,k E G S,k K F G])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N K R S,N D E F,P F G K],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M M F,k M O I,k M Q I,k M Q K,k A A M,k D F E,k A L O,k B S T,k F G G,k E T S,k F I D,k F F T,k G F A,k F F G,k L G T,k L L M,k M Q L,k A K S,k D M O,k A K Q,k M Q M,k D K Q,k L I K,k G G E,k F I K,k K L T,k K L O,k E E J,k G F S,k J Q B,k J R T,k A S M,k J B Q,k G O R,k E K A,k D L G,k M L I,k M L E,k D L E]), ([N L M R,P B D F,N F I K],[k A A L,k A A O,k A A R,k A A S,k F J R,k F D J,k L I D,k G F S,k E J J]),
  ([P G K L,N E F G,N D E F,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k M B J,k A K S,k E E D,k E E F,k E E G,k M F B,k M M F,k M Q O,k D E A,k F J R,k A A M,k A K Q,k E F F,k B O E,k D D T,k D K O,k G R T,k G T F,k L L D,k D K Q,k D K M,k D D G,k D F T,k G O S,k G Q M,k G R R,k G S D,k K O M,k G G D,k B T K,k D A T,k E E J,k F F Q,k F G R,k G O B,k G O K,k M Q Q,k D I B,k L L M,k D J J,k M O J,k D J K,k L J J,k G F S,k G F T,k M O M,k K M L,k L K E,k K M O,k F I Q,k K Q S,k A T M,k D Q A,k K Q T,k E E R,k E K M,k E F D,k G O L,k K D D,k E J T,k G A J,k I D E]), ([P E I L,P B D F,P K L Q,P M O R,N I Q R,P J M R,N F I L,N I K M,P L R S],[k A A A,k A A B,k A A K,k A A O,k A A R,k D E A,k G Q M,k A A M,k G E L,k D D T,k G R A,k E F S,k E G B,k K R B,k L I G,k G J D,k E K B,k I L B]),
  ([N I L R,P E F M,P M O R,N I Q R,P K L Q,P B D F,N I K M,N M R S,N E I L,P A D E,P J M R],[k A A A,k A A B,k F J B,k K D G,k K D L,k D E A,k G K L,k L I F,k E K M,k D D T,k I Q F,k I Q J,k G J I,k F Q E,k E G J,k I B R]), ([P E F M,N M R S,N I Q R,P B D F,P L R S,P M O R,P K L Q,N I K M,N E I L,P A D E,P J M R],[k A A I,k A A O,k A A S,k M Q T,k E G F,k A A M,k G K S,k L K F,k I Q K,k F S F,k E K M,k K D S]),
  ([N E F G,N I Q R,N D E F,P F G K],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A L,k A A O,k A A R,k M B J,k A K S,k D M O,k E E G,k M F B,k M M F,k M Q O,k M Q R,k D E A,k L I J,k D F Q,k F J I,k A A M,k A K Q,k D A O,k D B O,k F G T,k F I A,k F I D,k D D T,k F I E,k L E F,k D K Q,k B T B,k D A Q,k D G R,k L L M,k G S D,k B T R,k D A R,k F I K,k E E J,k F F Q,k F G O,k M O M,k G O B,k M O J,k G F S,k K M L,k F I Q,k L I O,k M Q S,k M R A,k E F D,k K Q T,k K R I,k L K E,k G F T]), ([P E F G,N D E F,P F G K],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M G D,k M Q O,k D E A,k L G K,k D F Q,k F J R,k A A M,k D F E,k A L O,k D D T,k G M R,k G T F,k L L D,k G F A,k D B Q,k D F S,k G K L,k G M O,k G Q M,k J Q A,k D F R,k B T G,k D A O,k F I A,k D B M,k B T R,k D A Q,k E S G,k F A T,k L L M,k D B E,k F F Q,k B D O,k I L M,k I L Q,k F G O,k M O J,k G O L,k M O R,k E K A,k G F S,k I L O,k I L B,k A S E,k M F T]),
  ([N D E F,P F G K],[k A A G,k A A O,k A A R,k A A S,k M B J,k M F D,k M Q O,k M R D,k A A M,k A K S,k M R B,k L L D,k A K Q,k G K T,k G R B,k D K Q,k A K K,k M G E,k D M M]), ([P M O R,N E J M,P K L Q,N D F I,P I J M,N I Q R,P K M O],[k A A A,k A A B,k A A K,k L I M,k L I O,k D E A,k G S D,k E G Q,k E J I,k D D T,k I L F,k G J R]),
  ([N E I L,N D E G,P B E F,P F I L,N B F J,P K L Q,N A B D,N D F I,P I J M,N I Q R,N I L R,N M R S,N D F G,P J M R,P E G L],[k A A A,k A A B,k A A I,k A A L,k A A O,k A A R,k A A S,k D R M,k K D L,k B G M,k G S D,k F J R,k G I M,k D E E,k L D J,k L D L,k A E G,k E F J,k E F L,k G Q I,k J O R,k E L O,k F I K,k L I F,k M O M,k M R F,k F I Q,k J R D,k D O E,k L R R,k M J J,k I L G,k E G J,k F O I,k G J I,k A B I,k D M B]), ([N D E G,P L R S,P K L Q,N A B D,P J M R,P F G I,P D E F,P D E L,N M R S,N D F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k A O A,k D K Q,k D E A,k D F S,k G K L,k G M D,k G Q M,k G S D,k E F F,k A A M,k A F T,k D D T,k D F R,k I L L,k D L G,k G O S,k E Q T,k G K A,k K O Q,k K O T,k K Q D,k G D I,k G S M,k G D Q,k G D T,k E Q I,k E Q K,k E Q M,k E R O,k D E G,k G F S,k G S L,k M R G,k B J D,k B J S,k G E L,k G E R,k B J R,k D O F,k E G K,k M J I,k I G L,k G J I,k J S G,k D G B,k L I G,k F Q J,k F R K,k F I Q,k J A B,k L B K,k A O T,k B S Q,k K A F,k K A G,k J Q K,k A Q O,k D M B,k L R R,k D L J,k F O A,k G I I,k A J G,k I L D,k E O J,k E L M,k G Q I,k L D D,k E B K,k L A S,k L D F,k L K E]),
  ([P L R S,P J M R,P K L Q,P F G K,N M R S],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A S,k M F D,k M M F,k M R E,k D E A,k G K L,k D F Q,k A A M,k A G A,k G D B,k D D T,k I L L,k G T G,k E O T,k E Q T,k E R B,k D G T,k G R I,k G K A,k K O Q,k B R Q,k G D I,k B O D,k G G D,k E Q M,k G S A,k A S A,k G S L,k M R I,k I L K,k E S E,k E S F,k G R R,k L D E,k D A O,k E I L,k G E I,k G J Q,k L D F,k L D J,k K B E,k I L E,k A Q Q,k D O J,k E G K,k A Q O,k J S G,k K B D,k D L J,k F R K,k G I I,k L A R,k E O J,k L J R]), ([P D E G,N L R S,P F G I,N F Q R,P K L Q,N G K O,P G K L,N B F J],[k A A A,k A A B,k A A K,k A A L,k A A S,k G L B,k D E A,k I L K,k E S L,k D D T,k E S E,k G R I,k L D D,k G E D,k E R T,k E S A,k L J D,k K S I]),
  ([N I L R,P B D G,N G I K,N L R S,P K O S],[k A A R,k F F M,k L J D,k G G M,k E L B]), ([P G J K,N L R S,N K L R,P F I L,N F Q T,P F G I,P D E L,N G K O,P K L Q,N D E G,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A S,k F I E,k F J A,k F K E,k E F L,k G L T,k G M D,k G Q I,k E F F,k G R I,k L B L,k J T Q,k D L D,k D L G,k D O A,k E F J,k A R F,k G I A,k I G L,k F S M,k E M G,k F Q J,k M J Q,k M R L,k J A A,k K G T,k A O O,k M J F,k J O R,k E M E])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N A B Q,P E G K,N D E K,P K L Q,P G K L,P D E F],[k A A A,k A A B,k A A I,k A A K,k A A R,k A A S,k I I D,k J S B,k G Q M,k I G I,k D O F,k D O K,k G E L,k J O R,k J R F,k D S Q]), ([P J M R,N M R S,P K L Q,P F G K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A S,k M F D,k M M F,k M R E,k M R J,k D E A,k G K L,k G S D,k F K D,k F J R,k A A M,k G D B,k I L L,k E O T,k E Q T,k G B E,k G K A,k K O Q,k K O T,k G D I,k G S M,k G D Q,k E Q I,k E Q J,k E Q M,k L I J,k L I L,k D I S,k E T T,k F I E,k D I R,k B L A,k G E T,k B K T,k I R T,k G K D,k K S Q,k M R K,k E F L,k J S B,k M R O,k G E A,k F Q J,k M R M,k I T G,k I T K,k B I D,k D A T,k E L O,k F G E,k F G G,k K F K,k M J T,k K J E,k D L F,k D O L,k J G E,k M G K,k F I Q,k E G K,k L I M,k D S K,k E G Q,k F G M,k L B D,k K J D,k L K Q,k F G Q,k F F T,k M O M,k J O F,k L L G,k L B J,k F G S,k L I S]),
  ([N B D G,P G J M,P F G K,N F Q R,P L M R,N D E K,P K L Q,N D E J],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M F D,k M R E,k D F S,k G M D,k G Q M,k D I I,k E G K,k A A M,k D L D,k A L E,k D L G,k D G F,k J S G,k A M K,k G L T,k J F O,k A R R,k G E A,k J O Q,k D S O,k K O S,k G E L,k I I B,k G D Q,k E F T,k F Q J,k J O D,k J A A,k B S M,k L B I,k L B K,k M J D,k L J A]), ([N L R S,N F Q T,P F I L,N K L R,P F G I,P D E L,N G K O,P K L Q,P G J K,N A B D,N F Q R,P G K L,N B F J],[k M R M,k M R K]),
  ([N M R S,P K L Q,P F G K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M F D,k M M F,k M R E,k M R Q,k D E A,k D F S,k G K L,k G S D,k D I I,k D I J,k F K D,k F J R,k A A M,k G D B,k E O K,k E T O,k F F A,k F G O,k D D T,k D F R,k I L L,k D G F,k G F A,k E O T,k D E E,k E Q T,k B K O,k G E S,k B K J,k G R I,k D B F,k G K A,k K O Q,k K O T,k K Q B,k B K K,k M F O,k E G K,k B K D,k D A O,k G D I,k G D Q,k G D S,k I R T,k L I J,k J S G,k G E T,k G J Q,k D R B,k E Q M,k E R M,k G K D,k G E A,k A E J,k K S Q,k M R R,k A E I,k G G S,k G I A,k E L O,k B B J,k D Q I,k J I A,k G R R,k L D D,k M R S,k B B I,k F K A,k D M E,k G S L,k L B K,k D L L,k A B O,k B S L,k K A J,k F Q J,k J O F,k D O L,k F J M,k J A E,k K A I,k B B F,k E G S,k E M K,k L I I,k K A E,k E L A,k E R S,k F T G,k F R O,k L D M,k E F Q]), ([P K L Q,P F G K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M M F,k M R E,k M R T,k D E A,k G M D,k G Q M,k D I J,k F J R,k A A M,k G D B,k D D T,k D L G,k G F A,k L L M,k E O T,k G I D,k E T D,k F F K,k L I D,k G R I,k G E L,k B B R,k E L B,k E F T,k E O D,k G G M,k L I B,k K F D,k D L D,k F G R,k J F T]),
  ([P G J K,P E G K,P D G J,P F G K],[k A A B,k A A K,k A A R,k B I A,k M R E,k G E Q,k A L E,k A M K,k A R R,k J M I,k K L G,k G D Q,k B R J,k B R I]), ([P E J K,N E F L,P D E F,P L R S,P D E L,P J K R],[k A A G,k A A K,k A A O,k A A R,k K A F,k A A M,k G T M,k L B K,k K F F,k G E A,k I R T,k K A O,k G K D]),
  ([P F I Q,N G J K,P E G K,N K L Q,P E G M,P D E F,P L R S,P D E L],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k A G K,k G D I,k A A M,k B R I,k E Q M,k G I J,k G T M,k L L D,k G D Q,k G S L,k F G G,k J L I,k L G T,k M S D,k L L M,k E G K,k J R I,k A O E,k F I Q,k G E L,k L K M,k J O R,k E T K,k F I K,k L I F]), ([P L R S,P E G M,P F G K,P D G J,N B E G,P D G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M M F,k M R E,k M S A,k D E A,k F J R,k A A M,k A G K,k F E L,k G T G,k G T M,k L L D,k G I J,k G D O,k J L G,k E B L,k M S B,k F G G,k M S E,k L G T,k B R J,k L L M,k E J L,k K L O,k A K T,k F I K,k G E L,k J R D,k F I Q,k L K M,k E R E,k F F T,k K R J,k K L Q,k G D L,k E Q T]),
  ([N F I Q,N F Q R,N G J K,P E G M,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M R E,k M S A,k D E A,k A A M,k B R J,k F E L,k D E F,k G T M,k E J L,k F D J,k K L O,k G D O,k G T J,k A K T,k L L M,k G E L,k F I K,k J R D,k F I Q,k L K M,k E R E,k F F T,k K R L,k K L Q,k G D M,k E Q T]), ([N K M O,N E F L,P E G K,N M R S,N I Q R,N F Q R,P L M O,N G J K],[k A A A,k A A O,k F F T,k F K I,k L I K,k K T I,k F I K,k J O E]),
  ([N F Q R,P E G K,P E G M,N L R S,P D G M,N G J K,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k B M Q,k M F D,k M R E,k M S A,k M S G,k D J T,k D B B,k F G E,k A A M,k B L M,k A G A,k B R I,k G D I,k D K A,k L L B,k G S M,k L L D,k G D Q,k E Q M,k F G S,k F G G,k J M J,k G F S,k K S S,k L G T,k A S M,k E J G,k L L M,k A S L,k L J A,k D L G,k K S I,k F F J,k M S I,k L K M,k F I Q,k J I G,k J R D,k J A A,k G E L,k K A M,k F Q J,k D O F,k I G I]), ([N G J K,N B D G,P F G K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k D T Q,k M F D,k M M F,k M R E,k M S A,k D E A,k A G B,k D B B,k F G D,k A A M,k D L E,k D L F,k L R R,k A G A,k D E K,k E T S,k D E F,k D B A,k G T M,k L L D,k M S F,k G T L,k G T J,k E B L,k F G G,k D J S,k F G F,k M S J,k G G I,k G K D,k K T Q,k J K B,k I R T,k A J S,k D L G,k B J R,k K F F,k K F I,k I O D,k I S D,k E G K,k J R I,k D O L,k I R S,k F I Q,k M I I,k L K M,k K E Q,k E G S]),
  ([N B D G,P F G K],[k A A K,k M F D,k M S K,k A G D,k D L D,k J B K,k M S B]), ([P F Q R,P E G K,N K R S,P B D G,P G K L,P D E L],[k A A G,k A A K,k A A O,k A A R,k M B J,k B S S,k A A M,k B S R,k G K D,k G T M,k L A F,k I R T,k A J S,k K F E,k I O F,k E M I])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N E L Q,N E G J,N K M O,N K L Q,P B D G,N F Q R,P D E F,N I Q R,P I K M,P E G K,P G J K],[k A A G,k A A K,k A A O,k A A R,k A A S,k M B J,k A A M,k B J R,k E T S,k F E L,k F I D,k L L D,k B J S,k K D T,k B I I,k G D O,k G E G,k E T D,k J O R,k E M I,k B G M,k E R E,k D O A,k L L M,k I Q A,k F I K,k A K K,k K E D,k K R F,k M K Q,k A K J,k E G S,k F Q S,k I F F,k E Q M,k A B T,k F O I,k F Q J,k I E L,k J A M]), ([P K M R,P A D E,P B D I,N F Q R,N E F L,P F J K,P F G K,N G I K,N K M O,N B Q R],[k A A O,k A A R,k A A S,k M B J,k K T F,k K S O,k M R E,k M S A,k M S L,k F F G,k A A M,k F F T,k E M E,k F Q L,k E T S,k K T B,k G T K,k B A F,k B F S,k M Q M,k I M G,k G G M,k E R E,k J A M,k K R F,k F Q S,k E Q M,k F O I,k M K S,k I E L]),
  ([N E I L,N K M R,P E G K],[k A A O,k A A S,k M B J,k A A M,k E T D,k J O R,k L L M,k F I K]), ([N M R S,N I L R,P E G I,N E F L,P E J K,P G J K,N F Q R,P A D E,P F I L,P F G K,N D E K,N K M R],[k A A E,k A A L,k A A O,k A A R,k A A S,k M B J,k M R E,k M R T,k M S L,k F J M,k F K J,k F K D,k F J R,k F I T,k J O F,k L B M,k K S Q,k J M G,k B S M,k G G M,k J S A,k B A F,k E L B,k F R K,k E M G,k L B K,k L J D]),
  ([N E F L,N K M O,P F G K,P E G K,P G J K],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M M F,k M R E,k M S A,k M S L,k B I A,k B M L,k M S B,k J M I,k F J R,k A A M,k D F E,k E T S,k F I D,k F I T,k B A B,k L L D,k G F A,k G E G,k D L G,k M S M,k D O A,k E F F,k M Q M,k J M G,k F F G,k F F I,k M S O,k I G L,k F Q J,k I T T,k M S Q,k M S R,k A O O,k B F D,k F S D,k J A A,k A O J,k M S S,k L L M,k K F B,k L I D,k E G D]), ([N K M O,P E G K,P F G K,P G J K],[k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k M B J,k M R E,k M S A,k M S T,k A A M,k G D B,k F E L,k G D Q,k G T M,k E O T,k G D O,k K O R,k E R E,k F F K,k L B M,k K S A,k L L M,k F J M]),
  ([N G J M,N D E G,P G J K,P D E F,N D F G],[k A A B,k A A K,k A A R,k E F J,k E I L,k J M I,k K L G,k G D Q,k B R J,k B R I]), ([P E G K,P G J K,P F G K],[k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k M B J,k M M F,k M R E,k M S A,k M S L,k M T A,k F J I,k A A M,k A G A,k G D B,k F I D,k F I T,k G F D,k G T M,k L L D,k E O T,k G E G,k G F L,k J R Q,k L K M,k M S M,k E F F,k M T B,k F K A,k J R O,k L B Q,k D O A,k G G M,k J S A,k K O R,k K S I,k F R K,k F R F,k J M G,k B A F,k E L A,k E M F,k E M I,k L J B,k K A D,k L B K]),
  ([N F G J,N E G L,N K R S,N G L R,P B D J,N F I K,P F I L,N B F G],[k A A K,k A A L,k A A R,k D M E,k I L E,k F O I,k E G K,k I M I,k K B D,k E O J]), ([N F Q R,P K M R,P G J K,P J M O,P G I L,P F G K],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A R,k M B J,k K S O,k M F D,k M R E,k M S A,k M S L,k M T D,k F J R,k A A M,k D A D,k D B M,k G D B,k G G M,k D R J,k E F K,k E S K,k K S Q,k L L D,k D A B,k E O T,k E Q F,k E K Q,k G A B,k L K T,k J Q R,k G E I,k G J L,k K S I,k B M A,k E T Q,k L I Q,k L I T,k L J I,k K S G,k G S A,k K S K,k E L A,k J G Q,k K T B,k D L J,k M T E,k K S L,k E O J,k E T L,k M G M,k G E Q,k D O J]),
  ([P K M O,P G I L,P G J K,P F G K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k B M L,k M F D,k M M F,k M R E,k M S A,k M S L,k F J R,k A A M,k D A D,k G S R,k G D B,k D E K,k E T S,k F E L,k F I D,k G G R,k D J A,k L L D,k G S S,k L K M,k E O T,k B O D,k B A B,k F K A,k K O R,k B M A,k D L G,k M T F,k G K D,k A J S,k I R T,k I S B,k I S D,k I O D,k I O J,k B J R,k K F G,k E M R,k J I I,k D O K,k D L J,k M G Q]), ([P F Q R,P A D E,N K M O,N I Q R,P F G K,P B D I,P F L Q],[k A A G,k A A O,k A A R,k M B J,k M M F,k M S A,k A A M,k E T S,k G B F,k G K D,k A F G,k I J I,k I S D,k I F L,k B J R,k E G S,k M I I,k K E D]),
  ([N M R S,P E J K,N E G L,N F Q R,P F G L,N K M R],[k A A E,k F J M,k F K D,k J O I,k K S R]), ([N L M R,N F Q R,P B D I,P F G I,N K R S,P A B F,N E G I,N E F L],[k A A E,k A A L,k A A O,k A A R,k A A S,k E R J,k F I S,k F J R,k D F E,k L I D,k F O J,k E R T,k I O G,k K S G,k E M R]),
  ([P A D E,P G I L,P G J K,P F G K],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k M F D,k M R E,k M S A,k M S L,k M T D,k M T G,k F J R,k A A M,k D A D,k F Q L,k F E L,k G G R,k E S J,k F K I,k L L D,k D A B,k G S S,k E O T,k B O D,k B A B,k G A O,k G J L,k K O R,k D L G,k F R F,k M T I,k K S O,k K S Q,k D R K,k E F L,k G A B,k F R R,k G T T,k M T K,k K S R,k L L M,k E S Q,k F J M,k M T J,k K T I,k E G K,k K L S,k I D J]), ([N F Q R,N A D E,N D G I,N M R S,N E G O,P I M R,P G K M,P F G K],[k A A D,k A A K,k A A L,k A A O,k K S O,k M R E,k F J R,k F A A,k G D B,k K S Q,k E O T,k B I M,k K S J,k D O L,k J F D])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P G I L,P G J K,P F G K],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M R E,k M S A,k M S L,k M T D,k M T G,k M T L,k F J R,k A A M,k D A D,k D F F,k D F D,k G D B,k E T S,k G G M,k B I B,k E S J,k D O B,k D A K,k E O T,k B G I,k G E J,k B M I,k K O R,k D O F,k G S B,k G E L,k G E M,k E T D,k L L M,k E T G,k M T M,k G K D,k A J S,k I R Q,k I O D,k K D A,k D O L]), ([P F Q R,N E G K,N G I L,P K M R,P E K L,P D E F,P D E L,P F L Q],[k A A G,k A A I,k A A K,k A A O,k A A S,k E S B,k A A M,k G B F,k G K D,k G S Q,k L A O,k A F G,k A J S,k I R T,k G D J,k I O D,k K F G,k E Q M,k D O K,k E G S,k A F E,k L B R,k I B I,k E F K]),
  ([P G J K,P F G K],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M M F,k M R E,k M S A,k M S L,k M T D,k M T O,k F J R,k A A M,k A G A,k E T S,k F I D,k B I B,k F F K,k L B M,k G T M,k L L D,k G F L,k L L M,k E S O,k F J M,k K R R,k M T Q,k K S O,k K S Q,k E F K,k E S J,k M K Q,k L K M,k F K A,k J Q R,k L B Q,k E I L,k G J M,k K L G,k K S L,k F O I,k E T L,k G T T,k G E Q,k D O J]), ([P K M O,N A D E,N F I J,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M R E,k M S A,k M S L,k M T R,k D E A,k A A M,k A G A,k F I D,k E L O,k E S E,k D E F,k G T M,k L L D,k A F T,k I L G,k L K M,k A J A,k F I Q,k G J B,k D O F,k G E L,k J R D,k D O E,k G E G,k I L M,k J B F,k E S O,k A K I,k G F S,k G K T,k E Q M,k K R D,k G D I]),
  ([N A D E,N F I J,P F G K],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M M F,k M R E,k M S A,k M T R,k M T S,k A A M,k D F E,k A G A,k E T S,k E S E,k F F T,k L L D,k G F A,k F G G,k J Q G,k L G T,k D O F,k L L M,k G E L,k J O S,k B K G,k B K F,k D O L,k I O Q,k A K K,k G K T,k L I K,k F I K,k M S R,k K L O,k A M Q,k G F S,k J B F]), ([P D E G,P A D E,P E G J],[k A A A,k A A B,k A A D,k A A K,k B G J,k I L M,k I A S,k F Q D]),
  ([N K M O,N F Q R,P F G K],[k A A A,k A A D,k A A L,k A A O,k A A R,k A A S,k M B J,k M R E,k M S A,k M S L,k M T R,k D G D,k F J R,k A A M,k E T S,k D B B,k E L O,k E S E,k K S Q,k L L D,k D B G,k B A D,k F G G,k G G M,k K S S,k L G T,k F F J,k M T T,k L L M,k M Q M,k O A A,k E F L,k E F Q,k M S I,k M S G,k F R F,k B R I]), ([N F L Q,N I Q R,P A D E,P D E F,P J K R],[k A A A,k A A B,k A A K,k A A L,k A A R,k B R I,k E Q R,k K R E,k I A R,k E Q T,k F Q D,k I L L]),
  ([N F I Q,N I Q R,P A D E,P D E F,P J K R],[k A A A,k A A B,k A A K,k A A L,k E Q R,k K R E,k I A R,k E Q T,k F Q D,k I L L]), ([N I Q R,N F Q R,P F G K],[k A A A,k A A D,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k M F D,k M R E,k M S A,k M S L,k M T R,k O A B,k F J R,k A A M,k G D B,k D I Q,k F E L,k E D T,k E L O,k D G E,k D J A,k K S Q,k L L D,k G D O,k A J T,k B A D,k L L I,k F G G,k E R I,k A I F,k G G M,k K S S,k M T S,k O A D,k O A E,k F R F,k B Q L,k F Q S,k F R B,k E Q M,k E Q S,k B S D,k M G K,k M K T,k E G J,k A Q G,k M K O]),
  ([N F Q R,P F G K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k M R E,k M S A,k M S L,k M T R,k O A B,k O A F,k D E A,k A A M,k F I D,k E S E,k L D A,k D E F,k G K T,k L L D,k A K I,k A K K,k I S O,k I L M,k I Q A,k E F K,k E M I,k K A L]), ([P F G K],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A S,k M B J,k M M F,k M R E,k M S A,k M S L,k M T R,k O A G,k A A M,k F I D,k D B B,k E S E,k D K O,k G K D,k L A O,k L L D,k D B A,k B G J,k L A E,k G D J,k M S M,k A J S,k E Q M,k E F L,k A J Q,k I K Q]),
  ([N G K O,N E F L,P F G T],[k A A A,k A A B,k A A I,k A A K,k O A I,k L G K,k B O K,k E Q E,k D B Q,k G D F,k B O O,k E F B]), ([N D E F,N E F M,N E F L,N F I J],[k A A S,k E F A,k E E J,k B R B,k B F G]),
  ([P D E G,N K L Q,N D E K,N G Q R,N M R S,N B F L,N B F Q,N D I J,P E J K,N A F G,P A D E,N A F Q],[k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k D S F,k I J E,k I A E,k F J R,k A A M,k D S D,k A J M,k K B S,k D L G,k K D A,k L L D,k I S D,k E O J,k I M F,k J F R,k D L J,k F J M,k J G F,k K B T,k F K A,k E G S,k L E S]), ([P F Q R,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k D E A,k B S S,k D K J,k F J R,k A A M,k D F E,k D E F,k B S R,k F J Q,k G B F,k G K D,k G L R,k G O R,k L A I,k L A O,k G T J,k L A F,k B S E,k A F G,k A J S,k A T S,k B G E,k B S K,k B S F,k J D S,k O A J,k B G G,k A F F,k A J R,k D B A,k I J O,k J K A,k D S J,k D B B,k B M J,k B A R,k B L L,k O A K,k A G A,k F Q Q,k F Q T,k E O T,k E Q D,k E Q M,k B L O,k A F E,k B L T,k B R G,k M J J,k M Q Q,k A F D,k I F B,k B O Q,k G S M,k E G K,k L L M,k G S B,k L D R,k J S G,k O A L,k E F F,k J S A,k E L E,k L B M,k L B R,k I J J,k I S A,k F J M,k A D T,k D L D,k D Q T,k F K Q,k I J A,k K J Q,k J K M])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N G I L,P F I L,N D G K,P D E F,P A D E,N D E K,P G K O,N M R S,P G K M],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k M B J,k O A M,k E L F,k L B R,k D B A,k F J R,k A A M,k F F J,k E G S,k D B B,k L D L,k B A R,k L B M,k B R K,k F J K,k F J M,k L L L,k K A Q,k F J S,k F K O,k F R K,k I G I,k D L D,k L B B,k F Q J,k L F B,k I T R]), ([P K M R,N K M O,N D G I,N F Q T,N I L R,P E G I,N E Q R,N E F L,P E K M,P F J K,N F Q R,P I K R],[k A A O,k K A I,k K T F,k D E M,k A A M,k F J K,k K I A,k L B K,k E L I,k L J E]),
  ([N K M O,N I L R,P F G I,N F Q R,N G I K,P B D G,N D G I,N F Q T,P L M R,N E F I,P E J K,N E F L,P E G I,N E Q R,P F J K,P I K R,N D E K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k O A I,k E L B,k E L G,k B D M,k A M G,k E G S,k J M J,k F J R,k F K I,k A A M,k J S A,k K Q A,k E E E,k O A Q,k D O F,k D E R,k L L M,k G D S,k I G I,k K I B,k F J M,k E R M,k F Q J,k E L K,k J O B,k J O F,k I T G,k K T E,k B S L,k L B I,k E L I,k L B K,k K F J,k L J D,k L J L,k F J S]), ([N E F I,N K L Q,N E F L,P E J K,P F G I,N G I K,P E G I,P F J K,N D E K,N D G K,P D E F,P A D E,P G K O,P G K M,P E G L],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k O A I,k B D M,k A L L,k O A M,k B E J,k J M F,k A G A,k F J R,k A A M,k E R L,k B L O,k B M M,k D R A,k B E D,k L D G,k L L D,k B O Q,k E Q L,k M Q Q,k B A R,k D E R,k G S B,k L L M,k K S K,k O A O,k G I S,k J S A,k K S I,k A E J,k F K O,k F R K,k G A M,k D L D,k G G M,k O A R,k D G E,k L E S,k F K A,k J G Q,k D L J,k I L T,k E O F,k E O J,k L J B,k K A F,k L B K]),
  ([P E F I,N D E K,P A D E,P D E F,P G K O,N M R S,P G K M,P F J K,P F G L],[k A A G,k A A I,k A A K,k A A S,k O A M,k A L I,k F Q R,k F Q S,k I A R,k B M A,k K L Q,k L B R,k F J M,k E G S,k E K E,k K A Q,k K R F,k I S O,k F Q G]), ([N D E G,P D E F,P A D E],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k A K L,k A K R,k O A M,k E F F,k A G A,k F J R,k A A M,k A S B,k E I J,k E I Q,k E I R,k D R A,k J M B,k G T M,k A R T,k B L O,k D B A,k L D G,k L E J,k A M O,k M Q Q,k D B B,k D E R,k L L M,k B A R,k K S K,k A M J,k A R Q,k B T S,k E G K,k E K A,k E F O,k E J A,k B I S,k J R R,k O A T,k G Q L,k B O R,k E Q L,k E Q M,k F R F,k O A O,k O A S,k J S A,k K S I,k A E J,k F K O,k F R K,k G A M,k D L D,k L A R,k G G M,k L J R,k O A R,k D G E,k L E S,k F K A,k J G Q,k D L J,k G I I,k E O F,k E O J,k L J B,k K A F,k L B K]),
  ([P F G I,N J K R,P I K R,P A D E,P D E G,P K M R,P F I L,P B D J,P G I Q,N F Q T],[k A A O,k O A I,k O A M,k F R O,k L A S,k A A M,k B L S,k L K E,k M G M,k E O J]), ([N F L R,P I K R,N G Q R,N E F I,P K M R,P D E F,P A D E,P G I Q,N F Q T,N A B D,N D E K,P J M O,N E F L,P E J K],[k A A B,k A A D,k A A L,k A A O,k A A R,k A A S,k M B J,k A D B,k O B A,k K A F,k J M F,k F J R,k A A M,k F R O,k F T A,k K A J,k E S A,k J G F,k D L J,k O B B,k E O T,k F Q O,k I A B,k L S G,k K Q G,k F O O,k L L D,k E J I,k E O J,k L E L,k I M L]),
  ([P I K R,P E J K,P A D E,N G Q R,P K O S,N I L R,N F Q T,N E F I,P K M R,P G I Q,N A B D,N D E K,P J M O,N E F L,P D E F],[k A A D,k A A K,k A A L,k A A O,k A A R,k O A I,k E Q Q,k A D B,k O B A,k O B D,k D G D,k A A M,k F T A,k A G D,k D J F,k L B K,k L J B,k M R L,k E J I,k B L S,k K Q G,k E O T,k F Q O]), ([N I K R,P K M S,N E F K,P J M O,P I J M,P K O S,P B G Q,P D E F,P A D E,N B G K,P G K O],[k A A D,k A A G,k A A K,k A A O,k M B J,k O A I,k D J L,k A A M,k L D G,k G K K,k A K A,k B L S,k I L I,k E O T,k F Q O,k L S G,k K Q M,k L L D,k J Q J,k L I Q,k E G R]),
  ([P D E J,N B G J,P G I L,P A D E],[k A A D,k A A K,k A A R,k I B Q,k I L I,k F O O]), ([N F G Q,N G I K,N L R S,P B D G,N E F K,P F I L,N G Q R],[k A A L,k A A O,k K Q I,k F J R,k M R L,k K Q M,k E R G]),
  ([N G I K,N F Q T,P E J K,P D E F,N G Q R,N E F I,P A D E,N A B D,N D E K,N E F L,P K M O,P G K O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k O A I,k A D B,k O A M,k O B A,k A L L,k J M F,k F J R,k A A M,k B L R,k A G D,k B R J,k F T A,k D J A,k L D G,k B Q G,k E Q L,k G S M,k D E R,k E J F,k L D R,k L I O,k F R O,k F K A,k E S A,k O B D,k L B K,k O B I,k F Q O,k E O T,k G A O,k K S I,k K S K,k I F A,k L I T,k J Q Q,k D R S]), ([P E F Q,N E F I,P A D E,P G K O,P K M O,P D E F,N D E K,N E F L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k O A I,k B F M,k A D B,k F R J,k F R K,k I G I,k I J S,k O B A,k A L I,k A L L,k B G F,k E Q O,k L G L,k F K O,k I S I,k D B A,k F J R,k A A M,k L A A,k L A B,k F T A,k D B B,k D J A,k F Q J,k G B J,k L D R,k J B A,k F R O,k A K E,k E R Q,k E S A,k O B G,k E G J,k O B J,k B L S,k L E L,k E O T,k E J I,k F Q O,k L S G,k K Q G,k K Q L,k K Q M,k L K M,k E K F,k E K G,k F K A,k O B F]),
  ([N F G Q,N D F I,P K M O,P G L Q,N E F Q,P I J M,P A D E,N D E K,P D E F,P F J K,P G I Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A M,k B M I,k K O J,k E J M,k L G L,k F J R,k A A M,k D F G,k E O T,k F A J,k G S K,k D J A,k K A R,k L L D,k F K K,k I A B,k L K M,k K A Q,k F O O,k F K A,k E G T,k I L I,k J G F,k L K T,k E G J,k D L J,k E O L,k K A O,k L I Q,k E O J,k I M L,k I O O,k A K G,k F O T,k F Q B,k L D B,k K Q G,k E J I]), ([N E F I,P G K O,P K M O,P D E F,P A D E,P F J K,N D E K,N E F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k A D B,k O A M,k O B A,k O B K,k E Q O,k L G L,k F J R,k A A M,k B M J,k A G D,k B R J,k F T A,k G S K,k K A R,k B L L,k G S M,k L E J,k E I A,k E J F,k L D R,k F R R,k F R O,k O B L,k E S A,k B E Q,k G S B,k E O T,k E Q D,k B L O,k B L S,k B L T,k G A O,k G J L,k K S I,k L E S,k I A E,k I D J,k M R L,k F K A,k E G J,k G S A,k J G F,k J S G,k D L J,k L L D,k M T E])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P F G Q,N F I Q,P K M O,P D E F],[k A A I,k A A K,k A A R,k O A I,k B M F,k G D E,k K O L,k E Q D,k L B R]), ([N G I L,N F G L,P D E F,P L M O],[k A A I,k A A K,k F A K,k L B S,k G B T,k E Q F]),
  ([P G K O,P F J K,P A D E,P K M O,P D E F,N D E K,N E F L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k O B A,k O B M,k L G K,k F J R,k A A M,k E R L,k F Q S,k I K R,k D I G,k G T M,k O B O,k L E J,k B O Q,k F R R,k O B Q,k B G O,k F O O,k B D J,k I A B]), ([P F J K,N D E K,P A D E,N E F L,P D E F,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k A D B,k A L I,k O B A,k O B R,k L G K,k L G L,k F J R,k A A M,k B M M,k A R T,k D D A,k E Q E,k F B K,k D I G,k D J A,k G T M,k J G R,k E M F,k B E G,k B E K,k F K K,k F Q K,k F Q O,k I A B,k L S G,k B I M,k E S S,k O B Q,k F A B,k F O Q,k L K M,k L K T,k L L D,k D A A,k F O O,k O B G,k F K A,k I K R,k E G J,k J G F,k E Q M,k E O L,k F T A,k L I Q,k O B L,k F R K,k I J S,k G B J,k K Q I,k O B E]),
  ([P E F J,P D E F,P A D E],[k A A A,k A A B,k A A K,k F R A,k I L L,k K L J,k F Q D,k B E S,k I A R]), ([N G I L,P D E F,P A D E],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O A M,k O B A,k O B T,k E S B,k F A K,k F J R,k A A M,k F F J,k F F K,k O A A,k E Q T,k F R O,k I A S,k F Q K,k G T M,k O B Q,k L L M,k E S E,k E Q D,k E Q E,k L D D,k L D L,k L D R,k E T R,k B R M,k F Q G,k B R K,k A K K,k E Q M,k I O Q,k O A T]),
  ([N E F G,P D E F,P A D E],[k A A D,k A A K,k A A L,k A A O,k A A R,k M B J,k O A I,k O A M,k O B A,k O B T,k O D A,k E O T,k A G A,k A A M,k E Q E,k E Q T,k D A D,k F R L,k B L O,k B L S,k B M D,k G A O,k K O R,k K S I,k B M J,k D A B,k B D J,k M Q Q,k E R T,k I E T,k F R F,k I D J,k F R R,k K S R,k L L M,k O B M,k E G K,k E S Q,k E G S,k J O I,k M T J,k F J K,k K B G,k L L L,k G S A,k F J S,k L J D]), ([P L M R,N G Q R,P E J K,N K M R,N F G Q,N E F L],[k A A O,k M B J,k K Q O,k A A M,k J O F,k L L M,k F J M]),
  ([N G Q R,N K M R,P B D I,N F G Q,P A B G,P B D F,N F G L,P E J K,N K R S,N E F L],[k A A E,k A A R,k A A S,k B E J,k O D D,k D F E,k E S R,k F I S,k M Q Q,k F O S,k K Q G,k I O M,k E M R]), ([N K M R,P D E F,P A D E],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k A D B,k O A M,k O B T,k O D A,k O D B,k A G A,k A A M,k E Q T,k D A D,k B D S,k F K K,k F Q M,k F Q O,k I A B,k L S G,k F T B,k G S S,k B L L,k F O O,k L L D,k A S L,k I K R,k I L I,k D L G,k E Q R,k E G K,k B R I,k F R F,k O D E,k F Q B,k I S I,k I S L,k K A O,k E M T,k E O J,k L L M,k J F R,k F J M]),
  ([N A G Q,P D E F,P A D E],[k A A G,k A A L,k A A R,k I J S,k O A M,k O B T,k O D A,k O D B,k O D F,k E Q T,k D A D,k G S R,k L S G,k K A Q,k D A B,k E T R,k A F K,k I F O,k I F Q,k E G S,k O B S]), ([P D E F,P A D E],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k A D B,k O B A,k O B T,k O D A,k O D B,k O D F,k O D G,k A G A,k F J R,k A A M,k E Q T,k D A D,k F R L,k G S R,k F Q O,k I A B,k L S G,k G B J,k G S S,k E R Q,k A B R,k F O O,k F E K,k L L D,k K Q L,k K Q M,k F Q J,k I K R,k F R D,k E Q M,k E Q R,k E R E,k E R F,k E R I,k F T A,k B R I,k L K M,k L K T,k I T O,k F R F,k F K A,k O B S,k J G K,k I M J,k E O L,k L E L,k L I Q,k E J I,k K Q G]),
  ([P F I K,P D E G,P A D E],[k A A A,k A A B,k A A D,k A A R,k A A S,k O A I,k O D I,k B Q F,k D E A,k B L O,k B M J,k D D T,k F A J,k B L L,k D A D,k E E J,k D A B,k J M K,k F R R]), ([P A B G,P G I L,N F I L,N K L Q,N E I K,P K M R,N G Q R,P D E K,N E I L,P A D E],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k B M A,k A O K,k B G M,k O D I,k E T E,k F J R,k A A M,k F O O,k G S R,k E T S,k F B R,k A G F,k A L J,k L L D,k I M J,k F L I,k I O K,k E T A,k L E L,k L E M,k F O T,k I G G,k E S T,k F Q J,k L K M,k I T T,k F E R,k F K A,k J I D,k K M E,k D L A,k E E Q,k I L J,k J M L,k A T D]),
  ([P G I Q,N E I L,P A D E,N F I L,N K L Q,P K M R,P D E K,N E I K,N G Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k A D L,k B T E,k B J O,k E Q O,k A A M,k D A B,k E T D,k E T S,k E E E,k A D K,k E T I,k G S S,k L L D,k L L M,k F L I,k I F F,k I F Q,k J O K,k L I K,k E T A,k F B M,k A F K,k F B T,k A F J,k A B S,k F Q J,k I T J,k B I O,k B I Q,k B I T,k A E L,k A M Q,k L R R,k A D E,k F R O,k F R Q,k I T S,k B D K,k E S A,k E S D,k F T G,k O D K,k A B J,k D M K,k I E M,k J A O,k J A Q,k J A R,k J A T,k E L A,k E T F,k E M E,k F Q I,k L I I,k F E R,k F K A,k J Q O,k J G Q,k K M A,k D L R,k D L J,k E E Q,k G I O,k F E A,k I T D,k I T F,k A Q G,k I B Q]), ([N K L Q,P D E K,P A D E,P K M R,N G Q R,P E F L,N F G M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k O A I,k O D I,k F J R,k A A M,k E T S,k L K S,k G T M,k L L D,k F L I,k I F F,k I F S,k F D A,k F B M,k A F O,k A F M,k G B R,k A B S,k L I K,k F Q J,k I T J,k B I O,k B I Q,k B I T,k A M Q,k L R R,k O A A,k O D J,k I T S,k E S D,k F D G,k B J J,k B J K,k A O K,k F S D,k B F B,k O D L,k L D O,k L D Q,k L D R,k F E A,k E M E,k J M R,k L K M,k E E Q,k F K A,k K M D])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P D E K,N G Q R,P K M R,P A D E,P E F L,N F G M],[k A A A,k A A B,k A A E,k A A L,k A A S,k O A I,k O D M,k D F Q,k F B F,k F S J,k G B K,k B I J,k B K D,k B I K,k E G O,k A M Q,k I E F,k E S E,k G K G,k L D D,k O B G,k F R O,k E S A]), ([P D E J,N G I Q,N G Q R,P A D E,P E F K,P E G I,N J K M,N D E K,N E G J],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k A Q F,k A M L,k E S D,k A A M,k E O E,k J I K,k F K R,k I A S,k L D D,k G T M,k B K F,k F E L,k L L D,k L K M,k E O J,k F E R,k L D O,k J G D,k F Q G,k D L A,k A K K,k I S Q,k I O S,k K B K,k E K I]),
  ([P J K R,P D E G,P A D E,N G Q R,P E J K,P G J K,N G I Q],[k A A G,k A A O,k K B S,k L D O,k A A M,k I K G,k G B R]), ([P D E G,N G I Q,P K M R,P E F K,N F I L,N D E J,P A D E,N G Q R,P G J K,P E G I,P D G I],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k A M I,k L D D,k F K R,k E G K,k A A M,k D F D,k B E F,k F S D,k E T S,k F E L,k O D R,k G T M,k L L D,k G T O,k J O K,k B F S,k F E A,k D J G,k O D M,k J M R,k A M M,k A L G,k E E Q,k D K S,k K M M,k F K A,k L K M,k E M E,k L T D,k L D Q]),
  ([N G I L,N E G J,P K M R,P A D E,N G Q R,N F G Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O D A,k F D D,k K Q L,k E L F,k E S B,k F A K,k E S E,k A A M,k B T Q,k D F D,k D K B,k B O G,k B S G,k E E S,k B M E,k B M I,k L B M,k B T O,k G T O,k E F A,k B R J,k L D D,k D J G,k O D O,k F E K,k O D Q,k O D S,k E F J,k E F M,k L B Q,k F K A,k L K M,k E G S,k F B G,k K F G,k L D Q,k L E I,k G B R,k G M G,k G R B,k L T D,k I K K,k B D A,k B J Q,k J T F,k L O T,k E G E,k I E Q,k I K D,k F L E,k E A S,k K K E,k J K M]), ([P B D K,P G K M,P K M R,P E L Q,P A B D,P D K L,N A E G],[k A A G,k A A O,k I F I,k I E Q,k A A M,k A F B,k K I G,k G A M]),
  ([P E Q R,P D G Q,P A B D,P G I L],[k A A D,k A A G,k A A K,k A A O,k A A R,k F L M,k A A M,k J J G,k G A M,k D T M,k I I F]), ([N K M O,P A B D,N F G I,P K M R,P E G I,P I M R,P G I L,N G Q R,P D K L,N J K M],[k A A K,k A A O,k A A R,k O A I,k F J K,k A A M,k G A B,k J T O,k F B G,k F L J,k O E A,k E A S,k J K I,k J L B,k O E B,k J K M,k K G T,k K I A,k F L O,k F A L,k K K T,k L J E]),
  ([N E Q R,P A B D,P D J K,N K R S,N B D F,N F G I,P J M O,P E G I,P I K R,P I O R,P G I L],[k A A K,k A A L,k A A O,k A A R,k K G S,k K I B,k K G T,k D G B,k F J R,k A A M,k J T D,k J T O,k F A F,k F A G,k K M A,k F L D,k F L J,k K I O,k D T G,k J B M,k F D Q,k F E A,k L J B,k J K F,k J K L,k K K T,k F L O]), ([P A B D,N K L Q,P G I L,N F G I,P E G I,N G Q R,P K M R,N F K M,N F K O,P D F G,N E G J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k B D L,k E S E,k A A M,k G A B,k G Q A,k G Q B,k J T O,k E O Q,k F I T,k G O A,k L E Q,k L L D,k I A D,k I D B,k L K O,k F L J,k D T E,k E A M,k J D K,k B Q O,k B Q Q,k F D G,k F D L,k F D M,k O E D,k L K M,k F K A,k O E E,k F L M,k O E B,k J J E,k J L A,k K M M,k F E A,k D T G,k J D L]),
  ([P E Q R,N A B D,N K L Q,N G Q R,N F G Q,N F K M,N J K M,P B D I,P G I L,P A B E,P E L Q],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k F O F,k F J R,k A A M,k G S R,k F E L,k A J K,k I R G,k I R K,k K Q M,k L L D,k L O T,k I L J,k I M O,k E J T,k E K E,k K Q J,k L K M,k E O J,k F K A,k I M T,k J G K,k D L J]), ([N F J M,P D J K,N F G I,N B E I,N E Q R,P E G I,N A B D,N K R S,N D F J],[k A A D,k A A I,k A A L,k A A O,k A A R,k A T J,k D O T,k E K B,k E K D,k D S A,k F A B,k F A K,k F J R,k A T I,k D G D,k A D O,k L I Q,k D L J,k D J A,k F T G,k K G S,k I M D,k E L A,k K I M]),
  ([P B D F,N E Q R,P K M R,N B E G,N K L Q,N G L O,N F G L,N F G I,N B E I,P E G I,N A B D,N G Q R,N F G Q,N E G J],[k A A L,k A A O,k M B J,k O A I,k F D D,k K Q L,k I L A,k A A M,k D K B,k E K A,k L L D,k K Q J,k E O J,k O E I,k K M E,k F K A,k L K M,k E K E,k F B G,k I L S,k K I G]), ([P F J M,N E Q R,P K M R,N D E G,P D F J,N D G K,N J K M],[k J F G,k B R T,k K I G,k J B J]),
  ([P G I K,N F J M,N K L Q,P I J M,P I M S,P E G I,N E Q R,N E Q S],[k A A O,k M B J,k K G S,k K J F,k A A M,k D E O,k L L D,k L K T,k L I Q,k F E G]), ([N K L Q,N D E G,P K M R,N F G I,N G Q R,N F G Q,N E G J,P G I L,N D G J,N D I J],[k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k M B J,k O A I,k E J D,k F D D,k K Q L,k E F G,k B L M,k E F F,k F A B,k F J I,k F J R,k A A M,k D A D,k D I Q,k L E Q,k B L L,k B G O,k G I S,k J T O,k K Q M,k D K M,k L L D,k D A B,k L L I,k B G M,k D L S,k O E F,k F B M,k B O S,k F O A,k D L D,k D L G,k G G M,k O E G,k K G T,k K I K,k O E J,k D K S,k D L A,k L O T,k I R G,k A B M,k F O G,k F Q J,k I T S,k O E K,k B Q J,k F D L,k K I A,k E L J,k O E L,k E L A,k E L D,k J B S,k D E R,k F D O,k K I B,k L I I,k J G O,k F E R])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N E Q R,N B D F,N F G I,P J M O,P E G I,P I O R,P G I L,P K L Q,N E G J,P F M O,N D G J],[k A A A,k A A B,k A A L,k A A O,k A A R,k K I B,k D E A,k D G B,k A A M,k G A B,k L S I,k D D T,k I D B,k L S J,k G O S,k E A M,k K K L,k F A I,k L J R,k O E E]), ([N D E G,N D G J,N F G I,P G I L,N E G J,N F G Q,P K M R,N G Q R,N D I J],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k D O A,k E F G,k F D D,k K Q L,k O E M,k D E A,k E F F,k F J R,k A A M,k D A D,k L E O,k L E Q,k G S D,k K O J,k D D T,k G A B,k G I S,k K Q M,k G Q G,k D I L,k B Q E,k B R S,k E J T,k F D O,k G O S,k L L M,k B Q Q,k I L A,k F A F,k F E F,k F D M,k L I O,k D I F,k F E R,k O E O,k B L J,k F S M,k L S J,k J J Q,k D L A,k J I L]),
  ([P E Q R,P A E G,N G Q R],[k A A G,k A A O,k B J A,k A A M,k B J B,k G A M,k A E M]), ([P K R S,N A B D,P G I L,P I J M,N D E J,N D G K,N M R S,P D E G,N F K M,N F G Q],[k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k A A R,k M B J,k F E Q,k E M D,k G E B,k E G K,k A A M,k G E G,k D R G,k G R E,k L L D,k D G A,k D G I,k G A L,k G J I,k J S M,k K O J,k L L F,k G E K,k B R S,k B S B,k E J T,k L G B,k L G F,k F E F,k F E I,k K A T,k K B A,k D M B,k D R R,k A B J,k L I G,k F O O,k F E R,k I L J,k J G B,k D L A]),
  ([P D F M,P K O S,N L R S,P B D I,N B Q R,N D I K,P F M O],[k A A I,k J I D,k J I F,k L J D,k J A A]), ([P K L Q,N A B D,P G I L,P B D I,N K L R,P E J K,N F I J,P D E G,P A D E,N K R S,N J K M,N F K M,N F G Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k F R L,k O D J,k G I B,k J S M,k J T K,k K O J,k A A M,k D A D,k E R Q,k F D E,k F S B,k I G J,k M F O,k B R S,k E J T,k F D O,k F D R,k F E A,k D A B,k G I D,k F Q J,k A S K,k F R R,k K B D,k L G I,k L K Q,k F E E,k L I M,k F E R,k O E T,k D L A,k G F S,k I L J,k F D K,k J A Q]),
  ([N F J K,P B D F,P D E G,P A D E,P G I L,P E J K,N G Q R,N F I J,N K R S],[k A A D,k A A G,k A A L,k A A O,k A A R,k F E A,k E K A,k A A M,k D A D,k K B S,k A S M,k I L J,k D A B,k I G J,k G F S,k A K B,k F R R,k F Q J,k K B D,k J A Q,k G K J,k F D K]), ([P J M O,P B D F,N F I O,P D J M,P F J M],[k A A I,k A A R,k J G I,k K M M,k G F S]),
  ([N D F M,N K L Q,P D E G,P A D E,P K M R,N G Q R,N F G Q,P G I L,P E J K,N F I J,N K R S,N A B D],[k A A B,k A A G,k A A L,k A A O,k A A R,k M B J,k O D I,k O D J,k K Q L,k D L A,k F J R,k A A M,k D A D,k G S R,k D I Q,k F E L,k L K S,k O F B,k K Q M,k D A B,k L L I,k E K O,k B Q Q,k F R R,k J M L,k E E Q,k K Q K,k E O K,k O F D,k F K A,k K Q Q,k L K M,k D Q E,k E F D,k E K E,k F D F,k K B B,k K B L,k A S Q,k I F R,k L E L,k I G J,k F T A,k G B I,k I M K,k F Q J,k F D K,k J A Q]), ([N K M O,P D F K,P G I L,P D F I,N A B D,P D E G,P A D E,N D E J,P K M R,N G Q R,N D E K,N J K M],[k A A G,k A A O,k A A R,k A D F,k O D J,k E G S,k F D O,k A A M,k D A D,k F T G,k F D F,k K B T,k D A B,k L E L,k F S B,k I G J,k F R R,k J B S,k F Q J,k K B G,k D K S,k L G I,k G F S,k I M K,k F D K,k J A Q]),
  ([N A B D,P D E G,P A D E,N G Q R,P G I L,N D E J,P K M R,N J K M,N F G Q,N F I J,N K L R,N D I J],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k M B J,k O A I,k A D F,k O D I,k O D J,k F R L,k E G J,k K Q L,k D I L,k D L G,k F J R,k A A M,k D A D,k G S R,k F T G,k E R Q,k B O G,k B Q O,k B S G,k L L M,k D A B,k E F A,k F R R,k O D O,k A M M,k O E S,k F D G,k O F A,k O F E,k A T A,k A T M,k O F F,k L K M,k F E R,k J G D,k J I F,k K B I,k K D A,k F S B,k I G J,k L G I,k F Q J,k I T T,k J A A,k J I D,k O E T,k F D K,k L E M,k F D R,k G F S,k J B S,k D K S]), ([N D E J,N E G J,P K M R,P A D E,N F G Q,N G Q R],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k O A I,k A M K,k O D I,k D S F,k F D D,k K Q L,k O D T,k E G K,k E S E,k A A M,k B A B,k D K B,k B O G,k B S G,k E E S,k D A D,k G A O,k B M O,k L E O,k L E Q,k E F A,k D A B,k O E Q,k B L L,k O D O,k A G D,k E E J,k O F G,k F K T,k F M K,k J S J,k J S M,k K B K,k K B S,k K B T,k F E K,k L L D,k E G S,k E K I,k F E A,k L K M,k F M B,k J D T,k F K A,k D T G,k K M M]),
  ([N E G J,N G Q R,P K M R,N F G Q,P A D E],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k O D T,k O F I,k E S E,k A A M,k F S G,k I D Q,k O B G,k I G T,k G K G,k F Q J,k L L D,k J A S,k E T L]), ([N A B D,P E Q R,N G Q R,N F G Q,N F K M,N J K M,N K L Q,P G I L,P A B E,P E L Q,N D I J],[k O E G,k D L G]),
  ([N F J K,P G I L,N G Q R,N F G Q,N F K M,N J K M,P I J O,P E G J,P G J K,N K R S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k F E A,k G A D,k G Q I,k B G J,k D J M,k A A M,k K I D,k J T O,k F D T,k G A M,k G F G,k G J J,k I I R,k J J G,k J J M,k I R K,k D T M,k D M K,k A B K,k O F K,k I D O,k I I F,k E A M,k J L A]), ([P A B D,N F G I,N K R S,P E G I,P G I L,N K L Q,P K M R,N G Q R,N F G Q,P F J K,N F I J],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k B Q B,k E J D,k K Q L,k K Q J,k F J R,k G A B,k G Q A,k G Q B,k J T O,k E O Q,k F I T,k K S D,k E O J,k K Q M,k I A D,k L K O,k F L J,k D T E,k J D L,k J D K,k D T G,k B Q O,k B Q Q,k F D G,k F D L,k F D M,k O E D,k L K M,k F K A,k K M M,k O E E,k J J E,k F L M])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P E Q R,N J K M,N F G Q,N F K M,N G Q R,N K L Q,P G I L,N A B D,P E L Q,P A J K,P A D E],[k A A A,k A A B,k A A G,k A A O,k F S M,k A A M,k A R F,k G J J,k J D Q,k A J K,k O F K,k I F D]), ([P G I L,N K R S,P K M R,N F G Q,N G Q R,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k O A I,k E J D,k K Q L,k O F J,k B T B,k F J R,k A A M,k D A D,k G S R,k K O I,k B G J,k B I F,k G S S,k B L M,k F A B,k F A D,k G I S,k J T O,k B G M,k L I K,k B L L,k F A R,k F S D,k B I B,k G Q I,k O F L,k K Q J,k O F M,k D S T,k E O J,k O F O,k K I G,k K I I,k F B G,k F B J,k L K M,k L K T,k F K A,k K M D,k F E G,k L I Q,k K G S,k F A F,k K I M,k J B M,k D O T,k O E I,k G T S,k F O A]),
  ([N A B E,P E L Q,P A D E,P I K R,P F J K,N D E I,N F J M,P D F G,N B E G,P A F G,P F G I],[k A A B,k A A G,k A A O,k G T S,k I A K,k A A M,k D O T,k J B M,k J D L,k J A F,k I G L,k F Q J]), ([P F J K,N A B D,P A D E,N E Q R,P I K R,P F G I,P D F G,P A F G,N K L Q,P K M R,P G K R,P E G J],[k A A B,k A A G,k A A L,k A A O,k A A R,k O A I,k I A G,k F J R,k A A M,k B M M,k G T M,k B I B,k G I T,k J M S,k K F E,k K I G,k K I I,k F S D,k F B G,k L K M,k F E R,k F K A,k K M D,k O F R,k F O A,k I K O,k D K S,k D L A,k J B M,k J D L,k K I O,k I G L,k J I D,k F Q J,k I T T]),
  ([N A B D,N K L Q,P D F G,N D E K,P A D E,P K M R,N F G Q,P E G J,N E Q R,N K R S,P I K R,P F G I,P A F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k O A I,k O A A,k D E A,k A A M,k F B M,k D E F,k G T M,k O F S,k G T J,k B S B,k F E A,k F E I,k K I D,k K I L,k K I E,k F A R,k D B A,k B O A,k J B E,k E F L,k L E D,k F S D,k F B G,k J R F,k L K M,k A R A,k F E R,k J R B,k A L S,k D L A,k I L O,k A K I,k J B D,k G K T,k F Q J,k K D T,k I G K]), ([N F J K,P A B D,N E Q R,N D E G,P D F G,P E G J,N K R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k O A I,k F E A,k D E A,k A A M,k F B M,k D G L,k K I D,k K I L,k D E F,k K I E,k E L O,k F A R,k D B A,k J B E,k E F L,k F L B,k F L D,k J O R,k K D T,k G B R,k A F L,k I K D,k I E D,k J K K,k E A A]),
  ([N K L Q,N E Q R,P K M R,P E G J,P D F G,N K R S,P F G I,N D E K,P A D E,N F G Q,P I K R,P A F G],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k O A I,k O A A,k O F T,k F J R,k A A M,k F B M,k F L Q,k O G A,k G T M,k B M M,k B I B,k K F E,k K I G,k K I I,k F L J,k F B G,k J D L,k L K M,k D T G,k F K A,k K M D]), ([N E Q R,N M R S,N F G Q,P D F G,N J L M,P K M R,P A F G,P E G J,N K R S,P F G I,N D E K,P A D E,P I K R],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k O A I,k B M I,k O A A,k O A M,k O G B,k A A M,k F B F,k F B M,k B Q A,k D F S,k G K L,k G Q I,k G Q M,k K O J,k L G O,k D D B,k D F R,k D B B,k F A R,k O G A,k G T J,k B O T,k D B A,k B O A,k I L O,k J B E,k I B L,k M O M,k E D J,k E F L,k L E B,k D L A,k F S D,k G I I,k J T E,k M O O,k K D I,k J I L,k F S F,k F E R,k L K F,k L D S,k L K Q,k F B S]),
  ([P K L Q,N D E Q,P D F G,P E J K,N G I Q],[k A A A,k A A B,k A A L,k G Q M,k J T G,k L D D,k A Q B,k F A R,k J B E]), ([P F G J,N A B D,N K L Q,N D I L,P K M R,P D F G,N B I J,N F G Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k O A I,k I L O,k B O A,k D E A,k A A M,k L O T,k D E F,k D G E,k G T J,k F B G,k L E D]),
  ([N G J K,P G K R,N A E Q,P E I T,N A I J,N K L Q,P K M R,P D F G,N B I J,N F G Q,N B E Q,P B F G,N D I J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k D E A,k D B B,k E L O,k E S E,k F A R,k A A M,k D E F,k D B A,k I L M,k B O A,k I K S,k G T M,k G T J,k E F L,k I R G,k L E D,k K F E,k O G F,k F L E,k I E D,k I I G,k E G E,k E A A,k B J Q,k J L E,k G R B]), ([N K R S,N G Q R,N F G Q,P A D E,P K M R],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k D S F,k E D L,k E J D,k F D D,k O D I,k K Q L,k O F J,k O F Q,k D E A,k D F Q,k F J R,k A A M,k F B F,k F B M,k D K B,k B O G,k B S G,k F A J,k F F J,k F F K,k D E F,k D K M,k B T F,k E F A,k B M I,k D G R,k L L M,k G T J,k D K D,k F F I,k O D O,k O G D,k B K Q,k F S M,k G A M,k G J J,k K J B,k K K E,k B K R,k A F B,k A J K,k A R F,k A F A,k I F J,k I O B,k J D Q,k D R Q,k O G E,k O G G,k J M S,k A E S,k B J Q,k I B D,k G R B,k L D O,k L D Q,k L D R,k F E A,k F B G,k I O A,k L K M,k D M I,k F K A,k K M D]),
  ([N G Q R,N F G Q,P K M R,P A D E],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k M B J,k O A I,k D S F,k E J D,k K Q L,k O F J,k O G I,k D E A,k A A M,k F B F,k B O G,k B G J,k O A A,k D D T,k G T F,k L L D,k D G A,k D G I,k G K L,k G O S,k G Q I,k G Q M,k D I L,k F A Q,k L D T,k L L M,k I D G,k I L O,k J B E,k E F K,k F B T,k G A J,k L R Q,k G A E,k J T E,k D L A,k I B L,k F S F,k G I I,k L K E,k J I L,k K D E,k F E R,k D R L,k L D I]), ([P K L Q,N B G Q,P G J K,N E G Q],[k A A B,k A A D,k A A K,k A A L,k J S M,k L D D,k E G K,k A K D,k I L I]),
  ([P E I Q,N A B D,N K L Q,N D E F,N E G L,P K M R,N B G Q,N B G L,N F I L,N D I L,N E G Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k E E L,k B G Q,k J E G,k J M M,k D Q O,k D S I,k E J M,k I S J,k A A M,k F E L,k B F I,k B G J,k A D I,k A O E,k E G E,k G R B,k G T M,k B E O,k E G K,k I S M,k L I K,k O F I,k L S Q,k G B J,k I L B,k I O L,k I S K,k I K B,k E J T,k K R F,k A E E,k J M L,k E K E,k D R E,k L K M,k K M M,k F K A]), ([N I Q R,P F K R,N E I Q,N D E F,N F I Q],[k A A L,k A A O,k K D R,k F J R,k E E T,k K R G])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N G I L,N E G L,P G I T,P L M O],[k A A I,k A A K,k E S B,k L B S,k G E E,k E F M]), ([N E I Q,N B G L,N E G Q,P E J K,N K L Q,N B G Q,N A G I,N I Q R,N D E F,P E F Q],[k A A K,k A A O,k A A R,k A A S,k M B J,k E D B,k E G I,k B F K,k A A M,k B J S,k F E L,k A G E,k I B J,k O G M,k L L D,k J O S,k I S L,k E K I,k L O T,k I O L]),
  ([P B D F,N B G Q,N K L Q,N D E F,N E G L,P K M R,N B G L,N F I L,P E I Q,N E G Q,N A G I],[k A A I,k A A R,k E D O,k E J M,k A G S,k I B K,k I S L,k O G L]), ([N A B D,N B G Q,N K L Q,N D E F,N E G L,P K M R,N B G L,N F I L,P E I Q,N E G Q,N D I J],[k A A R,k O G L,k D L G,k I S L]),
  ([N F G Q,P K M R,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A M,k O D I,k O G J,k D E A,k A A M,k B Q A,k E F E,k D E F,k D K O,k G B J,k G K K,k G M B,k G Q L,k G T M,k L F T,k G T J,k L F O,k D B J,k A F K,k A K G,k B B K,k B I S,k B O S,k B O B,k D B K,k J E A,k K L F,k F A R,k A K F,k E E J,k O G K,k J S J,k E O O,k L L D,k F D I,k O G O,k A F I,k B G O,k D A A,k O B G,k E F F,k G S S,k E G K,k L I K,k O G Q,k B J R,k O G R,k O G S,k I K A,k F L A,k I D O,k I F M,k I J R,k K J S,k E A M,k J K M,k J K L,k E A S,k F E A,k L K M,k J D L,k F K A,k D T G,k K M M]), ([N K M O,N E Q T,N G I R,N B D G,N D E I,P K M R,P L M O,N D Q R,N B D K,N J K M],[k A A L,k A A O,k M B J,k O A I,k E A S,k F J K,k A A M,k F B G,k J K D,k L L L,k J L R,k K K Q,k F J S,k E A B,k L F B]),
  ([N F I L,N E Q R,P A B D,N D E G,N D E L,N D E I,N G I L,N K L Q,N G I R,P K M R,N D Q R,N B D K,N J K M,P G I Q,N F G M,P F I Q],[k A A B,k A A G,k A A I,k A A K,k A A O,k A A R,k A A S,k M B J,k O A I,k E G F,k E J M,k E L F,k F A K,k A A M,k F D I,k G Q T,k F L T,k F M G,k L L D,k D T B,k F S Q,k J J D,k F L O,k O I A,k L K M,k F K A,k K M M,k L R F,k D O T,k O G A,k J D L]), ([N G I Q,N G I L,P A B D,N D E G,N D E L,N D E I,N I Q R,P F G Q,N K L Q,P K M R],[k A A A,k A A B,k A A G,k A A L,k A A O,k M B J,k O A I,k F A O,k F F S,k L D Q,k L I K,k J D Q,k F J R,k A A M,k D K B,k E D I,k E I Q,k F B G,k L D R,k L L D,k A S J,k F L Q,k L K M,k F B M,k A S I,k F K A,k K M D,k L R F,k D T G,k J D L,k F E A,k O G A,k L D O,k G A M,k F A Q,k I I F,k I K S,k E A A,k I I G,k J L E]),
  ([P E Q R,N G I L,N F Q R,P A B D,P G I Q],[k A A G,k A A I,k A A K,k A A L,k A A O,k A A S,k O A I,k E L F,k F A K,k F L M,k F J R,k A A M,k B A M,k J J D,k G A M,k B A L,k D T B,k E I R,k I I G,k I I E,k L D L,k E A J,k J K O]), ([P D Q R,N E Q R,P A D E],[k A A G,k A A O,k A R G,k A A M,k A R I,k F T O,k A D M]),
  ([P G K O,N G I L,N D E G,N D E L,N D E I,P A B D,N K L Q,N G I R,P K M R,N E Q R,N D Q R,N J K M,P G I Q,N F G M,P F I Q,P E F I],[k A A I,k A A L,k A A O,k E L F,k F J R,k F M G,k J L S,k L D L,k A I K,k K G I,k O I B]), ([N G I L,N D E L,P A B D,N D E I,N K L Q,P K M R,P A D E,N I Q R],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k M B J,k O A I,k O A M,k O D A,k O G T,k L I K,k E G F,k E L F,k E S B,k F A K,k A A M,k E E E,k G Q T,k A M E,k L L D,k B D I,k O I D,k F B M,k B M G,k F M G,k O I E,k D D B,k K G B,k O I F,k K G F,k O I G,k E A B,k E I R,k J L R,k F S Q,k F B G,k L K M,k F K A,k K M D,k L R F,k D O T,k O G A,k J D L]),
  ([P A B D,P E I Q,N K L Q,P A D E,P K M R],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k O A I,k O A M,k O D I,k O G T,k F L D,k F J R,k A A M,k B J R,k E O Q,k F I T,k E E E,k E F E,k G R B,k G S B,k G T M,k L L D,k F L J,k B E O,k L I K,k O I I,k F K T,k G M J,k E F F,k B L M,k D S A,k E I J,k G A B,k B L L,k A S J,k F L R,k A E A,k A S I,k D T E,k O E B,k J D K,k F D G,k D E M,k D E R,k O E D,k K I B,k L K M,k K M B,k F K A,k D R F,k D T I,k O E E,k K G O,k A T B,k O E F,k O G A]), ([P G I L,P E G J,N E Q R,N K L Q,P K M R,N A B D,P E F G],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k M B J,k O A I,k B G J,k F J R,k A A M,k G M J,k G S R,k B G O,k G I S,k L L D,k B L M,k E I J,k F A B,k B G M,k F A R,k G E L,k B I B,k K I D,k K I G,k K I I,k E O J,k F E A,k F B G,k F B J,k L K M,k L K T,k F K A,k K M D,k F E G,k L I Q,k K G S,k F A F,k K I M,k J B M,k D O T,k O E I,k G T S,k F O A]),
  ([P K M O,P E G J,P A D E,N E Q R,P E I Q,N K L Q,P K M R],[k A A A,k A A G,k A A I,k A A O,k A A R,k A A S,k M B J,k O A I,k O A A,k O D I,k O I J,k L G L,k A A M,k F I D,k E E E,k L L D,k O I K,k F B M,k B T F,k F A J,k L B R,k F F I,k D S D,k E F K,k E I Q,k I A G,k O F S,k F E A,k K I D,k K I L,k F A Q,k J B E,k F S D,k I G K,k K D I,k F Q J,k J A A,k J B D,k L O T,k I L O]), ([P E G J,N E Q R,P K M R,P A D E,P E I Q,N K L Q],[k A A A,k A A G,k A A O,k O A I,k O I L,k A A M,k F B G,k G R B,k K I G,k L I K,k B G T,k E T K])
]
private def rs29 : List (List Lit × List Cid) := [
  ([N G I L,P G I Q,P E F G,N E Q R,N A B D,P F J K,P M O S,P B D G,P G K M,P K M R],[k A A B,k A A I,k A A K,k A A L,k A A O,k A A S,k M B J,k K I G,k L D K,k K L D,k E S B,k A A M,k B T Q,k F F J,k G M K,k G E D,k B T O,k L L L,k L K F,k E F L,k J B J,k F J S,k D K S,k L F E,k G F J,k K G E,k E I T]), ([P D E I,N K M O,N E Q R,P K M R,N A B D,P A D E,N D E K,P E I Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k D J E,k I A F,k O A M,k O D I,k O G T,k O I F,k A O I,k E G S,k F S E,k I G K,k I J T,k A A M,k F S D,k F B G,k A L A,k E E E,k E F E,k E M O,k L I K,k F Q J,k G B J,k E T B,k K D M,k J L R,k L D Q,k B E O,k F D O,k F J K,k L E L,k L E T,k J A A,k D L E,k L L L,k J E E,k O I O,k F J S,k D K S,k B G M,k D A E,k J A Q,k I T M,k E F M,k I M K,k F S B,k E K E,k L G D,k J O G,k K T J,k E E T]),
  ([P K O S,P F K O,N B Q R,P E F I,N E Q R,N I R S,P B D F,P B D G,N L R S,N G I K],[k A A S,k K T J,k M R L,k I T M,k K G I,k E J L]), ([N L M O,N F I M,P B D F],[k A A I,k A A R,k A A S,k D F B,k F D I,k E J O,k G F S]),
  ([P D E G,P B D F,P K M R,N E Q R,N K M O,P E I L,P E F I,P B D G,P M O S,N G Q T,P E K M,N K R S,P A D E,P G I Q],[k A A G,k A A L,k A A O,k A A R,k M B J,k D J E,k O A M,k O D I,k O D J,k O G T,k F R O,k A A M,k D A B,k F S D,k K A Q,k F D F,k F D G,k K A S,k G S B,k F R R,k B E O,k K I M,k D E M,k L G D,k L E L,k K B G,k I G J,k E G D,k K G J,k L G I,k F Q J,k O I S,k L E T,k L L L,k F J S,k L J D,k O I R,k J A G,k E E T,k I M A,k J O G,k E K E]), ([P B D F,P B D G,P K M R,P M O S,N K M O,N E Q R,P L M R,P G I L,P D J K,P E I L,P E F I,N K R S,P A D E,P G I Q],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M B J,k O A I,k B E T,k O D I,k O G T,k A A M,k D A B,k F S D,k F B G,k F B M,k E E E,k G S B,k K I G,k D D B,k G M J,k K G F,k E I J,k O D O,k G F M,k G F Q,k E G S,k O I T,k E F F,k J D F,k B G K,k G I S,k K G T,k K I J,k E G D,k I L S,k F B O,k E K E,k L L L,k K Q E,k F J S,k G Q K,k L J D]),
  ([N K M O,N F I J,P A D E,P K M R,N A B D,N E Q R,P L M R,N K R S,P E I Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A S,k O A I,k O D I,k O G T,k O I F,k A A M,k F B G,k F B M,k E E E,k E E J,k G R B,k G S B,k J L R,k K I G,k D D B,k L D Q,k L I K,k D L E,k K G F,k E O E,k E T K,k F D O,k F J K,k B A O,k J D E,k F S G,k O I O,k B A B,k O D O,k D L G,k O I Q,k E G E,k O J A,k A I B,k D K S,k D K T,k J B J,k O F F]), ([N B D F,P E G I,N E Q R,P I J R,P A B E,P B D I,N A B D,P F M O,P G I L,N D G J,N K L Q,N J K M],[k A A G,k A A L,k A A O,k A A R,k M B J,k O A I,k A I B,k B G O,k D L D,k L S I,k L O T,k F J R,k A A M,k B G M,k K I B,k I R G,k L L D,k F O A,k D E R,k F D M,k A B M,k F B M,k E B S,k F Q J,k B G K,k I T S,k K I I,k J G S]),
  ([N D E G,N E Q R,N A B D,N D E F,P J M O,N E G J,P F M O,N K L Q,N J K M],[k A A D,k A A I,k A A O,k A A R,k M B J,k O A I,k A M L,k E F J,k B G I,k E F F,k F J I,k A A M,k E E E,k A M K,k L B Q,k A O F,k L L D,k B G O,k D A D,k G A B,k G I S,k G M J,k D L G,k B G M,k K I K,k D A B,k A E D,k D L S,k E I J,k F A E,k F O A,k O J D,k G F M,k I L A,k K M E,k E J T,k D R E,k O E I,k K G L,k E O J]), ([N D J K,P G I L,P J M O,N G Q T,N G Q R,P A D E,P D E G,N E Q R,P B D F,N K L Q,P G J K,N B Q R,N J K M],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k M B J,k O D I,k F R L,k O D J,k B D D,k E O F,k I T I,k A A M,k D A D,k E R Q,k B Q G,k E E K,k L K T,k L L D,k D A B,k E O L,k E O J,k F R R,k J A S,k O B G,k E G J,k K B D,k O F B,k L G I,k J M L,k L I T,k E E Q,k K F M,k K M M]),
  ([P G I L,P B D F,N G Q R,N B Q R,P J M O,N A B D,P A D E,P D E G,N D E K,N G Q T,N E Q R,N K L Q,P G J K,N J K M],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k M B J,k O D I,k O D J,k O J F,k I T I,k F J I,k F J R,k A A M,k D A D,k A K M,k B Q G,k E E K,k A Q I,k L L D,k D A B,k F D G,k O F B,k F R R,k G F M,k D E R,k J M L,k K F O,k E E Q,k K M E,k O F D,k J B B,k D L J,k I O O]), ([P B D F,N E G J,P A D E,P K M R,N J K M,P K M O,N A B D,N E Q R,N K L Q],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O A M,k O D I,k O G T,k E S D,k D K J,k A A M,k E E E,k E F E,k B O M,k B M O,k F J Q,k G S B,k G T M,k L L D,k B E O,k B L L,k D D E,k L K M,k F B M,k E E J,k F E R,k F J J,k F K A,k D D B,k O J E,k K G F,k F R T,k F S B,k I G J,k I K G,k J R K,k F Q J,k G B R,k B R B,k E F A,k O D M,k O J G,k E S A,k L B Q,k L R F,k F R O,k B M T,k F S D,k L D O,k E E Q,k F E A,k J M R]),
  ([N E Q R,P E I Q,N K L Q,P K M R,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O A M,k O D I,k O G T,k O I J,k O I M,k F J R,k A A M,k F E L,k L K S,k E E E,k E F E,k E S E,k G R B,k G S B,k G T M,k L L D,k F J G,k B E O,k B M O,k L I K,k F B M,k B L L,k D D B,k O J B,k K G F,k L K M,k O J I,k F E R,k F K A,k D K S,k D K T,k D L A,k L O T,k O J E,k J B T,k J I L,k A D F,k F S B,k I G J,k O D J,k O D M,k F T I,k F Q J,k F D G,k A M M,k A Q F,k J G D,k B A B,k J G T,k A L G,k D L G,k L E J,k I T T,k J A A,k F R R,k J I D,k J M L,k K B I,k F D R,k L G I,k L J D]), ([P E I Q,N K L Q,P A D E,P K M R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k O G T,k O I J,k O J J,k A A M,k B J R,k F E L,k E E E,k F S M,k G J J,k G R B,k A R F,k A J K,k L I K,k J D Q,k D L G,k I R G,k L O T,k I M O,k I R A,k A R T,k E I J,k E I Q,k D L E,k G M J,k L D Q,k E L E,k I R D]),
  ([N D F G,N E I Q,P E F G,N G L M],[k A A G,k A A L,k A A O,k A A R,k O A I,k E I T,k F J R,k A A M,k E I R,k J S S,k G T M,k L E J]), ([P B D F,N K L Q,P K M R,P A D E],[k A A A,k A A G,k A A O,k A A R,k A A S,k M B J,k O A I,k O A M,k O D I,k O G T,k O J K,k A A M,k E E E,k E F E,k B J S,k G S B,k L L D,k B E O,k B F J,k B F K,k J O K,k F B M,k B G R,k B G S,k J O L,k B M F,k J O O,k B R B,k B T O,k E F A,k O J L,k O D M,k F L Q,k I R A,k I S S,k G J J,k G K T,k K D T,k K E D,k L D Q,k L I K,k E G S,k E F K,k O J I,k O A A])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N A B D,N J K M,N D E K,N E I Q,P K M R,N B D F,N K L Q],[k A A G,k A A L,k A A O,k A A R,k D L A,k L O T,k F J R,k A A M,k B D A,k G M F,k G M G,k K E D,k K E E,k E G S,k J G D,k L K M,k F E R]), ([P J M O,P A B D,N E I L,N D E G,N E Q R,P D F G,N K R S,N D E F,N F I L,N G I L],[k A A B,k A A I,k K M M,k L B Q,k E E Q,k E F J,k J M R,k O G A]),
  ([P A B D,N E Q R,P K M R,P D K Q,N G I Q,N K L Q,N E I L,P D F G,N D E F,N F I L,N G I L,P E G Q],[k A A G,k A A I,k A A K,k A A O,k A A R,k M B J,k E G F,k F K T,k A A M,k E T S,k F L D,k G T M,k L L D,k F L I,k O J Q,k F K A,k L K M,k E G S,k K E D,k G B R,k I K D,k I K E,k J K M,k E A S]), ([P J K M,N E I Q,P E F G,P K M R,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k O A I,k D E A,k L G L,k A A M,k L B M,k D E F,k F B G,k F A R,k G T J,k J S R,k L E D]),
  ([N K L Q,P K M R,P A D E],[k A A G,k A A K,k A A O,k A A R,k A A S,k O A I,k O A M,k O D I,k O G T,k O J K,k O J M,k A A M,k E E E,k E F E,k B O L,k B J S,k A F S,k D T B,k D T L,k G S B,k B E O,k B F J,k E G E,k J O K,k A T O,k B G R,k B G S,k J O L,k J S T,k J T D,k B R B,k O J S,k E B F,k O D M,k O J O,k F L E,k O J R,k K K E]), ([P E Q R,N G I L,N F Q R,P A B D,P K L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k L R Q,k G Q M,k F L M,k A A M,k E G E,k J J Q,k G A M,k E A O,k I I O,k I D D]),
  ([N D F G,N E Q R,P E F G,N J K M,P E I L,P G L Q,P K M R,N G I L,P A B D],[k A A I,k A A O,k O A I,k B T T,k A A M,k E I Q,k E I S,k B T S,k L B R,k L D K,k D D B,k E J A,k F J K,k G R A,k K G F,k K G E,k E J B,k L F F]), ([N L R S,P K O S,N K L R,N J M O,N E Q T,P E I L,P K M O,N G I L],[k L K Q,k F F M,k F K B,k K K O,k L L E]),
  ([N G I L,P A B D,P K M R,P A D E],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A O,k A A S,k M B J,k O A I,k O A M,k O D A,k O G T,k O J T,k E L F,k F A K,k F J R,k A A M,k B T Q,k F F J,k F F K,k F B F,k E E E,k E F E,k B O L,k B O M,k G B K,k G Q M,k L R Q,k O K A,k B T O,k L L M,k B G A,k D B R,k I E A,k E G E,k K G B,k O I F,k B K T,k E G K,k F L J,k K I R,k K I S,k O K B,k J B E,k F A Q,k G Q I,k L D D,k L R F,k F M G,k J J D,k F K A,k E A D,k F L O,k K J A,k B B E,k J E K,k F M O,k F B T,k O I A,k L B R,k E A A,k F T J,k J L S,k F B K,k O K D,k G R A,k K K T,k L D M,k J K E,k D Q J]), ([P A B D,P K M R,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k O A I,k O A M,k O D I,k O G T,k O J T,k O K E,k D E A,k F J R,k A A M,k E E E,k E F E,k G Q M,k G S D,k L R Q,k D A D,k D D T,k G S B,k G M J,k B E O,k E E J,k E F S,k B M G,k G S S,k B L K,k E I J,k F K T,k D E E,k L I K,k F A R,k A S J,k F L R,k E F F,k G Q I,k A S I,k G A B,k G O S,k O E B,k I D B,k L S J,k F A F,k F A I,k K G T,k E A M,k E A Q,k K K K,k D E M,k D E R,k B D B,k L K E,k O E D,k O E E,k L I I,k F K A]),
  ([N L R S,P D F I,P G I L,N G Q T,N A B D,P K O S,N D I K,N J M O,P K M O],[k A A A,k A A B,k A A G,k A A O,k A A R,k F K A,k A A M,k D A D,k G S S,k L I J,k L I O,k L K Q,k F E E,k F K B,k J F K,k L L E,k D K S,k L G B,k G F S,k F D K]), ([P G I L,N J M O,N A B D,P K M O,P A D E,P E G Q,P K L Q,N G Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k M B J,k O A I,k O A M,k O D I,k D E A,k D F S,k G M D,k G S D,k B T B,k L G K,k L G L,k F J R,k F K A,k A A M,k D A D,k F B F,k E E E,k D D T,k D F R,k D L G,k E E J,k D I G,k D J A,k K T G,k L E S,k L K L,k D A B,k G S S,k G M J,k G M M,k G I D,k G O B,k K T I,k B O G,k L L M,k L I O,k F A Q,k E F A,k E J I,k F A F,k G K G,k O D O,k G K E,k G O S,k L E M,k O B G,k D M K,k D R G,k E F F,k E M Q,k E G Q,k F O R,k O E R,k F R R,k F S B,k K I T,k B E I,k O K G,k L G I,k K B E,k K Q F,k F E F,k E F D,k J E J,k K B B,k D K S,k E K M,k I Q G]),
  ([P B D F,P D F G,P K L Q,P F G I],[k A A A,k A A B,k A A L,k G F J,k G K L,k L D D,k I L O,k F A R]), ([N G J K,P M O S,P K M O,N E Q R,P K L Q,N G K M,P A D E,N J M O],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A R,k M B J,k O A I,k G B K,k G Q M,k D B B,k E S E,k F A R,k D K E,k A A M,k B O I,k E I Q,k F B F,k D B G,k I E F,k L K L,k J B E,k E F K,k E F Q,k L L M,k F S D,k J T E,k K I F,k F B T,k F S F,k L K Q,k K D J,k L K F]),
  ([N J M O,N E Q R,P K M O,P A D E,P K M R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A S,k M B J,k O A I,k O A M,k O D I,k O I F,k O G T,k O J T,k O K F,k L G K,k F K A,k A A M,k E F E,k D I G,k K I T,k K T G,k L K L,k G S B,k B E O,k K T I,k B O G,k L L M,k L E S,k O K I,k E F A,k D S D,k E I Q,k F A J,k O D O,k J L J,k O K J,k D K S,k J E J,k F E E,k F E F,k O K K,k B M O,k L D D,k L E K,k F B A,k G A Q,k L K Q,k L D J,k L K F]), ([N G I L,N E G J,P G I Q,P J M O],[k A A I,k A A K,k E S B,k L B Q,k G E D,k E F J])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P G J K,P D F M,P B D I,P K O S,P J O R,P A D E,P E G Q,P K L Q,P J M O,N B D F,P I O R,N E Q R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k O A I,k D E A,k G K G,k G L T,k G Q I,k L D D,k L D E,k A A M,k D T B,k D D T,k O K M,k G S S,k G I D,k G L E,k O B G,k F A B,k L I M,k F E R,k J G B,k O E O,k E F F,k F R R,k F S B,k I G J,k K B F,k F Q J,k L G I,k O E T]), ([P L R S,N D E G,N E I L,P G M R,N G J L,P M O R,N I Q T],[k A A A,k A A B,k A A O,k D E A,k A A M,k G T G,k L K F,k L E A,k K D J,k E F Q]),
  ([N B D F,N E Q R,P K M O,P A D E,P K M R],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A R,k M B J,k O A I,k O A M,k O D I,k O I F,k O G T,k O J T,k O K F,k O K L,k D E A,k L G K,k L G L,k F J I,k F J R,k A A M,k D T B,k F B F,k E F E,k D F S,k G B K,k G M D,k G Q M,k A B D,k D K R,k D K S,k D K T,k D L A,k D D T,k D I G,k B E O,k D F R,k D L G,k D M F,k G L Q,k J L L,k J L M,k G L L,k D J O,k B S B,k F D R,k B O G,k B Q Q,k L L M,k F E I,k F D M,k F B T,k O K O,k E S D,k F A Q,k L D A,k I E F,k G J O,k J B E,k D S D,k E F K,k F S D,k I B L,k J T E,k K I F,k G I I,k F S F,k J I L,k F E R,k O K Q,k F G K,k L K Q,k L K A,k F E S,k L L E]), ([N G J K,P B D F,N B I J,P K M O],[k A A L,k O A I,k F A R,k L D A,k I L O,k E I Q]),
  ([P E G I,P J M O,P K L Q,N D E F,N E Q R,P B D F,N E G J,P G I L],[k A A B,k A A D,k A A I,k A A L,k A A O,k A A R,k O A I,k B G O,k D G B,k E S E,k F J I,k G A B,k G I S,k E E E,k L D E,k K I K,k I L A,k A E D,k G M J,k E J T,k E I J,k G O L,k G F M,k D R E,k K M E]), ([N L R S,P B D G,N A B D,N G Q R,N B Q R,N E Q R,P J M O,P B D F,P K L Q,P A D E,P G I L,P E J K,P D E G,N K L S],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k O D I,k O D J,k D I R,k G S D,k I T I,k F J R,k E E K,k F D G,k O F B,k D E R,k G O L,k K F O,k E E Q,k K M I,k K M M,k O F D,k K F M,k D L J,k L J D,k G I I,k E O G]),
  ([N E Q R,P K M O,P A D E,P K M R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k O A I,k O A M,k O D I,k O G T,k O J T,k O K F,k O K L,k O K R,k L G L,k A A M,k E E E,k E F E,k B O M,k G K L,k L K G,k D K O,k G S B,k B E O,k D B R,k O K S,k D D E,k D K M,k G K G,k G L T,k G Q I,k L D D,k G M T,k D L D,k O K M,k L F G,k G M J,k O B G,k O K T,k E I J,k E G J,k D R G,k E F F,k G F M,k G F O,k G F Q,k G J I,k F R R,k I G J,k F D B,k F Q J,k O L A,k L G I,k D D M,k J Q S,k K M E,k D M B,k E E Q,k A B J,k G O L,k F O O,k E J T,k I L J]), ([P K M O,P K M R,P A D E],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k O G T,k O J T,k O K F,k O L B,k D E A,k L G K,k L G L,k F J I,k A A M,k F B F,k E E E,k B O M,k G Q M,k L G O,k B L I,k F S M,k D D T,k D I G,k G A M,k G J J,k G S B,k D B R,k G T J,k B L G,k J J J,k J J Q,k D J O,k I I S,k I R O,k O E R,k B K Q,k F S O,k D L E,k B D D,k J I M,k L L M,k D R G,k B K R,k A Q R,k I Q R,k I R E,k D L K,k E O K,k G O S,k M F O,k E G J,k E M L,k I R I,k B K A,k L I J,k J T G,k D Q S,k A Q D,k E O R,k A J J,k A D T,k E G E,k I L D,k B G L,k G R A,k E L M,k G Q K,k G Q I,k L D D,k D D M,k D R I,k I I K,k L D J,k E L A,k G M J,k L I I,k E I J,k F E R,k I R A,k J I B,k D L A]),
  ([P K M R,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k O A I,k O A M,k O D I,k O G T,k O J T,k O K F,k O L D,k A A M,k E E E,k E F E,k G B K,k G S D,k D G D,k F B G,k G S B,k B E O,k D S R,k D D D,k G T A,k D E E,k F J F,k M O M,k G L T,k L D D,k L E Q,k D L D,k B G S,k D S S,k F D O,k F J K,k I I T,k G L Q,k G A M,k D K S,k O I O,k O J B,k G M J,k L G F,k E I J,k G F Q]), ([P F J K,N E Q R,P E F I,P B D G,N G Q R,P B D F,N F I O,N F I K,P M O R,P D F G,P J K M,N F G L,P K M Q],[k A A L,k A A O,k A A R,k A A S,k M Q Q,k K L L,k K O K,k A A M,k K L Q,k D D L,k L E T,k G F Q,k G F S,k K G I,k O I S,k L G G,k L G I,k E J J,k E J R,k K G J,k L J D,k L J L,k F J S]),
  ([N F J K,N E G J,P B D F,P G I L,N G Q R,P A D E,P E J K,N F I J,N K R S],[k A A D,k A A L,k A A R,k O F B,k E K A,k E F F,k I L A,k G I S]), ([P K L Q,P G I L,P B D F,P A D E,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k M B J,k O A I,k O D I,k O L E,k D E A,k G K G,k G Q I,k G S D,k L D E,k D I I,k F J R,k A A M,k E E E,k D D T,k O B G,k E E J,k D J D,k G M J,k E G K,k G O B,k E D E,k E I J,k J S M,k M Q Q,k A G L,k G F M,k G Q L,k L L M,k D J K,k F J M,k D J J,k F D G,k O L G,k D E R,k K O J,k I R A,k G J J,k K G K,k O L F]),
  ([P L M R,N E Q R,N K R S,P E F I,P F J K,P G I L,P B D F,N F I J,N G Q R,N F G L,P E J K,N K M R],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k D E A,k F J R,k A A M,k D D T,k D J D,k L L M,k F J M,k J O S,k K L L,k K L Q,k K I J,k L E T,k G F S,k J S J,k B G L,k J M K,k O I S,k E F F,k E J J,k E J K,k K G J,k G E K,k D E R,k L J G,k L G G,k K G K,k F J S,k E J R,k L J L]), ([N E Q R,P F J K,P B D F,N K R S,N F I J,P A D E,N D I J,P G I L,N G Q R],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A R,k A A S,k O A I,k O D I,k O L E,k D E A,k G G A,k F J I,k D A D,k D F E,k E E E,k E E J,k D D T,k A L F,k D A B,k G M J,k E G K,k E D E,k E I J,k A G L,k G F M,k G G M,k O L J,k D Q F,k D J O,k F B Q,k F D J,k M Q Q,k F T K,k G F S,k J M K,k K G G,k D O S,k A M S,k G A F,k G J A,k E M R,k E I B,k I A D,k G T S,k D L G,k F O D,k I M S]),
  ([P F J K,N G Q R,N D I J,N K R S,P B D F,N F I J,P A D E,P G I L],[k A A D,k A A G,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k O L E,k O L K,k A A M,k E E E,k O E R,k G J J,k G M J,k E I J,k I A D,k I R A,k D L G,k K Q J,k I R G,k E O J,k E M T,k J F R,k L L M,k F J M]), ([N G Q R,P G I L,P B D F,P A D E,P G J K],[k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k O L E,k O L I,k A A M,k B M O,k E E E,k L L D,k B L L,k G M J,k E D E,k A G L,k G G R,k B A B,k O L L,k B Q E,k B S B,k E K A,k F E A,k M Q Q,k B S A,k I L J,k L L M,k E E T,k I R K,k F E Q,k G J J,k J O M,k K I D,k F S D,k O L G,k A O E,k E G K])
]
private def rs32 : List (List Lit × List Cid) := [
  ([P G I L,P G J K,P A D E,P B D F],[k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k O L E,k O L I,k O L M,k A A M,k D A D,k B M O,k F I T,k G K K,k G Q L,k D A B,k B L L,k A K D,k B I S,k E E J,k I L J,k J M K,k J S J,k E K A,k M Q Q,k K L Q,k L L M,k F J M]), ([P G J K,P B D F,P A D E],[k A A O,k A A S,k M B J,k O L E,k O L O,k A A M,k F F K,k L B M,k L L M,k F J M]),
  ([P B D F,P A D E],[k A A A,k A A B,k A A D,k A A L,k A A R,k A A S,k O A I,k O L E,k O L Q,k F B I,k D B B,k E S E,k F A R,k D B A,k O A A,k B L M,k E I R,k E F L,k I K O,k J O R,k G J B,k F S D,k J B E]), ([N G I L,P J K M,P F K M,P A D E,N K R S],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A A S,k O A I,k O L E,k O L R,k A A M,k F F J,k L B M,k F B I,k D T B,k B M M,k D B B,k E S E,k F A R,k F G G,k B S B,k D B A,k O A A,k B S A,k D S E,k E F L,k D T J,k J O R,k J F M,k F S D,k J B E,k J Q G,k K I L,k F S K,k G A M,k J D Q,k I I M,k I B T]),
  ([P E Q R,P E G L,P M O R,P F K M,P J K M,P D F I,P G I L],[k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k G F G,k D G B,k D K J,k A A M,k D A D,k J J E,k J J G,k F J T,k G A M,k D A B,k F D I,k K L Q,k D Q F,k I I R,k G Q J,k B S B,k E K A,k I I L,k B S A,k I D R,k J F I,k D Q B]), ([N F J K,P E G I,N F G I,N E Q R,P M O R,N M R S,P F K M,N D E I,N B D F,N K R S],[k A A A,k A A L,k B Q F,k B S B,k F D R,k F D G,k B S A,k K G S,k D T J,k F A G,k J E I,k L J G,k K I Q,k K I A,k F A L]),
  ([P I K R,P D E Q,P L M R,P E L Q,N I M R,N B D F,N D E I,P F J K,N E Q R,N F G I,P E G I],[k A A A,k A A B,k A A K,k A A L,k A A O,k M B J,k B D L,k K G S,k F J R,k A A M,k G O A,k F A G,k D E R,k L L M,k D T E,k K I O,k K I B,k F D L,k L J G,k J B M,k F A M,k F J S,k D K S,k L J L,k F L J,k F L O,k J E L,k K K S]), ([P F I K,P I K M,P E F I,P D F I],[k A A E,k A A K,k A A R,k A A S,k J Q B,k D E I,k D F E,k J D K,k G F A]),
  ([P E G I,P E L Q,P I K R,P L M R,N B D F,N D E I,P F J K,N E Q R,N F G I,P D E Q,P G I M],[k O M B,k K I A]), ([P F J K,N E Q R,P J K M,P G M Q,P I K R,P L M R,N B D F,N F G I,P E F L,P E F I],[k A A B,k A A D,k A A K,k A A R,k A A S,k K L K,k K G G,k K L Q,k D A G,k D T F,k B F B,k J S J,k J T M,k D A B,k J J E,k G E L,k O M E,k B G J,k E F F,k B G I,k F K T,k G E I,k A O G,k D K S,k J M L,k A L G]),
  ([N I M R,P G L M,P L M R,N K M R,P K O S,P D E G,N F J O,P E F I,P I J O],[k A A K,k A A O,k A A R,k A A S,k A A M,k D F D,k G T D,k F D L,k L J F,k J S K,k F E J,k G E K,k L L G,k L G G]), ([P E G Q,N F J O,P K O S,N D I J,P L M R,P G L M,P G L R,P D E G,P A D E],[k A A D,k A A G,k A A K,k A A O,k A A S,k F S A,k F S B,k I G J,k O L E,k O L R,k F K T,k A A M,k B T O,k L F I,k L G G,k D K T,k D L G,k F Q J,k L G I,k F R M,k F E Q,k L L G,k E R R,k J F M,k F E J,k J A A,k L J A]),
  ([N E Q R,P L M R,P A D E],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O I F,k O L E,k O L R,k D K J,k F J R,k A A M,k D F D,k A F S,k D T B,k D K K,k D J A,k D J D,k L L M,k F K F,k D J K,k F E Q,k F J B,k F J M,k D J J,k O L S,k D A D,k G L E,k D A B,k D A I,k B L M,k F A D,k B L L,k D T E,k E B B,k O M D,k F D G,k D E R,k J L K,k B R E,k E B G,k O M F,k B S B,k F D R,k F E A,k B S A,k J L T,k D T J,k E B E,k J O M,k B J S,k F S D,k B J R,k A O E,k J E I,k O M A,k E G K,k E F F,k F R R,k J O G,k K B D,k O M G,k O M I,k J S J,k K B Q,k F D I,k G B J,k J S Q,k I K A,k J E M]), ([P L M R,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O L E,k O L R,k O M J,k D E A,k D K J,k F J R,k A A M,k D T B,k B L I,k F S M,k D E F,k D K K,k D J A,k D J D,k D K O,k G A M,k L L M,k B L G,k G T J,k F K F,k K J J,k D J K,k F E Q,k F J M,k F S O,k B K Q,k A R F,k D J J,k A Q R,k O L S,k E G K,k B T B,k J O S,k J D I,k B L L,k D T E,k J J E,k O L T,k F D I,k K L Q,k B G L,k B S B,k D R G,k B S A,k A E M,k D T J,k J S Q,k J E M]),
  ([P D E G,P A D E],[k A A D,k A A K,k A A L,k A A O,k A A R,k A A S,k O A A,k O D I,k O D J,k O L R,k O M K,k F J R,k A A M,k D F D,k B G I,k E E K,k E T D,k F D J,k F F K,k F J F,k L I D,k F S D,k J S J,k D A D,k B Q R,k E F T,k F K T,k F S B,k D A I,k F D M,k L I B,k D K S,k L G J,k F R S,k F E I,k K B J,k J F S]), ([P A D E],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O D I,k O L R,k O M K,k O M L,k F J R,k A A M,k D F E,k E E E,k D T B,k E T D,k F D J,k F F K,k F I S,k E F F,k L I D,k F S D,k G L E,k B D I,k E G D,k F A G,k G O A,k B G K,k G O S,k D T E,k L L D,k J J E,k F B M,k F S M,k K F A,k K G S,k F S L,k F D G,k J D K])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N L M R,P D G I,P E F G],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k O M M,k F I S,k F J I,k F J R,k D F E,k E T D,k F F K,k D J O,k L I D,k G E L,k G M J,k D O F,k F A D,k F A G,k J R J,k J D M,k G F A]), ([N F G I,P E G J,P E F G,P D G I,P E G L],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O M M,k B D O,k O M O,k B L M,k F A K,k A A M,k D F E,k A A T,k F A R,k G G M,k J J G,k L L M,k A B A,k G Q I,k G F G,k D L D,k L L D,k K I D,k O I K,k J D O,k F E A,k F J M,k G F A,k J Q D]),
  ([P E L M,P E G K,P F G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k O A I,k O M M,k F J R,k A A M,k B J L,k D F D,k D F E,k A A T,k G E M,k G F A,k A B A,k A D I,k I A M,k J D Q,k D Q M,k D S E,k D L G,k K I I,k I R G,k G J J]), ([P E Q R,P B E L],[k A A G,k A A O,k M B J,k B L I,k A A M,k B L G,k G J J,k K J K,k A J K]),
  ([N D E G],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k O A I,k O M M,k F J R,k A A M,k F B F,k A A T,k A D G,k D O A,k D O B,k D O D,k D O E,k G T M,k D Q F,k B E D,k B I J,k B E F,k B E L,k O M Q,k O M R,k D M D,k O M S,k K I I,k D S E,k I A M,k G E L,k J O R,k J R B,k F B G,k F E R,k J R F,k L K M,k D O K,k G E T]), ([N G L Q,P M O R,P K M R],[k A A E,k A A G,k A A K,k A A O,k A A R,k M B J,k O A I,k O M T,k A A M,k F B F,k G T M,k G E G,k L F L,k L E I,k D I O,k E S J,k E S M,k L K M,k D B R]),
  ([N K M O,P E F G,P K M R,N G I L,N G I Q,N F J K],[k A A A,k A A K,k A A L,k A A S,k O M T,k F D O,k G K O,k L B M,k I L M,k E S E]), ([P E F G,P F G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O M M,k O M T,k B D M,k G B T,k A A M,k G M J,k B D K,k D M R,k D M S,k D M T,k G T M,k F F K,k A M I,k G E D,k L L M,k G E L,k J M R,k J O M,k J R B,k F E Q,k F E R,k O O B,k D G E,k L K M,k G K L,k L D D,k I L M,k E S D]),
  ([P G I L,P F G I],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A R,k O A I,k O M M,k O M T,k O O D,k F J R,k A A M,k G J L,k K O I,k J M D,k D M F,k I M E,k G S B,k D O F,k D O L,k G E L,k K D A,k K D O,k I R Q,k K S I,k F O M]), ([P F G I],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O M M,k O M T,k O O D,k O O E,k F J R,k A A M,k E Q E,k E S A,k F F K,k G T M,k D B A,k G E D,k G E E,k L L M,k D B B,k L D R,k L F T,k L B M,k L D D,k G K T,k F J M,k E T R,k A K K,k I S Q,k I O Q,k K B T,k D O K]),
  ([P K M R,N K M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A A S,k O M M,k O M T,k O O F,k D J E,k A A M,k E O T,k F A J,k O O A,k D A D,k G E I,k G S S,k L I K,k E T K,k F D O,k B K E,k B R R,k J M L,k B K D,k B R Q,k D M R,k G D E,k G D F,k G D O,k L A I,k E R E,k K Q L,k G K K,k A K G,k I S I,k I O K,k K A Q,k D O K]), ([N K M O],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O M M,k O M T,k O O F,k O O G,k D G D,k D K J,k A A M,k F B F,k A A T,k A G D,k B L M,k E O T,k F A J,k F J T,k G E G,k F A R,k D A D,k G G M,k B I B,k D A B,k B G I,k D O F,k G E L,k E T B,k E T D,k L L M,k F E Q,k F J M,k J O M,k J O S,k D L Q,k D M S,k D O I,k G I L,k J B G,k I L I,k E Q T,k A K B,k K L L,k G K I]),
  ([P D E F],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k M B J,k O A I,k O M M,k O M T,k O O F,k O O I,k A A M,k F B F,k A G D,k B L M,k E O T,k F A J,k D G E,k G T M,k G E G,k F A R,k G D E,k L S G,k D A D,k G G M,k B I B,k L K M,k L L D,k J B G,k B G I,k F K A,k E Q S,k D O F,k G E L,k J R E,k D O J,k G E Q,k I L I,k E T L,k A K D,k K Q J,k G K K]), ([],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k O A I,k O M M,k O M T,k O O F,k O O I,k O O J,k D E A,k L G K,k A A M,k F B F,k A G D,k B L M,k F A J,k D M T,k D D T,k D I G,k G T M,k G E G,k F A R,k D A D,k G G M,k B I B,k G S S,k B G I,k D O F,k G E L,k J R B,k J R F,k J R G,k F E R,k D O K,k D O M,k L I O,k L K M,k E L A,k G E T,k G K E,k B K D,k I L I,k A Q M])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))))) (.node (.node (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24)))) (.node (.node (.node (.leaf rs25) (.leaf rs26)) (.node (.leaf rs27) (.leaf rs28))) (.node (.node (.leaf rs29) (.leaf rs30)) (.node (.leaf rs31) (.node (.leaf rs32) (.leaf rs33))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14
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
  have he11 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L Q,N F I K] := by by_contra hne; exact p12 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 4 6 8 <;> first | rfl | exact absurd ⟨N F I K, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N I L Q] := ⟨N I L Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 12 <;> first | rfl | exact absurd hv p13⟩
  have he14 : EvalCl fn [P I L M] := ⟨P I L M, List.Mem.head _, p14⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3.main
