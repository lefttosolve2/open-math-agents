import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.R1.H4`

Verified kernel-checked V16 Trie-LRAT refutation (2567 original clauses, 668
learned clauses, 18861 unit-propagation hints, max 93 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [P O R S], [P R S T], [N J K M,N M Q R], [N J K M], [N M Q R]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m1F A B D F, .m3F A B D F, .m3T A B D F, .m3T A B D G, .m1T A B D I, .m1T A B D J,
  .m3T A B D J, .m1T A B D L, .m3T A B D L, .m3T A B D O, .m1F A B E F, .m1T A B E F, .m2T A B E F, .m3T A B E J,
  .m1F A B E L, .m3F A B E L, .m1F A B E M, .m1T A B F I, .m3T A B F J, .m2T A B F L, .m3F A B F L, .m3F A B F M,
  .m2T A B F O, .m3F A B G J, .m3T A B G J, .m1F A B G M, .m3F A B G M, .m1T A B I J, .m1F A B I L, .m3F A B I L
]
private def sp1 : List (OrigSpec) := [
  .m3F A B L M, .m1T A D E F, .m3F A D E F, .m3T A D E F, .m1T A D E G, .m3F A D E G, .m3T A D E G, .m3T A D E J,
  .m3T A D E K, .m2F A D E M, .m3F A D E M, .m1T A D F J, .m3T A D F K, .m3F A D F M, .m1T A D G J, .m3T A D G K,
  .m1T A D I J, .m3F A E F G, .m3T A E F I, .m2F A E G I, .m3F A E G I, .m2F A E G M, .m3F A E G M, .m3T A E I J,
  .m3F A E I L, .m3F A E I M, .m3F A E L M, .m2F A F G I, .m3F A F G I, .m3T A F G J, .m3T A F I J, .m3F A F I L
]
private def sp2 : List (OrigSpec) := [
  .m3F A F I M, .m3F A F I O, .m3F A F J L, .m3F A G I L, .m3F A G I M, .m3F A I J L, .m3F A I J M, .m3F A I L M,
  .m1F B D E F, .m2F B D E F, .m2T B D E F, .m3F B D E F, .m1F B D E G, .m2F B D E G, .m3F B D E G, .m1F B D E I,
  .m3F B D E I, .m1F B D E J, .m3F B D E L, .m2F B D E M, .m3F B D E M, .m1F B D F G, .m1T B D F G, .m2T B D F G,
  .m3F B D F G, .m3T B D F G, .m1F B D F I, .m1T B D F I, .m1F B D F J, .m1T B D F J, .m3T B D F J, .m1T B D F L
]
private def sp3 : List (OrigSpec) := [
  .m1F B D G I, .m3F B D G I, .m1T B D G J, .m2T B D G J, .m3F B D G J, .m1F B D G M, .m3T B D I J, .m2F B D I L,
  .m2F B D L M, .m3T B E F G, .m2T B E F I, .m3T B E F I, .m2T B E F K, .m2T B E F L, .m3F B E F L, .m2T B E F M,
  .m1F B E G J, .m3F B E G L, .m2F B E G M, .m3F B E G M, .m3F B E I L, .m2F B E I M, .m3F B E I M, .m3F B E I O,
  .m3F B E I Q, .m2F B E L M, .m3F B E L M, .m1F B E O Q, .m3F B F G I, .m3F B F G J, .m3T B F G J, .m3T B F G K
]
private def sp4 : List (OrigSpec) := [
  .m2F B F G M, .m3F B F G M, .m3T B F I J, .m1F B F I L, .m2F B F I L, .m2T B F I L, .m3F B F I L, .m1F B F I M,
  .m2F B F I M, .m3F B F I M, .m3F B F J K, .m3F B F J L, .m2F B F L M, .m3F B F L M, .m2T B G I J, .m3T B G I J,
  .m3F B G I L, .m2F B G I M, .m3F B G I M, .m2T B G J K, .m2F B G L M, .m3F B G L M, .m3F B I J L, .m3F B I J M,
  .m1F B I L M, .m2F B I L M, .m2T B I L M, .m3F B I L M, .m3F B I M Q, .m1F D E F G, .m1T D E F G, .m2T D E F G
]
private def sp5 : List (OrigSpec) := [
  .m3F D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I, .m2T D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J,
  .m2T D E F J, .m3T D E F J, .m3F D E F K, .m1F D E F L, .m1T D E F L, .m2T D E F L, .m3F D E F L, .m3T D E F L,
  .m1F D E F M, .m1T D E F O, .m2T D E F O, .m3T D E F O, .m1F D E G I, .m2F D E G I, .m3F D E G I, .m1T D E G J,
  .m2T D E G J, .m3T D E G J, .m1F D E G K, .m1F D E G L, .m1T D E G L, .m3F D E G L, .m3F D E G M, .m2T D E G O
]
private def sp6 : List (OrigSpec) := [
  .m3T D E G O, .m3F D E G S, .m1T D E I J, .m2T D E I J, .m3T D E I J, .m1F D E I L, .m2F D E I L, .m3F D E I L,
  .m1F D E I M, .m3F D E I M, .m2T D E I O, .m3F D E I O, .m3F D E I S, .m2T D E J K, .m1F D E J L, .m2T D E J L,
  .m3F D E J L, .m1F D E J M, .m3F D E J M, .m1T D E J O, .m2T D E J O, .m3T D E J O, .m1F D E J Q, .m1F D E K L,
  .m3T D E K O, .m3F D E L M, .m1T D E L O, .m3F D E L Q, .m3F D E L S, .m3F D E M Q, .m2F D E M S, .m1F D F G I
]
private def sp7 : List (OrigSpec) := [
  .m1T D F G I, .m2F D F G I, .m3F D F G I, .m3T D F G I, .m1F D F G J, .m1T D F G J, .m2T D F G J, .m3F D F G J,
  .m3T D F G J, .m2T D F G K, .m3F D F G L, .m2F D F G M, .m2T D F G O, .m3T D F G O, .m1T D F I J, .m2T D F I J,
  .m3T D F I J, .m2F D F I L, .m3F D F I L, .m2F D F I M, .m3T D F I O, .m2T D F J K, .m3F D F J K, .m2F D F J L,
  .m2F D F J M, .m2T D F J O, .m3F D F J O, .m3T D F J O, .m1T D G I J, .m2T D G I J, .m3T D G I J, .m3T D G I K
]
private def sp8 : List (OrigSpec) := [
  .m3F D G I L, .m3T D G I O, .m1F D G J K, .m2T D G J K, .m3F D G J K, .m1F D G J O, .m2T D G J O, .m3F D G J O,
  .m3T D G J O, .m2T D G L O, .m2F D I J K, .m3F D I J K, .m3F D I J M, .m2T D I J O, .m2T D I L O, .m3T D I L O,
  .m2T D I M O, .m3F D J K L, .m2T D J K O, .m3T D J K O, .m3T D J K Q, .m2T D J L O, .m2T D J L Q, .m2T D J M O,
  .m2T D L M Q, .m3T D O Q R, .m1F E F G I, .m1T E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I, .m1F E F G J
]
private def sp9 : List (OrigSpec) := [
  .m3F E F G J, .m3T E F G J, .m3F E F G K, .m1F E F G L, .m2F E F G L, .m2T E F G L, .m3F E F G L, .m1F E F G M,
  .m2F E F G M, .m3T E F G M, .m2T E F G O, .m3T E F G O, .m1F E F G Q, .m1T E F I J, .m2T E F I J, .m3T E F I J,
  .m1F E F I L, .m2F E F I L, .m2T E F I L, .m3F E F I L, .m1F E F I M, .m2F E F I M, .m3F E F I M, .m1T E F I S,
  .m2F E F J K, .m2T E F J K, .m2F E F J L, .m2F E F J M, .m2T E F J O, .m3T E F J O, .m1F E F J Q, .m1F E F K L
]
private def sp10 : List (OrigSpec) := [
  .m1F E F L M, .m2F E F L M, .m3F E F L M, .m2F E F L Q, .m3F E F L Q, .m2F E F M Q, .m1T E F M S, .m2T E G I J,
  .m3T E G I J, .m1F E G I L, .m2F E G I L, .m2T E G I L, .m3F E G I L, .m1F E G I M, .m1T E G I M, .m2F E G I M,
  .m3F E G I M, .m3T E G I M, .m2T E G I O, .m3F E G I O, .m3F E G I S, .m2T E G J K, .m3F E G J K, .m2F E G J M,
  .m2T E G J O, .m3T E G J O, .m3F E G J Q, .m3F E G K Q, .m1F E G L M, .m2F E G L M, .m3F E G L M, .m2T E G L O
]
private def sp11 : List (OrigSpec) := [
  .m2F E G L Q, .m3F E G L Q, .m2T E G M O, .m2T E G M Q, .m3T E G M Q, .m3F E G M S, .m1T E I J K, .m2F E I J K,
  .m3F E I J K, .m2F E I J L, .m1T E I J M, .m1F E I K L, .m1F E I L M, .m2F E I L M, .m2T E I L M, .m3F E I L M,
  .m2T E I L O, .m3T E I L O, .m2F E I L Q, .m3F E I L Q, .m2F E I L S, .m3F E I L S, .m2T E I M O, .m3T E I M O,
  .m2T E I M Q, .m1F E I M R, .m3F E I M S, .m3T E I M S, .m3T E I M T, .m2F E J K M, .m3F E J K M, .m2T E J K O
]
private def sp12 : List (OrigSpec) := [
  .m3T E J K O, .m3F E J K Q, .m2F E J L M, .m3F E J L M, .m2T E J M Q, .m3T E K M Q, .m3F E K Q T, .m2F E K S T,
  .m1F E L M Q, .m2T E L M Q, .m3T E L M Q, .m2T E L M R, .m1T E L M S, .m2F E L M S, .m3F E L M S, .m2T E L Q R,
  .m3F E L Q S, .m2F E M Q R, .m3F E M Q R, .m2F E M Q S, .m3T E O Q R, .m1F F G I J, .m2T F G I J, .m3T F G I J,
  .m1F F G I L, .m1T F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M
]
private def sp13 : List (OrigSpec) := [
  .m1F F G I O, .m2T F G I O, .m3F F G I O, .m3T F G I O, .m1F F G J K, .m2F F G J K, .m2T F G J K, .m3F F G J K,
  .m1F F G J L, .m3F F G J L, .m1F F G J M, .m3F F G J M, .m2T F G J O, .m3F F G J O, .m3T F G J O, .m1F F G K L,
  .m2F F G L M, .m3F F G L O, .m3T F G L O, .m1T F G M O, .m2F F I J K, .m3F F I J K, .m1T F I J L, .m2F F I J L,
  .m3F F I J M, .m2T F I J O, .m3F F I J O, .m3T F I J O, .m1T F I J Q, .m1F F I K L, .m3F F I K O, .m1F F I L M
]
private def sp14 : List (OrigSpec) := [
  .m1T F I L M, .m2F F I L M, .m3F F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L Q, .m3F F I L Q, .m3T F I L R,
  .m2F F I L S, .m2T F I M O, .m3T F I M O, .m1F F I M S, .m3F F J K L, .m2F F J K M, .m3F F J K M, .m2T F J K O,
  .m3T F J K O, .m2T F J L O, .m2T F J M O, .m3T F J M Q, .m3T F K M Q, .m2F F K Q S, .m3F F K Q S, .m2T F L M O,
  .m3F F L M O, .m2T F L M R, .m2F F L M S, .m3F F L M S, .m2T F L Q R, .m3F F L R T, .m2F F L S T, .m2F F M Q R
]
private def sp15 : List (OrigSpec) := [
  .m3F F M Q R, .m2F F M Q S, .m2F F M S T, .m3F F M S T, .m3T F O Q R, .m2F G I J K, .m1T G I J L, .m1T G I J M,
  .m2T G I J O, .m3T G I J O, .m1F G I K L, .m2F G I K L, .m1F G I L M, .m2F G I L M, .m3F G I L M, .m2T G I L O,
  .m3T G I L O, .m2F G I L Q, .m2T G I L Q, .m3F G I L Q, .m2F G I L S, .m2T G I M O, .m3T G I M O, .m1F G I M S,
  .m1F G J K L, .m2F G J K L, .m3F G J K L, .m2F G J K M, .m3F G J K M, .m2T G J K O, .m3T G J K O, .m3T G J K Q
]
private def sp16 : List (OrigSpec) := [
  .m2T G J L O, .m2T G J L Q, .m2T G J M O, .m3T G J M Q, .m1T G K M Q, .m3T G K M Q, .m2T G L M O, .m2T G L M Q,
  .m3T G L M Q, .m2F G L M S, .m3F G L M S, .m1F G L O Q, .m3F G L O Q, .m3F G L R T, .m2F G L S T, .m1F G M O Q,
  .m3F G M O Q, .m2F G M S T, .m3F G M S T, .m1T G O Q R, .m3T G O Q R, .m3F I J K L, .m2F I J K M, .m3F I J K M,
  .m1F I J K Q, .m2F I J K Q, .m3F I J K Q, .m1F I J L Q, .m2F I J M Q, .m1F I J O Q, .m2F I J O Q, .m2T I K L M
]
private def sp17 : List (OrigSpec) := [
  .m1F I K L Q, .m2T I K L Q, .m1F I K O Q, .m3F I K O Q, .m2F I K Q R, .m3T I K Q R, .m3F I K Q T, .m2F I K R S,
  .m3F I K R T, .m2F I K S T, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1T I L M Q, .m2F I L M Q, .m2T I L M Q,
  .m3F I L M Q, .m3T I L M Q, .m2F I L M S, .m3F I L M S, .m3T I L O Q, .m3T I L Q R, .m2F I L Q S, .m3F I L Q S,
  .m3T I L Q T, .m2F I L R S, .m3F I L R T, .m1F I L S T, .m2F I L S T, .m2T I L S T, .m3F I L S T, .m1F I M O Q
]
private def sp18 : List (OrigSpec) := [
  .m3F I M O Q, .m2F I M Q R, .m3F I M Q R, .m3F I M Q T, .m2F I M S T, .m3F I M S T, .m3T I O Q R, .m2F I Q S T,
  .m3F I Q S T, .m2T I R S T, .m3T I R S T, .m1F J K L O, .m1F J K L Q, .m3F J K L Q, .m1F J K M O, .m1F J K M Q,
  .m1T J K O Q, .m3T J K O Q, .m2T J K O T, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m1T J K Q T, .m2F J L M Q,
  .m2T J L M Q, .m2F J L M S, .m3F J L M S, .m2T J L Q R, .m3T J L Q R, .m1T J O Q R, .m3T J O Q R, .m3T J O R S
]
private def sp19 : List (OrigSpec) := [
  .m3T J Q S T, .m1T K L M Q, .m3T K L M Q, .m1T K L M R, .m3T K L M R, .m2T K L O Q, .m1T K L Q R, .m2T K L Q R,
  .m3T K L Q R, .m2T K L Q S, .m3T K L Q T, .m2T K L R S, .m2T K L S T, .m2F K M Q R, .m1T K M Q S, .m3T K O Q S,
  .m2T K O R S, .m1F K Q R S, .m1T K Q R S, .m3F K Q R S, .m3F K Q R T, .m3T K Q R T, .m1F K Q S T, .m1T K Q S T,
  .m2F K Q S T, .m3F K Q S T, .m2T K R S T, .m3T K R S T, .m1F L M O Q, .m1F L M O R, .m1F L M Q R, .m1T L M Q R
]
private def sp20 : List (OrigSpec) := [
  .m2F L M Q R, .m3F L M Q R, .m3F L M Q T, .m1F L M R S, .m3F L M R S, .m3F L M R T, .m2F L M S T, .m3F L M S T,
  .m1T L Q R S, .m2F L Q R S, .m3F L Q R S, .m3F L Q R T, .m2F L Q S T, .m3F L Q S T, .m2T L R S T, .m3T L R S T,
  .m2F M Q R S, .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m2T M Q S T, .m2T M R S T, .m3T M R S T, .m2F O Q R S,
  .m3F O Q R S, .m2T O R S T, .m3T O R S T, .m1F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F K
]
private def sp21 : List (OrigSpec) := [
  .k5 A B D F L, .k5 A B D F O, .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D G O, .k5 A B D I J, .k5 A B D I O,
  .k5 A B D J K, .k5 A B D J O, .k5 A B D K O, .k5 A B D L O, .k5 A B D M O, .k5 A B D M Q, .k5 A B E F G, .k5 A B E F J,
  .k5 A B E F O, .k5 A B E G J, .k5 A B E G O, .k5 A B E I J, .k5 A B E J O, .k5 A B E M O, .k5 A B F G J, .k5 A B F G K,
  .k5 A B F G O, .k5 A B F I J, .k5 A B F J O, .k5 A B F K O, .k5 A B G I J, .k5 A B G J O, .k5 A B G K O, .k5 A B I J O
]
private def sp22 : List (OrigSpec) := [
  .k5 A B I L O, .k5 A B I M O, .k5 A B J K O, .k5 A B L M Q, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E F O,
  .k5 A D E G I, .k5 A D E G J, .k5 A D E G K, .k5 A D E G O, .k5 A D E I J, .k5 A D E J O, .k5 A D E K O, .k5 A D E K Q,
  .k5 A D E L O, .k5 A D E Q R, .k5 A D F G J, .k5 A D F G O, .k5 A D F I J, .k5 A D F J O, .k5 A D F K O, .k5 A D F L O,
  .k5 A D G I J, .k5 A D G I K, .k5 A D G J O, .k5 A D G K O, .k5 A D I L O, .k5 A D J K O, .k5 A D J O T, .k5 A D K Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 A E F G J, .k5 A E F G O, .k5 A E F I J, .k5 A E F J O, .k5 A E F K O, .k5 A E G I J, .k5 A E G J O, .k5 A E I L O,
  .k5 A E J K O, .k5 A E J O T, .k5 A F G I J, .k5 A F G J O, .k5 A F G K O, .k5 A F G M O, .k5 A F I K O, .k5 A F I L O,
  .k5 A F J K O, .k5 A G I J O, .k5 A G I L O, .k5 A G K Q R, .k5 A I L M Q, .k5 A J K Q R, .k5 A J K Q S, .k5 B D F G J,
  .k5 B D F G O, .k5 B D F I J, .k5 B D F J K, .k5 B D F J O, .k5 B D F K O, .k5 B D F L O, .k5 B D F M O, .k5 B D F M Q
]
private def sp24 : List (OrigSpec) := [
  .k5 B D G I J, .k5 B D G J O, .k5 B D G K O, .k5 B D I J O, .k5 B D I L O, .k5 B D J K O, .k5 B E F G J, .k5 B E F G K,
  .k5 B E F G O, .k5 B E F I J, .k5 B E F I K, .k5 B E F I M, .k5 B E F J O, .k5 B E F K O, .k5 B E F L O, .k5 B E F M O,
  .k5 B E G I J, .k5 B E G I K, .k5 B E G J O, .k5 B E G L O, .k5 B E I J O, .k5 B E I L O, .k5 B E I M O, .k5 B E J K O,
  .k5 B F G I J, .k5 B F G K O, .k5 B F G L O, .k5 B F I J O, .k5 B F I L O, .k5 B F J K O, .k5 B G I J O, .k5 B G I L O
]
private def sp25 : List (OrigSpec) := [
  .k5 B G J K O, .k5 B G M S T, .k5 B J K Q R, .k5 B J K Q S, .k5 B L M Q T, .k5 B L M S T, .k5 B O Q S T, .k5 D E F G I,
  .k5 D E F G J, .k5 D E F G K, .k5 D E F G L, .k5 D E F G O, .k5 D E F I J, .k5 D E F I L, .k5 D E F I M, .k5 D E F I O,
  .k5 D E F J K, .k5 D E F J O, .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F M O, .k5 D E F M Q, .k5 D E F M R,
  .k5 D E F Q R, .k5 D E G I J, .k5 D E G J K, .k5 D E G J O, .k5 D E G K O, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O
]
private def sp26 : List (OrigSpec) := [
  .k5 D E I J O, .k5 D E I J Q, .k5 D E I K O, .k5 D E I L O, .k5 D E I M O, .k5 D E I M Q, .k5 D E J K O, .k5 D E J K Q,
  .k5 D E J L O, .k5 D E J M O, .k5 D E J O T, .k5 D E J Q R, .k5 D E K Q R, .k5 D E L M O, .k5 D E L M Q, .k5 D F G I J,
  .k5 D F G J K, .k5 D F G J O, .k5 D F G K O, .k5 D F G L M, .k5 D F G L O, .k5 D F G L Q, .k5 D F G M O, .k5 D F G Q R,
  .k5 D F I J O, .k5 D F I K O, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F J K O, .k5 D F K Q R, .k5 D F L M Q
]
private def sp27 : List (OrigSpec) := [
  .k5 D F L R T, .k5 D G I J M, .k5 D G I J O, .k5 D G I K O, .k5 D G I K S, .k5 D G I L O, .k5 D G I L Q, .k5 D G I M O,
  .k5 D G I M Q, .k5 D G J K O, .k5 D G K Q R, .k5 D G K Q S, .k5 D G L M O, .k5 D I K Q R, .k5 D I L M Q, .k5 D I L O Q,
  .k5 D I L Q S, .k5 D J K O Q, .k5 D J K O T, .k5 D J K Q R, .k5 D J K Q S, .k5 D J K Q T, .k5 D J L M O, .k5 D J Q R T,
  .k5 D K L M Q, .k5 D K Q R T, .k5 D K Q S T, .k5 D O Q S T, .k5 D O R S T, .k5 E F G I J, .k5 E F G J O, .k5 E F G K O
]
private def sp28 : List (OrigSpec) := [
  .k5 E F G L M, .k5 E F G L O, .k5 E F G L Q, .k5 E F G M O, .k5 E F I J O, .k5 E F I J Q, .k5 E F I K O, .k5 E F I K Q,
  .k5 E F I L M, .k5 E F I L O, .k5 E F I M O, .k5 E F I M Q, .k5 E F J K O, .k5 E F J L O, .k5 E F K Q R, .k5 E F L M Q,
  .k5 E F L Q R, .k5 E F M S T, .k5 E G I J O, .k5 E G I K O, .k5 E G I K Q, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O,
  .k5 E G I M Q, .k5 E G J K O, .k5 E G J K Q, .k5 E G J L O, .k5 E G K Q R, .k5 E G L M O, .k5 E G L M Q, .k5 E G M S T
]
private def sp29 : List (OrigSpec) := [
  .k5 E I K Q R, .k5 E I L M O, .k5 E I L M Q, .k5 E I L O Q, .k5 E I L O R, .k5 E I L Q R, .k5 E I L Q S, .k5 E I O Q S,
  .k5 E J K Q R, .k5 E J K Q S, .k5 E J L M O, .k5 E J L Q R, .k5 E K L M O, .k5 E K L M Q, .k5 E K L M R, .k5 E K L M T,
  .k5 E K Q S T, .k5 E O Q S T, .k5 E O R S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I K O, .k5 F G I K Q, .k5 F G I L O,
  .k5 F G I L Q, .k5 F G I M O, .k5 F G I M Q, .k5 F G J K O, .k5 F G J K Q, .k5 F G J O T, .k5 F G J Q R, .k5 F G K Q R
]
private def sp30 : List (OrigSpec) := [
  .k5 F G K Q S, .k5 F G L M O, .k5 F G L M Q, .k5 F G L M S, .k5 F G L Q R, .k5 F G Q R T, .k5 F I K M S, .k5 F I K Q R,
  .k5 F I L M O, .k5 F I L M Q, .k5 F I L M S, .k5 F I L O Q, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L Q T, .k5 F I L S T,
  .k5 F I Q R T, .k5 F I R S T, .k5 F J K O Q, .k5 F J K O T, .k5 F J K Q R, .k5 F J K Q S, .k5 F J K S T, .k5 F J L M O,
  .k5 F J L M Q, .k5 F J L Q R, .k5 F J O Q S, .k5 F J O S T, .k5 F K L M O, .k5 F K L M Q, .k5 F K L M S, .k5 F K Q R T
]
private def sp31 : List (OrigSpec) := [
  .k5 F K Q S T, .k5 F L Q R T, .k5 F O Q S T, .k5 F O R S T, .k5 G I J O Q, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q,
  .k5 G I L M S, .k5 G I L M T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L S T, .k5 G I O Q S, .k5 G I Q S T, .k5 G J K O Q,
  .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K S T, .k5 G J L M O, .k5 G J L M Q, .k5 G J L Q R, .k5 G J L Q T,
  .k5 G J O R S, .k5 G J O S T, .k5 G J Q R T, .k5 G J Q S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M R, .k5 G K L M S
]
private def sp32 : List (OrigSpec) := [
  .k5 G K L M T, .k5 G K L Q R, .k5 G K M S T, .k5 G K Q R T, .k5 G K Q S T, .k5 G L Q R T, .k5 G L Q S T, .k5 G O Q S T,
  .k5 G O R S T, .k5 I K L M Q, .k5 I L M S T, .k5 I L O Q S, .k5 I L O R S, .k5 I L Q S T, .k5 I O Q S T, .k5 I O R S T,
  .k5 J K O Q S, .k5 J K O R S, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J L Q R T, .k5 J L Q S T, .k5 J L R S T,
  .k5 J O Q S T, .k5 J O R S T, .k5 K L M O Q, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M S T, .k5 K L Q R T, .k5 K L Q S T
]
private def sp33 : List (OrigSpec) := [
  .k5 K L R S T, .k5 M O Q S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F J, .k6 A B D E F L, .k6 A B D E F M, .k6 A B D E F S,
  .k6 A B D E G I, .k6 A B D E G J, .k6 A B D E G L, .k6 A B D E G M, .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E I L, .k6 A B D E I M,
  .k6 A B D E I S, .k6 A B D E I T, .k6 A B D E J L, .k6 A B D E J M, .k6 A B D E K L, .k6 A B D E L M, .k6 A B D E L Q, .k6 A B D E L S,
  .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E M S, .k6 A B D E Q S, .k6 A B D E S T, .k6 A B D F G I, .k6 A B D F G J, .k6 A B D F G O
]
private def sp34 : List (OrigSpec) := [
  .k6 A B D F I L, .k6 A B D F I M, .k6 A B D F I O, .k6 A B D F I S, .k6 A B D F J L, .k6 A B D F L M, .k6 A B D G I L, .k6 A B D G I M,
  .k6 A B D G J Q, .k6 A B D G K L, .k6 A B D I L M, .k6 A B D L Q R, .k6 A B E F G I, .k6 A B E F L M, .k6 A B E F S T, .k6 A B E G I L,
  .k6 A B E G L M, .k6 A B E I L M, .k6 A B E I L S, .k6 A B E I L T, .k6 A B E I S T, .k6 A B E L M S, .k6 A B E L S T, .k6 A B E M Q R,
  .k6 A B E M S T, .k6 A B E Q R S, .k6 A B F G O R, .k6 A B F I L M, .k6 A B F I L S, .k6 A B F I L T, .k6 A B F I M S, .k6 A B F I S T
]
private def sp35 : List (OrigSpec) := [
  .k6 A B F L M S, .k6 A B F L Q R, .k6 A B F L Q S, .k6 A B F M S T, .k6 A B F Q R S, .k6 A B G I L M, .k6 A B G I L S, .k6 A B G I L T,
  .k6 A B G I S T, .k6 A B G M Q R, .k6 A B G M S T, .k6 A B I J K L, .k6 A B I L M S, .k6 A B I L Q R, .k6 A B I L Q S, .k6 A B I M Q R,
  .k6 A B I M S T, .k6 A B I Q S T, .k6 A B L M S T, .k6 A B L Q R S, .k6 A B M Q R S, .k6 A D E F G I, .k6 A D E F G L, .k6 A D E F G S,
  .k6 A D E F I L, .k6 A D E F I M, .k6 A D E F I S, .k6 A D E F I T, .k6 A D E F K L, .k6 A D E F L M, .k6 A D E F L S, .k6 A D E F L T
]
private def sp36 : List (OrigSpec) := [
  .k6 A D E F M Q, .k6 A D E F M S, .k6 A D E F S T, .k6 A D E G I S, .k6 A D E G L M, .k6 A D E G L S, .k6 A D E G L T, .k6 A D E G M S,
  .k6 A D E G S T, .k6 A D E I M R, .k6 A D E I M S, .k6 A D E I S T, .k6 A D E J L M, .k6 A D E L S T, .k6 A D E M Q R, .k6 A D E M S T,
  .k6 A D E Q R S, .k6 A D F G I S, .k6 A D F G L M, .k6 A D F G M S, .k6 A D F G S T, .k6 A D F I L M, .k6 A D F J L M, .k6 A D F L R S,
  .k6 A D F M Q R, .k6 A D F M S T, .k6 A D G I L M, .k6 A D G L S T, .k6 A D G M S T, .k6 A D I L S T, .k6 A D J L M S, .k6 A D L Q R S
]
private def sp37 : List (OrigSpec) := [
  .k6 A D L Q S T, .k6 A D M Q R S, .k6 A E F G I L, .k6 A E F I L M, .k6 A E F I L S, .k6 A E F L M S, .k6 A E F L S T, .k6 A E F M R S,
  .k6 A E F M S T, .k6 A E G I L M, .k6 A E G I L S, .k6 A E G I L T, .k6 A E G J K L, .k6 A E G L S T, .k6 A E G M S T, .k6 A E I J K L,
  .k6 A E I L M S, .k6 A E I L S T, .k6 A E I M S T, .k6 A E L M S T, .k6 A E L Q R S, .k6 A E M Q R S, .k6 A F G I L M, .k6 A F G I M S,
  .k6 A F G J K L, .k6 A F G L Q R, .k6 A F I J K L, .k6 A F I J K Q, .k6 A F I L M S, .k6 A F I L Q S, .k6 A F I M S T, .k6 A F L Q R S
]
private def sp38 : List (OrigSpec) := [
  .k6 A F M Q R S, .k6 A G I L M S, .k6 A G I L S T, .k6 A G I M S T, .k6 A G L Q R S, .k6 A G M Q R S, .k6 A I J L M S, .k6 A I J Q R S,
  .k6 A I L M S T, .k6 A I L Q R S, .k6 A I L Q S T, .k6 A I M Q R S, .k6 A L M Q R S, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G M,
  .k6 B D E F G O, .k6 B D E F G S, .k6 B D E F I L, .k6 B D E F I M, .k6 B D E F I Q, .k6 B D E F I S, .k6 B D E F I T, .k6 B D E F J L,
  .k6 B D E F K L, .k6 B D E F L M, .k6 B D E F L S, .k6 B D E F L T, .k6 B D E F M Q, .k6 B D E F M S, .k6 B D E F M T, .k6 B D E F O R
]
private def sp39 : List (OrigSpec) := [
  .k6 B D E F Q S, .k6 B D E F S T, .k6 B D E G I L, .k6 B D E G I M, .k6 B D E G I Q, .k6 B D E G I S, .k6 B D E G I T, .k6 B D E G J L,
  .k6 B D E G K L, .k6 B D E G L M, .k6 B D E G L Q, .k6 B D E G L S, .k6 B D E G L T, .k6 B D E G M S, .k6 B D E G O R, .k6 B D E G S T,
  .k6 B D E I K L, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I L T, .k6 B D E I M S, .k6 B D E I M T, .k6 B D E I O Q,
  .k6 B D E I Q S, .k6 B D E I R S, .k6 B D E I S T, .k6 B D E J K L, .k6 B D E J L M, .k6 B D E J M S, .k6 B D E J Q S, .k6 B D E L M Q
]
private def sp40 : List (OrigSpec) := [
  .k6 B D E L M R, .k6 B D E L M S, .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L R S, .k6 B D E L R T, .k6 B D E L S T, .k6 B D E M Q R,
  .k6 B D E M R S, .k6 B D E M S T, .k6 B D E Q R S, .k6 B D E Q S T, .k6 B D F G I L, .k6 B D F G I M, .k6 B D F G I S, .k6 B D F G J L,
  .k6 B D F G K L, .k6 B D F G L M, .k6 B D F G L S, .k6 B D F G L T, .k6 B D F G M S, .k6 B D F G O R, .k6 B D F I K L, .k6 B D F I L M,
  .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I M R, .k6 B D F I M S, .k6 B D F I O Q, .k6 B D F I S T, .k6 B D F J K L, .k6 B D F J K Q
]
private def sp41 : List (OrigSpec) := [
  .k6 B D F L M S, .k6 B D F L Q S, .k6 B D F L R S, .k6 B D F L S T, .k6 B D F M S T, .k6 B D G I K L, .k6 B D G I K M, .k6 B D G I L M,
  .k6 B D G I L S, .k6 B D G I L T, .k6 B D G I M S, .k6 B D G J K L, .k6 B D G J K Q, .k6 B D G L M S, .k6 B D G L Q R, .k6 B D G L S T,
  .k6 B D G M S T, .k6 B D I J K L, .k6 B D I L M S, .k6 B D I L Q R, .k6 B D I L Q S, .k6 B D I L S T, .k6 B D I M R S, .k6 B D I M S T,
  .k6 B D J K Q T, .k6 B D J L M S, .k6 B D J L Q S, .k6 B D J M S T, .k6 B D L M O Q, .k6 B D L M S T, .k6 B D L Q R S, .k6 B D M Q R S
]
private def sp42 : List (OrigSpec) := [
  .k6 B E F G I L, .k6 B E F I L M, .k6 B E F I L S, .k6 B E F I L T, .k6 B E F L M S, .k6 B E G I L M, .k6 B E G I L S, .k6 B E G I L T,
  .k6 B E G J K L, .k6 B E I J K L, .k6 B E I L M S, .k6 B E I L Q S, .k6 B E I L R S, .k6 B E I L S T, .k6 B E I M Q R, .k6 B E I M S T,
  .k6 B E J K M S, .k6 B E J K Q T, .k6 B E L M S T, .k6 B E L Q R S, .k6 B E M Q R S, .k6 B F G I L M, .k6 B F G I L S, .k6 B F G J K L,
  .k6 B F I J K L, .k6 B F I L M S, .k6 B F I L Q S, .k6 B F I L R S, .k6 B F I L S T, .k6 B F I M S T, .k6 B F L M S T, .k6 B F L Q R S
]
private def sp43 : List (OrigSpec) := [
  .k6 B F M Q R S, .k6 B G I L M S, .k6 B G I L Q S, .k6 B G I L R S, .k6 B G I L S T, .k6 B G I M S T, .k6 B G I Q R S, .k6 B G J K Q T,
  .k6 B G L Q R S, .k6 B G M Q R S, .k6 B I J K L R, .k6 B I J K L S, .k6 B I J K M S, .k6 B I J K Q R, .k6 B I J K Q S, .k6 B I J L M S,
  .k6 B I J L Q S, .k6 B I J Q R S, .k6 B I L M R T, .k6 B I L M S T, .k6 B I L Q R S, .k6 B I L Q S T, .k6 B I M Q R S, .k6 B L M Q R S,
  .k6 D E F I L M, .k6 D E F J K L, .k6 D E F L S T, .k6 D E F M S T, .k6 D E G I L M, .k6 D E G J K Q, .k6 D E G L S T, .k6 D E G M S T
]
private def sp44 : List (OrigSpec) := [
  .k6 D E L M S T, .k6 D E L Q R S, .k6 D F G I K L, .k6 D F G I L M, .k6 D F G I M S, .k6 D F G J K L, .k6 D F G J K Q, .k6 D F I J K L,
  .k6 D F I L Q R, .k6 D F I L S T, .k6 D F K L R S, .k6 D F K L S T, .k6 D F L Q R S, .k6 D F M Q R S, .k6 D G I L M S, .k6 D G J K Q T,
  .k6 D G K L R S, .k6 D I L M S T, .k6 D I L Q R S, .k6 D I M Q R S, .k6 D J K M Q R, .k6 D J K M S T, .k6 D L M Q R S, .k6 E F G I K L,
  .k6 E F G I L M, .k6 E F G I L S, .k6 E F G I L T, .k6 E F G I M S, .k6 E F G I S T, .k6 E F G J K L, .k6 E F G L M S, .k6 E F G L Q S
]
private def sp45 : List (OrigSpec) := [
  .k6 E F G L S T, .k6 E F I J K L, .k6 E F I J K Q, .k6 E F I K Q S, .k6 E F I L M S, .k6 E F I L Q S, .k6 E F I L R S, .k6 E F I L S T,
  .k6 E F I Q R S, .k6 E F J K Q S, .k6 E F L M Q R, .k6 E F L M R S, .k6 E F L M S T, .k6 E F L Q R S, .k6 E F L Q S T, .k6 E F M Q R S,
  .k6 E G I K O Q, .k6 E G I L M Q, .k6 E G I L M S, .k6 E G I L Q S, .k6 E G I L R S, .k6 E G I L S T, .k6 E G I M Q R, .k6 E G I M S T,
  .k6 E G I Q R S, .k6 E G J K Q T, .k6 E G L M S T, .k6 E G L Q R S, .k6 E G L Q S T, .k6 E G M Q R S, .k6 E I J K Q S, .k6 E I J L M S
]
private def sp46 : List (OrigSpec) := [
  .k6 E I J L Q S, .k6 E I J L R S, .k6 E I L M Q R, .k6 E I L M R S, .k6 E I L M S T, .k6 E I L Q R S, .k6 E I L Q R T, .k6 E I L Q S T,
  .k6 E I M Q R S, .k6 E J L Q R S, .k6 E J M Q R S, .k6 E L M Q R S, .k6 F G I K Q S, .k6 F G I L M S, .k6 F G I L Q S, .k6 F G I L R S,
  .k6 F G I L S T, .k6 F G I M S T, .k6 F G L M S T, .k6 F G L Q R S, .k6 F G M Q R S, .k6 F I J K M S, .k6 F I J K Q S, .k6 F I J L M S,
  .k6 F I J L R S, .k6 F I J Q R S, .k6 F I L M Q R, .k6 F I L M S T, .k6 F I L Q R S, .k6 F I L Q R T, .k6 F I L Q S T, .k6 F I M Q R S
]
private def sp47 : List (OrigSpec) := [
  .k6 F J K L R S, .k6 F J K M Q R, .k6 F J K M S T, .k6 F J K Q R S, .k6 F J M Q R S, .k6 F L M Q R S, .k6 G I L M Q R, .k6 G I L M S T,
  .k6 G I L Q R S, .k6 G I L Q R T, .k6 G I L Q S T, .k6 G I M Q R S, .k6 G J K L S T, .k6 G J K M Q R, .k6 G J K M R S, .k6 G J M Q R S,
  .k6 G L M Q R S, .k6 I J K L R S, .k6 I J K L S T, .k6 I J K M Q R, .k6 I J K M R S, .k6 I J K M R T, .k6 I J K M S T, .k6 I J K Q R S,
  .k6 I J K Q R T, .k6 I J K Q S T, .k6 I J L M S T, .k6 I J L Q R S, .k6 I J L Q S T, .k6 I J M Q R S, .k6 I J O Q R S, .k6 I L M Q R S
]
private def sp48 : List (OrigSpec) := [
  .j35 A F B B D E, .j44 A G B E D F, .j44 A G B F D E, .j44 A G D E E F, .j44 A G D F D E, .j44 A G E F B D, .j35 A G B B D E, .j35 A G B D E F,
  .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G, .j44 A I B F D E, .j44 A I D E F G, .j44 A I E F B D,
  .j44 A I E F B G, .j44 A I E F D G, .j35 A I B D E F, .j35 A I B D E G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I F B D E, .j35 A I F B D G,
  .j35 A I F D E G, .j35 A I G B D E, .j35 A I G D E F, .j44 A J B D F G, .j44 A J B E D F, .j44 A J B E D G, .j44 A J B F D E, .j44 A J B F D G
]
private def sp49 : List (OrigSpec) := [
  .j44 A J B G D E, .j44 A J B I D E, .j44 A J B I D F, .j44 A J B I D G, .j44 A J B I F G, .j44 A J D E F G, .j44 A J D I F G, .j44 A J E F B D,
  .j44 A J E F B G, .j44 A J E F D G, .j44 A J E G B D, .j44 A J E I B D, .j44 A J E I B F, .j44 A J E I B G, .j44 A J E I D F, .j44 A J E I D G,
  .j44 A J E I F G, .j44 A J F I B D, .j44 A J F I B G, .j44 A J F I D E, .j44 A J F I D G, .j44 A J G I B D, .j44 A J G I D E, .j44 A J G I E F,
  .j35 A J E B D F, .j35 A J E B D G, .j35 A J F B D E, .j35 A J F D E G, .j35 A J G B D E, .j35 A J I B D E, .j35 A J I B D F, .j35 A J I B D G
]
private def sp50 : List (OrigSpec) := [
  .j35 A J I D E F, .j35 A J I E F G, .j44 A L B D D I, .j44 A L B D J K, .j44 A L B F G K, .j44 A L B G J K, .j44 A L D E J K, .j35 A L B B D E,
  .j35 A L B D E F, .j35 A L B D E I, .j35 A L B D F I, .j35 A L B D G K, .j35 A L B E G K, .j35 A L B F G I, .j35 A L B I J K, .j35 A L D F G I,
  .j35 A L E B D F, .j35 A L E B D I, .j35 A L E D F I, .j35 A L F B D E, .j35 A L I B D E, .j35 A L I B D J, .j35 A L I B F G, .j35 A L I E F J,
  .j35 A L I E J K, .j44 A M B E D I, .j44 A M B E D J, .j44 A M B E G I, .j44 A M B L D E, .j44 A M B L D J, .j44 A M B L J K, .j44 A M D E J K
]
private def sp51 : List (OrigSpec) := [
  .j44 A M E L D J, .j44 A M E L J K, .j44 A M I L D J, .j44 A M I L F J, .j35 A M B B E L, .j35 A M B D E F, .j35 A M B D E G, .j35 A M B D E I,
  .j35 A M B D E L, .j35 A M B E F L, .j35 A M B E I L, .j35 A M B F G I, .j35 A M B F G K, .j35 A M B F I L, .j35 A M B G I L, .j35 A M E B D E,
  .j35 A M E B D F, .j35 A M E B D G, .j35 A M E B D I, .j35 A M E B D J, .j35 A M E B F G, .j35 A M E B F L, .j35 A M E B I L, .j35 A M E D F I,
  .j35 A M E D F L, .j35 A M E D G I, .j35 A M E D G L, .j35 A M E D J L, .j35 A M E E F L, .j35 A M E F G I, .j35 A M E F G L, .j35 A M E F I L
]
private def sp52 : List (OrigSpec) := [
  .j35 A M E G I L, .j35 A M F B D E, .j35 A M F B D I, .j35 A M F B E G, .j35 A M F B I L, .j35 A M F D E I, .j35 A M F D G L, .j35 A M F E I L,
  .j35 A M F G I L, .j35 A M G B D E, .j35 A M G B E I, .j35 A M G B F L, .j35 A M G E I L, .j35 A M I B D E, .j35 A M I B E L, .j35 A M I B F L,
  .j35 A M I B I L, .j35 A M I D E G, .j35 A M I D E L, .j35 A M I D F J, .j35 A M I E F L, .j35 A M I E G L, .j35 A M I F G L, .j35 A M I F J K,
  .j35 A M I G J K, .j35 A M L B D E, .j35 A M L B D F, .j35 A M L B D G, .j35 A M L B D J, .j35 A M L B E F, .j35 A M L B E G, .j35 A M L B E I
]
private def sp53 : List (OrigSpec) := [
  .j35 A M L B F I, .j35 A M L B G I, .j35 A M L D E F, .j35 A M L D E G, .j35 A M L D E J, .j35 A M L D F G, .j35 A M L D F I, .j35 A M L D G I,
  .j35 A M L D I K, .j35 A M L D J K, .j35 A M L E F I, .j35 A M L E G I, .j35 A M L E J K, .j35 A M L F J K, .j35 A M L G J K, .j35 A M L I J K,
  .j44 A O B D D I, .j44 A O B D D J, .j44 B G D F D E, .j44 B G E F D E, .j35 B G D D E F, .j44 B I D F E G, .j44 B I E F D G, .j35 B I E D E G,
  .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F, .j44 B J D F D E, .j44 B J D I F G, .j44 B J E F D G, .j44 B J E G D F, .j44 B J E I D F
]
private def sp54 : List (OrigSpec) := [
  .j44 B J E I D G, .j44 B J E I F G, .j44 B J F G D E, .j44 B J F I D E, .j44 B J F I D G, .j44 B J G I D E, .j44 B J G I D F, .j35 B J E D F G,
  .j35 B J F D E G, .j35 B J I D E F, .j35 B J I D E G, .j35 B J I D F G, .j44 B K E F D J, .j44 B K E G D J, .j44 B K E I D J, .j44 B K F G D J,
  .j44 B K F I D J, .j44 B K G I D J, .j44 B L D F J K, .j44 B L E F J K, .j35 B L E D F G, .j35 B L E D F I, .j35 B L E D F K, .j35 B L E D G I,
  .j35 B L E D G J, .j35 B L E D G K, .j35 B L E D J K, .j35 B L E F G K, .j35 B L E G J K, .j35 B L E I J K, .j35 B L F D E I, .j35 B L F D E K
]
private def sp55 : List (OrigSpec) := [
  .j35 B L F D G I, .j35 B L F D G K, .j35 B L F D J K, .j35 B L F I J K, .j35 B L G D E K, .j35 B L G D F J, .j35 B L G D J K, .j35 B L I D E F,
  .j35 B L I D E G, .j35 B L I D E J, .j35 B L I D E K, .j35 B L I D F G, .j35 B L I D F J, .j35 B L I D F K, .j35 B L I D G J, .j35 B L I D G K,
  .j35 B L I D J K, .j35 B L I E F K, .j35 B L I E J K, .j35 B L I F J K, .j35 B L I I J K, .j44 B M D F F G, .j44 B M E F D E, .j44 B M E F J K,
  .j44 B M E L D F, .j44 B M E L D G, .j44 B M E L G K, .j44 B M E L J K, .j44 B M G I D J, .j44 B M I L D E, .j44 B M I L D J, .j35 B M D D E G
]
private def sp56 : List (OrigSpec) := [
  .j35 B M D G I L, .j35 B M E D F G, .j35 B M E D F I, .j35 B M E D F L, .j35 B M E D G I, .j35 B M E D G L, .j35 B M E D I L, .j35 B M E D J K,
  .j35 B M E D J L, .j35 B M E E I L, .j35 B M E F G I, .j35 B M E F G L, .j35 B M E F I L, .j35 B M E G I L, .j35 B M E I J K, .j35 B M F D E G,
  .j35 B M F D E I, .j35 B M F D E L, .j35 B M F D G I, .j35 B M F D I L, .j35 B M F D J K, .j35 B M F E I L, .j35 B M F G I L, .j35 B M F I J K,
  .j35 B M G D E F, .j35 B M G D E I, .j35 B M G D E L, .j35 B M G D F I, .j35 B M G D I L, .j35 B M G E F L, .j35 B M G F I L, .j35 B M G G I L
]
private def sp57 : List (OrigSpec) := [
  .j35 B M I D E F, .j35 B M I D E G, .j35 B M I D E J, .j35 B M I D E L, .j35 B M I D F G, .j35 B M I D F J, .j35 B M I D F L, .j35 B M I D G L,
  .j35 B M I D J K, .j35 B M I D J L, .j35 B M I E F L, .j35 B M I E G L, .j35 B M I E J L, .j35 B M I F G L, .j35 B M I F J K, .j35 B M I F J L,
  .j35 B M I G I L, .j35 B M I G J K, .j35 B M I I J K, .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E J, .j35 B M L D E K,
  .j35 B M L D E L, .j35 B M L D F G, .j35 B M L D F I, .j35 B M L D F J, .j35 B M L D F K, .j35 B M L D G I, .j35 B M L D G J, .j35 B M L D G K
]
private def sp58 : List (OrigSpec) := [
  .j35 B M L D I K, .j35 B M L D J K, .j35 B M L E F I, .j35 B M L E G I, .j35 B M L E I K, .j35 B M L E I L, .j35 B M L E J K, .j35 B M L F G I,
  .j35 B M L F I K, .j35 B M L F I L, .j35 B M L F J K, .j35 B M L G I K, .j35 B M L G I L, .j35 B M L G J K, .j35 B M L I J K, .j44 B O F G D E,
  .j44 B O F G D F, .j44 B O I L D E, .j44 B O I L D F, .j44 B O I L D G, .j44 B O I L F G, .j44 B O I M D E, .j44 B O I M D F, .j44 B O I M D J,
  .j44 B O I M G I, .j44 B O J K D E, .j44 B Q E L J K, .j44 B Q F L D K, .j44 B Q F L J K, .j44 B Q I L D K, .j44 B Q I L G K, .j44 B Q L M D E
]
private def sp59 : List (OrigSpec) := [
  .j44 B Q L M D K, .j44 B Q L M D O, .j44 B Q L M E K, .j44 B Q L M F K, .j44 B Q L M F O, .j44 B Q L M G K, .j44 B Q L M J K, .j35 B Q E D F O,
  .j35 B Q F D E O, .j35 B Q L D E O, .j35 B Q L D F O, .j35 B Q L D G O, .j35 B Q L D I K, .j35 B Q L D J K, .j35 B Q L E J K, .j35 B Q L F J K,
  .j35 B Q L G K O, .j35 B Q L I J K, .j35 B Q M D E L, .j35 B Q M D E O, .j35 B Q M D F J, .j35 B Q M D F K, .j35 B Q M D F L, .j35 B Q M D G L,
  .j35 B Q M D I K, .j35 B Q M D I L, .j35 B Q M D J L, .j35 B Q M E F K, .j35 B Q M E F L, .j35 B Q M E I L, .j35 B Q M F I L, .j35 B Q M G I L
]
private def sp60 : List (OrigSpec) := [
  .j35 B Q M G J K, .j35 B Q M I J K, .j44 B S L M D E, .j44 D J E F F G, .j44 D J E I F G, .j44 D J F I E G, .j44 D J G I E F, .j44 D K E F F J,
  .j44 D K E F G J, .j44 D K E G F J, .j44 D K E I F J, .j44 D K E I G J, .j44 D K F I G J, .j44 D K G I F J, .j44 D L E F E I, .j44 D L E F F I,
  .j44 D L E F G I, .j44 D L E F G J, .j44 D L E F G K, .j44 D L E F J K, .j44 D L E G F K, .j44 D L E G J K, .j44 D L F G J K, .j44 D L F J J K,
  .j44 D L G I J K, .j35 D L E F G I, .j35 D L E F G J, .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G J K, .j35 D L E I J K
]
private def sp61 : List (OrigSpec) := [
  .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G I J K, .j35 D L I F G J, .j35 D L I F G K, .j35 D L I G J K, .j44 D M E F E L,
  .j44 D M E F F J, .j44 D M E F G I, .j44 D M E F I L, .j44 D M E F J K, .j44 D M E G J K, .j44 D M E I F K, .j44 D M E I J K, .j44 D M E L F I,
  .j44 D M E L F J, .j44 D M E L J K, .j44 D M F G J K, .j44 D M F I J K, .j44 D M F L J K, .j44 D M G I J K, .j44 D M G L J K, .j44 D M I L F G,
  .j44 D M I L J K, .j35 D M E F G I, .j35 D M E F I K, .j35 D M E F I L, .j35 D M E F J K, .j35 D M E F J L, .j35 D M E G I L, .j35 D M E G J K
]
private def sp62 : List (OrigSpec) := [
  .j35 D M E I J K, .j35 D M F I J K, .j35 D M G F I L, .j35 D M I F G L, .j35 D M I F J K, .j35 D M I G J K, .j35 D M L F G J, .j35 D M L F I K,
  .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O E L F I, .j44 D O F G G I, .j44 D O G L E G, .j44 D O I L G K, .j44 D O J K F J,
  .j44 D Q E F G O, .j44 D Q E L F I, .j44 D Q E L F K, .j44 D Q E L F O, .j44 D Q E L G K, .j44 D Q E L G O, .j44 D Q E L J K, .j44 D Q E L J O,
  .j44 D Q E M F I, .j44 D Q E M F J, .j44 D Q E M F K, .j44 D Q E M F L, .j44 D Q E M F O, .j44 D Q E M G K, .j44 D Q E M G O, .j44 D Q E M J K
]
private def sp63 : List (OrigSpec) := [
  .j44 D Q E M J O, .j44 D Q F I G K, .j44 D Q F I G O, .j44 D Q F L G K, .j44 D Q F L G O, .j44 D Q F L J K, .j44 D Q F L J O, .j44 D Q F L K O,
  .j44 D Q F M E L, .j44 D Q F M G K, .j44 D Q F M G O, .j44 D Q F M J K, .j44 D Q G I F O, .j44 D Q G I J O, .j44 D Q G K F O, .j44 D Q G L F O,
  .j44 D Q G L J K, .j44 D Q G L J O, .j44 D Q G M F L, .j44 D Q G M F O, .j44 D Q G M J K, .j44 D Q I K F O, .j44 D Q I K G O, .j44 D Q I L F O,
  .j44 D Q I L G K, .j44 D Q I L G O, .j44 D Q I L J O, .j44 D Q I L K O, .j44 D Q I M F K, .j44 D Q I M F O, .j44 D Q I M G K, .j44 D Q I M G O
]
private def sp64 : List (OrigSpec) := [
  .j44 D Q J K F O, .j44 D Q J K G O, .j44 D Q J L F O, .j44 D Q J M F O, .j44 D Q L M F O, .j44 D Q L M G O, .j44 D Q L M J O, .j35 D Q E F G O,
  .j35 D Q E F I O, .j35 D Q E G I K, .j35 D Q E I J O, .j35 D Q L F G I, .j35 D Q L F G O, .j35 D Q L G I K, .j35 D Q L G J O, .j35 D Q L I J K,
  .j35 D Q M F G I, .j35 D Q M F J K, .j35 D Q M F J O, .j35 D Q M G J K, .j35 D Q M I J K, .j44 D R E L F O, .j44 D R E M F O, .j44 D R F G J O,
  .j44 D R F I G O, .j44 D R F I J O, .j44 D R F K G O, .j44 D R F L G O, .j44 D R G I F O, .j44 D R G I J O, .j44 D R G K F O, .j44 D R G L F O
]
private def sp65 : List (OrigSpec) := [
  .j44 D R I K F O, .j44 D R I K G O, .j44 D R I L F O, .j44 D R I L G O, .j44 D R I L J O, .j44 D R J K F O, .j44 D R J K G O, .j44 D R J L F O,
  .j44 D R J L G O, .j44 D R L Q F O, .j35 D S E I L R, .j35 D S E J K Q, .j35 D S E L Q R, .j44 D T I M M S, .j44 E K G I F J, .j44 E L F G G I,
  .j44 E L F G J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F J K, .j35 E L G I J K, .j35 E L I F G I, .j35 E L I F G J,
  .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j35 E L I I J K, .j35 E L J F G K, .j44 E M F G I L, .j44 E M F G J K, .j44 E M F I J K
]
private def sp66 : List (OrigSpec) := [
  .j44 E M F L G K, .j44 E M F L I K, .j44 E M F L J K, .j44 E M G I J K, .j44 E M G L F I, .j44 E M G L J K, .j44 E M I L F G, .j44 E M I L G K,
  .j44 E M I L J K, .j44 E M K L J K, .j35 E M F G I L, .j35 E M F G J K, .j35 E M F I J K, .j35 E M G F I L, .j35 E M G F J K, .j35 E M G I J K,
  .j35 E M I F G L, .j35 E M I F J K, .j35 E M I F J L, .j35 E M I G J K, .j35 E M L F G I, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F I L,
  .j35 E M L F J K, .j35 E M L G I K, .j35 E M L G I L, .j35 E M L G J K, .j35 E M L I J K, .j44 E O F G G I, .j44 E O I L F G, .j44 E O I L G I
]
private def sp67 : List (OrigSpec) := [
  .j44 E O I M F G, .j44 E O I M G I, .j44 E O J K F G, .j44 E Q F L G I, .j44 E Q F L G K, .j44 E Q F L G O, .j44 E Q F L J K, .j44 E Q F M G K,
  .j44 E Q F M G L, .j44 E Q F M G O, .j44 E Q F M I L, .j44 E Q F M J K, .j44 E Q F M J O, .j44 E Q F M K O, .j44 E Q G I F K, .j44 E Q G I F O,
  .j44 E Q G K J O, .j44 E Q G L F K, .j44 E Q G L F O, .j44 E Q G L J K, .j44 E Q G L J O, .j44 E Q G L K O, .j44 E Q G M F K, .j44 E Q G M F O,
  .j44 E Q G M I L, .j44 E Q G M J K, .j44 E Q G M J O, .j44 E Q I J F O, .j44 E Q I K F G, .j44 E Q I K F O, .j44 E Q I K G O, .j44 E Q I L F G
]
private def sp68 : List (OrigSpec) := [
  .j44 E Q I L F O, .j44 E Q I L G I, .j44 E Q I L G K, .j44 E Q I L G O, .j44 E Q I L J K, .j44 E Q I L J O, .j44 E Q I M F G, .j44 E Q I M F K,
  .j44 E Q I M F L, .j44 E Q I M F O, .j44 E Q I M G K, .j44 E Q I M G L, .j44 E Q I M G O, .j44 E Q I M J K, .j44 E Q I M J O, .j44 E Q I M K O,
  .j44 E Q J K F O, .j44 E Q J K G O, .j44 E Q J L F K, .j44 E Q J L G K, .j44 E Q J L G O, .j44 E Q J M F G, .j44 E Q J M F O, .j44 E Q J M G K,
  .j44 E Q J M G O, .j44 E Q L M F G, .j44 E Q L M F K, .j44 E Q L M F O, .j44 E Q L M G K, .j44 E Q L M G O, .j44 E Q L M I L, .j44 E Q L M J K
]
private def sp69 : List (OrigSpec) := [
  .j35 E Q F G I O, .j35 E Q G F I O, .j35 E Q L F G O, .j35 E Q L F I K, .j35 E Q L F J K, .j35 E Q L G I K, .j35 E Q L G I L, .j35 E Q L G I O,
  .j35 E Q L I J K, .j35 E Q L I K O, .j35 E Q M F G I, .j35 E Q M F G K, .j35 E Q M F G L, .j35 E Q M F G O, .j35 E Q M F I K, .j35 E Q M F I L,
  .j35 E Q M F J K, .j35 E Q M F J O, .j35 E Q M F K O, .j35 E Q M F L O, .j35 E Q M G I K, .j35 E Q M G I L, .j35 E Q M G I O, .j35 E Q M G J K,
  .j35 E Q M G J O, .j35 E Q M G K O, .j35 E Q M G L O, .j35 E Q M I J K, .j35 E Q M I K O, .j44 E R F L G O, .j44 E R I L F O, .j44 E R I L G O
]
private def sp70 : List (OrigSpec) := [
  .j44 E R I L J O, .j44 E R J L F O, .j44 E R L M J O, .j44 E R L M M Q, .j44 E R L Q F O, .j44 E R L Q G O, .j44 E R L Q J O, .j44 E R L Q K O,
  .j35 E R L F G O, .j35 E R L F J K, .j35 E R M F G O, .j35 E R Q F G O, .j44 E S I M L R, .j44 E S J M L R, .j44 E S L Q I L, .j35 E S F G L Q,
  .j35 E S F I L M, .j35 E S F I L Q, .j35 E S F I L R, .j35 E S F L Q R, .j35 E S F M Q R, .j35 E S G F L Q, .j35 E S G I L M, .j35 E S G I L Q,
  .j35 E S G I L R, .j35 E S G J K Q, .j35 E S G L Q R, .j35 E S G M Q R, .j35 E S I F L M, .j35 E S I F L Q, .j35 E S I F L R, .j35 E S I G L M
]
private def sp71 : List (OrigSpec) := [
  .j35 E S I G L Q, .j35 E S I G L R, .j35 E S I J K Q, .j35 E S I J L M, .j35 E S I J L R, .j35 E S I J Q R, .j35 E S I K Q R, .j35 E S I L Q R,
  .j35 E S I M Q R, .j35 E S L F G R, .j35 E S L F I L, .j35 E S L F I Q, .j35 E S L F I R, .j35 E S L F K R, .j35 E S L F L R, .j35 E S L G I L,
  .j35 E S L G I Q, .j35 E S L G I R, .j35 E S L I K R, .j35 E S L M Q R, .j35 E S M F I L, .j35 E S M F I Q, .j35 E S M F I R, .j35 E S M F J O,
  .j35 E S M F K Q, .j35 E S M F K R, .j35 E S M F L M, .j35 E S M F L Q, .j35 E S M F L R, .j35 E S M G I L, .j35 E S M G I R, .j35 E S M G J Q
]
private def sp72 : List (OrigSpec) := [
  .j35 E S M G K Q, .j35 E S M G K R, .j35 E S M G L Q, .j35 E S M G L R, .j35 E S M I K R, .j35 E S M I L Q, .j35 E S M I L R, .j35 E S M J K Q,
  .j35 E S M L Q R, .j35 E S M M Q R, .j35 E S Q G I L, .j44 E T G L L R, .j35 E T I L M S, .j35 E T I M Q R, .j35 E T L I L S, .j35 E T L J K Q,
  .j35 E T L K Q S, .j35 E T S M Q R, .j44 F L G I J K, .j35 F L G I J K, .j35 F L I G J K, .j35 F L I I J K, .j44 F M G I I L, .j44 F M G I J K,
  .j44 F M G L J K, .j44 F M I L G K, .j44 F M I L J K, .j44 F M K L J K, .j35 F M G I J K, .j35 F M I G I L, .j35 F M I G J K, .j35 F M J G J K
]
private def sp73 : List (OrigSpec) := [
  .j35 F M L G I K, .j35 F M L G I L, .j35 F M L G J K, .j35 F M L I J K, .j44 F O I L G I, .j44 F O I L G K, .j44 F O J K G J, .j44 F Q G I J O,
  .j44 F Q G J J O, .j44 F Q G K J O, .j44 F Q G L I K, .j44 F Q G L I O, .j44 F Q G L J K, .j44 F Q G L J O, .j44 F Q G L K O, .j44 F Q G M I L,
  .j44 F Q G M J K, .j44 F Q G M J O, .j44 F Q G M K O, .j44 F Q I K G O, .j44 F Q I L G K, .j44 F Q I L G O, .j44 F Q I L J K, .j44 F Q I L J O,
  .j44 F Q I L K O, .j44 F Q I M G K, .j44 F Q I M G O, .j44 F Q I M J K, .j44 F Q I M J O, .j44 F Q I M K O, .j44 F Q J K G O, .j44 F Q J L G K
]
private def sp74 : List (OrigSpec) := [
  .j44 F Q J L G O, .j44 F Q J M G K, .j44 F Q J M G O, .j44 F Q L M G O, .j44 F Q L M I L, .j44 F Q L M J K, .j44 F Q L M J O, .j35 F Q I G J O,
  .j35 F Q L G I K, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J O, .j35 F Q L I J K, .j35 F Q L I J O, .j35 F Q L I K O, .j35 F Q M G I K,
  .j35 F Q M G I L, .j35 F Q M G J K, .j35 F Q M G J O, .j35 F Q M I J K, .j35 F Q M I J O, .j35 F Q M I L M, .j44 F R G I J O, .j44 F R G K J O,
  .j44 F R G L J O, .j44 F R I K G O, .j44 F R I K J O, .j44 F R I L G O, .j44 F R I L J O, .j44 F R I Q J O, .j44 F R I Q K O, .j44 F R J K G O
]
private def sp75 : List (OrigSpec) := [
  .j44 F R J Q G O, .j44 F R K Q G O, .j44 F R K Q I O, .j44 F R L M G O, .j44 F R L M J O, .j44 F R L Q G O, .j44 F R L Q J O, .j44 F R L Q K O,
  .j35 F R M I J O, .j44 F S I M K Q, .j44 F S I M L Q, .j44 F S L M K Q, .j35 F S G I L M, .j35 F S G I L Q, .j35 F S G I L R, .j35 F S G L Q R,
  .j35 F S G M Q R, .j35 F S I G L M, .j35 F S I G L Q, .j35 F S I J K Q, .j35 F S I J L M, .j35 F S I L Q R, .j35 F S I M Q R, .j35 F S L G I M,
  .j35 F S L G I R, .j35 F S L I L M, .j35 F S L M Q R, .j35 F S M G I L, .j35 F S M I L M, .j35 F S M I L Q, .j35 F S M I L R, .j35 F S M L Q R
]
private def sp76 : List (OrigSpec) := [
  .j35 F T I L M S, .j35 F T I L Q S, .j35 F T L G K Q, .j35 F T L J K Q, .j35 F T L K Q S, .j35 F T M L Q S, .j35 F T S L Q R, .j35 F T S M Q R,
  .j44 G M I L J K, .j44 G M K L J K, .j44 G Q I K J O, .j44 G Q I K K O, .j44 G Q I L J K, .j44 G Q I L J O, .j44 G Q I L K O, .j44 G Q I L M O,
  .j44 G Q I M J K, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q I M M O, .j44 G Q J K K O, .j44 G Q J K M O, .j44 G Q J M M O, .j44 G Q L M I L,
  .j44 G Q L M J K, .j44 G Q L M J O, .j44 G Q L M K O, .j35 G Q L I K O, .j35 G Q M J K L, .j44 G R I K J O, .j44 G R I L J O, .j44 G R I L K O
]
private def sp77 : List (OrigSpec) := [
  .j44 G R I M L Q, .j44 G R K Q J O, .j44 G R L M J O, .j44 G R L M J Q, .j44 G R L Q J O, .j44 G R L Q K O, .j44 G S I M K Q, .j44 G S I M L Q,
  .j44 G S I Q J K, .j44 G S J K Q R, .j44 G S J M Q R, .j44 G S K M Q R, .j44 G S K Q Q R, .j44 G S L M K Q, .j44 G S L M K R, .j44 G S L M Q R,
  .j44 G S L Q J K, .j35 G S I J L M, .j35 G S I J Q R, .j35 G S I L Q R, .j35 G S I M Q R, .j35 G S L I K Q, .j35 G S L I L M, .j35 G S L K Q R,
  .j35 G S L M Q R, .j35 G S M I L M, .j35 G S M I L Q, .j35 G S M I L R, .j35 G S M L Q R, .j44 G T R S K Q, .j35 G T I L M S, .j35 G T L J K Q
]
private def sp78 : List (OrigSpec) := [
  .j35 G T L K Q S, .j35 G T S L Q R, .j35 G T S M Q R, .j44 I M K L J K, .j44 I Q L M J K, .j44 I Q L M J O, .j44 I Q L O J K, .j35 I Q L J K L,
  .j35 I Q M J K L, .j44 I R K Q J O, .j44 I R L M J K, .j44 I R L M J O, .j44 I R L M M Q, .j44 I R L Q J K, .j44 I R L Q J O, .j44 I R L Q K L,
  .j35 I R L J K L, .j35 I R M J K L, .j44 I S L M K Q, .j44 I S L M K R, .j44 I S L Q K R, .j35 I S L J K M, .j35 I S L J K Q, .j35 I S L J K R,
  .j35 I S L J Q R, .j35 I S L K Q R, .j35 I S L M Q R, .j35 I S M J K L, .j35 I S M J K Q, .j35 I S M J L M, .j35 I S M J L Q, .j35 I S M J L R
]
private def sp79 : List (OrigSpec) := [
  .j35 I S M J Q R, .j35 I S M K Q R, .j35 I S M L Q R, .j44 I T L S J O, .j44 I T L S K O, .j44 I T M S J O, .j44 I T Q R K O, .j44 I T Q S K O,
  .j44 I T R S J O, .j44 I T R S K O, .j44 I T R S K Q, .j44 I T R S K R, .j35 I T L J K Q, .j35 I T L J K S, .j35 I T L J M S, .j35 I T L K Q S,
  .j35 I T M L Q S, .j35 I T S L Q R, .j35 I T S L Q S, .j35 I T S M Q R, .j44 J R L Q K L, .j44 J S K Q Q R, .j44 J S L Q Q R, .j44 K R L Q O Q,
  .j44 K S L M Q R, .j44 K S L Q Q R, .j35 K S L O Q R, .j35 K S Q O Q R, .j44 K T L M Q R, .j44 K T L Q Q R, .j44 K T L Q Q S, .j44 K T M S Q R
]
private def sp80 : List (OrigSpec) := [
  .j35 L S M M Q R, .j35 L S M O Q R, .j35 L S Q M Q R, .j35 L T S M Q R, .j44 M S O Q Q R, .j44 M T R S Q R, .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.leaf sp6)) (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))))) (.node (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14)))) (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.node (.leaf sp18) (.leaf sp19)))))) (.node (.node (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.node (.leaf sp23) (.leaf sp24)))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))))) (.node (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34)))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39))))))) (.node (.node (.node (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44)))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.node (.leaf sp48) (.leaf sp49))))) (.node (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.node (.leaf sp53) (.leaf sp54)))) (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.node (.leaf sp58) (.leaf sp59)))))) (.node (.node (.node (.node (.leaf sp60) (.leaf sp61)) (.node (.leaf sp62) (.node (.leaf sp63) (.leaf sp64)))) (.node (.node (.leaf sp65) (.leaf sp66)) (.node (.leaf sp67) (.node (.leaf sp68) (.leaf sp69))))) (.node (.node (.node (.leaf sp70) (.leaf sp71)) (.node (.leaf sp72) (.node (.leaf sp73) (.leaf sp74)))) (.node (.node (.leaf sp75) (.node (.leaf sp76) (.leaf sp77))) (.node (.leaf sp78) (.node (.leaf sp79) (.leaf sp80)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P I L Q,N J K Q,N B I J,N A I J,N I L M,P L Q R],[k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k G M B,k G R F,k G S O,k G T J,k D M I,k E T D,k F B J,k J Q J,k K G J,k L D L,k L L J,k D M J,k M B E,k E G G,k E L O,k E Q M,k B T E,k D D E,k L M F,k I F Q,k I R K,k K A T,k L F R,k D O A,k E E M,k I R M,k K G G,k E I G]), ([P F G J,P B D F,N B I J,N F G M,N F G O],[k A A L,k A A R,k I R M,k B O Q,k D G R,k E I G,k D B B]),
  ([N E I L,P E F G,P L S T,N I L M,N F G M,N J K Q,N B L M,N A I J],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k K I R,k D M I,k E T D,k D D I,k J G R,k K G J,k D M J,k D D G,k E D I,k E G G,k E O J,k B T E,k A I A,k I F Q,k I R F,k J G A,k J G M,k K A T,k D O A,k M B J,k E Q M,k L L J,k G J E,k K F G,k L S K,k E Q G]), ([P D E J,P G I L,N B L M,N J K Q,P E I L,N D G J,N D I J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A R,k A Q I,k A R B,k G A M,k I R F,k D D I,k F T B,k G A D,k E O J,k D D G,k L S K,k J G M,k E M E]),
  ([P B G I,P K Q R,P G I L,P B D F,N F G J,P L S T,N B L M],[k A A A,k A A G,k A A L,k A A M,k A A O,k A A R,k G J E,k D M I,k F D K,k D D I,k L S K,k D M J,k F B T,k D D G,k D I R,k D E D,k J G M,k E Q F,k L L L,k G B O,k E I A]), ([P K Q R,P B D F,P L S T,N E L M,N G L M,P E F G,P G I L,N F G J,N B L M],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k M B M,k E Q M,k D M I,k F D K,k I R G,k D A O,k D M J,k E I Q,k D A M,k D I R,k K I J,k L D J,k K I F,k F R R,k G M T,k E F A,k L Q I,k L E K]),
  ([P B D F,P G I L,P Q S T,N G L M,N F G M,P L S T,N E L M,P E F G,P K Q S,N F G J,N B L M],[k A A A,k A A B,k A A D,k A A R,k M B O,k I A K,k B T G,k E K D,k E S E,k D A K,k J Q B,k L D J,k G B T,k G D D,k E Q S,k L Q T]), ([N K Q R,N B D F,P K Q S,P Q S T,N D L M,N E L M,N D E K],[k A A A,k A A K,k A A R,k E G O,k I A K,k L B T,k E K D,k E S E,k J Q A,k J R J,k F F J,k D M R]),
  ([N D E G,N I K Q,N E L M,N E G J],[k A A A,k A A D,k A A G,k A A M,k A A O,k A A R,k E F M,k E F K,k D M I,k F D K,k D D I,k D M J,k D D G,k D I R,k K I K,k L L L]), ([P D E G,P K Q R,N B D F,N D E K,P E G L,P L S T],[k A A G,k A A K,k A A M,k A A O,k A Q L,k G K R,k F E L,k D M I,k E T D,k L Q I,k D O A,k D M J,k J T R,k B T E]),
  ([N F G J,P E F G,N E L M,P K Q S,P Q S T,N D L M,N G L M,N F G M,P L S T,N B L M,P E I L,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A R,k I A K,k E Q M,k D G R,k J R L,k J R K,k K I M,k L L J,k M B L,k M B Q,k E G G,k E G K,k K G F,k B K Q,k J F I,k M B R,k M B T,k E F K,k M B S,k G Q F,k L S K]), ([P E F G,N F G M,N A L M,P L S T,N F L M,N E L M,P K Q S,P Q S T,N D L M,N G L M,N B L M,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k I A K,k D M M,k D M I,k E T D,k F B J,k D D I,k I O S,k J G R,k J R L,k K I O,k D G S,k M B G,k M B E,k D D G,k M B K,k B T E,k D D E,k M D A,k B O L,k B O M,k G M Q,k L G B,k L M G,k F A A,k M B J,k D T Q,k E I G,k I E G,k I E T,k J L E,k I O J,k F Q A,k F E R,k L S K,k D O A,k K A F]),
  ([N F G M,N I L Q,P L S T,N F L M,N A L M,N E L M,P K Q S,P Q S T,N D L M,N G L M,N B L M,N I L M],[k A A D,k A A G,k A A M,k A A S,k M D B,k D M I,k E K Q,k E L D,k M B E,k B M S,k L L S,k L M D,k G R T,k L S L]), ([P B D G,N E F G,N A I J,N D E G,N I L Q,N I L M,P I L S,P L S T,P D G J,N F I J,N E I J],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k I R E,k D M I,k F B J,k G I O,k D M J,k E R K,k L D L,k D D E,k G K I,k E L O,k L F F,k J G R,k E E M,k I R K]),
  ([N E I L,N B D G,N A I J,N D E G,N I L Q,N I L M],[k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D M I,k F B J,k K G J,k D M J,k E G G,k D D E,k I F Q,k K L D,k D O F,k A Q T,k A Q S]), ([P E I L,P I L S,P L S T,N I L M,N F L M,P B D F,N E I J,N D I J,P I L T],[k A A A,k A A L,k A A R,k B K F,k F Q A,k G G Q,k L E D,k B K E,k A F I,k D Q D,k I Q S,k D T J,k F I G,k E I Q,k K G B,k L D L,k A J R,k G O I,k E B K])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P I K Q,P B D F,N I L Q,N I L M,P L S T,N E I J,P F G M,N F L M,N A I J,N D I J,N B I J,P F G I,P K Q R,P K Q S,P Q S T],[k A A A,k A A G,k A A K,k A A L,k A A R,k L T S,k L S K,k L E D,k G R T,k M D G,k L L J,k K G G,k E J K,k E M K,k I R L,k M D E,k M D F]), ([N E I L,N I K Q,N I L M,N A L M,N B L M,N D E G,P D G J,N F I J,N K M S,N I L Q,P F G M,P E G K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k K G G,k K G I,k K F M,k B K A,k D M I,k F B J,k D D I,k I O S,k K G J,k L O M,k E O I,k D D G,k M D F,k B J G,k D D D,k D E B,k I R E,k K K R,k J G J,k D R M,k E L G,k L F D,k E E M,k F K J,k I F T,k L D L,k E L O]),
  ([P B D G,N D F G,N I L M,N G J K,P K S T,N B L M,P E I L,N I K Q,N F I J,N E I J],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k E J K,k E M K,k E T S,k D M I,k F B J,k D D I,k J G R,k I Q T,k I R E,k D E D,k D M J,k D D G,k I R L,k D D E,k J G E,k J G J,k E G B,k K K R,k E L G,k L F D,k G A E,k D R M,k L T Q,k L O K,k E I I,k K K O,k E E M,k F K J,k I R K,k L D L,k E L O]), ([P A B D,P F I L,N F L M,N I K O,P B D F,N E L M,P E I L],[k A A A,k A A K,k A A R,k F F T,k F E R,k D D I,k L E D,k E I K,k E G B,k D D G,k K G A,k K I G,k F E F,k E E O]),
  ([N A B D,N I K Q,N B L M,N B D G,N D I J],[k A A A,k A A G,k A A M,k A A O,k A A R,k D O F,k D O G,k D M I,k F B J,k D D I,k D M J,k D D G,k D D E,k J F T,k K A G]), ([P B D F,P K Q R,N F L M,N E L M,N B L M,N D I J,P K S T,N A L M,N I L Q,P F G M,P L S T,N I L M,P K Q S,P Q S T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k J F K,k D M M,k D M I,k F D K,k D D I,k I O S,k J G R,k K I O,k L E D,k E G S,k D M B,k M B G,k F B T,k D D G,k M D I,k D M D,k D I R,k L D T,k D E D,k I A G,k L L L,k L L M,k E I A,k L E B,k E J K,k E M K,k I R L,k E F O,k M D J,k M D K,k M D M,k I F R,k M D L,k E I Q,k L D L]),
  ([N A B D,N B D G,P K Q R,N I L Q,N B L M,P L S T,N D I J],[k A A G,k A A M,k A A O,k D O F,k D O G,k M D M,k D M I,k F B J,k L S K,k D M J,k G F F,k D D E,k K A K]), ([P I L S,P A B D,P F G M,N B D F,N E L M,N I L Q,P E I L,P L S T,P D F I],[k A A A,k A A K,k A A L,k A A R,k F Q A,k L B R,k K I O,k F F J,k I E M,k J Q A,k E B F]),
  ([N B D G,N B D F,N E L M,N F I K,P K Q R,P F G M,N I L Q,P L S T,P D F I,N B L M,N D I J,N A I J,N I L M],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k M D Q,k A G R,k D M I,k F B J,k K I O,k M D F,k D M J,k F E R,k M D R,k D D E,k L S K,k L F D,k M B S,k E A J,k K I M,k J L E,k E Q M]), ([P K Q R,P F G M,N B L M,N A L M,P L S T,N I L M,N E L M,N I L Q,N D L M,N F L M,P K S T,P K Q S,P Q S T],[k A A A,k A A G,k A A M,k A A O,k A A R,k D M M,k E T D,k D D I,k I O S,k J R L,k L E D,k M B G,k D D G,k M D O,k B T E,k E A K,k J R I,k M D S,k A I G,k A I K,k J A F,k J Q I,k A T M,k I M M,k D O A,k D O G,k G F F,k J F T,k L S K,k K A F]),
  ([P K Q S,P K Q T,P Q S T,N B L M,N D L M,N E L M,P L S T,N F L M,N A L M,N I L M,P K S T,N G L M,P L Q R],[k A A A,k A A K,k A A M,k A A O,k A A R,k I A K,k F D K,k I O S,k J G R,k M B I,k M D D,k M D T,k E K D,k E O J,k E S E,k F A A,k J G A,k J Q A,k B K R,k K G B,k B R R,k L E B,k G B G,k B K Q,k B R Q,k J F I,k E G O,k M B R,k L B T,k J F K,k J F O,k F F J,k E I A,k E I R,k D O K,k L O A,k L L E,k K D I,k L Q Q,k F S M,k K T K,k E E J]), ([P G J K,N I M Q,N A B D,N K Q S,P K Q T,P I R S,P L S T,N F L M,N E L M,P B D G,N B L M,N D F G,N D L M],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k G E M,k E G S,k D K D,k D M I,k F D K,k L E B,k A T F,k D M J,k E I A,k E I Q,k D I R,k L O A,k L M A,k J F Q,k J G I,k K I E,k I R B,k D S T,k E E J,k E G G,k K G B,k F O G,k F S M,k L K J,k L L B,k L L D,k K D Q,k E K D,k D O K,k I R S]),
  ([P F J K,P D G J,P B D G,P E F I,P I L T,N E L M,N I L M],[k A A R,k K I J,k L D L,k I Q Q,k G G D]), ([N I L S,P E I L,P B D G,N E L M,N I L M,N B L M,N D F G,P K Q T,N A B D,N K Q S,P L S T,N F L M,N D L M,P K R S],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D K A,k L S I,k E G S,k D M I,k F B J,k D D I,k J R L,k K I O,k L E D,k L S L,k D M J,k M B E,k D D G,k D D E,k D F T,k L D T,k E T F,k L T L,k M E B,k E D T,k E J K,k F A A,k I Q T,k I R E,k L R E,k L T O,k F R O,k F I D,k G A E,k A R B,k D R O,k E G E,k E G G,k A K G,k G I A,k A K F,k A J T,k A L I,k D Q B,k G I T,k K J K,k I O B,k E E O,k M E D,k E I Q,k L I S,k I D O,k D S D]),
  ([P E I L,P B D G,N I L M,N F L M,P B D F,P I S T,P L S T,N E L M,N B L M,N D F G,P K Q T,N A B D,N K Q S,N D L M,P K R S],[k A A A,k A A R,k M E E,k J R L,k K I O,k D F M,k M D G]), ([N F J K,N E F G,N B L M,P B D F],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k E I Q,k E L O,k D M I,k F B J,k D D I,k J G R,k J F M,k D M J,k I A Q,k I R K,k D D E,k E E M,k L G B])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P B D G,P F G M,N K Q S,P K Q T,P L S T,N F L M,N E L M,N B L M,N D L M,N I L M,P B D F,N A B D,N I L Q,P I S T,P K R S],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k J F K,k D K A,k D M I,k D G K,k F B J,k L E D,k M E F,k D M J,k D G L,k K G G,k K G J,k D D E,k M E G,k E G G,k E O J,k K L D,k J G L,k L D L,k I R D,k L T O,k G I O,k F I Q,k L S L,k I D R,k M E B,k D R M,k E M K,k I R J]), ([N B D G,P B D F,P M S T,P I R S,P K Q T,P L S T,N A B D,N F L M,N E L M,P K R S,N K Q R,N D L M,N I L Q,N A I J,N I L M],[k A A A,k A A K,k A A L,k A A M,k A A O,k A A R,k D O D,k D O F,k A G R,k F B J,k J R L,k K I O,k L E D,k J R K,k M D F,k F A A,k L T O,k G A E,k M D G,k A R B,k D R O,k L S I,k E G G,k K E G,k K G B,k G F J,k J Q A,k A I O,k F L Q,k E D Q,k L D L,k L L D,k G D K,k F K S,k K D J,k E E O,k K T O]),
  ([P D F G,N E F J,P F G L,N F G M,P B D F,P G I L,P L S T],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k G D B,k G B O,k D M I,k F D K,k L Q J,k E K Q,k D M J,k F R R,k D I R,k E F A,k L F A]), ([P F J K,P B D G,N A B D,N K Q S,P K Q T,P I R S,N F L M,N E L M,P L S T,N B L M,N D L M,N F G M,P B D F,N I L M,N G L M],[k A A D,k A A G,k A A L,k A A R,k A A S,k B R R,k K I J,k L D J,k B O L,k E Q M,k L L J,k M E K,k E G S,k M E B,k G R T,k L S L]),
  ([P B D F,N A B D,P L S T,N E L M,N I L M,P K Q T,N B L M,N K Q S,N F L M,N D L M,N G L M,N I L Q,P I S T,P K R S,P M S T,N A I J],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D K A,k D M I,k D G K,k E T D,k D G R,k J G R,k D M J,k D G L,k B T E,k M E J,k M E I,k M E L,k B R T,k E I Q,k E L O,k E S E,k B S B,k I R G,k I R K,k L R E,k L T O,k B Q D,k D L A,k M B J,k D K T,k E Q M,k G J I,k G Q K,k L L J,k L Q S,k I Q R,k A L T,k F J I,k G G I,k G J J,k E F K,k F T O,k K G F,k K K B,k E G G,k D R I,k I D T]), ([N A B D,N I L Q,P K Q T,N D L M,N I L M,N G L M,P L S T,N E L M,N B L M,N K Q S,N F L M,P M S T,N A I J,P K S T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D K D,k D M I,k D K L,k E T D,k D D I,k J R L,k K I O,k D M J,k D K M,k D D G,k D O G,k B T E,k J F T,k E J Q,k D E G,k L T L,k D E K,k M E M,k D M O,k D M R,k D O A,k J R J,k K A I,k E S E,k G F F,k L T O,k L S I,k K E F,k G F J,k J Q A,k A I A,k G B G,k E D I,k K G F,k K G J,k G A E,k D R O,k J L E,k E Q M,k G L S,k L L J,k L Q S,k D O D,k F L G,k G E K,k E F K,k K D O,k L A A]),
  ([N F J K,P A B D,P E G I,N E L M,N I L M,P E J K,P K Q T,N A E J,N K Q R],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D K F,k E S E,k E I Q,k F B J,k B K R,k K G J,k K I O,k M B G,k L B S,k L T O,k I F J,k G R L,k F E R,k D D E,k F F J,k J O T,k J Q A,k L G B,k E B F,k E A J,k J L E,k E Q M,k G Q K,k L L J,k I E L,k F O M]), ([P A B D,N K Q S,N F L M,N E L M,P K Q T,P L S T,N A L M,N I L M,N K Q R,N G L M],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D K I,k D K F,k A B A,k F D K,k I O S,k K I O,k L E D,k M B G,k I F Q,k D I R,k E G G,k I O O,k K G B,k K G F,k K G J,k K G K,k F E F,k F E L,k F E R,k F F E,k E E O,k E F K,k E F T,k E G O,k M E Q,k L R K,k B L G,k K I J,k L D L,k L T L,k B L I,k E F A,k G O I,k F F O,k L S L,k E G F,k L F O,k B G Q,k I O L,k I M R,k I E I,k E B F,k J Q A,k A S O,k F F J,k L A A,k L B S,k L I G,k F A A,k K I M,k L E B,k E D B,k D S T,k L M A,k K I E]),
  ([P K Q T,P K S T,P L Q R,N D L M,N G L M,P L S T,N E L M,N B L M,N F L M,N I L M,N A L M,P Q S T],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M E A,k D M M,k E T D,k F B J,k D D I,k I O S,k J G R,k J R L,k D K D,k D M B,k M B G,k I A Q,k M E R,k D M D,k B T E,k D D E,k D O G,k M E O,k F R K,k G F D,k G K E,k G R F,k G S O,k G T J,k J Q J,k L D L,k L L J,k D O J,k D T T,k E L O,k E Q M,k J A R,k I J D,k I R K,k K B D,k L G B,k D O A,k E E M,k M B J,k K G G]), ([P B D F,N G K O,N A L M,N K M S,P L S T,N E L M,N I L M,N B L M,N G M O,N F J K,P F G J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k M E G,k I A B,k E I Q,k E S B,k F B J,k D D I,k I O S,k J G R,k K I O,k J F M,k M A L,k I A Q,k I G A,k I R M,k I Q S,k D D E,k E I B,k E I G,k L G B,k K I F,k K G G,k D S D,k L O M,k G G Q,k A E A,k E I I,k L S L,k K M F,k K L G,k I O E,k I M S,k E G G,k I D O,k J G G]),
  ([N G J K,N F J K,P L S T,P L Q R,N I L M,P K S T,N B L M,N A B D,N A L M,N K M S,N E L M,P B D I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B Q E,k I A B,k D A R,k E L O,k E Q M,k E S B,k D K L,k E T D,k D G R,k J G R,k K I O,k E R G,k D A Q,k M A L,k D B B,k I R K,k J F T,k B T E,k M E T,k D M O,k D O A,k J L E,k K D T,k J F F,k D E J,k D E K,k G A L,k K T J,k J S O,k J A Q,k G K E,k K A I,k G F F,k L S L,k K L K,k A Q B,k A Q D]), ([P D F O,P J K Q,N B L M,P B D G,P L S T,N G L M,N E L M,P G J K,P B D I,P K R T,N I L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k G T O,k D I A,k D K M,k E T D,k D D I,k M A L,k D D G,k B T E,k J F T,k K A I,k K D T,k G F F,k L T M,k L S I,k L S L,k K E F,k L L T,k J G A,k J Q A,k J Q G,k J F Q,k A I A,k G B G,k G E S,k K D O,k E D I,k L Q J,k L A A,k K K K,k E F K,k J F E]),
  ([N F J K,N A B D,N A L M,P L S T,N B L M,N G L M,N E L M,P L Q R,N D L M,N I L M,P K S T,N K M S,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k E S E,k I A B,k E I Q,k E L O,k E S B,k D K L,k E T D,k J G R,k J R L,k M A L,k I R K,k D O G,k B T E,k M F A,k J G Q,k J R K,k K I M,k L L J,k A T F,k D O D,k G T J,k M F B,k D O A,k G B O,k I Q R,k I R G,k G J E,k L S L,k E Q L,k A M B,k I O A,k J G D,k G J K,k E F K,k J F E,k K K I,k K K K,k D R I,k E G G,k I D T]), ([N E J K,N I M Q,P F G L,N B L M,P G J K,N F G J,N D F J,N K Q R],[k A A D,k A A K,k A A L,k E O J,k E G G,k L L T,k A O I,k I R B,k F R R,k J G I,k E K Q]),
  ([P D E F,P J K Q,P E J K,P Q R T,P E F L,N B L M],[k A A G,k A A K,k A A S,k F S L,k J F D,k L K L,k K J M]), ([P J K Q,P E J K,P B D F,P F J K,N E L M,P F G L,P L S T,N F G J,N B L M,P Q R T,P E F L,N I M Q,P G J K],[k A A D,k A A G,k A A S,k K M S,k M F F,k L F M,k L L T,k B M G,k F R O,k E E J,k J F L,k G M T,k K I E,k D S E,k L Q J,k E G S,k L E T,k I O F])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N I M Q,P B D G,N B L M,N E L M,N A B D,P L S T,P L Q R,N G L M,N F L M,N K Q S,P F J K,P Q R T,P G J K,N D F J,N K Q R],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k D M R,k E Q B,k E T D,k F B J,k F D K,k M B G,k L D J,k L E B,k B M E,k B T E,k D D E,k D I R,k M F E,k K G B,k M F G,k E A F,k E K D,k I I R,k J G A,k J Q E,k J Q G,k F K D,k D O K,k G E D,k G E S,k J J K,k J J L,k J J M,k L K L,k L Q J,k A S E,k B A K,k B B G,k K J O,k L F A,k L M A,k J F D,k J F K,k E E J,k E G S,k K I E]), ([P G J K,P F J K,P L S T,N B L M,N E L M,N A B D,P L Q R,N G L M,N F L M,N K Q S,P Q R T,N K Q R,N D L M,N I L M],[k A A G,k A A R,k A A S,k J R J,k J R K,k L L J,k D O D,k M F I,k G T M,k L S L,k L D I,k G R T]),
  ([N D E F,N A B D,N E L M,P L S T,N E F J,P D G J,N B L M,P B D F,P K R T,P F I L,N E F G,N F I J],[k A A A,k A A G,k A A M,k A A O,k A A R,k A A S,k E E M,k E E O,k D M I,k F B J,k D D I,k G O I,k D M J,k D D G,k L S L,k D D E,k K I G,k L F L,k L I K,k B F G,k J F L,k J G B,k L T M,k G O S,k D O R,k I Q Q,k D O F,k J T L,k K D J,k J A J,k K T O,k F I G]), ([P E J K,P J K Q,P Q R T,P D E F,N B L M,N F L M],[k A A R,k M F F,k K G B]),
  ([N A B D,N K Q R,P L S T,N B L M,P Q R T,N F L M,N E L M,N A L M,P L Q R,N G L M,N K Q S,N D L M,N I L M,P K S T,N K M S],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M F D,k D K L,k F B J,k M B G,k D D I,k L E D,k J G L,k J R J,k K I J,k L D L,k M F J,k D D E,k I A Q,k D M R,k E J K,k E M K,k F A A,k B D S,k I R J,k M F K,k F S B,k M F L,k E G G,k I R D,k J F G,k G I O,k K M J,k L S L,k D R M,k E L M,k I D R,k I M T]), ([P B D F,N G K O,N A L M,P E F I,N I M Q,P J K Q,N E L M,N K M S,P L S T,N I L M,N B L M,P A B D,P F G J,N G M O],[k A A G,k A A L,k A A R,k A A S,k I M L,k M E T,k K I J,k L F M,k B F G,k I O L,k G O S,k I E I,k J T M,k E B F]),
  ([N G J K,N I M Q,P L S T,N A L M,P A B D,N E L M,P J K Q,N F I J,P E F I,N K M S,N I L M,N B L M,N G M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D E Q,k D D L,k I A B,k I M K,k D A R,k D I A,k E J K,k E M K,k E Q M,k F B J,k I O S,k K I O,k D D O,k D A Q,k M A L,k F E K,k I F Q,k I F S,k M F O,k D D E,k E G G,k M D F,k E A K,k K L Q,k F E R,k B F E,k J L E,k G O S,k E A J,k E A S,k L F L,k L G B,k J O S,k B A J,k F F I,k I M O,k L A D,k E B F,k J S S]), ([P D J K,P J K Q,N D E M,P L S T,N E L M],[k A A G,k A A K,k A A R,k A A S,k J S S,k J Q A,k L A D,k G B G]),
  ([P J K Q,P E G I,N A L M,P A B D,N E L M,P L S T,N F I J,P E F I,N K M S,N I L M,N B L M,P L Q R],[k A A A,k A A G,k A A K,k A A L,k A A R,k A A S,k D D L,k I M K,k D G T,k I O S,k K I O,k M F R,k D D R,k I F Q,k E B F,k E G G,k I E M,k K G J,k A F J,k F Q A,k F Q E,k L S L,k K O I,k D F S,k D A F,k M F Q,k K I M,k L L T,k I E L,k I O M]), ([P K S T,N E L M,P L S T,N F L M,N A L M,N I L M,N B L M,P L Q R,N G L M,N D L M,P Q S T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M E S,k D M M,k D K L,k F D K,k D D I,k I O S,k L E D,k I A D,k D K G,k D K E,k M B G,k D D G,k D J R,k D I R,k M F M,k A B A,k I F Q,k E G G,k K G B,k K G F,k K G J,k F E F,k F E L,k F E R,k E E O,k E F K,k K I G,k M F S,k E E B,k E K D,k E S E,k F A A,k J A M,k J O R,k K I J,k K I M,k L E B,k F I G,k G R J,k E F A,k E F M,k E E J,k L I L,k L M A,k L T M,k K I E,k L A A,k L I G]),
  ([N J K Q,N E L M,N K S T,P L S T,N A L M,N F L M,N B L M,P L Q R,N G L M,N K Q S,P Q R T,N K Q R,N D L M,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k E K E,k E O K,k E S F,k F A B,k M A F,k F D K,k K I O,k I O K,k J Q A,k K G B,k K G F,k K G J,k K I J,k K I M,k L E B,k M F J,k D I Q,k G B G,k F E F,k F E L,k F E R,k I M K,k L A D,k E E J,k E F A,k E F K,k E F M,k E F T,k J O R,k J S T,k G R J,k D S R,k L M A,k L T J,k K I E,k L A A,k L I G]), ([P G J K,N E M S,N E L M,N B L M,P D J O,P E J O,P D G L,P L S T,N D E F,N A B D,P L Q R,N G L M,N F L M,N K Q S,P Q R T,N K Q R,N D L M,N I L M,P J K Q,N I M Q],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B L O,k M F J,k L M J,k L L T,k B K T,k E T D,k M B G,k D D I,k J R K,k K I O,k B R T,k E S D,k F R O,k K L Q,k B T E,k D D G,k D O D,k B A K,k B F O,k J F F,k G E S,k J F Q,k D R O,k L Q J,k K D O,k K K I,k I O D,k E F K,k K I K,k L A A,k E J D,k L T K]),
  ([P D J K,N B L M,P J K Q,N A L M,P L S T,N E L M,N I L M,P L Q R,N G L M,N F L M,N K Q S,P Q R T,N K Q R,N D L M,P M S T],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M F R,k D I A,k E Q B,k F B J,k M B G,k D D I,k D G R,k G M F,k I O K,k J G A,k J Q A,k J Q G,k J Q J,k J R L,k K I O,k L E D,k G B K,k I M K,k B M E,k D D G,k A I A,k G B G,k A B I,k D O G,k D O K,k E D I,k D R B,k G F F,k M F L,k L S L,k E E O,k K L Q,k K I G,k J F F,k D R O,k I I O,k F K D,k J J K,k A S E,k M G B,k A M D,k D A R,k E Q M,k E T T,k J J T,k B B G,k D B B,k J L E,k D M O,k M E T,k L F M,k J F L,k E I K,k K D J,k L T K,k K T O]), ([N D E F,P F J K,P B D J,N E L M,P K O T,N A L M,N B L M,P L S T,P L Q R,N G L M,N F L M,N K Q S,P Q R T,N K Q R,N D L M,N I L M,P J K Q],[k A A A,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k F B J,k M B G,k D D I,k I O Q,k J G A,k J G L,k J R J,k K I J,k L D L,k L E D,k D D E,k D D G,k D S Q,k A I Q,k A O I,k E E O,k A E M,k E G G,k G O I,k K I G,k L S L,k K L Q,k L F M,k B F E,k I O G,k I O L,k J G B,k G O S,k E I K,k I E I,k D O S,k L T K,k M F J,k E J K,k I Q Q,k D O F,k J T L,k K D J,k J A J,k K T O,k F I G]),
  ([P F J K,N A L M,P J K Q,P L S T,N B L M,N E L M,P L Q R,N G L M,N F L M,N K Q S,P Q R T,N K Q R,N D L M,N I L M,P B D J,P K O T],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k M G E,k F B J,k M B G,k B R R,k I O Q,k J G L,k L D L,k L E D,k M F L,k D D E,k G T E,k F S B,k E G G,k I F L,k I R D,k J F G,k M F J,k G I O,k K M J,k E M K,k L S L,k I R J,k E L M,k D R M,k I M T,k I D R]), ([N G J K,N B L M,P L Q R,P L S T,P A D J,N I L M,N A L M,P J K Q,N E L M,N F I J,N K M S,N F J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k I A B,k D A R,k D I A,k E L O,k E M K,k E Q M,k E Q B,k E T D,k D D I,k D G R,k I O S,k K I O,k D A Q,k M A L,k B E S,k B G J,k I A Q,k D B B,k A E T,k B M E,k B T E,k M F S,k M E T,k D M O,k D O A,k J L E,k K B D,k J F F,k I I Q,k I J B,k F K D,k F R K,k J J K,k K A I,k A Q B,k F M Q,k K L K,k L S L])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D E J,P G I M,N B G J,N A L M,N D E F,N B L M],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k B T I,k I R F,k J F G,k D M I,k E T D,k A M B,k I O A,k B I I,k D M J,k G J K,k I D T,k B T E,k D R I,k K K I]), ([P D F O,N F G I,P K O T,N E L M,N B L M,P L S T,P E J K,P J K Q,P L Q R,P A D G,P A D J,N D G I,N G L Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k K M S,k E J A,k E J B,k G A M,k D G T,k E T D,k F R O,k D D G,k I A Q,k A E I,k I A R,k K D O,k I O K,k B T E,k B D D,k J T S,k K B D,k A S D,k F M M,k I I T,k A Q B,k L Q J,k F Q E,k K K I,k J S D,k I O D,k F L Q,k E F K,k K I K,k L A A,k E J D,k L T K]),
  ([P B D F,P E J K,N B L M,P J K Q,P G I M,P D F J,N E G J],[k A A D,k A A G,k A A K,k A A S,k I Q R,k I R G,k J G D,k A M B,k E F K,k G J K,k J F E,k K K K]), ([P G I M,N A L M,P J K Q,N E L M,P L S T,N F I J,P E F I,N K M S,N I L M,N B L M,P L Q R,P D F J,N E G J,P K O T,P A D G,P A D J,N G L M,N B G J,N D E F,P B D G,P E F G],[k A A D,k A A G,k A A K,k A A L,k A A R,k I O I,k M G I,k K I E,k E G G,k K G F,k M G K,k G Q M,k M G J,k D O A,k F E L,k M F S,k E F K]),
  ([P L M Q,P L Q R,P L S T,P Q S T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D M M,k E T D,k F R O,k G K I,k G M G,k G R M,k G T F,k G T T,k I A S,k D M B,k M B G,k I O S,k J G R,k K I O,k L E D,k M F T,k D M D,k B T E,k D K J,k I A G,k D K E,k D K K,k M G A,k M G D,k D S Q,k E B F,k E K B,k A E T,k M G F,k E I Q,k E L O,k M G G,k B E Q,k I R K,k B O F,k I O R,k J G Q,k K I M,k L L J,k E E K,k A E R,k A J B,k G T J,k M G L,k L L T,k L S L,k F M Q,k F R B,k G J E,k K A I,k I F F,k I R G,k D O A]), ([P G J K,P F G J,P L Q R,N G I L,P J K Q],[k A A B,k A A G,k L L O,k L D E,k G S O]),
  ([P D E F,N E L M,P D E J,N L M Q,N B L M,P L Q R,P J K Q,N G L O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k J J G,k L R E,k D D F,k F A Q,k I A I,k I R F,k J F G,k D M I,k F B J,k D D I,k J G R,k K I O,k J I K,k A M K,k D E O,k I A M,k J G O,k D M J,k I A Q,k I R K,k A R E,k A M M,k D B G,k E Q I,k D D E,k E L O,k I T K,k F R Q,k K M J,k J A D,k L G F,k E L D,k A Q S,k A L O,k A L A,k A L Q,k I R B,k M G O,k D A R,k E M K,k D A Q,k I R J,k E F O,k K M D,k E J L,k I T A,k D O F,k F E D,k I D G,k E L K,k F Q L,k A L G,k I R D]), ([N E L M,N D J K,P D E J,N K Q S,N J L Q,N L M Q,N B L M,P L Q R,P J K Q,N G L O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k D I J,k E G R,k J J G,k M G Q,k L R E,k E S Q,k F A Q,k D K D,k I R F,k J F G,k D I A,k E T D,k F B J,k J I K,k A O I,k A O S,k A M K,k B J Q,k J G O,k M A M,k J R S,k A M M,k B J S,k E M F,k B T E,k D D E,k B R S,k I T K,k K M G,k E F B,k B F L,k A Q B,k J A A,k K M B,k L F T,k E I R,k E B J,k I T Q,k K F J,k D O A,k E Q S,k F E J,k I I E,k K M D,k F R K,k E F O,k L L R]),
  ([N D E F,N D J K,P D E J,P E G I,N D F O,N E J M,P F K L,N B I L,N K Q S,N K Q R,P G K L,N J L Q,N E I M,P J L M,N D L Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A O I,k A O K,k A Q A,k B L D,k D D F,k E K A,k F B J,k B A L,k K I B,k B J K,k M A M,k B R S,k D D E,k E F B,k K M E,k L F T,k K M B,k A Q S,k E E M,k E I R,k K F J,k I T Q,k E Q S,k D O A,k K M D,k F E J,k A Q I,k E F O,k B B I,k D A Q]), ([N E J K,P J K Q,P L Q R,N B L M,N K Q S,N J L Q,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k D I J,k J J G,k B J I,k L R E,k E O Q,k E S Q,k F A Q,k D K D,k J I S,k B K T,k D I A,k E D I,k E G G,k E T D,k F B J,k J I K,k B J J,k A M K,k D E L,k D E O,k B K S,k M A M,k A I A,k A S G,k I R F,k J F G,k A R E,k A M M,k B T E,k D D E,k J E J,k B D G,k J E T,k J I J,k B J L,k I T K,k I T L,k K M G,k K M J,k E M F,k E Q I,k B T S,k D A F,k E O L,k D R R,k E G O,k A Q B,k A Q S,k M G R,k J J B,k M G S,k A K K,k A G M,k A O L,k F K F,k I T I,k J D T,k A K L,k A J O,k E L D,k M E G,k A J S,k A J Q,k A L L,k A L A,k I R B,k M G O,k D A R,k E M K,k D A Q,k I R J,k E F O,k K M D,k E J L,k I S K,k D O F,k F E D,k I D G,k E L K,k F Q L,k A L G,k I R D]),
  ([P D E F,P J K Q,P I L M,N B L M,P E J K,N D E L,P L Q R,P A D E,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k A O R,k D E O,k J F D,k F B J,k M B G,k K F D,k K J G,k E G Q,k K J M,k D D E,k L J S,k L K F,k L L G,k A K K,k F Q T,k F K I,k F K L,k F L B,k A K L,k K E T,k E L K,k K S D,k G S D,k G S O,k J S F,k J S G,k K K D,k K L E,k E B F,k A K A,k A K E,k I L I,k E B T,k I E M,k K G L,k D O F,k L L O,k I Q T,k E J K]), ([N E F I,P B D G,P D G J,P J K Q,N B L M,N L M Q,N D E F],[k A A A,k A A G,k A A I,k A A R,k A A S,k A O F,k E E O,k L R E,k E G D,k L I D,k J G F,k G O S,k I Q T,k K G O]),
  ([N A B D,P D G J,P L Q R,N D E F,P J K Q,N B L M,N L M Q,N J L Q,N K Q S,N G K O,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k D R D,k J J G,k M G T,k L R E,k E S Q,k F A Q,k D K D,k D I A,k E K O,k E T D,k F B J,k A B K,k D R B,k J G G,k K M S,k A M K,k D E L,k D E O,k M A M,k F M S,k A B J,k A K K,k B D K,k B T E,k D D E,k B D J,k J I I,k A K L,k J J A,k J J E,k D O Q,k B D B,k A B M,k A J J,k D O L,k A D J,k K B E,k K B F,k J I T,k D O A,k D O F,k D S S,k I R I,k I S G,k I S J,k I S K,k M I B,k E I B,k A E O,k F A E,k A E S,k E J L,k G O A,k L F S,k I F E,k I R E,k F M G,k A G A,k J B O,k E I Q,k B R D,k L F E,k E F E,k G R F,k A J R,k K F K,k I Q Q]), ([P B D G,P D G J,P I L M,P E J K,P J K Q,N B L M,P L Q R,P A B D,P D G I],[k A A A,k A A B,k A A G,k A A K,k I F K,k I D F,k A B A,k I I J,k F O S,k F R K,k I Q T,k K L E,k F I A]),
  ([P B D F,N E I J,P E I L,P A B D,P J K Q,N F L Q,P E F I,N B I M,N I L Q,N L M Q,N B E I],[k A A A,k A A G,k A A L,k A A M,k A A O,k E D E,k I Q S,k L R E,k F D K,k E I Q,k L R R,k L F G,k L G F,k F O D,k F G F,k J T F,k E B F,k I E I,k I E M,k K O E,k A F J,k F Q E]), ([N E I J,N I L Q,N B L M,N L M Q,P E I L,P A B D,P J K Q,N F L Q,P E F I,P F G J],[k A A A,k A A G,k A A K,k A A M,k A A O,k G O B,k L R E,k F E R,k D M I,k F B J,k A M K,k B J S,k J G F,k J L E,k D M J,k A K F,k M I F,k D D E,k E A J,k E A K,k L F F,k J Q M,k A I D,k A I E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N F G K,N A E M,P A B D,N D I J,P F G J,P D G K,N I M Q,N G K O,N K Q S],[k E D K,k E Q T,k I Q O,k K A R,k I K B]), ([N B D F,N I L Q,P I L M,N D E M,N D F G,N F I J],[k A A G,k A A M,k A A O,k E A J,k E A K,k D M I,k F B J,k J Q M,k D M J,k L F F,k D D E]),
  ([P E I L,P A B D,N F L Q,P J K Q,P F G J,P D G K,N G K O,N K Q S,P L Q R,N B L M,N L M Q,P E F I,P E L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k B J O,k G O B,k L R E,k F A Q,k G R F,k F F F,k J I S,k G R J,k M I G,k J M S,k F O S,k K O J,k K Q M,k F Q E,k A S Q,k F Q F,k M I I,k J M M,k M I J,k I D E,k I G T,k E I L,k J T F,k I K S,k E B F,k I F A]), ([N G J K,P J K Q,N J L Q,N L M Q,P L Q R,P Q R T,N K Q S,N B L M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k J J G,k M G T,k I A J,k L R E,k F A Q,k D A R,k E J K,k E Q M,k F B J,k M B G,k D R B,k J G G,k K M S,k D E O,k D A Q,k B A R,k D D E,k A B S,k A K K,k J F J,k A A T,k A K L,k M I A,k M I D,k M I E,k E B B,k J M B,k A J R,k G O Q,k L G O,k E B K,k M I K,k E D F,k E G D,k K L E,k A K G,k F E T,k F R K,k K L Q,k K T I,k F R M,k J S E,k J S G,k E Q S,k E B F,k K F J,k I I F,k E B J,k E K G,k L F T,k L G D,k K I B,k I M E,k I E I]),
  ([N E I L,P G L M,N B E L,P E J K,P J K Q,N D E L,P L Q R,P A B G,N D E F,P G J K,P Q R T,N B E M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k K L E,k K F L,k E D F,k E G D,k E T D,k M B G,k G S O,k G T J,k M A A,k A K G,k B T E,k L D E,k E D S,k G A L,k K L Q,k E E J,k F J J,k K T I,k F R M,k K G T,k L Q D,k J S D,k J S G,k K K D,k L E O,k E B F,k A K A,k I M F,k E I Q,k I E L,k I Q R,k D O A]), ([N F G J,P F J K,P J K Q,N B F M,P I L M,P F I L,P G I L,N D E F],[k A A D,k A A G,k A A S,k E E J,k B M G,k G M J,k E E O,k E D J,k K G Q,k A L A,k G Q Q,k L E T]),
  ([N A B D,N D E F,P G J K,P J K Q,N B L M,N I L Q,N L M Q],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A O,k A A S,k L L O,k D E S,k D R D,k L R E,k D M I,k E T D,k A B L,k A M K,k J G O,k D M J,k A M M,k B T E,k A J I,k K A I,k D O A,k I R G,k E I Q,k L F G,k L F M,k A L J,k M I O,k A T I,k L I A,k A M R,k G O S,k E F K,k K G L]), ([P F G J,P I L M,P G I L,N D E F,P G J K,P J K Q],[k A A D,k A A G,k A A S,k G L G,k L I A,k A M R,k G O S,k E F K,k K G L]),
  ([P F I L,P J K Q,N F G J,P I L M,P G I L,N D E F,N B L M],[k A A D,k A A L,k B R B,k A M K,k J G K,k B M G,k A L J,k A L B,k M I O,k E D Q]), ([N E M Q,N A E G,P L Q R,P J K Q,N D E L,P A B D,P M S T,P G J K],[k A A G,k A A K,k A A L,k K Q I,k I E L,k E B F,k J S G,k J S S,k L B J,k F F L]),
  ([N D E G,P J K Q,P G L M,P A B D,P I L M,P G I L,P L Q R,N D E L,P M S T,P G J K,P D F K,P F K L],[k A A D,k A A G,k A A K,k A A L,k A A S,k J M E,k E F K,k G Q M,k F O K,k M I T,k F F K,k F Q F,k J Q R,k I K T,k D S J,k I F F,k I K L,k E B F,k J T T]), ([P J K Q,N B L M,P L Q R,N L M Q,N J L Q,P Q S T],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A R,k E E E,k J J G,k I A K,k L R E,k E S Q,k D M M,k D I A,k D M D,k D R B,k M G T,k A M K,k M I L,k J G G,k K M S,k J F A,k L M J,k A B S,k A K K,k J E D,k A D L,k A M E,k A A T,k A K L,k A M F,k M I A,k M I M,k G R E,k G R F,k J L B,k L L O,k M I Q,k A L T,k M I R,k M I S,k L F G,k L F J,k E I Q,k I R G,k E A O,k M J A,k A Q Q,k A R A,k K K D,k K S L,k F R E,k J S G,k A G D,k E B F,k I F F]),
  ([P D E G,N F I J,P I L M,N J K Q,P A B D,P L Q R,P M S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k F E J,k F E L,k F E M,k I B K,k D M I,k F D K,k E M F,k D M J,k F Q G,k G T I,k G T J,k D I R,k E K Q,k M A J,k F E B,k E S E,k E E O,k K F E,k K G Q,k E F A,k L F I]), ([P G I L,N F G J,N B L M,P I L M,P A B D,N J K Q,P L Q R,P M S T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A M K,k B T R,k G T I,k B M G,k D M I,k F D K,k A M A,k B T Q,k M A J,k M J D,k D M J,k E K D,k E S E,k E F K,k D I R,k J M F,k J O O,k F O K,k K G L,k K I L,k G Q M,k A K B,k F E G,k F F F,k E E J,k J M Q,k G M J,k E D J,k E G S,k J B M,k I B J,k L E Q,k E A M]),
  ([N B D F,N G I M,P G L M,P E F G,N G L Q,N D L Q,N D F J,N F G J],[k A A G,k A A M,k A A O,k A A S,k E A M,k E A I,k D M I,k F B J,k F D K,k D M J,k D D E,k D I R,k K B O,k L E Q,k B O O,k J R D,k L M A,k G M D]), ([P G L M,N D F J,N F G J,N G L O,P A B D,P F G I,P E F G,P L Q R,N B L M,P B G I,P E G L,P M S T],[k A A G,k A A K,k A A M,k A A O,k A A S,k A M E,k G Q L,k G Q M,k D M I,k F D K,k A M B,k J L B,k D M J,k K E O,k D I R,k M J F,k F F Q,k E I A,k E I E,k L M A,k K G T,k G R J])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D E L,P F J K,N F G J,N L M Q,N G L O,P F G I,P E F G,P L Q R,N B L M,P B G I,P E G L,P M S T,P E G M,P A B D],[k A A B,k A A G,k A A M,k A A O,k J M Q,k D M I,k F D K,k M J G,k D M J,k D I R,k L M K,k B O R,k E I A,k B O O,k F F Q,k E A M]), ([P F J K,N D E F,N L M Q,N B I M,N F G J,N G L O,P F G I,P L Q R,N B L M,P B G I,P E G L,P M S T,P E G M,P A B D],[k A A G,k A A K,k A A M,k A A O,k A A R,k E E J,k A B A,k D M I,k F D K,k B E I,k M J I,k F G O,k D M J,k F F F,k D I R,k B G A,k K I J,k L G G,k E B O]),
  ([P L M S,N D E G,N L M Q,P G J K,P E G L,P M S T,P I L M],[k A A B,k A A G,k A A M,k A A O,k G Q L,k G R E,k D M I,k F D K,k K F L,k D M J,k E F M,k D I R,k L M K]), ([N F G J,P I L M,P A B D,N L M Q,N B L M,P M S T,N J K Q,P L Q R],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A M K,k E Q O,k M J E,k B M G,k D E L,k D M I,k F D K,k B T T,k E D S,k E Q I,k M J D,k D M J,k B T S,k D A F,k D I R,k E F Q,k E F S,k M J K,k M A J,k E S E,k M J J,k A M Q,k F E D,k E I A,k E L K,k L L Q,k G S O]),
  ([P G J O,N I L Q,P E G I,P F G J,P I L M],[k A A G,k A A M,k A A O,k A A S,k D M I,k F D K,k D M J,k D I R,k L I B,k L L Q,k G O S,k K G L]), ([P G J K,N D E G,P A B D,N B L M,P L Q R,P I L M,P F G J],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k G M Q,k L D E,k E F K,k A B A,k D M I,k F D K,k L E B,k G S O,k D M J,k M J M,k D I R,k E F M,k K F B,k K I M,k F G Q,k G O Q,k F F F,k J M R,k E B A,k I B F,k F O D,k E B K,k I Q G,k L G Q,k E J B]),
  ([P L M S,P I L M,P A B D,N L M O,P M S T],[k A A I,k A A K,k F R J,k G R E,k I I E,k E G D,k E G Q,k F F A,k L B O]), ([P I L M,P A B D,N B L M,P L Q R,N J K Q,P M S T,N L M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k M J L,k D E O,k M J Q,k M A J,k F A A,k F Q J,k M J O,k I B K]),
  ([P A B D,N J K Q,P M S T,N B L M,N L M Q,P L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k M J R,k D M I,k F D K,k E J R,k E O B,k E T I,k D M J,k F E R,k D I R,k L R F,k B T K,k E F T,k E J B,k B T J,k K I O,k F G G,k F F F,k E B A,k J M S,k J M R,k E B D,k F A A,k I I A,k M A J,k F Q D]), ([N I L M,P K S T,N B L M,P B D G,P M S T,P B D F,P K Q R,P L S T,P B D I,N L M Q],[k A A A,k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k E J R,k E O B,k E T I,k M A J,k D M I,k F D K,k G F F,k D M J,k L S K,k D I R,k L R F,k E D R,k E J B,k E Q E,k M B M,k I S I,k I S T,k G B O,k G I B,k G I R,k K I O,k L E B,k L E D,k M D K]),
  ([P D E G,P L M S,P M S T,N L M O,P E G I,N B I L],[k A A K,k F T G,k I T J,k L Q R,k E M Q]), ([N B L M,P L Q R,P Q S T,P L S T,N J L Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k M G M,k D D F,k D M M,k D M I,k E T D,k F B J,k F D K,k D R D,k E E E,k M J B,k M B G,k F B M,k D M D,k B T E,k D D E,k D I R,k D K O,k M J S,k A B K,k F M S,k B D J,k D O Q,k A J J,k J R L,k K B E,k K B F,k K B G,k D O G,k D O A,k D O F,k D O K,k J G A,k E K D,k E K F,k M A J,k D K J,k I A L,k M J T,k F A E,k G K D,k G T I,k I T R,k B T T,k E M F,k E J K,k B T S,k M K A,k E F Q,k M J K]),
  ([P I L M,N A B D,N L M Q,N D E G,P L M S,P M S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k G K D,k G M A,k G T I,k D D F,k D E O,k D M I,k F B J,k B B S,k B T T,k I A L,k D M J,k B B R,k B T S,k F A E,k D D E,k D O M,k E F Q,k G F Q,k M J K,k K B F,k E J K,k D O F,k I T R]), ([N I L M,N A B L,N D E G,N L M Q,P L M S,P M S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k E A E,k E O B,k D M I,k F B J,k F D K,k A D R,k D M J,k D D E,k D I R,k L R F,k D Q S,k I S Q,k G I B,k K I O,k K M Q,k E F T,k D R M,k I G K]),
  ([P L M S,N D E G,N L M Q,P M S T,P B L M],[k A A I,k F K B,k M K E,k D E O,k M K D,k M J Q]), ([N E I L,N A B I,N I L Q,P I L M,P J K Q,P L Q R,P G K L,P B D G,N K Q S,N D E G,P E G K],[k A A A,k A A G,k A A I,k A A L,k A A M,k A A O,k A A S,k K L E,k K L B,k F B J,k E G G,k E J M,k E Q T,k L O O,k I T A,k K F J,k D D D,k G I S,k K L D,k L G O,k D R M,k I E A,k I F D,k J L A,k F K E,k I J Q,k E L K,k L F F,k I D B,k E E M])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P B F L,P F J K,P J K Q,P D G J,P B D G,P I L M,P F I L,N D E F,N A B L,P L Q R],[k A A A,k A A G,k A A S,k A D G,k G I S,k L G O,k D Q K,k E E O,k J B O,k G G A,k G I E,k I Q Q,k K O T]), ([N B F L,N A B I,P D G J,N G K O,P G K L,P B D G],[k A A A,k A A B,k I T A,k I T D,k D S M,k I E D]),
  ([P F I L,N D E F,P J K Q,P D G J,P B D G,P I L M,P B F L,N D I J,N A B L,P L Q R,P B D F],[k A A L,k M K I,k G D I,k E I Q,k A T R]), ([N B I J,N A B I,P J K Q,N I L Q,P D G J,P B D G,P I L M,N D I J,N A B L,P L Q R,N A B D,P F G J,N D E I,P G K L,N G K O],[k A A A,k A A G,k A A L,k A A M,k A A O,k D Q S,k I E D,k A R B,k M K J,k D G T,k F B J,k D S M,k E G G,k G I S,k I A R,k I S K,k K J G,k D D E,k G I D,k K O J,k D R O,k J L E,k I G J,k A I K,k M K K,k L F F,k L F G,k D S D,k E I Q,k I E B]),
  ([P B I L,P B D G,P D G J,P J K Q,P I L M,N D I J,N A B L,P L Q R,N A B D,P F G J,P G K L,N G K O,N K Q S,N D E G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k A D S,k E F O,k G K E,k D I A,k F B J,k M K J,k M K G,k M A M,k G I S,k G A A,k D D E,k A R B,k M K L,k E G G,k I S Q,k J L A,k K J G,k G I D,k F K E,k K O J,k I J L,k D R O,k J L E,k I G J,k A I K,k M K K,k L F F,k L F G,k D S D,k E I Q,k I E R]), ([N I L Q,N F I L,N B E J,N G K O,N A B D,P G K Q,P F G J,N D I L],[k A A G,k A A M,k A A O,k L F E,k D M I,k E T D,k E I B,k D M J,k I R I,k B T E,k D O A,k K A I]),
  ([P B F L,P G K Q,N A B D,N G K O,N J L Q,P F G J,P B D J,P J L M,P M S T,P B D I,P L Q R,N B E J,N D I L,P D G J,P A D G,N A B L,N B I L],[k A A G,k A A I,k A A M,k A A O,k A D G,k A L E,k D Q T,k D M I,k E T D,k I D S,k M K O,k D M J,k L T B,k B T E,k F J T,k J E K,k J E S,k K B B,k L F S,k D O A,k E I B,k I R I]), ([N F I L,P E J K,P J K Q,N B E L,P L Q R,P D G J,P B D G,P A B F,P F J K,P Q R T,N B E J,N G K O,N A B D,P G K Q,P F G J,N D I L],[k A A B,k A A G,k A A I,k G E O,k L F G,k E D O,k B I F,k G R F,k M A A,k K F K,k F I S,k I Q Q,k L K F,k A J R,k K J E]),
  ([P B D G,N A B L,P D G J,P J K Q,P Q R T,N G K O,N A B D,P F G J,N J L Q,P L Q R,P M S T,N G L O,N K Q R,N L M O,P G K L,P I L M,N K Q S,N D E G,P B G J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A J E,k E F O,k A L S,k I G O,k A I T,k G F A,k M K M,k I T R,k I T S,k J I D,k F A E,k D S M,k E J L,k B B K,k A E E,k K M D,k D O M,k F L O,k A J I,k E G G,k J A B,k I D Q,k M K Q,k A B T,k A D A,k A D F,k A I S,k I R I,k E I B,k L F S,k A G B,k A L M,k D T T,k I D S,k M K R,k A F S,k G S O,k I F E,k J I R,k K L B,k L G O,k D Q R,k A F J,k G O Q,k I E Q,k K F D]), ([N B I L,P D I L,N A B D],[k A A I,k A J I,k D Q T,k I G B,k A B G]),
  ([P F L Q,P D I L,P I L M,P D G O,N A B D,P M S T,P B J K,P L Q R],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A S,k G L O,k L K S,k D M I,k F B J,k D M T,k J O B,k D M J,k G E E,k D O G,k D D E,k J D D,k J T L,k G I T]), ([P F I L,N B D G,P I L M,P F G J,N A B L,P J K Q,P L Q R,P M S T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B R B,k G S M,k D O F,k I G R,k G S O,k L R G,k A G O,k F B J,k B R A,k M B A,k D D E,k K A K,k M K T,k A D S,k A D Q,k D R B,k M L A,k J I O,k L G O,k A D G,k D Q K,k J B O,k G I E,k J S R,k K Q M,k G B K,k L B J,k J I L,k A D A,k D Q B,k K J F,k K L D,k F S K,k G A A,k E E O,k J L E,k G G A,k A I I,k D O R,k D Q J,k K O B]),
  ([P B E L,N I L Q,P I L M,P F G J,P D F G,N B E G,P J K Q,N A B L,P L Q R],[k A A A,k A A G,k A A K,k A A M,k A A O,k A D A,k G I D,k D M I,k F B J,k D Q B,k K O J,k D M J,k J L E,k D D E,k G A A,k K L D]), ([P B I L,N A B L,P F G J,P G K L,P I L M,P J K Q,N G K O,P L Q R,N B D G,N F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A D S,k A L F,k G K E,k A G O,k D M I,k F B J,k A D G,k D M J,k D D E,k L F F,k D Q J,k A I I,k M L D,k I S M,k I S Q,k D T O,k I E E]),
  ([N A B L,P F G J,P M S T,P Q R T,N L M Q,N A B D,P L Q R,P I L M,P J K Q,N G K O,P D G J,N J L Q,N G L O,N K Q R,N K Q S,N D E G,P B G J],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k F A Q,k D E O,k F B J,k M B G,k M K S,k D D E,k D O F,k M L B,k M L E,k D Q T,k J I A,k M K T,k A Q S,k K A K,k K M Q,k G R F,k L T B,k M A A,k E G D,k F J T,k G A L,k J E D,k K T I,k J S F]), ([P D G O,N B I M,N L M Q,N E L Q,N D E O],[k A A G,k A A K,k A A M,k A A O,k A Q S,k D M I,k F B J,k D M J,k D D E,k J S F,k K M Q,k J E D])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P I L Q,N F I L,P J K Q,P L Q R,P D G J,P Q R T,N A B D,P F G J,N J L Q,P E G K,N L M Q,N K Q R,N B I L,N G J O,N D E O,P M S T],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k G R G,k M A A,k D F A,k F A Q,k L T B,k D Q T,k E I L,k D A Q,k E T D,k M B G,k D T I,k E G D,k D E O,k F J T,k B T E,k F Q B,k G A L,k K T I,k M L G,k B B F,k D O F,k D O K,k I T R,k I T S,k F A E,k D S M,k E J L,k J E K,k K L L,k K M D,k K M O,k K B B,k F R M,k J E O,k D O A,k I D Q,k G D Q,k I R I,k I L R,k L K F,k E I B,k K J E,k L F S,k A J R,k K I B,k I Q Q]), ([N F I L,N B I L,P F G J,N B I J,N K Q R,N A B D,P J K Q,P L Q R,P D G J,P Q R T,N J L Q,P E G K,N L M Q,N G J O,N D E O,P M S T],[k A A E,k A A L,k A A M,k A A O,k M K T,k M L I,k F A Q,k D A Q,k E T D,k F B J,k M B G,k B T E,k D D E,k K A I,k K A K,k D O A,k D O F,k I R M,k I T S,k E I B,k E J L,k L F E]),
  ([N B I L,P B G J,P I L M,P L Q R,P E G K,P J K Q,N K Q R,P D G J,N A B D,P F G J,N B I J,P Q R T,N J L Q,N L M Q,N G J O,N D E O,P M S T],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A M,k A A O,k A A S,k M K T,k M L J,k F A Q,k D A Q,k F B J,k M B G,k A L E,k G S O,k D D E,k A L G,k K A K,k D O F,k I R E,k I T A,k L G O,k L I D,k D S M,k E J L,k G O Q,k F Q T,k K L B,k K F D,k I L I,k I E S]), ([P A D G,P E I L,P D G J,P B D G,P I L M,P J K Q,P B I L,N B E J,N B I J],[k A A A,k A A G,k A A S,k I D Q,k I E D,k F I A,k I K G,k I Q T,k F Q F,k K Q M]),
  ([P E I L,P F I L,P I L M,P D G J,P B D G,P J K Q,P F J K,P L Q R,P G K L,N G K O,P B I L,N B L Q,N D I J],[k A A A,k A A G,k A A K,k A A L,k B R B,k A J E,k J K A,k G A A,k B R A,k J J Q,k A R B,k D S Q,k E G G,k A E I,k J J R,k M L L,k D S M,k I S K,k I T A,k G I D,k G I S,k K O E,k K J G,k L G O,k I Q Q,k F K Q,k G G A,k E E O]), ([P F I L,P B D G,P D G J,P J K Q,P I L M,N D E G,P B I L,P L Q R,P G K L,N K Q S,N G K O,N B L Q,N D I J,N D I L],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k E F O,k B A A,k G K E,k D I A,k F B J,k B A B,k M A M,k A T R,k D D E,k E I Q,k J J S,k M L M,k K L D,k K L E,k M K G,k D R M,k E G G,k I L E,k I D R,k F Q T,k F I M,k L I D,k I R D]),
  ([N D I L,N B L Q,P J K Q,P I L M,N D I J,P D G J,P G K L,P L Q R,N K Q S,N D E G,P B I L,N G K O,P F G J,N A B D],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k J K A,k D K D,k G K E,k D I A,k E T D,k F B J,k M A M,k B T E,k D D E,k K A I,k K A K,k D O A,k D O F,k I R M,k M L O,k E I B,k L F F,k L F G,k L F E,k D S D,k E I Q,k E L O,k E J L,k I R K,k I S K,k E E M,k G I D,k K F J,k K F O,k K O J,k A R G,k I Q S,k A R T,k F I A,k E G G,k I D O,k J J R]), ([P E I L,P D F J,N B L Q,P J K Q,N F G O,P F G J,N E I J,N D I J,P I L M,P B E I],[k A A K,k A A L,k F I A,k G A A,k A R B,k J L E,k E G G,k D S D,k J J R,k I D O]),
  ([N F I L,P B E I,P G K L,P E G K,N I L Q,N B L Q,P J K Q,P F G J,N E I J,N D I J,P I L M,N K Q S],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k L F G,k J K A,k D K D,k D I A,k F B J,k E I Q,k E L O,k M A M,k I R K,k D D E,k L F F,k E E M,k M L R,k K F J,k K L B,k E Q S]), ([N E I L,N A B F,P J K Q,N B L Q,N D E G,N I L Q,P F I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K L E,k B F A,k K F M,k D M I,k F B J,k E G G,k B F D,k D M J,k B E Q,k D D E,k E L O,k K L D,k J J S,k D R M,k I D R]),
  ([P B D G,P F G J,N A B D,P I L M,P D G J,P J K Q,P L Q R,P G K L,N G K O,P B I L,N B L Q,N D I J,N D E G,N K Q S],[k A A A,k A A G,k A A K,k A A L,k A A S,k D O G,k E F O,k M L Q,k G K E,k J B G,k J D D,k G I E,k G I T,k K Q M,k L I D,k I Q T,k I R E,k M L S,k F I M,k M L T,k G A A,k M L M,k J L E,k E I Q,k A I K,k A T R,k G D I]), ([N G J K,P I L M,P L Q R,P L S T,N A B D,N D E G,N J L Q,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k M G M,k B T F,k D M M,k D A R,k D G M,k E D T,k E J K,k E Q M,k E T T,k E Q B,k E T D,k F B J,k F A Q,k F D O,k M B G,k D A Q,k D A T,k D M D,k B M E,k B T E,k D D E,k E F O,k M K D,k M A J,k E T F,k F A A,k I A K,k M L F,k A B K,k F K D,k F M S,k J J K,k J K A,k K B S,k M L K,k D O G,k G K E,k M L Q,k M M A,k J B G,k J D D,k D O F,k G I E,k G I T,k A Q S,k J S R,k K Q M,k J T L,k L I D,k K L D,k G B K,k G A A,k L B J,k D R O,k J L E,k J S F,k D M O,k F L Q,k G E E,k J J L,k L K S,k A T O,k K J F,k L F F,k L G D,k G D I,k F K Q,k K D J,k E E O,k K O D,k K T O,k E I K,k L T K]),
  ([N B D G,P J K Q,P G J K,P I L M,P G I L,N A B D],[k A A D,k A A G,k A A S,k A B F,k D O D,k D Q O,k K D D,k J A T,k G F S]), ([P D E F,P J K Q,P L Q R,P E J K,P E F M,P M S T,P F L M],[k A A G,k A A K,k G K M,k F S K,k L K S,k K J G]),
  ([P F J K,N D M Q,P G L M,P D F G,P J K Q,N A B D,N G L Q],[k K D A,k L E O,k D M R,k G D A]), ([N F J K,N D G I,P L S T,P E G I,P L Q R,P I K Q,N A B D,P M S T,P F I L,P I L M,N F I J],[k A A D,k A A G,k A A L,k A A M,k A A O,k A A S,k A Q F,k D S J,k D T T,k E I Q,k E S D,k E T D,k A Q G,k A F R,k A T T,k A E G,k I K S,k G D I,k J Q M,k F Q F,k D O A,k F L S,k K Q E,k K D O,k E J D,k L A R,k L T K])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P J K Q,P F I L,N G L Q,P L S T,P L Q R,P M S T,N A B D,P I L M,N D E G,P G J K,N I L Q,N L M Q],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A S,k B R B,k L L O,k D B I,k L M J,k D D L,k E F K,k B R A,k M M D,k D D K,k K G L,k G E I,k G E M,k G O S,k A Q I,k L I A,k L I D,k E G G,k M M G,k M M E,k L E T,k E E J,k M I O,k G M J,k A K T,k E G S,k A J F,k M M F,k G F S]), ([N D G I,N E L Q,P E G I,N K Q R,P D F J,P F J K],[k A A D,k A A M,k A A O,k J L Q,k E J B,k F D K,k K O F,k L R K]),
  ([P D F J,N D G J,P G K L,P L Q R,N K Q R,N I L Q,P B D G,P I L M,P F J K,P K R S,P M S T,N A B D,N D E G,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k J L K,k J L L,k G D R,k J M Q,k B A Q,k E F K,k E T D,k F D K,k J Q O,k L R D,k D O A,k G B B,k D O G,k G B K,k M M J,k L B A,k L B E,k G E F,k K D R,k K D T,k E T F,k L M Q,k J J O,k D S L,k F K D,k I G M]), ([P E F I,P B D J,P D J K,P I L M,P E I L,N D F I,N E F G,P I K Q,P F I L],[k A A G,k A A L,k A A M,k A A R,k A A S,k G G A,k D M I,k J B I,k D O R,k F B T,k G I E,k F I A,k K O R,k I R R,k E I K,k K Q O]),
  ([P D G I,P B D G,P D J K,P I L M,P E I L,N D F I,P F I L,N A B D,P G J K,N D E G,N K Q R,N I L Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k G E I,k A S S,k B R B,k G E M,k D D S,k G A A,k D M I,k F D K,k E T L,k B R A,k G E G,k D M J,k E T F,k D I R,k L L Q,k B B J,k D S L,k E F M,k E I A,k B B G,k A E G,k K F B,k G M Q,k D O K,k F K Q,k G O Q,k M M L,k E E O,k I Q G,k L G Q,k F G Q,k E F T,k I B O,k G G K]), ([N E F I,N B E G,P D J K,N A B D,N D G I,N K Q R,P E G I,P L Q R,P F L M,P E F M,P M S T],[k A A D,k A A G,k A A M,k A A O,k A A S,k D O B,k B D Q,k D S J,k E J B,k D M I,k F D K,k G O S,k A G Q,k D M J,k L R K,k A E G,k D I R,k L G S,k L I E,k B A S,k D T B,k E E O,k E J L,k F O J,k F K Q,k L K S,k K J D,k K J E,k J T Q,k I R Q,k D O K]),
  ([P B D J,P I K O,P E I L,P A D F,N B E G,P D J K,P I L M,P G I L,N D F I,P E F I,P I K Q,P F I L],[k A A D,k A A G,k A A L,k A A M,k A A R,k A A S,k M M L,k D M I,k J B I,k G M J,k F B T,k G I E,k E G S,k K Q O,k I B A,k I R R,k F I A]), ([N G I K,P B D F,P G L M,P K R S,P B D G,P L S T,N D G I,N G L Q,N F L Q,N A B D,P E I L,P A D F,N B E G,P D J K,P I L M,P E F I,P I K Q,P F I L,P B D I],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A S,k D S K,k E J D,k E J E,k A G Q,k B R B,k F M F,k G O E,k G O I,k D D J,k J M J,k F D K,k D E I,k A E G,k B R A,k F D Q,k L S J,k M M Q,k D I Q,k D O K,k J T G,k K D K,k I K J,k L A G,k F Q F,k F L S,k J S T]),
  ([P B D G,P K R S,P L Q R,P L S T,N A B D,P E I L,P D J K,P I L M,P F I L,N K Q R,P M S T,N I M Q,P G J K,N D E G,P G K L,P F J K],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k B R B,k G E M,k J M F,k E F K,k G R F,k D E L,k G A A,k D J T,k D M I,k F D K,k B R A,k B A Q,k G Q M,k M M K,k D J S,k D M J,k D O G,k D M R,k D I R,k G D I,k M M M,k E J B,k E J F,k E J I,k L R K,k G G F,k K G L,k B T Q,k G O S,k M M O,k L I E,k B E T,k D S E,k G O Q,k M M R,k G O T,k K Q E,k L G J,k E I K,k F Q F,k D T L,k L E L,k I K R]), ([P I K Q,P E F I,P D I K,N G J O,P G J K,P I L M,P F I L,N D E F,N I K O,N I K R,N E M Q,N A B D,N D L Q,P D G I],[k A A B,k A A G,k A A M,k A A O,k A A S,k F O D,k K O R,k K B Q,k F B J,k D T R,k E Q F,k L I K,k I J Q,k D T A,k F K E,k G M Q,k J K J,k D T M,k I B L]),
  ([P E F I,P F I L,N A B D,P I L M,P G K L,N K Q R,P D I K,N G J O,P G J K,N D E F,N I K O,N I K R,N E M Q,N D L Q,P D G I],[k A A A,k A A B,k A A D,k A A E,k A A M,k A A R,k M M T,k G O A,k F A J,k L R D,k E R I,k E T F,k L R K,k E I J,k E Q E,k G D G,k G L B,k D M O]), ([P F I L,P E I L,N A B D,P I L M,P G J K,P M S T,P L Q R,P L S T,N K Q R,N D E G,N L M Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B J S,k B R B,k E F K,k F A Q,k G R F,k G A A,k D M I,k F B J,k F B S,k F D K,k B J Q,k G R J,k B R A,k B G K,k D M J,k F B T,k G Q M,k D I R,k M M I,k D I F,k E A F,k E K D,k E O J,k E S E,k F D E,k I G D,k G A M,k M M S,k G F R,k D O B,k D O D,k D O F,k A Q J,k J L M,k J M R,k J Q S,k K B R,k K F B,k G B B,k G B G,k G B I,k F S K,k K O K,k L A B,k J L J,k K E A,k K T Q,k M O A,k K D L,k A O E,k D R F,k E E S,k D M Q,k I J J,k L J B,k F K E,k J K F]),
  ([P G I K,P D G I,P I K Q,P E G I],[k A A G,k A A K,k A A S,k K B K,k K Q E,k G B L,k B M B,k B M A]), ([P E M Q,P D G I,N K Q R,P G J K,N I L Q,P I L M,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k D E T,k D M I,k F D K,k G B I,k G I E,k B L K,k D M J,k J Q R,k J Q T,k B L L,k D I R,k L L O,k D O G,k A K L,k E K D,k J B G,k I S L,k K A L,k D O K]),
  ([N D E M,P D F G,P E I L,P I L M,N B E G,N F J O,N A B D,P F J K,N E M Q,P D G I],[k A A I,k A A R,k J Q R,k J Q O,k E Q I,k D M R,k D S F,k I Q J,k I B A,k F I A]), ([P B D F,P F G I,N B E G,P I L M,P E I L,N F J O,P D F G,P F J K],[k A A B,k I Q J,k G D R,k F I A,k D S F,k I B A])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P F G I,P K R S,P I K Q,N E M S,P F J K,N E L Q,N A B D,N B E G,P I L M,P E I L,N F J O,P D F G,P A F G],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k B J S,k M O G,k I B L,k G A A,k E T D,k B J Q,k D M R,k D O A,k I B R,k J L L,k J M Q,k L B E,k I J J,k K D T,k F K E,k J K J]), ([N F G I,N E M Q,N D E I,N A B D,P G J K,P I L M,P D G I,N G I K],[k A A G,k A A I,k A A L,k A A M,k E Q F,k E Q I,k D M I,k G E I,k F B T,k D O D,k K Q O,k J L M]),
  ([P D G I,P I K Q,N A B D,P I L M,P E I L,N F J O,P L Q R,P M S T,P G J K,N K Q R,N F G J,N D E G,P E F G],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k E F K,k G R F,k G A A,k D M I,k M O D,k M O E,k E S L,k M O J,k G M J,k L L O,k L L Q,k D I F,k E S E,k D T M,k E F M,k E I A,k F D E,k I B R,k G G J,k M O F,k F L S,k L B J,k M O I]), ([P F J K,P B D J,P E I L,N B E G,N E I K,P I L M,N K Q R,N D G I,N G I K,N F I L,N I L Q],[k A A G,k A A M,k A A O,k E D A,k J L Q,k E I M,k E J G,k E R Q,k L F G,k F D K,k A S T,k D L K,k E K D,k G Q E,k I R R,k L I O,k F I A,k D S F,k I B A]),
  ([N G I R,N E M Q,P G J K,N B E G,N K Q R,P E I L,P I L M,N D G I,N G I K,N F I L,N I L Q,N A B D],[k A A G,k A A L,k A A M,k A A O,k E J D,k D M I,k E T D,k F D K,k F B T,k K D O,k K D Q,k K Q O,k D O A,k D O K,k M O L,k E I Q,k E S E,k I Q R,k K Q I]), ([N E M Q,P E I L,N K Q R,P G J K,P I L M,N D G I,N F I L,N I L Q,N A B D,P M S T,P E G I],[k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k E J G,k E R Q,k G R E,k D S J,k E J B,k E R M,k D M I,k E T D,k F D K,k F O K,k G G F,k D L K,k M B A,k F B T,k L R K,k A E E,k G Q E,k B T E,k D I R,k K Q E,k B R I,k E J D,k M O M,k E S A,k K Q O,k L A R,k F L S,k J S O,k J S T,k D O A,k D O K,k M O L,k E I Q,k E S E,k I Q R,k K Q I]),
  ([P E I L,P I L M,N A B D,N K Q R,P G J K,P M S T,P L Q R,N D E G,P L S T,N L M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B J S,k M O B,k E F K,k E S Q,k G R F,k D E L,k G A A,k D M I,k E T D,k F D K,k B J Q,k E I L,k L D E,k B G K,k B Q Q,k D M J,k A O B,k G Q M,k E R I,k B T E,k D I R,k E E J,k L F I,k M O K,k A T A,k D S J,k E J F,k E J I,k M O O,k B M K,k B T Q,k B L J,k F Q F,k G I E,k G I D,k I K L,k J B Q,k J T S,k K A A,k D O A,k D O K,k I R G,k I S L,k E I Q,k E K D,k L E O]), ([P I L M,N A B D,P L Q R,N D E G,P L S T,N J L Q,P Q S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k M G M,k M M B,k E F K,k D M M,k D E L,k E T D,k F D K,k F D O,k M B G,k D M D,k B T E,k D I R,k M K D,k M A J,k M O Q,k D T I,k E G D,k K F L,k K I S,k A F D,k A Q K,k D R K,k E F M,k B T S,k D A F,k E G G,k L M K,k E F Q,k E F S,k B G L,k G Q M,k B I Q,k L L Q,k G K E,k G S O,k L T B,k M A A,k D Q T,k E I L,k L D E,k F L L,k F R D,k F L M,k F J T,k L M A,k K T I,k J E D,k J E M,k F R M,k J S D,k J S I,k D Q A,k D O A,k D O K,k I L R,k G D Q,k I Q R,k I T T,k L K F,k E I Q,k E K D,k K J G,k L E O,k A J R,k K G T,k E B G]),
  ([P A B E,P B D J,P F K Q,P K R S,N A B D,P D J K,P B D F,P D G I,N E F I,P M S T,P E L M,P E F L,P F L M],[k A A B,k A A G,k A A M,k A A O,k A A R,k A A S,k F G Q,k I S L,k F B J,k J B I,k I Q G,k I R O,k I J E,k F I J,k D O F,k F K E,k L A K,k J K F,k K D L]), ([N A B E,P F K Q,P E L M,P G J K,N D E F,N G J O,N E F G,P D G I,N B E I],[k A A B,k A A G,k A A S,k D O R,k D R E,k I B O,k D S L,k J L J,k J M R,k J K M,k I J J,k F K E]),
  ([P B D F,N E M Q,P E L M,P M S T,P G J K,P K R S,N A B D,P D J K,P E F L,N I J O,N I K R,N K Q R,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B T K,k E J B,k E Q E,k E T E,k F B J,k L R D,k B T J,k G B O,k E I A,k G M Q,k L E B,k F S K,k D R E,k E E M,k L I K,k L J A,k G D G,k A O D,k E I J,k E F T,k G O A,k G G K,k M O T,k F G Q,k M O S,k I Q G,k D O K,k D O D,k D O F,k J S T,k J L J,k J M R,k F L S,k I J J,k L A K,k F K E,k K D L,k J K F]), ([N B D F,P G I L,P L Q R,P F G I,N A B D,N K Q R,N G J O,P G J K,N I K R],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k D M O,k D O A,k E T D,k L R D,k G L F,k K D T,k G L B,k D T M,k E T F,k I B L,k I G Q,k J J O,k F K D]),
  ([N A B D,N D E G,P L Q R,P L S T,N J L Q,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k M G M,k M K B,k M O R,k D L L,k D M M,k F D K,k F D O,k E T I,k L R E,k D L K,k M B G,k D M D,k D I R,k M K F,k L R F,k D L D,k M A J,k B T K,k E J B,k E Q E,k L R L,k E K D,k F A A,k B T J,k F D E,k E F M,k L S D,k K F B,k K I M,k M Q B,k M Q A,k B L J,k G B I,k G I D,k J Q S,k I S I,k D O D]), ([N G J O,N A E M,P A B D,P G J K,N D F G,N D G J,N D E G],[k A A B,k A A R,k E I A,k E B A,k E F M,k G M Q,k L E B,k K F B,k I B F,k I K O]),
  ([P F G J,N D E F,N K Q R,N L M Q,P L Q R,P E G I,N I L Q,P G J O],[k A A A,k A A B,k A A G,k A A M,k A A O,k M J M,k D M I,k F D K,k L R E,k D M J,k E K D,k D I R,k J M D,k L G M,k G O Q]), ([P E M Q,P G J K,N K Q R,P L Q R,P A B D,N L M Q,N D E G,P B D F],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k B L K,k A B D,k E F K,k F F K,k D M I,k F D K,k F Q F,k K S E,k K T J,k F Q E,k J Q S,k D M J,k F E I,k F E T,k I G T,k D I R,k E G D,k E I S,k A F J,k G R F,k I K F,k A F E,k I D E,k I B J,k E I L,k E G S,k M Q E,k A L G,k L L Q,k M Q F,k B M F,k E E J,k E D M,k G M J,k L R F])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P G I L,P E F G,P B D F,P I L M,P A B D,P E G I],[k A A D,k G M J,k F O K,k E G S,k I B J]), ([P E F G,P G L M,P M S T,N G L O,P L Q R,P A B D,P B D F,P G J O,P I L M,P E G I],[k A A G,k A A I,k A A K,k A A M,k A A O,k M Q I,k D M I,k F D K,k E Q I,k D M J,k F F Q,k D I R,k E I E,k L L Q,k K G T,k G R F,k F E S,k E G D]),
  ([N F I L,N E F G,P A B D,P G J K],[k A A B,k A A I,k A A K,k L D E,k E L K,k E E J,k F E D]), ([P G J O,P G J K,P E G I,P L Q R,P A B D,P M S T,P B D F,N L M Q,N G I O],[k A A G,k A A I,k A A K,k A A M,k A A O,k B T J,k B T S,k D M I,k F D K,k D M J,k D I R,k L M K,k L R F,k M Q J,k M Q K,k G S O,k L L Q,k M J M,k K G L,k E E J,k F E G]),
  ([P I J O,N D E F,P A E F,P F I L,N F M Q,N L M Q],[k A A E,k A A G,k A A M,k A A O,k E F G,k F D M,k D M I,k F D K,k D L T,k D M J,k F O I,k D I R,k L J J,k L R F,k E E O,k F O D]), ([P G J K,P B D F,N L M Q,P A B D,N D E G,P L Q R,P M S T,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k M Q G,k E F K,k D M I,k F B S,k D M J,k D G G,k K Q G,k M Q L,k E F M,k F O O,k K F B,k K F L,k K G M,k K I M,k I B J,k F E F,k F E R,k G O S,k F F F,k E I A,k J M R,k G M Q,k L D E,k E B A,k I B F,k M Q M,k E F T,k E J B,k F O S,k I D F]),
  ([P D E I,N D E F,P J K Q,P B D F,P A B D,N L M Q,N J L Q,P L Q R,P Q R T,P F G K],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k A O D,k F A Q,k F E R,k F B J,k M B G,k F G A,k F G B,k F G D,k K F J,k D D E,k B R D,k L K F,k E E M,k E F E,k L F L,k L F T,k L G D,k F R M,k F G E,k F G F,k I M E,k E I Q,k J T F,k K F K,k E B F,k I E I]), ([N F I J,P F J K,P J K Q,P I L M,P F I L,P A B D,N D F L,P L Q R,P E I L,N D E F],[k A A G,k A A L,k A A S,k E E O,k B E T,k F O D,k G O Q,k J T F,k E B F,k I E I,k I F A,k K O T,k I K S,k F Q F]),
  ([P F I J,N D E F,P G K L,N G K O,P L Q R,P A B D,P D G I,P J K Q],[k A A A,k A A G,k F Q M,k L G O,k I D I,k G O Q,k E B B,k J M B]), ([P F I L,N F I J,P I L M,P J K Q,P A B D,P L Q R,P E I L,N D E F,P B D F],[k A A L,k B Q G,k B R B,k F G E,k B R A,k E I Q,k F G F,k M Q R]),
  ([N D E F,P B D F,P A B D,P J K Q,P L Q R,N G K O,P D G I,N L M Q,N J L Q,P Q R T,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k M Q Q,k L R E,k F A Q,k A B A,k E G D,k M Q S,k F I A,k G R F,k M Q T,k E I L,k L F G,k I D E,k E I Q,k F O S,k I Q S]), ([N F I J,P F I M,P A B D,P J K Q,N E L Q,N E F M,N L M Q,N B F I],[k A A G,k A A K,k A A L,k A A S,k I R D,k E G G,k K J M,k K M S,k F Q T,k F F F,k A F T,k J S G,k I F A,k E B F]),
  ([P B D F,P A B D,P L Q R,N L M Q,P Q R T,N J L Q,N K Q R,N D E G,P M S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k A B D,k M Q O,k D A R,k E J K,k E Q M,k F A A,k D A Q,k B A R,k F F R,k L R E,k E I B,k D E L,k M R A,k F E D,k F E F,k F E G,k F E I,k E L K,k E L L,k K F D,k K S D,k F I M,k M R B,k F Q L,k L G O,k L I D,k I D G,k F Q S,k F Q T,k E G D,k I I D,k I L I,k J S G,k I E M,k E B F]), ([P F I J,P A B D,N K Q R,P L Q R,N D E G,N B D F,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A R,k G I J,k G L I,k L D F,k B M G,k E F K,k F A Q,k A G M,k G S O,k B M I,k I Q F,k M Q F,k A K O,k D A Q,k E D B,k A I G,k E A T,k E B A,k M Q S,k F A A,k J M R,k K I M,k F F F]),
  ([P I L M,N I L S,P D F I,P E F I,P E G I,P Q S T,N B D F,P L Q R,P F J K,P G J K,P A B D,P D I L,P F I L,P E I M],[k A A B,k A A G,k A A K,k A A M,k A A O,k F G L,k F M F,k G L J,k J Q M,k K I I,k D M M,k F D K,k F F L,k F F F,k M B G,k L B J,k J M Q,k J M R,k D I R,k J S A,k D S F,k L I Q,k G Q J,k L E I,k A T A,k A J A,k E B A,k L G I,k L L Q,k D S B,k G L D]), ([P F I L,P G J K,P A B D,P D F I,P E F I,P E G I,P Q S T,N B D F,P L Q R,P F J K,P E F L,P D F L,P L S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k B F A,k B A A,k G L K,k M G M,k G L I,k D M M,k F D K,k F E R,k L S L,k M B G,k E G F,k D I R,k M R F,k L R F,k B Q M,k E F T,k B Q K,k K I O,k E A M,k F F F,k J M Q])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N D E L,P D F G,P M S T,P L Q R,N L M S,P K R S,N F I L,N G L Q,N B D F,P G K L,P F J K],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k J M M,k J M Q,k E R M,k A G J,k F D K,k D M R,k E A M,k M B A,k E B I,k L I I,k D I R,k L O R,k L E Q,k L F I,k K G T,k G R F,k F E S,k E G D]), ([N J K Q,N D E G,P A B D,P L Q R,N L M S,N B D F,P Q S T,P L S T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k M G M,k E F K,k F A S,k F D Q,k D M M,k M A J,k A G J,k F D K,k M B G,k D I F,k E E B,k E K D,k E S E,k F A A,k M R E,k D I R,k F D E,k I S B,k I S D,k J A I,k J M F,k E A K,k E B K,k G Q M,k M R G,k L D E,k E A I,k M R I,k F F F,k B G A,k K I J,k L G G,k E B O]),
  ([P D E L,N F I L,P G K L,P J K Q,N D E G,P I L M,N K Q S,N I M O,P L Q R,P A B D],[k A A A,k A A D,k A A G,k A A K,k A A L,k E F K,k G L A,k A I B,k F F F,k I G I,k I I E,k D I A,k K O J,k F G M,k B J Q,k K I L,k F K D,k F R K,k K B S,k E D G,k L L O,k L L R,k E Q M,k E F O,k M L S]), ([N I L Q,P D G I,P A B D,N G K O,P F G J,P I L M,P E G K,N K Q R,N D E L,N B D F,N F I L,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k J M S,k F A Q,k D M I,k F B J,k D M J,k D D E,k L F F,k E A J,k J M M,k E D K,k E Q S,k I Q O,k K L B,k F G L,k A R I,k K A J,k J L E,k E B B,k F O S,k I D F]),
  ([N G J K,N F I L,N K Q S,P J K Q,P L Q R,P A B D,P Q R T,N K Q R,N B D F,N L M Q,N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E R K,k D D F,k F A Q,k B R E,k A B A,k D A R,k E J K,k E Q M,k F B J,k M B G,k D E L,k I A M,k B R D,k D A Q,k B A R,k D D E,k M R K,k E A Q,k E F O,k M R L,k F R K,k G R F,k M A A,k A G F,k E D F,k I F S,k F I E,k E B B,k K T I,k J S E,k J S G,k E Q S,k E B F,k J M M,k I I F,k E A J,k B A I,k L F T]), ([P I L Q,P G L M,P L Q R,P A B D,P J K Q,N D E L,P M S T,P G J K,N D E G,P Q R T],[k A A D,k A A G,k A A I,k A A K,k A A S,k G R G,k G T K,k M A A,k E F K,k L T B,k A B A,k E D F,k B T T,k G Q I,k F I E,k B T S,k L L T,k K T J,k E F Q,k F R M,k M I T,k I M F]),
  ([N F I L,N D E G,P A B D,P J K Q,P L Q R,P M S T,N B D F,P Q R T,N L M Q,N K Q S,N K Q R],[k A A E,k A A I,k A A L,k E R K,k M R M,k E S Q,k F A Q,k D I A,k D E L,k L M J,k M R K,k M R O,k L F J,k L L O,k E A O,k M J A]), ([N D E G,P L Q R,P Q S T,P L S T,N J L Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k M G M,k M K B,k M Q D,k D M M,k F D O,k D M D,k M K F,k M A J,k M R D,k A G J,k M R E,k M R J,k E A K,k E B K,k I A K,k L R E,k M R Q,k B A B,k J Q M,k K I I,k B A A,k F F L,k F F F,k F G L,k L B J,k J M S,k J S G,k A J G,k E B F]),
  ([P A B D,P F I L,N L M Q,P D E G],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k F E J,k F E K,k F E M,k I B K,k D M I,k F D K,k E M B,k E M F,k E M K,k D M J,k F Q J,k D I R,k B M G,k L R F,k F Q G,k K G Q,k E K Q,k E E O,k F E B]), ([N B D F,N D G L,P B D G,P M S T,P L Q R,P F I L,P I L M,N A B D],[k A A G,k A A M,k A A O,k D M Q,k D O A,k D M I,k E T D,k J R B,k D M J,k G E T,k B T E,k L Q O,k J T S]),
  ([P E F I,N E G L,P Q R T,P D E G,P L Q R,N E F J,P F I L,P I L M],[k A A G,k A A K,k A A M,k A A O,k B F D,k F O D,k K G Q,k F D K,k M B G,k B E E,k D T D,k F T Q,k D I R,k L Q O,k L E Q]), ([N D E F,N E F I,N E F J,P D E G],[k A A D,k E E O,k A M R,k B M G,k J L D]),
  ([P F I J,N E G L,N K Q R,P I L M,P L Q R,N A B D,N D E K,N D G L,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k G I J,k L D D,k D M I,k F D K,k I Q K,k G S D,k D M J,k F B T,k E M B,k E M F,k D I R,k K K F,k K A A,k L G Q,k L I E,k D R R,k D O K,k G I S,k F Q T,k I T B,k I L J,k E K D,k I F G,k K K D,k E G G]), ([N G L Q,P G I L,P I L M,P F I L,P D E G,N F I J,P A D F,P G L M,N D E K,N E G L,P J K Q,P F J K],[k A A D,k A A K,k A A L,k K K D,k L E O,k D I A,k E G G,k F M B,k K K F,k I R D,k E G S,k D R R,k F I M,k G I F,k I B B]),
  ([P J K Q,P A D F,P L Q R,P Q R T,P I L M,P F I L,P D E G,N F I J,P G L M,N D E K,N E G L,P F J K,P G J K],[k A A B,k A A D,k A A G,k A A K,k A A L,k B R B,k G S Q,k K F E,k B R A,k L L O,k M S A,k M S E,k E E O,k G J J,k G S D,k L R A,k F S K,k A L T,k B M J,k I R F,k E G S,k E G G,k F M E,k K J G,k L J S]), ([P G L Q,P B D I,N I L Q,P I L M,N A B D,P M S T,P D J K,P A J K,P L Q R],[k A A B,k A A G,k A A M,k A A O,k G J J,k L Q O,k D M I,k F D K,k I G F,k I T G,k D M J,k F J L,k D O K,k D I R,k J D O,k K A L])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F G L,P G I L,P B D J,P K R S,P L S T,P I L M,P D J K,N E F I,P D E F,P A D E,N G L Q,P I K Q,P E J K],[k A A G,k A A M,k E L B,k L E L,k D J T,k D M I,k I B I,k E L G,k D J S,k F J F,k L M M,k I S A]), ([P G I L,P D J K,P B D J,P I L M,P F I L,P D E G,P A D E,N F L Q,P I K Q,P A D F,P G L M,P K R S,P L S T,N E F I,P D E F,N G L Q,P E J K],[k A A D,k A A G,k A A M,k A E F,k M S I,k D J T,k D M I,k F M L,k F K G,k D J S,k E K Q,k G I F,k L G J,k I B B,k E J D,k F I M,k L G R,k I R T]),
  ([N D E L,P I L M,P D E G,P F I L,P L S T,P L Q R,N A B D,P M S T,P Q R T,N L M O,P D K L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A Q M,k A Q Q,k G S M,k G S Q,k A S I,k J M S,k A G R,k F D K,k M B G,k E J O,k M A J,k D O G,k M R T,k D I R,k M S D,k G D I,k A T R,k D S E,k E I J,k J L F,k E I Q,k L R K,k E M K,k K F E,k M S F,k M S A,k D I F,k E A F,k E K D,k E O J,k E E O,k F D E,k I G G,k M S G,k A O M,k K A A,k D O K,k I T B,k G I S,k M S J,k B M M,k E M F,k L L Q,k A T L,k I Q K,k E I A,k F I M,k G I I,k I B B]), ([N G I L,N D F I,N K Q R,N I L Q,P D E G,P I L M,P F I L,N E F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k E J G,k E M G,k E T M,k F D K,k A Q E,k A S S,k I Q K,k D L K,k G A A,k F I M,k G I J,k G I M,k J L F,k K Q T,k L M R,k E M K,k E I A,k L L O,k G I I,k E O J,k I B B,k G A M,k D R Q]),
  ([P E J K,P A D F,P I L M,P F I L,P D E G,P L Q R,P L S T,P D E F,N G L Q,N A B D,N K Q R],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k F M F,k G K J,k G S O,k G A M,k D M I,k F D K,k M S L,k D M J,k B T R,k F T B,k D I R,k B T Q,k E M B,k F T K,k L R K,k K K D,k K K E,k D I F,k E K D,k A S F,k D R Q,k F D E,k A S E,k D O K,k I T B,k M S J,k G I S]), ([N F I J,P D E F,P F I L,N G L Q,N D M Q,N A B D,N K Q R,P D E G,P L Q R,P L S T,P I L M],[k A A D,k A A G,k A A K,k A A L,k B Q G,k G K J,k G S O,k A G M,k F S I,k G D I,k E L O,k D S E,k J L F,k M S L,k M S M,k E M K,k B T R,k E G G,k E O J,k B T Q,k I R D,k M M F,k A L G,k F I M,k E G S,k G I S,k G I F,k L G L,k D Q G]),
  ([P D E F,N G L Q,P I L M,P L Q R,N A B D,P D E G,P E K L,P F I L,N K Q R,N D M Q,P L S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k G K J,k M S O,k G S O,k D E L,k A G R,k D M I,k F D K,k G I J,k G L I,k D M J,k I Q K,k M S L,k D I R,k E M B,k E M I,k G E I,k L G Q,k L I E,k B T Q,k D S J,k G I S,k F Q T,k F T K,k I S S,k I L G,k M S D]), ([N G L Q,N K Q R,P Q R T,P D E G,P L Q R,P F I L,P I L M,N L M Q,P D E L,P L S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k M R S,k E O Q,k D E L,k A I B,k F D K,k M B G,k G F R,k D I R,k B D J,k M S Q,k A O O,k A O S,k G L O,k B F A,k G A A,k A Q E,k B A R,k E J B,k E J I,k B A Q,k L G Q,k B T Q,k A R B,k E E O,k F T K,k E G G,k M S A,k K K D,k K F E,k E S E]),
  ([P I L M,P F I L,P L Q R,P Q R T,P M S T,P D E G,N L M Q,N J L Q,P L S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k G S Q,k G S M,k M R S,k D D F,k E K J,k E O Q,k D E O,k A G R,k M A J,k B Q I,k M S K,k G B B,k M S R,k B I T,k D B A,k D B J,k F T L,k G E R,k G J J,k G S D,k B I L,k J O D,k M R T,k I T E,k L D D,k E M K,k D O G,k G D I,k I T F,k D S E,k E I Q,k M S F,k E A F,k E K D,k M S G]), ([N I L M,P D E G,N L M Q],[k A A D,k A A G,k A A K,k A A M,k A A O,k E T I,k D M I,k F D K,k F T B,k D M J,k E M B,k D I R,k L R F]),
  ([N J K Q,P G I L,P I L M,P E F I,N F J O,P M S T,P L Q R,P D E G,N F I J],[k A A B,k A A E,k A A G,k A A K,k B T R,k G T I,k G K O,k B T Q,k M A J,k B D M,k F T K,k E O J,k E S E,k G A M,k K F E,k B F Q,k E F A,k B F O,k I Q L,k D R Q,k F J F,k I B I]), ([N G L Q,P G J K,P J K Q,P I L M,P G I L,N D E F,N E G L],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k K K D,k D M I,k E T D,k E G G,k D M J,k I R F,k B T E,k F J F,k K K B,k D R I,k I D T,k I F G,k J K T,k I J R,k F K E]),
  ([P G I L,N L M Q,P M S T,P L Q R,P D E G,P Q R T,N F I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k M S T,k G T K,k B M L,k L D F,k B T G,k E L K,k A G R,k F T B,k E T D,k F D K,k M B G,k E R B,k B O K,k F T I,k G E I,k D T F,k B T E,k D I R,k F T K,k E Q M,k B G I,k L F I,k M T A,k L F G,k E I Q,k E L O,k J L G,k M T B,k G J J,k L Q O,k L R A,k A L T,k F O R,k F T S,k D Q O,k I R F,k I R G,k K S L,k F J L,k E G G,k K K K,k K L E,k K M S,k F R F,k J D L,k I L O,k J S D,k J S G,k D O A,k E B F,k I E M]), ([N D E F,N E G L,P F K L,N G I L,P J K Q,N G L Q,P L Q R,P D E G,N F L O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E F E,k I A I,k E M F,k D I A,k D M I,k E T D,k B E E,k F E J,k D M J,k L E R,k B T E,k E F B,k K K B,k K K A,k A Q D,k D R I,k E I R,k A Q B,k I D D,k D O A,k F J M,k I T Q,k I R L,k F J Q,k E M K,k L L O]),
  ([P G J K,P G L M,P F G L,P D E J,N G I M,P J K Q,N F L Q],[k A A G,k A A K,k A A S,k L L T,k L G L,k G K G,k I R B,k J E Q]), ([N E G L,P G K Q,N F I L,P L Q R,P D E G,P J K Q,P Q R T,P F K L,N G I L,N L M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k E M Q,k D D F,k B R E,k B T T,k E L K,k E M F,k E Q I,k B R D,k B T S,k F T D,k F T F,k L Q D,k K K D,k M T E,k E G G,k A G M,k F R Q,k F S F,k E L A,k L K F,k G D A,k M T F,k D A R,k E M K,k D A Q,k I R L,k E I B,k A M G,k L F E,k G K E])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P J K Q,P D E G,N F I L,N L M Q,P L Q R,P Q R T,N G I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k E R K,k I A J,k E S Q,k F A Q,k E J F,k E M F,k E Q I,k D I A,k E T D,k M B G,k D E O,k F T J,k A Q E,k B T E,k E M O,k G A A,k M T G,k F T K,k I T J,k L M J,k L M L,k G K E,k E M K,k K K T,k L F E,k I R L,k E K S,k F J M,k F R Q,k I D D,k D R I]), ([N G J K,N L M O,P M S T,P D E G,N J K Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k E M L,k F A A,k D D F,k F T I,k I R L,k M A J,k F A E,k G J S]),
  ([P E G L,N E I L,P F G I,N J K Q,N F I L,N L M Q,P M S T,P L Q R,P D E G],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k E O B,k F T K,k I T J,k D M I,k D M F,k F D K,k D E O,k G K D,k G K E,k D M J,k G K B,k M T J,k M A J,k D I R,k L O B,k L D E,k E S E,k L F I,k E K R,k K F K,k F R Q,k E F A]), ([P L Q R,N J L Q,P L S T,P Q S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k M G M,k M R R,k D M M,k F D K,k F D O,k M S T,k M B G,k D M D,k D E O,k D I R,k M S S,k M T D,k E J F,k E M F,k E Q I,k M T I,k A Q E,k F E J,k F T F,k F T G,k M T J,k G A A,k L Q D,k L D E,k M T K,k E M Q,k K K E,k L Q R,k M A J,k E K D,k E O J,k E S E,k G A M,k K F E,k A S F,k D R Q,k A S E,k I D D,k D O K,k I T T,k F J Q,k L F I,k L L Q,k E F A,k E K R,k F K F]),
  ([N E G I,P L Q S,P Q S T,N L Q R],[k A A D,k A A I,k A A M,k A A O,k E M B,k E M F,k F D K,k G T L,k L R R]), ([P D E F,N I J O,P E F L,P F I L],[k A A A,k A A K,k A A R,k F S B,k F S K,k E L E,k L E D]),
  ([P G I L,P G J K,P L Q S,P Q S T,N L Q R],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k G T L,k M T M,k E T D,k F B J,k F D K,k E R O,k B G O,k F T B,k L R R,k G Q O,k E Q E,k L O E,k E F M,k K F B,k K I M,k G O R,k M T O,k L J F,k E E M,k G M Q,k D T M,k E I A,k I G S,k G B O,k J M K,k F M T,k F F F,k K E K,k D O A]), ([N D E F,N E F J,P L Q S,P Q S T,N L Q R,N F L O],[k A A M,k A A O,k E F A,k E F E,k F D K,k G O R,k L J G]),
  ([N J K Q,N L Q R,P L Q S,P Q S T],[k A A A,k A A B,k A A I,k A A K,k D L J,k I A A,k D J I,k E S E,k F A A,k M T Q,k E T L,k G K F,k G R I,k G S R,k K F K,k B R E,k E L K,k B R D,k M T R,k F S G,k I T I,k L L A,k E L T]), ([P D E F,N L Q R,P L Q S,P Q S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A S,k M T M,k M T S,k D D F,k D K T,k I A O,k D L A,k E S K,k L R E,k F S I,k E L O,k L G F,k F S K,k E L T,k L L A,k L L F,k F S G,k F S R,k E L K,k K G L,k G S R,k E T L]),
  ([P I L Q,N L Q R,P L Q S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k D F I,k F R L,k G K F,k G R I,k G S R,k G T L,k L T T,k M A B,k M T S,k M T T,k D D F,k F B J,k D K T,k D F G,k D Q T,k B K A,k E G D,k B R E,k B T T,k E Q I,k I A O,k D L A,k F K A,k B J T,k G A G,k B R D,k B T S,k E O M,k E S K,k F A G,k E F E,k M T R,k I T K,k G O R,k I I I,k K F K,k E G G,k L J F,k D T T,k K L Q,k K M S,k D T A,k A M O,k F R M,k G M O,k K F I,k J E D,k L Q E,k A F Q,k E Q M,k D R T,k K K K,k L M J,k I M A,k I M G,k E F Q,k E R E,k G Q O]), ([P L Q S,P L S T,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A S,k D D F,k F D K,k I A O,k M T L,k D K T,k M T S,k O A A,k D L A,k E O F,k E T L,k L R R,k L R E,k E A A,k G A A,k I K T,k E F T,k F Q F,k K Q M]),
  ([P J K Q,N I J O,P G I L,P E I L,N L M Q],[k A A A,k A A D,k A A G,k A A K,k A A S,k L R E,k E A A,k G A A,k I K T,k E F T,k F Q F,k K Q M]), ([P D E L,P A D E,P E L M,P E L Q],[k A A G,k A A K,k A A S,k I J J,k J K B,k F K E]),
  ([P F G O,P K R S,P D J K,P M S T,P G I L,N I J O,P G J K,P D I L,N D E F,N I K R,N L Q R,N K Q R,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A M,k A A O,k A A R,k D K S,k J M D,k B T K,k E J B,k F B K,k F B J,k J O M,k B T J,k L I K,k L J D,k L J F,k B O R,k B G A,k B G E,k G M Q,k B G D,k D R E,k O A E,k A R F,k J M O,k J M R,k E F T,k E I J,k D S L,k E B A,k G G K,k G O A,k I B O,k I Q G,k F G Q]), ([N I L Q,N D E F,P M S T,N L Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k E J T,k E O G,k E T M,k L R I,k D L L,k E T D,k F D K,k L R D,k M B B,k M A K,k L R Q,k L R R,k F D E,k B T K,k E M B,k E Q E,k O A D,k L S E,k B T J,k F T B,k E K D,k F A A,k E F M,k O A F,k K I M,k E E M,k G M I,k G M Q,k E T F,k D T M,k E I A,k I G Q,k G B O,k J M K,k F F F,k J F J,k D O A,k I B L,k A D T,k K D T,k F K E,k J K J])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N E F J,P D E L,P E F Q,P E F M,N L Q R,N L M Q,N D E F],[k A A M,k A A O,k D K S,k D R G,k E F A,k F D K,k L J E,k L J G,k B G A,k B G D,k O A E]), ([P E L Q,P G I L,P I L M,N E I J,N D E F,P B D G,P M S T,P E L M,P D E L],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k O A E,k G A T,k J D L,k J K B,k E T D,k D R I,k D R O,k D J E,k F K E,k G A A,k F D T,k A D O,k K Q R,k D Q O,k G J D]),
  ([P G I L,P E L M,P D E L,P I L Q,N D E F,N L Q R,P M S T,P E F J,N E M Q,N F M Q,N L M Q],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k K Q F,k D F A,k L M I,k F F F,k E T D,k B G J,k E B T,k E F K,k B G I,k A G O,k F T K,k O A J,k K F E,k K R E,k E I Q,k A Q D,k D R I,k A Q B,k I J J,k D O A,k F K E,k I R G,k J K S]), ([P D E G,P J K Q,N I M Q,N B I J,P E G I],[k A A K,k A A L,k F T D,k I R L,k L L T,k E M K]),
  ([P A D E,P E G I,P D E L,N L Q R,P G K L,N K Q R,N D E F,P E F J,P I L Q,P E F Q,P E L M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k I J J,k I M B,k O A E,k F F F,k F D A,k E T D,k F B J,k F D K,k F K E,k F R M,k B G D,k B K B,k K R E,k K R F,k L J F,k B K D,k A Q D,k E E M,k K F K,k A Q B,k A Q S,k K F J,k E S E,k D O A,k D O F,k J L A,k O A L,k A Q O,k J K I,k L O E,k L O F,k E F M,k E I B,k K F L,k I R M,k E Q M]), ([P J K Q,N G K O,P E F O,N A D E,N L M O,P G K L,P E F G,P E I M,P I L M,N E M Q,P E G J],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k K Q I,k K Q M,k D D F,k I A I,k E T D,k E Q M,k D R O,k D J Q,k G A A,k G A F,k D J D,k K F I,k K F J,k F D T,k F A E,k D T O,k L S S,k I E F,k K R A,k G A O]),
  ([N D E G,P F G I,N A D E,P I L Q,N F I L,P E F J,N K Q R,P E F O,N L M O,P G K L,P E F G,P E I M,P I L M,N E M Q],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k D R K,k D R L,k I B D,k A A T,k D M I,k F B J,k F D K,k A B Q,k D M J,k F B T,k D D E,k D I R,k K Q K,k K O Q,k K Q J,k O A O,k D Q J,k E S E,k F A A,k K F K,k G I I,k G A A,k D T M,k I B R]), ([P E L M,N E M Q,P G K L,N L M O,N K Q R,P I L Q,N D E F,P D E L,N L Q R,P E F Q,P M S T,N F M Q,N L M Q],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k J O I,k G K T,k D F A,k D F E,k J E D,k D M I,k E T D,k O A I,k M B A,k G K G,k F B T,k O A K,k B T E,k E J F,k E M F,k E Q I,k O A M,k D R E,k D R F,k D R I,k K O S,k K L K,k O A Q,k A Q E,k F T D,k G A A,k L M B,k K F K,k E S E,k L L T,k O A O,k E M K]),
  ([P E G I,P G J K,P F K L,P D F K,P J K Q,P I L M,N D F O,P D E G],[k A A G,k A A K,k A A S,k F E J,k F T D,k D O A,k L L T,k I T Q,k G K G,k A M M]), ([P G I L,P B G I,P I L Q,P I L M,P A G I],[k A A G,k A A S,k J K S,k I J R,k F K E]),
  ([P G J K,P D E J,P F K L,P D F K,P J K Q,P I L M,N D F O,P E G I,N E I L],[k A A B,k O A S,k K F L,k A Q K]), ([P D E L,P I L Q,P F K L,N L M Q,N K Q R,P G K L,N D E F,N L M O,N L Q R,P M S T,N L M R,P L S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D F A,k A O S,k D J E,k G B G,k D M I,k E T D,k F B J,k F D K,k F D T,k L A D,k D M J,k K T R,k B T E,k D D E,k D I R,k B S K,k B S O,k B S T,k E F I,k E F J,k O A I,k O A R,k K Q A,k B G A,k K I J,k K M M,k K M R,k B R S,k L G D,k E S E,k A Q D,k D R I,k E F B,k E E M,k K M S,k A Q B,k K M L,k K F J,k E G G,k E I R,k E Q S,k I F G,k I R F,k K M O,k O A T,k E M F,k O B A,k D A R,k E M K,k D A Q,k E F O,k I D D,k I R L,k F J M]),
  ([P D E G,N G L O,N D E L,P E G J],[k A A A,k A A B,k A A D,k A A K,k A Q M,k B G J,k I R L,k J R Q,k F J M,k B I S,k I D D,k D R T]), ([P B I J,N E I L,P G K L,N D E F,N K Q S,P E G K,P E F M,P A D E,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k G J Q,k J L A,k G J M,k E G D,k D I A,k F B J,k J F B,k F K E,k M A L,k G K G,k I J I,k D D E,k B F F,k K L L,k L F L,k E Q S,k E E M,k K F J]),
  ([P E I M,P J L Q,N B D F,P F G J,P A F G,P D E I,P B E I,P M S T,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A S,k G G S,k F L K,k I J I,k D D F,k F E S,k E T D,k L S A,k F K E,k D O A,k I D M,k F D T,k J K L,k L S S,k K E I]), ([P D F O,P A F G,P F G J,N A I M,P J L M,N B I M,N E M Q,N J L R],[k A A G,k A A K,k A A M,k A A O,k D M I,k E T D,k D M J,k K E I,k B T E,k J E K,k J S O,k I D M,k I L Q])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P E F G,N B I J,P D G J,P F G J,P A D E,P Q R T,P E G K,P M S T,N G K O,N L Q R,N L M O,N K Q R,N E I L,P G K L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A A S,k E O A,k K F I,k K F J,k E D F,k E G D,k D G M,k D D I,k D J Q,k F A E,k F A G,k D T O,k E I B,k E Q S,k I A Q,k D J D,k I E E,k I R M,k K M I,k F D T,k O B F,k K L L,k F J S,k F R M,k M A D,k J E B,k A G I,k F L M,k E G G,k E G J,k K T J,k I I J,k K T E,k O B G,k D O A,k I F K,k I L Q,k E B B,k J S Q]), ([P A B D,N E I L,N E M Q,P J K Q,P E F L,P F L M,P F G O,N L Q R,P L R T,P E J M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k E G D,k F F D,k F B J,k F E S,k F E T,k E G G,k B L A,k K L Q,k K T F,k F R M,k L I T,k I L Q,k I M E,k J S K,k J S S,k E I Q,k E B F,k K F K,k I E I]),
  ([N B I M,N A B D,P D G J,N E I L,N F L R,P F L M,P B D F,P F J M,P E F L],[k A A B,k A A L,k A A M,k A A O,k J E G,k J E F,k J E L,k F B J,k E I Q,k K D M,k K F K,k D O F,k I Q Q]), ([N E I L,P A D E,P M S T,P D G J,P J K Q,N L Q R,P L S T,N L M Q,N D E G,N D E F,P F G J,P Q R T,N G K O,N L M O,N K Q R,P G K L,N K Q S,N D E L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k E F O,k D D L,k B K A,k D E M,k E G D,k D L R,k F B J,k M B G,k D D I,k B J T,k A O D,k D L S,k D D E,k I A Q,k J R M,k B R D,k B R K,k E F E,k E F F,k B F A,k O B E,k O B I,k A M S,k E E M,k L G B,k L G D,k L I M,k L J F,k B F M,k D F L,k D F O,k F L M,k K S R,k K T J,k O B J,k D M O,k O B K,k G K G,k K L J,k B K L,k I J I,k L S T,k F K E,k L I T,k J K G,k J K O,k J K E,k K D M,k E I Q,k D O F,k K F K,k I Q Q]),
  ([N F I L,N E I J,P M S T,P E I L,P F I M,P B D F,P F G O],[k A A A,k A A B,k A A I,k A A M,k A A O,k E I L,k F B J,k G D L,k J B B,k L I M,k L S A,k F D T,k G G O,k L B G,k D Q D,k F I J]), ([N E M Q,P B D F,P D G J,N D E F,P E I L,P I L M,P I L Q,P M S T,N A B D,P F G O,P J K Q],[k A A A,k A A G,k A A I,k A A M,k A A O,k A A S,k B J S,k G R E,k K Q M,k D F E,k F B J,k G R J,k M B A,k D D E,k L F L,k O B M,k K O S,k E E O,k L I D,k B G F,k G I T,k J R T,k J D F,k D O F,k I Q T]),
  ([N B D G,P F I L,P J K Q,P E L M,N D F L,N D I L,N D E F,P G K L,N A B D,N G K O],[k A A A,k A A E,k A A G,k A A M,k A A O,k A A S,k D O E,k D O F,k I A I,k F B J,k J M B,k D J Q,k K E D,k B F T,k D J D,k G O S,k F D T,k L I D,k G O G,k E E O]), ([N E F G,N A B D,P D G J,P E L M,N D E F,P G K L,P J K Q,N G K O,P E I L,P B D I,P I L Q,P M S T,N L M Q,N D E G],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k E E M,k B J O,k D F A,k A M S,k D J B,k G R F,k D I A,k F B J,k G R J,k D M O,k D K S,k M A I,k O B O,k L J D,k D D E,k G I E,k L F L,k A K G,k J B D,k J B G,k J B B,k E I L,k J B O,k O B Q,k I Q T,k I R E,k K G O,k L I D,k G O S]),
  ([P F I L,P B F I,P E F I,P I L M,P I L Q],[k A A G,k A A S,k J B O,k K O S,k G I E]), ([P E M Q,P D F I,N G K O,P F G J,N A B D,N L M O,N K Q R,P D G J,P B D G,P G K L,P B D J,P I L M,P E I L,P E L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k B J S,k D D F,k B M I,k E T D,k D J Q,k F Q F,k G I E,k G R J,k D J D,k A K G,k A K L,k J B I,k F D T,k I Q T,k I S J,k I S K,k D S Q,k G R A,k F A E,k E J L,k I K M,k K E I,k D O A,k I Q J,k J B B,k E I B,k L F K]),
  ([P B D G,P E F G,P E I L,P I L Q,P D G J,P F G J,P I L M,P J K Q,P E F J,N G K O,N A B D,N L M O,N K Q R,P G K L,P E L M,P E F I,P B G J],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k A J E,k G O B,k G A A,k D M I,k F B J,k I R E,k D M J,k O B S,k D D E,k E I L,k O B T,k K O Q,k K O T,k K Q M,k E I Q,k I Q T,k J L E,k J K Q,k D S D,k F K E,k I E R,k I J L]), ([N E M Q,P D G O,P F G J,N D E I,P E F G,P J K Q],[k A A A,k A A G,k A A M,k A A O,k K Q M,k D M I,k F B J,k J L E,k D M J,k D D E,k K O Q,k A T O,k A T Q]),
  ([P B D F,P D G O,N I M Q,N B E M,P D F I,N B E Q],[k A A G,k A A M,k A A O,k J B B,k D M I,k E T D,k F B J,k D M J,k B T E,k D D E,k J J I,k L F L,k A T O]), ([N A B D,P E I L,N G K O,N L M O,P G K L,N D E L,P Q S T,P J K Q,P F G J,P I L Q,P D G J,N K Q R,P B G J,P E G J,N D E F,N L M Q,N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A S,k A R I,k E G Q,k D F A,k D D F,k J M S,k B G J,k D J B,k F D O,k D M M,k F B J,k B J O,k D O G,k D J G,k D M D,k M B G,k G R J,k F D T,k O B R,k D D E,k B D L,k B D S,k O D A,k D O F,k K A S,k O D B,k G F I,k B M B,k G I E,k L S S,k B M A,k J B G,k K E J,k D S O,k K E D,k I I K,k G O G,k F I K,k E I L,k O D D,k D M O,k J M L,k J M M,k F A E,k D T O,k J B J,k I D M]),
  ([N B D F,N A E M,P A B D,N D E S,N I M Q,P I L Q,N D F G,N F M Q,N F I J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D E Q,k E A J,k E A S,k E A K,k I J S,k D M I,k F B J,k D M A,k J Q M,k D M J,k D L T,k L I M,k D D E,k I A E,k L F L,k D J D,k B A D,k F D T,k I K B,k K E L,k E B E]), ([P E M Q,P A B D,P I L M,P J K Q,P I L Q,P G K L,N D E L,P E L M,P F G J,N G K O,N K Q S,N D E F,P D G J,P E I L,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k B J O,k J M S,k B A R,k F Q F,k L D A,k G R J,k A F K,k F F O,k I D F,k E B B,k J M B,k M I I,k B F T,k J M M,k G O S,k L I D,k O D F,k I D E,k I J T,k E I L,k J T M,k I K S,k E B F,k I F A])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P B D F,N I M Q,P J K Q,P A B D,P D F I,N B E I,N E I J],[k A A L,k F G A,k I Q S,k L F M,k E I Q]), ([P E I L,N G K O,P J K Q,P I L Q,N D E F,P G K L,N L Q R,P D G J,P F G J,N D E L,N K Q S,N L M O,P Q S T,N K Q R,P B G J,P E G J,N L M Q,N D E G],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k A R I,k E G Q,k D F A,k D K S,k O D E,k D M M,k D F E,k F B J,k B J O,k D J E,k A B A,k O D G,k G R J,k F D T,k F I A,k K Q M,k I Q T,k J L E,k E B B,k J M B,k B F T,k K Q D,k G O S,k L I D,k E E O,k K O S,k E I L,k O D I,k E A J,k E A Q,k L I M,k L J F,k L B G,k J S M,k F F L]),
  ([N G J K,P J K Q,P L S T,N D E F,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A S,k O A B,k I A K,k D M M,k I A I,k L R G,k D A R,k D G M,k E D T,k E J K,k E M K,k E Q M,k D L L,k M B B,k D M B,k D A Q,k D A T,k D K T,k D K O,k E S Q,k F A Q,k D M D,k O A G,k O B B,k O B D,k O D J,k B K A,k O B L,k B J T,k D R T]), ([N E M Q,P B F G,P M S T,P E I L,P G I M,P A B E,N D E G,P I L Q,P G J K,P J K Q],[k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A S,k K Q I,k E F K,k G R F,k F D K,k E F M,k K Q F,k D K T,k E Q I,k L M R,k D J E,k J B L,k F D T,k F I J,k L B G]),
  ([N G K O,P G I M,P A B D,P I L Q,P I L M,P Q S T,P J K Q,P E I L,N D E G,P G J K,N F G K],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k B J S,k E D K,k E I B,k E F K,k D M M,k A B A,k B G Q,k D M B,k G Q Q,k D M D,k O D L,k F F K,k F Q F,k J Q K,k E Q I,k I K T,k J Q R,k I F F,k E A T,k E B F,k I K A,k K A E]), ([P E M Q,N G M Q,P J K Q,P A B D,P I L Q,P I L M,P Q S T,P G I M,P D F G],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k F F K,k F Q F,k J Q K,k E Q I,k I K T,k J Q R,k I F F,k E A T,k E B F,k I K A,k K A E]),
  ([N I M Q,N D E G,P I L Q,P G J K,P J K Q,P A B D,P I L M,P Q S T,N L Q R,P G K L,N D E L,N B D F,N D E F,P E F I],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A S,k D E R,k L L T,k A G L,k E F K,k D F E,k A B A,k F D A,k F D O,k B G T,k D M D,k B G S,k G Q Q,k B F E,k F E S,k G O S,k E G D,k L I A,k B G K,k E A I,k E B G,k J M M,k O D O,k O D M,k K Q L,k O D L,k L O F,k E D L,k K O O]), ([N D E G,P A B D,P G L M,P J K Q,N I M O,P G J K,P I L Q,P I L M,P Q S T,N L Q R,P G K L,N D E L,N B D F,N D E F,P E F I],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k O D Q,k E F K,k D M M,k A B A,k F R M,k G R J,k M A D,k I L Q,k E D G,k K I D,k K J A,k F I E,k B T S,k K T J,k E F Q,k J S S,k I M F,k E B F,k I E L]),
  ([P A B D,P E F I,P I L Q,N I M O,P G L M,P G J K,P I L M,P Q S T,N L Q R,P G K L,N D E L,N B D F,N D E F,P J K Q],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A S,k O D R,k F E J,k F E M,k F E Q,k I B G,k E M F,k E M I,k K S M,k F J F,k I R F,k E G G,k K K K,k F R F,k A G E,k I L K,k I F F,k J S S,k E B F]), ([N B G M,P E I M,P D F O,P I L M,P B D I,N E G S],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k J D O,k J D K,k E T D,k D M A,k E G D,k K E B,k D L T,k K S J,k G R D,k F D T,k D J E]),
  ([P G I M,P D J O,N E I J,P I L Q,P B D I,P D E G,P J O S,P E L R,P L S T,P E J K,P J K Q,P D F O,P I L M,N E G S],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k F T D,k D L R,k E T D,k G T M,k E M F,k D L S,k G B F,k K L Q,k O D T,k G J K,k K K K,k B J F,k L Q M,k K E B,k A R F,k J K K,k D R O,k F K E,k I J G]), ([N B D J,P D E G,P J K Q,N E G S,P E F G,P G J K,N I M O,N E I J,P I L Q,P B D I,P J O S,P E L R,P L S T,P D F O,P I L M,N A B D],[k A A G,k A A K,k A A L,k A A S,k D O K,k A I A,k E D I,k O E A,k E M I,k L L T,k B I E,k G K G,k L Q E,k J E A,k K K K]),
  ([N G I M,P D E G,P J K Q,P E J M,N E G S,P E F G,P G J K,N I M O],[k A A G,k A A K,k A A L,k A A S,k L L T,k E M I,k G K G,k B I E,k J E A,k J E B,k L Q E,k E G G,k K K K]), ([P D E G,N E I J,N D E L,P I L Q,P D F O,P M S T,P J K Q,P I L M,N D M Q,P E F G,P G J K,N I M O,P J O S,P L S T,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k A Q M,k A Q Q,k K D E,k D D F,k G T O,k D I A,k D L R,k E T D,k D A O,k D O G,k M A L,k D L S,k K D F,k G T S,k B T E,k L B M,k K B D,k D B R,k F T S,k O E B,k G F M,k K R Q,k O E D,k F T D,k G T M,k E M F,k K A Q,k B A T,k G F I,k D S J,k K R O,k L S S,k O D T,k K E I,k G J K,k A R R,k K A D,k E G G,k F M O,k K K K,k L Q M,k K E B,k A R F,k J K K,k D R O,k F K E,k I J G]),
  ([N E M Q,P A F G,P G J K,P J K Q,P G L M,P D F O,N L Q R,P I L Q,P D F K,P F K L,N D E L,P M S T,P I L M,P E F G,N I M O,P J O S,P L S T,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k K Q I,k G L M,k K Q M,k J M R,k D I A,k D I S,k D L R,k E T D,k D O D,k M A L,k D L S,k B T E,k J S O,k A I E,k G B K,k G F S,k O E E,k D R K,k E F K,k E F M,k J M E,k K Q F,k L O E,k L B D,k L M R,k K D S,k L B G,k J E I,k J K I,k E G D,k G K G,k F K E,k K L M,k I J I]), ([N A B D,N B D F,P G J K,N I M O,P L S T,P G L M,P I L M,N L Q R,P I L Q,P F K L,N D E L,P M S T,N D E F,P J K Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k D M O,k D M R,k D M S,k D O A,k A G L,k J M R,k J M S,k D L R,k D M L,k E T D,k G L F,k J M Q,k D O D,k D O G,k D L S,k D M K,k E B G,k B R T,k D T T,k E S M,k A F Q,k O E F,k G I E,k K S M,k K T J,k J B F,k J B G,k K D S,k K E B,k D B Q,k D F L,k D B R,k D F O,k F T S,k G A L,k E F K,k E G E,k G Q E,k G R J,k E J F,k L L T,k J B E])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N B D F,P J K Q,N D E F,P Q S T,P L S T],[k A A A,k A A E,k A A G,k A A I,k A A R,k A A S,k A G L,k O A B,k O D K,k D M M,k I A I,k L R G,k D L L,k M B B,k L L K,k D M B,k D K T,k D K O,k E S Q,k L M J,k L R E,k D M D,k D E M,k O A G,k O B B,k O E G,k O D S,k A J M,k E B K,k A J L,k L I D,k A I M,k G O S,k E B E,k J O L]), ([N G I L,P G I M,N D E F,P J K Q,P G J K,N L Q R,P B D F],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A O,k A A S,k B T T,k E J F,k E Q I,k F D K,k D K T,k B T S,k J O K,k B M S,k G B Q,k D J E,k G O S,k B M R,k E I E,k F D T,k L I A,k L I D,k D S B,k E E J,k E I A,k E E O,k L M R,k L O E,k G O G,k K O O,k E I L,k F Q F,k I K I]),
  ([P I L R,P B G M,P M S T,P G I L],[k A A A,k A A D,k A A E,k A A O,k A A R,k D M F,k I A F,k D J D,k F D T,k G J D,k L Q M,k D Q O,k F J L]), ([N E G M,N A G I,N D E F,N G M Q,P J K Q],[k A A D,k A A G,k A A L,k A A M,k A A O,k K K K,k E A A,k D G T,k E T D,k E G G,k I A R,k I F G,k B T E,k D R I,k K K I]),
  ([P F I M,N F I L,N E I J,N D E F,P D E G,P J K Q,P I L Q,P G I L,P B D F,P I L M,P M S T],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B Q T,k E E Q,k D A D,k G T J,k E I L,k E T D,k F D K,k G T G,k B F G,k D A A,k J B B,k J D M,k B G A,k G O S,k F T L,k G I E,k G J K,k O E K,k L I O,k E F A,k K F E,k O A K,k E I Q,k I R G,k J K S,k O A T,k F K E,k O E L,k I J G,k D R I,k D R O,k K Q R,k A R I]), ([P B G I,N E I J,P I L M,N D E F,P D E G,P J K Q,P I L Q,P G I L,P G I M],[k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k G J A,k J D S,k J K S,k O A T,k E T D,k F D Q,k G J K,k F K E,k O E K,k O E L,k I J G,k D R I,k D R O,k K Q R,k G A A]),
  ([P D E G,P E F I,P I L M,P I L Q,N D E F,P J K Q,P G I L,P B D F,P M S T,P G I M,N D E L],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A S,k A Q Q,k G T M,k K F F,k O E O,k I R G,k E I Q,k K F E,k L F M,k D R G,k O E M,k K G Q,k K O S,k A Q R,k F L R]), ([P G I M,P J K Q,P B D F,P I L M,P I L Q,N D E F,P M S T,N D E L,P G J K,N L Q R],[k A A D,k A A G,k A A L,k A A S,k O E J,k M I R,k B M G,k E E J,k E E O,k G M J,k O E Q,k E G S,k E F K,k B G T,k K Q F,k G Q Q,k G I E,k J B A,k J B Q,k L E T,k I R G,k E I Q]),
  ([P J K Q,N D E F,P Q S T,P L S T],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A R,k A A S,k O A B,k O D K,k O E I,k D M M,k I A I,k L R G,k D I A,k D L L,k M B B,k L L K,k D M B,k D K T,k D K O,k E S Q,k L M J,k L R E,k D M D,k D E M,k O A G,k O B B,k O E R,k D A G,k E Q K,k L L T,k B T S,k F R M,k G K G,k G R J,k G S S,k M A D,k A M M,k B K I,k K I D,k L D R,k I T Q,k B J T,k E E J,k E I R,k D R T,k G M O,k K G T,k L Q E,k E I E,k J E E,k L E T,k L F B,k E I Q,k E F B,k I Q R,k K K G,k J E M,k I M A,k E F Q]), ([P I M Q,P E F G,N L Q R,P E G L,N D E F,N D E G,P F J K,P G J K,N I M O,P Q R T],[k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k F D K,k M B G,k D K T,k G R J,k M A D,k D I R,k D J E,k D L A,k E G E,k K I A,k K I D,k F D T,k G A L,k E F A,k E F M,k K T A,k L M K,k L I J,k K G T]),
  ([N F G J,P B D F,P I L M,P F J K,P G J K,N D E G,N G I M,N L Q R,P E G L,N D E F,N I M O,P Q R T],[k A A B,k A A M,k A A O,k E E J,k E Q K,k F D K,k M B G,k O E T,k D I R,k L M A,k B O R,k E F M,k E I A,k B O O,k G G J,k K F L,k M O G]), ([N E F I,P F L Q,P E F L,P F L M,P D G I,P B D G,P A D G],[k A A G,k A A S,k I Q G,k I D A,k J K O,k I J K,k F K E]),
  ([P B D F,N G I M,P I L M,P D J K,N D G J,P G J K,P F J K,N D E G,P I L Q,N L Q R,N D E F,N I M O,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k A A S,k E J I,k J M D,k J M F,k F B J,k F D K,k M B G,k J O M,k L R D,k O F A,k D I R,k G O S,k D D T,k G M Q,k L D E,k L E B,k L I B,k E E M,k B F A,k G D I,k B B J,k D S L,k E B A,k L J F,k B B G,k O F B,k F O D,k M M L,k I B F,k D O K]), ([N E F G,N B D F,N D G J,N F M Q,N D E G,N D E F],[k A A G,k A A M,k A A O,k A M S,k E E J,k D M I,k F D K,k A I K,k D M J,k E B A,k D I R,k L I B]),
  ([N G I M,N D E G,N L Q R,N D E F,N D G J,P F J K,P G J K,N I M O,P Q R T,N D F J,P I L M,P D J K,P I L Q],[k A A B,k A A G,k A A M,k A A O,k A A R,k A A S,k O F D,k J M F,k F D K,k M B G,k J O M,k E A M,k D I R,k G O S,k O F E,k G M Q,k O E T,k L M A,k B O O,k B O R]), ([N G J O,N B G J,N F G J,P F J O],[k B O R,k B O O])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P F G O,P D F G,P E F G,P A D E],[k A A G,k A A M,k A A O,k D M I,k F B J,k D M J,k K R M,k D D E,k F L T,k K B I]), ([P B D G,P A B D,P E G I,P G I M,P I L Q,P D G M],[k A A G,k A A I,k A A S,k F G I,k I K A,k E J F,k F Q F,k K Q F]),
  ([P G I L,P D G I,P I L M,P I L Q,P E G I],[k A A K,k A A S,k J Q R,k K Q F,k G B I]), ([N B D F,N F G J,P G I M,P I L M,P I L Q,P E G I,P M S T,N G M Q,N L Q R,P E I M,N D G J,P B J K,N D F J],[k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k E A I,k A I R,k D M R,k E A M,k I S B,k F D K,k D K T,k A J D,k F E S,k L J G,k D J E,k O F G,k E G D,k K A B,k F D T,k O F J,k E A T,k O F K,k E Q I,k L M R,k J Q K,k L B G,k F F L]),
  ([N G I L,P E F I,P E F G,N L Q R,N F G J,P G I M,P B D F],[k A A E,k A A G,k A A I,k A A M,k A A O,k A A S,k B T T,k E Q I,k F D K,k D K T,k B T S,k B M S,k G B Q,k D J E,k B M R,k D S B,k E I A,k E I E,k F D T,k L M R,k L O E,k G O G,k K O O,k E I L,k F Q F,k I K I]), ([P E F G,P E G I,P D J K,N D I J,P I L M,P I L Q,N L Q R,P G I M,P M S T,N G M Q,P E I M,N D G J,P B J K,N D F J,P G J K],[k A A B,k A A G,k A A M,k A A O,k A A R,k A A S,k B D L,k G M Q,k L M O,k F D K,k O F L,k D J J,k O F M,k F D T,k K Q F,k M Q I,k G Q E,k G I E,k D O G,k J B I,k J B G,k D O K,k K E E]),
  ([N D E G,P E G M,N D G J,P I L Q,P G J K,N L Q R,N L M Q,N D E F,N D I J,P M S T,P B J K,N D F J,P D J K,P F J K,N I M O,P Q R T],[k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k D F A,k J M D,k E F K,k F B J,k F D K,k M B G,k J O M,k G Q Q,k O F F,k D I R,k G O S,k B G S,k B T Q,k O F O,k B E K,k E E I,k E E J,k E E M,k B O T,k L G T,k L D E,k L I B,k L J F,k E J F,k D S L,k E B A,k I K K,k O F B,k F Q F,k K O S]), ([P E G M,P I L Q,N L Q R,N D E F,P A D E,P F J K,P G J L,P M S T,N D E L,P G J K,N L M Q,P B J K,P D J K,N I M O,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k D K S,k J M Q,k J M R,k J M S,k F D K,k M B G,k D J E,k O F Q,k D I R,k F D T,k A M R,k A O A,k A Q Q,k A Q R,k F E M,k F L I,k I M A,k A T I,k O F I,k K F E,k F L R,k D M R,k F R M,k E F A,k M S B,k B O O,k K O S,k L M A,k L I O,k O F M,k L Q M]),
  ([N D E F,P L S T,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k O A B,k O E S,k I A B,k D M M,k D M I,k D L R,k F D K,k D L L,k M B B,k D G O,k D G Q,k D J K,k D M B,k M B G,k F B M,k D L S,k D K T,k E S Q,k F A Q,k F A G,k M A K,k E A G,k E E D,k E K E,k E S F,k F A B,k D M D,k D I R,k D K O,k J M D,k J O M,k O A G,k D E M,k D F A,k O B B,k I G G,k O F R,k B E J,k J O O,k K G R,k E F A,k M S B,k L F A,k L G G,k L J G,k K G Q,k F R F,k G J K,k L Q E,k L R B,k L I O,k J D Q,k F L D,k F L J,k D O S,k E M I,k K S J,k G T M,k E D F,k K L J,k I L L]), ([P G I L,P E F I,N E F K,P D E F,N K Q R,P I L Q,P I L M],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k D A D,k B T R,k F S D,k F S E,k I Q L,k F D A,k E T D,k F D K,k B M R,k A M B,k G J G,k O A T,k F S S,k G J K,k L I Q,k L I R,k I D L,k B F O,k D T E,k D R Q,k I F I,k G A M,k E L O,k E O J,k L E T]),
  ([P E F J,N E F G,P G K L,N K Q S,P D E F,P E F I,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B E A,k G K K,k D K D,k F S D,k I R K,k D M I,k E T D,k F B J,k L E G,k F J M,k J F B,k D M J,k F S S,k D A Q,k I D B,k G K G,k D D E,k E K S,k L F L,k L F K,k B E L,k E M O,k D R M,k F T J]), ([N I M Q,N F I L,N K Q R,N E F G,P F J K,N F I M,N G I M],[k A A B,k A A G,k A A M,k A A O,k L F M,k D M I,k F D K,k F A A,k D M J,k L D E,k D I R,k E K R,k L M A]),
  ([P E F I,N L M O,N K Q R,P G K L,P E K L,P D E F,N K Q S,N E F K,P Q R T,N L Q R],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k D E M,k F E D,k F S B,k F S D,k F S F,k D M I,k F B J,k F D K,k M B G,k E R J,k E R O,k L K G,k F B T,k D D E,k D I R,k O F T,k B T T,k E Q I,k B T S,k D A F,k F R Q,k E L A,k E L D,k O G A,k B M R,k E L O,k O G B,k F R M,k G K G,k A G I,k I M I,k A M M,k J D T,k J E R,k J I F,k I T L,k K J K,k K J O,k K J Q,k A Q S,k A S E,k D R R,k D O F,k D O K,k I T S,k I T T,k E J L,k E K D,k K J I,k K J M,k E G G,k I D R,k I I G,k I R B,k B O E,k L D E,k L E F,k E M K,k E F O,k I F M]), ([P D E I,P B D G,P D G J,P J K Q,P F I L,P I L Q,P E I M,P A D E],[k A A A,k A A G,k A A S,k I J I,k I L F,k F K E,k F Q T,k J K R,k L I D,k I R E]),
  ([P B D G,N D I J,P A D E,P J K Q,P I L M,P I L Q,P D E F,P D G J,P F I L,P E I M,N E I J],[k A A G,k A A I,k A A S,k O G E,k I Q T,k E G D,k J D F,k J K Q,k G I T,k F K E,k K J L,k I J F]), ([N D J K,N D G O,P E G K,P G K Q,N E I J,P E I M,P D E F,P I L M,P A D E,P J K Q,P I L Q,P D G J,P F I L],[k A A A,k A A G,k A A K,k A A L,k A A S,k B B I,k B B L,k E B F,k G R J,k D A Q,k B B M,k A J G,k O G F,k D O F,k E B B,k F E G,k K A R,k K J I,k I L B,k F Q T])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P A B D,P D G K,P G K Q,P Q R T,P E G K,P D E F],[k A A G,k A A K,k A A S,k F E G,k F E I,k K J I,k K S E,k F Q T,k J S Q,k I L A]), ([N E G O,P E I M,P J K Q,P I L M,P I L Q,P D E F,P F I L,P A D E,N E I J,P G K Q,P Q R T,P E G K,N G J K,N D E G,N G I O],[k A A A,k A A B,k A A L,k A Q T,k B I B,k E J K,k A Q S,k A R L,k O G G,k B B B,k O G I,k D O F,k D O I,k O G F,k G F A]),
  ([P F M Q,N E M S,P D G O,P I L M,P B D I,P E I M,P A D E],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k F B J,k D M A,k F Q T,k G I T,k G O S,k D L T,k I L F,k J D D,k B G G,k I A E,k E G D,k K E D,k D J D,k K S B,k F D T]), ([P G K Q,P J K Q,P F I L,P D E F,P A D E,P M S T,P I L M,P Q R T,N G K O,P I L Q,P L S T,N E F L,N L Q R,N G J K,N D E G,N G I O,N L M Q,N I M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A S,k A E B,k E F O,k K F D,k E J K,k D L R,k F B J,k K L L,k D L S,k O G J,k K Q Q,k B S Q,k F M I,k B S R,k J O B,k F L B,k O G F,k K S E,k E B B,k J S Q,k O G I,k F L S,k D O F,k D O G,k O G K,k J T K,k K J I,k F M K,k I J F,k L K R,k F K E,k K E D,k J K K]),
  ([N B D G,N F M Q,P D E F,P A D E,P I L Q,P B D I,P F I L,P M S T,N A B D],[k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k A E B,k D O F,k G S O,k A G O,k D M I,k F B J,k D K T,k D M J,k D J E,k D D E,k F D T,k J T L,k A E Q,k A O T,k F M K,k A E K,k L K R,k K E D,k J K K,k F K E,k A D B,k I J F,k D Q B,k K J K]), ([N F M Q,N A B D,P I L M,P A D E,P I L Q,P J K Q,N I M Q,P D G J,P D E F,N E I J,P M S T,P F I L],[k A A A,k A A G,k A A L,k A A S,k A E B,k L I D,k F M F,k A T T,k A T S,k D O G,k O G M,k I R E,k O G F,k J K R,k K L Q,k F K E,k E G G,k I J Q,k I F D]),
  ([N A B D,P D G K,P A D E,N I M Q,P M S T,P G K L,P I L M,P A G K,P D E F,P F L M,P Q R T,P I L Q,P J K Q,P D G J,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k A E B,k F K Q,k E Q B,k F B J,k M B G,k K F D,k B M E,k D D E,k O G O,k B S T,k F M J,k G I T,k L L I,k B S S,k J R A,k A L Q,k F L B,k D O G,k I G E,k I T A,k K S E,k F J E,k D O F,k J J J,k J S R,k A Q S,k F L S,k K L O,k O G K]), ([N A F M,P A B D,P I L M,N E I J,P J K Q,N E M Q,P F I M],[k A A I,k A A K,k A A L,k A F T,k I L A,k I D G,k J S S,k E G D,k E B F,k I L I,k I E M]),
  ([N D E G,P A D E,P F I M,P Q R T,P F I L,P D E F,P I L M,P M S T,P G K L,P I L Q,N K Q R,N K Q S,N G K O,P L S T,N L Q R,N G I O,N L M Q,N G J O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A S,k A E B,k B R A,k E F M,k G S S,k F K Q,k K F B,k K F D,k E J K,k F A A,k O G L,k E A D,k E J L,k O G Q,k A B B,k F E G,k F E I,k F I M,k K S E,k O G R,k F Q T,k K J M,k L I D,k E G G,k I R D]), ([P A D E,P I L M,P F I L,P I L Q,P E G I,P F I M,P Q R T,P D E F,P M S T,P G K L,N K Q R,N K Q S,N G K O,P L S T,N L Q R,N G I O,N L M Q,N G J O],[k A A G,k A A K,k A A S,k O G S,k I D J,k I Q K,k I J Q,k J K R,k F K E]),
  ([N J K Q,N A D E,N G J O,N E I L,N K Q R],[k A A B,k A A K,k E O J,k F A A,k G A M,k K F L,k D R Q,k B I K,k B I J]), ([N F M Q,N E I L,P D E F,P M S T,P F I L,N A D E,N D F I,P E G J,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k L I D,k I A I,k D T I,k F S B,k D M I,k F B J,k J L F,k D J Q,k A F B,k D M J,k D R M,k D J D,k D D E,k K Q S,k F D T,k K J K,k L K R,k F O J]),
  ([N G I L,N G I M,P M S T,P F I L,P D E F,N K Q R,P F I M,P Q R T,P G K L,N K Q S,P L S T,N L Q R,N L M Q,N L M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k E T L,k E T I,k B T T,k E M F,k A G M,k D M I,k F B J,k F D K,k M B G,k G S S,k L G E,k G D I,k F B T,k D D E,k D I R,k F S K,k L M B,k L M A,k K F D,k O G T,k D R O,k G A A,k O I A,k L L T,k E M K,k O I B,k G I T,k A L K,k J B T,k I Q K,k K L O,k D R M]), ([N G I M,N G M Q,P D E F,P F I L,N L M Q,N L Q R,P M S T,P F I M,P Q R T,P G K L,N K Q S,P L S T,N L M O,N K Q R],[k A A A,k A A B,k A A M,k A A O,k D K S,k O I D,k F D K,k B T O,k B T R,k L O B,k L R E,k L R M,k M S T,k F A A,k M T O,k E F M,k K F B]),
  ([N A D E,P G J K,P F I L,P M S T,N L M Q,P D E F,N L Q R,N D E J,P A J K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A S,k D K S,k D R Q,k I G G,k A G M,k D M I,k E T D,k F D K,k D J E,k D M J,k F S S,k K R B,k K R G,k F D T,k D I R,k B F O,k J D A,k L G G,k G I T,k F S K,k J T J,k K F B,k K F D,k G E E,k D R K,k D R O,k L K R,k M S T,k K Q T,k G A A]), ([P D E G,P I L M,P D J K,P F G I,N L Q R,N D I J,N L M Q,P F I L,P G I M],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D K S,k M R S,k F T D,k F D K,k D J E,k D O G,k E M B,k E M F,k F D T,k L R R,k G R S,k L G T,k G I T,k J D D,k J D E,k K E E,k D O K])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P F M Q,P G J O,P D E F,P I L M,P E G I,P A D E,P E I M,P Q R T],[k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k F K T,k D A R,k F D K,k F Q T,k L L I,k M B F,k K G L,k I L F,k F L B,k G T R,k L M R,k E G D,k D J D,k K S B,k F D T]), ([P I L M,P A D E,P M S T,P F G I,P D E F,P Q R T,N L Q S,P K R S,P G I M,P D J K,N D E J,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k A A S,k B M S,k B T Q,k G S A,k D L L,k D E O,k F D K,k L R D,k I A S,k B M R,k G S E,k B O T,k L S M,k F D L,k F K K,k F K Q,k D J M,k D B T,k E L K,k K F B,k K F D,k A R D,k O I G,k E F K,k E F M,k E F S,k J M F,k K F A,k L O E,k B G S,k L M Q,k O I I,k L S E,k K J J,k L G T,k F L A,k L M R,k L K R]),
  ([N J K Q,P F G I,P M S T,P D E F,P Q R T,N L Q S,P G I M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k B M S,k D G O,k D G Q,k D L L,k F D K,k M B G,k M B B,k B M R,k M A G,k M A K,k D I R,k F S D,k D I D,k E A F,k E K D,k E O J,k F A A,k E L K,k F D E,k G A M,k O I F,k O I J,k L R F,k M S T,k B T K,k M T O,k B T J,k K F B,k E F M]), ([N I L Q,P J K Q,N L M Q,N L Q R],[k A A M,k A A O,k E O F,k E T L,k F D K,k O A D,k L R R]),
  ([P G I L,P E G I,P I L Q,P I L M,P F G I],[k A A G,k A A S,k K G L,k L G T,k G O S]), ([P F M Q,P E G I,P I L Q,P I L M,P F I M,P Q R T,P D E F,P M S T,P G K L,N K Q R,N K Q S,P F I L,P L S T,N L Q R,N L M Q,N G I L,P E I M,N E I J],[k A A G,k A A I,k A A K,k A A L,k A A S,k B G Q,k B T T,k G I T,k J B S,k J B T,k D R O,k O I I,k D A Q,k O G S]),
  ([N G J O,P A D E,P I L Q,P I L M,P F I M,P Q R T,P D E F,P M S T,P G K L,N K Q R,N K Q S,P E G I,P L S T,N L Q R,P F I L,N L M Q,N G I O],[k A A L,k O G T,k D A Q]), ([P G J O,P E G L,P M S T,P F I L,P D E F,N F M Q,N G I L,N L Q R],[k A A E,k A A K,k A A M,k A A O,k A A S,k F D K,k D K T,k L M R,k L O E,k D J E,k K J J,k F D T,k F S Q,k L K R]),
  ([N D E G,P J K Q,P M S T,P F I L,P D E F,P F I M,P Q R T,P G K L,N K Q R,N K Q S,P L S T,N L Q R,N L M Q,P F G I,P G I M],[k A A A,k A A B,k A A D,k A A I,k A A K,k O I L,k L R E,k E F K,k A G M,k L G E,k B G T,k O I M,k G D I,k F S K,k B G S,k B T T,k K F D,k B T S,k O I O,k E F Q,k O I R,k E F M,k O I Q,k D R O,k O I B,k G A A]), ([P F G I,P D E F,P M S T,P Q R T,P L S T,N L Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A S,k I A B,k D L L,k F B O,k M B B,k D J K,k D K T,k E O Q,k E S Q,k F A Q,k D K D,k D K Q,k F S J,k D E M,k O G D,k E L K,k E L L,k B M Q,k G S E,k O I E,k O I K,k L R E,k O I L,k O I S,k F T D,k E M F,k L G T,k G I T,k J B S,k J D G,k K K K,k I R F,k E G G]),
  ([P L S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k O A B,k O F S,k I A B,k D M M,k D M I,k D L R,k F D K,k D L L,k M B B,k A G M,k D J K,k D M B,k M B G,k F B M,k D L S,k E O Q,k E S Q,k F A Q,k D K D,k D M D,k D I R,k D K O,k F S J,k O I T,k D E M,k O G D,k B M I,k E D J,k E K Q,k E Q E,k E Q K,k E L K,k E L L,k B M G,k E Q M,k A I F,k F E B,k F R S,k F S A,k L R F,k L R R,k G E M,k L J R,k L J T,k B R A,k L E S,k B A Q,k F R F,k G J K,k D O G,k A M B,k J D J,k J D R,k J D O,k I R F,k D Q K,k K E E,k E G G,k I L M,k D O K,k K J M,k I T B,k E K D]), ([N F G I,P I L Q,N F M Q,P F L M,P I L M,P D E F,P F I L,N K Q R],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k L D G,k B M I,k E K Q,k F D K,k D J Q,k B M G,k E Q M,k F E B,k F R S,k F S A,k I Q E,k D J D,k L E S,k G E M,k F D T,k F R F,k G J K,k B A Q,k L J R,k A M B,k J D J,k J D R,k D O G,k I R F,k D Q K,k J D O,k E G G,k I L M,k K E E,k K J M,k D O K,k E K D,k I T B]),
  ([N J K Q,P E G I,P I L M,P F I L,N E F G,P M S T,N L M Q,P D E F,N L Q R,N I M Q,N E F L,P Q R T,N L Q S,P F G I,N K Q R],[k A A B,k A A K,k A A M,k A A O,k O I K,k E A F,k E O J,k F A A,k A G M,k F D K,k M B G,k E J J,k G A M,k K F B,k G D I,k D I R,k O I F,k A S S,k L M A,k E F M,k E I A,k I Q K,k G I I,k F I M,k I B B]), ([P A B D,P J K Q,P I L M,N F M Q,P F I L,P D E F],[k A A A,k A A K,k A A L,k L I D,k F E G,k I A T,k K J M,k F I M,k E G G,k I R D]),
  ([P D E J,P J K Q,P M S T,P F I L,N F M Q,P D E F,P I L M,N E F G,N G I L,P I L Q,P I L S],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k G K J,k L I F,k L I D,k I A I,k E J F,k A G M,k F D K,k D J B,k B E S,k I R D,k G D I,k D J G,k B E R,k J K R,k A S S,k F D T,k A R E,k F K E,k G I M,k G A A,k I J Q,k L M R,k I F D,k E I A,k O I B,k L I A,k E M K]), ([P I L Q,N F M Q,P D E F,P M S T,P I L M,N I M Q,N L Q R,P Q R T,N L Q S,N L S T,N E F I,P F L M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A L,k A A M,k A A O,k D E R,k D L G,k L R J,k E L K,k A G M,k F S K,k F D K,k M A O,k D J J,k G D I,k K F D,k O J B,k F D T,k A T B,k B D R,k L G T,k E M F,k E T O,k O J D,k L I D,k O J E,k O J F,k D T B,k E G G,k K J M,k F O J,k L K R,k L M R,k E I A,k L I A,k E J K,k E M K,k O G O,k D R O,k O I B,k G A A])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N I L Q,P I L M,N E I J,N L Q R],[k A A K,k A A M,k A A O,k E O F,k F D K,k G A A,k L R R,k E F T]), ([P E I L,P I L M,P D E F,P F I L,P F I M,P F M Q,P Q R T,P M S T,N L M Q,N L Q R,N L Q S,N K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k B J S,k B R A,k D K S,k F S O,k G A A,k F B J,k F Q T,k G I T,k G L Q,k G S S,k L J T,k L L I,k F S K,k D J E,k K G O,k I L I,k J D F,k J R A,k F S A,k F T A,k F D T,k D R O,k O J I,k D Q D,k E K Q,k K F Q,k K S E,k K S B,k G S E,k K K J,k I L D,k E B T,k A F E,k O I I,k O J D,k D T G,k O G R,k K F B,k D O G,k E J K,k J D D,k I Q T,k K E D,k D O F]),
  ([P I L M,P D E F,P F I M,P Q R T,P M S T,N L Q R,N L Q S,N L S T,N E F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k B R A,k D L G,k E L K,k D M I,k F B J,k F D K,k M B G,k G S S,k I A S,k F S K,k E O S,k F A T,k M A O,k F B T,k D D E,k D I R,k K F D,k O J I,k O J G,k F Q T,k G I T,k O J J,k A F T,k A L Q,k E G D,k I S S,k I D G,k J B T,k K L O,k K L R,k K L S,k A S J,k D R R,k A Q S,k A S E,k D O F,k D O K,k I T A,k I T B,k E J L,k E K D,k K L L,k K L Q,k E G G,k I F G,k I L J,k E J F,k E M F,k J D B,k I D J,k L M B,k E F O]), ([P D E F,P Q R T,P M S T,N L Q R,N L Q S,N L S T,N L M O,N K Q S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k E O O,k E S O,k F A O,k D K D,k D E M,k F D K,k M B G,k M B B,k F S J,k D I R,k O G D,k E L K,k E L L,k O J K,k L R E,k L R F,k M S T,k F A A,k B T K,k M T O,k B T J,k K F B,k E F M]),
  ([P A D E,P E G M,P E L M,N L Q R,P I L Q,N D E F,P F J K,P G J L,P M S T,P E L Q,P G J K,N L M Q,P B J K,P D J K,N I M O,P Q R T],[k O A E,k O F R]), ([N A D E,P A J K,P F I L,P I L Q,N D E F],[k A A K,k A A R,k A A S,k D R F,k I I S,k K O S,k G B I]),
  ([N J K Q,P F I L,N D E F,N L Q R,P M S T,N L M Q,N I M O,P Q R T,N L Q S,N K Q R],[k A A A,k A A B,k A A R,k O A G,k E A F,k E E B,k E K D,k E S E,k F A A,k B R G,k D F A,k L G E,k O J O,k J M D,k J O M,k D A L,k B R F,k B G A,k B G E,k B G D,k O J M,k B E J,k K G Q,k L D O,k E E O]), ([N E G M,P F I L,N D E F,P I L M],[k A A A,k A A D,k A A I,k A A R,k K G Q,k D E L,k K G S,k A O F,k B E Q,k E G E,k M S B,k B G Q,k E F K]),
  ([N E F I,P E G I,P J K Q,N D E F,P G K L,P I L Q,N L M Q,N I M Q],[k A A A,k A A G,k A A I,k A A L,k A A R,k A A S,k B D Q,k A O F,k E E O,k D F A,k D I A,k E G D,k L I D,k O I M,k K M R,k F Q T,k G O S,k E J F,k I L I,k B F T,k K G O,k J O K,k J M B,k L L T,k L M B,k E J K,k D S M,k I E S]), ([N D E G,P F I L,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O J A,k E F K,k D M M,k D M I,k F D A,k F D K,k I A D,k D L O,k D M B,k M B D,k F B M,k D J A,k D L M,k D L Q,k D M D,k F A Q,k D K O,k M A Q,k M A R,k D J J,k D E M,k O J L,k F D T,k O A G,k O J Q,k D F A,k B R B,k O J R,k G S S,k G Q Q,k O J S,k L E S,k B F D,k B F G,k G O A,k G O G,k K I I,k K O S,k O B S,k B F A,k G O S,k F Q F,k G B I,k D Q K,k A F G,k I K S,k A S K,k I K E,k E D J,k A F O,k L G T,k L M R,k L M S,k D T G,k D T M,k L I A,k E D T,k E J K,k O D J]),
  ([P F I L,P Q S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k O J A,k O J T,k D M M,k D M I,k I A D,k D L O,k A G R,k D M B,k M B D,k F B M,k D J A,k D L M,k D L Q,k A G Q,k D M D,k M S T,k D K O,k M A Q,k M A R,k D E L,k O J L,k A O A,k O A G,k O J Q,k O J R,k A K D,k B E I,k G I E,k G O S,k K O S,k L I D,k E E O]), ([P E G I,N E M Q,N L M O,P G K L,P I L M,P J K Q,N I M Q,N D E F,P D E G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A O A,k O A L,k F T D,k D I A,k D M I,k E T D,k F J M,k L L T,k L M B,k D M J,k I D D,k E M K,k B T E,k D R I,k K L K,k O A O]),
  ([P E G M,P J K Q,N D E F,P E F I,P D E G,P I L Q,P M S T,P G K L,N L M O,N K Q R,N L Q R,N F M Q,N L M Q,P E F L],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k A Q R,k G K S,k D F A,k D K S,k F E M,k J A S,k J E A,k E T D,k G B I,k G B K,k D J E,k G F S,k G K G,k K Q M,k F D T,k K D E,k O K B,k L A O,k D O G,k B G R,k B I A,k D T F,k E M F,k B S O,k B J Q,k A F G,k L Q M,k O E O,k E F J,k A F F,k D Q O,k O A R,k A D M,k O E Q,k F K E,k D O A,k J K K,k K E B]), ([N E G I,P J K Q,P Q S T,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k O J A,k O K A,k I A K,k B G J,k D M M,k I A I,k E M F,k L R G,k A G R,k L R D,k D L O,k B R E,k E L K,k B G I,k E M K,k D M B,k M B D,k B T M,k D L M,k D L Q,k E R R,k B R D,k G E M,k D M D,k D K O,k E R K,k L M J,k B A Q,k B S I,k D E M,k O J L,k B T R,k E F E,k E F F,k G T M,k O E O,k G O S,k D Q O,k I R F,k O K D,k E G G,k K K K,k K L Q,k K M S,k F J K,k L R B,k J D L,k F T S,k O E Q,k O D S,k D O A,k D O G,k O D T]),
  ([P J K Q,P D E G,P Q S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k O J A,k O K A,k O K E,k I A K,k D M M,k I A I,k L R G,k D I A,k E T D,k D L O,k B R E,k E L K,k F E J,k F T F,k D M B,k M B D,k M B G,k D L M,k D L Q,k E R R,k B R D,k L Q E,k D M D,k D K O,k E R K,k E S Q,k F A Q,k B T E,k B S I,k O J L,k E F E,k E F F,k G O S,k O K D,k B E J,k B J E,k K K I,k L F B,k B J D,k A Q D,k D R I,k E F B,k O K B,k A Q B,k I D D,k K K G,k F R M,k D O A,k E I R,k I L T,k I T Q]), ([P E G I,P F J K,N L Q R,P I L Q,N D E F,P G J K,P G J L,P M S T,N L M Q,P B J K,P D J K,N I M O,P Q R T,P E F L,P E F M,P I L S,P D E G],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k D F A,k A M R,k A O A,k A Q G,k F E J,k F T D,k F T F,k F D K,k M B G,k G A A,k L Q E,k D I R,k K F K,k K I R,k A O K,k D R G,k E F A,k A O J,k I D D,k B O O,k L F A,k D M R,k L M A,k J E E,k F J S])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P D E G,P Q S T],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k O J A,k O K A,k O K F,k D M M,k F D K,k D L O,k B R E,k E R M,k E R S,k D G O,k D G Q,k D M B,k M B D,k M B G,k D L M,k D L Q,k E R R,k B R D,k F A I,k M A Q,k M A R,k D M D,k D K O,k D I R,k D I O,k E E B,k E K D,k E S E,k F A A,k B S I,k D E M,k O J L,k F D I,k E F E,k E F F,k O K G,k E M F,k E M I,k L M I,k G T M,k F T K,k K F E,k D R G,k E F A,k L F O,k L I O,k B F F,k L Q M,k O E K,k D D B,k J D K,k D D A,k E G D,k F L J,k K S J]), ([N E L M,P F J K,N L M Q,N D E F,P E F M],[k A A G,k A A M,k A A O,k A A R,k B G A,k D M I,k F D K,k K I J,k D M J,k E F A,k D I R,k L G G]),
  ([N E F J,P F J K,P E F L,N L Q R,P I L Q,N D E F,P G J K,P M S T,P E G M,P E L M,N L M Q,P B J K,P D J K,N I M O,P Q R T],[k A A B,k A A M,k A A O,k D R G,k E F A,k B F T,k D A L,k F D K,k O F R,k L J G,k O A I,k B G E]), ([N J K Q,P G J K,N L M O,N K Q R,N D E F,N L Q R,P M S T,N L M Q,P G K L,P Q R T,N L Q S,P I L S,P E F L,P E F M,N D E G,N K Q S],[k A A B,k A A G,k A A I,k A A K,k A A R,k A A S,k E A F,k E E B,k E K D,k E O J,k E S E,k D A J,k O A G,k M A F,k D E M,k G O S,k J O O,k G A M,k O K J,k E G M,k O K K,k B F R,k K F K,k K R R,k O J M,k I G G,k I I S,k O A R,k G B I]),
  ([N A D E,P G J K,P J K Q,P A F I,P I L M,P I L Q,N D E G],[k A A D,k A A G,k A A I,k A A K,k A A R,k A A S,k A E G,k D R J,k D R K,k A A T,k D S J,k K I D,k K Q I,k O F K,k G R J,k G I E,k E A B,k L L T,k I I M]), ([P E M Q,P A F G,P Q R T,P G J K,P J K Q,P F G I,N I M O],[k A A G,k A A K,k A A S,k F Q F,k K T J,k I K Q,k L L T,k G R J,k M A D,k E G E,k G A L]),
  ([P I M Q,N D E L,P G J K,P Q S T,P E G L,P I S T,P D F J,N E G J],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O J A,k O K A,k O K I,k J M Q,k J M R,k D M M,k D M I,k E T D,k L L K,k G K G,k G R J,k G T Q,k D F Q,k D L O,k E L K,k E R M,k A Q K,k D R K,k E F M,k B R T,k M B D,k D J A,k D F J,k D L M,k A O G,k E S L,k D K O,k E R K,k M A Q,k D J J,k L M K,k D E M,k E S E,k F D T,k J E M,k E G E,k I Q R,k F L M,k O D R,k K T A,k D O A,k D O D,k K D S,k J E I]), ([N F J K,N G I L,P Q S T,P G J K],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O J A,k O K A,k O K I,k D M M,k B T T,k E M F,k E Q I,k D T T,k E I Q,k E L O,k E T D,k L L J,k L L K,k G T Q,k D L O,k D T S,k E L K,k L D E,k D M B,k M B D,k B T S,k D E L,k D J A,k D L M,k D L Q,k E R R,k A F Q,k A T J,k B E A,k D M D,k E F Q,k D A F,k D J L,k M A Q,k D J J,k A M Q,k E F S,k D J O,k E S E,k F D T,k E S G,k L M J,k O K M,k O K O,k L O T,k B I Q,k K O L,k K Q I,k B J A,k L O J,k A Q K,k B E O,k D G J,k A Q J,k O A M,k D G I,k O K Q,k L L T,k G B Q,k I J M,k J Q K,k O D Q,k F K E,k F L S,k D O A,k D O D,k L B D,k J K I,k K D S]),
  ([N G I L,P G J K,P Q S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A R,k A A S,k O J A,k O K A,k O K I,k O K R,k D M M,k B T T,k E Q I,k L L J,k L L K,k G T Q,k D L O,k E T O,k B R E,k D T S,k E L K,k L D E,k D M B,k M B D,k B T S,k D E L,k D E O,k D J A,k D L M,k D L Q,k E R R,k B R D,k D M D,k E F Q,k B R K,k M A Q,k M A R,k O J L,k E E J,k E F E,k E F F,k O E T,k O K J,k O K L,k L L T,k O K M,k O E J,k E A I,k J Q K,k A E L,k F O A,k K D A,k D M R,k F F F,k O D Q]), ([P G J K,P Q S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k O J A,k O K A,k O K I,k O K S,k D M M,k E T D,k F D K,k L L K,k G T Q,k D L O,k E I L,k E R M,k E R S,k E F K,k B M L,k D M B,k M B D,k M B G,k D J A,k D L M,k D L Q,k E R R,k B G O,k L B L,k B M O,k K E S,k D M D,k D K O,k E R B,k E R K,k D I R,k M A Q,k M A R,k D J J,k K O G,k K Q F,k B E F,k G B M,k A T D,k E Q E,k A M T,k B I R,k B T O,k K G L,k F D T,k G I E,k A S M,k K B L,k G Q Q,k O K L,k G Q E,k O D O,k O E R,k D O G,k D O A,k J B G,k K E B]),
  ([N D E L,N B D F,P Q S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O J A,k O K A,k O K I,k O K T,k D M M,k A G J,k A G M,k F B J,k I A D,k D L O,k B R E,k E R M,k D A R,k E D T,k E F L,k E J K,k E Q M,k D M B,k M B D,k D J A,k D L M,k E R R,k B R D,k D A Q,k D M D,k D K O,k E G R,k F A Q,k M A Q,k M A R,k E A Q,k E B R,k E F O,k F A A,k B F T,k O D J,k B K A,k E G D,k B J T,k D R T,k O B E,k O B I,k A M S,k E B J,k D M O,k L J F,k F E S,k F E T,k K L J,k K T J,k F R M,k J S M,k I L Q]), ([N E F G,P D E L,P E F M,N B D F,N L M Q,N D E G,N D E F],[k A A G,k A A K,k A A M,k A A O,k A M S,k E E M,k D M I,k F B J,k D M O,k D M J,k F F F,k D D E,k B G A,k L G D]),
  ([N B D F,P Q S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O J A,k O K A,k O K I,k O K T,k O L A,k D M M,k A G J,k A G M,k F B J,k I A D,k D L O,k B R E,k E R M,k D A R,k E Q M,k D M B,k M B D,k D J A,k D L M,k E R R,k B R D,k D A Q,k D M D,k D K O,k E R K,k F A Q,k M A Q,k D J J,k D K S,k E F O,k B S I,k F A A,k F D T,k E A R,k E B S,k G B E,k G L Q,k O L B,k B L M,k K R J,k B M B,k E A J,k K Q M,k J L E,k G A A,k K F J,k E Q S,k B I M,k K M O,k B E O,k O A R]), ([N E L M,P G K L,N D E F,N K Q S,N L M Q,P E G K,P I L Q,P E F M],[k A A G,k A A M,k A A O,k K M O,k K M R,k B G A,k F B J,k E Q T,k L O O,k K F J,k D D D,k E E M,k L G D]),
  ([P D E L,N D E F,P G K L,N L M O,N K Q R,P I L Q,P E L M,N L Q R,P M S T,N F M Q,N L M Q,P B D F],[k A A E,k A A K,k A A O,k A A S,k A O O,k A S K,k D K S,k G B I,k D J E,k O A R,k F D T,k E F J,k G E B,k B S O]), ([N A B D,N E M S,P J K S,P D G J,P B D F,P F L Q,P E F L,P F G O,P I J Q,P A D E,P A F I,P M S T,N E I L,P F L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k G O O,k G O Q,k E G D,k E O D,k F B J,k D D I,k D K T,k M B A,k I A Q,k D J E,k D D E,k F D T,k L G B,k L A O,k O B K,k G K G,k K L J,k F L L,k I J I,k L S T,k F K E,k L I T,k J K G,k J K O,k J K E,k K D M,k E I Q,k D O F,k K F K,k I Q Q])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N E M S,N E M Q,P E F L,P F G O,N E I L,P F L M,N L Q R,P J K Q,P E J M,P B D F,P J K S,P D G J,P I J Q,P A D E,P A F I,P M S T],[k A A E,k A A M,k A A O,k A A S,k F B J,k D K T,k L J F,k D J E,k O L G,k F D T,k F G F,k O B J,k L A O,k E I T]), ([N E M Q,P E F L,P B D F,N E I L,P F L M,P D G J,P J K S,P Q R T,N F L O,P J K Q,P M S T,P F G O,N L Q R,P E J M,P I J Q,P A D E,P A F I],[k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A S,k O L I,k E G D,k F B J,k M B G,k D K T,k G R L,k F L S,k L J F,k D D E,k D J E,k A R K,k J S S,k J S M,k L G B,k F D T,k K L J,k E B F,k D S I,k F R M,k G K G,k M A D,k I M D,k I M E,k F L M,k E I Q,k K S R,k K F K,k O B K,k I E I]),
  ([P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O J A,k O K A,k O K I,k O K T,k O L D,k D D F,k D M M,k F B J,k D D I,k I A D,k D L O,k B R E,k D T S,k E R M,k E R S,k D A R,k E D T,k E F L,k E J K,k E Q M,k D M B,k M B D,k M B G,k I A Q,k D J A,k D L M,k D L Q,k E R R,k B R D,k D A Q,k D M D,k D K O,k F A Q,k D D E,k D J L,k M A Q,k M A R,k D J J,k D D M,k E F O,k B S I,k D J O,k F A A,k O J L,k F D T,k F A D,k E F E,k E F F,k D F K,k G O S,k O L E,k O L F,k O D J,k B K A,k E G D,k B J T,k G A K,k D R T,k O B E,k O B I,k E E M,k L G B,k L G D,k B F M,k O L J,k B M B,k K T J,k L B Q,k B K K,k F L M,k B K O,k D G E]), ([P E M Q,P B E I,P Q R T,N E M O,N E I Q],[k A A G,k A A S,k B K J,k G I E,k K T J,k M A D,k D Q F,k F I E]),
  ([P E F L,P D E I,P M S T,P F L Q],[k A A A,k A A E,k A A K,k A A R,k A A S,k O L K,k I A D,k D J A,k F D S,k K S Q,k L A M,k A R O,k G A L,k G B K,k A S R,k D G E,k A R J,k K E Q]), ([P J K Q,P A D E,N A B D,N F M Q,N I M Q,P M S T,N L Q R,N E F L,N E I L,N E M S,N G L O,P E G I,N B M Q,N I M S],[k A A A,k A A B,k A A I,k A A L,k A A M,k A A O,k O L K,k E L T,k E O F,k J L A,k D D F,k K F D,k L R J,k F D K,k D E Q,k O A L,k F D S,k E F Q,k L J L,k L S R,k L B B,k F A G,k L O E,k E F M,k K F B,k E J K,k J M A,k F K K,k O G O,k E L K]),
  ([P A D E,P F I M,P M S T,N E F L,N A B D,N I M Q,N L Q R,N E I L,N G L O,P E G I,N I M S,P E I M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A S,k O L K,k E O F,k L R J,k E G D,k D E A,k F D S,k A R K,k I J I,k I L F,k J B T,k L T A,k F L S,k F K E,k F Q T,k O L O,k E K D,k J M D,k F K K,k E L K,k G I L,k L K Q,k I B Q,k F J D]), ([P E I S,P E G I,N L Q R,P M S T,N E I L,N G L O,P F G O],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k O L K,k E O F,k B K A,k E G D,k K I R,k D M I,k F B J,k I A D,k D M E,k B J T,k F E T,k G A L,k F B I,k L J F,k D J A,k D G E,k O L M,k F D S,k D G D,k D G F,k L F L,k B K M,k O L Q,k D R E,k D R T,k F S D,k G B D,k E L K,k K R F,k G I L,k D R M,k I Q K]),
  ([N A D E,P I L M,P F G O,P I L Q,P E G I,N L Q R,N E L O,N E F G],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k D R T,k D R E,k D E O,k D M I,k F D A,k F B J,k D K T,k I A D,k I A S,k E O O,k F B I,k D J E,k D J A,k F D T,k F D S,k G B E,k G B D,k B L S,k K R F,k K R I,k D S A,k D R M,k D R R,k J I S,k I Q K,k I T L,k G I L,k A M J,k E L K,k G K G,k F S D,k L F L]), ([N F I L,P F I M,N E F L],[k A A I,k A A K,k B R E,k E L K,k B R D,k F S D,k E F E]),
  ([N I M Q,N E I L,P M S T,N L Q R,N G L O,P E G I,P F G O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k O L K,k E O F,k O L R,k L R J,k B K A,k E G D,k K I R,k D M I,k F D A,k F B J,k F D K,k D K T,k D E Q,k D J J,k F B A,k F D R,k F D S,k B J T,k F B I,k L J F,k L J D,k D J I,k O L S,k L F L,k K S Q,k O L T,k B F D,k F Q Q,k G I L,k L K Q,k A O F,k B F I,k I D G,k I D J,k I B Q,k E F Q,k F J D,k K R S,k J B T,k L O E,k L O F,k E F M,k E F O,k K F B,k K L L,k E J K,k F A A,k E A D,k E J L,k O G Q]), ([N E I L,N L Q R,P B D F,P M S T,P F G O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k E O F,k E G D,k E O E,k K I R,k D M I,k F B J,k F D K,k D D I,k D K T,k I A D,k E K Q,k F B I,k L J F,k I A Q,k D J E,k D K Q,k E O R,k F A R,k L J D,k D J A,k O L M,k L G B,k D J I,k D E M,k F D R,k F D S,k B F S,k G R R,k B T T,k E M F,k B T S,k B Q B,k O M A,k G K G,k G S S,k M A D,k J E F,k B Q S,k B R L,k E I O,k E L L,k E I Q,k B R D,k G D Q,k E F E,k L K B,k O G D,k L O E,k L K D,k B O R,k F A A,k L D E]),
  ([P I L Q,P B E F,P M S T,N E I J,P F I L,P E I L],[k A A A,k A A E,k A A R,k A A S,k O L K,k I A D,k D J A,k F D S,k G G M,k K S A,k L K Q,k D Q D,k B T D,k F G R,k B T B]), ([N I L Q,N E F L,N L Q R],[k A A A,k A A B,k A A D,k A A M,k A A O,k A A S,k D F F,k K F D,k F D K,k D K T,k L R T,k O J I,k L R R,k D L A,k D J I,k B T K,k L R E,k M S T,k B T J,k F A A,k E F M,k K F B]),
  ([N E F L,P E I L,P M S T,P B D F,P F G I,N L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A S,k B E T,k B F B,k O M E,k K F D,k D K T,k B D R,k O M D,k D J E,k D L A,k F A R,k A G K,k A J K,k E B M,k I S D,k D J I,k E B T,k G S S,k E E B,k O J S]), ([N J K Q,P I L Q,N L Q R,N D E F,P M S T,P E G M,N D E L,N D E M],[k A A B,k A A I,k A A M,k A A S,k D G O,k F B O,k D K T,k F A G,k F D F,k M A E,k D K Q,k D L A,k D J I,k D E M,k E A F,k E E B,k E K D,k E S E,k F A A,k I G G,k O F R])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P I L Q,N L Q R,P M S T,P F G O,P B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k O L K,k O M B,k D M I,k F B O,k F B J,k D K T,k I A D,k B K D,k G A B,k F B I,k G D F,k D K Q,k D L A,k F A R,k L J D,k D J A,k B K B,k E G S,k D E M,k K M R,k F D S,k O M F,k E G E,k G B D,k G R R,k L B F,k F S K,k G R J,k B G M,k E M F,k G B K,k L F L,k B I O,k O M G,k O J S,k G O F,k E I L,k O B M,k J B B,k K Q M,k G I E]), ([N L Q R,P F G O,P M S T,P B D F],[k A A A,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k A A S,k O L K,k O M B,k O M I,k F B J,k F D K,k L R D,k D K T,k E T L,k F B Q,k O M E,k L J F,k L R R,k L R S,k D L A,k L J D,k G E A,k L A M,k E J B,k D J I,k O A D,k G O O,k G B K,k J M T,k F D D,k J Q R,k E T F,k L S B]),
  ([P I K R,P G I L,N G I O,P E I L,P D J K,P E F I,P F I L,N D E F,P B D F,P B D G,N A B D,P F G I,N K Q R,N L M S,P K R S],[k A A G,k A A M,k A A R,k A A S,k O L K,k D E F,k L S D,k D M I,k J O M,k F O D,k G D I,k G E I,k G M J,k F D J,k G O S,k B B A,k D S T,k M M L,k L I B,k D O K,k B B G]), ([P F I K,P E F I,P B D F,P K Q S,N K Q R],[k A A A,k A A B,k A A E,k A A M,k A A O,k A A R,k G O D,k G O A,k F D K,k L R D,k L R K,k G D G,k E I J]),
  ([P E F I,P G J K,N I L Q,P D J K,N A B D,P E I L,N K Q R,N G I O,N D E F,P B D F,N L M S,P K Q S,P F G O],[k A A G,k A A I,k A A M,k A A O,k O L K,k D K B,k O M L,k B O D,k D M I,k F B J,k E R I,k F B I,k G D F,k L I K,k L S B,k L F F,k A M R,k G D I,k J L O,k D O D,k M M M,k O M K,k E J F]), ([N K Q R,N L M Q,N D E F,N I L Q,P E I L,P B D F,P F G O,P M S T,N J K Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k O L K,k O M J,k E K D,k E S E,k F A A,k D M I,k F B J,k F D D,k J M D,k J O M,k F B I,k F B R,k F D J,k G D F,k L J A,k G O Q,k O K J,k L G D,k A M R,k E G S,k G O O,k E F K,k M Q O,k L G K,k O M M,k A O F,k B D L,k D R F,k E E O,k E E J,k L G Q,k L G M,k E F T,k E J B,k G G K,k M O T,k F G Q,k I Q G,k D O D,k J L J,k J Q S,k L A J,k F L S]),
  ([N L M Q,P E I L,P M S T,N D E F,N I L Q,P B D F,P F G O,N J K Q],[k A A D,k A A E,k A A G,k A A M,k O L K,k O M O,k D M I,k M A J,k F B I,k F D J,k G R E,k L G D,k E T I,k L R F,k G O O,k E J B,k J L T]), ([P L M Q,N D E F,P F G O,P L Q R,N J K Q,P F I L,P M S T],[k A A A,k A A G,k A A M,k A A O,k A A R,k A A S,k O L K,k D K R,k D M I,k D M F,k D D I,k F R O,k G R M,k G T F,k F B I,k D L F,k D D G,k L E D,k D L G,k E E O,k G O I,k K I G,k L S L,k L F D,k L F L,k L S K,k I O L,k E A F,k F A A,k I J A,k L E B,k F Q E,k D S T,k K O B]),
  ([N D E F,N I L Q,P M S T,P B D F,P F G O,N J K Q],[k A A G,k A A I,k A A M,k O L K,k O M J,k D M I,k F B I,k L F F,k O M R,k O M Q,k B F A,k E G D,k J L S,k A O D]), ([N G I L,N D F I,N I L Q,N K Q R,N E G J,P I L M,P F I L,N E F I],[k A A G,k A A M,k O L K,k M S L,k D M I,k E F M,k F D J,k L L Q]),
  ([N E I L,P D J K,P F G I,P M S T,P L Q R,P F I L,P Q R T,N L M Q,N I L Q,N K Q R,N E G J,N E F I,N D E J,P B D F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k O L K,k B M J,k E O B,k E O Q,k E O D,k E G G,k D M I,k G S D,k G D I,k B J M,k K L E,k F B T,k F D J,k D B O,k O M T,k E M T,k F D D,k K L F,k B G L,k F Q G,k G I F,k G R O,k A S F,k D R Q,k B G O,k E F Q,k A S E,k E M D,k I B B,k I B K,k F I M,k D O K,k I R T,k I T B,k L G R,k F J A]), ([P D E G,N A B D,P M S T,P D J K,P F G I,P G I L,P I J O,N D E J,P L Q R,P F I L,P Q R T,N L M Q,P I L M,P A D E],[k A A E,k A A G,k A A L,k A A M,k A A R,k O L K,k B M O,k B T R,k G I F,k G L D,k G R Q,k E G G,k D M I,k G S D,k B T Q,k I B B,k A M R,k I B E,k M A J,k F D J,k F L E,k M S M,k K K E,k A S F,k E G L,k A S E,k L T D,k D O K,k L K M,k J D E,k F J D]),
  ([N A B D,P I L M,N E F I,N K Q R,P L Q R,P F L M,P M S T,P D J K,P G I L,P F G I,P I J O,N D E J,P F I L,P Q R T,N L M Q,P A D E,N D G J],[k A A D,k O O B,k D O D,k E F K,k G E I,k G G F,k K G L,k M M O]), ([P A B D,P G J K,P F I L,P L Q R,N L M Q,P B D F,P M S T,N K Q R],[k M R S,k M Q O]),
  ([P D E G,P D J K,P M S T,P F G I,N A B D,N D E J,P L Q R,P F I L,P Q R T,N L M Q,N I L Q,N K Q R,N E G J,N E F I,N E I J,P B D F],[k A A K,k M S T,k O O A,k G D I,k G A A,k M S L,k D R O,k E F T,k O O B]), ([N K Q R,N L M Q,P M S T,N I L Q,P B D F,N J K Q,P F G O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k O L K,k E K D,k E O J,k F A A,k F D B,k O M J,k O M S,k D M I,k F B J,k F D D,k G A M,k F R T,k F B I,k F B R,k F D J,k L J A,k E K Q,k L F F,k L G D,k B S G,k F S B,k O O E,k F S K,k B S F,k K F B,k K F D,k F S T,k A Q J,k O O F,k D R K,k E F K,k E F M,k K M T,k L L Q,k B T J,k L R F,k O O D])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N L M Q,N I L Q,P M S T,P B D F,N J K Q,P F G O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k O L K,k O M S,k O O G,k D M I,k M A J,k F B I,k F B M,k F D J,k L F F,k L G D,k D K O,k G S M,k F S K,k G I R,k E O A,k L R F,k K F D,k I S R,k E F T]), ([P G I L,N D E G,N I L Q,N B L M,P L S T,N D I J,N E F M,P B D F,N E L M,N F L M,P F I L,N E F I,P K Q R,P E G L,P F G I],[k A A A,k A A G,k A A L,k A A M,k A A R,k O L K,k B G L,k G R T,k D M I,k D D I,k L E D,k L S K,k F B R,k D D G,k E L I,k M B S,k D E B,k J G J,k K G M,k M D L,k E J K,k M D M,k I R E]),
  ([P B D G,N D E G,P K Q R,N B L M,N I L M,N A I J,N I L Q,P F G O,N E F G,P L S T,P D G J,N F I J,N E I J],[k A A A,k A A G,k A A M,k A A R,k O L K,k I R E,k M D E,k D M I,k D D I,k L S K,k F B I,k D D G,k L F D,k J G J]), ([P A B D,N F L M,N A F J,P D E F],[k A A K,k A A L,k A A R,k F E F,k I F L,k K G B,k E G G]),
  ([N D E G,P K Q R,N I L M,N B L M,N A I J,N I L Q,P F G O,N E F G,P L S T,P B D G,N D I J,N E F M,P B D F,N E L M,N F L M,N E F I,N G L Q],[k A A A,k A A D,k A A L,k A A R,k E L J,k E F R,k E K Q,k K G O,k L E D,k O O J,k O O K,k L L J,k E J K]), ([P K Q R,P L S T,N E F G,N I L M,N F L M,N B F J,N B L M,N A I J,N I L Q,P F G O,N D I J,N E F M,P B D F,N E L M,N E F I,N G L Q,N A B D],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k O L K,k M D Q,k E K Q,k D M I,k D D I,k O O M,k F D J,k D D G,k I R J,k L D T,k E M K,k L E B,k L L J,k B O R,k G R T,k L L L,k L S K]),
  ([N I L Q,N J K Q,P B D F,P F G O,P M S T],[k A A A,k A A G,k A A K,k A A M,k A A R,k A A S,k O L K,k O M J,k O M S,k O O I,k D M I,k D M E,k F R T,k D E T,k F R O,k G K I,k G M G,k G R M,k G T F,k G T T,k E Q A,k F B I,k F D J,k D L B,k I O S,k J F D,k M E G,k J R L,k E K T,k L F F,k D L G,k I O Q,k J G L,k G S D,k F S B,k O O L,k O O O,k E A F,k E K D,k I I R,k J G A,k J Q E,k F K D,k D O K,k G E D,k J J K,k L K L,k A S E,k K J O]), ([N K Q R,N D J O,N F I L,N E F G,N B I L,N J K Q],[k A A B,k E K D,k F A A,k I T T,k M Q K,k D O K]),
  ([N J K Q,P F G O,P B D F,P M S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k O L K,k O M J,k O O Q,k D D F,k D M I,k F R K,k G K E,k G R F,k G S O,k L T B,k F B I,k F D J,k A G F,k A M G,k D Q T,k E G D,k K I R,k B R E,k E I L,k E L K,k D G F,k M B I,k F J T,k B R D,k D G E,k D E O,k I A S,k G A L,k G D Q,k E O O,k L G D,k L K F,k I T L,k J E G,k J T G,k O O R,k K T G,k M A J,k D R S,k G O O,k L K T,k E F E,k F K M]), ([N F I L,N A B D,P B D F,P F G O,P M S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A R,k A A S,k O L K,k O M J,k O O S,k D D F,k D T S,k E I L,k D M I,k D I A,k I A M,k F B I,k L F F,k L F T,k G K E,k L T B,k D Q T,k I T O,k J I E,k D G F,k F Q R,k F J T,k E I Q,k D G E,k L F L,k J A D,k L D L,k G D Q,k F R M,k I A S,k L K D,k L K F,k L G D,k E K L,k F B E,k J E G,k J T D,k J T I,k D O L,k J I M,k I L S,k D Q G,k D Q I,k L D E,k L E F,k E J K,k D S M,k I D S]),
  ([N B I L,P D G J,N A B D,P F I L,P L Q R,P J K Q,P E G K,P I L M,P F G J,P B G J,N G J O,P M S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A S,k M K T,k D D F,k J A E,k G S O,k I A I,k J I A,k D I A,k G S L,k I A M,k K A M,k M L K,k D O L,k E K K,k J I Q]), ([N B F L,P B D G,P I L M,P B I L,P D G J,P J K Q,N G K O,P F I L],[k A A A,k A A E,k A A G,k A A I,k A A S,k A L D,k D E O,k I R E,k F A O,k L I D,k M K J,k F Q T,k I L E]),
  ([P B D G,P B I L,P J K Q,N A B D,P I L M,N D E G,P L Q R,N G K O,P F G J,P D G J,P M S T,P F I L,P B G I],[k A A A,k A A B,k A A E,k A A G,k G K D,k B R B,k O Q B,k A I T,k F A S,k G I S,k G F A,k L G O,k I R E,k G I Q,k L S O,k M K M,k M M A,k F K D]), ([N G J K,N D E G,P L Q R,P J K Q,P M S T,P F L M,P I L M,N A B D,P F I L,N D F I],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A S,k O L K,k D D L,k G S O,k D A R,k E D T,k E J K,k E Q M,k E T T,k D M I,k D D K,k D A Q,k A L S,k E Q A,k F B I,k E F O,k O Q A,k O Q D,k D O F,k M L B,k J T B,k K A K,k A B K,k F K D,k F M S,k J J K,k K B S,k A Q S,k D O G,k K L D,k J B G,k J D D,k G A A,k G I E,k G I T,k A R B,k J S R,k K J K,k L I D,k E G G,k G B K,k M M E,k L B J,k E E O,k K O D,k L A F,k E I K,k L T I]),
  ([N D E G,P F L M,P J K Q,P M S T,P L Q R,P I L M,N A B D,P F G I,P F I L,N D F I],[k A A B,k A A D,k A A G,k A A L,k A A S,k O Q E,k E F K,k G S O,k L L O,k G M J,k K G L,k M M D,k G O S,k G E M,k L I A,k A Q I,k E E J,k E G G,k M M E]), ([P I L M,N A B D,P M S T,P F G O,P B D F],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k O M J,k O O S,k O O T,k F B J,k I A I,k B R B,k G D I,k G S O,k G D F,k B R A,k E G S,k B M J,k O Q F,k G S D,k A M R,k F S B,k M S L,k B T G,k B T R,k G I F,k F T I,k B T Q,k E M K,k F T K,k K K D,k E G G,k I R B,k I R F,k L I A,k J D G,k G I T])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P D E G,P F G L,P J K Q,N D F J,P L S T,N I L M,N D F G],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A R,k A A S,k M S T,k A M R,k E G S,k I A I,k E I Q,k G K I,k G T F,k L D L,k J F E,k J G L,k F S B,k I R J,k E M K,k L E B,k L L J,k G R T,k L S L,k E L M,k M F E,k B M Q,k K K K,k G S E]), ([N F G J,P L S T,P J K Q,P F G I,N D E G,N I L M,N D F J],[k A A A,k A A D,k A A G,k A A L,k A A R,k A A S,k A T G,k L R E,k E F K,k E Q M,k A Q I,k F R O,k G K I,k G R M,k G T F,k L L J,k E G G,k K I M,k G Q F,k K G B,k L S L,k L L T,k J G D,k K I E,k D Q A,k D S T,k E B G,k F O G,k I M Q,k L K L,k K J M]),
  ([P D E F,P E J K,P J K Q,P E F L,P L S T,N B L M],[k A A G,k A A K,k A A S,k G K L,k J F D,k L K L,k K J M]), ([N I L S,P L S T,N E L M,N G J K,N B L M,N A B D,N E F G,P B D F,P F I L,P J K Q,N F L M,P E G K,N G M Q,P F G O],[k A A A,k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k M E G,k L S G,k D A R,k E D T,k E J K,k E T T,k D D I,k L E D,k L S L,k K I J,k L G F,k F B E,k D A Q,k D D G,k I A Q,k L F M,k F R O,k D B E,k K M I,k J F L,k K F T,k J F G,k E G G,k O Q K,k E E O,k I O L,k J G B,k K I G,k I E J,k I E K,k D O R,k E I K,k D Q R,k D S M,k L T I,k J A L,k J T A,k F I G,k K T M]),
  ([N A B D,P F G O,P B D F,P M S T],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k O M J,k O O S,k O O T,k O Q G,k D M I,k F B J,k D D I,k D M E,k G S O,k L R E,k F B I,k G D F,k I A Q,k D L B,k F R O,k G K I,k G M G,k G R M,k G T F,k G T T,k E G S,k L G B,k D L G,k I O S,k J R L,k K I O,k L E D,k E I D,k J F M,k D O G,k E I Q,k O Q I,k K I J,k O Q J,k B D T,k B O L,k L E B,k G S E,k D A R,k E J K,k D A Q,k E F O,k O Q L,k G F F,k M D E,k K A K,k D O F]), ([N F L M,P E G I,P J K Q,P A B D,P L Q R,P F J K,P M S T,P F G O],[k A A A,k A A G,k A A R,k A A S,k O L K,k L G F,k G T B,k L E D,k D M E,k F R O,k G K I,k G R M,k I A S,k D L B,k I O Q,k D L G,k O O L,k M F S,k E E O]),
  ([P D G K,N D E F,P L Q R,P G K L,N D F L,P G K Q],[k A A G,k J M B,k J T D,k G O Q]), ([P B D G,N Q R T,P I J Q,P A B D,P D G J],[k A A G,k F G J,k I F S,k F A L,k F R I]),
  ([N D E G,P F G O,P M S T,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A S,k O L K,k O M J,k O O S,k O Q M,k D D F,k E F K,k D M I,k D D L,k I A I,k I A M,k F B I,k L F T,k F G E,k E I Q,k O Q O,k F G F,k G T F,k F A Q,k M Q O,k M R D,k D A R,k E J K,k F B D,k D A Q,k O Q R,k E F O,k E B B,k K M O,k O Q Q,k F F F,k F E I,k J S E,k K S D]), ([P F G O,P M S T,P B D F],[k A A B,k A A D,k A A I,k A A K,k A A L,k A A M,k A A O,k O M J,k O O S,k O Q M,k O Q S,k F B J,k A B D,k F F S,k F E J,k F E K,k F E L,k I B K,k F I L,k E G S,k E M F,k E M K,k B M O,k F Q J,k F Q K,k I R B,k K K D,k E G G]),
  ([P L M Q,P A B D,P D E F],[k A A G,k A A K,k A A L,k A A R,k A A S,k F E E,k F R O,k G T F,k E L O,k O O L,k I O Q]), ([P J K Q,P A B D,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A S,k O R A,k F E D,k F E F,k F E I,k L R E,k E L K,k K F D,k K S E,k B R B,k O J E,k O G R,k F Q T]),
  ([P I L M,P F I M,P M S T,P K Q S,P A B D,P B D G,N D G K,N E F M,P E G I,N L M O],[k A A E,k A A G,k A A I,k K G L,k M J Q,k E J F,k M A J,k F G I,k I D I,k E J L,k F Q R,k L O G]), ([P A B D,P B D G,P M S T,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k O L K,k O R A,k O R B,k F E D,k F E F,k F E G,k D M I,k F A Q,k F D D,k E L K,k E L S,k K F D,k F B M,k F D J,k F G K,k M R S,k B Q S,k D K O,k E F K,k O R D,k E O A,k L R F,k F E R,k E F T]),
  ([N I L M,N J K Q,P M S T,N L M Q,P B D G,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k O L K,k D F A,k E R K,k E T I,k M S T,k A G M,k D M I,k F S B,k A M T,k E F K,k O O I,k F D J,k K I Q,k L R F,k B T J,k E J B,k E L E,k M T O,k E F M,k I S T,k L E D,k K F B,k G I R,k F A A,k M A J]), ([P G I L,P F L M,P D J K,N K Q R,P E G I,P M S T,P D E F,P I L M,P B D G,P F G I,P F G L],[k A A K,k G G F,k K G L,k G E I,k O R E,k L D Q,k O I M,k F S K,k F S D,k O M E,k M M O])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P F I L,P G J O,P I L M,P D E F,P A D E,P E G I,P Q R T,P E G L,P M S T,N G I L],[k A A G,k A A M,k A A S,k O L K,k B R B,k D M I,k G S S,k F D J,k L L Q,k L M A,k G S O,k B G T,k O I R,k B G S,k O I I]), ([N D E G,N J K Q,P B D G,P D E F,P M S T,N L M Q,N E G O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k O L K,k A M Q,k A M T,k O R E,k O R F,k D R M,k D G O,k E F K,k E S Q,k D M I,k F D D,k E G S,k M K D,k F D G,k B I D,k F K O,k F D J,k M A J,k B T S,k E K D,k E L R,k F A A,k F D B,k E F Q,k E I E,k L J M,k F K Q,k O R G,k K F B,k E F M,k L L Q,k L M K,k O R I,k E L K,k O L T,k F K L,k I D B,k L J K,k L K B,k F J R,k F J T,k O O R,k J E I,k K A A]),
  ([N G I L,N F I L,N J K Q,P M S T,P B D F,N L M Q,P D E F,P D E G],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k O L K,k E R K,k D G O,k B T T,k E L K,k E M F,k E Q I,k A G R,k D M I,k F D K,k D E O,k F D G,k B T S,k F S F,k F T D,k F R Q,k F D J,k M T J,k E L A,k L D E,k L K B,k E K R,k L L Q,k L M A,k L M K,k L O E,k G K G,k G S B,k G K E,k J E I,k M A J,k K A A,k O O R]), ([N F I L,N J K Q,P D E G,P M S T,P I L M,P B D F,N L M Q,P D E F],[k A A E,k A A G,k A A I,k A A K,k O L K,k O R K,k E S Q,k E L K,k F D D,k B T R,k G T I,k F S J,k F S D,k I Q L,k M A J,k G J F,k E L R,k L J K]),
  ([P L Q R,P D J K,P M S T,P K Q S,N A B D,P D E F,N D E J,P F I L,N L M Q,P Q R T,P D E G,N E G J,P B D F,P I L M,P A J K,P B D I],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k O L K,k G S Q,k B R B,k G D I,k G K J,k G S M,k B G I,k D M I,k F D K,k M S G,k B R A,k M A J,k F B T,k F D J,k F S K,k M S L,k O O F,k E K Q,k E Q E,k B E D,k B E G,k L R K,k K K E,k L E L,k A S F,k D R Q,k E I K,k A S E,k I B I,k L M M,k D O K,k F J F,k I S A]), ([N J K Q,N L M Q,P M S T,P D E F,P B D F,P B D G],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k O L K,k O O S,k O R E,k O R F,k D G O,k F A Q,k E T D,k F D D,k D E O,k F D G,k F S S,k B E L,k O R J,k F T J,k M T J,k O R L,k B I G,k G E M,k G S M,k B G I,k B A Q,k M A J,k D O G,k E A F,k E K D,k E O J,k F D B,k G A M,k O R M,k O I F,k O J I,k F Q Q,k L J Q,k I D J,k F K I,k E M F,k E K Q,k G R R]),
  ([P I L Q,N I M Q,N K Q R,P B D G,P G K L,P M S T,N F G O,P D E F,N E F L,P F I L,P B E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k O L K,k B R G,k K F D,k L R J,k D M I,k B R F,k O M D,k F D S,k F B T,k E G D,k G I L,k L J Q,k L K Q,k F S A,k E K Q,k A K O,k G R R,k D Q J,k E J F,k E M F,k F J B,k F J D,k I Q K,k I T A,k J B T,k J D B,k E J L,k L M B,k K L L,k E F O]), ([N D E G,N E F I,N A B D,P M S T,P J K Q,P I L M,P L Q R,P F I L,N D F I],[k A A D,k B R B,k E F K,k B R A,k B D Q,k O Q F]),
  ([N F G I,P G I L,P E K L,N E F L,P J K Q,P L Q R,P F J K,P D E F,P B D F,P G L M],[k A A D,k A A G,k A A K,k A A L,k E G S,k E K Q,k G D A,k F S A,k L E O,k L J S,k G J J,k K J G,k A L T,k E G G,k I R F]), ([P F I L,P I L M,P J K Q,P E K L,P D E F,P B D F,P M S T,P B D G,P G K L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A S,k B R B,k G K J,k O R B,k A G K,k G D I,k O Q T,k D D F,k I A I,k G S L,k B R A,k G S S,k B Q I,k F S K,k F S I,k O R Q,k E L O,k O I L,k O R R,k M S L,k B T R,k F T B,k B T Q,k E M B,k F T K,k O R S,k B M J,k B M T,k G I F,k G S D,k B Q L,k D Q J,k K K D,k F I M,k E G G,k I R D]),
  ([N I L Q,P G K Q,N G I L,N F I L,N E F G],[k A A G,k A A L,k A A M,k L F E,k D M I,k E K S,k F B T,k L L R]), ([P D E G,N G I M,P J K Q,P F G L,N L M Q,P D E F,P L Q R,N G I L,N F I L,N E F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k M S T,k M T I,k D D F,k I A I,k E L K,k D E O,k F B D,k F S F,k O S A,k L K F,k G K E,k A M G,k I T I,k I T J,k I R L,k K J G,k E M Q,k E M K,k E G G,k M T F]),
  ([P F G I,P L Q R,N L M Q,P D E F,P J K Q,N F I L,N F G O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k O L K,k E R K,k B O B,k E L K,k F R Q,k D E L,k B T S,k F S D,k F S F,k B E M,k D A F,k E L A,k L D Q,k L K F,k B E L,k E L D,k B M R,k O S B,k A Q T,k D R M,k A Q S,k I D B,k F J M,k I R K,k E L O,k L G F,k L K D,k F K Q,k F B E,k K J G,k K J E,k E G G,k E F O,k A Q I,k D A Q,k B B I]), ([P L Q R,P J K Q,P D E F,N F I L,P B D G,N L M Q,N F G O],[k A A D,k A A G,k A A I,k A A L,k E R K,k O S D,k E Q I,k G E I,k G T J,k J L G,k L F G,k E L O]),
  ([N L M Q,P B D G,P D E F,P B D F,P M S T],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k O Q T,k O R O,k D J B,k E O Q,k E S Q,k F A Q,k I A I,k L R E,k F S J,k D E O,k O R T,k E L K,k O S E,k F S F,k F D R,k O G D,k G J R,k L K D,k I R K,k E L O]), ([N G I L,P J K Q,N A L M,P L S T,P F I L,N B F J,P B D G,N F I J,N F G O,N I L Q,N E F I],[k A A G,k A A L,k A A S,k L L O,k D A R,k E J K,k B O O,k I R E,k D Q L,k G I O,k I M T,k L S L,k E L M])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P J K Q,N A L M,P B D G,N B F J,N F G O,N F L M,P L S T,P F G I,N I L M,P F J K,P F G L,P B D F,N I L Q,N E F I],[k A A A,k A A G,k A A L,k A A R,k A A S,k G D S,k L F G,k L E D,k O S G,k G B O,k G R T,k O Q I,k L S L,k O Q J,k E L M,k A K Q,k L E B,k D Q J,k E J K,k I M T,k I R E]), ([N D E G,P G I L,P L S T,N A B D,N E F M,N F L M,N E L M,N B L M,N J K Q,N I L Q,N D I J,P F I L,N E F I,P B D F,P F G I,N G L O],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O L K,k E F Q,k D M I,k F D K,k L E D,k O O J,k E Q A,k F D J,k E L E,k E A F,k E K D,k L R R,k I I R,k J G A,k J Q E,k F K D,k D O K,k G E D,k J J K,k L K L,k A S E,k K J O]),
  ([P G I L,N A B D,N B L M,N J K Q,N F G O,P F G I,P L S T,N E F M,N F L M,N E L M,N I L Q,N D I J,P F I L,N E F I,P B D F,N G L O],[k A A A,k A A G,k A A K,k A A M,k A A R,k A A S,k O L K,k B M T,k G R T,k L E A,k O S J,k D M I,k D D I,k L S L,k F T B,k J F E,k M S T,k F D J,k D D G,k E L M,k E M J,k F R O,k L D T,k B M Q,k J G I,k E M D,k E M E,k G S E,k D Q J,k J G S,k B Q R,k L S K,k K K L,k I M T,k E K D,k A S E,k I R T,k D O K]), ([P B D G,P D E F,P B D F,P M S T],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k O Q T,k O R E,k O S F,k D D I,k D M E,k D L A,k F R O,k G K I,k G M G,k G R M,k G T F,k G T T,k I A S,k D D G,k D L B,k D K T,k J F D,k J G R,k J R L,k L E D,k D L G,k I R K,k E L O,k J G L,k L D J,k L D L,k B Q A,k F R R,k F S B,k G S O,k E K Q,k O S I,k O S K,k L L J,k E J K,k F A A,k I R E,k G I O,k J G J,k L S K,k E L I]),
  ([N G I L,N D E G,N E F M,P F I L,P D E F,P A D E,P E G I,P E G L,P M S T,N J K Q,N L M Q],[k A A B,k A A E,k A A G,k A A K,k E T I,k A G M,k B R B,k G S M,k O R O,k B R A,k M A J,k A G O,k B G B,k F A A,k F D B,k K F B,k O R I,k E D B]), ([P D E F,P M S T,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k O L K,k O Q T,k O S L,k D M I,k E T D,k A G O,k A G R,k A I F,k A I J,k E A T,k F D J,k F S S,k E B T,k J G T,k J R O,k B E L,k A T O,k B T S,k D R M,k D O F,k E D D,k F E D,k F E F,k F E G,k O R A,k O R B,k E L K,k K F D,k O S M,k B G L,k K G L,k F E R,k L R F,k E F T]),
  ([N I J O,N D E G,P M S T,N L M Q,N J K Q,P B D F,P F I L,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A R,k O O S,k O S O,k B T K,k E F K,k E Q E,k D D I,k E E M,k B T J,k G B O,k B D L,k G M L,k A T Q,k D S D,k E I A,k G O A,k L T R,k A T O,k G M Q,k E I J,k E J K,k F A A,k F F T,k I G L,k I I B,k M A J,k D O F,k F K B,k F Q D,k J F R,k K M K,k L O L,k E I I]), ([N D E G,N L M Q,P F I L,P B D F,N J K Q,P M S T,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k O L K,k O O S,k O S O,k O S Q,k D G O,k E F K,k D M I,k F D K,k F D D,k E E M,k F D G,k B G O,k F B R,k F D J,k B D L,k G Q D,k B G L,k L R F,k G O A,k L R R,k B T R,k G D I,k G G F,k G M J,k G O E,k M Q I,k G Q M,k B T Q,k D S E,k E G S,k M A J,k F M B,k E K D,k L R K,k O M L,k L E M,k L E Q,k E I K,k B A E,k M M Q,k B A K,k D O K]),
  ([N L M Q,P G I L,P F I L,P B D F,N J K Q,P M S T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k O L K,k O S O,k O S R,k D G O,k B T G,k F D K,k A M R,k F T B,k M S T,k F D G,k G B S,k D T F,k E M B,k B T R,k G S M,k O J R,k B M G,k B T Q,k M A J,k F O R,k E E O,k F T K,k E S E,k F D B,k L Q L,k K F E,k L R R,k M S A]), ([P D F G,P G I L,P B D F,P L S T,N G L M,N E L M,N J K Q,P E F G,N B L M],[k A A D,k A A R,k G B O,k J F K,k B M I,k M B O,k E S E,k K I J,k L D J,k M E K]),
  ([P G I L,P F I L,N J K Q,P B D F,P M S T],[k A A A,k A A D,k A A G,k A A L,k A A M,k A A R,k A A S,k O L K,k O O S,k O S O,k O S S,k D M I,k I A G,k D M E,k E E M,k F R O,k G K I,k G R M,k G S L,k G T F,k G T T,k F B T,k F D J,k F E A,k D L B,k L E D,k D L G,k E E O,k O S T,k G O I,k E G S,k L S L,k F O B,k K I E,k L M A,k L M B,k L M D,k B O O,k E I A,k D T D,k M E T,k K I J]), ([P G J K,P F I L,P B D F,P E F G,N G I L],[k A A B,k A A E,k A A G,k A A I,k A A M,k A A R,k A A S,k O L K,k G M Q,k E J F,k E M F,k D M I,k L L J,k G T Q,k B D L,k F D J,k G D I,k D J A,k A S S,k F D S,k E I A,k G O F,k L L Q]),
  ([P F I L,N J K Q,P M S T,P B D F],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A R,k A A S,k O L K,k O O S,k O S O,k O T A,k D M I,k I A G,k E E M,k E M F,k F B T,k F E A,k O T B,k B D L,k E M K,k E Q M,k F A A,k L M E,k L M F,k B D S,k M A J,k D L I,k G O E,k D L G,k E T I,k F R O,k G K I,k G R M,k K I J,k M E T]), ([N I L M,N G I L,N J K Q,P M S T,P B D F],[k A A A,k A A G,k A A L,k A A M,k A A R,k A A S,k O L K,k E T I,k E T K,k O T D,k D M I,k I A G,k L L J,k F R O,k G K I,k G R M,k D L G,k L D L,k F B T,k F E A,k E Q M,k L M E,k L M F,k M E T]),
  ([N G J K,P I L M,P M S T,N J K Q],[k A A E,k A A G,k A A I,k A A S,k F A A,k D E O,k I A S,k M A J,k M T J,k M J Q,k M K D]), ([P D E G,P F J K,P B D F,N L M S,P K Q S,P M S T,P E F L,P I L M,P E G I],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A S,k O L K,k O S O,k A Q G,k F A S,k M A J,k F T D,k F T F,k D M I,k A M R,k G A A,k F T J,k L Q E,k F D J,k K F K,k E M O,k D R G,k E F A,k L O G,k I D D,k L F A,k F J T,k J E E])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P D F G,N G L Q,P F J K,P M S T,P B D F,P K Q S,N L M S,P F G I,P G K L],[k A A E,k A A G,k A A M,k A A R,k O L K,k O S O,k G B Q,k I Q J,k G B T,k M A J,k D M I,k E Q S,k F D J,k L O G,k L O Q,k G G S,k G D A,k K I A,k L E Q,k E F A]), ([P L Q R,P F J K,N G I L,N L M Q,N F G J,P M S T,P B D F,P K Q S,N L M S,P G K L,P E G L],[k A A B,k A A G,k A A I,k A A M,k O L K,k O S O,k L D B,k G Q M,k D M I,k E E J,k O T I,k F D J,k D S B,k E I A,k E I F,k A E D,k L L Q,k L M K,k G R F,k L T B,k K G T,k E G D,k F L L]),
  ([N L M S,N G I L,P B D F,P M S T,N J K Q],[k A A B,k A A E,k A A G,k A A I,k A A S,k O L K,k E T J,k O Q T,k O S O,k O T D,k F A S,k M A J,k B T T,k E M F,k M A T,k F D D,k D E L,k O T F,k E E M,k E E Q,k E K D,k E S E,k F D B,k B T S,k L D E,k J M D,k O T G,k E F Q,k O T J,k O F A,k O F M]), ([N G I L,N J K Q,P B D F,P M S T],[k A A G,k A A I,k A A S,k O T E,k O T K,k E M F,k D E O,k I A S,k G K D,k M J Q,k M K A,k M K D]),
  ([P L M S,N J K Q,P B D F,P M S T],[k A A G,k A A I,k A A S,k D L I,k O O S,k O S O,k O T D,k O T L,k D L G,k E E M,k E I L,k B M L,k G T I,k B M O,k E R K,k A T D,k G K I,k G R M,k G T T,k O S T]), ([N D E G,P D J K,N D F J,N F I L,N K Q R,P I L M,P M S T,P G I L,P B D F],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k B M L,k O S O,k J M F,k J M I,k E F K,k F D K,k D J Q,k G M E,k J M G,k E E L,k B G L,k B O J,k D J D,k D J A,k A I J,k M Q I,k E Q M,k F D T,k F D S,k G E I,k G Q E,k G Q D,k L I O,k M O O,k B A M,k G I E,k B A K,k J B I,k D O K]),
  ([N J K Q,P M S T,P B D F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k O L K,k O S O,k O T D,k O T L,k O T M,k D M I,k F D K,k E I L,k B M L,k E R L,k M A J,k F D J,k E R D,k B T R,k E K D,k E S E,k G T M,k G D R,k O T O,k F T K,k K F E,k E F A,k L F O,k L I O,k J D M,k O E K]), ([N F I L,P F J K,P B D F,P G I L,P I L M,P M S T,P D E G],[k A A D,k A A G,k A A S,k B T R,k O S O,k O T Q,k G K O,k G T M,k L F G,k B G J,k L F M,k B G I,k O E M]),
  ([P F I L,P G L Q,P D E G,P M S T,P I L M,N E I J,N D E F,P E F I],[k A A G,k A A K,k A A S,k O J R,k A Q R,k F T Q,k G B I,k L Q O,k K O S,k O J I]), ([P G I L,P D E G,P I L M,P B D F,P M S T],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A S,k O L K,k B T R,k G K O,k O S O,k O T Q,k B T G,k G T G,k B T Q,k B G J,k A M R,k D J B,k F T K,k B G I,k E M K,k G B S,k F D S,k M T B,k B M G,k E E O,k O T S,k O T R,k E I Q,k I R G,k A L T,k G J B,k G J J,k E R O]),
  ([P L Q R,N E I L,P E F G,N L M S,P D E G,N D E F,P J K Q,P F K L,N G I L,N F L O,N L M Q,N F I L],[k A A G,k A A I,k A A K,k M T I,k E M F,k F T F,k L Q D,k M T E,k F T K,k I T J,k L O S,k G K E,k E R F,k K K S]), ([P D E G,N L M S,P I L M,P M S T,P B D F],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k O Q T,k O S O,k O T Q,k O T T,k E S R,k F A S,k M A J,k D E L,k D E O,k F D A,k F B J,k I A D,k I A S,k A M R,k A O A,k B T T,k E J F,k E M F,k F T R,k D J A,k B O A,k D A F,k A Q E,k A S S,k B D L,k F T E,k F T F,k I Q I,k B R D,k B R K,k B J B,k G A A,k G D I,k E T R,k L Q E,k E F E,k E F F,k Q A A,k G A J,k O L M,k G O S,k E O F,k F D R,k L J I,k O K D,k O L L,k E F B,k O K B,k K K G,k G K G,k E I R,k A M M,k I T Q]),
  ([N E M Q,N G K O,N L Q R,P B D F,P E F G,P G K L,P I L Q,P J K Q,P E F J,P E G J],[k A A A,k A A B,k A A E,k A A L,k A A R,k A A S,k O L K,k K O T,k K Q I,k K Q M,k D D F,k I A D,k E I Q,k E Q M,k D J A,k I Q S,k F D S,k G G M,k K F I,k K F J,k F A G,k E I B,k G J T,k I R M]), ([N G L Q,N L Q R,P I L M,P J K Q,P B D F,N F G O,N L M R,P I L Q,N D E F,N D E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A O,k A A S,k O L K,k E R E,k E E M,k E F K,k F A R,k I A I,k D E O,k F D A,k F D K,k F B G,k B D L,k L O F,k L O E,k G O F,k B O O,k E F M,k E I L,k E F A,k Q A D,k F Q F,k G I E,k K R D,k A F L,k A K L,k I S E,k A T Q,k E I A,k E I B,k A T O,k G M Q,k K F J,k E D T,k E J K,k A F J,k I D E,k D O F,k O D A]),
  ([P G L Q,P I L Q,P M S T,P F G I,P B D F,N G L O,P E G L],[k A A A,k A A E,k A A I,k A A K,k A A R,k A A S,k O L K,k O Q T,k O S O,k I A D,k E E M,k D J A,k F D S,k G M S,k K S T,k E I E,k G B Q,k I Q J,k L O I,k G G M,k D G F,k E G D,k D G E,k G A L]), ([P D F G,N E I L,P B D F,P E G L,N B I M,P J K Q,N G L Q,N L M O,N B I L],[k A A A,k A A B,k A A L,k I T M,k J A E,k E R A,k L E O,k I R M,k J E M,k E I Q,k E Q M,k I Q R,k K F L])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P I L Q,N L M R,P M S T,P I L M,P B D F,N D E G],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A S,k O L K,k O Q T,k O S O,k O T Q,k E F K,k F A R,k D E O,k D L A,k E E M,k D I A,k D J B,k F D S,k G Q D,k B T T,k E Q I,k B T S,k E F Q,k Q A F,k Q A E,k G K E,k G R F,k L T B,k D Q T,k D T I,k K F J,k F J T,k F Q B,k Q A G,k E I B,k E I E,k L M L,k K G T]), ([N E I L,P E G L,N D E G,N K Q R,P E F G,P G K L,N I L Q],[k A A G,k A A L,k A A M,k B G L,k K F J,k D M I,k E Q S,k F B T,k K L B,k L L R,k E F O]),
  ([N G I L,P D F G,N D E I,P B D F,P J K Q,N I L Q],[k A A A,k A A B,k A A L,k E Q J,k L L O,k I Q J,k E Q M,k G G K,k J L E]), ([P D F G,N G L Q,P I L M,P B D F,P J K Q,P E G I,N D E I,N I L Q],[k A A D,k A A G,k A A L,k A A S,k Q A K,k B T G,k B T R,k G G F,k G B S,k B T Q,k E Q M,k G D A,k L E O,k E I Q,k I Q R,k I R G,k K Q I,k J B Q,k G I E]),
  ([P B E I,P F G K,P E F G,P J K Q,P M S T,P E I L,P I L M],[k A A A,k A A G,k A A S,k O L K,k B J S,k J B K,k G G S,k G I E,k L S O,k K O M,k F B E]), ([N E M Q,N B E I,P B D F,P J K Q,P E F J],[k A A A,k A A L,k K O T,k K Q M,k E I Q,k I Q S]),
  ([N F J K,N D G O,P F G J,N K Q R,P E M Q,P D G J,N G K O,P I L M,P E I L,P B D F,N F I J],[k A A E,k A A G,k A A I,k A A L,k A A S,k B J S,k D E O,k E D Q,k E I Q,k F Q F,k B J Q,k F A O,k A I O,k A T T,k A F K,k I D E,k D O F,k O B T]), ([N G L Q,N D E G,P M S T,P I L M,P B D F,N I L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k E F R,k O Q S,k O S O,k O T Q,k D E T,k E F K,k E E M,k D I A,k I A I,k F A Q,k O I L,k B D L,k Q A J,k G O A,k G A A,k Q A L,k A T Q,k D S D,k E G S,k A T O,k G M J,k L L O,k L L R,k E F L,k E G T,k E J K,k E I B,k B D S,k Q A M,k Q A O,k Q A Q,k L F G,k L G F,k F M F,k M Q T,k O Q E]),
  ([N L M S,P I L M,P M S T,P B D F],[k A A D,k A A G,k A A O,k A A S,k O T Q,k Q A B,k D M F,k I A S,k E F K,k D M G,k D L E,k Q A I,k O I L,k Q A R,k D A B,k G Q M,k K L A,k B G K]), ([P I L M,P M S T,P B D F],[k A A G,k A A I,k A A S,k Q A S,k D E O,k I A S,k G K D,k G T I,k M J Q,k E M F,k M K D,k M K A]),
  ([P D E J,N E G I,P L S T,P G I L,N D E F,N A L M,N B G J,N B L M],[k A A D,k A A G,k A A K,k A A S,k M G I,k I R F,k E M J,k G J E,k L S L]), ([P D E G,P L S T,P J K Q,N D E F,N I L M],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A R,k A A S,k M S T,k F R O,k G K I,k G T T,k J F E,k J G R,k I R L,k E M K,k J G Q,k L L J,k F T B,k D T F,k Q B A,k E G G,k K G F,k K K K,k F O Q,k L Q J]),
  ([P G J K,N G M Q,P J K Q,N B L M,P B D F,P E J K,P E F G,N E L M,N I M Q],[k A A D,k A A L,k A A R,k L L T,k K I M,k K I E,k M G K,k E G S,k E I Q,k J F K,k L E T]), ([P E J K,N F G K,N K M S,P L S T,P B D F,N I L M,P J K Q,P E F G,N I M Q,P E G I],[k A A A,k A A G,k A A L,k A A M,k A A S,k O L K,k K L Q,k L R E,k D M I,k B G Q,k F R O,k G K I,k G R M,k F B I,k G Q Q,k D B S,k Q B D,k B O G,k D A R,k E Q M,k D A Q,k M E T]),
  ([N I L S,P J K Q,N I L M,P L S T,N K M S,P B D F,N D E F,P E F G],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k Q B B,k L R E,k L S G,k I A D,k L S L,k E F K,k D L A,k F R O,k G K I,k G R M,k G T F,k E O T,k E S T,k F B E,k D K T,k L E D,k B L F,k B S E,k D B F,k J F I,k J F O,k K I F,k A T K,k Q B E,k A R Q,k E G G,k D S Q,k A O I,k A Q I,k B A G,k B B E,k M G G]), ([P M S T,P B D F],[k A A A,k A A D,k A A G,k A A L,k A A R,k A A S,k O L K,k O Q T,k O S O,k O T Q,k Q A T,k I A G,k D M E,k E E M,k L R E,k D L B,k G K I,k G M G,k G R M,k G T F,k D L G,k J G R,k J R L,k K I O,k Q B B,k Q B F,k E F K,k D F R,k G Q F,k M D G,k L L J,k K G G,k E Q M,k M B J])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N F J K,P L M Q,N K Q R,P F G K,P F G M,N I L M,N B L M,P B D F],[k A A A,k A A G,k A A L,k A A R,k A A S,k M E G,k Q B G,k E I Q,k D D I,k G R M,k K G G,k J F M,k I A Q,k K I F,k K I O,k L G A,k F B B,k I Q S,k F B D,k L S F,k M B D,k G G Q]), ([P I L S,P L S T,N A I J,N I L M,N D E G,N F L M,P B D F,N E I J,N D I J,N I L Q,N E F G,P D G J],[k A A A,k A A R,k D F R,k L E D,k M D G,k M D E,k M D F]),
  ([P L S T,N I L M,P E G I,P J K Q,N B L M,P B D F,N G J K],[k A A A,k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k Q B G,k L R E,k I A I,k D A R,k E J K,k E M K,k E Q M,k D D I,k D G R,k J G R,k D L A,k F R O,k G M G,k G R M,k G T F,k D A Q,k I A Q,k D B B,k I R L,k I R M,k D K T,k I O S,k J R L,k K I O,k L E D,k E F O,k E F S,k E I B,k E I G,k G Q Q,k Q B I,k K I J,k L D L,k B D S,k G S O,k Q B J,k L S F,k L S G,k L S L,k F B B,k F B E,k K F T,k K M I,k J F G,k E G G,k O Q K,k E E M,k E E O,k O Q L,k M F O]), ([P D E F,P G K Q,P E G K,N B L M,P E F L],[k A A G,k A A K,k A A S,k F S L,k J F D,k L K L,k K J I]),
  ([N I L S,N F I K,P B D F,N B L M,P J K Q,P F J K,N L S T,P K O T],[k A A G,k A A S,k L T E,k L S L,k E I K,k L F M,k J F L]), ([N I L M,N G J K,N B L M,P J K Q,P E G I,P B D F],[k A A A,k A A G,k A A K,k A A L,k A A R,k A A S,k Q B K,k L R E,k I A I,k D A R,k E J K,k E M K,k E Q M,k E T T,k D D I,k D G R,k J G R,k I A D,k G R M,k G T F,k M B D,k D A Q,k D D G,k D B B,k I R L,k I R M,k L E D,k F B D,k E F O,k E I B,k E I G,k D B F,k Q B I,k K F T,k L D K,k K I J,k Q B L,k E E O,k K I G,k Q B M,k F O E,k G D J,k I E K,k E I K,k D S M,k L T G,k J T A,k G O J]),
  ([N F I L,P A B G,P F J K,P B G J,P L M S,P F L M,P J K Q,N D E F,P I M S,P A B F],[k A A G,k A A I,k A A R,k A A S,k B R E,k E D O,k B R D,k F I R,k E F E,k L F M,k F O F,k G R J,k I E J,k K I A]), ([P A B G,P F J K,P L M S,N G K O,P D G J,P J K Q,N B L M,P I L M,N D E F,P B G J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A R,k A A S,k D F D,k A D K,k D D F,k A L S,k D E O,k J G L,k I A S,k D F B,k A D E,k L G F,k Q B Q,k F Q O,k G O E,k I F B,k I B T,k G S I,k F O F,k F A E,k J M A]),
  ([P F J K,N D E F,P L M S,P I L M,P J K Q,N B L M,N G K O,P D G J,P B G J],[k A A A,k A A E,k A A G,k A A I,k A A L,k A A M,k A A R,k A A S,k O L K,k Q B R,k G T D,k D E O,k D M I,k J G L,k J G Q,k I A S,k D Q R,k F A O,k F B I,k E M K,k J J G,k L G F,k J J F,k D R B,k A L O,k E J L,k F B D,k F B E,k A D E,k J M B,k G O K,k G S G,k L K D,k F O F,k B D S,k E E O,k D T A,k G O E,k E D O,k A L K,k F I S,k L F L,k M A D]), ([N F J K,P I L M,N B F K,P F G K,P B D F,N B L M],[k A A A,k A A B,k A A E,k A A I,k A A L,k Q A T,k A M K,k M E G,k D D F,k D E O,k B R T,k E D Q,k E I Q,k E E F,k A M M,k F A O,k B R S,k I T O,k K F J,k D Q M,k E S I,k F O T,k G Q S,k I E O]),
  ([N G J K,P E G I,N B L M,P B D F,P J K Q],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q B G,k Q B O,k I A I,k D A R,k E D T,k E J K,k E Q M,k D M I,k J G R,k E E F,k A M K,k D E L,k D E O,k I A S,k D A Q,k E K M,k F B I,k I R M,k A M M,k D R A,k E O O,k E S O,k J J G,k J J A,k E I B,k I T L,k I T Q,k D R B,k E I R,k J J D,k Q B T,k A L L,k L G F,k Q B S,k A D E,k O R B,k F I T,k A B G,k A B I,k I O T,k I Q A,k B B T,k B D B,k D O O,k D O L,k A J J,k J I T,k K B F,k D S S,k E K L,k D O F,k A E J,k G S G,k L K D,k I R E,k F K L,k A L G,k E L K]), ([P I L M,P D E F,P L M S,P J K Q,P G J K,N G L O,N B L M,P E G I],[k A A G,k A A I,k A A K,k A A S,k G Q B,k D E L,k I A S,k E D S,k E Q I,k L M J,k F R Q,k A M E,k E L A,k A M B,k L K A,k L L T,k F S F,k G S S,k E L L]),
  ([P D E F,P E G I,P J K Q,P G J K,N B L M,N M S T],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k E E F,k D D L,k J F D,k D G T,k D M A,k E M A,k K G M,k D D R,k B T A,k F S T,k K M T,k B T S,k Q D B,k L L J,k L R E,k F T B,k G T F,k A Q K,k D R K,k E G G,k K G B,k K J M,k F K R,k L K L]), ([P I M Q,P F J K,P E F G,P G I L],[k A A G,k A A R,k A A S,k G T M,k L S L,k L D I,k G M K]),
  ([N I M Q,P E F G,P J K Q,N B L M,P B D F,P E G I,N E L M,P E J K,P G J O],[k A A G,k A A S,k Q D A,k K L Q,k Q B D,k B G Q,k G Q Q]), ([N I L M,P E G I,P B D F,P J K Q,N B L M],[k A A A,k A A G,k A A K,k A A L,k A A R,k A A S,k Q B G,k Q B O,k L R E,k L L J,k Q D D,k G M G,k G R M,k G T F,k F T B,k J R K,k K I M,k L E B,k A Q I,k E F M,k E E J,k E G G,k Q D F,k L S L,k Q D E,k G G G,k E I Q,k I Q R])
]
private def rs33 : List (List Lit × List Cid) := [
  ([P E G I,N B L M,P J K Q,P B D F],[k A A B,k A A G,k A A I,k A A L,k A A R,k A A S,k Q B G,k Q D A,k Q D G,k E E F,k D A L,k Q D D,k D E O,k I A S,k G Q B,k L M J,k B T T,k E D S,k E Q I,k A M E,k B T S,k A M B,k A M F,k E E A,k L L T,k G S S,k L D R,k E E J,k G M R,k E I E,k G B R,k G D E,k L Q A,k L Q E,k E S I,k L E T,k I T F,k E I Q]), ([N F J K,N B L M,P J K Q,P B D F],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k Q B G,k Q D I,k B Q E,k I A I,k B R T,k E I Q,k E L O,k D D I,k J G R,k E E F,k E F K,k E M F,k B Q F,k B R S,k I R G,k J F M,k I A Q,k I R K,k G J A,k B S D,k E F B,k L R E,k Q B B,k B Q O,k M B D,k E R T,k E S S,k G J G,k K J R]),
  ([N D E F,N B L M,P B D F,P J K Q],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A R,k A A S,k Q B G,k Q D I,k Q D J,k E E F,k E F K,k E M F,k A M R,k A O A,k J F E,k J F K,k Q D E,k K G R,k L E T,k L F M,k D R G,k M S B,k L Q J,k J F L,k F L F,k E I L,k K G E,k G O E,k G T T,k L R E]), ([P L M Q,N I M Q,N E G M,P J K Q,N B L M,N D F J,P G J K,P D E F,P F J K],[k A A G,k A A K,k A A R,k A A S,k G T D,k G T F,k G T T,k L E B,k L D J,k F R R,k M F E,k K F R,k K K K,k G S E]),
  ([N I M Q,N B L M,P J K Q,P B D F],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k Q B G,k Q D I,k Q D J,k Q D K,k E E F,k B G J,k E F K,k E M F,k G D R,k L F M,k E M K,k J F E,k F S D,k Q D L,k E L K,k L R E,k G R Q,k L J O,k E K Q,k F S A]), ([N B L M,P J K Q,P B D F],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k Q D I,k Q D J,k Q D M,k B G J,k E M F,k G S S,k G T M,k L S L,k E M K,k K G D,k L D I,k L D R,k E G G,k G I G,k I R B]),
  ([P D E F,P G L M,P L M S,N G L O,P F G I,P E F I],[k A A K,k F R Q,k F S F,k E L A,k L K A]), ([P G J K,N E F J,P B D F,P B E I,P F G I,N G L O,P F L M,N B I M,N F I M,P J K Q],[k A A E,k A A G,k A A I,k A A L,k A A R,k A A S,k Q B G,k J E G,k B Q S,k E L O,k L D R,k G T F,k F D Q,k B R E,k E L K,k L M J,k B R D,k D B L,k Q D Q,k D S I,k D B K,k E E J,k G M R,k E I E,k F M A,k F M D,k L Q E,k L E T]),
  ([N D E F,N D F L,P G K L,N K Q R,P I M Q,N G K O,P B E I,N E F J,P D G J,P L M S,P F L M,N F L O],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A S,k O L K,k D R G,k B S J,k E F E,k D M I,k G G R,k G T F,k D E M,k G G E,k K S O,k F B I,k D J B,k E G E,k I Q Q,k F E T,k F L M,k D O F,k M A D,k J T E,k F D R,k G O Q]), ([P F J K,P I M Q,P J K Q,P B D F],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k O L K,k Q B G,k Q D O,k G T D,k G K G,k G R J,k G S S,k G T M,k F D Q,k G K I,k A M L,k J E R,k K I A,k L D I,k F A Q,k L G F,k B J S,k B R B,k B S M,k G D T,k E D F,k B R E,k E L K,k L E E,k B S L,k B R D,k B T S,k Q D R,k B O G,k E J K,k E M K,k L E F,k I R J,k Q D S,k E F O,k F S F,k F S Q,k L K D,k L K G,k F B E,k K J I]),
  ([N G J K,N F G K,N B I J,P B D F],[k A A L,k D A R,k E Q M,k D A Q,k I R M,k E I B]), ([P I M Q,P J K Q,P B D F],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q B G,k Q D O,k Q D T,k L R G,k D M I,k D D I,k F R M,k G K G,k G R J,k G T M,k F D Q,k G K I,k B R T,k E I Q,k E L O,k F B I,k I A Q,k A G G,k A M I,k A M J,k A M L,k D K O,k E S Q,k F A Q,k B R S,k J E F,k I F R,k I R K,k I T O,k J I B,k B J S,k B T R,k I T Q,k L G B,k E S I,k E Q I,k D S G,k A T O,k E E M,k D O F,k K F J,k I T S,k Q E A,k B B E,k D A J,k A T F,k L Q A,k F M A]),
  ([P F G I,P G J K,P J K Q,N D E F,P B D F],[k A A A,k A A E,k A A G,k A A I,k A A S,k Q B G,k Q D K,k Q E B,k F D Q,k G K I,k L L T,k L R E,k B M S,k D F D,k G R Q,k B M R,k D F B,k L L O,k O E J,k G D M,k G S O,k E I L]), ([N F G I,N D E F,P J K Q,P B D F],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A L,k A A S,k Q B G,k Q D K,k Q E B,k B M I,k E Q I,k F D Q,k G K I,k B M G,k L R E,k E E O,k D F D,k G J A,k G O E,k D F B,k I R G,k E I L,k E I Q,k G D M,k L F M]),
  ([N E F I,P D G J,N D E F,P J K Q,N L M Q,P L M S,N I M Q,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A S,k A O F,k E E O,k L R E,k D D F,k E G F,k L I D,k D E O,k G S I,k B J Q,k G O S,k F A E,k B F T,k J M A]), ([P E I L,N D G O,P J K Q,N F J K,P B D F,P D G J,N G K O,P F G J,N F I J],[k A A A,k A A E,k A A G,k A A L,k A A S,k Q B G,k Q D J,k I A I,k E L O,k F D Q,k G K I,k L R E,k G G L,k Q A Q,k Q A O])
]
private def rs34 : List (List Lit × List Cid) := [
  ([N I L Q,N G J K,P J K Q,P B D F,P E F G,P E F K,N F J K,N F I J,N D I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A S,k O L K,k Q B G,k Q D O,k D D F,k E J S,k D A R,k E J K,k E Q M,k D M I,k F D Q,k G K I,k D A Q,k F B I,k D K O,k F A Q,k K A K,k Q E G,k K F I,k K F J,k F A E,k Q E A,k G J S]), ([P B I J,N G K O,P B D F,P E F G,P I L Q,P J K Q,P E F J,P E G J],[k A A A,k A A B,k A A E,k A A G,k A A R,k A A S,k Q D O,k J A E,k J B R,k G K I,k G K E,k G I E,k F A Q,k Q A D]),
  ([N D E F,P J K Q,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A S,k O L K,k Q B G,k Q D K,k Q E B,k Q E E,k D I A,k D M I,k F D Q,k G K I,k Q E D,k F B I,k F A Q,k L R E,k D A R,k E J K,k E M K,k E Q M,k D F D,k D A Q,k B G J,k D F B,k Q E F,k G O A,k G O E,k E D O,k E I L,k A I L,k G D M,k G F B,k L F L,k L F M,k L F Q,k E E M,k E E T,k E F B,k Q E I,k Q E J,k I R M,k Q E A,k A T Q,k K F J,k A T O,k Q E G]), ([P E J K,P Q R T,P I L M,P D E F,P L M S,P J K Q,N E F M,N I M Q],[k A A I,k A A K,k A A S,k D F D,k K J M,k K L Q,k D F B,k L L I,k G A F,k F T A,k E G D,k K R T]),
  ([P D E J,P E G K,N I M Q,P J K Q,P I M S,N B F I,N D I J],[k A A A,k A A K,k O L K,k A R B,k I R D,k G A F,k G S G,k K L L,k F B E]), ([N G K O,N E I J,P J K Q,P L M S,P I L M,P F I L,P D E F,N E F M,N I M Q,N D I J,N D E G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k D F D,k G I K,k O R B,k E F O,k L R J,k E F K,k I A I,k D F B,k D O G,k G Q B,k Q E M,k G F B,k E G G,k K L Q,k Q E L,k G A F,k F B D,k F D R,k E G D,k G S O,k G G L,k K A J,k L L O,k D O E,k E J K,k I Q T]),
  ([N B I J,P J K Q,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k Q B G,k Q D O,k Q E B,k Q E K,k D I A,k F D Q,k G K I,k I R K,k O R B,k L R E,k E L O,k D F D,k L F M,k L G F,k D F B,k F S D,k B S M,k F S K,k G D T,k E L K,k B S L,k K F D,k J O B,k G I K,k L J O,k F S Q,k D O G,k F S A,k G F B,k E K Q,k G R Q,k E J F,k E M F,k I Q K,k Q E O,k J R R,k L M B,k D O E,k G E L]), ([P J K Q,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k Q B G,k Q D O,k Q E B,k Q E K,k Q E Q,k D D F,k F D Q,k G K I,k J D I,k J L A,k G J S,k L R E,k G I T,k F K E,k E S J,k L I D,k A D I,k F S I,k D Q K,k E L O,k G I K,k L F M,k E L K,k F S D]),
  ([P D E G,N L M O,P L M S,P E G J],[k A A A,k A A B,k A A K,k D D F,k F T I,k I R L,k F A E,k G J S]), ([P I L M,N F G O,P D E F,P B D F,N F I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k O L K,k O S O,k D E O,k E L K,k D G M,k D M I,k E T D,k I A S,k F D Q,k F A O,k F E D,k F S F,k I Q L,k F B T,k F D J,k F S S,k G J A,k B E L,k B T T,k E Q I,k B T S,k F R Q,k Q D Q,k L M K,k L M L,k E K R,k E K S,k L D E,k G B T,k E J K,k E M K,k A T Q,k Q E S,k A T O,k D R M,k D O F,k I D B,k F J M,k F J O,k I R K,k I T R,k E L Q,k F A E,k L K E]),
  ([N F I L,P D E F,P B D F,N I M Q],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k E L K,k D M I,k F S D,k F B I,k L F L,k Q E T,k E R K,k L D L,k G K I,k E L O,k J G R,k I R K]), ([N E J K,N D E G,P F I M,N A L M,N B F J,N F I J,N J K Q],[k A A G,k A A K,k A A M,k O L K,k E G I,k D M I,k I R D,k F B I,k I M T,k K M A,k I D R,k D R M]),
  ([N D E G,N F L M,N I L M,N B L M,N I L Q,N E F G,N D I J,P B D F,N E L M,N G L Q,N A B D,N A L M,P F I M,P F I L,P D E F],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k M E G,k Q B G,k Q D O,k J F L,k E K Q,k F S B,k J F D,k D M I,k L E D,k J G L,k E M A,k F B I,k F D J,k D T B,k E I J,k Q F B,k B R M,k D B M,k I O O,k J G G,k K G B,k F S L,k B R J,k L K L,k K J K,k K J O,k A Q T,k D Q E,k D T K,k A Q S,k A B O,k L T D,k D O F,k I M T,k O S J,k I R E,k L L J,k E J K]), ([P L M Q,N I L M,N I M Q,N B I J,P D E F,P B D F],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k D E Q,k O R A,k O S O,k Q F A,k I R K,k D M I,k D L A,k F R O,k G K I,k G M G,k G R M,k G T F,k G T T,k F S B,k E L O,k F D J,k D K T,k J R L,k L E D,k E L M,k J G L,k L D J,k E L E,k J F L,k F R R,k G S D,k E K Q,k Q F D,k A T B,k B M Q,k I R J,k J F E,k G S E,k E M K,k K K L,k L E B,k E I A,k L M A,k J G I,k I R B,k D R Q,k E G G,k E G L,k K G B,k L T F,k F K R,k L K I]),
  ([N I L M,N B I J,P D E F,N I M Q,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k O L K,k O S O,k Q F A,k Q F E,k D M I,k F B L,k F S B,k E O B,k F D J,k L R F,k D Q S,k E L E,k M T O,k F Q L,k L E D,k K F D,k A D D,k E F T,k F I T,k I S R]), ([N I J O,N A B D,P G J L,N J K Q,N E F L,P L M S,P I L M,N D E G,N D I O,N B I J,N G I O],[k A A B,k A A G,k A A L,k A A M,k O L K,k B B Q,k D Q S,k B T J,k D M I,k D O K,k F J O,k E F M,k F B I,k I T T,k K F B,k K B A,k E J K,k D O F,k I T R])
]
private def rs35 : List (List Lit × List Cid) := [
  ([N G J K,N J Q R,N M S T,N K M S,N J K Q],[k D A S,k F A A,k F A L,k M A S]), ([N A B D,P F I J,N I M Q,N D E G,N D F L,N E F M,N M S T,N J K Q,P D G I,N E F L,P I L M,N B I J,N G I O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A R,k O L K,k D D F,k J O B,k F D Q,k D E O,k D M I,k G S F,k D O G,k D F D,k G S I,k E T Q,k F D J,k G F B,k D F B,k F A E,k B B S,k Q F G,k D D Q,k G S K,k Q F I,k J O A,k K F B,k D O D,k E F M,k G E L,k L M A]),
  ([P A B D,P I L M,P L M S,N A F I,P D E F],[k A A I,k A A K,k F E I,k I D G,k K R T,k E G D]), ([P G J K,P I M S,P D G I,N I M Q,N A B D,N D E G,N D F L,N E F M],[k A A B,k A A G,k A A M,k A A R,k O L K,k J O A,k D M I,k K G M,k D O D,k F D J,k E F M,k G E L,k L M A]),
  ([N B I J,P D E F,N I M Q,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k O L K,k O S O,k Q E Q,k Q F A,k Q F F,k L R J,k I R K,k D M I,k F D Q,k B R B,k F D S,k E L O,k F B I,k D F D,k F Q O,k G I K,k L J O,k L K K,k L K O,k B R A,k D L K,k D F B,k Q F K,k F S A,k F S L,k F S Q,k G D T,k G S T,k E K Q,k J O B,k G R Q,k D O G,k B T T,k E J F,k E M F,k G F B,k I Q K,k Q F J,k Q F L,k E J K,k F A A,k I R E,k D J I,k D O F,k G S O,k K A K]), ([N G J K,P D E F,P F I L,P B I J,N M S T,N J K Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k E M L,k F A A,k D G Q,k G J L,k I T D,k F D Q,k F S B,k E T S,k D M I,k G J O,k J G R,k D J I,k D J F,k F B I,k F B R,k Q F I,k G K I,k G I S,k G K A,k D K O,k D D Q,k E L F,k Q E S,k M T O,k G I J,k L E D,k K F D,k K J F,k F I T,k E F T,k D R M,k I B Q]),
  ([P D E G,P B G I,P L M S,P F I L,N L M Q],[k A A I,k A A K,k M S T,k G I K,k G J A,k I Q K,k E M F]), ([P I L M,P D E F,P B D F,N I M Q],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A S,k O S O,k Q E R,k Q F A,k Q F M,k I A S,k F D Q,k B R B,k A L R,k Q F O,k D F D,k F Q O,k L K O,k B R A,k A L S,k D F B,k Q F K,k F S Q,k G D T,k G J A,k Q F Q,k E J F,k Q F L]),
  ([P D E F,N I M Q,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A R,k A A S,k O L K,k O S O,k Q E R,k Q F A,k Q F M,k Q F R,k D M I,k J G R,k Q F O,k F D J,k G K I,k L R F,k M S T,k B T K,k M T O,k B T J,k K F B,k E F M]), ([N E F L,P E I L,N D E F,N I L M],[k A A A,k A A B,k A A G,k A A M,k A A S,k O L K,k E F D,k J L R,k K F D,k D M I,k G T F,k E F T,k F D J,k L R F]),
  ([P L M Q,P G J K,N I M Q,N D E G,P B D F],[k A A D,k A A G,k A A L,k A A M,k A A R,k A A S,k O L K,k Q F S,k E F K,k D M I,k F R O,k G K I,k G R M,k G T F,k F D J,k K I M,k L E B,k E F M,k E E J,k L M A,k B G T,k I O M,k J G D,k K I E,k G Q Q,k A F A,k I Q R,k E G S,k E I Q,k J F K,k K I J,k L F A,k D T D]), ([P G J K,N I L M,N D E G,P B D F,N I M Q],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k O L K,k Q B G,k Q F S,k Q G A,k D M I,k L L J,k F B L,k E O B,k F D J,k Q F T,k L R F,k B T K,k E J B,k E Q E,k B T J,k G B O,k E F M,k E I A,k K I M,k G M Q,k L E B,k G B A,k G G E,k J M R,k D O R,k E B A,k F I F,k I S I]),
  ([P F L M,N I J O,P D G I,N F L Q,P F I L,P E F L,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k O L K,k B G B,k Q B G,k D M I,k B G A,k F D Q,k F B I,k F O F,k G B A,k G D T,k G G E,k J M S,k B A B,k J T E,k E B D,k E I J,k G O A,k I B S,k I Q G,k D O F]), ([N L M Q,N F L Q,N D E F,P D G I,P B D F,P E F L,N G K O,P F G I,N I L M],[k A A A,k A A B,k A A G,k A A M,k A A R,k O L K,k Q B G,k Q E K,k D F A,k E R K,k E T I,k M S T,k D M I,k F B L,k D E S,k G B O,k E T B,k F B I,k F D J,k Q G B,k E I B,k L R F,k Q G D,k L E D,k L G D,k E I J,k D S D,k E E M,k G D J,k I S F,k G F T,k L S F,k F B B,k Q F I,k K I F,k L S J,k F I F,k D O T,k I B M,k K K M,k G G K]),
  ([P E F G,N B L M,N D I J,N D F G,P B D F,N E L M,P F G K,N I L M,P F G M,P E G J],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A R,k O L K,k Q B G,k Q D O,k K I F,k K G G,k B D S,k D M I,k K I O,k F B B,k K I J,k F B I,k L S F,k E I Q,k L F R,k G A D,k I Q S,k D S D,k A R B,k F I B,k E G G,k I D O,k G G T]), ([P L M Q,N I L M,N I M Q,P B D F,N G J K],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k D E Q,k Q E R,k Q F S,k D A R,k E J K,k E M K,k E Q M,k D M I,k F B J,k D D I,k D G R,k F R O,k G K I,k G M G,k G R M,k G T F,k F A A,k F B I,k D D G,k D B B,k J G R,k J R L,k L E D,k I R M,k Q E A,k E E O,k E I G,k K I G,k Q G F,k E E M,k M E G,k L F D,k L F F,k L F L,k L I K,k K I J,k L S K,k I O L,k J F L,k J G B,k D E E,k K T L,k I Q Q,k G O J,k J T B,k D O F,k F F I,k I E I,k J Q A,k E B F])
]
private def rs36 : List (List Lit × List Cid) := [
  ([N I L M,N D E G,N I M Q,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A L,k O L K,k D E Q,k Q E R,k Q F S,k Q G B,k F B Q,k D A R,k E J K,k E Q M,k F A A,k Q G G,k D L K,k D A Q,k B A R,k B M I,k E O B,k I A A,k Q F T,k D J I,k Q G E,k G O Q]), ([N E F G,P E F L,P D G I,P B D F,P I L M,N I M Q],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A M,k A A R,k A A S,k O L K,k Q B G,k Q E R,k Q F R,k D D F,k L R J,k D M I,k I A S,k F D Q,k E E J,k E E M,k F D S,k F B I,k F D J,k D F D,k G L R,k D L K,k L F L,k L G D,k D F B,k E D S,k B G B,k F O F,k G G E,k G D M,k B G A,k G O S,k D O R,k E I L,k L I B,k F I F,k G O E,k D T B,k I B T,k G S F,k G S J,k L I E,k D Q Q,k Q G D,k I S O,k G O Q,k Q F I,k D I M]),
  ([P E F G,P F G K,P B D F,P I L M,N I M Q,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A M,k A A S,k O L K,k Q B G,k B D R,k D D F,k D E O,k D M I,k I A S,k F D Q,k E S O,k F A O,k F B I,k F D J,k D F D,k G O E,k B O S,k G B T,k K F J,k D F B,k E I L,k G M R,k B J S,k F O T,k G G L,k G D M,k L M K,k B J Q,k I D E,k L F L,k E I A,k A T Q,k D S D,k G M Q,k A T O,k I B M,k E J K,k D O F,k F I F,k I Q T,k I S J,k G Q S,k F A E]), ([N E F G,P I L M,P B D F,N I M Q,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A R,k O L K,k Q A T,k Q E R,k Q F R,k Q G J,k D M I,k E F E,k J M D,k K F D,k F B R,k B R D,k B D E,k E K D,k B R E,k G D O,k B F D,k A O D,k E E O,k E G A,k G S F,k G S K,k M A S,k E K I]),
  ([N D E G,N I M Q,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k O L K,k Q B G,k Q G I,k D D F,k E F K,k D M I,k F D Q,k D E O,k F B T,k F D J,k D F D,k G Q B,k D F B,k E J F,k E Q I,k Q G L,k G M M,k Q G K,k L M A,k L M B,k E F M,k E I B,k I Q J,k G G L,k K F L,k E Q M,k Q E A,k G B S,k G J S,k F A E]), ([P D G I,P I L M,P B D F,N I M Q],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k O L K,k Q A T,k Q F R,k Q G M,k D E O,k D G M,k D M I,k F D Q,k A M R,k A Q E,k E T B,k F D J,k D F D,k G L R,k Q E S,k A S S,k G A A,k D F B,k E M F,k E M M,k G A F,k G D M,k F T F,k K L K,k L F O,k L Q A,k D R I,k E F A,k E S I,k I D D,k K F K,k F J O,k E I Q,k I T O]),
  ([P I L M,N I M Q,P B D F],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k O L K,k Q A T,k Q F R,k Q G M,k Q G O,k D M I,k F D Q,k E J F,k F D J,k D F D,k G J A,k L Q G,k L Q K,k D F B,k I R G,k F T M,k F T Q,k E I Q,k O J R,k K F E,k E I L,k E F A,k G D M,k L F O]), ([N I M Q,P B D F],[k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q B G,k Q E R,k Q F S,k Q G M,k Q G Q,k D M I,k A M R,k A O A,k M S T,k F B R,k F D J,k F R O,k G K I,k G R M,k G T T,k Q G G,k D F S,k J F E,k J G Q,k L L J,k L L K,k E M S,k F T B,k O S T,k F T J,k E M B,k E M I,k M B D,k D A I,k M G I,k F D B,k E G G,k I O O,k K G F,k F T M,k D A E,k L Q I,k L T D,k K J T,k D T K]),
  ([P G J K,N D E F,P B D F,N I L M],[k A A D,k A A G,k A A L,k A A M,k A A R,k A A S,k O L K,k Q G R,k D M I,k L L J,k D G B,k G K G,k G R J,k G S S,k G T M,k L S L,k E T B,k D G A,k J F A,k K I D,k L D R,k E E J,k Q D E,k E I Q,k I Q R,k I R G,k G G G,k F J G,k G J G,k K G D,k K J S,k E G G,k D R I,k I D T]), ([N D E F,N I L M,P B D F],[k A A A,k A A G,k A A L,k A A M,k A A R,k A A S,k O L K,k Q E K,k Q G R,k Q G S,k D M I,k D D I,k D G R,k D G B,k F R M,k G K G,k G M D,k G R J,k G S S,k L R O,k L S L,k D A R,k E J K,k E M K,k E Q M,k F B I,k D G A,k A G G,k A M I,k A M L,k B B O,k B J R,k E E R,k D K T,k D B B,k I R M,k Q E A,k G O J,k M B I,k E I G,k Q G F,k E E M,k M E G,k L F F,k K I A,k F O E,k G D J,k G G B,k J Q D,k J T B,k I Q Q,k E B F,k D O F,k I E I]),
  ([N I L M,P B D F],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q E R,k Q G R,k Q G T,k D M I,k D D I,k G K G,k G S S,k G T M,k L S L,k F B I,k A M I,k B Q J,k I R K,k E L O,k J E R,k L D I,k L D L,k F S B,k K F S,k E G G,k K M A,k I R D,k F I O,k I D R,k D R M,k I R J,k E M K,k L D R,k L L J,k D Q G,k G I G]), ([P D E F,P F J L,N D E O,N F I L,N L M O,P L M S,N B I L,N L M Q,P F G I,P E F I,N B I M,N G L O],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A S,k O L K,k E R J,k Q D Q,k A G M,k F E D,k F S F,k J D T,k D M I,k Q E T,k L K E,k L K G,k F B I,k F D J,k F A E,k K J K,k L M K,k A Q S,k B O R,k D O F,k L D E,k I T R,k E J K]),
  ([P F J K,P B D F],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q B G,k Q E R,k Q G R,k Q I A,k B R O,k D M I,k D M A,k F D Q,k D G O,k G K G,k G R J,k G S S,k G T M,k D E L,k D E O,k I A S,k F B I,k F D J,k D L T,k A M M,k K I A,k B R B,k L D I,k B R L,k D A G,k E G E,k E L L,k J I F,k B R D,k B R K,k B T S,k Q I B,k D R G,k E F A,k E F E,k E F F,k L G G,k O K J,k F O F,k G D T,k G G E,k G O M,k K S O,k D S I,k D O S,k F E T,k F L M,k F I F,k M A D,k F D F,k G O Q,k J T E,k J T G,k D O F,k D O K,k I Q Q,k I S L,k E J K,k B D E,k L D E,k E K I,k D S T,k L E J,k L O D,k L Q B,k G M R,k F M A,k E I E]), ([P B D F],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q B G,k Q E R,k Q G R,k Q I A,k Q I D,k D M I,k D D I,k F D Q,k F R M,k G K G,k G R J,k G T M,k D E L,k D E O,k B R T,k E I Q,k E L O,k F B I,k A G G,k A M I,k A M M,k B J S,k E Q K,k J I G,k E S O,k F A O,k B R S,k L F R,k I F R,k I R K,k I T O,k I T Q,k A T O,k E E M,k E S I,k D S G,k D O F,k K F J,k I T S,k Q E A,k B B E,k D A J,k A T F,k L Q A,k F M A]),
  ([P A B D,P G L M,P L M S,N G L O,P D E I,P E G I],[k A A K,k F E J,k F E T,k E F Q,k K S S]), ([N G L M,N E G J,N B I L,N L M Q,N L M O],[k A A G,k A A K,k A A M,k O L K,k E M R,k D M I,k I T J,k F D J,k E F M,k L M K])
]
private def rs37 : List (List Lit × List Cid) := [
  ([P E G L,P G L Q,P D E I,P I M Q],[k A A A,k A A E,k A A G,k A A K,k A A R,k A A S,k O L K,k G Q M,k I A D,k D J A,k F D R,k F D S,k M A D,k K S T,k G A L]), ([N A B D,P E G I,N G L O,P D E I,P I M Q,P G L M,N D E O,N D G J],[k A A G,k A A K,k A A M,k A A S,k O L K,k Q I E,k D O D,k D M I,k G K G,k D O A,k E T B,k J E I,k A Q B,k J T S,k Q I I,k E F Q,k F T F,k J E A,k L Q E,k K K I]),
  ([P I M Q,P I L M,N F J K,P E F G,P G J K],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k O L K,k Q I E,k D E L,k D E O,k B R T,k F R M,k G K G,k G M D,k G R J,k G T M,k I A S,k B R S,k I M J,k A M M,k J I F,k J R F,k E G E,k K I D,k D A G,k E M I,k E A O,k Q I G,k B T S,k Q I J,k F E T,k I F O,k I L Q,k Q I F,k K T J,k E G G,k M A J,k J S L,k E S E,k E S T,k K T B]), ([N L M S,P A G I,P G J K,N I M Q,P K Q S,N F J K],[k A A A,k A A E,k A A G,k F D Q,k M A J,k E S E,k L L T,k L S O,k F R D]),
  ([P D E I,P A B D,P I L M,P G L M,P G J K,N I M Q,N F J K],[k A A E,k A A I,k A A K,k A A L,k O L K,k Q I E,k D E O,k F E S,k F E T,k I D K,k B R T,k A G J,k E S O,k B R S,k E A O,k E B Q,k K L I,k E S T,k Q I L,k F R A,k K S S,k E M F,k J M E,k F E J]), ([P L M S,N D G J,N I M Q,P D F G,P A B D,P I L M,P E I L],[k A A D,k A A G,k A A I,k A A K,k A A M,k O L K,k D F D,k F O T,k K S G,k D M I,k D F B,k F E Q,k F D J,k E F K,k G Q B,k E J F,k E Q I,k I D F,k G L E,k E B A,k L M A]),
  ([P F G I,N D E G,P G I M,P J K Q,P B F G,P M S T,P G J K,P E I L,P A B E,P I L M,P D F G],[k A A S,k J B L,k G I F,k F I I,k L L O,k O D L]), ([P E G I,P A B D,P D F K,P J K Q,P I L M,N D E L,P M S T,P G J K,P G L M,P G I M,P B F G,P E I L,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A S,k O L K,k G R E,k A B A,k F E J,k F D K,k G Q G,k E S R,k Q I Q,k L R J,k E Q E,k E Q I,k F D S,k M J A,k G Q D,k L R R]),
  ([P A B D,P G L M,P G J K,P I L M,P B F G,P D F G,N I M Q,N F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k O L K,k Q I E,k Q I M,k D D F,k L R J,k B R T,k G T T,k E G D,k E G F,k F D S,k B R S,k B J K,k B J Q,k E A O,k F F B,k F F F,k E G G,k J M R,k Q I O,k F D Q,k M A J,k E S E,k L L T,k Q I R,k E F K,k F E Q,k M R S,k K S I,k K S K,k E R O,k E S T,k K S L,k J S B]), ([P L Q R,P B D I,P I L M,P J K Q,P D F O,P G I L,P B E G,P M S T,N I M S,P G L Q],[k A A D,k A A G,k A A M,k O L K,k G J J,k G T J,k L Q O,k D M I,k A L T,k E T B,k D Q O,k K A I,k F J L,k J D O]),
  ([P D E G,P M S T,P I L M,P J K Q,N I M Q,P E F K,N A B D,P G J K,P G L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k O L K,k Q I E,k G K Q,k L L T,k L R J,k A G R,k F T K,k D M I,k E T D,k A B E,k A G J,k A G M,k D M Q,k D O A,k B G I,k F T D,k F D S,k A G Q,k G E M,k E T B,k A B R,k G L I,k E M F,k B A Q,k K A Q,k D T B,k M T B,k D O G,k O T S,k G F I,k L S O,k Q I T,k E S T,k E R O,k K L I,k G F E,k L Q L,k K E B,k D D B,k O E K,k D D A,k O D T,k F T S]), ([N L Q R,N D E G,P E G L,P J K Q,P G J K,P M S T,P A F G,N I M O,P D F G,P G I M,N L M Q],[k A A A,k A A D,k A A E,k A A I,k A A M,k A A O,k O L K,k A M S,k O I L,k L R E,k E F K,k D J B,k F D K,k B D L,k F D R,k F D S,k G O F,k G Q D,k D T S,k E Q I,k O K M,k J Q K,k O K O,k F L S,k K Q I,k L B B,k E F M,k L O E]),
  ([N L M S,P G L M,P I L M,N A B D,P G J K,P D F G,P A F G,N I M Q,N F J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A S,k O L K,k Q I E,k B Q E,k F Q J,k E S R,k F A S,k F D Q,k M A J,k D E L,k B R T,k E L O,k E S D,k D M I,k G T T,k A G J,k D M S,k D O A,k E R I,k E S E,k B R S,k B E A,k E T B,k E B L,k L L T,k E B Q,k Q J A,k E F K,k J M E,k G Q I,k Q J B,k L S O,k G Q M,k L T B,k E S T,k J T S,k L L O,k Q A J,k F O K,k M M D,k M O K,k M O Q,k J B F,k D S J,k G I E,k A E E,k J S L,k K Q E,k M O O,k F L S,k E J D,k L A E,k L T E]), ([N B D I,P L M S,P I L M,N I M Q,N A B D],[k A A A,k A A B,k A A I,k A A K,k D O G,k D E L,k A G S,k J M S,k E D G,k G B A,k B J Q]),
  ([P L Q R,P I M S,P D F G,N I M R,P G L Q,P I L Q],[k A A G,k A A I,k L M T,k G T J,k G L E,k E Q I]), ([P G L M,P I L M,N I M Q,P D F G,P G J K,N F J K,P A F G,P B F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A S,k O L K,k Q I E,k Q I S,k L R J,k D E O,k D M I,k D M A,k D M S,k D O A,k Q J D,k F D S,k E S O,k E T B,k D L T,k D B L,k D F D,k Q J E,k D L K,k K A Q,k D B K,k D F B,k G F B,k G L L,k G F G,k J O G,k K A I,k D O D,k G E Q,k J T S,k Q J F,k D J I,k F D R,k E S E,k L L T,k F Q I,k E Q I,k G J A,k G Q B,k D Q O,k I R F,k E F K,k E G G,k F T Q,k K L Q,k K K K,k F J K,k L R B,k O D T,k F T S])
]
private def rs38 : List (List Lit × List Cid) := [
  ([P I L Q,N G L M,P G J K,N L M Q,N L M O,P L Q R],[k A A B,k A A G,k G K E,k G R F,k Q I G,k K F L]), ([N A B D,P L M S,P I L M,N I L Q,P A F G,P F G I],[k A A G,k A A M,k O L K,k Q I E,k I B L,k D M I,k D O A,k G F B,k E T B,k K A I]),
  ([P I L M,P A F G,P D F G,P G J K,N F J K,P B F G,P E F G],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k Q I K,k D E L,k D E O,k B R T,k D M I,k D M A,k I A S,k Q J G,k E S L,k D L T,k B T Q,k L M J,k L M K,k G T R,k E M I,k E Q K,k E S E,k D J D,k M A J,k D J I,k Q J I,k Q J J,k F E J,k E F M,k K F L,k K I M,k Q I O,k F F F,k J M R]), ([P F G I,P A B D,P G J K,P G I L,P E F G,P E F I,P D F G],[k A A G,k A A K,k A A M,k A A R,k A A S,k O L K,k G M K,k B D O,k J M K,k A B A,k D M I,k L S L,k F F F,k F G S,k F D J,k K I E,k K I M,k L M A,k E D B]),
  ([P I M Q,P A B D,N E G J,P G I L,P E G I,N D E I],[k A A G,k A A L,k A A R,k A A S,k G R J,k L S L,k J O R,k F O L,k E B F,k I E L]), ([P A B D,N F J K,N I L M,P G J K,P E F G,P E F I,P D F G],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k B R T,k D M I,k L L J,k E S L,k Q J L,k E Q E,k L R F,k F R O,k G R M,k G T T,k I M K,k I O R,k K I M,k I F O,k E G G,k K G F,k K G J,k F E L,k F E R,k E F K,k M B S,k Q J M,k E Q L,k I O M,k I E L,k E B F,k J Q A,k F F I,k K T S,k L A D,k L S K,k J S S,k E S E]),
  ([N F G I,P E G I,P K O T,N A B D,P G J K,N I L M,N I M Q],[k A A D,k A A G,k A A M,k A A R,k A A S,k O L K,k Q I E,k E Q L,k E Q D,k E Q E,k D M I,k D O A,k B G T,k D D G,k E T B,k F D J,k G Q Q,k L R F,k K A D,k G K I,k G M G,k G R M,k J G D,k J R K,k K I K,k K I M,k D O D,k E Q F,k D Q A,k J A K,k J F Q,k L T I,k J T O,k G Q J,k K T T,k L T G,k F I G,k M B D]), ([P E L M,P A G I,N I M Q,P G J K,N F J K,N I L M,P D E L],[k A A A,k A A E,k A A G,k A A K,k G A S,k G B A,k L R E,k M A J,k E S E]),
  ([P E G I,N I M Q,P E F G,P G J K,N F J K,N I L M,P A F I,P D F G,N A B D],[k A A G,k A A K,k A A L,k A A M,k A A R,k B R T,k E S D,k D M I,k L L J,k Q J Q,k E S L,k F T B,k A F M,k J M K,k Q J R,k K I E,k K I M,k L M A,k E F M]), ([N I M Q,N F J K,P G J K,N I L M,P E F G,P A F I,P D F G,N A B D],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q J S,k D M I,k D A O,k A G M,k D O A,k E B T,k E F K,k E M J,k E T B,k D A M,k A G O,k M S T,k F R O,k G K I,k G T T,k J F E,k J F S,k J G Q,k J T R,k M G I,k E G G,k K G F,k F T M,k L Q I,k L Q J,k E S E,k K K K]),
  ([N F J K,N F G J,P G J K],[k A A D,k A A G,k A A L,k A A M,k A A R,k A A S,k O L K,k Q I E,k B M G,k D T T,k E D Q,k E L O,k D M I,k D A O,k E A I,k A F Q,k A F R,k A K R,k B E A,k B E S,k E T B,k G T S,k Q J K,k L L J,k Q J O,k D O A,k Q J T,k K B D,k D G B,k G M D,k G T M,k L S L,k D G A,k J R F,k D O D,k G E J,k J Q F,k J T O,k D O J,k G J G,k J A O]), ([P I M Q,P E F G,P G J K,P F J K],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q D E,k G M Q,k D M I,k G K G,k G M D,k G R J,k G T A,k B T T,k E M F,k L L J,k E A I,k F D J,k J R E,k K I D,k D J A,k B T S,k A M M,k B J S,k D E O,k I A S,k D M R,k E A M,k F D S,k E G D,k Q I G,k F E J,k F E T,k J R D,k E F Q,k L E Q,k K S T]),
  ([N G I L,N L M Q,P D F G,N I M Q,P F J K,P A B D,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k O L K,k Q I E,k E T I,k L D B,k L R J,k B T T,k E M F,k A B A,k F E B,k D M I,k F D K,k D E L,k F D S,k B T S,k F E J,k A A T,k F D J,k D A F,k E F Q,k O F I,k E F S,k B E D,k B E I,k O K J,k F F F,k J M Q,k E A M,k B O O,k L L Q,k L M A,k G L E,k J Q K,k L T B,k F F L,k L J G,k L A M]), ([P E G I,P I L M,P A B D,P D F I,N F G I,P F J K,P G I L],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k O L K,k Q I E,k G Q A,k K I L,k E Q E,k D M I,k F D K,k D J B,k F F F,k F D J,k F D S,k J M Q,k G Q D,k E A M,k L R R,k L E I,k L F I,k G Q J,k J Q M,k L I Q,k F F L,k J S A,k L B J]),
  ([P I L M,P A B D,N I M Q,P E F I,P F J K,P D F I,P E F G,P D F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A S,k O L K,k Q I E,k L R J,k A B A,k D M I,k F D K,k I A S,k A G J,k F D S,k F B R,k F D J,k Q K D,k B T R,k G L D,k B T Q,k Q K E,k E B T,k E F K,k F G T,k F E O,k F E Q,k M R S,k K F E,k K O A,k E B O,k B R D,k L F I,k E B R,k G T J,k K S F,k L J G]), ([P A B D,P D F I,P F J K,P E F I,P G J K,P E F G,P D F G],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k Q I E,k Q K B,k B R O,k D M I,k F D K,k Q K F,k F D J,k L D L,k L L J,k B F D,k Q J L,k B F L,k E Q E,k F F B,k L R F,k E G G,k F R O,k G K I,k G M G,k G R M,k G T T,k I M K,k J G L,k J R J,k K G F,k A I Q,k E A M,k F E L,k E B F,k L E I,k E F K,k J Q A,k G Q J,k F F I,k L I Q,k L A D,k J S J])
]
private def rs39 : List (List Lit × List Cid) := [
  ([N I L M,N G J O,N A B D,P G I L,P G J K,P L Q R,N I M Q,P E G I,P K O T,N L M S,P K R S],[k A A E,k A A G,k Q I E,k Q J Q,k L S D,k M A J,k M Q B]), ([P E G I,P G I L,N F G J,P G J K],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k A A S,k O L K,k Q I E,k B G O,k Q K A,k B M G,k F T B,k D M I,k E T D,k F D K,k D A O,k G T Q,k A G J,k A G M,k E A I,k B G L,k B R R,k L D M,k E A K,k E Q A,k D A M,k D J A,k E B G,k E B K,k F D S,k Q D E,k Q K G,k D L K,k D M R,k D O A,k J L I,k J L K,k J M Q,k J O J,k J Q O,k J R J,k B F J,k G B D,k G B E,k A I E,k G M G,k G A M,k G F S,k O K J,k A O J,k K D A,k G B A,k K R K,k F D D,k F D Q,k M A J,k F D E,k G B K,k D I E,k L A Q,k L A T,k E Q R,k E Q S,k L O A,k B O S,k D T M,k E F M,k E Q Q,k B M L,k I J O,k L A S,k F K E,k D I T,k J K D,k D I G,k A Q B,k D I B,k K R E,k Q K I,k F Q G,k M O B,k E Q E,k L T D]),
  ([N E G I,P K Q S,N K Q R,P F J K,P E F J],[k A A B,k A A D,k A A K,k A A M,k A A O,k K E R,k K F E,k E F K,k E M B,k F D K,k F T M,k L R K,k L Q F]), ([N F G J,P G J K],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q K A,k B M G,k D M I,k L L K,k G T Q,k A G J,k A G M,k E A I,k B R R,k E A K,k F D J,k F E A,k D J A,k E B G,k E B K,k F D S,k Q K G,k D M R,k J L I,k J M Q,k J O J,k J Q O,k J R J,k B F J,k A I B,k G B D,k A I E,k G M G,k G A M,k G F O,k G F S,k O K J,k A O J,k K D A,k K D B,k G B A,k K F K,k F D D,k F D Q,k M A J,k G B K,k Q K K,k L B F,k M M J,k Q K J,k B T L,k E T G,k E T L,k E T F,k G A A,k M O K,k A Q E]),
  ([P D F J,N E F G,N L M Q,P F J M,P F J K],[k A A B,k A A K,k A A R,k Q I E,k J M Q,k J Q O,k A G J,k A G M,k I Q D,k J A G,k O L B]), ([P G J K],[k A A B,k A A G,k A A K,k A A L,k A A R,k A A S,k Q I E,k Q K L,k A G M,k B O I,k G L F,k G M Q,k L D S,k L E B,k B O F,k A M R,k G T F,k Q K M,k A I R,k E B F,k J O M,k G O S,k O L B,k O F E,k J M R]),
  ([P K Q S,P E I L,N D F G,P I L M,P J K Q,P D J K,P E J K],[k A A A,k A A E,k A A G,k A A K,k A A R,k A A S,k Q I E,k K E M,k L B I,k G S G,k G M E,k D M O,k D J A,k F F L,k F F O,k J S S,k M I J,k L D A,k G R F,k F D R]), ([P I L Q,N K Q S,P I L M,P A B D,P D F L,P G K L,P J K Q,P E L M,P E I L,N D E L,P F J O],[k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A S,k O L K,k Q K O,k O R B,k A O Q,k G R F,k F D K,k G R B,k D A R,k E J K,k E Q M,k L J G,k D J B,k D A Q,k F D R,k F D S,k O D G,k L A M,k J S M,k F F L]),
  ([N E M S,P E L Q,P F G O,P E F L],[k A A A,k A A E,k A A G,k A A M,k A A O,k A A R,k A A S,k O L K,k L B J,k F B J,k I A D,k L J F,k D J A,k L A M,k F D S]), ([P J K Q,P I L M,P G K L,P E L M,N D E L,P F J O,N D F G,P D J K,P E J K,P F G O,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k Q I E,k J S G,k D D L,k D G T,k D M A,k A G M,k D M O,k D D R,k J M D,k J O M,k Q K S,k G O S,k B M D,k F F L,k L I D,k F F M,k J S S,k E A K,k M I J,k K T J,k K B J,k F E T,k B R D,k E G D,k E A Q,k Q K Q,k Q K R]),
  ([P F I J,N D I J,N F M Q],[k A A A,k A A B,k A A G,k A A M,k O L K,k Q I E,k G I J,k D M I,k A I M,k F D J,k E B D,k L I E]), ([P E M S,P E L M,N D E L,P F J O,N D F G,P D J K,P E J K,P F G O,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q K O,k J M S,k D J B,k F A Q,k F D M,k D M I,k A G M,k A I K,k D M O,k B B D,k F D S,k B M D,k F B I,k F B R,k F D J,k J M D,k J O M,k E A T,k F F L,k D L K,k F F M,k L G D,k G O S,k G L T,k Q L A,k E A K,k K B J,k B Q K,k L R F,k J Q R,k M I J,k Q K T,k F A A,k D J I,k M A J,k G R F,k K S O,k E G D,k F E T]),
  ([N L M Q,P D J K,P F J O,P E J K,P F J K,N E F G],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k O L K,k Q I E,k Q K O,k D M I,k B R R,k A G J,k A G M,k E J K,k F D J,k Q K M,k E B J,k I Q D,k J M D,k J O M,k L G G,k A T E,k O K J,k O L B,k Q L B,k L A L,k Q K S,k M A J,k J S G,k F A A]), ([N D F J,N E F G,P F J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q K O,k D M I,k D D I,k A G J,k A G M,k A I R,k D M R,k E A M,k I Q M,k F B I,k D D G,k E B J,k E B F,k E G G,k J M D,k Q L D,k F R O,k G O L,k G R M,k I A S,k I M K,k L E D,k J Q A,k L D L,k E A K,k E B K,k F F I,k J Q L,k K T L,k L A D,k L F D,k J S S,k L S K,k F A A]),
  ([N E F G,P F J K],[k A A G,k A A R,k A A S,k Q L E,k B R R,k J R J,k Q K M,k G M G]), ([P D E L,P F J K],[k A A E,k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k Q K O,k Q L F,k G T A,k E M K,k D J A,k B D S,k F D S,k K I J,k G B D,k G B A,k K O E,k M A J,k F A A])
]
private def rs40 : List (List Lit × List Cid) := [
  ([P F J K],[k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k Q I E,k Q K O,k Q L F,k Q L G,k D M L,k B O G,k D A R,k E J K,k E M K,k J M Q,k D M K,k B E B,k B D S,k A I R,k A T E,k E A M,k F A K,k B F J,k K I J,k E B F,k E A J,k L A I,k G R M,k Q L B]), ([P F G O,P D J K,N D E L,P E L M,P E F G],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k K I R,k F R T,k D G M,k K J B,k D M I,k F B J,k D M A,k G M E,k G R M,k D A R,k E J K,k E Q M,k B Q E,k F B I,k K R L,k K R M,k D L T,k D J A,k F A Q,k D A Q,k D A T,k B Q F,k K O Q,k L F R,k G B L,k G B J,k F D S,k B Q B,k L R E,k K B I,k G M S,k D M O,k M I J,k Q K Q,k G R F,k O D G,k F B F]),
  ([P A B D,N K Q S,N D I J,N F G K,P D J K,P J K Q,P E M S],[k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k Q K O,k Q L I,k F F L,k G M E,k E S T,k B B D,k D A R,k E Q M,k B A F,k J S S,k B S E,k D A Q,k F Q F,k K T J,k M I I,k F E T,k G R J,k J O Q]), ([P A B D,P J K Q,P D F G,P E J K,N D I J,N F G K,P D J K,P E M S],[k A A A,k A A K,k A A L,k Q K O,k Q L K,k E Q M,k G Q R,k K T B,k J L E,k F E T]),
  ([P J K Q,P D J K,P D F G,P E J K,N F G K,P E M S,N D E L],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A R,k A A S,k O L K,k Q K O,k J S G,k B D A,k J M S,k G M E,k D A R,k E Q M,k Q L L,k D J A,k D A Q,k J M L,k F D S,k D T O,k I D M,k G F L,k I S L,k F A G,k G I D]), ([P D J K,P E M S,N D E L,P E L M,P E F G],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A S,k Q I E,k Q K O,k Q L I,k Q L J,k B D A,k D D F,k G R M,k D A R,k E Q M,k E A J,k A R R,k A R S,k F A Q,k D A Q,k J M L,k E G G,k J M M,k F A F,k D T O,k Q L M,k E S E,k M A J,k G F K,k G Q S,k K T D,k I D M,k J L E,k F E T]),
  ([N J K Q,N D J K,N D E L,N L M O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k O L K,k Q I E,k Q K O,k Q L I,k E K D,k D D F,k D G M,k D M I,k E Q M,k M A J,k E T B,k F B I,k K A T,k L F R,k D O A,k E A J,k J M L,k F A E,k F R G,k G Q S,k I F Q,k J L E,k E G J,k F E T,k K T D]), ([N E I S,P E J K,P J K Q,N D E M],[k A A G,k A A L,k A A S,k O L K,k Q I E,k Q L I,k K T B,k D I A,k K T J,k B F K,k E S T,k K Q B,k J S L,k E A O]),
  ([P D F G,P I L Q,P A B D,P J K Q,N D E M,N L M O,N D E L,P G K L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k J M M,k D D F,k I A I,k D D I,k I A D,k D A R,k E M K,k E Q M,k E A L,k E Q S,k I A Q,k D J A,k D A Q,k F E K,k J M L,k F D S,k E F O,k F A E,k K M I,k J Q Q,k A S B,k E G G,k Q L R,k F E T,k E G D,k J L E,k G R F,k G Q T,k E S K]), ([P A B D,P B D J,P E F G,P J K Q,N D E L,N L M Q,P E M S],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k L R E,k J M S,k F A Q,k I A I,k F F L,k D M I,k F B J,k A I R,k D A R,k E J K,k E M K,k E Q M,k B R T,k D E L,k D E O,k A J G,k F B I,k A T R,k D A Q,k B A O,k F E K,k B R S,k J Q M,k E F O,k E A O,k M R L,k Q L S,k E A J,k K I T,k K O Q,k L J A,k G R J,k F Q F,k K A O,k I K B]),
  ([N D E M,P I Q S,N I M O,P B F G,P D F O,P A D J,P J L M],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k Q K O,k D D F,k D G M,k D M I,k E T D,k D D I,k I A D,k E Q M,k E E G,k E T B,k K D G,k I A Q,k D J A,k J S O,k B M A,k K B D,k F D S,k F Q F,k G I E,k A S A,k I K M,k I I L,k E G J,k K B B,k F I K,k G Q T,k G R K,k A K M,k I R A,k F D R,k A K I,k A K J,k B K G,k O L L]), ([P E M S,P E F G,N D E L,P E L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k Q L O,k D D F,k D G M,k D M I,k D D I,k D G R,k G R M,k E Q M,k B R T,k B D D,k D S Q,k E B F,k E T B,k F B M,k I A Q,k D J B,k F A Q,k B M I,k B R S,k B D F,k B D I,k D K O,k A S L,k D E M,k Q L Q,k Q L T,k A B E,k D M O,k D O A,k D O O,k D Q M,k J M L,k J M M,k A Q B,k G F S,k F A E,k A K S,k K M G,k K B T,k E T R,k Q M A,k G B I,k G B K,k K Q M,k F D Q,k J L E,k D I L,k F M R,k L S Q,k A R M,k D I K,k K B B,k G A F,k B J T,k G A Q,k I A M,k K L K,k D R T,k E G J,k F D R,k K T D,k M A D,k F L M]),
  ([P J K Q,P E F G,N L M O,P G K L,N E M S,N D E L,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k D D L,k I A I,k D G M,k D G T,k D M I,k D G R,k I A D,k L B K,k A G J,k A G M,k D A R,k E J K,k E M K,k E Q M,k B R T,k D D R,k F B I,k D J A,k K Q M,k D A Q,k D A T,k B R S,k B S A,k B S B,k K O Q,k F D S,k O B D,k E A O,k E B R,k E B S,k E A J,k E F O,k L A M,k J L E,k J M M,k A R I,k G A I,k E Q S,k B J T,k L A T,k D R T,k E S T,k O B E,k J S B,k B L T,k L B J,k B L Q,k E T A,k F D Q,k O B I]), ([P E F G,P E L M,N D E L],[k A A D,k A A E,k A A G,k A A I,k A A L,k A A M,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k Q M B,k D M I,k G R M,k E Q M,k L B K,k F B I,k F B M,k F A Q,k B M I,k K O Q,k D K O,k E A J,k J M K,k E T G,k Q M D,k E S E,k M A J,k B L Q,k B L R]),
  ([P E L M,N D E L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k Q M E,k D G M,k D M I,k F B J,k D D I,k D G R,k G R M,k A G J,k A G M,k D A R,k E J K,k E Q M,k B Q E,k B R T,k F B I,k I A Q,k D J B,k F A Q,k E B I,k E B J,k D A Q,k B Q F,k B R S,k B S A,k B S B,k J M M,k L F R,k L G B,k E A O,k E B R,k E A R,k E B S,k D M O,k I A I,k L R E,k B A J,k B F M,k L J A,k F F D,k J S B,k E G G,k Q K S,k F F L,k J S L,k M I J,k Q L R,k F Q F,k F E T,k I K D,k E G D,k E B F,k G R F,k Q K Q,k F D R,k O D G]), ([N D E L],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k Q M F,k D M I,k D D I,k E Q M,k E A L,k E G Q,k E G R,k K I O,k E T B,k F B I,k I A Q,k J O T,k D E O,k F R O,k D I I,k L G B,k I O S,k E A J,k J L E,k A R I,k K G J,k E G G,k A R R,k I F Q,k K B B,k D O A])
]
private def rs41 : List (List Lit × List Cid) := [
  ([N G K Q,P D I L,P B D I,P L M Q,P J K Q],[k A A A,k A A G,k A A S,k O L K,k I A I,k F B E,k F B D,k L S G,k M B D,k G F F]), ([P D F O,N E M Q,P J K Q,N I L M,P D E I],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q K O,k L R E,k A G T,k D M I,k D A R,k E M K,k D L A,k G K I,k E T B,k D A Q,k D K T,k J F F,k J G R,k J S O,k I R L,k J A Q,k E F O,k G K E,k K A I,k Q M I,k K L B,k K L L,k G A D,k L S L]),
  ([P A B D,P D E I,N I L M,N A I J],[k A A K,k A A L,k A A R,k F E R,k I F Q,k K G J,k E G G]), ([P J K Q,N I L M,P D F G],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q M G,k L R E,k D D I,k E Q M,k A I B,k D L A,k F R O,k G A S,k G M G,k I A Q,k B M I,k D K T,k I O S,k K I O,k J R G,k G F R,k J L E,k D B D,k K B M,k Q M K,k F A M,k E T R,k D O A,k G A J,k Q M J,k B K J,k B L E,k L S L,k G A R,k G A D,k E G G,k K G J]),
  ([P E I L,P K Q R,P D E I],[k A A A,k A A E,k A A G,k A A K,k A A M,k A A R,k O L K,k Q I E,k F E R,k G A D,k D M I,k L R D,k A G M,k D O A,k L S K,k E T B,k F T T,k K K Q,k A Q B,k A Q D]), ([N I L M,P D F G],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k A A S,k O L K,k Q I E,k Q K O,k Q L I,k Q M G,k Q M L,k D M I,k A G M,k E Q M,k E S E,k E T B,k M A J,k G B A,k K I O,k J L E,k Q M M,k E O B,k K G J,k F R O,k E G G,k K L T,k I O S,k A Q D,k I F Q,k A Q B,k D O A]),
  ([N J K Q,N E I L,N L M Q,N L M O],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k O L K,k Q I E,k Q K O,k Q L I,k Q M G,k E O B,k D D F,k E D F,k D M I,k D G R,k A G M,k E Q M,k F A A,k A G S,k E T B,k F B I,k M A J,k L F R,k G B A,k G F B,k E A J,k K M M,k J O E,k A Q D,k F A E,k A Q B,k B L B,k F R G,k D O A,k E G K,k I F Q]), ([P A B D,N K Q R,P D F G,P B D I],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A S,k Q K O,k Q M G,k Q M O,k D A R,k E M K,k F F F,k D E O,k F G L,k I A S,k D A Q,k F E K,k F A O,k E F O,k J O F,k K M O,k E Q S]),
  ([N E F O,P D F O],[k A A K,k Q I E,k A Q B,k A G M,k A Q D]), ([P D E I,P D F G],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k O L K,k Q I E,k Q M G,k Q M O,k A G T,k D M I,k E T D,k I A D,k D E O,k G A A,k I A S,k E T B,k D J A,k Q M Q,k F D S,k I A I,k G B D,k Q M R,k D O A,k Q M S,k K K T,k K M M,k K R E,k G B A,k J E D,k G K E,k L T B,k F D Q,k D Q T,k F J T]),
  ([P D F G],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A R,k A A S,k O L K,k Q K O,k Q L I,k Q M G,k Q M T,k I A D,k E Q M,k D J A,k J L E,k F D S,k K I O,k G B D,k G B A,k K O J,k M A J,k E S E]), ([],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A A S,k O L K,k Q I E,k Q L I,k Q M G,k Q O A,k D M I,k F B J,k D G R,k A G J,k A G M,k B R T,k D M O,k E A J,k I Q B,k F B I,k B R S,k B S B,k F F G,k F F I,k L F R,k E A O,k E B S,k K O B,k L A D,k I A I,k O L B,k L J A,k F R O,k J S L,k I M K])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17))) (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20)))))) (.node (.node (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.node (.leaf rs24) (.leaf rs25)))) (.node (.node (.leaf rs26) (.leaf rs27)) (.node (.leaf rs28) (.node (.leaf rs29) (.leaf rs30))))) (.node (.node (.node (.leaf rs31) (.leaf rs32)) (.node (.leaf rs33) (.node (.leaf rs34) (.leaf rs35)))) (.node (.node (.leaf rs36) (.node (.leaf rs37) (.leaf rs38))) (.node (.leaf rs39) (.node (.leaf rs40) (.leaf rs41))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13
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
  have he10 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p10.1⟩
  have he11 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p10.2⟩
  have he12 : EvalCl fn [N J K M,N M Q R] := by by_contra hne; exact p11 ⟨(by cases hv : fn 7 8 10 <;> first | rfl | exact absurd ⟨N J K M, by simp, hv⟩ hne), (by cases hv : fn 10 12 13 <;> first | rfl | exact absurd ⟨N M Q R, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p12⟩
  have he14 : EvalCl fn [N M Q R] := ⟨N M Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 10 12 13 <;> first | rfl | exact absurd hv p13⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4.main
