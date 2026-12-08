import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2224 original clauses, 520
learned clauses, 16357 unit-propagation hints, max 105 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [N O R S,N R S T], [P O R S], [N I L Q,N F I K], [P I L Q]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m2F A B D E, .m3F A B D E, .m3T A B D F, .m1F A B D G, .m1T A B D G, .m3F A B D G, .m3T A B D G,
  .m1F A B D I, .m1F A B E F, .m2T A B E F, .m3F A B E F, .m1F A B E G, .m1T A B E G, .m1T A B F G, .m1T A B F I,
  .m3F A B F L, .m2F A B G L, .m3F A B G L, .m3F A B G Q, .m1F A B L Q, .m3F A B L Q, .m1T A D E F, .m2F A D E F,
  .m3F A D E F, .m3T A D E F, .m1F A D E G, .m1T A D E G, .m3T A D E G, .m3F A D E I, .m3T A D E I, .m1T A D F G
]
private def sp1 : List (OrigSpec) := [
  .m3T A D F G, .m3T A D F I, .m2T A D G I, .m2T A E F I, .m3F A E F I, .m3T A E F L, .m3F A E F Q, .m3F A E L M,
  .m3F A E L Q, .m3F A F G I, .m2F A F L Q, .m3F A F L Q, .m3F A G L Q, .m2F A I J K, .m3T A J K M, .m3T A J K O,
  .m2F A L M Q, .m3F A L M Q, .m3F A L O Q, .m1F B D E F, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m2F B D E G,
  .m3F B D E G, .m1F B D E I, .m2F B D E I, .m3F B D E I, .m1F B D E L, .m2F B D E L, .m3F B D E L, .m1T B D F G
]
private def sp2 : List (OrigSpec) := [
  .m3T B D F G, .m1T B D F I, .m3T B D F I, .m1F B D F K, .m1T B D F L, .m2F B D F L, .m3F B D G I, .m1F B D I K,
  .m3F B D I K, .m1F B D I Q, .m1F B D L Q, .m1F B E F G, .m1T B E F G, .m2T B E F G, .m3F B E F G, .m3T B E F G,
  .m3F B E F I, .m1F B E F L, .m2F B E F L, .m2T B E F L, .m3F B E F L, .m3T B E F L, .m2T B E G I, .m3F B E G I,
  .m3F B E G L, .m1F B E I K, .m3F B E I L, .m3F B E L M, .m1F B E L Q, .m2F B E L Q, .m3F B E L Q, .m3F B F I K
]
private def sp3 : List (OrigSpec) := [
  .m2F B F I Q, .m3F B F K Q, .m2F B F L Q, .m3F B F L Q, .m1F B G I K, .m1F B G L Q, .m1T B J K O, .m3T B J K O,
  .m3F B L M Q, .m3F B L O Q, .m3F B L Q R, .m3F B M O Q, .m1T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I,
  .m2T D E F I, .m3F D E F I, .m3T D E F I, .m1F D E F J, .m2T D E F J, .m1T D E F K, .m3T D E F K, .m1T D E F L,
  .m2F D E F L, .m3F D E F L, .m3T D E F L, .m3T D E F Q, .m1F D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I
]
private def sp4 : List (OrigSpec) := [
  .m2T D E G J, .m3T D E G J, .m1F D E G K, .m3F D E G K, .m1F D E G L, .m2F D E G L, .m3F D E G L, .m2T D E G M,
  .m1T D E I J, .m2T D E I J, .m3T D E I J, .m1F D E I L, .m3T D E I L, .m2T D E I M, .m2T D E J M, .m3T D E J M,
  .m2T D E J O, .m3T D E J O, .m3F D E K L, .m1T D E K O, .m1F D E L Q, .m3F D E L Q, .m1F D F G I, .m2F D F G I,
  .m2T D F G I, .m2T D F G J, .m3F D F G J, .m1F D F G L, .m3F D F G L, .m1T D F I J, .m2T D F I J, .m3T D F I J
]
private def sp5 : List (OrigSpec) := [
  .m2F D F I K, .m3F D F I K, .m2T D F I O, .m1F D F J K, .m2F D F J K, .m2T D F K O, .m3F D F L M, .m1T D G I J,
  .m2T D G I J, .m3T D G I J, .m1F D G I K, .m2F D G I K, .m3F D G I K, .m1F D G I L, .m1T D G J K, .m2F D G J K,
  .m3T D G J K, .m1T D I J K, .m2F D I J K, .m2F D I J L, .m3T D I K M, .m1T D I K O, .m2T D I K O, .m3T D I K O,
  .m3T D J K O, .m3T D J M O, .m3F D L O Q, .m3F D L O R, .m1F E F G I, .m2F E F G I, .m2T E F G I, .m3F E F G I
]
private def sp6 : List (OrigSpec) := [
  .m3F E F G K, .m1F E F G L, .m2F E F G L, .m3F E F G L, .m3T E F G L, .m1F E F I J, .m2T E F I J, .m1F E F I K,
  .m2F E F I K, .m2T E F I K, .m3F E F I K, .m1F E F I L, .m1T E F I L, .m2F E F I L, .m1F E F I M, .m1F E F I Q,
  .m3F E F I Q, .m2F E F J K, .m3F E F J K, .m1F E F J L, .m1F E F K L, .m2F E F K L, .m3F E F K L, .m1F E F K M,
  .m2T E F K O, .m3T E F K O, .m1F E F K Q, .m2F E F K Q, .m2F E F L M, .m3F E F L M, .m2F E F L O, .m3F E F L O
]
private def sp7 : List (OrigSpec) := [
  .m1F E F L Q, .m2F E F L Q, .m2T E F L Q, .m3F E F L Q, .m3T E F L Q, .m2F E F L T, .m3F E F L T, .m1T E G I J,
  .m2T E G I J, .m3T E G I J, .m1F E G I K, .m2F E G I K, .m2T E G I K, .m3F E G I K, .m1F E G I L, .m1F E G I M,
  .m2F E G J K, .m3F E G J K, .m1F E G J M, .m2F E G L M, .m3F E G L M, .m2F E G L Q, .m3F E G L Q, .m1T E I J K,
  .m2F E I J K, .m3F E I J K, .m1T E I J L, .m2F E I J L, .m3T E I J L, .m3F E I J M, .m2T E I J O, .m3T E I J O
]
private def sp8 : List (OrigSpec) := [
  .m3F E I J R, .m2F E I K L, .m3F E I K L, .m2T E I K O, .m3T E I K O, .m2F E I K Q, .m3F E I K Q, .m2T E I L Q,
  .m1F E I O R, .m2F E J K L, .m3F E J K L, .m3T E J K M, .m3T E J K O, .m2F E J M Q, .m2T E K L Q, .m3F E K M O,
  .m2F E K M Q, .m3F E K M Q, .m3F E K O Q, .m2F E L M Q, .m3F E L M Q, .m3F E L O Q, .m3F E L Q T, .m3F E M Q R,
  .m1F F G I J, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1F F G I K, .m2T F G I K, .m3F F G I K, .m3T F G I K
]
private def sp9 : List (OrigSpec) := [
  .m1T F G I L, .m1F F G I M, .m2T F G I M, .m2T F G I Q, .m1F F G J K, .m3F F G J K, .m1F F G J M, .m1T F G K M,
  .m2T F G L M, .m1T F G L Q, .m1T F I J K, .m2F F I J K, .m3F F I J K, .m2F F I J M, .m2T F I J M, .m3F F I J M,
  .m3T F I J M, .m3F F I J Q, .m3F F I J R, .m1F F I K L, .m2F F I K L, .m3F F I K L, .m3F F I K M, .m1F F I K Q,
  .m2F F I K Q, .m3F F I K Q, .m2F F I K R, .m3F F I K R, .m1F F I K T, .m2F F I L M, .m2T F I L Q, .m2F F I L T
]
private def sp10 : List (OrigSpec) := [
  .m1F F I O R, .m2F F J K L, .m3F F J K L, .m1F F J K Q, .m1T F J M O, .m2T F K L M, .m2T F K L Q, .m2T F K M O,
  .m3F F K M O, .m2F F K M Q, .m3F F K M T, .m2F F K O Q, .m3F F K O Q, .m2F F K Q T, .m3F F K Q T, .m1F F L M O,
  .m1F F L M Q, .m1T F L M Q, .m2F F L M Q, .m2T F L M Q, .m3F F L M Q, .m3T F L M Q, .m3F F L M R, .m2F F L M T,
  .m3F F L M T, .m1F F L O Q, .m2F F L O Q, .m3F F L O Q, .m3T F L O Q, .m1F F L O R, .m2T F L Q R, .m2F F L Q T
]
private def sp11 : List (OrigSpec) := [
  .m3F F L Q T, .m1F F M O Q, .m3F F M O Q, .m1F F M O R, .m3F F M O R, .m3T F M O T, .m2F F M Q R, .m3F F M Q R,
  .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J M, .m3T G I J M, .m1T G I J O, .m2T G I J O,
  .m3T G I J O, .m1F G I K L, .m2F G I K L, .m3F G I K L, .m2T G I K M, .m3T G I K M, .m1T G I K O, .m2T G I K O,
  .m3T G I K O, .m1F G I K Q, .m2F G I K Q, .m2T G I K R, .m2F G J K L, .m3F G J K L, .m1T G J K O, .m3T G J K O
]
private def sp12 : List (OrigSpec) := [
  .m1T G J L M, .m1T G J M O, .m3T G J M R, .m1F G K L O, .m2T G K M O, .m2F G K M Q, .m2F G K O Q, .m2T G L M O,
  .m1F G L M Q, .m1F G L O Q, .m3F G L O Q, .m3F G M O Q, .m1F G M O R, .m2F I J K L, .m3F I J K L, .m1F I J K M,
  .m2F I J K M, .m1F I J K Q, .m2F I J K Q, .m2F I J L O, .m2F I J L Q, .m1F I J M O, .m1F I K L M, .m2T I K L M,
  .m3T I K L M, .m1T I K L Q, .m2F I K L Q, .m1F I K M O, .m2T I K M O, .m3F I K M O, .m3T I K M O, .m2F I K M Q
]
private def sp13 : List (OrigSpec) := [
  .m3T I K M Q, .m3F I K O Q, .m2T I K O S, .m3T I K O S, .m2T I K Q R, .m3T I K Q R, .m2T I K R S, .m3F I L M Q,
  .m1T I L Q R, .m2T I L Q R, .m3T I L Q R, .m3F I M O Q, .m2T I M O S, .m3T I M O S, .m1T I M Q S, .m3T I M Q S,
  .m2T I M R S, .m2T I O R S, .m1F J K L O, .m3F J K L R, .m2F J K L T, .m3F J K L T, .m1F J K M O, .m2T J K M O,
  .m3F J K M O, .m2T J K M R, .m2F J K M T, .m2T J K O S, .m3T J K O S, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R
]
private def sp14 : List (OrigSpec) := [
  .m2T J K Q S, .m2T J K R S, .m2T J L M O, .m2T J L Q R, .m3F J M O R, .m2T J M O S, .m3T J M O S, .m1T J M Q R,
  .m2F J M Q T, .m2T J O R S, .m3T J O R T, .m2T J O S T, .m2T K L M O, .m1T K L M Q, .m2T K L M Q, .m3T K L M Q,
  .m2T K L M R, .m2T K L M T, .m2T K L O S, .m1T K L Q R, .m2T K L Q R, .m3T K L Q R, .m1T K L Q S, .m3T K L Q S,
  .m2T K L R S, .m1F K L S T, .m1F K M O Q, .m1T K M O Q, .m1F K M O R, .m2T K M O S, .m3T K M O T, .m1T K M Q R
]
private def sp15 : List (OrigSpec) := [
  .m2T K M Q R, .m3T K M Q R, .m1T K M Q S, .m2T K M Q S, .m2F K M R S, .m2T K M R S, .m2T K M S T, .m1T K O Q R,
  .m2F K O Q R, .m2F K O Q T, .m2T K O R S, .m3T K O R S, .m2F K O R T, .m3F K O R T, .m2F K O S T, .m3F K O S T,
  .m2F K Q R S, .m3F K Q R S, .m3F K Q R T, .m3T K Q R T, .m2F K Q S T, .m1F L M O Q, .m3F L M O Q, .m1F L M O R,
  .m3F L M O R, .m3F L M O S, .m1F L M Q R, .m1T L M Q R, .m2F L M Q R, .m2T L M Q R, .m1F L M R S, .m2F L M R S
]
private def sp16 : List (OrigSpec) := [
  .m3F L M R S, .m3T L O Q S, .m2T L O R S, .m2F L O R T, .m3F L O R T, .m2F L O S T, .m2F L Q R S, .m3F L Q R S,
  .m3F L Q R T, .m2F L Q S T, .m3T M O Q S, .m2F M O Q T, .m3F M O Q T, .m3T M O Q T, .m2T M O R S, .m3T M O R S,
  .m2F M O R T, .m2T M O R T, .m3F M O R T, .m3T M O R T, .m1F M O S T, .m2F M O S T, .m2F M Q R S, .m3F M Q R S,
  .m2F M R S T, .m3F M R S T, .m2F O Q R S, .m3F O Q R S, .m1T O Q R T, .m2F O Q R T, .m2T O Q R T, .m3F O Q R T
]
private def sp17 : List (OrigSpec) := [
  .m1T O Q S T, .m1T O R S T, .m3T O R S T, .m2F Q R S T, .m3F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J,
  .k5 A B D F K, .k5 A B D F M, .k5 A B D G J, .k5 A B D G M, .k5 A B D G O, .k5 A B D I J, .k5 A B D I M, .k5 A B D I O,
  .k5 A B D J M, .k5 A B D J O, .k5 A B D K O, .k5 A B D L O, .k5 A B D L Q, .k5 A B E F G, .k5 A B E F I, .k5 A B E F J,
  .k5 A B E G I, .k5 A B E G J, .k5 A B E G M, .k5 A B E I J, .k5 A B E I M, .k5 A B E K O, .k5 A B E L Q, .k5 A B F G M
]
private def sp18 : List (OrigSpec) := [
  .k5 A B F I J, .k5 A B F I O, .k5 A B F K M, .k5 A B G I J, .k5 A B G J R, .k5 A B G J S, .k5 A B G K O, .k5 A B I J O,
  .k5 A D E F G, .k5 A D E F I, .k5 A D E F K, .k5 A D E G J, .k5 A D E G M, .k5 A D E I J, .k5 A D E J M, .k5 A D E J O,
  .k5 A D E K O, .k5 A D F G J, .k5 A D F I J, .k5 A D F J M, .k5 A D F L M, .k5 A D G I J, .k5 A D G J M, .k5 A D G J R,
  .k5 A D G M R, .k5 A D I K O, .k5 A E F G J, .k5 A E F G M, .k5 A E F I J, .k5 A E G I J, .k5 A E G M O, .k5 A E J M O
]
private def sp19 : List (OrigSpec) := [
  .k5 A E L Q R, .k5 A F G I J, .k5 A F I J M, .k5 A F I J O, .k5 A F J R S, .k5 A G I J M, .k5 A G I J O, .k5 A G I K O,
  .k5 A G I Q R, .k5 A G J R S, .k5 A I K Q R, .k5 A J K O S, .k5 A J M R S, .k5 A J O R S, .k5 A L M R S, .k5 B D F G J,
  .k5 B D F G M, .k5 B D F I J, .k5 B D F I O, .k5 B D G I J, .k5 B D G I K, .k5 B D G J M, .k5 B D G J O, .k5 B D G K O,
  .k5 B D I J M, .k5 B D I J O, .k5 B D I K M, .k5 B D I K O, .k5 B D I M O, .k5 B D J M R, .k5 B E F G I, .k5 B E F G J
]
private def sp20 : List (OrigSpec) := [
  .k5 B E F G K, .k5 B E F I J, .k5 B E F K M, .k5 B E G I J, .k5 B E I J M, .k5 B E I J O, .k5 B E I K O, .k5 B E I M O,
  .k5 B E I O S, .k5 B E J K O, .k5 B E J M R, .k5 B E L M Q, .k5 B E L Q R, .k5 B F G I J, .k5 B F I J M, .k5 B F I J O,
  .k5 B F K O S, .k5 B F L M R, .k5 B F L Q R, .k5 B G I K O, .k5 B G I M O, .k5 B G I R S, .k5 B G J M O, .k5 B G K M O,
  .k5 B I J Q R, .k5 B I K M O, .k5 B I K O S, .k5 B I K Q R, .k5 B J K M O, .k5 B J K Q R, .k5 B J K R S, .k5 B J O R S
]
private def sp21 : List (OrigSpec) := [
  .k5 B L O Q S, .k5 D E F G I, .k5 D E F G J, .k5 D E F G K, .k5 D E F G O, .k5 D E F I J, .k5 D E F I K, .k5 D E F I M,
  .k5 D E F I O, .k5 D E F I Q, .k5 D E F K M, .k5 D E F K O, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F M O,
  .k5 D E F M Q, .k5 D E F Q R, .k5 D E G I J, .k5 D E G J M, .k5 D E G J O, .k5 D E G K M, .k5 D E G K O, .k5 D E G M O,
  .k5 D E I J M, .k5 D E I J O, .k5 D E I J R, .k5 D E I J S, .k5 D E I K M, .k5 D E I K O, .k5 D E I K Q, .k5 D E I L O
]
private def sp22 : List (OrigSpec) := [
  .k5 D E I M O, .k5 D E I O S, .k5 D E I Q R, .k5 D E J K M, .k5 D E J K O, .k5 D E J L M, .k5 D E J L O, .k5 D E J M O,
  .k5 D E J M R, .k5 D E J M S, .k5 D E J Q R, .k5 D E K M O, .k5 D E K M R, .k5 D E K O S, .k5 D E K Q R, .k5 D E L M O,
  .k5 D E L M Q, .k5 D E L M R, .k5 D E L Q R, .k5 D E O R S, .k5 D F G I J, .k5 D F I J M, .k5 D F I J O, .k5 D F I L O,
  .k5 D F I M O, .k5 D F I M Q, .k5 D F I O R, .k5 D F I Q R, .k5 D F I R S, .k5 D F J M R, .k5 D F J O Q, .k5 D F K L M
]
private def sp23 : List (OrigSpec) := [
  .k5 D F K M O, .k5 D F K M R, .k5 D F K O S, .k5 D F K Q R, .k5 D F L M O, .k5 D F L M R, .k5 D F L Q R, .k5 D F M O S,
  .k5 D F M Q S, .k5 D G I J M, .k5 D G I J O, .k5 D G I J Q, .k5 D G I J R, .k5 D G I J S, .k5 D G I K M, .k5 D G I K O,
  .k5 D G I L O, .k5 D G I M O, .k5 D G I O S, .k5 D G I Q R, .k5 D G I R S, .k5 D G J K M, .k5 D G J K O, .k5 D G J L O,
  .k5 D G J M O, .k5 D G J M R, .k5 D G J O Q, .k5 D G J O R, .k5 D G J R S, .k5 D G J S T, .k5 D G K M O, .k5 D G K M R
]
private def sp24 : List (OrigSpec) := [
  .k5 D G K O S, .k5 D G K Q R, .k5 D G K R S, .k5 D G L M O, .k5 D G L M Q, .k5 D G L Q R, .k5 D G M O S, .k5 D G M Q R,
  .k5 D G M R S, .k5 D I J M O, .k5 D I J R S, .k5 D I K M O, .k5 D I K M R, .k5 D I K O S, .k5 D I K Q R, .k5 D I K R S,
  .k5 D I L Q R, .k5 D I M O S, .k5 D I M Q R, .k5 D I M R S, .k5 D I O R S, .k5 D J K M O, .k5 D J K M R, .k5 D J K Q R,
  .k5 D J K R S, .k5 D J M Q R, .k5 D J M R S, .k5 D J M R T, .k5 D J O R S, .k5 D K M Q R, .k5 D L O Q S, .k5 D L O R S
]
private def sp25 : List (OrigSpec) := [
  .k5 E F G I J, .k5 E F G J O, .k5 E F G L O, .k5 E F I J M, .k5 E F I J O, .k5 E F I J Q, .k5 E F I K O, .k5 E F I L O,
  .k5 E F I M O, .k5 E F K M O, .k5 E F K O S, .k5 E F K Q R, .k5 E F K R S, .k5 E F L M O, .k5 E F L M Q, .k5 E F L M R,
  .k5 E F L Q R, .k5 E F M Q R, .k5 E F M R S, .k5 E F O Q R, .k5 E F O R S, .k5 E F Q R T, .k5 E G I J M, .k5 E G I J O,
  .k5 E G I J Q, .k5 E G I J R, .k5 E G I K M, .k5 E G I K O, .k5 E G I L O, .k5 E G I Q R, .k5 E G J K O, .k5 E G J L O
]
private def sp26 : List (OrigSpec) := [
  .k5 E G J R S, .k5 E G K M O, .k5 E G K O S, .k5 E G K Q R, .k5 E G L M O, .k5 E G L M Q, .k5 E G L Q R, .k5 E G M O S,
  .k5 E G O R S, .k5 E I J Q R, .k5 E I K M O, .k5 E I K O S, .k5 E I K Q R, .k5 E I K R S, .k5 E I L M O, .k5 E I L Q R,
  .k5 E I L Q S, .k5 E I M Q R, .k5 E J K M O, .k5 E J K O S, .k5 E J K Q R, .k5 E J M R S, .k5 E J O R S, .k5 E K L M Q,
  .k5 E K L M R, .k5 E K L Q R, .k5 E L M Q R, .k5 E L Q R T, .k5 F G I J M, .k5 F G I J O, .k5 F G I J R, .k5 F G I K O
]
private def sp27 : List (OrigSpec) := [
  .k5 F G I K Q, .k5 F G I L O, .k5 F G I M O, .k5 F G I O S, .k5 F G I Q R, .k5 F G I R S, .k5 F G J M R, .k5 F G J O R,
  .k5 F G J R S, .k5 F G K M O, .k5 F G K O S, .k5 F G K Q R, .k5 F G L M O, .k5 F G L M Q, .k5 F G L M R, .k5 F G L Q R,
  .k5 F G M Q R, .k5 F I J M O, .k5 F I J M T, .k5 F I J O S, .k5 F I J Q R, .k5 F I J R S, .k5 F I K M R, .k5 F I K Q R,
  .k5 F I L Q R, .k5 F I M Q R, .k5 F I M R S, .k5 F I O Q R, .k5 F I O R S, .k5 F J K O S, .k5 F J M R S, .k5 F J O Q R
]
private def sp28 : List (OrigSpec) := [
  .k5 F J O R S, .k5 F K L M Q, .k5 F K L Q R, .k5 F K M Q R, .k5 F K O Q S, .k5 F K O Q T, .k5 F K O R S, .k5 F K O R T,
  .k5 F L O Q S, .k5 F L O R S, .k5 F M O R S, .k5 G I J M O, .k5 G I J M Q, .k5 G I J M R, .k5 G I J M S, .k5 G I J M T,
  .k5 G I J O R, .k5 G I J O S, .k5 G I J Q R, .k5 G I J Q S, .k5 G I J R S, .k5 G I J S T, .k5 G I K L M, .k5 G I K M O,
  .k5 G I K M R, .k5 G I K M S, .k5 G I K M T, .k5 G I K O R, .k5 G I K O S, .k5 G I K Q R, .k5 G I K R S, .k5 G I L M O
]
private def sp29 : List (OrigSpec) := [
  .k5 G I L M Q, .k5 G I L Q R, .k5 G I L Q S, .k5 G I M O S, .k5 G I M Q R, .k5 G I M R S, .k5 G I M S T, .k5 G I O R S,
  .k5 G I O S T, .k5 G J K M O, .k5 G J K M R, .k5 G J K Q R, .k5 G J K R S, .k5 G J L M Q, .k5 G J M O Q, .k5 G J M Q R,
  .k5 G J M R S, .k5 G J O Q R, .k5 G J O R S, .k5 G K L M Q, .k5 G K L Q R, .k5 G K L Q T, .k5 G K M O S, .k5 G K M Q R,
  .k5 G K M R S, .k5 G K O Q S, .k5 G K O R S, .k5 G L M Q R, .k5 G L O Q S, .k5 G M O Q R, .k5 G M O Q S, .k5 G M O R S
]
private def sp30 : List (OrigSpec) := [
  .k5 I K L M O, .k5 I K L M Q, .k5 I K L M R, .k5 I K M O R, .k5 I K M O S, .k5 I K M O T, .k5 I K M Q R, .k5 I K M Q S,
  .k5 I K M R S, .k5 I K O Q S, .k5 I K O Q T, .k5 I K O R S, .k5 I K Q R T, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M R S,
  .k5 I L O Q S, .k5 I L O Q T, .k5 I L O R S, .k5 I L Q R T, .k5 I M O Q R, .k5 I M O Q S, .k5 I M O R S, .k5 J K M O S,
  .k5 J K M Q R, .k5 J K M R S, .k5 J K O Q S, .k5 J K O Q T, .k5 J K O R S, .k5 J K O R T, .k5 J K O S T, .k5 J L M Q R
]
private def sp31 : List (OrigSpec) := [
  .k5 J M O Q R, .k5 J M O Q S, .k5 J M O Q T, .k5 J M O R S, .k5 J M O R T, .k5 J O Q S T, .k5 K L M Q R, .k5 K L M Q S,
  .k5 K L M R S, .k5 K M O R S, .k5 M O R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F K, .k6 A B D E F L, .k6 A B D E F M,
  .k6 A B D E F Q, .k6 A B D E F S, .k6 A B D E F T, .k6 A B D E G L, .k6 A B D E G T, .k6 A B D E I K, .k6 A B D E I L, .k6 A B D E J K,
  .k6 A B D E J L, .k6 A B D E K L, .k6 A B D E K Q, .k6 A B D E L M, .k6 A B D E L Q, .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E M T
]
private def sp32 : List (OrigSpec) := [
  .k6 A B D E Q R, .k6 A B D E Q T, .k6 A B D F G L, .k6 A B D F K L, .k6 A B D F L Q, .k6 A B D F M Q, .k6 A B D G I K, .k6 A B D G I L,
  .k6 A B D G K L, .k6 A B D I K L, .k6 A B D I K M, .k6 A B D I L M, .k6 A B D J K L, .k6 A B D L M T, .k6 A B D L Q T, .k6 A B E F G T,
  .k6 A B E F K L, .k6 A B E F L Q, .k6 A B E F L T, .k6 A B E F M T, .k6 A B E F Q T, .k6 A B E G I L, .k6 A B E G K L, .k6 A B E G L Q,
  .k6 A B E G L T, .k6 A B E G M Q, .k6 A B E I K L, .k6 A B E I K Q, .k6 A B E I L T, .k6 A B E J K L, .k6 A B E K L T, .k6 A B E K O R
]
private def sp33 : List (OrigSpec) := [
  .k6 A B E K Q T, .k6 A B E L M Q, .k6 A B E L M T, .k6 A B E L O Q, .k6 A B E L O R, .k6 A B E L Q T, .k6 A B E Q R S, .k6 A B F I K L,
  .k6 A B F K L T, .k6 A B F L M Q, .k6 A B F L M T, .k6 A B F L O Q, .k6 A B F L Q T, .k6 A B G I K L, .k6 A B G L M Q, .k6 A B G L M T,
  .k6 A B G L O Q, .k6 A B G L Q T, .k6 A B L M O Q, .k6 A B L M Q T, .k6 A B L O R T, .k6 A B L O S T, .k6 A B L Q R S, .k6 A B L R S T,
  .k6 A B Q R S T, .k6 A D E F G L, .k6 A D E F G Q, .k6 A D E F G T, .k6 A D E F I Q, .k6 A D E F J K, .k6 A D E F K L, .k6 A D E F L M
]
private def sp34 : List (OrigSpec) := [
  .k6 A D E F L Q, .k6 A D E F L T, .k6 A D E F M Q, .k6 A D E F M T, .k6 A D E F Q T, .k6 A D E G K L, .k6 A D E G L M, .k6 A D E G L Q,
  .k6 A D E G L T, .k6 A D E G M Q, .k6 A D E G O Q, .k6 A D E I K L, .k6 A D E J K L, .k6 A D E K L T, .k6 A D E L M Q, .k6 A D E L M T,
  .k6 A D E L O Q, .k6 A D E L O R, .k6 A D E L Q T, .k6 A D E Q R S, .k6 A D F G K L, .k6 A D F G L Q, .k6 A D F G M Q, .k6 A D F I K L,
  .k6 A D F K M Q, .k6 A D F K O Q, .k6 A D F K Q T, .k6 A D F L M T, .k6 A D F L Q T, .k6 A D F O R T, .k6 A D G I K L, .k6 A D G J K L
]
private def sp35 : List (OrigSpec) := [
  .k6 A D G L Q T, .k6 A D I L M T, .k6 A E F I K L, .k6 A E F L M Q, .k6 A E F L M T, .k6 A E F L Q T, .k6 A E F Q R S, .k6 A E G I K L,
  .k6 A E G J K L, .k6 A E G K L T, .k6 A E G L M T, .k6 A E I J K L, .k6 A E J K L T, .k6 A E L M Q T, .k6 A E L M S T, .k6 A E L O R T,
  .k6 A E M R S T, .k6 A E Q R S T, .k6 A F G I K L, .k6 A F G J K L, .k6 A F I J K L, .k6 A F I K L T, .k6 A F I K Q T, .k6 A F L M Q T,
  .k6 A F L M R T, .k6 A F L M S T, .k6 A F L O Q T, .k6 A F L O R T, .k6 A F Q R S T, .k6 A G I L M T, .k6 A G Q R S T, .k6 A L Q R S T
]
private def sp36 : List (OrigSpec) := [
  .k6 A M Q R S T, .k6 B D E F G L, .k6 B D E F G M, .k6 B D E F G Q, .k6 B D E F G R, .k6 B D E F G T, .k6 B D E F I K, .k6 B D E F I M,
  .k6 B D E F J K, .k6 B D E F K L, .k6 B D E F K T, .k6 B D E F L M, .k6 B D E F L O, .k6 B D E F L Q, .k6 B D E F L T, .k6 B D E F M Q,
  .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F S T, .k6 B D E G I L, .k6 B D E G I M, .k6 B D E G K L, .k6 B D E G L Q, .k6 B D E G L T,
  .k6 B D E I K L, .k6 B D E I K M, .k6 B D E I K Q, .k6 B D E J K L, .k6 B D E K L T, .k6 B D E K M Q, .k6 B D E L M O, .k6 B D E L M Q
]
private def sp37 : List (OrigSpec) := [
  .k6 B D E L M T, .k6 B D E L O Q, .k6 B D E L O R, .k6 B D E L Q R, .k6 B D E L Q S, .k6 B D E L Q T, .k6 B D E L R S, .k6 B D E L R T,
  .k6 B D E L S T, .k6 B D E Q R S, .k6 B D F G I K, .k6 B D F G K L, .k6 B D F G L M, .k6 B D F G L Q, .k6 B D F G L T, .k6 B D F I K L,
  .k6 B D F J K L, .k6 B D F K L T, .k6 B D F K M Q, .k6 B D F K Q T, .k6 B D F L M R, .k6 B D F L M T, .k6 B D F L Q T, .k6 B D F M R T,
  .k6 B D F O R T, .k6 B D G I K L, .k6 B D G I L M, .k6 B D G I L T, .k6 B D G J K L, .k6 B D G L M T, .k6 B D I J K L, .k6 B D I K L T
]
private def sp38 : List (OrigSpec) := [
  .k6 B D I K Q T, .k6 B D I K S T, .k6 B D I L M T, .k6 B D J K L T, .k6 B D K M Q T, .k6 B D K M R T, .k6 B D L M S T, .k6 B D L O Q T,
  .k6 B D L O R T, .k6 B D L O S T, .k6 B D L Q R S, .k6 B D L R S T, .k6 B D Q R S T, .k6 B E F G J R, .k6 B E F I K L, .k6 B E F K M Q,
  .k6 B E F L M Q, .k6 B E F L M T, .k6 B E F L O Q, .k6 B E F L Q S, .k6 B E F L Q T, .k6 B E G I K L, .k6 B E G J K L, .k6 B E G L M T,
  .k6 B E I J K L, .k6 B E I K L T, .k6 B E I K M Q, .k6 B E I K Q T, .k6 B E I L M T, .k6 B E K M Q T, .k6 B E L M Q T, .k6 B E L M R T
]
private def sp39 : List (OrigSpec) := [
  .k6 B E L M S T, .k6 B E L Q R S, .k6 B E L R S T, .k6 B E M R S T, .k6 B E Q R S T, .k6 B F G I K L, .k6 B F G I K Q, .k6 B F G J K L,
  .k6 B F I J K L, .k6 B F I K L T, .k6 B F I K M Q, .k6 B F I K Q T, .k6 B F L M Q T, .k6 B F L M R T, .k6 B F L M S T, .k6 B F L O R T,
  .k6 B F L O S T, .k6 B F L Q R S, .k6 B F L R S T, .k6 B F Q R S T, .k6 B G L M Q T, .k6 B G L M S T, .k6 B G L O Q T, .k6 B G L Q R S,
  .k6 B G Q R S T, .k6 B I J K M Q, .k6 B L M O Q T, .k6 B L M O R T, .k6 B L Q R S T, .k6 B M Q R S T, .k6 D E F I J K, .k6 D E F L M Q
]
private def sp40 : List (OrigSpec) := [
  .k6 D E F L M T, .k6 D E L M S T, .k6 D E L Q R S, .k6 D F G I K L, .k6 D F G J K L, .k6 D F I J K L, .k6 D F I K L R, .k6 D F I K Q T,
  .k6 D F L M Q T, .k6 D F L M R T, .k6 D F M O S T, .k6 D G I K L T, .k6 D G I K M O, .k6 D G I K O R, .k6 D G I K Q T, .k6 D G J K L T,
  .k6 D G J K R T, .k6 D G J O R T, .k6 D I J K L R, .k6 D I J K L T, .k6 D I K O R T, .k6 D L M R S T, .k6 D L Q R S T, .k6 E F G I K L,
  .k6 E F G J K L, .k6 E F I J K L, .k6 E F I K L T, .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K O Q, .k6 E F I K O R, .k6 E F I K Q T
]
private def sp41 : List (OrigSpec) := [
  .k6 E F I K R T, .k6 E F I L M T, .k6 E F I O R T, .k6 E F K M Q T, .k6 E F K O Q T, .k6 E F K O R T, .k6 E F K O S T, .k6 E F L M Q R,
  .k6 E F L M Q T, .k6 E F L M R S, .k6 E F L M R T, .k6 E F L M S T, .k6 E F L O Q T, .k6 E F L O R T, .k6 E F L O S T, .k6 E F L Q R S,
  .k6 E F L Q S T, .k6 E F L R S T, .k6 E F M Q R S, .k6 E F M R S T, .k6 E F Q R S T, .k6 E G I K L S, .k6 E G I K L T, .k6 E G I K M Q,
  .k6 E G I K Q T, .k6 E G I L M T, .k6 E G I O S T, .k6 E G J K L Q, .k6 E G J K L T, .k6 E G K L S T, .k6 E G K M Q T, .k6 E G K O R T
]
private def sp42 : List (OrigSpec) := [
  .k6 E G L M Q T, .k6 E G L M S T, .k6 E G L O Q T, .k6 E G L O R T, .k6 E G L R S T, .k6 E G M O R T, .k6 E G M R S T, .k6 E G Q R S T,
  .k6 E I J K L Q, .k6 E I J K L T, .k6 E I J K R T, .k6 E I J O R T, .k6 E I J R S T, .k6 E I K M S T, .k6 E I K O S T, .k6 E I Q R S T,
  .k6 E J K L R T, .k6 E K M O Q T, .k6 E K M R S T, .k6 E K Q R S T, .k6 E L M O R T, .k6 E L M O S T, .k6 E L M R S T, .k6 E L Q R S T,
  .k6 E M Q R S T, .k6 F G I K L T, .k6 F G I K M Q, .k6 F G I K O R, .k6 F G I K Q T, .k6 F G I L M T, .k6 F G I Q S T, .k6 F G J K L R
]
private def sp43 : List (OrigSpec) := [
  .k6 F G J K L T, .k6 F G J K M Q, .k6 F G K M Q T, .k6 F G K M R T, .k6 F G K O Q T, .k6 F G K O R T, .k6 F G L M Q T, .k6 F G L M S T,
  .k6 F G L O Q T, .k6 F G M O R T, .k6 F G Q R S T, .k6 F I J K L Q, .k6 F I J K L R, .k6 F I J K L S, .k6 F I J K L T, .k6 F I J K M Q,
  .k6 F I J K Q T, .k6 F I J K R T, .k6 F I J L M T, .k6 F I J M Q T, .k6 F I J O R T, .k6 F I J O S T, .k6 F I J Q R S, .k6 F I J R S T,
  .k6 F I K L R T, .k6 F I K L S T, .k6 F I K M Q T, .k6 F I K M R S, .k6 F I K M R T, .k6 F I K M S T, .k6 F I K O R T, .k6 F I K O S T
]
private def sp44 : List (OrigSpec) := [
  .k6 F I K Q S T, .k6 F I K R S T, .k6 F I L M S T, .k6 F I L R S T, .k6 F I Q R S T, .k6 F J K M Q T, .k6 F J Q R S T, .k6 F K M O Q T,
  .k6 F K M R S T, .k6 F K Q R S T, .k6 F L M O Q T, .k6 F L M O R T, .k6 F L M O S T, .k6 F L M R S T, .k6 F L Q R S T, .k6 F M Q R S T,
  .k6 G I K M O R, .k6 G I K O R T, .k6 G I K O S T, .k6 G I L M S T, .k6 G I Q R S T, .k6 G L M O Q T, .k6 G L M R S T, .k6 G L Q R S T,
  .k6 G M Q R S T, .k6 I J K L Q T, .k6 I J K L R T, .k6 I J K M Q T, .k6 I J K R S T, .k6 I J L M Q T, .k6 I J L R S T, .k6 I J M O Q T
]
private def sp45 : List (OrigSpec) := [
  .k6 I J M O R T, .k6 I J M O S T, .k6 I J M R S T, .k6 I J Q R S T, .k6 I K Q R S T, .k6 I M Q R S T, .k6 K M Q R S T, .k6 L M Q R S T,
  .j35 A F E B D E, .j44 A G B E D F, .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B E D G,
  .j44 A I B F D E, .j44 A I E F B D, .j35 A I E B D G, .j35 A I F B D E, .j35 A I F B D G, .j35 A I F D E G, .j44 A J F I B E, .j44 A J F I D E,
  .j44 A J G I E G, .j44 A K B D F G, .j44 A K B D G J, .j44 A K B E D G, .j44 A L B D I K, .j44 A L B D J K, .j44 A L B E D F, .j44 A L B E I K
]
private def sp46 : List (OrigSpec) := [
  .j44 A L B F J K, .j44 A L D F J K, .j44 A L E F G I, .j44 A L E F J K, .j35 A L B D E F, .j35 A L B D E G, .j35 A L B D E I, .j35 A L B D G K,
  .j35 A L B F G K, .j35 A L B G I K, .j35 A L E B D F, .j35 A L E B D I, .j35 A L E D F G, .j35 A L E D F K, .j35 A L E G I K, .j35 A L F B D E,
  .j35 A L F B D I, .j35 A L F D E G, .j35 A L F D E I, .j44 A M B L D G, .j44 A M F K G J, .j44 A M G K F J, .j35 A M L B E G, .j35 A M L D E F,
  .j44 A O F I D E, .j35 A O L B D E, .j35 A O L G J M, .j35 A Q B D E F, .j35 A Q B D E L, .j35 A Q B D F L, .j35 A Q B F G K, .j35 A Q E B D F
]
private def sp47 : List (OrigSpec) := [
  .j35 A Q E B F L, .j35 A Q E D F G, .j35 A Q E D F L, .j35 A Q F B D E, .j35 A Q F B G L, .j35 A Q F D E G, .j35 A Q G B F L, .j35 A Q L B D E,
  .j35 A Q L B E F, .j35 A Q L B E G, .j35 A Q L B E K, .j35 A Q L B F K, .j35 A Q L B G K, .j35 A Q L B I K, .j35 A Q L D E F, .j35 A Q L D E K,
  .j35 A Q L D E O, .j35 A Q L D F K, .j35 A Q L D F M, .j35 A Q L D G K, .j35 A Q L D G O, .j35 A Q L D I K, .j35 A Q L E F K, .j35 A Q L E G L,
  .j35 A Q L E I K, .j35 A Q L F I K, .j35 A Q L F K O, .j35 A Q L G I M, .j35 A Q L G K O, .j35 A Q M B D E, .j35 A Q M B E L, .j35 A Q M B F L
]
private def sp48 : List (OrigSpec) := [
  .j35 A Q M B G L, .j35 A Q M D E G, .j35 A Q M D E L, .j35 A Q M D F K, .j35 A Q M E F L, .j35 A Q M F G I, .j35 A Q M F I K, .j44 B I E F D G,
  .j35 B I F D E G, .j44 B J F I D E, .j44 B J F I D G, .j44 B J F I E G, .j44 B K E F D G, .j44 B K E F D I, .j44 B K E G D F, .j44 B L D F G I,
  .j44 B L D F J K, .j44 B L E F D I, .j35 B L E D F G, .j35 B L E D G I, .j35 B L E D G J, .j35 B L E D G K, .j35 B L E D I K, .j35 B L E D J K,
  .j35 B L E F I K, .j35 B L E G I K, .j35 B L E I J K, .j35 B L F D E G, .j35 B L F D E I, .j35 B L F D E K, .j35 B L F D G I, .j35 B L F D G J
]
private def sp49 : List (OrigSpec) := [
  .j35 B L F D G K, .j35 B L F D I K, .j35 B L F D J K, .j35 B L F E I K, .j35 B L F F I K, .j35 B L F G J K, .j35 B L G D E F, .j35 B L G D E G,
  .j35 B L G D E I, .j35 B L G D I K, .j35 B L G E I K, .j44 B M E K D G, .j44 B M E K D I, .j44 B M E K G J, .j44 B M F I D E, .j44 B M F K D G,
  .j44 B M F K D I, .j44 B M F K E I, .j44 B M F L D K, .j44 B M G K D I, .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E K,
  .j35 B M L D G I, .j35 B M L D G K, .j35 B M L D I K, .j35 B M L F I K, .j44 B O E I D J, .j35 B O L D E F, .j35 B O L D E J, .j35 B O L D G I
]
private def sp50 : List (OrigSpec) := [
  .j35 B O M E G J, .j44 B Q F L E K, .j35 B Q D D E L, .j35 B Q E E I K, .j35 B Q E F L M, .j35 B Q F D I K, .j35 B Q G D E F, .j35 B Q G E I K,
  .j35 B Q L D E F, .j35 B Q L D E G, .j35 B Q L D E K, .j35 B Q L D E L, .j35 B Q L D E M, .j35 B Q L D E O, .j35 B Q L D F K, .j35 B Q L D G I,
  .j35 B Q L D I K, .j35 B Q L D I M, .j35 B Q L D K M, .j35 B Q L D L M, .j35 B Q L E F K, .j35 B Q L E I K, .j35 B Q L E I O, .j35 B Q L E K M,
  .j35 B Q L E K O, .j35 B Q L F I K, .j35 B Q L F K O, .j35 B Q L G K M, .j35 B Q M D E F, .j35 B Q M D E I, .j35 B Q M D E L, .j35 B Q M D F L
]
private def sp51 : List (OrigSpec) := [
  .j35 B Q M E F L, .j35 B Q M E G K, .j35 B Q M E I K, .j35 B Q M F G I, .j35 B Q M F I K, .j35 B Q M G L O, .j44 B R F L K O, .j35 B R Q D E L,
  .j35 B R Q D F K, .j35 B R Q D F L, .j35 B R Q D K M, .j35 B R Q D K O, .j35 B R Q E I K, .j35 B R Q E I O, .j35 B R Q E K M, .j35 B R Q E K O,
  .j35 B R Q E L M, .j35 B R Q E L O, .j35 B R Q F I K, .j35 B R Q F I O, .j35 B R Q F K M, .j44 D I E F F G, .j44 D J G I F G, .j44 D K E F F I,
  .j44 D K E F G I, .j44 D K E F G J, .j44 D K E G G I, .j44 D K E I G I, .j44 D K E I G J, .j35 D K E F G I, .j44 D L E F G I, .j44 D L E F G J
]
private def sp52 : List (OrigSpec) := [
  .j44 D L E F I K, .j44 D L E F J K, .j35 D L E F G I, .j35 D L E F G K, .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K,
  .j35 D L E I J K, .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j44 D M E G F J, .j44 D M E K F I, .j44 D M E K G I, .j44 D M E K G J,
  .j44 D M E L I K, .j44 D M E L J K, .j44 D M F K G J, .j44 D M F L G K, .j44 D M F L I K, .j44 D M F L J K, .j44 D M G K F I, .j44 D M G K F J,
  .j44 D M I K G J, .j35 D M K E G I, .j35 D M L G J K, .j44 D O E I F J, .j44 D O E I G J, .j44 D O E I J M, .j44 D O E J G M, .j44 D O E K F I
]
private def sp53 : List (OrigSpec) := [
  .j44 D O E K F J, .j44 D O E K G I, .j44 D O E K G J, .j44 D O E K G M, .j44 D O E K I J, .j44 D O E K J M, .j44 D O E L J M, .j44 D O E M G I,
  .j44 D O F I E J, .j44 D O F I G J, .j44 D O F I J M, .j44 D O F K G J, .j44 D O F K G M, .j44 D O F K J M, .j44 D O F L G M, .j44 D O F L J M,
  .j44 D O G I J M, .j44 D O G K F J, .j44 D O G K J M, .j44 D O G M F J, .j44 D O I J G M, .j44 D O I K F J, .j44 D O I K G J, .j44 D O I K G M,
  .j44 D O I K J M, .j44 D O I M G J, .j44 D O K M F J, .j44 D O K M G J, .j44 D O L M F J, .j44 D O L M G J, .j35 D O E F J M, .j35 D O E G I M
]
private def sp54 : List (OrigSpec) := [
  .j35 D O E G J M, .j35 D O G F J M, .j35 D O K F J M, .j35 D O K G I M, .j35 D O L F G J, .j35 D O L F J M, .j35 D O L G J M, .j44 D Q E F F L,
  .j44 D Q E K G O, .j44 D Q E L G I, .j44 D Q E L I K, .j44 D Q E M I K, .j44 D Q L M G I, .j35 D Q E F I K, .j35 D Q E F L M, .j35 D Q E G I K,
  .j35 D Q E G K M, .j35 D Q E I J K, .j35 D Q E I J M, .j35 D Q E I J O, .j35 D Q E I K M, .j35 D Q L F K M, .j35 D Q L G I K, .j35 D Q L G K O,
  .j35 D Q L I J M, .j44 D R E M I K, .j44 D R E Q F I, .j44 D R E Q G I, .j44 D R E Q I J, .j44 D R E Q I K, .j44 D R E Q I M, .j44 D R E Q K O
]
private def sp55 : List (OrigSpec) := [
  .j44 D R F M I K, .j44 D R F Q I K, .j35 D R L F K O, .j35 D R Q F I K, .j35 D R Q G K M, .j44 E L F G I K, .j35 E L F F I K, .j35 E L F G I K,
  .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L I G J K, .j35 E L J F I K, .j35 E L K F I K, .j35 E L K G I K, .j35 E L K I J K,
  .j44 E M F K G I, .j44 E M F K G J, .j44 E M F K I J, .j44 E M F L G K, .j44 E M F L I K, .j44 E M F L J K, .j44 E M G K F I, .j44 E M G L I K,
  .j44 E M I L J K, .j35 E M F G I K, .j35 E M F I J K, .j35 E M G F I K, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L G I K, .j35 E M L G I L
]
private def sp56 : List (OrigSpec) := [
  .j35 E M L G J K, .j44 E O F I G J, .j44 E O F I J M, .j44 E O F K G I, .j44 E O F K G J, .j44 E O F K G M, .j44 E O F K I J, .j44 E O F K I M,
  .j44 E O F K J M, .j44 E O F L G M, .j44 E O F L J M, .j44 E O F M G J, .j44 E O F M I J, .j44 E O G I F J, .j44 E O G I J M, .j44 E O G K F I,
  .j44 E O G K F J, .j44 E O G K J M, .j44 E O G L J M, .j44 E O G M F I, .j44 E O G M F J, .j44 E O I K G J, .j44 E O I K G M, .j44 E O I K J M,
  .j44 E O K M F I, .j44 E O K M F J, .j44 E O K M G J, .j44 E O L M F I, .j44 E O L M F J, .j44 E O L M G J, .j35 E O F G J M, .j35 E O F I J M
]
private def sp57 : List (OrigSpec) := [
  .j35 E O L F J M, .j35 E O L G J M, .j35 E O L I J M, .j44 E Q F G I K, .j44 E Q F K G M, .j44 E Q F K J M, .j44 E Q F L G I, .j44 E Q F L G K,
  .j44 E Q F L G M, .j44 E Q F L I K, .j44 E Q F L I M, .j44 E Q F L J K, .j44 E Q F L J M, .j44 E Q F L J O, .j44 E Q F L K O, .j44 E Q F M G K,
  .j44 E Q F M I K, .j44 E Q F M J K, .j44 E Q G L I K, .j44 E Q L M F I, .j44 E Q L M G I, .j44 E Q L M I J, .j44 E Q L M I K, .j35 E Q F G I K,
  .j35 E Q F G I M, .j35 E Q F G J K, .j35 E Q F I J M, .j35 E Q F I K M, .j35 E Q G F I K, .j35 E Q G F I M, .j35 E Q G F L M, .j35 E Q L F I K
]
private def sp58 : List (OrigSpec) := [
  .j35 E Q L F I M, .j35 E Q L F I O, .j35 E Q L F K M, .j35 E Q L F K O, .j35 E Q L F L M, .j35 E Q L F L O, .j35 E Q L G I K, .j35 E Q L G I M,
  .j35 E Q L G J K, .j35 E Q L G K M, .j35 E Q L G K O, .j35 E Q L G M O, .j35 E Q L I J K, .j35 E Q L I J M, .j35 E Q L I J O, .j35 E Q L I K M,
  .j35 E Q L I K O, .j35 E Q L K M O, .j35 E Q M F I K, .j35 E Q M G I K, .j44 E R F K I O, .j44 E R F M I O, .j44 E R F Q G I, .j44 E R F Q G J,
  .j44 E R F Q G K, .j44 E R F Q G M, .j44 E R F Q I J, .j44 E R F Q I K, .j44 E R F Q I M, .j44 E R F Q I O, .j44 E R F Q J K, .j44 E R F Q J M
]
private def sp59 : List (OrigSpec) := [
  .j44 E R G Q F I, .j44 E R G Q F J, .j44 E R G Q I K, .j44 E R G Q I M, .j44 E R G Q I O, .j44 E R K M J O, .j44 E R K Q F I, .j44 E R K Q G I,
  .j44 E R K Q G J, .j44 E R L M F I, .j44 E R L M G I, .j44 E R L M G J, .j44 E R L M I J, .j44 E R L Q F I, .j44 E R L Q F L, .j44 E R L Q G I,
  .j44 E R L Q G J, .j44 E R L Q I J, .j44 E R L Q I O, .j44 E R L Q K M, .j44 E R L Q K O, .j44 E R O Q G I, .j44 E R O Q G J, .j35 E R L F I K,
  .j35 E R L F K M, .j35 E R L G M O, .j35 E R M F I K, .j35 E R Q F I K, .j35 E R Q F K M, .j35 E R Q F K O, .j35 E R Q F L M, .j35 E R Q F L O
]
private def sp60 : List (OrigSpec) := [
  .j35 E R Q G I K, .j35 E R Q G I O, .j35 E R Q G K M, .j35 E R Q G K O, .j35 E R Q G L O, .j35 E R Q I J M, .j35 E R Q I K M, .j35 E S F I K M,
  .j35 E S F J L M, .j35 E S L G M O, .j35 E S L I J O, .j44 E T F I O R, .j35 E T F G L M, .j35 E T F I K L, .j35 E T F I K Q, .j35 E T F I L M,
  .j35 E T F J K L, .j35 E T F L M Q, .j35 E T F L M S, .j35 E T F Q R S, .j35 E T G I K Q, .j35 E T G K M Q, .j35 E T L F K M, .j35 E T L F K Q,
  .j35 E T L F L M, .j35 E T L F L Q, .j35 E T L G I K, .j35 E T L G K M, .j35 E T L G K Q, .j35 E T L I J Q, .j35 E T L I K Q, .j35 E T L I O S
]
private def sp61 : List (OrigSpec) := [
  .j35 E T L I R S, .j35 E T L K M Q, .j35 E T L K M R, .j35 E T L K O Q, .j35 E T L K O R, .j35 E T L K O S, .j35 E T L M O S, .j35 E T L Q R S,
  .j35 E T M F L M, .j35 E T M Q R S, .j35 E T Q F L M, .j35 E T Q F L Q, .j35 E T Q M R S, .j35 F L G I J K, .j35 F L K I J K, .j44 F M G L I K,
  .j35 F M G I J K, .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O G K J M, .j44 F O G L J M, .j44 F O I J G J, .j44 F O I J G M,
  .j44 F O J K J M, .j44 F O K M G I, .j44 F O K M G J, .j44 F O K M I J, .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M I J, .j35 F O K G J M
]
private def sp62 : List (OrigSpec) := [
  .j35 F O K I J M, .j35 F O L G I M, .j35 F O L G J M, .j35 F O L I J M, .j35 F O L I K M, .j44 F Q G L I K, .j44 F Q G L K M, .j44 F Q G L M O,
  .j44 F Q G M I K, .j44 F Q K L I K, .j44 F Q L M G I, .j44 F Q L M G L, .j44 F Q L M I J, .j44 F Q L M I K, .j44 F Q L M J K, .j44 F Q L M K O,
  .j35 F Q G I K M, .j35 F Q L G I K, .j35 F Q L G K M, .j35 F Q L G K O, .j35 F Q L G M O, .j35 F Q L I J K, .j35 F Q L I J L, .j35 F Q L I J M,
  .j35 F Q L I J O, .j35 F Q L I K M, .j35 F Q L I K O, .j35 F Q L I M O, .j35 F Q L K M O, .j35 F Q M G I K, .j35 F Q M I J K, .j35 F Q M I K O
]
private def sp63 : List (OrigSpec) := [
  .j44 F R G M I K, .j44 F R G Q I K, .j44 F R G Q K M, .j44 F R G Q K O, .j44 F R G Q L M, .j44 F R K Q G I, .j44 F R K Q G J, .j44 F R K Q G M,
  .j44 F R K Q I J, .j44 F R K Q I M, .j44 F R K Q I O, .j44 F R L M G I, .j44 F R L M G J, .j44 F R L M I J, .j44 F R L M I K, .j44 F R L M I O,
  .j44 F R L M J K, .j44 F R L Q G I, .j44 F R L Q G J, .j44 F R L Q G M, .j44 F R L Q G O, .j44 F R L Q I J, .j44 F R L Q I K, .j44 F R L Q I M,
  .j44 F R L Q I O, .j44 F R L Q J O, .j44 F R L Q K M, .j44 F R L Q K O, .j44 F R L Q M O, .j44 F R M Q L M, .j35 F R G I K L, .j35 F R L G K M
]
private def sp64 : List (OrigSpec) := [
  .j35 F R L I J O, .j35 F R L I M O, .j35 F R L K M O, .j35 F R M G I K, .j35 F R Q G I K, .j35 F R Q G K M, .j35 F R Q G K O, .j35 F R Q I K M,
  .j44 F S I R G J, .j44 F S K O G J, .j44 F S K O I J, .j44 F S K O I M, .j44 F S K R I J, .j44 F S K R I O, .j35 F T G I K L, .j35 F T G I K Q,
  .j35 F T G K M Q, .j35 F T G K M R, .j35 F T G K O Q, .j35 F T G K O R, .j35 F T G L M Q, .j35 F T G L M S, .j35 F T G Q R S, .j35 F T K I K L,
  .j35 F T L I K L, .j35 F T L I K Q, .j35 F T L I K R, .j35 F T L I M Q, .j35 F T L I O R, .j35 F T L I R S, .j35 F T L J K Q, .j35 F T L K M Q
]
private def sp65 : List (OrigSpec) := [
  .j35 F T L K M R, .j35 F T L K O Q, .j35 F T L K O R, .j35 F T L K O S, .j35 F T L K R S, .j35 F T L M O R, .j35 F T L M O S, .j35 F T L M R S,
  .j35 F T L Q R S, .j35 F T M I K Q, .j35 F T S I K L, .j44 G L I K J K, .j44 G M I L J K, .j44 G O I K J M, .j44 G O K L J M, .j44 G Q I K J O,
  .j44 G Q I K M O, .j44 G Q I L I K, .j44 G Q I L M O, .j44 G Q K L I K, .j44 G Q L M K O, .j35 G Q L K M O, .j44 G R I K M O, .j44 G R I Q M O,
  .j44 G R L Q K M, .j44 G R L Q K O, .j44 G R L Q M O, .j44 G R M Q I K, .j44 G R M Q K O, .j44 G S I R J O, .j44 G S O R J O, .j44 G T O Q J L
]
private def sp66 : List (OrigSpec) := [
  .j44 G T O Q J M, .j35 G T L I O S, .j35 G T L J K L, .j35 G T L K M Q, .j35 G T L K O Q, .j35 G T L K O R, .j35 G T L M O R, .j35 G T L M O S,
  .j35 G T L M R S, .j35 G T L Q R S, .j35 I O L J K L, .j44 I Q K M J O, .j44 I Q L M J K, .j44 I Q L M J O, .j35 I Q K J K L, .j35 I Q K J M O,
  .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J L M, .j35 I Q L J M O, .j44 I R K M J K, .j44 I R K M J O, .j44 I R K Q J K, .j44 I R K Q J M,
  .j44 I R K Q J O, .j44 I R K Q M O, .j44 I R L M J K, .j44 I R L M J O, .j44 I R L Q J K, .j44 I R L Q J L, .j44 I R L Q J M, .j44 I R L Q J O
]
private def sp67 : List (OrigSpec) := [
  .j44 I R L Q K M, .j44 I R L Q K O, .j44 I R L Q M O, .j44 I R M Q J O, .j35 I R K J K L, .j35 I R L J K L, .j35 I R L J M O, .j44 I S L Q J K,
  .j44 I S L Q K M, .j44 I S L Q Q R, .j44 I S O R J M, .j44 I T K M O R, .j44 I T K M R S, .j44 I T K Q O R, .j44 I T K Q R S, .j44 I T L M R S,
  .j44 I T L Q J S, .j44 I T L Q O S, .j44 I T L Q R S, .j44 I T M Q O R, .j44 I T M Q O S, .j44 I T M Q R S, .j44 I T O Q R S, .j44 I T O R K Q,
  .j44 I T O R R S, .j35 I T K Q R S, .j35 I T L J K L, .j35 I T L J M Q, .j35 I T L J O R, .j44 J R K Q M O, .j44 J S O R K L, .j44 J T K Q O R
]
private def sp68 : List (OrigSpec) := [
  .j44 J T K Q O S, .j44 J T K Q R S, .j44 J T L Q M S, .j44 J T L Q O S, .j44 J T L Q R S, .j44 J T M Q O R, .j44 J T M Q O S, .j44 J T M Q R S,
  .j44 J T O Q K L, .j44 J T O Q R S, .j44 J T O R K L, .j44 J T O R R S, .j44 K R L Q M O, .j44 K S L M Q R, .j44 K S L R Q R, .j44 K T L M O R,
  .j44 K T L M O S, .j44 K T L M R S, .j44 K T L O O S, .j44 K T L Q O R, .j44 K T L Q O S, .j44 K T L Q R S, .j44 K T L R O S, .j44 K T M O O Q,
  .j44 K T M O O R, .j44 K T M O O S, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S, .j44 K T M R O R, .j35 K T L M O Q, .j35 K T L M O R
]
private def sp69 : List (OrigSpec) := [
  .j35 K T L M O S, .j35 K T L M Q S, .j35 K T L M R S, .j35 K T L Q R S, .j35 K T M Q R S, .j35 K T Q M O R, .j35 L T M Q R S, .j35 L T Q M O S,
  .j35 L T Q M R S, .j35 L T Q Q R S, .j35 L T R Q R S, .j35 L T S Q R S, .j44 M S O Q Q R, .j44 M T O Q R S, .j44 M T O R R S, .j44 M T R S O R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))))) (.node (.node (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.node (.leaf sp24) (.leaf sp25))))) (.node (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29))) (.node (.node (.leaf sp30) (.leaf sp31)) (.node (.leaf sp32) (.node (.leaf sp33) (.leaf sp34))))))) (.node (.node (.node (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38))) (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42)))) (.node (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.node (.leaf sp50) (.leaf sp51)))))) (.node (.node (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55))) (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.node (.leaf sp59) (.leaf sp60))))) (.node (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.leaf sp64))) (.node (.node (.leaf sp65) (.leaf sp66)) (.node (.leaf sp67) (.node (.leaf sp68) (.leaf sp69)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P K L T,P E F L],[k A A A,k A A B,k A A K,k A A R,k B L Q,k G J Q,k A A Q,k B L O,k G D K,k K D I,k D O E,k F L Q]), ([P D E F,N F L M,N L M Q,N D G J,P A D E,P F G L],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k E E Q,k F F J,k E Q T,k A A M,k A A Q,k E T Q,k K O S,k E D S,k J R O,k D E K,k K O B,k J R K,k B O E,k E M O,k B O D,k F Q J,k E A B]),
  ([P L M R,N I L M,N L M Q,P M R S],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k K G M,k E Q T,k D B Q,k D D K,k A A M,k A A Q,k D B K,k D D L,k G D E,k G I F,k G L O,k G M F,k D A F,k E E Q,k J R O,k E G E,k E J O,k K O S,k K O B,k B O E,k B Q R,k E G M,k E M O,k B O D,k B Q Q,k F M I,k E M A,k J F E,k J R M,k D G O,k D Q J,k K G O,k E K R,k E O T,k I Q M,k I Q O,k J Q O,k K O T,k D O A,k D O E,k G D G,k J F B,k E J D,k D S L,k J F D,k F O R,k D Q A,k D E G,k F A B]), ([P A B D,P G I Q,P M S T,P L M S,N L M Q,N F I J,P D F G,P E G L],[k A A D,k A A E,k A A K,k A A R,k G F T,k E Q T,k F A B,k A A Q,k E J O,k D Q A,k F B A,k J F D,k D J T,k F A L,k I L D]),
  ([N F G I,P E F I,N L M Q,N I Q R,P L M S,P M S T,P D I K,P I J Q,N D L O,N F I J],[k A A D,k A A E,k A A G,k A A I,k A A O,k A A R,k E J D,k D S D,k E I O,k E Q T,k E I T,k D D K,k A A Q,k G M B,k D D L,k E D Q,k I T K,k K G O,k D A E,k G F T,k K Q B,k E K R,k E J M,k D F B,k F R F,k I Q M,k D E G,k F O R,k I D A,k D S L,k F S S,k J F B]), ([N D E F,P L M S,N L M Q,P M S T,N D L O,N L M R,N F L O],[k A A A,k A A D,k A A E,k A A G,k A A O,k A A R,k D O O,k B R R,k E Q T,k D D K,k E D R,k A A M,k A A Q,k G E L,k K O S,k B R Q,k D D L,k D A G,k B E L,k J R O,k J T Q,k K O B,k J T S,k B O D,k E B Q,k E G M,k E M O,k B Q Q,k E M A,k J R M,k D O E,k F J A,k F R Q,k K Q D,k G D G,k J O T,k J R K,k D F E,k D I K,k D J I,k F D K,k J Q O,k G R Q,k E O T,k F J Q,k K G L,k J F E,k D L E]),
  ([N E L M,P G J O,P L M S,P M S T,N L M Q,P D E F,P F G L,N D E G,N D E J,P D G I],[k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k D L L,k D R S,k E K T,k D D K,k A A Q,k A F M,k E R S,k B F B,k F R F,k D A E,k G L A,k I Q O,k J D O,k E M R,k D G L,k K O T,k F K J,k F T Q,k G R R,k I D Q,k D E K]), ([P E L M,P G J K,P D E F,P D G I,P G I L,P L M S,P M S T],[k A A B,k A A K,k F S S,k G A T,k J M A,k I D B,k I L G,k F A A,k D E K]),
  ([N K Q R,N G I Q,P L M S,P M S T,P D E F,N F L Q,N L M Q,N J K R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k B Q Q,k E K T,k E Q T,k A F E,k D D K,k A A M,k A A Q,k E M A,k F L J,k D D L,k E R S,k B F B,k F O R,k E E L,k D A E,k G L A,k B F G,k E M R,k K G M,k B E B,k G L D,k E I D,k E O L,k B E J,k E A B,k E F O,k F M L,k K Q G,k F M B,k K Q F,k D Q D,k E O T,k I T I,k K G O,k F L L,k D S F,k J R M]), ([P K Q R,P D E F,N I K O,N I L M,N L M Q,P F O Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k E M S,k E I G,k E Q T,k D D K,k A A M,k A A Q,k D D L,k E R J,k G I B,k K O B,k B D A,k F K E,k F M M,k F T J,k G J Q,k K B Q,k K K K,k D J B,k I B J,k F L E,k K G O,k D R D,k E D S,k E O T,k J L S,k G I J,k I O A,k F A A,k D T R,k D E K,k F Q L]),
  ([N F L M,P D E F,P L M S,P M S T,P G I Q,N L M Q],[k A A D,k A A K,k E E Q,k J R K,k I E F,k E D S,k G A E,k F K T,k E J O]), ([P L M S,N G L O,P M S T,N F L Q,N L M Q,N I K O,N B L O,N D L O,P M R S],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k E K T,k D B Q,k D D K,k A A Q,k D B K,k D D L,k D M S,k B F B,k D A F,k B I L,k G L A,k K Q A,k K I K,k K Q E,k I F O,k E F B,k K Q J,k K Q I,k K Q K,k F L L,k F T Q,k K D E,k J E F,k F L E,k D Q A,k E E A,k I D L,k G J G,k E G D]),
  ([P F G I,P D E G,P F L M,P L M T,N E I J,N G L Q,N I K O,N K Q R,N D I J,N L M O,P G I K,P K Q T,N B M Q,P G I Q,N A M Q],[k A A E,k A A K,k G I M,k I J B,k I B E,k E Q S,k E B Q,k E G M,k G O Q,k F M I,k D E O,k D G O,k I D T,k G O K,k F E K]), ([N F G I,N E I J,P D E F,P L M T,N K Q R,N G L Q,N L M O,N D F L],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A R,k I L L,k D S D,k E D S,k E Q S,k A A Q,k A M L,k A M M,k E T L,k E B B,k J R E,k D E O,k E B Q,k E G M,k I E J,k F M I,k F E R,k D G O,k G O M]),
  ([P G I Q,P F L M,P L M T,N G L Q,N I K O,N K Q R,N L M O,P F G I,P K Q T,N B M Q,N A M Q,N F L Q,N E F L,N D F L],[k A A A,k A A B,k A A D,k J E F,k I L L,k I T J,k D Q A,k E F L,k K Q M]), ([N A B F,N E F L,N K Q R,N D E G,P K Q T,N B F I,P D E I],[k A A A,k A A B,k D F S,k G O S,k G J S,k D G L,k E O L,k I T I])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P F L M,P D E F,P K Q T,N K Q R,N F L Q,P G K L,P E K L,P L M T,N I K O,N G L Q,N L M O,N B M Q,N A M Q,P O Q T,N F M Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k G A S,k E Q S,k A F E,k D D K,k A A M,k A A Q,k A S D,k I T J,k F Q E,k E R J,k E E L,k K Q O,k J E Q,k B F G,k B D M,k K Q Q,k G L D,k G J D,k E A B,k E F O,k I L J,k E M O,k F K F,k F T L,k J E J,k I B I,k D Q O,k D Q F,k G Q B,k K Q R,k J E G,k F E K,k E A T,k I D O,k I D S,k D R Q,k D E K,k I F T,k I L K,k D F O,k E O L,k G J S,k J E L,k G Q F,k D L J]), ([P D E F,N K Q R,N L M Q,P L M T,P K Q T,N F L Q,N I K O,N G L Q,N B M Q,N A M Q,P O Q T,N F M Q,N I M O],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k E I G,k E K T,k E Q B,k E Q T,k A F E,k D D K,k A A M,k A A Q,k F L J,k D D L,k E R J,k E R S,k B E L,k F L F,k F O R,k E E L,k D A E,k A S A,k E E I,k B G B,k F Q B,k K Q S,k G L F,k B F O,k E E O,k J R O,k J R R,k E M A,k I E F,k E G M,k J R M,k F M I,k A R F,k D S F,k D G O,k K G O,k E O T,k I O L,k K O T,k A R D,k E J M,k G O M,k F E R]),
  ([P G L M,N D I J,P L M T,P D I K,P D F G,N F I J,P E G L],[k A A A,k A A B,k A A K,k A A R,k B A D,k F J K,k F S G,k B L Q,k A A Q,k B A B,k B L O,k F M S,k I L D,k D I A,k D J T,k G O J,k G O O,k F E A,k D E O,k I D F]), ([P B D F,P D F G,P G I K,P D G L,P L M T,P E F I,N L M Q,N F I J,N I Q R,P F G L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k F O K,k F O M,k F O Q,k I D A,k B J J,k E Q B,k E Q T,k E T F,k D D K,k A A M,k A A Q,k B D S,k E I O,k K G A,k F O L,k E S K,k G A O,k B E K,k F O R,k F R Q,k G D T,k K O B,k K F D,k F O S,k D I A,k D S L,k K G O,k E J L,k J F B,k D S Q,k F E A,k D F G,k G O J,k J B S,k I I T]),
  ([N E I J,N F I J,N L M Q,P L M T,N D E J,N I Q R,N D E F,N F L M,N K Q R,N D E I],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k A L J,k D O E,k D G O,k D Q J,k E Q T,k D D K,k A A Q,k E R S,k F J A,k I T K,k J R O,k D A E,k E B Q,k E M O,k K I I,k E K S,k E Q A,k J Q O,k D I K,k G D G,k D S D,k E J D,k K R A,k E B B,k E J M,k K R B,k D J T,k I L D,k F G R,k J D M,k J F D,k A K D,k D Q A,k D E G,k F A B]), ([N F L M,N D E J,N L M Q,P L M T,N D E F,N K Q R,N D E I,N L M R],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k E Q T,k E S A,k A A Q,k D A G,k B E L,k J R O,k J T Q,k J R Q,k J T S,k E B Q,k E M O,k B O D,k E O L,k B Q Q,k E M A,k J R M,k D O E,k K R D,k I T K,k A T I,k J F E,k F S F,k F M S,k I L D,k I L F,k I L I,k D I A,k D J T,k E A B,k J R K,k D S D,k G O J,k K R A,k F E A,k E J M,k I D A]),
  ([N I K Q,P F G I,P L M T,N A E F,N B E F,P E L M,N K Q R],[k A A A,k A A B,k A A D,k A A K,k E B Q,k E M O,k B L Q,k F M S,k B L O,k I L I,k G D G,k I L F,k D F E,k D K B,k F E A,k G O L,k I D F,k D E O]), ([N D F L,N G L M,N A E F,N B E F,P K Q T,N I K O,N D E F,N F L Q,N K Q R,N L M Q,P L M T,P E L M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k A K G,k D T F,k E B D,k A A M,k A A Q,k A L D,k A M L,k G I G,k D Q A,k D S D,k K R F,k G D R,k G F I,k I R K,k D I M,k D T R,k D K L,k G J S,k I B G,k G O T,k E O L,k D E K,k I L G]),
  ([N B D F,N A E F,P L M T,N B E F,P E L M,N K Q R,N E L Q,N I K O],[k A A D,k A A E,k A A K,k A A R,k B D D,k F M S,k A A Q,k E Q T,k I L D,k A G A,k D J T,k D K L,k B D K,k I R K,k B D L,k K R F]), ([N I K Q,P G L M,P L M T,N D E F,N A E F,N B E F,P E L M,N K Q R],[k A A A,k A A B,k A A D,k A A K,k E B Q,k E K G,k K R F,k B L Q,k F M S,k B D L,k D S D,k B L O,k I L I,k B D K,k D I M,k K R A,k I T K]),
  ([P F L M,N K Q R,P K Q T,N I K O,N D E F,N F L Q,N G M Q,P L M T,N L M Q,N E L Q,P E F M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k D O Q,k A S M,k E Q T,k A A M,k A A Q,k F J D,k F R T,k F M S,k K R I,k D S A,k I L D,k F Q E,k G M G,k A J R,k K R G,k D Q O,k K R J,k G D R,k I R K,k J F A,k D I M,k D K L,k A L F,k G J S,k G O T,k D Q A,k E O L,k G F I,k I L G,k D T R,k D E K,k I B G]), ([P L Q R,P L R S,P L M T,P K Q T,N I K O,N G M Q,N B M Q,N A M Q,P O Q T,N F M Q,N I M O,N L M Q,P M S T,P M R S],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k E Q T,k D B A,k D B Q,k D D K,k A A M,k A A Q,k D A T,k D B K,k G A M,k G D F,k G I G,k G L Q,k G M G,k B E L,k B J A,k A J J,k A Q K,k B L K,k K Q L,k D A Q,k K L O,k K Q T,k D O R,k K R K,k J R O,k J R Q,k E G M,k E I D,k F M I,k F M L,k K R E]),
  ([N D E F,N I K Q,P L M T,N K Q R,N L M Q,N L M R,N F M O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A O,k E B Q,k E G M,k E K G,k D O R,k E Q T,k E L K,k B A I,k F M I,k I K S,k D A I,k F M L,k K R E,k A S M,k F J D,k F R T,k F M S,k K R F,k K R J,k I L D,k B D L,k D S D,k E B B,k B D K,k A M L,k D I A,k F I L]), ([N G L Q,P F L M,P L M T,P G I K,N I K O,N K Q R,N L M O,P K Q T,N B M Q,P G I Q,N A M Q,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A K,k G A S,k E Q S,k A F E,k I T J,k I T G,k F Q E,k D Q A,k I L L,k K Q O,k K Q M]),
  ([P F G I,P F L M,P D I K,P L M T,N D I J,P A D E,P D E G,P G I K],[k A A A,k A A B,k A A K,k B L Q,k B L O,k F K A,k F T E,k G O Q,k G O K,k D E O,k F E K,k I D T]), ([P F L M,P D I K,P L Q T,P D E F,P L M T,P G I K,N I K O,N K Q R,N L M O,P K Q T,N B M Q,N A M Q,N I Q R,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A K,k G A S,k E Q S,k A F E,k I T J,k I T G,k F Q E,k D G O,k D Q A,k E F O,k I L L,k I A T,k K R O,k K R Q,k B A F,k E D S,k E G D,k E T L,k G O M,k D E O,k F E R,k I E J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N I K Q,N K Q R,N L M Q,P L M T,P K Q T,P L Q T,N I K O,N B M Q,N A M Q,P O Q T,N F M Q,N I M O,P I J Q,N I Q R,N L M R,N F M O],[k A A A,k A A E,k A A K,k A A O,k E B Q,k E G M,k E K G,k E M O,k K R M,k E Q T,k E L K,k B E L,k F M I,k D A I,k F L I,k K R R,k B G T,k E E O,k J R M,k K Q T,k I E F,k A R F,k J R L,k F E T,k D G O,k A R D,k G O M]), ([N F G I,N E F I,P F G M],[k A A D,k A A K,k B D L,k E D S,k B D K,k F L A,k D O E]),
  ([N D E F,P I K Q,N E M Q,N I K O,N E F I,P G J K,P D G I,P L M T,P F L M,P D J K,N F M O],[k A A B,k A A K,k D G J,k D O R,k I K T,k A S M,k F J D,k F R T,k J O I,k F G R,k I B G,k I L G,k D E K,k F A R,k G O T,k I R L,k D K L]), ([P L R S,P M Q R,N I K O,P K Q T,P L Q T,P O Q T,N K L R,P L M T,P M S T,P M R S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k B L Q,k D B Q,k D D K,k A A M,k A A Q,k B L O,k D B K,k F K S,k G A O,k G I I,k G L R,k G M I,k G M Q,k G O E,k G O G,k B F E,k B J A,k B O L,k G L B,k K R L,k B O J,k B R B,k B S D,k D A L,k E G R,k E M T,k E M A,k K R S,k F T L,k G D R,k J R I,k J R O,k K E J,k K R T,k G I M,k G I O,k D T R,k E F L,k K G M,k F M B,k E D G,k E O L,k K S A,k F L L,k F L S,k I T I,k J E S,k D G L,k D Q O,k G O S,k I D M,k F E K]),
  ([P M Q R,P M R S,N I K O,P L M T,P K Q T,P L Q T,P O Q T,P L R T,N K L S,P M S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k G M K,k D B Q,k D D K,k A A M,k A A Q,k K S B,k D B K,k F K S,k G A O,k G I I,k G L R,k G M I,k G O E,k G O G,k B S I,k D A R,k D B F,k K L Q,k B J A,k B O L,k B T S,k D A S,k D B G,k E G S,k E O A,k K J G,k K J J,k K I M,k B Q S,k E D I,k E O M,k E M B,k K R S,k F T L,k G D R,k J R I,k J R O,k K E J,k K R T,k G I M,k D T R,k E F L,k K S A,k F M B,k F L L,k F L S,k I T I,k J E S,k D G L,k D Q O,k G O S,k I D M,k F E K]), ([P F L M,P I K Q,P D E F,N G K O,P K Q T,N I K O,P D G I,P L M Q,P M Q T,P M O Q,P O Q T,P F M Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k B I D,k G A R,k F T M,k G B I,k G L K,k A A M,k B O G,k I T J,k G L Q,k E G Q,k E M R,k I D M,k I D Q,k D Q J,k D Q O,k K I R,k J L Q,k E Q A,k F A A,k B K Q,k D E K,k I L K]),
  ([P I K Q,P F G I,P K Q T,P M R S,P O Q T,P M Q T,P D E F,N I K O,N M Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k G I M,k E T F,k D B Q,k D D K,k A A M,k B M K,k A A Q,k B K I,k D T R,k E F L,k D B R,k D B K,k G O D,k B E L,k F K F,k F T L,k J R J,k K D J,k K E J,k B K G,k I B I,k F L Q,k F L S,k D Q F,k E E T,k K S E,k J A B,k E Q G,k G K K,k G L E,k E M G,k E M J,k G L G,k K L M,k K M Q,k B T D,k G L Q,k G J Q,k G K T,k J E J,k D F S,k I B J,k K F F,k D Q M,k F E I,k D R B,k D Q G,k G Q B,k J E L,k J E I,k E O L,k E B G,k G B R,k I E R,k D E K]), ([P D E I,N I K Q,N J L M,N M Q R,N I K O,N E F I,P M R S,P F G I,N K L R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A K A,k E E F,k B L Q,k E E G,k D B Q,k D D K,k A A M,k B L O,k D B K,k B F D,k F M I,k F L J,k E G M,k B S S,k G L J,k K O B,k G I A,k G K L,k G L I,k F K E,k F T J,k G I J,k G J Q,k G Q B,k E F K,k K E S,k D F S,k D J A,k I B J,k I B I,k F E I,k G O A,k D R E,k D Q G,k D R I,k B B J,k J E D,k J E E,k F M M,k E B G,k E O R,k I E R,k I L R,k D E K]),
  ([P K Q R,P K M Q,N E F L,N D E I,P D E F,N I K Q,P M O Q,N I K O,P F G I,P E J M,N M Q R,N K L R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k D Q Q,k B S D,k B L Q,k I T J,k D Q R,k A A M,k B L O,k D G O,k G I B,k G L J,k G L Q,k K O B,k B A T,k B B T,k J E M,k F S J,k G I J,k J L O,k A S D,k F G O,k E O R,k D F L,k A T M,k K E S,k F A A,k I L R,k F D Q,k A L B,k D E K,k D Q G,k I E L,k J E D,k E B G]), ([P K M Q,N E F L,P O Q T,P M O Q,P F G I,N I K Q,N D E I,P D E F,N I K O,N M Q R,N K L R,P M Q T],[k A A A,k A A B,k A A D,k A A R,k B L Q,k I T J,k A A Q,k B L O,k A L K,k D G O,k D Q I,k B D M,k G M R,k G J A,k D R G,k K S I,k E M O,k B K B,k G I J,k I T G,k B K A,k K M Q,k D Q A,k E F T,k F G E]),
  ([N E F L,P F G I,P L M T,N I K Q,N M Q R,P O Q T,P M O Q,N D E I,P D E F,N I K O,N K L R,P M Q T],[k A A A,k A A B,k A A D,k D Q Q,k K S J,k B L Q,k I T J,k B S T,k E R F,k B L O,k A L K,k D G O,k B S S,k J A D,k A L J,k E B Q,k E M O,k I T G,k K R Q,k D Q A]), ([P F G I,P D E F,P M Q T,P O Q T,N M Q R,P L M T,N I K O,N K L R,P M R S,P K Q T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k K S F,k B L Q,k E T F,k D B Q,k D D K,k A A M,k A A Q,k B L O,k G M O,k D B K,k F L F,k B F E,k K S G,k B F D,k K S K,k F L J,k F L L,k F L Q,k K O S,k K M Q,k K O B,k E E J,k E M O,k K D R,k J O T,k E R F]),
  ([P D E F,P M Q T,N M Q R,P K Q T,P O Q T,P L M T,N I K O,N K L R,P M R S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k K S L,k B L Q,k E T F,k A F E,k D B Q,k D D K,k A A M,k A A Q,k B D L,k E D S,k B L O,k D B K,k B E L,k B D K,k E T L,k F K T,k F L E,k B F E,k F O S,k K B Q,k K B R,k B F D,k A M Q,k K M Q,k K O B,k F L J,k D E O,k E B Q,k E E J,k I E J,k K B S,k G A D,k E R F,k J O R]), ([P D E G,P E F I,N M Q R,P M Q T,N K M O,P G K L],[k A A A,k A A B,k A A E,k A A K,k A A R,k B L Q,k E T F,k A F I,k F M E,k A A Q,k B L O,k A F G,k E F T,k I T K,k A I I,k F M G,k F S Q,k K G B,k J A O,k E R F]),
  ([P I K M,N F I J,P D F G,P L M Q,P M Q T,P E F I],[k A A E,k A A K,k A A R,k B M I,k A A Q,k I T K,k J A O,k G F S,k F J O,k F M R,k J O R,k I L D,k G R M,k D I A]), ([N A B D,P F J O,N K M O,P K M Q,P M Q T,N B D F,P A F G,P F G K],[k D E G,k G Q J,k I Q K,k F R D])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N F G I,N I K Q,N M Q R,P M Q T,P M O Q,P O Q T,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k B L Q,k B D L,k D I T,k D S D,k E I O,k E T F,k E I T,k A A M,k A A Q,k B L O,k B D K,k B K A,k D O E,k A R K,k G D K,k I T O,k K S Q,k A R I,k K M Q,k K O B,k E R F,k K S O,k K I I,k D Q A,k E K S,k A T K,k G F Q,k E J J,k F O L,k I L B,k K S R,k F A J,k F A O,k D R L,k J M T]), ([N K M O,P A B D,P K M Q,P M Q T,P E G I,N G K M,N I K M],[k A A A,k A A B,k A A D,k A A K,k E A Q,k E M G,k B L Q,k B J I,k B L O,k B K O,k I T Q,k B K M,k F A J,k F B I,k D R L,k D K B,k J M T,k I L F,k F A O]),
  ([P K M O,N D E F,P M O Q,P O Q T],[k A A E,k G L G,k K M Q,k B G E,k K O S,k D O M]), ([P A B D,P K M Q,P M Q T,N K M O,N I K M,P E K L],[k A A D,k A A K,k E G K,k F A J,k D R L,k J M E,k F A D,k D Q A,k A T K,k K S T,k G F Q]),
  ([N E F K,N B E K,P D G K,P E F L,P K M Q,P M Q T,P G I K,N D E F],[k A A D,k D O K,k I K I,k K D R,k D I E,k D K B,k G Q L,k I B M,k F D A]), ([N F K M,N I K Q,N D E F,N K Q R,P B D F,P K Q T,P F G J,N K M O,P F G I],[k A A A,k A A B,k A A O,k E K G,k D S S,k J Q K,k J Q J,k B L Q,k F Q B,k E Q A,k E O G,k B L O,k K I I,k J T K,k F O R,k D O I,k D S F,k G D J]),
  ([P E G I,P K M Q,P M Q T,P E F L,P G I K,N D E F,P K Q T,N A B D,N M Q R,P M O Q,P O Q T,P E I K],[k A A A,k A A B,k A A G,k A A O,k K O S,k A T O,k G F I,k K T A,k B L Q,k A A M,k G F Q,k K S S,k B L O,k K O B,k E A Q,k G B B,k G D G,k D E E,k D O A,k K T E,k F Q A,k G E B,k A K E,k K T D,k D R L,k F S O]), ([N I K M,N D E F,N M Q R,P M Q T,P K Q T,P M O Q,P O Q T],[k A A A,k A A B,k A A D,k E R F,k K T A,k B L Q,k G M L,k E B L,k E G K,k E M G,k B L O,k E O J,k B B A,k B K B,k I K S,k B A T,k B K A,k K T B,k K T F,k D Q A,k A J M,k K S O,k G B D,k D O E,k B D K]),
  ([N F I J,N K Q R,P L M T,P I K M,P K Q T,P L M Q,P M Q T,N D E F],[k A A D,k A A E,k A A R,k D O E,k B M I,k A A Q,k K S Q,k F J A,k F R Q,k G D R,k J A O,k D S D,k K R F]), ([P M R S,P M S T,P L M T,P O Q T,N I K O,P L Q T,P L R T,N K L S,P K Q T],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A R,k K S D,k G M K,k D B Q,k D D K,k A A Q,k E T F,k D D D,k D B K,k D B L,k K S M,k K T G,k G K K,k G K L,k E S I,k B S S,k K T I,k G J S,k J Q B,k E D G,k G E I,k I K T]),
  ([N D E F,P M Q T,P L M Q,N K Q R,P J K M,P K Q T,P L M T,P I K M],[k A A A,k A A B,k K T I,k G J S,k J Q B,k E D G,k G E I,k I K T]), ([P F I J,P D E F,N I K O,P K Q T,P L M Q,P M Q T,P M O Q,P O Q T,P L M T,N M Q R,N K L R,P J K M,P L M R,N K Q R],[k A A A,k A A D,k A A G,k A A K,k A A O,k A A R,k B E M,k G A Q,k G J S,k J O S,k J Q B,k B D K,k D D K,k B O G,k B E L,k E I D,k K R T,k F L L,k F T M,k K A O,k E R J,k B E D,k J A I,k G J D,k I D M,k K S K,k G I M,k K S E,k D T R]),
  ([P F L M,N E F L,P D E F,P K Q T,P L M Q,P M Q T,P M O Q,P O Q T,P L M T,N I K O,N M Q R,N K L R,P L M R],[k A A D,k A A G,k A A K,k A A O,k A A R,k F T M,k K D D,k G L K,k K A O,k D D K,k B O G,k A A Q,k F L E,k E R J,k E G Q,k E D S,k I D M,k B D M,k K S K,k G J D,k G I M,k K S E,k D T R]), ([N E F L,P I K M,N F I J,P O Q T,P D E F,P K Q T,P L M Q,P L M T,N I K O,N M Q R,N K L R,P L M R],[k A A G,k A A K,k A A L,k A A O,k A A R,k B M L,k B M O,k D D K,k A A Q,k E R J,k E S E,k K M G,k D B L,k G K K,k K T M,k E S I,k E E O,k J A E,k G A K,k D R D,k I F L,k I B J]),
  ([P I K M,P L M R,P O Q T,P L M T,N I K O,N K L R,P K Q T,N M Q S,P M S T],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k B M L,k B M O,k E T G,k D D G,k D D K,k A A Q,k E R J,k E S E,k G K O,k K M G,k B T B,k D B L,k B T T,k G K K,k E S I,k K T K,k F L F,k K T L,k D I M,k K T O,k F J B,k F L Q,k I E F,k K D J,k G A D,k E M O,k J O R,k J O T,k F K T,k E D S]), ([P E F L,P D E F,P O Q T,P K Q T,P K M Q,P K R T,P M Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k K O S,k B L Q,k A F E,k E T Q,k F L Q,k D D K,k A A M,k A A Q,k B L O,k K D R,k D D L,k E S K,k G O F,k K O B,k K D J,k B F E,k K D T,k E M O,k B F D,k F L J,k E E J,k E E L,k K M Q,k B G Q,k F Q B,k E Q O,k E S S,k B F M,k I O M,k I O O,k B F R,k D E L,k E D J,k F Q J,k K K L,k D T J])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N I K Q,P I J M,P D E F,P J M O,N D F K,N M R S,N E F L,P O Q T,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k E G M,k E M O,k K I G,k B L Q,k I T J,k D D K,k E D K,k E I E,k B L O,k E R S,k E S K,k I O O,k J B K,k F M I,k I T G,k K D A,k F K K,k D G O,k D Q A,k F L E,k G R T,k I T E,k J D A,k G J I]), ([N F I J,N K Q R,N E F L,N M R S,N I K O,P J M O,P K Q T,P D E F,P O Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B L Q,k A F E,k B Q F,k B Q G,k A A M,k A A Q,k B L O,k B M O,k F L F,k B F E,k F O R,k E E B,k B F D,k D I A,k A S F,k E E L,k F I K,k K T S,k F T L,k K B R,k I B J,k F L E,k D R B,k E D S,k G I M,k E F K,k K E O,k I B I,k E O S,k D Q B,k K I Q,k I T I,k G L Q,k E O L,k J E L]),
  ([N G I K,N E G J,N B F I,N I K O,P J M O],[k A A K,k E F L,k K E O,k I B I,k D Q B]), ([N K Q R,P J M O,P D E F,N M R S,N E F L,P O Q T,P K Q T,N I K O],[k A A A,k A A B,k A A D,k A A K,k K T T,k B L Q,k A F E,k B D K,k F T I,k G J S,k J O Q,k B L O,k B D L,k E O L,k A S F,k I T I,k E E L,k L A A,k F Q B,k G I M,k I T G,k K T S,k E F F]),
  ([N M O Q,N E F L,N J K M,N I K O,P D E F,N M R S,P O Q T,P K Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k B L Q,k A F E,k D D K,k A A M,k A A Q,k B L O,k E Q Q,k E R J,k E S T,k B F E,k L A B,k B F D,k G L J,k K O B,k B G M,k F O T,k F T J,k G J Q,k K B Q,k I O M,k I B J,k F L E,k D R B,k E D S,k J L S,k G I J,k F A A,k L A A,k D E L,k G F M,k I B K,k E A E]), ([N G I K,N E F L,N M Q R,P M O Q,N G L M,N I K M,P D E F,P O Q T,N I K O],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k E Q L,k B K E,k D T Q,k E F K,k E M G,k B L Q,k E M F,k A A M,k K G S,k A A Q,k B K D,k B Q I,k G G T,k G L G,k K M Q,k K I A,k B F E,k F K E,k F T J,k G J Q,k K K K,k B F D,k I B I,k D F S,k D J A,k I B J,k D Q E,k F E I,k G M R,k D R B,k D R E,k D R G,k E T B,k J L S,k B B J,k K L M,k F A A,k F M M,k G L Q,k J E M,k E O R,k B K S,k I L R,k B K M,k D E K,k F J J,k F Q L,k I E R,k K F A,k E B G,k D I Q,k J E I]),
  ([P K L T,P D E F,P G I K],[k A A A,k A A B,k A A D,k A A K,k A A R,k B L Q,k A A Q,k B L O,k G I J,k K B Q,k E D S,k F L E]), ([P D E F,P M Q T,P O Q T,N I K M,N I K O,P K Q T,P L M T,N K L R,N M R S,P K R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A R,k B L Q,k B M G,k E T I,k D D F,k A A Q,k B L O,k D D G,k E R G,k E R Q,k B F E,k G M L,k K T R,k B F D,k L A D,k A S F,k K T M,k E E O,k G M E,k L A E,k B K B,k I T G,k L A F,k B K A,k D Q A,k K M Q,k F M E,k E E J,k E F T,k K B S,k G J A,k F L E,k B D M,k E D S]),
  ([N E F L,N K Q R,P K Q T,N D E F],[k A A A,k A A B,k A A R,k B L Q,k I K T,k A A Q,k B L O,k E D G,k I T F,k G J S,k D O E]), ([P F I J,N K Q R,P G M O,P O Q T,P K Q T,P G I K,N D E F,N M R S,P M Q T,P J M O,P K R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k D A B,k L A I,k B J J,k G J S,k G J T,k B L Q,k G B E,k G D J,k B D K,k D D K,k E S A,k D D O,k K K O,k B Q Q,k B L O,k A J R,k D O G,k B D L,k G B D,k E S K,k G E O,k E S F,k E M A,k J R B,k J Q T,k D Q I,k D T J,k E L R,k E O E,k F Q J,k I K I,k I L F,k B R I,k J T J,k G E D,k J M O,k F A O,k D E E,k D E L,k F Q B,k I O M]),
  ([N I J M,P I J Q,P G I K,P M Q T,N D E I,N F I J],[k A A A,k A A B,k A A D,k A A K,k A A R,k D Q I,k D S E,k E K A,k B L Q,k E I M,k A A Q,k B R I,k B L O,k J M O,k F O R,k G B B,k I L D,k D E E,k F A O]), ([P B D F,P F J M,P J M O,P O Q T,P D F G,P G K L,P F G L],[k A A G,k A A L,k A A O,k F O L,k F O Q,k D D K,k J Q D,k E S K,k K G D]),
  ([N K Q R,P G I K,P J M O,P O Q T,N D E F,N M R S,P M Q T,P K Q T,P G M O,P K R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L A J,k B J J,k B L Q,k D D K,k A A Q,k D O E,k B K O,k B L O,k E R S,k E S K,k A R K,k G D R,k B K M,k F J A,k I T K,k I T O,k A R I,k G E D,k K I F,k G G A,k F M I,k B Q Q,k E K D,k L A K,k K I G,k E D K,k E K Q,k E O S,k J Q E,k J Q R,k D I K,k G D G,k D S D,k L A L,k D J T,k I L D,k A F Q,k F R G,k I R E,k D E G,k F A J,k F A O,k I O E,k J O B]), ([P K Q R,N D E F,N K L R],[k A A G,k A A O,k B S D,k A A M,k G L Q,k K O B,k D O Q,k K O S]),
  ([N B D F,N I J M,P E L T,N D F I],[k A A A,k A A B,k A A K,k A G A,k D E F,k D K I,k F A O,k I L I]), ([P A B D,N G J M,P G J K,P D G I,N A F I,P E L T],[k A A B,k A A K,k G Q D,k F A O,k D K E,k I L G])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D G J,P E F L,P F L T,P D G I,N E F I,N B E I,N G J M],[k D I F,k D K E,k G O R,k I B G,k F D A]), ([P M Q T,N M R S,P K Q T,N I K O,P O Q T,P K R T,N K L R,N I K M,P L M T],[k A A A,k A A B,k A A G,k A A O,k A A R,k L A G,k D D F,k D D K,k A A Q,k L A O,k D D G,k D D L,k E R J,k L A I,k K T G,k E Q O,k E S S,k L A M,k D T Q,k E M O,k K E O,k B F J,k F K F,k G B G,k G D R,k K D J,k E O R,k B F I,k A J R,k D O E,k A T F,k D Q M,k G J S,k G K B,k A T E,k F S L,k E O L,k L A Q,k L A S,k L A R,k F Q B,k F Q M,k I K J,k D E L,k G E D,k I O M]),
  ([N D E F,P D G M,P K Q T,P G M O,P B D F,N K Q R,P I M R,P O Q T,N E F I,P D G J,P G J K],[k A A L,k A A O,k D A B,k D O G,k I K J,k E S M,k D D O,k J T J,k G E E,k F Q B,k I O M]), ([P F I J,P I M R,P B D F,P K Q T,P O Q T,P E F L,P G M O,P D G J,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K O S,k G J S,k G D J,k J O Q,k D D K,k A A M,k E S K,k K O B,k E O L,k F Q M,k D E L,k L B A,k F L J,k F L Q,k E E L,k K D T,k F Q B,k I O M]),
  ([P D G J,P B D F,P K Q T,P E F L,P O Q T,P G M O,N A B D,N M R S,P I M O,P J M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k K O S,k B L Q,k A O J,k D D K,k A A M,k A A Q,k B L O,k E R S,k K O B,k B E L,k F O R,k G E M,k F O S,k A M I,k A M J,k J Q T,k J R A,k E O E,k E O S,k L B B,k D S E,k K I G,k G D R,k K D J,k D O E,k F L Q]), ([P D E F,P B D G,P J M O,P O Q T,P K Q T,P E F L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k K O S,k B L Q,k F L Q,k D D K,k A A M,k A A Q,k B L O,k E S K,k K O B,k B E L,k K D J,k B F E,k K D T,k K D Q,k E M O,k B F D,k E I D,k F Q J,k F L J,k F M L,k D T J,k J B I,k K I G,k D R I]),
  ([N F L T,N D E F,P L Q T,P J M O,N F L O,P O Q T,P B D F,P G K L,N M R S,N K Q R,P B D I,P B D G,P K R T,P K Q T],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k D A B,k B L Q,k D D K,k E S M,k A A Q,k D D O,k B L O,k E L I,k B E L,k K D J,k K E A,k F O S,k K D Q,k E B Q,k E M O,k E O L,k I E J,k F Q J,k F Q M,k G A F,k D T J,k J Q S,k K I G,k D O E,k D S O,k E A J,k F J A,k J Q E,k J Q R,k L A L,k D I K,k D S D,k G D G]), ([N D G I,N D E F,P L Q T,P J M O,N F L O,P O Q T,P B D F,P G K L,N M R S,P B D I,N K Q R,P K R T,P K Q T],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k B L Q,k A O J,k D T J,k B Q G,k D D K,k A A Q,k B L O,k J R B,k E L I,k E S K,k B E L,k J R D,k D O E,k F O S,k D T Q,k A R K,k F J A,k G D R,k I T K,k G E D,k K I G,k G G A,k D S O,k E A J,k J Q E,k J Q R,k L A L,k D I K,k D S D,k G D G]),
  ([P B D F,N A B D,P K Q T,N I K O,P J M O,P L Q T,P O Q T,N M R S,P K R T,P E F L,P G M O,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k K O S,k B M L,k L B D,k B L Q,k B Q A,k D D K,k A A M,k A A Q,k A O I,k D E K,k B L O,k E A G,k E R S,k K O B,k D E O,k L B E,k F O R,k B K M,k G E M,k A J R,k L B F,k L B G,k D Q M,k F Q J,k E M O,k K E O,k F S L,k G D R,k L A S]), ([N A B D,P E F L,P J M O,P O Q T,P K Q T,N I K O,P L Q T,P K R T,N M R S,P G M O,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k K O S,k L B I,k B L Q,k D D K,k A A M,k A A Q,k D E E,k D E F,k D E G,k B L O,k E R S,k K O B,k G B G,k I L D,k E M O,k A F Q,k G B B,k F R G,k E I M,k I R E,k K I G,k E K Q]),
  ([P D F G,N I K Q,P A B D,P J M O,N B E K,N M R S,N B D F,N K Q R,P O Q T,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k E B Q,k E K G,k E M O,k B L Q,k D D K,k A Q A,k B J I,k I K O,k B L O,k E S K,k F B M,k G B D,k E I M,k B D K,k K I G,k D J T,k D K O,k I L D,k I O E,k F A O,k J O B]), ([N I K Q,N B D F,N D E K,P O Q T,P K Q T,P A B D,N D E F,P G M O,P J M O,N M R S,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k D R Q,k E M O,k B L Q,k A B A,k D D K,k B L O,k F D S,k E S K,k L B K,k A F S,k D J S,k D K B,k F I Q,k I K I,k I L F,k F A O,k J M G,k J O B,k J T G,k I O B,k D I I]),
  ([N B D F,N F L O,P J M O,P E I K,P K Q T,N D E K,P O Q T,P A B D,N D E F,P G M O,N M R S,N K Q R],[k A A R,k L B L,k A A Q,k J M Q,k G B G,k D J T,k L A Q,k J R B]), ([P I K Q,P A B D,N K Q R,P J M O,N F L O,P K Q T,N D E F,P E I K],[k A A A,k A A D,k A A K,k A A L,k A A R,k J M D,k J M Q,k B Q G,k A A Q,k F A D,k F K F,k G D R,k J R D,k D Q A,k D O E,k G F I,k B D K,k G J S,k D T Q,k J R A,k E O L,k L A R]),
  ([P D G I,P F K Q,P K Q T,P A B D,N D E F,P G I K],[k A A A,k A A B,k A A K,k I K I,k B L Q,k J M G,k B L O,k F A O,k I L F]), ([P E F L,P J M O,P O Q T,N M R S,P K Q T,P G M O,N I K O,P L Q T,P K R T,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k K O S,k B M L,k L B J,k B L Q,k D D K,k A A M,k A A Q,k E T Q,k B L O,k E R J,k E R S,k K O B,k B F E,k G E M,k A R O,k B F D,k B A T,k F A F,k F A J,k D Q M,k L B M,k L B O,k F B B,k E B Q,k E M O,k D T B,k A Q A,k L B Q,k F B M,k D T J,k J R B,k K I G,k D O E,k D K O,k A R G,k I O O,k G E D])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P M S T,P K Q T,N I K O,P O Q T,P L Q T,P K R T,P L M T,P L R T,N K L S],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A R,k K T J,k G M K,k D D K,k D D F,k E T I,k D D L,k D D G,k K T Q,k E R F,k L A T,k K G T,k D B L,k D B M,k E Q O,k E S D,k E S S,k L B R,k L A D,k L A I,k L A O]), ([P O Q T,P O R T,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k B L Q,k D D K,k D E A,k E S A,k E S M,k K G S,k A A Q,k B L O,k D D L,k D B D,k B T O,k K L R,k K M B,k G K Q,k D B B,k D B E,k B T J,k B T M,k B T Q,k G K I,k G K J,k L B S,k B T F,k D D E,k D D I,k B S Q,k D B M,k D D J,k B Q I,k E Q O,k E S D,k E S S,k L B R,k L A D,k L A I,k L A O]),
  ([P K Q R,N O Q T,N I K O,N K L R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k B S D,k L A O,k B L Q,k K L O,k B Q A,k D D K,k A A M,k A A Q,k B L O,k D D L,k G I B,k G L J,k G L Q,k G O D,k K O B,k K O D,k B Q E,k F K E,k F T J,k G J Q,k K B Q,k K D G,k K E K,k K L I,k K O S,k L A F,k B Q D,k B Q K,k D J A,k I B J,k F L E,k F L K,k F M A,k J E O,k K E R,k D R D,k D R F,k D G R,k E D T,k F J M,k J L S,k B B J,k J L I,k G I S,k F A A,k F G O,k E A F,k I B K,k D E L,k D E M,k I M Q,k I R I,k E Q O,k K F R,k K F S,k K G R,k E O O,k D I R,k G O G,k J E E,k E O R]), ([N I K Q,N M R S,P D E F,N E F L,N A B D,P M O R,P O R T,N K Q R],[k A A A,k A A B,k A A D,k A A E,k A A K,k D D A,k E B Q,k E G M,k E K G,k E M O,k B L Q,k I T J,k E T I,k D B S,k B A I,k B J I,k L A F,k B L O,k B B K,k F M L,k B K O,k K M R,k F M I,k I T G,k B B J,k A L J,k B K M,k D G O,k D Q A,k A S D,k D E O,k F G E,k E E J,k I D T,k E F T,k F T O,k J A D,k E R I,k G J B,k K B T,k B D M,k F F L,k E D S]),
  ([P I K M,P D G I,N A B D,N I L M,P M O R,P O R T,N D F M,N E F L,P E G K,N M R S,P M S T],[k A A A,k A A B,k A A G,k A A R,k D D A,k E R R,k K O R,k D D F,k A A Q,k D B S,k D T I,k G K O,k G K M,k B T E,k E Q I,k J A B,k A O F,k B G S,k F T O,k G L L,k G L Q,k E M R,k K I M,k I D Q,k E O M,k D E K,k I L K]), ([N M R S,N A B D,N E F L,N O Q T,P M O R,P O R T,P M S T,P K Q T,P D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k D D A,k K O R,k B L Q,k D D F,k A F E,k E S A,k E S M,k K G S,k A A Q,k D B S,k B L O,k E T G,k D B D,k G K Q,k B O G,k D B B,k G K I,k L D A,k L D B,k F T L,k K B R,k K E J,k F L E,k F L S,k E D S,k E F A,k B D M,k G I M,k F Q G,k G J E,k D T R,k E F L,k I B I,k D Q F,k L D D,k B M S,k E M G,k K G T,k K L M,k K M R,k G L Q,k G J Q,k K L I,k I B J,k J E O,k D R B,k A L T,k J E L,k A L S,k E D G,k D E T,k F R B]),
  ([N F L Q,P K L T,N A B D,N K Q R,N D E O,N E F L,P J O Q],[k A A A,k A A B,k A A K,k A A L,k A A R,k J E O,k B L Q,k G J Q,k A A Q,k A L S,k B L O,k D E T,k F T J,k F R B,k I B J,k E D G,k D R D,k J E L]), ([P K L T,N A B D,N I K O,P L Q T,N K Q R,N O Q T,P D E F],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k K O S,k L A F,k G D B,k G J Q,k K K K,k K L I,k B Q A,k A A M,k A A Q,k D T R,k E M F,k D E O,k F L F,k F T J,k F Q R,k E E D,k I B J,k A Q G,k D R F,k A Q F,k B B J,k F M M,k A M B,k L D F,k G L Q,k E M T,k K I R,k F Q L,k E Q A,k D E K,k I Q F]),
  ([N F I J,N D I K,N A B D,N I K O,P D G I,P F L Q,P L Q T,N B F I,N A F I],[k A A G,k A A O,k A A R,k D F S,k D L R,k A A M,k F E M,k G L Q,k E M T,k K I R,k I D Q,k E Q A,k D E K,k I Q F]), ([P F L Q,P I K Q,P K Q T,N I K O,P B E F,P L Q T,P D G I,N A B D,N D E G,N E F L,N K Q R,P B D F],[k A A A,k A A B,k A A G,k A A O,k A A R,k G B Q,k F Q F,k I T J,k A A M,k A A Q,k D J G,k I L L,k G L Q,k F K F,k F T L,k D E O,k E M T,k F Q S,k G R A,k L D I,k G J S,k E O L,k I L K,k I T I,k D E K,k D G L,k I D Q,k F E M,k A B J,k G O S,k D F L,k D Q O,k F S L]),
  ([N J K Q,N K M Q,N E F L,P A B F,P L M T,P D G K,N A B D,N K Q R],[k A A B,k A A G,k A A K,k A A O,k E I D,k E O L,k A A M,k F M L,k B K O,k I T I,k B K M,k A K S,k D E K,k I D S,k F E K,k E E Q,k J A E,k G O G,k E S I]), ([N G I K,N A B D,P K Q T,P L M T,N E F L,N K Q R,N I K O,P B E F,P L Q T,P B D F,N K M R],[k A A A,k A A K,k A A L,k A A R,k E M O,k B K I,k D T R,k E F L,k E M I,k A A Q,k B K G,k F T L,k I B I,k D Q F,k L D J,k J E G,k J E J,k J S J,k E A T,k D Q O,k K Q R,k L D K,k G J S,k J E L,k I B J,k D R D]),
  ([P J K Q,P G I K,P K Q T,P D E F,P I J Q],[k A A D,k A A K,k A A R,k B M A,k A A Q,k G I M,k K B R,k E D S,k F L E]), ([P I K Q,P G I K,P D E F,P K Q T],[k A A D,k A A K,k A A R,k G I M,k A A Q,k E D S,k K B R,k F L E]),
  ([P A B F,P G K M,N E F L,P F K M,P E I K,P B F L,P L M T,P L Q T],[k A A D,k A A G,k A A O,k A A R,k F E K,k F E M,k A A M,k A A Q,k E E Q,k J A D,k E E S,k G O G,k G M G,k E R F,k J R F,k J S A,k A R B,k B D M,k E D S]), ([N A B D,P K Q T,N E F L,P D E F,P M O R,P O R T,N O Q T,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L D E,k B L Q,k I T J,k A F E,k D E A,k E S A,k E S M,k K G S,k A A Q,k B L O,k A F D,k D B D,k K L R,k K M B,k B E L,k G K Q,k B F E,k D B B,k B F D,k G K I,k A S F,k L D A,k E E L,k L D G,k B G B,k F Q B,k K M R,k K O A,k G L F,k D S S,k L D L,k E G J,k B K B,k I T G,k L D O,k L D M,k B K A,k D Q A,k E B Q,k E G M,k E I D,k F M E,k F M I,k F M L,k E F T,k D G O,k A L J,k D E O,k I D T,k I E J,k L D Q,k G O K,k F T E,k E D S,k A Q T,k A R B,k G O M,k F E R,k F E T,k E G E,k J A G,k J R F,k G O G,k E R F])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P G I K,P A B D,P F G I,N E F L],[k A A A,k A A B,k A A D,k A A K,k B L Q,k B L O,k F K A,k I T G,k G O Q,k D Q A]), ([P K Q T,N E F L,P D E F,P M O R,P O R T,N O Q T,P M S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A R,k L D R,k B L Q,k E S A,k E S M,k A A Q,k E T L,k F A A,k B L O,k D B D,k G K Q,k E D S,k D B B,k L D S,k G K I,k L D A,k E M O,k F K F,k J L Q,k G Q B,k D Q O]),
  ([P D E I,P A B D,P I K Q],[k A A G,k A A K,k A A O,k A A R,k F A F,k G Q B,k A A M,k A A Q,k E G R,k I A J,k F K R]), ([P A B D,N K M S,P O R T,N G I K,N E F L,P I K M,P I K Q,P D E F],[k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L E A,k E T R,k E T S,k F A A,k D E A,k E S M,k A A Q,k D Q R,k K L R,k G K Q,k J L R,k B M L,k D Q O,k E S F,k J A D,k J E S,k J F L,k G L L,k G L R,k K M K,k E R O,k F K G,k J L T,k G R R,k D R R]),
  ([N D E I,P D G I,N A B D,P O R T,N G K O,P I K M,P I K Q,P D E F,N E F L],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A R,k I T J,k D E A,k E Q K,k B M K,k A A Q,k A L K,k D G O,k D Q J,k K L R,k K M B,k G K Q,k A L J,k A D I,k D Q O,k D E O,k J A D,k J E J,k B I I,k F I L,k G L Q,k B I G,k B I R,k E B S,k E M T,k K I R,k F G B,k F G D,k F R A,k E Q A,k J E S,k J F L,k B K Q,k G L R,k K M K,k I L K,k E R O,k D E K,k F T M,k I D Q]), ([P F L M,P L M Q,P M Q T,P D E I,P M O R,P O R T],[k A A K,k A A R,k F T M,k G L L,k B O G,k I D M,k E G Q]),
  ([P L M Q,N K M Q,P M O R,P O R T,N E F L,P D E I,P I K M],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A R,k D E A,k E S M,k A A Q,k G O G,k K M K,k E S I,k L E E,k E E O,k J A E,k J Q B,k G A L,k D R D,k I F L,k I B J]), ([N A B F,N F M Q,N E F L,N K Q R,N D E G,N B F I,P D E I],[k A A A,k A A B,k D F S,k G O S,k J S Q,k D G L,k E O L,k I T I]),
  ([N K M Q,N A B D,N E F L,N K Q R,P D E I,N G K O,P D E F,P E G I,P I K Q,P M O R,P O R T,P I K M],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L E F,k F M J,k D E A,k E Q K,k A A Q,k E E Q,k E I G,k E T F,k K L R,k G K Q,k F K S,k G A O,k G L R,k B I I,k B B D,k I B F,k I J D,k B I G,k B B B,k I B I,k F L S,k D Q F,k L E G,k J E R,k F E K,k E A T,k I D O,k L D K,k D G S,k J E T,k J S Q,k D R D,k G Q G]), ([N G I K,N E F L,N K Q R,P D E F,P M O R,P O R T,P M S T,N K Q T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k E M O,k K O E,k D E A,k E S M,k K G S,k A A Q,k E M G,k K M B,k B D O,k G K Q,k G K O,k G J E,k D T R,k E F L,k L E B,k L E D,k L E I,k F T K,k J S J,k K G T,k I B I,k G L Q,k E O J,k E G R,k I T I,k I D M,k D G L,k F E M,k G O S]),
  ([P K M Q,P I K M,P D E F,P G I K],[k A A D,k A A K,k A A R,k G I K,k A A Q,k E D S,k J R S,k F L B]), ([P D E I,P G I K,P M O R,P O R T,N E F L,P D E F,N K M O,N K Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k B L Q,k D E A,k A A Q,k B L O,k F L F,k F M I,k E G K,k E G M,k L E K,k L E F,k E T F,k G L R,k G M I,k J S O,k J R I,k K R T]),
  ([P D I K,N L M O,N D I J,P D E F,P A D E,P L M T,P L Q T,N K Q R,N E I J,P D E G,P F L M,P G I K],[k A A D,k A A E,k A A K,k A D I,k K R Q,k E Q S,k F I L,k E D S,k K Q O,k E T L,k G O M,k D E O,k F E T,k I E J]), ([P I K M,P M Q T,P D E F,N K Q T,N K Q R,P G I K,P M O R,P O R T,N E F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k G L S,k I T J,k B M I,k D E A,k E S M,k K G S,k L E L,k I T G,k G L T,k K L R,k K M B,k A L K,k D G O,k D Q A,k D Q O,k A L J,k J A D,k B I I,k G L L,k B I G,k L E M,k F G B,k E B Q,k J E S,k G L R,k E T F,k F K G,k K D D,k G R T,k F F L,k E G D,k I T E,k G J F]),
  ([N K M Q,P G I K,N K Q R,P D E F,N E F L,N K Q T,P M O R,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k K O E,k B L Q,k I T J,k B R O,k D D K,k D E A,k E S M,k L E L,k B L O,k E R S,k K L R,k K M B,k K M K,k A L K,k D G O,k I T G,k L E O,k A L J,k D Q A,k E B L,k E R F,k G O G,k D A E,k E E Q,k L E M]), ([P E F G,P D I K,P L Q T,N D I J,P K M Q,P F K M,P D E F,P A D E,N E F L],[k A A A,k A A B,k A A K,k F F J,k G O M,k B L Q,k E T L,k J R F,k B L O,k D E O,k F E T,k I E J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N E F L,P M O R,P D E F,P O R T,P M S T,N O Q T],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k D D Q,k L D T,k B L Q,k I T J,k E S M,k K G S,k A A Q,k D A A,k K O E,k B L O,k K M B,k L E J,k B F E,k B K B,k I T G,k L E L,k L E Q,k B F D,k B K A,k D Q A,k A L K,k D G O,k L E K,k A S F,k F M E,k A L J,k E B L,k E E J,k E F T,k L E R,k E D S,k B D M,k F T E,k L D S,k J S A,k G O K,k D E O,k F E M,k I D T]), ([P E F G,P K M Q,P L Q T,P B G L,P F K M,P D E F,P A D E],[k F F J,k G O M,k J R F,k F E T]),
  ([P K M Q,P G I K,N F L Q,P O R T,N K Q R,N A B D,P I J M,N K M O,P B G L,P D E F,P A D E,N F L T],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A R,k L E K,k B J J,k B L Q,k D D T,k D E A,k E S M,k E T J,k K G S,k A A Q,k B M Q,k E G K,k E R E,k B K O,k B L O,k L B T,k K E A,k K M B,k B M M,k D B S,k D D E,k B K M,k B F E,k F G L,k L E S,k B F D,k A K J,k F F Q,k F I A,k E E J,k E E L,k K D R,k K D S,k L E T,k B G J,k E R I,k E D S,k F G A,k K E G,k B D M,k J R T,k J S A,k E F T,k F G E,k D Q A,k J B B,k E O G,k J I E,k K J L,k K J O,k K K B,k B G K,k J G G,k B G O,k D T T,k F G D,k F Q J,k D E K,k I M M,k E Q A,k K I E,k K L E,k D Q J,k J F K]), ([N I K M,P A D E,P D E F,P B G L,N F L M,N K M R,N F L Q,P O R T,N K Q R,N A B D,P I J M,N K M O,N F L T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A D I,k E K F,k E M I,k E R B,k E R E,k K I D,k B L Q,k D D K,k D D T,k D E A,k E S M,k B E L,k L F A,k B Q Q,k B L O,k D D L,k E R S,k D D E,k L B T,k K E A,k K L R,k B G A,k E R F,k E M A,k F I G,k L E S,k B F T,k F K S,k G O G,k F F Q,k D A E,k J R M,k E E L,k D S F,k I B B,k K G L,k E O T,k I O L,k K O T,k A R D,k E J M,k G O M,k F E R]),
  ([P E F G,P I K M,P L M T,P B G L,P D E F,P A D E],[k A A R,k F F J,k G O M,k A A Q,k F E R,k J O R]), ([P A D E,P D I K,P O R T,N K Q R,P D E F,N K M R,P I J M,N K M O,P E F L],[k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k A D I,k F F R,k F F S,k F F T,k G R D,k E T Q,k I E F,k E S A,k E S M,k A A Q,k L F B,k F F D,k G D D,k K L R,k J S J,k I F O,k L F D,k K M K,k E F D,k E D S,k F I O,k J O T,k B K I,k E M O,k E O G,k J R O,k K D M,k F F B,k A O A,k I F K,k D E R]),
  ([N G I K,N I M Q,P O R T,N A D E,N D F I,P E I L,N F L M,N E F K,N K M Q,N F L T,N K Q R],[k A A A,k A A G,k A A K,k A A L,k A A O,k A A R,k D S J,k D G K,k E M O,k D E A,k E S M,k A A Q,k F L G,k G K Q,k J R O,k B K I,k E F L,k G O G,k E O G,k E O D,k E S I,k K D M,k F M D,k J Q B,k D G L,k D S F,k J A T,k K J B,k E Q A]), ([N K M Q,P F G I,N A D E,N K M O,N E L M,N F L M,P O R T,N D F I,P E I L,N E F K,N F L T,N K Q R,P F I M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k E E L,k B L Q,k D E A,k E S M,k A A Q,k B L O,k K M K,k B E L,k K D L,k B G B,k L F F,k G L F,k J O T,k E M A,k E G K,k E R F,k F M I,k G O G,k D G O,k J F E]),
  ([P K M Q,N A D E,N K M R,N F M O,N K M O,P D E F,P D E K,N F L Q,P F K Q],[k A A A,k A A B,k A A D,k A A K,k A A R,k B G J,k B L Q,k F M O,k K G T,k A A Q,k F L R,k B L O,k E I A,k J S J,k F M L,k E G K,k D G R,k F M I,k J J E,k D G O,k E L S,k J B M]), ([N A D E,P B G L,N F L M,N K M O,N K Q R,P D E F,N E L M,P O R T,P E I L,N F L T,N K M R,N F M O,N F L Q],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k B L Q,k A F E,k E S M,k A A Q,k B L O,k K E A,k G K Q,k B F E,k F O R,k B M M,k B F D,k D S I,k F L J,k A S J,k E E L,k A S I,k D G S,k L F I,k K M K,k L F G,k E D S,k E I O,k F K T,k J B F,k D G O,k F M I,k E G K,k E G M,k J O R,k J R O,k G A D]),
  ([N J M O,P D E F,P O R T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L B T,k B L Q,k E L L,k A F E,k D E A,k E S A,k E S M,k E T B,k A A Q,k B L O,k D B D,k B T O,k K L R,k D D A,k F L F,k G K Q,k B F E,k F O R,k D B B,k B T M,k D B S,k D D E,k B F D,k G K I,k L E S,k F L J,k L D A,k A K J,k A R M,k E T Q,k F L L,k F L O,k F L Q,k I E F,k K O S,k F M S,k K D K,k K E A,k K E E,k K M R,k A S J,k B M M,k E E J,k E F D,k D S I,k K D S,k F Q I,k L F J,k A O E,k G R D,k L F B,k L F E,k J S J,k L F D,k A Q E,k E B Q,k E B R,k K M K,k E D S,k E D D,k J R O,k K E D,k K D L,k J O T,k F F B,k G O G,k J I D,k D T R,k I F D,k E G T,k E O D,k E S I,k I F F,k I F I,k J A K,k D E K,k D Q J,k I M M,k K J B,k E Q A]), ([N E I J,N F L T,P O R T,N D J M,P A D E,P D E F,P J M S,P J M R,N K Q R,N D E I],[k A A G,k A A K,k A A L,k A A O,k A A R,k A J T,k D Q I,k D Q J,k D E A,k E S M,k A A Q,k K I G,k K I Q,k K J K,k K E I,k G K Q,k F K R,k G A M,k G L Q,k K D M,k D Q O,k G T Q,k I A J,k I I E,k J E J,k J I O,k G S I,k E T Q,k D S B,k D E S,k J L L,k I F M,k B F R,k E D M,k K K M]),
  ([N F L T,N D E I,P O R T,P D E F,P A D E,N K Q R,P J M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A R,k A J Q,k B L Q,k B Q G,k D E A,k E S M,k K G S,k A A Q,k D S G,k B L O,k B S M,k K E A,k K M B,k B E L,k G K Q,k B F D,k K D I,k B I S,k F F O,k D Q O,k F F Q,k K M R,k K O A,k B A I,k J B I,k E Q R,k E S F,k F G M,k E I E,k J B E,k J B G,k A L R,k D R J,k A L G,k A L Q,k L F L,k A R F,k B A O,k I T J,k J B F,k J S E,k D T J,k E T Q,k E L S,k D E L,k K K R,k F Q J,k K D J,k E M O]), ([N F L Q,P I J M,N K Q R,P J M O,N E F L,P E I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k J E J,k B A I,k D D K,k K I G,k F M L,k E R S,k D R I,k B I L,k J B K]),
  ([N D E I,P F G I,P O R T,P O S T,P D E F,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k L B T,k L F K,k B L Q,k D E A,k E S A,k E S M,k K G S,k A A Q,k B L O,k D B D,k B D M,k G K Q,k D B B,k G J E,k D Q O,k G K I,k B A I,k L D A,k F G M,k L F M,k F F T,k I T J,k D Q I,k G M T,k L F O,k D B Q,k G L Q,k E Q D,k K I Q,k D R I,k E O S,k J B T,k K E O,k F G E,k I T G,k D Q A]), ([P F L Q,P D E I,P A D E,P L Q T,N D F I,P J M R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A A M,k G L Q,k E G R,k K I Q,k I D M,k D S E,k F E M,k F T I,k G O S])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P F I J,N E I K,P D E F,P O R T,N K Q R,P J M O,N G I K,N F L Q],[k A A A,k A A B,k A A K,k A A L,k A A O,k E G M,k B E M,k J S E,k F T I,k E S M,k E I D,k E O L,k G K Q,k F M L,k J D G,k L A A,k D G Q,k I T I,k J D E,k F F T,k E Q A,k K D J,k K K R]), ([P F G I,P A D E,P D E F,P O R T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k A D I,k L B T,k L F K,k L F Q,k B L Q,k D E A,k E S A,k E S M,k K G S,k A A Q,k B Q F,k B Q G,k A D O,k A F L,k B L O,k D B D,k K M B,k G K Q,k B S M,k A F K,k F G L,k F I G,k D B B,k J D G,k G K I,k L D A,k E G M,k L E A,k L D G,k K M R,k K O A,k E Q R,k E I E,k J D F,k L F R,k J R T,k L F S,k D S E,k D S F,k K I Q,k F K R,k G A M,k I A E,k I I J,k I Q G,k L A A,k D E L,k I B L,k J D E,k I B K,k D F K,k E Q A,k E A E,k K K M,k I T L,k F D M]),
  ([N F G I,P D E F,P O S T,P O R T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k L B T,k L F K,k B L Q,k E D S,k E I M,k D E A,k E S M,k A A Q,k B L O,k F K T,k F L D,k F L E,k G M T,k G K Q,k B F E,k K A Q,k K D B,k D B Q,k B F D,k L D A,k F L J,k J B I,k E I E,k K I G,k K I Q,k J R E,k G M G]), ([P I J M,N F L O,N A D E,N I K O,P J M O,N K Q R,N M R S,N E F O],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k J R B,k J D R,k B L Q,k A A M,k A A Q,k D G O,k B L O,k F M I,k E G M,k J D G,k D G Q,k E I E,k I B J,k K I Q,k I I J,k G A M]),
  ([N F L O,P D E F,P O R T,P G M O,N A D E,P J M O,N K Q R,N M R S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B L Q,k A F E,k D D K,k E S M,k A A Q,k B L O,k E S K,k G K Q,k B F E,k F O R,k B F D,k F L J,k E E L,k B G L,k F L T,k L G B,k D S E,k E F F,k F T I,k I B I,k D G M,k J B E,k J B J,k K E A,k F L Q]), ([P D E F,P O R T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L B T,k L F K,k L G A,k B L Q,k D E A,k E S A,k E S M,k K G S,k A A Q,k E S L,k B Q G,k L F T,k B L O,k D B D,k K M B,k G K Q,k B S M,k A A T,k B F E,k D B B,k A B A,k B F D,k G K I,k F L J,k L D A,k E E L,k L D G,k B G L,k K M R,k K O A,k F L T,k E Q R,k L G D,k A S R,k B I J,k F T R,k I T J,k G L Q,k D G O,k E G R,k I D M]),
  ([N A D E,P J M O,N K Q R,P L Q T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k A D J,k D G J,k D G K,k B L Q,k A A T,k D D K,k A A Q,k G D J,k B L O,k A B A,k E R S,k A R I,k D I A,k F M I,k F O R,k I L D,k D G O,k D E E,k F M T,k F O E,k J E A,k J F R,k E I M,k E M O,k G B B]), ([N F I J,P E K L,N I J M,P O R T,P G M O,N D E F,N K Q R],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k B E S,k D L Q,k D S E,k E E B,k E J T,k B L Q,k E I M,k E S M,k K G S,k A A Q,k B E Q,k B L O,k K M B,k A R K,k F E G,k F I G,k F O R,k I L D,k L G F,k A R I,k D I B,k F O E,k F G L,k J F R,k D Q I,k E M O,k F T E,k G B B,k D F R,k D E E,k J Q G,k F A J,k F A O,k G G L,k J O D,k E K S,k I M S]),
  ([N I K Q,N D E K,P O R T,N I J M,N A F I,P A B D,N D E F,P F K Q,N K Q R,P I J Q],[k A A D,k A A L,k A A O,k E M O,k B J O,k D T J,k E S M,k B J I,k B J M,k L B Q,k L A R,k K J O,k J O D,k E O G,k I M T]), ([P G I K,P A B D,N A F I,P L Q T,P D G I,N G J M,P E G I,P I K Q],[k A A A,k J G F,k B J J,k B D F,k L A R]),
  ([P A B D,P E F L,N I J M,P F I J,N K Q R,P O R T,N D E F,P F K Q,P I J Q,P E K L],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k B E M,k F K D,k G D J,k G J L,k B J O,k D T J,k E F F,k E I M,k F A J,k E S M,k D O I,k B J M,k B D M,k L G I,k K M B,k G J E,k L G J,k B K F,k E O G,k K D M,k A T F,k A T E,k F A O,k L A R,k I L I,k E O L,k D K I,k J S E,k G O T,k F J E]), ([P F L Q,N A B D,N F L O,P G M O,N E F I,P D G I,P B D F,P L Q T,P E F L],[k F Q F,k F S D,k I O Q,k I B G,k D E L]),
  ([P D G J,N D F K,P G M O,N A B D,P O R T,P G J K,N D E F],[k A A B,k A A L,k A A O,k I K J,k F Q M,k E S M,k D E L,k G E E,k I O M]), ([N D E I,N I J M,N D E F,N K Q R,P O R T,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k D Q I,k B J O,k D T J,k D D K,k D E A,k E S A,k E S M,k K G S,k F S I,k G G J,k I T J,k I T R,k B J M,k E R S,k B S M,k B T O,k K M B,k K M R,k G E O,k K O A,k B T M,k E Q R,k E O E,k G G K,k L G G,k B Q Q,k G B E,k G D J,k E M A,k A M F,k D O G,k D O I,k J T J,k L G K,k D E E,k L G L,k J S E,k K A G,k E O L,k G A M,k A J J,k I G Q,k L G M,k D E K,k L A S,k I F R,k K D M,k E O G]),
  ([P D E I,N D E F],[k A A A,k A A B,k A A K,k A A R,k A K A,k B L Q,k A A Q,k B L O,k A R K,k F M I,k A R I]), ([P F J M,P E G L,P D F J,P G M O,P O R T,N E L Q,N D L O],[k A A K,k A A O,k I R E,k E T B,k G G E,k K G F,k I L M,k F M G])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D F I,P G M O,N O Q T,P O R T,N D E F,P G J K,N A B D,P B D G],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A L,k A A O,k A A R,k L G Q,k B L Q,k G B E,k D D T,k E S A,k E S M,k K G S,k A A Q,k A J S,k D Q R,k B L O,k K M B,k B A T,k F O R,k G B F,k I L D,k I T K,k D E G,k D E J,k L A O,k A F Q,k F O E,k L G G,k F R I,k J F R,k L G R,k E M O,k K I G,k F Q J,k E K Q,k D T K,k D B Q,k K I I,k G B K,k E K S,k B G D]), ([N F J M,P I J M,N K Q R,N D E F,N D F J],[k A A G,k A A O,k A A R,k B E O,k D S O,k A A M,k A A Q,k D O G,k K I G,k K I Q,k J F R,k G I G]),
  ([P J M O,P D F G,P B D F,P O R T,P F J M,N F G K,N G L O],[k A A L,k A A O,k J Q D,k J Q E,k E S M,k F O Q,k K G E]), ([N J M O,N I K Q,P E G L,N K Q R,N D E I,P G M O,P O R T,N E L Q],[k A A D,k A A K,k A A O,k E T B,k G G E,k K G F,k K I J,k F M G,k D Q S,k D Q A,k A T R]),
  ([N E L Q,P A D F,P O R T,P F J M,P B D F,N D E F,N K Q R,P G M O,N D G J,P I J M,P E F I],[k A A A,k A A B,k A A D,k A A I,k A A L,k A A O,k A A R,k L G Q,k B L Q,k B Q A,k E S A,k E S M,k A A Q,k B L O,k E A G,k A R K,k J F R,k F J A,k I T K,k B K M,k G E E,k E M O,k K I G,k G G B,k L I B,k E A J,k J Q R,k D I K,k G D G,k D S D,k F I D,k L I A]), ([P E F I,P I J M,P G M O,P O R T,P B D F,N D E F,N K Q R,N D G J,N D F I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k B L Q,k G D J,k D S G,k D E A,k E S A,k E S M,k K G S,k A A Q,k B L O,k A M R,k D I A,k K M B,k A R K,k B F D,k G D K,k I T K,k L G T,k A D J,k A R I,k G E E,k L I D,k F I A,k G I G,k A L F,k K I Q,k D Q A,k A T K,k G F R,k B L D,k B S M,k K L M,k K O A,k E T B,k E D K,k I O F,k I O O,k F J R,k G R O]),
  ([P I J M,P G M O,P O R T,N D E F,P B D F,N K Q R,N D G J,N D F I],[k A A B,k A A D,k A A I,k A A L,k A A O,k L I E,k E S A,k D O E,k D O G,k B D K,k B E O,k B E F,k G J J,k E S F,k E T B,k B M E,k J R B,k G K D,k G E O,k E D M,k I K T,k A Q I]), ([N I J M,N D I J,N K Q R,P O R T,N D E F],[k A A L,k E B J,k L G Q,k B Q G,k L G O]),
  ([P G M O,N D G J,P O R T,N D E F,N A B D,N O Q T],[k A A B,k A A D,k A A I,k A A L,k A A O,k L G Q,k D E K,k A O I,k E A F,k E S A,k A L I,k D E O,k L G S,k D B D,k D R D,k A G A,k D B B,k G G S,k L A O,k L I F,k L I G]), ([N B D F,P M O R,P O R T,N K Q R,P B D G,P B D I,N D E I,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k D D A,k A F T,k A G A,k D E G,k D E I,k B L Q,k F Q Q,k A F E,k D D K,k D E A,k E S M,k K G S,k A A Q,k D B S,k A J S,k B L O,k A L I,k L I G,k E R S,k K L R,k K M B,k A M S,k F T J,k I L D,k I T K,k A K D,k G M S,k A G I,k K M R,k F M S,k F O E,k J A O,k J F R,k E M G,k E R D,k L I B,k F Q J,k D I E,k D T K,k K I I,k E K S,k I Q B,k I Q K,k J D J,k J D M,k F R E,k D A E,k D A J,k G A L,k E R I,k G O G,k G S B,k I F G,k D A R,k E R F,k I M S,k F F G,k I I A,k J K D,k A J K]),
  ([P E L M,N I K Q,N K Q R,N D E F,P L M T,N F M O,P M R T,P B E L,N E L Q],[k F S R,k B D D,k K R M]), ([N E L Q,P E F I,N G M O,P O R T,N K M O,P G K L,N K Q R,P B D F,N D E F,P B D I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k B L Q,k G D J,k D E A,k E Q R,k E S M,k A A Q,k B L O,k D D A,k K L R,k A R K,k G D Q,k J F R,k F J A,k F O R,k D B S,k A R I,k G E E,k B M M,k B O E,k E B Q,k E M O,k D I A,k D S F,k B G G,k D S I,k B O D,k I D F,k A D F,k K I I,k J F S,k D S L,k L I K,k E Q A,k J A O,k J F B,k G O G,k E R F,k J G A,k J Q K,k D I K,k G D G,k D S D,k F I D,k B E G,k E J J,k E J S,k J G J,k A T K,k D Q A,k F G J,k K S O,k J D B,k K K B,k D S K]),
  ([N I K M,P A D F,N B E F,P E L Q,P L Q T,P B D I,P E G I,N K M O],[k A A A,k A A B,k A A D,k E B L,k E M G,k B L Q,k B L O,k F S E,k I D F,k F E E,k D F E,k G O J,k G D G,k D S D]), ([P F G I,P G I K,P E F I,P I K M,P M Q T,P L M T,N K Q R],[k A A E,k A A G,k A A R,k A Q O,k J O T,k B M I,k A A Q,k J A J,k J A Q,k B K B,k I T G,k F J A,k F R Q,k G F J,k G E I,k K R F,k E R O,k J S O,k G F A]),
  ([P G I K,P E G I,P L M T,N K Q R,N D E F,N F M O,N L Q R,P E F I,P I K M,P M Q T],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k L I O,k G D J,k A A M,k E K I,k A A Q,k D S D,k G D T,k K S Q,k D A L,k E R O,k K R M,k G I I,k J I A]), ([P E F I,N K M O,N K Q R,N D E F,P O R T,P B D I,P B D G,N G M O,P G K L,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L I L,k B L Q,k G D J,k D E A,k E S M,k K G S,k A A Q,k B L O,k G I G,k K L R,k K M B,k A R K,k G D Q,k F O R,k F R Q,k I T K,k E B S,k E M T,k F O E,k G E E,k D I A,k A L F,k B G G,k D Q A,k L I M,k G D L,k J A O,k K M K,k L I Q,k D T R,k E M O,k A O O,k I D B,k J I A,k F Q O,k F S Q,k G I I,k E Q L])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N L M Q,P B E F,N D E F,P F I J,N K Q R,P L M T,P I J Q],[k A A A,k A A B,k A A E,k A A G,k A A O,k J R M,k E T F,k A A M,k F R T,k G L R,k I K T,k J S Q,k E D G]), ([P M Q T,P D G I,N D E F,P L M Q,P G J K,P F I J,P I K M],[k A A A,k A A D,k A A G,k A A O,k A A R,k B E M,k B D K,k A A M,k B O G,k G K K,k G O G,k E S I,k J Q A,k K E M,k G E I,k I K Q]),
  ([N G I K,N K M O,N D E F,P O R T,P G J K,N K Q R,P B D G,N E F I],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k A A R,k E M G,k E M O,k D O E,k D O F,k E S M,k K G S,k B L T,k B D K,k G K Q,k K L R,k K M B,k D T R,k I B G,k L I S,k L I T,k K M K,k G I T,k J S J,k E D E,k F S D,k I K T]), ([P I K M,P L M Q,P O R T,P G I K,P F G I,P E G I],[k A A E,k A A L,k A A O,k G I K,k J O T,k B M I,k E S M,k I T G,k K M K,k G E I]),
  ([P B E F,P E K M,P E F L,P A D G,P K M Q,P O R T,N K M O,N D E F,P F G J,P G J R,P F K M],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k F R O,k F R R,k D E A,k E S M,k K G S,k D O B,k D O L,k K M B,k K E A,k F S D,k F D A,k J S A,k K A A,k E A Q,k G A M,k G Q L,k I I G]), ([P L M Q,P F K M,P B D I,P A D F,P E G I,N K M O,P A D G,P O R T,N D E F,P F G J,P G J R,P B D F,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k B L Q,k B D L,k D E A,k E S M,k K G S,k B L O,k L J B,k G O G,k K M B,k I T G,k E B L,k E R F,k F I I,k A K E,k D R L,k L J D,k I B O,k L I M,k J G A]),
  ([N K M O,P B D I,N D E F,N K Q R,P O R T,P B D F,N D G J,P B D G,N G M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k B L Q,k B Q A,k E A F,k D E A,k E S M,k A A Q,k B L O,k E A G,k K L R,k B E L,k B K M,k F O S,k L I R,k D O E,k D O J,k L J A,k B D K,k G L D,k B J T,k F Q J,k A M K,k B D L,k F K B,k D I E,k D T K,k D T L,k D T M,k E A B,k A J M,k G I O,k A D R,k J Q L,k G K G,k D Q A,k E A M,k I T G,k L J E,k E R O,k J F D,k J R K,k L I S,k G I I,k F J D,k J I B,k K R F]), ([N D G J,N A B D,P O R T,N D E F,N O Q T],[k A A B,k A A D,k A A I,k A A L,k A A O,k D E K,k L G Q,k L I I,k A O I,k E S A,k E Q R,k A L I,k D E O,k D B D,k D R D,k D B B,k G G S,k L A O,k L I J,k L J F,k K M R,k K O E,k K O S,k L A I]),
  ([N E F L,P D G I,N D E F],[k A A G,k A A O,k A A R,k D O Q,k I K Q,k A A M,k E M T,k G L Q]), ([N G I K,P I J M,N M R S,P E F I,N I K O,P J M O,N K Q R],[k A A G,k A A O,k A A R,k K E O,k E M O,k A A M,k A A Q,k E O S,k J F R,k K I Q,k G I G]),
  ([P K M O,P E G J,N K Q R,P D G I,N D E F,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k A A R,k L G Q,k L J I,k B L Q,k D D K,k D E A,k E S A,k E S M,k K G S,k A A Q,k L G O,k K O S,k B L O,k E R S,k G E O,k B S M,k K M B,k G K Q,k K M R,k K O A,k E T B,k J R B,k L G F,k D O E,k L J J,k I L F,k F G S,k F I A,k J D T,k J F R,k E O S,k K I G]), ([N I J O,N F I J,P G I K,N A B D],[k A A A,k A A B,k A A D,k A A R,k D S F,k B L Q,k E I O,k A A Q,k B L O,k F O R,k G B B,k D E E]),
  ([P G J O,P G I K,N A B D,N D E F,N K M O,P D G J,P O R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L G Q,k I Q L,k G B T,k B J J,k B L Q,k A O J,k D D K,k D E A,k E S M,k E T J,k K G S,k E I F,k I K J,k I L G,k B L O,k A K M,k A K Q,k E R S,k K L R,k K M B,k B B M,k I K K,k F M S,k F O E,k F M L,k J A Q,k A K S,k J D K,k J D O,k D A E,k G A L,k G O G,k I F G,k E R F,k I O A,k J G A,k J G J,k J K D,k J Q K,k E J J,k G A M,k D O A,k I I A,k G D G,k G Q J,k D I T]), ([P G I K,N A B D,N K Q R,P O R T,N D E F,P D G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L G Q,k B J J,k B L Q,k A O J,k D E A,k E S M,k K G S,k I K J,k I K M,k I L G,k B L O,k A K Q,k B T O,k K L R,k K M B,k B A I,k B T M,k F M S,k F O E,k F M L,k G B S,k J A Q,k J G F,k A K S,k B Q Q,k J G I,k L J K,k E M A,k B Q G,k L J M,k E L L,k E Q A,k K I I,k K K R,k D Q J,k E I O,k L J L,k J F E,k J G O,k G B B,k B D I,k G O G,k K L E,k D E E,k E R F,k K T E,k G E B]),
  ([N M Q R,P M Q T,P E F L,P F I J,N K M Q],[k A A A,k A A E,k E S I,k E T F,k J Q B,k G E I]), ([P M Q R,P B D F,P D G J,P L M T,N K Q R,P F I J,P I J Q],[k A A A,k A A B,k A A G,k A A O,k A A M,k G L R,k G O G,k J S Q,k J R M,k E O L,k F Q E,k I L K])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N K M Q,P F I J,P E F L,N M Q R,P O R T],[k A A L,k A A O,k L J Q,k E S M,k K M K]), ([P F I J,P D G J,N K M O,P I K M,P E F L,P O R T,N K Q R,P I J Q,N A B D],[k A A A,k A A B,k A A E,k A A L,k A A O,k B E M,k G B E,k G D J,k G J L,k B Q G,k D D T,k E S M,k D E F,k L F K,k G K Q,k K L R,k K M B,k A J R,k D G J,k L J R,k D Q O,k L J S,k G J R,k J G R,k E O J,k F I A,k I L G]),
  ([N A B D,P O R T,N D E F,N O Q T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L G Q,k L J G,k B L Q,k D D T,k D E A,k E S M,k A A Q,k A O J,k B L O,k B T O,k K L R,k G K Q,k A K Q,k L J I,k B F E,k B T M,k D Q O,k K O S,k A T K,k B A I,k K O B,k G F R,k F M L,k L J O,k A K S,k B K F,k E M O,k L J K,k E O G,k B L T,k E M G,k K M I,k L J T,k D D E,k D O E,k G G O,k G D S,k G D T,k G E A,k J A O,k E M Q,k F M S,k B T E,k I L D,k G I F,k D S F,k I O J,k K I L,k E Q A]), ([P I K M,P M O R,N F I J,P L M Q,P A B D,P O R T,P E F I],[k A A E,k A A K,k A A L,k A A O,k A A R,k B M I,k E S M,k A A Q,k G D L,k I T F,k J A O,k K M K,k F A L,k G I D,k F J O,k G E I,k I L D,k D T D,k D J T,k G R K]),
  ([P D G J,N M Q R,N K Q R,P A B D,P O R T,N F I J,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k D O E,k L G Q,k B L Q,k A O J,k E T F,k E S M,k K G S,k D Q R,k B L O,k K M B,k B A L,k B A T,k F A I,k F A J,k A K S,k L J K,k B Q G,k D R L,k E T J,k K M I,k E J T,k L K B,k D B S,k E B L,k E M G,k E R F,k F B J,k I L F,k K T B,k A F Q,k F A O,k F B Q,k J O A,k J O D,k I O A,k E Q A,k K I E,k K L E,k D K J,k I S I]), ([P D E L,N M Q T,P O R T,P G I K,N D E F,N F I J,N K M O,P A B D,N K Q R,P I J O,P K M Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k L G Q,k D O E,k B L Q,k F A M,k F A O,k D E A,k E S M,k A A Q,k A L M,k B L O,k G O F,k G L T,k J O D,k A R K,k J F R,k B A T,k B F E,k F J A,k I T K,k L K D,k B M M,k J G A,k K I I,k F A J,k B F D,k F A B,k D S S,k E A L,k D Q A,k F B B,k J Q K,k D J T,k D I K,k I M R,k G D G,k E K M,k E J A,k K K B,k J G G]),
  ([N K M O,N M Q R,N F I J,P O R T,N D E F,N K Q R,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k D O E,k L G Q,k L K D,k B L Q,k E T F,k E T J,k A A Q,k D Q R,k A O I,k B L O,k L K B,k B A T,k F J A,k I T K,k E B L,k E M G,k E R F,k F A B,k F B J,k K T B,k D Q A,k D K J,k F J G,k L K E,k I L D,k I L F,k D J T,k D K B,k G O O,k G O L,k D S D,k G D G]), ([N D F I,N D G J,N D E F,P O R T,N K Q R,P G M O,N F I J],[k D J T,k D S E,k L I F]),
  ([N M Q R,N F I J,P O R T,P A B D,N D E F,N K Q R],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A O,k A A R,k D O E,k L G Q,k L K D,k L K F,k B L Q,k E S M,k A A Q,k D Q R,k L G O,k B L O,k B E K,k B A T,k G D K,k F A J,k K M R,k E Q R,k E T B,k L K G,k A M T,k I L D,k A O D,k F A M,k F A O,k F B M,k J F R,k J O D,k K I G,k I O E,k D K O]), ([N F I J,N K Q R,N D E F,P O R T,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A L,k A A O,k A A R,k D O E,k L K I,k B L Q,k D D K,k D E A,k E S M,k A A Q,k D D G,k B L O,k K O M,k G I I,k G L R,k G O G,k K L R,k D D F,k B F E,k J I A,k B J A,k G D T,k K R M,k K Q A]),
  ([P M Q R,N I K O,P L M T,N K Q R,N D E F,P A B D,P F I J],[k A A A,k A A B,k A A D,k A A G,k A A O,k G D J,k B D K,k D D K,k A A M,k B D L,k K O M,k G I I,k G L R,k G O G,k A Q R,k B J A,k D O S,k J S Q,k B Q R,k E D G,k E O L,k B Q Q,k I K T,k E M A,k J R M,k L I S,k A S M,k F J D,k G O L,k K R F,k D K B,k K S A]), ([N D E L,P M Q T,P L M Q,P F I J,N L M R,N D E F,P A B D,P D J L],[k A A A,k A A B,k A A E,k A A I,k A A L,k A A O,k A A R,k D A K,k D R T,k I L I,k E R A,k E S A,k E S M,k E B S,k F J O,k D A G,k K I T,k G R L,k D K J,k D K L,k J Q Q,k I K S,k G E I]),
  ([P M Q T,N L M R,N M Q R,P O R T,P A B D,N D E F,P F I J],[k A A A,k A A B,k A A E,k A A K,k A A R,k D A O,k B L Q,k G J M,k E I I,k E T F,k E B S,k B R S,k F A J,k A Q B,k D R M,k L K L,k A K K,k F A O,k L J Q,k J M T]), ([N F L M,N L M R,P F I O,P F G I],[k A A I,k A A O,k J T R,k E S A,k E O G,k D A G,k J Q M]),
  ([N L M R,P A B D,N D E F,P O R T,N M Q R,P F I J],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A L,k A A O,k L K M,k B E M,k G D J,k G J M,k B D K,k E R A,k E T F,k E S M,k D O I,k B R S,k B D L,k G K Q,k K L R,k K M K,k B S M,k A Q R,k L K O,k G J R,k E D E,k I K T,k F J B,k J G D,k J O K,k G O L,k G O T,k F A M,k F A T,k D K B,k D K L,k I L F,k I S D,k E M G]), ([P M R T,P D I L,N D E F,P A B D,N I K O,P L M R,P F L M],[k A A A,k A A B,k F K I,k G B J,k G E K,k G R S,k I L L,k I K T,k D K L,k A O T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F L M,P O R T,N D E F,N K Q R,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k L K J,k B L Q,k D E A,k E S A,k E S M,k A A Q,k B L O,k K L R,k G K Q,k B I I,k G K A,k L K K,k B I G,k E S R,k L K Q,k B I D,k G L Q,k E B S,k L K R,k D B S,k K M O,k B J E,k K I S,k B G R,k F K L,k G E O,k G R S,k I K S,k D K K]), ([N M O T,P F I J,N F L O,N D E F,N K Q R,P O R T],[k A A O,k L G Q,k D D A,k E T B,k E T J,k J R B,k L G O]),
  ([N M O R,N D E F,N K Q R,P O R T,P M O Q],[k A A O,k A A R,k L G Q,k E T B,k E T J,k K I B,k L G O]), ([P B D G,P F G K,P K M Q,P E F L,P L Q T,N K M O,P A B D,N E F G,P G K L],[k G O L,k F B I,k F J E,k E A Q,k J S A]),
  ([N F L Q,P K M Q,N K M O,N D E F,P D G I,P O R T,P A B D,P F I J],[k A A A,k A A B,k A A D,k A A K,k A A L,k D O Q,k B E M,k B L Q,k J O Q,k B Q G,k J S J,k B L O,k A S E,k E L L,k E M G,k K T B,k J S G,k I K I,k I L F,k K L E,k F A M,k E L S,k J G A,k J Q L]), ([P O R T,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A L,k A A O,k A A R,k L B T,k L G E,k B L Q,k E S A,k E S M,k K G S,k A A Q,k L K A,k B L O,k D B D,k K L R,k K M B,k B E L,k G K Q,k D B B,k G K I,k L A O,k L K J,k L K S,k B D K,k G D J,k G J Q,k L K K,k D O M,k J Q B,k B D L,k B E D,k G E O,k L J S,k A Q R,k L K T,k D B O,k L L A,k K M R,k E O J,k B K O,k B K M,k L L B,k D K B,k L L D,k F J E,k J M J,k J O L,k G O T,k F A O,k F A T,k D K L,k I L F,k I S D,k E M G]),
  ([P L Q T,P F L Q,P K M Q,P A B D,N E F I,P E F L,N K M O,P F G K,N E F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k F J E,k J M J,k J O L,k B L Q,k G E R,k E S M,k G O L,k G O T,k F A O,k F A T,k B L O,k K I T,k D K B,k D K L,k I L F,k I S D,k E M G]), ([P F L Q,N E F I,P O S T,P K M Q,P A B D,P E F L,N K M O,P F G K,N E F G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A T B,k L L F,k B L Q,k G E R,k E S M,k A A M,k K G S,k A S T,k B L O,k K I T,k G F D,k E Q D,k K M D,k F A M,k K B F,k E M M,k E A S,k I L F,k F B I,k D K B]),
  ([P F I J,P K M Q,N D E F,N K M O,P A B D,P O S T],[k A A A,k A A B,k A A D,k A A K,k A A L,k B E M,k G J R,k B L Q,k G D J,k B D K,k B Q G,k B E L,k E D E,k E O J,k B L O,k E L L,k B E D,k I K T,k B K O,k F K B,k G D I,k B K M,k G O Q,k L L G,k D Q A,k J S A,k J S G,k J S J,k E A Q,k E M G,k K S T,k F B I,k K L F,k D K B,k E L T,k I K I,k I L F,k J Q L,k F A M,k J G A]), ([N I J O,N E L Q,P I J M,N M Q T,P O S T,N D E I],[k A A D,k D Q J,k E L T,k J G O,k K L F]),
  ([P D G I,P K M Q,N D E F,N K M O,P O S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L G Q,k L J I,k B S L,k L L I,k B L Q,k B Q G,k A A M,k K G T,k A A Q,k A K Q,k D Q R,k K O S,k D O E,k B L O,k E J T,k E S G,k K O B,k A R K,k G D L,k G D O,k B A T,k F J A,k E M G,k B M M,k F A J,k K T B,k I L F,k D R Q,k F A M,k F A O,k B B S,k J F R,k J G A,k L L J,k J O F,k F A Q,k K I I,k I O G,k E Q A,k J Q K,k D I K,k G D G,k E J A,k E J B,k J G G,k K K D]), ([P K M Q,N K M O,P A B D,N D E F,P O S T],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A R,k L L I,k L L K,k B L Q,k A A Q,k D O E,k D K B,k D T S,k B L O,k A R K,k G D L,k B K A,k F J A,k I T K,k A R I,k D T Q,k F B I,k G O L,k F A B,k E A Q,k G D G,k D Q A,k D S D,k A T K,k F J G,k J G J,k G O O,k F A M,k D J T,k I L D]),
  ([P E F G,N D F I,P A B D,P G I K,N D E F],[k A A A,k A A B,k A A D,k A A K,k A A R,k B J J,k B L Q,k A A Q,k G D I,k B L O,k B D K,k G D G,k D J T,k D O E,k D S D,k I T K,k G O O,k F A B,k F J G,k D Q A]), ([P E L Q,P G I K,P A B D,N D E F,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B J J,k B L Q,k F A M,k E S M,k A A M,k K G S,k A A Q,k B K O,k B L O,k G I G,k B K M,k I L D,k I L F,k L L M,k D K B,k D T M,k D M T,k D O B,k F B I,k G O L,k L D S,k F J A,k A S S,k D O E,k F J F,k K A E,k K B F,k F J E,k E A S,k K M D]),
  ([P B D G,P E F L,N K M Q,N I K O,N K Q R,N D E F,P A B D,P O S T,N G K O,N E F G,P G K L],[k A A A,k A A B,k A A E,k A A R,k G O L,k F B I,k B L Q,k A A Q,k E A S,k B L O,k K L S,k K M L,k F J A,k D O E,k L J Q,k L K K]), ([N E F G,P G I K,N D E F,N K M Q,P O S T,P E K M,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A J O,k D M T,k D O A,k L G Q,k L L O,k B J J,k B L Q,k A B A,k D D K,k E S M,k A A M,k D Q A,k L D S,k B K O,k G I R,k B L O,k D D L,k E R S,k E S K,k G I L,k A T O,k J G F,k B K M,k L A O,k D Q O,k J G K,k K I F,k F D K,k L L Q,k B Q Q,k D K B,k E M A,k I K I,k I L F,k A S G,k F A L,k A S M,k J A Q,k E R F,k G O G,k D A E,k J F E,k J Q O,k D L E,k E O T,k K G L])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P G I K,N K M Q,P A B D,N D E F,P O S T,P E K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k L G Q,k L L O,k L L R,k B L Q,k A A M,k A A Q,k L L M,k B L O,k A J S,k G B F,k G D G,k I L D,k I T K,k J F R,k L A O,k F A L,k F A B,k B O E,k J A O,k D Q A,k B O D,k E R F,k E J D,k G O G,k J F D]), ([P E F G,P I K Q,P O S T,N K M Q,N G I K,P A B D,P I K M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L E A,k B M I,k D D K,k A A M,k A A Q,k D Q R,k E S K,k D E D,k B D O,k B A T,k D E B,k A Q S,k B D R,k G K S,k A S D,k A Q R,k B T A,k G D J,k G D O,k J A O,k J I A,k E M M,k F A L,k G I I,k B S O,k K M L,k I L D,k E T F,k G I E,k D J T,k F J O,k G E I,k G R K,k D T D]),
  ([P E F I,P L M Q,P O S T,P F G J,P E F L,N K M Q,N G I K,N D F I,P I K M,P I K Q],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k G D J,k E S M,k A A M,k A A Q,k D S F,k G D M,k G D Q,k J A O,k J F R,k E M M,k G I G,k B S O,k K M L,k K I R,k G I E,k G E I,k E Q A,k J Q O]), ([N M Q R,N D F I,N K M Q,P O S T,P E F L,N D E F,P F G J,N G I K,P I K M,P I K Q],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A R,k E S I,k E T F,k E S M,k L M A,k D O E,k J Q B,k L J Q,k B I D,k K M L,k G E R,k E M M,k K I T]),
  ([P M Q R,N K Q R,P O S T,N D E F,P A B D,N G I K],[k A A E,k A A G,k A A L,k A A O,k A A R,k E M O,k D D K,k A A M,k A A Q,k E S K,k G I I,k G L R,k J I A,k J S R,k D O E,k E M M,k L K K,k K L S]), ([N E F I,N M Q R,N D E F,N K M Q,P O S T,N G I K,P F G J,P I K M,P I K Q],[k A A A,k A A E,k A A G,k A A L,k A A O,k A A R,k A K A,k D O E,k E S I,k E T F,k E S M,k A A M,k A J S,k J Q B,k L M B,k B I D,k L J I,k G L Q,k D T R,k K I T]),
  ([N K Q R,N K M Q,P A B D,P O S T,N D E F,N G I K,P I K M],[k A A E,k A A I,k A A K,k A A R,k L G Q,k E M O,k L M D,k B M I,k A A Q,k D Q R,k L L T,k E T F,k D O A,k L M E,k A R L,k J A O,k L M A,k F A L,k I L D]), ([P K Q R,N D E F],[k A A A,k A A B,k A A G,k A A O,k L A O,k B T T,k A A M,k B Q B,k B T S,k G M M]),
  ([P I K M,P K M Q,N E F I,N D E F,P O S T,N G I K],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k A K A,k D G J,k D O E,k D O F,k E S M,k A A M,k K G S,k K G T,k J S J,k G L Q,k K I S,k K I T,k B S M,k E D F,k E O K,k D Q O,k D T R,k E M M,k L L I,k I K T,k J G R,k K M D,k F I A,k F S D,k I L G,k I B G,k D E K]), ([N L Q R,N F L O,N A B D,N E F I,P D G I,P B D F,P L Q T,P E F L,P K M O,P F I O,P I O R],[k A A A,k A A B,k A A O,k K A I,k G M J,k L G L,k K L M,k E Q R]),
  ([N F K O,N B L Q,P D G I,N A B D,P F K Q,N E F I,N D F K,P G M O,N D E F],[k I O M,k D O L,k D E L,k I I D,k I B G]), ([N I K O,N A B D,P D G I,N D E F,P O S T,N E F I,P I M O,P E I K,P K M O,N G I K],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k L G Q,k L J I,k L M G,k D O E,k D O G,k D O I,k D O J,k B K I,k E M L,k E M M,k A A M,k K G S,k A J S,k E M O,k B D K,k G J O,k E O G,k B T I,k K M D,k D E F,k B F I,k B S A,k G E Q,k L M J,k G A M,k G E R,k I G Q,k I I E,k J S E,k J S L,k E O L,k E Q O,k E S S,k L M K,k J R A,k G E F,k K E B,k I K J,k L A S]),
  ([P I K O,P E I K],[k A A G,k A A L,k A A O,k A A R,k D D K,k E S M,k A A M,k E S K,k K I T,k J G S,k G I G]), ([N F L Q,P K O S,P F I J,P O S T,P A B D,P D G I,P I K Q,N D E F,P E I K,P F I M,P I M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k D O Q,k L M G,k B B F,k G G Q,k J S L,k J S E,k F K D,k G B E,k G J L,k G J O,k A B A,k B T L,k D D K,k B B E,k E O L,k G Q D,k A M I,k K M D,k B S A,k F D L,k B T I,k E S T,k F A K,k J R T,k G E Q,k K E O,k J R B,k L B O,k D K E,k L A R,k D L D,k K K S,k B D F,k J O E,k E L T,k I O A,k J G Q,k E O T]),
  ([N I K M,N E F I,P O S T,N D E F,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k A K A,k D O E,k D O G,k L M G,k B K E,k D T Q,k E M G,k K G S,k D Q M,k G J O,k G J Q,k E M O,k L J I,k L M M,k K M S,k E M M,k E O B,k B S A,k K M D,k L M L,k G E Q,k L M O,k F J E,k G E R,k J M J,k G O T,k K J A,k F A O,k E T B,k I L I,k J R B,k D K I]), ([N E F I,N G I K,P O S T,N D E F],[k A A A,k A A D,k A A E,k A A G,k A A L,k A A O,k D O E,k D O F,k D O J,k L M G,k L M Q,k D D K,k A A M,k B D K,k E M O,k L M I,k E S K,k B F I,k B L T,k L M E,k B G L,k G I I,k G L R,k G O G,k B I T,k J S Q,k J S R,k J R M,k E D G,k E O L,k D T R,k E M M,k K S A,k K L S])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N G I K,N D E F,P O S T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L M G,k L M R,k E M F,k E S M,k A A M,k K G S,k A A Q,k E M O,k G D J,k G D Q,k J F R,k J I A,k B K I,k D T R,k E M M,k G I G,k G I I,k B K G,k K M D,k E M T,k E T F,k F O E,k I L D,k D S E,k D S F,k K I Q,k K I R,k E Q A,k B K Q,k I L G,k E A J,k K E O,k E T B,k K L M,k E M G,k G D L,k J A O,k K M L,k L M F,k F S Q,k D E K,k I D B]), ([N L Q R,N A B D,P G J K,N O R T,N J R S,N E L Q,P E F I,P E I O,P E G J],[k A A A,k A A B,k A A O,k A A R,k J J O,k J K A,k J J S,k B L Q,k A A M,k A A Q,k E J I,k B L O,k K K I,k G B D,k D S M,k D E E,k F O R]),
  ([P F G J,P D G J,N A L Q,N E L Q,P E F I,N D L O,N O R T,N D E F,P G J O,N K L T,P D F K,N B L Q,N A B D,N F K M,P G J K],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k L M G,k I R D,k J Q K,k B L Q,k F I R,k G D I,k G D J,k E S O,k D D K,k A A M,k A A Q,k D E E,k B L O,k A B E,k J Q F,k B S M,k B T I,k E D Q,k J F R,k I G Q,k F O R,k F R Q,k K O A,k D D M,k A F A,k K I I,k J T F,k D S E,k I O J,k D F E,k K L L,k D G D,k K I G,k J F T,k D J J,k E O S,k K K F,k G S K,k D S M,k E S S,k J J F,k J G T,k G T K,k I E O]), ([N A B D,N E L Q,N D L O,N I K Q,P G I K,N D E F,P E F I,N O R T,N K L T,P E G K,P E F K,N I K M,N F K O,N E L M,N D E J,N B D G],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k D F B,k L G Q,k L M G,k E L G,k A B G,k D E K,k B J J,k B L Q,k G D J,k D D K,k A A M,k A A Q,k D M L,k B T I,k D G B,k A K S,k B L O,k L J L,k E D Q,k A J D,k F J A,k K I I,k E K S,k E Q A,k K L L,k I M M,k I O L,k J D O,k L M T,k D A E,k F K R,k F R K,k G A M,k G O G,k E R F,k I I L,k I S E,k L O A,k A M J,k D I K,k E J I,k G D G,k J J I,k J K F,k D I T,k E I M,k I G K,k I G O,k K I G,k B L A,k I L R,k I Q S,k E S S,k J G T,k E J J,k I Q K,k G Q J,k I I A]),
  ([N F G I,N I K Q,P O S T,P A B D,N D E F,N I K M,N D L M,P D G I,N G I O,N I Q R],[k A A B,k A A D,k A A G,k A A K,k A A O,k E I S,k L G Q,k L M G,k L J I,k E J B,k E J D,k E I M,k A A M,k A O M,k B J I,k L L O,k K O S,k I R M,k K I G,k A O R,k I R J,k G O G,k F B M,k F A O,k E R F,k D K O,k J M R,k L L K,k I M O,k K M S,k E T B,k B O M,k K I J,k B O O]), ([P K M O,N I M O,P D G I,N D E K,P M O Q,N E L Q,N K L T,P O S T],[k J G T,k K M S,k I L Q,k E O B]),
  ([N K M O,P A B D,P O S T,N D E F],[k A A A,k A A B,k A A I,k A A K,k L G Q,k L L L,k L M S,k B L Q,k D Q R,k L L S,k B L O,k D R L,k B A T,k F A J]), ([P K O S,P E F I,P O S T,N D E F,P D G I],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A O,k A A R,k B T R,k L L E,k L G Q,k L M G,k L M S,k L J I,k B L Q,k G D J,k K L S,k K G S,k A A Q,k B T Q,k A K M,k D Q R,k A O M,k B J I,k I K I,k I K L,k K O S,k B L O,k B S B,k K M D,k I K K,k A O L,k A O R,k G E F,k B A I,k B S J,k B A T,k F J A,k F Q J,k I L F,k K M F,k F M L,k B S A,k A F Q,k F M S,k F O E,k F O G,k F R J,k J A O,k J F R,k J K G,k L O B,k B O D,k F A J,k F A O,k F B J,k F B M,k F B O,k L O F,k J O E,k K M S,k B B R,k I M T,k I L Q,k L O D,k E O B,k G D G,k K I J,k D I L,k E Q R,k E T B,k J Q G,k I O E,k I O D,k D K O,k D K I,k K I G]),
  ([P A B D,P K M O,N O R T,P G I K,N K Q R,P D G I,N F I J,N K O S,P E F K,P E G I,P E K L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k A O M,k A S D,k B L Q,k A B A,k E T O,k F A J,k B Q M,k E K O,k E S O,k E S Q,k B T K,k A A M,k A A Q,k A O L,k K O S,k B L O,k D O E,k D R O,k B G A,k B S M,k B T G,k B T I,k G B O,k L L O,k B Q T,k F B J,k I L F,k F D R,k B F T,k K O A,k B O B,k J F R,k J G B,k J K D,k E K E,k F A O,k B O F,k D T A,k F K R,k J O G,k F B B,k G T G,k D J T,k I S L,k I S M,k F I G,k I S K,k D M E,k E J E,k D K I,k F E O,k G B B,k K I G,k D G T,k E O S,k K B I,k J Q R,k D G E,k E S S,k I E O,k J G T]), ([N E L Q,N A B D,N O R T,N J R S,P B D L,P E F I,P E I O,P G I K,N D E F,N K L T,P E G K,P E F K,N I K M,N E L M,N D E J,N B D G,P E G I],[k A A A,k A A G,k A A I,k A A L,k A A O,k L M G,k D E K,k J G F,k B J J,k E S O,k D D K,k A K S,k B T G,k E R S,k L M T,k J G B,k F R K,k L O B,k A Q K]),
  ([P K M O,P E F I,N O R T,P G I K,N D E F,P D G I,N K O S],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L G Q,k L M G,k G B M,k I K I,k L J I,k B L Q,k G D J,k K G K,k B Q M,k E I B,k E S O,k B T K,k D D K,k A A M,k K G S,k A A Q,k A K M,k A K Q,k D Q R,k K O S,k B L O,k B R M,k F M L,k B S M,k G B O,k B Q T,k E R S,k I K K,k B A T,k F Q J,k I L F,k K O A,k B O B,k L O I,k A F Q,k F M Q,k F M T,k B O A,k D E K,k D Q T,k A K S,k L O J,k F O B,k K L M,k E T B,k J D T,k E O S,k K I Q,k D S E,k E I M,k F O R,k G B B,k D E E]), ([P E L Q,N K M O,P O S T,P E G J,P G I K,P E G I,P D E L,P I J O],[k A A E,k A A G,k A A K,k A A O,k A A R,k G B A,k F O E,k I I Q,k A A M,k K I R,k G A O,k E Q A,k E T F,k F M R,k J A Q,k J D O,k E R D,k K O G]),
  ([P E F I,P D G I,P O S T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L L E,k L G Q,k L J I,k L M S,k L O G,k B L Q,k G D J,k D D K,k E S M,k A A M,k A A Q,k A K M,k A K Q,k K O S,k B J I,k I K I,k B Q M,k B T K,k D J L,k E I B,k L O K,k B L O,k E R S,k E S K,k G B O,k I K K,k B Q L,k B Q T,k F M L,k L O F,k F Q J,k I L F,k B O B,k E K B,k G Q O,k D E K,k B O A,k A K S,k D Q T,k L O L,k J F R,k J G B,k L M T,k F R K,k K O F,k A Q K,k F M S,k J A O,k L O B]), ([N K M O,N J K Q,P O S T,N D E F,N I K Q,P F G I,P F I J,P E F K,N E L Q,P L M T,N I K M,N D F I,N B D G],[k A A D,k L M G,k L O F,k B D I,k B Q R,k D E F,k D E K,k B Q Q,k E M A,k L J R,k E R F,k J G A,k J Q L,k K T E,k E L T,k K K S]),
  ([N I J O,P D G M,N F K O,P B D F,N B L Q,N J K Q,N K Q R,P F I O,N M O S],[k A A D,k A A O,k B J S,k E L T,k E O G,k B R E,k J T K,k B R F,k I G Q,k K K O,k I O M,k E Q R]), ([N A B D,N B L Q,P F I J,N K Q R,N F K O,N F L R,P O S T,N J K Q,P F I O,N M O S,N D F I,N B D G],[k A A D,k A A O,k D E F,k D E K,k D E L,k L O Q,k G K E,k K A S,k B R J,k E Q A,k E M D,k I O L,k J T I,k I G Q])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P M O Q,N D E K,P D G I,P K M O,N E L Q,N K L T,P O S T,P F I M,N F L Q],[k L O E,k J S L]), ([P L Q R,P D G I,N D E F,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k L G Q,k L J I,k L M G,k L M S,k L O M,k B L Q,k D B G,k D D K,k E S M,k A A M,k A K Q,k D Q R,k G E R,k K O S,k A O M,k I K I,k A J S,k D G J,k D O E,k D O G,k D O I,k B L O,k D B F,k D D L,k E R S,k E S K,k F K R,k G A M,k G D F,k G I G,k K O F,k A Q Q,k A O L,k J S E,k B A T,k F Q J,k I L F,k G E T,k A F A,k I S F,k J G B,k F G R,k J A Q,k L O O,k B S M,k K M S,k K O A,k L O R,k F A J,k F A O,k F B J,k G S J,k G T G,k L O S,k J O G,k E S D,k E S S,k I Q R,k J Q S,k E O E,k D K I,k J T J,k I S M,k J M G,k E M D,k K K T]),
  ([P A B D,P F I O,N L Q R,P D G I,P E F K,N K Q R,P D E L,P E K L],[k A A K,k A A L,k A A O,k F A J,k F A M,k E S M,k D R Q,k J K D,k A S K,k I M T,k A S T,k E O G,k K A I]), ([N E L Q,P E G I,P F I O,N L Q R,P F I J,N D E F,P E F L],[k A A A,k A A B,k A A D,k A A O,k J J Q,k G D J,k B I Q,k A Q M,k D O T,k D O D,k A S T,k K A D,k K A E,k K A I,k E M D,k E O G,k B R J,k B J Q,k K F Q]),
  ([P D G I,N D E F,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k L G Q,k L J I,k L M G,k L M S,k L O M,k L O T,k B L Q,k D D K,k E S M,k A A M,k K G S,k A K Q,k I K I,k I K L,k A J S,k D G J,k D O E,k D O G,k D O I,k K I M,k B L O,k E R S,k B A I,k A M F,k L Q B,k B Q Q,k F Q J,k I L F,k F G M,k L L O,k E M A,k A M E,k F G S,k F I A,k G S M,k D E E,k D E K,k B M D,k F I B,k K M D,k F F I,k A K S,k K L B,k J K O,k E L T,k D L S,k K B K,k K B L,k L O L,k A G B,k D Q L,k K L M,k I J L,k E S F,k E T B,k I R B,k J E A,k E O F,k E L Q,k K L A]), ([P K M O,N G K O,P G K L,P E F L,N D E F,P B D G,P I J M,P F I J,N K L T,N L Q R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k B L B,k G D J,k G J L,k B D K,k D D K,k E Q K,k A A M,k K I Q,k K L M,k B D L,k E Q M,k B S M,k E T B,k A Q R,k K O A,k J R B,k E D K,k A S R,k F S A,k I Q A,k A S Q,k D F E,k I D E,k F E B]),
  ([N D I K,P F I J,P E F L,P O S T,P G I K,P E G I,N K M O,N K Q R,N I K O],[k A A G,k A A O,k E B L,k E B Q,k E B O,k A A M,k G F G,k J I B,k K M L,k G I I,k L J Q]), ([P L Q T,N E F G,P E F L,P F L Q,P B E L,P E L Q],[k F S D,k F E E,k D F E]),
  ([P F I J,P E L Q,P O S T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k L M G,k L M S,k L Q D,k B L Q,k G J L,k G J Q,k B D K,k D D K,k E S M,k A A M,k B J I,k L L O,k A O J,k D I E,k D K B,k D T J,k D T M,k D T O,k D T S,k B L O,k B D L,k I K F,k E S K,k G I G,k B E E,k G D I,k A O I,k B K A,k G I L,k A D S,k A J M,k K A E,k D E O,k D Q A,k I T G,k A S S,k G F D,k K B F,k L Q E,k L Q F,k I D F,k A I Q,k L Q G,k A I O,k F T D,k K M D,k E A S,k K B K,k G R G,k F I J,k J K O,k A D E,k A K E,k I B M,k F F I,k D R O,k F B T,k I J R,k G Q L]), ([P D E G,N K O S,N L Q R,P G K L,P E G L],[k A A K,k A A L,k A A O,k F M E,k F M F,k E S M,k E G A,k K F J]),
  ([N L Q T,P E L Q,P O S T,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k L M S,k L Q D,k L Q I,k B L Q,k E S M,k A A M,k K G S,k K J T,k A A Q,k L L O,k A O J,k D I E,k D T J,k D T O,k D O E,k B L O,k G I G,k K K A,k E Q E,k K M D,k E A A,k A O I,k K J S,k A R K,k G D Q,k F J A,k I T K,k K I Q,k E A D,k D E O,k E A O,k A R I,k D M K,k E B O,k L Q J,k A G G,k I D F,k A D M,k D Q A,k A I Q,k A T K,k A I O,k F T D,k J K O,k J K T,k J L B,k K B J,k E K M,k E A S,k E J K,k D I K,k G R G,k G D G,k A D E,k D S D,k F F I,k F O L,k I L B,k I J L,k D E G,k I B A,k F K S,k E T F,k F G Q,k J A M,k J D L,k J J K,k K O G,k K O I,k E Q F,k E K Q,k K L M,k I R A,k E T B]), ([N A B E,P A D F,P G I K,N B E G,N B E F],[k A A A,k A A B,k A A D,k G O J,k D F E,k B L Q,k D S D,k B L O,k G D G]),
  ([P E L Q,N D E F,P O S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L M G,k L M S,k L Q D,k L Q I,k L Q K,k B L Q,k E S M,k A A M,k K G S,k A A Q,k L L O,k A O J,k D T K,k D O E,k F O E,k B L O,k G I G,k A O I,k A R K,k G D Q,k F R Q,k I L D,k I T K,k K I R,k D E O,k D I A,k A L F,k E D M,k D Q A,k A Q I,k F S E,k L Q L,k F E E,k I D F,k I D G,k E B O,k D E S,k G E F,k K L S,k I Q I,k E T B,k K L M,k B G G,k E B L,k G D L,k L I Q,k K M L]), ([P E G I,P K M Q,N A B D,P F J O,N K M O,N F G I,N E L Q,P G I M,N L Q R,P G I K],[k A A A,k A A B,k A A D,k A A O,k A A R,k J G G,k J J R,k A T O,k D I T,k D S D,k A A M,k K G S,k E J E,k J G J,k E Q D,k K K E,k E J J,k F O L,k K S R]),
  ([P K O S,N L Q R,P O S T,N K M O,P A B E,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A R,k L L E,k L G Q,k L M G,k L M S,k L O F,k L Q D,k L Q M,k B L Q,k K L S,k B T L,k E T J,k A A M,k B O K,k K G S,k A A Q,k G M A,k A O J,k D I E,k D T K,k D T M,k D L M,k D S A,k B L O,k K J A,k B O J,k E Q D,k K M D,k D Q O,k A O I,k K I R,k J J T,k F E A,k A K K,k D T T,k F D K,k A L I,k E K S,k K L L,k J J Q,k E A M,k B I Q,k D O T,k A S T,k K A A,k K A E,k K A M,k D O A,k D O E,k D O R,k G D G,k I T K,k J A O,k A S M,k A L E,k K R D,k F I S,k G O G,k K F J,k E R F,k L Q O,k D L B,k D Q A,k F D F,k K S O,k J B R,k J B S,k E K M,k A K D,k J K A,k D E G,k D L I,k F O R,k K K D,k D S I,k J F S]), ([N L Q R,N K M O,P O S T,P A B E,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k L Q D,k L Q M,k L Q Q,k B L Q,k D D K,k E S M,k K G S,k A A Q,k D T O,k B T K,k B L O,k E S K,k J K D,k K I T,k E L A,k E Q D,k D R O,k B O B,k A K F,k B O F,k F B S,k J G B,k E A D,k K B K,k J J R,k D K T,k D Q A,k I T K,k L Q J])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P B E F,P E F L,N D E F,P A B E,N A L Q],[k A A G,k A A O,k F D A,k G T I,k A A M,k D O T,k K E I]), ([P E G I,N A B D,N D E F,P G I K,N K M O,N E L Q,N B L Q,N D G I,P A B E,P L M T,N B E F],[k A A A,k A A B,k A A D,k A A G,k A A O,k L M G,k A T O,k J G F,k B J J,k B L Q,k A O J,k D T K,k A A M,k B O E,k D M L,k E B Q,k B K O,k B L O,k A O I,k K I I,k B O D,k B K M,k D E O,k E A L,k E K S,k E A B,k A G G,k I B O,k I D F,k F E A,k J A Q,k J F D,k G O G,k E R F,k I I A,k J G A,k J G J,k I Q K,k J Q K,k E J J,k D E G,k D K R,k F O L,k G D G,k D S D]),
  ([N K M O,P A B E,P O S T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k L G Q,k L M G,k L M S,k L O F,k L Q D,k L Q M,k L Q R,k B L Q,k D D K,k A A M,k A A Q,k B J I,k A O J,k D T K,k D T S,k B L O,k E S K,k F K R,k G A M,k G L Q,k K O F,k A O I,k B K A,k D O Q,k J S K,k A L I,k L Q S,k B M M,k D Q O,k L Q T,k D Q S,k F D K,k A T J,k D L B,k D Q A,k A T I,k A G M,k F D F,k G T J,k F T G,k E G B,k B D K,k B K J,k D K T,k G M D,k A R Q,k I T K,k J F M,k A I I,k F D I,k K I I,k F E A,k K G J,k E K S,k A S M,k J A O,k K R D,k E R D,k A E T,k G O G,k K G G,k G S F,k K S O,k J D B,k J D D,k E K M,k A K D,k J J D,k D E G,k D L I,k F O R,k K K D,k D S I,k J F O]), ([P I R S,N E G I,P E J M,N K Q R,N I K Q,N G L T,P O S T,N M O S,N M R S],[k A A O,k B O S,k B O T,k B O O,k K F T,k K I J,k J B Q,k E T B]),
  ([N A L Q,P F J M,P K M O,N A B D,N I R S,P E F I,P A D G,P G K Q,P A B E,P B E G],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k I A B,k G T J,k B L Q,k D D K,k A A M,k A A Q,k B L O,k D D L,k E S K,k I T K,k B L F,k B A F,k F D I,k I A D,k K G J,k J I S,k D S M,k F O R,k D E G,k I M G,k I Q T,k K F E,k E S S]), ([N E G I,P A B E,P O S T,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L G Q,k L M G,k L M S,k L Q D,k L Q M,k L R A,k B L Q,k A T J,k D L B,k D Q A,k E F F,k E F M,k D D K,k E S M,k A A M,k A A Q,k B J I,k D I E,k B Q I,k B L O,k A T I,k A J M,k E S K,k B S M,k B K A,k A L K,k G B D,k B S K,k F D F,k D R B,k B D K,k E G B,k F D O,k D O E,k B L E,k G D K,k I T K,k J F R,k F D J,k K M S,k K O A,k F A B,k F D G,k F D I,k K I G,k E G G,k D L K,k E K Q,k L R B,k L R D,k F K R,k K F J,k K F K,k J B T,k E T B]),
  ([N J M O,N B E K,N M O S,P B D I,N K Q R,N I K Q,N E L Q,P K M O],[k A A G,k A A O,k D D K,k E T B,k E S T,k K I J,k J G T,k E B T,k I E M]), ([P G I R,N F K O,N D E F,N A B D,P G J M,P G I K,P F J M,N M O S,P B D I,N E L Q,P K M O,P A B E,P E G I],[k A A A,k A A B,k A A D,k A A G,k A A O,k D O L,k L M G,k A A S,k A T O,k J G F,k J J R,k B J J,k B L Q,k D D K,k A A M,k J J G,k B K O,k B L O,k D D L,k E L D,k F K R,k A S K,k B K M,k J K E,k J G K,k G T K,k G T I,k G T S,k L R F,k I Q Q,k J Q D,k J Q R,k D E G,k D K R,k F O L,k G D G,k D S D]),
  ([P I R S,N I K Q,N K Q R,N D G I,P E G I,P O S T,N M O S,N M R S],[k A A D,k A A O,k B O S,k D T J,k B O T,k B O O,k K I G,k G F K,k K I J,k E D K,k E T B,k I O S]), ([N J M O,P E G I,N E L Q,N M O S,N D E I,P B D G,N B E K,N K Q R,N I K Q,P K M O],[k A A G,k A A O,k D M L,k D D K,k E T B,k A I J,k E S T,k K I J,k J G T,k D L G,k I E L,k A T R,k E B F,k J G L]),
  ([P A B E,N D E F,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k L G Q,k L M G,k L M S,k L Q D,k L Q M,k L R A,k L R E,k B L Q,k D D K,k E S M,k A A M,k A O J,k D K B,k D T J,k D T S,k A T O,k J G F,k B L O,k E S K,k B S M,k A O I,k K I G,k B K A,k G F F,k I T G,k J G K,k E A J,k K M S,k K O A,k E D K,k E K Q,k L R I,k E A D,k J J G,k J J R,k F K R,k G T K,k L Q S,k L R J,k I Q A,k F B I,k I B M,k D E O,k J G B,k L R G]), ([N I K Q,P J M O,N A B E,P I J M,N D E F,N E L Q,N M R S],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k L M G,k B L Q,k D D K,k A A Q,k E B Q,k K I G,k B L O,k E R S,k E K Q,k I K S,k B D E,k J G E,k J D S,k J R B,k D F G,k D O E,k F R Q]),
  ([P I K Q,N D E F,N A B E,N E L Q,P G I K],[k A A A,k A A B,k A A D,k A A R,k J G F,k B J J,k A A Q,k D Q A,k J F R,k A J M,k D O E,k G B D,k B D K]), ([N E G I,N D E F,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L G Q,k L M G,k L L E,k L M S,k L Q M,k L R E,k B L Q,k A T J,k D Q A,k E F F,k E F G,k E F M,k D D K,k E S M,k A A M,k A A Q,k B J I,k L R M,k B L O,k A T I,k A J M,k D D L,k E S K,k D M L,k K I G,k K I I,k B K A,k D F L,k D G O,k G B D,k E K S,k K L L,k F M E,k A I J,k B D K,k E G B,k D O E,k B L F,k F R Q,k I T K,k F G K,k D F G,k F G F,k F G G,k F G I,k G R E,k E G I,k J B O,k J B S,k K G J,k K F T,k K F D,k K F J,k D Q T,k B D D,k G O G,k F F F,k F K R,k J A O,k K F M,k I G J,k I I F,k I A M,k E R F,k F G J,k J I T,k E K L,k I I G,k J D D,k D J D,k J D I,k B L M,k K G I,k E K Q,k L R L,k G S E,k E S S,k K F E]),
  ([P D F J,N B L Q,P A D G,N A B E,P F J O,N D E K,N G K O],[k A A G,k A A O,k I M S,k I O T,k D D K,k G Q L,k E Q J,k I I I]), ([N B E F,N D F I,P G I K,N A B E,N B E G],[k A A A,k A A B,k D F F,k L Q L,k G D J,k D I A])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N D E F,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L G Q,k L M G,k L L E,k L M S,k L Q D,k L Q M,k L R K,k L R O,k B L Q,k D D K,k A A M,k A A Q,k A O J,k D I E,k D T J,k D T K,k A B A,k D F Q,k L R M,k A K R,k A T O,k B L O,k D D L,k E R S,k E S K,k B O E,k K I G,k K I I,k A D M,k F J G,k F S E,k I T G,k B D E,k J G K,k B O D,k E A J,k E K S,k K L L,k A B O,k D F J,k A I A,k E A B,k E A M,k D G F,k J D T,k J J I,k J J S,k E S S,k F K R,k F T T,k G A M,k K O F,k G T R,k L R Q,k D E G,k F O R,k L R R,k A G L,k A G Q,k F R T,k D L O,k D O A,k J O T,k J R K,k J T F,k G O G,k I I D,k E R F,k D O K,k I I L,k J S M,k D R L,k E A Q,k I I G,k G Q L]), ([N J M O,P E G J,N I K Q,N F L T,P O S T,N E L Q,N J K M,N F L Q,N M Q R,P F I J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k L R S,k E S I,k B E M,k B L Q,k G J Q,k J O Q,k B D K,k E L L,k D D K,k A A M,k B E L,k B L O,k F L J,k J S G,k D D L,k E S T,k K O B,k B E D,k E O R,k E E L,k E G M,k J S A,k I T T,k B G J,k F M I,k J S M,k K D R,k F L R,k E Q F,k L L J,k K E F,k J S I,k J B L,k E O T]),
  ([P E G I,N E L Q,P F I J,N I K Q,P O S T,N A B E],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k L L E,k L R S,k B L Q,k G J Q,k J O Q,k B D K,k D D K,k E S M,k A A M,k B L O,k F L J,k E S K,k K O B,k E E L,k E G M,k E M O,k K I F,k B G L,k F M I,k B J I,k F S E,k I T G,k B Q Q,k F L T,k D F J,k D F K,k F L L,k F L M,k F L O,k F L Q,k E M A,k J G I,k J Q A,k K E I,k J R M,k G O G,k L R T,k J D Q,k J R B,k K K O,k B J L,k D J E,k D Q I,k E Q R,k K O Q,k G R J,k F S I,k J B E,k E O E,k D F M,k K A L,k J I M,k F F F,k I G I]), ([N M O S,N E G M,P M O Q,P M O R,P F G M,N I K M],[k A A A,k A A B,k A A G,k A A O,k A A R,k E G G,k E R D,k A A M,k K G S,k J S D,k K L M,k G L Q]),
  ([N M Q R,P B F L,P A B F,P O S T,P M O Q,P M O R,P F G M,P D E G,P F I J,P I J O,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A K,k A B S,k B J J,k G D J,k G J Q,k B D K,k E T F,k B K O,k K R T,k B E E,k F E J,k B K M,k J O T,k J Q Q,k F M E,k E R F,k F F A,k I F E,k L S B,k K M S,k K O G,k E F T,k F E M,k J S A]), ([N E G I,P D I K,P G I K,P F I J,P O S T,P E I K,N A B E],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k D F I,k B J J,k B L Q,k A T J,k B D K,k D Q A,k E F F,k E F G,k E F I,k E F J,k D D K,k A A M,k A F F,k B L O,k A T I,k B D L,k F T G,k B E R,k B E T,k D D L,k E R S,k G K G,k F M I,k F Q J,k D F L,k B D T,k G L D,k E F S,k D G O,k I E B,k E A B,k G O K,k F E L,k J R B,k E S S,k E T B,k L S D,k F K S,k G O G,k I A R,k J R K,k K A A,k F E K,k K O F]),
  ([P F I J,N I K Q,P O S T,N A B E],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k L R S,k B L Q,k G J Q,k A A M,k B L O,k K O B,k D J K,k E B Q,k E G M,k E M O,k K I F,k G Q R,k L S E,k B Q Q,k I T G,k L S A,k E M A,k A K J,k F L O,k F S T,k B M D,k F O E,k K A E,k K L D,k E M D]), ([P F G I,N M Q R,N F L Q,P G K M,N F L M,P G I K],[k B D Q,k J O T,k J S A,k E R F]),
  ([P E F G,P L Q T,P B G L,N L Q R,P D E F,P A D E],[k F F J,k G O M,k E J R,k F E T]), ([N L Q R,N F L Q,P G I K,P B G L,P A D E,N I Q R,P O S T,N A B E,P E J M,P G J O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k E E S,k L R S,k B J J,k B L Q,k E S M,k A A M,k K G S,k F F R,k B L O,k K A L,k E L A,k E Q D,k F F Q,k E E K,k J B D,k J B I,k K M D,k D F J,k E T B,k L S I,k A F F,k F S E,k K L M,k A R D,k E D S,k F Q M,k D Q A,k K O T,k F G E,k G O G,k E F T,k L S G]),
  ([N F G L,N L M Q,P L M T,P D E F,P A D E,P B G L,N G L O],[k E J O,k E E A,k F E R,k G O M]), ([N F L M,N L M Q,N D F K,P D E F,P G J O,P F G L,P A D E],[k A A G,k A A L,k A A O,k K O T,k D D K,k I O L,k E S K,k J R R]),
  ([N L M Q,P L M T,P G I K,P D I K,P A D E,N D I J,P D E F,N D F K,P G J O,P B G L,N G L O],[k A A D,k A A E,k L S K,k E Q T,k F F J,k L S L,k E D S,k F F R,k K R Q,k I T G,k D Q A]), ([P E G I,N F L Q,N D F K,N D L O,N J M R,N J R S,N E F Q,P F O R,P G J O,N E K M,N E F M,P D E F,N A B E,P G I K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A L,k A A O,k B L Q,k D S R,k D D K,k E S M,k A A M,k B L O,k F L J,k D D L,k E D Q,k E S K,k F S E,k I T G,k D F J,k F L Q,k J B D,k J B L,k J D K,k K E I,k K A L,k B J B,k J I G,k F K R,k K E G,k D J J,k A F A,k I A K,k E O S,k G S D,k G S K,k J S M,k E S S]),
  ([P F G I,N F L Q,N K Q R,N I K Q,P B E I,N A L Q,P F K Q,P E J M,P A D E,P D E G,N M Q R,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k E G M,k E K G,k E M O,k B L Q,k D D K,k B D M,k B J I,k L S G,k B L O,k D D L,k E S K,k B K O,k F G L,k F T E,k J S B,k B K M,k G O K,k F G E,k G T L,k E F T,k J B T,k E S S,k E T B,k J S M,k K I J,k I E T,k D Q S]), ([N F L Q,N I K Q,P O S T,N A B E],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L L E,k L R S,k L S F,k B L Q,k A B A,k D D K,k A A M,k A A Q,k A F E,k B L O,k D D L,k E R S,k E S K,k D E D,k B E K,k F L F,k B F E,k F O R,k D D M,k B M T,k F L I,k F O S,k E E B,k E E D,k E E E,k B F D,k D I A,k A R F,k A M Q,k B M A,k G O B,k F L J,k D F L,k D E O,k B Q O,k B Q B,k L D A,k B O E,k D J K,k D M L,k E B Q,k E E L,k E G M,k E I D,k E M O,k K I G,k K I I,k B O D,k G Q M,k A I J,k F Q R,k I E J,k B G L,k F M I,k F M L,k D S O,k E Q A,k K L L,k F L T,k D G O,k D R I,k E F D,k L S J,k D B I,k F K R,k F R K,k G A G,k G A M,k K O F,k G T Q,k G T T,k A Q K,k B L K,k L S M,k A E T,k A J I,k B I D,k G O G,k G S G,k I F K,k E E T,k E R F,k I A A,k I I G,k L S O,k D Q A,k L S Q,k E D S,k F F J,k L E T,k J Q E,k D S S,k E S S,k K M S,k J R G,k D T G])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P E F G,N G Q R,P O S T,P B G L,N L Q R,P A D E],[k A A A,k A A B,k A A L,k A A O,k A A R,k L R S,k E S M,k K G S,k F F K,k L S I,k E L A,k J T B,k K M D,k F F Q,k E E K]), ([N I K Q,N A B E,P O S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k L R S,k L S R,k B L Q,k K G Q,k E S M,k A A M,k A A Q,k F L O,k B L O,k B G F,k G L Q,k I T J,k G L J,k E Q D,k D F L,k E G M,k E M O,k F M I,k I E B,k I E K,k I T G,k D G O,k A J B,k D Q A,k A J A,k G A B,k F G E,k A J E,k G A I,k L S S,k E D S,k B D M,k F T E,k K B F,k G O K,k E G A,k F E M,k K M D]),
  ([N K O S,P B D I,P I K Q,P F G K,N E G K,N I K O],[k A A G,k A A O,k E G A,k E B O,k E R L,k A A M,k I G E,k K B F,k G A B]), ([P G I K,P F G I,P O S T,P A D E,N A B E],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B D Q,k L R S,k L S T,k E S M,k A A M,k K G S,k B M J,k F T F,k J R T,k G I L,k K F B,k F F S,k G L Q,k I T G,k I T J,k E G R,k D Q A,k D F L,k F G E,k G O K,k A F J,k L T A,k K M D,k F E M,k I D M,k I E B,k D Q O]),
  ([N D E I,N E F L,P O S T,P K O S,P B E I,N G I K,N L Q R,P I K Q,N D I J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A O,k A A R,k A L I,k F S I,k E M F,k K L S,k D Q R,k B T L,k A A M,k B M K,k D Q I,k D Q J,k F S M,k K I T,k K I Q,k K I R,k D Q O,k D R I,k K K Q,k I E B,k I J A,k B S A,k G A O,k F T S,k E R O,k J B K,k E T B,k K L M,k E M G,k F S K,k J A D,k K M L,k F T M]), ([P F L Q,P K O S,P O S T,N G I K,P A D E,N A B E],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k L R S,k L S T,k E M F,k K L S,k K G K,k A A M,k B F Q,k K G S,k A A Q,k A D I,k F F S,k K M A,k G L Q,k F F M,k K M D,k G K R,k F I G,k I T J,k D B E,k E B S,k E G R,k F I M,k B K I,k D F L,k G K J,k I L L,k E O G,k B S A,k L T D,k A L L,k F G L,k G R F,k G S A,k I D M,k L F R,k F G R,k F F E,k A E L,k F E M,k A E K,k G O S,k A D D,k F T I,k I J D,k F F I,k D S F,k G A O,k I K B,k K I R,k E I K,k E I F,k I F Q,k D R I,k J B A,k E T B,k K L M,k E G K,k F T K,k I F L,k K M L,k F F B]),
  ([N M O R,N J M R,N D F I,N F I O,N O R T],[k D D B,k E T D,k D B T,k I O K,k E D L]), ([P J M O,N F L Q,N D F I,P M O R,N I L R,N K Q R],[k A A A,k K J F,k K K O,k D S E,k J S E]),
  ([P I K O],[k A A G,k A A L,k A A O,k A A R,k D D K,k E S M,k A A M,k A A Q,k E S K,k K I T,k J S K,k G L Q]), ([N K O S,N A B E,P O S T,N L Q R,N E I J],[k A A D,k A A G,k A A K,k A A O,k A A R,k L T I,k L S T,k D F L,k A A M,k E G L,k E M M,k B M J,k F M K,k I G G,k I E K,k D G O,k G A I,k L T B,k L S S,k E D S]),
  ([N B G L,P B E I,P E I L],[k A A A,k A A B,k A A K,k L T I,k B L Q,k I E I,k B L O,k D Q O,k I E K]), ([N D E I,N A B E,P O S T,N L Q R,N E F L,N E I J],[k A A A,k A A B,k A A D,k A A I,k A A R,k L R S,k E E S,k D F L,k D G O,k L T J,k D Q R,k K G S,k L T E,k L T K,k K M D,k L T B,k L S I,k E D S]),
  ([N F G I,P M Q T,P B G L,P I K M,P I K Q,N D F L,N E F I],[k A A D,k A A E,k A A G,k A A O,k A A R,k K R T,k D S D,k A A M,k A A Q,k A M M,k J R I,k J O R,k G M I,k G A D,k E T F]), ([P G I K,P B F L,P I K M,P I K Q,P B G L,N D F L,P K O S,P O S T],[k A A E,k A A G,k A A K,k A A O,k A A R,k L R S,k K L S,k A A M,k K E T,k A A Q,k L E K,k F L F,k K M L,k L T M,k G I O,k J O T,k J S O,k F T M,k G L R,k E R O]),
  ([N A B E,N K M O,P O S T,P F L Q,N E G J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k L T I,k L R S,k L S T,k A T I,k A A M,k K G S,k A F E,k F L O,k B M J,k D F L,k G L Q,k E G R,k E M T,k L T J,k L T L,k L T K,k K M D,k F M I,k I D M,k F Q F,k E G K,k L T O,k E F L,k L T E,k F M B,k D G L]), ([N G I K,P I K Q,P G J K,P O S T,P A B E,P F L Q,N K M O],[k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k L T I,k L M S,k E M G,k A A T,k A A M,k B M K,k A A Q,k D J G,k D T R,k E M M,k A F E,k F L O,k A D I,k G L Q,k K L S,k K M D,k K M J,k A F D,k E G R,k E M T,k B I S,k F I M,k D D E,k A B L,k F K O,k B I G,k B I R,k I L K,k G K O,k F E M,k F D B,k F D D,k B S O,k I D M,k I D Q,k D Q O,k D E K,k J A D,k J E S,k J F L,k F A A,k G L M,k G L R,k K M L,k E R O,k F K G,k J L T,k G R R,k D R R])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P L Q T,P B G L,P A B G,P D E G,P F L Q,P A B F],[k A A G,k A A K,k A A O,k F E T,k F E M,k A A M,k I D L,k G L Q,k E G F]), ([P B G L,P A B G,P A D E,P O S T,N E G K,P D E G,P F L Q,P A B F],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k A D A,k L T S,k E S M,k A A M,k K G S,k A A Q,k A B T,k G L Q,k K M D,k E G A,k K F J,k A E M,k G T D,k F K Q,k F K M,k L S S,k K B F,k E D S,k B D M]),
  ([P A B D,P G I K,N E F L,P D E F],[k A A D,k A A K,k L D S,k E T L,k E D S]), ([P I K Q,P A B E,P O S T,P F L Q,N K M O,P G J K],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k L T I,k L R K,k L T R,k B K O,k A A T,k A A M,k B M J,k A F E,k F L O,k B K M,k G L Q,k A F D,k I T G,k M A A,k E B S,k E G R,k A B L,k D I O,k D L B,k D Q A,k A B M,k A D K,k F D F,k F I R,k L T T,k A O I,k I E G,k I E I,k D E O,k D Q O,k I E J,k D I J,k E B L,k E B O,k J A D,k J A G,k L E K,k K L S,k K M L,k B I I,k F I T,k B I G,k F D B,k J E S,k G L R,k E R O,k G J F,k K D D,k I T E,k F B R]),
  ([N K M O,P O S T,P F L Q,N E G J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k L R S,k L T Q,k B L Q,k A T I,k B Q A,k E F Q,k A A M,k K G S,k A F E,k F L O,k A A T,k B L O,k E F R,k M A B,k B G F,k A F D,k B K M,k G L J,k A B L,k E B Q,k E G M,k E M O,k B A G,k F D K,k I T G,k M A A,k F G M,k A I F,k D L B,k D Q A,k A L J,k D G B,k F D F,k D E O,k L T T,k I E J]), ([N E G I,N A B D,N L Q R,N E F L,N E I J,P O S T,P J M O,N M R S,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L T I,k B L Q,k D L B,k E F F,k B Q F,k D D K,k B L O,k A F F,k K I Q,k E R S,k F Q M,k D J M,k E D K,k E I E,k A O I,k A E Q,k I Q I,k J B K,k J D G,k D E O,k G R B,k F M I,k I D T,k L T L,k F E L,k A B J]),
  ([P E G I,P J M O,N E G J,N E F L,P G I L],[k A A A,k A A B,k A A K,k L T I,k B L Q,k F M B,k B L O,k D Q B,k I T G,k K E O]), ([P O S T,N E G J,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k L L E,k L R S,k M A D,k A T I,k E F Q,k A A M,k K G S,k F L O,k B M O,k G L Q,k E M T,k K L M,k E T B,k K O Q,k M A F,k E F K,k M A E,k M A A]),
  ([P I K R,N E Q R,P A B D,P F L Q,N E F Q],[k A A G,k A A K,k A A O,k A A R,k L T I,k A A M,k G L Q,k E B S,k E G R,k F A F,k D Q O,k J I L,k F K M,k A E L,k G T B,k G R S,k I S O,k D K L]), ([N E F L,P A B D,P F L Q,P G J M,P D J K],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k L T I,k I K T,k A A M,k K G S,k E T R,k E T S,k E T T,k F A A,k M A A,k G L Q,k B G F,k J M B,k E F L,k K E O,k E G R,k G L J,k M A I,k E T B,k A T Q,k F A F,k E M O,k E M Q,k K L M,k D Q O,k K L T,k E M G,k J E S,k J L M,k J A D,k J F L,k J L G,k G L R,k K M M,k B T E,k E Q L,k G L O,k F K G,k J L T,k G R R,k D R T]),
  ([P K R S,P F L M,P E F L,P I K M,P D I K,P I K Q,P A B D],[k A A E,k A A G,k A A K,k A A O,k A A M,k K L T,k J O I,k J O K,k F A R,k F A T,k I R L,k I S D,k G I I,k K M M,k E T F,k G E I]), ([P L M Q,P F L M,P M R S,P A B D,P D I K,P I K R,P B J K,P D F M,P E L Q,P F L Q],[k A A B,k A A K,k A A O,k B D B,k B I A,k A A M,k F A Q,k F B E,k I S J,k I B S,k J O M,k I R Q,k F A T]),
  ([P F L M,P D I K,P A B D,P M R S,P B J K,P F L Q,N G I K,P E F L,P I K M],[k A A E,k A A G,k A A K,k A A O,k A S O,k A T B,k E T Q,k A A M,k A S T,k L M G,k G F B,k E M O,k M A K,k E M Q,k I S S,k M A L,k E T F,k F K S,k G I I,k I A O,k I R L,k I S O,k F A R,k J O J]), ([P D I K,P M R S,P F L Q,P I K M,P A B D,P B J K,N G I K,P E F L],[k A A E,k A A K,k A A O,k A A R,k L T I,k A T B,k M A M,k B M I,k A A M,k A A Q,k B K I,k A S T,k I M D,k E O G,k F A M,k F B D,k I L D,k I L S,k D K A,k G I F,k J T R]),
  ([P L M R,P B D I,P A B D,P I K M,P F L Q,P E F L,P M R S],[k A A O,k A A R,k A A M,k A A Q,k G I F,k K O I,k J A O,k F J E,k G O T]), ([P L M Q,N E Q R,P I K M,N G I K,P B D I,P A B D,P E F L,P F L M,P A E L,P E L M],[k A A O,k A A R,k F B K,k F J B,k G E I,k A A M,k A A Q,k G O T,k G D L,k J K L,k K M M,k E B R])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P M R S,P I K M,P F L Q,P E F L,P A B D,N G I K,P B J K],[k A A G,k A A I,k A A K,k A A O,k A A R,k L T I,k A T B,k M A O,k G E R,k E T Q,k E S A,k A A M,k A A Q,k A S T,k D K L,k E B S,k L M G,k A M S,k F A M,k M A Q,k F B L,k G R L,k E B Q,k A M T,k D A G,k D R T,k A E I,k A G A,k A E G,k F J T,k F B D,k F J S,k D T D,k M A R,k E R O,k B D G,k F K S,k J I A,k I B D,k G O T]), ([P F L M,P I K R,N F Q R,P A B D,P B G I,P G I L,P D I L,P L M Q,P E L Q,P E F L,P L M R],[k A A G,k A A K,k A A O,k L T I,k J K Q,k A A M,k F A S,k F J T,k I R Q,k A E I,k I B R,k G R L,k G S R,k D K L,k I S T]),
  ([N G I K,P A B D,P F L Q,P G J K,P D J K,P B J K,P G J M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k L T I,k M A J,k A A M,k K G S,k A A Q,k B K I,k D M B,k D T R,k E I R,k K E O,k A T B,k G E R,k D E D,k B K G,k E T B,k A S T,k G F D,k E B S,k E M T,k D E B,k K L M,k F A M,k F B G,k G E S,k E M G,k I L A,k D K G,k K B G,k K J I,k M A S,k B T E,k D D F,k E Q I,k E S J,k E T I,k E M Q,k E T G,k M A T,k I M B,k J Q A,k F B D,k D J R]), ([P A B D,N E G J,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k M A G,k B L Q,k A T I,k A B A,k B Q A,k E F Q,k E S M,k A A M,k K G S,k A A Q,k D D T,k B L O,k E F R,k G L Q,k B K M,k E G R,k B A K,k F A F,k F A I,k D Q I,k D Q J,k D Q O,k A K S,k K I Q,k K I R,k E A J,k D M R,k E D M,k K L K,k A J G,k A Q I,k M A J,k M B A,k A T B,k E T Q,k F B T,k A S T,k G F D,k F A M,k I L D,k I L F,k L L M,k D K B,k A G R,k D K Q,k D K S,k F B I,k G O L,k A G O,k D L B,k K B D,k K B F,k A E F,k F J A,k F J E,k I B D,k A F R,k A T K,k F J T,k D K T,k K M E,k F K S,k F B D,k L Q E,k E B R,k E T F,k E A Q,k F J B,k J L A,k D T E,k I M D,k K O I,k E R I]),
  ([P M R S,P L M R,N E G J,P F L Q,P E F L,N I K M,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k M B B,k A T B,k G E J,k K O S,k B L Q,k A T I,k G E R,k F L O,k D B Q,k A A M,k K G S,k A A Q,k A S T,k B L O,k L G Q,k D B R,k K O A,k K O I,k A L K,k K L M,k E B M,k F O E,k F S D,k A L J,k I L D,k D E O,k D E F,k I D F,k F Q F,k F E E,k D I D,k D F F,k L I M,k I T K,k D Q A,k A L F]), ([N D I K,P D J M,N L Q R,N I K M],[k A A A,k A A B,k A A O,k A A R,k L T I,k E B L,k K G S,k I Q I,k K L M,k E T B]),
  ([N D E L,P D F L,P F L Q,P B E L,N F I J,P J M O,P D J M],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k I O F,k B L Q,k E S A,k A A M,k A A Q,k B L O,k I J T,k I L D,k F F I,k D I A,k G S O]), ([P J M O,P F J M,N A B D,N D E J,P F L Q,P B E L,P D J M,N E Q R,P G I K,N D E F,N F L O,P G J M,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k B I M,k D O O,k I O R,k J R A,k J R B,k B L Q,k K G K,k E L J,k E S M,k A A Q,k G E R,k D O A,k D O E,k M B F,k B L O,k K E Q,k F M T,k G D G,k I T K,k J D S,k D S D,k J L D,k A K D,k J Q E,k D E G,k F O L,k F O O,k J Q D,k K F J]),
  ([P E F I,P B D F,N L Q R,P K M R,N E Q R,N K M O,P G I K,N D E F,P G J O],[k A A A,k A A B,k A A D,k A A R,k L T I,k L G Q,k B L Q,k G D J,k K G S,k A A Q,k D Q O,k B L O,k E Q D,k A R K,k F J A,k F O R,k I T K,k J K M,k D I A,k J Q K,k A D F,k D I K,k G D G,k D S D,k F I D,k E J J,k J L A,k K F I,k A T K,k F G G,k D Q A]), ([P D E L,P K M R,P A D G,P F L Q,P E F L,N K M O,P B D I,P D I K,P I J O,P I J S,P G I K,N A B D,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k A K I,k A T B,k A G I,k F F S,k B J J,k G E R,k A A M,k A A Q,k A S T,k L M G,k F I R,k K I R,k B E L,k A M E,k G S M,k B S R,k E A L,k E K S,k F I B,k F F I,k I J G,k I J K,k I Q K,k D E G,k I J J,k M B I,k D O E,k B D K,k J Q L,k B E D,k F Q A,k J K I,k K A R,k A K E,k I B O,k E A Q,k D R L,k F B T,k I J Q,k G Q L]),
  ([N M R S,P G I K,N E G J,P F L Q,P E F L,N I K M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k M B B,k A T B,k E R I,k B L Q,k A T I,k G E R,k F L O,k E S A,k A A M,k K G S,k A A Q,k A S T,k B L O,k L G Q,k B E L,k A L K,k D G O,k D Q I,k D Q J,k D Q L,k A K S,k A L J,k K I Q,k K I R,k D E K,k D E O,k E A J,k E D K,k E K Q,k E A L,k F Q J,k M B E,k D I E,k I D F,k A I Q,k F T D,k J K R,k M B G,k E T B,k K L M,k M B J,k I L D,k I L E,k A G A,k M B I,k D O E,k B D K,k J Q L,k A M K,k J K M,k A J M,k I B O,k D Q A,k F B T,k F S E,k D F J]), ([N D E L,P G I K,N E G J,P B E L,P L M Q,P E G L,N L M R],[k A A D,k A A E,k A L F,k D R T,k E R A,k D Q A,k F D T,k F S E,k D F J]),
  ([P G I K,N I K M,N F L M,N E G J,P F L Q,P E F L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A O,k A A R,k B I E,k M B B,k A T B,k K O S,k M B K,k B L Q,k A T I,k F L O,k E S A,k A A M,k A A Q,k A S T,k M B D,k B L O,k L G Q,k K O A,k D A G,k A L K,k D G O,k D Q J,k E B M,k A L J,k J Q Q,k K I E,k D E O,k D O E,k E K S,k I D F,k I T K,k M B L,k F G Q,k F I A,k J D M,k J J J,k K K A,k A K D,k D S M,k D E G,k F O R]), ([N I K M,N F L M,N E G J,P F L Q,P E F L],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k L T I,k M B M,k G E R,k K G S,k E F K,k E M G,k E M T,k K L M,k F M B,k E T B,k D Q B,k K E O]),
  ([P D E L,N K M R,P I J R,N F L M,N D E F,P I K M,P E L Q,P L M Q],[k A A A,k A A K,k A A O,k A A R,k F M R,k F O E,k A A M,k A A Q,k J A O,k D O E,k J Q B,k J T O,k E S J,k K O I]), ([P F I J,N F L M,P F L Q,P E F L,P B D G,P I K M,P G J K,P I J R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k L T I,k J T O,k J Q B,k G D J,k B D K,k G E R,k A A M,k B D L,k K I S,k J O T,k E S J,k D T R,k K O I,k I B G,k F S D])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N F L M,P E F L,P F L Q,N E G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A T B,k B G T,k B I E,k M B B,k M B O,k A T I,k G E R,k F L O,k E F Q,k A A M,k K G S,k A A Q,k A S T,k B M I,k K I S,k L G Q,k G L R,k A L K,k D Q J,k D Q K,k A K S,k A L J,k K I R,k M B Q,k D E K,k D E O,k E D M,k I L D,k M B R,k A Q I,k D I A,k D O E,k G D L,k I T K,k J A O,k E S I,k I M E,k F I M,k G S O,k G T A,k K M E,k F F I,k F J T,k J K L,k E B R,k E M Q,k I D F,k I J S,k M B L]), ([P L M R,P B D F,P B D I,P B D G,P F L M,N K L S,P E L Q,P A J K,P E F L,N F Q R,N L Q R],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k L T I,k B I F,k F Q D,k J K Q,k D A L,k B L Q,k A A M,k E M T,k G Q T,k J F Q,k B L O,k F J T,k F T D,k G E T,k G G G,k A I Q,k B S I,k J T D,k I D B,k I D F,k G S T,k D T R,k E B R,k D S D,k K B D]),
  ([P E F I,N M Q R,N F M R,P G I K,P B D F,N D I K,P M R S,N M Q T,P I K M],[k A A D,k A A E,k A A O,k A A R,k L T I,k B M I,k A A M,k A A Q,k D I J,k F O R,k G D L,k J A L,k A D T,k K M M,k G G F,k E B R,k J S S,k K B B,k K F L,k D S D,k F I F]), ([P L M Q,N D I K,P G I K,P I K M,N F Q R,N D E F,P B D F,P M R S,P E F L,P F L M],[k A A D,k A A O,k A S O,k F J B,k G E G,k G E I,k A A M,k G F B,k M D A,k D I M,k B D K,k B D L,k G I K,k K B B,k K M M,k E B R]),
  ([N D I K,P G I K,N F Q R,N D E F,P B D F,P M R S,P E F L,P F L M,N L Q R,P D J M,N K Q R],[k A A E,k A A G,k A A O,k A A R,k A S O,k M B E,k E B Q,k A A M,k A A Q,k M D B,k G F B,k E T F,k B J G,k G I I,k G M I,k J S O,k J I A,k J R I,k K R T]), ([P F I J,P B E L,P E L Q,N E G J,P G I K,N D E L,N L M R,N D E F,P E F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k J O O,k E R A,k A A M,k A R A,k A L F,k M B L,k D Q A,k E T F,k F S E,k F K S,k D F J,k I A Q]),
  ([P G I K,N D E L,N E G J,P E L Q,N L M R,N D E F,P E F L,P B D I,N F Q R,P B D F,P F L M,N L Q R,N K Q R],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A L,k A A O,k A A R,k L G Q,k A T I,k E R A,k E T I,k B Q A,k E S A,k A A M,k A A Q,k D Q J,k D A G,k K I R,k B R A,k E D M,k A Q J,k M D D,k I D F,k M D E,k D O E,k I T K,k A L F,k M B L,k D Q A,k E T F,k F S E,k F K S,k D F J,k I A Q]), ([P M Q R,P I K Q,N E I J,P E I K,P B E L,P E L Q],[k A A G,k A A O,k A A M,k F K S,k G A O,k I A Q,k I J A,k D F L]),
  ([N D E L,P E F L,P F L M,P E L Q,N K Q R,N E G J,N D E F,N F Q R,N L Q R,N K L S,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k A A R,k L T I,k A S O,k L G Q,k B L Q,k I L I,k A T I,k E F Q,k A A M,k B O K,k E M T,k A A Q,k A S M,k D Q O,k B L O,k D E O,k D Q J,k I L G,k K J E,k I L D,k K I R,k D E K,k A G A,k D J O,k A E R,k M B T,k B R S,k E T I,k M D F,k D T R,k E M I,k E M O,k F Q K,k I D B,k A I L,k M D G,k F T B,k E R O,k F D T,k F R S,k F S Q,k D F L,k D F F,k F S K,k J K K,k K M M,k E M Q]), ([P E F L,N E G J,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k A T B,k M B B,k M B S,k A T I,k G E R,k F L O,k A A M,k K G S,k A S T,k A S O,k E S B,k L G Q,k L M G,k G F D,k A S M,k D E B,k D G O,k G E S,k B S G,k M D I,k F G Q,k I B A,k E T F,k F K S]),
  ([N G I K,P B D G,P G I L,N E I J,P M Q R,P E L Q,N K Q R],[k A A G,k A A K,k A A O,k A A R,k L T I,k E M O,k A A M,k B B G,k D T R,k G A O,k I D B,k I I O,k M D G,k D Q O]), ([P I K Q,P G I K,N G M Q,N F M Q,N E F I],[k A A R,k J S O,k A A Q,k K R T,k J R I]),
  ([P E L Q,P M Q R,N E F L,N E I J,P F L Q,N A B D,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B L Q,k A A M,k B B G,k K G S,k A A Q,k B L O,k F K S,k G A O,k G I G,k G L R,k G M I,k B B Q,k I T F,k I I O,k I I Q,k E M T,k G I B,k D G O,k D Q J,k I L G,k I L I,k K I R,k D E K,k D E O,k E D M,k M D K,k A Q I,k I T G,k M D L,k I K T,k D Q A,k E B Q,k A L D,k I D T,k I E J,k E B E,k I A R,k I A S,k G O K,k G O M,k F T E,k E D S]), ([P G I K,N A M Q,P F L Q,P D E F,N B M Q,P B D F,N E I J,P B D I,N G M Q,N F M Q,N E F L],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k L A F,k I I R,k B I A,k I I M,k A A M,k B F Q,k E Q T,k G L Q,k K O B,k A R S,k I T G,k M D L,k D Q A,k E B Q,k E G M,k I D T,k I E J,k F M I,k I A R,k D G O,k G O K,k F T E,k D S D,k E D S,k A M L,k G O M,k E B E,k I A S]),
  ([P M Q R,N E I J,N E F L,P F L Q,N A B D,P G J K],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k L T I,k M D M,k A A M,k K G S,k A A Q,k F K S,k G A O,k G L Q,k G L R,k G M I,k B G F,k D I S,k D L M,k D S A,k E M T,k G L J,k A E E,k A I E,k A K K,k A F B,k I I R,k I L K,k I L L,k D E K,k D E O,k M D O,k D T R,k E F L,k E M O,k I D Q,k F M B,k I J D,k I A R,k A B J,k L E G,k D F L,k D Q O,k I J A]), ([P F L M,N E I K,N B Q R,P I K M,P A D E,P L M Q,P B F L],[k A A O,k A A R,k L T I,k F E J,k F T M,k A A M,k A A Q,k D Q O,k G O S,k F T K,k I K A,k K M M,k E G O])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N E I K,P B F L,P F L Q,P A D E,P I K M,P M O R,N E F L,P E J K,P L M Q],[k A A G,k A A O,k A A R,k L T I,k A J B,k F T T,k D D K,k A A M,k A A Q,k B M L,k D Q O,k A J A,k E G R,k K I S,k E S E,k G R F,k A D E,k F F I,k M D R,k E E O,k E E R,k J A E,k F F A,k E S J,k I F L,k K O I,k G O S,k F E M]), ([N G I K,N E G J,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k M B B,k M D J,k A T I,k E F Q,k A A M,k K G S,k D J G,k D T R,k E F L,k M D Q,k G L Q,k L J I,k E T F,k E M T,k F M B,k G R A,k M A F,k A K T,k D G L,k E T B,k A K S,k D R D,k K L M,k D E K,k E M G,k I D Q,k A J B,k M D S,k G A B,k J A D,k F E J,k F T M,k A B J,k D F L,k F S K,k K M M,k E M Q,k I J M,k J I L,k F F I,k G S L]),
  ([P F L M,P B F L,P D E F,P A D E,N E F I,P E I L,P G I K,N E I J,P D E G,P B E F,P L M Q],[k A A B,k A A D,k B A M,k F E J,k B L O,k A B L,k G O K,k D F L,k F T E,k L T K,k E D S,k K R T,k G O M,k B E I,k F E Q]), ([N A B F,N J K M,N L Q R,N E F L,P E J M,P L M R,P A D E,P B L Q,P G I K,N E I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k E E S,k B B L,k D A M,k B J J,k B L Q,k D D K,k A A M,k E B S,k E G R,k K G S,k A A Q,k B B K,k F G M,k E S I,k I T I,k B L O,k E R S,k A R L,k E I J,k A S B,k A L J,k M B B,k I T G,k A S D,k A K D,k D E O,k D Q A,k D E G,k I B T,k G O K,k A B L,k F T E,k F T G,k D F L,k E D S,k B D K,k L T K,k A Q T,k D F S,k D O E,k A J E,k A I R,k F T K,k G O M,k L S I,k A D B,k F E S,k K M E,k K O I,k F F I,k J D A,k E E M,k E R I,k E T B,k I J I,k I K D,k K L M,k D S S]),
  ([P B F L,P A D E,P E J M,P F L Q,N E F L,P G I K,N E I J,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k A J B,k A I B,k B I A,k B L Q,k F T T,k D D K,k A A M,k K G S,k A A Q,k A J A,k A I E,k B L O,k E G R,k E R S,k G A B,k G L R,k E I J,k E Q D,k F R Q,k I T G,k A S D,k D Q A,k E F G,k F G E,k K I R,k E D M,k E I F,k A Q I,k B B M,k I K T,k M E A,k E E R,k J A E,k E S I,k M E B,k L E K,k F E L,k F E M,k G T F,k J B K,k K O I,k F K Q,k E T B,k E R I,k K L M,k E E J,k E F T,k J T A,k K B E,k F F K,k B D M,k E D S]), ([P E F G,P I K R,P E I K,P D E F],[k A A G,k A A K,k A A O,k A A R,k F L B,k F L E,k A A M,k A A Q,k K D F,k J S T,k J I L,k G A I,k I G F]),
  ([P I K R,P A D E,P D E G,P E I K,P G I K,P I K Q,P D E F],[k A A D,k A A G,k A A O,k M E E,k A A M,k E D S,k J E B,k K B D,k G J K,k F K M,k J J A,k G T E]), ([P E I K,P L M Q,P G I K,N E F L,N E I J,P B D I,P E J M,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k B J J,k B L Q,k A A M,k K G S,k I T I,k B L O,k G L Q,k B G F,k M B B,k F M I,k I T G,k E B S,k G L J,k D G O,k D Q J,k D Q A,k I B T,k M E D,k K I R,k I D L,k I D T,k I E B,k E D M,k E B Q,k D F L,k A Q I,k I E A,k I K T,k D E S,k M E F,k M B E,k E B R,k J A D,k J A G,k L E K,k K M M,k G J F,k K D D,k I T E,k F B R]),
  ([N E G J,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k M B B,k M D J,k M D T,k B L Q,k A T I,k E F Q,k A A M,k K G S,k A A Q,k B L O,k M D Q,k G L Q,k I T G,k E T F,k E G R,k D L B,k E F F,k E F G,k A F F,k K I Q,k K I R,k F Q M,k E D M,k E I F,k A O I,k A Q I,k B B M,k D E O,k I K T,k F M L,k D R I,k M E G,k D L F,k D Q O,k J D G,k L T K,k I D M,k E T B,k A J B,k K L M,k A J A,k G A B,k E G K,k A J E,k L E K,k G A I,k E S I,k J A E,k F T M,k K M M,k E G O,k J S T,k K B D,k F L B,k E D S]), ([P D E F,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L T I,k M E I,k B L Q,k A F E,k F L O,k D D K,k A A M,k K G S,k A A Q,k A T J,k B L O,k I T I,k I T J,k E R S,k D E D,k G L Q,k B G F,k F O R,k I T G,k B K R,k B I K,k D E B,k E G R,k E M T,k K I M,k G L J,k D J G,k E Q A,k F L T,k F M B,k E O M,k E M O,k E O L,k K I R,k E F D,k K L T,k K M E,k G K S,k B A R,k D Q J,k D S F,k F K O,k B S F,k B A Q,k I D M,k F K D,k F T I,k K G M,k B S I,k F E M,k G A A,k A B R,k G O S,k B I O,k D G G,k D G M,k D G R,k J B J,k F M L,k E Q R,k K L M,k E I A,k G A J,k J Q B,k K M M,k F T M]),
  ([N E F L,N D E F,P G J L,P E G J],[k A A B,k A A L,k I K R,k I T I,k E A F]), ([N G I K,N K R S,N D G J,N E Q R,P F L Q,P G J K,P D J K,P B J K,P G J M,N B E F],[k A A R,k L T I,k E M Q,k M B A,k A A Q,k D T R,k D E K,k J K L,k I B G]),
  ([N K R S,N A B F,P I J O,N D I J,P B E Q,P L M Q,P E L M,N D E L,N B E F,P F L Q,P G J M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k B D D,k A B K,k M E I,k M E J,k B L Q,k A A M,k A A Q,k A T J,k B L O,k F T D,k G I G,k I L D,k K I M,k D M Q,k E D I,k E O M,k F S F,k I L G,k M E L,k I L F,k J K S,k L R R,k D K B,k E B R,k F D T,k I D F,k D E O,k G O L,k L L M]), ([P G I K,N D F I,P F L Q,P L Q T,N K M O,P K M Q,N G K O,P I J O,N D I J,N A B F,P L M Q,P E L M,P D J M,N B E F],[k A A A,k A A B,k A A D,k A A K,k M E I,k M E J,k A B K,k B J J,k B L Q,k F M R,k A T J,k F S F,k B L O,k G F G,k L R R,k I L F,k E B L,k F D T,k D K B,k I D F,k D E O,k G O L,k L L M]),
  ([P F L M,P L M Q,P I J O,N D I J,P F L Q,N J M R,P A D E,P B F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k L T I,k M E I,k M E J,k F E J,k F T M,k I G D,k B L Q,k F T T,k B M B,k E S A,k E S M,k A A M,k K G S,k A A Q,k A T J,k L G Q,k B L O,k E G R,k E M T,k K I R,k F T D,k B S E,k D Q O,k A T Q,k B J K,k D M R,k E D M,k E Q A,k A T K,k J L D,k M E K,k A J G,k A Q I,k B K R,k J L B,k A S O,k F R S,k J K Q,k A S M,k B R S,k D A G,k F G Q,k B S M,k B L G,k B R A,k I L D,k I L G,k B K T,k A Q J,k M E M,k K M E,k K M M,k M E O,k D T R,k E M G,k M B A,k G D L,k D E K,k I B G]), ([P L Q T,P A B E,P D G I,P G I L,P G J K,P E L Q,N A B D],[k A A B,k A A K,k F E E,k F O E,k I D B,k I L G,k D E K])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P A B E,N G I K,N A B D,P E G J,P G J K,N D E F,P I J R,N F L M,P E L Q,N L Q R,P L M Q,N J M R],[k A A B,k A A G,k A A O,k A A R,k L T I,k D O M,k G F L,k A A M,k E M T,k A A Q,k D T R,k A S S,k M E R,k G F D,k K M E,k E M Q,k J T Q,k K O I,k E O S,k K E O,k E T B,k K L M,k E M G,k K B G,k E S J,k M B Q,k J A S,k I L G,k F D T,k D E K,k I D B]), ([N D G J,N G I K,P F L Q,P G J K,P D J K,P B J K,P L M Q,N F L M,P I J R,P B E I,N A B D,N J M R],[k A A A,k A A B,k A A G,k A A O,k A A R,k L T I,k M D T,k M E J,k B I A,k D E K,k E A J,k K E L,k A A M,k K G S,k A A Q,k I T I,k I T L,k L G Q,k L M G,k K E O,k G L Q,k G L R,k A I K,k D Q O,k E M O,k E T B,k I G B,k K L M,k F T D,k E M G,k F S K,k M B R,k E S I,k D O E,k J A S,k F R Q,k F S Q,k M E L,k K M M]),
  ([N G I K,N A B D,P L M Q,N F L M,P F L Q,N E I J],[k A A B,k A A G,k A A L,k A A O,k A A R,k L T I,k M D T,k M E J,k A A M,k B K I,k D O M,k L G Q,k G L Q,k B K G,k E O G,k A T B,k D G O,k D Q I,k D Q J,k D Q K,k A S T,k K I Q,k K I R,k D M R,k E D M,k E Q A,k A J G,k A Q I,k B K Q,k M E S,k D F L,k M E T,k I L G,k I M M,k G S M,k I J O,k F F I]), ([P D G J,N A B D,P G J O,P F L Q,P G I K,P I J M,P A D E,P L M Q,N D Q R,P B D I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k L T I,k M E I,k M E J,k B J J,k E S A,k A A M,k K G S,k I Q F,k A T J,k I L G,k I L K,k G L Q,k A G I,k F G Q,k F G T,k I R G,k K I Q,k J A Q,k J D O,k A S T,k D A G,k F I A,k G S M,k K O I,k F F I,k E O S,k E R I,k J D T,k I J K,k E T B,k I Q L,k K L M]),
  ([P D E L,P A D G,P F L Q,P B D I,P I J O,P I J S,P G I K,N A B D,P A D E,P G J R,P G J M,P L M Q],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k M E I,k M E J,k F G Q,k E S A,k A A M,k K G S,k A T J,k A K K,k J J L,k F G T,k G L Q,k J A Q,k J D T,k J J S,k E T B,k F I A,k K L M,k K O I,k E B L,k E R I,k M B J]), ([P K M R,N E Q R,P B D G,P F L Q,P B L Q,N K M O,P I J O,P B D F,P G I K],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k M E I,k M E J,k B J J,k B L Q,k A A M,k A T T,k B K O,k F Q M,k I T I,k B L O,k G A M,k J L A,k B K M,k F Q J,k K I R,k E A Q,k D I E,k E A L,k G R G,k J D K,k M B I,k A D E,k D O E,k F F I,k J Q L,k I J Q,k J K M,k G Q L,k I B M,k F B T]),
  ([N E F I,N K M R,P I J R,N F L M,P F L Q,P B E L,P G I K],[k A A A,k A A D,k A A G,k A A O,k M E I,k M E J,k A A M,k A T J,k D O E,k D O I,k D O M,k G L Q,k A Q M,k J Q B,k J T O,k L Q B,k E S J,k L Q G,k K O I]), ([P B E L,N K M O,P G I K,P L M Q,P I J R,N F L M,P F L Q,P B D G,P B L Q,N D E L,P I J O,P B D F],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k M E I,k A I M,k B J J,k B L Q,k A A M,k A A Q,k F S F,k B L O,k F T D,k G A M,k F O R,k M F E,k D S A,k K I R,k M F F,k E D M,k F R Q,k A Q I,k L R R,k F D T,k F E E,k D R T,k I L T,k K O I,k E S J]),
  ([N J M O,P G I K,P F L Q,P B F L,N F L M,P B D G,P I J R,P B D I,P L M Q,N D E L,P I J O,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k M E I,k M E J,k A J B,k B J J,k B L Q,k F T T,k E T B,k A A M,k K G S,k A A Q,k A T J,k D O M,k A J A,k B L O,k K L M,k M F G,k I D F,k I D I,k E B L,k G F G,k J O T,k M B R,k A Q Q,k D S D,k D F S,k K S Q,k G S S,k K M M,k F J T,k E B R,k J K L]), ([N A B D,P L M Q,P B F L,P F L Q,N E I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k L T I,k A J B,k M E I,k M E J,k B L Q,k F T T,k E S A,k A A M,k B F Q,k A A Q,k A J A,k L G Q,k L R S,k B L O,k E M T,k A I S,k B E L,k A L K,k D G O,k D Q I,k D Q J,k D Q K,k D Q L,k D D T,k B J K,k A L J,k K I Q,k K I R,k M E K,k D E O,k M E Q,k E Q A,k K L L,k A G J,k M F A,k F R M,k M F B,k D E K,k E A J,k E A M,k F Q J,k D I E,k M F D,k I L D,k I L E,k A G A,k D S O,k M F I,k B R D,k K O Q,k E D K,k I Q I,k I D F,k A I M,k F T D,k J K R,k M B G]),
  ([P L M Q,N E I J,P B F L,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k A J B,k M E I,k M E J,k M F J,k B L Q,k F T T,k E S M,k A A M,k K G S,k A A Q,k A J A,k A T G,k L G Q,k L R S,k A B A,k B L O,k E M T,k G A B,k E Q D,k A L K,k D G O,k D Q I,k D Q J,k D D T,k B J K,k F D E,k D O T,k A L J,k K I Q,k K I R,k M E K,k A S T,k M E Q,k D M R,k E D M,k E Q A,k K L K,k K L L,k F B T,k F A M,k A J G,k A Q I,k B K R,k I L D,k I L G,k E A J,k E A M,k M B A,k I L F,k L L M,k D K B,k A G O,k D K Q,k D K R,k D K S,k G O L,k A F R,k J O T,k J T M,k K B F,k A E F,k F J A,k F J E,k F J T,k D K T,k K O I,k L Q E,k E R I,k M F E]), ([P G I K,N A E F,N D E F,N D I J,N A M Q,P E L Q,N K Q R,N B E G,N B E F,N D E L,P E G I,N E M Q],[k A A D,k A A E,k A A R,k B D B,k J I B,k A A Q,k E Q T,k E B Q,k I L D,k I L F,k L R R,k D K B,k I A Q,k I D F,k D E O,k G O L,k L L M]),
  ([N E I J,P B F L,P F L Q],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k A J B,k M E I,k M E J,k M F K,k F T T,k D D K,k A A M,k A T G,k L G Q,k L M G,k E T F,k E M T,k G A B,k A L K,k D G O,k D Q J,k F K S,k G A O,k G I I,k G M I,k K O M,k B J K,k D O T,k A L J,k K I R,k A J L,k B L L,k M E K,k A S T,k D M R,k E D M,k E Q A,k I B D,k I I S,k I B A,k A J G,k A Q I,k B K R,k B K T,k I F S,k I L G,k M F L,k M B A,k M D K,k D E K]), ([N D E L,P D G J,P B F L,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M E I,k M F M,k B L Q,k I L G,k F T T,k A A M,k K G S,k A A Q,k A T J,k I T J,k B L O,k B K R,k D S A,k K I M,k I L D,k E Q A,k E O M,k K I R,k K M E,k D S F,k F E M,k F K D,k G D J,k A B R,k A Q M,k D G G,k L Q G,k I D K]),
  ([N A B D,N G I K,P B F L,P F L Q,N B D G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A J B,k M D T,k M E J,k M F M,k D E K,k D E L,k F T T,k E S M,k A A M,k K G S,k A A Q,k A J A,k L M G,k I T J,k M F O,k K I M,k E M O,k A T B,k A F Q,k B L T,k A S T,k A G K,k B M D,k A M E,k F O E,k I I Q,k F R M,k F O J,k K L D,k K M E,k G A O,k E M D,k E M Q,k E O M,k E T F,k B F L,k I T B,k J K L,k I K J,k F M R,k B F K,k D E F,k D G J,k J K O,k J A S,k J J M,k G S M,k K O I,k F F I,k E S J,k I J I,k J K M,k I O M,k D S S,k E Q R,k K L M]), ([N G I K,N B D G,P F L Q,P B F L],[k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k D K D,k M E J,k M F Q,k F T T,k B K I,k L J I,k B K G,k A T B,k D K G,k A S T,k F A M,k M F O,k A O Q,k A O S,k D K E,k D K F,k M B A,k B J R,k A J G,k K I R,k D M R])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N D F I,P I J S,P E I J,P D F K,N L Q R,P E L Q,P G J O,N F K M,N D E F,P G I K,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k A M F,k A M I,k B L Q,k G G I,k D D K,k A A M,k B L O,k E R S,k G D G,k I L F,k D G I,k D O A,k F A M,k F M T,k F O E,k G S M,k J Q K,k D E E,k K M E,k F F I,k K L M,k I J I,k E T B,k K B M,k J E A,k D S E]), ([P I J O,P K M R,P E L Q,P K M Q,P D G J,N G K M,P E I J,N L Q R,P G I K,N D E F,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L Q M,k I K I,k B J J,k B L Q,k G G I,k E S A,k E S M,k A A M,k K I R,k A A Q,k D D T,k I L G,k B L O,k E Q D,k E K S,k E Q A,k B R K,k A M E,k F A M,k F O A,k I G L,k B R L,k F O J,k E M E,k J K M,k J K O,k I O L,k M F S,k F O R,k D E E,k D E G,k G B B,k D I T,k E I M,k J E A,k E T B,k K L M,k E J J,k I Q K,k G Q J,k G R I,k I J K,k A D E,k F F I]),
  ([N B D G,P B F L,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k A J B,k M E I,k M E J,k M F M,k M F R,k B L Q,k D K B,k F T T,k E S M,k A A M,k K G S,k A J A,k A T J,k L M G,k L R S,k I T J,k B L O,k A O M,k I K I,k K I M,k A T B,k I L F,k B Q Q,k A S T,k E M A,k A M E,k F A M,k F O E,k I G A,k I I Q,k B M D,k F O J,k D E K,k D E L,k K M E,k F R M,k G A O,k K L D,k J K O,k E T F,k E M D,k F M R,k J A Q,k J J M,k E R F,k K O I,k E R I,k I T D,k J K M,k M F T,k B J S,k D J F,k E I O,k L J L,k E O I,k G R J,k G B B,k G D J,k A D E,k D E E,k D O I,k F F I,k K B O,k I J I,k D S S,k I O M,k K L M,k E Q R]), ([P G I K,N M R S,P F L Q,P D E L,P B D G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k M E I,k M E J,k B J J,k B L Q,k D D F,k A F Q,k E S A,k A A M,k A K G,k F J I,k F Q M,k B L O,k E T G,k F O A,k A G E,k I R G,k A O I,k F Q J,k M F K,k A S T,k D I E,k D T J,k D T K,k D T M,k D T O,k F A M,k A D L,k J E A,k G G M,k D E O,k E A I,k E A M,k M F D]),
  ([P D E L,P B D G,P F L Q,P E I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k L T I,k M E I,k B A J,k F S I,k G G I,k I T J,k A F Q,k E S A,k A A M,k A A Q,k A T B,k G E R,k A F O,k F O A,k A S T,k K I M,k A I Q,k F O D,k F O E,k I I Q,k F T D,k K J G,k K M E,k G A O,k B Q T,k E O M,k E T F,k E M D,k F Q M,k F M R,k J A S,k J J M,k K O I,k E S J,k M G B,k J L F,k D T R,k E M Q,k E M G,k J K L,k K L M,k I B G,k E T B,k F B T,k J D T,k G O R,k D I F]), ([N G J M,P D G I,P B D G,P F L Q,P E I J,N D G J],[k A A A,k A A B,k A A G,k A A R,k M G D,k D I F,k E A J,k B L Q,k F S I,k I T J,k A A Q,k B L O,k G O R,k G E R,k I L D,k F B T,k K I Q,k I B G,k D S E,k G D J]),
  ([N E F I,P I K M,P B D G,P F L Q,P G J K,P D G I],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A R,k M E I,k M E J,k A G F,k I B G,k A A M,k K G S,k I T I,k D O E,k F Q Q,k F S B,k F S D,k I I S,k K J G,k K M E,k G A O,k B Q T,k E T F,k E B K,k F R S,k M B R]), ([N G I K,P B D G,P F L Q,P E I J,N D G J],[k A A A,k A A B,k A A G,k A A L,k A A O,k A A R,k L T I,k M E J,k G G I,k I T J,k E A F,k A A M,k A A Q,k D T R,k L M G,k A T B,k G E R,k M G E,k E M O,k A S T,k E M T,k K E O,k F Q K,k I D B,k E T B,k A I Q,k K L M,k F T D,k E M G,k M G F,k G D L,k J A O,k J I A,k J K L,k G I I,k E M Q,k E R O,k K M M,k F S Q]),
  ([P L Q T,N F I J,P A B E,P F L Q,P B F L],[k A A A,k A A B,k A A G,k A A R,k F E M,k M F M,k M G A,k B L Q,k F T T,k A A Q,k D F S,k M G D,k B L O,k D S A,k I D I,k F E E]), ([P A B D,N A E F,P B D G,N D E F,P G I K,N D F I],[k G O L,k L L M]),
  ([P B E L,P B D I,P B F L,P F L Q,P B D F,P E F J,P A B E],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A J B,k M F M,k M G A,k B L Q,k F Q Q,k F T T,k A A T,k E S A,k A A M,k A J A,k M G D,k B L O,k F E D,k A I M,k D S A,k M F O,k F E F,k I A Q,k M G G,k F K S,k F Q J,k E T F,k D T J,k D T K,k D T M,k J E A,k J L E,k M F I,k M E Q]), ([P E F I,P B F L,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k M E I,k M E J,k M F M,k M G A,k B L Q,k G D J,k A A M,k K G S,k A A Q,k A T J,k A R E,k F J L,k F S I,k M G D,k B L O,k A E D,k A G S,k A I G,k I L I,k M F O,k I L D,k M G G,k D J T,k L R R,k M G J,k M G I,k D E O,k K M E,k M G K,k I D F,k I D I,k E B R,k D F S,k J K L,k G S S,k F J T]),
  ([N B E L,P B F L,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k L T I,k A G T,k A I B,k A J B,k M E I,k M E J,k M F M,k M G A,k M G L,k B L Q,k F T T,k E S M,k A A M,k K G S,k K O S,k A T J,k F J L,k D K T,k I B G,k B L O,k G A B,k E Q D,k A Q M,k A Q Q,k A E B,k D T J,k D T R,k I D E,k D K S,k A E J,k I D J,k K B F,k D G B,k L Q E,k A B Q,k E A Q,k F E M,k I A R,k K B E,k K K A,k F K S,k D M E,k E T F,k F E J,k J O T,k J T L,k E R I,k K O I]), ([P B F L,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k A J B,k M E I,k M E J,k M F M,k M G A,k M G L,k M G M,k B L Q,k F T T,k E S M,k A A M,k K G S,k A J A,k A T J,k B A J,k G G J,k I T J,k M G D,k D G J,k D O E,k B L O,k E Q D,k A I M,k A Q M,k A Q Q,k A T K,k D S A,k I L I,k M F O,k F T D,k I K E,k M G G,k J L B,k A F S,k F Q J,k D T J,k D T K,k D T M,k J L E,k L Q E,k M F E,k M F F,k M E Q,k E T F,k F K S,k G A O,k I A Q,k I I S,k D F E]),
  ([P M Q R,P G I K,N D I J,P F L Q,P A D E],[k A A A,k A A B,k A A D,k A A G,k A A O,k M E I,k M E J,k M G O,k B J J,k A A M,k A T J,k L M G,k F S F,k I T I,k F K S,k G A O,k G I I,k G L Q,k A I A,k I B D,k I I S,k D L M,k I B A,k M F L]), ([N A M Q,P B D G,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k L T I,k M E I,k M E J,k M G O,k B L Q,k A A M,k A A Q,k A T J,k L G Q,k B L O,k G L Q,k A K R,k E M T,k B J K,k I D Q,k I D R,k M E K,k D I E,k D T J,k D T K,k D T R,k A O I,k A I A,k A T B,k I B D,k A D M,k K I Q,k K I R,k G F E,k D L M,k G F D,k M G Q,k D J O,k E D M,k I B A,k E T F,k A E R,k A Q I,k I L D,k A E S,k G Q S,k I D G,k M G J,k A E T,k D K O,k A B B,k D E O,k I D F,k A Q G,k M B E,k A Q F,k G F G,k D F A,k E D O,k I F A,k M B T,k M D B,k D J Q])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N A B D,N D F I,N F Q R,P E F L,N L Q R,N K Q R,P B D G,N K L S,P E L Q,N B F L,N M Q R,P E G I,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A L,k A A O,k A A R,k L T I,k D E F,k A I A,k B L Q,k E T F,k E M T,k B L O,k B O G,k B J K,k I D B,k I D D,k D T K,k D T R,k A O I,k K I R,k D E O,k D J O,k E D M,k I D F,k A E R,k A Q I,k A Q G,k I D G,k A Q F,k D E S,k D F A,k M B E,k G F G,k E D O,k I F A,k M B T,k M D B,k E R R]), ([N D F I,P B D G,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k L T I,k M E I,k M E J,k M G O,k M G R,k B L Q,k E S M,k A A M,k K G S,k A A Q,k A T J,k A J R,k L M G,k B L O,k F K S,k G L Q,k D Q O,k E T F,k E M T,k E Q D,k A T K,k B J K,k I D Q,k I D S,k M E K,k D T J,k D T R,k A I A,k A T B,k K O S,k G F E,k A I D,k D L M,k G F D,k M G S,k L L M,k M G J,k D K Q,k D K S,k A E F,k F J A,k F J B,k F J E,k K B F,k F J T,k D K T,k D L T,k J O T,k L Q E,k K O I,k E A Q,k E R I,k J L A]),
  ([P D F I,N B F L],[k A A A,k A A B,k A A K,k A A R,k B L Q,k A A Q,k B L O,k F O R,k I L D,k A G D,k A F Q]), ([P D E L,N B E L],[k A A K,k A F O,k A F Q]),
  ([N M O R,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k L T I,k M E J,k M G O,k B L Q,k D B R,k E Q R,k E T B,k E T K,k K G S,k A A Q,k M I A,k B L O,k D B Q,k G L Q,k M G T,k I E D,k E M T,k K I M,k D K B,k I K Q,k A I A,k M I B,k I L F,k I L I,k K E O,k D K E,k E O S,k I L G,k K I Q,k E O M,k D K I,k D L Q,k K M E,k I D F,k G D J,k F J E,k I Q G,k G O T,k D E L]), ([N A B D,P E F L,N D F I,N L Q R,N K M O,N K Q R,N B E L,N B D G],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A R,k D E F,k M I B,k D E K,k B L Q,k I D K,k A A M,k K I M,k A A Q,k I L G,k B L O,k B Q Q,k B K R,k E O J,k E O M,k I D I,k D M I,k E Q A,k K G T,k K L T,k K I R,k K M M,k D L R,k L J Q,k L J R]),
  ([N K R S,P F L Q],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k A A R,k M E J,k M G O,k M I D,k B L Q,k A A M,k K G S,k L M G,k M I A,k B L O,k G L Q,k M G T,k E M T,k K I M,k K L M,k D K B,k D M Q,k E D I,k E O M,k B Q G,k I K Q,k I E E,k A I A,k D M F,k M I B,k M I E,k I L F,k M B A]), ([P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A L,k A A O,k A A R,k L T I,k M E I,k M E J,k M G O,k M I D,k M I F,k B L Q,k E S M,k A A M,k K G S,k A A Q,k A T J,k L G Q,k L M G,k M I A,k B L O,k D E D,k G L Q,k K L T,k K M E,k D Q O,k M G T,k I E D,k D E B,k E M T,k E Q D,k K L M,k A T K,k D K B,k D B J,k G F J,k I K Q,k G F O,k A I A,k G E S,k B S I,k M I B,k M I E,k G E T,k I L F,k I J F,k E M G,k K J I,k B T E,k M A S,k A J F,k D M M,k D M O,k D M R,k K G T,k K G M,k K I R,k K M M,k G O G,k D L R,k L J Q]),
  ([P L Q R,P L M T,N B D G,P E F L,N G I K,P A B D,N D E L],[k A A A,k A A G,k A A I,k A A K,k A A O,k A A R,k L T I,k M I G,k A K J,k A B A,k D D K,k A A M,k A A Q,k E F L,k L G Q,k L M G,k D D L,k E R S,k F K R,k G I G,k D Q O,k E M O,k B I L,k L Q S,k B F J,k I R K,k J F R,k B F I,k D I J,k D K L,k A Q M,k D K T,k A B I,k G O T,k D K R,k J S E,k L K K,k G T O,k F J D,k I A F,k E O L,k J Q B,k D L A,k I K J,k E S I,k D K E,k J G R,k J R A,k D M J,k E S S,k J S M]), ([P K R S,P E F L,N B F I,P A B D,N B D G,N G I K,N D E L],[k A A A,k A A B,k A A E,k A A O,k A A R,k L T I,k M I G,k A K J,k E M F,k A A M,k K G S,k A A Q,k B K I,k L M G,k L M S,k K L T,k I L D,k E O G,k E M O,k D D T,k M I I,k D M A,k D T F,k K A I,k D F T,k D K A,k D O I,k F E K,k G R K,k G D J,k J R O,k D L Q,k K I Q,k L T F,k K L M,k E M G,k G D L,k J A O,k K M M,k F J O]),
  ([P I K Q,N E F L,P A B D],[k L T I,k M I G,k L E A,k J E J,k D Q O]), ([P O Q T],[k A A G,k A A O,k D D K,k D D L,k D D S,k D D M,k L B T]),
  ([N E F L,P A B D],[k A A A,k A A B,k A A G,k A A O,k A A R,k L T I,k M I G,k M I L,k M I K,k B L Q,k A A M,k A A Q,k D O Q,k E E S,k B L O,k M A A,k K O K,k E M O,k G K I,k L D A]), ([P M O R,N E F I,P A B D,N A L Q,P F K Q,N D I M,N F L R,P K M O],[k A A K,k M I M,k K B A,k E T Q,k D O G,k D O K,k K A T,k I A F,k D K M,k G O T]),
  ([P L Q R,N G I K,P A B D],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k L T I,k M I G,k M I L,k M I M,k D B G,k A B A,k A A M,k A A Q,k D J G,k D T R,k E F L,k E R T,k E T Q,k K O S,k D B F,k F K R,k G I G,k K O F,k B I L,k L G Q,k L M G,k G E T,k G T G,k L Q S,k D Q O,k E M O,k B F J,k I A I,k J F R,k B F I,k G Q A,k A Q M,k D K T,k M I I,k D K R,k J S E,k L K K,k F A O,k E O L,k J M I,k J M Q,k J O G,k J Q A,k K K T,k E S I,k E M D,k B M R,k J G R,k I S M,k I A L,k E M G,k E M I,k K O A,k E O E,k I S Q,k M I O,k E T B,k J R A,k J R B,k D K E,k D K I,k I K J,k G O T,k I A F]), ([N G I K,P A B D],[k A A A,k A A B,k A A E,k A A K,k A A O,k A A R,k L T I,k M I G,k M I M,k M I Q,k E M F,k A B A,k A A M,k K G S,k A A Q,k B K I,k D T R,k E T Q,k E M T,k K A F,k E O G,k L M G,k F B G,k E M Q,k K A I,k E M O,k K M E,k D O I,k J F R,k F A M,k F E E,k M I J,k I D I])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P I K Q,P A B D],[k A A D,k A A K,k A A R,k M I G,k M I K,k M I R,k B M J,k A A Q,k E T Q,k J R T,k B D L,k D M T,k B D K,k L L M,k D O E,k I L D,k J F R,k F A M]), ([P K M O,N B D G,N A E F,N I K Q,N L Q R,P G I K,N D E K,N E K O,N K L T],[k A A A,k A A B,k A A D,k A A G,k A A O,k M I G,k B B R,k B L Q,k K G Q,k D K B,k A A M,k D R M,k B L O,k K L M,k K O B,k K O A,k F I Q,k E Q R,k E T B,k I O B,k I O E,k D I I,k E D K,k K A B,k K I G,k D I L,k E I M,k G D G]),
  ([N F G I,N K M O,P A B D,P E G I,N I K M,N E L T,N E L Q,N E L M,N G I R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A O,k L T I,k M I M,k M I R,k A Q Q,k E G K,k E J E,k E I Q,k B M G,k A A M,k B M M,k E T Q,k A T O,k J M K,k G D J,k A R G,k B A I,k F A E,k J M S,k K J M,k K J R,k E J A,k L M G,k K K J,k F A G,k B A S,k J M F,k J M L,k J M I,k J G G,k K R D,k K K E,k G O G,k K S T,k E L B]), ([N B D G,N L Q R,P E G I,N I K M,N F I J,N E L M,N E L Q,P A B D,N E L T,P E F K,N A E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k M I G,k D S A,k J J R,k M I M,k M I R,k M I S,k B L Q,k D K B,k A B A,k E T O,k E S M,k A A M,k K G S,k A A Q,k K O S,k B L O,k K I O,k L G Q,k L M G,k J K D,k E I J,k A R I,k F I Q,k B R B,k F A J,k L Q A,k F D K,k E K D,k M I T,k E K M,k B Q G,k D R L,k M J A,k J K A,k E J T,k J K B,k G D G,k D I K,k K A A,k D I G,k I M M,k E Q A,k K I E,k D L E,k J F E,k J G O,k J J T,k G O G,k E K E,k E R F,k K L G,k J M T]),
  ([N L Q R,N E L T,P A B D,P E G I,N I K M,N F I J,N E L M,N E L Q,P E F K,N A E F],[k A A A,k A A B,k A A K,k A A O,k A A R,k M I R,k M I S,k J J R,k M J B,k E T O,k A A M,k K G S,k A T O,k F B F,k L M G,k E Q D,k E A D,k F B I,k K J Q,k E A T,k J M M]), ([P B D G,N E L Q,P E G I,N I K M,N A L Q,N E L T,N E L M,P A B D,N A E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k L T I,k M I L,k A B F,k M I R,k M I S,k G O L,k B L Q,k G O I,k A A M,k A A Q,k E R K,k A T O,k B J I,k F B F,k J M K,k B L O,k L L M,k L M G,k B E L,k J G K,k B K O,k D T J,k K K J,k F E O,k A M T,k B K M,k K I G,k E A B,k A O D,k F B I,k J F D,k F B M,k G O G,k D K O,k E R F,k I Q A,k J G J,k E T B,k I M F,k K I J,k E K J,k D M D,k J G G]),
  ([P K M O,N I M R,P D G I,N D E K,N K L T,N E L Q,P M O Q],[k A A O,k J G T,k A A M,k D R M,k I L Q,k K O A,k E O E]), ([N K M O,P I J M,N D E Q,N E L Q,N F I J,N F K M,P K M Q,P A B D,N G K M,P E G I,N I K M,N E L T,N E L M,N G I R],[k A A A,k A A B,k A A G,k A A K,k A A O,k E E J,k M I R,k M I S,k E B L,k K S T,k M J A,k B L Q,k A A M,k E T O,k B L O,k J O G,k L M G,k F B J,k G D G,k D O A,k J Q K,k E Q A,k K I I,k D K J,k I S A,k I S M,k K L G,k E K E]),
  ([N J M O,P K M O,N D E Q,N E Q R,N I K Q,P D G I,N D E K,N K L T,N E L Q,N B D I],[k A A G,k A A O,k M I L,k E T B,k A A M,k E T A,k K O B,k M J F,k K I J,k I S Q,k D K M]), ([P I J M,N F K M,N F K O,N D E Q,P D G I,N E L Q,N F I J,N E L T,P K M Q,P A B D,N G K M,P E G I,N I K M,N E L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k M I M,k M I R,k M I S,k B L Q,k E L F,k A A M,k A A Q,k E T Q,k K O S,k A O M,k B J I,k B L O,k J O G,k D O E,k L G Q,k L M G,k A O L,k A O R,k I T Q,k I S L,k I S R,k F J A,k K I G,k F B J,k F B M,k F A J,k M J G,k D K O,k A M B,k B S M,k M J I,k D S B,k K O A,k I M O,k E O S,k B B I,k J Q R,k J M S,k D I K,k E J E,k G D G]),
  ([N I J M,N D E Q,N D E F,N F I J,N E Q R,P G I K,N J K Q,N K Q R,N B D I],[k A A A,k A A B,k A A D,k A A O,k A A R,k M I L,k D L Q,k E J T,k D K I,k B L Q,k E I M,k A A M,k A A Q,k K K O,k I S M,k B L O,k E Q R,k E K E,k F E G,k F T E,k K L J,k D F R,k I S B,k J Q G]), ([P K M O,N F K O,N D E Q,P D G I,N E L Q,N F I J,N E L T,P A B D,P E G I,N I K M,N E L M],[k A A A,k A A B,k A A G,k A A K,k A A O,k M I L,k B G I,k M I M,k M I R,k B L Q,k E L F,k A A M,k E L E,k E T Q,k A O M,k A T O,k B L O,k B S M,k J O G,k B S K,k L M G,k A O L,k J L A,k F B J,k M J J,k D K I,k M J K,k I R T]),
  ([P K M Q,N G K M,P D G I,N E L Q,N F I J,N E L T,P A B D,N D E Q,P E G I,N I K M,N E L M,P E F K],[k A A L,k L T I,k M I L,k J G A,k E R K,k J G B,k M J J,k M J L,k E J T,k B Q G]), ([N K M Q,N I L M,N D E F,N F L M,N D E I,N K Q R,N D E J,P L M T,N I K M],[k A A G,k A A O,k B S R,k E R F,k A A M,k E R I,k G O G,k K Q A,k K R E]),
  ([P D E L,P E F I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k L T I,k M I L,k M I M,k B L Q,k G D J,k E T M,k F A L,k F A M,k F A O,k A A M,k A A Q,k E R K,k B L O,k L G Q,k L M G,k A R K,k J A O,k F J A,k I T K,k I T M,k D Q O,k B M F,k F A B,k F A I,k D Q A,k A T K,k M J D,k J G K,k F K R,k K O F,k G T G,k M J E,k J M I,k D K B,k D K G,k M J O,k I R S,k M J M]), ([P E F I,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A R,k M I R,k M J Q,k B L Q,k E T M,k A A Q,k B L O,k F J A,k I L D,k I L F,k M G J,k D K B])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N D G I,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k L T I,k M I G,k M I L,k M I M,k M I R,k M J R,k B L Q,k D I E,k D K B,k D T J,k D T M,k D T S,k D D K,k A A M,k E R T,k E T Q,k B L O,k A B D,k D D L,k B I L,k A K A,k D O E,k L M G,k B K A,k A J S,k B D K,k J R B,k K A E,k J T I,k F B I,k M G J,k B D L,k E S S,k F K R,k K O F,k E A T,k I A F,k F J D,k L K K,k G T M,k D O K,k L S G,k J S M,k D M G]), ([P I J M,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k M I G,k M I L,k M I M,k M I R,k M I S,k M J R,k M J S,k B L Q,k A A M,k E R T,k E T Q,k K O S,k A R M,k A O M,k B L O,k B I L,k A K A,k D O E,k D O I,k I K I,k L M G,k B A L,k A O L,k B A T,k B K B,k I L F,k A K Q,k J R B,k J S G,k F A I,k F B J,k F A J,k F A L,k F A M,k F A O,k L Q A,k J A Q,k J A R,k J O G,k F K R,k K O F,k G T G,k J M I,k M J I,k M J O,k J G A,k K T B,k J Q L,k K L G,k D K J,k E M D,k I S M]),
  ([P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k M I G,k M I M,k M I R,k M J R,k M J S,k M J T,k B L Q,k A A M,k E T Q,k B J I,k A R M,k A O M,k B J O,k E E B,k E L L,k B L O,k D O G,k D O I,k I K I,k L M G,k L Q D,k A O L,k B J M,k F K D,k J S E,k B A T,k I L F,k D D T,k F B J,k L A R,k K K O,k L Q A,k D K I,k J O G,k K O Q,k F K R,k E O E,k G T G,k J T J,k I S M,k J M G,k E M D,k K K T]), ([P G I K,N D E Q,N I J M,N D E F,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k L T I,k M I G,k M I L,k M K A,k L G Q,k L M G,k I K I,k I R R,k L J I,k B L R,k B L Q,k B J O,k D J E,k E F F,k E I M,k E L L,k E L O,k B Q A,k A A M,k E R K,k E R T,k L K A,k D Q O,k K I F,k K O S,k B L O,k A T O,k B R A,k B A I,k B Q J,k B Q Q,k F Q J,k G B B,k G R J,k I L F,k F M L,k K O A,k E M A,k D E L,k D E E,k A M D,k A M E,k F M Q,k E O E,k B M A,k A Q K,k J G B,k K K O,k L O B,k E Q R,k D O G,k I O M,k J T J,k K A G,k I G Q,k F F F]),
  ([N D E Q,N D E F,P D G I,N I J M],[k A A A,k A A B,k A A D,k A A G,k A A O,k A A R,k L T I,k M I G,k M I L,k M K A,k L G Q,k L M G,k L J I,k M K B,k B L R,k B J O,k E L L,k A A M,k A A Q,k E R K,k D Q I,k D Q O,k K O S,k E M O,k E M I,k B J M,k F S I,k B B F,k B F J,k I R O,k K O A,k G G R,k B F I,k D E F,k D S E,k E O E,k B O I,k G D J,k J S E,k L T G,k D O G,k E O L,k E Q R,k K A G,k F K R,k G A M,k G I G,k I G Q,k L M K,k J G B,k I K J,k D E K,k D I F,k I B G,k G O R,k L Q S]), ([N E F I,N A L Q,N D E F,N B E I,P D G I,N G J M,P G J K,N E L Q,N B L Q,P G M O,P I M R],[k A A D,k A A I,k L T I,k M I G,k M I L,k M K A,k A K A,k D O E,k D O G,k L M G,k B J L,k E R K,k E R T,k A J S,k J T J,k B E A,k B I L,k D E F,k J S D,k I G Q,k E O Q,k L M K,k J R B,k J G B,k M K D,k I K J,k A K L,k D E K,k D I F,k I B G,k G O R,k G T I]),
  ([P L Q R,N D E F,P E G K,N I K M,P D G I,N G J M,P I M R,P J M O,P E I J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L T I,k M I L,k M K A,k L M G,k B A J,k B L Q,k F S I,k G G J,k B Q A,k A A M,k A A Q,k E R K,k E R T,k L K A,k B A I,k B L O,k B R A,k F K R,k G A M,k G D F,k G I G,k F M L,k D A E,k A Q K,k J G M,k B D D,k E O L,k K K O,k E Q R,k M K E,k A R G,k J F R,k J G B,k E M O,k F Q J,k L O B]), ([N D E F,N I J M,P D G I],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k L T I,k M I G,k M K A,k L G Q,k L M G,k L J I,k B L R,k B L Q,k B J O,k E F F,k E I M,k E L L,k E S M,k A A M,k K G S,k A A Q,k D Q I,k D Q O,k K O S,k B L O,k B J M,k B Q G,k A T K,k B S M,k K O A,k E O E,k M K F,k K A F,k K A G,k D O G,k G D J,k D S E,k F O R,k I L D,k D E E,k G B B,k E M O,k E M Q,k J F R,k K M E,k F O E]),
  ([P E L Q,P F I J,P D E L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k M I G,k B L Q,k G B A,k F O E,k A A M,k J S F,k K A E,k K L D,k E M D]), ([N L Q R,N F L T,P D G I,N E F K,P G M O,P F I J,P I M R],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k M I G,k M K A,k B E M,k B L Q,k F T I,k G J M,k E S M,k A A M,k J S E,k K A E,k K A G,k B L O,k B S D,k K A L,k E M D,k I E Q,k J B E,k K K T,k A L G,k K D J,k D E L,k E M O,k F Q J]),
  ([P I K Q,P G J K,N G J R,P G M O,N J K Q,N B L Q,P B D I,N F L T],[k A A B,k A A O,k A A R,k L T I,k M K A,k I G S,k A A M,k A A Q,k I Q G,k K D J,k D E L,k K K T,k F Q M,k E A M]), ([N I J M,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k M I G,k M I L,k M K A,k M K G,k B L Q,k B J O,k E F F,k E L L,k E L M,k E L O,k E S M,k A A M,k A A Q,k B L O,k B J M,k B Q G,k F L F,k B F E,k B S M,k E E B,k B F D,k F T I,k G J M,k G J Q,k J S E,k F L J,k I B I,k L D A,k K O A,k D Q B,k B Q R,k E I D,k E O L,k K K O,k E O E,k B Q Q,k F M L,k I T I,k E Q R,k D R K,k A K J,k F L Q,k B B O,k K E I,k M K J,k G A M,k K O L,k I G I,k I G M,k F O I,k J I G,k J I M,k J I R,k A L O,k D G Q,k D E Q,k F Q Q,k M K K,k E G M,k E M O,k F G L,k F Q J,k D Q I,k D E L,k J I K,k I Q D,k E B K,k J L K,k B R J]),
  ([P G M O,N D L O,P D G J,N J M R,N E L R,P E G M,N E L S],[k A A O,k J K J,k J L J,k E T B,k D B Q,k I R F,k E O S]), ([P D I J,N F I J,N B D G,P E G K,N D L O,N K L T,N I K Q,N E L Q,N E L M,N I K M,N D L R,P E J K,P G I K,P D J K],[k A A A,k A A B,k A A D,k A A K,k A A L,k A A O,k A A R,k L T I,k M I L,k M K A,k A M Q,k F Q Q,k G D A,k A O I,k F M L,k E S M,k A A Q,k A M R,k A O B,k A F L,k L D A,k A K B,k I T A,k A J S,k I K G,k L J O,k L O B]),
  ([N F I J,N E L Q,P E G K,N K L T,N I K Q,N B D G,N E L M,P E G I,P M O R,P M O Q,N B L Q,N D L R,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A O,k L T I,k M I G,k M I L,k M K A,k D M L,k E B Q,k E G M,k E K G,k E M O,k K I J,k E S A,k A A M,k E R K,k E R T,k D E K,k A Q A,k B A I,k B E K,k J A Q,k L J L,k A Q L,k F M L,k B G A,k K I I,k M K O,k A K S,k B F T,k E Q A,k D E O,k I Q J,k J D O,k A G G,k I G T,k D A E,k G O G,k E O D,k E R F,k I I A,k I Q L,k J S M,k K M R,k I E S,k I T S,k I I K,k F L J,k D O E,k L O B]), ([P E F K,N E L Q,N D E I,P F I J,N K Q R,N B L Q,P G J M,P D G J,P K M Q],[k A A A,k A A B,k A A D,k A A K,k A A O,k M I L,k M K A,k J G A,k G B E,k G D J,k J O Q,k A O J,k A A M,k I M A,k D E F,k F L J,k A M I,k I G Q,k D O I,k L K A,k J T E,k J T I,k J T K,k E M D,k E O G,k K K I,k B R J,k B J Q,k K F O])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P L Q R,N K Q R,N I K Q,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k L T I,k M I G,k M I L,k M K A,k D J K,k E B Q,k E G M,k E M O,k E R M,k M K L,k K I F,k B L Q,k D B G,k A A M,k E R K,k E R T,k A E O,k A O K,k B A I,k B J I,k D D R,k K I G,k B Q Q,k B L O,k D B F,k G A M,k G D F,k G I G,k K O F,k K O L,k G Q O,k F M L,k E M A,k F M I,k F Q J,k G B L,k I L F,k A Q K,k I S G,k F R L,k D R I,k A K M,k A K Q,k D E K,k F M S,k F O F,k F O I,k D Q F,k I T G,k A K S,k J A Q,k B A A,k M K M,k E Q O,k E Q R,k M K Q,k G B E,k J S G,k D E F,k L J R,k E O R,k E R F,k M K R,k I K I,k I T T,k F L Q,k I G I,k J S M,k K D R,k K E I,k K L G,k J I G,k E M D,k D J J,k J I K,k G Q K,k D Q J,k I I A,k J S I,k I Q L,k E O T]), ([N E F K,P I J Q,N L Q R,P G I K,P E J M,P D G I,P E I K],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k M I G,k M K A,k I K I,k M K L,k A R J,k B A I,k B L Q,k E S M,k A A M,k K G S,k E E S,k A F E,k L A F,k F M L,k B L O,k K A L,k F L L,k F L Q,k K O B,k F O R,k F Q J,k J B I,k A M I,k D E K,k E T B,k J O T,k J R T,k A K S,k K L M,k J B D,k E E J,k E Q A,k K I I,k D S F,k J R M,k J S G,k K A E,k G O G,k E M D,k E R F,k K L G,k K D R]),
  ([P F I J,N L Q R,N D E F,P E G I,P E F L,P D E L],[k A A A,k A A B,k M K I,k G D J,k L Q B,k D O I]), ([N K Q R,N I K Q,P D G I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k M I G,k M I L,k M K A,k D M L,k E B Q,k E G M,k E K G,k E M O,k M K L,k M K S,k K I F,k B L Q,k K G Q,k E S A,k A A M,k E R T,k A O K,k B A I,k B J I,k K I G,k E E S,k B Q Q,k B L O,k E L A,k F M L,k E M A,k F M I,k F Q J,k I L F,k D R I,k A K Q,k D E K,k F M T,k M K T,k A K S,k F L J,k L J O,k M L A,k D O E,k L J L,k K I I,k E Q A,k K L L,k I M M,k L M T,k F O E,k I G A,k I I Q,k F R M,k G A O,k E T F,k F M R,k J A O,k J D O,k E R F,k D A G,k K O I,k E O S,k E R I,k J D T,k I T D,k E T B,k M F T,k K L M,k A L J,k D G O,k I Q L,k D E O,k G S M,k A G G,k F F I,k I J K]),
  ([P K Q R],[k A A A,k A A B,k A A G,k A A O,k A A R,k L T I,k M I L,k B T T,k A A M,k A A Q,k L D A,k B T S,k K J D,k G K T]), ([N E F L,N B F K,N I Q R,N G I K,N D E J,N B F I,P L M T,P A B F,P E G K,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k M I G,k M K A,k M L D,k I T J,k I B I,k D R D,k D D K,k A A M,k A A Q,k E E S,k J E F,k J E G,k E M O,k A L J,k J E L,k D D L,k G A M,k E A T,k D E O,k E O L,k L D K,k I G S,k I T I,k G O F,k J S J,k A K S,k L A A,k E B L,k D E K,k E S S,k E T B,k J S M,k K F G,k I E R,k D Q G,k E B G,k J E I]),
  ([N I K M,P M O R,N F Q R,N D E G,N E F Q,N I Q R,N B F K,N B L Q,N D I K,N J M R,N K L T,P M O Q,N G I K],[k A A O,k A A R,k M I G,k M K A,k E B L,k E B M,k D T Q,k A A M,k A A Q,k J S M,k K O A,k A M S,k E O S,k I M A,k D E K,k I E R,k I G R,k E B I,k K F G,k J I J,k D Q G]), ([P B D G,N K M Q,P F I M,N F L T,N G K R,N M Q R,N B L M,P D G I],[k A A O,k E Q G,k I F I,k A A M,k I F J,k E O D,k E B A,k K D L,k K M M]),
  ([P I K M,N F L T,P I J O,N M Q R,N J K R,N D L M,N D I K,N G K R,N B L M,P D G I],[k A A O,k A A R,k L T I,k M I G,k M K A,k A A M,k A A Q,k B F F,k J S J,k E S I,k M L G,k D E K,k I M K,k I Q F,k E O M,k E Q A,k K M M,k K J B,k K D L]), ([N B D G,N D E J,P I J M,N E F Q,N F Q R,N M R S,N D I K,N I K M],[k A A R,k L T I,k M I L,k M K A,k E F E,k D E K,k D E L,k D D R,k I M I,k I Q G,k E O S,k E Q O,k J I R,k K I B,k D R G]),
  ([N J M O,N F Q R,N E F Q,N D E G,N I Q R,N B F K,N B L Q,N D I K,N I K M,N K L T,N G I K,N D E J],[k A A O,k M I L,k D R G,k E T B,k E T A,k J I R,k M L F]), ([N G I K,N B L Q,N E L Q,N K L T,N F I J,P B D L,N A L Q,P D E F,P L M T,P E G I],[k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k M K A,k M L D,k A F E,k I G I,k D D K,k A A M,k A A Q,k B K I,k D T R,k E M O,k D D L,k B E K,k F L F,k B K G,k M K L,k B F J,k I I J,k F O S,k D I M,k E E D,k B F I,k G L D,k D F S,k I B I,k I B J,k A M Q,k G T L,k D Q F,k D R D,k D E O,k M L E,k I G S,k F J D,k F L Q,k J R O,k K E I,k A J I,k G O G,k I I B,k J I I,k J I Q,k M L I,k B L S,k E B M,k M L K,k K O A,k K I B,k L A A,k M L J,k E Q O,k J I G,k I B K,k E A E,k J F J,k M K K]),
  ([P L Q R,P E G I,N E L Q,P D E F,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k L T I,k M I L,k M K A,k M L D,k B L Q,k A F E,k A A M,k A A Q,k E R T,k B L O,k F K R,k G A M,k G D F,k G M G,k K O F,k K O J,k B E K,k F L F,k B F E,k A J J,k I G I,k D F D,k B L K,k L D G,k F L I,k F O S,k A Q M,k A Q Q,k D I M,k E E B,k B F D,k I F O,k M L L,k A R F,k A M Q,k E E A,k F L J,k E F D,k A T O,k B J I,k I T G,k J F G,k A T L,k A T S,k F J D,k F L Q,k K I G,k M K S,k F M I,k F M L,k J O T,k K E I,k A O G,k D G O,k D R I,k J I F,k K O T,k E A D,k G O G,k K D O,k E R F,k B F S,k J B A,k E T B,k K I J,k D T T,k I T S,k J F I,k K D R,k K K E]), ([N I K M,P E G I,N E L Q,N E F K,P I J Q,N L Q R,P E J M,N F L T,N M Q R],[k A A A,k A A B,k A A L,k A A O,k A A R,k M I G,k J J R,k E R F,k E S M,k A A M,k K G S,k K A L,k J B I,k E T B,k K J A,k K L M,k E E J,k E G K,k E M G,k K D R,k M K T,k D T T,k E A D,k J G G,k K K E]),
  ([P E G I,N E L Q,P D E F,N F I J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A A R,k L T I,k M I G,k M K A,k M L M,k B L Q,k A F E,k E S M,k A A M,k K G S,k A A Q,k E E S,k E M T,k J J R,k B L O,k K A L,k E L A,k F L F,k K A F,k F L L,k F L Q,k F M B,k F O R,k F L J,k A Q M,k E E B,k E E D,k E E E,k B K L,k J B B,k A R D,k K I Q,k K I R,k E O G,k E I F,k E Q A,k K A I,k J B D,k I O I,k I O J,k D G L,k D R I,k D E K,k G R D,k K O T,k B D D,k G O G,k M L O,k B F F,k J A Q,k J S J,k D T R,k E M Q,k M L G,k K M M,k F F B]), ([P L M Q,P I K M,P D E F,N E I J,P G I K],[k A A D,k A A E,k A A G,k A A K,k A A O,k A A R,k M I G,k L E K,k B M I,k A A M,k A A Q,k B I D,k G O G,k F L F,k J O T,k E D S,k K R T,k F K T,k E J S,k J O R,k B L I,k G M G,k E E S,k K A F,k I E F,k F E Q,k G A D,k G O M,k K M M,k D G O,k E G O,k F M I])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N L M Q,N D G J,P D E F,P G I Q,P G I K,N D I J,N E I J,P I J O,P A D F],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k M I G,k M I L,k M K A,k M L D,k A D G,k E K T,k E Q T,k E T F,k A A M,k A A Q,k B I B,k E R T,k D E O,k F L J,k F K S,k G A O,k G M I,k F J A,k E E L,k M D L,k I B B,k E B Q,k E G M,k K I I,k I E J,k F M I,k E A L,k I J E,k D G O,k L S M,k K O F,k E E S,k F F R,k J R K,k K O T,k E D S,k E J R,k G O M,k I A S]), ([N L Q R,P B G L,P L M Q,P D E F,N E I J,P G I K,N E G K,P I J O,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A O,k A A R,k M I G,k M L R,k B L Q,k E S M,k A A M,k K G S,k K I Q,k K I R,k B I D,k B L O,k K A L,k G O G,k E L A,k E I F,k E R F,k F L J,k B B M,k F M L,k D R I,k J B I,k E T B,k K L M,k E E J,k E F T,k E G K,k K A K,k L S G,k F M I,k E R I,k E D S,k D G O,k F K T,k G O M,k L E T,k F E Q,k K O I,k E J Q]),
  ([P E F G,N G L Q,N M Q R,P B D I,P G K Q,N A L Q,P D E F,N G L O,N E I J,P I J M,N D F K,P K M Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k M L D,k B L Q,k F Q Q,k F K T,k F L E,k D D K,k A A M,k A A Q,k B L O,k E J R,k J R F,k D D L,k K D F,k A M T,k J R E,k K B Q,k G A M,k D S S,k D S T,k A M O,k E G M,k K I G,k I G I,k K O A,k F M I,k D S O,k D G O,k J Q E,k G O M,k E S S,k E T B,k G T M,k K F E,k K I J,k I F B,k D Q S,k E D B,k J I M]), ([P E F L,N E G I,P B D I,N E I J,P I J M,P I J Q,P D E F,P A D F,P L M Q,P I J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k L T I,k M I G,k M I L,k M L D,k K O S,k G A R,k B L Q,k D L B,k D Q A,k E F M,k F L Q,k I E F,k D D K,k A A M,k A A Q,k E F L,k E R K,k B L O,k A F F,k D D L,k G O G,k K E I,k M L R,k B F E,k B K A,k F Q J,k E R F,k B F D,k F M E,k D I E,k F L J,k E G B,k M L T,k E E L,k B L F,k F K R,k G A G,k G A M,k G T T,k I A B,k B L J,k I G I,k M M A,k E D S,k B D M,k F T E,k J R T,k L S G,k J S B,k E G M,k K I G,k E A Q,k E A R,k F M I,k K O A,k D G O,k E D K,k E I E,k G O K,k I Q A,k L S Q,k G T L,k E S S,k E T B,k J S M,k K I J,k I E S,k D L G,k E D B,k J I M]),
  ([N E G I,N E I J,P I J M,P D E F,P A D F,P I J Q,P I J O,N D I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k L T I,k M I G,k M I L,k M K A,k M L D,k A T G,k B L Q,k D L B,k D Q A,k E F M,k D D K,k A A M,k A A Q,k E F L,k E R K,k D E O,k E F Q,k B L O,k A F F,k D D L,k B F E,k B K A,k F Q J,k F Q M,k B F D,k F M E,k D I E,k F L J,k E G B,k E E L,k B K J,k B L F,k M L S,k B I D,k G O G,k M L R,k M M B,k E R F,k E E S,k F K R,k G M G,k G T T,k I A B,k B L J,k M M A,k E D S,k F T E,k J R T,k L S G,k E G M,k E A Q,k F M I,k L F O,k D G O,k E S S,k E T B,k G O K,k J S M,k K I J,k G T L,k D Q S,k I E S,k J E K,k E D A]), ([P D E F,N F I J],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k M I G,k M L D,k B L Q,k A F E,k A A M,k K G S,k A A Q,k B L O,k B E K,k F L F,k F O R,k F L I,k F O S,k E E B,k E E D,k E E E,k D I A,k A R F,k A M Q,k M M D,k A Q Q,k M L Q,k A T A,k G I G,k A T D,k J T T,k K A F,k A K J,k F O E,k K K A,k K M E,k E A D,k E M Q,k M L B,k J R T]),
  ([P F G I,P G I K,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k M I G,k M I L,k M K A,k M L D,k M M E,k B L Q,k D D K,k A A M,k A A Q,k J R T,k E R T,k L J L,k D O E,k L G Q,k L K A,k B L O,k D D L,k B O E,k E B Q,k M L B,k B I L,k K I I,k A Q O,k F J A,k F R Q,k G D G,k B O D,k A M G,k A O J,k D T J,k K L L,k D F E,k D I K,k D R A,k D S L,k A O I,k K I G,k E A M,k A R R,k D E O,k E A J,k J T F,k K A A,k I D F,k J R A,k A S L,k F K R,k G A M,k G I G,k K O F,k E S S,k E T B,k G T K,k F E A,k L Q T,k K I J,k J F B,k J G T,k D S I,k G O G,k I E M,k J F S,k E D A]), ([P K M O,P F I M,P G I K,N B E F,N A L Q,P A D E,P E G I,N D G I,N I M S,P D I M,N K L T,N E L Q,P M O Q],[k A A A,k A A B,k A A D,k A A L,k A A O,k M K A,k M L D,k J G T,k B L Q,k A O J,k E S M,k A A M,k B L O,k A O I,k B S M,k F S E,k D E O,k K O A,k I E M,k B O S,k E A D,k J J G,k G T K,k G T R,k L R R,k I L O]),
  ([P E G I,P M O Q,P F J O,N D K M,P G I K,N B E F,N A L Q,N D G I,N K L T,N E L Q,P D F G,N M Q R,P K M Q,P G I M,N D E I],[k A A A,k A A B,k A A D,k A A O,k M K A,k M L D,k A T O,k J G F,k I M J,k J G G,k B J J,k D I E,k A A M,k J G J,k E R M,k E D A,k E K J,k B K O,k A D M,k D E B,k B K M,k K M T,k B O R,k M M G,k E J J,k I Q K,k F O L,k D E G]), ([N K M O,N F I R,N E L Q,P E F I,N I M O,N M Q R,P D E G,P G K L,P F J O,N D K M],[k A A A,k A A B,k A A O,k A A R,k M K A,k K S O,k I Q K,k B L Q,k A A M,k A A Q,k D E G,k B L O,k F O R,k D S I,k D S M,k J F S,k K K E]),
  ([N J M O,N M Q R,N K L T,N G L R,N E L Q,P E F I,P F J O,N B L Q,P G I K,N A L Q,P D F G,N D E I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A O,k A A R,k M I L,k M K A,k M L D,k B J J,k B L Q,k G D J,k E T F,k E S M,k E T B,k A A M,k A A Q,k E T A,k B K O,k B L O,k M M F,k B D D,k J F R,k B K M,k F R Q,k I T K,k J A O,k D M L,k K I J,k M L B,k E R F,k D Q S,k E J A,k A O J,k A O I,k D E O,k A G G,k I I A,k M M I,k D I O,k D Q A,k I A G,k F M E,k F M G,k I G J,k K G J,k J I S,k J J B,k M M J,k B S M,k K F E,k K O A,k J A F,k E K K]), ([P J M O,N A L Q,P E F I,N E L Q,N E L R,P D F G,P G K L,N D L O,N D E F,P I J M],[k A A A,k A A B,k A A D,k A A L,k A A O,k A A R,k L T I,k M I L,k M K A,k M L D,k B L Q,k B Q G,k A A M,k K I B,k A A Q,k E R K,k B L O,k K O O,k A R K,k J F R,k J G B,k K I G,k L R L,k M L B,k E D K,k E K Q,k D I E,k I O O,k I R E,k D E G,k F O L,k F O R,k E J L,k J Q D,k I O K,k J G K,k J F T,k I B Q,k K K F,k L R D]),
  ([P L Q R,P G I K,P E F I,N D E F,P D F G,P I J M,P I J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k M I G,k M I L,k M K A,k M L D,k L G Q,k B J J,k B L Q,k D B G,k A A M,k A A Q,k D O Q,k E R T,k B K O,k B L O,k D B F,k F K R,k G A M,k G D F,k G I G,k K O F,k K O S,k B K M,k B F E,k I T K,k A Q K,k J F R,k G D T,k G G D,k B O E,k E B Q,k K I I,k M K S,k B O D,k E K S,k A O J,k D R A,k A O I,k A R R,k D E O,k G F D,k I D F,k F T A,k M M L,k E T B,k M M K,k B J F,k D D G,k G O G,k B J D,k D D F,k K R M,k K Q A]), ([N I R S,N G K O,P F J O,N D E J,P G K L,N L Q R,N E L Q,N F I R,N D G I],[k A A A,k A A B,k A A D,k A A K,k A A R,k M K A,k D S M,k E A D,k B L Q,k A A Q,k J J R,k B L O,k D Q A,k F O R,k F M E,k D E G,k J B S,k A K D]),
  ([N G L Q,N K M O,P E F I,N E L Q,N D E F,N I M O,P D F G,P G K L,P F J O,P B D I,N L Q R],[k A A A,k A A B,k A A E,k A A L,k A A O,k A A R,k M I G,k M I L,k M K A,k M L D,k L G Q,k D S A,k E I L,k E J R,k J J O,k B L Q,k F Q Q,k E S M,k A A M,k E B S,k A A Q,k D T F,k K A J,k L K A,k B L O,k A L I,k K F J,k D E B,k J F R,k K L L,k E B Q,k M L B,k E B K,k M M O,k J J T,k K J Q,k K K I,k D G O,k D A D,k J K A,k F Q T,k I M L,k B O F,k D E G,k K L T,k F O L,k F O Q,k F O R,k F G R,k F Q E,k F R A,k E J J,k D S I,k J A O,k J F S,k M J O,k K K E,k K G B]), ([P G L Q,N E L Q,P E G L],[k B A E,k B A F])
]
private def rs31 : List (List Lit × List Cid) := [
  ([N E L Q,P D F G,N D E F,P E F I,P G K L,P F J O,N L Q R,N J M R,P I J R],[k A A A,k A A B,k A A L,k A A O,k A A R,k M I L,k M K A,k M L D,k L G Q,k J J O,k J J T,k B L Q,k E S M,k A A M,k K G S,k A A Q,k L K A,k A L K,k B L O,k J F R,k A L J,k I T K,k M L B,k D E O,k M M R,k K F J,k M M O,k K K F,k K K I,k J F T,k J K A,k I M L,k D E G,k F O R,k L T F,k K I J,k K L M,k M M Q]), ([P L Q T,P B E L,N B E F,N D F I,P E G L,P E L Q,P G I K],[k A A A,k A A B,k A A D,k A A K,k F E E,k B L Q,k F O E,k L R R,k B L O,k A L F,k F S E,k D Q A]),
  ([P D E G,N L Q T,N K M R,P E F I,P F I R,N D E F,P E L Q,P I J R,P A D E],[k A A A,k A A B,k A A G,k A A O,k A A R,k M I G,k B L Q,k A A M,k A A Q,k B L O,k I T K,k A L F,k F G F,k I B A,k F K S,k E Q L,k B I D,k F G Q,k M B Q,k J J J,k E R I,k K O I]), ([P B E L,P A D E,P E L Q,P G I K,N D E F,P I J R,P E F I,N L Q R,N K M O,P B D F,P G J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A O,k A A R,k A I Q,k B L Q,k G D J,k A A M,k A A Q,k B L O,k M M F,k F T D,k F O R,k F R Q,k I T K,k D S D,k M B I,k D I A,k M M T,k K K A,k D S M,k M O A,k D Q A,k F S E,k G O J,k I A Q,k F K S,k E T F,k F D T,k J A O,k J J J,k E R I,k K O I]),
  ([N B E L,N K M O,P G I K,P E F I,N L Q R,N D E F,P B D I],[k A A A,k A A B,k A A D,k A A E,k A A O,k A A R,k M I G,k M L D,k B L Q,k E T J,k A A M,k A A Q,k B L O,k K A M,k K A F,k I D F,k I T K,k E B L,k E B R,k A I I,k G D L,k K L T,k D L B,k K M M,k L I Q]), ([P A D E,P E L M,P E L Q,P G I K,N D E F,P I J R,P E F I,N L Q R,N K M O,P B E L,P G J O],[k A A A,k A A B,k A A E,k A A G,k A A O,k A A R,k M K A,k M O B,k B L Q,k A A M,k A A Q,k D E F,k B L O,k I L D,k F G Q,k I B A,k E T F,k F K S]),
  ([N A D E,N D G I,N D E I],[k A A D,k A D Q,k D G O,k D I E,k A E A,k A T I,k A D L,k G Q I]), ([N K M O,P B D I,P F J O,P E L Q,P A D E,P E F I,P G I K,N D E F,P I J R,N L Q R,P G J O],[k A A A,k A A B,k A A G,k A A I,k A A O,k A A R,k L T I,k M K A,k L G Q,k M O D,k B L Q,k F Q Q,k E S A,k A A M,k A A Q,k M O B,k M O E,k B L O,k A L I,k A G A,k D E G,k J A O,k I L D,k A K D,k I Q E,k I Q K,k F I A,k G S M,k J D M,k A G I,k F F I,k D A G,k I J K,k K O I,k E R I]),
  ([P D F J,P J M O,P F J M,N D E J],[k A A B,k A A I,k A A K,k A A L,k M I L,k A K D,k J Q I,k E R T,k J D S,k I L E,k F M T]), ([N D G I,N L Q R,P D F G,N J M R,P F J O,P E F I,P G I K,N D E F,P I J R,P G J O],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A L,k A A O,k A A R,k L T I,k M I G,k M K A,k L G Q,k B L Q,k G D J,k A O J,k E S A,k E S M,k A A M,k K G S,k A A Q,k D O Q,k M O F,k B L O,k A O I,k E Q D,k K O S,k I T K,k A L I,k D E O,k M M S,k M O G,k B S M,k K L M,k K O A,k E T B,k E D K,k E K Q,k I Q I,k M O I,k I D F,k D E G,k A I Q,k F O L,k F O R,k F T D,k J Q D,k D I A,k J L D,k K F J,k J Q E,k F I E]),
  ([P G I K,N F I J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A O,k A A R,k M I L,k M K A,k M L D,k M M E,k M M F,k B J J,k B L Q,k A A M,k K G S,k A A Q,k E R T,k L J L,k D O E,k L G Q,k B D J,k D I T,k D S D,k E I M,k E I Q,k B K O,k B L O,k B E K,k A R K,k M M M,k B K M,k A R T,k B O K,k K I Q,k K I R,k F M L,k B O J,k E J F,k E J G,k E K S,k E J D,k M M S,k M O J,k A K Q,k A M F,k A O M,k F Q J,k I L F,k M L B,k F O R,k D E K,k F M T,k F O E,k I G A,k I I Q,k B K K,k D E G,k A K S,k K K A,k F R M,k G A O,k J D T,k E J E,k E T F,k E T B,k F M R,k K L M,k J A O,k J J K,k I Q K,k K O I,k E R I,k I T D,k E J J,k G Q J,k G S Q,k I J K,k F F I]), ([N F I J],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A O,k A A R,k L T I,k M I G,k M I L,k M K A,k M L D,k M M E,k M O K,k A A M,k K G S,k A A Q,k D O E,k L K A,k B K I,k D T R,k E M F,k E M O,k B K G,k E O G,k M K G,k J F R,k J I A,k G I G,k G I I,k D T F,k E M T,k K A F,k K A I,k K I Q,k E T F,k E M Q,k K M E,k F O E,k I L D,k D I A,k D S F,k L T F,k K I R,k K L M,k E Q A,k E M G,k B K Q,k G D L,k J A O,k M E R,k K M M,k G Q Q,k F S Q]),
  ([P E L Q],[k A A A,k A A B,k A A D,k A A G,k A A O,k M I G,k M I L,k M K A,k M L D,k M O L,k A A M,k A T A,k G D J,k J S E,k M K I,k G I G,k A T D,k I L I,k K A E,k A K J,k D T M,k E B K,k D O I,k L K A,k M L B,k K K T,k K A I,k K K G]), ([P D G I,N D E L,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k A A R,k L T I,k M I G,k M I L,k M K A,k M L D,k M O L,k M O M,k M K L,k L G Q,k L J I,k D D K,k A A M,k A A Q,k E R T,k M L B,k B D K,k G D J,k J S E,k D S A,k D Q O,k D D L,k B I L,k B F J,k B L T,k I R K,k E O L,k G A M,k K O F,k J R B,k B F I,k I L G,k E S S,k D E K,k I B G,k F R T,k I I D,k L I S,k J Q A,k D O K,k G O G,k J S M,k E S I,k E B L,k J G R]),
  ([N K M O,P K M Q,P D I K,P B D I,P A D G,N D E F,N G K M,P G J O,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A L,k A A O,k M I G,k M K A,k M O L,k M O M,k E A Q,k D R L,k B K R,k A A M,k D O Q,k B D K,k G D J,k A L A,k F I R,k J Q K,k D O I,k D Q A,k D E K,k J G A,k L Q B,k I B M,k F K R,k G A M,k L Q S,k I I G,k G Q L]), ([P L M Q,N D G I,N D E F,P B D I,N D E K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k L T I,k M I G,k M I L,k M L D,k M O L,k M O M,k L G Q,k A O J,k D I E,k D T J,k D T K,k D T L,k D T M,k D D K,k A A M,k D T R,k B I D,k E R T,k B D K,k G J Q,k M O F,k B E R,k J S I,k B E T,k J T I,k K A E,k D D L,k G O G,k J Q B,k B I L,k B D L,k I K F,k E A K,k E T E,k G L D,k F K R,k G A M,k E S I,k J R B,k J R T,k L S G,k A J M,k E A B,k E S S,k E B Q,k D Q A,k G I Q,k J S L,k M O Q,k D T T,k J S M,k J G G,k D O K,k B O Q,k E D A,k I I D,k M M G])
]
private def rs32 : List (List Lit × List Cid) := [
  ([N D E L,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A O,k L T I,k M I G,k M K A,k M L D,k M O L,k M O M,k M O O,k B L Q,k I L I,k A A M,k D O Q,k B D K,k G D J,k J O Q,k D S A,k D T L,k D T R,k B L O,k D E O,k B D L,k A S E,k K O F,k A Q R,k J R T,k A M A,k E B Q,k M O R,k I D F,k D R S,k L I S,k F E A,k D F E]), ([N D G I,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A O,k M I G,k M K A,k M L D,k M O L,k M O S,k A O J,k D T L,k D T M,k A A M,k B D K,k G B E,k A K G,k A O I,k B E T,k J T I,k K A E,k B D L,k D E F,k D E O,k G L D,k G A M,k K O F,k E A B,k I G Q,k F Q E,k A K E,k J R K,k M O R]),
  ([N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A O,k L T I,k M I G,k M I L,k M K A,k M L D,k M O L,k M O M,k L G Q,k M O S,k M O T,k D D K,k A A M,k D O Q,k E R T,k B D K,k G B E,k G D J,k J S E,k D Q O,k A K G,k A K Q,k M K G,k M L B,k D D L,k B I L,k D E F,k D G J,k D O J,k E O L,k M L A,k J S G,k B B F,k J G F,k J R B,k B F I,k F K R,k G A M,k K O F,k B B E,k E S S,k F G R,k F Q E,k G T R,k J F F,k J Q A,k G O G,k E O R,k E S I,k J G R,k E M G,k J G T,k J S M,k I L R,k D O K,k D E K,k I I D,k I B G]), ([N F Q R,P A D E,N I M O,N J M R,P M O R,N D I K,N I K M,P M O Q,N G I K],[k A A A,k A A B,k A A G,k A A O,k A A R,k M L D,k M O L,k M Q A,k A Q D,k E B L,k E B M,k E F K,k A A M,k K G S,k A A Q,k E B Q,k F K D,k F T I,k G J Q,k K L M,k A M S,k B F J,k G Q E,k K O A,k F K R,k G A M,k D T B,k G L D,k E D B,k G T Q,k J I M,k M L F,k D Q S,k G T L,k G O S]),
  ([P L M Q,P I K Q,P I J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k L T I,k M I G,k M I L,k M K A,k M L D,k M O L,k M Q A,k B L T,k D D K,k A A M,k B M K,k A A Q,k B I D,k E R T,k B D K,k B E R,k F T I,k G J Q,k J O Q,k J S E,k J S G,k B E T,k G K F,k D D L,k G O G,k B E L,k J Q B,k B I L,k B D L,k F L J,k E I D,k B F I,k G L D,k B R G,k E O R,k B E D,k E S I,k J R B,k J R T,k F M L,k J S A,k J S J,k E S S,k E T B,k E F L,k E M G,k E M K,k J S L,k I B I,k J S M,k K L M,k B R T,k D Q E,k I T T,k J A A,k G A M,k D G L,k A L J,k D E O,k I G S,k M Q B,k G A B,k K E I,k A I T,k F F T,k D G A,k M L E]), ([P D G I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k L T I,k M I G,k M I L,k M L D,k M O L,k M Q A,k M K L,k A A M,k A A Q,k E R K,k M L B,k B D K,k F T I,k J S E,k B E L,k B F J,k B L T,k M Q D,k B D L,k E I D,k B E D,k B F I,k G L D,k B I B,k J R M,k J R T,k F M L,k J S B,k F L L,k E F L,k E E S,k J E J,k I B I,k F K R,k K O F,k D Q O,k D Q F,k L E G,k G T L,k M L E]),
  ([P E G I],[k A A A,k A A B,k A A D,k A A G,k A A O,k L T I,k M I G,k M O L,k M Q A,k M Q E,k B L Q,k A A M,k A K O,k D T M,k D T R,k B L O,k M O F,k B F A,k K A E,k I T G,k F K R,k F F T,k G T Q,k K D O,k K E I,k E A D,k J I F]), ([],[k A A D,k M O L,k M Q A,k M Q E,k M Q F,k B D K,k A O J,k D I E,k D T J,k D T K,k D T L,k A T J,k I K F,k A O I,k A T I,k A D S,k M M D])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.leaf rs15))))) (.node (.node (.node (.node (.leaf rs16) (.leaf rs17)) (.node (.leaf rs18) (.leaf rs19))) (.node (.node (.leaf rs20) (.leaf rs21)) (.node (.leaf rs22) (.leaf rs23)))) (.node (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.leaf rs27))) (.node (.node (.leaf rs28) (.leaf rs29)) (.node (.leaf rs30) (.node (.leaf rs31) (.leaf rs32))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have he10 : EvalCl fn [N O R S,N R S T] := by by_contra hne; exact p10 ⟨(by cases hv : fn 11 13 14 <;> first | rfl | exact absurd ⟨N O R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne)⟩
  have he11 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L Q,N F I K] := by by_contra hne; exact p12 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 4 6 8 <;> first | rfl | exact absurd ⟨N F I K, by simp, hv⟩ hne)⟩
  have he13 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p13⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2.main
