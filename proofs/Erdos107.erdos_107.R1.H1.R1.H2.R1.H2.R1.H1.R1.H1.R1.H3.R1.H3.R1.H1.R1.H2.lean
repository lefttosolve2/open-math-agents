import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1888 original clauses, 401
learned clauses, 12134 unit-propagation hints, max 84 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [N B D E], [P J K O], [P O R S], [P R S T], [N J K M,N M Q R], [P J K M]]

private def sp0 : List (OrigSpec) := [
  .m1T A B D E, .m2F A B D E, .m3F A B D E, .m1T A B D F, .m1F A B E F, .m3F A B E F, .m3F A B E L, .m3F A B E M,
  .m1T A B F G, .m3F A B F M, .m3F A B G M, .m3F A B I M, .m3F A B L M, .m1T A D E F, .m2F A D E F, .m2T A D E F,
  .m3F A D E F, .m3T A D E F, .m1F A D E G, .m3T A D E G, .m3T A D E I, .m1F A D F G, .m1F A E F G, .m3F A E F G,
  .m3F A E F L, .m3F A F G I, .m3F A F I L, .m1F A G I K, .m3F A G I L, .m2F B D E F, .m3F B D E F, .m1F B D E G
]
private def sp1 : List (OrigSpec) := [
  .m3F B D E G, .m3F B D E I, .m3F B D E L, .m1F B D F G, .m1T B D F G, .m3F B D F G, .m1F B D F I, .m2T B D F J,
  .m3T B D F J, .m1F B D F L, .m1F B D G I, .m3F B D G I, .m3T B D G J, .m2F B D I L, .m3F B D I O, .m2T B E F I,
  .m3F B E F K, .m3F B E I K, .m1F B E L M, .m2F B E L M, .m3F B E L M, .m1F B F G I, .m2T B F G I, .m3F B F G I,
  .m3F B F G J, .m3F B F I K, .m2F B F I L, .m3F B F I L, .m3F B F L M, .m2T B F M Q, .m3T B F M Q, .m3F B G L M
]
private def sp2 : List (OrigSpec) := [
  .m3F B I L M, .m2T B I M Q, .m3T B I M Q, .m2T B K L M, .m3F B L M Q, .m1F D E F G, .m1T D E F G, .m2T D E F G,
  .m3F D E F G, .m3T D E F G, .m1T D E F I, .m2T D E F I, .m3T D E F I, .m1F D E F J, .m1T D E F J, .m2T D E F J,
  .m3F D E F J, .m3T D E F J, .m1T D E F L, .m2F D E F L, .m3F D E F L, .m3T D E F L, .m1F D E F M, .m1T D E F O,
  .m2T D E F O, .m3T D E F O, .m1F D E G I, .m1T D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I
]
private def sp3 : List (OrigSpec) := [
  .m1F D E G J, .m2T D E G J, .m3T D E G J, .m1F D E G K, .m3F D E G K, .m3T D E G K, .m3F D E G L, .m2T D E G O,
  .m3T D E G O, .m1T D E I J, .m2T D E I J, .m1F D E I L, .m3F D E I L, .m1F D E J K, .m1T D E J O, .m2T D E J O,
  .m3T D E J O, .m1F D E K L, .m3F D E L M, .m1T D E L O, .m3F D E L Q, .m3T D E M Q, .m1F D E O Q, .m1F D F G I,
  .m1T D F G I, .m2F D F G I, .m3F D F G I, .m1F D F G J, .m1T D F G J, .m2T D F G J, .m3T D F G J, .m2F D F G M
]
private def sp4 : List (OrigSpec) := [
  .m2T D F G O, .m3T D F G O, .m3T D F I J, .m2F D F J K, .m3F D F J K, .m2T D F J O, .m3T D F J O, .m2T D G I J,
  .m3T D G I J, .m1F D G I K, .m2F D G I K, .m3F D G I K, .m3T D G I K, .m3F D G I M, .m3T D G I O, .m2T D G J O,
  .m3T D G J O, .m3F D I J M, .m2T D I J O, .m3T D I J O, .m2F D J K L, .m3F D J K L, .m2T D J M O, .m3F D L M O,
  .m1T D L M Q, .m3F D L M Q, .m1F D L O Q, .m3F D L O Q, .m3T D O Q R, .m2F E F G I, .m2T E F G I, .m3F E F G I
]
private def sp5 : List (OrigSpec) := [
  .m3T E F G I, .m1F E F G J, .m1T E F G J, .m2T E F G J, .m3T E F G J, .m2F E F G K, .m2F E F G L, .m1F E F G M,
  .m2F E F G M, .m3F E F G M, .m3T E F I J, .m1F E F I K, .m2F E F I L, .m3F E F I L, .m2F E F I M, .m3F E F I M,
  .m2F E F I S, .m3F E F I S, .m2F E F J K, .m1F E F J L, .m2T E F J O, .m3T E F J O, .m2F E F K L, .m3F E F K M,
  .m1F E F L M, .m2F E F L M, .m3F E F L M, .m1F E F L Q, .m2F E F L Q, .m3F E F L Q, .m2T E F L S, .m3T E F L S
]
private def sp6 : List (OrigSpec) := [
  .m1F E G I J, .m3T E G I J, .m1T E G I K, .m2F E G I K, .m3F E G I K, .m3T E G I K, .m1F E G I L, .m2F E G I L,
  .m3F E G I L, .m3T E G I L, .m1F E G I M, .m2F E G I M, .m3F E G I M, .m1T E G I S, .m2T E G J O, .m3T E G J O,
  .m2F E G K M, .m3F E G K M, .m2T E G K Q, .m3T E G K Q, .m1T E G K S, .m2F E G L M, .m2T E G L M, .m3F E G L M,
  .m3F E G L S, .m1T E G M S, .m3F E I J M, .m2F E I J O, .m2T E I J O, .m2F E I K L, .m2F E I K M, .m3F E I K M
]
private def sp7 : List (OrigSpec) := [
  .m3F E I K O, .m1F E I L M, .m2F E I L M, .m3F E I L M, .m2F E I L S, .m3F E I L S, .m2F E J K L, .m3F E J K L,
  .m2T E J K M, .m3T E J K M, .m2T E K L M, .m3F E L M O, .m3F E L M Q, .m2T E L M R, .m3F E L M S, .m3F E M Q R,
  .m3T E O Q R, .m1T F G I J, .m2T F G I J, .m3T F G I J, .m1T F G I K, .m2F F G I K, .m2T F G I K, .m3F F G I K,
  .m3T F G I K, .m1F F G I L, .m1T F G I L, .m2F F G I L, .m2T F G I L, .m3F F G I L, .m1F F G I M, .m1T F G I M
]
private def sp8 : List (OrigSpec) := [
  .m2F F G I M, .m2T F G I M, .m3F F G I M, .m3T F G I M, .m1F F G I O, .m1T F G I O, .m3T F G I O, .m1F F G J K,
  .m3F F G J L, .m1F F G J M, .m3F F G J M, .m2F F G J O, .m2T F G J O, .m3T F G J O, .m1F F G K L, .m2F F G K L,
  .m2F F G K M, .m3F F G K M, .m3T F G K O, .m1F F G L M, .m1T F G L M, .m3T F G L M, .m2F F I J K, .m3F F I J K,
  .m2F F I J L, .m2T F I J O, .m1F F I K L, .m1T F I K L, .m2F F I K L, .m3F F I K L, .m3T F I K L, .m3F F I K M
]
private def sp9 : List (OrigSpec) := [
  .m2F F I L M, .m2T F I L M, .m3F F I L M, .m3T F I L M, .m2T F I L O, .m3T F I L O, .m2F F I L Q, .m3F F I L Q,
  .m2T F I M O, .m1F F I O Q, .m2F F J K L, .m3F F J K L, .m2T F J K M, .m3T F J K M, .m2T F J K O, .m3T F J K O,
  .m3T F J M R, .m3F F J O R, .m1F F K L M, .m3T F K L Q, .m2F F K Q R, .m2T F L M O, .m2T F L M Q, .m3F F L M S,
  .m3F F L Q S, .m1F F M O Q, .m3T F O Q R, .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m1T G I J O
]
private def sp10 : List (OrigSpec) := [
  .m2T G I J O, .m3T G I J O, .m1T G I J Q, .m1F G I K L, .m2F G I K L, .m3F G I K L, .m1F G I K M, .m1T G I K M,
  .m2T G I K M, .m3F G I K M, .m2F G I K Q, .m2T G I K Q, .m3F G I K Q, .m3T G I K Q, .m1F G I L M, .m1T G I L M,
  .m2F G I L M, .m3F G I L M, .m2T G I L O, .m3T G I L O, .m1F G I L Q, .m3F G I L Q, .m2F G I L S, .m3F G I L S,
  .m2T G I M O, .m2F G I S T, .m2F G J K L, .m3F G J K L, .m2T G J K M, .m3T G J K M, .m1F G J K O, .m2T G J K O
]
private def sp11 : List (OrigSpec) := [
  .m3T G J K O, .m1T G J K Q, .m2T G J M O, .m1F G J O Q, .m2T G K L M, .m3T G K L M, .m3F G K M Q, .m3F G K O Q,
  .m2F G K Q S, .m3F G K Q S, .m3F G K Q T, .m2F G K S T, .m2T G L M O, .m3F G L R T, .m2F G L S T, .m3F G L S T,
  .m2F G M Q R, .m2F G M S T, .m3T G O Q R, .m2F I J K L, .m3F I J K L, .m1F I J K O, .m1F I J K Q, .m1F I J L Q,
  .m2T I K L M, .m3T I K L M, .m1F I K L Q, .m2T I K L Q, .m1F I K L S, .m1F I K M Q, .m2F I K M Q, .m2T I K M Q
]
private def sp12 : List (OrigSpec) := [
  .m3F I K M Q, .m3T I K M Q, .m1F I K M R, .m2F I K M S, .m3F I K M S, .m1F I K O Q, .m3F I K O Q, .m1F I K Q R,
  .m2F I K Q R, .m2F I K Q S, .m3F I K Q S, .m2F I K Q T, .m3F I K Q T, .m2F I K R S, .m3F I K R S, .m3F I K R T,
  .m2F I K S T, .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1T I L M Q, .m2T I L M Q, .m3F I L M Q, .m3T I L M Q,
  .m3T I L M R, .m3F I L M S, .m3T I L O R, .m1F I L R S, .m1F I M O Q, .m3F I M O Q, .m2F I M Q R, .m3F I M Q R
]
private def sp13 : List (OrigSpec) := [
  .m3T I O Q R, .m2F I Q R S, .m3F I Q R T, .m1F J K L M, .m1F J K L O, .m1F J K L Q, .m1T J K M Q, .m3T J K M Q,
  .m1T J K M R, .m3T J K M R, .m1T J K Q R, .m2T J K Q R, .m3T J K Q R, .m1T J L M Q, .m3T J L M Q, .m2T J L M R,
  .m3T J L M R, .m3T J L M T, .m2T J L Q R, .m3T J L Q R, .m2T J L S T, .m1F J M O Q, .m1F J M O R, .m2F J M Q R,
  .m1T J O Q R, .m2F J O Q R, .m3T J O Q R, .m3T J O Q S, .m3T J O R S, .m2T K L M O, .m1T K L M Q, .m2T K L M Q
]
private def sp14 : List (OrigSpec) := [
  .m3T K L M Q, .m1T K L M R, .m2T K L M R, .m3T K L M R, .m2T K L Q R, .m2T K L R S, .m1F K M O Q, .m1F K M O R,
  .m1F K M O T, .m1F K M Q R, .m1T K M Q R, .m2F K M Q R, .m3F K M Q R, .m2F K M Q T, .m1F K M R T, .m3F K M R T,
  .m2F K M S T, .m3T K O Q S, .m2T K O R S, .m1F K O R T, .m2F K Q R S, .m1T K Q R T, .m3F K Q R T, .m3T K Q R T,
  .m2F K Q S T, .m2T K R S T, .m3T K R S T, .m1F L M O Q, .m1F L M O R, .m1T L M Q R, .m2F L M Q R, .m3F L M Q R
]
private def sp15 : List (OrigSpec) := [
  .m1F L M Q S, .m1T L M Q S, .m2F L M Q T, .m3F L M Q T, .m2F L M R S, .m2F L M S T, .m2F L O Q R, .m2F L Q R S,
  .m3F L Q R S, .m3F L Q R T, .m2F L Q S T, .m3F L Q S T, .m3T L Q S T, .m2T L R S T, .m3T L R S T, .m3T M O Q R,
  .m2F M Q R S, .m3F M Q R S, .m2F M Q R T, .m3F M Q R T, .m2F M Q S T, .m2T M R S T, .m3T M R S T, .m2F O Q R S,
  .m3F O Q R S, .m1F Q R S T, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F O, .k5 A B D G J, .k5 A B D G M
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D G O, .k5 A B D I J, .k5 A B D I M, .k5 A B D J O, .k5 A B D L M, .k5 A B D M O, .k5 A B E F G, .k5 A B E F J,
  .k5 A B E G J, .k5 A B E G O, .k5 A B E I J, .k5 A B E J O, .k5 A B E K O, .k5 A B F G J, .k5 A B F G O, .k5 A B F I J,
  .k5 A B F J O, .k5 A B G I J, .k5 A B I L O, .k5 A D E F G, .k5 A D E F I, .k5 A D E F J, .k5 A D E G J, .k5 A D E I J,
  .k5 A D E J O, .k5 A D E K Q, .k5 A D F G O, .k5 A D F I J, .k5 A D F J O, .k5 A D G I J, .k5 A D G J O, .k5 A D G K Q
]
private def sp17 : List (OrigSpec) := [
  .k5 A D I J O, .k5 A E F G J, .k5 A E F G O, .k5 A E F I J, .k5 A E F J O, .k5 A E G I J, .k5 A E G J O, .k5 A E I L O,
  .k5 A F G I J, .k5 A F G J O, .k5 A F G K O, .k5 A F G L M, .k5 A F G M O, .k5 A G I J O, .k5 A I K M Q, .k5 A J K M O,
  .k5 A J K M Q, .k5 A J K M R, .k5 B D F G J, .k5 B D F I J, .k5 B D F J O, .k5 B D F L O, .k5 B D F M O, .k5 B D G I J,
  .k5 B D G J O, .k5 B D G K Q, .k5 B D I J O, .k5 B D I K O, .k5 B D J O T, .k5 B E F G J, .k5 B E F G O, .k5 B E F I J
]
private def sp18 : List (OrigSpec) := [
  .k5 B E F I K, .k5 B E G I J, .k5 B E G J O, .k5 B E G K M, .k5 B E G K O, .k5 B E G L M, .k5 B E J K M, .k5 B F G I J,
  .k5 B F G J O, .k5 B F G K O, .k5 B F I J O, .k5 B F I K M, .k5 B F I L O, .k5 B G I J O, .k5 B G I K Q, .k5 B G I L O,
  .k5 B I L M R, .k5 B J K M Q, .k5 D E F G I, .k5 D E F G J, .k5 D E F G K, .k5 D E F G L, .k5 D E F G O, .k5 D E F I J,
  .k5 D E F I K, .k5 D E F I L, .k5 D E F I M, .k5 D E F I O, .k5 D E F J M, .k5 D E F J O, .k5 D E F K M, .k5 D E F K O
]
private def sp19 : List (OrigSpec) := [
  .k5 D E F K Q, .k5 D E F K R, .k5 D E F L M, .k5 D E F L O, .k5 D E F L Q, .k5 D E F M O, .k5 D E F M Q, .k5 D E G I J,
  .k5 D E G I K, .k5 D E G J O, .k5 D E G K M, .k5 D E G K O, .k5 D E G L M, .k5 D E G L O, .k5 D E G M O, .k5 D E G M Q,
  .k5 D E I J O, .k5 D E I K M, .k5 D E I K O, .k5 D E I K Q, .k5 D E I L M, .k5 D E I L O, .k5 D E I M O, .k5 D E I M Q,
  .k5 D E J K M, .k5 D E J O S, .k5 D E J O T, .k5 D E K M O, .k5 D E K M Q, .k5 D E K Q R, .k5 D E L M Q, .k5 D F G I J
]
private def sp20 : List (OrigSpec) := [
  .k5 D F G I K, .k5 D F G I M, .k5 D F G J O, .k5 D F G K O, .k5 D F G L M, .k5 D F G L O, .k5 D F G M O, .k5 D F I J O,
  .k5 D F I K M, .k5 D F I K O, .k5 D F I L O, .k5 D F I M O, .k5 D F I M Q, .k5 D F J K M, .k5 D F J K O, .k5 D F J M O,
  .k5 D F J M Q, .k5 D F J O T, .k5 D F J Q R, .k5 D F J S T, .k5 D F K M Q, .k5 D G I J O, .k5 D G I K O, .k5 D G I K Q,
  .k5 D G I K S, .k5 D G I L M, .k5 D G I L O, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R, .k5 D G J K M, .k5 D G J K O
]
private def sp21 : List (OrigSpec) := [
  .k5 D G J L O, .k5 D G J O Q, .k5 D G J O R, .k5 D G J O T, .k5 D G J Q R, .k5 D G K M Q, .k5 D G K M R, .k5 D G K O T,
  .k5 D G K Q R, .k5 D G O Q S, .k5 D I K M O, .k5 D I K M Q, .k5 D I K S T, .k5 D I L M Q, .k5 D J K M O, .k5 D J K M Q,
  .k5 D J K M R, .k5 D J K Q R, .k5 D J O Q S, .k5 D J O R S, .k5 D O Q S T, .k5 D O R S T, .k5 E F G I J, .k5 E F G I K,
  .k5 E F G J O, .k5 E F G K O, .k5 E F G L M, .k5 E F G L O, .k5 E F G M O, .k5 E F I J O, .k5 E F I K M, .k5 E F I K O
]
private def sp22 : List (OrigSpec) := [
  .k5 E F I K Q, .k5 E F I K R, .k5 E F I L M, .k5 E F I L O, .k5 E F I M O, .k5 E F I M Q, .k5 E F J K M, .k5 E F K M O,
  .k5 E F K M Q, .k5 E F K Q R, .k5 E F L M O, .k5 E F L M Q, .k5 E F L S T, .k5 E G I J O, .k5 E G I J Q, .k5 E G I K M,
  .k5 E G I K O, .k5 E G I K Q, .k5 E G I K R, .k5 E G I K T, .k5 E G I L M, .k5 E G I L O, .k5 E G I M O, .k5 E G I M Q,
  .k5 E G J K M, .k5 E G K M Q, .k5 E G K M R, .k5 E G K Q R, .k5 E G M Q R, .k5 E I K M Q, .k5 E I K Q R, .k5 E I L M O
]
private def sp23 : List (OrigSpec) := [
  .k5 E I L M R, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M R, .k5 E J K Q R, .k5 E J L M O, .k5 E J L M Q, .k5 E K L M Q,
  .k5 E L M Q R, .k5 E O Q S T, .k5 E O R S T, .k5 F G I J M, .k5 F G I J O, .k5 F G I K M, .k5 F G I K O, .k5 F G I K Q,
  .k5 F G I K R, .k5 F G I K S, .k5 F G I L M, .k5 F G I L O, .k5 F G I L Q, .k5 F G I M Q, .k5 F G I M R, .k5 F G J K M,
  .k5 F G J K O, .k5 F G J L O, .k5 F G J O Q, .k5 F G J O T, .k5 F G J Q R, .k5 F G K M O, .k5 F G K M Q, .k5 F G K Q R
]
private def sp24 : List (OrigSpec) := [
  .k5 F G L M O, .k5 F G L M Q, .k5 F G L Q R, .k5 F G L S T, .k5 F I J Q R, .k5 F I K M Q, .k5 F I K M R, .k5 F I K Q R,
  .k5 F I L M O, .k5 F I L M Q, .k5 F I L M R, .k5 F I L M T, .k5 F I L O Q, .k5 F I L Q R, .k5 F I L Q T, .k5 F I L S T,
  .k5 F J K M O, .k5 F J K M Q, .k5 F J K M R, .k5 F J K M T, .k5 F J L M O, .k5 F J O Q S, .k5 F J O R S, .k5 F K L M Q,
  .k5 F K L M R, .k5 F K L M S, .k5 F K O Q S, .k5 F O Q S T, .k5 F O R S T, .k5 G I J O Q, .k5 G I J Q R, .k5 G I K L M
]
private def sp25 : List (OrigSpec) := [
  .k5 G I K M O, .k5 G I K M Q, .k5 G I K M R, .k5 G I K M S, .k5 G I K Q R, .k5 G I K R T, .k5 G I L M O, .k5 G I L M Q,
  .k5 G I L M R, .k5 G I L O R, .k5 G I L Q R, .k5 G I L R T, .k5 G I L S T, .k5 G I M Q R, .k5 G I O Q S, .k5 G J K M O,
  .k5 G J K M Q, .k5 G J K M R, .k5 G J K M T, .k5 G J K Q R, .k5 G J L M O, .k5 G J O Q S, .k5 G J O R S, .k5 G J Q S T,
  .k5 G K L M Q, .k5 G K O Q S, .k5 G O Q S T, .k5 G O R S T, .k5 I K L M Q, .k5 I K M S T, .k5 I K Q R T, .k5 I L O Q S
]
private def sp26 : List (OrigSpec) := [
  .k5 I L O R S, .k5 I O Q S T, .k5 I O R S T, .k5 J K M Q R, .k5 J K M Q T, .k5 J K M S T, .k5 J K O Q S, .k5 J K O R S,
  .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J L M S T, .k5 J L Q S T, .k5 J L R S T, .k5 J O Q S T, .k5 J O R S T,
  .k5 K L M Q R, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M S T, .k5 K L Q R T, .k5 K L Q S T, .k5 K L R S T, .k5 M O Q S T,
  .k5 M O R S T, .k6 A B D E F G, .k6 A B D E F I, .k6 A B D E F J, .k6 A B D E F L, .k6 A B D E F M, .k6 A B D E F S, .k6 A B D E G I
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D E G K, .k6 A B D E G L, .k6 A B D E G M, .k6 A B D E G Q, .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I L, .k6 A B D E I S,
  .k6 A B D E I T, .k6 A B D E K L, .k6 A B D E L M, .k6 A B D E L Q, .k6 A B D E L S, .k6 A B D E L T, .k6 A B D E M Q, .k6 A B D E M S,
  .k6 A B D F G I, .k6 A B D F I L, .k6 A B D F K L, .k6 A B D F L S, .k6 A B D G I K, .k6 A B D G I L, .k6 A B D G I S, .k6 A B D G J K,
  .k6 A B D G K L, .k6 A B D I K L, .k6 A B D J K L, .k6 A B E F I L, .k6 A B E F K L, .k6 A B E F L M, .k6 A B E F L S, .k6 A B E F L T
]
private def sp28 : List (OrigSpec) := [
  .k6 A B E G I S, .k6 A B E G L M, .k6 A B E G L T, .k6 A B E I K L, .k6 A B E I L M, .k6 A B E I L S, .k6 A B E L M Q, .k6 A B E L M S,
  .k6 A B E L Q R, .k6 A B E L S T, .k6 A B E M S T, .k6 A B F I K L, .k6 A B F I L M, .k6 A B F I L S, .k6 A B F I L T, .k6 A B F L M S,
  .k6 A B F L Q R, .k6 A B F M S T, .k6 A B G I L M, .k6 A B G I L S, .k6 A B G L Q R, .k6 A B G L R S, .k6 A B G L S T, .k6 A B G M Q R,
  .k6 A B G M S T, .k6 A B I L S T, .k6 A B I M R S, .k6 A B I M S T, .k6 A B L M O Q, .k6 A B L M S T, .k6 A B L Q R S, .k6 A B M Q R S
]
private def sp29 : List (OrigSpec) := [
  .k6 A D E F G I, .k6 A D E F G L, .k6 A D E F I L, .k6 A D E F J L, .k6 A D E F K L, .k6 A D E F L S, .k6 A D E F S T, .k6 A D E G I L,
  .k6 A D E G I S, .k6 A D E G I T, .k6 A D E G K L, .k6 A D E G L M, .k6 A D E G L S, .k6 A D E G S T, .k6 A D E I K L, .k6 A D E I L M,
  .k6 A D E J K L, .k6 A D E L M S, .k6 A D E L S T, .k6 A D E M Q R, .k6 A D E M S T, .k6 A D F G I L, .k6 A D F I L S, .k6 A D F J K L,
  .k6 A D F L M S, .k6 A D G I K L, .k6 A D G I L M, .k6 A D G I L S, .k6 A D G L Q S, .k6 A E F G I M, .k6 A E F I L M, .k6 A E F I L S
]
private def sp30 : List (OrigSpec) := [
  .k6 A E F I L T, .k6 A E F J K L, .k6 A E F L R T, .k6 A E F L S T, .k6 A E F M S T, .k6 A E F Q R S, .k6 A E G I L M, .k6 A E G I L S,
  .k6 A E G I R S, .k6 A E G J K L, .k6 A E G K L S, .k6 A E G L Q S, .k6 A E G L S T, .k6 A E I J K L, .k6 A E I K L S, .k6 A E I L M S,
  .k6 A E I L R S, .k6 A E I L S T, .k6 A E I M S T, .k6 A E L Q R S, .k6 A E M Q R S, .k6 A F G I L M, .k6 A F G I L S, .k6 A F G I L T,
  .k6 A F G I S T, .k6 A F G J K L, .k6 A F G L S T, .k6 A F I J K L, .k6 A F I K L S, .k6 A F I L M S, .k6 A F I L Q S, .k6 A F I L R S
]
private def sp31 : List (OrigSpec) := [
  .k6 A F L Q R S, .k6 A F M Q R S, .k6 A G I L R S, .k6 A G I L S T, .k6 A G K M S T, .k6 A G L Q R S, .k6 A I J K L S, .k6 A I M Q R S,
  .k6 A J K L R S, .k6 A L M Q R S, .k6 B D E F G I, .k6 B D E F G L, .k6 B D E F G M, .k6 B D E F G S, .k6 B D E F I L, .k6 B D E F I M,
  .k6 B D E F I Q, .k6 B D E F I S, .k6 B D E F J L, .k6 B D E F K L, .k6 B D E F L M, .k6 B D E F L Q, .k6 B D E F L S, .k6 B D E F L T,
  .k6 B D E F M S, .k6 B D E F O R, .k6 B D E F S T, .k6 B D E G I K, .k6 B D E G I L, .k6 B D E G I M, .k6 B D E G I S, .k6 B D E G I T
]
private def sp32 : List (OrigSpec) := [
  .k6 B D E G K L, .k6 B D E G K Q, .k6 B D E G L M, .k6 B D E G L S, .k6 B D E G M S, .k6 B D E G O R, .k6 B D E G Q S, .k6 B D E G S T,
  .k6 B D E I K L, .k6 B D E I L M, .k6 B D E I L Q, .k6 B D E I L S, .k6 B D E I L T, .k6 B D E I O R, .k6 B D E I R S, .k6 B D E I S T,
  .k6 B D E J K L, .k6 B D E K M R, .k6 B D E K Q S, .k6 B D E L M R, .k6 B D E L M S, .k6 B D E L O Q, .k6 B D E L Q R, .k6 B D E L Q S,
  .k6 B D E L R S, .k6 B D E L S T, .k6 B D E M S T, .k6 B D E Q S T, .k6 B D F G I L, .k6 B D F G I M, .k6 B D F G I S, .k6 B D F G K L
]
private def sp33 : List (OrigSpec) := [
  .k6 B D F G L M, .k6 B D F G L S, .k6 B D F I K L, .k6 B D F I L M, .k6 B D F I L Q, .k6 B D F I L S, .k6 B D F J K L, .k6 B D F K L S,
  .k6 B D F L S T, .k6 B D G I K L, .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I S T, .k6 B D G J K L, .k6 B D G K L S, .k6 B D G L M S,
  .k6 B D G L S T, .k6 B D I J K L, .k6 B D I K L S, .k6 B D I L M S, .k6 B D I L Q S, .k6 B D I L R S, .k6 B D I L S T, .k6 B D I Q R S,
  .k6 B D J K L S, .k6 B D L M Q R, .k6 B D L M S T, .k6 B D L Q R S, .k6 B D M Q R S, .k6 B E F G I S, .k6 B E F I L M, .k6 B E F I L S
]
private def sp34 : List (OrigSpec) := [
  .k6 B E F J K L, .k6 B E F K L S, .k6 B E F L Q R, .k6 B E F L S T, .k6 B E G I L M, .k6 B E G I L S, .k6 B E G J K L, .k6 B E I J K L,
  .k6 B E I K L S, .k6 B E I K Q S, .k6 B E I L Q S, .k6 B E I L S T, .k6 B E J K L S, .k6 B E K M R S, .k6 B E K Q R S, .k6 B E L M O R,
  .k6 B E L M Q R, .k6 B E L M S T, .k6 B E L Q R S, .k6 B E M Q R S, .k6 B F G I L M, .k6 B F G I L S, .k6 B F G J K L, .k6 B F G L S T,
  .k6 B F I J K L, .k6 B F I K L S, .k6 B F I K Q S, .k6 B F I L M O, .k6 B F I L M Q, .k6 B F I L M R, .k6 B F I L M S, .k6 B F I L Q S
]
private def sp35 : List (OrigSpec) := [
  .k6 B F I L R S, .k6 B F I L S T, .k6 B F I Q R S, .k6 B F L Q R S, .k6 B F L Q S T, .k6 B F M Q R S, .k6 B G I K L S, .k6 B G I L M S,
  .k6 B G I L Q S, .k6 B G I L R S, .k6 B G I L S T, .k6 B G I Q R S, .k6 B G L Q R S, .k6 B G M Q R S, .k6 B I J K L S, .k6 B I K Q R S,
  .k6 B I L Q R S, .k6 B I L Q R T, .k6 B I M Q R S, .k6 B K M Q R S, .k6 B L M Q R S, .k6 D E F I L M, .k6 D E F J K L, .k6 D E F L S T,
  .k6 D F G I K L, .k6 D F G I L M, .k6 D F G J K L, .k6 D F I L R S, .k6 D F J K L R, .k6 D F J K L S, .k6 D F L Q R S, .k6 D G I K Q S
]
private def sp36 : List (OrigSpec) := [
  .k6 D G I K Q T, .k6 D G I L Q S, .k6 D G I L S T, .k6 D G I Q R S, .k6 D G J K L S, .k6 D G J Q R S, .k6 D G M Q R S, .k6 D I J K L S,
  .k6 D I L Q R S, .k6 D I M Q R S, .k6 D J K L R S, .k6 D L M Q R S, .k6 E F G I K L, .k6 E F G I L M, .k6 E F G I L Q, .k6 E F G I L S,
  .k6 E F G I M S, .k6 E F G I O R, .k6 E F G I Q S, .k6 E F G I S T, .k6 E F G J K L, .k6 E F G L S T, .k6 E F G Q R S, .k6 E F I J K L,
  .k6 E F I K L S, .k6 E F I L M R, .k6 E F I L M S, .k6 E F I L Q S, .k6 E F I L R S, .k6 E F I L S T, .k6 E F I Q R S, .k6 E F J K L Q
]
private def sp37 : List (OrigSpec) := [
  .k6 E F J K L R, .k6 E F J K L S, .k6 E F J K R S, .k6 E F J L R S, .k6 E F K Q R S, .k6 E F L M S T, .k6 E F L Q R S, .k6 E F M Q R S,
  .k6 E G I K L S, .k6 E G I K Q T, .k6 E G I L M S, .k6 E G I L M T, .k6 E G I L Q S, .k6 E G I L R S, .k6 E G I L S T, .k6 E G I Q R S,
  .k6 E G J K L S, .k6 E G K M R S, .k6 E G K M S T, .k6 E G K Q R S, .k6 E G L M O R, .k6 E G L M Q R, .k6 E G L Q R S, .k6 E G M Q R S,
  .k6 E I J K L S, .k6 E I K M S T, .k6 E I K Q R S, .k6 E I L M R S, .k6 E I L M S T, .k6 E I L Q R S, .k6 E I L Q R T, .k6 E I M Q R S
]
private def sp38 : List (OrigSpec) := [
  .k6 E K M Q R S, .k6 E L M Q R S, .k6 F G I K L S, .k6 F G I L M O, .k6 F G I L M S, .k6 F G I L Q S, .k6 F G I L R S, .k6 F G I L S T,
  .k6 F G I Q R S, .k6 F G J K L S, .k6 F G J K Q T, .k6 F G J K R S, .k6 F G J K R T, .k6 F G K M R S, .k6 F G K M S T, .k6 F G L Q R S,
  .k6 F G M Q R S, .k6 F I J K L S, .k6 F I K Q R S, .k6 F I L M Q R, .k6 F I L M S T, .k6 F I L Q R S, .k6 F I M Q R S, .k6 F J K L R S,
  .k6 F J M Q R S, .k6 F K M Q R S, .k6 F L M Q R S, .k6 G I K M R S, .k6 G I K M S T, .k6 G I K Q R S, .k6 G I L M R S, .k6 G I L M S T
]
private def sp39 : List (OrigSpec) := [
  .k6 G I L Q R S, .k6 G I M Q R S, .k6 G J K L R T, .k6 G J M Q R S, .k6 G K M Q R S, .k6 G L M Q R S, .k6 I J K L Q R, .k6 I J K L R T,
  .k6 I J K L S T, .k6 I J K Q R S, .k6 I J M Q R S, .k6 I K M Q R S, .k6 I L M Q R S, .j44 A F B D D E, .j35 A F B B D E, .j44 A G B E D F,
  .j44 A G B F D E, .j44 A G E F B D, .j35 A G B D E F, .j35 A G E B D F, .j35 A G F B D E, .j44 A I B D F G, .j44 A I B E D G, .j44 A I D E F G,
  .j44 A I E F B D, .j44 A I E F D G, .j35 A I B D E G, .j35 A I B D F G, .j35 A I E B D F, .j35 A I E B D G, .j35 A I E D F G, .j35 A I F B D E
]
private def sp40 : List (OrigSpec) := [
  .j35 A I F B D G, .j35 A I F D E G, .j35 A I G B D E, .j35 A I G D E F, .j44 A J B D F G, .j44 A J E I D F, .j44 A J F I B E, .j35 A J I B D E,
  .j44 A K B E D G, .j44 A K B I D E, .j44 A K D E F G, .j44 A K D E G I, .j44 A K E I D G, .j44 A L B D F I, .j44 A L B D J K, .j44 A L B F J K,
  .j44 A L B G J K, .j44 A L D E J K, .j44 A L E F J K, .j35 A L B D E K, .j35 A L B D G I, .j35 A L B F G I, .j35 A L B F G K, .j35 A L B G I K,
  .j35 A L E B D G, .j44 A M B L D E, .j44 A M E L D G, .j35 A M B B G L, .j35 A M B D E G, .j35 A M B D E L, .j35 A M B D G L, .j35 A M B E F G
]
private def sp41 : List (OrigSpec) := [
  .j35 A M B E F L, .j35 A M B E G L, .j35 A M E B F I, .j35 A M E D F G, .j35 A M F B F L, .j35 A M I E G L, .j35 A M L B D E, .j35 A M L B D G,
  .j35 A M L B E F, .j35 A M L B E G, .j35 A M L B E I, .j35 A M L B E K, .j35 A M L B F I, .j35 A M L B F K, .j35 A M L B G I, .j35 A M L D E G,
  .j35 A M L D E I, .j35 A M L D F K, .j35 A M L D G I, .j35 A M L E F I, .j35 A M L E F K, .j35 A M L E G I, .j35 A M L E G K, .j35 A M L E I K,
  .j35 A M L F G I, .j35 A M L F G K, .j35 A M L F I K, .j35 A M L G I K, .j44 B I E F D G, .j35 B I E D F G, .j35 B I F D E G, .j35 B I G D E F
]
private def sp42 : List (OrigSpec) := [
  .j44 B J E F D G, .j44 B J E I F G, .j44 B J F I D E, .j44 B J F I D G, .j44 B J G I D E, .j44 B J G I D F, .j35 B J I D E F, .j35 B J I D E G,
  .j35 B J I D F G, .j44 B K E F D G, .j44 B K E F D J, .j44 B K E G D J, .j44 B K E I D J, .j44 B K F G D E, .j44 B K F G D J, .j44 B K F I D E,
  .j44 B K F I D J, .j44 B K G I D E, .j44 B K G I D J, .j44 B L E F J K, .j35 B L D D E F, .j35 B L E D F K, .j35 B L E D G K, .j35 B L E D J K,
  .j35 B L E F J K, .j35 B L E G I K, .j35 B L F D G I, .j35 B L F D J K, .j35 B L G D E F, .j35 B L G D E K, .j35 B L G D J K, .j35 B L I D E J
]
private def sp43 : List (OrigSpec) := [
  .j35 B L I D E K, .j35 B L I D J K, .j44 B M E L D I, .j44 B M G L D E, .j44 B M G L D I, .j44 B M I L D E, .j44 B M I L D G, .j35 B M D D E L,
  .j35 B M E D F I, .j35 B M E D G I, .j35 B M E D I L, .j35 B M E F G I, .j35 B M E F G L, .j35 B M E F I L, .j35 B M F D G I, .j35 B M F D I L,
  .j35 B M F G I L, .j35 B M G D F I, .j35 B M G D I L, .j35 B M G E F I, .j35 B M G G I L, .j35 B M I D F G, .j35 B M I D G L, .j35 B M K D E F,
  .j35 B M L D E F, .j35 B M L D E G, .j35 B M L D E I, .j35 B M L D E K, .j35 B M L D E L, .j35 B M L D F G, .j35 B M L D F I, .j35 B M L D F K
]
private def sp44 : List (OrigSpec) := [
  .j35 B M L D G I, .j35 B M L D G K, .j35 B M L D I K, .j35 B M L E F I, .j35 B M L E F K, .j35 B M L E G I, .j35 B M L E I K, .j35 B M L F G I,
  .j35 B M L F I K, .j35 B M L G I K, .j44 B O I L D G, .j44 B Q E M I L, .j44 B Q L M D O, .j44 B Q L M F L, .j44 B Q L M I L, .j35 B Q L D E O,
  .j35 B Q L D F K, .j35 B Q L D F O, .j35 B Q L D I K, .j35 B Q M D E L, .j35 B Q M D E O, .j35 B Q M D F K, .j35 B Q M D F L, .j35 B Q M D F O,
  .j35 B Q M D G L, .j35 B Q M D I K, .j35 B Q M D I L, .j35 B Q M E F K, .j35 B Q M E F L, .j35 B Q M F G L, .j35 B Q M G I L, .j44 B R L M M Q
]
private def sp45 : List (OrigSpec) := [
  .j44 D J E I F G, .j44 D K E F F J, .j44 D K E F G I, .j44 D K E F G J, .j44 D K E G F J, .j44 D K E I F G, .j44 D K E I F J, .j44 D K E I G J,
  .j44 D K F I G J, .j44 D K G I F J, .j44 D L E F F I, .j44 D L E F J K, .j44 D L E G J K, .j44 D L G I J K, .j35 D L E F G I, .j35 D L E F G K,
  .j35 D L E F I K, .j35 D L E F J K, .j35 D L E G I K, .j35 D L E G J K, .j35 D L E I J K, .j35 D L F G I K, .j35 D L F I J K, .j35 D L G F J K,
  .j35 D L I F J K, .j35 D L I G J K, .j44 D M E K G I, .j44 D M E L F G, .j44 D M E L G I, .j44 D M F L G I, .j44 D M I L G K, .j44 D M J K E L
]
private def sp46 : List (OrigSpec) := [
  .j35 D M E F G I, .j35 D M E F I L, .j35 D M E G I K, .j35 D M E G I L, .j35 D M L F G I, .j35 D M L F G K, .j44 D O G J F G, .j44 D O I L F J,
  .j44 D Q E F G O, .j44 D Q E K F J, .j44 D Q E K F O, .j44 D Q E K G J, .j44 D Q E K G O, .j44 D Q E K I J, .j44 D Q E K J O, .j44 D Q E L F K,
  .j44 D Q E L J O, .j44 D Q E M F L, .j44 D Q E M G J, .j44 D Q E M I J, .j44 D Q E M I K, .j44 D Q E M J O, .j44 D Q F G J O, .j44 D Q F I J O,
  .j44 D Q F K E O, .j44 D Q F K G O, .j44 D Q F K J O, .j44 D Q F M J O, .j44 D Q G I F O, .j44 D Q G I J O, .j44 D Q G K F O, .j44 D Q G K J O
]
private def sp47 : List (OrigSpec) := [
  .j44 D Q G L J O, .j44 D Q G M J O, .j44 D Q I K F O, .j44 D Q I K G O, .j44 D Q I L J O, .j44 D Q I M J O, .j44 D Q J K F O, .j44 D Q L M F O,
  .j35 D Q E G I L, .j35 D Q I G J O, .j35 D Q L F J O, .j35 D Q L G I O, .j35 D Q L G J O, .j35 D Q L I J O, .j35 D Q M F I L, .j44 D R F K G O,
  .j44 D R F L J O, .j44 D R G I J O, .j44 D R G L J O, .j44 D R I K F O, .j44 D R I K G O, .j44 D R I K J O, .j44 D R I L J O, .j44 E K F I G J,
  .j44 E K G I F J, .j44 E L F G F I, .j44 E L F G J K, .j44 E L F I J K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L G F I K, .j35 E L G F J K
]
private def sp48 : List (OrigSpec) := [
  .j35 E L I F G J, .j35 E L I F G K, .j35 E L I F J K, .j35 E L I G J K, .j44 E M F L G I, .j44 E M F L I K, .j44 E M G K F J, .j44 E M G L F I,
  .j44 E M G L I K, .j44 E M I K F G, .j44 E M I L F G, .j44 E M I L G I, .j44 E M I L G K, .j44 E M J K F I, .j44 E M J K G I, .j35 E M F G I L,
  .j35 E M G F I K, .j35 E M G F I L, .j35 E M I F G L, .j35 E M L F G I, .j35 E M L F G K, .j35 E M L F I K, .j35 E M L F I L, .j35 E M L G I K,
  .j35 E M L G I L, .j44 E Q F I J O, .j44 E Q F I K O, .j44 E Q F K G J, .j44 E Q F K G O, .j44 E Q F L J O, .j44 E Q F M G J, .j44 E Q F M G L
]
private def sp49 : List (OrigSpec) := [
  .j44 E Q F M G O, .j44 E Q F M I J, .j44 E Q F M I K, .j44 E Q F M J O, .j44 E Q G I K O, .j44 E Q G K F J, .j44 E Q G L J O, .j44 E Q G M F J,
  .j44 E Q G M F L, .j44 E Q G M F O, .j44 E Q G M J O, .j44 E Q I K F J, .j44 E Q I K G J, .j44 E Q I K G O, .j44 E Q I K J O, .j44 E Q I L J O,
  .j44 E Q I M F J, .j44 E Q I M F O, .j44 E Q I M G J, .j44 E Q I M J O, .j44 E Q K M F O, .j44 E Q K M G O, .j44 E Q K M J O, .j44 E Q L M F I,
  .j44 E Q L M F J, .j44 E Q L M F L, .j44 E Q L M F O, .j44 E Q L M G I, .j44 E Q L M G J, .j44 E Q L M G O, .j44 E Q L M I J, .j44 E Q L M I L
]
private def sp50 : List (OrigSpec) := [
  .j44 E Q L M J O, .j35 E Q G F G O, .j35 E Q G F I L, .j35 E Q L F I K, .j35 E Q L F I O, .j35 E Q L G I K, .j35 E Q L G I O, .j35 E Q L G J O,
  .j35 E Q L I J O, .j35 E Q L I K O, .j35 E Q M F G L, .j35 E Q M F I K, .j35 E Q M F I L, .j35 E Q M G I K, .j35 E Q M G I L, .j35 E Q M I K O,
  .j44 E R I K G O, .j44 E R K M J O, .j44 E R K Q F O, .j44 E R L Q F O, .j44 E R L Q G O, .j35 E R L F J O, .j35 E R L I J O, .j44 E S F L K Q,
  .j44 E S L M F J, .j44 E S L M I L, .j44 E S L Q G L, .j44 E S L Q I L, .j35 E S F G I L, .j35 E S F G I M, .j35 E S F I L M, .j35 E S F I L R
]
private def sp51 : List (OrigSpec) := [
  .j35 E S F J K L, .j35 E S F K M R, .j35 E S G F I L, .j35 E S G F K L, .j35 E S G F L Q, .j35 E S G F L R, .j35 E S G I L R, .j35 E S G J K L,
  .j35 E S G K M R, .j35 E S G K Q R, .j35 E S G M Q R, .j35 E S I F G I, .j35 E S I F L M, .j35 E S I G L R, .j35 E S I J K L, .j35 E S I M Q R,
  .j35 E S L F I L, .j35 E S L F J Q, .j35 E S L F K M, .j35 E S L F K R, .j35 E S L G I M, .j35 E S L G I R, .j35 E S L G K M, .j35 E S L G K Q,
  .j35 E S L G K R, .j35 E S L I K M, .j35 E S L I K Q, .j35 E S L I K R, .j35 E S L I L R, .j35 E S L K M R, .j35 E S L K Q R, .j35 E S L M Q R
]
private def sp52 : List (OrigSpec) := [
  .j35 E S M F I L, .j35 E S M F K Q, .j35 E S M G I R, .j35 E S M G K Q, .j35 E S M G L R, .j35 E S M I K Q, .j35 E S M I L R, .j35 E S Q G I L,
  .j44 E T G I I S, .j44 E T G K K S, .j44 E T G L K Q, .j44 E T G M M S, .j44 E T I L K Q, .j35 E T G F G L, .j35 E T G I L S, .j35 E T I G I S,
  .j35 E T L G I Q, .j35 E T L G K Q, .j35 E T L I K Q, .j35 E T L K M S, .j44 F L G I J K, .j35 F L I G J K, .j44 F M G I I L, .j44 F M G L G K,
  .j44 F M G L I K, .j44 F M I L G K, .j44 F M J K I L, .j44 F M K L I L, .j35 F M L G I K, .j35 F M L G I L, .j44 F O I L G I, .j44 F O I L G J
]
private def sp53 : List (OrigSpec) := [
  .j44 F O I L K M, .j44 F Q G I J K, .j44 F Q G I J O, .j44 F Q G K J O, .j44 F Q G L I K, .j44 F Q G L J K, .j44 F Q G L J O, .j44 F Q G M I K,
  .j44 F Q G M I L, .j44 F Q G M J O, .j44 F Q I K G J, .j44 F Q I K G O, .j44 F Q I K J O, .j44 F Q I L J O, .j44 F Q I L K O, .j44 F Q I M G J,
  .j44 F Q I M G L, .j44 F Q I M G O, .j44 F Q I M J O, .j44 F Q J K G O, .j44 F Q J M J O, .j44 F Q K M G J, .j44 F Q K M G O, .j44 F Q K M I J,
  .j44 F Q K M J O, .j44 F Q L M G O, .j44 F Q L M I J, .j44 F Q L M I L, .j44 F Q L M I O, .j44 F Q L M J O, .j35 F Q L G I K, .j35 F Q L G J O
]
private def sp54 : List (OrigSpec) := [
  .j35 F Q L G K O, .j35 F Q L I J O, .j35 F Q L I K O, .j35 F Q M G I K, .j35 F Q M G I L, .j35 F Q M G I O, .j35 F Q M G J O, .j35 F Q M I J O,
  .j35 F Q M I K O, .j44 F R G I J O, .j44 F R G K J O, .j44 F R G L J O, .j44 F R G M J O, .j44 F R I K G O, .j44 F R I K J O, .j44 F R I L J O,
  .j44 F R I Q J O, .j44 F R J Q G O, .j44 F R K M G O, .j44 F R K Q G O, .j44 F R L M G O, .j44 F R L Q G O, .j44 F R L Q J O, .j35 F R L I J O,
  .j44 F S G L K Q, .j44 F S L M K Q, .j44 F S L Q I L, .j35 F S G I K Q, .j35 F S G I L M, .j35 F S G I L Q, .j35 F S G I L R, .j35 F S G I Q R
]
private def sp55 : List (OrigSpec) := [
  .j35 F S G J K L, .j35 F S G K Q R, .j35 F S G L Q R, .j35 F S G M Q R, .j35 F S I G L M, .j35 F S I G L Q, .j35 F S I G L R, .j35 F S I J K L,
  .j35 F S I M Q R, .j35 F S L G K Q, .j35 F S L G L M, .j35 F S L I K M, .j35 F S L I K Q, .j35 F S L I K R, .j35 F S L I L M, .j35 F S L I L Q,
  .j35 F S L K M R, .j35 F S L K Q R, .j35 F S L M Q R, .j35 F S M G I R, .j35 F S M I L R, .j35 F T L G K Q, .j35 F T L I K Q, .j35 F T L K M S,
  .j35 F T S G L S, .j35 F T S I L R, .j44 G L I K J K, .j44 G M J K I L, .j44 G O I L K M, .j44 G Q I J J O, .j44 G Q I K J O, .j44 G Q I K K M
]
private def sp56 : List (OrigSpec) := [
  .j44 G Q I K K O, .j44 G Q I L J O, .j44 G Q I L K O, .j44 G Q I L M O, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q I M M O, .j44 G Q J K M O,
  .j44 G Q K M J O, .j44 G Q L M I K, .j44 G Q L M I L, .j44 G Q L M J O, .j35 G Q L I K O, .j44 G R I K J O, .j44 G R I L J K, .j44 G R I L J O,
  .j44 G R I L K Q, .j44 G R I L M Q, .j44 G R I M J O, .j44 G R I Q J O, .j44 G R K M J O, .j44 G R L M J O, .j44 G R L Q J O, .j44 G S I L K M,
  .j35 G S I J K L, .j35 G S I K M R, .j35 G S I K Q R, .j35 G S I L Q R, .j35 G S I M Q R, .j35 G S L I K M, .j35 G S L I K Q, .j35 G S L I K R
]
private def sp57 : List (OrigSpec) := [
  .j35 G S L J Q R, .j35 G S L K M R, .j35 G S L K Q R, .j35 G S L M Q R, .j35 G S M I L Q, .j35 G S M I L R, .j35 G S M L Q R, .j44 G T I K K Q,
  .j44 G T I K M Q, .j44 G T I L K Q, .j35 G T I K M S, .j35 G T L I K Q, .j35 G T S I L Q, .j35 G T S I L S, .j35 G T S K M R, .j35 I O L J K L,
  .j44 I Q K M J O, .j44 I Q L M J K, .j44 I Q L M J O, .j44 I Q L M K O, .j35 I Q M J K L, .j44 I R K M J O, .j44 I R K Q J O, .j44 I R L M J O,
  .j44 I R L Q J O, .j44 I S L M K Q, .j44 I S L M K R, .j44 I S L Q K R, .j35 I S L J K L, .j35 I S L J Q R, .j35 I S L K M R, .j35 I S L K Q R
]
private def sp58 : List (OrigSpec) := [
  .j35 I S L M Q R, .j35 I S M L Q R, .j35 I S R M Q R, .j44 I T L S J O, .j44 I T L S K O, .j44 I T M S J O, .j44 I T M S Q R, .j44 I T R S J O,
  .j44 I T R S K Q, .j44 I T R S K R, .j35 I T L K M S, .j35 I T Q M Q R, .j35 I T S K Q R, .j35 I T S L Q R, .j35 I T S M Q R, .j44 J S K M Q R,
  .j44 J S L M Q R, .j44 J T K M Q R, .j44 J T L M M R, .j44 J T L M Q R, .j44 K Q L M M O, .j44 K R L M M O, .j44 K S L M Q R, .j35 K S L M Q R,
  .j44 K T L M Q R, .j44 K T L S Q R, .j35 L S Q M Q R, .j35 L S R M Q R, .j44 L T M S Q R, .j35 L T S M Q R, .j44 M S O Q Q R, .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28)))))) (.node (.node (.node (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35)))) (.node (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39))) (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))))) (.node (.node (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50)))) (.node (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))) (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P E F G,P F G L,P L S T,P L Q R,P K M R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k F M E,k F T I,k D A G,k D T K,k E D M,k E G R,k A A Q,k D A I,k E G F,k B T T,k J I G,k A T S,k B F K,k B Q K,k B T S,k B R F,k D T A,k E E S,k J D T,k A T G,k B I L,k F M D,k E A O,k J B I,k A T F,k B I K,k D E J,k D L A,k G D F,k F D R,k G O R,k E M Q,k F D J,k G L R,k I K O,k D K L,k I F D,k E J J,k A I I,k D A O]), ([P G K M,P D E K,P L S T,P F G L,P K M R],[k A A G,k A A K,k A A R,k A A Q,k B T T,k B T S,k F R O,k J D T,k G G O,k F I G]),
  ([P D E K,N E F G,P K M R,P L S T,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k J I T,k F T I,k F B T,k D A G,k E F L,k E G R,k A A Q,k D A I,k E G F,k B T T,k J I G,k B K A,k B Q K,k B T S,k B R F,k D O R,k D S J,k D T A,k E B T,k E E S,k I F E,k I F F,k J B I,k A M E,k A T G,k F B S,k B E L,k B I L,k D Q I,k A M D,k A T F,k D D I,k B E K,k B I K,k F K K,k A J T,k E J J,k E O K,k D A K,k D J J,k F G F,k I A M,k D B J,k A I B,k F E I,k I T S,k D R G,k I Q F,k E K M,k D F Q]), ([N G K M,P E L S,P L S T,N B E K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k F T I,k F D J,k D A G,k E G R,k A A Q,k D A I,k J I G,k B Q K,k D O E,k E E S,k J B I,k B I L,k G Q B,k B I K,k D D Q,k D F I,k G B I,k G I F,k E L J]),
  ([P F G L,P K M R,P L S T,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A R,k J I S,k F T I,k A A Q,k J J A,k B T T,k J I G,k B T S,k D E S,k D K M,k F G O,k I I T,k I K O,k F D J,k J J B,k G B T,k F R O,k J D T,k D I D,k J A I,k E O F]), ([N D E G,P A F G,N I L M,P G I S,P L S T,P K Q R,P Q R T,N E G K],[k A A D,k A A G,k A A L,k A A M,k D J L,k D J G,k D A G,k A R D,k E G F,k J A S,k J F R,k J G M,k F O Q,k E S I,k E A A]),
  ([P K M R,P K Q R,N I L M,P L S T,P Q R T,P M R T,N G L M,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k J J D,k F T I,k D A G,k D A F,k E G R,k J I R,k A A Q,k D E L,k E G F,k B Q K,k J I G,k B R F,k E B T,k B E L,k B E K,k B B Q,k E A O,k F O T,k J D J,k J E Q,k J J E,k F A Q,k F B G,k D R O,k D S D,k I J I,k J E S,k D K L,k F S L,k J F Q,k G G T,k F J K]), ([N G I K,P G I L,P L S T,P K Q R,P D E K,N E G I],[k A A G,k A A K,k D R T,k G G T,k J F R,k F J K]),
  ([N E G I,N F J O,N A L M,P K Q R,P M S T,P L S T,P D E K,N G L M,N F G L,N B L M,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D S D,k F T I,k D R O,k G K L,k B E Q,k D A G,k E D M,k A A Q,k J J G,k D A I,k E D E,k E D K,k J I G,k F S O,k B F K,k D T A,k E B T,k I F F,k J E S,k B L F,k I F D,k A T G,k F B S,k A S Q,k F S M,k G F L,k I M I,k A T F,k A J S,k D D I,k A S R,k J G R,k D Q R,k E J J,k A I I,k G B B,k D A O,k D I O,k F E F,k I E L,k D M A]), ([P D E K,N F G L,P M S T,N I L M,N A L M,P K Q R,P L S T,N G L M,P G K M,N B L M,P L Q R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D Q K,k G K L,k D A G,k E D M,k E G R,k A A Q,k A R S,k D A I,k F T D,k A R T,k B F K,k B Q K,k D T A,k E B T,k A J E,k I F D,k I F F,k A T G,k F B S,k A T F,k A J S,k D D I,k E J J,k G I O,k A I I,k F J M,k D A O,k I O F,k F E F,k J J I,k E O G,k E O I,k E O J,k E A A,k J D K,k J E K,k E M S,k J G R,k D I O,k D M A,k I E E]),
  ([P D E G,N D E F,P F J K,N F G K,P G K M,P M S T,P K Q R,P E G I,N D E K,N B L M],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A J B,k A J D,k E I R,k F A Q,k F A R,k D A G,k E D M,k E G R,k J D K,k J E K,k D A I,k J G R,k B F K,k B Q K,k G S Q,k I O B,k D A O,k D I O,k F E F,k I E E,k D M A]), ([P D F J,P I K M,N A L M,P D G I,P E I L,N G J O,N D E K,P G J Q,P K Q R,P L S T],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D A G,k E D M,k A A Q,k D A I,k F T L,k B F K,k E B T,k F E F,k G O T,k F D J,k I K Q,k G R K,k G R L,k D A O,k D F I,k E J F,k G A O,k G O F,k G F G]),
  ([N G I L,P E G I,P L S T,N A L M,P G K M,P M S T,P L Q R,N F G L,N G L M,P K Q R,N B L M,N I L M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k B D E,k B G R,k D L D,k D Q K,k I M G,k D M J,k E A A,k J J J,k J A M,k D A G,k E G R,k B I M,k B G I,k E T K,k E B S,k D A I,k E G F,k B B K,k J J K,k B Q K,k D J M,k F Q F,k I O F,k D I O,k I B A,k F Q O,k J A T,k J B A,k D J L,k F Q A,k J G R,k E A M,k J J L,k D D M,k D M A,k G A Q,k E R T,k G F G,k J F R,k I E L]), ([P E G I,N F G L,P K Q R,P L S T,N E L M,N A L M,P G K M,P M S T,P L Q R,N G L M,N B L M,N I L M],[k A A D,k A A G,k A A M,k A A O,k A A R,k J J M,k D A G,k E G R,k A A Q,k B A O,k F O Q,k D A I,k F T D,k D T M,k J F R,k B Q K,k D T R,k J E S,k I D G]),
  ([P G I K,N D F J,P A E G,P L S T,N E G K,P K Q R,N F I K,N B L M,P I K M,P M S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A R D,k G L J,k F S M,k F S O,k D L Q,k E G R,k D J G,k J G R,k D Q S,k B Q I,k D M A,k G F R,k I O M,k D D M,k D I O,k A B T,k I A R,k I E E,k E O M,k J E A]), ([N G I K,P D E G,N I L M,P L S T,N D E K,P K Q R,P G I L,N F G I],[k A A G,k A A K,k A A M,k A A O,k A A R,k D T O,k D T R,k D A G,k E G R,k A A Q,k J F R,k D A I,k F T L,k E T B,k F J K,k J E O,k B Q K,k D O R,k F B G,k G I A,k I J J,k G R Q,k D B B,k E J E,k G B A,k I L Q,k D K D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N F G L,P G K M,P L S T,N B L M,P M S T,N I L M,N G L M,N A L M,P K Q R,N E L M,P L Q R],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k J J J,k J J O,k D A G,k E D M,k E G R,k A A Q,k D E E,k D J G,k D R O,k D S D,k D A I,k F T D,k G F F,k B A O,k B F K,k B Q K,k D O R,k E B T,k J J R,k J E S,k A J O,k I M I,k J J Q,k A G R,k F E F,k G O T,k I A R,k F D J,k E I T,k I K Q,k D A O,k G R K]), ([N D E K,N E K Q,N K M Q,P Q R T,N E L M,P G I K,P G K M,P D F J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D D J,k D K O,k B K D,k D A G,k E D M,k E G R,k J I R,k D O R,k E B T,k B K B,k E G F,k B F K,k B Q K,k A J O,k F E F,k F K O,k G O T,k B R F,k G R K,k A G R,k J I J,k D A O,k I A R,k E Q A,k E I T,k D J G,k G O D,k I D G,k I K F,k D O K,k J E S,k J G R,k E K J,k E D Q,k D F K,k G R O]),
  ([P D F J,P G I K,P Q R T,N E L M,N B L M,P G K M,P K Q R,P L S T],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k E D M,k J I R,k A A Q,k B F K,k F T D,k D T A,k E B T,k A T G,k F B S,k F E F,k G O T,k A T F,k A G O,k F D J,k I K Q,k J J T,k E J J,k G K L,k D A O,k I F D,k A I I,k A I J]), ([P D E K,P G I K,N D L M,P F G L,P L S T,N D F J,P K Q R,N B L M,P M S T,N F L M,P G K M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B G F,k J I T,k B K D,k G K L,k D A G,k E G R,k A A Q,k B R J,k D T B,k B K B,k A R S,k D A I,k I G T,k F S T,k J I Q,k A T G,k F B S,k A R M,k A R T,k B Q K,k B M O,k A T F,k D D I,k D E E,k D R O,k E J J,k J E S,k D A M,k A S Q,k I M M,k J J Q,k D K F,k D Q F,k F E A,k E M T,k A G K]),
  ([P I K M,P G I K,N E L M,P L S T,N D F J,P K Q R,N B L M,P M S T,P F G L,N A L M,P G K M,N F L M],[k A A D,k A A K,k I D G,k I M M,k D E E,k D J G,k B A B,k D Q F,k G F F,k G K J,k B A A,k E T L,k J J Q,k D I G,k I B S]), ([P G I K,P G K M,P L S T,P K Q R,P M S T,N E L M,N B L M,P F G L,N A L M,N F L M,N D L M,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k J K A,k B K D,k E F L,k E G R,k J I R,k A A Q,k J K B,k J K D,k B K B,k B K A,k B Q K,k F T D,k D E Q,k D O L,k J E S,k D E O,k D M E,k A D L,k G B L,k F E J,k G Q A,k E T D,k E Q A,k J G R,k I K Q,k E D Q,k G R M,k G R O,k D A S,k D F K,k E K J]),
  ([P A B D,P I J Q,N D E K,N E F I,P K Q R,N A L M,P F K M,P L S T,N F L Q,N G J O,P D G I,N A F I,P E F L],[k A A B,k A A G,k A A K,k A A M,k A A R,k G A S,k E I M,k D A G,k A A Q,k D F I,k D I G,k E F E,k F S J,k I Q T,k E E S,k G O B,k G Q B,k G F D,k E J M,k G A I,k I K Q,k D F K,k G R O]), ([P B D G,P E G J,P K Q R,N B L M,P F K M,P E F L,P L S T,N J Q R,N E F I,P D G I],[k A A B,k A A G,k A A R,k G F M,k A A Q,k F G B,k G L D,k F S J,k I T T,k E E S,k I D L,k F E O,k D O D]),
  ([P F I K,N D E K,P L S T,P K Q R,N B L M,N A L M,P L Q R,N F L M,P G K M,N G I K,N E L M,P M S T],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B A F,k F S A,k D A G,k E F L,k E G R,k B I M,k B B T,k F R Q,k D M G,k D R T,k D A I,k B I O,k B B S,k E E B,k J G R,k B K A,k B Q K,k G F K,k G L I,k I D E,k E D Q,k J A Q,k G F Q,k D J J,k I A M,k F O F,k J K G,k J K F,k D F I,k D A S,k G Q B,k G R M,k F D J,k I K Q]), ([N B D G,N A B D,P K Q R,N D E K,P L S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D A Q,k D A S,k F T I,k D A G,k E F L,k A A Q,k D A I,k J I G,k B K A,k E E S,k G R M,k G Q B,k I K Q,k F D J]),
  ([P G K Q,P D G I,P K S T,P B D G,N G I K,P K Q T,P K Q R],[k A A G,k J E G,k J D K,k B L S,k F E M]), ([P D G I,P E K Q,P L S T,N B L M,P G K M,N I L M,P M S T,N A B D,P K Q R,P K S T,P B D G,N G I K,P K Q T],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k G K T,k J K K,k F G Q,k I K Q,k D A G,k E G R,k A S A,k B J F,k D D R,k F D J,k D A I,k A S B,k D O R,k B Q K,k I B M,k G S R,k A J M,k D B B,k G I G,k E L J,k G A F,k A E T,k F G L,k D K B,k J F R]),
  ([N D G I,N D E K,P L S T,N G I K,P K Q R,N I L M],[k A A D,k A A G,k D M G,k D M J,k J F R,k F O Q,k F R G,k D J G,k J J R]), ([P I K Q,P A D E,N I L Q,N I L M,P L S T,P D G I,P B D G,P B D J,P K Q R],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k F T I,k F Q K,k J F R,k D A G,k E G R,k A A Q,k F E L,k D A I,k J I G,k D S D,k B Q K,k D O R,k E E S,k J A T,k G G M,k G I T,k F G L,k E M J,k I B B,k G A K,k D J J]),
  ([P I L S,P F G I,P G K M,N I L M,N G K O,P A D F,P B F I,P L S T,P B I L],[k F I T,k E M J,k I M J,k G A L,k D L B]), ([P F G K,P E F I,P A D E,N F G O,P G K M,N I L M,N E L M],[k I M J,k I D D,k E O A,k D I F])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N A B D,P B D G,N B L M,P G K M,P F G L,N I L M,N E L M,P L S T,N F I K,N G I K,N D F J,P K Q R,P L Q R,N D E K,P M S T,P K S T,P K Q T],[k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k D A M,k J J D,k J K M,k D A G,k E F L,k E G R,k D O S,k E B F,k J K K,k J K L,k D A I,k E G F,k D D J,k B K A,k B Q K,k B J G,k G R Q,k D B B,k G G S,k G I T,k F J S,k J K O,k D Q S,k D T R,k I O L,k I O M,k J K R,k D D M,k D L B,k D Q J,k J K Q,k E Q E,k G F O,k E M S,k J D G,k G L F,k D I O,k J G R,k I E L,k D M A]), ([P B D G,N F I K,P L S T,P G K M,N I L M,N A L M,N B L M,P F G L,N E L M,P K Q R,N G I K,N D F J,P L Q R,N D E K,P M S T,P K S T,P K Q T],[k A A G,k A A K,k A A L,k A A M,k J J D,k J K M,k J K S,k D A G,k E B F,k J K K,k E K E,k G A O,k E G F,k D S D,k G F G,k B J G,k E I R,k D J L,k I B M,k E J F,k E R T,k D K B,k J F R]),
  ([N I K Q,P A B D,P F K L,P G K M,N I L M,N E L M,N D F J,N B D G,N F I K,N G I K],[k A A G,k A A K,k A A L,k A A M,k A A O,k D Q S,k B G O,k A B A,k D A G,k E F L,k E G R,k B G L,k A A T,k D A I,k E G F,k B K A,k B Q K,k B J G,k I O L,k I O M,k J K R,k D F D,k D G J,k A E B]), ([P I L Q,P I S T,P K Q R,P A B D,N B D G,N I L M,P G K M,P L Q R],[k A A G,k A A K,k F L I,k F Q O,k F S S,k G Q Q,k D K D,k D S D,k D F J,k E J I,k J D K,k I L R]),
  ([N D E K,N D F J,N I L M,P K Q R,P L Q R,P L S T,P Q R T,N E L M,P G K M,N G I K,N A L M,N B L M,P F G L,P M S T,P K S T,P K Q T,N F L M],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k J K M,k J J D,k J K I,k B J E,k E G R,k J I R,k E E T,k J K T,k B B R,k B Q K,k A D R,k J K J,k J L A,k F Q K,k J F R,k J G M,k F L A,k J L B,k J A T,k D F I,k D G A,k G O G,k I B B,k E J F]), ([P I K Q,P D E K,P L S T,P A D E,P K Q R],[k A A A,k A A B,k A A G,k A A K,k A A R,k F T I,k F J R,k J F R,k A A Q,k G B J,k J I G,k E M J,k D T A,k G I S,k A T G,k A T F]),
  ([N D F J,P F G L,P G K M,N I L M,N E L M,P L S T,N B L M,P M S T,N G I K,P K Q R,P L Q R,P Q R T,N A L M,P K S T,P K Q T,N F L M],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k J J D,k J L D,k D A G,k E F L,k E G A,k E G R,k J I R,k D T B,k E E A,k G K L,k E G F,k B K A,k B M S,k B Q K,k F B S,k A R S,k I G T,k A R T,k D D I,k A J E,k J L E,k B G O,k B L E,k D R T,k D T R,k J A S,k B G L,k E O J,k G A T,k J E K,k G F K,k J G R,k D Q R,k I O L,k I O M,k D M A,k J K R,k I E E,k D Q J,k D I O,k E M S]), ([N A B D,P A F G,P I K M,N I K Q,P F G I,N B L M,N B D F],[k A A G,k A A M,k A A O,k G A E,k D A O,k D A G,k E D M,k G L A,k D A I,k G T A,k B F K]),
  ([N F G K,N G J O,N A L M,P I K M,P D F J,P D G I,P M S T,P K Q R,P L S T,N I K Q,P F G I,N B L M,N G K O],[k A A B,k A A G,k A A K,k A A R,k B K S,k B A G,k B D A,k D E K,k D Q J,k D T A,k E A Q,k E B T,k D R T,k B B M,k E T K,k A T G,k B B G,k F E F,k D I O,k A T F,k J L G,k I B A,k E I R,k E J J,k D J L,k J J L,k F Q A,k E A M,k J G R]), ([N I K Q,P G K M,P K Q R,N B L M,N A L M,P L Q R,N F L M,P L S T,N G I K,N E L M,P M S T,N D L M,P D F J],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k B G O,k D M G,k D T R,k J A R,k D A G,k E F L,k E G R,k B G L,k D T A,k E B T,k E D T,k D A I,k E G F,k A T G,k E Q G,k F E F,k G O T,k B Q K,k B J G,k A T F,k F D J,k J A Q,k I K Q,k J L I,k F R Q,k G R E,k J G R,k D A K,k D D K,k E J J,k I R T,k G R J]),
  ([P G K M,P K Q R,P L S T,N B L M,N A L M,P L Q R,N F L M,N E L M,P M S T,N D L M,N I L M,P Q R T,P K S T,P K Q T,N G L M],[k A A B,k A A G,k A A K,k A A R,k J J S,k J J D,k J K E,k D T B,k E D A,k J L F,k F B S,k G O T,k J L J,k A G R,k F D J,k J F R,k I B A,k A T D,k A T E]), ([P I K Q,N G J O,P D G K,P E I L,P L S T,P K Q R],[k A A A,k A A B,k A A G,k A A K,k A A R,k F T I,k F Q K,k J F R,k A A Q,k E R T,k F B L,k J I G,k G B M,k E E S,k D D Q,k G O G]),
  ([P A B D,P D G I,N A L M,P L S T,N F L Q,P K Q R,P I K M,N E L M,N G K M,P M S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A B A,k D A G,k E F L,k E G R,k A A Q,k D A I,k E G F,k F T L,k B K A,k B Q K,k B R F,k D O E,k D S J,k D T A,k E E S,k J B I,k E I S,k A T G,k B I L,k D J J,k A T F,k B I K,k I A M,k I B B,k E J J,k E K I,k E I M,k E J F,k J L L,k D K L,k D F I,k D K B,k G E L,k G O B,k F Q J,k J J B,k A E S,k J G R,k I K Q,k E D Q,k G R L,k E A M,k F M D,k D F Q,k I O L,k I Q F,k G F K,k I D E,k J K F]), ([N D E I,P D G I,N B L M,P L S T,P E G J,P K Q R,N E L M,P I K M,N I K Q,N G J O,P F G I,N A B D,N A L M,P M S T],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A I O,k B K O,k B K S,k D K B,k D A G,k E D M,k I D G,k D K G,k E E S,k F Q J,k G L F,k D A I,k D G Q,k A S Q,k I A M,k J G R,k B F K,k G K L,k J K J,k A E K,k F E O,k G L A,k D O D,k G T A,k D A O,k G F O,k D L A,k I O K,k I Q E,k I D E,k J K G]),
  ([N G I K,P K Q R,N B L M,P L S T,P M S T,N E L M,N A L M,N F L Q,N G K M],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k F T I,k E D R,k D A G,k E F L,k E G R,k A A Q,k D A I,k J I G,k B K A,k B Q K,k D O E,k D S J,k E A Q,k E D T,k E E S,k J B I,k A L M,k B A I,k B I L,k J L M,k B I K,k F A S,k D J J,k I B B,k J L L,k J L O,k A D T,k F B I,k F B M,k G L A,k I E M,k J G K,k G T B,k J G R,k D A S,k D O D,k F E O]), ([N A B D,N D E O,N B L M,N B D G,P K Q R,P L S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D A S,k J K J,k F T I,k D A G,k E F L,k A A Q,k A J G,k G K L,k D A I,k J I G,k B K A,k I F E])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P K Q R,P K Q T,N B L M,P L S T,P L Q R,N E L M,N A L M,N F L M,N D L M,N I L M,P Q R T,P K S T,P M S T,N G L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k J L K,k B K D,k F T I,k E G G,k D A E,k D T K,k E G R,k J I R,k A A Q,k B K B,k J J F,k A T S,k B Q K,k J I G,k B R G,k D O F,k D S K,k D T B,k E E T,k J D D,k A T G,k B I L,k A T F,k B I K,k F A S,k D J G,k D J J,k I A M,k F O F,k J L Q,k A L K,k I D G,k J E S,k D E O,k D M E,k G D G,k F E J,k G Q A,k E M Q,k F D J,k G L R,k I K Q,k J L R,k E J J,k E J O,k E K J,k D K L,k D F K,k I M B,k G R O,k J G R,k E D Q]), ([P G I K,P D G I,N D E M,P L S T,P A B D,P I J Q,N E L M,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A L L,k G R A,k B K D,k F T I,k D A G,k E G R,k A A Q,k A L K,k B K B,k D A I,k J I G,k E K J,k G Q A,k B Q K,k E J M,k J E S,k I K R,k D F K,k G S B]),
  ([N G J O,P I K Q,P G J K,P K Q T,P A B D,N B D G],[k A A B,k A A K,k D F I,k A D R,k G Q B,k D G A,k E J O,k I B B,k I M A,k E J F,k G O G]), ([P E I L,P I Q T,N E L M,P E G I,P I K R,P K R S,P G J O,P A B D,P L S T,P L Q R,N A L M,P D G I,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k F T I,k F Q O,k E J F,k D A G,k E G R,k A A Q,k D A I,k J I G,k B Q K,k E B T,k J A T,k F L A,k J F S,k J B D,k G F A,k G Q M,k G Q O,k I B D,k E J M,k E J O,k F K Q,k E I M,k I K L,k I L S,k I Q R,k G O F,k D I B,k I D B,k D E I,k I O A,k A D E,k D D M]),
  ([N B D G,P A B D,N I L M,P L Q R,N E L M,P L S T,N A L M,N F L M,P K Q T,P K S T,N K Q R,N G L M],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B S E,k B S G,k D F G,k A D R,k G E F,k E G R,k A A Q,k B S K,k J I R,k D F T,k D G E,k B R L,k B Q K,k B O J,k E D A,k E E T,k B O L,k E D Q,k J L T,k E E D,k B L M,k J M A,k B L L,k B L S,k J B O,k J M B,k A R G,k D K D,k I B A,k J A T,k E J I,k F S E,k I L R,k D R A,k I M E,k J D M,k E I K,k D I B,k D I O,k I B K,k I O J]), ([P D G I,P I Q T,P A B D,P L Q R,N E L M,N I L M,P I K R,P K R S,P G J O,P L S T,N A L M,N F L M,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k E K E,k E K F,k G A S,k F T I,k B I S,k D A G,k E G R,k A A Q,k D S D,k B R E,k D A I,k J B R,k J D M,k J I G,k J M B,k B Q K,k E S R,k E B T,k D R A,k I M E,k I B A,k E I K,k D I B,k D I O,k I B K,k I O J]),
  ([N E I L,N D G I,N I L M,P L S T,P A B D,P E K Q,P K Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D K D,k D M J,k D S S,k I L M,k F T I,k D A G,k E G R,k A A Q,k A I L,k G B A,k A R G,k D A I,k B S Q,k J I G,k E J E,k G A D,k A D M,k I L K,k B Q K,k E B T,k E S G,k E T E,k I A R,k D Q F,k E I J,k I L O,k D I O,k I O F]), ([N E G I,P E I L,P A B D,N A L M,N G L M,P L S T,N G I K],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D J I,k D R R,k A Q T,k E J F,k D A G,k E G R,k A A Q,k E I T,k E J E,k G A D,k D S I,k A I K,k D A I,k F T L,k I L Q,k E S J,k B Q K,k E B T,k J F S,k B A A,k I A I,k D M M,k G F I,k D Q F,k E I J,k D I G,k D I O,k I B G,k I Q A]),
  ([N G I K,P G J O,N E L M,P A B D,P L Q R,N F L M,N A L M,P L S T,N G L M,N I L M,P E K Q,P K Q T,P K R S,P B D G,P G K Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k G E G,k J E G,k F T I,k D A G,k E D M,k E G R,k A A Q,k B L L,k D A I,k J B O,k J I G,k B F K,k B Q K,k J M E,k E B T,k D M J,k J M F,k G O J,k E J F,k J M G,k F O Q,k J F S,k D K G,k D M M,k A R K,k G F E,k I B D,k F Q G,k E I M,k F O F,k I Q R,k D I B,k A O G,k I D B,k F O G,k D K R,k B F J,k G A B,k D F D,k D F F,k I O J,k A K R]), ([P G I K,P A B D,N G L M,P K Q T,N F L M,N E L M,N K Q R,N K M Q,N D G K],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B S G,k B R K,k A L L,k D O E,k A B A,k E G R,k E B T,k E G B,k J I R,k D M E,k B G F,k B Q K,k J F E,k J F F,k F S T,k I D G,k I M M,k J E L,k D F T,k B A B,k D Q F,k E L A,k B A A,k E I J,k I A R,k D I G,k D I O,k I B G,k I Q A]),
  ([N E G I,P A B D,P L S T,N I L M,P E K Q,P K Q T,P B D G,N A L M,N G L M,N G I K],[k D S D,k J M G,k E K E,k J M F]), ([N F G J,N D F J,N A E G,P A B D,N G J O],[k B B O,k D L A,k B B M,k G A B,k D F D]),
  ([N D G I,P G J Q,P F G J,N A L M,P A E F,N D E F,P E G I,P L S T,N F L Q,N I L M],[k A A D,k A A G,k A A M,k A A O,k A A R,k D J D,k D M J,k B A B,k D M E,k B T O,k E G R,k A A Q,k F O Q,k A K J,k E R A,k J F S,k I S G,k D L M,k D I G,k G F B]), ([P A B D,P K Q T,N A L M,P L S T,N I L M,P L Q R,N F L M,N G L M,N E L M,N K Q R,P K S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A R,k B S E,k J M D,k F T I,k A B A,k A A Q,k B S K,k B R L,k J I G,k B O J,k D T B,k E D A,k E E T,k B O L,k A T G,k B I L,k E K G,k A T F,k B I K,k D O D,k E J J,k E K I,k D K O,k D O I,k J M J,k J M I,k J M K,k B I Q,k E I R,k D J J,k D J L,k E R J,k I A M,k I L T,k E I M,k F O F,k E J O,k G O T,k J M L,k B B G,k F M D,k I M E,k J A E,k F T T,k E K R,k J M M,k E K E,k G F M,k J E J,k E Q S]),
  ([P E F I,N G J O,N A B D,P L Q R,N A L M,N E F G,N B L M,P B D F,P F G O,P F I L,P L S T,N E L M,P I K M],[k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k I A J,k F M O,k I D E,k B I R,k D A G,k E F L,k A A Q,k J J D,k D A I,k E F J,k J F S,k D O S,k E E T,k B K A,k I O T,k A O R,k G K Q,k G L B,k A O Q,k D L J,k G O I,k D B F,k A L S,k G E K,k A L R,k D B B,k G G M,k G I G,k I G J,k E L I]), ([N B D G,N D F K,P L S T,P K R S,N D E F,N A B D,N G J O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D A Q,k D A S,k F T I,k E F L,k A A Q,k G T R,k J I G,k E E S,k G O B,k G Q B,k I K B,k F D J])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N D E F,P I K Q,P L S T,P K R S,N A B D,P D G I,P K Q T,P L Q R,N A L M,N B L M,N E L M,P I K M,P F G J,N F L M],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k D J A,k D A G,k E F L,k E G R,k A A Q,k F O F,k D A I,k F T L,k B K A,k B Q K,k E E S,k I Q R,k F K K,k F M D,k I M E,k D A K,k D I F,k I Q F,k J M Q,k G K R,k A G M,k D I G,k D I I,k J M R,k I Q T,k J A F,k F E O,k G F M,k D J S,k D D Q,k E K R,k F G G,k G A F]), ([P E F L,N G J O,N K Q R,N E F M,P G J Q,P F G K,P K Q T,P D E F,P L S T],[k A A B,k A A G,k A A K,k A A R,k F K G,k F A G,k A A Q,k J A E,k J A A,k B I T,k D S L,k I D Q,k B I L,k D J J,k B I K,k F A S]),
  ([N G J O,N D G J,P F I L,N K Q R,N B F G,P E G I,N E F M,P F G K,P D E F,P L S T,P L Q R,N A B D,P K Q T],[k A A B,k A A G,k A A K,k A A L,k A L S,k D M T,k D G I,k B S E,k B O D,k D M R,k A L R,k D M S,k F R K,k F R M,k D B B,k B I K,k D O T,k D T D,k B O L,k G I L,k F B S,k D O D,k F J B,k J M T,k I A M,k I D O,k D J J,k D D I,k F A M,k F A S,k G F Q,k F T S,k D S L,k E L Q,k J E J]), ([P B D G,N E F M,P L Q R,P F G J,N K Q R,P E G I,P D G I,P D E F,P L S T,N A B D,P K Q T],[k A A B,k A A G,k A A M,k A A O,k A A R,k B S G,k E G R,k A A Q,k J I R,k B R L,k B Q K,k E D A,k E E T,k B B G,k F E O,k F I F,k I M E,k F S E,k J O A,k I Q R,k J A T,k F J B,k G I K]),
  ([N G I K,P F G J,N A B D,P L Q R,P K Q T,N K Q R,P E G I,P D G I,P L S T,N B L M,P K R S,N A L M,N E L M,N F L M],[k A A B,k A A K,k A A R,k E E D,k A A Q,k B R L,k D T B,k E E A,k E E T,k F B S,k J M S,k I M E,k G K I,k E T Q,k J O B,k D A Q,k A I T,k I A G,k I A M,k J A F,k F A G]), ([P F G J,P D G I,P K R S,N A B D,N B L M,N D L Q,P L S T,P E G I,N E L M,P L Q R,P K Q T,N K Q R,N A L M,N F L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B S G,k J O D,k B K D,k F T I,k E G A,k E G R,k A A Q,k J I R,k A R D,k B F L,k F K S,k B K B,k J I G,k B M S,k A R B,k F K K,k F R L,k E B G,k J F F,k F E J,k G Q E,k G T L,k F B I,k D A K,k B O L,k B F S,k D J S,k F E A,k F E I,k E D Q,k D L G,k J A A,k I Q G,k I D T,k G K R,k G K I,k J M R]),
  ([P G I K,P E F G,N K M Q,N E L M,P E G I],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k I D G,k B K D,k D A G,k E G R,k B K B,k D A I,k F L M,k B Q K,k D T M,k J E S]), ([P B D I,P D G J,N B L M,P G J Q,P K R S,P D G O,P L S T,P I K M],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k G L A,k E F L,k A A Q,k I A D,k F T L,k D T A,k E E S,k F B S,k G Q B,k G Q J,k A I T,k F D J,k F F F,k I K L,k J F S,k G O G,k I F A,k G K K]),
  ([N B D G,P G J Q,N A B D,N B L M,N D L Q,P K R S,P L S T,N E L M,P E G I,N F G J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D A Q,k D A S,k F T I,k A D S,k B S A,k D A G,k E G R,k A A Q,k A K O,k F L E,k B R T,k J I G,k A K Q,k B Q I,k B R F,k A G G,k G T M,k J O F,k D E J,k E D S,k J O G,k D A T,k G A E,k G T O,k D T M]), ([P E I K,P F G I,P K R S,N A B D,P B E L,P L S T,P D F G,N D I K,P A D G,P D G I,N B L M,P I K M],[k A A M,k A A O,k G L F,k E D M,k G A F,k G F O,k E L J,k D A O,k I K L,k I A B]),
  ([N B D F,N I M Q,N B L M,N D E O,N E I K,P F J K,N A B D],[k A A G,k A A K,k A A M,k A A O,k D A M,k D A O,k D A G,k E D M,k G O F,k A I I,k D A I,k G K K,k B F K,k I E T]), ([N E I K,P E F J,P D F G,N B L M,N A L M,N G J O,N G M Q,N F J O,N J Q R,N D E O,N A B D,P L S T,P B D J],[k A A A,k A A B,k A A G,k A A R,k F T I,k A A Q,k J I G,k D O R,k E B T,k E E S,k G G M,k E Q T,k I B A,k F G L,k J F S,k J O K,k F E F,k D D M,k D M A,k A B O,k I E G,k I E S,k G E R,k G E K,k D J J,k F T R,k F G F]),
  ([P E I K,P B E L,P K R S,N A B D,N G I K,P L S T,P D F G,N D I K,P A D G,P D G I,N B L M,N E L Q],[k A A A,k A A B,k A A G,k A A M,k A A R,k F T I,k B S A,k D A G,k A A Q,k B R T,k J I G,k I G J,k D O L,k D T Q,k J O J]), ([N G J O,N F G J,P E G I,N I L M,N B L M,N A L M,N G M Q,N J Q R,N A B D,P L S T,P K R S,N G I K,N D I K,P D G I,P L Q R,N D G J],[k A A A,k A A B,k A A G,k A A K,k A A R,k B B O,k D L A,k D Q I,k A L S,k D D Q,k F T I,k A A Q,k B B M,k A L R,k J I G,k D B B,k D O R,k D T A,k G I G,k F B S,k F I A,k A J Q,k J O M,k J O L,k A M T,k D I O,k D J J,k E T K,k F A M,k E A A]),
  ([P D G I,P E G I,N I L M,P L Q R,P L S T,N A B D,N B L M,N A L M,P K S T,P K Q T,N K Q R,N D L Q,N E L M,N F L M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k B S E,k B S G,k B K D,k E G G,k E G R,k A A Q,k B S K,k J I R,k B K B,k B R L,k J O E,k B Q K,k B O J,k B R G,k D O S,k E E T,k B O L,k E A M,k J O I,k A E L,k F E J,k F E O,k G K S,k E D S,k E E D,k G L A,k B L M,k B L S,k F E M,k J D M,k J O O,k J B D,k J F S,k B I G,k J A T,k F J S,k G I T,k G J F,k D B B,k G S T]), ([P D J O,P I R S,P L S T,N E L M,P L Q R,P E G I,N G M Q,N D G I],[k A A D,k A A G,k A A M,k A A O,k A I M,k D D O,k D A G,k E G R,k A I Q,k D A I,k G T T,k A D B,k B Q K,k I K E,k G S T,k E Q A,k G D K,k G R S,k E S B])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D F G,N D F J,N G J O,N B E G,N A B E,N D L Q],[k A K L,k F T R,k G R F,k D D M,k B B M]), ([P E G I,N A B D,P L Q R,N A L M,N B L M,P L S T,N E L M,N I L M,N D L Q,N F L M,P K Q T,N K Q R,P K S T],[k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A R,k B S G,k J O Q,k D A G,k E G A,k E G R,k A A Q,k J I R,k A I M,k A L I,k D M E,k D M J,k E G F,k B R L,k B M S,k B Q K,k D M Q,k J F F,k F O Q,k D O S,k E D A,k F O J,k J G I,k J F S,k D M F,k G O J,k B M M,k D K G,k D M M,k A R K,k G L E,k I B D,k F Q G,k F O F,k J O R,k I R A,k D B B,k G I G,k F I A,k I G J,k G G M,k G E K,k D B I,k I A G,k I G G,k J O S,k A K I,k D K R,k D L L,k I D B,k G L B,k D B F]),
  ([P F G I,N A B D,N A L M,P L Q R,N B L M,N E G I,N F L M,P G I L,P L S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k A M O,k B A O,k F R G,k D J G,k D R O,k D R Q,k D A G,k E G R,k A A Q,k J J D,k G K J,k J F O,k E G F,k J F S,k D O S,k D T B,k J F E,k B Q I,k D R E,k D S G,k F B S,k I M M,k B A Q,k G L G,k D R S,k F R S,k I E K,k A J S,k D D I,k A J R,k F T S,k D B B,k G E M,k G I L,k G G S,k E L S,k I R A]), ([P B G I,P A B G,P G I L,P L S T,N A L M,N F G I],[k A A G,k A A R,k E M B,k G E Q,k A A Q,k E A E,k J F S]),
  ([N G M Q,N G L Q,P B D J,P G I L,P L S T,N A L M,N F G I,N E G M,P I K Q,N J Q R,N B L M,N A B D,N D E O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D S M,k F T I,k D K R,k D Q F,k D A G,k E D M,k E G R,k J I G,k D A I,k E G F,k B Q I,k D O R,k D T A,k E B T,k B F K,k I E K,k F B S,k I E J,k D D I,k A I I,k D A O,k F E F,k G K O,k D M A,k I O G,k I O J,k I E G,k D I O,k G A A,k J Q B,k G F R,k G I A,k D Q R,k J B M]), ([N D J O,N E G S,P L S T,P G I L,N A L M,N F G I,N E G M,P I K Q,N J Q R,N B L M,N A B D,P L Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k D B B,k F T I,k D E I,k D Q F,k D A G,k A A Q,k D Q A,k J I G,k D O R,k D T A,k E B T,k G I Q,k F B S,k F J M,k A J Q,k J Q D,k J E B,k A S I,k E M F,k E S K,k I A R,k I E F,k I O F,k D D I,k D I O,k G A A]),
  ([P K Q T,P K S T,P L Q R,N G L M,N A L M,N B L M,N F L M,P L S T,N I L M,N E L M,N D L M,P Q R T,P M S T],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k J L S,k E G R,k J I R,k A A Q,k J M O,k B Q K,k B R L,k D B D,k B O J,k D T B,k E E T,k F F L,k B O L,k F B S,k B I L,k J O T,k B I K,k D F T,k D J G,k D R O,k D S D,k A D R,k F A S,k G K J,k J F F,k J Q A,k D S L,k B J K,k B J L,k F B G,k I J K,k J Q E,k G S E,k G J B,k F J M,k G S S,k F E S,k J E B,k I E K,k A J R,k A J S]), ([N E J O,P D J O,N D E J],[k A J R,k A J S]),
  ([N A B D,N D E O,P L S T,P L Q R,N B L M,P D F G,P B F G,P D J O,P K R S,P I J O,N G L M,N E L M,P D I L,N D L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A J R,k D B D,k F T I,k D A G,k E D M,k E G R,k A A Q,k F F L,k D A I,k J I G,k B F K,k B Q K,k E B T,k E E S,k G T O,k J E S,k D A T,k F F F,k G L A,k J F S,k I A E,k G T E,k I F B,k G J A,k G J D,k G K K,k F I A,k F J M,k G R S,k I G I,k G S S,k F D J,k D D G,k I K L,k I K R,k G O G,k J O K,k G S E,k D A Q,k G K O,k G D J,k F E S,k E M Q,k J E B,k G L T,k I O J,k A L E]), ([P A B D,P D J O,N F G I,N E L M,P L Q R,P G I L,P L S T,N G L M,N A L M],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k G E F,k D A G,k E G R,k A A Q,k D A I,k B Q K,k G S E,k I J K,k I K R,k E J D,k E J M,k D J G,k D J M,k G R S,k F O Q,k F Q F,k E S B,k J F S,k G S S,k E A E,k G D I,k G Q M,k D F G]),
  ([P D J O,N F G I,P L S T,P L Q R,P K R S,N G L M,N E L M,N D L M,N B L M,P G I L,N A L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k J Q J,k F T I,k D G G,k D K R,k D T M,k F S S,k D A G,k D Q E,k D T K,k E G R,k A A Q,k D B D,k D A I,k E F R,k J I G,k F F L,k A M M,k A T S,k B Q K,k D T A,k A M L,k G T D,k G T O,k F B S,k J Q I,k D A T,k J Q G,k A K B,k A K F,k G L R,k F F F,k F D F,k F D J,k E M Q,k J F S,k I G I,k I K R,k I F B,k A K E,k G K K,k G D J,k D D G]), ([P E G I,N E L S,P E I M,P B D J,N A L M,P K R S,N E L Q,N B L M,P G I M,N F G I,P G J Q,N A B D,P L S T,N E L M,N D L Q],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k G L E,k F T I,k B A B,k D K R,k D Q F,k B S A,k D A G,k E G R,k A A Q,k J O I,k B R T,k J I G,k G K S,k D O R,k E B T,k J O F,k G G L,k B A I,k D M F,k G O J,k I K I,k I G J,k I R K,k G G M,k D D M,k G E K,k F T R]),
  ([N E G I,P E G L,N B L M,P E J O,P L S T],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D E E,k D J G,k D A G,k E G R,k A A Q,k E R M,k G K J,k D A I,k J E B,k B Q K,k I E K]), ([N A B D,P E J O,P L S T,N A L M,P K R S,N F G I,P G J Q,N E L M,N B L M,P G I L,P L Q R,N D J O,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A R,k D B B,k D B D,k F T I,k B A B,k D K R,k D T M,k D A G,k A A Q,k F F L,k D Q A,k J I G,k D O R,k E B T,k J E S,k G I G,k G I Q,k F I A,k F J M,k I E F,k J Q M,k F O Q,k I D G,k J O I,k J F S,k E A E,k I F B,k G K S,k G L E,k J Q L,k G O J,k E L J,k D B I,k J O S,k I G G]),
  ([N D E L,N G M Q,N B D F,N E L M,P D F G,P F J K],[k A A B,k A A G,k A A M,k A A O,k G Q L,k G O T,k D A G,k E G R,k D F D,k D A I,k I O J,k B Q K]), ([P E G I,N D E I,N F G I,P I R S,P L S T,P L Q R,N E L M,P A B D,N A L M,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k F O Q,k F T I,k D K R,k D Q F,k D A G,k E G R,k A A Q,k E G F,k J F S,k J I G,k D K G,k E A E,k E B T,k J O F,k A R K,k G F E,k D T Q,k F Q G,k G A B,k J Q Q,k E J L,k E J M,k I G J,k I K E,k G O F,k I R J,k D F D])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P E J O,N F G I,N B L M,P L S T,N A L M,N G L M,P L Q R,N E L M,P G I L,P K R S,P G J Q,N D L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k J Q K,k F T I,k B A B,k D Q F,k D T M,k F S S,k B S A,k D A G,k A A Q,k J Q O,k B A A,k B R T,k D Q A,k J I G,k E I J,k I E R,k B R F,k D O R,k E B T,k J E S,k D I G,k E J F,k E K K,k I D E,k D F M,k B A D,k J G G,k E A O,k J Q R,k J M G,k J Q M,k B G F,k I A R,k I B G,k F S T,k D I O,k I Q A]), ([P A B D,N I M Q,N G L M,P F J K,N F I J,P D E G,P E F G],[k A A B,k A A G,k A A K,k A A M,k A A O,k E I J,k E I T,k D A G,k E G R,k D I G,k I A R,k D A I,k I B G,k D I O,k B Q K,k I Q A]),
  ([P G I K,P D E G,P K S T,N B L M,P L S T,P G I L,N A L M,N F G I,N D J O,P I K Q,N J Q R,P L Q R,N G L M],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B G M,k J B J,k B A B,k D Q F,k D T M,k F S O,k G K J,k D Q B,k B S J,k A A Q,k B G A,k B G K,k B A A,k A S F,k B S K,k B R L,k F L L,k F A T,k D T B,k E D A,k J F E,k J Q S,k F B S,k B G J,k D D I,k F S T,k J Q T,k J Q E,k A S D,k E O O,k I L J,k B J L]), ([P E G S,N E G I,P I S T],[k A A D,k A A K,k A R O,k D J G,k I L I,k F B G,k B I J]),
  ([N E G I,P G I L,N A L M,N G L M,P L S T,N F L M,N F G I,N D J O,P I K Q,N J Q R,N B L M,P L Q R,P K S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k F T I,k D J G,k D Q F,k F S S,k D A G,k A A Q,k G K J,k J R A,k D Q A,k J I G,k D S B,k E B T,k B L S,k I A I,k J R B,k J Q E,k E I J,k J M G,k D I O,k D J A,k I O O,k A O M]), ([N F G I,N J Q R,N B L M,P L S T,P L Q R,N E L M,N G L M,N F L M,N A L M,P K S T,N D L M,N K Q R,N I L M],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k E A A,k B A B,k D K R,k D T M,k B S J,k E G R,k A A Q,k E A M,k B S K,k B Q I,k J F F,k B R L,k J Q K,k J Q S,k D O S,k D T B,k E D A,k J F E,k J R D,k A S L,k F B S,k F O Q,k I D G,k D D I,k D K K,k J F S,k D T Q,k J G G,k E A E,k A S S,k A R M,k G L E,k A R L,k F Q G,k G E S,k G O F,k J Q R,k D A M,k D B B,k G K O,k G G M,k I O J,k G E K,k D D M,k F T R]),
  ([N E I K,P F I M,N B L M,P G J K,N E F G,N B E G,N A L M,P E I M,N F L Q,P D J K,P B D J],[k A A G,k A A K,k A A L,k A A M,k G G M,k G K K,k D A G,k G E K,k D K A,k E G F,k D B F,k D B I,k I R A,k G L B,k I A G]), ([P G I M,N D J O,P L S T,P K R S,N A B D,N B L M,N F L M,N G I K,N E L Q,N A L M,N F L Q,P E G M,P F G I,N D L M,N E L M,P E G I],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D B B,k B G G,k A R L,k B B A,k G R D,k I D B,k G L E,k B F Q,k B S A,k D A G,k E F L,k I B Q,k A A Q,k B A S,k B B S,k D A K,k B I O,k B R T,k D A I,k D Q A,k F B S,k F T B,k F T D,k G K R,k B K A,k A J Q,k B Q E,k D O R,k A M F,k J R F,k D B E,k I G J,k F F M,k D M F,k A M I,k G K S,k G Q O,k A E M,k D A S,k F E I,k G T M,k A J G,k J A A,k J M R,k I D S,k G K I]),
  ([P D E F,P E I K,P I K Q,P E F L,P L S T,N B L M],[k A A G,k A A K,k A A R,k F K G,k G K I,k A A Q,k I E A,k J A A]), ([N E F G,N D E F,P K R S,N G J O,N A B D,P L S T,P D G I,N B E F,N B L M,P L Q R,N A L M,P F I L,N E L M,P I K M,N D E G],[k A A M,k A A O,k D I E,k D I F,k A G G,k E F L,k J J D,k D A K,k I S A,k J M Q,k G K R,k G F M,k J M R]),
  ([N F G J,P D G I,N I L M,N B L M,N A L M,N G M Q,N J Q R,N A B D,P L S T,P K R S,N G I K,N G J O,P E G I,P L Q R,P F G I,N D L Q,N E L M],[k A A A,k A A B,k A A G,k A A L,k A A R,k E A M,k D E J,k F T I,k E A I,k A A Q,k J O I,k G A E,k J I G,k F E O,k E D T,k J O O,k G L A]), ([N D E F,N G J O,P K R S,N A B D,P L S T,P D G I,N E F G,N B L M,P L Q R,N A L M,P F I L,N E L M,P I K M,N D E G,N F J O],[k A A B,k A A R,k D I E,k J R J,k D I O,k J J D,k F F S,k E D A]),
  ([N D J O,P F I L,N J Q R,P L S T,N B L M,P K R S,P L Q R,N A L M,N A B D,N E L M,N D E G,N F J O,N I L M,N G I K,P E G I,P F G I,N I M Q,N F L M,N D L M],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D B B,k B A J,k D B D,k D A G,k E F L,k E G A,k A A Q,k J J D,k F F L,k D A I,k D Q A,k J I Q,k D O S,k D T B,k E E A,k E E T,k B K A,k B M S,k B M O,k G I G,k G I L,k F B S,k F I A,k F J B,k A J Q,k I G F,k B I I,k D J Q,k F Q G,k J R G,k D M L,k J B D,k D J J,k J R K,k I A M,k F M D,k J R L,k F A F,k G K I,k J A A,k I D Q,k I D S,k D O D,k A J G,k F E O,k D A S]), ([P G I L,N F J O,N B L M,N A L M,N J Q R,N A B D,P L S T,P K R S,N G I K,P E G I,P L Q R,P F G I,N E L M,N I L M,N F L M,N D L M],[k A A B,k A A G,k A A K,k A A M,k A A R,k F O Q,k B A O,k D B D,k F A M,k D A G,k A A Q,k B A L,k J J D,k F F L,k E D E,k J F S,k D T B,k E D A,k E E T,k J R M,k F B S,k A L E,k J Q G,k A L F,k I F B,k F E F,k G O J,k A R K,k D A K,k F Q G,k F K K,k G R D,k J R K,k J B D]),
  ([P G M Q,N G M O,P E G I],[k A A G,k A A K,k A A R,k A A Q,k F Q G,k J D M,k D J Q,k F A Q]), ([P D E G,N B F G,N A L M,P F I L,P L S T,N G J O,N E F G,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A G J,k F T I,k G F Q,k E F L,k A A Q,k E T Q,k F I T,k F B E,k J I G,k J F S,k A R Q,k D T A,k D R E,k F B S,k G E M,k D D I,k F T S])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N G J O,N F J O,P K R S,N A B D,N B L M,P L Q R,N A L M,N E L M,P L S T,N J Q R,N I L M,N G I K,P E G I,P F G I,N F L M,N D L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k D B D,k J R O,k F T I,k E D F,k A A Q,k F F L,k D M J,k B Q G,k J I G,k B Q F,k E B T,k E D T,k E E S,k B J A,k J R Q,k J R K,k F I F,k F K K,k F M D,k I M E,k D A K,k J R R,k F E F,k D J J,k J R L,k A L F,k E T Q,k A L E,k I A G,k J R M,k B D R,k F S F]), ([N F J O,N G I K,N I L M,P L Q R,P Q R T,P K R S,N B L M,N A L M,N E L M,P L S T,N J Q R,N A B D,P E G I,P F G I,N F L M,N D L M,N G L M],[k A A A,k A A B,k A A G,k A A M,k A A R,k J R O,k J R S,k F T I,k D A G,k A A Q,k E D E,k J I G,k J A T,k D O R,k E B T,k F J S,k F L I,k G I T,k G Q I,k D B B,k A L F,k A L E]),
  ([N B I L,P B D G,N A B D,N G M Q,N I L M,P D J K],[k A A B,k A A G,k A A M,k A A O,k G J F,k G I T,k D A G,k E G R,k D B B,k D A I,k G S T,k B Q K]), ([P G J O,N D E G,P L S T,N A B D,N B L M,N F L M,N G I K,N A L M,P F G I,N D L M,N E L M,P E G I,P L Q R,N G M Q,N I L M,P K R T],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k D B D,k D J R,k F T I,k D A G,k B S K,k E G R,k A A Q,k F F L,k D A I,k J B O,k J I G,k B Q K,k J G J,k D O R,k G T M,k D A Q,k J S A,k F J S,k J A T,k F O Q,k J F S,k J B D,k G K S,k I B D,k J O R,k F O F,k D B B,k J R G,k G I G,k F I A]),
  ([P D E F,N D E O,N A B D,N J Q R,P E G J,P L S T,N B L M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k F T I,k G K I,k D A G,k E F L,k A A Q,k D A I,k J I G,k B K A,k E E S,k I A M,k F A F,k J A A,k I D Q,k I D S,k D O D,k A J G,k F E O,k D A S]), ([N D E F,P D G I,N A L M,P I K Q,N G J O,N B L M,P I K M,P L S T,P K R S,N D F K,N A B D,N E F I,N E F G,P L Q R,P F I L,N E L M,N D E G],[k A A A,k A A B,k A A G,k A A M,k A A R,k J M R,k A G M,k D I G,k D I E,k J R J,k D A G,k A A Q,k J J D,k E F E,k D O S,k E E T,k G O L,k F E O,k F G A,k F G B,k D D Q,k I Q T,k J A A,k D J S,k D J F,k F G G,k G E I,k G A F]),
  ([N D E G,N G M Q,N J Q R,P L S T,N B L M,P I K Q,N A L M,P L Q R,N E L M,N G I K,P F J O,N F L M,P F G I,N D L M,P E G I,N A B D,N I L M,P K R T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k D B D,k J S B,k F T I,k D A G,k B S K,k E F L,k A A Q,k F F L,k B B M,k D J J,k E F E,k E G F,k J I G,k B B O,k G T K,k B K T,k E E S,k I Q I,k D A M,k F M D,k I A M,k I M E,k G K R,k F O F,k J M Q,k I A G,k I R A,k D M F,k J S E,k F A F,k J R I,k J S D,k I T O,k A J I,k I G S]), ([N G M Q,P F J O,P L S T,P E G I,N A L M,P L Q R,N A B D,N I L M,N J Q R,N B L M,P I K Q,N E L M,N G I K,N F L M,P F G I,N D L M,P K R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D B D,k J S F,k F T I,k E G R,k A A Q,k F F L,k A D S,k F A M,k G K J,k B Q I,k J I G,k G T K,k I O J,k D O R,k E E S,k D A M,k A O I,k J S A,k G K O,k A O J,k F J S,k I O O,k J A T,k D L A,k J R R,k F I F]),
  ([N G I K,P E G I,P L S T,N I L M,P K S T,N A B D,P M Q T,N A L M,P L Q R,N J Q R,N B L M,N E L M,N F L M,N D L M,P Q R T,N G L M,N K Q R],[k A A G,k A A M,k A A O,k A A R,k E E D,k J R E,k B S J,k E I I,k J I R,k A A Q,k B S K,k B T R,k J R T,k J S G,k F L F,k F Q G,k J D M,k J E I,k J R Q,k D A R,k A R M,k B L S,k J B F,k F E M,k J F S,k D M J,k F O Q]), ([P E G I,N A B D,N J Q R,P L S T,N B L M,P L Q R,N E L M,N I L M,P K S T,P M Q T,N A L M,N F L M,N D L M,P Q R T,N G L M,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k J R E,k J S I,k B K D,k F T I,k E D Q,k B S J,k D T K,k E G R,k J I R,k A A Q,k A R D,k B A G,k I D G,k B K B,k B S K,k A T S,k B R L,k J I G,k A R B,k B A E,k F K I,k J F E,k F B I,k D A K,k B F T,k D E O,k D M E,k D J S,k F E A,k B F S,k G D G,k F E J,k A Q S,k D L G,k E M Q,k I Q G,k G L R,k G K R,k J S D,k J M R]),
  ([N A B D,N J Q R,P L Q R,N B L M,N F L M,P L S T,N I L M,N A L M,N E L M,P K S T,P M Q T,N D L M,P Q R T,N G L M,N K Q R],[k J R E,k J S J,k D S D,k J Q A]), ([N E G I,P F G I,N A L M,P A B D,P L S T,N I L M],[k A A D,k A A G,k A A K,k A A R,k D S D,k D J G,k A A Q,k F R G,k G A D,k J F S,k G F I,k D S G]),
  ([N D G I,P G J Q,N A L M,P L S T,N I L M,P A B D,P B D G,P L Q R,N E L M,P F G I,N F L M],[k A A G,k A A K,k A A R,k D M J,k J S L,k A A Q,k F R G,k J F S,k D M M,k I B D,k I D B,k E I M,k F O F,k F T T,k D I B,k J M M]), ([N I M Q,P E F I,N A L M,P A B D,P B D G,P G J Q,P G J K,N E I K,P F J K,N B E G,N G I M],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k D M M,k E E O,k B I L,k D A G,k E G R,k E K F,k B I K,k D A I,k E G F,k J D I,k E K I,k B Q K,k J B E,k J I G,k J B D,k D G D,k D O E,k D G A,k G F F,k I B B,k E J F,k G O F,k J M L,k F M D,k I O R,k F T T,k G F B]),
  ([P I M Q,N B E G,P A B D,P L Q R,N E L M,N I L M,P K R S,P D G I,P L S T,N A L M,N F L M,P B D G,N K M R,P Q R T],[k A A B,k A A G,k A A R,k E K D,k G A O,k E E T,k A A Q,k E E A,k B M R,k J F S,k J G L,k B L A,k E R T,k J M E,k I B B,k D G A]), ([P B D G,P A B D,N A L M,P L Q R,N E L M,N I L M,P K R S,P L S T,N F L M,N K M R,P Q R T,P F G I,N J Q R],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k G E G,k J S L,k A B A,k E G G,k E G R,k E D A,k E E T,k A A Q,k E I R,k B R G,k B Q I,k B I L,k E K G,k B I K,k D O D,k E K I,k J S M,k A L J,k A L O,k E K F,k G A O,k G A S,k D O K,k J D M,k G F G,k G F K,k D J R,k G E J,k J S Q,k J B D,k J S O,k D G A,k I A G])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N G J O,P A B D,N E L M,P I K M,N A L M,N J Q R,P I K Q,P K R S,P L S T,P L Q R,N B D G],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D F I,k A B A,k A D R,k G E F,k B S A,k D A G,k E F L,k A A Q,k D G A,k B R T,k D A I,k F T L,k B K A,k E B T,k E E S,k B E L,k G Q B,k I A M,k I B B,k B E K,k E J L,k E J M,k E I M,k E J F,k I K R,k G O B,k G O G,k G S A,k G S D,k E K M,k I G J,k I K L,k E A M,k D F L,k F M D,k D F Q,k I Q F,k I R O,k G F D,k I D E,k G A I]), ([P G I M,P G J O,P A B D,P L Q R,N E L M,P F G I,N F L M,P E G I],[k A A G,k A A K,k A A M,k A A O,k I D B,k I B D,k D A G,k E G R,k E I M,k F O F,k D A I,k D I B,k B Q K,k I Q R]),
  ([P K S T,N I L M,P L Q R,N E L M,P L S T,N A L M,N F L M,P Q R T,N B L M,P M Q T,N D L M,N G L M,P M S T],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k J Q F,k E G G,k B S J,k E G R,k J I R,k A A Q,k B R O,k B S F,k B S B,k B S K,k B Q K,k B R Q,k E D B,k E F A,k J G T,k B R I,k E D Q,k J R E,k J S K,k G E F,k J S L,k J S R,k D F G,k J L T,k E D S,k E E D,k J S S,k J B O,k J S T,k B L R,k J B D,k B L S,k J F S,k J G L,k F L A,k J M B,k J A T,k D K D,k I B A,k F S E,k E J I,k D R A,k I M E,k I L R,k E I K,k J D M,k D I B,k D I O,k I B K,k I O J]), ([P E G I,P I S T,N I L M,P A B D,P L Q R,N E L M,P I Q T,P K R S,P I K R,P L S T,N A L M,P G J O,N F L M,P I L S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k F O Q,k F T I,k B I S,k D A G,k E G R,k A A Q,k D M J,k D A I,k J I G,k J M B,k B Q K,k E B T,k D K D,k J A T,k I B A,k E J I,k F S E,k I L R,k D R A,k I M E,k J D M,k E I K,k D I B,k D I O,k I B K,k I O J]),
  ([N G I M,P G J O,N I L M,P L S T,N A L M,N G L M,P L Q R,N E L M,P K R S,P A B D,N F L M,P Q R T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k F T I,k E G R,k J I R,k A A Q,k J D A,k B Q K,k J I G,k B M Q,k J B D,k J B I,k B O A,k B K R,k J F S,k J G Q,k B G F,k B L G,k J T B,k D S D,k J M G,k E T B,k D K D,k G B A]), ([N E I L,P G I M,P A B D,N A L M,P L S T,N I L M,N G L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A R,k D K D,k I B L,k F T I,k A A Q,k G A R,k A I R,k J S L,k F S T,k J I G,k E S L,k D Q F,k E B T,k J Q T]),
  ([N E G I,N I M Q,P A B D,N G L M,N A L M,P L S T,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A R,k J S L,k F T I,k D J G,k A A Q,k B A B,k D Q F,k J I G,k B A A,k E B T,k J Q T]), ([P G J O,P A B D,P L S T,P L Q R,N E L M,N A L M,P K R S,N G L M,N D L M,N B L M,N F L M,N I L M,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k J T D,k F T I,k A A Q,k B G R,k J T E,k F S T,k J I G,k E J F,k J T F,k D O R,k J S T,k E K K,k D T M,k J Q J,k J Q R,k D F M,k J G G]),
  ([N F G I,P A B D,P L S T,P L Q R,N E L M,N A L M,N G J O,N I L M],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A O,k A A R,k E A A,k F T I,k B A B,k D Q F,k D T M,k A A Q,k B B O,k E A L,k E I J,k J I G,k B B M,k J G G,k E B T,k D I O,k I A R,k I B A,k E I T,k E J F,k D J G,k J Q R]), ([P A B D,N E L M,N A L M,N J Q R,P L S T,P L Q R,N K Q R,N I L M,N F L M,N K M R,P Q R T,N G L M,N D L M,N B L M],[k A A D,k A A K,k A A L,k A A M,k A A O,k A A R,k E D Q,k G E F,k E G G,k B O J,k B R G,k E G K,k J T G,k J T I,k J S L,k J S R,k D F G,k J L T,k E D S,k E E D,k J S S]),
  ([N G I K,N G J O,N A B D,N B L M,P L S T,P K R S,N A L M,P L Q R,N E L M,P E G I,N I L Q,N I L M,N J Q R,N F L M,P F G I,N D L M,P Q R T,N G L M,N K Q R],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D B D,k J R S,k E E D,k B S A,k D A G,k E F F,k E F L,k A A Q,k F F L,k B B M,k B R T,k E F E,k B E T,k B Q G,k B R L,k B B O,k G T K,k I O O,k B E S,k E E A,k E E T,k I S A,k D A M,k B B J,k F I F,k F M D,k G K R,k F R S,k J M Q,k J R R,k J S G,k D J J,k E E E,k I A G,k I A M,k I T O,k F O F,k F A F,k I R A,k J S E,k D M F]), ([N G J O,N I L Q,N J Q R,P L S T,N B L M,P K R S,P L Q R,P F G I,P E G I,N E L M,N A L M,N A B D,N I L M,N F L M,N D L M,P Q R T,N G L M,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k J T K,k B K D,k F T I,k E D Q,k E F F,k D T K,k J I R,k A A Q,k B A G,k F A L,k I D G,k B K B,k A T S,k B R L,k J I G,k B A E,k D J J,k F K I,k J F E,k D A K,k D E O,k D M E,k F E A,k G D G,k F E J,k D L G,k E M Q,k I Q G,k G L R,k G K R,k J S D,k J M R]),
  ([N I L Q,P F G I,N E L M,P L Q R,P E G I,P K R S,N A B D,N B L M,N F L M,N A L M,P L S T,N D L M,N K S T,N J Q R,N I L M,P Q R T,N G L M,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k D B D,k J T L,k F T I,k E G R,k A A Q,k F F L,k B Q I,k J I G,k G T M,k J A T,k A L G,k D A Q,k F O Q,k D A T,k J F S,k J B D,k A R M,k G K S,k I B D,k I D B,k F Q G,k D M E,k F O F,k J E S,k I Q R,k G L A,k I D G,k D D T,k D O M,k A D I,k B L O,k E S B,k J O R,k J R G]), ([P I L Q,N A B D,N I L M,P D J K,P L Q R,P Q R T],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k F J T,k F Q Q,k J G O,k E G R,k J I R,k A A Q,k G I T,k G J E,k D K D,k B Q K,k D B B,k F B R,k G S E,k I J R]),
  ([P E G I,N B L M,N A L M,N A B D,P L S T,P K R S,N E L M,P L Q R,N D L M,N J Q R,N G L M,N I L M,N F L M,N K S T,P Q R T,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D B D,k F T I,k E G R,k A A Q,k F F L,k B Q I,k B R L,k J I G,k D O S,k D T B,k E D A,k J T O,k F B S,k J T M,k B A B,k D K R,k D Q F,k D T M,k E A A,k E A M,k J O F,k F O Q,k J Q K,k J O I,k J Q S,k D T Q,k J F S,k A J Q,k D B B,k A S L,k E A E,k A S S,k A R M,k G K S,k G L E,k G G M,k J O K,k A R L,k F Q G,k G O J,k G K O,k G E K,k I O J,k F T R,k D D M]), ([P L M Q,P L Q R,P L S T,P Q S T],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D A J,k E G R,k A A Q,k D A B,k E T J,k F K D,k F L L,k F Q T,k F S K,k F T E,k F T M,k D A A,k D A D,k J T A,k B R S,k B S I,k B R R,k J G T,k B S F,k B O J,k J T J,k E G K,k J T Q,k D J G,k D R O,k D S D,k G K J,k J F F,k J Q A,k J Q K,k J Q E,k A S J,k F B G,k I L L,k B J T])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P B D J,N E F J,P G I L,P I L M,P E F G,P D J K,N D E J,N F G L,P I K Q,N E G L,P L Q R],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k G I Q,k D A G,k E G R,k F J M,k D A I,k E G F,k I O D,k B Q K,k I E F,k I O F,k D D I,k D I O,k G A A,k E M A,k G F R,k G I A,k D Q R,k J B M]), ([N E G I,P B D I,P L Q R,P I L M,P M S T,N D E J,N A B D,P G I L,P E F G,P D J K,P I K Q,P D F G,P G L M,P F J K],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k D J G,k F S S,k B M B,k J E R,k D A G,k E G R,k F B A,k B Q O,k D A I,k I A R,k D E R,k B Q K,k A G R,k D A M,k F D S,k J T S,k D B B,k G T D,k J Q G,k G K A,k I E F,k F J M,k J E F,k G B S,k E M I]),
  ([P D J O,N A B D,P I L M,P E G I,P G J K,P K R S,N F G I,P M S T,P B D I,N I L Q],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k E A D,k D T M,k B S A,k D A G,k E G R,k A A Q,k A R I,k F O K,k B R T,k D A I,k A R G,k J I F,k B Q K,k F B J,k J F F,k G T D,k G J K,k F I B,k G S E,k I G O,k F D K,k D T Q,k D T T,k I G R,k B L O,k G O G,k I L A,k D A Q,k G T T,k F E K]), ([N A B D,P G L M,P I L M,P D J K,P F J K,N F G I,P L Q R,P G J K,P K R S,P M S T,N D E J,P A J K],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k G B Q,k I M D,k D K R,k D Q F,k D T M,k B S A,k D A G,k E G R,k F F L,k F S R,k F S S,k B R T,k D A I,k J I F,k B Q K,k J F F,k G T O,k D A T,k J T T,k A R I,k F G D,k K A A,k A R G,k D B B,k F B J,k G I G,k F I A,k I G E,k D T Q,k I G J,k G G M,k G O F,k E L D,k D B I,k J O S,k I G G]),
  ([P E G I,P I L M,P M S T,P L Q R,N F G I,P F J K,P A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A M Q,k B K D,k I M D,k D G G,k D K R,k A B A,k D A G,k D A E,k E G R,k B O B,k F M G,k B K B,k A R I,k B G T,k E R F,k F O L,k I D I,k D A I,k F Q F,k B G S,k G A B,k J I A,k E J K,k B Q K,k D F B,k B O I,k G O T,k G O S,k E G K,k D F D,k I O F,k I R J,k I R Q,k G J M,k B L Q,k E L K,k B L O,k I L A]), ([N F G I,P L Q R,P M S T,P F J K,P D J K,P G J K,N D E J,P A J K,N K L R,N L M Q],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k I M D,k B A B,k D Q F,k D T M,k E G T,k D A G,k E G R,k F S S,k B A A,k B T S,k D A I,k B M E,k B Q K,k E A E,k J F A,k B G S,k F S Q,k B R A,k B O J,k E G K,k K A B,k A B A,k E I J,k K A D,k D I G,k D F T,k D J G,k E K T,k E J A,k I A R,k I B T,k D I O,k I O O]),
  ([N E G I,P A B D,P I L M,P F G I],[k A A D,k A A I,k A A K,k D J G,k D S E,k G A D,k E S E]), ([P G I L,P A B D,P I L M,P G J K,P F G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B A O,k F L O,k F R B,k I M O,k K A F,k J E R,k A B A,k D A G,k E G R,k A A Q,k B A L,k I B R,k I D I,k B Q O,k D A I,k E I O,k F O G,k E J K,k D O Q,k B Q K,k D I B,k G Q B,k G O L,k I R F,k E K O,k D D Q,k D F I,k E Q K,k F T T,k D M E,k E Q Q,k I R G,k D F R]),
  ([N G J O,N E F G,P D G I,P A B D,P I L M,P G J K,N D E G],[k A A B,k A A K,k D Q I,k D J J,k A B A,k I M E,k I A M,k I B B,k B E A,k A T B,k B D S,k A T A,k E K O,k E J K,k G Q B,k D F I,k F T T,k G F M,k E Q Q]), ([N E F G,P A B D,P G J K,P L Q R,N G I L,P I L M,N D E G],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k D M K,k D A G,k E G R,k K A I,k D A I,k B Q K,k J A T,k F S E,k D R B,k I M E,k E I K,k D I B]),
  ([P G J O,N G L Q,P E F G,N D E F,P M S T,P F J K,P L Q R,N G I L,N L M Q],[k A A B,k A A G,k A A I,k A A M,k A A O,k D A G,k E G R,k D A I,k B Q K,k J A T,k J B L,k F Q O,k J F T,k D E G,k I B A,k E S A,k D I O,k I D A,k I O F]), ([P A B D,P I L M,P F J K,P G J K,P M S T,P L Q R,N L M Q,P F G I,P D J K],[k A A B,k A A G,k A A K,k K A F,k K A G,k E I R,k G O M,k K A J,k F Q F,k A G I,k F M D,k K A K,k D J J,k E R J,k I B B,k J M L,k A T B,k G O T,k A T A,k E J K]),
  ([P D F J,P I K Q,P B D I,P K R S,P E L M,P A D E,P L S T,N A B D,N D E I],[k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k A T K,k E D M,k A A Q,k F Q S,k E B T,k F E F,k G O F,k G O T,k D A O,k E Q A,k G D O,k I K L,k E M R,k I A B,k G M J]), ([N G J O,N D E F,P F G I,N D L Q,N A B D,P L S T,N G I K,P E G I,P M S T,P I L M,N F G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k A A O,k A A R,k B B O,k D E J,k D L A,k B M B,k J E R,k E A I,k B T O,k D A E,k B O B,k B B M,k E S E,k G A E,k B Q O,k B T Q,k D A F,k E D D,k D I O,k D M K,k E B S,k F O B,k I B A,k A T B,k F B J,k F Q L,k F Q M,k A T A,k A I K,k G A G,k B O R,k J I F,k D J J,k B O I,k E E D,k F G F,k E G K,k K A M,k D A M,k J O S,k G F O,k E L D]),
  ([P E F G,N G I L,P Q R T,P M S T,P L Q R,N L M Q,P L S T,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k F T F,k E F I,k D M K,k D S E,k E A B,k E G R,k J I R,k B Q R,k B G B,k E T K,k B Q K,k D E S,k D O R,k E B T,k E E S,k F M D,k K A L,k G B Q,k F F L,k K A O,k G T M,k J A T,k K A K,k D A Q,k J G O,k J D L,k F E M]), ([P G J O,N G L Q,N A B D,P M S T,P D J K,P L Q R,N D L Q,N G I L,N L M Q],[k A A B,k A A G,k A A I,k A A M,k A A O,k D A G,k E G R,k D A I,k B Q K,k G T M,k J A T,k J B L,k D A Q,k F J S,k J F T,k D D A,k G I T,k E M L,k D B B,k G K F,k G S S])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N E G J,N B F G,N D E J,P I L M,P F I L,N G J O,P E G I],[k A A K,k A R R,k D J J,k A R Q,k G F Q,k D D I,k E L M,k F T S]), ([P B D G,N B E I,P I K Q,P L Q R,P D J K,N D F I,N A B D,N G J O,P D G I,N B E F,P G J K],[k A A B,k A A G,k A A M,k G F M,k B I Q,k F E O,k D A G,k A L S,k D D Q,k E F J,k A L R,k G A F,k D B B,k G G M,k G I G,k E L I,k I G B,k I G J,k D L J]),
  ([P A B E,P B D F,P L Q R,P F K Q,P L S T,P K R S,N A B D,N G J O,P I K Q,N D F I,P D G I,P F L M,P E F L,P I L M,P E I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A R,k E K O,k E L D,k F T F,k B M B,k J E R,k F A D,k B F B,k B Q O,k D O Q,k E E R,k K A T,k J M R,k G I E,k G L S,k A B F,k E M Q]), ([N G I L,P I L M,P L Q R,P L S T,P M S T,N L M Q,P Q R T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K A Q,k F T F,k E F I,k E G S,k B I B,k D M K,k D S E,k E A B,k E F L,k E G R,k J I R,k B Q R,k B G B,k B I A,k B Q K,k D E S,k D O R,k D T A,k E B T,k E E S,k D Q L,k F B S,k K A L,k F R R,k J J D,k G B Q,k B O J,k F F L,k E G K,k K A R,k D Q I,k F I F,k F K K,k I M E,k D A K,k B E A,k F S D,k K A S,k F E B,k B D S,k J I F,k I A M,k I B B,k E E D,k A Q K,k F A D,k F O F,k F B J,k A Q J,k D D B,k D I F,k I S B,k K B A,k D B F,k F F Q,k D I G,k I Q T,k D J S,k F G G,k G A F,k D D Q,k G O B,k G Q B,k G M L,k G D O,k E M R]),
  ([P D G I,P E L M,P A D E,P B D F,P F K Q,P L S T,P K R S,N A B D,N D E F,N G J O,P I L M,P G I L],[k A A B,k A A G,k A A R,k E Q K,k F E K,k J A L,k A A Q,k D D Q,k J M R,k G Q B,k G M E,k G D O,k E M R]), ([P E G J,N G J O,P I L M,P G I L,P L Q R,N A B D,P F G I,P L S T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k B A O,k F K J,k F L O,k F R D,k I M O,k A Q T,k B F R,k B I R,k D A G,k E F F,k E F L,k J A L,k B A L,k J J D,k D A K,k J I F,k I D I,k E F E,k E F J,k I A M,k I B B,k B O J,k D O S,k F A D,k F O F,k E G K,k D D B,k D I F,k I S B,k K B D,k A L Q,k D M E,k A L R,k I Q T,k J F F,k D B B,k D I G,k I Q Q,k G I G,k F F Q,k D M F,k F I A,k D B F,k I G J,k E L D,k G G M]),
  ([N G J O,P I L M,P L Q R,P F G I,N A B D,P G I L,P L S T],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k B A O,k F I D,k F R D,k K B E,k B I R,k D A G,k E F F,k B A L,k J J D,k J I F,k A R R,k D E F,k D G A,k D J J,k E F J,k D O S,k D T B,k A R Q,k E R F,k A D R,k F B S,k D R O,k F E K,k D D I,k J Q G,k J F F,k F T S,k D B B,k E L M,k G I L,k G G S,k E L S,k I Q Q,k I R A,k D M F]), ([N E G I,P A D E,P I K Q,P L Q R,P D J K,N A B D,N D E J,P I L M,P F I L,N G L Q,N B F G,P F G I,P G L M],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k A A O,k D E E,k D J G,k D S E,k D A G,k E G R,k A D A,k E O L,k F T S,k D A I,k E G F,k E Q K,k E L M,k B Q K,k I E F,k J Q G,k D B B,k G G S,k G I L,k E L S,k I Q Q,k I R A,k D M F]),
  ([P E F M,N D G I,N A B D,P F G I,P D J K,P I L M,P F I L,P M S T,P K R S,N B F G,N E F G,P G J O,P I K Q],[k A A G,k A A M,k A A O,k A A R,k B S A,k D A G,k E G R,k A A Q,k B R T,k D A I,k F O G,k B Q K,k I R B,k I R F,k D M F,k D M I,k D B O,k D D T,k I R I,k B L O,k E L M,k E R D,k G G S,k J A B,k D B B,k G T T]), ([P I L M,P L Q R,P M S T,P L S T,N L M Q,P Q R T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K B B,k F T F,k B T O,k E G R,k J I R,k B O B,k B G T,k F S R,k J A L,k B Q R,k F T G,k B Q K,k B G S,k J G S,k J I F,k B O G,k D E S,k D O R,k D T A,k E B T,k B O K,k F B S,k E G K,k K A E,k B A O,k F I D,k F L O,k K A G,k B A L,k F R R,k G B Q,k K B F,k F F L,k G T M,k D A Q,k F E K,k D M E,k J F F,k K B I,k I B R,k D J G,k K B G,k F B A,k D D I,k I E F]),
  ([N A D E,N L M Q,P G J K,P F G I,N I J O,N D E G,N D E J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A D B,k D D F,k D D I,k B F T,k E D O,k A A T,k E G A,k B O B,k I A M,k A S M,k B F S,k I F S,k A B A,k F B O,k D D Q,k A D D,k G A G,k G Q B,k D D S,k D E J,k F D D,k F E T,k F K K,k F M D,k J G S,k D A K,k D D B,k E D Q,k A E F,k F A D,k D G K,k I Q K]), ([P D E F,P I J Q,N L M Q,N I J O,P E F L,P F I L],[k A A K,k E T Q,k F A D,k D Q O,k I Q K]),
  ([P D J O,P B D F,P F K Q,P L S T,P K R S,N A B D,N D E F,P A D E,P E L M,N I J O],[k A A A,k A A B,k A A D,k A A G,k A A R,k A M A,k B F T,k D G O,k A A Q,k A M B,k B F S,k F E T,k G Q D,k A E K,k G D O,k J M R,k E M R,k G M E]), ([P D F K,P E L M,P A D E,N E L Q,P F K Q,P B D F],[k A A G,k A A R,k G R R,k G M E,k A A Q,k G D O,k E M R]),
  ([N E F G,N D E F,N A B D,P L S T,P L Q R,N I L M,P M S T,N K Q R,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A G J,k D D B,k D I B,k D I F,k J E T,k E F M,k D A G,k E F L,k E G R,k A G G,k B O M,k D O T,k E F B,k D A I,k I S B,k D A K,k E G K,k G O L,k B K A,k B Q K,k F O F,k I Q J,k J F A,k I Q R,k A Q K,k F O E,k D M E,k A Q J,k J F K,k K B M,k I R O,k D B B,k F E A,k G I G,k A G K,k D L G,k F I A,k D J S,k F M G,k K B O,k F G G,k J M R,k F E O,k G F M,k D D Q,k E K O,k G A F]), ([P I K Q,N A B D,P L Q R,N I L M,N L M Q,P L S T,P M S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k E B J,k E E G,k B K F,k F T F,k D A G,k B T O,k E D M,k E G R,k B Q R,k D A I,k F T G,k D E S,k D O R,k D T A,k E B T,k E E S,k B Q K,k F B S,k J F A,k K A E,k B F T,k D R O,k B A J,k F R G,k B F S,k F A M,k J J D,k J F O,k J F R,k D J J,k K B K,k B O J,k I A M,k E G K,k K B L,k K B Q,k F M D,k D E J,k D L A,k E A M,k G A E,k G D E,k F D M,k G O Q,k I F M,k E M Q,k D A O,k E O T,k G M A,k J F K,k I A B])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N B D F,P B D L,P M S T,N I K Q,N L M Q,P F G I,N A B D],[k A A E,k A A G,k A A M,k A A O,k D A K,k D A O,k E F M,k D A G,k E D M,k F K I,k D A I,k E E D,k B F K,k J I F,k G T G,k F F K]), ([N D E F,N A B D,N L M Q,P M S T,P L S T,P L Q R,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k E E G,k K B R,k F T F,k D A G,k B T O,k E F L,k E G R,k B Q R,k D A I,k F T G,k D E S,k D O R,k D T A,k E B T,k E E S,k B K A,k B Q K,k G B Q,k G O L,k F B S,k J F A,k K A E,k B F T,k K B S,k B F S,k F D M,k D L A,k F M D,k D I F,k K B Q,k I Q J,k J I F,k F O E]),
  ([P D E F,N L M Q,N K M O,P M S T,N I J O,P E F L,P F I L,P F K L],[k A A D,k A A G,k A A K,k A A R,k K B L,k F A B,k F A G,k E D Q,k D R G,k J G R,k J A G]), ([P L Q R,P L S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k J T R,k F T F,k D A J,k D A G,k E G R,k D T G,k E D G,k E I A,k B Q R,k J I R,k E F R,k E G F,k D A D,k E E S,k B Q K,k B S L,k B R F,k K B J,k D S R,k E B I,k E E F,k J F A,k B F T,k D M E,k D R O,k B F S,k F A M,k D J J,k I A M,k K D A,k K B T,k E J F,k E J J,k E K E,k D J S,k D K L,k D F I,k G Q B,k E J K,k E J O,k I F Q,k I M B,k E D Q,k J G R]),
  ([N I J O,P A B D,P G J K,N L M Q,P I J Q],[k A A A,k A A B,k A A D,k A A K,k B F T,k D M E,k D R O,k B F S,k E I R,k D J J,k I B B,k E J F,k D J S,k E R O,k I F Q,k G A O,k E J K,k D F I,k G Q B]), ([P D G I,N D F J,P A B D,N G J O,P G J K,P I L M,P A D G],[k A A B,k A A I,k A A K,k E Q K,k D S E,k E I R,k D J J,k K A I,k E R J,k F M D,k J M L]),
  ([P E L M,N G J O,P F J K,P A B D,N D E F,P G J K,P I L Q,P I L M,P E F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k A Q I,k B K D,k B F R,k A B A,k E J K,k D A G,k A A Q,k B K G,k G O T,k G Q B,k E F E,k F O G,k F Q T,k D D Q,k K D D,k K D E,k I R G,k D M K,k I R D,k J B K,k A T T,k B B F,k J M L,k B B M,k E R F,k D I O,k D F T,k I A R,k E K T]), ([N E L M,P I L Q,P F J K,N L Q R,N D E F,P E F L],[k A A B,k A A M,k A A O,k A A R,k E G R,k A A Q,k B S Q,k B S R,k I F J,k I F R,k I S F,k I B A,k D I O]),
  ([P D E G,P G I L,P L R S,P A B D,N D E F,P I L Q,P E F I,P F J K],[k A A B,k A A I,k A A K,k A A M,k A A O,k E I T,k E J B,k E J D,k E G R,k I A R,k I G A,k D I O,k I R R,k E T A,k I J F,k G B A,k D K E]), ([N D G I,N D F J,N F M Q,P A B D,P I L M,P I L Q,P L R S,N D E F,P E F I,P F J K],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k F M G,k D M K,k E G R,k I R D,k K D I,k D K R,k D J G,k E R F,k F O O,k I G Q,k G A B,k E J Q,k D F B,k D F D,k G Q T,k I R R]),
  ([P G I L,P E G I,P I L Q,P A D E,P I L M,P D G I],[k A A R,k I G Q,k G R B,k A A Q,k E Q B]), ([P E M Q,P F G I,N F G J,P G J O,P A B D,P D F I,P I L S,P L S T,N I M O],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k F R G,k E J Q,k D A G,k B T O,k E G R,k A A Q,k D A I,k B T Q,k J B R,k I J R,k B Q K,k E J G,k D K E,k D K F,k E R S,k F Q R,k G A M,k J B D,k D F A,k G Q S]),
  ([N D E G,N D F J,N L Q R,P M S T,P A B D,P E F G,N F G J,P G J O,P L S T,P E F I,P I R S,P D G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k F T I,k D J G,k A B A,k B I S,k D A G,k E F S,k B T O,k E G R,k A A Q,k A A T,k D A I,k B T Q,k J D F,k B S Q,k J I G,k B Q K,k B S M,k B S R,k D O R,k J A O,k B M A,k G O M,k K D D,k J F A,k J F I,k K D K,k B I B,k E A B,k J B R,k B I A,k B M L,k F M M,k B E E,k D L K,k B E D,k K D L,k I G K,k D L E,k E J S,k D F D,k D F E,k I R L,k I S F,k I L D,k G R T,k E J R]), ([P A B D,N D E F,N L Q R,P M S T,P L S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B K D,k F T I,k D A G,k B T O,k E G R,k B O B,k A A Q,k B K B,k D A I,k B T Q,k F T G,k B S Q,k J I G,k B Q K,k B O S,k B R A,k B S R,k D O R,k E B T,k E E S,k B Q A,k B O J,k G O L,k E D Q,k E G K,k K D D,k J F A,k J F I,k K D G,k A Q I,k E J K,k K D F,k F O G,k G O T,k I R F,k I R G,k D I B,k D I G,k K D J,k G Q A,k J B O,k B L Q,k B L O,k K D M,k E I R,k K D I,k D S E]),
  ([P D E G,P G J O,N G M Q,N D E F,P F J K,P E F M,P G L M,P E G I],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A G F,k E I R,k F A O,k F B A,k D A G,k E G R,k A A Q,k I A R,k D A I,k J D A,k B T T,k A G T,k D D E,k D I O,k B Q K,k B T S,k A G R,k G A K,k I O J,k D A M,k E M K,k G K E]), ([P D F G,P B D F,P F G I,P G J O,P F G M],[k A A G,k A A M,k A A O,k A A R,k F D O,k G K E,k D A G,k E G R,k A A Q,k D A I,k F K A,k B Q K,k J B D])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N D F J,P F G M,P D G I,P G L M,P E F G,P G L Q,N G L O,P F G I,P G J O,N A B D,N F G J],[k A A G,k A A M,k A A O,k A A R,k D A M,k A K O,k D A G,k E G R,k A A Q,k K D R,k D A Q,k D A I,k D L E,k B Q K,k I D A,k I G K,k F Q R,k F I B,k J B D,k G J J]), ([P F J O,P G L M,P F J K,N D E J,P D G I,P L R S,P E F G,P G L Q,N G L O,P F G I,P G J O,N A B D,N F G J,N G M Q],[k A A B,k A A G,k A A K,k A A M,k A A O,k D A G,k E G R,k D A I,k B Q K,k I O J,k K D S,k A G R,k G O T,k I I E,k F D I]),
  ([P G J O,N G I L,P L S T,N D E F,N A B D,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k E E K,k F T I,k B I B,k D M K,k D S E,k E A B,k E E J,k B T O,k E G R,k A A Q,k B I A,k B T F,k B T Q,k J B R,k J D F,k B S Q,k J I G,k B Q K,k B S M,k J D E,k D O R,k D T A,k E B T,k B J M,k G O L,k F B S,k J R Q,k K D G,k A Q I,k F O G,k I R F,k D I B,k K D T,k D I O,k I B A,k A S T,k I K M,k F Q R,k F D J,k J B D,k G O T,k B B A,k K D S]), ([N F G J,P I L M,P F G I,N A B D,P I K Q,P K R S,P E L M,P L S T,N G J O,P E G I,N D E F],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A R,k B B O,k D E J,k D L A,k B M B,k J E R,k E A I,k B B M,k E S E,k G A E,k B Q O,k D I O,k D M K,k E B S,k I B A,k F B J,k A I K,k G A G,k D J J,k K A M,k F G F,k D A M,k D D M,k G F O,k F T R,k E L D]),
  ([N B D G,P A D E,P E L M,P B D F,P F K Q,P L S T,P K R S,N A B D,N D E F,N G J O],[k A A B,k A A E,k A A G,k A A R,k D A Q,k J M R,k A T K,k A A Q,k G M E,k F Q S,k E M R,k E E S,k G D O,k G Q B]), ([N G I L,N A B D,P L S T,N D E F,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k E E K,k K E A,k B K D,k F T I,k D M K,k D S E,k E A B,k B T O,k E F L,k A A Q,k B K B,k F T G,k B S Q,k J I G,k B K K,k B R D,k B R A,k B S R,k E E I,k D O R,k E B T,k E E S,k B O J,k G O L,k E G K,k K D G,k K E B,k F K K,k F M D,k I M E,k D A K,k D D B,k D I F,k I Q L,k I S B,k I S E,k K E D,k F E O,k A L S,k D D Q,k A L R,k D B B,k G I G,k A F D,k F I B,k I G M,k G A J,k G F M,k G D S,k G M M,k E M R]),
  ([N E F G,P B D G,P E F L,N K Q R,P G I L,P A D G,P K R S,N L Q R,P B E L,P B F L,P Q S T,P G J Q,N D E F,N G J O],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k D I A,k D I F,k B K D,k E F F,k E F L,k A A Q,k B K B,k I S E,k B S Q,k F J D,k B S R,k I S D,k G L O,k A F M,k A F A,k F J E,k F I B,k I R D,k J F I,k J F L,k D M E,k I R O,k E Q J,k G D D,k E E D,k A B M,k I G L,k E M R,k G F M,k G M M]), ([P D G I,N L M S,P G I L,P D F G,P B D I,N A B D,P K R S,N L M Q,P B L M,N K Q R,P B D G,P A D G],[k A A E,k A A G,k A A M,k A A O,k F E K,k G D D,k E F M,k E G S,k E D M,k J F K,k A B M,k E Q J,k E M R,k D T S,k E E D,k F D M,k G M J,k D A O,k I A B]),
  ([P E L M,P E G L,P G I L,N L Q R,P D F G,P B D I,N A B D,P K R S,N K Q R,P B D G,P A D G,P B E L,P M S T],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k A F D,k F G T,k D A G,k E G R,k E I I,k A A Q,k A F B,k D A I,k F G R,k F G S,k F I B,k B Q K,k B M A,k K E G,k D M E,k D M L,k J F A,k J F I,k B G S,k I G Q,k F B A,k D J G]), ([N D G J,N G J O,N A B D,N J Q R,P G I L,N L Q R,P K R S,N K Q R,N D E F,P F J K,P G J K,P Q S T,P D J K,N D E J],[k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k A L S,k D D Q,k D F I,k D O A,k D O D,k G O L,k A L G,k D A J,k E D M,k A A Q,k A L R,k B Q J,k D A T,k B S Q,k D A B,k A J Q,k D B B,k B F K,k B S R,k D A D,k G I G,k G I L,k K E F,k F M D,k B B O,k D L A,k B B M,k D I O,k I A R,k K E I,k I F I,k I F K,k D M A,k A I I,k F E F,k D A O]),
  ([N E L M,P D G O,N D E F,N L M Q],[k A A G,k A A M,k A A O,k D A G,k E D M,k E F L,k D A I,k B F K,k B K A,k I F K,k I F O,k A I J,k A J G]), ([P D G J,N D E F,N L Q R,P L S T,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K E E,k F T I,k D A G,k D T K,k E F L,k E G R,k A A Q,k D A I,k B S Q,k J I G,k A T S,k B S R,k D T A,k E E S,k F B S,k F E O,k G Q B,k A I S,k D A S,k F D J,k D J G,k K E K,k I K R,k I G Q,k J F I,k D T M,k K B K,k G D O,k E M R,k G M B,k G M D,k I I D,k A J G]),
  ([P F G I,P E F G,P G J O,P G I L,N L Q R,N F M Q],[k A A M,k A A O,k F L Q,k E G A,k E G R,k F L T,k J F I,k B F S]), ([N E M Q,P B I L,N L Q R,N A B M,N D E F,P F J K,P G L M,P I L Q,P E F L,P G I L],[k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k G L L,k K D G,k B G Q,k I G Q,k D A G,k E G R,k A A Q,k A B G,k A Q I,k D E E,k D J G,k D R O,k D A I,k F S T,k F O G,k G D T,k B Q K,k I A R,k I R G,k D B G,k D D E,k D I O,k D I G,k G D M,k I Q A,k I S F,k G K B,k I E I,k F J O]),
  ([P B M Q,P B D F,P F J K,P I L M,P E L M,N L Q R,N A B M,N D E F,P G L M,P I L Q,P E F L,P G I L,N F I J],[k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k A Q I,k B G Q,k D A G,k E G R,k A A Q,k D A I,k B S Q,k F O G,k F S T,k B Q K,k G M R,k A F O,k A F T,k A F Q,k A G A,k A B J,k A B L,k D B R,k D D A,k K E O,k F I B,k A F A,k G J O,k G I I,k D L K,k D B S,k G J I,k I Q A]), ([N A B M,P I L Q,N A B D,P D J K,P G L Q,P G I L,P L R S,P B D I,P F J K,P I L M,P E L M,N L Q R,N D E F,P G L M,N F I J,P A D G],[k A A B,k A A D,k A A G,k A A I,k A A M,k A A O,k A A R,k B G T,k D I G,k G D Q,k G O L,k D A G,k E D M,k E G R,k A A Q,k G Q G,k D A I,k F S T,k D A M,k B F K,k B Q K,k K E Q,k G M G,k G M K,k G M Q,k D B T,k A B K,k G D L,k G I Q,k D B B,k A L E,k I A F,k I Q A,k F M M,k G J T,k D L K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P F J O,N D I L,P G I L,P E F L,N A B D,P L S T,P A B G,N B M Q,N F G L,N L Q R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k F T I,k G R G,k B T O,k E G R,k A A Q,k D A M,k B T Q,k I R L,k I S F,k J I G,k B J O,k E M E,k F A E,k G M F,k D E S,k D O R,k B J Q,k A I A,k G I Q,k G B T,k D B B,k G T S,k I A F,k I J E,k F O O,k E O O,k D J G]), ([P E L M,N D E F,P M S T,N L Q R,P L S T,P G J O],[k A A B,k A A D,k A A E,k A A G,k A A L,k A A M,k A A O,k A A R,k K D O,k A T K,k B I S,k D A G,k B T O,k E D M,k E G R,k A A Q,k K E A,k K E L,k D A I,k B T Q,k F T A,k J D F,k B S Q,k F Q S,k F Q T,k A L G,k D A Q,k B F K,k B Q K,k B R D,k B R A,k J D E,k D O R,k E B T,k D A T,k B O J,k G O L,k E G K,k A Q I,k F O G,k I R F,k B A A,k D I B,k K E M,k D G G,k D K R,k D T M,k J F A,k J F I,k F E K,k D D O,k K E R,k E M R,k G M I,k G M K,k G M O,k G M Q,k G Q G,k D B T,k D A M,k K E S,k G M G,k D I O,k A L E,k I A R,k D B B,k K E I,k G I G]),
  ([N D E F,P L S T,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K D B,k F T I,k D A J,k B T O,k E G R,k B O B,k A A Q,k F T G,k B S Q,k D A B,k J I G,k B R D,k B O S,k B R A,k B S R,k D A D,k D O R,k D T A,k E B T,k E E S,k B Q A,k B O J,k K D O,k G O L,k F B S,k E G K,k K E E,k K E L,k K E J,k J D F,k K E T,k B I D,k K D G,k I F L,k J F I,k D R O]), ([N I L Q,P G J K,N K M O,P M S T,P D E F,P F K L,N L Q R],[k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k E B O,k E E K,k E G R,k A A Q,k J F I,k B S Q,k B F T,k D R O,k B S R,k B F S,k F A M,k K D A,k D J J,k I A M]),
  ([N F I L,P G I L,P I L Q,P D E F,N I M Q,P E J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k B A L,k B I E,k B M D,k I A L,k F B S,k E D M,k E G R,k I A K,k E T S,k G F R,k F A J,k E M A,k F J L,k G A A,k I R S,k D D I,k A Q D]), ([P B G I,P A E F,P I L Q,P F I L,P G I L,P I L M],[k A A D,k A A G,k A A R,k G M Q,k G J S,k G K D,k A A Q,k E M R,k F J E,k F J O,k I R D,k I O I,k D Q F,k G D R]),
  ([P E F G,P A B G,P I L M,P D J K,P G L M,P F I L,P L R S,P I L Q,N D I J,P D E F],[k A A B,k A A K,k A A M,k A A O,k A A R,k E I J,k E T M,k E T O,k E G R,k A A Q,k D A T,k I O I,k I S Q,k E M G,k A F R,k G K A,k G I Q,k I A F,k D B B]), ([P G I L,P D J K,P I L Q,P L R S,P G J K,P D E F,P A J K,N L M Q,P E J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k B M G,k J B K,k E G S,k F B S,k E G R,k B G T,k F S T,k K F D,k I Q L,k F A D,k G D A,k I A O,k K F E,k A J K,k D B T,k K F F,k D Q F,k E S E,k F R F,k I R D,k K A G,k A B I,k E S T,k F J E,k D A T,k G E D,k G J R,k G I L,k I A F,k D B B]),
  ([N B I L,P B D G,P D G I,P M S T,P F I L,P L R S,N I M Q,P A J K,N A B D,P D J K],[k A A B,k A A G,k A A I,k A A M,k A A O,k A F K,k G B Q,k G I T,k G L K,k D A G,k E G R,k G B R,k A E O,k D B B,k D A I,k A L R,k I A F,k B Q K,k J A D,k J B D,k E L T,k G J Q]), ([P I L R,P B D G,P D G I,N L Q R,P D J K,N D E J,P I L M,P E G I,N E G J,P F I L,P D E F,P B G I,P L R S],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B E A,k F I S,k J A D,k B M K,k E G R,k A A Q,k A F E,k G F Q,k F A I,k B T F,k F S F,k K A S,k G O M,k B Q K,k J D F,k J B D,k I D R,k G J Q,k F J E]),
  ([N G J O,N E G J,N D E J,P I L M,P E G I,P G J K,P F I L,N E F G],[k A A B,k K A S,k D Q I,k F I F]), ([P F I L,P D E F,P D J K,N L Q R,N D E J,P L R T,N G I L,P G J K,P I L Q],[k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k B A M,k B E G,k G O O,k D G R,k D S E,k B T Q,k E G R,k A A Q,k E T L,k B E F,k B S Q,k F A E,k E E I,k I A M,k A I T,k K F K,k J B R,k E S R,k J A J,k K F J,k F A K,k D A Q,k I I R,k G A R,k D K E]),
  ([P L S T,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K D B,k K F A,k F T I,k D A J,k E F S,k B T O,k E G R,k E I I,k A A Q,k A D Q,k J I R,k B T Q,k B S Q,k D A B,k J I G,k B Q K,k B S M,k B S R,k E D I,k J I E,k D A D,k D E S,k D O R,k D T A,k E B T,k E E S,k B M A,k F B S,k F E F,k K F B,k B M G,k K F G,k B I B,k E A B,k K F L,k B I A,k B I I,k E T K,k D R B,k I M E,k D Q L,k D Q M,k E I K,k E T R,k E T T,k A K O,k D Q I,k B A S,k I T F,k D A Q,k J B L,k J B D,k F K A,k A F S,k G K F,k G I T,k I A A,k D B B]), ([N E F G,P G L M,P D J K,P I L M,P L R S,P G L Q,N F G J,P E F I,P E J K],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A O D,k D I B,k I A K,k F B S,k E G R,k A A Q,k A O B,k E I K,k E T R,k E T T,k A I T,k I O S,k I T F,k D A Q,k F K A,k A F S,k G K F,k G I T,k I A A,k D B B]),
  ([P D E F,P E F G,P D J K,P L R S,P G J K,P I L Q,P A J K,N L M Q,P E J K],[k A A I,k A A K,k K F G,k E T K,k E A B]), ([P I M Q,P E G L,P L R S,P F J K,P E F G,P G L M,N I M O,P E L M,P Q R T],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k E G R,k A A Q,k E T G,k F Q R,k J G Q,k G E E,k A S T,k D K F,k I D A,k A D G,k I B A,k F B R,k D E D,k I J O,k I R L])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F G L,P E G L,P F J K,N D E F,P L R S,P I L R,P M S T,P F G I,P G I M,N G L O],[k A A B,k A A K,k A A M,k A A O,k D I E,k D L E,k E G R,k E Q O,k G Q S,k F D K,k I L D,k I L F,k I R L,k I B A,k D E D]), ([N G I L,P G L Q,P D F I,N F G J,P E F G,P F J K,N D E F,P L R S,P M S T,P G J O,P G L M,N I M O,P E L M,P Q R T,P D J K,P E F M],[k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k I M D,k B I B,k D S E,k E G R,k J I R,k A A Q,k B I A,k B I I,k J B R,k B Q K,k J R Q,k F K L,k K D Q,k D G M,k D J O,k K F R,k J B D,k B B A,k K F S,k B A S,k I G K,k E S D,k F I B,k G E A,k G J L,k D B O]),
  ([P E G L,N D E F,P G I L,N F I L,P Q S T,P G L M],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k B A L,k D I J,k K F A,k A S G,k B J D,k D A J,k F B A,k E G R,k E I I,k B O B,k A A Q,k D I E,k B T K,k E B B,k E B R,k A S E,k D J G,k F Q D,k F Q E,k F T D,k A O G,k B T J,k B T L,k E B Q,k I L G,k E B I,k B O Q,k D O R,k E B T,k F O G,k I I K,k I G Q,k F D L,k B Q B,k F I B,k A K D,k G T I,k E G O,k A F D,k G O T,k F O O,k G I G,k K D J,k I R R,k D B B,k A L F,k A L E]), ([P G J O,N F I L,P Q S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k K F M,k D A J,k B E E,k D L K,k D R B,k E B M,k I M R,k B I S,k D A G,k E G R,k B O B,k A A Q,k B T K,k J I R,k B E D,k D A B,k J I O,k J I Q,k B T J,k E B Q,k B Q K,k D A D,k B O Q,k B S L,k E B J,k J I D,k J D F,k J B L,k B Q B,k B F E,k B M A,k D E R,k D O Q,k D S T,k E B S,k E G O,k F B S,k K F O,k K F Q,k D J B,k D J E,k K D G,k K F T,k B G Q,k K G A,k F S T,k G O M,k I A R,k K D I,k A G R,k D I O,k D A M,k I Q A,k I R R,k G J T,k F J J,k J E E,k D B T,k E M I]),
  ([P G I L,N F I L,P Q S T],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k B A L,k K F M,k K G B,k B F O,k D A J,k B E E,k D A G,k B O B,k A A Q,k B A O,k B T K,k B B I,k J I O,k J I Q,k B B E,k B T J,k E B Q,k E A G,k B O Q,k E A T,k J I D,k B B M,k B Q B,k D E R,k D O Q,k D S T,k E B S,k E G O,k K F G,k D I O,k K G A,k I A R]), ([P I L R,N F J O,P F J K,P F G I,P D F G,P B D I,P L R S,P E I L],[k A A B,k F F E,k E R S,k G Q I,k G A Q,k D D M]),
  ([N D F J,P I L S,P E I L,P D F G,N B E G,P F G I,N F J O],[k D D M,k D F D,k F T R,k G F O,k E L E]), ([N F I L,P Q S T],[k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k K F M,k K G B,k K G D,k D A J,k B E E,k D A G,k A A Q,k B T K,k E B R,k D M K,k E A B,k B E D,k J I O,k J I Q,k B T J,k B T L,k E B Q,k E B J,k J I D,k E B S,k E E R,k I M E,k B B O,k D E J,k D L A,k D Q I,k B B M,k E T K,k D I O,k D J B,k I B A,k K D G,k F B J,k I I L,k A I K,k G A G,k D J J,k F G F,k K G F,k G O T,k G D O,k G M B,k E M R]),
  ([N G I L,N B D F,P D E L,P F I L,N E M Q,P F J K,N L Q R,N D E F,P E F L,P E I L,N L M O],[k A A K,k E E K,k F B K,k I G M,k K D G,k A G L,k E J K,k D A L]), ([P E L M,P D E L,P G J K,N L M Q,N D E J,P M S T,N B D F,P G I L,P K R S,N L Q S,N L Q R,P F I L],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k E G S,k A E A,k E J K,k G J G,k E D M,k E G R,k D A K,k D A L,k D A O,k F F M,k F K K,k G T Q,k J F I,k J F L,k B F T,k D R O,k D T M,k I A B,k B F S,k F A M,k K B S,k D E J,k K B K,k G A E,k G D O,k G M J,k E M R]),
  ([P D F J,P G J K,N L M Q,P I J Q,N L Q R,P F J K,N D E J,P M S T,P K R S,N L Q S,P F I L,N L M O,N L M R,P E J L],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A G O,k A G R,k F E F,k F K M,k G O T,k E G S,k D A G,k E D M,k E G R,k A Q B,k I B A,k E I F,k D A I,k F D I,k B F K,k A T O,k A T R,k K G I,k K G J,k I F K,k I F R,k A I J,k J F I,k A I I,k K D D,k D A O]), ([N D E F,N E L M,N L Q R,N L M Q,N E F J,P D J K],[k A A B,k A A M,k A A O,k D I O,k G O L,k E G R,k I F J,k I S F]),
  ([N E L M,N L M Q,P F I L,N I M O,P L R S,N K M O,P M S T,P F K L,N L Q R,N L M S,P F J S],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k D T I,k I I I,k D A G,k E G R,k D E R,k D O Q,k D S T,k E E R,k D A I,k K G L,k F B S,k B Q K,k E T Q,k K F B,k D R D,k B M G,k I F R,k K F G,k K F Q,k F S F,k A T A,k I B B,k D S E,k K F K,k J B D,k A R L,k A R M]), ([P D E F,P L R S,P F I L,N L Q R,N L M Q,N K M O,P M S T,P F K L],[k A A B,k A A I,k A A K,k A A R,k D E R,k D O Q,k D S T,k E E R,k F B S,k K F B,k B M G,k I Q L,k K F G,k F A D,k D G R,k D M K,k D S E,k K F L,k I A M,k E E L,k A I T,k E S R,k K F J,k D A Q,k E I Q,k G A R,k I I R,k D K E]),
  ([P A B D,N G I L,P L R S,N D E F,P F I L,P F J K,P E L M,P G J K,P I L Q,P I L M,P E F L,N L M Q,P I J Q],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A Q I,k K D F,k I Q L,k K D D,k E G S,k F S E,k E E J,k A B A,k E G R,k F O G,k B T F,k E K O,k J B R,k B Q K,k F M M,k I R G,k D F R]), ([P G J O,N A B D,N D E F,P D G I,N G L O,P F G I,N D F J,P F G M,N F M Q,N L Q R,N L M Q],[k A A G,k A A M,k A A O,k B S O,k D A G,k E G R,k D A I,k J D E,k J D F,k B Q K,k I R F,k D I B,k K D S])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P D E L,P E L Q,P E L M,P A D E],[k A A G,k A A K,k A A R,k G D O,k G M B,k A A Q,k E M R]), ([N G I L,P F I L,P E L M,P D J K,P G J K,N D E F,N D F J,N L Q R,N L M Q,P L R S,P F J K,P I J Q,N L Q S,N L S T,N L M O],[k A A B,k A A E,k A A G,k A A I,k A A R,k B A M,k E E K,k B S O,k E E G,k B S T,k E E M,k F L K,k G O L,k G O O,k I M D,k E G S,k B I B,k I Q L,k B E A,k E I B,k I S K,k B R A,k A O M,k A Q I,k K G Q,k B I A,k B D B,k F S F,k D E T,k I I L,k F O G,k D A M,k K G R,k F E B,k A K G,k D L A,k F M D,k D D B,k K G S,k G Q B,k A L S,k D A Q,k D D Q,k A L R,k K F I,k D B B,k G L Q,k G I G,k A F A,k F I B,k I G M,k G A J,k G F M,k G D S,k G M M,k E M R]),
  ([P I L Q,P B D F,N D E F,P F I L,P G I L,N F M Q,N L M Q],[k A A D,k A A E,k A A G,k F E D,k I R D,k B M G,k E G S,k B A B,k D K R,k B A A,k D D L,k D I G,k I B T,k I G M,k F Q G,k E S D,k I O I,k G E B]), ([N A B D,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K F M,k K G G,k B K D,k D A J,k D A G,k E F L,k E G R,k B O B,k A A Q,k B T K,k B D I,k J I R,k E F R,k D A B,k J I O,k J I Q,k B T J,k B T L,k B E K,k B K A,k B T A,k D A A,k D A D,k B O Q,k B S L,k D T F,k J I D,k B S O,k B S T,k B O T,k J I B,k J I I,k J I A,k B Q B,k B M A,k D O Q,k D S T,k E B S,k E E R,k B Q D,k E D Q,k B O I,k E G O,k F B S,k E G K,k K G O,k K G K,k G O L,k D A M,k D M B,k K G M,k A Q I,k K G T,k F O G,k K I A,k J F I,k B F T,k D R O,k D T M,k B F S,k F A M,k F D M,k K E J,k K B K,k D L A,k F E O,k G Q B,k F M D,k D A S,k K G S,k D I F,k G R I,k I S E,k A Q M]),
  ([P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K F M,k K G G,k K I B,k B K D,k D A J,k D A G,k E G R,k B O B,k A A Q,k B T K,k A B A,k B D I,k J I R,k D A B,k J I O,k J I Q,k B T J,k B E K,k B Q K,k B T A,k D A D,k B O Q,k J I D,k J I B,k B Q B,k D O Q,k E B S,k E E R,k E D Q,k E G O,k K D D,k K G O,k J F A,k J F I,k G O L,k I Q L,k K D G,k A Q K,k E K O,k K G Q,k F O G,k I R G,k K I A,k D F R,k D F B,k I G M,k G Q T,k E J Q]), ([N D G J,P F L M,P E F L,P D G I,N B E I,N E F I,N G J O],[k D D Q,k D F I,k G A F,k G F M,k E K O]),
  ([N E F I,N L M Q,N D E F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k K I D,k A G M,k D D D,k D I G,k D I L,k B Q S,k E G S,k D A G,k E F L,k B O B,k B A A,k B Q R,k E F T,k E G Q,k B A B,k B O G,k D O R,k E E S,k I Q M,k B B D,k E G J,k G O L,k A Q K,k A Q J,k F O G,k I R F,k I R G,k D J S,k D M E,k F G G,k K I E,k G O B,k G Q B,k A K A,k E O T,k E G L,k J I F,k E Q D,k I S B,k I K T]), ([P E L M,N B D G,N L M Q,P E I L,N G J O,N D E F,P E G K,P E F K,P D E L],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k A K A,k A T K,k B Q S,k E F I,k E G S,k A E A,k E J K,k F D B,k F D D,k G K M,k D A G,k E D M,k E F L,k G Q R,k A T I,k B Q R,k E I E,k D A S,k B R B,k E I B,k J I F,k D T J,k A T J,k B O G,k D E S,k E B T,k E E S,k F D G,k F D K,k F B S,k E G J,k I K T,k I L B,k I S B,k E A R,k A K S,k D I F,k A K T,k F M D,k A E E,k D E J,k G D F,k A B M,k E M R,k G M D,k A I I,k I I A,k I I B,k F D A,k K A E,k G B K,k K B S,k I L E,k J F J,k G O E,k E O R]),
  ([P D G J,N G J O,N D E F,P F I L,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k K I D,k K I F,k B F R,k B Q S,k E F M,k B I R,k D A G,k A O O,k F M G,k B Q R,k E I E,k E E Q,k E F E,k E F J,k E F K,k E F R,k A O M,k D T A,k E E S,k B R F,k B S L,k F B S,k F E O,k G O B,k G Q B,k B M A,k A I S,k A D R,k F D G,k D J L,k I G D,k K I G,k B E I,k I D F,k I F O,k K E K,k D J E,k J F A,k J F B,k D B J,k D A S,k A Q J,k D T M,k E K L,k E J F,k E J M,k K D D,k I Q J,k D K A,k E B D,k D F Q,k J G R,k F L M,k I K J,k E D S]), ([N E L M,N G J O,N D E F,N L M Q,P F I L],[k A A B,k A A D,k A A E,k A A G,k A A M,k A A R,k K I D,k D K Q,k K E K,k K I F,k K I I,k B Q S,k D A G,k A I E,k I D F,k I F G,k D F I,k D M Q,k D M T,k B Q R,k D O J,k E D L,k I F J,k E E G,k J F A,k E B T,k B E J,k I F K,k B F F,k D M E,k D T M,k B D J,k A I J,k D J F,k E K E,k D I O,k A I I,k A Q J,k E Q T,k D A O,k I Q J,k F D M,k D E A,k D L A,k F M D]),
  ([N L M S,N G I K,P K Q S,N I L M],[k A A E,k A A G,k J F J,k J I F,k E E D]), ([N I L M,P B E L,P E I L,P E L M,P A D G,P B D G,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k K I D,k D O O,k J E T,k E F M,k D A G,k E G J,k E G Q,k J F A,k D M E,k E Q J,k K I K,k E L G,k F D D,k G A F,k A J L,k F G G,k D J S]),
  ([N D F I,P B E M,P F I L,P E F I,N G J O,P J O T,P I L M,N L M Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A R,k K I D,k B E A,k F F Q,k F K E,k F M J,k F M K,k F M G,k B Q S,k E F F,k I M K,k I B O,k K I I,k B R B,k E I B,k J I F,k D L G,k B Q R,k E I E,k F B S,k D M Q,k B O G,k D E S,k D O R,k F M L,k E G I,k J F I,k K A E,k K B J,k A K K,k J G B,k D L A,k I K S,k F M D,k E L K,k D B F]), ([N A B D,N G J O,P F I L,P E F I,N L M Q,P J O T,P E I L,P E L M,P A D G,P B D G,N D J O],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k K I D,k D B B,k B Q S,k E F M,k D Q B,k B O B,k B Q R,k B O G,k D O R,k E B T,k E G J,k G I G,k A F D,k K I L,k F B J,k F M K,k K I M,k E G L,k J I F,k F E B,k G Q T,k A E I,k F D K,k G O F,k I L E,k E E D,k J F F,k E Q J,k D M E]),
  ([N F G I,P A B D,N G J O,P F I L,P E F I,N L M Q,N D F J],[k A A B,k A A D,k A A K,k A A R,k B A B,k D T M,k E A G,k E A K,k J M L,k J F A,k E R J,k I B T,k D J J,k E J A]), ([N G J O,N L M Q,P F I L,N D E F],[k A A A,k A A B,k A A E,k A A K,k A A R,k K I F,k K I I,k K I J,k B Q S,k A O O,k F M G,k A L S,k D D Q,k D F I,k D M Q,k D M T,k D O B,k B Q R,k A O M,k A L R,k D O R,k E B T,k K I O,k E J F,k E J K,k E K K,k G O T,k A E G,k K I Q,k A M O,k A I Q,k D J J,k E R J,k J M L,k A F I,k F M D,k A E D,k F T T,k E J T,k E Q Q,k D L G,k J F A])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P F G I,N L M Q,P G I L,P G J O,N D E F,P G I M],[k A A E,k A A G,k A A M,k K I D,k K I F,k B B A,k E G S,k D A G,k B A S,k E F T,k E G Q,k A O R,k F O G,k I R E,k I R F,k B F S,k D I B,k J F A,k F L O]), ([N L M Q,N D E F,P F I L],[k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k K I D,k K I F,k K I R,k B Q S,k D A G,k E G R,k B O B,k B I S,k B Q R,k E I E,k E G Q,k D E S,k D O R,k D T A,k E B T,k B T G,k F M L,k F B S,k E T I,k B M E,k J A T,k J B D,k K I S,k D T M,k J F A,k J F I,k F M K,k K A E,k E G L]),
  ([P G I M,N B D J,P I J O,P A B D,N M S T,N E L M,P D F G,P F J K,N D G M,N A L M,N D E I,N G L M,N F I J,P E F G],[k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k D A G,k A A Q,k E G Q,k F S T,k D K G,k J Q T,k D J G,k A R K,k G F E,k F Q G,k G A B,k G S T,k J Q Q,k D F M,k E J M,k J G E,k I K D]), ([N G I M,N D G I,P A B D,P F J K,P F I L,P E F I,N F G I,P G J O],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k D M M,k D M O,k D K T,k I M D,k D A G,k A A Q,k E G Q,k B M Q,k J F S,k I J A,k I J S,k E J D,k E J M,k D J G,k G O T,k E R G,k F O R,k G A B,k I O A,k D F D]),
  ([P B D G,P A B D,N A L M,P F J K,P E F I,N D E I,N G L M,N M S T,N E L M,P F I L,N F G I,P G J O],[k A A A,k A A B,k A A D,k A A G,k A A R,k G E G,k A M S,k F M G,k I M D,k D K R,k D T M,k A A Q,k E K E,k K J B,k F S T,k K J A,k J Q T,k E K K,k D J G,k A L B,k G F E,k A L D,k G A B,k A E I]), ([P G I M,P E G I,P K M S,N E L M,N F G I,P A B D,N D E K,P D G I],[k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k G Q K,k G Q M,k D T M,k D A G,k A A Q,k E J M,k E G Q,k F Q S,k I K D,k J E S,k B L B,k B L D]),
  ([P A B D,P F J K,N F G I,P F I L,P E F I,P G J O,N E L M,N A L M,N G L M,N M S T,P E I L,P E K L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k F M G,k D G G,k E J F,k E J J,k D A G,k E G E,k A A Q,k K J D,k E G Q,k A D R,k A E B,k D F G,k D F T,k D F B,k K J E,k E A E,k E A F,k J F S,k B M Q,k E Q F,k I J S,k F L B,k E J M,k I O A,k G O T,k D D M]), ([P E G I,P B D J,P I L S,N E L M,P F J K,N E I M,P F J M,N D E F,P E I L,N F G I,P A D F,P I Q R],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k I M D,k D E I,k D K R,k F O R,k F B L,k D A G,k A A Q,k E R G,k F G E,k F O Q,k B I E,k I M T,k D K G,k E G Q,k A D F,k F T R,k B M E,k I O A,k E L E,k J I O,k D E D,k E G I,k F M T,k J I G,k B K R,k D O R,k F Q K,k G G M]),
  ([N E G L,N F I Q,N A B D,P F I L,P I L S,N D E F,N D E J,P E F I,P F J K],[k A A A,k A A B,k A A G,k A A M,k A A R,k K I D,k K I T,k A O O,k F F R,k B K D,k I A R,k D A G,k A A Q,k A O M,k B K B,k A G R,k D B G,k E G Q,k F T E,k I A Q,k D A M,k E L E,k F E E,k D L I,k G S G,k F T L,k I B I,k D B B,k D O R,k G G M]), ([N G I M,P F J K,N D E F,N F G I,N A B D,P F I L,P G J O],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k B B B,k E A E,k E A F,k K I T,k I M D,k B A B,k D T L,k D A G,k A A Q,k B A T,k B A A,k E D L,k E G Q,k B M Q,k F L J,k F Q R,k F Q T,k F S K,k F T K,k J F S,k D I K,k A L T,k D B A,k A S K,k D J A,k B Q E,k B I G,k F M Q,k F F G,k A O M,k B I F,k G T J,k F B L,k D A Q,k A J J,k D D G,k F E L,k K J I,k E O M,k D J G,k F O R,k G S M,k G S O,k D A O,k D B B,k F E E,k F E F,k D D L,k D L R,k K J G]),
  ([P E G I,N D F J,N F G I,P B D J,N E L M,N A L M,P F J K,P L R S,N D E F,N F G M,P G I M,N B L M],[k A A B,k A A D,k A A G,k A A L,k A A M,k A A O,k A A R,k K I D,k A E I,k D I A,k A R M,k G F E,k G L E,k I M D,k D G G,k D K R,k D T M,k D A G,k E G R,k A A Q,k A R L,k A D G,k I D I,k A E B,k E G F,k E G Q,k F Q G,k J F G,k G K S,k I O J,k B S Q,k D D M,k D E D,k F T R,k F M T,k G E K,k J I G,k D O R,k J O F,k G G M,k G I G,k D M F,k E L I,k I G J]), ([P F J O,P D E G,N G L M,P E F I,N F G M,N I M Q],[k A A G,k A A K,k A A M,k A A R,k K I D,k D A G,k A A Q,k E G Q,k I O J,k I Q A,k J E B,k I B G,k F B B]),
  ([P B D F,P B D J,N D E F,N G L M,P F J K,N F G I,N E L M,N A L M,P L R S,P G I M,N B L M,N M S T],[k A A B,k A A D,k A A G,k A A M,k A A R,k K I D,k F E F,k B A B,k D K R,k D T M,k D A G,k E G E,k A A Q,k B A A,k G K O,k E G Q,k F S T,k D I G,k K J K,k D J G,k K J L,k D D M,k D I O,k A B T,k F M T,k I A I,k I A R,k J I G,k E O M,k J E S,k J D O]), ([P D F J,P F J K,P K M S,P I J O,N E L M,P E F G,N D E F,N D G I,N D L Q],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k G M T,k G O J,k F K O,k D A G,k A A Q,k A Q A,k E G Q,k J I G,k F B S,k J E S,k J O F,k A G R,k J D O,k D J G,k I A R,k F B B]),
  ([N F J O,P D J O,N D F J],[k A L E,k A L F]), ([P F J K,N M S T,N F G I,N D E F,P F I L,P G J O],[k A A B,k A A D,k A A G,k A A M,k A A R,k K I D,k D I A,k K I T,k B E L,k B A B,k D K R,k D T M,k D A G,k E G E,k A A Q,k B E K,k B A A,k E G Q,k B S R,k E T J,k F K D,k F L L,k F Q T,k F S K,k F T E,k J I L,k D I G,k B S Q,k D J A,k A O M,k A Q F,k K J F,k D B D,k K J J,k F F L,k F S T,k G T M,k D A Q,k G K S,k K J O,k A G Q,k D A M,k G K O,k K J M,k D B B,k J Q G,k K J Q,k I F B,k I O J,k K J L,k F Q G,k D J G,k A R K])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F J K,N F G I,P F I L,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k K I D,k B D F,k B E R,k D L Q,k D A G,k E B T,k E D A,k A A Q,k B D G,k B D L,k B D Q,k B E Q,k E D L,k B R L,k F T L,k J I G,k A L A,k D I R,k D T O,k F L G,k J F M,k I J B,k F O I,k F S O,k F E E,k D J G,k E J D,k D A O,k D A T,k G T A,k F F A]), ([N E G I,P I K M,N B L M,N B D F,N D I J,P K R S,P F J K,P E F J],[k A A B,k A A D,k A A K,k A A M,k A A O,k I A I,k I A R,k D J G,k E D M,k E I T,k F B B,k D A O,k D A T,k J D R,k G L A,k I A B]),
  ([P D F J,N F G I,N B L M,P E I L,P F J K,N E L M,P L Q S,P L R S,N D E F],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A O,k A A R,k K I D,k G M T,k E Q G,k F E F,k F K O,k G O T,k I M D,k B A B,k D T L,k D T M,k D A G,k E G R,k A A Q,k A Q A,k A B R,k F D G,k F D I,k B A A,k E G F,k E G Q,k F T K,k J I G,k F B S,k I I F,k D E B,k B O F,k B R F,k J E S,k A G R,k A J K,k E G J,k I D E,k B S D,k B A D,k K J T,k E A O,k F A M,k I D G,k G O D,k D T Q,k A R T,k I G J,k G O F,k F B L,k G K K,k J F S,k A R L,k E A E]), ([N B D F,P I R S,N D E F,P F I L,P E G I,N F G I,P L M T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I T,k A M Q,k K J S,k B K D,k B A B,k E A B,k E G R,k A A Q,k A O O,k B K B,k B S R,k E T J,k F K D,k F Q T,k F T E,k J I K,k J I L,k A O M,k B S Q,k A S O,k K K A,k D A M,k D F D,k E J F,k I R J,k J Q R,k E R I,k B T E,k J M L,k K J F]),
  ([P F J O,P B D F,P D F G,N F G M,N G L Q],[k A A G,k A A M,k A A R,k K I D,k D A G,k A A Q,k E G Q,k I O F,k I O J,k F D T,k J E B]), ([P B D J,P A D F,N E L M,P F J K,P F J M,P E G I,N D E F,P E I L,N F G I,N D F J,N A L M,P L R S,N F G M,N B L M],[k A A G,k A A R,k K J K,k A A Q,k E A E,k E A F,k F Q R,k J F S,k B M Q,k K J G]),
  ([N G I K,P E G I,N F G I,N D E F,P F I L],[k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k A M Q,k D K S,k D T O,k D T T,k K I T,k K J S,k D T L,k D T M,k E A B,k D A G,k A A Q,k A O O,k A R I,k E G Q,k B S R,k E T J,k F K D,k F Q T,k F T K,k F T L,k J I K,k J I L,k A O M,k B S Q,k B O F,k B Q E,k E G D,k K K A,k F Q F,k E G J,k B T B,k D L R,k B L J,k B M T,k K K B,k G K O,k K K D,k D D M,k D L T,k K J Q,k K K E,k D B B,k E J F,k G A B,k J Q R,k E R G,k J G B]), ([P E G I,N F G I,N D E F,P F I L],[k A A A,k A A B,k A A G,k A A R,k D I A,k K I T,k K K F,k B K D,k A A Q,k B K B,k F Q T,k F O I,k J O F,k J I G]),
  ([P K M Q,N F G I,N D E F,P F J M,N E G K],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A R,k K I D,k B K D,k B A B,k D A G,k A A Q,k B K B,k B A A,k E G Q,k B R M,k F T D,k F T L,k J I G,k D I G,k B R L,k I B F,k D T O,k F M I,k D I O,k F S O,k I O M]), ([P F J O,N F G I,P F I L,N D E F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k D I A,k K I T,k K J S,k K K G,k B K D,k B A B,k D E I,k D T L,k E A B,k D A G,k A A Q,k D J G,k B K B,k B A A,k E F K,k E G Q,k E T J,k F K D,k F T E,k F T K,k B G D,k D I G,k G K J,k B O F,k I Q D,k F A S,k E G J,k K K I,k D S J,k E G D,k G F J,k B T B,k I O B,k B J J,k B J I,k F B F,k I F T,k B B M,k K J R,k B T E,k F M O,k J F S,k I Q A,k K J L,k A O R,k A O I]),
  ([N F G I,N D E F,P F I L],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I T,k K J S,k K K G,k K K J,k D T M,k D A G,k A A Q,k D J G,k D I O,k E D E,k F K D,k F Q T,k J I K,k J I L,k F M T,k I A I,k I A R,k I B A,k G K J,k J I G,k F B B,k K K A,k J E S,k J E B,k J D O,k I E G,k J G R,k D M A]), ([P L S T,N D F K,P D G I,N E L M,P E G I,N A L M,P F K M,P E F K,P K R S,P G I K,N D E F,N G J O,P A B E,P B E L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k E L J,k B K D,k E F L,k I K A,k I K B,k B K B,k J G R,k G T R,k F E J,k E D Q,k D A S,k G E F,k J L T]),
  ([N D F K,P F K M,P E F K,N J K Q,P L M T,P L M Q,P D G I,P E G I,P G I K,N D E F,N G J O,P A B E,P B E L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k E L F,k B K D,k D A G,k A A Q,k E G J,k I D G,k B K B,k E F K,k E T J,k B S D,k F K R,k F E J,k G Q A,k K K L,k B T E,k J I O,k E F O,k E F Q,k I K A,k F O D,k E J M,k G S J,k D A S]), ([P G I K,N K M Q,P L M Q,N D E F,P E F K,N B E F,P F G I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A R,k K I D,k B A G,k B F M,k B K D,k D A G,k B O G,k D G T,k E G B,k E G D,k A O E,k B I L,k B K B,k E F K,k E G F,k E G Q,k G I B,k B S R,k E T J,k F K D,k F S K,k B T B,k B I K,k F K I,k F L M,k B R F,k B S Q,k I M M,k F A S,k D B F,k D F O,k D F Q,k F O F,k D O K,k J E S,k D J G,k I Q F,k I Q R,k D G O,k D M E,k G I J,k G Q A,k K K M,k G K R,k D A K,k E J M,k E K J,k G E F,k I K A,k I K R,k D F K,k J G R,k G S B,k E D Q]),
  ([P D F J,N E L S,N G I K,P M S T,N E L M,N A L M,N F L Q,P L S T,P L Q R,N F L M,N D L M,P K Q S,N B L M,N D E I,P F J K],[k G O F,k I K K,k E E D,k J L J,k J L Q]), ([N E L S,N J Q R,N G J O,P A B D,P E F J,P G J K,N A L M,N F M Q,N A E G,N F J O,N G I K,P M S T,N E L M,N F L Q,P L S T,P L Q R,N F L M,N D L M,P K Q S,N B L M,N D E I,P F J K],[k A A B,k A A G,k A A K,k A A R,k K I D,k K K Q,k E Q T,k G E F,k A A Q,k D M A,k J M L,k I K R,k I J T,k F M D,k E F G,k F T T,k G S A,k D F I])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N D E L,N G J O,P A B D,P G J K,N A E F,N A E G,P F J K],[k A A B,k G O T,k G Q B,k J M L,k D F I,k F M D,k F T T]), ([N D F J,N G J O,P A B D,N A L M,N A E G,N F J O,N G I K,N E L M,P L Q R,N F L M,N D L M,N B L M,N D E I,N D E F,N K M Q,P F K L],[k A A B,k A A G,k A A K,k A A L,k A A R,k K I D,k J M L,k D F D,k D I O,k D J A,k B E Q,k D L Q,k B O G,k E E S,k E G B,k E G D,k E K A,k F O F,k D I R,k E Q T,k E G J,k I M E,k D M D,k K K S,k K I J,k A Q G,k E J M,k B T B,k F O G,k I K A,k E G E,k J G R,k B T E,k K K R]),
  ([N G J O,N D E I,N E L M,N A L M,P L Q R,N F L M,N D L M,N B L M,N G I K,P L M T,P A B D,N F J O,N D E F,N K M Q,P F K L,N D E G],[k A A B,k A A G,k A A K,k A A R,k K I D,k D I O,k D J A,k E D T,k D J J,k B O G,k E B T,k E E S,k F O F,k E G J,k E Q T,k E R J,k K K S,k K K T,k E J M,k G O F,k I K J,k E G E,k B T E,k K K Q]), ([P A B D,N G I K,N D E F,N E L M,P L Q R,N F L M,N I L Q,N A L M,N D L M,N B L M,P F G I,P L M T,N F J O,N K M Q,P F K L,P E G L,P E I L],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k D I O,k E I T,k E J F,k D A G,k E B T,k E G B,k D J G,k K L A,k E D E,k E Q T,k B B L,k J S T,k J A T,k D E A,k J B D,k F L R,k J F S]),
  ([P G J O,N E L M,P F G I,N D E F,N F L Q,N I L Q],[k A A G,k A A M,k A A R,k K I D,k D A G,k A A Q,k E G Q,k I Q R,k J A T,k D I B,k F L R,k I D B,k J F S,k J B D]), ([N D E I,P D F J,P F G I,P A F G,N A B D,P L M Q,N G I K,P G J K,N G J O,P E G I],[k A A B,k A A G,k A A R,k K I D,k G A G,k A I Q,k A A Q,k D J J,k F K D,k F O S,k J I G,k B O G,k E B T,k E D T,k E G J,k F E F,k G O F,k G O T,k J L G,k F Q K,k I K K,k E G I,k E Q A,k J I O]),
  ([P D F J,N A B D,N D E F,P E I L,P F G I,P A F G,P L M Q,N G I K,P G J K,N G J O,P E G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k K L E,k J A K,k D A G,k A A Q,k F B L,k F B I,k E D L,k F K D,k J F M,k J F S,k G K K,k J I G,k I E T,k E B T,k A I J,k F E F,k J O K]), ([N A B D,N F J O,N G I K,P E G I,P G J K,N I L R,P F I L,P D F G,P G K L,N D E F,P A F G],[k A A B,k A A G,k A A O,k A A R,k D I O,k K I T,k K K F,k E S J,k A A Q,k A D J,k A K K,k B S R,k E T J,k F K D,k F Q T,k F S B,k J I K,k A D K,k G B O,k A K J,k G O K,k B S Q,k E S Q,k A O M,k E S S,k F F L,k K L D,k K L F,k D A M,k D L O,k F D M,k F D R,k F E E,k F M T,k J B Q,k J B T,k E E M,k J I G,k E G K,k E A Q,k J R K,k J D G,k J G R]),
  ([N F G J,N D E F,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A R,k D I B,k K I T,k K K K,k B K D,k B O D,k E A I,k A A Q,k A M R,k B D I,k B K B,k E A J,k B S R,k E T J,k F K D,k F L L,k F Q T,k F S K,k J I K,k J I L,k A M O,k A O O,k B E K,k F L M,k B I K,k B S Q,k F M L,k F M M,k A O M,k F O F,k K L D,k B B O,k D E J,k D L A,k B B M,k K L G,k E I R,k E J F,k D J J,k F O S,k J I G,k E G D,k K L A,k B T B]), ([P D G J,N E L S,N B L M,N A L M,P L Q R,N F L M,N D E K,N E L M,P L M T,P F J O,P K Q S,N G I K,P F K M,N D E I,P G J K,N D E F],[k A A G,k A A M,k A A O,k A A R,k G O G,k D J A,k G O B,k B S D,k E G R,k I K K,k F O F,k I K A,k I K L,k E E D,k E G E,k I R Q,k B T E,k J K I,k J L Q]),
  ([P D E L,P F K M,P A B D,N A L M,N D E F,N B F G,N E F G,N G J O,N B L M,P L Q R,N F L M,N D E K,N E L M,P L M T,P F J O,P K Q S,N G I K,N D E I,P G J K,P E G K],[k A A B,k A A G,k A A K,k A I A,k B I L,k E J M,k B I K,k I K G,k K L J,k D F I,k A E D,k E K I,k F T T,k E K B,k D O I,k G F D,k I T T,k D I S]), ([P E I K,N B E F,P B D G,N G I K,N E L Q,N E F K],[k A A G,k A A L,k A A M,k A O L,k D A G,k G F M,k E G F,k D M F,k I G J]),
  ([P K Q R,P A E F,P F I L,N D E F,N D E I,P B D G,N G I K,N E F K,P A B E],[k A A G,k A A L,k A A M,k A A R,k K I T,k K L I,k D I Q,k D I S,k D I T,k D A G,k A A Q,k B E M,k I T T,k B F D,k E G F,k F S K,k B E O,k E R E,k D J A,k B B G,k A Q L,k A Q O,k E K Q,k E R B,k I Q S,k G G J,k K L L,k D O G,k D K A,k I R A,k J G D,k D F S,k E Q R]), ([N K M Q,N G I K,P F I L,N D E F,P A B D],[k A A B,k A A E,k A A G,k A A K,k A A L,k A A M,k A A R,k K I D,k K I T,k K K K,k K L I,k E D R,k A B A,k D A G,k B O G,k D O R,k E B T,k E E S,k E G B,k E G D,k B A J,k B D M,k E F K,k E G F,k E G Q,k E G J,k G O L,k B B G,k E S J,k F I F,k F M D,k B S R,k E T J,k F K D,k F L L,k F Q T,k F S B,k F S K,k B T B,k B S D,k A O F,k A O M,k A Q F,k G A D,k D I F,k B S Q,k F R L,k E J F,k E J J,k I Q F,k F O F,k F Q O,k I Q R,k I Q S,k K L B,k D J J,k D J L,k E R J,k K L K,k G Q B,k K K S,k D F I,k G F D,k K L M,k B O L,k B R K,k E G I,k J I O,k J S R]),
  ([P K M Q,P A B E,N D E F,P F I L,N D E I],[k A A A,k A A B,k A A G,k A A M,k A A R,k K I D,k K L I,k B K D,k D A G,k A A Q,k B K B,k E F K,k B R M,k F T L,k J I G,k B R L,k D J T,k F Q I,k F R T,k J F M,k E L B,k F Q K,k D I G,k G F T,k F M I,k D G L,k I O L,k E L O,k D B Q]), ([P A B D,N D E F,P F I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k K I T,k K K K,k B K D,k A B A,k D A G,k A A Q,k B A J,k B D I,k E G Q,k E T J,k F Q T,k F S K,k B E K,k D J A,k A O F,k A O M,k A Q F,k E I T,k E J F,k E J J,k D J G,k K L Q,k D K M,k K L O,k G E L,k I D G,k J E S,k D M E,k G O A,k A E S,k K K O])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P G I K,P L M Q,N D E F,P F G I],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A R,k K I D,k B K D,k D A G,k A A Q,k B K B,k E F K,k E G Q,k F K D,k F S K,k F L M,k F R A,k I M M,k D I F,k J I G,k I Q F,k J E S,k D M E,k G O A,k G L D,k K K O]), ([P I K Q,P B D J,P D J K,P E I L,P A B E,P K Q R],[k A A G,k F Q K,k J F R,k G G M,k E L E]),
  ([P K Q R,P I K M,N E L M,N B E F,P F G O,N G I K,P D J K,P E I L,P A B E,N A B D,N D F K,P E F K],[k A A G,k A A M,k K I D,k F O D,k D A G,k E F K,k E G Q,k G S J,k G S K,k D A S,k D B B,k K L T,k D M G,k I O L,k G F M,k I D E]), ([N K M Q,P E F K,N I L Q,N A B D,P L M Q,P E I L,P F G I,P F G J,N D E F],[k A A B,k A A G,k A A M,k A A R,k K I D,k B M F,k K L S,k D A G,k B O G,k D O R,k E B T,k E E S,k E G B,k E D T,k E F K,k E G Q,k E G J,k G O L,k B B G,k F K K,k F M D,k B S R,k E T J,k F K D,k F L L,k F Q T,k F S K,k F T E,k B S D,k A O E,k D A K,k D I F,k B S Q,k F R L,k A R E,k I Q F,k F O F,k G K R,k G L D,k I Q R,k D B F,k K M A,k B O L,k E G I,k J I O,k J T K]),
  ([P K M Q,N D E F,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A R,k K I T,k B K D,k A A Q,k B K B,k F S K,k F T L,k J I G,k D J A,k F Q I,k J F M,k A O M,k F B L,k D J T,k K L Q,k F G I,k D B K]), ([P E I K,P K Q R,N A B E,N G I K,N B L M,P I K M,P A D G],[k A A G,k G L F,k F Q K,k G A F,k D M G]),
  ([P K Q R,N A B E,P F I L,N D E F],[k A A B,k A A G,k A A M,k A A R,k K I D,k K I T,k K K K,k K L I,k K L R,k K M D,k D A G,k A A Q,k K L S,k D O R,k E E S,k E F K,k E G Q,k B S R,k F K D,k E D T,k G O L,k F K K,k F M D,k B S Q,k A O M,k A G F,k D B F,k F O F,k F S E,k I Q R,k K M B,k D J J,k G O B,k F G F,k D D Q,k D B J,k K M E,k I E O,k F S A,k J F R,k D I I,k F F R]), ([N K Q R,P F G I,N G J O,N I L Q,N A B D,P E G I,P L M Q,N J K R,N J K Q],[k A A G,k A A O,k A A R,k B M F,k B O L,k E G I,k E G K,k A A Q,k B S R,k E T J,k F K D,k F L L,k F Q T,k F S K,k F T E,k J I O,k B S Q,k J T L]),
  ([N D E F,P F I L],[k A A B,k A A D,k A A G,k A A M,k A A R,k K I D,k K I T,k K K K,k K L I,k K L R,k K M D,k D A G,k A A Q,k B O G,k D O R,k E E S,k E G Q,k B S R,k E G J,k G O L,k F K K,k B S Q,k B S D,k A O M,k A G F,k F O F,k F S E,k F R L,k D J G,k I Q R,k K M B,k K M G,k D I S,k G O B,k K M F,k I T T,k A L S,k E K Q,k A L R,k G G K,k D B B]), ([P I K Q,P E G I,N G J O,N E F I,P G J K,P E I L,P K Q R],[k A A G,k A A K,k F S A,k J F R,k I A G,k F B L,k D J J,k A I Q]),
  ([P E G I,N G J O,P F K M,N E F I,P K Q R,P L M T,N A B D,P I K M,P D E F,N B L M,P A B E,N A L M,N G I K,P E I L],[k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k A D Q,k D A G,k A A Q,k A D O,k G K R,k D T J,k F S J,k A B E,k E E S,k G E O,k K M J,k D Q S,k A F J,k G F Q,k D J J,k I A M,k E K Q,k I T L,k I T T,k E G E,k J G R,k G S I,k B T E,k J S D]), ([N G J O,P E I L,P A B E,N A B D,P K Q R,N G I K,P F K M,N E F I,P L M T,P I K M,P D E F,N B L M,N A L M,N E F G],[k A A D,k A A G,k A A I,k A A M,k A A R,k A A S,k K M K,k D Q G,k D A G,k A A Q,k D E E,k D R T,k D S A,k D S E,k E F E,k F S J,k A D A,k J F R,k B L I,k D O R,k E Q L,k F R I,k K L T,k G S O,k D B B]),
  ([P E I L,P L M T,N A B D,P K Q R,P A B E,N G I K,N I L Q,P F K M,N E F I,P F G I,P I K M,P D E F,N B L M,N A L M],[k A A B,k A A G,k A A L,k A A M,k A A O,k A A R,k K I D,k A A S,k A M R,k D A G,k E G R,k A A Q,k K M L,k E G Q,k F S J,k B I S,k J B O,k J A Q,k J A T,k D O R,k D T A,k B L I,k F S A,k J F R,k K L T,k E O S,k F R I,k I A G,k D B B,k A I T,k G S O,k D A Q,k F E L]), ([P I K Q,P B D J,P D J K,P F I L,P A B F,P K Q R],[k A A G,k F S A,k J F R,k G G S,k E L O]),
  ([P L M Q,P I K M,P A B E,N G I K,P F I L,P K Q R,N A B D,P F G I,N B L M],[k A A B,k A A E,k A A G,k A A K,k A A M,k A A R,k K I D,k K M I,k A A S,k B K J,k D A G,k A A Q,k A D Q,k E T Q,k B D M,k E G Q,k B S R,k E T J,k F T L,k A D O,k E O D,k B S Q,k D O R,k D T A,k E E S,k E G D,k A B E,k D R I,k F S E,k E O S,k B T B,k G E O,k K M M,k I B B,k I E R,k J Q G,k D B B,k K M O,k D Q S,k D R T,k J A Q,k A F J,k D J J,k G F Q]), ([P I K M,P F G I,P A B E,P K Q R,N A B D,N F L M,P F I L,N B L M],[k A A E,k A A G,k A A L,k A A M,k A A R,k K I D,k A A S,k I M M,k K M I,k B K J,k J I F,k D A G,k K M Q,k E O A,k B D M,k E G F,k E G Q,k E I G,k D R L,k J I D,k E O E,k I T Q,k J F A,k J F B,k K D A,k D Q R,k E G E,k I T L])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N K M Q,N I K M,P D E F,P A D E,N A B D,N B L M,P K Q R,N E F K],[k A A A,k A A B,k A A D,k A A G,k A A M,k K I D,k D S O,k E D T,k F T O,k D R I,k B K D,k D A G,k G K R,k B K B,k E F K,k E G Q,k E O Q,k J E S,k D J S,k D M E,k I A O,k F E J,k E O E,k D A S,k I T T,k G S J]), ([P F G I,N F L M,N B L M,P K Q R,P A B E,N A B D,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k A A S,k K M I,k K M R,k B K D,k D A G,k A A Q,k A B S,k A D Q,k E O A,k B D I,k B K B,k E F K,k E G Q,k A B Q,k A D O,k D Q Q,k B E K,k A B D,k F S A,k E K M,k E L L,k K M S,k J I G,k E S M,k F L G,k F R A,k F R T,k A D J,k D A T,k J A Q,k F F A,k D E J,k G T B,k F R J,k D A S,k D M Q,k G G B]),
  ([N F G I,N E F M,P A B F,P K Q R,N A B D,P F I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A R,k K I D,k A B B,k K K K,k B K D,k D Q F,k D T M,k J I F,k D A G,k A A Q,k E T Q,k B D I,k E T L,k E T O,k E G Q,k B E K,k F A A,k I S M,k I S T,k F A B,k D R F,k J F A,k I S S,k E T J,k F T E,k J I G,k D O R,k D R I,k J E S,k G E T,k I M I,k G S K,k D Q S,k D B B,k K M O]), ([N B L M,N A B D,P K Q R,P A B E,P F I L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A R,k K I D,k A A S,k K M I,k B K D,k F T J,k J I F,k D A G,k A A Q,k A B S,k G K I,k B D I,k B O E,k D Q D,k E G Q,k A B Q,k B E K,k E O B,k E G M,k A B D,k D R F,k B T G,k K O A,k F S G,k K M T,k B R D,k B F A,k E L R,k E Q I,k F S K,k F S E,k F S J,k G Q F,k G L M,k D O R,k D A T,k G I L,k A E Q,k D B B,k A M A,k G T D,k J F A,k F F B]),
  ([P D J O,N L M Q,P L M S,N A B D,P D E F,N I L Q,N D F J,N D E J],[k A A A,k A A B,k A A G,k A A K,k A A M,k K I D,k K J Q,k J Q G,k D A G,k E G Q,k G T D,k I F S,k I Q O,k F D D,k F A D,k A J L,k G Q D,k I A O,k D A T,k D J S,k F F B,k J F A]), ([N A B D,P A B E,P F I L,P K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k A A S,k K M I,k K O B,k B K D,k F T J,k J I F,k D A G,k A A Q,k A B S,k A D Q,k E O A,k A G B,k B K B,k B O E,k E F K,k E F R,k E G Q,k E I G,k F K D,k A B Q,k A D O,k F K B,k E G M,k B S L,k J I D,k A B D,k D E S,k D O R,k D T A,k E B T,k B T G,k B M A,k E O S,k E Q G,k E T I,k D R D,k B R D,k F S E,k K O D,k A J Q,k D B B,k G I G,k G I L,k K M O,k A B F,k E L G,k E L R,k D Q S,k E M O,k I F O,k B D S,k D R K,k E G E,k A J G,k J F A,k E K Q,k D A S,k D M E,k I T L,k F E J,k E D S]),
  ([N I J O,N E G J,N B F I],[k A A D,k A A K,k B F T,k D R O,k B F S,k G F Q,k D J J]), ([N L M Q,N B F I,P L Q R,P A B D,P F I L,P L M S,P A D E],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K I T,k F T F,k D A G,k E I M,k E I Q,k B Q R,k E G Q,k E E S,k I A M,k K O F,k J F A,k E S O,k I I Q,k G A R,k D K E]),
  ([P K L S,P F I K,N E F S,P A B E],[k A A A,k A A B,k A A R,k B K D,k F R T,k I I S,k B K B,k D G F,k E S M,k G B F]), ([N I K Q,P A B D,P A B E,P L Q R,P F I L,P L M S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k K L R,k B K D,k A A T,k D A G,k A A Q,k E I K,k E I M,k E I Q,k F T Q,k B K B,k E F T,k E G Q,k D Q S,k B L E,k E L L,k K O I,k K O G,k J I G,k E T J,k F S K,k E E S,k I A M,k K O F,k J E S,k G F K,k I B E,k G A R,k D K A]),
  ([N D E G,N E F S,N I L Q,P I L S,N E G J],[k A A D,k A A G,k A A M,k K I D,k D J J,k D J G,k D A G,k I I M,k E G Q,k J A T]), ([P A B E,P K Q R,P F I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A R,k K I D,k K M I,k K O E,k F T J,k J I F,k A A T,k A A Q,k A D Q,k E T Q,k E I J,k E I L,k E I Q,k F T Q,k B O E,k E J T,k D Q F,k D R F,k E G M,k B T G,k F S G,k B R D,k F S E,k K O J,k F S A,k J F R,k D L I,k E L O,k F T L,k K O G,k E E S,k B M F,k I A G,k K O K,k E I R,k G A D,k D S D,k E S F]),
  ([N B F I,N F I K,N E K Q,N A B D,P D J K],[k A A G,k A A K,k A A M,k K I D,k G G S,k G G R,k D A G,k D B B,k E G Q,k G R Q]), ([N F I K,N E K Q,P D E G,P F I L,P G I L,P K Q R],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k K I D,k K M I,k K O L,k D A G,k A A Q,k A D Q,k E T Q,k A B A,k E G Q,k D Q Q,k D Q S,k D Q T,k F T L,k F S O,k J F R,k B L I,k D O R,k D T A,k F E E,k K O M,k F B S,k E L O,k F J A,k G S G,k I D J,k D B B,k D D I,k G I A,k F T S,k E M B,k F I E,k G A A,k D Q F]),
  ([P B F I,P F I K,P I J O,P F I L,P L M S],[k A A A,k A A B,k A A G,k A A M,k A A R,k K I D,k F I Q,k B K D,k D A G,k A A Q,k B K B,k E G Q,k F I J,k J F A,k J I G,k F K D,k J E S,k G L I]), ([N A B F,P A J K,P L Q R,N B F I,P I J O],[k A A B,k A A G,k A A M,k K I D,k D B R,k G B R,k D A G,k F J B,k E G Q,k I Q T])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P L M Q,P A B F,P K Q R,P F I L,P G I K,P I K M],[k A A G,k A A K,k A A R,k K M I,k K O L,k A A Q,k A B A,k F K D,k F S K,k G K I,k I M M,k K O A]), ([N K M Q,P G I K,P K Q R,P F I L,P I J O,P F I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k K M I,k B K D,k B Q Q,k F S A,k J I F,k D A G,k E G R,k D E S,k B K B,k B K L,k K O Q,k E G Q,k B G E,k J F I,k J E S,k K O R,k K O S,k J F A,k F R D,k I S M,k D Q F,k E T O]),
  ([P F I K,N E G I,P F I L,P I J O,P K Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A R,k K M I,k K O L,k B K D,k F S A,k J I F,k A A Q,k A B A,k B K B,k D R T,k K O Q,k K O T,k F K B,k J I G,k G K G,k F R A,k F R T,k K O A,k D B R]), ([N E G I,P I J O,P F I L,P K Q R],[k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k K M I,k K O L,k K Q A,k D J G,k D S E,k D A G,k E T Q,k K O O,k E G F,k D Q T,k F G Q,k B L I,k D B M,k I D K,k I E D,k I S R,k F R I,k E T O,k D Q F]),
  ([N F I K,P E G I,P F I L,P K Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k K M I,k K O L,k B D G,k F T J,k D A G,k A A Q,k A D Q,k E T Q,k B O E,k E G Q,k A M Q,k A O K,k D Q Q,k D Q S,k E G M,k D R F,k F T L,k J F R,k B T G,k D T A,k E E S,k F E E,k F S G,k F B S,k I A G,k A K K,k B R D,k D B I,k F S E,k F G E,k J A T,k A R R,k D J J,k D L A,k A R Q,k G F Q,k F I F,k D D I,k E L O,k F T S]), ([P K L S,N I K Q,N A B E,N D E G,N B F I,P F G I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k B K D,k F Q I,k F R T,k D A G,k B K B,k D B K,k G G A,k E G Q,k F G I,k D K I,k I E Q,k F G M,k D B L]),
  ([P I J O,P K Q R,P F I L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A R,k K I D,k K M I,k K O L,k K Q B,k B K D,k J I F,k D A G,k A A Q,k E T Q,k K Q D,k B D I,k E F K,k E G Q,k A M Q,k F S A,k K O Q,k B E K,k G F Q,k F A B,k K Q E,k J I G,k E E S,k K O T,k J A Q,k D J J,k F G F,k I A M,k D B J,k F A F,k I D M,k I T T]), ([P K Q R,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k K M I,k K O L,k K Q F,k B K D,k D A G,k A A Q,k E T Q,k B D I,k E F K,k D Q O,k B E K,k F I I,k F R T,k F A B,k K O F,k J I G,k E E S,k F G F,k I A M,k D B J,k F A F,k I D M,k I T T]),
  ([P E G J,P F I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k K M I,k K Q G,k B K D,k A Q T,k D A G,k E G R,k A A Q,k E T Q,k B D I,k E G Q,k B R L,k A M Q,k F A A,k B O J,k B R M,k E E T,k A O B,k B O L,k B O G,k B Q Q,k I A G,k I A M,k E D Q,k E G J,k E I E,k E I M,k F A E,k F A F,k I Q R,k I T M,k I T R,k J F F,k K M G,k K B L]), ([N I J O,N E G J,N E F I],[k A A A,k A A B,k K O F,k D Q O,k F I I]),
  ([P E F L,P F G I,N I L Q,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k B A J,k K M I,k K Q G,k K Q I,k B K D,k D A G,k E G R,k A A Q,k A O F,k A I D,k E I M,k E T Q,k F A D,k F A F,k G I D,k B D I,k E G Q,k B R L,k K Q J,k B E K,k B O J,k B R M,k J F I,k F A B,k B O L,k E G K,k B O G,k E G D,k F F L,k D R J,k E G I,k E G J,k I S J,k F D D,k I T K,k I T Q,k J F A,k A M J,k E T J,k F K D,k J I O,k J S K,k J T M,k A R J,k J Q A]), ([N E G I,P A B L,P J O S,P I J O,P F G I,P B D J,N F L S,N K Q R,N I M Q,N E I K],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A R,k K I D,k D S G,k A R A,k D S Q,k J F D,k D S E,k B Q M,k D A G,k D S L,k B K Q,k E I E,k B Q L,k B O G,k D O R,k F R E,k E G J,k J F I,k I T J,k E M Q,k G G Q,k F I D,k G L G,k J F A,k A G D]),
  ([N L M S,P L S T,P L Q R,P Q R T,P I K O,P L Q S],[k A A A,k A A G,k A A M,k K I D,k J I M,k B S S,k B K E,k D A G,k K B J,k E G Q,k J F A]), ([N F L S,P F G I,P F I L,P B F I],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k B A J,k K M I,k K Q G,k A F L,k F I I,k D A G,k E G R,k A A Q,k A D Q,k E T Q,k D Q D,k E G Q,k E I G,k B R L,k A E J,k A E R,k D Q O,k B O J,k B R M,k D T B,k J F F,k B O L,k E G K,k B O G,k B Q Q,k E G D,k A T G,k F B S,k E G I,k E G J,k E I E,k A T F,k F G J,k F I K,k B F I,k F I R,k D Q R,k J F I,k K Q K,k F F L,k A Q R,k D R M,k I D O,k I I G,k A M K,k A Q Q,k F I T,k K Q M,k D D I,k D K J,k J Q G,k D K O,k J F S,k A T Q,k B F G,k B M J,k I T K,k E J J,k G D B,k D R K,k D R L,k D B B,k A M G,k E M M,k E T J,k K Q L,k J S K,k J T M]),
  ([N I L M,P F G I,N I L Q,N K Q R,P I J O],[k A A G,k A A M,k A A O,k A A R,k K I D,k D A G,k E G R,k A A Q,k E G Q,k J F I,k B R L,k J F A,k B O J,k B R M,k E T J,k F K D,k F L L,k F Q T,k F S K,k F T E,k B O L,k E G K,k B O G,k E G D,k E G I,k J I O,k J T J,k J S K,k J T M,k D S D,k J Q A]), ([N E G I,P F G I,P I L M,P A D E,N A B F],[k A A D,k A A I,k D J G,k D S E,k F T S,k F I D])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P F G I,P B F I,P F I L],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k A F L,k K M I,k K Q G,k K Q I,k K Q O,k F I I,k D A G,k E G R,k A A Q,k E T K,k E T Q,k D S I,k F A F,k E G Q,k B R L,k D E B,k D Q O,k B R M,k D T B,k B Q Q,k F B S,k E I E,k F I R,k J F I,k K Q Q,k F J B,k E L M,k I D O,k A B D,k D D I,k D B I,k K Q R,k F G D,k K F K,k J A T]), ([P I L M,P B F I,P F I L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k E L M,k F I L,k F I M,k F I O,k F I Q,k K M I,k K Q G,k K Q S,k I M L,k J E R,k E G R,k I M K,k B R B,k E I B,k A D Q,k E T Q,k F T Q,k D K R,k D Q F,k D T M,k E A B,k I M F,k B Q O,k E I F,k A E F,k A M Q,k J F F,k B G S,k D O Q,k D S T,k K G O,k F B S,k J T T]),
  ([P B F I,P F I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k A F L,k K M I,k K Q G,k K Q S,k K Q T,k B K D,k D A G,k E G R,k A A Q,k A D Q,k D K R,k D Q F,k D T L,k D T M,k E A B,k B D I,k E G Q,k B R L,k A E J,k A G E,k E I J,k E T L,k E T O,k F T K,k J F F,k J F G,k B E K,k J F A,k B O J,k D T B,k I T B,k B O F,k B S Q,k F A B,k E T J,k F F J,k F K D,k F Q T,k F T E,k B O L,k E G K,k F B S,k E G I,k E G J,k D R J,k G K I,k G K J,k J I O,k I S I,k I E B,k J Q K,k B J R,k D D I,k J Q E,k B J Q,k E O O]), ([N F G I,P F I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k K K K,k K Q G,k K R A,k B K D,k D K R,k D Q F,k D T L,k D T M,k D A G,k E G R,k B O B,k A A Q,k A F F,k B D I,k A G E,k E I J,k E T L,k E T O,k E G Q,k J F F,k B R L,k F T K,k D B T,k G G D,k B E K,k D O S,k B O F,k B O O,k F A B,k E G J,k E G M,k D R J,k I S L,k I S O,k I S I,k G G S,k J F I,k F B B,k D B B,k I T A,k J Q G,k I D O,k I E F,k G I M,k E M D]),
  ([N I L M,P F I L],[k A A G,k A A M,k A A O,k A A R,k K Q G,k K Q I,k K R A,k K R B,k E G R,k A A Q,k K O F,k J F G,k K Q Q,k B S Q,k F S E]), ([P A B D,N I L Q,P F I L],[k A A K,k A A M,k A A O,k A A R,k K L R,k K Q I,k K R A,k K R B,k K R D,k E G R,k E I J,k D S I,k K O F,k K A F,k K A G,k J F I,k E I R,k K A J]),
  ([P E G I,N I L Q,P F I L],[k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K I D,k K M I,k K Q G,k K Q I,k K R A,k K R B,k K R D,k K R E,k D A G,k E G R,k B O B,k A A Q,k G F Q,k K O F,k A F G,k E T K,k E G Q,k B R L,k A J A,k D J J,k J F F,k B O J,k D O S,k A I T,k J A T,k E G K,k D A Q,k F O K,k I B R,k F E K,k E G L,k K B I]), ([P L Q R,P F I L],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K Q G,k K Q I,k K R A,k K R B,k K R D,k F S E,k D A G,k E G R,k A A Q,k K O F,k A F G,k B A J,k B L T,k K R E,k K R F,k E G Q,k B R L,k J F F,k F R R,k D J G,k D S F,k D O S,k D T B,k B G S,k F B S,k F B A,k K B G,k I E F,k D D I]),
  ([P F I L],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K M I,k K Q G,k K Q I,k K R A,k K R B,k K R D,k K R G,k J E R,k D A G,k E G R,k A A Q,k D S I,k K O F,k A F G,k B E A,k B K I,k B M B,k I M L,k E G Q,k B R L,k F S B,k J F F,k J F I,k F S F,k F T L,k B Q O,k B Q T,k D E T,k D O S,k D T B,k B O G,k E I F,k F B S,k E G J,k K F G,k K G O,k A I T,k B L K,k D G R,k D M K,k D S E,k K F L,k E G E,k K A S,k E E L,k B L B,k J B D,k K F J,k I I O,k D A Q,k E I Q]), ([N L Q R,P A B D,P I L Q,P F G I,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K R I,k K A F,k B K D,k B K I,k B L T,k B M B,k J E R,k A B A,k D A G,k E G R,k B O B,k A A Q,k B E E,k D L K,k D R B,k I M Q,k E I R,k B K B,k B Q O,k A A T,k E G Q,k B S Q,k F T L,k F T M,k B E D,k B E I,k A K J,k E I K,k B I A,k B K K,k D O Q,k E B S,k E E R,k B O S,k B O G,k B Q Q,k K D K,k D J B,k D J E,k D J O,k I M E,k E G O,k E G J,k E I D,k K D G,k D I B,k B L K,k K D F,k B L J,k J B L,k J D F,k F M A,k K F R,k K F T,k J D B,k J B D,k J G F,k F L S]),
  ([P A B D,P I L Q,P F G I,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k K R J,k B M B,k J E R,k D A G,k B O B,k A A Q,k B E E,k D R B,k F Q O,k B Q O,k E G Q,k F T M,k B E D,k E I K,k D K E,k D O Q,k E B S,k E E R,k D J B,k E J G,k I B A,k K A L,k D I O,k E G L,k I Q O,k I J M]), ([P L Q R,P L M S,P F G I,N L M Q,N G M Q,N A B D,P G J K,P F J K,P D J K,P I L Q],[k A A B,k A A G,k A A I,k A A M,k K I D,k K R I,k F J S,k F L I,k D A G,k I M Q,k G I T,k G Q I,k G Q J,k E G Q,k B I A,k D B B,k D A M,k D A Q,k K J Q,k G L K,k I O J,k A L R,k J B L,k K D R,k F E R,k D L E,k G S S,k F R R]),
  ([P G J O,N L Q R,P I L Q,P F G I,P I M S,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K R I,k K R J,k B K I,k B L T,k B M B,k J E R,k D A G,k E G R,k B O B,k A A Q,k B E E,k D L K,k D R B,k I M Q,k I M R,k B Q O,k E G Q,k J D F,k B S Q,k F T L,k B E D,k A K J,k A M O,k B I A,k B I I,k D O Q,k D S T,k E B S,k B O S,k J D E,k B Q Q,k J R Q,k F B S,k E G O,k E I D,k K F O,k E T K,k F L S,k K D T,k D J B,k J B D,k D I O,k K D G,k I A R,k K F R]), ([N G J O,P I L Q,P L Q S,P F G I,P F J K,N A B D,N F G J],[k A A B,k A A K,k B B O,k D E J,k D L A,k D Q I,k B B M,k G A E,k E T K,k F F D,k D I O,k G Q I,k I B A,k D A M,k F G K,k G F O]),
  ([N L Q R,P E F G,P I L Q,P F G I,P I L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K R I,k F L Q,k K R J,k B K D,k B K I,k B L T,k B M B,k J E R,k E T K,k D A G,k E G R,k B O B,k A A Q,k B E E,k D L K,k B K B,k B Q O,k K E E,k E G Q,k B S Q,k F T L,k F T M,k B E D,k B E I,k D O Q,k E B S,k E E R,k E B R,k B O S,k B O G,k B Q Q,k D J B,k D J E,k F M D,k B K M,k E G O,k E G J,k E I D,k E I E,k K D G,k B L J,k K R O,k F M A,k J B L,k J D F,k K R M,k J D B,k K F T,k J G F]), ([P E F G,P I L Q,P F G I,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k A M R,k F L Q,k K R K,k K R Q,k B L T,k B M B,k J E R,k E T K,k D A G,k B O B,k A A Q,k I M Q,k A M O,k D M K,k B T I,k F J S,k F Q O,k B Q O,k E G Q,k D T E,k E F D,k F T M,k B I A,k B I I,k B T G,k D O Q,k E B S,k E E R,k G I R,k I A S,k J R Q,k I B A,k K R O,k K R L,k D I O,k J B L,k E G L,k K D T,k K A K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P I L Q,P I L M,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K R I,k K R K,k K R R,k B K I,k B M B,k J E R,k D A G,k E G R,k B O B,k A A Q,k D R B,k I M Q,k B Q O,k E G Q,k F T L,k F T M,k B I A,k D E R,k D O Q,k E E R,k B Q Q,k D Q L,k G B Q,k I M E,k E I E,k B A L,k D I B,k D Q I,k E T T,k J B L,k I T E,k I T D,k J D F,k E G L,k F F L,k K A R]), ([P L M S,P I L M,P F G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k F R D,k K R S,k B M B,k J E R,k D A G,k B Q O,k E G Q,k E B S,k E E R,k I O O,k J A T,k I M E,k D L A,k D Q I,k E T K,k D I O,k I B A,k A T B,k E R R,k A T A,k G A Q,k F D D,k D D M,k G O T]),
  ([N G J O,P I L M,P F G I],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k K R S,k K R T,k B K I,k B M B,k J E R,k D A G,k A A Q,k D L K,k B M F,k E B O,k E D J,k E I B,k J I F,k B Q O,k E F E,k F T L,k A K J,k B D K,k E B S,k E E R,k I O O,k B O G,k E B G,k I M E,k E G I,k E G J,k D E J,k D L A,k D Q I,k K B J,k E T K,k E B R,k D I O,k I B A,k F B J,k I I J,k A I K,k G A G,k D J J,k F G F,k K G F,k G O F,k G O T,k I L E,k A K A,k E Q D]), ([P G I L,P F G I],[k K R I,k B A O,k B A L]),
  ([P F J K,N F G K,N B I L,N F G M,P L Q R,P E F G,N E I R,P F G I,N D I L,N E I L],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K R I,k A M R,k G Q I,k I B A,k D K E,k E T K,k D A G,k E G R,k A A Q,k A M O,k D I M,k D I O,k E G Q,k F S I,k I R M,k I O B,k I O J,k I O O,k B O F,k B J S,k J D M,k F M F,k F F O,k F M B,k I J L,k D B G,k J G O,k E J G,k E K S,k E G I,k D A M,k F Q B,k F D Q,k D G B,k G S F,k F T D,k D B B,k D O R,k G G L]), ([P E F G,N B I L,P G K L,N E I R,P F G I,P G J K,N F G J,N D I L,N E I L,N I L M],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k A M R,k K S B,k I A T,k D G S,k D K D,k I B K,k G Q J,k D A G,k A A Q,k A M O,k E D L,k B S Q,k K S D,k D L O,k E B S,k E B T,k E D A,k A K M,k J A M,k J I G,k B R L,k J D I,k F A Q,k F D Q,k I J L,k D J K,k E J G,k F Q B,k D A O,k D A Q,k G S Q,k F E Q]),
  ([P G J O,P F G I],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A O,k A A R,k K I D,k K R I,k K S B,k B I S,k D A G,k E G R,k A A Q,k D R B,k I M R,k B I L,k E G Q,k J B R,k B I K,k J A T,k K R S,k B M D,k B M I,k J G A,k B S Q,k F J S,k F L I,k F Q O,k G J E,k D K D,k I B B,k F B Q,k K S E,k A O A,k D I B,k D R F,k A I F,k E I K,k E T T,k I T G,k I T I,k J I G,k G S L,k D O R,k D B B,k G I T]), ([P F J K,N D F G,P D G J,P L Q R,P K L S,P K Q R,N F K M,N E F G],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k B E L,k F L D,k F M T,k I T G,k D A G,k A A Q,k D R B,k B E K,k E E S,k E F K,k A O T,k E T T,k B D K,k F T L,k A O S,k D I F,k D I Q,k I O L,k F F T,k F O D,k F Q K,k G F S,k D J T,k E J G,k D A K,k D A S,k F E G,k G S J]),
  ([N E F G,P L Q R,N G J O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k D Q I,k D A G,k A A Q,k I M E,k E F K,k D M Q,k D S I,k E E R,k E E S,k E E T,k I M S,k J I G,k B R L,k F J Q,k F T J,k G G G,k A G G,k K S G,k D R F,k I Q B,k G G F,k D I F]), ([N D F G,N I K M,P E F G,P K L S,N J K Q,P D F J,N F G O,N G J O],[k A A A,k A A B,k A A G,k A A M,k K I D,k A K M,k D D K,k B K D,k F Q I,k D A G,k F L D,k B K B,k G B E,k E I G,k E R Q,k J B G,k I B J,k D L F]),
  ([N A B D,P F G J,N J K Q,P K L S,P A F G,N B D F],[k A A B,k A A G,k A A M,k K I D,k G B D,k D A O,k D A G,k F F I,k E D L,k G T F]), ([P F G J,P K L S,N J K Q,P E F G,N I K M,P D F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A R,k K I D,k B K D,k E T F,k F J Q,k F K K,k F Q I,k D A G,k B K B,k G G I,k G M S,k E I G,k F B I,k J B G,k I B J,k D E M,k K S K,k E J G,k G B G,k I J Q,k D K I]),
  ([N F J K,P E G I,N G J O,P E F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A R,k K I D,k D L Q,k D A G,k E B T,k E D A,k A A Q,k E F K,k B R L,k F T L,k J I G,k F T J,k I Q B,k K S J,k K S L,k E A G,k F O S,k J D I,k D J J,k F A Q]), ([P D E G,P G K M,N G I L,N D F J,P E I L,P E F J,N G K Q,P D G I,P G K L],[k A A G,k A A K,k A A R,k A I K,k F A S,k F B L,k I E E,k J D G,k D M A,k J G R]),
  ([N F G J,P F G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k K I D,k K R I,k K S B,k K S F,k B K D,k B O D,k E A I,k D A G,k A A Q,k D M K,k D S E,k B B O,k D E J,k D L A,k D Q I,k K S A,k B K B,k E A J,k E G F,k E I G,k B B M,k E T K,k K S M,k B E B,k E B J,k E B K,k E B L,k B D O,k B G E,k B I K,k D I O,k B E L,k B D T,k E T J,k F K D,k F L L,k F Q T,k J I L,k B S Q,k F M T,k I A R,k I B A,k B E K,k J I G,k F Q O,k B O G,k B R F,k E B E,k J B B,k K L B,k E G J,k J R Q,k G A E,k K L F,k B S D,k K G E,k A L F,k D A M,k K J Q,k F O A,k A I G,k F D R,k G F O,k D B B,k K M G,k E A O,k G L F,k J B S,k K S O,k D J J,k F G F,k K G F,k E B R,k J D G,k J O L,k J G R]), ([P F G I],[k A A B,k A A G,k A A I,k A A R,k K R I,k K S B,k K S F,k K S Q,k A A Q,k D S E,k K S A,k I M E,k E B K,k D S I,k E E S,k B S Q,k J I G,k K S I,k A M T,k K S M,k F M T])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N I L M,P E G I,P F J K,N D E F,P E I L,P A D F,N D F J,P B D J],[k A A D,k A A G,k A A R,k K R I,k K S R,k A A Q,k B E B,k E B J,k D T L,k B A R,k E T J,k F K D,k F Q T,k J I L,k F T K,k K K E,k D L S]), ([P E G I,N D F J,P F J K,P D J K,P A J K,N D E J,N D E F,P E I L,P L Q R,N G J O],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A R,k K S R,k B F R,k B T I,k F Q O,k B O B,k B A B,k D K R,k E A B,k B B F,k B T G,k E A G,k F A M,k B B M,k E T I,k D J J,k D D M,k D F D,k K J Q,k E R J,k G A B,k D B B,k K S S,k B M F,k F O K,k K A E,k E G L]),
  ([N D F J,P L Q R,P F J K,P E F J,P D J K,P A J K,N D E J,P I K M,N G J O],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A R,k K I D,k K R I,k K S R,k A G S,k I A R,k I B A,k B K J,k A A Q,k B A K,k E A B,k F Q F,k K S T,k B D O,k B G D,k I O E,k D E E,k D J G,k I A I,k E G J,k F A S,k F B A,k F B B,k E A T,k E B B,k J D O,k J D Q,k F K D,k E G E,k E B G,k J J Q]), ([N E G I,N B D F,P E F J,N D I J,P F J K,P I K M],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A O,k A A R,k K I D,k K R I,k K S R,k F K F,k F M R,k F M S,k I A R,k I B A,k D J G,k A A Q,k E B M,k B A K,k E I E,k E I F,k A J F,k E I T,k F B A,k F D E,k D A M,k E A S,k E A T,k A T L,k F K D,k K K A]),
  ([N L M Q,P E G I,P L Q R,P F J K,P D J K,P A J K,N D E J],[k A A B,k A A D,k A A G,k A A I,k A A R,k K R I,k K S R,k B T I,k B O B,k E B J,k B A B,k E A B,k B T G,k E A G,k F O K,k E T I,k E G L,k K A E]), ([P L Q R,P E F J,P D J K,P A J K,N D E J,P F J K,P I K M,N G J O],[k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K S R,k A G S,k K T A,k F M S,k I B A,k B T I,k D A G,k A A Q,k D T M,k F E F,k G O T,k E I F,k E F E,k A E A,k F D F,k F F L,k G T O,k K T B,k K T D,k A T M,k F K D,k K K A]),
  ([P E F J,N G J O,P A J K,N D E J,P F J K,P I K M,P D J K],[k A A B,k A A D,k A A I,k K I D,k K R I,k K S R,k K T E,k F M R,k I A R,k B A K,k E A B,k E B O,k E I E,k E B A,k F O M,k E R L,k D E E]), ([N G J O,N D E J,P A J K,P F J K,P I K M,P D J K],[k A A D,k A A G,k A A I,k A A K,k A A R,k K R I,k K S R,k K T F,k B F R,k A A Q,k D R B,k B A B,k D Q F,k E A B,k B B F,k A O B,k B B M,k A R R,k D I O,k A R Q,k G F R,k D D I,k G A A,k E M A,k E M B,k E B J,k E B R,k E T J,k J Q B]),
  ([N E F J,N A L M,N B L M,P I K M,N F K O,N D E J,P F K L,N F J O],[k A A D,k A A I,k A A K,k K R I,k K S R,k A Q E,k D I O,k D R B,k D Q F,k E A B,k A Q D,k G F R,k D D I,k G A A,k E M B,k J Q B,k E B R]), ([N L S T,P B D F,N D J O,P F J K,N E L M,N A L M,N D E F,P E I L,P A D F,N F G M,N B L M,P E G L],[k A A B,k A A D,k A A G,k A A I,k A A R,k K R I,k K S R,k A B T,k E Q G,k A A Q,k E B R,k B A K,k D K R,k D T L,k E A B,k B T T,k I I J,k E B B,k F T K,k B T S,k E O M,k D L S,k B T D,k D J G,k E R G,k K K E,k G A B,k D B B]),
  ([P E G I,P E I L,N E L M,P L Q R,P L S T,N A L M,P F J K,N D E F,N F G M,N B L M],[k A A D,k A A G,k A A I,k A A M,k A A R,k K I D,k K R I,k K S R,k A R F,k B T I,k D A G,k A A Q,k B A K,k D K R,k D T L,k E A B,k F Q F,k B T G,k E G Q,k F T K,k F O Q,k K K A,k I O F,k J F S,k D L S,k D D M,k D F D,k K J Q,k E A E,k K K E,k G F E,k D B B,k G A B]), ([P L M Q,P G J Q,P F J K,P I K M,N D E J],[k A A B,k A A D,k A A G,k A A I,k A A L,k A A M,k A A R,k K I D,k K R I,k K S R,k B E L,k D A G,k A A Q,k B A K,k E A B,k B E K,k E G F,k E G Q,k B S R,k E T J,k F K D,k F Q T,k F S K,k J I K,k J I L,k B S Q,k B D D,k F S S,k I O O,k I O Q,k K T I,k A G S,k E Q T,k I A R,k I B A,k K K A,k D D M,k D F D,k K J Q,k A B O,k K T J,k K T K,k D E E,k D J G,k E R M,k G E R,k J D S,k J E B,k D M A,k I E G]),
  ([P D E G,N D E F,P L Q T,P F J K,P G L M],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k K I D,k K R I,k K S R,k F B A,k D A G,k E G R,k B T M,k B E E,k E A B,k I A R,k E G Q,k B E D,k D D E,k D I O,k D J B,k I O O,k F S S,k J E M,k I S F,k E O O,k I J D]), ([P E G I,N L M Q,P F J K,P D J K,P A J K,N D E J],[k A A E,k A A I,k K I D,k K R I,k K S R,k K T D,k B Q S,k E A B,k E B O,k E I E,k F O M]),
  ([N L Q R,P F J K,P D J K,P A J K,N L M Q,P E J K],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K I D,k K R I,k K S R,k B S O,k B Q S,k E G S,k F B S,k D A G,k E F S,k B E E,k D L K,k D R B,k E B J,k E B O,k B A B,k B A K,k E A B,k B R B,k E I E,k K T O,k E G Q,k B S M,k B E D,k E A G,k E B A,k B G T,k E I F,k F J I,k F K T,k J E D,k D E E,k D J G,k B F E,k F S T,k K F G,k D B T,k D D O,k E R L,k F B D,k D J E,k K D I,k E Q M,k I A R,k A O I,k G Q G,k D I O,k D A M,k I O J,k I Q A,k E M G,k G J T]), ([N K M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k K S R,k B Q Q,k D A G,k B O B,k D E S,k D O R,k D T A,k E B T,k E E S,k D R B,k B A K,k D T M,k E A B,k E I E,k E F K,k E G Q,k F B S,k B T G,k J E S,k E T I,k K T G,k B J B,k K T L,k E A T,k E B J,k K T O,k K T Q,k D J G,k F S S,k K A E,k E B Q,k E G L,k K T M,k F J G,k G F R])
]
private def rs25 : List (List Lit × List Cid) := [
  ([],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A R,k K I D,k K R I,k K S R,k K T R,k B K D,k D A G,k A A Q,k D R B,k D T L,k E A B,k B K B,k E D L,k E G Q,k B R M,k F T L,k J I G,k F T K,k B G D,k B R L,k D T O,k F L G,k B Q E,k F J F,k F O I,k F S O,k G F R,k G G D,k D E E,k D J G,k D K I,k E R K,k I J G,k K K I,k E J D,k D L R,k D A T,k G G E,k F F A,k D A O,k G T A])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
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
  have he13 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2.main
