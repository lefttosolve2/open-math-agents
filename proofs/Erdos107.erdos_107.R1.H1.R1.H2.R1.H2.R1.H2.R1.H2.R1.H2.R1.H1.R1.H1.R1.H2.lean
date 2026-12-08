import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1610 original clauses, 245
learned clauses, 8862 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [P D J K], [P I K M], [N K Q R]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m2F A B D F, .m3F A B D F, .m2F A B D G, .m3F A B D G, .m1F A B D J, .m2F A B E F, .m1T A B E G,
  .m2F A B E J, .m1T A B F J, .m3F A D E F, .m3F A D E G, .m3T A D F G, .m2F A D F J, .m3T A D F J, .m1T A E F G,
  .m3T A E F G, .m3T A E F L, .m3T A E G I, .m3T A E G L, .m3T A E I L, .m2F A F J K, .m3F A F J K, .m1T B D E F,
  .m3T B D E F, .m3T B D E G, .m3T B D E I, .m1T B D E J, .m3T B D E J, .m3T B D E L, .m2T B D F G, .m3T B D F G
]
private def sp1 : List (OrigSpec) := [
  .m3T B D F I, .m1T B D F J, .m3T B D F J, .m3T B D F L, .m1F B D F M, .m1F B D G I, .m2F B D G I, .m1T B D G J,
  .m3T B D J K, .m3F B D J R, .m1T B E F M, .m1F B E G I, .m3F B F M R, .m3T B G I L, .m3F B J M O, .m1F D E F G,
  .m1F D E F I, .m2F D E F I, .m2T D E F I, .m3F D E F I, .m1T D E F J, .m1F D E F K, .m2F D E F K, .m3F D E F K,
  .m3T D E F L, .m2F D E F M, .m2F D E G I, .m3F D E G I, .m2F D E G K, .m3F D E G L, .m3F D E G M, .m1F D E I J
]
private def sp2 : List (OrigSpec) := [
  .m2F D E I K, .m2F D E J K, .m2F D E J M, .m2F D E J Q, .m1T D E K L, .m2F D E K M, .m3F D E K M, .m2F D F G I,
  .m3F D F G I, .m2F D F G J, .m2F D F G L, .m2T D F G L, .m1F D F G M, .m2F D F I K, .m3F D F I K, .m2T D F I L,
  .m3T D F I L, .m1F D F I M, .m3F D F I M, .m1T D F J K, .m2F D F J K, .m3F D F J K, .m2F D F J M, .m1T D F J Q,
  .m2F D F J Q, .m1T D F J R, .m2F D F J R, .m1T D F K L, .m1F D F K M, .m2F D F K M, .m3F D F K M, .m3F D F M R
]
private def sp3 : List (OrigSpec) := [
  .m3F D F Q R, .m1T D G J K, .m2F D G J K, .m2T D G L O, .m3T D G L O, .m2T D J K L, .m3T D J K L, .m3T D J K R,
  .m3F D J Q R, .m3F D J Q S, .m2F D M R S, .m3F D M R S, .m2F E F G I, .m3F E F G I, .m2F E F G J, .m2F E F G L,
  .m2T E F G L, .m2T E F G O, .m2T E F I L, .m1T E F I M, .m2T E F I O, .m3F E F J R, .m2T E F K L, .m2T E F L O,
  .m1T E G I L, .m2T E G I L, .m1T E G I M, .m2T E G K L, .m2T E G L O, .m3T E G L O, .m2T E I K L, .m2F E I L M
]
private def sp4 : List (OrigSpec) := [
  .m3F E I L M, .m2T E I L O, .m3T E I L O, .m3T E I L S, .m2T E I M O, .m2T E I O S, .m2T E J K L, .m1T E J K O,
  .m2T E J K O, .m2T E J K Q, .m2T E K M O, .m3F E K O Q, .m3T E L M O, .m3T E O Q R, .m1F F G I J, .m3F F G I J,
  .m1F F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m3F F G I L, .m1F F G L M, .m2T F G L O, .m2T F I J K,
  .m2T F I K M, .m3T F I K M, .m2T F I L O, .m3T F I L O, .m2T F I M O, .m3F F I M O, .m3T F I M O, .m2T F J K L
]
private def sp5 : List (OrigSpec) := [
  .m3T F J K L, .m2T F J K M, .m3F F J K M, .m3T F J K M, .m1T F J K Q, .m3F F J K Q, .m1T F J K R, .m3F F J K R,
  .m2F F J Q R, .m3F F J Q R, .m3F F J Q S, .m2F F J R S, .m1F F K L M, .m3F F K L M, .m2T F K M O, .m3F F K M O,
  .m3T F K M O, .m3F F K M Q, .m2F F K M R, .m3F F K M R, .m3F F K O Q, .m3F F K Q R, .m3T F L M O, .m1T F L M Q,
  .m1F F M Q R, .m3F F M Q R, .m2F F M R S, .m3F F M R S, .m1F G I K L, .m2T G I K L, .m1T G I K M, .m2T G I K M
]
private def sp6 : List (OrigSpec) := [
  .m3T G I K M, .m3T G I K Q, .m1T G I L M, .m1F G I L O, .m1T G I L O, .m2T G I L O, .m3T G I L O, .m2T G I M O,
  .m3T G I M O, .m3T G I M Q, .m1F G I O Q, .m2T G J K L, .m3T G J K L, .m1T G J K Q, .m3F G K L M, .m3F G K L O,
  .m1F G L M O, .m2T G L M O, .m3T G L M O, .m3T G L M Q, .m1F G L O Q, .m2F G L O Q, .m3T G L O Q, .m3T G L O R,
  .m1T G M O R, .m2T G M O R, .m3T G M O R, .m2F G M Q R, .m3T G O Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M
]
private def sp7 : List (OrigSpec) := [
  .m1T I J K Q, .m3T I J K Q, .m1T I J K R, .m2F I J K R, .m2T I J M Q, .m2F I K L O, .m2T I K M O, .m3T I K M O,
  .m1F I K Q R, .m3F I K Q R, .m2T I L M O, .m3T I L M O, .m1F I L M Q, .m2F I L M Q, .m1F I L O Q, .m2F I L O Q,
  .m3F I L O R, .m1T I L Q R, .m2F I L Q R, .m3F I M O Q, .m2T I M O R, .m3T I M O R, .m2T I M O S, .m3T I M O S,
  .m1F I M Q R, .m2F I M Q R, .m2T I M Q R, .m2T I M Q S, .m3T I M Q S, .m3T I O Q R, .m1T J K L M, .m3T J K L M
]
private def sp8 : List (OrigSpec) := [
  .m1T J K L O, .m3F J K M O, .m1F J K M Q, .m3F J K M Q, .m3T J K M Q, .m3F J K M R, .m3F J K M S, .m1F J K O Q,
  .m3F J K O Q, .m2F J K O R, .m3F J K O R, .m1F J K Q R, .m2F J K Q R, .m3F J K Q R, .m3F J K Q T, .m2F J K R T,
  .m3F J K R T, .m2F J K S T, .m3F J K S T, .m3F J L M R, .m2F J L Q R, .m1F J M Q R, .m2F J M Q R, .m2T J Q R S,
  .m2T J Q R T, .m3T J Q R T, .m3F J R S T, .m2F K L M Q, .m2F K L O Q, .m2F K L O S, .m2F K L Q S, .m2F K L R S
]
private def sp9 : List (OrigSpec) := [
  .m3F K M O Q, .m1F K M O R, .m1F K M Q R, .m2T K M Q R, .m2F K M Q S, .m3F K M Q S, .m1F K M S T, .m2T K O Q R,
  .m3T K O Q R, .m2F K Q R S, .m3F K Q R S, .m3F K Q R T, .m2F K Q S T, .m2F L M O R, .m2T L M O R, .m3T L M O R,
  .m2T L M O S, .m3T L M O S, .m2F L M Q R, .m2T L M Q R, .m3T L M Q R, .m2T L M Q S, .m3T L M R S, .m2T L O Q R,
  .m3T L O Q R, .m2F L O R S, .m3F L O R S, .m2F L Q R S, .m1F M O Q R, .m2T M O Q R, .m1T M O R S, .m2F M O R S
]
private def sp10 : List (OrigSpec) := [
  .m2F M Q R S, .m2F M Q S T, .m3T O Q R T, .m2T O Q S T, .m3F Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I,
  .k5 A B D E L, .k5 A B D E M, .k5 A B D E O, .k5 A B D F G, .k5 A B D F L, .k5 A B D F M, .k5 A B D G L, .k5 A B D I L,
  .k5 A B D I M, .k5 A B D J K, .k5 A B D K L, .k5 A B D L O, .k5 A B E F G, .k5 A B E F I, .k5 A B E F O, .k5 A B E G L,
  .k5 A B E I L, .k5 A B E L O, .k5 A B F G L, .k5 A B F L O, .k5 A B G I L, .k5 A B G L O, .k5 A B J K L, .k5 A D E G L
]
private def sp11 : List (OrigSpec) := [
  .k5 A D E G O, .k5 A D E L O, .k5 A D F G L, .k5 A D F I L, .k5 A D G I L, .k5 A D G I M, .k5 A D J K L, .k5 A E F G L,
  .k5 A E G I L, .k5 A E G L O, .k5 A E G M O, .k5 A E I L O, .k5 A E L M O, .k5 A F G L O, .k5 A F G M O, .k5 A F J K L,
  .k5 A G I L O, .k5 A I J K L, .k5 A J K L M, .k5 A J K L Q, .k5 A J K M O, .k5 B D E F G, .k5 B D E F I, .k5 B D E F L,
  .k5 B D E F M, .k5 B D E F O, .k5 B D E G I, .k5 B D E G K, .k5 B D E G L, .k5 B D E G M, .k5 B D E G O, .k5 B D E I L
]
private def sp12 : List (OrigSpec) := [
  .k5 B D E I M, .k5 B D E I O, .k5 B D E K L, .k5 B D E K O, .k5 B D E K Q, .k5 B D E L O, .k5 B D E M O, .k5 B D E O S,
  .k5 B D F G K, .k5 B D F G L, .k5 B D F G M, .k5 B D F G O, .k5 B D F I L, .k5 B D F I M, .k5 B D F I O, .k5 B D F I R,
  .k5 B D F K L, .k5 B D F K M, .k5 B D F L O, .k5 B D F M O, .k5 B D G I K, .k5 B D G I L, .k5 B D G I O, .k5 B D G I Q,
  .k5 B D G K L, .k5 B D G K Q, .k5 B D G L O, .k5 B D G M O, .k5 B D G O R, .k5 B D I K L, .k5 B D I K M, .k5 B D I L O
]
private def sp13 : List (OrigSpec) := [
  .k5 B D I L R, .k5 B D I M O, .k5 B D I O R, .k5 B D J K L, .k5 B D L M O, .k5 B D L O R, .k5 B D L O S, .k5 B D M O R,
  .k5 B E F G L, .k5 B E G I L, .k5 B E G L O, .k5 B E G M O, .k5 B E L O S, .k5 B E M O R, .k5 B F G L O, .k5 B F G L R,
  .k5 B F I L O, .k5 B F J K L, .k5 B F L R S, .k5 B F M O R, .k5 B G I K L, .k5 B G I K M, .k5 B G I L O, .k5 B G I M O,
  .k5 B G L M O, .k5 B G L O S, .k5 B G M O R, .k5 B L M O S, .k5 D F G K M, .k5 D F G L O, .k5 D F G L R, .k5 D F I K L
]
private def sp14 : List (OrigSpec) := [
  .k5 D F I K M, .k5 D F I L O, .k5 D F I M O, .k5 D F I Q S, .k5 D F J K L, .k5 D F J K Q, .k5 D F J L O, .k5 D F K M O,
  .k5 D F L M O, .k5 D F O R S, .k5 D G I J K, .k5 D G I K L, .k5 D G I K M, .k5 D G I L O, .k5 D G I M O, .k5 D G I Q R,
  .k5 D G J K L, .k5 D G L M O, .k5 D G L O R, .k5 D G L O S, .k5 D I J K L, .k5 D I J K M, .k5 D I J K Q, .k5 D I K M O,
  .k5 D J K M O, .k5 D J K M Q, .k5 D J K M R, .k5 D J K M S, .k5 D J K Q T, .k5 D L M O S, .k5 D M O Q R, .k5 E F G K L
]
private def sp15 : List (OrigSpec) := [
  .k5 E F G L O, .k5 E F G L R, .k5 E F G M O, .k5 E F G O R, .k5 E F G O S, .k5 E F I K L, .k5 E F I K M, .k5 E F I L O,
  .k5 E F I L R, .k5 E F I M O, .k5 E F I O R, .k5 E F I O S, .k5 E F I Q R, .k5 E F I Q S, .k5 E F J K L, .k5 E F K M O,
  .k5 E F L M O, .k5 E F L Q R, .k5 E F L R S, .k5 E F M O R, .k5 E G I J K, .k5 E G I K L, .k5 E G I K M, .k5 E G I K R,
  .k5 E G I L O, .k5 E G I L Q, .k5 E G I L R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I O R, .k5 E G I O S
]
private def sp16 : List (OrigSpec) := [
  .k5 E G I Q R, .k5 E G I Q S, .k5 E G J K L, .k5 E G J L O, .k5 E G K M O, .k5 E G L M O, .k5 E G L O R, .k5 E G L O S,
  .k5 E G L Q R, .k5 E G L R S, .k5 E G M O R, .k5 E G M O T, .k5 E G M Q R, .k5 E G O Q R, .k5 E I J K L, .k5 E I K M O,
  .k5 E I K R S, .k5 E I L M O, .k5 E I L O R, .k5 E I L O S, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L R S, .k5 E I M O R,
  .k5 E I M O S, .k5 E I M Q R, .k5 E I M Q S, .k5 E I O Q R, .k5 E I O R S, .k5 E I Q R S, .k5 E I Q S T, .k5 E J O Q R
]
private def sp17 : List (OrigSpec) := [
  .k5 E L M O R, .k5 E L M O S, .k5 E L M O T, .k5 E L M Q R, .k5 E L M Q S, .k5 E L M R S, .k5 E L O Q R, .k5 E L O R S,
  .k5 E L O R T, .k5 E L O S T, .k5 E L Q R S, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 E M Q R S, .k5 E M Q S T,
  .k5 E O Q R S, .k5 E O Q R T, .k5 E O R S T, .k5 F G L M O, .k5 F G L O R, .k5 F G L O S, .k5 F G M O R, .k5 F G M R S,
  .k5 F I J K L, .k5 F I J K M, .k5 F I J K O, .k5 F I J K Q, .k5 F I K M O, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O S
]
private def sp18 : List (OrigSpec) := [
  .k5 F I L M O, .k5 F I L Q R, .k5 F J Q R S, .k5 F J Q R T, .k5 F K M R S, .k5 F L M O R, .k5 F L M O S, .k5 F L M Q R,
  .k5 F L M Q S, .k5 F L M R S, .k5 F L O Q R, .k5 F L O R S, .k5 F L O S T, .k5 F L Q S T, .k5 F M O Q R, .k5 F M Q R T,
  .k5 F O Q R T, .k5 F O R S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K Q, .k5 G I K M O, .k5 G I K M Q,
  .k5 G I K M R, .k5 G I K M S, .k5 G I K M T, .k5 G I K O S, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O, .k5 G I L O Q
]
private def sp19 : List (OrigSpec) := [
  .k5 G I L O R, .k5 G I L O S, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L R S, .k5 G I M O R, .k5 G I M O S, .k5 G I M Q R,
  .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G I O S T, .k5 G I Q R S, .k5 G I R S T, .k5 G J L M O,
  .k5 G J Q R S, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q S, .k5 G L M Q T, .k5 G L M R S,
  .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L Q R S, .k5 G L R S T, .k5 G M O Q R, .k5 G M Q R S
]
private def sp20 : List (OrigSpec) := [
  .k5 G M Q R T, .k5 G M R S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O Q S T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O,
  .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M S, .k5 I J K O Q, .k5 I J K Q T,
  .k5 I J L M O, .k5 I J L O R, .k5 I J M Q R, .k5 I J M R S, .k5 I J Q R S, .k5 I K M O R, .k5 I K M O S, .k5 I K M O T,
  .k5 I K M Q R, .k5 I K M Q S, .k5 I K M Q T, .k5 I K M R S, .k5 I K M S T, .k5 I K O S T, .k5 I K Q S T, .k5 I L M O R
]
private def sp21 : List (OrigSpec) := [
  .k5 I L M O S, .k5 I L M Q R, .k5 I L M Q S, .k5 I L O Q R, .k5 I L O R S, .k5 I L O S T, .k5 I L Q R S, .k5 I M Q R S,
  .k5 I M Q R T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T, .k5 J O Q R T, .k5 K O Q R S, .k5 K O Q R T,
  .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T,
  .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 M O Q R S, .k5 M O Q R T, .k5 M O R S T, .k5 M Q R S T
]
private def sp22 : List (OrigSpec) := [
  .k5 O Q R S T, .k6 A B D F G I, .k6 A B D F I J, .k6 A B D F I K, .k6 A B D F I Q, .k6 A B D F J K, .k6 A B D F J M, .k6 A B D F J Q,
  .k6 A B D F J R, .k6 A B D F J S, .k6 A B D F J T, .k6 A B D F K M, .k6 A B D F M R, .k6 A B D F O Q, .k6 A B D F Q R, .k6 A B D F R S,
  .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G I J, .k6 A B D G J Q, .k6 A B D G J T, .k6 A B D I J R, .k6 A B D I J T, .k6 A B D J M Q,
  .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T, .k6 A B D J Q R, .k6 A B D J Q S, .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T
]
private def sp23 : List (OrigSpec) := [
  .k6 A B D R S T, .k6 A B E F I J, .k6 A B E G I J, .k6 A B F G I J, .k6 A B F J Q R, .k6 A B F J R T, .k6 A B F J S T, .k6 A B F R S T,
  .k6 A B J K M Q, .k6 A B J K Q R, .k6 A B J O R S, .k6 A B J Q R S, .k6 A B J Q R T, .k6 A B J R S T, .k6 A D E I J S, .k6 A D F I K R,
  .k6 A D F J Q R, .k6 A D F J R S, .k6 A D F J S T, .k6 A D F M R S, .k6 A D F R S T, .k6 A D J Q R S, .k6 A D J Q R T, .k6 A D J R S T,
  .k6 A E F J Q R, .k6 A E F J R S, .k6 A E F J R T, .k6 A E F J S T, .k6 A E F R S T, .k6 A E G I J R, .k6 A E I J R T, .k6 A E I J S T
]
private def sp24 : List (OrigSpec) := [
  .k6 A E J R S T, .k6 A F J K M O, .k6 A F J K M R, .k6 A F J K M S, .k6 A F J K M T, .k6 A F J K Q R, .k6 A F J K S T, .k6 A F J Q R S,
  .k6 A F J Q R T, .k6 A F J R S T, .k6 A F K Q R S, .k6 A F M Q R S, .k6 A F M R S T, .k6 A G I K Q R, .k6 A I J R S T, .k6 A J K M O Q,
  .k6 A J K M Q R, .k6 A J K M S T, .k6 A J K Q R S, .k6 A J K Q R T, .k6 A J K R S T, .k6 A J M O R S, .k6 A J M R S T, .k6 A K M O R S,
  .k6 A K M Q R S, .k6 B D F G I J, .k6 B D F J Q R, .k6 B D F J R T, .k6 B D G I J R, .k6 B D G I J T, .k6 B D G I K R, .k6 B D G J R T
]
private def sp25 : List (OrigSpec) := [
  .k6 B D I K Q R, .k6 B D I K S T, .k6 B D J R S T, .k6 B D K M Q R, .k6 B D K M Q S, .k6 B D K Q R T, .k6 B E F G I J, .k6 B E F J M S,
  .k6 B E F J Q R, .k6 B E F J Q S, .k6 B E F J S T, .k6 B E J K M Q, .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K Q R,
  .k6 B E J L M Q, .k6 B E J L O Q, .k6 B E J M Q R, .k6 B E J Q R S, .k6 B E J Q R T, .k6 B F J K M Q, .k6 B F J K Q R, .k6 B G I K Q R,
  .k6 B J K M O Q, .k6 B J K M O R, .k6 B J K M Q R, .k6 B J K O R S, .k6 B J K Q R S, .k6 B J K Q R T, .k6 B J K R S T, .k6 D E F G I J
]
private def sp26 : List (OrigSpec) := [
  .k6 D E F I J R, .k6 D E F I J S, .k6 D E F I J T, .k6 D E F J M S, .k6 D E F J Q R, .k6 D E F J Q S, .k6 D E F J R S, .k6 D E F J R T,
  .k6 D E F J S T, .k6 D E F K M R, .k6 D E F K Q R, .k6 D E F K R S, .k6 D E F K R T, .k6 D E G I J R, .k6 D E G I J S, .k6 D E G I J T,
  .k6 D E G I O Q, .k6 D E G J M R, .k6 D E G L O Q, .k6 D E I J Q R, .k6 D E I J S T, .k6 D E I K Q R, .k6 D E I M O Q, .k6 D E J K Q R,
  .k6 D E K Q R T, .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I J T, .k6 D F G I K R, .k6 D F G K Q R, .k6 D F I J S T, .k6 D F I K Q R
]
private def sp27 : List (OrigSpec) := [
  .k6 D F I M O Q, .k6 D F I M Q R, .k6 D F I Q R S, .k6 D F I Q R T, .k6 D F J K M O, .k6 D F J K Q R, .k6 D F K M O Q, .k6 D F K M Q R,
  .k6 D F K Q R S, .k6 D F K Q R T, .k6 D F K R S T, .k6 D F M R S T, .k6 D G I K Q R, .k6 D G I Q R T, .k6 D G J K M S, .k6 E F G I J Q,
  .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K R, .k6 E F G I O Q, .k6 E F G J L M, .k6 E F I L O Q, .k6 E G I J S T,
  .k6 E G K Q R T, .k6 E J K M O Q, .k6 E J K Q R S, .k6 E J K Q R T, .k6 E J K R S T, .k6 E K Q R S T, .k6 F G I J S T, .k6 F G I K O Q
]
private def sp28 : List (OrigSpec) := [
  .k6 F G I K O R, .k6 F G I K Q R, .k6 F G I K R T, .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I L M S, .k6 F G I L M T, .k6 F G I L O Q,
  .k6 F G I L Q S, .k6 F G I M Q R, .k6 F G I M Q S, .k6 F G I O Q S, .k6 F G I Q R S, .k6 F G I Q R T, .k6 F G J K M R, .k6 F G J K M S,
  .k6 F G J K M T, .k6 F G J K Q R, .k6 F G J K S T, .k6 F G J L O Q, .k6 F G K L O Q, .k6 F G K M O Q, .k6 F G K O R S, .k6 F G K Q R S,
  .k6 F G K R S T, .k6 F G L M Q R, .k6 F G L M Q S, .k6 F G L O Q S, .k6 F G L Q R S, .k6 F I K Q R S, .k6 F I L M Q R, .k6 F I L M R S
]
private def sp29 : List (OrigSpec) := [
  .k6 F J K M O Q, .k6 F J K M O R, .k6 F J K M O S, .k6 F J K M Q R, .k6 F J K M S T, .k6 F J K O R S, .k6 F J K Q R S, .k6 F J K Q R T,
  .k6 F J K Q S T, .k6 F J K R S T, .k6 F J M Q S T, .k6 F J M R S T, .k6 F K L O Q S, .k6 F K L O R S, .k6 F K L Q R S, .k6 F K L Q R T,
  .k6 F K M O R S, .k6 F K M Q R S, .k6 F K M Q R T, .k6 F K M R S T, .k6 F K Q R S T, .k6 G J K Q R T, .k6 J K M O Q S, .k6 J K M O R S,
  .k6 J K M O S T, .k6 J K M Q R S, .k6 J K M Q R T, .k6 J K M Q S T, .k6 J K M R S T, .k6 J K Q R S T, .k6 K L Q R S T, .k6 K M Q R S T
]
private def sp30 : List (OrigSpec) := [
  .k6 L M Q R S T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B G, .j44 A I D F E G, .j44 A J B F E G, .j44 A J B F E I,
  .j35 A J B E G I, .j35 A J E B D G, .j35 A J F B D G, .j35 A J F B D I, .j35 A J F D E I, .j44 A K D F E I, .j35 A K F B D I, .j35 A K J B D F,
  .j35 A K J B D G, .j35 A K J B D I, .j35 A K J B E F, .j35 A K J B F I, .j35 A K J B G I, .j35 A K J D E F, .j35 A K J D E I, .j35 A K J D F I,
  .j35 A K J D G I, .j35 A K J E F I, .j35 A K J E G I, .j35 A K J F G I, .j44 A L F K B D, .j44 A L G J B D, .j44 A L J K B D, .j44 A L J K D E
]
private def sp31 : List (OrigSpec) := [
  .j44 A L J K E G, .j44 A L J K E J, .j44 A L J K F G, .j44 A M B D E F, .j44 A M B D E G, .j44 A M D E B F, .j44 A M D E B G, .j44 A M D F B E,
  .j44 A M F G B D, .j44 A M J K B D, .j44 A M J K D F, .j35 A M F B D J, .j35 A M F F J K, .j35 A M F G J K, .j35 A M J B D F, .j35 A M J B D K,
  .j35 A M J D F K, .j35 A M K F J L, .j44 B I D E F G, .j44 B I D F E G, .j44 B J D E D F, .j44 B K D E G I, .j35 B K J D F I, .j35 B K J D G I,
  .j35 B K J F G I, .j44 B L J K D F, .j44 B L J K E F, .j44 B L J K E G, .j44 B M D F E G, .j44 B M D F E L, .j44 B M D F G I, .j44 B M D F G L
]
private def sp32 : List (OrigSpec) := [
  .j44 B M D G E L, .j44 B M D I E F, .j44 B M D I E G, .j44 B M D I E L, .j44 B M D I F G, .j44 B M D I F L, .j44 B M F I D L, .j44 B M J K D L,
  .j44 B M J K E L, .j44 B M J K G L, .j35 B M F E J K, .j35 B M F F J K, .j35 B M F G J K, .j35 B M J D F K, .j44 B O D E E J, .j44 B O D K E I,
  .j44 B Q D E L M, .j35 B Q J D I M, .j35 B Q J D M O, .j35 B Q J E G O, .j35 B Q J E I M, .j35 B Q J E L M, .j35 B Q J F M O, .j35 B R F D I K,
  .j35 B R F D K M, .j35 B R F E I K, .j35 B R J D G K, .j35 B R J D I M, .j35 B R J F I Q, .j35 B R J G I M, .j35 D J F E G I, .j35 D K F E G I
]
private def sp33 : List (OrigSpec) := [
  .j35 D K F E G J, .j35 D K J E F I, .j35 D K J E G I, .j35 D K J E G J, .j35 D K J F G I, .j44 D L F I E G, .j44 D L F K E G, .j44 D L F K E I,
  .j44 D L F K G I, .j44 D L G K E I, .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I,
  .j44 D L J K F J, .j44 D L J K G I, .j44 D L J K G J, .j44 D M F G E L, .j44 D M F I E G, .j44 D M F I E L, .j44 D M F I G L, .j44 D M F K E G,
  .j44 D M F K E I, .j44 D M F K E L, .j44 D M F K G I, .j44 D M F K G L, .j44 D M G I E L, .j44 D M G K E L, .j44 D M I K E L, .j44 D M I K F G
]
private def sp34 : List (OrigSpec) := [
  .j44 D M I K G L, .j44 D M J K E F, .j44 D M J K E G, .j44 D M J K E I, .j44 D M J K E L, .j44 D M J K F G, .j44 D M J K F I, .j44 D M J K F J,
  .j44 D M J K F L, .j44 D M J K G I, .j44 D M J K G L, .j44 D M J K I L, .j44 D M J K K L, .j35 D M F E G J, .j35 D M F E J K, .j35 D M J E F K,
  .j35 D M J E G I, .j35 D M J F G I, .j44 D O F I E L, .j44 D O F K E G, .j44 D O F K E I, .j44 D O F K E L, .j44 D O G I E L, .j44 D O G K E I,
  .j44 D O G L L M, .j44 D O I L F I, .j44 D O J K E F, .j44 D O J K E G, .j44 D O J K E I, .j44 D O J K E L, .j44 D O K M E L, .j44 D O K M F I
]
private def sp35 : List (OrigSpec) := [
  .j44 D O K M I L, .j44 D Q F I E O, .j44 D Q F I L M, .j44 D Q F I L O, .j44 D Q F K E I, .j44 D Q F K E L, .j44 D Q F K G I, .j44 D Q F K G M,
  .j44 D Q F K G O, .j44 D Q F K I L, .j44 D Q F K I O, .j44 D Q F K L M, .j44 D Q F K L O, .j44 D Q F K M O, .j44 D Q G I E M, .j44 D Q G I E O,
  .j44 D Q G K E L, .j44 D Q G K E O, .j44 D Q G K L O, .j44 D Q I K E O, .j44 D Q I M E O, .j44 D Q J K E G, .j44 D Q J K E I, .j44 D Q J K E L,
  .j44 D Q J K E M, .j44 D Q J K E O, .j44 D Q J K G I, .j44 D Q J K G L, .j44 D Q J K G M, .j44 D Q J K G O, .j44 D Q J K I L, .j44 D Q J K I O
]
private def sp36 : List (OrigSpec) := [
  .j44 D Q J K K L, .j44 D Q J K L M, .j44 D Q J K L O, .j44 D Q K M E O, .j44 D Q L M E O, .j35 D Q F E I M, .j35 D Q F E K M, .j35 D Q F E L O,
  .j35 D Q F G I M, .j35 D Q F G I O, .j35 D Q F G L M, .j35 D Q F I L M, .j35 D Q J E F M, .j35 D Q J E F O, .j35 D Q J E G O, .j35 D Q J E I M,
  .j35 D Q J E I O, .j35 D Q J E K M, .j35 D Q J E K O, .j35 D Q J E L O, .j35 D Q J E M O, .j35 D Q J F G M, .j35 D Q J F G O, .j35 D Q J F I M,
  .j35 D Q J F I O, .j35 D Q J F K O, .j35 D Q J F L M, .j35 D Q J F M O, .j35 D Q J G I M, .j35 D Q J G I O, .j35 D Q J G L M, .j35 D Q J G L O
]
private def sp37 : List (OrigSpec) := [
  .j35 D Q J G M O, .j35 D Q J I K O, .j35 D Q J I L M, .j35 D Q J I L O, .j35 D Q J I M O, .j35 D Q K E L O, .j44 D R F K I M, .j44 D R F K L M,
  .j44 D R F M I L, .j44 D R G I E O, .j44 D R G K L M, .j44 D R I M E O, .j44 D R J M I L, .j44 D R M O E L, .j44 D R M O F L, .j35 D R F E F Q,
  .j35 D R F E G J, .j35 D R F E G K, .j35 D R F E I J, .j35 D R F E I K, .j35 D R F E K M, .j35 D R F G I K, .j35 D R F G I Q, .j35 D R F G K M,
  .j35 D R F I K Q, .j35 D R F I M Q, .j35 D R J E F J, .j35 D R J E F K, .j35 D R J E F M, .j35 D R J E F O, .j35 D R J E G K, .j35 D R J E I J
]
private def sp38 : List (OrigSpec) := [
  .j35 D R J E I K, .j35 D R J E I M, .j35 D R J E J Q, .j35 D R J E K M, .j35 D R J E L M, .j35 D R J F G K, .j35 D R J F G Q, .j35 D R J F I K,
  .j35 D R J F I M, .j35 D R J F I Q, .j35 D R J F K M, .j35 D R J F K Q, .j35 D R J F L M, .j35 D R J F M Q, .j35 D R J G I M, .j35 D R J G K Q,
  .j35 D R J G L M, .j35 D R J G M Q, .j35 D R J I K Q, .j35 D R J I M Q, .j35 D R J K M Q, .j35 D R M E F J, .j35 D S F E I K, .j35 D S F G I M,
  .j35 D S F G L M, .j35 D S F I L M, .j35 D S J F I Q, .j35 D S J F I R, .j35 D S J F K M, .j35 D S J F L Q, .j35 D S J F M R, .j35 D S J I M R
]
private def sp39 : List (OrigSpec) := [
  .j35 D S J K M R, .j35 D S J K O R, .j35 D S J K Q R, .j35 D S R F I Q, .j35 D S R F K Q, .j35 E K J F G I, .j44 E L F K G I, .j44 E L J K F G,
  .j44 E L J K F I, .j44 E L J K G I, .j35 E L J F G I, .j44 E M F I G L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M I K F G,
  .j44 E M I K F L, .j44 E M I K G L, .j44 E M J K F L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M J F G I, .j44 E O F K G L,
  .j44 E O F K I L, .j44 E O F M G L, .j44 E O I L K L, .j44 E O I M G L, .j44 E O J K G I, .j44 E O J K G L, .j44 E O J K I L, .j44 E O K M G L
]
private def sp40 : List (OrigSpec) := [
  .j44 E O K M I L, .j35 E O F G I L, .j44 E Q F G L M, .j44 E Q F G L O, .j44 E Q F I G L, .j44 E Q F I G M, .j44 E Q F I G O, .j44 E Q F I L O,
  .j44 E Q F K G M, .j44 E Q F K G O, .j44 E Q F K I O, .j44 E Q F K L O, .j44 E Q F L G O, .j44 E Q F M G O, .j44 E Q G I L O, .j44 E Q G K F M,
  .j44 E Q G K F O, .j44 E Q G K I O, .j44 E Q G K L O, .j44 E Q G L F O, .j44 E Q G L L O, .j44 E Q G M F O, .j44 E Q I K F O, .j44 E Q I K G M,
  .j44 E Q I K G O, .j44 E Q I L G O, .j44 E Q I M F O, .j44 E Q I M G O, .j44 E Q J K G O, .j44 E Q J K I O, .j44 E Q J K L O, .j44 E Q J K M O
]
private def sp41 : List (OrigSpec) := [
  .j44 E Q J M G O, .j44 E Q K M G O, .j44 E Q L M G O, .j35 E Q F G L O, .j35 E Q G K L O, .j35 E Q J F G O, .j35 E Q J F L M, .j35 E Q J F L O,
  .j35 E Q J G L M, .j35 E Q J G L O, .j35 E Q J I L O, .j35 E Q J I M O, .j35 E Q K G L O, .j44 E R F I G O, .j44 E R F L I O, .j44 E R F M G O,
  .j44 E R F M L O, .j44 E R I M F O, .j44 E R I M G O, .j44 E R L M G O, .j44 E R M O F L, .j35 E R J F M Q, .j44 E T L M O S, .j44 F L J K G I,
  .j44 F M I K G L, .j44 F M J K G I, .j44 F M J K G L, .j44 F M J K I L, .j44 F M J K K L, .j35 F M J G I L, .j35 F M J G J L, .j35 F M K G I L
]
private def sp42 : List (OrigSpec) := [
  .j35 F M K G J L, .j44 F O J K G I, .j44 F O J K G L, .j44 F O J M G I, .j44 F O J M G L, .j44 F O K M G I, .j44 F O K M G L, .j44 F O K M I L,
  .j35 F O K G I L, .j44 F Q I K G M, .j44 F Q I K G O, .j44 F Q I K L O, .j44 F Q I K M O, .j44 F Q I M L O, .j44 F Q J K G I, .j44 F Q J K G O,
  .j44 F Q J K I L, .j44 F Q J K I O, .j44 F Q J K L O, .j44 F Q J M G O, .j44 F Q K M G L, .j44 F Q K M G O, .j44 F Q K M I O, .j35 F Q J G I M,
  .j35 F Q J G I O, .j35 F Q J G K M, .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J G M O, .j35 F Q J I L M, .j35 F Q J I L O, .j35 F Q J I M O
]
private def sp43 : List (OrigSpec) := [
  .j35 F Q J K M O, .j35 F Q K G I L, .j35 F Q K G I M, .j35 F Q K G I O, .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q K G M O, .j35 F Q K I L M,
  .j35 F Q K I L O, .j35 F Q K K L M, .j35 F Q M G I O, .j35 F Q M G L O, .j35 F Q M J K M, .j44 F R I K L M, .j44 F R I K L O, .j44 F R I M L O,
  .j44 F R J K I O, .j44 F R J K L Q, .j44 F R J M I O, .j44 F R K M I Q, .j44 F R M O G I, .j44 F R M O G L, .j44 F R M Q G O, .j35 F R J G I J,
  .j35 F R J G I K, .j35 F R J G I M, .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G K Q, .j35 F R J G L M, .j35 F R J G L O, .j35 F R J I K Q
]
private def sp44 : List (OrigSpec) := [
  .j35 F R J I L M, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I M Q, .j35 F R J K M O, .j35 F R J K M Q, .j35 F R J L M Q, .j35 F R M G I L,
  .j35 F R M I L Q, .j35 F R M J K Q, .j35 F R M K L O, .j35 F R Q J K Q, .j44 F S J R I O, .j44 F S J R K Q, .j44 F S J R L Q, .j44 F S J R M O,
  .j44 F S J R M Q, .j44 F S K Q I O, .j44 F S K R I O, .j44 F S K R L O, .j44 F S K R L Q, .j44 F S M Q I R, .j44 F S M R I O, .j35 F S J G I J,
  .j35 F S J G I M, .j35 F S J G I Q, .j35 F S J G I R, .j35 F S J I K Q, .j35 F S J I L M, .j35 F S J I M R, .j35 F S J I O R, .j35 F S J K O R
]
private def sp45 : List (OrigSpec) := [
  .j35 F S J K Q R, .j35 F S J L M R, .j35 F S J L O R, .j35 F S R G I L, .j35 F S R G I M, .j35 F S R G I O, .j35 F S R G I Q, .j35 F S R G L O,
  .j35 F S R J K M, .j35 F S R J K O, .j35 F S R J K Q, .j35 F S R J M Q, .j44 F T Q R R S, .j35 F T J G I J, .j35 F T J I K S, .j35 F T J I Q S,
  .j35 F T J K M S, .j35 F T J K Q R, .j35 F T J K Q S, .j35 F T J K R S, .j35 F T J L R S, .j35 F T J M R S, .j35 F T R G I J, .j35 F T R J K Q,
  .j35 F T R J Q S, .j35 F T S J K M, .j35 F T S J K S, .j44 G M I K K L, .j44 G M J K I L, .j44 G O J K I L, .j44 G Q I K L M, .j44 G Q I K L O
]
private def sp46 : List (OrigSpec) := [
  .j44 G Q I K M O, .j44 G Q I M L O, .j44 G Q J K I L, .j44 G Q J K I O, .j44 G Q J K L M, .j44 G Q J K L O, .j44 G Q J M I L, .j44 G Q J M I O,
  .j44 G Q K M I O, .j44 G R I K L M, .j44 G R I K L O, .j44 G R I M L O, .j44 G R I M M O, .j44 G R J K L O, .j44 G R J M I L, .j44 G R J M I Q,
  .j44 G S I K L R, .j44 G S I K O R, .j44 G S J R L O, .j44 G S J R M O, .j44 G S K R L O, .j44 G S K R L Q, .j44 G S K R M O, .j44 G S M Q L R,
  .j44 G S O Q L R, .j44 G T K Q O S, .j44 G T Q R O S, .j35 G T J K Q R, .j35 G T J L Q R, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O
]
private def sp47 : List (OrigSpec) := [
  .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L M, .j44 I R K M K Q, .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M M Q, .j44 I R M Q L O,
  .j44 I R O Q K Q, .j35 I R J L M Q, .j35 I R K L M Q, .j44 I S J K O R, .j44 I S J Q L O, .j44 I S J R L M, .j44 I S J R L O, .j44 I S J R M O,
  .j44 I S K M L O, .j44 I S K M O Q, .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q L O, .j44 I S K Q M O, .j44 I S K R L O, .j44 I S K R M O,
  .j44 I S M O L O, .j44 I S M Q L O, .j44 I S M Q L R, .j44 I S M Q O R, .j44 I S M R L O, .j44 I S O Q L R, .j44 I S Q R L O, .j44 I S Q R M O
]
private def sp48 : List (OrigSpec) := [
  .j35 I S J K Q R, .j35 I S J L O R, .j35 I S J L Q R, .j35 I S J M O R, .j35 I S J M Q R, .j44 I T J R K Q, .j44 I T J R K R, .j44 I T J R O S,
  .j44 I T J R Q S, .j44 I T K M Q R, .j44 I T K Q M O, .j44 I T K Q O S, .j44 I T K R M O, .j44 I T K S Q R, .j44 I T M Q O S, .j44 I T M S Q R,
  .j44 I T Q R M O, .j44 I T Q R O S, .j44 I T Q S M O, .j44 I T Q S O R, .j44 I T R S M O, .j35 I T J K Q R, .j35 I T J K R S, .j35 I T J L O S,
  .j35 I T J L Q R, .j35 I T J M O S, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J Q R S, .j44 J R M Q K Q, .j35 J R Q K M O, .j35 J R Q L M Q
]
private def sp49 : List (OrigSpec) := [
  .j35 J S K L O R, .j35 J S M K Q R, .j35 J S Q K M R, .j35 J S Q K Q R, .j35 J S R K M O, .j35 J S R K M Q, .j35 J S R K Q R, .j44 J T Q R K M,
  .j44 J T Q R R S, .j35 J T M K Q R, .j35 J T M K R S, .j35 J T R K M O, .j35 J T R K M Q, .j35 J T R K O S, .j35 J T R K Q S, .j35 J T R K R S,
  .j35 J T R M Q S, .j35 J T S K M O, .j35 J T S K M Q, .j35 J T S K O R, .j35 J T S K Q R, .j44 K R O Q L O, .j35 K S M L O Q, .j35 K S M L O R,
  .j35 K S M L Q R, .j44 K T Q S M O, .j35 K T M L Q R, .j35 K T M L R S, .j35 K T M Q R S, .j35 K T Q M O S, .j35 K T R L O S, .j35 K T R M O S
]
private def sp50 : List (OrigSpec) := [
  .j35 K T S L Q R, .j35 K T S M Q R, .j44 L S M Q O R, .j44 L T M S Q R, .j44 L T Q R O S, .j44 L T Q S O R, .j44 M T Q R O S, .j44 M T Q R R S,
  .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24)))))) (.node (.node (.node (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27))) (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30)))) (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37))))) (.node (.node (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40))) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43)))) (.node (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N G L O,N L O R,N J K Q],[k A A A,k A A B,k A A I,k A A J,k A A K,k D B B,k D L E,k D K E,k F E I,k F K O,k F K R,k G S L,k B K G,k B O A,k D I O,k A D K,k F T F,k A F T,k A F Q]), ([P I Q R,N D F G,P A B D,P G L O,N J K O,P J K M,P M S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A L,k I D J,k D G T,k G T S,k G O K,k E M T,k B Q T,k G F R,k D R G,k B L F]),
  ([P I L Q,P A B D,P J K M,P K M T,N I L O,P F I L,N J K Q],[k A A A,k A A K,k G G O,k B S B,k F K L,k E A T,k B M M,k E R I]), ([P A B D,P J K M,N L Q R,N J K Q,P K M T,N I L O,P F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I G J,k D F I,k D M S,k B M S,k D I R,k A L L,k A D I,k G F D,k E L O,k E E L,k E A T,k B R O,k G R A,k F T F,k E R G,k B K G,k B M G,k F E I,k F K I,k D B E]),
  ([P J K M,N I L O,N L Q R,N J K Q,P K M T,N J K O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k B A S,k D F G,k B M S,k D F K,k D I D,k A L L,k A D I,k E L O,k E E L,k F T A,k B K A,k F D Q,k B T D,k I G K,k B G B,k B G D,k F D R,k F E J,k D A E,k D B T,k G Q R]), ([P L M Q,N F K Q,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k G S K,k D L B,k D L E,k A A F,k F K Q,k G J F,k F K O,k D F O,k D I L,k B M T,k A L S,k G F D,k A D K,k G I T,k A G T,k A F T,k D B A,k A F B,k F E B,k F T B,k B K G]),
  ([N J K M,P G I M,P R S T,P Q R S],[k A A A,k A A G,k A A I,k A A K,k A A M,k D L J,k G F F,k E K K,k E O T,k E Q K,k E Q M,k A G T,k B K T,k A O Q,k G I R,k I G M,k A F B,k D D F,k D M Q,k F F E,k F T L,k B K M]), ([N E G I,N J K O,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k B T T,k D L L,k D L E,k A A F,k B K G,k A S M,k D A B,k E O T,k E Q K,k I F J,k A L M,k E Q L,k D O O,k F E I,k F D T,k A O T,k G S M,k D B E,k D A I,k I G O,k B A R,k E L O,k I G L,k D L R,k B R O,k G G E,k G S L,k I G E,k A S B,k D E B,k F I K,k B G E,k I G I,k D A O,k F K G,k G G L,k B M A,k E A T,k E R G]),
  ([P J K M,N J K O,P E G I,N J K Q,N L Q R,P K M T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k B A Q,k I G L,k B M S,k D I B,k G S L,k A D I,k F D R,k D K E,k E E L,k B K J,k G A K]), ([P Q R S,P J O Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k D G R,k D L E,k A A F,k E K K,k E O T,k E Q K,k I F J,k E Q L,k D O O,k B K T,k B B D,k I G M,k G S M,k A F Q,k I G Q,k G A J,k I G R,k A R D,k B S F,k F T S,k E Q M,k B R L,k D D S,k D J T,k F F T,k F T T,k B G E,k B K J,k D R R,k F F R,k B M I,k D B J,k F K J]),
  ([N J K Q,N J K M,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A S Q,k D G S,k D L J,k A A F,k D E O,k D K R,k D O F,k D Q E,k D Q J,k B M S,k D L T,k F K F,k G S L,k A D I,k B G G,k E E T,k A L F,k B K T,k A F Q,k G D J,k G D K,k G D M,k B K L,k B K Q,k B L B,k F E I,k F E J,k F K B,k F K E,k D B A,k D B Q,k D D K,k D E L,k F G G,k E L K,k E O R,k A R G,k G F M,k A R A,k B R K,k B M G,k D R R]), ([N I L O,P A B D,N D G L,N G I O,N G I L],[k A A A,k A A B,k A R A,k B R K,k D G R,k B M G,k D R R]),
  ([N G L O,P A B D,N D G L,N F G L],[k A A A,k A A B,k A A G,k B M G,k B Q K,k D G R,k A G E,k D R R,k A G D]), ([P B D G,P G L Q,N Q R S,P Q R T,N A J K,P A B D,P D G J],[k A A B,k A A I,k A A J,k A A M,k E R O,k D R T,k E R F,k D Q E,k G S I,k G S J,k E S Q,k D E G,k A L B,k F J O,k B K R,k B L A,k A F J,k G B R]),
  ([N E G I,P E L O,P D E I,P D F J,P A B D,N A J K,N Q R S,N F G L,P D G I,P Q R T],[k A A G,k A A J,k A A K,k A A L,k A A M,k D Q E,k D A B,k G B L,k F D T,k E J K,k B L F,k D D K,k D R G,k E R M,k G O Q,k F I T]), ([P E G I,P G L O,P L O Q,P Q R T,P D E G],[k A A A,k A A B,k A A K,k A A M,k D G R,k F D R,k E G M,k G Q M,k I D A])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P A B D,N F G L,P Q R T,P D F J,N A J K,N Q R S,P D E I,P D E G,N G I L,P D G J,N D G L,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I I B,k I I A,k A S L,k D G R,k D J F,k D K R,k D Q E,k A S K,k A T L,k A R T,k I I F,k I I D,k D A A,k B M A,k F D T,k I I E,k B L F,k B L A,k D R G,k E R M,k G O K,k G O Q,k I D E,k F J A,k D E G]), ([P D E G,N J K M,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I G T,k D G S,k A S L,k A A F,k D E O,k D O F,k D Q E,k F E I,k B B K,k E B S,k E F K,k E O D,k E Q A,k A S K,k D B A,k B B J,k B J M,k B Q T,k G F D,k G F F,k B R O,k F G G,k G F G,k E B E,k A K F,k G I E,k B K M,k I I G,k B G A,k B G E,k B G G,k B G L,k E F M,k F F T,k B S O,k D D Q,k I I F,k D A A,k D A I,k F A D,k I A M,k F J M,k E L K]),
  ([P D F I,N E F I,N Q R S,N J K M,P Q R T],[k A A G,k A A I,k A A J,k A A K,k I I I,k A A F,k D K R,k F G B,k B K J,k B K L,k B T F,k F T I,k G B B,k D J R,k E I S,k I A M]), ([P B D F,P E G O,P G O Q,P Q R T,P D F J,P A B D,N A J K],[k A A I,k A A M,k D R G,k E R M,k A D E,k G O Q,k G B F,k A F B,k A F D]),
  ([N J K M,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I G T,k I I I,k D F F,k A A F,k D K R,k E B S,k E K I,k E O D,k B G B,k B K J,k B K L,k B Q T,k G F D,k F T T,k I I K,k D I L,k D E S,k G F I,k F E L,k F T D,k B L J,k B L I,k B K A,k I I J,k E F R,k F D Q,k I D A,k G G G]), ([N I J T,P M O S,N Q R S,P D F I,P Q R T,N F I M,P E G L,P D E F,P F G O,P I L Q],[k A A J,k A A K,k A A M,k I D E,k D K R,k I D A,k D K J,k G G G,k F D Q,k B T F,k G A T,k I A M,k E I S]),
  ([P F G L,P E G O,P Q R T,N Q R S,P E G L,N B D F,N F J Q,P I L M,N F K Q,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I I L,k D F R,k D F E,k A A F,k D K R,k D Q E,k B J B,k B M S,k F E I,k F E L,k G B F,k G I I,k E A B,k A D I,k A D F,k B K K,k B L I,k E E T,k B M G,k G E A,k B K A,k F G M,k G I A,k E Q G,k D K M,k D O D,k D O T,k A T J,k F M L,k G I K,k D J R,k B L J,k F M D,k I I M,k E F R,k B T F,k G B A,k I A M,k E I S]), ([N D E G,P D F J,N Q R S,P A B D,P Q R T,N A J K],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I I L,k A A F,k A D F,k B K I,k B K J,k B K L,k D K R,k D Q E,k B M S,k F E O,k E K E,k I I K,k A D J,k A M M,k B M F,k F E K,k B L O,k A I R,k A L B,k A G T,k E J F,k A R K,k B K R,k G F D,k A M T,k D J O,k A F Q,k E I E,k D I L,k D S I,k G D J,k G E J,k I E F,k B M G,k D S G,k I I O,k B J K,k D E S,k E S I,k F M L,k D I D,k D O T,k E Q G]),
  ([N F G L,N B D F,N Q R S,P Q R T,P D F J,N A J K,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k B L F,k I I L,k D G R,k A A F,k F D T,k E I I,k D E S,k D I D,k I D A,k E Q G,k G Q L,k D O T]), ([N B D F,P D F J,N Q R S,P Q R T,N A J K,P A B D],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I I L,k I I Q,k I I R,k A A F,k D Q E,k F E O,k F E I,k A M M,k D B A,k B L O,k A G T,k E J F,k G F D,k G I T,k G J A,k D O T,k B J F,k E Q G,k D I D,k G S Q,k E S G,k D A E]),
  ([P D F J,N A J K,N Q R S,P A B D,P Q R T],[k A A B,k A A G,k A A J,k A A L,k A A M,k I I L,k I I Q,k I I S,k E S L,k A A F,k D Q E,k D R A,k D R G,k E R M,k B M T,k G F D,k G O Q,k F J I,k D O T,k E Q G,k D I D,k G S Q,k F D M,k D A E]), ([N A J K,P A B D,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I I L,k I I T,k B J S,k B R T,k D F E,k D G R,k D K R,k D O F,k D Q E,k B M S,k A G S,k B Q T,k A L L,k A D J,k A D A,k E O D,k F E K,k A D B,k G S L,k A L B,k E R I,k B K R,k B M M,k A F Q,k F K L,k G D J,k D O B,k B K L,k E O M,k I F G,k F D L,k E L O,k D A E,k B R O,k G Q S,k F E E,k E R G,k B M B]),
  ([P A B D,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I I L,k I J A,k D F E,k D K R,k D O F,k D Q E,k D Q J,k B M S,k E B S,k A L L,k E B M,k A D J,k G S L,k D I B,k F E K,k A L B,k B K R,k A F Q,k G D J,k G D K,k B K L,k B K Q,k F D R,k F K B,k D A E,k D D K,k F E Q,k G F D,k E L K,k I B F,k B M D,k E A T,k E L O,k E R G,k B R O]), ([P G I K,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I I L,k I J B,k A A F,k D E O,k D Q E,k A J B,k B J B,k E K Q,k A A O,k B G B,k B G E,k B G F,k B G G,k A J A,k A S O,k F D R,k F E I,k F K F,k B G R,k D L T,k D B A,k E F K,k E O D,k E E A,k E A B,k B I L,k B J M,k G F D,k F O A,k D T J,k E B E,k D A E,k B I F,k G S Q,k E Q G,k D E L,k D O D,k D O T,k G I D,k F D A,k F M L,k D A I,k D D Q,k B G L,k I A M,k F A D,k E L K,k F J L]),
  ([P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A S L,k D G R,k A A F,k B M S,k B E D,k A S K,k A D J,k B E E,k F E K,k A L B,k B K R,k A F Q,k E I E,k A L I,k A L D,k D D M,k I G S,k I I L,k I J B,k I J D,k B G B,k D A A,k D I D,k F E I,k E G M,k E Q G,k D B A,k I D A,k D O T,k G Q L]), ([P B D G,P G L O,N K R S,P R S T,P D F J,P J K M,P K M O,N A B D,P I K Q,P B G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k E I T,k A E A,k B A M,k D G R,k A A F,k B G A,k B G E,k B G G,k E F D,k D E Q,k D Q K,k B T L,k E D O,k E F M,k F E G,k G Q I,k E F E,k F F L,k B S M,k B I L,k A L J,k B J J,k D D Q,k A B Q,k E Q E,k I D T,k D E F,k D T K,k E A F,k G R T,k G K J,k F D G,k F J Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P L M Q,N G I K,P R S T,P J K M,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k A S L,k D G R,k A A F,k A A O,k B G A,k B G B,k B G D,k B Q A,k D A B,k D I B,k D I G,k D Q K,k A S K,k E F M,k F E I,k F E J,k E G M,k F D L,k I E D,k E M O,k B G T,k D B A,k D B Q,k B T L,k G Q L,k E E E,k A T F,k G I G,k G I K,k I D B,k B J D,k B S O,k I J F,k B G L,k A G I,k F F O,k A G O,k E D O,k E I M,k E Q R,k B T A]), ([P I K Q,P D G L,N A B D,P J K M,P K M O,P E G I,P R S T,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k A S L,k D G R,k A A F,k A A O,k B G A,k B G B,k B F K,k G T E,k D Q F,k A S K,k E F M,k F E I,k E M Q,k I D L,k E G O,k B G T,k D B A,k B T L,k F F O,k E E E,k E D O,k E Q S,k B J F,k A R A,k G I I,k G I L,k A G I,k B J D,k A G O,k E Q R,k E I M,k B T A]),
  ([P D G L,N G I K,P J K M,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k I J E,k I J G,k D G R,k A A F,k A A O,k B G A,k B G B,k B G G,k A Q O,k D A B,k D I B,k D I E,k D I G,k D E Q,k D Q F,k D Q K,k D Q A,k E F M,k F E I,k F D L,k E Q J,k I E D,k E F E,k E M O,k I J I,k B G T,k D B A,k D J E,k B I L,k B T L,k G Q M,k E E E,k B J F,k B S O,k E Q S,k F E L,k G F E,k B G I,k F A B,k E R A,k F F B,k G I M,k D J B,k I D T,k D T K,k D T Q,k F D I,k G K S,k F J T]), ([P J R S,P B D L,P D L M,P M Q R,P D E O,P F I Q,P B D I,P I M R,P A F J,P R S T,P A B J],[k A A J,k B A F,k E B F,k I J E,k D T K,k D E Q,k F D I,k F D J,k F J T,k F B B,k G K S]),
  ([N G L O,N I J R,P J K M,P K M O,P D L M,P M Q R,P B D I,P I M R,P A F J,P R S T,N A B D,N D G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k E A Q,k I J E,k A I T,k B R S,k F I E,k D G R,k B G A,k B G G,k B F K,k G F D,k D E Q,k A I S,k B R Q,k E F M,k E F F,k D I L,k B G S,k B S O,k B I L,k A G G,k G F E,k A D S,k F A B,k F I Q,k I J K,k G T K,k I D T,k B E O]), ([N G I K,N A B D,P J K M,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k I J E,k I J G,k I J J,k D G R,k B G B,k B G G,k B J B,k A Q O,k B Q A,k D A B,k D I B,k D I E,k D E Q,k D Q F,k D Q A,k B G L,k E G K,k E G M,k F D L,k E Q J,k F K T,k A E A,k A B K,k D J E,k B A F,k I J L,k G Q M,k A T E,k I J F,k I D B]),
  ([P F J R,N D G I,P D E L,P I O S,P A E F,P R S T,P J K M,P K M O],[k A A B,k A A G,k A A J,k I J E,k A A F,k D Q K,k E M O,k B J M,k B T L,k E B F,k A K A,k I D T,k E A J,k B A B,k D D Q,k G M T,k F F J]), ([N D G I,P I L O,P I O S,P D E L,P A E F,P R S T,P J K M,P K M O,N G I O,P D E O],[k A A G,k A A J,k I J E,k I J O,k F I B,k B F T,k D E Q,k F J M,k G K I,k I A L,k I B Q,k D E F]),
  ([P K M O,P B D I,P J K M,P R S T,N A B D],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B A Q,k I J E,k I J M,k A A F,k B G B,k B G E,k B G G,k B E D,k D O G,k D Q F,k D Q K,k A L R,k F D T,k F D R,k F E I,k B B G,k B D Q,k E B M,k E F E,k E M O,k A L Q,k B G I,k D B A,k B B J,k E Q J,k E S I,k B I L,k B Q T,k G F D,k F A B,k F A F,k E D G,k B J E,k D A E,k G I E,k A B M,k D A M,k I J Q,k A E B,k F A D,k B G L,k A G I,k F F B,k G I I,k G I M,k D B D,k D A I,k I A E,k I A J,k I D T,k F D K,k D T K]), ([P D G I,P L O S,P R S T,P J K M,P L O R,N E G I,P G I M,N D J R],[k A A B,k A A K,k A A L,k F R L,k F E Q,k D A E,k G S T,k I A J,k E Q J]),
  ([P G I L,P A E G,P B D K,P D E G,N E I L,P D E O,P J R S,P R S T,P J K M,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I J E,k D B L,k D F E,k D L G,k G F D,k A E E,k B F T,k D E Q,k D Q F,k I E E,k A L L,k A G T,k A M R,k E M S,k E D R,k B D D,k F K F,k E L D,k A I A,k F K S,k A O A,k B B I,k E F B,k E L Q,k G L F,k B J I,k A I F,k A O G,k E O F,k D A R,k E R D,k A I M,k A O I,k B D M,k F G K,k D T D,k D D B,k F D E,k G R L,k D M I,k E O I]), ([N G L O,N I K R,P B D K,P R S T,P J K M,P M Q R,P D E F,N E G I,P D E G,N E I L,P D E O,P J R S,P L O R,P G I M],[k A A B,k A A G,k A A J,k A A K,k A A L,k I J E,k D A D,k A K E,k B F E,k A E E,k B F T,k D E Q,k F D T,k B J F,k D B D,k E D R,k I J T,k I J S,k D A E,k B I T,k F J M,k G S Q,k I A L,k A B J,k E M S,k G K I,k B Q T,k D T Q]),
  ([N I L O,P J R S,P D E G,N E I L,P D E O,P B D K,P R S T,P J K M,P M Q R,N E G I],[k B J I,k D A E,k A B R,k I J T]), ([P J R S,P G I M,P J K M,P M Q R,N A B D,P R S T,P E I K],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I J M,k E L F,k B G A,k B G B,k B G D,k B G E,k B G G,k A J B,k B G Q,k D E Q,k D O G,k D Q F,k I E E,k I G F,k F D R,k F E J,k A J A,k E D R,k F J T,k B G R,k A J E,k F Q O,k I K B,k F L O,k F L S,k F M S,k G S Q,k D D J,k D E D,k B G M,k B D R,k E F G,k E M S,k I K A,k E Q J,k B I L,k B J M,k F M M,k D T K,k E B F,k B G L,k F D I,k G K G,k F A D,k I A J,k D A M,k F J M,k D E F,k G K I,k I B Q]),
  ([N L O S,N I M Q,P J K M,P D E F,N Q R T,N E G I,P B D F,P J Q R,P D E L,N K M O,N J R S,P B D K,P M Q R,N E I L],[k A A B,k A A G,k A A J,k A A L,k A K E,k D B S,k D O G,k D Q F,k D A B,k D B D,k G S Q,k E D S,k E F G,k E M S,k I E A,k F I L,k F A E,k B O Q,k B Q T,k B A J,k D E F,k E D G,k B A I,k G I E,k G I I,k D A Q,k D A M,k B I G,k I B L,k I B Q,k I E J,k G K I,k D T A]), ([P I L O,N J R S,P J K M,N I M Q,P L O S,P L O Q],[k A A L,k I A F,k G S Q,k I E A])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N G J M,P I Q R,P G I L,P M Q S,P J K Q,P A B F,P R S T,P B D K,P D K M,P G I Q,N E I L],[k A A A,k A A B,k A A G,k A A L,k E D T,k G R M,k D L G,k G F D,k B A T,k A M R,k E O I,k D M I,k F D E,k D T D,k G O G,k G O I,k B D L,k G R B,k D D A]), ([P G J M,P A D F,P F M R,P E G J,P D E G],[k A A A,k A A L,k E G Q,k F G K,k A S M,k D T S,k D L S]),
  ([N K M O,P M Q R,P J K M,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I J M,k D F E,k D L G,k A A F,k B G A,k B G B,k B G D,k B G E,k B G G,k A J B,k A T D,k D B M,k B F T,k D E Q,k D Q F,k E K Q,k F D T,k A L L,k F D R,k F E J,k A J A,k A T B,k F K F,k A S O,k B G I,k D B Q,k B G R,k D A I,k B B K,k E L Q,k D L T,k E L F,k I K D,k D A R,k I K E,k I K F,k B J I,k D A E,k A B R,k F E Q,k G F D,k G F K,k F J M,k A G T,k E F B,k E M S,k E O F,k G L F,k E R K,k E R B,k D M F,k F K S,k B D M,k I K I,k D D B,k I K G,k G R L,k A T Q,k E O I,k G R B,k D M I,k G O I,k F D E,k D T D]), ([P K M O,N A B D,P J K M,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B A Q,k I J E,k I J M,k I J R,k B G B,k B E D,k D Q F,k D Q K,k F D T,k B G M,k F D R,k B B G,k E F E,k E M O,k B G I,k B B J,k B Q T,k G F D,k F A F,k E D G,k D A E,k A G M,k G I L]),
  ([P E L O,P A D F,P R S T,P F Q R,P F J K,P K O S,P D E L],[k A A J,k A A K,k I J E,k F I K,k D Q F,k G O F,k F L D,k D T T,k A I O]), ([N A B D,P J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I J M,k I K K,k D F E,k A A F,k A A O,k B G B,k B G D,k B G E,k B G G,k B J B,k B F T,k D E Q,k E K Q,k F D T,k A T D,k D B M,k D M B,k I K J,k A L L,k F D R,k F E J,k F K F,k A S O,k B G I,k A T B,k D M E,k D O D,k D O T,k I G B,k B I E,k D B Q,k B B K,k E L Q,k D L T,k D A I,k D M K,k E K S,k D A R,k G I D,k B J E,k D A E,k A O F,k E D G,k A O E,k A B L,k B Q T,k E F A,k E O F,k I K L,k E R B,k D E F,k G T O,k I A B,k G O E,k F D F,k D T D]),
  ([P I L O,P F J K,P J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k D B L,k D F E,k D G R,k A G T,k B M S,k B F T,k D Q F,k D Q K,k A L L,k A I A,k A D J,k E L D,k G S L,k G S Q,k E M O,k A D R,k F E K,k B B K,k E B A,k E L Q,k G L I,k E M S,k A T D,k D B M,k D M B,k A L B,k E O F,k B R O,k D R L,k D O D,k A T B,k I G B,k B K R,k E R G,k F L B,k B M A,k G A O,k F L E,k B K M,k D A I,k E R J,k F L A,k F D L,k B I M,k G A I,k D K I,k G T O,k I A B,k G O E,k F O S,k D R M]), ([P M R S,P I L R,P A B D,P D I L,P F M R,P R S T,P F J M],[k A A B,k A A K,k E B J,k E O I,k B M S,k F O J,k E T I]),
  ([N G I L,P F J K,P J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A M R,k I J E,k I K M,k I K O,k B R T,k D G R,k D L G,k A A F,k A G T,k B M S,k A S M,k B F T,k D K S,k D O M,k D Q K,k B J O,k B Q B,k D A E,k D I L,k A I A,k E M O,k A D R,k F D L,k D I B,k B K L,k E B K,k F A A,k A S O,k A F Q,k D L T,k G D J,k D S I,k B B I,k E B A,k G L F,k A I D,k F L R,k E O F,k E R I,k A L G,k B D M,k B M M,k B L B,k D I T,k F L I,k I K Q,k D O T,k D L S,k D M I,k E M S,k D S E,k D M F,k G D Q,k A F R,k F O T,k G D O,k D R M,k G O I]), ([P J K Q,N J M Q,P I O Q,N D G I,P D E G,P A B D,P F J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k B R G,k B M S,k E B A,k E F B,k G L F,k A L M,k A D Q,k E L Q,k D R J,k B R O,k D A R,k E R G,k F G K,k B M B,k G R D]),
  ([P A F J,P F M R,P R S T,P F J K,P J K M],[k A A L,k E A R,k E T J,k D M I,k E B J]), ([P F M R,P B D G,P J K M,N F R S,P R S T,P F J K],[k A A A,k A A B,k A A G,k A A L,k I K M,k I K T,k D F E,k E R G,k A L L,k B R O,k E L L,k D M I,k A Q G,k A Q I]),
  ([N J K Q,N F R S,P F J K,P R S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I J E,k I K M,k I K R,k D F I,k D L F,k B M S,k D E Q,k D O G,k F E Q,k G M S,k A L L,k A D J,k F K F,k F E K,k B L D,k A L B,k B K R,k A F Q,k G D K,k B K Q,k F E J,k A K S,k A L A,k G O A,k B M B,k I L A,k G L D,k D D B,k I F I,k E A T,k E L O,k E R G,k B R O]), ([N F R S,P F J K,P J K M,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A M R,k G O E,k I J E,k I K M,k I K O,k I K R,k I L B,k A A F,k B M S,k D I F,k B F T,k D O G,k D Q K,k A L T,k F E Q,k E F B,k G L F,k G L I,k G O G,k A D I,k E K Q,k E M O,k A D Q,k I L A,k E E M,k D M L,k D M B,k D R L,k F T F,k B K G,k F E I,k I K S,k D B A,k E O G,k D M F,k E M S,k D O T,k I G B,k F L G,k D O A,k B M G,k G O D]),
  ([N B D G,N B F M,P F J K,P R S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k A M R,k F B I,k I K M,k I K O,k I K R,k I L D,k A M D,k D L D,k A A F,k B M S,k B F T,k D O G,k D Q F,k D Q K,k F E Q,k G O J,k A L O,k A D I,k A D Q,k A E D,k E M O,k B L T,k B M B,k E L T,k F B G,k D R L,k D R M,k F B J,k D M B,k E K Q,k B M E,k F T F,k G Q S,k A S O,k B K G,k B B K,k D L T,k F E I,k I K S,k E O F,k D B A,k B D A,k E O I,k D M I,k F Q D,k D A T,k G R E,k F O Q,k E M S,k D O T,k I G B,k F L G,k D O A,k B M G,k G R T]), ([P F M R,P F J K,P J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A M R,k I J E,k I K M,k I K O,k I K T,k I L D,k A M D,k B R T,k D F E,k D L D,k D L F,k A G T,k B J B,k B M S,k D O G,k D Q F,k A L O,k E R I,k A L L,k A I A,k A B A,k A D J,k E L T,k B M M,k A D R,k A B F,k D R J,k D T D,k F G L,k A E J,k I L E,k E R G,k A I Q,k B R O,k E L L,k E L O,k E L Q,k D M I,k I F I,k G D K,k I K Q,k B K Q,k D D B,k F E F])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P F J K,P J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I K M,k I K O,k I K R,k I L D,k I L F,k D F E,k D L D,k D L F,k A G T,k B M S,k D O G,k I G F,k F E Q,k G O J,k G L D,k G L F,k A L L,k A D J,k D M T,k A Q E,k F E K,k G L G,k G J G,k A L B,k B M B,k B K R,k A F Q,k G D K,k B K Q,k F E D,k D D B,k I F I,k E A T,k E L O,k E R G,k B R O]), ([N A J K,N M R S,P R S T,N G K M,P I L O,N I K R,N G K Q,P A B D,P B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I J E,k E R O,k A S L,k B J R,k D G R,k E S L,k A A F,k A D F,k D Q F,k A S K,k A R L,k D R R,k B M T,k F E I,k F J R,k B R I,k A K I,k B O B,k A L R,k B K R,k I A B,k A F J,k E M E,k G B R,k F O G,k B L A,k D E A,k F F K]),
  ([P B D G,P J K M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k I J E,k I K M,k I L G,k A S L,k D F E,k D G R,k B F T,k D O M,k D Q F,k D Q K,k A A T,k B Q T,k G F D,k A S K,k A L L,k D R R,k A A S,k A G F,k A G D,k B R I,k B R K,k D R S,k A G E,k A L R,k E K M,k G S Q,k D J O,k A B J,k A D M,k B D R,k D T O,k D R E,k E Q J,k G I F,k G K E,k G K J,k I L I,k E B M,k E B O,k A T B,k D O D,k B R L,k G I D]), ([P A J K,N M Q R,P I L O,P J K R,P R S T,P J K M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k E B T,k I J E,k I K M,k I K O,k I L J,k B A L,k A A F,k B M S,k D M E,k B B J,k D O E,k D Q A,k D Q K,k B Q T,k B T L,k G F D,k A T I,k A D I,k D S I,k E B M,k B M A,k E E I,k E E O,k A T D,k D F J,k D I B,k D M B,k F M J,k A L B,k A T B,k F T A,k I G B,k B K R,k D A I,k B K A,k F L Q,k F D R,k E F T,k F D Q,k B K J,k G I K,k B T F,k G A M,k F M D,k D K I,k B L J,k I A B,k D R E,k G K E]),
  ([N K M O,N A J K,P I L O,P A B D,P R S T,P D F J,N M R S,P E F J,P J Q R,N G I M,N M Q R],[k A A B,k A A G,k A A I,k A A K,k A A L,k B J T,k I J E,k D J E,k D J D,k A A F,k B M S,k A T D,k B S D,k D F J,k D I B,k D M B,k D M E,k D Q A,k A T I,k A D I,k D S I,k A T B,k E R Q,k I G B,k E E I,k B Q D,k D A I,k B M Q,k F T A,k F A A,k F D R,k B K A,k F L Q,k B K J,k E F T,k F D Q,k G A M,k G I K,k B T F,k D K I,k F M D,k B L J,k D R E,k D R G,k E R M,k G K E,k F O B,k I A B,k G O S]), ([N I M O,N E I M,N L O S,N Q R T,N M Q R,P G I K,N G I M],[k A A I,k A A K,k D D E,k D A I,k I G B,k F D R,k D K I,k B K J,k G A I]),
  ([P B D F,N I K R,N G I O,N M Q R,N G I M,P I L O,P R S T,P K M O,N B J K,P A B D,N A J K,P D F J,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k I J E,k A A R,k E R M,k D R D,k D R E,k D R G,k A S L,k D F E,k E S L,k A A F,k A D D,k B F R,k D Q A,k D Q F,k D Q K,k A S K,k D Q R,k B M T,k A B B,k F A G,k G I L,k G I O,k B Q M,k F I R,k F J I,k A J R,k E S F,k A Q A,k B K M,k G O S,k F F E,k D B O,k D I K,k I A B,k E S B,k I L M,k G I M,k I A D,k D J R,k D O S,k F T I,k B F S,k B I M,k G O M,k F D M,k D A M,k D A Q,k I B Q,k G K I]), ([P G I K,P I M O,P R S T,P G M Q,N I J R,N B D F,P L M Q,P I L O,P E F J,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k A L R,k A A F,k B J B,k B M S,k F D T,k B F T,k D Q F,k D Q K,k A L Q,k A T I,k A D I,k B G I,k B L F,k B L G,k G S L,k A B A,k E E M,k D T F,k F T A,k B K A,k E F T,k F D Q,k G I G,k G I J,k G I K,k D B A,k D J R,k B L J,k F A I,k G T M,k I A M,k B O I,k D S K,k G B A,k F R F]),
  ([N G I K,N B D F,P I L M,P A B D,P D F K,P R S T,P J K R,N M R S,N I K R,P L M Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k D I K,k G T G,k A A F,k B M S,k A T F,k B F T,k D Q K,k E B T,k E J G,k E K J,k I E M,k D K O,k A Q Q,k G Q L,k G Q O,k A Q A,k D S L,k D J K,k D B A,k D E S,k G J D,k E S O,k E S R,k F T D,k B L J,k B J G,k B J L,k B K A,k F R F,k G G F,k G B A,k F D Q]), ([N I K R,N M Q R,P E F J,P R S T,P I L M,P A B D,P J K R,N M R S,N F K L,N G I O,P I L O,N G I M,N B J K,N A J K,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k I J E,k A S S,k D J D,k B M S,k B B J,k D K O,k D Q A,k A D I,k D S I,k I L L,k G S K,k I L O,k E E M,k B L O,k I L R,k A L R,k F T A,k I L Q,k A L Q,k B K A,k E F T,k F D Q,k G I K,k B T F,k B L J,k F M D]),
  ([P G I K,P L M Q,P J K M,P K M O,P J Q R,P R S T,P I K R],[k A A B,k A A G,k A A I,k I K K,k I L G,k E I J,k E J S,k G K E,k A A F,k B J M,k B Q T,k B T L,k B K A,k E B F,k D R E,k E F T,k I D T,k B L F,k D J R,k G I G]), ([N G L M,P F L O,P R S T,P I K R,P D E F,P D F I,P D F K,P J K M,P K M O,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k I J E,k I K M,k A S L,k D F E,k A A F,k B M S,k D K O,k A S K,k A R R,k D B A,k D J R,k F E I,k E Q E,k I D T,k B K K,k D K I,k D S K,k F R D,k F R I,k B T A,k G B E,k E F R,k F Q I,k I D B,k G L S]),
  ([P M O S,P D F G,P F G K,P R S T,P G M O,N K R S,P J K M,P K M O],[k A A B,k A A K,k G S B,k I D T,k B J B,k F R A,k E A D]), ([P D E F,N B D F,P J K M,P K M O,P I K R,P R S T,N M Q R,P I L O,P J Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I J E,k I K K,k I L G,k A S L,k D G R,k A A F,k B M S,k F E G,k D K O,k D K S,k D Q A,k A M O,k B T L,k G F D,k A S K,k E F M,k A T I,k D S I,k B T O,k I L T,k A M M,k E F T,k A Q K,k F M G,k B L O,k G I K,k B S M,k B L R,k B L J,k I M A,k G I G,k G Q L,k B L F,k E I F,k E I I,k E I K,k F M A,k F M B,k I D B,k B S R,k B S T,k I M B,k D D Q,k D O S,k G A R,k G S F,k G S G,k I B A,k F R B,k D S L]),
  ([N M O S,P E F L,N D J Q,P L M Q],[k A A G,k A A I,k A A F,k B Q I,k D G B,k F B O,k G E B,k A F S]), ([N D E F,P K M O,P R S T,P J K M,P J Q R,N M Q R,P I K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I K K,k I L G,k I L J,k A S L,k D G R,k A A F,k B K A,k B K D,k B K E,k B M S,k D G M,k D Q A,k D Q F,k D Q K,k G F D,k A S K,k E J R,k A D J,k D S I,k E K F,k A Q K,k I D B,k I M E,k F T D,k B M E,k E Q E,k I D T,k D E S,k D S K,k F M L,k F Q R,k F R M,k B M G,k G E D,k G E E,k G B M,k D G J,k B K J,k G R T,k F Q L])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N M Q R,P I L O,P R S T,P J K M,N M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k I K O,k I L J,k A S L,k D F E,k A A F,k B J B,k B M S,k D M E,k D M I,k D K O,k D O E,k D O G,k D Q A,k D Q K,k A M O,k B Q T,k B T L,k G F D,k A S K,k A T I,k A B A,k B B A,k A M M,k B M A,k D T E,k B B J,k I L K,k D S I,k E S L,k F M J,k F M K,k B M T,k I L L,k I L S,k I L T,k I M F,k E F T,k F E G,k I M D,k G I K,k D Q R,k D R E,k E R M,k A J R,k B Q M,k F J I,k B K M,k G K M,k D I J,k G Q L,k G Q O,k G L K,k D B A,k D S K,k E S O,k F Q O,k B J G,k G D D]), ([P L M Q,N F I L,P M Q R,P J K M,P M O S,P D E F,P R S T,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k E Q O,k I K M,k I L G,k A T K,k A S L,k B A L,k B J Q,k B R T,k D F E,k A A F,k B M S,k F E G,k D O L,k B Q T,k A S K,k I D M,k D F O,k B T O,k D S I,k G T F,k G L B,k D S A,k E B L,k E F O,k D R E,k B M K,k I D T,k B L J,k F M Q,k E I Q,k A T B,k B T F]),
  ([N K M O,N F I M,P D E F],[k A A K,k A A L,k A T D,k D F J,k A T B,k F D Q,k B T F]), ([N E F I,P L M R,P R S T,P I L O,P L O S,P A B D,N A J K,P D F J,N D J R,P D E I,N F I L,P E G O,P I Q R,P K Q S,N F J S],[k A A B,k A A G,k A A J,k A A L,k I J E,k E S L,k A A F,k B T B,k D K S,k B M T,k G M I,k G B B,k G D E,k F R F,k F Q O,k B L J,k I A B,k D R G,k E R M,k G O S,k F O D]),
  ([N G L M,P M O S,P I L O,P J K M,P R S T,N M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k I K O,k B F L,k D K D,k I M G,k B A L,k D F E,k A A F,k B M S,k D M I,k B F R,k D G O,k D K S,k D O G,k D Q F,k A M O,k B Q T,k B T L,k B E K,k B E R,k B B S,k A R R,k D B A,k D E S,k A D I,k A T L,k G S Q,k A M M,k A T O,k B B T,k F E I,k E E J,k E B O,k A T R,k D S I,k B K L,k F T D,k B K A,k E F T,k F E G,k F L K,k G I L,k B T O,k A J R,k I M I,k B K M,k D K A,k D K B,k G D R,k B E A,k E Q I,k I E A,k I E R,k B D T,k B F S,k D S K,k E G E,k D K I,k F Q T,k I M K,k B L A,k A E Q,k E F R,k F D Q,k A K D,k D Q R,k G J K,k B L O,k I D B,k F R I,k G L S,k G B F,k F Q I]), ([P D E F,P E F I,P M O S,P J K M,P G L M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A E S,k I J E,k I K M,k I L G,k A S L,k D F E,k D G R,k B M S,k F D Q,k A E Q,k D Q F,k G F D,k A S K,k E F R,k E F M,k D F J,k G F E,k D Q R,k A Q K,k I D T,k B S O,k B L F,k B S M,k D S K,k F D T,k F R A,k G Q M,k A T F,k F R R,k I D B,k F F M,k G S B,k B S R]),
  ([P I K R,N D J R,P J K M,P K M Q,P E F O,N L M Q,N F M Q,P G L M,P E F L,N I J T,P R S T,P D E I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k G J J,k I D B,k I J E,k I L J,k F Q O,k A S L,k G F D,k D G O,k F T O,k F T Q,k A S K,k A Q D,k D G E,k B K J,k G B S,k A Q K,k E Q I,k B M E,k D G K,k F R M,k G S A,k G B O,k F Q L]), ([N D E F,P M O S,P J K M,P R S T,P I L O,N M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k I J E,k I K M,k B F M,k I M G,k I M L,k D G R,k A A F,k B K A,k B K D,k B K E,k B K F,k B J B,k B M S,k A S M,k D M I,k B F T,k D G O,k D Q F,k A T I,k E J M,k E J O,k E J R,k A B A,k A D I,k A D J,k G S O,k G S Q,k D L T,k G T F,k A B E,k E E J,k F E K,k E E R,k E B O,k F T A,k F T D,k A L B,k G A B,k D I B,k B K R,k D J E,k I D T,k B A F,k D S K,k E A O,k F Q R,k G F A,k G E D,k G E G,k D G I,k B K M,k F Q Q,k I M O,k G D G,k A T E,k G R F,k G R G,k F R S,k G D B,k D G F,k B O L,k A F O,k D S S,k E R Q,k B I I,k F B A]),
  ([N F G L,P K R S,P D G I,N F K M,N M R S,P R S T,P A B D,N A J K,P D F J,N I K Q,N E F L,N E F G],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k A J O,k B S O,k B J R,k E S L,k A A F,k D Q F,k B K J,k A O K,k B M T,k G Q M,k A K B,k E S E,k F D T,k B K R,k A B I,k B L F,k D R G,k E R M,k G O S,k A F B,k A Q A,k F O D,k G B I,k D E A,k B I Q,k F F F]), ([P F G L,N O S T,P G L M,N E F I,P R S T,P I L O,P J K M,N M R S,N D J R,N F J R,N F J Q],[k A A B,k A A J,k A A K,k A A L,k I J E,k I K M,k I L J,k I M G,k G K K,k F E L,k B T B,k B F T,k D F S,k D Q F,k D Q K,k D E A,k A J E,k G I I,k G I L,k G S Q,k B M G,k D K I,k E B O,k G L A,k F F O,k I A J,k I A L,k F F I,k E R Q,k E R M,k B L J,k E S D,k F R E,k F R F,k B T F,k F T I,k G B D,k F M T,k B O G,k F A S,k E Q Q,k B I F]),
  ([N F G L,N F K M,P D G I,P A B D,N A J K,N I K R,P M O S,N M R S,P R S T,P D F J,N E F L,N E F G],[k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k A J O,k B S O,k A T F,k D Q F,k B K J,k I M R,k G Q M,k I A D,k F D R,k F D T,k D A I,k B L F,k F F G,k E R M]), ([N D J R,N I K R,P M O S,P R S T,P I L O,N M R S,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k I J E,k I K M,k I K O,k I L J,k I M G,k I M L,k I M Q,k D G R,k A S M,k B F R,k D Q F,k B Q T,k B T L,k G F D,k F E G,k I M M,k E F M,k D L S,k G S Q,k F Q G,k B M A,k B D B,k E B O,k F R T,k G L A,k A O F,k I M T,k G I L,k G I I,k I M S,k B M G,k B F S,k E Q E,k F F I,k E Q I,k I M J,k E R M,k G K S,k B L J,k B A J,k F I M,k B A I,k B T I,k B T K,k I B Q,k F R F]),
  ([P O S T,N J R T,P M Q R,P A B D,P D F J,N F I L,N D J Q,P I O Q,N E F I,P J K M,P K M Q,N I J R,P M O T],[k E B O,k I B D,k I E I,k B T I,k F M E,k B L J,k D R E,k E R M,k G L A,k B R D]), ([N I K R,P M O S,N M R S,P R S T,P J K M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k I L G,k I L J,k I M G,k I M L,k I M Q,k I O A,k A S R,k D G R,k B J B,k B M S,k D O G,k D Q F,k B Q T,k B T L,k G F D,k F E G,k I M M,k A J D,k E F M,k E A D,k D S L,k G S Q,k B M A,k B B J,k G T L,k I D T,k E B O,k D S I,k E F T,k D I B,k D M D,k G I L,k F D T,k I O B,k D K I,k G I I,k B L F,k I M T,k D R E,k G L A]),
  ([P B D F,P G L M,P L O Q,N B D G,P I K R,P F I K,P K M Q,P M Q R,P A B D,N A J K,P D F J],[k A A G,k A A M,k E R M,k D R E,k G K E,k G K M,k G L A,k G Q M,k F F I,k B M G]), ([P M O S,P I L O,P J K M,P R S T,N M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k I J E,k I K M,k I K O,k I L J,k I M G,k I M L,k I M Q,k I O D,k B M S,k A S M,k D O G,k D Q F,k A M O,k B Q T,k B T L,k I M M,k D L S,k G S Q,k A M M,k B T B,k B D B,k E B O,k D S I,k E F T,k I O E,k G I L,k B L O,k B L J,k E J D,k D T M,k F M E,k F R D,k B T I,k D S K,k D S L,k I D T,k I E A,k I E J,k D I B,k I M J,k E I J,k E I Q,k B I R,k I A F,k I B L,k G G B,k D K I])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N E F I,N B D F,P J K O,N M O S,N Q R T,P A B D,P I L O,N A J K,P E F J,P J Q R,P D F K],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A F,k B K B,k D O G,k D Q F,k B M S,k B T B,k B E Q,k D J R,k E F T,k D S I,k B E O,k G I L,k B L J,k E I M,k E S D,k F M E,k B T I,k B A B,k B A D,k A M K,k F T I,k D B D,k G I I,k G Q M,k B I R,k F D T]), ([P G L O,N D J R,P L O Q,P M Q R,N M R S,P E L M,P F L M,P D E I,N B D F,N F J Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k G I I,k D G R,k B L F,k F D T,k G Q M,k E I A,k F R R,k F T O,k F F L,k F F M,k B K D,k B L A,k D F D,k E F M,k A S I,k G A S,k F R B]),
  ([P F G L,P E F I,P G L M],[k A A B,k A A I,k A A K,k A A L,k B M S,k G F E,k A D J,k F D Q,k F E K,k B K A,k A L B,k F T D,k B K R,k A F Q]), ([P D E F,P D F G,P O S T,P A B D,P L O Q,P M Q R,N M R S,P E L M,P F L M,P G L O,N B D F,N F G O,N G K L,P E F I,P E F J,P J Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A E S,k E F T,k D F E,k D G R,k B M S,k F D T,k I O I,k E F O,k E F M,k G Q M,k D S L,k B S M,k B S T,k I B A,k E I K,k G S F]),
  ([N B D F,P J K O,P A B D,P M Q R,N M R S,N G K L,P E F J,P J Q R,N M O S,N Q R T,P I L O,N A J K,N F K L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k B L O,k B A O,k A A F,k D K S,k D O M,k D Q F,k B M S,k I O G,k B E Q,k D D Q,k D G B,k D J R,k D O S,k A D I,k D S I,k E K B,k B E O,k I O J,k E E Q,k B L J,k B L F,k D F A,k A L B,k F D T,k F M B,k B K R,k G Q M,k I O K,k E I M,k B K D,k F T O,k A F O,k F M Q,k F R R,k D F M,k D S L,k I E K]), ([P I L O,N M R S,P J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k I K O,k I L J,k I M G,k I O F,k A S L,k D F E,k A A F,k B M S,k B F R,k D Q F,k D Q K,k A M O,k B Q T,k B T L,k G F D,k B F K,k D M B,k A S K,k B E Q,k D J R,k D O S,k A D J,k A M M,k B M A,k B A Q,k E B M,k I D L,k A Q K,k B E O,k B F S,k F E K,k E S L,k I O L,k A L B,k B O B,k D Q R,k D R D,k D R E,k D R G,k E R M,k B K R,k B Q M,k F I S,k G I O,k F J J,k A F B,k G K M,k G O M,k F F G,k G O R,k F T K,k D J E,k D I J,k B K J,k B A F,k F D M,k G K I,k D A Q]),
  ([P F K M,N F J R,P R S T,P K M R,P A B D,P B D F,P E G I,N E K O,P M Q R,N F J Q],[k A A B,k A A I,k A A J,k A A K,k A A L,k I J E,k A O S,k D R I,k G L A,k B K S,k B F K,k B M S,k D K S,k A O R,k D I D,k D M F,k G K T,k D R J,k F D M,k A L G,k B K L,k B L B,k G D Q,k A F F,k F Q S,k G B K,k D S K,k G L O]), ([P B D F,N M R S,P R S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k I L G,k I O M,k D F E,k A A F,k A D E,k B M S,k D M I,k B F T,k D G O,k D K S,k D O M,k D Q K,k A M O,k B Q T,k G F D,k D Q R,k F E G,k B B A,k A M M,k D R D,k D R E,k A R B,k D A E,k D I L,k B Q Q,k B B J,k A K B,k I I A,k G I K,k G K O,k D S I,k B K R,k D O T,k D K D,k F L K,k F L R,k I O O,k F F I,k E R M,k E B M,k E B O,k D I B,k G I A,k F D R,k A J Q,k B K L]),
  ([P I O S,N F J R,P M Q R,P D F M,P D E F,P R S T,P F I O,P E G O,N M R S],[k A A B,k A A J,k A A K,k I J E,k G L J,k G M B,k B J B,k D K S,k E A D,k F Q J,k F R K,k G B K]), ([N F J R,P D F M,P J K M,P K M Q,P M Q R,P F I L,P D E F,P R S T,P E G O,N M R S],[k A A B,k A A G,k A A J,k A A K,k E M S,k E Q G,k I O M,k I O Q,k A A F,k F E M,k G F D,k B F R,k B L L,k A R B,k D I L,k D I Q,k I O R,k G K O,k D J J,k B F B,k B F S,k I F T,k E Q I,k G K Q,k B F A,k D I S]),
  ([N K M O,P K M Q,P J K M,P J K Q,P D E F,P R S T,P M Q R,P F I L,P E G O,N M R S,N F K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k I L G,k I O M,k I O Q,k A O O,k B T M,k D L D,k G G A,k A A F,k F E M,k B J M,k B T L,k G F D,k A O L,k E G G,k B L L,k D I L,k D I Q,k B L S,k E M L,k I O S,k A O B,k E B F,k E G D,k E G J,k I E A,k I F L,k D Q B,k D J J,k I E L,k G L Q]), ([P F J R,P K M O,P J K M,P K O S,P D E F,P R S T],[k A A B,k A A G,k B A Q,k I L G,k A A F,k B J M,k B T L,k E B F,k E G D,k I D T,k I E K,k D O S]),
  ([N F K M,P G I K,P J K M,P M Q R,P R S T,N M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I J E,k I L G,k D F T,k I O M,k I O Q,k D L G,k A L R,k A A F,k B M S,k F D T,k D K S,k G F D,k A L Q,k A D I,k B L I,k A R B,k B Q B,k D A E,k D I L,k D I Q,k E E J,k G G M,k G I A,k A R A,k F D R,k B D K,k F T A,k E B O,k B K L,k B K A,k E R T,k F D Q,k B I K,k B T D,k I O T,k I Q A,k G K O,k I O S,k D K D,k F A M]), ([P G I K,P M Q R,P R S T,P J K M,N M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k I L G,k I O M,k I O Q,k I Q B,k B M S,k F D T,k A S M,k D M I,k E K Q,k D K S,k A M O,k G F D,k A D I,k B L I,k D L S,k A M M,k D A E,k E E J,k D S E,k B L O,k F D R,k F T A,k A I L,k E J D,k F R G,k B K L,k B K A,k A I B,k D M F,k A E F,k D S L,k E G F,k G G S,k D S O,k G B F,k I E O,k F S T,k D M L]),
  ([P D F M,P E G O,P M Q R,P R S T,P D E F,N M R S,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k I K M,k I O M,k I O Q,k I Q D,k D L D,k A A F,k B M S,k F E G,k A Q O,k D I B,k D I D,k A T A,k A T G,k B T O,k D I I,k D J B,k I Q A,k I D T,k I O S,k D S K,k A M I,k B T D,k A M G,k I M M,k B L R,k D K D,k F R J]), ([P E G O,P D E F,P M Q R,P R S T,N M R S,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k I J E,k I K M,k I L G,k I O M,k I O Q,k I Q D,k I Q E,k D L D,k A A F,k B M S,k D K S,k D Q K,k A M O,k G F D,k A Q O,k B Q A,k D I B,k B L S,k A T A,k A T G,k A M M,k A R B,k D I L,k D J E,k E B M,k D I I,k A M J,k D J B,k B L O,k A R A,k I Q A,k A M I,k A M L,k I D T,k A I L,k A K K,k G K O,k G K S,k D S K,k D K D,k G D I,k F A M,k F T K,k F Q Q,k B I K,k E S A,k E Q T])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P D E F,P M Q R,P R S T,N M R S,P J K M],[k A A B,k A A G,k A A I,k A A K,k A A L,k I L G,k I O M,k I O Q,k I Q D,k I Q F,k A A F,k G F D,k A Q O,k D A B,k B K L,k A T G,k A R B,k F E I,k D J B,k A R A,k D B A,k B O G,k I M M,k E T S,k B T D,k F E M]), ([P M Q R,N M R S,P R S T,P J K M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k I J E,k I K M,k I L G,k I O M,k I Q D,k I Q G,k A A F,k B M S,k D G O,k D Q K,k G F D,k A Q O,k D I B,k B K A,k B K F,k A T G,k A R B,k D J E,k E B M,k E K F,k D J B,k A R A,k I I A,k F T D,k I D T,k B O L,k D E S,k D S K,k E T R,k F F O,k F Q Q,k E R Q,k G D G,k B M Q,k F R S]),
  ([N M R S,P J K M,P R S T],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k I J E,k I K M,k I L G,k I O M,k I O Q,k I Q I,k A A F,k B M S,k D M I,k G F D,k D M E,k D Q A,k A D I,k B B A,k A R B,k D I L,k E E I,k B B J,k I I A,k D S I,k F M L,k F M R,k D E S,k B M M,k F T D,k A D O,k B K A,k F I F,k F E G,k A M G,k B T O,k B L R,k F M G]), ([N D J R,N B D F,P A B D,P L O S,P D E F,P F K M,P R S T,P E G O,P L Q R,P D F K],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I J E,k F R G,k A G T,k B M S,k F E G,k F R I,k D K S,k G T A,k G F D,k G B F,k G B J,k D I S,k F G M,k F Q I,k G J Q,k D S G,k G L T,k I E G]),
  ([P D J R,P L Q S,P E F J,P D E F,P A B D,P R S T,P M R S,P F L Q],[k A A B,k A A K,k B J B,k B M S,k E A D,k A E F,k G L L,k D S O,k F S A,k A J G,k A J I]), ([N B D F,P L Q R,P L O S,P D E F,P F K M,P R S T,P E G O,P A B D,N D J R,N F K L],[k I Q K,k B L O]),
  ([N G L M,P A B D,N G I L,P M R S,P R S T,P D F J,N F K L,P E F J,N K M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A Q R,k I J E,k D L E,k A A F,k B M S,k D F L,k D I E,k B D R,k B D S,k G S S,k A Q M,k B F T,k D G O,k D K S,k D O G,k D Q F,k I G F,k B Q E,k D B A,k B D I,k G T B,k A S O,k G R E,k G S Q,k A E K,k F E I,k A R S,k A R F,k D L T,k D J G,k D I Q,k F A A,k B K L,k D K J,k D J K,k D S I,k A F Q,k G T A,k F T A,k D I S,k G D F,k B K A,k F E J,k F D Q,k F E G,k F L K,k A D G,k B K Q,k G B B,k G B J,k B M M,k A J T,k G E L,k G J S,k I Q L,k I Q M,k D R B,k D R G,k G J R,k G O T,k G Q A,k E D B,k D I T,k E T L,k F O E]), ([P B D F,P D E M,P A B D,P E G O,P M R S,P R S T,P J Q R,P F G O,P D F J],[k A A J,k I J E,k D R B,k D R G,k D K S,k I G D,k G Q A,k G G S,k A Q F,k B D A,k G B K,k E D B,k A F F,k E T L]),
  ([N D J R,P F I O,P R S T,P A B D,P D E F,P F K M,N G I O,P E G O,P L O S,N B D F,N F K L],[k A A B,k A A J,k A A K,k A A M,k I J E,k B L O,k I Q M,k B M S,k D K S,k I G F,k A G T,k F R I,k I F T,k D J G,k G B F,k D J J,k G J O,k F G M,k F Q I,k D S G,k G L R,k I E G]), ([P J K M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I K M,k I L G,k I L J,k I Q J,k B M S,k B F T,k D G O,k D K S,k D Q F,k A M O,k B Q T,k B T L,k G F D,k E Q J,k A D J,k A M M,k B D R,k D I E,k G S S,k F E K,k I Q O,k G S Q,k F D T,k A S O,k A L B,k A R B,k D A E,k D I Q,k A D L,k D L T,k B K R,k A R A,k F D R,k D S I,k A F Q,k B O L,k B K L,k F T A,k I O J,k G D Q,k B K A,k B T D,k A G B,k F E G,k F L K,k F E M,k A G A,k G B J,k A J Q,k G I A,k I Q Q,k B L L,k B L O,k I Q R,k A I J,k A E F,k D S K,k I Q L,k E J I,k D S O,k D I S,k A J G,k G L E,k A J I,k I F T,k F S A,k D J J,k G L J]),
  ([N E F I,N J R T,P J K Q,P M O T,P D F I,N D R S,P M O S,P E G O,P G O Q,N F I M],[k A A L,k A A M,k G B B,k B T F,k B T B,k F S S,k E I M,k I B R,k I A A,k I E L]), ([P D J R,N G L O,P F L O,P D E F,P J K Q,P D F I,P E G O,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A M B,k A E O,k A K K,k I J E,k I Q S,k B R T,k D F E,k A A F,k A J D,k B J B,k B M S,k D K S,k D O G,k B S E,k F G B,k A F M,k B B J,k E A D,k A E F,k D S L,k E I D,k D S I,k D S O,k F T T,k F M E,k D J R,k D J S,k A M G,k I Q T,k E F O,k F D Q,k G T L,k G G G,k D K I,k I B A,k I F K]),
  ([P O S T,P E G O,P I M Q,P D E F,N G L M,P D F I,N D J R,P I L M,P I M R,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A E O,k D B L,k D F E,k A A F,k B F R,k D K S,k F Q M,k D J R,k B F S,k I G B,k B A F,k G T F,k F R F,k D K A,k G B B,k I D G,k E F R]), ([P E G O,P F L O,P R S T,P D E F,P D F I,P D F K,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k A F A,k D F E,k A A F,k A G T,k B M S,k F E M,k B F T,k D K S,k D O G,k D Q F,k I G F,k F G B,k A F Q,k D Q R,k B T L,k D F O,k G G R,k G G K,k B B K,k B B J,k D S I,k E F T,k F L L,k F M E,k A E M,k B K J,k A M G,k B L F,k F T T,k G I I,k D K F,k I R A,k G J M,k F R I,k I R B,k G B F,k D K I,k F Q I,k I A L,k G L S,k F R F,k G B B,k E F R,k F D Q,k I D B,k G J L]),
  ([N D J R,P D F G,N Q R S,N Q R T,P D E F,P A B D,N M R S,P G L O,N B D F,P E F I,P J Q R,P G M O,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A J E,k D F E,k D G R,k D L B,k A G E,k A A F,k D K R,k D Q E,k D Q J,k F D T,k F E L,k E F M,k A G D,k F M B,k F M O,k G Q I,k B O E,k D R R,k B S T,k B S M,k D S Q,k F R A,k G S B,k D D Q,k D O S,k F A O,k G S G,k B I F,k F R B,k G A S]), ([P D E F,N B D F,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k A S L,k D F E,k D G R,k A A F,k B M S,k F E G,k B F T,k D K S,k D O G,k D Q F,k I G F,k A S K,k A L L,k E F M,k A D R,k B T O,k D O Q,k A G F,k F E O,k F G E,k F E R,k A M M,k B L R,k A R I,k B L O,k B S M,k A G T,k B T L,k G F D,k G F F,k G G R,k D I L,k B B K,k G F I,k B B J,k B L J,k D S I,k E F T,k A G D,k I R D,k G I E,k D R R,k B K L,k F E I,k D B A,k F G G,k G F G,k B M G,k B L F,k E I F,k E I I,k E I K,k F D T,k F G A,k F M B,k G Q M,k B S R,k B S T,k A T F,k E I M,k A R D,k G R J,k I D B,k B T A,k I D I,k I R E,k D S K,k D S L,k G T M,k I B A,k D O S,k G S F])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D J R,P M O S,N F L O,N I J R,P I K R,P I L O,P A B D,P R S T],[k A A B,k A A K,k I Q S,k B J B,k B M S,k B S E,k E A D,k D S L,k G T L,k I B B,k D G J,k I F M]), ([N B D F,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I R F,k A S L,k D F E,k D G R,k A A F,k B M S,k D G O,k D O G,k I G F,k B K A,k B K D,k B K F,k A S K,k A L L,k D L O,k A D J,k E J O,k E J R,k E J T,k E K A,k F E K,k A R I,k A L B,k F T G,k B K R,k A F Q,k F T A,k F T D,k F T R,k B R I,k D E S,k A Q B,k D G B,k D R R,k F G G,k F T T,k D G I,k B M E,k B M G,k I I A,k B K J,k G R G,k F F R,k I D B,k I R G,k G D A,k F R M,k G B O,k F Q L,k G R T,k G S B,k D G J,k B M I,k I G B,k F R Q]),
  ([P I J T,P M Q R,N D J R,P M O S,N J K M,P Q S T,P J K Q,N G I L,P A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k B S A,k D G S,k D L K,k A A F,k B M S,k D S B,k G O K,k G Q B,k D I L,k A D I,k B M L,k D R G,k D R O,k E E M,k F R R,k B Q T,k G A A,k E O E,k B K M,k B D T,k I A A,k F F S,k B M Q,k D D G,k F Q F]), ([P F J K,P M Q R,N D J R,N E I M,N I M O,P K M S,P A B D,P Q S T,P J K Q],[k A A A,k A A B,k A A M,k E O E,k B R T,k E B A,k E J A,k B D T,k E R I,k A I F,k D D G,k B M Q,k F Q F]),
  ([P M O S,P I L O,N D J R,P A B D,P O S T,P B D F,N J K M,N E F O,N Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A R,k I G B,k D F F,k D L I,k D L K,k A A F,k B F R,k D K S,k D Q F,k B M S,k D Q R,k I F K,k I F M,k A T I,k B F S,k E L D,k G S L,k A D I,k B B L,k I R J,k E E M,k B B M,k I D D,k I D F,k G A A,k B Q R,k B K M,k F F S,k I R K,k B O Q,k G F F,k G F I,k D T A,k G K S,k G D I,k G Q Q,k B K L,k D B D,k F E A]), ([N F J K,P D E G,P O S T,N Q R T,P G L O,P F I Q,P A B D,P B D F,P J Q R],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A R,k D Q T,k B O Q,k B Q T,k B F R,k D O G,k D Q F,k B Q O,k D S T,k D R E,k D R G,k B F S,k G I E,k G K M,k G O M,k G Q M,k F D R,k D A M,k D A Q,k I B Q,k G K I]),
  ([P I L O,P O S T,N Q R T,N D J R,P A B D,P B D F,N J K M,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k D F F,k D G S,k A A F,k A D E,k D G O,k D O G,k D Q F,k B J B,k B M S,k A L L,k D Q R,k D R K,k E L D,k G S L,k A B A,k A D I,k B R F,k B B K,k E L Q,k D T F,k E E M,k F Q K,k B B J,k B R O,k I R L,k A J E,k B E Q,k B S K,k D D Q,k D J R,k B E O,k F B D,k F B E,k F B F,k F T T,k B O B,k B O J,k B Q F,k B K J,k F I S,k I R M,k A O A,k A O D,k D R A,k E B A,k A I E,k A I G,k F D L,k E R G,k G B L,k B M A,k F L F,k F Q B,k D A M,k I B Q]), ([P J K Q,P F J K,N D J R,N Q R T,P O S T,N J K M,N I L O,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A M D,k B S A,k D L K,k A A F,k B F R,k A G T,k B M S,k E B A,k B F S,k A G L,k A D I,k E R I,k E O E,k B Q Q,k E E M,k B M M,k B D T,k A L S,k F G I,k D I L,k D M O,k D M R,k F T F,k I G B,k B K G,k E M F,k F E I,k D B A]),
  ([P F J K,P O S T,N I L O,N J K M,N D J R,N Q R T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I R Q,k D G S,k A A F,k D E Q,k D K S,k D M S,k D O G,k D O K,k A G T,k B M S,k F K F,k B B D,k A I A,k A D I,k B L D,k F B L,k A L E,k B K S,k A F Q,k G D J,k G D K,k G D L,k B K L,k B K Q,k B L A,k F D L,k F E J,k F F T,k D A E,k D B Q,k G F B,k E L B]), ([P O S T,N D J R,N J K M,N Q R T,P A B D,P B D F,N O R S],[k A A A,k A A B,k A A G,k I R O,k D F F,k A A F,k I R R,k D Q R,k G F D,k B Q Q,k D I L,k G F I]),
  ([P D E G,N F J K,P A B D,P M O S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I J E,k I Q S,k I R I,k A S L,k B Q T,k D F E,k D G R,k G F D,k A A F,k F E I,k B F T,k D Q F,k A M S,k G F F,k A A R,k A D D,k A D E,k D Q Q,k A S K,k D R D,k D R E,k D R G,k D Q R,k D I L,k D B A,k A M Q,k A Q M,k D S S,k E E B,k F E G,k D F R,k G O K,k B Q M,k G F I,k G F G,k B Q J,k G K M,k B Q Q,k B O L,k G K J,k G S L,k G Q M,k B B I,k F D R,k G K E,k D A I,k D A K,k I A D,k I D I,k E B T,k I L I,k I M R,k B M A]), ([N F J K,N D J R,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I R I,k A M O,k A S L,k B Q T,k D F E,k D G R,k G F D,k A A F,k B F T,k D K S,k D Q F,k I G F,k A D E,k A M M,k A S K,k D R D,k D R E,k D R F,k D R G,k E T T,k D Q R,k D I L,k I R S,k F E G,k D F R,k G O K,k B Q M,k G F I,k D O S,k A K B,k F Q R,k F D Q,k G K M,k A J R,k B Q Q,k I R T,k B K R,k B K M,k G S L,k B K J,k B K L,k A F Q,k F F S,k B B I,k G E F,k G D E,k F T T,k G D I,k D K I,k F Q O,k G T T,k I A L,k I A B,k B A E,k E B T,k I D I,k I M K,k D K D]),
  ([N G L O,N I K Q,P G O Q,N D J R,P D E I,P I L O,N K R S,N J K M,N O S T,N B D G],[k A A B,k A A G,k A A I,k A A K,k D K I,k B M G,k A A F,k I A B,k F G G,k F Q O,k D B A,k G D E,k F E I,k B K L]), ([P I L O,N D J R,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I R I,k I S A,k A S L,k B R T,k D B L,k D F E,k D G R,k A A F,k B M S,k D K S,k D Q F,k I G F,k A D E,k D R A,k A S K,k A L L,k A T I,k A D I,k E L D,k G S L,k I R O,k A I F,k B B K,k E B A,k E E M,k E L Q,k G L I,k D O S,k E O F,k E R I,k G A A,k B R O,k F O M,k B M K,k B K M,k E R G,k F Q E,k E R J,k B M A,k I S B,k F G F,k G D S,k G Q M,k B I M,k F Q A,k F D L,k I A D,k D A I]),
  ([P D G K,P G L O,P L O S,N D J R,P F J K,P R S T,P G I L,P L O R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I L G,k A L T,k A A F,k B F E,k A I R,k B M S,k F R M,k D O G,k G K L,k G Q J,k G R A,k G R K,k A D I,k A I G,k D B Q,k E O F,k E E M,k F E J,k G R T,k F T F,k B K Q,k B K G,k G B Q,k F O Q]), ([P J K Q,P B D G,P A B D,P F J K],[k A A A,k A A B,k A A G,k A A M,k D F E,k E B A,k A L L,k E R G,k E L Q,k B R O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P G L O,N D J R,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I J E,k I Q S,k I S A,k I S D,k D L D,k A A F,k B M S,k D O G,k D Q F,k D Q K,k I G F,k B S E,k B S G,k A M D,k A R A,k I R R,k A D J,k D M T,k A L O,k A R B,k D O A,k F E K,k E L T,k E M A,k I S E,k A L B,k B M E,k B K R,k I S F,k A F Q,k G D K,k G D L,k B K Q,k B L A,k F E F,k F F K,k D B Q,k E K T,k G F M,k D E A,k E O S]), ([P B D G,N I L O,P R S T,P A B D,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I J E,k I L J,k I S F,k D G R,k D L D,k A A F,k A D F,k D M S,k D O G,k B S G,k D R R,k F K A,k B R K,k G D T,k B K R,k A F Q,k G D K,k G D L,k B K Q,k B L A,k F E J,k F F T,k D B Q,k E K T,k G F M,k D E A,k E O S]),
  ([N D J R,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I S A,k I S D,k I S G,k B R T,k A A F,k B M S,k D K S,k I S I,k A D J,k B M G,k F E K,k F G G,k A L B,k D B A,k B K R,k F E I,k A F Q,k B K G,k B K L,k F T F,k G D J,k D I L,k E B A,k F G I,k E R I,k B M M]), ([N I L O,N D I L,P F J K,P A B D,P G O Q,N G I L],[k A A A,k A A B,k A A I,k A A K,k A A M,k B M M,k D A E,k A S L,k B R T,k D G R,k A G T,k A D G,k A S K,k E R I,k A I A,k F E J,k E B A,k F D L,k A K L,k B K L,k B K R,k G D J,k A F Q]),
  ([P L O S,P M O T,P F J K,P A B D,P R S T,P D E I,P I L O],[k A A A,k A A B,k A A J,k A A K,k A A M,k I J E,k I L G,k I R I,k I S J,k D B L,k B J B,k D Q F,k B S E,k A J D,k E A D,k G S L,k B B J,k G T L,k A O A,k E G S,k F O R,k G T J,k D R M,k D R O,k G O G,k G Q E,k I F F]), ([P K R T,N J R T,P J K R],[k B B M,k B B O]),
  ([N G L M,P I L O,P A B D,P R S T,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I S D,k A A F,k B M S,k D Q F,k B S E,k A J D,k A R R,k A T I,k D J R,k D J S,k A D I,k D S L,k G S L,k I S M,k E E M,k I F M,k G A A,k D K I,k B K M,k I S L]), ([P M O T,P G I K,P B D F,P A B D,P D G I,P J K Q,P F J K,N K R T,P I M O],[k A A M,k I B J,k E J J,k F Q A,k I B G,k D R O,k G Q D]),
  ([P D F R,P I O S,N I K Q,P I M O,P J K Q,P F J K,P A B D,P R S T],[k A A G,k I R I,k A A F,k D R M,k D R O,k G O G,k G Q D,k I A A,k I B I,k D O S]), ([P I L O,P F J K,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I K O,k I R I,k I S D,k I S O,k A S L,k D B L,k D F E,k D G R,k A A F,k B J B,k B M S,k D O G,k D Q F,k D R A,k A J D,k A S K,k A L L,k A T I,k E A D,k A D I,k D S L,k E L D,k G S L,k I S M,k E E M,k E L Q,k G L I,k I S F,k F T T,k G A A,k D A R,k D R L,k B M A,k B K J,k B K M,k F G F,k F L F,k F D L,k F F R,k D A A,k D A I,k D A M,k E J J,k I S Q,k I S R,k D B I,k F O O,k F O R,k G R S,k I B D,k D O S]),
  ([N I L M,P E G J,P A D F,P R S T,N J R S,P F G L,N B D G,N I L O,N K R T],[k A A B,k A A G,k A A I,k A A K,k I Q S,k A A F,k B M S,k B S E,k D B Q,k D I L,k D M O,k A D J,k F E J,k I F M,k F E K,k B G D,k D O A,k A L B,k I R I,k B K R,k A F Q,k F T F,k B K G,k F E I,k D B A,k F G G,k B M G,k G O D,k G R R,k D R M,k F O O]), ([P F J K,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k I J E,k I L G,k I R I,k I S J,k I S S,k A M D,k D L D,k B J B,k B M S,k D K S,k D Q F,k A A R,k A J D,k I S I,k A L O,k D Q S,k E A D,k D S L,k A A Q,k E L T,k B Q Q,k I S M,k B M E,k A L S,k A I R,k D A R,k I S T,k F G I,k G Q J,k I S K]),
  ([N O S T,P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k I Q S,k I R I,k I S J,k I T A,k D F E,k D G R,k A A F,k B J B,k A D E,k B Q T,k G F D,k D Q R,k D O S,k E A D,k F F Q,k D R E,k D I L,k I R T,k G K D,k G L M,k G F I,k B K J,k B Q Q,k G A F,k G T L,k D K I]), ([P A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I R I,k I S J,k I T A,k I T B,k D F E,k D G R,k D L B,k D L D,k A A F,k B M S,k B F R,k B S E,k A D E,k A J D,k B Q T,k D Q R,k G F J,k D S L,k B F S,k F E G,k B B J,k D R E,k I S M,k A K B,k G K D,k I F L,k I F M,k B K R,k I B E,k D J R,k A F Q,k B Q S,k F G G,k F T T,k B R S,k B K J,k I R M]),
  ([P O S T,P I M Q,P B D G,N E L M,P D E O,P I L M,P B D F,P D F J,P I M R,N Q R T,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A K M,k D B L,k D G R,k A A F,k B F R,k D E Q,k A K O,k B J J,k D D Q,k B F S,k F K F,k A B T,k I F M,k I G B,k B B K,k B A F,k I S M,k E A L,k E D I,k G T F,k G K I,k D D T,k F J M,k I D G,k E D K]), ([P K R S,P L M R,P D G I,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k I Q S,k I T D,k D G R,k A A F,k F E Q,k B G B,k D I L,k F E I,k G S R,k D B A,k E F L,k F G G,k B G L,k E D K,k F A D,k I D B,k G R F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J R T,P L O S,P R S T,P G L O,P I M R,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I T D,k A S L,k D F E,k D G R,k A A F,k B J B,k B D E,k B F T,k D E Q,k D O G,k D Q F,k F G D,k B G A,k B G B,k B G E,k B G G,k A S K,k A L L,k A R R,k D L O,k A B K,k B D F,k E F M,k F E G,k E G R,k F F T,k F K F,k A G F,k F G G,k G F L,k B J J,k E B A,k B G L,k A R I,k A B Q,k A B S,k B T L,k E D M,k B S M,k E A E,k E A G,k G R R,k G I E,k G K J,k A R A,k F J Q,k I A L,k G K I,k F J M,k E D K,k I D I,k D E A,k I T F,k G R T,k I A B,k F D G,k E D L,k D T K,k D A A,k E R E]), ([N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I T D,k A S L,k B Q T,k B T L,k D F E,k D G R,k G F D,k A A F,k D E Q,k D O G,k D Q F,k I G F,k B S E,k G F F,k B G A,k B G B,k B G E,k B G G,k A S K,k A L L,k D I L,k E F M,k F E G,k F E I,k F F T,k F K F,k A J L,k B T O,k D B A,k A L J,k B J J,k D D R,k B B K,k F G E,k F G G,k G F G,k D E D,k A B Q,k A B S,k B B J,k B G J,k B G L,k B S O,k E A E,k E D F,k G Q Q,k G R I,k G I E,k B I R,k I T E,k A R A,k D E F,k I T G,k B D G,k G R R,k G T L,k F O O,k E A K,k E D J,k D T T,k D A A,k D A I,k F J M,k E K Q,k G O B,k G T T,k I B R,k I E L]),
  ([P L O S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I J E,k I Q S,k I T D,k I T I,k A S L,k D B L,k D F E,k D G R,k A A F,k D E Q,k B G B,k B G D,k B G E,k B G G,k A G T,k A S K,k A L L,k F E J,k F F T,k F K F,k A I A,k D B Q,k B J J,k B B K,k E F B,k E L Q,k F D L,k F G I,k A B T,k E O F,k G Q J,k D A A,k B G M,k E R D,k D A E,k E K Q,k I A B,k F J S,k G T T,k F D D,k G O G,k D T D]), ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k I J E,k I Q S,k I T D,k I T I,k I T J,k A S L,k D G R,k A A F,k B F R,k D E Q,k B S E,k B S I,k B G B,k B G D,k B G E,k B G G,k A G T,k A S K,k F E J,k F F T,k F K F,k A I A,k D B Q,k A L J,k D D Q,k F D L,k D E F,k D A A,k B F S,k I F M,k I G B,k E O E,k E K R,k B D T,k G T G,k D D T]),
  ([P A F J,P I O Q,N E G I,P O R S,P F J K,P K S T],[k A A A,k A A G,k A A J,k A A M,k I T K,k A D B,k E B B,k D Q O,k G T I,k E B G,k D A L,k G I S]), ([N M O S,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k A A F,k B M S,k D M B,k D Q O,k D M O,k D O O,k A D J,k E O B,k E M O,k F E K,k G S M,k A L B,k D D E,k B K R,k F F S,k A F Q,k B K M,k G A A]),
  ([P G J K,P L O R,P O R S,N G J L,P K S T,N D F K,P D E G],[k A A A,k A A B,k A A G,k F D O,k D F E,k D A S,k A L L,k I D O,k E L R]), ([N G J K,P O R S,P F J K,N A K M,P A B D,P K M Q,P Q R T,N D G L,N I L M,P L O Q],[k A A B,k A A G,k A A K,k A A M,k A R J,k B R O,k A A F,k A G T,k E O D,k B R Q,k D J M,k A I A,k G R A,k G Q T,k B M G,k B R R,k D M Q,k E R G,k I F Q,k E T Q,k E B B,k B R B,k I D O]),
  ([N K S T,P G L M,P F G L,N E L M,N E M Q,P K M Q,P Q R T,P K Q T],[k I F Q,k B E J,k D D S,k D E M,k E M G]), ([N D E I,N J K M,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k D F F,k D L I,k D L J,k A S L,k D L B,k A A F,k B G D,k B K M,k B K Q,k A G T,k B M S,k B E D,k D Q O,k A L L,k F G J,k D L O,k D O O,k A I A,k A D J,k B E E,k E O B,k A I I,k A E T,k F E K,k B B E,k B S J,k B R E,k F E G,k A L B,k A J R,k B K R,k A L S,k A F Q,k G A A,k G A L,k G D K,k G D M,k D I L,k D M M,k D M S,k B A K,k D O G,k B L B,k F T F,k F K R,k G D L,k D O J,k F K E,k B K G,k B L A,k E D D,k E O O,k F E I,k F F T,k A O J,k G F O,k D B A,k F F I,k I T R,k I T Q,k I T O,k B O A,k B R R,k E S J,k G J A,k E B G]),
  ([P K S T,P O R S,P A B D,P B D G,P I O Q,P F J K,N E G I],[k A A A,k A A B,k A A G,k A A K,k I S F,k I T L,k B T T,k B R T,k F K M,k E R G,k A L M,k E R I,k B R O,k B M R,k E L R,k G T I]), ([N L O R,N J K M,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k I T S,k D G S,k D L I,k D L J,k A A F,k A G T,k B E D,k D Q I,k D Q O,k F E J,k F F S,k D O O,k A I A,k E O A,k E O B,k D B Q,k D B R,k F I J,k B S J,k G S M,k I G G,k G S L,k D D I,k A K T,k D D D,k G A I,k D E B,k D Q F,k B L B,k E O O,k B K J,k F I K,k F K E,k G F M,k F D L,k B G E,k D A I,k F F G,k B M A,k I T T,k B E J,k I F Q,k D E M,k D D F,k E L G]),
  ([N J K M,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k I T S,k J A A,k A M D,k B S A,k D G S,k D L J,k A S L,k D L D,k A A F,k A G T,k D Q O,k F E J,k B F E,k I F A,k D L O,k A G L,k A I A,k E O B,k D B Q,k B B E,k G S L,k F G I,k G S K,k F I J,k B Q Q,k B M M,k A K Q,k B L A,k F F T,k D D S,k D D T,k E D E,k E O Q,k B F O,k G F M,k E M M,k D A E,k F D L,k B G B,k B K L,k E R I,k I S K,k G E S,k E T Q,k D K S,k D L A,k B R B,k I F Q,k I D O,k E B B]), ([P E G I,P D I L,P L Q R,N J K Q,N M S T,N D F S,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k B R A,k D I A,k A A F,k B M S,k D M J,k J A B,k F D L,k A D I,k B K L,k E E K,k F T F,k G D J,k D I L,k D K S,k F S F,k I F S]),
  ([P A B D,N M S T,P L Q R,N J M Q,N J K Q,N D F J,P L R S,P D G J,N G L O,N I L O,P J S T,P F S T,N A F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k I T K,k B R A,k E R G,k B S B,k D L E,k A A F,k A G S,k B M S,k D M J,k D Q O,k J A B,k B M G,k E R I,k A D R,k E O L,k E J L,k B M M,k D R Q,k J A D,k B K G,k D A E,k F E B,k F E E,k D B A,k B M B,k F S E,k G Q S,k I F S,k D O G]), ([P O R S,P L O R,P F J K,P K S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k B F G,k J A B,k D F E,k D G R,k D L D,k A A F,k B F E,k A G T,k B E D,k D Q O,k B F F,k A L L,k E O K,k I F D,k A I A,k E O A,k E O B,k B B B,k B E B,k E A S,k E L M,k E M T,k B A R,k G S L,k B B R,k G Q G,k B R O,k G R A,k I G L,k B B Q,k J A E,k B G B,k B G D,k B G G,k F D L,k F E D,k F K F,k D A E,k D B Q,k D E Q,k E L A,k I F S])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P I L Q,P A B D,P D I K,N I L O,P G I L,N J K Q],[k A A G,k A A J,k A A K,k A A M,k I T K,k G I Q,k F K L,k D Q O,k B M M,k E B G,k E R L]), ([P L O R,P K S T,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k I T M,k J A B,k J A F,k A M D,k D F E,k D G R,k D L E,k B F E,k A G T,k B M S,k D Q O,k E M R,k D E R,k D L A,k D O J,k A L L,k A G L,k A I A,k A D J,k E O B,k B S D,k A L K,k A S J,k B A K,k F E K,k B A R,k G S L,k F K F,k A L B,k B Q Q,k B G G,k B K R,k A L S,k A F Q,k G D J,k G D K,k B K L,k B K Q,k F D L,k F E J,k D A E,k J A G,k D B T,k D D A,k E M J,k I F E,k B F I,k A R T,k B B B,k E A S,k E L M,k E M T,k B B R,k G Q G,k B R O,k B B Q,k J A E]),
  ([P L O Q,P F G L,P A B D,N L O R,N J K Q,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k I T K,k I G G,k B A S,k D F I,k A S L,k F K R,k D Q O,k G J I,k G R A,k D M E,k A L L,k D L Q,k B O A,k E B I,k E L S,k E T K,k E S K]), ([P G I L,P A B D,P K S T,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J A B,k J A I,k A M D,k D L D,k A L T,k A G T,k B M S,k B E D,k D Q O,k D Q I,k A L O,k A I A,k A D J,k E O B,k E O A,k E M B,k A E T,k F E K,k J A J,k A R M,k F I G,k A L B,k D M S,k B K R,k G A Q,k G Q K,k A F Q,k A I R,k G A L,k B M E,k B K M,k I T T,k F I D,k D D I]),
  ([P A B D,P K S T,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A B,k J A I,k J A K,k B R T,k D G R,k A A F,k A G T,k B M S,k B E D,k D Q O,k D Q I,k D I O,k D O O,k A I A,k A D J,k E O B,k E O A,k A D R,k F E K,k G S L,k G S M,k I G G,k A L B,k D Q F,k B K R,k A F Q,k G A K,k G A L,k B K J,k B K M,k F D L,k F I J,k D A I,k D D I,k F K M,k I T L,k I T T,k E R I,k B M A,k B M R,k F K G,k G T I,k G T R,k D A O,k G Q G,k E M T,k D R Q,k I B M,k F S D]), ([P K S T,P F J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k I T K,k J A I,k J A L,k B E D,k D Q O,k D Q I,k B G D,k B G E,k E O B,k E O A,k F E J,k F I K,k D B R,k D E B,k G S L]),
  ([N A B D,N J K Q,P J K M,N K S T,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k D I A,k D L M,k D L E,k B G B,k B G D,k B G E,k B G G,k B E D,k B E J,k F D L,k F E J,k F K D,k F K F,k B E E,k D E J,k D E Q,k B B E,k I F O,k F I K,k D B T,k D E B,k E L E,k G S L,k D A E]), ([P G I L,P I O Q,P F J K,N E I L,P L Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I T K,k J A B,k J A M,k D F E,k D L E,k E L E,k A G T,k F E Q,k D Q O,k A L L,k D B T,k A I A,k E O B,k I F E,k J A O,k E A S,k E L M,k B R O,k G Q S,k E R G,k B M B]),
  ([N E I L,N I L O,P F J K],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k A K R,k J A B,k J A M,k B R T,k D G R,k D L D,k D L E,k A G T,k D Q O,k A K Q,k D D I,k G A G,k A I A,k E O B,k B L A,k B K R,k B S J,k J A O,k F K D,k A F Q,k B E J,k D E J,k J A Q,k D A E,k F D L,k B K L,k G D J,k D K S,k D K T,k I F O,k G T Q,k D B T,k E A S,k F K L,k E R I,k B M M]), ([N I L O,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J A B,k J A M,k J A R,k A M D,k D F E,k D L D,k D L E,k D M S,k A G T,k B M S,k D Q O,k F E J,k A L L,k B D J,k A G L,k A D J,k E O B,k B G D,k B K Q,k B Q Q,k F E K,k B B E,k B S J,k A L S,k A L B,k B E J,k B K R,k A F Q,k G D K,k D J F,k D O G,k D O I,k G A J,k I F O,k E M I,k E O J,k I F B,k B K G,k E A S,k E L M,k F E B,k B R O,k D B E,k E R G,k F K I,k B M G]),
  ([P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k I T M,k J A B,k J A M,k J A S,k D F E,k D G R,k A G T,k B M S,k B E D,k D Q O,k E M R,k A L L,k A I A,k A D J,k B E E,k E O B,k D B M,k A D R,k F E K,k B B E,k B S J,k G S L,k J A O,k A L B,k B E J,k D K E,k D Q F,k B K R,k D Q G,k A F Q,k G A K,k G A L,k B K J,k B K M,k F D L,k F I J,k D D I,k E L I,k G T Q,k A Q S,k E A S,k E L M,k B R O,k E R G,k B M A,k F K G,k D A O,k I B F,k I B K,k G Q F,k F S B,k D R Q]), ([N L O Q,N K M Q,P A B D,P J K M,N G I Q,N I M O,P G I K,P I O R,N J K O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k I T K,k J A T,k B A Q,k B F E,k D K E,k D Q F,k B M S,k F D T,k B Q T,k D Q I,k G F R,k A D I,k G T R,k B L F,k E E K,k D R F,k D R G,k G A K,k B K J,k F D R,k D A I,k D A O,k G M E,k I B M,k E B Q,k G O O,k E R M,k B R D]),
  ([P J K M,P A B D,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k B A R,k B A S,k A S Q,k D L E,k A A F,k B M S,k B E D,k D Q O,k B Q T,k G F D,k G G L,k D F K,k D I D,k A S T,k D O O,k A D J,k B E E,k D I L,k A T S,k B D O,k F E K,k B B E,k A L B,k G F Q,k B K R,k D J F,k A F Q,k G G Q,k F T A,k G D K,k B K A,k B K Q,k F D Q,k F E J,k B T G,k J B A,k G S L,k B T D,k D A E,k F E M,k G G O,k F D R,k B L L,k D B T,k B K L,k D R F,k D R G,k I F E,k G D F,k G M J,k D K S,k I F S,k E B Q,k G O O,k E R M,k B R D]), ([P L O Q,P A B D,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k J A T,k J B B,k D F I,k G S L,k A A F,k B M S,k G F D,k G G R,k A D J,k A R B,k D I L,k F E K,k I I A,k G F I,k A L B,k F G G,k B Q Q,k B K R,k D E S,k D Q R,k A F Q,k B L R,k F T D,k F G E,k B K A,k B T O,k F E G]),
  ([P A B D,N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J A T,k J B B,k J B D,k D F I,k D I A,k A S L,k A A F,k B M S,k B E D,k B Q T,k B S F,k G F F,k B F E,k D G G,k D K E,k D Q F,k A S K,k D O O,k A D J,k B E E,k D Q I,k A Q B,k A R R,k G S M,k F E K,k B B E,k G F G,k A R E,k B R L,k D A I,k A L B,k A R D,k D R R,k B K R,k B M I,k A F Q,k F K J,k F T R,k F T T,k B K D,k B K J,k E F M,k F D R,k F F R,k F I I,k B S R,k D B J,k D B K,k F G A,k I F Q,k F K K,k B L F,k B M J,k D Q R,k D R G,k G R Q,k B Q M,k G O L]), ([N J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k J A T,k J B E,k D F I,k D I A,k A A F,k B E D,k B T L,k G F D,k B G A,k B G B,k B G E,k A L L,k B E E,k E F M,k F E I,k A J L,k B B E,k D B A,k F D S,k F I K,k D E B,k G R A,k G S L,k B S O,k D A E,k G F G,k F D R,k B A Q,k D I B])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P E G I,P L O Q,P J K M,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k D G R,k A A F,k B G A,k B G B,k B G E,k B G G,k D Q O,k B T L,k B B K,k E F M,k E G L,k F D R,k F E I,k E F J,k B B J,k I A O,k A Q O,k D I B,k D I D,k D B A,k B I L,k G Q M,k E Q F,k G Q L,k D T I,k B J F,k B S O,k D B B,k D J D,k B E T,k D D S,k D Q A,k A B O,k E Q S,k F E L,k G F E,k B E L,k D Q D,k I E T,k F B Q,k B G I,k E Q D,k E A I,k F A B,k D E R,k F F A,k F O I,k G M K]), ([P F G L,N E G I,N D F I,P D E L,N M Q R,N E G L,P L O Q],[k A A B,k A A G,k A A J,k A A M,k I T K,k J A T,k J B F,k A J M,k A A F,k D Q M,k B T L,k G F D,k A F E,k D B A,k D O O,k I D S,k D A E,k E G A,k G I G,k G I I,k D D S,k D B B,k F F A,k G T D,k G I M,k G I D,k D A I]),
  ([N G I M,N D G I,P D E O,P A E F,P J K M,P D E L,N E G I],[k A A B,k A A G,k A A J,k A A L,k A A M,k I T K,k J A T,k B J A,k B R L,k F F J,k A G D,k A A F,k B R J,k B E D,k B Q T,k A G E,k D D O,k D D R,k E K O,k A B J,k I B T,k A T B,k E Q D,k I E Q,k D E R,k D T R,k F O F,k G M G]), ([P L O Q,P J K M,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B G,k D G R,k B G A,k B G B,k B G E,k B G G,k B J B,k D Q O,k B O Q,k B T L,k G F D,k B B K,k A J J,k D A B,k E F M,k F E I,k E F J,k I D S,k I E B,k B J E,k D A E,k D A F,k B B J,k B T B,k F D T,k F A E,k E G A,k E G B,k A B O,k G S Q,k A T M,k E A A,k B G I,k E Q F,k G I E,k F L S,k F A B,k F A F,k D A L,k J B I,k A G I,k B I G,k B G L,k F A D,k J B J,k G I D,k G K F,k D O E,k G T D,k B A G,k I E T,k D E D,k D E E,k B R M,k D T B,k I A I,k G M F,k E Q I,k I B S]),
  ([N E G I,P J K M,N A B D],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B K,k A J J,k A A F,k A A O,k B G E,k D A B,k B E D,k D Q O,k B T L,k G F D,k B B K,k B F E,k D E B,k D Q F,k B T B,k D O O,k B I A,k F D T,k E F J,k I D Q,k I D S,k B J E,k D A G,k B B F,k B B J,k D Q I,k A L J,k I E T,k B G I,k B I L,k E E D,k E E F,k F E S,k E E G,k F A B,k D T G,k D T I,k G I J,k G M M,k F G R,k F I A,k G M L,k D A L,k G F S,k G I E,k A E L,k F B K,k G G A,k E Q B,k E Q D,k I A K,k D B G,k D E K,k E S T,k F O K,k F B R]), ([P B D F,N M O R,P D E L,P E L O,N O Q S,N I K Q,P F G O,P G L M,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I T K,k J B F,k D G R,k A A F,k F I K,k B E D,k D Q L,k D Q O,k B B K,k E D F,k D O O,k E F I,k B B J,k B I L,k F A B,k D T I,k G F E,k G G G,k G G J,k B Q L,k B O S,k G S E,k A D T,k D E K,k F B R,k F O K]),
  ([P J K M,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B K,k J B L,k D G R,k A A F,k B G A,k B G B,k B G E,k B J B,k D Q O,k B T L,k B B K,k B F E,k D E B,k D K E,k D Q F,k D O O,k E F M,k F E G,k E G L,k F D R,k E F J,k I D S,k B B J,k D Q I,k A L J,k A R R,k B E I,k I A O,k A Q O,k D I B,k B I L,k E G A,k E A A,k F F L,k G Q O,k E Q B,k E Q D,k D T I,k D Q G,k A S G,k D B G,k D J A,k B E J,k A S F,k F M T,k G I M,k B S S,k B G O,k F E T,k E D Q,k J B M,k B G I,k B G J,k B G K,k F E L,k F M I,k B J D,k B S Q,k B T S,k G R O,k E S S,k B T R,k F B R,k F O L]), ([P E G I,P G L O,P L O Q,P D E G],[k A A A,k A A B,k A A J,k A A K,k A A M,k I T K,k D G R,k F D R,k D Q O,k E G L,k G Q M,k I A O]),
  ([N Q R T,P D E O,N D G I,P I M O,P M O T],[k A A G,k A A J,k I T K,k I B O,k D E Q,k D Q O,k F J M,k E L J]), ([N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J A T,k J B F,k J B O,k A S L,k D B L,k D G R,k A A F,k B G A,k B G B,k B G D,k B G E,k B G G,k D Q O,k B O Q,k G F F,k A S K,k E F M,k F E I,k F E J,k F F T,k E F J,k D B A,k A L J,k B J J,k D D O,k D D R,k F G G,k G F G,k D E B,k A B T,k B G L,k B S O,k J B Q,k D A A,k D A I,k F A D,k F A E,k I B T,k J B R,k B I G,k I E T,k D T B,k E A M,k G M G,k I A S,k F O F,k D E R]),
  ([N J K M,N F K Q,N I J S,N E G I,P D E L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k A A F,k B K G,k F F T,k D A B,k D Q O,k G F F,k F E I,k F D T,k E B R,k D A J,k D B A,k E S L,k I A T,k G F G,k B M T,k D D S,k B L F,k F J I,k E R M]), ([N D F K,N M Q R,N F K Q,P D E L,N F K M],[k A A B,k A A G,k A A M,k I T K,k J B F,k J B S,k F F F,k A A F,k D Q M,k D D S,k E B R,k F J I,k E S L,k B M T]),
  ([P J S T,P D E L,P L O Q,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k B T T,k A J J,k A A F,k B K G,k B M S,k D A B,k D Q O,k B T L,k G F D,k E K L,k B K B,k B T B,k D O O,k F E I,k D S M,k F D T,k E B R,k I D S,k B O F,k D A E,k E G E,k D B A,k F S R,k A J F,k E G A,k G S Q,k G M O,k F O A,k G I L,k A O Q,k J B T,k E Q F,k J D A,k A G K,k E R M,k E R Q,k B L F,k B L J,k G I G,k G I I,k E S D,k D D S,k D B B,k E Q Q,k G T D,k B I F,k F M D,k F A S,k B T F,k F M T]), ([P F G L,N Q R T,P K M Q,P G L M],[k A A B,k A A I,k A A J,k A A M,k I T K,k J A T,k J B F,k I O J,k D Q O,k B T L,k G F G,k B K B,k I D S,k E Q F,k E G A,k D Q A,k G I G]),
  ([P D E L,P L O Q,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D B,k B T T,k A A F,k B K G,k D A B,k D Q O,k B Q T,k G F D,k I E T,k F E I,k F D T,k E B R,k D A E,k D A F,k D B A,k G S Q,k J D D,k B L F,k D R F,k E R M,k G M D,k G M O,k I A R,k F J A,k D E I]), ([P L O Q,N E G I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D E,k A J J,k B K G,k B J B,k D A B,k D Q O,k B Q T,k B T L,k G F D,k B B K,k B L A,k B K B,k A F K,k A B A,k A L R,k F D T,k E B R,k I D S,k A Q J,k B O F,k B B J,k G B L,k G B T,k E M D,k E G A,k A K I,k D T I,k A S A,k G B R,k B K R,k F B S,k A F J,k A K J,k E R O,k G I I,k B M A,k B L F,k D R F,k E R M,k G M O,k F J B])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F K M,P J K M,N D M O,P O R S,N A F G,N D F K,P D E G],[k A A B,k A A J,k J A T,k J B S,k B L Q,k B R D,k F F D,k B S L,k B Q T,k E Q D,k D R D,k B O D,k D B G,k E T E,k G I J]), ([P F K M,P B D F,N E G I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D F,k A A F,k B K G,k A M E,k B E D,k D Q O,k B Q T,k G F D,k D R I,k B F E,k D Q F,k D O O,k F E I,k E B R,k D R D,k D R F,k D R G,k D Q I,k A K F,k G I M,k G I O,k G M O,k G M M,k B K M,k D A I,k B S D,k A O Q,k F G T,k F I T,k G M E,k E R Q,k D M G,k D D I,k F J G,k B M R,k G T R,k G O O,k B F Q,k I B M,k D D L,k D A O,k G M F]),
  ([P B D F,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D F,k J D I,k B T T,k A A F,k B K G,k D A B,k D Q O,k B Q T,k B F E,k D O O,k E B R,k D R F,k D Q I,k E R M,k E S I,k G M D,k G M O,k F J K,k J D G,k E T F,k G F F,k B O D,k D A I,k I A S]), ([N F K M,N E G I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D F,k J D J,k A A F,k B K G,k B M S,k D A B,k D Q O,k G F D,k B F E,k D K E,k B L Q,k D O O,k F E I,k F D T,k I D S,k B O F,k D A G,k B F D,k D Q I,k A R R,k E J E,k A K F,k B L F,k B L G,k D S J,k D B E,k B K M,k G F G,k G G B,k G J B,k G G T,k E Q B,k E Q D,k D Q G,k D B G,k E Q I,k A K G,k F A J,k F L M,k F M I,k I A G,k G K A,k D B F]),
  ([N E G I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D F,k J D J,k J D K,k A J J,k A A F,k B K G,k B M S,k D A B,k B E D,k D Q O,k A M O,k B T L,k G F D,k B F E,k D K E,k D Q F,k B K B,k D O O,k F E I,k F D T,k I D Q,k I D S,k A M M,k B O F,k D Q I,k I E T,k A K F,k A D M,k B L F,k E F S,k D S J,k E G A,k B L O,k D S M,k B M A,k G F T,k G I O,k A I L,k F S J,k F S Q,k D M A,k A I K,k G T R,k E D A,k D A L,k E T M,k E T O,k F M K,k E Q Q,k D D I,k B I E,k F B M]), ([P F K M,P D F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D L,k D L D,k A A F,k B M S,k B E D,k D Q O,k G F D,k D O O,k B E E,k E J E,k E K G,k I D Q,k E J B,k A O Q,k A O T,k D S F,k D I B,k F D R,k F T A,k B K J,k B K L,k B K A,k F G M,k G A D,k G B F,k D K E,k A S J,k D K S,k G S Q,k D L A,k I E T,k D I O,k D S M,k I F D,k F S J]),
  ([N K M Q,N E F I,N B D F,P L O Q,P I O Q],[k A A B,k A A K,k A A L,k J A T,k G S Q,k A M O,k B T D,k A M M,k F E M,k B L O,k B L L,k J D M,k G I B]), ([P J S T,P L O R,N G I O,P O R S,P J K M,P K M Q,N B D F,N E F I,N B D I,P M R S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I T K,k J A T,k J B S,k J D L,k D G R,k A A F,k B M S,k F E G,k B D R,k D Q O,k B T L,k G F D,k E K D,k D S M,k B T O,k I D R,k E Q F,k E G E,k D I L,k I A Q,k A J F,k G M Q,k G M R,k B M M,k B T D,k B E S,k B L R,k F M R,k F E M,k B T Q,k I F R,k B L L,k F S K,k E Q I,k G M L,k I G A,k D J I]),
  ([N Q R T,P F I M,N B D F,N M Q R],[k A A B,k A A G,k A A K,k A A M,k I T K,k J A T,k J B F,k J B S,k D O E,k D Q A,k A A F,k B M S,k D Q M,k B J M,k G F D,k B B K,k I D S,k D I L,k B B J,k D S J,k E B D,k F M D,k G I K,k B L J]), ([N K M O,P O R S,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k D L I,k B M S,k A T D,k B S D,k D F J,k D I B,k D M B,k D Q O,k A M O,k G F D,k A T B,k F D T,k B F M,k E B R,k E K G,k I D S,k A M M,k B L F,k E R Q,k F T A,k D S J,k B L O,k B M Q,k B K A,k J D M,k F D Q,k I M J,k G G A,k G G B,k D J F,k D K E,k J D O,k B D R,k E Q F,k J D R,k I E T,k D S M,k J D Q,k F S M,k F S O,k A S D,k D I O,k D K G,k B A G,k D K K,k F I O,k G G D,k B T J,k B M O,k B L J,k F I M,k F M D,k F S G,k B T G,k I A G,k I B S,k E Q I]),
  ([P F I M,P L O Q,P D F I,N B D F,P O R S],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I T K,k J B F,k J B S,k J D S,k A A F,k B M S,k F E M,k F G B,k A M F,k D Q O,k D O O,k E Q D,k E B R,k I D Q,k I D S,k E I O,k B E M,k B F J,k D J Q,k E S D,k D S F,k D S J,k B A A,k D J A,k B E S,k A T T,k F G Q,k D F Q,k B I R,k A T M,k I O J,k F M E,k B T G]), ([N M O R,N E F I,N F I M,P L O Q],[k A A G,k A A I,k J D L,k A A F,k B E M,k D J Q,k B E L,k F T I,k B K J,k D B B,k J B Q]),
  ([N E F I,P L O Q,N B D F,P O R S,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A M,k I T K,k J B F,k J D L,k A E R,k J D T,k D B L,k D G R,k A A F,k D Q O,k B T F,k J E A,k I A S,k D T L,k E G L,k E G T,k B I M,k B I O,k I E T,k F T I,k D K S,k D J S,k G B B,k I B O,k E I R]), ([P D E F,N J K M,P L O Q,N B D F,P E F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I T K,k D F F,k A A F,k F D Q,k F E G,k D Q O,k E F Q,k B T O,k I A O,k F G E,k G G I,k B L R]),
  ([N J K M,P L O Q,N B D G,N B D F,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J B F,k J E D,k D G S,k A A F,k D Q O,k B K A,k E K G,k E J Q,k F T A,k F T D,k I A O,k D E S,k G Q M,k F G G,k B M G]), ([P L O Q,P D F I,N B D F,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k I T K,k J B S,k J D S,k J E B,k D F E,k D G R,k A G D,k A A F,k B E D,k D Q O,k D R R,k J E E,k B A Q,k E Q D,k B E M,k D J Q,k D O R,k B E L,k I O J,k I E S,k B L F,k D E T,k E I L,k F D T,k I A O,k G Q M])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P J K M,N F G L,P D F G,N F M O,N L O Q,P O R S,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k J B F,k J B S,k E Q D,k D G R,k A A F,k D G L,k D Q E,k B M S,k F D T,k B B K,k B O S,k B T S,k E I G,k D G A,k B D O,k E B M,k E Q B,k I D S,k A D I,k A Q O,k B B J,k I A O,k D Q G,k D S J,k D J A,k E E S,k G Q O,k E Q I,k F M T,k G E I,k D F B,k B K O,k F F M,k F M A,k E R Q,k F A Q,k F A T,k F B A,k B O E,k B I G,k B O M,k E F M,k F T M,k G S D,k B K D,k E S B,k B O R,k E T A,k G E T,k F L T]), ([N F G L,N L O Q,P O R S,N B D G,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k J B F,k J B S,k B L F,k J D S,k D G R,k A A F,k D G G,k D Q E,k B M S,k F D T,k E I G,k D O O,k A Q B,k E K G,k I D S,k I A O,k D S J,k G Q O,k B M I,k A G J,k F M I,k J E G,k F G A,k F T R,k B S R,k B K D,k E F M]),
  ([P D E G,N A D F,N M O R,N B D I,P E G M,N E F I,P D G M],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I T K,k J B F,k J B S,k J D L,k A F L,k A A F,k B M S,k F E I,k D Q O,k A F I,k F D R,k D O O,k I D S,k A Q O,k D S J,k D J A,k F L T,k E I B,k F M T,k B O K,k A J S,k F A R,k B T S,k B I D,k F M I,k E T D]), ([P D F I,P O R S,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D S,k J E F,k D G R,k A G D,k A A F,k B M S,k F E M,k D Q O,k A M O,k B J M,k B B K,k D G G,k D K E,k D R R,k D O O,k E B R,k E K G,k I D S,k A M M,k B B J,k A Q B,k A R R,k J E I,k B D O,k D S J,k B L O,k E B D,k A M A,k F T D,k G F E,k G F G,k I O J,k G I J,k B K A,k A G K,k E S D,k E Q B,k E Q D,k B T E,k B M I,k E R Q,k A B G,k D Q G,k D B G,k E Q I,k J E J,k B I M,k F T I,k A G R,k F M D,k F M I,k I A G,k G K A,k D K K]),
  ([N F M O,P F I R,N M Q S,P D E F,N M O R],[k A A B,k A A G,k A A J,k A A K,k A A M,k I T K,k J B F,k J B S,k B T S,k G J T,k B M S,k D Q O,k D J L,k I D S,k G M A,k D S J,k F L J]), ([P O R S,N B D F],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J A T,k J B F,k J B S,k J D L,k J D S,k J E K,k A A F,k B J B,k B M S,k D Q O,k A M O,k B J M,k G F D,k B B K,k A G E,k B L J,k B L K,k B L M,k D O O,k A B A,k E B R,k E K G,k I D S,k A M M,k D I L,k B B J,k B L E,k B L G,k B D O,k F T E,k D S J,k B L O,k G F I,k D T I,k E B D,k E M A,k B K B,k E J B,k E Q B,k E Q D,k G I J,k G I M,k B E M,k B Q G,k D J A,k B E L,k A Q L,k F T J,k D I O,k E S G,k E S A,k G I L,k D Q G,k E Q I,k J E L,k F D B,k F M I,k F A L,k B I J,k A B D,k E T B,k E R R,k F L T,k A E G,k B O K]),
  ([N D F I,N M Q R,N A D E,P E G O,N G L O,N B D F,N D F M,N B D I,N F J R,N F K R],[k A A B,k A A G,k A A J,k A A K,k A A M,k I T K,k J A T,k J B F,k J B S,k B L J,k B L K,k J E M,k A A F,k D K E,k B M S,k A Q A,k D Q M,k G F D,k J D R,k D L A,k D Q L,k A M T,k G J E,k I D S,k D I L,k I E T,k G K R,k B Q B,k D S J,k G I K,k G K O,k D S M,k B M Q,k F A L,k D J T,k D Q D,k D J D,k F A M,k F S M,k B I K,k G E R,k E Q T,k F L M]), ([P J K M,P E G L,N E F I,P F M O,P E G O,N B D F],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J E M,k A A F,k B K B,k B M S,k B T B,k B E D,k D Q O,k A M O,k B T L,k D L A,k D O J,k D Q I,k D O O,k F E G,k B E E,k B E G,k E B R,k I D S,k I E B,k A M M,k A S J,k G E K,k B A K,k B F E,k A J O,k B E F,k D S J,k E G A,k E G B,k B L O,k J D O,k F M I,k G I I,k A G K,k E J E,k F M F,k E Q F,k E R Q,k G B F,k A O L,k E G I,k E S A,k J E O,k A G Q,k A G R,k B M Q,k F T I,k D J S,k I B T,k I E Q,k F S I,k D S M]),
  ([N D E G,P F M O,N B D F,N E F I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J E M,k A A F,k B K J,k B K L,k B M S,k B T B,k D Q O,k A M O,k G F D,k D L A,k D O O,k J E Q,k E B R,k E K G,k I D S,k A M M,k D I L,k A S J,k G E K,k F T T,k D S J,k B L O,k G F I,k G B B,k D J S,k F M I,k A G K,k B L J,k E R Q,k A G Q,k E I R,k B M Q,k I B O,k I B T,k I E T,k F S I,k D S M]), ([P F M O,N E F I,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D L,k J E M,k J E R,k D G R,k A J K,k A A F,k B M S,k B T B,k D Q O,k D L A,k D Q I,k F D R,k F E I,k D O O,k E M K,k I D S,k A S J,k B F E,k D I D,k D B A,k D S J,k G Q M,k G Q L,k F L L,k F M I,k B O G,k B S O,k A K J,k D S R,k G F G,k B I F,k E Q F,k F A K,k D D S]),
  ([P G L M,N G L O,N B D F,N M Q R,N E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D L,k A R O,k J E M,k J E S,k D G R,k A J K,k B K B,k B M S,k B T B,k D M E,k D Q M,k A M O,k B T L,k I D K,k D K L,k D K F,k D L A,k B L S,k B S O,k E B R,k I D S,k I E B,k A M M,k D S D,k F E L,k J D D,k D S J,k E G A,k E G B,k B L O,k B L I,k I E T,k G I G,k G K K,k A G K,k G K B,k D S M,k D D S,k D Q D,k E R Q,k F L J,k F S L,k G E M,k G E O,k B K L,k F E I,k F G O,k B O G,k D J D,k D S R,k E T S,k B I F,k F M D,k F A S,k B T F,k F M T]), ([N G L O,P J K M,N E F I,N B D F],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J A T,k J B F,k J B S,k J E M,k A A F,k B K B,k D K E,k B M S,k D Q O,k B T L,k G F D,k D L A,k D O J,k I D S,k D I L,k B A K,k D S J,k E G A,k J D O,k E Q F,k J E T,k A Q R,k D B A,k D J S,k D J T,k D J D,k F E I,k G I K,k B K L,k B L J,k G E K,k F M D,k B T F,k I M J,k I B T,k I E Q,k F S I,k D S M]),
  ([P G L O,P L O Q],[k A A B,k A A I,k A A J,k A A K,k A A M,k I T K,k J B F,k J D L,k B M S,k D Q O,k B B K,k J B Q,k A D I,k B B J,k B K J,k E E S,k G E F]), ([N E G L,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J B F,k J B S,k J D L,k J E M,k A S L,k D G R,k A A F,k B K J,k B J B,k B M S,k D Q O,k B B K,k D G Q,k D L A,k D Q I,k A S K,k D B A,k A F I,k E G L,k F D R,k A B A,k E B R,k I D S,k I E B,k B B J,k A S J,k B F E,k A F G,k I A O,k A Q O,k B O T,k D I D,k D S J,k D S K,k D T I,k J B Q,k D R R,k G Q L,k F L L,k B O G,k B M G,k A K J,k A E I,k D S R,k F F O,k F G G,k F R O,k B I F,k E R Q,k E Q F,k J F A,k D Q D,k D D S,k D J D,k D Q A,k I O J,k F A S,k F B T,k I E T,k B S O,k D S M,k E E B,k F S M,k B I B,k G E Q]),
  ([N F G L,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J B F,k J B S,k B L F,k J E M,k J F D,k D G R,k A A F,k B M S,k D Q O,k B B K,k F D T,k D G Q,k D Q I,k A J O,k F E I,k E I G,k D E S,k A D I,k E B R,k E K G,k I D S,k B B J,k A Q O,k D I D,k B F E,k F E G,k A D F,k I A O,k F T T,k D S J,k E E S,k J F B,k B K F,k G Q L,k E Q F,k G E D,k B M G,k B O L,k B E T,k D G D,k D J D,k D Q A,k F F O,k D S S,k E T R,k D Q D,k I E T,k E R Q,k B I I,k F L M,k D S M,k F B A,k G E Q,k F S M]), ([P G L M,N B D F],[k A A J,k I T K,k J A T,k J E M,k J F E,k D Q I,k G F G,k I O J,k B F E,k J F A,k J F B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N E F I,N B D F],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k I T K,k J A T,k J B F,k J B S,k J E M,k J E S,k J F D,k J F F,k A A F,k B M S,k D Q O,k G F D,k D L A,k B L S,k F E I,k A R R,k D J S,k E B R,k D I L,k A S J,k B K L,k J F A,k G B B,k G E K,k E T G,k G F I,k B I S,k E I R,k F G B,k B T F,k I B O,k I B T,k I E T,k F S I,k D S M]), ([N B D F],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k I T K,k J B F,k J E M,k J F E,k J F G,k D F E,k D Q O,k D L A,k F E L,k E K G,k A S J,k B L I,k F T D,k B K A,k E F Q,k F D Q,k I A O,k G G G]),
  ([P D E G,P D G L],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D L,k J F I,k A A F,k F E I,k D Q O,k B Q T,k F D R,k D O O,k D B A,k E B R,k D R D,k D I B,k E R M,k G I O,k F F I]), ([N G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D L,k J F I,k A S L,k D F E,k D G R,k D L D,k A A F,k D K E,k D Q O,k A M O,k B Q T,k G F D,k A A R,k A D E,k A S K,k D Q R,k A R Q,k E B R,k A M M,k D R F,k D R G,k A Q T,k D I L,k F E G,k B Q M,k E R M,k E S L,k G M D,k G M O,k D J F,k A K B,k B T O,k E R S,k F J J,k B K R,k B O A,k A F B,k G B G,k G B I,k B K Q,k B L A,k A F G,k F E D,k E S M,k D R R,k B M G,k J F J,k B I O,k G B F,k A S J,k D K S,k A S E,k D L A,k D K Q,k I A Q,k I F D,k G M Q,k B O O,k B E L,k G F I,k G M J,k E Q D,k B R D,k B S D,k G O O,k E R Q,k I F S,k B M M,k D B T,k F J F]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I T K,k J A T,k J B F,k J B S,k J D L,k J F I,k J F K,k A S L,k D F E,k D G R,k A A F,k B E D,k D Q O,k A M O,k B Q T,k G F D,k A D E,k J F B,k A S K,k D Q R,k D O O,k B E E,k E B R,k A M M,k D R F,k D R G,k F E G,k B F E,k D I M,k D Q F,k B Q M,k E R M,k G M O,k A K B,k D Q I,k E M K,k A O T,k B K R,k A F B,k G A D,k G A E,k B K J,k B K M,k F D M,k F G S,k A F G,k D I B,k D I D,k G Q O,k D B K,k D R R,k A O M,k F J E,k B M I,k F F D,k B M J,k F J D,k G R Q,k D B J,k G O L,k I F Q])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.leaf rs15))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p6.1⟩
  have he7 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p6.2⟩
  have he8 : EvalCl fn [P D J K] := ⟨P D J K, List.Mem.head _, p7.1⟩
  have he9 : EvalCl fn [P I K M] := ⟨P I K M, List.Mem.head _, p7.2⟩
  have he10 : EvalCl fn [N K Q R] := ⟨N K Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 12 13 <;> first | rfl | exact absurd hv p8⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.main
