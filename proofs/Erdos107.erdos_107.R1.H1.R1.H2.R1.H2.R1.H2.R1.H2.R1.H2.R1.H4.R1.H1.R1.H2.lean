import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1891 original clauses, 377
learned clauses, 11391 unit-propagation hints, max 81 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [P D E F], [P O Q R], [N G I L]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m3F A B D F, .m3T A B D F, .m1F A B E F, .m2F A B E F, .m3F A B E F, .m3T A B E J,
  .m3F A B E K, .m1T A B F G, .m3T A B F G, .m1T A B F J, .m2T A D E F, .m3T A D E F, .m1T A D F G, .m3T A D F G,
  .m3T A D F J, .m1F A D G J, .m3T A D G J, .m1T A D G L, .m3T A D G L, .m2T A D J L, .m1T A E F G, .m2T A E F G,
  .m3T A E F G, .m1T A E F J, .m3F A E F J, .m3T A E F J, .m2T A E F K, .m3F A E F K, .m3T A E F K, .m3F A E F M
]
private def sp1 : List (OrigSpec) := [
  .m1F A E J K, .m3F A E J K, .m3F A E M O, .m3F A E M Q, .m2F A F J K, .m3F A F J K, .m3F A F J M, .m3T A G J L,
  .m3T A I K L, .m3F A K L M, .m3F A K L Q, .m1F B D E F, .m3F B D E G, .m2F B D E J, .m3F B D E J, .m2F B D E K,
  .m3F B D E K, .m2F B D E M, .m3F B D E M, .m1T B D F G, .m3T B D F G, .m3T B D G I, .m1F B D G J, .m2F B D G J,
  .m3F B D G J, .m3T B D G J, .m1F B D G L, .m1T B D G L, .m1T B D J L, .m1T B E F G, .m2T B E F G, .m3T B E F G
]
private def sp2 : List (OrigSpec) := [
  .m3T B E F J, .m2F B E F K, .m3F B E F K, .m3F B E F M, .m1F B E G J, .m3F B E G J, .m3F B E G K, .m3F B E J K,
  .m1T B E J M, .m3F B E J M, .m3F B E K M, .m3F B E K Q, .m2F B E L M, .m3F B F J K, .m1T B F J L, .m3T B F J L,
  .m1F B K L M, .m3F B K L M, .m3F B K M O, .m3F B K Q R, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m1T D E F J,
  .m3T D E F J, .m1T D E F K, .m3T D E F K, .m1T D E F L, .m1T D E F M, .m3T D E F M, .m2T D E G I, .m1T D E G J
]
private def sp3 : List (OrigSpec) := [
  .m3F D E G K, .m1F D E J K, .m1T D E K L, .m3T D E K L, .m3F D E K M, .m3F D E K R, .m2F D E M R, .m3F D E Q R,
  .m2F D F G I, .m3F D F G I, .m2F D F G J, .m2F D F G L, .m1T D F G O, .m2F D F J K, .m3F D F J K, .m1T D F J L,
  .m2T D F J L, .m3T D F J L, .m3F D F J O, .m3T D F J O, .m2F D F J Q, .m2F D F L M, .m2T D F M O, .m1F D G I J,
  .m1F D G I L, .m2F D G I L, .m3F D G I L, .m2T D G I O, .m3T D G I O, .m1T D G J K, .m2F D G J K, .m2T D G J K
]
private def sp4 : List (OrigSpec) := [
  .m3F D G J K, .m1F D G J L, .m1T D G J L, .m2T D G J L, .m3T D G J L, .m1F D G J M, .m3T D G J M, .m1T D G K L,
  .m3T D G K L, .m3T D G L O, .m3T D I J K, .m2F D I J M, .m1F D I J O, .m3T D I K L, .m1F D I L O, .m3T D I L O,
  .m3T D I L R, .m3T D J K L, .m3F D J K M, .m2F D J L M, .m2T D J L O, .m3T D J L O, .m3F D K L M, .m3F D K L Q,
  .m2F D K M Q, .m3F E F G J, .m2F E F G K, .m1F E F J K, .m2F E F J K, .m3F E F J K, .m2F E F J L, .m3F E F J L
]
private def sp5 : List (OrigSpec) := [
  .m1F E F J M, .m2F E F J M, .m3F E F J M, .m3T E F J M, .m2F E F J Q, .m3F E F J Q, .m3F E F J R, .m1T E F K L,
  .m1F E F K M, .m1T E F K M, .m2F E F K M, .m3F E F K M, .m3T E F K M, .m2F E F K Q, .m3F E F K Q, .m3F E F K R,
  .m1F E F L M, .m2F E F L M, .m3F E F L M, .m3F E F L Q, .m2F E F M O, .m3F E F M O, .m1F E F M Q, .m2F E F M Q,
  .m3F E F M Q, .m3T E F M Q, .m3F E F M R, .m3F E F M S, .m1F E F Q R, .m2F E F Q R, .m3F E F Q R, .m2F E F R S
]
private def sp6 : List (OrigSpec) := [
  .m1F E G J K, .m2F E G J K, .m1F E J K M, .m2F E J K M, .m3F E J K M, .m2F E J K Q, .m2T E J K Q, .m3F E J K Q,
  .m3T E J K Q, .m1F E J L M, .m2F E J L M, .m3F E J L M, .m3F E J L Q, .m2F E J M Q, .m2T E J M Q, .m3F E J M Q,
  .m3T E J M Q, .m2F E J O Q, .m1F E K L M, .m3F E K L M, .m2F E K L Q, .m3F E K L Q, .m3F E K L S, .m2F E K M Q,
  .m3F E K M Q, .m1F E K M R, .m2F E K Q R, .m3F E K Q R, .m3F E K Q S, .m2F E K R S, .m2F E L M Q, .m2T E L M Q
]
private def sp7 : List (OrigSpec) := [
  .m3F E L M Q, .m3T E L M Q, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m3F F G I K, .m2F F G I L, .m3F F G I L,
  .m1F F G I M, .m3F F G I M, .m2F F G J L, .m1F F G L M, .m2F F G L M, .m2T F I J K, .m1F F I J M, .m1F F I J O,
  .m2T F J K L, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m2F F J K Q, .m3F F J K Q, .m1F F J K R, .m2F F J K R,
  .m3F F J K R, .m2F F J L M, .m3F F J L M, .m1F F J L O, .m2T F J L O, .m3T F J L O, .m2F F J M O, .m2F F J M Q
]
private def sp8 : List (OrigSpec) := [
  .m3F F J M Q, .m2F F K L M, .m3F F K L M, .m1F F K M O, .m2F F K M O, .m2T F K M O, .m3F F K M O, .m3T F K M O,
  .m1F F K M Q, .m2F F K M Q, .m2T F K M Q, .m3T F K M Q, .m1T F K M R, .m2F F K M R, .m3F F K O Q, .m1F F K Q R,
  .m2F F K Q R, .m3F F K Q R, .m3F F K Q S, .m2F F K R S, .m2T F L M O, .m3T F L M O, .m2F F L M Q, .m3F F L M Q,
  .m2T F L Q R, .m3T F L Q R, .m1F F M O Q, .m2F F M O Q, .m3F F M O Q, .m2F F M O R, .m3F F M O R, .m2F F M Q R
]
private def sp9 : List (OrigSpec) := [
  .m3F F M Q R, .m2F F M R S, .m2T G I J K, .m2F G I J M, .m1F G I J O, .m1T G I K L, .m3T G I K L, .m1F G I L M,
  .m3F G I L M, .m1F G I L O, .m2T G I L O, .m1T G I M O, .m3T G I M O, .m3T G I Q R, .m1F G J K L, .m2T G J K L,
  .m3T G J K L, .m2F G J K M, .m3F G J K M, .m3T G J K M, .m2T G J K O, .m3T G J K O, .m2F G J K Q, .m3F G J K Q,
  .m3T G J K Q, .m3F G K Q R, .m3T G L M O, .m3T G L M R, .m2T G L O R, .m3F G M O Q, .m3T G O Q R, .m2T I J K L
]
private def sp10 : List (OrigSpec) := [
  .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O, .m3T I J K Q, .m3T I J K R, .m2T I J L M,
  .m1T I J L O, .m3T I J L O, .m1T I J L R, .m2F I K L M, .m2F I K L O, .m2F I K L Q, .m1T I K L R, .m1T I K M O,
  .m2F I K M O, .m3F I K M O, .m3T I K M O, .m3T I K O Q, .m2T I K Q R, .m3T I K Q R, .m1T I L M O, .m2T I L M O,
  .m3T I L M O, .m3F I L M Q, .m3T I L M Q, .m3T I L M R, .m1T I L O R, .m2T I L O R, .m3T I L O R, .m2T I L O S
]
private def sp11 : List (OrigSpec) := [
  .m3T I L O S, .m3T I L Q R, .m2T I L R S, .m3T I L R S, .m1T I M O R, .m1T I M Q R, .m3T I M Q R, .m2T I M R S,
  .m1T I O Q R, .m2T I O Q R, .m3T I O Q R, .m3T J K L Q, .m1T J K L R, .m1F J K M Q, .m1T J K M Q, .m2F J K M Q,
  .m3F J K M Q, .m3F J K Q R, .m2T J L M O, .m3T J L M O, .m1F J L M Q, .m2F J L M Q, .m3F J L M Q, .m2F J L O Q,
  .m1F J L Q R, .m3T J L Q R, .m1F J M O Q, .m2F J M O Q, .m3F J M O Q, .m3F J M Q R, .m2T J O Q R, .m2F K L M Q
]
private def sp12 : List (OrigSpec) := [
  .m2F K L O Q, .m3F K M O Q, .m2T K M O R, .m1F K M Q R, .m1T K M Q R, .m2F K M Q R, .m2T K M Q R, .m2T K M Q S,
  .m2T K M R S, .m3T K M R S, .m2F K M S T, .m2T K O Q R, .m3T K Q R S, .m2F K Q S T, .m2F K R S T, .m2T K R S T,
  .m3F K R S T, .m2T L M O Q, .m1T L M O R, .m2F L M O R, .m2T L M O R, .m3T L M O R, .m2T L M O S, .m2T L O Q R,
  .m3T L O Q R, .m2T L O R S, .m2F L Q R S, .m1F M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O R S, .m2F M Q R S
]
private def sp13 : List (OrigSpec) := [
  .m2T M Q R S, .m3F M Q R S, .m3T M Q R S, .m2T O Q R S, .m3T O Q R S, .m2T O Q S T, .m3T O R S T, .m2F Q R S T,
  .m3F Q R S T, .k5 A B D F G, .k5 A B D G I, .k5 A B D G O, .k5 A B D I L, .k5 A B D I M, .k5 A B D I O, .k5 A B D J L,
  .k5 A B D J O, .k5 A B D L O, .k5 A B D M O, .k5 A B E F G, .k5 A B E F L, .k5 A B E F M, .k5 A B E G I, .k5 A B E G J,
  .k5 A B E G L, .k5 A B E J L, .k5 A B E J O, .k5 A B E M Q, .k5 A B F G O, .k5 A B G I O, .k5 A B G J L, .k5 A B G L O
]
private def sp14 : List (OrigSpec) := [
  .k5 A B I L O, .k5 A B J K L, .k5 A D E F G, .k5 A D E F J, .k5 A D E F K, .k5 A D E F M, .k5 A D F G O, .k5 A D F J L,
  .k5 A D F K L, .k5 A D F L O, .k5 A D G I M, .k5 A D G I O, .k5 A D G I Q, .k5 A D G I R, .k5 A D G I S, .k5 A D G J L,
  .k5 A D G K L, .k5 A D G K O, .k5 A D G L M, .k5 A D G L O, .k5 A D I K L, .k5 A D I L O, .k5 A D I L R, .k5 A D I M O,
  .k5 A D I O R, .k5 A D J K L, .k5 A D J L O, .k5 A D J L R, .k5 A D J O R, .k5 A D L M O, .k5 A D L O R, .k5 A E F G O
]
private def sp15 : List (OrigSpec) := [
  .k5 A E F J L, .k5 A E F J M, .k5 A E F J O, .k5 A E F K L, .k5 A E F K M, .k5 A E F K O, .k5 A E F K Q, .k5 A E F L O,
  .k5 A E F M O, .k5 A E F M Q, .k5 A E F M R, .k5 A E G J L, .k5 A E G K L, .k5 A E G K O, .k5 A E J K L, .k5 A G J K L,
  .k5 A G L M O, .k5 A G L O S, .k5 A I J K L, .k5 A I L M O, .k5 A I O R S, .k5 A J L O R, .k5 B D F J L, .k5 B D F K L,
  .k5 B D G I M, .k5 B D G I O, .k5 B D G I Q, .k5 B D G I R, .k5 B D G I S, .k5 B D G J L, .k5 B D G J M, .k5 B D G K L
]
private def sp16 : List (OrigSpec) := [
  .k5 B D G L O, .k5 B D G O R, .k5 B D I K L, .k5 B D I K O, .k5 B D I L O, .k5 B D I L R, .k5 B D I M O, .k5 B D I O R,
  .k5 B D I R S, .k5 B D J K L, .k5 B D J L O, .k5 B D J L R, .k5 B D L M O, .k5 B D L O R, .k5 B D M O R, .k5 B E F G L,
  .k5 B E F I O, .k5 B E F J L, .k5 B E F K L, .k5 B E F M O, .k5 B E G I O, .k5 B E G J L, .k5 B E G K O, .k5 B E G L O,
  .k5 B E J K L, .k5 B E J L O, .k5 B E L M O, .k5 B F L M O, .k5 B G I M O, .k5 B G J K L, .k5 B G J L O, .k5 B G J L Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B G L M O, .k5 B I J K L, .k5 B I L R S, .k5 D E F G J, .k5 D E F G L, .k5 D E F G M, .k5 D E F G O, .k5 D E F G Q,
  .k5 D E F I O, .k5 D E F I R, .k5 D E F J L, .k5 D E F J M, .k5 D E F J O, .k5 D E F J Q, .k5 D E F K L, .k5 D E F K M,
  .k5 D E F K O, .k5 D E F K Q, .k5 D E F L O, .k5 D E F M O, .k5 D E F M Q, .k5 D E F M R, .k5 D E F M S, .k5 D E F Q R,
  .k5 D E F R S, .k5 D E G I O, .k5 D E G J L, .k5 D E G J M, .k5 D E G J O, .k5 D E G K L, .k5 D E G K M, .k5 D E G K O
]
private def sp18 : List (OrigSpec) := [
  .k5 D E G L O, .k5 D E G M O, .k5 D E G Q R, .k5 D E J K L, .k5 D E J L O, .k5 D E J M O, .k5 D E J M Q, .k5 D E J Q R,
  .k5 D E K L M, .k5 D E K L O, .k5 D E K M O, .k5 D E K M R, .k5 D E L M O, .k5 D E M Q R, .k5 D F I M O, .k5 D F I O R,
  .k5 D F I R S, .k5 D F J L O, .k5 D F J M O, .k5 D F J M Q, .k5 D F J M R, .k5 D F K Q R, .k5 D F L M O, .k5 D F L O R,
  .k5 D F L Q R, .k5 D F L R S, .k5 D F M Q R, .k5 D G I J K, .k5 D G I M O, .k5 D G I O R, .k5 D G I O S, .k5 D G I R S
]
private def sp19 : List (OrigSpec) := [
  .k5 D G J K L, .k5 D G J K O, .k5 D G J L O, .k5 D G J M O, .k5 D G K M O, .k5 D G K M R, .k5 D G L M O, .k5 D G L O R,
  .k5 D G M O R, .k5 D G O Q R, .k5 D G O R S, .k5 D G O S T, .k5 D I J K L, .k5 D I J K M, .k5 D I J K Q, .k5 D I K O R,
  .k5 D I L M O, .k5 D I L M Q, .k5 D I L O R, .k5 D I L O S, .k5 D I L Q R, .k5 D I L R S, .k5 D I M O R, .k5 D I O Q R,
  .k5 D I O R S, .k5 D I O S T, .k5 D J K L M, .k5 D J K L O, .k5 D J K L Q, .k5 D J K M O, .k5 D J K O R, .k5 D J K Q R
]
private def sp20 : List (OrigSpec) := [
  .k5 D J K R S, .k5 D J L M O, .k5 D J L O R, .k5 D J L R S, .k5 D L M Q R, .k5 D L M R S, .k5 D L O Q R, .k5 E G J K Q,
  .k5 E I J K L, .k5 F I J K L, .k5 F I J K M, .k5 F I J K Q, .k5 F J L M O, .k5 F J L M Q, .k5 F K M R S, .k5 F L M O R,
  .k5 F L M Q R, .k5 F M Q R S, .k5 G I J K L, .k5 G I J K Q, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G I O S T,
  .k5 G I R S T, .k5 G J K L M, .k5 G J K L O, .k5 G J K L Q, .k5 G J K L R, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R
]
private def sp21 : List (OrigSpec) := [
  .k5 G J K O R, .k5 G J K Q R, .k5 G J K Q S, .k5 G J K R S, .k5 G J L M O, .k5 G J L O R, .k5 G J L O S, .k5 G J L Q R,
  .k5 G J L Q S, .k5 G J L R S, .k5 G J M Q R, .k5 G J Q R S, .k5 G K M Q R, .k5 G L M O R, .k5 G L M O T, .k5 G L M Q R,
  .k5 G L M Q S, .k5 G L M R S, .k5 G L O Q R, .k5 G L O R S, .k5 G L O S T, .k5 G O Q R S, .k5 G O R S T, .k5 I J K L M,
  .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M T
]
private def sp22 : List (OrigSpec) := [
  .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T, .k5 I J K R S, .k5 I J K S T,
  .k5 I J L M O, .k5 I J L M Q, .k5 I J L M R, .k5 I J L O R, .k5 I J L O S, .k5 I J L Q R, .k5 I J L R S, .k5 I J M O R,
  .k5 I J M Q R, .k5 I J M R S, .k5 I J O Q R, .k5 I J O R S, .k5 I J Q R S, .k5 I J R S T, .k5 I K M O R, .k5 I K M Q R,
  .k5 I K M Q S, .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R, .k5 I K O R T, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T
]
private def sp23 : List (OrigSpec) := [
  .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M Q T, .k5 I L M R S,
  .k5 I L M S T, .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L R S T,
  .k5 I M O Q R, .k5 I M O R S, .k5 I M Q R S, .k5 I M Q R T, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R S, .k5 I O Q R T,
  .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 J L O Q R, .k5 J M O Q R, .k5 J M Q R S, .k5 J O Q R S, .k5 K M O Q R
]
private def sp24 : List (OrigSpec) := [
  .k5 K M O Q T, .k5 K M Q R S, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S,
  .k5 L M Q R S, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q S T, .k5 L O R S T, .k5 M O Q R S, .k5 M Q R S T, .k5 O Q R S T,
  .k6 A B D E I J, .k6 A B D E J K, .k6 A B D E J M, .k6 A B D E K M, .k6 A B D E K Q, .k6 A B D E K R, .k6 A B D E K S, .k6 A B D E K T,
  .k6 A B D E M Q, .k6 A B D E M S, .k6 A B D E M T, .k6 A B D E O Q, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E R S
]
private def sp25 : List (OrigSpec) := [
  .k6 A B D E R T, .k6 A B D E S T, .k6 A B D F J K, .k6 A B D F L Q, .k6 A B D F O Q, .k6 A B D J K M, .k6 A B D J K Q, .k6 A B D J K T,
  .k6 A B D J L M, .k6 A B E F G I, .k6 A B E F J K, .k6 A B E F K M, .k6 A B E F K Q, .k6 A B E F K R, .k6 A B E F K S, .k6 A B E F K T,
  .k6 A B E F M Q, .k6 A B E F M R, .k6 A B E F Q R, .k6 A B E F Q S, .k6 A B E F Q T, .k6 A B E F S T, .k6 A B E J K M, .k6 A B E J K Q,
  .k6 A B E J K R, .k6 A B E J K S, .k6 A B E J K T, .k6 A B E K M R, .k6 A B E K Q R, .k6 A B E K R S, .k6 A B E M O Q, .k6 A B E M Q R
]
private def sp26 : List (OrigSpec) := [
  .k6 A B E M Q S, .k6 A B E M R S, .k6 A B E Q R S, .k6 A B E Q S T, .k6 A B E R S T, .k6 A B F G I J, .k6 A B F J K M, .k6 A B F M O Q,
  .k6 A B F Q R S, .k6 A B F R S T, .k6 A B K L M Q, .k6 A B K L O Q, .k6 A B K L O R, .k6 A B K M O Q, .k6 A B K Q R S, .k6 A B K R S T,
  .k6 A B M Q R S, .k6 A B M R S T, .k6 A D E J K M, .k6 A D E J K R, .k6 A D E J K S, .k6 A D E J M Q, .k6 A D E K M T, .k6 A D E K Q T,
  .k6 A D E K R S, .k6 A D E M O Q, .k6 A D E M Q S, .k6 A D E Q R S, .k6 A D E Q R T, .k6 A D E R S T, .k6 A D F G I J, .k6 A D F J K M
]
private def sp27 : List (OrigSpec) := [
  .k6 A D F J K Q, .k6 A D F J K R, .k6 A D F J L O, .k6 A D F K O Q, .k6 A D F K Q R, .k6 A D F L O Q, .k6 A D F M O Q, .k6 A D G J K Q,
  .k6 A D G J K R, .k6 A D J K M Q, .k6 A D J L M Q, .k6 A E F G I L, .k6 A E F J K M, .k6 A E F J K O, .k6 A E F J K Q, .k6 A E F J K R,
  .k6 A E F J K S, .k6 A E F J K T, .k6 A E F J L M, .k6 A E F J L O, .k6 A E F J M Q, .k6 A E F J Q R, .k6 A E F J R S, .k6 A E F K L M,
  .k6 A E F K M O, .k6 A E F K M Q, .k6 A E F K M R, .k6 A E F K M S, .k6 A E F K M T, .k6 A E F K O Q, .k6 A E F K Q R, .k6 A E F K Q S
]
private def sp28 : List (OrigSpec) := [
  .k6 A E F K Q T, .k6 A E F K R S, .k6 A E F K S T, .k6 A E F L M Q, .k6 A E F L M R, .k6 A E F L O Q, .k6 A E F L O R, .k6 A E F M O Q,
  .k6 A E F M O R, .k6 A E F M Q R, .k6 A E F M Q S, .k6 A E F M Q T, .k6 A E F M R S, .k6 A E F O R S, .k6 A E F Q R S, .k6 A E F Q R T,
  .k6 A E F Q S T, .k6 A E F R S T, .k6 A E J L M Q, .k6 A E J L O Q, .k6 A E K L O Q, .k6 A E K M O Q, .k6 A E K Q R S, .k6 A E K Q S T,
  .k6 A E K R S T, .k6 A E M Q R S, .k6 A E M R S T, .k6 A E O R S T, .k6 A E Q R S T, .k6 A F G I L O, .k6 A F J K M O, .k6 A F J K Q R
]
private def sp29 : List (OrigSpec) := [
  .k6 A F J L M Q, .k6 A F J M O Q, .k6 A F K L O Q, .k6 A F K M O Q, .k6 A F K M O R, .k6 A F M O R S, .k6 A F M Q R S, .k6 A F M R S T,
  .k6 A F Q R S T, .k6 A K M O R S, .k6 A K M Q R S, .k6 A K M R S T, .k6 A K Q R S T, .k6 A M Q R S T, .k6 B D E J K M, .k6 B D E J K Q,
  .k6 B D E J K T, .k6 B D E J L M, .k6 B D E J Q R, .k6 B D E K Q R, .k6 B D E L Q R, .k6 B D E M Q R, .k6 B D E M S T, .k6 B D E Q R S,
  .k6 B D E R S T, .k6 B D F G I L, .k6 B D F J K M, .k6 B D F J K Q, .k6 B D F J K R, .k6 B D F J K S, .k6 B D F J K T, .k6 B D F J R S
]
private def sp30 : List (OrigSpec) := [
  .k6 B D F K Q R, .k6 B D F L M Q, .k6 B D F M R S, .k6 B D G J K M, .k6 B D G J K Q, .k6 B D G J K R, .k6 B D G J K S, .k6 B D G J L M,
  .k6 B D G L O Q, .k6 B D J K M Q, .k6 B D J K M T, .k6 B D J K O Q, .k6 B D J K Q R, .k6 B D J L M Q, .k6 B D M Q R S, .k6 B D M R S T,
  .k6 B E F G I L, .k6 B E F J K M, .k6 B E F J K Q, .k6 B E F J K R, .k6 B E F J K S, .k6 B E F J K T, .k6 B E F J L M, .k6 B E F J Q R,
  .k6 B E F J R S, .k6 B E F K M Q, .k6 B E F K M R, .k6 B E F K M S, .k6 B E F K M T, .k6 B E F K Q R, .k6 B E F K Q S, .k6 B E F K Q T
]
private def sp31 : List (OrigSpec) := [
  .k6 B E F K R S, .k6 B E F K R T, .k6 B E F K S T, .k6 B E F L M Q, .k6 B E F L M R, .k6 B E F M O Q, .k6 B E F M O S, .k6 B E F M Q R,
  .k6 B E F M Q S, .k6 B E F M Q T, .k6 B E F M R S, .k6 B E F Q R S, .k6 B E F Q R T, .k6 B E F Q S T, .k6 B E F R S T, .k6 B E J K M S,
  .k6 B E J K Q R, .k6 B E J K R S, .k6 B E J L M Q, .k6 B E J L M R, .k6 B E J L M S, .k6 B E J L O R, .k6 B E K L M Q, .k6 B E K L O Q,
  .k6 B E K L O R, .k6 B E K M Q R, .k6 B E K Q R S, .k6 B E K R S T, .k6 B E M Q R S, .k6 B E M R S T, .k6 B E Q R S T, .k6 B F G I L M
]
private def sp32 : List (OrigSpec) := [
  .k6 B F G J K Q, .k6 B F J L O Q, .k6 B F K L O Q, .k6 B F K M O Q, .k6 B F K M O R, .k6 B F K O R S, .k6 B F K Q R S, .k6 B F K R S T,
  .k6 B F M O R S, .k6 B F M Q R S, .k6 B F M R S T, .k6 B F Q R S T, .k6 B J K M Q R, .k6 B J K M Q S, .k6 B J M Q R S, .k6 B K M O R S,
  .k6 B K M Q R S, .k6 B K M R S T, .k6 B K O R S T, .k6 B K Q R S T, .k6 B M Q R S T, .k6 D F G I L M, .k6 D F G I L O, .k6 D F G I O Q,
  .k6 D F G J K Q, .k6 D F G J K R, .k6 D F J K O Q, .k6 D F J K R T, .k6 D F J M O Q, .k6 D F M Q R S, .k6 D G I L M Q, .k6 D G J K M O
]
private def sp33 : List (OrigSpec) := [
  .k6 D G J K Q T, .k6 D J K M O Q, .k6 D J K M Q R, .k6 D J K M R S, .k6 D J K Q R S, .k6 D K M Q R S, .k6 D K Q R S T, .k6 E F G I K M,
  .k6 E F G I L M, .k6 E F G I L O, .k6 E F G I L S, .k6 E F G I M Q, .k6 E F G I O Q, .k6 E F G I O R, .k6 E F G J K M, .k6 E F G J K R,
  .k6 E F G J L R, .k6 E F G L M Q, .k6 E F G L M R, .k6 E F J K M O, .k6 E F J K M Q, .k6 E F J K M R, .k6 E F J K M S, .k6 E F J K M T,
  .k6 E F J K O Q, .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J K Q T, .k6 E F J K R S, .k6 E F J K S T, .k6 E F J L M Q, .k6 E F J L M R
]
private def sp34 : List (OrigSpec) := [
  .k6 E F J L O Q, .k6 E F J L O R, .k6 E F J L Q R, .k6 E F J M O Q, .k6 E F J M Q R, .k6 E F K L M Q, .k6 E F K L O Q, .k6 E F K L O R,
  .k6 E F K L O S, .k6 E F K M O Q, .k6 E F K M Q R, .k6 E F K O R S, .k6 E F K Q R S, .k6 E F K Q S T, .k6 E F K R S T, .k6 E F L M Q R,
  .k6 E F L M R S, .k6 E F M O Q S, .k6 E F M O Q T, .k6 E F M O R S, .k6 E F M Q R S, .k6 E F M Q R T, .k6 E F M Q S T, .k6 E F M R S T,
  .k6 E F O R S T, .k6 E F Q R S T, .k6 E G I Q R S, .k6 E G J K M Q, .k6 E G J K M R, .k6 E G J K M S, .k6 E G J K M T, .k6 E G J K O Q
]
private def sp35 : List (OrigSpec) := [
  .k6 E G J K Q R, .k6 E G J K Q S, .k6 E G J K Q T, .k6 E G J K R S, .k6 E G K M O Q, .k6 E J K M O Q, .k6 E J K M O R, .k6 E J K M Q S,
  .k6 E J K M Q T, .k6 E J K O R S, .k6 E J K Q R T, .k6 E J K Q S T, .k6 E J L M Q R, .k6 E J L M Q S, .k6 E J L O R S, .k6 E J M O Q S,
  .k6 E J M Q R S, .k6 E K L M Q R, .k6 E K L O R S, .k6 E K L Q R S, .k6 E K L R S T, .k6 E K M O R S, .k6 E K M Q R S, .k6 E K M R S T,
  .k6 E K Q R S T, .k6 E M Q R S T, .k6 F G I K M O, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M T, .k6 F G I K O Q, .k6 F G I K Q R
]
private def sp36 : List (OrigSpec) := [
  .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I L M S, .k6 F G I L O Q, .k6 F G I L O R, .k6 F G I L O S, .k6 F G I M O Q, .k6 F G I O R S,
  .k6 F G I Q R S, .k6 F G I R S T, .k6 F G J K M Q, .k6 F G J K M R, .k6 F G J K M S, .k6 F G J K M T, .k6 F G J K O Q, .k6 F G J K Q R,
  .k6 F G J K Q S, .k6 F G J K Q T, .k6 F G J L M Q, .k6 F G J L M R, .k6 F G J L O Q, .k6 F G J L R S, .k6 F G J M O Q, .k6 F G K L M Q,
  .k6 F G K L O Q, .k6 F G K M O Q, .k6 F G K O R S, .k6 F G K Q R S, .k6 F G K R S T, .k6 F G L M Q R, .k6 F G L M Q S, .k6 F G L M R S
]
private def sp37 : List (OrigSpec) := [
  .k6 F G L O R S, .k6 F G M O R S, .k6 F G M Q R S, .k6 F G Q R S T, .k6 F I K M O Q, .k6 F J K M O Q, .k6 F J K M O R, .k6 F J K M R S,
  .k6 F J K O R S, .k6 F J K Q R S, .k6 F J K Q R T, .k6 F J K Q S T, .k6 F J K R S T, .k6 F J L M Q R, .k6 F J L M Q S, .k6 F J L M R S,
  .k6 F J L O Q S, .k6 F J L O Q T, .k6 F J L O R S, .k6 F J L R S T, .k6 F J M O Q T, .k6 F J M O R S, .k6 F J M Q R S, .k6 F J M Q S T,
  .k6 F J M R S T, .k6 F J O R S T, .k6 F J Q R S T, .k6 F K L O R S, .k6 F K L Q R S, .k6 F K L R S T, .k6 F K M O Q S, .k6 F K M O R S
]
private def sp38 : List (OrigSpec) := [
  .k6 F K M O S T, .k6 F K M Q R S, .k6 F K M R S T, .k6 F K O R S T, .k6 F K Q R S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 J K Q R S T,
  .k6 J L M R S T, .k6 J L Q R S T, .k6 K L M Q R S, .k6 K L M Q S T, .k6 K L O R S T, .k6 K L Q R S T, .k6 K M O R S T, .k6 K M Q R S T,
  .j44 A G E F B D, .j44 A J B D E F, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E E F, .j44 A J B F D G, .j44 A J B F D I, .j44 A J D F B G,
  .j44 A J E F B D, .j44 A J E F B I, .j44 A J E F D G, .j44 A J E F D I, .j44 A J E G B D, .j35 A J E B D G, .j35 A J E F G I, .j35 A J F B D G
]
private def sp39 : List (OrigSpec) := [
  .j35 A J F B D I, .j44 A K E F B D, .j44 A K E F B E, .j44 A K E F D G, .j35 A K B D E J, .j35 A K B E F J, .j35 A K E B D F, .j35 A K E B D G,
  .j35 A K E B D J, .j35 A K E B F J, .j35 A K E D F J, .j35 A K E D G J, .j35 A K E E F J, .j35 A K E F G I, .j35 A K F B E G, .j35 A K F B E J,
  .j35 A K F E G J, .j44 A L B E D G, .j44 A L B F D G, .j44 A L B K D G, .j44 A L D F B G, .j44 A L E F B D, .j44 A L E F D G, .j44 A L E G B D,
  .j44 A L E J B D, .j44 A L E K B D, .j44 A L E K D G, .j44 A L F J B D, .j35 A L K B D F, .j35 A L K B D I, .j35 A L K D F I, .j35 A L K E F I
]
private def sp40 : List (OrigSpec) := [
  .j35 A L K F G I, .j44 A M B D I J, .j44 A M E F B D, .j44 A M E F D J, .j44 A M E F G L, .j44 A M E F I J, .j44 A M E F J L, .j44 A M E G B D,
  .j35 A M B E F K, .j35 A M E B D F, .j35 A M E B D J, .j35 A M E B F K, .j35 A M E D F J, .j35 A M E D F K, .j35 A M E F J K, .j35 A M F B E G,
  .j35 A M F B E K, .j35 A M F E G K, .j35 A M F E J K, .j35 A M K B D E, .j35 A M K B D F, .j35 A M K B E F, .j35 A M K B E J, .j35 A M K D J L,
  .j35 A M K E F I, .j35 A M K E F J, .j35 A M K E F L, .j44 A Q E F I K, .j44 A Q E F I O, .j35 A Q E B D F, .j35 A Q E F J K, .j35 A Q E G J K
]
private def sp41 : List (OrigSpec) := [
  .j35 A Q F B E G, .j35 A Q F E G K, .j35 A Q F E J K, .j35 A Q K B D E, .j35 A Q K B D J, .j35 A Q K D F L, .j35 A Q K E F J, .j35 A Q K E F M,
  .j35 A Q M B D E, .j35 A Q M B E F, .j35 A Q M E F K, .j44 B J D F G I, .j44 B J E F D G, .j44 B J E F D I, .j44 B J E G D I, .j35 B J E D G I,
  .j44 B K E F D G, .j44 B K E F D J, .j35 B K E D F J, .j35 B K E D G I, .j35 B K E D G J, .j35 B K E E F J, .j35 B K E F G I, .j35 B K F D G J,
  .j35 B K F E G J, .j44 B L D J G I, .j44 B L E F D G, .j44 B L E F D I, .j44 B L E G D I, .j44 B L E J D G, .j44 B L E J D I, .j44 B L E J G I
]
private def sp42 : List (OrigSpec) := [
  .j44 B L E K D G, .j44 B L E K D I, .j44 B L F J D G, .j44 B L F J D I, .j44 B L F K D I, .j35 B L E D G I, .j35 B L K D F I, .j35 B L K D G I,
  .j35 B L K E F I, .j35 B L K F G I, .j44 B M D F G J, .j44 B M D F I J, .j44 B M D G I J, .j44 B M D J I L, .j44 B M D J J L, .j44 B M D K I L,
  .j44 B M E F D L, .j44 B M E F G L, .j44 B M E F K L, .j44 B M E G D I, .j44 B M E J D L, .j44 B M E K D I, .j35 B M E D F K, .j35 B M E D G J,
  .j35 B M E D G K, .j35 B M E D G L, .j35 B M E D I J, .j35 B M E F J K, .j35 B M E G J K, .j35 B M F D G J, .j35 B M F D I L, .j35 B M F D J K
]
private def sp43 : List (OrigSpec) := [
  .j35 B M F E G K, .j35 B M F E J K, .j35 B M F E J L, .j35 B M K D F J, .j35 B M K D F L, .j35 B M K D G L, .j35 B M K E F J, .j35 B M K E F L,
  .j35 B M K E J L, .j35 B M K F J K, .j35 B Q E D J K, .j35 B Q E D M O, .j35 B Q E F J K, .j35 B Q E F L M, .j35 B Q E G L M, .j35 B Q E J L M,
  .j35 B Q F D G J, .j35 B Q F D M O, .j35 B Q F E G K, .j35 B Q F E J K, .j35 B Q F E L M, .j35 B Q K D E J, .j35 B Q K D F J, .j35 B Q K D F L,
  .j35 B Q K D L M, .j35 B Q K E F J, .j35 B Q K E F M, .j35 B Q K E L M, .j35 B Q K K L M, .j35 B Q M D J K, .j35 B Q M E F K, .j35 B Q M E J L
]
private def sp44 : List (OrigSpec) := [
  .j35 B R E D J K, .j35 B R E F J K, .j35 B R E F J Q, .j35 B R E F K Q, .j35 B R E F L M, .j35 B R E G L M, .j35 B R F E L M, .j35 B R K D F L,
  .j35 B R K E F M, .j35 B R K E L M, .j35 B R M E J L, .j44 D J E F G I, .j35 D J E F G I, .j44 D K E F F J, .j44 D K E F G I, .j44 D K E F G J,
  .j35 D K E F G I, .j44 D L E F G I, .j44 D L E F G J, .j44 D L E J G I, .j44 D L E K G I, .j44 D L F J G I, .j44 D L F K G I, .j44 D L J K G I,
  .j35 D L G F G I, .j35 D L J F G I, .j35 D L K F G I, .j44 D M E F G J, .j44 D M E F G K, .j44 D M E F G L, .j44 D M E F I J, .j44 D M E F I K
]
private def sp45 : List (OrigSpec) := [
  .j44 D M E F I L, .j44 D M E F J K, .j44 D M E F J L, .j44 D M E F K L, .j44 D M E K F J, .j44 D M E K F L, .j44 D M E K J L, .j44 D M F K G L,
  .j44 D M F K J L, .j44 D M G J I L, .j44 D M G K I L, .j35 D M E F G I, .j35 D M E F J K, .j35 D M E F J L, .j35 D M E G I J, .j35 D M E G I K,
  .j35 D M E G I L, .j35 D M E G J K, .j35 D M E G J L, .j44 D O E F I L, .j44 D O E M J L, .j44 D O F M I L, .j44 D O J M I L, .j35 D O E G J K,
  .j44 D Q E F G J, .j44 D Q E F G K, .j44 D Q E F I K, .j44 D Q E F I L, .j44 D Q E F I M, .j44 D Q E F I O, .j44 D Q E F J K, .j44 D Q E F J L
]
private def sp46 : List (OrigSpec) := [
  .j44 D Q E F L M, .j44 D Q E F L O, .j44 D Q E F M O, .j44 D Q E K L M, .j44 D Q E K L O, .j44 D Q E M I O, .j44 D Q E M J L, .j44 D Q E M J O,
  .j44 D Q E M L O, .j44 D Q F J I O, .j44 D Q F K L O, .j44 D Q F L G O, .j44 D Q F M L O, .j44 D Q G K I M, .j44 D Q G K I O, .j44 D Q J K I M,
  .j44 D Q J K I O, .j44 D Q L M I O, .j35 D Q E F J K, .j35 D Q E F J M, .j35 D Q E F L M, .j35 D Q E F M O, .j35 D Q E G I O, .j35 D Q E G J K,
  .j35 D Q E G M O, .j35 D Q E J K M, .j35 D Q E J K O, .j35 D Q E J L M, .j35 D Q E J M O, .j35 D Q E K M O, .j35 D Q K G L M, .j35 D Q K J L O
]
private def sp47 : List (OrigSpec) := [
  .j44 D R E F G L, .j44 D R E F J L, .j44 D R E F L M, .j44 D R E K L M, .j44 D R E M J L, .j44 D R E O J K, .j44 D R E Q J L, .j44 D R E Q L M,
  .j44 D R F J I O, .j44 D R F O J K, .j44 D R F Q J K, .j44 D R F Q L M, .j44 D R J K I O, .j44 D R J K L M, .j44 D R J L I O, .j44 D R M O I L,
  .j35 D R E F J K, .j35 D R E F L M, .j35 D R E G I O, .j35 D R E G J K, .j35 D R E G J L, .j35 D R E G L M, .j35 D R E J K M, .j35 D R E J K Q,
  .j35 D R E J L M, .j35 D R E J L Q, .j35 D R E K M O, .j35 D S E J K M, .j35 D S E J K Q, .j35 D S E J K R, .j35 D S E L M Q, .j35 E J F F G I
]
private def sp48 : List (OrigSpec) := [
  .j44 E L J K G I, .j35 E L F F G I, .j35 E L J F G I, .j35 E L K F G I, .j35 E M F F J K, .j35 E M F F J L, .j35 E M F G I L, .j35 E M F G J K,
  .j35 E M F G J L, .j35 E M J F J K, .j35 E M K F G I, .j35 E M K F J K, .j35 E M K F J L, .j44 E O J M F I, .j35 E Q F F J K, .j35 E Q F F K O,
  .j35 E Q F F L O, .j35 E Q F G J K, .j35 E Q F G J M, .j35 E Q F G J O, .j35 E Q F G L M, .j35 E Q F G M O, .j35 E Q F J K M, .j35 E Q F J K O,
  .j35 E Q F J L M, .j35 E Q F J L O, .j35 E Q F J M O, .j35 E Q F K L O, .j35 E Q F K M O, .j35 E Q J F I M, .j35 E Q K F J K, .j35 E Q K F J M
]
private def sp49 : List (OrigSpec) := [
  .j35 E Q K F J O, .j35 E Q K F L M, .j35 E Q K F L O, .j35 E Q K G I M, .j35 E Q K G L M, .j35 E Q K J L M, .j35 E Q K J L O, .j35 E Q K K L M,
  .j35 E Q M F J K, .j35 E Q M F J L, .j35 E Q M F K O, .j35 E Q M F L O, .j35 E Q M F M O, .j35 E Q M G J L, .j35 E Q M J L O, .j35 E Q M K L O,
  .j35 E Q O F M O, .j44 E R J M F L, .j44 E R J Q F I, .j44 E R K M F K, .j44 E R K M J O, .j35 E R F G J M, .j35 E R F G L M, .j35 E R F J K M,
  .j35 E R F J K Q, .j35 E R F J L M, .j35 E R F J L O, .j35 E R F K L O, .j35 E R K F J K, .j35 E R K F J L, .j35 E R K F K Q, .j35 E R K F L M
]
private def sp50 : List (OrigSpec) := [
  .j35 E R K F L Q, .j35 E R K G L M, .j35 E R K J L O, .j35 E R K J L Q, .j35 E R M F J K, .j35 E R M F J L, .j35 E R M F J Q, .j35 E R M J L Q,
  .j35 E R M K L O, .j35 E R O F J K, .j35 E R Q F J K, .j35 E R Q F J L, .j35 E R Q F K Q, .j35 E R Q F L M, .j35 E R Q F M O, .j35 E R Q F M Q,
  .j35 E R Q J L M, .j35 E R Q J L O, .j35 E R Q K L O, .j44 E S Q R K Q, .j35 E S F J K R, .j35 E S F J M R, .j35 E S K F J K, .j35 E S K J L R,
  .j35 E S K M Q R, .j35 E S M F J K, .j35 E S M F J R, .j35 E S M J K M, .j35 E S M K Q R, .j35 E S Q F K M, .j35 E S Q F M Q, .j35 E S Q F M R
]
private def sp51 : List (OrigSpec) := [
  .j35 E S Q F Q R, .j35 E S Q J K M, .j35 E S Q K Q R, .j35 E S Q M O R, .j35 E S R F K Q, .j35 E S R F M Q, .j35 E S R G I L, .j35 E S R J L O,
  .j35 E S R K L O, .j35 E S R K M O, .j35 E S R K Q R, .j35 E T K F J K, .j35 E T K F K S, .j35 E T K Q R S, .j35 E T M F K M, .j35 E T M Q R S,
  .j35 E T Q F K M, .j35 E T Q F M O, .j35 E T Q F M Q, .j35 E T Q F M S, .j35 E T Q J K M, .j35 E T Q K Q S, .j35 E T Q K R S, .j35 E T Q M R S,
  .j35 E T Q O R S, .j35 E T R F M R, .j35 E T R F R S, .j35 E T R J K Q, .j35 E T S F K S, .j35 E T S F M Q, .j35 E T S F Q R, .j35 E T S K Q R
]
private def sp52 : List (OrigSpec) := [
  .j35 E T S M Q R, .j44 F L G K G I, .j35 F M J G I L, .j35 F M J G J L, .j35 F M K G I L, .j35 F M K G J L, .j35 F M K G K L, .j35 F M L G I L,
  .j35 F M L G J K, .j44 F O J L G I, .j44 F O J M G I, .j44 F O K M G I, .j44 F O K M J L, .j44 F O L M G I, .j35 F O J G I L, .j35 F O K G I L,
  .j35 F O M G I J, .j35 F O M G I L, .j35 F O M G J K, .j35 F O M G J L, .j44 F Q J L G O, .j44 F Q J M G O, .j44 F Q J M I O, .j44 F Q K M G I,
  .j44 F Q K M J O, .j44 F Q L M G O, .j44 F Q L M I O, .j35 F Q J G I O, .j35 F Q J G L M, .j35 F Q K G I L, .j35 F Q K G I M, .j35 F Q K G I O
]
private def sp53 : List (OrigSpec) := [
  .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q K J K M, .j35 F Q K J L M, .j35 F Q K J L O, .j35 F Q M G I K, .j35 F Q M G I L, .j35 F Q M G I O,
  .j35 F Q M G J K, .j35 F Q M G J L, .j35 F Q M G L O, .j35 F Q M I M O, .j35 F Q M J K O, .j35 F Q M J L O, .j35 F Q M K L O, .j35 F Q M K M O,
  .j44 F R J L G O, .j44 F R J M G I, .j44 F R J M L O, .j44 F R J M M O, .j44 F R J Q G I, .j44 F R J Q I O, .j44 F R J Q L O, .j44 F R K M J L,
  .j44 F R K M J O, .j44 F R K Q J O, .j44 F R K Q L O, .j44 F R K Q M O, .j44 F R L M G O, .j44 F R L O G I, .j44 F R L Q G I, .j44 F R L Q G O
]
private def sp54 : List (OrigSpec) := [
  .j44 F R M O G I, .j44 F R M O K L, .j44 F R M Q G I, .j44 F R M Q I O, .j44 F R M Q J L, .j44 F R M Q J O, .j44 F R M Q L O, .j44 F R O Q G I,
  .j35 F R J G I M, .j35 F R J G I O, .j35 F R K G I M, .j35 F R K G I O, .j35 F R K G L M, .j35 F R K G L O, .j35 F R K J K Q, .j35 F R K J L M,
  .j35 F R K J L O, .j35 F R M G I L, .j35 F R M G I O, .j35 F R M G J L, .j35 F R M G L O, .j35 F R M J K Q, .j35 F R M J L M, .j35 F R M J L O,
  .j35 F R M K L O, .j35 F R M K M O, .j35 F R M K M Q, .j35 F R O G J K, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G I O, .j35 F R Q G J K
]
private def sp55 : List (OrigSpec) := [
  .j35 F R Q G J L, .j35 F R Q G J M, .j35 F R Q G L M, .j35 F R Q G L O, .j35 F R Q J K M, .j35 F R Q J K Q, .j35 F R Q J L M, .j35 F R Q J L O,
  .j35 F R Q J M O, .j35 F R Q K L M, .j35 F R Q K L O, .j35 F R Q K M O, .j44 F S L Q I R, .j44 F S L R I O, .j44 F S M O G I, .j44 F S M R G O,
  .j44 F S M R I O, .j44 F S M R K L, .j44 F S Q R M O, .j35 F S K J K M, .j35 F S K J O R, .j35 F S K L O R, .j35 F S K M O R, .j35 F S K M Q R,
  .j35 F S M J L R, .j35 F S M K L O, .j35 F S M K L R, .j35 F S Q K L R, .j35 F S Q K M R, .j35 F S Q K Q R, .j35 F S Q M O R, .j35 F S R G I L
]
private def sp56 : List (OrigSpec) := [
  .j35 F S R G L O, .j35 F S R J K Q, .j35 F S R J L O, .j35 F S R K L O, .j35 F S R K M O, .j35 F T K M R S, .j35 F T Q M R S, .j35 F T S K M O,
  .j35 F T S M O R, .j44 G M J K I L, .j44 G O J K I L, .j44 G O J M I L, .j44 G O K M I L, .j44 G Q J K I L, .j44 G Q J K I M, .j44 G Q J K I O,
  .j44 G Q J K L M, .j44 G Q J K L O, .j44 G Q J L I O, .j44 G Q J M I L, .j44 G Q J M I O, .j44 G Q J M L O, .j44 G Q K M I O, .j44 G Q K M J L,
  .j44 G Q L M I O, .j44 G R J K I M, .j44 G R J K I O, .j44 G R J K L O, .j44 G R J M L O, .j44 G R J O I L, .j44 G R J Q I O, .j44 G R J Q L M
]
private def sp57 : List (OrigSpec) := [
  .j44 G R K Q I O, .j44 G R K Q L O, .j44 G R L M I O, .j44 G R M O I L, .j44 G R M O J L, .j44 G S J K I M, .j44 G S L R I O, .j44 I Q J K L M,
  .j44 I S J K O R, .j44 I T J K O S, .j44 I T J K R S, .j35 J R K L M Q, .j35 J S K L M Q, .j35 J S K L M R, .j35 J S K L O R, .j35 J S K L Q R,
  .j35 J S K M O R, .j35 J S K M Q R, .j44 J T R S M O, .j35 J T K L Q R, .j35 J T K L Q S, .j35 J T K L R S, .j35 J T K M R S, .j35 J T K Q R S,
  .j44 K R M Q L O, .j44 K R O Q L O, .j44 K R O Q M O, .j44 K R O Q M Q, .j35 K R Q L M Q, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O
]
private def sp58 : List (OrigSpec) := [
  .j44 K S O Q L R, .j44 K S Q R L O, .j44 K S Q R M O, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L M Q, .j35 K S Q L O R, .j35 K S Q M O R,
  .j35 K S R L M Q, .j44 K T M O R S, .j44 K T M Q O R, .j44 K T M R O S, .j44 K T M S Q R, .j44 K T O Q R S, .j44 K T Q R M O, .j44 K T Q R O S,
  .j44 K T Q S O R, .j44 K T R S M O, .j35 K T M L R S, .j35 K T M O R S, .j35 K T M Q R S, .j35 K T Q L R S, .j35 K T Q M O S, .j35 K T Q M R S,
  .j35 K T Q O R S, .j35 K T R M O S, .j35 K T S L Q R, .j35 K T S M O R, .j35 K T S M Q R, .j35 K T S Q R S, .j44 L S M Q O R, .j44 L T O Q R S
]
private def sp59 : List (OrigSpec) := [
  .j44 M T Q R O S, .j44 M T Q S O R, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55))) (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q T,N M O R,P F J M,P F M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k D J K,k A A F,k E B D,k F G S,k F Q A,k G M M,k D R O]), ([P I L R,P E G J,P R S T,P Q R S,P J O Q,N J O R],[k A A G,k A A O,k I S L,k J D L,k F I G,k I B T]),
  ([N I J M,P O R S,P R S T,P F M O,P I L M,P J K O,N L R S,P Q R S,N J O R,N D E G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F R B,k D L G,k D L S,k A A F,k B K M,k I K S,k B M K,k D R O,k A S S,k E B D,k D R Q,k F D K,k F F T,k F M D,k B K J,k A I E,k G L J,k D F J,k D G E,k J J A,k A R R,k D D S,k D K B,k G M Q,k G O G,k E L E,k E T B,k G E K,k B O I,k E D J,k F S F,k G Q E,k D B G,k G G L,k J B G,k G S K,k F D R,k E D M,k I J R,k I K F,k J G G,k G T B,k D M T]), ([P J K R,N E O R,N A E F,P E O Q,N D G I,N B E F,N F O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k D I J,k I G G,k A S T,k I S J,k D I Q,k G E K,k B O I,k E D J,k F S F,k G T B,k D B G]),
  ([P K R S,P J K O,N D G I,P F M O,P E F M,N O Q T,P R S T,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k J G L,k E A Q,k J G G,k D I J,k F F F,k E L E,k E T B,k I J R,k A S T,k F L M,k D I Q,k G E K,k B O I,k E D M,k F S F,k G S I,k D B G]), ([P O R S,P I L M,P F M O,P R S T,N E F G,N D E G,N L O Q,P F K O,P F J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F R B,k F Q T,k F Q G,k B F Q,k D J K,k D L S,k A A F,k B Q S,k D D T,k E B I,k B E F,k I K S,k D Q R,k B F O,k E B D,k J I T,k B E D,k B D K,k F L D,k J I O,k B D J,k D K D,k J J B,k A L J,k B D T,k B F R,k G M M,k F K I,k A Q B,k E L E,k E T B,k I E Q,k A Q A,k F I F,k B O T,k E I G,k E F M,k G O M,k J J E,k D R D,k I S J,k J J D,k D D L,k D I Q,k E M J,k I K F,k G I E,k A D S,k B O I,k E D M,k G B I,k G S B,k D B G,k G G I,k G T G,k E E A]),
  ([P D J K,P I L O,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k D D R,k D L G,k D L S,k A A F,k F D D,k F E G,k F K T,k F L B,k I L M,k I L O,k I L R,k A S S,k B I F,k E B D,k A I A,k B Q S,k E B I,k I K S,k I L A,k B D K,k J J F,k B B F,k B M G,k E B E,k F R A,k B D M,k D Q T,k G Q M,k F I G,k I S L,k I T F,k I T J,k D K B,k J B J,k D Q K,k J B K,k G M Q,k G O T,k I S R,k I T A,k E T B,k F I E,k I G M,k A Q A,k B O T,k B L G,k D R R,k E I J,k E M K,k E I G,k E F M,k B L F,k G S B,k G O M,k D R D,k G G J,k G T I,k I S O,k G D L,k A K O,k B O I,k G I F]), ([P E F M,P D G J,P B D G,P I L O,P R S T],[k A A G,k A A M,k A A O,k A A F,k F E G,k I L R,k B I F,k E B D,k A Q B,k I K S,k E T B,k A Q A,k B O T,k G E K,k E F M,k F F T,k G I E,k J B J]),
  ([N G J K,P B D G,P R S T,P I L O],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J G,k D I Q,k A A F,k F D D,k F E G,k F K T,k I L M,k I L O,k I L R,k A J L,k J J I,k B I F,k E B D,k A I A,k E B I,k A J M,k G M J,k I K S,k J B G,k J J F,k A I E,k J B J,k A M S,k E B E,k D F T,k G E K,k I T F,k A R A,k E T J,k I D I]), ([N D I K,N A F Q,P E G Q,N E G J,N B E J],[k A A A,k A A B,k B F Q,k D J K,k B F O,k B S A,k D A S,k F R T,k G E M,k G D Q]),
  ([N E F M,P G J K,N D J K,N D E G,N M Q R,P E G Q,P J K Q,P Q R S,P R S T,N L R S,P I L M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A K M,k B F E,k B D S,k D B G,k D J K,k D L G,k A A F,k G M Q,k A K Q,k B F D,k A T B,k A S S,k E B D,k D K B,k A I O,k I S L,k D F T,k E O F,k F B J,k F I G,k G J T,k I B R,k J J K,k G M O,k D S E,k F L I,k D K L,k F M G,k D F M,k G D R,k G J S,k F S K,k G E M,k B O K]), ([P G J K,N D E G,P M O R,P Q R S,P R S T,P F M R,P F M Q,N D J K,P E G Q,N L R S,P I L M],[k A A A,k A A B,k A A G,k A A O,k F R D,k A L R,k D L G,k I L A,k D K T,k A S S,k B B F,k F R A,k D K O,k J J L,k A Q F,k F I E,k F I G,k I S O,k I S Q,k I T J,k D K Q,k D F I,k D K L,k B L F,k F I L]),
  ([P I L O,P R S T],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J G,k A A F,k F D D,k F E G,k F K T,k F L B,k I L M,k I L O,k I L R,k A J L,k B S G,k D B G,k G M E,k B I F,k E B D,k A I A,k D E E,k E B I,k A J M,k I K S,k B D K,k J J F,k F M T,k A B Q,k A I E,k F R D,k B M G,k E B E,k D F S,k E J D,k D F T,k B D M,k A I K,k J J M,k D G L,k B E Q,k J B G,k J J J,k B E O,k F J B,k A F B,k B O I,k D A J,k D A O,k J B K,k F L G,k G M K,k D B F,k A Q D,k I G M,k F I G,k E M K,k I S L,k I T F,k A D T,k A L Q,k G B I,k G Q D]), ([P L O R,N M Q R,P A B D,P J K M,N F Q R,P B D J],[k A A A,k A A B,k A A K,k A A L,k D Q F,k A T T,k I T I,k J F F,k A T S,k D E M,k F F A,k E K G,k F S F]),
  ([N M Q R,P A B D,P B D J,P E F M,P E J K,P J K M,P M O R,P R S T,N F Q R,P Q S T,P G I R],[k A A A,k A A B,k A A G,k A A K,k A A M,k E E B,k J J O,k J J Q,k D Q G,k I Q S,k D T G,k D T I,k F I D,k B K Q,k J I S,k E L J,k F J F,k F S F,k J F M,k F F F,k D K M]), ([N L O R,P K O R,P J K M,P R S T,N F M Q],[k A A A,k A A B,k A A K,k A A L,k A A M,k J J O,k B F Q,k D T G,k D T I,k D R J,k J G T,k I O L,k F F E,k D E I])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P E F J,N E M Q,P Q R S,P R S T,N D J K,P J K M],[k A A K,k F F E,k I E F,k J I A,k D K O]), ([P A B D,P M O R,P R S T,N D J K,P J K M,P E F M,P Q R S,N F Q R,P G I R],[k A A B,k A A J,k A A K,k A A L,k A A M,k J J O,k B O F,k D B G,k D K J,k A A R,k A J L,k A T T,k D F E,k D T G,k B O E,k A J M,k A T S,k A I E,k D F T,k J J R,k E O L,k F I A,k F K G,k G E G,k I O M,k J J T,k D B S,k F S F,k E K K,k G E I,k J I A,k D I B]),
  ([P M Q R,P B E F,P Q R S,P R S T,N D F K,P F K M],[k A A A,k A A B,k A A L,k A A M,k F D A,k F R D,k J J O,k D Q F,k D T G,k I O M,k D E M,k E S K,k G K M,k J I A,k D I B]), ([P B E F,P M O R,N F Q R,P F K M,P R S T,P E F M,P G I R,P Q R S,N D F K],[k A A A,k A A B,k A A G,k A A L,k J J O,k J K B,k D Q F,k I Q S,k E T G,k J I S,k D T I,k I T I,k J F F,k D E M,k E S G]),
  ([P E F J,N D J K,P Q R S,P R S T,P J K M],[k A A B,k A A K,k A A M,k J J O,k J J T,k D K J,k D K K,k F F A,k F F E,k D T G,k F K G,k B K Q,k J F F,k F F F,k D T I,k D K M,k J G T]), ([P A B D,N M Q R,P G I R,P B D J,N E F J,P E J K,P J K M,P E F M,P R S T,N F Q R,P Q S T],[k A A G,k A A M,k F S F,k J J R,k A A F,k I Q Q,k E B D,k E L E]),
  ([P B E F,P G I R,N F Q R,P F K M,P R S T,P E F M,P Q R S,N D F K],[k A A G,k A A M,k J K D,k A A F,k I Q Q,k E B D,k E T B]), ([N D J K,N I R S,P E F M,P R S T,N F Q R,P Q R S,P D G J,P J K M],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k B O F,k J K E,k D B G,k A A F,k A J L,k A T T,k G M E,k B O E,k A I F,k E B D,k A T S,k D I O,k D F T,k J K G,k G E K,k B O I,k J K A,k J K F,k B M J]),
  ([P A B D,N J L O,P R S T,P J L R,N E M Q,P Q R S,N A M Q,P D J K,P J K M],[k A A A,k A A B,k A A J,k E E B,k D Q G,k G E F,k D B I,k F R L,k G T D,k B K G,k I J O,k G R D,k E D I]), ([P B D J,N B M Q,P Q R S,P R S T,P D J K,N G J K,P J K M],[k G K L,k E R I,k D M R,k J I A]),
  ([N E F J,N E M Q,P J L R,P R S T,P Q R S,N A M Q,P D J K,P J K M,N B D G,N F M Q],[k A A A,k A A B,k A A L,k A A M,k J J O,k D L S,k D E I,k D T G,k G L J,k I O L,k B O I,k J K J]), ([P M Q R,P J L R,P Q R S,P R S T,P J K M,N G J K,P D J K],[k A A B,k A A K,k E O L,k F D A,k F K G,k F R D,k D D L,k J K K,k A F D,k J K L,k F F E,k I E F,k J I A,k D M R]),
  ([P E F J,N M Q R,N G J K,P R S T,P J K Q,P J K M],[k A A B,k A A K,k A A M,k J J O,k B J J,k D M I,k F F A,k F F E,k D T G,k J F F,k B K Q,k D T I,k F F F,k J G T,k D M Q]), ([N D E Q,N M Q S,N I L O,N G J K,N M Q R,P D J K,P J K M],[k A A B,k A A M,k G S G,k D M I,k D M J,k D T G,k J F F,k B K Q,k D T I,k G S I,k J F M,k D M Q]),
  ([P A B D,N O Q T,N D G I,P E F M,P R S T,N K M O,P G I R,P D J K,P O R S,P E J K,P F M Q,P D E Q,P E O Q],[k A A A,k A A G,k A A J,k D Q K,k E D J,k E D M,k I J S,k I K A,k I K F,k J I S,k J G T,k G T B,k I Q Q,k D Q R,k D R D,k J J E]), ([N L O R,N M Q S,N G J K,P D J K,N D G I,P E F M,P R S T,N K M O,P G I R,P E J K,P F M Q,P D E Q,P E O Q,P F J L],[k A A B,k A A M,k J J G,k D M L,k B E Q,k D D L,k D M J,k D T G,k D T I,k D O B,k B K Q,k F O R,k J K R,k B O I,k A F D,k E R G,k E R J,k J F M,k D M Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N L R S,N F Q R,P R S T,N G J K,P E F M,N K M O,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J J O,k D M L,k B M I,k B O F,k B E Q,k D D L,k D I Q,k D L S,k D M I,k D F E,k I S L,k D T G,k I T A,k B O E,k D O F,k D O G,k B I T,k B K E,k B I S,k J K I,k J K M,k B L D,k D M R,k B A B,k J K O,k A O A,k A I F,k D E I,k G L J,k A R R,k D F T,k I R A,k D I O,k A Q E,k F I D,k J K Q,k J K S,k I T E,k J F F,k D O D,k E J G,k E R G,k J F O,k B S I,k A F D,k B O I,k E D F,k E D M,k G T A,k I K E]), ([N F Q R,N K M O,P R S T,P E F M,P Q R S,N G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k D M L,k J K T,k B E Q,k D I Q,k D L S,k D M J,k D M K,k A T T,k B E O,k F R L,k F Q L,k J G S,k A T S,k B E B,k D O E,k D E M,k F F E,k F K L,k E K K,k E S K,k I J M,k I J Q,k D E I,k G L J,k D S D,k F S I,k G E K,k F O T,k B R L,k B O I,k E D I,k E D M,k F S F,k J K A,k D B J,k G S G,k G R D,k D S E,k F K G]),
  ([N K M O,N G J K,P Q R S,P R S T,P E F M],[k A A B,k A A K,k A A L,k A A M,k A A O,k D M L,k J J O,k J L A,k B E Q,k D I Q,k D M I,k D M J,k A T T,k D T G,k F I G,k F R L,k A T S,k B K Q,k A Q F,k B D F,k D O E,k I O K,k I O M,k B D G,k G Q O,k D M Q,k D E M,k A O T,k J J S,k A O M,k D E S,k G L R,k I Q I,k J I A,k E K K,k E S K,k F F E,k B S Q,k G E K,k I O A,k B O I,k D B I,k F S F]), ([N E F J,P D G J,P K M R,P R S T,N I L M,P K M O,P Q R S,P E F M],[k A A A,k A A B,k A A G,k A A L,k J J O,k B F Q,k D L S,k D Q F,k A A F,k B Q T,k D E I,k D E K,k B G F,k G L J,k D R F,k D S Q,k D S R,k B K R,k F R M,k F R O,k D R T,k D T I,k D T A,k I R B,k I M T,k A Q F,k A O L,k F I G,k I T D,k I T E,k I T I,k D T E,k D E M,k F K E,k J I E,k E I E,k E K Q,k E S O,k G O D,k G E K,k D B I,k B O I,k F S F]),
  ([P D J K,P G I R,P A B D,P R S T,P F L M,P B D J,P E F M,P F M Q,P Q R S,N G J K],[k A A B,k A A G,k A A O,k E E B,k E E D,k E E E,k F T F,k A Q F,k F I A,k J L B,k D I Q,k A A F,k B E T,k D M O,k J B G,k D M R,k J F E,k F I G,k D O I,k D T A,k J L D,k E M D,k E O K,k I Q A,k J B Q,k I D O,k I D R,k G E A,k G E E,k I O R,k A K A,k G A B,k J F D,k D B K,k D O R,k G T J]), ([N E K Q,N A E F,P A B D,P L M Q,N D E K,P F L M],[k A A G,k G Q T,k I D R,k A A F,k G A B,k D B K]),
  ([P D L M,P L M R,P R S T,P E F J,P A B D,N D J K,P Q R S,N F Q R],[k A A B,k A A K,k G T L,k G T J,k D K I,k A J L,k I G I,k I T G,k E M K,k D A E,k G D L]), ([N A E F,P F L M,P R S T,P Q R S,P A B D,P E F J,N D J K,N F Q R,N G L M,P K M R,P L M Q],[k A A B,k A A G,k A A K,k A A L,k A L R,k A A F,k A J L,k D K R,k A I G,k F F M,k J L F,k F K F,k D K O,k F F J,k J I E,k D O R,k J L G,k D B K,k G A B,k G A J,k I G L,k G D M,k E M K]),
  ([N B D G,P B D J,P R S T,N G J K,P E F M,P A B D,P Q R S,N D G I],[k A A G,k A A K,k A A M,k A A O,k A F G,k J J O,k J L B,k D A G,k D A J,k A A F,k A T E,k E B D,k I L L,k B K R,k F O B,k F R O,k D M O,k J B G,k I Q S,k D S R,k D T A,k J L D,k A Q F,k J L E,k F R M,k A M L,k F I G,k A J L,k D T I,k F G G,k I S T,k D A Q,k G O E,k J L I,k E J M,k G E E,k D K O,k E O K]), ([P B D J,N D G I,P R S T,N G J K,P E F M,P A B D,P Q R S],[k A A B,k A A G,k A A K,k A A M,k A A O,k J J O,k J L B,k J L J,k B E Q,k D I Q,k D M I,k D M J,k A J F,k A A F,k D T G,k F S L,k F S O,k F R L,k A J G,k D O A,k E B D,k A E B,k E M M,k A F A,k E E F,k B K R,k A E A,k D M O,k J B G,k E D S,k F R O,k A D Q,k J L D,k A J O,k D T A,k E M A,k D I F,k I A T,k B D D,k F R Q,k E J M,k G E E,k D M R,k E O K]),
  ([P A E F,P F M Q,P R S T,N G J K,P E F M,P Q R S],[k A A B,k A A G,k A A K,k A A M,k A A O,k G E E,k J L B,k D I Q,k A A F,k E O K,k E B D,k D M R,k F O B,k E J M,k D M O,k J B G,k J L D]), ([P K Q R,P G I R,P Q R S,P E F J,P A B D,P R S T,N B D J,P L M Q,N A E F,P F L M,P J M Q,P D G L],[k A A G,k A A J,k A A K,k E O K,k F E D,k F K F,k A A F,k G D T,k G S M,k I D O,k I D R,k J L F,k I O R,k G A B,k E D E,k D B K,k I J J,k I J L,k J F D,k G T E,k D O R]),
  ([N D E Q,P D F Q,P A B D,P Q R S,P R S T,N F J L,P L M R,P D L M,P J K Q],[k A A K,k G T E,k G R S,k E M K,k D A D,k G D L]), ([P D L M,P L M R,P E F J,P A B D,P Q R S,N F J L,P R S T,P J K Q,N F Q R],[k A A A,k A A J,k A A K,k G T J,k I D M,k J L O,k E D A,k E D K,k E D M,k G S T,k I G I,k I K D,k D R D]),
  ([N D G I,P A B D,P Q R S,P R S T,N G J K,P E F M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k J J O,k J L B,k J L K,k B E Q,k D D L,k D I Q,k D M I,k A A F,k A T E,k D B G,k A F D,k B G K,k D O A,k E B D,k D A G,k D A J,k B G R,k B K R,k F D R,k I L L,k B F R,k F R O,k D M O,k J B G,k D R Q,k I Q S,k D S R,k D T A,k J L D,k A Q F,k J L L,k F R M,k F F M,k F I G,k D T I,k I S T,k D A Q,k J L M,k D M R,k F F J,k J I E,k D T E,k J L Q,k A L T,k D B K,k G G M,k A F K]), ([P A B D,N G J K,P R S T,P Q R S,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J J O,k J L B,k J L R,k B E Q,k D L F,k D L S,k D M I,k A A F,k E B Q,k G L J,k D O A,k E B D,k A I M,k F E T,k B K R,k I A Q,k J B G,k F R O,k E B R,k D S R,k D T A,k G L T,k F R M,k F F M,k I E B,k D T I,k G M B,k E D A,k F K F,k G M A,k D M R,k I G S,k G R S,k E D K])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J K Q,N F J L,P R S T,P Q R S,N A B D,N I L M,P K M R,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k D L S,k A A F,k A M L,k E R S,k F F J,k I B M,k A T E,k A M K,k J I E,k F I G,k E O O,k D T E,k G L K,k I S S,k B O G,k D J D,k E Q J,k A J R,k G M B,k D I D,k B O I,k G F I,k G F S,k I G L,k G J K,k F A M]), ([N B E J,N A B D,N E J L,P D G L,P B D J],[k A A O,k G F L,k A E L,k B O I,k G L T]),
  ([N D G I,N M R S,P L M Q,P D G L,P E F M,N B K Q,P B D F,N M Q R,N L Q R,N E K Q,N J K S,N G J K,N A B D,N I M O],[k A A G,k B O I,k D I K,k A A F,k J E B,k B J E,k D I O,k I Q M,k I Q S,k G K E,k G K I,k D I D,k G F I,k I D R]), ([P D G I,N O R S,P R S T,P Q R S,N B K Q,P B D F,P E J K,N E K Q,P L M Q,N F J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k D Q E,k A A F,k A T E,k G L R,k G M B,k G K K,k D L K,k A T D,k I D R,k E Q M,k G K D,k I E B,k G G D,k I L L,k J E I,k J F E,k G L T,k D M B,k D G Q,k G K B,k I Q B,k I E S,k D E F]),
  ([N F L M,N O R S,N D G I,P F G O,N L M R],[k A A G,k I Q K,k A A F,k D J I,k I L L,k A K K]), ([N G J K,P Q R S,P R S T,P E F M],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k J L B,k J L S,k B E Q,k D I Q,k D M J,k A A F,k F R L,k B I E,k D O A,k E B D,k B K R,k F O B,k F R O,k D M O,k J B G,k D S R,k D T A,k J L D,k F R M,k A M L,k F F M,k A M K,k J L T,k D M R,k J B Q,k F B T,k F E D,k F K F,k J I L,k D D Q,k D J D,k A M E,k A S B,k F F L,k G M I,k I A T,k B O G,k D E D,k J M D,k B O I,k J M B,k A F I,k F R F,k G K F,k J M E,k A K B,k I D R,k D I I,k G F I,k G K I]),
  ([P L M Q,N L M R,P F L M,P E F M,P Q R S,P R S T,N D E G,P B D G],[k A A A,k A A B,k A A G,k A A O,k B D E,k J M F,k B F Q,k D L G,k D Q G,k A A F,k A T E,k F K Q,k B D D,k D R I,k A S S,k B K O,k D T E,k F L S,k F L I,k F I E,k D F I,k D Q M,k B B L,k J I E,k F I S,k D Q T,k B B R,k F B T,k F K F,k I M Q,k G K I,k I D R,k D J D,k G F I]), ([N F M Q,P L O R,P Q R S,P R S T,P D G L,P F L O,P G J K],[k A A A,k A A B,k A A G,k I R D,k D L G,k F R O,k A S S,k D Q L,k I O F,k F L L,k D Q T,k J I A]),
  ([P L O R,P D G L,N L M Q,P E F M,P Q R S,P R S T,N E K Q,P F L O],[k A A G,k A A O,k J M F,k J M I,k A Q F,k F I A,k A O L,k D T A,k B B F,k I L A]), ([P D G L,N E F L,N D G I,N L M Q,P E F M,P Q R S,N E K Q,P R S T,P B D G],[k A A A,k A A B,k A A G,k A A L,k A A M,k J J O,k J M F,k D I J,k B F Q,k D Q G,k A A F,k D E S,k D T G,k A S T,k J M J,k B K Q,k D R J,k D T I,k F L M,k F M A,k D Q R,k A L A,k F B S,k E Q T,k D Q K,k A G S,k F R M,k G J B,k D O L]),
  ([N L O R,N D G L,P K O R,P R S T,N E K Q],[k A A G,k A A L,k A A M,k A A O,k D J E,k J J O,k A T E,k D T G,k D T I,k I M R,k F Q T,k A O L,k D E Q,k A O M]), ([P F M Q,P L O R,N E K Q,N L M Q,P E F M,P Q R S,P R S T],[k A A G,k A A O,k A Q F,k F I A,k A O L,k D T A,k B B F,k I L A]),
  ([N E F L,N E K Q,P R S T,P Q R S,N L M Q,P E F M,N D G I,P B D G],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J J O,k J M F,k J M K,k D I J,k B F Q,k D Q G,k D E S,k I A R,k D T G,k A S T,k F R L,k A I D,k B K Q,k D R L,k F L M,k D Q R,k J M L,k J M M,k I O F,k I O G,k I R D,k D Q T,k D F I,k F R O,k J I A,k D Q L,k F I M]), ([N J K Q,P E F K,P Q R S,P R S T,N L M Q,P G J K],[k A A A,k A A B,k A A G,k A A M,k A A O,k J J O,k D L J,k D Q T,k D Q G,k D T G,k A S S,k F G K,k J I A,k B K Q,k F L L,k B B M,k D Q K,k D Q L,k B B D,k F R O,k I L A,k D T A]),
  ([N E K Q,N L M Q,P R S T,P Q R S,P E F M,N D G I,P B D G],[k A A A,k A A B,k A A K,k J M F,k J M O,k D Q G,k A S B,k A O E,k A M K,k J M Q,k A R B,k A R E]), ([N L M Q,P B D G,P R S T,P E F M,N D G I,P Q R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k J J O,k J M F,k J M R,k D I J,k D Q F,k D Q G,k A A F,k D T G,k F K F,k A S T,k B I E,k B K Q,k D Q T,k F L M,k F L R,k I O F,k D Q R,k A Q F,k F I A,k J I F,k F I G,k D T A,k D T I,k D T R,k I L A,k J F F,k I T J,k F L I,k D Q K])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N A B D,N D G I,P E F M,P Q R S,P R S T,P F L M],[k A A A,k A A B,k A A G,k A A L,k A A O,k B O I,k J M F,k A O R,k D I J,k B F Q,k D Q G,k A J F,k A A F,k A T E,k J M S,k A S T,k A J G,k D R F,k A S Q,k B D E,k B K O,k F K Q,k A I A,k F L S,k A S M,k B D D,k F L I,k J M G,k A Q D,k D Q M,k F I G,k I S O,k I S S,k I T D,k D R D,k D J D,k D E I,k A L A,k J L T,k G F A,k D Q T,k F A J,k F B T,k I F O,k G K I,k G F I]), ([N J K Q,P A B D,P Q R S,P R S T,P F L M,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J J O,k J L S,k D L J,k D Q T,k B F Q,k D Q G,k A A F,k A T E,k D T G,k A S S,k E O K,k F K F,k F R A,k J I A,k F R L,k D R F,k G D T,k D E R,k I M L,k I M R,k F L L,k D R L,k J M Q,k D Q K,k B D E,k B I G,k B K B,k I D R,k I M Q,k I M T,k B D D,k D S R,k D E S,k D E I,k G E E,k F R M,k I D O,k G A B,k J L F,k D O T,k D B K,k E D E,k I O S,k I J J,k I J L,k J F D,k G T E,k D O R]),
  ([P A B D,P F L M,P Q R S,P R S T,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J J O,k J L S,k J O A,k B F Q,k D L G,k D Q F,k D Q G,k D Q I,k A A F,k A A R,k A T E,k D T G,k A S S,k D R F,k E B D,k B K Q,k F A Q,k F L R,k I O F,k F L M,k J I B,k A Q F,k E E Q,k F I A,k D Q R,k D R M,k F I G,k A F L,k J I F,k I S O,k I S Q,k D T I,k D R D,k D D B,k I T I,k J F F,k D B S,k F I J,k F G M,k D Q K,k D Q M,k F G G,k J I E,k I L A,k D T E,k I R K,k I R O,k B T Q,k D B R,k A E E,k E J M,k J L Q,k G D O,k D B K,k E M K,k G A B,k I G L]), ([P L M Q,N A B D,P Q R S,P R S T,P E F J,P G J K,P F L M,P E F L],[k A A A,k A A B,k A A G,k A A K,k A A O,k I D R,k B F Q,k D Q G,k A A F,k F K Q,k F K F,k B K O,k D R F,k D Q T,k F F A,k F F M,k D Q M,k J L T]),
  ([P F L M,P Q R S,P R S T,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k J M F,k J O B,k B F Q,k D J K,k D L G,k D L S,k D Q I,k B D S,k J M T,k A S S,k A K E,k G L J,k G L M,k G L R,k J O D,k J M Q,k F D F,k F D Q,k G S E,k B O G,k J I B,k E Q E,k E Q J,k D R M,k G M B,k I G J]), ([P J K Q,N I L M,P Q R S,N G I O,P K M R,P R S T,P G J K,P D G J,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A O,k E J E,k F D Q,k G S E,k B F Q,k A A F,k E O O,k B R J,k J I E,k E Q E,k D R F,k G L T,k D T E,k I G Q]),
  ([P D G I,N D F G,P E J K,P R S T,P Q R S,N B K Q,N E K Q,N O R S,P L M Q,N F J L],[k A A G,k A A J,k A A O,k J M D,k A A F,k B O G,k D L K,k E B R,k I E B,k G L T]), ([P Q R S,P E F M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k J M F,k J O E,k B F Q,k D L G,k D Q E,k D Q G,k A A F,k A T E,k I L E,k A S S,k B A R,k F R L,k D I D,k D L O,k D R F,k I L L,k I L F,k A O K,k A J J,k B A G,k I L B,k D Q K,k D Q L,k D Q M,k A M K,k B A I,k A L A,k F R M,k F R O,k J O F,k D L Q,k D Q T,k E O K,k F B T,k F E D,k F K F,k A E I,k A M E,k A S B,k G A Q,k G M I,k I A T,k J O G,k D E D,k A K K,k B R J,k D J I,k A B M,k I Q O,k G E B]),
  ([N F L M,N E K Q,P L M Q,P G I M,N Q R S,P G J K,N D G I],[k A A A,k A A B,k A A G,k A A L,k D I J,k B F Q,k A J F,k A T G,k A A F,k A S T,k A J G,k A T K,k D R F,k I L L,k A I A,k D J D,k F L S,k B R J,k D F G,k A L A,k I D T,k E J F,k D T S,k J E J]), ([N E K Q,N D G I,N Q R S,P E F M,P G I M,P L M Q,P G J K],[k A A G,k A A M,k A A O,k J O J,k A A F,k E A D,k A T E,k B D E,k I D R,k B D D,k A Q F,k A O L,k I M M,k I M O,k I M Q,k D T S,k B R J,k D J D,k E L G,k G A D]),
  ([P M Q R,P B D G,P E J K,P L M Q,P F L M,P E F M],[k A A G,k A A O,k B D E,k F G O,k A A F,k A T E,k B D D,k F M L,k E T E,k D J D,k G F I]), ([P D G J,P F K R,P R S T,P G J K,P B D G],[k A A A,k E R B,k G F E,k D R D,k F B E]),
  ([P K R S,P I M Q,P A D G,P E F R,P R S T,P E J K,P K Q R,P F K S,P F K R],[k A A A,k A A B,k A A G,k A A K,k J J O,k B B T,k F G M,k D J K,k A A F,k A T L,k E L R,k A M J,k B I E,k A T A,k F S T,k F S J,k F M K,k B S E,k B F G,k G R L]), ([N E F K,P I M Q,N J K Q,N D J L,P D I K,P B D G,N E F G,P E F R,P R S T,P K M O,P M O S,P E F M],[k A A A,k A A G,k A A K,k J J O,k A O K,k A L I,k A A F,k A M L,k J B A,k B I E,k E L R,k E T M,k F R Q,k F S J,k B O O,k B S E,k G E R,k G R O]),
  ([P B D G,P F L M,P G J K,P R S T,P E F R,P E F M,P E J K,P G I M,P L M Q,N J K Q],[k A A A,k A A B,k A A G,k J O E,k J O L,k D L J,k D Q T,k D R A,k J E E,k B F Q,k D Q E,k A A F,k D T S,k E A L,k A S S,k B F O,k D J Q,k D R F,k D S S,k F E J,k I M M,k B J L,k A L L,k F L S,k B B R,k B B S,k D Q K,k J O M,k A L A,k B R O,k A K T,k J O O,k J O Q,k D R D,k E K M,k E S L,k F G B,k I J A,k F R Q,k B O T,k B O O,k E G A,k G K Q,k G K T,k G R O,k G G A,k B O L]), ([N B D G,N D G I,P R S T,P K Q R,P K Q S,P I O Q,P G J K,N G J L],[k A A A,k A A G,k A A J,k A A L,k B O I,k D A G,k D A L,k I M O,k G L O,k B B R,k I J A,k F G M,k E D O,k D R D,k G T T])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D G I,P G J K,P R S T,P E F M,P L M Q,N J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k J J O,k J O I,k B D S,k D I J,k D Q T,k D R A,k B F Q,k D Q E,k D Q G,k A J F,k A A F,k E A D,k A T B,k A S T,k B K O,k A J G,k B I E,k D R F,k F M E,k A I A,k D G M,k D I K,k F L S,k D F L,k A T F,k J O K,k J O S,k A Q R,k A S E,k A S J,k I G T,k A Q D,k A Q K,k J O R,k A T K,k I L L,k D J D,k B R J,k A L A,k E J F,k F T J,k D R D,k E M F]), ([P B D G,P D G I,P L M Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k B F Q,k D L S,k D Q E,k A A F,k G G E,k G E O,k G L J,k D R F,k E G I,k A M L,k E T S,k A M K,k G L T,k I A S,k F T A,k B Q S]),
  ([P E K Q,P B G I,P D J K,P L M R,P R S T,P D F J,P K R S,P K Q S,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A S K,k A S J,k B F Q,k D L S,k A A F,k E O T,k A S L,k E M F,k F A J,k D R F,k A I R,k E Q F,k G E S,k G L K,k I A F,k B O G,k G F G,k F T F]), ([P K R S,N D E G,P L M Q,P J L R,P R S T,P D G I,P K Q S,P K Q R,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B L Q,k J J O,k B F Q,k D L S,k D Q E,k D Q G,k A A F,k F O K,k E A D,k E B I,k A T E,k F D M,k G L R,k G M E,k B L M,k G L J,k B I E,k D R F,k B J R,k A T D,k D S S,k A M L,k F F L,k B K D,k F F M,k J E J,k B G B,k A M K,k F G M,k J E K,k G M B,k D L R,k D T S,k D S A,k B B R,k B M Q,k I M L,k I M M,k I M O,k D T E,k D T L,k D D K,k J Q B,k A S B,k I D R,k I D S,k I E B,k I A T,k D I D,k B D A,k G L T,k A I B,k B Q S,k D E T,k E B R,k E O Q,k E O S,k F T A,k B O G,k J E T,k J F B,k E G I,k E G O,k J I Q,k G G D,k A G T,k G L E,k D M E,k D G M,k G K I,k I T L,k I D L,k D B Q]),
  ([P G J K,P L M Q,P R S T,P E F M,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k J J O,k J O I,k J O T,k B G B,k D L J,k D L T,k D Q T,k D R A,k J E E,k B F Q,k D Q F,k D Q G,k A A F,k J Q A,k D S A,k A S S,k G L J,k B K O,k D R F,k D S S,k A E K,k B J Q,k B K D,k F F M,k D Q K,k B K F,k G M B,k J Q D,k D R D,k E Q K,k F D G,k F D J,k G T Q,k I F K,k B O G,k J I G,k E Q F,k E D B,k D T K,k G M A,k I J F]), ([P D G I,P J K R,P R S T,P K M O,P E L M,P L M Q,N D E K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k B F Q,k D L S,k A A F,k F D M,k G M A,k G L J,k D R F,k D S S,k A R S,k F F M,k I J G,k G M B,k E Q F,k G T Q]),
  ([N K R S,P E K Q,P L M Q,N Q R S,N G J K,N J K Q,P R S T],[k A A B,k A A G,k A A J,k A A M,k A A O,k D M T,k D M R,k D M S,k J B Q,k J J O,k D M G,k D M J,k A A F,k E A D,k J B L,k E O T,k J G F,k A S A,k B K O,k B I E,k D J D,k J B O,k D T L,k B J Q,k E Q A,k D M L,k D G K,k J Q F,k B R J,k D I K,k J B M,k D T S,k E A A,k F J R,k E M E,k G A I]), ([P E K Q,N G J K,N J K Q,N Q R S,P L M Q,P R S T],[k A A B,k A A G,k A A J,k A A K,k A R D,k B F F,k D L E,k D M R,k D M S,k J J O,k J Q G,k B E Q,k A A F,k A R F,k D O J,k E O T,k F O K,k B I E,k D O A,k A Q Q,k B K D,k J E J,k A I Q,k B K F,k D T S,k J Q D,k J B M,k D I K]),
  ([N D G I,P L M Q,P E F M,N Q R S,N E K Q,N G I O,N I M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k B R J,k D A G,k D I K,k B F Q,k D Q G,k A J F,k A A F,k J O K,k B K O,k A J G,k D R F,k B T O,k A S F,k A B O,k A I A,k A B R,k A O G,k D F G,k E J I,k A M K,k I D T,k D T S,k J E J,k J O L,k E I R,k D I D,k A J O]), ([P L M Q,N J K Q,P E F M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k J O I,k J Q E,k B G B,k D Q T,k D R A,k B F Q,k D Q G,k A A F,k E A D,k J Q I,k D S A,k B K O,k B I E,k D R F,k J B O,k A S B,k A S F,k B K D,k I E B,k J Q J,k I A T,k A O G,k B K F,k G L T,k A I D,k B Q S,k A M K,k J Q D,k E G T,k D M T]),
  ([P D E J,N F L Q,P G O Q,P F L M,P D G I,P L O Q,N D F G,P A D E],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k B D E,k D Q F,k A I E,k B L R,k G L L,k A M K,k E B R,k E G S,k F T A,k B O G,k D Q K,k E G J,k E G L,k G G E,k G J A,k B O J,k G R J]), ([N E K R,P D E K,P R S T,P F G O,P D G I,P F L M,N D F G,P A D E,N Q R S,P K Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B F Q,k D L S,k D Q I,k A A F,k A I I,k D Q B,k E B I,k G L R,k G L J,k D R F,k I F M,k I M L,k D T L,k I F Q,k J Q L,k G L T,k I F T,k I M A,k I B K,k I F L,k E I D,k D R M,k J G S]),
  ([N E K Q,P D G I,P R S T,N Q R S,P K Q R,N L M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B F Q,k D L S,k D Q F,k D Q G,k A A F,k D Q B,k E A M,k E B I,k G L R,k D R G,k G L J,k A S B,k I D S,k A M L,k I D Q,k G M A,k I A T,k B D A,k A M K,k A E Q,k A I D,k B Q S,k D E D,k A E O,k A I B,k I M G,k J Q M,k A J B,k E D B,k E I F,k B O G,k D R D,k E G T,k E Q K,k E R T,k I G A,k G L T,k A J T,k G M B,k B O T,k A J D,k I E D,k A K D,k I B K,k D R K,k B O S,k E F J,k E R O,k J F O]), ([P F J L,P F K R,P D F K,P E M R,P R S T,P E F M,N G J L,N I L M,P E F J,P L Q R,N D E M],[k A A A,k A A B,k A A G,k A A M,k J O I,k F F S,k D L S,k A A F,k E A D,k D D O,k D O A,k J B S,k F F O,k G O L,k D T E,k E M I,k F A L,k F I E,k B B K,k G B L,k G I D,k F S E,k G E J,k B Q L]),
  ([P J K R,P A D E,P E K M,P R S T,N D E M,P D G I,P E M R,P E F M,P L Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k B F Q,k D J K,k D L S,k D Q F,k A A F,k B A F,k G O Q,k D T G,k A K E,k G L J,k D R F,k B A E,k D S S,k A M L,k G O S,k F G D,k G M D,k J Q Q,k G M B,k G O K,k G T Q,k D Q K,k E I L,k I J G]), ([N F J L,N D E R,P F L M,N F K R,N G I O,P L Q R,P E K M,P R S T,N A E K,P G O Q,N D F G,N D E M,N B E K,P D G I],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A F,k A K I,k G M B,k G M E,k G O Q,k F T I,k G E S,k G O K,k B R D,k B O G,k D Q M,k I M A,k F T F,k F K E,k I A G,k D T E,k G F G,k G T R,k I A B,k B Q L,k D D Q,k G A A])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P K R S,P F L M,P E M R,P R S T,P E K M,N D E M,P J L R,P L Q R,N A E K,P G O Q,N D F G,N B E K,P D G I,P I O Q,P K Q R,P E K S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J J O,k A S G,k A S L,k B F Q,k D J K,k D L S,k D Q F,k A A F,k G O Q,k D T G,k A S I,k E Q F,k A K E,k G L J,k D R F,k A J E,k I A A,k A M L,k G S D,k F G D,k F G M,k G M D,k J Q S,k F F O,k F F Q,k G O L,k D T E,k D D M,k E M I,k F A L,k F K E,k I Q E,k G B L,k G I D,k F S E,k G E J,k B Q L]), ([P J K R,N D F G,N B E K,P D G I,P E M R,P R S T,P E F M,P L Q R,N D E M,P E K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J J O,k J Q R,k B J K,k D L G,k D Q F,k B A F,k G O Q,k D T G,k A A Q,k A B L,k B Q S,k B Q T,k B R A,k A S S,k B A E,k A A R,k F G D,k F E Q,k B O G,k B R F,k E Q K,k J Q Q,k B R E]),
  ([P D G I,N L M Q,P R S T,P K Q R,P E F M,P K Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J J O,k J O I,k B F Q,k D Q F,k D Q G,k D Q I,k A A F,k D T G,k B O A,k D Q B,k E A D,k E B F,k J Q O,k B F O,k D R G,k B M T,k A S A,k A S K,k E O T,k B E D,k D T I,k A S R,k G M A,k G L Q,k A R S,k E M A,k F A E,k F K A,k I E O,k I G F,k G F D,k D R M,k E Q B,k G O Q,k B I I,k D T L,k J R A,k D R D,k J Q T,k B A G,k D D J,k I M G,k B A I,k B Q K,k A G O,k F T G]), ([N B D G,N G J L,N J K Q,N D G I,P R S T,P I O Q],[k A A A,k D A G,k D Q T,k D R A,k J B O,k J O S]),
  ([P G I O,N D J L,N J K Q,N F J L,P D I L,P J Q R,P I O Q,P R S T,P B D G,N B E F],[k A A A,k A A G,k A A K,k D B R,k D Q T,k D R A,k F E K,k I M J,k I M O,k A M L,k B O T,k E K B,k B B R,k I J A,k F R Q,k F G M,k E G A,k B O O,k D R D,k G K S,k G K Q,k G F T,k G R Q,k B O M]), ([N A B E,P J K R,P A D G,N B E J,N B E F],[k A A A,k A A B,k A A G,k F R S,k B O T,k D L G,k D I Q,k A S S,k F E O]),
  ([P E F G,P J K R,P D I L,N F J L,N D I O,P A B E,P R S T,P B D G,P J L O,P I O S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A L M,k D L G,k F E I,k I A S,k D L D,k A S S,k B I O,k E L T,k F E O,k I J E,k D I Q,k E G A,k F S L,k G K R,k B O M,k G F T]), ([P J K R,P I O S,P E G I,P R S T,P D I L,N B E K,N F J L,N D I O,P B D G,P J L O,P A D G],[k A A B,k A A K,k A A L,k A A O,k D E I,k I A Q,k E J O,k E R T,k A G E,k J R F,k J R G,k F R Q,k B O M,k G F M,k G F T,k G K R,k E G A,k I J D,k I J E,k B I O]),
  ([P B D I,P A B E,P F L M,N I L M,P E K M,P R S T,N G L O,P A D G,P M Q R,P K R S,N B E K,N F J L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B F Q,k D Q F,k D Q J,k A A F,k D O S,k B F O,k D J Q,k B E D,k G F R,k G F T,k G F D,k A S D,k E M A,k I E O,k A S L,k F T G,k E F O,k E G A,k A B I,k G I J,k B Q O,k D Q M,k F K E,k D T E,k G L A,k G L B,k F T S,k D J D]), ([P B F J,P A B F,P E K M],[k A A A,k A A G,k A A K,k A A M,k A A F,k E G D,k F T G,k E B D,k D Q K,k E M B]),
  ([P A B D,P J L O,P B D G,P E K M,P R S T,N I L M,N F K R,N F J L,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k A A S,k D L G,k A A F,k D E I,k A T E,k D T G,k J R K,k A S S,k G F S,k D J D,k I R K,k D T E,k F K E,k D Q M,k E J K,k F R Q,k F E M,k I A S,k D I Q,k E L T,k F S L]), ([N B E K,N I L M,P R S T,P E K M,P M Q R,N F J L,N D G I,N J K Q,P J Q R,P I O Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k D I J,k A T Q,k A J F,k A A F,k A T L,k D E I,k A T E,k A S T,k D E M,k A J G,k D J Q,k A T A,k G F B,k A T I,k A M K,k A M I,k J R D,k A G E,k A G D,k A F A,k G E S,k A J R,k D G R,k A J Q,k D I D,k J R E,k A K K,k B E G,k B R J,k D D A,k D I M,k A K J,k J R I,k D R D,k F G M,k J R L,k B O M,k J R J,k B O T,k F R S,k A K S,k D I Q,k D J D,k F E M,k F E S,k D Q M,k D T E,k F K E]),
  ([N I L M,P E K M,P L O R,P J Q R,P R S T,N F J L,P I O Q,P M Q R,N D G I,N J K Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J R M,k A T Q,k D Q E,k D Q F,k D Q G,k A J F,k A A F,k D E I,k A T E,k A G I,k F A G,k D E M,k B G J,k F A F,k A J G,k D J Q,k A T I,k B K O,k D Q L,k A M K,k A O F,k I A T,k J R D,k B I I,k E J K,k E R R,k F F B,k J O I,k D E D,k A F A,k F R Q,k B O T,k D S G,k D Q B,k D T L,k E Q I,k E F D,k E F R,k I M A,k I G D,k I G E,k G R G,k G F M,k B O M]), ([P B F J,P J L O,P I O Q,P E F K,P L O Q,P A B E,P M Q R,N B F G,P J K M,P E K M],[k A A G,k A A K,k A A L,k A A O,k F A R,k J R K,k A M K,k G I J,k D E I,k A B I,k E F D,k E F O,k I E M,k G F O,k B Q L,k I M J,k I O E,k A O B,k A Q E]),
  ([N L O S,N D J L,N J K Q,N F J L,N D G I,P J Q R,P I O Q,P R S T,N B E F],[k A A G,k A A O,k J J O,k A T E,k B I Q,k D J T,k A T I,k B I O,k J R D,k D I M,k J R E]), ([P E K M,N F J L,P E F M,P R S T,N J K Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k J O I,k J Q K,k B G B,k D Q T,k D R A,k A T Q,k D Q F,k D Q I,k D E I,k A T E,k D T G,k B O A,k E A D,k E B L,k E B F,k D S A,k J R B,k D E M,k A T I,k B M T,k A J F,k J R D,k D T I,k A J G,k J R O,k A F A,k F A O,k F E F,k I L A,k F G G,k D Q K,k E J K,k E Q I,k E R R,k F F B,k F F E,k F R Q,k A J R,k D G R,k B O T,k J G S,k A J Q,k J R Q,k J R R,k G F S,k J F O,k F I E,k B D Q,k I R R,k I S A,k I O E,k D K B,k A L G,k G F T,k A K J,k B O M])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P B E J,P A B E,P E F L,P K M R,P R S T,N I L M,P F L M,N D F L,P B E K,P J L R,P E J K],[k A A A,k E F F,k E F I,k D R D,k J F B,k E F L,k D I G,k I F O,k D T E,k E O J,k J F D,k G D D,k I E R]), ([P A B E,P B E K,P B D F,N F J L,P J L Q,P L Q R,P B D I,P K M R,P R S T,N I L M,P F L M,P J L R,P K M O,P K Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A B F,k F R G,k E F K,k A T Q,k A A F,k D E I,k E B I,k E B L,k D E M,k D J Q,k E E I,k E G L,k A M K,k G F J,k G J A,k I D S,k J R T,k B R G,k G F M,k I E D,k I F T,k D G R,k E F L,k E I R,k D R D]),
  ([P E F L,P B E F,P K M R,P R S T,N I L M,P F L M],[k E T A,k G J E,k D T E,k F B R]), ([P B K M,N E F L,P A D G,N F K R,P E F J,N I L M,P K M O,P K M R,P R S T],[k A A G,k A A K,k A A O,k F B R,k A A F,k A T E,k D T E,k D S Q,k I R K,k E G L,k D J D,k F T B,k G A D]),
  ([P B E F,P A D G,P R S T,P E F M,P F G O,N I L M,P I O R,P E F J,P K M O,P K M R,P F L M,P E F K,N D G O,P I O S],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k A F T,k A O R,k J S B,k A F S,k A A F,k E R S,k E R T,k E S B,k A T E,k E R Q,k D T G,k A G K,k G L R,k D Q T,k D R D,k J E G,k J E I,k A I D,k E S L,k E S Q,k F A J,k D J J,k D I O,k I M R,k J S D,k D F Q,k A G Q,k G J D,k I O R,k J F D,k D T E,k I T O,k I F R,k G L F,k D J D,k E G O,k F T T]), ([N E F L,P G O R,P E F J,P K M R,P R S T,N I L M,P E F K,P B D G,N E F G,N D I O,N B E F],[k A A A,k A A G,k A A K,k A F O,k D B O,k G F I,k A A F,k A F M,k D J D,k D J Q,k A E T,k G F J,k B O M,k E D S,k F R Q,k E J O,k E J R,k D R D,k E K R,k I R K,k D T E,k E O J,k J F D,k G D G,k D I A]),
  ([P B D I,P A B E,N F J L,P J L Q,P L Q R,P B D F,P K M R,P R S T,N I L M,P F L M,P J L R,P K M O,P K Q R,N E K L],[k A A G,k J S A,k A A F,k G F R,k D J Q]), ([N G I O,P K M R,P R S T,N I L M,P F L M,P B D G,N E F G,N F J L,P L Q R,P J L R,P K M O,P K Q R,N E K L,P E F M,N D G I],[k A A A,k A A B,k A A G,k A A L,k A A M,k J O E,k A K K,k B R J,k D I L,k D I M,k A T Q,k D Q F,k A J F,k D E D,k D E I,k B M E,k D Q B,k A K J,k D E M,k A J G,k F R K,k I M A,k J S E,k A F A,k D J I,k B O T,k J S F,k J S G,k B O M,k F R Q,k E L A,k G D I,k D T E,k E O J]),
  ([N F J L,N J K Q,P R S T,P E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J O I,k J Q K,k J R S,k B G B,k D Q T,k D R A,k D Q E,k A A F,k D E I,k A T E,k D Q B,k E A D,k D L L,k A O I,k D S A,k J R B,k A R T,k I B J,k A T I,k I L A,k A J F,k I A T,k D Q K,k D Q M,k J R D,k B I I,k D J Q,k A J G,k D E D,k D T L,k A F A,k I M A,k I M G,k B K F,k J S I,k I M J,k I M O,k E S E,k E Q Q,k J R E,k G O F]), ([P E F J,P K M R,P R S T,N I L M,P F J L],[k A A A,k A A B,k A A G,k B F Q,k A A F,k D R F,k F F O,k I B K,k D T E,k F K E]),
  ([P M R S,N B E F,N E F J,N J K Q,P R S T,P L Q R,P K M R,P E F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k D B R,k F Q S,k F I E,k J O I,k J Q K,k D L J,k D L T,k B F Q,k B M E,k E A D,k A S S,k G L J,k D R G,k I S E,k I L B,k D I S,k J R D,k G E K]), ([P E F L,P K M R,P E F M,N J K Q,N I L M,P R S T],[k A A A,k A A B,k A A G,k A A M,k J J O,k J O I,k J Q K,k J S J,k D J M,k D L J,k D L T,k D Q T,k D R A,k B F Q,k D T G,k E A D,k B I I,k D T B,k J S K,k A S S,k J R B,k D R G,k D T L,k A M T,k I A O,k B A G,k J S B,k B O T,k G E L,k J S L,k D T E,k E L A,k F L T,k I R O,k J R D,k F R Q,k G E K,k B O M,k A L A,k D I S,k G R Q,k A K T,k I O L,k B O O,k I J B,k G E R,k E G A,k F G M,k G K Q,k D R D]),
  ([N B E F,P B D G,N J K Q,P R S T,P E F M,N I L M,P K M R],[k A A A,k A A B,k A A G,k A A M,k A A O,k J J O,k J O I,k J Q K,k J S J,k J S M,k D L J,k B F Q,k A A F,k A T E,k D T G,k E A D,k B I I,k D J R,k D T A,k D T B,k J S K,k B Q A,k G F I,k I A R,k A S S,k D R G,k D T L,k G F J,k G E K,k D J D,k J S L,k D T E,k F L T,k I R K,k A K T,k D I S,k I O L,k E L G,k I J B,k F R Q,k E G A,k B O M,k B O O,k G R Q,k G E R,k G K Q,k F G M,k D R D]), ([N M R S,P A D G,P D G J,P E F M,P B E F,P E J L,P F I O,P I O S,N I L M],[k A A A,k A A B,k A A G,k I T Q,k D T E,k B F Q,k A A F,k E E R,k D R F,k F R S,k E T T]),
  ([P B E F,P K M R,P E F M,P R S T,N I L M,N D G I,P F J L,P M Q T],[k A A A,k A A B,k A A G,k A A L,k A A M,k J J O,k J O I,k J S K,k E T G,k D I J,k B F Q,k D L G,k D Q F,k A A F,k D T G,k E A D,k A I F,k D E K,k A S T,k D R F,k I O L,k I O M,k I O E,k A T O,k D G A,k D E M,k B R J,k D I M,k E S I,k I L B,k D I S,k J S Q,k E O J,k F B R,k G D B,k G J F,k F R S]), ([P K M R,N I L M,P R S T,N J K Q,P E F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J O I,k J Q K,k J S J,k J S M,k D L J,k B F Q,k E A D,k B I I,k D T D,k J S K,k G L R,k A S S,k D R G,k D T L,k J S R,k J S L,k J S O,k D T E,k J R D,k F L T])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P G J L,P J K M,P R S T,N F M R],[k A A A,k A A B,k A A G,k B E Q,k B F Q,k D L G,k D Q I,k A S S,k F L L,k I R T,k J G S,k D R M]), ([P E M R,N F K L,P D I L,N D I O,P B D G,P D G J,P A D G,P F J L,P J K M,P M R S,P R S T],[k A A K,k E M I,k F A L,k A T T,k G B M,k G I J,k A T S,k F S O,k F S B,k B O M,k G B J,k G G A]),
  ([P E F J,N E M R,P F J L,P R S T,P J K M],[k A A A,k A A B,k A A K,k I G B,k B F Q,k D Q I,k F F E,k D R M,k J G S]), ([N I L M,N J K Q,P E F M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J J O,k J O I,k J Q K,k J S J,k J S S,k D Q T,k D R A,k D Q E,k D Q F,k D Q I,k B O A,k E A D,k D J R,k D T A,k D Q M,k J R B,k B G J,k B M T,k A T T,k D S G,k D T I,k A T S,k F I E,k B D Q,k I S E,k I S F,k J S T,k I O E,k D E M,k D I S,k J R D,k A K K,k B R J,k A M K,k A K J,k E O M,k J T A,k D G A,k J T B,k F S I,k G E K,k E K K,k G B F,k E E J,k J G S,k E G R,k F R S,k D O G,k G L I]),
  ([N E F J,P E J L,P M R S,P R S T,P A D G,P D G J,P F K M,P E F K,P B D G],[k A A A,k A A B,k F S I,k G E K,k B F Q,k D Q I,k E K K,k G B F,k E E J,k J G S,k E G R,k F R S,k D R M,k G L I]), ([P M R S,P B D G,P F J L,P R S T,P F K M,N D G I,N G J L,P M Q R,P E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k F Q S,k F I E,k J O I,k D Q F,k D Q I,k A J F,k D T G,k D Q M,k B D Q,k I R R,k E A D,k A J G,k I O L,k I O M,k I O E,k A F A,k D I S,k D E M,k A K K,k B R J,k E Q I,k A K J,k A I E,k D G A,k J T E,k F F E,k J T B,k J G S,k J T A,k D K B]),
  ([P E F J,N M R S,P F K M,P L O Q,P F J L],[k A A A,k A A B,k A A G,k A A K,k A A M,k F F Q,k B F Q,k D Q F,k A A F,k A M L,k D R K,k E B D,k J F O,k F G G,k F F B,k D Q K]), ([P K M R,P E F K,N E F J,P F K M,P B D G],[k A A A,k A A B,k A A G,k A A M,k E S I,k D L G,k A A F,k G E K,k A S S,k E B D,k D I Q,k F G G,k F L J,k D Q K]),
  ([N K M R,N M R S,P F J L,P K Q S,N I L O,P E F M],[k A A A,k A A B,k A A M,k B L G,k B F Q,k D Q F,k D T G,k B L E,k J F O,k D R K,k D T K,k F O R,k I O L,k B O B,k F I D]), ([N G J L,N J K Q,P R S T,P E F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J J O,k J O I,k J Q K,k J S J,k J T D,k D J M,k D Q T,k D R A,k B E O,k D Q F,k D T G,k E A D,k E B L,k E B F,k F D B,k I L A,k J R B,k A I A,k J R D,k D F I,k D F L,k J T F,k J T G,k J T J,k J T I,k D E M,k I O M,k E L G,k E T E,k F S J,k G E K,k G E Q,k B S B,k D I Q,k G O I,k F I K,k F J A,k D Q K]),
  ([P K M R,N D G I,P I L M,P R S T,P E F M,P M Q R,P M O S,P F J L,P G J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J J O,k J O I,k B D S,k D I J,k D D R,k D J K,k D Q F,k B M K,k F D B,k F E F,k I L A,k D T G,k E B L,k A T B,k A S T,k A I A,k B Q S,k A O I,k F Q S,k F M F,k F L J,k J T G,k D F L,k D Q K,k F G G,k F J A,k I J G,k I O O,k E I L,k E L G,k E T E,k I A I,k F S G,k F S J,k B Q Q,k B S B,k G G O,k G O I,k F S R,k G E Q,k B O I]), ([N J K Q,P E F M,P R S T],[k A A A,k A A B,k A A G,k A A M,k A A O,k J J O,k J O I,k J Q K,k J S J,k J T D,k J T K,k D L J,k D Q T,k D R A,k B F Q,k D Q F,k D T G,k E B F,k F K S,k B E Q,k A S S,k J R B,k F M A,k D R K,k B M D,k J T L,k D Q M,k J F O,k J S T,k F I E]),
  ([P M R S,P E F M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k F I E,k J O I,k J T M,k B F Q,k B M Q,k I S B,k B F O,k B M S,k D S L,k B E D,k B D Q,k I O B]), ([P A B D,P F M R,P J K Q,P E F M,N Q R T,P O S T,N K M R,P K O Q,P E Q R,N E F J,N A E F],[k A A A,k A A B,k A A J,k F S F,k E D K,k D B G,k G S I,k D Q S,k J G J,k J G O,k I K G,k I A E,k E D Q]),
  ([P F J L,P O S T,P J K Q,P K O Q,P E F M,N K M R,P M Q R,N M R S,P L O Q,P L O R],[k A A A,k A A B,k A A G,k A A L,k D L M,k B F Q,k D L G,k D L S,k D Q F,k J T G,k A S S,k J F O,k G L J,k I A O,k D R K,k A I D,k F M A,k I O L,k I S E,k D F I,k E L G,k E T E,k F I B,k I G O,k J T Q,k B O I,k G E K,k D I Q,k F I O,k F I Q,k D Q S,k J G O]), ([N K M R,P E F M,N Q R S,P J K Q,N M R S,N I L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k D S G,k B F Q,k D Q E,k D Q F,k B O A,k D T G,k E A T,k B F O,k B G J,k J F O,k B M T,k B E D,k F K Q,k D T K,k D T I,k E B F,k J T R,k D E I,k F F F,k F F G,k D Q S,k D S L,k J G O,k I O B,k F I B])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P E F J,N Q R S,P J K Q,P K M R],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A F,k A M L,k F F B,k F F G,k E B L,k D Q K,k F G G,k J F S,k I L A,k D S S]), ([N K Q R,N E F J,P K M R,N Q R S,P E F R,N I L O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B L A,k B L B,k D S L,k B F Q,k D L G,k D L S,k D Q F,k D Q G,k A A F,k B Q T,k D E I,k B O A,k E B F,k A S S,k G L J,k I A O,k J F R,k B G L,k D R F,k B M T,k F K Q,k A I D,k D J T,k D R K,k D T K,k F L S,k D T I,k D S S,k G Q J,k D F I,k I T E,k J F S,k J I Q,k A Q L,k D Q K,k E L O,k E T K,k E I K,k F I J,k G S G,k D I Q,k D B G,k G E K,k F S F,k B O I]),
  ([P A E F,P F K M,P E F R,P R S T,P L O S,P K M R],[k A A A,k A A B,k A A L,k E L R,k E K I,k D Q F,k D E M,k J A T]), ([P F K L,P J K M,P R S T,P E F M,P L O S],[k A A A,k A A B,k A A G,k A A K,k A A L,k J J O,k J O I,k J T M,k J T O,k D L G,k D L S,k D Q F,k D Q J,k J T S,k A S S,k F G F,k J A G,k J A T,k I T R,k F F B,k F L J,k B R A,k A Q J,k A Q I,k G L J,k D I Q,k A Q O,k E L R,k E T M,k E I L,k G E K,k I A D,k B O I,k D B G,k F S F]),
  ([P J K M,P K M Q,P R S T,P E F M,P L O S],[k A A A,k A A B,k A A J,k A A K,k A A L,k B J Q,k J J O,k J O I,k J T O,k K A D,k D L S,k D Q F,k A T T,k F F A,k I M S,k J T S,k D E M,k J F R,k A T S,k G L J,k E K M,k I G K,k J T I,k B O I,k E D K,k F S F,k G S G,k D B G]), ([N B D J,P A B D,P R S T,P E F R,P L O S,P F J L,P J K Q,P K Q R,N D J L],[k A A B,k A A J,k D B I,k D B G,k J A S,k I A E,k I K I,k E D Q]),
  ([P A E F,P L O S,P R S T,P E F M],[k A A A,k A A B,k A A K,k J J O,k J O I,k J T M,k J T O,k D Q F,k B A B,k J T S,k J F R,k B A A,k I S B,k E K M,k A Q I,k A O K,k K A B]), ([P A B D,P L O S,P E F R,P R S T,P J K Q,P K Q R,P L M Q,N E F J,N A E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k B S Q,k F S F,k B F Q,k A A F,k I T B,k K A F,k D R F,k A Q L,k G S J,k E D K]),
  ([N M Q R,P E F M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k J O I,k J T M,k J T O,k B F Q,k D L G,k D L S,k A A F,k E A R,k E B F,k E B L,k B A B,k J T S,k A S S,k D R F,k F K Q,k B A A,k J T T,k F L S,k D S S,k D T E,k A I F,k A M G,k D E I,k G L J,k D F T,k A I D,k I S D,k D F I,k A Q I,k K A A,k F I Q,k F J I,k D I Q,k J I Q,k D T K,k K A E,k K A G,k D M L,k K A I,k B O I,k G E K,k E S L,k E T B,k B T B,k B B A]), ([N A E F,P E F M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J J O,k J O I,k J T M,k J T O,k K A J,k B F Q,k D L G,k D L S,k A A F,k E A D,k J T S,k B F O,k A S S,k D R F,k B L B,k J T T,k B E D,k F L O,k B S Q,k G L J,k F K K,k D I Q,k F O L,k F S I,k B R J,k I O E,k E T E,k G E K,k B O I,k F S F,k D B G,k I A E,k E D O,k I J B,k D S F,k D T B,k F D S,k J B G]),
  ([P E F M,P R S T],[k A A A,k A A B,k A A K,k A A L,k A A M,k J J O,k J T M,k K A J,k K A K,k B F Q,k D T G,k E J M,k E L G,k K A G,k D E I,k D R K,k I O L]), ([P J K Q,P F J L,P F J M,P A E F,P R S T,P K Q R,P E J K,P F J Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k K A L,k F R E,k F J I,k I F F,k B A A,k B F Q,k D L G,k D L S,k D Q F,k A A F,k E J M,k E A D,k E L R,k E K M,k B F O,k A S S,k D R F,k G L J,k J A O,k J A R,k D E M,k B E D,k F L O,k J A T,k F K O,k D I Q,k B I O,k D J T,k D T K,k D S M,k G M J,k D I M,k G M Q,k J D A,k D S S,k F Q E,k J I Q,k D T B,k F O L]),
  ([N L O S,P I O Q,N F R S,N J K Q,N E F M,P A E F,P K Q R,P F J L,N I L O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B I Q,k D J T,k D T K,k D L J,k D L T,k B F Q,k D Q E,k A A F,k D F D,k D T G,k E J J,k B I O,k G M Q,k A S S,k D R K,k B D R,k A I D,k B G J,k D S S,k E J T,k F M A,k I O A,k D S G,k G L J,k D F I,k E K M,k D I M,k D E O,k J B O,k F Q Q,k F I K,k D Q K]), ([P I O Q,P E F R,P A E F,P K Q R,P R S T,N E F J],[k A A A,k A A B,k A A G,k A A L,k A A O,k E L R,k J J O,k K A L,k B F Q,k D L G,k D L S,k D Q F,k A A F,k A I F,k D E I,k D E J,k D E L,k D F D,k A S S,k G L J,k D R F,k D F T,k B D R,k K A M,k K A O,k J A S,k J A T,k J F O,k D G A,k D E M,k K A B,k E K M,k I L A,k I L B,k I M O,k D T E,k D I S,k J R D,k B R J,k E T T,k I R O,k G E K,k F R S,k E E L]),
  ([P E F R,N E F J,P R S T,P A E F,P K Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k J J O,k K A L,k K A Q,k B F Q,k A A F,k D E I,k D F A,k D K E,k E A D,k D R F,k A L O,k F R A,k F R D,k G M Q,k I M T,k D T A]), ([N F K Q,N E F J,N J K Q,P R S T,N E F R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J J O,k J T M,k D L J,k D L T,k B F Q,k A A F,k A I F,k D E I,k D E R,k D T G,k D F A,k D F B,k A S S,k G L J,k D R F,k A O J,k A O O,k I O A,k I M T,k I L A,k I L B,k I R O,k D G A,k D T A,k D I S,k D T E,k F R D,k F B I,k J B B,k E A D,k G I S,k I M O,k J R D,k B R J,k G E K,k F R S,k E E O])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N G I O,N A F M,N E K L,P D I L,P E K M,N D I O,N B E J,N A F J,P B D G,N E F M,P J K M],[k A A A,k A A B,k A A G,k A A L,k A A O,k D D F,k D L S,k I A T,k G B S,k B E A,k G E O,k A I D,k B R J,k D F K,k I B E,k D I Q,k F R S,k F S L,k G B Q,k B O M,k G F R]), ([P M R S,P B D G,P I O R,N J K Q,P I O Q,N E K L,P D I L,N A F J,N D I O,P E J K,N D E K,P F K M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A L M,k D G G,k F Q S,k J T M,k D J M,k D Q T,k A T L,k I A T,k D L D,k D G J,k D Q M,k D F B,k B K T,k A T A,k A I D,k G M R,k E O E,k F B I,k F M F,k D B G,k G I R,k D F L,k K A T,k J B O,k J D D,k I B E,k G B R,k G I Q,k F S K,k G E M,k B O M]),
  ([P G I O,P L M R,P D I L,N E F R,N D I O,N A F K,P E J K,P E G J,N B F K,P I O S,N L R S,N J K Q,P I O Q,P I O R],[k A A G,k A A L,k J E D,k J B O,k A A F,k G S S,k G S Q,k F T Q,k G F F,k D B K,k D J D,k I F D,k G A E,k G F K,k B O M]), ([P B D G,N I L M,N A F K,P E J K,N B F K,N E F R,N D I O,N L R S,N J K Q,P I O Q,P I O R,P F K M,P R S T,N E K L,N D E K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k A I T,k D G F,k D L J,k B F Q,k A A F,k A E B,k A G L,k D F F,k G M A,k I A T,k B G J,k A S S,k D R M,k D G K,k D J Q,k D R F,k D S S,k A I D,k G S R,k K B A,k D S G,k D T E,k I F E,k F L T,k I F G,k D Q K,k D F I,k F Q Q,k D K G,k K B B,k B E G,k B R J,k D F Q,k I F D,k D J D,k A K S,k G F L,k F S B,k F T O,k E G G,k F T R,k G L D]),
  ([N B D G,N J K Q,P R S T,P I O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J J O,k J T M,k D L J,k B F Q,k A A F,k D T G,k D E T,k A S S,k D R F,k B D A,k G M S,k B D B,k A O S,k G L R,k J R D,k F M A,k G L S,k D B I,k A F G]), ([N B E J,P M Q R,P I O Q,P G I O,P B D L,N E F R,N L M R,P F K M,P R S T,P M O R,P G J K,P B D I,N A F K,P A D I],[k A A A,k A A B,k A A G,k A A L,k A A M,k J J O,k K A L,k B D S,k D J K,k D Q F,k F D E,k B M L,k D T G,k A O J,k D F B,k A T B,k F R T,k G M M,k A I A,k G L O,k B D O,k F M F,k A Q M,k D F L,k F T M,k G E M,k I B E,k D Q M,k F Q S,k D L B,k D R R,k G I A,k I F B,k I D I,k D I T]),
  ([N E F J,P K Q R,P R S T,P A E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k K A L,k K A R,k B F Q,k D J K,k D L G,k D Q F,k D Q I,k A A F,k A B K,k A I F,k B L J,k E J J,k D T G,k D E T,k A S S,k B I E,k D R F,k E B D,k D F T,k A I D,k I F F,k K A S,k B B R,k E J A,k E K M,k F R A,k B B Q,k A I G,k D E M,k D E O,k D E Q,k E A D,k A Q M,k E M S,k F A S,k F Q L,k F Q T,k K B E,k G Q L,k G Q R,k I D J,k A E B,k A G L,k D T R,k D K F,k K B D,k F K Q,k F K R,k G M Q,k I B D,k E B F,k B S B,k D B A,k D F G,k F S D,k F S Q,k J B O,k E G E,k B O R,k K B F,k F T O,k G I S,k B Q D,k D G A,k G F F,k F M A,k D F I]), ([P I O Q,N B E L,P D G L,P E F J,N F K Q,P R S T,N J K Q],[k A A G,k A A K,k A A O,k K A L,k K B E,k I M O,k A A F,k G G B,k D D I,k B R J,k A O Q,k F T R,k G F I,k E E I]),
  ([P K Q R,P A E F,P R S T],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k K A L,k K B G,k A A F,k A B K,k A T E,k E J J,k D T G,k D E T,k A M L,k A M S,k E J M,k E J O,k E J R,k F T B,k F T K,k A I D,k B D A,k E K M,k I K S,k D R D,k J E I,k E J B,k E L B,k I M R,k D S R,k E G O,k E M F,k A I J,k G L R,k D F Q,k I O T,k D G K,k D I O,k J F D,k D T E,k G L G,k I F R,k D J D,k K B I,k E A D,k E O K,k J F E,k G E D,k I Q A]), ([P B E J,P L O R,P F J L,N D E J,P Q R S,P R S T,P L M Q,P J K Q],[k A A A,k A A B,k A A G,k B F Q,k D F T,k A A F,k G J T,k D R F,k F B J,k E T S,k I T E,k D G A]),
  ([N A B E,P M R S,P R S T,P J O R,P A E F,P Q S T,P L M Q,P L O R,N B E J],[k A A A,k A A B,k A A G,k A A L,k J T O,k K B J,k B Q G,k B Q I,k F S A,k B F Q,k D Q E,k D Q F,k A A F,k D E K,k F R J,k D R F,k I Q G,k B M Q,k I D F,k E L M,k I T I,k D E M,k A O F,k E K Q,k I F A,k J I E]), ([P E J L,P F Q T,N E F J,P B D G,P A B E,P L M Q,N E F R,P L O R],[k A A A,k A A B,k A A G,k I F I,k B F Q,k D L G,k A A F,k A S S,k D R F,k F L S,k I D F,k D I S,k E F A,k G E K]),
  ([P M R S,P B D G,P K M Q,P Q R S,P L O R,P R S T,P L M Q,P J O R,P A E F,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k J O I,k K B J,k B F Q,k D L G,k A A F,k A B K,k E J J,k D F B,k D F D,k D Q T,k A S S,k D R F,k A I D,k J B D,k B D R,k B J O,k E I Q,k E J M,k F L S,k E L R,k A I E,k D E I,k D E J,k D F I,k K B K,k F Q F,k A G B,k K B L,k K B M,k D D G,k G F L,k I T E,k D J D,k A Q M,k I B S,k I D A,k J D K,k D D E]), ([P B D G,P Q R S,P R S T,N I L M,P K M Q,P A E F,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k J J O,k J O I,k F R O,k K B J,k B F Q,k D L G,k A A F,k A B K,k E J J,k D E T,k D T A,k D Q T,k B G F,k A S S,k D R F,k D S R,k A I D,k B A B,k E I Q,k E J M,k F L S,k F R B,k F Q I,k A I E,k D E I,k D F I,k D R T,k D T I,k K B K,k K B O,k D T E,k I T D,k E L M,k F B J,k I B R,k I D F,k D I Q,k G F L,k G J Q,k D J D,k J D O]),
  ([N E J L,P A B D,P J K Q,P L M Q,P Q R S,P R S T,P F J L,P L O R,N D E J],[k A A B,k A A G,k A A L,k D G A,k D F T,k A A F,k I T E,k E O F,k F I G,k G D S,k G Q Q,k G A F,k D B K]), ([P Q R S,N I L M,P A E F,P R S T,P K M Q,P L O R,P E F Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k B O F,k J J O,k J O I,k K B J,k E L M,k B F Q,k D Q F,k A A F,k A T E,k B O E,k D E T,k D Q T,k B G F,k F R K,k I T I,k D R F,k D S R,k I S T,k K B Q,k E J M,k D R T,k D E M,k I Q J,k D A Q,k D E I,k D E K,k A O J,k E K Q,k G M L,k I T D,k I Q F,k D O R,k J I E])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P L M Q,P E J L,P R S T,P L O R,P A E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k J J O,k K A L,k K B J,k B F Q,k D Q E,k D Q G,k A A F,k F K Q,k D E T,k D Q T,k B K O,k D R F,k B G J,k D S S,k E J M,k F J L,k I D F,k K B S,k B M Q,k I T S,k D S G,k A Q M,k K A A]), ([N Q R S,N L M Q,N I L O,N E F M,N K Q R],[k A A A,k A A B,k A A L,k D S L,k D Q F,k D Q G,k J F R,k B G L,k D J T,k B I I,k G M Q]),
  ([N L M Q,P L O R,P R S T,P A E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k J J O,k K A L,k K B J,k D Q F,k D Q I,k E J J,k D F A,k D Q T,k K D A,k F R K,k A I D,k D E E,k B A B,k F R D,k F M T,k F Q I,k D T A,k D F S,k G M Q,k I B D,k I L A,k A L O,k D F G,k A O J,k D K F,k D E M,k I S M,k J D M,k F Q L,k E L M,k G Q F,k G Q M,k D I Q,k J J L]), ([P Q R S,P L O R,P A E F,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k B O F,k K B J,k K D B,k D L S,k D Q G,k A B K,k B O E,k D Q T,k F K Q,k K B T,k B K O,k E I Q,k E J M,k K B Q,k A I E,k D E I,k G L J,k K B R,k B O I]),
  ([P L O R,P A E F,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A O,k J J O,k K A L,k K B J,k K D B,k K D D,k D Q E,k D Q F,k D Q G,k A A F,k D E T,k F K Q,k D S L,k J F K,k J F R,k D J Q,k D S S,k B G L,k D T K,k I T S,k G Q J,k J I Q,k E L O]), ([N L O R,P R S T],[k A A G,k A A L,k J J O,k K A L,k A A F,k D J S,k D T I,k D E T,k G M Q,k F R B,k D S R]),
  ([P J K Q,N F J L,P Q R S,P R S T,N F Q R,N I L M],[k A A A,k A A G,k A A K,k A A L,k J O I,k K D F,k A A F,k D E I,k D E T,k K D D,k F F J,k I B A,k B D A,k D Q M,k B D B,k J I E,k J L T,k A O S,k D T E,k G A B,k J L Q,k D B K]), ([P A B D,P E F J,P R S T,P Q R S,N I L M,N F Q R,P K Q R],[k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k J J O,k K A L,k E O K,k F K F,k F R A,k K B J,k A A F,k A T E,k D T G,k A M S,k D E T,k D F A,k G D T,k D S R,k B D A,k F R D,k I O T,k B D B,k I D S,k D T A,k G A B,k I M Q,k J L F,k D B K,k E D E,k I J J,k I J L,k J F D,k G T E,k D O R]),
  ([N F J L,N F Q R,P R S T,N I L M,P Q R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k K A L,k K D F,k K D G,k A T Q,k D Q E,k D Q F,k A A F,k D E I,k A T E,k D T G,k D E T,k D F A,k K D D,k D Q T,k D E M,k G M T,k F R K,k B D A,k F R D,k F B T,k F K F,k F R A,k K D I,k A M K,k G M I,k D T A,k I D S,k I M Q,k J O G,k D J D,k B O I,k G A D,k G F I,k B R L,k E S B,k G K G,k J F E,k I Q A]), ([N F Q R,P Q R S,N I L M,P R S T],[k A A A,k A A B,k A A G,k A A L,k J J O,k J O I,k K D F,k K D J,k B F Q,k D L G,k D L S,k D Q F,k A A F,k D E T,k D F A,k K D D,k I T E,k B G F,k A S S,k F R K,k I T I,k D R F,k B D A,k F R D,k D R T,k B S T,k G M S,k I B B,k I T D,k B A J,k D T A,k A O J,k D B I,k G L J,k D T E,k F L S,k I M T,k I Q F,k F S F,k D I S,k J I E,k B O I,k E S O,k G E K]),
  ([P F J L,N B F Q,N E F Q,P Q R S,P R S T,P L M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J J O,k J O I,k K D F,k B F Q,k D L G,k D L S,k D Q E,k A A F,k G Q Q,k D T G,k D E T,k K D D,k A S S,k G M T,k D R F,k B S L,k D B K,k B D A,k G M I,k E M Q,k F F M,k F L S,k I D F,k I M T,k I B Q,k A I A,k A D G,k G L J,k F R A,k G A B,k D F I,k B T M,k D Q T,k B O I,k G J T,k I B R,k G F L,k D I Q,k A D A,k F S I]), ([P Q R S,N I L M,P R S T],[k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k J O I,k K D F,k K D K,k A A F,k A T E,k D T G,k D E T,k D F A,k K D D,k F B J,k F I G,k B D A,k F R D,k I B Q,k D T A,k G L R,k G Q Q,k K D L,k D B K,k B S Q,k G A B,k A O B,k B O I,k I M K,k I Q D,k D J D,k J F E,k G F I,k E S B]),
  ([P D G L,P K Q R,P I O Q,P E F K,P B D G,N E F L,N A E F],[k A A G,k A A L,k A A O,k G F I,k G A D,k G L R,k E S L,k B R J,k I M O]), ([N B E F,N F J L,P I O Q,P D I L,N J K Q,P R S T,P J Q R],[k A A A,k A A B,k A A G,k A A L,k A A O,k D B R,k J S J,k K B E,k K D F,k D Q E,k A A F,k A M Q,k D B T,k K D E,k G G S,k D L K,k B D A,k G G E,k A R J,k G M S,k B D B,k I A S,k J R E,k A O S,k F R Q,k A K K,k G F J,k A K J,k B O M]),
  ([N F J L,N I L M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K A L,k K D F,k K D M,k A T Q,k A A F,k D E I,k A T E,k D E T,k K D E,k E A D,k D E M,k D J Q,k D S R,k D S S,k A M S,k I B A,k B D A,k I O T,k D Q K,k D Q M,k B D B,k J F S,k J T T,k A O S,k B G B,k K B E,k D S A,k K D O,k K D Q,k D J D,k E R T,k E S B,k D R D,k J F D,k E S Q,k D T E,k I R K]), ([N F K Q,N D G L,N E F J,N A E F,P F J L,P L O Q,P F M Q],[k A A A,k A A B,k A A G,k A A O,k I O A,k B B F,k B F Q,k D L G,k A A F,k A T E,k A S S,k D R F,k I M R,k I L B,k B R T,k D I S,k F S I])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E F R,N A F K,N I L M,N B F K,N L R S,N J K Q,P F K M,P R S T,N D E K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k J T D,k K D F,k K D M,k D Q F,k A A F,k A E B,k D E T,k K D E,k E A D,k F R K,k I F J,k D S S,k A D G,k K B E,k I T S,k B T M,k A Q M,k G D K,k G Q L,k D A A,k K B D]), ([N D G L,P B E F,N J K Q,P R S T,N I L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J J O,k J T M,k K D F,k K D R,k D L J,k D Q T,k B F Q,k D Q E,k D Q F,k D Q I,k A A F,k A E J,k D T G,k D F A,k D F D,k K D E,k A S S,k B G J,k D J D,k D R F,k D S S,k G B A,k E S D,k K D S,k E Q Q,k E S L,k A I G,k A D M,k B S T,k B T A,k A D K,k F A S,k F Q L,k K D T,k E T M,k B D R,k J A T,k J B A,k D S G,k B T R,k D Q K,k J B R,k F L J]),
  ([P D G L,N J K Q,P I O Q,P B D G,N E F L,N A E F,N D J L],[k A A A,k A A L,k A A O,k G A D,k A K S,k D Q T,k G L R,k K D O,k B R J,k G L O,k J B O]), ([N J K Q,N I L M,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k J J O,k J T D,k K D F,k K D M,k K D R,k D J M,k D L J,k D R A,k B F Q,k A A F,k D T G,k D E T,k D F A,k K D E,k E A D,k A S S,k D R F,k D S S,k B D A,k K B E,k G M S,k I B B,k I T S,k B D B,k A M G,k A O S,k F R Q,k K E B,k B O O,k K D S,k K E A,k B B O,k B O T,k G E L,k B O M,k G R Q,k G E R,k F G M,k I J A,k D R D,k E G A,k G K Q]),
  ([P E F K,P B D G,N E F J,P F K Q,P J K Q,N Q R S,N I L O,P F K R,N E F M],[k A A A,k A A B,k A A G,k A O O,k A O F,k D L G,k I E T,k A S S,k K A A,k E S L,k F L O,k G E K,k D I Q]), ([P K Q R,P B D G,P R S T,N D G L,N I L M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J J O,k K A L,k K B J,k K D M,k K E D,k B F Q,k D L G,k D L S,k D Q F,k A A F,k A T L,k A K I,k A T E,k D T G,k E A D,k B A B,k E M O,k F F G,k F O I,k I R M,k A S S,k D R F,k D S S,k A T A,k B A A,k A D G,k I A O,k F L O,k G M S,k F M F,k K E E,k B T M,k F R Q,k D I Q,k B T A,k I F F,k B O O,k F S I,k G E K,k E R K,k B R J,k B R Q,k B R T,k A B B,k E T M,k G M K,k A B J,k J A Q,k J B A,k J D D,k B Q R,k D T K,k D K L,k J I Q,k F B K]),
  ([N K Q R,N E F J,N Q R S,N I L O,N I K M,P F Q R,N A E F,P A I K,N E F M],[k A A A,k A A B,k B L K,k D S L,k K D A,k D Q E,k G D J,k J G B,k A Q M,k B M Q,k K A A,k D S G]), ([P B D G,N I L M,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k J J O,k K A L,k K D F,k K D M,k K D R,k K E D,k B F Q,k D L S,k D Q E,k D Q F,k A A F,k D T G,k A I L,k D E T,k K D E,k E A D,k B A B,k B F O,k B G J,k B T T,k D R F,k D S S,k B D A,k B A A,k A E F,k G O L,k I B B,k I T S,k B D B,k A I E,k G L J,k B B O,k K E G,k A O S,k D F T,k K E E,k F O I,k K E F,k E T Q,k I F F,k B S T,k E R F,k G A D,k G F I,k G M L,k G F L,k B R J,k E T M,k J D F,k J A T,k F J K,k D Q A,k J I Q]),
  ([N I L M,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k J J O,k K A L,k K D F,k K D M,k K D R,k K E D,k K E I,k B F Q,k D L G,k D L S,k D Q E,k A A F,k A I L,k D E T,k K D E,k B F O,k A S S,k B G J,k B T T,k D R F,k D S S,k A E F,k G M S,k G O L,k I B B,k I T S,k A I E,k G L J,k K E G,k D F T,k B O I,k F L O,k I F F,k F S F,k D B G,k K A F,k G M R,k I A E,k D T K,k D M L,k E D Q,k J I D,k I K J]), ([P R S T],[k A A A,k A A B,k A A G,k A A L,k A A O,k J J O,k K A L,k K D F,k K E J,k D J K,k K D E,k G M Q,k I K S,k B S B,k A M S,k F S J]),
  ([N B D G,P K Q R,P M O R,P L O Q,N E F M,N A E F,N E F J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K E K,k B S Q,k B F Q,k D L G,k D L S,k A A F,k E B O,k A S S,k G L J,k D R F,k F O G,k B O I,k D A G,k D A I,k G M S,k F S F,k F L F,k D B G,k D B I,k G M R,k F M A,k I O A,k D Q K,k D A L,k F G K,k B T A,k G L O,k F Q O,k J B O,k E A G,k B J F]), ([N I O Q,P F Q R,P L O Q,N E F J,P B D G,N A E F,N J K Q,N E F M,P F K M,P M O R,P F K L],[k A A A,k A A B,k A A G,k A A M,k K E K,k A D J,k B T F,k D L J,k D L T,k B F Q,k D Q F,k A A F,k B J I,k E A D,k B T M,k A S S,k F S M,k D R F,k E A G,k A D D,k G B D,k F B F,k F Q J,k F Q O,k D A B,k D Q K,k F M A,k G I R,k B T J,k I B E,k D I Q,k J B R,k G E K,k D J E,k E T J,k G F L,k I D G]),
  ([P D G J,N D G L,P L O Q,N J K Q,N E F K,N A E F,N E F J],[k A A L,k F S I,k G L O,k B R T,k J B R]), ([N A D G,N D G J,P L O Q,N D J L],[k A A A,k A A B,k A A G,k A B S,k B R O,k D L G,k B S I,k A S S,k F M A]),
  ([N J L O,P I O Q,P E G K,N D E G,P F K M,P B D I,N I L M,N E F M,N E F Q,N D G J,N A E J],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k A O J,k D I S,k B F Q,k D J K,k D L G,k D Q G,k A A F,k D F A,k E B O,k D E M,k A S S,k D R F,k F Q K,k F L S,k I B F,k D R L,k D T A,k G E M,k F B G,k F Q R,k G I Q,k J D E]), ([P F K Q,P K Q R,N E F M,P L O Q,N E F J,N A E F,P D I L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K E K,k B B R,k A D J,k B T F,k B F Q,k D J K,k D L G,k D L S,k D Q F,k A A F,k A T L,k G M Q,k E B O,k B B Q,k A S S,k F S M,k I A O,k B D A,k D R F,k A T A,k D S R,k F B D,k F G K,k F O G,k A D D,k A I D,k B D B,k G M S,k F M F,k F M J,k K E L,k B S T,k B T A,k A O S,k B T K,k F R Q,k K E M,k K E B,k D J D,k K E O,k D I Q,k K E Q,k F S T,k G R M,k B O M,k G E L,k A B B,k E T J,k A B D,k K E R,k F M A,k B T J,k G F F,k I B E,k B Q F,k D Q L,k I D A,k F Q R,k D T A])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P K Q R,P L O Q,N E F J,N A E F,N E F M,P D I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k B S Q,k B T F,k B T G,k K E S,k B F Q,k A A F,k G M Q,k E B O,k B B I,k B T D,k K D S,k B D A,k D R F,k D S R,k G M L,k B D B,k I M T,k K E L,k A O S,k D O O,k G F I,k K D O,k J A E,k E A E,k E S S,k J I K]), ([N J L O,P O R S,N E F L,P F K Q,N A E F,N E F J,P D G L,N D J L],[k A A A,k A A B,k A A L,k A A O,k A K S,k D B I,k D K S,k D Q F,k G L R,k F S F,k F Q J,k J G D,k B O I,k B S T,k G E K,k E S M]),
  ([N I O Q,P D G L,P L O Q,N A E F,N E F J,N E F M,P M O R,P J K Q,P F K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k A D J,k B S Q,k B T F,k B F Q,k D L S,k A A F,k B J I,k D M A,k B T M,k G L J,k D R F,k E A G,k I L L,k G M S,k F B F,k J A M,k A O S,k A K S,k K F A,k F O Q,k E A F,k F J J,k J G E,k D Q K,k G I R,k G M R,k D B G,k F S F,k B O I,k J M A,k G E K,k I D G,k E T L]), ([P E F Q,P B E F,P M O R,N M Q S,P F M O,N I L O,P J L O,P F J L],[k A A M,k K E K,k E B O,k E T J,k I T E,k D T I,k D T J,k J A M,k J I R,k E T L]),
  ([N E F Q,P G I O,N K Q R,N A D I,P I O Q,P D G K],[k A A L,k G Q G,k G Q L,k J D Q,k B S F]), ([P O R S,P K M O,N M Q S,P J K Q,N I L O,P M O R,P J L O,P F J L],[k A A K,k J G E,k F O S,k F O J,k D T J,k J I R]),
  ([P J L O,P D G J,P E F Q,N G L M,P G I O,N M Q S,N I L O,N E F M,N A E F,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E K,k D O Q,k B T F,k B S Q,k F S I,k D L S,k A A F,k D T G,k E B O,k F K Q,k G L J,k B F I,k B J T,k D O L,k D O M,k I O A,k D J Q,k B R I,k K F D,k K E S,k G E K,k D Q T,k B O I,k F S F,k D B G,k G M R,k D Q K,k J G M,k J G R,k K F F,k D O T,k E A G,k I T E,k J D S,k I I Q,k I K M,k F O O,k E D L,k E D R,k E A B,k G S E,k I A L,k J D G]), ([P D G L,N I L O,N E F J,N A E F,N E F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k B S Q,k B T F,k B F Q,k D J K,k D L S,k D Q E,k A A F,k G M L,k D T G,k A K G,k E B O,k F S J,k G L J,k G M T,k B D A,k D R F,k D O L,k K E T,k A L E,k B D B,k G M S,k D Q T,k I Q J,k A O S,k A K S,k K F B,k G A D,k B R J,k J D F,k K F E,k F O M,k K F G,k D B I,k K F A,k F S F,k E A G,k B O I,k I S M,k G E K,k E T J]),
  ([P B E F,N J L O,N A E F,N E F J,N I L M,N D G L,P F M R,P J O R,P L O R,P E F Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k K E K,k B F Q,k D L G,k A A F,k A T E,k E B O,k A S S,k D R F,k E T J,k B D O,k I S T,k D T A,k B R T,k F L S,k F S I,k D I S]), ([N J L O,P I O Q,N E F M,N E F J,P D I L,N A E F,N D G L,P J O R,P L O R,P E F Q],[k A A A,k A A B,k A A G,k A A L,k B T I,k A K F,k B F Q,k D J K,k D L G,k A A F,k G M Q,k A S S,k D R F,k K F J,k G M S,k G E L,k A M B,k D B I,k A M A,k F S F,k B O I,k B O M,k B O R,k G E K,k G G Q,k D I S,k G R R,k F L S]),
  ([N D G J,P I O R,P J K Q,N B E Q,P M O T,N B D I,N A E F,N E F G,N E F M,N G J L],[k A A A,k A A B,k K E K,k A D F,k A L A,k D A L,k D I Q,k B T J,k A K T,k F R Q,k I B E,k B O M,k B O O,k D Q K,k G J I,k J G R,k G T K,k F I T]), ([N O R S,P E F Q,N E F M,N A E F,N E F J,P D I L,P L O Q,N D G L,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K E K,k B S Q,k K E T,k A K F,k D R T,k D J K,k D L G,k D L S,k A A F,k B Q T,k G M Q,k E A G,k E B K,k E B O,k D Q T,k A S S,k I A O,k D S T,k B J I,k K F K,k F M A,k I T E,k A Q M,k E T J,k A Q L,k B O T,k G E L,k E I J,k E F S,k K F L,k F S I,k G E K,k G S E,k B R J,k B O I,k J D I,k F S F,k D B G,k G M R,k D M L,k J G M,k J G R,k I K M,k I A L,k E D R]),
  ([P D G J,P E F Q,N E F J,N E F M,N I L O,N A E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k A Q G,k B S Q,k B S R,k B T F,k F S I,k K F I,k B F Q,k D J K,k A A F,k G M J,k D T G,k A T E,k E B O,k A D A,k A K I,k A K R,k B R S,k B R T,k B G F,k F S J,k K D S,k A D B,k J D B,k B S B,k F Q D,k G M Q,k K E S,k K F M,k D S R,k D T A,k D Q T,k F M Q,k F M M,k D A B,k K F D,k K F F,k G E K,k D Q K,k B O I,k G M R,k F S F,k D B G]), ([P E F Q,N I L O,N E F J,N E F M,N A E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A Q G,k A D J,k B S Q,k K F I,k K F O,k B F Q,k D J K,k D L G,k D L S,k D Q F,k A A F,k D T G,k D I Q,k B G F,k F S J,k A S S,k F S M,k D R F,k K D S,k B S B,k A D D,k G B D,k G M Q,k K E S,k K F M,k D S R,k D Q T,k F L Q,k J G D,k J G E,k D A B,k D Q K,k F M A,k I B E,k B T J]),
  ([N D G J,N A B D,N D J M,P F M Q,N K Q R,N D J L,N I L M,P M R S,P L O Q,N D E G,N E F Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E K,k A K S,k D Q T,k D I Q,k D J K,k D L G,k D Q F,k A A F,k A T L,k A T E,k E B B,k B A B,k G Q M,k I B R,k A S S,k D J D,k D K R,k A T A,k B A A,k A K L,k D F I,k F M O,k F M F,k A O M,k F L S,k F M A,k B I J,k D F L,k D E M,k D T A,k D K S,k D T O,k B L B,k F B G,k F Q J,k F M B,k D J B,k E A G,k G I Q,k G T M,k G E M,k B O M]), ([N I L O,N E F M,N E F J,N A E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k B S Q,k B T G,k K F I,k K F Q,k B F Q,k D J K,k D Q F,k A A F,k A T L,k D T G,k G M F,k B F O,k F S J,k B I E,k D J D,k D R F,k A T A,k G Q R,k K D S,k A I A,k B S A,k B S B,k B S E,k G B A,k G M S,k F M F,k G Q I,k G M Q,k K E S,k G Q K,k B I B,k D Q T,k B I A,k G Q M,k B J B,k B S G,k D B G,k E A B,k G A T,k F S F,k K F R,k F S I,k A B T,k B R Q,k B R T,k B S M,k G Q G,k J D R])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P B E G,P E G K,P I L O,P F M O,N I J M,N D E G,N B F K,P G J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k A G D,k G F F,k D L G,k A A F,k F L A,k A F R,k D F J,k A S S,k E B D,k E B K,k D E O,k F M D,k D R O,k F B F,k F Q O,k G I Q,k J B K]), ([P J K M,N B E G,N D I L,N A E G,N E F M,P G J K],[k A A A,k A A B,k A A L,k I B E,k D J K,k G M R,k G E M,k D B G,k B O K,k F S K]),
  ([N E F Q,N E F M,N A E F,P D I M,N A E G,P I L O,N D E G,P K O Q,P E J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k B T F,k I D E,k B T S,k A A F,k A T L,k F L A,k I L O,k D Q R,k J B I,k G B B,k B I F,k E B D,k A T A,k E B K,k I B O,k G M Q,k I B D,k I L A,k G Q S,k F B B,k F M I,k B T L,k K F T,k B Q D,k K G A,k F S S,k D Q K,k F Q O,k I D K,k D B M,k G I B,k G A S,k B O K]), ([N E F M,N E F J,N A E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k A D J,k K F S,k B F Q,k B T S,k D J K,k D L G,k A A F,k E B O,k B T M,k E M L,k F D D,k F E G,k F L A,k B F O,k G B B,k F S J,k A S S,k B I F,k E B D,k A D D,k A I A,k E B K,k B S A,k B E F,k G M Q,k I L A,k G M O,k F L D,k B S D,k A O J,k B G O,k B S E,k I S L,k D S J,k K G B,k E T J,k G E L,k B O K,k F R Q,k F S F,k D B G,k G M R,k D Q K,k J B G,k F Q O,k G L O,k D R O,k D A M,k F M D]),
  ([N M O R,P K M O,N B D G,P G J K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B D S,k D L G,k A A F,k F K I,k A S S,k D S R,k E B D,k B F R,k I L A,k D R O,k F G G,k F M D,k G L O,k D A M]), ([P K M O,P O R S,P F J O,N B D J,P A B D,P G I O,P F J L,P G J K,P E F M,N B D G,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E K,k K G E,k B G Q,k B F Q,k D L G,k A A F,k D T Q,k E B O,k E O G,k F G T,k F K B,k F Q O,k J G E,k B F T,k A S S,k D R F,k B K R,k G B T,k I L R,k A O G,k I L A,k D R S,k F L Q,k D T G,k D Q T,k F G K,k I M O,k I M T,k I O A,k E A E,k D T A,k D B I,k J I K,k G D E,k G O D,k E D D,k E D E,k I I F,k I J K,k G R E,k J A A,k B S K]),
  ([N F M O,P J K M,P G J K,P E F M,P F J L,N B D G,N L O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k B F Q,k D L G,k D Q I,k I L R,k D R J,k A S S,k B I M,k D T G,k F E M,k F L I,k I L T,k D T O,k I O L,k B Q S,k D A L,k J F L,k A Q F,k G O R,k A Q E,k E I I]), ([P O R S,P A B D,P E F M,N B D G,P G J K,P F J L,P F J O,N B D J,P G I O,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k K E K,k K G F,k B F Q,k D D R,k D L G,k D Q F,k D Q I,k F L E,k D T Q,k D Q K,k A S S,k B J A,k B E S,k F L J,k F L K,k E A B,k F M D,k J F T,k K G G,k F G R,k F G T,k I E K,k B K S,k D R O,k E D F,k D Q R,k G G K,k G O R,k F L M,k D A L,k J F Q,k D R M,k I R T,k J E A,k I I O,k G S F,k E D L]),
  ([P G J L,P A B D,N A E F,P B I L,N D K M,P K M O,N M Q R],[k A A A,k A A B,k A A G,k A A M,k B F Q,k D L G,k A A F,k A S S,k D R F,k E B D,k F L S,k I L B,k D T A,k F G G,k G G O,k F S R]), ([P A B D,P G J K,N A E F,N E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E K,k B S Q,k B S S,k F S F,k K G D,k D D R,k D L G,k D L S,k D Q F,k A A F,k E B O,k F S G,k A S S,k G L J,k I A O,k E B D,k F R Q,k D A F,k D A G,k D A I,k F L D,k F L F,k K G I,k E A G,k E B K,k B J F,k I R S,k I S M,k F L A,k I M O,k I O E,k A Q I,k B Q Q,k F I A,k A Q L,k J F F,k E D K,k F L I,k D Q K,k G S L,k K G J,k D A L,k G L O,k G S E,k F G K,k D Q T]),
  ([P D G J,N G J L,P K M O,P G J K,N E F J,N A E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k F D O,k B S Q,k B S R,k F S I,k K G K,k D L S,k A A F,k G L O,k E B O,k D Q L,k G L J,k D O A,k E B D,k B O I,k B R I,k B R J,k B A G,k F G G,k E R A,k E R B,k E R D,k G E K,k F L D,k I L A,k D Q T,k D R D,k D R E,k B I D,k E S L,k E S Q,k E S S,k D T G,k I M T,k I R J,k I O A,k D T A,k E A G,k D O B,k F B Q,k J A B,k G J E,k B T E]), ([P E F K,P B D J,N A B D,N E F J,P J L O,P K M O,P G J K,N I M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k D J K,k D L G,k D L S,k A A F,k D E I,k D T Q,k E B O,k A S S,k I A O,k B J T,k F G G,k A I D,k I L A,k I L B,k B I D,k D S R,k D S T,k D F I,k D T G,k J G R,k I O A,k F I T,k F G K,k D Q T,k F I R,k J G E,k D T I,k E A G,k I R Q,k I T E,k A O O,k E S Q,k A Q L,k B O T,k G E L,k E F S,k B O M,k G J I,k G T K]),
  ([N G J L,P K M O,P G J K,N E F J,N A E F],[k A A A,k A A B,k A A G,k A A M,k A A O,k K E K,k B E M,k A D J,k K G D,k K G K,k K G L,k D J K,k D L S,k A A F,k I K R,k A L A,k B R O,k D I S,k F S M,k E B D,k A K T,k D J D,k A D D,k F M G,k B O O,k B E E,k B T J,k F L D,k K G M,k B T B,k F S T,k B B A,k E T B,k G E L,k G E R,k B O K,k B O M,k G O I,k D S R,k D S T,k F G T,k J G R,k E A G,k F I T,k G T K]), ([P K M O,P G J K,N E F J,N A E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k K G D,k K G K,k K G O,k B D S,k B F Q,k D J K,k D L G,k D L S,k A A F,k E B O,k A T B,k A S S,k G L J,k D R F,k E B D,k B O I,k F L S,k I L B,k B K R,k F M G,k B B D,k F G G,k F Q R,k B B A,k D T A,k E T B,k G E L,k G E Q,k B O K,k G O I]),
  ([P G J L,P M R S,P E F M,N K M Q,N A B D,N E F J,N J M O,P J L Q],[k A A A,k A A B,k A A G,k A A M,k K E K,k B F Q,k B T S,k D J K,k D L G,k D L S,k D Q F,k D Q I,k E A K,k E B O,k A S S,k I A O,k I O G,k F I A,k J F F,k D R J,k E B K,k F M A,k I L T,k E T B,k F G R,k F G T,k B O T,k G E L,k E B J,k D R O,k B O K,k F I D,k G A R,k J F L,k D R M,k D T O,k I R T,k G T O,k I I O,k G J J,k E F T]), ([P F M O,P G J K,N A F G,P E F M,P J K M,N A B D,N E F J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K E K,k A Q B,k B E S,k B F Q,k B T S,k D J K,k D L G,k D L S,k D Q F,k D Q G,k D Q I,k A A F,k E B O,k A Q A,k A S S,k I A O,k E B D,k F L I,k F L J,k F L K,k B D K,k E L E,k E T B,k F G R,k F M D,k E A S,k J G A,k F I A,k A D D,k B O T,k G E L,k D R L,k J F F,k E F M,k B O K,k K G R,k E B K,k G I K,k B T J,k F G T,k B Q M,k B K S,k D R O,k A B G,k D Q R,k G A R,k F I O,k J F Q,k D T O,k G T O,k I S L,k G J R,k E G F])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P G J K,N E F J,N A E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k A D J,k B S Q,k K G D,k K G K,k K G Q,k B F Q,k D L G,k D L S,k D Q F,k D Q G,k E B O,k D Q K,k E A O,k A S S,k F S M,k G L J,k B E S,k F L I,k F L J,k F L K,k A D D,k K G S,k B O I,k F M D,k E A S,k J G A,k I L R,k I L S,k E Q T,k D R L,k D T G,k D Q R,k K G R,k B T J,k D I S,k I O L,k F I A,k B L D,k J F F,k D Q T,k D T I,k D T J,k F I R,k J F M,k J G Q,k F I D]), ([N L O R,N M Q S,P B E F,N I L O,P G I O,P O R S,P M O R,P F J L,P E F Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k B I M,k D T J,k B F Q,k D Q I,k D T G,k E B O,k D T O,k J I R,k D R J,k J F L,k E T L,k I O A,k J A J,k J A L,k D E M,k D Q T,k E S G,k K F F,k I L J]),
  ([P F M Q,P O R S,P F J L,P B E F,N F M R,P G I O,P M O R,P E F M],[k A A A,k A A B,k A A G,k A A L,k A A O,k B D M,k A Q F,k E T F,k B F Q,k D Q F,k A A F,k I L R,k D R F,k K I A,k F Q J,k J G D,k J I M,k D E M,k I M T,k E S M]), ([P O R S,P B E F,P F L M,P F J O,N G J L,P G I R,P F J L,P G I O,P E F M,P M O S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B M M,k E T D,k D Q F,k F L E,k E T I,k I L R,k I Q Q,k B J G,k D T G,k K I B,k B E L,k I O E,k I O L,k I O M,k I Q S,k E A E,k D O B,k D E M,k J F T,k E S J,k I L J,k I M E,k F B O,k J I K,k G J E,k E S S,k D E S,k J A B]),
  ([P B E F,P E F M,P G I O,N I Q R,P F L M,P F J O,N G J L,P G I R,P F J L,P G I S],[k A A G,k A A M,k K E K,k A A F,k E A I,k E B D,k E T B,k I T M,k K I D,k E A G,k B J F,k I S M,k I O E,k E T J,k A Q F]), ([N O R S,P A B D,P D J K,N G J K,P E F M,P G I O,N I Q R],[k A A B,k A A G,k A A J,k A A O,k K E K,k D M I,k A A F,k E A G,k E A I,k E B K,k B J F,k I R S,k I S M,k J D I,k I O E,k J B O,k A Q I,k A Q F,k F I A,k F E A,k A Q L,k J F F,k E D K,k G S G,k D M L,k J B G,k D S T,k J G M,k J G R,k I K M,k I A L,k E D R]),
  ([N F K Q,N M Q R,P F J L,P F M Q],[k A A A,k A A B,k A A G,k A A O,k B B F,k B F Q,k A A F,k I L A,k D R F,k D T A,k I M T]), ([P K M O,P F K Q,P F J L,N B D J,P O R S,N D E K,N M Q R,N I M O,N G J K],[k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k B E Q,k D B G,k A A F,k D T Q,k E B M,k D O A,k F D R,k J B G,k B I D,k D S R,k D T A,k F K B,k F Q O,k F O M,k G O D,k D E O,k D B I,k F G K,k K F F,k D M R]),
  ([N I K M,P E F K,P L R S,P F J L,N D E M,P E F M,P O R S,P M O R,P F K M,N B D J,P J K Q,P E J K,P A B D,P J K M,N M Q R],[k A A A,k A A B,k A A J,k A A K,k D S E,k D B G,k D Q F,k E K G,k F F A,k E J G,k G S G,k K G K,k E D L,k E D M,k B E Q,k I I L,k I I T,k D S I,k J F T,k I J T,k D O B,k J A F,k G Q A,k B S J]), ([N K M Q,P K O Q,P E F M,P F M Q,P J K Q,P D J K,P A B D,N I L O,P L R S],[k A A A,k A A B,k A A J,k A A M,k K E K,k D Q F,k D Q I,k E B O,k J F L,k F I A,k F I D,k I I M,k J F F,k E D L,k D T J,k G S I,k D Q R,k J G I,k J G Q,k I K L,k I A K,k E D R]),
  ([P M O R,P F K M,P F J L,P E F M,P O R S,P A B D,N B D J,P J K Q,P E J K,P J K M,P F M Q,N I O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E K,k F G T,k A Q F,k B F Q,k D B G,k D Q F,k D Q I,k A A R,k E B O,k I L R,k A Q E,k B F O,k E E Q,k F I A,k B G K,k B I K,k E D F,k B E D,k D S J,k D T O,k K I K,k F K J,k G S G,k K I J,k E D L,k E D M,k D B S,k I I R,k J A I,k D S I,k I J T]), ([N E Q S,N K M Q,P E F M,P F M Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k K E K,k A Q F,k I I M,k D Q I,k E B O,k J F L,k I I Q,k D T O,k I S L]),
  ([P F M Q,P A B D,P E F M,P G I R,P F J L,P O R S,N B D J,P E J K,P G I O,N I M O,N G J K],[k A A B,k A A G,k A A J,k A A M,k A A O,k K E K,k A Q F,k B E Q,k D B G,k D I Q,k D M K,k F L E,k D T Q,k E B O,k B E O,k B J A,k F I A,k B E B,k E A B,k K I G,k A O L,k E D A,k K I I,k D M L,k I L J,k A L S,k F D T,k A L B,k B L D,k D M R,k K I L,k B K S,k D S D,k I Q Q,k D M Q,k F K J,k F G R,k K I M,k E D L,k G S F,k G S I,k J D T,k J F Q,k D T O]), ([P J K M,P D J L,P Q R T,P M Q R,P E F K,P A B D,P K M S,P E J K,P D J K],[k A A A,k A A B,k A A J,k A A K,k I I J,k I A J,k B F Q,k D Q G,k I T T,k E D G,k E D R,k I K K,k I K Q,k J I I,k G R D,k D R L]),
  ([N E F J,N A E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E K,k A D J,k B S Q,k B S R,k B S S,k K G D,k K G T,k B F Q,k D L S,k D Q F,k A A F,k E B O,k B T M,k B E Q,k D I Q,k G L J,k D R F,k E B D,k F S I,k B A G,k B R I,k B R J,k B R K,k B R L,k B R M,k F L D,k F L F,k I R E,k K I E,k G E K,k B O I,k F S F,k D B G,k K I F,k K I O,k B D I,k I O E,k I Q S,k I L Q,k I L R,k I Q Q,k E A E,k D R S,k D T G,k I O L,k I O M,k D B I,k D O B,k B S T,k J F T,k K I Q,k D M L,k D M M,k E O G,k F K B,k J I K,k G B T,k G D E,k G O D,k E D D,k E D E,k I I F,k I J K,k G R E,k J A A,k B S K]), ([N G I O,P O R S,N D E M,N B D I,P M Q R,P E F J,P A B D,N E K L,N B D G],[k A A A,k A A J,k A A K,k A A M,k A A O,k K E K,k D A G,k D M A,k E B O,k G M A,k E D D,k I I D,k I I F,k J E F,k G R B,k D B E])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P D E K,N L O R,P A B D,N A E F,P L O Q,N B D G,N D E M,P M Q R,P J L O,P K Q R],[k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E K,k E D A,k E D D,k A I I,k E B O,k I E D,k A M K,k I I F,k E B R,k G R F,k G L T,k D B L,k D A J,k G A B,k I Q L,k I D S]), ([P O R S,N F M Q,P A B D,N A E F,P L O Q,P M Q R,P K Q R,P K M Q,N B D I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k K I R,k B B G,k B F Q,k D Q E,k A A F,k B M K,k E B O,k D R F,k E O I,k F K D,k G B T,k A R T,k I B K,k I A T,k F R Q,k K I S,k I L G,k I L L,k I M O,k E A E,k J I K,k F F L,k J E M,k J E Q,k K I T,k I L I,k G O B,k G O A,k D I E,k D A D,k G D A,k G R K,k D B L,k G A B,k G A G,k I D S,k E M D]),
  ([N O R S,N I L M,P A B D,P M R S,N D E J,N E K L,N B D G,N L M Q,N F K Q,N F J L],[k A A G,k A A J,k A A L,k A A M,k A A O,k K E K,k I A T,k D Q D,k E A G,k D E D,k B F M,k B J I,k I O Q,k I M G,k I M O,k D A G,k G L R,k G L T,k G M A,k F G Q,k E D D,k B I J,k I I E,k D T O]), ([N J K M,P A B D,P M Q R,N A E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k K I R,k D Q L,k D Q M,k B F Q,k D Q E,k A A F,k B M K,k E B O,k A M L,k B L B,k D R F,k B M R,k E O I,k F K D,k F Q R,k F R I,k A M K,k F G K,k B M O,k A E G,k G B T,k A R T,k I B K,k I L A,k E B R,k I A T,k B I F,k D J Q,k F R Q,k D T G,k G A L,k K J B,k K I S,k K J A,k I M O,k F I A,k E A E,k A M Q,k J I K,k D G B,k F F L,k J E Q]),
  ([N F K Q,N E K L,P F L O,P L O Q,P A B D,P Q S T,N A E F,N L O R,N D F K,P G I S],[k A A M,k K E K,k D I B,k G R I,k E B O,k D B L,k G A B,k G A G,k I D S,k E M D]), ([N A E M,P B D F,N F M Q,P A B D,N L O R,P J K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k G B G,k B F Q,k A A F,k G B M,k D F A,k B M E,k I O D,k D R J,k E B D,k A D O,k D K A,k B D K,k K I R,k G Q B,k D T G,k F F Q,k G R K,k G A J,k D B L]),
  ([N D E M,N L O R,N A E F,P A B D,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k K I R,k K J D,k B F Q,k B M K,k E B K,k E B O,k G O K,k I B A,k D R J,k F G T,k F I A,k I L R,k D T G,k F F Q,k A J R,k D A D,k D I E,k K J F,k E M G,k G R F,k I E J,k D B L,k G A B]), ([N L O R,P A B D,N A E F,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k K I R,k K J D,k K J G,k B F Q,k B M K,k E B K,k E B O,k I B A,k I B G,k I B J,k E D F,k E D G,k D R J,k F G T,k E B S,k E B T,k I E F,k I L R,k D Q T,k D T G,k I I K,k I E M,k G R A,k G L T,k I A S,k D B L,k F R Q,k G A B,k D A J,k I D S,k I Q L]),
  ([N E K L,N G I O,N A E F,P A B D,N D E K],[k A A G,k A A O,k G M A,k I A T,k D A G,k F R Q]), ([N B D G,N G I O,N A E M,N B E M,N F K L,P J K M,N D E M,N G J L],[k A A A,k A A B,k A A K,k A A O,k D A G,k D A L,k D L S,k A T T,k G O K,k G M D,k G O R,k A T S,k D D L,k G B L,k G I D,k F S E,k G E J,k B Q L]),
  ([P A B D,P M Q R,N A E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K E K,k K I R,k K J D,k K J I,k B F Q,k D L G,k D Q F,k D Q G,k A A R,k E B O,k A M L,k F F D,k I B A,k I B J,k B M F,k A S S,k A M K,k F G E,k J F T,k J G A,k F I A,k E B T,k E A G,k D R L,k B J I,k I O G,k I O E,k K J J,k E M A,k I E O,k A D R,k E D F,k E F O,k E M G,k K J K,k F R Q,k F S L,k F E M,k D I Q]), ([P E K L,N G I O,N A B D,P E F J,P M Q R,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k B F Q,k D L G,k D Q E,k D Q F,k D Q G,k A M L,k B E G,k E B O,k B F O,k A S S,k A R T,k D O S,k F J T,k B E D,k A O F,k F K D,k F A E,k F G D,k I E O,k D R L,k F I A,k D Q L,k G E T,k E M G,k F A K,k I O D,k I O G,k A T T,k A K K,k B R J,k G I J,k D K A,k A T S,k A K J,k B O M,k G F T,k G G A,k F F Q,k G B J,k D I S,k F S B]),
  ([P J K M,N E K L,P E F J,N A B D,N G I O,P M Q R,N D E M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k B F Q,k D Q G,k A M L,k E R R,k F F D,k G O K,k I B A,k I B J,k I A T,k E B O,k B F O,k A M K,k A J A,k B O T,k F I A,k J G A,k G M A,k E F D,k I O D,k D R L,k A K K,k D I L,k B I R,k D K A,k A K J,k B G M,k B I L,k B O M,k D S O,k G F M,k G F R,k A G I,k E F L,k E F O,k I F S,k I E G,k D G R]), ([N J M Q,N D E J,P D I L,N E M Q,P L O Q,N A K M,N F J L,N E F G,P B D F,N B K M,P E F J,P G O Q,P B D I],[k A A A,k A A K,k A A L,k D G D,k G F T,k D E D,k G J G,k I M B,k D Q L,k G I T,k G J D,k A S E,k D G R,k B O T,k I E D,k G D D,k G F M]),
  ([P J M Q,P B E M,P E F J,N E F G,P M Q R],[k A A K,k A A M,k K E K,k A M L,k E B O,k A M K,k F B M,k J E R,k A G F,k E S A,k E F G,k B O T]), ([N J M Q,N E M Q,N B K M,P D I L,P B D F,P L O Q,N A K M,N F J L,N E F G,P E F J,P G O Q,P B D I],[k A A L,k K J Q,k D E D,k A I E,k I M B,k G I T])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N E M Q,P B D I,P D I L,P E F J,N E F G,P M Q R,N B K M,P B D F,P L O Q,N A K M,N F J L,P G O Q],[k A A K,k A A L,k A A M,k K E K,k K J S,k A M L,k D E D,k E B O,k A R L,k K J R,k A M K,k I M A,k J E R,k B Q J,k A R K,k E F G,k G F M]), ([P J M Q,N E F G,P B D I,P D I L,P E F J,P E L M,P M Q R],[k A A K,k A A M,k K E K,k A M L,k E B O,k A M K,k F J Q,k J E R,k A R G,k E S A,k G F M,k B O T,k E F G]),
  ([N G I O,N D E M,P M Q R,N A B D,P B D G,P E F J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K J M,k B F Q,k D Q E,k A A F,k A M L,k B E G,k E B O,k I A T,k K J O,k D R F,k E B D,k D O S,k F R I,k A I D,k D E D,k D Q K,k D Q L,k D Q M,k A I B,k F G G,k E O I,k F B Q,k F K D,k B L B,k A F A,k I L A,k A E G,k A G R,k I B K,k D J Q,k G A Q,k G G E,k A K K,k B R J,k A K J,k D J G,k A B M,k B O M,k G F R,k K J T,k F A I,k A S O,k E M G,k F A K,k A S R,k K K A,k A R M,k I M B,k A R Q,k G B K,k A G G,k D G R,k G F M,k I E D]), ([P F J L,P O R S,P E F J,P M Q R,P L O Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k F F Q,k B F Q,k D Q F,k A A F,k B M K,k D R J,k D R F,k J F T,k I B K,k F F D,k F K B,k D Q K]),
  ([P J K M,P L O Q,P M Q R,P B D G,N G L O,P O R S,N D E M,P E F J],[k A A A,k A A B,k A A K,k A A M,k K E K,k K K D,k D Q F,k E R R,k F F D,k G O K,k E B O,k J F T,k A J R,k D J E,k D I E,k G F I,k G F S,k I E J,k G I J,k F A K]), ([P F J M,P B D F,P E F J,P B D G,P M Q R,N D E M,P G I O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k A M S,k F G A,k B F Q,k D L G,k A A F,k B M K,k A T E,k E B O,k A M R,k A T M,k D R F,k E B D,k I L L,k F I A,k A R I,k B D K,k I O E,k I O J,k I L R,k B J I,k E A E,k B E K,k D T G,k E A G,k I O I,k K K D,k K K E,k I L G,k B J M,k D Q K,k D Q L,k D Q T,k F B O,k F K B,k J I K,k G J A,k G J D,k A R S,k I B I,k F F L,k B O T,k J E M,k D I E,k D J E,k G F I,k G F Q,k I D S,k E F K]),
  ([N D E M,P B D G,P E F J,P M Q R,N A B D],[k A A A,k A A G,k A A K,k A A M,k A A O,k K E K,k K K B,k A A F,k A M L,k A T E,k E B O,k E B D,k I L L,k A T J,k F M S,k B F L,k B E J,k G O J,k A F A,k K K F,k A T T,k I L I,k D Q L,k D Q M,k B K K,k B L B,k J E R,k F G K,k F F L,k I M O,k J I K,k E A E]), ([P G I O,P K M Q,P E F J,P M Q R,N A B D,N D M Q,N E M Q,P E F M,N F J L,N F M R,N J M O,N F M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k A M F,k A S E,k I S I,k B B G,k D Q G,k I L G,k I L I,k I O E,k I R S,k A A F,k A T E,k E B O,k I L A,k A S B,k A M R,k E A E,k E A G,k E O I,k F B Q,k B I F,k I A T,k J I K,k G J D,k D T G,k F F L,k B O T,k G S O,k I E D,k I M R,k J E M,k G D D,k B O O,k D J E,k J M A]),
  ([N J K M,N F J L,N A B D,P E F J,P M Q R,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E K,k K K G,k D Q L,k D Q E,k A A F,k A M L,k E B O,k A E S,k A I K,k A I L,k E Q B,k J F J,k F G I,k B M R,k E O I,k F B Q,k F K D,k A E R,k E R M,k F D L,k F F F,k I E I,k I L A,k B M O,k A G R,k A R T,k B G A,k I L O,k D J Q,k G G E,k G G G,k I A T,k D R S,k D T G,k A E T,k K J R,k E Q S,k B K I,k K K I,k A K K,k A K J,k D J G,k B O M,k K J S]), ([N F J L,P B D G,N A B D,P E F J,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E K,k K K G,k K K J,k B F Q,k D L S,k D Q F,k D Q G,k A A F,k A M L,k A T E,k E B O,k A I K,k A I L,k E Q B,k E R R,k F F D,k E B D,k A M K,k F D L,k I E F,k J G A,k I E K,k E O M,k I O D,k D Q T,k I L R,k G L K,k B I R,k D K A,k D T M,k F G K,k D T G,k A F A,k B G I,k J G K,k I E O,k I M R,k E Q I,k D S B,k E Q D,k I A T,k D G R,k I I G,k I I I,k B O T,k I E M,k E F D,k G F L,k G F M,k D J E,k B O M,k J E M,k G T F,k E A G]),
  ([P B D G,P M Q R,P E F J,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K E K,k K K G,k K K K,k B F Q,k D Q G,k A A F,k E B O,k E Q B,k D R F,k I E G,k I B K,k D R L,k F K D,k J G A,k D Q L,k F F D]), ([P F J L,P M Q R,P E F J,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k A M O,k K K L,k B F Q,k D L S,k D Q F,k D Q G,k A A F,k A M L,k E B O,k A M M,k B O I,k D R F,k E B D,k B A I,k E O R,k I B B,k I B K,k G L K,k F I A,k F K D,k B O G,k B D K,k D Q L,k I L R,k A T S,k F F D,k D T G,k J G A,k F G D,k D R L,k G M D,k I E G,k G I D,k F A K]),
  ([P J K M,N A B D,P D F J,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k D L S,k E O M,k E Q I,k G L K,k B O G]), ([P M Q R,N A E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k K I R,k K J L,k D Q E,k B M K,k A T E,k E B O,k A M L,k K K L,k K K M,k A T D,k A M K,k B O I,k G M B,k K K O,k D Q K,k D Q L,k J F I,k F B Q,k F E B,k F K D,k F D I,k A G R,k A M D,k A R T,k B G A,k G M I,k I A T,k D R S,k B O G,k B S O,k E Q L,k G G D,k G I T,k J E R,k B K I,k I M B,k I L I,k B F M,k D M A,k D Q D,k I M D,k J E F,k D G O]),
  ([P D G I,P B D F,P M O R,P L O Q,P J M Q,P E J K,P L M Q,N F J L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k D Q E,k A A F,k A T E,k G L R,k G M B,k E B O,k D L K,k A T D,k E Q J,k E Q L,k E Q M,k G E S,k B K A,k D Q T,k J E K,k F A D,k J E O,k F A I,k I A T,k I D R,k I E B,k B Q S,k D E D,k D I D,k I L L,k G L T,k E I B,k F T A,k E G I,k E G M,k G G D,k G K E,k I Q M,k I Q O,k D M F,k D Q D,k J E F,k J E Q,k D G O,k D M D,k I B L,k J I R,k D E G,k J F A,k I T K]), ([P D F J,P A D G,N A E F,P L M Q,N D G I,P E G L,P L O Q,P I O R,P G I M,P B D F,P J R S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k E Q O,k B F Q,k D Q E,k A A F,k E Q J,k E Q L,k G E S,k A T E,k E B O,k B A D,k I R F,k D R F,k D Q T,k J E F,k F A D,k E A B,k B B R,k F A I,k D Q D,k I A T,k J E L,k I M Q,k B S O,k D J D,k I Q K,k G A D,k I D R])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P E F L,P B E K,P D I L,P E J K,P J L O,P L O R,N E F G,P B D I,P L M Q,P F L M],[k A A A,k A A M,k K E K,k E S T,k I D R,k E B O,k B O T,k A G J,k F A I,k E F S,k D Q T,k I G R,k E F E,k G F M]), ([N E F L,P K S T,P L M Q,P B D I,P D I L,N A E F,P A D G],[k A A A,k A A G,k A A K,k A A O,k K E K,k G F J,k K I R,k G A D,k A A F,k A T E,k B L O,k A M L,k E R S,k D J D,k E S R,k D Q T,k I M Q,k B B R]),
  ([P E F L,P L O R,P A D G,N G L O,P F L M,N A F G,P B F J,P L M Q,P B D I,P D I L,N E F G,P E J K,P J L O],[k A A A,k A A B,k A A G,k A A M,k K E K,k A O S,k E S T,k K K T,k D Q F,k A A F,k E B O,k A O R,k B O T,k G F R,k A R S,k I G S,k J R K,k E F S,k A B G,k G J L,k B Q O,k F T S,k G J M,k D J D]), ([N E F L,P B D I,P L M Q,P D I L,N A E F,P A D G],[k A A A,k A A K,k G F J,k K I R,k K L A,k E S A,k D R E]),
  ([N L O R,P I O R,N I L O],[k B I L,k B I M]), ([N E F G,P A D G,N G L O,P F L M,P L M Q,P B D I,P D I L,P L O R,P J L O,N A E F],[k A A K,k A D F,k K I R,k K L D,k A D E,k A M L,k F F R,k A M K,k G F T,k K L B]),
  ([N G I O,N D G I,N G K L,P D I L,N A E F,N I L O,P L M Q,P B D F,P J R S,N A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k A K K,k B R J,k D I L,k K I R,k B E I,k B F Q,k D J K,k A A F,k D T G,k A T E,k E Q G,k E B O,k A K J,k K L E,k B I E,k D R F,k A I A,k A L K,k B O M,k D I K,k F F M,k D F Q,k B O Q,k G F T,k K K S,k E R L,k A J R,k D G R,k D I D,k K L F,k F E R,k I A S,k I B I,k D J D,k E T S,k I G R,k J R K,k A K S,k F T S,k F R S,k G J L,k E F S]), ([P E F G,P L O R,P J L O,P G I O],[k A A G,k A A O,k K E K,k F E L,k I A S,k E A G,k F J M]),
  ([P O R S,N E F G,P B D J,P L M Q,N A B D,P E F J,P L O R,P J L O,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K E K,k F J M,k J E M,k D Q F,k A A F,k A M L,k D E A,k E B O,k E S A,k J G D,k A M K,k B O T,k F F I,k E F G,k D Q T,k J M A,k F G K,k D J D,k I M Q]), ([P L O R,P B D J,N A B D,P E F J,P G I O,P L M Q,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k B F Q,k A A F,k A M L,k F K Q,k E B O,k D R F,k D J Q,k D S T,k F F M,k J G R,k I L G,k F F K,k K L I,k B G D,k K L J,k D S B,k E A G,k B J I,k I R G,k I S M,k I M O,k A O D,k E S F,k F G K,k A Q L,k B O T,k D Q T,k E F S,k G J I,k G J K,k G T K,k G F T,k B O M]),
  ([P B D F,N A B D,P K M O,P J M Q,N A E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K I R,k K K Q,k B F Q,k D Q E,k A A F,k A T L,k A T E,k E B O,k A M L,k D R F,k E B D,k A T A,k A M K,k F G G,k I L A,k I L D,k B I F,k D J Q,k D S R,k D S T,k D T A,k D T G,k J G R,k F F M,k F F K,k K K R,k B G D,k B O I,k D S B,k K L G,k I L L,k E Q R,k A I J,k A J Q,k D G K,k B O O,k K L K,k D T I,k D T J,k F K B,k J G E,k J I J,k A R S,k F F I,k F F L,k D Q T,k J E Q,k F G K,k I L I,k I M Q,k I D O,k D J D,k F A I,k G F Q]), ([P D F G,P L M Q],[k A A A,k A A B,k A A G,k A A J,k A A O,k B F Q,k D L S,k A A F,k G M G,k G L K,k D R F,k A E M,k E R L]),
  ([N A B D,P K M O,P J M Q,N A E F],[k A A G,k A A O,k K K Q,k K L L,k B O G,k F D B,k K L M,k D T A]), ([P B D F,P K Q S,P Q S T,P A B D,P J M Q,P L O Q,N E K L,N A E F,N L O R,N J M O,N A K L,P M O R,P L M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k K I R,k G A K,k B L T,k B F Q,k E D S,k F O J,k I A T,k E B O,k A M L,k D I E,k D R I,k D G S,k D Q T,k F R Q,k F G L,k F F M,k I D O,k G M B,k E M D,k D A K,k F T D,k K J E]),
  ([P F J M,P K Q S,P Q S T,P A B D,P E F J,P J M Q,P D F J],[k A A J,k I D O,k G R T,k I K B,k E D M]), ([N L O R,P J M Q,N A E F,P K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k K I R,k K K Q,k K L O,k B F Q,k D Q E,k A A F,k A T E,k E B K,k E B O,k A M L,k B L S,k D R F,k E B D,k A M K,k F G G,k E B R,k I L A,k B I F,k D S R,k D T A,k D T G,k D T J,k E O G,k F K B,k J G E,k F F M,k J I J,k A E G,k A R T,k F F I,k F F L,k I A T,k D Q T,k J E K,k J E Q,k F R Q,k F G K,k J I R,k I M Q,k K L Q,k B F J,k D A D,k B F K,k K L R,k D A R,k I L I,k A K K,k K J J,k G L T,k E D A,k I E B])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N E K Q,N F K Q,P A B D,P L M Q,N A E F,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k B T D,k K I R,k B F Q,k D Q E,k A A F,k A M K,k I E E,k D R F,k E B R,k I A T,k I E B,k F R Q,k D G A,k G L T,k D A G,k I L L,k I M O,k J L F,k B J I,k E D D,k E A G,k I I D,k J E M]), ([N D G I,P K Q T,P L M Q,P E F J,P A B D,P L O R,P K Q R,P E K Q,N M Q R,N B D G,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k K E K,k D A F,k D A G,k D A I,k B F Q,k A A F,k A M L,k E B M,k D R F,k A M K,k E M D,k F G K,k F L F,k F F M,k A D R,k I M M,k I M O,k I L G,k D T T,k B J F,k I K O,k E A G,k E D R,k F J M,k J E M,k G A F,k F F L,k D B K,k B L L,k I A M,k E A A]),
  ([P K Q S,P K M O,P J M Q,N A E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k K I R,k K K Q,k K L O,k K L S,k B F Q,k D Q F,k A A F,k A T L,k A T E,k E B O,k A M L,k F F I,k A A R,k B M F,k F L A,k B F O,k D R F,k E B D,k A T A,k D Q T,k D R B,k B I E,k B E D,k F G G,k F M F,k F G K,k I L A,k D T A,k F F M,k I M Q,k K L T,k D D Q,k D J D,k A S J,k E D A,k E M D,k I I S,k I J I,k A L F,k A S I,k F T L,k E D L,k E D O,k F T E,k E F S,k G S J,k K M A,k G J O,k G M A,k G M B,k G M E,k F J S,k F T I,k F T F,k E A G,k G F G,k G T S,k B Q L,k A B G,k G A A,k F T G,k G S A,k A G M,k D D J]), ([P D G I,P A D E,P L O R,P J K Q,N D E K,N F J L],[k A A A,k A A B,k A A K,k A A M,k A A O,k K E K,k D Q F,k G M A,k G M B,k E B O,k I G S,k G R S,k E I J]),
  ([P B D G,N B F J,P L M Q,N A E F,P A B D],[k A A A,k A A B,k A A G,k A A O,k K I R,k F R Q,k B F Q,k A A F,k A T E,k D R F,k F E R,k F F M,k D J D,k G F S]), ([P E Q R,P I O R,N J K R,P J K Q,N D G I,N G J L,P L M Q,N A E F,P A B D],[k A A J,k A A K,k A A M,k K E K,k A A R,k E D K,k E B O,k E F S,k G J K,k K M E,k D A G,k D A L,k J D I,k G S E]),
  ([N J K M,N A E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k K I R,k K K Q,k B F S,k D L I,k D Q K,k B F Q,k D Q F,k A A F,k A M L,k D R Q,k A S S,k D R F,k E B D,k K L O,k K L S,k K M B,k F G G,k A A R,k D R A,k J G D,k I L A,k I L B,k A A Q,k I D M,k E A G,k D S T,k D T A,k E D A,k J G R,k F F M,k F F K,k K M D,k K M F,k I G S,k K J J,k I R G,k I S M,k A O D,k A Q L]), ([N F M O,N Q S T,N K Q S,P E F J,N L O R],[k A A A,k A A B,k A A G,k A A K,k A A O,k D S M,k D Q F,k I L R,k B G K,k D T J,k B G T,k J G Q,k F F F,k D Q R]),
  ([P L R S,P F M Q,P E F M,N K M O,N K Q S,N L O R,P E F J,N K M Q],[k A A A,k A A B,k A A K,k A A M,k K E K,k B B I,k D Q I,k A M L,k E A O,k E B K,k B B J,k J F L,k F I D,k K M I,k B A T,k F G R,k F G J,k E B A,k D Q R,k F F F]), ([P A B D,N A E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E K,k K I R,k K J L,k K M G,k B F Q,k D D R,k D Q F,k A A F,k A T T,k F E T,k F F A,k F F B,k I B A,k B F O,k E B D,k D S E,k J F F,k B L D,k B E D,k F F T,k E B K,k D Q T,k F E E,k F F I,k I E F,k F R Q,k E D F,k G O O,k D A G,k D A J,k F L E,k I Q S,k K I M,k K M J,k E D L,k D T O,k B I K,k I L R,k F G T,k D R O,k J D T,k G G K,k G S F]),
  ([P F M O,P A B E,N A B D,P E F J,N J M O,P E F M,N K M O,N K Q S,N L O R,N K M Q],[k A A A,k A A B,k A A K,k A A M,k K E K,k A Q B,k B B B,k B T S,k D J K,k A M L,k E A K,k E B K,k A Q A,k B D K,k F G R,k F G J,k F G T,k E F M,k K I M,k K M J,k D Q R,k D R O,k D T O,k F F F,k G A R,k G I I,k E B A,k B O K,k E F T,k G T O,k G J J]), ([N A E F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E K,k K I R,k K K Q,k K M G,k K M K,k B F Q,k D Q F,k D Q G,k D Q I,k A A F,k A T E,k A M L,k A T T,k E R R,k F E T,k F F A,k F F B,k I B A,k B F O,k E B D,k A M K,k B K O,k D S E,k J F F,k B L D,k B E D,k F F T,k K K O,k D O O,k D R J,k D Q T,k F E E,k F F I,k I E F,k B O T,k K M L,k I L R,k B I M,k D T G,k D T O,k F F Q,k J F L,k K M J,k G M B,k E F Q,k I O I,k B O I,k D J E,k G I G]),
  ([P E F J,P J L O,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K M M,k D L S,k D Q E,k A A F,k A M L,k A T E,k A B K,k A D I,k E J K,k E J L,k E J Q,k E J T,k A M K,k A T D,k E I M,k D Q K,k D Q Q,k J E F,k E K F,k E K L,k I L A,k I L O,k D S R,k D T G,k E O G,k J E Q,k E L T,k A E G,k G D G,k G A M,k I L I,k D G O,k D I L,k D M A,k G L R,k G L T,k I M D,k G D I,k E B R,k I M I,k B O G,k K K R]), ([P E F K,P K M O,P O R S,P J L O],[k A A G,k A A L,k A A M,k A A O,k K M M,k K M O,k A A F,k E K F,k D E I,k I L A,k B I F,k D S R,k D T G,k J G E,k I O A,k E K O]),
  ([P K M O,N A B D,P O R S,P J L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K M O,k K M Q,k D L G,k D L S,k A A F,k A T L,k E J J,k D E I,k D E O,k D E Q,k A S S,k G L J,k E B D,k A T A,k A I D,k F O S,k F Q O,k B B A,k B O I,k F A T,k F O A,k F O B,k F Q M,k F M G,k B L S,k D O L,k D S R,k E L E,k B F R,k D Q M,k D F M,k E B G,k B E E,k J B G,k G M Q,k D R O,k J A K,k F L D,k G F E,k B O K,k D J S,k F M D,k D K D,k F K T,k K F T,k A L D,k E B J,k G G T,k D J F,k E L Q,k I D B]), ([N M O R,P F K L,P F J M,N K M R,N K M O,P E J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k K M M,k B K S,k D S D,k B F Q,k D J K,k D Q E,k D Q I,k E A O,k E B O,k B F O,k B G J,k I Q R,k B E D,k E L E,k G M M,k G M O,k G M Q,k D R O,k D J O,k F J O,k I D I,k F K M,k E L M,k J F Q,k I S L,k D K B])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P I K O,P M O R,P E J K,P J K M,P O R S,N J M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K M M,k F J D,k B F Q,k D J K,k D Q F,k B M L,k E J J,k B G S,k B F O,k B G K,k A I D,k D E B,k I L R,k J B J,k F M R,k E L E,k E O B,k F B F,k D F R,k G M J,k G M O,k G I R,k D I Q,k B S A,k D A S,k I B E,k F R T,k G E M,k G B O]), ([P I K M,N B E G,N E F M,P J K M,N L O R,N I K O],[k A A A,k A A B,k A A K,k A A L,k A A O,k K E K,k B F Q,k D J K,k G M O,k E B K,k B F O,k D A T,k D J O,k A L L,k G E M,k F O F,k D J S,k I B E,k J B I]),
  ([P L O Q,N B E K,P B D G,N L O R,N I K M,P J K M,P F Q S,P A B E,N B F M,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k B F Q,k D L G,k A A F,k I B A,k D E T,k F K T,k E J J,k D R J,k A S S,k B L S,k E B D,k A I F,k D T J,k A I D,k F M A,k E B G,k F O B,k D F T,k D F I,k D S D,k A G E,k A R A,k I B E,k J B F,k D I Q,k G E K,k G I L,k E E T,k E F B,k I D D,k I D G,k I I B,k D S E,k G F L,k B K L,k D J E,k J D B]), ([P A B E,N E F M,N L O R,P F Q S,N A B D,N E F O,N J M O,N B F M,N I K O,N A F M,P E G M],[k A A A,k A A B,k A A L,k A A M,k A A O,k K E K,k G B O,k B F Q,k D J K,k D L S,k E B K,k D R J,k K M O,k K M R,k A I F,k G L J,k D Q K,k D G B,k B O I,k K O A,k A Q T,k G B Q,k K O B,k D T G,k G O T,k J B J,k B O K,k G I L,k G E M,k D I Q,k I B E]),
  ([P J K O,N I K M,P J K M,P M O R,P F M R,P F Q S,N I K O,P E J K,P O R S],[k A A M,k K E K,k K M M,k F J G,k D S J,k E B O,k D S K,k I D E,k E L M,k E L Q,k B D O,k J I R,k D S E,k F J E]), ([N G J K,P F M R,N L O R,P M O R,N E F M,N A B E,N B E J,N J K O],[k A A B,k A A J,k A A L,k A A M,k A A O,k K E K,k K M M,k B Q B,k A B E,k B Q G,k B F B,k D I R,k B E Q,k A A R,k D E T,k J B I,k E B K,k E B O,k F S A,k B Q R,k B F A,k F R S,k D O B,k D T G,k D E I,k B R R,k K M R,k I D G,k G M K,k D M L,k E L M,k K F D,k B D O,k F B L,k D O K]),
  ([P F M O,P M O R,N L O R,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E K,k K M M,k B D M,k B L T,k B F Q,k D J K,k A T L,k E B K,k E J J,k E L F,k B D L,k B F O,k D R I,k D R J,k A T A,k E O B,k F B F,k J A M,k A I D,k D E B,k E L L,k G M S,k K M O,k K M R,k F M R,k B O O,k A I F,k D E J,k D Q K,k D F R,k D F T,k F Q B,k G I O,k G I R,k K M T,k K O D,k F R T,k B S A,k G M O,k K O E,k D K M,k K O F,k F M I,k A K M,k I B E,k D F O,k D J A,k B Q E,k G I Q]), ([P F K L,N A B D,N L O R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k A T Q,k B F Q,k D Q E,k D Q I,k A A F,k E B K,k A B K,k D R J,k B A S,k E K E,k B L S,k E I S,k K M R,k A T R,k A I I,k E B G,k A I E,k D Q K,k D G I,k D F T,k F O E,k A Q S,k K M S,k K O G,k D E T,k I L R,k B I M,k D T G,k D T J,k D T O,k I O L,k J A J,k A Q F,k E L I,k E L Q,k J I R]),
  ([N A B D,N L O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k K M M,k K O I,k B F Q,k D Q I,k A A F,k E B K,k D E M,k D R J,k B L S,k E B D,k K M O,k K M Q,k E B G,k D E I,k I L K,k A O J,k E K G,k E L E,k E L K,k I L R,k I R R,k D T G,k D T O,k I O L,k J F L,k E L I]), ([P E F M,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E K,k K M M,k K O J,k B F Q,k D L S,k D Q I,k A A F,k E B K,k A A R,k B F O,k D R J,k B L S,k E B D,k B E D,k K M O,k E B G,k E L E,k D E I,k D E K,k G L J,k E L K,k I L R,k B A M,k I R R,k D T G,k D T J,k K L E,k D T O,k I O L,k D I L,k A Q F,k E E Q,k E L I,k J F L,k F K J,k B F R,k D R O,k J I R,k E L Q,k J A J,k D B S,k E K G,k K M Q,k I L J]),
  ([N M Q S,P M O R,P O R T,P E J K,P F K Q,P F Q S,P L R S],[k A A A,k A A B,k A A L,k K E K,k K M M,k J I R,k D Q I,k B O D,k E L Q,k J F L,k A O M,k I D D,k D E O,k D Q K,k F Q O]), ([P L O Q,N L O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k K M M,k K O J,k K O K,k B F Q,k A A F,k F K T,k E B K,k E B O,k D E T,k D F B,k B F O,k D R J,k D R F,k B I M,k D J S,k D T J,k K M O,k B G M,k D T O,k G M Q,k A I F,k D E I,k D S O,k D S R,k D F T,k I O A,k E O B,k J A M,k K O L,k F O M,k D T A,k B D O,k B B O,k E L M,k E K R,k G Q R,k I D G,k D E O,k D B L,k F Q O,k G A F,k D Q K,k G B S]),
  ([P M O R,P O R S,N E F M,P E J K,P I L O,P A B E,P F J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k F Q B,k B F Q,k D J K,k A A F,k A T L,k D E T,k D F B,k F D D,k F E G,k F L A,k J B J,k B F O,k B I F,k A T A,k E O B,k J A M,k A I A,k D E B,k K O G,k G M J,k G M Q,k I L A,k A E D,k F M R,k D I Q,k F Q O,k F S Q,k D F R,k D Q K,k J B K,k D A S,k G B O,k G M R,k K M T,k G M O,k K G A,k K O E,k G B R,k D K M,k D D D,k F M I]), ([N L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E K,k K M M,k K O J,k K O K,k K O M,k B F Q,k D J K,k D L G,k A A F,k E B K,k E B O,k E J J,k A A R,k D T G,k E A J,k B F O,k G M M,k A S S,k E B D,k A I D,k B I F,k K M O,k G M Q,k I K S,k I L A,k A I F,k D F T,k K O O,k D R O,k E M R,k F M D,k F S Q,k D F J,k D A S,k D B B,k G M O,k I S L,k J D T,k D S D,k E L M,k E M T,k F J B,k G Q S,k I D B,k J B G,k D B M,k F T Q,k G B E]),
  ([N M O R],[k A A G,k K O Q,k A A F,k B M A,k B M B]), ([P O R S,P K M O,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K M M,k K O Q,k K O R,k B F Q,k D L G,k A A F,k B R B,k D E T,k D F A,k B M F,k B M L,k F O D,k F Q O,k J G E,k A S S,k D R F,k B D A,k J A D,k B K R,k D Q O,k D E O,k I L A,k I L B,k E L B,k A M K,k E K O,k E K S,k K M Q,k G L R,k B L I,k D R E,k B A K,k D I S,k D T F,k E I A,k E J Q,k B A L,k D G A,k K I G,k F A A,k J I K,k E A E,k I M O,k B R J,k D A G,k F R S,k G E K,k E E M])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P A B E,P F J L,P F M Q,P E F K,P B E F],[k A A M,k K E K,k E E K,k E E M,k E B O,k K I G,k J A E]), ([N J L O,N I L M,P F M Q,P A D G,P E F K,P B D G,N D F O,P F L O,N G J L],[k A A G,k A A L,k A A M,k K E K,k K M M,k K O Q,k B A K,k D I S,k A A F,k E B O,k E L D,k A J S,k B A L,k D O A,k A I E,k A M O,k D G A,k G E K,k K O T,k F R S,k E T S,k G I S,k D T A,k F B G]),
  ([N F K M,P K M O,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K O S,k B F Q,k D L G,k D L S,k A A F,k D E O,k D E T,k D F A,k A T E,k I L A,k E B O,k A B K,k E J J,k B M F,k D Q D,k E A G,k A S S,k D R F,k A D L,k B D A,k D S T,k E I M,k A I D,k D E D,k B F M,k I L B,k E J B,k E L B,k J G R,k A I J,k G L R,k E K R,k D G K,k I R J,k I R L,k A K K,k B R J,k D A G,k D F Q,k A J K,k K Q A,k I R Q,k D E I,k A M S,k E J M,k E J Q,k F T B,k I M B,k D Q T,k J E R,k E G M,k E M D,k D T A,k G K J,k I E A,k D J D,k F T R,k G F I,k E E I]), ([P B D G,P A B D,P L M Q,N E F Q,P E G J,N A F K,N B E J,N E J L],[k A A B,k A A G,k A A K,k A A L,k G F L,k A A F,k A E B,k G Q Q,k D J D,k F S O,k D B K,k I D A,k D I Q,k G A E,k F T Q]),
  ([N I L M,P B E F,N D G I,P E G J,N E J L,N D J L,P E J K,P I O R,P A B E,P K M O,P F K M],[k A A G,k A A L,k A A M,k K E K,k K O R,k E E J,k A A F,k B J I,k E B O,k B M L,k E O A,k I S G,k I T J,k D J Q,k D K R,k D S T,k B K R,k F T O,k E E R,k E E S,k J B E,k J G R,k F Q R,k G F M,k I B F,k G Q L,k E F B,k D T A,k B O M,k I I A,k K Q D,k D A G,k D A L,k J D I,k G L O]), ([P B E F,P J L O,P A B E,N E F M,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K O Q,k K O R,k K O S,k K Q B,k D J K,k D L G,k D L S,k E E G,k A A F,k E E I,k E B O,k B M F,k F L A,k B M L,k F O D,k E A G,k A O J,k E O A,k I T J,k G M M,k A S S,k A I D,k B J T,k A I F,k G L J,k B K R,k A E B,k E E S,k F M A,k G M S,k D F T,k F Q R,k G Q R,k I D G,k D F I,k F T O,k D R Q,k K Q E,k I B S,k F K Q,k G M Q,k J B G,k D L A,k D B A,k G L O,k F S Q,k D I T,k B O R,k I D I,k G I A]),
  ([P J L O,P A B E,N E F M,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K O R,k K O S,k K Q B,k K Q F,k D J K,k D L G,k D L S,k A A F,k E B O,k E J J,k B M F,k F L A,k B M L,k E A G,k A O J,k E O A,k I T J,k A S S,k B J T,k A F O,k B I E,k B K R,k B J I,k A M L,k E L M,k F M A,k F Q R,k A F Q,k D B R,k G E L,k G L J,k G Q L,k I D G,k D D B,k D B A,k D B D,k B O M,k G M Q,k G Q K,k D T A,k B J D,k G Q Q,k K Q D,k E A B,k D B K,k D A G,k F O O,k A F J,k J D S,k G G R]), ([P A B E,P K M O,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K O R,k K Q B,k K Q G,k B F Q,k D J K,k D Q F,k A A F,k A T L,k E B O,k E J J,k B M F,k F L A,k B M L,k F O D,k A O J,k E O A,k I T J,k D R F,k A T A,k A I D,k B K R,k A M L,k E L M,k F M F,k F Q R,k A I F,k D F L,k D G A,k F T M,k I D F,k D T A,k G M Q,k J B G,k D B A,k G L O,k G E M,k D I S,k I B F]),
  ([P I L M,N D E J,N B F K,N A B E,N J K M,N E F M],[k A A A,k A A G,k A A K,k A A L,k A A M,k A A O,k K O Q,k K O R,k B F S,k D J L,k D L I,k A G L,k D E T,k G M Q,k F D B,k I B D,k J B G,k B M F,k F L A,k B M L,k B G E,k A S S,k A I A,k B Q D,k B S B,k G F F,k F R T,k F S D,k D F I,k E G E,k F M A,k G I S,k D G A]), ([P G J K,P L M Q,N E F Q,N A B E,N D J L,N B F K,N E F K],[k A A A,k A A B,k A A G,k A A L,k K L M,k D L G,k A A F,k G L O,k A I A,k A S S,k D K R,k A K S,k F L S,k D J D,k D F I,k I D A,k G F F,k B Q F]),
  ([P K M O,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K O R,k K O S,k K Q B,k K Q I,k B F Q,k D L S,k D Q E,k A A F,k E B O,k E J J,k B M L,k F O D,k E A G,k A O J,k F B A,k I T J,k G M T,k D R F,k A I D,k B K R,k A I I,k A M L,k A G L,k E L M,k G M S,k F Q R,k A I S,k A I F,k G L J,k D G K,k D F T,k K Q J,k D S T,k D T A,k J G R,k I D F,k K Q K,k B Q G,k D I Q,k E T R,k J D I,k J D J,k B R J,k D F Q,k F S B,k I D A,k E G F,k D J D,k G K A,k F T R]), ([N A B E,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K Q L,k D J K,k D L S,k D Q F,k A A R,k A T L,k D E T,k D F A,k E B O,k A B K,k E J J,k B M F,k F L A,k D Q K,k J F G,k A T A,k B B B,k A I D,k E I O,k E J K,k F M F,k B B E,k E I T,k E K L,k A I E,k G L J,k D F L,k A I G,k D E M,k D F T,k B O I,k D G I,k E M S,k F Q J,k I T I,k A R A,k A E B,k E A G,k E L M,k B J I,k I D D,k I D J,k G Q L,k J F F,k B O M,k E O D,k F B G,k F J Q,k G B S,k G I R,k B Q G,k F R T,k I D G,k B S B,k G I M,k K A T,k K E R,k J D A,k G I L]),
  ([P D G J,P A B D,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K E K,k K M M,k K O Q,k K Q L,k D L S,k D Q F,k A T L,k D E T,k E B O,k A B K,k B M F,k D Q K,k J F G,k A T A,k B B B,k E I O,k E J K,k F M F,k E K L,k A I E,k G L J,k D E M,k D F T,k E M S,k F Q J,k I T I,k A E B,k E A G,k E L M,k F S O,k B J I,k I D D,k D A G,k D A O,k J D D,k G M K]), ([P A B D,N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K Q L,k K Q O,k D L G,k D Q F,k A T L,k D F A,k E B O,k E J J,k B M F,k D Q K,k D I Q,k A S S,k A T A,k A I D,k G M R,k B E S,k I B E,k F L I,k F M F,k D B G,k B E R,k J F F,k D F L,k F S K,k E O D,k G B R]),
  ([N E F M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K O R,k K Q L,k K Q M,k K Q Q,k D J K,k D L S,k D Q F,k D Q G,k A T L,k D E T,k D F A,k E B O,k A B K,k E J J,k B M F,k B M L,k D Q K,k A B A,k J F G,k A T A,k B B B,k A I D,k E I O,k E J K,k E G E,k F M F,k E I T,k E K L,k A I E,k G L J,k D F L,k A I G,k D E M,k D F T,k B O I,k D G I,k E M S,k F Q J,k F Q K,k I T I,k A R A,k F T M,k E A G,k E L M,k B J I,k I D D,k I D J,k G Q L,k J F F,k B O M,k E O D,k F J Q,k G E M,k G B Q,k I B E,k G F R,k D I Q,k D K A,k G I L,k J B T]), ([P J K M,P A B E,P D G J,N A B D],[k A A A,k A A B,k A A K,k A A L,k A A M,k K M M,k K O Q,k K Q R,k D L S,k D Q F,k A T T,k E J K,k B M F,k A T S,k G L J,k B O I,k G E K,k E E J,k E E Q,k D E M,k I O M])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P M Q R,P B D G,P D G J,P A B E,N A B D],[k A A A,k A A M,k K E K,k K Q R,k K K L,k K Q S,k E B O,k G E K,k D Q L,k G D B,k E O I]), ([N E F J,P L M Q,P A B E,P E F K,P D G J,P B D G],[k A A A,k A A B,k A A G,k A A L,k G E K,k B F Q,k A A F,k D E I,k E E K,k D R F,k I M T]),
  ([N D G I,P A B E,N A B D,P D G J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E K,k K M M,k K O Q,k K O R,k K Q R,k B O I,k K Q S,k B F Q,k A A F,k E J J,k F L A,k E L F,k A F F,k K Q T,k D Q K,k D R F,k D E D,k B I E,k B B A,k D I K,k B B D,k D E Q,k I L A,k D J Q,k D S T,k D T A,k J G R,k K R A,k E K R,k E E I,k E J Q,k K L K,k I R I,k A K K,k D I L,k E A B,k A K J,k J E F,k J E L,k B O M,k J M E,k G F J,k E K T]), ([N M Q R,P E J K,P B D F,P D G I,N I L M,N I J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k K M M,k K O Q,k K O R,k D T A,k D R Q,k B F Q,k D L S,k A A F,k B M F,k G L J,k D R F,k K K R,k E J S]),
  ([P A B E,N A B D,P D G J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K O R,k K Q R,k K Q S,k K R B,k B F Q,k D L S,k D Q F,k A A F,k A T E,k E B O,k A B A,k B M F,k F L A,k B M L,k E L F,k B F S,k D Q K,k D Q L,k G L R,k G L J,k D R F,k A T D,k A A T,k B I E,k B B A,k A M L,k E E I,k E J Q,k F T B,k E J S,k B B D,k A M K,k E G J,k E G L,k G M B,k I L A,k G G D,k G I T,k K R D,k D G M,k E O I,k J E R,k G D F,k G D I,k D B Q,k I L L,k I M D,k D M A]), ([N J M Q,N F J M,P F I O],[k A A G,k A A M,k K O R,k I M D,k B M L,k D M A,k B K K,k I L I]),
  ([P E F J,N A B D,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K O R,k K Q R,k D Q F,k A E J,k A M L,k E R R,k E R S,k E S A,k A T E,k E B O,k F R R,k F T B,k B M L,k A M K,k B F S,k D Q K,k D Q T,k A T D,k E G K,k E G L,k E K F,k E G M,k G G F,k G J D,k I L A,k G K I,k D E F,k K R F,k J E R,k D T A,k I Q T,k K R D,k K L K,k D I L]), ([P J M Q,N D G I,N A B E,P D G J,N D E J,P F J L,P F J Q,P F J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K Q R,k B A O,k B F Q,k D Q F,k A A F,k E B O,k A Q F,k E L G,k B F O,k D R F,k E L M,k J F F,k K I G,k B E D,k I T E,k I T I,k I S K,k D G A,k D E M,k D S O,k E K G,k E K O,k E K R,k I L A,k J G D,k D T A,k E A G,k E T S,k I R J,k F R S,k B R J]),
  ([N M Q R,N J M Q],[k A A A,k A A B,k K O Q,k D R Q,k D Q F,k B F S,k J F F,k B J O,k B J Q]), ([P B E J,P E J L,P M Q R,P E J K,P F J O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k K M M,k K O Q,k K Q R,k B F Q,k D Q F,k D Q G,k A A F,k E B O,k B M F,k F A B,k E L G,k D R F,k B G G,k I O M,k G J F,k D R S,k D E M,k F B Q,k D Q L,k I M F,k E T O,k G B F,k J G A,k E G Q,k D R L,k G K O]),
  ([N A B D,P D G J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K Q R,k K R E,k B F Q,k D L S,k A A F,k E B O,k E J J,k B M F,k D R F,k B O T,k K R G,k A I F,k A M T,k D E I,k D E K,k D E L,k G L J,k D F T,k B A G,k B O I,k K R I,k A F F,k E R E,k K R J,k A F E,k E L G,k I O L,k D G A,k K R K,k A G A,k F R S,k B Q D,k B R J,k B R K,k B R L,k B R M,k F I I,k K I E]), ([P G I O,N J M O,P M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k K M M,k K O Q,k K O R,k K Q R,k D Q F,k I L I,k A A F,k B M F,k E L G,k I L L,k I O E,k I O M,k B J I,k E A E,k D E M,k E A G,k J F T,k E K J,k A T S,k I L J,k D Q L,k E O G,k J I K,k G D I,k E K S,k D E S,k J A B]),
  ([N A K M,P F J M,P D G J,N G I O],[k A A A,k A A B,k A A J,k A A L,k K M M,k K Q R,k K R L,k D L S,k G D G,k A A R,k G L J,k G D B,k D A G,k G E K]), ([P F J M,N G I O,P D G J,P M Q R],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k K E K,k K M M,k K O Q,k K Q R,k K R L,k K R O,k D L S,k D Q F,k E B O,k B M F,k E L G,k A A R,k E O I,k I O M,k D Q L,k D E M,k A T S,k E J K,k E E J,k G L J,k G E K,k D A G]),
  ([N J M Q,P D G J],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O R,k K R J,k D Q E,k A T E,k E B O,k B M L,k A T D,k B K K,k K R M,k D M A,k K R Q,k A T T,k I M D,k D Q L,k D E F,k E O I,k G A O,k A E G]), ([N F J M,N G I O,P A B D,P J M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K Q R,k B F Q,k D L S,k A A F,k A A R,k A T R,k D E J,k B E G,k I K S,k E B O,k E J J,k D R F,k A B A,k A O K,k A D I,k E E I,k E J M,k E J Q,k F T K,k A I D,k D E D,k B K A,k E G B,k A M K,k D Q T,k J E R,k D F Q,k J E O,k E B R,k E M D,k D T A,k E L S,k I E A,k D G A,k G L T,k D J D,k J E M,k D A G,k D Q D,k A E T,k G F I,k I Q O,k E K T,k E D T,k D I D])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N G I O,P D G J],[k A A A,k A A B,k A A J,k A A L,k K M M,k K Q R,k K R L,k K R R,k D L S,k A A R,k K R S,k B A Q,k E K A,k B A O,k G L J,k E E Q,k D A G,k G E K]), ([P F J M,P G I O,P J M Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k K M M,k K O Q,k K Q R,k B A Q,k D Q F,k E B O,k E K A,k B A O,k F Q D,k D E I,k A Q F,k K I G,k E L M,k I S M,k I T I,k E A G,k D E M,k J G D,k E K O]),
  ([P D G J],[k A A A,k A A G,k A A K,k K E K,k K M M,k K O R,k K Q R,k K R R,k K R T,k K S A,k A M T,k I L I,k A M L,k E J O,k E J Q,k D R D,k J E Q,k E K R,k E A G,k I R J]), ([N F J M,P G I O],[k A A G,k A A L,k A A O,k K E K,k K M M,k I L I,k A A F,k D E J,k I K S,k B J S,k D S T,k K M O,k J E S,k E A G,k E K D,k I R G]),
  ([P G I O],[k A A M,k K O R,k K S D,k B M L,k K S A,k B K K,k K R J,k K R M]), ([P E F J,P M Q R,P F J M],[k A A A,k A A K,k A A M,k K E K,k K M M,k E B O,k E J K,k G D G,k D Q L,k E O I]),
  ([P M Q R,P F J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E K,k K M M,k K O Q,k K Q R,k K S B,k K S E,k K S F,k B F Q,k D L G,k D L S,k D Q F,k D Q G,k A A F,k E B O,k E J J,k B M F,k A D O,k E L G,k D E I,k A S S,k B E A,k D R F,k A I D,k E M G,k I O M,k I O L,k D F K,k D E M,k D I S,k I E L,k I L B,k D R L,k E K J,k J G A]), ([P F J M],[k A A A,k A A B,k A A G,k A A L,k A A M,k K E K,k K M M,k K O Q,k K O R,k K Q R,k K S B,k K S G,k B F Q,k D L G,k D Q F,k A A F,k E B O,k A M R,k E L F,k D I Q,k K R J,k A S S,k J F F,k D R F,k A R O,k E K A,k F L I,k A R L,k D E I,k D Q K,k A Q D,k B B A,k E L M,k B B D,k I T E,k I L B,k D I S]),
  ([],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E K,k K M M,k K Q R,k K S B,k K S E,k K S I,k B F Q,k D L G,k A A F,k E B O,k E J J,k B E G,k A M T,k I K S,k A S S,k D R F,k A I D,k E J M,k E J Q,k F T K,k A J I,k I K T,k D F Q,k D Q T,k D G T,k A L A,k E M D,k J E R,k D J D,k D T A,k I E A])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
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
  have he9 : EvalCl fn [P D E F] := ⟨P D E F, List.Mem.head _, p9.1⟩
  have he10 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p9.2⟩
  have he11 : EvalCl fn [N G I L] := ⟨N G I L, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 5 6 9 <;> first | rfl | exact absurd hv p10⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2.main
