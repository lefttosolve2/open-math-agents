import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1870 original clauses, 328
learned clauses, 11398 unit-propagation hints, max 107 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [P K M O], [P F J M], [P R S T]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m3T A B D E, .m1T A B D F, .m1F A B D J, .m2F A B D J, .m3F A B D J, .m1T A B E F, .m3T A B E F,
  .m2F A B E J, .m3F A B J M, .m3F A B J O, .m1F A D E F, .m3F A D E I, .m1F A D E J, .m3F A D E J, .m1F A D F J,
  .m3F A D F J, .m1F A D F O, .m2F A D F O, .m3F A D I O, .m3F A D J M, .m1F A D J O, .m3F A D J O, .m1F A E F J,
  .m3T A E F L, .m3F A E F O, .m3F A E I O, .m2F A E M O, .m2F A F G I, .m3T A F G L, .m3F A F I O, .m2F A F J O
]
private def sp1 : List (OrigSpec) := [
  .m3F A F J O, .m2F A F M O, .m3T A G I L, .m3F A J K M, .m1F A J M O, .m2F A J M O, .m3F A J M O, .m1T B D E F,
  .m3T B D E F, .m1T B D E J, .m2F B D E J, .m2T B D E J, .m3T B D E J, .m3T B D F G, .m3T B D F I, .m1F B D F J,
  .m1T B D F J, .m3F B D F J, .m3T B D F J, .m3F B D F M, .m3F B D F O, .m1F B D I J, .m3F B D I O, .m3F B D I Q,
  .m3F B D J M, .m2F B D J O, .m3F B D J O, .m3F B D J Q, .m3F B D K O, .m3F B D M O, .m2F B E F G, .m3F B E F G
]
private def sp2 : List (OrigSpec) := [
  .m1F B E F J, .m3T B E I L, .m3T B F J K, .m2F B F J O, .m3F B F J O, .m3T B G I L, .m3F B J K M, .m3F B J M O,
  .m3T B J M O, .m3F B J O Q, .m1F D E F G, .m1F D E F I, .m2F D E F I, .m3F D E F I, .m1F D E F J, .m1F D E F K,
  .m3T D E F K, .m2F D E F M, .m1F D E G I, .m2F D E G I, .m1F D E I J, .m2F D E I K, .m3T D E I K, .m2F D E I O,
  .m3F D E I O, .m2F D E J K, .m3F D E J K, .m2F D E J M, .m3F D E J M, .m1F D E J O, .m2F D E J O, .m2F D E J R
]
private def sp3 : List (OrigSpec) := [
  .m1F D E K M, .m1F D E K O, .m3F D E K O, .m2F D F G I, .m2T D F G K, .m3T D F G K, .m2T D F G L, .m3T D F G L,
  .m3T D F G Q, .m2F D F I K, .m2T D F I L, .m3T D F I L, .m1F D F I O, .m2T D F J K, .m2T D F J M, .m3T D F J M,
  .m2F D F J O, .m3F D F J O, .m2F D F J R, .m3F D F J R, .m1F D F K M, .m3F D F K M, .m1F D F M O, .m3F D F M O,
  .m2T D F O Q, .m3T D F O Q, .m3T D G I K, .m3F D G I L, .m3T D G I L, .m2F D G I M, .m3F D G K M, .m2F D G K O
]
private def sp4 : List (OrigSpec) := [
  .m2T D G L Q, .m3T D G L Q, .m1F D I J M, .m2F D I J M, .m1F D I J O, .m1F D I K M, .m3F D I K M, .m3T D I K Q,
  .m2T D I L Q, .m3T D I L Q, .m3T D I M Q, .m2T D I O Q, .m3T D I O Q, .m2T D J K L, .m3T D J K L, .m1F D J K M,
  .m3F D J K M, .m3F D J K O, .m3F D J K R, .m3F D J K S, .m1F D J L M, .m3F D J L M, .m2F D J M O, .m3F D J M O,
  .m3T D J M O, .m2F D J M R, .m3F D J M R, .m1T D J M S, .m2F D J M S, .m1T D J O Q, .m2T D J O Q, .m2T D J O R
]
private def sp5 : List (OrigSpec) := [
  .m3F D J Q R, .m3F D J R S, .m2F D L O Q, .m2T D L O Q, .m2F D M O Q, .m2T D M O Q, .m3F D M O Q, .m2F D O Q R,
  .m3F D O Q R, .m1T E F G I, .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2T E F G L, .m3T E F G L, .m2T E F G Q,
  .m3T E F G Q, .m1F E F I J, .m1F E F I K, .m2F E F I K, .m2T E F I L, .m3T E F I L, .m2T E F J L, .m2F E F J O,
  .m3F E F J O, .m2T E F K L, .m3T E F K L, .m1F E F K M, .m3F E F K M, .m1F E G I K, .m3T E G I L, .m1F E G I Q
]
private def sp6 : List (OrigSpec) := [
  .m3T E G K L, .m2F E G K M, .m3F E G K M, .m1T E G K O, .m2T E G K Q, .m3T E G K Q, .m3F E G L M, .m2T E G L Q,
  .m3T E G L Q, .m3T E G O Q, .m2T E I J K, .m2T E I K L, .m3T E I K L, .m1F E I K M, .m1T E I O Q, .m2T E J K L,
  .m3T E J K L, .m1F E J K M, .m3F E J K M, .m3F E J K O, .m3F E J L M, .m3F E J L O, .m2T E J M O, .m2T E K M Q,
  .m3F E K O Q, .m1T E L O Q, .m3T E L O Q, .m3T E L O R, .m3T E L Q R, .m2T E M O R, .m1F F G I J, .m1F F G I K
]
private def sp7 : List (OrigSpec) := [
  .m3F F G I K, .m1F F G I L, .m3F F G I L, .m3F F G I M, .m1F F G I O, .m2F F G J M, .m2F F G J O, .m1T F G K L,
  .m3F F G K L, .m2F F G K M, .m3F F G K M, .m1F F G K Q, .m2F F G L M, .m3F F G L M, .m3F F G L Q, .m2F F G Q R,
  .m2T F I J K, .m2T F I K L, .m3F F I K L, .m3T F I K L, .m1F F I K M, .m2F F I K M, .m3F F I K M, .m1F F I K O,
  .m2F F I K O, .m3F F I K O, .m1F F I K Q, .m2F F I K Q, .m3F F I K Q, .m3F F I L M, .m2F F I L O, .m2T F I L O
]
private def sp8 : List (OrigSpec) := [
  .m3F F I L O, .m3T F I L O, .m2T F I L Q, .m2F F I M O, .m3F F I M O, .m2F F I M R, .m3F F I M R, .m3T F I O Q,
  .m2T F J K L, .m3T F J K L, .m1F F J K M, .m3F F J K M, .m1F F J K O, .m1T F J K O, .m2F F J K O, .m3F F J K O,
  .m1F F J L M, .m2T F J L M, .m3F F J L M, .m1F F J L O, .m3F F J L O, .m1T F J M O, .m2T F J M O, .m3T F J M O,
  .m1T F J M R, .m1T F J M S, .m3F F J O Q, .m3F F K L O, .m1T F K L Q, .m2F F K L Q, .m2T F K M O, .m3T F K M O
]
private def sp9 : List (OrigSpec) := [
  .m2T F K M S, .m3T F K M S, .m2T F K O Q, .m3T F K O Q, .m3T F K Q S, .m2T F L M O, .m3T F L M O, .m3T F L M Q,
  .m1T F L O Q, .m3T F L O Q, .m3T F L O R, .m1T F L Q R, .m3T F L Q R, .m3F F M O R, .m2F F O Q R, .m2T G I J K,
  .m3T G I J K, .m2T G I J L, .m1F G I J M, .m3F G I J M, .m1F G I J O, .m1F G I J R, .m2T G I K L, .m3T G I K L,
  .m1F G I K M, .m1T G I K M, .m2F G I K M, .m2T G I K M, .m1F G I L O, .m2T G I L O, .m3T G I L O, .m1F G I L Q
]
private def sp10 : List (OrigSpec) := [
  .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m2T G I L R, .m1F G I M O, .m2T G I M O, .m3T G I M O, .m1T G I O Q,
  .m2T G I O Q, .m3T G I O Q, .m3T G I O R, .m2T G I Q R, .m2T G J K L, .m3T G J K L, .m2F G J K M, .m2T G J L Q,
  .m2T G J M O, .m2T G J M R, .m2T G J O Q, .m2F G K L M, .m2F G K L O, .m2F G K L Q, .m3F G K L Q, .m2T G K M O,
  .m3T G K M O, .m3T G K M Q, .m3T G K M R, .m1T G K O R, .m3T G K O R, .m1T G K Q R, .m2T G K Q R, .m3T G K Q R
]
private def sp11 : List (OrigSpec) := [
  .m1T G L O Q, .m2T G L O Q, .m3T G L O Q, .m1T G L O R, .m3T G L O R, .m1T G L Q R, .m2T G L Q R, .m3T G L Q R,
  .m2F G M Q R, .m2F G O Q R, .m3F G O Q R, .m2T I J K L, .m3T I J K L, .m2T I J L Q, .m2T I J M O, .m1T I J M Q,
  .m2T I J M R, .m2T I J O Q, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m2T I K M Q, .m3T I K M R, .m2F I K M S,
  .m3F I K M S, .m2F I K O S, .m2F I K R S, .m3T I L M Q, .m3F I L O Q, .m2F I M O R, .m1T I O Q R, .m1T J K L O
]
private def sp12 : List (OrigSpec) := [
  .m1T J K L Q, .m1F J K M O, .m2T J K M O, .m1F J K M R, .m2F J K M S, .m3F J K M S, .m3F J K M T, .m2F J K O R,
  .m2F J K R S, .m2F J K S T, .m2T J L M O, .m2F J L R S, .m2F J M O Q, .m3F J M O Q, .m2F J M O R, .m3F J M O R,
  .m1F J M O S, .m2F J M O S, .m3F J M O S, .m1F J M R S, .m2F J M R S, .m3F J M R S, .m3F J M R T, .m2F J M S T,
  .m3F J M S T, .m3F J O Q R, .m2F J O Q S, .m3F J O Q S, .m3F J O Q T, .m1F J O R S, .m2F J O R S, .m3F J O R S
]
private def sp13 : List (OrigSpec) := [
  .m2F J O S T, .m3F J O S T, .m2F J Q R S, .m2F J Q S T, .m3F J Q S T, .m2F K L O Q, .m2F K L O R, .m2F K L O S,
  .m2F K L Q R, .m2F K L Q S, .m2F K L Q T, .m2F K L S T, .m1T K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R,
  .m3T K M O R, .m1T K M O S, .m3T K M O S, .m3T K M O T, .m2T K M Q R, .m2F K M R S, .m3F K M R S, .m3T K M R S,
  .m2T K M S T, .m3F K M S T, .m2T K O Q T, .m3F K O Q T, .m3T K O Q T, .m2F K O R T, .m3T K O R T, .m2F K Q R S
]
private def sp14 : List (OrigSpec) := [
  .m1T L M O Q, .m1T L M O R, .m3T L M Q R, .m2F L O Q R, .m2T L O Q R, .m2T L O Q T, .m3F L O R T, .m3T L O R T,
  .m2F L O S T, .m1F L Q R S, .m3F L Q R S, .m3T L Q R S, .m3F L Q R T, .m2F L Q S T, .m2T L R S T, .m3T L R S T,
  .m1T M O Q R, .m2F M O Q R, .m3F M O Q R, .m2F M O Q S, .m2F M O Q T, .m1F M O R S, .m1T M O R S, .m3F M O R S,
  .m3F M O R T, .m2F M O S T, .m3F M O S T, .m2F M Q R S, .m3F M Q R T, .m2F M Q S T, .m3F M Q S T, .m2T M R S T
]
private def sp15 : List (OrigSpec) := [
  .m3T M R S T, .m2F O Q R S, .m3F O Q R S, .m2F O Q R T, .m3F O Q R T, .m1F O Q S T, .m2F O Q S T, .m2T O Q S T,
  .m1F O R S T, .m2T O R S T, .m3T O R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I,
  .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O, .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D G L,
  .k5 A B D I L, .k5 A B D K L, .k5 A B D O Q, .k5 A B E F G, .k5 A B E F K, .k5 A B E G K, .k5 A B E G L, .k5 A B E G Q
]
private def sp16 : List (OrigSpec) := [
  .k5 A B E I L, .k5 A B E K L, .k5 A B E L Q, .k5 A B F G L, .k5 A B F G Q, .k5 A B F I L, .k5 A B F K L, .k5 A B G K L,
  .k5 A B J K L, .k5 A D E F G, .k5 A D E F L, .k5 A D E G L, .k5 A D E G Q, .k5 A D E I L, .k5 A D E K L, .k5 A D F G L,
  .k5 A D F I L, .k5 A D F K L, .k5 A D I K L, .k5 A D J K L, .k5 A E F G L, .k5 A E F G Q, .k5 A E F I L, .k5 A E F K L,
  .k5 A E F K O, .k5 A E G K L, .k5 A E G L Q, .k5 A E I K L, .k5 A E J K L, .k5 A E L O Q, .k5 A F G K L, .k5 A F G L Q
]
private def sp17 : List (OrigSpec) := [
  .k5 A F G L R, .k5 A F G M O, .k5 A F G O Q, .k5 A F I K L, .k5 A F J K L, .k5 A F J M O, .k5 A F J M Q, .k5 A F L M O,
  .k5 A F L Q R, .k5 A G I K L, .k5 A G I Q R, .k5 A G J K L, .k5 A G L O Q, .k5 A M O Q R, .k5 B D E F G, .k5 B D E F I,
  .k5 B D E F K, .k5 B D E F L, .k5 B D E F O, .k5 B D E F Q, .k5 B D E G L, .k5 B D E G Q, .k5 B D E I K, .k5 B D E I L,
  .k5 B D E I Q, .k5 B D E J K, .k5 B D E K L, .k5 B D E L Q, .k5 B D E M O, .k5 B D E M Q, .k5 B D E O R, .k5 B D F G K
]
private def sp18 : List (OrigSpec) := [
  .k5 B D F G L, .k5 B D F G O, .k5 B D F G Q, .k5 B D F G R, .k5 B D F I L, .k5 B D F I O, .k5 B D F J M, .k5 B D F J O,
  .k5 B D F K L, .k5 B D F L O, .k5 B D F L Q, .k5 B D F L R, .k5 B D G I L, .k5 B D G I M, .k5 B D G K L, .k5 B D G L O,
  .k5 B D G L Q, .k5 B D G L R, .k5 B D G O Q, .k5 B D G Q R, .k5 B D I K L, .k5 B D I L Q, .k5 B D I O Q, .k5 B D J K L,
  .k5 B D J M O, .k5 B D J M Q, .k5 B E F G L, .k5 B E F G Q, .k5 B E F I L, .k5 B E F J M, .k5 B E F K L, .k5 B E F O Q
]
private def sp19 : List (OrigSpec) := [
  .k5 B E G K L, .k5 B E G L Q, .k5 B E I K L, .k5 B E I L O, .k5 B E I L Q, .k5 B E I L R, .k5 B E J K L, .k5 B E J M O,
  .k5 B F G K L, .k5 B F G L Q, .k5 B F G M O, .k5 B F G O Q, .k5 B F I K L, .k5 B F I L Q, .k5 B F J K L, .k5 B F J M O,
  .k5 B F J M Q, .k5 B F K M O, .k5 B G I K L, .k5 B G I M O, .k5 B G I O Q, .k5 B G K Q R, .k5 B G L O Q, .k5 B I J K L,
  .k5 B I L Q R, .k5 B L O Q T, .k5 D E F I L, .k5 D E G L Q, .k5 D F G K L, .k5 D F I K L, .k5 D F I L Q, .k5 D F I L R
]
private def sp20 : List (OrigSpec) := [
  .k5 D F I O Q, .k5 D F I Q R, .k5 D F J K L, .k5 D F J M O, .k5 D F J M Q, .k5 D F K M O, .k5 D F K Q R, .k5 D F M O Q,
  .k5 D G I K L, .k5 D G I K O, .k5 D G I M O, .k5 D G I O Q, .k5 D G K M O, .k5 D G K O Q, .k5 D G L O Q, .k5 D I J K L,
  .k5 D I K M O, .k5 D I K Q R, .k5 D I M O Q, .k5 D J K L O, .k5 D J K L Q, .k5 D J K L R, .k5 D J K M O, .k5 D J K M S,
  .k5 D J K O Q, .k5 D J K O R, .k5 D J K O S, .k5 D J L O Q, .k5 D J M O Q, .k5 D K M O Q, .k5 D L M O Q, .k5 D L Q R T
]
private def sp21 : List (OrigSpec) := [
  .k5 D O Q R S, .k5 D O Q R T, .k5 D O Q S T, .k5 E F G K L, .k5 E F G K Q, .k5 E F G L O, .k5 E F G L Q, .k5 E F G L R,
  .k5 E F G M O, .k5 E F G M R, .k5 E F G O Q, .k5 E F G Q R, .k5 E F I J K, .k5 E F I K L, .k5 E F I K O, .k5 E F I L O,
  .k5 E F I L Q, .k5 E F I L R, .k5 E F I M O, .k5 E F I O Q, .k5 E F I Q R, .k5 E F J K L, .k5 E F J M O, .k5 E F J M Q,
  .k5 E F K M O, .k5 E F K O Q, .k5 E F K Q R, .k5 E F L M O, .k5 E F L O Q, .k5 E F L Q R, .k5 E F M R T, .k5 E G I K L
]
private def sp22 : List (OrigSpec) := [
  .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I O Q, .k5 E G I Q R, .k5 E G J K L, .k5 E G K O Q, .k5 E G K Q R,
  .k5 E G K S T, .k5 E G L M O, .k5 E G L O Q, .k5 E G L O R, .k5 E G L Q R, .k5 E G L Q T, .k5 E G L R S, .k5 E G O Q T,
  .k5 E G Q R T, .k5 E G Q S T, .k5 E G R S T, .k5 E I J K L, .k5 E I K M O, .k5 E I K M R, .k5 E I L O Q, .k5 E I L Q R,
  .k5 E I L Q T, .k5 E I M O Q, .k5 E I Q R T, .k5 E J K M O, .k5 E J K O Q, .k5 E J K O S, .k5 E J M O Q, .k5 E K M O Q
]
private def sp23 : List (OrigSpec) := [
  .k5 E K Q S T, .k5 E K R S T, .k5 E L M O Q, .k5 E L O Q T, .k5 E L O S T, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T,
  .k5 E Q R S T, .k5 F G K M O, .k5 F G K O Q, .k5 F G K Q R, .k5 F G K Q T, .k5 F G L M O, .k5 F G L O Q, .k5 F G L Q R,
  .k5 F G L Q T, .k5 F I J K L, .k5 F I K M O, .k5 F I K M R, .k5 F I K M S, .k5 F I K O Q, .k5 F I L O Q, .k5 F I L O T,
  .k5 F I L Q R, .k5 F I L Q T, .k5 F I M O Q, .k5 F I M Q R, .k5 F I Q R T, .k5 F J K O Q, .k5 F J K Q R, .k5 F J K S T
]
private def sp24 : List (OrigSpec) := [
  .k5 F J L O Q, .k5 F J L S T, .k5 F J M O Q, .k5 F J M O T, .k5 F J M Q R, .k5 F J M Q T, .k5 F J M R S, .k5 F J M S T,
  .k5 F J O S T, .k5 F J Q S T, .k5 F J R S T, .k5 F K M O Q, .k5 F K M S T, .k5 F K Q S T, .k5 F L M O Q, .k5 F L M O S,
  .k5 F L O Q T, .k5 F L Q R T, .k5 F L Q S T, .k5 F L R S T, .k5 F Q R S T, .k5 G I J K L, .k5 G I K M O, .k5 G I K M R,
  .k5 G I K M S, .k5 G I K O Q, .k5 G I K Q R, .k5 G I K Q T, .k5 G I L M O, .k5 G I L O Q, .k5 G I L O R, .k5 G I L O T
]
private def sp25 : List (OrigSpec) := [
  .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I M O Q, .k5 G I M Q R, .k5 G I M Q T, .k5 G I O Q T, .k5 G I O R T,
  .k5 G I Q R S, .k5 G I Q R T, .k5 G I Q S T, .k5 G K M O Q, .k5 G K M O R, .k5 G K M O S, .k5 G K M O T, .k5 G K M R T,
  .k5 G K M S T, .k5 G K O Q T, .k5 G K O R T, .k5 G K O S T, .k5 G K Q R T, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O Q,
  .k5 G L O Q R, .k5 G L O Q T, .k5 G L O S T, .k5 G L Q R T, .k5 G L Q S T, .k5 G L R S T, .k5 G M Q R T, .k5 G M R S T
]
private def sp26 : List (OrigSpec) := [
  .k5 G O Q S T, .k5 G O R S T, .k5 G Q R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S,
  .k5 I J K L T, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K O Q, .k5 I J K Q R, .k5 I J L M O,
  .k5 I J L M Q, .k5 I J L O Q, .k5 I J L O R, .k5 I J L Q R, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O Q,
  .k5 I K M O R, .k5 I K M R S, .k5 I K M S T, .k5 I K O Q T, .k5 I K O S T, .k5 I K R S T, .k5 I L M O Q, .k5 I L Q R T
]
private def sp27 : List (OrigSpec) := [
  .k5 I L R S T, .k5 I M Q S T, .k5 I M R S T, .k5 I Q R S T, .k5 J Q R S T, .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R T,
  .k5 K M O S T, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M Q R T, .k5 L M Q S T,
  .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M Q R S T, .k6 A B D F G I, .k6 A B D F I J, .k6 A B D F J O,
  .k6 A B D F J R, .k6 A B D F J S, .k6 A B D F J T, .k6 A B D F K M, .k6 A B D F M O, .k6 A B D F M S, .k6 A B D F R S, .k6 A B D G I J
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D G K Q, .k6 A B D I J S, .k6 A B D I J T, .k6 A B D I K M, .k6 A B D I O S, .k6 A B D J K M, .k6 A B D J K S, .k6 A B D J M O,
  .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T, .k6 A B D J O Q, .k6 A B D J O S, .k6 A B D J O T, .k6 A B D J Q S,
  .k6 A B D J R S, .k6 A B D J S T, .k6 A B D M R S, .k6 A B D M S T, .k6 A B D O Q R, .k6 A B D O S T, .k6 A B D Q R S, .k6 A B E F J O,
  .k6 A B E F J S, .k6 A B E F J T, .k6 A B E G I J, .k6 A B E I K M, .k6 A B E I M O, .k6 A B E J M O, .k6 A B E J R S, .k6 A B F G I J
]
private def sp29 : List (OrigSpec) := [
  .k6 A B F J S T, .k6 A B F K R S, .k6 A B F M R S, .k6 A B J M O Q, .k6 A B J M O R, .k6 A B J M O S, .k6 A B J M R S, .k6 A B J M R T,
  .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J O S T, .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B M O Q R, .k6 A B O Q R S, .k6 A D E F I J,
  .k6 A D E F J S, .k6 A D E J K M, .k6 A D F G I J, .k6 A D F I O S, .k6 A D F J S T, .k6 A D F K M S, .k6 A D J K M R, .k6 A D J K M S,
  .k6 A D J K O S, .k6 A D J K R S, .k6 A D J M O R, .k6 A D J M O S, .k6 A D J M R S, .k6 A D J M S T, .k6 A D M O Q R, .k6 A D M Q R S
]
private def sp30 : List (OrigSpec) := [
  .k6 A D O Q R S, .k6 A E F G I J, .k6 A E F I J M, .k6 A E F I J S, .k6 A E F I M S, .k6 A E F I O S, .k6 A E F J O S, .k6 A E F J R S,
  .k6 A E F J S T, .k6 A E G I J O, .k6 A E G I J S, .k6 A E G I J T, .k6 A E G I M S, .k6 A E I M O R, .k6 A E I M O S, .k6 A E I M R S,
  .k6 A E J K S T, .k6 A E J M O S, .k6 A E J M S T, .k6 A F G K M S, .k6 A F J O S T, .k6 A G I J S T, .k6 A J K M R S, .k6 A J K M S T,
  .k6 A J M O Q R, .k6 A J M O R S, .k6 A J M O S T, .k6 A J O Q R S, .k6 A J O Q R T, .k6 A M O Q R S, .k6 A M O Q R T, .k6 B D F G I J
]
private def sp31 : List (OrigSpec) := [
  .k6 B D F I M O, .k6 B D F J R S, .k6 B D F K M S, .k6 B D F Q R S, .k6 B D I K M R, .k6 B D I K M S, .k6 B D I K O S, .k6 B D I M O S,
  .k6 B D J K M R, .k6 B D J K M S, .k6 B D J K O S, .k6 B D J K Q S, .k6 B D J K R S, .k6 B D J L Q R, .k6 B D J M O Q, .k6 B D J M O R,
  .k6 B D J M O S, .k6 B D J M Q S, .k6 B D J M R S, .k6 B D J M S T, .k6 B D J O S T, .k6 B D K M R S, .k6 B D M O Q R, .k6 B D O Q R S,
  .k6 B E F G I J, .k6 B E F J O S, .k6 B E F J O T, .k6 B E F J R S, .k6 B E F J S T, .k6 B E G I J O, .k6 B E G I J T, .k6 B E G K M S
]
private def sp32 : List (OrigSpec) := [
  .k6 B E I J S T, .k6 B E J K M R, .k6 B E J K M S, .k6 B E J L M R, .k6 B E J M R S, .k6 B E J M S T, .k6 B E J O R S, .k6 B E J O S T,
  .k6 B F I K O S, .k6 B J K M R S, .k6 B J M O Q R, .k6 B J M O R S, .k6 B J O Q R S, .k6 B M O Q R S, .k6 B M O Q R T, .k6 D E F G I J,
  .k6 D E F I J O, .k6 D E F I J R, .k6 D E F I J S, .k6 D E F I J T, .k6 D E F I K M, .k6 D E F I M R, .k6 D E F I M S, .k6 D E F I Q S,
  .k6 D E F I R S, .k6 D E F J L O, .k6 D E F J L Q, .k6 D E F J O R, .k6 D E F J O S, .k6 D E F J O T, .k6 D E F J R S, .k6 D E F J S T
]
private def sp33 : List (OrigSpec) := [
  .k6 D E F K M S, .k6 D E F M O S, .k6 D E F O S T, .k6 D E G I J O, .k6 D E G I J R, .k6 D E G I J S, .k6 D E G I J T, .k6 D E G I K M,
  .k6 D E G I M S, .k6 D E G I R S, .k6 D E G J Q S, .k6 D E G J R S, .k6 D E G K M S, .k6 D E I J R S, .k6 D E I J S T, .k6 D E I K O R,
  .k6 D E I K O S, .k6 D E I K Q S, .k6 D E I K R S, .k6 D E I L M R, .k6 D E I L O S, .k6 D E I M R S, .k6 D E J K M R, .k6 D E J K M S,
  .k6 D E J M O R, .k6 D E J M O S, .k6 D E J M R S, .k6 D E J M S T, .k6 D E J O S T, .k6 D E K L Q R, .k6 D E K M S T, .k6 D E L Q R S
]
private def sp34 : List (OrigSpec) := [
  .k6 D E O Q R S, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I K M, .k6 D F G J L M, .k6 D F G K M R,
  .k6 D F G K M S, .k6 D F I K M R, .k6 D F I K M S, .k6 D F I K M T, .k6 D F I K O S, .k6 D F I K R S, .k6 D F I M Q R, .k6 D F I M R S,
  .k6 D F I O R S, .k6 D F I Q R S, .k6 D F K M R S, .k6 D F K M S T, .k6 D F K O Q R, .k6 D F M O Q R, .k6 D F M O S T, .k6 D F M Q R S,
  .k6 D F O Q R S, .k6 D G I J S T, .k6 D G I L O S, .k6 D G K M S T, .k6 D I K Q R S, .k6 D I M O Q R, .k6 D I M O R S, .k6 D I M Q R S
]
private def sp35 : List (OrigSpec) := [
  .k6 D I O Q R S, .k6 D J K M Q R, .k6 D J K M Q S, .k6 D J K M R S, .k6 D J K M S T, .k6 D J K O Q R, .k6 D J K O R S, .k6 D J K O S T,
  .k6 D J K Q R S, .k6 D J M O Q R, .k6 D J M O R S, .k6 D J M O S T, .k6 D J M Q R S, .k6 D J O Q R S, .k6 D K L Q R S, .k6 D M O Q R S,
  .k6 D M O Q R T, .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K M,
  .k6 E F G I M R, .k6 E F G I Q R, .k6 E F G J L M, .k6 E F G J L O, .k6 E F G J R S, .k6 E F G K M R, .k6 E F G K M S, .k6 E F I J R S
]
private def sp36 : List (OrigSpec) := [
  .k6 E F I K M R, .k6 E F I K M S, .k6 E F K L M R, .k6 E F K L Q R, .k6 E F K O Q R, .k6 E F K O S T, .k6 E F M O S T, .k6 E F O Q R S,
  .k6 E G I K M R, .k6 E G K M R S, .k6 E J K M S T, .k6 E J M O Q R, .k6 E J M O S T, .k6 E M O Q R S, .k6 F G I J M O, .k6 F G I J M S,
  .k6 F G I J Q R, .k6 F G I J R S, .k6 F G I J S T, .k6 F G I K M R, .k6 F G I K M S, .k6 F G I M Q R, .k6 F G I M R S, .k6 F G I Q R S,
  .k6 F G J L M R, .k6 F G J M R S, .k6 F G K M Q R, .k6 F G K M Q S, .k6 F G K M R S, .k6 F G K M S T, .k6 F G O Q R S, .k6 F I K M R S
]
private def sp37 : List (OrigSpec) := [
  .k6 F I K M S T, .k6 F I K O R S, .k6 F I L M R S, .k6 F I L O Q R, .k6 F I M O Q R, .k6 F I M O R S, .k6 F I M O S T, .k6 F I M Q R S,
  .k6 F K O Q R S, .k6 F K O Q R T, .k6 F M O Q R S, .k6 F M O Q R T, .k6 G M O Q R S, .k6 I K O Q R S, .k6 I M O Q R S, .k6 J K M Q R S,
  .k6 J K O Q R S, .k6 J M O Q R S, .k6 J M O Q R T, .k6 K L O Q R S, .k6 K L O Q R T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G,
  .j44 A I B F E G, .j44 A I D E B F, .j44 A I D F E G, .j44 A J B D E F, .j44 A J B D G I, .j35 A J B E F I, .j35 A J B E G I, .j35 A J D B E F
]
private def sp38 : List (OrigSpec) := [
  .j35 A J D B E I, .j35 A J D B F I, .j35 A J D E F I, .j35 A J D F G I, .j35 A K J B D F, .j35 A K J B D G, .j35 A K J B D I, .j35 A K J B E F,
  .j35 A K J D E F, .j35 A K J D E I, .j35 A K J D F I, .j35 A K J E G I, .j35 A M J B D F, .j35 A M J B D I, .j35 A M J B D K, .j35 A M J B G I,
  .j35 A M J D E K, .j35 A M J D F K, .j35 A M J E F I, .j44 A O B D F J, .j35 A O B D J M, .j35 A O D B E J, .j35 A O D B F J, .j35 A O D D J K,
  .j35 A O D D J M, .j35 A O D E F J, .j35 A O D G J M, .j35 A O F B D F, .j35 A O J B D F, .j35 A O J B D I, .j35 A O J B E F, .j35 A O J B E I
]
private def sp39 : List (OrigSpec) := [
  .j35 A O J D F K, .j35 A O J D J M, .j35 A O J E F I, .j35 A O J E F J, .j35 A O J E F M, .j35 A O M B D F, .j35 A O M B D J, .j35 A O M B E J,
  .j35 A O M D J K, .j35 A O M E F I, .j35 A O M E J K, .j44 A Q M O F L, .j44 A S J O D J, .j44 B I D E F G, .j44 B I D F E G, .j44 B J D E F I,
  .j44 B J D E G I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j35 B K J D G I, .j35 B K J F G I, .j44 B L D I E G, .j44 B M D E F K,
  .j44 B M D F E K, .j44 B M D F G K, .j44 B M D I E K, .j44 B M D I F K, .j44 B M E F G K, .j44 B M E J F I, .j44 B M E J F K, .j35 B M D E I K
]
private def sp40 : List (OrigSpec) := [
  .j35 B M J D F I, .j35 B M J D F K, .j35 B M J D G K, .j35 B M J D I K, .j35 B M J D J K, .j35 B M J E G I, .j35 B M J F G K, .j35 B M J F I K,
  .j35 B M J F I L, .j35 B M J G I K, .j44 B O D E F J, .j44 B O D K E L, .j44 B O D M I L, .j44 B O F M D K, .j35 B O D D J K, .j35 B O D D J M,
  .j35 B O D E F J, .j35 B O D F I K, .j35 B O J D F I, .j35 B O J D I L, .j35 B O J D I M, .j35 B O J D J M, .j35 B O J E F M, .j35 B O J E G I,
  .j35 B O J E I M, .j35 B O M D I K, .j35 B O M D I L, .j35 B O M D J K, .j35 B O M D J L, .j35 B Q D G I J, .j35 B Q J D I M, .j35 B Q J E G I
]
private def sp41 : List (OrigSpec) := [
  .j35 B Q O D I K, .j35 B Q O D J M, .j35 B Q O E F M, .j44 B R D E L O, .j35 D I F E F G, .j35 D J E F G I, .j35 D J F E G I, .j35 D K J E F I,
  .j35 D K J E G I, .j35 D K J F G I, .j44 D L F I E G, .j44 D L F K E G, .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J,
  .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K F J, .j44 D L J K G I, .j35 D L K E G I, .j44 D M F I E K, .j44 D M F I E L, .j44 D M F J J K,
  .j35 D M F E G K, .j35 D M I E F K, .j35 D M I F G K, .j35 D M J E F I, .j35 D M J E F K, .j35 D M J E F L, .j35 D M J E G I, .j35 D M J E G K
]
private def sp42 : List (OrigSpec) := [
  .j35 D M J E G L, .j35 D M J E I K, .j35 D M J E J K, .j35 D M J E J L, .j35 D M J F G I, .j35 D M J F G K, .j35 D M J F G L, .j35 D M J F I K,
  .j35 D M J F K L, .j35 D M J G I K, .j35 D M J G K L, .j44 D O F I E L, .j44 D O F I G L, .j44 D O F K E G, .j44 D O F K E I, .j44 D O F K E L,
  .j44 D O F K G L, .j44 D O F M E K, .j44 D O F M G K, .j44 D O F M G L, .j44 D O F M I L, .j44 D O I K E L, .j44 D O I M E K, .j44 D O I M F K,
  .j44 D O I M G L, .j44 D O J K E L, .j44 D O J K G L, .j44 D O J K I L, .j44 D O J M E F, .j44 D O J M E I, .j44 D O J M E J, .j44 D O J M E K
]
private def sp43 : List (OrigSpec) := [
  .j44 D O J M E L, .j44 D O J M F G, .j44 D O J M F I, .j44 D O J M F K, .j44 D O J M F L, .j44 D O J M G K, .j44 D O J M G L, .j44 D O J M I L,
  .j44 D O K M E L, .j44 D O K M F I, .j44 D O K M F J, .j44 D O K M G L, .j35 D O J E F I, .j35 D O J E F M, .j35 D O J E I K, .j35 D O J E I L,
  .j35 D O J E I M, .j35 D O J F I K, .j35 D O M E F I, .j35 D O M E F K, .j35 D O M E F L, .j35 D O M E I K, .j35 D O M E I L, .j35 D O M E J K,
  .j35 D O M E J L, .j35 D O M F I K, .j44 D Q F G E L, .j44 D Q F K E L, .j44 D Q F M G K, .j44 D Q F O E G, .j44 D Q F O E K, .j44 D Q F O E L
]
private def sp44 : List (OrigSpec) := [
  .j44 D Q F O G I, .j44 D Q F O G K, .j44 D Q F O I K, .j44 D Q I K E G, .j44 D Q I K E L, .j44 D Q I M E G, .j44 D Q I M E K, .j44 D Q I M E L,
  .j44 D Q I O E K, .j44 D Q I O E L, .j44 D Q I O F K, .j44 D Q I O G K, .j44 D Q J K E G, .j44 D Q J M E K, .j44 D Q J O E L, .j44 D Q J O F G,
  .j44 D Q J O F K, .j44 D Q J O F L, .j44 D Q J O G K, .j44 D Q J O G L, .j44 D Q K M E L, .j35 D Q J F G I, .j35 D Q J F I M, .j35 D Q O E F I,
  .j35 D Q O E F J, .j35 D Q O E F K, .j35 D Q O E F L, .j35 D Q O E F M, .j35 D Q O E G J, .j35 D Q O E I J, .j35 D Q O E I K, .j35 D Q O E I M
]
private def sp45 : List (OrigSpec) := [
  .j35 D Q O E J K, .j35 D Q O E J L, .j35 D Q O F I K, .j35 D Q O F J L, .j35 D Q O F K L, .j35 D Q O G K L, .j44 D R F G E L, .j44 D R F G O Q,
  .j44 D R F O O Q, .j44 D R G I E Q, .j44 D R G K E L, .j44 D R G K E Q, .j44 D R I K E G, .j44 D R I K E L, .j44 D R I K E Q, .j44 D R I L E Q,
  .j44 D R I M E K, .j44 D R I M E L, .j44 D R J M E L, .j44 D R J M E Q, .j44 D R J M O Q, .j44 D R J O E Q, .j44 D R J O O Q, .j44 D R K M O Q,
  .j44 D R K O E L, .j44 D R K O E Q, .j35 D R F G I J, .j35 D R J E F Q, .j35 D R J E K M, .j35 D R J E K Q, .j35 D R J F G I, .j35 D R J F G K
]
private def sp46 : List (OrigSpec) := [
  .j35 D R J F G M, .j35 D R J F K M, .j35 D R J F K O, .j35 D R J F L M, .j35 D R J G K O, .j35 D R J G K Q, .j35 D R J G L M, .j35 D R J I L Q,
  .j35 D R J I M O, .j35 D R J K O Q, .j35 D R J M O Q, .j44 D S F O O Q, .j44 D S I M F J, .j44 D S J M O Q, .j44 D S K M F J, .j35 D S J E F J,
  .j35 D S J E K M, .j35 D S J E K O, .j35 D S J E K Q, .j35 D S J E M R, .j35 D S J F I R, .j35 D S J F K O, .j35 D S J F K R, .j35 D S J F L R,
  .j35 D S J F M Q, .j35 D S J F M R, .j35 D S J G K O, .j35 D S J G K Q, .j35 D S J G K R, .j35 D S J I K R, .j35 D S J I M O, .j35 D S J I M Q
]
private def sp47 : List (OrigSpec) := [
  .j35 D S J I M R, .j35 D S J K M R, .j35 D S J O Q R, .j35 D S M O Q R, .j35 D S O F M R, .j35 D S O J M R, .j44 D T J M M S, .j44 D T J M O Q,
  .j35 E K J F G I, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K G I, .j44 E M F J G L, .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F G L,
  .j35 E M J F I K, .j35 E M J G I K, .j44 E O F I G L, .j44 E O F K G L, .j44 E O F K I L, .j44 E O F M G L, .j44 E O I K F L, .j44 E O I K G L,
  .j44 E O J K F G, .j44 E O J K G L, .j44 E O J M F G, .j44 E O J M F L, .j44 E O J M G L, .j44 E O J M I K, .j44 E O J M I L, .j44 E O K M F J
]
private def sp48 : List (OrigSpec) := [
  .j35 E O J F G I, .j35 E O M F I K, .j44 E Q F I G L, .j44 E Q F M G L, .j44 E Q F O G K, .j44 E Q F O G L, .j44 E Q I K F L, .j44 E Q I M F L,
  .j44 E Q I O F L, .j44 E Q J K G L, .j44 E Q J M F L, .j44 E Q J M G L, .j44 E Q J O F L, .j44 E Q J O I L, .j44 E Q M O F L, .j44 E Q M O G K,
  .j35 E Q O F G L, .j35 E Q O F I K, .j44 E R F I G Q, .j44 E R F K G L, .j44 E R F K G Q, .j44 E R F L G Q, .j44 E R F M G L, .j44 E R G K F Q,
  .j44 E R I K F Q, .j44 E R I K G Q, .j44 E R I L F Q, .j44 E R I M F L, .j44 E R I O G L, .j44 E R I O G Q, .j44 E R J K F L, .j44 E R J M F L
]
private def sp49 : List (OrigSpec) := [
  .j44 E R K O F L, .j44 E R K O F Q, .j44 E R K O G Q, .j44 E R K Q F L, .j44 E R K Q G L, .j35 E R J F G M, .j35 E R J F L M, .j44 F L J K G I,
  .j44 F L J K G K, .j44 F L J K I K, .j35 F M J G I J, .j35 F M J G I K, .j35 F M J G I L, .j35 F M J G J K, .j35 F M J G J L, .j35 F M J G K L,
  .j44 F O I K G L, .j44 F O I M G K, .j44 F O I M G L, .j44 F O J K G L, .j44 F O J M G I, .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I J,
  .j44 F O J M I K, .j44 F O J M I L, .j44 F O J M K L, .j44 F O K M G I, .j44 F O K M G L, .j44 F O K M I K, .j44 F O K M I L, .j35 F O J G I J
]
private def sp50 : List (OrigSpec) := [
  .j35 F O J G I L, .j35 F O J G J L, .j35 F O M G I J, .j44 F Q I M G L, .j44 F Q I O G K, .j44 F Q I O G L, .j44 F Q J K G I, .j44 F Q J K G L,
  .j44 F Q J K K L, .j44 F Q J M G I, .j44 F Q J M G K, .j44 F Q J M G L, .j44 F Q J M I K, .j44 F Q J O G I, .j44 F Q J O G K, .j44 F Q J O G L,
  .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q M O G K, .j44 F Q M O G L, .j44 F Q M O I K, .j44 F Q M O I L, .j44 F Q M O J K, .j44 F Q M O K L,
  .j44 F R I K G Q, .j44 F R I L G Q, .j44 F R I M G K, .j44 F R I M G L, .j44 F R I M G Q, .j44 F R I O K Q, .j44 F R I Q G Q, .j44 F R J K G L
]
private def sp51 : List (OrigSpec) := [
  .j44 F R J K G Q, .j44 F R J M G I, .j44 F R J M G K, .j44 F R J M G L, .j44 F R J M G Q, .j44 F R J M I L, .j44 F R J M O Q, .j44 F R J O G L,
  .j44 F R J Q G K, .j44 F R J Q G L, .j44 F R K M G Q, .j44 F R K O G L, .j44 F R K Q G L, .j44 F R M O G L, .j44 F R M Q G L, .j35 F R I G L M,
  .j35 F R J G I M, .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G K M, .j35 F R J G K O, .j35 F R J G K Q, .j35 F R J G L O, .j35 F R J G L Q,
  .j35 F R J I K M, .j35 F R J I K O, .j35 F R J I K Q, .j35 F R J I L M, .j35 F R J I L O, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I O Q
]
private def sp52 : List (OrigSpec) := [
  .j35 F R J K O Q, .j35 F R J L O Q, .j35 F R J M O Q, .j35 F R K I O Q, .j35 F R M K L Q, .j44 F S I O L Q, .j44 F S J M G R, .j44 F S J M I Q,
  .j44 F S J M K M, .j44 F S J M L R, .j44 F S J M M O, .j44 F S J O G Q, .j44 F S J O I Q, .j44 F S J O K M, .j44 F S J Q G K, .j44 F S K M L Q,
  .j44 F S K O L R, .j44 F S M O Q R, .j35 F S J G I J, .j35 F S J G I R, .j35 F S J G K M, .j35 F S J G K O, .j35 F S J G K Q, .j35 F S J G K R,
  .j35 F S J G L O, .j35 F S J G O R, .j35 F S J G Q R, .j35 F S J I K M, .j35 F S J I K O, .j35 F S J I K Q, .j35 F S J I K R, .j35 F S J I L Q
]
private def sp53 : List (OrigSpec) := [
  .j35 F S J I M O, .j35 F S J I M Q, .j35 F S J I M R, .j35 F S J I O R, .j35 F S J I Q R, .j35 F S J K M R, .j35 F S J K O R, .j35 F S J M O R,
  .j35 F S J M Q R, .j35 F S J O Q R, .j35 F S K G Q R, .j35 F S M G K M, .j35 F S O G M Q, .j35 F S R I K M, .j44 F T J M I J, .j44 F T J S O S,
  .j35 F T J G I J, .j35 F T J K M S, .j35 F T J M O S, .j44 G O J M K L, .j44 G Q I M K L, .j44 G Q J O K L, .j44 G Q K M I J, .j44 G R I M L Q,
  .j44 G R I O L Q, .j44 G R J M L Q, .j44 G R K M I J, .j44 G R K M I Q, .j44 G R K M L Q, .j44 G R K M O Q, .j35 G R J K L M, .j35 G R J K M Q
]
private def sp54 : List (OrigSpec) := [
  .j35 G R J L O Q, .j44 G S I O Q R, .j44 G S J M K M, .j44 G S J M L R, .j44 G S J M O Q, .j44 G S J M Q R, .j44 G S J O K M, .j44 G S J O Q R,
  .j44 G S K M I J, .j44 G S K M L Q, .j44 G S K M L R, .j44 G S K M Q R, .j44 G S K O L R, .j44 G S K O Q R, .j44 G T L O I J, .j44 I Q K M L O,
  .j44 I R J K L Q, .j44 I R J M K Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q, .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M O Q,
  .j35 I R J K O Q, .j35 I R J L O Q, .j35 I R J M O Q, .j44 I S J K L O, .j44 I S J K L R, .j44 I S J M K M, .j44 I S J M K O, .j44 I S J M K R
]
private def sp55 : List (OrigSpec) := [
  .j44 I S J M L O, .j44 I S J M L Q, .j44 I S J M L R, .j44 I S J M O R, .j44 I S J M Q R, .j44 I S J O K Q, .j44 I S J O K R, .j44 I S J O L Q,
  .j44 I S J O M Q, .j44 I S J O M R, .j44 I S J O Q R, .j44 I S K M L O, .j44 I S K M L Q, .j44 I S K M L R, .j44 I S K M O Q, .j44 I S K M O R,
  .j44 I S K M Q R, .j44 I S K O L R, .j35 I S J K M R, .j35 I S J K O R, .j35 I S J K Q R, .j35 I S J L O R, .j35 I S J L Q R, .j35 I S J M O R,
  .j35 I S J M Q R, .j35 I S J O Q R, .j44 I T J K L R, .j44 I T J S K Q, .j44 I T J S L Q, .j44 I T J S M O, .j44 I T J S M R, .j44 I T J S M S
]
private def sp56 : List (OrigSpec) := [
  .j44 I T J S O Q, .j44 I T J S O R, .j44 I T J S Q R, .j44 I T M R O Q, .j44 I T R S O Q, .j35 I T J K M S, .j35 I T J K O R, .j35 I T J K O S,
  .j35 I T J L Q S, .j35 I T J M O S, .j35 I T J O Q R, .j35 J R M K O Q, .j35 J S M K M R, .j35 J S M K O R, .j35 J S M L O R, .j35 J S M O Q R,
  .j35 J S O K M R, .j35 J S O K Q R, .j35 J S O L O R, .j35 J S O L Q R, .j35 J S O M O R, .j35 J S O M Q R, .j35 J S R K M Q, .j35 J S R K M R,
  .j35 J S R K O Q, .j35 J S R M O Q, .j35 J S R M O R, .j44 J T R S K M, .j44 J T R S M O, .j44 J T R S O Q, .j44 J T R S O S, .j35 J T M K M S
]
private def sp57 : List (OrigSpec) := [
  .j35 J T O M O S, .j35 J T O M Q R, .j35 J T S K M R, .j35 J T S K M S, .j35 J T S K O Q, .j35 J T S M O Q, .j35 J T S M O R, .j35 J T S M O S,
  .j35 J T S O Q R, .j44 K Q M O L M, .j44 K R M O L Q, .j44 K R M O O Q, .j35 K R M L O Q, .j44 K S M O L Q, .j44 K S M O L R, .j44 K S M O Q R,
  .j44 K S M Q L R, .j35 K S M L O Q, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S M O Q R, .j35 K S O L Q R, .j44 K T M O O Q, .j44 K T M O O R,
  .j44 K T M O Q R, .j44 K T M R O Q, .j44 K T M S L Q, .j44 K T M S O Q, .j44 K T M S Q R, .j44 K T O R L Q, .j44 K T O S L Q, .j44 K T O S Q R
]
private def sp58 : List (OrigSpec) := [
  .j44 K T R S L O, .j44 K T R S L Q, .j44 K T R S O Q, .j44 K T R S Q R, .j35 K T M L Q S, .j44 L S M O Q R, .j44 L T M O Q R, .j44 L T M R O Q,
  .j44 L T R S O Q, .j35 M S Q O Q R, .j35 M S R O Q R, .j44 M T R S O Q, .j35 M T S O Q R, .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.leaf sp7) (.node (.leaf sp8) (.leaf sp9))) (.node (.node (.leaf sp10) (.leaf sp11)) (.node (.leaf sp12) (.leaf sp13))))) (.node (.node (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16))) (.node (.node (.leaf sp17) (.leaf sp18)) (.node (.leaf sp19) (.leaf sp20)))) (.node (.node (.node (.leaf sp21) (.leaf sp22)) (.node (.leaf sp23) (.leaf sp24))) (.node (.node (.leaf sp25) (.leaf sp26)) (.node (.leaf sp27) (.leaf sp28)))))) (.node (.node (.node (.node (.leaf sp29) (.node (.leaf sp30) (.leaf sp31))) (.node (.node (.leaf sp32) (.leaf sp33)) (.node (.leaf sp34) (.leaf sp35)))) (.node (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39))) (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.leaf sp43))))) (.node (.node (.node (.leaf sp44) (.node (.leaf sp45) (.leaf sp46))) (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50)))) (.node (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54))) (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P I J T,P E F I],[k A A A,k A A B,k A A G,k A A J,k D T Q,k E D A,k F B S,k F K B,k D E L]), ([P L Q R,N I J S,P I L O,N J M O,P M S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J A B,k E G A,k E G F,k I F F,k J E S,k D O O,k F I T,k F L G,k J G L,k J B A,k D T R,k E D B,k G E D,k G T E,k D E L]),
  ([P L Q S,P K S T,N J M O,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J J,k E D A,k E F T,k E G A,k A A I,k E G F,k D K S,k I E T,k B T I,k B J I,k I E G,k J F T,k B B I,k B T J,k F O T,k B L B,k I E D,k B L F,k E D K,k F L R,k I F F,k J A F,k J G M,k D Q S,k E A E,k I S Q,k J B E,k F E B,k I O O,k J G L,k B T L,k D O K,k D O S,k E K G,k D F T,k F G I,k G I R,k I T J,k E L G,k F I T,k D I D]), ([P D J K,N E J K,P Q R S,P K O S,P O S T,P M S T],[k A A J,k A A K,k F J D,k A A I,k D S I,k D S J,k F I T,k J E T]),
  ([N K M S,N I K O,P I L R,P L R S,P Q R S],[k A A G,k A A J,k A A L,k I T K,k A A I,k I E I,k J E T,k E D F]), ([N E F I,P K S T,P Q R S,N F I L,N J M O,P O S T,P M S T,P L R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A Q A,k D D B,k D O Q,k B J J,k D R S,k E D A,k A A I,k E G F,k D E A,k D K S,k I E T,k B R M,k A O T,k J A G,k B J I,k I E G,k A D D,k I S J,k D F D,k B L F,k D O K,k I S R,k E R O,k F E L,k I F E,k J A F,k I T Q,k J G R,k D O S,k D Q S,k J G Q,k E S D,k F M O,k D B S,k E D B,k E Q K,k G E E,k G I R,k B T L,k D F T,k E K G,k F Q T,k I O Q,k D L A]),
  ([P K M S,P E F I,P I L O,P M S T,P D E K],[k A A A,k A A G,k A A J,k A A K,k J G L,k E G F,k J B A,k F I T,k F L G,k D T R,k E D B,k G E D,k G T E,k D E L]), ([N I K M,N D J K,P E F I,N E J K],[k A A G,k A A J,k A A K,k D T R,k E D B,k G E D,k G T E,k D E L]),
  ([N D J M,N B D G,P L R S,N K O S,N J M O,P G L O],[k A A A,k A A B,k A A G,k A A L,k G J B,k B J J,k I E T,k D G Q,k B J I,k B F J,k I R J,k B F B,k G J A,k D G L]), ([N D E F,P A D J,P Q R S,P L R S,P M S T,N K O S,N J M O,P B D J,N L Q R,N L O Q,N A M O,P D G I,N E J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E D A,k A E E,k B T K,k D E L,k A A I,k I E G,k E K M,k F T B,k F J T,k G T F,k E I B,k D F O,k D T L,k D T M,k E L O,k J I B,k G Q L,k E L G,k I S R,k J B M,k B F S,k G L S,k D G Q]),
  ([N J M S,N B D F,P F L Q,N D J O,P L R S,P Q R S],[k A A J,k A A L,k A A I,k I L F,k J B M,k D G I,k G L Q]), ([N D J K,P L R S,N J M O,P M S T,P Q R S,N A M O,N L O Q,N L Q R,P D G I,N E J K,P O S T,N K O Q,P E F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k J G L,k J I A,k B J J,k D B S,k D I D,k D L S,k D T Q,k E D A,k G E S,k A A I,k E A R,k I E I,k B J I,k I F G,k F L K,k E D F,k B F B,k I A Q,k J B D,k D K K,k J I D,k F B M,k G E J,k D M S,k D Q J,k D Q K,k I F A,k I R J,k D O D,k I F B,k D R G,k G E K,k B T L,k E K B,k F T B,k D G E,k J I E,k E L G,k G I S,k G I T,k I L O,k D G I]),
  ([P L S T,N D M O,N J M O,N B M O,N A M O,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J J,k D R S,k D T Q,k E D A,k E F T,k E G E,k A A F,k A A I,k E G F,k D E A,k I E T,k B R L,k B T I,k B J I,k A S L,k B O I,k E G M,k B B I,k B R M,k B S T,k B T J,k F O T,k J G O,k I E L,k I E D,k B T B,k E G Q,k B R F,k B G J,k E D K,k E D Q,k I F F,k J G S,k J G L,k J B G,k D J T,k D L I,k F T O,k G K E,k A R M,k D F G,k J G T,k J E T,k E A K,k G K D,k D D J,k D J B,k J I F,k A L Q,k F J D,k F T E,k G D I,k F J K,k A B K,k A B M,k F Q S,k F T Q,k D B O,k D D L,k I F A,k I R J,k D D O,k G T F,k D A I,k D B F,k F Q O,k F T D,k A G I,k D I R,k I B K,k G K A,k D J A,k I T Q]), ([N B E I,N K O S,P L R S,N D M O,N E I L],[k A A A,k A A B,k A A J,k D J A,k B J J,k D F D,k I T Q,k B J I,k G K A,k D I R]),
  ([P D J K,N E I L,N J M O,N F I L,N D M O,P L R S,N E J M,N G O Q,P J M S,P M S T,P Q R S,N E J K,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k D S L,k J G Q,k B J J,k D R S,k D T Q,k E D A,k A A I,k D E A,k D S K,k J I I,k B J I,k E S K,k F B K,k F T E,k G D I,k A B M,k F Q O,k F Q S,k D B O,k D D R,k I A G,k D A I,k F T Q,k D O K,k D O Q,k G K F,k I T Q]), ([N K O S,N D J K,N J M O,P M S T,P Q R S,N A M O,N L O Q,N L Q R,P D G I,P O S T,N E J K,P L R S],[k A A A,k A A B,k A A J,k A A L,k D M G,k B J J,k G E S,k A A I,k B J I,k E D K,k F O O,k I F F,k J I F,k D O K,k D O Q,k I F E,k I T Q])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N E F I,N D J K,P M S T,N F I L,N I J T,N D J M,N J M O,N I K O,P L R S,P Q R S,N I O Q],[k A A G,k A A J,k A A K,k A A L,k D O Q,k D O L,k D O S,k D M B,k D K S,k I E T,k J G R,k G I R,k D Q S,k E S D,k F M O,k D F T,k E D B,k G E E,k B T L,k E K G,k F Q T,k I O Q,k D L A]), ([P J M S,N E J K,N J M O,P M S T,N A M O,N L O Q,N L Q R,P L R S,P O S T,P Q R S,N I J T,N I O Q,N D M O],[k A A B,k A A G,k A A J,k A A K,k A A L,k A R O,k D D J,k A A I,k D S I,k I E T,k A R M,k E R R,k B B I,k B G F,k D L I,k D F G,k I E D,k B G E,k E D K,k I A L,k I F F,k J I J,k D B S,k J I K,k E Q K,k J B D,k J I L,k J G T,k J I F,k J E T]),
  ([N E J K,N I J T,N B M O,N A M O,N J M O,P M S T,P Q R S,N L O Q,N L Q R,P L R S,P O S T,P J R S,N D M O,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J I M,k A R O,k D J B,k D R S,k D T Q,k E D A,k A A I,k D S I,k I E T,k B L S,k A R M,k I E G,k J B M,k B B I,k D L I,k I I Q,k D F G,k I S R,k I E D,k B F S,k E D K,k E D O,k I F F,k D O Q,k J G T,k J E T,k D S J,k J I F,k F T E,k G D I,k F Q S,k F T Q,k D D O,k G T F,k D A I,k F Q O,k F T D,k D J A,k I B K]), ([P I J T,N J M O,P Q R S,P M S T,N F I L,N L O T],[k A A A,k A A B,k A A G,k A A J,k A A L,k J G L,k D T Q,k E D A,k A A I,k D Q B,k I E T,k A Q A,k D I J,k I O L,k I O O,k I R L,k B M D,k E M F,k I F B,k F L R,k A O K,k J A F,k D A L,k D Q S,k F A L]),
  ([P K M S,P D E I,N J M O,P F I O,P O R S,P M S T,P A E F,N A M O,N L O Q,N L Q R,N I J T,P O S T,P Q R S,N I O Q,N D M O,P F I K],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k B Q F,k J B A,k A S T,k A A I,k E G F,k D E A,k D Q B,k E A R,k I E T,k D R T,k E D B,k B L A,k E S D,k F I T,k F L G,k J D I,k J D S,k A D D,k F B K,k D Q S,k B K T,k F R F,k E R E,k J I O,k G E E,k E R R,k I M F,k E F K,k D B I,k B I S,k I A J]), ([N E F I,N B M O,N A M O,N J M O,N L O R,P Q R S,P O R S,P M S T,N L O Q,N L Q R,N I J T,P O S T,N I O Q,N D M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D O S,k B J J,k E D A,k D E M,k A A I,k E G F,k D Q B,k I E T,k B J I,k B B I,k D Q S,k D O K,k I E D,k I F E,k E D K,k B A L,k I F F,k G J T,k D D B,k D I J,k D O Q,k A O T,k D F D,k J I R,k J E T,k J G R,k E A K,k E D F,k E F K,k B I T,k I F B,k A O K,k D E T,k G E E,k F T E,k G D I,k F Q M,k F T R,k D A L]),
  ([P D J K,P F L Q,N A M O,P B E J,N F G L,P Q R S,P E F I,P J K O,N B M O],[k A A A,k A A B,k A A G,k A A J,k A L Q,k F T E,k G D I,k D T Q,k E D A,k A A I,k A E I,k F Q R,k F T S,k F J K,k A B L,k D B T,k D A S,k F B M,k A B B,k D B G,k F T D,k I B J]), ([N D E F,P F L Q,P Q R S,P D E J,P M S T,P D E K,N A M O,P B D J,P F L O,N J M O,P F L R,N K O R],[k A A J,k A E G,k B T K,k D E Q,k A A I,k F T B,k I A I,k I D O,k F B A,k A I R,k J B M,k A I L,k I B J]),
  ([N D J O,N J O Q,N F G L,P F G Q,P D F I,P E L Q],[k A A A,k A A B,k A A J,k G L M,k G L L,k D T Q,k D F O,k B T R,k E K B]), ([N J M S,P I K O,N B M O,P E L R,P A E F,P E F I,N A M O,P B D J,N F G L,P F G Q,P D F I,P E L Q,P K R S,P Q R S],[k A A A,k A A B,k A A J,k D T Q,k A A I,k E Q R,k J B M,k I S M,k J J B,k F T B,k B T R,k F Q B,k G O K,k G D F]),
  ([N L R S,N J M O,P M S T,N B M O,P E F I,N A M O,P Q R S,N G O Q,P D E J,P D E K,N I J T,P O S T,P O R T,N K O Q,N E J K,N L O R,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D S J,k B J J,k D J B,k D T Q,k E D A,k A O G,k A A I,k E A R,k D T D,k E B S,k E F K,k B J I,k G T I,k F L K,k A S I,k A S J,k B E G,k B E J,k B I T,k B F B,k I F B,k J I T,k D B S,k D I D,k J I A,k I E I,k E D F,k I A Q,k J B B,k J B D,k D K K,k J J A,k F B M,k D B T,k D M S,k D O G,k I F A,k B I J,k I R K,k E F B,k D O I,k J J D,k E Q K,k G I O,k G I Q,k B T R,k D F O,k E K B]), ([P M O Q,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J J,k E D A,k E F T,k A A F,k A A I,k E G F,k B T I,k E G M,k B B I,k B S T,k B T J,k E S L,k F B L,k F J O,k F O R,k F O T,k J G K,k B B R,k I E D,k B S S,k B T B,k I E T,k J I G,k E G Q,k E D K,k B R E,k B R K,k E A Q,k I F F,k B R B,k B R J,k J I Q,k J B G,k B G F,k D J T,k J I S,k B G E,k F T O,k G K E,k A R M,k D F G,k J G T,k J E T,k E A K,k G K D,k J J E,k B L I,k J I O]),
  ([P M O S,P E F I,N M O Q,P O S T],[k A A G,k A A J,k A A L,k J G L,k E A R,k J B F,k F J I,k F L J,k E A G,k E D S,k G F I,k G T K,k D E L]), ([N D J M,P D F G,P G K M,P I K M,P E I K],[k A A A,k A A B,k A A G,k A A J,k G G A,k G F Q,k B J J,k F G A,k F T K,k B J I,k D J E,k B F D,k B F B]),
  ([N E F G,N F G L,N D J M,N K Q R,N I O Q,P G K M,N A M O,P E F I],[k A A A,k A A B,k A A G,k A A J,k A O L,k D B T,k B J J,k A S R,k A O K,k F T F,k B J I,k D E T,k B F B,k G F M,k D M S,k D R D,k I F T]), ([P E F G,N D J M,N A M O,P F L Q,N I O Q,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D M J,k F T I,k B J J,k E D A,k A A F,k D M K,k E B I,k E E I,k E G F,k E I D,k A E A,k B J I,k F A E,k F B M,k D E D,k A L M,k A E B,k A E D,k D E Q,k B B O,k D I D,k I B E,k I B L,k B B E,k A E J,k A D I,k D G E,k G F R,k A D G,k F R Q,k G T F,k D D I,k D B M,k J J I])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N D J M,P E F I,N A M O,P G L Q,N I O Q,N K Q R,P F L Q,N M O Q],[k A A A,k A A B,k A A J,k A A K,k J J K,k B J J,k E E I,k E I D,k D E L,k B J I,k J J J,k F B T,k I G A,k I G S,k D D S,k A D Q,k A D L]), ([P F G L,P A F I,N A M O,N M O R,P G L R,P G L Q,N I O Q],[k I J K,k I G A,k A D Q,k A D L]),
  ([P E F I,N A M O,N M O Q,P O S T,P M S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J G L,k D E K,k J J G,k B J J,k D T Q,k E D A,k E G B,k A A F,k E G F,k E I D,k E A R,k B T J,k J B G,k J G K,k B J I,k J E L,k I E I,k A E A,k J E M,k J G A,k B S D,k E B S,k E F K,k D J R,k E D G,k B E J,k B J D,k F T O,k J J L,k A M D,k F S Q,k A I K,k D B S,k F Q R,k F F O,k I B Q,k D D S,k D J J,k J J M,k F Q Q,k D B T,k D A S,k F B M,k F T S,k B T K,k E L A]), ([P D J M,N F J O,P F I K,N G I K,P Q R S,P J M O,P O S T],[k A A J,k A A K,k A M D,k F J I,k A A I,k J E M,k F J K,k E D G,k I G O]),
  ([P A B D,N F O Q,P G K Q,N A M O,P B D F,P D G I],[k A A A,k A A B,k F T A,k B J J,k E D A,k E G A,k G K O,k G K Q,k B J I,k E K M,k B I A,k D G L,k B F M,k B F B]), ([N A B D,N I M R,N B J O,P O S T,N M O Q,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D M J,k B J J,k D T Q,k E D A,k E G B,k A A F,k A A Q,k B T L,k B T R,k E E I,k E I D,k A G D,k B J I,k A S L,k E G M,k G F M,k I E I,k I E L,k D A K,k D Q M,k B G J,k F A L,k G B A,k D D F,k E D S,k F Q D,k J B F,k G B T,k J E L,k G O Q,k D T D]),
  ([N E G K,N F O Q,N A M O,P A B D,P D G I,N D F I,P E G I,N K Q R],[k A A A,k A A B,k A Q K,k D R D,k B J J,k A R G,k J J R,k B J I,k G T I,k F T L,k B F B,k D I O]), ([P G K Q,P E G K,N A M O,P A E F,N F O Q,N M O Q],[k I A T,k I B M,k A D F,k A D I]),
  ([N B D F,P E G L,N E F K,P F M O,P O S T,P K R S,N D J S,P B G K,P G K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k G A F,k B J J,k E G B,k A A F,k F I B,k E G M,k J E L,k B B R,k E F K,k B B E,k I B S,k D G E,k G S B]), ([N K Q R,N D J M,N A M O,N M O Q,P O S T,P M R S,P D E F,P Q R T,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D E K,k D M J,k B J J,k E G B,k A S M,k A A F,k D M K,k D S M,k E B I,k E E I,k E I D,k B T J,k A E A,k B J I,k E B L,k A L M,k A T T,k B B G,k G F J,k G G D,k I E I,k A E B,k B B O,k G F K,k D I D,k D K R,k D Q A,k D Q G,k D L E,k D Q M,k E D G,k B B E,k A T I,k I G T,k A Q F,k D D D,k A D Q,k D F G,k F S S,k F R O,k I G O,k F B J,k J E E,k E R E,k I M G,k I M R,k I O F,k J J S,k E L Q,k J J T,k G F M,k J K A,k D B I,k B I K,k D K A,k E F B,k J K B,k E K G,k F S I,k I O R,k G K L,k J E L,k I D T,k E F K]),
  ([P B D F,P M O S,N M O Q,P O S T,N A J M,P A B D],[k A A B,k A A K,k A A L,k F R J,k E B I,k D L D,k B B G,k I O R,k D K R,k E K G]), ([N D J M,P D E F,P O S T,P M R S,N M O Q,P Q R T,N A M O,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D M J,k J K D,k B J J,k E F S,k E G A,k A S M,k A A F,k D M K,k E B I,k E E I,k E I D,k B T J,k A E A,k J F E,k J F S,k B J I,k I E M,k E I L,k A L M,k A T T,k G F J,k G G D,k I E I,k J E M,k A E B,k B S F,k I E J,k D I D,k D J R,k D Q M,k F O B,k J E D,k F M K,k E D S,k J E S,k F R M,k G F L,k E D O,k D B D,k B T L,k D E T,k E L Q,k J K E,k D F T,k J K B,k I I A]),
  ([N A M O,N M O Q,P O S T,P Q R T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J J O,k B J J,k E B I,k E I D,k E A R,k B S M,k B T J,k D E M,k B J I,k B B G,k I E I,k A E A,k B S O,k D O K,k D D T,k J K F,k J J Q,k A D M,k A D O]), ([N E F K,P E G L,P M R S,P A B D,P O S T,P G L R,P F J O,P D J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k B J J,k A A F,k D Q E,k E G M,k B B G,k B B R,k D Q A,k B B E,k A Q G,k D I L,k A O K,k G B O,k I I S,k E M A,k G T A]),
  ([P D O Q,N E F I,P M R S,P I L R,P I K M,P F J O,P I K O,P F I K,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B J J,k E D A,k A O I,k A A F,k A A I,k E G F,k I F K,k I E I,k B J I,k E G M,k E Q O,k F A D,k B B I,k D J R,k B B R,k G B Q,k D J L,k D Q A,k F T O,k B B E,k F S B,k A Q E,k G B O,k D B A,k D B B,k A Q D,k D A I,k I J A,k F S A,k F F G,k G A L]), ([P F I K,P D J M,P A B D,P O S T,P M R S,P I K M,P I K O,P Q R S,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k E L D,k F J I,k B J J,k E D A,k E G B,k A A F,k A A I,k E G F,k I E I,k J E M,k B J I,k J E L,k E B M,k B B I,k J J Q,k E D G,k D Q M,k E F K,k E I O,k B B O,k D J L,k D Q A,k B A J,k F T R,k B B E,k G B G,k B A I,k F F O,k I B Q,k D E M,k J K J,k G M F,k D I L,k J K I,k E M D,k D A L])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D E F,P A B E,P E J O,P B F I,P Q R S,P D E J,P M R S,P G L R,N I M R,N K Q R,N B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G L,k E D A,k A A I,k D I K,k B K O,k F B M,k F D G,k D I G,k B B E,k I I I,k I I S,k I J J,k D I L,k F F G,k G M F,k G A K,k E Q O,k F S A]), ([P E F G,P F J O,P J K Q,P Q R S,P J M O,P D E J,N B F G,N E O Q,P G L Q,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A F L,k I B O,k B J J,k A A I,k E G F,k A F M,k A S R,k D A S,k B J I,k B B I,k A B D,k B F B,k D J L,k D J E,k F S B,k G T L,k E Q O,k E M K,k G M O,k D J B]),
  ([P F J O,P B F I,P M R T,P Q R S,P D E J,P G L R,N K Q R,N B E F,P E F I,P J M O,N B F G,N E O Q,P G L Q,P G K M,P E F O],[k A A A,k A A B,k A A J,k A A L,k A A M,k A Q D,k E G L,k D T Q,k D I K,k B S O,k J K M,k D A I,k D E L,k F B O,k F D J,k J K L,k I T F]), ([P D J M,P F M O,P M R T,P J M O,P G K M,P A B D,P O S T,P I K M,P I K O,N L Q R,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A M D,k E L D,k F J I,k B J J,k D T Q,k E D A,k E G B,k A A I,k A J L,k I E I,k B S O,k D I D,k J E M,k B J I,k F T S,k J E L,k F J K,k A K D,k J K K,k E G L,k B F D,k D J R,k E B S,k E F K,k F I E,k D J J,k D O K,k B F B,k F T O,k B J D,k F T Q,k D J E,k A I K,k D I M,k F F O,k J K O,k I G L,k I G M,k B I M,k D A S,k D I G,k E F B,k F Q Q,k F B M,k A D B,k E Q F,k D E Q,k E Q O,k I D L,k G M O]),
  ([P A B E,P G K Q,P B D J,N I J O,P M R T,P A B D,P D G K,P E F L,P F L R,P Q R S,P I M O,P B E I,P E I O],[k A A J,k A A M,k E M J,k F S M,k A A I,k B S O,k I D I,k E S I,k I T F,k G L R,k E L K]), ([P I M R,P D I O,P Q R S,P A B D,P E F L,P F L Q,P B E K,P E K M,P D E J,P O S T,N D J S,P M R S,N I J O],[k A A J,k G S O,k I T F,k A A I,k G A G,k F F J,k F S K,k I B J,k E S I]),
  ([P E F K,N I J O,P O S T,P A B D,P Q R S,P M S T,N M O Q,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J J,k D T Q,k E D A,k E G A,k E G B,k A A F,k A A I,k B D L,k D M K,k D S M,k E B I,k E E I,k E G F,k E I D,k E A R,k B S M,k B J I,k A S L,k E G M,k F K T,k F L A,k A Q I,k I E I,k B S O,k I E L,k J F A,k F L B,k D J R,k D L E,k E D F,k B G J,k J E L,k J E M,k F T O,k E K M,k J K Q,k E B S,k D G L,k A L M,k G F J,k G F R,k G F S,k B E J,k D B S,k D I D,k A E E,k D E L,k D E Q,k A R M,k A A S,k F K A,k G T F,k I D S,k D F G,k J A F,k D F O,k A I O,k G L K,k G L E,k I B E,k G F T,k G G A,k J J I,k A I I,k E D S,k D T I,k A I B,k D I R,k I D M,k J K R,k B M B,k D A Q,k B M D,k E L Q,k G S R,k J K S,k I D I,k G D E,k G M M,k E O G,k E D T,k J D A]), ([P G K Q,P I K Q,P E G I,P M R S,P F M O,P O S T,N D O Q,N A B E,P B E K,P E K M,P A B D,P B E F,P D G K,P A E F,P B D J,P Q R T,N F J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E K O,k B D B,k B J J,k E D A,k E G A,k E G B,k A A I,k B D L,k B T J,k E L D,k B J I,k E Q Q,k G O A,k F O I,k B B J,k D B F,k D M S,k E I D,k D Q A,k I E D,k I G L,k D G J,k E L J,k E S I,k J E E,k G J K,k E L Q,k E R E,k F I F,k I O F,k J A F,k G K Q,k I F T,k F S J,k F S R,k G A E,k D O K,k F I B,k G S F,k G G D,k J E L,k F T L,k E F K,k D A L,k I D B]),
  ([P J O Q,N K Q R,P E G L,P D E K,N M O Q,P O S T,P A B D,P F M O,P K R S,N E F K,P B G K,P B D J,P A M O,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A G O,k E L J,k E G B,k A A F,k A A I,k E E I,k B T J,k G J K,k E F D,k E S J,k J E E,k G A J,k G T J,k A D T,k E L Q,k F A J,k J K B,k I O F,k F S J,k J K E,k G K L,k J E L,k I D T,k E F K]), ([N K Q R,N D O Q,P O S T,N L Q R,N F J O,P A B D,P F M O,N E F K,P A M O,P Q R T,N D J M,P M R S,N M O Q,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B D B,k D Q G,k A A O,k D A J,k B J J,k D T Q,k E D A,k E G A,k E G B,k A A F,k D E O,k D M K,k D S M,k E E I,k E I D,k B J I,k A S L,k B D K,k B E A,k B L G,k A L M,k I E I,k G M G,k B B S,k I F Q,k D I D,k D L E,k D Q M,k E D G,k A Q B,k B B E,k B G J,k E K M,k A R M,k D D D,k D G L,k D A Q,k D B L,k J L A,k B I M,k D K A,k D R D,k B I L,k E F B,k G F M,k D B I,k A O K,k J L B,k I G M,k I G O,k B J A,k D O K,k E F K,k J J G,k J E L]),
  ([P D O Q,P B D J,P A B D,P M S T,N D J M,P O Q T,P Q R S],[k A A J,k G T D,k A A I,k B M D,k G S R,k E L Q]), ([P D J S,N D J M,P M S T,P A B D,P B D J],[k A M I,k E L Q,k G T B,k B M D]),
  ([N J O Q,N D J Q,P G L R,P F G L,P M R T,N B D F,P E G I,N D J M,N F M R,P D E F,P Q R T,P B E F,P A B D,P B D J,P G L Q,P F K Q],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A B A,k A E O,k A E R,k I G M,k E D A,k A A I,k E G F,k I G I,k I I S,k B S O,k B T J,k A F T,k A J Q,k B B I,k E O D,k A F S,k A J O,k D Q A,k A B G,k E L K,k E M D,k E O L,k J D A,k I J L,k G D R,k I D B,k D A L,k F A K,k F T L,k G B A,k I T F,k E D T,k I I I,k G M B]), ([P D E F,N F M R,P G L R,P O S T,N L Q R,N D O Q,P A B D,P F M O,N K Q R,P A M O,P Q R T,N M O Q,P M R T,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J D,k B E K,k E G L,k B J J,k D T Q,k E D A,k A A F,k A A I,k D M K,k E B I,k E E I,k E I D,k B D E,k D G B,k E A R,k B S O,k B T J,k B K O,k B J I,k A S L,k F B M,k E G M,k J E I,k B B G,k I E I,k E B G,k G M S,k I E L,k D Q A,k D Q M,k E D F,k B B E,k B G J,k G M E,k J K Q,k D M S,k A L M,k G F J,k G G A,k D B S,k D I D,k D I L,k D Q G,k D F O,k A A S,k E L O,k I J F,k A M O,k E O I,k J L G,k A G F,k B D G,k G D B,k J L D,k I D B,k E M G,k D E T,k D I O,k G F M]),
  ([N D E F,P F M O,P A B D,P Q R S,P M S T,N M O Q,P O S T],[k A A A,k A A B,k A A G,k A A J,k E D A,k D E L,k D E O,k F J R,k J K T]), ([N B D F,P D E F,P O S T,N L Q R,N D O Q,P A B D,P F M O,P A M O,P Q R T,N M O Q,P M R T,N D J S],[k A A A,k A A B,k A A K,k A A L,k A A M,k B J J,k E G B,k D M K,k D G B,k B S O,k B T J,k E G S,k G M S,k B B E,k D G E,k A J T,k F I B,k G S F,k J E L,k J E M,k E F K,k J L I])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P F M O,P A B D,P O S T,P Q R T,N M O Q,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J K G,k B J J,k D T Q,k E D A,k E G A,k E G B,k A A F,k A A I,k B D L,k D M K,k E B I,k E E I,k E I D,k E J B,k E A R,k B S M,k B T J,k B J I,k A S L,k E B L,k E G M,k F O F,k B B G,k I E I,k B S O,k J L J,k B B O,k I E L,k D K R,k D Q A,k D Q M,k E D F,k F B M,k B B E,k B G J,k D M S,k F M K,k J E S,k J K Q,k A L M,k G F J,k D I D,k D I L,k J L E,k J L F,k G R M,k J L K,k I O F,k E K B,k E K D,k E K G,k E K J,k D K K,k I O R,k J E L,k J E M,k E F K,k E D G,k J L D,k B J D,k I G O,k E M G,k E S I,k D I O,k F S L,k G F E,k I B A,k D E T]), ([P B D F,N F M O,N M O Q,P Q R S,P O S T,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k D L D,k B J J,k D T Q,k E I D,k E A R,k F R J,k B J I,k E K B,k I E I,k E S G,k D K K,k J E M,k I G T,k E D G]),
  ([N E F G,P E F I,P A B D,P J M O,P G K M,P D F G,N F G L],[k A A A,k A A B,k A A G,k D I G,k B J J,k D T Q,k A S R,k B J I,k F T Q,k B F B,k E L D,k D M S,k G G A]), ([N B F G,P J K Q,P D E J,P Q R S,P J M O,P B F I,P G K M,P E F G,N F G L],[k A A A,k A A B,k A A G,k A A J,k A F L,k D A S,k B J J,k D T Q,k A S R,k A A I,k A F M,k B J I,k F Q Q,k A B D,k A E D,k B F B,k D F O,k D J E,k G G A,k G T L,k F S E,k E M K,k E Q O,k D J B,k G M O]),
  ([N K Q R,P A B D,P Q R T,P O S T,N M O Q,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J L L,k E G L,k B J J,k E D A,k E G A,k E G B,k A A I,k D S M,k E B I,k E E I,k E G F,k E I D,k E J B,k E A R,k B S M,k B T J,k I I B,k B J I,k I F R,k I I D,k I E I,k B S O,k J L M,k I E D,k D J R,k D L E,k E D G,k B F B,k F T O,k E K M,k I G T,k D G L,k D J J,k D O K,k J G L,k J J G,k J B G,k B S A,k I L Q,k J E L,k E B S,k E F K,k B E I,k I J K,k D F O,k J L O,k F B M,k J L Q,k D E Q,k E M M,k F T K,k F T S,k I B E,k D B B,k A B A,k E L A,k E L D,k A I E,k G A D,k G E L,k G F Q,k G F T,k G G A,k J L E,k J L F,k A I D,k A I I,k A R I,k D I R,k E D S,k D T I,k I B G,k B A S,k J K R,k B A T,k D A Q,k J K S,k I D I,k G D E,k G M M,k E O G,k E A I,k J D A]), ([P A B D,N M O Q,P O S T,P Q R T,P M S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k J L L,k J L R,k B J J,k E G A,k A A F,k E B I,k E I D,k E A R,k B T J,k B J I,k I I D,k E I L,k J E M,k J L M,k I E J,k E S G,k F J I,k J J G,k D G E,k D O K,k F G S,k F R Q,k G G D,k J E S,k D B O,k E D O,k I I A]),
  ([N B D F,P J M O,P Q R S,N A B D,N G I K,P O S T,P M R S,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D A A,k D A B,k B E M,k B J J,k D T Q,k E D A,k E G B,k B T K,k B T R,k A A I,k B G K,k B J I,k F F R,k F B M,k B G J,k D E F,k D M S,k F Q J,k G G A,k A M D,k E T O,k E T R,k G B M,k G D A,k E T T,k J E L,k J E M,k I I R,k F A D,k D T D,k E F K,k E D G,k E F B,k I I S,k G M R,k I T B,k D B T,k D O K,k G O K,k F Q B,k F Q K,k G D O,k A B G,k E O L]), ([P D J M,P J M O,P Q R S,N A B D,N D F G,N G I K,P O S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D A A,k F J I,k B E M,k E D A,k E G B,k B T L,k B T R,k A A I,k E G F,k A J L,k B S M,k J E M,k B G K,k F L L,k J E L,k B B I,k A J M,k B S O,k E D G,k B G J,k D T D,k E F K,k E I O,k D D T,k A E Q,k D K J,k G O B,k E T R,k E T S,k I I R,k I I S,k I J A,k I L B,k E F B,k A J D,k D B M,k D R R,k I S M,k A J G,k A B M,k G O J,k D A E,k F R T,k G D O,k E O L]),
  ([P D F I,P G K R,P M R S,P F G K,N I J O,P A B J,P O S T,P B D F,P I M O,P F I O],[k E S O,k G B R,k I I G,k E O G,k I T F]), ([N F G L,N A B D,P O S T,P Q R S,N M O Q,N D J M,N F J S,P M R S,P A F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D M J,k B J J,k E D A,k E G B,k A S R,k A A Q,k B T K,k B T L,k B T Q,k B T R,k A A I,k D S M,k E B I,k E E I,k E I D,k B J I,k I L R,k F B M,k B B G,k G F M,k I E I,k B F B,k J A F,k D Q A,k D A K,k D Q M,k J L T,k D D F,k D M S,k F A K,k F A L,k G F L,k E S M,k F Q D,k F Q L,k E D S,k A J D,k D B M,k J B F,k A J B,k A B Q,k J E L,k J E M,k D A D,k E Q O,k D T D,k D R D,k G M E,k G O R,k I F T,k I G G,k E O B,k G A R,k G O G,k I J E,k I M D,k J M B,k E O I,k D S Q,k G F A,k I M R,k G O O,k J J S,k G D L,k E O G,k E D T,k J D A]),
  ([N I M R,N B J Q,P Q R S,P O S T,N A B D,N M O Q,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J J S,k B J J,k D T Q,k E D A,k E G B,k A A F,k A A Q,k B T K,k B T L,k B T R,k E E I,k E I D,k B J I,k A S L,k E G M,k F B M,k G F M,k I E I,k I E L,k D A K,k D Q M,k B G J,k F A L,k G F L,k D D F,k D M S,k E D S,k F Q D,k F Q L,k J B F,k E O G,k J E L,k J E M,k D T D,k D R D,k G O Q,k I G G,k G D L,k J D A,k E D T]), ([P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J J F,k B J J,k D T Q,k E D A,k E G A,k E G B,k A A F,k A A I,k E G F,k B S M,k B T I,k B O L,k D S M,k E A R,k E B I,k E E I,k E I D,k E J B,k B J I,k A S L,k D M L,k E B L,k E F D,k E G M,k B B I,k B S O,k B T J,k J G K,k B O K,k I E I,k B T B,k B B O,k I E L,k D Q A,k D Q M,k E D F,k J L S,k B B E,k B G J,k B T K,k B T L,k B T Q,k B T R,k J L T,k F B M,k F D S,k F E A,k F E B,k F F L,k E S M,k D M S,k I T S,k J A F,k J E S,k J M A,k A L T,k G F J,k G F L,k G F M,k G F O,k A L K,k D D D,k E D S,k D D F,k D A F,k J B F,k F Q D,k F Q L,k J E L,k J E M,k D R L,k D T D,k D R D,k A S J,k G O R,k G Q E,k I F T,k G L F,k B M B,k E O B,k A F J,k B M D,k G A S,k F A D,k E R E,k D B R,k G M E,k I O F,k A B S,k G K M,k A B R,k J M D,k I J F,k E O I,k J M E,k I M R,k I T F,k G F A,k E O G,k G B R]),
  ([N D J M,N A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M F,k B J J,k D T Q,k E D A,k E F T,k E G B,k A A F,k B T K,k B T L,k B T Q,k B T R,k A A I,k E G F,k B T I,k B S K,k B J I,k A S L,k E G M,k F B M,k B B I,k B S T,k B T J,k F O T,k J G J,k B S J,k B S L,k A M A,k B B R,k I E L,k D K R,k D Q A,k B R T,k B S S,k B T B,k B Q O,k B O L,k D M J,k D S M,k E B I,k E E I,k E I D,k A L K,k B B E,k B G J,k B O S,k J F E,k J F D,k B Q R,k J E O,k G F M,k I E I,k D A F,k D M S,k B Q E,k E J O,k D T D,k D D F,k D R D,k D Q M,k D R E,k J L T,k G O R,k G Q E,k E R F,k E R G,k F Q L,k A F J,k J A F,k E O B,k F A D,k I F T,k G A Q,k G M E,k D B Q,k I L L,k B M T,k E O J,k B M S,k J M E,k E O T,k I T F,k I M R,k E O G,k G F A,k G B R]), ([N A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M F,k J M G,k B J J,k E D A,k E F T,k E G B,k A A F,k A A I,k E G F,k B T I,k B S K,k B J I,k B B I,k B S T,k B T J,k F O T,k J G J,k B S J,k B S L,k E B A,k D D T,k B T B,k B Q O,k B O L,k E A R,k E E I,k E I D,k B Q R,k J E O,k I E I,k E J O,k E F K,k D E F,k J L T,k F Q J,k E S M,k E T R,k G D Q,k I I S,k E O L,k D B M,k F R T,k A B M]),
  ([N F G L,P B F I,P Q R S,P J M O,P J K Q,P G K M,P D E J,N B F G,N B E F],[k J L Q,k D I G]), ([P D J M,P M R S,P Q R S,P G L R,N K Q R,P O S T,P G L Q,P J M O,P G K M,P A B D,P I K M,P I K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A M D,k E L D,k J K K,k E G L,k B J J,k D T Q,k E D A,k A A I,k A J L,k A M B,k A T O,k B J I,k F T S,k F J K,k A K B,k D D T,k D J J,k D O K,k F I E,k F T M,k F T Q,k A I K,k D I M,k J M J,k F F O,k I G M,k I B O,k A Q D,k E R T,k D A I,k D E L,k F B O,k J K L,k I T F])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N J O S,P D E F,P O S T,N L Q R,P A B D,N K Q R,P Q R T,N M O Q,P G L R,P M R S,P D K M,P F M Q,P B E F,P A E F,N D J R,P F G L,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B J D,k I J J,k B M K,k B J J,k A A F,k A A I,k E B I,k E I D,k I I S,k A M M,k I J D,k B J I,k E B L,k B M F,k B B G,k I E I,k A M G,k A O E,k B B O,k D K R,k D Q A,k D Q M,k A L M,k G M I,k B B E,k E K D,k G B O,k G M E,k D I D,k D G E,k E M A,k I J F,k A J T,k A M O,k G S T,k D Q L,k J L G]), ([P F G L,P G K M,N D J M,P E G I,P O S T,P A B D,N L Q R,N K Q R,P Q R T,P M R S,N M O Q,P G L R,P D K M,P J R S,P F K M,N E J K,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D M J,k B J D,k A L M,k I J L,k A R O,k B J J,k E D A,k G T F,k G T I,k A A I,k D S M,k E I D,k B B G,k B T J,k I G S,k D I D,k A R M,k B J I,k D E L,k I E I,k B B F,k D Q A,k E L O,k D F G,k B F B,k G F J,k D E F,k B B E,k D D D,k D I L,k J M L,k B M Q,k E R B,k B M O,k I G M,k E L Q,k E R E,k E S A,k E S I,k G S R,k I O F,k J A F,k A E B,k I G A,k F R O,k F S R,k D O K,k J K D,k J L D,k E M G,k F S L,k D I O,k I B A,k G F M,k D B I]),
  ([P D E F,N F J O,P A B D,N L Q R,N K Q R,P O S T,N D O Q,P Q R T,N D J M,P M R S,N M O Q,P E G I,P D G I,P G K M,N F G L,P J S T,P F L M,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k G F K,k B J J,k E D A,k A S Q,k A S R,k D M K,k D S M,k E I D,k A O K,k B J I,k E K M,k F B M,k A O T,k A L M,k G G F,k D E T,k B F B,k D B T,k D I G,k A R I,k D I D,k E D G,k G F M,k D G L,k D M S,k D I O,k D R D,k E M G,k I G R,k D A Q,k J L A]), ([P J O S,P F K M,P F L R,P A B D,N M O Q,P G K M,N L Q R,N K Q R,P O S T,P Q R T,N D J M,P E G I,P D G I,N F G L,P F L M,N M O R,P D E M,P B D J,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B E J,k B M Q,k A I I,k E L K,k F F J,k B J J,k E D A,k A S R,k A A I,k B O O,k E I D,k B B G,k B B O,k B B Q,k B T J,k B M O,k B J I,k E J I,k D D T,k B B E,k A R T,k E L Q,k F I F,k B F B,k E R T,k A R M,k G R S,k G S R,k J A F,k D F G,k A S K,k J M O,k D F L,k A E E,k D E L,k D E Q,k D F O,k G T K,k G T L,k I B E,k I B J,k J J I,k E D S,k D J E,k A I D,k E S I,k A I B,k E M M,k F S K,k G J O,k D B B,k I D I,k G A I,k G S O]),
  ([N D E F,N D O Q,P F L R,N M Q T,N J O S,P M R S,N E J M,P G K M],[k A A A,k A A B,k A A G,k A A J,k B J J,k D T Q,k E D A,k A A F,k D E L,k D E Q,k A S L,k E G M,k F J R,k G T K,k G T L,k F K G,k I T F,k E E A,k B G J,k I D I,k D J E,k G M M,k F T K]), ([P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M F,k J M I,k B J J,k D T Q,k E D A,k E F T,k E G B,k A A F,k A A I,k E G F,k B T I,k B S K,k E B D,k B J I,k A S L,k E G M,k B B I,k B S T,k B T J,k F O T,k J G J,k B S J,k B S L,k I E L,k D K R,k B R T,k B T B,k B S R,k B Q O,k B O L,k D M K,k E A R,k E B I,k E B L,k E E I,k E I D,k B R O,k B G J,k J F B,k J F E,k J G B,k B Q R,k J E O,k I E I,k E J O,k E B S,k E F K,k D J R,k D L E,k D Q M,k E D F,k B L T,k B J D,k F T O,k J M K,k A L M,k G F R,k G F S,k D I D,k J M M,k A R M,k E L O,k D F G,k A I O,k A I I,k J M Q,k B M I,k B M K,k A M M,k A O E,k J M R,k F B M,k G E J,k D M S,k A O K,k G G A,k D E T,k D F O,k G F M,k E K D,k D R D,k I G L]),
  ([N D J M,N K Q R,P F G K,P A B D,N J O Q,N F G L,P G K M,P D E G],[k A A A,k A A B,k A A K,k A A L,k G G A,k G F M,k E G F,k D F O,k D R D,k B B I,k I G L,k D K R,k E K D]), ([N F J O,N K Q R,P D E G,P B E F,P A B D,N J O S,P Q R S,N J O Q,P F G K],[k A A A,k A A B,k A A G,k A A K,k J M S,k I G L,k D T Q,k E D A,k I G K,k E G F,k E F A,k I F M,k E E G,k I T A,k I T G,k I L J,k E D G,k D Q T,k D O T,k G E E,k F T Q,k E L A]),
  ([N K Q R,P Q R S,N J O S,N D O Q,N E G L,N F G L,P A B D,P B E F,N J O Q,P F G K,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B J J,k E D A,k D E T,k A A I,k E G F,k B J I,k J M T,k J O A,k B B I,k A J L,k B D A,k B D D,k D Q A,k E K J,k F I A,k E L D,k E M D,k D F O,k E I D,k D A L,k F G A,k F T R,k D Q M]), ([P Q R S,P D E K,P D E J,P O S T,N L O R,P A E J,N J O S,P G L R,N D O Q,N E G L,N F G L,P A B D,P B E F,N J O Q,P F G K,P G K M,P J L Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k A T G,k J O B,k J B S,k E D A,k D E T,k A A I,k E G F,k B T F,k D M R,k A T A,k A T F,k J B Q,k J E M,k I E G,k B B I,k B L Q,k I G B,k B L R,k E B D,k I L E,k I Q S,k I Q T,k I S T,k E E G,k E A R,k J E T,k D Q T,k I L D,k E S K,k F B K,k E A K,k F E B,k D O T,k F T G,k J J E]),
  ([N F G L,P A B D,P O S T,N L O R,N J O S,N D O Q,P D E J,N J O Q,P G K M,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A O L,k D B T,k D I G,k D O B,k D O D,k B J J,k D T Q,k E G A,k A S Q,k A S R,k E G F,k E J R,k A O K,k B J I,k A S L,k A O T,k B B I,k B M M,k D E T,k B F B,k I E K,k A R I,k D D T,k D M S,k D R A,k D F G,k A D D,k A T G,k G M J,k A T A,k B G M,k J O D,k E J S,k I Q F,k J E G,k B L L]), ([N Q R S,P F G L,P A B D,N E F G,P I L O,N J O S,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B M M,k D T Q,k E D A,k E G A,k E G F,k E F R,k E J S,k I E G,k J E G,k B L L,k J B T,k I I T,k I R R,k I R S,k I F B,k I F F,k A O O,k D I I,k D R I,k D O O,k A O M,k F T Q,k D F A,k E L A,k G E K]),
  ([P L Q R,P Q R S,N G J M,N J O S,P G K M],[k A A A,k A A B,k A A K,k B R G,k E G A,k J E K,k J E S,k B L Q,k I Q R]), ([N F J O,P I L Q,N J O S,N J O Q,P F G L],[k A A A,k A A B,k A A G,k J M S,k I G M,k E D A,k E F J,k I F M,k I T D]),
  ([P A B D,P O S T,P G K M,P M R S,N J O S,N D O Q,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k B J J,k D T Q,k E D A,k E F T,k E G A,k E G B,k A A F,k A A I,k E G F,k B T F,k D M R,k B J I,k A S L,k F B M,k E G M,k B B I,k J B O,k B T G,k B M I,k B B R,k I E L,k D K R,k D Q A,k I E D,k J E J,k B G J,k A G L,k G M E,k B Q O,k E A O,k E D K,k D M S,k E B F,k E J M,k J B R,k A T G,k J O E,k A T A,k A T F,k J O F,k B M R,k J O G,k E D O,k J O I,k A Q E,k B B K,k B D A,k B D D,k F D K,k G J G,k F D R,k F O E,k F O G,k J D O,k I O J,k E I D,k J E K,k J E L,k J E M,k I E I,k E F J,k E F K,k E A L,k D Q M,k E D F,k I G I,k G M O,k J M K,k J D A,k E F L,k J M M]), ([P F J O,P Q R S,N J O S,P M Q S,N A B D,P O S T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k B J J,k D T Q,k E D A,k A A F,k A A Q,k B T L,k A A I,k E G F,k B D A,k B D D,k B J I,k A S L,k F B M,k E G M,k B B I,k F O G,k D A I,k I E L,k D Q A,k E I D,k B G J,k F A G,k I E I,k D M S,k J D O,k D E F,k D Q M,k J E M,k F Q J,k F D S,k E D G,k I T E,k I T A,k E F A,k I G G,k E T Q,k J D A,k G F L,k E D T])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N K Q R,P E G I,P D E G,P B D J,P K Q S,N I K Q],[k A A A,k E D G,k E G L,k G E E,k E T I]), ([P Q R S,P O S T,N J O S,P G K M,N A B D,N J O Q,P F G O,P M Q S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k J O K,k D T Q,k E D A,k E G A,k B T L,k A A I,k E G F,k A T B,k I G K,k F B M,k I F M,k B B I,k I Q A,k I R B,k I R D,k E E G,k I T G,k I E D,k D M S,k J E S,k J E T,k D O I,k I L J,k D E G,k D Q T,k I G L,k E D O,k E A K,k I L I,k D O T,k F Q J,k E F A,k J O I,k D R Q,k I T A,k D B T,k J O L,k F Q R,k J B Q,k J E M,k G L J,k J J G,k F T E,k E S K]),
  ([P O S T,N J O S,P M R S,P G K M,P D E F,N D O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k J O J,k B J J,k D R S,k D T Q,k E D A,k E F T,k E G A,k A A F,k A A I,k E G F,k B T F,k D M R,k B T L,k B T M,k B T T,k D A G,k A S L,k F B M,k I E G,k E G M,k B B I,k J B O,k B T G,k B M I,k G M K,k I E K,k I E L,k I E D,k J E J,k B M M,k E I A,k D R A,k B G J,k B Q O,k E D K,k F E G,k D M S,k E J M,k B G R,k A T G,k D O G,k A T A,k J O M,k D T E,k E F R,k E J S,k G Q A,k J E G,k A F F,k B L L,k B S A,k J B T,k I I T,k I Q F,k I R S,k B L Q,k A G E,k E A R,k I F F,k D D A,k D O B,k D O O,k I I S,k F Q B,k F Q K,k E F K,k A B F,k I S R,k E O K,k G O M,k G D G]), ([N J O S,N D O Q,P G K M,P D E F,P M R S],[k A A K,k A A L,k J O O,k E B E,k E J E,k B D A,k B L Q,k I L G]),
  ([N A B D,P O Q T,P K O S,P J M S,P G K M,P E G L,P A G I],[k A A A,k A A B,k A A J,k A A K,k A A L,k E D A,k E F S,k B T L,k E G F,k F Q J,k B G S,k G E K,k B B I,k G F O,k E T F,k E T G,k E T S,k E A K,k J F I]), ([N K O Q,N B D J,N E F G,P D E I,N D M O,P D F I,P K O S,P D J K,N G I K],[k A A A,k A A B,k E D F,k E G K,k B J J,k D R S,k D T Q,k F E O,k F G J,k E Q E,k B J I,k D I R,k D O K,k F Q O,k F T Q,k D A I]),
  ([P E F I,P K R S,P G Q R,N A D J,P B E J,P J S T,N E F G,P I K M,N E J M,N B D J],[k A A A,k A A B,k A A J,k G T O,k B J J,k D R S,k D T Q,k D E L,k B J I,k F Q R,k F T Q,k A G K,k D D A,k D A I,k I I E,k F Q O,k F E R,k D I R]), ([P D E G,N J M O,N E F G,P G Q R,P A B D,P J M S,P D E J,P O Q T,N D M O,P K O S,P I L O,P L O S,P G K M,P E G L,P D G I],[k A A A,k A A B,k A A K,k A A L,k A A M,k A G R,k F I G,k I S I,k B J J,k E D A,k G E K,k E G F,k D Q B,k I F F,k F E T,k A Q L,k B E Q,k B J I,k A L S,k E L B,k A L O,k G E G,k B G J,k A M J,k F T R,k A Q O,k F E J,k I T I,k F E D,k J O S,k J F I,k J F R,k B M E,k E L S,k E Q K,k F F I,k B M D,k D J D,k J O T,k D I J,k D O K,k F Q M,k F G K,k D A M,k D A O,k I D F,k G A M]),
  ([N B D J,P I K M,P A B D,P M R S,N E I L,P G Q R,P E G Q,P J M R,P B E F,P F I K,P K R S,P J K R,N F I L],[k A A A,k A A B,k A A K,k A A L,k D I D,k E G F,k A L R,k E Q F,k B B I,k G F D,k A M F,k D Q A,k A B O,k E L R,k F Q M,k D B O,k D A O,k F G K,k G A M,k I D F]), ([N E F I,P A B D,P G Q R,P E G Q,P J M S,P M R S,P O Q T,P L Q R,N K M R,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G I,k B J J,k E D A,k E F T,k A A I,k D K S,k B B I,k B J I,k F L M,k J E J,k I E D,k D O K,k E D K,k I F E,k I F F,k A Q A,k D I J,k D O O,k A O T,k I R O,k I R S,k I S B,k D F D,k I E I,k E D F,k J F R,k J Q B,k E L F,k G F Q,k G G D,k I D F,k D F T,k I M L,k E K F]),
  ([P B D J,P A B D,P O Q T,N K M R,P G Q R,P F G Q,P E G Q,P E F I,P D E F,N J M O,P F K M,P J M S],[k A A A,k A A B,k A A L,k A A M,k A G K,k E L G,k D T Q,k E F T,k A G J,k G F I,k G F J,k F B R,k I F G,k E K B,k I I J,k I B T,k D G E,k G I S,k D Q F,k J F F,k J F R,k J A L,k G S B,k E L Q]), ([N J M O,P F G L,P D E F,P M R S,P L Q R,P G K M,N O S T,N D O Q,P G Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J J,k D R S,k D T Q,k E D A,k E F S,k E F T,k A A I,k E G F,k D K S,k E A R,k I F B,k B J I,k F B M,k I E G,k B G S,k I F G,k B B I,k A G L,k A M T,k B G T,k E F G,k A T K,k A T D,k I E D,k A O B,k E E S,k A T F,k F M J,k J E J,k D E J,k D L L,k D R G,k E D K,k E F F,k A D R,k A K J,k I S O,k J O R,k J Q A,k A G G,k D F A,k J Q D,k A G K,k A G J,k E K B,k D F R,k I I T,k J Q E,k D I E,k F T Q,k E Q J,k D A I,k D I L,k F Q O,k F D O,k D I R,k I T I,k F E O,k F B T,k E A A,k I I E,k J F R,k F E R]),
  ([N B D J,N F J R,N O S T,P I L O,P D E F,N D O Q,P J M O,P M O R,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J J,k D I D,k D R S,k D T Q,k E D A,k A A I,k B K R,k E G F,k B J I,k F B M,k F J A,k A L O,k G F D,k E Q G,k F J F,k F J G,k A B O,k E I D,k E J J,k E J R,k I E I,k I K J,k E D F,k D B O,k I K F,k A G I,k D O K,k F E M,k F T Q,k D I R,k D A I,k F Q O]), ([P A B D,P F K O,P J M O,P M R S,N L O Q,P B D J,N F I M,P F G L,P M O R,N I J S,P A E I,P G Q R,N D F G,P D F I,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E L O,k B J J,k D T Q,k A A F,k A A I,k E K B,k E G M,k D F M,k D F R,k B B R,k I I J,k B B E,k E R M,k D G E,k F G T,k G Q R,k E J J,k J A D,k D S F,k G I D,k I E Q,k G S O,k E E Q,k E L Q,k J E A]),
  ([P G L O,N I J S,P M O R,P F G L,N F J R,N F I M],[k A A M,k I K B,k I E R,k E J R,k J A D]), ([P E F I,P B D J,P G Q R,P J M O,P M R S,P F G L,P M O R,P J M S,P G K M,N O S T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k E T M,k B L T,k A G K,k B J J,k D R S,k D T Q,k E F S,k E F T,k A A F,k A E J,k A A I,k B K R,k E G F,k G F I,k A G J,k B J I,k A O Q,k E O M,k F B R,k B G S,k B L G,k A L O,k G F R,k F D L,k A T K,k G G B,k F D F,k G E D,k J I A,k J Q J,k A T F,k B B E,k D D S,k G F Q,k I T R,k B G T,k G F J,k A D J,k D D I,k J E J,k E E S,k D R G,k E F F,k G E K,k J O R,k D B J,k E K B,k J Q I,k I B T,k D G E,k D Q F,k J D T,k J F R,k E L Q,k G S B])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F K O,P E G Q,P G Q R,N D J M,P I L O,P L O S,P F I K,P D E K,P E K M,P D E F,P B D J,P A B D,P J K O,P O Q T,N E F K],[k A A B,k A A J,k A A M,k B B L,k D D E,k D Q F,k G T T,k B B M,k J D T,k J F R,k D F D,k D Q A,k E L Q,k E R E,k G R O,k I M L,k I T I,k I D F,k G F Q]), ([P J S T,N K O Q,P I L O,P L O S,P F I K,P K O S,P D E K,P E K M,P D E F,P B D J,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k E L Q,k E G F,k G R O,k B B I,k I T I,k D Q A,k I E I,k F D M,k E D F,k I M J]),
  ([N G L O,P A B D,N F J R,P M O R,P J M O,P D E K,P D E F,P B D J,P F I K,P G Q R,N D J M,P G K M,N O S T,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A B A,k E F G,k D K B,k D R G,k E F E,k E F F,k E F S,k E F T,k E G D,k A S M,k B K R,k E G F,k E M T,k B G S,k B G T,k B O D,k A T G,k B B I,k A R B,k G F O,k A T F,k I E D,k A Q Q,k D F A,k G F J,k A G A,k E D K,k J Q L,k I K O,k J Q M,k J E A,k J E B,k E I D,k E E R,k G B F,k I K F,k E D F]), ([P I K M,N K O Q,P A B D,P J M O,N J S T,P L Q R,N F J R,P F I K,P O R S,N I K Q,N D J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k G G D,k B J J,k E G A,k E G F,k I E I,k B J I,k J E G,k B B I,k E D F,k E D I,k B F D,k E S F,k J E B,k D K R,k F M Q,k B Q L,k J F K,k B Q G,k E D R,k J E A,k I K K,k D F T,k E K F,k F R J,k I O D,k D L D]),
  ([N K O Q,N J S T,P J M O,N I M O,P A B D,P L Q R,N F J R,P F I K,P O R S,N I K Q,N D J M],[k A A K,k J Q Q,k B J R,k E I D,k E I I,k J E A]), ([N J S T,P G L O,N G L Q,N E F K,N F J R,P J M O,N I M O,P A B D,P L Q R,P F I K,N I K Q,N D J M,N L O R],[k A A A,k A A B,k A A K,k A A M,k B Q T,k E G A,k B K R,k E J R,k J E G,k J Q R,k J E B,k I K O,k J D T,k B R D,k G T S,k B R A,k D R K]),
  ([P K O Q,P E L O,N D F G,P A B D,N A J M,P F K M,N G L Q,P G L O,N E F K,N D J R,N F J R],[k A A J,k A A K,k A A I,k G R F,k I K O,k G T S,k A R E,k D I Q,k A R D,k D F I,k G G M,k G J E,k F R Q,k F R L,k F Q A,k G B I,k D A R]), ([N E G L,N K O Q,N F J S,P F G K,P G K M,N D J M,N O S T,N G L Q],[k A A A,k A A B,k D K I,k D R K,k E G A,k G F M,k J F L,k D R B,k I M A]),
  ([P A B D,P F I K,P L Q R,N O S T,N E K L,P G Q R,N D J M,P G K M,P F G L,P D E F,P B D J,P J M O,N L O Q,P K Q R,P J O S,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k E L K,k E L O,k B J J,k E G A,k A S M,k A A F,k D F G,k B K R,k E G F,k E J E,k E J Q,k J E G,k A T G,k G G A,k E G M,k G Q K,k A L Q,k B B I,k B R S,k A T F,k B B R,k D Q A,k I E D,k F M I,k A T T,k G F J,k B B E,k F D L,k A S D,k D D D,k I K D,k I K G,k I K L,k J Q O,k D F K,k I K B,k E J R,k J Q S,k E S F,k E L Q,k E R E,k I M E,k I O D,k D S T,k J Q T,k D Q F,k J R A,k I O B,k G E K,k I A A,k D F A,k A G Q,k I D R,k F R J,k G R Q,k D G E,k E I J,k J F L,k F R Q,k G J Q,k E D R,k D B O,k I K K]), ([N K O Q,P J M O,P M O R,N F J R,P F G K,P A D F,N E G K,N E G L,P G K M,N D J M,N O S T,N G L Q],[k A A A,k A A B,k A A K,k A A L,k D R B,k D R K,k J R A,k E G A,k E G F,k I J T,k B B I,k J F K,k D K R,k J E B,k E O T]),
  ([P F G L,N O S T,P D E F,P G K M,P L Q R,P G Q R,P K Q R,P M R S,N D O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J O Q,k J Q F,k B J J,k E F S,k E F T,k E G A,k A A F,k A A I,k E G F,k E J E,k B K R,k B L O,k B J I,k B G S,k J E G,k E G M,k B B I,k B L T,k A T K,k B B R,k D K R,k D Q A,k I E D,k A T F,k B B E,k A G L,k F D L,k A T D,k F F E,k I K D,k F M J,k I K A,k A R T,k J E J,k A R M,k B I Q,k E D K,k J Q G,k E T M,k J Q K,k A L O,k G G A,k D O K,k J R B,k B T L,k B T R,k D A A,k G E K,k G F M,k A R E,k D R G,k A Q T,k I K B,k E J R,k F B I,k G A Q,k D B Q,k J R D,k A S E,k I K O,k A Q S,k G G M,k D R M,k D S T,k J D T,k I M E,k E O T]), ([N D J M,N F J S,P F G K,P K O Q,P E Q R,P G K M,N F K O,P M R S,P E G I,N F G L,P L Q R,P G L Q,P D E G],[k A A A,k A A B,k A A J,k A A L,k A A M,k A T G,k G G A,k F M J,k A T E,k G F L,k G F M,k B J J,k D T Q,k E D A,k E F T,k A A I,k A T A,k A T F,k A J D,k D F O,k I Q D,k D D F,k B J I,k J E J,k I Q F,k A J B,k I M R,k F Q L,k A T T,k E O B,k D K K,k G A Q,k E K B,k B T R,k B T T,k D A D,k G G M,k G A R,k D S S,k G O I,k J F R,k I M D]),
  ([P D J M,N E G L,P E G I,P B E F,P J M R,P M R S],[k A A A,k A A B,k A A K,k A A L,k E Q J,k E T R,k E D A,k E G F,k F T R,k B B I,k D A L,k D Q A,k F Q M]), ([P K O Q,N D J M,P F G K,P E Q R,P G K M,P M R S,P E G I,N F G L,P L Q R,P G L Q,P D E G,N F J R],[k A A A,k A A B,k A A J,k A A L,k A T G,k G G A,k F M J,k A T E,k G F L,k G F M,k E D A,k E F T,k A A I,k A T A,k A T F,k D B M,k D F O,k I Q D,k D D F,k F E A,k G E B,k I K O,k J E J,k I Q F,k F Q L,k J R F,k E O B,k E K F,k E O T,k G A Q,k B T R,k J A L,k G G M,k J F F,k D S S]),
  ([N F G L,P E Q R,P M R S,P G K M,P L Q R,P K Q R,P I Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B J J,k E D A,k E G A,k A S Q,k A S R,k A A F,k A A I,k E G F,k B J I,k F B M,k J E G,k E G M,k B B I,k B F B,k A O L,k D B T,k D I G,k D O B,k D K R,k D Q A,k D M S,k A O K,k A O T,k A T G,k F M J,k D E T,k D F D,k A T A,k I Q F,k B M A,k B L T,k E R D,k I J R,k B F Q,k I S B,k I E I,k D Q M,k F E A,k J R G,k A M A,k G F L,k G F M,k G G A,k J R I,k A L K,k I Q D,k D D F,k D F O,k D R B,k F F A,k F Q L,k I J T,k E O B,k E J J,k G B B,k J A D,k D A S,k D S F,k I E Q,k I K R,k B B B,k I M R,k B B A,k E K F,k E M R,k B T T,k D A F,k G Q F,k G B K]), ([N E G I,P L Q R,N K M R],[k A A A,k A A B,k A A G,k A A L,k E G I,k B J J,k B B I,k B J I,k I E D,k D Q M,k D Q Q,k I E I,k I S B])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N I K M,N K O R,N F M O,P D E K,N D J S,P M O S,P O S T,P G Q R,P A B D,N E F K,N D J K,N K M R,P L Q R,N E J K],[k A A B,k A A J,k A A K,k A A L,k A A M,k D M F,k B K B,k E D D,k I S B,k J R K,k J I A,k D M A,k A A I,k E I D,k B D A,k B K M,k E I K,k G E E,k G T I,k D O O,k B O B,k B B T,k D F A,k E D L,k B B E,k I B T,k I D R,k I F F,k G S B,k G G Q,k E S E,k D G E,k F R J]), ([N D F M,N K O R,N D J M,P G Q R,P G K M,N K O Q,N F M O,P D E K,P D G K],[k A A J,k G G Q,k G G R,k I D R,k D R B,k D F A,k G F E]),
  ([P E G Q,P I K M,P L Q R,N D J M,N D J S,P F K O,P D E F,P G Q R,P A B D,P D F M,P M R S,P O S T,N I M O,P D E K,N K O R,N E F Q,N E F K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k G S F,k I D R,k A O M,k I B T,k B J J,k E G A,k B D M,k I E I,k E J J,k B D E,k G I B,k G I M,k B J I,k I K T,k J E G,k G S O,k B F D,k D D D,k E S F,k I I J,k F R J,k F R R,k D G E,k D O K,k F R Q,k G S B,k G G D,k J F Q,k D B O,k E D R,k I K K]), ([N K O Q,P A B D,N D J M,P D E F,P O S T,P F G L,N I M O,N G L Q,P L Q R,N D J S,P G Q R,P M R S,P D E K,N E F Q,P G K M,N F J S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J M S,k B J J,k E D A,k E F S,k E G A,k E G D,k A A I,k B O J,k E G F,k B T F,k E F J,k B J I,k F B M,k B G S,k B I A,k B O A,k J E G,k A L O,k B T G,k B O F,k J E K,k A T K,k B I B,k D M T,k A I F,k I O D,k G R R,k A T F,k F M J,k A S D,k G F J,k J R K,k D F K,k D Q F,k A I I,k I O B,k J R L,k G T Q,k D L E,k E K M,k D G L,k D G O,k J R M,k J R O,k D F A,k G E K,k G F L,k D I Q,k D R G,k E D S,k G J B,k I E R,k E S E,k G F I,k F R J,k D O K,k F T L,k G G D]),
  ([N B D F,P I K M,N D J M,P E G I,P F G L,N I K O,N G L Q,N L O Q,P G L M,P G Q R,N E F K,N D J S,P K R S],[k A A A,k A A B,k A A J,k A A K,k A A L,k A T K,k E G F,k A T J,k A L O,k B B O,k B B E,k D G E,k G S B,k I B T,k D F A,k G E K,k D I Q,k D R G,k F T L,k I E O,k G G D]), ([P I K M,P K R T,P G L M,P G Q R,N L O Q,N D J M,N F K O,P A B D,P F K M,P E G I,P F G L,N I K O,N G L Q,N E F K,N D J S,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k J R R,k B J J,k D T Q,k E D A,k E F T,k B B G,k I E I,k E K I,k B J I,k E K B,k B D I,k D K R,k I E D,k D L F,k D K K,k E K F,k E D K,k E K M,k I M L,k G T T,k D G O,k D F D,k G G O,k G F Q,k D R G,k I D F,k G E I,k D F A]),
  ([P A B D,N D J M,P L Q R,P G Q R,P F G L,P I Q R,P D E F,P O S T,P M R S,P D E K,P G K M,P F Q R,P J S T,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k B J J,k E D A,k E F S,k E F T,k E G A,k A A F,k A A I,k E G F,k B T F,k B T D,k F L Q,k F L R,k B G S,k J E G,k E G M,k A L O,k B B I,k B T G,k A T K,k B S E,k B B R,k D I D,k D Q A,k I E D,k J A D,k A T F,k B S F,k B B E,k E L O,k E L Q,k F D L,k F D M,k G F J,k A T D,k G Q I,k I K D,k I O A,k F M K,k J R Q,k J E J,k J R K,k B Q I,k I K O,k I S E,k J F R,k E D K,k B Q K,k G T T,k J R S,k D F D,k B F I,k I T M,k G F L,k D F A,k I B T,k I D K,k G S B,k G G L]), ([N D J M,P E Q R,P D E F,P F G L,P M R S,P G K M,P L Q R,P G Q R,P I Q R,P O S T,P D E K,P F Q R,P J S T,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J R T,k B J J,k D T Q,k E D A,k E F S,k E F T,k E G A,k A A F,k A A I,k E G F,k B T F,k A A Q,k B T L,k B T T,k B J I,k A S L,k F B M,k F L R,k B G S,k J E G,k E G M,k B B I,k B T G,k G F M,k G O S,k D A I,k A T K,k G F O,k I E L,k D Q A,k J A D,k A T F,k B G J,k F A I,k F A J,k D D F,k I K D,k I O A,k D R K,k J E J,k J R K,k J F Q,k D R G,k A Q K,k F Q D,k F Q L,k I E R,k D R T,k E O B,k G F I,k G A S,k D O K,k G O L,k I M L]),
  ([N A B D,P O S T,P J O S,P I L O,P E Q R,N E F G,P L R S,P G Q R,P L Q R,P D J M,P M R S,P A G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D T Q,k E D A,k E G A,k B T T,k B T F,k F Q J,k I E G,k J E G,k B T G,k E T R,k E T T,k B S E,k E T M,k I I T,k I R S,k G Q A,k B S F,k I F F,k D D A,k E T S,k D O O,k I S R,k F Q B,k F Q K,k G O M,k E O F,k G B S]), ([P E F I,N B D J,P J S T,P K R S,N E F G,P I K M,P G Q R,N J M O,P D J M,P M R S,P D E J],[k A A A,k A A B,k A A J,k A A K,k A A L,k B J J,k D I D,k D R S,k D T Q,k D E L,k E G F,k B J I,k F T Q,k A G K,k F B T,k B B I,k D A I,k D I I,k I I E,k I I O,k F E R,k E Q F,k D I R,k F Q O]),
  ([N B D J,P I K M,N J M O,P M R S,P A B D,P L Q R,N K M R,P O Q T,P M S T,P D J M,P L R S,P J S T,P K R S,N E F G,P G Q R,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k J R K,k J S D,k E G I,k B J J,k D I D,k E D A,k E F T,k A A I,k D Q B,k B B I,k B J I,k F T R,k I E G,k J E J,k I E D,k D O K,k E D K,k I F F,k A Q A,k D I J,k D O O,k A O T,k I R O,k I R S,k E Q F,k J Q B,k F Q M,k D A M]), ([P B D J,P F Q R,P D E F,P E G L,P G Q R,P A B D,P J R S,P D J M,P M R S],[k A A A,k A A B,k A A J,k A A K,k A A L,k E L O,k E L F,k E G F,k G Q I,k I I T,k E L A,k A O M,k G E K,k D F A]),
  ([N Q R S,N D O Q,P D E F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k D M O,k J O Q,k B J J,k D T Q,k E D A,k E F T,k E G A,k A A F,k E G F,k D T E,k E B T,k E F R,k E I S,k E J K,k E J S,k D M R,k F B M,k E G M,k B B I,k J E G,k J R J,k B B R,k D K R,k D Q A,k I E D,k B S A,k J R E,k B B E,k A G L,k B M Q,k B S G,k B T A,k B T F,k J D L,k A T D,k F F J,k B M O,k B S F,k B T G,k F D L,k F M J,k F D M,k F M K,k I K D,k J E J,k B I Q,k E A O,k E D K,k D O G,k A S A,k I M F,k A R M,k D F G,k J S A,k F J G,k I F A,k I F B,k I F F,k B I I,k B I S,k D E J,k D R G,k E F B,k E F K,k A D R,k J S B,k J S F,k J S E,k I S B,k I T K,k D O O,k I I F,k F T Q,k D I I]), ([P E F I,N B D J,N I K M,P G Q R,P F K M,P D E F,P Q R S,N D O Q],[k A A A,k A A B,k A A G,k A A K,k G M D,k D T Q,k E D A,k D R T,k F T Q,k F B M,k A O R,k D I I,k F D O,k I I L,k I T O]),
  ([N B D J,N I K M,P Q R S,P G K M,P G Q R,N K M R,P D E F,N D O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k B F I,k D T S,k E G I,k D I D,k E F T,k A A I,k E I D,k D M R,k A S S,k A S M,k B B I,k G F D,k F O S,k I S D,k F O Q,k B S Q,k A T F,k I E D,k A E Q,k I E T,k J S I,k E D K,k I Q Q,k D O S,k I F F,k I S A,k D F T,k D O O,k E O S,k F G O,k I S B,k B G G,k B J B,k B G I,k B I T,k I T O,k I F B,k F G E,k D B M]), ([N I K M,P G Q R,P D J M,P Q R S,P G K M,N K M R,P D E F,N D O Q],[k A A G,k A A J,k A A K,k A A L,k B F I,k D S A,k E I F,k J S J,k A A I,k E I D,k A S S,k E T R,k I S D,k E T L,k A T A,k I I Q,k I E T,k I R A,k B G I,k D Q S,k E L G,k I T O,k A Q K,k B T L,k F E J])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P B D J,N G I K,P Q R S,P G K M,N E F G,P G Q R,P D J M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k E T R,k B E M,k B J J,k E D A,k E F T,k A A I,k I I Q,k I I T,k B G K,k B J I,k I E G,k F O S,k B F A,k B G I,k D D A,k B G J,k B F D,k D E F,k I R T,k B G Q,k I S T,k D M S,k E D K,k D O F,k E L G,k E T S,k I I R,k A T A,k B T R,k B I L,k I R Q,k J E M,k E T O,k E A R,k I E T,k I F A,k I F F,k J G J,k E E B,k I R K,k J O R,k D R G,k I F B,k D O B,k I Q F,k D T A,k G K G,k G K T,k E O R,k F G E,k A A R,k J E T,k D B A,k E D F,k E T B,k F B E,k F Q B,k D O K]), ([N J M O,P F I K,P I K M,P Q R S,N B D F,P I L O],[k A A G,k A A J,k A A L,k A A I,k I E I,k I F E,k I F F,k E D F,k D F T,k J E T,k F G G]),
  ([N E F I,N B E G,P Q R S,P D J K,N F J O,P D J M,P D E J,P G Q R,P O R S,P I K M,N B D F,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B J J,k E G A,k I F O,k A A I,k E G F,k I E I,k B J I,k B B I,k D O K,k D Q A,k J S M,k A M D,k F J F,k F J G,k J J Q,k F J K,k D S M,k J E G,k E J E,k I G O,k B J B,k E D O,k E Q I,k F F F,k E D G,k B J D,k I G Q,k A R Q,k F J E,k D I J,k I B F,k F Q M,k D A L]), ([P G Q R,P D J M,N D O Q,P D E F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k J O Q,k J S G,k B J J,k D R S,k D T Q,k E D A,k E F T,k A A F,k A A I,k E G F,k A J L,k D M R,k B J I,k A S L,k F B M,k E G M,k F O S,k B B I,k A J M,k B S Q,k B B R,k I E L,k D J L,k D Q A,k I E D,k A G L,k B B E,k B G J,k F D J,k E D K,k D M S,k F M J,k J S K,k I E I,k D Q M,k J S L,k A E M,k D I D,k F T R,k J S O,k A G K,k F B T,k F T Q,k D A I,k D I I,k D I L,k I I E,k I I T,k I O G,k G M F,k E Q J,k B D T,k F Q O,k B Q M,k D I R,k F E R]),
  ([P J M O,P Q R T,N G I K,N D O Q,P D E I,P I K O,P A B E,P M O S,P D J M],[k A A A,k A A B,k E Q I,k F J I,k B J J,k D R S,k B J I,k F Q O,k D I R,k F E O,k G M L,k J F M,k E D G]), ([N B D J,N G I K,N L O Q,P Q R S,P D E F,N D O Q,P D J M,N F J O,P F K M,P E F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k A G K,k B J J,k D I D,k D R S,k D T Q,k E D A,k E G A,k A A I,k E D B,k B B G,k B J I,k F T Q,k F B M,k F B T,k A J K,k D A I,k D I G,k G M T,k D I L,k F D O,k J E S,k J E T,k E A A,k E A K,k A L Q,k F J K,k I G M,k E F I,k E F J,k J E K,k J S R,k E A R,k E S K,k F J M,k F T E,k G K A,k F Q O,k D I R]),
  ([N K M S,P K O S,N E F G,P E F I,N J M Q,P Q R S,N I J S,P M O Q,P D J M,P B D J,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A F E,k E D E,k B E M,k E D A,k E G A,k D E L,k A A I,k B G K,k I E G,k J E S,k F B T,k F A B,k J A F,k J E T,k J G G,k B G J,k G J R,k E A A,k E T R,k D M S,k I S L,k I F T,k E L G,k E T S,k B T L,k E E O,k J G J,k J S L,k E E T,k E F I,k D R O,k I R Q,k I G A,k G K S,k D B T,k E T B,k F Q B]), ([N O S T,N I M R,N G Q R,P D E F,P E F I,P D J M,P B D J,N F I K,P G K M,N J M Q,P Q R S,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B E M,k D T Q,k E D A,k A A I,k E J E,k E A T,k B G K,k F B R,k F B M,k E T O,k B J E,k B G J,k E A R,k D O F,k D M S,k A T F,k I F A,k I G G,k E E S,k J S T,k F M K,k I L E,k J G J,k E L G,k D R O,k B T L,k A R A,k F E J]),
  ([P I K M,P E F I,P G K M,P D J M,P D E F,P M R S,N D O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k J M S,k J G L,k A G K,k F B T,k J O Q,k J S G,k J S Q,k B J J,k D L M,k D R S,k D T Q,k E D A,k E F T,k E G A,k A O G,k A A F,k A A I,k I E I,k D M R,k A T O,k B J I,k A G T,k A O Q,k E O M,k F B Q,k F B R,k F B M,k A G S,k B J F,k F O S,k B S Q,k I E D,k F D J,k B J G,k B Q O,k B F B,k E D K,k E J M,k D M S,k J A A,k A T G,k A T F,k J S S,k A E F,k E T Q,k E T R,k B J O,k J T A,k B M Q,k B T E,k E T T,k F B D,k B M O,k A M D,k G J M,k F D M,k E A R,k E A S,k A R I,k I L T,k E S K,k F B K,k B S F,k D B L,k J E S,k J E T,k E A K,k A L Q,k A R S,k J I F,k J J E]), ([P E F I,P D J M,N D O Q,P G K M,P D E F,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k A G K,k J S G,k J T B,k D T Q,k E D A,k E F T,k E G A,k A A I,k E G F,k B F I,k D R T,k D T R,k E I D,k F B R,k F B M,k F O S,k B B I,k A S S,k A O R,k G E D,k E S K,k F J M,k J A F,k I E D,k A T F,k G J R,k E D K,k F D O,k G K B,k J E S,k J E T,k D S D,k E A K,k I T J,k F T E,k E F J,k F Q R,k I G A,k D B T]),
  ([P M O Q,N E F L,P B E F,N K M S,P A B D,P D J K,P F I K,P Q R S,N B D F,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k J M S,k E G J,k E D A,k E G A,k A A I,k A L O,k B B I,k E L A,k J E S,k B R R,k B S R,k E S K,k F O Q,k J E T,k D Q A,k I E D,k B R Q,k I E T,k J S M,k E A K,k E D O,k F J J,k I T L,k F T E,k I T J,k D Q S,k F Q M,k E F J,k F T R,k I G I,k D A L,k A O K]), ([N B D J,N K M S,P D E J,P Q R S,N K M R,N F J O,P D J M,N E F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k E G I,k B J J,k D I D,k E D A,k E F T,k E G A,k A A I,k B B I,k B J I,k G F D,k J E S,k F O S,k J E T,k D D T,k D Q A,k I E D,k D O K,k A E Q,k E A K,k E D K,k E D O,k A L Q,k F J K,k I G O,k I G Q,k A Q A,k D D B,k D F T,k D I J,k A D D,k F Q I,k J T E,k E A R,k E I D,k I E I,k D Q M,k E D F,k E D G,k J J Q,k F T R,k F G J,k B O T,k J E M,k J F M,k F J J,k E Q I,k E R Q,k E F I,k F Q M,k I B I,k D A L]),
  ([N G I K,P B D J,P D J M,P Q R S,P F I K,N I K Q,N K O Q],[k A A K,k A A L,k E D G,k E D F,k J E M,k I F E,k E T O]), ([N K M S,P D J M,N E F I,P Q R S,P D E J,N K M R,N F J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k J M S,k J T F,k B J J,k E F T,k A A F,k A A I,k B J I,k F O S,k J E T,k D O K,k B Q O,k E J M,k E T Q,k I G F,k I G J,k E E G,k J T G,k I E I,k E I G,k I T O,k E T S,k D O T,k I L D]),
  ([N I K M,N E F L,P G K M,P K M S,N K M R,N E F I,P F G K,N G Q R,P Q R S,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D S A,k A T G,k F M K,k I L T,k E G I,k E F T,k D E M,k A A I,k E I D,k E I E,k A T F,k B B I,k F O S,k I S D,k F J F,k J G J,k B R Q,k F D O,k D Q A,k I E D,k I E T,k I F G,k F J J,k E D K,k D Q S,k D I L,k I F F,k A Q K,k E M E,k D O O,k F A M,k I S B,k D A L,k E F I,k A O K,k I G I]), ([N J M O,P K M S,P Q R S,N G Q R,P D F M,P F M S,N M S T,P F I K,P I K M,P I L O],[k A A G,k A A J,k A A L,k B A B,k J S M,k F L T,k A A I,k E A R,k I F E,k B A A,k E K K,k B J F,k J G J,k E D F,k E S R,k B T L,k B J G,k D R O,k F O E,k A R F,k G G K])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P D J M,N D O Q,P D E F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k J O Q,k J S G,k J S Q,k J T D,k B J J,k E F T,k E G A,k A A F,k A A I,k E G F,k A J L,k D M R,k B J I,k E G M,k F O S,k B B I,k A J M,k B S Q,k D O K,k B B R,k D D T,k D Q A,k I E D,k A G L,k A S M,k B B E,k F D J,k E D K,k A T G,k F M J,k A T F,k J T I,k B O R,k F D O,k F M K,k I O I,k A Q G,k J T J,k F G G,k J T K,k A M D,k E Q I,k F J G,k F J K,k A B M,k J E G,k D B O,k E D O,k I G Q]), ([N B D F,N L Q R,P Q R S,N L M Q,P D E F,N J S T,N A B E,P J O S,P B D J,N M O Q,N D F I,N D F G,P B E K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D A B,k D F T,k B J J,k G D T,k A A F,k A A I,k B O L,k D S M,k E B I,k E I D,k E L K,k B J I,k D A I,k E I L,k G A E,k B B G,k I E I,k I E J,k D Q A,k D Q M,k E D O,k F A F,k F T L,k I I A,k I G Q,k D A L,k G J K,k J E E,k E F I,k E J F,k I A S,k F I D]),
  ([N Q R T,P D E G,N D I M,P Q R S,P F I M,N G Q R,N L M Q],[k D R O,k E J L,k G L A,k F O D]), ([N A B D,N G Q R,P F G K,N J S T,P Q R S,P F I M,N F J O,N L M Q,P M O S,N M O Q,P I M S,P G K M,N D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D M J,k B J J,k E D A,k E F S,k B T K,k B T L,k A A I,k E I D,k B J I,k I E M,k F D B,k G F M,k I E I,k D O K,k D D F,k D Q M,k E R G,k E R J,k F Q D,k F Q L,k E D S,k E O A,k E T D,k J A K,k G A S,k J T O,k J E E,k J F E,k I G O,k D L Q]),
  ([P A B D,P F I K,P J M O,N F J R,P Q R S,P O R S,N D J M,N L M Q,P D E F,N A B E,P J O S,N D F G,P F J S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B J J,k E D A,k E G B,k A A I,k B K R,k E G F,k B J I,k E G O,k F B M,k F O Q,k F O O,k A L O,k B B I,k B B R,k D A I,k E I D,k D I D,k G E J,k D K R,k D Q A,k B B E,k G G D,k E K F,k F A J,k A Q F,k A E L,k D A Q,k D G T,k J T M,k B O E,k J Q Q,k F I J]), ([P F I K,P I M S,P M O S,N L M Q,P O R S,P Q R S,P I R S,P G K M,N D J M,P J M O,N F J R,P D E F,P J O S,P F J S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k B J J,k E D A,k E F S,k E G A,k A S M,k A A I,k E G F,k E J M,k B J I,k E G O,k A T G,k G G A,k I E M,k F O Q,k B B I,k F M I,k B B R,k A T F,k E I D,k D Q A,k B B E,k A T T,k G F J,k I E I,k F D J,k F D M,k D I L,k D Q M,k E M E,k J T R,k B T L,k B T R,k J T Q,k F E A,k F E E,k F E F,k G F M,k E D S,k B G I,k D D F,k F O A,k J A R,k F Q D,k J E G,k E J F,k E T D,k D T A,k F O D,k G L D]),
  ([N Q R T,N F I O,P K M S,P F J S,N D F G,P F K M,N I O Q,N I O R,N L Q R,N G K Q],[k A A A,k A A B,k A A J,k D K O,k D T A,k E F I,k E E T,k D T Q,k I G A,k I I K,k D B M,k D F O,k E Q A,k E K B,k G K I,k B T R]), ([P J M O,P K M S,P G K M,P J O S,P O R S,P Q R S,P D E F,N L M Q,N D J M,N F J R,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B J J,k D T Q,k E D A,k E G A,k A A I,k B O Q,k B O R,k E G F,k B J I,k E G O,k A S L,k F B M,k F O Q,k A L O,k B B I,k B B R,k I E L,k E B I,k E I D,k D I D,k D Q A,k B B E,k B G J,k F D O,k B K E,k D M S,k D D D,k B K D,k B K F,k B K G,k F G E,k I L T,k E R E,k J T S,k D K K,k D O K,k E Q S,k E Q T,k E R A,k J A F,k E A G,k I F T,k J A D,k J A K,k E J D,k J E G,k J A Q,k J T T,k J E E,k J F E,k D Q G,k D R D,k F E J,k B T L,k E K B,k E L K,k D G E,k G L O]),
  ([P A B D,N J M O,P Q R S,P A E F,N K M R,N Q R T,N D F L,N D F G,P B D J,P J R S,P F J S],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G I,k B J J,k D T Q,k E F T,k E G A,k A A I,k D K S,k I E T,k B B I,k B J I,k F O S,k E K F,k I E D,k D F O,k D F Q,k D G G,k E D K,k I F B,k F M L,k I F F,k B I R,k B G D,k D F T,k E F I,k E E F,k J E S,k F G Q,k B A R,k I S B,k J A B,k F G G,k E Q S,k D O K]), ([P K M S,P Q R S,N D J M,P J R S,P G K M,P J O S,P D E F,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B Q A,k B J J,k D T Q,k E D A,k E F T,k A A F,k A A I,k E G F,k A S L,k F B M,k E G M,k B S R,k F O S,k A L O,k B B I,k B B R,k I E L,k B S Q,k B Q O,k D I D,k G E J,k D Q A,k I E D,k B B E,k B G J,k D Q J,k F D L,k E D K,k D M S,k K A A,k A T G,k E R S,k F G E,k F M J,k F M K,k I L T,k D M J,k G I T,k I F F,k A T F,k E O O,k J G J,k A O T,k F D O,k D B K,k D D D,k G I K,k K A B,k B T L,k B T R,k B T S,k F E J,k G E K,k G I O,k F F O,k D D F,k D R G,k A S G,k A R L,k I F B,k D T A,k D S G,k D D M,k J R K,k F M D,k E R G,k B F Q,k J A B]),
  ([P D I M,P A B J,P J O S,P I M O,P B D I],[k A A K,k E T D,k G B T,k E J E,k E O G]), ([N Q R T,P D E L,N D I M,P Q R S,N I J S,N L Q R,N L M Q],[k D T A,k E J L,k G L D,k J A E]),
  ([P F J S,N E G K,N F J O,N K M S,P Q R T,N I J S,N D I M,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G J,k B J J,k E D A,k A A I,k B B I,k B J I,k F B M,k D K R,k D Q A,k I E D,k G R J,k F D M,k B F B,k J A M,k J E E,k D M S,k J F J,k I G L,k D R D]), ([P G K Q,N F J S,P M Q S,P E L M,P D E L,P D E K,N D I M,P B D F,P A B J,P F G K,N I O Q,N F J O],[k A A J,k J M S,k I M B,k I F T,k I G L,k A A I,k D S O,k E O E,k G L B,k G B R,k I M Q,k G F B]),
  ([N A B D,P Q R S,N K M S,P D E F,N L M Q,P J O S,N D J M,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k E G J,k B J J,k E D A,k E G A,k A A F,k B T L,k B T Q,k B T R,k A A I,k E J M,k B B I,k B J I,k F B M,k J E S,k G F M,k J E T,k D Q A,k I E D,k D R B,k F D J,k B F B,k D D F,k D M S,k G G A,k I F A,k D A A,k F O Q,k D S R,k E I D,k I E I,k D Q M,k E R G,k E R I,k F Q D,k F Q L,k G F L,k J A F,k E D S,k K A E,k K A F,k K A G,k I M A,k K A I,k D R D,k J E M,k J F M,k J B F]), ([N F I K,P Q R T,P A B D,N K M S,N D J M,N E F K,N I O Q,P F L Q,P Q R S,N D F G,N D I M,P D E F,N D J O],[k A A A,k A A B,k A A J,k A A K,k J M S,k D T T,k A T O,k E G J,k B J J,k D L M,k D T Q,k E G A,k A A I,k A L B,k B B F,k A L O,k B J I,k J E T,k B B E,k D I D,k D G T,k D K K,k D O K,k D Q F,k E K R,k E K B,k G J J,k D F O,k D G E,k I G A,k G I D,k E F J,k I L A,k J E K,k E K T,k J B F,k G L G,k D Q G,k J F J,k J F M,k J L F,k G S A])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N M O Q,N I K Q,P Q R S,P F I M,N F J S,N D I M],[k A A K,k D L R,k D M K,k I M O,k A L A,k J E M,k D L Q]), ([P F I K,N F J S,N K O Q,P F G K,P Q R S,P G K M,N D I M,P D E K,P M R S],[k A A J,k A A K,k A A L,k J M S,k A T G,k A A I,k B O J,k A T F,k E J G,k A T T,k I M Q,k G L B,k D S O,k I M K,k K A L,k F O Q,k I F A,k I F E,k D L K,k E D F,k A K L,k B F E,k A K K]),
  ([N F J S,N D I M,N D J M,P D E F,P A B D,N K M S,P Q R S,N D J O,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k E G J,k B J J,k D T Q,k E D A,k E G A,k A A I,k A L O,k B B I,k B J I,k F B M,k I L R,k J E S,k J E T,k G E J,k B B F,k I E D,k J A F,k D Q K,k A Q B,k B F B,k A R M,k D M S,k D F G,k A T G,k G F G,k K A M,k A T F,k D K K,k D O K,k G F F,k E K B,k G J J,k K A K,k D F O,k E F I,k I G A]), ([N D I M,P A B D,N K M S,N D J M,P Q R S,P D E F,N D J O,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k K A O,k E G J,k B J J,k D L M,k E D A,k E G A,k A A I,k B D F,k A L O,k B B I,k B J I,k F B M,k J E S,k B D O,k G E J,k B B F,k D K R,k I E D,k B D Q,k D Q K,k B B E,k E K F,k G R L,k B F B,k G F F,k D G E,k A L A,k D M S,k A J F,k D G T,k G F G,k D O K,k E K Q,k D F O,k G J J,k J A F,k I G A,k K A K,k E F I]),
  ([P F J S,P G L Q,P D E F,P A B D,N F J R,P Q R S,P O R S,N L M Q,P J O S,N D F G,N D J M,N I M Q,P F K O,P B E F],[k A A A,k A A B,k A A J,k A A K,k A A L,k B J J,k E F T,k A A I,k B D M,k B J I,k F O S,k B B G,k B I R,k D K R,k D Q A,k E K F,k E M E,k D F O,k I F B,k I F S,k J T R,k G F I,k D O K]), ([N F I K,P G L Q,N I M Q,N D F G,N D J M,P D E F,P A B D],[k A A A,k A A B,k B J J,k D T Q,k B J I,k D K K,k D O K,k E K B,k G F I,k D F O,k I F S]),
  ([N B D F,N F M Q,N D J M,P G K M,P G L Q,P F I K,P A E F,P Q R S,N F J O,P F K O,N D F G],[k A A B,k A A G,k A A J,k A A K,k A A L,k B B J,k A E K,k D F M,k D F O,k D F Q,k A A I,k B B F,k I E D,k I E F,k I E E,k I G M,k F M L,k B B E,k D G J,k E S I,k B I O,k D G E,k I F B,k F S O,k F O Q,k A B I,k E I D,k I G S,k G G D,k G G F,k F S T,k D Q M,k I A S,k F Q G,k D B I,k D D F,k G F M]), ([P F G L,N F M Q,P G L Q,P A B D,P B D F,P A E F,N Q R T,P Q R S,N F J S,N F J O,P G L O,P F L Q],[k A A J,k A A L,k A T L,k I G M,k A A I,k I F B,k I M G,k E S I,k I O F,k F O Q,k D R O,k F S J,k I G S,k G K K,k F S T,k D E T,k I A S]),
  ([N Q R T,P Q R S,N D J M,N D O Q,P A B D,N K O Q,P G K M,P D E F,P O R S,N L M Q,P J O S,P D I M,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D M Q,k E J L,k B M L,k A K S,k D M M,k E B Q,k E F I,k E I M,k B J J,k E D A,k E G F,k F I M,k A M R,k B E D,k G M G,k B K I,k B J I,k F B M,k A L O,k B B I,k B J M,k B I R,k B B O,k I E J,k D B S,k D Q A,k E G T,k B B E,k B F B,k A A S,k F D J,k F D L,k D M S,k E O I,k A T G,k G G A,k A T F,k K A S,k G F J,k A T T,k D D D,k D I L,k D Q F,k K A R,k I O E,k K A T,k E K I,k K B A,k A O K,k D E T,k G F M,k D I O,k D R B,k I F A,k F O Q,k E I D,k I E I,k D Q M,k G D M,k G F L,k E E F,k E D S,k I M T,k I M O,k B A G,k J E M,k D L B]), ([N F G L,P A B D,P Q R S,P Q R T,P D I M,N D J M,P M Q S,P F G K,P F K O,N K O Q,P G K M,N E F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A T E,k G G A,k A O K,k B J J,k D T Q,k E D A,k A A I,k B D M,k D F O,k D E T,k B J I,k B B G,k E K B,k G F M,k D K R,k D K K,k D R B,k E K F,k A T T,k B A D,k I F A,k I M Q,k F O Q,k E I D,k I E I,k D L E,k D Q M,k E K M,k G F L,k D G L,k E D S,k E D T,k B A S,k I M O,k I O E,k E K J,k J E M,k G K J,k D R D]),
  ([N A J O,N K O S,P A B D,P Q R T,P B D F,P Q R S,P D I M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k F S J,k A E B,k B J J,k A A I,k E G F,k F R J,k F R K,k B J I,k F O Q,k B B I,k D G T,k D L D,k E I D,k D K R,k I E I,k E K F,k E K G,k I O F,k G K R,k E D G,k J E M,k J F M,k I O R]), ([P J M O,P B D F,P Q R T,N K M S,N F J O,P Q R S,P A B D,P D I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k E G J,k B J J,k D T Q,k A A I,k B B I,k B J I,k E K B,k F O Q,k J E T,k D K R,k D K K,k E I D,k E K F,k I E I,k E D F,k I M J,k K B E,k E S I,k I G O,k E D G,k J F J,k J F M,k J L S]),
  ([P B D F,N L O R,P Q R S,N K M S,P F G L,P I L O,P Q R T,N F J O,P A B D,P D I M],[k A A A,k A A B,k A A L,k A A M,k K B F,k B J J,k D T Q,k I F B,k I F F,k B J I,k E K B,k B I T,k D K K,k D K M,k E F K,k I F E,k J G R]), ([P F I K,N D J M,P G K M,N B D F,P Q R S,N F J O,P F K O,P M Q S,P I L Q,P A B D,P D E F,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k J M S,k B B J,k A S M,k A A I,k B D M,k E G F,k B B F,k D Q A,k G G A,k G F J,k A L O,k B B E,k D I D,k D D D,k D G E,k A K A,k G I S,k F O Q,k E I D,k G G D,k D F T,k I G Q,k J E E,k E L Q,k E R E,k G S E,k I M M,k K A T,k E F J]),
  ([N D O Q,P D E F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k J O Q,k J S G,k J T L,k B J J,k D T Q,k E D A,k E F T,k E G A,k A A F,k A A I,k E G F,k D M R,k B J I,k A S L,k F B M,k E G M,k F O S,k A L O,k B B I,k B M G,k B S Q,k B B R,k I E L,k B Q O,k D I D,k G E J,k D Q A,k I E D,k B M R,k B B E,k B G J,k E J M,k F D J,k E D K,k K A D,k D M S,k J E R,k J E S,k J E T,k K A J,k A T G,k E D O,k E L K,k A T F,k K A Q,k G F J,k K B B,k D D D,k D Q F,k K B D,k K B G,k D G E,k K B I,k G I S,k D O K,k F O Q,k E Q S,k G F I,k G J J,k J A F,k E A G,k I G A,k E F J,k J E K,k G S L,k E L Q,k J L F,k J E E,k J F J,k G L O,k D Q G]), ([P B D J,P Q R T,P D O Q,N B D Q,P D J S,P A B D],[k A A J,k A F I,k E L Q,k A A I,k A M L,k J E E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N F J O,N K O S,P Q R T,P E F I,N M O Q,N G I K,P E I K,P D E I,P F G L,N J O Q,P F G K],[k A A A,k A A B,k A A K,k A A L,k J M S,k I G M,k I G L,k E G A,k E D B,k E A R,k E F J,k E F A,k G F Q,k J E K,k F E Q,k F J I,k E D G,k J F M]), ([N F I K,P Q R T,P Q R S,P M R S,P D E F,P G K M,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K B J,k A T O,k B J J,k D I D,k D K D,k D R S,k D T Q,k E D A,k E G B,k A A I,k D T R,k B B F,k D K R,k I E D,k B J I,k A F A,k F B M,k F T S,k E Q O,k I E I,k B B E,k A G L,k B F B,k D J J,k D K K,k D O K,k D Q M,k D J E,k A G I,k F B R,k F T Q,k F T R,k A T G,k J A F,k D A I,k D I G,k D I L,k D I O,k A T F,k D I B,k A Q R,k A Q J,k F D O,k A J J,k A Q Q,k J E T,k F I E,k E A A,k E A K,k D I M,k A L Q,k F S D,k F J K,k F Q O,k D I R,k A R K,k F E O,k G K A,k F F A,k F J M,k K B L,k A Q D,k B D A,k F D Q,k J E L,k J E M,k E F K,k J K L]),
  ([P F J O,P D J M,P A B D,P M R S,P Q R S,P F I K,P D E F,P F K M,N A D O],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A I,k A J L,k B B G,k B D A,k B D D,k B B F,k B B K,k D Q A,k F I A,k B B E,k F O E,k F S F,k I A M,k E I D,k D D D,k I E I,k A Q I,k E D F,k F D Q,k J K K,k E J E]), ([N M O Q,N F J O,N B D F,P F I K,P Q R S,P D J M,N K M R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D G D,k E G I,k E G A,k A A I,k E I D,k E J A,k E A R,k A G L,k B B I,k F B T,k B S Q,k A M D,k I E D,k J T I,k F J G,k F J K,k F G G,k J E G,k D F T,k E D O,k I G Q]),
  ([P Q R T,P A B D,P Q R S,P D E F,P G K M,N B D F,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k K B J,k B J J,k D T Q,k E D A,k E F T,k E G A,k A A F,k A A I,k E G F,k D G B,k A S L,k F B M,k E G M,k A O E,k E Q O,k F O S,k G S R,k G S S,k B B I,k A G L,k B B R,k I E L,k A O D,k I E D,k B B E,k B G J,k E M B,k E D K,k D G E,k D M S,k K B K,k A T G,k F M J,k D I D,k K B M,k A T F,k A L O,k K B O,k K B Q,k F J F,k F J M,k J G J,k J S M,k E L S,k F G S,k I S D,k G B J,k J E S,k J T F,k D K E,k F T Q,k G J R,k I T J,k D I G,k E F J,k I G A]), ([P F I K,N J M O,P M R S,P A B D,P G K M,P Q R S,N B D F,P D E F,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K B J,k K B R,k E F T,k A S M,k A A I,k E G F,k I E T,k A T G,k F M J,k E Q O,k F O S,k B B I,k A T F,k I E D,k E D K,k I F F,k J S M,k D F T,k D R T,k I S D,k A G I,k A L I,k B G F,k D Q S,k A L J,k E E F,k A Q K,k A B S,k F G Q,k I T O,k A B J,k F D O,k F E J,k A O R,k D B I,k D O O,k I A R,k I S B,k E F I]),
  ([N B D J,P K Q R,N Q R T,P F K M,P D E F,P Q R S,P E F I],[k A A A,k A A B,k A A G,k A A L,k D I D,k D T Q,k E D A,k E G A,k B B G,k F J E,k F T Q,k F B M,k I G E,k D I G,k D I L,k I G D,k F D O,k E F I,k J E S]), ([P M O Q,N I J O,P G K M,P D E F,P M R S,P A B D,P Q R S,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K B R,k B J J,k D T Q,k E D A,k E F T,k A A F,k A A I,k B J I,k A S L,k F B M,k I E G,k E G M,k F J M,k F O J,k F O Q,k I E L,k D O E,k I F G,k K B S,k B G J,k A T F,k D G E,k D O K,k D M S,k F B Q,k F B R,k G J R,k E I B,k J A F,k B B D,k I F T,k E A J,k E E T,k I S T,k I T G,k K B T,k E L G,k G F J,k G I S,k K A D,k D Q F,k J E T]),
  ([N D J M,N I M Q,P G L Q,N F I K,P D E F,P A B D,P G K M],[k A A A,k A A B,k A A G,k K A S,k E D A,k E G A,k G F T,k G G A,k F B M,k I O T,k D M S]), ([P E F I,P G L Q,P Q R S,P M Q R,N B D O,P J M O,P D E F,P A B D,P G K M,P I K M],[k A A A,k A A B,k A A G,k A A L,k F B T,k D T Q,k E D A,k F B R,k F B M,k J A E,k K D B,k E L D,k F J J,k F T Q,k I G I,k D I G]),
  ([N K M S,N F J O,N B D F,P Q R S,P G K M,P I K O,P D E F,N K M R,N B D O,P J M O,P A B D,P I K M,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D G D,k E G I,k B J J,k E D A,k E G A,k A A I,k A G L,k B B I,k B J I,k F B M,k J E S,k F O K,k F O Q,k B B F,k I E D,k E F I,k B O J,k D M K,k E B I,k B B E,k B F B,k E J F,k D G E,k D M S,k K D D,k A J T,k D O K,k J T I,k F I D,k B A F,k G F J,k G G A,k B A E,k D D D,k K A T]), ([N F J O,P A B D,P Q R S,P D E F,N B D F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k K B J,k K B R,k B J J,k D T Q,k E D A,k E F T,k A A F,k A A I,k B J I,k I F M,k E G M,k A O E,k E L T,k F O S,k K D A,k B B R,k A O D,k B Q O,k A O A,k B O L,k E A R,k E B I,k E I D,k B B E,k E M B,k E J L,k B O K,k I E I,k D G E,k E Q M,k D J R,k E D F,k F G R,k G D K,k K D E,k E I A,k F D O,k I L K,k B M R,k D D D,k K A D,k A B T,k K B Q,k F Q R,k D O K]),
  ([P A B D,P Q R S,P G K M,P D E F,N B D F,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K B J,k K B R,k K D F,k D T Q,k E D A,k E F T,k A A F,k A A I,k E G F,k B D D,k A S L,k F B M,k E Q O,k F O S,k B B I,k I E K,k B Q O,k D Q A,k D E I,k E J L,k F D J,k F S F,k F S G,k J D A,k D B T,k J O G,k I G I,k E F I]), ([P Q R S,N B D F,P G K M,P D E F,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K B J,k K D G,k B J J,k D T Q,k E D A,k A A F,k A A I,k E G F,k A A Q,k B T O,k D A A,k A S L,k F B M,k E G M,k F A D,k B B I,k F F T,k D A I,k F G B,k D D T,k J A F,k B G J,k F R S,k A L I,k D M S,k A L J,k F G D,k F G E,k G G A,k A F B,k J E T,k J T I,k E A K,k F Q B,k F T Q,k D B T,k G B L,k G E O]),
  ([N A B D,P E F I,P I L O,N E F G,P D O Q,P G Q R,P L Q R,P D J M,P M R S,P F G L,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D A A,k D T Q,k E D A,k E G A,k A A Q,k A A I,k E G F,k G E O,k F F Q,k F F S,k J E G,k D A I,k I S F,k F T Q,k A M S,k E T M,k E T R,k G A T,k E A R,k I I T,k I R S,k D D A,k A L E,k F Q B,k F Q K,k A L F,k A B F,k G D G,k E O K]), ([P B D J,P A B D,P F G L,P D E F,P F Q R,P G Q R,N L O Q,P J R S,P D J M,P M R S,P M O S],[k A A L,k E L D,k J S F,k I F B,k D R G])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N J M O,P F G Q,P G Q R,P D E F,P E F I,N K M R,P L Q R,N B E I,N E J M,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A G K,k I J G,k B J J,k E F T,k A A I,k I F B,k B B G,k B J I,k J E J,k I E D,k D I R,k E F F,k E D K,k I A K,k I A L,k D I T,k I S B,k F B T,k E A A,k I I E,k J F R,k F E R]), ([P E F I,P D J M,P G Q R,P D E F,N K M R,P L Q R,P F G L,P M R S,P F Q R,P D O Q,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A G K,k E G I,k B J J,k D L M,k D R S,k D T Q,k E D A,k E F T,k E G A,k A A I,k B B I,k B J I,k A G T,k F B Q,k F B M,k J E G,k J E J,k I E D,k E I B,k B S A,k E D K,k K D J,k K D K,k D I D,k F T Q,k D A I,k D I I,k I I T,k E Q J,k F F G,k F Q O,k D I R,k K D L,k B K Q,k F J F,k F J G,k F J A,k E I D,k E J J,k F B T,k F E M,k E A A]),
  ([P J M O,P F I K,P D E F,P M R S,N K M Q,P M O R,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B L M,k E Q G,k F J G,k E G G,k A A I,k B K R,k B M A,k D B S,k E J J,k B B I,k F J F,k B L T,k F J A,k D Q A,k E I D,k F D L,k I E I,k I K F,k E D F]), ([P D J M,P G Q R,P L Q R,P M R S,N K M R,P F G L,P D E F,N K M Q,P F Q R,P D O Q,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k J R K,k K D M,k E G G,k B J J,k E D A,k E F T,k E G A,k A A I,k B B I,k B J I,k I E G,k J E G,k J E J,k D Q A,k I E D,k D O K,k E D K,k K D O,k I F B,k I F F,k B I R,k E F F,k D D B,k D I J,k D O O,k E F J,k I R S,k I S Q,k E Q J,k E T R,k F Q M,k F Q I,k F T R,k J Q D,k D A M]),
  ([N J M O,P G Q R,N K M R,P A B D,P F G Q,P D E F,P F K M,P J M S,P L Q R,P M R S,N D J M,P G L M,P F G L],[k A A A,k A A B,k A A J,k A A L,k D I E,k E G I,k E F T,k A A I,k I F B,k A L O,k J E J,k D R G,k E F F,k G E K,k D F A,k J Q D,k J Q E]), ([P O S T,P E Q R,P D E F,P M R S,P G K M,P G Q R,P L Q R,P I Q R,P F G L,P D E K,P F Q R,N D J M,P J M O],[k A A A,k A A B,k A A K,k A A M,k E G A,k B T F,k J E G,k B T G,k J E B,k J D G,k J S A]),
  ([N B D F,P D E F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K B J,k K D I,k B J J,k E F S,k E F T,k E G A,k A A F,k A A I,k D T E,k E B T,k E F R,k E I S,k E J K,k E J S,k E J T,k B J I,k B G S,k E G M,k J E G,k J R J,k B B R,k B S A,k A T K,k B B E,k A T F,k A T D,k D G E,k F M G,k F M J,k A G M,k G Q D,k J E J,k K D Q,k F F K,k E J Q,k A L M,k G G A,k G R K,k D I D,k D A A,k D F R,k B L Q,k B L T,k K D R,k K D S,k J Q K,k J R B,k D O K]), ([P A B D,P G Q R,P L Q R,P F G L,P D E F,N D J M,P M R S,P G K M,P J M O,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k K B J,k K D T,k B J J,k E F T,k E G A,k E G B,k A S M,k A A F,k A A I,k E G F,k E K A,k J E G,k B O E,k F M J,k E G M,k E L T,k G O T,k A L O,k B B I,k G O D,k B S A,k J E J,k B B R,k A E T,k B M A,k D I D,k G E J,k D K R,k I E D,k A T M,k E J Q,k B B E,k B L Q,k B L T,k E K E,k E K F,k G R I,k A Q F,k I K D,k I L T,k D F G,k J R B,k B F O,k J E S,k I O M,k E E E,k J R T]),
  ([N A B D,N I K Q,P D O Q,N F J R,P J M O,P E G I,P D G L,N D J M,P F I K,N I M O,N G L Q,N L O Q],[k A A A,k A A B,k A A J,k A A K,k B T L,k A A I,k E G F,k G F L,k A L O,k E D S,k G E E,k G E K,k F B G,k E D B,k D D G,k D R G,k G G D,k F Q D,k G G J,k G A S,k I K M,k A L D,k A L I]), ([P L Q R,P F G L,P G K M,P D E F,N D J M,P M R S,P J M O,P F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K B J,k K D T,k E F T,k E G A,k E G B,k A S M,k A A I,k E G F,k J E G,k B O E,k A T G,k F M J,k G O T,k B B I,k A T F,k J E J,k J R K,k B M A,k D K R,k A T T,k A M S,k B L T,k E S Q,k I K D,k I K G,k I K L,k A K O,k A K Q,k K E B,k E K F,k K E A,k I L T,k E F R,k J E S]),
  ([P Q R S,N D J M,P D E F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K B J,k K D I,k E F T,k A A F,k A A I,k E G F,k B S R,k E Q O,k F A D,k F O S,k G S R,k A L O,k B B I,k G R K,k A E T,k B Q O,k D B S,k D K R,k B L T,k G O E,k A D A,k B E L,k F T J,k E S S,k K A D,k A K E,k K A J,k I O F,k E K F]), ([N D J M,P J M O,P G K M,P M R S,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K B J,k K E E,k B J J,k E G A,k A A F,k A A I,k E G F,k D T E,k E B T,k E F R,k E I S,k E J K,k E J S,k B J I,k E G M,k G O T,k A L O,k J E G,k J R J,k B B R,k B M A,k D I D,k G E J,k K E D,k B B E,k D O K,k A Q F,k J Q K,k D F G,k K D S]),
  ([P J M O,P D E F,P M R S,P G K M],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k K B J,k K D T,k K E F,k E G A,k A A I,k A J L,k A M D,k A E S,k A J M,k A M B,k A E Q,k A F K,k E T M,k F A D,k J E G,k E J S]), ([N J M R,P D O Q,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E D A,k A A I,k E S M,k I J B,k A K E,k A J E,k A K F,k I I T,k A E T,k E F R,k F A D]),
  ([P D E F,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K B J,k K D T,k K E G,k D T Q,k E D A,k E F T,k A A I,k E G F,k A E D,k K E I,k D J M,k A S L,k E S M,k B B I,k B M A,k A E M,k A F O,k F M F,k I E D,k E T R,k F A T,k I O S,k A L O,k K E E,k D K J,k D T E,k E F R,k E I S,k E J K,k E J S,k F M J,k J R J,k J E J,k I F B,k E D K,k D R G,k E F F,k I A L,k G E K,k D F D,k B T L,k D F A,k E K B,k J Q D,k A G J]), ([N J M O,N G I M,N I J S,P E F Q,P F Q R,P L Q R,P A B D,P G K M,N D J M,N K M R,N B D G,N F G K,P G L O,N E J M,P E F L],[k A A A,k A A B,k A A J,k A A M,k D I E,k D G K,k G J B,k I A J,k I A I,k B J J,k E F T,k A A I,k A K I,k D G O,k D E T,k B J I,k J E J,k I Q D,k G F M,k B F B,k E B O,k I D D,k D G L,k G J A,k D R B,k J F F,k J F R,k J A L,k G S J,k E L Q])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N J S T,N E I M,N D J R,N K M Q,P M O R,P D O Q,P K Q T,N I J S,P J M O,P O Q T],[k J A I,k J A O,k J E A,k B K A,k A L I,k D S F,k A L G,k G R E]), ([N O Q T,N E I K,P E F L,N I J R,P K Q T,N L O Q],[k A A J,k B Q G,k E B O,k A A I,k B Q J,k I A B,k I S E]),
  ([P K O Q,N D J S,N D J M,P E F Q,P F Q R,P G K M,P D G K,P G L O,N E I K,P O Q T,N I J R],[k A A J,k A A M,k A A I,k J F R,k I S E,k G S J,k I A D,k I D D,k D E T,k G F M]), ([N D J S,N F G L,P L Q R,N G I M,P M R S,P J M O,P F Q R,N F G K,N D J M,P G K M,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B F E,k B F I,k K E F,k B J J,k E D A,k E F T,k E G A,k A S R,k A A I,k E G F,k A E E,k B T K,k D E L,k D E S,k B J I,k J E G,k A L O,k D F M,k F J T,k F K A,k B F B,k D L E,k G E A,k J J I,k E I B,k I T R,k E K M,k G E M,k I D E,k A M Q,k J E J,k D G L,k A R M,k D T L,k D F G,k K E O,k D T G,k G Q T,k E J J,k I D Q,k E S F,k J A D,k G I B,k F R K,k G S O,k D G T,k I Q D,k G S K,k D T O,k J F Q]),
  ([N D J M,N K M Q,P D O Q,P L Q R,P M R S,P F Q R,P G K M,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E J,k E G G,k B J J,k E D A,k E F S,k E F T,k E G A,k A A I,k A E E,k B T K,k D E L,k D E M,k D E O,k D E Q,k D E S,k A L O,k B B I,k B J I,k B G S,k J E G,k G O T,k F J T,k F K A,k F K S,k D I D,k I E D,k E I B,k D G E,k A E F,k A E J,k B F B,k E L O,k F A T,k G F R,k G T K,k G T L,k G T M,k G T E,k J I A,k A J A,k D L E,k I T R,k J J I,k E K M,k J E J,k D D I,k D G L,k D T L,k G R A,k K E K,k D T J,k K E M,k K E Q,k E L Q,k J E A,k K E L,k E D S,k E R K]), ([P J M O,P M O R,P G K M,P E F G,P D J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k E Q G,k B J J,k D T Q,k E D A,k A A F,k A A I,k B J I,k A S L,k F Q S,k B L G,k F J F,k F K I,k E I D,k B G J,k F K D,k D D L,k D J R,k G T L,k F T O,k F F E]),
  ([N B F G,P D E J,P M R S,P L Q R,P G K M,N F G L,N G M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k K E J,k D J F,k D J G,k B J J,k A S R,k D E L,k A T A,k B J I,k I Q F,k B F B,k F F G,k D J E,k G T L]), ([N E I K,P L Q R,P D J M,P M R S,P G K M,P F Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E J,k A R G,k B J J,k E D A,k E G A,k B T K,k D E L,k D E S,k D F F,k B J I,k I E G,k J E G,k F J R,k G T F,k I D E,k A R J,k K E S,k B J L,k I E T,k B G A,k K E T,k F T S,k E L F,k E L G,k I R S,k I S M,k D S E,k J F Q]),
  ([N F G L,P L Q R,P D O Q,P E I K,P D J M,P M R S,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K E J,k E D A,k E F T,k E G A,k A S Q,k A A I,k E G F,k A E E,k B T K,k D E L,k D E M,k I E G,k J E G,k D F O,k D F T,k E L T,k F J R,k A O G,k K E S,k G E A,k A I S,k A Q K,k B J L,k I E T,k E K M,k F L F,k B G A,k J E J,k K E T,k D T L,k F T K,k F T S,k A F G,k E L A,k E L E,k E L F,k G J L,k G E F,k I G F,k I R S,k E D F,k B F Q,k J B I,k D G O,k G I G]), ([N Q R S,P D O Q,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E J,k D T Q,k E D A,k E F S,k E F T,k E G A,k A A I,k E G F,k E B T,k E F R,k E J K,k E J S,k E J T,k B T K,k D E L,k D E M,k D E O,k D E S,k A S L,k I E G,k B G S,k B B I,k J E G,k F J T,k A O G,k F K S,k I E D,k E I B,k F K J,k I Q M,k K E R,k K E S,k K F A,k E A R,k A Q K,k K F B,k F L F,k A T D,k G T F,k G T M,k I F B,k J E J,k F K L,k D K B,k E D K,k A G A,k I F F,k F T O,k A I G,k E O Q,k F F G,k A I F,k I I S,k I I T,k I R S,k E L A,k E F K,k D J K,k E A F,k F T S,k J F G,k D A T,k F F I,k F Q F,k F Q Q,k I S R,k A B T,k I D G,k E Q L,k G K B]),
  ([P K M S,P D J M,P A B D,P G K M,P E F G],[k A A A,k A A B,k A A G,k A A K,k F K L,k B J J,k E D A,k E G F,k A S O,k B J I,k B L A,k B F D,k B K T,k B F B,k E L G,k D J E,k F T S]), ([N J M O,N B F G,N L Q R,P E F I,P D J K,P Q R S,P J K O,P E F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A L Q,k D L M,k E D A,k A A I,k E A R,k I E T,k A K T,k E S K,k F B K,k F J M,k F I O,k F T E,k D J T,k F Q S,k F T O,k G K D,k D J B,k G T F,k A D K,k J I T,k D E E]),
  ([N B D J,P D J M,P Q R S,P M R S,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K E J,k B J J,k D I D,k D T Q,k E D A,k E G A,k E G B,k A A F,k A A I,k E G F,k B T K,k D E L,k D E M,k B J I,k A S L,k F T S,k E G M,k B B I,k K F E,k F K G,k J E S,k J E T,k B G J,k E A K,k D J E,k K F F,k G T L,k F J F,k E I D,k F K D,k D J R,k E D F,k F T O,k F F F,k E J E,k J E K,k J E L,k J E M,k E F J,k E F K,k J M K]), ([P D J M,P D O Q,P M R S,P G K M],[k A A J,k A A L,k K E J,k K F D,k A A I,k B T K,k K F G,k G S S,k A F E,k E L G,k E L S,k E B D]),
  ([N J M O,N Q R T,P Q R S,N I J S,P E F L,N B D I,N D J M,P D E I],[k A A A,k A A B,k A A J,k A A K,k G I K,k E F T,k A A I,k E G F,k F O S,k J A F,k A L O,k I B E,k G E L,k E B Q,k D S B,k J A B,k G J D,k D I A]), ([P D O Q,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k K E J,k K F D,k K F I,k B J J,k D T Q,k E D A,k E F T,k E G A,k A A F,k A A I,k E G F,k A E E,k B T K,k D E L,k D E M,k D E Q,k B J I,k A S L,k E G M,k A O E,k B S R,k E Q O,k F O S,k G O T,k G S R,k A L O,k F J S,k F K A,k B B R,k F K G,k A O D,k B S Q,k B Q O,k D B S,k D I D,k E I A,k J A F,k B B E,k B G J,k E M B,k A D B,k A E F,k A E J,k E L Q,k E L M,k A L I,k D G E,k K B K,k G Q B,k F A T,k G F R,k A M L,k A F D,k E J L,k F B B,k G T K,k G T L,k J I A,k D G T,k J A E,k I A O,k A J A,k D J E,k A L B,k E E B,k J J I,k F T K,k B M J,k D D I,k K F J,k B M O,k F O Q,k E J E,k E D S,k E R L,k F I L,k I B D,k J E G,k E B Q])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N Q R T,P I M O,P D E I,P A B D,P B D J,P E F L,N I J O,N I J S,N L Q R,N G I Q,N L M Q],[k A A M,k E B Q,k E E F,k E J L,k E J S,k I T G,k J A E,k E L K,k I B D,k G J O]), ([P M Q R,P F L Q,P D E I,P A B D,P B D J,P E F L,P I M O,P Q R T,P J M Q,P Q R S,N I J S],[k J D Q,k J A E,k E L L,k I B D,k G J O]),
  ([P F L Q,P F K M,P M Q S,P A B D,P B D J,P Q R S,P Q R T,P D G K,N I J O,N G I M,P E F L,P I M O,N I J S,N F G K,P D E O,N E J M,N E I K],[k A A A,k A A B,k A A G,k A A J,k B J L,k A I T,k I B G,k I B B,k E D A,k E F S,k D F B,k A A I,k E L D,k I T T,k K F M,k J A F,k G G E,k G G G,k D T I,k E D T,k D J E,k G L I,k I T E,k E M M,k E L K,k D B B,k G L R,k E S I,k J E E,k F S K,k E L Q,k G A I,k G S M]), ([P G K Q,P Q R T,P A B D,P B D J,N D J O,P D G K,P K Q S],[k A A J,k G L R,k G S I,k A A I,k E L Q,k J E E]),
  ([N L Q R,P J M O,P B D J,N I J S,N F G K,P E F I,N I J O,N G I M,P E F L,N E J M,N E I K,N G I Q,N L M Q,P D E K,N B D G,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J M S,k J G L,k A I B,k A R G,k B J J,k E G A,k A O G,k A A I,k B K R,k E J S,k E J M,k G T G,k B J I,k G T I,k F O O,k F O Q,k J A F,k E A E,k A T Q,k B F B,k D T G,k E B I,k E D S,k B G E,k D G L,k K F L,k D G R,k A K M,k A I Q,k K F O,k B D J,k E B R,k E B K,k I T D,k J E K,k E L K,k J B F,k K F Q,k D T I,k J F E,k J F M,k J A K,k G S G,k E L Q]), ([P M O Q,P J M O,P M R S,N D J M,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J M S,k K E F,k K F K,k D T Q,k E D A,k E F S,k E F T,k A A F,k A A I,k E G F,k A E E,k B T K,k D E L,k D E M,k D E Q,k D M R,k A S L,k B G S,k B L G,k F L I,k F O Q,k A L O,k F J T,k F K A,k J D F,k F K I,k A R R,k G T K,k G T L,k G T M,k E B T,k E J K,k E J S,k D I D,k I S G,k B G J,k J I A,k D F M,k E L O,k D L G,k I T R,k J J I,k E K M,k J E J,k D G L,k G R A,k D T J,k K E M,k J E A,k K E Q,k E L Q]),
  ([P J M O,N D J M,P M R S,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k J M S,k K E F,k K F S,k B J J,k D T Q,k E D A,k E F S,k E G A,k A A F,k E G F,k A E E,k B T K,k D E L,k D E M,k D E Q,k B O L,k D M K,k E I D,k B J I,k A S L,k J E F,k B L G,k A L O,k F J R,k F J S,k F J T,k F K A,k B O K,k F K D,k F K I,k D I D,k E I A,k E I B,k D L E,k B G J,k A E J,k E L M,k E L O,k E K M,k G E M,k G F R,k D G L,k A R M,k G T F,k D F G,k D F O,k A I O,k G F T,k G G A,k G M A,k J J I,k A I I,k E D S,k D T G,k K F R,k G Q T,k J E G,k E J J,k J A D]), ([P L Q R,P I L Q,N I J S,P E F Q,N D J M,N G I M,P A B D,P G K M,N J M O,N K M R,N B D G,N F G K,P G L O,P E F L],[k A A J,k A A M,k J A B,k D I E,k E B T,k A E J,k K E K,k A I I,k A I J]),
  ([N D J M,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k J M S,k K E J,k K F K,k K F T,k B J J,k D T Q,k E D A,k E F T,k A A F,k A A I,k E G F,k A E E,k B T K,k D E L,k D E M,k D E Q,k D E S,k A M E,k D I E,k D M J,k B J I,k A S L,k E G M,k A L O,k F K A,k A M K,k A E J,k F K G,k G F R,k G I L,k B G J,k G T E,k G T F,k J I A,k A S B,k D L E,k D F O,k I T R,k D F J,k E K M,k G F T,k G G A,k G M A,k J E J,k A I I,k D G L,k D T L,k I A I,k G J A,k G J B,k B E F,k D T G,k D G O,k E B R,k B F Q,k K G A,k B R I,k E B Q,k J E T,k J G J,k F I I]), ([N L Q R,P D E J,N J M O,N G I K,P M R S,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K E J,k K F K,k K G B,k B J J,k E D A,k E F T,k A A I,k E G F,k E A R,k E J S,k B T K,k D E L,k D E R,k D M R,k B J I,k E G S,k I E G,k E S K,k F O S,k K F G,k K F E,k F L D,k B S Q,k B F D,k D L E,k G M Q,k A B A,k A E F,k E L A,k E L G,k J E T,k E D O,k A R M,k A A T,k A B E,k E B D,k D M E,k E D F,k I S Q,k D F G,k F T G,k J B K,k I S L,k E B R,k J I D,k B E E,k E B S,k J J A]),
  ([P B D J,N G I K,N D M O,P E I K,P I L O,N B D I,P E F G,N G J M,P L Q R,P D E K,P D J M,P M R S,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k E T R,k E D A,k A A I,k E G F,k I Q F,k F J Q,k E L A,k I R S,k A I F,k D I A,k G T F,k G I I,k D J F,k J B I,k F T K,k E D F,k G K A]), ([N G I M,N J M O,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k B F E,k B F I,k K E J,k K F K,k K G B,k B J J,k E D A,k E F T,k E G A,k A A F,k E G F,k E A R,k I E T,k B T K,k D E L,k D M R,k B J I,k B E R,k B E S,k E G M,k A M T,k B E T,k E Q Q,k K F E,k B F D,k D J R,k I O S,k B B R,k A O B,k B G O,k J E Q,k F T O,k E A O,k E D K,k K G D,k G K E,k I F F,k J E S,k A R M,k E B T,k E F R,k D F G,k K F A,k A I A,k E K S,k K G E,k F T S,k D J E,k K E T,k G T L,k G T F,k F F G,k E O Q,k I I T,k I R S,k D A T,k D J K,k A B B,k F Q F,k E M I,k G K B,k D I T]),
  ([N I L Q,P F Q R,P E F Q,N D M O,P I L O,N B F G,P G Q R,P E F G,P E J M,P M R S,N K M S,N F I L,N G I Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D J K,k E A F,k B F Q,k E G J,k D T Q,k E D A,k E G A,k D J F,k F T M,k F J Q,k J F G,k G T F,k F F G,k F F I,k E O Q,k I I S,k I I T,k E F K,k D A T,k I S R,k F Q F,k I D G,k G K B]), ([N B D J,P E J M,P M R S,N D M O,N F I L,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E J,k K G B,k B J J,k D I D,k E D A,k E F T,k A A I,k E G F,k B T K,k D E L,k D E S,k K F G,k B J I,k F T S,k I E G,k F I S,k K F E,k E B T,k E F R,k E I S,k E J S,k J E J,k F K F,k E A B,k K G G,k I R S,k I S B,k F F G,k F K D,k F T O,k D J R]),
  ([N J M O,P G K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K E J,k K F K,k K G B,k K G F,k B J J,k E D A,k E F T,k E G A,k A A F,k A A I,k E G F,k E A R,k I E T,k A E E,k B T K,k D E L,k D M R,k I E G,k E G M,k B B I,k A M T,k B F T,k G T K,k K F E,k B B R,k I E D,k A O B,k J E Q,k E A O,k E D K,k I F F,k D F T,k K G I,k A I S,k A E J,k E L A,k E L F,k E L G,k E K M,k G K E,k I R R,k A R M,k E J R,k D F G,k I S S,k A I F,k G T E,k G T F,k K G D,k D T L,k I Q E,k J E S,k K E T,k D G O,k E B T,k F T K,k G I G,k K F A,k J B I,k G K A,k E D F]), ([P G K M,P M R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k K E J,k K G B,k K G J,k E G A,k B T K,k D E L,k E L D,k K E S,k K F G,k J E G,k E J S])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P E F G,N B F G,P F Q R,P I L O,P G Q R,P M R S,N G I Q,P L Q R,P D E J,P F G L,P F G O,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k I A G,k D T Q,k E D A,k G T F,k A A I,k E G F,k E A R,k I F F,k F F G,k F B M,k F J Q,k F F D,k G F R,k I I T,k D E S,k I R S,k D A T,k D J K,k K G G,k F Q Q,k E Q L,k A B T]), ([N J M R,N B D J,N F I L,N E F G,P L Q R,P G Q R],[k A A A,k A A B,k A A G,k A A L,k D T Q,k E D A,k I I T,k I E G,k D I I,k I R S,k F T Q,k D O O]),
  ([N I L Q,N E F G,N A D J,N B D J,N E I L,N F I L],[k A A A,k A A B,k D I T,k D O O,k D R S,k D T Q,k F Q O,k F T Q,k D A I]), ([P E F I,N J M O,P G Q R,N K M R,P L Q R,N E J M,P F G L,N A D J,N E F G,N B D J],[k A A A,k A A B,k A A J,k D R S,k D T Q,k D E L,k F Q R,k F T Q,k D D A,k D A I,k K D L,k F Q O]),
  ([N B D J,P L Q R,P G Q R,P M R S,P F Q R,P I Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K G K,k D I D,k E D A,k E F T,k A A I,k E G F,k E E I,k F T S,k A L O,k B B I,k F I S,k F J F,k D Q A,k I E D,k I Q G,k I Q I,k I Q J,k I Q K,k J E J,k J R K,k E I B,k D J F,k D J I,k E D K,k F T R,k I F B,k I F F,k D E J,k D K B,k E F F,k A D R,k A G A,k F Q J,k F T O,k K G L,k K G M,k B L S,k E Q J,k F F G,k K G Q,k D I J,k J Q D,k F Q M,k D A M]), ([P A B E,P K M R,P M R S,P B E F],[k A A A,k A A B,k A A K,k A A L,k E G F,k B B I,k E S B,k D Q A,k F R D,k E M E,k D Q E,k I O A]),
  ([P F K M,P A B D,P K M R,P M R S],[k A A B,k A A L,k F G R,k I O A,k B B G,k B B F,k D K R,k B B E,k E K F,k D G E]), ([N G L O,N J M O,N E F I,P B D J,P M R S,N F I L,P L Q R,P G Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A Q A,k D O M,k D O O,k D O J,k D R S,k E D A,k A A I,k E G F,k A O T,k I F D,k I E G,k D F D,k B J L,k I R S,k D O R,k B M A,k E T R,k B L T,k A L O,k F E K,k I S F,k D R G,k E F F,k G E K,k B T L,k D F A,k I B R,k J Q D,k E S B,k K G T,k D L A,k F Q T,k D F T,k F G M,k G I R,k D O S,k J A S,k J A T,k J D R,k G R T,k E L Q]),
  ([N F K M,P K M R,P D E F,P I O Q,P E Q R,N L O Q,P G I M,N D G L,P M R S,P B D F,P A B F,P A D F],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k B Q B,k K E J,k F M B,k A A I,k D J Q,k D L A,k E G F,k B Q A,k B F F,k B F G,k B B I,k E S B,k F B F,k E M Q,k D T R,k A F R,k F Q T,k I K S,k F R G,k B T R,k B T T,k D A D,k G G I,k F T T,k D S S,k G O F,k J A S,k J A T,k J D R,k I L S,k E M O]), ([N J M O,N F I L,P E Q R,P L Q R,N E F G,N E F I,P B D J,P M R S,P G Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A Q A,k D D B,k D K G,k D O O,k K G J,k K I A,k D O J,k B J J,k E D A,k A A I,k E G F,k D J M,k D Q B,k I E T,k I F B,k I F D,k B J I,k I E G,k A O J,k A O K,k D O B,k B J L,k D O K,k I R S,k D E T,k I Q J,k E T R,k E S B,k E T E,k F B F,k F M M,k J D D,k G J B,k E D B,k E R D,k F E I,k G A A,k G E E,k G E F,k I Q O,k D A S,k D Q R,k D Q S,k D B M,k D F O,k F M B,k I K M,k F R G,k K I B,k I O A,k K G T,k E M O,k B T R,k J D R,k G G I,k J A S,k D S S]),
  ([N A B D,P K M R,P M R S,P D E F,P E Q R,P J M O,P G I K,N L O Q,N D J K,N D K L],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K G K,k D A F,k G E J,k B T L,k B T R,k B T T,k D M B,k E E I,k F A A,k G E K,k B B I,k F B F,k G J E,k D R G,k D Q A,k D D K,k D S S,k G J I,k A D E,k J E A,k D A D,k E R E,k F T T,k I O A,k G O F,k I F I,k I L S,k D L I,k J A T]), ([P K M R,P J M O,P M R S,P G Q R,P B D J,N E F I,N D J K,N L O Q,N F I L,P D E F,P E Q R,N D K L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K G K,k D I J,k D O O,k B J J,k A A I,k D M B,k E E I,k K G S,k B J I,k E S B,k J D D,k F O Q,k D O K,k E J S,k F M M,k D L O,k E D B,k G E F,k K I E,k E L O,k F R B,k K G T,k G R D,k D L A,k F Q T,k D F O,k D F T,k I F J,k D R G,k E F F,k G A B,k J E A,k D A M,k E L Q,k I B R,k G S Q,k G R T,k G J F,k J A T,k D O S]),
  ([P A B D,N D J K,N L O Q,N E I K,P G Q R,N F M O,P F I K,P K R S,N G L Q,N A J M,P B D F,P D G K],[k A A B,k A A J,k A A K,k A A L,k A O S,k F R J,k A L L,k D M B,k B D A,k D Q E,k D M I,k A D S,k B B I,k A K A,k B B T,k F R A,k D K R,k B B E,k D G O,k E K F,k G G S,k I M L,k D R G,k I D F,k G E I,k D F A]), ([N F I L,N E F I,P G Q R,P L Q R,P M R S,P B D J,P E Q R,N E F G,N I J Q],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A Q A,k D D B,k D K G,k D O M,k D O O,k K G K,k K I D,k B J J,k D R S,k E D A,k A A I,k E G F,k A O T,k B J K,k D L J,k E E I,k E E L,k B J I,k B B I,k D F D,k E T K,k E S E,k E T L,k F B G,k J D J,k D O K,k D J L,k D Q A,k A L K,k A L O,k F E K,k E R D,k I S F,k I K R,k K I F,k B I G,k I Q J,k I S B,k J R K,k E F B,k G B D,k G F Q,k G G D,k D B A,k A J I,k D F T,k A J G,k K I G,k B T L,k B T T,k D A E,k F E A,k G E G,k G A S,k D R K,k G O L,k J A J,k I M L,k E M O]),
  ([N L O Q,N A B D,P E Q R,P D E F,P M O Q,P F I K,P L Q R,P F I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k E D A,k E G A,k A S Q,k A A F,k A A Q,k B T L,k B T T,k A A I,k E G F,k E J Q,k F B M,k B B I,k D A I,k D J L,k D Q A,k I E D,k E D J,k E D K,k B A O,k I F F,k B L K,k E S E,k F B G,k F J F,k J D F,k B L J,k A D S,k A G B,k G B E,k A L O,k F A I,k D B E,k G E K,k I K D,k I K K,k I K M,k E O E,k D A L,k D D G,k D R K,k D Q Q,k J F Q,k F Q D,k F Q E,k F R I,k G D D,k E D B,k E E B,k G A S,k J E A,k G O L,k E M O,k I M L]), ([N A B D,P F I K,P M R S,P F I L,P E Q R,P D E F,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k E F T,k B T L,k A A I,k E G F,k E E I,k B B I,k K I J,k I E D,k F M S,k J E J,k D Q O,k F I S,k F M M,k G E E,k E D B])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P L O Q,P A B D,P B D J,P G Q R,P D E F,P M R S,P F I K,P F I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k E F T,k A A F,k A A I,k E G F,k F M S,k J E J,k B B I,k E L A,k E S B,k F M M,k J D D,k K G T,k D Q A,k I E D,k G E J,k G E Q,k E D B,k D L A,k D Q E,k I F I,k F D L,k D Q O,k E D J,k F Q T,k F R E,k I K Q,k G E E,k F M R,k D G A,k D G F,k D B J,k I K M,k I D A,k E E B,k J G D,k J G E,k J D R,k G S D,k E L Q]), ([N J S T,N L O Q,P M O Q,P J M O,P A B D,N E F K,N F J R,N I M O,N G L Q,P L Q R,P F I K,N I K Q,N L O R],[k J E A,k B Q T,k E F F,k F J F,k J Q S]),
  ([P E G Q,N F M O,P I L O,N I L Q,P A B D,N A J M,P D E K,N D J S,P K R S,N I K R,P G Q R,N E F K],[k A A A,k A A B,k A A K,k A A L,k B K J,k I D F,k I B T,k B J J,k E G F,k B D A,k A I A,k G S B,k E G Q,k A D S,k B B T,k F R B,k B B E,k D I A,k D G E,k G G T,k F R J]), ([N E F I,N E F G,P B D J,P L Q R,P K Q R,P M R S,P E Q R,P G Q R,N I J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K G K,k K I I,k B J J,k A A F,k D E L,k A A I,k E G F,k D L J,k E E I,k B J I,k E G M,k B B I,k A T S,k B B R,k D Q A,k I E D,k K I K,k B B E,k E D J,k E L A,k K I L,k B A K,k G E J,k G E Q,k E D K,k E J Q,k F M T,k A Q F,k I F F,k I F L,k D F G,k E L D,k E S E,k J D F,k K G T,k G F J,k F D L,k B I G,k I Q J,k J R K,k D D D,k I K G,k I K J,k I K K,k I K R,k E F B,k K I M,k E L Q,k E R E,k I M L,k K I O,k A Q M,k D F A,k D F E,k G E E,k G E K,k E D B,k D I Q,k G F Q,k F T L,k K I G]),
  ([P A B D,P E F I,P B D J,P G Q R,P F Q R,P M R S,N E F G,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K G K,k B J J,k D T Q,k E F T,k A A F,k D E L,k A A I,k E G F,k E E I,k E E K,k E G M,k A G K,k E O M,k F B Q,k F B R,k E L A,k B B R,k A G J,k E I B,k I S G,k G E D,k B B E,k E K B,k D T R,k D G E,k I T R,k B I G,k E E M,k I Q J,k J E J,k E F B,k D O B,k G E O,k K D K,k D F R,k G F I,k I J G,k I E R,k I I J,k G F J,k D R G,k J A L,k G E K,k E L Q,k D B J,k G S B,k I B T]), ([P D J K,P I L O,P E Q R,P E F I,N A B D,N E F G,P B D J,P F G L,P G Q R,N G K M,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k E T J,k D T Q,k E D A,k B T T,k A A I,k E E I,k E G F,k I E G,k A L O,k B B I,k E T F,k G A T,k I I M,k I I O,k E E O,k E F K,k D D A,k E T S,k F Q B,k F Q K,k I S R,k A B F,k G O M,k E O K,k G D G]),
  ([N K M R,P E F I,P E Q R,N A B D,N E F G,P B D J,P G Q R,N G K M,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A O F,k B I G,k I Q J,k E G I,k E D A,k E F T,k B T L,k B T M,k A A I,k E E I,k E F B,k D O B,k B B I,k I Q G,k A G J,k J E J,k I E D,k I S G,k E D K,k K I S,k G E K,k G E O,k D D G,k D R G,k D A A,k F Q L,k I E R,k I F B,k G A O,k E M S]), ([N E F G,P E Q R,P M R S,P B D J,P G Q R,P L Q R,P F Q R,P K Q R,N I J Q],[k A A A,k A A B,k A A J,k A A K,k K G K,k K I Q,k D T Q,k A E F,k D E L,k E G F,k K I R,k F B R,k K I T,k E T E,k F A Q,k I T R,k J I A]),
  ([P D J M,N D M O,P D E I,P E F Q,P F Q R,N G I K,P K R S,P J K O,P B D J,P A B D,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k E L F,k E L G,k E D A,k A A I,k I E G,k J B I,k I S M,k E D F,k I D E,k G K A]), ([N Q R S,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K G K,k B J J,k E D A,k E F T,k E G E,k A A I,k E G F,k D T E,k E B T,k E F R,k E I S,k E I T,k E J K,k E J S,k D L J,k D T F,k E E I,k B J I,k F L O,k K G R,k A E J,k K J A,k A O I,k F A E,k F B M,k F J T,k F K A,k A E D,k B T K,k D E Q,k D E S,k E I B,k I S G,k E L A,k E L O,k G E M,k G R G,k A R M,k D F G,k A I F,k G T E,k G T F,k J I A,k A K G,k D F O,k I T R,k E K M,k G Q M,k I Q J,k J E J,k E F B,k D G O,k D J F,k D T O,k D T L,k F T K,k B O G,k G I E,k G I G,k K J B,k G F Q,k G J B,k I D E,k K E M,k E S E,k J E A,k F R K,k E L Q,k D G T,k G S K]),
  ([P E F G,N D J M,P A B D,P M R S,P K M S,P D E K,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k K G B,k K J D,k A I F,k D L S,k E D A,k A O I,k A A I,k D L J,k E E I,k G T E,k G T F,k F B M,k F K A,k F K B,k J I A,k F O S,k F L K,k F O Q,k A K G,k D E Q,k D E R,k I T R,k J B A,k D T L,k D F J,k E K M,k F L D,k J G J,k G J B,k A I I,k D G O,k I A I,k I Q J,k B E E,k E B Q]), ([P E F I,N D F G,P B D J,P G Q R,P M R S,P A B D,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J G L,k K G K,k K J D,k B J J,k D T Q,k E D A,k E F T,k A E J,k A A I,k E G F,k E E I,k I R I,k B J I,k I E G,k F O S,k E L A,k F O Q,k F K Q,k J B A,k I S K,k G E M,k D K K,k J G J,k E L G,k A R M,k E K B,k D F G,k D F O,k D F S,k K J E,k I F B,k A T M,k B I R,k K I R,k E F I]),
  ([P F I K,P I K M,P K M S,P A B D,P Q R S,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k I M I,k B J J,k E F T,k F L T,k A A I,k D K S,k B J I,k F O S,k E K F,k B F D,k J S M,k E D K]), ([P I K M,P G Q R,P B D J,P M R S,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k B J J,k E D A,k A E J,k A A I,k E G F,k E E I,k I R I,k B J I,k I E G,k E L A,k F O Q,k I S K,k G E M,k K J G,k E L G,k A R M,k D O K,k D F G,k K J F,k K J E,k F F T,k G I Q,k I T R,k D O G,k I Q K]),
  ([N G L O,P G Q R,P M R S,P B D J,N E F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k E F T,k A A I,k E G F,k E E I,k F O S,k B B I,k F O Q,k B I R,k I E D,k E D K,k I F F,k K I A,k B J B,k B J D]), ([P G Q R,P B D J,P M R S,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k K J I,k E D A,k A E F,k A A I,k E G F,k E E I,k I R I,k E D B,k B B I,k B G L,k E L A,k F L K,k F O Q,k F A R,k D K R,k I R A,k G E F,k D F J,k I E T,k J I A,k E L G,k K J J,k A I I,k I F B,k I A J,k D F O,k D E T,k E K F,k G E E,k I L R,k D Q S,k J A F])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P B D F,N D J M,N E F I,P Q R S,N D J K,P M O Q,P G I K,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B E O,k D O J,k D L S,k A E E,k A A I,k D M B,k I E I,k E K B,k B S R,k F L K,k F O Q,k F O S,k B B I,k B J T,k B S Q,k D F J,k D K S,k G I J,k I E T,k I E D,k A I I,k E K F,k E K G,k E D K,k I L R,k I O F,k I O O,k I A L,k I F F,k J A F,k D F D,k D K L,k D K O,k D Q S,k G I K,k J A B,k I M S,k G E E,k D E T,k I B A,k I D J,k E F I,k E F K,k J G J,k J I L]), ([N D J M,N I K M,N E F I,P M R S,N D J K,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K J D,k D L S,k E D A,k A A I,k B J T,k D M B,k E D B,k E I D,k F O S,k B J S,k B B I,k G E F,k F O Q,k K J L,k D O R,k I E D,k D F O,k E D K,k I F B,k I F F,k D E J,k E F F,k D F T,k A D R,k F G M,k G I R,k D O S,k I S D,k J A F,k J A S,k E S A,k J D R]),
  ([P D J M,N E F I,P M R S,P B D J,P A B D],[k A A A,k A A J,k A A K,k A A L,k K J D,k E L D,k E L G,k E L I,k A E J,k E G F,k B D D,k E B D,k J B J,k J D M,k J T I]), ([N E F I,P B D J,P M R S,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k K J O,k B J J,k A A I,k E G F,k E E I,k B J I,k A L O,k F O Q,k D O K,k K J M,k I F E,k I E I,k K J G,k E D F,k J E T]),
  ([N G L O,N K M S,N L Q R,N D J M,P E F K,N D J K,N E J K,N L O Q],[k A A B,k A A J,k J M S,k B I R,k D T L,k E F J,k G T F,k D E L,k G E J,k G F J,k D Q K,k I L M]), ([N K M S,N D J M,P B D J,N G O Q,N G K M,P Q R S,N B D G,N B D F,N D J K,P E F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k E E O,k I R I,k A E R,k D M D,k D L S,k D L T,k E D A,k A E J,k A A I,k E E I,k E F O,k D G S,k G E R,k J E S,k I R E,k G E M,k G F R,k F O S,k J E T,k E S K,k F O Q,k B S Q,k B B E,k A R M,k J I A,k D G E,k D F G,k I E I,k G I S,k E D F,k B D S,k D Q F,k I T S,k B D R,k K J R,k G J B,k I F B,k A K Q,k D G Q,k D F O,k I R F,k I R G,k G I Q,k E B R,k E B S,k D O G,k B E E,k F B M,k J J A]),
  ([N D J M,P B D J,P M R S,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k J M S,k K G B,k K J D,k K J K,k K J Q,k B J J,k D T Q,k E D A,k E F T,k A A F,k A E J,k A A I,k E G F,k E E I,k E E J,k J G L,k B J I,k E G M,k B J F,k F O S,k A L O,k G F R,k F L K,k F O L,k F O Q,k B R Q,k G F S,k B J G,k J I A,k D F J,k I E T,k A R M,k B F G,k A I I,k B G D,k D F G,k D L G,k G T O,k E E G,k E K M,k D K K,k E K B,k K J S,k J B A,k K J E,k J G J,k D E L,k D O G,k F B R,k F D D,k G E J,k G I Q,k J A E,k D Q J,k K A S,k G I T,k E F I,k D G G,k J A B,k B A R]), ([P B D J,P A B D,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K G K,k K J D,k K J K,k K J Q,k K J T,k B J J,k D T Q,k E D A,k E F T,k E G A,k A E J,k A A I,k E G F,k B I E,k E E I,k J G L,k E L D,k E L E,k E L F,k E L G,k E L I,k I E G,k B J F,k F O S,k B B I,k E L A,k E S K,k F B K,k I E T,k I G F,k E B D,k I R T,k I S T,k B J G,k E F Q,k E G Q,k I E D,k G E M,k F T B,k E E G,k J D M,k B K L,k J B L,k A R M,k I L D,k J E S,k J E T,k E E D,k D F G,k D K Q,k E D O,k A I F,k E K B,k I S Q,k J I A,k E B R,k I E I,k J I E,k E D F,k J J E,k I S L,k E E S]),
  ([N K M S,P E F I,N D M O,P Q R S,N B E F,N J M O,P D J K,N B F G,N L Q R,N A M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G J,k B J J,k D R S,k E F T,k A A I,k B B I,k B J I,k I F G,k B Q S,k F O S,k J E T,k I E D,k D I L,k E J R,k E A K,k E D K,k F J B,k F T E,k K F F,k D A I,k D E L,k D I G,k F Q O,k A G K,k G J S,k D I R,k G K B,k I J I,k G K A,k D J A,k E F K,k J G R]), ([P E F I,N L Q R,P Q R S,P F G O,N J M Q,P M O Q,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B L K,k D I D,k D T Q,k E D A,k A A I,k E G F,k D E B,k F T Q,k F T S,k E S K,k F J M,k K K B,k E Q D,k F I T,k A B M,k F Q R,k J G J,k E F I,k I G I,k D B M,k D B T,k G E A,k K F F,k F F D,k I A E]),
  ([N L Q R,P A B D,N G K Q,P M O Q,P Q R S,N K M R,P F G O,N J M Q,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k B L K,k D I F,k K K D,k E G I,k B J J,k D I D,k E D A,k E F T,k A A I,k D J O,k D K T,k D Q D,k I G F,k B D D,k I E T,k D E M,k B B I,k B J I,k F O S,k A E M,k A G L,k I E D,k D O K,k J T F,k E D K,k E Q D,k F I T,k K J G,k I F F,k J G J,k I S D,k D F T,k D I J,k E E F,k E F I,k D Q S,k F Q M,k F G Q,k F T R,k I A R,k D A L]), ([P A B D,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k K K A,k B J J,k D T Q,k E D A,k E F T,k E G A,k A A I,k E G F,k E E I,k E E J,k E E L,k D I D,k B J I,k F T S,k F O S,k B B I,k F O Q,k J G F,k B R Q,k A L O,k F I S,k G F D,k I E D,k F I R,k F J J,k I Q K,k A E Q,k E D K,k B I F,k D J I,k I F F,k K K E,k D F T,k I Q J,k J E S,k D J F,k E Q D,k F I T,k I F B,k B S F,k D K B,k E F G,k A G A,k F T O,k A B L,k F F D,k G T F,k D B F,k A G I,k F E T,k K G O,k I S B,k J A B,k F G G,k F B R,k D O K]),
  ([N E F I,P L Q R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k K K F,k D R S,k E D A,k E F T,k A A I,k E G F,k E E I,k A A Q,k B T L,k B T M,k B T R,k I E G,k F O S,k B B I,k F J M,k F O L,k F O Q,k F F M,k D Q A,k I E D,k I E T,k D A R,k E D K,k G K B,k I F F,k A F Q,k D D B,k D O O,k F Q I,k I R S,k J A B,k E T R,k F A O,k F E A,k G I O,k D Q R,k D Q S,k J R K,k D S S,k F M B,k J D R,k J A S]), ([P L Q R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k K K F,k K K G,k D T Q,k E D A,k E F T,k E G A,k A A I,k E G F,k E E I,k A A Q,k B T K,k B T L,k A O G,k F J L,k J E S,k F O S,k F O Q,k F B M,k F B R,k G E T,k D A I,k J A B,k F T Q,k B F R,k E T F,k B F Q,k G E K,k D O B,k D R G,k I F B]),
  ([P K M S,P E F I,N A B D,P Q R S,N L Q R,N G K Q,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D T Q,k E D A,k E F T,k A A Q,k B T K,k B T L,k B T O,k B T Q,k B T R,k A A I,k E G F,k F B M,k F B R,k F O Q,k F O S,k B B I,k F F D,k D A I,k I E D,k F T Q,k E D K,k E T F,k J G T,k G E K,k J I A,k J G J,k D R G,k D T A,k E E T,k I F B,k I T T,k D B T,k G K T,k F Q B,k E T A]), ([P E F I,P Q R S,N G K M,N A B D,N L Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k D T Q,k E D A,k E F T,k A A Q,k B T K,k B T L,k B T M,k B T R,k B T S,k A A I,k D T F,k E E I,k E G F,k F B M,k F B R,k A G J,k F F O,k F O S,k E S K,k F B K,k F J M,k F O Q,k B B I,k D A I,k J A F,k G J R,k F T Q,k I F T,k E F A,k K K J,k B Q M,k E E O,k I R I,k J E T,k D O I,k E A K,k G D I,k D B S,k G E D,k G E K,k E A A,k D R G,k D R J,k I F B,k I R F,k D B T,k D O D,k D T B,k I R G,k A S F,k D T D,k G I O,k J J D,k E Q K])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N K M S,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k B Q B,k K G K,k K J D,k K K F,k K K I,k E G J,k B J J,k E D A,k A A I,k E E I,k B T L,k B T O,k K K K,k B J I,k I R E,k J E T,k F O G,k F O Q,k D O K,k J A F,k B D A,k I E T,k I F E,k J T I,k D Q S,k E D F,k A L O,k G E E]), ([N G I K,N L Q R,N D J K,P D E L,P M O Q,P Q R S,P K M S,P F I K],[k A A B,k A A J,k A A K,k A A L,k D L S,k A A I,k E D B,k F O Q,k F O S,k F M O,k I F E,k J G J,k E D F,k D T A,k F O O,k A S G,k G I F]),
  ([P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K G K,k K J D,k K K F,k K K I,k K K L,k B J J,k D R S,k E D A,k E F T,k A A I,k E G F,k E E I,k E E J,k A A Q,k B T L,k B T M,k B T R,k K K K,k B J I,k B Q S,k F O S,k B B I,k F B K,k F J M,k F O Q,k B R Q,k D O K,k E G R,k D Q A,k I E D,k I E T,k F O M,k E D K,k I Q B,k G K B,k I F F,k D A O,k D D B,k F Q I,k E T F,k G D J,k K K M,k A L K,k F L T,k G E E,k D A F,k D Q S,k B J Q,k I S D,k J A F,k F A A,k F A O,k G L T,k J E E,k D T A]), ([P Q R S],[k A A A,k A A B,k A A G,k A A J,k J M S,k K K O,k E F T,k A A F,k A A I,k B S I,k F O S,k E J M,k B Q O]),
  ([P J R S,P L O Q,N E F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K K O,k E D A,k A A F,k D E M,k A A I,k E G F,k E J O,k F L Q,k B B I,k I S F,k D Q A,k I E D,k D O M,k F D L,k E D J,k I K I]), ([P F I L,N J R S,N F J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K K O,k E F T,k E G A,k A A I,k E G F,k B S O,k B B I,k J D I,k B S M,k I E D,k B Q E,k E A M,k B L E,k J F O,k J F Q,k E D M,k E D R,k F M S,k I F F,k I G Q,k E J Q,k J D K,k J D F,k E J B]),
  ([P M O Q,N L O Q,N J R S,P F I K,N D J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K K O,k E D A,k A S M,k D M B,k E B G,k E I B,k E J Q,k J G I,k B B I,k F F S,k J D F,k D S S,k E F F,k D K R,k I F A,k I F B,k E E Q,k D F O,k J D E,k E K E,k G I F,k B T R]), ([P I K M,P F J R,P I J R,N F I L,P F I K,P K M S],[k A A A,k A A B,k A A G,k A A J,k A T R,k F G G,k I O K,k E D A,k F L T,k D F T,k D L E,k D Q M,k G Q G,k F D T,k E K L,k B T L]),
  ([N J R S,N E F I,N D J K,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k J M S,k K K O,k K K Q,k B J J,k D L S,k E D A,k D E M,k B O R,k D M B,k E B G,k E I B,k E B B,k E J T,k B J I,k B S B,k B B I,k B L A,k D O K,k B L L,k D K R,k D Q A,k I E D,k B L E,k F D I,k J F O,k K K S,k E D M,k K L A,k B J T,k E I D,k B J S,k K K T,k D O R,k I R M,k J D B,k E I Q,k F G L,k F M A,k D F T,k D Q R,k E K E,k F D T,k B T L]), ([N E F I,N D J K,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K K O,k K L B,k B J J,k D E M,k A A I,k B O R,k D M B,k B Q D,k E I R,k K K R,k B J I,k B S B,k B B I,k B O M,k D O K,k B K K,k D Q A,k A S M,k F D L,k I J O,k I J Q,k I J S,k I K E,k I K F,k E E I,k E D B,k B J S,k J G I,k D Q R,k E E B,k E F F,k G E E,k I K M,k D E T,k G T R]),
  ([P A B D,N G M O,P F L O,N F G L,P D E R,P D F I,P B D J,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K K O,k E L O,k D T Q,k E D A,k A A F,k E F M,k E J O,k A I M,k E K B,k B E B,k D F O,k I E B,k G Q O,k D E Q,k D O E,k F B M]), ([P M O Q,N F J R,P I K M,P E F I,P B D J,P J R S,P K M S,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k K K O,k F K Q,k B J J,k D T Q,k E D A,k A A F,k A A I,k B Q D,k E I R,k E J O,k J G I,k A T O,k B J I,k F K M,k I J O,k B Q Q,k D K F,k D S S,k E B O,k E F F,k I E D,k D K K,k I S G,k G D S,k I K B,k B F B,k B G B,k B G A,k K L E,k B T K,k B T R,k F B M,k F D A,k D B T,k D M S,k F Q B,k I E Q,k E S T,k E E Q,k G I A,k I S E]),
  ([N F J R,P J R S,P B D J,P I K M,P E F I,P K M S,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K K O,k F K Q,k K L F,k B J J,k E D A,k A A F,k A E F,k B Q D,k E J O,k A T O,k D S M,k E E I,k B J I,k E G M,k I E D,k I J S,k F A S,k B F B,k A R M,k D M S,k D F G,k F B M,k G Q J,k B T K,k E L O]), ([P J R S,N L O Q,P I K M,P E F I,P K M S,P B D J],[k A A A,k A A B,k A A J,k F K Q,k K L G,k D R S,k A T O,k A O Q,k D K R,k F D L,k A J S,k B T K,k A J R,k E L O]),
  ([P I J R,P E F I],[k A A A,k A A B,k A A G,k A A J,k D T Q,k E D A,k F B Q,k F J T,k D E L]), ([P A B D,N D J K,N F L O,N G L O,P D F I,P J R S,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K K O,k D I D,k D T Q,k E D A,k A A F,k D M B,k E J I,k E J O,k A E F,k E L O,k E K B,k E K M,k F A Q,k D G F,k D G M,k G Q S,k G R B,k D Q I,k D T K,k G E J,k G T F,k D E L])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N D J K,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K K O,k K L D,k B J J,k D I D,k D L S,k E D A,k A A F,k A A I,k D M B,k B Q D,k E J O,k A O G,k K L J,k B J I,k A E F,k B B I,k E I B,k F A Q,k I E D,k G T G,k J I A,k B K E,k F K O,k F L E,k K L I,k D K K,k D L E,k I S F,k B A Q,k B F L,k E A D,k B A M,k B F K,k J F O,k K L K,k B K G,k B T K,k B T L,k F B M,k F D E,k G E K,k D O A,k D R F,k I J M]), ([P L O Q,N E I L,N E F G,N A D J,N B D J,P J R S],[k A A A,k A A B,k A A J,k K K R,k D R S,k D T Q,k A A I,k K L J,k F T Q,k I S F,k D A I,k D I S,k F Q O]),
  ([P J R S,P D E F,P D J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K K O,k B J J,k D L M,k D T Q,k E D A,k A A F,k A A I,k E G F,k E I R,k E J I,k E J O,k A S L,k F B M,k E G M,k A L O,k B B I,k G F D,k B O M,k E Q B,k E T E,k F M E,k A K R,k D Q A,k I E D,k A G L,k A B O,k F Q S,k B G J,k F D L,k E D J,k F F B,k D D L,k I J O,k I K I,k I J S,k I J T,k D B O,k E E I,k A G I,k F I K,k J G I,k F E S,k D Q R,k E E Q,k K L M,k F T R,k F J A,k E F F,k I A F,k I E S,k D A L,k D I G,k F Q M]), ([P D E F,P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K K O,k K K Q,k K L L,k B J J,k D T Q,k E D A,k E F T,k A A I,k B O R,k E G F,k E B B,k E J T,k K L O,k B J I,k B S B,k A L O,k B B I,k B L A,k E Q D,k G F D,k F I Q,k E B G,k E I B,k B L L,k D Q A,k I E D,k B L E,k A B O,k F B Q,k F F S,k F D I,k J F O,k D O K,k D B M,k K K S,k E D M,k K L A,k E I D,k I R M,k F J F,k J G I,k I F B,k E F F]),
  ([P K M S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K K O,k K L L,k K L Q,k D L M,k E D A,k A A I,k E G F,k B Q D,k E F M,k E I R,k B T K,k D E L,k A L O,k E Q D,k E T F,k E Q Q,k F J T,k F K E,k A K R,k K F E,k F Q S,k F T S,k E I B,k B I E,k E E I,k B I D,k F I K,k D D Q,k D J S,k I E A,k F T O,k F F B,k D J B,k G T F,k E M L,k D A S,k A B B]), ([N D E F,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K K O,k K L R,k D T Q,k E D A,k E F S,k A E E,k B T K,k D E L,k D E O,k B S O,k E J I,k E J O,k A S L,k B S M,k F K R,k F K J,k E B J,k E E O,k D G E,k I Q L,k F K K,k G Q Q,k D J E,k E L O,k F T S]),
  ([P J R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K K O,k K L R,k K L S,k B J J,k D T Q,k E D A,k A A F,k E G F,k B S O,k E J I,k E J O,k A S L,k F B M,k E G M,k B B I,k B S M,k F M E,k D Q A,k E E O,k B G J,k F D L,k D M S,k I J S]), ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K K O,k K L R,k K L T,k B J J,k E D A,k E G F,k B S O,k E B B,k E J I,k E B G,k E I B,k B J I,k B B I,k B S M,k B K S,k B O M,k F J T,k K L J,k D K R,k D Q A,k E I G,k B L D,k D E L,k D O K,k F L S,k F D I,k F G F,k D Q M,k K K S,k F D T,k D F T,k B T L,k E K E])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.leaf rs6)) (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))))) (.node (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14)))) (.node (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17))) (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p8.1⟩
  have he9 : EvalCl fn [P F J M] := ⟨P F J M, List.Mem.head _, p8.2⟩
  have he10 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p9⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1.main
