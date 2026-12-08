import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2011 original clauses, 402
learned clauses, 13890 unit-propagation hints, max 101 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [P F J K], [P Q R S], [P K M R], [P E J M]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D E, .m3F A B D E, .m3T A B D F, .m1F A B D J, .m3T A B D J, .m2T A B E F, .m1F A B E J, .m3F A B E J,
  .m1F A B F J, .m3F A B J O, .m1T A D E F, .m3T A D E F, .m3T A D E G, .m1F A D E I, .m1F A D E J, .m3T A D F G,
  .m1F A E F I, .m3F A E J O, .m3T A F G L, .m3T A F G Q, .m3T A G I K, .m3F A J K M, .m3F A J M O, .m1F B D E F,
  .m2T B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E I, .m1F B D E J, .m3F B D E J, .m1T B D F G
]
private def sp1 : List (OrigSpec) := [
  .m2F B D F G, .m1F B D F I, .m3F B D G I, .m3F B D I M, .m2F B D J M, .m1F B D K M, .m2T B E F G, .m3F B E F I,
  .m3T B E F I, .m2T B E J M, .m3T B E J M, .m3F B E J O, .m1F B F J O, .m1F B I J M, .m1F B J K M, .m2F B J K M,
  .m3F B J K M, .m2F B J K O, .m3F B J M O, .m3F B J O Q, .m3F B J O R, .m1F D E F G, .m1T D E F G, .m2T D E F G,
  .m3F D E F G, .m3T D E F G, .m1T D E F I, .m2T D E F I, .m3T D E F I, .m1T D E F K, .m2T D E F L, .m3T D E F L
]
private def sp2 : List (OrigSpec) := [
  .m1T D E F M, .m1T D E F Q, .m3F D E G K, .m2T D E G L, .m3T D E G L, .m2T D E G O, .m3T D E G O, .m2T D E G Q,
  .m3T D E G Q, .m2T D E I L, .m3T D E I L, .m2T D E J L, .m2T D E J O, .m3F D E J Q, .m2T D E K L, .m1F D E K M,
  .m2T D E K Q, .m3T D E K Q, .m3T D E L O, .m2F D F G I, .m2T D F G L, .m3T D F G L, .m2T D F G O, .m3T D F G O,
  .m3T D F G Q, .m2T D F I K, .m3T D F I K, .m2T D F I L, .m3F D F J Q, .m1T D F K L, .m2T D F K L, .m2F D F K M
]
private def sp3 : List (OrigSpec) := [
  .m3F D F K M, .m1T D F K O, .m1T D F M Q, .m1F D G I L, .m2T D G I L, .m3T D G I L, .m1T D G K O, .m1T D G K Q,
  .m3T D G L O, .m1T D I K L, .m3T D I K L, .m2T D I K M, .m2T D J K L, .m3T D J K L, .m1F D J K M, .m3F D J K M,
  .m1F D J L M, .m3F D J L M, .m2T D J M O, .m3F D K L O, .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J,
  .m1F E F G K, .m1T E F G L, .m2T E F G L, .m3T E F G L, .m1F E F G M, .m1F E F G O, .m2T E F G O, .m3T E F G O
]
private def sp4 : List (OrigSpec) := [
  .m1T E F I K, .m3T E F I K, .m1F E F I M, .m2F E F J M, .m3F E F J M, .m2F E F J O, .m2F E F J R, .m2T E F K L,
  .m3T E F K L, .m1F E F K M, .m2F E F K M, .m3F E F K M, .m1F E F K O, .m3F E F K O, .m1F E F K R, .m2F E F M O,
  .m3F E F M O, .m2F E F Q R, .m3T E G I K, .m2T E G I L, .m3T E G I L, .m2F E G K M, .m3F E G K M, .m1F E G K O,
  .m2F E G L M, .m1F E G L O, .m1F E G L Q, .m1T E G M O, .m2T E I J K, .m3T E I J K, .m2F E I J M, .m2F E I J T
]
private def sp5 : List (OrigSpec) := [
  .m3F E I J T, .m1F E I K M, .m2F E I K M, .m3F E I K M, .m2F E I K O, .m3F E I K O, .m1F E I K Q, .m3F E I K Q,
  .m2F E I M O, .m2T E I M O, .m3T E I M O, .m2F E I M R, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m3F E J K M,
  .m3F E J K O, .m1F E J L M, .m3F E J L M, .m2F E J M O, .m3T E J M O, .m1T E J M R, .m3T E J M R, .m2T E J O R,
  .m3F E J O R, .m3F E J Q R, .m2F E K L M, .m3T E K M O, .m2T E L M O, .m3T E L M Q, .m2T E L M R, .m3T E L M R
]
private def sp6 : List (OrigSpec) := [
  .m3T E L O Q, .m3F E M O Q, .m3F E M O R, .m3F E M Q R, .m1F F G I J, .m1F F G I K, .m3F F G I K, .m1F F G I L,
  .m3F F G I L, .m1F F G I M, .m2F F G I M, .m1F F G I O, .m2F F G J M, .m1T F G K L, .m3F F G K M, .m3T F G K Q,
  .m1F F G L O, .m1T F G L O, .m2T F G L O, .m3F F G L O, .m3T F G L O, .m1F F G L Q, .m1T F G L Q, .m3T F G O R,
  .m3F F I J M, .m1F F I K M, .m2F F I K M, .m2T F I K M, .m3F F I K M, .m2F F I K O, .m3F F I K O, .m1F F I K Q
]
private def sp7 : List (OrigSpec) := [
  .m3F F I K Q, .m1F F I K R, .m2F F I K R, .m2F F I L M, .m3F F I L M, .m2T F I L Q, .m3F F I L Q, .m2F F I M O,
  .m3F F I M O, .m2T F I M Q, .m2F F I M R, .m3T F I O Q, .m2T F J K L, .m3T F J K L, .m3F F J L O, .m2F F J M O,
  .m2T F J M O, .m3T F J M O, .m1T F J M Q, .m1T F J M R, .m2F F K L M, .m2F F K L Q, .m2F F K M O, .m2T F K M O,
  .m3T F K M O, .m1T F K M Q, .m2T F K M Q, .m3T F K M Q, .m3T F K M R, .m1T F K O Q, .m3F F K O Q, .m3T F L M O
]
private def sp8 : List (OrigSpec) := [
  .m1T F L O Q, .m2F F L O Q, .m3T F L O Q, .m3T F L O S, .m2T F L Q S, .m3F F M O Q, .m3F F M O R, .m1F F M Q R,
  .m2F F M Q R, .m3F F M Q R, .m1F F O Q R, .m2T G I J K, .m3T G I J K, .m3F G I J M, .m2F G I J T, .m3F G I J T,
  .m2T G I K L, .m1T G I K M, .m2F G I K M, .m1T G I K O, .m2T G I K O, .m1T G I K Q, .m2T G I L O, .m3T G I L O,
  .m1T G I L Q, .m2T G I L Q, .m1T G I M O, .m3T G I M O, .m1T G I M Q, .m2T G I M Q, .m3T G I M Q, .m1T G I M R
]
private def sp9 : List (OrigSpec) := [
  .m2T G I M R, .m3T G I M S, .m2T G I O Q, .m3T G I O Q, .m2T G I Q S, .m2T G I R S, .m2T G J K L, .m3T G J K L,
  .m1T G J M Q, .m2F G K L M, .m1F G K L O, .m1T G K L O, .m2F G K L O, .m2T G K L O, .m3F G K M O, .m3T G K M O,
  .m2T G K M R, .m3T G K M R, .m2T G K M S, .m2F G K O Q, .m2T G K O Q, .m1T G K O R, .m3T G K O R, .m2T G L M O,
  .m3T G L M O, .m1F G L O Q, .m2T G L O Q, .m3T G L O Q, .m2T G L O S, .m3T G L O S, .m3F G M Q R, .m3F G M Q S
]
private def sp10 : List (OrigSpec) := [
  .m2F G O Q R, .m2T G Q R S, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m2T I J K M, .m1T I J K O, .m1T I J K Q,
  .m2T I J K Q, .m1T I J K R, .m1F I J M O, .m2F I J M O, .m2T I J M O, .m1T I J M Q, .m1T I J O Q, .m2F I K L O,
  .m2F I K L Q, .m1F I K M O, .m2F I K M O, .m2T I K M O, .m3F I K M O, .m3T I K M O, .m1T I K M Q, .m2T I K M Q,
  .m3T I K M Q, .m2T I K M R, .m3T I K M R, .m1T I K M S, .m2F I K M T, .m3F I K M T, .m3F I K O Q, .m2T I K O R
]
private def sp11 : List (OrigSpec) := [
  .m3T I K O R, .m3F I K Q R, .m2T I K Q S, .m1F I L O Q, .m3T I L O Q, .m3F I M O Q, .m3T I M O Q, .m1F I M O R,
  .m3F I M O R, .m3T I M O R, .m1F I M Q R, .m3F I M Q R, .m3F I M Q S, .m2F I M R S, .m3F I M R S, .m3F I O Q R,
  .m1T J K L O, .m3T J K L O, .m1F J K M O, .m2T J K M O, .m3T J K M O, .m1F J K M Q, .m1F J K M R, .m2T J K M R,
  .m3T J K M R, .m2F J K M T, .m3F J K M T, .m1F J K O R, .m3F J K O R, .m2F J K Q R, .m2F J K Q T, .m2F J K R T
]
private def sp12 : List (OrigSpec) := [
  .m2T J L M O, .m1F J M O Q, .m2F J M O Q, .m3F J M O Q, .m1F J M O R, .m2F J M O R, .m3F J M O R, .m3F J M O S,
  .m1F J M Q R, .m2F J M Q R, .m3F J M Q R, .m2F J M Q S, .m3F J M Q S, .m2F J M Q T, .m2F J M R S, .m3F J M R S,
  .m2F J M R T, .m3F J M R T, .m2F J M S T, .m1F J O Q R, .m3F J O Q R, .m1F J Q R S, .m2T J Q R T, .m2F J Q S T,
  .m2F J R S T, .m3F J R S T, .m2F K L M R, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L Q S, .m1F K M O Q
]
private def sp13 : List (OrigSpec) := [
  .m1T K M O Q, .m2T K M O Q, .m3F K M O Q, .m3T K M O Q, .m1F K M O R, .m2T K M O R, .m3F K M O R, .m2T K M O S,
  .m2T K M O T, .m3F K M O T, .m3T K M O T, .m1F K M Q R, .m2T K M Q R, .m3F K M Q R, .m1T K M Q S, .m2T K M Q S,
  .m2F K M Q T, .m2T K M R S, .m3T K M R S, .m3T K M R T, .m2F K O Q R, .m2T K O Q S, .m3F K O Q S, .m3T K O Q S,
  .m2T K Q R S, .m3T K Q R S, .m2F K Q S T, .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1F L M Q R, .m2T L M Q R
]
private def sp14 : List (OrigSpec) := [
  .m3F L M Q R, .m1F L O Q S, .m1T L O Q S, .m2T L O Q S, .m3F L O Q S, .m2T L O Q T, .m3T L O Q T, .m1T L O R S,
  .m2T L Q R S, .m3T L Q R S, .m3T L Q R T, .m2T L Q S T, .m3T L Q S T, .m1F M O Q R, .m2F M O Q R, .m2T M O Q R,
  .m3F M O Q R, .m1F M O Q S, .m3F M O Q S, .m2F M O R S, .m3F M O R S, .m2T M Q R S, .m3T M Q R S, .m1F M Q R T,
  .m3F M Q R T, .m2F M R S T, .m3F M R S T, .m1F O Q R S, .m2T O Q R S, .m3T O Q R S, .m2F O Q R T, .m3F O Q R T
]
private def sp15 : List (OrigSpec) := [
  .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m3T O Q S T, .m2F O R S T, .m3F O R S T, .m1T Q R S T, .m2F Q R S T,
  .m2T Q R S T, .m3T Q R S T, .k5 A B D F G, .k5 A B D F L, .k5 A B D F O, .k5 A B D F Q, .k5 A B D G L, .k5 A B D G O,
  .k5 A B D G Q, .k5 A B D I L, .k5 A B D K L, .k5 A B D M O, .k5 A B E F G, .k5 A B E F I, .k5 A B E F L, .k5 A B E G L,
  .k5 A B E I L, .k5 A B F G L, .k5 A B F I L, .k5 A B F K L, .k5 A B J K L, .k5 A B J M O, .k5 A D E F G, .k5 A D E F L
]
private def sp16 : List (OrigSpec) := [
  .k5 A D E G L, .k5 A D E G O, .k5 A D E G Q, .k5 A D E I L, .k5 A D E J M, .k5 A D E K L, .k5 A D E L Q, .k5 A D F G L,
  .k5 A D F K L, .k5 A D F L Q, .k5 A D G I L, .k5 A D G L O, .k5 A D I K L, .k5 A D J K L, .k5 A E F G L, .k5 A E F I K,
  .k5 A E F I L, .k5 A E F I O, .k5 A E F I Q, .k5 A E F K L, .k5 A E F L O, .k5 A E I K L, .k5 A E J K L, .k5 A F G K L,
  .k5 A F G K Q, .k5 A F G L O, .k5 A F G L Q, .k5 A F I K L, .k5 A F J K L, .k5 A F L O Q, .k5 A F Q R S, .k5 A G I K L
]
private def sp17 : List (OrigSpec) := [
  .k5 A G I L Q, .k5 A G K M R, .k5 B D F G L, .k5 B D F G M, .k5 B D F G O, .k5 B D F I L, .k5 B D F K L, .k5 B D G I L,
  .k5 B D G K L, .k5 B D G L O, .k5 B D G L Q, .k5 B D G L R, .k5 B D G L S, .k5 B D G O Q, .k5 B D I K L, .k5 B D I L O,
  .k5 B D I L Q, .k5 B D I O Q, .k5 B D L M O, .k5 B D L O Q, .k5 B E F G L, .k5 B E F G O, .k5 B E F I L, .k5 B E F I M,
  .k5 B E F I Q, .k5 B E F J K, .k5 B E F K L, .k5 B E F M Q, .k5 B E G K L, .k5 B E G L Q, .k5 B E G O Q, .k5 B E I K L
]
private def sp18 : List (OrigSpec) := [
  .k5 B E I L O, .k5 B E I L Q, .k5 B E I M R, .k5 B E I O Q, .k5 B E I O R, .k5 B E J K L, .k5 B E J M O, .k5 B F I K L,
  .k5 B F J K L, .k5 B I J K L, .k5 B J M O Q, .k5 B K M O Q, .k5 B K M O R, .k5 B K M R S, .k5 D E F G L, .k5 D E F G M,
  .k5 D E F G O, .k5 D E F G Q, .k5 D E F I K, .k5 D E F I L, .k5 D E F I M, .k5 D E F I O, .k5 D E F I Q, .k5 D E F I R,
  .k5 D E F J K, .k5 D E F K L, .k5 D E F L Q, .k5 D E F M O, .k5 D E F M Q, .k5 D E F O Q, .k5 D E F O R, .k5 D E G I L
]
private def sp19 : List (OrigSpec) := [
  .k5 D E G K L, .k5 D E G L O, .k5 D E G L Q, .k5 D E G L R, .k5 D E G M S, .k5 D E G O Q, .k5 D E G O R, .k5 D E G O S,
  .k5 D E G Q S, .k5 D E I K L, .k5 D E I L Q, .k5 D E I M O, .k5 D E I M Q, .k5 D E I M R, .k5 D E I O Q, .k5 D E I O R,
  .k5 D E J K L, .k5 D E J M O, .k5 D E K M O, .k5 D E K M Q, .k5 D E K O Q, .k5 D E K O R, .k5 D E K Q R, .k5 D E K R S,
  .k5 D E L O Q, .k5 D E L O S, .k5 D E L Q R, .k5 D E L Q S, .k5 D E M O Q, .k5 D E M R S, .k5 D F G K L, .k5 D F G K M
]
private def sp20 : List (OrigSpec) := [
  .k5 D F G L O, .k5 D F G L Q, .k5 D F G M Q, .k5 D F G M R, .k5 D F G O Q, .k5 D F G Q R, .k5 D F G Q S, .k5 D F G R S,
  .k5 D F I K L, .k5 D F I L O, .k5 D F I L Q, .k5 D F I M O, .k5 D F I M Q, .k5 D F I O Q, .k5 D F I Q S, .k5 D F J K L,
  .k5 D F K M O, .k5 D F K M R, .k5 D F K O Q, .k5 D F K O S, .k5 D F K Q S, .k5 D F K R S, .k5 D F L O Q, .k5 D F L Q S,
  .k5 D F L R S, .k5 D F O Q S, .k5 D F Q R S, .k5 D G I K L, .k5 D G I L O, .k5 D G I L Q, .k5 D G I M O, .k5 D G I M Q
]
private def sp21 : List (OrigSpec) := [
  .k5 D G I O Q, .k5 D G I Q S, .k5 D G I R S, .k5 D G K O Q, .k5 D G K R S, .k5 D G L O Q, .k5 D G L O S, .k5 D G L R S,
  .k5 D G O Q R, .k5 D G O Q S, .k5 D G O R S, .k5 D G Q R S, .k5 D I K M O, .k5 D I K M R, .k5 D I K O Q, .k5 D I K O R,
  .k5 D I L Q S, .k5 D I L R S, .k5 D I M O Q, .k5 D I M O R, .k5 D I O R S, .k5 D I Q R S, .k5 D K M R S, .k5 D L M O R,
  .k5 D L Q S T, .k5 E F G K L, .k5 E F G L O, .k5 E F G L Q, .k5 E F I K L, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O
]
private def sp22 : List (OrigSpec) := [
  .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q, .k5 E F I Q S, .k5 E F J K L, .k5 E F K M O, .k5 E F K M Q, .k5 E F K M R,
  .k5 E F K O Q, .k5 E F K R S, .k5 E F L M O, .k5 E F L Q S, .k5 E F M O Q, .k5 E F M O R, .k5 E G I J K, .k5 E G I K L,
  .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I O Q, .k5 E G I Q S, .k5 E G I R S,
  .k5 E G J K L, .k5 E G K M Q, .k5 E G K M R, .k5 E G K M T, .k5 E G O Q S, .k5 E I J K L, .k5 E I K M O, .k5 E I K M Q
]
private def sp23 : List (OrigSpec) := [
  .k5 E I K M R, .k5 E I K O Q, .k5 E I K O R, .k5 E I L Q R, .k5 E I L Q S, .k5 E I M O Q, .k5 E I M O R, .k5 E I M O T,
  .k5 E J K O R, .k5 E J M O Q, .k5 E J M O R, .k5 E J M O S, .k5 E J M O T, .k5 E J M R S, .k5 E J O Q S, .k5 E J Q R S,
  .k5 E K M O Q, .k5 E K M O R, .k5 E K M O S, .k5 E K M R S, .k5 E K O R S, .k5 E K Q R S, .k5 E L M O Q, .k5 E L M R S,
  .k5 E L O R S, .k5 E L Q R S, .k5 E L Q S T, .k5 E M O Q R, .k5 E M O S T, .k5 F G J K L, .k5 F G K M R, .k5 F G K O Q
]
private def sp24 : List (OrigSpec) := [
  .k5 F G K O S, .k5 F G K Q S, .k5 F G K Q T, .k5 F G K R S, .k5 F G L O Q, .k5 F G L O S, .k5 F G L O T, .k5 F G L Q R,
  .k5 F G L Q S, .k5 F G L Q T, .k5 F G L R S, .k5 F G O Q S, .k5 F G O Q T, .k5 F G O R S, .k5 F G Q R S, .k5 F I J K L,
  .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I K O R, .k5 F I K O S, .k5 F I L Q T, .k5 F I L R S, .k5 F I M O Q,
  .k5 F J K M R, .k5 F J O R S, .k5 F J Q R S, .k5 F J R S T, .k5 F K M O Q, .k5 F K M O R, .k5 F K M O S, .k5 F K M O T
]
private def sp25 : List (OrigSpec) := [
  .k5 F K M Q S, .k5 F K M R S, .k5 F K O R S, .k5 F K Q R S, .k5 F K R S T, .k5 F L M O R, .k5 F L M O S, .k5 F L O Q S,
  .k5 F L O Q T, .k5 F L O R S, .k5 F L O S T, .k5 F L Q R S, .k5 F L Q S T, .k5 F M O Q S, .k5 F O Q R S, .k5 F Q R S T,
  .k5 G I J K L, .k5 G I K M O, .k5 G I K M Q, .k5 G I K M R, .k5 G I K O Q, .k5 G I K O R, .k5 G I K O S, .k5 G I K O T,
  .k5 G I K Q S, .k5 G I K Q T, .k5 G I K R S, .k5 G I L M O, .k5 G I L O Q, .k5 G I L O S, .k5 G I L Q R, .k5 G I L Q S
]
private def sp26 : List (OrigSpec) := [
  .k5 G I L Q T, .k5 G I L R S, .k5 G I L S T, .k5 G I M O Q, .k5 G I M O R, .k5 G I M O T, .k5 G I M Q S, .k5 G I M R S,
  .k5 G I O Q S, .k5 G I O Q T, .k5 G I O R S, .k5 G I Q R S, .k5 G I Q S T, .k5 G I R S T, .k5 G J Q R S, .k5 G K M O Q,
  .k5 G K M O R, .k5 G K M O S, .k5 G K M R S, .k5 G K M R T, .k5 G K O Q S, .k5 G K O Q T, .k5 G K O R S, .k5 G K Q R S,
  .k5 G K R S T, .k5 G L M O R, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q S T
]
private def sp27 : List (OrigSpec) := [
  .k5 G L R S T, .k5 G M O Q R, .k5 G M O Q S, .k5 G M Q R S, .k5 G O Q R S, .k5 G O Q S T, .k5 G O R S T, .k5 G Q R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M S,
  .k5 I J K M T, .k5 I J L M O, .k5 I J O Q S, .k5 I J O R S, .k5 I J Q R S, .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R,
  .k5 I K M O S, .k5 I K M O T, .k5 I K M Q S, .k5 I K M R S, .k5 I K M R T, .k5 I K O Q S, .k5 I K O R S, .k5 I K Q R S
]
private def sp28 : List (OrigSpec) := [
  .k5 I K R S T, .k5 I L Q R S, .k5 I M O R S, .k5 I M O S T, .k5 I M Q R S, .k5 I O Q R S, .k5 I Q R S T, .k5 J Q R S T,
  .k5 K M O Q S, .k5 K M O Q T, .k5 K M O R S, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S,
  .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T,
  .k5 L M Q R S, .k5 L M Q S T, .k5 L O Q R S, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O Q R S, .k5 M Q R S T
]
private def sp29 : List (OrigSpec) := [
  .k5 O Q R S T, .k6 A B D E F J, .k6 A B D E F M, .k6 A B D E G J, .k6 A B D E I J, .k6 A B D E I M, .k6 A B D E J O, .k6 A B D E J Q,
  .k6 A B D E J R, .k6 A B D E J S, .k6 A B D E J T, .k6 A B D E K M, .k6 A B D E L M, .k6 A B D E M O, .k6 A B D F I J, .k6 A B D F J T,
  .k6 A B D G I J, .k6 A B D G K O, .k6 A B D J M O, .k6 A B E F I J, .k6 A B E F K M, .k6 A B E G I J, .k6 A B E I K M, .k6 A B E I M O,
  .k6 A B E J O Q, .k6 A B E J O R, .k6 A B E J O T, .k6 A B E J Q R, .k6 A B E J R S, .k6 A B E J R T, .k6 A B E J S T, .k6 A B E K M O
]
private def sp30 : List (OrigSpec) := [
  .k6 A B E O R S, .k6 A B E O S T, .k6 A B E R S T, .k6 A B J K M O, .k6 A B J K M T, .k6 A B J K Q R, .k6 A B J M O Q, .k6 A B J M O R,
  .k6 A B J M O T, .k6 A B J M Q R, .k6 A B J M Q S, .k6 A B J M R S, .k6 A B J M R T, .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J O S T,
  .k6 A B J Q R T, .k6 A B J Q S T, .k6 A B J R S T, .k6 A B O R S T, .k6 A D E F I J, .k6 A D E F I K, .k6 A D E F I M, .k6 A D E F J O,
  .k6 A D E F J Q, .k6 A D E F J R, .k6 A D E F J T, .k6 A D E F K M, .k6 A D E F M O, .k6 A D E I J R, .k6 A D E I J S, .k6 A D E I J T
]
private def sp31 : List (OrigSpec) := [
  .k6 A D E I M O, .k6 A D E I R S, .k6 A D E J O R, .k6 A D E J O S, .k6 A D E J O T, .k6 A D E J Q R, .k6 A D E J R S, .k6 A D E J R T,
  .k6 A D E J S T, .k6 A D F G I J, .k6 A D F I J O, .k6 A D F I J Q, .k6 A D F I J R, .k6 A D F I J S, .k6 A D F I J T, .k6 A D F I M O,
  .k6 A D F J O R, .k6 A D F J O T, .k6 A D F J R T, .k6 A D F M O R, .k6 A D F M Q R, .k6 A D F M R T, .k6 A D I K M O, .k6 A D I M Q R,
  .k6 A D I M R S, .k6 A D J K M O, .k6 A D J M Q R, .k6 A E F G I J, .k6 A E F J R T, .k6 A E F K M O, .k6 A E F K M Q, .k6 A E F K M T
]
private def sp32 : List (OrigSpec) := [
  .k6 A E F K O Q, .k6 A E J Q R T, .k6 A E J R S T, .k6 A E O R S T, .k6 A F G I J M, .k6 A F G I J T, .k6 A F J O Q R, .k6 A F J Q R T,
  .k6 A F J Q S T, .k6 A F J R S T, .k6 A G I J R S, .k6 A J K M O T, .k6 A J K Q R T, .k6 A J M O Q R, .k6 A J M O R S, .k6 A J M O R T,
  .k6 A J M O S T, .k6 A J M Q R T, .k6 A J M Q S T, .k6 A J M R S T, .k6 A J O Q R T, .k6 A J O Q S T, .k6 A J O R S T, .k6 A M O R S T,
  .k6 B D E F G I, .k6 B D E F I J, .k6 B D E F J M, .k6 B D E F J O, .k6 B D E F J Q, .k6 B D E F J R, .k6 B D E F J S, .k6 B D E F J T
]
private def sp33 : List (OrigSpec) := [
  .k6 B D E F K M, .k6 B D E F L M, .k6 B D E F L O, .k6 B D E F M O, .k6 B D E F O Q, .k6 B D E G I J, .k6 B D E G J Q, .k6 B D E G J T,
  .k6 B D E I J T, .k6 B D E I K M, .k6 B D E I M O, .k6 B D E J L O, .k6 B D E J O R, .k6 B D E J O T, .k6 B D E J Q R, .k6 B D E J Q T,
  .k6 B D E J R S, .k6 B D E J R T, .k6 B D E J S T, .k6 B D E K M O, .k6 B D E K M Q, .k6 B D E K M T, .k6 B D E M O R, .k6 B D E M O T,
  .k6 B D E M R S, .k6 B D E O S T, .k6 B D E Q R T, .k6 B D F G I J, .k6 B D F I J O, .k6 B D F I J Q, .k6 B D F I J R, .k6 B D F I J T
]
private def sp34 : List (OrigSpec) := [
  .k6 B D F I K M, .k6 B D F I L M, .k6 B D F I M O, .k6 B D F I M T, .k6 B D F J M O, .k6 B D F J M T, .k6 B D F J O Q, .k6 B D F J O R,
  .k6 B D F J O T, .k6 B D F J Q R, .k6 B D F J R S, .k6 B D F J R T, .k6 B D F K M O, .k6 B D F K M Q, .k6 B D F K M T, .k6 B D F K O Q,
  .k6 B D F M R S, .k6 B D F Q R T, .k6 B D G I J Q, .k6 B D G I J R, .k6 B D G I J T, .k6 B D I K M O, .k6 B D I K M T, .k6 B D I K Q R,
  .k6 B D I K R S, .k6 B D I M O R, .k6 B D I M O T, .k6 B D I M Q R, .k6 B D I M R T, .k6 B D J K M O, .k6 B D J K M T, .k6 B D J M O T
]
private def sp35 : List (OrigSpec) := [
  .k6 B D J Q R T, .k6 B D K M O S, .k6 B D K O S T, .k6 B E F G I J, .k6 B E F I K M, .k6 B E F I M O, .k6 B E F K M O, .k6 B E F K M Q,
  .k6 B E F K M T, .k6 B E F M O R, .k6 B E G L Q R, .k6 B E I K O Q, .k6 B E I K O R, .k6 B E I K Q R, .k6 B E I K R S, .k6 B F I K R S,
  .k6 B F O Q S T, .k6 B F O R S T, .k6 B I M Q S T, .k6 B I M R S T, .k6 B J K M O T, .k6 B J K M Q S, .k6 B J K Q R T, .k6 B J K Q S T,
  .k6 B J K R S T, .k6 B J M O Q R, .k6 B J M O Q T, .k6 B J M O R S, .k6 B J M O R T, .k6 B J M O S T, .k6 B J M Q R T, .k6 B J M Q S T
]
private def sp36 : List (OrigSpec) := [
  .k6 B J M R S T, .k6 B J O Q R T, .k6 B J O Q S T, .k6 B J O R S T, .k6 B K M Q S T, .k6 B K O Q S T, .k6 B M O Q R T, .k6 B M O R S T,
  .k6 D E F I M O, .k6 D F G I J Q, .k6 D F G I J R, .k6 D F G I J T, .k6 D G I K M T, .k6 D G L O Q T, .k6 D J K M O T, .k6 D J M O Q R,
  .k6 D J M R S T, .k6 D K O Q S T, .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T,
  .k6 E F G I K M, .k6 E F G I M O, .k6 E F G I Q R, .k6 E F G K M O, .k6 E F G K M T, .k6 E F G L O Q, .k6 E F I K M O, .k6 E F I K M Q
]
private def sp37 : List (OrigSpec) := [
  .k6 E F I K M T, .k6 E F I K O Q, .k6 E F I M O Q, .k6 E F I M O R, .k6 E F I Q R T, .k6 E F K M O S, .k6 E F K M O T, .k6 E F K O Q R,
  .k6 E F K Q R T, .k6 E F K Q S T, .k6 E F M O Q R, .k6 E F M O R T, .k6 E F M O S T, .k6 E F M Q R T, .k6 E F M R S T, .k6 E F O Q S T,
  .k6 E G K Q S T, .k6 E G M O Q R, .k6 E I K O Q R, .k6 E I K O Q T, .k6 E I K O R T, .k6 E I M R S T, .k6 E J O R S T, .k6 E M O R S T,
  .k6 F G I J M O, .k6 F G I J O Q, .k6 F G I J Q R, .k6 F G I K M O, .k6 F G I M R S, .k6 F G I M S T, .k6 F G I Q R T, .k6 F G L O Q R
]
private def sp38 : List (OrigSpec) := [
  .k6 F G L O Q T, .k6 F G L Q S T, .k6 F G M R S T, .k6 F I K M O Q, .k6 F I K O R T, .k6 F I M R S T, .k6 F K L Q S T, .k6 F M O R S T,
  .k6 I K M O Q R, .k6 I K M Q S T, .k6 I K O Q S T, .k6 I L O Q R T, .k6 J K M O Q S, .k6 J K M O S T, .k6 J K M Q S T, .k6 J K O Q R T,
  .k6 J K O Q S T, .k6 J K O R S T, .k6 J M O Q R T, .k6 J M O Q S T, .k6 J M O R S T, .k6 K L M R S T, .k6 K L O Q R T, .k6 K L O Q S T,
  .j44 A G B F D E, .j44 A G E F B D, .j44 A I B D F G, .j44 A I B E D F, .j44 A I B E D G, .j44 A I B F D E, .j44 A I E F B D, .j44 A J B D G I
]
private def sp39 : List (OrigSpec) := [
  .j35 A J B B D E, .j35 A J B D E F, .j35 A J B D E I, .j35 A J B E F I, .j35 A J B F G I, .j35 A J D F G I, .j35 A J E F G I, .j44 A K B D G I,
  .j35 A K E B D I, .j35 A K J B D E, .j35 A K J B D G, .j35 A K J B D I, .j35 A K J D F I, .j44 A L E I B D, .j44 A L J K B D, .j44 A M D E G I,
  .j35 A M J B D E, .j35 A M J B D I, .j35 A M J B D L, .j35 A M J B E F, .j35 A M J B E K, .j35 A M J B F K, .j35 A M J D E F, .j35 A M J D E I,
  .j35 A M J D F I, .j35 A M J D F K, .j35 A M J E F K, .j35 A M J E I K, .j44 A O B F D G, .j44 A O E I D F, .j35 A O B D E J, .j35 A O B D F M
]
private def sp40 : List (OrigSpec) := [
  .j35 A O J B D E, .j35 A O J B E M, .j35 A O J B F M, .j35 A O J D E I, .j35 A O J D I M, .j35 A O J E F K, .j35 A O J E F M, .j35 A O J E I M,
  .j35 A O J E K M, .j35 A O M B J K, .j44 B I E F D G, .j35 B J D D E F, .j35 B J D D E I, .j35 B J E D F I, .j35 B K E D F I, .j35 B K F D G I,
  .j35 B K J D E F, .j35 B K J D E G, .j35 B K J D E I, .j35 B K J D F I, .j35 B K J D G I, .j35 B K J F G I, .j44 B L J K D E, .j44 B L J K D F,
  .j44 B L J K D G, .j44 B L J K F G, .j44 B M E J D F, .j44 B M E J J K, .j35 B M E D F I, .j35 B M J D E F, .j35 B M J D E G, .j35 B M J D E I
]
private def sp41 : List (OrigSpec) := [
  .j35 B M J D E K, .j35 B M J D E L, .j35 B M J D F I, .j35 B M J D F K, .j35 B M J D F L, .j35 B M J D G I, .j35 B M J D G K, .j35 B M J D I K,
  .j35 B M J D J K, .j35 B M J D J L, .j35 B M J E F K, .j35 B M J E G K, .j35 B M J E I K, .j35 B M J F G I, .j35 B M J F I K, .j44 B O E I D G,
  .j44 B O E K D G, .j44 B O E K D I, .j44 B O F I D G, .j44 B O F K D G, .j44 B O F K D I, .j44 B O J M D E, .j44 B O J M D F, .j44 B O J M D G,
  .j44 B O J M I J, .j35 B O E D F J, .j35 B O J D E F, .j35 B O J D E I, .j35 B O J D E J, .j35 B O J D E L, .j35 B O J D F I, .j35 B O J D F M
]
private def sp42 : List (OrigSpec) := [
  .j35 B O J D I M, .j35 B O J D K M, .j35 B O J E I M, .j35 B O J F K M, .j35 B O M D E F, .j35 B O M D E L, .j35 B O M D F I, .j44 B Q F K D I,
  .j44 B Q F M D G, .j35 B Q J D E L, .j35 B Q J D K O, .j35 B R E D F J, .j35 B R J D E I, .j35 B R J D F M, .j35 B R J D F O, .j35 B R J D I O,
  .j35 B R J D M O, .j35 B R J D M Q, .j35 B R J F O Q, .j35 B R O D E J, .j35 B R O D F J, .j35 B R O D F M, .j35 B R O D I M, .j35 B R O J M Q,
  .j44 D I E F F G, .j35 D J E F G I, .j44 D K E F G I, .j35 D K J F G I, .j44 D L E I F G, .j44 D L E K F G, .j44 D L J K F G, .j44 D L J K F I
]
private def sp43 : List (OrigSpec) := [
  .j44 D M E F G I, .j44 D M E F G L, .j44 D M E I F K, .j44 D M E J F K, .j44 D M E J F L, .j44 D M E J I L, .j35 D M J F G K, .j35 D M J F G L,
  .j44 D O E F G L, .j44 D O E G F L, .j44 D O E I F G, .j44 D O E I F L, .j44 D O E K F G, .j44 D O E K F L, .j44 D O E K G L, .j44 D O E M F G,
  .j44 D O E M F L, .j44 D O E M G I, .j44 D O E M G K, .j44 D O E M G L, .j44 D O E M I K, .j44 D O E M I L, .j44 D O F K G I, .j44 D O F K G L,
  .j44 D O F M G L, .j44 D O G K F L, .j44 D O I K F L, .j44 D O I K G L, .j44 D O I M F L, .j44 D O I M G L, .j44 D O J M F L, .j44 D O J M G L
]
private def sp44 : List (OrigSpec) := [
  .j44 D Q E G F L, .j44 D Q E I G L, .j44 D Q E I G O, .j44 D Q E K G L, .j44 D Q E K G O, .j44 D Q E L F O, .j44 D Q E M F K, .j44 D Q E M G K,
  .j44 D Q E M G L, .j44 D Q E O G K, .j44 D Q F I G L, .j44 D Q F I G O, .j44 D Q F K G I, .j44 D Q F K G L, .j44 D Q F K G O, .j44 D Q F K I L,
  .j44 D Q F M G I, .j44 D Q F M G L, .j44 D Q F O G L, .j44 D Q I K F L, .j44 D Q I K F O, .j44 D Q I M F K, .j44 D Q I M F L, .j44 D Q I O F L,
  .j44 D Q J K F L, .j44 D Q K M F L, .j44 D Q M O F L, .j44 D Q M O G L, .j35 D Q J F L O, .j44 D R E F L Q, .j44 D R E I F Q, .j44 D R E M F K
]
private def sp45 : List (OrigSpec) := [
  .j44 D R E M G L, .j44 D R E M G O, .j44 D R E M I K, .j44 D R E M I L, .j44 D R E M I O, .j44 D R E M L O, .j44 D R E O G K, .j44 D R E O G Q,
  .j44 D R E O I K, .j44 D R F I G Q, .j44 D R F K G L, .j44 D R F K G Q, .j44 D R F L G Q, .j44 D R G K F Q, .j44 D R I K F Q, .j44 D R I K G Q,
  .j44 D R K M F Q, .j44 D R K M G Q, .j44 D R K O G Q, .j44 D S G K K O, .j35 E K J F G I, .j44 E L J K F G, .j44 E L J K F I, .j44 E M F I G K,
  .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F G L, .j35 E M J F I K, .j35 E M J F I L, .j35 E M J F K L, .j35 E M J G I J, .j35 E M J G I K
]
private def sp46 : List (OrigSpec) := [
  .j35 E M J G K L, .j44 E O F M G I, .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M I L, .j44 E O I K F G, .j44 E O I K G L, .j44 E O I M F G,
  .j44 E O I M F K, .j44 E O I M F L, .j44 E O I M G K, .j44 E O I M G L, .j44 E O J K G L, .j44 E O J M F G, .j44 E O J M F I, .j44 E O J M F K,
  .j44 E O J M F L, .j44 E O J M G I, .j44 E O J M G K, .j44 E O J M G L, .j44 E O J M I J, .j44 E O J M I K, .j44 E O J M I L, .j44 E O J M K L,
  .j44 E O K M F G, .j44 E O K M F L, .j44 E O K M F M, .j44 E O K M G I, .j44 E O K M G L, .j35 E O F G K M, .j35 E O I F G M, .j35 E O J F G I
]
private def sp47 : List (OrigSpec) := [
  .j35 E O J F G K, .j35 E O J F G M, .j35 E O J F I M, .j35 E O J F J M, .j35 E O J F K M, .j35 E O J G I M, .j35 E O J G K M, .j35 E O J I K M,
  .j44 E Q F I G L, .j44 E Q F I G O, .j44 E Q F I L O, .j44 E Q F K G L, .j44 E Q F K G O, .j44 E Q F M G I, .j44 E Q F M G K, .j44 E Q F M G L,
  .j44 E Q F M G O, .j44 E Q F M L O, .j44 E Q F O G K, .j44 E Q F O G L, .j44 E Q I K F G, .j44 E Q I K F L, .j44 E Q I M F G, .j44 E Q I M F L,
  .j44 E Q I M G L, .j44 E Q I O F K, .j44 E Q J K G L, .j44 E Q J M F G, .j44 E Q J M F K, .j44 E Q J M F L, .j44 E Q J M G I, .j44 E Q J M G K
]
private def sp48 : List (OrigSpec) := [
  .j44 E Q J M G L, .j44 E Q J M G O, .j44 E Q J M L O, .j44 E Q J O F K, .j44 E Q J O F L, .j44 E Q J O G K, .j44 E Q J O I K, .j44 E Q J O I L,
  .j44 E Q K M F G, .j44 E Q K M G L, .j44 E Q K M G O, .j44 E Q M O G L, .j44 E Q M O I K, .j35 E Q J F G I, .j35 E Q J F G K, .j35 E Q J F G O,
  .j35 E Q J F K M, .j35 E Q J F K O, .j35 E Q J F L O, .j35 E Q J F M O, .j35 E Q J G I K, .j35 E Q J G K M, .j35 E Q J G K O, .j35 E Q J G L O,
  .j35 E Q J I K M, .j35 E Q J I K O, .j35 E Q J I M O, .j44 E R F M G I, .j44 E R F M G K, .j44 E R F M G L, .j44 E R F M G O, .j44 E R F M G Q
]
private def sp49 : List (OrigSpec) := [
  .j44 E R F M I L, .j44 E R F M I O, .j44 E R F M I Q, .j44 E R F M K Q, .j44 E R F M L O, .j44 E R F M L Q, .j44 E R F O G K, .j44 E R F O I K,
  .j44 E R G M M Q, .j44 E R I K G Q, .j44 E R I M F G, .j44 E R I M F L, .j44 E R I M G L, .j44 E R I M G Q, .j44 E R I M L Q, .j44 E R I O F K,
  .j44 E R I O G K, .j44 E R J M F G, .j44 E R J M F L, .j44 E R J M G I, .j44 E R J M G L, .j44 E R J M G O, .j44 E R J M G Q, .j44 E R J M I L,
  .j44 E R J M L O, .j44 E R J M L Q, .j44 E R J O F G, .j44 E R J O F K, .j44 E R J O G K, .j44 E R J O G L, .j44 E R J O I L, .j44 E R K M G Q
]
private def sp50 : List (OrigSpec) := [
  .j44 E R K M I L, .j44 E R K M L Q, .j35 E R I F K O, .j35 E R I F M O, .j35 E R J F G I, .j35 E R J F G J, .j35 E R J F G Q, .j35 E R J F I Q,
  .j35 E R J F J Q, .j35 E R J F K O, .j35 E R J F K Q, .j35 E R J F L Q, .j35 E R J F M O, .j35 E R J F M Q, .j35 E R J F O Q, .j35 E R J G I J,
  .j35 E R J G I O, .j35 E R J G K O, .j35 E R J G K Q, .j35 E R J G L Q, .j35 E R J G O Q, .j35 E R J I K O, .j35 E R J I K Q, .j35 E R J I L O,
  .j35 E R J I L Q, .j35 E R J I M O, .j35 E R J I M Q, .j35 E R J I O Q, .j35 E R J K O Q, .j35 E R J M O Q, .j35 E R M I O Q, .j35 E R O F K Q
]
private def sp51 : List (OrigSpec) := [
  .j35 E R O F M Q, .j35 E R Q F K O, .j35 E R Q F M O, .j44 E S J R G I, .j44 E S J R G K, .j35 E S J F K R, .j35 E S J F M R, .j35 E S J G K M,
  .j35 E S J G K O, .j35 E S J G K R, .j35 E S J G L O, .j35 E S J G O R, .j35 E S J I K R, .j35 E S J I M R, .j35 E S J M O R, .j35 E S O F J R,
  .j35 E S O F K R, .j35 E S R F M Q, .j44 E T J M I J, .j35 E T J F I J, .j35 E T J F J R, .j35 E T J F K M, .j35 E T J F M O, .j35 E T J F M R,
  .j35 E T J G I J, .j35 E T J G Q R, .j35 E T J I K M, .j35 E T J I M O, .j35 E T J I M R, .j35 E T J I M S, .j35 E T J I O R, .j35 E T J I Q R
]
private def sp52 : List (OrigSpec) := [
  .j35 E T J K M O, .j35 E T J K Q R, .j35 E T J K Q S, .j35 E T J M O R, .j35 E T J M Q R, .j35 E T J M Q S, .j35 E T J M R S, .j35 E T J O Q S,
  .j35 E T J O R S, .j44 F L J K G I, .j44 F L J K I K, .j44 F M J K G I, .j44 F M J K I K, .j35 F M J G I J, .j35 F M J G I K, .j44 F O I K G L,
  .j44 F O I M G K, .j44 F O I M G L, .j44 F O J K G L, .j44 F O J K I L, .j44 F O J M G I, .j44 F O J M G L, .j44 F O J M I K, .j44 F O J M I L,
  .j44 F O J M K L, .j44 F O K M G I, .j44 F O K M G L, .j44 F O K M I M, .j44 F O L M G L, .j35 F O J G I J, .j35 F O J G I K, .j35 F O J G I M
]
private def sp53 : List (OrigSpec) := [
  .j35 F O J G K M, .j35 F O J I K M, .j35 F O M G I J, .j35 F O M G I L, .j35 F O M I K M, .j44 F Q I K G L, .j44 F Q I K G O, .j44 F Q I M G L,
  .j44 F Q I M G O, .j44 F Q I O G L, .j44 F Q J K G I, .j44 F Q J K G O, .j44 F Q J K I L, .j44 F Q J M G I, .j44 F Q J M G L, .j44 F Q J M G O,
  .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M L O, .j44 F Q J O G I, .j44 F Q J O G L, .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q K M G I,
  .j44 F Q K M G L, .j44 F Q K M G O, .j44 F Q K O G L, .j44 F Q M O G I, .j44 F Q M O G K, .j44 F Q M O G L, .j44 F Q M O I J, .j44 F Q M O I L
]
private def sp54 : List (OrigSpec) := [
  .j44 F Q M O K L, .j35 F Q J G I K, .j35 F Q J G K M, .j35 F Q J G L O, .j35 F Q J I K M, .j35 F Q J I K O, .j35 F Q J I L O, .j35 F Q M G I O,
  .j35 F Q M G L O, .j35 F Q M I L O, .j44 F R I K G O, .j44 F R I K G Q, .j44 F R I M G O, .j44 F R I M G Q, .j44 F R I M L O, .j44 F R I M L Q,
  .j44 F R I O O Q, .j44 F R J M G I, .j44 F R J M G L, .j44 F R J M G O, .j44 F R J M G Q, .j44 F R J M I K, .j44 F R J M I L, .j44 F R J M I O,
  .j44 F R J M I Q, .j44 F R J M K L, .j44 F R J M L Q, .j44 F R J M M O, .j44 F R J O I K, .j44 F R J O I L, .j44 F R J O I M, .j44 F R K M G I
]
private def sp55 : List (OrigSpec) := [
  .j44 F R K M G O, .j44 F R K M G Q, .j44 F R K M I L, .j44 F R K M I Q, .j44 F R K M L Q, .j44 F R K M M O, .j44 F R K M M Q, .j44 F R M O G L,
  .j44 F R M O I Q, .j44 F R M O O Q, .j35 F R J G I J, .j35 F R J G I Q, .j35 F R J G K O, .j35 F R J G L Q, .j35 F R J G O Q, .j35 F R J I K O,
  .j35 F R J I K Q, .j35 F R J I L O, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I M Q, .j35 F R J I O Q, .j35 F R J K O Q, .j35 F R J M O Q,
  .j35 F R M G L O, .j35 F R M G L Q, .j35 F R M I K O, .j35 F R M I K Q, .j35 F R M I L O, .j35 F R M I L Q, .j35 F R O I L Q, .j44 F S J O I L
]
private def sp56 : List (OrigSpec) := [
  .j44 F S J O I R, .j44 F S J O L R, .j44 F S J R I L, .j44 F S J R M Q, .j44 F S K R I Q, .j44 F S L Q K L, .j44 F S M O I L, .j44 F S M Q G L,
  .j44 F S M Q I L, .j44 F S M R I L, .j44 F S O Q I L, .j44 F S O R I L, .j44 F S Q R G O, .j44 F S Q R I L, .j35 F S J G M R, .j35 F S J I K M,
  .j35 F S J I K R, .j35 F S J I M O, .j35 F S J I M R, .j35 F S J K M Q, .j35 F S J L M Q, .j35 F S J M O R, .j44 F T K M Q R, .j44 F T M O Q R,
  .j44 F T Q S O Q, .j35 F T J G I J, .j35 F T J G K M, .j35 F T J G K S, .j35 F T J G Q S, .j35 F T J I K M, .j35 F T J I M O, .j35 F T J I M R
]
private def sp57 : List (OrigSpec) := [
  .j35 F T J I O R, .j35 F T J I Q R, .j35 F T J K M O, .j35 F T J K Q R, .j35 F T J K Q S, .j35 F T J M O R, .j35 F T J M O S, .j35 F T J M Q R,
  .j35 F T J M Q S, .j35 F T J M R S, .j35 F T J O Q R, .j35 F T J O Q S, .j35 F T J O R S, .j44 G O I K K L, .j44 G O I M K L, .j44 G Q I K L O,
  .j44 G Q I M K L, .j44 G Q I M L O, .j44 G Q K M L O, .j44 G R I M L O, .j44 G R I M L Q, .j44 G R I M M Q, .j44 G R I M O Q, .j44 G R I O O Q,
  .j44 G R J M O Q, .j44 G R K M L Q, .j44 G R K M O Q, .j44 G R K O L Q, .j35 G R I K L Q, .j44 G S I Q L O, .j44 G S K Q L O, .j44 G S L O L Q
]
private def sp58 : List (OrigSpec) := [
  .j44 G S Q R M Q, .j44 G T J R Q S, .j44 G T K M Q R, .j44 G T K M Q S, .j44 G T K M R S, .j44 G T L O I J, .j44 G T M O Q R, .j44 G T M O Q S,
  .j44 G T M O R S, .j44 G T O Q I J, .j44 G T O R I J, .j44 G T O S I J, .j44 G T Q R I J, .j35 G T J M R S, .j44 I Q J K L O, .j44 I Q J M L O,
  .j44 I Q J O M O, .j44 I Q K M L O, .j44 I Q M O K M, .j35 I Q M K M O, .j44 I R J M K Q, .j44 I R J M L O, .j44 I R J M L Q, .j44 I R J M O Q,
  .j44 I R J O K Q, .j44 I R J O L Q, .j44 I R J O M O, .j44 I R J O M Q, .j44 I R K M L O, .j44 I R K M L Q, .j44 I R K M M Q, .j44 I R K M O Q
]
private def sp59 : List (OrigSpec) := [
  .j44 I R K O L Q, .j44 I R M O O Q, .j35 I R J K O Q, .j35 I R J L O Q, .j35 I R J M O Q, .j35 I R M K O Q, .j44 I S J M M R, .j44 I S J O K R,
  .j44 I S J O M R, .j44 I S J R K M, .j44 I S J R K O, .j44 I S J R K Q, .j44 I S J R L O, .j44 I S J R M Q, .j44 I S K O L R, .j44 I S M R K O,
  .j44 I S Q R L O, .j44 I S Q R M Q, .j35 I S J K M O, .j35 I S J M O R, .j44 I T J M Q S, .j44 I T J O K M, .j44 I T J O M S, .j44 I T J O Q R,
  .j44 I T J O R S, .j44 I T J R K M, .j44 I T J R K Q, .j44 I T J R M O, .j44 I T J R M Q, .j44 I T J R Q S, .j44 I T J S M R, .j44 I T K M Q R
]
private def sp60 : List (OrigSpec) := [
  .j44 I T K M Q S, .j44 I T K M R S, .j44 I T M O Q R, .j44 I T M O Q S, .j44 I T M O R S, .j44 I T Q R K M, .j35 I T J K M O, .j35 I T J K O R,
  .j35 I T J K Q R, .j35 I T J K Q S, .j35 I T J L O R, .j35 I T J L O S, .j35 I T J L Q R, .j35 I T J L Q S, .j35 I T J M O R, .j35 I T J M O S,
  .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O Q R, .j35 I T J O Q S, .j35 I T J O R S, .j35 J R M K O Q, .j35 J R O M O Q,
  .j44 J S Q R K O, .j44 J S Q R M O, .j44 J S Q R O R, .j35 J S R M O Q, .j44 J T Q R K M, .j44 J T Q R O S, .j35 J T O K Q R, .j35 J T O K Q S
]
private def sp61 : List (OrigSpec) := [
  .j35 J T O M Q R, .j35 J T O M Q S, .j35 J T O M R S, .j35 J T Q M O R, .j35 J T R K O S, .j35 J T R M Q S, .j35 J T R M R S, .j35 J T R O Q S,
  .j35 J T R O R S, .j35 J T S K O Q, .j35 J T S M O Q, .j35 J T S M O R, .j44 K Q M O L O, .j44 K R M O L Q, .j35 K R M L O Q, .j44 K S M O L Q,
  .j44 K S M Q L O, .j44 K S M R L O, .j44 K S M R L Q, .j44 K S M R O Q, .j44 K S O R L Q, .j44 K S Q R L O, .j44 K S Q R L Q, .j44 K S Q R O Q,
  .j44 K T M O Q R, .j44 K T M O Q S, .j44 K T M O R S, .j44 K T M Q O S, .j44 K T M R L S, .j44 K T M R O Q, .j44 K T M R Q S, .j44 K T O R L Q
]
private def sp62 : List (OrigSpec) := [
  .j44 K T O R L S, .j44 K T O R Q S, .j44 K T Q R L O, .j44 K T Q R L S, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T R S L Q, .j44 K T R S O Q,
  .j35 K T M L O Q, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M M Q R, .j35 K T M O Q R, .j35 K T M O Q S,
  .j35 K T M O R S, .j35 K T R L Q S, .j44 L T M O Q R, .j44 L T M O Q S, .j44 L T M O R S, .j44 L T Q R O Q, .j44 L T Q S O Q, .j44 M T Q R O S,
  .j44 M T Q R R S, .j35 M T R O Q S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.leaf sp34))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38)))) (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54)))) (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))) (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.leaf sp62))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P E F I,N D F I,P L Q R,P K M T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B F T,k A A F,k I L G,k B F S,k E F J,k D L F,k G Q K,k F M Q,k D L I,k J I L]), ([N E F I,P L Q R,P D F I,P K M T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A F J,k B F T,k A A F,k I L G,k A F K,k B F S,k E F J,k A D G,k D Q K,k F F R,k F F Q,k D Q M,k J I L]),
  ([P I J T,P E F I,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E B O,k E E Q,k E D F,k F F O,k I J T,k F L J,k A O O,k B T I,k D J Q,k E O I]), ([N I L Q,N F I Q,N L O Q,N J M O,N D E G,P Q R T,N D E F,N G I Q,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A T B,k B D G,k D J I,k D S T,k D S L,k E J I,k E D F,k D I I,k D I S,k E O A,k G B K,k J R I,k A O O,k G R Q,k G R T,k F I M,k D M D,k E B A,k G I M,k G Q B,k B T I,k D A M,k G D E,k F S S,k E R A]),
  ([N I J T,N D E F,N J M O,N K M O,P Q R T,N B M O,N F I O,N L O Q,N D E G,N G I O,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k D I B,k B T E,k J M B,k E J L,k B F T,k D S L,k E E Q,k I L G,k B S K,k E M I,k D J R,k A O O,k B F S,k E F K,k J M A,k I R Q,k J F E,k G S D,k A T J,k B D T,k J S M,k J L K,k E A G,k E E J,k E I M,k A Q Q,k B A Q,k I O G,k G G B,k G R Q,k D G M,k A F M,k G Q A,k G R L,k E E R,k D L A,k G Q J,k F F J,k B T J,k E O A,k E O I,k D J G,k G S B,k I K I,k E B S,k J R M]), ([P E F I,N J M O,N K M O,P Q R T,N B M O,N L O Q,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B F T,k E B O,k E E Q,k A K A,k E M I,k G R M,k B F S,k F D G,k F E B,k G R R,k J S O,k J S L,k D L F,k D L L,k G Q J,k J I O]),
  ([N D E F,N J M O,P I L O,N F M O,N E F I],[k A A O,k D I J,k D G T,k A K T,k I M E]), ([N K M T,N F J M,N I K O,P I Q R,P Q R T,P O Q R],[k A A G,k J K O,k J R M,k I L M,k E F A]),
  ([P M O R,N K M O,P Q R T,N L O Q,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k F L E,k F R E,k F S A,k E J L,k B F T,k E E Q,k D R A,k I L G,k E M I,k J S Q,k B F S,k E F K,k D Q K,k J S R,k A D G,k E M R,k F D I,k F D O,k G G A,k I M A,k I M D,k I M E,k J D G,k J E I,k D Q M,k J L T,k J L K,k B D T,k D M Q,k D Q S,k D S B,k E I M,k E G J,k G G D,k F E B,k G T T,k J D R,k J S S,k D A Q,k G L I,k J D L,k F S R,k B T M,k E E R,k E R A,k G D A]), ([P D E F,N M O Q,P M O S,P O S T,N A J M,P A D E],[k A A B,k A A K,k G A D,k D R A,k D R K,k E S I,k J E D]),
  ([P M O S,N L O Q,P Q R T,P O S T,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B R T,k B F T,k E E Q,k E J I,k A A F,k A T L,k E D F,k B S B,k E J R,k A T K,k F R L,k B S D,k A O S,k J S T,k A O K,k B R L,k D T I,k D T R,k E D L,k J O L,k F B Q,k F K L,k E I M,k G D Q,k D B B,k J T A,k D I G,k A L G,k G A I,k F O K,k I Q L,k D B M,k F M E,k G Q F,k J L O,k E F T]), ([N K M O,P F L Q,N I M Q,P I M O,P K M T,P E F G,P E F K,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A O,k B O I,k D T S,k E D M,k E G R,k E E Q,k E J I,k F M G,k A O M,k I K B,k F M K,k J E Q,k D J Q,k D D E,k D K M,k E O I,k F F J,k F S I,k B T J,k F I I,k G M D]),
  ([N L Q R,P K M T,N I J T,P Q R T,P A D E,N F M O,N F O Q,N I M Q,N M O S,N M O Q,N K M Q,N D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E J M,k B F T,k D S L,k E E Q,k E J I,k I Q J,k E E J,k E I M,k A O O,k B F S,k I M S,k I Q Q,k E G J,k I Q L,k D J Q,k D I G,k J K E,k D G M,k E T A,k G Q A,k G Q F,k E E S,k E F T,k J T D,k B A D,k G T E,k J L D,k B A L,k D D B,k D J G,k J D E,k E D T,k A B L,k E O A,k E S Q,k D M I,k J L F,k F A D,k I A D,k G L T,k A I F,k B T J,k F F J]), ([P K M T,P A D E,N I J T,N M O R,P Q R T,N K M Q,N F M O,N F O Q,N I M Q,N M O S,N M O Q,N D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J T E,k E J M,k E J I,k I Q J,k A A F,k A O O,k J O L,k E G J,k J R S,k D J Q,k I T F,k F B J,k F K A,k F L M,k J L D,k D I D,k E B Q,k E E S,k J S J,k G I J,k G B T,k B T I,k E O I,k F T G,k I K Q,k D J T]),
  ([P K M O,P E F G,N I J T,P Q R T,N K M T,N F O Q,N E J O,P I K M,P E G K,N F M O],[k A A L,k G T E,k G T D,k B A D,k J F S,k B A L,k E B M,k E D T,k I A A,k J L F]), ([N A B D,P I M O,P Q R T,P O Q R,N E J O,P F L Q,N I M Q,N D E L,P A F G,N B D F],[k A A A,k A A B,k A A G,k B T J,k E E Q,k F S I,k A F M,k G M D,k F T A,k I B A,k G F Q,k E R L])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N K M T,N F O Q,N I M Q,P O Q R,N M O S,N I J T,P Q R T,P E G K,N F M O,N M O Q,N D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E J Q,k B F T,k D S L,k E B O,k E E Q,k E J F,k E J I,k I Q J,k A O O,k B F S,k I Q M,k I M S,k G Q Q,k J R I,k E G J,k D J Q,k E K A,k E A G,k E E J,k E I M,k J K E,k J K O,k I Q L,k F E L,k D G M,k G Q F,k J T G,k E F T,k D T Q,k E G O,k G Q G,k D D E,k D K M,k F T A,k F F J,k E R Q,k G G G,k J T I,k E O A,k E O I,k E O J,k D J G,k D J K,k I K O,k I K J,k A O D,k J Q F,k D K D]), ([N F M O,N I J T,N D E F,N K M Q,N M O R,P Q R T,N I M Q,N M O S,N M O Q,P O Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k I T G,k E J M,k B F T,k E E Q,k I Q J,k I L G,k A O O,k B F S,k E G J,k A O L,k B B Q,k I T F,k A O K,k D I D,k A K A,k F E B,k D I Q,k J T J,k J T F,k D A M,k D A S,k D B B,k F F B,k I B F,k I F O,k E B M]),
  ([P E F G,P K M T,N I M Q,P Q R T,N I J T,P K M O,P E F K,N M O Q,N K M Q,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E J M,k B F T,k D S L,k E E Q,k A K B,k I B L,k A A F,k G Q F,k A O O,k B F S,k F L T,k B D L,k E G J,k E F T,k D J Q,k G Q A,k F O A,k J K E,k E E S,k A T G,k F E L,k J L D,k G T A,k G T E,k J R S,k B A G,k D F O,k D J G,k E E J,k E D T,k A D K,k E O A,k F E I,k J L F,k F I B,k I A D,k G L T,k E B M,k B T J,k J G D,k F F J,k G S R,k D K S]), ([P G L Q,N F J M,P Q R T,P K M O,P E F K,P F G L,P M Q R],[k A A B,k A A J,k A A K,k A A M,k A A O,k I O M,k B O L,k E D F,k J M Q,k I Q F,k A O O,k G T A,k D J Q,k F E L]),
  ([P B D F,P K M T,N D E F,N I J T,P K M O,P Q R T,P F G L,P M Q R,P J M O],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A F,k A T L,k D L O,k I L G,k B O L,k E D F,k A T K,k F G A,k D I G,k J T M,k B D F,k E I M,k E G J,k J R S,k F K A,k F O D,k J L D,k I S T,k E B Q,k D I D,k G B T,k J S J]), ([P K M T,P K M O,P Q R T,N D E F,P M Q R,P F M O,P J M O,N I J T,N M O Q],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B S F,k J L Q,k A A F,k A T L,k D I F,k B O L,k E D F,k B O Q,k A T K,k A O O,k B K I,k D I G,k D J Q,k B K M,k F E O,k J T L,k A F G,k D G M,k A F E,k J T O,k A D E,k B T I,k E O D,k E O I,k G S T,k G T A,k J T M,k I T D,k E I M,k D F J,k J R S,k I K D]),
  ([N E J O,N B D F,P K M O,P F M O,N K M T,P Q R T,N I J T,N D E F,P M Q R,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B O G,k A D F,k J L Q,k J R L,k B F T,k D S L,k E J I,k A T L,k D I F,k B O D,k B F S,k J R I,k A T K,k G S T,k B R O,k E E J,k E I M,k D F I,k G T A,k J T M,k B A J,k I Q E,k J D D,k D F A,k E D T,k E G J,k D D M,k J L F,k J K O,k J K S,k G T E,k D J G,k I A A,k I A B,k E O A,k A B T,k A F O,k J T I]), ([N B D F,P K M O,P M Q R,P Q R T,N D E F,P F M O,N K M T,N I J T,P J M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A O,k A D F,k J T R,k E J Q,k E J I,k A T L,k A O O,k J R I,k A T K,k D G B,k D J Q,k E E J,k D F I,k A D L,k E O D,k F E L,k F I L,k B T J,k J M Q,k G M F,k I A K,k J M M,k E D T]),
  ([P K M O,N I J T,P Q R T,P Q S T,N D E F,P M Q R,P J M O,P F M O,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J L Q,k J T Q,k B F T,k E E Q,k E J I,k A T L,k D L O,k I L G,k B O L,k E D F,k J T S,k B F S,k F Q F,k J R I,k A T K,k A O O,k F F J,k F G A,k B B Q,k B G L,k E I M,k D I G,k D D D,k D J Q,k D K M,k E K A,k J T M,k F A R,k D B E,k D G M,k A B J,k F L T,k F M J,k G Q A,k I B L,k I B M,k J F S,k E E S,k E G J,k E I E,k D L B,k J K E,k J L F,k E T A,k I A A,k G T E]), ([P E F G,N K M O,P Q R T,P F M O,P E F M,P M Q R,P E M O,P O Q R,N I M Q,P F L Q,P E L Q,P J Q R,N M O Q,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k G S I,k B F T,k D S L,k E E Q,k E J I,k G Q F,k G Q G,k A O M,k B F S,k F L T,k B D M,k E F T,k J E Q,k D J Q,k E G J,k D D E,k D K M,k J K E,k F T A,k F F J,k F E L,k E R Q,k G G G,k J T I,k E O A,k E O I,k E O J,k D J G,k I K D,k I K O,k J Q F,k A O D,k D K D]),
  ([N B D F,N K M O,P Q R T,P F M O,P E F M,P O Q R,N A J O,N D F G],[k A A B,k A A J,k A A K,k A A L,k A A O,k A L Q,k G S I,k F O I,k B T I,k A T L,k A L O,k A O M,k B M T,k A T K,k E O L,k D J Q,k E L K,k D E D,k E O I,k I K D,k I L A,k J Q F,k G L D,k E D T]), ([N I J T,N D E F,P Q R T,P O Q R,P M Q R,N M O Q,N M O R,N M O S,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k J L Q,k B F T,k E E Q,k E J I,k A T L,k D L O,k B O L,k E D F,k D T G,k B F S,k A T K,k J T K,k A O O,k F Q F,k D I G,k J T T,k D J Q,k B G L,k B A E,k D G J,k D T Q,k E D K,k E G O,k E K D,k J O L,k E K A,k A L L,k A L G,k E A G,k E E J,k E I M,k A L O,k A K T,k F O L,k K A A,k I L M,k A F G,k D A M,k D G M,k D M J,k A F E,k I O E,k I O M,k F B R,k F K M,k J M Q,k G A I,k A E M,k G E I,k E T A,k D A K,k D A A,k A L B,k E R Q,k I Q A,k A E T,k F D A,k G A R,k K A B,k G D K,k G F O,k D L F,k G L Q,k G L R,k G Q J,k E G J,k D B S,k G B I,k J D R,k B T M,k E O O]),
  ([N K M O,P F G L,P Q R T,P O Q R,P M Q R,P I J T,N M O Q,P E G I,P E F K,N M O R,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k D T Q,k E K D,k B F T,k E E Q,k E J I,k D L O,k A L G,k A O M,k G Q O,k B F S,k F L J,k I K F,k J O L,k A K T,k F O L,k D J Q,k D M J,k E I M,k E O I,k F I A,k I O M,k I Q L,k B T I,k B T M,k J M Q,k G L R,k F G F,k G F O,k I Q A,k F K R]), ([N D E F,P M Q R,P Q R T,P O Q R,N M O Q,N M O R,N M O S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K A D,k D S L,k E B O,k E E Q,k E J I,k A A F,k A T L,k D L O,k I L G,k E D F,k D T G,k A M Q,k F L J,k F M E,k A T K,k A O O,k A M O,k A F D,k D G M,k D I G,k D J Q,k D I O,k E O I,k K A E,k B T I,k F F O,k F G A,k J T M,k B D F,k E I M,k E G J,k J R I,k J R S,k J S J,k F O D,k D I D,k I S T]),
  ([P M O T,P K M O,P D E F,N K M Q],[k A A A,k A A B,k A A J,k A A K,k E J M,k D R A,k F K A,k F D O,k G B Q,k J D S,k D R D]), ([P J O Q,P B D I,P Q R T,N F J O,N I M Q,N M O T,N F K Q,P G I K,P B D G,P K M O,P F K M,P K Q R,P O Q R,N K O Q],[k A A G,k A A L,k F K R,k G F T,k G B O,k G G E,k D M O,k D Q B,k I M O,k J K S])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N E F K,P K M O,P D E F,N I M Q,P Q R T,P O Q R,N K O Q,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k D R F,k D R D,k K A G,k E J M,k B F T,k E B O,k E E Q,k A A F,k A D G,k A A D,k D R A,k I L G,k E L A,k B A D,k B F S,k F D G,k J R S,k F G K,k F D J,k F D O,k F D T,k D Q K,k E F M,k E I M,k J E E,k I M R,k G T O,k B I D,k E E S,k E K O,k J D T,k G L L,k G L O,k B T M,k B T R,k K A I,k I O T,k E G J,k J K S,k I M O,k D M O,k D R T,k G D A,k F E B,k E Q T,k D A Q,k F S R]), ([P K M O,P D E F,P Q R T,N E F L,P M Q R,P O Q R,N K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k E E Q,k A A F,k D R A,k B O L,k E D F,k F D I,k F D J,k F D O,k K A G,k J D G,k J R S,k J L Q,k E I M,k K A J,k F D Q,k G B Q,k J T M,k I Q E,k E Q T,k A K I,k E G J,k F S R,k J K S,k D A Q,k I M O,k F E B,k D R T]),
  ([P G K Q,P D E F,N F M Q,P E G K,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A O,k G T M,k E J F,k F D F,k F D T,k G Q Q,k I Q K,k D Q G]), ([P O R S,P O S T,P Q S T,P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B F T,k E B O,k E E Q,k E J G,k E J I,k A A F,k D R A,k I L G,k B S K,k B F S,k B S L,k F S E,k B B Q,k B Q J,k J T B,k E M F,k B R S,k B S A,k D T J,k E E D,k B O L,k K A F,k B M R,k A D G,k E M R,k F D G,k F D I,k F D O,k F D R,k D Q K,k J D G,k J E E,k K A K,k J L Q,k E D K,k E K D,k J O L,k D Q Q,k F D Q,k F F Q,k I L M,k E I M,k D M J,k D R O,k F E B,k D I Q,k K A L,k B D B,k E I E,k E G J,k J D T,k J Q F,k J D R,k G T J,k J D M,k G L I,k D A Q,k E F T,k B T M,k F S R,k G E B,k E R F]),
  ([P O Q R,P D E F,P Q R T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k B S O,k E B O,k E E Q,k A A F,k D R A,k B S M,k F D G,k E M B,k F D I,k F D O,k J D G,k J E B,k J L T,k D Q S,k J D Q,k E G I,k I M A,k F K K,k F R S,k G D L,k D R K]), ([P I Q R,P G L Q,N F J M,P O S T,N E F I,N O R S,P L O Q,N F J T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k J D R,k B F T,k E E Q,k F Q M,k G T I,k B F S,k J D G,k B D G,k D Q K,k A T D,k A S O,k D Q L,k E D T,k J G M,k J L J,k F K D,k D K G,k G D D]),
  ([N G I K,P G I Q,P D E F,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B F T,k E B O,k D R A,k E E T,k B F S,k F D G,k F D I,k F D K,k F D O,k D R O,k D Q K,k I O L,k I R A,k E L K,k F K M,k J E E,k G D L,k G T L]), ([P G I Q,P F K M,P L O Q,P Q R T,P R S T,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K A R,k A D G,k D R A,k I L G,k F D I,k F D K,k F D O,k I L M,k I O L,k E D I,k I Q R,k E K J,k B L F,k E K O,k F K Q,k B O J,k J D T,k G D T,k J G R,k G L K,k D M K]),
  ([P I Q R,P D E F,P Q R T,P O S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K A O,k B F T,k E B O,k E E Q,k E J I,k A A F,k A A D,k D R A,k I L G,k E D F,k E J A,k E M I,k B F S,k F D G,k E M B,k F D I,k F D O,k D Q K,k B O D,k J D G,k J D R,k K A Q,k G T G,k E I M,k J L K,k J R I,k D M L,k D R R,k J D L,k J S K,k F E B,k E E R,k G L J,k D A R,k B T O,k F S R,k G D A,k E R A]), ([P D E F,P O S T,P R S T,P Q R T,N O R S],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K A O,k K A T,k D R A,k E M I,k E G J,k F D K,k K A R,k K A S,k I Q R,k I Q E,k E K O,k B O J]),
  ([N F K M,N I K M,P Q R T,N O R S,P F G O,N K M Q,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k I Q G,k E J G,k A A F,k I L G,k E J A,k E M B,k F S D,k B O D,k E F K,k I M I,k J I K,k E I K]), ([N L O Q,N F J M,N O R S,P F G L,N I K M,P Q R T],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A F,k I L G,k E M I,k E M B,k E F K,k B O D,k J I K,k E K D,k E I K,k F R S,k I M B]),
  ([P G I K,P O S T,P Q R T,P Q S T,N O R S,N D E F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k E J G,k A T L,k I L G,k E D F,k A T K,k A O O,k D I G,k D J Q,k G Q A,k A F G,k D G M,k D G Q,k A F E,k D I O,k G Q O,k E K J,k B S B,k F R M,k B I F,k K B B,k E K O,k A L J,k F O F,k A K T,k K B D,k F S D,k J G R,k E J A,k D M K,k E F L,k I O J,k J R G,k F K D,k I K B,k G D A,k E O I,k B T I,k B T O,k F G M,k G L M]), ([P F G L,P K Q R,P I K M,P G O Q,P Q R T,P D G I,P F K M,P K M T,N D E F],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k F L K,k B F T,k E E Q,k A T L,k E D F,k B F S,k A T K,k A O O,k D R O,k D I G,k D J Q,k G Q B,k F E B,k F J F,k F O F,k I K B,k D G Q,k A F E,k E O I,k B T I,k F G M,k G L M,k B T O,k F I A,k G B I,k J L F,k F M Q,k I O D]),
  ([N I L O,N G I O,P I K M,P Q R T,N D E F,P G O Q,P D G I,P F K M,P O S T,P F O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B D D,k E E Q,k E J G,k A T L,k I L G,k E D F,k A T K,k E F L,k A O O,k D I G,k J Q B,k J R G,k D J Q,k F A O,k I K B,k K B F,k E O I,k D B M,k D D G,k D K Q,k F M E,k F S I,k F F J,k J L F,k F I D,k B T K,k G M A]), ([N F G L,N I M Q,P L O Q,N D E F,N L O S],[k A A G,k A A O,k D G M,k E B B,k G Q F,k J E R])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P M Q R,P F K M,P L O Q,N D E F,P O S T,P I K M,N I J M,P D G I,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k B G B,k B F T,k E J G,k A T L,k A O O,k B F S,k F S D,k A T K,k A O L,k D J Q,k E E M,k E J A,k E L B,k D I G,k A O K,k A L J,k A K T,k A L I,k F O L,k A T S,k I R E,k K B G,k B I T,k I R D,k J G O,k D G T,k F B R,k F K M,k G Q J,k G D Q,k D L F,k J S L,k J L J,k J L K,k J L Q,k E I M,k K B I,k G I L,k I O B,k I O E,k J L F,k G A F,k G D S,k E D T,k D B F,k B T I,k E O I,k F T Q,k I L A,k G L D]), ([P F K M,P L O Q,N D E F,P I K M,P Q R T,P M O R,P O S T,N I J M,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B G B,k K B J,k B F T,k E B O,k E E Q,k E J G,k E J K,k A T L,k I L G,k A O O,k B O K,k B S D,k E L K,k B F S,k A T K,k D D D,k D J Q,k B Q G,k J Q B,k B S B,k D I G,k B Q F,k E F L,k D T T,k A L J,k F A M,k I B Q,k F F A,k A G L,k E O E,k F A R,k F E O,k D K E,k F F I,k E K A,k A L M,k I I S,k F L G,k A L R,k B T I,k F F L,k F G L,k D L F,k F M O,k D B Q,k J S R,k I L T,k J B L,k J M T,k J M F,k E F S,k D L T,k J Q Q,k I I R]),
  ([N A B D,P F O Q,N I K Q,P I K M,P K M T,N B D F,P A F G],[k A A G,k B T K,k F S I,k G M A,k F I D]), ([P L O Q,P O S T,N D E F,N G I K,P Q R T,P Q S T,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B F T,k D S L,k E E Q,k E J G,k B O D,k E D F,k E E T,k B F S,k F S D,k A O O,k D M J,k D R O,k E E M,k E J A,k D J Q,k G Q M,k K B K,k A S I,k D L Q,k E D R,k A S K,k D I A,k B S B,k A I I,k B S D,k F R G,k J S L,k B A J,k I Q G,k J L Q,k E D T,k D G Q,k J L F,k G Q B,k J E O,k K B I,k D D G,k D K Q,k J R G,k F F J,k K B L,k E O A,k E O I,k D J G,k I K I]),
  ([P A B D,N O R S,N G I K,P O Q R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B S O,k B F T,k D S L,k E E Q,k A A F,k A A R,k E D F,k E E T,k B S M,k B F S,k E O A,k E M B,k A O O,k D M J,k D R O,k D J G,k D J Q,k E Q D,k E O I,k I K F,k I K I,k I K T,k J L T,k J R M,k D F T,k E F A,k I K M,k G S B,k E G I,k F B O,k G J R,k F T Q]), ([N K M T,N I J T,P O Q R,P Q R T,N O R S,N D E F,N G I K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k B S O,k J R M,k E J I,k A A F,k A T L,k B S M,k E F A,k J R I,k E M B,k A T K,k J L E,k E I M,k B O D,k J L M,k D I G,k E A A,k E D S,k A Q J,k B A F,k G R O,k A L G,k F B O,k F R S,k F O J,k G A I,k E F T,k I Q L,k G Q F,k D B M]),
  ([P E F G,P F L O,N A B D,P E L O,P O Q R,P Q R T,N I O Q,N I M O,N E J Q],[k A A A,k A A B,k A A G,k A A J,k A A O,k E E Q,k I B L,k G Q F,k B D S,k E F T,k F L D,k F R S,k G G B,k G R L,k G R Q,k D L A,k A F M,k F F J,k B T J]), ([N I J T,N D E F,P Q R T,N O R S,P O Q R,N G I K,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B S O,k J L T,k K B O,k K B Q,k F R J,k B F T,k E E Q,k E J I,k A A F,k A T L,k D L O,k I L G,k E D F,k E E T,k B S M,k B O T,k B F S,k B Q J,k E M B,k A T K,k A O O,k B K I,k B I L,k J L I,k D R O,k E M F,k B O D,k J L M,k D I G,k D J Q,k B K G,k B I K,k E A F,k E E G,k E I K,k F E B,k B S E,k B L L,k F E O,k K B R,k A F E,k D G M,k B T I,k I L R,k I L S,k I M I,k F G B,k F F T,k F R O,k A L J,k F A O,k I M B,k D L F,k E F A,k F O J,k F R S,k F M Q,k F R A,k D B Q,k J Q A,k I Q O,k E F O]),
  ([P O S T,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K A M,k B F T,k D S L,k E B O,k E E Q,k E J I,k A A F,k A T L,k I L G,k K B A,k B F S,k E M B,k A T K,k K B E,k D I G,k E E T,k K B M,k E F K,k E M I,k B S O,k K B O,k K B S,k B S M,k F E F,k F L J,k D J G,k B T I,k A M T,k F F O,k A M S,k D L F,k A L G,k G Q J,k F O J,k D G T,k J S R,k I L T,k F R S,k F R O,k I Q O,k E F A,k E F O,k F Q A,k J Q A]), ([P I J T,N A B D,P Q R T,P Q S T,N O S T,N O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B S R,k B F T,k D S L,k E B O,k E E Q,k E J G,k A T L,k D L O,k D R A,k I L G,k E D F,k B S O,k B F S,k I J S,k A R A,k B B O,k F L J,k F M E,k J D G,k J G G,k J G I,k J G J,k A T K,k A O O,k E M I,k A K E,k B B M,k B T I,k F D O,k D J Q,k F E E,k F G B,k D G M,k D G Q,k D I G,k D I O,k I O O,k I S Q,k J B K,k F G R,k A F R,k A I K,k A G L,k I Q T,k I B Q,k E I L,k E L K,k J Q B,k F K M,k F O F,k G D T,k G L M,k B T O,k F I A,k D M J,k D M K,k G Q O,k J G R]),
  ([N D E F,P G I K,P G O Q,P Q S T,N A B D,P B D F,P D G I,P Q R T,N O R S,N I K M,P F G L],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k G I I,k E D F,k E K J,k A O O,k B S B,k G Q A,k B S D,k F R M,k D G Q,k B I F,k I O J,k I Q G,k E K O,k A L J,k F K D,k F O F,k A K T,k D A K,k G D A,k I O O,k B T O,k E R G,k G L M,k G D T]), ([P F K M,P G I K,P D G I,P D E F,N A B D,N I K M,P Q R T,N D E G,N F K Q,P G O Q,P R S T,P L O Q],[k A A B,k A A J,k A A K,k A A L,k A A M,k K A S,k F D Q,k D R A,k E D F,k E G J,k G T K,k J K O,k A G D,k D A R,k A G B,k F S R,k B T O,k E R A,k G D A]),
  ([N I K M,P B D F,N A B D,P R S T,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K B T,k E E Q,k A A F,k D R A,k I L G,k E D F,k E E T,k E K J,k B S R,k B T A,k F F J,k B S B,k B S O,k B T B,k E M D,k F R M,k E E M,k E J A,k E M I,k B O D,k B I F,k J G R,k E K O,k B D E,k D M K,k D R Q,k B D D,k F E B,k D K Q,k K D B,k F D O,k F E A,k J D T,k K D D,k D R B,k I Q E,k I Q G,k G B Q,k E G J,k A K M,k J K O,k D A R,k E R A,k F S R]), ([N F K M,N D F G,P L O Q,P G O Q,P Q S T,N I J T,P R S T,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A S I,k E B O,k D R E,k E D F,k E D R,k I S O,k A S K,k A O O,k B S B,k J L S,k A K R,k F R G,k J L R,k B D Q,k F D G,k I Q G,k D K T,k D G Q,k A R I,k G Q B,k J E R,k D K Q]),
  ([P E F G,P E F K,P F K M,P L O Q,P Q R T,N D F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k B F T,k E E Q,k I L G,k E D F,k B F S,k F M A,k A O O,k B B Q,k E K A,k D D D,k G Q B,k D K M,k F A R,k D K Q,k G Q G,k I B Q,k J E S]), ([P K M Q,P F G L,N O S T,P Q R T,P F K M,P E F K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A L J,k I B Q,k E J G,k A A F,k B O J,k E D F,k A K T,k E M E,k J Q B,k A O O,k E I L,k D D D,k I M B,k F A R,k J M G])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N D E F,P I K M,P G O Q,P Q R T,N A B D,N O S T,P B D F,P F K M,P L O Q,N I J T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k B F T,k E E Q,k E J G,k A T L,k I L G,k B F S,k F F J,k A T K,k A F D,k D I G,k D I O,k A L J,k K D G,k G Q O,k A K T,k D G M,k D G Q,k D M J,k K D I,k I O O,k E L K,k F K M,k F O L,k J L Q,k G D T,k G E I,k I R F,k I O F,k E I L,k G D S,k J Q B,k D L F,k F O F,k G Q J,k G L M,k G B I,k B T O]), ([P B D F,N A B D,P R S T,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K B T,k K D E,k B F T,k E B O,k E E Q,k E J I,k D R A,k B S R,k B T A,k B F S,k F F J,k B S O,k K D A,k E J A,k E M I,k K D F,k K D J,k F D G,k F D I,k F D O,k K A S,k D Q K,k I L M,k E G J,k J D L,k D R O,k J D R,k J R I,k F E B,k A S Q,k E I M,k J E O,k G T F,k D I R]),
  ([N A B D,P Q R T,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K B T,k K D K,k E E Q,k E J G,k E J I,k A A F,k E D F,k B S R,k B T A,k A A S,k A D E,k A D G,k B T I,k B T J,k B T K,k A O O,k B S O,k B T B,k E M D,k K D A,k A B B,k F L G,k G I F,k G I G,k E E M,k E M I,k B O D,k E K A,k A K A,k A D M,k F E B,k F I Q,k A F E,k G M K,k G Q A,k G Q B,k G Q F,k D D A,k E E G,k E E I,k E E R,k J O R,k J Q B,k J L S,k B O K,k J L F,k J E T,k G M A,k D D G,k F S I,k F T A,k K B L,k G E E,k J R I,k E R G,k E E J,k I A L]), ([P F K M,N E K Q,N G L O,P M Q R,P Q R T,P A B D,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k A L I,k E B O,k E J F,k E J I,k E M S,k A T L,k D R A,k E A B,k A O M,k E O J,k A R A,k A Q I,k A T K,k D J Q,k A G R,k A K E,k E O K,k D I G,k E O I,k A G Q,k E M T,k I K B,k D I R,k J R I,k D K I,k E I M,k A M I,k G K T,k I A I,k I K G,k D E G,k F B K,k D O J,k F T I,k A J E]),
  ([N G L O,P Q R T,P A B D,P G O Q,P E F M,N O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k E I L,k B F T,k D S L,k E E Q,k E J G,k E J I,k E M S,k B T D,k E D F,k B F S,k E O A,k B E K,k J Q B,k B S R,k A O O,k D J G,k B O J,k B O K,k E I B,k D J Q,k B M O,k E O I,k I K R,k K D M,k I Q E,k I Q G,k E G J,k D G Q,k I K O,k G Q A,k G Q B,k D M J,k E E R,k E O Q,k I K I,k D E G,k J R I,k G K R,k E B E]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K B T,k K D L,k B F T,k D S L,k A A F,k A T L,k D D K,k E D F,k B S R,k B T A,k A A D,k B F S,k E O A,k A T K,k A O O,k B S O,k E M D,k D J G,k D I G,k D J Q,k E J A,k E L O,k E M I,k B O D,k E O E,k E O I,k D T O,k I B R,k F B E,k B A E,k D I J,k K D O,k I Q T,k D G M,k G Q A,k I B L,k J E O,k E G J,k A O E,k I K O]),
  ([N O Q T,P D F G,N D E I,N E M R,P O Q R,N G O Q,N G I O],[k E B K,k E G G,k G J I,k I I M]), ([P F G O,P O Q R,P M O Q,P A B D,P E F G,N E M O,P D F G],[k A A J,k A A O,k G J O,k G R L,k F T Q,k F B L]),
  ([N F K M,N G I K,P Q S T,P A B D,P G L O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B F T,k D S L,k E B O,k A A R,k A A D,k D L R,k E D F,k E D R,k E E T,k B F S,k E O A,k A O O,k B S B,k A S I,k D J G,k D J Q,k F R G,k A S K,k D I A,k A M T,k E O D,k E O F,k E O I,k B A J,k A I I,k E O T,k F Q B,k G T E,k I K I,k I L B,k E D T,k E O M,k E D K,k I M I,k I I D,k A Q R,k D D S,k D F A,k J E O,k G Q F,k E M I,k J F D,k K D S,k E B J,k F R T,k J R O,k G S B,k E B S]), ([P O Q S,P E F G,P Q S T,P A B D,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B B J,k B F T,k D S L,k E B O,k E E Q,k E J G,k A K B,k A A F,k E D F,k E E T,k G Q F,k B E E,k B F S,k E O A,k F M E,k F S E,k A O O,k G Q J,k B E D,k D M J,k D J G,k J M A,k B Q J,k D G B,k D J Q,k G Q B,k D L F,k E O Q,k A M T,k D J M,k E M F,k A D L,k E O D,k E O F,k E O I,k E O M,k D E F,k G T E,k I I I,k I K I,k D D S,k E G D,k J R O,k I L B,k E B S,k G S B,k E O S,k F R T,k E F T,k E G O,k A O F,k I K J,k G J D,k E O L,k J Q G,k G L E,k E A R]),
  ([N F G O,N G I K,P Q S T,P A B D,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A R T,k B B J,k B F T,k D S L,k A A D,k E D F,k E E T,k B E E,k D S F,k B F S,k E O A,k D G M,k A O O,k B E D,k E M T,k D J G,k G Q F,k K E A,k D J Q,k D I Q,k A M T,k E B J,k E O E,k E O F,k E O I,k A M S,k I D F,k E O J,k E L K,k I I I,k J E R,k E M I,k I I A,k J F D,k J F I,k A M E,k I K K,k G Q G,k D K B,k J Q M,k B Q A,k E A R,k I G S]), ([P E F G,P F G O,P A B D,P Q S T,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E A,k B F T,k D S L,k E B O,k E E Q,k A K B,k A A R,k E D F,k E E T,k B F S,k E O A,k F L T,k F M A,k A O O,k G Q J,k E J S,k E K A,k D G B,k D J Q,k G Q B,k D L F,k E Q F,k E Q J,k E O F,k E O M,k G S O,k I B O,k D D S,k E G F,k E J A,k G J I,k I I J]),
  ([N O Q S,N B E F,P I K M,P Q S T,P F G L,P G L O,P D G I,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B F T,k D S L,k E E Q,k A A F,k A T L,k D F G,k I L G,k B S K,k E D F,k B F S,k E O A,k E O Q,k E L T,k A T K,k E M B,k A O O,k B B Q,k D J G,k D F I,k B O D,k D J Q,k D E F,k I M I,k E O D,k E O E,k E O F,k E O I,k A L J,k D T M,k D T O,k I B Q,k A K T,k I G F,k E L K,k I M B,k I Q T,k I G L,k B K R,k E M I,k F B L,k I I L,k F T Q,k G A I,k G J R,k G J S,k G J T,k E G F,k E I A,k D E K,k F O S,k J B E,k I L O,k J O B,k G Q J,k I K A,k D B R,k J A B]), ([N E M O,P J M O,N K O R,P Q S T,P A B D,N G I K,P F G L,N M O Q,P E F O],[k A A A,k A A B,k A A J,k A A L,k A A M,k A O T,k D K K,k A L O,k B F T,k D S L,k E J I,k E E T,k F T Q,k I Q L,k B F S,k E O A,k E I M,k D J G,k G T E,k I B K,k J O L,k E F F,k F B O,k J Q R]),
  ([P K Q S,N K M O,P F G L,N M O Q,P E M O,N E J T,P E F M,N K O R,P Q S T],[k A A A,k A A B,k A A L,k J Q G,k J Q R,k E J I,k I K D,k I K T,k I Q L,k J O L,k E I M]), ([N G I K,P A B D,P Q S T,P G L O,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k K E B,k K D T,k B B J,k B F T,k D S L,k E E Q,k A A R,k A A D,k A T L,k E D F,k E E T,k K E D,k B E E,k B F S,k E O A,k A T K,k A O O,k D G M,k B E D,k D M J,k D J G,k D I G,k D J Q,k I L S,k E O Q,k A M T,k A L J,k E Q A,k E O D,k E O F,k E O I,k D E F,k A M S,k A K T,k K E E,k G T A,k E O J,k I M B,k F R Q,k I L E,k F R T,k D K A,k E F A,k A L K,k I I B,k K E F,k K E G,k E F F,k I B D,k I I D,k F D B,k E I E,k G A Q,k G L G])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P K M O,N K M Q,P A B D,P Q S T,N I K M,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k E J M,k A A F,k A A D,k A T L,k I L G,k A O O,k A T K,k D J Q,k D I G,k E O D,k E O I,k G T A,k I Q F,k E I M,k J I L,k E F O,k J R T,k F B J,k I K Q,k F T G,k D J T]), ([P A B D,P G L O,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E I,k E B O,k A A D,k A T L,k D R A,k I L G,k E D F,k A R A,k A T K,k A O O,k A K E,k D I G,k D J Q,k G Q A,k E M T,k E O E,k E O F,k E O I,k D G M,k D I O,k D T O,k G Q O,k I D A,k I G F,k E K J,k E K O,k I Q T,k B S B,k B O J,k I G I,k E M I,k I L B,k K E J,k B A I,k J I O,k E K D,k I M I,k D I K,k A Q R,k A K T,k I M B,k F B L,k F R T,k F T Q,k G A I,k E G F,k F S G,k G J R,k D E E]),
  ([P J M O,N I K M,P F K M,P R S T,P Q S T,P G L O,P F G L,N I K O,P M O S,P M O Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K E K,k A R T,k B L E,k B K T,k F R T,k B F T,k A A F,k D D K,k I L G,k J M G,k E D F,k E K J,k E K L,k B F F,k E J R,k B L F,k B L M,k F B T,k F K Q,k F L Q,k B M B,k F B G,k A E Q,k A J R,k G J E,k F B F,k D A K,k A J K,k B T I,k I Q T,k E R R,k E R S,k B T S,k G D T,k E M I,k G G I,k I T M,k J A D,k J I O,k A I R,k D O G,k G K E,k E G F,k D M G,k B T M,k G K D,k G G S,k G E T,k D B I,k G A B,k G A K]), ([P F J M],[k A A B,k A A K,k A A O,k D R A,k A K T,k A L A]),
  ([P F G O,P E F M,P K Q R,N A B D,P G I K,P D G I,P G O Q,P B D F,P M Q S,P Q S T],[k A A B,k A A J,k A A K,k A A M,k A A O,k K E M,k A T L,k B O J,k E D F,k I O O,k A T K,k I Q G,k A O O,k F K O,k J O B,k D J Q,k A E Q,k G D L,k G D T,k F E R,k G D A,k D I G,k B T O,k I G I,k G L M]), ([P E F M,N I L O,P G I K,N A B D,P M Q S,P Q S T,N E F G,P K Q R,P G O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K E M,k B B K,k E B O,k E J I,k D R A,k I L G,k E D F,k D M K,k D R Q,k F E B,k A F E,k B T I,k K E O,k A I E,k A K O,k D G Q,k A I D,k A K M,k F D G,k G D L,k B T O,k D A R,k D Q L,k F K O,k G D A,k F S R,k I O R,k E R A,k E F O,k J R J]),
  ([P L O Q,N F M O,P G I K,N A B D,N I K M,P Q S T,N E F G,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B B K,k E B O,k E J G,k E J I,k D R A,k I L G,k E D F,k E K J,k J O M,k B S B,k E J A,k F R M,k B I F,k J G R,k E K O,k D M K,k D R Q,k K E Q,k F E B,k D I J,k D I R,k F D G,k F D L,k F D O,k D Q L,k J E F,k G T O,k G T Q,k E I M,k A G D,k D A R,k I T S,k A G B,k F S R,k E F O,k B T O,k J R J,k G D A,k E R A]), ([N J M O,N I K M,P Q S T,P G I K,N A B D,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k D S L,k E B O,k E J I,k I L G,k D S Q,k E D F,k A T R,k I M B,k A O O,k A T Q,k G Q A,k K E R,k B F J,k E F K,k E I M,k G S D,k I M E,k J I L,k D J I,k D Q M,k D T A,k G B S,k F D G,k J R J,k D A M,k E R A,k F S S]),
  ([N L O R,N I K M,P J M O,P Q S T,P F G L,P M O Q,N K M O],[k A A L,k F R T,k B I B,k E K F,k B S K,k E I K,k E M K,k I M I,k K E L]), ([N I K M,P M O Q,N A B D,P Q S T,P F G L,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k B I B,k E E R,k E K F,k E J L,k A T L,k D R A,k I L G,k E K J,k K E S,k A O O,k A T K,k B S B,k F R T,k J M G,k K E T,k D J Q,k G Q A,k E K L,k J I K,k F E M,k B D E,k E F K,k B D D,k K E R,k B A E,k B B B,k I B R,k J E F,k D I G,k F D O]),
  ([P D E F,P F K Q,N G I K,P K O Q,N G L O,P Q S T,P F M R,P R S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k K D Q,k B F T,k E B O,k E J G,k D R A,k B F S,k F D G,k F D K,k F D L,k F D O,k D Q K,k J E A,k J E G,k I R B,k E F F,k J O R,k E F D,k I T Q,k E I L,k J R A]), ([P F M O,P K O R,N F J O,N G I K,N G L O,P J K O,P J K R,P J L O,P K O Q,P Q S T,P R S T,P B D F,P M O R,N K M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k A T M,k K D Q,k B B D,k B A E,k B K A,k E E R,k B F T,k B J R,k E B O,k E J K,k I L G,k I T B,k I S J,k A T K,k B A M,k F G O,k A O O,k B F S,k K F B,k D B F,k D J Q,k D I G,k A B J,k A L J,k F A Q,k I B R,k F O M,k E T B,k J O R,k B K L,k B L G,k E K A,k E I L,k J Q T,k E L K,k E T J,k J M L,k E F S,k D L F,k J A O,k F M O,k D B Q]),
  ([N E F I,P I L S,P B D F,N F M O,P J M O,P K O Q,P I K O,N D E F],[k A A B,k A A K,k A A L,k D G S,k D G T,k D L O,k I R B,k J B D,k F G G,k J M G]), ([N K Q R,P I K O,P A D E,P B D F,P K O Q,P J M Q,P I K M,N F M O,P J M O,N D E F,P L O Q,P Q S T,N D F G,N G L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k F R I,k B F T,k D S L,k E B O,k E E Q,k E J G,k E J K,k A T L,k I L G,k E I E,k E L R,k E D F,k E E L,k B F S,k J Q B,k A T K,k B E T,k K D Q,k A O O,k E I L,k D I G,k J Q S,k J Q T,k D J Q,k J R A,k J G B,k E F S,k K D F,k K F E,k F M R,k D L F,k F F L,k E K A,k E T B,k I B R,k I D G,k D L T,k D J G,k G D T,k F S S,k E R D]),
  ([P I K O,P F G O,P Q S T,N G L O,P B D F,P M O Q,P J M O,P A D E,P I K M,N F M O,N D E F,N D F G],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A O,k A S A,k B K T,k F R T,k A T O,k B F T,k D S L,k E J G,k E J I,k A T L,k E D F,k B S K,k E I I,k B F S,k A T K,k A O O,k B J S,k E D G,k B M J,k J O M,k D I G,k D G B,k D J Q,k G Q B,k B K J,k B I M,k K F F,k E J A,k B K L,k B O J,k E T B,k I Q G,k I B R,k I D G,k D J G,k E S L,k E S O,k F S S,k J L G,k E R D,k G D T,k G E I,k D L T,k D M A,k D A A,k J J I,k I G I,k E Q K]), ([P L O S,P D F I,P F G O,P B D F,P G O Q,N I J T,P Q S T,P J M R,P R S T,N K M Q],[k A A A,k A A B,k K E M,k E J G,k I O O,k J O Q,k F K O,k J L R,k G D S,k I O F])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N F I K,P E F K,P B D F,P J M O,P K O S,N G L O,P F G O,P Q S T,P J M R,P I K M,P L O Q,N D F G],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k A K R,k A S A,k B F T,k E B O,k E J G,k E D F,k B F S,k F D G,k J O M,k A O O,k B J S,k D L F,k E J A,k E M Q,k D J Q,k G Q B,k J M F,k F F O,k I O D,k K D Q,k D A M,k F E M,k K D F,k J L G,k I B Q,k B O M,k K F I,k B O E,k E I L,k F K L,k J O A,k J R A,k G D T,k E T E,k D M A,k I G I]), ([N D E F,N G L O,P I K M,P J M O,N A B D,P Q S T,P M O Q,N F M O,N E F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k B K T,k F R T,k A T O,k A F G,k D A M,k D G Q,k B F T,k E J G,k A T L,k D L O,k I L G,k E D F,k I L M,k B S K,k E I I,k A F E,k B F S,k A T K,k A O O,k B J S,k E D G,k J O M,k B T I,k D M J,k D I G,k D J Q,k B L A,k E J A,k K F G,k E F D,k J M F,k K F J,k F G G,k A S K,k G Q J,k I R A,k A S I,k D G T,k I R D,k E F L,k J O Q,k J Q B,k F K O,k J O B,k G D T,k G E I,k E T E,k G B I,k I G I,k B T O,k G L M]),
  ([P L O S,N L Q S,P E G L,P D E F,P Q S T,P R S T,P J M R,N K M Q],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k E J M,k E J G,k D R A,k J O Q,k J O R,k F D O,k F K Q,k J E F,k J E G,k A E Q,k G D L,k G D D,k G T O,k D K J,k E I M,k I E B]), ([N G L O,P J M O,N A B D,P I K M,P Q S T,P M O Q,N E F G,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k B K T,k F R T,k B J T,k B F T,k E B O,k E E Q,k E J G,k E J I,k D L O,k D R A,k I L M,k B K S,k B S K,k E I I,k B J Q,k B F S,k B E K,k E L I,k B M J,k J O M,k D R O,k E I D,k B L D,k E J A,k E M Q,k F E B,k B K K,k K D L,k A F E,k D I R,k B T I,k F G D,k K F D,k K F K,k F D G,k F D K,k F D L,k F D O,k D Q K,k J D G,k I R A,k I R B,k J D L,k K D F,k E F D,k J R J,k F D Q,k K F L,k B F L,k E I L,k B F K,k J R A,k D J E,k I T Q,k G T K,k E F F,k J E A]),
  ([P D E F,N B J M,N O Q S,P G L O,P M O Q,P I K M,N A B D,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k A R T,k B F T,k E B O,k G D L,k D R A,k E D F,k I L M,k B F S,k F D G,k F D K,k F D L,k A E Q,k D R O,k D Q K,k I Q T,k G D D,k G E M,k E M I,k I T M,k J A E,k D O G,k G Q R,k G Q T,k E G F,k A F T,k J A B,k B T M,k G E S]), ([P K Q R,N F M Q,P F I L,P J M Q,P Q S T,P A D F,P D F M,P B D F,P F I K,P I K Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k I T Q,k J A J,k E J K,k D L O,k I L G,k F A B,k E T S,k J Q K,k J O B,k E F S,k J B F]),
  ([P O Q R,P E F O,P Q S T,P J M Q,P F I L,N O Q S,N Q R T,P A D F,P D F M,P B D F,P F I K,N G I K,P F K O,P E F K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k B S J,k F O E,k E J K,k A R E,k A A F,k I L G,k E D F,k E E T,k G D I,k G R O,k B Q E,k E L T,k E M B,k A O O,k A S K,k B Q B,k F K G,k B R M,k G Q B,k A S I,k E F F,k F A A,k G E I,k K F Q,k D A A,k J Q T,k E F S,k J B F,k J B I,k J O B,k I G M,k E Q L]), ([P F I K,N F M O,N Q R T,P J M O,P Q S T,P J M Q,N O Q S,P B D F,P G L O,N D E F,N D F K,N A B D,N B E F,P I K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E M,k A T O,k I O A,k E J K,k A T L,k I L G,k I L I,k I L K,k B S K,k G Q J,k I L M,k B J T,k A T K,k A O O,k E D G,k D A B,k D F D,k D M J,k D B F,k D F I,k D G B,k B K J,k G B I,k B T M,k G J F,k G K E,k G K F,k K F R,k E L O,k I B R,k E Q J,k B K L,k J M G,k J Q T,k J B D,k E F S]),
  ([P D F I,N B J M,P F G L,P M O Q,P B D F,P G L O],[k A A A,k A A B,k A A K,k A A L,k G D S,k E B O,k D L O,k I L R,k F F L,k F F M,k E K A,k J J A,k F G G,k E M I,k I Q T]), ([N B J M,N Q R T,P J M O,P M O Q,P Q S T,P G L O,N A B D,P I K M,P F G L,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k B K T,k F R T,k B F T,k E E Q,k E J K,k A A F,k A T L,k D L O,k I L G,k I L S,k E D F,k I L M,k B K S,k B S K,k K F O,k B F S,k B F F,k A T K,k A O O,k F Q G,k E M B,k D R O,k G Q I,k D I G,k D G B,k E J T,k B O D,k F E B,k A L J,k G E I,k B K J,k A F E,k D A A,k B T I,k F G D,k G D T,k K F T,k D L F,k G Q J,k K F S,k D F D,k I B T,k E Q J,k B K L,k J M G,k J Q T,k E L J,k E F S,k J M L,k J A O]),
  ([P B J M,P F K M,P J M R,P B D F,P G L O,P F G L,P M O Q,P J M O],[k A A B,k A A J,k A A K,k A A L,k A A O,k E R D,k F K G,k A T L,k D L O,k D R A,k A E G,k E M I,k A T K,k A E I,k F M L,k I Q T,k A B E,k F D K,k F G G,k D A A,k D I G,k B L G,k F J E,k E L K]), ([P Q R T,N A B D,P Q S T],[k A A L,k K D L,k B T G]),
  ([N O Q R,P G L O,P Q S T,N A B D,P F G L,P B D F],[k A A G,k A A L,k A A M,k K E M,k K G D,k A A F,k B S L,k E M M,k I M B,k B S K,k E M B,k B L D,k B O D,k I M I,k K F A,k K G B,k K G A]), ([P M O Q,P I K M,P G L O,P Q S T,N A B D,N B J M,P F G L,P O Q R],[k K E M,k K G D,k F R F,k I M B,k I M I,k K G A]),
  ([N F K M,P I K M,N D F L,P Q S T,N Q R T,P F G Q,P F G L,N K M Q,N M O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k I Q F,k E D K,k E E Q,k A A F,k I S R,k E I M,k J G K,k I T A,k J L D,k D M E,k J R T]), ([P D F I,N J O R,P F G L,P I L Q,P M Q R,P B D F,N B J M],[k A A A,k A A B,k A A L,k G D S,k E B O,k F F K,k J I G,k J I J,k E I M,k I O E])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P K M O,P I K M,N A B D,N D E F,P Q S T,P F G L,P M Q R,P B D F,N B J M,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E M,k K G D,k F G K,k B F T,k E J K,k A A F,k A T L,k I L G,k B O D,k B O L,k E D F,k B T F,k A F L,k B F S,k A T K,k E M B,k A O O,k D J T,k D B F,k D I G,k D D D,k D J Q,k A B J,k A L G,k F A L,k F O D,k G T A,k J R T,k A B R,k E S S,k E T A,k G A M,k E F O,k F A T,k E R T,k K G I,k I I Q,k G G T,k D L F,k F M M,k D B Q,k I O K,k I O R,k J M O,k J M R,k D M A,k J B F,k I G I,k E F S,k J Q T]), ([N J O R,P F K Q,P F I L,N Q R T,P E F K,P M Q R,P E F M,P A B E,P J M Q,P Q S T,P B D F,P A D F,P F I K,P I K R],[k A A A,k A A B,k A A G,k A A K,k B L I,k I S K,k E J K,k A A F,k D L O,k I L G,k B L B,k E T R,k G F G,k E M B,k J M R,k E Q Q,k I I O,k I I Q,k J Q T,k J B F,k E F S]),
  ([P G L Q,P D G L,P E F M,P B D F,P Q S T,P O Q R,P A B J,P E F K,P F I L,N Q R T,P A B E,P F I K,N G I K,N D F K,P F G L,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k G L L,k I Q L,k E J F,k A A F,k E D F,k I O M,k F O G,k G Q L,k B Q L,k E L T,k A O O,k B Q F,k D B F,k E M F,k D G B,k E F I,k K G K,k E Q G,k I A T,k E R L,k J O E,k G F O,k E Q L,k G L R,k I G L]), ([N J R T,P F I L,N F J O,P O Q S,P Q S T,P J M R,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k J O E,k J O D,k E J I,k I L G,k I Q D,k J O S,k E F O]),
  ([P F I K,N K M O,P Q S T,P J M O,P B D F,P E F M,P O Q R,P A B J,N D F K,P F G L,N M O Q,N A B D,N B E F,N D E F,P I K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E M,k B M T,k D T Q,k E L F,k K G D,k E J I,k A T L,k D L O,k I L G,k I L I,k G Q J,k I L M,k B M R,k A O M,k B T F,k A T K,k D A B,k D F D,k D F F,k D M J,k D L S,k D G B,k D B F,k D F I,k G B I,k B T M,k K G L,k B D F,k E I M,k E G J,k J O L,k I S F,k F S A,k B L B,k E T Q,k K G M,k E Q L,k E T S,k I G G,k I T S,k J Q A,k E F O]), ([N G L Q,N K O R,P Q S T,N D F K,P I M O,N I J T,P E F K,N E J R,N K M O],[k A A A,k A A B,k A A L,k E J I,k E J J,k E I M,k B M L,k J O L,k I G I,k J L M,k D M A,k J Q R]),
  ([P G L Q,P D F I,P A B J,P B D F,P O Q R,P F G L,N F J O,N I O Q],[k I Q A,k I O G,k E R L,k G F M]), ([N E J R,N D F K,P Q S T,P I M O,N I J T,P E F K,N G L Q,N K M O,P F K O],[k K G Q,k I G G]),
  ([P I K M,N B J M,P B D F,P F G L,P Q S T,N A B D,N D E F,P G L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k K G D,k K G E,k B F T,k E B O,k E J I,k A A F,k A T L,k D L O,k I L S,k E D F,k I M B,k F Q O,k K G F,k B F S,k B F F,k I M K,k A T K,k A E Q,k A O O,k B Q J,k E L T,k E M A,k G Q I,k G E A,k D I G,k D A K,k D G B,k E M F,k F R Q,k B S R,k D G R,k A I M,k B O L,k K G G,k A L J,k G D T,k G E I,k K G J,k D B F,k D L S,k D A A,k K G O,k A I G,k D L F,k A J G,k E T K,k E T M,k G D S,k J M A,k E D E,k J L O,k J O O,k D O Q,k K G I,k E Q G,k E T Q,k K G R,k K G S,k E Q L,k J K J,k J O E,k J Q G,k I A T,k D M A]), ([N G L Q,N I K M,P Q S T,P G L O,P F G L,N D E F,N L O Q,N D F I],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k A A F,k A T L,k I L G,k E I M,k E D F,k I M B,k A T K,k B D F,k E F K,k J I L,k A O O,k D I G,k E G J,k J I K,k D L I,k E F O,k G Q D,k J R T,k D I D,k I S T,k F O D,k E K D,k K E T]),
  ([N B J M,P G L O,P Q S T,P F G L,N A B D,N D E F,P B D F],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k K G E,k K G T,k A A F,k A T L,k I L G,k E D F,k I M B,k F Q O,k E B R,k E K J,k B F F,k A T K,k A E Q,k A O O,k E F K,k B S B,k G Q I,k D I G,k G B T,k D J Q,k J I K,k F R M,k D A M,k K I A,k I O M,k I Q F,k J M R,k E T A,k G T A,k E K D,k K E T]), ([P G L Q,P E F O,P A D E,P R S T,P B D F,P B J M,P M Q R,P F G L,N J O Q],[k A A B,k A A G,k A A K,k A A M,k A A O,k K E M,k I Q A,k A A F,k D L O,k E D F,k I O M,k A L B,k F G E,k A O O,k B L I,k G I E,k D J Q,k B L B,k G A M,k E M B,k E R T]),
  ([N K M O,N K O Q,P A D E,P Q S T,P B J M,P J M O,P L Q R,N M O Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k K E M,k A E S,k D T Q,k E K D,k E L F,k E L G,k B F T,k D S L,k E J I,k I L G,k A O M,k I L M,k F K S,k B S R,k B F S,k J O L,k D D D,k D J Q,k E F A,k F K L,k B L D,k E R E,k F K K,k J O O,k B L B,k A B D,k F S S,k E F O,k E S S,k D J G,k I B E,k I B D,k D A F,k E F F,k F J K,k J Q R]), ([P M O T,P K M O,P B J M,P J M O],[k A A B,k A A K,k A A M,k E R F,k E D F,k D A K,k F K A]),
  ([P G L O,N D E F,P B D F,P Q S T,P F G L,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k K G D,k K G E,k K I B,k B F T,k E B O,k A A F,k D G F,k I L G,k I L S,k I M B,k B T F,k F Q O,k B F S,k B F F,k A E S,k F K G,k B Q J,k G Q I,k A E K,k A E R,k E L T,k E M F,k D A M,k F J Q,k F K S,k F L B,k D I L,k K I D,k E I M,k K I E,k B O D,k K I F,k E M B,k J R T,k F J R,k F K T,k E F O,k J A M,k J I G,k J I L,k D G T,k F F K,k F M M,k D L F]), ([P B J M,P L Q R,P Q S T,P M R S,P R S T,P K M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K E M,k F K Q,k E E Q,k A A F,k I L G,k B O D,k I L L,k D T I,k J I D,k K I F,k E F O,k J R T])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N L Q S,P K M O,N D E F,P Q S T,P F G L,N A B D,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K G D,k K I G,k E J G,k E J J,k A A F,k I L G,k B R F,k B O A,k B O D,k E D F,k B T F,k B E K,k E F O,k B M K,k E E B,k E I G,k E M B,k B E M,k B R E,k G Q I,k B S K,k E G S,k D G R,k B R A,k F R K,k B S B,k J S F,k B F J,k F R M,k E I M,k J I L,k K I I,k G E A,k K G J,k K G G]), ([P K M O,N D E F,P Q S T,P F G L,N A B D,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K G D,k K I J,k E J I,k A A F,k I L G,k B O D,k E D F,k B T F,k B R G,k F Q R,k F R D,k J O S,k J Q D,k J R J,k J R T,k E E B,k E I G,k B D F,k D I G,k J S F,k K I I,k B O J,k F B J,k G Q I,k E G J,k F O D,k B R L,k G E A,k D G R,k I S T,k I T A,k K G G,k D I D,k D B G,k E B Q,k J S J,k F T K]),
  ([N I K M,N K M O,P Q S T,P F G L,N A B D],[k E K D,k K F A]), ([N F K M,P L Q R,N J M O,N D E F,N D F L,N K M Q,P F G O],[k A A A,k A A B,k A A L,k A A M,k A A O,k I Q G,k E J G,k I T A,k E J A,k D I I,k J O M,k G R Q,k D M D]),
  ([N L O Q,P L Q S,P Q S T,N D E F,P I Q R,N J M O,N D F L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k D M D,k E J I,k I L G,k B R G,k E D F,k D J R,k A T R,k G R Q,k J R J,k J R R,k E F K,k A T Q,k D A O,k D I I,k B K I,k J S R,k B K O,k J S J,k E T E,k J S L,k I G E,k J L L,k A T B]), ([P L Q S,N J M O,P B D F,P Q S T,N A B D,N D E F,P F G O,N D F L,P I K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k K E M,k K G D,k B F T,k E E Q,k E J G,k E J I,k E J K,k B R G,k E D F,k I L M,k B T F,k B F S,k I M F,k J Q D,k J R J,k B M M,k D M J,k D I G,k B O J,k J L B,k J M K,k F O G,k K I M,k K I O,k F G M,k F J F,k B Q R,k J O M,k E J A,k G L M,k I O O,k B T O,k B L F,k F I A,k G B I,k K F I,k J S J]),
  ([N D F I,P I L R,P R S T,N A B D,N B J M,P B D F,N D E F,N J M O,P I K M,N I M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k D L J,k B F T,k E J G,k I L G,k D G D,k A T R,k I L M,k A S I,k B F S,k I M F,k A T Q,k G D T,k D L F,k D M J,k D I G,k G Q J,k G E I,k D G T,k J S R,k D A B,k G B I,k I S D,k E F K,k E F L,k B T O,k J O M,k J O R,k J Q B,k E J A,k J O D,k G L M,k E Q L,k I G I]), ([P L O Q,N F K O,N Q R T,N G L O,P E F K,P F G O,P B D F,P D F I,P Q S T,N B J M,P I K M,N F I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k A S A,k B T F,k G D S,k A K R,k E B O,k E E Q,k E J G,k E D F,k J S L,k F F L,k F F M,k G B L,k F F J,k J O M,k A O O,k E K A,k E J A,k D J Q,k G Q B,k I O D,k I O F,k K D F,k F E M,k J L G,k J L R,k G D T,k G E I,k I B Q,k D L T,k D M A,k D A A,k J O Q,k E I L,k J Q J,k J R A,k J K K,k I G I,k E Q L]),
  ([N J M O,N B J M,P B D F,N D E F,P F G O,N G L O,P Q S T,P I K M,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k K G D,k D G G,k E B O,k E J G,k I L G,k E D F,k B T F,k G F F,k I M F,k A E Q,k B G K,k D I G,k G D E,k G R O,k K I Q,k B R F,k D M E,k E F R,k K I R,k F F O,k F F Q,k G D S,k K I S,k B F J,k E I I,k E I M,k I R O,k I T A,k J L S,k G D T,k J O T,k D L S]), ([N B J M,N D E F,P B D F,P F G L,N A B D,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K I B,k K I K,k B F T,k E B O,k E J G,k E J I,k A A F,k A T L,k E D F,k K I L,k B F S,k B F E,k A T K,k A E Q,k A O O,k D I G,k D A K,k D G B,k G Q B,k D G Q,k K I T,k K F M,k B M T,k D T Q,k E D K,k E I R,k E I S,k J O K,k B M R,k A L G,k G D T,k G E I,k B F J,k D B F,k D L S,k D A A,k K G O,k E I M,k D L F,k J O L,k E T K,k E T M,k G D S,k B L D,k E D E,k B L B,k K G S,k E Q G,k E Q L,k J K J,k J O E,k J Q G,k I A T,k D M A]),
  ([P J M O,P O Q S,P Q S T,P A D E,N K M O,P B J M,P L Q R,N A B D,N G L O,P I K M,N E F G],[k F R T,k B J T,k K I E,k F R Q]), ([P K O Q,N J M O,P Q S T,N A B D,N D E F,P F G O,P B D F,P I K M,P L Q R,P B J M,P F K M,P O Q S],[k A A A,k A A B,k A A M,k K E M,k K G D,k F L R,k J R O,k E J G,k J O T,k B T F,k F G M,k J L B,k A J T,k F S E,k F K Q,k A I L,k I S I,k K I O,k D M E]),
  ([N L O Q,P F K M,P Q S T,P B J M,P B D F,N A B D,N D E F,P I K M,N K M O,N G L O,N E F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E M,k B F J,k E I I,k D A M,k D G Q,k B F T,k D S L,k E E Q,k E J I,k A T L,k I L G,k I L M,k E I M,k B F S,k I L L,k A T K,k E F K,k K J B,k D I G,k D T G,k G S D,k K J D,k G R O,k J S G,k E F A,k D L S,k G S B,k F G M,k D J G,k J R J,k F S S,k D T A,k E R K,k J I D]), ([P L O Q,P A D E,P B J M,N G L O,P Q S T,P F G O,N A B D,P I K M,N E F G,N K M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k K G D,k E J L,k B F T,k D S L,k E J G,k E J I,k D R A,k I L G,k I L M,k A O O,k B F S,k J O K,k J O M,k B M J,k D D D,k K F M,k E J A,k D T J,k I O O,k F K O,k B S B,k B O S,k J O R,k B O O,k E F L,k E I L,k E F F,k G S D,k I M E,k J S E,k E R G,k A B D,k F S R,k F S S,k D A A,k D A F,k D G T,k D J G,k F J A,k F J J,k F J L,k E D A,k J R A]),
  ([N D E F,P B D F,P Q S T,N A B D,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k K G D,k K I G,k K I K,k K J A,k D S L,k E E Q,k E J I,k A A F,k I L G,k E D F,k B T F,k K I L,k I L L,k A O O,k G Q B,k D A M,k D G Q,k K J F,k B F J,k B Q J,k E F K,k E I I,k K J E,k E I M,k E M F,k E D R,k K J B,k B O L,k F K Q,k G S D,k K I M,k J I D,k G D E,k D J I,k D T A,k F S S,k J R J,k E R A]), ([N M Q S,P K O S,P F I K,N Q R T,N F J R,N G I K,N G L O,N K M S,N K M Q],[k A A A,k A A B,k B O O,k E J G,k E F F,k J O Q,k I T Q,k E I L,k J R A])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N J M Q,N D F I,P I L Q,P L O Q],[k A A A,k A A B,k A A G,k K E M,k E E Q,k I O R,k I L L,k D L G,k J G O]), ([N J M O,P B D F,P Q S T,P F G L,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K G D,k K J G,k B F T,k E B O,k E E Q,k E J I,k D R A,k I L G,k E D F,k D T G,k D T I,k I M B,k B T F,k B F S,k F D G,k F D K,k F D L,k F D M,k F D O,k B O D,k D Q K,k E D I,k K F A,k I M D,k F F Q,k I L M,k I R A,k J B O,k J D L,k D R O,k E F A,k E F D,k J R J,k F E B,k J R O,k K J I,k E F O,k D I R,k E I I,k J E F,k K J J,k B L F,k F K O,k K F L,k A E Q,k G D L,k G D D,k G T R,k D K G]),
  ([P L O Q,P J M O,N A B D,P Q S T,P F G L,N F J Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k I Q T,k E J G,k A A F,k E D F,k B E K,k F S E,k A O O,k B S K,k E L T,k G Q B,k E I D,k B O A,k K F A,k K F M]), ([P I K M,N G K O,P R S T,P J M O,N F J R,P F I K,P L Q R,N K O Q,N F J O],[k A A A,k A A B,k A A G,k K E M,k I M R,k E J I,k I L M,k J O L,k E F A,k F S A,k I T O,k E I D]),
  ([N G L O,P D E F,P Q S T,P R S T,P J M O,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B F J,k E I I,k B F T,k E B O,k E J G,k E J J,k A A F,k D R A,k I L G,k E D F,k E I M,k F R T,k B F S,k F D G,k B E K,k F D J,k F D L,k B J S,k B M L,k D Q K,k F R Q,k B O J,k K J M,k E K D,k J I L,k K A G,k E F O,k J R T]), ([N I K M,P D E F,P Q S T,N A B D,P F G L,N K M Q,N E F L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K G D,k K I L,k E B Q,k E K I,k E J M,k A A F,k A D G,k A T L,k D R A,k I L G,k E K J,k B T F,k B M S,k K A G,k A R B,k A T K,k F D J,k F D O,k E L T,k J R T,k I M Q,k J E F,k J E G,k D R J,k E F O,k D S G,k A S B,k J I L,k J D K,k E I M,k I O M,k I Q A,k I Q F,k I Q L,k F K O,k F D B,k F K S,k F D T,k A E Q,k G F O,k G F T,k G B R,k G L R,k D A J,k D J F,k B T M,k G A S,k I D O,k G G F,k D O J]),
  ([P O Q S,P G K Q,P E G K,P D E F,P J O Q,P Q S T],[k A A B,k A A J,k A A K,k F K S,k D R A,k G F I,k F D O,k G T S,k J E J]), ([N O Q S,P J M O,P O Q R,P D E F,P G L O,P I K M,N A B D,P F G L],[k A A G,k A A F,k E L T,k F K G,k K F O]),
  ([P B J M,P J M O,N K O R,P Q S T,N K M O,N G I K,N F J O,P F I K,P F G L,P O Q S],[k A A A,k A A B,k A A L,k A E S,k E J I,k F K S,k I Q A,k I Q B,k E I M,k E F F,k J O L,k J Q R,k F K K]), ([P L Q R,N K O R,P Q S T,N G I K,N F J T,P F M O,N F J R,P F I K,N K M O],[k A A A,k A A B,k E J I,k E J J,k J O L,k B M L,k J E B,k I T Q,k J Q R,k E F F]),
  ([P B D F,N A B D,P Q S T,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K G D,k K J G,k K J K,k B F T,k E B O,k E E Q,k A A F,k D R A,k I L G,k E D F,k B T F,k B F S,k F D G,k F D J,k F D K,k F D L,k F D O,k B J S,k B B Q,k D Q K,k K J L,k B Q J,k E M I,k K J O,k E M F,k I M K,k B O L,k F D R,k K J Q,k A S K,k I L M,k I M R,k K J S,k D M J,k D R O,k F R Q,k F R T,k J E J,k F E B,k E F A,k D G J,k E A D,k D I Q,k I T O,k K J T,k A E M,k G D L,k G D R,k D A K,k D R K,k K K A,k E I M,k I Q A,k E R L,k K J R,k G F I,k E I E,k G T T,k I T Q,k A F T,k E F F,k B T M,k J Q G,k G E B,k J D M,k E F T]), ([N A B D,P F G L,P Q S T],[k A A B,k A A J,k A A K,k A A M,k A A O,k K K B,k E D F,k A D G,k B T I,k A O O,k G Q B,k A F E,k A F G]),
  ([N G I K,N G L O,N Q R T,P Q S T,P G L Q,P A B D],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k B F J,k B F T,k D S L,k E E Q,k E J G,k E J I,k E D F,k E E T,k B F S,k E O A,k B M J,k A O O,k D M J,k D J G,k D J Q,k E O Q,k A M T,k E O E,k E O F,k E O I,k D E G,k A M S,k I D G,k E O J,k E F D,k G K T,k I K S,k E F F,k I I D,k J Q B,k J R A,k E I L]), ([N L Q R,P F G L,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K D,k E E Q,k E J G,k I L G,k E I M,k E M L,k E D F,k I O M,k K D Q,k K E K,k A O O,k B F J,k K K E,k D J Q,k F S E,k I L M,k E O I,k B S K,k E K J,k E I K,k B S B,k J I K,k F B S,k I L B,k D M K,k F T Q,k E O Q,k G L F,k D E G]),
  ([N I K M,P F G L,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K K D,k K K F,k D S L,k E J G,k E J I,k E J J,k A T L,k I L G,k E D F,k E E T,k A A D,k J I L,k E O A,k B M L,k A T K,k A O O,k E F O,k D J I,k B O J,k D I G,k D J Q,k G Q A,k J R J,k K E J,k E O I,k D G Q,k E K D,k I K B,k I M G,k I Q G,k E J A,k J I O,k J O M,k E G F,k E F K,k F R T,k G S D]), ([P F G L,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K D,k K K F,k K K G,k B F T,k D S L,k E E Q,k E J I,k E J J,k A T L,k I L G,k E D F,k A A R,k A A D,k I L M,k B F S,k E O A,k B M L,k A T K,k A O O,k B B Q,k D R O,k D J G,k D I G,k D J Q,k G Q B,k A M T,k E Q D,k E O D,k E O F,k E O I,k D G Q,k A M S,k G T E,k I G O,k I I D,k I K I,k A L G,k J O L,k E F F,k J R I,k J R J,k J Q M,k B T F,k E F O,k I K E,k K E I,k I I F,k J A L,k B E J,k D F Q,k D G T,k G Q J,k I O D,k E J A,k J I T,k E I I,k J R O,k E B S,k G S B,k I I B,k F S A,k E I D])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K K I,k B F T,k D S L,k E J G,k E J I,k A A D,k E D F,k A R E,k B F S,k E O A,k D G M,k A O O,k D G T,k D J G,k D J Q,k G Q A,k E O I,k E E T,k K E A,k K E D,k A M T,k I K I,k E B J,k K E B,k A K S,k J R J,k E B B,k E B F,k J R G,k K K E,k K D O]), ([P G L Q,N E J R,P K Q R,P D F O,P F O Q,P I K M,P B D I,P A B J,P M Q R,N I M Q,P E G L],[k A A A,k A A B,k A A J,k A A O,k I A F,k B F T,k I A Q,k B F S,k E R G,k G D O,k G E E,k D J G,k G M A,k I I D]),
  ([P L Q S,N I J T,P Q S T,P A F G,P I K M,N B D F,P F O Q],[k A A A,k A A B,k J L L,k K K J,k E J I,k B G Q,k J R J,k K B L]), ([N G L O,P I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E M,k K K I,k K K J,k B F T,k E E Q,k E J G,k I L M,k D D G,k D K Q,k E B A,k E B B,k B F S,k F B B,k F S I,k F T A,k F F J,k G I G,k J O M,k J O R,k J Q B,k D R O,k B T K,k E E M,k B S B,k B O K,k F E B,k K K L,k J L R,k D I R,k E B F,k I A Q,k K K K,k J O B,k F E R]),
  ([N B D F,P L O Q,N K M Q,N L O S,N E J Q,N G K O,N J R T,N I J R,N D E L,P G K M,N D J M,N F G L,N A B D],[k A A J,k D D S,k B T J,k A D G,k G J D,k A F M,k K B I,k E A Q,k I B S,k J K K,k E E I,k J Q J]), ([P D E F,P K Q R,P I K Q],[k A A A,k A A B,k A A J,k A A K,k B F T,k E B O,k D R A,k B F S,k F D G,k F D L,k D Q K,k I T Q]),
  ([P L O Q,N E J Q,P E G K,N K M Q,N L O S,N B D F,N J R T,N I J R,N D E L,P G K M,N D J M,N F G L,N A B D],[k A A A,k A A B,k K K O,k E J I,k I D D,k B M J]), ([P K Q R,P I K Q,N L O S,N J R T,P G K M,P Q S T,P E G K,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K Q,k K K I,k K K J,k B K L,k B F T,k E E Q,k E J F,k B K F,k B O J,k B O K,k D G M,k B F S,k F Q I,k G Q Q,k A O O,k F L T,k F M B,k G Q F,k G Q G,k B G F,k D J Q,k J I F,k J K I,k D D E,k D K M,k F E M,k F E K,k E A S,k F S I,k F T A,k F T B,k F F J,k G T D,k I A O,k I B B,k F I E,k E R B,k B T J,k F A I,k J O B,k J O E,k D B K,k G D D,k E G D,k E L F,k K K R,k F A E,k E E E,k E M I,k G K K,k J J A]),
  ([N D E F,P F K Q,P Q S T,P E G K,N L O S,P G K M,N J R T,P E L M,P J M Q,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K K I,k K K J,k J O B,k E E Q,k E J F,k E J I,k E D F,k D G M,k G Q Q,k B A B,k A O O,k A K F,k F L T,k F M A,k F M B,k G Q F,k G Q G,k D J Q,k E K A,k E G D,k D D E,k D K M,k F E M,k F S I,k F T A,k F T B,k F F J,k I B Q,k B T J,k E L K,k E R G,k F A I,k F I J,k J I J,k G D R,k F E K,k K K R,k G T A,k I A T,k B A S,k E M I,k J O E,k G K K,k E L F,k J J A]), ([N K Q R,P G K M,N D E G,P D G I,P Q S T,N L O S,N J R T,P E L M,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k K K I,k K K J,k B F T,k E B O,k E J F,k D R A,k I L G,k E D T,k E I E,k B F S,k B A A,k B B Q,k D I Q,k I A O,k J O B,k K K T,k A F B,k F D G,k F D K,k F D L,k F D R,k A I B,k D K M,k G Q E,k A K I,k A I A,k I Q S,k D A Q,k B T M,k E L K,k F S R,k J A A,k E R G,k E G D,k G E B]),
  ([P E J R,N G I K,P Q S T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K K J,k B B J,k B F T,k E E Q,k E J G,k E J J,k E D F,k A Q B,k A Q D,k K G D,k B E E,k B F S,k B M I,k A O O,k B K D,k B T F,k B E D,k D M J,k D R O,k A Q M,k D J Q,k F E B,k A Q O,k F E R,k D I Q,k J O D,k E D R,k E G S,k J O R,k K L A,k K K S,k E F F,k J Q M,k B L Q,k B L R]), ([P D E F,P G K M,P Q S T,N G I K,N L O S,P E L M,N J R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K L B,k B B J,k B F T,k E B O,k E E Q,k A D G,k D R A,k E E T,k B E E,k B F S,k F D G,k F D L,k B E D,k D M J,k D R O,k D Q K,k I T I,k F E B,k A S K,k F F Q,k J K L,k D I Q,k A S I,k D L M,k K L A,k I G S,k I T Q,k B D B,k E F F,k E G J,k J Q M,k I S F,k B L Q,k B L R]),
  ([N G K Q,N F G K,N J R T,P Q S T,P E G Q],[k A A L,k A A M,k A A O,k A R O,k E A R,k E B M,k J Q M,k I F D,k B L Q,k B L R]), ([P G K M,N J R T,N L O S,P Q S T,P E L M,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K K I,k K L B,k K L D,k B B J,k B F T,k E E Q,k D G M,k B E E,k E A L,k B F S,k F M A,k G Q G,k B E D,k I G B,k D M J,k D R O,k E K A,k J F R,k F E B,k A Q G,k D I Q,k D J F,k I D B,k K L E,k I A O,k I G S,k J O B,k K L A,k E D Q]),
  ([N J R T,N L O S,P I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K I,k K K J,k K K M,k B F T,k E B O,k E E Q,k E J J,k A A F,k I L G,k I L M,k K G D,k B F S,k B F F,k K L B,k B T F,k B B Q,k D R O,k B M G,k F E B,k I G O,k I I T,k D I Q,k J J G,k J K G,k J K L,k I J A,k J R K,k B E A,k B E S,k E B I,k D J F,k D J A,k A M F,k K L F,k B B R,k E G S,k B L M,k B S B,k J O D,k B F O,k B L K,k I F A,k I F D,k B D K,k D A Q,k E B M,k E G J,k I A J,k I S F,k D G M,k D Q T,k E S A]), ([N J M O,P A B J,P M R T,P B D G,P O Q R,N G O Q,N G I O,N K M T,P Q S T,N G I K,P F I K],[k A A A,k A A B,k A A G,k K E M,k E E Q,k I M D,k I L L,k E F A,k J R O,k D O G,k E G F,k G F E,k J I E,k E R K])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P D E F,N G K M,P Q S T,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K K I,k K K J,k B B S,k K K M,k B F T,k E B O,k E E Q,k A D G,k F D F,k D R A,k D S I,k E G S,k E G T,k I L M,k K G D,k B F S,k F D G,k F F J,k A K J,k F D J,k F D L,k F D O,k B S B,k A L S,k B T F,k D Q K,k A I B,k A K I,k J D G,k F R G,k F E B,k I M R,k J D L,k A I A,k J L S,k J E S,k D A Q,k B E O,k E G O,k B T M,k E M I,k F S R,k B B T,k J F D,k K L I,k E R D,k F R T,k G E M,k D O G,k E G F,k G E S,k J A B]), ([N O Q S,N B J M,P I K M,N F G L,P E F G,P O Q R,N E J R,N K M Q,N G K O,N G O Q,N G I O],[k A A A,k A A B,k A A G,k A A J,k A A O,k E I A,k D S K,k E B J,k E G F,k E E Q,k B M O,k B M R,k I I K,k A K L,k G R L,k I I J,k F M B,k G S F,k I G M,k F B L,k J I S,k G D Q,k D M G,k G R B,k G J K,k G A J,k D B E,k G A L]),
  ([N D F G,N E J O,P I K M,N G K M,N B J M,P Q S T,N G Q S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E M,k B B S,k D K O,k K K I,k K K J,k K K M,k K L J,k D L D,k B F T,k E E Q,k B F R,k E G S,k I L M,k D B E,k K G D,k D G M,k B F S,k D L E,k B S B,k K L B,k A B J,k B T F,k F M E,k G S O,k G S Q,k I A J,k F R G,k I G D,k J L R,k J L S,k F B S,k J E S,k I A D,k E M I,k G A E,k B F Q,k J F D,k D J G,k A S E,k K L K,k G T E,k G R L,k E G O,k F R T]), ([P J M R,P F L Q,P Q S T,N G K M,P I K M,N G Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K I,k K K J,k B B S,k K K M,k K L J,k B F T,k E E Q,k A A F,k D D R,k E A M,k E D F,k E G S,k I L M,k K G D,k D G M,k E J R,k A O O,k B L O,k B S B,k A D A,k K L B,k B T F,k F M E,k D J Q,k B L J,k F R G,k F S O,k F K Q,k F L Q,k J M S,k J L S,k J E S,k A E Q,k G E G,k F E L,k B A S,k E M I,k D A K,k G D D,k A J K,k G S O,k G S Q,k K L L,k J F D,k E R R,k B T S,k F F J,k K L K,k B T J,k A F M,k G K M,k G M G,k I B A,k F R T,k A E T,k E G O,k G F R]),
  ([N K M T,N G K M,P Q S T,P J Q R,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E M,k D S J,k J F T,k K K I,k K L J,k E E Q,k E J I,k I L M,k D G M,k J R J,k A L S,k E B F,k F E B,k J F G,k D J F,k E E J,k K L M,k B L F,k I F D,k I A J,k E B M]), ([N G L Q,P O Q S,N G K M,P Q S T,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E M,k K K I,k K K M,k E E Q,k A A F,k D S I,k I L M,k D D I,k E B F,k A L S,k F B B,k J R T,k F E B,k J L D,k D I S,k E G O,k G R T,k F R T]),
  ([P K M O,P F L Q,N E J O,N G M R,P Q S T,N I M R,P E F G,N I M Q,N B J M,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k K K J,k B I A,k G T E,k J G T,k B F T,k E E Q,k A K B,k A A F,k E L A,k B G S,k B F S,k F M E,k A K A,k E A D,k B F M,k D J G,k J L D,k F E B,k G D R,k F E I,k I A D,k I A E,k E B M,k A F M,k I E L,k B T J,k D J F,k F F J,k J G E,k D K S,k G S R]), ([N B J M,N G K M,P Q S T,N E J O,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K I,k K K J,k B B S,k K K M,k K L J,k E E Q,k B E R,k D S I,k E A M,k E D F,k E G S,k I L M,k K G D,k D G M,k B E Q,k A E Q,k B S B,k K L B,k B T F,k F M E,k G S O,k G S Q,k G B R,k G D D,k F R G,k J L R,k J L S,k J E S,k E M I,k J F D,k D J B,k K L K,k A K L,k K L Q,k F O O,k J F A,k E E J,k B A Q,k K L R,k E G O,k F R T,k G R L,k G R Q,k D L A,k A F M,k F F J,k B T J]),
  ([N G K M,P J Q R,P I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k B B S,k K K I,k K K J,k K K M,k K L J,k K L O,k E E Q,k B E R,k D S I,k E D F,k E G S,k I L M,k K G D,k D G M,k B B L,k B E Q,k A O O,k B S B,k A L S,k B T F,k F I T,k F L T,k F M E,k D D D,k D J Q,k B S D,k F R G,k F E B,k J K B,k J L S,k B F M,k J E S,k F E L,k E M I,k G S O,k K L S,k J F D,k F K O,k F K Q,k I A J,k J I E,k E B M,k E G F,k I F D,k K L Q,k D J F,k J F A,k E E J,k G K Q,k I A L,k B T J,k D A D,k F F J,k A B D,k D K S,k D L A,k G S R,k G R L,k J G E,k E R F]), ([P B J M,N L Q S,P Q S T,N D E G,N F G K,P G L Q,P M Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K K J,k B F T,k E E Q,k I L G,k B F S,k B B Q,k D D E,k D I Q,k D K M,k F T A,k F F J,k E R G,k B T J,k I A O,k I A Q,k E A R,k A G A,k J Q M,k A F M,k D K J,k E R K,k I A L,k I F G,k E E J]),
  ([P O Q S,P M O R,N I J T,N G I M,P K Q S,P Q S T,P E G K,N E J R,N F G K,N M R S],[k A A G,k A A M,k A A O,k K K J,k F O Q,k E G E,k J O T,k J Q M,k D D F,k E A O,k F S I,k G R S,k I G R,k F I K,k F R T,k J Q R,k D O S,k J L M]), ([N F L Q,P I L Q,N G I M,P Q S T,N F G K,N G I K,P G L O,N K M S,P G K M,N I J T,N I J O,P G L Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k K K J,k K L B,k J L L,k B B J,k E J O,k B F T,k E E Q,k E J G,k E J I,k E J J,k E J K,k E E J,k K G D,k D M E,k D R J,k B E E,k A O O,k B F S,k B M I,k J B B,k B M L,k I G T,k J F A,k J I G,k B T F,k B E D,k D J Q,k D R O,k B Q O,k A L F,k A Q F,k J L S,k F E B,k E A E,k E D R,k J O R,k A G A,k D A Q,k D I Q,k K M A,k G T A,k K L F,k A F T,k I G S,k J O L,k B M F,k B T M,k E A R,k E T F,k G E D,k J L G,k K M B,k J E O,k B Q B,k E E E,k I J F,k G K G]),
  ([N L O Q,N D I M,P D F L,P M O Q,N I J R,P F L Q],[k A A L,k B A S,k E M I,k G K K,k J J A]), ([P L O Q,N K Q R,N Q R T,N F G K,N L O S,P E G K,N E J Q,P E F L],[k A A A,k A A B,k I B S,k E J I,k E E I,k B M J,k J R A,k I D D,k E A Q]),
  ([N O Q S,P F L O,P D F L,N E J R,P O Q R,N B J M,P E F G,N I J R,P E G M,N E J Q,N G O Q],[k A A G,k A A J,k A A O,k E B J,k E J B,k A A F,k G Q F,k K K I,k E L T,k A I B,k F O R,k J J A,k B D I,k G R E,k E G F,k G D O,k I I J,k G J I]), ([P E J O,P J M Q,N G I M,P Q S T,N I J O,P M Q R],[k A A B,k A A J,k A A K,k A A M,k A A O,k E D F,k A O O,k D J Q,k F E K,k F E L,k J I J,k J M R,k E G D])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P G L Q,P E F G,P Q S T,N L O S,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K K J,k K K M,k K L G,k B F T,k E E Q,k A K B,k F M F,k A A F,k A T L,k I L G,k E D F,k G Q F,k K G D,k B F S,k F A J,k F L T,k F M A,k F M B,k F M E,k A K A,k K L B,k B F F,k E J R,k A T K,k A O O,k B M D,k B B Q,k E K A,k F E B,k A O S,k D B T,k D J Q,k B M E,k A Q G,k K L T,k D I Q,k A O K,k F E S,k I B L,k G Q G,k A M D,k I D B,k I J E,k B D G,k D D E,k D K M,k A K K,k A M B,k A M F,k E L K,k J L L,k K M D,k F S I,k F T B,k E T G,k F F J,k I G L,k K M A,k D B F,k B T J,k G D Q,k G D R,k G E E,k D B B,k A F M,k D B K,k G L T,k I A L,k J L G,k F A I,k K M I,k E A R,k I B A,k I G S,k E D T,k K M F,k B A G,k B A S,k E M I,k G J G,k G K M,k I I A,k K M G,k F D B,k F R T,k J M A,k E F T,k I A G,k G B A,k G A T,k G M B,k G I S,k I I I]), ([P E F G,N L O S,P I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K K I,k K K J,k K K M,k K M J,k E E Q,k E J I,k A K B,k A A F,k G Q F,k K G D,k E B E,k E B F,k F M E,k A K A,k B T F,k B Q T,k J O S,k J R T,k F E B,k J L S,k J L D,k D I S,k J O L,k G R T,k B J F,k F R T,k E F T]),
  ([P I M O,P D E F,N G I K,P Q S T,N K M O,N I M Q,P F I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A T F,k F L F,k B B J,k B F T,k E E Q,k D R A,k A T E,k B E E,k B F S,k F D J,k F D L,k F D O,k F D T,k B E D,k D Q K,k D R O,k I M O,k J D M,k F E B,k E G D,k J Q G,k D I Q,k J E F,k E F F,k G T M,k I T Q,k E I E]), ([P G K Q,N F M Q,P M Q R,P A B J,P D E F,P E G K],[k A A J,k A A O,k G T M,k I A O,k G D L,k E R G]),
  ([N G I M,P G K M,P B D G,P D E F,P Q S T,P A B J,N K M T,N G I K,P M Q R,N I M O,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k B D J,k D R S,k E F T,k B F T,k E B O,k E E Q,k E J G,k F D F,k D R A,k B F S,k F D G,k F E B,k J E M,k F D L,k F D O,k D Q K,k D Q O,k D I Q,k D Q G,k J A A,k E G D,k J E R,k J E F,k E M I,k K M M,k E I E,k I T Q,k E F F,k E F G,k J Q M,k B Q I,k J D O,k J D J,k J F D,k K L I,k E R D,k F R T,k G E D,k B Q B,k D O G,k G O T,k A J D]), ([N L O S,P I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K I,k K K J,k K K M,k K L G,k K M K,k B F T,k E B O,k E E Q,k D R A,k I L G,k I L M,k A K J,k D B M,k D F A,k D G M,k B F S,k A K I,k F A K,k A D E,k F D G,k F D J,k F D K,k F D O,k K L J,k B B Q,k D M J,k D R O,k F F J,k D Q K,k D Q G,k F E B,k A I B,k A S K,k I M R,k I R A,k J D L,k A R M,k A G A,k D A Q,k A I A,k E L K,k A R K,k D K G,k F S R,k B T M,k J A A,k K M L,k K M O,k G E B,k E R G,k I A S,k I O Q,k E M I,k E F F,k J Q G,k J Q M,k E R F,k E R K,k G R R,k J F F,k K L I]),
  ([P I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K J,k K K M,k K M Q,k B F T,k E E Q,k E J G,k I L G,k E D F,k I L M,k K G D,k B F S,k I L L,k J O R,k J Q B,k A O O,k K L B,k B T F,k B B Q,k D M J,k D R O,k D J Q,k B S I,k F E B,k B S G,k D I Q,k I G S,k B D B,k J F M,k J F L,k J K A,k B L S,k F E S,k I J I,k A G A,k D I S,k A F T,k B D G,k B T M,k F I A,k J L G,k J L L,k J E O,k B Q S]), ([P B J M,P A B J,N I M O,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K K I,k K K J,k K M R,k E B O,k E E Q,k E D F,k A R E,k B G A,k E E T,k E K J,k A O O,k B S B,k E R J,k G Q A,k E R I,k D F A,k D G M,k I O L,k A D E,k F D G,k E G J,k F F J,k D Q L,k I S F,k A I B,k J G O,k D Q T,k A I A,k E M I,k J K Q,k J K T,k B T M,k J I E,k E R A,k E R F,k G D A,k I M A,k D M Q]),
  ([N D E G,P G I M,P Q S T,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K K I,k K K J,k K M R,k E B O,k D R A,k I L G,k I L J,k G Q F,k A R E,k E K J,k D I O,k A F E,k A K J,k D G M,k B S B,k A I B,k A K I,k F D G,k F D O,k F R M,k A I A,k D A Q,k D Q L,k J E F,k B T M,k F S R,k J G R,k K M S,k E M I,k A E Q,k G D L,k G E B,k J I O,k G B Q,k G T L,k D M Q,k D R D,k D M R,k G Q R,k J K T,k B B B,k J D S,k E K D]), ([P D E G,N I M O,P Q S T,P K Q S,P E G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K K J,k K M R,k A F S,k E E Q,k G B R,k I L G,k E D F,k K G D,k B G A,k E K J,k F E B,k F K E,k A E Q,k B T F,k D R Q,k B K B,k I O I,k F K Q,k J G M,k D S D,k E M I,k J K Q,k J K T,k J I E,k F F B,k F K A,k D S B,k D T Q,k I M A,k B K T]),
  ([P I M O,P D E F,N E G L,P G I K,P B D G,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K E M,k B J B,k B B K,k D R A,k E D F,k I L M,k F D J,k E K D,k I M O,k D M O,k D R T,k G D A,k F E B,k E Q T,k D A Q,k F S R]), ([N D E G,P Q S T],[k A A B,k A A G,k A A K,k A A M,k A A O,k K K I,k K K J,k K M R,k D R A,k E D F,k K G D,k B I I,k E E T,k E K J,k A O O,k B T F,k B I G,k G Q A,k J S F,k A F E,k A K J,k D G M,k B J J,k A I B,k A K I,k A I A,k D A Q,k B T M,k F S R,k K O B,k K M S,k K M T,k A E Q,k D M M,k G D A]),
  ([N B J M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K K I,k K K J,k K M R,k K O D,k E B O,k E E Q,k D R A,k I L G,k E D F,k A R E,k K G D,k D S Q,k E B R,k E E T,k E K J,k A D J,k G D M,k A R A,k F E B,k A E Q,k B T F,k A R B,k B S B,k A K E,k A K A,k D R Q,k G B R,k G B S,k G D A,k J S F,k F R M,k F E E,k D G T,k D S I,k A F J,k J G R,k J G L,k F D J,k F D L,k E M I,k I E F,k I M Q,k J I O,k E K D,k D L L,k D M Q,k A Q R,k A R J,k I M A,k A M J,k I T M,k F R T,k D S K]), ([P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K K I,k K K J,k K M R,k K O D,k K O E,k D G G,k E E Q,k D R A,k I L G,k E D F,k A R E,k K G D,k B I I,k E B R,k E E T,k E K J,k E K K,k A D J,k A E L,k F E B,k A E O,k B T F,k B I G,k A R B,k B S B,k A K A,k A M A,k B S G,k F K Q,k D S A,k F J S,k F K O,k F L A,k D G T,k I R R,k F Q L,k I O L,k F D O,k K O B,k D S E,k B I J,k D S D,k J K R,k B I S,k J D I,k K O A,k D S G]),
  ([P B J M,N I M O,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k D R S,k D R M,k B F T,k D R A,k I L G,k G Q F,k I L L,k B F S,k D I O,k D R Q,k D R R,k A K D,k B B Q,k D R O,k A F G,k F E D,k D Q G,k I L M,k F D K,k F D O,k E G M,k E K J,k J I L,k I Q R,k E M L,k E K O,k F K Q,k B O J,k B L F,k I R R,k J G R,k D S E,k E M I,k J K R,k J L A,k J I E,k J D I,k K A G,k D S B,k E G O,k I M A,k B K T]), ([P D E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k B F T,k E B O,k E E Q,k A A F,k A D J,k D R A,k I L G,k E D F,k B F S,k A R A,k F E B,k A K E,k A K A,k A M A,k D R O,k D R Q,k D R R,k E M T,k A K B,k A L T,k A R D,k I L M,k A F G,k A K G,k B I I,k D S Q,k E K J,k J I L,k F D J,k F D L,k F D M,k F D O,k D R I,k B I G,k B S B,k E A G,k E M L,k I M M,k D S A,k B S D,k J D A,k J E G,k I M O,k B O L,k A Q L,k K O G,k J G R,k A E Q,k G D L,k G D R,k G E B,k G E L,k E M I,k G B Q,k G B R,k G B S,k A G G,k J I O,k D R D,k D S G,k D A T,k B T R,k D J M,k D M Q,k G E D,k I M Q,k F S F,k I D R,k I M A,k E K D,k E K E,k F B L,k F S A,k G A B,k D Q A,k E K M,k G F A,k I T K,k J A D,k D M T])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P B D G,P J M O,N K M O,N I K O,N B J M,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k E E R,k E K D,k E K E,k E K F,k E J L,k A T L,k D L O,k I L G,k E K J,k B L D,k B L E,k A E Q,k A O O,k A T K,k D I O,k B S B,k B L M,k G D A,k G D B,k G D F,k D J Q,k G Q A,k B S D,k D B I,k D M K,k D M L,k A D O,k A D Q,k A J A,k F E Q,k B O L,k A B K,k J I L,k F G I,k A B O,k J G R,k E M L,k E M I,k F B T,k F S A,k J A E,k J I O,k E K M,k D M Q,k G Q R,k G S J,k I G Q,k I M G,k G A D,k D Q A,k G A G,k D I G,k G A I,k G E I,k I G G,k F S G,k D A A,k D L S,k B T R,k G A A,k I I K,k G E R]), ([P G I O,P F K M,N A J M,N D F G,N B J M,P D G I,N E M O,N F K O],[k A A J,k G J R,k G K D,k F T Q,k G D T,k B T I]),
  ([N A B D,P G L O,N F K O,P F K M,N B J M,N B D G,N D F G],[k B T M,k B T I,k G K E,k G D T]), ([P R S T,N I O Q,P M R S,P D I K,N A J M,N B J M,N B D G,N D F G,N E M O,P F G L,N K M O,N E J R,P E F K,N L O R,N I K O,P M O R,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A O T,k B J T,k F S A,k E J L,k I L G,k A O Q,k E I K,k E K M,k A D B,k D E E,k D J Q,k I M I,k I G G,k K O K,k K O L,k E G I,k E O I,k F T J,k F T Q,k I L D,k D E R,k G O A]),
  ([P A B D,N I L Q,N E M O,P I L O,P D I K,N A J M],[k A A J,k A A K,k A A M,k F T Q,k E D F,k G K B,k A D B,k D E Q,k F T J]), ([P O Q R,P E F K,P J M O,N B J M,N I K M,P F G Q,P F G L,N K M O,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k D O K,k E E R,k E K D,k E K E,k E K F,k K O J,k E J L,k E J G,k I L G,k B I I,k E K J,k J I O,k F B L,k F L O,k B L E,k A O O,k J O M,k A J O,k B L M,k D G B,k D J Q,k G Q A,k E F K,k G I J,k F E Q,k J I K,k I I L,k K O M,k E J E,k E K Q,k E M L,k I S R,k J I L,k G E I,k E F Q,k K O O,k D A A,k B T I,k B T Q,k G D T,k G O J,k I J B,k E Q M,k J O I,k B R B,k B R D]),
  ([N A B D,P G O Q,N F K Q,P F K M,N B J M,N B D G,N D F G],[k B T O,k B T I,k G L M,k G D T]), ([N D E F,P J M O,N I K M,N B J M,N K M O,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k D O K,k E E R,k E K E,k E K F,k K O J,k E J L,k E J J,k A T L,k I L G,k E K J,k B L D,k B L E,k J M G,k A O O,k A T K,k D I O,k B S B,k B L M,k D J Q,k G Q A,k D I G,k B S D,k F E M,k F E Q,k A F E,k D G M,k D G Q,k D G R,k B O L,k I D A,k K O Q,k E K O,k E J A,k E M I,k E M Q,k I G I,k I Q G,k J G R,k F B T,k K O R,k A D B,k E O I,k F T Q,k F T J,k I K B,k I L D,k D E O,k J R K,k G M T,k E F R]),
  ([P R S T,P D G O,N D E I,N I K M,N D E L,N E F M,P E G L,P M O R,N F J T,P F K M,P J M O],[k A A B,k A A G,k A A K,k A A L,k A A M,k K O F,k F S A,k I L G,k E K J,k B T D,k A M A,k J E G,k J S F,k B B D,k B B G,k G Q R,k G T L,k E G I,k E G J,k I D R,k I D S,k D J M,k G K S,k J I O,k E J A]), ([P J M O,N I K M,N B J M,N K M O,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k D S M,k E K D,k E K E,k K O J,k K O S,k E J L,k E J G,k D R A,k I L G,k G D L,k A A D,k A E Q,k F D L,k F D O,k B T M,k B T O,k G B Q,k G B S,k G D D,k D R B,k A F T,k K O T,k E M L,k E M Q,k J I L,k J A E,k J O M,k D J I,k E F K,k G R A]),
  ([N R S T,N J M O,N D E I,N I K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k E J G,k I L G,k E M L,k E M Q,k J I L,k J O M,k D J I,k E F K,k G S D]), ([P I L O,N A B D,N J M O,N B J M,N I K M],[k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k G F B,k D S Q,k E D F,k E E T,k E K J,k A Q A,k G S D,k I M A,k A E Q,k B S B,k A G K,k G B S,k B S D,k A J S,k D J I,k B O L,k B T T,k J I L,k J G R,k A E A,k E I M,k E M I,k B F J,k J I O,k G K O,k D M Q,k B T M,k G D A]),
  ([N A B D,N J M O,N B J M,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k D A L,k K Q D,k E J G,k G F B,k D R A,k I L G,k B I I,k E D F,k E E T,k E K J,k D J R,k A B A,k G S E,k I M F,k D M K,k E F K,k E F L,k A E Q,k G E F,k J O M,k J Q B,k G D A,k G I J,k E J A,k E M Q,k B I R,k B O J,k B T O,k B T I,k B G E,k A G B,k G F D,k E K A,k I A R,k I B I,k A I D,k B L F,k G D Q,k I Q G,k F B T,k J O D,k D B B,k G L A,k K O R,k F E R,k I G I,k D I G,k E S I,k G A D,k J E G,k I D T]), ([N I L O,P A B D,P D I K,P R S T,P M R S,P J Q R,P F G O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k E J G,k E J J,k A A D,k A T L,k I L G,k B S B,k E D F,k A T K,k E F K,k B S D,k A O O,k D I G,k J O M,k B O L,k D J Q,k E J A,k E O I,k I O O,k I Q G,k I L D,k B L F,k I K B,k F B T,k J R K,k A D B,k F T Q,k E F R,k F T J,k G M T,k D E O]),
  ([N I K M,N K M O,N B J M,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k B I B,k D O K,k D S M,k E E R,k E J L,k D R A,k E K J,k K Q A,k A E Q,k A O O,k B S B,k D J R,k K Q E,k G B S,k G Q A,k B S D,k E M R,k E O E,k K Q B,k B O L,k D G M,k D G Q,k D T O,k I M B,k K Q F,k G S D,k J G R,k D J I,k B F J,k J I L,k E I M]), ([P L Q R,P D L M,N B D G,N J M O,N E K O,N D E K,N O R S,N L O Q,P A B D,N I M S,P M R S,P R S T,P I L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E M,k D K A,k B J M,k B J A,k B F T,k D S L,k E E Q,k A A D,k E M I,k J I L,k D J R,k I M E,k B F S,k E O A,k I L L,k J J B,k E O I,k D G T,k D J G,k J I D,k I L D,k G Q J,k F B T,k D D J,k F T Q,k F T S,k G A J,k D E T,k A B Q,k G O B,k E I K,k G J M,k I L O,k D E I,k D B M,k J F A,k G Q F])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P E F G,P M R S,P A B D,P R S T,N B D G,N O R S,N I M R,P O Q R,N J M O],[k A A G,k A A J,k A A O,k A D I,k D J R,k G Q F,k G R L,k E O I,k J F D,k E B L,k I L D,k D E L,k D F M,k G M R,k I F B,k F T Q,k F B T]), ([N J M O,N L O Q,P R S T,N D E K,P A B D,P E I M,P I K M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E M,k K O F,k B F T,k E B O,k E E Q,k A A F,k A A R,k E O B,k A A D,k E M I,k D J R,k G S D,k I L M,k I M E,k E M J,k B F S,k E O F,k E O I,k A G I,k D J I,k D G T,k D J G,k D M J,k D K F,k E O T,k G Q J,k G S B,k I K I,k E O Q,k E B S,k E B T,k I I K,k J O T,k J Q E,k J R Q,k B S I,k F Q B,k I I D,k B S G,k K Q J,k I K L,k D F A,k I L O,k I O B,k E I K,k E I M,k I F F,k K Q I,k F B T,k D E S,k G A J,k F T L]),
  ([P L Q R,N D E M,N L O R,N B D G,N E M R,P J M O,P R S T,P F G L,N F J R,N K M O],[k A A A,k A A B,k I T L,k E J I,k D E I,k J O L,k A Q S,k F S A,k G J T,k E I K]), ([N A J M,N E M R,P J M O,P R S T,P E F M,N K M O,N F J R,P A B D,P I K M,P F G L,N L O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O I,k E J L,k B F T,k D S L,k E E Q,k A A F,k A A R,k F T Q,k A T L,k I L G,k E M I,k A Q B,k I L M,k A D B,k A O O,k B F S,k E O A,k B Q J,k F T T,k D K L,k A T K,k F T M,k D D D,k D J Q,k G Q B,k B B Q,k D M J,k D J G,k E M F,k D F I,k D E T,k A B D,k E O I,k A F E,k E O Q,k A Q T,k B O L,k G O B,k D E F,k K Q L,k G L E,k E I M,k E I E,k G L F,k I O M,k I Q F,k I I D,k D E J,k E R G,k G A I,k I O B,k G Q J,k D B R,k F S M,k J A B,k D E M,k G M S,k E F I,k J Q I,k I K D,k I Q L,k I T E,k A Q R,k G K A,k K O M]),
  ([N J M R,P F G L,N K M O,P J M O,P J Q R],[k A A A,k A A B,k A A L,k K E M,k B L D,k B L F,k E J I,k I O M,k J O L,k E I M]), ([P O R S,P G L Q,P J M O,P R S T,P O Q R,N G I K,P F G L,P A B D,N K M O,P E F M,N D E K,N I M O,N K M T],[k A A A,k A A B,k A A J,k A A L,k A A O,k F S A,k D J S,k B G J,k B F T,k B R Q,k D O T,k J I R,k A O M,k B F S,k I Q L,k B G M,k D J Q,k A L Q,k E K A,k E O D,k E O I,k A L B,k I K D,k I L F,k I Q A,k J Q I,k B L T,k E F I,k F D D,k A D D,k G A Q,k F T R,k G O F,k D E M]),
  ([P G L Q,P F G L,P J M O,N K M O,P A B D,P I K M,P R S T,N L O Q,N D E K,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k B F J,k D J S,k B F T,k E E Q,k A A D,k A T L,k D D K,k I L G,k E M I,k I L M,k E M J,k I M I,k A O M,k B F S,k A T K,k D J Q,k B B Q,k D M J,k D I G,k E O F,k E O I,k E O Q,k A L G,k I K B,k D E F,k K Q Q,k E K S,k I G K,k I Q L,k F B L,k I I L,k J M J,k F T Q,k F B G,k G J S,k K Q M,k E I D,k I L D,k I G G,k J O T,k I Q I]), ([P F G L,P J M O,P R S T,N K M O,P A B D,P I K M,N L O Q,N D E K,N I M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k D J S,k K Q R,k E J I,k A A D,k A T L,k D R A,k A O M,k E I M,k E I O,k A T K,k D J Q,k J O L,k J O S,k D I G,k E O I,k B L D,k A L G,k I L D,k F B T,k J O D,k K Q M,k I K A]),
  ([N L O Q,P R S T,P A B D,N I M O,P I K M,N K M O,N D E K,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k D J S,k B F T,k D S L,k E B O,k E E Q,k A A D,k I L G,k E M I,k I L M,k E M J,k A O M,k B F S,k E O A,k D J Q,k B B Q,k D M J,k D J G,k D J J,k E O F,k E O I,k E O Q,k K Q K,k D E F,k K Q S,k A R E,k D G M,k D G T,k G Q F,k G Q J,k E F T,k E G A,k D L F,k F B L,k I I L,k F S A,k E O M,k F T Q,k D D S,k G J S,k G J O,k E I D,k E B L,k I I B,k E B S,k J O T,k F Q B,k I L D,k J F D,k G M R,k D E L]), ([N F G L,P J M R,N B D G,P A B D,P R S T,P L O Q,N I M Q,N L R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k E B I,k E J G,k A A D,k E D F,k D G M,k K B I,k A O O,k G Q F,k J O R,k D J Q,k J E R,k F B T,k E O I,k D E G,k F T Q,k I L D,k G M Q]),
  ([P R S T,P I L O,P I K M,P A B D,N I M O,N K M O,N D E K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k D J S,k K Q T,k B F T,k D S L,k E E Q,k E J G,k E J J,k A A R,k A A D,k D R A,k I L M,k B T D,k A O M,k B F S,k E O A,k I L L,k J O M,k D J Q,k D M J,k D J G,k D J J,k J G O,k B S Q,k E J A,k E O E,k E O F,k E O I,k E O Q,k E Q D,k B S S,k D T O,k I D F,k I K I,k B L F,k I G F,k E L K,k J R K,k I R D,k I I I,k D G T,k K R A,k A E E,k G Q J,k G Q B,k I Q T,k D F B,k E I L,k I O D,k J Q B,k I I D]), ([N E F I,N A J M,P M O R,P A B D,P I L O,N R S T,N F M R,N A E F],[k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k D B O,k D B Q,k F S M,k E M L,k E D F,k I L I,k J A K,k J A L,k A O O,k D E M,k E M K,k D J Q,k K O O,k E O G,k I J M]),
  ([P E M O,N R S T,N E J R,N G I K,P E I K,N K M Q,P M O R,N E J S],[k A A L,k I J M,k E M Q,k E L Q,k I I L,k I I B,k B M R,k E F A]), ([N O R S,P F G L,P E I K,N R S T,P I K M,N D E F,N E J R,P I L O,N F M R,N E J S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E M,k E J D,k E L Q,k E M K,k E J G,k F E G,k E M L,k E M Q,k I L M,k I I B,k I I E,k J A F,k J A K,k J A G,k J O M,k E F A,k G I K,k D G T,k B F I,k E I J,k G Q J,k D L A,k J R E,k I R I,k I J K]),
  ([P G K O,P O R S,P M O R,P A B D,N E M O,P D G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k E O R,k G J S,k B F T,k I L G,k A D I,k F T Q,k B F S,k F B M,k B B Q,k G R S,k D F K]), ([P F G L,P M O R,P A B D,P I L O,N R S T,N F M R,N F M O,P I K M,P E L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O I,k B F T,k D S L,k E E Q,k I M T,k A A R,k A A D,k A T L,k E J E,k E L R,k E M L,k E D F,k A T T,k I L M,k B F S,k E O A,k A T K,k B O J,k J A G,k A O O,k E D J,k B B Q,k D M J,k D J G,k D I G,k D I S,k D G B,k D J Q,k G Q B,k E O Q,k A M G,k E Q K,k E O G,k D G R,k D E F,k K R E,k K R F,k I S R,k I J J,k K R G,k B F B,k E I F,k I J K,k I R J,k G Q J,k J S R,k F B M,k G A I,k K R D])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P I L O,P A B D,P I K M,N D E L,N K M O,N I M O,N D E K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O I,k D J S,k K R B,k B F T,k D S L,k E E Q,k E J G,k E J I,k A A R,k A A D,k A T L,k I L G,k I L M,k A O M,k E L M,k E L R,k E M L,k E M Q,k B F S,k E O A,k A T K,k D I O,k D J Q,k B O J,k J O L,k J O M,k D M J,k D J G,k D J J,k D I G,k E Q B,k E O F,k E O G,k D K F,k E O Q,k A L G,k I J L,k K R E,k I G K,k I J D,k K R I,k D G M,k E B A,k G Q F,k E F T,k J F A,k D E I,k D F L,k G J T,k G R T,k F T Q,k F B L]), ([P A B D,N K M O,N I M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K Q G,k E J L,k B F T,k D S L,k E E Q,k E J G,k E J J,k A A R,k A A D,k A T L,k I L G,k I L M,k A E Q,k A O O,k B F S,k E O A,k A T K,k G D D,k D J Q,k D M J,k D J G,k D J J,k D I G,k E O E,k E O F,k E O I,k E O Q,k E Q D,k A M S,k I D F,k I K I,k A L G,k E O J,k E L K,k K R J,k I I I,k D F Q,k E F K,k E F L,k J O M,k J O R,k J Q B,k E J A,k E M Q,k I I D,k I L D,k J R K,k E F R,k I F E,k F B T,k K R A,k F T Q,k F T T,k G Q B,k G M T,k D F B,k D E O,k I O D,k I Q G,k G Q J,k G A I,k F S M]),
  ([N I L O,P E I M,N B J M,N D F G,P I K M,P E F K,P R S T,P F G O,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k A M S,k B T I,k B F T,k E J G,k I L G,k B T D,k A O M,k G D Q,k B F S,k D M K,k E F K,k E F L,k A O L,k D J Q,k J O M,k J O R,k J Q B,k A O K,k E J A,k F Q B,k J S F,k B O J,k D B B,k I O O,k B J J,k I Q G,k B L I,k I O F,k G E I,k J O D,k G D S,k E T E,k D L F,k I G I,k G Q J,k K O R,k G B I]), ([P L O Q,N I M Q,P B D F,P I K M,P F G O,N B J M,N D E F,P I L O,N F M Q],[k A A A,k A A B,k A A L,k A A M,k A A O,k I R G,k B F T,k E J G,k D G T,k B F S,k J O M,k G Q J,k E J A,k D L F,k I O F,k G D S]),
  ([P G L O,P B D G,P I K M,P E F K,N B J M,P F G L,P B D F,P M O Q,N K M O],[k A A A,k A A B,k A A G,k A A O,k K E M,k K F T,k I M I,k B F T,k I L M,k G E I,k B F S,k D L F,k D M J,k G Q J,k G B I]), ([P B D G,P E I K,N D E F,P R S T,P F G L,N K M O,N B J M,N I M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E M,k K Q G,k K R K,k E J L,k B F T,k E E Q,k E J G,k A T L,k D L O,k A M T,k G E K,k I L M,k A E Q,k A O O,k B F S,k A T K,k G D F,k G D G,k D G B,k G Q B,k D M J,k D I G,k A D O,k A D Q,k D G Q,k F G S,k F G T,k G E B,k K R L,k E K A,k E F T,k F G G,k K R O,k A J F,k D B J,k D O B,k D O D,k F S K,k I R D,k J I T,k J J K,k J Q B,k D G T,k D O F,k E Q K,k G Q J,k I I D,k I O D]),
  ([P L O Q,N G L O,P I K M,P F G O,N B J M,N D E F,P I L O,P R S T,P E I M,P B D F],[k A A A,k A A B,k A A K,k A A L,k A A M,k K O F,k A M S,k E J G,k A T L,k B T D,k J O M,k A T K,k B S Q,k D I G,k B S S,k A L G,k E I L,k J J Q,k J O R,k F O M,k F Q B,k J S F,k B J I,k B B G,k K R M]), ([N F I M,P M O R,P R S T,P F L O,N G L O,N D E F,N I M R,P L Q R],[k A A O,k I R M,k I R O,k E I K,k D I I,k F S A,k G R Q]),
  ([N G L O,P I L O,P R S T,N D E F,P I K M,N B J M,P B D F,P E I M,N K M O,P F G O],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k A M S,k K R R,k E J L,k B F T,k E J I,k A T L,k B F J,k A E Q,k B F S,k A T K,k E I M,k E I O,k G D E,k D I G,k J O L,k J O S,k D M D,k A L G,k F Q B,k F O M,k K R S,k A T T,k B B D,k A S I,k G D S,k G E I,k D L F,k G Q J,k D F D,k J S R,k I T R,k F S A,k E I K]), ([N F M R,N O R S,P F G L,P L Q R,P F I K,P I K O],[k A A A,k A A B,k K O F,k J A G,k J A I,k E J I,k E I O,k J Q A]),
  ([P F M R,P O Q S,N F M O,P J M O,P F G L,P R S T,P A B J,P B D F,P D F M,P E F M],[k A A A,k A A B,k A A M,k K O F,k F G Q,k G G L,k E J I,k E R S,k J O S,k J M J,k E I O,k I Q L]), ([P G L Q,P O Q R,P F I L,P D G L,P E F O,P B D F,P R S T,P A B J,P J M O,P O Q S,P F G L,N F M R,N F M O],[k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O F,k J A G,k I Q L,k I L G,k E D F,k B T D,k B R Q,k J M J,k A O O,k B R I,k F S A,k E R S,k D D D,k B R J,k F A S,k E F S,k I G M,k J B J,k G L S,k G G M]),
  ([N L O Q,P J M O,P R S T,P F G L,P F I K,N K M O,P F I L,P D G L,P E F O,P B D F,P A B J,N F M O,P D F M,P E F M,N G I K,P E F K,P F K O],[k A A A,k A A B,k A A L,k K O F,k E J I,k E M I,k E M J,k F O E,k K S B,k E F A,k K S D,k E I M,k J O L,k K S A,k F S A]), ([P E I K,N D E F,P R S T,N K M O,P F G L,N E M O,N B J M,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A O,k K E M,k K O F,k K O I,k K Q G,k K R K,k K R Q,k E J L,k B F T,k A T L,k A M T,k I L M,k B T M,k A E Q,k A O O,k B F S,k A T K,k A M S,k D A K,k G D D,k D G B,k G Q B,k D I G,k A F T,k A F E,k D G Q,k A L G,k B T I,k K R L,k K R T,k G J F,k G J T,k G R T,k I L R,k I M I,k A L O,k A F Q,k G D S,k G E I,k K O L,k D L F,k D A A,k G Q J,k D F D,k K S E,k F L L,k I D E,k B S S,k E Q J,k E A K,k J M G]),
  ([N O Q R,N I J T,P R S T,N G L O,P F G O,N F I M],[k A A A,k A A B,k A A L,k A A M,k K O F,k E J G,k B S L,k E J A,k B S T,k I O F,k B S S,k E I L,k J O R,k B S B,k J L S,k J J R,k B J I]), ([N D E F,N E M O,P F G L,N I M O,N B J M,N K M O,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K O F,k K O I,k K R K,k K S F,k E J L,k B F T,k D S L,k E J G,k E J I,k A M K,k A E Q,k B F S,k G Q B,k D J G,k A F E,k D G Q,k A F I,k F E F,k G D O,k B T I,k D T B,k D T D,k G D E,k G D S,k K F T,k K S G,k J O M,k B F J,k D M D,k E I M,k E I O,k K R S,k J O S,k J L S])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N G L O,P E L O,P F I K,N K M T,P R S T,N E F M,N G I K,N F J T,N K M O,N L O Q],[k A A A,k A A B,k A A L,k A A M,k K E M,k K O F,k B F J,k E J I,k E I M,k E I O,k J O L,k J O S,k J E G,k I E A,k E I K,k F S A,k J R Q,k I M D,k E F B]), ([N G L Q,P G L O,P R S T,N E F M,N F J T,N K M O],[k A A A,k A A B,k A A L,k A A M,k K O F,k K O I,k E J I,k E I M,k E I O,k D I S,k J O L,k J O S,k G Q T,k J E G,k B B D]),
  ([N M O Q,P G L Q,N B J M,P D G I,N A B D,N E M O,N I M O],[k K O I,k I B J,k E F T,k A G A,k G E B,k A F T,k B T M]), ([P O Q R,N E M O,P R S T,N B J M,N I M O,N K M O,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K O F,k K O I,k K Q G,k K R K,k K S I,k E J L,k B F T,k E B O,k E J G,k A A F,k D R A,k I L G,k I L M,k A D G,k G D L,k A E Q,k B F S,k F D G,k J O M,k F D L,k F D O,k D I O,k G B Q,k G D D,k G D E,k B B Q,k D M J,k D Q K,k B Q J,k E M J,k D R B,k D K F,k D M D,k D I Q,k G E M,k J D L,k E M F,k A R Q,k K S J,k I T M,k I M B,k K S K,k D J B,k K S L,k B R L,k F B L,k J A E,k F S A,k G Q R,k G Q S,k G Q T,k E G I,k E I D,k A F T,k D A Q,k I T O,k B T M,k E F A,k J A D,k J O T,k J E G,k I D M,k I D R,k D O I,k G E O,k G E T,k G E K,k G A B,k D J G,k F S L]),
  ([N E M O,P R S T,N B J M,P F G L,N I M O,N K M O],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k K O F,k K O I,k K Q G,k K R K,k K S I,k K S M,k E J L,k B F T,k E B O,k E J G,k E J J,k D R A,k B T D,k G D L,k B S L,k E A J,k E J A,k A E Q,k B F S,k F D G,k F D K,k F D O,k B S Q,k J S I,k K F O,k G D D,k D Q K,k B S S,k D I R,k E I K,k I R A,k J D L,k E I L,k E L K,k J R K,k J O R,k J E G,k B B G,k I D L,k I E A,k G T Q,k D O E,k A G S,k G D F,k A G B,k B T O]), ([N D E F,N G L O,N D F G,P I K M,P E I M,P R S T,N A B D,N B J M,N K M O,N E F G],[k A A B,k A A K,k B T I,k D G Q,k A T L,k K R T,k A T K,k K R L,k D I G]),
  ([N G L O,P R S T,P E L O,N K M O,P I K M,N B J M,N D F G,P E I M,N A B D,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K O F,k K S Q,k B F T,k E B O,k E J G,k D R A,k I L M,k G D L,k B F S,k F D G,k F D K,k F D O,k D Q K,k I R A,k J D L,k E L K,k K S J,k G T R,k J R F,k B B G,k B S S,k J E G,k E I L,k J O R]), ([P L O Q,P G L O,P B D F,P F G L],[k A A B,k A A G,k A A K,k A A L,k K E M,k K O F,k F Q Q,k I Q T,k A A F,k D L O,k I M B,k B S S,k F G G,k E M E,k J M G]),
  ([P M O Q,P R S T,P O Q S,P J M O,P E M O,P O Q R],[k A A B,k A A K,k A A M,k A A O,k J M J,k I I L,k E D F,k F A S,k A O O,k D D D]), ([P F J R,P E F M,P F M O,P A D F,P B D F,P D G L,P G L Q,P R S T,P M Q S,P A B E],[k A A B,k A A G,k A A K,k A A F,k D L O,k G G J,k G I A,k E Q S,k I J R,k G L R,k E T T,k G A O,k E M B,k E R T]),
  ([P E F M,P G L Q,P D G L,P B D F,P F M R,P M Q R,P R S T,P I L S,P F M O,P M Q S,N E F G,P F K M,N B J M,N E F I],[k A A B,k A A J,k A A K,k A A M,k A A O,k A L I,k G D T,k F D T,k A T L,k E D F,k A O M,k D G T,k A T K,k A E Q,k D G B,k D B F,k D I G,k D A K,k G E I,k D A A,k K T A,k J A S,k E Q K,k E R S,k I G L,k G G L,k G L R]), ([N M R S,P F M R,P E I K,P B D M,P M Q S,P G K M,P D G L,P B D F,P R S T,P M Q R,P F K M,N B J M,N E F I,P G I M,P E M O,N M O Q,P F G L,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k E J I,k A K B,k A A F,k D R A,k I L G,k I L J,k E M M,k B O S,k D T T,k J O S,k E A D,k A J B,k A E Q,k B O R,k G D Q,k B R K,k E I O,k A O R,k G D R,k D A K,k E F I,k B R J,k G M J,k I Q L,k A O K,k A F T,k E F S,k D B B,k K T B,k G I Q,k G T O,k E S E,k E S G,k E S I,k I M O,k I Q A,k J A T,k E R L,k E R S,k G F I,k G G Q,k I E E,k E K S,k J E K]),
  ([P F M R,P G K M,P R S T,P E I K,P B D M,P M Q S,P D G L,P B D F,P M Q R,P F K M,N B J M,N E F I,P G I M,P E M O,N M O Q,P F G L,N G I K],[k A A A,k A A B,k A A J,k A A K,k K T D,k E J F,k D R A,k F O M,k J E G,k B E G,k F D O,k G I R]), ([N E F M,P R S T,P G L O,N K M O,N F M Q,P E G L,N F M R],[k A A B,k A A J,k A A K,k D I K,k G T O,k D R A,k K S K,k F D O]),
  ([P L Q R,P E M O,P R S T,P F G L,P F I K,P I K O,N F M R,N K M O],[k A A A,k A A B,k K S A,k E J I,k F Q E,k J O L]), ([P R S T,P F G L,N K M O,N B J M,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k K O I,k K Q G,k K R K,k K S O,k E J L,k B F T,k E E Q,k A A F,k A T L,k I L G,k B T D,k I L M,k A O G,k A E Q,k A O O,k B F S,k I L L,k A Q K,k A T K,k A O I,k D A K,k G D D,k A O L,k D G B,k G Q B,k D M J,k G D O,k A G J,k A F E,k D J G,k A J K,k B T I,k K S R,k B T S,k I L R,k I M B,k I M I,k K S S,k G D S,k G D T,k B Q J,k E M I,k E M J,k D L F,k E M F,k E M G,k K S T,k G Q J,k B O L,k B J D,k D G J,k E F T,k E G O,k B M R,k B G L,k A E B,k G E B,k E F A,k E K A,k B T M,k K Q O,k A F T,k K T E,k B B G,k K T G,k K T F,k B R I,k E I M,k G D L,k B R J,k G L L,k G L R,k I Q L,k D G T,k D I G,k E F S,k G F O,k G E I,k J B G,k E R L,k D A A,k J M S,k I A T,k E Q I])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N M O Q,N F J R,N R S T,P M O R,N D E F,N D F K,P I K M,N A B D,N E J R,N B J M,P B D F,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k D G I,k D T B,k E D E,k E F T,k J G S,k B F T,k E J I,k A T L,k I L G,k E J E,k E M L,k D L R,k E D F,k I L M,k G D O,k G D S,k G Q F,k B M R,k B F S,k A T K,k A O O,k E F A,k D J G,k D L F,k D M J,k D I G,k D G B,k I I B,k G Q J,k G E B,k G E I,k D G T,k B T Q,k D A A,k I T S,k G O J,k E F Q,k J Q O,k J R D,k J O J,k I J B,k E Q M]), ([N E F I,P M O Q,N R S T,N D F K,N A B D,N F J R,P D G I,N B E F,N D E F,N F M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A E F,k D A B,k D F D,k G B I,k E J G,k E J I,k A T L,k I L G,k E J E,k E M L,k E M Q,k E D F,k B T Q,k A T K,k I T S,k J O M,k A O O,k G O J,k D F I,k D F R,k E F Q,k E F K,k D G B,k J R D,k G S D,k I J B,k E Q M,k J O I,k B R B,k B R D]),
  ([N E J S,N D F K,N R S T,P O Q T,N I M O,P E F K,P F K R,P I M R],[k A A M,k I J B,k E L M,k J R E,k I J L,k D L S,k G R F]), ([P E F M,N R S T,N I M O,N A B D,P F G L,N B J M,P I K M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O I,k B F T,k E B O,k E J G,k G D L,k A T L,k D L O,k E J E,k E M Q,k E D F,k E L M,k I L M,k B F S,k A T K,k J O M,k A E Q,k A O O,k D M J,k D I G,k D G B,k D J Q,k G Q B,k A F E,k D A M,k D G R,k B T I,k I S A,k I S R,k B L O,k G D T,k G E I,k B L M,k D B F,k D A A,k E T D,k F G I,k I G K,k K T J,k K T K,k G Q J,k D L F,k E T L,k G D S,k K F T,k I R L,k D O B,k E I J,k G D F,k B T Q,k G O J,k K T L,k E Q M,k J K M,k J O I,k J Q L,k G R O,k D L S]),
  ([N D E F,P G Q R,N E F M,N E F G],[k A A B,k A A K,k A A M,k D G R,k A T L,k I S R,k A T K,k A L J,k D I G]), ([P F M O,N F J R,P F I K,N G I K,P L Q S,N K M Q,P M O R,N F J S,P O Q R],[k A A A,k A A B,k J D B,k J A E,k E J I,k B M R,k J Q A,k E F A,k I T O]),
  ([P F G L,N K M O,N I M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k K O I,k K Q G,k K R K,k K T I,k E J L,k B F T,k E B O,k E J G,k E J I,k D R A,k I L G,k I L M,k E J E,k E L R,k E M L,k E M Q,k A E Q,k A O O,k B F S,k B O J,k J O L,k J O M,k G D D,k G Q B,k B B Q,k K T M,k E F K,k D I Q,k K T O,k F D G,k F D L,k F D M,k D Q K,k I T L,k D I S,k E I O,k K T Q,k G Q S,k G Q T,k G R A,k D O B,k E I J,k A G G,k G D F,k B T R,k B T Q,k G E E,k G O O,k J B Q,k E I F,k J R E,k B F D,k D O M,k I T O]), ([P I K O,P M O R,N G K O,P G L Q,N F J R,P F I K],[k A A L,k K E M,k I T O,k I M D,k E I D,k J F J,k F S A,k E M L]),
  ([P D E F,N F M O,N A B D,P I K M,N F G L,N B J M,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K O F,k K O I,k B F T,k E B O,k A R E,k A R F,k F D F,k G D L,k D R A,k I L M,k A F B,k B F S,k F D G,k D Q I,k D Q J,k D R K,k D R L,k F D K,k F D L,k F D M,k F D O,k A I B,k B B Q,k D M J,k D Q K,k D Q O,k A I A,k A I J,k D I Q,k G E M,k I R A,k J D L,k A S I,k B T M,k B T R,k G Q S,k D A I,k E L K,k G E B,k G E E,k K T S,k J A A,k D O M,k D O O,k J E R,k E M I,k E M J,k J A D,k J O T,k J B S,k J F A,k J F D,k E M L,k D J B,k J E G,k J R Q,k I D M,k D O I,k G E T,k G F E,k G A B,k F B L]), ([P B D G,N A J M,P D F I,N E K O,P I K M,N B J M,N O R S,P E F G,N I K O,N K M O,N I M R,N G O Q,N F G L,N A B D,P F L O],[k A A A,k A A B,k A A G,k E E Q,k A G T,k A D S,k G E E,k G K I,k B T J,k F F J,k G D S,k D B E,k D L A,k G R B,k G S F,k I R K,k G E K,k D O I,k F S J,k G E Q,k G A A]),
  ([P J M O,P F L O,P G L O,N K M O,N A B D,P D F I,P I K M,P E F G,N I K O,N F G L,N B J M,P O Q R,P M O R,P R S T,P M O Q,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k F S A,k F B L,k J M J,k E J L,k E E Q,k F M F,k G Q F,k A E Q,k A O O,k F M E,k E F A,k G D D,k D D D,k J O T,k F A S,k J L S,k I I K,k J F D,k L A A,k B T M,k A F T,k G J M,k G S K,k G D Q]), ([N L O Q,P G L O,P E F G,N A B D,N K M O,P D F I,P I K M,N I K O,N F G L,N B J M,P M O R,P R S T,P M O Q,P F L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K O F,k B A S,k E J L,k E E Q,k F M F,k E M I,k G Q F,k E M J,k A E Q,k F M E,k E F A,k L A B,k G D D,k J O T,k G R L,k G R Q,k J L S,k A F M,k J F D,k B T J,k D L A,k F F J]),
  ([P G L O,N L Q R,N G K O,P E F G,N B J M,P R S T,N A B D,N K M O,P D F I,P I K M,N I K O,N F G L,P M O R,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K O F,k B E I,k B E L,k E J L,k E E Q,k E E J,k G Q F,k B T D,k A E Q,k A O O,k F M A,k F M E,k L A D,k G D D,k D J Q,k E K A,k J E R,k J S B,k F E M,k B S S,k I B L,k I D E,k E G J,k A F T,k B J I,k B T M,k J L S,k E G S,k J O R,k G E D,k G Q G,k E E I,k D K M,k G K G,k F F J,k B T J]), ([N L Q R,P R S T,P I K M,N A B D,N F G L,N G K O,P E F G,N B J M,N K M O,P D F I,N I K O,P M O R,P M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K O F,k K O I,k E B E,k L A E,k E E Q,k E J G,k E E J,k B T D,k B F J,k D D G,k D I R,k D K Q,k E B B,k F M A,k F M E,k B A R,k F S I,k F T A,k I A Q,k F F J,k G I G,k J O R,k J Q B,k E K A,k B T K,k J L S,k J S F,k B L F,k B J J,k J O D,k K K K,k F E R]),
  ([N G L O,P L Q R,N I J R,N B J M,P R S T,N I J T,P I K M,N A B D,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K O F,k D D G,k D K Q,k E B A,k E B B,k E B D,k B F T,k E E Q,k E J G,k E D F,k F S I,k B F S,k F F J,k F T D,k J O M,k J O R,k J Q B,k J R B,k A E Q,k G E E,k B T K,k E E M,k J L S,k G D D,k G M A,k G L B,k J J J,k I E M,k F A S,k G D O,k I I D,k D J G]), ([N I M R,P R S T,N A B D,P D F I,P I K M,P E F G,N I K O,N F G L,N B J M,P M O R,N K M O,P M O Q,P L Q R],[k A A A,k A A B,k A A G,k A A L,k A A O,k K O F,k K O I,k E J L,k E E Q,k F M F,k G Q F,k A O O,k F M B,k F M E,k E F B,k J F A,k L A G,k D I S,k B F G,k J E T,k G R K,k G R T,k E J A,k E J B,k F R R,k L A B,k E E G])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N M R S,N I K O,N A B D,N B J M,P I K M,P E F G],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O F,k E E Q,k E J G,k F M F,k E G S,k J O R,k E F A,k J E L,k G Q G,k J O T,k D D E,k D K M,k B S T,k F S I,k F F J,k B S S,k G E E,k B T J,k E E I,k G K I]), ([P R S T,N I K O,P D F I,P I K M,P E F G,N A B D,N F G L,N B J M,P M O R,N K M O,P M O Q,N G K O],[k A A A,k A A B,k A A G,k L A J,k L A F,k E E Q,k L A I,k F M E,k J L S]),
  ([P F L O,P D F L,N K M O,N E K O,N B J M],[k A A A,k A A B,k A A J,k G J L,k E J L,k G D Q,k A E Q,k G S G,k G D D,k A F M]), ([N B D F,P I M R,N I M O,N I K O,N B J M,P M R S,N I J S,N R S T,N K M O,N E K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K E M,k K O I,k K Q G,k K R K,k K T R,k E E Q,k E J G,k F Q K,k E E O,k E M L,k E M Q,k B I G,k I L M,k B T I,k B T J,k B T L,k J E M,k J O M,k E F A,k G I G,k L A L,k D I Q,k E B A,k D D L,k E E F,k A B S,k J Q L,k J R E,k F S I,k J K M,k F I F,k F E S,k G K J,k I J G,k I J K,k B T M,k G O L,k G R D,k G E D,k D I S,k J F G]),
  ([N D F G,P L Q R,P E F G,N F G L],[k A A A,k A A B,k A A G,k A A M,k A A O,k D K R,k B F T,k A R F,k J F G,k B F S,k G Q G,k B B Q,k D K M]), ([N I K O,P E F G,N K M O,N I M O,N B J M,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K O I,k K Q G,k K R K,k K T R,k E J L,k E E Q,k E J G,k G Q F,k F M F,k L A J,k A O O,k F M B,k F M D,k B D J,k E F T,k E G A,k E F A,k D J Q,k B D A,k L A K,k E E O,k E K B,k E M L,k E M Q,k F E Q,k L A O,k J O M,k I I K,k F F J,k E B A,k B T J,k B T L,k L A M,k L A L,k J F A,k E E F,k D D I,k D I S,k J R E,k F S I,k G R D,k G R K,k G E E,k J O G,k G O M,k F E S,k I J K]),
  ([N I M R,P I K R,N B J M,N R S T,N I M O,N F L O,N F G L,N G I M,P L Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K O I,k A R R,k E F T,k J F A,k B F T,k E E Q,k E J G,k E J I,k E M Q,k D I S,k D K R,k E B G,k B F S,k J F D,k J O M,k G I G,k J R D,k E B K,k E B A,k G R J,k G R T,k G D O,k J O I,k D J G,k F E S,k I J K]), ([P E G L,P I M R,P M R S,P M O Q,P O Q T,P G L O,N I M O],[k A A B,k A A J,k A A K,k A A M,k A A O,k G R J,k E D F,k G R T,k I J L,k A O O,k J O I,k D J Q,k F E S]),
  ([N R S T,P L Q R,P E F G,N I M O,N B J M,N F L O,N F G L,P D F Q,P I K M,N A B D,P I K O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O I,k L A O,k B F T,k E E Q,k E J G,k E E O,k E M Q,k E D F,k E L M,k G Q F,k B F S,k F L I,k J O M,k A O O,k E F T,k J E M,k J I S,k D D L,k E B A,k E E F,k D G B,k D I Q,k A B S,k F S I,k G E E,k D B K,k G O M,k L A R,k F A F,k L A S,k G K L,k D I S,k B T M,k J F G,k G E D,k G E J,k D M T,k D A E,k G R I,k G R S,k I J L,k J O I,k E Q M]), ([N M R S,N F L O],[k A A A,k A A B,k A A M,k K O F,k E J G,k E J I,k J O R,k J O S,k B A T,k E E I,k E E K,k B B A,k B S S,k B A Q,k J D F]),
  ([N L O Q,P G L Q,N I M O,N B J M,N F L O,N F G L,P I K M,N A B D,P I K O,P E F G],[k A A A,k A A B,k A A G,k A A L,k A A O,k B A S,k D M D,k L B A,k E E Q,k G Q F,k E E J,k A I B,k F M E,k J F A,k F F J,k J L S,k B T L,k L A T]), ([N E G L,N F L O,N B J M,N I M O,N F G L,P I K M,N A B D,P I K O,P E F G],[k A A A,k A A B,k A A G,k A A L,k A A O,k K O I,k L B A,k E E Q,k E J G,k G Q F,k D I R,k D I S,k B S B,k F M B,k F M E,k B G O,k L B B,k B S D,k J E R,k J I T,k B J J,k E M Q,k J L S]),
  ([N R S T,N F L O,P E F G,N F G L,N I M O,N B J M,N A B D,P I K M,P I K O],[k A A A,k A A B,k A A G,k A A L,k E E Q,k E M L,k L A O,k L A T,k F F J,k B T L]), ([P G L O,N F L O,P M O R,P R S T,N I M R,N G I M,P E G L],[k A A O,k J E T,k G R T,k E E G,k F S A]),
  ([N F L O,P E F G,N A B D,N B J M,N F G L,P I K M,N I M O,P I K O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O F,k L B A,k L B D,k L B E,k E E Q,k E J G,k E D F,k G Q F,k B T D,k F M B,k F M E,k B G O,k A E Q,k A O O,k E G A,k J S F,k J L S,k D A K,k D D D,k B J J,k L B F,k D D G,k D K Q,k E B A,k E B B,k L A G,k F S I,k F F J,k J I T,k J J K,k J Q B,k E B E,k B T K,k E E M,k F A S,k K K K]), ([N G L O,P F L O,N F G L],[k A R S,k A S A])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P E G L,P O Q R,P E F G,N A B D,P I K O,P R S T,N B J M,P O Q S,P G L O,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O F,k G R J,k B F T,k E E Q,k E J G,k E J I,k E D F,k G Q F,k G R T,k G D O,k B F S,k A E Q,k A O O,k B D J,k E F T,k E G A,k J E M,k D J G,k D A K,k D D D,k D J Q,k J M E,k J M J,k F S A,k A O B,k F E K,k E R S,k F A S,k E G I,k I I B,k I I J,k E I D,k J Q A,k G S Q,k E E K,k D D E,k D K M,k F S I,k F F J,k G G O,k B T J,k G M E]), ([P D F L,P F L Q,P O Q R,P B D I,P F L O,N G I O,P R S T,N B J M,P M O R,P M O Q,P O Q S,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k G K K,k B F T,k A A F,k B O D,k E D F,k A D T,k E J R,k L A L,k A E Q,k A O O,k A E A,k A O S,k A Q J,k D A K,k G D D,k D D D,k G K M,k A O K,k G D Q,k A F M,k F B L,k F S A,k J M J,k D B B,k G R G,k E G I,k E R S,k F A S,k G A E,k G G O,k G J J,k G M E,k I I J]),
  ([P M R S,P R S T,N B J M,P I K O,N I M O,P E F G,P D F I,N A B D,P F L O,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k K O I,k B F T,k E E Q,k E J G,k A G T,k B S B,k E D F,k G Q F,k B F S,k F M E,k B S D,k A E Q,k A O O,k B D J,k E F T,k E G A,k J E M,k J L S,k G D D,k D J Q,k B J J,k J E R,k E M I,k E M J,k J F D,k L B J,k A F T,k D A Q,k D I S,k A I T,k J F A,k B T R,k E E J,k L B K,k B T J,k F F J,k G D S,k D K M,k D L A,k I L Q,k G R E,k G R L,k G D O,k F S A,k J M J,k D J G,k E I D,k E T D,k I I B]), ([P R S T,P F L O,N B J M,N I M O,N A B D,P E F G,P I K O,P D F I,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k L B L,k E E Q,k E J G,k E J I,k E D F,k G Q F,k E G S,k F M A,k J O S,k A E Q,k A O O,k B D J,k E F T,k E G A,k J E M,k G Q G,k E K A,k E E K,k G D D,k D J Q,k D D E,k D K M,k F E M,k F S I,k F F J,k B T J,k A F M,k I B S,k E M I,k E M J,k L B K]),
  ([N D E F,N K M O,N I M O,N B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k K Q G,k K R K,k K T R,k E J L,k B F T,k E E Q,k E J I,k I L G,k A R E,k D G M,k A E Q,k A O O,k B F S,k D G T,k F M B,k G Q F,k G D D,k A O L,k D J Q,k B B Q,k G Q J,k B D J,k E F T,k A O K,k D I Q,k D L F,k L A Q,k L B G,k L B I,k L B M,k E E O,k E K B,k E L M,k E L R,k E M L,k E M Q,k F E Q,k L A O,k J I S,k I G S,k I I L,k F F J,k B F A,k B T J,k B T L,k A F M,k G J Q,k G R G,k G R Q,k G S G,k F F F,k G D O,k G D Q,k D J G,k G M M,k K D R,k D B B,k A O J,k J O I,k J F A,k E T F,k D D I,k E B G,k F S I,k J R D,k G E E,k I J K,k G O M]), ([N K M O,N B J M,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K E M,k K O I,k K Q G,k K R K,k K T R,k L B O,k B F T,k E B O,k D R A,k I L M,k A F B,k K T T,k B F S,k F D G,k F D K,k F D L,k A I B,k D K Q,k D M J,k D Q K,k D Q O,k A I A,k I R A,k B T M,k E L K,k G E B,k J A A,k E F T,k J E R,k J A E,k E M I]),
  ([P I L R,N E O S,P K R S,P D G L,P B D F,N B J M,N R S T,P F I L,N J O R,N I K O,N K O S],[k A A B,k A A J,k A A K,k A A M,k I S L,k J J M,k A T L,k D R A,k I S S,k E I Q,k A T K,k F D J,k G D T,k D I G,k G O I,k I J Q]), ([N R S T,N A B D,N B J M,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k L B Q,k A T L,k D R A,k I L G,k E J E,k E M L,k E D F,k B G S,k B O A,k A T K,k A E Q,k A O O,k B I Q,k E B T,k E F B,k E K M,k J I Q,k D A K,k D J Q,k B G G,k E K Q,k G Q A,k D D Q,k D M L,k E K B,k A F E,k F T E,k G D A,k F E Q,k B T I,k B T M,k B T Q,k G B T,k G D E,k G O R,k G O S,k D L I,k G O K,k F I R,k G F R,k E K T,k E R M,k E R O,k F I S,k A Q E,k G O E,k F F G,k L B R,k E F R,k J A R,k F D J,k D G R,k D I G,k I S R,k I J Q,k F G K,k G O J]),
  ([P I Q R,P F I Q,P R S T,P K M O,P E F K,P M R S],[k A A B,k A A J,k A A K,k A A M,k A A O,k K E M,k E D F,k I S T,k I S F,k A O O,k G T A,k J M S,k D J Q,k F E L]), ([P G I Q,P E F K,P R S T,P K M O,P M R S,P J Q R],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k B S B,k E D F,k I O L,k B S D,k A O O,k B L F,k B O L,k D J Q,k J M S,k I Q E,k F E L,k G T A]),
  ([N D E F,P R S T,P K M O,N I M O,N D F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k B G S,k A T L,k B O A,k B O D,k E D F,k B T D,k B G D,k B I A,k A T K,k B I Q,k E K M,k E G A,k A O O,k E K J,k D I G,k B I O,k J S I,k G Q F,k D J Q,k J S F,k B J O,k D A M,k D G M,k B O L,k B G M,k E K A,k L D A,k E G J,k L B T,k D I D,k G Q D,k D L I,k J I L,k E I M,k I O M,k I Q F,k B L F,k G T A,k J M S,k E T A]), ([N A B D,N B J M,N I M O],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k K O I,k L B Q,k L B S,k A A F,k D R A,k I L G,k E D F,k B T D,k B G S,k B O A,k D I O,k A E Q,k A O O,k B I A,k D S S,k E B T,k E F B,k E K J,k G B S,k G Q A,k J S F,k A F E,k B O L,k B T I,k G B T,k L D B,k F D O,k G D L,k K A G,k J E G,k J L A,k J S A,k B B G,k I D J,k E F R,k G T L,k D M S,k I D Q,k E G J,k G D A,k D J I,k I D S,k B T M,k J I L,k G K R,k E I M]),
  ([N A J M,P R S T,P K M O,N E M R,N I L Q,P A B D,P D I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k F T R,k E J J,k A A F,k F T Q,k I L G,k E K R,k E D F,k D E Q,k E F J,k B M L,k A D B,k G M T,k G J B,k B O J,k F T G,k E F R,k E O I,k D J T,k J S A,k I K Q]), ([N B J M,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k L B Q,k L D D,k D S L,k A A F,k A T L,k E D F,k B G S,k B O A,k B O D,k A A R,k A A D,k E O A,k A T K,k A O O,k B I A,k E F B,k D O T,k A A Q,k D I G,k D D D,k D J Q,k E K J,k G Q A,k A B M,k E O D,k E O I,k B S B,k D G M,k D G R,k F A G,k G T A,k B S D,k I S R,k B O L,k E J E,k I Q F,k I L D,k L D B,k E I M,k G I O,k J I L,k D J I,k L D E,k F B T,k I F E,k E D D,k J S A,k F B J,k I K Q,k F T G,k D J T]),
  ([N I L Q,N E F G,P K M O,P E I K,N F I L,N E I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k D Q M,k D J I,k A M L,k E B O,k E D F,k G B S,k F D G,k E Q T,k D A M,k F S S]), ([P K M O,P R S T,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k K O I,k B G S,k L D F,k E E Q,k A A F,k D R A,k I L G,k B O A,k B O D,k E D F,k B T D,k B I A,k K O G,k I L L,k D S S,k E F B,k D T I,k E G A,k E K J,k K I F,k G Q F,k F K Q,k J S F,k J L A,k J S A,k I E T,k B L I,k E F R,k D M S,k I F E,k I S D,k L D G,k J I D,k E I M,k I A Q,k I O M,k A G A,k D A Q,k D G M,k A F T,k E M R,k F S R,k B T M,k E Q T,k G D A])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P D E F,P G I M,P A G I,P B J M,P J M O,P R S T,P I K O,P I K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K O F,k K O I,k A E S,k B F T,k E B O,k E J I,k D R A,k B F S,k F D G,k F D J,k F D K,k D Q K,k I M O,k I R B,k I S B,k I S K,k E L O,k F K Q,k F K T,k F K G,k J O S,k E K S,k E I O,k E R E,k F S R,k D A Q,k F T O,k I B J,k F F D]), ([P M O R,N L O S,P B J M,P F G L,P J M R,P F K M,P J M O,P G L Q,P E F M,N E F G,P A D J],[k A A O,k K O F,k K O I,k E R E,k A E G,k A F E,k A A T,k A E I,k B T I,k A B E,k D A A,k F J G,k I Q L,k F K I,k K G B,k B S S,k E I L]),
  ([N M R S,N D E F,P R S T,P I K O,N I M O,P F K M,P J M O,P E F M,N E F G],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k B G S,k L D F,k A L I,k D A M,k D G M,k E J G,k E J I,k D G F,k D T L,k B T D,k A E S,k A O M,k J O R,k J O S,k A E K,k D D D,k D J Q,k E I O,k A B M,k I O M,k L D K,k B J G,k E K S,k J J O,k B S K,k F J R,k F K T,k J S I,k B Q D,k D I M,k B M A,k B M Q,k I Q A,k E L K,k A L B,k G I E,k G A M,k E R T]), ([N M O T,P R S T,N I M O],[k A A A,k A A B,k A A G,k A A L,k A A O,k D T E,k E G B,k J L A,k L D F,k L D I,k B F T,k D T K,k A M M,k G Q F,k K O G,k B O I,k E D O,k E K G,k J Q I,k B F S,k B O F,k G Q O,k D D O,k D M J,k E F E,k E F I,k L D J,k D G M,k G I Q,k L D L,k B J L,k B S B,k F K Q,k B J K,k K Q O,k B G L,k E K A]),
  ([N E F G,N D E F,N J M R,P R S T,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k K O I,k D A M,k D G M,k D G O,k D G Q,k D G R,k E J L,k D S L,k E E Q,k E J G,k E J I,k I L G,k D T L,k B T D,k A F E,k I R S,k A R K,k I R T,k I S A,k A O O,k I L L,k B S B,k J S F,k D I T,k D J D,k J F Q,k B L I,k B E F,k I A Q,k I A R,k E G M,k E I M,k E J A,k K Q O,k I S I,k J I D,k J O L,k J O M,k D I I,k E F K,k G R Q,k G S D,k J I B,k D M D,k D J I,k E E G,k E O A,k F S S,k F D E,k B T I,k G D E,k E R A,k G B G,k J R Q,k D T F]), ([N G L Q,P I K M,P R S T,N F G L,N J M R,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K O I,k D D I,k D K R,k E B F,k B F T,k D S L,k E E Q,k E J G,k E J I,k E J J,k D J R,k D I S,k B F S,k F B A,k F F J,k J Q D,k G R T,k I F A,k J I A,k E B A,k E B I,k J O M,k J R K,k E E M,k K B L,k E O A,k E O I,k D J G,k I K I]),
  ([P E F G,N J M R,P R S T,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k K O I,k L D F,k L D I,k D G G,k D S L,k E E Q,k E J J,k E D F,k D T L,k G Q F,k B T D,k A E L,k F A J,k F L S,k I S G,k A O O,k B D J,k E G A,k J S F,k F J T,k D B T,k G Q A,k G Q B,k B L D,k B L I,k E E R,k G R L,k I A J,k I A K,k L D Q,k E B M,k E D T,k I A Q,k J F A,k I F D,k J I A,k D I R,k E E J,k B D D,k J E O,k G K Q,k E M I,k J F D,k D L A,k F F J,k B T J,k E O A,k K Q T,k D J J,k E O J,k A M S]), ([P I K M,P O R S,P R S T,N I K O,N F J T,P F I K],[k A A G,k K E M,k J D L,k I L M,k J R Q,k E F B]),
  ([N F G L,N I K O,P R S T,P M O R,N G I O,N J M R,P D E F,N E F L,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k K O I,k A K I,k D Q I,k B F T,k E B O,k E E Q,k A A D,k D R A,k B O D,k E D F,k D T L,k B T D,k A G A,k D A Q,k B D D,k B F S,k F D G,k I L L,k F D O,k A O O,k J S F,k A F T,k F S R,k D Q K,k B L I,k B T M,k J G O,k E M I,k J I E,k D M Q,k D Q S,k I S E,k E G I,k F D E,k L D S,k E E R,k G D A,k E R A,k G B G,k J R Q,k D T F]), ([N J M O,P D E F,P R S T,N J M R,N E F L,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k K O I,k B F T,k E B O,k E E Q,k E J G,k E J J,k A A F,k A D G,k A A D,k D R A,k I L G,k E D F,k D T I,k D T L,k I M A,k B T D,k B F S,k F D G,k I L L,k F D O,k D I O,k E F J,k B O D,k J S F,k D Q K,k B L I,k I M D,k I A M,k L D T,k E G J,k I O M,k I S F,k E I M,k J I D,k D M L,k D Q M,k F F R,k I M E,k I S D,k E F K,k E F R,k J O M,k J R K,k E J A,k J D L,k G L J,k G T G,k E E R,k B T O,k D A R,k G D A,k F S R,k E R A]),
  ([N J M R,P R S T,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K O I,k L D F,k L D I,k L D M,k L D R,k E B O,k A A F,k D R A,k I L G,k L D O,k E F J,k F D G,k F D K,k D Q O,k E D I,k A S T,k F D R,k L E A,k E R F,k K Q O,k F S R,k A K I,k D A Q]), ([P A B J,P F I K,N M R S,P B J M,P M Q S,P M O T],[k A A G,k A A M,k K E M,k K O F,k L B A,k E R I,k E R F,k E K J,k I O S,k I M D,k I L M,k E M J,k E F A,k J O T]),
  ([N J M O,P F I K,P I K M,N L O S,P G L Q,N A B F,N A D E],[k A A O,k K O F,k K O I,k D A Q,k G R T,k B F J,k E I L,k J F O,k B S S,k J S D]), ([P D E F,P J M R,P B J M,P M O T,N M R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k K O F,k K O I,k L B A,k B F T,k E B O,k E J G,k E J I,k A D G,k A T L,k D D K,k D R A,k D Q D,k E D R,k E K J,k F D S,k B F S,k F D G,k J O R,k J O S,k A T K,k F D K,k D Q K,k E I O,k A L E,k I R A,k E L L,k L E D,k A B F,k F S R,k D A Q,k D B B,k L E E,k A K I,k A G O,k F F E,k I B J,k B R R,k K G B,k F K L,k E I L]),
  ([P J M O,P R S T,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O F,k L D F,k L D M,k L E B,k B F T,k E E Q,k E J G,k E J I,k A T L,k I L G,k A E G,k K O G,k E R F,k B K E,k F K Q,k B F S,k A T K,k A E I,k D A K,k F T A,k D Q D,k D T T,k E D R,k E G S,k E K J,k J O R,k J O S,k L E F,k B B Q,k A D L,k F K F,k G Q O,k E I O,k D I G,k D D E,k F I O,k E F I,k A L G,k G Q G,k A J M,k D G M,k L D L,k D B L,k B I Q,k L D K,k B O B]), ([N A B J,N M R S,N F I K,P K O R,N E I L,N D F L,P A D E],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K O F,k B F T,k D A K,k D S L,k E B O,k E E Q,k E J G,k I L G,k E D F,k E G S,k B F S,k F S S,k F T A,k J O R,k G D J,k B B Q,k D Q K,k D J G,k A B E,k D D E,k F S T,k D A F,k G Q G,k F J K,k D B M,k E B S,k I L O,k J O T,k E I L,k B S T,k B S S])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P F G L,N L O S,P B J M,P A B J,N J M O,P G L Q],[k A A L,k A A O,k K E M,k K O F,k D T J,k I M B,k I O M,k B T D,k E I L,k E R G,k J S E]), ([P R S T,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E M,k K O F,k L D F,k L D I,k L D M,k L E B,k L E G,k B F T,k E E Q,k E J G,k E J I,k I L G,k F K Q,k A T R,k D T J,k B F S,k I M F,k D T T,k E G S,k E K J,k J O R,k J O S,k L B A,k L E F,k A T Q,k B R T,k B B Q,k E F L,k E I O,k G R Q,k D I G,k G S D,k J S R,k A F O,k D A O,k G R O,k G Q J,k A F M,k E D S,k L E I,k L E J,k D G M,k G Q G,k D K M,k F F J,k B T J,k E O J,k K R B]),
  ([N F G L,P A B J,N I M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K E M,k K O I,k L D F,k L E K,k E E Q,k E J G,k K O G,k E L M,k E M L,k E M O,k E M Q,k I L L,k E R J,k E R G,k J O M,k J I D,k I A M,k E B A,k B D G,k D I S,k D Q J,k G R T,k G Q F,k B K T,k E F T]), ([P A B J,N I M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O I,k L D F,k L E K,k L E L,k E B O,k E E Q,k E J G,k D R A,k I L G,k E D F,k E J E,k E L E,k E L M,k E M L,k E M Q,k I L L,k A O O,k E R J,k J O M,k G Q B,k I F D,k I S A,k J I D,k E F K,k A G F,k D A S,k D G R,k D M L,k A G E,k E M R,k E S A,k B T Q,k D Q M,k I L T,k I M E,k J M D,k K Q O,k B G S,k E Q T,k E F A,k G D A]),
  ([N A D E,P K M O,P G Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O I,k B F T,k A A F,k D A S,k E J R,k I F O,k A O S,k F E T,k A O K,k D B B]), ([P K M O,N E F G,P G Q R,N A B J],[k A A B,k A A K,k A A M,k A A O,k L E O,k D A K,k A T L,k D R A,k E D F,k A T K,k F S R,k G D J,k D G R,k D I G,k A B E,k I S R,k D A A,k F J D]),
  ([P J M O,N E F G,N A B J,N R S T,P B J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k B F T,k D S L,k E B O,k E J I,k D L O,k I L G,k E J E,k E L R,k E M L,k E M Q,k E D F,k E L M,k A F E,k B F S,k D I O,k L E Q,k B O J,k F K G,k A O O,k J O L,k B M R,k E K D,k D J Q,k B L D,k F K J,k G Q O,k F S Q,k B L O,k E L Q,k E F A,k B T I,k B L M,k F E Q,k F G I,k I I B,k I T O,k D J G,k D Q K,k F S S,k F D G,k D A M]), ([N A D E,P O Q T,N R S T,N J M O,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O I,k D A M,k B F T,k D S L,k E B O,k E J G,k D D K,k I L G,k E J E,k E M L,k E M Q,k D A S,k B F S,k G S A,k F D G,k J O M,k B G K,k D Q K,k E F K,k L E M,k I M D,k G S D,k I M E,k A B F,k D A T,k D Q M,k D A I,k J I L,k F E G,k D S R,k I E G,k J R E,k F J O]),
  ([P F G L,N R S T,N A B J,P B J M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k B F T,k D A K,k D S L,k E J G,k D R A,k I L G,k E J E,k E M Q,k E D F,k B F S,k J O M,k A O O,k G D J,k E F K,k G Q B,k A B E,k L E R,k D A A,k G S D,k I M B,k I M E,k D A F,k E I J,k L E S,k F S R,k F S S,k D G R,k D G T,k D J G,k K Q B,k G S B,k F J A,k E B S,k I R J,k J R E,k F J M]), ([N I M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O I,k L D F,k L E K,k L E M,k B F T,k E E Q,k D D K,k D R A,k I L G,k E M L,k L E T,k B F S,k F T A,k A B F,k B B Q,k D D I,k D A G,k D D E,k J F G,k G Q G,k A E D,k D G M,k F J I,k F S R,k D A Q]),
  ([N J M O],[k A A A,k A A B,k A A O,k L F A,k D S L,k B G K,k G S A]), ([N F G L,P E G L,N E F G],[k A K I,k A K J]),
  ([N I K O,P B J K,P E G L,N E F I,P R S T,P D E K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k L F A,k B G D,k A A F,k I L G,k E D F,k B G R,k B G T,k B G I,k A E Q,k E K J,k F E T,k F K A,k B S B,k F K Q,k J S A,k F K B,k E F R,k I B G,k I S D,k E I M,k D Q M,k J I D]), ([N A B J,N F J O,N F J R,P J Q R,P E G L,N E F I,P D E K,N E F G],[k A A A,k A A B,k A A G,k A A K,k A A M,k L F A,k L F B,k L F D,k B F T,k D A K,k E D F,k I M O,k B F S,k A E Q,k D Q K,k A E S,k L E R,k L F E,k I M M,k E E T,k A S K,k I M R,k I T T,k K Q O,k E L I,k F K Q,k F K T,k E G E,k I S M]),
  ([P B J M,P R S T,N E F I,P F G L,N F J O,P A B J,P E G L],[k A A A,k A A B,k A A G,k A A K,k A A L,k L F B,k E E Q,k A A F,k I L G,k A E S,k E R D,k E R E,k E R F,k I M L,k E L S,k E M B,k J S A,k E R L,k E R M,k E F R,k I Q A,k I S L,k E I M,k D Q M,k J I G]), ([N B J M,N A D E,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k L F B,k A A F,k D R A,k E D F,k D B A,k D A Q,k B K Q,k F D M,k A E Q,k F E J,k G B Q,k G D D,k A O K,k D R E,k D B D,k D B B,k G D Q,k D T T,k I F R,k B S B,k E I M,k J B T,k I B G])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N A D E,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k L F B,k D A M,k E B O,k A A F,k D R A,k D B A,k D A Q,k D A S,k L F I,k F D G,k B K Q,k F D J,k F D K,k F D L,k L F D,k F E J,k E D I,k A O K,k D B B,k L F F,k L F G,k E J E,k E L M,k I F D,k E R J]), ([P B J M,N R S T,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O I,k L F B,k L F J,k B F T,k E B O,k E E Q,k E J I,k D R A,k I L G,k E J E,k E L R,k E M L,k E D F,k E L M,k L E R,k B F S,k F Q F,k B O J,k E R E,k E R J,k J O L,k I F D,k I S A,k J I D,k E Q T,k A G F,k D G R,k D M L,k A G E,k E M R,k E S A,k E S E,k B T Q,k D Q K,k G D A,k I M R,k E E S]),
  ([P D E F,P F I M,N R S T,N B J K,N D K L,P F I K,P K M O,P F G M],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k L F A,k D A K,k A A F,k A D G,k A A D,k D R A,k E J E,k E L R,k E M O,k E L M,k F F S,k B T S,k F D J,k F D L,k F D M,k B O J,k I M O,k I M R,k J A A,k J B M,k J B R,k E E S,k D M O,k B D O,k E M E,k G D A,k E G L,k B T Q,k G O G,k G O R,k J A Q,k G F R,k E R O]), ([N D E F,N E F I,N R S T,P K M O,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k D G T,k D G R,k E J I,k G I F,k A A F,k A T L,k D I F,k I L G,k E J E,k E M L,k E D F,k E L M,k A T K,k I S A,k I S R,k A O O,k D I G,k B L O,k D G B,k D J Q,k F J D,k F O B,k G T A,k B L M,k D A A,k E M E,k A E J,k E O D,k E Q R,k B T I,k I J O,k F G K,k I T S,k D M L,k E F Q,k G B I,k J R D,k B T Q,k I J Q,k G O J]),
  ([N E F I,P K M O,N R S T,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K O I,k L F J,k L F K,k L F M,k B F T,k A A F,k D R A,k E L D,k E L R,k E D F,k A F E,k B F S,k E J R,k E S G,k G B J,k B O J,k K K Q,k A E Q,k D Q K,k I T J,k G E G,k B I E,k A J K,k B D L,k D Q Q,k D K S,k L F L]), ([P F I K,N B E K,P L Q R,P B D F,P E F I],[k A A B,k A A G,k A A K,k A A M,k A A O,k G B M,k A A F,k I L G,k G Q J,k E F J,k J I L,k G Q K,k D L I]),
  ([P K M O,N R S T,N E F G],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k L F A,k L F J,k L F O,k B F T,k E B O,k A T L,k E J E,k E M L,k E D F,k E L M,k A F E,k B F S,k E S A,k A T K,k A O O,k D G R,k K T O,k D I G,k D J Q,k I S R,k A L I,k F J D,k G T A,k D A A,k E O D,k E S T,k E Q O,k B T I,k F G K,k L F Q,k D B F,k D L F,k E T I,k E T O,k J J F,k I R L]), ([N R S T,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k L F A,k L F B,k L F J,k L F K,k L F R,k B F T,k D S L,k E B O,k E E Q,k E J I,k A T L,k D L O,k I L G,k E M L,k E M Q,k E D F,k E L M,k A F E,k B G T,k B F S,k F Q F,k A T K,k D I O,k J O L,k A O O,k B I B,k B B Q,k B J F,k D J Q,k G Q O,k D I Q,k B J M,k J J D,k D D O,k B J L,k B L M,k E T D,k F B I,k I I G,k J I S,k J J A,k A M T,k E D K,k E G O,k D J G,k E O A,k E S M,k E S R,k B T I,k J J T,k F G I,k G D T,k E L Q,k I T T,k D L S,k G Q E,k I F S,k E S A,k D I G]),
  ([P L Q R,N K M O,P R S T,P F G L,P E F I,N D F G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K O F,k L F A,k E J L,k B F T,k E B O,k E J I,k E J J,k D D K,k B G T,k A O O,k B F S,k F D G,k J O L,k B M I,k B I B,k D J Q,k B J F,k F M T,k B Q M,k G Q J,k E M G,k D L F,k J S L,k J L S,k J O S,k D Q F,k E I O,k G M L,k I O E,k I T L,k A L D,k F B G,k E O F,k J J L,k B T I,k F F M]), ([P A B D,P G L Q,P F G L,P I K M,P E F I],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k L F A,k B F T,k D S L,k E D F,k B F S,k E O A,k A O O,k D J G,k D J Q,k A M T,k E O D,k E O E,k E O F,k G S S,k I D F,k I O E,k E L K,k I I I]),
  ([N M R S,N I J T,P R S T,P F G O,P F G L,P B D F,P D F I,P G L Q,P E F K,P A D E,P I K M],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k K E M,k K O F,k L F A,k B F T,k D S L,k E B O,k E J F,k D L O,k B O S,k D T T,k E D R,k E G S,k I O M,k F F S,k B F S,k F F K,k F F L,k F F M,k G Q L,k B O R,k A L G,k A O M,k I O E,k E K A,k A R L,k D J Q,k F G G,k I Q S,k E L K,k E L L,k J I J,k J J L,k E S S,k E T D,k G T A,k I I I,k A M R,k D J G,k F S S,k E R G,k E R S,k G D T,k A F A,k G G K,k D M B,k G F J,k I E O,k J M B,k E L I,k I F T,k I Q L,k J J A,k K F T,k K S G]), ([N K M O,P F G O,P R S T,P F G L,P A D E,N D F G,P E F I],[k A A A,k A A B,k A A K,k A A L,k A A O,k L F A,k L F T,k B F T,k E B O,k A T L,k B G T,k E I M,k B F S,k E S A,k A T K,k B I B,k D I G,k G Q J,k L G A,k D L F,k B T I,k J S L,k F F S,k L G B,k I O E,k B S B,k J L S,k J J R,k B J I]),
  ([P F L R,P I K M,P K M O,P R S T,P M R S,N I M R,P E F L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k L F A,k I E J,k B F T,k E D F,k I E S,k F E I,k B F S,k A O O,k J M S,k D J G,k D J Q,k G T E,k F E L]), ([P I K M,P M R S,P K M O,P R S T,P A D E,P B D F,N F I M,P F G L,P E F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k A S K,k B F T,k D S L,k E B O,k A A F,k B S B,k B O D,k E D F,k B F S,k A S F,k E S A,k B S D,k E E B,k D G E,k D L F,k A D R,k F F O,k F I B,k J L D,k J L S,k A J I,k J S A,k B J J,k D O R,k I O E,k E I M,k I R O,k D I I,k L G E,k D M F,k G D E,k G E A,k E Q T,k F K Q,k F S S,k I F E,k J I D,k D J I]),
  ([P M R S,N F I M,P B D F,N E F G,P E F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O I,k L F J,k L F S,k E B O,k A A F,k I L G,k B S B,k E D F,k A F E,k E S A,k E F J,k B S D,k D G M,k D G Q,k A T A,k B O L,k L G D,k L G F,k A S J,k D S O,k E B Q,k J I M,k I Q F,k D L K,k E I M,k G B T,k J I L,k A E Q,k F K A,k L D G,k F K Q,k J S A,k I F E,k E D D]), ([N F I M,P B D F,N E F G,P E F I],[k A A A,k A A B,k A A K,k A A M,k K O F,k L F J,k L F S,k L G G,k B F T,k E B O,k E J I,k A T L,k E D R,k E K J,k B F S,k E S A,k J O S,k A T K,k A S G,k D G M,k D G Q,k E I O,k D I G,k D L F,k F F O,k L G B])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P B D F,P E F I,N E F G],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K E M,k L F A,k L F J,k L F S,k L G I,k B F T,k A A F,k I L G,k E D F,k E S D,k F F S,k F J B,k F M S,k G S S,k B F S,k E F J,k A O O,k D G M,k D A A,k B Q L,k D L F,k G Q K,k D G B,k E M F,k G Q J,k D L I,k E Q I,k E K J,k J I L,k J M S,k E I M,k B L I,k I O M]), ([P E F I,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k K O I,k L F A,k L F J,k L F S,k L G J,k B F T,k D S L,k A A F,k A T L,k I L G,k E D F,k B T D,k A F E,k A D E,k B F S,k A T K,k E F J,k A O O,k B T I,k D D S,k D E A,k D A A,k D F I,k G Q K,k D J Q,k E O A,k L G D,k D E B,k E O D,k E O I,k D J G,k B O D,k J S L,k G S S,k G T A,k G T E,k E M B,k E D R,k D O L,k J M B,k I L D,k J L S,k J S F,k D J O,k D J L,k B J J,k A O F,k E Q E,k I K J,k I O E,k E O L,k J S A,k E I M,k E D D,k J I L,k G M T,k D F R,k D E Q,k I F M,k I F Q,k F T F,k F D D,k G B F]),
  ([N B D F,P M R S,P R S T,N E F I,N D F G],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k K O I,k L F A,k B T I,k D D T,k A D E,k A T L,k I L G,k B S B,k E D F,k F Q S,k A E F,k D F E,k D F F,k A T K,k D I O,k B S D,k A O O,k F R B,k D E D,k D F I,k B F M,k D J Q,k B J E,k D F S,k E O D,k E O I,k D G A,k G T B,k I K J,k I L D,k A O F,k B D K,k E O L,k E G J,k E G K,k G M O,k L B T,k J B A,k J Q I]), ([P A B D,N A J M,N K M O,P R S T,N L O Q,N F J R,P F G L,P F K M,P M R S],[k A A A,k A A B,k A A J,k A A K,k A A O,k L F A,k L F B,k E J L,k A A D,k A T L,k B G T,k A O O,k A T K,k B I B,k D J Q,k D I G,k E O I,k A L J,k I L D,k K Q M]),
  ([P E F K,N A B D,P G L Q,N D F M,N E F I,P D G I,N E J R,P M Q R,P F K M,N B J M],[k A L J,k G E I,k I G L,k G B I,k G L R,k B T M]), ([P F G L,N K M O,P R S T,P M R S,P F I M,N E F I,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A O,k K E M,k K O I,k L F A,k F R B,k E J L,k B F T,k E J F,k E J I,k A K B,k A R G,k A A F,k A T L,k D L O,k D R A,k I L G,k B S B,k A T F,k B G T,k I M J,k B J F,k A O O,k B F S,k F S B,k L F J,k A R K,k F Q S,k A T K,k D I O,k B S D,k A T E,k B I B,k D G K,k D Q E,k E G Q,k E L I,k J O L,k D D D,k D J Q,k B B Q,k B F M,k B Q Q,k B R L,k B R O,k G Q O,k E I M,k A B M,k D I Q,k B E F,k B Q K,k D M J,k I O M,k E G M,k B L I,k B L K,k F A I,k F B T,k F K Q,k J M S,k J O D,k B L M,k A J Q,k A E M,k F G F,k E T E,k F G J,k A J K,k D A K,k I Q A,k L G M,k E R S,k B L T,k E R L,k B T S,k F D D,k G F O,k A E B,k L G O,k G G R,k D B T,k D I G,k A I S,k G B D,k E S I,k D M I,k J D M,k J E G,k J Q I,k B B E,k I D K,k G L R,k D O A,k B T M,k G E D]),
  ([N K M O,P F I M,P M R S,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K E M,k K O I,k L F A,k L F J,k L F S,k L G K,k B F T,k D R A,k I L G,k A F E,k A T F,k B G T,k F R B,k B F S,k D I O,k L G L,k A T E,k B I B,k B J F,k B B Q,k D Q K,k L G Q,k G Q O,k E G Q,k D I Q,k A I B,k D G M,k A I A,k E M R,k E S I,k E S K,k F S R,k B T M,k J D M,k J E G,k J Q I,k I D K,k E F I,k D O A,k I S B,k G E D,k E R J]), ([P D E F,N A B D,N G M Q,N I M Q,P R S T,P K M O,P M R S,P F I K,P F M O,P A D E],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k L F A,k E S B,k E S K,k A A F,k D R A,k I L G,k E I T,k E D F,k D Q Q,k E S E,k E S I,k F S R,k B O L,k I M O,k I M R,k J D M,k J E G,k E Q T,k B D K,k D M O,k D S O,k E E S,k J S A,k E G J,k G B S,k G D A,k E F R,k I D S,k B T M,k I D Q,k G K R,k D J I,k E I M,k J I L]),
  ([N D E F,P K M O,P R S T,P M R S,P J Q R,N E F I],[k A A B,k A A K,k A A L,k D I D,k A T L,k A T K,k D I G,k L B T,k L D A,k E G J]), ([P F I M,P M R S,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k K E M,k L F A,k L F J,k L F S,k L G K,k L G R,k B F T,k A R G,k D R A,k B S B,k A T F,k F R B,k B F S,k A R K,k F Q S,k B S D,k A T E,k D Q K,k B F M,k B J J,k B E F,k E G M,k L G T,k E M R,k L G S]),
  ([P M R S,N E F G],[k A A A,k A A B,k A A G,k A A K,k L F J,k L F S,k L G K,k L I A,k E E Q,k D R A,k D I A,k D Q R,k E S I,k J L S,k J D G]), ([P K M O,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k K O I,k L F J,k L F R,k L G K,k L I B,k B F T,k E J I,k A A F,k A T L,k D D K,k D R A,k I L G,k B O D,k E D F,k B T D,k A F E,k E D R,k E G S,k E K J,k B F S,k J O S,k A T K,k E M B,k A O O,k F Q J,k B B Q,k D Q K,k B R K,k E I O,k J S I,k D J Q,k D M J,k D I Q,k F Q T,k I M R,k B R J,k G S L,k G T D,k B Q L,k E S E,k F B D,k E F S,k E O D,k G A M,k E M F,k D G M,k D G T,k D I G,k B T I,k E R T,k J B G,k K I D,k G G T,k G I B,k L G O]),
  ([N B J M,P M Q R,P F M R,N A B D,N E F G,P E F K],[k A A A,k A A B,k A A G,k A A K,k A A M,k K E M,k K O F,k K O I,k L F A,k L F S,k L G K,k L I B,k L I D,k B F T,k E J I,k I L G,k B O L,k A F E,k A K R,k D T T,k E D R,k E K J,k B G T,k B F S,k J O S,k E L L,k B T I,k A L G,k G E I,k I L M,k A S M,k B R K,k E I O,k D M J,k A T E,k B R J,k G B I,k E F S,k B T M,k K T B]), ([P M Q R,N A B D,N E F G,P F M R,P F G L,P E F K],[k A A A,k A A B,k A A K,k A A M,k A A O,k K O F,k K O I,k L F A,k L F B,k L F J,k L F S,k L G K,k L I B,k L I D,k L I E,k E J G,k E J I,k E D F,k A F E,k A K Q,k D T L,k D T T,k E D R,k B G T,k A E S,k J O R,k J O S,k A O O,k B T I,k B L G,k A L G,k A O B,k E I O,k D D D,k A O A,k A B M,k A L K,k L D K,k K I D,k E L I,k B L T,k F K T]),
  ([N A B D,P F G L,N E F G,P F M R,P E F K],[k A A A,k A A B,k A A G,k A A L,k A A M,k K O F,k K O I,k L F A,k L G K,k L I B,k L I D,k L I F,k E J G,k A A F,k A F E,k A K Q,k B G T,k E L K,k E M F,k J O R,k B T I,k B M Q,k B Q J,k F O T,k K S S,k B S S,k E I L]), ([N D E F,N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K E M,k K O F,k L F A,k D G M,k L F S,k L G K,k L I B,k L I D,k B F T,k E J I,k A T L,k I L G,k E D F,k D G T,k D I B,k D I E,k B O S,k D T T,k E K J,k B G T,k B F S,k J O S,k A T K,k A O O,k A T E,k B O R,k I L M,k A S L,k B R K,k D I G,k D J Q,k E F I,k B R J,k A L G,k A S S,k E F S,k J B G,k L I G,k E O D,k E O F,k E O I,k I F J,k I G K,k E L I,k F D D,k I L F,k G A Q,k G B B,k G O F,k F S M,k D E M])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N E F G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k K E M,k K O F,k K O I,k L F A,k L F B,k L F J,k L F S,k L G K,k L I B,k L I D,k L I I,k B F T,k E J I,k D R A,k I L G,k B O S,k E D R,k E G S,k E K J,k B G T,k A A D,k B F S,k J O S,k E S E,k E S F,k E S G,k E S I,k F S R,k B O R,k E S J,k I L M,k B B Q,k D Q K,k E A I,k E I O,k I M O,k D R G,k E F I,k D I Q,k A S G,k I R A,k I R B,k E G E,k A S R,k I S K,k I T T,k E L K,k B M J,k A T I,k E L I,k A Q Q,k B B F,k E R M,k J E K,k A E S,k G F I,k G F L,k B B I,k I E D,k G T T,k D O A,k A F T,k G E D,k B T M]), ([P J O R,P E I O,P D F K,P D F L,P F L Q,P F K M,P B D I,P O R S,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A O,k L F A,k A I Q,k F K T,k J O F,k B F T,k J M I,k G I T,k A I O,k G F J,k G F Q,k B F S,k F E M,k F E R,k G I S,k A J J,k G M D,k D J G,k I I I,k I D F,k E L K]),
  ([P M O R,P D F L,P F L Q,P B K M,P A B J,P R S T,P F L O,N A B D,P M Q S,P E L M,P B D I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L F A,k L F B,k L I J,k E E Q,k A A F,k B S D,k A O R,k F I G,k B L D,k E R E,k F M B,k B A O,k A O K,k G M D,k B L G,k G D R,k G J A,k J J L,k A F M,k A G M,k F E M,k E R S,k B T S,k I B S,k A E B,k K M E,k G G Q,k G M I]), ([N M R S,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k K O I,k L F A,k L I J,k L B A,k B F T,k E E Q,k E J F,k E J I,k A A F,k A T L,k I L G,k B O S,k D G L,k D T T,k E D R,k E G S,k F M G,k B F S,k F A J,k F L T,k F M A,k F M E,k J O S,k A T K,k B O R,k A O M,k A Q I,k G Q G,k E G E,k B B Q,k E K A,k E E K,k D B T,k D J Q,k E A T,k D D E,k D I Q,k D K M,k F E M,k F S I,k F T A,k E T G,k F F J,k I B Q,k D B F,k B T J,k E L K,k E L L,k L I L,k E M B,k J M B,k I E Q,k L I K,k I F K,k J I J,k G F K,k G M D,k A B G,k G I D,k E R T]),
  ([P E F L,P F L Q,P M R S,N J O Q,P R S T],[k A A B,k A A J,k A A K,k A A L,k A A M,k A A O,k I B A,k B S B,k E D F,k I A L,k B S D,k A O O,k B L I,k D J Q,k J M S,k F E L]), ([N E F L,P D F L],[k K O I,k L I J,k A F M,k A F F,k A F O]),
  ([P L Q R,P F K M,P M R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O I,k L F A,k L I J,k E E Q,k E J I,k A A F,k A T L,k E D F,k F M G,k F A J,k F M E,k A T K,k A O O,k J L S,k D B T,k D J Q,k G Q B,k B J F,k J F A,k J O L,k D I S,k F O D,k G T A,k J S A,k F E L,k E B I,k J M S,k I F A]), ([P F K M,N J O Q,N A B D,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k L F A,k L I J,k L I M,k B F T,k E E Q,k A T L,k I L G,k E D F,k L I R,k B F S,k F A J,k F I T,k F L T,k A T K,k A O O,k E E J,k B B Q,k J G Q,k D B T,k D G B,k G Q A,k L I O,k E E T,k D A D,k L I Q,k B T J,k F F J,k D K M,k G Q G,k E G O,k G T A,k E Q I,k J K B,k J M S,k J G A,k I E R,k D L E]),
  ([N J O T,N D F G,N G K M,P R S T,P M R S],[k A A A,k A A B,k A A G,k A A O,k L F A,k L I J,k B S I,k J M S,k E E Q,k F M G,k B S G,k I E R,k F L T,k D L E,k J K D,k J K F,k B D R,k B E B]), ([N D F L,N J O R,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O F,k L F A,k L I J,k B T J,k L I M,k B F T,k E E Q,k I L G,k E D F,k B T D,k F M G,k B F S,k F A J,k F F J,k F L T,k F M E,k A O O,k J S F,k B B Q,k J I I,k J L S,k D J Q,k G Q A,k G Q B,k D K M,k B R L,k J F B,k E E T,k D B E,k G Q G,k D K S,k A B I,k E G O,k L I T,k J L D,k E T A,k G S R,k I F I,k J G F,k D L E]),
  ([N J O R,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O F,k K O I,k L F A,k L I J,k L I M,k L J A,k E E Q,k A A F,k E D F,k B T D,k F M G,k L I Q,k F L T,k F M A,k F M E,k A O O,k J S F,k J I I,k E K A,k J L S,k D J Q,k G Q A,k G Q B,k B R L,k B L T,k E E T,k L I O,k L I S,k A S D,k E E J,k E D K,k E B M,k J F A,k J L D,k L E O,k D I S,k J S A,k E B I,k I F A,k I F L,k J M S,k E T A]), ([P L Q R,N B J O,P R S T,N E J O,N I M R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k K O I,k L F A,k L I J,k B F T,k E E Q,k E J I,k E J J,k A A F,k E D F,k B J F,k F M G,k B F S,k F M E,k B M L,k A O O,k J O L,k J F A,k B O J,k G Q A,k G Q B,k D I S,k E E S,k G T E,k J L D,k D F O,k J S A,k G F S,k E B I,k I E K]),
  ([P K M O,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k L F A,k L F B,k L I J,k L I M,k L J B,k B F T,k E E Q,k A A F,k B O D,k E D F,k B T D,k F M G,k B L A,k B F S,k F M E,k D Q E,k E M B,k A O O,k J S F,k F L Q,k J L S,k F D D,k F K T,k F Q D,k G Q A,k B O L,k A J Q,k J F B,k L J D,k E E T,k A J K,k E E J,k G T E,k J L D,k B T S,k D D B,k D J G,k G F R,k G B E,k G F J,k G M G,k I E I,k B T J,k F F J,k D K S,k D L E,k G S M,k J G F]), ([P R S T,N A B D],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k K O F,k L F A,k L F B,k L I J,k L I M,k L J B,k L J E,k B F T,k E E Q,k E J I,k I L G,k E D F,k B T D,k B L A,k B F S,k F M E,k J S F,k F K Q,k B B Q,k J L S,k A E Q,k B J F,k B J J,k D A K,k E G Q,k E L I,k J O L,k G Q G,k E R M,k E E J,k D D E,k D K M,k F S I,k F F J,k G F Q,k B T J,k G M D]),
  ([N K M O,N E J R,P L Q S,N K O Q,P L Q R,N M O Q],[k A A A,k A A B,k A A G,k A A O,k K O I,k L F A,k L I J,k E G O,k E E Q,k E J I,k I G A,k G Q G,k F M D,k J O L,k J F K,k E A O,k J J T,k D I Q,k J Q A,k I G R]), ([N E J O,P D F Q,P B J O,P K M O,N R S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A O,k L I J,k B F T,k D S L,k E E Q,k A A F,k A T L,k E E O,k E J E,k E L R,k E D F,k B F S,k F A J,k F L T,k F M D,k A T K,k L E O,k B O J,k A O O,k D B T,k G Q A,k G T A,k E E S,k B A K,k G T E,k J J S,k E E A,k D D B,k D J G,k E M E,k A B L,k F S S,k F A D,k E R O,k G O M,k J J E])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O F,k L F A,k L I J,k L J F,k E E Q,k E J I,k A A F,k I L G,k E D F,k A K B,k E E O,k E J E,k E L D,k E L R,k E M L,k E M Q,k F L T,k F M B,k E F J,k A O O,k F M I,k B O J,k E K B,k J J A,k G Q K,k D G B,k D J Q,k G Q A,k G Q B,k B M R,k A D L,k F E Q,k E E S,k L A O,k F F J,k B T J,k B T L,k L I Q,k G O Q,k I G J,k E E K,k L J G,k F I L,k L E O,k A J L,k A J K,k B T S,k G F R,k L J I,k A Q F,k E S T,k J I G,k B D G,k E D B,k D D I,k J R D,k F S I,k J J E,k F I B,k G O M]), ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A O,k K O I,k L F A,k L I J,k L J J,k B F T,k D S L,k E E Q,k E J I,k I L G,k E D F,k A A R,k B F S,k E O A,k F M A,k A O O,k B B Q,k D J G,k E K A,k D G B,k D J Q,k G Q A,k D I Q,k E Q J,k E O D,k E O F,k E O I,k D M J,k E E T,k E O Q,k A M T,k G T E,k D E F,k I D I,k I I G,k I K J,k E G O,k E L I,k J O L,k G Q G,k E M L,k I L F,k J Q I,k E A T,k G O D,k I F K,k G A Q,k F D D])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18)))) (.node (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21))) (.node (.node (.leaf rs22) (.leaf rs23)) (.node (.leaf rs24) (.leaf rs25)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have he8 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [P Q R S] := ⟨P Q R S, List.Mem.head _, p9.1⟩
  have he10 : EvalCl fn [P K M R] := ⟨P K M R, List.Mem.head _, p9.2⟩
  have he11 : EvalCl fn [P E J M] := ⟨P E J M, List.Mem.head _, p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.main
