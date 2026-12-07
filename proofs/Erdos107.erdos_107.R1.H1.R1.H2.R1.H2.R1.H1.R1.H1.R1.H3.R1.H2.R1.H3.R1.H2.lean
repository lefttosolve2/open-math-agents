import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (2090 original clauses, 444
learned clauses, 14335 unit-propagation hints, max 82 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2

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

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [N B D E,N O R S], [P B D E], [N K O Q,N O Q R], [N K O Q], [P K O R], [N I L Q,N F G I], [P I L Q]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D L, .m3F A B D L, .m1F A B E F,
  .m1T A B E F, .m2F A B E F, .m3T A B E F, .m1T A B E G, .m1F A B F L, .m3F A B F L, .m3F A B L M, .m3F A D E F,
  .m1T A D E G, .m3F A D E L, .m1T A D F G, .m1F A D F I, .m2F A D F L, .m3F A D F L, .m3F A D L M, .m1T A E F G,
  .m3F A F K M, .m2F A F L M, .m3F A F L M, .m2T A K L M, .m1T B D E F, .m3T B D E F, .m1T B D E G, .m3T B D E G
]
private def sp1 : List (OrigSpec) := [
  .m1T B D E I, .m3T B D E K, .m3T B D E L, .m1T B D F G, .m2T B D F G, .m3F B D F G, .m3T B D F G, .m3F B D F I,
  .m3T B D F I, .m1F B D F K, .m2T B D F K, .m3T B D F K, .m1F B D F L, .m1T B D F L, .m2F B D F L, .m3F B D F L,
  .m3T B D F L, .m1F B D G K, .m1T B D G K, .m2T B D G K, .m3F B D G K, .m3T B D G K, .m1F B D G L, .m3F B D G L,
  .m3T B D G L, .m1F B D I K, .m2T B D I K, .m3T B D I K, .m2F B D I L, .m3F B D I L, .m1F B D K L, .m2F B D L Q
]
private def sp2 : List (OrigSpec) := [
  .m3F B D L Q, .m1T B E F G, .m2F B E F G, .m3F B E F G, .m1T B E F I, .m3T B E F I, .m1T B E F K, .m1T B E I K,
  .m3T B E I K, .m1F B E I L, .m1T B F G I, .m3T B F G J, .m1T B F G K, .m2T B F G K, .m3T B F G K, .m1T B F I K,
  .m3T B F I K, .m1F B F I L, .m3F B F I L, .m3T B F J O, .m3T B G J M, .m3T B G J R, .m2F B J K L, .m3F B J K L,
  .m1F D E F G, .m1T D E F G, .m2T D E F G, .m1F D E F I, .m2F D E F I, .m3F D E F I, .m1F D E F J, .m1F D E F K
]
private def sp3 : List (OrigSpec) := [
  .m2F D E F L, .m3F D E F L, .m1F D E F O, .m2F D E F O, .m1F D E F Q, .m1F D E G I, .m2F D E G I, .m2T D E G I,
  .m3F D E G I, .m1F D E G J, .m3F D E G J, .m1F D E G K, .m2F D E G K, .m1F D E G L, .m2F D E G L, .m1F D E G O,
  .m2F D E I K, .m1F D E I L, .m2F D E I L, .m1F D E I M, .m2F D E I M, .m3F D E I M, .m1F D E L M, .m2F D E L M,
  .m2F D E L O, .m3F D E L O, .m2F D E L Q, .m1F D F G I, .m2F D F G I, .m3F D F G I, .m2T D F G J, .m3F D F G J
]
private def sp4 : List (OrigSpec) := [
  .m3T D F G J, .m1F D F G K, .m2F D F G K, .m2F D F G L, .m1F D F G M, .m3F D F G Q, .m2T D F I J, .m1F D F I K,
  .m2F D F I K, .m1F D F I L, .m2F D F I L, .m3F D F I L, .m3F D F I Q, .m3T D F J R, .m3F D F K L, .m3T D F K Q,
  .m1F D F L M, .m2F D F L M, .m3F D F L M, .m2F D F L O, .m2T D F L O, .m3F D F L O, .m1F D F L Q, .m1T D F L Q,
  .m2F D F L Q, .m2T D F L Q, .m3F D F L Q, .m3T D F L Q, .m3F D F M Q, .m3T D F O R, .m1F D G I K, .m3T D G I K
]
private def sp5 : List (OrigSpec) := [
  .m2F D G I L, .m3F D G I L, .m1F D G I M, .m3T D G I Q, .m1F D G I R, .m3T D G J R, .m2T D G L Q, .m3T D I K O,
  .m2F D I L M, .m3F D I L M, .m2F D J K L, .m3F D J K L, .m2T D K L Q, .m3F D L M O, .m3F D L M Q, .m3F D L O Q,
  .m3T D L O R, .m1T E F G I, .m2F E F G I, .m3F E F G I, .m1F E F G J, .m2F E F G J, .m2T E F G J, .m3T E F G J,
  .m1F E F G K, .m1T E F G K, .m3T E F G K, .m2F E F G L, .m3T E F G L, .m1F E F G M, .m2T E F G R, .m1T E F I J
]
private def sp6 : List (OrigSpec) := [
  .m2T E F I J, .m3T E F I J, .m1T E F I K, .m3T E F I K, .m1F E F I L, .m2F E F I L, .m3F E F I L, .m3F E F I Q,
  .m1F E F J K, .m2T E F K M, .m3F E F L M, .m2F E F L Q, .m3F E F L Q, .m2T E F O R, .m1F E G I J, .m2T E G I J,
  .m3T E G I J, .m1F E G I K, .m1T E G I K, .m2F E G I K, .m3T E G I K, .m2F E G I L, .m3F E G I L, .m1F E G J K,
  .m1T E G J K, .m3F E G J K, .m3T E G J K, .m2T E G J M, .m3T E G J M, .m2T E G J R, .m3T E G J R, .m1T E G K R
]
private def sp7 : List (OrigSpec) := [
  .m2F E I J K, .m3F E I J K, .m2T E I J M, .m3T E I K M, .m3F E I K O, .m2T E I K R, .m3T E I K R, .m2T E I L O,
  .m2T E I M O, .m3T E I M O, .m2F E J K L, .m3F E J K L, .m3T E J K O, .m3T E J M O, .m2T E K O R, .m3T E K O R,
  .m2T E K Q R, .m2T E L M O, .m3F E L M O, .m3F E L M Q, .m3F E L O Q, .m1F F G I J, .m2T F G I J, .m3T F G I J,
  .m1F F G I K, .m1T F G I K, .m2F F G I K, .m2T F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m2T F G I L
]
private def sp8 : List (OrigSpec) := [
  .m3F F G I L, .m2F F G I M, .m1F F G I Q, .m1F F G J K, .m1T F G J K, .m3F F G J K, .m3T F G J K, .m3T F G J L,
  .m2F F G K L, .m1T F G L M, .m2F F G L Q, .m3F F G L Q, .m2T F G O R, .m3T F G O R, .m1F F I J K, .m2F F I J K,
  .m3F F I J K, .m1T F I J L, .m2F F I J L, .m3T F I J Q, .m2T F I J R, .m3T F I J R, .m1T F I K L, .m2F F I K L,
  .m3F F I K L, .m1F F I K M, .m2T F I K M, .m2F F I K O, .m3F F I K O, .m3T F I K O, .m3F F I K R, .m2F F I L M
]
private def sp9 : List (OrigSpec) := [
  .m3F F I L M, .m3T F I L M, .m3T F I L O, .m2T F I L Q, .m3T F I L Q, .m2F F I M O, .m3F F I M O, .m3F F I M Q,
  .m2T F I O R, .m3T F I O R, .m2T F I Q R, .m2F F J K L, .m3F F J K L, .m1F F J K M, .m2T F J K O, .m2F F J O Q,
  .m1T F J O R, .m2T F K L M, .m2T F K L O, .m1F F K M O, .m3T F K M O, .m2F F K O Q, .m2T F K O R, .m3T F K O R,
  .m2T F K Q R, .m2F F K Q S, .m3F F K Q S, .m2T F L M O, .m3F F L M O, .m2F F L M Q, .m3F F L M Q, .m1F F L M R
]
private def sp10 : List (OrigSpec) := [
  .m1F F L O Q, .m2F F L O Q, .m3F F L O Q, .m2F F L Q S, .m3F F L Q S, .m3F F L Q T, .m2F F L S T, .m3F F M Q R,
  .m1T G I J K, .m2F G I J K, .m1T G I J L, .m1T G I J M, .m2T G I J M, .m3T G I J M, .m1T G I J O, .m3T G I J O,
  .m1T G I J R, .m2T G I J R, .m3T G I J R, .m1T G I K L, .m2F G I K L, .m3F G I K L, .m2T G I K M, .m3T G I K M,
  .m1F G I K O, .m2F G I K O, .m3F G I K O, .m2T G I K R, .m3F G I K R, .m3T G I K R, .m3F G I L M, .m3T G I L M
]
private def sp11 : List (OrigSpec) := [
  .m1F G I L O, .m2T G I L O, .m3T G I L O, .m2F G I L T, .m3F G I L T, .m2T G I M O, .m3F G I M O, .m3T G I M O,
  .m3T G I M R, .m2T G I O R, .m3T G I O R, .m2T G I R S, .m3T G I R S, .m2F G J K L, .m3F G J K L, .m1F G J K M,
  .m1T G J K M, .m3T G J K O, .m2F G J K Q, .m3F G J M O, .m3T G J M O, .m3T G J M R, .m1T G J O R, .m3T G J O R,
  .m2F G K M O, .m2T G K M R, .m2F G K O Q, .m3F G K O Q, .m2T G K O R, .m3T G K O R, .m3T G K O S, .m2T G K R S
]
private def sp12 : List (OrigSpec) := [
  .m3F G L M Q, .m1F G L O Q, .m2F G M O Q, .m2T G M O R, .m2T G M Q R, .m2F I J K L, .m3F I J K L, .m1F I J K M,
  .m2F I J K M, .m2T I J K M, .m3F I J K M, .m1F I J K O, .m1F I J K Q, .m2F I J K Q, .m1F I J K R, .m3F I J K R,
  .m2F I J L Q, .m2F I J M O, .m1F I J M R, .m3F I J M R, .m2F I J O Q, .m3T I K L M, .m1T I K L O, .m1T I K M O,
  .m2F I K M O, .m2T I K M O, .m3F I K M O, .m2F I K M Q, .m3F I K M Q, .m1F I K M R, .m2T I K M R, .m2F I K O Q
]
private def sp13 : List (OrigSpec) := [
  .m3F I K O Q, .m1F I K O R, .m2T I K O R, .m3T I K O R, .m2T I K Q R, .m2T I L M O, .m3F I L M O, .m2T I L M Q,
  .m3F I L M Q, .m3F I L M T, .m2T I L O Q, .m3T I L Q R, .m2T I L Q S, .m3T I L Q S, .m3T I L Q T, .m1T I M O Q,
  .m2F I M O Q, .m2T I M O Q, .m2F I M O R, .m2T I M O R, .m3T I M O R, .m2T I M Q R, .m3T I O Q S, .m2F I O R S,
  .m1F J K L O, .m1F J K M O, .m2T J K M O, .m3F J K M O, .m2T J K M R, .m3T J K M R, .m2T J K O R, .m3T J K O R
]
private def sp14 : List (OrigSpec) := [
  .m3T J K O S, .m2T J K Q R, .m2T J K R S, .m3T J K R S, .m2F J M O Q, .m3F J M O Q, .m1T J M O R, .m2T J M O R,
  .m3T J M O R, .m2F J O R S, .m3T K L M O, .m3T K L M Q, .m3T K L M S, .m2T K L O Q, .m1T K L O R, .m2T K L Q S,
  .m3T K L Q T, .m2T K L R T, .m1F K M O Q, .m2T K M O Q, .m3T K M O Q, .m1T K M O R, .m2F K M O R, .m3F K M O R,
  .m1F K O Q R, .m3F K O Q R, .m3F K Q R S, .m2F L M O Q, .m3F L M O Q, .m3F L M O R, .m2F L M Q R, .m3F L M Q R
]
private def sp15 : List (OrigSpec) := [
  .m2F L M Q S, .m3F L M Q S, .m2F L M Q T, .m3F L M Q T, .m2T L O Q R, .m1F L O R T, .m2F L O S T, .m3F L Q R S,
  .m2F L Q R T, .m2F L Q S T, .m3F L Q S T, .m1F M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O R S, .m2F M O R T,
  .m2F M O S T, .m1F M Q R S, .m2F M Q S T, .m3F O Q R S, .m2F O R S T, .m3F O R S T, .m2F Q R S T, .m3F Q R S T,
  .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E M, .k5 A B D F G, .k5 A B D F I
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D F J, .k5 A B D F K, .k5 A B D G J, .k5 A B D I J, .k5 A B D K M, .k5 A B D L Q, .k5 A B E F J, .k5 A B E G J,
  .k5 A B E I J, .k5 A B E J M, .k5 A B E J R, .k5 A B F G J, .k5 A B F I J, .k5 A B F J M, .k5 A B F O R, .k5 A B G I J,
  .k5 A B G J M, .k5 A B G J R, .k5 A D E F G, .k5 A D E F J, .k5 A D E F K, .k5 A D E F M, .k5 A D E G J, .k5 A D E I J,
  .k5 A D E J M, .k5 A D E J R, .k5 A D F G J, .k5 A D F G R, .k5 A D F I J, .k5 A D F K M, .k5 A D G I J, .k5 A D G J R
]
private def sp17 : List (OrigSpec) := [
  .k5 A D G R S, .k5 A D L M O, .k5 A E F G J, .k5 A E F O R, .k5 A E F R S, .k5 A E G I J, .k5 A E G J M, .k5 A E G J R,
  .k5 A E G K M, .k5 A E G K R, .k5 A F G R S, .k5 A F I K M, .k5 A F K O R, .k5 A F L Q R, .k5 A G I J R, .k5 A G I O R,
  .k5 A G I R S, .k5 A I K O R, .k5 A J K O R, .k5 A L M O R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K,
  .k5 B D E F M, .k5 B D E G I, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G R, .k5 B D E I J, .k5 B D E I K
]
private def sp18 : List (OrigSpec) := [
  .k5 B D E I M, .k5 B D E J M, .k5 B D E J O, .k5 B D E J R, .k5 B D E K M, .k5 B D E L M, .k5 B D E L O, .k5 B D E M O,
  .k5 B D E O R, .k5 B D E Q R, .k5 B D F G I, .k5 B D F G J, .k5 B D F G K, .k5 B D F G M, .k5 B D F G R, .k5 B D F I J,
  .k5 B D F I K, .k5 B D F I M, .k5 B D F I R, .k5 B D F J M, .k5 B D F J R, .k5 B D F K M, .k5 B D F K O, .k5 B D F L Q,
  .k5 B D F M O, .k5 B D F O R, .k5 B D F Q R, .k5 B D F R S, .k5 B D G I J, .k5 B D G I K, .k5 B D G J M, .k5 B D G J R
]
private def sp19 : List (OrigSpec) := [
  .k5 B D G K M, .k5 B D G K O, .k5 B D G K R, .k5 B D G M O, .k5 B D G O R, .k5 B D I J M, .k5 B D I J R, .k5 B D I K M,
  .k5 B D I K R, .k5 B D I M O, .k5 B D I O R, .k5 B D I R S, .k5 B D J M R, .k5 B D J O R, .k5 B D K O R, .k5 B D L M O,
  .k5 B D L M R, .k5 B D L Q R, .k5 B E F G J, .k5 B E F I J, .k5 B E F I R, .k5 B E F J M, .k5 B E F J R, .k5 B E F O R,
  .k5 B E G I J, .k5 B E G J M, .k5 B E G J R, .k5 B E G J T, .k5 B E G K M, .k5 B E G K O, .k5 B E G K R, .k5 B E G M R
]
private def sp20 : List (OrigSpec) := [
  .k5 B E G O R, .k5 B E I J R, .k5 B E I K M, .k5 B E I K R, .k5 B E I M O, .k5 B E I O R, .k5 B E I Q R, .k5 B E J O R,
  .k5 B E K O R, .k5 B F G J M, .k5 B F G J O, .k5 B F G J R, .k5 B F G J T, .k5 B F G K M, .k5 B F G K R, .k5 B F G O R,
  .k5 B F G Q R, .k5 B F I J R, .k5 B F I K M, .k5 B F I K R, .k5 B F I L O, .k5 B F I M O, .k5 B F J M R, .k5 B F J O R,
  .k5 B F J R S, .k5 B F K M R, .k5 B F K O R, .k5 B F L M O, .k5 B G I J M, .k5 B G I J R, .k5 B G I K M, .k5 B G I K R
]
private def sp21 : List (OrigSpec) := [
  .k5 B G I M O, .k5 B G I O R, .k5 B G I R S, .k5 B G J K O, .k5 B G J M R, .k5 B G J O R, .k5 B G J R S, .k5 B G K M O,
  .k5 B G K M R, .k5 B G K O R, .k5 B G M R S, .k5 B G R S T, .k5 B I J M R, .k5 B I K O R, .k5 B I L Q R, .k5 B I L Q S,
  .k5 B J K M R, .k5 B J K O R, .k5 B J M O Q, .k5 B J M R S, .k5 D E G I J, .k5 D F G J M, .k5 D F G J O, .k5 D F G J R,
  .k5 D F G O R, .k5 D F I J O, .k5 D F I J R, .k5 D F I K M, .k5 D F I K O, .k5 D F I K Q, .k5 D F I K R, .k5 D F I L O
]
private def sp22 : List (OrigSpec) := [
  .k5 D F I M O, .k5 D F I O R, .k5 D F J M R, .k5 D F J O R, .k5 D F K M O, .k5 D F K M R, .k5 D F K O R, .k5 D F K Q R,
  .k5 D F L M O, .k5 D G I J R, .k5 D G I K M, .k5 D G I K R, .k5 D G I M O, .k5 D G I M R, .k5 D G I O R, .k5 D G I R S,
  .k5 D G K O R, .k5 D G L M O, .k5 D G L Q R, .k5 D I K M R, .k5 D I K O R, .k5 D I K Q R, .k5 D I L M O, .k5 D I M O R,
  .k5 D I O Q S, .k5 D J K O R, .k5 D K L M Q, .k5 D L Q S T, .k5 E F G I J, .k5 E F G J L, .k5 E F G J M, .k5 E F G J O
]
private def sp23 : List (OrigSpec) := [
  .k5 E F G J R, .k5 E F G K M, .k5 E F G K O, .k5 E F G K R, .k5 E F G L O, .k5 E F G M O, .k5 E F G M R, .k5 E F G O R,
  .k5 E F G Q R, .k5 E F G R S, .k5 E F I J M, .k5 E F I J R, .k5 E F I K M, .k5 E F I K R, .k5 E F I L O, .k5 E F I M O,
  .k5 E F I M R, .k5 E F I O R, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K M, .k5 E F J K O, .k5 E F J M R, .k5 E F J O R,
  .k5 E F J Q R, .k5 E F J R S, .k5 E F K M O, .k5 E F K M R, .k5 E F K O R, .k5 E F K R S, .k5 E F L M O, .k5 E F L M R
]
private def sp24 : List (OrigSpec) := [
  .k5 E F L O R, .k5 E F L Q R, .k5 E F L Q T, .k5 E F M O R, .k5 E G I J M, .k5 E G I J R, .k5 E G I K M, .k5 E G I K O,
  .k5 E G I K Q, .k5 E G I K R, .k5 E G I L O, .k5 E G I M O, .k5 E G I M R, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R,
  .k5 E G I R S, .k5 E G J K O, .k5 E G J L M, .k5 E G J L O, .k5 E G J M R, .k5 E G J O R, .k5 E G J Q R, .k5 E G J R S,
  .k5 E G J R T, .k5 E G K M O, .k5 E G K M R, .k5 E G K O R, .k5 E G K Q R, .k5 E G M O R, .k5 E G M Q R, .k5 E G M R S
]
private def sp25 : List (OrigSpec) := [
  .k5 E G O Q R, .k5 E G R S T, .k5 E I K M O, .k5 E I K M R, .k5 E I K O R, .k5 E I K Q R, .k5 E I L Q R, .k5 E I L Q T,
  .k5 E I M O R, .k5 E I M Q R, .k5 E I M R S, .k5 E I O Q R, .k5 E J K O R, .k5 E J M O R, .k5 E J M R S, .k5 E J M R T,
  .k5 E J O Q R, .k5 E J R S T, .k5 E K L M Q, .k5 E L M O R, .k5 E M R S T, .k5 E O Q S T, .k5 F G I J M, .k5 F G I K R,
  .k5 F G I L O, .k5 F G I M O, .k5 F G I O R, .k5 F G I R S, .k5 F G J K M, .k5 F G J K O, .k5 F G J L O, .k5 F G J L Q
]
private def sp26 : List (OrigSpec) := [
  .k5 F G J M R, .k5 F G J O R, .k5 F G J O S, .k5 F G J R S, .k5 F G K O R, .k5 F G K Q S, .k5 F G M O R, .k5 F G M R S,
  .k5 F G O R T, .k5 F I K M O, .k5 F I K M R, .k5 F I K O R, .k5 F I K Q R, .k5 F I K Q S, .k5 F I L M O, .k5 F I L O Q,
  .k5 F I L O R, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L Q T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R, .k5 F I O Q S,
  .k5 F I O Q T, .k5 F J K M R, .k5 F J K O R, .k5 F J M O R, .k5 F J M Q R, .k5 F J M R S, .k5 F J O Q R, .k5 F J R S T
]
private def sp27 : List (OrigSpec) := [
  .k5 F K L Q R, .k5 F K M O R, .k5 F K M R S, .k5 F K O R T, .k5 F K R S T, .k5 F L M O R, .k5 F L O Q R, .k5 F L O Q S,
  .k5 F L Q S T, .k5 F M R S T, .k5 G I J M O, .k5 G I J M R, .k5 G I J O R, .k5 G I J Q R, .k5 G I J R S, .k5 G I J R T,
  .k5 G I K M O, .k5 G I K M R, .k5 G I K O R, .k5 G I K Q R, .k5 G I K R S, .k5 G I K R T, .k5 G I L M O, .k5 G I L O R,
  .k5 G I L Q R, .k5 G I L Q S, .k5 G I L Q T, .k5 G I M O R, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M R S, .k5 G I M R T
]
private def sp28 : List (OrigSpec) := [
  .k5 G I O Q R, .k5 G I O Q S, .k5 G I R S T, .k5 G J K M R, .k5 G J K O R, .k5 G J M O R, .k5 G J M R S, .k5 G J M R T,
  .k5 G J O Q R, .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M S, .k5 G K L M T, .k5 G K L Q R, .k5 G K L Q S,
  .k5 G K M O R, .k5 G K O R T, .k5 G K O S T, .k5 G K R S T, .k5 G L M O R, .k5 G L O Q R, .k5 G L Q S T, .k5 G M O Q R,
  .k5 G M O Q T, .k5 G M Q S T, .k5 G M R S T, .k5 G O Q S T, .k5 I K L M O, .k5 I K L M Q, .k5 I K L M S, .k5 I K M O R
]
private def sp29 : List (OrigSpec) := [
  .k5 I K M Q R, .k5 I K M R S, .k5 I K O R T, .k5 I K Q S T, .k5 I L M O R, .k5 I L M Q R, .k5 I L M S T, .k5 I L O Q R,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q R, .k5 I M O Q S, .k5 I M Q S T, .k5 I M R S T,
  .k5 I O Q S T, .k5 J K M O R, .k5 J K M Q R, .k5 J K M R S, .k5 J K M S T, .k5 J K O R T, .k5 J K O S T, .k5 J K Q R T,
  .k5 J K R S T, .k5 J M O Q R, .k5 J M O Q S, .k5 J M O Q T, .k5 J M O S T, .k5 J M R S T, .k5 J O Q S T, .k5 K L M O R
]
private def sp30 : List (OrigSpec) := [
  .k5 K L M O S, .k5 K L M O T, .k5 K L M Q R, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M S T, .k5 K L R S T, .k5 K M O Q R,
  .k5 K M O Q T, .k5 K M R S T, .k5 M O Q S T, .k6 A B D F G I, .k6 A B D F G M, .k6 A B D F I K, .k6 A B D F I L, .k6 A B D F I Q,
  .k6 A B D F K L, .k6 A B D F K M, .k6 A B D F L M, .k6 A B D F L Q, .k6 A B D F L S, .k6 A B D F L T, .k6 A B D F M Q, .k6 A B D F M S,
  .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G K L, .k6 A B D G L M
]
private def sp31 : List (OrigSpec) := [
  .k6 A B D G L T, .k6 A B D I K L, .k6 A B D I L M, .k6 A B D I L S, .k6 A B D I L T, .k6 A B D I M Q, .k6 A B D I O Q, .k6 A B D I Q S,
  .k6 A B D J K L, .k6 A B D K O Q, .k6 A B D L M O, .k6 A B D L M Q, .k6 A B D L M S, .k6 A B D L M T, .k6 A B D L O Q, .k6 A B D L Q R,
  .k6 A B D L Q S, .k6 A B D L Q T, .k6 A B D L R T, .k6 A B D L S T, .k6 A B D M S T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F I L,
  .k6 A B E F L M, .k6 A B E F L Q, .k6 A B E G I L, .k6 A B E I L M, .k6 A B E I L S, .k6 A B E I L T, .k6 A B E I O Q, .k6 A B E L M Q
]
private def sp32 : List (OrigSpec) := [
  .k6 A B F G I L, .k6 A B F G K L, .k6 A B F I K L, .k6 A B F I L M, .k6 A B F I L S, .k6 A B F J K L, .k6 A B F K M S, .k6 A B F K O Q,
  .k6 A B F L M Q, .k6 A B F L M S, .k6 A B F L Q S, .k6 A B F L Q T, .k6 A B F L S T, .k6 A B G J K L, .k6 A B I L M S, .k6 A B I L S T,
  .k6 A B L M O Q, .k6 A B L O Q S, .k6 A B L Q R S, .k6 A B L Q S T, .k6 A B M Q R S, .k6 A D E F I L, .k6 A D E F L M, .k6 A D E F L Q,
  .k6 A D E F L T, .k6 A D E G I L, .k6 A D E G K L, .k6 A D E I L M, .k6 A D E L M Q, .k6 A D E L O Q, .k6 A D E L Q S, .k6 A D E L Q T
]
private def sp33 : List (OrigSpec) := [
  .k6 A D F G I L, .k6 A D F I K L, .k6 A D F I L M, .k6 A D F I L S, .k6 A D F I O Q, .k6 A D F I Q S, .k6 A D F L M O, .k6 A D F L M Q,
  .k6 A D F L O Q, .k6 A D F L Q S, .k6 A D F L Q T, .k6 A D G I K L, .k6 A D I K O Q, .k6 A D I L M S, .k6 A D I L M T, .k6 A D I L S T,
  .k6 A D L M O Q, .k6 A D L M Q S, .k6 A D L M Q T, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D M Q R S, .k6 A E F G I L, .k6 A E F G K L,
  .k6 A E F I L S, .k6 A E F I L T, .k6 A E F I O Q, .k6 A E F J K L, .k6 A E F K M Q, .k6 A E F K M S, .k6 A E F K O Q, .k6 A E F L O Q
]
private def sp34 : List (OrigSpec) := [
  .k6 A E F L Q S, .k6 A E F L Q T, .k6 A E F L S T, .k6 A E G J K L, .k6 A E I M Q S, .k6 A F G I K L, .k6 A F G I L M, .k6 A F G I L S,
  .k6 A F G I L T, .k6 A F G I Q S, .k6 A F G J K L, .k6 A F L M O Q, .k6 A F L M Q S, .k6 A F L M Q T, .k6 A F L Q S T, .k6 A G I K L T,
  .k6 A G I K O Q, .k6 A K M O R S, .k6 A K M Q S T, .k6 A L M O Q S, .k6 A L M O Q T, .k6 A L M O R S, .k6 A L M Q R S, .k6 A L M Q S T,
  .k6 A L O R S T, .k6 A L Q R S T, .k6 A M Q R S T, .k6 B D F G I K, .k6 B D F G I L, .k6 B D F G K L, .k6 B D F I K L, .k6 B D F I L M
]
private def sp35 : List (OrigSpec) := [
  .k6 B D F I L S, .k6 B D F I L T, .k6 B D F I O Q, .k6 B D F J K L, .k6 B D F K O Q, .k6 B D F L M O, .k6 B D F L M Q, .k6 B D F L M S,
  .k6 B D F L M T, .k6 B D F L O Q, .k6 B D F L Q R, .k6 B D F L Q S, .k6 B D F L Q T, .k6 B D F L R S, .k6 B D F L S T, .k6 B D G I K L,
  .k6 B D G I L M, .k6 B D G I L S, .k6 B D G I L T, .k6 B D G L Q S, .k6 B D I K O Q, .k6 B D I L M T, .k6 B D I L S T, .k6 B D K M O Q,
  .k6 B D K O Q S, .k6 B D K O Q T, .k6 B D L M O Q, .k6 B D L M Q S, .k6 B D L M Q T, .k6 B D L O R S, .k6 B D L Q R S, .k6 B D L Q S T
]
private def sp36 : List (OrigSpec) := [
  .k6 B E F G I L, .k6 B E F G K L, .k6 B E F I K L, .k6 B E F I L T, .k6 B E F I M O, .k6 B E F J K L, .k6 B E F L M O, .k6 B E F L M Q,
  .k6 B E F L Q T, .k6 B E G I K L, .k6 B E G I O Q, .k6 B E G J K L, .k6 B E G K O Q, .k6 B E G K R S, .k6 B E I K O Q, .k6 B F G I K L,
  .k6 B F G J K L, .k6 B F I K O Q, .k6 B L M O R S, .k6 B L Q R S T, .k6 D E F G I L, .k6 D E F G K L, .k6 D E F I K L, .k6 D E F I L M,
  .k6 D E F I L S, .k6 D E F I L T, .k6 D E F I O Q, .k6 D E F J K L, .k6 D E F K O Q, .k6 D E F L M O, .k6 D E F L M Q, .k6 D E F L M S
]
private def sp37 : List (OrigSpec) := [
  .k6 D E F L M T, .k6 D E F L O Q, .k6 D E F L Q R, .k6 D E F L Q S, .k6 D E F L Q T, .k6 D E F L R S, .k6 D E F L S T, .k6 D E F Q S T,
  .k6 D E G I K L, .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G I O Q, .k6 D E G I R S, .k6 D E G J K L, .k6 D E G K O Q,
  .k6 D E G L Q T, .k6 D E I J K L, .k6 D E I K M O, .k6 D E I K M Q, .k6 D E I K O Q, .k6 D E I L M S, .k6 D E I L M T, .k6 D E I L S T,
  .k6 D E I M O Q, .k6 D E I M Q T, .k6 D E I Q S T, .k6 D E J K L S, .k6 D E J K L T, .k6 D E K M O Q, .k6 D E K O Q S, .k6 D E L M O Q
]
private def sp38 : List (OrigSpec) := [
  .k6 D E L M Q S, .k6 D E L M Q T, .k6 D E L O Q S, .k6 D E L O R S, .k6 D E L Q R S, .k6 D E L Q S T, .k6 D E M Q R S, .k6 D F G I K L,
  .k6 D F G I K M, .k6 D F G I L M, .k6 D F G I L S, .k6 D F G I L T, .k6 D F G I M Q, .k6 D F G I M S, .k6 D F G I O Q, .k6 D F G I Q S,
  .k6 D F G J K L, .k6 D F G K O Q, .k6 D F G L O Q, .k6 D F G L Q S, .k6 D F G M R S, .k6 D F I J K L, .k6 D F I K M O, .k6 D F I K O Q,
  .k6 D F I L M S, .k6 D F I L M T, .k6 D F I L S T, .k6 D F I M Q S, .k6 D F I M R S, .k6 D F K M Q S, .k6 D F K O Q S, .k6 D F K O Q T
]
private def sp39 : List (OrigSpec) := [
  .k6 D F L M O Q, .k6 D F L M O R, .k6 D F L M Q S, .k6 D F L M Q T, .k6 D F L Q R S, .k6 D F L Q S T, .k6 D F M Q R S, .k6 D G I K O Q,
  .k6 D G I L S T, .k6 D G I M Q S, .k6 D G I Q S T, .k6 D G K M O Q, .k6 D I M Q S T, .k6 D L M O R S, .k6 D L M Q R S, .k6 D L M Q S T,
  .k6 D L O R S T, .k6 D L Q R S T, .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G I K L, .k6 E F G I L M, .k6 E F G I L S, .k6 E F G I L T,
  .k6 E F G I O Q, .k6 E F G J K L, .k6 E F G K R S, .k6 E F I J K L, .k6 E F I K M Q, .k6 E F I K O Q, .k6 E F J K M Q, .k6 E F K M Q S
]
private def sp40 : List (OrigSpec) := [
  .k6 E F L M Q R, .k6 E F L Q R S, .k6 E F L Q S T, .k6 E G I K O Q, .k6 E G J K L T, .k6 E G J M O Q, .k6 E G J O Q T, .k6 E G J O R S,
  .k6 E G J R S T, .k6 E I M O R S, .k6 E L M O R S, .k6 E L O R S T, .k6 E L Q R S T, .k6 E M O R S T, .k6 E M Q R S T, .k6 F G I K L S,
  .k6 F G I K L T, .k6 F G I K M Q, .k6 F G I K O Q, .k6 F G I L M S, .k6 F G I L M T, .k6 F G I L S T, .k6 F G I M O Q, .k6 F G I M Q S,
  .k6 F G I M Q T, .k6 F G I M R S, .k6 F G I M R T, .k6 F G I O Q S, .k6 F G I O Q T, .k6 F G I O R S, .k6 F G I Q R S, .k6 F G J K L S
]
private def sp41 : List (OrigSpec) := [
  .k6 F G J K L T, .k6 F G J M O Q, .k6 F G K M O Q, .k6 F G K M Q S, .k6 F G K O Q S, .k6 F G L M O Q, .k6 F G L M Q S, .k6 F G L M Q T,
  .k6 F G L Q R S, .k6 F G L Q S T, .k6 F I J K L S, .k6 F I J K L T, .k6 F I K M O Q, .k6 F I K M R S, .k6 F I K O Q S, .k6 F I K O Q T,
  .k6 F I M O R S, .k6 F I O R S T, .k6 F L M O R S, .k6 F L M Q S T, .k6 F L Q R S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 G I K O Q T,
  .k6 G L Q R S T, .k6 G M Q R S T, .k6 I J K L Q S, .k6 I J K L Q T, .k6 I J K L S T, .k6 I J K O Q S, .k6 I J L Q R S, .k6 I J M R S T
]
private def sp42 : List (OrigSpec) := [
  .k6 I J O R S T, .k6 I K M O R S, .k6 I K O Q R S, .k6 I K O Q S T, .k6 I M O R S T, .k6 J L Q R S T, .k6 K M O R S T, .k6 K M Q R S T,
  .k6 K O Q R S T, .k6 L M O R S T, .k6 L M Q R S T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B F, .j44 A I D E B G,
  .j44 A I D F B E, .j44 A K B D E F, .j44 A K B D E G, .j44 A K B I D F, .j44 A K D E B F, .j44 A K D E B G, .j44 A K D F B E, .j44 A K D I B E,
  .j44 A K D I E F, .j44 A K D I E G, .j44 A K D I F G, .j44 A K E F B G, .j44 A K E I B F, .j44 A K F G B D, .j44 A K F I B E, .j44 A K F I E G
]
private def sp43 : List (OrigSpec) := [
  .j35 A K I B D G, .j44 A L B D I K, .j44 A L B D J K, .j44 A L D F J K, .j44 A L E F J K, .j35 A L B B D F, .j35 A L B D F I, .j35 A L B D G K,
  .j35 A L B E F K, .j35 A L B E G I, .j35 A L B E G K, .j35 A L D B E F, .j35 A L D B E I, .j35 A L D B E K, .j35 A L D B F I, .j35 A L D B F K,
  .j35 A L D B G K, .j35 A L D E F I, .j35 A L D E G K, .j35 A L D G I K, .j35 A L F B D G, .j35 A L F B D I, .j35 A L F B D K, .j35 A L F B G K,
  .j35 A L F E G K, .j35 A L F G I K, .j44 A M D L E F, .j44 A M D L F I, .j44 A M F K E G, .j35 A M D B D L, .j35 A M L B D F, .j35 A M L B D I
]
private def sp44 : List (OrigSpec) := [
  .j35 A M L B D L, .j35 A M L B E I, .j35 A M L B E K, .j35 A M L B F I, .j35 A M L D E F, .j35 A M L D E I, .j35 A M L D F I, .j35 A M L F G I,
  .j35 A O L B D I, .j35 A Q L D I O, .j35 A Q L F K O, .j35 A Q L I K O, .j35 A Q M D L O, .j35 A Q M F L O, .j44 B I D E F G, .j44 B I D F E G,
  .j35 B I D E F G, .j44 B K D E F G, .j44 B K D E G I, .j44 B K D E G J, .j44 B K D F E G, .j44 B K D F E J, .j44 B K D F G I, .j44 B K D F G J,
  .j44 B K D G E J, .j44 B K D G F J, .j44 B K D I E F, .j44 B K D I E G, .j44 B K D I F G, .j44 B K D I F J, .j44 B K D I G J, .j44 B K F I E G
]
private def sp45 : List (OrigSpec) := [
  .j44 B L D E E F, .j44 B L D E F I, .j44 B L D E G I, .j44 B L D E G K, .j44 B L D E I K, .j44 B L D E J K, .j44 B L D F J K, .j44 B L D G G I,
  .j35 B L D D F I, .j35 B L D E F I, .j35 B L D E F K, .j35 B L D E G I, .j35 B L D E G K, .j35 B L D E I K, .j35 B L D E J K, .j35 B L D F G I,
  .j35 B L D F G K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K, .j35 B L D I J K, .j35 B L F E J K, .j44 B M D E J K, .j44 B M D F G I,
  .j44 B M D I J K, .j44 B M D K G I, .j44 B M D L F K, .j44 B M D L G K, .j44 B M D L I K, .j44 B M D L J K, .j44 B M F L G K, .j44 B M F L J K
]
private def sp46 : List (OrigSpec) := [
  .j44 B M G L E I, .j35 B M D E F K, .j35 B M D E F L, .j35 B M L D F I, .j35 B M L E G K, .j44 B O D L J M, .j35 B O L E J M, .j44 B Q D F F L,
  .j44 B Q L M D K, .j35 B Q L D F O, .j35 B Q L D K O, .j35 B Q L E G I, .j35 B Q L I K O, .j35 B Q M D K O, .j44 D J F I E F, .j44 D K F G E J,
  .j44 D K F I E G, .j44 D K F I E J, .j44 D K F J F G, .j44 D K G I E J, .j35 D K F E G I, .j35 D K I E F G, .j35 D L E F G I, .j35 D L F E G I,
  .j35 D L F E G K, .j35 D L F E I K, .j35 D L F E J K, .j35 D L F F G I, .j35 D L F G I K, .j35 D L F G J K, .j35 D L G E J K, .j35 D L I E G K
]
private def sp47 : List (OrigSpec) := [
  .j35 D L I E J K, .j35 D L I F G K, .j35 D L I F J K, .j44 D M F G E J, .j44 D M F I J K, .j44 D M F K E F, .j44 D M F K E I, .j44 D M F K G I,
  .j44 D M F K G J, .j44 D M F K I J, .j44 D M F L E I, .j44 D M F L G I, .j44 D M F L J K, .j44 D M G L E I, .j44 D M G L J K, .j44 D M I K E G,
  .j44 D M I K E J, .j44 D M I K F G, .j44 D M I K F J, .j44 D M I K G J, .j35 D M E F I L, .j35 D M F E I K, .j35 D M F E I L, .j35 D M F G I K,
  .j35 D M F G I L, .j35 D M L E F I, .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F G I
]
private def sp48 : List (OrigSpec) := [
  .j35 D M L F G K, .j35 D M L F J K, .j35 D M L G I K, .j35 D M L G I L, .j35 D M L G J K, .j44 D O F M E I, .j44 D O F M E K, .j44 D O F M G I,
  .j44 D O F M I J, .j44 D O G L J M, .j44 D O I M F G, .j44 D O I M F J, .j44 D O L M E F, .j44 D O L M E G, .j44 D O L M E I, .j44 D O L M E J,
  .j44 D O L M F G, .j44 D O L M F I, .j44 D O L M F J, .j44 D O L M F K, .j44 D O L M G I, .j44 D O L M G J, .j44 D O L M G K, .j44 D O L M I J,
  .j44 D O L M I K, .j35 D O F E J M, .j35 D O F G J M, .j35 D O F I J M, .j35 D O K E J M, .j35 D O L E G M, .j35 D O L E J M, .j35 D O L F G I
]
private def sp49 : List (OrigSpec) := [
  .j35 D O L F G M, .j35 D O L F I M, .j35 D O L F J M, .j35 D O L F K M, .j35 D O L F L M, .j35 D O L G J M, .j35 D O L G K M, .j35 D O L I J M,
  .j35 D O M E G J, .j44 D Q F I G M, .j44 D Q F I G O, .j44 D Q F I K O, .j44 D Q F L G I, .j44 D Q F L K O, .j44 D Q F M G I, .j44 D Q F M I O,
  .j44 D Q F M K O, .j44 D Q G I E O, .j44 D Q G I K O, .j44 D Q G L J O, .j44 D Q G L K O, .j44 D Q I L K O, .j35 D Q F E F L, .j35 D Q F E I O,
  .j35 D Q F E L M, .j35 D Q F E M O, .j35 D Q F G I M, .j35 D Q F G I O, .j35 D Q F G K O, .j35 D Q F I J O, .j35 D Q I E G K, .j35 D Q L E F K
]
private def sp50 : List (OrigSpec) := [
  .j35 D Q L E F L, .j35 D Q L E F M, .j35 D Q L E F O, .j35 D Q L E G I, .j35 D Q L E G K, .j35 D Q L E G O, .j35 D Q L E I K, .j35 D Q L E I M,
  .j35 D Q L E I O, .j35 D Q L E J K, .j35 D Q L E K O, .j35 D Q L E L M, .j35 D Q L E L O, .j35 D Q L F G I, .j35 D Q L F G K, .j35 D Q L F G L,
  .j35 D Q L F G M, .j35 D Q L F G O, .j35 D Q L F I M, .j35 D Q L F I O, .j35 D Q L F J O, .j35 D Q L F K M, .j35 D Q L F K O, .j35 D Q L F L M,
  .j35 D Q L F L O, .j35 D Q L F M O, .j35 D Q L G I K, .j35 D Q L G I M, .j35 D Q L G I O, .j35 D Q L G J O, .j35 D Q L G K O, .j35 D Q L G M O
]
private def sp51 : List (OrigSpec) := [
  .j35 D Q L I J O, .j35 D Q L I K O, .j35 D Q L I M O, .j35 D Q L K M O, .j35 D Q L L M O, .j35 D Q M E F L, .j35 D Q M F I O, .j35 D Q M F K O,
  .j44 D R F O E F, .j44 D R F O G I, .j44 D R F O I J, .j44 D R G I E J, .j44 D R I K E J, .j44 D R I K E M, .j44 D R I O F G, .j44 D R I O F J,
  .j44 D R I O G J, .j44 D R K M E J, .j44 D R K O E J, .j44 D R K O E K, .j44 D R K O E M, .j44 D R K O F I, .j44 D R L O E F, .j44 D R L O F G,
  .j44 D R L O F I, .j44 D R L O F J, .j44 D R L O F K, .j44 D R L O G I, .j44 D R L O G J, .j44 D R L Q E J, .j44 D R L Q E M, .j35 D R F I J K
]
private def sp52 : List (OrigSpec) := [
  .j35 D R L F G I, .j35 D R Q F G I, .j44 D S F L L Q, .j35 D S F E I Q, .j35 D S F G I Q, .j35 D S F I M Q, .j35 D S F K O Q, .j35 D S L F G Q,
  .j35 D S L F I Q, .j35 D S L F J Q, .j35 D S L F K R, .j35 D S M F I R, .j35 D S M L Q R, .j35 D S Q E F L, .j35 D S Q F K R, .j35 D S Q M Q R,
  .j44 E K F I G J, .j44 E L F G J K, .j44 E L G J J K, .j35 E L F F G I, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j35 E L I F G K,
  .j35 E L I F J K, .j35 E L I G J K, .j44 E M F G J K, .j44 E M F I G J, .j44 E M F I J K, .j44 E M F K G J, .j44 E M F L G K, .j44 E M F L I K
]
private def sp53 : List (OrigSpec) := [
  .j44 E M F L J K, .j44 E M G I J K, .j44 E M I K F G, .j44 E M I K F J, .j44 E M I K G J, .j35 E M I F J K, .j35 E M L F G I, .j35 E M L F J K,
  .j35 E M L G J K, .j44 E O F G J M, .j44 E O F G K M, .j44 E O F I J M, .j44 E O F I K M, .j44 E O F J G M, .j44 E O F L J M, .j44 E O F M G J,
  .j44 E O G I J M, .j44 E O G I K M, .j44 E O I M F G, .j44 E O I M F J, .j44 E O I M G J, .j44 E O K M F J, .j44 E O K M G J, .j44 E O L M F G,
  .j44 E O L M F J, .j44 E O L M G J, .j44 E O L M G K, .j44 E O L M I K, .j35 E O F G J M, .j35 E O G F J M, .j35 E O I F J M, .j35 E O I G J M
]
private def sp54 : List (OrigSpec) := [
  .j35 E O K G J M, .j35 E O L F I M, .j35 E O L F J M, .j35 E O L G J M, .j35 E O L G K M, .j35 E O L I K M, .j44 E Q F G J O, .j44 E Q F L I M,
  .j44 E Q F L K O, .j44 E Q F M K O, .j44 E Q G I J K, .j44 E Q G I J O, .j44 E Q I L J O, .j44 E Q I L K O, .j44 E Q I M J O, .j44 E Q L M K O,
  .j35 E Q I F K O, .j35 E Q L F I M, .j35 E Q L F K O, .j35 E Q L G J K, .j35 E Q L G J O, .j35 E Q L G K O, .j35 E Q L I K O, .j35 E Q M F J O,
  .j35 E Q M F K O, .j35 E Q M G K O, .j35 E Q M I K O, .j44 E R F J G M, .j44 E R F K G J, .j44 E R F K G M, .j44 E R F O G I, .j44 E R F O G J
]
private def sp55 : List (OrigSpec) := [
  .j44 E R F O I J, .j44 E R G J F M, .j44 E R G M F J, .j44 E R G O F J, .j44 E R I J G M, .j44 E R I K F J, .j44 E R I K F M, .j44 E R I K G I,
  .j44 E R I K G J, .j44 E R I K M O, .j44 E R I O F G, .j44 E R I O J M, .j44 E R K M G J, .j44 E R K O F J, .j44 E R K O F M, .j44 E R K O G I,
  .j44 E R K O G J, .j44 E R K O G M, .j44 E R K O J M, .j44 E R L O F J, .j44 E R L O G J, .j44 E S I O G R, .j44 E T L Q G J, .j44 E T M O I L,
  .j44 F L G J J K, .j35 F L I G J K, .j35 F L K G I K, .j35 F L K G J K, .j44 F M G K G J, .j44 F M I K G J, .j35 F M I G J K, .j35 F M L G I K
]
private def sp56 : List (OrigSpec) := [
  .j35 F M L G I L, .j35 F M L G J K, .j35 F M L I J K, .j44 F O I L G J, .j44 F O I M G J, .j44 F O K L G I, .j44 F O K M G I, .j44 F O K M G J,
  .j44 F O K M I J, .j44 F O L M G I, .j44 F O L M G J, .j44 F O L M I J, .j44 F O L M I K, .j35 F O I G J M, .j35 F O K G I M, .j35 F O K I J M,
  .j35 F O L G I M, .j35 F O L G J M, .j35 F O L G K M, .j35 F O L I J M, .j35 F O L I K M, .j44 F Q I L G O, .j44 F Q I L J O, .j44 F Q I L K O,
  .j44 F Q K M G O, .j44 F Q K M J O, .j44 F Q L M I O, .j44 F Q L M J O, .j44 F Q L M K O, .j35 F Q I J M O, .j35 F Q K I J O, .j35 F Q K I M O
]
private def sp57 : List (OrigSpec) := [
  .j35 F Q L G I K, .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J O, .j35 F Q L G K M, .j35 F Q L G K O, .j35 F Q L G M O,
  .j35 F Q L I J O, .j35 F Q L I K O, .j35 F Q L I M O, .j35 F Q L J M O, .j35 F Q L K M O, .j35 F Q L L M O, .j35 F Q M G I K, .j35 F Q M G I O,
  .j35 F Q M G J O, .j35 F Q M G K O, .j35 F Q M I K O, .j44 F R I K G J, .j44 F R I K G M, .j44 F R I O G J, .j44 F R I O G M, .j44 F R I O J M,
  .j44 F R I O K M, .j44 F R K M G J, .j44 F R K M I K, .j44 F R K O G I, .j44 F R K O G J, .j44 F R K O G M, .j44 F R K O I J, .j44 F R K O I K
]
private def sp58 : List (OrigSpec) := [
  .j44 F R K O I M, .j44 F R K O J M, .j44 F R L O G I, .j44 F R L O G J, .j44 F R L O I J, .j44 F R L O I K, .j44 F R L Q G I, .j44 F R L Q G J,
  .j44 F R L Q J M, .j44 F R O Q G I, .j35 F R K I J K, .j35 F R L G J M, .j44 F S I O G R, .j44 F S K O I R, .j44 F S K O J R, .j44 F S K Q I R,
  .j44 F S K Q J R, .j44 F S L Q G R, .j44 F S L Q I R, .j44 F S L Q J R, .j44 F S L Q K O, .j44 F S L Q K R, .j44 F S M Q I R, .j44 F S O Q I R,
  .j35 F S L G I Q, .j35 F S L G I R, .j35 F S L G O Q, .j35 F S L I K R, .j35 F S L I M Q, .j35 F S L I M R, .j35 F S L I Q R, .j35 F S L J M R
]
private def sp59 : List (OrigSpec) := [
  .j35 F S L K M Q, .j35 F S L K O Q, .j35 F S L M O R, .j35 F S L M Q R, .j35 F S M G I Q, .j35 F S M G L Q, .j35 F S Q L M O, .j35 F S Q M Q R,
  .j44 F T L Q G I, .j44 F T L Q G J, .j44 F T L Q R S, .j44 F T L S J R, .j35 F T L G I L, .j35 F T L G R S, .j35 F T L I M Q, .j35 F T L I O Q,
  .j35 F T L I Q S, .j35 F T L K M Q, .j35 F T L K O Q, .j35 F T L K Q S, .j35 F T L M Q S, .j35 F T L O R S, .j35 F T M G I L, .j35 F T M L Q S,
  .j35 F T Q G I L, .j35 F T Q I R S, .j35 F T Q L M O, .j35 F T Q O R S, .j35 F T S G I L, .j35 F T S G L Q, .j35 F T S I Q R, .j35 F T S L M Q
]
private def sp60 : List (OrigSpec) := [
  .j44 G M I L J K, .j44 G M K L I L, .j44 G O I J J M, .j44 G O I L J M, .j44 G O I M I K, .j44 G Q I L J O, .j44 G Q I L K O, .j44 G Q I L M O,
  .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q K M J O, .j44 G Q L M K O, .j35 G Q I J M O, .j35 G Q I K M O, .j35 G Q L J M O, .j35 G Q L K M O,
  .j35 G Q M I K O, .j44 G R I K J M, .j44 G R I O J M, .j44 G R I O K M, .j44 G R K O I K, .j44 G R K O J K, .j44 G R K O J M, .j44 G R L O J M,
  .j44 G R L Q M O, .j44 G S I L J R, .j44 G S I M J R, .j44 G S I O J R, .j44 G S I O M R, .j44 G S I O O R, .j44 G S I Q J R, .j44 G S I Q K R
]
private def sp61 : List (OrigSpec) := [
  .j44 G S K O J R, .j44 G S K Q J R, .j44 G S K Q M R, .j44 G S L Q J R, .j44 G S L Q K R, .j44 G S M Q K R, .j44 G S M Q O R, .j44 G S O Q J R,
  .j44 G T I L R S, .j44 G T K O R S, .j44 G T L Q O R, .j44 G T O Q R S, .j44 G T Q S O R, .j35 G T I O R S, .j35 G T I Q R S, .j44 I M K L J K,
  .j35 I O L J K L, .j35 I O L J K M, .j35 I O L J L M, .j44 I Q K M J O, .j44 I Q L M J O, .j44 I Q L M K O, .j44 I Q L O K O, .j35 I Q K J M O,
  .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J L O, .j35 I Q L J M O, .j35 I Q L K M O, .j35 I Q M J K O, .j35 I Q O J K L
]
private def sp62 : List (OrigSpec) := [
  .j35 I Q O J K O, .j44 I R K O J K, .j44 I R K O J M, .j44 I R K O M O, .j44 I R L O K M, .j44 I R L Q J K, .j44 I R L Q J M, .j44 I R L Q J O,
  .j44 I R L Q K M, .j44 I R L Q M O, .j44 I R O Q J K, .j44 I R O Q J M, .j44 I S K M J R, .j44 I S K O J R, .j44 I S K Q J R, .j44 I S K Q M R,
  .j44 I S L M J R, .j44 I S L Q J K, .j44 I S L Q J R, .j44 I S L Q K M, .j44 I S L Q K O, .j44 I S L Q K R, .j44 I S L Q M R, .j44 I S L Q O R,
  .j44 I S M O K R, .j44 I S M Q K R, .j44 I S M Q O R, .j44 I S O Q J R, .j44 I S O Q M R, .j35 I S L J M R, .j35 I S L J O R, .j35 I S L K M Q
]
private def sp63 : List (OrigSpec) := [
  .j35 I S L K O Q, .j35 I S L M O R, .j35 I S L M Q R, .j35 I S M K O Q, .j35 I S O J K L, .j44 I T L Q J K, .j44 I T L Q K O, .j44 I T L Q M S,
  .j44 I T L Q O Q, .j44 I T L Q O R, .j44 I T L Q O S, .j44 I T L Q R S, .j44 I T L S O R, .j44 I T M O R S, .j44 I T M Q O R, .j44 I T O Q J R,
  .j44 I T O Q R S, .j44 I T Q S M R, .j44 I T Q S O R, .j35 I T L J K L, .j35 I T L J R S, .j35 I T L K M Q, .j35 I T L K O Q, .j35 I T L K O S,
  .j35 I T L K Q S, .j35 I T L K R S, .j35 I T L M O R, .j35 I T L M Q S, .j35 I T L O R S, .j35 I T L Q R S, .j44 J S K O M R, .j44 J S K Q M R
]
private def sp64 : List (OrigSpec) := [
  .j44 J S L Q M R, .j44 J S O Q M R, .j44 J T K O R S, .j44 J T L Q R S, .j44 J T O Q R S, .j44 J T Q S M R, .j35 J T K O R S, .j44 K R M O O Q,
  .j44 K S L M O Q, .j44 K S L Q M O, .j44 K S L Q M R, .j35 K S L M O Q, .j35 K S L M O R, .j35 K S L M Q R, .j35 K S L O Q R, .j35 K S Q O Q R,
  .j44 K T L M O Q, .j44 K T L M O S, .j44 K T L M Q S, .j44 K T L M R S, .j44 K T L Q M Q, .j44 K T L Q O Q, .j44 K T L Q O S, .j44 K T L Q R S,
  .j44 K T L S M R, .j44 K T L S Q S, .j35 K T L M O Q, .j35 K T L M Q S, .j35 K T L M R S, .j35 K T L O Q S, .j35 L S Q M O R, .j35 L T M O R S
]
private def sp65 : List (OrigSpec) := [
  .j35 L T M Q R S, .j35 L T Q M O R, .j35 L T Q O R S, .j35 L T Q Q R S, .j35 L T S M O R, .j35 L T S M Q R, .j44 M T O Q R S, .j44 M T Q S O R,
  .j35 M T Q O R S, .j35 O T Q Q R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))))) (.node (.node (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))) (.node (.node (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56)))) (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))) (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,P Q S T],[k A A A,k A A B,k A A M,k A A O,k A A R,k B L F,k G G B,k K D O,k A A Q,k B L E,k E K A,k G B S]), ([N F L M,N L M Q,P F I O,N L M O],[k A A M,k A A O,k A A R,k J D K,k B S J,k A A Q,k E K S,k J B J]),
  ([N G I O,P F L M,P R S T,N D M Q,N A M Q,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B I I,k B I K,k B L F,k B I T,k A A J,k G G I,k J Q K,k A A Q,k E L T,k J M D,k E G L,k B L E,k E K S,k E M E,k D A D,k B O A,k G A D,k D E R,k D R Q,k E B Q,k D F D,k G K J,k G S M,k F O I,k I M D,k F M F,k G L O,k D A J,k F M S,k D T T,k E S A,k K B T,k K D B,k K D R,k I J F,k B Q S,k D G R,k B R A,k J G D,k E J Q]), ([P E G I,N A M Q,P G I K,P R S T,N I O Q,P F L M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k B L F,k J Q R,k A A J,k G B B,k B S I,k A A Q,k B L E,k B R O,k D O O,k E G L,k J Q T,k F O I,k G A D,k I M D,k G O D,k B Q T,k D A J,k D F D,k A I S,k E J O,k F M F,k F M S,k F M T,k E S A,k B M D,k K B S,k K D R,k J T S,k K B D,k J G A,k E A B,k E J Q,k D E S,k J G D,k G K B,k D G R,k G L M,k I K I]),
  ([N L M T,N E G I,N I O Q,P R S T,N F L O],[k A A E,k A A K,k A A M,k A A R,k A A J,k K B S,k A A Q,k K D R,k J T S,k J G A,k E B S]), ([P M Q R,P G I K,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B L F,k F I K,k G A B,k G F F,k G F J,k G G G,k G G K,k G G I,k A A Q,k B L E,k J L S,k B S B,k E L L,k E O G,k B A M,k F R G,k G A D,k B O B,k E G L,k B S M,k J E T,k D F D,k B O A,k E D L,k F M F,k D T T,k K E L,k K E M,k J E R,k E E L,k K E O,k A R S,k D E E,k D F J,k D K I,k A R R,k G K I,k G S I,k G O M,k D F Q,k G L O,k I B Q,k K E Q,k E T O,k F J I,k D A Q]),
  ([P F L M,N F L O,P L M Q,P D F L,P R S T],[k A A E,k A A K,k B F M,k F T B,k A A J,k E Q R,k K E I]), ([N F L Q,N A F K,P A E G,N M O R,P K M O,P M O Q,P F G M],[k J E M,k J E G,k G K M,k E D O]),
  ([P F L Q,P A B D,N E I J,P E I K,P L Q T,P B E G,N D F G,P D G I,P G I R],[k A A A,k A A B,k A A K,k B L F,k D F Q,k B L E,k G S J,k A M K,k F E K,k A M I,k G G L,k E T T,k D B I,k G O O]), ([N B D F,N M O R,P R S T,P K M O,P E I K,N D F G,N E G I,N I O Q,N K L T,N F L O,P G J M,N B F G],[k A A D,k A A G,k A A K,k A A M,k A A O,k A E F,k D A Q,k D G K,k D G L,k D G O,k A R S,k D E E,k D K I,k E B E,k D A G,k A A J,k G G I,k D I M,k J B T,k A R R,k D A F,k E Q J,k K D O,k K D K,k J S L,k J T S,k E D G,k E B S,k J F M,k J G B,k K E A,k K F A,k J G F,k K E T,k F I J,k G L K]),
  ([P A B D,P D G K,P B D F,N I O Q,P R S T,N E G I,P D F L],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k E B O,k E S E,k B L F,k E B K,k J O S,k A A J,k B S I,k A A Q,k B L E,k J K E,k J B E,k B I D,k E R S,k E S Q,k D R F,k D R G,k D I M,k J K A,k B F E,k J T S,k E S J,k E B S,k I J J]), ([P M O Q,N D F K,P D E I,N M Q R,P K M O,N F L Q,N I O Q],[k J E M,k B O S,k G T F,k E E J]),
  ([P G I R,N F L Q,N J M R,N F L O,P D E I,N M Q R,P K M O,N I O Q,N J R S,P D E J,P B D K,P R S T,P B D F],[k A A G,k A A M,k A A O,k A A R,k D A G,k G G I,k A A Q,k D A F,k J F L,k J G F,k J G J,k K E K,k F J D,k F M B,k K F E,k G R J,k E O M,k E Q J,k J B S,k I D J,k B J I,k E E Q,k J S M]), ([N F L Q,N F L O,N J M R,N E G I,N I O Q,N K L T,P K M O,P R S T,N M Q R,P B D F,P D F L,P F G K],[k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k A R S,k D E E,k E B E,k D A G,k G G I,k J E F,k A A Q,k A R R,k D A F,k D R S,k E D L,k D F Q,k K D O,k K F D,k J S L,k D A L,k G I A,k K F F,k E B S,k J T S,k F K J,k K D K,k E O M,k E Q J,k J B S,k I D M,k E B M,k E E Q,k J S M]),
  ([N F L O,N E G I,P R S T,N I O Q,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k E B O,k K E R,k B L F,k A R S,k E B D,k A A J,k B M R,k G G I,k B S I,k A A Q,k E R A,k B L E,k A R R,k J R L,k E E E,k B A M,k F L R,k F R G,k G B S,k D F Q,k E D D,k G S J,k K E S,k J A R,k J B J,k G G J,k E M R,k K F B,k K F G,k F J M,k J T L,k K E A,k E B S,k J G A]), ([N E G I,N I O Q,P R S T,P G I K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K F I,k B L F,k J Q R,k A R S,k D K I,k B M R,k B S I,k A A Q,k B L E,k B R O,k A R R,k E E E,k F R G,k D F Q,k G S J,k A M E,k F E I,k F J J,k A M B,k G G L,k D A Q,k D B I,k E T Q,k G O O])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N L Q T,N B D F,P A B D,P G I K,N F L O,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A R,k B L F,k K E B,k A A J,k G G I,k J Q I,k J T L,k A A Q,k B L E,k J R E,k K E A,k E J F,k K D G,k B A M,k G A D,k J G A,k B R B,k B A K,k D F D,k D O A,k B R A,k F M F,k G Q A,k E J Q,k E A B,k E T Q,k J G D,k I K I,k D G R]), ([P J M R,N G I M,N E F I,N B D F,N F K O,N I K O,N J O Q,N O Q S],[k A A A,k A A B,k A A O,k K A T,k J R A,k E K Q,k D T K,k J F S,k F S E,k D G T]),
  ([N M O Q,N D L Q,N E F I,N B D F,N I O Q,N O Q S,N F K O,N I K O,N M Q R,P E G J,N F L O],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k E O O,k E Q K,k D I F,k E J G,k D F E,k B S I,k J Q T,k A A Q,k A O R,k A I R,k B Q T,k J B Q,k I G K,k E J O,k I Q S,k B M D,k K F L,k E J L,k E L F,k J B R,k J S M,k D G R,k D T S,k I D T]), ([N I R S,N G I R,P R S T,N I O Q,P G I K,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k D E S,k D O A,k D R R,k E B S,k E F L,k K E R,k B L F,k J Q R,k D A G,k A A J,k B M R,k G G I,k B S I,k F G S,k G M F,k E R A,k B L E,k B R O,k D A F,k E K S,k J R K,k E G M,k F G R,k F O I,k G A D,k G Q A,k I M D,k K E K,k B Q T,k D A J,k D F K,k D F D,k E J O,k E T L,k F M F,k F M T,k B M D,k I B A,k I D D,k E A B,k K F K,k G G J,k E T T,k E M R,k I I F,k K F M,k B O S,k I J B,k K D K,k E K M,k K B D,k G Q J,k E J Q,k E T J,k J F Q,k I K E,k D G R]),
  ([N I J M,P O Q T,N B D F,P G I K,N G I M,N J O Q,N O Q S],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k B L F,k D M M,k E F F,k E J L,k G F G,k B L E,k G M F,k E G L,k G A D,k F S R,k D F D,k K F L,k F M F]), ([P O Q T,N B D F,N O Q S,N I O Q,N F L O,P G I K,P E G J,P K M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k B Q F,k D S I,k E I G,k E K T,k B G J,k B L F,k J Q R,k D A B,k B S A,k G F G,k A A Q,k J T D,k B G Q,k F O Q,k G B D,k B L E,k K D E,k A O G,k B D O,k K B O,k G B F,k D A J,k K D K,k F R G,k G A D,k E O M,k E Q J,k D G L,k D F D,k J B S,k J B T,k F M F,k K F Q,k J D B,k J R A,k D G R,k D O D,k A L G,k G Q B,k F S R,k E T T,k K F M]),
  ([N B D F,N I O Q,P R S T,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K E R,k K F J,k B L F,k J Q R,k D A G,k A A J,k G G I,k A A Q,k E R A,k B L E,k B R O,k D A F,k E K S,k B A M,k F O I,k G A D,k I M D,k K E K,k D A J,k D F K,k D F D,k F M Q,k F M T,k J A R,k J B J,k K F K,k G G J,k F O D,k E M R,k J E F,k K F R,k D O J,k J T S,k K F O,k I T R,k J G F,k J G J,k F T T,k I G A,k I G K,k I S Q,k G M A,k J K E,k D B R,k F D I,k G I E]), ([N I O Q,P G I K,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K E R,k K F J,k K F S,k B L F,k A A J,k B M R,k G G I,k J Q S,k B S I,k A A Q,k E R A,k G B B,k A D M,k A D O,k B L E,k E K S,k J R K,k D O T,k D S E,k F L J,k F O I,k I M D,k J A K,k B Q T,k G O E,k A D Q,k D A J,k D F K,k F L G,k E J O,k A I S,k D I M,k E R S,k E S T,k J A R,k J B J,k B M D,k E S B,k E S E,k D R F,k D R G,k G G J,k J K E,k J K A,k B F E,k E M R,k J T S,k K B D,k E S J,k D J L,k E J Q,k I J I,k A O D,k I J K,k A R O,k D J E,k D G I,k J R A,k A J B,k I S R,k I S S,k A O E,k D F Q,k K F E,k E Q J,k K E F,k I D K,k E L F]),
  ([P E G J,P G J M,P J M O,P D E F],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A R,k B K B,k B S J,k J Q K,k E O G,k B J T,k E I K,k I M E,k F M L,k F M T,k A Q F,k J B T]), ([N M R S,N J M R,P J M O,P B D F,P G I K,P R S T],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k E E Q,k E L F,k K F T,k B L F,k A D O,k A A J,k A A Q,k B O K,k B L E,k K G A,k G D A,k A R R,k D F K,k E E D,k D F Q,k F O I,k G S J,k I O S,k F J J,k J E A,k F J M,k J T L,k K E A,k E B S,k J G A]),
  ([P O Q T,P B D F,P G I K,P I O Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k B L F,k G F G,k A A Q,k B L E,k B O B,k E G L,k G D M,k B O A,k F I Q,k D R Q,k E B Q,k D Q T,k G S M,k F O I,k J J R,k D A J,k E S E]), ([N J M R,P J M O,P R S T,P B D F,P G I K],[k A A D,k A A R,k K F T,k K G B,k E J L,k K G D,k J Q M,k K E F]),
  ([N I J M,N D F O,P R S T,N O Q T,N F O R,N F L Q,N B D I,N E F I],[k A A A,k A A D,k A A O,k A M O,k D J E,k D T K,k I J K,k I K R,k E J Q,k B Q Q,k K B D,k E J M,k J E I]), ([N M R S,P M O Q,N F L Q,N D F K,P D G J,N I K M,N J M R],[k A A O,k E M T,k E L F,k B S E,k G T I,k J E M]),
  ([P E G J,P B D F,P R S T,P G I K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K E R,k K F T,k B G J,k B L F,k A R S,k A D M,k A D O,k A A J,k G G I,k B S I,k A A Q,k E R A,k K G D,k F L L,k F O Q,k G B D,k I M E,k B L E,k G B B,k B A M,k A D Q,k D A J,k D F O,k A I T,k F L G,k J A K,k D S D,k E G L,k D I M,k A B B,k A I S,k J A R,k E R S,k E S T,k F L A,k F E L,k E S B,k E S E,k E M S,k D R F,k D R G,k J K E,k J E E,k F B G,k B F E,k E S J,k I J I,k K G F,k A Q Q,k A R O,k J R A,k J J O,k D G I,k K G E,k D D S,k A J B,k E Q J,k I S R,k A O E,k K G G,k K D M,k D M J,k J E M,k J J T,k E L S,k K E I]), ([P B D F,P G I K,P R S T],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K F T,k K G I,k B L F,k A A J,k A A Q,k B O K,k A R R,k D F K,k B L E,k G D A,k D F Q,k F O I,k B O B,k E E D,k B O A,k G S J,k E B Q,k F J J,k J E A,k F J M,k J T L,k K E A,k E B S,k J G A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P L Q T,N E I J,P B E G,N D F G,P E I K,P F L Q,P D F L,P A B D],[k A A A,k A A B,k A M K,k F E K,k B L F,k A M I,k G G L,k B L E,k E T T,k D B I,k G O O]), ([N E G J,P F L Q,P R S T,P G I K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K F T,k K G J,k B L F,k A R R,k D F K,k A A J,k J Q K,k A A Q,k B O K,k B L E,k D O T,k G D A,k F L R,k F O I,k F R G,k G O F,k E E D,k A E B,k D K I,k D A Q,k D I M,k K G K,k J T L,k K E A,k K F K,k E B S,k F E I,k I K L,k G G L,k E T Q,k D B I,k G O O]),
  ([P F L Q,P G I K,P R S T],[k A A A,k A A B,k A A K,k A A R,k K F T,k K G J,k K G L,k B G J,k B L F,k A A Q,k B O K,k F O Q,k I M E,k B L E,k D A J,k G A D,k D F D,k F M T,k F O D,k K F K]), ([P G I K,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K E R,k K F T,k K G J,k K G M,k B L F,k D A G,k G G I,k J Q K,k A A Q,k E R A,k B O K,k B L E,k D A F,k B Q R,k B A M,k G D A,k J E A,k B F Q,k B G A,k F L R,k F R G,k G A D,k G B S,k K E K,k B Q Q,k B A K,k B O B,k D S D,k J A R,k A E B,k D A Q,k D F D,k E J M,k B O A,k E M S,k D I M,k E S T,k K F K,k F M F,k D M T,k D T T,k G M F,k G Q A,k E T Q,k E T T,k I I B,k I I E,k I I F,k D G R,k J B I,k J E I,k J F Q,k D J F,k E J Q,k K B D,k K D K,k B O T,k E Q J,k I I L,k I E G,k K F Q]),
  ([N M O Q,N D L Q,N O Q T,P R S T,N I O R,N E F J,P A B D,N B D F,N F I O,N G M R,P E G J,N E L O],[k A A A,k A A M,k A A O,k A A R,k E M I,k E Q L,k K E F,k K G O,k E I I,k J Q K,k I R B,k D O K,k E D R,k E K A,k E L D,k E L F,k A I D,k I O O,k I I T,k J F G,k G M Q,k D I B,k E T F,k I I D,k I J R,k K B D,k E A J]), ([P J M O,N D L Q,P F J O,N B D F,N G M O,P M O Q,N F L Q],[k B R E,k J E L,k B R D,k D I B,k I I D]),
  ([N M R S,P M O Q,N F I K,P F G J,N J K M,N J M R],[k A A O,k A A R,k E Q B,k E L F,k B S E,k J A O,k J Q O]), ([P B D L,N J K M,P R S T,N I L T,P K M Q,N B D F,N F L Q,N E F J,P A B D,N F I O,N G M R,P E G J,P D E Q,P D E O,P L Q T],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k K G O,k E A D,k A Q D,k A Q F,k E T T,k G F L,k K A B,k A A J,k J Q K,k E K A,k D T F,k B B B,k A K K,k B R O,k K A M,k B Q R,k B D M,k I I T,k K A F,k J E E,k B A D,k B Q Q,k K G Q,k E A G,k J E G,k K G R,k B R F,k K G S,k K D M,k D S B,k J Q O,k K A E,k E L S,k K E I]),
  ([P D E F,P E G J,N F L Q,N B D F,P A B D,P R S T,P L Q T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k A A J,k B S I,k J Q K,k E K A,k E K B,k E I K,k E L D,k J E J,k B M R,k F M L,k F O Q,k I L S,k A Q F,k A I I,k F M K,k J A J,k D G O,k F M G,k F M J,k J Q E,k K A M,k K A O,k B F Q,k G G K,k B E J,k J F E,k J F F,k J A T,k B E I,k B E K,k E Q A,k D I J,k D I K,k A J A,k A J D,k K G T,k G O J,k G Q B,k D K F,k D O F,k B D D,k K A D]), ([N L M Q,P E I L,P R S T,P E F G],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k E R A,k A A J,k A A Q,k E K A,k G B Q,k J Q E,k I S K,k G A E,k D F R,k E K G,k F Q F,k K D R]),
  ([P M O R,P L M Q,P G J O,P E G J,P R S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A J,k J Q K,k G G J,k K E I,k D O T,k I Q J,k G O E,k F Q T]), ([P E I K,P B F I,N F G J,P L Q T,P I K O],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k F Q D,k I S F,k J Q K,k A A Q,k D O T,k G L Q,k G O E,k D B L,k F D R,k G G Q]),
  ([P M O Q,N F G J,P L Q T,P A B D,N M Q R,P E G J,P E F J,P I K O,N F I K,N M O R],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k A Q G,k E Q R,k J Q K,k A A Q,k B Q R,k D O T,k E F O,k E I K,k B Q Q,k G O E,k F L L,k E F T,k F Q R,k A D Q,k I O G,k E O T,k J Q O,k D M A,k K I E,k I O A,k I O B,k I O D,k E G F,k E I M,k D I Q,k D L J,k J L G,k B R D,k G O R,k I I O,k E T T]), ([P B D L,N F G J,P R S T,P E G J,P J M O,P K M O,P D F G,P G M O,P A B D,P L Q T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k E T T,k G F L,k J O T,k A E A,k J Q K,k B R O,k E F M,k B Q R,k A O R,k I G M,k A S J,k F L L,k F O Q,k G B D,k I D S,k I R B,k I R D,k A D Q,k D F M,k D L J,k E F S,k D I S,k B Q M,k I I Q,k K D M,k E G D,k E G G,k G L T,k I T T,k I G K]),
  ([N D L Q,N F G J,P R S T,P E G J,P J M O,P E F J,N B D L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D J T,k A A J,k G G I,k J Q K,k G B M,k G G E,k B T D,k E E M,k E I K,k E F R,k G B L,k A S G,k G O T,k B J O,k I R A,k I R B,k I S E,k D B O,k D L J,k E G D,k F A T]), ([P E G J,P L Q T,P R S T,P A B D,N B D F,N F L Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K I A,k G G I,k B S I,k J Q K,k A A Q,k E K A,k D F D,k D F F,k E K B,k B Q R,k E I K,k E L D,k J E J,k B M R,k B Q Q,k F F L,k I M I,k G A J,k K I B,k D G L,k E F T,k G G K,k K I D,k K I F,k B S B,k E M G,k E Q J,k E R G,k G A Q,k K I G,k K I I,k F T T,k E K I,k F R L,k G O R,k K A F,k D B L,k D L J,k K E F,k A B I,k I Q R,k E Q B,k F A Q,k J R I,k D L A,k D M A,k K I E])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N I K M,N F G J,P G I L,N B D L,P F I L,N E I K,P F J M,N F I K],[k A A K,k A A R,k I O B,k D T M,k A A Q,k D F F,k G O J,k F M D,k D K A]), ([P J M O,N O Q T,P R S T,N K M R,P G J M,N G L Q],[k A A A,k A A M,k A A R,k J L Q,k J Q K,k K E F,k B Q J,k E Q B]),
  ([N J K M,P I K M,N I L T,P R S T,N M Q R,N K M O],[k A A K,k E Q A,k E O T,k A A J,k K A E,k K E I]), ([P M O R,N F G J,P A B E,P E F L,P F G O,P L M Q,P D L M,P R S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A A J,k J Q K,k F T O,k K E I,k D O T,k F F A,k G O E,k G J L,k F Q T,k D K A,k I Q G]),
  ([N F G J,P E F L,P R S T,N B D L,N G L Q,N L Q R,N F I K,N E G J,N G I R,N G I O,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D S A,k D G L,k A R R,k D F K,k A A J,k G G I,k E G L,k E G T,k E K I,k J Q K,k A A Q,k D F Q,k A J O,k D O T,k E I K,k F R J,k F R L,k G O R,k F Q D,k G O T,k J Q E,k K A F,k K A M,k D L J,k B K S,k G G K,k B J J,k E B Q,k J M A,k D L R,k F D J,k G O L,k D M F,k D B G,k K I K,k J R I,k K I L,k E Q J,k J Q O,k K I M,k G Q O,k K I O,k E M D,k F E S,k F Q R,k G J L,k I O G,k D K A,k D D B,k F M D]), ([N L Q R,N B D L,N E G J,N F L Q,P R S T,N B D F,P L Q T],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k E A T,k K G O,k G F L,k D F K,k B S I,k E G T,k J Q K,k A A Q,k E K A,k E L Q,k E K B,k E I K,k B A O,k J G F,k J E J,k B M R,k A Q L,k J E A,k F O S,k K I Q,k B B B,k J G G,k J E F,k D K K,k E D L,k G O M]),
  ([P F G J,P I K M,P R S T,N E G J,N F L Q,N B D L,P D F I,P L M T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k A Q E,k A A J,k G G I,k J Q K,k E K A,k E O G,k B Q I,k B Q R,k E A E,k E B T,k B G A,k E D B,k B Q Q,k B B B,k J A J,k B J O,k E D E,k J E F,k F S J,k E D L,k J Q E,k G O M,k B F Q,k D K J,k J A T,k J B K,k J B T,k G G J,k E Q J,k E O T,k J Q O]), ([P G J M,N B J M,N G I O,N M O Q,P R S T,P D F G],[k A A I,k A A K,k A A M,k A A O,k A A R,k D Q A,k K G O,k A A J,k A A Q,k J L B,k E K A,k F R L,k K A F,k K A M,k K E F,k J M A,k D Q B]),
  ([N G J M,N D L Q,N B D L,N B D G,N F G J],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k D J T,k D L J,k B L F,k A A Q,k G F Q,k G O R,k E F R,k J L F,k B J O,k E G D,k G O S]), ([P J M O,P G J M,N G I O,P R S T,P D F G,N D L O,N B D L,N G L Q],[k G R E,k J L Q,k K I T]),
  ([N M O R,N B D L,N D L O,N K M O],[k A A A,k A A E,k A A M,k A A O,k A A R,k E O T,k E Q R,k J Q K,k A O O,k D O T,k G Q O]), ([N B D L,N E G J,P R S T,N B D F,N F L Q,P L Q T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K I R,k G F L,k A R R,k A A J,k G G I,k B S I,k J Q K,k A A Q,k E K A,k F T T,k G F I,k K D S,k B R O,k D F Q,k E K B,k D O T,k E I K,k J E J,k I I T,k A O R,k B M R,k A I G,k D G S,k J E A,k A I F,k A F Q,k D J Q,k I F D,k I F E,k A F G,k A F O,k D J G,k K I S,k D G L,k K J A,k K J B,k E Q J,k J Q O,k K J D,k G G J,k D J R,k A O Q,k J Q E,k F E Q,k F Q F,k F S J,k I M I,k I R O,k J D G,k D L I,k E A M,k G I G,k G M K,k D B F]),
  ([P D L M,P D F G,P R S T,P A B D,P B D L],[k A A G,k A A M,k A A O,k A A R,k K G O,k E T L,k E T O,k A A Q,k E K A,k K D S,k J Q E,k E K I,k F R J]), ([N L M Q,N D L M,P D E G,N G I M,P I K O],[k A A E,k A A M,k A A O,k A A R,k E L L,k J Q E,k B O G,k A O I,k J L J,k A O J,k E D L,k G S R]),
  ([P D F G,P I K M,P R S T,N K M O,N L M O,P D E G,P D E M,P A B D,P B D L,N D L R],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K J F,k E Q R,k B O E,k A A J,k J Q K,k A A Q,k E K A,k A K G,k I B S,k K E I,k E I K,k I A R,k I K S,k I Q L,k E B L,k K J G,k D F R,k B O I,k G G K,k E K F,k E K M,k F D J,k F O L,k F Q J,k K A M,k K I M,k B J J,k I O E,k D T G,k D D B,k F M D]), ([P M O R,P D E G,P R S T,P A B D,P B D L,N F L Q,P G J O,N B D F,N D L R],[k A A D,k A A I,k A A K,k A A M,k A A O,k K G O,k A A J,k B S F,k E K A,k G A A,k G B O,k G F E,k G G F,k G G J,k E J T,k I E I,k D G G,k D I I,k A R R,k K J I,k D F Q,k D G L,k D G M,k F Q D,k J B K,k J E F,k A L T,k B F Q,k E D L,k E T O,k J Q E,k A S A,k K D R,k F O J,k E K G])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P I K M,N G I L,N D L Q,P E G K,N B D F,P R S T,N E G J,P F G M,N D L O,P K M O,N J K M],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B L J,k D F K,k G G I,k J Q O,k E M G,k E Q J,k I D O,k J L B,k D K J,k E D D,k G M D,k G F R,k I I F,k E D R,k J F O]), ([N I K M,P F G M,N F I O,P R S T,P F I L,P D E F,N K L T,P D E G,N D I K,N F I K],[k A A K,k D S B,k G T R,k D T M,k A A J,k K D M,k F M J,k E D R,k K A M,k J F F]),
  ([N D F G,N E G J,P R S T,N D L Q,N B D F,N D L O,N M O R,N F L Q],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k K G O,k D G L,k D G M,k D G O,k D I G,k E Q R,k D F K,k A A J,k B S I,k J Q K,k E K A,k J E F,k I E D,k A I J,k E K B,k B Q R,k E B T,k I I T,k J E J,k E D L,k B M R,k B Q Q,k G D S,k J A J,k J A T,k D G S,k A S D,k E D E,k E O T,k I I B,k J E D,k K J L,k K J K,k F O L,k K A F,k K A M,k K B D,k J F E,k E D G]), ([N E F G,P E F K,P I O Q,P D F G,N I O R,P A B D,N D I K,N G R S],[k A A A,k A A B,k A A M,k A A O,k A A R,k D T J,k J Q K,k I J Q,k E L D,k E T F,k F R S,k G M K,k D K A]),
  ([P K M O,P I K M,P A B D,P G I L,P D F G,N E G J,N D L Q,P R S T,N B D F,N F I O,N B D G,N G I O,N G I M],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B M K,k B L G,k A R R,k J O T,k D F K,k A A J,k B S A,k G G I,k J Q O,k A A Q,k B M S,k I I T,k D F Q,k D A E,k E I F,k E Q J,k F D S,k F R L,k B M L,k D A D,k I G I,k K A F,k K A M,k I G G,k K A G,k K E F,k E B Q,k E E K,k E Q B,k F D J,k B M A,k B M O,k J F I,k J M B,k J R I,k K A D,k K A J,k D D O,k D I S,k F I J,k E D G,k I I F,k I I Q,k E A M,k B K Q,k E G D,k B K R,k K J O,k F M D,k I T K,k D D B,k D E K,k I Q Q,k G I K,k E I O,k G L J,k J M A,k I J S,k D I Q]), ([N K M O,N G O R,N D L Q,P D F G,P G I L,P D E G,N D L M,N E L M,N M O R],[k A A A,k A A K,k A A M,k A A O,k A A R,k E L S,k E O T,k B S I,k J Q K,k A A Q,k I A M,k E I K,k E D M,k I O G,k B K K,k D F F,k I G T,k F M D,k D T G]),
  ([N E F G,N O Q T,P R S T,P D F G,N D L Q,N I O R,P A B D,P E F K,N G O R],[k A A M,k A A O,k K G O,k D T G,k B S I,k E K A,k I G T,k E K B,k I I T,k J O L,k B M R,k K J O]), ([P G I L,N E G J,P R S T,N D L Q,P D F G,P A B D,N B D F,N F I M,N F I K,N G I O,N D L M,N E L M,N M O R,N G I R],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k D G T,k E I D,k A R R,k D F K,k A A J,k G G I,k E G L,k A A Q,k B J F,k D F Q,k E K S,k B L L,k I I T,k A K M,k F D S,k F R L,k F Q D,k I I B,k G F S,k E S O,k K A B,k K A F,k K A M,k E D E,k B J J,k E B Q,k K J R,k F D J,k K J Q,k B D K,k D J G,k D S B,k D D O,k E T F,k K D M,k I I F,k E A M,k K J S,k F M D,k D D B,k I O B,k E I O,k J M A,k D I Q,k I I O,k I J S,k K B D,k E D G]),
  ([N I K M,N I O R,N E G J,P R S T,N G I L,N M O R,P A B D,P E F J,N D I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k D J G,k E K G,k A A J,k D S D,k E K I,k J L F,k J Q K,k A D S,k F I I,k G B L,k B L L,k F I J,k D R S,k E I K,k F L Q,k G L I,k D G F,k G F S,k G L L,k I M I,k I O B,k E D E,k G I S,k A K A,k E I L,k J L E,k E T D,k J L B,k K A F,k D I Q,k K B D,k I J S,k E D G]), ([N I O R,P E F J,P R S T,P A B D,N D I K,N F G J,N G I L,N M O R,N E G J],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K K A,k E Q R,k B J A,k E K G,k A A J,k G G I,k D S D,k E K I,k J L F,k J Q K,k B L G,k B O F,k G B L,k E K S,k F I J,k D R S,k E D L,k E B T,k E I K,k D G F,k G L L,k J K S,k I M I,k G I S,k E O T,k A K A,k J Q O,k E Q J,k J L B,k D E F,k D I Q,k D K J,k E D D,k G I J,k G M L,k B M B,k G L J,k E T D,k I J S,k K A D,k E D G]),
  ([P E F G,N E G J,N D I K,P B E I,P A B D,P R S T,N F G J,N G I L,N M O R],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k B L F,k E Q R,k D F K,k A A J,k J L F,k J Q A,k E D L,k E G D,k E D A,k G S E,k B J O,k D F F,k G S R,k I M G,k K K B,k K A M,k E T D,k F A O,k G M L,k D B G]), ([P L Q T,P A B D,P R S T,N B D F,N F L Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K I J,k G F L,k D A G,k A A J,k B S I,k J Q K,k A A Q,k E K A,k D F K,k K J E,k B R O,k B T I,k E K B,k B Q I,k B Q R,k E B T,k J E J,k A B F,k A E A,k E T T,k E T Q,k F A A,k B M R,k E D B,k B Q Q,k D G S,k I G M,k I I T,k J E A,k B J O,k E D E,k I I B,k K J J,k E Q R,k K J M,k A O O,k B A A,k F R S,k I K S,k I A R,k E K L,k B E F,k K J T,k E K I,k J L F,k F D A,k D R S,k E D L,k G R M,k A J L,k A K T,k G S R,k I G K,k I I F,k D L I,k E A M,k A G G,k K K D,k D K A,k G M K,k E T D,k J O I,k K A M,k K J O]),
  ([N E G J,P F G R,P A B D,P R S T,N G L Q,N B D F,N F L Q],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K K E,k A A J,k G G I,k B S I,k J Q K,k A A Q,k E K A,k E B A,k K E B,k K E A,k E O G,k E K B,k J E J,k J T F,k J G F,k B G A,k B M R,k K B A,k J E A,k E D G,k J G B,k D G L,k K I Q,k I K G,k E T Q]), ([N I K M,N J M R,N K L T,P R S T,N E I K,P E G J,N F I K],[k E E B,k I O D,k K D M,k E L F]),
  ([N E F G,P A B D,N B D F,N F L Q,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K K E,k D S M,k D F D,k A A J,k G G I,k B S I,k J Q I,k J Q K,k E K A,k B O Q,k E I B,k J J K,k J T L,k K E B,k J J I,k K E A,k E O G,k E K B,k B R S,k K D E,k K D G,k E I K,k E L D,k J E J,k J T F,k K A M,k J G F,k J O Q,k B G A,k B M R,k F M L,k D G S,k K B A,k B J M,k D T I,k A I L,k E A J,k B J L,k B B K,k F Q D,k D T J,k K K F,k A Q F,k I L S,k J G B,k F M G,k F M K,k D O F,k J Q E,k G M G,k G Q B,k B F Q,k G G K,k E T Q,k J A T,k I K F,k I K J,k I K K,k E Q A,k D E D,k D I B,k E A O,k K D D,k J F G,k F F M,k K E I,k K K G,k E I T,k J R D,k J Q O,k E J A,k K E F]), ([P I K M,P E G J,N M O R,P R S T,P G J M,N O Q T,N G L Q,N L Q R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k E Q R,k K E J,k J Q K,k J R I,k D O T,k E L D,k K I L,k G O E,k E Q J,k F Q R,k J Q O,k I O I,k E O T])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P E G J,N O Q T,P R S T,N L Q R,N F L Q,N F G J,N G Q R,P G I L,P A B D,N L O R,P G J R,P L M Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k A Q F,k G B I,k J A D,k E O I,k E O J,k B S I,k J Q K,k A A Q,k E K A,k A Q G,k A T G,k B R J,k E K B,k D O T,k J E J,k F F F,k E G A,k B M R,k G O E,k K I D,k A K J,k F D O,k A K I,k E T Q,k G O R,k D B L,k D L J,k D L S,k A B I,k B B K,k F A Q,k K K J,k D L A,k D M A,k F Q D,k G G Q]), ([N G J M,P A B D,N L O R,P G J R,P G I L,N B D G,N F G J],[k A A I,k A A M,k A A O,k A A R,k D I Q,k D L J,k B S J,k A A Q,k I K M,k E O G,k G O R,k E T Q]),
  ([P G L Q,P F G L,N F L Q],[k B B L,k B B K]), ([N I K M,N J M R,N K L T,P R S T,P E F J,N E I K,N F I K],[k E E B,k I O B,k K D M,k E I O]),
  ([P A B D,N B D F,N F L Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K K E,k K K I,k A A J,k G G I,k B S I,k J Q I,k J Q K,k A A Q,k E K A,k B O Q,k E B A,k E E G,k E I B,k E K K,k J J K,k J T E,k J T L,k K E B,k K E A,k E O G,k E K B,k B R S,k K D E,k E I K,k E L D,k A Q B,k J J I,k J E J,k J T F,k K A M,k K I B,k B A O,k F M D,k D I L,k K B F,k J G F,k B M R,k G A J,k A Q A,k J O O,k J O Q,k K B A,k K K M,k D F F,k D R R,k G A I,k E F T,k E G B,k E S O,k K K K,k D J D,k K K L,k A R Q,k D F K,k K I Q,k J M A,k D F Q,k A J R,k E T L,k E T Q,k F Q D,k A K I,k A O S,k K K O,k J A B,k K J J,k J R D,k A L O,k K I L,k I A T,k E Q J,k E O T,k J Q O]), ([P M O Q,N M O R,P D E J,P B D L,P I K M],[k A A A,k A A E,k A A M,k A A O,k A A R,k E Q R,k J Q K,k J Q O,k F K K,k E E M,k E O T,k I A Q]),
  ([P J M O,N O Q T,P R S T,P G J M,P I K M,N G L Q,P F J M,P D F J],[k A A I,k A A K,k K I L,k I E A,k A A J,k J R D,k F T S]), ([P G I L,P I K M,P D E J,P R S T,P B D L,P G J M,N G L Q,P D F J,N E F J,N G I O,P D F G],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k A A J,k G G I,k J Q K,k A A Q,k E K A,k E E M,k F R J,k F R L,k J Q E,k K A F,k K A M,k G G K,k J M A,k E A F,k K K S,k E Q J,k J Q O,k K K R,k K I M,k K E I,k I A Q,k F K M]),
  ([P I K M,P G J M,P D E J,P B D L,P B E G,P R S T,N G L Q,P D F J,N E F J,N G I O,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K K T,k A A J,k G G I,k J Q K,k E K A,k E K G,k E K I,k J L B,k J L F,k E A E,k K D R,k F K Q,k E Q J,k E D L,k G T A,k I I T,k K K R,k G M L,k G G J,k F K E,k E K F]), ([N B D I,P E F I,N F G J,N A B D],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k G G M,k A A S,k D A I,k J Q K,k A A Q,k D E A,k E I K,k G L S,k F M L,k D B F]),
  ([P G J M,N G L Q,P D G I,N G I O,N A B D,N F I K,P R S T,P D F J,P D F G],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k A A S,k D A I,k D A J,k D A K,k D A L,k A A J,k E G L,k J Q K,k F Q D,k D F A,k E E M,k E I K,k E L D,k G J A,k F Q M,k F M L,k F O Q,k F R S,k D B G,k K L A,k B M G,k D T M,k E E B,k G G D,k K L B,k K D M,k F K D,k G T S,k I A B,k E E O,k E E Q,k D B A,k J L B,k J M A,k F K A,k K A M]), ([P E F G,P D E F,P B E F],[k A A A,k A A B,k A A M,k A A O,k A A R,k J Q K,k A A Q,k E L D,k F K S,k B J Q,k J L F,k B J O,k E G D,k F K T]),
  ([N B D F,N F L Q,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K K Q,k B S I,k J Q K,k A A Q,k E K A,k A A S,k D A I,k D A Q,k D A R,k D A S,k E K B,k E I K,k E L D,k J E J,k A K M,k B M R,k F M L,k F R S,k F R Q,k D B F,k B I T,k K L E,k D S Q,k D T D,k K L D,k K K M]), ([N G I L,P D E G,N M O R,P R S T,P G J M],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k K G O,k E Q R,k J L B,k G G I,k E K I,k J Q K,k E K A,k B O F,k E Q J,k F T T,k E L D,k J L G,k I I T,k J K S,k E D O,k E O T,k G T R,k J Q O]),
  ([N I K M,P A D F,N G I O,P R S T,P B D F,P G J M,P D E G,P G I L,N F I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k D E L,k D Q L,k E G K,k A D O,k A A J,k G G I,k E G L,k A A Q,k E B F,k A D B,k E K S,k B A S,k F D S,k F O L,k F E M,k F E D,k B A Q,k K A B,k K A M,k E R Q,k K D M,k K J L,k J M A,k D A L,k E E Q,k G T B]), ([N A B D,P I K M,P R S T,P G J M,N F L Q,P G I L,N M O R,N D G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K L F,k D B A,k D A L,k A A J,k G G I,k J Q K,k A A Q,k E K A,k D F A,k E E M,k B A S,k F I M,k G J A,k G S B,k K K M,k G R R,k K K R,k F K A,k J E F,k E Q J,k K A F,k J M F,k K E F,k K I L,k E E Q,k J R D,k I D Q,k F K O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P K M R,N E F I,P E J M,P R S T,P G K M,N G L Q,N G I O],[k A A G,k A A K,k A A M,k A A O,k J M B,k A A J,k G G I,k B S E,k G E T,k J L R,k I O L,k E Q J]), ([P J M O,P A B D,P B D F,N E F I,P E J M,P R S T,P G J M,N K M R,N G L Q,N F L O],[k A A K,k A A M,k A A O,k I O L,k K G J,k K I L,k I O Q,k A D M,k E K A,k G M S,k B D L,k A I S,k J K A,k E S E]),
  ([N F G J,N M O R,P R S T,N F L Q,P G J M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K L F,k B A F,k E Q R,k G G I,k B S I,k J Q K,k A A Q,k E K A,k A D M,k A D O,k E O G,k E K B,k D S J,k E E M,k E I K,k J E J,k K L E,k B G A,k B M R,k B E M,k F J B,k F L E,k I L T,k J E A,k B E L,k A K Q,k A Q F,k A Q S,k K K M,k D F K,k D F Q,k K L G,k B A Q,k F I M,k D D K,k K L I,k K L J,k A A T,k E R Q,k E R S,k F A S,k A I M,k G R S,k G R T,k D R F,k D R G,k E D L,k D F T,k F B G,k B F E,k J E F,k E S J,k D L O,k A M D,k K L K,k A O O,k D M J,k K L L,k E Q J,k J E M,k E O T,k G T D,k J E K,k B Q D,k E K L,k B Q B,k I A L,k E B Q]), ([N M O R,P G J M,P R S T,N F L Q],[k A A A,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k K G O,k K L M,k E Q R,k G G I,k J Q K,k E K A,k B O F,k E O G,k E L D,k J E J,k J Q E,k B G A,k J A O,k B F Q,k J B T,k J A T,k E Q J,k E O T,k J Q O]),
  ([P E G I,N J K M,N K M O,P I K M,P R S T,P D E G,P G I L],[k A A G,k A A M,k A A O,k K G O,k F O J,k F O L,k E K A,k K I M,k J Q E,k G G K]), ([P I L T,P A B D,P B D F,N F L Q,N F G K,P G I L],[k A A M,k A A O,k A A R,k A A Q,k F G I,k J J M,k G I O,k E S E,k D J Q,k I E O]),
  ([P A B D,P M Q T,P R S T,N F L Q,N I M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K K Q,k A A J,k B S I,k J Q K,k A A Q,k E K A,k A B B,k A D M,k E K B,k E I K,k E L D,k J E J,k A B A,k B M R,k B E M,k F L E,k B B Q,k J E A,k B E L,k A Q S,k E R S,k D F Q,k D R F,k J D G,k E R Q,k A I M,k D Q S,k I L S,k D F K,k G R S,k E D L,k J E F,k J L F,k K L R,k K A M,k E B Q,k F O J,k G S G,k J Q E,k A D E,k E S E,k G G K,k F F A,k J J Q,k I A L,k E K M]), ([P G I L,P E G I,P B D L,P D E J,N K M O,P I K M,P R S T,P D E G,P M Q T],[k A A A,k A A M,k A A O,k A A R,k K G O,k F O J,k K L Q,k J Q K,k E K A,k E E M,k J Q E,k I A Q,k F K M]),
  ([N I L T,N L M O,P R S T,P B D L,P D E J,N K M O,P I K M,P D E G,P M Q T,N G I O],[k A A I,k A A K,k A A J,k K A M,k E B Q,k K L T,k E K F,k E K G,k B O J,k K D R]), ([P M O R,N F L Q,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K L F,k A A J,k B S F,k B S I,k J Q K,k A A Q,k E K A,k G G D,k G G F,k G G J,k K E I,k E J T,k E K B,k D F A,k E E M,k E I K,k J E J,k K L S,k B M R,k F J B,k B B Q,k D A J,k D A L,k G J A,k J E A,k A L F,k G R T,k G S S,k K M A,k D B B,k F I T,k E G Q,k E G S,k F K E,k K D R]),
  ([P I L T,N F I K,P E G K,P F I L,P B D F],[k A A A,k A A K,k A A M,k A A O,k A A R,k F I T,k A D M,k J Q K,k G R S,k F L B,k E L D,k D F K,k I L S]), ([N D E G,P B D F,P F I L,N F I K],[k A A A,k A A K,k A A M,k A A O,k A A R,k A D O,k D A J,k D F K,k J Q K,k E R Q,k E L D,k I L S,k A I M,k A I O]),
  ([N F L Q,P R S T],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k K G O,k K L F,k K M B,k A A J,k B S I,k J Q K,k E K A,k A D M,k A D O,k K L O,k E K B,k B Q R,k E L D,k J E J,k K L E,k B M R,k B Q Q,k B J R,k D S Q,k D S T,k J A J,k J E F,k K M E,k E D L,k F O Q,k G R S,k K M D,k E D E,k F J A,k K A F,k K A M,k J E D,k J F E,k K B D,k E D G]), ([N M O Q,N K M R,N O Q T,P R S T],[k A A A,k A A I,k E R I,k K E F,k J O T,k E Q B]),
  ([P D F I,N F I K,P D E G,N O Q T,P B D F,P R S T,N I O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K M F,k B B S,k A D M,k A D O,k A A J,k B S I,k J Q K,k A A Q,k B E B,k G F D,k K L E,k E G M,k E L D,k B D B,k B E D,k E R R,k E K I,k B M R,k F O Q,k B L S,k A L L,k G O I,k A A S,k D A L,k F I M,k F J A,k F J M,k D B G,k D T T,k K B B,k K E A,k A O T,k E D G,k F L K,k J F E,k D D K,k D Q E,k K L I,k J R D,k K M G,k J Q O,k K K R,k K L T,k K E I]), ([P M O R,P A B D,P J K M,P F L M,P G I O,N D F M,P R S T],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k B J A,k A A J,k B S I,k A A Q,k G F A,k G F E,k K E I,k E K B,k B A S,k I B G,k B M R,k D I M,k J E R,k G F F,k E R A,k F G O,k G E G,k G K D,k D R T])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F I K,N I L T,P B D F,P R S T,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K M F,k B B S,k A D M,k A D O,k A A J,k G G I,k B S I,k E G L,k J Q K,k A A Q,k G F D,k K L E,k K A M,k E O G,k E G M,k K A F,k D S J,k E E M,k E I K,k E E F,k E K I,k B F T,k B M R,k K M I,k I L T,k F L E,k D Q L,k G R T,k A Q S,k J R I,k D A L,k D F Q,k K M G,k E S B,k E S J,k J Q O,k G S G,k E B Q,k J E R,k E S F,k G F F,k I A F,k K I M,k G T M,k I M T,k K M J,k G D F,k E O D,k E E I,k F G L,k G E E,k G T O,k G K D,k D I M,k I F L,k E S L,k J K K,k J K L,k J T O,k I J J,k E B S]), ([P A B D,P J K M,P B D F,P F I K,P L M O,P M O Q,N I O R,P R S T,P D E G],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k E R O,k B S M,k K G J,k K M F,k A A J,k B S I,k J Q K,k A A Q,k D Q R,k B S L,k E S B,k G F D,k E K B,k D S J,k B A O,k B F T,k E K I,k B M R,k G T M,k G E E,k E S J,k G S G,k F G L,k G T Q,k E B J,k E B Q,k G K D,k B D Q,k D I M,k I F L,k E S L,k J K J,k J K L,k E B S,k I J J]),
  ([P J K M,P M O Q,N M O R,P B D F,P F I K,N I O R,P R S T,P D E G],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k B L K,k E Q R,k J Q K,k B L I,k K M L,k D F A,k D A L,k G J A,k K K R]), ([P D F L,P F I K,P R S T,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A R,k K G O,k K M F,k A A J,k G G I,k J Q I,k F J M,k E O G,k K D G,k K E A,k F J J,k E K D,k J G E]),
  ([N I L T,P B D F,P R S T,P D E G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K G J,k K M F,k K M K,k A A J,k J Q I,k J Q K,k E K A,k G F D,k B A L,k K M O,k K A M,k D S J,k E E M,k G E R,k J F A,k E K I,k E L Q,k G S K,k G F F,k G S G,k G S I,k D A L,k E B F,k E B Q,k E S F,k J R I,k E D K,k K M G,k G E A,k K I M,k G T M,k K M M,k K M J]), ([P M O R,N M Q S,N E G I,P A B D,P F L M,P J K M,N D F M,P R S T],[k A A K,k A A R,k K M J,k A A J,k A A Q,k E B Q,k G G D,k K E I,k J S K,k E B L,k G D I]),
  ([P J K M,P M O Q,N E G I,P D E I,N D F Q,N D F M,P R S T,P I L T,N D F L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k D A G,k E B K,k A A J,k J Q K,k A A Q,k E B G,k E B I,k G F D,k D A F,k B J D,k D A E,k D O T,k D S J,k E E M,k B A S,k B M R,k E E F,k B J B,k G O E,k G Q F,k G T M,k G S K,k I M T,k I A F,k I F J,k D A L,k G D F,k J Q E,k J A G,k G F B,k I F I,k B T R,k K M R,k G D K,k E E I,k E F B,k B Q B,k G E E,k E B Q,k G T O,k I F L,k E S S,k D I M]), ([P M O Q,N E G I,P R S T,P D E I,N D F Q,N D F M,P I L T,N D F L],[k A A G,k A A K,k A A M,k A A R,k K G O,k K M F,k K M S,k A A J,k A A Q,k E B F,k E B G,k E B I,k G F D,k J Q O,k E E F,k E O T,k I A F,k G G D,k K E I,k J Q E,k E B L,k G G K,k G D I,k E Q A,k B M L]),
  ([P B D F,P D E G,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K G J,k K M F,k K M Q,k A D M,k G G I,k B S I,k J Q K,k A A Q,k G F D,k B O Q,k E K B,k E E M,k E K I,k F J M,k F L I,k B M R,k F O L,k J K F,k J K I,k G S K,k I M F,k E B F,k D A L,k D F T,k D F Q,k J R I,k E S I,k E S L,k K M T,k E Q J,k K M G,k I O S,k G D M]), ([N E G I,N M O Q,P R S T,N I O R],[k A A G,k A A M,k A A R,k K G O,k K M F,k E B Q,k A A Q,k E B F,k E B I,k G F D,k B M R,k J R I,k G D M,k K M G]),
  ([N F I K,P F G K,P R S T,P A B D,N B D F,N I K M,N E I K,P F J M,P G J M],[k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B A J,k K M F,k D T M,k I O B,k J A O,k A A J,k G G I,k E E D,k B E B,k G F D,k D F F,k D G L,k E O G,k B E D,k E K I,k F R T,k A R F,k F M D,k K I K,k F O D,k E T Q,k J T F,k K E A,k J O J,k I K G,k D T J]), ([N D E J,P A B D,P E G I,P R S T,P J M O,N I K M,N G K M,N M R S,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k A J I,k A J J,k A J K,k K O A,k D F T,k G G I,k J Q K,k A A Q,k D R K,k E K A,k G F D,k E O G,k D O T,k F Q D,k E K I,k G O F,k A T B,k D L A,k E S O,k F D J,k A T A,k D I Q,k J R F,k E I O,k I O B,k D D B,k F M D,k D S T,k K O D,k F S G,k D G R,k G L R,k J D B,k D B G,k F E I,k G G S]),
  ([N D F I,P B E I,P J M O,N E G J,N B D F,P E G I],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k D G R,k G L R,k B S J,k J Q K,k B A F,k D B G,k D K J,k E O G,k D O T,k G G S,k J B T,k G O F,k F E I]), ([P G J M,P A B D,P D E J,P J M O,N I K M,P G I L,P F I L,N E I K,N F I K,N M R S,N I O R,N G I O],[k A A M,k A A O,k J A O,k B I S,k J M A,k B S J,k E E Q,k E I O,k E M E,k I D Q,k K I K,k E T Q]),
  ([P A B D,P E G I,P R S T,P J M O,N I K M,N M R S,N G K M,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k A J I,k K O A,k K O E,k A A J,k G G I,k B S I,k J Q K,k D R K,k E K A,k B E B,k G F D,k E O G,k E K B,k D O T,k E L D,k F Q D,k B E D,k E K I,k B L M,k B M R,k G O F,k F O Q,k D L A,k E S O,k F O L,k B L S,k F O M,k A M K,k K O F,k K A M,k A M I,k F S G,k K O G,k D I Q,k D K J,k G O L,k E T Q,k E T T,k K B B,k K E A,k E D G,k I K M]), ([N M O Q,P D E G,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k K O A,k D A G,k A A J,k G G I,k B S I,k J Q K,k A A Q,k E K A,k G F D,k D A F,k E Q J,k E K B,k D O T,k E L D,k E K I,k B M R,k G O F,k F O Q,k F T E,k A R R,k J S G,k D F Q,k K O B,k F Q D,k F O L,k F O M,k K A F,k K E F,k K M G,k J M B,k J R I,k D L A,k K O I,k K O F,k D A I,k D A L,k D A Q,k F S G,k F M D,k F R S,k D T M,k D S Q,k K L B,k J M A,k F K D,k E E Q,k G T S])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N A B D,N I K M,N M R S,P I K O,N I O R,N G I O,P G I L,N B D F],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k E F K,k D A Q,k D A R,k D A I,k D A L,k J Q K,k F S G,k F M D,k E L D,k D T M,k F R S,k D S Q,k K L B,k J M A,k F K D,k E E Q,k G T S]), ([N I K M,P D E G,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k K O A,k D A G,k A A J,k G G I,k B S I,k J Q I,k J Q K,k A A Q,k B I G,k D R K,k E B F,k E J S,k E J T,k E K A,k G F D,k D A F,k E O G,k E K B,k B Q R,k D O T,k E L D,k B I F,k A J E,k G G F,k E K I,k B M R,k B Q Q,k G O F,k F O Q,k F Q D,k F D J,k F O L,k F O M,k F T E,k E D E,k D L A,k K A M,k K B K,k K O K,k K O I,k B K D,k E I L,k I O B,k D D B,k F M D,k D S T,k K O D,k F L T,k F S G,k A G D,k G L R,k D B G,k F A J,k G G S,k F E I,k F E K,k E A S,k K E A]),
  ([P F L M,P L M Q,P D F L,P R S T,P M O Q],[k A A E,k A A K,k F T B,k F S S,k A A J,k E Q R,k K E I]), ([P D E F,P D F G,P A B D,P E G I,N E G J,N G I O,P E F L,P R S T,N F G J],[k A A G,k A A I,k A A K,k A A M,k A A R,k K M F,k B I T,k A A J,k G G I,k A A Q,k F O A,k F O B,k F O D,k E M E,k E K I,k J S G,k J T L,k K E A,k F M D,k B J K,k D K A,k B J M,k F A J,k B J L,k D B G,k D T J,k G O L,k I K G,k E T Q]),
  ([N G I O,P A B D,P R S T,P D E G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k K O A,k K O J,k K O L,k D A G,k A A J,k J Q K,k E K A,k G F D,k J Q O,k D A F,k D O T,k E E M,k E I K,k E L D,k E K I,k G O E,k G O F,k F O Q,k F T E,k J S G,k E B Q,k F D J,k F O J,k K L Q,k J Q E,k K O M,k I M S,k J A T,k D G L,k K O O,k D D B,k I O G,k F Q R,k F Q T,k E J E,k K E I]), ([P G I O,N K M O,P R S T,P M O Q,N B D F],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k B G Q,k A A J,k B S I,k J Q K,k A A Q,k E K B,k B J T,k D O T,k B M R,k G O F,k F R Q,k J E R,k D G L,k G F F,k E R A,k K O M,k J A T,k J B J,k E O T,k G G J]),
  ([P D E G,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K M F,k K O A,k K O J,k K O L,k D A G,k A A J,k J Q K,k G F D,k J Q O,k D A F,k D F A,k D O T,k E K I,k K O R,k G O F,k K O Q,k F T E,k D A L,k G J A,k J S G,k K K R,k E B Q,k K E I,k K L T]), ([N F G J,P M O R,P R S T],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k K M B,k K O S,k J Q K,k G F D,k D F K,k B Q R,k E E F,k A Q F,k B Q Q,k A Q G,k E F T,k K I B,k K I D]),
  ([P M O R,P R S T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K M B,k K O S,k K O T,k A A J,k J Q K,k D F K,k K E I,k E L D,k G A J,k I M E,k D F D,k F O D,k I J E,k B T A,k G A B,k B T B,k E R A]), ([P F G J,P R S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k K O S,k K Q A,k D A G,k A A J,k G G I,k B S I,k J Q I,k J Q K,k E K A,k D A J,k D F K,k E Q R,k D A F,k E O G,k E K B,k D O T,k E I K,k E L D,k B L M,k B M R,k G O E,k G A J,k G B D,k I M E,k B L S,k D F D,k A I S,k G B A,k F D G,k F M L,k F M O,k F M T,k F O D,k E S B,k J S G,k J A T,k J T I,k K B B,k K D G,k K E A,k E O T,k E A J,k E J Q,k E K D,k J G B,k J G D,k J G E,k D O F,k A Q S,k I L S,k G Q B,k D D G,k F M K,k E T Q,k F Q D,k I K J,k D I B,k J F G,k K K G,k J Q O,k J R D,k K M G]),
  ([N L Q T,N I K M,P R S T],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K G O,k K O L,k K Q B,k A A J,k G G I,k E K K,k J Q K,k A A Q,k D M Q,k E K A,k A D R,k D A J,k D F K,k B A F,k K E A,k E O G,k G O A,k J T F,k A Q F,k K B A,k A Q T,k E G B,k G A O,k J A D,k K K L,k D M A,k F D O,k I O D,k F Q D,k G G Q,k G L Q,k D B L]), ([N I K M,P R S T],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k K O L,k K Q B,k K Q D,k J Q K,k A A Q,k E K A,k G F D,k D A J,k D F K,k B A F,k D O T,k E F O,k D O Q,k E K I,k A Q F,k G O E,k I M E,k A Q T,k A I S,k G A O,k A M K,k D M A,k A M I,k A G T,k E T T,k F B L,k G O R,k D B L]),
  ([P R S T],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K G O,k K M F,k K O S,k K Q A,k K Q B,k K Q E,k J Q K,k A A Q,k E K A,k G F D,k D F K,k E Q R,k D O T,k E I K,k E K I,k J R I,k A Q F,k G O E,k A Q G,k G A G,k K A F,k K M G,k F Q R,k J Q O,k I O G,k E O T]), ([P M O Q,P E F J,N M O R,P I K M],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k E Q R,k J Q K,k J Q O,k D O T,k E I K,k E O T,k G O E,k I O G,k F Q R]),
  ([P E G J,N M O R,P G I L,P A B D,P F L Q,N F G J,P I K M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k A Q F,k B L G,k B A F,k B M E,k B S J,k B E B,k J Q K,k A A Q,k A Q G,k K Q G,k A Q T,k E O G,k B Q R,k D O T,k G A D,k G A F,k I M B,k B S B,k E Q J,k E R G,k A R G,k E Q I,k G O E,k E K A,k G A T,k G A M,k A R L,k J S S,k J R F,k E R K,k E F S,k F R E,k I R B,k J S E,k A K J,k F D O,k D M B,k A K I,k E T Q,k G O R,k D B L,k D L L,k G G Q,k I T I,k F Q A]), ([P E F J,N E I K,P G I L,N F G J,P A B D,P F L Q,N M O Q,P I J M,P I K O,P D E I,P I O Q,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k A Q G,k A S T,k G G A,k J Q F,k B E B,k J Q I,k J Q K,k A A Q,k A Q R,k B T O,k E Q J,k B Q R,k D O T,k G A F,k I M B,k A I M,k A Q A,k A R G,k E Q I,k G O E,k J S S,k G A T,k A K M,k A R L,k E R K,k J R F,k E S O,k F R E,k E F S,k E Q O,k J S E,k K B K,k B I O,k I T E,k E E B,k E I R,k K Q I,k J S A,k B G T,k D I R,k D K K,k I E E,k G O L,k E T Q])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P E F L,P G M O,P A B D,P G I L,N G I K,N F G J,N E G J,P I K M,P F L Q,P D E F],[k A A A,k A A I,k A A M,k A A O,k A A R,k K Q F,k A I T,k F O A,k F O B,k F O D,k B S I,k B S J,k E K A,k J Q K,k A A Q,k A I S,k J R E,k J R I,k E K B,k E O G,k J S D,k F M D,k E S B,k E Q I,k E R J,k B M R,k E Q F,k D K A,k D G L,k J S E,k J T K,k F A J,k F R Q,k E B J,k D B G,k J M M,k G O L,k D T F,k E T Q,k I D S]), ([N B D F,P B D L,P A B D,N E F I,P F L Q,P I K O,N F I J],[k A A A,k A A M,k A A O,k A A R,k K Q F,k A E O,k D G R,k J Q K,k G R G,k F S G,k B Q R,k A M I,k D T O,k E Q I,k E T S,k J S E]),
  ([P B D L,N M O Q,P F L Q,P A B D,P I O Q,P D E I,N G I K,P D E G,P G I L,N E F I,P I K O,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k B I B,k K Q L,k D T Q,k A A J,k G G A,k B S I,k J Q K,k A A Q,k E S B,k E Q J,k B Q R,k D S J,k E E M,k B A O,k G S G,k G S I,k E Q I,k E T I,k G S K,k E B J,k E D M,k D F T,k J S E,k B K K,k I O S,k E T S,k G D L,k G D O,k I G I,k I I M,k E R K,k I T L,k D I M,k F G Q,k G E J,k D J M,k G K D,k B K T,k I B J]), ([P B D F,P I O Q,P A B D,P F L Q,N M O Q,N G I K,P D E G,P G I L,P A B F,N B D L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k E S B,k B S J,k J Q K,k A A Q,k G S G,k E Q J,k B Q R,k D O T,k E E M,k B A S,k E B J,k E Q I,k A I G,k G S K,k J S E,k A I F,k D F T,k B G D,k A F Q,k I O S,k B G B,k D J Q,k G D L,k E S K,k E R K,k I F L,k G E J,k D I M,k I F D,k A F G]),
  ([N M O Q,N E G J,P G I L,N F G J,P A B D,P F L Q,P I K M],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k B L G,k A R R,k B A F,k D F K,k B S B,k B S J,k B E B,k J Q K,k A A Q,k D F Q,k B M M,k B S D,k E M G,k B E D,k B Q R,k D O T,k G B T,k F Q B,k B M R,k B M K,k E Q I,k K Q J,k D F F,k K Q K,k A R F,k K Q M,k G O R,k D B L,k K Q O,k D G L,k D G R,k G O F,k F R K,k F S F,k J S S,k D T O,k E R K,k J S E,k F T E]), ([N B D F,P G K M,P A B D,P L M Q,P G I L,N E G J,P F L Q,P D E F,P J K M,P M O Q,P L M O,N F G J],[k A A A,k A A D,k A A E,k A A M,k A A O,k A A R,k K Q F,k D G L,k B A F,k J O R,k B E B,k J Q K,k A A Q,k D G R,k B E D,k B Q R,k E E M,k F M D,k F R G,k G S L,k E Q I,k D E A,k E K A,k F S S,k F S G,k I M S,k F F S,k J S E,k B I O,k D T O,k B I L,k G J T,k D T B,k F E S,k I A S]),
  ([N M O R,P F L Q,P G I L,P A B D,N F G J,P I K M],[k A A A,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k K Q F,k K Q I,k B L G,k B M E,k E Q R,k B S I,k J Q K,k A A Q,k A R R,k D F K,k K Q Q,k B Q R,k D S J,k E E M,k B A S,k D F Q,k B S M,k J Q M,k J Q O,k K Q G,k E Q I,k G E E,k B R I,k E L S,k E O T,k D F F,k E Q O,k G T Q,k K Q R,k E S B,k G S G,k G S J,k G T M,k I M T,k E E D,k E E E,k F G L,k G D F,k G D J,k G D A,k B M R,k G K D,k B Q B,k E B J,k D I M,k E B Q,k J S I,k I F L,k J J F,k E S K]), ([P G I O,N B D L,P F G L,P D E I,P M O R,P L Q S,P I O Q,P E J O,P B D F,P A B D,N D F Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k I F G,k I F L,k B G R,k A A J,k J Q K,k A A Q,k D I M,k D O T,k E Q E,k G D L,k G D O,k J E R,k A F F,k A F G,k A I G,k B Q A,k D L E,k A M M,k A I F,k D R O,k A F Q,k D J Q,k I F D,k G E I,k G E J,k E E F,k E Q Q,k K E G,k I A F,k G D G,k J Q D,k I R Q,k G E F,k G Q S]),
  ([P B D G,P I O R,P I K O,P D E I,N E G I,P A B D,P B D F,P E J O,P M O R,P G I L,N B D L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k E S O,k A F F,k A F G,k A A J,k J Q K,k A A Q,k J S G,k D O T,k E Q E,k B A S,k A I G,k J T J,k A I F,k A F Q,k D J Q,k I F A,k I F D,k I F E,k G D Q,k G E I,k G E J,k J J E,k J K O,k A F O,k E E F,k J R J,k K A A,k K E G,k E S G,k E S M,k D J J,k I A F,k I L B,k I L F,k I L E,k J Q E,k D L F,k E Q Q,k G E F,k I R Q,k G Q S]), ([P G I Q,P I Q S,N D F Q,P D G I,N E F L,N E G I,P I K O,P M O R,P G I L,P F L T,P B D F,P A B D,P I O R],[k A A A,k A A M,k A A O,k A A R,k F T K,k I L D,k A B B,k E S E,k J Q K,k A A Q,k E O K,k E S M,k I E M,k E Q E,k J J D,k B G F,k J K M,k F B K,k K E G,k E S G,k K E D,k K A K,k I A I,k D M L,k E B L,k J Q E,k F T J,k J K R,k J T Q]),
  ([N Q S T,P D K O,P B D F,P A B D,P F I Q,N E G I,P E J O,N D F Q,P D G I,N E F L,P I K O,P M O R,P G I L,P F L T,P I O R],[k A A A,k A A M,k A A O,k A A R,k B S I,k J Q K,k A T M,k E Q E,k K A A,k K R B,k E B R,k I R K,k I R L,k E Q G,k E Q Q,k J K Q,k I L F,k E S M]), ([N B D L,N E G I,P M O R,P G I L,P A B D,P B D F,P F L Q,P D E I],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k A E R,k B L F,k A A J,k B S I,k B E B,k J Q K,k A A Q,k B L E,k B Q R,k D O T,k E E M,k E Q E,k B A S,k G S J,k B Q Q,k E Q I,k A I G,k G O E,k G O Q,k E E D,k E E E,k A I F,k A I S,k D L G,k G D A,k B M R,k A F Q,k E B J,k D J Q,k J S E,k B G D,k B G B,k E S K,k K Q T,k E B Q,k J T J,k K R A,k B G E,k D I M,k K R D,k B T J,k J K G,k F T I,k E S I,k J S T,k I A I,k E B L,k J Q E,k G T L,k I F K,k G F B,k J S J]),
  ([P D G I,P I O R,N E G I,P I K O,P M O R,P G I L,P A B D,P B D F,P F L Q,N D G K],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k A J G,k B M T,k A M T,k E S O,k E S B,k D Q D,k A A J,k B E B,k J Q K,k K R E,k A F E,k A J O,k J S G,k B Q R,k E E M,k E Q E,k D J Q,k A I S,k E T S,k B Q Q,k E Q I,k G M I,k J T J,k A M G,k D L G,k B G E,k K R D,k B T J,k J K G,k F T I,k E S I,k J S T,k I A I,k E B L,k J Q E,k G T L,k I F K,k G F B,k J S J]), ([P Q S T,P B D G,P A B D,P F G L,P L Q S,P F L Q],[k A A A,k A A B,k A A M,k A A O,k A A R,k G E J,k F G Q,k J Q K,k G K D,k D S J,k I F D,k A O L,k D J Q,k A O K,k G K F]),
  ([P F L M,N G L M,P B D G,P A B D,P L M Q,P M Q S,P M O R],[k A A K,k F G M,k A A J,k G K D,k G F A,k D R T]), ([N F L M,N Q S T,N E G I,P M O R,P G I L,N D F L,P D E I],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k D R I,k G T K,k B L F,k B S F,k J Q K,k A A Q,k B L E,k B S G,k D S J,k E E M,k E Q E,k G S J,k G T M,k G S K,k K E D,k K E G,k E E A,k E E D,k D G A,k G D E,k J S R,k J S S,k E Q A,k E Q Q,k J T A,k I R Q])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P L M Q,P B D G,P A B D,P F L M,P M Q S,P M O R,P F G L],[k K R I,k G E F]), ([P B D G,P B D F,P A B D,P D E I,P G I L,P G K O,P M O R,N E G I,P F L Q],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k K Q F,k E S O,k E S B,k B L F,k J Q K,k A A Q,k B L E,k B Q R,k D S J,k E E M,k E Q E,k B A S,k G S J,k B Q Q,k E Q I,k E T I,k G S K,k E E D,k D J O,k D G A,k G D A,k D R L,k J S E,k K R G,k K E G,k K R J,k K R K,k J L L,k J Q E,k E S R,k G D B,k K B I,k E Q Q,k I F B,k I R M,k J J E,k I A F,k E S G]),
  ([P B D F,P M O R,P G I L,P A B D,P F L Q,N F G J],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k E S B,k B L F,k B A F,k B G K,k A D M,k A D O,k B S I,k J Q K,k A A Q,k B L E,k B J O,k K L E,k B Q R,k A Q G,k E Q I,k A Q F,k A Q S,k D F K,k D F Q,k G S G,k G S I,k G S J,k K R E,k E D L,k E E D,k E E E,k K R L,k G D A,k B M R,k D I M,k E B J,k J S E,k E T S,k I I M,k I I Q,k E B Q,k K R F]), ([P L Q S,P F L Q,N F G J,P I K M,P G I L,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k K Q S,k B A F,k B M E,k B E B,k J Q K,k A A Q,k K R M,k D O T,k E Q E,k B A S,k B B A,k D G L,k D G R,k G O F,k A L E,k F R G,k F R J,k F R K,k F S B,k A K M,k F T D,k F T E,k A M I,k E K A,k E S O,k J M I,k K E G,k E T S,k J Q E,k D J B,k J S R,k G O R,k B F O,k F T A,k A L D,k D B L,k F T F,k F B K,k E Q A,k G Q R]),
  ([N B D L,P B E L,P L M Q,N L M O,N F G J,N G O R,P E F I,P G I L],[k A A R,k B O I,k A A Q,k E G Q,k G O R,k G O J,k D B L,k D L R,k D K A,k A B K,k I Q G,k F A R]), ([N E I K,N I K R,P G I L,N B D G,N G O R,N L M O,P D F G,P O S T,P A B D,P D L Q,N F G J,P E F I,P B I L],[k A A A,k A A E,k A A K,k A A M,k A A O,k A A R,k K Q F,k D L B,k E Q R,k E Q T,k E E D,k J Q K,k A A Q,k A G J,k I T J,k B T S,k B Q R,k F R J,k D G G,k B Q Q,k J Q E,k E F T,k K R Q,k E T L,k E T T,k A K G,k I A R,k I B S,k I D E,k J T G,k I Q J,k D T G,k D I R,k D F K,k F M D,k J M K,k I B O,k D F F,k E I R,k I T B]),
  ([P F L Q,P G I L,N F G J,P A B D,P I K M],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k K Q F,k K Q S,k K R O,k B A F,k B M E,k A A J,k B E B,k J Q K,k A A Q,k K R M,k D O R,k J S G,k K D Q,k B Q R,k D O T,k B B A,k D G L,k D G R,k E Q I,k G O E,k A L E,k F R G,k F R J,k A K M,k J S E,k A M I,k E K A,k E S O,k B I O,k F S G,k J Q E,k J S D,k B J J,k D M B,k D T O,k E Q F,k K R R,k F Q D,k I Q L,k G L Q,k F D M,k D B L,k G G Q]), ([P E I K,P B F I,N F G J,P L M Q,P I K O,N L M O],[k A A K,k A A M,k A A R,k K I E,k I Q L,k F Q D,k A A Q,k E I B,k G L Q,k G M T,k D B L,k F D M,k G G Q]),
  ([N L Q S,P M O R,N B D G,P L M Q,P A B D,N F G J,P G I L,P I K M],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k K R S,k B T G,k A A J,k B O O,k D O R,k E I A,k J Q K,k A A Q,k B F Q,k J R E,k J S G,k K D Q,k B O M,k D O T,k J G F,k J A R,k B Q Q,k E Q I,k G O E,k B J J,k E K A,k E F T,k J S E,k J B M,k J S D,k D M B,k D Q Q,k D T O,k E Q F,k K R T,k E R Q,k D G L,k K R R,k A O Q,k I G L,k I G O,k I B S,k I D E,k I Q J,k D T G,k D I R,k D F K,k F M D,k J M Q,k I B O,k D F F,k E I R,k I T B]), ([N I K R,N E L M,P I K M,N L M O,P M O R,N E I K,P G I L,N D L Q,N D L M,N F G J,N B D G,P A B D,N G I K],[k A A A,k A A K,k A A M,k A A O,k A A R,k K Q F,k D J R,k K R S,k B I O,k D I O,k E B J,k E F G,k B O A,k B S I,k B S J,k E E D,k J Q K,k A F I,k B I L,k I B B,k B J J,k E E E,k I D I,k J E J,k B Q R,k E Q E,k A M S,k D J A,k E G Q,k D J I,k D Q Q,k B Q Q,k I D F,k E T B,k E T D,k E R Q,k E F T,k E G D,k D G L,k I D E,k I Q J,k I A S,k I B S,k I G Q,k D I R,k D F K,k D T G,k F D J,k I B O,k F M D,k D D B,k I Q I,k I T B,k E I Q,k E I R,k J L K,k J M T,k J S R,k K A I,k K E G]),
  ([P D F G,N G O R,P M O R,P I K M,N D L Q,P A B D,P G J O,N B D G,N D I K,N L M O,N E L M,P I K Q,P G I L,N D L M],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k I Q J,k I B S,k I D E,k B S J,k J Q K,k A A Q,k D F K,k B B O,k D L R,k D T G,k E G I,k D I R,k E I K,k F R K,k F R L,k I A R,k I G O,k I B O,k B B M,k F A S,k F M D,k D B Q,k D F F,k I O G,k I Q I,k I T B,k A I B,k E I Q,k E I R,k G M J,k G M O,k J L I,k J M Q,k I D F,k J T A,k E T G,k E D L,k E Q A,k I F Q,k J S R,k J M T,k K E G,k K A I]), ([N Q S T,N F L S,N G I O,N I Q R,N D L M,P D E G,P G J O,P F I M,N O Q S,P M O R],[k A A A,k A A M,k A A O,k A A R,k E Q Q,k J Q K,k A A Q,k E Q E,k K E G,k J I M,k J L I,k I A L,k E B Q,k E B R,k K A A,k J I I]),
  ([N G O R,N D L Q,P L M Q,P A B D,P M O R,N F G J,P I K M,N B D G,N L M O,P G I L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k A O Q,k D J D,k K R S,k K S A,k D I M,k B O E,k B S I,k B S J,k B O I,k J Q K,k D D T,k D J R,k B F Q,k I B A,k I D D,k E G Q,k B Q R,k A B E,k A E A,k D R I,k E K A,k E K B,k B Q Q,k E Q I,k I G L,k I D I,k J B M,k E F T,k I Q L,k I Q J,k K S D,k K S B,k D F K,k D G L,k D Q I,k I B O,k E R Q,k E S D,k E S E,k D K S,k E D S,k D Q S,k G R S,k I E K,k J I K,k E D L,k J I Q,k I D F,k K S E,k D J A,k F D B,k J J S,k J M R,k G R L,k E B L,k I I L,k J S J,k F I G,k J K D,k G K Q,k I E Q]), ([P G I M,P Q S T,P D K O,P A B D,P L M Q,P D F L,P I O R,N F G J,N D L Q,P D G I],[k A A K,k A A M,k A A R,k A O Q,k I I L,k A A J,k A A Q,k J S K,k I A R,k F I G,k D G L,k E S E,k G K Q,k J K D,k I E S]),
  ([P Q S T,P D K O,P D F L,P A B D,N F G J,P F G M,N D L Q,P G O R,P G I L,P D E G,N I M O,P L M Q,P D G I,P I R S,P E F L,P A E F,P L Q T],[k A A A,k A A M,k A A O,k A A R,k K Q F,k K E K,k I I G,k E S O,k B T J,k F F T,k B K M,k J Q K,k A A Q,k E O O,k B B J,k F G A,k B K O,k B Q R,k J E G,k B A Q,k J I J,k E Q I,k D J B,k B J J,k K S G,k E B L,k J L J,k F O L,k I G B,k K A L,k J M R,k J O E,k I G S,k D G L,k E R Q,k E S E,k I E J,k J J S]), ([N G I M,P I O R,N F G J,P G Q S,P M Q S,N E F G,P E J O,P B D L,P E F L,N Q S T,P A B D,P I K M,P I K O,P G I L,P D E G,P G K O,N I M O],[k A A A,k A A M,k A A O,k A A R,k D E A,k A Q M,k E B L,k J L J,k J Q K,k B A Q,k F O K,k E Q E,k J S S,k J T M,k E Q Q,k F A B,k F G A,k I R F,k J I M,k I L G,k D Q S,k D G L,k E R Q])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P G I M,N Q S T,N G I O,N D L M,P D E G,P M O R,P F K O,P D K O,P D F L,P A B D,P F I L,N F G J,P F G M],[k A A A,k A A G,k A A M,k A A O,k A A R,k I A L,k J Q K,k A A Q,k E B Q,k E Q E,k I A R,k K A A,k D G L,k E R Q,k E S D,k I E L,k J I I,k J I Q,k E B R]), ([N D L Q,N L M O,P A B D,P I K M,P G I L,P M O R,P L M Q,N F G J,N B D G,N E I K],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k A O Q,k K R S,k K S F,k D I M,k B O E,k A A J,k E E D,k B O I,k J Q K,k A A Q,k D J R,k B F Q,k B K M,k I D D,k E G Q,k B Q R,k E E M,k E I K,k E Q E,k B A S,k A E A,k D R I,k E A Q,k B K O,k B J E,k J M O,k B Q Q,k K K M,k I G L,k I D F,k B Q G,k J O K,k I Q K,k A F E,k G M I,k G M J,k D F L,k D J Q,k D L G,k D M G,k I Q I,k D F F,k F M D,k A Q J,k D E A,k D T E,k E A M,k K S I,k J O M,k K E G,k K S K,k E B L,k K S J,k F O O,k B J J]),
  ([N Q S T,P D F G,N G I O,P G I L,N B D L,P E F L,N F G J,N L M O,P L M Q,N O Q S,P M O R],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k D J R,k E Q S,k B O E,k A A J,k B O I,k J Q K,k A A Q,k F T Q,k B T Q,k E G Q,k B Q R,k E I K,k E Q E,k A K O,k G O R,k G S F,k B Q Q,k G O T,k K E G,k D B L,k D L K,k D M G,k F E T,k F Q S,k A B T,k G J Q,k I Q I,k I Q J,k D M E,k D D B,k F S M,k F M D,k B Q E,k D K A,k G J L,k D B G,k G O L,k E B Q,k E B R,k K A A,k F R R]), ([N L M O,N E I K,N F G J,P L M Q,P M O R,P A B D,P I K M,N B D G,P G I L],[k A A A,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k K R S,k K S A,k K S L,k B A F,k B O E,k D F R,k E E D,k B O I,k J Q K,k A A Q,k B F Q,k E T S,k J E J,k D S F,k E G Q,k B Q R,k D M L,k E A Q,k J B J,k D J R,k G O R,k A J T,k E Q I,k A E M,k D B L,k D L K,k D G L,k F R K,k J S S,k K S M,k F F D,k F R E,k F T R,k G J Q,k B A B,k D M B,k D M E,k I Q J,k J S J,k F R M,k I R T,k E B L,k D K B,k G O L,k G J L,k D B G]),
  ([P D L Q,N E G J,P B E F,P E F L,P G I L,P E G I,P L Q S,P Q S T,P A B D],[k F F D,k F K R,k G J L,k G O L,k D B G]), ([N E F G,P E F L,P A B D,P D F G,N I M O,N B D G,N M Q S,P I K O,P I M Q,P G I L,P E G I,P L Q S,P Q S T,N F G J,N G M O],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k A Q M,k A E E,k A Q G,k D K A,k D T E,k B A F,k A A J,k J Q K,k B A Q,k A Q F,k D G R,k B Q R,k K S Q,k E Q I,k I G S,k I I A,k I I T,k J O E,k J O F,k D T R,k D J A,k D T G,k F A G,k I I Q,k I B K,k D B G,k E D L,k E T E,k G M L]),
  ([N D L Q,N F O R,N B D G,P G J O,N K Q S,N I M O,P E F J,P I M Q,P D E I],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k I G G,k K B R,k J Q K,k I Q B,k I Q D,k B Q R,k E I K,k B E S,k E I Q,k D F K,k B Q Q,k E I R,k I I O,k D M G,k D I R,k G M J,k J M T,k I I Q,k I G D,k E D L]), ([P E F G,N K Q S,P G I L,P L Q S,P Q S T,P A B D,N B D G,N F G J,N I M O,P I M Q,P D E I],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k J Q K,k A A Q,k B Q R,k D O T,k A Q B,k B A S,k F M D,k B Q Q,k G O E,k B A Q,k D F F,k D F G,k E F T,k F R E,k I R T,k I S A,k D M E,k B F G,k B F F,k K S S,k E T S,k F F D,k G O R,k G J Q,k D B L]),
  ([P D F G,P I M Q,P E G I,P L Q S,P Q S T,P A B D,P G I L,N I M O,N F L Q,N F G J,N B D G,N M Q S,P I K O,P D E I,P I K Q],[k A A A,k A A B,k A A G,k A A M,k A A R,k A S F,k B O R,k A J F,k J Q K,k A A Q,k A S E,k A K L,k E F O,k F R L,k F R Q,k K A I,k B J E,k K S T,k A I K,k K S R,k F O Q,k A R D,k E A T,k I R G,k D T R,k D L D,k I I A,k E T R,k F F B,k G O L,k G J M,k D B G]), ([N M Q S,N G I M,P Q S T,N F L Q,P A B D,P G I L,N I M O,N F G J,N B D G,P I K O,P D E I,P I K Q,P L Q S],[k A A A,k A A M,k A A O,k A A R,k K Q F,k E K O,k E B L,k E F J,k J E J,k J Q K,k K T A,k B A S,k B Q R,k A E D,k D D K,k D G L,k B A Q,k E Q I,k E R Q,k K M E,k D Q S,k G R S,k G S G,k B E G,k E D L,k A D E,k E S E,k J E F,k F F D,k J J S,k D L Q,k I G B,k J M R]),
  ([P I M Q,P M Q S,P A B D,P D I L,P Q S T,N I M O],[k F T M,k K A L,k D J J,k E T D]), ([N E F G,N D I K,P A B D,N A L M,N D L Q,N I M O,P D G K,N F G J,P F I L,P E G K,N F I K,N G O R],[k A A K,k A A M,k A A O,k A Q G,k D K A,k D T G,k A Q F,k D F K,k G R S,k E R Q,k D G L,k A K T,k I B K,k I I F,k G K R,k E A M,k G M K]),
  ([N D L Q,P F G K,N F G J,N A L M,P A B D,P D E I,N I M O,P F J O,N K M O,N E L Q,P E G K,P G I L,P D G K,N F I K,N G O R,P I O Q,P I K O],[k A A K,k A A M,k A A O,k B A J,k I G I,k I I T,k B A S,k A T I,k B A Q,k D G G,k K T E,k A Q I,k F F F,k F M D,k I S A,k D F F,k D M K,k I Q B,k I Q E,k A K D,k G L E,k G K R,k G M M,k D B L,k A B I,k G I D,k G L A,k I G K,k D L I]), ([N G I M,P Q S T,N F G J,N D L M,N I M O,P D E I,P G I L,N F L Q,P L Q S,P A B D,N A L M,N K M O,P I K O,N B D G,P I K Q],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A R,k B J G,k D M S,k E B L,k E F J,k E K L,k B I Q,k B M G,k J L D,k K T B,k B M R,k F Q D,k G G A,k J E J,k J Q K,k B J E,k G O A,k G O G,k B A S,k J Q E,k B I B,k B Q R,k E E M,k D J B,k F R E,k A M S,k B A Q,k K S O,k B B I,k B Q Q,k K T D,k B S O,k E F T,k E K M,k J L J,k J L I,k B S Q,k B K O,k D I T,k E D L,k E G D,k E I Q,k B K M,k K T F,k A M J,k E T R,k F F B,k A M L,k G O L,k G O R,k A D E,k D B L,k D D K,k G J Q,k G J R,k A L D,k D M E,k D M K,k F T F,k G K L,k I S A,k A Q I,k A R I,k D E A,k A Q F,k G K K,k D B G,k I R J,k G I Q,k D L I]),
  ([P D K O,N I M R,N G I O,P D E G,N Q S T,P G I M,P A B D,P F I L,N F G J,P F G M,P M Q S,P B D F,N F L Q],[k A A G,k A A M,k A A O,k B A T,k E R M,k E R Q,k E J I,k E T J,k I E O,k D Q F,k I E L,k A E J,k A E R,k E S A,k E S D,k D M K,k E T S,k J I Q,k J D M,k J I T,k A O Q,k I A L,k K S E,k E B Q,k B Q B]), ([N I M Q,P B D F,P I K O,N G I O,P A B D,P G I L,P D E G,P F I L,N F G J,P F G M,N Q S T,N F L Q,P M R S,P G K O],[k A A A,k A A K,k A A M,k A A O,k A A R,k A B B,k E O Q,k J E F,k J L J,k J Q Q,k A A Q,k E Q E,k F A S,k G D J,k A G Q,k K T I,k A G O,k D J Q,k A D T,k A F A,k G I O,k I K B,k E S O,k F G G,k A T Q,k D R Q,k J S S,k D G I,k K A A,k E F E,k F G J,k I E T])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P B D F,P F G M,P D E G,P G I L,N Q S T,N I M O,P F I L,N F G J,P A B D,N F I K],[k A A A,k A A M,k A A O,k A A R,k K Q F,k E R Q,k E G L,k E O K,k J Q K,k A A Q,k D Q L,k D Q O,k D Q S,k G R S,k B M I,k E Q E,k K R O,k B M R,k E D L,k B S E,k J E A,k E R J,k K T J,k J D T,k E B L,k E K L,k G S G,k K E G,k E S D,k J I M]), ([N F I K,N E F G,N F G J,N Q S T,P A B D,P G I L,N I M O,N D L Q,P F I L],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k A Q G,k D K A,k D S R,k D S L,k B B S,k D S M,k B S I,k E G L,k J Q K,k A Q F,k A Q S,k E G M,k B M G,k B M I,k E Q E,k D F K,k D F Q,k B M R,k K R O,k B S E,k F Q D,k J E A,k E R J,k B J E,k D T E,k K T K,k D G L,k D G R,k F R J,k F R K,k F S D,k I G S,k A K M,k J Q E,k J S S,k E M J,k E S O,k A O Q,k E M L,k E Q Q,k I A R,k I G T,k E K L,k J L I,k D T G,k K S L,k F S L,k J T A,k J O M,k K E D,k D T R,k B L D,k G O J,k D T I,k F A B,k I L G]),
  ([N F L Q,P D E G,P A B D,N F G J,N Q S T,P D E I,P F I K],[k A A A,k A A B,k A A M,k A A O,k A A R,k B B R,k B L F,k J E J,k A A Q,k B E M,k B L E,k B O B,k E E D,k E K A,k B E L,k B O A,k G S J,k F O I,k F R G,k E B Q,k D G L,k J E A,k E R S,k E S D,k E O S,k D R F,k J I T]), ([N E F G,P G I L,N D L Q,N F G J,N I M O,P A B D,N Q S T,P F I L],[k A A A,k A A B,k A A D,k A A K,k A A O,k A Q G,k D S L,k K T L,k B L F,k B A F,k A Q F,k B L E,k A Q S,k D F K,k D F Q,k K T M,k A M I,k K R O,k A M K,k B M G,k G S J,k E E D]),
  ([P G I L,N Q S T,N D L Q,N F G J,N I M O,P A B D,P F I L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K T O,k B L F,k B S J,k J Q K,k A A Q,k B L E,k E O M,k B Q R,k D O T,k E I K,k E Q E,k F K S,k F M D,k G A E,k G A F,k G A D,k B Q Q,k G O E,k A D M,k D F F,k E K A,k E F T,k D G L,k B M G,k J Q E,k J S S,k K Q G,k A O Q,k I G L,k E Q Q,k K E G,k I A R,k I O G,k J S R,k J L I,k E Q A,k J T A]), ([N B D F,N G I L,N I M O,P L M S,P F I L,P I L S,P I M S,N F G J],[k A A D,k A A I,k A A M,k A A O,k A A R,k D G L,k B A F,k E F I,k J L F,k D G R,k F R O,k E L T,k F S I,k F S K,k E K L,k E K F,k K E D]),
  ([N Q S T,P F I L,P A B D,N I M O,N F G J,N D L Q],[k A A A,k A A B,k A A E,k A A M,k A A O,k A A R,k K T Q,k B L F,k J Q K,k J L F,k B L E,k B Q R,k E D L,k B I E,k B Q Q,k E K A,k E F T,k J L E,k E Q Q,k G E Q,k J S S,k J T B,k K B I,k K T R,k E R Q,k K M E,k G R S]), ([N G I L,P B D F,P A B D,N D F I,P D E G],[k A A A,k A A B,k A A M,k A A O,k A A R,k B L F,k J L F,k J Q K,k B L E,k E D L,k E L D,k B I E,k G R S,k B J Q,k E K A,k B J O,k J E J,k G S I,k E S B]),
  ([N G I M,P I K O,P A B D,P G I L,N I M O,N F G J,P Q S T,P D E I,P L Q S,N I L T,P G K O],[k A A M,k B M G,k D R M,k B M S,k J L J,k K R O,k E S O,k K A L,k K T B]), ([P D F L,N F G K,P A B D,P G I M,P B D F,P Q S T,P M Q S],[k A A M,k A A O,k A A R,k E S A,k E S E,k E G D,k A A Q,k J K D,k J L F,k B A I,k J A S,k E G L,k J Q E,k F I G,k G K Q,k G L G,k I E S,k G I O,k D J Q]),
  ([P I K O,P B D F,P A B D,P Q S T,N I M O,N F G J,N D F I],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k B M G,k B A F,k A D O,k J Q K,k A A Q,k G R Q,k B Q R,k A Q F,k A Q S,k E Q I,k D F K,k D F Q,k K T T,k K R S,k J E J,k D Q Q,k G R S,k J S E,k E D L,k J E F,k K L R,k L A A,k J D T,k J S J,k L A B,k I E O,k D J Q,k G I O,k F G F,k G L G,k J Q E,k F I G]), ([P B D F,P Q S T,N I M O,P A B D,N F G J,P F I L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K E K,k E R Q,k B L F,k B A F,k A D O,k A A J,k B S J,k A A Q,k E O O,k L A D,k B D A,k B L E,k G R Q,k B O B,k D Q M,k E E D,k E K A,k B E L,k A Q F,k A Q S,k B O A,k B A I,k E R S,k D F K,k D F Q,k F O I,k G S J,k D K I,k E B Q,k E S A,k E S B,k E S D,k G J E,k J B J,k J E A,k J E F,k F B S,k E E L,k E D L,k A T J,k G R D,k G T F,k J E M,k E L S,k F I E,k J J A,k G K Q,k I B E]),
  ([P I L M,N F I K,P F I L,N F G J,N D L Q,P D F G,P A B D,P D I L],[k A A M,k A A O,k A A R,k E T A,k E G L,k A A Q,k I I T,k F R J,k A F L,k J L F,k A F K,k D R S,k E G D,k A K T,k G M M,k I I F,k D B L,k D M K,k F B B,k A G R]), ([N G I L,P F G K,N F G J,N D L Q,P A B D,N I M O,P D G K,P F I L,P E G K,N G O R],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k B B D,k B B F,k K T S,k B L F,k B A F,k B J A,k A A J,k I I Q,k B S J,k E K I,k J Q K,k J A I,k L A E,k B L E,k J M E,k E K S,k D O T,k B J O,k D G L,k D G R,k B I E,k B Q Q,k G O E,k A K T,k G S T,k I I B,k E K A,k E F T,k F R D,k I I F,k B D M,k B M I,k I I T,k J L E,k I S F,k D M K,k L A F,k E I Q,k D F R,k B I R,k E K F,k I G I,k E K L,k A T I,k F I E,k D G G,k K T E,k F F G,k F M E,k D F F,k I Q B,k I Q E,k A K D,k G L E,k G K R,k G M M,k D B L,k A B I,k G I D,k G L A,k I G K,k D L I]),
  ([N G K O,P F I L,N I M O,P A B D,N D L Q,N F G J],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K T S,k B L F,k B A F,k A A J,k B K O,k B S I,k D R S,k E D L,k E G D,k J Q K,k A A Q,k L A E,k B L E,k B K M,k B Q R,k D O T,k D G L,k D G R,k L A G,k B Q Q,k G O E,k A K T,k F R G,k A K M,k F R J,k E F T,k I I F,k E K A,k E K B,k E S O,k D M K,k B M G,k B M I,k F S G,k I I T,k J Q E,k K R S,k A G S,k A O Q,k I G L,k I A R,k E K L,k K S A,k K S D,k B T K,k F I E,k K I E,k K T G,k D F R]), ([P F I L,N F G J,N I M O,P A B D,N D L Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k K T S,k L A I,k B L F,k B A F,k J Q K,k A A Q,k L A E,k I I Q,k J L F,k B L E,k B Q R,k D O T,k B A O,k D G L,k D G R,k E Q I,k G O E,k F R G,k F R J,k F R L,k I G R,k A K M,k E K A,k E S O,k J Q E,k D J A,k A O Q,k J O D,k I A R,k F R E,k L A A,k I S F,k D F R])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P G I L,N F I L],[k A A R,k B A Q,k A A Q,k B A S]), ([P E G J,N A L M,N F G J,P A B D,N D L Q,N I M O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k L A J,k B L F,k J Q K,k D M D,k E I B,k J D G,k L A K,k B L E,k B Q R,k D M K,k J L F,k B D I,k B Q Q,k E G D,k E G L,k E F T,k I I T,k K I E,k I Q D,k D F R,k A K E,k G L E,k A K D,k G K R,k G M M,k D B L,k D L L,k G I D,k I T S,k I G K]),
  ([N D I M,P F G K,N G O R,N I M O,P F J O,P D F G,P D E M],[k A A B,k A A K,k I B L,k I B K,k A K D,k A K R,k G S A,k D T G,k I Q B,k J A I,k D F F,k B J O,k F M E]), ([N A L M,N F G J,N D L Q,P A B D,N I M O],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k L A J,k L A L,k B L F,k B S J,k J Q K,k B E A,k J D G,k L A K,k A R R,k D F K,k B L E,k B Q R,k E I K,k E I F,k D R F,k E A M,k J L F,k D F Q,k B D I,k B Q Q,k B E M,k B K O,k D R S,k E D L,k E G D,k I G I,k E G L,k E D E,k B E L,k B K M,k A J L,k A T I,k A T D,k I I T,k J L E,k E R S,k I G K,k D G G,k E I Q,k D G L,k D L I,k L A M,k A G I,k G K R,k G M K,k G M L,k G M M,k D K A,k D B G,k D L R,k G K T,k I Q A]),
  ([P E F G,N F G J,N D L Q,P A B D,N F I L,P A L M,P M O Q,P I K M],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k L A K,k B L F,k B M E,k D M D,k E G R,k A A J,k E I B,k J D G,k J Q K,k J L F,k B D I,k J Q L,k D M K,k D O T,k E G D,k E G L,k E F Q,k G O E,k I I T,k K I E,k B J O,k G S E,k D F R,k F F G,k I M G,k D F F,k A K A,k K Q G,k F I E,k E G Q,k E T A,k F D L,k A F L,k G M M,k A F K,k D B L,k A B I,k G I D,k F A L,k I G K,k A G G,k D L I]), ([N F G J,N I M O,P A B D,N D L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L A J,k L A O,k B L F,k A A J,k B S J,k J Q K,k J D G,k L A K,k B L E,k E O M,k B Q I,k E I K,k D R F,k E A M,k J L F,k B D I,k E F Q,k B E M,k E G D,k E G L,k B J O,k B E L,k B M G,k I I T,k E R S,k L A Q,k D G L,k D K A,k G S T,k G M K,k E T A,k B D T,k E G Q,k E I D,k F I E]),
  ([N M O R,N G I L,N K M O],[k A A A,k A A E,k A A I,k A A M,k A A O,k A A R,k E O T,k E Q R,k J Q K,k B O F,k E L D,k J K S]), ([N D I L,P E G K],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k J Q K,k D O T,k E L D,k G O E,k B J Q,k A K A,k B J O,k I M J,k G S R,k D F K]),
  ([N E G J,P I L M,P F I L,N D F K,P I K O,P A B D,P L Q R,N D L Q,P E G K,P D G K],[k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k B D S,k L A T,k B O F,k D F K,k I I T,k B D R,k E T A,k E L K,k A J L,k G M L,k G S I,k I G K,k D B G,k E S A,k F T D,k D L I,k J E J,k G I F,k D G S,k F E A]), ([N G I L,P A L M,N D L Q,P A B D,N I M O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L A R,k B L F,k A A J,k E K I,k J L F,k J Q K,k B L E,k D R S,k E D L,k D O T,k E L D,k B I E,k G O E,k G A J,k J A J,k E K A,k F R D,k D F D,k B M I,k I S F,k L A S,k F I E,k E K F,k F M G,k A R A,k E A M,k I I F,k L B A,k I L S,k I M E,k J E J,k F O A]),
  ([N D F K,P E F L,P F L M,N D L Q,P B G K,N A E G,P D E F,N B D F,P G I K],[k A A D,k A A M,k A A O,k F D F,k A E L,k G M F,k A E K,k D B R,k A B L,k G I E,k F A I,k I G K,k A G F,k D L I]), ([N B E F,P I R S,P D E F,N D L Q,N O Q S,N F O R,N E F I],[k D K G,k D K D,k I G A,k J I G]),
  ([P F I R,N F K Q,N O Q S,N B D F,N L M T,N D M S,P I R S],[k A A A,k A A D,k A A E,k A A M,k A A O,k A A R,k I L L,k J G R,k J Q K,k D G R,k K D A,k B Q R,k E Q Q,k B Q Q,k J D Q,k E J M]), ([P E G J,P B G K,N E F I,N D L Q,N L M T,P A B D,P M S T,P F L M,P F G J,N O Q S,N F M Q],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k K Q F,k B A G,k B E T,k E L O,k D F E,k J Q K,k G O B,k E L D,k F G B,k I L S,k I M E,k J F A,k A I S,k B O B,k E K A,k E S A,k B O A,k L B D,k D T T,k I I F,k B F G,k E A M,k J F L,k J F M,k B F F,k I F R,k E L A,k E L J,k L B E,k G Q T,k F A D,k L B F,k D I A,k F S E,k I I B,k D T L,k J S L]),
  ([P E G K,P I L M,N D L Q,P A B D,P G I L,P F G J,N E M Q],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k L A K,k B A G,k J K T,k I S J,k B O I,k J Q K,k G A E,k G D B,k G D D,k J A S,k D O J,k D R S,k E R A,k B Q R,k D F D,k E R E,k K B I,k E S Q,k B Q Q,k F M G,k D I M,k I A I,k F T F,k L B G,k A R R,k D F K,k E D E,k D F Q,k F O J,k G S I,k J E S,k A S A,k D K I,k E B E,k E S A,k E Q Q,k I G F,k G M D,k K D A,k I I F,k J R Q,k J F M,k E D G]), ([P I L M,P M O R,P A B D,P G I L,N D L Q,P F G J,P D E M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k B O I,k J Q K,k E R A,k D O T,k E E M,k E I K,k F R F,k B B B,k L B I,k A S G,k D F L,k E D L,k A R R,k F O J,k J E F,k J E T,k D F Q,k A M I,k F T F,k A M K,k I A I,k G O F,k D I M,k K R L])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N E G J,P B D F,P G I L,P A B D,P M O R,N L M O,N D L Q,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k A Q E,k A R R,k E L K,k E M M,k D F K,k B S J,k J Q K,k D F Q,k E O G,k B Q R,k D O T,k E A E,k B Q Q,k G O E,k B B B,k E D E,k I G M,k J B K,k A T T,k E S A,k D G G,k A M G,k G S G,k G S I,k G S J,k L B J,k E D L,k E E D,k I F M,k J E F,k J Q E,k K R L,k A O Q,k D I M,k I D D,k K R F,k E B Q]), ([P B D F,P M O R,N D L Q,P A L M,P F G J,P A B D,P G I L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k A B B,k L A K,k B L F,k A D L,k A D O,k A A J,k B S I,k J Q K,k B D A,k B L E,k F G T,k F I E,k B Q R,k D O T,k E L D,k E Q E,k B E L,k L B K,k B Q Q,k G O E,k E R S,k F L L,k F O Q,k I M E,k E J M,k D R D,k D R F,k D R G,k A D Q,k K M E,k A I S,k I F S,k D I M,k F B A,k E S A,k E S D,k E S E,k J E J,k J A T,k J B K,k J B L,k J D M,k E K A,k B K G,k D L T,k F I F,k I I K,k E L J,k E Q A,k J R Q,k J I S,k J K B,k K E G]),
  ([P F I K,N F I O,N F K M,N K M R,P B E F],[k A A A,k A A B,k A A O,k J F K,k B L F,k B O A,k B L E,k D T T,k F L A]), ([N F L M,P E G J,P M O R,N D L Q,N B D F,P A L M,N I L M,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k B A G,k A D L,k A A J,k B S F,k B S I,k B S J,k J Q K,k F G T,k F I E,k B Q R,k E I K,k E L D,k E Q E,k E G Q,k J B J,k J B K,k B Q Q,k G A J,k J A T,k E K S,k E L I,k B K G,k D O E,k E J M,k D F D,k E L J,k G M G,k J B L,k J Q D,k F M L,k I I F,k D G R,k A O Q,k F I F,k E A G,k B F G,k E A M,k I I B,k I B M,k E Q A,k I D A,k B F F,k I A K,k I F R,k D I D,k D E B,k D K G,k J G S,k L B M,k A R B,k E G J,k E G M,k F F I,k F F J,k J S R,k K A I,k K E G]),
  ([P E G J,N I L M,P A B D,P F G J,N D L Q,P M O R,N B D F,P A L M],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k L B O,k B L F,k J Q K,k B L E,k D O T,k E I K,k E L D,k G O F,k B B B,k G A J,k I M E,k I I G,k D F D,k A R K,k J Q E,k F M R,k F M S,k I F S,k I F T,k E G L,k E O F,k K B I,k J E F,k F M F,k D O J,k L B G]), ([P M O R,P A L M,N D L Q,P A B D,P F G J,P G I L],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k L B L,k B L F,k B G K,k A A J,k B S J,k J Q K,k B L E,k B J O,k F I E,k E O G,k B Q R,k D O T,k E I K,k B Q Q,k G O E,k G O F,k B B B,k I G M,k I I I,k A T T,k B F L,k D G G,k D I I,k L B J,k L B Q,k D F K,k E D E,k J B K,k A L T,k I I G,k E O E,k J Q E,k F T F,k E K A,k J E T,k F O I,k E D L,k D K I,k E B E,k G M D,k G O M,k I I F,k E T M,k J F M,k J R S,k E D G]),
  ([N E G J,N B D F,N O Q T,N D L Q,P F G J,P E G K,N I O R,P G I M,N D L M],[k A A B,k A A D,k A A K,k A A M,k A A O,k A S K,k D F K,k F L S,k I A L,k A E B,k D K I,k E B E,k E B Q,k D I M,k G M D,k I I M,k I I F,k J T R,k J F M,k E D I]), ([P I J R,N B D F,P F I O,N D L Q,N O Q S,P J R S,N F K O],[k A A O,k J S L,k J F Q,k I I B,k D G R]),
  ([N B D F,P A L M,N E F I,N D L Q,N M O R,P M O Q,P G I M,P F G J,P G J M,N I O R],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k K Q F,k B T L,k G D T,k D T T,k B L F,k B A G,k A D L,k E Q R,k D F E,k J Q K,k B R I,k B L E,k G D F,k F I B,k F I D,k I J D,k D O T,k E L D,k B R G,k D S G,k I A R,k G O F,k E J M,k A E F,k D A Q,k F S S,k D I M,k J A T,k A O A,k E O T,k E Q A,k I I R,k B M I,k B K I,k D S D,k E D L,k E S T,k L B S,k I M E,k I F S,k J E M,k D I E,k I I F,k J F L,k J F M,k E L A,k E L J,k L B T,k D J F,k D M O,k D T L,k I I S,k G Q G,k F S E,k E Q Q,k I I J,k D I A,k F I A,k E B B,k J I F,k I F T]), ([P E G J,N M O R,P M O Q,N D L Q,P D E F,N E F K,P G J M],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k I M O,k E Q R,k J Q K,k D O T,k E L D,k G O E,k I M E,k F Q R,k I F S,k I O I,k J E M,k E O T]),
  ([N F L Q,N M O R,P F G J,P F K M,P M O Q],[k A A A,k A A E,k A A M,k A A O,k A A R,k J E M,k E Q R,k J Q K,k E O T,k J E O,k E L D,k J A T]), ([P A L M,N I M O,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k L A R,k L B B,k B L F,k B S I,k B S J,k J Q K,k A A Q,k L A K,k L B R,k B L E,k E O M,k E L D,k B A S,k B Q D,k E E I,k E I D,k E K L,k E Q R,k B D G,k G A J,k B Q B,k B G L,k G E E,k I J D,k D F D,k I A J,k L D A,k A B B,k A D M,k E R S,k A B J,k D R F,k F F Q,k L D B,k A R R,k D F K,k D F Q,k I A L,k G T F,k G T O,k E B Q,k L D D,k A M I,k E S B,k G S J,k G T K,k E E E,k F G L,k B M R,k G K D,k I F L,k D I M]),
  ([N M O R,N D F Q,P A B D,N E G I,N D F L,P D E I,P F G L,N I M O],[k A A A,k A A B,k A A D,k A A E,k A A M,k A A O,k B Q D,k E E I,k B L F,k E Q R,k B S I,k B S J,k B Q B,k G T K,k B L E,k E O M,k E B Q,k G S J,k F G L,k G E E,k E E E,k G T O,k B M R,k G K D,k I F L,k D I M]), ([P F L Q,N I M O,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k A M I,k L A R,k A A J,k B E B,k J Q K,k A A Q,k A M K,k A L M,k B E D,k D O T,k E L D,k B A O,k G O E,k G O F,k B J Q,k A I S,k B J O,k I M E,k I M F,k D F K,k D F Q,k G S I,k K T T,k E D L,k G S G,k E B L,k L D F,k K R L,k L B K,k D I M,k G F A,k G T L]),
  ([P B D F,P D E G,P D G I,P F K O,N F L Q,P M O R,P E G K,P L S T,N A L M,P A B D,P F I L],[k A A A,k A A B,k A A K,k A A M,k A A O,k G K Q,k E R Q,k B L F,k A A J,k G R S,k K T T,k B L E,k J E J,k B I D,k B O B,k E K A,k G S I,k B O A,k F O I,k E S D,k E B Q,k J J A,k I B G]), ([N E G J,P L S T,P M O R,P A B D,N D L Q,N D L M,N I M O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k L A R,k L D E,k L D G,k B L F,k G F M,k D F K,k A A J,k J Q K,k A Q E,k B L E,k K B M,k B Q I,k B Q R,k E B T,k D F F,k E D B,k B Q Q,k B B E,k J A J,k B J O,k E D E,k J E F,k J B D,k J B G,k D R S,k E D L,k I A K,k A J L,k E S Q,k E A M,k I G K,k D I M,k I I F,k D L I,k L D I,k G M D,k D B G,k D K I,k G I F,k F O I,k G L F,k E K A,k D G S,k J E J])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N D F K,N B D F,N A L M,N D L Q,N F L Q,P E G J,N D L M,N K M O,N F M O,P F G J,N I M O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k J Q K,k B Q R,k E I K,k E L D,k B Q Q,k B B B,k F G B,k G A J,k G M G,k J E F,k D F D,k D O E,k D O J,k I O R,k I Q F,k J B D,k G L D,k I A J,k I L S,k J E J,k E K A,k G M F,k D B R,k A B L,k G I E,k G L A,k I G K,k D L I]), ([N B D F,P E G J,P M O R,N D L Q,P L S T,P F G J,N D L M,N A L M,N F L Q,N I M O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k G F M,k B A G,k A A J,k B S F,k B S I,k B S J,k J Q K,k K B M,k B Q R,k E I K,k E L D,k E Q E,k B Q Q,k B Q T,k G A J,k I M E,k J A J,k E J M,k D F D,k F M L,k F O F,k E A G,k E A I,k J J A,k L D K,k I I F,k B F G,k E A M,k J F M,k B F F,k I A K,k I F R,k E L J,k J B F,k J B G,k J B I,k E K S,k E L I,k D G R,k B E R,k I I D,k J D J,k F S K,k I I B,k I G A,k D I D,k D E B,k D K G,k J G S,k L B M,k A R B,k E G J,k E G M,k F F J,k J S R,k K A I,k K E G]),
  ([P L M O,N J K M,P M O R,N D L Q,P A B D,N I M O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L A R,k L D E,k L D G,k B L F,k A A J,k B S F,k B S I,k B S J,k J Q K,k B L E,k F T O,k G B K,k B Q O,k B S G,k E I J,k E L B,k E Q E,k D G E,k B Q Q,k E Q I,k B B B,k B J Q,k G A J,k J A J,k J A L,k K E D,k E J M,k J E F,k B J O,k D F D,k L D J,k D R S,k F O Q,k I M E,k L D L,k E S Q,k A I S,k F O F,k E R S,k G K Q,k K M E,k D I M,k E S E,k J J A,k D R D,k D R G,k J E J,k J I L,k I B G,k I B I,k D S D,k E K A,k B O A,k E K S,k E S T,k I A G,k I I K,k D M T,k D J F,k D J K,k G M A,k I E R,k I B F,k J J B,k I T S,k E M S,k E L J,k J I S,k J R Q,k K E G,k J K B]), ([P B D F,P J R S,P M O R,N D L Q,P D E I,N J K M,N F L Q,P J O Q,N F I J,P F I L,N D E G,P D F L,P A B D,N A L M],[k A A A,k A A B,k A A M,k A A O,k A A R,k B B T,k K M E,k E R Q,k E S D,k E S E,k G K Q,k B S F,k B S I,k J Q K,k B E L,k J E J,k D Q J,k D Q K,k B S G,k E Q E,k E R S,k E E D,k D R D,k D R G,k I A E,k I G F,k J Q B,k J R Q,k J I S,k J K B,k K E G]),
  ([N F L M,P M O R,N D L Q,N I M O,P A B D],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k L A R,k L D E,k L D G,k B S F,k B S I,k B S J,k J Q K,k B S G,k B Q R,k E I K,k E L D,k E Q E,k B Q Q,k B Q T,k G A J,k G D R,k J A J,k J A T,k J E B,k E J M,k D F D,k L D M,k E Q G,k F M L,k D R I,k J B K,k J B L,k E A G,k E A I,k B K G,k D O E,k E D E,k E L I,k A Q S,k E L J,k G Q B,k F O Q,k B E R,k I I D,k J D L,k D F Q,k G K S,k I G A,k L D O,k D G R,k D I D,k G M G,k L D L,k I B T,k I D B,k K E E,k B F G,k E A M,k E Q A,k B F F,k I A K,k I F R,k D E B,k D K G,k J G S,k L B M,k K D J,k A R B,k E G J,k K E G,k F F I,k J S R]), ([P F L M,P F I L,P E G K,P A B D,N D L Q,P D G K,P D E F,N F L Q,P B G K,N A L M],[k A A A,k A A D,k A A E,k A A M,k A A O,k A A R,k B F Q,k A D J,k B E T,k J Q K,k D S K,k E L L,k A D K,k A D I,k E L D,k D E O,k G K F,k G K G,k D E M,k D J Q,k D B R,k I I F,k I E O,k E S A,k G M F,k E K A,k J E J,k J Q E,k F M G,k L B A,k I L S]),
  ([N I M O,P A B D,N D L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L A R,k L D E,k L D G,k B S J,k J Q K,k A A Q,k E O G,k E O M,k B Q R,k E I K,k E L D,k A O R,k B Q Q,k B B B,k B J Q,k G A J,k G D R,k G D S,k J A J,k J A L,k E J M,k J E F,k B J O,k D F D,k D O J,k D R S,k E D L,k E S Q,k L D R,k D I M,k J A T,k L D Q,k B Q D,k B T L,k D F B,k D S G,k E I D,k E K L,k E O T,k L D D,k B Q B,k E Q A,k A O O,k G K R,k K B L,k G T G,k I A J,k E R S,k I I F,k D T T,k J F L,k J F M,k E L A,k E L J,k L B T,k D J F,k D M O,k D T L,k I I S,k G Q G,k F S E,k E Q Q,k I I J,k D I A,k K D L,k E B B,k J I F,k I F T]), ([N D F I,N B D F,P A B D,N F K O,P G I K,N F L O,N F K Q,P I M O,N F L Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k D G R,k D G S,k D G T,k B L F,k B F G,k B S I,k B S J,k A A Q,k G A L,k G E K,k G E L,k J F Q,k B B R,k J D R,k J F S,k B L E,k J G K,k J B Q,k D F E,k D M O,k E Q J,k E O R,k B Q Q,k B Q T,k E K R,k F M L,k G Q A,k J B R,k E J M,k E A I,k E J L,k J D Q,k B Q M,k J F T,k K A T,k K D I,k D I B,k K D O,k F A B,k K B E,k I L J]),
  ([N B D F,N F K M,N D L Q,P F I K,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k D I E,k L D S,k B B R,k B L F,k J O S,k B S I,k B S J,k J Q K,k A A Q,k A L I,k I I F,k B E M,k B L E,k E O G,k E L D,k B A I,k I I T,k B F A,k B F G,k E A M,k J B Q,k J F R,k B E L,k A O R,k B J Q,k A L A,k E K A,k J R B,k B F I,k B O A,k B O D,k B J O,k F R G,k G A D,k G B R,k G B S,k B T M,k D I K,k E S Q,k D G L,k D F D,k E K M,k A M I,k J F M,k F M F,k I F R,k D I R,k E L J,k D T T,k E A A,k L D T,k F S E,k I D T,k I I B,k D K B,k D T K,k D T L,k D T S,k B O S,k G O K,k J R A,k J S L,k B M Q,k E Q J,k K D O,k I E E,k E L G,k J T T,k K D I,k I L I,k F A B]), ([N F L Q,N Q S T,N M O R,N D L Q,P B D F,P A B D,P F I K],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k L D S,k B B R,k B L F,k A D M,k J E J,k B S I,k A A Q,k B E M,k B L E,k B O B,k D S D,k E K A,k J Q T,k B A I,k B E L,k F L A,k B O A,k E S T,k B I E,k J D S,k B Q Q,k J E F,k E R S,k B I D,k E O B,k E J M,k D R S,k D R F,k D R G,k E S Q,k B F K,k D I M,k B F J,k G S M,k E S K,k E S D,k J I T,k E O S,k E Q Q,k E R K,k I F L,k I F O,k J E K,k E B Q,k D J E,k F O I,k J Q G,k D F K,k E L E,k I M L]),
  ([N Q S T,P K M R,P F I K,N E K O,P A B D,P B D F,N D L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k K Q F,k A B B,k E R O,k D S L,k B L F,k A D M,k B S F,k J Q K,k A A Q,k B L E,k A B J,k L E B,k E E M,k E L D,k E S B,k F F S,k G S K,k I M E,k I M F,k D F T,k D F K,k D F Q,k J A A,k K T T,k G S J,k E Q O,k G S G,k E E D,k G E O,k G D A,k E B F]), ([P F L Q,P K M R,P F I K,N E K O,P A B D,P B D F,N D L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k K Q F,k E R O,k E S B,k A M I,k B L F,k A D O,k J Q K,k A A Q,k B L E,k I F F,k E E M,k E L D,k I M F,k G S K,k I M E,k D F Q,k D F T,k D F K,k G S J,k J A A,k K T T,k E E D,k E Q O,k G S G,k G D A,k G E O,k E B F]),
  ([N E G I,N I K Q,N K Q S,N I K O,N G I M],[k A A D,k A A O,k K Q F,k E B M,k E B D,k J R R,k J R A,k E Q O]), ([N F K M,P F I K,P A B D,N D L Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k L D S,k L E A,k B B R,k B L F,k B S I,k J Q K,k A A Q,k A D O,k B E M,k B L E,k B Q R,k E L D,k B A I,k B E L,k B Q T,k B J Q,k E R S,k E J O,k B J O,k D R E,k D R G,k G T E,k B F E,k A R J,k D G D,k I G K,k L E D,k L E E,k B F S,k J E F,k J E J,k J B S,k D R S,k D S D,k E K A,k E S Q,k E S T,k J D S,k D I M,k B L O,k G S M,k E S E,k J K B,k L E F,k F O I,k D F K,k D F M,k I T S,k I T T,k E L J,k E M K,k J R Q,k K A R,k D J F,k E J L,k G T J]),
  ([N J M R,N I K Q,N K Q S,N E F I,N F L O,P J M O,N G J M],[k A A D,k K Q F,k B K E,k E J L,k E L J,k J D B,k J R Q,k D T L]), ([N I K O,P B D F,N D L Q,P A B D,P F I K,P E G I],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k A B B,k L D S,k L E G,k B B R,k B L F,k A D M,k A D O,k B S I,k B S J,k D O O,k E K A,k A A Q,k J R B,k B D J,k E R T,k B E O,k B L E,k A B J,k E O G,k F L D,k D R G,k G S D,k G O D,k I M D,k B F E,k D F K,k D F M,k A I S,k F F R,k I F S,k I G A,k E S D,k E S E,k J D S,k J E K,k L E B,k E Q J,k J K B,k I Q M,k L E I,k J I R,k J R A,k E M K,k D M M,k I T T,k G M A,k I G K])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P B D F,P E G I,P A B D,N D L Q,P F I K],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k E R O,k L E J,k A D O,k J Q K,k J E J,k E L D,k E S B,k I F S,k I M E,k D F K,k G S G,k K T T]), ([P E G I,P F I K,N D L Q,P A B D],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k L D S,k L E G,k L E K,k B L F,k A A J,k B S J,k J Q K,k B O E,k B D J,k B L E,k E O G,k D O T,k B E F,k G E S,k A O R,k G O E,k G O F,k B E E,k I D T,k I G M,k I E D,k I I I,k B F B,k A E I,k D G R,k I Q T,k I I F,k J B A,k D F E,k E O T,k J D D,k D J G,k I I T,k E K A,k G M F,k I M D,k D M M,k I F S,k J D B,k J E K,k E Q J]),
  ([N B D F,P F G K,N D L Q,N M O R,P L M O,N D F K,P B E G,N D F G],[k A A A,k A A B,k A A M,k A A O,k A A R,k G M D,k J Q K,k E D L,k D O T,k J E F,k G O F,k A M I,k A M K]), ([P D F L,P F I K,P A B D,N D L Q],[k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L D S,k L E G,k L E L,k A A J,k B S J,k A A Q,k B O E,k B D J,k D K I,k E B D,k E O G,k B A I,k B E F,k G E S,k A O R,k I I I,k B E E,k I D T,k J B S,k B F B,k A K O,k E B M,k I I F,k L E M,k E S B,k E S D,k J E J,k J I O,k J R A,k E Q O]),
  ([N K M O,N E G I,P I M O,N M O R],[k A A A,k A A M,k A A O,k A A R,k E O T,k K B G,k J Q K,k A A Q,k E R G,k E E M,k G D F,k I M T]), ([P F I K,P A B D,N D L Q],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L D S,k L E G,k L E L,k L E O,k B L F,k A A J,k B S I,k B S J,k J Q K,k A A Q,k B D J,k A R S,k D F J,k E B K,k A M G,k B L E,k B Q R,k E E M,k B A I,k G E S,k A R R,k B A S,k B I D,k E Q I,k G S K,k L E Q,k D F Q,k G S I,k D F T,k G S J,k E D L,k E E D,k E E E,k G E D,k J E F,k G D A,k B M R,k E B F,k E B J,k G E M,k J S E,k E Q J,k E R K,k I O S,k K R G,k I F L,k D I M]),
  ([N D F L,N M O Q,P A B D,P I O Q,P G I L,N F I J,P I K O,N E G I],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k L A K,k A R S,k D Q D,k B M F,k G G A,k B S I,k J Q K,k A A Q,k A L L,k A R R,k B D G,k E Q J,k D O T,k E E M,k A Q A,k G D A,k D D M,k D G R,k D F Q,k A L Q,k G O E,k G S K,k A A T,k D R G,k A I S,k D F T,k B F E,k I O Q,k B F S,k K Q M,k K Q O]), ([P F L Q,P D F L,N D L Q],[k A M K,k A M I]),
  ([P K M O,N E G I,N D L Q,P A B D],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k L E R,k E B K,k B S I,k B S J,k J Q K,k A A Q,k B B S,k E G L,k E G M,k E E M,k A Q A,k G D A,k B M R,k A R B,k D T M,k A S D,k E A M,k J Q O,k E D L,k I I F,k E Q J,k L E S,k L E T,k J E A,k J E F,k I O S,k I O T,k D F T,k D G D,k G R R,k I G K,k E R L,k F D S,k D L I,k G M E,k G I F,k D B J]), ([N E G I,P A B D,N D L Q],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k L D S,k L F A,k E B K,k A A J,k J Q K,k A A Q,k B O E,k L E Q,k E Q E,k J S T,k K E D,k G D E]),
  ([P M O R,P G I L,P I M O],[k A A A,k A A I,k A A K,k A A M,k A A O,k A A R,k B O E,k A A J,k J Q K,k A A Q,k J S T,k E Q E,k G D E,k K E D]), ([P G I L,N F I M,N D L Q,P A B D,N K M O,N F L M],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L A K,k L D S,k L E R,k B S E,k B S J,k J Q K,k A A Q,k B O E,k L F D,k E G J,k E R J,k E R G,k D O T,k D S J,k E E M,k E L D,k E O T,k I J D,k K Q G,k G O E,k G T D,k J A Q,k D F F,k F Q R,k E R Q,k A Q F,k F M D,k D G L,k D F K,k I M K,k K J R,k F S D,k B L B]),
  ([N G I L,N K M O,P I M O,N D I K],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k L A S,k B O E,k A A J,k J L F,k J Q K,k G B J,k J S T,k E D L,k E L T,k E L D,k D F S,k L A T,k K E D,k F E R,k F K F,k F Q G,k G M L,k I M J,k I R O,k D B G,k D L I,k G I G]), ([N K M O,P A B D,N D L Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k L D S,k L F B,k B S J,k J Q K,k B M J,k B O E,k E R G,k D O T,k E L D,k I I T,k I J A,k G O E,k L F F,k F Q R,k A S F,k L F D,k A J Q,k E O T,k A M S,k G Q I,k I O I,k G K E,k D F K,k F G L,k G S G,k L F E,k L E T,k J E K]),
  ([P M O Q,P G J O,N D L Q,N B D G,N M O R,N E I K,P G I L,P D E G,P A B D],[k A A M,k A A O,k A A R,k B T L,k L A K,k L E R,k L F B,k L F G,k E E D,k A A Q,k G S G,k I G B,k J Q O,k I I T,k L E T,k J L O,k D Q L,k G T R,k D I S,k E R Q,k E D O,k E D Q,k I I Q,k J E G,k B L A,k B K O,k D G O,k I G E,k B K M,k I G T,k D K S,k D T G,k F A K,k F K S,k D B F,k I O B,k E I L,k E I M,k J L M,k B R D,k D I Q,k I I O]), ([P E F J,N G K Q,N D L O,P J M O,N K Q S,N B D G,N E G J,N E K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k E G E,k A Q E,k B S K,k I T O,k J Q K,k B B D,k E I R,k B Q R,k F M L,k J M T,k B Q T,k D F I,k D I R,k E D F,k I S T,k I E E,k B K A,k E J J,k E D D,k K A R])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N G J M,N B D F,N D L Q,P E G K,N K Q S,N E F G,N E G J],[k A A B,k A A K,k A A M,k A A O,k D S Q,k A S I,k A S K,k A S M,k D K J,k E D D,k F R S,k A S L,k G M D,k D G O,k D F T,k I I F,k I G J,k J F O,k K A R,k E D R]), ([N G K O,N K Q S,P G M O,P J M O,N D L Q,N E G J,P G I L,P A B D],[k A A B,k A A D,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L A K,k L E R,k L F B,k B G K,k D F K,k K B R,k D R S,k E D L,k A A Q,k E G O,k B J O,k F D J,k E O G,k A J L,k G R S,k I G D,k B M R,k E S Q,k A O R,k I G K,k E R Q,k I I B,k L F J,k D D B,k F M D,k L F K,k J B O,k J M F,k D G L,k E Q O,k I D S,k J O A,k D T F]),
  ([P D F G,N D F K,N D L Q,N B E J,P J M O,N E F G,P K M O,P G O Q,P G I L],[k A A D,k A A K,k A A M,k A A O,k I G T,k D S M,k I O J,k I O K,k F D S,k D B J,k D G D,k G I F,k I G K,k D L I]), ([P B D F,P Q S T,P I Q S,P D K O,P D F L,P A B D,P F I L],[k A A M,k E S E,k E R Q,k J J S,k I E L]),
  ([N E F G,N B E J,N D L Q,P J M O,P D F G,P K M O,P G O Q,P G I L,N E G K],[k A A M,k A A O,k L F M,k A Q J,k I I F,k E A M]), ([N E G J,P G I L,N D L Q,P A B D,N M O R],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k L A K,k L E R,k L F B,k L F G,k A R R,k D F K,k B S I,k B S J,k J Q K,k A A Q,k E G L,k D F Q,k F D J,k F O K,k F O L,k G S G,k I G B,k E G M,k B Q R,k E E M,k E I K,k A J F,k F Q D,k J S S,k L E T,k B Q Q,k E Q I,k E S O,k E D E,k L F I,k E M G,k E Q J,k E R K,k K A I,k L F L,k B K L,k F O R,k I I Q,k J E F,k B K K,k A F E,k D J A,k G M I,k G M J,k B B B,k I G E,k A F B,k D J Q,k J M R,k F Q K,k L F O,k D G L,k L F Q,k F M D,k D D B,k D D D,k I Q O,k I R S,k D B O,k D M K,k F A S,k A G M]),
  ([N G J M,P E F M,N D L Q,N O Q S,P F G K,N F G J,N B D G],[k A A A,k A A K,k A A M,k A A O,k A A R,k K Q F,k D L J,k E F S,k D I Q,k J Q K,k G L T,k B Q R,k I G K,k B Q Q,k I T Q,k E F T,k E J J,k I I O,k K A T]), ([P G J M,P E G J,P I K O,N D I K,P K M O,N E L O],[k A A G,k A A K,k A A M,k A A R,k I R B,k G G A,k E Q J,k J Q O,k D J G,k I O D,k A D S,k F L Q]),
  ([P D F G,N G J M,N D L Q,P F G K,N B D G,P I K O,P G I L,N D E G],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A I I,k J Q K,k A A Q,k D F I,k E L D,k F R K,k F R S,k J S S,k L F S]), ([P M O Q,N B D F,P J M O,N D L Q,P F J O,N F L Q,P F G M],[k K G R,k J E G]),
  ([N E K O,P D E F,N D L Q,N K Q S,N B D F,P J M O,N G J M,P E G J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k B S K,k K B R,k A T R,k I T S,k J Q K,k E O G,k A T S,k E L J,k E I K,k E L D,k A O R,k D G J,k F M L,k F O Q,k A K K,k D F M,k I S B,k I T T,k E M K,k K A R,k D O D,k E A F,k G M G,k I E A,k I I F,k D I D,k E A M,k J G S,k I F R]), ([P G I L,N M O R,N D L Q,P A B D],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k L A K,k L E R,k L F G,k L F R,k B S I,k B S J,k J Q K,k E G L,k E G M,k E O G,k B Q R,k D O T,k E E M,k E I K,k E L D,k I I T,k B Q Q,k G O E,k A S G,k F L L,k F O Q,k I L S,k I M E,k I G M,k A D Q,k K M E,k A I S,k I R D,k L F T,k L E T,k D I S,k E L E,k I I Q,k D O J,k E G D,k L G A,k D G L,k D G O,k G A J,k D F D,k F D E,k F M I,k F M J,k F M L,k J S S,k E A G,k L G B,k E R K,k K A I,k L G D,k I G K,k G I E,k G M B,k D B S]),
  ([N D E K,N G J M,P B G K,P K M O,N F I O,P F G K],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k D G D,k G L T,k J Q K,k I O M,k D L J,k E L D,k G A J,k G M B,k J A J,k D F D,k D B S,k F D E,k G I E]), ([P E G J,P A B G,P I K O,P I K Q,P B E I,N M O Q,N D L Q,N E K O,N B D F,P J M O,N G J M,P D E F],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L G D,k A T R,k B S I,k J Q K,k A T S,k B Q R,k E L D,k D G J,k B Q Q,k F B O,k F G B,k I M J,k A K K,k D O E,k A B L,k I S D,k F A M,k F A O,k J S S,k K A I,k E Q Q]),
  ([P A B G,N E F G,N F I K,P E G K,N D L Q,N B D F,N G J M,P F I L,P B E I,N E K O,P J M O],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L A T,k D G S,k D S Q,k D F D,k B S I,k E G L,k J Q K,k A L J,k E G M,k I I T,k B Q R,k E I K,k E L D,k L E T,k B Q Q,k F M L,k F B O,k F R S,k E A G,k D O E,k D A Q,k D G O,k J E D,k L G B,k L G G,k D K J,k L F K,k G M L,k E T B,k E T D,k J S S,k K A I,k E Q Q]), ([N E F G,P F I L,N E K O,N B D F,P J M O,N G J M,P E G K,P A B D,N D L Q,P B E I],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k D S Q,k L A T,k L E R,k D F D,k B S I,k J Q K,k D G S,k E G L,k L G I,k E G M,k B Q R,k E I K,k E L D,k A L J,k I I T,k D B S,k B Q Q,k F M L,k F R S,k L E T,k G M Q,k E A G,k D G O,k E T B,k E T D,k L G B,k J S S,k E R K,k K A I,k L F K,k L G D])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P E F G,N G J M,P D I L,N D L Q,P A B D,P F G K,N B D G],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L E R,k J Q K,k E G L,k E L D,k I I T,k G A J,k G S E,k D L J,k D F I,k G M M,k L F S,k E T B,k J S S]), ([P J M O,N B D F,P A B D,N D L Q,N G I L],[k A A A,k A A B,k A A I,k A A M,k A A O,k A A R,k L E R,k L F G,k B J A,k J L B,k B S J,k J L F,k J Q K,k D G S,k E G L,k E K S,k D O J,k D R S,k E D L,k E G D,k E L D,k I I T,k I I B,k L A T,k B J Q,k L G F,k B J O,k A J S,k I G K,k E S Q,k D L I,k L G K,k A G I,k D S Q,k L G J,k J A J]),
  ([N B D F,N M O R,P A B D,N D L Q],[k A A M,k A A O,k A A R,k L E R,k L F G,k L G E,k B S J,k E G L,k L G L,k I I T,k E L E,k E Q J,k J L G,k J Q O,k E G F,k J A O,k G T T,k D G L]), ([N M O R,P A B D,N D L Q],[k A A A,k A A B,k A A M,k A A O,k A A R,k L E R,k L G E,k L G M,k J Q K,k J L F,k E I K,k E D L,k B E M,k B E L,k E R S,k D R F,k J D G,k E R Q,k K M E,k G R S]),
  ([P A B D,N D L Q],[k A A O,k L F G,k L G O,k B S F,k B S G]), ([N G I L,P G J R,P D E J,P F I L,P B D F,N F G J,P D E G,P B D G,N F L Q],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k K Q F,k B A R,k B L F,k E K I,k J L F,k B B G,k B L E,k D O J,k E D L,k E G D,k B J O,k B I E,k A E T,k F I O,k E K A,k D D K,k J E J,k G R S,k F E B,k G J F,k J M J,k F D A,k E E T,k G R K,k I K A]),
  ([P E J R,P A B L,P B D K,N D L Q],[k A A G,k A A K,k A A M,k A A O,k L G Q,k D A L,k I K A,k I K O,k G R K,k F D A]), ([N F I K,P G J R,P M O R,P B D K,N D L Q,P E G K,P A D F,P F I L,P B D F],[k A A A,k A A M,k A A O,k A A R,k K Q F,k K M D,k K M E,k B S F,k B S I,k E G L,k J Q K,k G R S,k I G D,k E G K,k E G M,k B Q R,k E Q E,k F E A,k F E B,k G J F,k B Q Q,k J Q E,k J S S,k L G S,k B K G,k A O Q,k E E T,k I A M,k J M T,k K A I,k E Q Q,k K E G,k J L K,k J S R]),
  ([N F G J,P F I L,P M O R,N D L Q,P B D F],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k K Q F,k L G Q,k B L F,k B A F,k A D M,k A D O,k B S F,k J Q K,k A A Q,k D A J,k D A L,k D B E,k B L E,k K L E,k B S G,k E E M,k E I K,k E Q E,k D S O,k D S S,k G S K,k F J B,k B J O,k A E Q,k L E T,k A K Q,k D B A,k L G R,k F I M,k D D K,k G R R,k J E F,k D O J,k D R S,k E D L,k A E T,k L G T,k F D T,k J E J,k D Q K,k B O B,k E K A,k B O A,k F J R,k F L R,k D D Q,k D R Q,k D B L,k G J G,k J B F,k J E A,k L G S,k E E T,k J S L,k K B I,k F B J,k J A R,k J B J,k J R M,k K E D,k F B F,k F B M,k D M K,k J I T]), ([N I K O,P J R S,P D F L,P F K M,P D E F,P M O R,P B D F,N F L Q,P D E G],[k A A A,k A A B,k A A D,k A A E,k A A M,k A A O,k A A R,k B L F,k B O B,k E K A,k E O A,k A A Q,k B L E,k B O A,k F G E,k F O I,k D E E,k E B E,k E B Q,k A D G,k J E A,k J S L,k K B I,k F J G,k J A R,k J B J,k J R M,k K E D,k F F O,k F J Q,k E A M,k J I T]),
  ([P I K O,P F I L,P B D F,N D L Q,P M O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L G Q,k L I A,k A A J,k G G A,k J Q K,k D A J,k D A L,k B Q R,k E E M,k E I K,k E L D,k E Q E,k B Q Q,k G S K,k B B B,k F O Q,k L E T,k E D E,k J E F,k J E J,k J E D,k E D L,k G R T,k E E S,k K M D,k F I R,k K A K,k J Q E,k J B D,k A O Q,k G R B,k I B R,k F M A]), ([P F I L,P M O R,P B D F,N D L Q],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k L G Q,k L I D,k B L F,k A D O,k B S F,k A A Q,k D A J,k D A K,k B O B,k E E D,k E G L,k E K A,k B L E,k B S G,k B O A,k B A I,k B I E,k F O I,k G S J,k B I D,k D E E,k E B Q,k L E T,k J B F,k J E F,k L I B,k E D L,k E E T,k G I A,k G J K,k L G S]),
  ([P M O R,P B D F,N D L Q],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L G Q,k L I E,k B L F,k A D M,k A D O,k J Q K,k D A L,k D B E,k E G T,k J D G,k L A K,k B L E,k K L E,k E E M,k E I K,k E L D,k E Q E,k D M K,k D R F,k E A M,k J L F,k B D I,k G S S,k B E M,k B J Q,k J A J,k A E J,k A Q K,k B K O,k E G L,k A F M,k B E L,k B J O,k D E A,k D S S,k B K M,k F I O,k G J I,k D T G,k D D K,k F D A,k L G S,k J D E,k G R M,k E E T,k G I B,k J M J,k J O G,k F B R,k K B I,k K E D,k F B Q,k E G Q]), ([N F I L,N D I K,P D E J,N M O R,P B D L,N E F G,P F J O],[k A A I,k A A M,k A A O,k A A R,k L A K,k B S J,k J D F,k L A S,k E E S,k E L I,k J B B,k D S Q,k J L B,k A T O,k E Q J,k G T S,k J Q O]),
  ([N G I L,N F I K,P K M O,N O Q S,N A B D,P J R S,N I L S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k J M J,k D A B,k B J A,k A A S,k D A I,k D A J,k D A O,k A A J,k E G L,k E K I,k J L F,k J Q K,k E K S,k B L L,k E D L,k D F A,k E I K,k E L D,k J S Q,k G R S,k G J A,k F M L,k B J Q,k F O Q,k F K Q,k D B F,k B J O,k D E G,k E D E,k I I B,k K L E,k G I A,k G J K,k J L E,k D S S,k F D A,k G R K,k I K D,k E F D,k K A T,k E D D,k J A O,k J B O,k J Q O,k E Q J]), ([P I K M,P B D K,P D E M,P A B L,N I L S,N E G J,N F I O,P F G J,P K M O],[k A A A,k A A G,k A A M,k A A O,k A A R,k K Q F,k B L G,k B S J,k J Q O,k E Q J,k J B O,k E D D,k J R F,k J S O,k F D A,k E F D,k G R K,k I K D])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P F G J,N F I K,N D L Q,N I L S,N F I O,P K M O,P E G K,P J R S,P I K Q,N I L T,N O Q S],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L G Q,k B A G,k A A J,k E G L,k J Q K,k D A J,k D A L,k D A O,k L I I,k B L L,k G D A,k E E M,k E L D,k I G D,k J S Q,k A S D,k G S K,k I G J,k F O Q,k L E T,k E D E,k J E D,k E Q Q,k K A I,k J M T,k D E G,k G I A,k G J J,k L I J,k J A O,k E D D,k K A R,k E F D,k I K D,k I K Q,k G R K,k F D A]), ([P I K O,P J R S,N D L Q,P B D F],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k L G Q,k L I F,k A D M,k A D O,k B M S,k I I T,k J Q F,k J Q K,k A A Q,k D A J,k D A K,k D A L,k D B E,k E Q R,k K L E,k B M R,k A O R,k B Q R,k E E M,k E I K,k F Q D,k A O O,k B Q Q,k G S K,k F J B,k I A Q,k L E T,k D R B,k E O T,k J E J,k L I G,k G R T,k F I S,k F I T,k F J A,k J S S,k L I I,k F I M,k G R R,k J E F,k E D L,k A S A,k I G D,k L I K,k I G B,k D D K,k D Q E,k D Q G,k J M F,k J M Q,k J M T,k D R A,k F E E,k K A I,k E R K,k J D O,k J Q O,k E E O,k G T S]),
  ([N E J R,P B D F,N D L Q],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L G Q,k L I F,k B L F,k D G B,k B S I,k B S J,k J Q K,k A A Q,k E E T,k A A S,k D A J,k D A K,k B L E,k B T M,k E O G,k E E M,k E L D,k L I L,k D B K,k E R A,k F Q L,k F Q M,k G S K,k B J Q,k F O Q,k B O B,k E E D,k E G L,k E K A,k G Q E,k A O Q,k F J J,k L E T,k B J O,k B O A,k B O D,k B A I,k F L R,k F O I,k I A O,k J E F,k D E E,k E B D,k E B E,k E B Q,k E B R,k E M R,k E D L,k J R A,k J E A,k G J K,k E D D,k J S L,k F B T,k K B L,k K D O,k E O M,k E Q J,k J B S,k G R F,k J B T,k E B M,k E E R,k D B L,k B M Q,k J T T,k K D I,k J I I,k F B M]), ([N I K O,P E J R,N D L Q],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k L G Q,k B L F,k E E D,k E G L,k E K A,k A A Q,k D A J,k D A K,k D A L,k B L E,k B A I,k I K O,k B I E,k F O I,k G S J,k B I D,k D E E,k F T D,k J E F,k E D L,k G I A,k G J K,k L G S]),
  ([N B D K,P E G K,P K M O,N D L Q],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k L G Q,k B S J,k J Q K,k D A J,k D A M,k D B D,k G I A,k E O G,k E L D,k A J M,k I J B,k A O R,k F O Q,k A F D,k E Q J,k D E F,k D B A,k I E E]), ([P E G K,P B D F,N D L Q],[k A A A,k A A B,k A A E,k A A K,k A A M,k A A O,k A A R,k L G Q,k L I F,k L I M,k A D M,k A D O,k B S J,k J Q K,k D A J,k D A L,k D B E,k L I O,k K L E,k B T M,k B Q R,k E E M,k E I K,k E L D,k F O R,k I K O,k B M S,k I I T,k E R A,k B Q Q,k G S K,k F J B,k B J Q,k F O Q,k D T A,k B M R,k A O Q,k F J K,k D R B,k B J O,k I A M,k J E J,k L I G,k F I O,k E L S,k G R S,k L I Q,k F J A,k L G S,k G J F,k G J K,k D D K,k D E F,k J A O,k J B O,k J Q O,k E Q J]),
  ([P B D F,N D L Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L G Q,k L I M,k L I R,k J Q K,k A A Q,k D A L,k E D L,k E E M,k I K O,k J L F,k G S K,k F I M,k F J K,k G R R,k J E F]), ([N D L Q],[k A A A,k A A B,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L G Q,k L I S,k B L F,k B S J,k J Q K,k A A Q,k A A S,k D A I,k D A J,k D A K,k D A L,k D B E,k D A Q,k D A S,k D A T,k B L E,k E O G,k B Q R,k E E M,k E I K,k E L D,k E Q E,k F O T,k I I F,k F R G,k A O R,k E Q I,k G S S,k B E M,k F M L,k F O Q,k F R S,k D B I,k E A M,k E K A,k B E L,k D B F,k D B G,k F L Q,k I I T,k K L E,k A R A,k A Q J,k D E A,k D S Q,k D S S,k F L M,k F L O,k G G T,k G I I,k G J I,k J M F,k B K M,k L G S,k E A F,k D T G,k E E T,k I A A,k I E A,k I G T,k E Q J,k J O G,k K K R,k J S S,k K B I,k F E R,k F F I,k F E O,k K E D,k E G Q]),
  ([P M Q S,P D E J,N M Q R,P A D L,P L M Q,P I K M,N I L S],[k A A A,k A A M,k A A O,k A A R,k F E T,k J S R,k J Q K,k E Q A,k E E M,k I A Q]), ([N M O R,N K M O,P E G K,P B D L,P M O Q,P D E G],[k A A E,k E L S,k E Q R,k I A M,k F K K]),
  ([N L M Q,N L Q S,P D E G,P D E J,P B D K,P A B L],[k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k K Q F,k L I T,k B R L,k E M O,k E R A,k E K J,k A O M,k G R I,k A B Q,k F D D,k G R O,k I K A,k E E T,k J S A,k E B E,k F O I,k F O J,k E K A,k J Q E]), ([N G I K,P O Q S,P B D G,P G I L,P D E J],[k A A A,k A A M,k A A O,k G F O,k E K A,k E E M,k J S S,k G S B,k F J T]),
  ([P J M O,P B D G,P D F L,N K L S,N Q S T,P D E G,N G I R,P B D F,P D E J,N J M R,P B D K,N G L Q,P G J M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A M,k A A R,k L I T,k A E R,k E M F,k J L Q,k B L F,k J L A,k J L B,k K B Q,k A A Q,k A O F,k A E Q,k F J L,k E R K,k B L E,k B L T,k E O G,k F K I,k L J E,k B G A,k I D M,k B I M,k F J R,k F L R,k J B S,k J B T,k E E R,k A O B,k D R O,k D B L,k B M Q,k J T T,k K D I,k J I I,k F B M]), ([P G I K,P M O Q,N F L Q,P D E G,P E G K,P B D L,P B D F,P I J R,P D E J,P B D G],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k A S B,k B L F,k A D O,k F O R,k A A Q,k A M J,k F K Q,k A S S,k B L E,k J M D,k G D A,k A M L,k J G F,k F Q L,k F J R,k B O A,k I J L,k D R Q,k E E T,k J E A,k J S L,k K B L,k J B F,k L J B,k L I B]),
  ([P M O R,N M Q R,P A D L,P L M Q,P D E J,N I L S,N G I K,N Q S T],[k A A A,k A A M,k A A O,k A A R,k B S F,k J Q K,k E J T,k E Q E,k L J A,k K E G]), ([N M O R,N D I K,P D E J,P B D L,N J M O],[k A A M,k A A O,k E E O,k B S J,k G T S,k E Q J,k K K R])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N F G J,N Q S T,P A D L,N F L Q,P E G K,P B D F,P B D K,N G L Q,N A B D,N G K O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k B A F,k A D M,k A D O,k D A J,k D A L,k B S J,k D R S,k E G D,k J Q K,k A A Q,k A M J,k F F B,k K L E,k B B D,k D F A,k E E M,k A M L,k E K I,k J G F,k D S Q,k D S S,k F J B,k G J A,k F Q L,k J M F,k B G T,k A K Q,k A L F,k D B A,k D B B,k L J F,k E Q J,k L J G,k A M R,k E K A,k F J S,k F J T,k F K D,k J Q E,k L J J,k L J I,k B S Q,k B S R]), ([N A B D,P E M R,N I K R,P I K O,P E G I,P A E G],[k A A K,k A A M,k G G O,k D A O,k F K D,k I J O]),
  ([P A B D,P D E G,P I K O,P E G K,P B D F,P D F L,P F I L],[k A A M,k E S B,k E R Q,k J E J,k G R S]), ([N F L Q,N E G J,P J M O,N L Q S,P D E M,P D E J,P I K O,P B D F,P F G L],[k A A A,k A A G,k A A M,k A A O,k A A R,k K Q F,k B T G,k B M S,k J E J,k E K J,k J Q K,k J S D,k A A Q,k J R E,k B M R,k E E M,k F I M,k E Q I,k G R T,k G R R,k J S E,k A E G,k F J A,k J E F,k F K D,k I J M,k I J O,k E E T,k E F D,k J M S,k K A Q,k D Q G,k E D D,k J B O]),
  ([N B D I,N E G J,N F L O,N D F J,P J M O,P E G I,N A B D],[k A A R,k D B B,k G G O,k A A Q,k A L F,k D E F,k B A E,k J B T]), ([P D E G,P I K O,N L Q S,N G K O,P D E J,P J M O,P E G I,P E G K,P B D F,P F I L],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k B I J,k J Q F,k B K O,k E K J,k J Q K,k J S D,k A A Q,k E M B,k G S G,k E I K,k E L D,k E M A,k B A O,k F I M,k J S E,k F J J,k L J M,k F J B,k F O Q,k D A O,k L J Q,k L J O,k F K D,k F J M,k I J M,k I J O,k J T K,k E E T,k E F D,k J M L,k K A Q,k D Q G,k E D D,k J B T]),
  ([N D F L,P E G K],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k J Q K,k D O T,k E L D,k G O E,k B J Q,k A I S,k B J O,k I M E,k G S I,k D F K]), ([P B D F,N D E G,P I K O,P D F L,P A B D],[k A A M,k A A R,k L I T,k A E R,k E S B,k E T R,k J E J,k E G T,k K M E]),
  ([N F G J,P B D L,P D G I,P A B D,P I K M,P I K O,P M O Q,P G I L,P E G J,N B D F],[k A A M,k A A R,k L I T,k E S O,k A Q F,k D G L,k A A Q,k E T S,k K Q G,k F R J,k K S A,k J Q E]), ([P B D L,P I K M,P A B D,N B D F,P I K O,N F L Q,P F I L,P D G I,N L Q S,P M O Q,P E G J],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k B L L,k B T G,k A A J,k J E J,k E K J,k J Q K,k J R G,k L K A,k E I K,k E L D,k J G G,k G A J,k I L S,k E L J,k D F D,k J I B,k F M G,k F M L,k D I D,k J Q E,k E A G,k A I Q,k E T L,k K K R,k I D A,k K D Q]),
  ([P F G J,N B G J,N F L Q,N L Q S,N B D F,N F I K],[k A A A,k A A B,k A A G,k A A M,k A A R,k K Q F,k B T G,k J Q K,k J G G,k D O B,k A I E,k F R S,k D O L,k D G Q,k J G T]), ([N J M O,N F L Q,N B D G,N L Q S,P I K O,P E G J,N B D F,P A B D,P F I L],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k K Q F,k D I M,k E J K,k B T G,k G G A,k J E J,k E K J,k J Q I,k J Q K,k A A Q,k J R E,k J R F,k E Q J,k E L D,k E Q I,k E Q O,k J S E,k K B K,k D M B,k E G K,k L K B,k G O R,k G Q B,k L K D,k A Q F,k D B L,k K Q G,k F B B,k K S A,k J Q E]),
  ([N B F G,N F G J,P I K O,P E G J,N I K R,P J M O,P B F I],[k A A I,k A A K,k A A M,k D B L,k D L J,k D L L,k A G K,k J Q F,k I R B,k J L B,k I T I,k G O A,k F Q D,k F D O,k G G Q]), ([N F G J,P J M O,N L Q S,N B D G,P E G J,P E G M,P A B D,P I K O,P B F I],[k A A A,k A A G,k A A I,k A A K,k A A M,k A A R,k K Q F,k A Q F,k B T G,k J Q F,k E K J,k J Q K,k J S D,k A A Q,k A Q G,k J R E,k A Q O,k E Q I,k J S E,k L K F,k G L Q,k G O R,k F Q D,k E T Q,k I T F,k I T I,k E J J,k D I R,k K A Q,k I E E,k E F S]),
  ([N F L Q,N L Q S,N B D F,P A B D,N B D G,P E G J,P E G M,P I K O,P F I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L K E,k B T G,k J E J,k J Q F,k J Q K,k J S D,k J R E,k E I K,k E L D,k E Q I,k J S E,k D M B,k L K G,k F R S,k G A J,k J F B,k L K D,k D G O,k D F D,k E L J,k G Q B,k J F D,k F M L,k J I B,k E T Q,k E M K,k D I D,k K A Q,k I E A,k E A F]), ([N J M R,N D L O,N B D F,P J M O,N I J R,N F L O,N E F J],[k A A D,k E A F,k E J L,k I E A,k J D B,k D I D,k B D E,k B D D])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P B D L,P J M O,N G J R,P E G M,P A B D,N A D E,P D E F,P I K O,P F G M,N L Q S,N B D F,P E F L],[k A A A,k A A B,k A A D,k A A I,k A A M,k A A O,k A A R,k K Q F,k L I T,k J Q F,k E K J,k E O K,k J Q K,k J R T,k J S D,k A A Q,k E L J,k A F S,k E T Q,k F M T,k E I K,k E L D,k F M D,k B R A,k J S A,k F A F,k F M L,k D S S,k D M O,k E J R,k I L O,k L K J,k J B T,k K A Q,k E M K,k I S L,k I T D,k J F O,k J J L,k F O T,k F M M,k F A B,k G G R,k I S O,k D B S,k I L K,k G M G]), ([N B G J,N I J R,P I O Q,P E G R,N I O S,N A E G,P B G I,N A D E,N G J R],[k A A A,k A A B,k K Q F,k A I E,k D B T,k D O L,k A B L,k G G R,k J A E,k F O T,k F A Q,k D K T]),
  ([N G J R,P F G J,N L Q S,N B D F,P A B D,P E F L,P D M Q,P E G M,N A D E,P I K O,P E G R,N I O S,N A E G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k A B S,k B L L,k B A G,k B T G,k A A J,k B M S,k G G A,k E O K,k J Q I,k J Q K,k J S D,k E L J,k D D R,k G D A,k J R G,k B M R,k E I K,k E L D,k J S A,k F R S,k G A J,k D M O,k D G O,k D D A,k L K L,k F M L,k G M G,k G Q B,k E A G,k A F S,k L K K,k F A F,k B R F,k E Q J,k I L R,k E Q O,k E R A,k K B K,k E T L,k E J T,k I B D,k J Q O,k E O T,k K D Q,k I D A,k I D B,k D I D,k J G Q]), ([P F G J,N L Q S,N B D F,P A B D,P E G J,P I K O,P E G M,P E G R,P F L Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k A R S,k B T G,k A A J,k J Q F,k E O K,k J Q I,k J Q K,k J S D,k G B B,k B O L,k J R E,k J S G,k D O T,k E L D,k E Q F,k E O L,k E Q I,k G O E,k F G B,k G A J,k G B D,k I M E,k J S E,k D F D,k A R M,k B I O,k D M R,k E K E,k F D G,k F M T,k F O D,k F O E,k I J E,k F O G,k B J J,k B R T,k J T K,k L K M,k B K F,k I T I,k J F B,k J F M,k J G B,k F Q D,k J F A,k F M M,k B T E,k F R B,k G G R,k J J G,k I S M,k B T F,k E R A,k F M Q,k J A T,k J B K,k K D Q,k E O T,k I R E,k E J T,k K B K,k E Q O,k J G L,k D B S,k G M G,k G Q B,k I L K,k F A B]),
  ([N L Q S,P F I L,P E G J,P E G M,P A B D,P I K O,N B D F,P E G R,N B D G],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A R,k K Q F,k L K I,k B L L,k A R S,k B T G,k E K J,k J Q I,k A A Q,k L K O,k G B B,k J R G,k A Q F,k B A E,k K R S,k A Q T,k E J T,k G A O,k K B K,k D M A,k E Q O,k L K G,k B R F]), ([P B F G,N B D L],[k A A A,k A A B,k A A M,k A A O,k A A R,k J Q K,k A A Q,k E L D,k G O R,k B J Q,k J L F,k B J O,k E G D,k G O S]),
  ([N F G J,P J M R,P E G J,P F G L,N B F G,N B D F],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k D L J,k D L K,k D G L,k A A J,k B S J,k J Q K,k G B G,k E O G,k D O T,k B R F,k F S A,k G O E,k I R B,k J M G,k F R B]), ([P J M R,N B D L,P F I L,P E G J,P I K O,P L Q S,N B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L K R,k J Q K,k A A Q,k B Q R,k E I K,k E L D,k B A O,k B Q Q,k B J Q,k G Q B,k I M E,k L K S,k B R F,k B J O,k B B B,k G A J,k D F D,k F M L,k F O B,k K G A,k J E F,k J E J,k D B S,k D O J,k I L S,k G J S,k G O J,k F F B,k D K E,k J G I]),
  ([P J M O,P L Q S,P E G J,P G J M,P I J M],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k G B E,k I R B,k G F K,k J Q K,k B R O,k D O T,k B A D,k G O E,k F R A,k F R E,k E R K]), ([P E I K,N G I M,P D F I,P M O R,P L M R,N I M O,P L Q S,N F G J,P L Q T,P I K O],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K I E,k I S F,k J Q K,k D M E,k D O T,k E Q E,k G O E,k F R D,k F R E,k B S Q,k K E G,k E K M,k F S L]),
  ([P F K O,N I L S,P I K M,P M O R,N J K M,P L Q S,P D E M,P E F K],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k A A J,k I S A,k I S I,k B S F,k J Q K,k G F T,k F R F,k D O S,k E Q E,k B F D,k E Q A,k G O E,k G A R,k F R E,k K E G]), ([P L M O,P M O R,P L Q S,P A B F,P D F I,N F G J,P I K O,P E G J,P G J O,P F I L,P E F G,P M O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k L I T,k B S O,k A Q F,k A L L,k B M F,k A A J,k F S G,k B S F,k J Q K,k A A Q,k A L K,k B D G,k F I E,k F T O,k G B G,k G B K,k E G K,k B J T,k E E M,k E I K,k E Q E,k I O F,k F O Q,k I O I,k A R I,k F B E,k K D T,k K E D,k D A J,k D M G,k F S K,k E T S,k J S T,k A F O,k G Q M,k I Q B,k L L B,k D J J,k D F R,k A K B,k L L D,k D M K,k A G R,k G I M,k G J R,k G L B,k F F B,k F F D,k B S Q,k K E G,k E I E,k F G D]),
  ([N Q S T,P D E M,P E F J,P F I L,P D F I,P F J O,P I K O,P E L M,P M O R],[k A A A,k A A B,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k J Q K,k D O T,k E Q E,k G O E,k K E G,k F Q S,k E R A,k J Q E,k F R F,k F S I,k I S G,k K B I,k E Q Q]), ([P Q S T,P E F K,P A B F,P L Q S],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L I T,k J Q K,k F F D,k D O T,k E I K,k G O E,k B E M,k F R E,k B E L,k I S A,k G J R,k D M K]),
  ([P M O R,P D F I,P F I L,P I K O,P E G J,N B D L,P L Q S,N F G J,P E F G,P M O Q],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L K R,k A Q F,k A A J,k J Q K,k A G L,k D B L,k D L K,k D O T,k E E M,k G B G,k L L E,k G O E,k A R I,k D M G,k D J R,k I Q J,k L L G,k A K F,k L L F]), ([N F G J,P F I L,P A B D,P I K O,N D E G,N B D F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k D G L,k B A F,k A D R,k D F K,k D F M,k D F O,k G G A,k J Q K,k A I K,k D G R,k A Q F,k L K Q,k D O T,k E I K,k F S G,k E T S,k G O E,k G O T,k G Q D,k L K R,k L K T,k D B L,k D L J,k D L M,k D M F,k D O M,k L L A,k E Q J,k L L I,k B T L,k K Q G,k K I F,k D M A,k I O B,k J A F,k F Q D,k F D Q,k G G Q])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P F I L,N D E G,P A B D,P I K O,N B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L L J,k A D R,k D F K,k D F M,k D F O,k A A J,k G G A,k J Q K,k L K Q,k B Q R,k E L D,k E T S,k B Q Q,k G A J,k I M E,k G Q B,k L K T,k D F D,k D O E,k D O D,k F O B,k K G A,k J E J,k E Q J,k I L S,k J A O,k F M G,k F M I,k J Q O,k J Q E,k J B G,k B F Q,k L D D,k J B K,k J S T,k F T O,k J B D,k I A J]), ([N F I L],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k L I T,k E G T,k J D G,k J Q K,k F F B,k F K Q,k D M K,k E I K,k E L D,k L K R,k B E M,k J A J,k B E L,k D B L,k G J R]),
  ([P E G J,P I K O,P A B D],[k A A A,k A A B,k A A M,k A A O,k A A R,k L L L,k J Q K,k E E M,k E L D,k A S G,k F O Q,k L J S,k L L K,k L J T]), ([N F K O,P E F G,P G J O,P I K O,P M O R,P A B F,P L Q S,N B F G,N F I K],[k A A K,k A A M,k A A O,k K Q F,k L I T,k L L L,k A G A,k B F G,k B S F,k D M K,k E A M,k E J B,k B D F,k A G B,k E J D,k E G K,k A G Q,k A G S,k L L G,k G J R,k A B K,k G A K,k F B B,k F B D,k K E G,k A A S,k B K M,k J Q E,k J S S,k J S R,k E T S,k D L R,k F E T,k E M L,k G Q K,k J D I]),
  ([P B F I,P L M Q,P I K M,P M Q S,N B D L,P A B F],[k A A A,k A A G,k A A M,k A A O,k A A R,k L I T,k L L L,k J Q K,k F B D,k G J Q,k D O T,k J S R,k F E T,k F F B,k D J S,k G Q O,k B S Q,k E Q A]), ([N I L S,N G I M,P D F I,P G J O,N B F I,N Q S T,P M O R,P I K O],[k A A A,k A A K,k A A M,k A A O,k A A R,k A A J,k J S S,k J Q K,k J S T,k E Q Q,k E Q E,k D M E,k J L I,k K E G,k F S L]),
  ([P L M Q,N Q S T,P D F I,P G J O,P M O R,P I K O,N B D L,P A B F,P E F G],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k L L L,k L K R,k F S G,k B S F,k B O I,k J Q K,k A A Q,k G O I,k A G A,k E G K,k D O T,k E Q E,k A K M,k A Q B,k A B D,k D K I,k G O E,k K E G,k A R F,k L L K,k F Q S,k L L Q,k A R E,k A J E,k I O F,k L L R,k F O K,k F Q G,k E K F,k K E D]), ([N Q S T,P E K O,P I K O,P M O R,P D F I,P G J O,N B D L,P A B F,P E F G],[k A A A,k A A K,k A A M,k A A R,k L L L,k L K R,k L L S,k F S G,k E O K,k J Q K,k A A Q,k I R R,k J Q E,k L L O,k A Q B,k I A D,k B E Q,k F M G,k L L F,k D F F]),
  ([P E F G,P D F I,P L Q S,P I K O,P M O R,P A B F,P G J O,N B D L],[k A A K,k A A M,k A A O,k A A R,k L K R,k F S G,k A A Q,k A G A,k L L O,k A G B,k F B G,k A G F,k D L I,k L L T,k L L G,k A Q I,k D F G,k D K O,k F M D,k J L F]), ([N L M Q,N A D L,N F L Q,P B E F,N B D L,P D F G,P Q S T,P I K O],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A O,k A A R,k L I T,k L L L,k E F A,k E L L,k E R D,k J E J,k J Q E,k J Q K,k A A Q,k G O J,k D A A,k B D S,k D F A,k E L D,k F R J,k B D R,k G J A,k I L S,k E K I,k J L F,k I L M,k E D L,k F A D,k G O M,k G R A,k D B G,k I R I,k G J O,k D L I]),
  ([P G K O,P Q S T,P M O R,P A B D,P D F G,N I M O,N F G J,P I K O,P L Q S,N B D G,P L M Q],[k A A D,k A A K,k A A M,k A A R,k B M G,k L L M,k A A J,k J L F,k A A Q,k A R R,k F R L,k D F Q,k F Q D,k L A A,k K S O,k I A R,k F T O]), ([P Q S T,P D F G,P M O R,N B D L,N F G J,P I K O,P L Q S,N B D G,P D F I,P D F L],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L I T,k L L L,k L K R,k B T K,k A E E,k F T E,k A A J,k F S G,k J Q K,k F F D,k D B L,k D L K,k B T J,k E E M,k A B D,k G J Q,k L M A,k F S K,k A T L,k L L M,k D K A,k J S T,k A T K,k L M B,k L M D,k E D L,k G M R,k D B G,k G J L,k G J O,k I R I,k D L I]),
  ([N G K O,P L M Q,N B D L,N E I K,N B D G,N F G J,P M O R,P I K M,N Q S T,P F K M,P F K O,P D F G],[k A A K,k A A M,k A A O,k A A R,k L K R,k D I T,k A E E,k A A J,k D O J,k E L T,k D B L,k D L K,k A K T,k K E G,k A B D,k F S Q,k F S O,k E Q Q,k J L E,k J L K,k K S O,k G Q L,k F T O]), ([P L M Q,P D F G,P M O R,P D F I,N Q S T,P I K O,N B D G,N F G J,N B D L,P F K M,P F K O],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k L L L,k A E E,k L K R,k D I M,k A A J,k F S G,k B S F,k J Q K,k A A Q,k D B L,k D L K,k E G K,k E Q E,k A B D,k K E G,k L L J,k L L Q,k A J E,k F Q D,k L M F,k J L F,k F R K,k K S O,k L L R,k F T O,k I A R]),
  ([N B D F,P I K O,P M O R,N F G J,N B D L,P L Q S],[k A A D,k A A E,k A A I,k A A M,k A A O,k A A R,k L L L,k D G L,k L K R,k B A F,k B M F,k B S F,k A A Q,k A E B,k D B L,k D L K,k D G R,k B D G,k B S G,k A L L,k L M A,k L M E,k D K A,k G O K,k E A K,k E A M,k L M G,k J Q E,k F R J,k F S I,k J L E,k K B I,k E Q Q]), ([P I K O,N B D L,N F G J,P L Q S,P M O R],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L I T,k L L L,k L M I,k J Q K,k A E R,k G O I,k D F A,k I L A,k L J S,k G J A,k B G B,k D F L,k E S K,k K T T,k A M J,k K R M])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N B D L,P L Q S,N F G J,P M O R],[k A A A,k A A B,k A A O,k A A R,k L I T,k L M J,k B L F,k A A Q,k D E T,k E K A,k B L E,k B I E,k F R G,k G I T,k D G L,k A E R,k K R M,k A M J,k A M L]), ([N I K O,P B D L,P M O Q,N F G J,P L Q S],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k L I T,k B L F,k B A F,k E E D,k E G L,k E K A,k A A Q,k E T S,k B L E,k B A I,k D A I,k D A J,k D A K,k D A L,k F R G,k F M F,k G S J,k A K S,k D A Q,k D T L,k A K Q,k F J L,k D B A,k J E F,k L J G,k E D L]),
  ([N D F G,N Q S T,N F G J,N A B D,P L Q S],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k A K S,k D D K,k D G L,k D A L,k J Q K,k A K Q,k E E M,k D B A,k G R R,k G S K,k G S Q,k A D E,k F E J,k F K B,k J E F,k D O J,k E D L,k A E T,k L J K]), ([P L Q S,N F G J,P M O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L M K,k B S J,k J Q K,k A A Q,k E T S,k F K Q,k F K R,k B T O,k B Q R,k E E M,k E I K,k E Q E,k D A I,k D A L,k E K I,k J R J,k L M M,k L M L,k B Q Q,k K E G,k F M L,k F I M,k F R J,k F R K,k B M G,k E A G,k D A S,k J Q E,k J S R,k F K L,k I A Q,k I D A,k E Q A,k B S O,k B S Q]),
  ([P D F G,N A B D,N F G J,N L Q S],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k B L F,k B T G,k D A I,k D A L,k E K J,k A A Q,k B L E,k J R E,k A K O,k F M D,k F R G,k E Q I,k D E A,k D S S,k E K A,k J S E,k F S G,k B I O,k D T O,k B G T,k G G M,k J S A,k F K D,k E E T,k I J M]), ([P I K O,P G J R,N L Q S,P D E J,P B D I],[k A A A,k A A G,k A A M,k A A R,k K Q F,k B T G,k F K D,k A A Q,k J R E,k G D A,k E Q I,k J S E,k B I O,k I J M,k B G T,k E E T,k J S A]),
  ([N A B D,N L Q S,N L M O,N F G J],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k L M Q,k B A F,k E M M,k D A J,k D A L,k A A J,k J Q K,k A A Q,k A K S,k D D K,k D Q G,k J S G,k D F A,k E E M,k A K Q,k A L F,k G J A,k G S K,k D B A,k D B B,k A D E,k A E Q,k L M R,k A D D,k D O O,k E K A,k A F J,k F J R,k F L R,k D R Q,k D B L,k J B J,k A B M,k F B I,k L J D]), ([N F G J,P M O R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k L L L,k L M O,k B L F,k B A F,k A A J,k B S F,k A A Q,k B O O,k E K J,k E O K,k B L E,k K D Q,k B S G,k J S T,k L M S,k L A E,k D G L,k D G R,k F R G,k F R J,k A K M,k E J S,k E K A,k E S O,k J Q E,k K S A]),
  ([P A B D,P I K O,N I K R,P G I L,P F G J,N L M O],[k A A A,k A A D,k A A K,k A A M,k A A O,k A A R,k L L M,k B A G,k J Q K,k A Q E,k A R R,k D F K,k G D A,k B Q R,k D F F,k D F Q,k E B J,k B Q Q,k F Q D,k A S F,k F O J,k G S G,k E D E,k D L B,k A S E,k J Q E,k J B K,k A M A,k F E G,k F M Q,k A L T,k A R D,k E T L,k D T O,k G O L,k F S G,k D B G,k G G S]), ([P I K O,N L M O,P F G J,P G I L,N I K R],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k L O A,k B A G,k J Q K,k D A J,k D A L,k G D A,k B Q R,k E E M,k E L D,k E B J,k B Q Q,k G S K,k F O Q,k F R S,k F O J,k E D E,k D A Q,k J Q E,k J B K,k F J F]),
  ([N A B D,N L Q S,P F G J,N L M O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k B R K,k E L K,k E M M,k B T G,k A A S,k D A J,k D A L,k E K J,k J Q K,k B R Q,k J R E,k E E M,k E I K,k E L D,k E R F,k B Q Q,k E Q I,k G S K,k B B B,k F O Q,k F R S,k J S E,k D B G,k E D E,k D A Q,k L O B,k J B K,k F J O,k E K A,k F J F,k B F R,k F L J,k E R A,k D E E,k B G G,k J E T,k E D L,k G I A,k G J K,k L J D]), ([N E G I,N B D F,P M Q S,P D L M,N L Q S,P F G J,P E G K],[k A A D,k A A E,k A A G,k A A M,k A A O,k A A R,k B S S,k A R S,k D E E,k D K I,k E B E,k B S T,k E L M,k G M D,k J S A,k E R A,k G K A,k E D G,k A D F,k J F M,k F F E,k I J G]),
  ([P G J R,P B G K,P G I K,P D L M,P F L M,P E F L,P M Q R,P F G J,N L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k G A S,k B S Q,k J G G,k B G J,k B S J,k E L L,k E M O,k G A J,k B T M,k D F D,k B S O,k F O B,k I J E,k L O D,k F F E,k A D F,k G K O,k G J S,k G Q A,k D B R]), ([P D F L,P M Q S,N L Q S,P M Q R,P A B D,P D L M,P G I K,N E F I,P F L M,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k K Q F,k B S S,k A L S,k E S A,k B G J,k B A G,k B T G,k D F E,k B R M,k E M Q,k F T F,k B B E,k B R R,k J E Q,k J E T,k D O J,k E D L,k L O E,k I M D,k L O F,k B G S,k E L J,k E L A,k J R Q,k D E Q,k D T L,k G K B,k F S E,k A D F,k D I A,k F F E,k J I A,k I J E]),
  ([N D F L,P E I K],[k A A A,k A A B,k A A D,k A A K,k L J S,k A S S,k B L F,k A S G,k B L E,k A R R,k G S J,k D F Q]), ([N I J R,N L Q S,P F G J,N L M O],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k L O D,k B L Q,k B L R,k B I A,k D M O,k D R J,k E M M,k E K J,k J Q K,k B Q Q,k B G T,k E S O,k L O A,k E L D,k E J M,k D I R,k D S D,k E G L,k E K A,k G A J,k G S O,k E S T,k G Q A,k D F D,k D J F,k F M F,k I D G,k D T L,k E T L,k J B L,k E R A,k E R B,k L O G])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P M Q R,N L Q S,P D F L,P A B D,P G I K,N E F I,P F L M,P F G J,P M R S],[k A M A,k B T T,k A L T,k L O G]), ([N L Q S,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L M T,k B L F,k B T G,k A A J,k B S F,k E K J,k J Q K,k B L E,k J R E,k K D Q,k E R J,k E L D,k B Q Q,k E Q I,k L O D,k L O J,k F R S,k G A J,k J S E,k J S A,k D F D,k L O A,k E L J,k E E D,k E G L,k E K A,k B K G,k L O I,k F M F,k J B K,k A M A,k L O K,k A L T,k E R A,k E T L,k F E G,k F M Q,k G O O,k I M D,k I M F,k D K I,k D B I,k G G L]),
  ([P L M Q,P F L M,P M O R,P D F L],[k A A A,k A A M,k A A O,k A A R,k B F Q,k L O L,k F T A,k J Q K,k F T E,k E Q E,k K E G]), ([P F L M,N B D L,P G I K,P M O R,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L M T,k L O L,k A M A,k F S T,k L O M,k B G J,k A A Q,k E L K,k E M M,k E R A,k B B E,k G A J,k G D A,k G Q A,k F T F,k D F D,k B O B,k D B R,k J E T,k B O A,k D O J,k E D L,k D M T,k G J S,k G O M,k J E R,k F F D,k D K I,k E O S,k I M D,k K B I,k F M R]),
  ([P L Q R,P A B G,P F G K,P D F L],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k L I T,k F T D,k J Q K,k F F B,k J E F,k E L D,k D O J,k B J Q,k G J S,k B J O]), ([P G K M,P K M Q,P D F L,P M O R],[k A A A,k A A M,k A A O,k A A R,k L M T,k L O L,k B S F,k J Q J,k J Q K,k E I J,k E Q E,k B B B,k G E B,k J E E,k K E G,k F T E]),
  ([N B D L,P G I K,P M O R,P D F L],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k L I T,k L M T,k L O L,k L O O,k B G J,k B L F,k A A J,k B S F,k J Q K,k A A Q,k B B E,k B J Q,k G A J,k G Q B,k B L E,k B S G,k B Q R,k E Q E,k J A R,k B J O,k D F D,k G Q A,k B Q Q,k D B R,k D O E,k L O Q,k J B G,k J B K,k B S O,k F T O,k K E D,k B S Q,k I A K,k E M S,k L O R,k D O G,k E D J,k G I L,k G J S,k G O M,k F F D,k D K I,k K E G,k I M D,k J I S,k F G A]), ([P G I K,P D F L,P M O R],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L M T,k L O L,k L O S,k B G J,k B S F,k J Q K,k A A Q,k E T S,k F K Q,k F R S,k B S G,k B Q R,k G D A,k D A I,k D A J,k D A Q,k B Q Q,k F O Q,k F J L,k E D E,k J G G,k J B G,k E D G,k L I B]),
  ([P B D L,P I K O,P F G J,P L Q S,P D F L],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L L L,k B L L,k J Q K,k E T S,k F K Q,k F K R,k E E M,k E L D,k D A J,k D A L,k J R G,k F R S,k F O Q,k D A Q,k E D E,k F J L,k J E D,k J E J,k E Q Q,k G R T,k J S S,k F I S]), ([N F L Q,N B D L,P M O R,P D E G,P I K O],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L L L,k L M T,k A A J,k J E J,k J Q K,k B B S,k B Q R,k E E M,k E I K,k E L D,k B Q Q,k A T L,k B B B,k B J Q,k F O Q,k F R S,k A T K,k J E F,k B J O,k A R R,k E D E,k A I J,k D R S,k E D L,k D F Q,k J E D,k A J L,k G O M,k D B G,k D K K,k D K L,k J G G,k J J J,k F F B,k G J O,k D L I,k F Q Q,k I R I,k I R O,k E Q Q,k G J L,k B T J,k D K B,k F Q G,k F M G,k J S T,k J Q E,k J B D,k B F Q,k I A J,k J B K,k F T O]),
  ([N F L M,P I K M,P M Q S,N L Q R,P M O R,N E F L,P G J O],[k A A A,k A A K,k A A M,k A A O,k A A R,k L M T,k E A Q,k E A R,k I M R,k E E F,k J Q K,k B S Q,k D F R,k B J T,k E Q E,k J A T,k K E D,k E Q A,k F Q G,k J S R]), ([P D F L,P M O R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k L L L,k L M T,k L O L,k L O T,k B S F,k J Q K,k A A Q,k E K A,k E J T,k B Q R,k D F A,k E L D,k E Q E,k B A O,k L Q A,k B Q Q,k G A J,k A L B,k A E R,k G J A,k G Q B,k D F D,k A F G,k L L K,k D O E,k D I M,k L Q B,k A J E,k F O B,k F T D,k F T E,k E E F,k K E G,k L Q D,k A M A,k F T A,k E R A,k J Q E,k F T F,k F Q E,k J E S,k K B I,k E Q Q]),
  ([P M O R],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k L I T,k L M T,k L O L,k L Q E,k J Q K,k L J S,k L O I,k D O T,k E E M,k E I K,k D F L,k E D L,k D F R,k G O F,k G S K,k B B B,k J L F,k D A L,k J E F,k G S G,k E T S,k K R E]), ([N D F L,P F G K],[k A A A,k A A B,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L L L,k L Q F,k L J S,k L O I,k B S I,k J Q K,k A A Q,k D F L,k E D L,k D F R,k E E D,k E E E,k B Q R,k D F A,k D O T,k E E M,k B A O,k J E F,k J L F,k G D A,k B M R,k E Q I,k G J B,k G O F,k G S K,k G S G,k D A L,k E B F,k E B J,k A A T,k J S E,k B G D,k E T S,k B G B,k K Q O,k E S K,k J Q O,k L D F,k L E Q]),
  ([N E G K,N E I J,N B D L,N A D F,P G I L,P F G J,N Q S T],[k A A A,k A A B,k A A D,k A A E,k A A K,k A A M,k A A O,k A A R,k L Q F,k B L F,k D F L,k E D L,k E O K,k J Q K,k E Q R,k B L E,k D F A,k E E M,k E I K,k E L D,k G J B,k B B B,k F G K,k F R S,k G E D,k J E F,k A D A,k A I J,k E R K,k D D Q,k F O B,k F S S,k I M S,k E O T,k G E A,k J Q O,k D K M,k G G L,k G O L,k D B I,k E B F,k G O O,k F T G,k E E D]), ([P L Q S,P F L Q,N B D L,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k L Q F,k B L F,k J Q K,k E Q R,k B L E,k D F A,k E I K,k E L D,k B B B,k B J Q,k G A J,k L Q G,k B J O,k D F D,k F E J,k F T D,k F T E,k F O B,k A B R,k D O Q,k E K I,k G J D,k I M E,k I M F,k D D F,k D D G,k L Q I,k F O R,k G O M,k D O J,k D B G,k D K I,k A B G,k F O I,k F O K,k F B K,k E K A,k A G T,k F Q D,k J S S,k E R K,k F S S,k G Q Q,k E L S,k J Q O,k D L A,k D M A,k G G S,k F S G])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P I K O,P E G K,N B D F,N L Q S,P F G J,P D G I,N B E G,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L L L,k L Q F,k L J S,k L L M,k B T G,k A A J,k B M S,k J Q F,k J Q I,k L L K,k E Q R,k A Q E,k D B G,k D K J,k D K K,k J R E,k J S G,k B M R,k A J E,k F O R,k D F F,k J G G,k E Q I,k J F E,k F Q D,k J M F,k J S E,k F M K,k E Q O,k D L B,k J F B,k K B K,k A G E,k F S G,k E E B,k F A J,k G G S,k F E F,k F E I,k I M Q,k J D D,k E L S]), ([P E G K,P F L Q,P F G J,N B D L],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L Q F,k L J S,k L K R,k L Q J,k B L F,k B A G,k B S J,k J Q I,k J Q K,k E Q R,k A E R,k B L E,k E O G,k E L R,k D F A,k E I K,k E L D,k A E B,k G O M,k G J A,k B B B,k G A J,k G Q B,k D I M,k D K I,k D F D,k L Q K,k E K A,k F O I,k G Q A,k I M D,k D F K,k D B R,k D M M,k D M O,k F D G,k F M O,k F M T,k J R A,k J S A,k J A R,k D O D,k E Q O,k D O F,k E M R,k J B T,k K B K,k J D A,k E Q J,k I T M,k D O I,k F Q O,k G I E]),
  ([P E G I,N I K R,N E G K,N B D L,P G I L],[k A R T,k G O L,k I T G,k D K Q,k B I L]), ([P F L Q,N B D L,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A M,k A A O,k A A R,k K Q F,k L Q F,k L K R,k L Q J,k L Q L,k B L F,k B A G,k B S J,k J Q I,k J Q K,k E Q R,k B T G,k E K J,k B L E,k E O G,k B Q R,k E E M,k E I K,k E L D,k E Q I,k A S G,k B B B,k F R S,k J S E,k A R R,k L Q G,k L Q M,k D K I,k E B D,k E B J,k A F T,k J R F,k G D A,k E Q O,k E E D,k K B K,k G O O,k E D K,k D B I,k F A J,k G G L,k F E F,k F E I,k I M R,k J D A,k E M R]),
  ([N I K O,N B D L,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A M,k A A O,k L Q F,k L Q O,k B L F,k B A G,k B O B,k B S J,k E E D,k E G L,k E K A,k B L E,k B O A,k B T M,k E O G,k L O I,k B A I,k B G I,k G B R,k G Q A,k E R A,k B G A,k G Q B,k D B R,k D M M,k D M O,k D M T,k B F Q,k L O Q,k J R A,k J E A,k J A R,k J G G,k D O D,k E M R,k D O F,k J B T,k J S L,k E Q J,k K B L]), ([N B D L,P F G J],[k A A A,k A A B,k A A E,k A A I,k A A M,k A A O,k A A R,k L Q F,k L Q O,k L Q Q,k B S J,k J Q K,k E Q R,k J E J,k J Q F,k D F A,k E I K,k E L D,k B G A,k G J A,k B B B,k B J Q,k B F M,k L L M,k J E F,k B J O,k J A T,k E D L,k E O T,k G O M,k D K J,k J A O,k J B T,k J Q O,k E Q J]),
  ([N F L Q,P E G K,P I K O,N E G J,P F G J],[k A A B,k A A D,k A A G,k A A K,k A A M,k K Q F,k L I T,k L L L,k L Q F,k L J S,k A S I,k A S K,k L Q R,k B A G,k D F K,k J E J,k I M A,k F R S,k F K Q,k L Q A,k G D A,k F O R,k B J O,k J G G,k A S D,k F D K,k A S Q,k D E G,k A S O,k E D T,k G I R,k D D J,k J G T,k D D L,k D G Q,k A D B,k L J R,k F E M,k L J J]), ([N J M O,P E G K,N L Q S,P B D L,P D E G,N E I K],[k A A A,k A A B,k A A M,k A A O,k A A R,k K Q F,k L Q F,k B S J,k J Q I,k B R I,k E Q J,k E Q O,k L J B,k K B K,k J Q O,k E E B]),
  ([P M O Q,P E G K,N E G J,P I K O,P F G J],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k L L L,k L Q F,k L J S,k A S I,k A S K,k L Q R,k A R R,k B A G,k D F K,k J Q I,k J Q K,k I M A,k F R S,k L Q A,k D F Q,k G D A,k F O R,k L J B,k B Q R,k B J O,k F Q D,k A S D,k B M I,k J Q O,k E Q I,k F D K,k L Q T,k F Q I,k E E B,k J S E,k G D T,k J Q M,k K B K,k D K J,k A T A,k E M K,k D D I,k L J R,k D G O,k G L R,k J F D,k F S G]), ([N B D F,P F L Q,P F G J,N E G J,P I K O,N M O Q,P J M O],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L Q O,k A Q E,k A R R,k B A G,k B M S,k J Q K,k A E S,k D F F,k D F Q,k G D A,k B M R,k B Q R,k E B T,k L Q A,k F Q D,k E Q I,k F R S,k J S D,k J S E,k D A Q,k D G Q,k E Q F,k D L B,k E B J,k E T T,k K O F,k J T K,k F S E,k F S G,k K Q L,k J F B,k F M K,k A S Q,k J G M,k E D T]),
  ([P E G K,P I K O,N E G J,P F G J],[k A A D,k A A G,k A A K,k A A M,k L L L,k L J S,k L Q R,k L Q S,k L R A,k B A G,k D F K,k G G A,k L Q A,k G D A,k F O R,k E Q J,k A S D,k L R B,k E S B,k L J R,k D A L]), ([P B D F,P K M O,N E G K,P I K O,N L Q S,P F G K],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k K Q F,k L Q G,k B T G,k J Q F,k E D L,k J Q I,k A A Q,k J R E,k F J J,k J E F,k G D A,k E Q I,k J D A,k E S B,k J S E,k D E I,k E D K,k E B J,k K B K,k L J L,k E F D]),
  ([P J M O,P I K O,N E G J,P F G J],[k A A A,k A A B,k A A D,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k A Q E,k L Q R,k L R D,k A R R,k B A G,k B M S,k J Q K,k E D L,k D F Q,k G D A,k B M R,k B Q K,k B Q R,k E A E,k E B T,k F Q D,k E Q I,k B B B,k F G K,k F R S,k J E F,k L Q G,k L Q A,k J S D,k J S E,k L R E,k E Q F,k A T F,k B I O,k D L B,k E B J,k D A Q,k D G Q,k L R B,k A T E,k B I L,k K O F,k E T T,k J Q M,k A S R,k D E J,k F S E,k J T K,k E D T,k A D G,k D T K,k J G M,k F F K]), ([P I K O,N E G J,P F G J],[k A A A,k A A B,k A A E,k A A G,k A A M,k A A R,k K Q F,k L Q F,k A Q E,k L Q R,k L R D,k L R F,k G G A,k J Q I,k J Q K,k E Q R,k B R I,k E Q J,k E A E,k E B T,k E Q O,k B B B,k L Q G,k F S S,k L Q A,k J A T,k K B K,k E O T,k E D K,k G E A]),
  ([P L Q S,P F L Q,P D F L,N D F G,P B D L],[k L I T,k F J L,k E T S,k D A Q]), ([N B D F,P G K M,P E I K,P D E I,P D I K,P B D L,N D F G,N B F G],[k A A D,k A A E,k A A I,k A A M,k A A O,k L Q F,k A E F,k D A Q,k B S J,k E Q R,k D I M,k E O G,k E T K,k A M Q,k E T Q,k I A O,k I E F,k E M R])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P G K M,P E I K,P F G J,P D E I,P D I K],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A M,k A A O,k L Q F,k L O I,k L Q R,k B L F,k B A G,k F Q D,k B S J,k E Q R,k B L E,k E G L,k E K A,k E O G,k B A I,k F L R,k F R G,k L R J,k F J E,k F J J,k J A R,k J D A,k E M R]), ([N L Q S,N A B D,P M O Q,P A E G,N G K M,P M R S,P I J R],[k A A A,k A A B,k A A K,k A A R,k K Q F,k L Q F,k D A L,k J Q I,k J S A,k E L S,k K B K,k E E T,k E D K,k I J T,k G I A,k F K G]),
  ([P L Q S,N O Q S,P G I O,P B D L,P D F L,P B D F],[k A A R,k L I T,k F J L,k A A Q,k F K R,k J E A,k E O S]), ([P B D F,P A E G,P F G J,N G K M,P M R S,P I J R,P G I O,P G J M],[k A A B,k A A G,k A A I,k A A M,k A A O,k A A R,k L I T,k L Q F,k L Q R,k B J S,k J A M,k B S J,k E L S,k F K Q,k F G B,k G D R,k L Q G,k E O G,k F J J,k J B T,k E Q J,k K B L,k L R M,k J S A,k L R L,k E D G,k E S B,k J G G]),
  ([N E G J,P F G J],[k A A A,k A A B,k A A D,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L Q F,k L Q R,k L R G,k B L F,k A R R,k B A G,k D F K,k B S J,k J Q I,k B O B,k D S D,k E E D,k E K A,k B L E,k D F Q,k E O G,k B O A,k F O I,k F R G,k L R K,k D E E,k D K I,k E B D,k E B E,k E B Q,k E L S,k J R A,k E D D,k E Q O,k L R O,k D A Q,k E T Q,k E T S,k J S A,k K B K,k E D G,k E D K,k J F J,k G M D,k I E B]), ([P G J R,N K M R,N B D F,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L L L,k L Q F,k L Q R,k L R Q,k B S J,k J F M,k J Q K,k E Q R,k A E S,k A F S,k F K Q,k I T M,k B Q R,k E L D,k J G G,k B Q M,k E Q I,k F L L,k F O Q,k F R S,k G A J,k I M E,k B K E,k A D Q,k D A J,k L R I,k D F D,k D I M,k L L K,k E O K,k F D G,k F M M,k F M O,k K G A,k D S D,k E K A,k F A F,k I S M,k J A T,k E Q J,k A M Q,k I L Q,k E O T,k G M F,k F Q O,k F T L,k D B R,k D O I,k G I E]),
  ([P M R S,N B D F,P F G J],[k A A A,k A A B,k A A D,k A A E,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L L L,k L Q F,k L Q R,k L R Q,k B L F,k B S I,k B S J,k J Q I,k J Q K,k E Q R,k B L E,k E O G,k B Q R,k E I K,k E L D,k B Q T,k F O Q,k G A J,k I M E,k E J O,k D A J,k D F D,k B L S,k E T Q,k E T S,k E T T,k L L K,k F M L,k F M O,k F M T,k K A S,k K B K,k E G L,k E K A,k J A T,k L R R,k F M F,k E O T,k B G S,k E L J,k K B J,k E L A,k J S A,k D M O,k D T L,k L K J,k G M F,k F S E,k E Q M,k I E B,k D I A,k K D F,k E A L,k J G O,k F M M]), ([N B D F,P F G J],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L L L,k L Q R,k L R Q,k L R S,k J Q K,k A F S,k F K Q,k E M K,k E Q O,k B Q R,k E L D,k J R F,k E Q I,k F O Q,k F R S,k G A J,k D M M,k D A J,k D F M,k D G O,k D F D,k E T S,k L L K,k J F O,k E O K,k E K A,k F M M,k F A F,k G M F,k I S O,k I L Q]),
  ([P F G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L Q F,k L Q R,k L R Q,k L R T,k B L F,k B S J,k J Q I,k J Q K,k E Q R,k F K Q,k A D M,k B L E,k B Q R,k E E M,k E L D,k E I S,k E Q I,k A S G,k F O Q,k I M E,k L J S,k D A J,k D F M,k F L F,k A M F,k A B B,k E R S,k E S B,k E T S,k L J T,k J A T,k A B J,k A L R,k D R F,k J G G,k J I E,k D S D,k E O T,k B F E,k F B G,k F F Q,k J I D,k E L J,k E S T,k E S J,k I S O,k J R O,k E M K,k D J F,k K A Q,k K B K,k E J L,k D M J,k I D L,k J E M,k E Q J]), ([N L Q S,N G K M,P M R S,P B D F,N F L O,N E G I],[k A A D,k A A M,k A A O,k A A R,k L L L,k L S A,k D E E,k E B E,k B S J,k E O K,k J S F,k A A Q,k E B M,k J B S,k E O M,k L A E,k L R L]),
  ([P G I K,P M R S,P B D F,P K M O],[k A A A,k A A B,k A A I,k A A K,k A A M,k A A O,k A A R,k L I T,k L S A,k B L F,k A D M,k A D O,k B S J,k A A Q,k B L E,k K L E,k E O G,k B A M,k F I L,k F L R,k A Q G,k L Q G,k D B L,k A Q F,k A E R,k F J J,k D F K,k A E Q,k A F S,k J D A,k F O I,k A B O,k A F R,k L S B,k E T S,k F D B,k L M M]), ([N A B D,P I K O,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L S A,k A D M,k A D O,k D A L,k J Q K,k A A Q,k B A F,k K L E,k D F A,k E I K,k D S S,k G J A,k F J B,k F K Q,k A L F,k E K I,k D B B,k F I M,k L M R,k F K R,k L M M]),
  ([N B D L,N G I K,P B D F],[k A A K,k A A O,k A A R,k L I T,k L L L,k L Q F,k L S A,k A E M,k A E R,k E K A,k A A Q,k G O I,k A I A,k L J S,k L Q G,k L S E,k D F L,k B A I,k K T T,k D M A,k K Q S,k A M J,k A M L]), ([P M R S,P K M O,P B D F],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A R,k K Q F,k L I T,k L L L,k L Q F,k L S A,k L S D,k J Q I,k J Q K,k E K A,k L S F,k B Q R,k L S E,k F K Q,k E Q I,k E R Q,k E T S,k E K I,k J S E,k K B K,k D Q Q,k E J T,k J E J,k K Q S]),
  ([N I J M,P G J M],[k A A D,k B G M,k B G O]), ([N B D L,P B D F],[k A A R,k A E R,k L S F,k A A Q,k L Q G,k B A M])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P B D F],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L L L,k L Q F,k L S A,k L S J,k A D M,k A D O,k B S J,k J Q K,k E Q R,k B A F,k F K Q,k K L E,k D S J,k E K I,k A Q G,k D S Q,k A Q S,k L S I,k D F Q,k J R F,k E Q O,k L S G,k E M R,k E O T,k E R G,k F K K,k K K R,k I A O,k D A L,k E E D,k E R Q,k E T S,k K Q S,k G T D,k E O K,k J E K,k L A D]), ([N K M O,P I K M,N G K R,N D L M,P G I L],[k A A K,k A A M,k A A O,k A A R,k L Q F,k L S A,k L S K,k B S J,k A A Q,k E L S,k D G L,k E R G,k I A S,k K Q G,k D T B,k D F F,k F M D]),
  ([P I K M,P A B L,N D L O,N G K R,N D L M,N L Q R,N L Q T,N L Q S,P A B D],[k A A A,k A A D,k A A E,k A A M,k A A O,k A A R,k K Q F,k L L L,k L S A,k L S K,k B L G,k B M E,k B S J,k E K I,k J Q K,k J R I,k J S B,k A A Q,k E M B,k B A F,k D G L,k J R F,k L S L,k B K J,k J S E,k D G R,k F R G,k I A R,k E F S,k B M K,k B Q L,k J Q O,k A K M,k E B J,k L L J,k E Q D,k E M G,k E Q J,k E S O,k J T G,k I D O,k I D S,k I E E,k D K R,k D T F,k D I R,k F A K,k F K S,k J M K,k D B F,k E I R,k I T A]), ([P A B D,P B D L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k A A O,k A A R,k K Q F,k L I T,k L L L,k L Q F,k L S A,k L S K,k A B F,k B L F,k A A J,k B S J,k J Q I,k J Q K,k A A Q,k A F S,k E T R,k E T S,k E T T,k E Q R,k B A F,k D G L,k B L E,k E O G,k B Q R,k F A E,k E K I,k J S G,k E T K,k D G R,k F R G,k E T Q,k E Q I,k I K T,k A K M,k E K A,k I D R,k J S E,k F S G,k L L J,k E B Q,k B I L,k A J E,k F D J,k L S M,k F Q D,k E G K,k K B K,k E J J,k E Q O,k I T F,k J L T,k D D E,k D S Q,k F M D]),
  ([P B D L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A M,k A A O,k A A R,k L I T,k L L L,k L Q F,k L S A,k L S K,k L S O,k B L F,k A A Q,k F K Q,k B A F,k D G L,k A B D,k D A I,k D A L,k B L E,k B A O,k E K I,k L M Q,k D B M,k F R G,k F M D,k F R K,k F K R,k F S B,k E K A,k D E A,k D S Q,k F L T,k J S S,k E R K,k J L Q,k K K R,k L J J,k D T M,k F K D,k G G M]), ([N I K M],[k A A A,k A A B,k A A D,k A A G,k A A M,k A A O,k A A R,k L I T,k L L L,k L S A,k L S K,k L S Q,k B L F,k J Q K,k A A Q,k B A F,k D G L,k L K R,k B L E,k D F A,k D G R,k A G L,k D B L,k D L J,k F R G,k G J A,k A K M,k B I G,k E K A,k B I F,k F S G,k L L J,k D L O,k D M A,k A J E,k F R T,k G J Q,k F Q D,k J M F,k F F B,k D M F,k E K I,k K I K]),
  ([N D E F,P L Q S,N O Q S],[k A A K,k L Q F,k L S A,k L S Q,k L S R,k D F F,k D F G,k L K R,k K Q G,k D B L,k E R K,k L L G]), ([N L Q S,P G I L],[k A A A,k A A D,k A A G,k A A M,k A A O,k A A R,k K Q F,k L L L,k L Q F,k L S A,k L S K,k L S Q,k L S R,k B T G,k A A Q,k B A F,k D G L,k L K R,k J R E,k B A O,k D G R,k F R I,k L M Q,k A G L,k D L L,k E Q I,k A K M,k E K A,k K Q S,k J S E,k F S G,k L L J,k K K M,k E B J,k D T O,k A J E,k J O B,k F D J,k G O J,k F Q D,k D M I,k D K A,k I T E,k F M D,k D D B]),
  ([P M O Q,P B E F,N F L M],[k A A A,k A A D,k A A M,k A A O,k A A R,k K Q F,k L L L,k L Q F,k L S A,k L S K,k L S Q,k L S R,k B S I,k J Q K,k A A Q,k E J E,k B A F,k D G L,k G O J,k J Q O,k K Q G,k D O T,k E E M,k J A R,k D G R,k B S E,k E O T,k L A S,k A Q F,k E K B,k E R J,k G Q O,k I M M,k I M S,k B M R,k F E S,k F S M,k F R Q,k G J L,k B Q B,k D B G,k E B Q,k G O L]), ([P A B E,N F L Q,N A D L,P B E F],[k A A A,k A A B,k A A M,k A A O,k A A R,k G J L,k J Q K,k I R I,k E E M,k D L I,k A T L,k G J O,k A T K]),
  ([P G I L],[k A A A,k A A B,k A A E,k A A M,k A A O,k A A R,k L I T,k L Q F,k L S A,k L S K,k L S Q,k L S R,k L S T,k B S I,k B S J,k J Q K,k A A Q,k D G L,k B T M,k D F A,k E E M,k F R I,k F R K,k E R A,k G J A,k G O Q,k E K A,k E K B,k K Q S,k J S S,k L L M,k B M R,k B F Q,k L S S,k F R Q,k F M D,k D K A,k L T A,k E Q J,k E R K,k F F D,k L T B,k D B G,k D B J,k G O L,k I O S]), ([],[k A A I,k A A M,k A A O,k A A R,k L Q F,k L S A,k L S Q,k L S R,k L T D,k B S J,k L K R,k L A S,k D L J,k J Q O,k J L B,k E Q J])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.leaf rs7) (.node (.leaf rs8) (.leaf rs9))) (.node (.node (.leaf rs10) (.leaf rs11)) (.node (.leaf rs12) (.leaf rs13))))) (.node (.node (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16))) (.node (.node (.leaf rs17) (.leaf rs18)) (.node (.leaf rs19) (.leaf rs20)))) (.node (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23))) (.node (.node (.leaf rs24) (.leaf rs25)) (.node (.leaf rs26) (.leaf rs27)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have he8 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p8⟩
  have he9 : EvalCl fn [N K O Q,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 8 11 12 <;> first | rfl | exact absurd ⟨N K O Q, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N K O Q] := ⟨N K O Q, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 11 12 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [P K O R] := ⟨P K O R, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L Q,N F G I] := by by_contra hne; exact p12 ⟨(by cases hv : fn 6 9 12 <;> first | rfl | exact absurd ⟨N I L Q, by simp, hv⟩ hne), (by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨N F G I, by simp, hv⟩ hne)⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2.main
