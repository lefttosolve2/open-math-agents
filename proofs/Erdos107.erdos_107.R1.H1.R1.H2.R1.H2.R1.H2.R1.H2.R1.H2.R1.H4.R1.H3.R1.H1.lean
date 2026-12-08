import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1`

Kernel-checked V16 Trie-LRAT refutation (2069 original clauses, 1458 learned
clauses, 16363 unit-propagation hints) establishing `cupCap6` for this
16-element rank-3 signotope decision-list branch via pure kernel reduction (`rfl`).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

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

private lemma eq_true_of_ne_false {b : Bool} (h : ¬ (b = false)) : b = true := by
  cases b with | false => exact absurd rfl h | true => rfl

private lemma eq_false_of_ne_true {b : Bool} (h : ¬ (b = true)) : b = false := by
  cases b with | false => rfl | true => exact absurd rfl h

open H Lit Cid OrigSpec

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D], [P L M O], [N F G I], [N B D E], [N F J K], [N D E F], [P O Q R], [P I L O]]

private def sp0 : List OrigSpec := [
  m3T A B D G, m3T A B D I, m2F A B E F, m3F A B E F, m2T A B E I, m3T A B E I, m3F A B E J, m1T A B F G,
  m3T A B F G, m3T A B F J, m3F A B F K, m1F A B F M, m1T A B F M, m2F A B F M, m3F A B F M, m2T A B G I,
  m3F A B J K, m1F A B M Q, m3F A B M Q, m2T A D E I, m3T A D E I, m3T A D F G, m2F A D F M, m1F A D I J,
  m3F A D J M, m3F A E F M, m2T A E G I, m3T A E G I, m1F A E I J, m2F A F G I, m3F A F G I, m3F A F K M,
  m3F A F K Q, m2F A F M Q, m3F A F M Q, m1F A G I J, m3T A G I O, m2T A G L O, m2F B D E F, m3F B D E F,
  m1F B D E G, m3F B D E G, m1F B D E I, m2F B D F J, m1F B D F K, m2F B D F K, m2F B D F M, m2T B D G I
]
private def sp1 : List OrigSpec := [
  m1F B D G J, m1F B D G K, m1F B D I J, m3F B D J K, m1F B E F J, m1F B E G I, m2T B E G I, m1F B E G J,
  m3F B E G J, m1F B E G K, m1F B E G L, m3F B E G L, m2F B F G J, m3F B F G J, m3F B F G M, m2F B F J K,
  m3F B F J K, m3T B F J L, m3F B F J M, m3F B F J Q, m2T B F K L, m1F B F K M, m3F B F K M, m3T B F K M,
  m2T B F K O, m3F B F K Q, m3F B F L M, m3F B F L Q, m2F B F M Q, m3F B F M Q, m3F B F M R, m3F B F Q R,
  m1F B G I L, m3T B G J L, m1F B G K M, m3F B G K M, m2F B J K M, m3F B K L M, m3F B K L O, m3F B M Q R,
  m1F D E G I, m1T D E G I, m2T D E G I, m3T D E G I, m1F D E G J, m1T D E G J, m2T D E G L, m2T D E G O
]
private def sp2 : List OrigSpec := [
  m3T D E G O, m1F D E I J, m2T D E I O, m3T D E I O, m1T D E J L, m2T D E J L, m3T D E J L, m1T D E K L,
  m1T D E L O, m3T D E L O, m2T D F J L, m2T D F K L, m2F D F K M, m1T D F K Q, m3F D F L M, m2F D G I L,
  m3F D G I L, m1F D G I O, m1T D G I O, m2T D G I O, m3T D G I O, m1T D G J L, m2T D G J L, m3T D G J L,
  m1T D G J M, m3T D G J M, m3T D G J O, m1T D G K L, m3T D G K L, m2T D G L O, m3T D G L O, m3T D G M O,
  m2T D I L O, m3T D I L O, m2T D I M O, m2T D J K L, m3T D J K L, m2T D J L O, m3T D J L O, m2T D J M O,
  m2F E F J K, m1T E F J L, m2T E F J L, m3T E F J L, m2F E F J M, m2F E F J Q, m2T E F K L, m1T E F K M
]
private def sp3 : List OrigSpec := [
  m3T E F M R, m1F E G I J, m1F E G I K, m1F E G I L, m2T E G I L, m1F E G I O, m2T E G I O, m3T E G I O,
  m2F E G J K, m1T E G J L, m2T E G J L, m3T E G J L, m2T E G J O, m3T E G J O, m1T E G K L, m3T E G K M,
  m2T E G K O, m3F E G K O, m2F E G L M, m3F E G L M, m2T E I J L, m2F E I L M, m2T E I L O, m3T E I L O,
  m2F E J K M, m3F E J K M, m3T E J M Q, m3F E K L O, m3F E K M Q, m3T E O Q R, m1F F G I J, m1F F G I K,
  m1F F G I L, m1F F G I M, m1F F G I O, m3F F G I O, m2F F G J L, m1F F G J Q, m1F F G L Q, m2T F I J K,
  m3T F I J K, m2F F I L M, m1F F I L Q, m1F F J K L, m1F F J K M, m2F F J K M, m3F F J K M, m2F F J K O
]
private def sp4 : List OrigSpec := [
  m3F F J K O, m2F F J K Q, m3F F J K Q, m2F F J K R, m2F F J K S, m3F F J K S, m2F F J L M, m3F F J L M,
  m2F F J L Q, m3F F J L Q, m1F F J M Q, m2F F J M Q, m3F F J M Q, m3F F J M S, m2F F J Q R, m3F F J Q R,
  m2F F J Q S, m3F F J Q S, m2F F J R S, m1F F K L M, m3F F K L M, m3F F K L O, m3F F K L T, m1T F K M O,
  m3F F K M O, m1F F K M Q, m1T F K M Q, m2F F K M Q, m2T F K M Q, m3F F K M Q, m1F F K M T, m3F F K M T,
  m3F F K O Q, m3F F K O T, m1F F K Q R, m2F F K Q R, m3F F K Q R, m1F F K Q S, m2F F K Q S, m3F F K Q S,
  m1F F K Q T, m3F F K Q T, m2F F K R S, m2F F K S T, m1F F L M Q, m2F F L M Q, m3F F L M Q, m3F F L O Q
]
private def sp5 : List OrigSpec := [
  m3F F M O Q, m1F F M Q R, m2F F M Q R, m3F F M Q R, m2F F M Q S, m3F F M Q S, m1F F M Q T, m2F F M Q T,
  m3F F M Q T, m2F F M S T, m2F F Q R S, m2T F Q R S, m3F F Q R S, m1F F Q R T, m3F F Q R T, m2F F Q S T,
  m2T F Q S T, m3F F Q S T, m3T F Q S T, m3F F R S T, m1F G I J K, m1F G I J L, m2T G I J O, m3T G I K L,
  m2F G I K M, m3T G I K O, m2F G I L M, m2T G I L O, m3T G I L O, m1F G I L Q, m3T G I M O, m3F G I O Q,
  m1F G I O R, m3T G J K L, m1F G J K M, m2F G J K M, m3F G J K M, m2T G J K O, m3T G J K O, m2F G J K Q,
  m3F G J K Q, m2F G J K R, m3F G J K R, m2F G J K S, m2F G J L M, m3F G J L M, m2T G J L O, m3T G J L O
]
private def sp6 : List OrigSpec := [
  m2F G J L Q, m1T G J L R, m1T G J M Q, m2T G J M Q, m2F G J Q R, m3F G J Q R, m2T G K M O, m3F G K M Q,
  m3F G L M Q, m2F G L M R, m2F G L O Q, m1F G M Q R, m3F G M Q R, m3T G O Q R, m3T I J K L, m1T I J K M,
  m3T I J K M, m1T I J K Q, m3T I J K Q, m1T I J K R, m1T I J L M, m1T I J L O, m1T I J L Q, m1T I J M Q,
  m1T I K L M, m2F I K L O, m1T I K L Q, m2F I K L Q, m1T I K M Q, m2F I K M Q, m3T I K M Q, m3T I K M R,
  m2T I K O R, m3T I K Q R, m2T I L M O, m1F I L M Q, m1T I L M Q, m3F I L M Q, m3T I L M Q, m1T I L M R,
  m3T I L M R, m1T I L O Q, m1T I L O R, m2T I L O R, m3T I L O R, m2T I L O S, m3T I L O S, m2T I L O T
]
private def sp7 : List OrigSpec := [
  m3T I L O T, m1T I L Q R, m2T I L Q R, m3T I L Q R, m1T I L Q S, m2T I L R S, m3T I L R S, m2T I L S T,
  m3T I O Q R, m1T J K L O, m1T J K L Q, m1F J K M O, m1F J K M Q, m2F J K M Q, m3F J K M Q, m2F J K M S,
  m3F J K M S, m1F J K M T, m1F J K O Q, m3F J K O R, m3F J K Q R, m2F J K Q S, m2T J L M O, m1F J L M Q,
  m2F J L M Q, m3F J L M Q, m1F J L M R, m1F J L O Q, m3F J L O R, m1F J M Q R, m2T J M Q R, m3F J M Q R,
  m3F J M Q T, m2F K L M Q, m2F K L O Q, m2F K L O R, m2F K L O S, m2F K L O T, m2F K L Q R, m2F K L R S,
  m1F K M O Q, m1F K M O R, m2F K M O R, m1F K M O S, m2F K M O S, m1F K M Q R, m2F K M Q R, m2T K M Q R
]
private def sp8 : List OrigSpec := [
  m3F K M Q R, m3T K M Q R, m2F K M Q S, m2T K M Q S, m3F K M Q S, m3T K M Q S, m2F K M Q T, m2T K M Q T,
  m2F K M R S, m2T K M R T, m3T K M R T, m2F K M S T, m3F K M S T, m2T K O Q S, m2F K Q R S, m3F K Q R S,
  m2T K Q R T, m3F K Q R T, m3T K Q R T, m2F K Q S T, m2T K Q S T, m1T L M O R, m2T L M O R, m3T L M O R,
  m2T L M O S, m2T L M O T, m3T L M O T, m1T L M Q R, m2T L M Q R, m3T L M Q R, m3T L M Q T, m2T L O Q T,
  m2F L Q R S, m3F L Q R T, m2F L Q S T, m2T L Q S T, m3T L Q S T, m2F M O R S, m2F M O R T, m2F M O S T,
  m2F M Q R S, m2T M Q R S, m3F M Q R S, m2F M Q R T, m2T M Q R T, m3F M Q R T, m3T M Q R T, m2F M Q S T
]
private def sp9 : List OrigSpec := [
  m2T M Q S T, m3T M Q S T, m2T O Q R S, m3T O Q R S, m1T O Q R T, m2T O Q R T, m3T O Q R T, m2T O Q S T,
  m2F O R S T, m2T O R S T, m3T O R S T, m1F Q R S T, m1T Q R S T, m2F Q R S T, m2T Q R S T, m3F Q R S T,
  k5 A B D G I, k5 A B D G L, k5 A B D G O, k5 A B D I L, k5 A B D I M, k5 A B D I O, k5 A B D J L, k5 A B D K L,
  k5 A B D K M, k5 A B D L O, k5 A B D M O, k5 A B E G I, k5 A B E G J, k5 A B E G O, k5 A B E J L, k5 A B E J Q,
  k5 A B E K L, k5 A B E K M, k5 A B F G O, k5 A B F J L, k5 A B F J O, k5 A B F J Q, k5 A B F J R, k5 A B F J S,
  k5 A B F K L, k5 A B F K M, k5 A B F K Q, k5 A B F K T, k5 A B F M Q, k5 A B G J L, k5 A B G J O, k5 A B G J Q
]
private def sp10 : List OrigSpec := [
  k5 A B G K L, k5 A B G L O, k5 A B I L O, k5 A B J K L, k5 A B J M O, k5 A D E G I, k5 A D E G J, k5 A D E G O,
  k5 A D E I O, k5 A D E J L, k5 A D E J O, k5 A D E K L, k5 A D E L O, k5 A D G I O, k5 A D G K L, k5 A D G L O,
  k5 A D I L O, k5 A D J K L, k5 A D J L O, k5 A E G I O, k5 A E G J L, k5 A E G K L, k5 A E G L O, k5 A E I L O,
  k5 A G I K L, k5 A G I L O, k5 A G I M O, k5 A G I O R, k5 A G I O S, k5 A G I Q R, k5 A G I R S, k5 A G J K L,
  k5 A G J L O, k5 A I J K L, k5 A I L O R, k5 A I L Q R, k5 B E I L O, k5 B G I L O, k5 B G J K L, k5 B G L M O,
  k5 B I J K L, k5 B I L O R, k5 D E G I O, k5 D E G I Q, k5 D E G I R, k5 D E G I S, k5 D E G I T, k5 D E G J L
]
private def sp11 : List OrigSpec := [
  k5 D E G J M, k5 D E G J O, k5 D E G J Q, k5 D E G K L, k5 D E G L O, k5 D E G L Q, k5 D E G L R, k5 D E G M O,
  k5 D E G M Q, k5 D E G O R, k5 D E I K L, k5 D E I L O, k5 D E I M O, k5 D E I O R, k5 D E I O S, k5 D E I O T,
  k5 D E J K L, k5 D E J L O, k5 D E J M O, k5 D E L M O, k5 D E L O R, k5 D E L O S, k5 D E L Q R, k5 D G I K L,
  k5 D G I L O, k5 D G I M O, k5 D G I O S, k5 D G I O T, k5 D G I Q R, k5 D G I R S, k5 D G I S T, k5 D G J K L,
  k5 D G J L O, k5 D G J M O, k5 D G K M O, k5 D G K O R, k5 D G K O S, k5 D G K O T, k5 D G K Q R, k5 D G K Q S,
  k5 D G K R S, k5 D G L M O, k5 D G L O R, k5 D G L O S, k5 D G L O T, k5 D G L Q R, k5 D G L Q T, k5 D G L R S
]
private def sp12 : List OrigSpec := [
  k5 D G M Q R, k5 D G M Q S, k5 D G O Q R, k5 D G O R S, k5 D I J K L, k5 D I L M O, k5 D I L O R, k5 D I L O S,
  k5 D I L O T, k5 D I L Q R, k5 D I L R S, k5 D I M Q R, k5 D I M Q S, k5 D I M R T, k5 D I O Q R, k5 D I O S T,
  k5 D L M Q R, k5 D L M R S, k5 D L Q R S, k5 D L Q S T, k5 E F I L O, k5 E F I M O, k5 E F J L O, k5 E F J L Q,
  k5 E F J L R, k5 E F J M O, k5 E F J M Q, k5 E F J M R, k5 E F J Q R, k5 E F K M O, k5 E F K M Q, k5 E F K M R,
  k5 E F K M S, k5 E F K M T, k5 E F K O R, k5 E F K O S, k5 E F K Q R, k5 E F L M O, k5 E F L O R, k5 E F L O S,
  k5 E F L Q R, k5 E F M O R, k5 E F M O S, k5 E F M Q R, k5 E F M Q S, k5 E F M R T, k5 E G I K L, k5 E G I L O
]
private def sp13 : List OrigSpec := [
  k5 E G I M O, k5 E G I O R, k5 E G I O S, k5 E G I R S, k5 E G J K L, k5 E G J L O, k5 E G J L Q, k5 E G J M O,
  k5 E G J M Q, k5 E G K M O, k5 E G L M O, k5 E G L O R, k5 E G L O S, k5 E G L O T, k5 E I J K L, k5 E I L M O,
  k5 E I L O R, k5 E I L O S, k5 E I L O T, k5 E I L Q R, k5 E I L R S, k5 E I O Q R, k5 E O Q R T, k5 E O R S T,
  k5 F I O Q R, k5 F M Q R S, k5 F M Q S T, k5 G I J K L, k5 G I L M O, k5 G I L O R, k5 G I L O S, k5 G I L O T,
  k5 G I L Q R, k5 G I L R S, k5 G I L S T, k5 G I M O R, k5 G I M O S, k5 G I M Q R, k5 G I O Q R, k5 G I O R S,
  k5 G I O R T, k5 G I Q R T, k5 G I R S T, k5 G J L O R, k5 G J M O S, k5 G J M Q R, k5 G K M O R, k5 G K M O S
]
private def sp14 : List OrigSpec := [
  k5 G K M Q R, k5 G K M Q S, k5 G K M R S, k5 G K Q R S, k5 G K Q R T, k5 G K Q S T, k5 G L M Q R, k5 G L M Q S,
  k5 G L M Q T, k5 G L M R S, k5 G L M R T, k5 G L Q R T, k5 G L Q S T, k5 G O Q R S, k5 G O Q R T, k5 G O Q S T,
  k5 G O R S T, k5 I J K L M, k5 I J K L O, k5 I J K L Q, k5 I J K L R, k5 I J K L S, k5 I J K L T, k5 I J K M O,
  k5 I J K M Q, k5 I J K M R, k5 I J K M S, k5 I J K M T, k5 I J K O R, k5 I J K O S, k5 I J K Q R, k5 I J K Q S,
  k5 I J K Q T, k5 I J K R S, k5 I J K R T, k5 I J K S T, k5 I J L M O, k5 I J L O R, k5 I J L O S, k5 I J L O T,
  k5 I J L Q R, k5 I J L Q T, k5 I J L R S, k5 I J M O R, k5 I J M O S, k5 I J M Q R, k5 I J M Q S, k5 I J M Q T
]
private def sp15 : List OrigSpec := [
  k5 I J M R S, k5 I J M R T, k5 I J M S T, k5 I J O Q R, k5 I J O R S, k5 I J O R T, k5 I J O S T, k5 I J Q R S,
  k5 I J Q R T, k5 I J Q S T, k5 I J R S T, k5 I K M O S, k5 I K M Q R, k5 I K M Q S, k5 I K M Q T, k5 I K M R S,
  k5 I K M R T, k5 I K O R S, k5 I K O R T, k5 I K O S T, k5 I K Q R S, k5 I K Q R T, k5 I K Q S T, k5 I K R S T,
  k5 I L M O R, k5 I L M O S, k5 I L M O T, k5 I L M Q R, k5 I L M Q S, k5 I L M Q T, k5 I L M R S, k5 I L M R T,
  k5 I L M S T, k5 I L O Q R, k5 I L O R S, k5 I L O R T, k5 I L O S T, k5 I L Q R S, k5 I L Q R T, k5 I L Q S T,
  k5 I L R S T, k5 I M O Q R, k5 I M O R S, k5 I M O S T, k5 I M Q R S, k5 I M Q R T, k5 I M Q S T, k5 I M R S T
]
private def sp16 : List OrigSpec := [
  k5 I O Q R S, k5 I O Q R T, k5 I O Q S T, k5 I O R S T, k5 J M Q S T, k5 K M Q R S, k5 K M Q R T, k5 K M Q S T,
  k5 K M R S T, k5 K O R S T, k5 L M Q R S, k5 L M Q R T, k5 L M Q S T, k5 L M R S T, k5 O Q R S T, k6 A B E K M R,
  k6 A B F G I J, k6 A B F J K M, k6 A B F J K Q, k6 A B F J K R, k6 A B F J K S, k6 A B F J K T, k6 A B F J L M, k6 A B F J M Q,
  k6 A B F J M R, k6 A B F J R S, k6 A B F K M O, k6 A B F K M Q, k6 A B F K M R, k6 A B F K M S, k6 A B F K M T, k6 A B F K O Q,
  k6 A B F K Q R, k6 A B F K Q S, k6 A B F K Q T, k6 A B F K R S, k6 A B F K S T, k6 A B F L M Q, k6 A B F L O Q, k6 A B F L Q R,
  k6 A B F M O Q, k6 A B F M Q R, k6 A B F M Q S, k6 A B F M Q T, k6 A B F M R S, k6 A B F M R T, k6 A B F M S T, k6 A B F Q R S
]
private def sp17 : List OrigSpec := [
  k6 A B F Q R T, k6 A B F Q S T, k6 A B F R S T, k6 A B J K R S, k6 A B J L O Q, k6 A B K L O Q, k6 A B K M O Q, k6 A B K M Q R,
  k6 A B K M R T, k6 A B K Q R S, k6 A B K Q R T, k6 A B K Q S T, k6 A B K R S T, k6 A B M Q R S, k6 A B M Q R T, k6 A B M Q S T,
  k6 A B M R S T, k6 A B Q R S T, k6 A D E J M Q, k6 A D E J M S, k6 A D G J Q S, k6 A E G J K M, k6 A E G J K Q, k6 A E G J K R,
  k6 A E G K M Q, k6 A E G K O Q, k6 A E M R S T, k6 A F J K M Q, k6 A F J K M R, k6 A F J K M S, k6 A F J K M T, k6 A F J M Q R,
  k6 A F K L O Q, k6 A F K M O Q, k6 A F K M Q R, k6 A F K M Q S, k6 A F K M Q T, k6 A F K M S T, k6 A F K Q R T, k6 A F K Q S T,
  k6 A F M Q R S, k6 A F M Q R T, k6 A F M Q S T, k6 A F M R S T, k6 A F Q R S T, k6 A G M Q R S, k6 A K M Q R S, k6 A K M Q R T
]
private def sp18 : List OrigSpec := [
  k6 A K M Q S T, k6 A K M R S T, k6 A K Q R S T, k6 A M Q R S T, k6 B D E F I J, k6 B D E F J K, k6 B D E F K M, k6 B D E F K Q,
  k6 B D E F K R, k6 B D E F K S, k6 B D E F K T, k6 B D E F L M, k6 B D E F L Q, k6 B D E F M Q, k6 B D E F M R, k6 B D E F M S,
  k6 B D E F M T, k6 B D E F O Q, k6 B D E F Q R, k6 B D E F Q S, k6 B D E F Q T, k6 B D E F R S, k6 B D E F R T, k6 B D E F S T,
  k6 B D E G I J, k6 B D E G J M, k6 B D E G K M, k6 B D E G K Q, k6 B D E G K R, k6 B D E G K S, k6 B D E G L M, k6 B D E G L Q,
  k6 B D E I J Q, k6 B D E I L M, k6 B D E I L Q, k6 B D E J K M, k6 B D E J K Q, k6 B D E J K R, k6 B D E J K S, k6 B D E J K T,
  k6 B D E J L M, k6 B D E J M Q, k6 B D E J M R, k6 B D E J O Q, k6 B D E K M R, k6 B D E K Q S, k6 B D E L M Q, k6 B D F G I J
]
private def sp19 : List OrigSpec := [
  k6 B D F J K M, k6 B D F J K Q, k6 B D F J K R, k6 B D F J K S, k6 B D F J K T, k6 B D F J L M, k6 B D F J M Q, k6 B D F J M R,
  k6 B D F J M S, k6 B D F J Q R, k6 B D F K O Q, k6 B D F K Q R, k6 B D F K R S, k6 B D F K S T, k6 B D F L M Q, k6 B D F L M R,
  k6 B D F M Q R, k6 B D F M R S, k6 B D F M S T, k6 B D F Q R S, k6 B D F Q R T, k6 B D F R S T, k6 B D G I O Q, k6 B D G J K M,
  k6 B D G J K Q, k6 B D G J K R, k6 B D G J K S, k6 B D G J M Q, k6 B D G J Q S, k6 B D G K Q S, k6 B D G K R S, k6 B D J K M Q,
  k6 B D J K M S, k6 B D J K Q S, k6 B D J K Q T, k6 B D J K R S, k6 B D J L M S, k6 B D J L O Q, k6 B D K L O Q, k6 B D K M O Q,
  k6 B D K M R S, k6 B D K Q R S, k6 B D K R S T, k6 B D M R S T, k6 B E G J K M, k6 B E G J K Q, k6 B E G J K R, k6 B E J K M Q
]
private def sp20 : List OrigSpec := [
  k6 B E J K M R, k6 B E J K M S, k6 B E J K M T, k6 B E J K O Q, k6 B E J K Q R, k6 B E J K Q S, k6 B E J K R S, k6 B E J L M Q,
  k6 B E K M O Q, k6 B E K Q R S, k6 B E K Q R T, k6 B E K Q S T, k6 B F G I L M, k6 B F G I M Q, k6 B F G I O Q, k6 B F G J K M,
  k6 B F G L M Q, k6 B F G L M R, k6 B F J K M Q, k6 B F J K M R, k6 B F J K M S, k6 B F J K M T, k6 B F J K O Q, k6 B F J K Q R,
  k6 B F J K Q S, k6 B F J K Q T, k6 B F J K R S, k6 B F J K S T, k6 B F J L M Q, k6 B F J L M R, k6 B F J L M S, k6 B F J L O Q,
  k6 B F J L Q R, k6 B F J L Q S, k6 B F J M O Q, k6 B F J M Q R, k6 B F J M Q S, k6 B F J M R S, k6 B F J M R T, k6 B F J Q R S,
  k6 B F J Q R T, k6 B F K L O Q, k6 B F K M O Q, k6 B F K M Q R, k6 B F K M Q S, k6 B F K M R S, k6 B F K Q R S, k6 B F K Q R T
]
private def sp21 : List OrigSpec := [
  k6 B F K Q S T, k6 B F K R S T, k6 B F L M Q S, k6 B F L Q R S, k6 B F M Q R S, k6 B F M Q R T, k6 B F M Q S T, k6 B F M R S T,
  k6 B F Q R S T, k6 B G M Q R S, k6 B K L M Q R, k6 B K L O R S, k6 B K L Q R S, k6 B K L R S T, k6 B K M O R S, k6 B K M Q R S,
  k6 B K M Q R T, k6 B K M R S T, k6 B K Q R S T, k6 B M Q R S T, k6 D J L M R S, k6 D K L O R S, k6 D K L Q R S, k6 D K M O R S,
  k6 D K M Q R T, k6 D M Q R S T, k6 F G I K M Q, k6 F G I K M R, k6 F G I K M S, k6 F G I K M T, k6 F G I K Q R, k6 F G I K Q S,
  k6 F G I K Q T, k6 F G I K R S, k6 F G I L M Q, k6 F G I L M R, k6 F G I L M S, k6 F G I M Q R, k6 F G I M Q S, k6 F G I M R S,
  k6 F G I M R T, k6 F G I O Q T, k6 F G I O R S, k6 F G I O S T, k6 F G I Q S T, k6 F G J K M Q, k6 F G J K M R, k6 F G J K M S
]
private def sp22 : List OrigSpec := [
  k6 F G J K M T, k6 F G J K O Q, k6 F G J K Q R, k6 F G J K Q S, k6 F G J K Q T, k6 F G J K R S, k6 F G J K R T, k6 F G J K S T,
  k6 F G J L M Q, k6 F G J L M R, k6 F G J L O Q, k6 F G J L Q S, k6 F G J L R S, k6 F G J M O Q, k6 F G J M Q R, k6 F G J M Q S,
  k6 F G J M R T, k6 F G J O Q S, k6 F G J Q R S, k6 F G J Q R T, k6 F G K L O Q, k6 F G K M O Q, k6 F G K M Q S, k6 F G K Q R S,
  k6 F G K Q R T, k6 F G K Q S T, k6 F G K R S T, k6 F G L M Q R, k6 F G L M Q S, k6 F G L M Q T, k6 F G L M R S, k6 F G L O Q S,
  k6 F G L O R S, k6 F G L Q R S, k6 F G L R S T, k6 F G M Q R S, k6 F G M Q R T, k6 F G M Q S T, k6 F G M R S T, k6 F G Q R S T,
  k6 F I K L O Q, k6 F I K M Q S, k6 F I K M R S, k6 F I K Q R S, k6 F I L M Q S, k6 F I L M R S, k6 F I L M R T, k6 F I L Q R S
]
private def sp23 : List OrigSpec := [
  k6 F I M Q R S, k6 F J K M O Q, k6 F J K M Q R, k6 F J K M Q S, k6 F J K M Q T, k6 F J K M R S, k6 F J K M S T, k6 F J K O Q S,
  k6 F J K O Q T, k6 F J K O R S, k6 F J K O S T, k6 F J K Q R S, k6 F J K Q R T, k6 F J K Q S T, k6 F J K R S T, k6 F J L M Q R,
  k6 F J L M Q S, k6 F J L M Q T, k6 F J L M R S, k6 F J L M S T, k6 F J L O Q S, k6 F J L O R S, k6 F J L Q R S, k6 F J L Q R T,
  k6 F J L R S T, k6 F J M Q R S, k6 F J M Q R T, k6 F J M Q S T, k6 F J M R S T, k6 F J Q R S T, k6 F K L M Q T, k6 F K L O Q S,
  k6 F K L O R S, k6 F K L Q R S, k6 F K L Q R T, k6 F K L Q S T, k6 F K L R S T, k6 F K M O R S, k6 F K M O S T, k6 F K M Q R S,
  k6 F K M Q R T, k6 F K M Q S T, k6 F K M R S T, k6 F K O R S T, k6 F K Q R S T, k6 F L M Q S T, k6 F M Q R S T, k6 J L M Q R S
]
private def sp24 : List OrigSpec := [
  k6 J L Q R S T, k6 J M Q R S T, k6 K L O R S T, k6 K L Q R S T, k6 K M O R S T, k6 K M Q R S T, j44 A G B F D E, j44 A I B F D E,
  j44 A J B D G I, j44 A J B E D G, j44 A J B E D I, j44 A J B E G I, j44 A J B F D E, j44 A J B F D G, j44 A J B F D I, j44 A J B F G I,
  j44 A J B G D E, j44 A J D E G I, j44 A J D F E G, j44 A J D F G I, j44 A J E G B I, j44 A K B F D E, j44 A K B F E G, j44 A K B F E J,
  j44 A K B F G J, j44 A L B E D G, j44 A L B E G I, j44 A L B F D E, j44 A L B F E I, j44 A L B F G I, j44 A L B G D E, j44 A L B G G I,
  j44 A L B J D E, j44 A L B J G I, j44 A L B K D E, j44 A L D F E G, j44 A L D F G I, j44 A L E J D G, j44 A L E J G I, j44 A L F J D E,
  j44 A L F J G I, j44 A L F K E I, j44 A L F K G I, j44 A L J K G I, j44 A M B F D G, j44 A M B F E G, j44 A M B F G I, j44 A M B F G J
]
private def sp25 : List OrigSpec := [
  j44 A M B F I J, j44 A M B F I L, j44 A M B K E I, j44 A M F K E G, j44 A M F K G I, j44 A O G I B F, j44 A O G I K M, j44 A S L O F M,
  j44 B J E G D I, j44 B L E G D I, j44 B L E J D G, j44 B L E J D I, j44 B L E K D G, j44 B L E K D I, j44 B L F J D E, j44 B L F J D F,
  j44 B L F J D G, j44 B L F J D I, j44 B L F J G I, j44 B L F K D E, j44 B L F K D G, j44 B L F K D I, j44 B L F K D J, j44 B L F K E I,
  j44 B L G J D E, j44 B L G J D I, j44 B L G K D E, j44 B L G K D I, j44 B L J K D G, j44 B L J K D I, j44 B L J K F J, j44 B M E G D I,
  j44 B M E J D I, j44 B M E J D L, j44 B M F K D E, j44 B M F K D G, j44 B M F K D J, j44 B M F K E I, j44 B M F K I L, j44 B O F J D G,
  j44 B O F L D G, j44 B O F L D I, j44 B O F L E I, j44 B O F L G I, j44 B Q E K I L, j44 B Q F K G L, j44 B Q G J D L, j44 B R K M M Q
]
private def sp26 : List OrigSpec := [
  j44 D J E G G I, j44 D L E J G I, j44 D L E K G I, j44 D L F J E G, j44 D L F J E I, j44 D L F J G I, j44 D L F K E I, j44 D L F K G I,
  j44 D L G J E I, j44 D L J K G I, j44 D M E G I J, j44 D M E G I L, j44 D M E G J L, j44 D M E J G I, j44 D M E J G L, j44 D M E J I L,
  j44 D M E K G L, j44 D M E K I L, j44 D M F J E L, j44 D M F K G I, j44 D M G J I L, j44 D M G K I L, j44 D M J K G L, j44 D M J K I L,
  j44 D O F L G I, j44 D O F M G I, j44 D Q E J G O, j44 D Q E K I L, j44 D Q E M I O, j44 D Q F J G I, j44 D Q F J G O, j44 D Q F K I O,
  j44 D Q F L G O, j44 D Q F L I O, j44 D Q F M G O, j44 D Q F M I O, j44 D Q G J I L, j44 D Q G J I M, j44 D Q G J I O, j44 D Q G J L O,
  j44 D Q G K I O, j44 D Q G L I O, j44 D Q G M I L, j44 D Q G M I O, j44 D Q I L G O, j44 D Q I M G O, j44 D Q J K G L, j44 D Q J K G O
]
private def sp27 : List OrigSpec := [
  j44 D Q J K I L, j44 D Q J K I O, j44 D Q J M G O, j44 D Q J M I O, j44 D Q K M G O, j44 D R E I G O, j44 D R F Q I O, j44 D R G J I M,
  j44 D R G J I O, j44 D R G K I M, j44 D R G K I O, j44 D R G L I O, j44 D R G M I O, j44 D R I L G O, j44 D R J K G O, j44 D R J K I O,
  j44 D R J L G O, j44 D R J L I O, j44 D R J M G O, j44 D R K M G O, j44 D R K M I O, j44 E L F J G I, j44 E L F K G I, j44 E L F K G J,
  j44 E L J K G I, j44 E M F J G I, j44 E M F J G L, j44 E M F J I L, j44 E M F J J L, j44 E M F K G I, j44 E M F K G J, j44 E M F K G L,
  j44 E M F K I L, j44 E M F K J L, j44 E M G J I L, j44 E M G K I L, j44 E M G K J L, j44 E M J K G I, j44 E M J K G L, j44 E M J K I L,
  j44 E O F K G L, j44 E O F M G L, j44 E O F M J K, j44 E O G I K L, j44 E O J M G L, j44 E Q F J G I, j44 E Q F J G L, j44 E Q F J G O
]
private def sp28 : List OrigSpec := [
  j44 E Q F J I L, j44 E Q F J I O, j44 E Q F J L M, j44 E Q F K G I, j44 E Q F K G L, j44 E Q F K G O, j44 E Q F K I L, j44 E Q F K I M,
  j44 E Q F K I O, j44 E Q F K J L, j44 E Q F K L M, j44 E Q F K L O, j44 E Q F L G I, j44 E Q F M G I, j44 E Q F M G L, j44 E Q F M G O,
  j44 E Q F M I L, j44 E Q F M I O, j44 E Q F M J K, j44 E Q F M J L, j44 E Q F M L O, j44 E Q G J I M, j44 E Q G J I O, j44 E Q G K I L,
  j44 E Q G K I M, j44 E Q G K I O, j44 E Q G K J L, j44 E Q G K L M, j44 E Q G K L O, j44 E Q G M I K, j44 E Q G M I L, j44 E Q G M I O,
  j44 E Q G M J K, j44 E Q G M J L, j44 E Q G M L O, j44 E Q J K G O, j44 E Q J K I L, j44 E Q J K I O, j44 E Q J K L O, j44 E Q J M G L,
  j44 E Q J M G O, j44 E Q J M I L, j44 E Q K M G I, j44 E Q K M G O, j44 E Q K M I L, j44 E Q L M G O, j44 E R F K G O, j44 E R F K I L
]
private def sp29 : List OrigSpec := [
  j44 E R F K I M, j44 E R F M G I, j44 E R F M G L, j44 E R F M I L, j44 E R F M I O, j44 E R F O J K, j44 E R F Q G L, j44 E R F Q I L,
  j44 E R F Q I O, j44 E R F Q L M, j44 E R F Q L O, j44 E R G K I O, j44 E R G K L M, j44 E R G M I L, j44 E R G M J L, j44 E R G Q I M,
  j44 E R G Q L M, j44 E R J K G O, j44 E R J K I O, j44 E R J K L M, j44 E R J L G I, j44 E R J L I O, j44 E R J M G K, j44 E R J M G O,
  j44 E R J M I L, j44 E R J M I O, j44 E R J O G K, j44 E R J Q G K, j44 E R J Q G L, j44 E R J Q I L, j44 E R J Q I O, j44 E R J Q L O,
  j44 E R K M G O, j44 E R K Q G O, j44 E R K Q I L, j44 E R L M G O, j44 E S F K I L, j44 E S F R G I, j44 E S F R K Q, j44 E S G J L Q,
  j44 E S J Q I R, j44 F O K M G I, j44 F O L M G I, j44 F Q J L G I, j44 F Q K M G I, j44 F Q K M G L, j44 F Q K M I L, j44 F Q K M J L
]
private def sp30 : List OrigSpec := [
  j44 F Q L M G O, j44 F R K M G I, j44 F R K M J L, j44 F R M O G I, j44 F R M Q G I, j44 F R M Q J L, j44 F R M Q K M, j44 F S K R M Q,
  j44 F S M O G I, j44 F S M Q G I, j44 F S Q R G I, j44 F S Q R K L, j44 F S Q R K Q, j44 F T Q R K L, j44 F T Q R K Q, j44 F T Q R K R,
  j44 F T Q R R S, j44 F T Q S G I, j44 F T Q S K L, j44 F T R S K L, j44 F T R S K M, j44 F T R S Q R, j44 G M J K I L, j44 G Q J K I L,
  j44 G Q J K I M, j44 G Q J K I O, j44 G Q J K L M, j44 G Q J K L O, j44 G Q J L I O, j44 G Q J M I L, j44 G Q J M I O, j44 G Q J M L O,
  j44 G Q K M I L, j44 G Q K M I O, j44 G Q K M J K, j44 G Q K M J O, j44 G Q K M L O, j44 G Q L M I O, j44 G R J K I L, j44 G R J K I O,
  j44 G R J K L O, j44 G R J M I L, j44 G R J M I O, j44 G R J Q I M, j44 G R J Q I O, j44 G R J Q L M, j44 G R J Q L O, j44 G R K M I L
]
private def sp31 : List OrigSpec := [
  j44 G R K M I O, j44 G R K M J O, j44 G R K M J Q, j44 G R K M L O, j44 G R K Q I L, j44 G R K Q I M, j44 G R K Q I O, j44 G R K Q L O,
  j44 G R L Q I O, j44 G R M Q I O, j44 G R M Q J O, j44 G S J K K Q, j44 G S J K L O, j44 G S K M L Q, j44 G S K O L R, j44 G S K Q L O,
  j44 G S K Q L R, j44 G S K R L M, j44 G S K R L O, j44 G S K R L Q, j44 G S K R M O, j44 G S M R J O, j44 G S Q R J Q, j44 I Q J K K M,
  j44 I Q J K L M, j44 I R J K L M, j44 I R J Q L M, j44 I S J K O Q, j44 I S J K O R, j44 I S J K Q R, j44 I S J L O R, j44 I S K M Q R,
  j44 I S L M Q R, j44 I S L Q O R, j44 I S L Q Q R, j44 I T K M R S, j44 I T L M O R, j44 I T L M R S, j44 J R M Q L M, j44 J R M Q L O,
  j44 J S M R L O, j44 J S Q R L O, j44 J S Q R M O, j44 J T Q S L O, j44 K R M Q L O, j44 K S M O L R, j44 K S M Q L O, j44 K S M Q L R
]
private def sp32 : List OrigSpec := [
  j44 K S M Q O R, j44 K S M Q Q R, j44 K S M R L O, j44 K S Q R L O, j44 K S Q R M O, j44 K T M O R S, j44 K T M Q L O, j44 K T M Q O R,
  j44 K T M Q O S, j44 K T M Q Q R, j44 K T M Q R S, j44 K T M R L O, j44 K T M S L O, j44 K T M S Q R, j44 K T Q R L O, j44 K T Q R L S,
  j44 K T Q R M O, j44 K T Q R O S, j44 K T Q S L O, j44 K T Q S M O, j44 K T Q S M R, j44 K T Q S O R, j44 K T R S L O, j44 K T R S M O,
  j44 L S M O O R, j44 L S M Q O R, j44 L T M Q O S, j44 L T M Q R S, j44 L T M S Q R, j44 L T Q S O R, j44 M T Q R O S, j44 M T Q R R S,
  j44 M T Q S O R, j44 M T Q S Q R, j44 M T R S O S, j44 M T R S Q R, j35 A J B D E G, j35 A J B D E I, j35 A J B E G I, j35 A J F D E G,
  j35 A J F D E I, j35 A K B B F J, j35 A K B D E F, j35 A K B D F J, j35 A K F B E G, j35 A K F B E J, j35 A K F B G J, j35 A K F D E G
]
private def sp33 : List OrigSpec := [
  j35 A K F D G J, j35 A K F E G J, j35 A M B B J K, j35 A M B D E F, j35 A M B D E K, j35 A M B D E L, j35 A M B D F K, j35 A M B E J K,
  j35 A M B F J K, j35 A M B G I L, j35 A M F B E K, j35 A M F B G K, j35 A M F B J K, j35 A M F D E F, j35 A M F D E J, j35 A M F D J K,
  j35 A M F E G K, j35 A M F G I L, j35 A M F G J K, j35 A M G F J K, j35 A M K B F J, j35 A M K B F L, j35 A Q B D E F, j35 A Q B F J K,
  j35 A Q F B J K, j35 A Q F D E J, j35 A Q F E J K, j35 A Q F F K M, j35 A Q F G I L, j35 A Q F G J K, j35 A Q F J K M, j35 A Q F J K O,
  j35 A Q K B F J, j35 A Q M B F K, j35 A Q M D E F, j35 B J F D E G, j35 B J F D E I, j35 B J F D G I, j35 B J F E G I, j35 B J F F G I,
  j35 B K F D E F, j35 B K F D E G, j35 B K F D E J, j35 B K F D F J, j35 B K F D G I, j35 B K F D G J, j35 B K F E G J, j35 B L F D E G
]
private def sp34 : List OrigSpec := [
  j35 B L F D E I, j35 B L J F G I, j35 B L K D E F, j35 B L K D E G, j35 B L K D E I, j35 B L K F G I, j35 B M F D E F, j35 B M F D E G,
  j35 B M F D E J, j35 B M F D E K, j35 B M F D E L, j35 B M F D G J, j35 B M F D G K, j35 B M F D G L, j35 B M F D I J, j35 B M F D I L,
  j35 B M F D J K, j35 B M F D J L, j35 B M F E G K, j35 B M F E I L, j35 B M F E J K, j35 B M F E J L, j35 B M F F J L, j35 B M F G I J,
  j35 B M F G I L, j35 B M F G J K, j35 B M F G J L, j35 B M K D E F, j35 B M K D E J, j35 B M K D F J, j35 B M K D F L, j35 B M K D G J,
  j35 B M K D J L, j35 B M K E I L, j35 B M K E J L, j35 B M K F G I, j35 B M K F I L, j35 B M K F J L, j35 B M K G J L, j35 B Q F D E F,
  j35 B Q F D E G, j35 B Q F D E J, j35 B Q F D E K, j35 B Q F D E O, j35 B Q F D F M, j35 B Q F D G J, j35 B Q F D G K, j35 B Q F D G L
]
private def sp35 : List OrigSpec := [
  j35 B Q F D G M, j35 B Q F D G O, j35 B Q F D I L, j35 B Q F D J K, j35 B Q F D J M, j35 B Q F D K M, j35 B Q F E G K, j35 B Q F E J K,
  j35 B Q F E J M, j35 B Q F E L M, j35 B Q F E L O, j35 B Q F F J K, j35 B Q F F J L, j35 B Q F G I L, j35 B Q F G J K, j35 B Q F G L M,
  j35 B Q F J K M, j35 B Q F J K O, j35 B Q F J L M, j35 B Q F J L O, j35 B Q K D E F, j35 B Q K D E J, j35 B Q K D F M, j35 B Q K D J M,
  j35 B Q K E L M, j35 B Q K F J K, j35 B Q K F J L, j35 B Q K F J M, j35 B Q K F L M, j35 B Q K F L O, j35 B Q K K L O, j35 B Q M D E F,
  j35 B Q M D J K, j35 B Q M E I L, j35 B Q M E J K, j35 B Q M E L O, j35 B Q M F I L, j35 B Q M F J K, j35 B Q M F J L, j35 B Q M F L O,
  j35 B Q M K L O, j35 B R F D E J, j35 B R F D G K, j35 B R F D G M, j35 B R F D I O, j35 B R F D J K, j35 B R F D J M, j35 B R F D K M
]
private def sp36 : List OrigSpec := [
  j35 B R F E J Q, j35 B R F E L M, j35 B R F F M Q, j35 B R F G J K, j35 B R F G J Q, j35 B R F G L M, j35 B R F J K O, j35 B R F J K Q,
  j35 B R K D J M, j35 B R K F J Q, j35 B R M D J K, j35 B R M F G I, j35 B R M F I L, j35 B R M F J K, j35 B R M F J L, j35 B R M F J Q,
  j35 B R M K L O, j35 B R Q E L M, j35 B R Q F G I, j35 B R Q F J L, j35 B R Q F J M, j35 B R Q F L M, j35 D M F G I L, j35 D M K G I L,
  j35 D Q F G I K, j35 D Q F G I L, j35 D Q F G L M, j35 D Q F J L M, j35 D Q F K L O, j35 D Q K G I L, j35 D Q M K L O, j35 D R F E F Q,
  j35 D R F J L M, j35 D R F J M Q, j35 D R K E J M, j35 D R K G L M, j35 D R M G J K, j35 E M F G I J, j35 E M F G I K, j35 E M F G I L,
  j35 E M F G J K, j35 E M F G J L, j35 E M J G I L, j35 E M K G I L, j35 E Q F G I K, j35 E Q F G I L, j35 E Q F G I M, j35 E Q F G I O
]
private def sp37 : List OrigSpec := [
  j35 E Q F G J K, j35 E Q F G J L, j35 E Q F G J M, j35 E Q F G J O, j35 E Q F G K M, j35 E Q F G K O, j35 E Q F G L M, j35 E Q F G L O,
  j35 E Q F I L M, j35 E Q F J K M, j35 E Q F J K O, j35 E Q F J L M, j35 E Q F J L O, j35 E Q F J M O, j35 E Q F K L O, j35 E Q F K M O,
  j35 E Q K G I O, j35 E Q K G L M, j35 E Q K J L M, j35 E Q K J L O, j35 E R F G I L, j35 E R F G I O, j35 E R F G J K, j35 E R F G J M,
  j35 E R F G J Q, j35 E R F G K M, j35 E R F G K O, j35 E R F G K Q, j35 E R F G L M, j35 E R F G M Q, j35 E R F I K M, j35 E R F I L M,
  j35 E R F I M Q, j35 E R F J K M, j35 E R F J K O, j35 E R F J K Q, j35 E R F J L M, j35 E R F J M O, j35 E R F J M Q, j35 E R F K L O,
  j35 E R F K M O, j35 E R J G K M, j35 E R M G J K, j35 E S F G J K, j35 E S F G J Q, j35 E S F G J R, j35 E S F G K Q, j35 E S F G K R
]
private def sp38 : List OrigSpec := [
  j35 E S F G L M, j35 E S F G L Q, j35 E S F G M Q, j35 E S F G M R, j35 E S F I K Q, j35 E S F I K R, j35 E S F I L M, j35 E S F I L Q,
  j35 E S F I M Q, j35 E S F J K M, j35 E S F J K Q, j35 E S F J K R, j35 E S F J L Q, j35 E S F J M Q, j35 E S F J M R, j35 E S F J Q R,
  j35 E S F K L O, j35 E S F K M R, j35 E S F K Q R, j35 E S F L M Q, j35 E S F L O Q, j35 E S F L O R, j35 E S F M Q R, j35 F M J G I L,
  j35 F M K G I J, j35 F M K G I L, j35 F M K G J L, j35 F Q J G I L, j35 F Q J G I M, j35 F Q J G I O, j35 F Q J G L O, j35 F Q J I L M,
  j35 F Q J J K M, j35 F Q J J K O, j35 F Q K G I J, j35 F Q K G I L, j35 F Q K G I M, j35 F Q K G I O, j35 F Q K G L M, j35 F Q K G L O,
  j35 F Q K I L M, j35 F Q K J K M, j35 F Q K J K O, j35 F Q K J L M, j35 F Q K J L O, j35 F Q K J M O, j35 F Q K K L O, j35 F Q K K M O
]
private def sp39 : List OrigSpec := [
  j35 F Q M G I K, j35 F Q M G I L, j35 F Q M G I O, j35 F Q M G J K, j35 F Q M G J L, j35 F Q M G J O, j35 F Q M G L O, j35 F Q M J K M,
  j35 F Q M J K O, j35 F Q M J L M, j35 F Q M J L O, j35 F Q M J M O, j35 F Q M K L O, j35 F Q M K M O, j35 F Q O J K O, j35 F R J G I O,
  j35 F R K G I L, j35 F R K G I O, j35 F R K G L M, j35 F R K I L M, j35 F R K I M Q, j35 F R K J L M, j35 F R K J L O, j35 F R K J M Q,
  j35 F R M G I K, j35 F R M G I L, j35 F R M G I O, j35 F R M G J K, j35 F R M G J L, j35 F R M J K M, j35 F R M J K O, j35 F R M J K Q,
  j35 F R M J L O, j35 F R M K L O, j35 F R Q G I K, j35 F R Q G I L, j35 F R Q G I O, j35 F R Q G J K, j35 F R Q G J O, j35 F R Q G L M,
  j35 F R Q G L O, j35 F R Q G M O, j35 F R Q I L M, j35 F R Q J K M, j35 F R Q J K O, j35 F R Q J K Q, j35 F R Q J L M, j35 F R Q J L O
]
private def sp40 : List OrigSpec := [
  j35 F R Q K L O, j35 F R Q K M O, j35 F S K G L Q, j35 F S K G L R, j35 F S K G O Q, j35 F S K G O R, j35 F S K J K M, j35 F S K J L M,
  j35 F S K J L Q, j35 F S K J L R, j35 F S K J M Q, j35 F S K J M R, j35 F S K J O Q, j35 F S K J Q R, j35 F S K L M Q, j35 F S K L O R,
  j35 F S K L Q R, j35 F S K M O R, j35 F S K M Q R, j35 F S M G L Q, j35 F S M G O Q, j35 F S M J K M, j35 F S M J K Q, j35 F S M J K R,
  j35 F S M J L Q, j35 F S M J Q R, j35 F S M K Q R, j35 F S Q G J O, j35 F S Q G K R, j35 F S Q G L R, j35 F S Q J K M, j35 F S Q J K O,
  j35 F S Q J K Q, j35 F S Q J K R, j35 F S Q J L M, j35 F S Q J L O, j35 F S Q J M O, j35 F S Q J O R, j35 F S Q K L R, j35 F S Q K M R,
  j35 F S Q K O R, j35 F S Q K Q R, j35 F S Q M O R, j35 F S Q M Q R, j35 F S R G I O, j35 F S R G J O, j35 F S R G J Q, j35 F S R G L O
]
private def sp41 : List OrigSpec := [
  j35 F S R J K O, j35 F S R J K Q, j35 F S R J K R, j35 F S R J L M, j35 F S R J L O, j35 F S R J M Q, j35 F S R K L O, j35 F S R K M O,
  j35 F T K J K M, j35 F T K J K Q, j35 F T K J K S, j35 F T K J L M, j35 F T K J L S, j35 F T K J M Q, j35 F T K J M S, j35 F T K J O R,
  j35 F T K J Q S, j35 F T K M Q S, j35 F T K M R S, j35 F T K Q R S, j35 F T M J K M, j35 F T M J K Q, j35 F T M K R S, j35 F T M Q R S,
  j35 F T Q J K M, j35 F T Q J K O, j35 F T Q J K Q, j35 F T Q J M O, j35 F T Q J M Q, j35 F T Q K O R, j35 F T Q K Q R, j35 F T Q M O S,
  j35 F T Q M Q R, j35 F T Q M Q S, j35 F T Q M R S, j35 F T Q O R S, j35 F T Q Q R S, j35 F T R G J K, j35 F T R J K O, j35 F T R J M Q,
  j35 F T R K M O, j35 F T R K M Q, j35 F T R K Q R, j35 F T R K Q S, j35 F T R M Q R, j35 F T R M Q S, j35 F T R M R S, j35 F T S G Q R
]
private def sp42 : List OrigSpec := [
  j35 F T S I L M, j35 F T S I Q R, j35 F T S J K M, j35 F T S J K O, j35 F T S J K Q, j35 F T S J M Q, j35 F T S J M R, j35 F T S J Q R,
  j35 F T S K M O, j35 F T S K M Q, j35 F T S K Q R, j35 F T S M Q R, j35 J S K L M R, j35 J S K L O Q, j35 J S K L O R, j35 J S K L Q R,
  j35 J S K M O R, j35 J S K M Q R, j35 J S M L Q R, j35 J T K L O R, j35 J T K L O S, j35 J T K L Q R, j35 J T K L R S, j35 J T K M Q R,
  j35 J T K M Q S, j35 J T K M R S, j35 J T K Q R S, j35 K S M L O Q, j35 K S M L O R, j35 K S M L Q R, j35 K S Q L M Q, j35 K S Q L O R,
  j35 K S Q M O R, j35 K S Q M Q R, j35 K S R L M R, j35 K S R L Q R, j35 K T M L O Q, j35 K T M L Q R, j35 K T M L R S, j35 K T M O R S,
  j35 K T M Q R S, j35 K T Q L R S, j35 K T Q M O R, j35 K T Q M O S, j35 K T Q M R S, j35 K T Q O R S, j35 K T R M Q S, j35 K T R M R S
]
private def sp43 : List OrigSpec := [
  j35 K T S L Q R, j35 K T S M O R, j35 K T S M Q R, j35 K T S M Q S, j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.node (.leaf sp14) (.leaf sp15)))) (.node (.node (.leaf sp16) (.node (.leaf sp17) (.leaf sp18))) (.node (.leaf sp19) (.node (.leaf sp20) (.leaf sp21)))))) (.node (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26)))) (.node (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29))) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))) (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.leaf sp38) (.node (.leaf sp39) (.leaf sp40))) (.node (.leaf sp41) (.node (.leaf sp42) (.leaf sp43))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N B D G,P A B G],[k A A D,k A A M]),
  ([N B D I,P A B I],[k A A D,k A A O]),
  ([P A F I,N A G I],[k A A F,k A D J]),
  ([P A F G,N A F I],[k A A F,k A D K]),
  ([P B D F,N B E F],[k A A J,k A E A]),
  ([N B D F],[k A A G,k A A J,k A E B]),
  ([P B E G,N B D G],[k A A G,k A E D]),
  ([P D E G,N B D G],[k A A G,k A E E]),
  ([P B E I,N B D I],[k A A G,k A E F]),
  ([P B F K,N B D K],[k K D F,k A E I]),
  ([P B F K,N B J K],[k A A I,k A F L]),
  ([P B F J,N B F K],[k A A I,k A F M]),
  ([N D I O,P D L O],[k A A L,k A K M]),
  ([N D I L,P D I O],[k A A L,k A K O]),
  ([N D J L,P D K L],[k A A B,k A K R]),
  ([N D J K,P D J L],[k A A B,k A K S]),
  ([P E F K,N E J K],[k A A I,k A L D]),
  ([N E I O,P E L O],[k A A L,k A O A]),
  ([N E I L,P E I O],[k A A L,k A O B]),
  ([N E O Q,P E O R],[k A A K,k A O J]),
  ([P F I J,N F G J],[k A A F,k A O K]),
  ([P F I K,N F G K],[k A A F,k A O L]),
  ([P F I L,N F G L],[k A A F,k A O M]),
  ([P F I M,N F G M],[k A A F,k A O O]),
  ([P F I O,N F G O],[k A A F,k A O Q]),
  ([P G I O,N F G O],[k A A F,k A O R]),
  ([N F I K],[k A A A,k A A I,k A Q B]),
  ([N F I J],[k A A A,k K E L,k A Q D]),
  ([P F K L,N F J L],[k A A I,k A Q G]),
  ([P F K M,N F J M],[k A A I,k A Q I]),
  ([P J K M,N F J M],[k A A I,k A Q K]),
  ([P J K O,N F J O],[k A A I,k A Q M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P J K Q,N F J Q],[k A A I,k A Q Q]),
  ([P J K S,N F J S],[k A A I,k A Q T]),
  ([N G I O,P G L O],[k A A L,k B B G]),
  ([N G I L,P G I O],[k A A L,k B B I]),
  ([N G J K,P G J L],[k A A B,k B B O]),
  ([N G O Q,P G O R],[k A A K,k B E J]),
  ([P I J L],[k A A A,k A A B,k B E K]),
  ([N I K M,P I J M],[k A A A,k B E L]),
  ([N J K M,P I J M],[k A A A,k B E M]),
  ([N I K Q,P I J Q],[k A A A,k B E O]),
  ([N J K Q,P I J Q],[k A A A,k B E Q]),
  ([N I K R,P I J R],[k A A A,k B E R]),
  ([N I L M,P I J M],[k K F G,k B E S]),
  ([P I J O],[k K F G,k A A L,k B E T]),
  ([N I L Q,P I J Q],[k K F G,k B F A]),
  ([P I K O,P K L O],[k A A L,k B F E]),
  ([P I M O],[k A A L,k A A E,k B F Q]),
  ([N I O Q,P I L Q],[k A A L,k B G E]),
  ([N I O R,P I L R],[k A A L,k B G F]),
  ([N L O R,P I L R],[k A A L,k B G I]),
  ([N L O S,P I L S],[k A A L,k B G K]),
  ([N L O T,P I L T],[k A A L,k B G M]),
  ([N I O Q,P I O R],[k A A K,k B I D]),
  ([N J L O,P J K O],[k A A B,k B I E]),
  ([N J L Q,P J K Q],[k A A B,k B I F]),
  ([N J L O,P J M O],[k A A E,k B J A]),
  ([N L O R,P L M R],[k A A E,k B L T]),
  ([N M O R,P L M R],[k A A E,k B M B]),
  ([N M O T,P L M T],[k A A E,k B M F]),
  ([N Q R S,P O Q S],[k A A K,k B O R]),
  ([N O R T,P O Q T],[k A A K,k B O S]),
  ([N Q R T,P O Q T],[k A A K,k B Q A])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N B D G,N D G I],[k A A D,k B Q M]),
  ([N B D G,N D G L],[k A A D,k B Q O]),
  ([N B D G,N D G O],[k A A D,k B Q Q]),
  ([N B D I,N D I L],[k A A D,k B Q R]),
  ([N B D I,N D I M],[k A A D,k B Q S]),
  ([N B D I,N D I O],[k A A D,k B Q T]),
  ([N B D J,N D J L],[k A A D,k B R A]),
  ([N B D K,N D K L],[k A A D,k B R B]),
  ([N B D K,N D K M],[k A A D,k B R D]),
  ([N B D L,N D L O],[k A A D,k B R E]),
  ([N B D M,N D M O],[k A A D,k B R F]),
  ([N A B I,N B I L],[k A A L,k B S Q]),
  ([N A B J,N B J K],[k A A B,k B S R]),
  ([N A D I,N D I L],[k A A L,k B T M]),
  ([N A D J,N D J K],[k A A B,k B T O]),
  ([N A E I,N E I L],[k A A L,k D A B]),
  ([N A G I,N G I L],[k A A L,k D A E]),
  ([N A G I,N G I M],[k K F T,k D A F]),
  ([N A G J,N G J K],[k A A B,k D A L]),
  ([N A I J],[k A A A,k A A B,k D A O]),
  ([N A I L,N L O R],[k A A L,k D A Q]),
  ([N B E I,N E I L],[k A A L,k D A S]),
  ([N B G I,N G I L],[k A A L,k D A T]),
  ([N B G J,N G J K],[k A A B,k D B A]),
  ([N B G L,N G L M],[k A A E,k D B B]),
  ([N B I J],[k A A A,k A A B,k D B D]),
  ([N B I L,N L O R],[k A A L,k D B E]),
  ([N D E I,N E I L],[k A A L,k D D G]),
  ([N D E I,N E I M],[k K F T,k D D I]),
  ([N D E J,N E J K],[k A A B,k D D M]),
  ([N D E L,N E L M],[k A A E,k D D R]),
  ([N D G I,N G I L],[k A A L,k D E D])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N D G I,N G I M],[k K F T,k D E E]),
  ([N D G J,N G J K],[k A A B,k D E L]),
  ([N D G L,N G L M],[k A A E,k D F E]),
  ([N D G O,N G O Q],[k A A K,k D F Q]),
  ([N D I J],[k A A A,k A A B,k D F S]),
  ([N D I L,N I L M],[k A A E,k D F T]),
  ([N D I L,N L O R],[k A A L,k D G A]),
  ([N D I L,N L O S],[k A A L,k D G B]),
  ([N D I L,N L O T],[k A A L,k D G D]),
  ([N D I O,N I O Q],[k A A K,k D G K]),
  ([N E F I,N F I L],[k A A L,k D G S]),
  ([N E F I,N F I M],[k K F T,k D G T]),
  ([N E F L,N F L M],[k A A E,k D I T]),
  ([N E G I,N G I L],[k A A L,k D J L]),
  ([N E G I,N G I M],[k K F T,k D J M]),
  ([N E G J,N G J K],[k A A B,k D J S]),
  ([N E G L,N G L M],[k A A E,k D K F]),
  ([N E I J],[k A A A,k A A B,k D K K]),
  ([N E I L,N I L M],[k A A E,k D K L]),
  ([N E I L,N L O R],[k A A L,k D K M]),
  ([N E I L,N L O S],[k A A L,k D K O]),
  ([N E I L,N L O T],[k A A L,k D K Q]),
  ([N E I O,N I O Q],[k A A K,k D K T]),
  ([N E O Q,N Q R T],[k A A K,k D L A]),
  ([N F I O,N I O Q],[k A A K,k D L D]),
  ([N G I J],[k A A A,k A A B,k D L G]),
  ([N G I L,N I L M],[k A A E,k D L I]),
  ([N G I L,N L O R],[k A A L,k D L J]),
  ([N G I L,N L O S],[k A A L,k D L K]),
  ([N G I L,N L O T],[k A A L,k D L L]),
  ([N G I M,N M O R],[k K F T,k D L R]),
  ([N G I M,N M O S],[k K F T,k D L S])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N G I O,N I O Q],[k A A K,k D M A]),
  ([N G O Q,N Q R S],[k A A K,k D O J]),
  ([N G O Q,N Q R T],[k A A K,k D O K]),
  ([N K L M],[k A A A,k A A B,k D O O]),
  ([N K L O],[k A A A,k A A B,k D O Q]),
  ([N K L Q],[k A A A,k A A B,k D O R]),
  ([N K L R],[k A A A,k A A B,k D O S]),
  ([N K L S],[k A A A,k A A B,k D O T]),
  ([N K L T],[k A A A,k A A B,k D Q A]),
  ([N J K M,N K M O],[k A A A,k D Q B]),
  ([N J K M,N K M Q],[k A A A,k D Q D]),
  ([N J K M,N K M R],[k A A A,k D Q E]),
  ([N J K M,N K M S],[k A A A,k D Q F]),
  ([N J K M,N K M T],[k A A A,k D Q G]),
  ([N J K O,N K O R],[k A A A,k D Q I]),
  ([N J K O,N K O S],[k A A A,k D Q J]),
  ([N J K Q,N K Q R],[k A A A,k D Q K]),
  ([N J K Q,N K Q S],[k A A A,k D Q L]),
  ([N J K Q,N K Q T],[k A A A,k D Q M]),
  ([N J K R,N K R S],[k A A A,k D Q O]),
  ([N J K R,N K R T],[k A A A,k D Q Q]),
  ([N J K S,N K S T],[k A A A,k D Q R]),
  ([N J L M],[k K F G,k A A E,k D Q S]),
  ([N J L O,N L O R],[k K F G,k D Q T]),
  ([N J L O,N L O S],[k K F G,k D R A]),
  ([N J L O,N L O T],[k K F G,k D R B]),
  ([N J L Q,N L Q R],[k K F G,k D R D]),
  ([N J L Q,N L Q T],[k K F G,k D R E]),
  ([N J L R,N L R S],[k K F G,k D R F]),
  ([N J O Q],[k K F Q,k A A K,k D R R]),
  ([N J O R,N O R S],[k K F Q,k D R S]),
  ([N J O R,N O R T],[k K F Q,k D R T])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N J O S,N O S T],[k K F Q,k D S A]),
  ([N I L M,N M O R],[k A A E,k D T D]),
  ([N I L M,N M O S],[k A A E,k D T E]),
  ([N I L M,N M O T],[k A A E,k D T F]),
  ([N L O Q],[k A A L,k A A K,k D T O]),
  ([N L O R,N O R S],[k A A L,k D T Q]),
  ([N L O R,N O R T],[k A A L,k D T R]),
  ([N L O S,N O S T],[k A A L,k D T S]),
  ([N M O Q],[k K F T,k A A K,k E A E]),
  ([N M O R,N O R S],[k K F T,k E A F]),
  ([N M O S,N O S T],[k K F T,k E A G]),
  ([N I O Q,N Q R S],[k A A K,k E A M]),
  ([N I O Q,N Q R T],[k A A K,k E A O]),
  ([N Q R S,N R S T],[k A A K,k E B K]),
  ([P A B F,P B F G],[k A A F,k K L K,k E B M]),
  ([P A B F,P B F J,P J K M],[k A A I,k E B O]),
  ([P A B F,P B F J,P J K Q],[k A A I,k E B Q]),
  ([P A B F,P B F J,P J K R],[k A A I,k E B R]),
  ([P A B F,P B F J,P J K S],[k A A I,k E B S]),
  ([P A B F,P B F J,P J K T],[k A A I,k E B T]),
  ([P A B F,P B F J,P F J L],[k K O G,k E D A]),
  ([P A B F,P B F L,P F L O],[k K Q E,k E E A]),
  ([P A B F,P B F M,P F M O],[k K Q J,k E E D]),
  ([P A B J,P B J L,P J L O],[k K Q E,k E E S]),
  ([P A B K,P B K L],[k K M E,k K Q E,k E E T]),
  ([P A B K,P B K M,P K M O],[k K Q J,k E F A]),
  ([P A F J,P J K M,P K M Q],[k A A I,k E G G]),
  ([P A F J,P J K M,P K M R],[k A A I,k E G I]),
  ([P A F J,P J K M,P K M S],[k A A I,k E G J]),
  ([P A F J,P J K M,P K M T],[k A A I,k E G K]),
  ([P A F K,P F K L],[k K M E,k K Q E,k E G M]),
  ([P A F K,P F K M,P K M O],[k K Q J,k E G O])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P E F I],[k A A G,k A A J,k K E M,k E I S]),
  ([P E F J],[k A A G,k A A J,k A A I,k E I T]),
  ([P E F K,P F K M],[k A A G,k A A J,k E J A]),
  ([P E F K,P F K Q],[k A A G,k A A J,k E J B]),
  ([P E F K,P F K R],[k A A G,k A A J,k E J D]),
  ([P E F K,P F K S],[k A A G,k A A J,k E J E]),
  ([P E F K,P F K T],[k A A G,k A A J,k E J F]),
  ([P E F L,P F L M],[k A A G,k A A J,k E J G]),
  ([P E F L,P F L Q],[k A A G,k A A J,k E J I]),
  ([P E F M,P F M Q],[k A A G,k A A J,k E J J]),
  ([P E F M,P F M R],[k A A G,k A A J,k E J K]),
  ([P E F M,P F M S],[k A A G,k A A J,k E J L]),
  ([P E F M,P F M T],[k A A G,k A A J,k E J M]),
  ([P E F O,P F O Q],[k A A G,k A A J,k E J O]),
  ([P E F Q,P F Q R],[k A A G,k A A J,k E J Q]),
  ([P E F Q,P F Q S],[k A A G,k A A J,k E J R]),
  ([P E F Q,P F Q T],[k A A G,k A A J,k E J S]),
  ([P E F R,P F R S],[k A A G,k A A J,k E J T]),
  ([P E F R,P F R T],[k A A G,k A A J,k E K A]),
  ([P E F S,P F S T],[k A A G,k A A J,k E K B]),
  ([P D E G,P E G I],[k A A G,k K L K,k E K D]),
  ([P D E G,P E G J,P G J M],[k A A G,k E K E]),
  ([P D E G,P E G K,P G K M],[k A A G,k E K F]),
  ([P D E G,P E G K,P G K Q],[k A A G,k E K G]),
  ([P D E G,P E G K,P G K R],[k A A G,k E K I]),
  ([P D E G,P E G K,P G K S],[k A A G,k E K J]),
  ([P D E G,P E G L,P G L M],[k A A G,k E K K]),
  ([P D E G,P E G L,P G L Q],[k A A G,k E K L]),
  ([P D E I,P I J Q],[k A A G,k K L A,k E K M]),
  ([P D E I,P E I L,P I L M],[k A A G,k E K O]),
  ([P D E I,P E I L,P I L Q],[k A A G,k E K Q]),
  ([P D E J,P E J K,P J K M],[k A A G,k E K R])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P D E J,P E J K,P J K Q],[k A A G,k E K S]),
  ([P D E J,P E J K,P J K R],[k A A G,k E K T]),
  ([P D E J,P E J K,P J K S],[k A A G,k E L A]),
  ([P D E J,P E J K,P J K T],[k A A G,k E L B]),
  ([P D E J,P E J L],[k A A G,k K O G,k E L D]),
  ([P D E J,P E J M,P J M Q],[k A A G,k E L E]),
  ([P D E J,P E J M,P J M R],[k A A G,k E L F]),
  ([P D E J,P E J O],[k A A G,k K O Q,k E L G]),
  ([P D E K,P E K M,P K M R],[k A A G,k E L I]),
  ([P D E K,P E K Q,P K Q S],[k A A G,k E L J]),
  ([P D E L,P E L M,P L M Q],[k A A G,k E L K]),
  ([P D F G],[k K D F,k A A F,k K L K,k E L L]),
  ([P D F J,P J K M],[k K D F,k A A I,k E L M]),
  ([P D F J,P J K Q],[k K D F,k A A I,k E L O]),
  ([P D F J,P J K R],[k K D F,k A A I,k E L Q]),
  ([P D F J,P J K S],[k K D F,k A A I,k E L R]),
  ([P D F J,P J K T],[k K D F,k A A I,k E L S]),
  ([P D F J,P F J L],[k K D F,k K O G,k E L T]),
  ([P D F J,P F J M,P J M Q],[k K D F,k E M A]),
  ([P D F J,P F J M,P J M R],[k K D F,k E M B]),
  ([P D F J,P F J M,P J M S],[k K D F,k E M D]),
  ([P D F J,P F J Q,P J Q R],[k K D F,k E M E]),
  ([P D F K,P F K O,P K O Q],[k K D F,k E M F]),
  ([P D F K,P F K Q,P K Q R],[k K D F,k E M G]),
  ([P D F K,P F K R,P K R S],[k K D F,k E M I]),
  ([P D F K,P F K S,P K S T],[k K D F,k E M J]),
  ([P D F L,P F L M,P L M Q],[k K D F,k E M K]),
  ([P D F L,P F L M,P L M R],[k K D F,k E M L]),
  ([P D F M,P F M Q,P M Q R],[k K D F,k E M M]),
  ([P D F M,P F M R,P M R S],[k K D F,k E M O]),
  ([P D F M,P F M S,P M S T],[k K D F,k E M Q]),
  ([P D F Q,P F Q R,P Q R S],[k K D F,k E M R])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P D F Q,P F Q R,P Q R T],[k K D F,k E M S]),
  ([P D F R,P F R S,P R S T],[k K D F,k E M T]),
  ([P B D J,P D J L,P L M S],[k K O G,k E O S]),
  ([P B D J,P D J L,P J L O],[k K Q E,k E O T]),
  ([P B D K,P D K L],[k K M E,k K Q E,k E Q A]),
  ([P B D K,P D K M,P K M O],[k K Q J,k E Q B]),
  ([P B E J,P E J L,P L M Q],[k K O G,k E R B]),
  ([P B E K,P E K M,P K M O],[k K Q J,k E R D]),
  ([P B F G,P G I L,P I L M],[k A A F,k E R I]),
  ([P B F G,P G I M,P I M Q],[k A A F,k E R J]),
  ([P B F G,P G I O,P I O Q],[k A A F,k E R K]),
  ([P B F J,P J K M,P K M Q],[k A A I,k E R Q]),
  ([P B F J,P J K M,P K M R],[k A A I,k E R R]),
  ([P B F J,P J K M,P K M S],[k A A I,k E R S]),
  ([P B F J,P J K M,P K M T],[k A A I,k E R T]),
  ([P B F J,P J K O,P K O Q],[k A A I,k E S A]),
  ([P B F J,P J K Q,P K Q R],[k A A I,k E S B]),
  ([P B F J,P J K Q,P K Q S],[k A A I,k E S D]),
  ([P B F J,P J K Q,P K Q T],[k A A I,k E S E]),
  ([P B F J,P J K R,P K R S],[k A A I,k E S F]),
  ([P B F J,P J K S,P K S T],[k A A I,k E S G]),
  ([P B F J,P F J L,P L M Q],[k K O G,k E S I]),
  ([P B F J,P F J L,P L M R],[k K O G,k E S J]),
  ([P B F J,P F J L,P L M S],[k K O G,k E S K]),
  ([P B F J,P F J L,P J L O],[k K Q E,k E S L]),
  ([P B F J,P F J M,P J M O],[k K Q J,k E S Q]),
  ([P B F K,P F K L],[k K M E,k K Q E,k E T E]),
  ([P B F K,P F K M,P K M O],[k K Q J,k E T F]),
  ([P B K L,P L M Q,P M Q R],[k K M D,k F A F]),
  ([P B K L,P L O R,P O R S],[k K M E,k F A G]),
  ([P B K L,P L Q R,P Q R S],[k K M F,k F A I]),
  ([P B K L,P L R S,P R S T],[k K M G,k F A J])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P D J L,P L M R,P M R S],[k K O G,k F A S]),
  ([P D K L,P L O R,P O R S],[k K M E,k F A T]),
  ([P D K L,P L Q R,P Q R S],[k K M F,k F B A]),
  ([P G I K,P I K M,P K M Q],[k A A F,k F B F]),
  ([P G I K,P I K M,P K M R],[k A A F,k F B G]),
  ([P G I K,P I K M,P K M S],[k A A F,k F B I]),
  ([P G I K,P I K M,P K M T],[k A A F,k F B J]),
  ([P G I K,P I K Q,P K Q R],[k A A F,k F B K]),
  ([P G I K,P I K Q,P K Q S],[k A A F,k F B L]),
  ([P G I K,P I K Q,P K Q T],[k A A F,k F B M]),
  ([P G I K,P I K R,P K R S],[k A A F,k F B O]),
  ([P G I L,P I L M,P L M Q],[k A A F,k F B Q]),
  ([P G I L,P I L M,P L M R],[k A A F,k F B R]),
  ([P G I L,P I L M,P L M S],[k A A F,k F B S]),
  ([P G I M,P I M Q,P M Q R],[k A A F,k F B T]),
  ([P G I M,P I M Q,P M Q S],[k A A F,k F D A]),
  ([P G I M,P I M R,P M R S],[k A A F,k F D B]),
  ([P G I M,P I M R,P M R T],[k A A F,k F D D]),
  ([P G I O,P I O Q,P O Q T],[k A A F,k F D E]),
  ([P G I O,P I O R,P O R S],[k A A F,k F D F]),
  ([P G I O,P I O S,P O S T],[k A A F,k F D G]),
  ([P G I Q,P I Q S,P Q S T],[k A A F,k F D I]),
  ([P F G J,P G J L,P L M Q],[k K O G,k F E D]),
  ([P F G J,P G J L,P L M R],[k K O G,k F E E]),
  ([P F G J,P G J L,P J L O],[k K Q E,k F E F]),
  ([P F G J,P G J M,P J M O],[k K Q J,k F E J]),
  ([P F G J,P G J O,P O Q S],[k K O Q,k F E O]),
  ([P F G K,P G K L],[k K M E,k K Q E,k F E S]),
  ([P F G K,P G K M,P K M O],[k K Q J,k F E T]),
  ([P F G L,P G L O,P O Q S],[k K Q E,k F F L]),
  ([P I K L],[k K E L,k K M E,k K Q E,k F G D]),
  ([P I K M,P K M Q,P M Q S],[k K E L,k F G E])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P I K M,P K M R,P M R S],[k K E L,k F G F]),
  ([P I K Q,P K Q R,P Q R S],[k K E L,k F G G]),
  ([P J K M,P K M O],[k A A I,k K Q J,k F G O]),
  ([P J K M,P K M Q,P M Q R],[k A A I,k F G Q]),
  ([P J K M,P K M Q,P M Q S],[k A A I,k F G R]),
  ([P J K M,P K M Q,P M Q T],[k A A I,k F G S]),
  ([P J K M,P K M R,P M R S],[k A A I,k F G T]),
  ([P J K M,P K M S,P M S T],[k A A I,k F I A]),
  ([P J K O,P K O Q,P O Q S],[k A A I,k F I B]),
  ([P J K O,P K O Q,P O Q T],[k A A I,k F I D]),
  ([P J K O,P K O R,P O R S],[k A A I,k F I E]),
  ([P J K O,P K O S,P O S T],[k A A I,k F I F]),
  ([P J K Q,P K Q R,P Q R S],[k A A I,k F I G]),
  ([P J K Q,P K Q R,P Q R T],[k A A I,k F I I]),
  ([P J K Q,P K Q S,P Q S T],[k A A I,k F I J]),
  ([P J K R,P K R S,P R S T],[k A A I,k F I K]),
  ([P F J L,P L M Q,P M Q R],[k K O G,k F I L]),
  ([P F J L,P L M Q,P M Q S],[k K O G,k F I M]),
  ([P F J L,P L M Q,P M Q T],[k K O G,k F I O]),
  ([P F J L,P L M R,P M R S],[k K O G,k F I Q]),
  ([P F J L,P L M S,P M S T],[k K O G,k F I R]),
  ([P F J L,P J L O,P O Q S],[k K Q E,k F I S]),
  ([P F K L,P L M Q,P M Q T],[k K M D,k F J K]),
  ([P F K L,P O Q S],[k K M E,k K Q E,k F J L]),
  ([P F K L,P L O R,P O R S],[k K M E,k F J M]),
  ([P F K L,P L Q R,P Q R S],[k K M F,k F J O]),
  ([P F K L,P L Q R,P Q R T],[k K M F,k F J Q]),
  ([P F K L,P L Q S,P Q S T],[k K M F,k F J R]),
  ([P F K L,P L R S,P R S T],[k K M G,k F J S]),
  ([P L M Q,P M Q R,P Q R S],[k K O G,k F K L]),
  ([P L O R,P O R S,P R S T],[k K M E,k F K Q]),
  ([P L Q R,P Q R S,P R S T],[k K M F,k F K R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N B D J,P A G I],[k A A D,k K L K,k F L D]),
  ([N A B E,N B E J,P A D I],[k K K E,k F L F]),
  ([N A B E,N B E J,P A G I],[k K L K,k F L G]),
  ([N A B F,N B F J,P A D I],[k K K E,k F L K]),
  ([N A B F,N B F J,P A G I],[k K L K,k F L L]),
  ([N A D E,N D E J,P A G I],[k K L K,k F L O]),
  ([N A D F,N D F J,P A G I],[k K L K,k F L R]),
  ([N A E G,N E G J,P A B I],[k K J K,k F L S]),
  ([N A J K,P A G I,P G I L],[k A A B,k F O G]),
  ([N A B F,N B F M,P I J M],[k K J D,k F O M]),
  ([N B E G,N E G J,P B D I],[k K K E,k F Q D]),
  ([N B F J,N F J L,P D E L],[k A A G,k F Q K]),
  ([N B F J,N F J L,P D F L],[k K D F,k F Q L]),
  ([N B F K,N F K L,P D E L],[k A A G,k F Q R]),
  ([N B G J,N G J L,P D E L],[k A A G,k F R D]),
  ([N B G K,N G K L,P D E L],[k A A G,k F R F]),
  ([N B J K,P B D G,P D G L],[k A A B,k F R I]),
  ([N B J K,P B D I,P D I L],[k A A B,k F R J]),
  ([N B J K,P B F J,P F J L],[k A A B,k F R K]),
  ([N B F K,N F K M,P D E M],[k A A G,k F R Q]),
  ([N D E G,N E G J,P D G I],[k K L K,k F S M]),
  ([N D J K,P D G I,P G I L],[k A A B,k F T E]),
  ([N D E G,N E G M,P I J M],[k K K E,k F T F]),
  ([N D E G,N E G M,P D J L],[k K O G,k F T I]),
  ([N D G J,N G J Q,P D L O],[k K Q E,k G B B]),
  ([N F J L,P E G I,P G I L],[k K S A,k G D T]),
  ([N E J K,P E G I,P G I L],[k A A B,k G E D]),
  ([N F J M,P E G I,P G I M],[k K S A,k G E E]),
  ([N F J M,P E G L,P G L M],[k K S A,k G E F]),
  ([N F J M,P E I L,P I L M],[k K S A,k G E G]),
  ([N F J M,P E J L],[k K S A,k K O G,k G E I]),
  ([N E F K,N F K M,P E J L],[k K O G,k G E O])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E G K,N G K M,P E J L],[k K O G,k G E S]),
  ([N E G I,N G I O,P E K L],[k K M E,k G F G]),
  ([N F J Q,P E G I,P G I Q],[k K S A,k G F J]),
  ([N F J Q,P E G L,P G L Q],[k K S A,k G F K]),
  ([N F J Q,P E G O,P G O Q],[k K S A,k G F L]),
  ([N F J Q,P E I L,P I L Q],[k K S A,k G F M]),
  ([N F J Q,P E I O,P I O Q],[k K S A,k G F O]),
  ([N F J Q,P E L M,P L M Q],[k K S A,k G F Q]),
  ([N E F K,N F K Q,P E L O],[k K Q E,k G G G]),
  ([N E F M,N F M Q,P E L O],[k K Q E,k G G S]),
  ([N E G K,N G K Q,P E L O],[k K Q E,k G I I]),
  ([N E G M,N G M Q,P E L O],[k K Q E,k G I Q]),
  ([N E J K,N J K Q,P E L O],[k K Q E,k G J A]),
  ([N F K M,N K M O,P G I O],[k A A F,k G M E]),
  ([N F L M,P G I O],[k A A E,k A A F,k G M F]),
  ([N F J L,N J L Q,P G I Q],[k A A F,k G M G]),
  ([N F K M,N K M Q,P G I Q],[k A A F,k G M I]),
  ([N F K M,N K M R,P G I R],[k A A F,k G M O]),
  ([N F M O,N M O R,P G I R],[k A A F,k G M R]),
  ([N F M Q,N M Q R,P G I R],[k A A F,k G M S]),
  ([N F M O,N M O S,P G I S],[k A A F,k G O D]),
  ([N F M Q,N M Q S,P G I S],[k A A F,k G O E]),
  ([N F Q R,N Q R S,P G I S],[k A A F,k G O F]),
  ([N F Q R,N Q R S,P F K L],[k K M I,k G O G]),
  ([N F Q R,N Q R T,P F K L],[k K M J,k G O J]),
  ([N F Q S,N Q S T,P G I T],[k A A F,k G O O]),
  ([N F Q S,N Q S T,P F K L],[k K M J,k G O Q]),
  ([N F R S,N R S T,P F K L],[k K M J,k G O R]),
  ([N G J K,N J K Q,P G L O],[k K Q E,k G Q G]),
  ([N G J M,N J M Q,P G L O],[k K Q E,k G Q L]),
  ([N G K M,N K M Q,P G J O],[k K O Q,k G Q R]),
  ([N G K M,N K M Q,P G L O],[k K Q E,k G Q S])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N J K Q,P I K M,P K M Q],[k A A A,k G T B]),
  ([N J K Q,P I L M,P L M Q],[k A A A,k G T D]),
  ([N J K R,P I L M,P L M R],[k A A A,k G T E]),
  ([N J K S,P I O Q,P O Q S],[k A A A,k G T G]),
  ([N J K S,P I O R,P O R S],[k A A A,k G T I]),
  ([N J K S,P I Q R,P Q R S],[k A A A,k G T J]),
  ([N J L S,P I O R,P O R S],[k K F G,k G T K]),
  ([N J M Q,N M Q R,P L M R],[k K O G,k I A A]),
  ([N K M Q,N M Q R,P L O R],[k K M E,k I A I]),
  ([N K M O,N M O S,P L R S],[k K M G,k I A J]),
  ([N K M Q,N M Q S,P L O S],[k K M E,k I A K]),
  ([N K M Q,N M Q S,P L R S],[k K M G,k I A L]),
  ([N K M R,N M R S,P L O S],[k K M E,k I A Q]),
  ([N K Q R,N Q R S,P L O S],[k K M E,k I A R]),
  ([N K M Q,N M Q T,P L O T],[k K M E,k I B A]),
  ([N K M R,N M R T,P L O T],[k K M E,k I B G]),
  ([N K M S,N M S T,P L O T],[k K M E,k I B I]),
  ([N K Q R,N Q R T,P L O T],[k K M E,k I B K]),
  ([N K Q R,N Q R T,P L S T],[k K M I,k I B L]),
  ([N K Q S,N Q S T,P L O T],[k K M E,k I B Q]),
  ([N K R S,N R S T,P L O T],[k K M E,k I D A]),
  ([N M O S,P L O R,P O R S],[k A A E,k I D D]),
  ([N A B J,P A D E,P D E I],[k K L A,k I D T]),
  ([N A B J,P A E G,P E G I],[k K L K,k I E A]),
  ([N A F J,P A D E,P D E I],[k K L A,k I E D]),
  ([N A B K,P A B F,P B F J],[k A A I,k I E E]),
  ([N A B K,P A D E,P E F K],[k A A J,k I E F]),
  ([N A B K,P A D F,P D F J],[k A A I,k I E G]),
  ([N A B M,P A D E,P E F M],[k A A J,k I E R]),
  ([N A B M,P A F J,P J K M],[k A A I,k I F D]),
  ([N A F M,P A D E,P E F M],[k A A J,k I F J]),
  ([N A G M,P A F J,P J K M],[k A A I,k I F R])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N A B Q,P A D E,P E F Q],[k A A J,k I G A]),
  ([N A B Q,P A F J,P J K Q],[k A A I,k I G B]),
  ([N A M Q,P A D E,P E F Q],[k A A J,k I G Q]),
  ([N B F J,P D E G,P E G J],[k A A G,k I G R]),
  ([N B F J,P D E I],[k A A G,k K L A,k I G S]),
  ([N B F J,P B D G,P D G I],[k K L K,k I G T]),
  ([N B F J,P B E G,P E G I],[k K L K,k I I A]),
  ([N B F J,P B F G],[k A A F,k K L K,k I I B]),
  ([N B F K,P E F K],[k A A G,k A A J,k I I D]),
  ([N B F K,P D E G,P E G K],[k A A G,k I I E]),
  ([N B F K,P D E J,P E J K],[k A A G,k I I F]),
  ([N B F K,P D F J],[k K D F,k A A I,k I I G]),
  ([N B F L,P D E G,P E G L],[k A A G,k I I L]),
  ([N B F L,P D E I,P E I L],[k A A G,k I I M]),
  ([N B J L,P B F G,P G I L],[k A A F,k I I O]),
  ([N B K L,P E F L],[k A A G,k A A J,k I I Q]),
  ([N B K L,P D E G,P E G L],[k A A G,k I I R]),
  ([N B K L,P D E I,P E I L],[k A A G,k I I S]),
  ([N B K L,P B F G,P G I L],[k A A F,k I I T]),
  ([N B F M,P E F M],[k A A G,k A A J,k I J A]),
  ([N B F M,P D E G,P E G M],[k A A G,k I J B]),
  ([N B F M,P D E J,P E J M],[k A A G,k I J D]),
  ([N B F M,P D E K,P E K M],[k A A G,k I J E]),
  ([N B F M,P D E L,P E L M],[k A A G,k I J F]),
  ([N B F M,P B D I,P I J M],[k K K E,k I J K]),
  ([N B F M,P B D J,P D J L],[k K O G,k I J O]),
  ([N B F M,P B E J,P E J L],[k K O G,k I J T]),
  ([N B F M,P B F J,P F J L],[k K O G,k I K A]),
  ([N B F M,P B G I,P I J M],[k K L K,k I K B]),
  ([N B F M,P B G J,P G J L],[k K O G,k I K F]),
  ([N B K M,P E F M],[k A A G,k A A J,k I K G]),
  ([N B K M,P D E J,P E J M],[k A A G,k I K I])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N B K M,P D F J,P F J M],[k K D F,k I K J]),
  ([N B K M,P D F L,P F L M],[k K D F,k I K K]),
  ([N B K M,P B D J,P D J L],[k K O G,k I K M]),
  ([N B K M,P B E J,P E J L],[k K O G,k I K Q]),
  ([N B K M,P B F G,P G I M],[k A A F,k I K R]),
  ([N B K M,P B F J,P F J L],[k K O G,k I K T]),
  ([N B K M,P B G J,P G J L],[k K O G,k I L A]),
  ([N B F Q,P E F Q],[k A A G,k A A J,k I L B]),
  ([N B F Q,P D E G,P E G Q],[k A A G,k I L D]),
  ([N B F Q,P D E J,P E J Q],[k A A G,k I L E]),
  ([N B F Q,P D E K,P E K Q],[k A A G,k I L F]),
  ([N B F Q,P D E O,P E O Q],[k A A G,k I L G]),
  ([N B F Q,P D F M,P F M Q],[k K D F,k I L I]),
  ([N B F Q,P B E L,P E L O],[k K Q E,k I M F]),
  ([N B F Q,P B F J,P J K Q],[k A A I,k I M G]),
  ([N B F Q,P B J L,P L M Q],[k K O G,k I M Q]),
  ([N B F Q,P B J L,P J L O],[k K Q E,k I M R]),
  ([N B K Q,P E F Q],[k A A G,k A A J,k I M S]),
  ([N B K Q,P D E J,P E J Q],[k A A G,k I M T]),
  ([N B K Q,P D F M,P F M Q],[k K D F,k I O A]),
  ([N B K Q,P B F J,P J K Q],[k A A I,k I O E]),
  ([N B K Q,P B F L,P F L O],[k K Q E,k I O J]),
  ([N B K Q,P B K L],[k K M E,k K Q E,k I O K]),
  ([N B M Q,P E F Q],[k A A G,k A A J,k I O L]),
  ([N B M Q,P B E L,P E L O],[k K Q E,k I O R]),
  ([N B M Q,P B F J,P J K Q],[k A A I,k I O T]),
  ([N B M Q,P B F L,P F L O],[k K Q E,k I Q B]),
  ([N B M Q,P B K L],[k K M E,k K Q E,k I Q D]),
  ([N B F R,P D E J,P E J R],[k A A G,k I Q E]),
  ([N B M R,P B F G,P G I R],[k A A F,k I R G]),
  ([N B M R,P B F J,P J K R],[k A A I,k I R J]),
  ([N B M R,P B K L,P L O R],[k K M E,k I R M])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N B Q R,P B F G,P G I R],[k A A F,k I R Q]),
  ([N D F Q,P D J L,P L M Q],[k K O G,k I S G]),
  ([N D F Q,P D K L],[k K M E,k K Q E,k I S I]),
  ([N D M Q,P D K L],[k K M E,k K Q E,k I S K]),
  ([N D F R,P E F Q,P F Q R],[k A A J,k I S L]),
  ([N D F R,P D J L,P L M R],[k K O G,k I S M]),
  ([N E F M,P E G I,P I J M],[k K L K,k I S T]),
  ([N E F M,P E G J,P G J L],[k K O G,k I T E]),
  ([N E F Q,P E G J,P G J O],[k K O Q,k I T R]),
  ([N E F Q,P E G L,P G L O],[k K Q E,k J A B]),
  ([N E F Q,P E J L,P L M Q],[k K O G,k J A G]),
  ([N E F Q,P E J L,P J L O],[k K Q E,k J A I]),
  ([N E F Q,P E J M,P J M O],[k K Q J,k J A J]),
  ([N E F Q,P E K L],[k K M E,k K Q E,k J A K]),
  ([N E F Q,P E K M,P K M O],[k K Q J,k J A L]),
  ([N E K Q,P E J L,P L M Q],[k K O G,k J A Q]),
  ([N E K Q,P E J L,P J L O],[k K Q E,k J A R]),
  ([N E F R,P E J L,P L M R],[k K O G,k J B S]),
  ([N E F R,P E K L,P L O R],[k K M E,k J D B]),
  ([N E F S,P E K L,P L O S],[k K M E,k J E M]),
  ([N E F S,P E L O,P O Q S],[k K Q E,k J E S]),
  ([N F J M,P G I L,P I L M],[k A A F,k J F B]),
  ([N F K M,P I J M],[k A A F,k K L K,k J F D]),
  ([N F K M,P G I L,P I L M],[k A A F,k J F E]),
  ([N F K M,P F G J,P G J L],[k K O G,k J F F]),
  ([N F J Q,P G I L,P I L Q],[k A A F,k J F G]),
  ([N F J Q,P G I M,P I M Q],[k A A F,k J F I]),
  ([N F J Q,P G I O,P I O Q],[k A A F,k J F J]),
  ([N F J Q,P F G L,P G L O],[k K Q E,k J F K]),
  ([N F J Q,P J K M,P K M Q],[k A A I,k J F M]),
  ([N F J Q,P J K O,P K O Q],[k A A I,k J F O]),
  ([N F K Q,P I J Q],[k A A F,k K L K,k J F Q])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F K Q,P G I L,P I L Q],[k A A F,k J F R]),
  ([N F K Q,P G I M,P I M Q],[k A A F,k J F S]),
  ([N F K Q,P G I O,P I O Q],[k A A F,k J F T]),
  ([N F K Q,P F G L,P G L O],[k K Q E,k J G B]),
  ([N F K Q,P J K M,P K M Q],[k A A I,k J G E]),
  ([N F K Q,P J K O,P K O Q],[k A A I,k J G F]),
  ([N F K Q,P F J L,P L M Q],[k K O G,k J G G]),
  ([N F K Q,P F J L,P J L O],[k K Q E,k J G I]),
  ([N F K Q,P F J M,P J M O],[k K Q J,k J G J]),
  ([N F K Q,P F K L],[k K M E,k K Q E,k J G K]),
  ([N F K Q,P F K M,P K M O],[k K Q J,k J G L]),
  ([N F M Q,P G I K,P I K Q],[k A A F,k J G M]),
  ([N F M Q,P G I L,P I L Q],[k A A F,k J G O]),
  ([N F M Q,P G I O,P I O Q],[k A A F,k J G Q]),
  ([N F M Q,P F G J,P G J O],[k K O Q,k J G T]),
  ([N F M Q,P F G L,P G L O],[k K Q E,k J I A]),
  ([N F M Q,P J K M,P K M Q],[k A A I,k J I B]),
  ([N F M Q,P J K O,P K O Q],[k A A I,k J I D]),
  ([N F M Q,P F J L,P L M Q],[k K O G,k J I E]),
  ([N F M Q,P F J L,P J L O],[k K Q E,k J I F]),
  ([N F M Q,P F J M,P J M O],[k K Q J,k J I G]),
  ([N F M Q,P F K L],[k K M E,k K Q E,k J I I]),
  ([N F M Q,P F K M,P K M O],[k K Q J,k J I J]),
  ([N F O Q,P J K O,P K O Q],[k A A I,k J I K]),
  ([N F J R,P G I O,P I O R],[k A A F,k J I L]),
  ([N F K R,P G I L,P I L R],[k A A F,k J I M]),
  ([N F K R,P G I O,P I O R],[k A A F,k J I O]),
  ([N F K R,P F J L,P L M R],[k K O G,k J I T]),
  ([N F M R,P G I K,P I K R],[k A A F,k J J D]),
  ([N F M R,P G I L,P I L R],[k A A F,k J J E]),
  ([N F M R,P G I O,P I O R],[k A A F,k J J F]),
  ([N F M R,P J K M,P K M R],[k A A I,k J J J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N F M R,P J K O,P K O R],[k A A I,k J J K]),
  ([N F M R,P J K Q,P K Q R],[k A A I,k J J L]),
  ([N F M R,P F K L,P L O R],[k K M E,k J J O]),
  ([N F Q R,P G I K,P I K R],[k A A F,k J J Q]),
  ([N F Q R,P G I L,P I L R],[k A A F,k J J R]),
  ([N F Q R,P G I O,P I O R],[k A A F,k J J S]),
  ([N F Q R,P J K M,P K M R],[k A A I,k J K G]),
  ([N F Q R,P J K O,P K O R],[k A A I,k J K I]),
  ([N F Q R,P J K Q,P K Q R],[k A A I,k J K J]),
  ([N F Q R,P F J L,P L M R],[k K O G,k J K K]),
  ([N F Q R,P F K L,P L O R],[k K M E,k J K M]),
  ([N F K S,P J K M,P K M S],[k A A I,k J L A]),
  ([N F K S,P F J L,P L M S],[k K O G,k J L B]),
  ([N F K S,P F J O,P O Q S],[k K O Q,k J L I]),
  ([N F M S,P J K M,P K M S],[k A A I,k J L T]),
  ([N F M S,P J K Q,P K Q S],[k A A I,k J M A]),
  ([N F M S,P J K R,P K R S],[k A A I,k J M B]),
  ([N F Q S,P J K M,P K M S],[k A A I,k J M K]),
  ([N F Q S,P J K O,P K O S],[k A A I,k J M L]),
  ([N F Q S,P J K Q,P K Q S],[k A A I,k J M M]),
  ([N F Q S,P J K R,P K R S],[k A A I,k J M O]),
  ([N F Q S,P F J L,P L M S],[k K O G,k J M Q]),
  ([N F Q S,P F K L,P L R S],[k K M G,k J O A]),
  ([N F R S,P G I O,P I O S],[k A A F,k J O I]),
  ([N F R S,P J K O,P K O S],[k A A I,k J O M]),
  ([N F R S,P J K Q,P K Q S],[k A A I,k J O O]),
  ([N F R S,P J K R,P K R S],[k A A I,k J O Q]),
  ([N F R S,P F J L,P L M S],[k K O G,k J O R]),
  ([N F R S,P F K L,P L O S],[k K M E,k J Q A]),
  ([N F K T,P J K M,P K M T],[k A A I,k J Q D]),
  ([N F K T,P J K Q,P K Q T],[k A A I,k J Q E]),
  ([N F K T,P J K S,P K S T],[k A A I,k J Q F])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N F K T,P F J L,P L M T],[k K O G,k J Q G]),
  ([N F M T,P J K M,P K M T],[k A A I,k J Q S]),
  ([N F M T,P J K Q,P K Q T],[k A A I,k J Q T]),
  ([N F Q T,P J K M,P K M T],[k A A I,k J R D]),
  ([N F Q T,P J K O,P K O T],[k A A I,k J R E]),
  ([N F Q T,P J K Q,P K Q T],[k A A I,k J R F]),
  ([N F R T,P J K O,P K O T],[k A A I,k J S A]),
  ([N F S T,P J K M,P K M T],[k A A I,k J S Q]),
  ([N F S T,P J K O,P K O T],[k A A I,k J S R]),
  ([N F S T,P J K Q,P K Q T],[k A A I,k J S S]),
  ([N J K S,P L M R,P M R S],[k K O G,k J T I]),
  ([N J K S,P J L O,P O Q S],[k K Q E,k J T J]),
  ([N K M S,P O Q S],[k K M E,k K Q E,k K A G]),
  ([N K M S,P L O R,P O R S],[k K M E,k K A I]),
  ([N K M S,P L Q R,P Q R S],[k K M F,k K A J]),
  ([N K Q S,P L M Q,P M Q S],[k K M D,k K A K]),
  ([N K Q S,P L O R,P O R S],[k K M E,k K A L]),
  ([N K R S,P L M R,P M R S],[k K M D,k K A Q]),
  ([N K R S,P L Q R,P Q R S],[k K M F,k K A R]),
  ([N K M T,P O Q T],[k K M E,k K Q E,k K A S]),
  ([N K M T,P L Q R,P Q R T],[k K M F,k K A T]),
  ([N K M T,P L R S,P R S T],[k K M G,k K B A]),
  ([N K Q T,P L R S,P R S T],[k K M G,k K B E]),
  ([N K S T,P L Q R,P Q R T],[k K M F,k K B M]),
  ([N B E F],[k K D F,k K D E]),
  ([N F G K],[k K E L,k K E F]),
  ([N F G J],[k K E M,k K E E]),
  ([P I K O],[k K M E,k K F S]),
  ([N K O Q],[k K Q E,k K M F,k B J Q]),
  ([N F I L],[k K R T,k K K L]),
  ([N F I M],[k K R T,k K K M]),
  ([P G K L],[k M L K,k L G M])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N F G L],[k M L Q,k K E G]),
  ([N F G M],[k M L R,k K E I]),
  ([N M O T,P L M Q],[k K G O,k K Q D,k B M E,k L F M,k K L Q]),
  ([N K R S,P B D G,N E G I,P F Q R,N M R S,N Q S T,N R S T],[k M L L,k M L S,k K Q Q,k B A I,k B A F,k K T A,k K S R,k B O D,k E B I,k M M B,k E B B,k E B D,k I D B,k B L K,k K M K,k D M T,k L D M,k F D J,k J A E,k K K S,k K J Q,k L S D,k B S T,k D B R,k F L I,k J B E,k E E L,k D E Q,k I L K]),
  ([P J K R,P K R S,P I L Q,P F Q R,P G I L,P M O T,P K M Q,P K M R,N Q R T,P Q R S],[k M L L,k M L S,k L B S,k I S E,k K G T,k B A I,k B A F,k K T A,k K S R,k I T J,k L E D,k F D T,k K K S,k G Q B,k L S D,k L I O,k B S T,k D B R,k D M S,k I B M,k J B E,k K M K,k D E Q,k J A E,k I L K,k K J Q,k E E L,k F L I]),
  ([N L R S,N L O T,N M R S,N Q R T,N Q S T,N R S T],[k L G R,k M L L,k K L Q,k B B B,k K K J,k K Q Q,k B O D,k E B I,k M M B,k E B B,k E B D,k E A D,k B M M,k M I E,k E A B,k K S R,k L B S,k M E T,k I T J,k I S E,k K G T,k M M D,k M M E,k K O E,k G R A,k B L M,k L F K,k B L Q,k K F K,k E T K,k D S D,k I I J,k F E Q,k G A S]),
  ([P G J K,P F K R,P I L Q,P K R S,P G I L,P D I L,N M Q S,N Q R T,N Q S T,P Q R S],[k L G R,k M L L,k M E T,k B B B,k E B I,k M M B,k E B B,k F D J,k F D T,k K M K,k K O E,k I B R,k I B M,k G O L,k L F J,k E T K,k L B S,k K F K,k I S E,k D S D,k K G T,k F E Q,k I I J,k G A S]),
  ([P I L Q,P K R S,P G I L,P E I L,P D I L,N M Q S,P K M R,P I M R,N Q R T,N Q S T,P Q R S],[k E B I,k M M B,k E B B,k K T R,k M E T,k K J O,k K S D,k G J M,k M M G,k G Q B,k L I O,k B L Q,k I B M,k B L M,k K M K,k K O E,k M I G,k M M E]),
  ([N L O T,N M R S,N Q R T,N Q S T,N R S T],[k M L L,k K O G,k K M I,k L G R,k M L T,k K Q Q,k B O D,k E A S,k B J B,k E A K,k E B J,k L G I,k E B D,k E A L,k K G S,k B M L,k K K J,k K L F,k K L Q,k M M F,k B K B,k M M I,k B F F,k E A A,k D S T,k L E R,k F F O,k F J A,k J T L,k L I O,k L T A,k D F K,k L L K,k A K B,k K K R,k A I F,k G Q D,k K G T,k E O F]),
  ([N M R S,N Q R T,N Q S T,N R S T],[k M L L,k K O G,k M L T,k K Q Q,k E A L,k E B D,k E B J,k B O D,k L G I,k E A K,k E A S,k E B I,k B J B,k M M J,k L R E,k L R A,k L I O,k L Q A,k K K F,k K L B,k K L L,k M M I,k E A A,k L E R,k F F O,k F J A,k J T L,k L T A,k B E D,k L L K,k K K B,k K K R,k A I F,k A K B,k G Q D,k K G T,k E O F]),
  ([N M Q S,P G J K,N G J L,P L Q R,N I L Q,P G I L,N Q S T,P Q R S],[k M L T,k K O G,k L E R,k L S S,k K K O,k F F O,k D L F,k E A K,k E A S,k E B I,k A T I,k B F R,k B J B,k B E D,k E T R,k K L B,k F J A,k J T L,k K K B,k L S Q,k L L K,k A K B,k A I F,k E O F,k K G T]),
  ([P D G I,N D E I,N D K M,N F K L,P K R S,P G I L,N M R T],[k A I F,k F T B,k I S B,k L L K,k L B J,k D T L,k M G M]),
  ([N D G I,P M Q S,P G J K,P K M Q,P G I L,N M R T,P M R S,N Q R T,P Q R S],[k M L T,k K G T,k K J T,k L F S,k E A J,k F K B,k M E I,k D T L,k L E T,k M K L,k F F K,k E O F,k K K B,k A J T]),
  ([P D G I,N D K M,N F K L,N B K L,P K R S,P G I L,N M R T],[k I S B,k M M M,k K L B,k L T A]),
  ([N G J K,N J K M,N J K Q,N B K L,P G I L,N M R T,P M R S,P I O Q],[k M L T,k G Q E,k G Q A,k D T L,k L J D,k F F K,k L L K,k K K T,k D B F,k L S T]),
  ([N I L Q,P K R S,P G I L,N M R T,P M R S,N Q R T,N Q S T,P Q R S],[k L G R,k K O G,k M L L,k B B B,k K Q O,k B F F,k E A B,k E A A,k D S T,k B M M,k L E R,k L F B,k M K R,k L J K,k L I O,k K I I,k L F F,k K F I,k D S M,k D R O,k L I G,k E Q D,k B J F,k K M L,k F E I,k M M Q,k M M R,k M M L,k M M O]),
  ([P K Q R,P K M Q,P I L Q,P G I L,N M R T,P M R S,N Q R T,N Q S T,P Q R S],[k M L L,k M E T,k L I A,k L I O,k E T K,k A S S,k J O E,k K F K,k G Q B,k A S R,k K S S,k D S D,k L B S,k I T J,k F E Q,k I S E,k K K R,k K G T,k M M O,k L F T,k I I J,k E A K,k D G J,k G A T]),
  ([P K M Q,P I L Q,P G I L,N M R T,P M R S,N Q R T,N Q S T,P Q R S],[k L G R,k B B B,k L F D,k D S M,k L I G,k K M K,k M M T,k I B M,k B K K,k M M B,k E B G]),
  ([P K R S,P G I L,P Q R S,N M R T,P M R S,N Q R T,N Q S T],[k M L L,k K M F,k M M S,k M F O,k K S K,k D J J,k L B Q,k M O A,k K M L,k E B A,k B J O,k K E R,k L I G,k E T S,k B G A,k F J E,k B L F,k I S A,k G Q J,k B L E,k K G T,k I J G,k K O E,k K K A,k F D T]),
  ([P G I L,N M R T,N Q R T,N Q S T,N R S T],[k L G R,k M L L,k M M A,k M M K,k K Q Q,k B B B,k M O B,k D T B,k L R E,k M L A,k M L B,k B L D,k M G O,k K L F,k K O K,k D T L,k E A A,k K M O,k K S L,k L B Q,k L G J,k L F M,k M E F,k I S A,k M F O,k E B G,k F J E,k K G T,k F F R,k E T S,k G Q J,k G I K,k I J G,k L T E,k K K A,k D B L,k I T D]),
  ([N M R T,N Q R T,N Q S T,N R S T],[k M L Q,k M M K,k K Q Q,k M O D,k K F D,k K K Q,k K L L,k K L Q,k K F B,k K T E,k F G J,k L R A,k L Q S,k D B S,k D O F,k L I O,k L G T,k L I G,k L L O,k L Q A,k K F I,k K M L,k E B G,k D R O,k F K B,k J L G,k G E L,k K S F]),
  ([P F J Q,N F K M,P J Q R,P I L M,P Q R S],[k J L J,k E T B,k K S F,k L S E,k G E M,k K J M]),
  ([P F J M,N B F I,N A K M,N F K M,P J M S,N G I L,N Q R T,P Q R S],[k K K Q,k K T E,k K M B,k K L L,k K L Q,k L R A,k L I A,k K F K,k D S D,k M O F,k L M E,k B T B,k K J S,k A R J,k L B E,k G A J,k G A K,k D M E,k K I B,k L Q F,k L S F,k A Q S,k I F S,k K S F,k F L B,k G E M,k K J M]),
  ([N J K M,N G I L,N M S T,P M Q R,N Q R T,P Q R S],[k M L Q,k K S A,k K L Q,k L R A,k L I A,k K F K,k D S D,k K K Q,k K T E,k K L L,k K M B,k K F J,k K M L,k D R Q,k F K B,k F A L,k E I K,k I K S,k M O F,k L M E,k B T B,k M O G,k D I F,k L L Q,k J T O,k K J M,k L S E,k F L B,k K R B]),
  ([N G I L,N M S T,P M Q R,N Q R T,P Q R S],[k K M B,k K I T,k K J S,k K L Q,k L J T,k L R A,k L Q T,k L I O,k M O I,k E O M,k L D Q,k G B L,k L S F,k K I B]),
  ([P L O T,P J K M,N B F J,P G I L,N M S T,N Q R T,P Q R S],[k M L L,k K E R,k A Q J,k K S B,k K Q O,k L R A,k L Q T,k L I O,k F D L,k K K S,k G Q B,k G Q E,k L S D,k E A A,k D B F,k L J K,k G E A]),
  ([P B D G,N G J L,N I O T,P J K M,N B F J,P M Q R,P I O Q,P Q R S],[k M M A,k F F R,k L S E,k D D L,k G I L,k K E R,k F J E,k L S F,k D E G,k M F Q,k G Q K,k K S K,k E T S,k I J G,k L T E,k K K A,k D B L,k I T D]),
  ([P J K M,N B F J,N M S T,P M Q R,N Q R T,P Q R S],[k M L L,k M O J,k K G S,k B O T,k K Q G,k K Q O,k L A O,k M O K,k K G F,k B M L,k K O K,k B G L,k K O M,k L G J,k M O L,k K G T,k F S T,k F J A,k J K L,k E A A,k L B S,k I S E]),
  ([N F J L,P B D G,N G L Q,P D I L,N B F J,P I O Q],[k F Q O,k F Q M,k K I F,k G B E]),
  ([N D G I,P L Q R,P L M S,P D I L,N F K M,N B F J,P I O Q,P Q R S],[k M L L,k M L T,k F F O,k M E J,k K G T,k K J T,k M O O,k F J A,k M I O,k G Q I,k D K A,k K S F,k L S D,k G E J,k D B F]),
  ([N B F J,N M S T,P M Q R,N Q R T,P Q R S],[k K M D,k M O J,k L J Q,k K Q O,k L S E,k M O M,k K M L,k F K B,k M E I,k A R S,k K K F,k D T M,k B G A,k E A A,k M O Q,k A I F,k L L K,k G E A,k M I O,k K S F]),
  ([P I L Q,P B F K,P G I L,P M Q R,P Q R S],[k L J Q,k M F O,k B G A,k E T S,k M E I,k A G A])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N M S T,P M Q R,N Q R T,P Q R S],[k K S A,k K Q O,k M O J,k M O R,k K D M,k M O S,k K F R,k E A A,k D S D,k L E R,k M K R,k E T B,k L T B,k L D Q,k L M G,k M E M,k K M K,k K M L,k L E M,k F A L,k M E I,k M A F,k K L B,k D I B,k L L K,k L T A,k J T L,k D B F,k B T D,k K R B,k F L A]),
  ([P L Q R,P B F J,P M Q R,N Q R T,P Q R S],[k M O T,k M K R,k B L I,k L I I,k B L G,k K M L,k L E E,k F A L,k L Q F,k J T L,k M A F,k D M E,k L M S]),
  ([P B F J,P M Q R,N Q R T,N Q S T,P Q R S],[k K D M,k M Q A,k E A A,k D O G,k M O S,k K F D,k K K Q,k K L Q,k K F B,k K T E,k L R D,k D B S,k L E A,k L M D,k K F L,k E T B,k D S D]),
  ([N G I L,N L Q R,N B F J,P M Q R,N Q R T,P Q R S],[k L S E,k K J M,k E A A,k L M F,k L J Q,k B G A,k D O G,k M O T,k K I T,k K J S,k K L Q,k L J T,k L K E,k L S F,k L R A,k K I A,k L I A,k L I O,k G B K,k K F K,k D S D,k M O F,k J M E,k F K B,k E E K,k K M L,k I J M]),
  ([N L Q R,N B F J,P M Q T,N Q R T,P Q R S],[k M M A,k M L S,k M L L,k L S E,k K J M,k B O K,k M O T,k F F R,k L J Q,k E A A,k B G A,k G I K,k L L Q,k F J E,k M Q D,k M E I,k M F O,k G Q J,k F K B,k K S K,k E I D,k E T S,k L B O,k B A D,k K M L,k G Q M,k G J I,k I T B,k L T E,k I S A,k B A E,k D B R,k K G T,k K T D,k I F M,k I J Q,k I J G,k B R G,k K K A,k I F F,k I T D,k B T S,k L K I,k L G J,k K I M,k K O K,k F S I,k L R A,k J E Q]),
  ([N D G I,P G I L,N F K M,P L Q R,N B F J,N Q R T,P Q R S],[k M L T,k M L Q,k M L L,k M E I,k K K F,k M E J,k F G L,k K F R,k D S D,k L J K,k F F O,k K Q O,k K G T,k M O Q,k M O O,k G T M,k F J A,k D M E,k G Q I,k D K A,k L S D,k D B F,k G E A,k L M B,k K S F,k J L J]),
  ([P G I L,N D F L,N F K M,P K S T,P L Q R,N B F J,N Q R T,P Q R S],[k L J K,k K M B,k M Q F,k L S F,k F T B,k K I B,k L B K,k G A M,k J L M]),
  ([N Q R T,N Q S T,N R S T],[k M L Q,k K Q Q,k K M B,k M O E,k B O I,k B O K,k M O T,k M Q B,k M Q E,k L E R,k M K R,k F G L,k L S S,k B L I,k L I I,k K F R,k K K O,k B L G,k K M L,k D S D,k F K B,k F A L,k M A A,k M Q G,k K I T,k K J S,k K L L,k L J T,k L S F,k M O F,k A E G,k K I B,k G A K]),
  ([P K M Q,P D G O,P I O Q,P I L M,P M Q R,P K S T,P L Q R,P E I L,N Q S T,P Q R S],[k L E R,k L S S,k K K O,k F K B,k F A L,k G E M,k M A A,k K S F,k K S G,k J L M,k M J S,k G A M,k L Q D,k D O L]),
  ([N G I L,P M Q R,P L Q R,N B F J,P Q R T,N Q S T,P Q R S],[k M L I,k M L E,k M K R,k L S E,k K J M,k K F D,k K J S,k K L L,k K L T,k L S F,k K I B,k M Q J,k K M L,k L I I,k M K I,k I D I,k K T D,k J E A]),
  ([P J K M,P G I L,N G L Q,P K M S,P L Q R,N B F J,P Q R T],[k M L L,k L J L,k M L I,k M L E,k L I I,k M I M,k F D L,k M K I,k I D I,k K S F,k L B K,k K K S,k K T D,k G E A,k F T B,k L S D,k J E E,k K G T,k D B T,k B S T,k K J Q,k J D M,k F L I,k K K B,k E D S,k F Q S]),
  ([N E G J,P O Q S,N G J L,P K S T],[k M L L,k K K S,k D J T,k F E B,k M K M]),
  ([N F K S,P F G O,P O Q S,P B D G,N B F J],[k M I Q,k J K S,k F S B,k K K D]),
  ([P F K S,N J L O,P E G L,N D E G,P B D G,N F K M,N F K L,P K S T,N B F J],[k L S F,k K J T,k K S F,k G E J,k L L S,k G E L,k B S T,k D D O,k K K B,k F L I,k F Q S,k E D S]),
  ([N J L O,N D E G,P G I Q,P B D G,N B K M,N F K M,P M Q R,N F K L,P K S T,P L Q R,N B F J,N Q S T,P Q R S],[k M L L,k M L T,k K S A,k F F O,k D B T,k M E J,k L E R,k L S S,k K G K,k D E M,k D I E,k I K L,k F J E,k M Q Q,k J L M,k G G I,k D B F,k K E K,k G Q K,k M Q O,k E A Q]),
  ([N D E G,P G I Q,P B D G,P M Q R,P L Q R,N B F J,P Q R T,N Q S T,P Q R S],[k M L T,k K O Q,k M K R,k F F O,k M Q K,k M Q L,k K M L,k F A L,k F K B,k L J L,k M L I,k D B T,k M Q R,k B J G,k F J B,k J T L,k F Q M,k M J S,k K K B,k K S G,k G E L]),
  ([N E G J,N G J L,P K S T,P L Q R,P Q R S],[k M L L,k K K S,k D K A,k F E B,k J T L]),
  ([P B D G,N I Q R,P M Q R,P L Q R,N B F J,P Q R T,N Q S T,P Q R S],[k M L T,k M L L,k M L I,k M K R,k F F O,k M Q K,k M Q L,k K M L,k F K B,k M E J,k M Q T,k L S D,k L S F,k M Q S,k D E I]),
  ([N J K S,P M Q R,P L Q R,N B F J,P Q R T,N Q S T,P Q R S],[k M L T,k K Q E,k L E R,k L S S,k K K O,k M K R,k F F O,k M Q K,k M Q L,k K M L,k F A L,k M A A,k L J L,k M L I,k L Q F,k M R A,k K G T,k K I B,k F T B,k L B K,k J L M,k A T L,k G A M,k G A D,k D O L,k K L T,k L Q D]),
  ([P M Q R,P L Q R,N B F J,P Q R T,N Q S T,P Q R S],[k M L T,k M L L,k L J L,k F F O,k M L I,k M K R,k M Q K,k M Q L,k K M L,k F K B,k M E J,k M Q T,k L S D,k M R B,k K F A,k M J S,k A Q S,k K S G,k L B K,k G E A,k F T B,k D B G,k K G T,k M Q S]),
  ([P L Q R,N B F J,P Q R T,N Q S T,P Q R S],[k M L Q,k M L T,k K O G,k F G L,k F F O,k M R D,k B M I,k L Q I,k B M J,k B J B,k B F T,k B E D,k F J B,k J T T,k K L L,k K K B,k L A T,k F Q M,k F S T,k K G T]),
  ([P I L M,P L M R,P L M Q,P E I L],[k M L Q,k J K F,k J A D,k K S R]),
  ([N D E G,P J K S,N E F S,P I L Q,P K R S,P I M R,N B F Q,P B D G,P G I M,P D I M,P G I L,N G J L,P Q R S],[k M L S,k D B R,k D B L,k J D L,k J D G,k G D E,k G Q B,k I L K,k L I O,k G R T]),
  ([P D E G,N E F S,P I L Q,N B F K,P K R S,P L M R,P L M Q,P E L M,N B F J,N Q S T,P Q R S],[k K M F,k M L L,k M L K,k M M B,k B J O,k L S E,k K J M,k L S D,k L S K,k K K S,k G I B,k F D J,k F D T,k F F B,k K M K,k G K R,k K M T,k I B R,k J E F]),
  ([N F S T,P I M R,N B F Q,N E F Q,P F K Q,P B D G,P G I M,P F J Q,P F G Q,N G J L,P E I M,P Q R T],[k J S L,k J T F,k J T B,k G K L,k K M T,k G R G,k M A J,k I L J,k D B L,k K K A,k I T M]),
  ([P I L Q,N E F S,P J R S,P L O S,P K R S,P I M R,N B F Q,P L M R,P L M Q,N F J L,N B F J,N Q S T,P Q R S],[k M L T,k L K O,k A J F,k K I G,k A E G,k L S E,k K J M,k M R F,k K L L,k F S T,k K G T,k F Q M,k K K B,k J G A,k A G E,k J K B,k K S R,k J A A,k L L K,k K K R,k K K F,k F Q O,k K I E,k L K M,k K J R,k A O S,k M R I,k D B L,k D B S,k M R G,k J D J,k G S I,k G D B,k I I J]),
  ([P G J K,P K Q S,P J Q S,N E F S,N B F K,P I M Q,P K R S,P F K Q,P B D G,P D I M,P L M R,P L M Q,P E L M,N E J L,N G J L,P Q R T,P Q R S],[k M L L,k M L K,k F D T,k I I J,k F D R,k G K R,k G A T,k K M T,k L S L,k J D I,k F F B,k E I A,k B T E,k D B L,k G I G,k I E L]),
  ([P L M R,P L M Q,N F J L,N B F J,N Q S T,N R S T],[k K S A,k M L T,k L G R,k M L S,k L K M,k K J R,k L M I,k L K O,k A J F,k K I G,k A E G,k K Q Q,k M Q I,k M R E,k A L G,k D J D,k A Q A,k A L F,k B R R,k A O S,k L S E,k K J O,k K J M,k M R F,k K K F,k K L L,k K Q B,k F Q O,k B B B,k L L K,k F S T,k K I E,k K K R,k K G T,k F Q M,k K K B,k J K B,k F F K,k F F I,k J G A,k K S R,k E E M,k E A L,k I D Q,k M M D,k E A K,k A G E,k K Q I,k L F L,k K F M,k D S F,k M R J,k K T D,k M R K,k K F R,k B F F,k D S E,k D T A,k M R L,k K K S,k G Q F,k L S D,k L I O,k D B R,k G R T,k J D K]),
  ([N G J K,P G L M,P L O R,P M R T,N E F Q,N E F S,P L M Q,N B F J,N Q S T,P Q R S],[k K M F,k M L S,k J A A,k B J O,k K K S,k G Q F,k L S D,k L I O,k D B R,k D B S,k G S B,k I T S,k J D K,k G R R,k I B S]),
  ([P F S T,N L M R,P L M Q,N F J L,N B F J,N Q S T,P Q R S],[k M L T,k K M F,k L G R,k M L L,k M L K,k M M B,k B J O,k L K O,k A J F,k K I G,k A E G,k L K M,k K J R,k B R R,k A O S,k L S E,k K J M,k K T D,k B A M,k J E R,k K S T,k E A K,k J A D,k K K F,k K L L,k K Q A,k D T L,k F Q O,k B B B,k L L K,k F S T,k I D M,k K I E,k K K R,k K G T,k K Q G,k M F A,k F Q M,k K K B,k M R O,k F D J,k K M K,k I B R,k L F J,k E D O,k F D R,k K F K,k I I J,k K M T,k D S E,k G A T,k F F B,k J D I,k G I G,k D B L,k L S K]),
  ([N J K Q,N F S T,P L M Q,N F J L,N B F J,P Q R T],[k M L T,k L K O,k A J F,k K I G,k A E G,k K M T,k L Q A,k J T F,k K L L,k J G A,k F S T,k K K B,k K G T,k F Q M]),
  ([P G J K,P J K Q,P M O T,P K M Q,N Q S T],[k M L L,k F D J,k F D R,k K M K,k I B R])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N K Q S,P D G J,N F S T,N L M R,P J M Q,P L M Q,N D F J,N F J L,N Q S T,N R S T],[k M M B,k L R D,k I B R,k M K S,k K G F,k K L Q,k B G L,k K M K,k L F M,k F S T,k D E G,k K E R,k K Q A,k D T L,k K G T,k J T A,k I D M,k E O G,k G R F,k K Q G,k E A R,k M K T]),
  ([P L M Q,N F J L,N B F J,N Q S T,N R S T],[k K M F,k M L T,k L K O,k A J F,k K I G,k A E G,k L K M,k K J R,k K Q Q,k M Q I,k M R E,k K O L,k L S E,k K J M,k B J D,k B J O,k M M B,k L M I,k M R M,k M R Q,k J T B,k M R R,k M K K,k B L S,k K O F,k M R S,k K K A,k K K S,k L S D,k M R T,k M J D,k B I T,k K S S,k J A D,k K L L,k K Q A,k L L K,k F S T,k D B F,k K G T,k F Q M,k E O I,k K K B,k G R I,k F F I,k J A A,k E A R,k I D M,k D B S,k K Q G,k F F M]),
  ([N I L M,N D E G,N F S T,N L M Q,N F J L,N L Q R,N B F J,P Q R T,N Q S T],[k M L T,k L K O,k A J F,k K I G,k A E G,k K L L,k D T G,k L L K,k F S T,k J T G,k D B F,k K G T,k M F S,k K E K,k M F Q,k F Q M,k D B S,k A K K,k E A Q,k D F J,k K K D,k J L S,k G G K,k K S M]),
  ([P E G L,N E F Q,N K M Q,N E F K,P G L Q,N D G L,P K Q S,N F S T,P Q R T],[k M D K,k G F S,k D F F,k J T F,k L Q J,k K M T,k J T G,k M I S,k G G K,k K S M]),
  ([P B D G,P K Q S,P I L M,N G J K,N F S T,P M Q S,N F J L,N L Q R,N B F J,P Q R T,N Q S T],[k M L S,k L G R,k M L O,k M L T,k L S E,k K J M,k L L Q,k K K S,k L S D,k D B R,k K K A,k B R R,k L S F,k F Q M,k D E B,k K J S,k D F J,k L F J,k L L K,k M E I,k G Q A,k K F K,k D B K,k K S B,k L I E,k D S E,k L O K,k E O I,k K S S,k I T T,k M S D,k D B S,k M E O,k M F S,k L O S,k J T B,k E E F,k I J I,k G R K,k I J G,k D E R,k K Q G,k L O Q,k I B B,k J S T]),
  ([N M Q R,P G L M,P M O T,P L O R,P E G L,P F J M,N F S T,P M Q S,P J L O],[k I A B,k L Q J,k J L F,k L I E,k K S F,k K M K,k G E L,k J T D]),
  ([P M Q R,P I L Q,P K Q S,N F S T,P E I L,P Q R T,P Q R S],[k M L Q,k J T G,k G G M,k K S M,k L T R,k M I S,k F A L,k K M T,k G M K,k J M F,k K S B,k G G A]),
  ([P K Q S,N G J K,N F S T,N L M Q,N F J L,N B F J,P Q R T,N Q S T,P Q R S],[k K S A,k M L Q,k M R E,k K K S,k L S D,k M S B,k J S M,k L S E,k K J M,k L L Q,k E B I,k L K O,k A J F,k K I G,k A E G,k L K M,k D I A,k M S E,k K G T,k K I A,k F S T,k A I K,k K L M,k K L Q,k D L M,k M S G,k D O A,k M S F,k B M E]),
  ([N G J K,N F S T,N L M Q,N F J L,N B F J,P Q R T,N Q S T,P Q R S],[k M L S,k K M F,k M L O,k E B I,k L K O,k A J F,k K I G,k A E G,k B R R,k K K S,k L S D,k D B R,k M S I,k D T A,k L R D,k B K Q,k B F G,k K L Q,k B K S,k M F O,k F S T,k G Q M,k J T G,k A T T,k E E F,k K G T,k I J I,k L Q J,k A T S,k K Q G,k K S S,k I B T,k I T T,k D E R]),
  ([N L O R,P G J K,N F S T,N F J L,N B F J,P Q R T,N Q S T],[k M L O,k M L L,k M L T,k F D O,k K M R,k L K O,k A J F,k K I G,k A E G,k K L M,k K Q G,k F S T,k I B T,k K G T,k F D R,k F Q M,k K M T,k D F F,k J T F,k M F D]),
  ([N F K Q,P G I L,P G J K,N L M Q,N F J L,N L Q R,N B F J,P Q R T,N Q S T],[k K S A,k M L T,k M L L,k M L K,k L K O,k A J F,k K I G,k A E G,k F S T,k K G T,k F Q M,k D F J,k L K M,k D E A,k A O S,k D I A,k L S E,k K J M,k M E T,k M F D,k E A B,k D G E,k A K K,k J K Q,k F Q O,k A K J,k K S F,k K I F,k A J D,k G F S,k A I Q,k D B S,k G G D,k L S D,k E A Q,k G M B,k M K O,k M Q M,k M K M,k B D G,k F D L,k K T K,k K M K,k K M L,k L G O,k K B Q,k G E R,k D T G]),
  ([P G I L,P G J K,N F S T,N L M Q,N F J L,N L Q R,N B F J,P Q R T,N Q S T],[k M L L,k M S K,k E B I,k L L K,k K K R,k L F S,k M S L,k J T F,k K M T,k J G R,k F D R,k J T G,k D T A,k L Q J,k B F J]),
  ([N F S T,N L M Q,N F J L,N B F J,P Q R T,N Q S T,P Q R S],[k K S A,k M L Q,k E B I,k D I A,k M R E,k L S E,k K J M,k M S J,k M S K,k M S M,k K L L,k K L Q,k A L S,k D L M,k L L Q,k J S M,k L R D,k B M E,k M S G,k D O A,k M S F]),
  ([N M Q R,P K S T,P E J K,P F J M,P L O R,P D G I,N I M Q,N E F S,P M Q S,P A B F,P J L O],[k I A B,k D L T,k J L F,k J E J,k E D S,k F T J,k L S L]),
  ([N F K S,P M Q R,P I L S,P B G L,P G L Q,P I L Q,P F Q S,P A B F,P E I L,P Q R S],[k M L T,k A S T,k J L Q,k G L S,k F S J,k G G M,k K S B,k A B F,k L T R,k G M J,k E F B]),
  ([N F M S,P F K Q,P K Q S,P Q R S],[k M I S,k J M F,k K M T]),
  ([P M Q R,P I L S,P B G L,P G L Q,P D G L,P K Q S,P I L Q,P E G L,P I L M,P F Q S,N E F S,P M Q S,P B D J,P A B F,P E I L,P Q R S],[k L L Q,k F J E,k G J B,k M S R,k K S F,k G F S,k G E M,k F K B,k K M L,k M S S,k K S M,k G G M,k E E F,k I J M,k L T F,k G B K,k K J Q,k J E F]),
  ([N G I L,P F Q S,N E F S,P M Q S,P B D J,P A B F,P J L O,N L Q R,N B F J,N Q S T,P Q R S],[k L S E,k K J O,k J E D,k K J M,k K F D,k K J S,k K K Q,k K L L,k K L M,k K L Q,k A L S,k D L M,k K F B,k L S F,k L L Q,k L R D,k J E B,k K B T,k K I A,k B M S,k D O I,k B S O,k B M R,k D L Q,k M S T,k L Q J,k I A B,k D L T,k L I E,k J E J,k G E T,k F T J,k M S Q,k L A B,k K O F]),
  ([N M Q R,P I L M,P A D G,P L O R,N G M Q,P G I L,P M Q S,P J L O],[k M L L,k M E I,k L Q J,k I A B,k D F M,k L I E,k E G R,k F E L,k G Q A,k I E M,k A K E]),
  ([P E G L,P G L Q,N D G L,P B D G,N E G I,P G I L,N E F Q,N E F S,N L M Q,N B K L,N E J L,P A B F,P J L O,N Q S T,P Q R S],[k K K B,k E B I,k L S T,k A M E,k A M R,k L L O,k M D K,k J D O,k D B F,k J D Q,k D F I,k D F F,k A K K,k B T L,k D G R,k E A B,k I A G,k A K J,k K G A,k B G A,k M F O,k J D I,k K I K,k M E I,k E E F,k F S K,k M T B,k F J E,k F K B,k G Q K,k K M L,k I J G,k I K E,k K K A]),
  ([P I L Q,N J M Q,P J K M,N G M Q,P B D G,P G I L,P M Q S,P A B F,N G J L,P E I L],[k M F O,k G I K,k G Q J,k K S K,k E E F,k L T E,k I J G,k D B L,k K K A,k I T D]),
  ([P G J K,P D I O,P K Q S,P L Q S,P J K M,P G L Q,P B D G,P A B F,P Q R T,N Q S T,P Q R S],[k M L T,k M L L,k M L K,k J L R,k F D R,k F D L,k K M T,k I B J,k M K O,k G S J,k F F B,k E E K,k E A Q,k I J I,k G B D]),
  ([P J K M,P M Q R,N E G L,P G I L,P M Q S,N F J L,N B F J,P Q R T,N Q S T,P Q R S],[k M M A,k L G R,k M L T,k F F R,k M R E,k L K O,k A J F,k K I G,k A E G,k F S T,k K G T,k F Q M,k D F J,k B R R,k A O S,k L S E,k K J M,k K E R,k F J E,k M T E,k B F F,k E A B,k D G E,k D T A,k F Q O,k K I F,k M T F,k K K A,k K K S,k L S D,k D B S,k M F S,k L O Q,k E E F,k I J G]),
  ([P M Q R,N L M Q,N F J L,N B F J,P Q R T,N Q S T,P Q R S],[k K S A,k M L T,k D I A,k B R R,k A L G,k A L F,k A F O,k K E O,k A F S,k M S O,k K T D,k B A M,k K S T,k M R E,k L K O,k A J F,k K I G,k E B I,k B A Q,k M T A,k L L K,k A E G,k F S T,k K G T,k F Q M,k D F J,k M T D,k A O S,k J F A,k M T G,k K M L,k F K B,k K B Q,k M E I,k K K F,k B G A,k F Q O,k E A B,k K I F,k J K Q,k E D S,k L L D,k G A I,k E A Q,k L G Q,k M Q M,k D B S,k L S D]),
  ([P K M Q,P D I M,P I L M,N M Q R,P B D G,P G I L,N E F S,P M Q S,N G J L,P E I L],[k M L K,k M L L,k M E I,k F F A,k L G S,k L I E,k E T I,k G E R,k K F I,k G Q A,k L S K,k D R J,k I I J,k D B L,k F E L,k I I K,k A K E,k F T S,k D F M,k K I D,k J D Q,k F R L]),
  ([P E G K,P G K Q,N D G K,P O R T,N E F Q,N E F S,N Q S T],[k M L O,k I T T,k J D K,k D E R,k I B T]),
  ([N F J L,N B F J,N Q S T,N R S T],[k K S A,k M L T,k M L S,k M L O,k M L L,k K Q Q,k M Q I,k M R E,k L S E,k K J O,k K J M,k D I A,k A O S,k L K O,k L K M,k B R R,k A J F,k K I G,k A E G,k M S A,k E B I,k M S O,k K T D,k B A M,k J E D,k K S T,k B A Q,k M T A,k F S T,k K G T,k F Q M,k M T I,k D T G,k D G G,k M T J,k B K O,k L Q J,k D M M,k B K L,k K K G,k K Q G,k D D S,k D F F,k K M T,k F Q O,k M E E,k M F S,k K I F,k E A Q,k E E F,k I J I,k G B D,k M T K,k D B R,k L S D,k K K S,k F D O,k F D R,k K M R,k I B T]),
  ([N B F M,P D I O,P G K M,P G J K,P D E G,P E I K,N Q S T,P Q R S],[k M L O,k M L K,k M L L,k M M A,k L G O,k K M K,k F D L,k M K O,k E A Q,k F D J,k F D O,k K M R,k K D I,k I J I,k L T E,k G B D,k F F B,k K M T,k F D R,k D T A,k I B T,k G I J,k K Q G,k F F R,k L Q J]),
  ([N K Q S,P B F M,N K M Q,P G J K,P Q R T,N Q S T],[k M L O,k M L L,k F D O,k K M R,k K O A,k I B T,k J G R,k K Q G,k E T T,k L Q J]),
  ([P D I O,P G K M,P G J K,P D E G,N D E I,P Q R T,N Q S T,P Q R S],[k L G R,k M L L,k M L K,k L G O,k K M K,k F D L,k M K O,k E A Q,k F D J,k K T G,k D D F,k M T M,k M T O,k F D R,k K M T,k F F B,k G I E,k A I R,k A I Q]),
  ([N F M Q,N E G J,P F J L,P J L Q],[k M L L,k J G S,k M G D,k D J T]),
  ([P B F M,P J K M,P F M Q,P G J K,P Q R T,N Q S T],[k M L L,k F D K,k F D J,k M T O,k E T T,k F D R,k B K L,k K M T])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P G K M,P F M Q,P D E G,N B F J,P Q R T,N Q S T,P Q R S],[k M L K,k M M A,k M L L,k L S D,k K K S,k M R E,k K O L,k L S E,k K J M,k L G O,k B B Q,k K M K,k F D J,k E B B,k F E L,k M T Q,k K I F,k M T S,k L T E,k I K E,k L T J,k D R J,k F F R,k G I K,k E A B,k D G E,k F E G,k F R E]),
  ([P M Q R,N D G L,N E G M,N I K M,N G K M,N E G J,P F J L,N L Q R,P E I L,N Q S T,P Q R S],[k K O G,k M L R,k M M A,k M L L,k K M D,k K K S,k A R B,k K O L,k F G M,k F F R,k F J E,k B F I,k G I K,k D K D,k D T A,k E A B,k D G E,k B B R,k F D R,k F E G,k K M L,k K M T,k D J T,k A K A,k F K B,k M F I,k L J F,k K I G,k A R S,k E T K,k E A Q,k F R S,k F Q T,k G B R,k K I F]),
  ([N I L M,P F K Q,P K M Q,N M Q R,P G J K,P D E G,P F J L,P E I M,N Q S T,P Q R S],[k M L K,k K Q D,k D T G,k M R S,k L J A,k K M T,k E A K,k F F B,k E T K,k G I D,k L S K]),
  ([P I L M,P J M Q,P G I L,N E G J,P E I L,N Q S T],[k M L L,k L F M,k G E Q,k E B I,k F E L]),
  ([N M Q R,N I K M,P G I L,N E G J,P D E G,P F J L,P E I M,P E I L,N Q S T,P Q R S],[k K F I,k K K S,k D S I,k D R J,k O A D,k D T G,k O A B,k M F G]),
  ([P D E G,P F J L,N B F J,P Q R T,N Q S T,P Q R S],[k K O G,k A R B,k M R E,k K O L,k L S E,k K J O,k K J M,k K D I,k A I D,k L S D,k K J S,k K J T,k M T R,k M T T,k B B D,k O A E,k F J E,k E T S,k D K D,k L T E,k B D I,k O A A,k I J J]),
  ([P M Q R,N G K Q,P I O Q,P I L Q,P B D G,P F K M,P G I L,P F M Q,N E G J,P E G K,P Q R S],[k E T S,k F K B,k G Q M,k I J Q,k I J I,k L K L,k G B D,k K I F]),
  ([N E G J,N E F S,N D E G,P F J L,P J L Q,N Q S T,P Q R S],[k M L S,k K L K,k M L L,k D B R,k D B L,k D B M,k D B O,k L L E,k M T R,k B A T,k L G G,k L G J,k F E G,k M E J,k L G L,k K G T,k E B I,k K O I,k K O K,k E A B,k E A Q,k F E L,k I D J,k L R D,k K O S,k J D K,k O A G,k D R J,k G S F,k L L G,k J D Q]),
  ([N J M Q,P A D E,P I L Q,P K Q S,N E F M,P B D G,P G I L,N M Q R,P E G J,N E F S,N B F J,N Q S T],[k L G R,k L S E,k D D F,k J D S,k K F K,k D S E,k J D I,k M D I,k K J M,k E A S,k D R J,k B D R,k K F J,k M T E,k I T D,k F L I,k G Q B,k K J Q,k J E F]),
  ([P M Q S,P J M Q,P A D E,N G K Q,N G J L,P F M Q,P B D G,P G I L,N M Q R,N E F S,P F J L,N B F J],[k L S E,k K J O,k K J M,k L J A,k J E D,k J E J,k D T G,k D G G,k M T J,k K M L,k B K O,k D M M,k A O E,k B K L,k K J Q,k D F A,k F L I,k I J I,k E E F]),
  ([P J K M,P L O R,P L M Q,P K M Q,P G I O,P A D E,P F K Q,N E F Q,P K Q S,N G K Q,P B D G,N D E G,N B F J,N R S T],[k K Q Q,k B I K,k J A E,k L I O,k K J Q,k G S B,k G S A,k F L I,k D B S,k E A R,k E D O,k J A A,k L J J,k K K B,k F Q S]),
  ([P F K M,P K M O,P D G J,P M O R,P G I O,P I L Q,N G K Q,P B D G,P G I L,N R S T],[k K Q Q,k L E M,k F J T,k I I J,k E A R,k G Q B,k G S A,k L I O]),
  ([P K Q R,P D G J,P I M Q,P F K Q,N D G I,P Q R S],[k K J T,k K G T,k L I O,k E T K,k G Q D,k I I J]),
  ([P I L Q,N G K Q,P F M Q,N D G I,P G I L,N M Q R,N E F S,N B F J,N Q S T,N R S T],[k L G R,k K M D,k L S E,k D D F,k D M T,k J D S,k K F K,k D S E,k K Q Q,k M Q I,k M R E,k K O L,k M T L,k A R E,k A R O,k A R M,k K S S,k O A F,k O A I,k J D I,k K S K,k M D I,k K G T,k M E T,k I T J,k B S T,k D B F,k O A J,k O A K,k E A K,k E B B,k E B I,k L F M,k K K F,k K Q A,k G A S,k I D M,k K Q G,k O A L,k K M K,k O A M,k A R S,k O A O,k K M T,k G S B,k J E F,k D B S,k K J Q,k J A A,k F L I,k K K B,k E D O,k F Q S]),
  ([N M Q S,P O R S,N B F K,N L M R,N G J K,N I L Q,N E F Q,P B D G,N E F S,N B F J,N Q S T,P Q R S],[k E A K,k E B I,k B F R,k K Q A,k D T L,k I D M,k K Q G,k L J J,k M R O,k F Q S,k K K B]),
  ([N K Q R,N G K Q,P F M Q,N D G I,P G I L,N M Q R,N E F S,N B F J,N Q S T,N R S T],[k L G R,k M L L,k M T L,k K Q Q,k M Q I,k M R E,k K O L,k O A Q,k E A B,k J L D,k K S F,k L S E,k D D F,k D M T,k J D S,k K F K,k D S E,k A R E,k A R O,k A R M,k K S S,k O A F,k O A I,k K S K,k M D I,k K J T,k K G T,k K M T,k D I S,k G R T,k F D R,k J E F,k E A L,k K K A,k K J Q,k L L L,k L J D,k B S T,k D B F,k F L I,k G S A,k E D O,k E A R,k O A R,k O A K,k E E F,k D M J,k I J G]),
  ([P M Q S,P J M Q,N G K Q,N G J L,P F M Q,P B D G,P G I L,N M Q R,N E F S,N D E G,P F J L,N B F J],[k L J A,k O A K,k J E J,k D T G,k B S T,k I T F]),
  ([N G K Q,P F M Q,N D G I,P G I L,N M Q R,N E F S,N B F J,N Q S T,N R S T],[k L G R,k K Q Q,k M Q I,k M R E,k K O L,k M T L,k O A F,k O A I,k K S K,k M D I,k K J T,k K G T,k A R E,k L S E,k K J O,k D D F,k D M T,k B L K,k J D S,k J D T,k K F K,k K F M,k D S E,k D S F,k J D I,k A R O,k A R M,k A R Q,k K S S,k K T A,k O A Q,k E A B,k D G E,k J L D,k K S F,k O A S,k L I O,k B K L,k J B K,k K F I,k D R J,k O A T,k E A K,k E B I,k G G B,k O A O,k G Q D,k A K B,k G A T,k K K B,k K I E,k J A A,k F Q E,k E T K,k I I K]),
  ([N K Q S,P A D E,N G K M,N E F Q,N B F J,P F J L,P G K Q,P L O R,P M O T,P K M Q,P B D G,N Q S T,P Q R S],[k L R D,k I B R,k K O K,k K M K,k D E Q,k J K L,k J A E,k I L K,k K J Q,k E E L,k F L I]),
  ([P F J L,P G K Q,P L O R,P L M S,P L M Q,P K M Q,P I M Q,N D G I,P Q R T,N Q S T,P Q R S],[k M L K,k M L S,k K G T,k M M B,k F F B,k K M T,k M R S,k K J I,k A E M,k L D B,k K D R,k K K A,k K J T,k M E L,k L E I,k O A F,k M J F,k D B R,k K S S,k I T K,k I T S,k B S T,k O B B,k J D K,k E O J,k G S G,k K T D,k A K G,k B T K,k B I T,k J T B,k K K B,k E F S,k G R K,k J A A,k D B S]),
  ([P G K Q,P L O R,P L M S,P L M Q,P K M Q,P I M Q,N D G I,N Q S T,N R S T],[k M L K,k M M B,k M Q I,k K Q Q,k F F B,k K M T,k O B D,k M S A,k L D M,k L E A,k K M K,k I B R]),
  ([P B F J,P K Q S,P F K Q,P Q R S],[k K D M,k L E A,k E T K,k K M T]),
  ([N M Q S,N D G I,P G I L,N Q S T,N R S T],[k K J T,k K G T,k M Q I,k K Q Q,k B O O,k D L F,k E A K,k E B B,k E B I,k I D O,k B O M,k M F A,k L F M,k K Q A,k D T M,k I D M,k K Q G,k O B E,k D M T,k A T B,k A T A,k K S S,k I T K,k M D L,k O B F,k M T L,k O B A,k O A F,k K T D,k B S T,k D B F,k J T F,k G S A,k G S B,k E A R,k D B S,k F I T,k L J J,k J A A,k D D O,k K K B,k F L I,k F Q S,k E D O]),
  ([P B F K,P E G J,P F K Q,P J K Q,N D E G,N B F J,P K Q S,P G I L],[k M L J,k K S D,k L E L,k E D O,k G E A,k A A R,k B S T,k B R G,k F L I,k A F D,k K J Q,k E Q T]),
  ([N A B F,P A D E,N E G I,P E G J,P J K Q,N B F J,P K Q S],[k M L J,k A A R,k F L I,k B R G,k K J Q,k A F D,k E Q T]),
  ([P K M Q,N G J K,P J K Q,P F J L,P M Q S,P G I L,P Q R T],[k K O G,k L J A,k A R B,k B I J,k L I E,k F J F,k G Q A,k D T G]),
  ([N F M Q,N B F K,N E F M,N D E G,N L Q R,P B D G],[k M L T,k M F S,k M G F,k D B S,k F Q S,k G G K,k D F J]),
  ([N I L M,N G J M,P G I O,P F M Q,N B F K,N D E G,N L Q R,N L M Q,P F J M,P B D G,P Q R T,N Q S T,P Q R S],[k D T G,k B G A,k F J E,k E A B,k J T G,k K T D,k G Q K,k L O Q,k E A Q,k D B S,k L J I,k J D O,k F Q S,k D F J]),
  ([N E G I,P E G J,P D G K,P J K Q,N B F J,P F J L,P K Q S,P M Q S,P G I M,P B D G,P G I L,P Q R T,N Q S T,P Q R S],[k K O G,k M L L,k M R E,k O A F,k M I S,k K S M,k K O L,k A R E,k A Q O,k O B I,k O B L,k F D R,k O B K,k K K A,k L J A,k A R B,k B S T,k D B F,k O B J,k E E F,k I J G,k I J I,k O B M,k D M M,k G Q M,k L O S,k B B F,k J T G,k E A B,k D B S,k I J J,k K T D,k J D O,k D F J]),
  ([N K Q R,N B F J,P F J L,N G K Q,P M Q S,P G I M,P B D G,P G I L,P Q R T,N Q S T,P Q R S],[k M R E,k K O L,k A R E,k O A F,k L J A,k D M T,k K M T,k D F A,k A Q O,k B D B,k M I S,k D B Q,k K S M,k O B I,k O B L,k O B O,k L L L,k I T B,k J E F,k D T G,k K T D,k J T G]),
  ([N F S T,N G J L,N B F J,P M Q R,N D G I,P Q R T,P F J L,P K Q R,P K Q S,N Q S T],[k K O G,k M L Q,k M L T,k A R B,k A R A,k K S I,k B Q I,k M R E,k D J D,k A Q F,k K O L,k L S E,k K J M,k O A F,k K G T,k B Q J,k J S O,k J T G,k J T F,k M S G,k D E I,k M F S,k M G D,k E A B,k D B S,k D M G,k J L D,k J M D,k K S F,k K S M,k G F R,k G F S,k G G E,k O B L,k B S T,k D B F,k G S D,k D D O,k E A R,k F L I,k M K Q,k E D S,k E D J,k K B Q,k L M T]),
  ([N F M Q,N E F S,N B F J,P M Q R,N D G I,P G I L,P Q R T,P F J L,P K Q R,N Q S T],[k B Q I,k M R E,k K O L,k O A F,k K G T,k M F O,k M G F,k M G D,k E A B,k B G R,k J L D,k J M D,k J E I,k B G Q,k K S F,k K S M,k D D O,k D E I,k G E A,k O B L,k B S T,k D B F,k E T K,k F L I,k M F B,k E D S,k E A Q,k K B Q,k M K O,k L M T,k E D J])
]
private def rs24 : List (List Lit × List Cid) := [
  ([P B F K,P F M Q,N D E G,N B F J,P M Q R,P B D G,P Q R S,P Q R T,P F J L,P K Q R],[k M L T,k E T S,k J L Q,k L E L,k E T K,k A G A,k M F D,k M F I,k A S I,k D B S,k K B Q,k M Q Q]),
  ([N F K M,P E G J,N E F K,N B F K,P F M Q,N D E G,N L Q R,N L M Q,P G I M,P G I L,P B D G,P Q R T,P F J M,N Q S T],[k B Q I,k M E I,k G E J,k G E K,k D B F,k O B M]),
  ([P F M Q,N B F J,P M Q R,N D G I,P Q R T,P F J L,N J K Q,N Q S T],[k K O G,k B Q I,k M R E,k K O L,k O A F,k B Q J,k K J S,k O B G,k L J A,k K J T,k K G T,k A R B,k K M T,k K S K,k J L Q,k J T G,k E T S,k O B T,k K S F,k K T D,k O A I,k O D A,k F K B,k K M L,k I T D,k K K A,k G Q B,k L O O,k I J G,k E A B,k D B S,k J E I,k J D O,k D F J,k F Q F,k I J J,k I J S,k B B F,k L L L,k O B M,k D B F]),
  ([N B F J,P M Q R,N D G I,P Q R T,P F J L,N J K Q,N Q S T],[k M L L,k K J S,k B Q I,k K O A,k K M T,k M R E,k K O L,k O D B,k J G S,k O B S,k O B R,k K T D]),
  ([P M Q R,N D G I,P Q R T,P F J L,N J K Q,N Q S T],[k K J S,k B Q I,k O D D,k K D M,k M A F,k M O S,k F A L,k E A B,k K M L,k E S O,k L D Q,k K O L,k M K R]),
  ([N D G I,P Q R T,P F J L,N J K Q,N Q S T],[k M L K,k K M T,k F F D,k B Q I,k B Q J,k K J S,k O B G,k B O D,k L J A,k O D E,k D T G,k B K L,k M E I,k G O A,k E T J,k A S E,k K D M,k J T F,k O B A,k K T D]),
  ([N J K Q,P G I L,P F J Q,P E G I,N M Q R,P D G I,P Q R S,P F J L,N Q S T],[k L L L,k K F L,k K M T,k K O A,k D S E,k B K L,k A R O,k B K O,k A R M,k B I K,k K S S,k K M K,k M D Q,k M D R,k F S Q,k I T G,k L A K,k D T G,k M D S,k M F G,k F S O,k E T K,k L S L]),
  ([P G I L,P F J Q,P E G I,N M Q R,P D G I,P Q R S,P F J L,N Q S T],[k L L L,k O D G,k A Q O,k K T T,k K S D,k F S O,k G E A,k M G F,k L O L,k K S K,k K S S,k I T B,k M D L,k D T G]),
  ([P J K Q,P K Q S,P K M Q,P B D J,P I L M,P D G L,P E I L,N M Q R,N Q S T],[k E O O,k M J D,k K S S,k J A D,k E B I,k D O A,k L I E,k G A A]),
  ([N B F J,N M Q R,P D G I,P Q R T,P F J L,N Q S T],[k K O G,k B Q I,k A R B,k L S E,k M R E,k L S F,k K J M,k A I F,k K O L,k K I A,k A R E,k O D I,k K I T,k K L L,k K L M,k K L Q,k D L M,k L J T,k L Q J,k L R D,k O D J,k K M T,k L Q A,k G I S,k L O T,k B K L,k E B I,k D O A,k K F I,k B O D,k D R J,k J L F,k K S F,k G E M,k G G A,k E T J,k J T F,k L S L,k K T D,k F T K,k J E J]),
  ([N M Q R,P D G I,P Q R T,P F J L,N Q S T],[k K O G,k A R B,k O D K,k L E F,k L E J,k E B I,k K O I,k E S S,k L Q J,k D R J,k L G S,k K F I]),
  ([N G I L,P E I L,N L Q R,N E F M,N F K M,P Q R S,P M Q R],[k K L L,k D L M,k G E M,k G G M,k K S F,k J L Q]),
  ([P Q R T,P F J L,P K M Q,P M Q R,N Q S T],[k K M D,k B K M,k B K K,k B Q I,k F K D,k F A M,k F B D,k L I Q,k A R S,k L T R,k M A F,k K I J,k O D F,k L S E,k M R E,k E Q E,k K J M,k A I F,k K O L,k O D M,k G E A,k I S J,k K S F,k E A B,k J L D]),
  ([P E F K,P G I L,N B F J,N O R T,P R S T,P I O Q,P G O Q,P F J L,P K M R,P M Q R],[k M L L,k L S E,k K S B,k K S D,k K S E,k K S G,k M E J,k M E I,k M F I,k M F B,k M G M,k M J T,k G T T,k D J T,k D M D,k D T K,k L S D,k F A O,k J Q Q,k D B F,k L T R,k G J O,k A T R,k G J S,k D E J,k G G L,k A I R,k L S F,k A I L,k K I B]),
  ([N F M Q,P F J L,N E G I,N G J L,N B F J,P I O Q],[k M G D,k M F Q,k D J T,k D B F,k L S D]),
  ([N J L O,N L M Q,N E G I,N F K M,N E F K,N B F J,P I O Q],[k M L L,k M E J,k D J T,k B D L,k L S D,k B D K,k D B S,k D B F,k G E L,k G Q T]),
  ([P B D I,N E G L,P G I O,N D E G,P F K R,P F K Q,N F K M,P K Q S,P G I L,N B F J,P R S T,P I O Q],[k K M D,k M L L,k M E J,k D B L,k M E I,k K K F,k A R S,k F Q T,k F Q E,k E T O,k O B I,k K O D,k G Q E,k E Q K]),
  ([P G J K,P D G J,P F K R,P B D G,P R S T],[k I I J,k E O E,k E T O,k K O D]),
  ([N E G L,N G J Q,N G K Q,N D E G,P F K R,P F R S,P F K Q,N E G I,N F K M,P K Q S,P G I L,N B F J,P L O R,P L O S,P R S T,P I O Q],[k M L L,k B S T,k D B F,k M E J,k D B L,k L S E,k A I F,k K G T,k D B S,k O D T,k K I F,k G B A,k G B D,k O E A,k L O O,k G R D,k O B J,k L I S,k E E Q,k G S Q,k I Q F]),
  ([N D E G,P J L O,P F J L,N F K M,N E F K,P J Q R,P K Q S,P G I L,N B F J,P L O R,P L O S,N Q R S,P R S T,P I O Q],[k M L L,k K M D,k M L S,k J O S,k K T A,k J J A,k M F I,k L S E,k A R S,k G E A,k A I F,k K G T,k K K R,k M E J,k L Q Q,k D B R,k D B L,k D B F,k J B G,k J B D,k O E B,k G E L,k K K B,k G Q T,k A K B,k F Q S,k L I T,k O E A,k O B I,k E A I,k G Q D]),
  ([N F K M,P B D I,N G J Q,P K Q S,P L O S,P R S T,P G I L,P J L O,P F J L,N Q R T],[k K M D,k B Q L,k I A E,k M F I,k K S D,k L E J,k L S I,k L S E,k K G S,k B O T,k K Q G,k K Q O,k A R S,k M E I,k O E D,k K K F,k L S D,k F Q T,k G I A,k E D O,k B T D,k F L A]),
  ([N D I L,N E G M,N E G K,P G J K,P L O S,N L R S,P R S T,P E I L],[k M L K,k M M A,k M L L,k K K F,k D G F,k G E R,k G K J,k L G O,k F G A,k K M K,k L Q O,k F D K]),
  ([P D E G,P F K M,P B D I,N G J Q,P G L M,P G J K,P F R S,P K Q R,P L O S,N L R S,P R S T,N Q S T,P F M Q,P F K Q,N B F J,N G J L,P I O Q],[k M L K,k L S E,k K J O,k K J M,k L S I,k L S D,k G G T,k G I A,k E A K,k B T D,k F L A,k E D M,k E E Q,k E E F,k L S K,k L T E,k O E F,k I J L,k F R E,k F Q T,k I Q R,k I K E,k K R R,k K O D,k K M M,k I E K,k F F F,k F K F,k D T K,k G K I,k I Q T,k K J R,k F M K]),
  ([N G J Q,P G J K,N Q S T,P G I O,P J L O,P F J L,N Q R T],[k M L M,k M L L,k M L S,k L G J,k M Q I,k L E J,k L S E,k K Q O,k K G S,k B O T,k K Q G,k J K L,k K S R,k I T L,k A I F,k K G T,k J J A,k O E A,k A K B,k K K B,k B B E,k B Q B,k K Q I,k B Q L,k L Q Q,k L F I,k D T A,k J O S,k K T A,k B J I,k F J D,k K F D,k M D M,k M G D,k K S K,k M F I,k G B A,k L L J,k K I F,k K I K,k O E E,k O E G,k D B R,k D B L,k A M D,k I T D,k K M K,k K M M,k L E M,k K R S,k F K F,k I I K,k I A D,k B R G,k J B B,k I E J,k D E O,k F Q G,k M D O,k K K F,k F R O,k L F O,k D G O]),
  ([N D I L,N B F K,P D E G,N Q R S,N O S T,P R S T,P F M Q,P G I O],[k M L K,k M L L,k K D M,k L S D,k K K S,k L S E,k K J M,k L S K,k K Q I,k K F D,k K D Q,k K I Q,k K K F,k D G L,k L K D,k L F M,k G E R,k M J I,k E E Q,k E B F,k L G O,k I Q Q,k K M K,k L T E,k F D M,k O E F,k M L F]),
  ([P I L M,P B D I,P D I L,P G J K,P E I L,N E G K,P F M R,P L O S,P R S T],[k M L K,k M L L,k G E R,k I J L,k L G O,k F A B,k K M K,k L Q O,k F D K]),
  ([P J K M,P J L R,P B G K,N B F K,P D E G,P F M R,P L O S,N Q R S,P R S T,P I O Q],[k M M A,k M L L,k K D M,k L S D,k K K S,k L S E,k L S K,k L I B,k F D J,k F D K,k D K E,k E A T,k L Q O,k F G A,k E I G,k F A B,k B E I,k I F G,k L T E,k I K E,k G I L,k G K K,k B S J,k B T D,k L G J,k F L M,k D D O]),
  ([P B D I,P D I L,N B F K,P D E G,P J Q R,P L O S,N Q R S,P R S T,N Q S T,P G I O,P F L M,P I O Q],[k M L M,k M L S,k M L K,k M L L,k B B E,k L Q Q,k L F I,k D T A,k K D M,k L S D,k K K S,k F D R,k M F B,k A S S,k A S R,k K S R,k M D Q,k L S K,k A M K,k K K T,k L S E,k K J M,k M F Q,k A T O,k L D L,k F R G,k F Q T,k A R R,k L J O,k M J O,k K O O,k O E K,k O E L,k K M K,k K M M,k L G O,k F K F,k L L T,k D T K,k L G I,k F R E,k O E G,k I Q S,k E E Q,k F L A,k B T E,k B T D,k L S L,k G I T]),
  ([N A D E,N E J L,N J K Q,N B F K,P I O Q],[k K D M,k L S E,k B T E,k B T D,k L S L,k G I T]),
  ([P L M R,N B G J,N B F R,N D F R,P D J K,N E G K,P R S T],[k M L L,k M L K,k L G I,k M D F,k K I G,k I Q J,k L K R,k K O D,k K J R,k F F F,k G K I]),
  ([N G K M,P G Q R,P F R S,P G J Q,P D I O,N J K Q,N B F K,P D E G,P J Q R,P F Q R,P R S T,N B F G,N Q R T],[k M M A,k L D A,k K Q O,k G B O,k K D M,k L S E,k K J M,k L S K,k K L I,k G E R,k A M L,k L L T,k O E O,k F L A,k E E Q,k A G L,k I Q S,k M A M,k A I Q,k O E Q,k G I L,k D T K,k B E G,k F G A]),
  ([N B F K,P D E G,N Q S T,P G I O,P F L M,N Q R T],[k M L M,k M L K,k M L L,k M M A,k M L S,k K D I,k K Q O,k M F Q,k K G S,k B Q B,k K Q I,k M Q I,k B Q L,k L Q Q,k M F B,k A S S,k A S R,k A T O,k B B E,k L F I,k K F K,k D S D,k D S E,k D T A,k L D L,k K D M,k L S D,k K K S,k F D R,k O E A,k O E J,k O E M,k K I F,k G B A,k G B O,k J O K,k G T A,k O E R,k L G O,k K M K,k F D M,k F D K,k M L F,k L Q O,k K O O,k F G A,k F A B,k O E L,k L T E,k I J M,k L K S,k G K K,k K I G,k A I T])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P M R S,N K R T,P B M Q,P B F K,P F M R,P R S T,N Q R T],[k I D L,k K B L,k F A B,k F S L,k A F T]),
  ([N J K Q,P B F K,P D E G,N Q S T,P G I O,N Q R T],[k M L M,k M L L,k M L K,k K Q O,k M F Q,k M F B,k A G E,k A G I,k L D L,k B B E,k K G S,k B Q B,k K Q I,k M Q I,k B Q L,k L Q Q,k L F I,k D T A,k E D O,k F L A,k A S S,k E T O,k K O D,k L E L,k A S R,k A T O,k L B I,k K F D,k G Q E,k B D F,k F E A,k B D E,k K T J,k O E T,k L Q O,k F D K,k K M K,k L G O,k L E M,k L L T,k M E I,k B T E,k K L B,k L A A,k F T A,k G I T,k B T D]),
  ([P D E G,N Q S T,P G I O,P F L M,N Q R T],[k M L L,k K G S,k B Q B,k K Q I,k M Q I,k B Q L,k L Q Q,k O E S,k O F A,k F D Q,k L D T,k K K S,k L S D]),
  ([N G J K,N A B F,P A D E,P K Q S,P K Q R,P G I O,P I O Q],[k M F B,k A S S,k A S R,k K S R,k I T L,k K K S,k G Q E,k L D T,k O B J]),
  ([P B F K,N D E G,P K Q S,P L O S,P R S T,P G I O,N Q R T],[k M L J,k M L L,k K Q O,k B Q L,k L Q Q,k M F B,k A S S,k A S R,k K S R,k I T L,k B S T,k M F Q,k A T O,k E T O,k E D O,k A G E,k K O D,k A A R,k A G I,k B R G,k O F D,k E Q K,k F E A,k D B L,k O E T,k L G G,k M E J,k L Q O,k E B F,k E T G,k F D K,k K M L]),
  ([N M R S,P D I L,P B E K,N D E K,N L M R,P G J K,P L O S],[k M L L,k L Q O,k D T K,k F D K,k F T O,k K M K,k L D I]),
  ([N A B F,P F K M,N L M R,P G J O,P G J K,N B F K,P A D E,P E G K,N E G I,N E K L,P F M R,P L O S,P R S T,P J O R],[k M L J,k K D M,k A A R,k F L T,k L K D,k B R M,k B R G,k K I Q,k O F F,k F K F,k F A B,k G R O,k I J Q]),
  ([P G K M,N B F M,N G K Q,N E G J,P B D G,P E G K,P I O Q],[k I J Q,k I J I,k L K L,k G B D,k K I F]),
  ([N B D I,N D G M,P I L M,N E F R,P M Q R,N D E G,P I O Q],[k K I D,k K I F,k F T G,k G B G,k J B J]),
  ([N E G J,N D E J,P G J K,N B F K,N D E G,N E G I,N E K L,P F M R,P J Q R,P L O S,P J O S,P R S T,P F M Q,N Q R T],[k M L S,k M L L,k A I G,k A I F,k K G T,k B S T,k D B R,k B Q L,k L Q Q,k K G S,k B O T,k K O S,k K Q O,k D B L,k D B O,k D B Q,k L G G,k L G I,k L G J,k M E J,k J O J,k E B F,k D D O,k K T A,k J B G,k O F G,k E E Q,k E E E,k L T L,k O F I,k L O R,k G R Q,k E G Q,k F K F,k G S T,k D T K,k I Q G,k O F J,k L K L,k I J L,k I E I,k K I Q,k L K A]),
  ([P G J K,N Q S T,P G I O,P F J L,N Q R T],[k K O G,k M L M,k M Q I,k K G S,k B Q B,k K Q I,k B B E,k B Q L,k L Q Q,k L F I,k D T A,k A R B,k A R A,k O F B,k O F E,k K Q O,k M F B,k A S S,k A S R,k K S R,k I T L,k A I G,k A I F,k K G T,k M D Q,k M F Q,k A T O,k K F K,k D S D,k K O T,k K S K,k O E A,k A I J,k O F K,k M D I,k D E M,k J O S,k O E I,k K T A,k J B D]),
  ([P M Q R,P K M Q,N G K Q,N E J K,N B J K,N K R S,N B F R,N G J K,P B D G,N D E G,N Q S T,P G I L,P F J L,P I O Q],[k L K T,k K K B,k L I T,k L I D,k G Q A,k G F A,k K K F,k B G A,k D B T,k L L A,k E A B,k G S R,k K I F,k I Q F,k G B D]),
  ([N Q S T,P G I O,P F J L,N Q R T],[k K O G,k M L M,k M L S,k K Q O,k M F Q,k M F B,k B B E,k K F D,k A R B,k A R A,k K G S,k M Q I,k B Q B,k B Q L,k K Q I,k L Q Q,k L F I,k A S S,k K F K,k D T A,k A S R,k D S D,k K S R,k A T O,k I T L,k O F B,k A I G,k D B R,k B S T,k A I F,k K G T,k O F L,k K K A,k G Q E,k O F D,k B I S,k M J K,k E E Q,k L I S,k K T A,k I R B,k A G K,k J B R,k J B G,k L K T,k I J G,k K K B,k G Q K,k B J J,k F J I,k L Q O,k J B E,k G Q O,k O F M,k B O K,k E B F,k B O M,k L F M,k D T M,k K K F,k G S O,k L L A,k I Q F,k K I F,k G B D]),
  ([N M Q R,P J K Q,P F R S,N E F R,P B D G,N D E G,P G I O,P F J L,N Q R T],[k M L S,k O F O,k L I R,k K Q O,k B Q K,k G O M,k L D A,k M D E,k I T L,k B S T,k D B R,k B Q G,k K F D,k E B F,k I D L,k L F M,k L E F,k K Q B,k D T K,k I D K,k K Q I,k L Q Q,k J B G,k J B R,k G S L,k K J Q,k D B S,k F L I,k J B I,k E E Q,k K K B,k I R B,k L K T]),
  ([P M Q S,P D G J,P B D G,P Q S T,P G I O,P F J M,P I O Q],[k M F Q,k F J G,k F A A,k G Q K,k I J G]),
  ([N D G K,P O S T,N K Q S,N E F R,P E G K,N Q R T],[k M L M,k K G S,k B O T,k D S Q,k J B F,k D F B,k D E S,k J B G,k I B O]),
  ([N G J K,P F R S,N E F R,P B D G,N D E G,P G I O,P F J L,N Q R T],[k K O G,k M L S,k M L J,k M L O,k K Q O,k O F O,k B Q K,k G O M,k L D A,k M D E,k I T L,k B S T,k D B R,k M F Q,k K F D,k A R B,k K K A,k G Q E,k L I R,k O F Q,k L I T,k O F R,k D T I,k G Q A,k L I D,k L Q L,k D M O,k K O J,k K Q I,k L E J,k M D M,k O F S,k I J I,k E E E,k A A R,k F L I,k B R K,k K J Q,k J A F,k E Q S,k K M S,k I B O]),
  ([N K Q R,P K O S,N Q R S,N Q R T],[k L Q Q,k I B O,k K Q I]),
  ([P B F M,N B F K,P K Q S,P G J K,P A D E,N E G I,P F Q S,N E K L,P E G K,P Q S T,P F M Q],[k M L J,k M L L,k K D M,k F A A,k A G J,k E E O,k A A R,k B R M,k B R G,k B K R,k E R G,k F M A,k F L T,k I I K,k B K T,k A O I,k L K D,k B T S,k K I Q,k L G G,k F T O,k D T I]),
  ([N K M Q,N B F M,N G K Q,P G J K,P B D G,P E G K,P G I O,P I O Q],[k M F Q,k K S K,k K M L,k G Q O,k I T D,k O F I]),
  ([P M Q S,P K M Q,N A F K,N D E G,P Q S T,P G I O,P F J M,P I O Q],[k M M A,k M L L,k M F B,k K S D,k F F T,k F J G,k D D D,k G Q K,k F K E,k M E J,k G E K,k F O R,k B T S]),
  ([N I L M,N M Q S,N B F K,P J Q R,N D G J,P G J K,N E F Q,N E F R,N D E G,P I O Q],[k M L L,k K K F,k D T I,k L G G,k A K B,k D B L,k K K B,k I I K,k J B D,k J A A,k G B A,k F Q E,k K I F]),
  ([P F R S,N E F R,P B D G,N D E G,P G I O,P F J L,N Q R T],[k K O G,k K F T,k M L M,k M L S,k M L O,k M L L,k K G S,k B O T,k K Q G,k M E B,k K Q O,k E O A,k A I E,k K J M,k D B R,k O F O,k B Q G,k B Q K,k M F Q,k M F B,k B B E,k B B K,k K F D,k A R B,k L D A,k B A G,k G O M,k M D E,k A S Q,k I T L,k B S T,k O F T,k F D O,k O E A,k A M D,k K M S,k O G A,k L F I,k J B G,k J B R,k K F K,k K O A,k D S D,k E I B,k E T M,k O G B,k O G D,k B I K,k O G E,k O G F,k K F J,k D R K,k L F M,k E B F,k L F R,k I S O,k F E K,k D G I,k A K D,k G E Q,k O F J,k D F O,k I I K,k F R L,k J B J]),
  ([P K Q S,N F R S,N E K L,N E F R,P B D G,N D E G,N Q R S,P Q S T,P G I O,P I O Q],[k K F T,k M L S,k M L K,k M L L,k D B R,k M F Q,k M F B,k B B K,k L I R,k F F E,k E T M,k A T B,k G M A,k G Q E,k A T A,k A T F,k J A M,k K O D,k B S T,k J B A,k F E A,k O G B,k D B L,k D B M,k O F I,k O G D,k L G G,k B B D,k K B K,k E B F,k K F I,k D R K,k F E K]),
  ([P G J K,P J K Q,N Q R S,N Q R T],[k M L O,k M L L,k F D O,k F D Q,k K M S,k O G A]),
  ([N M Q R,P O S T,N Q R S,P G I L,N Q R T],[k E B F,k I D K,k L F M,k K Q B]),
  ([N K Q R,N E F R,P B D G,N D E G,P G I O,P F J L,N Q R T],[k M L M,k M L S,k K O G,k O F O,k B Q G,k K Q O,k A R B,k K G S,k B O T,k K Q G,k M E B,k O G G,k O G I,k K O A,k O G J,k K K A,k O F R,k B O E,k D B R,k D S Q,k J B F,k E O A,k M F Q,k K F D,k L Q Q,k L R A,k L R B,k O G A,k K O J,k K Q I,k K G F,k B I B,k K M S,k D E S,k L E J,k D E K,k J B Q,k G L T,k K J Q,k B S T,k F L I,k O G K,k E E E,k B K K,k I J I,k D M Q]),
  ([P M Q R,P A B F,P D G K,N M Q S,N G J K,P B D G,P G I O,P F J L,P I O Q],[k M F Q,k K F D,k L I T,k E E E,k D T I,k I J I,k G Q A,k G Q O,k L I D]),
  ([N E F R,P B D G,N D E G,P G I O,P F J L,N Q R T],[k K O G,k M L S,k M L T,k D B R,k O F O,k B Q G,k K Q O,k M F B,k K F D,k A R B,k K G S,k B O T,k K Q G,k M E B,k O G G,k O G I,k K O A,k O G J,k K K A,k O F R,k B O E,k O G L,k J B G,k J B R,k L D T,k D F B,k K J Q,k L L L,k B S T,k F L I,k E D M,k O G M,k E B F,k O G K,k L F M,k K Q I,k D T K,k J O L,k M J O,k D B S,k F Q S,k J B I,k K K B]),
  ([N M Q R,P B D G,N D E G,P G I O,P F J L,N Q R T],[k M L T,k O F O,k B Q K,k K Q O,k M F Q,k K S K,k O G O,k A L M,k K T B,k J S K,k K T A,k B Q G,k M F B,k K S D,k K F D,k E B F,k O G K,k L F M,k L E F,k K Q I,k D T K,k L Q Q,k J O L,k J O S,k M J O,k M I K,k D B S,k G E A,k K S R,k J A A,k B S T,k M D L,k K K B,k D D O,k F Q S,k F L I,k E D M]),
  ([P A B F,N G K O,P M Q R,N G J K,N M Q S,N F R T,P B D G,P G I O,P F J L,P I O Q],[k K O G,k K F D,k L I T,k D T I,k G Q A,k L I D,k L Q L,k K Q I,k K K A,k M F Q,k A R B,k O G M,k E E E,k D E S,k I J G,k I B D,k G Q K,k J S B]),
  ([P B D G,N D E G,P G I O,P F J L,N Q R T],[k M L S,k M L J,k M L O,k D B R,k O F O,k B Q G,k K Q O,k M F Q,k K S K,k M F B,k K F D,k O G O,k K T B,k A L M,k J S G,k J S J,k K O A,k O G J,k O G Q,k L I T,k A T Q,k D T I,k K S R,k I T B,k G Q A,k I T T,k B S T,k L I D,k L Q L,k K O J,k L E J,k M D M,k O G R,k A A R,k F L I,k B R K,k K J Q,k J A F,k E Q S,k K M S,k O G A])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P E G I,P G I O,N Q R T],[k K Q O,k M F B,k K S D,k K F D,k I T L,k G E A,k K S R,k L O J]),
  ([N F Q R,N Q R S,P F K Q,N Q R T],[k M L M,k K G S,k B O T,k D S Q,k G O I,k M I I,k K O A,k K M S,k M I J,k O G A]),
  ([N B F J,P E G J,P G I O,P F J L,N Q R T],[k O G T,k L S E,k L S D,k A I F,k O G S,k K G T]),
  ([P J K Q,P G I O,P F J L,N Q R T],[k O F O,k B Q G,k O G J,k K K S,k O I B,k L E J,k L D T,k K O J,k L Q Q]),
  ([P G I O,P F J L,N Q R T],[k K O G,k M L K,k M L S,k A R B,k A R A,k K Q O,k B B L,k M F B,k M F Q,k O F O,k B Q K,k B Q G,k L G F,k O G T,k O I A,k A T O,k O I D,k K O A,k G Q E,k F F E,k E T M,k K D M,k L S E,k K J M,k K J O,k A I F,k K G T,k O G S,k L S K,k G I B,k G I E,k G I D,k B G S,k A I R,k D D K,k A I Q,k E A J,k L G E,k B G J,k K I F,k L I T,k O E J,k O E K,k F R G,k F Q T,k D T I,k A R R,k L J O,k F K E,k K O O,k K M L,k O E L]),
  ([N F K Q,P B D I,P A B F,N E G J,P D E G,P L O S,P R S T,P E I L,P G J K,P F J L],[k K O G,k M L L,k A R B,k M F K,k M F I,k M F J,k K O K,k D J T,k D K B,k M E J,k A S J,k K M L,k F D M,k F D K,k B B R,k M L F,k L Q S,k K T G,k K O O,k J J I,k E E J,k L T E,k A G A,k O E F,k F Q T]),
  ([P F M R,P M R T,P J K M,N B F K,P B D I,P A B F,P D E G,P L O S,N Q R S,P E I L,P G J K,P I O Q],[k M L L,k M L S,k K Q Q,k F D M,k M L F,k K O O,k L S K,k E E J,k O E L,k L T E,k F R G,k O E F]),
  ([P J K M,P L O T,N D G J,N B F K,P B D I,P A B F,P D E G,P L O S,N Q R S,P E I L,P G J K,P F J L,N Q R T],[k M L L,k K Q Q,k K G S,k B O T,k K Q G,k K Q O,k F D M,k F D K,k M L F,k L Q S,k K O O,k O I G,k J J I,k J J M,k D E M]),
  ([N E G I,P L O S,N Q R S,N B F J,P G J K,N J K Q,P F J L,N Q R T],[k K O G,k M L K,k M L L,k K Q Q,k L S E,k K J M,k L S I,k K O A,k K M T,k O I E,k K F B,k A R B,k A R A,k L M A,k D B F,k A M B,k K D I,k L S D,k A M A,k A I R,k B T D,k A I Q,k F L A,k K I F,k O I F,k A S S,k E D O,k O E A,k L S K,k A M K,k K K T,k D K J,k O I I,k K M K,k K M M,k L G O,k G E R,k K K F,k F Q T,k A R R,k K R R,k M J O,k F K F,k E E Q,k D T K,k L G I,k I Q T,k F R E,k B S O,k I E K]),
  ([P B D G,N G J L,N E F M,P K M R,N B F K,P F K R,N E F K,P E G L,P E G I,P L O S,P R S T,P G J K,P F J L],[k K L K,k B A S,k I I I,k O E A,k K J S,k K J T,k A K B,k D E M,k I T B,k G E J,k K K B,k J O S,k F K F,k K T A,k D T K,k J B I]),
  ([N I L M,N M R S,P F K M,P D G I,P K M O,N D E J],[k K L L,k K Q B,k D T K,k F S O,k J Q B,k M E A,k K T A]),
  ([P F R S,P M Q R,P J M R,P E J Q,P D G O,P A B F,P B D I,P R S T,P E I M,P J Q R,P G O Q],[k K J K,k A E Q,k K T A,k E E Q,k J B M,k I Q M,k I Q K,k G B J,k F R M,k G B Q,k J D A]),
  ([P F K M,P D G O,P D G I,P K M R,P K M O,N I J M,N D E J,P A B F,P B D I,N E F Q,P L O S,N Q R S,N D E I,P J Q R,P F J L,P G O Q],[k G A F,k K Q Q,k K J O,k K J M,k F K F,k D R M,k O I L,k J A D,k E B F,k O I M,k M J M,k J Q B,k B M D]),
  ([N F K M,N B F K,P B D I,N E F K,P E I L],[k K M D,k A R S,k G E M,k F Q T,k K K F]),
  ([P K M R,P D G I,P D G O,N I J M,P F K M,N D E J,P A B F,P B D I,N E F Q,P L O S,N Q R S,N D E I,P G J K,P J Q R,P F J L,P G O Q],[k M L L,k F D K,k O I O,k K M K]),
  ([P D G O,N I J M,P F K M,N D E J,P A B F,N D I O,P B D I,N E F Q,P F K R,P E G J,P L O S,N Q R S,N D E I,P G J K,P J Q R,N G J O,P F J L,P G O Q],[k K F T,k A K Q,k K I L,k K Q Q,k A J Q,k A K F,k O I R,k K M M,k L Q O,k I T D,k E Q G,k K S O,k I S S,k J R A,k K O D]),
  ([P B D G,N B F K,P F K R,N E F K,P E G L,P E G I,P L O S,P R S T,P G J K,P F J L],[k K L K,k K L A,k A L O,k B A S,k I I I,k K J S,k G E A,k M G F,k K S K,k M D I,k I T D,k O I K,k K M M]),
  ([P A B F,N D I O,P B D I,N E F Q,P F K R,P F K Q,P E G I,P L O S,N Q R S,N D E I,P G J K,P J Q R,P K Q S,N G J O,P F J L,P G O Q],[k K L K,k K L A,k L G R,k M L J,k K S D,k D D F,k A L Q,k A M D,k K J M,k A L R,k A L O,k K Q Q,k B A S,k A A Q,k E D O,k L S L,k O I Q,k O I T,k K I B,k O I S,k K F I,k M D G,k L F E,k A D E,k K S O,k L Q O,k E G F,k J R A,k K O D,k J D F]),
  ([N A B F,N E K L,P F K R,N E F K,P E G I,P L O S,P R S T,N B F J,P G J K,P K Q S,P F J L],[k K L A,k L G R,k L S E,k D D F,k A L Q,k A M D,k K J M,k A L R,k A L O,k L K E,k K I T,k G E A,k L E L,k M G F,k L S L,k O I T,k F M D,k K S K,k K G T,k M D I,k F S Q,k F S O,k D A M,k L A K,k M D T]),
  ([P B D I,P A B F,N E F Q,P F K R,P F K Q,P E G I,P L O S,N Q R S,N D E I,P G J K,P J Q R,P K Q S,P I O R,N G J O,P F J L,P G O Q],[k E D O,k K Q Q,k O J A,k K D Q,k I Q I,k F Q T,k E E Q,k M J O]),
  ([P F K L,P D I L,P D G O,P D G I,N D E J,P A B F,N E F Q,P E G I,P L O S,N Q R S,P E I L,P G J K,P F L M,P G O Q],[k K L A,k A L O,k K Q Q,k A R R,k M G F,k M J O,k K S K,k K T A,k E E Q,k M D G,k I T D,k K M K,k K M M,k F K F,k D R M,k O I L,k I T B,k J A D,k F T L,k K I T,k E B F,k J D A,k L J T,k G B Q,k I Q K]),
  ([P F R S,P M Q R,P E J M,P F K M,P B D J,P D G O,P A B F,P F K R,P E G I,P R S T,P G J K,P G O Q],[k K L A,k A L O,k K T A,k E E Q,k J B A,k J D A,k K O D,k G B Q,k J R A,k I Q K,k K S O,k M D G,k I T D,k D R M,k K M M,k F K F]),
  ([P F K Q,P L O S,N Q R S,N B F J,P G J K,N J K Q,P F J L,N Q R T],[k K O G,k K F Q,k K L A,k L G R,k M L L,k L S E,k D D F,k O I J,k A L Q,k A M D,k K J M,k A L R,k A L O,k K Q Q,k K F L,k D S D,k K O B,k K O A,k K M T,k K G S,k B O T,k O I E,k D M D,k B B A,k A R B,k A R A,k K M B,k K S D,k A S S,k A T B,k G O K,k K S R,k M D Q,k O J B,k E D O,k L S L,k O I T,k K G T,k O J D,k K I B,k K I D,k O J E,k G E A,k K I T,k K L L,k L J T,k G E M,k J A D,k F T L,k E B F,k O J F,k M J M,k A T F,k B M D,k K O D,k J Q B,k J J G,k K M K,k K S L,k I T D]),
  ([P G J K,N Q R T,N E F K,N B F J,P F J L,P L O S,N Q R S],[k M L L,k L Q Q,k K M A,k F D Q,k O I J,k O J G,k K T E,k M F K,k G F T,k G E A,k A I M,k K J S,k A I L,k L S F,k K I B]),
  ([N E G O,P D G O,N D E G],[k A I M,k A I L]),
  ([P I L M,N J K M,P G I L,N E F M,N B F J,P F K M,N J K Q,P F J L,N E F Q,P L O S,N Q R S],[k K M L,k L S E,k K J M,k I T B,k G Q A,k J A D,k O I J,k E B F,k F K D]),
  ([P D G I,N E J L,P G I L,N B F K],[k K D M,k L S E,k A I F,k F S O,k L L L,k L S L]),
  ([P K Q S,N F Q S,P F K Q],[k A T B,k A T A]),
  ([N J K M,N G J K,N K O S,P G I L],[k K M O,k G Q A,k B K I,k K Q B]),
  ([P Q R S,P G L O,P G L M,N F Q S,P B F Q,P A B F,N D E G,P F M Q,N I L M,P G I L],[k M L T,k K S K,k K Q A,k E E L,k J O G,k M I E,k J K D,k D T G,k K Q F,k F F J,k J O F,k K B S,k G F E,k E A D,k D D A,k J M J]),
  ([N F K L,P B F Q,N B F K,P A B F,P Q S T,N D E G,N D F K,P F M Q,P G I O,N L O S,P O S T,N I L M,P D G J,P J K M,P G I L],[k M L T,k E E O,k K Q B,k K E R,k A Q J,k K S B,k G E A,k F T B,k D B J,k K G T,k F Q S,k K K B,k D F G,k O J Q,k K Q M,k L O G,k O F R,k E E M,k D T I,k I D K,k F F G]),
  ([P B F Q,N B F K,P A B F,P Q S T,N D E G,N D F K,P F M Q,P G I O,N L O S,P O S T,N I L M,P D G J,P J K M,P G I L],[k K Q A,k E E O,k O J R,k K E O,k M J G,k O I E,k E E M,k L O I,k M I E,k M I L,k J O G,k E A D,k K Q F,k D T G,k K B S,k L J G])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P A B F,N D E G,P G I O,N K O S,P O S T,N I L M,P D G J,P J K M,P G I L],[k K M I,k M L S,k M L O,k D B R,k K M S,k L I K,k B Q B,k K E R,k A Q J,k K S B,k D I R,k L B G,k M G A,k K G I,k K Q D,k B O B,k L I I,k M K O,k B L J,k K O A,k B J S,k K Q B,k K Q A,k E D L,k O J S,k M A I,k I M O,k A G J,k M D M,k I T T,k O J L,k D E S,k K G T,k I L K,k I J I,k L K T,k D F G,k M D K,k L O S,k D D A,k L I D,k L I F,k G S K,k I D K,k L I Q,k G S B,k G R S,k K Q F,k E A D,k K B S]),
  ([N E J K,N A B F,P J K O,P G I L],[k M L L,k M L O,k L D S,k F D O,k K K S,k L S D,k K J Q,k L L L,k F L I,k B S T]),
  ([N A B F,P J K O,P M O S,P G I L],[k M L O,k M G A,k K S K,k L D S,k K G I,k B R R,k O K A,k J A F,k G F F,k K S S,k K S T,k J R L,k J M R,k K Q I]),
  ([P E J K,P B D G,N K M O,P F J M,P O S T,P O R S,N I L R,N F Q T,P A B F,P J K O],[k M L L,k M L O,k F D O,k K K A,k M G I,k K S Q,k M G A,k K S K,k G F F,k K R G,k J R L,k I J G,k L Q K,k D M I,k E A D,k J R G,k J R R,k I A T,k G J T,k K O D]),
  ([N M O S,N G K R,P D E J,P B D G,P G I S,N K M O,P F J M,N I L R,N F Q T,P E J Q,P A B F,P G I K],[k L O E,k L Q K,k D S G,k D M L,k K R G,k E A D,k L F D,k I J I,k L T F,k D F D,k A O F,k I B F,k J R I]),
  ([P M Q T,N F Q T,P F M Q],[k B A D,k B A B]),
  ([P E F Q,P A B F,P J K O,N A G I],[k L G R,k K O Q,k M L L,k M L S,k M L O,k M L M,k K M I,k M L T,k K E S,k A Q L,k E D L,k L D S,k F D O,k K K S,k L S D,k D B R,k K K A,k M G A,k K S K,k L S E,k M E R,k L I K,k B I Q,k K I T,k D A D,k A L J,k K S R,k K S S,k K S T,k M I D,k M I E,k M I I,k M J B,k B F M,k D S O,k D S R,k B J S,k O J O,k D A G,k J M T,k B Q B,k K E R,k L I B,k O J T,k J R O,k I T B,k A I F,k B S T,k D B J,k K G T,k O K D,k K J Q,k L A I,k G L F,k O K E,k J M S,k J R L,k D J E,k O K F,k K B S,k E A D,k L Q M,k M J G,k J M J,k B I J,k F Q S,k D D A,k E F Q,k D F G,k G F I]),
  ([N F Q S,P L R S,P B D G,N E F Q,N B F K,P J K O],[k M L L,k M L O,k M L T,k K M I,k L D S,k F D O,k K K S,k L S D,k M J B,k M J G,k J M J,k B J S,k F Q S,k D D A,k D F G,k M D K]),
  ([P M Q S,P F J L,N M Q R,P Q R T,P D G K,P B D G,P A B F,P J K O,P G I L],[k K O Q,k M L L,k M L O,k F D O,k M G A,k B I Q,k O B K,k E E F,k D M M,k I J I]),
  ([P O R S,N R S T,N F Q T,N E F Q,P A B F,P J K O,P G I L],[k M L L,k M L S,k M L O,k M L M,k L D S,k F D O,k K K S,k L S D,k D B R,k I T T,k M K E,k D E T,k J A F,k L L L,k D B F,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k M G A,k L I K,k L G D,k L I L,k K G B,k D S Q,k E A D,k B O T,k J R M,k O K I,k B A O,k M T L,k O K J,k O B G]),
  ([N R S T,N F Q T,N E F Q,P A B F,P J K O,P G I L],[k K O Q,k M L L,k M L S,k M L O,k L D S,k F D O,k K K S,k L S D,k D B R,k I T T,k M K E,k D E T,k J A F,k L L L,k D B F,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k B I Q,k K Q Q,k L I O,k O K K,k E B E,k E A R,k M I I,k G S A,k E E L,k I L K]),
  ([P F Q R,P R S T,P D G K,N F Q T,P B D G,P A B F,P J K O,P G I L],[k M L L,k M L O,k M L M,k F D O,k M G A,k L I K,k J R S,k B A K,k B A J,k B A R,k M J J,k D S R,k O J O,k B Q B,k O G K,k J R O,k E E E,k L I D,k I J I,k D M O]),
  ([N F Q T,N E F Q,P A B F,P J K O,P G I L],[k M L S,k M L L,k M L O,k M L M,k L D S,k F D O,k K K S,k L S D,k J A F,k L L L,k D B I,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k D B R,k I T T,k M G A,k M K E,k O K F,k D E T,k O K L,k O K M,k M I I,k D S O,k D S Q,k K B S,k B Q D,k K Q A,k L O B,k G Q A,k K R G,k J R L,k L I B,k I J I,k D M L]),
  ([N G K M,P J K M,N M Q R,P O R S,P R S T],[k L I B,k D M K,k D M M,k K B S,k L I F]),
  ([N K O R,P D G K,P R S T,P B D G,P A B F,P J K O,P G I L],[k M L L,k M L O,k M L M,k M G A,k K S K,k F D O,k L I J,k D S O,k D S Q,k B O Q,k B Q D,k F K K,k L I M,k O J O,k O K Q,k I J I,k E E G,k K R G,k K B S,k D J E]),
  ([P B F M,P K O R,P R S T,P A B F,P J K O],[k M L O,k M L M,k M G T,k M I I,k M G A,k K S K,k E E E,k K R G,k A G J,k A G K,k D J F,k E E M,k E E Q,k I D K,k M J J,k D S R]),
  ([N K O S,N M Q R,P K O R,P R S T,N E F Q,P A B F,P J K O,P G I L],[k M L L,k M L O,k M L M,k K M I,k O K S,k K E S,k A Q L,k F K G,k K Q F,k M I I,k L D S,k F D O,k K K S,k L S D,k J A F,k L L L,k D B F,k B S T,k K J Q,k L S E,k K J O,k K J M,k K K A,k M E R,k D S R,k B J S,k O J O,k O J T,k A M T,k J A D,k L T I,k E B F,k D D T,k F J J,k E I I,k G L L,k I G E]),
  ([N M Q R,P D G K,P R S T,N E F Q,P A B F,P J K O,P G I L],[k M L L,k M L O,k K M I,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k O K R,k B I R,k L I S,k B K B,k M I I,k J A F,k K J Q,k L D S,k F D O,k K K S,k L S D,k M E R,k O K T,k M J J,k L I M,k E E Q,k K Q I,k A G L,k I R A,k I Q F,k M A K,k L K T,k G S Q,k K K B,k D F L,k D B S,k J A A,k G L I,k E B F,k F J J]),
  ([P D G K,P R S T,P A B F,P J K O,N A G I],[k K O Q,k M L L,k M L O,k L D S,k F D O,k K K S,k L S D,k K I T,k O K G,k J A F,k L L L,k D B F,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k M G A,k B I Q,k K J A,k O K R,k B I R,k L I S,k O K S,k I J I,k B B D,k O L A,k L F R,k F K K,k B F I,k K Q M,k D S S,k G Q O,k L I Q,k L I D,k O I E,k O J O,k F Q M,k M J J,k L I M,k K K B,k E E Q,k K Q I,k G F A,k I Q F,k D B S,k G S Q]),
  ([P R S T,P A B F,P J K O,N A G I],[k K O Q,k M L S,k M L L,k M L O,k L D S,k F D O,k K K S,k L S D,k K I T,k O K G,k J A F,k L L L,k D B F,k K J Q,k D B R,k I T T,k K E S,k A Q L,k E D L,k L S E,k K J M,k M F F,k K S D,k M E R,k B I Q,k O L B,k D E R,k D E T,k D E S,k M I I,k B I R,k O K S,k M K G,k M J J,k L I M,k L I S,k L T F,k K T B,k E E Q,k K Q I,k D F D,k A G L,k M B O,k G L A,k M A K,k G L G,k F J J,k K Q M,k L Q Q,k L I Q,k J B G,k O I E,k G B D,k K I F,k F Q O,k O I Q,k K K F,k K E Q,k G Q A,k F J I,k L I B,k L Q O,k D E Q,k J D E]),
  ([P J K M,N I O T,P I O Q,N D G K,P Q R S,P B D G,N E F Q,P J K O],[k M L L,k M L S,k M L O,k L D S,k F D O,k K K S,k L S D,k D B R,k I T T,k D E R,k L I L,k K Q F,k K G I,k L G J,k L I B,k M O L,k D E Q,k L Q J,k I T S]),
  ([N K R S,N D G K,N R S T,P B D G,N E F Q,P J K O,P G I L],[k M L L,k M L S,k M L O,k L D S,k F D O,k K K S,k L S D,k D B R,k I T T,k D E R,k L I L,k E A R,k K G G,k K Q Q,k L R E,k K G F,k B G L,k O L E,k K M K,k G Q A,k I D B,k K Q D]),
  ([N D G K,N R S T,N E F Q,P A B F,P J K O,P G I L],[k M L S,k M L L,k M L O,k K Q Q,k L D S,k F D O,k K K S,k L S D,k J A F,k L L L,k D B F,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k D B R,k I T T,k L S E,k K J M,k K K A,k M F F,k K S D,k M G A,k D E R,k D E T,k M I I,k L I L,k M K J,k E E L,k K Q F,k E A R,k K T D,k I M O,k A G J,k K G G,k I J G,k G Q K,k O L F,k J D L,k G D F,k K I F,k O I Q,k L L A,k K E Q,k K K F,k F J E,k G Q A,k L Q J,k L I B,k I T S,k D E Q]),
  ([N G K M,P I L M,P I O Q,P J K M,N R S T,N E F Q,P A B F,P J K O,P G I L],[k K O Q,k M L L,k M L O,k L F O,k E B J,k L I G,k L D S,k L S E,k K J M,k J A D,k O L G,k F D O,k K K S,k L S D,k J A F,k L L L,k D B F,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k B I Q,k G Q O,k G R M,k G R L,k L I E,k E A R,k E A D,k O B G,k I D E,k O K I,k L I R,k E E O,k I M O,k I L K,k L K T,k G S M,k D F F,k D D A,k M D K]),
  ([P I L M,P I O Q,P J K M,N R S T,N E F Q,P A B F,P J K O,P G I L],[k M L L,k M L S,k M L O,k O L G,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k L D S,k F D O,k K K S,k L S D,k D B R,k M G A,k L F O,k E B J,k O L I,k I T S,k I J I,k E E F,k E E I,k L Q M,k M G Q,k E A D]),
  ([P G K M,N I K M,P D G K,P B D G,N E F Q,P A B F,P J K O],[k M L L,k M L O,k M L S,k L D S,k F D O,k K K S,k L S D,k D B R,k M G A,k I T S,k I J I,k D S I,k E E E]),
  ([P B F Q,P Q S T,N R S T,N E F Q,P A B F,P J K O,P G I L],[k M L O,k B Q K,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k E E M,k E E O,k M I E,k O K I,k E A D]),
  ([P I O Q,P J K M,N R S T,N E F Q,P A B F,P J K O,P G I L],[k M L L,k K O Q,k L G R,k M L O,k O L G,k B I Q,k K Q Q,k L I O,k L D S,k F D O,k K K S,k L S D,k J A F,k L L L,k D B F,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k O L J,k B F D,k O L K,k G Q O,k L I D,k L I E,k D T G,k O B G,k L I R,k O L L,k I M O,k I L K,k L K T,k G R S,k K K B,k E A D,k J A A,k G S M,k D D A]),
  ([N I O Q,N R S T,N E F Q,P A B F,P J K O,P G I L],[k M L L,k K O Q,k K M G,k M L O,k O L G,k B I Q,k K Q Q,k L I O,k B K A,k K E S,k A Q L,k E D L,k K G I,k M D M,k O J L,k K G T,k L D S,k F D O,k K K S,k L S D,k L I J,k K G A,k K G G,k E A Q,k B G R,k E A R,k L I R,k O L L,k E A D,k M K T,k I M O,k I L K,k G S M,k L K T,k D D A,k D F F,k M D K]),
  ([P A B F,P J K O,N A G I],[k K O Q,k M L L,k M L O,k L D S,k F D O,k K K S,k L S D,k K E S,k A Q L,k B I Q,k K G I,k K I T,k E D L,k O K G,k M D M,k J A F,k O J L,k L L L,k K G T,k D B F,k O L D,k K Q Q,k L I O,k O L G,k O L O,k O L M,k K M M,k G Q A,k K Q A,k B K F,k M I I,k L I L,k E E L,k E A R,k I L K,k G S A]),
  ([P J K O,N A G I],[k M L L,k M L J,k M L O,k K I T,k M G A,k F D O,k K S K,k K J I,k O L Q,k A A R,k O K A,k O K B,k E Q R,k K Q B,k A F B,k I T B,k B R G]),
  ([N M Q R,P F M Q,N K M R,N K M Q,P B F M,P B E J,P E J K,P K O R],[k L Q J,k B K L,k K Q F,k K Q G,k K M T,k I A M,k E Q T,k F A A,k I B T])
]
private def rs28 : List (List Lit × List Cid) := [
  ([P F M Q,N K M R,N K M Q,P B F M,P B E J,P G I O,P E J K,N G J K,N J K O],[k K M S,k K M R,k O L S,k E T S,k E T T,k K Q M,k O G A,k G Q E,k E Q S]),
  ([P J K Q,P Q R S,P M Q R,N F M Q,P B E J,P A D E,P E J K],[k G G Q,k I O Q,k L R O,k E F J]),
  ([N E G I,P E J K,P J K M,N G J K,N E F K,N A B F,N J K O],[k M L J,k K K A,k K T S,k A I I,k K K S,k A A R,k B S T,k D B I,k D B F,k B R G,k A F D,k I J S,k E Q L,k E Q Q,k E Q M,k E Q O,k O L T,k L O D,k M G F,k M F Q,k B S D,k K G G,k K Q M,k K Q O,k M K R,k K O L,k O M A,k K M T,k K B D,k E T L,k E A R,k L M J,k G G E,k M K Q,k D D S,k A J A]),
  ([P E G I,P I L M,P G I L],[k M E I,k K S B,k I T B,k G E A,k K S K,k M G F]),
  ([N I O Q,N F K Q,N R S T,P M Q S,N E L O,N K M S,P E K M,N G L O,N D F J,N D K L,N E G I,N E F L,N A B F],[k M K O,k K G G,k E A Q,k E A R,k M K Q,k K O I,k D J A,k D K G,k D D S,k M F I,k F S R,k A J B,k B S T,k I E S,k F M G,k E F L,k M B L]),
  ([P Q R S,N J K Q,N K M T,N K M S,P E K M,P B F K,N I L Q,N G L O,N E J K,N D F J,N D K L,N E G I,N B F G,P I L M,N A B F],[k M L R,k K O A,k B K R,k L M O,k K M T,k A Q E,k K S I,k M K R,k K B D,k E T K,k D K R,k K T Q,k O M E,k M F B,k G I T,k D B F,k B T D,k F L A]),
  ([N J K Q,N K M T,N K M S,N I L R,P E K M,N I L Q,N F M Q,N E J K,N D F J,N D K L,N E G I,N B F G,P I L M,N A B F],[k M L T,k M G F,k B S D,k M F S,k O M F,k K Q M,k K Q Q,k M F Q,k G I T,k M L F,k D B F,k D K S,k F L A,k K T Q,k B T D]),
  ([N G I O,N D E I,N E G I,N B F G,N A B F],[k D B F,k A M B,k F L A,k A M A,k B T D]),
  ([P D E G,N I O R,P Q R S,P J K Q,N K M S,N J M Q,N G L O,P E G J,P G L M],[k L S D,k K T F,k K T L,k M B K,k D M J,k D K G,k F A R,k M K Q,k E A R]),
  ([P E F M,N I K Q,N F M Q,N E J K,P J K M,P E G J,N D K L,P G L M,P I L M,N A B F,P G I L],[k M L T,k K M G,k M F O,k M F S,k K J Q,k L A O,k O M D,k M E I,k K S B,k L D J,k M E F,k A L I,k K S L,k K S M,k K S O,k A L L,k L A F,k M G Q,k M I R,k M K A,k O M G,k M I A,k M I S,k B K A,k D S S,k D T A,k D K R,k K T Q,k O M I,k M G R,k O M J,k B S T,k D B J,k F L I,k L R O,k L O F,k M B K,k E F L]),
  ([P J K Q,P Q R S,N I O R,P B F J,P E L M,P A D E,N E L O,P M Q R],[k L E A,k M B K,k F A R,k E F J,k E A R,k I E T,k M K T,k D D S]),
  ([N D E G,N E L O,P M Q S,P M Q R,N F M Q,P D E J,N G M O,P J K M,N E G I,N E F L,P G L M,N A B F],[k D D B,k B S T,k D B F,k A M Q,k F L I,k M F Q,k L D Q,k L D R,k K G G,k K Q M,k M K O,k E A Q,k O M L,k K M T,k K B D,k E A R,k M K Q,k D J A,k D D S,k F M G,k I E T,k M B L,k E F L]),
  ([P Q R S,P K Q R,N J M R,N O R S,N K M T,N K M S,N G J M,N I L Q,N E G I,N B F G,P I L M,N A B F],[k M K R,k K B D,k D K R,k E A R,k K T Q,k G R F,k O M I]),
  ([N Q R S,N I L R,N K M T,N F M Q,N E G I,N B F G,P I L M,N A B F],[k K Q M,k K Q Q,k M F Q,k M L F,k O M I,k D K S,k K T Q]),
  ([N F M Q,N G J K,P I L M,N A B F,N A G I],[k L G R,k M L R,k M L J,k M L S,k M L T,k O L R,k K I T,k M E I,k K S B,k G Q A,k O M D,k O M B,k K J Q,k B D A,k B B T,k L I B,k B E A,k K K S,k K D B,k K D D,k A B B,k B S M,k A A R,k B R G,k K D G,k A E O,k L D E,k A Q E,k K S I,k L D J,k K J A,k B B F,k M E F,k D A D,k M F S,k M F M,k M F O,k O M K,k D J G,k D J I,k L M K,k O M M,k L S D,k K T F,k K T L,k L D O,k L D Q,k L D R,k E S S,k D K G,k D K J,k M K Q,k L Q S,k E T A,k G R E,k O M Q,k M K R,k O M O,k D K R,k K M T,k K T Q,k O M J,k O M I,k G R F]),
  ([P A B E,N A B F],[k M L J,k A A R]),
  ([N A D F,P A D G],[k L A M,k A B T]),
  ([P A D I,N A D J],[k K J D,k A D B]),
  ([P A E I,N A E J],[k K J D,k A D I]),
  ([P A G I,N A G J],[k K J D,k A D R]),
  ([P B F J,N B E J],[k M L J,k A E S]),
  ([P B F J,N B G J],[k M L L,k A F I]),
  ([P B F G,N B F J],[k M L L,k A F J]),
  ([P B F G,N B F M],[k M M A,k A F K]),
  ([P B K L,N B K M],[k K M D,k A G T]),
  ([P B K L,N B K O],[k K M E,k A I A]),
  ([P D E I,N D E J],[k K K E,k A I O]),
  ([N D G K,P D G L],[k M L S,k A K I]),
  ([N E J L,P E F L],[k K S A,k A L E]),
  ([N F J L,P E F L],[k K S A,k A L G]),
  ([P E G I,N E G J],[k K L A,k A L O]),
  ([N E I L,P E J L],[k K F G,k A M S])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P E K L,N E K O],[k K M E,k A O G]),
  ([P G J L,N F J L],[k M L T,k A O S]),
  ([P F J Q,N F G Q],[k M L L,k A O T]),
  ([P F J M,N F L M],[k K O G,k A R A]),
  ([P F J L,N F J M],[k K O G,k A R B]),
  ([P F K L,N F K M],[k K M D,k A R S]),
  ([P F K L,N F K O],[k K M E,k A R T]),
  ([P F K L,N F K T],[k K M J,k A S A]),
  ([P F K O,N F K Q],[k M L O,k A S M]),
  ([P F L O,N F L Q],[k K Q E,k A T L]),
  ([P F M O,N F M Q],[k K Q J,k A T M]),
  ([P G J M,N G L M],[k K O G,k B D I]),
  ([P G J L,N G J M],[k K O G,k B D J]),
  ([P G L Q,N G O Q],[k K Q E,k B E F]),
  ([N I L M,P I K M],[k L G R,k B F D]),
  ([N I L Q,P I K Q],[k L G R,k B F F]),
  ([P J M Q,N J L Q],[k K O G,k B J B]),
  ([P L M Q,N J L Q],[k K O G,k B J E]),
  ([P J L O,N J L Q],[k K O Q,k B J G]),
  ([P L M Q,N K M Q],[k K M F,k B J O]),
  ([P L O R,N K O R],[k K M G,k B J R]),
  ([P L O T,N K O T],[k K M J,k B J T]),
  ([P L Q R,N K Q R],[k K M G,k B K A]),
  ([P L R S,N K R S],[k K M I,k B K B]),
  ([P K M O,N K M Q],[k M L O,k B K D]),
  ([N A B G,N B G K],[k M L S,k B S M]),
  ([N A D G,N D G K],[k M L S,k B T K]),
  ([N A E G,N E G K],[k M L S,k B T T]),
  ([N A G I,N G I K],[k L G R,k D A D]),
  ([N D E G,N E G K],[k M L S,k D B R]),
  ([N D E I,N E I K],[k L G R,k D D F]),
  ([N F J L,N J L O],[k K S A,k D I A])
]
private def rs30 : List (List Lit × List Cid) := [
  ([N F J L,N J L Q],[k K S A,k D I B]),
  ([N F J L,N J L R],[k K S A,k D I D]),
  ([N F J M,N J M O],[k K S A,k D I E]),
  ([N F J M,N J M Q],[k K S A,k D I F]),
  ([N F J M,N J M R],[k K S A,k D I G]),
  ([N F J Q,N J Q R],[k K S A,k D I I]),
  ([N E G I,N G I K],[k L G R,k D J K]),
  ([P B F K,P A B F,P F K O],[k M L O,k E D L]),
  ([P G K O,P A E G,P E G K],[k M L O,k E G E]),
  ([P B F G,P G J K,P J K M],[k M L L,k E R L]),
  ([P B F G,P L M Q,P G L M],[k M L T,k E R M]),
  ([P B F G,P G L M,P L M R],[k M L T,k E R O]),
  ([P B F J,P J K O],[k M L O,k L D S]),
  ([P K M Q,P G J K,P J K M],[k M L L,k F D J]),
  ([P K M R,P G J K,P J K M],[k M L L,k F D K]),
  ([P K M S,P G J K,P J K M],[k M L L,k F D L]),
  ([P K M T,P G J K,P J K M],[k M L L,k F D M]),
  ([P G J K,P J K O],[k M L L,k M L O,k F D O]),
  ([P G J K,P J K Q,P K Q R],[k M L L,k F D Q]),
  ([P K Q S,P G J K,P J K Q],[k M L L,k F D R]),
  ([P K Q T,P G J K,P J K Q],[k M L L,k F D S]),
  ([P J K R,P K R S,P G J K],[k M L L,k F D T]),
  ([P J K S,P K S T,P G J K],[k M L L,k F E B]),
  ([P G J L,P L M Q],[k M L L,k L G G]),
  ([P G J L,P L M R],[k M L L,k L G I]),
  ([P G J L,P J L O],[k M L L,k L G J]),
  ([P J L R,P L R S,P G J L],[k M L L,k F E I]),
  ([P G J M,P J M O],[k M L L,k L G K]),
  ([P M R T,P G J M,P J M R],[k M L L,k F E M]),
  ([P G J Q,P J Q R,P Q R T],[k M L L,k F E R]),
  ([P G K M,P K M O],[k M L K,k L G O]),
  ([P G K Q,P K Q R,P Q R S],[k M L K,k F F B])
]
private def rs31 : List (List Lit × List Cid) := [
  ([P G K Q,P Q R T,P K Q R],[k M L K,k F F D]),
  ([P K Q S,P G K Q,P Q S T],[k M L K,k F F E]),
  ([P L M Q,P M Q R,P G L M],[k M L T,k F F G]),
  ([P M Q S,P G L M,P L M Q],[k M L T,k F F I]),
  ([P L M R,P M R S,P G L M],[k M L T,k F F K]),
  ([P L O R,P G L O,P O R S],[k M L T,k F F M]),
  ([P L Q R,P G L Q,P Q R S],[k M L T,k F F O]),
  ([P L R S,P G L R,P R S T],[k M L T,k F F Q]),
  ([P G M Q,P M Q R,P Q R S],[k M M A,k F F R]),
  ([P G M Q,P M Q R,P Q R T],[k M M A,k F F S]),
  ([P G M Q,P Q S T,P M Q S],[k M M A,k F F T]),
  ([P L M Q,P M Q S,P I L M],[k M L Q,k F G I]),
  ([P M R T,P L M R,P I L M],[k M L Q,k F G K]),
  ([N B G K,P D I L,P B D I],[k M L S,k F R G]),
  ([N A F Q,P A J K,P J K O],[k M L O,k I G L]),
  ([P B F I,N B K M,P I L M],[k M L Q,k I K S]),
  ([N B M Q,P B F I,P I L Q],[k M L Q,k I O S]),
  ([N B M R,P B F I,P I L R],[k M L Q,k I R I]),
  ([N F K M,P G J L],[k M L L,k M E J]),
  ([N F J Q,P L M Q,P I L M],[k M L Q,k J F L]),
  ([N F K Q,P L M Q,P G L M],[k M L T,k J G A]),
  ([N F K Q,P G L O],[k M L T,k M F D]),
  ([P L M Q,N F K Q,P I L M],[k M L Q,k J G D]),
  ([P J K Q,N F M Q,P G J K],[k M L L,k J G R]),
  ([N F M Q,P G J O],[k M L L,k M F R]),
  ([N F M Q,P G L O],[k M L T,k M F S]),
  ([N F K R,P L M R,P G L M],[k M L T,k J I Q]),
  ([N F K R,P L M R,P I L M],[k M L Q,k J I R]),
  ([N F K R,P I M Q,P M Q R],[k M L R,k J I S]),
  ([P G J L,P J L R,N F M R],[k M L L,k J J I]),
  ([P J K R,P G J K,N F Q R],[k M L L,k J J T]),
  ([P G J O,P J O R,N F Q R],[k M L L,k J K A])
]
private def rs32 : List (List Lit × List Cid) := [
  ([P L M R,N F Q R,P G L M],[k M L T,k J K B]),
  ([P G L O,P L O R,N F Q R],[k M L T,k J K D]),
  ([P G M O,P M O R,N F Q R],[k M M A,k J K E]),
  ([N F K S,P G L R,P L R S],[k M L T,k J K R]),
  ([P G J O,P J O S,N F Q S],[k M L L,k J M G]),
  ([P G K R,P K R S,N F Q S],[k M L K,k J M I]),
  ([P G L R,N F Q S,P L R S],[k M L T,k J M J]),
  ([P G J Q,P J Q S,N F R S],[k M L L,k J O K]),
  ([P L O S,P G L O,N F R S],[k M L T,k J O L]),
  ([P J K T,N F R T,P G J K],[k M L L,k J R T]),
  ([P B F J,P Q R S,P F K Q,P F M Q,P J K M,P F J M,P K O R],[k A F Q,k L D M,k O B F,k E T S,k L Q J,k K Q F,k K Q G,k I A M,k I B T,k F A A]),
  ([N B F J,P D E J,P E G J,N E G I,N A B F],[k L S D,k F L I,k B S T]),
  ([N G J K,P I L M,N A B F,N A G I],[k K I T,k O M D,k M E I,k K S B,k L F M,k M E F,k O L R,k K M S,k K M R,k K K S,k G Q A,k O M B,k K J Q,k O M R,k A S E,k Q D M,k A F Q,k L D O,k Q D L,k K Q M,k K Q Q,k E B F,k A T R,k E T T,k F A B,k O G A,k L Q O,k L D T,k K G E,k B G J,k G Q E,k D A I]),
  ([P B F J,P M Q R,N Q R S,P F M Q,P G J K,P F K M,P F J M],[k A T R,k K Q Q,k A S E,k K D M,k A F Q,k E T G,k E T T,k F A B,k K M L,k K G S,k O G J,k O S R,k K O A,k L Q O,k E T M,k K Q I,k B Q B]),
  ([N Q R S,P F M Q,P G J K,N E G I,N B F G,N L M Q,P F K M,P F J M,N A B G,N A B F,P G I M],[k E B F,k L F R,k Q D Q,k L S E,k B R R,k O M I,k O I E,k F K D,k E T T,k K M L,k L K K,k I K E,k B F B,k B S L,k D S B,k O T Q]),
  ([P M Q R,P B G M,N L Q R,P G K M,P D I L,P Q R S,P F M Q,P B D G,P I L M,N A B F],[k E T S,k F A E,k F O O,k I J I,k D A R,k O R L,k G B F,k F O I]),
  ([P J K M,P Q R T,P D I L,P Q R S,P F M Q,P G J K,P B D G,P I L M,P B G K,N A B F,P K O R],[k O S Q,k O S S,k B B S,k B B R,k M K R,k A G R,k Q D S,k L Q J,k K J E,k K Q F,k F O O,k I A M,k M T S,k F A A]),
  ([N B F J,P Q R S,P F M Q,P G J K,N E G I,N B F G,P F K M,P I L M,P B G K,N A B F,P K O R],[k O M S,k B R G,k A F E,k K D G,k L S E,k B R R,k L K D,k K J M,k O M I,k K I Q,k O I E,k Q D T,k K M K,k O T R,k L E M,k L D I,k G E R,k I I K,k F T O,k L S K,k F L T,k B T A]),
  ([P F M Q,P I L M,N A B F,N A G I],[k Q D O,k K I T,k O M D,k L D J,k L F M,k M E I,k M E F,k K D B,k K D D,k A B B,k O R K,k O L R,k K M R,k K J A,k A S E,k Q D R,k Q E A,k K D M,k Q D L,k L E M,k K M K]),
  ([P Q R S,N J M R,N E J K,N O R S,N A D E,N K M T,N K M S,P J K M,P B F K,N I L Q,N J K Q,N G L O,N D K L,N E G I,N B F G,P I L M,N A B F],[k L A O,k K M T,k O M F,k K B D,k M K R,k A O D,k E A R,k D K R,k G L E,k K T Q,k B T D]),
  ([P I L M,N A B F,N A G I],[k K D B,k K D D,k A B B,k O R K,k O M S,k K J A,k K I T,k M E I,k B B F,k L D J,k O M D,k B R G,k K D G,k A E O,k L D E,k Q D O,k Q E B,k Q B J,k Q B K,k M G F,k M G G,k B S I,k Q B I,k M F O,k B S D,k K M K,k E Q I,k O S S,k O S T,k O S R,k B B S,k D B O,k A M J,k F L A,k K T L,k A M I,k D K G,k D K J,k D K I,k B T F,k M K Q,k L Q S,k L Q O,k K T S,k O T O,k Q E D,k K Q Q,k O M Q,k F A B,k M G Q]),
  ([P G J K,N E G I,P J K M,N G I O,P R S T,P B F M,P E I L,N I K M,N A B F],[k O M S,k B R G,k K D G,k O S K,k O S T,k O S R,k E O B,k O M I,k M L F,k D S L,k F T D,k K O O,k F A B,k Q B Q]),
  ([P D E I,P M R S,P A D F,P F K M,N Q R S,N F K L,P E I L],[k K G Q,k B O Q,k K Q F,k K Q Q,k L T A,k F T A,k M B S,k I F A,k E F M]),
  ([P J K M,N Q R S,N F M Q,N A B F,N A G I],[k K Q M,k M F Q,k K Q Q,k B S I,k M G F,k Q E E,k K L B,k O Q R,k K I T,k K E R,k L A O,k A Q J,k K S B,k G E A,k D B F,k A M B,k B T R,k A M A,k Q E F,k K K S,k L S D,k F L Q,k L D O,k L D R,k D S L,k G T R,k D A K,k Q E G,k O M I,k B T D,k M B Q,k I E B,k E F M,k L R Q]),
  ([P B F G,P A E G,P D E G,P K M R,P R S T,N I L M,N A G I],[k K J A,k K I T,k O O G,k L T B,k M A E,k K R J,k F A O,k D T K,k L E G,k O S M,k O O Q,k K K T,k K K O,k F S R,k L B M,k L R M,k F M R]),
  ([N E G I,N Q R S,N F M Q,N A B F,N A G I],[k Q E I,k K M M,k K Q M,k M F Q,k D L E,k K Q Q,k K M A,k M G F,k B S D,k K D K,k Q B K,k Q E E,k K L B,k D B F,k B T R,k Q E J,k B R Q,k O M I,k L S E,k L T A,k O O J,k K R J,k L E O,k F A O,k G M M,k D T K,k L B M,k L E G,k F S S,k L A R,k L R M,k K O D,k O M T,k F M R,k E Q F,k B T L,k K K T,k I S R]),
  ([N Q R S,N F M Q,N A B F,N A G I],[k M G F,k Q E E,k K I T,k K M A,k K Q M,k K Q Q,k D L E,k M F Q,k D A G,k Q E I,k K M M,k Q E K,k L L K,k G E A,k K S E,k K S G,k M G M,k M J T,k D T K,k G T S,k F A O,k O D Q,k M A F]),
  ([P E G I,P Q R S,N F M Q,N I L M,N A G I],[k M G F,k K J A,k K I T,k L L K,k L L M,k G E A,k M G B,k K S B,k K S F,k D T G,k A Q J,k M I O,k K M L,k G T M,k F A L,k D A J,k L T R,k G G J]),
  ([N B K M,N J L O,P F J L,N E G I,P B G J,N A B F],[k O M S,k B R G,k A F B,k M A F,k M A G,k M A D,k D J T,k D D O,k Q D M]),
  ([P E G J,N B F J,N E F K,P J K M,N E G I,N A B F,N J K O],[k O M S,k B R G,k Q D M,k E Q I,k K J Q,k O M B]),
  ([N E G J,P J K M,P F J L,P Q R S,N F M Q],[k K K S,k M T R,k O S S,k K O L,k M K R]),
  ([P F J L,N E G I,P Q R S,P B G J,N F M Q,N I L M,N A B F,N J K O],[k O M S,k B R G,k M G F,k B S D,k K D L,k K L B,k O Q E,k L B A,k M G D,k M G B,k K O I,k K O K,k D T G,k Q E O,k F A L,k K M L,k A Q J,k K S B,k Q E R,k E Q I,k Q E Q,k O M B,k L D Q,k M K R,k M K Q,k K O L,k I Q A,k F A R,k E F J,k L R E,k E A R,k I E Q,k L E D,k G K Q,k G R B,k D B F,k B T R,k I D S,k F L Q,k B T D,k I F A,k F T A])
]
private def rs33 : List (List Lit × List Cid) := [
  ([N G I O,N J K R,P J K M,P E G J,N F M Q,N A B F,N A G I],[k O L R,k K E R,k A Q J,k K S B,k Q E E,k Q E L,k Q E M,k O M S,k B R G,k E Q I,k O M B,k K L B,k K D B,k K D D,k A B B,k Q B J,k B S K,k Q E S,k L A O,k F S S,k O R S,k K I T,k D A G,k D B F,k O M I,k G K Q,k L S R,k B T D,k K R I,k I D S]),
  ([N A B M,P A D E,N L O R,P J K M,N F J L,N F M Q],[k L R Q,k L R O,k F O B,k L M K,k D D S]),
  ([N R S T,P J K M,P E G J,N F M Q,N A B F,N A G I],[k O L R,k Q E E,k K D B,k K D D,k A B B,k Q B J,k B S K,k Q E L,k Q E M,k Q E S,k B R R,k L D Q,k M K O,k O Q R,k L D O,k B F L,k L D M,k D S J,k O M S,k B R G,k E Q I,k L A O,k O O Q,k Q B K,k B S O,k A F F,k D T B,k L E D,k Q E T,k M F Q,k G R B,k E A Q,k E A R,k M K Q,k D J A,k D K G,k F S R,k B S T,k Q F A,k E F L,k M B L,k M B J,k D D S,k F M G]),
  ([P J K M,P E G J,N F M Q,N A B F,N A G I],[k O L R,k Q E E,k K D B,k K D D,k A B B,k Q B J,k B S K,k Q E L,k Q E M,k Q E S,k B R R,k O Q R,k L D M,k L D R,k D S I,k Q F B,k F A R,k K B D,k M B K,k K M T]),
  ([P R S T,P K M Q,P J L Q,N E F L,P Q R S,N F M Q,N I L M],[k F K M,k F K T,k D J D,k D T G,k A T J]),
  ([P L M Q,P F L M,N F M Q],[k A T J,k A T K]),
  ([N J K M,N F J L,N E G I,P Q R S,N F M Q,N I L M,N A B F,P G I M],[k O O Q,k K K O,k Q F F,k D T G,k B R R,k O R T,k O R S,k Q B K,k K L B,k K M L,k K M M,k Q F E,k F A L,k B K K,k L T R,k O O J,k M A E,k L M K,k L T A,k O M I,k M F Q,k K G G,k K Q O,k E A R,k K B Q,k L E E,k J T O,k J T K,k O S D,k D J A,k D K G,k D D S,k L T T,k F S R,k B S T,k F M G,k F M Q,k M B F,k E F E]),
  ([N F M Q,N A B F,N A G I],[k Q E E,k K L B,k K D B,k K D D,k A B B,k O L R,k K J A,k Q B J,k Q B K,k B S K,k Q E L,k Q E M,k Q E S,k O Q A,k B R R,k Q F G,k L A O,k L D Q,k L D R,k Q F D,k F S S,k K K S,k A M G,k O S K,k Q B I,k D K G,k O M I,k K M T,k M K Q,k M F Q,k K B D,k E A R,k K G G]),
  ([N E G J,P B G M,N B F G,N D E I,N R S T,N J M O,P J K M,P F M Q,N I L M,N A B G,N A B F],[k K Q Q,k K E R,k A Q J,k O Q R,k O M S,k K K S,k D K B,k B R I,k O S Q,k O S S,k B B R,k O R D,k D S I,k G T L,k M K R,k B G A,k E T S,k F A E,k B G O,k K O L,k A G A,k I K E,k I J Q,k E A D,k B S D,k B S J,k O R M,k O R Q,k O T L,k O T K,k F O J,k F L A,k K O I,k G I O,k B T D,k L J J,k G K T,k E A R]),
  ([N R S T,P J K M,N A B F,N A G I],[k Q F I,k K E R,k A Q J,k A S E,k K S B,k O L R,k B I G,k K S K,k Q E E,k O Q R,k K D B,k K D D,k A B B,k O R K,k O M S,k K M R,k K I T,k K Q Q,k Q D L,k L S E,k L S I,k A B E,k B S S,k A G S,k A G Q,k Q F J,k Q E Q,k I T D,k L L L,k G E A,k K J B,k K K A,k A O E,k L J K,k L O M,k F L J,k A O D,k K T A,k J A S,k E A D,k M J G,k K S S,k M D Q,k I T J,k J A E,k E A A,k D S I,k J T G,k Q A K,k E T S,k K T D,k F O L,k I J S,k L T G,k B D Q,k B R L,k B R K,k F S Q,k J E L,k M D M,k B T J,k G R I,k K O I,k E A R,k L J J]),
  ([P Q R S,P J K M,N A B F,N A G I],[k Q F K,k Q F I,k K E R,k A Q J,k A S E,k K S B,k Q E E,k K Q A,k O Q R,k O L R,k K M R,k K I T,k Q D L,k F K K,k A B E,k D S I,k K I O,k O S Q,k L I F,k I M M,k K K S,k K B S,k F A D,k Q E Q,k K Q F,k G E A,k M I L]),
  ([P E G J,N B F J,P J K M,N A B F,N A G I],[k Q F L,k K G Q,k B O Q,k K Q F,k K Q M,k Q F K,k K E R,k A Q J,k K S B,k Q F I,k K S K,k Q E E,k O Q R,k O L R,k K I T,k Q E Q,k I T D,k L L L,k G E A,k K K A,k A O E,k L O I,k M I B,k F L J,k A O D,k K S R,k M D Q,k I T L,k B T J,k F S Q,k L T G,k L A J,k F A B,k D S L]),
  ([N B F J,P J K M,N A B F,N A G I],[k Q F L,k K E R,k A Q J,k Q F I,k K D B,k K D D,k A B B,k K J A,k L S I,k Q F M,k K K S,k O O R,k O S Q,k Q D R,k O R D]),
  ([P J K M,N A B F,N A G I],[k Q F I,k Q E E,k O Q R,k K E R,k Q F K,k Q F O,k A F Q,k L D M,k L D O,k D S I,k D S L,k A T R,k F A B]),
  ([P M R S,P R S T,P F J M,P B F J,P K M R,P F M Q,N I J M,P G I K],[k A F Q,k E S T,k K B I,k F A B,k L F K,k L E B,k A T R,k K F K,k K M T,k D R J,k B J K,k I O G,k D S B,k F A Q]),
  ([P Q R S,P B K Q,N E G I,N D F J,P B Q R,N F J L,P L M R,P R S T,P B F Q],[k F A D,k F A Q,k E F O,k Q B T,k K M T,k L S A,k K K T,k F S R,k B S T,k F O B,k L R T,k K J R,k G K E]),
  ([N M Q R,N D E I,N E G I,N D F J,P B Q R,P L M R,P R S T,P B F Q,P F J M,P B F J,P K M O,P M O S,N I J M,N A B F,P G I M],[k L E G,k O Q D,k K D M,k D R J,k I O G,k Q F S,k I A S,k E A I,k L D T,k M F A,k L D K,k K O A,k E T L,k O M I,k E T M,k I D K,k O F B,k K Q I,k O F E]),
  ([N D E G,P L O S,P K Q S,N Q R T,N E G I,P R S T,P B F K],[k D B F,k O F E]),
  ([P R S T,P F J M,P B F J,N A B F,N A G I],[k Q F I,k A R F,k A F R,k A F Q,k O Q D,k K D M,k Q F Q,k K M O,k K M M,k K M K,k Q E E,k K Q D,k K Q B,k K L B,k K F O,k K J A,k K I T,k O R O,k Q F R,k D T K,k D R M,k L E G,k I R S,k E T A,k L B D,k L L K,k F S S,k B O A,k K G R,k Q F T,k E T T,k E S R,k D R K,k F A A,k B K Q,k B Q B,k K Q I,k Q G A,k O F B,k B T R,k O M I,k Q E J]),
  ([P D E G,N D E I,N D F J,P L M Q,N J K R,N R S T,P B F J,P K M O,P M O R,N A B F],[k O O E,k L D G,k L E F,k K Q Q,k K D M,k F S R,k K K T,k Q B E,k O S L,k E T K,k O B F,k F L A,k K M T,k K A M,k B T D,k B T E,k E A R,k K T T,k G K Q]),
  ([N K Q S,P G I O,P E G J,P B E G,N J K R,N R S T,P K M O,P M O R],[k K O A,k K A M,k E Q J,k E A R,k G R B]),
  ([P F J M,P B F J,N A B F,N A G I],[k Q F Q,k K M K,k K D M,k L E M,k Q B B,k Q F I,k Q E E,k K Q D,k K Q A,k K L B,k K F O,k O M S,k K I T,k A F Q,k Q G B,k K Q Q,k I D B,k E T S,k L E D,k D T G,k D R J,k L E F,k E S S,k L B B,k I O G,k L L K,k F S T,k F S S,k O B G,k B R G,k Q G D,k D B L,k B S T,k D B F,k Q G E,k O B F,k E F G,k M F B,k L R L,k K G G,k G G F,k E A R,k K J R,k F A K,k F M Q,k O O J]),
  ([N D E G,N R S T,P F L M,N E G I,P J M O,P B F J,P K M Q,P K M O,N I L M,N A B F,P G I L],[k K Q D,k I D B,k L E D,k K Q Q,k O M S,k B R G,k K D M,k L E M,k Q B B,k K Q A,k A I G,k D B L,k B S T,k D B F,k A I F,k Q G E,k L E A,k O B F,k K O B,k M F B,k K G G,k K Q O,k E A R,k J T M,k K F A,k L E E,k A Q S,k B L R,k K B Q,k K S F,k O B G,k D T G,k G G F,k E T Q,k K J R,k F M G]),
  ([P O R S,P K Q T,P D E G,N R S T,P J M O,P B F J,P K M Q,P K M O,N I L M,N A B F],[k K Q D,k I D B,k L E D,k K Q A,k K L B,k F A K,k J T M,k O O J,k L A S,k L E E,k L T A,k B L R,k Q G D,k M Q I,k D T G,k K B Q]),
  ([N B F M,N G I O,P F L M,N E G I,P E I L,N A B F],[k O O I,k A G F,k O M I,k L S Q]),
  ([P K Q S,P D E G,N R S T,P F L M,N E G I,N F J L,P J M O,P B F J,P K M Q,P K M O,P F M Q,N I L M,N A B F],[k K Q Q,k K L B,k L E A,k O B F,k K O B,k Q G I,k E A R,k K G G,k M F B,k B T R,k Q G J,k E T S,k D T G,k L B L,k Q B E,k K K T,k F S R,k L S T,k F M R,k L R M,k K R J]),
  ([N R S T,P F L M,N E G I,N F J L,P J M O,P B F J,P K M Q,P K M O,P F M Q,N I L M,N A B F,P G I L],[k K Q D,k K Q A,k K L B,k K Q Q,k I D B,k L E D,k Q G G,k Q G K,k K O A,k K A O,k L A Q,k D T G,k F S S,k Q G D]),
  ([P J K Q,P D E G,P Q R S,P R S T,N F J L,P B F J,P K M R,N I L M],[k L A Q,k L E B,k M A R,k F S R,k K B I,k F A D,k K K T,k D T K,k Q B T]),
  ([P D E G,P Q R S,P L M Q,P R S T,N F J L,P B F J,P K M R,N I L M],[k Q G M,k K M T,k F A Q,k F K I,k M B G,k Q B E,k L S T,k K K T]),
  ([P K Q R,P A D E,P Q R S,P L M Q,P R S T,P F L M,P B E G,N A B G,N A B F],[k F A Q,k F K I,k I O I,k Q B F,k F M G,k B S O,k K J R,k A F F,k I O D]),
  ([P Q R S,P L M Q,P L O R,P R S T,P F L M,N E G I,N F J L,P B F J,P K M R,N I L M,N A B G,N A B F],[k O M S,k B R G,k Q G O,k B S T,k Q G Q,k K M T,k L A Q,k L E B,k M A R,k M B E,k K B I,k F A D,k D T K,k Q D A,k Q F S,k B S O,k I R T,k A F F,k F M G,k I R O,k K J R]),
  ([N M Q R,P R S T,P F L M,N E G I,N F J L,P J M O,P B F J,P K M R,P K M O,N I L M,N A B G,N A B F,P G I M],[k K Q A,k F K S,k K Q F,k K D M,k K Q B,k K L B,k D T G,k Q G R,k I A S,k E A I,k I A F,k L D T,k M E L,k M F A,k L D K,k K O A,k E T D,k L B F,k E T M,k I D K,k F S S,k K Q I,k O M I,k Q G A,k O F B])
]
private def rs34 : List (List Lit × List Cid) := [
  ([P G I O,P D E G,P K Q S,P I O Q,P K Q R,P F L M,P B F K],[k M F B,k E T L,k E T M,k O F B]),
  ([P D E G,P B F J,N A B F,N A G I],[k Q F Q,k K M M,k K J A,k K D B,k K D D,k A B B,k Q E E,k K M K,k Q G F,k O S B,k O Q E,k L L M,k L L R,k O O O,k K K O,k K I T,k Q F I,k K M L,k Q G L,k Q G S,k B K K,k L D T,k K O A,k F K K,k K Q M,k L B O,k A J K,k A T R,k K D M,k K D K,k K L B,k Q G T,k K F B,k B T R,k Q G J,k Q E J,k F A B,k O M I,k D T K,k L T A,k F S S,k K R J,k L A R,k L R M,k K O D,k O M T,k F M R,k E Q F,k B T L,k K K T,k I S R]),
  ([P B F J,N A B F,N A G I],[k Q F Q,k K M M,k K M L,k K M K,k Q F I,k Q E E,k K D B,k K D D,k A B B,k O M S,k K J A,k K I T,k K D M,k L E M,k Q B B,k Q G F,k O S B,k L L R,k O Q E,k L L M,k O O O,k B R G,k K K O,k Q G L,k Q G S,k F K K,k B K K,k K Q M,k L D T,k K O A,k Q I A,k D B L,k B S T,k D B F,k O F D,k M F B,k E Q K,k A S S,k K O D,k E T O]),
  ([P B F K,P K Q R,P G I O,N E G I,P F J L,P K M Q,P K M O,N I L M,N A B G,N A B F],[k O I E,k L E M,k E T L,k Q B B,k M F G,k M F B,k M F I,k B S J,k D T G,k K Q M,k Q E O,k F A L]),
  ([P K Q R,P E J K,N D E G,P G I O,N D G I,N E G I,P F J L,P K M Q,P K M O,N I L M,N A B G,N A B F],[k B S T,k O I E,k O R K,k O M S,k B R G,k A F E,k K Q A,k K K F,k L I Q,k E R F,k B L O,k K O A,k O D F,k B L R,k Q I D,k B S D,k B S G,k B S E,k B S F,k F L T,k L J L,k A T G,k F J T,k F K D,k G A G,k D T T,k K T D,k D T G,k F K I,k B L K,k J E G,k O T I,k E A R,k D B L,k G R B,k I I K]),
  ([N D E G,N E G I,N B F J,P K M R,P K M Q,P K M O,N I L M,N A B G,N A B F],[k L S I,k L S E,k O M I,k A I F,k O M S,k B R G,k B R R,k K Q D,k K Q B,k K Q A,k B S T,k F L I,k K J Q,k Q I E,k K M T,k B K K,k I A S,k D T G,k O T I,k B S J,k D B L,k A F B,k O B J,k L D G,k I M B,k K A M,k D D O,k K Q F,k J K L,k F A D,k I D B,k Q G E,k E R A]),
  ([N K Q R,P E I O,N A D E,N E G J,P D E G,P F J L,P K M R,P K M O,N I L M,N A B G],[k K K S,k K Q D,k K Q B,k K Q A,k K M T,k B K K,k I A S,k K G J,k B D D,k O T E,k O T D,k D T G,k B D M,k K B F,k K A M,k O T I,k K T M,k K Q G,k B S J,k D J T,k A M F,k I M K,k J K L,k B T E,k F A D,k K T T,k I D B,k E A R,k O T F,k G K Q]),
  ([N E G I,N B F J,P K M R,P K M Q,P K M O,N I L M,N A B G,N A B F],[k B R R,k L S I,k L S E,k K Q A,k K L B,k O M I,k O I E,k Q I F,k L S D,k F L A,k B T D,k Q I G,k O T T,k Q I D,k B S D,k B S E,k B S F,k L S K,k L J L,k F J T,k G I E,k G I B,k D T T,k K G G,k F K I,k E A R]),
  ([P B F K,P Q R S,P K Q R,P E G I,P F J L,P F M Q,N I L M,P G I L],[k L E L,k E T K,k G E A,k M F G,k K S F,k D T G,k J L Q]),
  ([N R S T,P L M Q,N O R S,N A E J,N B F K,N I J R,P Q R S,P K Q R,P E G L,P E G I,P F J S,P K M O,P M O R,N A B E,P G I L],[k D S F,k A R Q,k K T A,k J D D,k B R O,k E R E,k E A R,k J A T,k M D S,k J A O,k O J L,k K K B,k B T J,k F M T]),
  ([P Q R S,P K Q R,N A B F,N A G I],[k K I T,k K D B,k K D D,k A B B,k Q E E,k Q F Q,k K M K,k K M L,k K M M,k Q I B,k Q I I,k L L L,k K L B,k A L R,k B S B,k B R R,k Q F I,k K Q A,k O M S,k O R O,k B L L,k B L K,k L F L,k K F M,k Q I J,k B S E,k B S F,k F M B,k F J T,k F K B,k D T G,k Q I K,k F K I]),
  ([N B F K,P L Q R,N G I O,N Q R S,P E J K,N B F J,P K M R,P K M O,N I L M,N A B F],[k K Q Q,k B R R,k K Q B,k L S J,k B S D,k B S E,k L S L,k L J L,k F K A,k F K F,k K Q I,k O I L,k O J I,k B T J,k K K A,k F L J]),
  ([P K Q R,N A B F,N A G I],[k K I T,k K D B,k K D D,k A B B,k Q E E,k Q F Q,k K M K,k K M L,k K M M,k Q I B,k Q I I,k L L L,k B R S,k B S A,k B R R,k K J A,k O R O,k L F I,k K F K,k Q I L,k K G Q,k K M A,k K Q M,k K Q Q,k B O Q,k D S B,k K O R,k A R K,k K S R,k I T J,k I T K,k I T L,k D T T,k E A I,k Q I M,k L E L,k G E A,k K S G,k O D Q,k J Q L]),
  ([N A B F,N A G I],[k K D B,k K D D,k K J A,k K I T,k O M S,k A B B,k Q E E,k K Q A,k K Q B,k Q F Q,k K M K,k K M L,k K M M,k Q I B,k B R T,k Q I I,k O O R,k L L L,k Q I O,k K M T,k B K K,k I A S,k A Q O,k D T G,k K S D,k G E J,k L E M,k J K O,k F J T,k J Q B,k K S R,k K T A,k I T M,k M D L,k K K A,k O J L,k B R K,k F L J,k I M B,k B T J,k F A D,k J A T,k E A R]),
  ([P K M O,P E G I,N B F K,P Q R S,N I L M,P J K Q,N A G I],[k K E T,k A Q O,k K S D,k K J A,k G E J,k K I T,k L L L,k Q I Q,k K Q T,k L S E,k K J M,k A L R,k K Q A,k O R J,k J K O,k F K B,k K S R,k E E L,k D T G,k J A A,k M D L,k I M B,k K K B,k O J L,k F Q F,k K G T]),
  ([N E J L,N D J K,P B D G,N J K R,N B E J,N R S T,N G L O,N D E J,P F J L,P D I L],[k D D O,k F Q G,k F Q F,k K I F,k D F F,k G D L,k F I T,k E A R]),
  ([N E F Q,P J K M,P E G I,P Q R S,N I L M,N K Q R,N A G I],[k K I T,k L L L,k A O E,k A O D,k Q E M,k K S K,k O O R,k I T D,k K K A,k K J I,k K M T,k K T T,k K E T,k A Q O,k K S D,k G E A,k Q I Q,k K Q T,k L S E,k K J M,k A L R,k L L K,k K K F,k O Q R,k O R O,k M D Q,k I T I,k J A E,k M D K,k B F O,k D S T,k D S I,k J S I,k J T G,k E T T,k E I E,k A T R,k A T Q,k F K K,k K T B,k K T D,k I J S,k L T G,k E E L,k D T B,k F S Q,k J E G,k K G T,k A E M,k I L R,k Q I S,k M D M,k K O I,k L J J,k E A R,k J A T,k G D L,k B T J,k K I F,k F L E,k F Q J,k I F F]),
  ([P E G I,N B F K,P Q R S,N I L M,N K Q R,N A G I],[k K M T,k K E T,k A Q O,k K S D,k O L R,k K M R,k K I T,k G E A,k O Q G,k Q I R,k K M K,k Q I T,k K S R,k K S T,k M I L,k J R J,k K Q G]),
  ([N L O R,P J K M,P E F Q,P B D G,N B F K,P Q R S,N I L M,N B F J,N A G I],[k M A I,k K S S,k O Q R,k Q I Q,k O L R,k K M R,k K I T,k K Q F,k J O D,k O Q G,k F Q S,k K K B,k D F F,k Q B K,k O J Q,k J O G,k L S D,k D S I,k K K S,k O S Q]),
  ([P J K M,N K Q T,P E F Q,P B D G,N B F K,P Q R S,N I L M,N B F J,N A G I],[k M B I,k K S T,k K S S,k K S R,k K K F,k O Q R,k M I G,k M J A,k D S L,k Q J B,k M K Q,k M I L,k Q D A,k F Q S,k F Q T,k A K K,k K I F,k A J R,k D F R,k M I F,k B B M,k E A R,k F A R,k M L G,k J R Q,k D S I,k L O D,k D F L,k O S Q,k K S K,k G J Q,k K K S,k D B S,k L S D]),
  ([P E F Q,P B D G,N B F K,P Q R S,N I L M,P J K Q,N A G I],[k K Q A,k Q I Q,k K Q T,k L S E,k K J M,k K E T,k A Q O,k K S D,k K S R,k K S S,k K S T,k Q D B,k O J M,k M K F,k Q J D,k K M K,k K M M,k J K O,k K A M,k O Q F,k O I Q,k F R R,k F Q S,k K I F,k A K L,k K K B,k A J R,k Q B T,k M I F,k D T K,k E A R,k K B I]),
  ([N F Q R,N O R S,N E G L,P D I O,N D E L,P K M R,N E F Q,N I L M,N B F J,P J K Q],[k K Q F,k K J R,k G K E,k G K F,k Q D A,k D T K,k A J E,k D B S,k A I Q,k L S D,k G K D,k K K S,k E A R,k O T E,k K B I]),
  ([P M R S,P R S T,P L O R,N E G L,N J K M,N B F J,P J K Q],[k K M O,k K M M,k B L D,k K B I,k L I S,k O T E,k K K S,k G R D,k L S D,k D B S]),
  ([P R S T,N B F Q,P L O R,N E G L,P E L M,P G L M,N G J L,N J K M,N E F Q,P B D G,P Q R S,N I L M,N B F J,P J K Q],[k K E T,k O Q B,k F G B,k F J J,k Q J G,k D T K,k G K M,k G R J,k M A J,k I L J,k D B L,k K K A,k I T M]),
  ([N O R S,N F K L,N J K M,N B F K,P Q R S,N I L M,N K Q R,N A G I],[k K M M,k B K K,k D T G,k O T I,k Q I Q,k K M T,k K Q T,k L S E,k Q J A,k A I F,k K G T,k F Q S,k A K A,k K I G,k O R G,k D F J,k O Q Q,k K K B,k Q A D,k Q J E,k J A A,k K K F,k F Q T,k K I F,k L K Q,k K J R,k K Q D,k K M K,k I B M,k K I T,k K Q F,k Q J F,k E E L,k B A K,k I L O,k I L R,k A J R,k Q J I,k I D B,k E A R,k O B G,k G S A,k G D L,k B A L,k I L K,k O T F,k K T D,k G D F,k K K S,k J D L,k L S D,k O R Q]),
  ([N F K L,N J K M,N B F K,P Q R S,N I L M,N K Q R,N A G I],[k K M M,k B K K,k D T G,k K M K,k Q I Q,k K M T,k K Q T,k L S E,k Q J A,k A I F,k K G T,k K Q A,k K I T,k F Q S,k K K B,k Q A D,k Q J J,k K A M,k F K S,k L I R,k O B G]),
  ([N D E G,N E G L,P I O R,P K R S,N E F S,N B F Q,P B D G,N E G I,P D I L,N K Q R],[k O R Q,k D B F,k J D L,k G S A,k I L K,k I M A,k G D F,k F Q E,k K I F]),
  ([P G J K,P I O R,P K R S,N D J K,N B F Q,N G J L,P D I L,P J K Q],[k O T F,k I M K,k G D L,k F R E,k K I F]),
  ([N R S T,N D J K,N E F S,N B F Q,N O R S,P L M Q,P K M O,N E F Q,N E G I,N I L M,N B F J,N K Q R],[k O T I,k L S E,k A I F,k K G T,k K Q D,k K K F,k O R G,k K M T,k I D B,k E A R,k Q J M,k K K S,k L S D,k D B F,k Q J L,k G S D,k J A A,k I L L,k K K B]),
  ([P E G J,P L M R,N A F Q,N J Q R,P L O R,N B F Q,P L M Q,N E F Q,N E G I,N B F J,P J K Q],[k M A S,k M D L,k L S E,k A I F,k K G T,k L S D,k I T M,k B S T,k K K A,k I L J,k G R K,k G R J,k D B S,k K K B,k L K T,k F Q F,k I G D,k A B A,k F M M,k B R G,k K J R,k A F G,k I M E]),
  ([N J K M,N B F K,P Q R S,N I L M,N K Q R,N A G I],[k K M T,k Q I Q,k K Q T,k L S E,k Q J A,k A I F,k K G T,k Q J E,k K Q D,k K Q A,k K E T,k K M K,k K M M,k B K K,k D T G,k O T I,k Q J K,k O Q F,k J K O,k F J T,k J T D,k E E L,k L B S,k K Q F,k K T D,k M D A,k K I G,k I L R,k Q J O,k F J J,k E I I,k F K F,k D T K,k Q J Q,k K K S,k A M G,k I M K,k K K T,k Q J I,k L K R,k K J R]),
  ([N B F Q,N D E G,P L M Q,N J Q R,P L O R,P J K M,N E F Q,P B D G],[k O R D,k O S Q,k K K A,k I M M,k I L J,k L K T,k G R K,k K K B,k D B S,k J A A])
]
private def rs35 : List (List Lit × List Cid) := [
  ([P L M Q,N J Q R,P R S T,P L O R,P J K M,N E F Q,P B D G,N B F K,P Q R S,N B F J],[k O R D,k O S Q,k K K S,k L S D,k Q J S,k F A D,k Q D A,k M I L,k D B S,k F Q S,k J A A,k K K B]),
  ([P R S T,P L O R,P J K M,N E F Q,P B D G,N B F K,P Q R S,N I L M,N B F J,N L Q R,P J K Q],[k K E T,k F J J,k Q J T,k D T G,k F K K,k Q B K,k M G F,k Q B I,k F Q S,k K K S,k L S D,k O B L,k D B S,k K S O,k M K A,k J R B,k M L F,k G K A,k D F L]),
  ([P E G J,N J M Q,P M Q R,P I O Q,N E F Q,N E G I,P J K Q,P A B F],[k K Q T,k L S E,k A I F,k K G T,k L S D,k I T M,k D B F,k K K A,k M F Q,k G Q K,k E E E,k I J G]),
  ([P E G K,N E F S,N D G K,N B F M,P G K M,N E G J,P K R S,P I O R],[k I J Q,k J D L,k L K L,k G D F,k K I F]),
  ([N L M Q,P E O Q,P I O R,N R S T,P J K M,N E F Q,N E G I,P Q R S,N I L M,N K Q R,P A B F],[k K G G,k K E R,k K M T,k K Q T,k L S E,k A I F,k K G T,k K K F,k O Q R,k O R G,k D T G,k B G A,k L I D,k F J E,k B K K,k Q A J,k O Q S,k E A A,k B F L,k D T B,k Q K B,k K K S,k Q B I,k O T D,k G Q Q,k J O G,k E E E,k E I D,k J T G,k D T A,k I J I,k E E O,k I K E,k K T D,k M A M,k Q K D,k O R Q,k L T E,k G I L,k G I M,k B T D,k A I Q,k K J Q,k K I F,k F L M,k Q A Q,k I F G]),
  ([N O R S,P J K M,N E F Q,N E G I,N B F K,P Q R S,N I L M,N K Q R,P A B F],[k L I B,k K M T,k K Q T,k L S E,k A I F,k K G T,k O R G,k K Q F,k Q K A,k E A R,k D L B,k K E D,k Q K E,k O R D,k O S Q,k K K S,k L S D,k O R Q,k D B F,k I T S,k M I F,k G S A,k D E Q,k E E L,k I L K]),
  ([N B F Q,N K Q S,P L M Q,P K M Q,P L R S,N D E G,P J K M,N E F Q,P B D G],[k L I B,k O R Q,k I T S,k D E Q,k I M M,k I L K,k L K T,k G S M,k K K B,k D D A,k J A A]),
  ([P K M Q,N R S T,N D E G,P O R S,P J K M,N E F Q,N D G I,N B F K,N I L M,P J K Q,N A G I],[k K J A,k K Q B,k B M T,k L F T,k B G B,k E A D,k K G T,k Q I Q,k K I T,k L I D,k L I E,k D T G,k O B G,k L I R,k M K T,k Q K G,k E E O,k M J G,k Q D G,k F Q S,k D D A,k D F F,k M D K]),
  ([N F M Q,N D E G,P O R S,P J K M,P B D G,N B F K,N L Q R],[k Q B K,k M G F,k O B L,k F Q S,k K S M,k D F F,k M I R,k M K Q]),
  ([N K M Q,P E G J,P J K M,N E F Q,N E G I,N B F K,P Q R S,N I L M,N K Q R,P A B F],[k O R G,k K M T,k K Q T,k L S E,k A I F,k K G T,k Q K F,k L S D,k Q K J,k I T M,k K K A,k D B F,k B S T,k K E R,k O Q R,k O R D,k B F K,k D S I,k D S T,k F J E,k E E E,k A T R,k E I D,k I J G,k A T Q,k L O Q,k O B M,k E E L,k D B S,k L I R,k M K T,k K O I,k D F F,k M D M,k M A T,k L K T,k F Q F,k I F I,k A B A,k F M M,k B R G,k D D S,k A F G,k M A Q]),
  ([P E G J,N B F K,P Q R S,N I L M,N K Q R,N A G I],[k Q I Q,k Q J A,k K M T,k K Q T,k L S E,k A I F,k K G T,k Q J E,k Q J R,k Q K F,k K Q A,k L S D,k Q K K,k L I F,k Q K I,k K B S]),
  ([N B F K,P Q R S,N I L M,N K Q R,N A G I],[k O Q R,k Q I Q,k K M T,k K Q T,k L S E,k Q J A,k A I F,k K G T,k Q J E,k Q J R,k Q K F,k Q K L,k K K S,k Q B I,k O S Q,k O S S,k D S J,k D S I,k M K Q,k E E F,k Q A J,k K O I,k I K E,k O T K,k L K R,k D B L,k D D S,k L T E,k L M M]),
  ([P J K M,P F M Q,P G J K,P B F K,N I K M,P A B F],[k K E R,k A Q J,k O S Q,k A G A,k D S I,k E E E]),
  ([N E G J,P B D G,N F Q R,P B F K,N I L M,P J K Q,P A B F],[k K E T,k A Q O,k A G E,k E D Q,k E D O,k K Q D,k K Q B,k K Q A,k K K F,k O Q R,k K Q T,k K K S,k Q B I,k E O D,k B D D,k Q B R,k B D B,k K O D,k E D R,k Q K O,k K M K,k K M M,k E D F,k I B R,k K A M,k K B G,k Q B B,k E E O,k K Q F,k K O T,k D J T,k Q D E,k Q D F,k J K L,k F Q O,k L K M,k K I F,k D B L,k A K F,k K J R,k A J R,k K T I,k G K I,k M G L,k D T K,k E A R,k K B I]),
  ([N J K M,N I O R,P B D G,N F Q R,P B F K,N I L M,P J K Q,P A B F],[k K Q T,k Q K Q,k L S D,k K E T,k A Q O,k E D Q,k E D O,k K Q A,k K S D,k K M K,k K M M,k E D F,k K A M,k K Q F,k E A R,k Q D A,k K B I,k D B S,k D T K,k G E L,k M I K,k K K B,k F Q M]),
  ([P Q R S,N I L M,N K Q R,N A G I],[k O Q R,k K M T,k K E T,k A Q O,k K S D,k Q I Q,k K Q T,k L S E,k K I T,k Q K M,k L E L,k E D O,k I G O,k A G E,k G E A,k E E L,k A I F,k K G T,k Q K Q,k L S D,k D B F,k M I F,k Q K R,k K E R,k A Q J,k A G A,k E D G,k D S J,k D S I,k E E F,k E I R,k Q B K,k E A R,k M K T,k K O I,k D F F,k M G D,k F Q M]),
  ([N I L M,N K Q R,N A G I],[k K M T,k K E T,k K G J,k A R D,k K S J,k K K O,k Q I Q,k K Q T,k O R G,k O L R,k K M S,k O R O,k O Q R,k K Q B,k Q K S,k K Q Q,k I A S,k D S S,k D M R,k O G A,k D T T,k B Q J,k K M K,k B F K,k B G A,k F K J,k O S Q,k B O E,k K K S,k D S L,k L S D,k M I G,k O R Q,k K S R,k E E M,k L B T,k I T S,k I S D,k D E Q,k K G T,k I L K]),
  ([N Q R S,N K Q R,N A G I],[k K I T,k Q K T,k O M D,k L F M,k M E F,k Q I Q,k K M T,k K Q T,k L S E,k O R R,k O L R,k K M S,k O R O,k K Q M,k D S S,k L Q Q,k O G A,k E B F,k M F M,k K O J,k F J F,k Q A K,k E E E,k J R M,k O T K,k G I J,k K S T,k L T E,k Q K B,k D B L]),
  ([N E G J,P G I O,N D E G,P Q R S,P B D G,P I L M,P J K Q,P A B F],[k O R Q,k K K S,k D B L,k D B O,k D B Q,k Q B I,k O T D,k O Q A,k O T K,k B D B,k O I E,k K O I,k K O K,k M K T,k L R D,k K O R,k Q B S,k K S R,k E E L,k B A K,k A G J,k I L K,k I M A,k B A L,k L K L,k K T D,k K I D,k F T T,k I T S,k L Q J,k F K K,k E A R,k L R E,k Q K D]),
  ([P M Q R,P E G L,P L O R,P F M Q,P Q R T,N E F Q,P E G J,N K Q R,N A G I],[k Q K T,k K I T,k K M T,k I T M,k G Q A,k K G J,k I T O,k Q L A,k Q I Q,k K Q T,k L S E,k O M D,k A I F,k K G T,k K J A,k B B F,k M E F,k K J M,k O R G,k F J E,k F K K,k B O F,k Q A J,k E E E,k J T G,k Q K B,k M T E,k I J J,k K T D,k K G G,k D F J,k E A R,k J D O,k M K T,k E A B,k L I R]),
  ([N R S T,N O R S,N G K M,P J K M,P G I O,N L M R],[k E B J,k E A R,k L I G,k G R M]),
  ([P G L R,N J Q R,P D E J,P E G L,N E F Q,P Q R S,P A B F],[k G K A,k G L I,k E E L,k M A K]),
  ([N J L O,P F M Q,P Q R T,N E F Q,N D E G,N K Q R,N A G I],[k Q K T,k K I T,k Q I Q,k K M T,k K Q T,k L S E,k O M D,k A I F,k K G T,k Q L A,k D B F,k Q L B,k I T M,k G Q A,k M D J,k O R Q,k L F O,k L F M,k M E I,k K E T,k K O I,k B D K,k D B S,k Q L D,k L Q J,k E D G,k L I E,k L I F,k I T S,k J A E,k I D E,k K J Q,k Q L E,k F J J,k I D G,k Q L F,k D F L,k L K T,k F Q S,k I M M,k M I L,k E E L]),
  ([P D G L,P R S T,P J L O,P F M Q,P G I R,P Q R S,P B D G,P G L M,N B F J,P A B F],[k F Q M,k I J J,k K R G,k A G J,k E E G,k L O B,k E E L,k K B S,k J K L,k K Q F]),
  ([P L O R,N F Q R,N D G L,N M Q R,P R S T,P J K M,N E F Q,N D E G,N L M Q],[k L Q J,k Q D A,k L I F,k D B S,k I D G,k G K A,k D F L]),
  ([P O R S,N M Q R,P R S T,P J K M,N E F Q,P E G K,N A G I],[k O L R,k K M R,k O R O,k K B B,k O K Q,k L F G,k I T S,k D S I]),
  ([P R S T,P J L O,P F M Q,N E F Q,N D E G,N K Q R,N A G I],[k Q K T,k K I T,k Q I Q,k K M T,k K Q T,k L S E,k O M D,k A I F,k K G T,k Q L A,k D B F,k Q L B,k I T M,k G Q A,k K K A,k D B I,k O R Q,k K J A,k B B F,k L F M,k K E T,k F J J,k F K K,k Q L I,k Q L K,k K Q F,k L Q J,k Q L J,k L I F,k J A E,k E E L,k I D G,k K J Q,k I L J,k M A K,k D F L,k G R K,k G L I,k D B S]),
  ([N O R S,N R S T,P J K M,N E F Q,P E G J,P G I O,P E G K,P Q R S,N E G I,N L M R,P F J M,P J K Q,P A B F],[k K Q F,k Q L E,k E A R,k I T S,k K G G,k L Q J,k Q K B,k F J E]),
  ([P L O R,P O R S,N R S T,P J L O,N B F J,P J K Q],[k F I T,k M K T,k M T L,k L I R]),
  ([N F J L,N L O R,N R S T,P F M Q,N E F Q,N D E G,N K Q R,N A G I],[k K I T,k Q K T,k O M D,k D B F,k Q I Q,k K M T,k M E F,k L F O,k Q L A,k O R Q,k K Q T,k L S E,k A I F,k K G T,k Q L B,k I T M,k G Q A,k Q L M,k L G D,k K G B,k E A D,k L I B,k K K A,k O L R,k K M R,k F Q M,k M T L,k D F F,k L I R,k M D K,k D D A,k G S M,k Q D G,k E E O,k A G J,k I L K,k I J G,k D E Q,k L O Q,k I T S,k F J G,k I A M]),
  ([P M Q S,P Q S T,N L O R,P F M Q,P D G J,P B D G,P G L M,P F J M,P A B F],[k E E F,k F J G,k I J J,k I J G,k D F F,k L O Q]),
  ([P G L R,P D G K,N K Q S,P Q S T,P L R S,P B D G,P A B F],[k G S M,k Q D G,k I L K,k E E O])
]
private def rs36 : List (List Lit × List Cid) := [
  ([P Q S T,N L O R,P L R S,P O R S,P F M Q,N E F Q,N D E G,N K Q R,N A G I],[k Q K T,k K I T,k Q I Q,k K M T,k K Q T,k L S E,k O M D,k A I F,k K G T,k Q L A,k D B F,k Q L B,k I T M,k G Q A,k L I B,k K K A,k O R Q,k K J A,k B B F,k M E I,k M E F,k O L R,k K M R,k L I R,k Q L R,k I A M,k E D G,k I T S,k D E Q,k Q L S,k D D A,k M D K,k D F F,k L K T,k F Q S,k I M M,k M J G,k E E O]),
  ([P F M Q,P Q R T,N E F Q,N D E G,N K Q R,N A G I],[k Q K T,k K I T,k Q I Q,k K M T,k K Q T,k L S E,k O M D,k A I F,k K G T,k Q L A,k D B F,k Q L B,k I T M,k G Q A,k K K A,k O R Q,k L F O,k M E F,k O L R,k K M R,k K J A,k Q L G,k Q L L,k Q L M,k L G D,k K G B,k E A D,k Q L O,k K Q G,k Q L Q,k Q L T,k I B T,k O B G,k O B Q,k J D K,k E O J,k L I E,k E E F,k K T D,k O O M,k I B B,k I J G,k D F F,k J S T,k L O Q]),
  ([N L O R,N F M Q,P B D G,N B F J],[k Q B K,k K O I,k D F F,k M G D,k F Q M]),
  ([P R S T,P M Q R,N F M Q,P J K M,N E F Q,N D E G,P Q R S,P B D G,P F K Q,N L Q R,P A B F],[k Q B K,k D B S,k M G F,k E I R,k I G O,k O B L,k F Q S,k K S O,k M K A,k J R B,k M L F,k G K A,k D F L]),
  ([N F M Q,P J K M,N E F Q,P E G J,N D E G,P Q R S,N E G I,N L M R,P F J M,N L Q R,P J K Q,P A B F],[k D B F,k D B I,k O R Q,k K Q T,k L S E,k A I F,k K G T,k K E T,k A Q O,k L O D,k Q M B,k Q M D,k Q L M,k Q K J,k M K T,k E D O]),
  ([N Q R T,P Q R S],[k B Q L,k B Q G,k M Q I]),
  ([N E F Q,N D E G,N K Q R,N A G I],[k Q I Q,k K M T,k Q K T,k K Q T,k L S E,k K I T,k O M D,k A I F,k K G T,k Q L A,k D B F,k Q L B,k Q M F,k L F O,k M E F,k O R G,k I T M,k Q M A,k G Q A,k Q M E]),
  ([N R S T,N D E G,N K Q R,N A G I],[k K M T,k K E T,k A Q O,k Q M G,k K S S,k O J M,k K I T,k Q K T,k O M D,k D B F,k K S R,k M I F,k M I E,k K S T,k Q I Q,k K Q T,k L S E,k A I F,k K G T,k M E I,k K S D,k O L R,k K M R,k E A D,k E A R,k Q D G,k M J G,k M K T,k J O D,k D D A,k K Q G,k Q M B,k G F D,k O K F,k D F F,k I B B,k F Q S,k E D G]),
  ([N D E G,N K Q R,N A G I],[k Q L A,k Q I Q,k K M T,k K Q T,k L S E,k K I T,k Q K T,k O M D,k A I F,k K G T,k M E I,k O L R,k K M R,k O R O,k D B I,k B S T,k Q M G,k K S R,k K S T,k L S B,k M K F,k Q M I,k M L G,k K B J,k E I R,k K Q F,k K Q K,k L O D,k L Q J,k M I L,k Q D A,k J K O,k K S K,k L F D,k E D G,k D B S,k K M K,k F Q S,k M I G,k D F L,k D S L,k G J Q,k J R Q]),
  ([P R S T,N K M Q,N K Q T,P F M Q,P Q R S,P K O R],[k F K K,k K B J,k L Q J,k K Q F]),
  ([N O R S,N R S T,N K M Q,P Q S T,P F M Q,P D E G,P Q R S,P I L M,P E I L,N L Q R,P A B F],[k K Q F,k E A R,k D L B,k L Q J,k K G G,k K E D,k Q A J,k J O G,k E E E,k E E O,k L T E,k M A M,k G I L,k G I K,k A I Q,k D G E,k K I F,k I J L]),
  ([N K Q R,N A G I],[k Q I Q,k O L R,k K M R,k K M T,k O R G,k K Q T,k L S E,k K J M,k K J O,k Q K T,k A M T,k Q L A,k Q M F,k Q M J,k L S D,k K K S,k Q B I,k O T E,k O T D,k B D D,k B D B,k K T I,k G E R,k O T R,k M T T,k K M K,k O S Q,k Q M K,k Q M L,k M K T,k I A M,k Q A L,k E E F,k L T I,k L T E,k D D S,k L M M]),
  ([P G J K,N B F M,N B F K,P J K M,N L O R,N G K Q,N E F M],[k K O I,k O T K,k I T D,k I K E,k D B L,k L K R,k L S K,k D D S,k L M L]),
  ([N K M Q,P M R S,N L O R,P Q R S,P F M Q,N A G I],[k K O I,k Q M F,k Q M M,k O T S,k L I O,k K S K,k Q I Q,k K I T,k K M L,k A S I,k I A O,k K Q S,k L I G,k E T K,k J R K,k A S S,k E E F,k B K L,k K S T,k A S R,k E I D,k M D M,k E E L,k O J L,k M A T,k K G T,k Q M O,k K K S,k L O O,k L S D,k D F F,k L K T,k F Q F,k I F I,k I J S,k L L L,k L M O,k B S T,k D D S,k F M M]),
  ([N F K S,P M Q S,N I L M,P F L M,P Q R S,P F M Q],[k J L Q,k J L K,k D T G]),
  ([P M Q S,N F K L,P K S T,P D G L,N I L M,N L O R,P Q R S,P F M Q,N A G I],[k K G D,k B G G,k D A G,k L M R,k K O I,k Q I Q,k K I T,k A T T,k A T S,k K S S,k M D M,k Q M R,k E D S,k F Q S,k O J L,k K G T]),
  ([N B F K,P B D K,N F K M,P D G L,P G I M],[k O Q F,k A E J,k F Q S,k F T R,k K G T]),
  ([N G J K,N I J M,N J K M,N L O R,P O R S,P Q R S,P F M Q,N A G I],[k K M K,k K G D,k B G G,k D A G,k K Q G,k K O I,k Q M M,k B L L,k L I O,k Q I Q,k K J A,k K I T,k G Q A,k L O O,k K Q A,k D F F,k F J T,k F B B,k K B O,k O Q F,k K I J,k Q M S,k D R K,k Q M T,k E D O,k A B F,k E D S,k M F I,k E F E,k J L O,k M B D,k G A E,k K G T,k F Q M,k E D B,k K R B,k O S B,k J T M]),
  ([P B F K,P G J K,P K M O,N I J M,P K M R,N L O R,P O R S,P Q R S,P F M Q,N A G I],[k K L D,k Q I Q,k K G D,k B G G,k D A G,k L M R,k K S I,k D J A,k K R F,k L S Q,k K Q G,k K O I,k Q M M,k B L L,k K I T,k L E L,k E D O,k E D I,k Q B F,k M F I,k M E I,k D F F,k L L K,k K Q A,k A I F,k K B O,k K G T,k O T G,k Q M S,k F Q M,k J T M,k D R K,k E D B,k O S B]),
  ([N F K M,N J K S,P E G J,N D G J,N B F K,P B I L,P O R S],[k L S J,k F S A,k G E K,k K Q A,k D E O,k J T M]),
  ([N E G K,N B F K,P K M O,N G K M,N L O R,P O R S,N G K Q],[k K L D,k G E R,k L M L,k K Q A,k D D S,k F J T,k L K Q,k O Q F]),
  ([N F K M,P E G J,N B F K,P G J K,P K M O,P O R T,P B I L,P O R S,P G I L],[k L S J,k F S A,k L L S,k K Q A,k O J L,k K B O,k K G T,k O T G,k I I J,k Q O D]),
  ([N L O R,P O R S,N R S T,P F M Q,N A G I],[k Q M M,k K Q Q,k O T S,k L I O,k K I T,k O R O,k K G L,k K J L,k K K G,k K O I,k K Q G,k E B J,k O T K,k Q M Q,k L F D,k B I K,k B K J,k B E B,k K F I,k K M K,k Q O A,k Q O B,k Q O E,k L S K,k A M D,k D B L,k L S L,k Q O F,k F J T,k J O B,k K Q A,k D R G,k K S S,k F T L,k M D O]),
  ([P K M O,N B F K,P L O R,P O R S,N G K Q,N R S T,P G I L],[k L R F,k B M T,k L J J,k L F A,k K I I,k A E J,k F T B,k K G T,k F Q S,k K K B,k Q A E,k B M A,k L K Q,k K J R,k L S J,k K D M,k Q A F,k O R J,k F J T,k Q B B,k M E I,k G E L,k D B S,k L S D,k L S K,k K K S,k D J T,k G I G,k F I T,k J T K,k D T I,k M T L,k O T G,k K B R]),
  ([N B F K,P L O R,P O R S,N R S T,N A G I],[k L F A,k K I I,k M K Q,k L J J,k K Q Q,k Q M F,k Q M M,k O T S,k L I O,k K I T,k K D M,k A E J,k F T B,k Q O I,k K M K,k B I K,k L I I,k I B E,k B O L,k O D F,k M T L]),
  ([N F J L,N B F J,P B F K,P L O R,P O R S,P K Q T,N R S T,P A B F],[k O R S,k M T L,k J T K,k B L R,k K F A,k E D S,k A Q S]),
  ([N B F J,P O R S,N R S T,P F M Q,N A G I],[k Q O G,k L E Q,k K I T,k Q I Q,k M K Q,k Q O J,k E D J,k M E I,k K L B,k L T A,k Q B B,k Q M M,k K Q Q,k B L L,k E D O,k L I O,k K O B,k Q M F,k Q O K,k F I T,k M F G,k Q I J,k D J T,k D T G,k A I F,k L S D,k K G T,k O B T]),
  ([P O R S,N R S T,P F M Q,N A G I],[k Q I Q,k Q O G,k Q O L,k K R E,k K R B,k O R S,k J T K]),
  ([P B F J,N R S T,P F M Q,N A G I],[k Q O M,k E A R,k O R O,k K Q Q,k Q M M,k B L L,k B L K,k L F L,k K F M,k D S F,k Q I Q,k K I T,k K D M,k K R E,k E D E,k K Q S,k K R B,k O B F,k O O Q,k L L K,k M G J,k K M K,k K M L,k K O F,k A S J,k K K O,k F Q A,k D B F,k E D S,k M E I,k I F T,k L S O,k J L Q,k K K T,k D T G,k Q B E]),
  ([P B F K,P G L M,P K S T,P Q R S,P F M Q,N A G I],[k Q M M,k B L L,k Q I Q,k K I T,k E D O,k E D S,k A S E,k Q B E,k J L Q,k M E I,k D T G]),
  ([P D I O,N D F Q,N D F K,N B F K,P B D G,N G J L,P E O Q,P G O Q,P I O R,P J R S,P Q R S,N A G I],[k K G G,k Q M M,k B L L,k B L K,k Q M F,k O T S,k L I O,k Q I Q,k G B D,k G A L,k G D A,k E O K,k J T F,k E E L,k K T D,k I L O,k M A M,k A J R,k A I Q,k G Q E,k G K G,k I I J,k L S K,k G D D,k D B L,k J D J]),
  ([P I L Q,N E F R,N E F Q,N L M Q,P F Q S,N A F K,P F K M,P B D L,P A D E,N B F K,P B D G,N E K L,P Q S T,N E G I,N G J L,P J L O,P E I L,P I O Q,P M O R,P L O R,N G K Q,P K Q S,N J K Q,P Q R S,P F M Q,P G I L],[k G I B,k G Q B,k G I S,k L S K,k I I J,k O G B,k D B F,k D B L,k O G D,k I I K,k F K B,k B R G,k D G M,k I A B,k I E J,k I T Q,k F R O,k D E O,k J B T])
]
private def rs37 : List (List Lit × List Cid) := [
  ([N F J L,N R S T,P F M Q,N A G I],[k Q O O,k L S E,k K J M,k Q O M,k D L B,k K E D,k D O M,k K F F,k E A R,k K G G,k K Q K,k K Q F,k O R O,k K Q Q,k Q M M,k B L L,k B L K,k L F L,k K F M,k D S F,k L I O,k K O B,k Q M F,k O T S,k K I T,k O O Q,k K E O,k O R S,k O Q A,k L L K,k A L F,k L K O,k M T L,k A L K,k A J G,k A I F,k B L R,k K I I,k K G T,k E Q E,k F Q M,k K K B,k Q O Q,k L S J,k A E J,k O E O,k A J J,k Q O R,k K D O,k K I F,k K I K,k O I Q,k F Q T,k A S E,k K K F,k J R K,k J S F,k E I A,k J O E,k L F M,k L F O,k K S T,k K T B,k Q O S,k D G E,k M K R,k Q A G,k B M I,k M Q L,k F K B,k K M L]),
  ([P M Q R,N D I L,P F K M,N G J L,P Q S T,P B D G,P F J M,P E I L,P Q R S,N A G I],[k Q M F,k Q I Q,k K I T,k F J E,k F K B,k B O F,k Q A J,k B O J,k K M L,k B O L,k M T E,k L I I,k D G E,k M K R]),
  ([P I L M,N G J L,N D G I,P F K Q,N B F K,N R S T,P F M Q,N A G I],[k Q O O,k L S E,k K J M,k L S J,k K Q Q,k O R O,k Q M M,k B L L,k B L K,k L F L,k K F M,k D S F,k Q O M,k E A R,k D O M,k K F F,k D L B,k K E D,k K G T,k A S S,k A S R,k L B S,k L B I,k Q O R,k K I F,k O I Q,k K D O,k K I K,k Q M F,k L I O,k Q O T,k O D F,k Q I Q,k E E L,k A G J,k B Q F,k B Q E,k K Q I,k J T F,k K T D,k M E D,k J S F,k K T B,k J R K,k K S T,k J O E,k E I A,k O Q E,k K G G,k K Q K,k K Q F,k O T S,k K I T,k L F M,k L F O,k O M D,k I J L,k E B J,k K I Q,k A B S,k Q Q A,k B K L,k B M I,k L I G,k D G E,k G Q A,k Q O S,k I I J,k D E M]),
  ([P L M Q,P D I L,P B D I,N G J L,P G L M,N B F Q,N E K Q,N E F Q,N A F K,N B F K,P I O Q,N G K Q,N J K Q],[k F R E,k G Q F,k J A A,k I M L,k M D S,k I E K,k F Q E,k O E O,k F M K,k I I K,k K J R,k D B L,k G I G,k L S K]),
  ([N G J L,N D G I,P G L M,P F K Q,N B F K,N R S T,P F M Q,N A G I],[k Q I Q,k K Q Q,k Q M M,k A S S,k A S R,k E E L,k A G J,k K G T,k I J J,k Q M F,k L I O,k Q O T,k O D F,k L B S,k Q O M,k B Q F,k B Q E,k K Q I,k J T F,k K T D,k M E D,k J E Q,k J R K,k K S T,k E I A,k L B I,k L S J,k Q O O,k L S E,k K J M,k D L B,k K E D,k D O M,k K F F,k E A R,k K G G,k O R O,k B L L,k B L K,k L F L,k K F M,k D S F,k O T S,k K I T,k Q O R,k K I F,k O I Q,k Q Q B,k K K F,k F Q T,k F R E,k F Q J,k L J K,k D F J,k B B J,k Q Q D,k D T I,k F K E,k E I F,k K M L,k I K E,k K K A,k K K S,k L O O,k G Q E,k L S D,k B T L,k D B F,k L L L,k G J F,k I J S,k I F F,k F L E]),
  ([N I L M,P B D I,N B G J,N E G J,P F K M,N J L O,N L M Q,P G J M,P Q S T,P B D G,N B F M,N B F K,N D E I,P I O Q,N G K Q,P Q R S,P F M Q],[k K K F,k D T I,k F Q T,k Q A Q,k F K E,k E I F,k L J K,k K M L,k K O L,k B B R,k O F I,k I F G,k G I E,k G I F,k B T D,k D D O,k F L M]),
  ([P I L Q,P A D I,P B E G,N I J M,N J M O,N E G J,P F K M,P B D G,N B F Q,N A F K,N B F K,P E I L,P I O Q,N G K Q,N J K Q,P Q R S,P F M Q,P G I L],[k G I B,k G I S,k O A G,k I E I,k L S L,k D R J,k L K A,k D D Q,k I M D]),
  ([P L Q R,N J K S,P F K M,N L M R,P Q R S],[k M K R,k B M I,k B I M,k F K B,k K M L]),
  ([N D I L,N L Q R,N J M O,N E G J,P F K M,P B D G,N B F Q,N A F K,N B F K,P E I L,P I O Q,N G K Q,N J K Q,P Q R S,P F M Q,P G I L],[k A G J,k K I D,k K I Q,k D G E,k L T J,k L K L,k Q Q G]),
  ([P I L Q,P D I L,P M R S,N E G J,P F K M,N L M Q,P B D G,N B F Q,N E F S,N B F K,P E I L,P I O R,N G K Q,P Q R S,P F M Q,P G I L],[k O O R,k K G G,k G I B,k B G A,k I L Q,k O A G,k L S K,k K I F,k D B F,k F T G,k G S E,k J D R,k I L M,k G D I]),
  ([P D I O,N J L R,P M R S,P F K M,P G J K,N D G O,P B D G,N D E O,N B F M,N B F Q,N E F S,N B F K,P I O R,P K R S,N G K Q,P Q R S],[k K G G,k G B D,k A I Q,k A J R,k G D O,k E O K,k G K G,k O G D,k L S K,k F K B,k L L I,k G S E,k J D R,k I L M,k G D I]),
  ([N D G I,P G L M,P K S T,P F K Q,N B F K,N R S T,P F M Q,N A G I],[k Q O M,k D L B,k K E D,k Q I Q,k K Q Q,k Q M M,k A S S,k A S R,k E E L,k M A M,k A G J,k Q M F,k J T F,k K T D,k E I A,k Q O T,k Q O O,k L S E,k K J M,k D O M,k K F F,k E A R,k K G G,k B L L,k B L K,k O T S,k L I O,k K S K,k K I T,k K G T,k O D F,k I L O,k Q Q E,k K F E,k O Q O,k O T I,k O T J,k O T K,k Q B B,k M D I,k L T Q,k O T G,k O T M,k E B J,k L Q F,k Q Q I,k Q Q J,k Q Q K,k B G O,k E A D,k O T L,k Q Q L,k K I F,k Q Q F,k I J L]),
  ([P G L M,P K S T,P F K Q,N B F K,N R S T,P F M Q,N A G I],[k Q I Q,k K Q Q,k Q M M,k A S S,k A S R,k E E L,k M A O,k A G J,k L B S,k Q O M,k B Q F,k B Q E,k K Q I,k Q M F,k J T F,k K T D,k M E D,k L B I,k Q O O,k L S E,k D O M,k K F F,k K J A,k K I T,k Q Q M,k L S F,k A I D,k A J M,k F S Q,k I S A,k F T R,k K I B,k I S F,k L T G,k D T G,k O J J,k F K B,k G J G]),
  ([P D G I,N D E G,P F K M,N G L M,N B F M,N E K L,N E K Q,N B F K,N B F J,P G O Q,P Q R S,P G I L],[k L S F,k F S Q,k O J L,k K I B,k L T G,k M D S,k O J J,k D O A,k G J G,k F K B]),
  ([P M Q S,P E J K,P G I Q,P E G I,P A D G,P B E K,P Q S T,P D G J,P F K M,N B F M,P F M Q],[k F K E,k E I F,k K M L,k G J F,k I J S,k I F F,k F L E]),
  ([N G L M,P F K Q,N B F K,N R S T,P F M Q,N A G I],[k K Q Q,k Q M M,k A S S,k A S R,k L B S,k M D B,k K I I,k Q I Q,k E E L,k A G J,k Q O T,k O Q E,k O Q D,k A T I,k A G G,k Q O M,k B Q F,k B Q E,k K Q I,k Q M F,k J T F,k K T D,k M E D,k J E Q,k E I A,k L B I,k Q O O,k D L B,k K E D,k D O M,k K F F,k E A R,k O R O,k B L L,k B L K,k L F L,k K F M,k D S F,k L I O,k K J A,k K I T,k K J J,k K K B,k K K T,k O Q M,k B B F,k A J L,k Q M T,k L S O,k O Q O,k A G O,k A K B,k Q Q Q,k K G T,k O D F,k O A O,k F Q I,k F Q S,k I L L,k Q O R,k A E M,k L J M,k B F S,k L J K,k G S D,k K I F,k L T K,k G T Q,k B T J,k D B F,k D A J,k L L L,k L S L,k A I S,k K J R,k Q Q R,k D T I,k M D S,k I M E,k F Q G,k F M E,k I E J]),
  ([P F K Q,N B F K,N R S T,P F M Q,N A G I],[k Q O T,k Q M M,k K Q Q,k L I O,k K O B,k Q M F,k K I T,k J T F,k A S S,k K T D,k A S R,k L B S,k Q Q S,k Q Q O,k B L R,k M L I,k O D F,k K O L,k I S E,k O J L,k J E I,k E A B]),
  ([N B F K,N R S T,P F M Q,N A G I],[k Q O T,k Q O O,k Q O M,k E A R,k K G G,k K I T,k L S J,k Q Q T,k M F K,k A S E,k M F I,k M F G,k G E A,k O D S]),
  ([N R S T,P F M Q,N A G I],[k Q M M,k Q I Q,k K I T,k K Q Q,k B L L,k Q O M,k E A R,k K G G,k Q O O,k Q O T,k Q R A,k E D O,k A S E,k M F B,k M F I,k Q B B,k M E I,k D J T,k Q I J,k L S D,k D B F]),
  ([P F J L,P B F K,P F M Q,N A G I],[k Q I Q,k A B F,k Q M M,k E D M,k A S I,k M F E,k K M K,k K R K,k B K J,k K I T,k A S E,k M E I,k Q B B,k Q R B,k K J A,k M A F,k M F I,k M F G,k D J T,k D T G,k L S D,k F K K,k K M A,k K Q M,k M F B,k D A G,k D B F,k G E J,k K S G,k O D Q,k M J T,k G T S]),
  ([N B F J,P B D G,N F J L,N I L M,N F K Q,P R S T,P F M Q],[k K K F,k Q B F,k F Q O,k F Q M,k K I F,k K K B,k A K K,k Q B E,k A J R,k D T G,k M F B,k F K K,k K Q M]),
  ([P Q R S,P B F J,P R S T,N A G I],[k Q I Q,k K R D,k Q M M,k E I Q,k K A F,k I G M,k O S F]),
  ([P B F K,P F M Q,N A G I],[k Q R B,k O R O,k Q M M,k L F I,k K F K,k Q I Q,k K I T,k E D M,k A B F,k M E T,k A S E,k K R J,k M E I,k L S S,k K L B,k K K O,k L T A,k A T I,k Q R D,k L L K,k A I F,k K G T,k Q R E,k K R A,k K R D,k K O D,k E T O,k E F I,k Q R F,k K Q M,k D T T,k D S B,k M F B,k E E B,k I R E,k D B F,k A R F,k L S O,k O S E,k K K T,k K A E,k Q B L,k D T K]),
  ([N F K Q,P B D G,N F J L,N B F J,P R S T,P F M Q,P G I L],[k A S E,k Q R E,k M E I]),
  ([N G I O,N L R S,N B F M,N D G I,N E G I,N F J L,N B F K,P R S T],[k K E O,k K G T,k F Q S,k K D M,k L S E,k K J M,k K F B,k D B F,k A J S,k A J R,k D F G,k L S D,k L S K,k L T E,k K I F,k K K S,k O E F,k F Q O]),
  ([P D E G,N L R S,N B F M,P I L M,P I O Q,N F J L,N B F K,P R S T,P K Q R],[k K D M,k L K O,k A J F,k K I G,k L S E,k K J M,k L S D,k L S K,k L T E,k K K S,k G E R,k O T B,k O T R,k K M K,k I J M,k G B O,k K I F,k F Q O,k K K I,k O E F]),
  ([P G J K,N G K Q,N E F R,P B D L,N I J M,P E G J,P E G K,P G I O,N B F M,P M Q R,N L M R,P F K M,P I O Q,P B D G,N E G I,N B F K,P R S T,N E F M],[k I T D,k A M D,k I I K,k O G D,k K M M,k B R G,k E G Q,k F K F,k I E J,k D G O,k D R M,k F R O,k J B B,k J D A,k G Q K]),
  ([P B D I,N J K T,P I L M,N F J L,P F M Q,N A G I],[k O Q A,k Q M M,k Q R B,k Q R G,k K I T,k K D M,k L S M,k F S T,k K G T,k Q R I,k F K I,k K Q M,k Q I Q,k L F M,k E B F,k E E E,k O S A,k K A A,k Q R K,k D B L,k O R Q,k L L K,k Q R J,k L F O,k M E I,k A S S,k A S R,k K S R,k O R S,k K S K,k F Q O,k L T J,k K D Q,k K K I,k K K J,k K D O,k J T S,k K I K,k D G L,k M J I,k K T A,k J B G,k Q R L,k G Q A,k G Q E,k L I D,k B I O,k Q K B,k L Q R,k B J M]),
  ([N G J K,P E G J,P G I O,N J K T,P M Q R,P I L M,N E F Q,P I O Q,N E G I,P R S T,N A G I],[k K I T,k M E F,k Q I Q,k O L R,k K M S,k O R O,k G Q A,k G Q E,k L I D,k B I O,k Q K B,k B J L,k B J M,k F J I,k I B D,k D S K,k K Q I,k L F E,k L Q O]),
  ([N J K T,P I L M,N F J L,P F M Q,N A G I],[k Q I Q,k Q R B,k Q M M,k K I T,k Q R G,k K D M,k L S M,k F S T,k K G T,k Q R I,k F K I,k L F M,k E B F,k E E E,k M E I,k A S S,k A S R,k K S R,k O R O,k L F I,k K F K,k D S B,k K Q M,k L L K,k O Q A,k O S A,k K S K,k K A A,k Q R J,k Q R K,k D B L,k Q R M,k K I D,k K I F,k Q R O,k I I J,k I T D,k F T S,k G B A,k K F J,k K M K,k O T M,k J B D,k D R I,k K T A,k J Q B]),
  ([P G J K,P E G J,P J K T,N B F M,P M Q R,N L M R,P F K M,P J Q R,P I O Q,P B D G,N E G I,N B F K,P R S T,N E F M,P K Q R],[k K D M,k L S D,k D B F,k O R Q,k I I J,k I T D,k Q D K,k K F J,k K T B,k J B G,k J B D,k Q R L,k L L J,k K I K]),
  ([N E F R,N M R S,N D G K,P G K M,P J K Q,N O Q T,P E G K,P K Q R],[k J B G,k J B E,k D F B,k L Q O,k L I R,k K Q I,k B Q B])
]
private def rs38 : List (List Lit × List Cid) := [
  ([P E G J,P I L M,N F J L,P F M Q,N A G I],[k Q R Q,k Q I Q,k Q R B,k Q M M,k K I T,k Q R G,k K D M,k L S M,k F S T,k K G T,k Q R I,k F K I,k L F M,k E B F,k E E E,k L F O,k M E I,k M E F,k A S S,k A S R,k K S R,k O R O,k L F I,k K F K,k D S B,k K Q M,k L L K,k K S K,k O L R,k K M S,k L S D,k O R Q,k D B F,k L G B,k Q R R,k G Q A,k G Q E,k L I D,k Q K B,k G Q O,k B J L,k I J I,k F J I,k Q R S,k K T A,k K T B,k J O T,k J S B,k L Q L,k I B D,k K Q I]),
  ([P I L M,N F J L,P F M Q,N A G I],[k Q R B,k Q M M,k K I T,k Q R G,k K D M,k L S M,k F S T,k K G T,k Q R I,k F K I,k K Q M,k O Q A,k L S E,k K J M,k Q I Q,k L F M,k E B F,k E E E,k Q R T,k K K S,k D B L,k L S K,k Q R K,k G E R,k M L F,k O T R,k O S T,k K M K]),
  ([N E G K,P G I O,N G K M,P G J Q,N J K Q,P D I O,P J Q R,P I O Q,P F Q R,P F L M,N B F K,P R S T,N B F G],[k B D T,k B D S,k O T Q,k K O A,k K D M,k L S E,k O R Q,k O F B,k O E R,k Q A A,k M J I,k G I E,k D D K]),
  ([P G J K,N B F M,N F J L,P F M Q,N A G I],[k K E O,k Q R G,k Q S A,k K K F,k F Q T,k K I F,k O R O,k Q M M,k L F I,k K F K,k Q R B,k K I T,k K D M,k L S M,k F S T,k K G T,k Q R I,k F K I,k D S B,k K Q M,k A S S,k A S R,k L K O,k A J F,k K I G,k O O Q,k K K O,k L L K,k O Q A,k Q I Q,k K Q R,k O T B,k I I J,k K O A,k G B O,k G B A,k I J M,k B D T,k K M K,k B D O,k O T R,k Q A I,k Q R J,k Q S B,k L S K,k D B L,k J B D,k K T A,k K T B,k Q D I,k J S G,k D S E]),
  ([N F R S,P K M S,P K M O,N Q R T,P J K Q,N D E G,N I L M,P G L M,N E F K],[k K Q B,k M J K,k J Q B,k B K Q,k G E L,k D T I,k D B S,k Q A B,k Q D J,k I D K,k K Q I]),
  ([P K M O,N G J K,N F J L,P F M Q,N A G I],[k Q R G,k K E O,k L S M,k K I T,k F S T,k K G T,k F Q S,k Q R B,k Q M M,k K D M,k Q R I,k F K I,k K Q M,k L L K,k K K S,k L S D,k D B F,k G Q E,k B I S,k L I S,k O R I,k D F L,k L I Q,k O R Q,k Q S A,k K K F,k F Q T,k K I F,k K Q B,k K K B,k L S J,k Q I Q,k O L R,k K M S,k B K G,k B L D,k D T K,k B E E,k Q S E,k K T A,k E E Q,k J B G,k J B I,k I Q G,k G B D,k D B S,k G B G,k I Q F,k G S S,k G S Q,k D D B,k K Q I,k J B J,k I D K]),
  ([N G K M,N K M O,N K R S,N Q R T,P G I O,N D E G,N I L M,N E F Q,P I O Q,P G L M,P B D G,P R S T,P A B F],[k K M K,k K Q B,k G Q O,k D E Q,k L I D,k D T G,k I D K,k J A A,k K Q I,k D B S,k G S Q,k Q D J,k I Q F,k E E Q]),
  ([N B F M,N F J L,P F M Q,N A G I],[k Q S A,k O Q R,k Q M M,k K I T,k Q R B,k Q R G,k K D M,k L S M,k F S T,k K G T,k Q R I,k A S S,k A S R,k K S R,k O R O,k L F I,k K F K,k F K I,k D S B,k K Q M,k K E O,k F Q S,k K K B,k L L K,k Q I Q,k Q S D,k K K A,k K K S,k I J G,k L S D,k O R Q,k D B F,k L G B,k G Q E,k G Q K,k L I Q,k B I S,k B J J,k L I S,k Q S F,k K M K,k K E R,k Q S G,k F J I,k I J I,k I T S,k Q R S,k D S K,k K T B,k J S B]),
  ([N F J L,P F M Q,N A G I],[k Q R G,k L S M,k K D M,k Q R B,k Q M M,k Q I Q,k K I T,k K E O,k F S T,k K G T,k F Q S,k K K B,k Q R I,k A S S,k A S R,k K S R,k A T O,k Q S A,k K Q B,k Q S I,k A G B,k A G J,k E E E,k A G K,k E E M,k B K L,k D T G,k I D K,k E E Q,k J A A,k K Q I,k J Q B,k Q D J,k K M K,k D B S,k O S R,k L S D,k K K S]),
  ([N G I O,N K M O,N G J K,P F M Q,N A G I],[k Q M M,k Q R G,k L S J,k D I J,k A S E,k A S S,k A S R,k K S R,k M D Q,k A T O,k Q R B,k F K I,k K M K,k K D M,k K K S,k L S D,k K K A,k K S K,k Q I Q,k K J A,k K I T,k O R O,k K F B,k A D S,k D B F,k A D T,k L L L,k I T B,k I T K,k I T A,k A O E,k J A E,k K K F,k E A I,k A O D,k D S J,k E E E,k L T G,k A T T,k I J S,k F S Q,k B T J,k A J S,k F L E,k A J R,k K I F,k F Q J,k I F F,k E B L,k E I G,k F Q B,k L Q O]),
  ([N K M O,N G J K,P F M Q,N A G I],[k Q S J,k Q R G,k L S J,k Q R B,k Q M M,k D I J,k A S E,k F K I,k K Q M,k Q S K,k O I E,k G Q E,k L I Q]),
  ([P Q R S,N I L M,P F J L,P R S T,P F M Q,P K Q R],[k F K I,k F K K,k M F G,k D T G]),
  ([P Q R T,N Q R S,N D E G,N G J K,N E F K,N A G I],[k K Q M,k Q M M,k K I T,k L I Q,k G Q B,k D T T,k G Q E,k L J L,k D B F,k G E A]),
  ([N G J K,P F M Q,N A G I],[k Q S J,k Q R G,k L S J,k K D M,k Q R B,k Q M M,k Q I Q,k O L R,k K M R,k K J A,k K I T,k K K S,k L S D,k Q S L,k L I B,k B K E,k G Q A,k K Q B,k Q S M,k Q S O,k O I E,k K F B,k D B F,k D B S,k L L L,k G E J,k L S L,k K R S,k J Q B,k F K F,k K T A,k L D A,k E E Q,k D T K,k O I L,k M D F,k M E A,k J B I,k K G T,k B T J,k A I S,k K K B,k K J R,k F Q F,k I Q O,k I E J,k F M E]),
  ([N Q R T,N Q R S,P F M Q,N A G I],[k Q S Q,k Q S J,k Q R G,k L S J,k K D M,k O I E,k O J I,k D A I,k K G E,k B G J]),
  ([N L O S,P I O S],[k K G E,k B G J]),
  ([P E G I,P Q R T,N E F Q,N Q R S,N E F K,P G I L],[k G E A,k I T J,k L J L,k D T T]),
  ([P D I L,N D G J,N G J Q,P Q R T,N Q R S,N B F K],[k K Q M,k G B A,k K I F,k G A S,k D T T,k F Q T,k L J L]),
  ([N Q R S,P F M Q,N A G I],[k Q M M,k Q S Q,k O T B,k Q S J,k O Q E,k A R F,k Q R G,k K D M,k L S E,k K J M,k L S J,k K S K,k O R O,k L F I,k K F K,k Q I Q,k K I T,k K Q M,k D S B,k A R L,k A R K,k K S R,k Q S R,k O T Q,k E E M,k A G J,k Q S T,k A I F,k K G T,k I I J,k G B A,k L L J,k K I F,k K I K,k O I Q,k Q T A,k K K F,k K K I,k O J K,k I K E,k O S T,k F S K,k M L E,k D G Q]),
  ([P F M Q,N A G I],[k Q M M,k K I T,k Q R B,k Q S J,k Q T B,k F K I,k Q S M,k A S E,k M E I]),
  ([P F J L,P I L M,P Q R S,N A G I],[k Q I Q,k Q T D,k K I T,k M E I,k M G G,k K M K,k K Q S,k O M D,k L S E,k A I F,k K G T,k Q M B,k Q M F,k Q M M,k L I O,k B I K,k I B E,k K S B,k M G F,k Q E R,k O D F,k L S D,k G E B,k B O L,k O D R,k L I I,k K G G,k M K R,k M K Q,k E A R,k K B D,k E D K,k M K A,k O B L,k K S O]),
  ([P I L M,P Q R S,N A G I],[k Q M F,k Q M M,k L I O,k Q T D,k Q B K,k Q I Q,k K I T,k M E F,k M E I,k L F M,k O M D,k K S B,k M G G,k K M K,k K Q S,k B I K,k L S E,k I A O,k I B E,k K J M,k A I F,k B O D,k K G T,k L I G,k Q M B,k B K L,k Q T E,k O Q A,k F Q M,k M T I,k A K K,k Q Q A,k B O L,k F Q O,k L I I,k K I F,k M K R,k M K Q,k A J R,k D F J,k M F Q,k K G G,k E A R,k K B D,k F K I,k O S T,k G F S,k K K S,k D B S,k L S D]),
  ([P F K M,N F J L,P Q R S,N A G I],[k Q T F,k Q T D,k O O Q,k K K O,k Q F F,k D T G,k D T J,k K K F,k Q M F,k Q B K,k Q M M,k Q I Q,k K I T,k K S B,k M G G,k K M K,k L A O,k K Q S,k F S T,k F Q O,k M T I,k K G T,k K I F,k B O L,k Q M B,k F Q M,k L I I,k A K K,k M K R,k M K Q,k A J R,k D F J,k M F Q,k K G G,k E A R,k K B D,k F K I,k O S T,k G F S,k K K S,k D B S,k L S D]),
  ([P R S T,N F J L,P Q R S,N A G I],[k Q T G,k Q T F,k K J A,k Q M F,k Q T D,k O O Q,k K K O,k Q F F,k D T J,k B O G,k L G A,k B G B,k O R T,k L J S,k Q F E,k B G Q,k L M T,k D A J]),
  ([P E F K,P K M Q,N F J L,P Q R S,N A G I],[k Q T D,k Q T F,k Q E M,k K L B,k O O Q,k K K O,k Q I Q,k Q M F,k Q F F,k D T G,k E I L,k I F T,k L S Q,k A I F,k K G T,k K B Q,k K J A,k D T J,k B O G,k L G A,k B G B,k Q T I,k E A D,k K K F,k Q M M,k L I O,k K O B,k K S F,k K S G,k L S J,k Q D D,k M J S,k J T O,k O S D,k I F S,k F Q O,k Q M B,k F Q M,k Q O K,k K I F,k E A R,k G D G]),
  ([N B F J,P K M Q,N F J L,P Q R S,N A G I],[k Q T J,k Q T D,k Q T F,k Q E M,k K L B,k O O Q,k K K O,k Q I Q,k Q M F,k Q F F,k D T G,k E I L,k I F T,k L S Q,k A I F,k K G T,k F A M,k L T R,k L M K,k Q T G,k A S F,k M F E,k K M K,k Q T I,k K K F,k Q M M,k L I O,k K O B,k O T S,k K I T,k L K M,k F Q O,k Q M B,k A J E,k K I F,k A I Q,k G G D,k K G G,k E A R,k Q O K,k Q O I]),
  ([P K M Q,N F J L,P Q R S,N A G I],[k Q T F,k Q T D,k O O Q,k K K O,k Q F F,k D T G,k Q M F,k Q I Q,k E I L,k Q T K,k K R B,k I F S,k J T O,k O S D]),
  ([N F J L,P Q R S,N A G I],[k Q T G,k Q T L,k K M L,k K E R,k A Q J]),
  ([N F K M,P Q R S,N A G I],[k Q T F,k Q T M,k Q T D,k M G B,k D T J,k Q M M,k L I O,k Q M F,k Q E M,k Q I Q,k K R E,k L S E,k A I F,k O D F,k B O L,k L J E,k G T M,k D A J,k K O B,k B L R,k K G T,k M G D,k K O I,k D T G,k O Q E,k O Q D,k M G F,k Q B K,k Q B B,k L M T,k D J T,k O D R,k E I L,k F A M,k F K T,k L S D,k K G G,k K L J,k I F T,k L T R,k D B S,k M Q Q,k E A R,k K E J,k J K T,k J L L,k D D E,k F S D,k G G L,k K K D]),
  ([P Q R S,N A G I],[k Q T D,k M G F,k Q M M,k Q I Q,k L I O,k Q M F,k Q T F,k Q E M,k Q T M,k M G B,k K R E,k M G D,k D T J,k L S E,k K O I,k A I F,k K G T,k O D F,k B O L,k Q T O,k K S B,k M G G,k K M K,k L I I,k Q E R,k M K R,k M K Q,k L S D,k G E B,k O D R,k K G G,k E A R,k K B D,k E D K,k M K A,k O B L,k K S O]),
  ([P F K M,P F J L,N A G I],[k Q I Q,k K R E,k Q T D,k Q T Q,k K Q M,k M F Q,k D A I,k Q S S,k K I T,k M F O,k D T T,k M G F,k K S B,k M G G,k G E A,k K M K,k O D R,k K F E,k O S T,k O J I,k M L E]),
  ([P F J L,N A G I],[k Q T D,k Q T Q,k K Q M,k M F Q,k D A G,k D L E,k K Q Q,k K M A,k Q I Q,k K J A,k K I T,k O Q E,k K R E,k Q T R,k Q B B,k M E I,k A Q J,k O D R,k K M M,k G E J,k K S G,k O D Q,k M J T,k G T S])
]
private def rs39 : List (List Lit × List Cid) := [
  ([N F K M,N A G I],[k Q T D,k Q T Q,k K Q M,k M F Q,k K I T,k Q T S,k L L K,k A M B,k A M A,k D B F,k Q I Q,k F O T,k K Q Q,k O Q L,k M G F,k M E I,k A S B,k K K F,k K L B,k A G D,k O O K,k L T A,k L S T,k A I R,k K K T,k A I Q,k K I F,k F Q O,k F Q T,k K R A,k K Q S,k K R D,k K O D,k K M K,k E T O,k F Q A,k Q B L,k I F S,k D T K,k O S E,k K A E]),
  ([N A G I],[k K I T,k Q I Q,k Q T D,k Q T Q,k K Q M,k K Q Q,k M F Q,k D A I,k Q S S,k Q T S,k L L K,k D B F,k Q T T,k K E Q,k M G G,k M G E,k K M K,k L A O,k K Q S,k F S T,k L S E,k L S D,k A J S,k K J M,k K K S,k D K B,k A J R,k O S R,k O S T,k B B R,k K I F,k L Q O,k M L F,k K T G,k F Q O,k D G F,k O E F,k M G Q,k L T E,k E E I]),
  ([N A G J],[k R A A,k O O D]),
  ([N B D J],[k R A A,k L J T]),
  ([P R S T,P M R S,N D I L,N K M T,P A F M,P G I L],[k M L F,k E I G,k D G F,k M G Q]),
  ([P G I L,P J K M,N B F J,P F K M,N F J L],[k R A D,k R A A,k L S E,k K J M,k A E G,k B R R,k K E Q,k O Q A,k K E O,k F O F,k F O D,k F Q Q,k F S T,k A D L,k K R M,k K R L,k K R O,k K R Q,k L R S,k A B L,k K G T,k K D A,k F Q O,k K K G,k K K I,k L Q J,k L Q O,k L Q L,k E G L,k R A E,k K Q Q,k M K R,k E I J,k D G E,k M T E]),
  ([P M Q R,P G O R,P J K Q,P A B M,P A F M,P K R S,P Q S T,P Q R S,P D G O],[k R A D,k K F F,k Q M F,k E I D,k B O J,k E F J,k G A Q,k B O L,k I O M,k L B R,k G D K,k M I T]),
  ([N M Q R,N K M R,P K R S,P Q S T,N R S T,P D G O,P L O R,P J K M,P A B F,N B F J,P J L O],[k R A D,k L D D,k K D R,k K I I,k B K L,k L Q J,k K M T,k E O L,k Q L O,k D O M,k G D R,k G D K,k I L T,k M J E,k E E O]),
  ([P A F M,P F K Q,P I L Q,P G O R,P M Q R,P K R S,P Q S T,P Q R S,P D G O,P E I L,P A B F],[k A B G,k E I D,k G G M,k K S M,k J M F,k K M T,k R A G]),
  ([P I L Q,P G O R,N J M Q,P M Q R,P A D E,P A D J,P K R S,P Q S T,P Q R S,P D G O,P J K M,P E I L,P A B F,N E F K],[k Q M F,k G G A,k G J E,k R A J,k I F K,k L R R,k I F L,k K J Q,k G G M,k G D K,k J E G,k J T G,k K T D]),
  ([P M Q R,P A D E,N D I L,P K R S,P Q S T,N R S T,P D G O,P L O R,P J K M,P E I L,P A B F,P F K M],[k K I Q,k O O A,k K Q Q,k Q M F,k K S B,k K E Q,k F J E,k B O J,k B O L,k L I I,k M K Q,k D O M,k K F F,k R A K,k G B I]),
  ([P K M R,N R S T,P I L M,P J K M,P E I L],[k K Q Q,k Q M F,k M I G,k L I G,k G O T,k E B J,k K T A,k J B L]),
  ([P A D E,P I L Q,P G O R,N J M Q,P M Q R,P K R S,P Q S T,P Q R S,P D G O,P J K M,P E I L,P A B F,N E F K],[k R A D,k G G A,k R A J,k R A K,k L R R,k K I R,k G G M,k I J M,k E E E]),
  ([N R S T,P J K M,N B F J,P F K M,N F J L],[k L S E,k R A F,k K J S,k A I D,k L S F,k K I B,k O J J,k K L Q,k K L M,k K L L,k K J M,k B R R,k K S B,k K E Q,k K E O,k O O Q,k A L K,k O R S,k K Q Q,k M T L,k L R E,k Q M F,k R A M,k R A I,k F J E,k B O J,k B O L,k L I I,k M K Q,k M K R,k D O M,k D L M,k G L M,k G G A,k R A J,k R A O,k B T G,k L T G,k A B K,k A B J]),
  ([N E F M,N F M Q,P R S T,P E G O,N G I L,P E I L],[k G G L,k G G M,k K M A,k D L M,k L J S]),
  ([N F M T,P K R S,P R S T,N G I L,P J K M,P E I L,N E F K],[k M K A,k J R A,k M L F,k G J L,k D L O]),
  ([P K R S,P M Q R,P R S T,P E G O,P D G O,N G I L,P J K M,P E I L,P A B F,N E F K],[k R A D,k K L O,k L I S,k R A S,k K S O,k R A R,k F K K,k E E E,k K M A,k L Q Q,k I J M,k B I S,k G B L]),
  ([P E F R,P J K Q,P F M Q,P M Q S,P L O T],[k K T A,k K T B,k M J K,k J S J,k L R D]),
  ([P F M Q,P I L R,P M Q R,P R S T,P E G O,P D G O,P L O T,P L O S,P J K M,P E I L,P A B F,P F J M,P B D K],[k R A D,k L I D,k L Q L,k F K K,k E E E,k K M A,k L Q Q,k I J M,k G B S,k G B L,k R B A,k J B R,k K J Q,k L T F,k G L D,k F J I,k L Q O,k I Q L,k G J D,k E E Q,k J O T]),
  ([P M Q R,P R S T,P E G O,P D G O,N G I L,P J K M,P E I L,P A B F,P F K M,P B D K],[k R A D,k K L Q,k K L O,k K S B,k K E Q,k R A T,k K O D,k O R I,k D L O,k R B B,k R A R,k K S L,k K S O,k L T D,k M G S,k A B K,k L Q O,k E F M,k I R F,k A I B,k M B I,k G K B,k J R B,k K M A,k L Q Q,k G B L,k M I A]),
  ([N Q R S,P F K Q,N M Q R,P L O S,P I L M,P E I L],[k L Q Q,k E B F,k A S S,k A S R,k J A D,k K S R]),
  ([P L R S,N M Q T,P R S T,P I L M,P J K M,P E I L],[k M L F,k I D G,k M K D,k J A D,k K S T]),
  ([P E F Q,P F M R,P R S T,P L O S,P J K M],[k K S R,k K S T,k M I G,k J R Q,k L Q O]),
  ([P J K M,N B F J,P F K M,N F J L],[k R A D,k L S E,k K J M,k B R R,k O R S,k L D D,k K D R,k K I I,k R A F,k K J S,k K L L,k K L M,k K L O,k L S F,k A I D,k K I B,k O J J,k R A Q,k R B D,k L Q J,k M F E,k M E Q,k M F T,k L I F,k K S K,k R B E,k F J J,k R B F,k D L O,k G J R,k G L J,k R B G,k J A E,k G K B,k K J Q,k E E L,k M A K]),
  ([N M Q T,P I L R,P F Q R,P R S T,N D E J,P D G L,P L O T,P L O S,P I L M,P K M O,N I J M,P E I L,P A B F,P F K M],[k K S R,k J A D,k M D R,k M F L,k D R L,k D O D,k B M K,k I D F,k F T K,k F T M,k B M E,k K Q L,k J S D,k J Q B,k K T B,k E E Q,k J D A,k A G L,k R B E,k M A L,k F K I,k G L Q]),
  ([P M Q T,N L M Q,P R S T,P D G O,P D G L,P L O S,P I L M,N J K M,P E I L,P A B F,P F K M],[k R A D,k K F J,k K M M,k F K F,k D R M,k K M K,k L E M,k G F B,k L S L,k M F L,k K M Q,k K M L,k J T E,k J S E,k B L A,k K T D,k K T B,k J E A,k J B L,k B M D,k D O E,k J Q B,k F T K,k G A A,k E E Q,k E O Q,k I Q K,k K M T,k F K I,k K M A,k E B F,k G B Q,k J D A]),
  ([P R S T,P D G O,P D G L,N G I L,N J K M,P E I L,P A B F,P F K M],[k K M K,k L E M,k K L L,k G F B,k L S L,k K L Q,k K L O,k K L M,k K F J,k L J R,k K Q K,k J K O,k K S R,k J A D,k R B K,k I D G,k R B J,k D L O]),
  ([N B F J,P F K M,N F J L],[k R A A,k R A D,k O R S,k K E O,k L S E,k B R R,k K J M,k R B I,k K M K,k K M L,k K M M,k K M Q,k L E M,k K R S,k F O F,k K J S,k K L L,k K L M,k L S F,k G F B,k K I A,k K I B,k L S L,k R B L,k K Q Q,k M T L,k G O S,k F K B,k K T A,k I A B,k J B L,k E B J,k B M A,k J O B,k F J T,k K S S,k B A O,k E E O,k D O M,k J A D,k B A L,k I L S,k D O A,k K T D,k G D Q,k F T K,k J E K]),
  ([N A D E,N J K R,P G O R,N D E G,P J K M],[k R A A,k B T B,k L K F,k G K O,k K T S]),
  ([N B M Q,P B E I,P A D E,P I L Q,N A B F],[k I O O,k Q A T,k K J M,k F L B]),
  ([N A B M,P A D E,N F M Q,P I L Q,P J K M,P B J K],[k I E Q,k L R O,k L R G,k G G M,k K J M]),
  ([N G I L,N R S T,P J K M,P B F M,P B F J,N E F K],[k L D Q,k K Q Q,k M K R,k L D M,k K Q S,k K D M,k K D L,k K K Q,k K L M,k K L Q,k D L M,k K T E,k M K Q,k L Q J,k L R E,k D O M,k E T S,k L E D,k R B O,k R B R,k E F J,k M B K,k R B Q,k K M T,k K J F,k E T K,k G G A])
]
private def rs40 : List (List Lit × List Cid) := [
  ([N O R S,N R S T,P F K M,N F J L],[k R A A,k R B M,k K D M,k L E M,k K M K,k K S B,k K E Q,k A F Q,k R B S,k F O D,k L R Q,k L L K,k L D Q,k K Q Q,k M K R,k L D M,k K Q S,k L A O,k K Q F,k E A R,k L Q J,k K G G,k M O S,k E T S,k E F J,k M F Q,k D K R,k M B M,k F S S,k L T B,k O M I]),
  ([N R S T,P F K M,N F J L],[k R A A,k R B M,k K D M,k L E M,k K M K,k L D O,k L D M,k L D Q,k K Q S,k O S O,k K M R,k K E Q,k A F Q,k K S B,k O O Q,k K Q Q,k R B S,k F O D,k F M J,k L R Q,k R B T,k M K Q,k I A M,k K Q G,k D J A,k M B L,k E F J,k E F L,k B K L,k I B T,k K M T,k L E A]),
  ([P Q R S,P M Q R,P R S T,N K M T,P B F J],[k K B D,k F A R,k K M T,k M B K]),
  ([N B M Q,P G I L,P A F M,P F K M,N F J L],[k R A A,k R B M,k K D M,k L E M,k K M K,k K Q S,k F M J,k L L K,k L D R,k R D A,k L D M,k O S O,k K M R,k K B B,k K Q F,k L Q J,k R D B,k K Q M,k M L F,k L D O,k L A O,k O O Q,k M B M,k M B L,k L T B,k D J B,k L Q O,k E I G,k M G Q,k A T R,k D K S,k M F Q,k F S S,k O M I]),
  ([P B M Q,P A B M,N Q R S,P M Q R,P R S T,N O Q T,N K M R,N K M S,P B F J],[k O S O,k K M S,k E F K,k A I B,k O G A,k E F M,k L D T,k L Q O,k K O A,k K Q I,k B K R,k B Q B,k E F L]),
  ([P A B M,P F K M,N F J L],[k R B M,k K D M,k L E M,k K M K,k L D R,k R D A,k L D M,k O S O,k K M R,k K B B,k K Q F,k L Q J,k R D B,k K M A,k M L F,k M L D,k L D O,k L D Q,k K Q S,k K S B,k A B I,k R D E,k M B K,k R D D,k K F L,k K K Q,k K L O,k D L O,k D S B,k K T E,k L Q O,k E F M,k Q B A,k M B R,k I R L,k K O D,k L M E,k E T O,k B T B,k G J L,k F L B,k K J M]),
  ([N E I L,N J K Q,N D E G,N A B M,P G O Q,P J K M],[k L R Q,k K I S,k K J M,k O O B,k L R J,k I F B,k B T B,k G I R]),
  ([P F K M,N F J L],[k R A A,k K E Q,k R B M,k K D M,k O S O,k A F Q,k L E M,k K M R,k K M K,k L D M,k L D O,k L D R,k R D A,k K B B,k M L F,k K Q F,k L Q J,k R D B,k K M A,k R D F,k L R Q,k F O D,k K K Q,k K L O,k D L O,k K T E,k L Q O,k L Q Q,k F A B,k L D T,k R D G,k G J R,k L R O,k B T B,k L K F,k G I R,k K T S]),
  ([N Q R S,P K R S,P D E J,P E G O,P K M R,N L M Q,P F J M,P L O S,P B F J,P J L O],[k R A D,k L D D,k K D R,k K I I,k K M A,k K Q Q,k E B F,k E Q F,k E S R,k G J D,k I S Q,k L T S,k I A D,k F A O]),
  ([N A D E,P K M R,P K M Q,N L M R,N L M Q,P E J K,N D E I,P F J M,P L O S,P L O R,N G I O,N D E G,P B F J,P J L O],[k R A A,k K L T,k B T B,k L K F,k B T D,k K T T,k L A D,k L A B,k L A A,k L M G,k K M T,k J T R,k J T K,k K O D,k D M D,k R D J,k Q M F,k E T B,k G L K,k M B B,k F A Q,k E B J,k D O M,k E S T,k G L B,k L A F,k L T S,k I A B,k F A M]),
  ([P M Q R,P Q R S,P E G I,P E I L,P B F J,N F J L],[k Q M F,k R D I,k L L K,k K L L,k L L Q,k A Q J,k K M K,k G E M,k O R S,k K T E,k K F D,k K L M,k K L O,k K T Q,k K D T,k K S D,k Q B G,k K S E,k Q B M,k K M L,k K M M,k R D K,k L R L,k K R K,k L T R,k O R T,k K B Q,k O D M,k L E E,k J T L]),
  ([P Q R S,P E G I,P E I L,P B F J,N F J L],[k R D I,k L L K,k K L L,k G E M,k O R S,k K T E,k K F D,k K L M,k K L O,k L L Q,k K T Q,k K D T,k K S D,k Q B G,k K S E,k Q B M,k A Q J,k K M L,k K M M,k R D K,k L R L,k R D L,k I A B,k I O G,k A R I,k E F E,k A Q O,k K M T]),
  ([P F J Q,P J Q R,P R S T,P A B K,N F K R,P B F J],[k I R E,k A R L,k E F I,k A Q R,k K O D]),
  ([P E G I,P E I L,P B F J,N F J L],[k R D I,k O R S,k K T E,k L L K,k K F D,k K J G,k K L L,k K L M,k K L O,k G E M,k L L Q,k K T Q,k K D T,k K S D,k K S E,k A Q J,k Q B G,k Q B M,k K M K,k K M L,k K M M,k R D K,k L R L,k K R K,k I K O,k A E T,k R D M,k K M A,k K Q Q,k I A E,k R D O,k L M E,k B R J,k O M S,k I F S,k E D D,k E I O,k I A D]),
  ([N B K L,N G I O,P R S T,N I L M,N E G I,P E I L,P B F J],[k D B F,k K K Q,k K D M,k L T B,k L T A,k L S T,k O M I,k K K T,k K R A,k K Q S,k K R D,k K O D,k K M M,k E T O,k Q B L,k D T K,k E I O,k K A E,k I F S,k O S E]),
  ([N F K R,N L R S,N A B K,P B K M,P D E G,P R S T,N E G I,N F J L],[k R A A,k R D I,k K K Q,k M E I,k O O Q,k K K O,k M G K,k B I A,k B G T,k D J R,k L O A,k F A O,k D T K,k L B M,k Q B L,k F M S,k K K T,k L R M,k F S R]),
  ([N G I O,P R S T,P E I L,P B F J,N F J L],[k R D I,k R D Q,k K K Q,k M E I,k K D M,k D B F,k R D R,k O O J,k K R J,k L E S,k L R K,k R D S,k K S E,k E T O,k D I M,k K O D,k B L D,k L A R,k D T K,k F S S,k F S R,k O M I,k K K T,k O S M]),
  ([N Q R S,P E I L,P B F J,N F J L],[k R A A,k R D I,k R D Q,k K K Q,k M E I,k K Q B,k A D F,k A D G,k K D M,k O O Q,k K K O,k O Q A,k K Q M,k K Q Q,k R D T,k L M Q,k M F B,k I A S,k A S S,k L D T,k E T O,k K O A,k G Q E,k K O D,k Q G T,k E G B,k D B L]),
  ([P J K Q,P R S T,P E I L,P B F J,N F J L],[k R A A,k R D Q,k R D I,k K K Q,k M E I,k O S O,k K M R,k R D T,k L M Q,k B K E,k R E A,k O R J,k F K T,k D T G,k Q G O,k D B I,k K Q A,k F K S,k K Q F,k F O D,k O O Q,k K K O,k K Q T,k L S A,k Q G R,k E F O,k A B D,k M B T]),
  ([P R S T,P E I L,P B F J,N F J L],[k R A A,k R E A,k R D I,k R D Q,k K K Q,k M E I,k A D F,k O O Q,k K K O,k R D T,k L M Q,k O R J,k F K T,k D T G,k R E B,k K M T,k F A Q,k E I Q,k I O I,k F M I,k K R D,k I G M,k K A F,k O S F]),
  ([P L M Q,P A B F,P E I L,P B F J,N F J L],[k K D M,k K R A,k K O D,k E D R,k R E A,k K Q T,k K M T,k E T K,k K R B,k R E D,k R D I,k R D Q,k K K Q,k M E I,k K Q A,k O O Q,k K K O,k O R T,k B J D,k E D T,k Q B E,k E D B,k K K T,k O S B,k L S O,k J T M,k D B F,k E A R,k M G L]),
  ([P A B F,P E I L,P B F J,N F J L],[k R E A,k R D I,k R D Q,k K K Q,k M E I,k K Q S,k K R B,k K M L,k R E E,k D T G,k E I K,k J T O,k I F S,k O S D]),
  ([P J K M,N F K M],[k K E R,k A Q J]),
  ([P E I L,P B F J,N F J L],[k R A A,k R D I,k R E G,k K M L,k K M K,k M E G,k O O Q,k K K O,k O Q A,k R D Q,k K K Q,k K K R,k A D F,k M E I,k K Q A,k K Q D,k R E A,k R E D,k R E F,k O M S,k F O K,k F M J,k B R G,k Q F G,k I D B,k Q G L,k E T S,k L E D,k O S B,k D T G,k D R J,k L B B,k E T Q,k I O I,k F S S,k F S T,k Q G D,k O B G,k K J O,k D B F,k D B L,k Q G E,k O B F,k E F G,k M F B,k F O Q,k K G G,k F A K,k E A R]),
  ([P A D E,N A B F,P I L M,P D E I,P B J K,P K M O],[k F L B,k L R G,k Q A S,k A B M,k K R K]),
  ([P O R S,N M Q S,P M O R,P L O R,P I L M,P B F J,P K M O],[k K A M,k I D E,k L E A,k L Q A]),
  ([N R S T,N O R S,N L M R,N E J M,P F J M,P E G O,P B F J],[k E B J,k D O M,k E S T,k G L B]),
  ([P F M Q,P Q R S,P F J M,P E G O,N I J Q,P D E J,P L O R,P I L M,P B F J,N F K M],[k M E G,k L E K,k D R G,k A F Q,k M E I,k K K Q,k K T E,k K F D,k K F B,k D B S,k R E G,k K M M,k K M K,k E T S,k A R F,k D R J,k E T B,k E S S,k I O G,k L A F,k G T F,k R E K,k R E L,k F A Q,k K M T,k L E B,k K T T,k K B I,k G F A,k D O E]),
  ([P J M Q,N F M Q,P F J M],[k A R G,k A R I]),
  ([P Q R S,P F J M,P E G O,P B F J,N F J L],[k R E I,k K J M,k K T O,k O O L,k K L D,k K L B,k R D I,k R E G,k K M L,k M E G,k O R S,k Q M F,k R E M,k R E O,k I A B,k D R L,k F K T,k F A L,k K B Q,k B O G,k L T S,k L E E,k Q A O,k J T K,k R E L]),
  ([P F J M,P E G O,P B F J,N F J L],[k R E I,k K J M,k O O L,k K L E,k K L B,k R D I,k R E G,k K M M,k K M K,k M E G,k O R S,k L E K,k D R I,k R E Q,k K M A,k I A S,k L D T,k L Q A,k G I R,k R D J,k L A A,k K O D]),
  ([N Q R S,N A D E,P B F J,N F J L],[k R D I,k R E I,k K L B,k M E I,k K K Q,k K T E,k B T B,k R E R,k L L M,k K L S,k K E B,k K E A,k B T I,k K L E,k R E G,k K M K,k O R S,k K M A,k I A S,k I A E,k L M E,k L D T,k L B F,k L Q A,k F T Q,k G J J])
]
private def rs41 : List (List Lit × List Cid) := [
  ([P M Q R,P Q R S,P J M Q,P B F J,P K M Q],[k Q M F,k K B Q,k J T O,k L E E]),
  ([N A D E,P B F J,N F J L],[k R D I,k R E I,k K L B,k M E I,k K K Q,k K T E,k K F D,k K F B,k D B S,k K J M,k K T O,k K E B,k K E A,k K L D,k R E G,k K M M,k K M L,k K M K,k B T B,k B T I,k R E R,k O S D,k L L M,k L L O,k K L R,k R E S,k R E T,k D O A,k L Q A,k Q A M,k Q B D,k L A L,k L E B,k R E K,k E T B,k G T F,k D O E,k G L R,k K B I,k D O M]),
  ([N F J M,N L M R,N L M Q,N J K T,P E G L],[k O S D,k O S E,k L L O,k D O B,k D O A,k D O E,k K A D,k K A B,k K A E,k M Q I]),
  ([P B F J,N F J L],[k R D I,k R E G,k K M M,k K M L,k K M K,k M E G,k O R S,k K D M,k K D L,k R E I,k K J M,k K L B,k K L D,k K L E,k M E I,k K F D,k K K Q,k K F B,k K T E,k D B S,k R F A,k R E J,k K Q T,k K R A,k K R D,k L Q A,k L Q B,k R F B,k I F S,k E D B,k E D D,k I A B,k D R K,k I A D,k E I L,k E I M,k E I O,k M Q I]),
  ([N R S T,P I L M,N J M Q,P F J M,N F J L],[k R D I,k R E G,k K M K,k R F D,k B R R,k L S E,k K J M,k G E M,k L S J,k A B F,k K R K,k L T R,k K S G,k M E I,k M E G,k D R L,k D R J,k O R T,k K Q Q,k M T L,k O D M,k B O L,k J T Q,k J Q K]),
  ([P I L M,N J M Q,P F J M,N F J L],[k R A D,k R D I,k M E G,k D R K,k D R J,k R F D,k L S E,k K J M,k B R R,k R E G,k K M L,k K M K,k M E I,k G E M,k K J S,k K S E,k K S G,k L S J,k L S F,k A I D,k A B F,k K I B,k K R K,k O J J,k L T R,k R F E,k F K T,k R A R,k K M A,k A T R,k G O B,k G B Q,k J Q Q,k E F I,k I R D,k D R M]),
  ([N I L M,N F J L],[k R A A,k R F D,k K K F,k K L L,k F Q O,k F Q Q,k K D A,k A B L]),
  ([N R S T,P F J M,N F J L],[k R A D,k R F G,k R F F,k R D I,k R F D,k L S E,k K J M,k G E M,k K S D,k A R I,k A Q O,k K M T,k B R R,k L S J,k A B F,k Q B G,k K S E,k J J B,k E B G,k E F F,k I O B,k M E I,k K L M,k K S F,k J L F,k I D E,k K J S,k L S F,k K I B,k Q B M,k E B J,k D O M,k J L G,k G D Q]),
  ([P F J M,N F J L],[k R F D,k B R R,k R D I,k L S E,k K J M,k R F G,k G E M,k L S J,k A B F,k K S D,k Q B G,k K S G,k K S E,k M E I,k R F F,k A R I,k J J B,k J Q J,k A Q O,k E B G,k E B F,k K M T,k E F F,k M B A,k R F I,k I D G,k J Q R,k D L O,k G K B]),
  ([N F J L],[k R F D,k L S E,k K J M,k R F G,k R F J,k L L Q]),
  ([N F J M],[k R F K,k O Q E]),
  ([P D F J],[k R F K,k L B A]),
  ([N F L M],[k R F L,k O Q D]),
  ([N A D F],[k R F M,k R A A,k L K G]),
  ([P E F L],[k R F O,k K S I]),
  ([P E I L,N G I L,P I L M,N M Q T,N E F Q,N F Q R,P R S T],[k J A D,k G K B,k I D G,k D L O]),
  ([N G I L,P I L M,N M Q T,N M Q R,N E F Q,N F Q R,P Q R S,P R S T],[k R F K,k L J S,k K O L,k K F D,k K K Q,k K L M,k K F B,k K T E,k J K L,k L Q J,k D B S,k R F S,k O O S,k K J M,k D D O,k L S E,k I O F,k L E F,k L D M,k F A Q,k D O A,k K M T,k G F A,k K T T]),
  ([P I L M,P J M Q,N E F Q,N F K T,P Q R S,P R S T],[k R F L,k R A A,k R F K,k R E O,k K S K,k J Q J,k F K O,k J Q R,k O Q I,k R F T,k M E I,k M I E,k I T B,k L F M,k I F E,k I F O,k A S K,k A S L,k A D F,k I D G,k A D Q,k B A A,k B L B,k K O O,k D K S,k D G F,k A D O,k K T Q,k A B O,k A B R,k E F O,k I R R,k L K D,k O K O,k K M R,k Q M K,k E D G,k F R B,k F Q T,k A A S,k K D A]),
  ([P J M Q,N E F Q,N F K T,P Q R S,P R S T],[k R F L,k R A A,k R F K,k J Q R,k M I K,k O Q I,k L J S,k R E O,k F K O,k J Q J,k R G A,k O Q R,k K L L,k K Q A,k D T J,k D T K,k Q S M,k D S I,k K B S,k M F G,k L E F,k K M T,k K Q F,k K S D,k A T E,k L S E,k L K E,k G E A,k M L G,k K B I,k A I F,k K O O,k K M M,k G M Q,k K G T,k Q K A,k E D G]),
  ([N I L M,N E F Q,N F K T,P Q R S,P R S T],[k R F K,k R A A,k R F L,k L J S,k K O L,k R G B,k B J D,k J Q R,k M I K,k O Q I,k Q M F,k B Q J,k K L L,k D T I,k D T G,k J Q O,k F K T,k F A R,k M T R,k K M L,k G M L,k I Q A,k L S D,k M J Q,k K S B,k L K E,k K B D,k G E A,k Q M E,k K M T]),
  ([P M Q R,N K M T,N E G I,N E F Q,N L M R,P Q R S,P R S T],[k R F K,k R A A,k R F L,k K B D,k K M T,k K M Q,k L J S,k K O L,k F K K,k R D B,k M T R,k L K E,k L S D,k Q M E]),
  ([P G I L,N E F Q,N F K T,P Q R S,P R S T],[k R F K,k R A A,k R G D,k R G B,k J Q R,k M I K,k M E I,k O M D,k K S B,k A S K,k A S L,k M L F,k K B D,k K O O,k K M T,k D I S,k B I J,k M K B,k A T D,k R G E,k G M T,k L Q J,k Q M K,k K O I,k K M R,k L E J,k O K O,k L K E]),
  ([N M Q R,N G I L,P I L M,N J M Q,N E F Q,N F Q R,P Q R S,P R S T],[k K L M,k D R J,k L Q J,k R F T,k K F J,k L I F]),
  ([N E F Q,N F K T,P Q R S,P R S T],[k R F K,k J Q R,k L J S,k K O L,k R G B,k R G D,k R G F,k R G G,k F K T,k F A R,k K M L,k I Q A,k M J Q,k L S E,k M L F,k K J M,k D L O,k G K B]),
  ([P J K M,N G I L,N F K T,P Q R S,P R S T],[k R F K,k R F L,k K L M,k O R E,k R G I,k M B A,k F A Q,k K M T,k M J R,k M L G,k D L O,k K L O,k M B I,k F A R,k K O O,k G M T,k K S K,k L J S,k K O L,k A R E,k A Q O,k Q D L,k R B G,k L S E,k G J R,k K J M]),
  ([N G I L,N F K T,P Q R S,P R S T],[k R F K,k L J S,k K O L,k A R E,k R G I,k M B A,k F A Q,k K M T,k A Q O,k K S D,k M J R,k J Q R,k M I K,k K F D,k K K Q,k K L Q,k K F B,k K T E,k O R F,k D B S,k A S O,k R G J,k K M K,k K M M,k A S D,k K B I,k G E L,k D O E]),
  ([N K O R,N G K O,P A B F,P B D G,P G I L,P R S T],[k K M R,k O K R,k D E R]),
  ([N B F K,P A E I,P D I L,P E I L,N F K L],[k F R B,k F Q T,k A A S,k K D A]),
  ([P I L M,N F K T,P Q R S,P R S T],[k R F K,k R A A,k R G I,k M B A,k F A Q,k K M T,k M J R,k M L G,k J Q R,k R G K,k M I E,k D G F,k D K S,k M B I,k F A R,k K O O,k G M T,k L J S,k K O L,k A R E,k A Q O,k K S D,k O Q I,k M E I,k O M D,k I F E,k A D F,k A B Q,k E F O,k I R R,k L K E,k R G M,k O S I,k E D G,k D I Q,k Q M K]),
  ([N F K T,P Q R S,P R S T],[k R A A,k R F K,k L J S,k K O L,k A R E,k O Q I,k J Q R,k M I K,k R G I,k K S T,k M B A,k M B I,k F A Q,k F A R,k K M T,k A Q O,k M J R,k K S D,k M L G,k K O O,k G M T,k O K F,k R G K,k M I E,k D K S,k D G F,k R G O,k G E A,k O Q R,k D T J,k D T K,k A D F,k D S I,k L E F,k K B I,k R G M,k L K E,k G M Q,k E D G]),
  ([N F K L,N B F K,P F K M,N E G I,P K M Q,P E I L,P Q R S,P R S T],[k R A A,k A D F,k K K Q,k F O F,k R G M,k K R S,k E G S,k I G G,k K K F,k K M K,k E I I,k R B F,k M I E,k D G F]),
  ([P F Q R,P D I L,P F K O,P F K M,N E G I,P K M Q,N B F J,P Q R S,P R S T],[k R F K,k R A A,k R F L,k R A D,k R A B,k A S J,k F K I,k K M T,k Q M F,k B Q J,k F K T,k O S G,k L F D,k K F I,k D R J,k F J G,k K K Q,k L K J,k L J S,k K O L,k A R E,k F J J,k K S R,k F A D,k E I I,k I L R,k I G K,k Q A R,k I G J,k K M M,k G A B,k K M R,k K K S,k F K F,k D T I,k F K G,k D T K,k K Q F,k Q J Q])
]
private def rs42 : List (List Lit × List Cid) := [
  ([N K O R,N E G I,P A B F,P R S T],[k R A A,k R F K,k K R E,k L S E,k A I F,k K G T,k A D F,k A D G,k K K Q,k K M R,k R G L,k O T A,k O S J,k K K S,k O R Q,k L S D]),
  ([P F Q R,P F K O,N E G I,P K M Q,N B F J,P Q R S,P R S T],[k R A A,k O Q J,k K K R,k K K Q,k L J S,k E I I,k I G I,k A D M,k D G E,k F O S,k R G S]),
  ([P F K O,N E G I,P K M Q,P A B F,P Q R S,P R S T],[k R F K,k R A A,k R G T,k A D F,k K K Q,k K R E,k L S E,k K J M,k O S I,k F K G,k K Q F,k R I A,k M I L,k R G M,k R G R,k K K F,k M E I]),
  ([N F K M,N L M R,N F K L,N M Q S,P A E I,P G I L,P A B F,N E F K,P R S T],[k R F K,k K R E,k L S E,k K J M,k M E I,k D I L,k K K F,k D T I,k D T K,k R G M,k M F G,k K B I,k E D Q]),
  ([P F K M,N E G I,P K M Q,P A B F,P Q R S,P R S T],[k R F K,k R I B,k O Q G,k K R E,k L S E,k K J M,k E D G,k R G R]),
  ([N E G I,P K M Q,P A B F,P Q R S,P R S T],[k R A A,k R F L,k R F K,k F K T,k K R E,k L S E,k K J M,k R G Q,k K S G,k Q M F,k B Q J,k O S G,k K K Q,k A D F,k L F D,k K F I,k D R J,k F J G,k R I B,k O Q G,k R I E,k M E I,k R I D,k K K F,k D T I,k M I K,k R G M,k M F G,k F A D,k A G E]),
  ([P G I L,P E G I,P K M Q,P Q R S,P R S T],[k R F R,k R F K,k R A A,k F K T,k R G Q,k K S G,k L J S,k K O L,k O M D,k G E A,k L L L,k K Q A,k D T G,k Q F E,k Q S M,k L J B,k K M T,k K B S,k K Q F,k M I L,k K S R,k E I I,k M D L,k I G F,k F O A]),
  ([P K M Q,P A B F,P Q R S,P R S T],[k R F K,k K R E,k L S E,k K J M,k R G Q,k K S G,k L J S,k K O L,k A R E,k F J J,k R I F,k R I G,k K J S,k K L L,k K L O,k D L M,k L S F,k G E M,k G G A,k K I A,k K I B,k A S G,k R B L,k K S K,k L I F,k R B F,k D L O,k G L J,k G J R,k R B G,k G K B,k J A E,k F A D,k K J Q,k M A K]),
  ([N G I L,N D E G,P A B F,P Q R S,P R S T],[k R F K,k L J S,k K O L,k R I I,k G M L,k K M L,k K R E,k L S E,k K J M,k K J S,k K L M,k L S F,k L Q J,k K I B,k F B E,k O J J,k M D D,k R B D,k K I I]),
  ([P E G I,P A B F,P Q R S,P R S T],[k R I I,k O R D,k R G Q,k K S G,k K T E,k R I J,k O M D,k G E A,k D T G,k M G F,k F K K]),
  ([P M Q R,P A B F,P Q R S,P R S T],[k R F K,k R A A,k R I K,k A D F,k K K Q,k L J S,k R I I,k O R D,k B M G,k K O L,k G M L,k K R E,k L S E,k K J M,k F K K,k F A R,k M G F,k M F O,k M B I,k D G E,k R G E,k R G M,k E D K]),
  ([P A B F,P Q R S,P R S T],[k R I I,k R I K,k O S G,k R G T,k R I L,k L Q J,k D S I,k K Q F,k L F G,k K B B]),
  ([P Q R S,P R S T],[k R F K,k R A A,k L J S,k K O L,k R G Q,k K S G,k R I M,k L K E,k L E J,k I M I,k I Q A,k M A F,k L E F,k L L B,k L E G,k K O I,k F A D,k F A R,k B M A,k Q D A,k L Q J,k D T G,k D O A,k L D M,k K M K,k J K O,k K R K,k M E I,k G E L,k A B M,k K K Q,k D A A,k L R I]),
  ([P K M Q,P B F J,P E G I,P R S T],[k R F L,k R F K,k R A A,k R I O,k L E F,k E B F,k E S R,k L E G,k L L B,k M A F,k K D M,k K T E,k K M A,k L D M,k E F B,k F A M,k E T G,k B K M,k K F J,k A B M,k O I E,k F A O,k L R I,k K F B,k D O E,k D R M,k D A A,k G E L,k L R L,k B T B,k L K F,k G J D,k L A G]),
  ([P B F J,P E G I,P R S T],[k R F L,k R F K,k R A A,k K T E,k R I O,k K M A,k K D M,k L E J,k L T M,k L E L,k K O J,k L Q Q,k L D T,k R I Q,k K M L,k A Q J,k L D O,k L D R,k K S B,k L Q O,k M L F,k G E A,k F A B,k K O O,k D L O,k I R K,k E F M,k R D G,k G J R,k L R O,k B T B,k L K F,k G I R,k K T S]),
  ([P B F K,N K M Q,P E G I,P R S T],[k R A A,k R F L,k K M L,k A Q J,k K S B,k R I O,k E A T,k R I R,k L S E,k K J M,k L K E,k K T E,k K D K,k L E L,k G E A,k K J S,k L S F,k K I B,k O J J,k R B D]),
  ([N B D K],[k R A D,k K I I,k A E R,k K D R,k K D S]),
  ([N G I L,P E G O,N K M Q,N B F J,P R S T],[k R A A,k R F L,k R I T,k K M L,k A Q J,k R I O,k E A T,k L S E,k K J M,k L K E,k K J S,k R B D,k L S F,k K I B]),
  ([P E G O,N K M Q,P E G I,P R S T],[k R A D,k R A A,k R I S,k L S J,k R I O,k E A T,k K M L,k R I R,k L K E,k K G Q,k B O Q,k K Q F,k K Q M,k K M A,k G J G,k R J A,k O M D,k G E A,k L L L,k K K F,k M G F,k L O I,k M I B,k E E E,k K S R,k I J M,k I J S,k M D Q,k I T L,k L L F,k L K B,k D E F,k A J S,k Q S S,k A J R,k M J O,k K I F,k K T A,k F Q J,k J B O,k I F F,k L Q O,k E I G]),
  ([N K M Q,P E G I,P R S T],[k R I R,k L S G,k L S E,k K T E,k O R Q,k R I O,k K G Q,k B O Q,k K Q F,k K M L,k R I S,k L S J,k R J B,k A L T,k A M O,k A M M,k A I M,k O J J,k B R J,k D D K,k A I Q,k O O T,k K I B,k Q S S,k K I F,k L S F,k K J S,k O M D,k G E A,k L L L,k K K F,k M I B,k A O E,k F Q J,k A O D,k I F F,k E B L,k E I G,k L Q O]),
  ([N D G I,P I M Q,N E F K,P E G I,N Q R S],[k K J S,k K J T,k G E A,k I T K,k L O I,k K S R]),
  ([P J K M,P K M Q,P E I L,P E G I,N Q R S],[k R F L,k R A D,k A Q J,k E O L,k L I D,k M F E,k K S B,k E A I,k R J E,k L L F,k K L L,k K L O,k R B E]),
  ([P E F K,P I M Q,N Q R S],[k R F K,k K S D,k K S E,k M F G,k Q B O,k E B F]),
  ([N F K M,N E F K,P E I L,P E G I],[k O Q F,k G E M,k G E A,k K L L]),
  ([P F K M,P D G I,P E G I,P R S T],[k R A A,k R I T,k R I R,k L S F,k K I B,k K I A,k R I O,k L S E,k K J M,k R J D,k R J F,k K M K,k L D F,k K M M,k L K E,k E D G,k A J I,k R B L,k O J L,k I S A,k L A E,k F K F,k O I L]),
  ([P D G I,P E G I,P R S T],[k R A A,k R F L,k R A D,k R I O,k R I R,k L S E,k K J M,k R J D,k R J F,k K M K,k K F J,k L K E,k K T E,k K M A,k L S F,k K I B,k O J J,k R J J,k R J I,k K S E,k K S G,k L S J,k R J G,k A B F,k E A I,k K R K,k J J B,k L T R,k G B Q,k D R K,k G G L,k G O B,k A T R,k E F I,k J Q Q,k I R D,k D R M]),
  ([P E F K,P E G I,P R S T],[k R F K,k R J K,k K J S,k O M D,k R I O,k R I R,k L S E,k K J M,k R J D,k R J F,k K M M,k K G Q,k B O Q,k K Q M,k K M A,k K S D,k K S G,k R J G,k M F B,k M J T,k E A I,k D M B,k G T S,k O D Q]),
  ([P E G I,P R S T],[k R A D,k R A A,k R I O,k R I R,k L S E,k L K E,k K J M,k A L R,k R J D,k R J F,k K M K,k K M M,k R J K,k K G T,k K J S,k O M D,k L L L,k K Q B,k R J L,k R J I,k R J E,k E D G,k M G G,k K R S,k F K F,k J Q B,k E A I,k L S L,k E E E,k D T K,k K T A,k E E Q,k L T K,k J B I,k M E A,k A I S,k K K B,k K J R,k F Q F,k I Q O,k I E J,k F M F]),
  ([N Q R T,N B F J,N E F K,P R S T],[k R F K,k R J M,k R I O,k O I E,k D J Q,k D B F,k Q S S,k L S D,k O J I,k K K S]),
  ([N I L M,N B F J,N I M Q,N E F K,P R S T],[k R A A,k R F K,k R J O,k L S E,k K J M,k L K E,k R I O,k E A I,k L I T,k R J M,k A D F,k K Q M,k K K F,k B F S,k D T T,k F J B,k M L E,k L J L,k O R B,k R G M,k O D S,k E D K]),
  ([N B F J,N I M Q,N E F K,P R S T],[k R A A,k R F K,k R I O,k E A I,k R J M,k K K Q,k K Q M,k R J O,k R J Q,k M E I,k I F O,k F K D,k E I E,k K M L,k M F O,k O D R,k D T T,k K F E,k M L E,k O S T]),
  ([P Q R T,P B F J,P M Q R,P R S T],[k R F K,k R I O,k L E J,k K O J,k L Q Q,k L D T,k K F L,k D S B,k M A F,k R J M,k K K Q,k E T D,k F A M,k M E K,k K M L,k D T T,k L D R,k M L E])
]
private def rs43 : List (List Lit × List Cid) := [
  ([N K M T,N J L Q,N I M Q,N E F K,P R S T],[k R F K,k R F Q,k R I O,k E A I,k R J R,k R J S,k O I E,k R J M,k A M B,k A M A,k L E J,k K O J,k L Q Q,k L D T,k K O A,k K D M,k Q G A,k L E L,k L L B,k L T M,k K K Q,k K M Q,k D I O,k M L F,k L D O,k K O O,k L Q O,k I R K,k F A B,k E F M,k M G Q,k Q B Q,k I E Q,k I F A,k D K S,k D K A,k F T A,k I D S,k B T D]),
  ([N J K M,P B F J,P R S T],[k R F K,k L E G,k M A F,k K D M,k R J M,k K K Q,k K M K,k K M M,k L E M,k F A O,k M E I,k D T K]),
  ([N I M Q,N E F K,P R S T],[k R F K,k R J M,k K K Q,k R I O,k E A I,k R J R,k L E J,k L T M,k K O J,k R K A,k L D O,k L D R,k L Q O,k R J T,k F A B,k E S M,k A T R,k D T T,k M F O]),
  ([N E F K,P R S T],[k R F K,k R A A,k R J M,k K K R,k K K Q,k R I O,k R K B,k L F R,k L F S,k E B F,k B O E,k O R A,k L E F,k L F M,k L K E,k R J O,k K K F,k D T K,k F J B,k M I K,k D T T,k E E M,k I M J,k I L Q,k A B L,k K D A]),
  ([P R S T],[k R F K,k R I O,k K M A,k K Q M,k R J M,k K K Q,k R K D,k K S B,k K S D,k K S G,k R J G,k R E G,k M E I,k M F B,k M J T,k E A I,k K M M,k R K A,k D J O,k G T S,k O D Q]),
  ([N Q R S],[k R K E,k K Q Q]),
  ([N Q R T],[k R K F,k Q M F]),
  ([N B D I,N F L Q,N B F L,N D F L],[k R A A,k O Q K,k K D A,k K I F,k A B L,k G A O,k F S G,k K L T]),
  ([P L Q R,P G I L,N B F J,P E F K],[k R A D,k R A A,k R F O,k R K F,k R K G,k R F K,k R K E,k L K E,k K S B,k R E G,k K M L,k K S D,k M F G,k M E I,k D T G,k E I L,k I F T,k K S F,k K S E,k M G K,k E A D,k J L E,k O D O,k D T I,k Q M R,k M I O,k G T M,k K M K,k L S J,k A B F,k K R K,k M A B,k M A A,k L T R,k L S E,k Q B B,k K S G,k J L M,k B M O,k O Q K,k B M Q,k J Q I,k R K I,k F S E,k K K K,k O D R,k G G O,k G G J,k D D J,k D E I,k L Q G,k L S F,k D O M,k K I B,k G D M]),
  ([P I O Q,N E J Q,N J Q S,N E J L,N L Q S,N J L R,N F M Q,N I Q R,N I L Q,N E F M,N B F J,N G J L],[k R F K,k R K E,k L S E,k O D R,k G G O,k G G J,k G K S,k D D J,k D E I,k D M F,k G T O,k L S F,k G M D,k D O M,k K I B,k G B T]),
  ([P G I L,N B F J,P E F K],[k R K F,k R K G,k R F O,k R F K,k R K E,k R A A,k K S B,k R E G,k K M K,k L S J,k L K E,k A B F,k K R K,k L T R,k K S D,k M F I,k K O I,k K M O,k K M L,k K S F,k M I O,k M F G,k Q B B,k K S G,k K S E,k M E I,k M E T,k M G K,k G T M,k D T I,k D T G,k E A D,k B K Q,k Q M R,k O D O,k E I L,k J L E,k E F G,k I F T,k R K J,k K O L,k A R E,k J L D,k G G R,k J Q M,k D D O,k M B B,k R K K,k K G G,k K K K,k K L T,k E A R,k J L L,k F S G,k F S E,k A B L,k K D A]),
  ([N F M Q,N B F J,P E F K],[k R A A,k R F K,k R K G,k R K E,k K S B,k Q B B,k K S D,k M F I,k D J T,k L S D,k R K L,k K J S,k L S F,k K I B,k O J J,k K F D,k K L T,k R E G,k K M K,k L S J,k L K E,k A B F,k K R K,k L T R,k L S E,k K M L,k K S G,k D J G,k G G O,k G G L,k K B Q,k D D J,k K F F,k M J S,k L Q E,k D O M]),
  ([N B F J,P E F K],[k R A A,k R K F,k R F K,k R K G,k R F L,k R A D,k R K E,k K S F,k K S E,k M G M,k E B J,k J L G,k K S D,k M F I,k K O I,k M F G,k K S B,k M E G,k L S J,k L K E,k A B F,k R K L,k K J S,k L S F,k K I B,k R K M,k A R F,k J L Q,k A Q O,k D R J,k O D L,k K O A,k J L F,k E F G,k I D E,k I O B,k D O M,k G D Q]),
  ([P E F K],[k R K E,k R F K,k R K G,k R A A,k R K F,k R F L,k K S B,k K S D,k K S E,k K S F,k M E G,k R E G,k M E S,k M F I,k M F G,k M G M,k K M L,k K M M,k K O I,k E B J,k J L G,k D R O,k R K O,k M A F,k F A M,k E F D,k D T G,k D R J,k L R L,k M E I,k R E O,k L K F,k K K Q,k R E M,k K T E,k B T B]),
  ([N M Q R,P B F J],[k R F K,k R K Q,k L E J,k K O I,k L E F,k K D M,k L Q J,k D T G,k D O A,k L D M,k K M K,k L E M,k Q B B,k M E I,k G E L,k B D L,k K K Q,k B D K,k K T E,k D B S]),
  ([P B F J],[k R K Q,k R A A,k R K F,k R F K,k R K E,k O O F,k K D M,k O S O,k K R E,k L E J,k M A F,k L T M,k L E L,k K O I,k K O K,k L R E,k L E D,k R K R,k F A L,k E T S,k K M L,k Q E R,k R B S,k L D Q,k M O S,k G E A,k M K R,k M K Q,k D K R,k A D F,k A D G,k Q E S,k E A R,k K T Q,k E F T,k L D J,k G R B,k O M I]),
  ([P D E I],[k R K S,k L S E]),
  ([N A B F],[k R K S,k R A A,k L K E]),
  ([N E I L],[k R K T,k K J M]),
  ([N E I M],[k R K T,k K J O]),
  ([N K M Q,P B F K,N E G I,N F M Q],[k R K F,k R L A,k R K Q,k R F K,k R K S,k R K E,k M G D,k K O I,k M G F,k K M L,k D I K,k Q E R,k E D J,k G E B,k M K Q,k O D R,k E A R,k K G G]),
  ([P B F K,N E G I,P M Q R,N F M Q],[k R F K,k R A A,k R K F,k R K G,k R K S,k R K Q,k R F O,k R L A,k R K E,k A D F,k M G D,k K O I,k Q F F,k R L E,k F K B,k E I L,k K B Q,k O D S,k I F T,k E D S,k K G G,k K K K,k K L G,k E A R,k J L L,k F S F,k F S E,k A A S,k K D A]),
  ([P G I L,P M Q R,N F M Q],[k R A A,k R L B,k R K Q,k R K F,k R K G,k M G F,k G E A,k F O F,k M F O,k A D F,k R L F,k R G M,k K I D,k K K F,k D G E,k O I Q,k L F Q,k M K R,k I D I,k E G T]),
  ([N D I L,P M Q R,N F M Q],[k R F K,k R K T,k R K E,k R L A,k R K G,k R K S,k R K Q,k R L B,k R K F,k R L G,k K K Q,k R J I,k F K B,k K M L,k K J S,k L S F,k K I B,k M G D,k K O K,k L R E,k K O I,k K I Q,k A B S,k R A L,k M R E,k L R D,k D G E,k G G A,k G G M,k M S S,k K S M]),
  ([N B F K,P M Q R,N F M Q],[k R F L,k R F K,k R K S,k R K Q,k R L B,k R I T,k R A D,k R L A,k R K E,k R K F,k R L I,k R L G,k K K Q,k R J I,k F K B,k K M L,k K J S,k L S F,k K I B,k K F D,k K L T,k M G D,k K O K,k L R E,k K O I,k M G E,k R E O,k M G F,k A E J,k L K Q,k F R A,k B T Q,k A L A,k A L B,k A K T,k K I L,k A J D,k F Q T,k K I F,k G B R,k G A R,k A I Q,k G A L,k A D D,k A E K,k A D A,k G G O,k A B K,k K S M,k M I R,k J M F,k M S S,k M K Q,k K M T,k L R D,k D O M,k R A G]),
  ([P M Q R,N F M Q],[k R F K,k R K S,k R K T,k R L B,k R L A,k R K Q,k R K E,k M G D,k K O K,k L R E,k K O I,k R L G,k K J S,k K K Q,k L S F,k A I D,k R J I,k K I B,k O J J,k R L J,k E D R,k E D J,k G J K,k M K Q,k D O M]),
  ([N F M Q],[k R F L,k R F K,k R E O,k M G D,k K O I,k R L K,k L Q J,k D R J,k M F T,k K F J]),
  ([P E F M],[k R L L,k K S K]),
  ([N F K M,N M Q R,P B F K],[k R L B,k R K Q,k R A A,k R K T,k R F K,k R K E,k R K G,k R L A,k R K S,k R E G,k D I J,k G E M,k R J I,k K L L,k K Q D,k D T G,k A D F,k A D G,k A I F,k I D B,k L J A,k M F G,k K G T,k O B G,k E D R,k E T L,k A G E,k A S Q,k K M T,k E E O,k Q K Q,k Q K R,k E G A,k M J E,k L S D,k G R B,k D B F]),
  ([N M Q R,P B F K],[k R K Q,k R L A,k R L L,k O S I,k D I Q,k R L O,k E D G,k A G A,k L Q J,k E E G,k K Q G,k I B B]),
  ([P B F K],[k R L L,k R K F,k R L A,k R K Q,k R K G,k R L Q,k E T S,k J L Q,k A G A,k E D S,k D I K,k K B Q]),
  ([N F K M],[k R L D,k R L B,k R K Q,k R L R,k R A A,k R J I,k F R T,k O I Q,k A D F,k A A S,k K D A])
]
private def rs44 : List (List Lit × List Cid) := [
  ([N L O R,P M Q R],[k R F L,k R L A,k R A D,k R L S,k R K F,k R A B,k R L L,k R K G,k R A A,k E I E,k F K B,k K M L,k I F Q,k K K A,k E T S,k I J M,k A T R,k A T Q,k E E L,k F J E,k K L M,k K O I,k L L F,k M A T,k K G T,k F M O,k I J G,k I F I,k L O Q,k L K T,k D F F]),
  ([P G I L,P M Q R],[k R F L,k R F K,k R L A,k R A D,k R L S,k R A B,k R L L,k R K G,k R K S,k R K F,k R K E,k R A A,k R L T,k E I E,k F K B,k K M L,k I F Q,k K K S,k L S D,k K K A,k E T S,k I J M,k A D L,k A T R,k A T Q,k E E L,k J R M,k K S T,k M D Q,k I D R,k L J D,k F J E,k F O F,k I F O,k L L F,k L J K,k L J J,k K K F,k B G D,k K G T,k E A R,k D O M,k B G Q,k I J G,k K G G,k K F F,k D E I,k G Q K,k I L O,k D B F,k A J R,k L L L,k G J F,k K I F,k I J S,k F Q J,k L K B,k I F F]),
  ([P G O R,P M Q R],[k R F L,k R A D,k R K E,k R L S,k R K F,k R A B,k R L L,k R K G,k R K S,k E I E,k F K B,k K M L,k I F Q,k K K S,k L S D,k R M A,k K J S,k L S F,k K I B,k O J J,k K L Q,k L R E,k E T S,k I J M,k J T G,k K T D,k F J E,k K F F,k G D K,k G J D,k J E G,k L T F,k K J Q]),
  ([P M Q R],[k R F L,k R L L,k R K F,k R L S,k R L D,k R K E,k R K G,k R L B,k F J E,k E T S,k J T G,k K T D,k F K B,k K M L,k R L T,k R M A,k K L L,k A M T,k J E A,k L T I,k R M B,k D O M,k M K Q,k J E T,k L I I,k J E E,k I D I,k K J Q,k D L M,k G J E,k B I M,k B I L,k B T I,k E F R]),
  ([P I J M,N B F M],[k R A A,k L T O,k L T J,k A B L,k K D A]),
  ([N D J K,N B D I,N L Q R],[k R A A,k R K G,k R F K,k R M D,k R L B,k R K E,k R I T,k R L A,k K D A,k A B L,k A E L,k O D L,k K I F,k K I D,k L L F,k K L L,k K L M,k K L Q,k D L M,k G A B,k L Q J,k L R E,k G B M,k R A M,k L I R,k M K T,k E A R,k G D S,k G D L,k I L T,k M J E,k E E O]),
  ([P I L M,N D E J,N E F S,P J M R,N E F R,P D I L],[k R L B,k R K E,k J B L,k F T L,k E B J,k J E K]),
  ([N O R S,N B D I,N B F M],[k R A A,k R F K,k R K E,k R L A,k R K G,k R A D,k R M D,k R K F,k R K S,k R L R,k R L S,k R M E,k D R J,k O Q T,k F J A,k R M F,k I J M,k K M Q,k G O S,k K T A,k K M K,k K D J,k K D A,k A B L,k A F A,k K T E,k K I F,k A E L,k A J O,k O J J,k O D L,k K I M,k A G M,k K I D,k K Q F,k K Q K,k D O M,k M E B,k J K O,k K F F,k E E L,k B A K,k I L S,k I L R,k B A L,k G D Q,k K M T,k G I R,k K T D,k J E Q,k L S L,k R M G,k K L L,k D T G,k Q Q Q,k I M L]),
  ([N B D I,N B F M],[k R M D,k R F K,k R K F,k R A A,k R A D,k R L S,k R L M,k R M E,k D R J,k O Q T,k F J A,k K D A,k K D J,k A B L,k A F A,k R M F,k I J M,k K M K,k R M I,k F J T,k K G M,k K Q A,k B M A,k I T B,k K L M]),
  ([P D J K,N G I L,N B F M],[k R K G,k R F K,k R K S,k R L R,k R L S,k R L A,k R K E,k R L B,k R A D,k R M D,k K J S,k L S F,k K I B,k K I A,k K L Q,k L R E,k O D L,k K L M,k K L L,k R M E,k D R J,k I J M,k E O R,k K M K,k K M M,k G F B,k L Q B,k L S L,k E B J,k B M A,k J O B,k F J T,k K S S,k B A O,k E E O,k D O M,k J A D,k B A L,k I L S,k D O A,k K T D,k G D Q,k F T K,k J E K]),
  ([P G O R,N D J K,P E G O,P D G O,P D G L,P K R S,P K M Q,P Q S T,P I L M],[k R K F,k R L A,k R L B,k R I T,k R K E,k R M D,k K F F,k G D K,k G B L,k M J L,k M J E,k L I O,k K T A,k K S S,k B A O,k E E O,k G L O,k J B L,k J A D,k B A L,k I L T,k M A L,k E B J,k D O A,k K T D,k G D R,k F T M,k J E O]),
  ([N G I L,N B F M],[k R K S,k R F K,k R K G,k R K T,k R M D,k R F L,k R K E,k R M E,k D R J,k K J S,k K L L,k K L M,k K L Q,k L S F,k O D L,k A I D,k L Q J,k L R E,k K I A,k K I B,k F J G,k O J J,k R M K,k R M L,k D O M,k M K T,k I D E,k L I R,k L Q A]),
  ([P O R S,P L O R,P A E I,N L M Q],[k R M D,k R L S,k R L B,k L Q J,k I D E,k L J J,k E G R,k F O E]),
  ([N J K M,N A F K,P I L M,N B F M],[k R L M,k R A A,k R L B,k I J R,k R M M,k I K D,k A B L,k A A T,k I T B,k A D F,k A D G,k R M J,k K M K,k G Q A,k O T R,k I E O,k G E R,k L K L,k I E I]),
  ([N A F K,P I L M,N B F M],[k R M D,k R L M,k R A A,k R K S,k R F L,k R K F,k R K E,k R L A,k R M M,k L F M,k I T B,k A D F,k R M J,k I J L,k K K G,k R M O,k L Q J,k L F O,k R M E,k D R J,k F O F,k M I L,k K S R,k R M Q,k B I I,k O S Q,k K K S,k L S D,k O R Q,k D B F,k Q L M]),
  ([P I L M,N B F M],[k R L M,k R A A,k R M D,k R L S,k R K S,k R K E,k R M M,k R M J,k L F O,k I T B,k I J L,k L F M,k A D F,k A D G,k K K G,k L Q J,k R M O,k R M R,k K R S,k K M K,k O S Q,k K K S,k L S D,k O R Q,k D B F,k E G D,k Q L E]),
  ([P J K M,N B F M],[k R L R,k R M D,k R F K,k R A D,k R K F,k R L A,k R K E,k R M S,k D T G,k L J A,k R M J,k K K F,k L L A,k F Q T,k O Q R,k D S I,k R M M,k I J M,k I M M,k L L F,k E E L,k O B G,k M I E,k E E O,k E A D,k M J G]),
  ([P E J K,N B F M],[k R A D,k R K F,k R L A,k R L S,k R M D,k R L R,k R A A,k R M J,k R M S,k K K F,k D T G,k K Q A,k R M T,k K M K,k J K O,k K S R,k M D L,k F Q G,k E E L,k F Q T,k K R R,k R M M,k L T K,k L S L,k I E J,k A I S,k F M F,k K J R,k I M E]),
  ([N D E G,N B F M],[k R L S,k R K F,k R L A,k R M D,k R A A,k R K E,k R M M,k R O A,k L L L,k R M J,k R M S,k K K F,k L L A,k K Q D,k R M T,k K M K,k I D B,k D T G,k K Q A,k J K O,k E E L,k M A S,k F M O,k E E R,k F J T,k E A R,k O R Q,k A M D,k D B F,k G R B]),
  ([N B F M],[k R F O,k R M D,k R L R,k R L S,k R L A,k R K F,k R K S,k R A A,k A G F,k R M J,k R M M,k R M S,k K K F,k K Q A,k D T G,k F Q T,k O T I,k K R R,k F R E,k R M T,k K M K,k J K O,k E E L,k R O B,k L S D,k L S O,k K K S,k K K T,k I E K,k I M L,k F M L]),
  ([P F M O],[k R O D,k R L A,k K R G]),
  ([P M Q S],[k R O D,k R L A,k R L L,k E E F]),
  ([N B F Q],[k R O D,k R L L,k A G J]),
  ([N M O R],[k R O E,k R L M,k D J E]),
  ([P F Q R],[k R O G,k R K F,k R L A,k E E L]),
  ([P L M R],[k R O J,k R F K,k M I K]),
  ([P K M O],[k R O J,k R O I,k R L S,k J K O]),
  ([N M R S],[k R O K,k R K E,k E B J]),
  ([P L Q R],[k R O K,k R M D,k B M I]),
  ([N J K M],[k R O L,k K M K]),
  ([P K M R],[k R O M,k R O Q,k L I G]),
  ([P F M R],[k R O M,k R L A,k R O D,k E E I])
]
private def rs45 : List (List Lit × List Cid) := [
  ([P K Q R],[k R O R,k R M D,k B K L]),
  ([P I L R],[k R O S,k R L M,k R L B,k G J R]),
  ([N J K Q],[k R O T,k K M T]),
  ([N L R S],[k R Q A,k R K E,k E A D]),
  ([N K M Q],[k R Q D,k R O F,k L Q M]),
  ([P D J K],[k R Q E,k R O Q,k R A D,k E O L]),
  ([P G J K],[k R Q E,k R O Q,k O S Q]),
  ([N B D I],[k R Q F,k R O O,k R M F]),
  ([N E G J],[k R Q G,k K K S]),
  ([P D E G],[k R Q J,k R K S,k L S D]),
  ([N E G K],[k R Q K,k O R Q]),
  ([N E G I],[k R A A,k R K T,k R Q K,k R Q L,k R Q E,k R O F,k R O K,k R O Q,k R K E,k R L A,k R O G,k R Q B,k R Q D,k R L B,k R L R,k K K Q,k A D F,k A D G,k A I F,k D B F,k E G D,k O B G,k Q L E,k E E O,k L I R,k M J G,k M K T,k R G M,k K K G]),
  ([N G I L],[k R K S,k R M D,k R F K,k R K G,k R O J,k R Q B,k R L R,k R Q I,k R Q A,k R K E,k K J S,k K L M,k L S F,k O D L,k M I L,k K I B,k L I R,k F Q T,k M K T,k G D J,k D O M]),
  ([P D G I],[k R Q O,k R Q F,k L L F]),
  ([N F K L],[k R Q O,k R K Q,k R Q M,k G E A]),
  ([N Q S T],[k R Q Q,k R Q O,k R K E,k R O F,k O B G]),
  ([N F Q S],[k R Q R,k R Q D,k M J G]),
  ([],[k R Q T,k R Q S,k R O G,k R L A,k E E O])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.node (.leaf rs12) (.leaf rs13))) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))) (.node (.node (.leaf rs17) (.node (.leaf rs18) (.leaf rs19))) (.node (.leaf rs20) (.node (.leaf rs21) (.leaf rs22)))))) (.node (.node (.node (.node (.leaf rs23) (.leaf rs24)) (.node (.leaf rs25) (.node (.leaf rs26) (.leaf rs27)))) (.node (.node (.leaf rs28) (.node (.leaf rs29) (.leaf rs30))) (.node (.leaf rs31) (.node (.leaf rs32) (.leaf rs33))))) (.node (.node (.node (.leaf rs34) (.node (.leaf rs35) (.leaf rs36))) (.node (.leaf rs37) (.node (.leaf rs38) (.leaf rs39)))) (.node (.node (.leaf rs40) (.node (.leaf rs41) (.leaf rs42))) (.node (.leaf rs43) (.node (.leaf rs44) (.leaf rs45))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1
  dsimp only
  intro fn hp h678 h789 hl _ d1 d2 _ d4 d5 _ d7 d8 c0
  by_contra hnc
  have h012 : fn 0 1 2 = true := eq_true_of_ne_false (fun h0 => hl ⟨h0, ⟨eq_false_of_ne_true d4, eq_false_of_ne_true d7⟩⟩)
  have h91011 : fn 9 10 11 = true := eq_true_of_ne_false (fun h9 => d1 ⟨d2, h9⟩)
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, h678⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, h789⟩
  have he2 : EvalCl fn [P A B D] := ⟨P A B D, List.Mem.head _, h012⟩
  have he3 : EvalCl fn [P L M O] := ⟨P L M O, List.Mem.head _, h91011⟩
  have he4 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, d2⟩
  have he5 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, eq_false_of_ne_true d4⟩
  have he6 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, eq_false_of_ne_true d5⟩
  have he7 : EvalCl fn [N D E F] := ⟨N D E F, List.Mem.head _, eq_false_of_ne_true d7⟩
  have he8 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, d8⟩
  have he9 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, c0⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1.main
