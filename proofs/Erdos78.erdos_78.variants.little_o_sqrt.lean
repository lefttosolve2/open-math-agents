import FormalConjectures.ErdosProblems.«78»

open Erdos78 Filter Turing Computability ComplexityTheory StateTransition Finset Asymptotics
open scoped Topology

private inductive Tp | inp | tmp | buf deriving DecidableEq
private instance : Fintype Tp := ⟨{.inp, .tmp, .buf}, fun k => by cases k <;> simp⟩
private inductive Lb | skip | copy | rev | scan deriving DecidableEq
private instance : Fintype Lb := ⟨{.skip, .copy, .rev, .scan}, fun k => by cases k <;> simp⟩
private abbrev Rg (S : Type) := Option Bool × Option Bool × S
private def blk {S : Type} (s : S) : Rg S := (none, none, s)
private def tl (i t b : List Bool) : Tp → List Bool | .inp => i | .tmp => t | .buf => b

@[simp] private lemma gI (i t b : List Bool) : tl i t b .inp = i := rfl
@[simp] private lemma gT (i t b : List Bool) : tl i t b .tmp = t := rfl
@[simp] private lemma gB (i t b : List Bool) : tl i t b .buf = b := rfl
@[simp] private lemma uI (i t b v : List Bool) : Function.update (tl i t b) .inp v = tl v t b := by funext k; cases k <;> rfl
@[simp] private lemma uT (i t b v : List Bool) : Function.update (tl i t b) .tmp v = tl i v b := by funext k; cases k <;> rfl
@[simp] private lemma uB (i t b v : List Bool) : Function.update (tl i t b) .buf v = tl i t v := by funext k; cases k <;> rfl

private abbrev St (S : Type) := TM2.Stmt (fun _ : Tp => Bool) Lb (Rg S)
private def jmp {S : Type} (l : Lb) : St S := .load (fun v => blk v.2.2) (.goto fun _ => l)

private def prog {S : Type} (init : S) (tk : S → Bool → Bool → S) (fin : S → Bool) : Lb → St S
  | .skip => .pop .inp (fun v b => (b, none, v.2.2))
      (.branch (fun v => v.1.getD false) (.pop .inp (fun v _ => v) (jmp .skip)) (jmp .copy))
  | .copy => .pop .inp (fun v b => (b, none, v.2.2))
      (.branch (fun v => v.1.getD false)
        (.pop .inp (fun v b => (b, none, v.2.2)) (.push .tmp (fun v => v.1.getD false) (jmp .copy))) (jmp .rev))
  | .rev => .pop .tmp (fun v b => (b, none, v.2.2))
      (.branch (fun v => v.1.isSome) (.push .buf (fun v => v.1.getD false) (jmp .rev)) (jmp .scan))
  | .scan => .pop .buf (fun v b => (b, none, v.2.2))
      (.pop .inp (fun v b => (v.1, b, v.2.2))
        (.branch (fun v => v.1.isSome || v.2.1.isSome)
          (.load (fun v => blk (tk v.2.2 (v.1.getD false) (v.2.1.getD false))) (.goto fun _ => .scan))
          (.push .inp (fun v => fin v.2.2) (.load (fun _ => blk init) .halt))))

private def mach {S : Type} [Fintype S] (init : S) (tk : S → Bool → Bool → S) (fin : S → Bool) : FinTM2 where
  K := Tp; k₀ := .inp; k₁ := .inp; Γ _ := Bool; Λ := Lb; main := .skip; σ := Rg S; initialState := blk init; m := prog init tk fin

private abbrev Cfg (S : Type) := TM2.Cfg (fun _ : Tp => Bool) Lb (Rg S)
private def mkC {S : Type} (l : Option Lb) (s : S) (i t b : List Bool) : Cfg S := ⟨l, blk s, tl i t b⟩
private def Runs {S : Type} (p : Lb → St S) (a b : Cfg S) (n : ℕ) : Prop :=
  (fun v : Option (Cfg S) => v.bind (TM2.step p))^[n] (some a) = some b

private lemma nxt {S : Type} {p : Lb → St S} {a b c : Cfg S} {n : ℕ}
    (one : TM2.step p a = some b) (h : Runs p b c n) : Runs p a c (n + 1) := by
  unfold Runs at *; rw [Function.iterate_succ_apply]; simpa only [Option.bind_some, one] using h

private lemma chn {S : Type} {p : Lb → St S} {a b c : Cfg S} {n m : ℕ}
    (h : Runs p a b n) (h' : Runs p b c m) : Runs p a c (m + n) := by
  unfold Runs at *; rw [Function.iterate_add_apply, h, h']

private def runB {S : Type} (tk : S → Bool → Bool → S) (s : S) : List Bool → List Bool → S
  | [], [] => s
  | a :: as, [] => runB tk (tk s a false) as []
  | [], b :: bs => runB tk (tk s false b) [] bs
  | a :: as, b :: bs => runB tk (tk s a b) as bs

private lemma skipW {S : Type} (init : S) (tk : S → Bool → Bool → S) (fin : S → Bool) (s : S) (w r : List Bool) :
    Runs (prog init tk fin) (mkC (some .skip) s (BitstringEncoding.delimit w ++ r) [] [])
      (mkC (some .copy) s r [] []) (w.length + 1) := by
  induction w with
  | nil => exact nxt (by simp [mkC, prog, jmp, blk, BitstringEncoding.delimit]) rfl
  | cons b bs ih => exact nxt (by simp [mkC, prog, jmp, blk, BitstringEncoding.delimit]) ih

private lemma copyW {S : Type} (init : S) (tk : S → Bool → Bool → S) (fin : S → Bool) (s : S) (w r buf : List Bool) :
    Runs (prog init tk fin) (mkC (some .copy) s (BitstringEncoding.delimit w ++ r) buf [])
      (mkC (some .rev) s r (w.reverse ++ buf) []) (w.length + 1) := by
  induction w generalizing buf with
  | nil => exact nxt (by simp [mkC, prog, jmp, blk, BitstringEncoding.delimit]) rfl
  | cons b bs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      nxt (a := mkC (some .copy) s (BitstringEncoding.delimit (b :: bs) ++ r) buf [])
        (by simp [mkC, prog, jmp, blk, BitstringEncoding.delimit]) (ih (b :: buf))

private lemma revW {S : Type} (init : S) (tk : S → Bool → Bool → S) (fin : S → Bool) (s : S) (w r buf : List Bool) :
    Runs (prog init tk fin) (mkC (some .rev) s r w buf)
      (mkC (some .scan) s r [] (w.reverse ++ buf)) (w.length + 1) := by
  induction w generalizing buf with
  | nil => exact nxt (by simp [mkC, prog, jmp, blk]) rfl
  | cons b bs ih =>
    simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
      nxt (a := mkC (some .rev) s r (b :: bs) buf) (by simp [mkC, prog, jmp, blk]) (ih (b :: buf))

private lemma scanW {S : Type} (init : S) (tk : S → Bool → Bool → S) (fin : S → Bool) (s : S) (x y : List Bool) :
    Runs (prog init tk fin) (mkC (some .scan) s y [] x)
      (mkC none init [fin (runB tk s x y)] [] []) (max x.length y.length + 1) := by
  match x, y with
  | [], [] => exact nxt (by simp [mkC, prog, blk, runB]) rfl
  | [], b :: bs =>
    simpa [runB] using nxt (a := mkC (some .scan) s (b :: bs) [] []) (by simp [mkC, prog, blk]) (scanW init tk fin (tk s false b) [] bs)
  | a :: as, [] =>
    simpa [runB] using nxt (a := mkC (some .scan) s [] [] (a :: as)) (by simp [mkC, prog, blk]) (scanW init tk fin (tk s a false) as [])
  | a :: as, b :: bs =>
    simpa [runB, Nat.succ_max_succ] using nxt (a := mkC (some .scan) s (b :: bs) [] (a :: as)) (by simp [mkC, prog, blk]) (scanW init tk fin (tk s a b) as bs)

private inductive Ph
  | f | o (a b : Bool) | t (a b c d : Bool) | th (a b c d e f : Bool) | d (ans : Bool)
  deriving DecidableEq

private def phCode : Ph → Fin 5 × (Bool × Bool × Bool × Bool × Bool × Bool)
  | .f => (0, false, false, false, false, false, false)
  | .o a b => (1, a, b, false, false, false, false)
  | .t a b c d => (2, a, b, c, d, false, false)
  | .th a b c d e f => (3, a, b, c, d, e, f)
  | .d a => (4, a, false, false, false, false, false)

private noncomputable instance : Fintype Ph :=
  Fintype.ofInjective phCode (by rintro x y h; cases x <;> cases y <;> simp_all [phCode])

private def bval : List Bool → ℕ | [] => 0 | b :: bs => b.toNat + 2 * bval bs
private def nib (a b c d : Bool) := a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat
private def dig (x y : ℕ) : Bool := decide (((x + 17 - y) % 17) ∈ ([1, 2, 4, 8, 9, 13, 15, 16] : List ℕ))

private def tk : Ph → Bool → Bool → Ph
  | .f, a, b => .o a b
  | .o a b, c, d => .t a b c d
  | .t a b c d, e, f => .th a b c d e f
  | .th a b c d e f, g, h => if nib a c e g = nib b d f h then .f else .d (dig (nib a c e g) (nib b d f h))
  | .d b, _, _ => .d b

private def fin : Ph → Bool
  | .f => false
  | .o a b => dig (nib a false false false) (nib b false false false)
  | .t a b c d => dig (nib a c false false) (nib b d false false)
  | .th a b c d e f => dig (nib a c e false) (nib b d f false)
  | .d b => b

private def hd (l : List Bool) := l.head?.getD false
private def low (l : List Bool) := nib (hd l) (hd l.tail) (hd l.tail.tail) (hd l.tail.tail.tail)
private def rst (l : List Bool) := l.tail.tail.tail.tail

private lemma bval_step (l : List Bool) : bval l = (hd l).toNat + 2 * bval l.tail := by cases l <;> rfl
private lemma low_lt (l : List Bool) : low l < 16 := by
  unfold low nib; cases hd l <;> cases hd l.tail <;> cases hd l.tail.tail <;> cases hd l.tail.tail.tail <;> decide

private lemma zeros (s : Ph) : fin (tk s false false) = fin s := by
  cases s with
  | f => simp [tk, fin, dig]
  | th a b c d e f => change fin (if nib a c e false = nib b d f false then .f else .d _) = _; split <;> simp_all [fin, dig]
  | _ => rfl

private def ev (s : Ph) (x y : List Bool) := fin (runB tk s x y)
private lemma adv (s : Ph) (x y : List Bool) : ev s x y = ev (tk s (hd x) (hd y)) x.tail y.tail := by
  cases x <;> cases y <;> simp [ev, runB, hd, zeros]

private lemma frz (b : Bool) (x y : List Bool) : ev (.d b) x y = b := by
  match x, y with
  | [], [] => simp [ev, runB, fin]
  | [], _ :: ys => rw [adv]; exact frz b [] ys
  | _ :: xs, [] => rw [adv]; exact frz b xs []
  | _ :: xs, _ :: ys => rw [adv]; exact frz b xs ys

private def orc (u v : ℕ) : Bool :=
  if u = v then false else if u % 16 = v % 16 then orc (u / 16) (v / 16) else dig (u % 16) (v % 16)
termination_by u + v
decreasing_by omega

private lemma orc_self (u : ℕ) : orc u u = false := by rw [orc]; simp

private lemma corr (x y : List Bool) : ev .f x y = orc (bval x) (bval y) := by
  by_cases both : x = [] ∧ y = []
  · obtain ⟨rfl, rfl⟩ := both; rw [orc_self]; simp [ev, runB, fin]
  have xx : bval x = low x + 16 * bval (rst x) := by
    dsimp [low, nib, rst]; linarith only [bval_step x, bval_step x.tail, bval_step x.tail.tail, bval_step x.tail.tail.tail]
  have yy : bval y = low y + 16 * bval (rst y) := by
    dsimp [low, nib, rst]; linarith only [bval_step y, bval_step y.tail, bval_step y.tail.tail, bval_step y.tail.tail.tail]
  have bx := low_lt x; have by' := low_lt y
  have h4 : ev .f x y = if low x = low y then ev .f (rst x) (rst y) else dig (low x) (low y) := by
    rw [adv, adv, adv, adv]
    change ev (if low x = low y then .f else .d (dig (low x) (low y))) (rst x) (rst y) = _
    split <;> simp_all [frz]
  rw [h4, orc, show bval x % 16 = low x by omega, show bval y % 16 = low y by omega]
  by_cases same : bval x = bval y
  · rw [if_pos (by omega), if_pos same, corr (rst x) (rst y), show bval (rst x) = bval (rst y) by omega, orc_self]
  · rw [if_neg same]; split
    · rw [corr (rst x) (rst y), show bval x / 16 = bval (rst x) by omega, show bval y / 16 = bval (rst y) by omega]
    · rfl
termination_by x.length + y.length
decreasing_by
  all_goals
    simp only [rst, List.length_tail]
    have : 0 < x.length + y.length := by
      by_contra! e; exact both ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
    omega

private lemma enc_val (n : ℕ) : bval (encodeNat n) = n := by
  have pos (p : PosNum) : bval (encodePosNum p) = (p : ℕ) := by
    induction p with
    | one => rfl
    | bit0 p ih => simp [encodePosNum, bval, ih, PosNum.cast_bit0]; omega
    | bit1 p ih => simp [encodePosNum, bval, ih, PosNum.cast_bit1]; omega
  have num (p : Num) : bval (encodeNum p) = (p : ℕ) := by cases p with | zero => rfl | pos p => exact pos p
  simpa [encodeNat] using num (n : Num)

private lemma orc_poly : IsPolyTime (fun p : List Bool × ℕ × ℕ => orc p.2.1 p.2.2) := by
  let tm := mach Ph.f tk fin
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun ⟨w, a, b⟩ => ?_ }⟩
  let x := encodeNat a; let y := encodeNat b; let u := BitstringEncoding.bitEncode w
  let wd := BitstringEncoding.delimit u ++ (BitstringEncoding.delimit x ++ y)
  let steps := (max x.length y.length + 1) + ((x.length + 1) + ((x.length + 1) + (u.length + 1)))
  refine ⟨⟨steps, ?_⟩, ?_⟩
  · have hres : fin (runB tk Ph.f x y) = orc a b := by simpa [ev, enc_val, x, y] using corr x y
    have hrun : Runs (prog Ph.f tk fin) (mkC (some .skip) Ph.f wd [] []) (mkC none Ph.f [orc a b] [] []) steps := by
      have cp := copyW Ph.f tk fin Ph.f x y []
      have rv := revW Ph.f tk fin Ph.f x.reverse y []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at cp rv
      rw [← hres]; exact chn (chn (chn (skipW Ph.f tk fin Ph.f u (BitstringEncoding.delimit x ++ y)) cp) rv) (scanW Ph.f tk fin Ph.f x y)
    have hin : initList tm (List.map (id : Bool → Bool) wd) = mkC (some .skip) Ph.f wd [] [] :=
      (congrArg (fun l : List Bool => initList tm l) (List.map_id wd)).trans
        (by unfold initList mkC; congr 1; funext k; cases k <;> rfl)
    have hout : haltList tm [orc a b] = mkC none Ph.f [orc a b] [] [] := by
      unfold haltList mkC; congr 1; funext k; cases k <;> rfl
    change (fun o : Option (Cfg Ph) => o.bind (TM2.step (prog Ph.f tk fin)))^[steps]
      (some (initList tm (List.map (id : Bool → Bool) wd))) = some (haltList tm [orc a b])
    rw [hin, hout]; exact hrun
  · change steps ≤ Polynomial.eval wd.length (Polynomial.C 4 * Polynomial.X + Polynomial.C 4)
    simp [steps, wd, BitstringEncoding.length_delimit]; omega

private lemma sym_dig : ∀ a b : Fin 16, dig a b = dig b a := by decide

private def fourOK (a b c d : Fin 16) : Prop :=
  a < b → b < c → c < d →
    ¬(dig a c = dig a b ∧ dig a d = dig a b ∧ dig b c = dig a b ∧ dig b d = dig a b ∧ dig c d = dig a b)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
private lemma four : ∀ a b c d, fourOK a b c d := by intro a; fin_cases a <;> unfold fourOK <;> decide

private lemma dig_bd (s : Finset ℕ) (sm : ∀ x ∈ s, x < 16) (b : Bool)
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → dig u v = b) : s.card ≤ 3 := by
  by_contra! big
  obtain ⟨T, sub, sz⟩ := exists_subset_card_eq (show 4 ≤ s.card by omega)
  let e : Fin 4 ↪o ℕ := T.orderEmbOfFin sz
  have mem (i : Fin 4) : e i ∈ s := sub (T.orderEmbOfFin_mem sz i)
  let p (i : Fin 4) : Fin 16 := ⟨e i, sm _ (mem i)⟩
  have col {i j : Fin 4} (ne : i ≠ j) : dig (p i) (p j) = b := h _ (mem i) _ (mem j) (e.injective.ne ne)
  exact four (p 0) (p 1) (p 2) (p 3) (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))
    ⟨(col (by decide)).trans (col (by decide)).symm, (col (by decide)).trans (col (by decide)).symm,
     (col (by decide)).trans (col (by decide)).symm, (col (by decide)).trans (col (by decide)).symm,
     (col (by decide)).trans (col (by decide)).symm⟩

private lemma orc_sym (u v : ℕ) : orc u v = orc v u := by
  by_cases eq : u = v
  · subst v; rfl
  by_cases rem : u % 16 = v % 16
  · conv_lhs => rw [orc]
    conv_rhs => rw [orc]
    rw [if_neg eq, if_neg (Ne.symm eq), if_pos rem, if_pos rem.symm]; exact orc_sym (u / 16) (v / 16)
  · conv_lhs => rw [orc]
    conv_rhs => rw [orc]
    rw [if_neg eq, if_neg (Ne.symm eq), if_neg rem, if_neg (Ne.symm rem)]
    exact sym_dig ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩
termination_by u + v
decreasing_by omega

private lemma pow_bd (d : ℕ) (s : Finset ℕ) (sm : ∀ x ∈ s, x < 16 ^ d) (b : Bool)
    (mono : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → orc x y = b) : s.card ≤ 3 ^ d := by
  classical
  induction d generalizing s with
  | zero =>
    simpa using card_le_card (show s ⊆ {0} from fun x hx => by have := sm x hx; simp [show x = 0 by simpa using this])
  | succ d ih =>
    let R := s.image (· % 16)
    have hR : R.card ≤ 3 := dig_bd R (fun x hx => by obtain ⟨_, _, rfl⟩ := mem_image.mp hx; omega) b fun i hi j hj ne => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hi; obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
      have xy : x ≠ y := fun h => ne (h ▸ rfl)
      have h := mono x hx y hy xy; rwa [orc, if_neg xy, if_neg ne] at h
    have each (r : ℕ) (_ : r ∈ R) : (s.filter (· % 16 = r)).card ≤ 3 ^ d := by
      let T := s.filter (· % 16 = r); let Q := T.image (· / 16)
      have hc : Q.card = T.card := card_image_of_injOn fun x hx y hy eq => by
        have rx := (mem_filter.mp hx).2; have ry := (mem_filter.mp hy).2
        change x / 16 = y / 16 at eq; change x % 16 = r at rx; change y % 16 = r at ry; omega
      change T.card ≤ _; rw [← hc]
      refine ih Q (fun q hq => ?_) (fun q hq p hp ne => ?_)
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
        have lt := sm x (mem_filter.mp hx).1; rw [pow_succ] at lt
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr lt
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp hq; obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
        have xy : x ≠ y := fun h => ne (h ▸ rfl)
        have rem := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        have h := mono x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 xy
        rwa [orc, if_neg xy, if_pos rem] at h
    calc s.card = ∑ r ∈ R, (s.filter (· % 16 = r)).card :=
          card_eq_sum_card_fiberwise (f := (· % 16)) fun x hx => mem_image_of_mem _ hx
      _ ≤ ∑ _ ∈ R, 3 ^ d := sum_le_sum each
      _ ≤ 3 ^ (d + 1) := by simpa [pow_succ, mul_comm] using Nat.mul_le_mul_right (3 ^ d) hR

theorem OMA.solution : type_of% @Erdos78.erdos_78.variants.little_o_sqrt := by
  let L := Nat.log 16
  let f (n : ℕ) : ℝ := 4 * 3 ^ L n
  refine ⟨f, ?_, fun p => orc p.2.1 p.2.2, orc_poly, ?_⟩
  · have ltop : Tendsto L atTop atTop := tendsto_atTop.2 fun b => by
      filter_upwards [eventually_ge_atTop (16 ^ b)] with n hn; exact Nat.le_log_of_pow_le (by decide) hn
    have lim : Tendsto (fun n => 4 * (3 / 4 : ℝ) ^ L n) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3 / 4 : ℝ)) (by norm_num)).comp ltop).const_mul 4
    refine isLittleO_of_tendsto' (by filter_upwards [eventually_ge_atTop 1] with n hn h; exact False.elim ((Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))).ne' h))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
        (Eventually.of_forall fun n => by change 0 ≤ f n / Real.sqrt n; dsimp [f]; positivity) ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (16 : ℝ) ^ L n ≤ n := by exact_mod_cast Nat.pow_log_le_self 16 (by omega : n ≠ 0)
    have hsq : ((4 : ℝ) ^ L n) ^ 2 ≤ n := by rw [pow_two, ← mul_pow]; norm_num at *; exact hp
    have lb : (4 : ℝ) ^ L n ≤ Real.sqrt n := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ)), Real.sqrt_nonneg (n : ℝ), show 0 ≤ (4 : ℝ) ^ L n by positivity]
    change f n / Real.sqrt n ≤ _
    calc _ ≤ f n / 4 ^ L n := div_le_div_of_nonneg_left (by dsimp [f]; positivity) (by positivity) lb
      _ = _ := by rw [div_pow]; dsimp [f]; ring
  · filter_upwards with n
    let d := L n + 1
    have hnd : n ≤ 16 ^ d := (Nat.lt_pow_succ_log_self (by decide : 1 < 16) n).le
    have hfd : 3 ^ d + 1 ≤ ⌈f n⌉₊ := by
      have : f n = ((4 * 3 ^ L n : ℕ) : ℝ) := by simp [f]
      rw [this, Nat.ceil_natCast, show d = L n + 1 from rfl, pow_succ]
      have : 0 < 3 ^ L n := by positivity
      omega
    let G := explicitGraph (fun p => orc p.2.1 p.2.2) n
    have adj {x y : Fin n} (ne : x ≠ y) : G.Adj x y ↔ orc x.val y.val = true := by
      change (x ≠ y ∧ (orc x.val y.val = true ∨ orc y.val x.val = true)) ↔ _; rw [orc_sym y.val]; simp [ne]
    have finB (s : Finset (Fin n)) (b : Bool) (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → orc x.val y.val = b) : s.card ≤ 3 ^ d := by
      simpa using pow_bd d (s.map Fin.valEmbedding)
        (fun i hi => by obtain ⟨x, _, rfl⟩ := mem_map.mp hi; exact x.isLt.trans_le hnd) b
        (fun i hi j hj ne => by obtain ⟨x, hx, rfl⟩ := mem_map.mp hi; obtain ⟨y, hy, rfl⟩ := mem_map.mp hj; exact h x hx y hy fun e => ne (e ▸ rfl))
    refine ⟨?_, ?_⟩
    · exact (show G.CliqueFree (3 ^ d + 1) from fun s cl => by
        have := finB s true fun x hx y hy ne => (adj ne).mp (cl.isClique hx hy ne); have := cl.card_eq; omega).mono hfd
    · exact (show Gᶜ.CliqueFree (3 ^ d + 1) from fun s cl => by
        have := finB s false fun x hx y hy ne => by
          cases bit : orc x.val y.val with
          | false => rfl
          | true => exact False.elim ((cl.isClique hx hy ne).2 ((adj ne).mpr bit))
        have := cl.card_eq; omega).mono hfd
