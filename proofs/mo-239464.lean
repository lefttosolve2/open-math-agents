import OMAStatements.S_mo_239464
import Mathlib.Computability.Partrec
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic

open Classical
open OMA.S_mo_239464

namespace Mo239464Proof

/-! ### Section 1: Oracle partial recursive functions, Kleene normal form, and Turing jumps -/

private lemma oracleChar_eq (A : Set ℕ) (n : ℕ) :
    oracleChar A n = Part.some (if n ∈ A then 1 else 0) := by
  unfold oracleChar; congr 1

private def decodeOracleCode : ℕ → OracleCode
  | 0 => OracleCode.zero
  | 1 => OracleCode.succ
  | 2 => OracleCode.left
  | 3 => OracleCode.right
  | 4 => OracleCode.oracle
  | n + 5 =>
      let r := n % 4
      let q := n / 4
      have hq : q < n + 5 := by omega
      have h1 : (Nat.unpair q).1 < n + 5 := lt_of_le_of_lt (Nat.unpair_left_le q) hq
      have h2 : (Nat.unpair q).2 < n + 5 := lt_of_le_of_lt (Nat.unpair_right_le q) hq
      if r = 0 then OracleCode.pair (decodeOracleCode (Nat.unpair q).1)
        (decodeOracleCode (Nat.unpair q).2)
      else if r = 1 then OracleCode.comp (decodeOracleCode (Nat.unpair q).1)
        (decodeOracleCode (Nat.unpair q).2)
      else if r = 2 then OracleCode.prec (decodeOracleCode (Nat.unpair q).1)
        (decodeOracleCode (Nat.unpair q).2)
      else OracleCode.rfind (decodeOracleCode q)
termination_by k => k

private lemma decodeOracleCode_step (n : ℕ) :
    decodeOracleCode (n + 5) =
      if n % 4 = 0 then OracleCode.pair (decodeOracleCode (Nat.unpair (n / 4)).1)
        (decodeOracleCode (Nat.unpair (n / 4)).2)
      else if n % 4 = 1 then OracleCode.comp (decodeOracleCode (Nat.unpair (n / 4)).1)
        (decodeOracleCode (Nat.unpair (n / 4)).2)
      else if n % 4 = 2 then OracleCode.prec (decodeOracleCode (Nat.unpair (n / 4)).1)
        (decodeOracleCode (Nat.unpair (n / 4)).2)
      else OracleCode.rfind (decodeOracleCode (n / 4)) := by
  rw [decodeOracleCode]

private lemma decode_encodeOracleCode :
    ∀ c : OracleCode, decodeOracleCode (encodeOracleCode c) = c
  | OracleCode.zero => by rw [encodeOracleCode, decodeOracleCode]
  | OracleCode.succ => by rw [encodeOracleCode, decodeOracleCode]
  | OracleCode.left => by rw [encodeOracleCode, decodeOracleCode]
  | OracleCode.right => by rw [encodeOracleCode, decodeOracleCode]
  | OracleCode.oracle => by rw [encodeOracleCode, decodeOracleCode]
  | OracleCode.pair cf cg => by
      simp only [encodeOracleCode, decodeOracleCode_step]
      set p := Nat.pair (encodeOracleCode cf) (encodeOracleCode cg)
      rw [if_pos (by omega : 4 * p % 4 = 0), show 4 * p / 4 = p by omega, Nat.unpair_pair,
        decode_encodeOracleCode cf, decode_encodeOracleCode cg]
  | OracleCode.comp cf cg => by
      set p := Nat.pair (encodeOracleCode cf) (encodeOracleCode cg)
      change decodeOracleCode ((4 * p + 1) + 5) = OracleCode.comp cf cg
      rw [decodeOracleCode_step, if_neg (by omega), if_pos (by omega),
        show (4 * p + 1) / 4 = p by omega, Nat.unpair_pair,
        decode_encodeOracleCode cf, decode_encodeOracleCode cg]
  | OracleCode.prec cf cg => by
      set p := Nat.pair (encodeOracleCode cf) (encodeOracleCode cg)
      change decodeOracleCode ((4 * p + 2) + 5) = OracleCode.prec cf cg
      rw [decodeOracleCode_step, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show (4 * p + 2) / 4 = p by omega, Nat.unpair_pair,
        decode_encodeOracleCode cf, decode_encodeOracleCode cg]
  | OracleCode.rfind cf => by
      set p := encodeOracleCode cf
      change decodeOracleCode ((4 * p + 3) + 5) = OracleCode.rfind cf
      rw [decodeOracleCode_step, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show (4 * p + 3) / 4 = p by omega, decode_encodeOracleCode cf]

private lemma encode_decodeOracleCode (e : ℕ) :
    encodeOracleCode (decodeOracleCode e) = e := by
  induction e using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 => rw [decodeOracleCode, encodeOracleCode]
    | n + 5 =>
      rw [decodeOracleCode_step]
      set q := n / 4
      have hq : q < n + 5 := by omega
      have h1 : (Nat.unpair q).1 < n + 5 := lt_of_le_of_lt (Nat.unpair_left_le q) hq
      have h2 : (Nat.unpair q).2 < n + 5 := lt_of_le_of_lt (Nat.unpair_right_le q) hq
      rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with
        h | h | h | h
      · rw [if_pos h, encodeOracleCode, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · rw [if_neg (by omega), if_pos h, encodeOracleCode, ih _ h1, ih _ h2, Nat.pair_unpair]
        omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos h, encodeOracleCode, ih _ h1, ih _ h2,
          Nat.pair_unpair]; omega
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), encodeOracleCode, ih _ hq]
        omega

private lemma mem_turingJump_iff (A : Set ℕ) (e : ℕ) :
    e ∈ turingJump A ↔ (evalOracle A (decodeOracleCode e) e).Dom :=
  ⟨fun ⟨c, hc, hd⟩ => by subst hc; rwa [decode_encodeOracleCode],
   fun hd => ⟨decodeOracleCode e, encode_decodeOracleCode e, hd⟩⟩

private lemma encodeOracleCode_mem_jump (A : Set ℕ) (c : OracleCode) :
    encodeOracleCode c ∈ turingJump A ↔ (evalOracle A c (encodeOracleCode c)).Dom := by
  rw [mem_turingJump_iff, decode_encodeOracleCode]

private lemma partRecIn_congr {A : Set ℕ} {f g : ℕ →. ℕ}
    (hf : PartRecIn A f) (h : ∀ n, f n = g n) : PartRecIn A g :=
  (funext h) ▸ hf

private lemma partRecIn_of_natPartrec (A : Set ℕ) {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    PartRecIn A f := by
  induction hf with
  | zero => exact ⟨OracleCode.zero, rfl⟩
  | succ => exact ⟨OracleCode.succ, rfl⟩
  | left => exact ⟨OracleCode.left, rfl⟩
  | right => exact ⟨OracleCode.right, rfl⟩
  | pair _ _ ihf ihg =>
      rcases ihf with ⟨cf, rfl⟩; rcases ihg with ⟨cg, rfl⟩
      exact ⟨OracleCode.pair cf cg, rfl⟩
  | comp _ _ ihf ihg =>
      rcases ihf with ⟨cf, rfl⟩; rcases ihg with ⟨cg, rfl⟩
      exact ⟨OracleCode.comp cf cg, rfl⟩
  | prec _ _ ihf ihg =>
      rcases ihf with ⟨cf, rfl⟩; rcases ihg with ⟨cg, rfl⟩
      exact ⟨OracleCode.prec cf cg, rfl⟩
  | rfind _ ihf =>
      rcases ihf with ⟨cf, rfl⟩
      exact ⟨OracleCode.rfind cf, rfl⟩

private def RecIn (A : Set ℕ) (f : ℕ → ℕ) : Prop :=
  PartRecIn A (fun n => Part.some (f n))

private def RecPredIn (A : Set ℕ) (p : ℕ → Bool) : Prop :=
  RecIn A (fun n => if p n then 1 else 0)

private lemma recIn_congr {A : Set ℕ} {f g : ℕ → ℕ}
    (hf : RecIn A f) (h : ∀ n, f n = g n) : RecIn A g :=
  (funext h) ▸ hf

private lemma recPredIn_congr {A : Set ℕ} {p q : ℕ → Bool}
    (hp : RecPredIn A p) (h : ∀ n, p n = q n) : RecPredIn A q :=
  (funext h) ▸ hp

private lemma recIn_of_computable (A : Set ℕ) {f : ℕ → ℕ} (hf : Computable f) : RecIn A f :=
  partRecIn_of_natPartrec A (Partrec.nat_iff.mp hf)

private lemma recIn_of_primrec (A : Set ℕ) {f : ℕ → ℕ} (hf : Primrec f) : RecIn A f :=
  recIn_of_computable A hf.to_comp

private lemma recIn_id (A : Set ℕ) : RecIn A (fun n => n) :=
  recIn_of_primrec A Primrec.id

private lemma recIn_const (A : Set ℕ) (k : ℕ) : RecIn A (fun _ => k) :=
  recIn_of_primrec A (Primrec.const k)

private lemma recIn_fst (A : Set ℕ) : RecIn A (fun n => (Nat.unpair n).1) :=
  ⟨OracleCode.left, rfl⟩

private lemma recIn_snd (A : Set ℕ) : RecIn A (fun n => (Nat.unpair n).2) :=
  ⟨OracleCode.right, rfl⟩

private lemma partRecIn_pair {A : Set ℕ} {f g : ℕ →. ℕ}
    (hf : PartRecIn A f) (hg : PartRecIn A g) :
    PartRecIn A (fun n => Nat.pair <$> f n <*> g n) := by
  rcases hf with ⟨cf, rfl⟩; rcases hg with ⟨cg, rfl⟩
  exact ⟨OracleCode.pair cf cg, rfl⟩

private lemma partRecIn_comp {A : Set ℕ} {f g : ℕ →. ℕ}
    (hf : PartRecIn A f) (hg : PartRecIn A g) :
    PartRecIn A (fun n => g n >>= f) := by
  rcases hf with ⟨cf, rfl⟩; rcases hg with ⟨cg, rfl⟩
  exact ⟨OracleCode.comp cf cg, rfl⟩

private lemma partRecIn_prec {A : Set ℕ} {f g : ℕ →. ℕ}
    (hf : PartRecIn A f) (hg : PartRecIn A g) :
    PartRecIn A (Nat.unpaired fun a n =>
      n.rec (f a) fun y IH => do let i ← IH; g (Nat.pair a (Nat.pair y i))) := by
  rcases hf with ⟨cf, rfl⟩; rcases hg with ⟨cg, rfl⟩
  exact ⟨OracleCode.prec cf cg, rfl⟩

private lemma partRecIn_rfind {A : Set ℕ} {f : ℕ →. ℕ} (hf : PartRecIn A f) :
    PartRecIn A (fun a => Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)) := by
  rcases hf with ⟨cf, rfl⟩
  exact ⟨OracleCode.rfind cf, rfl⟩

private lemma recIn_pair {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun n => Nat.pair (f n) (g n)) :=
  partRecIn_congr (partRecIn_pair hf hg) fun _ => by simp [Seq.seq]

private lemma recIn_comp {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun n => f (g n)) :=
  partRecIn_congr (partRecIn_comp hf hg) fun _ => Part.bind_some_eq_map _ _

private lemma recIn_prim₂ {A : Set ℕ} {h : ℕ → ℕ → ℕ} {f g : ℕ → ℕ}
    (hh : Primrec₂ h) (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun n => h (f n) (g n)) := by
  have hp : Primrec fun p : ℕ => h (Nat.unpair p).1 (Nat.unpair p).2 :=
    hh.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  exact recIn_congr (recIn_comp (recIn_of_primrec A hp) (recIn_pair hf hg))
    fun _ => by simp [Nat.unpair_pair]

private lemma recIn_prec {A : Set ℕ} {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ}
    (hf : RecIn A f)
    (hg : RecIn A (fun p =>
      g (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1 (Nat.unpair (Nat.unpair p).2).2)) :
    RecIn A (fun p =>
      Nat.rec (f (Nat.unpair p).1) (fun y ih => g (Nat.unpair p).1 y ih) (Nat.unpair p).2) := by
  refine partRecIn_congr (partRecIn_prec hf hg) fun p => ?_
  simp only [Nat.unpaired]
  induction (Nat.unpair p).2 with
  | zero => rfl
  | succ y ih =>
      change (do let i ← _; Part.some _) = Part.some (g (Nat.unpair p).1 y _)
      rw [ih]; simp [Part.bind_some_eq_map, Nat.unpair_pair]

private lemma recIn_oracle (A : Set ℕ) : RecIn A (fun n => if n ∈ A then 1 else 0) :=
  partRecIn_congr ⟨OracleCode.oracle, rfl⟩ fun n => oracleChar_eq A n

private lemma recIn_ite {A : Set ℕ} {p : ℕ → Bool} {f g : ℕ → ℕ}
    (hp : RecPredIn A p) (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun n => if p n then f n else g n) := by
  have hsel : Primrec fun q : ℕ =>
      if (Nat.unpair q).1 = 0 then (Nat.unpair (Nat.unpair q).2).2
      else (Nat.unpair (Nat.unpair q).2).1 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  refine recIn_congr
    (recIn_comp (recIn_of_primrec A hsel) (recIn_pair hp (recIn_pair hf hg))) fun n => ?_
  cases p n <;> simp

private lemma recPredIn_of_primrec (A : Set ℕ) {p : ℕ → Bool} (hp : Primrec p) :
    RecPredIn A p :=
  recIn_congr (recIn_of_primrec A (Primrec.cond hp (Primrec.const 1) (Primrec.const 0)))
    fun n => by cases p n <;> rfl

private lemma recPredIn_not {A : Set ℕ} {p : ℕ → Bool} (hp : RecPredIn A p) :
    RecPredIn A (fun n => !(p n)) :=
  recIn_congr (recIn_ite hp (recIn_const A 0) (recIn_const A 1)) fun n => by
    by_cases h : p n = true <;> simp [h]

private lemma recPredIn_and {A : Set ℕ} {p q : ℕ → Bool}
    (hp : RecPredIn A p) (hq : RecPredIn A q) :
    RecPredIn A (fun n => p n && q n) :=
  recIn_congr (recIn_ite hp hq (recIn_const A 0)) fun n => by
    by_cases h1 : p n = true <;> by_cases h2 : q n = true <;> simp [h1, h2]

private lemma recPredIn_or {A : Set ℕ} {p q : ℕ → Bool}
    (hp : RecPredIn A p) (hq : RecPredIn A q) :
    RecPredIn A (fun n => p n || q n) :=
  recIn_congr (recIn_ite hp (recIn_const A 1) hq) fun n => by
    by_cases h1 : p n = true <;> by_cases h2 : q n = true <;> simp [h1, h2]

private lemma recPredIn_comp {A : Set ℕ} {p : ℕ → Bool} {f : ℕ → ℕ}
    (hp : RecPredIn A p) (hf : RecIn A f) :
    RecPredIn A (fun n => p (f n)) :=
  recIn_comp hp hf

private lemma recPredIn_eq {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecPredIn A (fun n => f n == g n) := by
  have heq : Primrec₂ fun a b : ℕ => if a = b then 1 else 0 :=
    Primrec.ite Primrec.eq (Primrec.const 1) (Primrec.const 0)
  refine recIn_congr (recIn_prim₂ heq hf hg) fun n => ?_
  by_cases h : f n = g n <;> simp [h]

private lemma recPredIn_lt {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecPredIn A (fun n => Nat.ble (f n + 1) (g n)) := by
  have hlt : Primrec₂ fun a b : ℕ => if a < b then 1 else 0 :=
    Primrec.ite Primrec.nat_lt (Primrec.const 1) (Primrec.const 0)
  refine recIn_congr (recIn_prim₂ hlt hf hg) fun n => ?_
  by_cases h : f n < g n
  · have hb : Nat.ble (f n + 1) (g n) = true := Nat.ble_eq.mpr h
    simp [h, hb]
  · have hb : Nat.ble (f n + 1) (g n) = false :=
      Bool.eq_false_iff.mpr fun h1 => h (Nat.ble_eq.mp h1)
    simp [h, hb]

private def bddAllNat (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => bddAllNat p k && p k

private def bddExNat (p : ℕ → Bool) (m : ℕ) : Bool :=
  !(bddAllNat (fun k => !(p k)) m)

private lemma bddAllNat_iff (p : ℕ → Bool) (m : ℕ) :
    bddAllNat p m = true ↔ ∀ k < m, p k = true := by
  induction m with
  | zero => simp [bddAllNat]
  | succ m ih =>
      simp only [bddAllNat, Bool.and_eq_true, ih]
      exact ⟨fun ⟨h1, h2⟩ k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact h1 k h
        · exact h2,
        fun h => ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h m (Nat.lt_succ_self m)⟩⟩

private lemma bddAllNat_congr {p q : ℕ → Bool} {m : ℕ} (h : ∀ k < m, p k = q k) :
    bddAllNat p m = bddAllNat q m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [bddAllNat, ih fun k hk => h k (Nat.lt_succ_of_lt hk),
        h m (Nat.lt_succ_self m)]

private lemma bddExNat_iff (p : ℕ → Bool) (m : ℕ) :
    bddExNat p m = true ↔ ∃ k < m, p k = true := by
  unfold bddExNat
  cases h : bddAllNat (fun k => !(p k)) m
  · simp only [Bool.not_false, true_iff]
    by_contra hne
    have ht : bddAllNat (fun k => !(p k)) m = true :=
      (bddAllNat_iff _ m).mpr fun k hk => by
        cases hpk : p k
        · rfl
        · exact False.elim (hne ⟨k, hk, hpk⟩)
    rw [h] at ht; cases ht
  · simp only [Bool.not_true, Bool.false_eq_true, false_iff]
    rintro ⟨k, hk, hpk⟩
    have := (bddAllNat_iff _ m).mp h k hk
    rw [hpk] at this; cases this

private lemma bddExNat_congr {p q : ℕ → Bool} {m : ℕ} (h : ∀ k < m, p k = q k) :
    bddExNat p m = bddExNat q m := by
  unfold bddExNat
  exact congr_arg Bool.not (bddAllNat_congr fun k hk => congr_arg Bool.not (h k hk))

private lemma recPredIn_bddAll {A : Set ℕ} {p : ℕ → ℕ → Bool} {b : ℕ → ℕ}
    (hp : RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2))
    (hb : RecIn A b) :
    RecPredIn A (fun x => bddAllNat (p x) (b x)) := by
  let step : ℕ → ℕ → ℕ → ℕ := fun a y ih =>
    if ih = 1 then (if p a y then 1 else 0) else 0
  have hstep : RecIn A (fun q =>
      step (Nat.unpair q).1 (Nat.unpair (Nat.unpair q).2).1
        (Nat.unpair (Nat.unpair q).2).2) :=
    recIn_congr (recIn_ite
      (recPredIn_eq (recIn_comp (recIn_snd A) (recIn_snd A)) (recIn_const A 1))
      (recIn_comp hp (recIn_pair (recIn_fst A) (recIn_comp (recIn_fst A) (recIn_snd A))))
      (recIn_const A 0)) fun q => by
        dsimp only [step]; simp only [beq_iff_eq, Nat.unpair_pair]
  have hprec := recIn_prec (f := fun _ : ℕ => 1) (g := step) (recIn_const A 1) hstep
  refine recIn_congr (recIn_comp hprec (recIn_pair (recIn_id A) hb)) fun x => ?_
  suffices ∀ m, Nat.rec (motive := fun _ => ℕ) 1 (fun y ih => step x y ih) m =
      if bddAllNat (p x) m = true then 1 else 0 by
    simpa only [Nat.unpair_pair] using this (b x)
  intro m; induction m with
  | zero => rfl
  | succ k ih =>
      change step x k _ = _
      rw [ih]; dsimp only [step, bddAllNat]
      by_cases h1 : bddAllNat (p x) k = true <;> by_cases h2 : p x k = true <;> simp [h1, h2]

private lemma recPredIn_bddEx {A : Set ℕ} {p : ℕ → ℕ → Bool} {b : ℕ → ℕ}
    (hp : RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2))
    (hb : RecIn A b) :
    RecPredIn A (fun x => bddExNat (p x) (b x)) :=
  recPredIn_not (recPredIn_bddAll (recPredIn_not hp) hb)

private lemma partRecIn_rfindPred {A : Set ℕ} {p : ℕ → ℕ → Bool}
    (hp : RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2)) :
    PartRecIn A (fun a => Nat.rfind fun n => Part.some (p a n)) := by
  have hflip : RecIn A (fun q => if p (Nat.unpair q).1 (Nat.unpair q).2 then 0 else 1) :=
    recIn_ite hp (recIn_const A 0) (recIn_const A 1)
  refine partRecIn_congr (partRecIn_rfind hflip) fun a => ?_
  dsimp only; congr 1; ext n b
  simp only [Part.map_eq_map, Nat.unpair_pair, Part.map_some, Part.mem_some_iff]
  by_cases h : p a n = true <;> simp [h]

/-! Sequence access `seqGet` and strong recursion `recIn_strongRec`. -/

private def seqGet : ℕ → ℕ → ℕ
  | s, 0 => (Nat.unpair s).1
  | s, k + 1 => seqGet (Nat.unpair s).2 k

private def seqAppend : ℕ → ℕ → ℕ → ℕ
  | _, 0, v => Nat.pair v 0
  | s, k + 1, v => Nat.pair (Nat.unpair s).1 (seqAppend (Nat.unpair s).2 k v)

private lemma primrec_seqGet : Primrec₂ seqGet := by
  have hst : Primrec fun q : ℕ × ℕ × ℕ => (Nat.unpair q.2.2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have htail : Primrec fun p : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (Nat.unpair p).1
        (fun _ ih => (Nat.unpair ih).2) (Nat.unpair p).2 :=
    Primrec.nat_rec' (Primrec.snd.comp Primrec.unpair)
      (Primrec.fst.comp Primrec.unpair) hst.to₂
  have heq : ∀ k s, seqGet s k =
      (Nat.unpair (Nat.rec (motive := fun _ => ℕ) s (fun _ ih => (Nat.unpair ih).2) k)).1 := by
    intro k
    have hshift : ∀ m s,
        Nat.rec (motive := fun _ => ℕ) (Nat.unpair s).2 (fun _ ih => (Nat.unpair ih).2) m =
        (Nat.unpair (Nat.rec (motive := fun _ => ℕ) s
          (fun _ ih => (Nat.unpair ih).2) m)).2 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm => intro s; exact congr_arg (fun z => (Nat.unpair z).2) (ihm s)
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro s; rw [seqGet, ih, hshift]
  have h1 : Primrec fun p : ℕ => seqGet (Nat.unpair p).1 (Nat.unpair p).2 :=
    ((Primrec.fst.comp Primrec.unpair).comp htail).of_eq fun p => (heq _ _).symm
  have h2 : Primrec fun p : ℕ × ℕ => seqGet p.1 p.2 :=
    (h1.comp Primrec₂.natPair).of_eq fun p => by
      rw [Nat.unpair_pair]
  exact h2

private lemma primrec_seqAppend :
    Primrec fun p : ℕ =>
      seqAppend (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
        (Nat.unpair (Nat.unpair p).2).2 := by
  let build : ℕ → ℕ → ℕ → ℕ := fun s v m =>
    Nat.rec (Nat.pair v 0) (fun j acc => Nat.pair (seqGet s (m - 1 - j)) acc) m
  have hs : Primrec fun p : ℕ => (Nat.unpair p).1 := Primrec.fst.comp Primrec.unpair
  have hk : Primrec fun p : ℕ => (Nat.unpair (Nat.unpair p).2).1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hv : Primrec fun p : ℕ => (Nat.unpair (Nat.unpair p).2).2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hidx : Primrec fun q : ℕ × ℕ × ℕ =>
      (Nat.unpair (Nat.unpair q.1).2).1 - 1 - q.2.1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_sub.comp (hk.comp Primrec.fst) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)
  have hstepB : Primrec fun q : ℕ × ℕ × ℕ =>
      Nat.pair (seqGet (Nat.unpair q.1).1 ((Nat.unpair (Nat.unpair q.1).2).1 - 1 - q.2.1))
        q.2.2 :=
    Primrec₂.natPair.comp
      (primrec_seqGet.comp (hs.comp Primrec.fst) hidx) (Primrec.snd.comp Primrec.snd)
  have hbuild : Primrec fun p : ℕ => build (Nat.unpair p).1
      (Nat.unpair (Nat.unpair p).2).2 (Nat.unpair (Nat.unpair p).2).1 :=
    Primrec.nat_rec' hk (Primrec₂.natPair.comp hv (Primrec.const 0)) hstepB.to₂
  refine hbuild.of_eq fun p => ?_
  suffices ∀ k s v, build s v k = seqAppend s k v from this _ _ _
  intro k; induction k with
  | zero => intros; rfl
  | succ k ih =>
      intro s v
      rw [seqAppend, ← ih]
      suffices ∀ r ≤ k,
          Nat.rec (motive := fun _ => ℕ) (Nat.pair v 0)
            (fun j acc => Nat.pair (seqGet s (k - j)) acc) (r + 1) =
          Nat.pair (seqGet s (k - r))
            (Nat.rec (motive := fun _ => ℕ) (Nat.pair v 0)
              (fun j acc => Nat.pair (seqGet (Nat.unpair s).2 (k - 1 - j)) acc) r) by
        have hk0 := this k le_rfl
        rw [Nat.sub_self] at hk0
        exact hk0
      intro r hr; induction r with
      | zero => rfl
      | succ r ihr =>
          change Nat.pair (seqGet s (k - (r + 1))) _ = _
          rw [ihr (by omega), show k - r = (k - 1 - r) + 1 by omega, seqGet]

private lemma seqGet_seqAppend (s k v i : ℕ) (h : i ≤ k) :
    seqGet (seqAppend s k v) i = if i = k then v else seqGet s i := by
  induction k generalizing s i with
  | zero => rw [Nat.eq_zero_of_le_zero h]; simp [seqAppend, seqGet]
  | succ k ih =>
      cases i with
      | zero => simp [seqAppend, seqGet]
      | succ i =>
          simp only [seqAppend, seqGet, Nat.unpair_pair, ih _ i (by omega), Nat.succ.injEq]

private lemma seqGet_from_list :
    ∀ (xs : List ℕ) (i : ℕ) (hi : i < xs.length),
      seqGet (xs.foldr Nat.pair 0) i = xs[i]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [seqGet]
  | _ :: xs, i + 1, hi => by
      simp only [List.foldr_cons, seqGet, Nat.unpair_pair, List.getElem_cons_succ]
      exact seqGet_from_list xs i (Nat.lt_of_succ_lt_succ hi)

private lemma recIn_strongRec {A : Set ℕ} {step : ℕ → ℕ → ℕ → ℕ}
    (hstep : RecIn A (fun q =>
      step (Nat.unpair q).1 (Nat.unpair (Nat.unpair q).2).1
        (Nat.unpair (Nat.unpair q).2).2))
    (f : ℕ → ℕ → ℕ)
    (hf : ∀ a k hist, (∀ i < k, seqGet hist i = f a i) → step a k hist = f a k) :
    RecIn A (fun p => f (Nat.unpair p).1 (Nat.unpair p).2) := by
  let g : ℕ → ℕ → ℕ → ℕ := fun a k hist => seqAppend hist k (step a k hist)
  have hg : RecIn A (fun q =>
      g (Nat.unpair q).1 (Nat.unpair (Nat.unpair q).2).1
        (Nat.unpair (Nat.unpair q).2).2) :=
    recIn_congr (recIn_comp (recIn_of_primrec A primrec_seqAppend)
      (recIn_pair (recIn_comp (recIn_snd A) (recIn_snd A))
        (recIn_pair (recIn_comp (recIn_fst A) (recIn_snd A)) hstep)))
      fun q => by dsimp only [g]; simp only [Nat.unpair_pair]
  have hhist : RecIn A (fun p =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun k hist => g (Nat.unpair p).1 k hist)
        (Nat.unpair p).2) :=
    recIn_prec (f := fun _ : ℕ => 0) (g := g) (recIn_const A 0) hg
  have hinv : ∀ a m i, i < m →
      seqGet (Nat.rec 0 (fun k hist => g a k hist) m) i = f a i := by
    intro a m; induction m with
    | zero => intro i hi; omega
    | succ m ih =>
        intro i hi
        change seqGet (seqAppend _ m (step a m _)) i = f a i
        rw [seqGet_seqAppend _ m _ i (by omega)]
        by_cases him : i = m
        · subst him; rw [if_pos rfl]; exact hf a i _ ih
        · rw [if_neg him]; exact ih i (by omega)
  refine recIn_congr
    (recIn_comp hstep (recIn_pair (recIn_fst A) (recIn_pair (recIn_snd A) hhist))) fun p => ?_
  simpa only [Nat.unpair_pair] using hf (Nat.unpair p).1 (Nat.unpair p).2 _ (hinv _ _)

/-! Finite derivation traces for `evalOracle A`. -/

private def mkEnt (e x y : ℕ) : ℕ := Nat.pair e (Nat.pair x y)
private def entE (t : ℕ) : ℕ := (Nat.unpair t).1
private def entX (t : ℕ) : ℕ := (Nat.unpair (Nat.unpair t).2).1
private def entY (t : ℕ) : ℕ := (Nat.unpair (Nat.unpair t).2).2

private lemma ent_mk (e x y : ℕ) :
    entE (mkEnt e x y) = e ∧ entX (mkEnt e x y) = x ∧ entY (mkEnt e x y) = y := by
  simp [mkEnt, entE, entX, entY]

private lemma mkEnt_ent (t : ℕ) : mkEnt (entE t) (entX t) (entY t) = t := by
  simp [mkEnt, entE, entX, entY]

private lemma primrec_entE : Primrec entE := Primrec.fst.comp Primrec.unpair
private lemma primrec_entX : Primrec entX :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
private lemma primrec_entY : Primrec entY :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

private def stepPair (get : ℕ → ℕ) (k c1 c2 x y : ℕ) : Bool :=
  bddExNat (fun i => get i == mkEnt c1 x (Nat.unpair y).1) k &&
  bddExNat (fun j => get j == mkEnt c2 x (Nat.unpair y).2) k

private def stepComp (get : ℕ → ℕ) (k c1 c2 x y : ℕ) : Bool :=
  bddExNat (fun i =>
    (entE (get i) == c2) && (entX (get i) == x) &&
    bddExNat (fun j => get j == mkEnt c1 (entY (get i)) y) k) k

private def stepPrec (get : ℕ → ℕ) (k e c1 c2 x y : ℕ) : Bool :=
  let a := (Nat.unpair x).1
  let n := (Nat.unpair x).2
  if n = 0 then bddExNat (fun i => get i == mkEnt c1 a y) k
  else bddExNat (fun i =>
    (entE (get i) == e) && (entX (get i) == Nat.pair a (n - 1)) &&
    bddExNat (fun j =>
      get j == mkEnt c2 (Nat.pair a (Nat.pair (n - 1) (entY (get i)))) y) k) k

private def stepRfind (get : ℕ → ℕ) (k q x y : ℕ) : Bool :=
  bddExNat (fun i => get i == mkEnt q (Nat.pair x y) 0) k &&
  bddAllNat (fun u =>
    bddExNat (fun i =>
      (entE (get i) == q) && (entX (get i) == Nat.pair x u) &&
      Nat.ble 1 (entY (get i))) k) y

private noncomputable def validStep (A : Set ℕ) (get : ℕ → ℕ) (k : ℕ) : Bool :=
  let t := get k
  let e := entE t
  let x := entX t
  let y := entY t
  if e = 0 then y == 0
  else if e = 1 then y == x + 1
  else if e = 2 then y == (Nat.unpair x).1
  else if e = 3 then y == (Nat.unpair x).2
  else if e = 4 then (if x ∈ A then y == 1 else y == 0)
  else
    let r := (e - 5) % 4
    let q := (e - 5) / 4
    let c1 := (Nat.unpair q).1
    let c2 := (Nat.unpair q).2
    if r = 0 then stepPair get k c1 c2 x y
    else if r = 1 then stepComp get k c1 c2 x y
    else if r = 2 then stepPrec get k e c1 c2 x y
    else stepRfind get k q x y

private lemma stepPrec_shift (g1 g2 : ℕ → ℕ) (d k e c1 c2 x y : ℕ)
    (h : ∀ i ≤ k, g2 (d + i) = g1 i) (hv : stepPrec g1 k e c1 c2 x y = true) :
    stepPrec g2 (d + k) e c1 c2 x y = true := by
  unfold stepPrec at hv ⊢; dsimp only at hv ⊢
  by_cases hn : (Nat.unpair x).2 = 0
  · rw [if_pos hn] at hv ⊢
    rw [bddExNat_iff] at hv ⊢
    rcases hv with ⟨i, hi, hp⟩
    exact ⟨d + i, by omega, by rwa [h i (le_of_lt hi)]⟩
  · rw [if_neg hn] at hv ⊢
    rw [bddExNat_iff] at hv ⊢
    rcases hv with ⟨i, hi, hp⟩
    rw [Bool.and_eq_true, bddExNat_iff] at hp
    rcases hp with ⟨ha, j, hj, hb⟩
    refine ⟨d + i, by omega, Bool.and_eq_true_iff.mpr ⟨by rwa [h i (le_of_lt hi)], ?_⟩⟩
    exact (bddExNat_iff _ _).mpr ⟨d + j, by omega, by rwa [h j (le_of_lt hj), h i (le_of_lt hi)]⟩

private lemma validStep_shift (A : Set ℕ) (g1 g2 : ℕ → ℕ) (d k : ℕ)
    (h : ∀ i ≤ k, g2 (d + i) = g1 i) (hv : validStep A g1 k = true) :
    validStep A g2 (d + k) = true := by
  have hex : ∀ p : ℕ → Bool,
      bddExNat (fun i => p (g1 i)) k = true → bddExNat (fun i => p (g2 i)) (d + k) = true := by
    intro p hp; rw [bddExNat_iff] at hp ⊢
    rcases hp with ⟨i, hi, hpi⟩
    exact ⟨d + i, by omega, by rwa [h i (le_of_lt hi)]⟩
  unfold validStep at hv ⊢
  rw [h k le_rfl]
  set e := entE (g1 k); set x := entX (g1 k); set y := entY (g1 k)
  dsimp only at hv ⊢
  by_cases h0 : e = 0; · rwa [if_pos h0] at hv ⊢
  rw [if_neg h0] at hv ⊢
  by_cases h1 : e = 1; · rwa [if_pos h1] at hv ⊢
  rw [if_neg h1] at hv ⊢
  by_cases h2 : e = 2; · rwa [if_pos h2] at hv ⊢
  rw [if_neg h2] at hv ⊢
  by_cases h3 : e = 3; · rwa [if_pos h3] at hv ⊢
  rw [if_neg h3] at hv ⊢
  by_cases h4 : e = 4; · rwa [if_pos h4] at hv ⊢
  obtain ⟨m, hm⟩ : ∃ m, e = m + 5 := ⟨e - 5, by omega⟩
  rw [if_neg h4] at hv ⊢
  have hm' : entE (g1 k) = m + 5 := hm
  rw [hm', Nat.add_sub_cancel] at hv ⊢
  by_cases hr0 : m % 4 = 0
  · rw [if_pos hr0] at hv ⊢
    rcases Bool.and_eq_true_iff.mp hv with ⟨hv1, hv2⟩
    exact Bool.and_eq_true_iff.mpr
      ⟨hex (fun t => t == mkEnt (Nat.unpair (m / 4)).1 x (Nat.unpair y).1) hv1,
       hex (fun t => t == mkEnt (Nat.unpair (m / 4)).2 x (Nat.unpair y).2) hv2⟩
  rw [if_neg hr0] at hv ⊢
  by_cases hr1 : m % 4 = 1
  · rw [if_pos hr1] at hv ⊢
    simp only [stepComp, bddExNat_iff, Bool.and_eq_true] at hv ⊢
    rcases hv with ⟨i, hi, ha, j, hj, hb⟩
    exact ⟨d + i, by omega, by rwa [h i (le_of_lt hi)],
      d + j, by omega, by rwa [h j (le_of_lt hj), h i (le_of_lt hi)]⟩
  rw [if_neg hr1] at hv ⊢
  by_cases hr2 : m % 4 = 2
  · rw [if_pos hr2] at hv ⊢
    exact stepPrec_shift g1 g2 d k (m + 5) _ _ x y h hv
  · rw [if_neg hr2] at hv ⊢
    rcases Bool.and_eq_true_iff.mp hv with ⟨hv1, hv2⟩
    refine Bool.and_eq_true_iff.mpr
      ⟨hex (fun t => t == mkEnt (m / 4) (Nat.pair x y) 0) hv1,
       (bddAllNat_iff _ _).mpr fun u hu => ?_⟩
    exact hex (fun t => (entE t == m / 4) && (entX t == Nat.pair x u) &&
      Nat.ble 1 (entY t)) ((bddAllNat_iff _ _).mp hv2 u hu)

private lemma mem_eval_pair (A : Set ℕ) (cf cg : OracleCode) (x y : ℕ) :
    y ∈ evalOracle A (OracleCode.pair cf cg) x ↔
      ∃ y1 ∈ evalOracle A cf x, ∃ y2 ∈ evalOracle A cg x, Nat.pair y1 y2 = y := by
  change y ∈ Part.bind (Part.map Nat.pair (evalOracle A cf x))
    (fun f => Part.map f (evalOracle A cg x)) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  exact ⟨fun ⟨_, ⟨y1, h1, rfl⟩, y2, h2, he⟩ => ⟨y1, h1, y2, h2, he⟩,
    fun ⟨y1, h1, y2, h2, he⟩ => ⟨Nat.pair y1, ⟨y1, h1, rfl⟩, y2, h2, he⟩⟩

private lemma mem_eval_comp (A : Set ℕ) (cf cg : OracleCode) (x y : ℕ) :
    y ∈ evalOracle A (OracleCode.comp cf cg) x ↔
      ∃ z ∈ evalOracle A cg x, y ∈ evalOracle A cf z :=
  Part.mem_bind_iff

private lemma mem_eval_prec_zero (A : Set ℕ) (cf cg : OracleCode) (a y : ℕ) :
    y ∈ evalOracle A (OracleCode.prec cf cg) (Nat.pair a 0) ↔ y ∈ evalOracle A cf a := by
  simp [evalOracle, Nat.unpaired]

private lemma mem_eval_prec_succ (A : Set ℕ) (cf cg : OracleCode) (a n y : ℕ) :
    y ∈ evalOracle A (OracleCode.prec cf cg) (Nat.pair a (n + 1)) ↔
      ∃ pv ∈ evalOracle A (OracleCode.prec cf cg) (Nat.pair a n),
        y ∈ evalOracle A cg (Nat.pair a (Nat.pair n pv)) := by
  simp only [evalOracle, Nat.unpaired, Nat.unpair_pair]
  exact Part.mem_bind_iff

private lemma mem_eval_rfind (A : Set ℕ) (cf : OracleCode) (x y : ℕ) :
    y ∈ evalOracle A (OracleCode.rfind cf) x ↔
      0 ∈ evalOracle A cf (Nat.pair x y) ∧
      ∀ u < y, ∃ v > 0, v ∈ evalOracle A cf (Nat.pair x u) := by
  have hrf : ∀ (p : ℕ →. Bool) (z : ℕ),
      z ∈ Nat.rfind p ↔ true ∈ p z ∧ ∀ u < z, false ∈ p u := fun _ _ => Nat.mem_rfind
  refine (hrf _ y).trans
    ⟨fun ⟨ht, hf⟩ => ⟨?_, fun u hu => ?_⟩, fun ⟨h0, hp⟩ => ⟨?_, fun u hu => ?_⟩⟩
  · rcases Part.mem_map_iff _ |>.mp ht with ⟨m, hm, h0⟩
    have hm0 : m = 0 := by simpa using h0
    rwa [← hm0]
  · rcases Part.mem_map_iff _ |>.mp (hf u hu) with ⟨v, hv, hne⟩
    refine ⟨v, ?_, hv⟩
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · simp at hne
    · exact hpos
  · exact (Part.mem_map_iff _).mpr ⟨0, h0, by simp⟩
  · obtain ⟨v, hpos, hv⟩ := hp u hu
    exact (Part.mem_map_iff _).mpr ⟨v, hv, by simp [Nat.ne_of_gt hpos]⟩

private lemma validStep_ge5 (A : Set ℕ) (get : ℕ → ℕ) (k m x y : ℕ)
    (hk : get k = mkEnt (m + 5) x y) :
    validStep A get k =
      let q := m / 4
      let c1 := (Nat.unpair q).1
      let c2 := (Nat.unpair q).2
      if m % 4 = 0 then stepPair get k c1 c2 x y
      else if m % 4 = 1 then stepComp get k c1 c2 x y
      else if m % 4 = 2 then stepPrec get k (m + 5) c1 c2 x y
      else stepRfind get k q x y := by
  unfold validStep
  simp only [hk, (ent_mk (m + 5) x y).1, (ent_mk (m + 5) x y).2.1, (ent_mk (m + 5) x y).2.2]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), Nat.add_sub_cancel]

private lemma validStep_sound (A : Set ℕ) (get : ℕ → ℕ) (len : ℕ)
    (hall : ∀ k < len, validStep A get k = true) :
    ∀ k < len, entY (get k) ∈ evalOracle A (decodeOracleCode (entE (get k))) (entX (get k)) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hvk := hall k hk
    have ihE : ∀ i < k, ∀ e x y, get i = mkEnt e x y →
        y ∈ evalOracle A (decodeOracleCode e) x := fun i hik e x y hgi => by
      have hi := ih i hik (lt_trans hik hk)
      rw [hgi, (ent_mk e x y).1, (ent_mk e x y).2.1, (ent_mk e x y).2.2] at hi
      exact hi
    set e := entE (get k)
    set x := entX (get k)
    set y := entY (get k)
    have hgk : get k = mkEnt e x y := (mkEnt_ent (get k)).symm
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ 5 ≤ e by omega) with
      he | he | he | he | he | he5
    · have hy : y = 0 := by
        unfold validStep at hvk; simpa [show entE (get k) = 0 from he] using hvk
      rw [he, hy, decodeOracleCode, evalOracle]; exact Part.mem_some 0
    · have hy : y = x + 1 := by
        unfold validStep at hvk; simpa [show entE (get k) = 1 from he] using hvk
      rw [he, hy, decodeOracleCode, evalOracle]; exact Part.mem_some _
    · have hy : y = (Nat.unpair x).1 := by
        unfold validStep at hvk; simpa [show entE (get k) = 2 from he] using hvk
      rw [he, hy, decodeOracleCode, evalOracle]; exact Part.mem_some _
    · have hy : y = (Nat.unpair x).2 := by
        unfold validStep at hvk; simpa [show entE (get k) = 3 from he] using hvk
      rw [he, hy, decodeOracleCode, evalOracle]; exact Part.mem_some _
    · unfold validStep at hvk
      have h4 : entE (get k) = 4 := he
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos h4] at hvk
      rw [he, decodeOracleCode, evalOracle, oracleChar_eq, Part.mem_some_iff]
      by_cases hx : x ∈ A
      · rw [if_pos hx] at hvk ⊢; exact beq_iff_eq.mp hvk
      · rw [if_neg hx] at hvk ⊢; exact beq_iff_eq.mp hvk
    · obtain ⟨m, hm⟩ : ∃ m, e = m + 5 := ⟨e - 5, by omega⟩
      rw [validStep_ge5 A get k m x y (hm ▸ hgk)] at hvk
      dsimp only at hvk
      rw [hm, decodeOracleCode_step]
      set q := m / 4
      rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with
        hr | hr | hr | hr
      · rw [if_pos hr] at hvk ⊢
        simp only [stepPair, Bool.and_eq_true, bddExNat_iff, beq_iff_eq] at hvk
        rcases hvk with ⟨⟨i, hi, hgi⟩, ⟨j, hj, hgj⟩⟩
        exact (mem_eval_pair A _ _ x y).mpr
          ⟨_, ihE i hi _ _ _ hgi, _, ihE j hj _ _ _ hgj, Nat.pair_unpair y⟩
      · rw [if_neg (by omega), if_pos hr] at hvk ⊢
        simp only [stepComp, bddExNat_iff, Bool.and_eq_true, beq_iff_eq] at hvk
        rcases hvk with ⟨i, hi, ⟨hei, hxi⟩, j, hj, hgj⟩
        have hgi : get i = mkEnt (Nat.unpair q).2 x (entY (get i)) := by
          rw [← hei, ← hxi, mkEnt_ent]
        exact (mem_eval_comp A _ _ x y).mpr
          ⟨entY (get i), ihE i hi _ _ _ hgi, ihE j hj _ _ _ hgj⟩
      · rw [if_neg (by omega), if_neg (by omega), if_pos hr] at hvk ⊢
        simp only [stepPrec] at hvk
        rw [← Nat.pair_unpair x]
        generalize (Nat.unpair x).1 = a at hvk ⊢
        generalize (Nat.unpair x).2 = n at hvk ⊢
        cases n with
        | zero =>
            simp only [↓reduceIte, bddExNat_iff, beq_iff_eq] at hvk
            rcases hvk with ⟨i, hi, hgi⟩
            exact (mem_eval_prec_zero A _ _ a y).mpr (ihE i hi _ _ _ hgi)
        | succ n0 =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              bddExNat_iff, Bool.and_eq_true, beq_iff_eq] at hvk
            rcases hvk with ⟨i, hi, ⟨hei, hxi⟩, j, hj, hgj⟩
            have hgi : get i = mkEnt (m + 5) (Nat.pair a n0) (entY (get i)) := by
              rw [← hei, ← hxi, mkEnt_ent]
            have hpv := ihE i hi _ _ _ hgi
            rw [decodeOracleCode_step, if_neg (by omega), if_neg (by omega), if_pos hr] at hpv
            exact (mem_eval_prec_succ A _ _ a n0 y).mpr
              ⟨entY (get i), hpv, ihE j hj _ _ _ hgj⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hvk ⊢
        simp only [stepRfind, Bool.and_eq_true, bddExNat_iff, bddAllNat_iff, beq_iff_eq,
          Nat.ble_eq] at hvk
        rcases hvk with ⟨⟨i, hi, hgi⟩, hallu⟩
        refine (mem_eval_rfind A _ x y).mpr ⟨ihE i hi _ _ _ hgi, fun u hu => ?_⟩
        obtain ⟨j, hj, ⟨hej, hxj⟩, hvpos⟩ := hallu u hu
        have hgj : get j = mkEnt q (Nat.pair x u) (entY (get j)) := by
          rw [← hej, ← hxj, mkEnt_ent]
        exact ⟨entY (get j), hvpos, ihE j hj _ _ _ hgj⟩

private def GoodTrace (A : Set ℕ) (tr : List ℕ) : Prop :=
  ∀ k < tr.length, validStep A (fun i => tr.getD i 0) k = true

private lemma goodTrace_append (A : Set ℕ) {xs ys : List ℕ}
    (hx : GoodTrace A xs) (hy : GoodTrace A ys) : GoodTrace A (xs ++ ys) := by
  intro k hk
  rw [List.length_append] at hk
  by_cases hlt : k < xs.length
  · simpa only [zero_add] using validStep_shift A (fun i => xs.getD i 0)
      (fun i => (xs ++ ys).getD i 0) 0 k
      (fun i hi => by
        have hlt' : i < xs.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'])
      (hx k hlt)
  · have heq : k = xs.length + (k - xs.length) := by omega
    rw [heq]
    exact validStep_shift A (fun i => ys.getD i 0) (fun i => (xs ++ ys).getD i 0)
      xs.length (k - xs.length)
      (fun i _ => by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_right xs.length i)])
      (hy _ (by omega))

private lemma goodTrace_snoc (A : Set ℕ) {tr : List ℕ} (ent : ℕ)
    (htr : GoodTrace A tr)
    (hlast : validStep A (fun i => (tr ++ [ent]).getD i 0) tr.length = true) :
    ent ∈ tr ++ [ent] ∧ GoodTrace A (tr ++ [ent]) := by
  refine ⟨by simp, fun k hk => ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · simpa only [zero_add] using validStep_shift A (fun i => tr.getD i 0)
      (fun i => (tr ++ [ent]).getD i 0) 0 k
      (fun i hi => by
        have hlt' : i < tr.length := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt'])
      (htr k hlt)
  · exact hlast

private lemma getD_snoc_self (tr : List ℕ) (ent : ℕ) :
    (tr ++ [ent]).getD tr.length 0 = ent := by
  simp [List.getD_eq_getElem?_getD]

private lemma mem_getD_snoc {tr : List ℕ} {u : ℕ} (ent : ℕ) (hu : u ∈ tr) :
    ∃ i < tr.length, (tr ++ [ent]).getD i 0 = u := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi]⟩

private lemma exists_goodTrace (A : Set ℕ) (c : OracleCode) (x y : ℕ)
    (h : y ∈ evalOracle A c x) :
    ∃ tr : List ℕ, mkEnt (encodeOracleCode c) x y ∈ tr ∧ GoodTrace A tr := by
  induction c generalizing x y with
  | zero =>
      have hy : y = 0 := Part.mem_some_iff.mp h; subst hy
      refine ⟨[mkEnt 0 x 0], by simp [encodeOracleCode], fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      simp [validStep, mkEnt, entE, entY]
  | succ =>
      have hy : y = x + 1 := Part.mem_some_iff.mp h; subst hy
      refine ⟨[mkEnt 1 x (x + 1)], List.mem_singleton_self _, fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      simp [validStep, mkEnt, entE, entX, entY]
  | left =>
      have hy : y = (Nat.unpair x).1 := Part.mem_some_iff.mp h; subst hy
      refine ⟨[mkEnt 2 x (Nat.unpair x).1], by simp [encodeOracleCode], fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      simp [validStep, mkEnt, entE, entX, entY]
  | right =>
      have hy : y = (Nat.unpair x).2 := Part.mem_some_iff.mp h; subst hy
      refine ⟨[mkEnt 3 x (Nat.unpair x).2], by simp [encodeOracleCode], fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      simp [validStep, mkEnt, entE, entX, entY]
  | oracle =>
      rw [evalOracle, oracleChar_eq, Part.mem_some_iff] at h; subst h
      refine ⟨[mkEnt 4 x (if x ∈ A then 1 else 0)], by simp [encodeOracleCode],
        fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      by_cases hx : x ∈ A <;> simp [validStep, mkEnt, entE, entX, entY, hx]
  | pair cf cg ihf ihg =>
      obtain ⟨y1, h1, y2, h2, rfl⟩ := (mem_eval_pair A cf cg x y).mp h
      obtain ⟨t1, hm1, hv1⟩ := ihf x y1 h1
      obtain ⟨t2, hm2, hv2⟩ := ihg x y2 h2
      set p := Nat.pair (encodeOracleCode cf) (encodeOracleCode cg)
      let tr := t1 ++ t2
      let ent := mkEnt (4 * p + 5) x (Nat.pair y1 y2)
      refine ⟨tr ++ [ent], goodTrace_snoc A ent (goodTrace_append A hv1 hv2) ?_⟩
      rw [validStep_ge5 A _ tr.length (4 * p) x (Nat.pair y1 y2) (getD_snoc_self tr ent),
        if_pos (by omega), show 4 * p / 4 = p by omega]
      simp only [stepPair, p, Nat.unpair_pair, Bool.and_eq_true, bddExNat_iff, beq_iff_eq]
      exact ⟨mem_getD_snoc ent (List.mem_append_left t2 hm1),
        mem_getD_snoc ent (List.mem_append_right t1 hm2)⟩
  | comp cf cg ihf ihg =>
      obtain ⟨z, hz, hy⟩ := (mem_eval_comp A cf cg x y).mp h
      obtain ⟨t1, hm1, hv1⟩ := ihg x z hz
      obtain ⟨t2, hm2, hv2⟩ := ihf z y hy
      set p := Nat.pair (encodeOracleCode cf) (encodeOracleCode cg)
      let tr := t1 ++ t2
      let ent := mkEnt ((4 * p + 1) + 5) x y
      have heqE : encodeOracleCode (OracleCode.comp cf cg) = (4 * p + 1) + 5 := rfl
      rw [heqE]
      refine ⟨tr ++ [ent], goodTrace_snoc A ent (goodTrace_append A hv1 hv2) ?_⟩
      rw [validStep_ge5 A _ tr.length (4 * p + 1) x y (getD_snoc_self tr ent),
        if_neg (by omega), if_pos (by omega), show (4 * p + 1) / 4 = p by omega]
      obtain ⟨i, hi, hgi⟩ := mem_getD_snoc ent (List.mem_append_left t2 hm1)
      obtain ⟨j, hj, hgj⟩ := mem_getD_snoc ent (List.mem_append_right t1 hm2)
      simp only [stepComp, p, Nat.unpair_pair, bddExNat_iff, Bool.and_eq_true, beq_iff_eq]
      exact ⟨i, hi, ⟨by rw [hgi, (ent_mk _ _ _).1], by rw [hgi, (ent_mk _ _ _).2.1]⟩,
        j, hj, by rw [hgi, (ent_mk _ _ _).2.2, hgj]⟩
  | prec cf cg ihf ihg =>
      set p := Nat.pair (encodeOracleCode cf) (encodeOracleCode cg)
      suffices ∀ n a y,
          y ∈ evalOracle A (OracleCode.prec cf cg) (Nat.pair a n) →
          ∃ tr : List ℕ,
            mkEnt ((4 * p + 2) + 5) (Nat.pair a n) y ∈ tr ∧ GoodTrace A tr by
        have heqE : encodeOracleCode (OracleCode.prec cf cg) = (4 * p + 2) + 5 := rfl
        rw [heqE, ← Nat.pair_unpair x]
        exact this (Nat.unpair x).2 (Nat.unpair x).1 y
          (by simpa only [Nat.pair_unpair] using h)
      intro n; induction n with
      | zero =>
          intro a y h0
          rw [mem_eval_prec_zero] at h0
          obtain ⟨t1, hm1, hv1⟩ := ihf a y h0
          let ent := mkEnt ((4 * p + 2) + 5) (Nat.pair a 0) y
          refine ⟨t1 ++ [ent], goodTrace_snoc A ent hv1 ?_⟩
          rw [validStep_ge5 A _ t1.length (4 * p + 2) (Nat.pair a 0) y (getD_snoc_self t1 ent),
            if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show (4 * p + 2) / 4 = p by omega]
          simp only [stepPrec, p, Nat.unpair_pair, ↓reduceIte, bddExNat_iff, beq_iff_eq]
          exact mem_getD_snoc ent hm1
      | succ n0 ihn =>
          intro a y hs
          obtain ⟨pv, hpv, hy⟩ := (mem_eval_prec_succ A cf cg a n0 y).mp hs
          obtain ⟨t1, hm1, hv1⟩ := ihn a pv hpv
          obtain ⟨t2, hm2, hv2⟩ := ihg (Nat.pair a (Nat.pair n0 pv)) y hy
          let tr := t1 ++ t2
          let ent := mkEnt ((4 * p + 2) + 5) (Nat.pair a (n0 + 1)) y
          refine ⟨tr ++ [ent], goodTrace_snoc A ent (goodTrace_append A hv1 hv2) ?_⟩
          rw [validStep_ge5 A _ tr.length (4 * p + 2) _ y (getD_snoc_self tr ent),
            if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show (4 * p + 2) / 4 = p by omega]
          obtain ⟨i, hi, hgi⟩ := mem_getD_snoc ent (List.mem_append_left t2 hm1)
          obtain ⟨j, hj, hgj⟩ := mem_getD_snoc ent (List.mem_append_right t1 hm2)
          simp only [stepPrec, p, Nat.unpair_pair, Nat.add_one_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, bddExNat_iff, Bool.and_eq_true, beq_iff_eq]
          exact ⟨i, hi, ⟨by rw [hgi, (ent_mk _ _ _).1], by rw [hgi, (ent_mk _ _ _).2.1]⟩,
            j, hj, by rw [hgi, (ent_mk _ _ _).2.2, hgj]⟩
  | rfind cf ihf =>
      obtain ⟨hy0, hprev⟩ := (mem_eval_rfind A cf x y).mp h
      obtain ⟨ty, hmy, hvy⟩ := ihf (Nat.pair x y) 0 hy0
      set q := encodeOracleCode cf
      have hcol : ∀ r ≤ y, ∃ tp : List ℕ,
          (∀ u < r, ∃ v > 0, mkEnt q (Nat.pair x u) v ∈ tp) ∧ GoodTrace A tp := by
        intro r hr; induction r with
        | zero => exact ⟨[], fun _ h => by omega, fun _ h => by simp at h⟩
        | succ r ihr =>
            obtain ⟨t1, ht1, hv1⟩ := ihr (by omega)
            obtain ⟨vr, hpos, hvr⟩ := hprev r (by omega)
            obtain ⟨t2, hm2, hv2⟩ := ihf (Nat.pair x r) vr hvr
            refine ⟨t1 ++ t2, fun u hu => ?_, goodTrace_append A hv1 hv2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hl | rfl
            · obtain ⟨v, hv, hm⟩ := ht1 u hl
              exact ⟨v, hv, List.mem_append_left t2 hm⟩
            · exact ⟨vr, hpos, List.mem_append_right t1 hm2⟩
      obtain ⟨tp, htp, hvp⟩ := hcol y le_rfl
      let tr := ty ++ tp
      let ent := mkEnt ((4 * q + 3) + 5) x y
      have heqE : encodeOracleCode (OracleCode.rfind cf) = (4 * q + 3) + 5 := rfl
      rw [heqE]
      refine ⟨tr ++ [ent], goodTrace_snoc A ent (goodTrace_append A hvy hvp) ?_⟩
      rw [validStep_ge5 A _ tr.length (4 * q + 3) x y (getD_snoc_self tr ent),
        if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show (4 * q + 3) / 4 = q by omega]
      simp only [stepRfind, Bool.and_eq_true, bddExNat_iff, bddAllNat_iff, beq_iff_eq,
        Nat.ble_eq]
      refine ⟨mem_getD_snoc ent (List.mem_append_left tp hmy), fun u hu => ?_⟩
      obtain ⟨v, hv, hmv⟩ := htp u hu
      obtain ⟨j, hj, hgj⟩ := mem_getD_snoc ent (List.mem_append_right ty hmv)
      exact ⟨j, hj, ⟨by rw [hgj, (ent_mk _ _ _).1], by rw [hgj, (ent_mk _ _ _).2.1]⟩,
        by rw [hgj, (ent_mk _ _ _).2.2]; exact hv⟩

private noncomputable def traceWitness (A : Set ℕ) (w e x y : ℕ) : Bool :=
  let s := (Nat.unpair w).1
  let len := (Nat.unpair w).2
  bddAllNat (validStep A (seqGet s)) len &&
  bddExNat (fun k => seqGet s k == mkEnt e x y) len

private lemma mem_evalOracle_iff_trace (A : Set ℕ) (c : OracleCode) (x y : ℕ) :
    y ∈ evalOracle A c x ↔ ∃ w : ℕ, traceWitness A w (encodeOracleCode c) x y = true := by
  constructor
  · intro h
    obtain ⟨tr, hmem, hgood⟩ := exists_goodTrace A c x y h
    let s := tr.foldr Nat.pair 0
    refine ⟨Nat.pair s tr.length, ?_⟩
    simp only [traceWitness, Nat.unpair_pair, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff,
      beq_iff_eq]
    refine ⟨fun k hk => ?_, ?_⟩
    · simpa only [zero_add] using validStep_shift A (fun i => tr.getD i 0) (seqGet s) 0 k
        (fun i hi => by
          have hilt : i < tr.length := by omega
          simp [s, seqGet_from_list tr i hilt, List.getD_eq_getElem?_getD, hilt])
        (hgood k hk)
    · obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
      exact ⟨k, hk, by rw [seqGet_from_list tr k hk, heq]⟩
  · rintro ⟨w, hw⟩
    simp only [traceWitness, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff, beq_iff_eq] at hw
    rcases hw with ⟨hall, k, hk, hgk⟩
    have hs := validStep_sound A (seqGet (Nat.unpair w).1) (Nat.unpair w).2 hall k hk
    rw [hgk, (ent_mk _ _ _).1, (ent_mk _ _ _).2.1, (ent_mk _ _ _).2.2,
      decode_encodeOracleCode] at hs
    exact hs

private lemma primrec_bddAll {p : ℕ → ℕ → Bool} {b : ℕ → ℕ}
    (hp : Primrec fun z : ℕ => p (Nat.unpair z).1 (Nat.unpair z).2) (hb : Primrec b) :
    Primrec fun x : ℕ => bddAllNat (p x) (b x) := by
  have hst : Primrec fun q : ℕ × ℕ × Bool => q.2.2 && p q.1 q.2.1 :=
    Primrec.and.comp (Primrec.snd.comp Primrec.snd)
      ((hp.comp (Primrec₂.natPair.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).of_eq
        fun q => by simp [Nat.unpair_pair])
  refine (Primrec.nat_rec' hb (Primrec.const true) hst.to₂).of_eq fun x => ?_
  induction b x with
  | zero => rfl
  | succ k ih => simp [bddAllNat, ← ih]

private lemma primrec_bddEx {p : ℕ → ℕ → Bool} {b : ℕ → ℕ}
    (hp : Primrec fun z : ℕ => p (Nat.unpair z).1 (Nat.unpair z).2) (hb : Primrec b) :
    Primrec fun x : ℕ => bddExNat (p x) (b x) :=
  Primrec.not.comp (primrec_bddAll (Primrec.not.comp hp) hb)

private lemma primrec_beqNat {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x : ℕ => f x == g x :=
  (Primrec.ite (Primrec.eq.comp hf hg) (Primrec.const true) (Primrec.const false)).of_eq
    fun x => by by_cases h : f x = g x <;> simp [h]

private lemma primrec_exGetEq {fs fk ft : ℕ → ℕ}
    (hs : Primrec fs) (hk : Primrec fk) (ht : Primrec ft) :
    Primrec fun x : ℕ => bddExNat (fun i => seqGet (fs x) i == ft x) (fk x) :=
  primrec_bddEx
    (primrec_beqNat
      (primrec_seqGet.comp (hs.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.snd.comp Primrec.unpair))
      (ht.comp (Primrec.fst.comp Primrec.unpair)))
    hk

private lemma primrec_stepPair :
    Primrec fun p : ℕ =>
      let s := (Nat.unpair p).1; let k := (Nat.unpair p).2; let t := seqGet s k
      let q := (entE t - 5) / 4
      stepPair (seqGet s) k (Nat.unpair q).1 (Nat.unpair q).2 (entX t) (entY t) := by
  have hs : Primrec fun p : ℕ => (Nat.unpair p).1 := Primrec.fst.comp Primrec.unpair
  have hk : Primrec fun p : ℕ => (Nat.unpair p).2 := Primrec.snd.comp Primrec.unpair
  have ht := primrec_seqGet.comp hs hk
  have hx := primrec_entX.comp ht
  have hy := primrec_entY.comp ht
  have hq := Primrec.nat_div.comp
    (Primrec.nat_sub.comp (primrec_entE.comp ht) (Primrec.const 5)) (Primrec.const 4)
  exact Primrec.and.comp
    (primrec_exGetEq hs hk
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp hq))
      (Primrec₂.natPair.comp hx (Primrec.fst.comp (Primrec.unpair.comp hy)))))
    (primrec_exGetEq hs hk (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.unpair.comp hq))
      (Primrec₂.natPair.comp hx (Primrec.snd.comp (Primrec.unpair.comp hy)))))

private lemma primrec_stepComp :
    Primrec fun p : ℕ =>
      let s := (Nat.unpair p).1; let k := (Nat.unpair p).2; let t := seqGet s k
      let q := (entE t - 5) / 4
      stepComp (seqGet s) k (Nat.unpair q).1 (Nat.unpair q).2 (entX t) (entY t) := by
  have up1 : Primrec fun p : ℕ => (Nat.unpair p).1 := Primrec.fst.comp Primrec.unpair
  have up2 : Primrec fun p : ℕ => (Nat.unpair p).2 := Primrec.snd.comp Primrec.unpair
  have ht := primrec_seqGet.comp up1 up2
  have hx := primrec_entX.comp ht
  have hy := primrec_entY.comp ht
  have hq := Primrec.nat_div.comp
    (Primrec.nat_sub.comp (primrec_entE.comp ht) (Primrec.const 5)) (Primrec.const 4)
  have hc1 := up1.comp hq; have hc2 := up2.comp hq
  have hti := primrec_seqGet.comp (up1.comp up1) up2
  exact primrec_bddEx (Primrec.and.comp
    (Primrec.and.comp (primrec_beqNat (primrec_entE.comp hti) (hc2.comp up1))
      (primrec_beqNat (primrec_entX.comp hti) (hx.comp up1)))
    (primrec_exGetEq (up1.comp up1) (up2.comp up1)
      (Primrec₂.natPair.comp (hc1.comp up1)
        (Primrec₂.natPair.comp (primrec_entY.comp hti) (hy.comp up1))))) up2

private def precAt (p : ℕ) : Bool :=
  let s := (Nat.unpair p).1; let k := (Nat.unpair p).2; let t := seqGet s k
  let q := (entE t - 5) / 4
  stepPrec (seqGet s) k (entE t) (Nat.unpair q).1 (Nat.unpair q).2 (entX t) (entY t)

private def precBody (z : ℕ) : Bool :=
  let p := (Nat.unpair z).1; let i := (Nat.unpair z).2
  let s := (Nat.unpair p).1; let k := (Nat.unpair p).2; let t := seqGet s k
  let e := entE t; let x := entX t; let y := entY t
  let c2 := (Nat.unpair ((e - 5) / 4)).2
  let a := (Nat.unpair x).1; let nm1 := (Nat.unpair x).2 - 1
  let ti := seqGet s i
  (entE ti == e) && (entX ti == Nat.pair a nm1) &&
  bddExNat (fun j => seqGet s j == mkEnt c2 (Nat.pair a (Nat.pair nm1 (entY ti))) y) k

private lemma primrec_precBody : Primrec precBody := by
  have up1 : Primrec fun p : ℕ => (Nat.unpair p).1 := Primrec.fst.comp Primrec.unpair
  have up2 : Primrec fun p : ℕ => (Nat.unpair p).2 := Primrec.snd.comp Primrec.unpair
  have hs : Primrec fun z : ℕ => (Nat.unpair (Nat.unpair z).1).1 := up1.comp up1
  have hk : Primrec fun z : ℕ => (Nat.unpair (Nat.unpair z).1).2 := up2.comp up1
  have ht : Primrec fun z : ℕ => seqGet (Nat.unpair (Nat.unpair z).1).1
      (Nat.unpair (Nat.unpair z).1).2 := primrec_seqGet.comp hs hk
  have hti : Primrec fun z : ℕ => seqGet (Nat.unpair (Nat.unpair z).1).1 (Nat.unpair z).2 :=
    primrec_seqGet.comp hs up2
  have he : Primrec fun z : ℕ => entE (seqGet (Nat.unpair (Nat.unpair z).1).1
      (Nat.unpair (Nat.unpair z).1).2) := primrec_entE.comp ht
  have hx := primrec_entX.comp ht
  have hy := primrec_entY.comp ht
  have hc2 := up2.comp
    (Primrec.nat_div.comp (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4))
  have ha := up1.comp hx
  have hnm1 := Primrec.nat_sub.comp (up2.comp hx) (Primrec.const 1)
  have harg := Primrec₂.natPair.comp ha (Primrec₂.natPair.comp hnm1 (primrec_entY.comp hti))
  have h1 := primrec_beqNat (primrec_entE.comp hti) he
  have h2 := primrec_beqNat (primrec_entX.comp hti) (Primrec₂.natPair.comp ha hnm1)
  have h3 := primrec_exGetEq hs hk
    (Primrec₂.natPair.comp hc2 (Primrec₂.natPair.comp harg hy))
  exact (Primrec.and.comp (Primrec.and.comp h1 h2) h3).of_eq fun _ => rfl

private lemma primrec_stepPrec : Primrec precAt := by
  have up1 : Primrec fun p : ℕ => (Nat.unpair p).1 := Primrec.fst.comp Primrec.unpair
  have up2 : Primrec fun p : ℕ => (Nat.unpair p).2 := Primrec.snd.comp Primrec.unpair
  have ht : Primrec fun p : ℕ => seqGet (Nat.unpair p).1 (Nat.unpair p).2 :=
    primrec_seqGet.comp up1 up2
  have he := primrec_entE.comp ht
  have hx := primrec_entX.comp ht
  have hy := primrec_entY.comp ht
  have hc1 := up1.comp
    (Primrec.nat_div.comp (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4))
  have hbase := primrec_exGetEq up1 up2
    (Primrec₂.natPair.comp hc1 (Primrec₂.natPair.comp (up1.comp hx) hy))
  have hrec : Primrec fun p : ℕ =>
      bddExNat (fun i => precBody (Nat.pair p i)) (Nat.unpair p).2 :=
    primrec_bddEx (p := fun q i => precBody (Nat.pair q i))
      (primrec_precBody.of_eq fun z => by rw [Nat.pair_unpair]) up2
  have hbase' : Primrec fun p : ℕ =>
      let s := (Nat.unpair p).1; let k := (Nat.unpair p).2; let t := seqGet s k
      bddExNat (fun i => seqGet s i ==
        mkEnt (Nat.unpair ((entE t - 5) / 4)).1 (Nat.unpair (entX t)).1 (entY t)) k :=
    hbase.of_eq fun _ => rfl
  refine (Primrec.ite (Primrec.eq.comp (up2.comp hx) (Primrec.const 0)) hbase' hrec).of_eq
    fun p => ?_
  unfold precAt stepPrec; dsimp only
  by_cases hn : (Nat.unpair (entX (seqGet (Nat.unpair p).1 (Nat.unpair p).2))).2 = 0
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn]
    exact bddExNat_congr fun i _ => by simp only [precBody, Nat.unpair_pair, mkEnt]

private lemma primrec_stepRfind :
    Primrec fun p : ℕ =>
      let s := (Nat.unpair p).1; let k := (Nat.unpair p).2; let t := seqGet s k
      stepRfind (seqGet s) k ((entE t - 5) / 4) (entX t) (entY t) := by
  have up1 : Primrec fun p : ℕ => (Nat.unpair p).1 := Primrec.fst.comp Primrec.unpair
  have up2 : Primrec fun p : ℕ => (Nat.unpair p).2 := Primrec.snd.comp Primrec.unpair
  have ht := primrec_seqGet.comp up1 up2
  have hx := primrec_entX.comp ht
  have hy := primrec_entY.comp ht
  have hq := Primrec.nat_div.comp
    (Primrec.nat_sub.comp (primrec_entE.comp ht) (Primrec.const 5)) (Primrec.const 4)
  have wp := up1.comp up1; have wu := up2.comp up1
  have wti := primrec_seqGet.comp (up1.comp wp) up2
  have hble : Primrec fun z : ℕ =>
      Nat.ble 1
        (entY (seqGet (Nat.unpair (Nat.unpair (Nat.unpair z).1).1).1 (Nat.unpair z).2)) :=
    (Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) (primrec_entY.comp wti))
      (Primrec.const true) (Primrec.const false)).of_eq fun z => by
        by_cases h :
            1 ≤ entY (seqGet (Nat.unpair (Nat.unpair (Nat.unpair z).1).1).1 (Nat.unpair z).2)
        · simp [h, Nat.ble_eq.mpr h]
        · simp [h, Bool.eq_false_iff.mpr fun h1 => h (Nat.ble_eq.mp h1)]
  exact Primrec.and.comp
    (primrec_exGetEq up1 up2 (Primrec₂.natPair.comp hq
      (Primrec₂.natPair.comp (Primrec₂.natPair.comp hx hy) (Primrec.const 0))))
    (primrec_bddAll (primrec_bddEx (Primrec.and.comp
      (Primrec.and.comp (primrec_beqNat (primrec_entE.comp wti) (hq.comp wp))
        (primrec_beqNat (primrec_entX.comp wti) (Primrec₂.natPair.comp (hx.comp wp) wu)))
      hble) (up2.comp up1)) hy)

private def nonOracleStep (p : ℕ) : Bool :=
  let s := (Nat.unpair p).1; let k := (Nat.unpair p).2; let t := seqGet s k
  let e := entE t; let x := entX t; let y := entY t
  if e = 0 then y == 0
  else if e = 1 then y == x + 1
  else if e = 2 then y == (Nat.unpair x).1
  else if e = 3 then y == (Nat.unpair x).2
  else
    let r := (e - 5) % 4; let q := (e - 5) / 4
    if r = 0 then stepPair (seqGet s) k (Nat.unpair q).1 (Nat.unpair q).2 x y
    else if r = 1 then stepComp (seqGet s) k (Nat.unpair q).1 (Nat.unpair q).2 x y
    else if r = 2 then precAt p
    else stepRfind (seqGet s) k q x y

private lemma primrec_nonOracleStep : Primrec nonOracleStep := by
  have ht : Primrec fun p : ℕ => seqGet (Nat.unpair p).1 (Nat.unpair p).2 :=
    primrec_seqGet.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have he := primrec_entE.comp ht
  have hx := primrec_entX.comp ht
  have hy := primrec_entY.comp ht
  have hr := Primrec.nat_mod.comp (Primrec.nat_sub.comp he (Primrec.const 5)) (Primrec.const 4)
  have hge5 := Primrec.ite (Primrec.eq.comp hr (Primrec.const 0)) primrec_stepPair
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) primrec_stepComp
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) primrec_stepPrec primrec_stepRfind))
  exact Primrec.ite (Primrec.eq.comp he (Primrec.const 0)) (primrec_beqNat hy (Primrec.const 0))
    (Primrec.ite (Primrec.eq.comp he (Primrec.const 1))
      (primrec_beqNat hy (Primrec.nat_add.comp hx (Primrec.const 1)))
      (Primrec.ite (Primrec.eq.comp he (Primrec.const 2))
        (primrec_beqNat hy (Primrec.fst.comp (Primrec.unpair.comp hx)))
        (Primrec.ite (Primrec.eq.comp he (Primrec.const 3))
          (primrec_beqNat hy (Primrec.snd.comp (Primrec.unpair.comp hx))) hge5)))

private lemma recPredIn_validStep (A : Set ℕ) :
    RecPredIn A (fun p => validStep A (seqGet (Nat.unpair p).1) (Nat.unpair p).2) := by
  have ht : Primrec fun p : ℕ => seqGet (Nat.unpair p).1 (Nat.unpair p).2 :=
    primrec_seqGet.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  have he4 : RecPredIn A fun p => entE (seqGet (Nat.unpair p).1 (Nat.unpair p).2) == 4 :=
    recPredIn_of_primrec A (primrec_beqNat (primrec_entE.comp ht) (Primrec.const 4))
  have hInA : RecPredIn A fun p =>
      if entX (seqGet (Nat.unpair p).1 (Nat.unpair p).2) ∈ A then true else false :=
    recIn_congr (recIn_comp (recIn_oracle A) (recIn_of_primrec A (primrec_entX.comp ht)))
      fun p => by by_cases h : entX (seqGet (Nat.unpair p).1 (Nat.unpair p).2) ∈ A <;> simp [h]
  have hy1 := recPredIn_of_primrec A (primrec_beqNat (primrec_entY.comp ht) (Primrec.const 1))
  have hy0 := recPredIn_of_primrec A (primrec_beqNat (primrec_entY.comp ht) (Primrec.const 0))
  have hno := recPredIn_of_primrec A primrec_nonOracleStep
  refine recIn_congr (recIn_ite he4 (recIn_ite hInA hy1 hy0) hno) fun p => ?_
  have hsplit : validStep A (seqGet (Nat.unpair p).1) (Nat.unpair p).2 =
      if entE (seqGet (Nat.unpair p).1 (Nat.unpair p).2) == 4 then
        (if entX (seqGet (Nat.unpair p).1 (Nat.unpair p).2) ∈ A then
          entY (seqGet (Nat.unpair p).1 (Nat.unpair p).2) == 1
         else entY (seqGet (Nat.unpair p).1 (Nat.unpair p).2) == 0)
      else nonOracleStep p := by
    unfold validStep nonOracleStep precAt; dsimp only
    set e := entE (seqGet (Nat.unpair p).1 (Nat.unpair p).2)
    by_cases h4 : e = 4
    · have hb4 : (e == 4) = true := beq_iff_eq.mpr h4
      rw [hb4, if_pos rfl, if_neg (by omega : e ≠ 0), if_neg (by omega : e ≠ 1),
        if_neg (by omega : e ≠ 2), if_neg (by omega : e ≠ 3), if_pos h4]
    · rw [beq_false_of_ne h4, if_neg Bool.false_ne_true]
      by_cases h0 : e = 0; · rw [if_pos h0, if_pos h0]
      rw [if_neg h0, if_neg h0]
      by_cases h1 : e = 1; · rw [if_pos h1, if_pos h1]
      rw [if_neg h1, if_neg h1]
      by_cases h2 : e = 2; · rw [if_pos h2, if_pos h2]
      rw [if_neg h2, if_neg h2]
      by_cases h3 : e = 3; · rw [if_pos h3, if_pos h3]
      rw [if_neg h3, if_neg h3, if_neg h4]
  refine Eq.trans ?_ (congr_arg (fun b : Bool => if b = true then 1 else 0) hsplit.symm)
  dsimp only
  cases (entE (seqGet (Nat.unpair p).1 (Nat.unpair p).2) == 4)
  · rfl
  · by_cases hx : entX (seqGet (Nat.unpair p).1 (Nat.unpair p).2) ∈ A <;> simp [hx]

private lemma recPredIn_traceWitness (A : Set ℕ) :
    RecPredIn A (fun q =>
      traceWitness A (Nat.unpair q).1 (entE (Nat.unpair q).2)
        (entX (Nat.unpair q).2) (entY (Nat.unpair q).2)) := by
  have hlen : Primrec fun q : ℕ => (Nat.unpair (Nat.unpair q).1).2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have harg : Primrec fun z : ℕ =>
      Nat.pair (Nat.unpair (Nat.unpair (Nat.unpair z).1).1).1 (Nat.unpair z).2 :=
    Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))))
      (Primrec.snd.comp Primrec.unpair)
  have h1 : RecPredIn A fun q =>
      bddAllNat (fun k => validStep A (seqGet (Nat.unpair (Nat.unpair q).1).1) k)
        (Nat.unpair (Nat.unpair q).1).2 :=
    recPredIn_bddAll
      (recPredIn_congr (recPredIn_comp (recPredIn_validStep A) (recIn_of_primrec A harg))
        fun z => by simp only [Nat.unpair_pair])
      (recIn_of_primrec A hlen)
  have h2p : Primrec fun q : ℕ =>
      bddExNat (fun k => seqGet (Nat.unpair (Nat.unpair q).1).1 k == (Nat.unpair q).2)
        (Nat.unpair (Nat.unpair q).1).2 :=
    primrec_exGetEq
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      hlen (Primrec.snd.comp Primrec.unpair)
  exact recPredIn_congr (recPredIn_and h1 (recPredIn_of_primrec A h2p)) fun q => by
    simp only [traceWitness, mkEnt_ent]

private lemma reIn_iff (A S : Set ℕ) :
    REIn A S ↔ ∃ p : ℕ → ℕ → Bool,
      RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2) ∧
      ∀ x : ℕ, x ∈ S ↔ ∃ w : ℕ, p x w = true := by
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun x w =>
      traceWitness A (Nat.unpair w).1 (encodeOracleCode c) x (Nat.unpair w).2, ?_, fun x => ?_⟩
    · refine recPredIn_congr
        (recPredIn_comp (recPredIn_traceWitness A)
          (recIn_pair (recIn_comp (recIn_fst A) (recIn_snd A))
            (recIn_pair (recIn_const A (encodeOracleCode c))
              (recIn_pair (recIn_fst A) (recIn_comp (recIn_snd A) (recIn_snd A))))))
        fun q => by simp [Nat.unpair_pair, entE, entX, entY]
    · change (evalOracle A c x).Dom ↔ _
      simp only [Part.dom_iff_mem, mem_evalOracle_iff_trace]
      exact ⟨fun ⟨y, w, h⟩ => ⟨Nat.pair w y, by simpa using h⟩,
        fun ⟨wy, h⟩ => ⟨(Nat.unpair wy).2, (Nat.unpair wy).1, h⟩⟩
  · rintro ⟨p, hp, hiff⟩
    refine ⟨fun x => Nat.rfind fun w => Part.some (p x w), partRecIn_rfindPred hp, ?_⟩
    ext x
    let g : ℕ →. Bool := fun w => Part.some (p x w)
    have hd : (Nat.rfind g).Dom ↔ ∃ w, p x w = true := by
      rw [Nat.rfind_dom]; simp [g]
    exact (hiff x).trans hd.symm

private lemma reIn_graphSet {A : Set ℕ} {f : ℕ →. ℕ} (hf : PartRecIn A f) :
    REIn A (graphSet f) := by
  rcases hf with ⟨c, rfl⟩
  rw [reIn_iff]
  refine ⟨fun q w =>
    traceWitness A w (encodeOracleCode c) (Nat.unpair q).1 (Nat.unpair q).2, ?_, fun q =>
      mem_evalOracle_iff_trace A c (Nat.unpair q).1 (Nat.unpair q).2⟩
  exact recPredIn_congr
    (recPredIn_comp (recPredIn_traceWitness A)
      (recIn_pair (recIn_snd A)
        (recIn_pair (recIn_const A (encodeOracleCode c)) (recIn_fst A))))
    fun q => by simp [Nat.unpair_pair, entE, entX, entY]

private lemma turingReducible_iff (B A : Set ℕ) :
    TuringReducible B A ↔ RecIn A (fun n => if n ∈ B then 1 else 0) := by
  unfold TuringReducible RecIn
  rw [show oracleChar B = fun n => Part.some (if n ∈ B then 1 else 0) from
    funext (oracleChar_eq B)]

private lemma turingReducible_of_recPred {A : Set ℕ} {p : ℕ → Bool} (hp : RecPredIn A p) :
    TuringReducible {n | p n = true} A :=
  (turingReducible_iff _ A).mpr
    (recIn_congr hp fun n => by by_cases h : p n = true <;> simp [h])

private def constOracleCode : ℕ → OracleCode
  | 0 => OracleCode.zero
  | n + 1 => OracleCode.comp OracleCode.succ (constOracleCode n)

private lemma evalOracle_const (A : Set ℕ) (n x : ℕ) :
    evalOracle A (constOracleCode n) x = Part.some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Part.bind (evalOracle A (constOracleCode n) x) (fun k => Part.some (k + 1)) = _
      rw [ih, Part.bind_some]

private lemma primrec_encodeConst : Primrec (fun n => encodeOracleCode (constOracleCode n)) := by
  have hstep : Primrec fun q : ℕ × ℕ × ℕ => 4 * Nat.pair 1 q.2.2 + 6 :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)))
      (Primrec.const 6)
  have h : Primrec fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => 4 * Nat.pair 1 ih + 6) n :=
    Primrec.nat_rec' Primrec.id (Primrec.const 0) hstep.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [constOracleCode, encodeOracleCode, ← ih]

private lemma turingReducible_jump_of_reIn {A S : Set ℕ} (hS : REIn A S) :
    TuringReducible S (turingJump A) := by
  rcases hS with ⟨_, ⟨c, rfl⟩, rfl⟩
  let g : ℕ → ℕ := fun n => encodeOracleCode (OracleCode.comp c (constOracleCode n))
  have hg : Primrec g :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec₂.natPair.comp (Primrec.const (encodeOracleCode c))
          primrec_encodeConst))
      (Primrec.const 6)
  have hiff : ∀ n : ℕ, g n ∈ turingJump A ↔ (evalOracle A c n).Dom := fun n => by
    rw [encodeOracleCode_mem_jump]
    change (Part.bind (evalOracle A (constOracleCode n) (g n))
      (fun k => evalOracle A c k)).Dom ↔ _
    rw [evalOracle_const, Part.bind_some]
  rw [turingReducible_iff]
  exact recIn_congr
    (recIn_comp (recIn_oracle (turingJump A)) (recIn_of_primrec (turingJump A) hg))
    fun n => by simp [hiff n]

private def substOracleCode (cb : OracleCode) : OracleCode → OracleCode
  | OracleCode.zero => OracleCode.zero
  | OracleCode.succ => OracleCode.succ
  | OracleCode.left => OracleCode.left
  | OracleCode.right => OracleCode.right
  | OracleCode.oracle => cb
  | OracleCode.pair cf cg => OracleCode.pair (substOracleCode cb cf) (substOracleCode cb cg)
  | OracleCode.comp cf cg => OracleCode.comp (substOracleCode cb cf) (substOracleCode cb cg)
  | OracleCode.prec cf cg => OracleCode.prec (substOracleCode cb cf) (substOracleCode cb cg)
  | OracleCode.rfind cf => OracleCode.rfind (substOracleCode cb cf)

private lemma evalOracle_subst {A B : Set ℕ} {cb : OracleCode}
    (hcb : evalOracle A cb = oracleChar B) :
    ∀ c : OracleCode, evalOracle A (substOracleCode cb c) = evalOracle B c
  | OracleCode.zero => rfl
  | OracleCode.succ => rfl
  | OracleCode.left => rfl
  | OracleCode.right => rfl
  | OracleCode.oracle => hcb
  | OracleCode.pair cf cg => by
      simp only [substOracleCode, evalOracle, evalOracle_subst hcb cf, evalOracle_subst hcb cg]; rfl
  | OracleCode.comp cf cg => by
      simp only [substOracleCode, evalOracle, evalOracle_subst hcb cf, evalOracle_subst hcb cg]; rfl
  | OracleCode.prec cf cg => by
      simp only [substOracleCode, evalOracle, evalOracle_subst hcb cf, evalOracle_subst hcb cg]; rfl
  | OracleCode.rfind cf => by
      simp only [substOracleCode, evalOracle, evalOracle_subst hcb cf]; rfl

private lemma turingReducible_trans {C B A : Set ℕ}
    (hCB : TuringReducible C B) (hBA : TuringReducible B A) :
    TuringReducible C A := by
  rcases hCB with ⟨cc, hcc⟩
  rcases hBA with ⟨cb, hcb⟩
  exact ⟨substOracleCode cb cc, by rw [evalOracle_subst hcb cc, hcc]⟩

private lemma not_turingReducible_jump (A : Set ℕ) :
    ¬ TuringReducible (turingJump A) A := by
  rintro ⟨c0, hc0⟩
  let cd : OracleCode := OracleCode.rfind (OracleCode.comp c0 OracleCode.left)
  let e0 : ℕ := encodeOracleCode cd
  have hstep : ∀ n : ℕ, evalOracle A (OracleCode.comp c0 OracleCode.left) (Nat.pair e0 n) =
      Part.some (if e0 ∈ turingJump A then 1 else 0) := fun n => by
    change Part.bind (Part.some (Nat.unpair (Nat.pair e0 n)).1)
      (fun k => evalOracle A c0 k) = _
    rw [Nat.unpair_pair, Part.bind_some, hc0, oracleChar_eq]
  have hdom : (evalOracle A cd e0).Dom ↔ e0 ∉ turingJump A := by
    let g : ℕ →. Bool := fun _ => Part.some (if e0 ∈ turingJump A then false else true)
    have hrw : evalOracle A cd e0 = Nat.rfind g := by
      unfold cd evalOracle
      refine congr_arg Nat.rfind (funext fun n => ?_)
      rw [hstep n, Part.map_eq_map, Part.map_some]
      by_cases he : e0 ∈ turingJump A <;> simp [g, he]
    rw [hrw, Nat.rfind_dom]
    by_cases he : e0 ∈ turingJump A <;> simp [g, he]
  have hmem := encodeOracleCode_mem_jump A cd
  exact (iff_not_self (hmem.trans hdom)).elim

private lemma recPredIn_jump_of_exists {A : Set ℕ} {p : ℕ → ℕ → Bool}
    (hp : RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2)) :
    ∃ d : ℕ → Bool, RecPredIn (turingJump A) d ∧
      ∀ x : ℕ, d x = true ↔ ∃ w : ℕ, p x w = true := by
  have hre : REIn A {x | ∃ w, p x w = true} := (reIn_iff A _).mpr ⟨p, hp, fun _ => Iff.rfl⟩
  have ht := (turingReducible_iff _ (turingJump A)).mp (turingReducible_jump_of_reIn hre)
  refine ⟨fun x => if ∃ w, p x w = true then true else false, ?_, fun x => by simp⟩
  exact recIn_congr ht fun x => by
    by_cases h : ∃ w, p x w = true <;> simp [h]

/-! ### Section 2: First-order arithmetic, Robinson's Q, and Isaacson's theorem -/

private lemma numeral_hasVar (n v : ℕ) : (numeral n).hasVar v = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private lemma numeral_eval (ρ : ℕ → ℕ) (n : ℕ) : (numeral n).eval ρ = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeral, Term.eval, ih]

private lemma numeral_freeFor (v n : ℕ) : ∀ φ : Formula, Term.freeFor v (numeral n) φ = true
  | Formula.eq _ _ => rfl
  | Formula.bot => rfl
  | Formula.imp φ ψ => by
      simp [Term.freeFor, numeral_freeFor v n φ, numeral_freeFor v n ψ]
  | Formula.all u φ => by
      simp only [Term.freeFor]
      split_ifs <;> simp [numeral_hasVar, numeral_freeFor v n φ]

private lemma term_eval_congr {ρ₁ ρ₂ : ℕ → ℕ} :
    ∀ (t : Term), (∀ v, t.hasVar v = true → ρ₁ v = ρ₂ v) → t.eval ρ₁ = t.eval ρ₂
  | Term.var v, h => h v (by simp [Term.hasVar])
  | Term.zero, _ => rfl
  | Term.succ t, h => congr_arg (· + 1) (term_eval_congr t h)
  | Term.add t₁ t₂, h => by
      simp only [Term.eval, Term.hasVar, Bool.or_eq_true] at h ⊢
      rw [term_eval_congr t₁ fun v hv => h v (Or.inl hv),
        term_eval_congr t₂ fun v hv => h v (Or.inr hv)]
  | Term.mul t₁ t₂, h => by
      simp only [Term.eval, Term.hasVar, Bool.or_eq_true] at h ⊢
      rw [term_eval_congr t₁ fun v hv => h v (Or.inl hv),
        term_eval_congr t₂ fun v hv => h v (Or.inr hv)]

private lemma stdSat_congr :
    ∀ (φ : Formula) {ρ₁ ρ₂ : ℕ → ℕ},
      (∀ v, φ.hasFree v = true → ρ₁ v = ρ₂ v) → (StdSat ρ₁ φ ↔ StdSat ρ₂ φ)
  | Formula.eq t₁ t₂, _, _, h => by
      simp only [StdSat, Formula.hasFree, Bool.or_eq_true] at h ⊢
      rw [term_eval_congr t₁ fun v hv => h v (Or.inl hv),
        term_eval_congr t₂ fun v hv => h v (Or.inr hv)]
  | Formula.bot, _, _, _ => Iff.rfl
  | Formula.imp φ ψ, _, _, h => by
      simp only [StdSat, Formula.hasFree, Bool.or_eq_true] at h ⊢
      rw [stdSat_congr φ fun v hv => h v (Or.inl hv),
        stdSat_congr ψ fun v hv => h v (Or.inr hv)]
  | Formula.all u φ, ρ₁, ρ₂, h => by
      simp only [StdSat]
      refine forall_congr' fun n => stdSat_congr φ fun v hv => ?_
      by_cases hvu : v = u
      · subst hvu; simp
      · simp only [Function.update_of_ne hvu]
        exact h v (by simp [Formula.hasFree, Ne.symm hvu, hv])

private lemma term_eval_subst (ρ : ℕ → ℕ) (v : ℕ) (s : Term) :
    ∀ t : Term, (Term.subst v s t).eval ρ = t.eval (Function.update ρ v (s.eval ρ))
  | Term.var u => by
      simp only [Term.subst]
      by_cases huv : u = v
      · subst huv; simp [Term.eval]
      · simp [Term.eval, huv]
  | Term.zero => rfl
  | Term.succ t => congr_arg (· + 1) (term_eval_subst ρ v s t)
  | Term.add t₁ t₂ => by
      simp [Term.subst, Term.eval, term_eval_subst ρ v s t₁, term_eval_subst ρ v s t₂]
  | Term.mul t₁ t₂ => by
      simp [Term.subst, Term.eval, term_eval_subst ρ v s t₁, term_eval_subst ρ v s t₂]

private lemma term_subst_not_hasVar (v : ℕ) (s : Term) :
    ∀ t : Term, t.hasVar v = false → Term.subst v s t = t
  | Term.var u, h => by
      have huv : u ≠ v := by intro he; subst he; simp [Term.hasVar] at h
      simp [Term.subst, huv]
  | Term.zero, _ => rfl
  | Term.succ t, h => congr_arg Term.succ (term_subst_not_hasVar v s t h)
  | Term.add t₁ t₂, h => by
      simp only [Term.hasVar, Bool.or_eq_false_iff] at h
      exact congr_arg₂ Term.add (term_subst_not_hasVar v s t₁ h.1)
        (term_subst_not_hasVar v s t₂ h.2)
  | Term.mul t₁ t₂, h => by
      simp only [Term.hasVar, Bool.or_eq_false_iff] at h
      exact congr_arg₂ Term.mul (term_subst_not_hasVar v s t₁ h.1)
        (term_subst_not_hasVar v s t₂ h.2)

private lemma form_subst_not_free (v : ℕ) (s : Term) :
    ∀ φ : Formula, φ.hasFree v = false → Formula.subst v s φ = φ
  | Formula.eq t₁ t₂, h => by
      simp only [Formula.hasFree, Bool.or_eq_false_iff] at h
      exact congr_arg₂ Formula.eq (term_subst_not_hasVar v s t₁ h.1)
        (term_subst_not_hasVar v s t₂ h.2)
  | Formula.bot, _ => rfl
  | Formula.imp φ ψ, h => by
      simp only [Formula.hasFree, Bool.or_eq_false_iff] at h
      exact congr_arg₂ Formula.imp (form_subst_not_free v s φ h.1)
        (form_subst_not_free v s ψ h.2)
  | Formula.all u φ, h => by
      simp only [Formula.subst]
      by_cases huv : u = v
      · simp [huv]
      · have hf : φ.hasFree v = false := by simpa [Formula.hasFree, huv] using h
        simp [huv, form_subst_not_free v s φ hf]

private lemma stdSat_subst :
    ∀ (φ : Formula) (ρ : ℕ → ℕ) (v : ℕ) (s : Term),
      Term.freeFor v s φ = true →
      (StdSat ρ (Formula.subst v s φ) ↔ StdSat (Function.update ρ v (s.eval ρ)) φ)
  | Formula.eq t₁ t₂, ρ, v, s, _ => by
      simp [Formula.subst, StdSat, term_eval_subst]
  | Formula.bot, _, _, _, _ => Iff.rfl
  | Formula.imp φ ψ, ρ, v, s, hf => by
      simp only [Term.freeFor, Bool.and_eq_true] at hf
      simp [Formula.subst, StdSat, stdSat_subst φ ρ v s hf.1, stdSat_subst ψ ρ v s hf.2]
  | Formula.all u φ, ρ, v, s, hf => by
      by_cases huv : u = v
      · subst huv
        simp only [Formula.subst, ↓reduceIte, StdSat]
        exact forall_congr' fun n => by rw [Function.update_idem]
      · by_cases hfv : φ.hasFree v = true
        · have hf' : s.hasVar u = false ∧ Term.freeFor v s φ = true := by
            simpa [Term.freeFor, huv, hfv] using hf
          simp only [Formula.subst, huv, ↓reduceIte, StdSat]
          refine forall_congr' fun n => ?_
          have hse : s.eval (Function.update ρ u n) = s.eval ρ :=
            term_eval_congr s fun w hw => by
              have hwu : w ≠ u := by intro he; subst he; rw [hf'.1] at hw; cases hw
              simp [hwu]
          rw [stdSat_subst φ (Function.update ρ u n) v s hf'.2, hse,
            Function.update_comm (Ne.symm huv)]
        · have hff : φ.hasFree v = false := Bool.eq_false_iff.mpr hfv
          rw [form_subst_not_free v s (Formula.all u φ) (by simp [Formula.hasFree, hff])]
          exact (stdSat_congr (Formula.all u φ) fun w hw => by
            have hwv : w ≠ v := by
              intro he; subst he; simp [Formula.hasFree, hff] at hw
            simp [hwv]).symm

private lemma hasFree_subst_numeral (v n : ℕ) :
    ∀ (φ : Formula) (u : ℕ),
      (Formula.subst v (numeral n) φ).hasFree u = (!(u == v) && φ.hasFree u)
  | Formula.eq t₁ t₂, u => by
      have ht : ∀ t : Term, (Term.subst v (numeral n) t).hasVar u = (!(u == v) && t.hasVar u) := by
        intro t; induction t with
        | var w =>
            by_cases hwv : w = v
            · subst hwv
              by_cases huw : u = w
              · subst huw; simp [Term.subst, numeral_hasVar]
              · simp [Term.subst, numeral_hasVar, Term.hasVar, huw, Ne.symm huw]
            · by_cases huw : u = w
              · subst huw; simp [Term.subst, Term.hasVar, hwv]
              · simp [Term.subst, Term.hasVar, hwv, Ne.symm huw]
        | zero => simp [Term.subst, Term.hasVar]
        | succ t ih => exact ih
        | add a b iha ihb => simp [Term.subst, Term.hasVar, iha, ihb, Bool.and_or_distrib_left]
        | mul a b iha ihb => simp [Term.subst, Term.hasVar, iha, ihb, Bool.and_or_distrib_left]
      simp [Formula.subst, Formula.hasFree, ht, Bool.and_or_distrib_left]
  | Formula.bot, _ => by simp [Formula.subst, Formula.hasFree]
  | Formula.imp φ ψ, u => by
      simp [Formula.subst, Formula.hasFree, hasFree_subst_numeral v n φ u,
        hasFree_subst_numeral v n ψ u, Bool.and_or_distrib_left]
  | Formula.all w φ, u => by
      by_cases hwv : w = v
      · subst hwv
        by_cases huw : u = w <;> simp [Formula.subst, Formula.hasFree, huw]
      · simp only [Formula.subst, hwv, ↓reduceIte, Formula.hasFree,
          hasFree_subst_numeral v n φ u]
        cases (w == u) <;> cases (u == v) <;> rfl

private lemma stdSat_neg (ρ : ℕ → ℕ) (φ : Formula) : StdSat ρ φ.neg ↔ ¬ StdSat ρ φ := Iff.rfl

private lemma stdSat_or (ρ : ℕ → ℕ) (φ ψ : Formula) :
    StdSat ρ (Formula.or φ ψ) ↔ StdSat ρ φ ∨ StdSat ρ ψ := by
  change (¬ StdSat ρ φ → StdSat ρ ψ) ↔ _; tauto

private lemma stdSat_and (ρ : ℕ → ℕ) (φ ψ : Formula) :
    StdSat ρ (Formula.and φ ψ) ↔ StdSat ρ φ ∧ StdSat ρ ψ := by
  change ¬ (StdSat ρ φ → ¬ StdSat ρ ψ) ↔ _; tauto

private lemma stdSat_ex (ρ : ℕ → ℕ) (v : ℕ) (φ : Formula) :
    StdSat ρ (Formula.ex v φ) ↔ ∃ n : ℕ, StdSat (Function.update ρ v n) φ := by
  change ¬ (∀ n : ℕ, ¬ StdSat (Function.update ρ v n) φ) ↔ _
  simp

private lemma stdSat_termLt (ρ : ℕ → ℕ) (s t : Term) (w : ℕ)
    (hs : s.hasVar w = false) (ht : t.hasVar w = false) :
    StdSat ρ (termLt s t w) ↔ s.eval ρ < t.eval ρ := by
  rw [termLt, stdSat_ex]
  have h1 : ∀ k, (Term.add (Term.succ s) (Term.var w)).eval (Function.update ρ w k) =
      s.eval ρ + 1 + k := fun k => by
    simp only [Term.eval, Function.update_self]
    rw [term_eval_congr s fun u hu => Function.update_of_ne
      (by intro he; subst he; rw [hs] at hu; cases hu) k ρ]
  have h2 : ∀ k, t.eval (Function.update ρ w k) = t.eval ρ := fun k =>
    term_eval_congr t fun u hu => Function.update_of_ne
      (by intro he; subst he; rw [ht] at hu; cases hu) k ρ
  simp only [StdSat, h1, h2]
  exact ⟨fun ⟨k, hk⟩ => by omega, fun hlt => ⟨t.eval ρ - (s.eval ρ + 1), by omega⟩⟩

private lemma stdSat_bddAll (ρ : ℕ → ℕ) (v : ℕ) (t : Term) (w : ℕ) (φ : Formula)
    (htv : t.hasVar v = false) (hwv : w ≠ v) (htw : t.hasVar w = false) :
    StdSat ρ (Formula.bddAll v t w φ) ↔
      ∀ n < t.eval ρ, StdSat (Function.update ρ v n) φ := by
  simp only [Formula.bddAll, StdSat]
  refine forall_congr' fun n => ?_
  have hlt := stdSat_termLt (Function.update ρ v n) (Term.var v) t w
    (by simp [Term.hasVar, Ne.symm hwv]) htw
  have hte : t.eval (Function.update ρ v n) = t.eval ρ :=
    term_eval_congr t fun u hu => Function.update_of_ne
      (by intro he; subst he; rw [htv] at hu; cases hu) n ρ
  simp only [hlt, Term.eval, Function.update_self, hte]

private lemma stdSat_bddEx (ρ : ℕ → ℕ) (v : ℕ) (t : Term) (w : ℕ) (φ : Formula)
    (htv : t.hasVar v = false) (hwv : w ≠ v) (htw : t.hasVar w = false) :
    StdSat ρ (Formula.bddEx v t w φ) ↔
      ∃ n < t.eval ρ, StdSat (Function.update ρ v n) φ := by
  rw [Formula.bddEx, stdSat_ex]
  refine exists_congr fun n => ?_
  rw [stdSat_and, stdSat_termLt _ _ _ _ (by simp [Term.hasVar, Ne.symm hwv]) htw]
  have hte : t.eval (Function.update ρ v n) = t.eval ρ :=
    term_eval_congr t fun u hu => Function.update_of_ne
      (by intro he; subst he; rw [htv] at hu; cases hu) n ρ
  simp only [Term.eval, Function.update_self, hte]

/-! Soundness of `Proves` and Robinson's `Q` (for non-vacuity and helper checks). -/

private lemma logicalAxiom_sound : ∀ {φ : Formula}, LogicalAxiom φ → ∀ ρ, StdSat ρ φ
  | _, LogicalAxiom.gen v h, ρ => fun n => logicalAxiom_sound h (Function.update ρ v n)
  | _, LogicalAxiom.base b, ρ => by
      cases b with
      | propK => exact fun h1 _ => h1
      | propS => exact fun h1 h2 h3 => h1 h3 (h2 h3)
      | propDN => exact not_not.mp
      | allElim v t φ hf => exact fun h => (stdSat_subst φ ρ v t hf).mpr (h (t.eval ρ))
      | allDist => exact fun h1 h2 n => h1 n (h2 n)
      | allIntro v φ hnf =>
          exact fun h n => (stdSat_congr φ fun u hu => by
            have huv : u ≠ v := by intro he; subst he; rw [hnf] at hu; cases hu
            simp [huv]).mpr h
      | eqRefl => exact rfl
      | eqSubst v s t φ hfs hft =>
          intro heq hs
          rw [stdSat_subst φ ρ v t hft, ← heq]
          exact (stdSat_subst φ ρ v s hfs).mp hs

private lemma proves_sound {T : Set Formula} (hT : ∀ α ∈ T, ∀ ρ, StdSat ρ α) :
    ∀ {φ : Formula}, Proves T φ → ∀ ρ, StdSat ρ φ
  | _, Proves.logAx h, ρ => logicalAxiom_sound h ρ
  | _, Proves.hyp h, ρ => hT _ h ρ
  | _, Proves.mp h1 h2, ρ => proves_sound hT h1 ρ (proves_sound hT h2 ρ)

private lemma robinsonQ_sound : ∀ α ∈ RobinsonQ, ∀ ρ, StdSat ρ α := by
  intro α hα ρ
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro n h; simp [StdSat, Term.eval] at h
  · intro m n h; simp [StdSat, Term.eval] at h ⊢; exact h
  · intro n; rw [stdSat_or]
    cases n with
    | zero => exact Or.inl rfl
    | succ k => right; rw [stdSat_ex]; exact ⟨k, by simp [StdSat, Term.eval]⟩
  · intro n; simp [StdSat, Term.eval]
  · intro m n; simp [StdSat, Term.eval, Nat.add_assoc]
  · intro n; simp [StdSat, Term.eval]
  · intro m n; simp [StdSat, Term.eval, Nat.mul_succ]

/-! Hilbert-calculus combinators and Deduction Theorem. -/

private lemma proves_mono {S T : Set Formula} (h : S ⊆ T) :
    ∀ {φ : Formula}, Proves S φ → Proves T φ
  | _, Proves.logAx ha => Proves.logAx ha
  | _, Proves.hyp hh => Proves.hyp (h hh)
  | _, Proves.mp h1 h2 => Proves.mp (proves_mono h h1) (proves_mono h h2)

private lemma pBase {T : Set Formula} {φ : Formula} (h : BaseLogicalAxiom φ) : Proves T φ :=
  Proves.logAx (LogicalAxiom.base h)

private lemma pId (T : Set Formula) (φ : Formula) : Proves T (Formula.imp φ φ) :=
  Proves.mp
    (Proves.mp (pBase (BaseLogicalAxiom.propS φ (Formula.imp φ φ) φ))
      (pBase (BaseLogicalAxiom.propK φ (Formula.imp φ φ))))
    (pBase (BaseLogicalAxiom.propK φ φ))

private lemma pDed {T : Set Formula} {α β : Formula} (h : Proves (insert α T) β) :
    Proves T (Formula.imp α β) := by
  induction h with
  | logAx ha => exact Proves.mp (pBase (BaseLogicalAxiom.propK _ α)) (Proves.logAx ha)
  | hyp hh =>
      rcases Set.mem_insert_iff.mp hh with rfl | ht
      · exact pId T _
      · exact Proves.mp (pBase (BaseLogicalAxiom.propK _ α)) (Proves.hyp ht)
  | mp _ _ ih1 ih2 =>
      exact Proves.mp (Proves.mp (pBase (BaseLogicalAxiom.propS α _ _)) ih1) ih2

private lemma pExfalso {T : Set Formula} (φ : Formula) (h : Proves T Formula.bot) :
    Proves T φ :=
  Proves.mp (pBase (BaseLogicalAxiom.propDN φ))
    (Proves.mp (pBase (BaseLogicalAxiom.propK Formula.bot φ.neg)) h)

private lemma pDNE {T : Set Formula} {φ : Formula} (h : Proves T φ.neg.neg) : Proves T φ :=
  Proves.mp (pBase (BaseLogicalAxiom.propDN φ)) h

private lemma pDNI {T : Set Formula} {φ : Formula} (h : Proves T φ) : Proves T φ.neg.neg :=
  pDed (Proves.mp (Proves.hyp (Set.mem_insert _ _)) (proves_mono (Set.subset_insert _ _) h))

private lemma pAllElim1 {T : Set Formula} {v : ℕ} {φ : Formula} (t : Term)
    (hf : Term.freeFor v t φ = true) (h : Proves T (Formula.all v φ)) :
    Proves T (Formula.subst v t φ) :=
  Proves.mp (pBase (BaseLogicalAxiom.allElim v t φ hf)) h

private lemma pEqRefl (T : Set Formula) (t : Term) : Proves T (Formula.eq t t) :=
  pBase (BaseLogicalAxiom.eqRefl t)

private lemma pEqSymm {T : Set Formula} {s t : Term} (h : Proves T (Formula.eq s t)) :
    Proves T (Formula.eq t s) := by
  let w := 0
  -- Choose a variable not in `s`!
  have hex : ∃ v : ℕ, s.hasVar v = false := by
    suffices ∀ r : Term, ∃ B : ℕ, ∀ v ≥ B, r.hasVar v = false by
      obtain ⟨B, hB⟩ := this s; exact ⟨B, hB B le_rfl⟩
    intro r; induction r with
    | var u => exact ⟨u + 1, fun v hv => by simp [Term.hasVar]; omega⟩
    | zero => exact ⟨0, fun _ _ => rfl⟩
    | succ r ih => exact ih
    | add a b iha ihb =>
        rcases iha with ⟨B1, h1⟩; rcases ihb with ⟨B2, h2⟩
        exact ⟨max B1 B2, fun v hv => by
          simp [Term.hasVar, h1 v (le_trans (le_max_left _ _) hv),
            h2 v (le_trans (le_max_right _ _) hv)]⟩
    | mul a b iha ihb =>
        rcases iha with ⟨B1, h1⟩; rcases ihb with ⟨B2, h2⟩
        exact ⟨max B1 B2, fun v hv => by
          simp [Term.hasVar, h1 v (le_trans (le_max_left _ _) hv),
            h2 v (le_trans (le_max_right _ _) hv)]⟩
  let _ := w
  obtain ⟨v, hv⟩ := hex
  let φ := Formula.eq (Term.var v) s
  have hax := pBase (T := T) (BaseLogicalAxiom.eqSubst v s t φ rfl rfl)
  have hss : Formula.subst v s φ = Formula.eq s s := by
    simp [φ, Formula.subst, Term.subst, term_subst_not_hasVar v s s hv]
  have hst : Formula.subst v t φ = Formula.eq t s := by
    simp [φ, Formula.subst, Term.subst, term_subst_not_hasVar v t s hv]
  rw [hss, hst] at hax
  exact Proves.mp (Proves.mp hax h) (pEqRefl T s)

private lemma freshVarTerm : ∀ r : Term, ∃ B : ℕ, ∀ v ≥ B, r.hasVar v = false
  | Term.var u => ⟨u + 1, fun v hv => by simp [Term.hasVar]; omega⟩
  | Term.zero => ⟨0, fun _ _ => rfl⟩
  | Term.succ r => freshVarTerm r
  | Term.add a b =>
      let ⟨B1, h1⟩ := freshVarTerm a
      let ⟨B2, h2⟩ := freshVarTerm b
      ⟨max B1 B2, fun v hv => by
        simp [Term.hasVar, h1 v (le_trans (le_max_left _ _) hv),
          h2 v (le_trans (le_max_right _ _) hv)]⟩
  | Term.mul a b =>
      let ⟨B1, h1⟩ := freshVarTerm a
      let ⟨B2, h2⟩ := freshVarTerm b
      ⟨max B1 B2, fun v hv => by
        simp [Term.hasVar, h1 v (le_trans (le_max_left _ _) hv),
          h2 v (le_trans (le_max_right _ _) hv)]⟩

private lemma pEqTrans {T : Set Formula} {r s t : Term}
    (h1 : Proves T (Formula.eq r s)) (h2 : Proves T (Formula.eq s t)) :
    Proves T (Formula.eq r t) := by
  obtain ⟨v, hv⟩ := freshVarTerm r
  let φ := Formula.eq r (Term.var v)
  have hax := pBase (T := T) (BaseLogicalAxiom.eqSubst v s t φ rfl rfl)
  simp only [φ, Formula.subst, Term.subst, ↓reduceIte,
    term_subst_not_hasVar v s r (hv v le_rfl),
    term_subst_not_hasVar v t r (hv v le_rfl)] at hax
  exact Proves.mp (Proves.mp hax h2) h1

private lemma pCongrSucc {T : Set Formula} {s t : Term} (h : Proves T (Formula.eq s t)) :
    Proves T (Formula.eq (Term.succ s) (Term.succ t)) := by
  obtain ⟨v, hv⟩ := freshVarTerm s
  let φ := Formula.eq (Term.succ s) (Term.succ (Term.var v))
  have hax := pBase (T := T) (BaseLogicalAxiom.eqSubst v s t φ rfl rfl)
  simp only [φ, Formula.subst, Term.subst, ↓reduceIte,
    term_subst_not_hasVar v s s (hv v le_rfl),
    term_subst_not_hasVar v t s (hv v le_rfl)] at hax
  exact Proves.mp (Proves.mp hax h) (pEqRefl T _)

private lemma pCongrAdd {T : Set Formula} {a1 a2 b1 b2 : Term}
    (ha : Proves T (Formula.eq a1 a2)) (hb : Proves T (Formula.eq b1 b2)) :
    Proves T (Formula.eq (Term.add a1 b1) (Term.add a2 b2)) := by
  obtain ⟨B1, h1⟩ := freshVarTerm a1
  obtain ⟨B2, h2⟩ := freshVarTerm b1
  obtain ⟨B3, h3⟩ := freshVarTerm a2
  let v := max B1 (max B2 B3)
  have hv1 : a1.hasVar v = false := h1 v (le_max_left _ _)
  have hv2 : b1.hasVar v = false := h2 v (le_trans (le_max_left _ _) (le_max_right _ _))
  have hv3 : a2.hasVar v = false := h3 v (le_trans (le_max_right _ _) (le_max_right _ _))
  let φ1 := Formula.eq (Term.add a1 b1) (Term.add (Term.var v) b1)
  have hax1 := pBase (T := T) (BaseLogicalAxiom.eqSubst v a1 a2 φ1 rfl rfl)
  simp only [φ1, Formula.subst, Term.subst, ↓reduceIte,
    term_subst_not_hasVar v a1 a1 hv1, term_subst_not_hasVar v a2 a1 hv1,
    term_subst_not_hasVar v a1 b1 hv2, term_subst_not_hasVar v a2 b1 hv2] at hax1
  have step1 := Proves.mp (Proves.mp hax1 ha) (pEqRefl T _)
  let φ2 := Formula.eq (Term.add a2 b1) (Term.add a2 (Term.var v))
  have hax2 := pBase (T := T) (BaseLogicalAxiom.eqSubst v b1 b2 φ2 rfl rfl)
  simp only [φ2, Formula.subst, Term.subst, ↓reduceIte,
    term_subst_not_hasVar v b1 a2 hv3, term_subst_not_hasVar v b2 a2 hv3,
    term_subst_not_hasVar v b1 b1 hv2, term_subst_not_hasVar v b2 b1 hv2] at hax2
  exact pEqTrans step1 (Proves.mp (Proves.mp hax2 hb) (pEqRefl T _))

private lemma pCongrMul {T : Set Formula} {a1 a2 b1 b2 : Term}
    (ha : Proves T (Formula.eq a1 a2)) (hb : Proves T (Formula.eq b1 b2)) :
    Proves T (Formula.eq (Term.mul a1 b1) (Term.mul a2 b2)) := by
  obtain ⟨B1, h1⟩ := freshVarTerm a1
  obtain ⟨B2, h2⟩ := freshVarTerm b1
  obtain ⟨B3, h3⟩ := freshVarTerm a2
  let v := max B1 (max B2 B3)
  have hv1 : a1.hasVar v = false := h1 v (le_max_left _ _)
  have hv2 : b1.hasVar v = false := h2 v (le_trans (le_max_left _ _) (le_max_right _ _))
  have hv3 : a2.hasVar v = false := h3 v (le_trans (le_max_right _ _) (le_max_right _ _))
  let φ1 := Formula.eq (Term.mul a1 b1) (Term.mul (Term.var v) b1)
  have hax1 := pBase (T := T) (BaseLogicalAxiom.eqSubst v a1 a2 φ1 rfl rfl)
  simp only [φ1, Formula.subst, Term.subst, ↓reduceIte,
    term_subst_not_hasVar v a1 a1 hv1, term_subst_not_hasVar v a2 a1 hv1,
    term_subst_not_hasVar v a1 b1 hv2, term_subst_not_hasVar v a2 b1 hv2] at hax1
  have step1 := Proves.mp (Proves.mp hax1 ha) (pEqRefl T _)
  let φ2 := Formula.eq (Term.mul a2 b1) (Term.mul a2 (Term.var v))
  have hax2 := pBase (T := T) (BaseLogicalAxiom.eqSubst v b1 b2 φ2 rfl rfl)
  simp only [φ2, Formula.subst, Term.subst, ↓reduceIte,
    term_subst_not_hasVar v b1 a2 hv3, term_subst_not_hasVar v b2 a2 hv3,
    term_subst_not_hasVar v b1 b1 hv2, term_subst_not_hasVar v b2 b1 hv2] at hax2
  exact pEqTrans step1 (Proves.mp (Proves.mp hax2 hb) (pEqRefl T _))

/-! Evaluation of closed terms and atomic sentences in Robinson's `Q`. -/

private lemma q_numeral_add (m n : ℕ) :
    Proves RobinsonQ (Formula.eq (Term.add (numeral m) (numeral n)) (numeral (m + n))) := by
  induction n with
  | zero =>
      have h4 : Proves RobinsonQ
          (Formula.all 0 (Formula.eq (Term.add (Term.var 0) Term.zero) (Term.var 0))) :=
        Proves.hyp (by simp [RobinsonQ])
      simpa [Formula.subst, Term.subst, numeral] using
        pAllElim1 (numeral m) (numeral_freeFor 0 m _) h4
  | succ n ih =>
      have h5 : Proves RobinsonQ (Formula.all 0 (Formula.all 1
          (Formula.eq (Term.add (Term.var 0) (Term.succ (Term.var 1)))
            (Term.succ (Term.add (Term.var 0) (Term.var 1)))))) :=
        Proves.hyp (by simp [RobinsonQ])
      have h5a := pAllElim1 (numeral m) (numeral_freeFor 0 m _) h5
      simp only [Formula.subst, reduceCtorEq, ↓reduceIte, Term.subst] at h5a
      have h5b := pAllElim1 (numeral n) (numeral_freeFor 1 n _) h5a
      simp only [Formula.subst, Term.subst, ↓reduceIte,
        term_subst_not_hasVar 1 (numeral n) (numeral m) (numeral_hasVar m 1)] at h5b
      exact pEqTrans h5b (pCongrSucc ih)

private lemma q_numeral_mul (m n : ℕ) :
    Proves RobinsonQ (Formula.eq (Term.mul (numeral m) (numeral n)) (numeral (m * n))) := by
  induction n with
  | zero =>
      have h6 : Proves RobinsonQ
          (Formula.all 0 (Formula.eq (Term.mul (Term.var 0) Term.zero) Term.zero)) :=
        Proves.hyp (by simp [RobinsonQ])
      simpa [Formula.subst, Term.subst, numeral] using
        pAllElim1 (numeral m) (numeral_freeFor 0 m _) h6
  | succ n ih =>
      have h7 : Proves RobinsonQ (Formula.all 0 (Formula.all 1
          (Formula.eq (Term.mul (Term.var 0) (Term.succ (Term.var 1)))
            (Term.add (Term.mul (Term.var 0) (Term.var 1)) (Term.var 0))))) :=
        Proves.hyp (by simp [RobinsonQ])
      have h7a := pAllElim1 (numeral m) (numeral_freeFor 0 m _) h7
      simp only [Formula.subst, reduceCtorEq, ↓reduceIte, Term.subst] at h7a
      have h7b := pAllElim1 (numeral n) (numeral_freeFor 1 n _) h7a
      simp only [Formula.subst, Term.subst, ↓reduceIte,
        term_subst_not_hasVar 1 (numeral n) (numeral m) (numeral_hasVar m 1)] at h7b
      exact pEqTrans h7b (pEqTrans (pCongrAdd ih (pEqRefl _ _)) (q_numeral_add (m * n) m))

private lemma q_numeral_ne :
    ∀ {m n : ℕ}, m ≠ n → Proves RobinsonQ (Formula.eq (numeral m) (numeral n)).neg
  | 0, 0, h => absurd rfl h
  | m + 1, 0, _ => by
      have h1 : Proves RobinsonQ
          (Formula.all 0 (Formula.eq (Term.succ (Term.var 0)) Term.zero).neg) :=
        Proves.hyp (by simp [RobinsonQ])
      simpa [Formula.neg, Formula.subst, Term.subst, numeral] using
        pAllElim1 (numeral m) (numeral_freeFor 0 m _) h1
  | 0, n + 1, _ =>
      pDed (Proves.mp (proves_mono (Set.subset_insert _ _) (q_numeral_ne (Nat.succ_ne_zero n)))
        (pEqSymm (Proves.hyp (Set.mem_insert _ _))))
  | m + 1, n + 1, h => by
      have h2 : Proves RobinsonQ (Formula.all 0 (Formula.all 1
          (Formula.imp (Formula.eq (Term.succ (Term.var 0)) (Term.succ (Term.var 1)))
            (Formula.eq (Term.var 0) (Term.var 1))))) :=
        Proves.hyp (by simp [RobinsonQ])
      have h2a := pAllElim1 (numeral m) (numeral_freeFor 0 m _) h2
      simp only [Formula.subst, reduceCtorEq, ↓reduceIte, Term.subst] at h2a
      have h2b := pAllElim1 (numeral n) (numeral_freeFor 1 n _) h2a
      simp only [Formula.subst, Term.subst, ↓reduceIte,
        term_subst_not_hasVar 1 (numeral n) (numeral m) (numeral_hasVar m 1)] at h2b
      have ih := q_numeral_ne (m := m) (n := n) (by omega)
      exact pDed (Proves.mp (proves_mono (Set.subset_insert _ _) ih)
        (Proves.mp (proves_mono (Set.subset_insert _ _) h2b)
          (Proves.hyp (Set.mem_insert _ _))))

private def closeTermB (ρ : ℕ → ℕ) (bs : List ℕ) : Term → Term
  | Term.var v => if v ∈ bs then Term.var v else numeral (ρ v)
  | Term.zero => Term.zero
  | Term.succ t => Term.succ (closeTermB ρ bs t)
  | Term.add t₁ t₂ => Term.add (closeTermB ρ bs t₁) (closeTermB ρ bs t₂)
  | Term.mul t₁ t₂ => Term.mul (closeTermB ρ bs t₁) (closeTermB ρ bs t₂)

private def closeFormB (ρ : ℕ → ℕ) (bs : List ℕ) : Formula → Formula
  | Formula.eq t₁ t₂ => Formula.eq (closeTermB ρ bs t₁) (closeTermB ρ bs t₂)
  | Formula.bot => Formula.bot
  | Formula.imp φ ψ => Formula.imp (closeFormB ρ bs φ) (closeFormB ρ bs ψ)
  | Formula.all v φ => Formula.all v (closeFormB ρ (v :: bs) φ)

private lemma closeTermB_hasVar (ρ : ℕ → ℕ) (bs : List ℕ) (u : ℕ) :
    ∀ t : Term, (closeTermB ρ bs t).hasVar u = (if u ∈ bs then t.hasVar u else false)
  | Term.var v => by
      by_cases hvb : v ∈ bs <;> by_cases huv : u = v <;>
        simp [closeTermB, Term.hasVar, hvb, huv, Ne.symm, numeral_hasVar]
  | Term.zero => by simp [closeTermB, Term.hasVar]
  | Term.succ t => closeTermB_hasVar ρ bs u t
  | Term.add a b => by
      simp only [closeTermB, Term.hasVar, closeTermB_hasVar ρ bs u a,
        closeTermB_hasVar ρ bs u b]
      split_ifs <;> rfl
  | Term.mul a b => by
      simp only [closeTermB, Term.hasVar, closeTermB_hasVar ρ bs u a,
        closeTermB_hasVar ρ bs u b]
      split_ifs <;> rfl

private lemma closeFormB_hasFree (ρ : ℕ → ℕ) :
    ∀ (φ : Formula) (bs : List ℕ) (u : ℕ),
      (closeFormB ρ bs φ).hasFree u = (if u ∈ bs then φ.hasFree u else false)
  | Formula.eq t₁ t₂, bs, u => by
      simp only [closeFormB, Formula.hasFree, closeTermB_hasVar]
      split_ifs <;> rfl
  | Formula.bot, _, _ => by simp [closeFormB, Formula.hasFree]
  | Formula.imp φ ψ, bs, u => by
      simp only [closeFormB, Formula.hasFree, closeFormB_hasFree ρ φ bs u,
        closeFormB_hasFree ρ ψ bs u]
      split_ifs <;> rfl
  | Formula.all v φ, bs, u => by
      simp only [closeFormB, Formula.hasFree, closeFormB_hasFree ρ φ (v :: bs) u,
        List.mem_cons]
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv, beq_false_of_ne (Ne.symm huv)]

private lemma closeTermB_subst (ρ : ℕ → ℕ) (v n : ℕ) :
    ∀ (bs : List ℕ) (t : Term), v ∉ bs →
      Term.subst v (numeral n) (closeTermB ρ (v :: bs) t) =
        closeTermB (Function.update ρ v n) bs t
  | bs, Term.var u, hvb => by
      by_cases huv : u = v
      · subst huv; simp [closeTermB, Term.subst, hvb]
      · by_cases hub : u ∈ bs <;>
          simp [closeTermB, Term.subst, huv, hub,
            term_subst_not_hasVar v (numeral n) _ (numeral_hasVar _ v)]
  | _, Term.zero, _ => rfl
  | bs, Term.succ t, hvb => congr_arg Term.succ (closeTermB_subst ρ v n bs t hvb)
  | bs, Term.add a b, hvb =>
      congr_arg₂ Term.add (closeTermB_subst ρ v n bs a hvb) (closeTermB_subst ρ v n bs b hvb)
  | bs, Term.mul a b, hvb =>
      congr_arg₂ Term.mul (closeTermB_subst ρ v n bs a hvb) (closeTermB_subst ρ v n bs b hvb)

private lemma closeTermB_dedup (ρ : ℕ → ℕ) :
    ∀ (bs₁ bs₂ : List ℕ) (t : Term), (∀ u, u ∈ bs₁ ↔ u ∈ bs₂) →
      closeTermB ρ bs₁ t = closeTermB ρ bs₂ t
  | bs₁, bs₂, Term.var u, h => by simp [closeTermB, h u]
  | _, _, Term.zero, _ => rfl
  | bs₁, bs₂, Term.succ t, h => congr_arg Term.succ (closeTermB_dedup ρ bs₁ bs₂ t h)
  | bs₁, bs₂, Term.add a b, h =>
      congr_arg₂ Term.add (closeTermB_dedup ρ bs₁ bs₂ a h) (closeTermB_dedup ρ bs₁ bs₂ b h)
  | bs₁, bs₂, Term.mul a b, h =>
      congr_arg₂ Term.mul (closeTermB_dedup ρ bs₁ bs₂ a h) (closeTermB_dedup ρ bs₁ bs₂ b h)

private lemma closeFormB_dedup (ρ : ℕ → ℕ) :
    ∀ (φ : Formula) (bs₁ bs₂ : List ℕ), (∀ u, u ∈ bs₁ ↔ u ∈ bs₂) →
      closeFormB ρ bs₁ φ = closeFormB ρ bs₂ φ
  | Formula.eq a b, bs₁, bs₂, h =>
      congr_arg₂ Formula.eq (closeTermB_dedup ρ bs₁ bs₂ a h) (closeTermB_dedup ρ bs₁ bs₂ b h)
  | Formula.bot, _, _, _ => rfl
  | Formula.imp φ ψ, bs₁, bs₂, h =>
      congr_arg₂ Formula.imp (closeFormB_dedup ρ φ bs₁ bs₂ h) (closeFormB_dedup ρ ψ bs₁ bs₂ h)
  | Formula.all v φ, bs₁, bs₂, h =>
      congr_arg (Formula.all v) (closeFormB_dedup ρ φ (v :: bs₁) (v :: bs₂)
        fun u => by simp [h u])

private lemma closeFormB_subst (ρ : ℕ → ℕ) (v n : ℕ) :
    ∀ (φ : Formula) (bs : List ℕ), v ∉ bs →
      Formula.subst v (numeral n) (closeFormB ρ (v :: bs) φ) =
        closeFormB (Function.update ρ v n) bs φ
  | Formula.eq a b, bs, hvb =>
      congr_arg₂ Formula.eq (closeTermB_subst ρ v n bs a hvb) (closeTermB_subst ρ v n bs b hvb)
  | Formula.bot, _, _ => rfl
  | Formula.imp φ ψ, bs, hvb =>
      congr_arg₂ Formula.imp (closeFormB_subst ρ v n φ bs hvb)
        (closeFormB_subst ρ v n ψ bs hvb)
  | Formula.all u φ, bs, hvb => by
      by_cases huv : u = v
      · subst huv
        simp only [closeFormB, Formula.subst, ↓reduceIte]
        have h1 : closeFormB ρ (u :: u :: bs) φ = closeFormB ρ (u :: bs) φ :=
          closeFormB_dedup ρ φ _ _ fun w => by simp
        rw [h1]; congr 1
        suffices ∀ (ψ : Formula) (cs : List ℕ), u ∈ cs →
            closeFormB ρ cs ψ = closeFormB (Function.update ρ u n) cs ψ from
          this φ (u :: bs) (List.mem_cons_self)
        intro ψ; induction ψ with
        | eq a b =>
            intro cs huc
            have ht : ∀ t : Term, closeTermB ρ cs t = closeTermB (Function.update ρ u n) cs t := by
              intro t; induction t with
              | var w =>
                  by_cases hwc : w ∈ cs
                  · simp [closeTermB, hwc]
                  · have hwu : w ≠ u := fun he => hwc (he ▸ huc)
                    simp [closeTermB, hwc, hwu]
              | zero => rfl
              | succ t ih => exact congr_arg Term.succ ih
              | add r1 r2 i1 i2 => exact congr_arg₂ Term.add i1 i2
              | mul r1 r2 i1 i2 => exact congr_arg₂ Term.mul i1 i2
            exact congr_arg₂ Formula.eq (ht a) (ht b)
        | bot => intros; rfl
        | imp α β i1 i2 => exact fun cs h => congr_arg₂ Formula.imp (i1 cs h) (i2 cs h)
        | all w α i1 =>
            exact fun cs h => congr_arg (Formula.all w) (i1 _ (List.mem_cons_of_mem w h))
      · simp only [closeFormB, Formula.subst, huv, ↓reduceIte]
        rw [closeFormB_dedup ρ φ (u :: v :: bs) (v :: u :: bs) (fun w => by simp [or_left_comm]),
          closeFormB_subst ρ v n φ (u :: bs) (by simp [Ne.symm huv, hvb])]

private lemma closeFormB_sentence (ρ : ℕ → ℕ) {φ : Formula} (h : IsSentence φ) :
    closeFormB ρ [] φ = φ := by
  suffices ∀ (ψ : Formula) (bs : List ℕ),
      (∀ u, ψ.hasFree u = true → u ∈ bs) → closeFormB ρ bs ψ = ψ from
    this φ [] fun u hu => by rw [h u] at hu; cases hu
  intro ψ; induction ψ with
  | eq a b =>
      intro bs hbs
      have ht : ∀ t : Term, (∀ u, t.hasVar u = true → u ∈ bs) → closeTermB ρ bs t = t := by
        intro t; induction t with
        | var w => intro hw; simp [closeTermB, hw w (by simp [Term.hasVar])]
        | zero => intros; rfl
        | succ t ih => exact fun hw => congr_arg Term.succ (ih hw)
        | add r1 r2 i1 i2 =>
            intro hw; simp only [Term.hasVar, Bool.or_eq_true] at hw
            exact congr_arg₂ Term.add (i1 fun u h => hw u (Or.inl h))
              (i2 fun u h => hw u (Or.inr h))
        | mul r1 r2 i1 i2 =>
            intro hw; simp only [Term.hasVar, Bool.or_eq_true] at hw
            exact congr_arg₂ Term.mul (i1 fun u h => hw u (Or.inl h))
              (i2 fun u h => hw u (Or.inr h))
      simp only [Formula.hasFree, Bool.or_eq_true] at hbs
      exact congr_arg₂ Formula.eq (ht a fun u h => hbs u (Or.inl h))
        (ht b fun u h => hbs u (Or.inr h))
  | bot => intros; rfl
  | imp α β i1 i2 =>
      intro bs hbs; simp only [Formula.hasFree, Bool.or_eq_true] at hbs
      exact congr_arg₂ Formula.imp (i1 bs fun u h => hbs u (Or.inl h))
        (i2 bs fun u h => hbs u (Or.inr h))
  | all v α i1 =>
      intro bs hbs
      refine congr_arg (Formula.all v) (i1 (v :: bs) fun u hu => ?_)
      by_cases huv : u = v
      · exact List.mem_cons.mpr (Or.inl huv)
      · exact List.mem_cons.mpr (Or.inr (hbs u (by simp [Formula.hasFree, Ne.symm huv, hu])))

private lemma q_closeTermB (ρ : ℕ → ℕ) :
    ∀ t : Term, Proves RobinsonQ (Formula.eq (closeTermB ρ [] t) (numeral (t.eval ρ)))
  | Term.var _ => pEqRefl _ _
  | Term.zero => pEqRefl _ _
  | Term.succ t => pCongrSucc (q_closeTermB ρ t)
  | Term.add a b =>
      pEqTrans (pCongrAdd (q_closeTermB ρ a) (q_closeTermB ρ b)) (q_numeral_add _ _)
  | Term.mul a b =>
      pEqTrans (pCongrMul (q_closeTermB ρ a) (q_closeTermB ρ b)) (q_numeral_mul _ _)

private lemma omegaConsistent_consistent {T : Set Formula} (hω : OmegaConsistent T) :
    ¬ Proves T Formula.bot := by
  intro hbot
  let φ := Formula.eq (Term.var 0) (Term.var 0)
  have hone : IsOneVar 0 φ.neg := fun u hu => by
    simp only [Formula.neg, Formula.hasFree, Bool.or_false, φ, Term.hasVar,
      Bool.or_self, beq_iff_eq] at hu
    exact hu.symm
  obtain ⟨n, hn⟩ := hω 0 φ.neg hone (pExfalso _ hbot)
  exact hn (pExfalso _ hbot)

/-- Isaacson's theorem: every complete `ω`-consistent extension of `RobinsonQ` coincides on all
sentences with true arithmetic `Th(ℕ)`. -/
private lemma isaacson_truth {T : Set Formula}
    (hQ : RobinsonQ ⊆ T) (hω : OmegaConsistent T)
    (hcomp : ∀ θ : Formula, IsSentence θ → Proves T θ ∨ Proves T θ.neg) :
    ∀ (φ : Formula) (ρ : ℕ → ℕ), Proves T (closeFormB ρ [] φ) ↔ StdSat ρ φ := by
  have hcons : ¬ Proves T Formula.bot := omegaConsistent_consistent hω
  have hsent : ∀ ψ ρ, IsSentence (closeFormB ρ [] ψ) := fun ψ ρ u => by
    simp [closeFormB_hasFree]
  intro φ; induction φ with
  | eq a b =>
      intro ρ
      have ha := proves_mono hQ (q_closeTermB ρ a)
      have hb := proves_mono hQ (q_closeTermB ρ b)
      simp only [closeFormB, StdSat]
      by_cases heq : a.eval ρ = b.eval ρ
      · simp only [heq, iff_true]
        exact pEqTrans (heq ▸ ha) (pEqSymm hb)
      · simp only [heq, iff_false]
        intro hab
        have hnum : Proves T (Formula.eq (numeral (a.eval ρ)) (numeral (b.eval ρ))) :=
          pEqTrans (pEqSymm ha) (pEqTrans hab hb)
        exact hcons (Proves.mp (proves_mono hQ (q_numeral_ne heq)) hnum)
  | bot =>
      intro _; simp only [closeFormB, StdSat, iff_false]; exact hcons
  | imp α β iha ihb =>
      intro ρ
      simp only [closeFormB, StdSat, ← iha ρ, ← ihb ρ]
      constructor
      · exact Proves.mp
      · intro himp
        rcases hcomp _ (hsent α ρ) with hα | hnα
        · exact Proves.mp (pBase (BaseLogicalAxiom.propK _ _)) (himp hα)
        · exact pDed (pExfalso _
            (Proves.mp (proves_mono (Set.subset_insert _ _) hnα)
              (Proves.hyp (Set.mem_insert _ _))))
  | all v α iha =>
      intro ρ
      simp only [closeFormB, StdSat]
      constructor
      · intro hall n
        have h1 := pAllElim1 (numeral n) (numeral_freeFor v n _) hall
        rw [closeFormB_subst ρ v n α [] (by simp)] at h1
        exact (iha _).mp h1
      · intro hall
        rcases hcomp _ (hsent (Formula.all v α) ρ) with hp | hnp
        · exact hp
        · exfalso
          set ψ := closeFormB ρ [v] α
          have h1v : IsOneVar v ψ.neg := fun u hu => by
            simp only [Formula.neg, Formula.hasFree, Bool.or_false, ψ,
              closeFormB_hasFree, List.mem_singleton] at hu
            by_cases huv : u = v
            · exact huv
            · simp [huv] at hu
          -- From `T ⊢ ¬ ∀ v, ψ` derive `T ⊢ ¬ ∀ v, ¬ ¬ ψ` (= `Formula.ex v ψ.neg`).
          have hdnAll : Proves T (Formula.imp (Formula.all v ψ.neg.neg) (Formula.all v ψ)) := by
            have hgen : Proves T (Formula.all v (Formula.imp ψ.neg.neg ψ)) :=
              Proves.logAx (LogicalAxiom.gen v (LogicalAxiom.base (BaseLogicalAxiom.propDN ψ)))
            exact Proves.mp (pBase (BaseLogicalAxiom.allDist v ψ.neg.neg ψ)) hgen
          have hex : Proves T (Formula.ex v ψ.neg) :=
            pDed (Proves.mp (proves_mono (Set.subset_insert _ _) hnp)
              (Proves.mp (proves_mono (Set.subset_insert _ _) hdnAll)
                (Proves.hyp (Set.mem_insert _ _))))
          obtain ⟨n, hn⟩ := hω v ψ.neg h1v hex
          apply hn
          have hpn : Proves T (closeFormB (Function.update ρ v n) [] α) := (iha _).mpr (hall n)
          rw [← closeFormB_subst ρ v n α [] (by simp)] at hpn
          exact pDNI hpn

/-! ### Section 3: Goedel's beta-function and arithmetization of `iterJump k` -/

private def gBeta (a b i : ℕ) : ℕ :=
  a % (1 + (i + 1) * b)

private lemma gBeta_coprime {b i j : ℕ} (hij : i < j) (hdvd : (j - i) ∣ b) :
    Nat.Coprime (1 + (i + 1) * b) (1 + (j + 1) * b) := by
  let g := Nat.gcd (1 + (i + 1) * b) (1 + (j + 1) * b)
  have h1 : g ∣ 1 + (i + 1) * b := Nat.gcd_dvd_left _ _
  have h2 : g ∣ 1 + (j + 1) * b := Nat.gcd_dvd_right _ _
  have hgb : Nat.Coprime g b := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.dvd_one.mp <| by
    have ha : Nat.gcd g b ∣ 1 + (i + 1) * b := dvd_trans (Nat.gcd_dvd_left g b) h1
    have hb : Nat.gcd g b ∣ (i + 1) * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right g b) (i + 1)
    rwa [Nat.dvd_add_left hb] at ha
  have heq : 1 + (j + 1) * b = (1 + (i + 1) * b) + (j - i) * b := by
    have hm : (j + 1) * b = (i + 1) * b + (j - i) * b := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  rw [heq, Nat.dvd_add_right h1] at h2
  have hgbb : g ∣ b * b := dvd_trans h2 (Nat.mul_dvd_mul_right hdvd b)
  have hgb' : g ∣ b := hgb.dvd_of_dvd_mul_left hgbb
  have hg1 : g ∣ 1 := by
    have : g ∣ Nat.gcd g b := Nat.dvd_gcd dvd_rfl hgb'
    rwa [hgb.gcd_eq_one] at this
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hg1)

private lemma gBeta_exists (len : ℕ) (g : ℕ → ℕ) :
    ∃ a b : ℕ, ∀ i < len, gBeta a b i = g i := by
  have hmax : ∃ M : ℕ, len ≤ M ∧ ∀ i < len, g i < M := by
    induction len with
    | zero => exact ⟨1, by omega, fun _ h => by omega⟩
    | succ l ih =>
        obtain ⟨M, h1, h2⟩ := ih
        refine ⟨max (M + 1) (g l + 1), by omega, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
        · exact lt_of_lt_of_le (h2 i hl) (by omega)
        · omega
  obtain ⟨M, hlenM, hgM⟩ := hmax
  let b : ℕ := Nat.factorial M
  have hbpos : 0 < b := Nat.factorial_pos M
  have hmod : ∀ i < len, g i < 1 + (i + 1) * b := fun i hi => by
    have hMle : M ≤ b := Nat.self_le_factorial M
    have h1b : b ≤ (i + 1) * b := Nat.le_mul_of_pos_left b (by omega)
    have := hgM i hi; omega
  have hcop : ∀ i j, i < len → j < len → i ≠ j →
      Nat.Coprime (1 + (i + 1) * b) (1 + (j + 1) * b) := by
    intro i j hi hj hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact gBeta_coprime hlt (Nat.dvd_factorial (by omega) (by omega))
    · exact (gBeta_coprime hgt (Nat.dvd_factorial (by omega) (by omega))).symm
  -- CRT induction on `r ≤ len`
  have hcrt : ∀ r ≤ len, ∃ a : ℕ, ∀ i < r, a ≡ g i [MOD 1 + (i + 1) * b] := by
    intro r hr; induction r with
    | zero => exact ⟨0, fun _ h => by omega⟩
    | succ r ihr =>
        obtain ⟨a0, ha0⟩ := ihr (by omega)
        let P : ℕ := (List.range r).foldr (fun i acc => (1 + (i + 1) * b) * acc) 1
        have hPcop : Nat.Coprime P (1 + (r + 1) * b) := by
          have : ∀ l : List ℕ, (∀ i ∈ l, i < r) →
              Nat.Coprime (l.foldr (fun i acc => (1 + (i + 1) * b) * acc) 1)
                (1 + (r + 1) * b) := by
            intro l; induction l with
            | nil => intros; exact Nat.coprime_one_left _
            | cons i l ihl =>
                intro hl
                have hi : i < r := hl i List.mem_cons_self
                exact (hcop i r (by omega) (by omega) (by omega)).mul_left
                  (ihl fun j hj => hl j (List.mem_cons_of_mem i hj))
          exact this (List.range r) fun i hi => List.mem_range.mp hi
        have hPdvd : ∀ i < r, (1 + (i + 1) * b) ∣ P := by
          intro i hi
          have : ∀ l : List ℕ, i ∈ l →
              (1 + (i + 1) * b) ∣ l.foldr (fun j acc => (1 + (j + 1) * b) * acc) 1 := by
            intro l; induction l with
            | nil => intro h; cases h
            | cons j l ihl =>
                intro h; rcases List.mem_cons.mp h with rfl | hm
                · exact dvd_mul_right _ _
                · exact dvd_mul_of_dvd_right (ihl hm) _
          exact this (List.range r) (List.mem_range.mpr hi)
        let cr := Nat.chineseRemainder hPcop a0 (g r)
        refine ⟨cr.val, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (cr.property.1.of_dvd (hPdvd i hlt)).trans (ha0 i hlt)
        · exact cr.property.2
  obtain ⟨a, ha⟩ := hcrt len le_rfl
  refine ⟨a, b, fun i hi => ?_⟩
  change a % (1 + (i + 1) * b) = g i
  rw [(ha i hi), Nat.mod_eq_of_lt (hmod i hi)]

/-- Semantic definability of a predicate on assignments `(ℕ → ℕ) → Prop` by a single arithmetic
formula `φ` with free variables in `Finset.range k`. -/
private def ArithDef (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ φ : Formula, ∀ ρ : ℕ → ℕ, StdSat ρ φ ↔ P ρ

/-- Arithmetic expressions `ℕ → ℕ` on assignments whose value equals a `Term`. -/
private def adTerm (t : Term) : (ℕ → ℕ) → ℕ := fun ρ => t.eval ρ

private lemma ad_eq (s t : Term) : ArithDef (fun ρ => s.eval ρ = t.eval ρ) :=
  ⟨Formula.eq s t, fun _ => Iff.rfl⟩

private lemma ad_false : ArithDef (fun _ => False) :=
  ⟨Formula.bot, fun _ => Iff.rfl⟩

private lemma ad_not {P : (ℕ → ℕ) → Prop} (hP : ArithDef P) :
    ArithDef (fun ρ => ¬ P ρ) := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨φ.neg, fun ρ => not_congr (hφ ρ)⟩

private lemma ad_imp {P Q : (ℕ → ℕ) → Prop} (hP : ArithDef P) (hQ : ArithDef Q) :
    ArithDef (fun ρ => P ρ → Q ρ) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨Formula.imp φ ψ, fun ρ => imp_congr (hφ ρ) (hψ ρ)⟩

private lemma ad_and {P Q : (ℕ → ℕ) → Prop} (hP : ArithDef P) (hQ : ArithDef Q) :
    ArithDef (fun ρ => P ρ ∧ Q ρ) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨Formula.and φ ψ, fun ρ => (stdSat_and ρ φ ψ).trans (and_congr (hφ ρ) (hψ ρ))⟩

private lemma ad_or {P Q : (ℕ → ℕ) → Prop} (hP : ArithDef P) (hQ : ArithDef Q) :
    ArithDef (fun ρ => P ρ ∨ Q ρ) := by
  rcases hP with ⟨φ, hφ⟩; rcases hQ with ⟨ψ, hψ⟩
  exact ⟨Formula.or φ ψ, fun ρ => (stdSat_or ρ φ ψ).trans (or_congr (hφ ρ) (hψ ρ))⟩

private lemma ad_all (v : ℕ) {P : (ℕ → ℕ) → Prop} (hP : ArithDef P) :
    ArithDef (fun ρ => ∀ n : ℕ, P (Function.update ρ v n)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨Formula.all v φ, fun ρ => forall_congr' fun n => hφ _⟩

private lemma ad_ex (v : ℕ) {P : (ℕ → ℕ) → Prop} (hP : ArithDef P) :
    ArithDef (fun ρ => ∃ n : ℕ, P (Function.update ρ v n)) := by
  rcases hP with ⟨φ, hφ⟩
  exact ⟨Formula.ex v φ, fun ρ => (stdSat_ex ρ v φ).trans (exists_congr fun n => hφ _)⟩

private lemma ad_iff {P Q : (ℕ → ℕ) → Prop} (hP : ArithDef P) (h : ∀ ρ, P ρ ↔ Q ρ) :
    ArithDef Q := by
  rcases hP with ⟨φ, hφ⟩; exact ⟨φ, fun ρ => (hφ ρ).trans (h ρ)⟩

/-- Unary definability `DefSet S`: definable by a formula with sole free variable `0`. -/
private def DefSet (S : Set ℕ) : Prop :=
  ∃ φ : Formula, IsOneVar 0 φ ∧ ∀ n : ℕ, StdSat (Function.update (fun _ => 0) 0 n) φ ↔ n ∈ S

private lemma defSet_of_arithDef {S : Set ℕ} (h : ArithDef (fun ρ => ρ 0 ∈ S)) :
    DefSet S := by
  rcases h with ⟨φ, hφ⟩
  let ψ := closeFormB (fun _ => 0) [0] φ
  have h1 : IsOneVar 0 ψ := fun u hu => by
    simp only [ψ, closeFormB_hasFree, List.mem_singleton] at hu
    by_cases hu0 : u = 0
    · exact hu0
    · simp [hu0] at hu
  refine ⟨ψ, h1, fun n => ?_⟩
  have hsub := closeFormB_subst (fun _ => 0) 0 n φ [] (by simp)
  -- `StdSat (update 0 0 n) ψ ↔ StdSat 0 (subst 0 (numeral n) ψ)`
  have hs := stdSat_subst ψ (fun _ => 0) 0 (numeral n) (numeral_freeFor 0 n ψ)
  rw [numeral_eval] at hs
  rw [← hs, hsub]
  -- And `StdSat ρ (closeFormB σ [] φ) ↔ StdSat σ φ`!
  suffices ∀ (χ : Formula) (bs : List ℕ) (σ ρ : ℕ → ℕ),
      (∀ u ∈ bs, ρ u = σ u) → (StdSat ρ (closeFormB σ bs χ) ↔ StdSat σ χ) by
    exact (this φ [] (Function.update (fun _ => 0) 0 n) (fun _ => 0)
      (fun _ h => by cases h)).trans (by simpa using hφ (Function.update (fun _ => 0) 0 n))
  intro χ; induction χ with
  | eq a b =>
      intro bs σ ρ hag
      have ht : ∀ t : Term, (closeTermB σ bs t).eval ρ = t.eval σ := by
        intro t; induction t with
        | var u =>
            by_cases hub : u ∈ bs
            · simp [closeTermB, hub, Term.eval, hag u hub]
            · simp [closeTermB, hub, numeral_eval, Term.eval]
        | zero => rfl
        | succ t ih => exact congr_arg (· + 1) ih
        | add r1 r2 i1 i2 => exact congr_arg₂ (· + ·) i1 i2
        | mul r1 r2 i1 i2 => exact congr_arg₂ (· * ·) i1 i2
      simp [closeFormB, StdSat, ht]
  | bot => intros; exact Iff.rfl
  | imp α β i1 i2 =>
      intro bs σ ρ hag; exact imp_congr (i1 bs σ ρ hag) (i2 bs σ ρ hag)
  | all v α i1 =>
      intro bs σ ρ hag
      have hcf : ∀ (m : ℕ) (cs : List ℕ) (δ : Formula), v ∈ cs →
          closeFormB (Function.update σ v m) cs δ = closeFormB σ cs δ := by
        intro m cs δ; induction δ generalizing cs with
        | eq a b =>
            intro hv
            have ht : ∀ t : Term,
                closeTermB (Function.update σ v m) cs t = closeTermB σ cs t := by
              intro t; induction t with
              | var w =>
                  by_cases hwc : w ∈ cs
                  · simp [closeTermB, hwc]
                  · have hwv : w ≠ v := fun h => hwc (h ▸ hv)
                    simp [closeTermB, hwc, hwv]
              | zero => rfl
              | succ t ih => exact congr_arg Term.succ ih
              | add a b ia ib => exact congr_arg₂ Term.add ia ib
              | mul a b ia ib => exact congr_arg₂ Term.mul ia ib
            exact congr_arg₂ Formula.eq (ht a) (ht b)
        | bot => intros; rfl
        | imp a b ia ib => exact fun hv => congr_arg₂ Formula.imp (ia cs hv) (ib cs hv)
        | all u a ia =>
            exact fun hv => congr_arg (Formula.all u) (ia _ (List.mem_cons_of_mem u hv))
      refine forall_congr' fun m => ?_
      rw [← hcf m (v :: bs) α List.mem_cons_self]
      exact i1 (v :: bs) (Function.update σ v m) (Function.update ρ v m) fun u hu => by
        by_cases huv : u = v
        · subst huv; simp
        · simp [huv, hag u (by simpa [huv] using hu)]

private lemma ad_var_mem {S : Set ℕ} (hS : DefSet S) (i : ℕ) :
    ArithDef (fun ρ => ρ i ∈ S) := by
  rcases hS with ⟨φ, h1, hφ⟩
  have hbound : ∀ χ : Formula, ∃ B : ℕ, ∀ w ≥ B, Term.freeFor 0 (Term.var w) χ = true := by
    intro χ; induction χ with
    | eq _ _ => exact ⟨0, fun _ _ => rfl⟩
    | bot => exact ⟨0, fun _ _ => rfl⟩
    | imp α β i1 i2 =>
        rcases i1 with ⟨B1, h1⟩; rcases i2 with ⟨B2, h2⟩
        exact ⟨max B1 B2, fun w hw => by
          simp [Term.freeFor, h1 w (le_trans (le_max_left _ _) hw),
            h2 w (le_trans (le_max_right _ _) hw)]⟩
    | all u α i1 =>
        rcases i1 with ⟨B1, h1⟩
        exact ⟨max B1 (u + 1), fun w hw => by
          have hwu : w ≠ u := by omega
          have ha := h1 w (le_trans (le_max_left _ _) hw)
          simp only [Term.freeFor, Term.hasVar]; split_ifs <;> simp [hwu, ha]⟩
  obtain ⟨B, hB⟩ := hbound φ
  let w := max B (i + 1)
  have hff : Term.freeFor 0 (Term.var w) φ = true := hB w (le_max_left _ _)
  have hwi : w ≠ i := by omega
  have hsub : ArithDef (fun ρ => ρ w ∈ S) :=
    ⟨Formula.subst 0 (Term.var w) φ, fun ρ => by
      rw [stdSat_subst φ ρ 0 (Term.var w) hff, Term.eval]
      exact (stdSat_congr φ fun u hu => by rw [h1 u hu]; simp).trans (hφ (ρ w))⟩
  refine ad_iff (ad_ex w (ad_and (ad_eq (Term.var w) (Term.var i)) hsub)) fun ρ => ?_
  simp only [Term.eval, Function.update_self, Function.update_of_ne hwi.symm, exists_eq_left]

/-! Arithmetic definability of `Nat.pair`, `gBeta`, `validStep A`, and `iterJump k`. -/

private lemma nat_pair_eq_iff (a b p : ℕ) :
    Nat.pair a b = p ↔ (if a < b then b * b + a else a * a + a + b) = p := by
  rw [Nat.pair]

private lemma ad_lt (s t : Term) : ArithDef (fun ρ => s.eval ρ < t.eval ρ) := by
  obtain ⟨B1, h1⟩ := freshVarTerm s
  obtain ⟨B2, h2⟩ := freshVarTerm t
  let w := max B1 B2
  refine ad_iff (ad_ex w (ad_eq (Term.add (Term.succ s) (Term.var w)) t)) fun ρ => ?_
  have hs : ∀ n, s.eval (Function.update ρ w n) = s.eval ρ := fun n =>
    term_eval_congr s fun u hu => Function.update_of_ne
      (by intro he; rw [he, h1 w (le_max_left _ _)] at hu; cases hu) n ρ
  have ht : ∀ n, t.eval (Function.update ρ w n) = t.eval ρ := fun n =>
    term_eval_congr t fun u hu => Function.update_of_ne
      (by intro he; rw [he, h2 w (le_max_right _ _)] at hu; cases hu) n ρ
  simp only [Term.eval, Function.update_self, hs, ht]
  exact ⟨fun ⟨n, hn⟩ => by omega, fun h => ⟨t.eval ρ - (s.eval ρ + 1), by omega⟩⟩

private lemma ad_pair (ia ib ip : ℕ) :
    ArithDef (fun ρ => Nat.pair (ρ ia) (ρ ib) = ρ ip) := by
  let va := Term.var ia; let vb := Term.var ib; let vp := Term.var ip
  have h1 := ad_and (ad_lt va vb) (ad_eq (Term.add (Term.mul vb vb) va) vp)
  have h2 := ad_and (ad_not (ad_lt va vb))
    (ad_eq (Term.add (Term.add (Term.mul va va) va) vb) vp)
  refine ad_iff (ad_or h1 h2) fun ρ => ?_
  simp only [va, vb, vp, Term.eval, Nat.pair]
  by_cases h : ρ ia < ρ ib <;> simp [h]

private lemma ad_mkEnt (ie ix iy it : ℕ) :
    ArithDef (fun ρ => mkEnt (ρ ie) (ρ ix) (ρ iy) = ρ it) := by
  let w := max (max ie ix) (max iy it) + 1
  refine ad_iff (ad_ex w (ad_and (ad_pair ix iy w) (ad_pair ie w it))) fun ρ => ?_
  have hne : ∀ z, z ≤ max (max ie ix) (max iy it) → z ≠ w := by omega
  have hia : ie ≠ w := hne ie (le_trans (le_max_left _ _) (le_max_left _ _))
  have hix : ix ≠ w := hne ix (le_trans (le_max_right _ _) (le_max_left _ _))
  have hiy : iy ≠ w := hne iy (le_trans (le_max_left _ _) (le_max_right _ _))
  have hit : it ≠ w := hne it (le_trans (le_max_right _ _) (le_max_right _ _))
  simp only [Function.update_self, Function.update_of_ne hia, Function.update_of_ne hix,
    Function.update_of_ne hiy, Function.update_of_ne hit, mkEnt]
  exact ⟨fun ⟨_, h1, h2⟩ => by rwa [← h1] at h2, fun h => ⟨_, rfl, h⟩⟩

private lemma ad_gBeta (ia ib ii ir : ℕ) :
    ArithDef (fun ρ => gBeta (ρ ia) (ρ ib) (ρ ii) = ρ ir) := by
  let wq := max (max ia ib) (max ii ir) + 1
  let tm := Term.add (numeral 1) (Term.mul (Term.succ (Term.var ii)) (Term.var ib))
  refine ad_iff (ad_ex wq (ad_and
    (ad_eq (Term.var ia) (Term.add (Term.mul tm (Term.var wq)) (Term.var ir)))
    (ad_lt (Term.var ir) tm))) fun ρ => ?_
  have hne : ∀ z, z ≤ max (max ia ib) (max ii ir) → z ≠ wq := by omega
  have hia : ia ≠ wq := hne ia (le_trans (le_max_left _ _) (le_max_left _ _))
  have hib : ib ≠ wq := hne ib (le_trans (le_max_right _ _) (le_max_left _ _))
  have hii : ii ≠ wq := hne ii (le_trans (le_max_left _ _) (le_max_right _ _))
  have hir : ir ≠ wq := hne ir (le_trans (le_max_right _ _) (le_max_right _ _))
  simp only [tm, Term.eval, numeral_eval, Function.update_self, Function.update_of_ne hia,
    Function.update_of_ne hib, Function.update_of_ne hii, Function.update_of_ne hir, gBeta]
  set m := 1 + (ρ ii + 1) * ρ ib
  constructor
  · rintro ⟨q, ha, hlt⟩
    rw [ha, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · intro hr
    exact ⟨ρ ia / m, by rw [← hr]; exact (Nat.div_add_mod (ρ ia) m).symm,
      by rw [← hr]; exact Nat.mod_lt _ (by omega)⟩

/-- Helper: `∃ i < ρ ik, gBeta (ρ ia) (ρ ib) i = mkEnt (ρ ie) (ρ ix) (ρ iy)`. -/
private lemma ad_exBetaEnt (ia ib ik ie ix iy : ℕ)
    (hmax : ∀ z ∈ [ia, ib, ik, ie, ix, iy], z < 20) :
    ArithDef (fun ρ =>
      ∃ i < ρ ik, gBeta (ρ ia) (ρ ib) i = mkEnt (ρ ie) (ρ ix) (ρ iy)) := by
  have hn : ∀ z ∈ [ia, ib, ik, ie, ix, iy], z ≠ 20 ∧ z ≠ 21 := fun z hz => by
    have := hmax z hz; omega
  have upd : ∀ (ρ : ℕ → ℕ) (i t z : ℕ), z ∈ [ia, ib, ik, ie, ix, iy] →
      Function.update (Function.update ρ 20 i) 21 t z = ρ z := fun ρ i t z hz => by
    rw [Function.update_of_ne (hn z hz).2, Function.update_of_ne (hn z hz).1]
  refine ad_iff (ad_ex 20 (ad_and (ad_lt (Term.var 20) (Term.var ik))
    (ad_ex 21 (ad_and (ad_gBeta ia ib 20 21) (ad_mkEnt ie ix iy 21))))) fun ρ => ?_
  have hik : ik ≠ 20 := (hn ik (by simp)).1
  simp only [Term.eval, Function.update_self, Function.update_of_ne hik,
    Function.update_of_ne (by omega : (20 : ℕ) ≠ 21)]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have r1 : ∀ t, gBeta (Function.update (Function.update ρ 20 i) 21 t ia)
      (Function.update (Function.update ρ 20 i) 21 t ib) i = gBeta (ρ ia) (ρ ib) i := fun t => by
    rw [upd ρ i t ia (by simp), upd ρ i t ib (by simp)]
  have r2 : ∀ t, mkEnt (Function.update (Function.update ρ 20 i) 21 t ie)
      (Function.update (Function.update ρ 20 i) 21 t ix)
      (Function.update (Function.update ρ 20 i) 21 t iy) =
      mkEnt (ρ ie) (ρ ix) (ρ iy) := fun t => by
    rw [upd ρ i t ie (by simp), upd ρ i t ix (by simp), upd ρ i t iy (by simp)]
  simp only [r1, r2]
  exact ⟨fun ⟨t, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨_, h, rfl⟩⟩

/-- Variables fixed: `0 = a, 1 = b, 2 = k`. `validStep A (gBeta (ρ 0) (ρ 1)) (ρ 2)` is `ArithDef`
whenever `DefSet A`! -/
private lemma ad_validStep {A : Set ℕ} (hA : DefSet A) :
    ArithDef (fun ρ => validStep A (gBeta (ρ 0) (ρ 1)) (ρ 2) = true) := by
  -- Bind `3 = t, 4 = e, 5 = x, 6 = y` with `gBeta a b k = t ∧ mkEnt e x y = t`!
  let v : ℕ → Term := Term.var
  -- Base cases (with `4=e, 5=x, 6=y`):
  have b0 := ad_and (ad_eq (v 4) (numeral 0)) (ad_eq (v 6) (numeral 0))
  have b1 := ad_and (ad_eq (v 4) (numeral 1)) (ad_eq (v 6) (Term.succ (v 5)))
  have b2 := ad_and (ad_eq (v 4) (numeral 2)) (ad_ex 7 (ad_pair 6 7 5))
  have b3 := ad_and (ad_eq (v 4) (numeral 3)) (ad_ex 7 (ad_pair 7 6 5))
  have b4 := ad_and (ad_eq (v 4) (numeral 4))
    (ad_or (ad_and (ad_var_mem hA 5) (ad_eq (v 6) (numeral 1)))
           (ad_and (ad_not (ad_var_mem hA 5)) (ad_eq (v 6) (numeral 0))))
  -- Cases `e = 4 * q + 5 + r`: bind `7 = q, 8 = c1, 9 = c2` (`pair c1 c2 = q`):
  -- r = 0 (pair): `∃ y1 (10) y2 (11), pair y1 y2 = y ∧ exBeta(c1,x,y1) ∧ exBeta(c2,x,y2)`
  have cPair := ad_and (ad_eq (v 4) (Term.add (Term.mul (numeral 4) (v 7)) (numeral 5)))
    (ad_ex 10 (ad_ex 11 (ad_and (ad_pair 10 11 6)
      (ad_and (ad_exBetaEnt 0 1 2 8 5 10 (by simp))
              (ad_exBetaEnt 0 1 2 9 5 11 (by simp))))))
  -- r = 1 (comp): `∃ z (10), exBeta(c2,x,z) ∧ exBeta(c1,z,y)`
  have cComp := ad_and (ad_eq (v 4) (Term.add (Term.mul (numeral 4) (v 7)) (numeral 6)))
    (ad_ex 10 (ad_and (ad_exBetaEnt 0 1 2 9 5 10 (by simp))
                      (ad_exBetaEnt 0 1 2 8 10 6 (by simp))))
  -- r = 2 (prec): `∃ a0 (10) n0 (11), pair a0 n0 = x ∧
  --   ((n0 = 0 ∧ exBeta(c1,a0,y)) ∨
  --    (∃ m (12) pv (13) x1 (14) p1 (15) x2 (16), n0 = m+1 ∧ pair a0 m = x1 ∧
  --      exBeta(e,x1,pv) ∧ pair m pv = p1 ∧ pair a0 p1 = x2 ∧ exBeta(c2,x2,y)))`
  have cPrec0 := ad_and (ad_eq (v 11) (numeral 0)) (ad_exBetaEnt 0 1 2 8 10 6 (by simp))
  have cPrecS := ad_ex 12 (ad_ex 13 (ad_ex 14 (ad_ex 15 (ad_ex 16
    (ad_and (ad_eq (v 11) (Term.succ (v 12)))
      (ad_and (ad_pair 10 12 14)
        (ad_and (ad_exBetaEnt 0 1 2 4 14 13 (by simp))
          (ad_and (ad_pair 12 13 15)
            (ad_and (ad_pair 10 15 16) (ad_exBetaEnt 0 1 2 9 16 6 (by simp)))))))))))
  have cPrec := ad_and (ad_eq (v 4) (Term.add (Term.mul (numeral 4) (v 7)) (numeral 7)))
    (ad_ex 10 (ad_ex 11 (ad_and (ad_pair 10 11 5) (ad_or cPrec0 cPrecS))))
  -- r = 3 (rfind): `e = 4*q + 8 ∧ (∃ xy (10) z0 (11), pair x y = xy ∧ z0 = 0 ∧ exBeta(q,xy,z0))
  --   ∧ ∀ u (10), u < y → ∃ xu (11) vi (12), pair x u = xu ∧ 0 < vi ∧ exBeta(q,xu,vi)`
  have cRf0 := ad_ex 10 (ad_ex 11 (ad_and (ad_pair 5 6 10)
    (ad_and (ad_eq (v 11) (numeral 0)) (ad_exBetaEnt 0 1 2 7 10 11 (by simp)))))
  have cRfAll := ad_all 10 (ad_imp (ad_lt (v 10) (v 6))
    (ad_ex 11 (ad_ex 12 (ad_and (ad_pair 5 10 11)
      (ad_and (ad_lt (numeral 0) (v 12)) (ad_exBetaEnt 0 1 2 7 11 12 (by simp)))))))
  have cRfind := ad_and (ad_eq (v 4) (Term.add (Term.mul (numeral 4) (v 7)) (numeral 8)))
    (ad_and cRf0 cRfAll)
  have ge5 := ad_ex 7 (ad_ex 8 (ad_ex 9 (ad_and (ad_pair 8 9 7)
    (ad_or cPair (ad_or cComp (ad_or cPrec cRfind))))))
  have full := ad_ex 3 (ad_ex 4 (ad_ex 5 (ad_ex 6
    (ad_and (ad_gBeta 0 1 2 3) (ad_and (ad_mkEnt 4 5 6 3)
      (ad_or b0 (ad_or b1 (ad_or b2 (ad_or b3 (ad_or b4 ge5))))))))))
  refine ad_iff full fun ρ => ?_
  let get := gBeta (ρ 0) (ρ 1)
  let k := ρ 2
  have exIff : ∀ e' x' y', (∃ i < k, get i = mkEnt e' x' y') ↔
      bddExNat (fun i => get i == mkEnt e' x' y') k = true := fun e' x' y' => by
    simp [bddExNat_iff]
  -- Simplify the bound variable chain cleanly!
  have hmain : (∃ t e x y, get k = t ∧ mkEnt e x y = t ∧
      ((e = 0 ∧ y = 0) ∨ (e = 1 ∧ y = x + 1) ∨ (e = 2 ∧ ∃ r, Nat.pair y r = x) ∨
       (e = 3 ∧ ∃ l, Nat.pair l y = x) ∨ (e = 4 ∧ ((x ∈ A ∧ y = 1) ∨ (x ∉ A ∧ y = 0))) ∨
       (∃ q c1 c2, Nat.pair c1 c2 = q ∧
         ((e = 4 * q + 5 ∧ ∃ y1 y2, Nat.pair y1 y2 = y ∧
            (∃ i < k, get i = mkEnt c1 x y1) ∧ (∃ j < k, get j = mkEnt c2 x y2)) ∨
          (e = 4 * q + 6 ∧ ∃ z,
            (∃ i < k, get i = mkEnt c2 x z) ∧ (∃ j < k, get j = mkEnt c1 z y)) ∨
          (e = 4 * q + 7 ∧ ∃ a0 n0, Nat.pair a0 n0 = x ∧
            ((n0 = 0 ∧ ∃ i < k, get i = mkEnt c1 a0 y) ∨
             (∃ m pv, n0 = m + 1 ∧ (∃ i < k, get i = mkEnt e (Nat.pair a0 m) pv) ∧
               (∃ j < k, get j = mkEnt c2 (Nat.pair a0 (Nat.pair m pv)) y)))) ∨
          (e = 4 * q + 8 ∧ (∃ i < k, get i = mkEnt q (Nat.pair x y) 0) ∧
            (∀ u < y, ∃ vi > 0, ∃ i < k, get i = mkEnt q (Nat.pair x u) vi)))))) ↔
      validStep A get k = true := by
    have hE : ∀ P : ℕ → ℕ → ℕ → Prop,
        (∃ t e x y, get k = t ∧ mkEnt e x y = t ∧ P e x y) ↔
        P (entE (get k)) (entX (get k)) (entY (get k)) := fun P =>
      ⟨fun ⟨_, e, x, y, ht, hm, hp⟩ => by
        have h1 : mkEnt e x y = get k := hm.trans ht.symm
        rwa [← h1, (ent_mk e x y).1, (ent_mk e x y).2.1, (ent_mk e x y).2.2],
       fun hp => ⟨get k, _, _, _, rfl, mkEnt_ent _, hp⟩⟩
    have hcompIff : ∀ c1 c2 x y,
        (∃ z, (∃ i < k, get i = mkEnt c2 x z) ∧ (∃ j < k, get j = mkEnt c1 z y)) ↔
        stepComp get k c1 c2 x y = true := by
      intro c1 c2 x y
      simp only [stepComp, bddExNat_iff, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨z, ⟨i, hi, hgi⟩, ⟨j, hj, hgj⟩⟩
        exact ⟨i, hi, ⟨by rw [hgi, (ent_mk _ _ _).1], by rw [hgi, (ent_mk _ _ _).2.1]⟩,
          j, hj, by rw [hgi, (ent_mk _ _ _).2.2, hgj]⟩
      · rintro ⟨i, hi, ⟨he, hx⟩, j, hj, hgj⟩
        exact ⟨entY (get i), ⟨i, hi, by rw [← he, ← hx, mkEnt_ent]⟩, ⟨j, hj, hgj⟩⟩
    have hpairL : ∀ y x, (∃ r, Nat.pair y r = x) ↔ y = (Nat.unpair x).1 := fun y x =>
      ⟨fun ⟨r, h⟩ => by rw [← h, Nat.unpair_pair],
       fun h => ⟨(Nat.unpair x).2, by rw [h, Nat.pair_unpair]⟩⟩
    have hpairR : ∀ y x, (∃ l, Nat.pair l y = x) ↔ y = (Nat.unpair x).2 := fun y x =>
      ⟨fun ⟨l, h⟩ => by rw [← h, Nat.unpair_pair],
       fun h => ⟨(Nat.unpair x).1, by rw [h, Nat.pair_unpair]⟩⟩
    rw [hE]
    simp only [hpairL, hpairR]
    set e := entE (get k); set x := entX (get k); set y := entY (get k)
    have hng : e < 5 → ∀ {q c1 c2 : ℕ}, Nat.pair c1 c2 = q →
        ∀ {P1 P2 P3 P4 : Prop},
        ¬ ((e = 4 * q + 5 ∧ P1) ∨ (e = 4 * q + 6 ∧ P2) ∨
           (e = 4 * q + 7 ∧ P3) ∨ (e = 4 * q + 8 ∧ P4)) := by
      rintro hlt _ _ _ _ _ _ _ _ (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ 5 ≤ e by omega) with
      he | he | he | he | he | he5
    · unfold validStep; dsimp only
      have he' : entE (get k) = 0 := he
      rw [he', if_pos rfl, beq_iff_eq]
      refine ⟨?_, fun h => Or.inl ⟨he, h⟩⟩
      rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hq, hr⟩)
      · exact h
      · omega
      · omega
      · omega
      · omega
      · exact (hng (by omega) hq hr).elim
    · unfold validStep; dsimp only
      have he' : entE (get k) = 1 := he
      rw [he', if_neg (by omega), if_pos rfl, beq_iff_eq]
      refine ⟨?_, fun h => Or.inr (Or.inl ⟨he, h⟩)⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hq, hr⟩)
      · omega
      · exact h
      · omega
      · omega
      · omega
      · exact (hng (by omega) hq hr).elim
    · unfold validStep; dsimp only
      have he' : entE (get k) = 2 := he
      rw [he', if_neg (by omega), if_neg (by omega), if_pos rfl, beq_iff_eq]
      refine ⟨?_, fun h => Or.inr (Or.inr (Or.inl ⟨he, h⟩))⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, hq, hr⟩)
      · omega
      · omega
      · exact h
      · omega
      · omega
      · exact (hng (by omega) hq hr).elim
    · unfold validStep; dsimp only
      have he' : entE (get k) = 3 := he
      rw [he', if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, beq_iff_eq]
      refine ⟨?_, fun h => Or.inr (Or.inr (Or.inr (Or.inl ⟨he, h⟩)))⟩
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, hq, hr⟩)
      · omega
      · omega
      · omega
      · exact h
      · omega
      · exact (hng (by omega) hq hr).elim
    · unfold validStep; dsimp only
      have he' : entE (get k) = 4 := he
      rw [he', if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h4b⟩ | ⟨_, _, _, hq, hr⟩)
        · omega
        · omega
        · omega
        · omega
        · rcases h4b with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · rw [if_pos hx]; exact beq_iff_eq.mpr hy
          · rw [if_neg hx]; exact beq_iff_eq.mpr hy
        · exact (hng (by omega) hq hr).elim
      · intro hv; right; right; right; right; left; refine ⟨he, ?_⟩
        by_cases hx : x ∈ A
        · rw [if_pos hx] at hv; exact Or.inl ⟨hx, beq_iff_eq.mp hv⟩
        · rw [if_neg hx] at hv; exact Or.inr ⟨hx, beq_iff_eq.mp hv⟩
    · have hne : e ≠ 0 ∧ e ≠ 1 ∧ e ≠ 2 ∧ e ≠ 3 ∧ e ≠ 4 := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2, false_and, false_or]
      obtain ⟨m, hm⟩ : ∃ m, e = m + 5 := ⟨e - 5, by omega⟩
      rw [validStep_ge5 A get k m x y (hm ▸ (mkEnt_ent (get k)).symm)]
      dsimp only
      set q0 := m / 4
      rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with
        hr | hr | hr | hr
      · rw [if_pos hr]
        have heq : e = 4 * q0 + 5 := by omega
        simp only [heq, stepPair, Bool.and_eq_true, ← exIff]
        constructor
        · rintro ⟨q, c1, c2, hcq, h1 | h2 | h3 | h4⟩
          · obtain rfl : q = q0 := by omega
            rcases h1 with ⟨_, y1, y2, hyy, ha, hb⟩
            rw [← hcq, ← hyy, Nat.unpair_pair, Nat.unpair_pair]; exact ⟨ha, hb⟩
          · omega
          · omega
          · omega
        · rintro ⟨ha, hb⟩
          exact ⟨q0, _, _, Nat.pair_unpair q0, Or.inl ⟨rfl, _, _, Nat.pair_unpair y, ha, hb⟩⟩
      · rw [if_neg (by omega), if_pos hr]
        have heq : e = 4 * q0 + 6 := by omega
        simp only [heq, ← hcompIff]
        constructor
        · rintro ⟨q, c1, c2, hcq, h1 | h2 | h3 | h4⟩
          · omega
          · obtain rfl : q = q0 := by omega
            rw [← hcq, Nat.unpair_pair]; exact h2.2
          · omega
          · omega
        · intro hc
          exact ⟨q0, _, _, Nat.pair_unpair q0, Or.inr (Or.inl ⟨rfl, hc⟩)⟩
      · rw [if_neg (by omega), if_neg (by omega), if_pos hr]
        have heq : e = 4 * q0 + 7 := by omega
        have hm5 : m + 5 = 4 * q0 + 7 := by omega
        simp only [heq, hm5, stepPrec]
        constructor
        · rintro ⟨q, c1, c2, hcq, h1 | h2 | h3 | h4⟩
          · omega
          · omega
          · obtain rfl : q = q0 := by omega
            rcases h3 with ⟨_, a0, n0, hax, ⟨rfl, hi⟩ | ⟨m0, pv, rfl, hi, hj⟩⟩
            · simp only [← hcq, ← hax, Nat.unpair_pair, ↓reduceIte, ← exIff]; exact hi
            · simp only [← hcq, ← hax, Nat.unpair_pair, Nat.add_one_ne_zero, ↓reduceIte,
                Nat.add_sub_cancel, bddExNat_iff, Bool.and_eq_true, beq_iff_eq]
              rcases hi with ⟨i, hil, hgi⟩; rcases hj with ⟨j, hjl, hgj⟩
              exact ⟨i, hil, ⟨by rw [hgi, (ent_mk _ _ _).1, hcq],
                by rw [hgi, (ent_mk _ _ _).2.1]⟩,
                j, hjl, by rw [hgi, (ent_mk _ _ _).2.2, hgj]⟩
          · omega
        · intro hp
          refine ⟨q0, _, _, Nat.pair_unpair q0, Or.inr (Or.inr (Or.inl
            ⟨rfl, (Nat.unpair x).1, (Nat.unpair x).2, Nat.pair_unpair x, ?_⟩))⟩
          cases hn : (Nat.unpair x).2 with
          | zero =>
              simp only [hn, ↓reduceIte, ← exIff] at hp
              exact Or.inl ⟨rfl, hp⟩
          | succ m0 =>
              simp only [hn, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
                bddExNat_iff, Bool.and_eq_true, beq_iff_eq] at hp
              rcases hp with ⟨i, hil, ⟨hei, hxi⟩, j, hjl, hgj⟩
              exact Or.inr ⟨m0, entY (get i), rfl,
                ⟨i, hil, by rw [← hei, ← hxi, mkEnt_ent]⟩, ⟨j, hjl, hgj⟩⟩
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have heq : e = 4 * q0 + 8 := by omega
        simp only [heq, stepRfind, Bool.and_eq_true, bddAllNat_iff, ← exIff]
        have huIff : ∀ u,
            (∃ vi > 0, ∃ i < k, get i = mkEnt q0 (Nat.pair x u) vi) ↔
            bddExNat (fun i => (entE (get i) == q0) && (entX (get i) == Nat.pair x u) &&
              Nat.ble 1 (entY (get i))) k = true := fun u => by
          simp only [bddExNat_iff, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
          exact ⟨fun ⟨vi, hv, i, hi, hgi⟩ => ⟨i, hi,
            ⟨by rw [hgi, (ent_mk _ _ _).1], by rw [hgi, (ent_mk _ _ _).2.1]⟩,
            by rw [hgi, (ent_mk _ _ _).2.2]; exact hv⟩,
            fun ⟨i, hi, ⟨he, hx⟩, hv⟩ =>
              ⟨entY (get i), hv, i, hi, by rw [← he, ← hx, mkEnt_ent]⟩⟩
        constructor
        · rintro ⟨q, c1, c2, _, h1 | h2 | h3 | h4⟩
          · omega
          · omega
          · omega
          · obtain rfl : q = q0 := by omega
            exact ⟨h4.2.1, fun u hu => (huIff u).mp (h4.2.2 u hu)⟩
        · rintro ⟨ha, hb⟩
          exact ⟨q0, _, _, Nat.pair_unpair q0,
            Or.inr (Or.inr (Or.inr ⟨rfl, ha, fun u hu => (huIff u).mpr (hb u hu)⟩))⟩
  rw [← hmain]
  simp only [v, Term.eval, numeral_eval, Function.update_self, Function.update_of_ne,
    ne_eq, Nat.reduceEqDiff, not_false_eq_true, exists_and_left, exists_eq_left,
    show ∀ (P : ℕ → Prop) (a : ℕ), (∃ z, a = z ∧ P z) ↔ P a from fun _ _ => by simp]
  exact Iff.rfl

private def renTermFn (f : ℕ → ℕ) : Term → Term
  | Term.var i => Term.var (f i)
  | Term.zero => Term.zero
  | Term.succ t => Term.succ (renTermFn f t)
  | Term.add s t => Term.add (renTermFn f s) (renTermFn f t)
  | Term.mul s t => Term.mul (renTermFn f s) (renTermFn f t)

private def renFormFn (f : ℕ → ℕ) : Formula → Formula
  | Formula.eq s t => Formula.eq (renTermFn f s) (renTermFn f t)
  | Formula.bot => Formula.bot
  | Formula.imp α β => Formula.imp (renFormFn f α) (renFormFn f β)
  | Formula.all i α => Formula.all (f i) (renFormFn f α)

private lemma defSet_turingJump {A : Set ℕ} (hA : DefSet A) : DefSet (turingJump A) := by
  -- Variables: `0 = e, 1 = a, 2 = b, 3 = len, 4 = k, 5 = y`.
  -- Reindex `ad_validStep hA` from `(0, 1, 2)` to `(1, 2, 4)` by renaming via `∃`:
  rcases ad_validStep hA with ⟨φv, hφv⟩
  have hadV : ArithDef (fun ρ => validStep A (gBeta (ρ 1) (ρ 2)) (ρ 4) = true) := by
    -- Direct substitution using `Term.freeFor`: rename bound vars of `φv` away from `1, 2, 4`!
    have hshift : ∀ χ : Formula, ∃ χ' : Formula,
        (∀ ρ : ℕ → ℕ, StdSat ρ χ' ↔
          StdSat (fun i => if i = 0 then ρ 1 else if i = 1 then ρ 2
            else if i = 2 then ρ 4 else ρ (i + 5)) χ) := by
      let renVar : ℕ → ℕ := fun i =>
        if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else i + 5
      have hrenInj : Function.Injective renVar := by
        intro i j h; dsimp only [renVar] at h
        split_ifs at h <;> omega
      have hrt : ∀ (ρ : ℕ → ℕ) (t : Term),
          (renTermFn renVar t).eval ρ = t.eval (fun i => ρ (renVar i)) := by
        intro ρ t; induction t with
        | var _ => rfl
        | zero => rfl
        | succ _ ih => exact congr_arg (· + 1) ih
        | add _ _ i1 i2 => exact congr_arg₂ (· + ·) i1 i2
        | mul _ _ i1 i2 => exact congr_arg₂ (· * ·) i1 i2
      have hrf : ∀ (χ : Formula) (ρ : ℕ → ℕ),
          StdSat ρ (renFormFn renVar χ) ↔ StdSat (fun i => ρ (renVar i)) χ := by
        intro χ; induction χ with
        | eq s t => intro ρ; simp [renFormFn, StdSat, hrt]
        | bot => intro _; exact Iff.rfl
        | imp α β i1 i2 => intro ρ; exact imp_congr (i1 ρ) (i2 ρ)
        | all i α i1 =>
            intro ρ; simp only [renFormFn, StdSat]
            refine forall_congr' fun n => (i1 _).trans ?_
            have hfn : (fun j => Function.update ρ (renVar i) n (renVar j)) =
                Function.update (fun j => ρ (renVar j)) i n := by
              ext j; by_cases hji : j = i
              · subst hji; simp
              · simp [hji, hrenInj.ne hji]
            rw [hfn]
      exact fun χ => ⟨renFormFn renVar χ,
        fun ρ => (hrf χ ρ).trans (stdSat_congr χ fun i _ => by
        dsimp only [renVar]; split_ifs <;> rfl)⟩
    obtain ⟨φ', hφ'⟩ := hshift φv
    exact ⟨φ', fun ρ => (hφ' ρ).trans (hφv _)⟩
  have hjump : ArithDef (fun ρ => ρ 0 ∈ turingJump A) := by
    have body := ad_ex 1 (ad_ex 2 (ad_ex 3 (ad_and
      (ad_all 4 (ad_imp (ad_lt (Term.var 4) (Term.var 3)) hadV))
      (ad_ex 5 (ad_exBetaEnt 1 2 3 0 0 5 (by simp))))))
    refine ad_iff body fun ρ => ?_
    simp only [Term.eval, Function.update_self, Function.update_of_ne, ne_eq,
      Nat.reduceEqDiff, not_false_eq_true]
    rw [mem_turingJump_iff, Part.dom_iff_mem]
    constructor
    · rintro ⟨a, b, len, hall, y, k, hk, hgk⟩
      have hs := validStep_sound A (gBeta a b) len hall k hk
      rw [hgk, (ent_mk _ _ _).1, (ent_mk _ _ _).2.1, (ent_mk _ _ _).2.2] at hs
      exact ⟨y, hs⟩
    · rintro ⟨y, hy⟩
      obtain ⟨tr, hmem, hgood⟩ := exists_goodTrace A (decodeOracleCode (ρ 0)) (ρ 0) y hy
      rw [encode_decodeOracleCode] at hmem
      obtain ⟨a, b, hab⟩ := gBeta_exists tr.length (fun i => tr.getD i 0)
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
      refine ⟨a, b, tr.length, fun j hj => ?_, y, k, hk, ?_⟩
      · simpa only [zero_add] using validStep_shift A (fun i => tr.getD i 0) (gBeta a b) 0 j
          (fun i hi => by simpa using hab i (by omega)) (hgood j hj)
      · rw [hab k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
          Option.getD_some, heq]
  exact defSet_of_arithDef hjump

private lemma defSet_iterJump : ∀ k : ℕ, DefSet (iterJump k)
  | 0 => defSet_of_arithDef ad_false
  | k + 1 => defSet_turingJump (defSet_iterJump k)

/-! ### Section 4: Effective syntax, Post upper bound, and sub-`0^(5)` witness function -/

private def CRec (f : ℕ → ℕ) : Prop := ∀ A : Set ℕ, RecIn A f
private def CRecPred (p : ℕ → Bool) : Prop := ∀ A : Set ℕ, RecPredIn A p

private lemma recPredIn_const (A : Set ℕ) (b : Bool) : RecPredIn A (fun _ => b) :=
  recIn_const A (if b then 1 else 0)

private lemma recPredIn_ite {A : Set ℕ} {p q r : ℕ → Bool}
    (hp : RecPredIn A p) (hq : RecPredIn A q) (hr : RecPredIn A r) :
    RecPredIn A (fun x => if p x then q x else r x) :=
  recIn_congr (recIn_ite hp hq hr) fun x => by
    dsimp only; by_cases h : p x = true <;> simp [h]

private lemma recPredIn_comp₂ {A : Set ℕ} {p : ℕ → ℕ → Bool} {f g : ℕ → ℕ}
    (hp : RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2))
    (hf : RecIn A f) (hg : RecIn A g) :
    RecPredIn A (fun x => p (f x) (g x)) :=
  recPredIn_congr (recPredIn_comp hp (recIn_pair hf hg)) fun x => by
    rw [Nat.unpair_pair]

private lemma recPredIn_comp₃ {A : Set ℕ} {p : ℕ → ℕ → ℕ → Bool} {f g h : ℕ → ℕ}
    (hp : RecPredIn A (fun q =>
      p (Nat.unpair (Nat.unpair q).1).1 (Nat.unpair (Nat.unpair q).1).2 (Nat.unpair q).2))
    (hf : RecIn A f) (hg : RecIn A g) (hh : RecIn A h) :
    RecPredIn A (fun x => p (f x) (g x) (h x)) :=
  recPredIn_congr (recPredIn_comp hp (recIn_pair (recIn_pair hf hg) hh)) fun x => by
    simp only [Nat.unpair_pair]

private lemma recIn_comp₂ {A : Set ℕ} {p : ℕ → ℕ → ℕ} {f g : ℕ → ℕ}
    (hp : RecIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2))
    (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun x => p (f x) (g x)) :=
  recIn_congr (recIn_comp hp (recIn_pair hf hg)) fun x => by
    rw [Nat.unpair_pair]

private lemma recIn_comp₃ {A : Set ℕ} {p : ℕ → ℕ → ℕ → ℕ} {f g h : ℕ → ℕ}
    (hp : RecIn A (fun q =>
      p (Nat.unpair (Nat.unpair q).1).1 (Nat.unpair (Nat.unpair q).1).2 (Nat.unpair q).2))
    (hf : RecIn A f) (hg : RecIn A g) (hh : RecIn A h) :
    RecIn A (fun x => p (f x) (g x) (h x)) :=
  recIn_congr (recIn_comp hp (recIn_pair (recIn_pair hf hg) hh)) fun x => by
    simp only [Nat.unpair_pair]

private lemma lt_natPair_of_pos {k x : ℕ} (hk : 0 < k) : x < Nat.pair k x := by
  rw [Nat.pair]
  split_ifs with h
  · have hx : 2 ≤ x := by omega
    have h2 : 2 * x ≤ x * x := Nat.mul_le_mul_right x hx
    omega
  · have hk2 : 1 ≤ k * k := Nat.mul_le_mul hk hk
    omega

private lemma lt_natPair_left_of_pos {k a b : ℕ} (hk : 0 < k) :
    a < Nat.pair k (Nat.pair a b) :=
  lt_of_le_of_lt (Nat.left_le_pair a b) (lt_natPair_of_pos hk)

private lemma lt_natPair_right_of_pos {k a b : ℕ} (hk : 0 < k) :
    b < Nat.pair k (Nat.pair a b) :=
  lt_of_le_of_lt (Nat.right_le_pair a b) (lt_natPair_of_pos hk)

private lemma natPair_lt_natPair {a1 a2 b1 b2 : ℕ} (h1 : a1 < b1) (h2 : a2 < b2) :
    Nat.pair a1 a2 < Nat.pair b1 b2 :=
  lt_trans (Nat.pair_lt_pair_left a2 h1) (Nat.pair_lt_pair_right b1 h2)

private lemma encodeTerm_injective : Function.Injective encodeTerm := by
  intro t1; induction t1 with
  | var v =>
      intro t2 h; cases t2 <;> simp [encodeTerm, Nat.pair_eq_pair] at h; exact h ▸ rfl
  | zero =>
      intro t2 h; cases t2 <;> simp [encodeTerm, Nat.pair_eq_pair] at h; rfl
  | succ a ia =>
      intro t2 h; cases t2 <;> simp [encodeTerm, Nat.pair_eq_pair] at h
      exact congr_arg Term.succ (ia h)
  | add a b ia ib =>
      intro t2 h; cases t2 <;> simp [encodeTerm, Nat.pair_eq_pair] at h
      exact congr_arg₂ Term.add (ia h.1) (ib h.2)
  | mul a b ia ib =>
      intro t2 h; cases t2 <;> simp [encodeTerm, Nat.pair_eq_pair] at h
      exact congr_arg₂ Term.mul (ia h.1) (ib h.2)

private lemma encodeForm_injective : Function.Injective encodeForm := by
  intro φ1; induction φ1 with
  | eq a b =>
      intro φ2 h; cases φ2 <;> simp [encodeForm, Nat.pair_eq_pair] at h
      exact congr_arg₂ Formula.eq (encodeTerm_injective h.1) (encodeTerm_injective h.2)
  | bot =>
      intro φ2 h; cases φ2 <;> simp [encodeForm, Nat.pair_eq_pair] at h; rfl
  | imp a b ia ib =>
      intro φ2 h; cases φ2 <;> simp [encodeForm, Nat.pair_eq_pair] at h
      exact congr_arg₂ Formula.imp (ia h.1) (ib h.2)
  | all v a ia =>
      intro φ2 h; cases φ2 <;> simp [encodeForm, Nat.pair_eq_pair] at h
      exact congr_arg₂ Formula.all h.1 (ia h.2)

private lemma hasVar_le_encodeTerm (v : ℕ) :
    ∀ t : Term, t.hasVar v = true → v ≤ encodeTerm t
  | Term.var u, h => by
      have huv : u = v := beq_iff_eq.mp h
      subst huv; exact Nat.right_le_pair 0 u
  | Term.zero, h => by cases h
  | Term.succ t, h =>
      le_of_lt (lt_of_le_of_lt (hasVar_le_encodeTerm v t h) (lt_natPair_of_pos (by omega)))
  | Term.add a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_of_lt (lt_of_le_of_lt (hasVar_le_encodeTerm v a ha)
          (lt_natPair_left_of_pos (by omega)))
      · exact le_of_lt (lt_of_le_of_lt (hasVar_le_encodeTerm v b hb)
          (lt_natPair_right_of_pos (by omega)))
  | Term.mul a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_of_lt (lt_of_le_of_lt (hasVar_le_encodeTerm v a ha)
          (lt_natPair_left_of_pos (by omega)))
      · exact le_of_lt (lt_of_le_of_lt (hasVar_le_encodeTerm v b hb)
          (lt_natPair_right_of_pos (by omega)))

private lemma hasFree_le_encodeForm (v : ℕ) :
    ∀ φ : Formula, φ.hasFree v = true → v ≤ encodeForm φ
  | Formula.eq a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_trans (hasVar_le_encodeTerm v a ha)
          (le_trans (Nat.left_le_pair _ _) (Nat.right_le_pair _ _))
      · exact le_trans (hasVar_le_encodeTerm v b hb)
          (le_trans (Nat.right_le_pair _ _) (Nat.right_le_pair _ _))
  | Formula.bot, h => by cases h
  | Formula.imp a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_of_lt (lt_of_le_of_lt (hasFree_le_encodeForm v a ha)
          (lt_natPair_left_of_pos (by omega)))
      · exact le_of_lt (lt_of_le_of_lt (hasFree_le_encodeForm v b hb)
          (lt_natPair_right_of_pos (by omega)))
  | Formula.all _ a, h => by
      rcases Bool.and_eq_true_iff.mp h with ⟨_, ha⟩
      exact le_of_lt (lt_of_le_of_lt (hasFree_le_encodeForm v a ha)
        (lt_natPair_right_of_pos (by omega)))

private lemma subst_encodeTerm_le (v : ℕ) (s : Term) :
    ∀ t : Term, t.hasVar v = true → encodeTerm s ≤ encodeTerm (Term.subst v s t)
  | Term.var u, h => by
      have huv : u = v := beq_iff_eq.mp h
      simp [Term.subst, huv]
  | Term.zero, h => by cases h
  | Term.succ t, h =>
      le_of_lt (lt_of_le_of_lt (subst_encodeTerm_le v s t h) (lt_natPair_of_pos (by omega)))
  | Term.add a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_of_lt (lt_of_le_of_lt (subst_encodeTerm_le v s a ha)
          (lt_natPair_left_of_pos (by omega)))
      · exact le_of_lt (lt_of_le_of_lt (subst_encodeTerm_le v s b hb)
          (lt_natPair_right_of_pos (by omega)))
  | Term.mul a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_of_lt (lt_of_le_of_lt (subst_encodeTerm_le v s a ha)
          (lt_natPair_left_of_pos (by omega)))
      · exact le_of_lt (lt_of_le_of_lt (subst_encodeTerm_le v s b hb)
          (lt_natPair_right_of_pos (by omega)))

private lemma subst_encodeForm_le (v : ℕ) (s : Term) :
    ∀ φ : Formula, φ.hasFree v = true → encodeTerm s ≤ encodeForm (Formula.subst v s φ)
  | Formula.eq a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_trans (subst_encodeTerm_le v s a ha)
          (le_trans (Nat.left_le_pair _ _) (Nat.right_le_pair _ _))
      · exact le_trans (subst_encodeTerm_le v s b hb)
          (le_trans (Nat.right_le_pair _ _) (Nat.right_le_pair _ _))
  | Formula.bot, h => by cases h
  | Formula.imp a b, h => by
      rcases Bool.or_eq_true_iff.mp h with ha | hb
      · exact le_of_lt (lt_of_le_of_lt (subst_encodeForm_le v s a ha)
          (lt_natPair_left_of_pos (by omega)))
      · exact le_of_lt (lt_of_le_of_lt (subst_encodeForm_le v s b hb)
          (lt_natPair_right_of_pos (by omega)))
  | Formula.all u a, h => by
      rcases Bool.and_eq_true_iff.mp h with ⟨hne, ha⟩
      have huv : u ≠ v := fun he => by simp [he] at hne
      simp only [Formula.subst, huv, ↓reduceIte, encodeForm]
      exact le_of_lt (lt_of_le_of_lt (subst_encodeForm_le v s a ha)
        (lt_natPair_right_of_pos (by omega)))

/-! Sequence update `seqSet` and strong recursion for predicates. -/

private lemma seqGet_zero : ∀ i : ℕ, seqGet 0 i = 0
  | 0 => rfl
  | i + 1 => seqGet_zero i

private def seqSet : ℕ → ℕ → ℕ → ℕ
  | s, 0, val => Nat.pair val (Nat.unpair s).2
  | s, k + 1, val => Nat.pair (Nat.unpair s).1 (seqSet (Nat.unpair s).2 k val)

private lemma seqGet_seqSet (s k val : ℕ) :
    seqGet (seqSet s k val) = Function.update (seqGet s) k val := by
  ext i; induction k generalizing s i with
  | zero =>
      cases i with
      | zero => simp [seqSet, seqGet]
      | succ j => simp [seqSet, seqGet]
  | succ k ih =>
      cases i with
      | zero => simp [seqSet, seqGet]
      | succ j =>
          simp only [seqSet, seqGet, Nat.unpair_pair, ih]
          by_cases hjk : j = k
          · subst hjk; simp
          · have hne : j + 1 ≠ k + 1 := by omega
            rw [Function.update_of_ne hjk, Function.update_of_ne hne]; rfl

private lemma primrec_seqSet :
    Primrec fun p : ℕ =>
      seqSet (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
        (Nat.unpair (Nat.unpair p).2).2 := by
  have up1 : Primrec fun p : ℕ => (Nat.unpair p).1 := Primrec.fst.comp Primrec.unpair
  have up2 : Primrec fun p : ℕ => (Nat.unpair p).2 := Primrec.snd.comp Primrec.unpair
  have hs := up1
  have hk := up1.comp up2
  have hv := up2.comp up2
  have htailStep : Primrec fun q : ℕ × ℕ × ℕ => (Nat.unpair q.2.2).2 :=
    up2.comp (Primrec.snd.comp Primrec.snd)
  have htail : Primrec fun p : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (Nat.unpair p).1
        (fun _ z => (Nat.unpair z).2) (Nat.unpair (Nat.unpair p).2).1 :=
    Primrec.nat_rec' hk hs htailStep.to₂
  have hbase := Primrec₂.natPair.comp hv (up2.comp htail)
  have hidx : Primrec fun q : ℕ × ℕ × ℕ =>
      (Nat.unpair (Nat.unpair q.1).2).1 - 1 - q.2.1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_sub.comp (hk.comp Primrec.fst) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec fun q : ℕ × ℕ × ℕ =>
      Nat.pair (seqGet (Nat.unpair q.1).1
        ((Nat.unpair (Nat.unpair q.1).2).1 - 1 - q.2.1)) q.2.2 :=
    Primrec₂.natPair.comp (primrec_seqGet.comp (hs.comp Primrec.fst) hidx)
      (Primrec.snd.comp Primrec.snd)
  refine (Primrec.nat_rec' hk hbase hstep.to₂).of_eq fun p => ?_
  dsimp only
  generalize (Nat.unpair p).1 = s
  generalize (Nat.unpair (Nat.unpair p).2).1 = k
  generalize (Nat.unpair (Nat.unpair p).2).2 = val
  have hsh : ∀ m t,
      Nat.rec (motive := fun _ => ℕ) (Nat.unpair t).2 (fun _ z => (Nat.unpair z).2) m =
      (Nat.unpair (Nat.rec (motive := fun _ => ℕ) t (fun _ z => (Nat.unpair z).2) m)).2 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ihm => intro t; exact congr_arg (fun z => (Nat.unpair z).2) (ihm t)
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [seqSet, ← ih (Nat.unpair s).2, ← hsh k s]
      set b0 := Nat.pair val
        (Nat.unpair (Nat.rec (Nat.unpair s).2 (fun _ z => (Nat.unpair z).2) k)).2
      have hsub : ∀ r ≤ k,
          Nat.rec (motive := fun _ => ℕ) b0
            (fun j acc => Nat.pair (seqGet s (k - j)) acc) r =
          Nat.rec (motive := fun _ => ℕ) b0
            (fun j acc => Nat.pair (seqGet (Nat.unpair s).2 (k - 1 - j)) acc) r := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ihr =>
            intro hr
            change Nat.pair (seqGet s (k - r)) _ =
              Nat.pair (seqGet (Nat.unpair s).2 (k - 1 - r)) _
            rw [ihr (by omega), show k - r = (k - 1 - r) + 1 by omega, seqGet]
      simp only [Nat.add_sub_cancel, Nat.sub_self]
      rw [hsub k le_rfl]; rfl

private lemma recIn_seqSet {A : Set ℕ} {fs fk fv : ℕ → ℕ}
    (hs : RecIn A fs) (hk : RecIn A fk) (hv : RecIn A fv) :
    RecIn A (fun x => seqSet (fs x) (fk x) (fv x)) :=
  recIn_congr (recIn_comp (recIn_of_primrec A primrec_seqSet)
    (recIn_pair hs (recIn_pair hk hv))) fun x => by
    simp only [Nat.unpair_pair]

private lemma recIn_seqGet {A : Set ℕ} {fs fk : ℕ → ℕ}
    (hs : RecIn A fs) (hk : RecIn A fk) :
    RecIn A (fun x => seqGet (fs x) (fk x)) :=
  recIn_prim₂ primrec_seqGet hs hk

private lemma recPredIn_strongRec {A : Set ℕ} {step : ℕ → ℕ → ℕ → Bool}
    (hstep : RecPredIn A (fun q =>
      step (Nat.unpair q).1 (Nat.unpair (Nat.unpair q).2).1
        (Nat.unpair (Nat.unpair q).2).2))
    (p : ℕ → ℕ → Bool)
    (hp : ∀ a k hist,
      (∀ i < k, (seqGet hist i == 1) = p a i) → step a k hist = p a k) :
    RecPredIn A (fun z => p (Nat.unpair z).1 (Nat.unpair z).2) := by
  have hr := recIn_strongRec (step := fun a k hist => if step a k hist then 1 else 0)
    hstep (fun a k => if p a k then 1 else 0) fun a k hist h => by
      have h' : ∀ i < k, (seqGet hist i == 1) = p a i := fun i hi => by
        rw [h i hi]; cases p a i <;> rfl
      rw [hp a k hist h']
  exact hr

private lemma recPredIn_strongRec1 {A : Set ℕ} {step : ℕ → ℕ → Bool}
    (hstep : RecPredIn A (fun q => step (Nat.unpair q).1 (Nat.unpair q).2))
    (p : ℕ → Bool)
    (hp : ∀ k hist, (∀ i < k, (seqGet hist i == 1) = p i) → step k hist = p k) :
    RecPredIn A p := by
  have h2 := recPredIn_strongRec (A := A) (step := fun _ k hist => step k hist)
    (recPredIn_comp hstep (recIn_snd A)) (fun _ k => p k) (fun _ => hp)
  exact recPredIn_congr (recPredIn_comp h2 (recIn_pair (recIn_const A 0) (recIn_id A)))
    fun k => by simp only [Nat.unpair_pair]

private lemma recIn_of_total_rfind {A : Set ℕ} {p : ℕ → ℕ → Bool}
    (hp : RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2))
    (htot : ∀ x : ℕ, ∃ w : ℕ, p x w = true) :
    ∃ g : ℕ → ℕ, RecIn A g ∧ ∀ x : ℕ, p x (g x) = true ∧ ∀ u < g x, p x u = false := by
  have hpr : PartRecIn A (fun x => Nat.rfind fun w => Part.some (p x w)) :=
    partRecIn_rfindPred hp
  let q : ℕ → ℕ →. Bool := fun x w => Part.some (p x w)
  have hdom : ∀ x, (Nat.rfind (q x)).Dom := fun x =>
    let ⟨w, hw⟩ := htot x
    ⟨w, Part.mem_some_iff.mpr hw.symm, fun _ _ => trivial⟩
  refine ⟨fun x => (Nat.rfind (q x)).get (hdom x), ?_, fun x => ?_⟩
  · exact partRecIn_congr hpr fun x => Part.eq_some_iff.mpr (Part.get_mem (hdom x))
  · have hmem : (Nat.rfind (q x)).get (hdom x) ∈ Nat.rfind (q x) := Part.get_mem (hdom x)
    rcases Nat.mem_rfind.mp hmem with ⟨ht, hf⟩
    exact ⟨(Part.mem_some_iff.mp ht).symm, fun _ hu => (Part.mem_some_iff.mp (hf hu)).symm⟩

/-! Code-level constructors, destructors, and computable syntax predicates. -/

private def cTag (c : ℕ) : ℕ := (Nat.unpair c).1
private def cArg (c : ℕ) : ℕ := (Nat.unpair c).2
private def cL (c : ℕ) : ℕ := (Nat.unpair (Nat.unpair c).2).1
private def cR (c : ℕ) : ℕ := (Nat.unpair (Nat.unpair c).2).2

private def varC (v : ℕ) : ℕ := Nat.pair 0 v
private def zeroC : ℕ := Nat.pair 1 0
private def succC (t : ℕ) : ℕ := Nat.pair 2 t
private def addC (a b : ℕ) : ℕ := Nat.pair 3 (Nat.pair a b)
private def mulC (a b : ℕ) : ℕ := Nat.pair 4 (Nat.pair a b)

private def eqC (a b : ℕ) : ℕ := Nat.pair 0 (Nat.pair a b)
private def botC : ℕ := Nat.pair 1 0
private def impC (a b : ℕ) : ℕ := Nat.pair 2 (Nat.pair a b)
private def allC (v a : ℕ) : ℕ := Nat.pair 3 (Nat.pair v a)
private def negC (a : ℕ) : ℕ := impC a botC
private def orC (a b : ℕ) : ℕ := impC (negC a) b
private def andC (a b : ℕ) : ℕ := negC (impC a (negC b))
private def exC (v a : ℕ) : ℕ := negC (allC v (negC a))
private def termLtC (s t w : ℕ) : ℕ := exC w (eqC (addC (succC s) (varC w)) t)
private def bddAllC (v t w a : ℕ) : ℕ := allC v (impC (termLtC (varC v) t w) a)
private def bddExC (v t w a : ℕ) : ℕ := exC v (andC (termLtC (varC v) t w) a)

private lemma negC_lt (a : ℕ) : a < negC a := lt_natPair_left_of_pos (by omega)
private lemma orC_lt_left (a b : ℕ) : a < orC a b :=
  lt_trans (negC_lt a) (lt_natPair_left_of_pos (by omega))
private lemma orC_lt_right (a b : ℕ) : b < orC a b := lt_natPair_right_of_pos (by omega)
private lemma andC_lt_left (a b : ℕ) : a < andC a b :=
  lt_trans (lt_natPair_left_of_pos (by omega)) (negC_lt _)
private lemma andC_lt_right (a b : ℕ) : b < andC a b :=
  lt_trans (negC_lt b) (lt_trans (lt_natPair_right_of_pos (by omega)) (negC_lt _))
private lemma exC_lt (v a : ℕ) : a < exC v a :=
  lt_trans (negC_lt a) (lt_trans (lt_natPair_right_of_pos (by omega)) (negC_lt _))
private lemma bddAllC_lt (v t w a : ℕ) : a < bddAllC v t w a :=
  lt_trans (lt_natPair_right_of_pos (by omega)) (lt_natPair_right_of_pos (by omega))
private lemma bddExC_lt (v t w a : ℕ) : a < bddExC v t w a :=
  lt_trans (andC_lt_right _ a) (exC_lt v _)

private def orL (c : ℕ) : ℕ := cL (cL c)
private def orR (c : ℕ) : ℕ := cR c
private def andL (c : ℕ) : ℕ := cL (cL c)
private def andR (c : ℕ) : ℕ := cL (cR (cL c))
private def exV (c : ℕ) : ℕ := cL (cL c)
private def exB (c : ℕ) : ℕ := cL (cR (cL c))
private def baV (c : ℕ) : ℕ := cL c
private def baW (c : ℕ) : ℕ := exV (cL (cR c))
private def baT (c : ℕ) : ℕ := cR (exB (cL (cR c)))
private def baF (c : ℕ) : ℕ := cR (cR c)
private def beV (c : ℕ) : ℕ := exV c
private def beW (c : ℕ) : ℕ := exV (andL (exB c))
private def beT (c : ℕ) : ℕ := cR (exB (andL (exB c)))
private def beF (c : ℕ) : ℕ := andR (exB c)

private lemma primrec_cTag : Primrec cTag := Primrec.fst.comp Primrec.unpair
private lemma primrec_cArg : Primrec cArg := Primrec.snd.comp Primrec.unpair
private lemma primrec_cL : Primrec cL := primrec_cTag.comp primrec_cArg
private lemma primrec_cR : Primrec cR := primrec_cArg.comp primrec_cArg

private lemma rTag {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => cTag (f x)) :=
  recIn_comp (recIn_of_primrec A primrec_cTag) hf
private lemma rArg {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => cArg (f x)) :=
  recIn_comp (recIn_of_primrec A primrec_cArg) hf
private lemma rL {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => cL (f x)) :=
  recIn_comp (recIn_of_primrec A primrec_cL) hf
private lemma rR {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => cR (f x)) :=
  recIn_comp (recIn_of_primrec A primrec_cR) hf

private lemma rNeg {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => negC (f x)) :=
  recIn_pair (recIn_const A 2) (recIn_pair hf (recIn_const A botC))
private lemma rImp {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun x => impC (f x) (g x)) :=
  recIn_pair (recIn_const A 2) (recIn_pair hf hg)
private lemma rAll {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun x => allC (f x) (g x)) :=
  recIn_pair (recIn_const A 3) (recIn_pair hf hg)
private lemma rEq {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun x => eqC (f x) (g x)) :=
  recIn_pair (recIn_const A 0) (recIn_pair hf hg)
private lemma rOr {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun x => orC (f x) (g x)) := rImp (rNeg hf) hg
private lemma rAnd {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun x => andC (f x) (g x)) := rNeg (rImp hf (rNeg hg))
private lemma rEx {A : Set ℕ} {f g : ℕ → ℕ} (hf : RecIn A f) (hg : RecIn A g) :
    RecIn A (fun x => exC (f x) (g x)) := rNeg (rAll hf (rNeg hg))
private lemma rTermLtVar {A : Set ℕ} {fv ft fw : ℕ → ℕ}
    (hv : RecIn A fv) (ht : RecIn A ft) (hw : RecIn A fw) :
    RecIn A (fun x => termLtC (varC (fv x)) (ft x) (fw x)) :=
  rEx hw (rEq (recIn_pair (recIn_const A 3) (recIn_pair
    (recIn_pair (recIn_const A 2) (recIn_pair (recIn_const A 0) hv))
    (recIn_pair (recIn_const A 0) hw))) ht)
private lemma rBddAll {A : Set ℕ} {fv ft fw fa : ℕ → ℕ}
    (hv : RecIn A fv) (ht : RecIn A ft) (hw : RecIn A fw) (ha : RecIn A fa) :
    RecIn A (fun x => bddAllC (fv x) (ft x) (fw x) (fa x)) :=
  rAll hv (rImp (rTermLtVar hv ht hw) ha)
private lemma rBddEx {A : Set ℕ} {fv ft fw fa : ℕ → ℕ}
    (hv : RecIn A fv) (ht : RecIn A ft) (hw : RecIn A fw) (ha : RecIn A fa) :
    RecIn A (fun x => bddExC (fv x) (ft x) (fw x) (fa x)) :=
  rEx hv (rAnd (rTermLtVar hv ht hw) ha)

private lemma cArg_lt_of_tag {c k : ℕ} (ht : cTag c = k) (hk : 0 < k) : cArg c < c :=
  calc cArg c < Nat.pair k (cArg c) := lt_natPair_of_pos hk
    _ = c := by rw [← ht]; exact Nat.pair_unpair c

private lemma pair_tag_lr (c : ℕ) : Nat.pair (cTag c) (Nat.pair (cL c) (cR c)) = c := by
  unfold cTag cL cR; rw [Nat.pair_unpair, Nat.pair_unpair]

private lemma cL_lt_of_tag {c k : ℕ} (ht : cTag c = k) (hk : 0 < k) : cL c < c :=
  calc cL c ≤ Nat.pair (cL c) (cR c) := Nat.left_le_pair _ _
    _ = cArg c := Nat.pair_unpair _
    _ < c := cArg_lt_of_tag ht hk

private lemma cR_lt_of_tag {c k : ℕ} (ht : cTag c = k) (hk : 0 < k) : cR c < c :=
  calc cR c ≤ Nat.pair (cL c) (cR c) := Nat.right_le_pair _ _
    _ = cArg c := Nat.pair_unpair _
    _ < c := cArg_lt_of_tag ht hk

private lemma rBaV {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => baV (f x)) :=
  rL hf
private lemma rBaW {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => baW (f x)) :=
  rL (rL (rL (rR hf)))
private lemma rBaT {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => baT (f x)) :=
  rR (rL (rR (rL (rL (rR hf)))))
private lemma rBaF {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => baF (f x)) :=
  rR (rR hf)
private lemma rBeV {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => beV (f x)) :=
  rL (rL hf)
private lemma rBeW {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => beW (f x)) :=
  rL (rL (rL (rL (rL (rR (rL hf))))))
private lemma rBeT {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => beT (f x)) :=
  rR (rL (rR (rL (rL (rL (rL (rR (rL hf))))))))
private lemma rBeF {A : Set ℕ} {f : ℕ → ℕ} (hf : RecIn A f) : RecIn A (fun x => beF (f x)) :=
  rL (rR (rL (rL (rR (rL hf)))))

private lemma encodeForm_derived :
    (∀ φ, encodeForm φ.neg = negC (encodeForm φ)) ∧
    (∀ φ ψ, encodeForm (Formula.or φ ψ) = orC (encodeForm φ) (encodeForm ψ)) ∧
    (∀ φ ψ, encodeForm (Formula.and φ ψ) = andC (encodeForm φ) (encodeForm ψ)) ∧
    (∀ v φ, encodeForm (Formula.ex v φ) = exC v (encodeForm φ)) ∧
    (∀ v t w φ, encodeForm (Formula.bddAll v t w φ) =
      bddAllC v (encodeTerm t) w (encodeForm φ)) ∧
    (∀ v t w φ, encodeForm (Formula.bddEx v t w φ) =
      bddExC v (encodeTerm t) w (encodeForm φ)) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

private lemma destruct_derived :
    (∀ a b, orL (orC a b) = a ∧ orR (orC a b) = b) ∧
    (∀ a b, andL (andC a b) = a ∧ andR (andC a b) = b) ∧
    (∀ v a, exV (exC v a) = v ∧ exB (exC v a) = a) ∧
    (∀ v t w a, baV (bddAllC v t w a) = v ∧ baT (bddAllC v t w a) = t ∧
      baW (bddAllC v t w a) = w ∧ baF (bddAllC v t w a) = a) ∧
    (∀ v t w a, beV (bddExC v t w a) = v ∧ beT (bddExC v t w a) = t ∧
      beW (bddExC v t w a) = w ∧ beF (bddExC v t w a) = a) := by
  have hlr : ∀ x y k, cL (Nat.pair k (Nat.pair x y)) = x ∧
      cR (Nat.pair k (Nat.pair x y)) = y :=
    fun _ _ _ => ⟨by simp [cL], by simp [cR]⟩
  have hor : ∀ a b, orL (orC a b) = a ∧ orR (orC a b) = b := fun a b => by
    simp only [orL, orR, orC, negC, impC, (hlr _ _ _).1, (hlr _ _ _).2, and_self]
  have hand : ∀ a b, andL (andC a b) = a ∧ andR (andC a b) = b := fun a b => by
    simp only [andL, andR, andC, negC, impC, (hlr _ _ _).1, (hlr _ _ _).2, and_self]
  have hex : ∀ v a, exV (exC v a) = v ∧ exB (exC v a) = a := fun v a => by
    simp only [exV, exB, exC, negC, impC, allC, (hlr _ _ _).1, (hlr _ _ _).2, and_self]
  have hba : ∀ v t w a, baV (bddAllC v t w a) = v ∧ baT (bddAllC v t w a) = t ∧
      baW (bddAllC v t w a) = w ∧ baF (bddAllC v t w a) = a := fun v t w a => by
    simp only [baV, baT, baW, baF, bddAllC, termLtC, allC, impC, eqC,
      (hex _ _).1, (hex _ _).2, (hlr _ _ _).1, (hlr _ _ _).2, and_self]
  have hbe : ∀ v t w a, beV (bddExC v t w a) = v ∧ beT (bddExC v t w a) = t ∧
      beW (bddExC v t w a) = w ∧ beF (bddExC v t w a) = a := fun v t w a => by
    simp only [beV, beT, beW, beF, bddExC, termLtC, eqC, (hex _ _).1, (hex _ _).2,
      (hand _ _).1, (hand _ _).2, (hlr _ _ _).2, and_self]
  exact ⟨hor, hand, hex, hba, hbe⟩

/-! `numeralC`, `isTermC`, `isFormC`, `hasVarC`, `hasFreeC`, `substTermC`, `substFormC`,
`freeForC`, `evalTermC`. -/

private def numeralC : ℕ → ℕ
  | 0 => zeroC
  | n + 1 => succC (numeralC n)

private lemma numeralC_eq (n : ℕ) : numeralC n = encodeTerm (numeral n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congr_arg succC ih

private lemma crec_numeralC : CRec numeralC := fun A => by
  have h : Primrec numeralC :=
    (Primrec.nat_rec' Primrec.id (Primrec.const zeroC)
      (Primrec₂.natPair.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun n => by
        induction n with
        | zero => rfl
        | succ n ih => exact congr_arg succC ih
  exact recIn_of_primrec A h

private noncomputable def isTermC (c : ℕ) : Bool :=
  if ∃ t : Term, encodeTerm t = c then true else false

private lemma isTermC_iff (c : ℕ) : isTermC c = true ↔ ∃ t : Term, encodeTerm t = c := by
  simp [isTermC]

private lemma crec_isTermC : CRecPred isTermC := fun A => by
  refine recPredIn_strongRec1 (step := fun c h =>
    (cTag c == 0) || (c == zeroC) || ((cTag c == 2) && (seqGet h (cArg c) == 1)) ||
    (((cTag c == 3) || (cTag c == 4)) && (seqGet h (cL c) == 1) && (seqGet h (cR c) == 1)))
    ?_ isTermC fun c h ih => ?_
  · have hc := recIn_fst A; have hh := recIn_snd A
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    exact recPredIn_or (recPredIn_or (recPredIn_or
      (recPredIn_eq (rTag hc) (recIn_const A 0))
      (recPredIn_eq hc (recIn_const A zeroC)))
      (recPredIn_and (recPredIn_eq (rTag hc) (recIn_const A 2)) (g _ (rArg hc))))
      (recPredIn_and (recPredIn_and
        (recPredIn_or (recPredIn_eq (rTag hc) (recIn_const A 3))
          (recPredIn_eq (rTag hc) (recIn_const A 4)))
        (g _ (rL hc))) (g _ (rR hc)))
  · apply Bool.eq_iff_iff.mpr; rw [isTermC_iff]
    have hpair : Nat.pair (cTag c) (cArg c) = c := Nat.pair_unpair c
    have hsub : Nat.pair (cL c) (cR c) = cArg c := Nat.pair_unpair (cArg c)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro (((h0 | h1) | ⟨h2, ha⟩) | ⟨⟨h3 | h4, hl⟩, hr⟩)
      · exact ⟨Term.var (cArg c), by simp [encodeTerm, ← h0, hpair]⟩
      · exact ⟨Term.zero, h1.symm⟩
      · have hlt : cArg c < c := cArg_lt_of_tag h2 (by omega)
        obtain ⟨t, ht⟩ := (isTermC_iff _).mp ((ih _ hlt).symm.trans (beq_iff_eq.mpr ha))
        exact ⟨Term.succ t, by simp [encodeTerm, ht, ← h2, hpair]⟩
      · have hl1 : cL c < c := cL_lt_of_tag h3 (by omega)
        have hr1 : cR c < c := cR_lt_of_tag h3 (by omega)
        obtain ⟨a, ha⟩ := (isTermC_iff _).mp ((ih _ hl1).symm.trans (beq_iff_eq.mpr hl))
        obtain ⟨b, hb⟩ := (isTermC_iff _).mp ((ih _ hr1).symm.trans (beq_iff_eq.mpr hr))
        exact ⟨Term.add a b, by simp [encodeTerm, ha, hb, hsub, ← h3, hpair]⟩
      · have hl1 : cL c < c := cL_lt_of_tag h4 (by omega)
        have hr1 : cR c < c := cR_lt_of_tag h4 (by omega)
        obtain ⟨a, ha⟩ := (isTermC_iff _).mp ((ih _ hl1).symm.trans (beq_iff_eq.mpr hl))
        obtain ⟨b, hb⟩ := (isTermC_iff _).mp ((ih _ hr1).symm.trans (beq_iff_eq.mpr hr))
        exact ⟨Term.mul a b, by simp [encodeTerm, ha, hb, hsub, ← h4, hpair]⟩
    · rintro ⟨t, rfl⟩
      cases t with
      | var v => exact Or.inl (Or.inl (Or.inl (by simp [encodeTerm, cTag])))
      | zero => exact Or.inl (Or.inl (Or.inr rfl))
      | succ a =>
          refine Or.inl (Or.inr ⟨by simp [encodeTerm, cTag], beq_iff_eq.mp ?_⟩)
          have hlt : encodeTerm a < encodeTerm (Term.succ a) := lt_natPair_of_pos (by omega)
          simp only [encodeTerm, cArg, Nat.unpair_pair] at ih ⊢
          exact (ih _ hlt).trans ((isTermC_iff _).mpr ⟨a, rfl⟩)
      | add a b =>
          have hl : encodeTerm a < encodeTerm (Term.add a b) := lt_natPair_left_of_pos (by omega)
          have hr : encodeTerm b < encodeTerm (Term.add a b) := lt_natPair_right_of_pos (by omega)
          refine Or.inr ⟨⟨Or.inl (by simp [encodeTerm, cTag]), beq_iff_eq.mp ?_⟩, beq_iff_eq.mp ?_⟩
          · simp only [encodeTerm, cL, Nat.unpair_pair]
            exact (ih _ hl).trans ((isTermC_iff _).mpr ⟨a, rfl⟩)
          · simp only [encodeTerm, cR, Nat.unpair_pair]
            exact (ih _ hr).trans ((isTermC_iff _).mpr ⟨b, rfl⟩)
      | mul a b =>
          have hl : encodeTerm a < encodeTerm (Term.mul a b) := lt_natPair_left_of_pos (by omega)
          have hr : encodeTerm b < encodeTerm (Term.mul a b) := lt_natPair_right_of_pos (by omega)
          refine Or.inr ⟨⟨Or.inr (by simp [encodeTerm, cTag]), beq_iff_eq.mp ?_⟩, beq_iff_eq.mp ?_⟩
          · simp only [encodeTerm, cL, Nat.unpair_pair]
            exact (ih _ hl).trans ((isTermC_iff _).mpr ⟨a, rfl⟩)
          · simp only [encodeTerm, cR, Nat.unpair_pair]
            exact (ih _ hr).trans ((isTermC_iff _).mpr ⟨b, rfl⟩)

private noncomputable def isFormC (c : ℕ) : Bool :=
  if ∃ φ : Formula, encodeForm φ = c then true else false

private lemma isFormC_iff (c : ℕ) : isFormC c = true ↔ ∃ φ : Formula, encodeForm φ = c := by
  simp [isFormC]

private lemma crec_isFormC : CRecPred isFormC := fun A => by
  refine recPredIn_strongRec1 (step := fun c h =>
    ((cTag c == 0) && isTermC (cL c) && isTermC (cR c)) ||
    (c == botC) ||
    ((cTag c == 2) && (seqGet h (cL c) == 1) && (seqGet h (cR c) == 1)) ||
    ((cTag c == 3) && (seqGet h (cR c) == 1)))
    ?_ isFormC fun c h ih => ?_
  · have hc := recIn_fst A; have hh := recIn_snd A
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    exact recPredIn_or (recPredIn_or (recPredIn_or
      (recPredIn_and (recPredIn_and (recPredIn_eq (rTag hc) (recIn_const A 0))
        (recPredIn_comp (crec_isTermC A) (rL hc))) (recPredIn_comp (crec_isTermC A) (rR hc)))
      (recPredIn_eq hc (recIn_const A botC)))
      (recPredIn_and (recPredIn_and (recPredIn_eq (rTag hc) (recIn_const A 2))
        (g _ (rL hc))) (g _ (rR hc))))
      (recPredIn_and (recPredIn_eq (rTag hc) (recIn_const A 3)) (g _ (rR hc)))
  · apply Bool.eq_iff_iff.mpr; rw [isFormC_iff]
    have hpair : Nat.pair (cTag c) (cArg c) = c := Nat.pair_unpair c
    have hsub : Nat.pair (cL c) (cR c) = cArg c := Nat.pair_unpair (cArg c)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isTermC_iff]
    constructor
    · rintro (((⟨⟨h0, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩ | h1) | ⟨⟨h2, hl⟩, hr⟩) | ⟨h3, hr⟩)
      · exact ⟨Formula.eq a b, by simp [encodeForm, ha, hb, hsub, ← h0, hpair]⟩
      · exact ⟨Formula.bot, h1.symm⟩
      · have hl1 : cL c < c := cL_lt_of_tag h2 (by omega)
        have hr1 : cR c < c := cR_lt_of_tag h2 (by omega)
        obtain ⟨a, ha⟩ := (isFormC_iff _).mp ((ih _ hl1).symm.trans (beq_iff_eq.mpr hl))
        obtain ⟨b, hb⟩ := (isFormC_iff _).mp ((ih _ hr1).symm.trans (beq_iff_eq.mpr hr))
        exact ⟨Formula.imp a b, by simp [encodeForm, ha, hb, hsub, ← h2, hpair]⟩
      · have hr1 : cR c < c := cR_lt_of_tag h3 (by omega)
        obtain ⟨a, ha⟩ := (isFormC_iff _).mp ((ih _ hr1).symm.trans (beq_iff_eq.mpr hr))
        exact ⟨Formula.all (cL c) a, by simp [encodeForm, ha, hsub, ← h3, hpair]⟩
    · rintro ⟨φ, rfl⟩
      cases φ with
      | eq a b =>
          exact Or.inl (Or.inl (Or.inl
            ⟨⟨by simp [encodeForm, cTag], ⟨a, by simp [encodeForm, cL]⟩⟩,
             ⟨b, by simp [encodeForm, cR]⟩⟩))
      | bot => exact Or.inl (Or.inl (Or.inr rfl))
      | imp a b =>
          have hl : encodeForm a < encodeForm (Formula.imp a b) := lt_natPair_left_of_pos (by omega)
          have hr : encodeForm b < encodeForm (Formula.imp a b) :=
            lt_natPair_right_of_pos (by omega)
          refine Or.inl (Or.inr ⟨⟨by simp [encodeForm, cTag], beq_iff_eq.mp ?_⟩, beq_iff_eq.mp ?_⟩)
          · simp only [encodeForm, cL, Nat.unpair_pair]
            exact (ih _ hl).trans ((isFormC_iff _).mpr ⟨a, rfl⟩)
          · simp only [encodeForm, cR, Nat.unpair_pair]
            exact (ih _ hr).trans ((isFormC_iff _).mpr ⟨b, rfl⟩)
      | all v a =>
          have hr : encodeForm a < encodeForm (Formula.all v a) :=
            lt_natPair_right_of_pos (by omega)
          refine Or.inr ⟨by simp [encodeForm, cTag], beq_iff_eq.mp ?_⟩
          simp only [encodeForm, cR, Nat.unpair_pair]
          exact (ih _ hr).trans ((isFormC_iff _).mpr ⟨a, rfl⟩)

/-- Helper eliminating repetition: any function defined on `Term` by recursion on `encodeTerm`
via a uniform step is `CRec` and agrees with the `Term` operation! -/
private noncomputable def decTerm (c : ℕ) : Option Term :=
  if h : ∃ t : Term, encodeTerm t = c then some h.choose else none

private lemma decTerm_encode (t : Term) : decTerm (encodeTerm t) = some t := by
  have hex : ∃ t', encodeTerm t' = encodeTerm t := ⟨t, rfl⟩
  rw [decTerm, dif_pos hex]
  exact congr_arg some (encodeTerm_injective hex.choose_spec)

private noncomputable def decForm (c : ℕ) : Option Formula :=
  if h : ∃ φ : Formula, encodeForm φ = c then some h.choose else none

private lemma decForm_encode (φ : Formula) : decForm (encodeForm φ) = some φ := by
  have hex : ∃ φ', encodeForm φ' = encodeForm φ := ⟨φ, rfl⟩
  rw [decForm, dif_pos hex]
  exact congr_arg some (encodeForm_injective hex.choose_spec)

private def hasVarStep (v c h : ℕ) : Bool :=
  if cTag c == 0 then cArg c == v
  else if cTag c == 2 then seqGet h (cArg c) == 1
  else if (cTag c == 3) || (cTag c == 4) then (seqGet h (cL c) == 1) || (seqGet h (cR c) == 1)
  else false

private noncomputable def hasVarC (v c : ℕ) : Bool :=
  match decTerm c with
  | some t => t.hasVar v
  | none => false

private lemma hasVarC_encode (v : ℕ) (t : Term) : hasVarC v (encodeTerm t) = t.hasVar v := by
  simp [hasVarC, decTerm_encode]

private lemma crec_hasVarC : CRecPred (fun p => hasVarC (Nat.unpair p).1 (Nat.unpair p).2) :=
  fun A => by
  -- Use direct strong recursion without `decTerm` on non-codes:
  have h1 : ∀ v c, isTermC c = false → hasVarC v c = false := fun v c hf => by
    have hne : ¬ ∃ t, encodeTerm t = c := fun h => by
      rw [(isTermC_iff c).mpr h] at hf; cases hf
    simp [hasVarC, decTerm, hne]
  refine recPredIn_strongRec (step := fun v c h => isTermC c && hasVarStep v c h) ?_ hasVarC
    fun v c h ih => ?_
  · have hv := recIn_fst A
    have hc := recIn_comp (recIn_fst A) (recIn_snd A)
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    exact recPredIn_and (recPredIn_comp (crec_isTermC A) hc)
      (recPredIn_ite (recPredIn_eq (rTag hc) (recIn_const A 0)) (recPredIn_eq (rArg hc) hv)
        (recPredIn_ite (recPredIn_eq (rTag hc) (recIn_const A 2)) (g _ (rArg hc))
          (recPredIn_ite (recPredIn_or (recPredIn_eq (rTag hc) (recIn_const A 3))
            (recPredIn_eq (rTag hc) (recIn_const A 4)))
            (recPredIn_or (g _ (rL hc)) (g _ (rR hc))) (recPredIn_const A false))))
  · cases htc : isTermC c with
    | false => simp [h1 v c htc]
    | true =>
        obtain ⟨t, rfl⟩ := (isTermC_iff c).mp htc
        rw [Bool.true_and, hasVarC_encode]
        cases t with
        | var u => simp [hasVarStep, encodeTerm, cTag, cArg, Term.hasVar]
        | zero => simp [hasVarStep, encodeTerm, cTag, Term.hasVar]
        | succ a =>
            have hlt : encodeTerm a < encodeTerm (Term.succ a) := lt_natPair_of_pos (by omega)
            simp [hasVarStep, encodeTerm, cTag, cArg, ih _ hlt, hasVarC_encode, Term.hasVar]
        | add a b =>
            have hl : encodeTerm a < encodeTerm (Term.add a b) :=
              lt_natPair_left_of_pos (by omega)
            have hr : encodeTerm b < encodeTerm (Term.add a b) :=
              lt_natPair_right_of_pos (by omega)
            simp [hasVarStep, encodeTerm, cTag, cL, cR, ih _ hl, ih _ hr,
              hasVarC_encode, Term.hasVar]
        | mul a b =>
            have hl : encodeTerm a < encodeTerm (Term.mul a b) :=
              lt_natPair_left_of_pos (by omega)
            have hr : encodeTerm b < encodeTerm (Term.mul a b) :=
              lt_natPair_right_of_pos (by omega)
            simp [hasVarStep, encodeTerm, cTag, cL, cR, ih _ hl, ih _ hr,
              hasVarC_encode, Term.hasVar]

private noncomputable def hasFreeC (v c : ℕ) : Bool :=
  match decForm c with
  | some φ => φ.hasFree v
  | none => false

private lemma hasFreeC_encode (v : ℕ) (φ : Formula) :
    hasFreeC v (encodeForm φ) = φ.hasFree v := by
  simp [hasFreeC, decForm_encode]

private lemma crec_hasFreeC : CRecPred (fun p => hasFreeC (Nat.unpair p).1 (Nat.unpair p).2) :=
  fun A => by
  refine recPredIn_strongRec (step := fun v c h =>
    isFormC c &&
      if cTag c == 0 then hasVarC v (cL c) || hasVarC v (cR c)
      else if cTag c == 2 then (seqGet h (cL c) == 1) || (seqGet h (cR c) == 1)
      else if cTag c == 3 then !(cL c == v) && (seqGet h (cR c) == 1)
      else false) ?_ hasFreeC fun v c h ih => ?_
  · have hv := recIn_fst A
    have hc := recIn_comp (recIn_fst A) (recIn_snd A)
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    exact recPredIn_and (recPredIn_comp (crec_isFormC A) hc)
      (recPredIn_ite (recPredIn_eq (rTag hc) (recIn_const A 0))
        (recPredIn_or (recPredIn_comp₂ (crec_hasVarC A) hv (rL hc))
          (recPredIn_comp₂ (crec_hasVarC A) hv (rR hc)))
        (recPredIn_ite (recPredIn_eq (rTag hc) (recIn_const A 2))
          (recPredIn_or (g _ (rL hc)) (g _ (rR hc)))
          (recPredIn_ite (recPredIn_eq (rTag hc) (recIn_const A 3))
            (recPredIn_and (recPredIn_not (recPredIn_eq (rL hc) hv)) (g _ (rR hc)))
            (recPredIn_const A false))))
  · cases hfc : isFormC c with
    | false =>
        have hne : ¬ ∃ φ, encodeForm φ = c := fun he => by
          rw [(isFormC_iff c).mpr he] at hfc; cases hfc
        simp [hasFreeC, decForm, hne]
    | true =>
        obtain ⟨φ, rfl⟩ := (isFormC_iff c).mp hfc
        rw [Bool.true_and, hasFreeC_encode]
        cases φ with
        | eq a b => simp [encodeForm, cTag, cL, cR, hasVarC_encode, Formula.hasFree]
        | bot => simp [encodeForm, cTag, Formula.hasFree]
        | imp a b =>
            have hl : encodeForm a < encodeForm (Formula.imp a b) :=
              lt_natPair_left_of_pos (by omega)
            have hr : encodeForm b < encodeForm (Formula.imp a b) :=
              lt_natPair_right_of_pos (by omega)
            simp [encodeForm, cTag, cL, cR, ih _ hl, ih _ hr,
              hasFreeC_encode, Formula.hasFree]
        | all u a =>
            have hr : encodeForm a < encodeForm (Formula.all u a) :=
              lt_natPair_right_of_pos (by omega)
            simp [encodeForm, cTag, cL, cR, ih _ hr, hasFreeC_encode, Formula.hasFree]

private noncomputable def isSentC (c : ℕ) : Bool :=
  isFormC c && bddAllNat (fun v => !(hasFreeC v c)) (c + 1)

private lemma isSentC_iff (c : ℕ) :
    isSentC c = true ↔ ∃ φ : Formula, encodeForm φ = c ∧ IsSentence φ := by
  simp only [isSentC, Bool.and_eq_true, isFormC_iff, bddAllNat_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨φ, rfl⟩, hall⟩
    refine ⟨φ, rfl, fun v => ?_⟩
    by_cases hv : v < encodeForm φ + 1
    · simpa [hasFreeC_encode] using hall v hv
    · apply Bool.eq_false_iff.mpr; intro hf
      have := hasFree_le_encodeForm v φ hf; omega
  · rintro ⟨φ, rfl, hs⟩
    exact ⟨⟨φ, rfl⟩, fun v _ => by rw [hasFreeC_encode, hs v]⟩

private lemma crec_isSentC : CRecPred isSentC := fun A =>
  recPredIn_and (crec_isFormC A) (recPredIn_bddAll
    (recPredIn_not (recPredIn_comp₂ (crec_hasFreeC A) (recIn_snd A) (recIn_fst A)))
    (recIn_prim₂ Primrec.nat_add (recIn_id A) (recIn_const A 1)))

private noncomputable def findFreeAux (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if hasFreeC k c then k else findFreeAux c k

private noncomputable def findFreeC (c : ℕ) : ℕ :=
  findFreeAux c (c + 1)

private lemma findFreeC_eq {v : ℕ} {φ : Formula}
    (hOne : IsOneVar v φ) (hFree : φ.hasFree v = true) :
    findFreeC (encodeForm φ) = v := by
  have hle : v ≤ encodeForm φ := hasFree_le_encodeForm v φ hFree
  have haux : ∀ k, (v < k → findFreeAux (encodeForm φ) k = v) ∧
      (k ≤ v → findFreeAux (encodeForm φ) k = 0) := by
    intro k; induction k with
    | zero => exact ⟨fun h => by omega, fun _ => rfl⟩
    | succ k ih =>
        simp only [findFreeAux, hasFreeC_encode]
        by_cases hkv : k = v
        · subst hkv; rw [if_pos hFree]; exact ⟨fun _ => rfl, fun h => by omega⟩
        · have hfk : φ.hasFree k = false :=
            Bool.eq_false_iff.mpr fun ht => hkv (hOne k ht)
          rw [hfk, if_neg Bool.false_ne_true]
          exact ⟨fun h => ih.1 (by omega), fun h => ih.2 (by omega)⟩
  exact (haux (encodeForm φ + 1)).1 (by omega)

private lemma crec_findFreeC : CRec findFreeC := fun A => by
  have haux : RecIn A (fun p => findFreeAux (Nat.unpair p).1 (Nat.unpair p).2) :=
    recIn_congr (recIn_prec (f := fun _ => 0)
      (g := fun c k prev => if hasFreeC k c then k else prev)
      (recIn_const A 0)
      (recIn_ite (recPredIn_comp₂ (crec_hasFreeC A)
          (recIn_comp (recIn_fst A) (recIn_snd A)) (recIn_fst A))
        (recIn_comp (recIn_fst A) (recIn_snd A))
        (recIn_comp (recIn_snd A) (recIn_snd A))))
      fun p => by
        generalize (Nat.unpair p).2 = k
        induction k with
        | zero => rfl
        | succ k ih => exact congr_arg (fun z => if hasFreeC k _ then k else z) ih
  exact recIn_congr (recIn_comp haux (recIn_pair (recIn_id A)
    (recIn_prim₂ Primrec.nat_add (recIn_id A) (recIn_const A 1))))
    fun c => by dsimp only [findFreeC]; rw [Nat.unpair_pair]

private noncomputable def substTermC (v cs ct : ℕ) : ℕ :=
  match decTerm cs, decTerm ct with
  | some s, some t => encodeTerm (Term.subst v s t)
  | _, _ => 0

private lemma substTermC_encode (v : ℕ) (s t : Term) :
    substTermC v (encodeTerm s) (encodeTerm t) = encodeTerm (Term.subst v s t) := by
  simp [substTermC, decTerm_encode]

private lemma decTerm_none_of_false {c : ℕ} (h : isTermC c = false) : decTerm c = none := by
  have hne : ¬ ∃ t, encodeTerm t = c := fun he => by
    rw [(isTermC_iff c).mpr he] at h; cases h
  simp [decTerm, hne]

private lemma decForm_none_of_false {c : ℕ} (h : isFormC c = false) : decForm c = none := by
  have hne : ¬ ∃ φ, encodeForm φ = c := fun he => by
    rw [(isFormC_iff c).mpr he] at h; cases h
  simp [decForm, hne]

private lemma crec_substTermC :
    CRec (fun p =>
      substTermC (Nat.unpair (Nat.unpair p).1).1 (Nat.unpair (Nat.unpair p).1).2
        (Nat.unpair p).2) := fun A => by
  refine recIn_strongRec (step := fun vs ct h =>
    if isTermC (Nat.unpair vs).2 && isTermC ct then
      if cTag ct == 0 then
        if cArg ct == (Nat.unpair vs).1 then (Nat.unpair vs).2 else varC (cArg ct)
      else if ct == zeroC then zeroC
      else if cTag ct == 2 then succC (seqGet h (cArg ct))
      else if cTag ct == 3 then addC (seqGet h (cL ct)) (seqGet h (cR ct))
      else mulC (seqGet h (cL ct)) (seqGet h (cR ct))
    else 0) ?_ (fun vs ct => substTermC (Nat.unpair vs).1 (Nat.unpair vs).2 ct)
    fun vs ct h ih => ?_
  · have hvs := recIn_fst A
    have hv := recIn_comp (recIn_fst A) hvs
    have hcs := recIn_comp (recIn_snd A) hvs
    have hct := recIn_comp (recIn_fst A) (recIn_snd A)
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have g := fun f (hf : RecIn A f) => recIn_seqGet hh hf
    exact recIn_ite (recPredIn_and (recPredIn_comp (crec_isTermC A) hcs)
        (recPredIn_comp (crec_isTermC A) hct))
      (recIn_ite (recPredIn_eq (rTag hct) (recIn_const A 0))
        (recIn_ite (recPredIn_eq (rArg hct) hv) hcs
          (recIn_pair (recIn_const A 0) (rArg hct)))
        (recIn_ite (recPredIn_eq hct (recIn_const A zeroC)) (recIn_const A zeroC)
          (recIn_ite (recPredIn_eq (rTag hct) (recIn_const A 2))
            (recIn_pair (recIn_const A 2) (g _ (rArg hct)))
            (recIn_ite (recPredIn_eq (rTag hct) (recIn_const A 3))
              (recIn_pair (recIn_const A 3) (recIn_pair (g _ (rL hct)) (g _ (rR hct))))
              (recIn_pair (recIn_const A 4) (recIn_pair (g _ (rL hct)) (g _ (rR hct))))))))
      (recIn_const A 0)
  · cases hcs : isTermC (Nat.unpair vs).2 with
    | false => simp [substTermC, decTerm_none_of_false hcs]
    | true =>
      cases hct : isTermC ct with
      | false => simp [substTermC, decTerm_none_of_false hct]
      | true =>
        obtain ⟨s, hs⟩ := (isTermC_iff _).mp hcs
        obtain ⟨t, rfl⟩ := (isTermC_iff _).mp hct
        simp only [Bool.and_self, ↓reduceIte, ← hs, substTermC_encode]
        have hsu : ∀ x, substTermC (Nat.unpair vs).1 (Nat.unpair vs).2 (encodeTerm x) =
            encodeTerm (Term.subst (Nat.unpair vs).1 s x) := fun x => by
          rw [← hs, substTermC_encode]
        cases t with
        | var u =>
            by_cases huv : u = (Nat.unpair vs).1 <;>
              simp [encodeTerm, cTag, cArg, Term.subst, varC, huv, hs]
        | zero => simp [encodeTerm, cTag, zeroC, Term.subst]
        | succ a =>
            have ha := (ih _ (lt_natPair_of_pos (by omega))).trans (hsu a)
            simp [encodeTerm, cTag, cArg, zeroC, Nat.pair_eq_pair, ha, Term.subst, succC]
        | add a b =>
            have ha := (ih _ (lt_natPair_left_of_pos (by omega))).trans (hsu a)
            have hb := (ih _ (lt_natPair_right_of_pos (by omega))).trans (hsu b)
            simp [encodeTerm, cTag, cL, cR, zeroC, Nat.pair_eq_pair, ha, hb,
              Term.subst, addC]
        | mul a b =>
            have ha := (ih _ (lt_natPair_left_of_pos (by omega))).trans (hsu a)
            have hb := (ih _ (lt_natPair_right_of_pos (by omega))).trans (hsu b)
            simp [encodeTerm, cTag, cL, cR, zeroC, Nat.pair_eq_pair, ha, hb,
              Term.subst, mulC]

private noncomputable def substFormC (v cs cf : ℕ) : ℕ :=
  match decTerm cs, decForm cf with
  | some s, some φ => encodeForm (Formula.subst v s φ)
  | _, _ => 0

private lemma substFormC_encode (v : ℕ) (s : Term) (φ : Formula) :
    substFormC v (encodeTerm s) (encodeForm φ) = encodeForm (Formula.subst v s φ) := by
  simp [substFormC, decTerm_encode, decForm_encode]

private lemma crec_substFormC :
    CRec (fun p =>
      substFormC (Nat.unpair (Nat.unpair p).1).1 (Nat.unpair (Nat.unpair p).1).2
        (Nat.unpair p).2) := fun A => by
  refine recIn_strongRec (step := fun vs cf h =>
    if isTermC (Nat.unpair vs).2 && isFormC cf then
      if cTag cf == 0 then
        eqC (substTermC (Nat.unpair vs).1 (Nat.unpair vs).2 (cL cf))
            (substTermC (Nat.unpair vs).1 (Nat.unpair vs).2 (cR cf))
      else if cf == botC then botC
      else if cTag cf == 2 then impC (seqGet h (cL cf)) (seqGet h (cR cf))
      else if cL cf == (Nat.unpair vs).1 then cf
      else allC (cL cf) (seqGet h (cR cf))
    else 0) ?_ (fun vs cf => substFormC (Nat.unpair vs).1 (Nat.unpair vs).2 cf)
    fun vs cf h ih => ?_
  · have hvs := recIn_fst A
    have hv := recIn_comp (recIn_fst A) hvs
    have hcs := recIn_comp (recIn_snd A) hvs
    have hcf := recIn_comp (recIn_fst A) (recIn_snd A)
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have stAt := fun f (hf : RecIn A f) => recIn_comp₃ (crec_substTermC A) hv hcs hf
    exact recIn_ite (recPredIn_and (recPredIn_comp (crec_isTermC A) hcs)
        (recPredIn_comp (crec_isFormC A) hcf))
      (recIn_ite (recPredIn_eq (rTag hcf) (recIn_const A 0))
        (rEq (stAt _ (rL hcf)) (stAt _ (rR hcf)))
        (recIn_ite (recPredIn_eq hcf (recIn_const A botC)) (recIn_const A botC)
          (recIn_ite (recPredIn_eq (rTag hcf) (recIn_const A 2))
            (rImp (recIn_seqGet hh (rL hcf)) (recIn_seqGet hh (rR hcf)))
            (recIn_ite (recPredIn_eq (rL hcf) hv) hcf
              (rAll (rL hcf) (recIn_seqGet hh (rR hcf)))))))
      (recIn_const A 0)
  · cases hcs : isTermC (Nat.unpair vs).2 with
    | false => simp [substFormC, decTerm_none_of_false hcs]
    | true =>
      cases hcf : isFormC cf with
      | false => simp [substFormC, decForm_none_of_false hcf]
      | true =>
        obtain ⟨s, hs⟩ := (isTermC_iff _).mp hcs
        obtain ⟨φ, rfl⟩ := (isFormC_iff _).mp hcf
        simp only [Bool.and_self, ↓reduceIte, ← hs, substFormC_encode]
        have hsu : ∀ ψ, substFormC (Nat.unpair vs).1 (Nat.unpair vs).2 (encodeForm ψ) =
            encodeForm (Formula.subst (Nat.unpair vs).1 s ψ) := fun ψ => by
          rw [← hs, substFormC_encode]
        cases φ with
        | eq a b =>
            simp [encodeForm, cTag, cL, cR, substTermC_encode, Formula.subst, eqC]
        | bot => simp [encodeForm, cTag, botC, Formula.subst]
        | imp a b =>
            have ha := (ih _ (lt_natPair_left_of_pos (by omega))).trans (hsu a)
            have hb := (ih _ (lt_natPair_right_of_pos (by omega))).trans (hsu b)
            simp [encodeForm, cTag, cL, cR, botC, Nat.pair_eq_pair, ha, hb,
              Formula.subst, impC]
        | all u a =>
            have ha := (ih _ (lt_natPair_right_of_pos (by omega))).trans (hsu a)
            by_cases huv : u = (Nat.unpair vs).1 <;>
              simp [encodeForm, cTag, cL, cR, botC, Nat.pair_eq_pair, huv, ha,
                Formula.subst, allC]

private noncomputable def freeForC (v cs cf : ℕ) : Bool :=
  match decTerm cs, decForm cf with
  | some s, some φ => Term.freeFor v s φ
  | _, _ => false

private lemma freeForC_encode (v : ℕ) (s : Term) (φ : Formula) :
    freeForC v (encodeTerm s) (encodeForm φ) = Term.freeFor v s φ := by
  simp [freeForC, decTerm_encode, decForm_encode]

private lemma crec_freeForC :
    CRecPred (fun p =>
      freeForC (Nat.unpair (Nat.unpair p).1).1 (Nat.unpair (Nat.unpair p).1).2
        (Nat.unpair p).2) := fun A => by
  refine recPredIn_strongRec (step := fun vs cf h =>
    isTermC (Nat.unpair vs).2 && isFormC cf &&
      if (cTag cf == 0) || (cf == botC) then true
      else if cTag cf == 2 then (seqGet h (cL cf) == 1) && (seqGet h (cR cf) == 1)
      else if cL cf == (Nat.unpair vs).1 then true
      else if hasFreeC (Nat.unpair vs).1 (cR cf) then
        !(hasVarC (cL cf) (Nat.unpair vs).2) && (seqGet h (cR cf) == 1)
      else true) ?_ (fun vs cf => freeForC (Nat.unpair vs).1 (Nat.unpair vs).2 cf)
    fun vs cf h ih => ?_
  · have hvs := recIn_fst A
    have hv := recIn_comp (recIn_fst A) hvs
    have hcs := recIn_comp (recIn_snd A) hvs
    have hcf := recIn_comp (recIn_fst A) (recIn_snd A)
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    have hfr := recPredIn_comp₂ (crec_hasFreeC A) hv (rR hcf)
    have hvr := recPredIn_comp₂ (crec_hasVarC A) (rL hcf) hcs
    exact recPredIn_and (recPredIn_and (recPredIn_comp (crec_isTermC A) hcs)
        (recPredIn_comp (crec_isFormC A) hcf))
      (recPredIn_ite (recPredIn_or (recPredIn_eq (rTag hcf) (recIn_const A 0))
          (recPredIn_eq hcf (recIn_const A botC))) (recPredIn_const A true)
        (recPredIn_ite (recPredIn_eq (rTag hcf) (recIn_const A 2))
          (recPredIn_and (g _ (rL hcf)) (g _ (rR hcf)))
          (recPredIn_ite (recPredIn_eq (rL hcf) hv) (recPredIn_const A true)
            (recPredIn_ite hfr (recPredIn_and (recPredIn_not hvr) (g _ (rR hcf)))
              (recPredIn_const A true)))))
  · cases hcs : isTermC (Nat.unpair vs).2 with
    | false => simp [freeForC, decTerm_none_of_false hcs]
    | true =>
      cases hcf : isFormC cf with
      | false => simp [freeForC, decForm_none_of_false hcf]
      | true =>
        obtain ⟨s, hs⟩ := (isTermC_iff _).mp hcs
        obtain ⟨φ, rfl⟩ := (isFormC_iff _).mp hcf
        simp only [Bool.and_self, Bool.true_and, ← hs, freeForC_encode]
        cases φ with
        | eq a b => simp [encodeForm, cTag, Term.freeFor]
        | bot => simp [encodeForm, botC, Term.freeFor]
        | imp a b =>
            have ha := (ih _ (lt_natPair_left_of_pos (by omega))).trans
              (by rw [← hs, freeForC_encode])
            have hb := (ih _ (lt_natPair_right_of_pos (by omega))).trans
              (by rw [← hs, freeForC_encode])
            simp [encodeForm, cTag, cL, cR, botC, Nat.pair_eq_pair, ha, hb, Term.freeFor]
        | all u a =>
            have ha := (ih _ (lt_natPair_right_of_pos (by omega))).trans
              (by rw [← hs, freeForC_encode])
            by_cases huv : u = (Nat.unpair vs).1
            · simp [encodeForm, cTag, cL, botC, Nat.pair_eq_pair, huv, Term.freeFor]
            · simp [encodeForm, cTag, cL, cR, botC, Nat.pair_eq_pair, huv,
                hasFreeC_encode, hasVarC_encode, ha, Term.freeFor]

private noncomputable def evalTermC (env c : ℕ) : ℕ :=
  match decTerm c with
  | some t => t.eval (seqGet env)
  | none => 0

private lemma evalTermC_encode (env : ℕ) (t : Term) :
    evalTermC env (encodeTerm t) = t.eval (seqGet env) := by
  simp [evalTermC, decTerm_encode]

private lemma crec_evalTermC : CRec (fun p => evalTermC (Nat.unpair p).1 (Nat.unpair p).2) :=
  fun A => by
  refine recIn_strongRec (step := fun env c h =>
    if isTermC c then
      if cTag c == 0 then seqGet env (cArg c)
      else if c == zeroC then 0
      else if cTag c == 2 then seqGet h (cArg c) + 1
      else if cTag c == 3 then seqGet h (cL c) + seqGet h (cR c)
      else seqGet h (cL c) * seqGet h (cR c)
    else 0) ?_ evalTermC fun env c h ih => ?_
  · have he := recIn_fst A
    have hc := recIn_comp (recIn_fst A) (recIn_snd A)
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have g := fun f (hf : RecIn A f) => recIn_seqGet hh hf
    exact recIn_ite (recPredIn_comp (crec_isTermC A) hc)
      (recIn_ite (recPredIn_eq (rTag hc) (recIn_const A 0)) (recIn_seqGet he (rArg hc))
        (recIn_ite (recPredIn_eq hc (recIn_const A zeroC)) (recIn_const A 0)
          (recIn_ite (recPredIn_eq (rTag hc) (recIn_const A 2))
            (recIn_prim₂ Primrec.nat_add (g _ (rArg hc)) (recIn_const A 1))
            (recIn_ite (recPredIn_eq (rTag hc) (recIn_const A 3))
              (recIn_prim₂ Primrec.nat_add (g _ (rL hc)) (g _ (rR hc)))
              (recIn_prim₂ Primrec.nat_mul (g _ (rL hc)) (g _ (rR hc)))))))
      (recIn_const A 0)
  · cases htc : isTermC c with
    | false => simp [evalTermC, decTerm_none_of_false htc]
    | true =>
      obtain ⟨t, rfl⟩ := (isTermC_iff c).mp htc
      rw [if_pos rfl, evalTermC_encode]
      cases t with
      | var u => simp [encodeTerm, cTag, cArg, Term.eval]
      | zero => simp [encodeTerm, cTag, zeroC, Term.eval]
      | succ a =>
          have ha := (ih _ (lt_natPair_of_pos (by omega))).trans (evalTermC_encode env a)
          simp [encodeTerm, cTag, cArg, zeroC, Nat.pair_eq_pair, ha, Term.eval]
      | add a b =>
          have ha := (ih _ (lt_natPair_left_of_pos (by omega))).trans (evalTermC_encode env a)
          have hb := (ih _ (lt_natPair_right_of_pos (by omega))).trans (evalTermC_encode env b)
          simp [encodeTerm, cTag, cL, cR, zeroC, Nat.pair_eq_pair, ha, hb, Term.eval]
      | mul a b =>
          have ha := (ih _ (lt_natPair_left_of_pos (by omega))).trans (evalTermC_encode env a)
          have hb := (ih _ (lt_natPair_right_of_pos (by omega))).trans (evalTermC_encode env b)
          simp [encodeTerm, cTag, cL, cR, zeroC, Nat.pair_eq_pair, ha, hb, Term.eval]

/-! Effective recognition of `BaseLogicalAxiom` and `LogicalAxiom`. -/

private def eqMatchTerm (s t : Term) : Term → Term → Prop
  | a1, a2 => (a1 = s ∧ a2 = t) ∨ a1 = a2 ∨
    match a1, a2 with
    | Term.succ b1, Term.succ b2 => eqMatchTerm s t b1 b2
    | Term.add b1 d1, Term.add b2 d2 => eqMatchTerm s t b1 b2 ∧ eqMatchTerm s t d1 d2
    | Term.mul b1 d1, Term.mul b2 d2 => eqMatchTerm s t b1 b2 ∧ eqMatchTerm s t d1 d2
    | _, _ => False

private lemma eqMatchTerm_complete (s t : Term) (v : ℕ) :
    ∀ r : Term, eqMatchTerm s t (Term.subst v s r) (Term.subst v t r)
  | Term.var u => by
      unfold eqMatchTerm
      by_cases huv : u = v
      · exact Or.inl ⟨by simp [Term.subst, huv], by simp [Term.subst, huv]⟩
      · exact Or.inr (Or.inl (by simp [Term.subst, huv]))
  | Term.zero => by unfold eqMatchTerm; exact Or.inr (Or.inl rfl)
  | Term.succ r => by
      unfold eqMatchTerm
      exact Or.inr (Or.inr (eqMatchTerm_complete s t v r))
  | Term.add a b => by
      unfold eqMatchTerm
      exact Or.inr (Or.inr ⟨eqMatchTerm_complete s t v a, eqMatchTerm_complete s t v b⟩)
  | Term.mul a b => by
      unfold eqMatchTerm
      exact Or.inr (Or.inr ⟨eqMatchTerm_complete s t v a, eqMatchTerm_complete s t v b⟩)

private lemma eqMatchTerm_sound (s t : Term) (w : ℕ) :
    ∀ a1 a2 : Term, encodeTerm a1 < w → eqMatchTerm s t a1 a2 →
      ∃ r : Term, Term.subst w s r = a1 ∧ Term.subst w t r = a2
  | a1, a2, hw, hm => by
      unfold eqMatchTerm at hm
      rcases hm with ⟨rfl, rfl⟩ | rfl | hsub
      · exact ⟨Term.var w, by simp [Term.subst]⟩
      · have hnw : a1.hasVar w = false :=
          Bool.eq_false_iff.mpr fun ht => by have := hasVar_le_encodeTerm w a1 ht; omega
        exact ⟨a1, term_subst_not_hasVar w s a1 hnw, term_subst_not_hasVar w t a1 hnw⟩
      · cases a1 <;> cases a2 <;> try exact hsub.elim
        case succ.succ b1 b2 =>
          have h1 : encodeTerm b1 < w := lt_trans (lt_natPair_of_pos (by omega)) hw
          obtain ⟨r, hr1, hr2⟩ := eqMatchTerm_sound s t w b1 b2 h1 hsub
          exact ⟨Term.succ r, congr_arg Term.succ hr1, congr_arg Term.succ hr2⟩
        case add.add b1 d1 b2 d2 =>
          have h1 : encodeTerm b1 < w := lt_trans (lt_natPair_left_of_pos (by omega)) hw
          have h2 : encodeTerm d1 < w := lt_trans (lt_natPair_right_of_pos (by omega)) hw
          obtain ⟨r1, hr1, hr1'⟩ := eqMatchTerm_sound s t w b1 b2 h1 hsub.1
          obtain ⟨r2, hr2, hr2'⟩ := eqMatchTerm_sound s t w d1 d2 h2 hsub.2
          exact ⟨Term.add r1 r2, congr_arg₂ Term.add hr1 hr2, congr_arg₂ Term.add hr1' hr2'⟩
        case mul.mul b1 d1 b2 d2 =>
          have h1 : encodeTerm b1 < w := lt_trans (lt_natPair_left_of_pos (by omega)) hw
          have h2 : encodeTerm d1 < w := lt_trans (lt_natPair_right_of_pos (by omega)) hw
          obtain ⟨r1, hr1, hr1'⟩ := eqMatchTerm_sound s t w b1 b2 h1 hsub.1
          obtain ⟨r2, hr2, hr2'⟩ := eqMatchTerm_sound s t w d1 d2 h2 hsub.2
          exact ⟨Term.mul r1 r2, congr_arg₂ Term.mul hr1 hr2, congr_arg₂ Term.mul hr1' hr2'⟩

private def eqMatchForm (s t : Term) : Formula → Formula → Prop
  | Formula.eq a1 b1, Formula.eq a2 b2 => eqMatchTerm s t a1 a2 ∧ eqMatchTerm s t b1 b2
  | Formula.bot, Formula.bot => True
  | Formula.imp a1 b1, Formula.imp a2 b2 => eqMatchForm s t a1 a2 ∧ eqMatchForm s t b1 b2
  | Formula.all u1 a1, Formula.all u2 a2 =>
      u1 = u2 ∧ (a1 = a2 ∨ (s.hasVar u1 = false ∧ t.hasVar u1 = false ∧ eqMatchForm s t a1 a2))
  | _, _ => False

private lemma eqMatchForm_iff (s t : Term) (ψ1 ψ2 : Formula) :
    eqMatchForm s t ψ1 ψ2 ↔
      ∃ (v : ℕ) (φ : Formula),
        Term.freeFor v s φ = true ∧ Term.freeFor v t φ = true ∧
        Formula.subst v s φ = ψ1 ∧ Formula.subst v t φ = ψ2 := by
  constructor
  · intro hm
    suffices ∀ (w : ℕ) (p1 p2 : Formula), encodeForm p1 < w → eqMatchForm s t p1 p2 →
        ∃ φ : Formula, Term.freeFor w s φ = true ∧ Term.freeFor w t φ = true ∧
          Formula.subst w s φ = p1 ∧ Formula.subst w t φ = p2 by
      obtain ⟨φ, h⟩ := this (encodeForm ψ1 + 1) ψ1 ψ2 (by omega) hm
      exact ⟨encodeForm ψ1 + 1, φ, h⟩
    intro w p1; induction p1 with
    | eq a1 b1 =>
        intro p2 hw h; cases p2 <;> try exact h.elim
        case eq a2 b2 =>
          have ha : encodeTerm a1 < w := lt_of_le_of_lt
            (le_trans (Nat.left_le_pair _ _) (Nat.right_le_pair _ _)) hw
          have hb : encodeTerm b1 < w := lt_of_le_of_lt
            (le_trans (Nat.right_le_pair _ _) (Nat.right_le_pair _ _)) hw
          obtain ⟨r1, h1, h1'⟩ := eqMatchTerm_sound s t w a1 a2 ha h.1
          obtain ⟨r2, h2, h2'⟩ := eqMatchTerm_sound s t w b1 b2 hb h.2
          exact ⟨Formula.eq r1 r2, rfl, rfl,
            congr_arg₂ Formula.eq h1 h2, congr_arg₂ Formula.eq h1' h2'⟩
    | bot =>
        intro p2 _ h; cases p2 <;> try exact h.elim
        exact ⟨Formula.bot, rfl, rfl, rfl, rfl⟩
    | imp a1 b1 ia ib =>
        intro p2 hw h; cases p2 <;> try exact h.elim
        case imp a2 b2 =>
          obtain ⟨α, ha1, ha2, ha3, ha4⟩ :=
            ia a2 (lt_trans (lt_natPair_left_of_pos (by omega)) hw) h.1
          obtain ⟨β, hb1, hb2, hb3, hb4⟩ :=
            ib b2 (lt_trans (lt_natPair_right_of_pos (by omega)) hw) h.2
          exact ⟨Formula.imp α β, by simp [Term.freeFor, ha1, hb1],
            by simp [Term.freeFor, ha2, hb2],
            congr_arg₂ Formula.imp ha3 hb3, congr_arg₂ Formula.imp ha4 hb4⟩
    | all u1 a1 ia =>
        intro p2 hw h; cases p2 <;> try exact h.elim
        case all u2 a2 =>
          have huw : u1 ≠ w := by
            have : u1 < encodeForm (Formula.all u1 a1) := lt_natPair_left_of_pos (by omega)
            omega
          have haw : encodeForm a1 < w := lt_trans (lt_natPair_right_of_pos (by omega)) hw
          rcases h with ⟨rfl, rfl | ⟨hsu, htu, hm1⟩⟩
          · have hnf : a1.hasFree w = false :=
              Bool.eq_false_iff.mpr fun ht => by have := hasFree_le_encodeForm w a1 ht; omega
            exact ⟨Formula.all u1 a1, by simp [Term.freeFor, huw, hnf],
              by simp [Term.freeFor, huw, hnf],
              by simp [Formula.subst, huw, form_subst_not_free w s a1 hnf],
              by simp [Formula.subst, huw, form_subst_not_free w t a1 hnf]⟩
          · obtain ⟨α, h1, h2, h3, h4⟩ := ia a2 haw hm1
            refine ⟨Formula.all u1 α, ?_, ?_,
              by simp [Formula.subst, huw, h3], by simp [Formula.subst, huw, h4]⟩
            · simp only [Term.freeFor, huw, ↓reduceIte]
              cases α.hasFree w <;> simp [hsu, h1]
            · simp only [Term.freeFor, huw, ↓reduceIte]
              cases α.hasFree w <;> simp [htu, h2]
  · rintro ⟨v, φ, hfs, hft, rfl, rfl⟩
    induction φ with
    | eq a b => exact ⟨eqMatchTerm_complete s t v a, eqMatchTerm_complete s t v b⟩
    | bot => trivial
    | imp a b ia ib =>
        simp only [Term.freeFor, Bool.and_eq_true] at hfs hft
        exact ⟨ia hfs.1 hft.1, ib hfs.2 hft.2⟩
    | all u a ia =>
        by_cases huv : u = v
        · simp [Formula.subst, huv, eqMatchForm]
        · simp only [Formula.subst, huv, ↓reduceIte, eqMatchForm, true_and]
          cases hfv : a.hasFree v with
          | false =>
              exact Or.inl (by rw [form_subst_not_free v s a hfv, form_subst_not_free v t a hfv])
          | true =>
              simp only [Term.freeFor, huv, ↓reduceIte, hfv, Bool.and_eq_true,
                Bool.not_eq_true'] at hfs hft
              exact Or.inr ⟨hfs.1, hft.1, ia hfs.2 hft.2⟩

private noncomputable def eqMatchTermC (st p : ℕ) : Bool :=
  match decTerm (Nat.unpair st).1, decTerm (Nat.unpair st).2,
        decTerm (Nat.unpair p).1, decTerm (Nat.unpair p).2 with
  | some s, some t, some a1, some a2 => if eqMatchTerm s t a1 a2 then true else false
  | _, _, _, _ => false

private def eqMatchTermSub (s t a1 a2 : Term) : Prop :=
  match a1, a2 with
  | Term.succ b1, Term.succ b2 => eqMatchTerm s t b1 b2
  | Term.add b1 d1, Term.add b2 d2 => eqMatchTerm s t b1 b2 ∧ eqMatchTerm s t d1 d2
  | Term.mul b1 d1, Term.mul b2 d2 => eqMatchTerm s t b1 b2 ∧ eqMatchTerm s t d1 d2
  | _, _ => False

private lemma eqMatchTerm_unfold (s t a1 a2 : Term) :
    eqMatchTerm s t a1 a2 ↔ (a1 = s ∧ a2 = t) ∨ a1 = a2 ∨ eqMatchTermSub s t a1 a2 := by
  cases a1 <;> cases a2 <;> simp [eqMatchTerm, eqMatchTermSub]

private lemma eqMatchTermC_encode (s t a1 a2 : Term) :
    eqMatchTermC (Nat.pair (encodeTerm s) (encodeTerm t))
      (Nat.pair (encodeTerm a1) (encodeTerm a2)) = true ↔ eqMatchTerm s t a1 a2 := by
  simp [eqMatchTermC, decTerm_encode]

private lemma crec_eqMatchTermC :
    CRecPred (fun q => eqMatchTermC (Nat.unpair q).1 (Nat.unpair q).2) := fun A => by
  refine recPredIn_strongRec (step := fun st p h =>
    let cs := (Nat.unpair st).1; let ct := (Nat.unpair st).2
    let p1 := (Nat.unpair p).1; let p2 := (Nat.unpair p).2
    isTermC cs && isTermC ct && isTermC p1 && isTermC p2 &&
      (((p1 == cs) && (p2 == ct)) || (p1 == p2) ||
       ((cTag p1 == 2) && (cTag p2 == 2) && (seqGet h (Nat.pair (cArg p1) (cArg p2)) == 1)) ||
       ((((cTag p1 == 3) && (cTag p2 == 3)) || ((cTag p1 == 4) && (cTag p2 == 4))) &&
        (seqGet h (Nat.pair (cL p1) (cL p2)) == 1) &&
        (seqGet h (Nat.pair (cR p1) (cR p2)) == 1)))) ?_ eqMatchTermC fun st p h ih => ?_
  · have hst := recIn_fst A
    have hcs := recIn_comp (recIn_fst A) hst; have hct := recIn_comp (recIn_snd A) hst
    have hp := recIn_comp (recIn_fst A) (recIn_snd A)
    have hp1 := recIn_comp (recIn_fst A) hp; have hp2 := recIn_comp (recIn_snd A) hp
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have g2 := fun f1 f2 (h1 : RecIn A f1) (h2 : RecIn A f2) =>
      recPredIn_eq (recIn_seqGet hh (recIn_pair h1 h2)) (recIn_const A 1)
    have tg := fun f (hf : RecIn A f) (k : ℕ) => recPredIn_eq (rTag hf) (recIn_const A k)
    have hvalid := recPredIn_and (recPredIn_and (recPredIn_and
      (recPredIn_comp (crec_isTermC A) hcs) (recPredIn_comp (crec_isTermC A) hct))
      (recPredIn_comp (crec_isTermC A) hp1)) (recPredIn_comp (crec_isTermC A) hp2)
    have hb0 := recPredIn_or (recPredIn_and (recPredIn_eq hp1 hcs) (recPredIn_eq hp2 hct))
      (recPredIn_eq hp1 hp2)
    have hb2 := recPredIn_and (recPredIn_and (tg _ hp1 2) (tg _ hp2 2))
      (g2 _ _ (rArg hp1) (rArg hp2))
    have hb34 := recPredIn_and (recPredIn_and
      (recPredIn_or (recPredIn_and (tg _ hp1 3) (tg _ hp2 3))
        (recPredIn_and (tg _ hp1 4) (tg _ hp2 4)))
      (g2 _ _ (rL hp1) (rL hp2))) (g2 _ _ (rR hp1) (rR hp2))
    exact recPredIn_and hvalid (recPredIn_or (recPredIn_or hb0 hb2) hb34)
  · dsimp only
    cases h1 : isTermC (Nat.unpair st).1 with
    | false => simp [eqMatchTermC, decTerm_none_of_false h1]
    | true =>
      cases h2 : isTermC (Nat.unpair st).2 with
      | false => simp [eqMatchTermC, decTerm_none_of_false h2]
      | true =>
        cases h3 : isTermC (Nat.unpair p).1 with
        | false => simp [eqMatchTermC, decTerm_none_of_false h3]
        | true =>
          cases h4 : isTermC (Nat.unpair p).2 with
          | false => simp [eqMatchTermC, decTerm_none_of_false h4]
          | true =>
            obtain ⟨s, hs⟩ := (isTermC_iff _).mp h1
            obtain ⟨t, ht⟩ := (isTermC_iff _).mp h2
            obtain ⟨a1, ha1⟩ := (isTermC_iff _).mp h3
            obtain ⟨a2, ha2⟩ := (isTermC_iff _).mp h4
            have hst' : st = Nat.pair (encodeTerm s) (encodeTerm t) := by
              rw [hs, ht, Nat.pair_unpair]
            have hp' : p = Nat.pair (encodeTerm a1) (encodeTerm a2) := by
              rw [ha1, ha2, Nat.pair_unpair]
            simp only [Bool.true_and]
            apply Bool.eq_iff_iff.mpr
            have hrhs : (eqMatchTermC st p = true) = eqMatchTerm s t a1 a2 := propext
              (by rw [hst', hp', eqMatchTermC_encode])
            rw [hrhs, ← hs, ← ht, ← ha1, ← ha2]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
              encodeTerm_injective.eq_iff, or_assoc]
            have hsub : (((cTag (encodeTerm a1) = 2 ∧ cTag (encodeTerm a2) = 2) ∧
                seqGet h (Nat.pair (cArg (encodeTerm a1)) (cArg (encodeTerm a2))) = 1) ∨
                ((cTag (encodeTerm a1) = 3 ∧ cTag (encodeTerm a2) = 3 ∨
                  cTag (encodeTerm a1) = 4 ∧ cTag (encodeTerm a2) = 4) ∧
                 seqGet h (Nat.pair (cL (encodeTerm a1)) (cL (encodeTerm a2))) = 1) ∧
                seqGet h (Nat.pair (cR (encodeTerm a1)) (cR (encodeTerm a2))) = 1) ↔
                eqMatchTermSub s t a1 a2 := by
              cases a1 <;> cases a2 <;>
                simp only [encodeTerm, eqMatchTermSub, cTag, cArg, cL, cR, Nat.unpair_pair,
                  Nat.reduceEqDiff, false_and, and_false, or_false, false_or, true_and]
              case succ.succ b1 b2 =>
                have hlt : Nat.pair (encodeTerm b1) (encodeTerm b2) < p := by
                  rw [hp']; exact natPair_lt_natPair
                    (lt_natPair_of_pos (by omega)) (lt_natPair_of_pos (by omega))
                have hi := ih _ hlt; rw [hst'] at hi
                exact (beq_iff_eq.symm.trans (by rw [hi])).trans (eqMatchTermC_encode s t b1 b2)
              case add.add b1 d1 b2 d2 =>
                have hl : Nat.pair (encodeTerm b1) (encodeTerm b2) < p := by
                  rw [hp']; exact natPair_lt_natPair
                    (lt_natPair_left_of_pos (by omega)) (lt_natPair_left_of_pos (by omega))
                have hr : Nat.pair (encodeTerm d1) (encodeTerm d2) < p := by
                  rw [hp']; exact natPair_lt_natPair
                    (lt_natPair_right_of_pos (by omega)) (lt_natPair_right_of_pos (by omega))
                have hil := ih _ hl; have hir := ih _ hr; rw [hst'] at hil hir
                exact and_congr
                  ((beq_iff_eq.symm.trans (by rw [hil])).trans (eqMatchTermC_encode s t b1 b2))
                  ((beq_iff_eq.symm.trans (by rw [hir])).trans (eqMatchTermC_encode s t d1 d2))
              case mul.mul b1 d1 b2 d2 =>
                have hl : Nat.pair (encodeTerm b1) (encodeTerm b2) < p := by
                  rw [hp']; exact natPair_lt_natPair
                    (lt_natPair_left_of_pos (by omega)) (lt_natPair_left_of_pos (by omega))
                have hr : Nat.pair (encodeTerm d1) (encodeTerm d2) < p := by
                  rw [hp']; exact natPair_lt_natPair
                    (lt_natPair_right_of_pos (by omega)) (lt_natPair_right_of_pos (by omega))
                have hil := ih _ hl; have hir := ih _ hr; rw [hst'] at hil hir
                exact and_congr
                  ((beq_iff_eq.symm.trans (by rw [hil])).trans (eqMatchTermC_encode s t b1 b2))
                  ((beq_iff_eq.symm.trans (by rw [hir])).trans (eqMatchTermC_encode s t d1 d2))
            rw [hsub, ← eqMatchTerm_unfold]

private noncomputable def eqMatchFormC (st p : ℕ) : Bool :=
  match decTerm (Nat.unpair st).1, decTerm (Nat.unpair st).2,
        decForm (Nat.unpair p).1, decForm (Nat.unpair p).2 with
  | some s, some t, some a1, some a2 => if eqMatchForm s t a1 a2 then true else false
  | _, _, _, _ => false

private lemma eqMatchFormC_encode (s t : Term) (a1 a2 : Formula) :
    eqMatchFormC (Nat.pair (encodeTerm s) (encodeTerm t))
      (Nat.pair (encodeForm a1) (encodeForm a2)) = true ↔ eqMatchForm s t a1 a2 := by
  simp [eqMatchFormC, decTerm_encode, decForm_encode]

private lemma crec_eqMatchFormC :
    CRecPred (fun q => eqMatchFormC (Nat.unpair q).1 (Nat.unpair q).2) := fun A => by
  refine recPredIn_strongRec (step := fun st p h =>
    let cs := (Nat.unpair st).1; let ct := (Nat.unpair st).2
    let p1 := (Nat.unpair p).1; let p2 := (Nat.unpair p).2
    isTermC cs && isTermC ct && isFormC p1 && isFormC p2 &&
      (((cTag p1 == 0) && (cTag p2 == 0) &&
        eqMatchTermC st (Nat.pair (cL p1) (cL p2)) &&
        eqMatchTermC st (Nat.pair (cR p1) (cR p2))) ||
       ((p1 == botC) && (p2 == botC)) ||
       ((cTag p1 == 2) && (cTag p2 == 2) &&
        (seqGet h (Nat.pair (cL p1) (cL p2)) == 1) &&
        (seqGet h (Nat.pair (cR p1) (cR p2)) == 1)) ||
       ((cTag p1 == 3) && (cTag p2 == 3) && (cL p1 == cL p2) &&
        ((cR p1 == cR p2) ||
         (!(hasVarC (cL p1) cs) && !(hasVarC (cL p1) ct) &&
          (seqGet h (Nat.pair (cR p1) (cR p2)) == 1)))))) ?_ eqMatchFormC fun st p h ih => ?_
  · have hst := recIn_fst A
    have hcs := recIn_comp (recIn_fst A) hst; have hct := recIn_comp (recIn_snd A) hst
    have hp := recIn_comp (recIn_fst A) (recIn_snd A)
    have hp1 := recIn_comp (recIn_fst A) hp; have hp2 := recIn_comp (recIn_snd A) hp
    have hh := recIn_comp (recIn_snd A) (recIn_snd A)
    have g2 := fun f1 f2 (h1 : RecIn A f1) (h2 : RecIn A f2) =>
      recPredIn_eq (recIn_seqGet hh (recIn_pair h1 h2)) (recIn_const A 1)
    have mt := fun f1 f2 (h1 : RecIn A f1) (h2 : RecIn A f2) =>
      recPredIn_comp₂ (crec_eqMatchTermC A) hst (recIn_pair h1 h2)
    have tg := fun f (hf : RecIn A f) (k : ℕ) => recPredIn_eq (rTag hf) (recIn_const A k)
    have nvr := fun f (hf : RecIn A f) =>
      recPredIn_not (recPredIn_comp₂ (crec_hasVarC A) (rL hp1) hf)
    have hvalid := recPredIn_and (recPredIn_and (recPredIn_and
      (recPredIn_comp (crec_isTermC A) hcs) (recPredIn_comp (crec_isTermC A) hct))
      (recPredIn_comp (crec_isFormC A) hp1)) (recPredIn_comp (crec_isFormC A) hp2)
    have hc0 := recPredIn_and (recPredIn_and (recPredIn_and (tg _ hp1 0) (tg _ hp2 0))
      (mt _ _ (rL hp1) (rL hp2))) (mt _ _ (rR hp1) (rR hp2))
    have hc1 := recPredIn_and (recPredIn_eq hp1 (recIn_const A botC))
      (recPredIn_eq hp2 (recIn_const A botC))
    have hc2 := recPredIn_and (recPredIn_and (recPredIn_and (tg _ hp1 2) (tg _ hp2 2))
      (g2 _ _ (rL hp1) (rL hp2))) (g2 _ _ (rR hp1) (rR hp2))
    have hc3 := recPredIn_and (recPredIn_and (recPredIn_and (tg _ hp1 3) (tg _ hp2 3))
      (recPredIn_eq (rL hp1) (rL hp2)))
      (recPredIn_or (recPredIn_eq (rR hp1) (rR hp2))
        (recPredIn_and (recPredIn_and (nvr _ hcs) (nvr _ hct)) (g2 _ _ (rR hp1) (rR hp2))))
    exact recPredIn_and hvalid (recPredIn_or (recPredIn_or (recPredIn_or hc0 hc1) hc2) hc3)
  · dsimp only
    cases h1 : isTermC (Nat.unpair st).1 with
    | false => simp [eqMatchFormC, decTerm_none_of_false h1]
    | true =>
      cases h2 : isTermC (Nat.unpair st).2 with
      | false => simp [eqMatchFormC, decTerm_none_of_false h2]
      | true =>
        cases h3 : isFormC (Nat.unpair p).1 with
        | false => simp [eqMatchFormC, decForm_none_of_false h3]
        | true =>
          cases h4 : isFormC (Nat.unpair p).2 with
          | false => simp [eqMatchFormC, decForm_none_of_false h4]
          | true =>
            obtain ⟨s, hs⟩ := (isTermC_iff _).mp h1
            obtain ⟨t, ht⟩ := (isTermC_iff _).mp h2
            obtain ⟨a1, ha1⟩ := (isFormC_iff _).mp h3
            obtain ⟨a2, ha2⟩ := (isFormC_iff _).mp h4
            have hst' : st = Nat.pair (encodeTerm s) (encodeTerm t) := by
              rw [hs, ht, Nat.pair_unpair]
            have hp' : p = Nat.pair (encodeForm a1) (encodeForm a2) := by
              rw [ha1, ha2, Nat.pair_unpair]
            simp only [Bool.true_and]
            apply Bool.eq_iff_iff.mpr
            have hrhs : (eqMatchFormC st p = true) = eqMatchForm s t a1 a2 := propext
              (by rw [hst', hp', eqMatchFormC_encode])
            rw [hrhs, ← hs, ← ht, ← ha1, ← ha2]
            cases a1 <;> cases a2 <;>
              simp only [eqMatchForm, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                beq_iff_eq, encodeForm, botC, Nat.pair_eq_pair, cTag, cL, cR,
                Nat.unpair_pair, Nat.reduceEqDiff, false_and, and_false, or_false,
                false_or, true_and, hst', and_self]
            case eq.eq b1 d1 b2 d2 =>
              rw [eqMatchTermC_encode, eqMatchTermC_encode]
            case imp.imp b1 d1 b2 d2 =>
              have hl : Nat.pair (encodeForm b1) (encodeForm b2) < p := by
                rw [hp']; exact natPair_lt_natPair
                  (lt_natPair_left_of_pos (by omega)) (lt_natPair_left_of_pos (by omega))
              have hr : Nat.pair (encodeForm d1) (encodeForm d2) < p := by
                rw [hp']; exact natPair_lt_natPair
                  (lt_natPair_right_of_pos (by omega)) (lt_natPair_right_of_pos (by omega))
              have hil := ih _ hl; have hir := ih _ hr; rw [hst'] at hil hir
              have hi1 : (seqGet h (Nat.pair (encodeForm b1) (encodeForm b2)) = 1) =
                  eqMatchForm s t b1 b2 := propext
                (beq_iff_eq.symm.trans (by rw [hil, eqMatchFormC_encode]))
              have hi2 : (seqGet h (Nat.pair (encodeForm d1) (encodeForm d2)) = 1) =
                  eqMatchForm s t d1 d2 := propext
                (beq_iff_eq.symm.trans (by rw [hir, eqMatchFormC_encode]))
              rw [hi1, hi2]
            case all.all u1 b1 u2 b2 =>
              have hr : Nat.pair (encodeForm b1) (encodeForm b2) < p := by
                rw [hp']; exact natPair_lt_natPair
                  (lt_natPair_right_of_pos (by omega)) (lt_natPair_right_of_pos (by omega))
              have hir := ih _ hr; rw [hst'] at hir
              have hfeq : (encodeForm b1 = encodeForm b2) = (b1 = b2) :=
                propext encodeForm_injective.eq_iff
              have hi2 : (seqGet h (Nat.pair (encodeForm b1) (encodeForm b2)) = 1) =
                  eqMatchForm s t b1 b2 := propext
                (beq_iff_eq.symm.trans (by rw [hir, eqMatchFormC_encode]))
              rw [hasVarC_encode, hasVarC_encode, hfeq, hi2, and_assoc]

private noncomputable def isBaseAxC (c : ℕ) : Bool :=
  ((impC (cL c) (impC (cL (cR c)) (cL c)) == c) && isFormC (cL c) && isFormC (cL (cR c))) ||
  ((impC (impC (cL (cL c)) (impC (cL (cR (cL c))) (cR (cR (cL c)))))
         (impC (impC (cL (cL c)) (cL (cR (cL c))))
               (impC (cL (cL c)) (cR (cR (cL c))))) == c) &&
    isFormC (cL (cL c)) && isFormC (cL (cR (cL c))) && isFormC (cR (cR (cL c)))) ||
  ((impC (negC (negC (cR c))) (cR c) == c) && isFormC (cR c)) ||
  ((impC (allC (cL (cL c)) (cR (cL c))) (cR c) == c) && isFormC (cR (cL c)) &&
    bddExNat (fun ct => isTermC ct && freeForC (cL (cL c)) ct (cR (cL c)) &&
      (substFormC (cL (cL c)) ct (cR (cL c)) == cR c)) (cR c + 3)) ||
  ((impC (allC (cL (cL c)) (impC (cL (cR (cL c))) (cR (cR (cL c)))))
         (impC (allC (cL (cL c)) (cL (cR (cL c))))
               (allC (cL (cL c)) (cR (cR (cL c))))) == c) &&
    isFormC (cL (cR (cL c))) && isFormC (cR (cR (cL c)))) ||
  ((impC (cL c) (allC (cL (cR c)) (cL c)) == c) && isFormC (cL c) &&
    !(hasFreeC (cL (cR c)) (cL c))) ||
  ((eqC (cL c) (cL c) == c) && isTermC (cL c)) ||
  ((impC (eqC (cL (cL c)) (cR (cL c))) (impC (cL (cR c)) (cR (cR c))) == c) &&
    isTermC (cL (cL c)) && isTermC (cR (cL c)) &&
    isFormC (cL (cR c)) && isFormC (cR (cR c)) &&
    eqMatchFormC (Nat.pair (cL (cL c)) (cR (cL c))) (Nat.pair (cL (cR c)) (cR (cR c))))

private lemma isBaseAxC_iff (c : ℕ) :
    isBaseAxC c = true ↔ ∃ φ : Formula, encodeForm φ = c ∧ BaseLogicalAxiom φ := by
  unfold isBaseAxC
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    isFormC_iff, isTermC_iff, bddExNat_iff]
  constructor
  · rintro (((((((⟨⟨hc, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩ |
        ⟨⟨⟨hc, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩, ⟨d, hd⟩⟩) |
        ⟨hc, ⟨a, ha⟩⟩) |
        ⟨⟨hc, ⟨a, ha⟩⟩, ⟨ct, _, ⟨⟨t, ht⟩, hff⟩, hsb⟩⟩) |
        ⟨⟨hc, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩) |
        ⟨⟨hc, ⟨a, ha⟩⟩, hnf⟩) |
        ⟨hc, ⟨t, ht⟩⟩) |
        ⟨⟨⟨⟨⟨hc, ⟨s, hs⟩⟩, ⟨t, ht⟩⟩, ⟨p1, hp1⟩⟩, ⟨p2, hp2⟩⟩, hm⟩)
    · exact ⟨_, (show encodeForm _ = impC _ (impC _ _) from rfl).trans
        (by rw [ha, hb, hc]), BaseLogicalAxiom.propK a b⟩
    · exact ⟨_, (show encodeForm _ =
          impC (impC _ (impC _ _)) (impC (impC _ _) (impC _ _)) from rfl).trans
        (by rw [ha, hb, hd, hc]), BaseLogicalAxiom.propS a b d⟩
    · exact ⟨_, (show encodeForm _ = impC (negC (negC _)) _ from rfl).trans
        (by rw [ha, hc]), BaseLogicalAxiom.propDN a⟩
    · rw [← ht, ← ha, freeForC_encode] at hff
      rw [← ht, ← ha, substFormC_encode] at hsb
      exact ⟨_, (show encodeForm _ = impC (allC _ _) _ from rfl).trans
        (by rw [ha, hsb, hc]), BaseLogicalAxiom.allElim _ t a hff⟩
    · exact ⟨_, (show encodeForm _ =
          impC (allC _ (impC _ _)) (impC (allC _ _) (allC _ _)) from rfl).trans
        (by rw [ha, hb, hc]), BaseLogicalAxiom.allDist _ a b⟩
    · rw [← ha, hasFreeC_encode] at hnf
      exact ⟨_, (show encodeForm _ = impC _ (allC _ _) from rfl).trans
        (by rw [ha, hc]), BaseLogicalAxiom.allIntro _ a hnf⟩
    · exact ⟨_, (show encodeForm _ = eqC _ _ from rfl).trans (by rw [ht, hc]),
        BaseLogicalAxiom.eqRefl t⟩
    · rw [← hs, ← ht, ← hp1, ← hp2, eqMatchFormC_encode, eqMatchForm_iff] at hm
      rcases hm with ⟨v, φ, h1, h2, rfl, rfl⟩
      exact ⟨_, (show encodeForm _ = impC (eqC _ _) (impC _ _) from rfl).trans
        (by rw [hs, ht, hp1, hp2, hc]), BaseLogicalAxiom.eqSubst v s t φ h1 h2⟩
  · rintro ⟨_, rfl, hax⟩
    cases hax with
    | propK a b =>
        left; left; left; left; left; left; left
        simp only [encodeForm, impC, cL, cR, Nat.unpair_pair, true_and]
        exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    | propS a b d =>
        left; left; left; left; left; left; right
        simp only [encodeForm, impC, cL, cR, Nat.unpair_pair, true_and]
        exact ⟨⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, ⟨d, rfl⟩⟩
    | propDN a =>
        left; left; left; left; left; right
        simp only [encodeForm, Formula.neg, negC, impC, botC, cR,
          Nat.unpair_pair, true_and]
        exact ⟨a, rfl⟩
    | allElim v t a hff =>
        left; left; left; left; right
        simp only [encodeForm, cL, cR, Nat.unpair_pair, impC, allC, true_and]
        refine ⟨⟨a, rfl⟩, ?_⟩
        cases hfv : a.hasFree v with
        | false =>
            have h0 : encodeTerm Term.zero = 2 := rfl
            refine ⟨encodeTerm Term.zero, by omega,
              ⟨⟨Term.zero, rfl⟩, by rw [freeForC_encode]; exact numeral_freeFor v 0 a⟩, ?_⟩
            rw [substFormC_encode, form_subst_not_free v Term.zero a hfv,
              form_subst_not_free v t a hfv]
        | true =>
            have hle := subst_encodeForm_le v t a hfv
            exact ⟨encodeTerm t, by omega, ⟨⟨t, rfl⟩, by rwa [freeForC_encode]⟩,
              substFormC_encode v t a⟩
    | allDist v a b =>
        left; left; left; right
        simp only [encodeForm, impC, allC, cL, cR, Nat.unpair_pair, true_and]
        exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    | allIntro v a hnf =>
        left; left; right
        simp only [encodeForm, impC, allC, cL, cR, Nat.unpair_pair, true_and,
          hasFreeC_encode]
        exact ⟨⟨a, rfl⟩, hnf⟩
    | eqRefl t =>
        left; right
        simp only [encodeForm, eqC, cL, Nat.unpair_pair, true_and]
        exact ⟨t, rfl⟩
    | eqSubst v s t φ h1 h2 =>
        right
        simp only [encodeForm, impC, eqC, cL, cR, Nat.unpair_pair, true_and,
          eqMatchFormC_encode, eqMatchForm_iff]
        exact ⟨⟨⟨⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩, ⟨_, rfl⟩⟩, ⟨_, rfl⟩⟩, ⟨v, φ, h1, h2, rfl, rfl⟩⟩

private lemma crec_isBaseAxC : CRecPred isBaseAxC := fun A => by
  have hc := recIn_id A
  have isF := fun f (hf : RecIn A f) => recPredIn_comp (crec_isFormC A) hf
  have isT := fun f (hf : RecIn A f) => recPredIn_comp (crec_isTermC A) hf
  have eqI := fun f (hf : RecIn A f) => recPredIn_eq hf hc
  have p1 := recPredIn_and (recPredIn_and
    (eqI _ (rImp (rL hc) (rImp (rL (rR hc)) (rL hc)))) (isF _ (rL hc))) (isF _ (rL (rR hc)))
  have sa := rL (rL hc); have sb := rL (rR (rL hc)); have sc := rR (rR (rL hc))
  have p2 := recPredIn_and (recPredIn_and (recPredIn_and
    (eqI _ (rImp (rImp sa (rImp sb sc)) (rImp (rImp sa sb) (rImp sa sc))))
    (isF _ sa)) (isF _ sb)) (isF _ sc)
  have p3 := recPredIn_and (eqI _ (rImp (rNeg (rNeg (rR hc))) (rR hc))) (isF _ (rR hc))
  have qc := recIn_fst A; have qct := recIn_snd A
  have hallB := recPredIn_and (recPredIn_and (isT _ qct)
    (recPredIn_comp₃ (crec_freeForC A) (rL (rL qc)) qct (rR (rL qc))))
    (recPredIn_eq (recIn_comp₃ (crec_substFormC A) (rL (rL qc)) qct (rR (rL qc))) (rR qc))
  have p4 := recPredIn_and (recPredIn_and
    (eqI _ (rImp (rAll (rL (rL hc)) (rR (rL hc))) (rR hc))) (isF _ (rR (rL hc))))
    (recPredIn_bddEx (p := fun x ct => isTermC ct &&
      freeForC (cL (cL x)) ct (cR (cL x)) &&
      (substFormC (cL (cL x)) ct (cR (cL x)) == cR x)) hallB
      (recIn_prim₂ Primrec.nat_add (rR hc) (recIn_const A 3)))
  have p5 := recPredIn_and (recPredIn_and
    (eqI _ (rImp (rAll sa (rImp sb sc)) (rImp (rAll sa sb) (rAll sa sc))))
    (isF _ sb)) (isF _ sc)
  have p6 := recPredIn_and (recPredIn_and
    (eqI _ (rImp (rL hc) (rAll (rL (rR hc)) (rL hc)))) (isF _ (rL hc)))
    (recPredIn_not (recPredIn_comp₂ (crec_hasFreeC A) (rL (rR hc)) (rL hc)))
  have p7 := recPredIn_and (eqI _ (rEq (rL hc) (rL hc))) (isT _ (rL hc))
  have qs := rL (rL hc); have qt := rR (rL hc); have q1 := rL (rR hc); have q2 := rR (rR hc)
  have p8 := recPredIn_and (recPredIn_and (recPredIn_and (recPredIn_and (recPredIn_and
    (eqI _ (rImp (rEq qs qt) (rImp q1 q2)))
    (isT _ qs)) (isT _ qt)) (isF _ q1)) (isF _ q2))
    (recPredIn_comp₂ (crec_eqMatchFormC A) (recIn_pair qs qt) (recIn_pair q1 q2))
  exact recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or
    (recPredIn_or (recPredIn_or (recPredIn_or p1 p2) p3) p4) p5) p6) p7) p8

private noncomputable def isLogAxC (c : ℕ) : Bool :=
  if ∃ φ : Formula, encodeForm φ = c ∧ LogicalAxiom φ then true else false

private lemma isLogAxC_iff (c : ℕ) :
    isLogAxC c = true ↔ ∃ φ : Formula, encodeForm φ = c ∧ LogicalAxiom φ := by
  simp [isLogAxC]

private lemma crec_isLogAxC : CRecPred isLogAxC := fun A => by
  refine recPredIn_strongRec1 (step := fun c h =>
    isBaseAxC c || ((cTag c == 3) && (seqGet h (cR c) == 1))) ?_ isLogAxC fun c h ih => ?_
  · have hc := recIn_fst A; have hh := recIn_snd A
    exact recPredIn_or (recPredIn_comp (crec_isBaseAxC A) hc)
      (recPredIn_and (recPredIn_eq (rTag hc) (recIn_const A 3))
        (recPredIn_eq (recIn_seqGet hh (rR hc)) (recIn_const A 1)))
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isBaseAxC_iff, isLogAxC_iff]
    constructor
    · rintro (⟨φ, rfl, hb⟩ | ⟨h3, hr⟩)
      · exact ⟨φ, rfl, LogicalAxiom.base hb⟩
      · have hlt : cR c < c := cR_lt_of_tag h3 (by omega)
        obtain ⟨φ, hφ, hl⟩ :=
          (isLogAxC_iff _).mp ((ih _ hlt).symm.trans (beq_iff_eq.mpr hr))
        exact ⟨Formula.all (cL c) φ, by rw [encodeForm, hφ, ← h3, pair_tag_lr],
          LogicalAxiom.gen _ hl⟩
    · rintro ⟨φ, rfl, hl⟩
      cases hl with
      | base hb => exact Or.inl ⟨_, rfl, hb⟩
      | @gen v α ha =>
          right
          have hlt : encodeForm α < encodeForm (Formula.all v α) :=
            lt_natPair_right_of_pos (by omega)
          refine ⟨by simp [encodeForm, cTag], beq_iff_eq.mp ?_⟩
          simp only [encodeForm, cR, Nat.unpair_pair]
          exact (ih _ hlt).trans ((isLogAxC_iff _).mpr ⟨α, rfl, ha⟩)

/-! Effective recognition of `IsDelta0`, `IsSigma n`, and `IsPi n`. -/

private noncomputable def bddAllHeadC (c : ℕ) : Bool :=
  (bddAllC (baV c) (baT c) (baW c) (baF c) == c) && isTermC (baT c) &&
  !(hasVarC (baV c) (baT c)) && !(baW c == baV c) && !(hasVarC (baW c) (baT c))

private noncomputable def bddExHeadC (c : ℕ) : Bool :=
  (bddExC (beV c) (beT c) (beW c) (beF c) == c) && isTermC (beT c) &&
  !(hasVarC (beV c) (beT c)) && !(beW c == beV c) && !(hasVarC (beW c) (beT c))

private lemma crec_bddAllHeadC : CRecPred bddAllHeadC := fun A => by
  have hc := recIn_id A
  have hv := rBaV hc; have ht := rBaT hc; have hw := rBaW hc; have hf := rBaF hc
  have nvr := fun f (h : RecIn A f) =>
    recPredIn_not (recPredIn_comp₂ (crec_hasVarC A) h ht)
  exact recPredIn_and (recPredIn_and (recPredIn_and (recPredIn_and
    (recPredIn_eq (rBddAll hv ht hw hf) hc) (recPredIn_comp (crec_isTermC A) ht))
    (nvr _ hv)) (recPredIn_not (recPredIn_eq hw hv))) (nvr _ hw)

private lemma crec_bddExHeadC : CRecPred bddExHeadC := fun A => by
  have hc := recIn_id A
  have hv := rBeV hc; have ht := rBeT hc; have hw := rBeW hc; have hf := rBeF hc
  have nvr := fun f (h : RecIn A f) =>
    recPredIn_not (recPredIn_comp₂ (crec_hasVarC A) h ht)
  exact recPredIn_and (recPredIn_and (recPredIn_and (recPredIn_and
    (recPredIn_eq (rBddEx hv ht hw hf) hc) (recPredIn_comp (crec_isTermC A) ht))
    (nvr _ hv)) (recPredIn_not (recPredIn_eq hw hv))) (nvr _ hw)

private lemma bddAllHeadC_spec (c : ℕ) :
    bddAllHeadC c = true ↔
      ∃ t : Term, encodeTerm t = baT c ∧ bddAllC (baV c) (baT c) (baW c) (baF c) = c ∧
        t.hasVar (baV c) = false ∧ baW c ≠ baV c ∧ t.hasVar (baW c) = false := by
  unfold bddAllHeadC
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, isTermC_iff]
  constructor
  · rintro ⟨⟨⟨⟨hc, ⟨t, ht⟩⟩, h1⟩, h2⟩, h3⟩
    rw [← ht, hasVarC_encode] at h1 h3
    exact ⟨t, ht, hc, h1, fun he => by simp [he] at h2, h3⟩
  · rintro ⟨t, ht, hc, h1, h2, h3⟩
    have g1 : hasVarC (baV c) (baT c) = false := by rw [← ht, hasVarC_encode]; exact h1
    have g3 : hasVarC (baW c) (baT c) = false := by rw [← ht, hasVarC_encode]; exact h3
    exact ⟨⟨⟨⟨hc, ⟨t, ht⟩⟩, g1⟩, beq_false_of_ne h2⟩, g3⟩

private lemma bddExHeadC_spec (c : ℕ) :
    bddExHeadC c = true ↔
      ∃ t : Term, encodeTerm t = beT c ∧ bddExC (beV c) (beT c) (beW c) (beF c) = c ∧
        t.hasVar (beV c) = false ∧ beW c ≠ beV c ∧ t.hasVar (beW c) = false := by
  unfold bddExHeadC
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, isTermC_iff]
  constructor
  · rintro ⟨⟨⟨⟨hc, ⟨t, ht⟩⟩, h1⟩, h2⟩, h3⟩
    rw [← ht, hasVarC_encode] at h1 h3
    exact ⟨t, ht, hc, h1, fun he => by simp [he] at h2, h3⟩
  · rintro ⟨t, ht, hc, h1, h2, h3⟩
    have g1 : hasVarC (beV c) (beT c) = false := by rw [← ht, hasVarC_encode]; exact h1
    have g3 : hasVarC (beW c) (beT c) = false := by rw [← ht, hasVarC_encode]; exact h3
    exact ⟨⟨⟨⟨hc, ⟨t, ht⟩⟩, g1⟩, beq_false_of_ne h2⟩, g3⟩

private lemma bddAll_parts (v : ℕ) (t : Term) (w : ℕ) (α : Formula) :
    baV (encodeForm (Formula.bddAll v t w α)) = v ∧
    baT (encodeForm (Formula.bddAll v t w α)) = encodeTerm t ∧
    baW (encodeForm (Formula.bddAll v t w α)) = w ∧
    baF (encodeForm (Formula.bddAll v t w α)) = encodeForm α :=
  destruct_derived.2.2.2.1 v (encodeTerm t) w (encodeForm α)

private lemma bddEx_parts (v : ℕ) (t : Term) (w : ℕ) (α : Formula) :
    beV (encodeForm (Formula.bddEx v t w α)) = v ∧
    beT (encodeForm (Formula.bddEx v t w α)) = encodeTerm t ∧
    beW (encodeForm (Formula.bddEx v t w α)) = w ∧
    beF (encodeForm (Formula.bddEx v t w α)) = encodeForm α :=
  destruct_derived.2.2.2.2 v (encodeTerm t) w (encodeForm α)

private lemma bddAllHeadC_mk {v : ℕ} {t : Term} {w : ℕ} (α : Formula)
    (h1 : t.hasVar v = false) (h2 : w ≠ v) (h3 : t.hasVar w = false) :
    bddAllHeadC (encodeForm (Formula.bddAll v t w α)) = true := by
  have d := bddAll_parts v t w α
  unfold bddAllHeadC
  rw [d.1, d.2.1, d.2.2.1, d.2.2.2, hasVarC_encode, hasVarC_encode, h1, h3,
    beq_false_of_ne h2, (isTermC_iff _).mpr ⟨t, rfl⟩]
  have he : bddAllC v (encodeTerm t) w (encodeForm α) =
      encodeForm (Formula.bddAll v t w α) := rfl
  rw [he, beq_self_eq_true]; rfl

private lemma bddExHeadC_mk {v : ℕ} {t : Term} {w : ℕ} (α : Formula)
    (h1 : t.hasVar v = false) (h2 : w ≠ v) (h3 : t.hasVar w = false) :
    bddExHeadC (encodeForm (Formula.bddEx v t w α)) = true := by
  have d := bddEx_parts v t w α
  unfold bddExHeadC
  rw [d.1, d.2.1, d.2.2.1, d.2.2.2, hasVarC_encode, hasVarC_encode, h1, h3,
    beq_false_of_ne h2, (isTermC_iff _).mpr ⟨t, rfl⟩]
  have he : bddExC v (encodeTerm t) w (encodeForm α) =
      encodeForm (Formula.bddEx v t w α) := rfl
  rw [he, beq_self_eq_true]; rfl

private noncomputable def isDelta0C (c : ℕ) : Bool :=
  if ∃ φ : Formula, encodeForm φ = c ∧ IsDelta0 φ then true else false

private lemma isDelta0C_iff (c : ℕ) :
    isDelta0C c = true ↔ ∃ φ : Formula, encodeForm φ = c ∧ IsDelta0 φ := by
  simp [isDelta0C]

private lemma crec_isDelta0C : CRecPred isDelta0C := fun A => by
  refine recPredIn_strongRec1 (step := fun c h =>
    ((cTag c == 0) && isTermC (cL c) && isTermC (cR c)) ||
    (c == botC) ||
    ((cTag c == 2) && (seqGet h (cL c) == 1) && (seqGet h (cR c) == 1)) ||
    (bddAllHeadC c && (seqGet h (baF c) == 1)) ||
    (bddExHeadC c && (seqGet h (beF c) == 1))) ?_ isDelta0C fun c h ih => ?_
  · have hc := recIn_fst A; have hh := recIn_snd A
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    exact recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or
      (recPredIn_and (recPredIn_and (recPredIn_eq (rTag hc) (recIn_const A 0))
        (recPredIn_comp (crec_isTermC A) (rL hc))) (recPredIn_comp (crec_isTermC A) (rR hc)))
      (recPredIn_eq hc (recIn_const A botC)))
      (recPredIn_and (recPredIn_and (recPredIn_eq (rTag hc) (recIn_const A 2))
        (g _ (rL hc))) (g _ (rR hc))))
      (recPredIn_and (recPredIn_comp (crec_bddAllHeadC A) hc) (g _ (rBaF hc))))
      (recPredIn_and (recPredIn_comp (crec_bddExHeadC A) hc) (g _ (rBeF hc)))
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isTermC_iff, isDelta0C_iff]
    constructor
    · rintro ((((⟨⟨h0, ⟨a, ha⟩⟩, ⟨b, hb⟩⟩ | h1) | ⟨⟨h2, hl⟩, hr⟩)
        | ⟨hbh, hf⟩) | ⟨hbh, hf⟩)
      · exact ⟨Formula.eq a b, by rw [encodeForm, ha, hb, ← h0, pair_tag_lr],
          IsDelta0.eq a b⟩
      · exact ⟨Formula.bot, h1.symm, IsDelta0.bot⟩
      · have hl1 : cL c < c := cL_lt_of_tag h2 (by omega)
        have hr1 : cR c < c := cR_lt_of_tag h2 (by omega)
        obtain ⟨a, ha, da⟩ := (isDelta0C_iff _).mp ((ih _ hl1).symm.trans (beq_iff_eq.mpr hl))
        obtain ⟨b, hb, db⟩ := (isDelta0C_iff _).mp ((ih _ hr1).symm.trans (beq_iff_eq.mpr hr))
        exact ⟨Formula.imp a b, by rw [encodeForm, ha, hb, ← h2, pair_tag_lr],
          IsDelta0.imp da db⟩
      · rcases (bddAllHeadC_spec c).mp hbh with ⟨t, ht, hc, h1, h2, h3⟩
        have hlt : baF c < c := lt_of_lt_of_eq (bddAllC_lt (baV c) (baT c) (baW c) (baF c)) hc
        obtain ⟨α, hα, dα⟩ := (isDelta0C_iff _).mp ((ih _ hlt).symm.trans (beq_iff_eq.mpr hf))
        exact ⟨Formula.bddAll (baV c) t (baW c) α,
          by rw [encodeForm_derived.2.2.2.2.1, ht, hα, hc], IsDelta0.bddAll _ t _ h1 h2 h3 dα⟩
      · rcases (bddExHeadC_spec c).mp hbh with ⟨t, ht, hc, h1, h2, h3⟩
        have hlt : beF c < c := lt_of_lt_of_eq (bddExC_lt (beV c) (beT c) (beW c) (beF c)) hc
        obtain ⟨α, hα, dα⟩ := (isDelta0C_iff _).mp ((ih _ hlt).symm.trans (beq_iff_eq.mpr hf))
        exact ⟨Formula.bddEx (beV c) t (beW c) α,
          by rw [encodeForm_derived.2.2.2.2.2, ht, hα, hc], IsDelta0.bddEx _ t _ h1 h2 h3 dα⟩
    · rintro ⟨φ, rfl, hd⟩
      cases hd with
      | eq a b =>
          exact Or.inl (Or.inl (Or.inl (Or.inl
            ⟨⟨by simp [encodeForm, cTag], ⟨a, by simp [encodeForm, cL]⟩⟩,
             ⟨b, by simp [encodeForm, cR]⟩⟩)))
      | bot => exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
      | @imp a b da db =>
          left; left; right
          have hl : encodeForm a < encodeForm (Formula.imp a b) :=
            lt_natPair_left_of_pos (by omega)
          have hr : encodeForm b < encodeForm (Formula.imp a b) :=
            lt_natPair_right_of_pos (by omega)
          refine ⟨⟨by simp [encodeForm, cTag], beq_iff_eq.mp ?_⟩, beq_iff_eq.mp ?_⟩
          · simp only [encodeForm, cL, Nat.unpair_pair]
            exact (ih _ hl).trans ((isDelta0C_iff _).mpr ⟨a, rfl, da⟩)
          · simp only [encodeForm, cR, Nat.unpair_pair]
            exact (ih _ hr).trans ((isDelta0C_iff _).mpr ⟨b, rfl, db⟩)
      | @bddAll v t w α h1 h2 h3 dα =>
          left; right
          have hbf : baF (encodeForm (Formula.bddAll v t w α)) = encodeForm α :=
            (bddAll_parts v t w α).2.2.2
          have hlt : encodeForm α < encodeForm (Formula.bddAll v t w α) :=
            bddAllC_lt v (encodeTerm t) w (encodeForm α)
          have hseq := beq_iff_eq.mp ((ih _ hlt).trans ((isDelta0C_iff _).mpr ⟨α, rfl, dα⟩))
          exact ⟨bddAllHeadC_mk α h1 h2 h3, by rw [hbf]; exact hseq⟩
      | @bddEx v t w α h1 h2 h3 dα =>
          right
          have hbf : beF (encodeForm (Formula.bddEx v t w α)) = encodeForm α :=
            (bddEx_parts v t w α).2.2.2
          have hlt : encodeForm α < encodeForm (Formula.bddEx v t w α) :=
            bddExC_lt v (encodeTerm t) w (encodeForm α)
          have hseq := beq_iff_eq.mp ((ih _ hlt).trans ((isDelta0C_iff _).mpr ⟨α, rfl, dα⟩))
          exact ⟨bddExHeadC_mk α h1 h2 h3, by rw [hbf]; exact hseq⟩

private noncomputable def isSigmaC (n c : ℕ) : Bool :=
  if ∃ φ : Formula, encodeForm φ = c ∧ IsSigma n φ then true else false

private noncomputable def isPiC (n c : ℕ) : Bool :=
  if ∃ φ : Formula, encodeForm φ = c ∧ IsPi n φ then true else false

private lemma isSigmaC_iff (n c : ℕ) :
    isSigmaC n c = true ↔ ∃ φ : Formula, encodeForm φ = c ∧ IsSigma n φ := by
  simp [isSigmaC]

private lemma isPiC_iff (n c : ℕ) :
    isPiC n c = true ↔ ∃ φ : Formula, encodeForm φ = c ∧ IsPi n φ := by
  simp [isPiC]

private lemma crec_isSigma_step {n : ℕ} (hpi : CRecPred (isPiC n)) :
    CRecPred (isSigmaC (n + 1)) := fun A => by
  refine recPredIn_strongRec1 (step := fun c h =>
    isPiC n c ||
    ((andC (andL c) (andR c) == c) && (seqGet h (andL c) == 1) && (seqGet h (andR c) == 1)) ||
    ((orC (orL c) (orR c) == c) && (seqGet h (orL c) == 1) && (seqGet h (orR c) == 1)) ||
    (bddAllHeadC c && (seqGet h (baF c) == 1)) ||
    (bddExHeadC c && (seqGet h (beF c) == 1)) ||
    ((exC (exV c) (exB c) == c) && (seqGet h (exB c) == 1)))
    ?_ (isSigmaC (n + 1)) fun c h ih => ?_
  · have hc := recIn_fst A; have hh := recIn_snd A
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    have hal := rL (rL hc); have har := rL (rR (rL hc))
    have hol := rL (rL hc); have hor := rR hc
    have c1 := recPredIn_and (recPredIn_and (recPredIn_eq (rAnd hal har) hc)
      (g _ hal)) (g _ har)
    have c2 := recPredIn_and (recPredIn_and (recPredIn_eq (rOr hol hor) hc)
      (g _ hol)) (g _ hor)
    have c3 := recPredIn_and (recPredIn_comp (crec_bddAllHeadC A) hc) (g _ (rBaF hc))
    have c4 := recPredIn_and (recPredIn_comp (crec_bddExHeadC A) hc) (g _ (rBeF hc))
    have c5 := recPredIn_and (recPredIn_eq (rEx hal har) hc) (g _ har)
    exact recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or
      (recPredIn_or (recPredIn_comp (hpi A) hc) c1) c2) c3) c4) c5
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isPiC_iff, isSigmaC_iff]
    have getIH : ∀ x < c, seqGet h x = 1 → ∃ φ, encodeForm φ = x ∧ IsSigma (n + 1) φ :=
      fun x hx hs => (isSigmaC_iff _ _).mp ((ih x hx).symm.trans (beq_iff_eq.mpr hs))
    have putIH : ∀ φ, encodeForm φ < c → IsSigma (n + 1) φ → seqGet h (encodeForm φ) = 1 :=
      fun φ hx hs => beq_iff_eq.mp ((ih _ hx).trans ((isSigmaC_iff _ _).mpr ⟨φ, rfl, hs⟩))
    constructor
    · rintro (((((⟨φ, rfl, hp⟩ | ⟨⟨hc, hl⟩, hr⟩) | ⟨⟨hc, hl⟩, hr⟩)
        | ⟨hbh, hf⟩) | ⟨hbh, hf⟩) | ⟨hc, hf⟩)
      · exact ⟨φ, rfl, IsSigma.ofPi hp⟩
      · obtain ⟨a, ha, sa⟩ := getIH _ (lt_of_lt_of_eq (andC_lt_left _ _) hc) hl
        obtain ⟨b, hb, sb⟩ := getIH _ (lt_of_lt_of_eq (andC_lt_right _ _) hc) hr
        exact ⟨Formula.and a b, by rw [encodeForm_derived.2.2.1, ha, hb, hc], IsSigma.and sa sb⟩
      · obtain ⟨a, ha, sa⟩ := getIH _ (lt_of_lt_of_eq (orC_lt_left _ _) hc) hl
        obtain ⟨b, hb, sb⟩ := getIH _ (lt_of_lt_of_eq (orC_lt_right _ _) hc) hr
        exact ⟨Formula.or a b, by rw [encodeForm_derived.2.1, ha, hb, hc], IsSigma.or sa sb⟩
      · rcases (bddAllHeadC_spec c).mp hbh with ⟨t, ht, hc, h1, h2, h3⟩
        obtain ⟨α, hα, sα⟩ :=
          getIH _ (lt_of_lt_of_eq (bddAllC_lt (baV c) (baT c) (baW c) (baF c)) hc) hf
        exact ⟨Formula.bddAll (baV c) t (baW c) α,
          by rw [encodeForm_derived.2.2.2.2.1, ht, hα, hc], IsSigma.bddAll _ t _ h1 h2 h3 sα⟩
      · rcases (bddExHeadC_spec c).mp hbh with ⟨t, ht, hc, h1, h2, h3⟩
        obtain ⟨α, hα, sα⟩ :=
          getIH _ (lt_of_lt_of_eq (bddExC_lt (beV c) (beT c) (beW c) (beF c)) hc) hf
        exact ⟨Formula.bddEx (beV c) t (beW c) α,
          by rw [encodeForm_derived.2.2.2.2.2, ht, hα, hc], IsSigma.bddEx _ t _ h1 h2 h3 sα⟩
      · obtain ⟨α, hα, sα⟩ := getIH _ (lt_of_lt_of_eq (exC_lt _ _) hc) hf
        exact ⟨Formula.ex (exV c) α, by rw [encodeForm_derived.2.2.2.1, hα, hc],
          IsSigma.ex _ sα⟩
    · rintro ⟨φ, rfl, hs⟩
      cases hs with
      | ofPi hp => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl, hp⟩))))
      | @and _ a b sa sb =>
          left; left; left; left; right
          have d := destruct_derived.2.1 (encodeForm a) (encodeForm b)
          rw [encodeForm_derived.2.2.1, d.1, d.2]
          exact ⟨⟨rfl, putIH a (andC_lt_left _ _) sa⟩, putIH b (andC_lt_right _ _) sb⟩
      | @or _ a b sa sb =>
          left; left; left; right
          have d := destruct_derived.1 (encodeForm a) (encodeForm b)
          rw [encodeForm_derived.2.1, d.1, d.2]
          exact ⟨⟨rfl, putIH a (orC_lt_left _ _) sa⟩, putIH b (orC_lt_right _ _) sb⟩
      | @bddAll _ v t w α h1 h2 h3 sα =>
          left; left; right
          have hbf : baF (encodeForm (Formula.bddAll v t w α)) = encodeForm α :=
            (bddAll_parts v t w α).2.2.2
          have hseq := putIH α (bddAllC_lt v (encodeTerm t) w (encodeForm α)) sα
          exact ⟨bddAllHeadC_mk α h1 h2 h3, by rw [hbf]; exact hseq⟩
      | @bddEx _ v t w α h1 h2 h3 sα =>
          left; right
          have hbf : beF (encodeForm (Formula.bddEx v t w α)) = encodeForm α :=
            (bddEx_parts v t w α).2.2.2
          have hseq := putIH α (bddExC_lt v (encodeTerm t) w (encodeForm α)) sα
          exact ⟨bddExHeadC_mk α h1 h2 h3, by rw [hbf]; exact hseq⟩
      | @ex _ v α sα =>
          right
          have d := destruct_derived.2.2.1 v (encodeForm α)
          rw [encodeForm_derived.2.2.2.1, d.1, d.2]
          exact ⟨rfl, putIH α (exC_lt _ _) sα⟩

private lemma crec_isPi_step {n : ℕ} (hsig : CRecPred (isSigmaC n)) :
    CRecPred (isPiC (n + 1)) := fun A => by
  refine recPredIn_strongRec1 (step := fun c h =>
    isSigmaC n c ||
    ((andC (andL c) (andR c) == c) && (seqGet h (andL c) == 1) && (seqGet h (andR c) == 1)) ||
    ((orC (orL c) (orR c) == c) && (seqGet h (orL c) == 1) && (seqGet h (orR c) == 1)) ||
    (bddAllHeadC c && (seqGet h (baF c) == 1)) ||
    (bddExHeadC c && (seqGet h (beF c) == 1)) ||
    ((allC (cL c) (cR c) == c) && (seqGet h (cR c) == 1)))
    ?_ (isPiC (n + 1)) fun c h ih => ?_
  · have hc := recIn_fst A; have hh := recIn_snd A
    have g := fun f (hf : RecIn A f) => recPredIn_eq (recIn_seqGet hh hf) (recIn_const A 1)
    have hal := rL (rL hc); have har := rL (rR (rL hc))
    have hol := rL (rL hc); have hor := rR hc
    have c1 := recPredIn_and (recPredIn_and (recPredIn_eq (rAnd hal har) hc)
      (g _ hal)) (g _ har)
    have c2 := recPredIn_and (recPredIn_and (recPredIn_eq (rOr hol hor) hc)
      (g _ hol)) (g _ hor)
    have c3 := recPredIn_and (recPredIn_comp (crec_bddAllHeadC A) hc) (g _ (rBaF hc))
    have c4 := recPredIn_and (recPredIn_comp (crec_bddExHeadC A) hc) (g _ (rBeF hc))
    have c5 := recPredIn_and (recPredIn_eq (rAll (rL hc) (rR hc)) hc) (g _ (rR hc))
    exact recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or
      (recPredIn_or (recPredIn_comp (hsig A) hc) c1) c2) c3) c4) c5
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isPiC_iff, isSigmaC_iff]
    have getIH : ∀ x < c, seqGet h x = 1 → ∃ φ, encodeForm φ = x ∧ IsPi (n + 1) φ :=
      fun x hx hs => (isPiC_iff _ _).mp ((ih x hx).symm.trans (beq_iff_eq.mpr hs))
    have putIH : ∀ φ, encodeForm φ < c → IsPi (n + 1) φ → seqGet h (encodeForm φ) = 1 :=
      fun φ hx hs => beq_iff_eq.mp ((ih _ hx).trans ((isPiC_iff _ _).mpr ⟨φ, rfl, hs⟩))
    constructor
    · rintro (((((⟨φ, rfl, hs⟩ | ⟨⟨hc, hl⟩, hr⟩) | ⟨⟨hc, hl⟩, hr⟩)
        | ⟨hbh, hf⟩) | ⟨hbh, hf⟩) | ⟨hc, hf⟩)
      · exact ⟨φ, rfl, IsPi.ofSigma hs⟩
      · obtain ⟨a, ha, pa⟩ := getIH _ (lt_of_lt_of_eq (andC_lt_left _ _) hc) hl
        obtain ⟨b, hb, pb⟩ := getIH _ (lt_of_lt_of_eq (andC_lt_right _ _) hc) hr
        exact ⟨Formula.and a b, by rw [encodeForm_derived.2.2.1, ha, hb, hc], IsPi.and pa pb⟩
      · obtain ⟨a, ha, pa⟩ := getIH _ (lt_of_lt_of_eq (orC_lt_left _ _) hc) hl
        obtain ⟨b, hb, pb⟩ := getIH _ (lt_of_lt_of_eq (orC_lt_right _ _) hc) hr
        exact ⟨Formula.or a b, by rw [encodeForm_derived.2.1, ha, hb, hc], IsPi.or pa pb⟩
      · rcases (bddAllHeadC_spec c).mp hbh with ⟨t, ht, hc, h1, h2, h3⟩
        obtain ⟨α, hα, pα⟩ :=
          getIH _ (lt_of_lt_of_eq (bddAllC_lt (baV c) (baT c) (baW c) (baF c)) hc) hf
        exact ⟨Formula.bddAll (baV c) t (baW c) α,
          by rw [encodeForm_derived.2.2.2.2.1, ht, hα, hc], IsPi.bddAll _ t _ h1 h2 h3 pα⟩
      · rcases (bddExHeadC_spec c).mp hbh with ⟨t, ht, hc, h1, h2, h3⟩
        obtain ⟨α, hα, pα⟩ :=
          getIH _ (lt_of_lt_of_eq (bddExC_lt (beV c) (beT c) (beW c) (beF c)) hc) hf
        exact ⟨Formula.bddEx (beV c) t (beW c) α,
          by rw [encodeForm_derived.2.2.2.2.2, ht, hα, hc], IsPi.bddEx _ t _ h1 h2 h3 pα⟩
      · obtain ⟨α, hα, pα⟩ :=
          getIH _ (lt_of_lt_of_eq (lt_natPair_right_of_pos (by omega)) hc) hf
        exact ⟨Formula.all (cL c) α,
          (show encodeForm _ = allC _ _ from rfl).trans (by rw [hα, hc]), IsPi.all _ pα⟩
    · rintro ⟨φ, rfl, hp⟩
      cases hp with
      | ofSigma hs => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl, hs⟩))))
      | @and _ a b pa pb =>
          left; left; left; left; right
          have d := destruct_derived.2.1 (encodeForm a) (encodeForm b)
          rw [encodeForm_derived.2.2.1, d.1, d.2]
          exact ⟨⟨rfl, putIH a (andC_lt_left _ _) pa⟩, putIH b (andC_lt_right _ _) pb⟩
      | @or _ a b pa pb =>
          left; left; left; right
          have d := destruct_derived.1 (encodeForm a) (encodeForm b)
          rw [encodeForm_derived.2.1, d.1, d.2]
          exact ⟨⟨rfl, putIH a (orC_lt_left _ _) pa⟩, putIH b (orC_lt_right _ _) pb⟩
      | @bddAll _ v t w α h1 h2 h3 pα =>
          left; left; right
          have hbf : baF (encodeForm (Formula.bddAll v t w α)) = encodeForm α :=
            (bddAll_parts v t w α).2.2.2
          have hseq := putIH α (bddAllC_lt v (encodeTerm t) w (encodeForm α)) pα
          exact ⟨bddAllHeadC_mk α h1 h2 h3, by rw [hbf]; exact hseq⟩
      | @bddEx _ v t w α h1 h2 h3 pα =>
          left; right
          have hbf : beF (encodeForm (Formula.bddEx v t w α)) = encodeForm α :=
            (bddEx_parts v t w α).2.2.2
          have hseq := putIH α (bddExC_lt v (encodeTerm t) w (encodeForm α)) pα
          exact ⟨bddExHeadC_mk α h1 h2 h3, by rw [hbf]; exact hseq⟩
      | @all _ v α pα =>
          right
          have hlt : encodeForm α < encodeForm (Formula.all v α) :=
            lt_natPair_right_of_pos (by omega)
          simp only [encodeForm, allC, cL, cR, Nat.unpair_pair, true_and]
          exact putIH α hlt pα

private lemma crec_isSigma_isPi : ∀ n : ℕ, CRecPred (isSigmaC n) ∧ CRecPred (isPiC n)
  | 0 =>
      ⟨fun A => recPredIn_congr (crec_isDelta0C A) fun c => Bool.eq_iff_iff.mpr <| by
        simp only [isDelta0C_iff, isSigmaC_iff]
        exact ⟨fun ⟨φ, h, d⟩ => ⟨φ, h, IsSigma.zero d⟩,
               fun ⟨φ, h, s⟩ => by cases s with | zero d => exact ⟨φ, h, d⟩⟩,
       fun A => recPredIn_congr (crec_isDelta0C A) fun c => Bool.eq_iff_iff.mpr <| by
        simp only [isDelta0C_iff, isPiC_iff]
        exact ⟨fun ⟨φ, h, d⟩ => ⟨φ, h, IsPi.zero d⟩,
               fun ⟨φ, h, p⟩ => by cases p with | zero d => exact ⟨φ, h, d⟩⟩⟩
  | n + 1 =>
      ⟨crec_isSigma_step (crec_isSigma_isPi n).2,
       crec_isPi_step (crec_isSigma_isPi n).1⟩

/-! Generic monotone trace lists + computable `Δ₀` satisfaction + uniform Post upper bound. -/

private def StepMono (step : (ℕ → ℕ) → ℕ → Bool) : Prop :=
  ∀ (g1 g2 : ℕ → ℕ) (d k : ℕ),
    (∀ i ≤ k, g2 (d + i) = g1 i) → step g1 k = true → step g2 (d + k) = true

private def TraceOk (step : (ℕ → ℕ) → ℕ → Bool) (tr : List ℕ) : Prop :=
  ∀ k < tr.length, step (fun i => tr.getD i 0) k = true

private lemma traceOk_append {step : (ℕ → ℕ) → ℕ → Bool} (hm : StepMono step)
    {xs ys : List ℕ} (hx : TraceOk step xs) (hy : TraceOk step ys) :
    TraceOk step (xs ++ ys) := by
  intro k hk; rw [List.length_append] at hk
  by_cases hkx : k < xs.length
  · simpa only [zero_add] using hm (fun i => xs.getD i 0) (fun i => (xs ++ ys).getD i 0) 0 k
      (fun i hi => by
        simp only [zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i < xs.length)]) (hx k hkx)
  · obtain ⟨j, rfl⟩ : ∃ j, k = xs.length + j := ⟨k - xs.length, by omega⟩
    exact hm (fun i => ys.getD i 0) (fun i => (xs ++ ys).getD i 0) xs.length j
      (fun i _ => by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega : xs.length ≤ xs.length + i),
          Nat.add_sub_cancel_left]) (hy j (by omega))

private lemma traceOk_snoc {step : (ℕ → ℕ) → ℕ → Bool} (hm : StepMono step)
    {tr : List ℕ} (ent : ℕ) (htr : TraceOk step tr)
    (hlast : step (fun i => (tr ++ [ent]).getD i 0) tr.length = true) :
    TraceOk step (tr ++ [ent]) := by
  intro k hk; rw [List.length_append, List.length_singleton] at hk
  by_cases hkt : k < tr.length
  · simpa only [zero_add] using hm (fun i => tr.getD i 0) (fun i => (tr ++ [ent]).getD i 0) 0 k
      (fun i hi => by
        simp only [zero_add, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : i < tr.length)]) (htr k hkt)
  · have : k = tr.length := by omega
    subst this; exact hlast

private lemma traceOk_collect {step : (ℕ → ℕ) → ℕ → Bool} (hm : StepMono step)
    {B : ℕ} {f : ℕ → ℕ} (h : ∀ m < B, ∃ tr, f m ∈ tr ∧ TraceOk step tr) :
    ∃ tr : List ℕ, (∀ m < B, f m ∈ tr) ∧ TraceOk step tr := by
  induction B with
  | zero => exact ⟨[], fun _ hm => by omega, fun _ hk => by simp at hk⟩
  | succ B ih =>
      obtain ⟨tr1, h1, ok1⟩ := ih fun m hm => h m (by omega)
      obtain ⟨tr2, h2, ok2⟩ := h B (by omega)
      refine ⟨tr1 ++ tr2, fun m hm => ?_, traceOk_append hm ok1 ok2⟩
      by_cases hmB : m < B
      · exact List.mem_append_left _ (h1 m hmB)
      · have : m = B := by omega
        subst this; exact List.mem_append_right _ h2

private def runTrace (step : (ℕ → ℕ) → ℕ → Bool) (w target : ℕ) : Bool :=
  let s := (Nat.unpair w).1; let len := (Nat.unpair w).2
  bddAllNat (step (seqGet s)) len && bddExNat (fun k => seqGet s k == target) len

private lemma runTrace_of_list {step : (ℕ → ℕ) → ℕ → Bool} (hm : StepMono step)
    {tr : List ℕ} {target : ℕ} (hmem : target ∈ tr) (hok : TraceOk step tr) :
    ∃ w : ℕ, runTrace step w target = true := by
  let s := tr.foldr Nat.pair 0
  refine ⟨Nat.pair s tr.length, ?_⟩
  simp only [runTrace, Nat.unpair_pair, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff, beq_iff_eq]
  obtain ⟨k0, hk0, he0⟩ := List.getElem_of_mem hmem
  refine ⟨fun k hk => ?_, k0, hk0, (seqGet_from_list tr k0 hk0).trans he0⟩
  simpa only [zero_add] using hm (fun i => tr.getD i 0) (seqGet s) 0 k
    (fun i hi => by
      have hil : i < tr.length := by omega
      simp only [zero_add, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hil, Option.getD_some]
      exact seqGet_from_list tr i hil) (hok k hk)

private lemma recPredIn_runTrace {A : Set ℕ} {step : (ℕ → ℕ) → ℕ → Bool}
    (hs : RecPredIn A (fun p => step (seqGet (Nat.unpair p).1) (Nat.unpair p).2)) :
    RecPredIn A (fun q => runTrace step (Nat.unpair q).1 (Nat.unpair q).2) := by
  have hw := recIn_fst A; have ht := recIn_snd A
  have hseq := recIn_comp (recIn_fst A) hw; have hlen := recIn_comp (recIn_snd A) hw
  have h1 := recPredIn_bddAll (p := fun q k => step (seqGet (Nat.unpair (Nat.unpair q).1).1) k)
    (recPredIn_comp₂ (p := fun s k => step (seqGet s) k) hs
      (recIn_comp hseq (recIn_fst A)) (recIn_snd A)) hlen
  have h2 := recPredIn_bddEx (p := fun q k =>
      seqGet (Nat.unpair (Nat.unpair q).1).1 k == (Nat.unpair q).2)
    (recPredIn_eq (recIn_seqGet (recIn_comp hseq (recIn_fst A)) (recIn_snd A))
      (recIn_comp ht (recIn_fst A))) hlen
  exact recPredIn_and h1 h2

/-! Computable `Δ₀` satisfaction `decDelta0C`. -/

private noncomputable def d0Step (get : ℕ → ℕ) (k : ℕ) : Bool :=
  let e := get k
  let env := entE e; let c := entX e; let b := entY e
  let has := fun e' c' b' => bddExNat (fun i => get i == mkEnt e' c' b') k
  ((b == 0) || (b == 1)) &&
  (((cTag c == 0) && isTermC (cL c) && isTermC (cR c) &&
      (b == (if evalTermC env (cL c) == evalTermC env (cR c) then 1 else 0))) ||
   ((c == botC) && (b == 0)) ||
   ((cTag c == 2) && isFormC (cL c) && isFormC (cR c) &&
      (((b == 1) && (has env (cL c) 0 || has env (cR c) 1)) ||
       ((b == 0) && has env (cL c) 1 && has env (cR c) 0))) ||
   (bddAllHeadC c && isFormC (baF c) &&
      (((b == 1) && bddAllNat (fun m => has (seqSet env (baV c) m) (baF c) 1)
          (evalTermC env (baT c))) ||
       ((b == 0) && bddExNat (fun m => has (seqSet env (baV c) m) (baF c) 0)
          (evalTermC env (baT c))))) ||
   (bddExHeadC c && isFormC (beF c) &&
      (((b == 1) && bddExNat (fun m => has (seqSet env (beV c) m) (beF c) 1)
          (evalTermC env (beT c))) ||
       ((b == 0) && bddAllNat (fun m => has (seqSet env (beV c) m) (beF c) 0)
          (evalTermC env (beT c))))))

private lemma d0Step_mono : StepMono d0Step := by
  intro g1 g2 d k h hv
  have hex : ∀ x, bddExNat (fun i => g1 i == x) k = true →
      bddExNat (fun i => g2 i == x) (d + k) = true := fun x hx => by
    rcases (bddExNat_iff _ _).mp hx with ⟨i, hi, he⟩
    exact (bddExNat_iff _ _).mpr ⟨d + i, by omega, by rwa [h i (le_of_lt hi)]⟩
  unfold d0Step at hv ⊢; rw [h k le_rfl]; dsimp only at hv ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, bddAllNat_iff] at hv ⊢
  refine ⟨hv.1, ?_⟩
  rcases hv.2 with (((h0 | h1) | ⟨h2, hb⟩) | ⟨h3, hb⟩) | ⟨h4, hb⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl h0)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
  · refine Or.inl (Or.inl (Or.inr ⟨h2, ?_⟩))
    rcases hb with ⟨hb1, ha | hd'⟩ | ⟨⟨hb0, ha⟩, hd'⟩
    · exact Or.inl ⟨hb1, Or.inl (hex _ ha)⟩
    · exact Or.inl ⟨hb1, Or.inr (hex _ hd')⟩
    · exact Or.inr ⟨⟨hb0, hex _ ha⟩, hex _ hd'⟩
  · refine Or.inl (Or.inr ⟨h3, ?_⟩)
    rcases hb with ⟨hb1, ha⟩ | ⟨hb0, he⟩
    · exact Or.inl ⟨hb1, fun m hm => hex _ (ha m hm)⟩
    · rcases (bddExNat_iff _ _).mp he with ⟨m, hm, hme⟩
      exact Or.inr ⟨hb0, (bddExNat_iff _ _).mpr ⟨m, hm, hex _ hme⟩⟩
  · refine Or.inr ⟨h4, ?_⟩
    rcases hb with ⟨hb1, he⟩ | ⟨hb0, ha⟩
    · rcases (bddExNat_iff _ _).mp he with ⟨m, hm, hme⟩
      exact Or.inl ⟨hb1, (bddExNat_iff _ _).mpr ⟨m, hm, hex _ hme⟩⟩
    · exact Or.inr ⟨hb0, fun m hm => hex _ (ha m hm)⟩

private lemma d0Step_sound (get : ℕ → ℕ) (len : ℕ) (hall : ∀ k < len, d0Step get k = true) :
    ∀ k < len, ∀ (env : ℕ) (φ : Formula) (b : ℕ),
      get k = mkEnt env (encodeForm φ) b →
      b = (if StdSat (seqGet env) φ then 1 else 0) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro env φ b hgk
    have hv := hall k hk; unfold d0Step at hv; rw [hgk] at hv
    simp only [(ent_mk env (encodeForm φ) b).1, (ent_mk env (encodeForm φ) b).2.1,
      (ent_mk env (encodeForm φ) b).2.2] at hv
    rcases Bool.and_eq_true_iff.mp hv with ⟨_, hbr⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isTermC_iff, isFormC_iff,
      bddAllHeadC_spec, bddExHeadC_spec, bddAllNat_iff, bddExNat_iff] at hbr
    set c := encodeForm φ
    rcases hbr with (((⟨⟨⟨h0, ⟨t1, ht1⟩⟩, ⟨t2, ht2⟩⟩, hb⟩ | ⟨h1, hb⟩) |
        ⟨⟨⟨h2, ⟨a, ha⟩⟩, ⟨d, hd⟩⟩, hb⟩) |
        ⟨⟨⟨t, ht, hc, h1, h2, h3⟩, ⟨α, hα⟩⟩, hb⟩) |
        ⟨⟨⟨t, ht, hc, h1, h2, h3⟩, ⟨α, hα⟩⟩, hb⟩
    · have hφ : φ = Formula.eq t1 t2 := encodeForm_injective (by
        change c = encodeForm (Formula.eq t1 t2)
        rw [encodeForm, ht1, ht2, ← h0, pair_tag_lr])
      rw [hb, hφ, ← ht1, ← ht2, evalTermC_encode, evalTermC_encode, StdSat]
      by_cases he : t1.eval (seqGet env) = t2.eval (seqGet env) <;> simp [he]
    · have hφ : φ = Formula.bot := encodeForm_injective h1
      simp [hb, hφ, StdSat]
    · have hφ : φ = Formula.imp a d := encodeForm_injective (by
        change c = encodeForm (Formula.imp a d)
        rw [encodeForm, ha, hd, ← h2, pair_tag_lr])
      rw [hφ, StdSat]
      rcases hb with ⟨rfl, ⟨i, hi, hgi⟩ | ⟨i, hi, hgi⟩⟩ | ⟨⟨rfl, ⟨i, hi, hgi⟩⟩, ⟨j, hj, hgj⟩⟩
      · rw [← ha] at hgi
        have := ih i hi (lt_trans hi hk) env a 0 hgi
        by_cases hs : StdSat (seqGet env) a <;> simp [hs] at this ⊢
      · rw [← hd] at hgi
        have := ih i hi (lt_trans hi hk) env d 1 hgi
        by_cases hs : StdSat (seqGet env) d <;> simp [hs] at this ⊢
      · rw [← ha] at hgi; rw [← hd] at hgj
        have hia := ih i hi (lt_trans hi hk) env a 1 hgi
        have hid := ih j hj (lt_trans hj hk) env d 0 hgj
        by_cases hsa : StdSat (seqGet env) a <;> by_cases hsd : StdSat (seqGet env) d <;>
          simp [hsa, hsd] at hia hid ⊢
    · have hφ : φ = Formula.bddAll (baV c) t (baW c) α := encodeForm_injective
        (by rw [encodeForm_derived.2.2.2.2.1, ht, hα, hc])
      rw [hφ, stdSat_bddAll _ _ _ _ _ h1 h2 h3]
      rw [← ht, evalTermC_encode] at hb
      rcases hb with ⟨rfl, hallm⟩ | ⟨rfl, ⟨m, hm, i, hi, hgi⟩⟩
      · rw [if_pos]; intro m hm
        rcases hallm m hm with ⟨i, hi, hgi⟩; rw [← hα] at hgi
        have := ih i hi (lt_trans hi hk) (seqSet env (baV c) m) α 1 hgi
        rw [seqGet_seqSet] at this
        by_cases hs : StdSat (Function.update (seqGet env) (baV c) m) α <;> simp [hs] at this ⊢
      · rw [if_neg]; intro hall'; rw [← hα] at hgi
        have := ih i hi (lt_trans hi hk) (seqSet env (baV c) m) α 0 hgi
        rw [seqGet_seqSet, if_pos (hall' m hm)] at this; omega
    · have hφ : φ = Formula.bddEx (beV c) t (beW c) α := encodeForm_injective
        (by rw [encodeForm_derived.2.2.2.2.2, ht, hα, hc])
      rw [hφ, stdSat_bddEx _ _ _ _ _ h1 h2 h3]
      rw [← ht, evalTermC_encode] at hb
      rcases hb with ⟨rfl, ⟨m, hm, i, hi, hgi⟩⟩ | ⟨rfl, hallm⟩
      · rw [if_pos]; refine ⟨m, hm, ?_⟩; rw [← hα] at hgi
        have := ih i hi (lt_trans hi hk) (seqSet env (beV c) m) α 1 hgi
        rw [seqGet_seqSet] at this
        by_cases hs : StdSat (Function.update (seqGet env) (beV c) m) α <;> simp [hs] at this ⊢
      · rw [if_neg]; rintro ⟨m, hm, hsm⟩
        rcases hallm m hm with ⟨i, hi, hgi⟩; rw [← hα] at hgi
        have := ih i hi (lt_trans hi hk) (seqSet env (beV c) m) α 0 hgi
        rw [seqGet_seqSet, if_pos hsm] at this; omega

private lemma d0Step_complete {φ : Formula} (hd : IsDelta0 φ) :
    ∀ env : ℕ, ∃ tr : List ℕ,
      mkEnt env (encodeForm φ) (if StdSat (seqGet env) φ then 1 else 0) ∈ tr ∧
      TraceOk d0Step tr := by
  have memEx : ∀ {tr : List ℕ} {x ent : ℕ}, x ∈ tr →
      bddExNat (fun i => (tr ++ [ent]).getD i 0 == x) tr.length = true := fun hx => by
    obtain ⟨i, hi, he⟩ := mem_getD_snoc _ hx
    exact (bddExNat_iff _ _).mpr ⟨i, hi, beq_iff_eq.mpr he⟩
  have d0F : ∀ {ψ : Formula}, IsDelta0 ψ → isFormC (encodeForm ψ) = true :=
    fun _ => (isFormC_iff _).mpr ⟨_, rfl⟩
  induction hd with
  | eq t1 t2 =>
      intro env
      let b := if StdSat (seqGet env) (Formula.eq t1 t2) then 1 else 0
      let ent := mkEnt env (encodeForm (Formula.eq t1 t2)) b
      refine ⟨[ent], List.mem_singleton_self _, traceOk_snoc (tr := []) d0Step_mono ent
        (fun _ h => by simp at h) ?_⟩
      unfold d0Step; dsimp only; rw [getD_snoc_self [] ent]
      simp only [ent, (ent_mk env _ b).1, (ent_mk env _ b).2.1, (ent_mk env _ b).2.2,
        encodeForm, cTag, cL, cR, Nat.unpair_pair, evalTermC_encode]
      have ht1 : isTermC (encodeTerm t1) = true := (isTermC_iff _).mpr ⟨t1, rfl⟩
      have ht2 : isTermC (encodeTerm t2) = true := (isTermC_iff _).mpr ⟨t2, rfl⟩
      by_cases he : t1.eval (seqGet env) = t2.eval (seqGet env) <;>
        simp [b, StdSat, he, ht1, ht2]
  | bot =>
      intro env
      let ent := mkEnt env (encodeForm Formula.bot) 0
      refine ⟨[ent], by simp [StdSat, ent], traceOk_snoc (tr := []) d0Step_mono ent
        (fun _ h => by simp at h) ?_⟩
      unfold d0Step; dsimp only; rw [getD_snoc_self [] ent]
      simp [ent, (ent_mk env _ 0).1, (ent_mk env _ 0).2.1, (ent_mk env _ 0).2.2,
        encodeForm, botC]
  | @imp a d da db ia id_ =>
      intro env
      obtain ⟨tr1, m1, ok1⟩ := ia env; obtain ⟨tr2, m2, ok2⟩ := id_ env
      let b := if StdSat (seqGet env) (Formula.imp a d) then 1 else 0
      let ent := mkEnt env (encodeForm (Formula.imp a d)) b
      refine ⟨(tr1 ++ tr2) ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
        traceOk_snoc d0Step_mono ent (traceOk_append d0Step_mono ok1 ok2) ?_⟩
      have hx1 := memEx (ent := ent) (List.mem_append_left tr2 m1)
      have hx2 := memEx (ent := ent) (List.mem_append_right tr1 m2)
      unfold d0Step; dsimp only; rw [getD_snoc_self]
      simp only [ent, (ent_mk env _ b).1, (ent_mk env _ b).2.1, (ent_mk env _ b).2.2]
      have hhd : (b == 0) || (b == 1) := by
        by_cases h : StdSat (seqGet env) (Formula.imp a d) <;> simp [b, h]
      refine Bool.and_eq_true_iff.mpr ⟨hhd, ?_⟩
      simp only [Bool.or_eq_true]; left; left; right
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, encodeForm, cTag, cL, cR,
        Nat.unpair_pair, d0F da, d0F db, true_and]
      by_cases ha : StdSat (seqGet env) a <;> by_cases hd' : StdSat (seqGet env) d
      · rw [if_pos hd'] at hx2
        exact Or.inl ⟨if_pos fun _ => hd', Or.inr hx2⟩
      · rw [if_pos ha] at hx1; rw [if_neg hd'] at hx2
        exact Or.inr ⟨⟨if_neg fun h => hd' (h ha), hx1⟩, hx2⟩
      · rw [if_neg ha] at hx1
        exact Or.inl ⟨if_pos fun h => (ha h).elim, Or.inl hx1⟩
      · rw [if_neg ha] at hx1
        exact Or.inl ⟨if_pos fun h => (ha h).elim, Or.inl hx1⟩
  | @bddAll v t w α h1 h2 h3 dα ih =>
      intro env
      let B := t.eval (seqGet env)
      have hhead : bddAllHeadC (encodeForm (Formula.bddAll v t w α)) = true :=
        bddAllHeadC_mk α h1 h2 h3
      have dd := bddAll_parts v t w α
      by_cases hsat : StdSat (seqGet env) (Formula.bddAll v t w α)
      · have hall := (stdSat_bddAll _ _ _ _ _ h1 h2 h3).mp hsat
        obtain ⟨tr, hmem, hok⟩ := traceOk_collect (B := B) d0Step_mono
          (f := fun m => mkEnt (seqSet env v m) (encodeForm α) 1) fun m hm => by
            obtain ⟨trm, mm, okm⟩ := ih (seqSet env v m)
            rw [seqGet_seqSet, if_pos (hall m hm)] at mm; exact ⟨trm, mm, okm⟩
        let ent := mkEnt env (encodeForm (Formula.bddAll v t w α)) 1
        refine ⟨tr ++ [ent], by simp [hsat, ent], traceOk_snoc d0Step_mono ent hok ?_⟩
        unfold d0Step; dsimp only; rw [getD_snoc_self]
        simp only [ent, (ent_mk env _ 1).1, (ent_mk env _ 1).2.1, (ent_mk env _ 1).2.2]
        refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
        simp only [Bool.or_eq_true]; left; right
        have f1 : baV (encodeForm (Formula.bddAll v t w α)) = v := dd.1
        have f2 : baT (encodeForm (Formula.bddAll v t w α)) = encodeTerm t := dd.2.1
        have f3 : baF (encodeForm (Formula.bddAll v t w α)) = encodeForm α := dd.2.2.2
        rw [hhead, f1, f2, f3, d0F dα, evalTermC_encode]
        simpa [bddAllNat_iff] using fun m hm => memEx (hmem m hm)
      · have hnot : ∃ m < B, ¬ StdSat (Function.update (seqGet env) v m) α := by
          by_contra hc
          exact hsat ((stdSat_bddAll _ _ _ _ _ h1 h2 h3).mpr fun m hm =>
            Classical.byContradiction fun hn => hc ⟨m, hm, hn⟩)
        rcases hnot with ⟨m, hm, hnm⟩
        obtain ⟨tr, mm, hok⟩ := ih (seqSet env v m)
        rw [seqGet_seqSet, if_neg hnm] at mm
        let ent := mkEnt env (encodeForm (Formula.bddAll v t w α)) 0
        refine ⟨tr ++ [ent], by simp [hsat, ent], traceOk_snoc d0Step_mono ent hok ?_⟩
        unfold d0Step; dsimp only; rw [getD_snoc_self]
        simp only [ent, (ent_mk env _ 0).1, (ent_mk env _ 0).2.1, (ent_mk env _ 0).2.2]
        refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
        simp only [Bool.or_eq_true]; left; right
        have f1 : baV (encodeForm (Formula.bddAll v t w α)) = v := dd.1
        have f2 : baT (encodeForm (Formula.bddAll v t w α)) = encodeTerm t := dd.2.1
        have f3 : baF (encodeForm (Formula.bddAll v t w α)) = encodeForm α := dd.2.2.2
        rw [hhead, f1, f2, f3, d0F dα, evalTermC_encode]
        simpa using (bddExNat_iff _ _).mpr ⟨m, hm, memEx mm⟩
  | @bddEx v t w α h1 h2 h3 dα ih =>
      intro env
      let B := t.eval (seqGet env)
      have hhead : bddExHeadC (encodeForm (Formula.bddEx v t w α)) = true :=
        bddExHeadC_mk α h1 h2 h3
      have dd := bddEx_parts v t w α
      by_cases hsat : StdSat (seqGet env) (Formula.bddEx v t w α)
      · rcases (stdSat_bddEx _ _ _ _ _ h1 h2 h3).mp hsat with ⟨m, hm, hsm⟩
        obtain ⟨tr, mm, hok⟩ := ih (seqSet env v m)
        rw [seqGet_seqSet, if_pos hsm] at mm
        let ent := mkEnt env (encodeForm (Formula.bddEx v t w α)) 1
        refine ⟨tr ++ [ent], by simp [hsat, ent], traceOk_snoc d0Step_mono ent hok ?_⟩
        unfold d0Step; dsimp only; rw [getD_snoc_self]
        simp only [ent, (ent_mk env _ 1).1, (ent_mk env _ 1).2.1, (ent_mk env _ 1).2.2]
        refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
        simp only [Bool.or_eq_true]; right
        have f1 : beV (encodeForm (Formula.bddEx v t w α)) = v := dd.1
        have f2 : beT (encodeForm (Formula.bddEx v t w α)) = encodeTerm t := dd.2.1
        have f3 : beF (encodeForm (Formula.bddEx v t w α)) = encodeForm α := dd.2.2.2
        rw [hhead, f1, f2, f3, d0F dα, evalTermC_encode]
        simpa using (bddExNat_iff _ _).mpr ⟨m, hm, memEx mm⟩
      · have hall : ∀ m < B, ¬ StdSat (Function.update (seqGet env) v m) α :=
          fun m hm hs => hsat ((stdSat_bddEx _ _ _ _ _ h1 h2 h3).mpr ⟨m, hm, hs⟩)
        obtain ⟨tr, hmem, hok⟩ := traceOk_collect (B := B) d0Step_mono
          (f := fun m => mkEnt (seqSet env v m) (encodeForm α) 0) fun m hm => by
            obtain ⟨trm, mm, okm⟩ := ih (seqSet env v m)
            rw [seqGet_seqSet, if_neg (hall m hm)] at mm; exact ⟨trm, mm, okm⟩
        let ent := mkEnt env (encodeForm (Formula.bddEx v t w α)) 0
        refine ⟨tr ++ [ent], by simp [hsat, ent], traceOk_snoc d0Step_mono ent hok ?_⟩
        unfold d0Step; dsimp only; rw [getD_snoc_self]
        simp only [ent, (ent_mk env _ 0).1, (ent_mk env _ 0).2.1, (ent_mk env _ 0).2.2]
        refine Bool.and_eq_true_iff.mpr ⟨rfl, ?_⟩
        simp only [Bool.or_eq_true]; right
        have f1 : beV (encodeForm (Formula.bddEx v t w α)) = v := dd.1
        have f2 : beT (encodeForm (Formula.bddEx v t w α)) = encodeTerm t := dd.2.1
        have f3 : beF (encodeForm (Formula.bddEx v t w α)) = encodeForm α := dd.2.2.2
        rw [hhead, f1, f2, f3, d0F dα, evalTermC_encode]
        simpa [bddAllNat_iff] using fun m hm => memEx (hmem m hm)

private lemma recPredIn_exSeqEq {A : Set ℕ} {fs fk ft : ℕ → ℕ}
    (hs : RecIn A fs) (hk : RecIn A fk) (ht : RecIn A ft) :
    RecPredIn A (fun x => bddExNat (fun i => seqGet (fs x) i == ft x) (fk x)) :=
  recPredIn_bddEx
    (recPredIn_eq (recIn_seqGet (recIn_comp hs (recIn_fst A)) (recIn_snd A))
      (recIn_comp ht (recIn_fst A))) hk

private lemma crec_d0Step :
    CRecPred (fun p => d0Step (seqGet (Nat.unpair p).1) (Nat.unpair p).2) := fun A => by
  have hs := recIn_fst A; have hk := recIn_snd A
  have he := recIn_seqGet hs hk
  have henv := recIn_comp (recIn_of_primrec A primrec_entE) he
  have hc := recIn_comp (recIn_of_primrec A primrec_entX) he
  have hb := recIn_comp (recIn_of_primrec A primrec_entY) he
  have mkE := fun f1 f2 (h1 : RecIn A f1) (h2 : RecIn A f2) (bv : ℕ) =>
    recIn_pair h1 (recIn_pair h2 (recIn_const A bv))
  have has := fun f1 f2 (h1 : RecIn A f1) (h2 : RecIn A f2) (bv : ℕ) =>
    recPredIn_exSeqEq hs hk (mkE _ _ h1 h2 bv)
  have evT := fun ft (ht : RecIn A ft) => recIn_comp₂ (crec_evalTermC A) henv ht
  have hasM := fun fv ff (hv : RecIn A fv) (hf : RecIn A ff) (bv : ℕ) =>
    recPredIn_exSeqEq (recIn_comp hs (recIn_fst A)) (recIn_comp hk (recIn_fst A))
      (mkE _ _ (recIn_seqSet (recIn_comp henv (recIn_fst A)) (recIn_comp hv (recIn_fst A))
        (recIn_snd A)) (recIn_comp hf (recIn_fst A)) bv)
  have hb0 := recPredIn_eq hb (recIn_const A 0)
  have hb1 := recPredIn_eq hb (recIn_const A 1)
  have c0 := recPredIn_and (recPredIn_and (recPredIn_and
    (recPredIn_eq (rTag hc) (recIn_const A 0))
    (recPredIn_comp (crec_isTermC A) (rL hc))) (recPredIn_comp (crec_isTermC A) (rR hc)))
    (recPredIn_eq hb (recIn_ite (recPredIn_eq (evT _ (rL hc)) (evT _ (rR hc)))
      (recIn_const A 1) (recIn_const A 0)))
  have c1 := recPredIn_and (recPredIn_eq hc (recIn_const A botC)) hb0
  have c2 := recPredIn_and (recPredIn_and (recPredIn_and
    (recPredIn_eq (rTag hc) (recIn_const A 2))
    (recPredIn_comp (crec_isFormC A) (rL hc))) (recPredIn_comp (crec_isFormC A) (rR hc)))
    (recPredIn_or (recPredIn_and hb1 (recPredIn_or (has _ _ henv (rL hc) 0)
        (has _ _ henv (rR hc) 1)))
      (recPredIn_and (recPredIn_and hb0 (has _ _ henv (rL hc) 1)) (has _ _ henv (rR hc) 0)))
  have c3 := recPredIn_and (recPredIn_and (recPredIn_comp (crec_bddAllHeadC A) hc)
      (recPredIn_comp (crec_isFormC A) (rBaF hc)))
    (recPredIn_or (recPredIn_and hb1 (recPredIn_bddAll
        (p := fun p m => let t := seqGet (Nat.unpair p).1 (Nat.unpair p).2
          bddExNat (fun i => seqGet (Nat.unpair p).1 i ==
            mkEnt (seqSet (entE t) (baV (entX t)) m) (baF (entX t)) 1) (Nat.unpair p).2)
        (hasM _ _ (rBaV hc) (rBaF hc) 1) (evT _ (rBaT hc))))
      (recPredIn_and hb0 (recPredIn_bddEx
        (p := fun p m => let t := seqGet (Nat.unpair p).1 (Nat.unpair p).2
          bddExNat (fun i => seqGet (Nat.unpair p).1 i ==
            mkEnt (seqSet (entE t) (baV (entX t)) m) (baF (entX t)) 0) (Nat.unpair p).2)
        (hasM _ _ (rBaV hc) (rBaF hc) 0) (evT _ (rBaT hc)))))
  have c4 := recPredIn_and (recPredIn_and (recPredIn_comp (crec_bddExHeadC A) hc)
      (recPredIn_comp (crec_isFormC A) (rBeF hc)))
    (recPredIn_or (recPredIn_and hb1 (recPredIn_bddEx
        (p := fun p m => let t := seqGet (Nat.unpair p).1 (Nat.unpair p).2
          bddExNat (fun i => seqGet (Nat.unpair p).1 i ==
            mkEnt (seqSet (entE t) (beV (entX t)) m) (beF (entX t)) 1) (Nat.unpair p).2)
        (hasM _ _ (rBeV hc) (rBeF hc) 1) (evT _ (rBeT hc))))
      (recPredIn_and hb0 (recPredIn_bddAll
        (p := fun p m => let t := seqGet (Nat.unpair p).1 (Nat.unpair p).2
          bddExNat (fun i => seqGet (Nat.unpair p).1 i ==
            mkEnt (seqSet (entE t) (beV (entX t)) m) (beF (entX t)) 0) (Nat.unpair p).2)
        (hasM _ _ (rBeV hc) (rBeF hc) 0) (evT _ (rBeT hc)))))
  exact recPredIn_and (recPredIn_or hb0 hb1)
    (recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or c0 c1) c2) c3) c4)

private lemma exists_delta0_dec :
    ∃ d : ℕ → ℕ → Bool,
      RecPredIn (iterJump 0) (fun p => d (Nat.unpair p).1 (Nat.unpair p).2) ∧
      ∀ (env : ℕ) (φ : Formula), IsDelta0 φ →
        (d env (encodeForm φ) = true ↔ StdSat (seqGet env) φ) := by
  let A := iterJump 0
  have hrt := recPredIn_runTrace (crec_d0Step A)
  have hrun : ∀ bv : ℕ, RecPredIn A (fun q =>
      runTrace d0Step (Nat.unpair q).2
        (mkEnt (Nat.unpair (Nat.unpair q).1).1 (Nat.unpair (Nat.unpair q).1).2 bv)) :=
    fun bv => recPredIn_comp₂ hrt (recIn_snd A)
      (recIn_pair (recIn_comp (recIn_fst A) (recIn_fst A))
        (recIn_pair (recIn_comp (recIn_snd A) (recIn_fst A)) (recIn_const A bv)))
  let p : ℕ → ℕ → Bool := fun ec w =>
    !(isDelta0C (Nat.unpair ec).2) ||
    runTrace d0Step w (mkEnt (Nat.unpair ec).1 (Nat.unpair ec).2 1) ||
    runTrace d0Step w (mkEnt (Nat.unpair ec).1 (Nat.unpair ec).2 0)
  have hp : RecPredIn A (fun q => p (Nat.unpair q).1 (Nat.unpair q).2) :=
    recPredIn_or (recPredIn_or (recPredIn_not (recPredIn_comp (crec_isDelta0C A)
      (recIn_comp (recIn_snd A) (recIn_fst A)))) (hrun 1)) (hrun 0)
  have htot : ∀ ec, ∃ w, p ec w = true := fun ec => by
    cases hd : isDelta0C (Nat.unpair ec).2 with
    | false => exact ⟨0, by simp [p, hd]⟩
    | true =>
        obtain ⟨φ, hφ, hdφ⟩ := (isDelta0C_iff _).mp hd
        obtain ⟨tr, hm, hok⟩ := d0Step_complete hdφ (Nat.unpair ec).1
        obtain ⟨w, hw⟩ := runTrace_of_list d0Step_mono hm hok
        refine ⟨w, ?_⟩
        simp only [p, ← hφ, Bool.or_eq_true]
        by_cases hs : StdSat (seqGet (Nat.unpair ec).1) φ
        · rw [if_pos hs] at hw; exact Or.inl (Or.inr hw)
        · rw [if_neg hs] at hw; exact Or.inr hw
  obtain ⟨g, hg, hgspec⟩ := recIn_of_total_rfind hp htot
  have hsnd : ∀ w env (φ : Formula) bv,
      runTrace d0Step w (mkEnt env (encodeForm φ) bv) = true →
      bv = (if StdSat (seqGet env) φ then 1 else 0) := fun w env φ bv hr => by
    simp only [runTrace, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff, beq_iff_eq] at hr
    rcases hr.2 with ⟨k, hk, hgk⟩
    exact d0Step_sound _ _ hr.1 k hk env φ bv hgk
  refine ⟨fun env c => runTrace d0Step (g (Nat.pair env c)) (mkEnt env c 1), ?_,
    fun env φ hd => ?_⟩
  · exact recPredIn_congr (recPredIn_comp₂ hrt hg
      (recIn_pair (recIn_fst A) (recIn_pair (recIn_snd A) (recIn_const A 1))))
      fun q => by dsimp only [mkEnt]; rw [Nat.pair_unpair]
  · constructor
    · intro hr; have := hsnd _ env φ 1 hr
      by_cases hs : StdSat (seqGet env) φ <;> simp [hs] at this ⊢
    · intro hs
      have hsp := (hgspec (Nat.pair env (encodeForm φ))).1
      have hd' : isDelta0C (encodeForm φ) = true := (isDelta0C_iff _).mpr ⟨φ, rfl, hd⟩
      simp only [p, Nat.unpair_pair, hd', Bool.not_true, Bool.false_or, Bool.or_eq_true] at hsp
      rcases hsp with h1 | h0
      · exact h1
      · have := hsnd _ env φ 0 h0; rw [if_pos hs] at this; omega

/-! Uniform Post upper bound for `Σ_{n+1}` and `Π_{n+1}`. -/

private def eqExceptC (e1 e2 v bound : ℕ) : Bool :=
  bddAllNat (fun r => (r == v) || (seqGet e1 r == seqGet e2 r)) bound

private lemma recPredIn_eqExceptC {A : Set ℕ} {f1 f2 fv fb : ℕ → ℕ}
    (h1 : RecIn A f1) (h2 : RecIn A f2) (hv : RecIn A fv) (hb : RecIn A fb) :
    RecPredIn A (fun x => eqExceptC (f1 x) (f2 x) (fv x) (fb x)) :=
  recPredIn_bddAll (p := fun x r => (r == fv x) || (seqGet (f1 x) r == seqGet (f2 x) r))
    (recPredIn_or
      (recPredIn_eq (recIn_snd A) (recIn_comp hv (recIn_fst A)))
      (recPredIn_eq (recIn_seqGet (recIn_comp h1 (recIn_fst A)) (recIn_snd A))
        (recIn_seqGet (recIn_comp h2 (recIn_fst A)) (recIn_snd A)))) hb

private lemma recPredIn_bddQBranch {A : Set ℕ} (isAll : Bool)
    (hd : ℕ → Bool) (hhd : CRecPred hd)
    (fv ft ff : ℕ → ℕ) (hv : RecIn A fv) (ht : RecIn A ft) (hf : RecIn A ff) :
    RecPredIn A (fun p =>
      let get := seqGet (Nat.unpair p).1; let k := (Nat.unpair p).2
      let env := (Nat.unpair (get k)).1; let c := (Nat.unpair (get k)).2
      let q := fun m => bddExNat (fun i => get i == Nat.pair (seqSet env (fv c) m) (ff c)) k
      hd c && isFormC (ff c) &&
        (if isAll then bddAllNat q (evalTermC env (ft c))
         else bddExNat q (evalTermC env (ft c)))) := by
  have hs := recIn_fst A; have hk := recIn_snd A
  have hgk := recIn_seqGet hs hk
  have henv := recIn_comp (recIn_fst A) hgk
  have hc := recIn_comp (recIn_snd A) hgk
  have hbody : RecPredIn A (fun z =>
      let p := (Nat.unpair z).1; let m := (Nat.unpair z).2
      let gk := seqGet (Nat.unpair p).1 (Nat.unpair p).2
      bddExNat (fun i => seqGet (Nat.unpair p).1 i ==
        Nat.pair (seqSet (Nat.unpair gk).1 (fv (Nat.unpair gk).2) m)
          (ff (Nat.unpair gk).2)) (Nat.unpair p).2) :=
    recPredIn_exSeqEq (recIn_comp hs (recIn_fst A)) (recIn_comp hk (recIn_fst A))
      (recIn_pair (recIn_seqSet (recIn_comp henv (recIn_fst A))
        (recIn_comp hv (recIn_comp hc (recIn_fst A))) (recIn_snd A))
        (recIn_comp hf (recIn_comp hc (recIn_fst A))))
  have hbound := recIn_comp₂ (crec_evalTermC A) henv (recIn_comp ht hc)
  have hpre := recPredIn_and (recPredIn_comp (hhd A) hc)
    (recPredIn_comp (crec_isFormC A) (recIn_comp hf hc))
  cases isAll
  · exact recPredIn_and hpre (recPredIn_bddEx hbody hbound)
  · exact recPredIn_and hpre (recPredIn_bddAll hbody hbound)

private lemma recPredIn_unbQBranch {A : Set ℕ} (qc : ℕ → ℕ → ℕ) (fv fb : ℕ → ℕ)
    (hqc : ∀ {f1 f2}, RecIn A f1 → RecIn A f2 → RecIn A (fun x => qc (f1 x) (f2 x)))
    (hv : RecIn A fv) (hb : RecIn A fb) :
    RecPredIn A (fun p =>
      let get := seqGet (Nat.unpair p).1; let k := (Nat.unpair p).2
      let env := (Nat.unpair (get k)).1; let c := (Nat.unpair (get k)).2
      (qc (fv c) (fb c) == c) && isFormC (fb c) &&
        bddExNat (fun i =>
          ((Nat.unpair (get i)).2 == fb c) &&
          eqExceptC env (Nat.unpair (get i)).1 (fv c) (fb c + 1)) k) := by
  have hs := recIn_fst A; have hk := recIn_snd A
  have hgk := recIn_seqGet hs hk
  have henv := recIn_comp (recIn_fst A) hgk
  have hc := recIn_comp (recIn_snd A) hgk
  have hvc := recIn_comp hv hc; have hbc := recIn_comp hb hc
  have hgi := recIn_seqGet (recIn_comp hs (recIn_fst A)) (recIn_snd A)
  have qvc : RecIn A (fun z =>
      fv (Nat.unpair (seqGet (Nat.unpair (Nat.unpair z).1).1 (Nat.unpair (Nat.unpair z).1).2)).2) :=
    recIn_comp hv (recIn_comp hc (recIn_fst A))
  have qbc : RecIn A (fun z =>
      fb (Nat.unpair (seqGet (Nat.unpair (Nat.unpair z).1).1 (Nat.unpair (Nat.unpair z).1).2)).2) :=
    recIn_comp hb (recIn_comp hc (recIn_fst A))
  have hbody : RecPredIn A (fun z =>
      let p := (Nat.unpair z).1; let i := (Nat.unpair z).2
      let gk := seqGet (Nat.unpair p).1 (Nat.unpair p).2
      let gi := seqGet (Nat.unpair p).1 i
      ((Nat.unpair gi).2 == fb (Nat.unpair gk).2) &&
      eqExceptC (Nat.unpair gk).1 (Nat.unpair gi).1
        (fv (Nat.unpair gk).2) (fb (Nat.unpair gk).2 + 1)) :=
    recPredIn_and (recPredIn_eq (recIn_comp (recIn_snd A) hgi) qbc)
      (recPredIn_eqExceptC (recIn_comp henv (recIn_fst A)) (recIn_comp (recIn_fst A) hgi)
        qvc (recIn_prim₂ Primrec.nat_add qbc (recIn_const A 1)))
  exact recPredIn_and (recPredIn_and (recPredIn_eq (hqc hvc hbc) hc)
    (recPredIn_comp (crec_isFormC A) hbc)) (recPredIn_bddEx hbody hk)

private lemma recPredIn_binBranch {A : Set ℕ} (isConj : Bool)
    (bc : ℕ → ℕ → ℕ) (fl fr : ℕ → ℕ)
    (hbc : ∀ {f1 f2}, RecIn A f1 → RecIn A f2 → RecIn A (fun x => bc (f1 x) (f2 x)))
    (hl : RecIn A fl) (hr : RecIn A fr) :
    RecPredIn A (fun p =>
      let get := seqGet (Nat.unpair p).1; let k := (Nat.unpair p).2
      let env := (Nat.unpair (get k)).1; let c := (Nat.unpair (get k)).2
      let hasL := bddExNat (fun i => get i == Nat.pair env (fl c)) k
      let hasR := bddExNat (fun i => get i == Nat.pair env (fr c)) k
      if isConj then (bc (fl c) (fr c) == c) && hasL && hasR
      else (bc (fl c) (fr c) == c) && isFormC (fl c) && isFormC (fr c) && (hasL || hasR)) := by
  have hs := recIn_fst A; have hk := recIn_snd A
  have hgk := recIn_seqGet hs hk
  have henv := recIn_comp (recIn_fst A) hgk
  have hc := recIn_comp (recIn_snd A) hgk
  have hlc := recIn_comp hl hc; have hrc := recIn_comp hr hc
  have hasL := recPredIn_exSeqEq hs hk (recIn_pair henv hlc)
  have hasR := recPredIn_exSeqEq hs hk (recIn_pair henv hrc)
  have heq := recPredIn_eq (hbc hlc hrc) hc
  cases isConj
  · exact recPredIn_and (recPredIn_and (recPredIn_and heq
      (recPredIn_comp (crec_isFormC A) hlc)) (recPredIn_comp (crec_isFormC A) hrc))
      (recPredIn_or hasL hasR)
  · exact recPredIn_and (recPredIn_and heq hasL) hasR

private noncomputable def sigStep (n : ℕ) (dp : ℕ → ℕ → Bool) (get : ℕ → ℕ) (k : ℕ) : Bool :=
  let env := (Nat.unpair (get k)).1; let c := (Nat.unpair (get k)).2
  let has := fun e' c' => bddExNat (fun i => get i == Nat.pair e' c') k
  (isPiC n c && dp env c) ||
  ((andC (andL c) (andR c) == c) && has env (andL c) && has env (andR c)) ||
  ((orC (orL c) (orR c) == c) && isFormC (orL c) && isFormC (orR c) &&
    (has env (orL c) || has env (orR c))) ||
  (bddAllHeadC c && isFormC (baF c) &&
    bddAllNat (fun m => has (seqSet env (baV c) m) (baF c)) (evalTermC env (baT c))) ||
  (bddExHeadC c && isFormC (beF c) &&
    bddExNat (fun m => has (seqSet env (beV c) m) (beF c)) (evalTermC env (beT c))) ||
  ((exC (exV c) (exB c) == c) && isFormC (exB c) &&
    bddExNat (fun i =>
      ((Nat.unpair (get i)).2 == exB c) &&
      eqExceptC env (Nat.unpair (get i)).1 (exV c) (exB c + 1)) k)

private lemma sigStep_mono (n : ℕ) (dp : ℕ → ℕ → Bool) : StepMono (sigStep n dp) := by
  intro g1 g2 d k h hv
  have hex : ∀ x : ℕ, bddExNat (fun i => g1 i == x) k = true →
      bddExNat (fun i => g2 i == x) (d + k) = true := fun x hp => by
    rcases (bddExNat_iff _ _).mp hp with ⟨i, hi, hpi⟩
    exact (bddExNat_iff _ _).mpr ⟨d + i, by omega, by rwa [h i (le_of_lt hi)]⟩
  have hexP : ∀ p : ℕ → Bool, bddExNat (fun i => p (g1 i)) k = true →
      bddExNat (fun i => p (g2 i)) (d + k) = true := fun p hp => by
    rcases (bddExNat_iff _ _).mp hp with ⟨i, hi, hpi⟩
    exact (bddExNat_iff _ _).mpr ⟨d + i, by omega, by rwa [h i (le_of_lt hi)]⟩
  unfold sigStep at hv ⊢; rw [h k le_rfl]; dsimp only at hv ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, bddAllNat_iff] at hv ⊢
  rcases hv with (((((h0 | ⟨⟨hc, ha⟩, hb⟩) | ⟨hc, ha | hb⟩) | ⟨hc, ha⟩) | ⟨hc, he⟩) | ⟨hc, he⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hc, hex _ ha⟩, hex _ hb⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hc, Or.inl (hex _ ha)⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hc, Or.inr (hex _ hb)⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨hc, fun m hm => hex _ (ha m hm)⟩))
  · rcases (bddExNat_iff _ _).mp he with ⟨m, hm, hme⟩
    exact Or.inl (Or.inr ⟨hc, (bddExNat_iff _ _).mpr ⟨m, hm, hex _ hme⟩⟩)
  · exact Or.inr ⟨hc, hexP (fun z =>
      ((Nat.unpair z).2 == exB (Nat.unpair (g1 k)).2) &&
      eqExceptC (Nat.unpair (g1 k)).1 (Nat.unpair z).1
        (exV (Nat.unpair (g1 k)).2) (exB (Nat.unpair (g1 k)).2 + 1)) he⟩

private lemma recPredIn_sigStep {n : ℕ} {A : Set ℕ} {dp : ℕ → ℕ → Bool}
    (hdp : RecPredIn A (fun p => dp (Nat.unpair p).1 (Nat.unpair p).2)) :
    RecPredIn A (fun p => sigStep n dp (seqGet (Nat.unpair p).1) (Nat.unpair p).2) := by
  have hgk := recIn_seqGet (recIn_fst A) (recIn_snd A)
  have henv := recIn_comp (recIn_fst A) hgk
  have hc := recIn_comp (recIn_snd A) hgk
  have b0 := recPredIn_and (recPredIn_comp ((crec_isSigma_isPi n).2 A) hc)
    (recPredIn_comp₂ hdp henv hc)
  have b1 := recPredIn_binBranch true andC andL andR (fun h1 h2 => rAnd h1 h2)
    (rL (rL (recIn_id A))) (rL (rR (rL (recIn_id A))))
  have b2 := recPredIn_binBranch false orC orL orR (fun h1 h2 => rOr h1 h2)
    (rL (rL (recIn_id A))) (rR (recIn_id A))
  have b3 := recPredIn_bddQBranch true bddAllHeadC crec_bddAllHeadC baV baT baF
    (rBaV (recIn_id A)) (rBaT (recIn_id A)) (rBaF (recIn_id A))
  have b4 := recPredIn_bddQBranch false bddExHeadC crec_bddExHeadC beV beT beF
    (rBeV (recIn_id A)) (rBeT (recIn_id A)) (rBeF (recIn_id A))
  have b5 := recPredIn_unbQBranch exC exV exB (fun h1 h2 => rEx h1 h2)
    (rL (rL (recIn_id A))) (rL (rR (rL (recIn_id A))))
  exact recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or b0 b1) b2) b3) b4) b5

private lemma eqExceptC_sat {e1 e2 v : ℕ} {α : Formula}
    (heq : eqExceptC e1 e2 v (encodeForm α + 1) = true) :
    StdSat (Function.update (seqGet e1) v (seqGet e2 v)) α ↔ StdSat (seqGet e2) α := by
  refine stdSat_congr α fun r hr => ?_
  by_cases hrv : r = v
  · subst hrv; simp
  · rw [Function.update_of_ne hrv]
    have hlt : r < encodeForm α + 1 := Nat.lt_succ_of_le (hasFree_le_encodeForm r α hr)
    have hb := (bddAllNat_iff _ _).mp heq r hlt
    simpa [hrv] using hb

private lemma eqExceptC_seqSet (env v m bound : ℕ) :
    eqExceptC env (seqSet env v m) v bound = true := by
  rw [eqExceptC, bddAllNat_iff]; intro r _
  by_cases hrv : r = v
  · simp [hrv]
  · simp [hrv, seqGet_seqSet]

private lemma sigTrace_iff {n : ℕ} {dp : ℕ → ℕ → Bool}
    (hdp : ∀ env φ, IsPi n φ → (dp env (encodeForm φ) = true ↔ StdSat (seqGet env) φ))
    (env : ℕ) (φ : Formula) (hs : IsSigma (n + 1) φ) :
    (∃ w, runTrace (sigStep n dp) w (Nat.pair env (encodeForm φ)) = true) ↔
      StdSat (seqGet env) φ := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [runTrace, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff, beq_iff_eq] at hw
    set get := seqGet (Nat.unpair w).1; set len := (Nat.unpair w).2
    suffices ∀ k < len, ∃ ψ : Formula,
        encodeForm ψ = (Nat.unpair (get k)).2 ∧ StdSat (seqGet (Nat.unpair (get k)).1) ψ by
      rcases hw.2 with ⟨k0, hk0, hgk0⟩
      obtain ⟨ψ, hψ, hsat⟩ := this k0 hk0
      rw [hgk0, Nat.unpair_pair] at hψ hsat
      rwa [encodeForm_injective hψ] at hsat
    intro k hk; induction k using Nat.strong_induction_on with
    | h k ih =>
      have hv := hw.1 k hk; unfold sigStep at hv; dsimp only at hv
      set e := (Nat.unpair (get k)).1; set c := (Nat.unpair (get k)).2
      have getH : ∀ e' c', bddExNat (fun i => get i == Nat.pair e' c') k = true →
          ∃ ψ, encodeForm ψ = c' ∧ StdSat (seqGet e') ψ := fun e' c' hx => by
        rcases (bddExNat_iff _ _).mp hx with ⟨i, hi, hgi⟩
        obtain ⟨ψ, h1, h2⟩ := ih i hi (lt_trans hi hk)
        rw [beq_iff_eq.mp hgi, Nat.unpair_pair] at h1 h2; exact ⟨ψ, h1, h2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isPiC_iff, isFormC_iff,
        bddAllHeadC_spec, bddExHeadC_spec, bddAllNat_iff] at hv
      rcases hv with (((((⟨⟨ψ, hψ, hp⟩, hd⟩ | ⟨⟨hc, ha⟩, hb⟩) |
          ⟨⟨⟨hc, ⟨a, ha'⟩⟩, ⟨b, hb'⟩⟩, ha | hb⟩) |
          ⟨⟨⟨t, ht, hc, h1, h2, h3⟩, ⟨α, hα⟩⟩, hall⟩) |
          ⟨⟨⟨t, ht, hc, h1, h2, h3⟩, ⟨α, hα⟩⟩, hex⟩) |
          ⟨⟨hc, ⟨α, hα⟩⟩, hex⟩)
      · rw [← hψ, hdp e ψ hp] at hd; exact ⟨ψ, hψ, hd⟩
      · obtain ⟨a, ha', sa⟩ := getH _ _ ha; obtain ⟨b, hb', sb⟩ := getH _ _ hb
        exact ⟨Formula.and a b, by rw [encodeForm_derived.2.2.1, ha', hb', hc],
          (stdSat_and _ a b).mpr ⟨sa, sb⟩⟩
      · obtain ⟨a0, ha0, sa⟩ := getH _ _ ha
        rw [encodeForm_injective (ha0.trans ha'.symm)] at sa
        exact ⟨Formula.or a b, by rw [encodeForm_derived.2.1, ha', hb', hc],
          (stdSat_or _ a b).mpr (Or.inl sa)⟩
      · obtain ⟨b0, hb0, sb⟩ := getH _ _ hb
        rw [encodeForm_injective (hb0.trans hb'.symm)] at sb
        exact ⟨Formula.or a b, by rw [encodeForm_derived.2.1, ha', hb', hc],
          (stdSat_or _ a b).mpr (Or.inr sb)⟩
      · refine ⟨Formula.bddAll (baV c) t (baW c) α,
          by rw [encodeForm_derived.2.2.2.2.1, ht, hα, hc],
          (stdSat_bddAll _ _ _ _ _ h1 h2 h3).mpr fun m hm => ?_⟩
        rw [← evalTermC_encode, ht] at hm
        obtain ⟨α0, hα0, sα⟩ := getH _ _ (hall m hm)
        rw [encodeForm_injective (hα0.trans hα.symm), seqGet_seqSet] at sα; exact sα
      · rcases (bddExNat_iff _ _).mp hex with ⟨m, hm, hme⟩
        rw [← ht, evalTermC_encode] at hm
        obtain ⟨α0, hα0, sα⟩ := getH _ _ hme
        rw [encodeForm_injective (hα0.trans hα.symm), seqGet_seqSet] at sα
        exact ⟨Formula.bddEx (beV c) t (beW c) α,
          by rw [encodeForm_derived.2.2.2.2.2, ht, hα, hc],
          (stdSat_bddEx _ _ _ _ _ h1 h2 h3).mpr ⟨m, hm, sα⟩⟩
      · rcases (bddExNat_iff _ _).mp hex with ⟨i, hi, hbi⟩
        rcases Bool.and_eq_true_iff.mp hbi with ⟨hci, heq⟩
        obtain ⟨α0, hα0, sα⟩ := ih i hi (lt_trans hi hk)
        have hαeq : α0 = α := encodeForm_injective (hα0.trans ((beq_iff_eq.mp hci).trans hα.symm))
        rw [hαeq] at sα; rw [← hα] at heq
        exact ⟨Formula.ex (exV c) α, by rw [encodeForm_derived.2.2.2.1, hα, hc],
          (stdSat_ex _ _ α).mpr ⟨_, (eqExceptC_sat heq).mpr sα⟩⟩
  · intro hsat
    have mono := sigStep_mono n dp
    have memEx : ∀ {tr : List ℕ} {x ent : ℕ}, x ∈ tr →
        bddExNat (fun i => (tr ++ [ent]).getD i 0 == x) tr.length = true := fun hx => by
      obtain ⟨i, hi, he⟩ := mem_getD_snoc _ hx
      exact (bddExNat_iff _ _).mpr ⟨i, hi, beq_iff_eq.mpr he⟩
    have isF : ∀ ψ : Formula, isFormC (encodeForm ψ) = true := fun ψ => (isFormC_iff _).mpr ⟨ψ, rfl⟩
    suffices ∀ (k : ℕ) (ψ : Formula), encodeForm ψ = k → IsSigma (n + 1) ψ →
        ∀ e : ℕ, StdSat (seqGet e) ψ →
        ∃ tr : List ℕ, Nat.pair e (encodeForm ψ) ∈ tr ∧ TraceOk (sigStep n dp) tr by
      obtain ⟨tr, hm, hok⟩ := this _ φ rfl hs env hsat
      exact runTrace_of_list mono hm hok
    intro k; induction k using Nat.strong_induction_on with
    | h k ihk =>
    intro ψ hk hψ; subst hk
    cases hψ with
    | ofPi hp =>
        intro e hsat'
        let ent := Nat.pair e (encodeForm ψ)
        refine ⟨[ent], List.mem_singleton_self _, traceOk_snoc (tr := []) mono ent
          (fun _ h => by simp at h) ?_⟩
        unfold sigStep; dsimp only; rw [getD_snoc_self [] ent]
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true, Bool.and_eq_true]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨(isPiC_iff n _).mpr ⟨ψ, rfl, hp⟩, (hdp e ψ hp).mpr hsat'⟩))))
    | @and _ a b ha hb =>
        intro e hsat'
        rcases (stdSat_and _ a b).mp hsat' with ⟨sa, sb⟩
        obtain ⟨tr1, m1, ok1⟩ := ihk _ (andC_lt_left _ _) a rfl ha e sa
        obtain ⟨tr2, m2, ok2⟩ := ihk _ (andC_lt_right _ _) b rfl hb e sb
        let ent := Nat.pair e (encodeForm (Formula.and a b))
        refine ⟨(tr1 ++ tr2) ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent (traceOk_append mono ok1 ok2) ?_⟩
        unfold sigStep; dsimp only; rw [getD_snoc_self]
        have d := destruct_derived.2.1 (encodeForm a) (encodeForm b)
        simp only [ent, Nat.unpair_pair, encodeForm_derived.2.2.1, d.1, d.2,
          Bool.or_eq_true, Bool.and_eq_true, beq_self_eq_true, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨memEx (List.mem_append_left tr2 m1), memEx (List.mem_append_right tr1 m2)⟩))))
    | @or _ a b ha hb =>
        intro e hsat'
        let ent := Nat.pair e (encodeForm (Formula.or a b))
        have d := destruct_derived.1 (encodeForm a) (encodeForm b)
        rcases (stdSat_or _ a b).mp hsat' with sa | sb
        · obtain ⟨tr, m1, ok1⟩ := ihk _ (orC_lt_left _ _) a rfl ha e sa
          refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
            traceOk_snoc mono ent ok1 ?_⟩
          unfold sigStep; dsimp only; rw [getD_snoc_self]
          simp only [ent, Nat.unpair_pair, encodeForm_derived.2.1, d.1, d.2, isF a, isF b,
            Bool.or_eq_true, Bool.and_eq_true, beq_self_eq_true, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (memEx m1)))))
        · obtain ⟨tr, m2, ok2⟩ := ihk _ (orC_lt_right _ _) b rfl hb e sb
          refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
            traceOk_snoc mono ent ok2 ?_⟩
          unfold sigStep; dsimp only; rw [getD_snoc_self]
          simp only [ent, Nat.unpair_pair, encodeForm_derived.2.1, d.1, d.2, isF a, isF b,
            Bool.or_eq_true, Bool.and_eq_true, beq_self_eq_true, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (memEx m2)))))
    | @bddAll _ v t w α h1 h2 h3 hα =>
        intro e hsat'
        have hall := (stdSat_bddAll _ _ _ _ _ h1 h2 h3).mp hsat'
        obtain ⟨tr, hm, ok⟩ := traceOk_collect (B := t.eval (seqGet e)) mono
          (f := fun r => Nat.pair (seqSet e v r) (encodeForm α)) fun r hr =>
            ihk _ (bddAllC_lt v (encodeTerm t) w (encodeForm α)) α rfl hα (seqSet e v r)
              (by rw [seqGet_seqSet]; exact hall r hr)
        let ent := Nat.pair e (encodeForm (Formula.bddAll v t w α))
        refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent ok ?_⟩
        unfold sigStep; dsimp only; rw [getD_snoc_self]
        have d := bddAll_parts v t w α
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true]; left; left; right
        rw [bddAllHeadC_mk α h1 h2 h3,
          d.1, d.2.1, d.2.2.2, isF α, evalTermC_encode]
        simpa [bddAllNat_iff] using fun r hr => memEx (hm r hr)
    | @bddEx _ v t w α h1 h2 h3 hα =>
        intro e hsat'
        rcases (stdSat_bddEx _ _ _ _ _ h1 h2 h3).mp hsat' with ⟨r, hr, hsr⟩
        obtain ⟨tr, hm, ok⟩ := ihk _ (bddExC_lt v (encodeTerm t) w (encodeForm α))
              α rfl hα (seqSet e v r)
          (by rwa [seqGet_seqSet])
        let ent := Nat.pair e (encodeForm (Formula.bddEx v t w α))
        refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent ok ?_⟩
        unfold sigStep; dsimp only; rw [getD_snoc_self]
        have d := bddEx_parts v t w α
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true]; left; right
        rw [bddExHeadC_mk α h1 h2 h3,
          d.1, d.2.1, d.2.2.2, isF α, evalTermC_encode]
        simpa using (bddExNat_iff _ _).mpr ⟨r, hr, memEx hm⟩
    | @ex _ v α hα =>
        intro e hsat'
        rcases (stdSat_ex _ v α).mp hsat' with ⟨r, hsr⟩
        obtain ⟨tr, hm, ok⟩ := ihk _ (exC_lt _ _) α rfl hα (seqSet e v r)
          (by rwa [seqGet_seqSet])
        let ent := Nat.pair e (encodeForm (Formula.ex v α))
        refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent ok ?_⟩
        unfold sigStep; dsimp only; rw [getD_snoc_self]
        have d := destruct_derived.2.2.1 v (encodeForm α)
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true]; right
        simp only [Bool.and_eq_true, encodeForm_derived.2.2.2.1, d.1, d.2, isF α,
          beq_self_eq_true, true_and]
        obtain ⟨i, hi, hgi⟩ := mem_getD_snoc ent hm
        have hgi' : (tr ++ [Nat.pair e (exC v (encodeForm α))]).getD i 0 =
            Nat.pair (seqSet e v r) (encodeForm α) := by
          simpa only [ent, encodeForm_derived.2.2.2.1] using hgi
        refine (bddExNat_iff _ _).mpr ⟨i, hi, ?_⟩
        rw [hgi', Nat.unpair_pair]
        simp [eqExceptC_seqSet]

private noncomputable def notPiStep (n : ℕ) (ds : ℕ → ℕ → Bool) (get : ℕ → ℕ) (k : ℕ) : Bool :=
  let env := (Nat.unpair (get k)).1; let c := (Nat.unpair (get k)).2
  let has := fun e' c' => bddExNat (fun i => get i == Nat.pair e' c') k
  (isSigmaC n c && !(ds env c)) ||
  ((andC (andL c) (andR c) == c) && isFormC (andL c) && isFormC (andR c) &&
    (has env (andL c) || has env (andR c))) ||
  ((orC (orL c) (orR c) == c) && has env (orL c) && has env (orR c)) ||
  (bddAllHeadC c && isFormC (baF c) &&
    bddExNat (fun m => has (seqSet env (baV c) m) (baF c)) (evalTermC env (baT c))) ||
  (bddExHeadC c && isFormC (beF c) &&
    bddAllNat (fun m => has (seqSet env (beV c) m) (beF c)) (evalTermC env (beT c))) ||
  ((allC (cL c) (cR c) == c) && isFormC (cR c) &&
    bddExNat (fun i =>
      ((Nat.unpair (get i)).2 == cR c) &&
      eqExceptC env (Nat.unpair (get i)).1 (cL c) (cR c + 1)) k)

private lemma notPiStep_mono (n : ℕ) (ds : ℕ → ℕ → Bool) : StepMono (notPiStep n ds) := by
  intro g1 g2 d k h hv
  have hex : ∀ x : ℕ, bddExNat (fun i => g1 i == x) k = true →
      bddExNat (fun i => g2 i == x) (d + k) = true := fun x hp => by
    rcases (bddExNat_iff _ _).mp hp with ⟨i, hi, hpi⟩
    exact (bddExNat_iff _ _).mpr ⟨d + i, by omega, by rwa [h i (le_of_lt hi)]⟩
  have hexP : ∀ p : ℕ → Bool, bddExNat (fun i => p (g1 i)) k = true →
      bddExNat (fun i => p (g2 i)) (d + k) = true := fun p hp => by
    rcases (bddExNat_iff _ _).mp hp with ⟨i, hi, hpi⟩
    exact (bddExNat_iff _ _).mpr ⟨d + i, by omega, by rwa [h i (le_of_lt hi)]⟩
  unfold notPiStep at hv ⊢; rw [h k le_rfl]; dsimp only at hv ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, bddAllNat_iff] at hv ⊢
  rcases hv with (((((h0 | ⟨hc, ha | hb⟩) | ⟨⟨hc, ha⟩, hb⟩) | ⟨hc, he⟩) | ⟨hc, ha⟩) | ⟨hc, he⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hc, Or.inl (hex _ ha)⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hc, Or.inr (hex _ hb)⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hc, hex _ ha⟩, hex _ hb⟩)))
  · rcases (bddExNat_iff _ _).mp he with ⟨m, hm, hme⟩
    exact Or.inl (Or.inl (Or.inr ⟨hc, (bddExNat_iff _ _).mpr ⟨m, hm, hex _ hme⟩⟩))
  · exact Or.inl (Or.inr ⟨hc, fun m hm => hex _ (ha m hm)⟩)
  · exact Or.inr ⟨hc, hexP (fun z =>
      ((Nat.unpair z).2 == cR (Nat.unpair (g1 k)).2) &&
      eqExceptC (Nat.unpair (g1 k)).1 (Nat.unpair z).1
        (cL (Nat.unpair (g1 k)).2) (cR (Nat.unpair (g1 k)).2 + 1)) he⟩

private lemma recPredIn_notPiStep {n : ℕ} {A : Set ℕ} {ds : ℕ → ℕ → Bool}
    (hds : RecPredIn A (fun p => ds (Nat.unpair p).1 (Nat.unpair p).2)) :
    RecPredIn A (fun p => notPiStep n ds (seqGet (Nat.unpair p).1) (Nat.unpair p).2) := by
  have hgk := recIn_seqGet (recIn_fst A) (recIn_snd A)
  have henv := recIn_comp (recIn_fst A) hgk
  have hc := recIn_comp (recIn_snd A) hgk
  have b0 := recPredIn_and (recPredIn_comp ((crec_isSigma_isPi n).1 A) hc)
    (recPredIn_not (recPredIn_comp₂ hds henv hc))
  have b1 := recPredIn_binBranch false andC andL andR (fun h1 h2 => rAnd h1 h2)
    (rL (rL (recIn_id A))) (rL (rR (rL (recIn_id A))))
  have b2 := recPredIn_binBranch true orC orL orR (fun h1 h2 => rOr h1 h2)
    (rL (rL (recIn_id A))) (rR (recIn_id A))
  have b3 := recPredIn_bddQBranch false bddAllHeadC crec_bddAllHeadC baV baT baF
    (rBaV (recIn_id A)) (rBaT (recIn_id A)) (rBaF (recIn_id A))
  have b4 := recPredIn_bddQBranch true bddExHeadC crec_bddExHeadC beV beT beF
    (rBeV (recIn_id A)) (rBeT (recIn_id A)) (rBeF (recIn_id A))
  have b5 := recPredIn_unbQBranch allC cL cR (fun h1 h2 => rAll h1 h2)
    (rL (recIn_id A)) (rR (recIn_id A))
  exact recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or (recPredIn_or b0 b1) b2) b3) b4) b5

private lemma notPiTrace_iff {n : ℕ} {ds : ℕ → ℕ → Bool}
    (hds : ∀ env φ, IsSigma n φ → (ds env (encodeForm φ) = true ↔ StdSat (seqGet env) φ))
    (env : ℕ) (φ : Formula) (hp : IsPi (n + 1) φ) :
    (∃ w, runTrace (notPiStep n ds) w (Nat.pair env (encodeForm φ)) = true) ↔
      ¬ StdSat (seqGet env) φ := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [runTrace, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff, beq_iff_eq] at hw
    set get := seqGet (Nat.unpair w).1; set len := (Nat.unpair w).2
    suffices ∀ k < len, ∃ ψ : Formula,
        encodeForm ψ = (Nat.unpair (get k)).2 ∧ ¬ StdSat (seqGet (Nat.unpair (get k)).1) ψ by
      rcases hw.2 with ⟨k0, hk0, hgk0⟩
      obtain ⟨ψ, hψ, hns⟩ := this k0 hk0
      rw [hgk0, Nat.unpair_pair] at hψ hns
      rwa [encodeForm_injective hψ] at hns
    intro k hk; induction k using Nat.strong_induction_on with
    | h k ih =>
      have hv := hw.1 k hk; unfold notPiStep at hv; dsimp only at hv
      set e := (Nat.unpair (get k)).1; set c := (Nat.unpair (get k)).2
      have getH : ∀ e' c', bddExNat (fun i => get i == Nat.pair e' c') k = true →
          ∃ ψ, encodeForm ψ = c' ∧ ¬ StdSat (seqGet e') ψ := fun e' c' hx => by
        rcases (bddExNat_iff _ _).mp hx with ⟨i, hi, hgi⟩
        obtain ⟨ψ, h1, h2⟩ := ih i hi (lt_trans hi hk)
        rw [beq_iff_eq.mp hgi, Nat.unpair_pair] at h1 h2; exact ⟨ψ, h1, h2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
        isSigmaC_iff, isFormC_iff, bddAllHeadC_spec, bddExHeadC_spec, bddAllNat_iff] at hv
      rcases hv with (((((⟨⟨ψ, hψ, hs⟩, hd⟩ |
          ⟨⟨⟨hc, ⟨a, ha'⟩⟩, ⟨b, hb'⟩⟩, ha | hb⟩) | ⟨⟨hc, ha⟩, hb⟩) |
          ⟨⟨⟨t, ht, hc, h1, h2, h3⟩, ⟨α, hα⟩⟩, hex⟩) |
          ⟨⟨⟨t, ht, hc, h1, h2, h3⟩, ⟨α, hα⟩⟩, hall⟩) |
          ⟨⟨hc, ⟨α, hα⟩⟩, hex⟩)
      · exact ⟨ψ, hψ, fun hsat => by rw [← hψ, (hds e ψ hs).mpr hsat] at hd; cases hd⟩
      · obtain ⟨a0, ha0, na⟩ := getH _ _ ha
        rw [encodeForm_injective (ha0.trans ha'.symm)] at na
        exact ⟨Formula.and a b, by rw [encodeForm_derived.2.2.1, ha', hb', hc],
          fun h => na ((stdSat_and _ a b).mp h).1⟩
      · obtain ⟨b0, hb0, nb⟩ := getH _ _ hb
        rw [encodeForm_injective (hb0.trans hb'.symm)] at nb
        exact ⟨Formula.and a b, by rw [encodeForm_derived.2.2.1, ha', hb', hc],
          fun h => nb ((stdSat_and _ a b).mp h).2⟩
      · obtain ⟨a, ha', na⟩ := getH _ _ ha; obtain ⟨b, hb', nb⟩ := getH _ _ hb
        exact ⟨Formula.or a b, by rw [encodeForm_derived.2.1, ha', hb', hc],
          fun h => ((stdSat_or _ a b).mp h).elim na nb⟩
      · rcases (bddExNat_iff _ _).mp hex with ⟨m, hm, hme⟩
        rw [← ht, evalTermC_encode] at hm
        obtain ⟨α0, hα0, nα⟩ := getH _ _ hme
        rw [encodeForm_injective (hα0.trans hα.symm), seqGet_seqSet] at nα
        exact ⟨Formula.bddAll (baV c) t (baW c) α,
          by rw [encodeForm_derived.2.2.2.2.1, ht, hα, hc],
          fun h => nα ((stdSat_bddAll _ _ _ _ _ h1 h2 h3).mp h m hm)⟩
      · refine ⟨Formula.bddEx (beV c) t (beW c) α,
          by rw [encodeForm_derived.2.2.2.2.2, ht, hα, hc], fun h => ?_⟩
        rcases (stdSat_bddEx _ _ _ _ _ h1 h2 h3).mp h with ⟨m, hm, hsm⟩
        rw [← evalTermC_encode, ht] at hm
        obtain ⟨α0, hα0, nα⟩ := getH _ _ (hall m hm)
        rw [encodeForm_injective (hα0.trans hα.symm), seqGet_seqSet] at nα
        exact nα hsm
      · rcases (bddExNat_iff _ _).mp hex with ⟨i, hi, hbi⟩
        rcases Bool.and_eq_true_iff.mp hbi with ⟨hci, heq⟩
        obtain ⟨α0, hα0, nα⟩ := ih i hi (lt_trans hi hk)
        have hαeq : α0 = α := encodeForm_injective (hα0.trans ((beq_iff_eq.mp hci).trans hα.symm))
        rw [hαeq] at nα; rw [← hα] at heq
        exact ⟨Formula.all (cL c) α, (show encodeForm _ = allC _ _ from rfl).trans (by rw [hα, hc]),
          fun h => nα ((eqExceptC_sat heq).mp (h _))⟩
  · intro hns
    have mono := notPiStep_mono n ds
    have memEx : ∀ {tr : List ℕ} {x ent : ℕ}, x ∈ tr →
        bddExNat (fun i => (tr ++ [ent]).getD i 0 == x) tr.length = true := fun hx => by
      obtain ⟨i, hi, he⟩ := mem_getD_snoc _ hx
      exact (bddExNat_iff _ _).mpr ⟨i, hi, beq_iff_eq.mpr he⟩
    have isF : ∀ ψ : Formula, isFormC (encodeForm ψ) = true := fun ψ => (isFormC_iff _).mpr ⟨ψ, rfl⟩
    suffices ∀ (k : ℕ) (ψ : Formula), encodeForm ψ = k → IsPi (n + 1) ψ →
        ∀ e : ℕ, ¬ StdSat (seqGet e) ψ →
        ∃ tr : List ℕ, Nat.pair e (encodeForm ψ) ∈ tr ∧ TraceOk (notPiStep n ds) tr by
      obtain ⟨tr, hm, hok⟩ := this _ φ rfl hp env hns
      exact runTrace_of_list mono hm hok
    intro k; induction k using Nat.strong_induction_on with
    | h k ihk =>
    intro ψ hk hψ; subst hk
    cases hψ with
    | ofSigma hs =>
        intro e hns'
        let ent := Nat.pair e (encodeForm ψ)
        refine ⟨[ent], List.mem_singleton_self _, traceOk_snoc (tr := []) mono ent
          (fun _ h => by simp at h) ?_⟩
        unfold notPiStep; dsimp only; rw [getD_snoc_self [] ent]
        have hfalse : ds e (encodeForm ψ) = false :=
          Bool.eq_false_iff.mpr fun ht => hns' ((hds e ψ hs).mp ht)
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          ⟨(isSigmaC_iff n _).mpr ⟨ψ, rfl, hs⟩, hfalse⟩))))
    | @and _ a b ha hb =>
        intro e hns'
        let ent := Nat.pair e (encodeForm (Formula.and a b))
        have d := destruct_derived.2.1 (encodeForm a) (encodeForm b)
        by_cases hsa : StdSat (seqGet e) a
        · have hnb : ¬ StdSat (seqGet e) b := fun hsb => hns' ((stdSat_and _ a b).mpr ⟨hsa, hsb⟩)
          obtain ⟨tr, m2, ok2⟩ := ihk _ (andC_lt_right _ _) b rfl hb e hnb
          refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
            traceOk_snoc mono ent ok2 ?_⟩
          unfold notPiStep; dsimp only; rw [getD_snoc_self]
          simp only [ent, Nat.unpair_pair, encodeForm_derived.2.2.1, d.1, d.2, isF a, isF b,
            Bool.or_eq_true, Bool.and_eq_true, beq_self_eq_true, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (memEx m2))))))
        · obtain ⟨tr, m1, ok1⟩ := ihk _ (andC_lt_left _ _) a rfl ha e hsa
          refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
            traceOk_snoc mono ent ok1 ?_⟩
          unfold notPiStep; dsimp only; rw [getD_snoc_self]
          simp only [ent, Nat.unpair_pair, encodeForm_derived.2.2.1, d.1, d.2, isF a, isF b,
            Bool.or_eq_true, Bool.and_eq_true, beq_self_eq_true, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (memEx m1))))))
    | @or _ a b ha hb =>
        intro e hns'
        have hna : ¬ StdSat (seqGet e) a := fun h => hns' ((stdSat_or _ a b).mpr (Or.inl h))
        have hnb : ¬ StdSat (seqGet e) b := fun h => hns' ((stdSat_or _ a b).mpr (Or.inr h))
        obtain ⟨tr1, m1, ok1⟩ := ihk _ (orC_lt_left _ _) a rfl ha e hna
        obtain ⟨tr2, m2, ok2⟩ := ihk _ (orC_lt_right _ _) b rfl hb e hnb
        let ent := Nat.pair e (encodeForm (Formula.or a b))
        refine ⟨(tr1 ++ tr2) ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent (traceOk_append mono ok1 ok2) ?_⟩
        unfold notPiStep; dsimp only; rw [getD_snoc_self]
        have d := destruct_derived.1 (encodeForm a) (encodeForm b)
        simp only [ent, Nat.unpair_pair, encodeForm_derived.2.1, d.1, d.2,
          Bool.or_eq_true, Bool.and_eq_true, beq_self_eq_true, true_and]
        exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨memEx (List.mem_append_left tr2 m1), memEx (List.mem_append_right tr1 m2)⟩)))
    | @bddAll _ v t w α h1 h2 h3 hα =>
        intro e hns'
        obtain ⟨r, hr, hnr⟩ : ∃ r < t.eval (seqGet e),
            ¬ StdSat (Function.update (seqGet e) v r) α := by
          by_contra hc
          exact hns' ((stdSat_bddAll _ _ _ _ _ h1 h2 h3).mpr fun r hr =>
            Classical.byContradiction fun hn => hc ⟨r, hr, hn⟩)
        obtain ⟨tr, hm, ok⟩ := ihk _ (bddAllC_lt v (encodeTerm t) w (encodeForm α))
              α rfl hα (seqSet e v r)
          (by rwa [seqGet_seqSet])
        let ent := Nat.pair e (encodeForm (Formula.bddAll v t w α))
        refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent ok ?_⟩
        unfold notPiStep; dsimp only; rw [getD_snoc_self]
        have d := bddAll_parts v t w α
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true]; left; left; right
        rw [bddAllHeadC_mk α h1 h2 h3,
          d.1, d.2.1, d.2.2.2, isF α, evalTermC_encode]
        simpa using (bddExNat_iff _ _).mpr ⟨r, hr, memEx hm⟩
    | @bddEx _ v t w α h1 h2 h3 hα =>
        intro e hns'
        obtain ⟨tr, hm, ok⟩ := traceOk_collect (B := t.eval (seqGet e)) mono
          (f := fun r => Nat.pair (seqSet e v r) (encodeForm α)) fun r hr =>
            ihk _ (bddExC_lt v (encodeTerm t) w (encodeForm α)) α rfl hα (seqSet e v r) fun h =>
              hns' ((stdSat_bddEx _ _ _ _ _ h1 h2 h3).mpr ⟨r, hr, by rwa [seqGet_seqSet] at h⟩)
        let ent := Nat.pair e (encodeForm (Formula.bddEx v t w α))
        refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent ok ?_⟩
        unfold notPiStep; dsimp only; rw [getD_snoc_self]
        have d := bddEx_parts v t w α
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true]; left; right
        rw [bddExHeadC_mk α h1 h2 h3,
          d.1, d.2.1, d.2.2.2, isF α, evalTermC_encode]
        simpa [bddAllNat_iff] using fun r hr => memEx (hm r hr)
    | @all _ v α hα =>
        intro e hns'
        obtain ⟨r, hnr⟩ : ∃ r, ¬ StdSat (Function.update (seqGet e) v r) α := by
          by_contra hc
          exact hns' fun r => Classical.byContradiction fun hn => hc ⟨r, hn⟩
        obtain ⟨tr, hm, ok⟩ :=
          ihk _ (lt_natPair_right_of_pos (by omega)) α rfl hα (seqSet e v r)
            (by rwa [seqGet_seqSet])
        let ent := Nat.pair e (encodeForm (Formula.all v α))
        refine ⟨tr ++ [ent], List.mem_append_right _ (List.mem_singleton_self _),
          traceOk_snoc mono ent ok ?_⟩
        unfold notPiStep; dsimp only; rw [getD_snoc_self]
        simp only [ent, Nat.unpair_pair, Bool.or_eq_true]; right
        simp only [Bool.and_eq_true, encodeForm, allC, cL, cR, Nat.unpair_pair,
          isF α, beq_self_eq_true, true_and]
        obtain ⟨i, hi, hgi⟩ := mem_getD_snoc ent hm
        have hgi' : (tr ++ [Nat.pair e (Nat.pair 3 (Nat.pair v (encodeForm α)))]).getD i 0 =
            Nat.pair (seqSet e v r) (encodeForm α) := hgi
        refine (bddExNat_iff _ _).mpr ⟨i, hi, ?_⟩
        rw [hgi', Nat.unpair_pair]
        simp [eqExceptC_seqSet]

private lemma post_upper_bound :
    ∀ n : ℕ,
      (∃ ds : ℕ → ℕ → Bool,
        RecPredIn (iterJump n) (fun p => ds (Nat.unpair p).1 (Nat.unpair p).2) ∧
        ∀ env φ, IsSigma n φ → (ds env (encodeForm φ) = true ↔ StdSat (seqGet env) φ)) ∧
      (∃ dp : ℕ → ℕ → Bool,
        RecPredIn (iterJump n) (fun p => dp (Nat.unpair p).1 (Nat.unpair p).2) ∧
        ∀ env φ, IsPi n φ → (dp env (encodeForm φ) = true ↔ StdSat (seqGet env) φ))
  | 0 => by
      obtain ⟨d, hd, hspec⟩ := exists_delta0_dec
      exact ⟨⟨d, hd, fun env φ hs => by cases hs with | zero h0 => exact hspec env φ h0⟩,
             ⟨d, hd, fun env φ hp => by cases hp with | zero h0 => exact hspec env φ h0⟩⟩
  | n + 1 => by
      rcases post_upper_bound n with ⟨⟨ds, hds, sspec⟩, ⟨dp, hdp, pspec⟩⟩
      have hrtS := recPredIn_runTrace (recPredIn_sigStep (n := n) hdp)
      have hswS : RecPredIn (iterJump n)
          (fun q => runTrace (sigStep n dp) (Nat.unpair q).2 (Nat.unpair q).1) :=
        recPredIn_comp₂ hrtS (recIn_snd _) (recIn_fst _)
      obtain ⟨ds1, hds1, hds1_iff⟩ :=
        recPredIn_jump_of_exists (p := fun x w => runTrace (sigStep n dp) w x) hswS
      have hrtP := recPredIn_runTrace (recPredIn_notPiStep (n := n) hds)
      have hswP : RecPredIn (iterJump n)
          (fun q => runTrace (notPiStep n ds) (Nat.unpair q).2 (Nat.unpair q).1) :=
        recPredIn_comp₂ hrtP (recIn_snd _) (recIn_fst _)
      obtain ⟨np1, hnp1, hnp1_iff⟩ :=
        recPredIn_jump_of_exists (p := fun x w => runTrace (notPiStep n ds) w x) hswP
      refine ⟨⟨fun e c => ds1 (Nat.pair e c),
        recPredIn_congr hds1 fun _ => by simp only [Nat.pair_unpair],
        fun e φ hs => (hds1_iff _).trans (sigTrace_iff pspec e φ hs)⟩,
        ⟨fun e c => !(np1 (Nat.pair e c)),
          recPredIn_congr (recPredIn_not hnp1) fun _ => by simp only [Nat.pair_unpair],
          fun e φ hp => by
            have := (hnp1_iff (Nat.pair e (encodeForm φ))).trans (notPiTrace_iff sspec e φ hp)
            cases h : np1 (Nat.pair e (encodeForm φ)) <;> simpa [h] using this⟩⟩

/-! `0^(4)`-decidability of provability from `Σ_4`-definable theories and the sub-`0^(5)`
partial function `witnessFn`. -/

private lemma mem_definedTheory_iff (v : ℕ) (σ φ : Formula) :
    φ ∈ definedTheory v σ ↔ StdSat (seqGet (seqSet 0 v (encodeForm φ))) σ := by
  change StdSat (fun _ => 0) (Formula.subst v (numeral (encodeForm φ)) σ) ↔ _
  rw [stdSat_subst σ (fun _ => 0) v (numeral (encodeForm φ)) (numeral_freeFor v _ σ),
    numeral_eval]
  exact stdSat_congr σ fun u _ => by
    rw [seqGet_seqSet]
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, seqGet_zero]

private noncomputable def prov4Wit (dp3 : ℕ → ℕ → Bool) (m c d : ℕ) : Bool :=
  let s := (Nat.unpair (Nat.unpair d).1).1
  let len := (Nat.unpair (Nat.unpair d).1).2
  let ws := (Nat.unpair d).2
  let v := findFreeC m
  bddAllNat (fun k =>
    let ck := seqGet s k
    isFormC ck &&
      (isLogAxC ck ||
       runTrace (sigStep 3 dp3) (seqGet ws k) (Nat.pair (seqSet 0 v ck) m) ||
       bddExNat (fun i =>
         bddExNat (fun j => seqGet s i == impC (seqGet s j) ck) k) k)) len &&
  bddExNat (fun k => seqGet s k == c) len

private lemma exists_proves4_dec :
    ∃ p4 : ℕ → ℕ → Bool,
      RecPredIn (iterJump 4) (fun q => p4 (Nat.unpair q).1 (Nat.unpair q).2) ∧
      ∀ (σ θ : Formula), IsSigma 4 σ →
        (p4 (encodeForm σ) (encodeForm θ) = true ↔
          Proves (definedTheory (findFreeC (encodeForm σ)) σ) θ) := by
  obtain ⟨dp3, hdp3, p3spec⟩ := (post_upper_bound 3).2
  let A := iterJump 3
  have hrt := recPredIn_runTrace (recPredIn_sigStep (n := 3) hdp3)
  have hwit : RecPredIn A (fun q =>
      prov4Wit dp3 (Nat.unpair (Nat.unpair q).1).1 (Nat.unpair (Nat.unpair q).1).2
        (Nat.unpair q).2) := by
    have hmc := recIn_fst A; have hd := recIn_snd A
    have hm := recIn_comp (recIn_fst A) hmc; have hc := recIn_comp (recIn_snd A) hmc
    have hs := recIn_comp (recIn_fst A) (recIn_comp (recIn_fst A) hd)
    have hlen := recIn_comp (recIn_snd A) (recIn_comp (recIn_fst A) hd)
    have hws := recIn_comp (recIn_snd A) hd
    have hv := recIn_comp (crec_findFreeC A) hm
    -- Body over `z = pair q k`:
    have zq := recIn_fst A; have zk := recIn_snd A
    have zs := recIn_comp hs zq
    have zck := recIn_seqGet zs zk
    have zax := recPredIn_comp₂ hrt (recIn_seqGet (recIn_comp hws zq) zk)
      (recIn_pair (recIn_seqSet (recIn_const A 0) (recIn_comp hv zq) zck)
        (recIn_comp hm zq))
    -- MP check over `u = pair z i`, `r = pair u j`:
    have rz := recIn_comp zq (recIn_fst A)
    have ri := recIn_comp zk (recIn_fst A)
    have rj := recIn_snd A
    have rmp := recPredIn_eq (recIn_seqGet (recIn_comp zs rz) ri)
      (rImp (recIn_seqGet (recIn_comp zs rz) rj) (recIn_comp zck rz))
    have rmp' : RecPredIn A (fun r =>
        let u := (Nat.unpair r).1; let j := (Nat.unpair r).2; let z := (Nat.unpair u).1
        let s0 := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair z).1).2).1).1
        seqGet s0 (Nat.unpair u).2 == impC (seqGet s0 j) (seqGet s0 (Nat.unpair z).2)) := rmp
    have ump : RecPredIn A (fun u =>
        let z := (Nat.unpair u).1; let i := (Nat.unpair u).2
        let s0 := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair z).1).2).1).1
        bddExNat (fun j => seqGet s0 i == impC (seqGet s0 j) (seqGet s0 (Nat.unpair z).2))
          (Nat.unpair z).2) :=
      recPredIn_bddEx (p := fun u j => let z := (Nat.unpair u).1
        let s0 := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair z).1).2).1).1
        seqGet s0 (Nat.unpair u).2 == impC (seqGet s0 j) (seqGet s0 (Nat.unpair z).2))
        rmp' (recIn_comp zk zq)
    have zmp : RecPredIn A (fun z =>
        let s0 := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair z).1).2).1).1
        let k := (Nat.unpair z).2
        bddExNat (fun i =>
          bddExNat (fun j => seqGet s0 i == impC (seqGet s0 j) (seqGet s0 k)) k) k) :=
      recPredIn_bddEx (p := fun z i =>
        let s0 := (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair z).1).2).1).1
        bddExNat (fun j => seqGet s0 i == impC (seqGet s0 j) (seqGet s0 (Nat.unpair z).2))
          (Nat.unpair z).2) ump zk
    have zbody := recPredIn_and (recPredIn_comp (crec_isFormC A) zck)
      (recPredIn_or (recPredIn_or (recPredIn_comp (crec_isLogAxC A) zck) zax) zmp)
    have h1 := recPredIn_bddAll
      (p := fun q k => let m0 := (Nat.unpair (Nat.unpair q).1).1
        let d0 := (Nat.unpair q).2; let s0 := (Nat.unpair (Nat.unpair d0).1).1
        let ck := seqGet s0 k
        isFormC ck && (isLogAxC ck ||
          runTrace (sigStep 3 dp3) (seqGet (Nat.unpair d0).2 k)
            (Nat.pair (seqSet 0 (findFreeC m0) ck) m0) ||
          bddExNat (fun i => bddExNat (fun j => seqGet s0 i == impC (seqGet s0 j) ck) k) k))
      zbody hlen
    have h2 := recPredIn_exSeqEq hs hlen hc
    exact recPredIn_and h1 h2
  obtain ⟨dec, hdec, hdec_iff⟩ :=
    recPredIn_jump_of_exists (p := fun mc d =>
      prov4Wit dp3 (Nat.unpair mc).1 (Nat.unpair mc).2 d) hwit
  refine ⟨fun m c => dec (Nat.pair m c),
    recPredIn_congr hdec fun _ => by simp only [Nat.pair_unpair],
    fun σ θ hσ => (hdec_iff _).trans ?_⟩
  simp only [Nat.unpair_pair]
  set v := findFreeC (encodeForm σ)
  set T := definedTheory v σ
  constructor
  · rintro ⟨d, hd⟩
    simp only [prov4Wit, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff, beq_iff_eq] at hd
    set s := (Nat.unpair (Nat.unpair d).1).1
    set len := (Nat.unpair (Nat.unpair d).1).2
    set ws := (Nat.unpair d).2
    suffices ∀ k < len, ∃ φ : Formula, encodeForm φ = seqGet s k ∧ Proves T φ by
      rcases hd.2 with ⟨k0, hk0, hgk0⟩
      obtain ⟨φ, hφ, hp⟩ := this k0 hk0
      rwa [encodeForm_injective (hφ.trans hgk0)] at hp
    intro k hk; induction k using Nat.strong_induction_on with
    | h k ih =>
      have hstep := hd.1 k hk
      simp only [Bool.or_eq_true, isFormC_iff, isLogAxC_iff,
        bddExNat_iff, beq_iff_eq] at hstep
      rcases hstep with ⟨⟨φ, hφ⟩, (⟨φ', hφ', hax⟩ | htr) | ⟨i, hi, j, hj, hmp⟩⟩
      · rw [encodeForm_injective (hφ'.trans hφ.symm)] at hax
        exact ⟨φ, hφ, Proves.logAx hax⟩
      · rw [← hφ] at htr
        have hsat := (sigTrace_iff p3spec (seqSet 0 v (encodeForm φ)) σ hσ).mp ⟨_, htr⟩
        exact ⟨φ, hφ, Proves.hyp ((mem_definedTheory_iff v σ φ).mpr hsat)⟩
      · obtain ⟨α, hα, hpα⟩ := ih i hi (lt_trans hi hk)
        obtain ⟨β, hβ, hpβ⟩ := ih j hj (lt_trans hj hk)
        have heq : α = Formula.imp β φ := encodeForm_injective (by
          rw [hα, hmp, ← hβ, ← hφ]; rfl)
        rw [heq] at hpα
        exact ⟨φ, hφ, Proves.mp hpα hpβ⟩
  · intro hp
    let okPair : List (ℕ × ℕ) → Prop := fun tr =>
      ∀ (k : ℕ) (hk : k < tr.length),
        let ck := tr[k].1; let wk := tr[k].2
        (isFormC ck = true) ∧
        (isLogAxC ck = true ∨
         runTrace (sigStep 3 dp3) wk (Nat.pair (seqSet 0 v ck) (encodeForm σ)) = true ∨
         ∃ (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k),
           tr[i].1 = impC tr[j].1 ck)
    have hcat : ∀ {a b : List (ℕ × ℕ)}, okPair a → okPair b → okPair (a ++ b) := by
      intro a b ha hb k hk
      rw [List.length_append] at hk
      by_cases hka : k < a.length
      · have h1 := ha k hka
        simp only [List.getElem_append_left hka]
        refine ⟨h1.1, ?_⟩
        rcases h1.2 with hl | hr | ⟨i, hi, j, hj, hmp⟩
        · exact Or.inl hl
        · exact Or.inr (Or.inl hr)
        · exact Or.inr (Or.inr ⟨i, hi, j, hj, by
            rw [List.getElem_append_left (lt_trans hi hka),
                List.getElem_append_left (lt_trans hj hka), hmp]⟩)
      · have hkb : k - a.length < b.length := by omega
        have h1 := hb (k - a.length) hkb
        simp only [List.getElem_append_right (by omega : a.length ≤ k)]
        refine ⟨h1.1, ?_⟩
        rcases h1.2 with hl | hr | ⟨i, hi, j, hj, hmp⟩
        · exact Or.inl hl
        · exact Or.inr (Or.inl hr)
        · refine Or.inr (Or.inr ⟨a.length + i, by omega, a.length + j, by omega, ?_⟩)
          simp only [List.getElem_append_right (by omega : a.length ≤ a.length + i),
            List.getElem_append_right (by omega : a.length ≤ a.length + j),
            Nat.add_sub_cancel_left, hmp]
    have hlist : ∃ tr : List (ℕ × ℕ),
        (∃ (k : ℕ) (hk : k < tr.length), tr[k].1 = encodeForm θ) ∧ okPair tr := by
      induction hp with
      | @logAx φ hax =>
          refine ⟨[(encodeForm φ, 0)], ⟨0, by simp, rfl⟩, fun k hk => ?_⟩
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0
          exact ⟨(isFormC_iff _).mpr ⟨φ, rfl⟩, Or.inl ((isLogAxC_iff _).mpr ⟨φ, rfl, hax⟩)⟩
      | @hyp φ hmem =>
          obtain ⟨w, hw⟩ := (sigTrace_iff p3spec _ σ hσ).mpr
            ((mem_definedTheory_iff v σ φ).mp hmem)
          refine ⟨[(encodeForm φ, w)], ⟨0, by simp, rfl⟩, fun k hk => ?_⟩
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0
          exact ⟨(isFormC_iff _).mpr ⟨φ, rfl⟩, Or.inr (Or.inl hw)⟩
      | @mp α β _ _ ih1 ih2 =>
          rcases ih1 with ⟨t1, ⟨i, hi, hti⟩, ok1⟩
          rcases ih2 with ⟨t2, ⟨j, hj, htj⟩, ok2⟩
          let t12 := t1 ++ t2
          have ok12 := hcat ok1 ok2
          have okLast : okPair (t12 ++ [(encodeForm β, 0)]) := by
            intro k hk
            rw [List.length_append, List.length_singleton] at hk
            by_cases hkl : k < t12.length
            · have h1 := ok12 k hkl
              simp only [List.getElem_append_left hkl]
              refine ⟨h1.1, ?_⟩
              rcases h1.2 with hl | hr | ⟨i', hi', j', hj', hmp⟩
              · exact Or.inl hl
              · exact Or.inr (Or.inl hr)
              · exact Or.inr (Or.inr ⟨i', hi', j', hj', by
                  rw [List.getElem_append_left (lt_trans hi' hkl),
                      List.getElem_append_left (lt_trans hj' hkl), hmp]⟩)
            · have hke : k = t12.length := by omega
              subst hke
              have hi1 : i < t12.length := by simp [t12]; omega
              have hj1 : t1.length + j < t12.length := by simp [t12]; omega
              simp only [List.getElem_append_right (le_refl t12.length), Nat.sub_self,
                List.getElem_cons_zero]
              refine ⟨(isFormC_iff _).mpr ⟨β, rfl⟩,
                Or.inr (Or.inr ⟨i, hi1, t1.length + j, hj1, ?_⟩)⟩
              simp only [List.getElem_append_left hi1, List.getElem_append_left hj1, t12,
                List.getElem_append_left hi,
                List.getElem_append_right (by omega : t1.length ≤ t1.length + j),
                Nat.add_sub_cancel_left, hti, htj]
              rfl
          exact ⟨t12 ++ [(encodeForm β, 0)],
            ⟨t12.length, by simp, by simp⟩, okLast⟩
    rcases hlist with ⟨tr, ⟨k0, hk0, htk0⟩, hok⟩
    let s := (tr.map Prod.fst).foldr Nat.pair 0
    let ws := (tr.map Prod.snd).foldr Nat.pair 0
    have hgs : ∀ (k : ℕ) (hk : k < tr.length), seqGet s k = tr[k].1 := fun k hk => by
      exact (seqGet_from_list (tr.map Prod.fst) k (by simpa using hk)).trans (by simp)
    have hgw : ∀ (k : ℕ) (hk : k < tr.length), seqGet ws k = tr[k].2 := fun k hk => by
      exact (seqGet_from_list (tr.map Prod.snd) k (by simpa using hk)).trans (by simp)
    refine ⟨Nat.pair (Nat.pair s tr.length) ws, ?_⟩
    simp only [prov4Wit, Nat.unpair_pair, Bool.and_eq_true, bddAllNat_iff, bddExNat_iff,
      beq_iff_eq, Bool.or_eq_true]
    refine ⟨fun k hk => ?_, k0, hk0, (hgs k0 hk0).trans htk0⟩
    rw [hgs k hk, hgw k hk]
    rcases hok k hk with ⟨hf, hl | hr | ⟨i, hi, j, hj, hmp⟩⟩
    · exact ⟨hf, Or.inl (Or.inl hl)⟩
    · exact ⟨hf, Or.inl (Or.inr hr)⟩
    · exact ⟨hf, Or.inr ⟨i, hi, j, hj, by
        rw [hgs i (lt_trans hi hk), hgs j (lt_trans hj hk), hmp]⟩⟩

/-! Construction of `witnessFn` and disproof of `main`. -/

private lemma exists_indep4_dec :
    ∃ ind : ℕ → ℕ → Bool,
      RecPredIn (iterJump 4) (fun q => ind (Nat.unpair q).1 (Nat.unpair q).2) ∧
      ∀ (v : ℕ) (σ : Formula), IsSigma 4 σ → findFreeC (encodeForm σ) = v →
        ∀ c : ℕ, ind (encodeForm σ) c = true ↔
          ∃ θ : Formula, encodeForm θ = c ∧ IsIndependent (definedTheory v σ) θ := by
  obtain ⟨p4, hp4, hp4_iff⟩ := exists_proves4_dec
  let A := iterJump 4
  let ind : ℕ → ℕ → Bool := fun m c =>
    isSigmaC 4 m && isSentC c && !(p4 m c) && !(p4 m (negC c))
  have hind : RecPredIn A (fun q => ind (Nat.unpair q).1 (Nat.unpair q).2) := by
    have hm := recIn_fst A; have hc := recIn_snd A
    exact recPredIn_and (recPredIn_and (recPredIn_and
      (recPredIn_comp ((crec_isSigma_isPi 4).1 A) hm)
      (recPredIn_comp (crec_isSentC A) hc))
      (recPredIn_not hp4))
      (recPredIn_not (recPredIn_comp₂ hp4 hm (rNeg hc)))
  refine ⟨ind, hind, fun v σ hσ hfv c => ?_⟩
  simp only [ind, Bool.and_eq_true, Bool.not_eq_true', isSentC_iff]
  have hs4 : isSigmaC 4 (encodeForm σ) = true := (isSigmaC_iff 4 _).mpr ⟨σ, rfl, hσ⟩
  simp only [hs4, true_and]
  constructor
  · rintro ⟨⟨⟨θ, rfl, hsent⟩, hn1⟩, hn2⟩
    refine ⟨θ, rfl, hsent, ?_, ?_⟩
    · intro hp; rw [← hfv, ← hp4_iff σ θ hσ] at hp; rw [hp] at hn1; cases hn1
    · intro hp; rw [← hfv, ← hp4_iff σ θ.neg hσ, encodeForm_derived.1] at hp
      rw [hp] at hn2; cases hn2
  · rintro ⟨θ, rfl, hsent, hn1, hn2⟩
    refine ⟨⟨⟨θ, rfl, hsent⟩, Bool.eq_false_iff.mpr fun h => ?_⟩,
      Bool.eq_false_iff.mpr fun h => ?_⟩
    · exact hn1 (hfv ▸ (hp4_iff σ θ hσ).mp h)
    · rw [← encodeForm_derived.1] at h
      exact hn2 (hfv ▸ (hp4_iff σ θ.neg hσ).mp h)

private lemma sigma_hasFree_of_theory {v : ℕ} {σ : Formula}
    (hOne : IsOneVar v σ) (hQ : RobinsonQ ⊆ definedTheory v σ)
    (hω : OmegaConsistent (definedTheory v σ)) :
    σ.hasFree v = true := by
  cases hfv : σ.hasFree v with
  | true => rfl
  | false =>
      exfalso
      have hq0 : Formula.all 0 (Formula.eq (Term.succ (Term.var 0)) Term.zero).neg ∈ RobinsonQ :=
        Or.inl rfl
      have hsat : StdSat (fun _ => 0) σ := by
        have h := hQ hq0
        change StdSat (fun _ => 0) (Formula.subst v _ σ) at h
        rwa [form_subst_not_free v _ σ hfv] at h
      have hbot : Formula.bot ∈ definedTheory v σ := by
        change StdSat (fun _ => 0) (Formula.subst v _ σ)
        rwa [form_subst_not_free v _ σ hfv]
      let _ := hOne
      exact omegaConsistent_consistent hω (Proves.hyp hbot)

private lemma sigma4_theory_incomplete {v : ℕ} {σ : Formula}
    (hOne : IsOneVar v σ) (hσ : IsSigma 4 σ)
    (hQ : RobinsonQ ⊆ definedTheory v σ) (hω : OmegaConsistent (definedTheory v σ)) :
    ∃ θ : Formula, IsIndependent (definedTheory v σ) θ := by
  by_contra hno
  set T := definedTheory v σ
  have hcomp : ∀ θ : Formula, IsSentence θ → Proves T θ ∨ Proves T θ.neg := fun θ hs => by
    by_cases hp : Proves T θ
    · exact Or.inl hp
    · exact Or.inr (Classical.byContradiction fun hn => hno ⟨θ, hs, hp, hn⟩)
  have hfv : findFreeC (encodeForm σ) = v :=
    findFreeC_eq hOne (sigma_hasFree_of_theory hOne hQ hω)
  obtain ⟨p4, hp4, hp4_iff⟩ := exists_proves4_dec
  obtain ⟨φ5, hOne5, hφ5⟩ := defSet_iterJump 5
  let A := iterJump 4
  let pred5 : ℕ → Bool := fun n =>
    p4 (encodeForm σ) (substFormC 0 (numeralC n) (encodeForm φ5))
  have hpred5 : RecPredIn A pred5 := by
    have hsub : RecIn A (fun n => substFormC 0 (numeralC n) (encodeForm φ5)) :=
      recIn_comp₃ (crec_substFormC A) (recIn_const A 0) (crec_numeralC A)
        (recIn_const A (encodeForm φ5))
    exact recPredIn_comp₂ hp4 (recIn_const A (encodeForm σ)) hsub
  have hext : iterJump 5 = {n | pred5 n = true} := by
    ext n
    let θn := Formula.subst 0 (numeral n) φ5
    have hsent : IsSentence θn := fun u => by
      rw [hasFree_subst_numeral]
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hnf : φ5.hasFree u = false :=
          Bool.eq_false_iff.mpr fun ht => hu0 (hOne5 u ht)
        simp [hnf]
    have hcode : pred5 n = p4 (encodeForm σ) (encodeForm θn) := by
      simp only [pred5, numeralC_eq, substFormC_encode, θn]
    have hp_iff : pred5 n = true ↔ Proves T θn := by
      rw [hcode, hp4_iff σ θn hσ, hfv]
    have htr : Proves T θn ↔ StdSat (fun _ => 0) θn := by
      have hi := isaacson_truth hQ hω hcomp θn (fun _ => 0)
      rwa [closeFormB_sentence (fun _ => 0) hsent] at hi
    have hsat : StdSat (fun _ => 0) θn ↔ n ∈ iterJump 5 := by
      rw [stdSat_subst φ5 (fun _ => 0) 0 (numeral n) (numeral_freeFor 0 n φ5),
        numeral_eval, hφ5 n]
    exact (hp_iff.trans (htr.trans hsat)).symm
  have hred : TuringReducible (turingJump (iterJump 4)) (iterJump 4) := by
    change TuringReducible (iterJump 5) (iterJump 4)
    rw [hext]; exact turingReducible_of_recPred hpred5
  exact not_turingReducible_jump (iterJump 4) hred

private lemma exists_sub_jump5_witness :
    ∃ f : ℕ →. ℕ,
      FindsIndependentForSigma4 f ∧
      REIn (iterJump 4) (graphSet f) ∧
      TuringReducible (graphSet f) (iterJump 4) ∧
      ¬ TuringReducible (iterJump 5) (graphSet f) := by
  obtain ⟨ind, hind, hind_iff⟩ := exists_indep4_dec
  let A := iterJump 4
  let q : ℕ → ℕ →. Bool := fun m c => Part.some (ind m c)
  let f : ℕ →. ℕ := fun m => Nat.rfind (q m)
  have hf_part : PartRecIn A f := partRecIn_rfindPred hind
  have hf_re : REIn A (graphSet f) := reIn_graphSet hf_part
  let gdec : ℕ → Bool := fun p =>
    ind (Nat.unpair p).1 (Nat.unpair p).2 &&
    bddAllNat (fun c' => !(ind (Nat.unpair p).1 c')) (Nat.unpair p).2
  have hgdec : RecPredIn A gdec :=
    recPredIn_and hind (recPredIn_bddAll
      (recPredIn_not (recPredIn_comp₂ hind
        (recIn_comp (recIn_fst A) (recIn_fst A)) (recIn_snd A)))
      (recIn_snd A))
  have hgset : graphSet f = {p | gdec p = true} := by
    ext p
    change (Nat.unpair p).2 ∈ Nat.rfind (q (Nat.unpair p).1) ↔ gdec p = true
    rw [Nat.mem_rfind]
    simp only [q, gdec, Part.mem_some_iff, Bool.and_eq_true, bddAllNat_iff, Bool.not_eq_true',
      @eq_comm Bool true, @eq_comm Bool false]
  have hle4 : TuringReducible (graphSet f) (iterJump 4) := by
    rw [hgset]; exact turingReducible_of_recPred hgdec
  have hnot5 : ¬ TuringReducible (iterJump 5) (graphSet f) := fun h5 =>
    not_turingReducible_jump (iterJump 4) (turingReducible_trans h5 hle4)
  have hfinds : FindsIndependentForSigma4 f := by
    intro v σ hOne hσ hQ hω
    have hfv : findFreeC (encodeForm σ) = v :=
      findFreeC_eq hOne (sigma_hasFree_of_theory hOne hQ hω)
    obtain ⟨θ, hθ⟩ := sigma4_theory_incomplete hOne hσ hQ hω
    have ht0 : ind (encodeForm σ) (encodeForm θ) = true :=
      (hind_iff v σ hσ hfv _).mpr ⟨θ, rfl, hθ⟩
    have hdom : (Nat.rfind (q (encodeForm σ))).Dom :=
      ⟨encodeForm θ, Part.mem_some_iff.mpr ht0.symm, fun _ _ => trivial⟩
    let c0 := (Nat.rfind (q (encodeForm σ))).get hdom
    have hmem : c0 ∈ Nat.rfind (q (encodeForm σ)) := Part.get_mem hdom
    have hind0 : ind (encodeForm σ) c0 = true :=
      (Part.mem_some_iff.mp (Nat.mem_rfind.mp hmem).1).symm
    obtain ⟨θ0, hc0, hθ0⟩ := (hind_iff v σ hσ hfv c0).mp hind0
    exact ⟨θ0, hc0.symm ▸ hmem, hθ0⟩
  exact ⟨f, hfinds, hf_re, hle4, hnot5⟩

end Mo239464Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239464.main) := by
  intro hmain
  obtain ⟨f, hfinds, hre, _, hnot5⟩ := Mo239464Proof.exists_sub_jump5_witness
  exact hnot5 (hmain f hfinds hre).2
