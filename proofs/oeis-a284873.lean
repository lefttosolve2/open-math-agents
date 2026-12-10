import OMAStatements.S_oeis_a284873
import Mathlib


namespace OMA.A284873

open S_oeis_a284873
open scoped BigOperators

private def q0 (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private theorem qb {n : ℕ} [NeZero n] (c i : Fin n) :
    q0 n (reflectedIndex c i) = q0 n c - q0 n i := by
  change (((c.val + n - i.val) % n : ℕ) : ZMod n) = (c.val : ZMod n) - i.val
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem qo {n : ℕ} (c : Fin n) :
    Function.Involutive (reflectedIndex c) := by
  let : NeZero n := ⟨by have := c.isLt; omega⟩
  intro i
  apply (q0 n).injective
  simp only [qb, sub_sub_cancel]

private theorem qi {n : ℕ} (c i : Fin n) :
    (reflectedIndex c i).val = if i.val ≤ c.val then c.val - i.val else c.val + n - i.val := by
  change (c.val + n - i.val) % n = _
  split
  · rw [show c.val + n - i.val = c.val - i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private def qx {α : Type*} [LinearOrder α] {f : α → α}
    (hf : Function.Involutive f) (i : α) : {i // i ≤ f i} :=
  ⟨min i (f i), by
    rcases min_choice i (f i) with h | h <;> rw [h]
    · have h' := min_le_right i (f i)
      rwa [h] at h'
    · have h' := min_le_left i (f i)
      rwa [h, hf i] at *⟩

private def qA {α β : Type*} [LinearOrder α] {f : α → α}
    (hf : Function.Involutive f) :
    {w : α → β // ∀ i, w i = w (f i)} ≃ ({i // i ≤ f i} → β) where
  toFun w i := w.1 i.1
  invFun w := ⟨fun i => w (qx hf i), fun i => by
    apply congrArg w
    apply Subtype.ext
    change min i (f i) = min (f i) (f (f i))
    rw [hf i, min_comm]⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    change w.1 (min i (f i)) = w.1 i
    rcases min_choice i (f i) with h | h
    · rw [h]
    · rw [h, ← w.2 i]
  right_inv w := by
    funext i
    apply congrArg w
    apply Subtype.ext
    exact min_eq_left i.2

private theorem qj {n : ℕ} (c : Fin n) :
    Nat.card {i : Fin n // i ≤ reflectedIndex c i} = (c.val + 2) / 2 + (n - c.val) / 2 := by
  have hc := c.isLt
  let f : Fin ((c.val + 2) / 2) ⊕ Fin ((n - c.val) / 2) →
      {i : Fin n // i ≤ reflectedIndex c i} := fun a =>
    match a with
    | .inl j => ⟨⟨j.val, by have := j.isLt; omega⟩, by
        have := j.isLt
        change j.val ≤ (reflectedIndex c _).val
        rw [qi, if_pos (by change j.val ≤ c.val; omega)]
        change j.val ≤ c.val - j.val
        omega⟩
    | .inr j => ⟨⟨c.val + 1 + j.val, by have := j.isLt; omega⟩, by
        have := j.isLt
        change c.val + 1 + j.val ≤ (reflectedIndex c _).val
        rw [qi, if_neg (by change ¬ c.val + 1 + j.val ≤ c.val; omega)]
        change c.val + 1 + j.val ≤ c.val + n - (c.val + 1 + j.val)
        omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have hv := congrArg (fun x : {i : Fin n // i ≤ reflectedIndex c i} => x.val.val) h
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Fin.ext hv)
        | inr b =>
          have ha := a.isLt
          change a.val = c.val + 1 + b.val at hv
          omega
      | inr a =>
        cases b with
        | inl b =>
          have hb := b.isLt
          change c.val + 1 + a.val = b.val at hv
          omega
        | inr b =>
          change c.val + 1 + a.val = c.val + 1 + b.val at hv
          exact congrArg Sum.inr (Fin.ext (by omega))
    · intro ⟨i, hi⟩
      change i.val ≤ (reflectedIndex c i).val at hi
      rw [qi] at hi
      by_cases h : i.val ≤ c.val
      · rw [if_pos h] at hi
        refine ⟨Sum.inl ⟨i.val, by omega⟩, Subtype.ext (Fin.ext rfl)⟩
      · rw [if_neg h] at hi
        refine ⟨Sum.inr ⟨i.val - (c.val + 1), by omega⟩, Subtype.ext (Fin.ext ?_)⟩
        change c.val + 1 + (i.val - (c.val + 1)) = i.val
        omega
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

private theorem qB {n k : ℕ} (c : Fin n) :
    Nat.card {w : Fin n → Fin k // ∀ i, w i = w (reflectedIndex c i)} =
      k ^ ((c.val + 2) / 2 + (n - c.val) / 2) := by
  classical
  rw [Nat.card_congr (qA (qo c))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rw [← Nat.card_eq_fintype_card, qj]

private abbrev Words (n k : ℕ) := ZMod n → Fin k

private def Fix {n k : ℕ} (w : Words n k) (c : ZMod n) : Prop :=
  ∀ i, w i = w (c - i)

private abbrev Sym (n k : ℕ) := {w : Words n k // ∃ c, Fix w c}

private abbrev Pairs (n k : ℕ) := {q : ZMod n × Words n k // Fix q.2 q.1}

private noncomputable def q5 (n k : ℕ) : ℕ :=
  Nat.card (Pairs n k)

private theorem qc {n k : ℕ} [NeZero n] (w : Words n k) (c : Fin n) :
    (∀ i, w (q0 n i) = w (q0 n (reflectedIndex c i))) ↔
      Fix w (q0 n c) := by
  simp only [qb]
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := (q0 n).surjective i
    exact h j
  · intro h i
    exact h (q0 n i)

private theorem qv (n k : ℕ) [NeZero n] : T n k = Nat.card (Sym n k) := by
  classical
  let e : (Fin n → Fin k) ≃ Words n k := Equiv.arrowCongr (q0 n) (Equiv.refl _)
  have he (v : Fin n → Fin k) (i : Fin n) : e v (q0 n i) = v i := by
    simp [e, Equiv.arrowCongr_apply]
  have h (v : Fin n → Fin k) :
      (∃ c, ∀ i, v i = v (reflectedIndex c i)) ↔ ∃ c, Fix (e v) c := by
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨q0 n c, (qc (e v) c).mp (by simpa only [he] using hc)⟩
    · rintro ⟨c, hc⟩
      obtain ⟨i, rfl⟩ := (q0 n).surjective c
      exact ⟨i, by simpa only [he] using (qc (e v) i).mpr hc⟩
  rw [← Nat.card_congr (e.subtypeEquiv h), Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (by simp)).symm

private theorem qm (n k : ℕ) [NeZero n] :
    q5 n k = ∑ c : Fin n, k ^ ((c.val + 2) / 2 + (n - c.val) / 2) := by
  classical
  let e : Pairs n k ≃ (c : ZMod n) × {w : Words n k // Fix w c} :=
    { toFun := fun q => ⟨q.val.1, q.val.2, q.property⟩
      invFun := fun q => ⟨(q.1, q.2.val), q.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : ((c : Fin n) × {w : Fin n → Fin k // ∀ i, w i = w (reflectedIndex c i)}) ≃
      ((c : ZMod n) × {w : Words n k // Fix w c}) :=
    Equiv.sigmaCongr (q0 n) fun c =>
      (Equiv.arrowCongr (q0 n) (Equiv.refl _)).subtypeEquiv fun w => by
        rw [← qc]
        simp [Equiv.arrowCongr_apply]
  rw [q5, Nat.card_congr (e.trans f.symm), Nat.card_sigma]
  exact Finset.sum_congr rfl fun c _ => qB c

private theorem qn (n k : ℕ) [NeZero n] (h : Odd n) :
    q5 n k = n * k ^ ((n + 1) / 2) := by
  rw [qm]
  have h' (c : Fin n) : (c.val + 2) / 2 + (n - c.val) / 2 = (n + 1) / 2 := by
    have := c.isLt
    obtain ⟨a, ha⟩ := h
    omega
  simp only [h', Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

private theorem qz (d k : ℕ) [NeZero d] [NeZero (2 * d)] :
    q5 (2 * d) k = d * (k + 1) * k ^ d := by
  rw [qm]
  let e : Fin d × Fin 2 ≃ Fin (2 * d) := finProdFinEquiv.trans (finCongr (mul_comm d 2))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have he (a : Fin d) (b : Fin 2) : (e (a, b)).val = b.val + 2 * a.val := rfl
  have h0 (a : Fin d) :
      ((e (a, 0)).val + 2) / 2 + (2 * d - (e (a, 0)).val) / 2 = d + 1 := by
    rw [he, Fin.val_zero]
    have := a.isLt
    omega
  have h1 (a : Fin d) :
      ((e (a, 1)).val + 2) / 2 + (2 * d - (e (a, 1)).val) / 2 = d := by
    rw [he, show (1 : Fin 2).val = 1 from rfl]
    have := a.isLt
    omega
  simp only [Fin.sum_univ_two, h0, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul]
  rw [pow_succ]
  ring

private theorem qk {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card α = Nat.card {a // P a} + Nat.card {a // ¬ P a} := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum]

private theorem qf {n k : ℕ} [NeZero n] (P : Words n k → Prop)
    (hu : ∀ w, ¬ P w → ∀ c d, Fix w c → Fix w d → c = d) :
    (T n k : ℤ) = (q5 n k : ℤ) -
      (Nat.card {q : Pairs n k // P q.val.2} : ℤ) +
      (Nat.card {w : Sym n k // P w.val} : ℤ) := by
  classical
  let f : {q : Pairs n k // ¬ P q.val.2} → {w : Sym n k // ¬ P w.val} :=
    fun q => ⟨⟨q.val.val.2, q.val.val.1, q.val.property⟩, q.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have hw : a.val.val.2 = b.val.val.2 := congrArg (fun w => w.val.val) hab
      apply Subtype.ext
      apply Subtype.ext
      apply Prod.ext _ hw
      apply hu _ a.property _ _ a.val.property
      rw [hw]
      exact b.val.property
    · intro ⟨⟨w, c, hc⟩, hw⟩
      exact ⟨⟨⟨(c, w), hc⟩, hw⟩, rfl⟩
  have h := Nat.card_congr (Equiv.ofBijective f hf)
  rw [qv, q5]
  rw [qk (fun w : Sym n k => P w.val),
    qk (fun q : Pairs n k => P q.val.2), h]
  push_cast
  ring

private def q6 {n k : ℕ} (w : Words n k) : AddSubgroup (ZMod n) where
  carrier := {a | ∀ i, w (i + a) = w i}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    intro i
    change w (i + (a + b)) = w i
    rw [← add_assoc, hb (i + a), ha i]
  neg_mem' {a} ha := by
    intro i
    simpa [add_assoc] using (ha (i + -a)).symm

private theorem qg {n k : ℕ} {w : Words n k} {c d : ZMod n}
    (hc : Fix w c) (hd : Fix w d) : d - c ∈ q6 w := by
  intro i
  rw [show i + (d - c) = d - (c - i) by abel, ← hd (c - i), ← hc i]

private def qs {n k : ℕ} (w : Words n k) : Prop :=
  ∀ i, w i = w 0

private theorem qw {p k : ℕ} (hp : Nat.Prime p) (w : Words p k)
    (hw : ¬ qs w) (c d : ZMod p) (hc : Fix w c) (hd : Fix w d) : c = d := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  by_contra h
  have ht : d - c ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  apply hw
  intro i
  have hi : (i / (d - c)).val • (d - c) = i := by
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ht]
  have hi' : i ∈ q6 w := hi ▸ (q6 w).nsmul_mem (qg hc hd) _
  simpa only [zero_add] using hi' 0

private def qu (n k : ℕ) :
    {w : Sym n k // qs w.val} ≃ Fin k where
  toFun w := w.val.val 0
  invFun a := ⟨⟨fun _ => a, 0, fun _ => rfl⟩, fun _ => rfl⟩
  left_inv w := Subtype.ext (Subtype.ext (funext fun i => (w.property i).symm))
  right_inv _ := rfl

private def qr (n k : ℕ) :
    {q : Pairs n k // qs q.val.2} ≃ ZMod n × Fin k where
  toFun q := (q.val.val.1, q.val.val.2 0)
  invFun q := ⟨⟨(q.1, fun _ => q.2), fun _ => rfl⟩, fun _ => rfl⟩
  left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun i => (q.property i).symm)))
  right_inv _ := rfl

private theorem qC (p k : ℕ) (hp : Nat.Prime p) (ho : Odd p) :
    (T p k : ℤ) = (1 - (p : ℤ)) * (k : ℤ) + (p : ℤ) * (k : ℤ) ^ ((p + 1) / 2) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [qf qs (qw hp), qn p k ho,
    Nat.card_congr (qr p k), Nat.card_congr (qu p k),
    Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
  push_cast
  ring

private theorem T_one (k : ℕ) : T 1 k = k := by
  rw [qv]
  let e : Sym 1 k ≃ Fin k :=
    { toFun := fun w => w.val 0
      invFun := fun a => ⟨fun _ => a, 0, fun _ => rfl⟩
      left_inv := fun w => Subtype.ext (funext fun i => congrArg w.val (Subsingleton.elim 0 i))
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fin]

private theorem qE (k : ℕ) : q5 1 k = k := by
  simpa using qn 1 k odd_one

private theorem ql {d : ℕ} [NeZero (2 * d)] {a : ZMod (2 * d)}
    (ha : a + a = 0) (hn : a ≠ 0) : a = (d : ZMod (2 * d)) := by
  have hb := ZMod.val_lt a
  have hv : (a.val + a.val) % (2 * d) = 0 := by
    simpa only [ZMod.val_add, ZMod.val_zero] using congrArg ZMod.val ha
  by_cases h : a.val < d
  · rw [Nat.mod_eq_of_lt (by omega)] at hv
    exact False.elim (hn ((ZMod.val_eq_zero a).mp (by omega)))
  · rw [show a.val + a.val = (a.val + a.val - 2 * d) + 2 * d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
    apply ZMod.val_injective (2 * d)
    rw [ZMod.val_cast_of_lt (by omega)]
    omega

private theorem q8 {m k : ℕ} [NeZero (2 * 2 ^ m)]
    (w : Words (2 * 2 ^ m) k) {a : ZMod (2 * 2 ^ m)}
    (ha : a ∈ q6 w) (hn : a ≠ 0) :
    (↑(2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) ∈ q6 w := by
  have hdiv : addOrderOf a ∣ 2 ^ (m + 1) := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card, pow_succ, Nat.mul_comm] using
      addOrderOf_dvd_natCard a
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact hn (AddMonoid.addOrderOf_eq_one_iff.mp hj)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  let b := (2 ^ r : ℕ) • a
  have hb2 : b + b = 0 := by
    rw [← two_nsmul, show (2 : ℕ) • b = (2 ^ r * 2 : ℕ) • a from (mul_nsmul _ _ _).symm,
      ← pow_succ, ← hj]
    exact addOrderOf_nsmul_eq_zero _
  have hb0 : b ≠ 0 := by
    intro h
    have hd : addOrderOf a ∣ 2 ^ r := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
    have hl := Nat.le_of_dvd (by positivity) hd
    rw [hj, pow_succ] at hl
    have : 0 < (2 ^ r : ℕ) := by positivity
    omega
  have hb : b ∈ q6 w := (q6 w).nsmul_mem ha _
  rwa [ql hb2 hb0] at hb

private theorem qe {m k : ℕ} [NeZero (2 * 2 ^ m)]
    (w : Words (2 * 2 ^ m) k)
    (hw : (↑(2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) ∉ q6 w)
    (c d : ZMod (2 * 2 ^ m)) (hc : Fix w c) (hd : Fix w d) : c = d := by
  by_contra h
  exact hw (q8 w (qg hc hd) (sub_ne_zero.mpr (Ne.symm h)))

private def q3 (d : ℕ) : ZMod (2 * d) →+* ZMod d :=
  ZMod.castHom ⟨2, Nat.mul_comm 2 d⟩ (ZMod d)

private def q4 (d : ℕ) [NeZero d] [NeZero (2 * d)] :
    Fin 2 × ZMod d ≃ ZMod (2 * d) :=
  ((Equiv.refl (Fin 2)).prodCongr (q0 d).symm).trans
    (finProdFinEquiv.trans (q0 (2 * d)))

private theorem qd {d : ℕ} [NeZero d] [NeZero (2 * d)]
    (b : Fin 2) (i : ZMod d) :
    q4 d (b, i) = (i.val : ZMod (2 * d)) + b.val * (d : ZMod (2 * d)) := by
  change ((i.val + d * b.val : ℕ) : ZMod (2 * d)) = _
  push_cast
  ring

private theorem q2 {d : ℕ} [NeZero d] [NeZero (2 * d)]
    (a : Fin 2 × ZMod d) : q3 d (q4 d a) = a.2 := by
  obtain ⟨b, i⟩ := a
  rw [qd, map_add, map_mul, map_natCast, map_natCast, map_natCast,
    ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]

private def q1 (d k : ℕ) [NeZero d] [NeZero (2 * d)] :
    Words d k ≃ {w : Words (2 * d) k // (d : ZMod (2 * d)) ∈ q6 w} where
  toFun w := ⟨w ∘ q3 d, fun i => by
    change w (q3 d (i + (d : ZMod (2 * d)))) = w (q3 d i)
    rw [map_add, map_natCast, ZMod.natCast_self, add_zero]⟩
  invFun w i := w.val (q4 d (0, i))
  left_inv w := by
    funext i
    exact congrArg w (q2 (0, i))
  right_inv w := by
    apply Subtype.ext
    funext i
    change w.val (q4 d (0, q3 d i)) = w.val i
    obtain ⟨⟨b, x⟩, rfl⟩ := (q4 d).surjective i
    rw [q2]
    fin_cases b
    · rfl
    · simpa only [qd, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        zero_mul, one_mul, add_zero] using (w.property (x.val : ZMod (2 * d))).symm

private theorem q7 {d k : ℕ} [NeZero d] [NeZero (2 * d)]
    (w : Words d k) (c : ZMod (2 * d)) :
    Fix (q1 d k w).val c ↔ Fix w (q3 d c) := by
  change (∀ i, w (q3 d i) = w (q3 d (c - i))) ↔
    (∀ i, w i = w (q3 d c - i))
  simp only [map_sub]
  constructor
  · intro h i
    simpa only [q2] using h (q4 d (0, i))
  · intro h i
    exact h (q3 d i)

private theorem qh {d k : ℕ} [NeZero d] [NeZero (2 * d)] (w : Words d k) :
    (∃ c, Fix (q1 d k w).val c) ↔ ∃ c, Fix w c := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨q3 d c, (q7 w c).mp hc⟩
  · rintro ⟨c, hc⟩
    refine ⟨q4 d (0, c), (q7 w _).mpr ?_⟩
    simpa only [q2] using hc

private def qt (d k : ℕ) [NeZero d] [NeZero (2 * d)] :
    Sym d k ≃ {w : Sym (2 * d) k // (d : ZMod (2 * d)) ∈ q6 w.val} where
  toFun w := ⟨⟨(q1 d k w.val).val, (qh w.val).mpr w.property⟩,
    (q1 d k w.val).property⟩
  invFun w :=
    let v := (q1 d k).symm ⟨w.val.val, w.property⟩
    ⟨v, (qh v).mp (by
      dsimp only [v]
      rw [Equiv.apply_symm_apply]
      exact w.val.property)⟩
  left_inv w := Subtype.ext ((q1 d k).symm_apply_apply w.val)
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    have h := (q1 d k).apply_symm_apply ⟨w.val.val, w.property⟩
    exact congrArg (fun x => x.val) h

private noncomputable def qq (d k : ℕ) [NeZero d] [NeZero (2 * d)] :
    Fin 2 × Pairs d k ≃ {q : Pairs (2 * d) k // (d : ZMod (2 * d)) ∈ q6 q.val.2} := by
  let f : Fin 2 × Pairs d k → {q : Pairs (2 * d) k // (d : ZMod (2 * d)) ∈ q6 q.val.2} :=
    fun a =>
      let c := q4 d (a.1, a.2.val.1)
      let w := q1 d k a.2.val.2
      ⟨⟨(c, w.val), (q7 _ _).mpr (by
        dsimp only [c]
        rw [q2]
        exact a.2.property)⟩, w.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    have hc : (a.1, a.2.val.1) = (b.1, b.2.val.1) :=
      (q4 d).injective (congrArg (fun q => q.val.val.1) h)
    have hw : a.2.val.2 = b.2.val.2 :=
      (q1 d k).injective (Subtype.ext (congrArg (fun q => q.val.val.2) h))
    have hb : a.1 = b.1 := congrArg (fun x : Fin 2 × ZMod d => x.1) hc
    have hr : a.2.val.1 = b.2.val.1 := congrArg (fun x : Fin 2 × ZMod d => x.2) hc
    exact Prod.ext hb (Subtype.ext (Prod.ext hr hw))
  · intro ⟨⟨⟨c, w⟩, hc⟩, hw⟩
    obtain ⟨⟨b, a⟩, rfl⟩ := (q4 d).surjective c
    obtain ⟨v, hv⟩ := (q1 d k).surjective ⟨w, hw⟩
    have hv' : (q1 d k v).val = w := congrArg Subtype.val hv
    have hf' : Fix (q1 d k v).val (q4 d (b, a)) := by
      rwa [hv']
    have hf : Fix v a := by
      simpa only [q2] using (q7 v _).mp hf'
    exact ⟨(b, ⟨(a, v), hf⟩), Subtype.ext (Subtype.ext (Prod.ext rfl hv'))⟩

private theorem qy (m k : ℕ) :
    (T (2 ^ (m + 1)) k : ℤ) =
      (q5 (2 ^ (m + 1)) k : ℤ) - 2 * (q5 (2 ^ m) k : ℤ) + (T (2 ^ m) k : ℤ) := by
  let : NeZero (2 ^ m) := ⟨by positivity⟩
  let : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  rw [show (2 ^ (m + 1) : ℕ) = 2 * 2 ^ m by rw [pow_succ, mul_comm]]
  rw [qf _ qe,
    ← Nat.card_congr (qq (2 ^ m) k),
    ← Nat.card_congr (qt (2 ^ m) k),
    Nat.card_prod, Nat.card_fin, ← q5, ← qv]
  push_cast
  rfl

private def qa (k s : ℕ) : ℤ :=
  (2 : ℤ) ^ s * (k : ℤ) ^ (2 ^ s)

private theorem q9 (m k : ℕ) :
    (q5 (2 ^ (m + 1)) k : ℤ) = ((k : ℤ) + 1) * qa k m := by
  let : NeZero (2 ^ m) := ⟨by positivity⟩
  let : NeZero (2 * 2 ^ m) := ⟨by positivity⟩
  rw [show (2 ^ (m + 1) : ℕ) = 2 * 2 ^ m by rw [pow_succ, mul_comm], qz]
  unfold qa
  push_cast
  ring

private theorem qp (m k : ℕ) :
    (T (2 ^ (m + 1)) k : ℤ) =
      1 + ((k : ℤ) + 1) * (qa k m - 1 - ∑ s ∈ Finset.range m, qa k s) := by
  induction m with
  | zero =>
    rw [qy, q9, pow_zero, qE, T_one]
    simp [qa]
    ring
  | succ m ih =>
    rw [qy, q9 (m + 1), q9 m, ih, Finset.sum_range_succ]
    ring

private theorem qD (m k : ℕ) (hm : 1 ≤ m) :
    (T (2 ^ m) k : ℤ) =
      1 + ((k : ℤ) + 1) *
        ((2 : ℤ) ^ (m - 1) * (k : ℤ) ^ (2 ^ (m - 1)) - 1 -
          ∑ s ∈ Finset.range (m - 1), (2 : ℤ) ^ s * (k : ℤ) ^ (2 ^ s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa only [Nat.succ_sub_one, qa] using qp m k

end OMA.A284873

theorem OMA.solution : type_of% @OMA.S_oeis_a284873.main := by
  constructor
  · intro p k hp ho _
    exact A284873.qC p k hp ho
  · intro m k hm _
    exact A284873.qD m k hm
