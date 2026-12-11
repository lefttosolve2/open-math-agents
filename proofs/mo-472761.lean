import OMAStatements.S_mo_472761

/-!
# Proof of MO-472761: Single-Sentence vs. Countable-Set Löwenheim–Skolem Properties

This file proves `OMA.S_mo_472761.main` with zero extra imports beyond
`OMAStatements.S_mo_472761`.
-/

namespace OMA.P_mo_472761

open OMA.S_mo_472761

open Classical

/-! ## Section 1: Countability, finiteness, bijections, and pairing -/

private def pairNat (m n : Nat) : Nat :=
  (m + n) * (m + n + 1) / 2 + m

private lemma two_mul_tri (s : Nat) : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
  induction s with
  | zero => rfl
  | succ k ih =>
      have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
        have h1 : (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        rw [h1, Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      rw [h, Nat.add_mul_div_left _ _ (Nat.succ_pos 1), Nat.mul_add, ih]

private lemma pairNat_inj {m₁ n₁ m₂ n₂ : Nat} (h : pairNat m₁ n₁ = pairNat m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ := by
  dsimp [pairNat] at h
  have h2 : (m₁ + n₁) * (m₁ + n₁ + 1) + 2 * m₁ = (m₂ + n₂) * (m₂ + n₂ + 1) + 2 * m₂ := by
    have := congrArg (2 * ·) h
    rw [Nat.mul_add 2, Nat.mul_add 2, two_mul_tri, two_mul_tri] at this
    exact this
  have hsum : m₁ + n₁ = m₂ + n₂ := by
    rcases Nat.lt_trichotomy (m₁ + n₁) (m₂ + n₂) with hlt | heq | hgt
    · exfalso
      have hle : m₁ + n₁ + 1 ≤ m₂ + n₂ := hlt
      have h1 : (m₁ + n₁) * (m₁ + n₁ + 1) + 2 * m₁ < (m₁ + n₁ + 1) * (m₁ + n₁ + 2) := by
        have hmul : (m₁ + n₁ + 1) * (m₁ + n₁ + 2) =
            (m₁ + n₁) * (m₁ + n₁ + 1) + 2 * (m₁ + n₁ + 1) := by
          have := Nat.mul_add (m₁ + n₁ + 1) (m₁ + n₁) 2
          rw [Nat.mul_comm (m₁ + n₁ + 1) (m₁ + n₁), Nat.mul_comm (m₁ + n₁ + 1) 2] at this
          exact this
        omega
      have h2' : (m₁ + n₁ + 1) * (m₁ + n₁ + 2) ≤ (m₂ + n₂) * (m₂ + n₂ + 1) :=
        Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
      omega
    · exact heq
    · exfalso
      have hle : m₂ + n₂ + 1 ≤ m₁ + n₁ := hgt
      have h1 : (m₂ + n₂) * (m₂ + n₂ + 1) + 2 * m₂ < (m₂ + n₂ + 1) * (m₂ + n₂ + 2) := by
        have hmul : (m₂ + n₂ + 1) * (m₂ + n₂ + 2) =
            (m₂ + n₂) * (m₂ + n₂ + 1) + 2 * (m₂ + n₂ + 1) := by
          have := Nat.mul_add (m₂ + n₂ + 1) (m₂ + n₂) 2
          rw [Nat.mul_comm (m₂ + n₂ + 1) (m₂ + n₂), Nat.mul_comm (m₂ + n₂ + 1) 2] at this
          exact this
        omega
      have h2' : (m₂ + n₂ + 1) * (m₂ + n₂ + 2) ≤ (m₁ + n₁) * (m₁ + n₁ + 1) :=
        Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
      omega
  rw [hsum] at h2
  exact ⟨by omega, by omega⟩

private noncomputable def unpair (c : Nat) : Nat × Nat :=
  if h : ∃ p : Nat × Nat, pairNat p.1 p.2 = c then Classical.choose h else (0, 0)

private lemma unpair_pairNat (m n : Nat) : unpair (pairNat m n) = (m, n) := by
  unfold unpair
  have hex : ∃ p : Nat × Nat, pairNat p.1 p.2 = pairNat m n := ⟨(m, n), rfl⟩
  rw [dif_pos hex]
  rcases pairNat_inj (Classical.choose_spec hex) with ⟨h1, h2⟩
  exact Prod.ext h1 h2

private def encodeTuple : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, t => pairNat (t ⟨0, Nat.zero_lt_succ _⟩) (encodeTuple (fun i => t ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

private lemma encodeTuple_inj : ∀ {m : Nat} {t₁ t₂ : Fin m → Nat},
    encodeTuple t₁ = encodeTuple t₂ → t₁ = t₂
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | m + 1, t₁, t₂, h => by
      rcases pairNat_inj h with ⟨h0, htail_enc⟩
      have htail : (fun i : Fin m => t₁ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) =
          (fun i : Fin m => t₂ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) :=
        encodeTuple_inj htail_enc
      funext k
      rcases k with ⟨val, hlt⟩
      cases val with
      | zero => exact h0
      | succ j => exact congrFun htail ⟨j, Nat.lt_of_succ_lt_succ hlt⟩

private noncomputable def decodeTuple (m : Nat) (c : Nat) : Fin m → Nat :=
  if h : ∃ t : Fin m → Nat, encodeTuple t = c then Classical.choose h else fun _ => 0

private lemma decodeTuple_encodeTuple {m : Nat} (t : Fin m → Nat) :
    decodeTuple m (encodeTuple t) = t := by
  unfold decodeTuple
  have hex : ∃ t' : Fin m → Nat, encodeTuple t' = encodeTuple t := ⟨t, rfl⟩
  rw [dif_pos hex]
  exact encodeTuple_inj (Classical.choose_spec hex)

private def bijRefl (α : Type) : Bijection α α where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def bijSymm {α β : Type} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

private def bijTrans {α β γ : Type} (e₁ : Bijection α β) (e₂ : Bijection β γ) :
    Bijection α γ where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  invFun := fun c => e₁.invFun (e₂.invFun c)
  left_inv := fun a => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by rw [e₁.right_inv, e₂.right_inv]

private lemma bij_toFun_inj {α β : Type} (e : Bijection α β) : Function.Injective e.toFun := by
  intro a₁ a₂ h
  have := congrArg e.invFun h
  rw [e.left_inv, e.left_inv] at this
  exact this

private lemma countable_of_bij {α β : Type} (e : Bijection α β) (h : IsCountable α) :
    IsCountable β := by
  rcases h with ⟨f, hf⟩
  refine ⟨fun b => f (e.invFun b), fun b₁ b₂ heq => ?_⟩
  have h1 := hf heq
  have h2 := congrArg e.toFun h1
  rw [e.right_inv, e.right_inv] at h2
  exact h2

private lemma countable_fin (n : Nat) : IsCountable (Fin n) :=
  ⟨fun i => i.1, fun _ _ h => Fin.ext h⟩

private lemma countable_of_finite {α : Type} (h : IsFinite α) : IsCountable α := by
  rcases h with ⟨_, f, hf⟩
  exact ⟨fun a => (f a).1, fun _ _ heq => hf (Fin.ext heq)⟩

private lemma not_countable_nat_bool : ¬IsCountable (Nat → Bool) := by
  rintro ⟨f, hf⟩
  let g : Nat → Bool := fun n =>
    if h : ∃ s : Nat → Bool, f s = n then !(Classical.choose h n) else false
  have hex : ∃ s : Nat → Bool, f s = f g := ⟨g, rfl⟩
  have hchoose : Classical.choose hex = g := hf (Classical.choose_spec hex)
  have hgn : g (f g) = !(g (f g)) := by
    show (if h : ∃ s : Nat → Bool, f s = f g then !(Classical.choose h (f g)) else false) = !(g (f g))
    rw [dif_pos hex, hchoose]
  cases hval : g (f g) with
  | true => rw [hval] at hgn; cases hgn
  | false => rw [hval] at hgn; cases hgn

private lemma no_inj_fin_succ_fin :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ¬Function.Injective f
  | 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f, hf => by
      let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      let g : Fin (n + 1) → Fin n := fun i =>
        let fi := f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        if h : fi.1 = n then
          ⟨(f last).1, by
            have hne : f last ≠ fi := fun heq => by
              have hv : n + 1 = i.1 := congrArg Fin.val (hf heq)
              have hi2 := i.2
              omega
            have hlt := (f last).2
            have hne' : (f last).1 ≠ n := fun hv => hne (Fin.ext (hv.trans h.symm))
            omega⟩
        else
          ⟨fi.1, by have := fi.2; omega⟩
      have hg : Function.Injective g := by
        intro i j hij
        dsimp [g] at hij
        by_cases hi : (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩).1 = n <;>
        by_cases hj : (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 = n
        · have heq : f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ = f ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
            Fin.ext (hi.trans hj.symm)
          exact Fin.ext (Fin.mk.inj (hf heq))
        · rw [dif_pos hi, dif_neg hj] at hij
          have hv : n + 1 = j.1 := Fin.mk.inj (hf (Fin.ext (Fin.mk.inj hij)))
          have hj2 := j.2
          omega
        · rw [dif_neg hi, dif_pos hj] at hij
          have hv : i.1 = n + 1 := Fin.mk.inj (hf (Fin.ext (Fin.mk.inj hij)))
          have hi2 := i.2
          omega
        · rw [dif_neg hi, dif_neg hj] at hij
          exact Fin.ext (Fin.mk.inj (hf (Fin.ext (Fin.mk.inj hij))))
      exact no_inj_fin_succ_fin n g hg

private lemma not_bij_fin_of_ne {m n : Nat} (hne : m ≠ n) :
    ¬Nonempty (Bijection (Fin m) (Fin n)) := by
  rintro ⟨e⟩
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · have hinj : Function.Injective (fun i : Fin (m + 1) => e.invFun ⟨i.1, Nat.lt_of_lt_of_le i.2 hlt⟩) := by
      intro i j hij
      have h1 := congrArg e.toFun hij
      rw [e.right_inv, e.right_inv] at h1
      exact Fin.ext (Fin.mk.inj h1)
    exact no_inj_fin_succ_fin m _ hinj
  · exact hne heq
  · have hinj : Function.Injective (fun i : Fin (n + 1) => e.toFun ⟨i.1, Nat.lt_of_lt_of_le i.2 hgt⟩) := by
      intro i j hij
      exact Fin.ext (Fin.mk.inj (bij_toFun_inj e hij))
    exact no_inj_fin_succ_fin n _ hinj

private lemma not_finite_of_nat_inj {α : Type} (f : Nat → α) (hf : Function.Injective f) :
    ¬IsFinite α := by
  rintro ⟨n, g, hg⟩
  refine no_inj_fin_succ_fin n (fun i : Fin (n + 1) => g (f i.1)) ?_
  intro i j hij
  exact Fin.ext (hf (hg hij))

private lemma exists_not_mem_list {α : Type} (hinf : ¬IsFinite α) (l : List α) :
    ∃ a : α, a ∉ l := by
  apply Classical.byContradiction
  intro hall
  have hmem : ∀ a : α, a ∈ l := fun a =>
    Classical.byContradiction fun hna => hall ⟨a, hna⟩
  have hidx : ∀ a : α, ∃ i : Fin l.length, l[i.1]'i.2 = a := by
    intro a
    have h := hmem a
    clear hall hmem hinf
    induction l with
    | nil => cases h
    | cons x xs ih =>
        cases h with
        | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
        | tail _ hxs =>
            rcases ih hxs with ⟨⟨k, hk⟩, hval⟩
            exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, hval⟩
  refine hinf ⟨l.length, fun a => Classical.choose (hidx a), fun a₁ a₂ heq => ?_⟩
  dsimp only at heq
  have h1 := Classical.choose_spec (hidx a₁)
  have h2 := Classical.choose_spec (hidx a₂)
  rw [heq] at h1
  exact h1.symm.trans h2

private noncomputable def growList {α : Type} (hinf : ¬IsFinite α) : Nat → List α
  | 0 => []
  | n + 1 => growList hinf n ++ [Classical.choose (exists_not_mem_list hinf (growList hinf n))]

private noncomputable def seqOfNotFinite {α : Type} (hinf : ¬IsFinite α) (n : Nat) : α :=
  Classical.choose (exists_not_mem_list hinf (growList hinf n))

private lemma mem_growList_of_lt {α : Type} (hinf : ¬IsFinite α) :
    ∀ {m n : Nat}, m < n → seqOfNotFinite hinf m ∈ growList hinf n := by
  intro m n hlt
  induction n with
  | zero => omega
  | succ k ih =>
      show seqOfNotFinite hinf m ∈ growList hinf k ++ [seqOfNotFinite hinf k]
      rw [List.mem_append]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hmk | rfl
      · exact Or.inl (ih hmk)
      · exact Or.inr (List.mem_singleton_self _)

private lemma seqOfNotFinite_inj {α : Type} (hinf : ¬IsFinite α) :
    Function.Injective (seqOfNotFinite hinf) := by
  intro m n h
  rcases Nat.lt_trichotomy m n with hlt | heq | hgt
  · exfalso
    have hmem : seqOfNotFinite hinf m ∈ growList hinf n := mem_growList_of_lt hinf hlt
    rw [h] at hmem
    exact Classical.choose_spec (exists_not_mem_list hinf (growList hinf n)) hmem
  · exact heq
  · exfalso
    have hmem : seqOfNotFinite hinf n ∈ growList hinf m := mem_growList_of_lt hinf hgt
    rw [← h] at hmem
    exact Classical.choose_spec (exists_not_mem_list hinf (growList hinf m)) hmem

private noncomputable def enumOfCountable {α : Type} (hc : IsCountable α) (n : Nat) : Option α :=
  let f := Classical.choose hc
  if h : ∃ a : α, f a = n then some (Classical.choose h) else none

private lemma enumOfCountable_surj {α : Type} (hc : IsCountable α) (a : α) :
    ∃ n : Nat, enumOfCountable hc n = some a := by
  let f := Classical.choose hc
  have hf : Function.Injective f := Classical.choose_spec hc
  refine ⟨f a, ?_⟩
  unfold enumOfCountable
  have hex : ∃ a' : α, f a' = f a := ⟨a, rfl⟩
  rw [dif_pos hex]
  exact congrArg some (hf (Classical.choose_spec hex))

private lemma exists_min_nat (P : Nat → Prop) (h : ∃ n : Nat, P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, k < m → ¬P k := by
  rcases h with ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases Classical.em (∃ k, k < n ∧ P k) with
      | inl hlt =>
          rcases hlt with ⟨k, hkn, hk⟩
          exact ih k hkn hk
      | inr hno =>
          exact ⟨n, hn, fun k hkn hpk => hno ⟨k, hkn, hpk⟩⟩

private lemma exists_ge_of_not_finite {α : Type} (e : α → Nat) (he : Function.Injective e)
    (hinf : ¬IsFinite α) (b : Nat) : ∃ k : Nat, b ≤ k ∧ ∃ a : α, e a = k := by
  apply Classical.byContradiction
  intro hno
  refine hinf ⟨b, fun a => ⟨e a, ?_⟩, fun a₁ a₂ h => he (congrArg Fin.val h)⟩
  apply Classical.byContradiction
  intro hge
  exact hno ⟨e a, Nat.le_of_not_lt hge, a, rfl⟩

private lemma bij_nat_of_countable_not_finite {α : Type} (hc : IsCountable α) (hinf : ¬IsFinite α) :
    Nonempty (Bijection α Nat) := by
  rcases hc with ⟨e, he⟩
  let hmin_ex : ∀ b : Nat, ∃ m : Nat, (b ≤ m ∧ ∃ a : α, e a = m) ∧
      ∀ k : Nat, k < m → ¬(b ≤ k ∧ ∃ a : α, e a = k) :=
    fun b => exists_min_nat (fun k => b ≤ k ∧ ∃ a : α, e a = k) (exists_ge_of_not_finite e he hinf b)
  let nextVal : Nat → Nat := fun b => Classical.choose (hmin_ex b)
  let enum : Nat → Nat := Nat.rec (nextVal 0) (fun _ prev => nextVal (prev + 1))
  have hspec : ∀ b, b ≤ nextVal b ∧ ∃ a : α, e a = nextVal b :=
    fun b => (Classical.choose_spec (hmin_ex b)).1
  have hmin : ∀ b k, k < nextVal b → ¬(b ≤ k ∧ ∃ a : α, e a = k) :=
    fun b => (Classical.choose_spec (hmin_ex b)).2
  have henum_mem : ∀ n, ∃ a : α, e a = enum n := by
    intro n
    cases n with
    | zero => exact (hspec 0).2
    | succ k => exact (hspec (enum k + 1)).2
  have henum_step : ∀ n, enum n < enum (n + 1) := by
    intro n
    exact (hspec (enum n + 1)).1
  have henum_mono : ∀ {m n}, m < n → enum m < enum n := by
    intro m n hlt
    induction n with
    | zero => omega
    | succ k ih =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hmk | rfl
        · exact Nat.lt_trans (ih hmk) (henum_step k)
        · exact henum_step m
  have henum_inj : Function.Injective enum := by
    intro m n h
    rcases Nat.lt_trichotomy m n with hlt | heq | hgt
    · exact False.elim (Nat.lt_irrefl _ (h ▸ henum_mono hlt))
    · exact heq
    · exact False.elim (Nat.lt_irrefl _ (h ▸ henum_mono hgt))
  have henum_ge : ∀ n, n ≤ enum n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (henum_step k)
  have henum_cov : ∀ n k, k < enum n → (∃ a : α, e a = k) → ∃ m, m < n ∧ enum m = k := by
    intro n
    induction n with
    | zero =>
        intro k hk hex
        exact False.elim (hmin 0 k hk ⟨Nat.zero_le k, hex⟩)
    | succ r ih =>
        intro k hk hex
        rcases Nat.lt_trichotomy k (enum r) with hlt | heq | hgt
        · rcases ih k hlt hex with ⟨m, hm, hmk⟩
          exact ⟨m, Nat.lt_succ_of_lt hm, hmk⟩
        · exact ⟨r, Nat.lt_succ_self r, heq.symm⟩
        · exact False.elim (hmin (enum r + 1) k hk ⟨hgt, hex⟩)
  have hsurj : ∀ a : α, ∃ n : Nat, enum n = e a := by
    intro a
    have hlt : e a < enum (e a + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self (e a)) (henum_ge (e a + 1))
    rcases henum_cov (e a + 1) (e a) hlt ⟨a, rfl⟩ with ⟨m, _, hm⟩
    exact ⟨m, hm⟩
  refine ⟨{
    toFun := fun a => Classical.choose (hsurj a)
    invFun := fun n => Classical.choose (henum_mem n)
    left_inv := fun a => by
      have h1 : e (Classical.choose (henum_mem (Classical.choose (hsurj a)))) =
          enum (Classical.choose (hsurj a)) :=
        Classical.choose_spec (henum_mem (Classical.choose (hsurj a)))
      have h2 : enum (Classical.choose (hsurj a)) = e a := Classical.choose_spec (hsurj a)
      exact he (h1.trans h2)
    right_inv := fun n => by
      have h1 : enum (Classical.choose (hsurj (Classical.choose (henum_mem n)))) =
          e (Classical.choose (henum_mem n)) :=
        Classical.choose_spec (hsurj (Classical.choose (henum_mem n)))
      have h2 : e (Classical.choose (henum_mem n)) = enum n :=
        Classical.choose_spec (henum_mem n)
      exact henum_inj (h1.trans h2)
  }⟩

/-! ## Section 2: Part 1 — Boolean-closed abstract logic separating LS1 from LSCountable -/

private inductive BoolSent : Type where
  | sigma : Nat → BoolSent
  | neg : BoolSent → BoolSent
  | conj : BoolSent → BoolSent → BoolSent

private def boolEval {τ : RelVocab} (M : RelStruct τ) : BoolSent → Prop
  | BoolSent.sigma i =>
      ¬IsCountable M.Dom ∨ ∃ j : Nat, i ≤ j ∧ Nonempty (Bijection M.Dom (Fin j))
  | BoolSent.neg φ => ¬boolEval M φ
  | BoolSent.conj φ ψ => boolEval M φ ∧ boolEval M ψ

private lemma boolEval_iso_inv {τ : RelVocab} {M N : RelStruct τ}
    (hiso : Nonempty (StructIso M N)) : ∀ φ : BoolSent, boolEval M φ ↔ boolEval N φ := by
  rcases hiso with ⟨iso⟩
  intro φ
  induction φ with
  | sigma i =>
      constructor
      · rintro (hunc | ⟨j, hij, ⟨e⟩⟩)
        · exact Or.inl (fun hc => hunc (countable_of_bij (bijSymm iso.toBij) hc))
        · exact Or.inr ⟨j, hij, ⟨bijTrans (bijSymm iso.toBij) e⟩⟩
      · rintro (hunc | ⟨j, hij, ⟨e⟩⟩)
        · exact Or.inl (fun hc => hunc (countable_of_bij iso.toBij hc))
        · exact Or.inr ⟨j, hij, ⟨bijTrans iso.toBij e⟩⟩
  | neg ψ ih =>
      exact not_congr ih
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
      exact and_congr ih₁ ih₂

private def schweberLogic : AbstractLogic where
  Sentence := fun _ => BoolSent
  models := fun M φ => boolEval M φ
  iso_invariant := fun hiso φ => boolEval_iso_inv hiso φ

private def maxIdx : BoolSent → Nat
  | BoolSent.sigma i => i + 1
  | BoolSent.neg φ => maxIdx φ
  | BoolSent.conj φ ψ => max (maxIdx φ) (maxIdx ψ)

private lemma boolEval_agree_uncountable_fin {τ : RelVocab} (M : RelStruct τ)
    (hunc : ¬IsCountable M.Dom) (N : Nat) :
    ∀ φ : BoolSent, maxIdx φ ≤ N →
      (boolEval M φ ↔ boolEval (⟨Fin N, fun _ _ => False⟩ : RelStruct τ) φ) := by
  intro φ hle
  induction φ with
  | sigma i =>
      have hi : i ≤ N := Nat.le_of_succ_le hle
      constructor
      · intro _
        exact Or.inr ⟨N, hi, ⟨bijRefl (Fin N)⟩⟩
      · intro _
        exact Or.inl hunc
  | neg ψ ih =>
      exact not_congr (ih hle)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
      have h1 : maxIdx ψ₁ ≤ N := Nat.le_trans (Nat.le_max_left _ _) hle
      have h2 : maxIdx ψ₂ ≤ N := Nat.le_trans (Nat.le_max_right _ _) hle
      exact and_congr (ih₁ h1) (ih₂ h2)

private def emptyVocab : RelVocab where
  Sym := Empty
  arity := fun r => r.elim

private lemma part1_separation :
    ∃ (L : AbstractLogic),
      HasBooleanOps L ∧
      HasLS1 L ∧
      ¬HasLSCountable L ∧
      ∃ (τ : RelVocab) (T : Nat → L.Sentence τ),
        (∃ M : RelStruct τ, ∀ n : Nat, L.models M (T n)) ∧
        HasCountableFiniteSubmodels L T ∧
        ¬∃ M : RelStruct τ, IsCountable M.Dom ∧ ∀ n : Nat, L.models M (T n) := by
  refine ⟨schweberLogic, ?_, ?_, ?_, emptyVocab, BoolSent.sigma, ?_, ?_, ?_⟩
  · intro τ
    exact ⟨fun φ => ⟨BoolSent.neg φ, fun _ => Iff.rfl⟩,
      fun φ ψ => ⟨BoolSent.conj φ ψ, fun _ => Iff.rfl⟩⟩
  · intro τ φ ⟨M, hM⟩
    by_cases hc : IsCountable M.Dom
    · exact ⟨M, hc, hM⟩
    · let MN : RelStruct τ := ⟨Fin (maxIdx φ), fun _ _ => False⟩
      refine ⟨MN, countable_fin (maxIdx φ), ?_⟩
      exact (boolEval_agree_uncountable_fin M hc (maxIdx φ) φ (Nat.le_refl _)).mp hM
  · intro hls
    have hsat : ∃ M : RelStruct emptyVocab, ∀ n : Nat, schweberLogic.models M (BoolSent.sigma n) :=
      ⟨⟨Nat → Bool, fun r => r.elim⟩, fun _ => Or.inl not_countable_nat_bool⟩
    rcases hls emptyVocab BoolSent.sigma hsat with ⟨M, hc, hM⟩
    rcases hM 0 with hunc | ⟨j₀, _, ⟨e₀⟩⟩
    · exact hunc hc
    · rcases hM (j₀ + 1) with hunc | ⟨j₁, hj, ⟨e₁⟩⟩
      · exact hunc hc
      · exact not_bij_fin_of_ne (by omega : j₀ ≠ j₁) ⟨bijTrans (bijSymm e₀) e₁⟩
  · exact ⟨⟨Nat → Bool, fun r => r.elim⟩, fun _ => Or.inl not_countable_nat_bool⟩
  · intro N
    refine ⟨⟨Fin N, fun r => r.elim⟩, countable_fin N, fun n hn => ?_⟩
    exact Or.inr ⟨N, Nat.le_of_lt hn, ⟨bijRefl (Fin N)⟩⟩
  · rintro ⟨M, hc, hM⟩
    rcases hM 0 with hunc | ⟨j₀, _, ⟨e₀⟩⟩
    · exact hunc hc
    · rcases hM (j₀ + 1) with hunc | ⟨j₁, hj, ⟨e₁⟩⟩
      · exact hunc hc
      · exact not_bij_fin_of_ne (by omega : j₀ ≠ j₁) ⟨bijTrans (bijSymm e₀) e₁⟩

/-! ## Section 3: Part 2 — Equivalence LS1 ↔ ConstOnInfinite ↔ LSCountable for FO(Q) -/

private def binVocab : RelVocab where
  Sym := Unit
  arity := fun _ => 2

private def rAtom {I : Type} {n : Nat} (a b : Fin n) : FOQFormula binVocab I n :=
  FOQFormula.rel () (fun k => if k.1 = 0 then a else b)

private def fAll {τ : RelVocab} {I : Type} {n : Nat} (φ : FOQFormula τ I (n + 1)) :
    FOQFormula τ I n :=
  FOQFormula.neg (FOQFormula.ex (FOQFormula.neg φ))

private def fImp {τ : RelVocab} {I : Type} {n : Nat} (φ ψ : FOQFormula τ I n) :
    FOQFormula τ I n :=
  FOQFormula.neg (FOQFormula.conj φ (FOQFormula.neg ψ))

private def thetaInf (I : Type) : FOQSentence binVocab I :=
  let fNonempty : FOQSentence binVocab I :=
    FOQFormula.ex (FOQFormula.eq ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
  let fIrrefl : FOQSentence binVocab I :=
    fAll (FOQFormula.neg (rAtom ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩))
  let fTrans : FOQSentence binVocab I :=
    fAll (fAll (fAll
      (fImp
        (FOQFormula.conj
          (rAtom ⟨2, by omega⟩ ⟨1, by omega⟩)
          (rAtom ⟨1, by omega⟩ ⟨0, by omega⟩))
        (rAtom ⟨2, by omega⟩ ⟨0, by omega⟩))))
  let fSerial : FOQSentence binVocab I :=
    fAll (FOQFormula.ex (rAtom ⟨1, by omega⟩ ⟨0, by omega⟩))
  FOQFormula.conj fNonempty (FOQFormula.conj fIrrefl (FOQFormula.conj fTrans fSerial))

private def relOfBin (M : RelStruct binVocab) (x y : M.Dom) : Prop :=
  M.interp () (fun k => if k.1 = 0 then x else y)

private lemma foqSat_fAll {τ : RelVocab} {I : Type} (Q : I → CardQuantifier) (M : RelStruct τ)
    {n : Nat} (env : Fin n → M.Dom) (φ : FOQFormula τ I (n + 1)) :
    foqSat Q M env (fAll φ) ↔ ∀ a : M.Dom, foqSat Q M (extendEnv a env) φ := by
  dsimp [fAll, foqSat]
  constructor
  · intro h a
    exact Classical.byContradiction fun hna => h ⟨a, hna⟩
  · rintro h ⟨a, hna⟩
    exact hna (h a)

private lemma foqSat_fImp {τ : RelVocab} {I : Type} (Q : I → CardQuantifier) (M : RelStruct τ)
    {n : Nat} (env : Fin n → M.Dom) (φ ψ : FOQFormula τ I n) :
    foqSat Q M env (fImp φ ψ) ↔ (foqSat Q M env φ → foqSat Q M env ψ) := by
  dsimp [fImp, foqSat]
  constructor
  · intro h hp
    exact Classical.byContradiction fun hnq => h ⟨hp, hnq⟩
  · rintro h ⟨hp, hnq⟩
    exact hnq (h hp)

private lemma foqSat_rAtom {I : Type} (Q : I → CardQuantifier) (M : RelStruct binVocab)
    {n : Nat} (env : Fin n → M.Dom) (a b : Fin n) :
    foqSat Q M env (rAtom a b) ↔ relOfBin M (env a) (env b) := by
  have hfun : (fun k : Fin 2 => env (if k.1 = 0 then a else b)) =
      (fun k : Fin 2 => if k.1 = 0 then env a else env b) := by
    funext k
    by_cases hk : k.1 = 0 <;> simp [hk]
  show M.interp () (fun k : Fin 2 => env (if k.1 = 0 then a else b)) ↔
    M.interp () (fun k : Fin 2 => if k.1 = 0 then env a else env b)
  rw [hfun]

private lemma thetaInf_iff {I : Type} (Q : I → CardQuantifier) (M : RelStruct binVocab) :
    foqModels Q M (thetaInf I) ↔
      (Nonempty M.Dom ∧
       (∀ x : M.Dom, ¬relOfBin M x x) ∧
       (∀ x y z : M.Dom, relOfBin M x y → relOfBin M y z → relOfBin M x z) ∧
       (∀ x : M.Dom, ∃ y : M.Dom, relOfBin M x y)) := by
  unfold foqModels thetaInf
  dsimp only [foqSat]
  rw [foqSat_fAll, foqSat_fAll, foqSat_fAll]
  constructor
  · rintro ⟨⟨a, _⟩, hirr, htr, hser⟩
    refine ⟨⟨a⟩, ?_, ?_, ?_⟩
    · intro x
      have hx := hirr x
      dsimp [foqSat] at hx
      rw [foqSat_rAtom] at hx
      exact hx
    · intro x y z hxy hyz
      have h1 := htr x
      rw [foqSat_fAll] at h1
      have h2 := h1 y
      rw [foqSat_fAll] at h2
      have h3 := h2 z
      rw [foqSat_fImp] at h3
      dsimp only [foqSat] at h3
      rw [foqSat_rAtom, foqSat_rAtom, foqSat_rAtom] at h3
      exact h3 ⟨hxy, hyz⟩
    · intro x
      rcases hser x with ⟨y, hy⟩
      rw [foqSat_rAtom] at hy
      exact ⟨y, hy⟩
  · rintro ⟨⟨a⟩, hirr, htr, hser⟩
    refine ⟨⟨a, rfl⟩, ?_, ?_, ?_⟩
    · intro x
      dsimp [foqSat]
      rw [foqSat_rAtom]
      exact hirr x
    · intro x
      rw [foqSat_fAll]
      intro y
      rw [foqSat_fAll]
      intro z
      rw [foqSat_fImp]
      dsimp only [foqSat]
      rw [foqSat_rAtom, foqSat_rAtom, foqSat_rAtom]
      rintro ⟨hxy, hyz⟩
      exact htr x y z hxy hyz
    · intro x
      rcases hser x with ⟨y, hy⟩
      refine ⟨y, ?_⟩
      rw [foqSat_rAtom]
      exact hy

private lemma not_finite_of_thetaInf {I : Type} (Q : I → CardQuantifier) (M : RelStruct binVocab)
    (h : foqModels Q M (thetaInf I)) : ¬IsFinite M.Dom := by
  rcases (thetaInf_iff Q M).mp h with ⟨⟨a₀⟩, hirr, htr, hser⟩
  let seq : Nat → M.Dom := Nat.rec a₀ (fun _ x => Classical.choose (hser x))
  have hstep : ∀ n, relOfBin M (seq n) (seq (n + 1)) :=
    fun n => Classical.choose_spec (hser (seq n))
  have hrel : ∀ {m n}, m < n → relOfBin M (seq m) (seq n) := by
    intro m n hlt
    induction n with
    | zero => omega
    | succ k ih =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hmk | rfl
        · exact htr _ _ _ (ih hmk) (hstep k)
        · exact hstep m
  have hinj : Function.Injective seq := by
    intro m n heq
    rcases Nat.lt_trichotomy m n with hlt | hmeq | hgt
    · have hr := hrel hlt
      rw [heq] at hr
      exact False.elim (hirr _ hr)
    · exact hmeq
    · have hr := hrel hgt
      rw [heq] at hr
      exact False.elim (hirr _ hr)
  exact not_finite_of_nat_inj seq hinj

private lemma exists_thetaInf_struct {I : Type} (Q : I → CardQuantifier)
    (α : Type) (hinf : ¬IsFinite α) :
    ∃ M : RelStruct binVocab, M.Dom = α ∧ foqModels Q M (thetaInf I) := by
  let f : Nat → α := seqOfNotFinite hinf
  have hf : Function.Injective f := seqOfNotFinite_inj hinf
  let R : α → α → Prop := fun x y =>
    (∃ m n : Nat, f m = x ∧ f n = y ∧ m < n) ∨
    ((¬∃ m : Nat, f m = x) ∧ ∃ n : Nat, f n = y)
  let M : RelStruct binVocab := {
    Dom := α
    interp := fun _ v => R (v ⟨0, Nat.zero_lt_succ 1⟩) (v ⟨1, Nat.lt_succ_self 1⟩)
  }
  refine ⟨M, rfl, (thetaInf_iff Q M).mpr ⟨⟨f 0⟩, ?_, ?_, ?_⟩⟩
  · intro x hx
    rcases hx with ⟨m, n, hm, hn, hlt⟩ | ⟨hno, n, hn⟩
    · have := hf (hm.trans hn.symm)
      omega
    · exact hno ⟨n, hn⟩
  · intro x y z hxy hyz
    rcases hxy with ⟨m₁, n₁, hm₁, hn₁, hlt₁⟩ | ⟨hno, n₁, hn₁⟩
    · rcases hyz with ⟨m₂, n₂, hm₂, hn₂, hlt₂⟩ | ⟨hno₂, _, _⟩
      · have heq : n₁ = m₂ := hf (hn₁.trans hm₂.symm)
        exact Or.inl ⟨m₁, n₂, hm₁, hn₂, by omega⟩
      · exact False.elim (hno₂ ⟨n₁, hn₁⟩)
    · rcases hyz with ⟨_, n₂, _, hn₂, _⟩ | ⟨hno₂, _, _⟩
      · exact Or.inr ⟨hno, n₂, hn₂⟩
      · exact False.elim (hno₂ ⟨n₁, hn₁⟩)
  · intro x
    by_cases hx : ∃ m : Nat, f m = x
    · rcases hx with ⟨m, hm⟩
      exact ⟨f (m + 1), Or.inl ⟨m, m + 1, hm, rfl, Nat.lt_succ_self m⟩⟩
    · exact ⟨f 0, Or.inr ⟨hx, 0, rfl⟩⟩

private lemma quant_eq_self_iff {τ : RelVocab} {I : Type} (Q : I → CardQuantifier)
    (M : RelStruct τ) (i : I) :
    foqModels Q M (FOQFormula.quant i (FOQFormula.eq ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)) ↔
      (Q i).holds M.Dom := by
  let e : Bijection {a : M.Dom // a = a} M.Dom := {
    toFun := fun x => x.1
    invFun := fun a => ⟨a, rfl⟩
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun _ => rfl
  }
  exact (Q i).bij_inv ⟨e⟩

private lemma foq_constOnInfinite_of_ls1 {I : Type} (Q : I → CardQuantifier)
    (hls1 : FOQHasLS1 Q) : ∀ i : I, (Q i).ConstOnInfinite := by
  intro i α hinf
  let qDom : FOQSentence binVocab I :=
    FOQFormula.quant i (FOQFormula.eq ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
  constructor
  · intro hα
    apply Classical.byContradiction
    intro hnat
    rcases exists_thetaInf_struct Q α hinf with ⟨M, rfl, hM⟩
    have hsat : ∃ N : RelStruct binVocab, foqModels Q N (FOQFormula.conj (thetaInf I) qDom) :=
      ⟨M, hM, (quant_eq_self_iff Q M i).mpr hα⟩
    rcases hls1 binVocab (FOQFormula.conj (thetaInf I) qDom) hsat with ⟨N, hcN, hNinf, hNq⟩
    have hinfN : ¬IsFinite N.Dom := not_finite_of_thetaInf Q N hNinf
    have hbij : Nonempty (Bijection N.Dom Nat) := bij_nat_of_countable_not_finite hcN hinfN
    exact hnat (((Q i).bij_inv hbij).mp ((quant_eq_self_iff Q N i).mp hNq))
  · intro hnat
    apply Classical.byContradiction
    intro hα
    rcases exists_thetaInf_struct Q α hinf with ⟨M, rfl, hM⟩
    have hsat : ∃ N : RelStruct binVocab,
        foqModels Q N (FOQFormula.conj (thetaInf I) (FOQFormula.neg qDom)) :=
      ⟨M, hM, fun h => hα ((quant_eq_self_iff Q M i).mp h)⟩
    rcases hls1 binVocab (FOQFormula.conj (thetaInf I) (FOQFormula.neg qDom)) hsat with
      ⟨N, hcN, hNinf, hNq⟩
    have hinfN : ¬IsFinite N.Dom := not_finite_of_thetaInf Q N hNinf
    have hbij : Nonempty (Bijection N.Dom Nat) := bij_nat_of_countable_not_finite hcN hinfN
    exact hNq ((quant_eq_self_iff Q N i).mpr (((Q i).bij_inv hbij).mpr hnat))

/-! ### Skolem hull for `FO(Q)` when every `Q i` is constant on infinite types -/

private def subformulas {τ : RelVocab} {I : Type} :
    ∀ {m : Nat}, FOQFormula τ I m → List (Σ k : Nat, FOQFormula τ I k)
  | m, φ@(FOQFormula.eq _ _) => [⟨m, φ⟩]
  | m, φ@(FOQFormula.rel _ _) => [⟨m, φ⟩]
  | m, φ@(FOQFormula.neg ψ) => ⟨m, φ⟩ :: subformulas ψ
  | m, φ@(FOQFormula.conj ψ₁ ψ₂) => ⟨m, φ⟩ :: (subformulas ψ₁ ++ subformulas ψ₂)
  | m, φ@(FOQFormula.ex ψ) => ⟨m, φ⟩ :: subformulas ψ
  | m, φ@(FOQFormula.quant _ ψ) => ⟨m, φ⟩ :: subformulas ψ

private lemma mem_self_subformulas {τ : RelVocab} {I : Type} {m : Nat} (φ : FOQFormula τ I m) :
    ⟨m, φ⟩ ∈ subformulas φ := by
  cases φ <;> exact List.mem_cons_self

private lemma mem_subformulas_of_mem_sub {τ : RelVocab} {I : Type}
    {m k : Nat} {φ : FOQFormula τ I m} {ψ : FOQFormula τ I k}
    (h : ⟨m, φ⟩ ∈ subformulas ψ) :
    ∀ x ∈ subformulas φ, x ∈ subformulas ψ := by
  induction ψ with
  | eq _ _ =>
      intro x hx
      cases h with
      | head => exact hx
      | tail _ hnil => cases hnil
  | rel _ _ =>
      intro x hx
      cases h with
      | head => exact hx
      | tail _ hnil => cases hnil
  | neg θ ih =>
      intro x hx
      cases h with
      | head => exact hx
      | tail _ hmem => exact List.mem_cons_of_mem _ (ih hmem x hx)
  | conj θ₁ θ₂ ih₁ ih₂ =>
      intro x hx
      cases h with
      | head => exact hx
      | tail _ hmem =>
          rcases List.mem_append.mp hmem with h1 | h2
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ h1 x hx))
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ h2 x hx))
  | ex θ ih =>
      intro x hx
      cases h with
      | head => exact hx
      | tail _ hmem => exact List.mem_cons_of_mem _ (ih hmem x hx)
  | quant _ θ ih =>
      intro x hx
      cases h with
      | head => exact hx
      | tail _ hmem => exact List.mem_cons_of_mem _ (ih hmem x hx)

private lemma list_mem_iff_getElem? {α : Type} (l : List α) (x : α) :
    x ∈ l ↔ ∃ idx : Nat, l[idx]? = some x := by
  induction l with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨idx, h⟩; cases idx <;> cases h
  | cons y ys ih =>
      constructor
      · intro h
        cases h with
        | head => exact ⟨0, rfl⟩
        | tail _ hys =>
            rcases ih.mp hys with ⟨idx, hidx⟩
            exact ⟨idx + 1, hidx⟩
      · rintro ⟨idx, hidx⟩
        cases idx with
        | zero =>
            injection hidx with heq
            rw [heq]
            exact List.mem_cons_self
        | succ k =>
            exact List.mem_cons_of_mem _ (ih.mpr ⟨k, hidx⟩)

private lemma foq_lsCountable_of_constOnInfinite {I : Type} (Q : I → CardQuantifier)
    (hconst : ∀ i : I, (Q i).ConstOnInfinite) : FOQHasLSCountable Q := by
  intro τ T ⟨M, hM⟩
  by_cases hcM : IsCountable M.Dom
  · exact ⟨M, hcM, hM⟩
  · have hinfM : ¬IsFinite M.Dom := fun hfin => hcM (countable_of_finite hfin)
    have hneM : Nonempty M.Dom := ⟨seqOfNotFinite hinfM 0⟩
    let d₀ : M.Dom := Classical.choice hneM
    let allSub : Nat → Option (Σ k : Nat, FOQFormula τ I k) := fun code =>
      let (r, idx) := unpair code
      (subformulas (T r))[idx]?
    let skolemStep : (Nat → M.Dom) → (Nat → M.Dom) := fun A code =>
      let (tag, rest) := unpair code
      match tag with
      | 0 => A rest
      | 1 =>
        let (subCode, rest2) := unpair rest
        let (tupCode, witIdx) := unpair rest2
        match allSub subCode with
        | some ⟨m, FOQFormula.ex θ⟩ =>
            let env : Fin m → M.Dom := fun j => A (decodeTuple m tupCode j)
            if h : ∃ a : M.Dom, foqSat Q M (extendEnv a env) θ then
              Classical.choose h
            else d₀
        | some ⟨m, FOQFormula.quant _ θ⟩ =>
            let env : Fin m → M.Dom := fun j => A (decodeTuple m tupCode j)
            if hfin : IsFinite {a : M.Dom // foqSat Q M (extendEnv a env) θ} then
              match enumOfCountable (countable_of_finite hfin) witIdx with
              | some x => x.1
              | none => d₀
            else
              (seqOfNotFinite hfin witIdx).1
        | _ => d₀
      | _ => d₀
    let chain : Nat → Nat → M.Dom := Nat.rec (fun _ => d₀) (fun _ prev => skolemStep prev)
    have hchain_step : ∀ k n, chain (k + 1) (pairNat 0 n) = chain k n := by
      intro k n
      show skolemStep (chain k) (pairNat 0 n) = chain k n
      dsimp [skolemStep]
      rw [unpair_pairNat]
      rfl
    have hchain_mono : ∀ {k₁ k₂}, k₁ ≤ k₂ → ∀ n, ∃ n', chain k₂ n' = chain k₁ n := by
      intro k₁ k₂ hle
      induction k₂ with
      | zero =>
          have hk : k₁ = 0 := Nat.eq_zero_of_le_zero hle
          subst hk
          intro n
          exact ⟨n, rfl⟩
      | succ r ih =>
          intro n
          rcases Nat.lt_or_eq_of_le hle with hlt | rfl
          · rcases ih (Nat.le_of_lt_succ hlt) n with ⟨n', hn'⟩
            exact ⟨pairNat 0 n', (hchain_step r n').trans hn'⟩
          · exact ⟨n, rfl⟩
    let N : RelStruct τ := {
      Dom := {a : M.Dom // ∃ k n : Nat, chain k n = a}
      interp := fun r v => M.interp r (fun j => (v j).1)
    }
    have hcN : IsCountable N.Dom := by
      refine ⟨fun x => pairNat (Classical.choose x.2) (Classical.choose (Classical.choose_spec x.2)),
        fun x y heq => ?_⟩
      rcases pairNat_inj heq with ⟨hk_eq, hn_eq⟩
      have hkx := Classical.choose_spec (Classical.choose_spec x.2)
      have hky := Classical.choose_spec (Classical.choose_spec y.2)
      apply Subtype.ext
      rw [← hkx, ← hky]
      exact congrArg₂ chain hk_eq hn_eq
    have htuple_sync : ∀ {m : Nat} (env : Fin m → N.Dom),
        ∃ (K : Nat) (t : Fin m → Nat), ∀ j : Fin m, chain K (t j) = (env j).1 := by
      intro m
      induction m with
      | zero =>
          intro _
          exact ⟨0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      | succ m ih =>
          intro env
          rcases ih (fun j : Fin m => env ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with ⟨K₁, t₁, ht₁⟩
          rcases (env ⟨m, Nat.lt_succ_self m⟩).2 with ⟨K₂, n₂, hn₂⟩
          let K := max K₁ K₂
          have h1 : ∀ j : Fin m, ∃ n', chain K n' = (env ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 := fun j => by
            rcases hchain_mono (Nat.le_max_left K₁ K₂) (t₁ j) with ⟨n', hn'⟩
            exact ⟨n', hn'.trans (ht₁ j)⟩
          rcases hchain_mono (Nat.le_max_right K₁ K₂) n₂ with ⟨n₂', hn₂'⟩
          refine ⟨K, fun j => if hj : j.1 < m then Classical.choose (h1 ⟨j.1, hj⟩) else n₂', ?_⟩
          intro j
          dsimp only
          by_cases hj : j.1 < m
          · rw [dif_pos hj]
            exact Classical.choose_spec (h1 ⟨j.1, hj⟩)
          · rw [dif_neg hj]
            have hj2 : j.1 < m + 1 := j.2
            have hjeq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by show j.1 = m; omega)
            rw [hjeq]
            exact hn₂'.trans hn₂
    have helem : ∀ {m : Nat} (ψ : FOQFormula τ I m),
        (∃ r : Nat, ⟨m, ψ⟩ ∈ subformulas (T r)) →
        ∀ (env : Fin m → N.Dom),
          foqSat Q N env ψ ↔ foqSat Q M (fun j => (env j).1) ψ := by
      intro m ψ
      induction ψ with
      | eq a b =>
          intro _ env
          dsimp [foqSat]
          exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      | rel r args =>
          intro _ _
          exact Iff.rfl
      | neg θ ih =>
          intro ⟨r, hr⟩ env
          have hsub : ∃ r', ⟨_, θ⟩ ∈ subformulas (T r') :=
            ⟨r, mem_subformulas_of_mem_sub hr _ (List.mem_cons_of_mem _ (mem_self_subformulas θ))⟩
          exact not_congr (ih hsub env)
      | conj θ₁ θ₂ ih₁ ih₂ =>
          intro ⟨r, hr⟩ env
          have hsub₁ : ∃ r', ⟨_, θ₁⟩ ∈ subformulas (T r') :=
            ⟨r, mem_subformulas_of_mem_sub hr _
              (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_self_subformulas θ₁)))⟩
          have hsub₂ : ∃ r', ⟨_, θ₂⟩ ∈ subformulas (T r') :=
            ⟨r, mem_subformulas_of_mem_sub hr _
              (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_self_subformulas θ₂)))⟩
          exact and_congr (ih₁ hsub₁ env) (ih₂ hsub₂ env)
      | ex θ ih =>
          intro ⟨r, hr⟩ env
          have hsub : ∃ r', ⟨_, θ⟩ ∈ subformulas (T r') :=
            ⟨r, mem_subformulas_of_mem_sub hr _ (List.mem_cons_of_mem _ (mem_self_subformulas θ))⟩
          have hext : ∀ (b : N.Dom),
              (fun j => (extendEnv b env j).1) = extendEnv b.1 (fun j => (env j).1) := by
            intro b
            funext k
            rcases k with ⟨val, hlt⟩
            cases val <;> rfl
          constructor
          · rintro ⟨b, hb⟩
            refine ⟨b.1, ?_⟩
            have := (ih hsub (extendEnv b env)).mp hb
            rwa [hext b] at this
          · rintro ⟨a, ha⟩
            rcases (list_mem_iff_getElem? (subformulas (T r)) _).mp hr with ⟨idx, hidx⟩
            rcases htuple_sync env with ⟨K, t, ht⟩
            let subCode := pairNat r idx
            let tupCode := encodeTuple t
            let code := pairNat 1 (pairNat subCode (pairNat tupCode 0))
            have hsubCode : allSub subCode = some ⟨_, FOQFormula.ex θ⟩ := by
              dsimp [allSub, subCode]
              rw [unpair_pairNat]
              exact hidx
            have henv_eq : (fun j => chain K (decodeTuple _ tupCode j)) = (fun j => (env j).1) := by
              funext j
              rw [decodeTuple_encodeTuple]
              exact ht j
            have hex_wit : ∃ a' : M.Dom,
                foqSat Q M (extendEnv a' (fun j => chain K (decodeTuple _ tupCode j))) θ := by
              rw [henv_eq]
              exact ⟨a, ha⟩
            have hchain_eq : chain (K + 1) code = Classical.choose hex_wit := by
              show skolemStep (chain K) code = Classical.choose hex_wit
              dsimp [skolemStep, code]
              rw [unpair_pairNat]
              dsimp only
              rw [unpair_pairNat, unpair_pairNat, hsubCode]
              dsimp only
              rw [dif_pos hex_wit]
              rfl
            let b : N.Dom := ⟨Classical.choose hex_wit, ⟨K + 1, code, hchain_eq⟩⟩
            refine ⟨b, (ih hsub (extendEnv b env)).mpr ?_⟩
            rw [hext b]
            have hspec := Classical.choose_spec hex_wit
            exact Eq.mp (congrArg (fun e => foqSat Q M (extendEnv (Classical.choose hex_wit) e) θ) henv_eq) hspec
      | quant i θ ih =>
          intro ⟨r, hr⟩ env
          have hsub : ∃ r', ⟨_, θ⟩ ∈ subformulas (T r') :=
            ⟨r, mem_subformulas_of_mem_sub hr _ (List.mem_cons_of_mem _ (mem_self_subformulas θ))⟩
          have hext : ∀ (b : N.Dom),
              (fun j => (extendEnv b env j).1) = extendEnv b.1 (fun j => (env j).1) := by
            intro b
            funext k
            rcases k with ⟨val, hlt⟩
            cases val <;> rfl
          have hiff_pt : ∀ (b : N.Dom),
              foqSat Q N (extendEnv b env) θ ↔ foqSat Q M (extendEnv b.1 (fun j => (env j).1)) θ := by
            intro b
            have := ih hsub (extendEnv b env)
            rwa [hext b] at this
          rcases (list_mem_iff_getElem? (subformulas (T r)) _).mp hr with ⟨idx, hidx⟩
          rcases htuple_sync env with ⟨K, t, ht⟩
          let subCode := pairNat r idx
          let tupCode := encodeTuple t
          have hsubCode : allSub subCode = some ⟨_, FOQFormula.quant i θ⟩ := by
            dsimp [allSub, subCode]
            rw [unpair_pairNat]
            exact hidx
          have henv_eq : (fun j => chain K (decodeTuple _ tupCode j)) = (fun j => (env j).1) := by
            funext j
            rw [decodeTuple_encodeTuple]
            exact ht j
          dsimp [foqSat]
          by_cases hfin : IsFinite {a : M.Dom // foqSat Q M (extendEnv a (fun j => (env j).1)) θ}
          · have hfin' : IsFinite {a : M.Dom // foqSat Q M (extendEnv a (fun j => chain K (decodeTuple _ tupCode j))) θ} := by
              rw [henv_eq]
              exact hfin
            have hall_in_N : ∀ (a : M.Dom), foqSat Q M (extendEnv a (fun j => (env j).1)) θ →
                ∃ k n : Nat, chain k n = a := by
              intro a ha
              have ha' : foqSat Q M (extendEnv a (fun j => chain K (decodeTuple _ tupCode j))) θ := by
                rw [henv_eq]
                exact ha
              rcases enumOfCountable_surj (countable_of_finite hfin') ⟨a, ha'⟩ with ⟨witIdx, hwit⟩
              let code := pairNat 1 (pairNat subCode (pairNat tupCode witIdx))
              refine ⟨K + 1, code, ?_⟩
              show skolemStep (chain K) code = a
              dsimp [skolemStep, code]
              rw [unpair_pairNat]
              dsimp only
              rw [unpair_pairNat, unpair_pairNat, hsubCode]
              dsimp only
              rw [dif_pos hfin', hwit]
              rfl
            let eBij : Bijection
                {b : N.Dom // foqSat Q N (extendEnv b env) θ}
                {a : M.Dom // foqSat Q M (extendEnv a (fun j => (env j).1)) θ} := {
              toFun := fun x => ⟨x.1.1, (hiff_pt x.1).mp x.2⟩
              invFun := fun y =>
                ⟨⟨y.1, hall_in_N y.1 y.2⟩, (hiff_pt ⟨y.1, hall_in_N y.1 y.2⟩).mpr y.2⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
            }
            exact (Q i).bij_inv ⟨eBij⟩
          · have hfin' : ¬IsFinite {a : M.Dom // foqSat Q M (extendEnv a (fun j => chain K (decodeTuple _ tupCode j))) θ} := by
              rw [henv_eq]
              exact hfin
            let g : Nat → {b : N.Dom // foqSat Q N (extendEnv b env) θ} := fun witIdx =>
              let y := seqOfNotFinite hfin' witIdx
              let code := pairNat 1 (pairNat subCode (pairNat tupCode witIdx))
              have hmem : chain (K + 1) code = y.1 := by
                show skolemStep (chain K) code = y.1
                dsimp [skolemStep, code]
                rw [unpair_pairNat]
                dsimp only
                rw [unpair_pairNat, unpair_pairNat, hsubCode]
                dsimp only
                rw [dif_neg hfin']
                rfl
              have hy : foqSat Q M (extendEnv y.1 (fun j => (env j).1)) θ :=
                Eq.mp (congrArg (fun e => foqSat Q M (extendEnv y.1 e) θ) henv_eq) y.2
              ⟨⟨y.1, ⟨K + 1, code, hmem⟩⟩, (hiff_pt ⟨y.1, ⟨K + 1, code, hmem⟩⟩).mpr hy⟩
            have hg_inj : Function.Injective g := by
              intro w₁ w₂ heq
              have hval : (seqOfNotFinite hfin' w₁).1 = (seqOfNotFinite hfin' w₂).1 :=
                congrArg (fun x => x.1.1) heq
              exact seqOfNotFinite_inj hfin' (Subtype.ext hval)
            have hinfN : ¬IsFinite {b : N.Dom // foqSat Q N (extendEnv b env) θ} :=
              not_finite_of_nat_inj g hg_inj
            exact (hconst i _ hinfN).trans (hconst i _ hfin).symm
    refine ⟨N, hcN, fun n => ?_⟩
    have hmem : ⟨0, T n⟩ ∈ subformulas (T n) := mem_self_subformulas (T n)
    have hiff := helem (T n) ⟨n, hmem⟩ (fun k => Fin.elim0 k)
    have hfun : (fun k : Fin 0 => (Fin.elim0 k : N.Dom).1) = (fun k : Fin 0 => Fin.elim0 k) :=
      funext fun k => Fin.elim0 k
    rw [hfun] at hiff
    exact hiff.mpr (hM n)

private lemma part2_monadic_card_quantifiers :
    ∀ (I : Type) (Q : I → CardQuantifier),
      (FOQHasLS1 Q ↔ (∀ i : I, (Q i).ConstOnInfinite)) ∧
      (FOQHasLS1 Q ↔ FOQHasLSCountable Q) := by
  intro I Q
  have h1 : FOQHasLS1 Q → ∀ i : I, (Q i).ConstOnInfinite := foq_constOnInfinite_of_ls1 Q
  have h2 : (∀ i : I, (Q i).ConstOnInfinite) → FOQHasLSCountable Q :=
    foq_lsCountable_of_constOnInfinite Q
  have h3 : FOQHasLSCountable Q → FOQHasLS1 Q := fun hls τ φ ⟨M, hM⟩ => by
    rcases hls τ (fun _ => φ) ⟨M, fun _ => hM⟩ with ⟨N, hcN, hN⟩
    exact ⟨N, hcN, hN 0⟩
  exact ⟨⟨h1, fun hc => h3 (h2 hc)⟩, ⟨fun hls1 => h2 (h1 hls1), h3⟩⟩

/-! ## Section 4: Part 3 — Countable-conjunction closure -/

private lemma part3_countable_conj :
    ∀ (L : AbstractLogic),
      HasCountableConj L → HasLS1 L → HasLSCountable L := by
  intro L hconj hls1 τ T ⟨M, hM⟩
  rcases hconj τ T with ⟨ψ, hψ⟩
  rcases hls1 τ ψ ⟨M, (hψ M).mpr hM⟩ with ⟨N, hcN, hN⟩
  exact ⟨N, hcN, (hψ N).mp hN⟩

end OMA.P_mo_472761

theorem OMA.solution : type_of% @OMA.S_mo_472761.main :=
  ⟨OMA.P_mo_472761.part1_separation,
   OMA.P_mo_472761.part2_monadic_card_quantifiers,
   OMA.P_mo_472761.part3_countable_conj⟩
