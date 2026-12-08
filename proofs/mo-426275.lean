import OMAStatements.S_mo_426275
import Mathlib.Data.Fin.Tuple.Basic

-- Proof of mo-426275: Both AD_{omega_1} and AD_{P(R)} are inconsistent with first-order Zermelo
-- set theory Z alone (without the Axiom Schema of Replacement and without the Axiom of Choice).

namespace MO426275Proof
open OMA.S_mo_426275
open scoped Classical
private abbrev ZM {V : Type u} := @IsZermeloModel V
private abbrev RH {V : Type u} := @RelHolds V
private abbrev BH {V : Type u} := @BinOpHolds V
private abbrev OP {V : Type u} := @IsOrderedPair V
private abbrev Fn {V : Type u} := @IsFunc V
private abbrev Sub {V : Type u} := @IsSubset V
private abbrev SWO {V : Type u} := @IsStrictWellOrder V
private abbrev Cnt {V : Type u} := @IsCountableSet V
private abbrev Rst {V : Type u} := @IsRestriction V
private abbrev ScS {V : Type u} := @IsSuccSet V
private abbrev EvO {V : Type u} := @IsEvenInOmega V
private abbrev CPr {V : Type u} := @IsCartesianProd V
private abbrev PSt {V : Type u} := @IsPowerSet V
private abbrev ESt {V : Type u} := @IsEmptySet V
private abbrev UPr {V : Type u} := @IsUnorderedPair V
private abbrev USt {V : Type u} := @IsUnionSet V
private abbrev HAD {V : Type u} := @HoldsAD V
private abbrev COF {V : Type u} := @IsCompleteOrderedField V
private lemma byC {P : Prop} (h : ¬ P → False) : P := Classical.byContradiction h
private lemma exF {P : Prop} (h : False) : P := False.elim h
universe u
private def renameF : ∀ {m n : ℕ}, SetFormula m → (Fin m → Fin n) → SetFormula n
  | _, _, .eq i j, σ => .eq (σ i) (σ j)
  | _, _, .mem i j, σ => .mem (σ i) (σ j)
  | _, _, .falsum, _ => .falsum
  | _, _, .imp φ ψ, σ => .imp (renameF φ σ) (renameF ψ σ)
  | _, _, .all φ, σ =>
      .all (renameF φ (Fin.cases 0 (fun i => (σ i).succ)))
private lemma holds_renameF {V : Type u} (E : V → V → Prop) : ∀ {m n : ℕ} (φ : SetFormula m) (σ :
  Fin m → Fin n) (env : Fin n → V), (renameF φ σ).Holds E env ↔ φ.Holds E (fun i => env (σ i))
  | _, _, .eq _ _, _, _ => Iff.rfl
  | _, _, .mem _ _, _, _ => Iff.rfl
  | _, _, .falsum, _, _ => Iff.rfl
  | _, _, .imp φ ψ, σ, env => by
      change (renameF φ σ).Holds E env → (renameF ψ σ).Holds E env ↔ φ.Holds E (fun i => env (σ i))
        → ψ.Holds E (fun i => env (σ i))
      rw [holds_renameF E φ σ env, holds_renameF E ψ σ env]
  | _, _, .all φ, σ, env => by
      change (∀ x : V, (renameF φ _).Holds E (Fin.cons x env)) ↔ ∀ x : V, φ.Holds E (Fin.cons x
        (fun i => env (σ i)))
      refine forall_congr' fun x => ?_
      rw [holds_renameF E φ _ (Fin.cons x env)]
      have heq : (fun j => (Fin.cons x env : Fin (_ + 1) → V) (Fin.cases (0 : Fin (_ + 1)) (fun i
        => (σ i).succ) j)) = Fin.cons x (fun i => env (σ i)) := by
        funext j
        refine Fin.cases ?_ ?_ j
        · rfl
        · intro i; rfl
      rw [heq]
private def joinEnv {V : Type u} {k m : ℕ} (xs : Fin k → V) (ps : Fin m → V) (i : Fin (k + m)) : V
  := if h : i.1 < k then xs ⟨i.1, h⟩ else ps ⟨i.1 - k, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt
  h) i.2⟩
private lemma joinEnv_left {V : Type u} {k m : ℕ} (xs : Fin k → V) (ps : Fin m → V) (i : Fin k) :
  joinEnv xs ps ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right k m)⟩ = xs i := dif_pos i.2
private lemma joinEnv_right {V : Type u} {k m : ℕ} (xs : Fin k → V) (ps : Fin m → V) (j : Fin m) :
  joinEnv xs ps ⟨k + j.1, Nat.add_lt_add_left j.2 k⟩ = ps j := by
  unfold joinEnv; rw [dif_neg (Nat.not_lt.mpr (Nat.le_add_right k j.1))]
  exact congrArg ps (Fin.ext (Nat.add_sub_cancel_left k j.1))
private lemma joinEnv_cons {V : Type u} {k m : ℕ} (x : V) (xs : Fin k → V) (ps : Fin m → V) (i :
  Fin (k + 1 + m)) : joinEnv (Fin.cons x xs) ps i =
      (Fin.cons x (joinEnv xs ps) : Fin (k + m + 1) → V) ⟨i.1, by omega⟩ := by
  rcases i with ⟨v, hv⟩
  cases v with
  | zero =>
    unfold joinEnv; rw [dif_pos (Nat.zero_lt_succ k)]
    rfl
  | succ t =>
    have hs : (⟨t + 1, by omega⟩ : Fin (k + m + 1)) =
        (⟨t, by omega⟩ : Fin (k + m)).succ := rfl
    rw [hs, Fin.cons_succ]; unfold joinEnv; by_cases ht : t < k
    · rw [dif_pos (Nat.succ_lt_succ ht), dif_pos ht]; rfl
    · rw [dif_neg (by dsimp only; omega), dif_neg ht]
      refine congrArg ps (Fin.ext ?_); dsimp only; omega
private def FOD {V : Type u} (E : V → V → Prop) (k : ℕ) (P : (Fin k → V) → Prop) : Prop := ∃ (m :
  ℕ) (φ : SetFormula (k + m)) (ps : Fin m → V), ∀ xs : Fin k → V, φ.Holds E (joinEnv xs ps) ↔ P xs
private def FOT {V : Type u} (k : ℕ) (t : (Fin k → V) → V) : Prop := (∃ i : Fin k, ∀ xs : Fin k →
  V, t xs = xs i) ∨ (∃ c : V, ∀ xs : Fin k → V, t xs = c)
private lemma fv {V : Type u} {k : ℕ} (i : Fin k) : FOT k (fun xs : Fin k → V => xs i) := .inl ⟨i,
  fun _ => rfl⟩
private abbrev z0 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 0) := fv 0
private abbrev z1 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 1) := fv 1
private abbrev z2 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 2) := fv 2
private abbrev z3 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 3) := fv 3
private abbrev z4 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 4) := fv 4
private abbrev z5 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 5) := fv 5
private abbrev z6 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 6) := fv 6
private abbrev z7 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 7) := fv 7
private abbrev z8 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 8) := fv 8
private abbrev z9 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 9) := fv 9
private abbrev z10 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 10) := fv 10
private abbrev z11 {n : ℕ} : FOT (n + 1) (fun xs : Fin (n + 1) → V => xs 11) := fv 11
private lemma fc {V : Type u} {k : ℕ} (c : V) : FOT k (fun _ : Fin k → V => c) := .inr ⟨c, fun _ =>
  rfl⟩
private lemma ft_head {V : Type u} {k : ℕ} : FOT (k + 1) (fun xs : Fin (k + 1) → V => xs 0) := fv 0
private lemma FOT.wk {V : Type u} {k : ℕ} {t : (Fin k → V) → V} (ht : FOT k t) : FOT (k + 1) (fun
  xs : Fin (k + 1) → V => t (fun j => xs j.succ)) := by
  rcases ht with ⟨i, hi⟩ | ⟨c, hc⟩
  · exact .inl ⟨i.succ, fun xs => hi (fun j => xs j.succ)⟩
  · exact .inr ⟨c, fun xs => hc (fun j => xs j.succ)⟩
private lemma fo_congr {V : Type u} {E : V → V → Prop} {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FOD
  E k P) (h : ∀ xs, P xs ↔ Q xs) : FOD E k Q := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  exact ⟨m, φ, ps, fun xs => (hφ xs).trans (h xs)⟩
private lemma fo_false {V : Type u} {E : V → V → Prop} {k : ℕ} : FOD E k (fun _ => False) := ⟨0,
  .falsum, Fin.elim0, fun _ => Iff.rfl⟩
private lemma fI {V : Type u} {E : V → V → Prop} {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FOD E k
  P) (hQ : FOD E k Q) : FOD E k (fun xs => P xs → Q xs) := by
  rcases hP with ⟨m₁, φ, ps1, hφ⟩
  rcases hQ with ⟨m₂, ψ, ps₂, hψ⟩
  let ps : Fin (m₁ + m₂) → V := joinEnv ps1 ps₂
  let σ₁ : Fin (k + m₁) → Fin (k + (m₁ + m₂)) := fun i =>
    if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1, by omega⟩
  let σ₂ : Fin (k + m₂) → Fin (k + (m₁ + m₂)) := fun i =>
    if h : i.1 < k then ⟨i.1, by omega⟩ else ⟨k + m₁ + (i.1 - k), by omega⟩
  refine ⟨m₁ + m₂, .imp (renameF φ σ₁) (renameF ψ σ₂), ps, fun xs => ?_⟩
  change (renameF φ σ₁).Holds E (joinEnv xs ps) → (renameF ψ σ₂).Holds E (joinEnv xs ps) ↔ P xs → Q
    xs
  rw [holds_renameF E φ, holds_renameF E ψ]
  have he₁ : (fun i => joinEnv xs ps (σ₁ i)) = joinEnv xs ps1 := by
    funext i
    by_cases h : i.1 < k
    · dsimp only [σ₁, joinEnv]; rw [dif_pos h, dif_pos h, dif_pos h]
    · have hj : i.1 - k < m₁ := by omega
      dsimp only [σ₁, joinEnv, ps]; rw [dif_neg h, dif_neg h, dif_neg h, dif_pos hj]
  have he2 : (fun i => joinEnv xs ps (σ₂ i)) = joinEnv xs ps₂ := by
    funext i
    by_cases h : i.1 < k
    · dsimp only [σ₂, joinEnv]; rw [dif_pos h, dif_pos h, dif_pos h]
    · have h1 : ¬ (k + m₁ + (i.1 - k) < k) := by omega
      have h2 : ¬ (k + m₁ + (i.1 - k) - k < m₁) := by omega
      dsimp only [σ₂, joinEnv, ps]; rw [dif_neg h, dif_neg h, dif_neg h1, dif_neg h2]
      refine congrArg ps₂ (Fin.ext ?_); dsimp only; omega
  rw [he₁, he2, hφ xs, hψ xs]
private lemma fN {V : Type u} {E : V → V → Prop} {k : ℕ} {P : (Fin k → V) → Prop} (hP : FOD E k P)
  : FOD E k (fun xs => ¬ P xs) := fI hP fo_false
private lemma fo_true {V : Type u} {E : V → V → Prop} {k : ℕ} : FOD E k (fun _ => True) :=
  fo_congr (fN (E := E) (k := k) fo_false) (fun _ => by simp)
private lemma fO {V : Type u} {E : V → V → Prop} {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FOD E k
  P) (hQ : FOD E k Q) : FOD E k (fun xs => P xs ∨ Q xs) := fo_congr (fI (fN hP) hQ) (fun _ => ⟨fun
  h => Classical.byCases .inl (fun hn => .inr (h hn)), fun h hn => h.elim (fun hp => exF (hn hp))
  id⟩)
private lemma fA {V : Type u} {E : V → V → Prop} {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FOD E k
  P) (hQ : FOD E k Q) : FOD E k (fun xs => P xs ∧ Q xs) := fo_congr (fN (fI hP (fN hQ))) (fun _ =>
  ⟨fun h => ⟨byC fun hn => h fun hp => exF (hn hp), byC fun hnq => h fun _ => hnq⟩, fun ⟨hp, hq⟩ h
  => h hp hq⟩)
private lemma fE {V : Type u} {E : V → V → Prop} {k : ℕ} {P Q : (Fin k → V) → Prop} (hP : FOD E k
  P) (hQ : FOD E k Q) : FOD E k (fun xs => P xs ↔ Q xs) := fo_congr (fA (fI hP hQ) (fI hQ hP)) (fun
  _ => ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩)
private lemma fU {V : Type u} {E : V → V → Prop} {k : ℕ} {P : (Fin (k + 1) → V) → Prop} (hP : FOD E
  (k + 1) P) : FOD E k (fun xs => ∀ x : V, P (Fin.cons x xs)) := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  let σ : Fin (k + 1 + m) → Fin (k + m + 1) := fun i => ⟨i.1, by omega⟩
  refine ⟨m, .all (renameF φ σ), ps, fun xs => ?_⟩
  change (∀ x : V, (renameF φ σ).Holds E (Fin.cons x (joinEnv xs ps))) ↔ ∀ x : V, P (Fin.cons x xs)
  refine forall_congr' fun x => ?_
  rw [holds_renameF E φ]
  have hje : (fun i => (Fin.cons x (joinEnv xs ps) : Fin (k + m + 1) → V) (σ i)) = joinEnv
    (Fin.cons x xs) ps := by
    funext i; exact (joinEnv_cons x xs ps i).symm
  rw [hje, hφ (Fin.cons x xs)]
private lemma fX {V : Type u} {E : V → V → Prop} {k : ℕ} {P : (Fin (k + 1) → V) → Prop} (hP : FOD E
  (k + 1) P) : FOD E k (fun xs => ∃ x : V, P (Fin.cons x xs)) := fo_congr (fN (fU (fN hP))) (fun _
  => not_forall_not)
private lemma fQ {V : Type u} {E : V → V → Prop} {k : ℕ} {t₁ t₂ : (Fin k → V) → V} (h₁ : FOT k t₁)
  (h₂ : FOT k t₂) : FOD E k (fun xs => t₁ xs = t₂ xs) := by
  rcases h₁ with ⟨i1, hi1⟩ | ⟨c1, hc1⟩ <;> rcases h₂ with ⟨i₂, hi₂⟩ | ⟨c2, hc2⟩
  · refine ⟨0, .eq ⟨i1.1, by omega⟩ ⟨i₂.1, by omega⟩, Fin.elim0, fun xs => ?_⟩
    change joinEnv xs Fin.elim0 _ = joinEnv xs Fin.elim0 _ ↔ t₁ xs = t₂ xs
    rw [joinEnv_left, joinEnv_left, hi1 xs, hi₂ xs]
  · let j0 : Fin 1 := ⟨0, by omega⟩
    refine ⟨1, .eq ⟨i1.1, by omega⟩ ⟨k + j0.1, by omega⟩, fun _ => c2, fun xs => ?_⟩
    change joinEnv xs _ _ = joinEnv xs _ _ ↔ t₁ xs = t₂ xs
    rw [joinEnv_left, joinEnv_right xs _ j0, hi1 xs, hc2 xs]
  · let j0 : Fin 1 := ⟨0, by omega⟩
    refine ⟨1, .eq ⟨k + j0.1, by omega⟩ ⟨i₂.1, by omega⟩, fun _ => c1, fun xs => ?_⟩
    change joinEnv xs _ _ = joinEnv xs _ _ ↔ t₁ xs = t₂ xs
    rw [joinEnv_right xs _ j0, joinEnv_left, hc1 xs, hi₂ xs]
  · let ps2 : Fin 2 → V := Fin.cons c1 (fun _ => c2)
    let j0 : Fin 2 := ⟨0, by omega⟩
    let j1 : Fin 2 := ⟨1, by omega⟩
    refine ⟨2, .eq ⟨k + j0.1, by omega⟩ ⟨k + j1.1, by omega⟩, ps2, fun xs => ?_⟩
    change joinEnv xs ps2 _ = joinEnv xs ps2 _ ↔ t₁ xs = t₂ xs
    rw [joinEnv_right xs ps2 j0, joinEnv_right xs ps2 j1, hc1 xs, hc2 xs]; rfl
private lemma fM {V : Type u} {E : V → V → Prop} {k : ℕ} {t₁ t₂ : (Fin k → V) → V} (h₁ : FOT k t₁)
  (h₂ : FOT k t₂) : FOD E k (fun xs => E (t₁ xs) (t₂ xs)) := by
  rcases h₁ with ⟨i1, hi1⟩ | ⟨c1, hc1⟩ <;> rcases h₂ with ⟨i₂, hi₂⟩ | ⟨c2, hc2⟩
  · refine ⟨0, .mem ⟨i1.1, by omega⟩ ⟨i₂.1, by omega⟩, Fin.elim0, fun xs => ?_⟩
    change E (joinEnv xs Fin.elim0 _) (joinEnv xs Fin.elim0 _) ↔ E (t₁ xs) (t₂ xs)
    rw [joinEnv_left, joinEnv_left, hi1 xs, hi₂ xs]
  · let j0 : Fin 1 := ⟨0, by omega⟩
    refine ⟨1, .mem ⟨i1.1, by omega⟩ ⟨k + j0.1, by omega⟩, fun _ => c2, fun xs => ?_⟩
    change E (joinEnv xs _ _) (joinEnv xs _ _) ↔ E (t₁ xs) (t₂ xs)
    rw [joinEnv_left, joinEnv_right xs _ j0, hi1 xs, hc2 xs]
  · let j0 : Fin 1 := ⟨0, by omega⟩
    refine ⟨1, .mem ⟨k + j0.1, by omega⟩ ⟨i₂.1, by omega⟩, fun _ => c1, fun xs => ?_⟩
    change E (joinEnv xs _ _) (joinEnv xs _ _) ↔ E (t₁ xs) (t₂ xs)
    rw [joinEnv_right xs _ j0, joinEnv_left, hc1 xs, hi₂ xs]
  · let ps2 : Fin 2 → V := Fin.cons c1 (fun _ => c2)
    let j0 : Fin 2 := ⟨0, by omega⟩
    let j1 : Fin 2 := ⟨1, by omega⟩
    refine ⟨2, .mem ⟨k + j0.1, by omega⟩ ⟨k + j1.1, by omega⟩, ps2, fun xs => ?_⟩
    change E (joinEnv xs ps2 _) (joinEnv xs ps2 _) ↔ E (t₁ xs) (t₂ xs)
    rw [joinEnv_right xs ps2 j0, joinEnv_right xs ps2 j1, hc1 xs, hc2 xs]; rfl
private lemma fNe {V : Type u} {E : V → V → Prop} {k : ℕ} {t₁ t₂ : (Fin k → V) → V} (h₁ : FOT k t₁)
  (h₂ : FOT k t₂) : FOD E k (fun xs => t₁ xs ≠ t₂ xs) := fN (fQ h₁ h₂)
private lemma fBU {V : Type u} {E : V → V → Prop} {k : ℕ} {t : (Fin k → V) → V} (ht : FOT k t) {P :
  (Fin (k + 1) → V) → Prop} (hP : FOD E (k + 1) P) : FOD E k (fun xs => ∀ x : V, E x (t xs) → P
  (Fin.cons x xs)) := fU (fI (fM ft_head ht.wk) hP)
private lemma fBX {V : Type u} {E : V → V → Prop} {k : ℕ} {t : (Fin k → V) → V} (ht : FOT k t) {P :
  (Fin (k + 1) → V) → Prop} (hP : FOD E (k + 1) P) : FOD E k (fun xs => ∃ x : V, E x (t xs) ∧ P
  (Fin.cons x xs)) := fX (fA (fM ft_head ht.wk) hP)
private lemma zsep {V : Type u} {E : V → V → Prop} (J : ZM E) (a : V) {P : V → Prop} (hP : FOD E 1
  (fun xs => P (xs 0))) : ∃ s : V, ∀ z : V, E z s ↔ E z a ∧ P z := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  let σ : Fin (1 + m) → Fin (m + 1) := fun i => ⟨i.1, by omega⟩
  obtain ⟨s, hs⟩ := J.separation m (renameF φ σ) ps a
  refine ⟨s, fun z => (hs z).trans (and_congr_right fun _ => ?_)⟩
  rw [holds_renameF E φ]
  have heq : (fun i : Fin (1 + m) => (Fin.cons z ps : Fin (m + 1) → V) (σ i)) = joinEnv (fun _ :
    Fin 1 => z) ps := by
    funext i
    cases hi : i.1 with
    | zero =>
      have h0 : σ i = 0 := Fin.ext hi; rw [h0, Fin.cons_zero]
      unfold joinEnv; rw [dif_pos (by omega)]
    | succ t =>
      have hs' : σ i = (⟨t, by omega⟩ : Fin m).succ := Fin.ext hi
      rw [hs', Fin.cons_succ]
      unfold joinEnv; rw [dif_neg (by omega)]
      refine congrArg ps (Fin.ext ?_); dsimp only; omega
  rw [heq, hφ (fun _ => z)]
private noncomputable def sS {V : Type u} {E : V → V → Prop} (J : ZM E) (a : V) {P : V → Prop} (hP
  : FOD E 1 (fun xs => P (xs 0))) : V := Classical.choose (zsep J a hP)
private lemma mSp {V : Type u} {E : V → V → Prop} (J : ZM E) (a : V) {P : V → Prop} (hP : FOD E 1
  (fun xs => P (xs 0))) (z : V) : E z (sS J a hP) ↔ E z a ∧ P z := Classical.choose_spec (zsep J a
  hP) z
section BasicZermelo
variable {V : Type u} {E : V → V → Prop}
private lemma fo_isEmpty {k : ℕ} {t : (Fin k → V) → V} (ht : FOT k t) : FOD E k (fun xs => ESt E (t
  xs)) := fU (fN (fM ft_head ht.wk))
private lemma fo_isSub {k : ℕ} {a b : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k b) : FOD E k (fun
  xs => Sub E (a xs) (b xs)) := fU (fI (fM ft_head ha.wk) (fM ft_head hb.wk))
private lemma fUp {k : ℕ} {a b p : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k b) (hp : FOT k p) :
  FOD E k (fun xs => UPr E (a xs) (b xs) (p xs)) := fU (fE (fM ft_head hp.wk) (fO (fQ ft_head
  ha.wk) (fQ ft_head hb.wk)))
private lemma fOp {k : ℕ} {a b op : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k b) (hop : FOT k op)
  : FOD E k (fun xs => OP E (a xs) (b xs) (op xs)) := fX (fX (fA (fUp ha.wk.wk ha.wk.wk ft_head.wk)
  (fA (fUp ha.wk.wk hb.wk.wk ft_head) (fUp ft_head.wk ft_head hop.wk.wk))))
private lemma fSc {k : ℕ} {x sx : (Fin k → V) → V} (hx : FOT k x) (hsx : FOT k sx) : FOD E k (fun
  xs => ScS E (x xs) (sx xs)) := fU (fE (fM ft_head hsx.wk) (fO (fM ft_head hx.wk) (fQ ft_head
  hx.wk)))
private lemma fo_inductive {k : ℕ} {w : (Fin k → V) → V} (hw : FOT k w) : FOD E k (fun xs =>
  IsInductiveSet E (w xs)) := fA (fX (fA (fo_isEmpty ft_head) (fM ft_head hw.wk))) (fU (fI (fM
  ft_head hw.wk) (fX (fA (fSc ft_head.wk ft_head) (fM ft_head hw.wk.wk)))))
private lemma fEv {k : ℕ} {w n : (Fin k → V) → V} (hw : FOT k w) (hn : FOT k n) : FOD E k (fun xs
  => EvO E (w xs) (n xs)) := fA (fM hn hw) (fU (fI (fU (fI (fo_isEmpty ft_head) (fM ft_head
  ft_head.wk))) (fI (fU (fU (fU (fI (fM ft_head.wk.wk ft_head.wk.wk.wk) (fI (fSc ft_head.wk.wk
  ft_head.wk) (fI (fSc ft_head.wk ft_head) (fM ft_head ft_head.wk.wk.wk))))))) (fM hn.wk
  ft_head))))
private lemma fR {k : ℕ} {r x y : (Fin k → V) → V} (hr : FOT k r) (hx : FOT k x) (hy : FOT k y) :
  FOD E k (fun xs => RH E (r xs) (x xs) (y xs)) := fX (fA (fOp hx.wk hy.wk ft_head) (fM ft_head
  hr.wk))
private lemma fFn {k : ℕ} {f a b : (Fin k → V) → V} (hf : FOT k f) (ha : FOT k a) (hb : FOT k b) :
  FOD E k (fun xs => Fn E (f xs) (a xs) (b xs)) := fA (fU (fI (fM ft_head hf.wk) (fX (fX (fA (fM
  ft_head.wk ha.wk.wk.wk) (fA (fM ft_head hb.wk.wk.wk) (fOp ft_head.wk ft_head ft_head.wk.wk)))))))
  (fU (fI (fM ft_head ha.wk) (fA (fX (fR hf.wk.wk ft_head.wk ft_head)) (fU (fU (fI (fR hf.wk.wk.wk
  ft_head.wk.wk ft_head.wk) (fI (fR hf.wk.wk.wk ft_head.wk.wk ft_head) (fQ ft_head.wk
  ft_head))))))))
private lemma fo_isSurj {k : ℕ} {f a b : (Fin k → V) → V} (hf : FOT k f) (ha : FOT k a) (hb : FOT k
  b) : FOD E k (fun xs => IsSurjFunc E (f xs) (a xs) (b xs)) := fA (fFn hf ha hb) (fU (fI (fM
  ft_head hb.wk) (fX (fA (fM ft_head ha.wk.wk) (fR hf.wk.wk ft_head ft_head.wk)))))
private def IFn (E : V → V → Prop) (f a b : V) : Prop := Fn E f a b ∧ ∀ x1 x2 y : V, E x1 a → E x2
  a → RH E f x1 y → RH E f x2 y → x1 = x2
private def BFn (E : V → V → Prop) (f a b : V) : Prop := IFn E f a b ∧ ∀ y : V, E y b → ∃ x : V, E
  x a ∧ RH E f x y
private lemma fo_isInj {k : ℕ} {f a b : (Fin k → V) → V} (hf : FOT k f) (ha : FOT k a) (hb : FOT k
  b) : FOD E k (fun xs => IFn E (f xs) (a xs) (b xs)) := fA (fFn hf ha hb) (fU (fU (fU (fI (fM
  ft_head.wk.wk ha.wk.wk.wk) (fI (fM ft_head.wk ha.wk.wk.wk) (fI (fR hf.wk.wk.wk ft_head.wk.wk
  ft_head) (fI (fR hf.wk.wk.wk ft_head.wk ft_head) (fQ ft_head.wk.wk ft_head.wk))))))))
private lemma fo_isBij {k : ℕ} {f a b : (Fin k → V) → V} (hf : FOT k f) (ha : FOT k a) (hb : FOT k
  b) : FOD E k (fun xs => BFn E (f xs) (a xs) (b xs)) := fA (fo_isInj hf ha hb) (fU (fI (fM ft_head
  hb.wk) (fX (fA (fM ft_head ha.wk.wk) (fR hf.wk.wk ft_head ft_head.wk)))))
private lemma fRs {k : ℕ} {f n s : (Fin k → V) → V} (hf : FOT k f) (hn : FOT k n) (hs : FOT k s) :
  FOD E k (fun xs => Rst E (f xs) (n xs) (s xs)) := fU (fE (fM ft_head hs.wk) (fA (fM ft_head
  hf.wk) (fX (fX (fA (fM ft_head.wk hn.wk.wk.wk) (fOp ft_head.wk ft_head ft_head.wk.wk))))))
private lemma fBo {k : ℕ} {op x y z : (Fin k → V) → V} (hop : FOT k op) (hx : FOT k x) (hy : FOT k
  y) (hz : FOT k z) : FOD E k (fun xs => BH E (op xs) (x xs) (y xs) (z xs)) := fX (fA (fOp hx.wk
  hy.wk ft_head) (fR hop.wk ft_head hz.wk))
private noncomputable def eM (J : ZM E) : V := Classical.choose J.empty
private lemma not_mem_emp (J : ZM E) (z : V) : ¬ E z (eM J) := Classical.choose_spec J.empty z
private lemma emI (J : ZM E) (x : V) : ESt E x ↔ x = eM J := ⟨fun h => J.1 x (eM J) fun z => ⟨fun
  hz => exF (h z hz), fun hz => exF (not_mem_emp J z hz)⟩, fun h => h ▸ not_mem_emp J⟩
private lemma nonempty_of_ne_emp (J : ZM E) {x : V} (hx : x ≠ eM J) : ∃ z : V, E z x := byC fun h
  => hx ((emI J x).mp fun z hz => h ⟨z, hz⟩)
private noncomputable def uP (J : ZM E) (a b : V) : V := Classical.choose (J.pairing a b)
private lemma mUp (J : ZM E) (a b z : V) : E z (uP J a b) ↔ z = a ∨ z = b := Classical.choose_spec
  (J.pairing a b) z
private lemma upI (J : ZM E) (a b p : V) : UPr E a b p ↔ p = uP J a b := ⟨fun h => J.1 p (uP J a b)
  fun z => (h z).trans (mUp J a b z).symm, fun h => h ▸ mUp J a b⟩
private noncomputable def sG (J : ZM E) (a : V) : V := uP J a a
private lemma mSg (J : ZM E) (a z : V) : E z (sG J a) ↔ z = a := by
  rw [sG, mUp J, or_self]
private lemma sng_inj (J : ZM E) {a b : V} (h : sG J a = sG J b) : a = b := by
  have ha : E a (sG J b) := h ▸ (mSg J a a).mpr rfl; exact (mSg J b a).mp ha
private noncomputable def sU (J : ZM E) (x : V) : V := Classical.choose (J.union x)
private lemma mSU (J : ZM E) (x z : V) : E z (sU J x) ↔ ∃ y : V, E y x ∧ E z y :=
  Classical.choose_spec (J.union x) z
private noncomputable def bU (J : ZM E) (a b : V) : V := sU J (uP J a b)
private lemma mBu (J : ZM E) (a b z : V) : E z (bU J a b) ↔ E z a ∨ E z b := by
  rw [bU, mSU J]
  refine ⟨fun ⟨y, hy, hz⟩ => ?_, fun h => ?_⟩
  · rcases (mUp J a b y).mp hy with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  · rcases h with hz | hz
    · exact ⟨a, (mUp J a b a).mpr (.inl rfl), hz⟩
    · exact ⟨b, (mUp J a b b).mpr (.inr rfl), hz⟩
private noncomputable def sC (J : ZM E) (x : V) : V := bU J x (sG J x)
private lemma mSc (J : ZM E) (x z : V) : E z (sC J x) ↔ E z x ∨ z = x := by
  rw [sC, mBu J, mSg J]
private lemma scI (J : ZM E) (x sx : V) : ScS E x sx ↔ sx = sC J x := ⟨fun h => J.1 sx (sC J x) fun
  z => (h z).trans (mSc J x z).symm, fun h => h ▸ mSc J x⟩
private noncomputable def pS (J : ZM E) (x : V) : V := Classical.choose (J.powerset x)
private lemma mPs (J : ZM E) (x z : V) : E z (pS J x) ↔ Sub E z x := Classical.choose_spec
  (J.powerset x) z
private lemma psI (J : ZM E) (x p : V) : PSt E x p ↔ p = pS J x := ⟨fun h => J.1 p (pS J x) fun z
  => (h z).trans (mPs J x z).symm, fun h => h ▸ mPs J x⟩
private noncomputable def oP (J : ZM E) (a b : V) : V := uP J (sG J a) (uP J a b)
private lemma opIs (J : ZM E) (a b : V) : OP E a b (oP J a b) := ⟨sG J a, uP J a b, mUp J a a, mUp
  J a b, mUp J (sG J a) (uP J a b)⟩
private lemma opIf (J : ZM E) (a b op : V) : OP E a b op ↔ op = oP J a b := by
  refine ⟨fun ⟨s, p, hs, hp, hop⟩ => ?_, fun h => h ▸ opIs J a b⟩
  rw [(upI J a a s).mp hs, (upI J a b p).mp hp] at hop; exact (upI J (sG J a) (uP J a b) op).mp hop
private lemma oPj (J : ZM E) {a b c d : V} (h : oP J a b = oP J c d) : a = c ∧ b = d := by
  have hc_mem : E (sG J c) (oP J a b) := by
    rw [h]; exact (mUp J _ _ _).mpr (.inl rfl)
  have hac : a = c := by
    rcases (mUp J _ _ _).mp hc_mem with h1 | h1
    · exact (sng_inj J h1).symm
    · have ha : E a (sG J c) := h1.symm ▸ (mUp J a b a).mpr (.inl rfl)
      exact (mSg J c a).mp ha
  subst hac; refine ⟨rfl, ?_⟩; by_cases hab : a = b
  · subst hab
    have hd_mem : E (uP J a d) (oP J a a) := by
      rw [h]; exact (mUp J _ _ _).mpr (.inr rfl)
    have heq : uP J a d = sG J a := by
      rcases (mUp J _ _ _).mp hd_mem with h1 | h1 <;> exact h1
    have hd : E d (sG J a) := heq ▸ (mUp J a d d).mpr (.inr rfl); exact ((mSg J a d).mp hd).symm
  · have hb_mem : E (uP J a b) (oP J a d) := by
      rw [← h]; exact (mUp J _ _ _).mpr (.inr rfl)
    rcases (mUp J _ _ _).mp hb_mem with h1 | h1
    · have hb : E b (sG J a) := h1 ▸ (mUp J a b b).mpr (.inr rfl)
      exact exF (hab ((mSg J a b).mp hb).symm)
    · have hb : E b (uP J a d) := h1 ▸ (mUp J a b b).mpr (.inr rfl)
      rcases (mUp J a d b).mp hb with hba | hbd
      · exact exF (hab hba.symm)
      · exact hbd
private lemma relHolds_iff (J : ZM E) (r x y : V) : RH E r x y ↔ E (oP J x y) r := by
  unfold RH
  refine ⟨fun ⟨op, hop, hm⟩ => (opIf J x y op).mp hop ▸ hm, fun hm => ⟨oP J x y, opIs J x y, hm⟩⟩
private lemma opair_mem_pset_pset (J : ZM E) {a b x y : V} (hx : E x a) (hy : E y b) : E (oP J x y)
  (pS J (pS J (bU J a b))) := by
  rw [mPs J]; intro z hz; rw [mPs J]; intro w hw; rw [mBu J]
  rcases (mUp J _ _ z).mp hz with rfl | rfl
  · rw [mSg J] at hw; subst hw; exact .inl hx
  · rcases (mUp J x y w).mp hw with rfl | rfl
    · exact .inl hx
    · exact .inr hy
private noncomputable def cP (J : ZM E) (a b : V) : V := sS J (pS J (pS J (bU J a b))) (P := fun p
  => ∃ x : V, E x a ∧ ∃ y : V, E y b ∧ OP E x y p) (fBX (fc a) (fBX (fc b) (fOp ft_head.wk ft_head
  ft_head.wk.wk)))
private lemma mCp (J : ZM E) (a b p : V) : E p (cP J a b) ↔ ∃ x y : V, E x a ∧ E y b ∧ p = oP J x y
  := by
  exact (mSp J (pS J (pS J (bU J a b))) _ p).trans (by
    refine ⟨fun ⟨_, x, hx, y, hy, hp⟩ => ⟨x, y, hx, hy, (opIf J x y p).mp hp⟩, fun ⟨x, y, hx, hy,
      hp⟩ => ⟨hp ▸ opair_mem_pset_pset J hx hy, x, hx, y, hy, hp ▸ opIs J x y⟩⟩)
private lemma opCp (J : ZM E) {a b x y : V} : E (oP J x y) (cP J a b) ↔ E x a ∧ E y b := by
  rw [mCp J]
  refine ⟨fun ⟨x', y', hx', hy', heq⟩ => ?_, fun ⟨hx, hy⟩ => ⟨x, y, hx, hy, rfl⟩⟩
  rcases oPj J heq with ⟨rfl, rfl⟩
  exact ⟨hx', hy'⟩
private lemma isCartesianProd_cprod (J : ZM E) (a b : V) :
    CPr E a b (cP J a b) := fun p => by
  rw [mCp J]
  refine ⟨fun ⟨x, y, hx, hy, hp⟩ => ⟨x, y, hx, hy, (opIf J x y p).mpr hp⟩, fun ⟨x, y, hx, hy, hp⟩
    => ⟨x, y, hx, hy, (opIf J x y p).mp hp⟩⟩
private noncomputable def fS (J : ZM E) (a b : V) : V := sS J (pS J (cP J a b)) (P := fun f => Fn E
  f a b) (fFn ft_head (fc a) (fc b))
private lemma mFs (J : ZM E) (a b f : V) : E f (fS J a b) ↔ Fn E f a b := by
  change E f (sS J _ _) ↔ _; rw [mSp J, mPs J]
  refine ⟨fun h => h.2, fun hf => ⟨fun p hp => ?_, hf⟩⟩
  obtain ⟨x, y, hx, hy, hop⟩ := hf.1 p hp; rw [mCp J]; exact ⟨x, y, hx, hy, (opIf J x y p).mp hop⟩
private noncomputable def aP (J : ZM E) (f x : V) : V := if h : ∃ y : V, RH E f x y then
  Classical.choose h else eM J
private lemma apRl (J : ZM E) {f a b x : V} (hf : Fn E f a b) (hx : E x a) : RH E f x (aP J f x) :=
  by
  have hex : ∃ y : V, RH E f x y := (hf.2 x hx).1; unfold aP; rw [dif_pos hex]
  exact Classical.choose_spec hex
private lemma rAp (J : ZM E) {f a b x y : V} (hf : Fn E f a b) (hx : E x a) : RH E f x y ↔ y = aP J
  f x := ⟨fun hy => (hf.2 x hx).2 y (aP J f x) hy (apRl J hf hx), fun hy => hy ▸ apRl J hf hx⟩
private lemma apEq (J : ZM E) {f a b x y : V} (hf : Fn E f a b) (hx : E x a) (hy : RH E f x y) : aP
  J f x = y := ((rAp J hf hx).mp hy).symm
private lemma apMm (J : ZM E) {f a b x : V} (hf : Fn E f a b) (hx : E x a) : E (aP J f x) b := by
  have hm : E (oP J x (aP J f x)) f := (relHolds_iff J f x _).mp (apRl J hf hx)
  obtain ⟨x', y', _, hy', hop⟩ := hf.1 _ hm
  rcases oPj J ((opIf J x' y' _).mp hop) with ⟨_, rfl⟩
  exact hy'
private lemma fnX (J : ZM E) {f g a b : V} (hf : Fn E f a b) (hg : Fn E g a b) (h : ∀ x : V, E x a
  → aP J f x = aP J g x) : f = g := by
  refine J.1 f g fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨x, y, hx, _, hop⟩ := hf.1 p hp
    have hpeq := (opIf J x y p).mp hop; subst hpeq
    have hy : y = aP J f x := (rAp J hf hx).mp ((relHolds_iff J f x y).mpr hp); rw [hy, h x hx]
    exact (relHolds_iff J g x _).mp (apRl J hg hx)
  · obtain ⟨x, y, hx, _, hop⟩ := hg.1 p hp
    have hpeq := (opIf J x y p).mp hop; subst hpeq
    have hy : y = aP J g x := (rAp J hg hx).mp ((relHolds_iff J g x y).mpr hp); rw [hy, ← h x hx]
    exact (relHolds_iff J f x _).mp (apRl J hf hx)
private lemma fo_sub {r k : ℕ} {P : (Fin r → V) → Prop} (hP : FOD E r P) {ts : Fin r → (Fin k → V)
  → V} (hts : ∀ j : Fin r, FOT k (ts j)) : FOD E k (fun xs => P (fun j => ts j xs)) := by
  rcases hP with ⟨m, φ, ps, hφ⟩
  by_cases hV : Nonempty V
  · let d : V := Classical.choice hV
    let cval : Fin r → V := fun j => if hc : ∃ c : V, ∀ xs, ts j xs = c then Classical.choose hc
      else d
    let ps' : Fin (r + m) → V := joinEnv cval ps
    let σ : Fin (r + m) → Fin (k + (r + m)) := fun i => if h : i.1 < r then if hv : ∃ idx : Fin k,
      ∀ xs, ts ⟨i.1, h⟩ xs = xs idx then
          ⟨(Classical.choose hv).1, by omega⟩
        else ⟨k + i.1, by omega⟩
      else ⟨k + i.1, by omega⟩
    refine ⟨r + m, renameF φ σ, ps', fun xs => ?_⟩
    rw [holds_renameF E φ]
    have heq : (fun i : Fin (r + m) => joinEnv xs ps' (σ i)) = joinEnv (fun j : Fin r => ts j xs)
      ps := by
      funext i
      by_cases hr : i.1 < r
      · have hjr : joinEnv (fun j : Fin r => ts j xs) ps i = ts ⟨i.1, hr⟩ xs := dif_pos hr
        rw [hjr]; by_cases hv : ∃ idx : Fin k, ∀ ys, ts ⟨i.1, hr⟩ ys = ys idx
        · have hspec := Classical.choose_spec hv xs
          dsimp only [σ]; rw [dif_pos hr, dif_pos hv, joinEnv_left xs ps' (Classical.choose hv)]
          exact hspec.symm
        · have hc : ∃ c : V, ∀ ys, ts ⟨i.1, hr⟩ ys = c := (hts ⟨i.1, hr⟩).resolve_left hv
          have hspec := Classical.choose_spec hc xs
          dsimp only [σ]; rw [dif_pos hr, dif_neg hv, joinEnv_right xs ps' i]
          have hcv : ps' i = cval ⟨i.1, hr⟩ := dif_pos hr
          rw [hcv]; dsimp only [cval]; rw [dif_pos hc, hspec]
      · dsimp only [σ]; rw [dif_neg hr, joinEnv_right xs ps' i]
        dsimp only [ps', joinEnv]; rw [dif_neg hr, dif_neg hr]
    rw [heq, hφ]
  · have hall : ∀ j : Fin r, ∃ idx : Fin k, ∀ xs, ts j xs = xs idx := fun j => (hts
      j).resolve_right fun ⟨c, _⟩ => hV ⟨c⟩
    let σ : Fin (r + m) → Fin (k + m) := fun i =>
      if h : i.1 < r then ⟨(Classical.choose (hall ⟨i.1, h⟩)).1, by omega⟩
      else ⟨k + (i.1 - r), by omega⟩
    refine ⟨m, renameF φ σ, ps, fun xs => ?_⟩
    rw [holds_renameF E φ]
    have heq : (fun i : Fin (r + m) => joinEnv xs ps (σ i)) = joinEnv (fun j : Fin r => ts j xs) ps
      := by
      funext i
      by_cases hr : i.1 < r
      · have hjr : joinEnv (fun j : Fin r => ts j xs) ps i = ts ⟨i.1, hr⟩ xs := dif_pos hr
        dsimp only [σ]; rw [dif_pos hr, joinEnv_left, hjr, Classical.choose_spec (hall ⟨i.1, hr⟩)
          xs]
      · have hnk : ¬ (k + (i.1 - r) < k) := by omega
        dsimp only [σ, joinEnv]; rw [dif_neg hr, dif_neg hr, dif_neg hnk]
        refine congrArg ps (Fin.ext ?_); dsimp only; omega
    rw [heq, hφ]
private lemma fS1 {k : ℕ} {P : V → Prop} (hP : FOD E 1 (fun zs => P (zs 0))) {t : (Fin k → V) → V}
  (ht : FOT k t) : FOD E k (fun xs => P (t xs)) := fo_sub (P := fun zs => P (zs 0)) hP (ts := fun _
  => t) (fun _ => ht)
private lemma fS2 {k : ℕ} {P : V → V → Prop} (hP : FOD E 2 (fun zs => P (zs 0) (zs 1))) {t0 t₁ :
  (Fin k → V) → V} (h₀ : FOT k t0) (h₁ : FOT k t₁) : FOD E k (fun xs => P (t0 xs) (t₁ xs)) :=
  fo_congr (fo_sub (P := fun zs => P (zs 0) (zs 1)) hP (ts := Fin.cons t0 (fun _ => t₁)) (fun j =>
  Fin.cases h₀ (fun _ => h₁) j)) (fun _ => Iff.rfl)
private lemma fS3 {k : ℕ} {P : V → V → V → Prop} (hP : FOD E 3 (fun zs => P (zs 0) (zs 1) (zs 2)))
  {t0 t₁ t₂ : (Fin k → V) → V} (h₀ : FOT k t0) (h₁ : FOT k t₁) (h₂ : FOT k t₂) : FOD E k (fun xs =>
  P (t0 xs) (t₁ xs) (t₂ xs)) := fo_congr (fo_sub (P := fun zs => P (zs 0) (zs 1) (zs 2)) hP (ts :=
  Fin.cons t0 (Fin.cons t₁ (fun _ => t₂))) (fun j => Fin.cases h₀ (fun j' => Fin.cases h₁ (fun _ =>
  h₂) j') j)) (fun _ => Iff.rfl)
private noncomputable def mR (J : ZM E) (a b : V) {R : V → V → Prop} (hR : FOD E 2 (fun zs => R (zs
  0) (zs 1))) : V := sS J (cP J a b) (P := fun p => ∃ x : V, ∃ y : V, OP E x y p ∧ R x y) (fX (fX
  (fA (fOp ft_head.wk ft_head ft_head.wk.wk) (fS2 hR ft_head.wk ft_head))))
private lemma mMk (J : ZM E) (a b : V) {R : V → V → Prop} (hR : FOD E 2 (fun zs => R (zs 0) (zs
  1))) (p : V) : E p (mR J a b hR) ↔ ∃ x y : V, E x a ∧ E y b ∧ p = oP J x y ∧ R x y := by
  refine (mSp J (cP J a b) _ p).trans ?_
  rw [mCp J]
  refine ⟨fun ⟨⟨x, y, hx, hy, hp⟩, x', y', hop', hxy⟩ => ?_, fun ⟨x, y, hx, hy, hp, hxy⟩ => ⟨⟨x, y,
    hx, hy, hp⟩, x, y, hp ▸ opIs J x y, hxy⟩⟩
  have heq := ((opIf J x' y' p).mp hop').symm.trans hp
  rcases oPj J heq with ⟨rfl, rfl⟩
  exact ⟨x', y', hx, hy, hp, hxy⟩
private lemma rMk (J : ZM E) (a b : V) {R : V → V → Prop} (hR : FOD E 2 (fun zs => R (zs 0) (zs
  1))) (x y : V) : RH E (mR J a b hR) x y ↔ E x a ∧ E y b ∧ R x y := by
  rw [relHolds_iff J, mMk J]
  refine ⟨fun ⟨x', y', hx, hy, heq, hxy⟩ => ?_, fun ⟨hx, hy, hxy⟩ => ⟨x, y, hx, hy, rfl, hxy⟩⟩
  rcases oPj J heq with ⟨rfl, rfl⟩
  exact ⟨hx, hy, hxy⟩
private lemma fnMk (J : ZM E) {a b : V} {R : V → V → Prop} (hR : FOD E 2 (fun zs => R (zs 0) (zs
  1))) (hex : ∀ x : V, E x a → ∃ y : V, E y b ∧ R x y) (huniq : ∀ x y1 y2 : V, E x a → E y1 b → E
  y2 b → R x y1 → R x y2 → y1 = y2) : Fn E (mR J a b hR) a b := by
  refine ⟨fun p hp => ?_, fun x hx => ⟨?_, fun y1 y2 h₁ h₂ => ?_⟩⟩
  · obtain ⟨x, y, hx, hy, rfl, _⟩ := (mMk J a b hR p).mp hp
    exact ⟨x, y, hx, hy, opIs J x y⟩
  · obtain ⟨y, hy, hxy⟩ := hex x hx
    exact ⟨y, (rMk J a b hR x y).mpr ⟨hx, hy, hxy⟩⟩
  · rcases (rMk J a b hR x y1).mp h₁ with ⟨_, hy1, hr₁⟩
    rcases (rMk J a b hR x y2).mp h₂ with ⟨_, hy2, hr₂⟩
    exact huniq x y1 y2 hx hy1 hy2 hr₁ hr₂
private noncomputable def rF (J : ZM E) (f d : V) : V := sS J f (P := fun p => ∃ k : V, ∃ y : V, E
  k d ∧ OP E k y p) (fX (fX (fA (fM ft_head.wk (fc d)) (fOp ft_head.wk ft_head ft_head.wk.wk))))
private lemma isRestriction_resFunc (J : ZM E) (f d : V) : Rst E f d (rF J f d) := fun p => mSp J f
  _ p
private lemma isRestriction_iff (J : ZM E) (f d s : V) : Rst E f d s ↔ s = rF J f d := ⟨fun h =>
  J.1 s (rF J f d) fun p => (h p).trans (isRestriction_resFunc J f d p).symm, fun h => h ▸
  isRestriction_resFunc J f d⟩
private lemma rel_resFunc (J : ZM E) (f d x y : V) : RH E (rF J f d) x y ↔ E x d ∧ RH E f x y := by
  rw [relHolds_iff J, isRestriction_resFunc J, relHolds_iff J]
  refine ⟨fun ⟨hf, k, y', hk, hop⟩ => ?_, fun ⟨hx, hf⟩ => ⟨hf, x, y, hx, opIs J x y⟩⟩
  rcases oPj J ((opIf J k y' _).mp hop) with ⟨rfl, rfl⟩
  exact ⟨hk, hf⟩
private lemma fnRs (J : ZM E) {f a b d : V} (hf : Fn E f a b) (hd : Sub E d a) : Fn E (rF J f d) d
  b := by
  refine ⟨fun p hp => ?_, fun x hx => ⟨?_, fun y1 y2 h₁ h₂ => ?_⟩⟩
  · rcases (isRestriction_resFunc J f d p).mp hp with ⟨hpf, k, y, hk, hop⟩
    obtain ⟨x', y', _, hy', hop'⟩ := hf.1 p hpf
    have heq := ((opIf J k y p).mp hop).symm.trans ((opIf J x' y' p).mp hop')
    rcases oPj J heq with ⟨rfl, rfl⟩
    exact ⟨k, y, hk, hy', hop⟩
  · exact ⟨aP J f x, (rel_resFunc J f d x _).mpr ⟨hx, apRl J hf (hd x hx)⟩⟩
  · exact (hf.2 x (hd x hx)).2 y1 y2 ((rel_resFunc J f d x y1).mp h₁).2 ((rel_resFunc J f d x
      y2).mp h₂).2
private lemma apRs (J : ZM E) {f a b d x : V} (hf : Fn E f a b) (hd : Sub E d a) (hx : E x d) : aP
  J (rF J f d) x = aP J f x := apEq J (fnRs J hf hd) hx ((rel_resFunc J f d x _).mpr ⟨hx, apRl J hf
  (hd x hx)⟩)
private noncomputable def rgS (J : ZM E) (f a b : V) : V := sS J b (P := fun y => ∃ x : V, E x a ∧
  RH E f x y) (fBX (fc a) (fR (fc f) ft_head ft_head.wk))
private lemma mRg (J : ZM E) {f a b : V} (hf : Fn E f a b) (y : V) : E y (rgS J f a b) ↔ ∃ x : V, E
  x a ∧ aP J f x = y := by
  refine (mSp J b _ y).trans ?_
  refine ⟨fun ⟨_, x, hx, hrel⟩ => ⟨x, hx, apEq J hf hx hrel⟩, fun ⟨x, hx, hy⟩ => ⟨hy ▸ apMm J hf
    hx, x, hx, hy ▸ apRl J hf hx⟩⟩
private lemma ijI (J : ZM E) {f a b : V} (hf : Fn E f a b) : IFn E f a b ↔ ∀ x1 x2 : V, E x1 a → E
  x2 a → aP J f x1 = aP J f x2 → x1 = x2 := ⟨fun h x1 x2 hx₁ hx2 heq => h.2 x1 x2 (aP J f x2) hx₁
  hx2 (heq ▸ apRl J hf hx₁) (apRl J hf hx2), fun h => ⟨hf, fun x1 x2 _ hx₁ hx2 h₁ h₂ => h x1 x2 hx₁
  hx2 ((apEq J hf hx₁ h₁).trans (apEq J hf hx2 h₂).symm)⟩⟩
private noncomputable def cF (J : ZM E) (g f a c : V) : V := mR J a c (R := fun x z => ∃ y : V, RH
  E f x y ∧ RH E g y z) (fX (fA (fR (fc f) z1 z0) (fR (fc g) z0 z2)))
private lemma isFunc_comp (J : ZM E) {f g a b c : V} (hf : Fn E f a b) (hg : Fn E g b c) : Fn E (cF
  J g f a c) a c := by
  refine fnMk J _ (fun x hx => ?_) (fun x z₁ z₂ hx _ _ h₁ h₂ => ?_)
  · exact ⟨aP J g (aP J f x), apMm J hg (apMm J hf hx), aP J f x, apRl J hf hx, apRl J hg (apMm J
      hf hx)⟩
  · rcases h₁ with ⟨y1, hf₁, hg1⟩; rcases h₂ with ⟨y2, hf2, hg2⟩
    have hy : y1 = y2 := (hf.2 x hx).2 y1 y2 hf₁ hf2; subst hy
    exact (hg.2 y1 (apEq J hf hx hf₁ ▸ apMm J hf hx)).2 z₁ z₂ hg1 hg2
private lemma app_comp (J : ZM E) {f g a b c x : V} (hf : Fn E f a b) (hg : Fn E g b c) (hx : E x
  a) : aP J (cF J g f a c) x = aP J g (aP J f x) := apEq J (isFunc_comp J hf hg) hx ((rMk J a c _ x
  _).mpr ⟨hx, apMm J hg (apMm J hf hx), aP J f x, apRl J hf hx, apRl J hg (apMm J hf hx)⟩)
private lemma isInj_comp (J : ZM E) {f g a b c : V} (hf : IFn E f a b) (hg : IFn E g b c) : IFn E
  (cF J g f a c) a c := by
  rw [ijI J (isFunc_comp J hf.1 hg.1)]; intro x1 x2 hx₁ hx2 heq
  rw [app_comp J hf.1 hg.1 hx₁, app_comp J hf.1 hg.1 hx2] at heq
  exact (ijI J hf.1).mp hf x1 x2 hx₁ hx2 ((ijI J hg.1).mp hg _ _ (apMm J hf.1 hx₁) (apMm J hf.1
    hx2) heq)
private noncomputable def iF (J : ZM E) (f a b : V) : V := mR J b a (R := fun y x => RH E f x y)
  (fR (fc f) z1 z0)
private lemma bjI (J : ZM E) {f a b : V} (hf : BFn E f a b) : BFn E (iF J f a b) b a := by
  have hfn : Fn E (iF J f a b) b a := fnMk J _ (fun y hy => hf.2 y hy) (fun y x1 x2 _ hx₁ hx2 h₁ h₂
    => hf.1.2 x1 x2 y hx₁ hx2 h₁ h₂)
  refine ⟨⟨hfn, fun y1 y2 x _ _ h₁ h₂ => ?_⟩, fun x hx => ?_⟩
  · rcases (rMk J b a _ y1 x).mp h₁ with ⟨_, hx, hr₁⟩
    rcases (rMk J b a _ y2 x).mp h₂ with ⟨_, _, hr₂⟩
    exact (hf.1.1.2 x hx).2 y1 y2 hr₁ hr₂
  · exact ⟨aP J f x, apMm J hf.1.1 hx, (rMk J b a _ _ x).mpr ⟨apMm J hf.1.1 hx, hx, apRl J hf.1.1
      hx⟩⟩
private lemma bjR (J : ZM E) {f a b : V} (hf : IFn E f a b) : BFn E f a (rgS J f a b) := by
  refine ⟨⟨⟨fun p hp => ?_, hf.1.2⟩, hf.2⟩, fun y hy => ?_⟩
  · obtain ⟨x, y, hx, _, hop⟩ := hf.1.1 p hp
    have hpeq := (opIf J x y p).mp hop
    have hrel : RH E f x y := (relHolds_iff J f x y).mpr (hpeq ▸ hp)
    exact ⟨x, y, hx, (mRg J hf.1 y).mpr ⟨x, hx, apEq J hf.1 hx hrel⟩, hop⟩
  · obtain ⟨x, hx, rfl⟩ := (mRg J hf.1 y).mp hy
    exact ⟨x, hx, apRl J hf.1 hx⟩
private noncomputable def iSg (J : ZM E) (w r a : V) : V := sS J w (P := fun x => RH E r x a) (fR
  (fc r) ft_head (fc a))
private lemma mIg (J : ZM E) (w r a x : V) : E x (iSg J w r a) ↔ E x w ∧ RH E r x a := mSp J w _ x
private noncomputable def initSegLe (J : ZM E) (w r a : V) : V := sS J w (P := fun x => x = a ∨ RH
  E r x a) (fO (fQ ft_head (fc a)) (fR (fc r) ft_head (fc a)))
private lemma mem_initSegLe (J : ZM E) (w r a x : V) : E x (initSegLe J w r a) ↔ E x w ∧ (x = a ∨
  RH E r x a) := mSp J w _ x
private lemma wo_min (J : ZM E) {w r : V} (hwo : SWO E w r) {P : V → Prop} (hP : FOD E 1 (fun zs =>
  P (zs 0))) (hex : ∃ x : V, E x w ∧ P x) : ∃ m : V, E m w ∧ P m ∧ ∀ x : V, E x w → P x → m = x ∨
  RH E r m x := by
  let s := sS J w hP
  rcases hex with ⟨x0, hx₀, hpx0⟩
  obtain ⟨m, hm, hmin⟩ := hwo.2.2.2.2 s (fun z hz => ((mSp J w hP z).mp hz).1) ⟨x0, (mSp J w hP
    x0).mpr ⟨hx₀, hpx0⟩⟩
  rcases (mSp J w hP m).mp hm with ⟨hmw, hpm⟩
  exact ⟨m, hmw, hpm, fun x hxw hpx => hmin x ((mSp J w hP x).mpr ⟨hxw, hpx⟩)⟩
private lemma wo_not_both {w r x y : V} (hwo : SWO E w r) (hx : E x w) (hy : E y w) (h1 : RH E r x
  y) (h2 : RH E r y x) : False := hwo.2.1 x hx (hwo.2.2.1 x y x hx hy hx h1 h2)
private lemma wo_pullback (J : ZM E) {w r a f : V} (hwo : SWO E w r) (hf : IFn E f a w) : ∃ ra : V,
  SWO E a ra := by
  let ra := mR J a a (R := fun x y => ∃ fx : V, ∃ fy : V, RH E f x fx ∧ RH E f y fy ∧ RH E r fx fy)
    (fX (fX (fA (fR (fc f) z0.wk.wk ft_head.wk) (fA (fR (fc f) z1.wk.wk ft_head) (fR (fc r)
    ft_head.wk ft_head)))))
  have hra : ∀ x y : V, E x a → E y a → (RH E ra x y ↔ RH E r (aP J f x) (aP J f y)) := by
    intro x y hx hy; refine (rMk J a a _ x y).trans ?_
    refine ⟨fun ⟨_, _, fx, fy, hfx, hfy, hlt⟩ => ?_, fun hlt => ⟨hx, hy, aP J f x, aP J f y, apRl J
      hf.1 hx, apRl J hf.1 hy, hlt⟩⟩
    rwa [apEq J hf.1 hx hfx, apEq J hf.1 hy hfy]
  refine ⟨ra, fun p hp => ?_, fun x hx hxx => ?_, fun x y z hx hy hz hxy hyz => ?_, fun x y hx hy
    => ?_, fun s hs ⟨x0, hx₀⟩ => ?_⟩
  · obtain ⟨x, y, hx, hy, rfl, _⟩ := (mMk J a a _ p).mp hp
    exact ⟨x, y, hx, hy, opIs J x y⟩
  · exact hwo.2.1 _ (apMm J hf.1 hx) ((hra x x hx hx).mp hxx)
  · change RH E ra x z; rw [hra x z hx hz]
    exact hwo.2.2.1 _ _ _ (apMm J hf.1 hx) (apMm J hf.1 hy) (apMm J hf.1 hz) ((hra x y hx hy).mp
      hxy) ((hra y z hy hz).mp hyz)
  · rcases hwo.2.2.2.1 _ _ (apMm J hf.1 hx) (apMm J hf.1 hy) with h | h | h
    · exact .inl ((hra x y hx hy).mpr h)
    · exact .inr (.inl ((ijI J hf.1).mp hf x y hx hy h))
    · exact .inr (.inr ((hra y x hy hx).mpr h))
  · obtain ⟨ym, _, ⟨m, hms, hfm⟩, hmin⟩ := wo_min J hwo (P := fun y => ∃ x : V, E x s ∧ RH E f x y)
      (fBX (fc s) (fR (fc f) ft_head ft_head.wk)) ⟨aP J f x0, apMm J hf.1 (hs x0 hx₀), x0, hx₀, apRl
    J hf.1 (hs x0 hx₀)⟩
    have hmeq : aP J f m = ym := apEq J hf.1 (hs m hms) hfm
    refine ⟨m, hms, fun x hxs => ?_⟩
    rcases hmin (aP J f x) (apMm J hf.1 (hs x hxs))
      ⟨x, hxs, apRl J hf.1 (hs x hxs)⟩ with heq | hlt
    · exact .inl ((ijI J hf.1).mp hf m x (hs m hms) (hs x hxs) (hmeq.trans heq))
    · exact .inr ((hra m x (hs m hms) (hs x hxs)).mpr (hmeq.symm ▸ hlt))
private lemma wfR (J : ZM E) {w r : V} (hwo : SWO E w r) (b : V) {Step : V → V → V → Prop} (hStep :
  FOD E 3 (fun zs => Step (zs 0) (zs 1) (zs 2))) (hex : ∀ a g : V, E a w → Fn E g (iSg J w r a) b →
  ∃ y : V, E y b ∧ Step a g y) (huniq : ∀ a g y1 y2 : V, E a w → Fn E g (iSg J w r a) b → E y1 b →
  E y2 b → Step a g y1 → Step a g y2 → y1 = y2) : ∃ f : V, Fn E f w b ∧ ∀ a : V, E a w → Step a (rF
  J f (iSg J w r a)) (aP J f a) := by
  let pwb := pS J (cP J w b)
  let Attempt : V → V → Prop := fun a g => E a w ∧ (∃ dom : V, (∀ z : V, E z dom ↔ E z w ∧ (z = a ∨
    RH E r z a)) ∧ Fn E g dom b) ∧ ∀ c : V, E c w → (c = a ∨ RH E r c a) → ∀ seg gc y : V, (∀ z :
    V, E z seg ↔ E z w ∧ RH E r z c) → Rst E g seg gc → RH E g c y → Step c gc y
  have hAttDef : FOD E 2 (fun zs => Attempt (zs 0) (zs 1)) := by
    refine fA (fM z0 (fc w)) (fA ?_ ?_)
    · exact fX (fA (fU (fE (fM ft_head ft_head.wk) (fA (fM ft_head (fc w)) (fO (fQ ft_head
        z0.wk.wk) (fR (fc r) ft_head z0.wk.wk))))) (fFn z1.wk ft_head (fc b)))
    · exact fU (fI (fM ft_head (fc w)) (fI (fO (fQ ft_head z0.wk) (fR (fc r) ft_head z0.wk)) (fU
        (fU (fU (fI (fU (fE (fM ft_head ft_head.wk.wk.wk) (fA (fM ft_head (fc w)) (fR (fc r) ft_head
        ft_head.wk.wk.wk.wk)))) (fI (fRs z1.wk.wk.wk.wk ft_head.wk.wk ft_head.wk) (fI (fR
        z1.wk.wk.wk.wk ft_head.wk.wk.wk ft_head) (fS3 hStep ft_head.wk.wk.wk ft_head.wk
        ft_head)))))))))
  have hAtt_func : ∀ {a g}, Attempt a g → Fn E g (initSegLe J w r a) b := by
    intro a g ⟨_, ⟨dom, hdom, hg⟩, _⟩
    have hd : dom = initSegLe J w r a := J.1 dom _ fun z => (hdom z).trans (mem_initSegLe J w r a
      z).symm
    exact hd ▸ hg
  have hAtt_step : ∀ {a g c}, Attempt a g → E c (initSegLe J w r a) → Step c (rF J g (iSg J w r c))
    (aP J g c) := by
    intro a g c ha hc; have hgf := hAtt_func ha
    rcases (mem_initSegLe J w r a c).mp hc with ⟨hcw, hca⟩
    exact ha.2.2 c hcw hca (iSg J w r c) (rF J g (iSg J w r c)) (aP J g c) (mIg J w r c)
      (isRestriction_resFunc J g _) (apRl J hgf hc)
  have hAtt_mem : ∀ {a g}, Attempt a g → E g pwb := by
    intro a g ha; rw [mPs J]; intro p hp; obtain ⟨x, y, hx, hy, hop⟩ := (hAtt_func ha).1 p hp
    rw [mCp J]; exact ⟨x, y, ((mem_initSegLe J w r a x).mp hx).1, hy, (opIf J x y p).mp hop⟩
  have hsub_seg : ∀ {a c}, E a w → E c (initSegLe J w r a) → Sub E (iSg J w r c) (initSegLe J w r
    a) := by
    intro a c haw hc z hz
    rcases (mIg J w r c z).mp hz with ⟨hzw, hzc⟩
    rcases (mem_initSegLe J w r a c).mp hc with ⟨hcw, rfl | hca⟩
    · exact (mem_initSegLe J w r c z).mpr ⟨hzw, .inr hzc⟩
    · exact (mem_initSegLe J w r a z).mpr ⟨hzw, .inr (hwo.2.2.1 z c a hzw hcw haw hzc hca)⟩
  have hcoh : ∀ {a1 g₁ a2 g₂ c}, Attempt a1 g₁ → Attempt a2 g₂ → E c (initSegLe J w r a1) → E c
    (initSegLe J w r a2) → aP J g₁ c = aP J g₂ c := by
    intro a1 g₁ a2 g₂ c ha1 ha2 hc1 hc2; apply byC; intro hne; have hgf1 := hAtt_func ha1
    have hgf2 := hAtt_func ha2
    obtain ⟨m, hmw, ⟨hm₁, hm2, hmne⟩, hmin⟩ := wo_min J hwo (P := fun z => (z = a1 ∨ RH E r z a1) ∧
      (z = a2 ∨ RH E r z a2) ∧ ∃ y1 : V, ∃ y2 : V, RH E g₁ z y1 ∧ RH E g₂ z y2 ∧ y1 ≠ y2) (fA (fO
      (fQ ft_head (fc a1)) (fR (fc r) ft_head (fc a1))) (fA (fO (fQ ft_head (fc a2)) (fR (fc r)
      ft_head (fc a2))) (fX (fX (fA (fR (fc g₁) ft_head.wk.wk ft_head.wk) (fA (fR (fc g₂)
      ft_head.wk.wk ft_head) (fNe ft_head.wk ft_head))))))) ⟨c, ((mem_initSegLe J w r a1 c).mp
      hc1).1, ((mem_initSegLe J w r a1 c).mp hc1).2, ((mem_initSegLe J w r a2 c).mp hc2).2, aP J g₁
      c, aP J g₂ c, apRl J hgf1 hc1, apRl J hgf2 hc2, hne⟩
    have hml1 : E m (initSegLe J w r a1) := (mem_initSegLe J w r a1 m).mpr ⟨hmw, hm₁⟩
    have hml2 : E m (initSegLe J w r a2) := (mem_initSegLe J w r a2 m).mpr ⟨hmw, hm2⟩
    have hsub1 := hsub_seg ha1.1 hml1; have hsub2 := hsub_seg ha2.1 hml2
    have hres_eq : rF J g₁ (iSg J w r m) = rF J g₂ (iSg J w r m) := by
      refine fnX J (fnRs J hgf1 hsub1) (fnRs J hgf2 hsub2) fun z hz => ?_
      rw [apRs J hgf1 hsub1 hz, apRs J hgf2 hsub2 hz]; apply byC; intro hzne
      have hzl1 := hsub1 z hz; have hzl2 := hsub2 z hz
      rcases (mIg J w r m z).mp hz with ⟨hzw, hzm⟩
      rcases hmin z hzw ⟨((mem_initSegLe J w r a1 z).mp hzl1).2, ((mem_initSegLe J w r a2 z).mp
        hzl2).2, aP J g₁ z, aP J g₂ z,
        apRl J hgf1 hzl1, apRl J hgf2 hzl2, hzne⟩ with rfl | hmz
      · exact hwo.2.1 m hzw hzm
      · exact wo_not_both hwo hmw hzw hmz hzm
    have happ_eq : aP J g₁ m = aP J g₂ m := huniq m (rF J g₁ (iSg J w r m)) (aP J g₁ m) (aP J g₂ m)
      hmw (fnRs J hgf1 hsub1) (apMm J hgf1 hml1) (apMm J hgf2 hml2) (hAtt_step ha1 hml1) (hres_eq ▸
      hAtt_step ha2 hml2)
    rcases hmne with ⟨y1, y2, hy1, hy2, hyne⟩
    exact hyne ((apEq J hgf1 hml1 hy1).symm.trans (happ_eq.trans (apEq J hgf2 hml2 hy2)))
  have htot : ∀ a : V, E a w → ∃ g : V, E g pwb ∧ Attempt a g := by
    intro a haw; apply byC; intro hna
    obtain ⟨m, hmw, hmna, hmin⟩ := wo_min J hwo (P := fun z => ¬ ∃ g : V, E g pwb ∧ Attempt z g)
      (fN (fBX (fc pwb) (fS2 hAttDef ft_head.wk ft_head))) ⟨a, haw, hna⟩
    have hprev : ∀ z : V, E z (iSg J w r m) → ∃ g : V, E g pwb ∧ Attempt z g := by
      intro z hz
      rcases (mIg J w r m z).mp hz with ⟨hzw, hzm⟩
      apply byC; intro hnz
      rcases hmin z hzw hnz with rfl | hmz
      · exact hwo.2.1 m hzw hzm
      · exact wo_not_both hwo hmw hzw hmz hzm
    let g0 := mR J (iSg J w r m) b (R := fun z y => ∃ g : V, E g pwb ∧ Attempt z g ∧ RH E g z y)
      (fBX (fc pwb) (fA (fS2 hAttDef z0.wk ft_head) (fR ft_head z0.wk z1.wk)))
    have hg0 : Fn E g0 (iSg J w r m) b := by
      refine fnMk J _ (fun z hz => ?_) (fun z y1 y2 hz _ _ h₁ h₂ => ?_)
      · obtain ⟨g, hgp, hag⟩ := hprev z hz
        have hzl : E z (initSegLe J w r z) := (mem_initSegLe J w r z z).mpr ⟨hag.1, .inl rfl⟩
        exact ⟨aP J g z, apMm J (hAtt_func hag) hzl, g, hgp, hag, apRl J (hAtt_func hag) hzl⟩
      · rcases h₁ with ⟨g₁, _, ha1, hr₁⟩; rcases h₂ with ⟨g₂, _, ha2, hr₂⟩
        have hzl : E z (initSegLe J w r z) := (mem_initSegLe J w r z z).mpr ⟨ha1.1, .inl rfl⟩
        rw [← apEq J (hAtt_func ha1) hzl hr₁, ← apEq J (hAtt_func ha2) hzl hr₂]
        exact hcoh ha1 ha2 hzl hzl
    have hg0_eq : ∀ {z g}, E z (iSg J w r m) → Attempt z g → ∀ u, E u (initSegLe J w r z) → aP J g0
      u = aP J g u := by
      intro z g hz hag u hu
      have hum : E u (iSg J w r m) := by
        rcases (mIg J w r m z).mp hz with ⟨hzw, hzm⟩
        rcases (mem_initSegLe J w r z u).mp hu with ⟨huw, rfl | huz⟩
        · exact hz
        · exact (mIg J w r m u).mpr ⟨huw, hwo.2.2.1 u z m huw hzw hmw huz hzm⟩
      obtain ⟨gu, hgup, hagu⟩ := hprev u hum
      have hul : E u (initSegLe J w r u) := (mem_initSegLe J w r u u).mpr ⟨hagu.1, .inl rfl⟩
      have h1 : aP J g0 u = aP J gu u := apEq J hg0 hum ((rMk J _ b _ u _).mpr ⟨hum, apMm J
        (hAtt_func hagu) hul, gu, hgup, hagu, apRl J (hAtt_func hagu) hul⟩)
      exact h1.trans (hcoh hagu hag hul hu)
    obtain ⟨ym, hym, hstep_m⟩ := hex m g0 hmw hg0; let gm := bU J g0 (sG J (oP J m ym))
    have hgm_rel : ∀ z y, RH E gm z y ↔ (E z (iSg J w r m) ∧ y = aP J g0 z) ∨ (z = m ∧ y = ym) :=
      by
      intro z y; rw [relHolds_iff J, mBu J, mSg J, ← relHolds_iff J]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · obtain ⟨z', y', hz', _, hop⟩ := hg0.1 _ ((relHolds_iff J g0 z y).mp h)
          rcases oPj J ((opIf J z' y' _).mp hop) with ⟨rfl, rfl⟩
          exact .inl ⟨hz', (rAp J hg0 hz').mp h⟩
        · exact .inr (oPj J h)
      · rcases h with ⟨hz, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl (apRl J hg0 hz)
        · exact .inr rfl
    have hgm_func : Fn E gm (initSegLe J w r m) b := by
      refine ⟨fun p hp => ?_, fun z hz => ⟨?_, fun y1 y2 h₁ h₂ => ?_⟩⟩
      · rcases (mBu J _ _ p).mp hp with h | h
        · obtain ⟨x, y, hx, hy, hop⟩ := hg0.1 p h
          rcases (mIg J w r m x).mp hx with ⟨hxw, hxm⟩
          exact ⟨x, y, (mem_initSegLe J w r m x).mpr ⟨hxw, .inr hxm⟩, hy, hop⟩
        · rw [mSg J] at h; subst h
          exact ⟨m, ym, (mem_initSegLe J w r m m).mpr ⟨hmw, .inl rfl⟩, hym, opIs J m ym⟩
      · rcases (mem_initSegLe J w r m z).mp hz with ⟨hzw, rfl | hzm⟩
        · exact ⟨ym, (hgm_rel z ym).mpr (.inr ⟨rfl, rfl⟩)⟩
        · have hzi : E z (iSg J w r m) := (mIg J w r m z).mpr ⟨hzw, hzm⟩
          exact ⟨aP J g0 z, (hgm_rel z _).mpr (.inl ⟨hzi, rfl⟩)⟩
      · rcases (hgm_rel z y1).mp h₁ with ⟨hz1, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases (hgm_rel z y2).mp h₂ with ⟨hz2, rfl⟩ | ⟨heq, rfl⟩
        · rfl
        · subst heq; exact exF (hwo.2.1 z hmw ((mIg J w r z z).mp hz1).2)
        · exact exF (hwo.2.1 z hmw ((mIg J w r z z).mp hz2).2)
        · rfl
    have hgm_att : Attempt m gm := by
      refine ⟨hmw, ⟨initSegLe J w r m, mem_initSegLe J w r m, hgm_func⟩, fun c hcw hcm seg gc y
        hseg hres hcy => ?_⟩
      have hseg_eq : seg = iSg J w r c := J.1 seg _ fun z => (hseg z).trans (mIg J w r c z).symm
      subst hseg_eq
      have hgc_eq : gc = rF J gm (iSg J w r c) := (isRestriction_iff J gm _ gc).mp hres
      subst hgc_eq
      rcases hcm with rfl | hcm
      · have hy : y = ym := by
          rcases (hgm_rel c y).mp hcy with ⟨hc, _⟩ | ⟨_, rfl⟩
          · exact exF (hwo.2.1 c hcw ((mIg J w r c c).mp hc).2)
          · rfl
        subst hy
        have hsub : Sub E (iSg J w r c) (initSegLe J w r c) := fun z hz => by
          rcases (mIg J w r c z).mp hz with ⟨hzw, hzc⟩
          exact (mem_initSegLe J w r c z).mpr ⟨hzw, .inr hzc⟩
        have hres_g0 : rF J gm (iSg J w r c) = g0 := by
          refine fnX J (fnRs J hgm_func hsub) hg0 fun z hz => ?_
          rw [apRs J hgm_func hsub hz]
          exact apEq J hgm_func (hsub z hz) ((hgm_rel z _).mpr (.inl ⟨hz, rfl⟩))
        rwa [hres_g0]
      · have hci : E c (iSg J w r m) := (mIg J w r m c).mpr ⟨hcw, hcm⟩
        obtain ⟨gc', _, hagc⟩ := hprev c hci
        have hcl : E c (initSegLe J w r c) := (mem_initSegLe J w r c c).mpr ⟨hcw, .inl rfl⟩
        have hy : y = aP J gc' c := by
          rcases (hgm_rel c y).mp hcy with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact hg0_eq hci hagc c hcl
          · exact exF (hwo.2.1 c hcw hcm)
        subst hy
        have hsub_m : Sub E (iSg J w r c) (initSegLe J w r m) := hsub_seg hmw ((mem_initSegLe J w r
          m c).mpr ⟨hcw, .inr hcm⟩)
        have hsub_c : Sub E (iSg J w r c) (initSegLe J w r c) := hsub_seg hcw hcl
        have hres_eq : rF J gm (iSg J w r c) = rF J gc' (iSg J w r c) := by
          refine fnX J (fnRs J hgm_func hsub_m) (fnRs J (hAtt_func hagc) hsub_c) fun z hz => ?_
          rw [apRs J hgm_func hsub_m hz, apRs J (hAtt_func hagc) hsub_c hz]
          rcases (mIg J w r c z).mp hz with ⟨hzw, hzc⟩
          have hzi : E z (iSg J w r m) := (mIg J w r m z).mpr ⟨hzw, hwo.2.2.1 z c m hzw hcw hmw hzc
            hcm⟩
          have h1 : aP J gm z = aP J g0 z := apEq J hgm_func (hsub_m z hz) ((hgm_rel z _).mpr (.inl
            ⟨hzi, rfl⟩))
          exact h1.trans (hg0_eq hci hagc z (hsub_c z hz))
        rw [hres_eq]; exact hAtt_step hagc hcl
    exact hmna ⟨gm, hAtt_mem hgm_att, hgm_att⟩
  let f := mR J w b (R := fun a y => ∃ g : V, E g pwb ∧ Attempt a g ∧ RH E g a y) (fBX (fc pwb) (fA
    (fS2 hAttDef z0.wk ft_head) (fR ft_head z0.wk z1.wk)))
  have hf : Fn E f w b := by
    refine fnMk J _ (fun a ha => ?_) (fun a y1 y2 ha _ _ h₁ h₂ => ?_)
    · obtain ⟨g, hgp, hag⟩ := htot a ha
      have hal : E a (initSegLe J w r a) := (mem_initSegLe J w r a a).mpr ⟨ha, .inl rfl⟩
      exact ⟨aP J g a, apMm J (hAtt_func hag) hal, g, hgp, hag, apRl J (hAtt_func hag) hal⟩
    · rcases h₁ with ⟨g₁, _, ha1, hr₁⟩; rcases h₂ with ⟨g₂, _, ha2, hr₂⟩
      have hal : E a (initSegLe J w r a) := (mem_initSegLe J w r a a).mpr ⟨ha, .inl rfl⟩
      rw [← apEq J (hAtt_func ha1) hal hr₁, ← apEq J (hAtt_func ha2) hal hr₂]
      exact hcoh ha1 ha2 hal hal
  have hf_eq : ∀ {a g}, Attempt a g → ∀ c, E c (initSegLe J w r a) → aP J f c = aP J g c := by
    intro a g hag c hc; have hcw : E c w := ((mem_initSegLe J w r a c).mp hc).1
    obtain ⟨gc, hgcp, hagc⟩ := htot c hcw
    have hcl : E c (initSegLe J w r c) := (mem_initSegLe J w r c c).mpr ⟨hcw, .inl rfl⟩
    have h1 : aP J f c = aP J gc c := apEq J hf hcw ((rMk J w b _ c _).mpr ⟨hcw, apMm J (hAtt_func
      hagc) hcl, gc, hgcp, hagc, apRl J (hAtt_func hagc) hcl⟩)
    exact h1.trans (hcoh hagc hag hcl hc)
  refine ⟨f, hf, fun a ha => ?_⟩
  obtain ⟨g, _, hag⟩ := htot a ha
  have hal : E a (initSegLe J w r a) := (mem_initSegLe J w r a a).mpr ⟨ha, .inl rfl⟩
  have hsub_w : Sub E (iSg J w r a) w := fun z hz => ((mIg J w r a z).mp hz).1
  have hsub_a : Sub E (iSg J w r a) (initSegLe J w r a) := hsub_seg ha hal
  have hres : rF J f (iSg J w r a) = rF J g (iSg J w r a) := by
    refine fnX J (fnRs J hf hsub_w) (fnRs J (hAtt_func hag) hsub_a) fun z hz => ?_
    rw [apRs J hf hsub_w hz, apRs J (hAtt_func hag) hsub_a hz]; exact hf_eq hag z (hsub_a z hz)
  rw [hres, hf_eq hag a hal]; exact hAtt_step hag hal
private def OIs (E : V → V → Prop) (w₁ r1 w2 r2 : V) : Prop := ∃ f : V, BFn E f w₁ w2 ∧ ∀ x y fx fy
  : V, E x w₁ → E y w₁ → RH E f x fx → RH E f y fy → (RH E r1 x y ↔ RH E r2 fx fy)
private lemma fWO {k : ℕ} {w r : (Fin k → V) → V} (hw : FOT k w) (hr : FOT k r) : FOD E k (fun xs
  => SWO E (w xs) (r xs)) := fA (fU (fI (fM ft_head hr.wk) (fX (fX (fA (fM ft_head.wk hw.wk.wk.wk)
  (fA (fM ft_head hw.wk.wk.wk) (fOp ft_head.wk ft_head ft_head.wk.wk))))))) (fA (fU (fI (fM ft_head
  hw.wk) (fN (fR hr.wk ft_head ft_head)))) (fA (fU (fU (fU (fI (fM ft_head.wk.wk hw.wk.wk.wk) (fI
  (fM ft_head.wk hw.wk.wk.wk) (fI (fM ft_head hw.wk.wk.wk) (fI (fR hr.wk.wk.wk ft_head.wk.wk
  ft_head.wk) (fI (fR hr.wk.wk.wk ft_head.wk ft_head) (fR hr.wk.wk.wk ft_head.wk.wk
  ft_head))))))))) (fA (fU (fU (fI (fM ft_head.wk hw.wk.wk) (fI (fM ft_head hw.wk.wk) (fO (fR
  hr.wk.wk ft_head.wk ft_head) (fO (fQ ft_head.wk ft_head) (fR hr.wk.wk ft_head ft_head.wk)))))))
  (fU (fI (fo_isSub ft_head hw.wk) (fI (fX (fM ft_head ft_head.wk)) (fX (fA (fM ft_head ft_head.wk)
  (fU (fI (fM ft_head ft_head.wk.wk) (fO (fQ ft_head.wk ft_head) (fR hr.wk.wk.wk ft_head.wk
  ft_head))))))))))))
private lemma fOI {k : ℕ} {w₁ r1 w2 r2 : (Fin k → V) → V} (hw₁ : FOT k w₁) (hr₁ : FOT k r1) (hw2 :
  FOT k w2) (hr₂ : FOT k r2) : FOD E k (fun xs => OIs E (w₁ xs) (r1 xs) (w2 xs) (r2 xs)) := fX (fA
  (fo_isBij ft_head hw₁.wk hw2.wk) (fU (fU (fU (fU (fI (fM ft_head.wk.wk.wk hw₁.wk.wk.wk.wk.wk) (fI
  (fM ft_head.wk.wk hw₁.wk.wk.wk.wk.wk) (fI (fR ft_head.wk.wk.wk.wk ft_head.wk.wk.wk ft_head.wk)
  (fI (fR ft_head.wk.wk.wk.wk ft_head.wk.wk ft_head) (fE (fR hr₁.wk.wk.wk.wk.wk ft_head.wk.wk.wk
  ft_head.wk.wk) (fR hr₂.wk.wk.wk.wk.wk ft_head.wk ft_head)))))))))))
private lemma oiI (J : ZM E) (w₁ r1 w2 r2 : V) : OIs E w₁ r1 w2 r2 ↔ ∃ f : V, BFn E f w₁ w2 ∧ ∀ x y
  : V, E x w₁ → E y w₁ → (RH E r1 x y ↔ RH E r2 (aP J f x) (aP J f y)) := by
  refine ⟨fun ⟨f, hf, hord⟩ => ⟨f, hf, fun x y hx hy => hord x y _ _ hx hy (apRl J hf.1.1 hx) (apRl
    J hf.1.1 hy)⟩, fun ⟨f, hf, hord⟩ => ⟨f, hf, fun x y fx fy hx hy hfx hfy => ?_⟩⟩
  rw [← apEq J hf.1.1 hx hfx, ← apEq J hf.1.1 hy hfy]; exact hord x y hx hy
private lemma orderIso_refl (J : ZM E) (w r : V) : OIs E w r w r := by
  rw [oiI J]
  let idf := mR J w w (R := fun x y => x = y) (fQ z0 z1)
  have hfn : Fn E idf w w := fnMk J _ (fun x hx => ⟨x, hx, rfl⟩) (fun _ _ _ _ _ _ h₁ h₂ =>
    h₁.symm.trans h₂)
  have happ : ∀ x, E x w → aP J idf x = x := fun x hx => apEq J hfn hx ((rMk J w w _ x x).mpr ⟨hx,
    hx, rfl⟩)
  refine ⟨idf, ⟨(ijI J hfn).mpr fun x1 x2 hx₁ hx2 heq => by
      rwa [happ x1 hx₁, happ x2 hx2] at heq,
    fun y hy => ⟨y, hy, (rMk J w w _ y y).mpr ⟨hy, hy, rfl⟩⟩⟩,
    fun x y hx hy => by rw [happ x hx, happ y hy]⟩
private lemma oiS (J : ZM E) {w₁ r1 w2 r2 : V} (h : OIs E w₁ r1 w2 r2) : OIs E w2 r2 w₁ r1 := by
  obtain ⟨f, hf, hord⟩ := (oiI J w₁ r1 w2 r2).mp h; rw [oiI J]; have hinv := bjI J hf
  have hfg : ∀ y, E y w2 → aP J f (aP J (iF J f w₁ w2) y) = y := fun y hy => by
    have hr := apRl J hinv.1.1 hy
    rcases (rMk J w2 w₁ _ y _).mp hr with ⟨_, hx, hfr⟩
    exact apEq J hf.1.1 hx hfr
  refine ⟨iF J f w₁ w2, hinv, fun y1 y2 hy1 hy2 => ?_⟩
  have h1 := hord _ _ (apMm J hinv.1.1 hy1) (apMm J hinv.1.1 hy2)
  rw [hfg y1 hy1, hfg y2 hy2] at h1; exact h1.symm
private lemma oiT (J : ZM E) {w₁ r1 w2 r2 w3 r3 : V} (h₁ : OIs E w₁ r1 w2 r2) (h₂ : OIs E w2 r2 w3
  r3) : OIs E w₁ r1 w3 r3 := by
  obtain ⟨f, hf, hfo⟩ := (oiI J w₁ r1 w2 r2).mp h₁
  obtain ⟨g, hg, hgo⟩ := (oiI J w2 r2 w3 r3).mp h₂; rw [oiI J]; have hcf := isInj_comp J hf.1 hg.1
  refine ⟨cF J g f w₁ w3, ⟨hcf, fun z hz => ?_⟩, fun x y hx hy => ?_⟩
  · obtain ⟨y, hy, hgy⟩ := hg.2 z hz
    obtain ⟨x, hx, hfx⟩ := hf.2 y hy; refine ⟨x, hx, ?_⟩
    rw [rAp J hcf.1 hx, app_comp J hf.1.1 hg.1.1 hx, apEq J hf.1.1 hx hfx, apEq J hg.1.1 hy hgy]
  · rw [app_comp J hf.1.1 hg.1.1 hx, app_comp J hf.1.1 hg.1.1 hy]
    exact (hfo x y hx hy).trans (hgo _ _ (apMm J hf.1.1 hx) (apMm J hf.1.1 hy))
private lemma wo_not_embed_initSeg (J : ZM E) {w r a f : V} (hwo : SWO E w r) (ha : E a w) (hf : Fn
  E f w (iSg J w r a)) (hmono : ∀ x y : V, E x w → E y w → RH E r x y → RH E r (aP J f x) (aP J f
  y)) : False := by
  have hfa : RH E r (aP J f a) a := ((mIg J w r a _).mp (apMm J hf ha)).2
  obtain ⟨m, hmw, ⟨y, hfy, hym⟩, hmin⟩ := wo_min J hwo (P := fun x => ∃ y : V, RH E f x y ∧ RH E r
    y x) (fX (fA (fR (fc f) z1 z0) (fR (fc r) z0 z1))) ⟨a, ha, aP J f a, apRl J hf ha, hfa⟩
  have hyeq : aP J f m = y := apEq J hf hmw hfy
  have hyw : E y w := ((mIg J w r a y).mp (hyeq ▸ apMm J hf hmw)).1
  have hfy_lt : RH E r (aP J f y) y := hyeq ▸ hmono y m hyw hmw hym
  rcases hmin y hyw ⟨aP J f y, apRl J hf hyw, hfy_lt⟩ with rfl | hmy
  · exact hwo.2.1 m hmw hym
  · exact wo_not_both hwo hmw hyw hmy hym
private lemma noO (J : ZM E) {w r a : V} (hwo : SWO E w r) (ha : E a w) : ¬ OIs E w r (iSg J w r a)
  r := by
  intro hiso; obtain ⟨f, hf, hord⟩ := (oiI J w r (iSg J w r a) r).mp hiso
  exact wo_not_embed_initSeg J hwo ha hf.1.1 fun x y hx hy h => (hord x y hx hy).mp h
private lemma woS (J : ZM E) {w r s : V} (hwo : SWO E w r) (hs : Sub E s w) : SWO E s (mR J s s (R
  := fun x y => RH E r x y) (fR (fc r) z0 z1)) := by
  refine ⟨fun p hp => ?_, fun x hx h => ?_, fun x y z hx hy hz h₁ h₂ => ?_, fun x y hx hy => ?_,
    fun u hu hne => ?_⟩
  · obtain ⟨x, y, hx, hy, rfl, _⟩ := (mMk J s s _ p).mp hp
    exact ⟨x, y, hx, hy, opIs J x y⟩
  · exact hwo.2.1 x (hs x hx) ((rMk J s s _ x x).mp h).2.2
  · exact (rMk J s s _ x z).mpr ⟨hx, hz, hwo.2.2.1 x y z (hs x hx) (hs y hy) (hs z hz) ((rMk J s s
      _ x y).mp h₁).2.2 ((rMk J s s _ y z).mp h₂).2.2⟩
  · rcases hwo.2.2.2.1 x y (hs x hx) (hs y hy) with h | h | h
    · exact .inl ((rMk J s s _ x y).mpr ⟨hx, hy, h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr ((rMk J s s _ y x).mpr ⟨hy, hx, h⟩))
  · obtain ⟨m, hmu, hmin⟩ := hwo.2.2.2.2 u (fun z hz => hs z (hu z hz)) hne
    exact ⟨m, hmu, fun x hxu => (hmin x hxu).imp_right fun h => (rMk J s s _ m x).mpr ⟨hu m hmu, hu
      x hxu, h⟩⟩
private lemma oiL (J : ZM E) {w₁ r1 w2 r2 a1 : V} (hwo1 : SWO E w₁ r1) (hwo2 : SWO E w2 r2) (hiso :
  OIs E w₁ r1 w2 r2) (ha1 : E a1 w₁) : ∃ a2 : V, E a2 w2 ∧ OIs E (iSg J w₁ r1 a1) r1 (iSg J w2 r2
  a2) r2 := by
  let _ := hwo1; let _ := hwo2; obtain ⟨f, hf, hord⟩ := (oiI J w₁ r1 w2 r2).mp hiso
  let a2 := aP J f a1; have ha2 : E a2 w2 := apMm J hf.1.1 ha1
  have hsub : Sub E (iSg J w₁ r1 a1) w₁ := fun z hz => ((mIg J w₁ r1 a1 z).mp hz).1
  let g := rF J f (iSg J w₁ r1 a1); have hgf0 : Fn E g (iSg J w₁ r1 a1) w2 := fnRs J hf.1.1 hsub
  have hgf : Fn E g (iSg J w₁ r1 a1) (iSg J w2 r2 a2) := by
    refine ⟨fun p hp => ?_, hgf0.2⟩
    obtain ⟨x, y, hx, _, hop⟩ := hgf0.1 p hp; have hpeq := (opIf J x y p).mp hop
    have hyeq : y = aP J f x := ((apEq J hgf0 hx ((relHolds_iff J g x y).mpr (hpeq ▸
      hp))).symm.trans (apRs J hf.1.1 hsub hx))
    rcases (mIg J w₁ r1 a1 x).mp hx with ⟨hxw, hxa⟩
    have hya : E y (iSg J w2 r2 a2) := (mIg J w2 r2 a2 y).mpr ⟨hyeq ▸ apMm J hf.1.1 hxw, hyeq ▸
      (hord x a1 hxw ha1).mp hxa⟩
    exact ⟨x, y, hx, hya, hop⟩
  have hga : ∀ x, E x (iSg J w₁ r1 a1) → aP J g x = aP J f x := fun x hx => apRs J hf.1.1 hsub hx
  refine ⟨a2, ha2, (oiI J _ r1 _ r2).mpr ⟨g, ⟨(ijI J hgf).mpr fun x1 x2 hx₁ hx2 heq => ?_, fun y hy
    => ?_⟩, fun x y hx hy => ?_⟩⟩
  · rw [hga x1 hx₁, hga x2 hx2] at heq
    exact (ijI J hf.1.1).mp hf.1 x1 x2 (hsub x1 hx₁) (hsub x2 hx2) heq
  · rcases (mIg J w2 r2 a2 y).mp hy with ⟨hyw, hya⟩
    obtain ⟨x, hxw, hfx⟩ := hf.2 y hyw; have hxeq := apEq J hf.1.1 hxw hfx
    have hxi : E x (iSg J w₁ r1 a1) := (mIg J w₁ r1 a1 x).mpr ⟨hxw, (hord x a1 hxw ha1).mpr
      (hxeq.symm ▸ hya)⟩
    exact ⟨x, hxi, (rAp J hgf hxi).mpr ((hga x hxi).trans hxeq).symm⟩
  · rw [hga x hx, hga y hy]
    exact hord x y (hsub x hx) (hsub y hy)
private lemma oiU (J : ZM E) {w r a1 a2 : V} (hwo : SWO E w r) (ha1 : E a1 w) (ha2 : E a2 w) (hiso
  : OIs E (iSg J w r a1) r (iSg J w r a2) r) : a1 = a2 := by
  have hfalse : ∀ {b1 b2}, E b1 w → E b2 w → RH E r b1 b2 → OIs E (iSg J w r b1) r (iSg J w r b2) r
    → False := by
    intro b1 b2 hb1 hb2 hlt h; let s₂ := iSg J w r b2
    have hs₂ : Sub E s₂ w := fun z hz => ((mIg J w r b2 z).mp hz).1
    let r2 := mR J s₂ s₂ (R := fun x y => RH E r x y) (fR (fc r) z0 z1)
    have hwo2 : SWO E s₂ r2 := woS J hwo hs₂
    have hb1s : E b1 s₂ := (mIg J w r b2 b1).mpr ⟨hb1, hlt⟩
    have hseg : iSg J s₂ r2 b1 = iSg J w r b1 := by
      refine J.1 _ _ fun z => (mIg J s₂ r2 b1 z).trans (Iff.trans ?_ (mIg J w r b1 z).symm)
      refine ⟨fun ⟨hzs, hzr⟩ => ⟨hs₂ z hzs, ((rMk J s₂ s₂ _ z b1).mp hzr).2.2⟩, fun ⟨hzw, hzb1⟩ =>
        ?_⟩
      have hzs : E z s₂ := (mIg J w r b2 z).mpr ⟨hzw, hwo.2.2.1 z b1 b2 hzw hb1 hb2 hzb1 hlt⟩
      exact ⟨hzs, (rMk J s₂ s₂ _ z b1).mpr ⟨hzs, hb1s, hzb1⟩⟩
    obtain ⟨f, hf, hord⟩ := (oiI J s₂ r (iSg J w r b1) r).mp (oiS J h)
    have hf' : Fn E f s₂ (iSg J s₂ r2 b1) := hseg.symm ▸ hf.1.1
    refine wo_not_embed_initSeg J hwo2 hb1s hf' fun x y hx hy hxy => ?_
    have hfx : E (aP J f x) s₂ := ((mIg J s₂ r2 b1 _).mp (apMm J hf' hx)).1
    have hfy : E (aP J f y) s₂ := ((mIg J s₂ r2 b1 _).mp (apMm J hf' hy)).1
    exact (rMk J s₂ s₂ _ _ _).mpr ⟨hfx, hfy, (hord x y hx hy).mp ((rMk J s₂ s₂ _ x y).mp hxy).2.2⟩
  rcases hwo.2.2.2.1 a1 a2 ha1 ha2 with hlt | heq | hlt
  · exact exF (hfalse ha1 ha2 hlt hiso)
  · exact heq
  · exact exF (hfalse ha2 ha1 hlt (oiS J hiso))
private lemma wo_compare (J : ZM E) {w₁ r1 w2 r2 : V} (hwo1 : SWO E w₁ r1) (hwo2 : SWO E w2 r2) :
  OIs E w₁ r1 w2 r2 ∨ (∃ a2 : V, E a2 w2 ∧ OIs E w₁ r1 (iSg J w2 r2 a2) r2) ∨ (∃ a1 : V, E a1 w₁ ∧
  OIs E (iSg J w₁ r1 a1) r1 w2 r2) := by
  let sngs := sS J (pS J w2) (P := fun s => ∃ y : V, E y w2 ∧ UPr E y y s) (fBX (fc w2) (fUp z0 z0
    z1))
  let opt := bU J (sG J (eM J)) sngs
  have hsng_mem : ∀ y, E y w2 → E (sG J y) opt := fun y hy => by
    rw [mBu J]; right; refine (mSp J (pS J w2) _ (sG J y)).mpr ⟨?_, y, hy, mUp J y y⟩
    rw [mPs J]; intro z hz; rw [mSg J] at hz; exact hz ▸ hy
  have hemp_mem : E (eM J) opt := (mBu J _ _ _).mpr (.inl ((mSg J _ _).mpr rfl))
  have hsng_ne_emp : ∀ y : V, sG J y ≠ eM J := fun y h => not_mem_emp J y (h ▸ (mSg J y y).mpr rfl)
  let Avail : V → V → V → Prop := fun a g z => E z w2 ∧ ∀ u s : V, E u w₁ → RH E r1 u a → UPr E z z
    s → ¬ RH E g u s
  have hAvailDef : FOD E 3 (fun zs => Avail (zs 0) (zs 1) (zs 2)) := fA (fM z2 (fc w2)) (fU (fU (fI
    (fM z1 (fc w₁)) (fI (fR (fc r1) z1 z2) (fI (fUp z4 z4 z0) (fN (fR z3 z1 z0)))))))
  let Step : V → V → V → Prop := fun a g v => (∃ z : V, Avail a g z ∧ UPr E z z v ∧ ∀ z' : V, Avail
    a g z' → z = z' ∨ RH E r2 z z') ∨ ((∀ z : V, ¬ Avail a g z) ∧ ESt E v)
  have hStepDef : FOD E 3 (fun zs => Step (zs 0) (zs 1) (zs 2)) := fO (fX (fA (fS3 hAvailDef z1 z2
    z0) (fA (fUp z0 z0 z3) (fU (fI (fS3 hAvailDef z2 z3 z0) (fO (fQ z1 z0) (fR (fc r2) z1 z0)))))))
    (fA (fU (fN (fS3 hAvailDef z1 z2 z0))) (fo_isEmpty z2))
  have hAv1 : ∀ a g, FOD E 1 (fun zs => Avail a g (zs 0)) := fun a g => fS3 hAvailDef (fc a) (fc g)
    z0
  obtain ⟨f, hf, hstep⟩ := wfR J hwo1 opt hStepDef
    (fun a g _ _ => by
      by_cases hex : ∃ z : V, E z w2 ∧ Avail a g z
      · obtain ⟨m, hmw, hma, hmin⟩ := wo_min J hwo2 (hAv1 a g) hex
        exact ⟨sG J m, hsng_mem m hmw, .inl ⟨m, hma, mUp J m m, fun z' hz' => hmin z' hz'.1 hz'⟩⟩
      · exact ⟨eM J, hemp_mem, .inr ⟨fun z hz => hex ⟨z, hz.1, hz⟩, not_mem_emp J⟩⟩)
    (fun a g v1 v2 _ _ _ _ h₁ h₂ => by
      rcases h₁ with ⟨z₁, hz1, hv₁, hm₁⟩ | ⟨hn1, hv₁⟩ <;>
        rcases h₂ with ⟨z₂, hz2, hv2, hm2⟩ | ⟨hn2, hv2⟩
      · have heq : z₁ = z₂ := by
          rcases hm₁ z₂ hz2 with h | h12
          · exact h
          · rcases hm2 z₁ hz1 with h | h21
            · exact h.symm
            · exact exF (wo_not_both hwo2 hz1.1 hz2.1 h12 h21)
        rw [(upI J z₁ z₁ v1).mp hv₁, (upI J z₂ z₂ v2).mp hv2, heq]
      · exact exF (hn2 z₁ hz1)
      · exact exF (hn1 z₂ hz2)
      · rw [(emI J v1).mp hv₁, (emI J v2).mp hv2])
  have hav_iff : ∀ {a z}, E a w₁ → (Avail a (rF J f (iSg J w₁ r1 a)) z ↔ E z w2 ∧ ∀ u, E u w₁ → RH
    E r1 u a → aP J f u ≠ sG J z) := by
    intro a z _
    have hsub : Sub E (iSg J w₁ r1 a) w₁ := fun x hx => ((mIg J w₁ r1 a x).mp hx).1
    refine and_congr_right fun _ => ⟨fun h u hu hua heq => ?_, fun h u s hu hua hs hr => ?_⟩
    · have hui : E u (iSg J w₁ r1 a) := (mIg J w₁ r1 a u).mpr ⟨hu, hua⟩
      exact h u (sG J z) hu hua (mUp J z z) ((rel_resFunc J f _ u _).mpr ⟨hui, heq ▸ apRl J hf hu⟩)
    · have hse := (upI J z z s).mp hs
      have hfr := ((rel_resFunc J f _ u s).mp hr).2
      exact h u hu hua ((apEq J hf hu hfr).trans hse)
  have hf_mono : ∀ {a1 a2 z₁ z₂}, E a1 w₁ → E a2 w₁ → RH E r1 a1 a2 → aP J f a1 = sG J z₁ → aP J f
    a2 = sG J z₂ → RH E r2 z₁ z₂ := by
    intro a1 a2 z₁ z₂ ha1 ha2 h12 he₁ he2
    rcases hstep a1 ha1 with ⟨w1', hw1', hvw1, hmin1⟩ | ⟨_, hv₁⟩
    · have heq1 : z₁ = w1' := sng_inj J (he₁.symm.trans ((upI J _ _ _).mp hvw1))
      subst heq1
      rcases hstep a2 ha2 with ⟨w2', hw2', hvw2, _⟩ | ⟨_, hv2⟩
      · have heq2 : z₂ = w2' := sng_inj J (he2.symm.trans ((upI J _ _ _).mp hvw2))
        subst heq2
        rcases (hav_iff ha2).mp hw2' with ⟨hz2w, hnot2⟩
        have hav1 : Avail a1 (rF J f (iSg J w₁ r1 a1)) z₂ := (hav_iff ha1).mpr ⟨hz2w, fun u hu hua1
          => hnot2 u hu (hwo1.2.2.1 u a1 a2 hu ha1 ha2 hua1 h12)⟩
        rcases hmin1 z₂ hav1 with rfl | hlt
        · exact exF (hnot2 a1 ha1 h12 he₁)
        · exact hlt
      · exact exF (hsng_ne_emp z₂ (he2.symm.trans ((emI J _).mp hv2)))
    · exact exF (hsng_ne_emp z₁ (he₁.symm.trans ((emI J _).mp hv₁)))
  have hf_down : ∀ {a y z}, E a w₁ → aP J f a = sG J y → E z w2 → RH E r2 z y → ∃ u, E u w₁ ∧ RH E
    r1 u a ∧ aP J f u = sG J z := by
    intro a y z ha he hzw hzy
    rcases hstep a ha with ⟨y', hy', hvy, hmin⟩ | ⟨_, hv⟩
    · have heq : y = y' := sng_inj J (he.symm.trans ((upI J _ _ _).mp hvy))
      subst heq; apply byC; intro hno
      have hav : Avail a (rF J f (iSg J w₁ r1 a)) z := (hav_iff ha).mpr ⟨hzw, fun u hu hua heu =>
        hno ⟨u, hu, hua, heu⟩⟩
      rcases hmin z hav with he | hyz
      · exact hwo2.2.1 z hzw (he ▸ hzy)
      · exact wo_not_both hwo2 hy'.1 hzw hyz hzy
    · exact exF (hsng_ne_emp y (he.symm.trans ((emI J _).mp hv)))
  have hf_cases : ∀ {a}, E a w₁ → aP J f a = eM J ∨ ∃ z, E z w2 ∧ aP J f a = sG J z := by
    intro a ha
    rcases hstep a ha with ⟨z, hz, hv, _⟩ | ⟨_, hv⟩
    · exact .inr ⟨z, hz.1, (upI J z z _).mp hv⟩
    · exact .inl ((emI J _).mp hv)
  by_cases hemp : ∃ a : V, E a w₁ ∧ RH E f a (eM J)
  · obtain ⟨a1, ha1, hfa1, hmin1⟩ := wo_min J hwo1 (P := fun a => RH E f a (eM J)) (fR (fc f) z0
      (fc (eM J))) hemp
    have hfa1_eq : aP J f a1 = eM J := apEq J hf ha1 hfa1; let s₁ := iSg J w₁ r1 a1
    have hgood : ∀ u, E u s₁ → ∃ z, E z w2 ∧ aP J f u = sG J z := by
      intro u hu
      rcases (mIg J w₁ r1 a1 u).mp hu with ⟨huw, hua⟩
      rcases hf_cases huw with he | hz
      · rcases hmin1 u huw (he ▸ apRl J hf huw) with he' | hau
        · exact exF (hwo1.2.1 u huw (he' ▸ hua))
        · exact exF (wo_not_both hwo1 ha1 huw hau hua)
      · exact hz
    let g := mR J s₁ w2 (R := fun u z => ∃ s : V, UPr E z z s ∧ RH E f u s) (fX (fA (fUp z2 z2 z0)
      (fR (fc f) z1 z0)))
    have hgf : Fn E g s₁ w2 := fnMk J _
      (fun u hu => by
        obtain ⟨z, hzw, he⟩ := hgood u hu
        exact ⟨z, hzw, sG J z, mUp J z z, he ▸ apRl J hf ((mIg J w₁ r1 a1 u).mp hu).1⟩)
      (fun u z₁ z₂ hu _ _ ⟨s1', hs1', hr₁⟩ ⟨s2', hs2', hr₂⟩ => by
        have huw := ((mIg J w₁ r1 a1 u).mp hu).1
        have h1 := (apEq J hf huw hr₁).trans ((upI J _ _ _).mp hs1')
        have h2 := (apEq J hf huw hr₂).trans ((upI J _ _ _).mp hs2')
        exact sng_inj J (h1.symm.trans h2))
    have hgspec : ∀ u, E u s₁ → aP J f u = sG J (aP J g u) := fun u hu => by
      rcases (rMk J s₁ w2 _ u _).mp (apRl J hgf hu) with ⟨_, _, s, hs, hr⟩
      exact (apEq J hf ((mIg J w₁ r1 a1 u).mp hu).1 hr).trans ((upI J _ _ _).mp hs)
    have hgord : ∀ u1 u2, E u1 s₁ → E u2 s₁ → (RH E r1 u1 u2 ↔ RH E r2 (aP J g u1) (aP J g u2)) :=
      by
      intro u1 u2 hu1 hu2; have hw1' := ((mIg J w₁ r1 a1 u1).mp hu1).1
      have hw2' := ((mIg J w₁ r1 a1 u2).mp hu2).1
      refine ⟨fun h => hf_mono hw1' hw2' h (hgspec u1 hu1) (hgspec u2 hu2), fun h => ?_⟩
      rcases hwo1.2.2.2.1 u1 u2 hw1' hw2' with h' | rfl | h'
      · exact h'
      · exact exF (hwo2.2.1 _ (apMm J hgf hu1) h)
      · exact exF (wo_not_both hwo2 (apMm J hgf hu1) (apMm J hgf hu2) h (hf_mono hw2' hw1' h'
          (hgspec u2 hu2) (hgspec u1 hu1)))
    refine .inr (.inr ⟨a1, ha1, (oiI J s₁ r1 w2 r2).mpr ⟨g, ⟨(ijI J hgf).mpr fun u1 u2 hu1 hu2 heq
      => ?_, fun z hzw => ?_⟩, hgord⟩⟩)
    · have hw1' := ((mIg J w₁ r1 a1 u1).mp hu1).1
      have hw2' := ((mIg J w₁ r1 a1 u2).mp hu2).1
      rcases hwo1.2.2.2.1 u1 u2 hw1' hw2' with h | h | h
      · have hlt := (hgord u1 u2 hu1 hu2).mp h
        rw [heq] at hlt; exact exF (hwo2.2.1 _ (apMm J hgf hu2) hlt)
      · exact h
      · have hlt := (hgord u2 u1 hu2 hu1).mp h
        rw [heq] at hlt; exact exF (hwo2.2.1 _ (apMm J hgf hu2) hlt)
    · rcases hstep a1 ha1 with ⟨z', _, hv, _⟩ | ⟨hno, _⟩
      · exact exF (hsng_ne_emp z' (((upI J _ _ _).mp hv).symm.trans hfa1_eq))
      · have hnot : ¬ (E z w2 ∧ ∀ u, E u w₁ → RH E r1 u a1 → aP J f u ≠ sG J z) := fun h => hno z
          ((hav_iff ha1).mpr h)
        obtain ⟨u, huw, hua, heu⟩ : ∃ u, E u w₁ ∧ RH E r1 u a1 ∧ aP J f u = sG J z := byC fun hn =>
          hnot ⟨hzw, fun u hu hua heu => hn ⟨u, hu, hua, heu⟩⟩
        have hui : E u s₁ := (mIg J w₁ r1 a1 u).mpr ⟨huw, hua⟩
        exact ⟨u, hui, (rMk J s₁ w2 _ u z).mpr ⟨hui, hzw, sG J z, mUp J z z, heu ▸ apRl J hf huw⟩⟩
  · have hgood : ∀ a, E a w₁ → ∃ z, E z w2 ∧ aP J f a = sG J z := fun a ha => (hf_cases
      ha).resolve_left fun he => hemp ⟨a, ha, he ▸ apRl J hf ha⟩
    let g := mR J w₁ w2 (R := fun a z => ∃ s : V, UPr E z z s ∧ RH E f a s) (fX (fA (fUp z2 z2 z0)
      (fR (fc f) z1 z0)))
    have hgf : Fn E g w₁ w2 := fnMk J _
      (fun a ha => by
        obtain ⟨z, hzw, he⟩ := hgood a ha
        exact ⟨z, hzw, sG J z, mUp J z z, he ▸ apRl J hf ha⟩)
      (fun a z₁ z₂ ha _ _ ⟨s1', hs1', hr₁⟩ ⟨s2', hs2', hr₂⟩ => sng_inj J (((apEq J hf ha hr₁).trans
        ((upI J _ _ _).mp hs1')).symm.trans ((apEq J hf ha hr₂).trans ((upI J _ _ _).mp hs2'))))
    have hgspec : ∀ a, E a w₁ → aP J f a = sG J (aP J g a) := fun a ha => by
      rcases (rMk J w₁ w2 _ a _).mp (apRl J hgf ha) with ⟨_, _, s, hs, hr⟩
      exact (apEq J hf ha hr).trans ((upI J _ _ _).mp hs)
    have hgord : ∀ a1 a2, E a1 w₁ → E a2 w₁ → (RH E r1 a1 a2 ↔ RH E r2 (aP J g a1) (aP J g a2)) :=
      by
      intro a1 a2 ha1 ha2
      refine ⟨fun h => hf_mono ha1 ha2 h (hgspec a1 ha1) (hgspec a2 ha2), fun h => ?_⟩
      rcases hwo1.2.2.2.1 a1 a2 ha1 ha2 with h' | rfl | h'
      · exact h'
      · exact exF (hwo2.2.1 _ (apMm J hgf ha1) h)
      · exact exF (wo_not_both hwo2 (apMm J hgf ha1) (apMm J hgf ha2) h (hf_mono ha2 ha1 h' (hgspec
          a2 ha2) (hgspec a1 ha1)))
    have hginj : IFn E g w₁ w2 := (ijI J hgf).mpr fun a1 a2 ha1 ha2 heq => by
      rcases hwo1.2.2.2.1 a1 a2 ha1 ha2 with h | h | h
      · have hlt := (hgord a1 a2 ha1 ha2).mp h
        rw [heq] at hlt; exact exF (hwo2.2.1 _ (apMm J hgf ha2) hlt)
      · exact h
      · have hlt := (hgord a2 a1 ha2 ha1).mp h
        rw [heq] at hlt; exact exF (hwo2.2.1 _ (apMm J hgf ha2) hlt)
    by_cases hmiss : ∃ z : V, E z w2 ∧ ¬ ∃ a : V, E a w₁ ∧ RH E g a z
    · obtain ⟨a2, ha2, hna2, hmin2⟩ := wo_min J hwo2 (P := fun z => ¬ ∃ a : V, E a w₁ ∧ RH E g a z)
        (fN (fBX (fc w₁) (fR (fc g) z0 z1))) hmiss
      have hrg : rgS J g w₁ w2 = iSg J w2 r2 a2 := by
        refine J.1 _ _ fun z => ?_
        rw [mRg J hgf, mIg J]
        refine ⟨fun ⟨a, ha, hga⟩ => ?_, fun ⟨hzw, hza⟩ => ?_⟩
        · have hzw : E z w2 := hga ▸ apMm J hgf ha
          refine ⟨hzw, ?_⟩
          rcases hwo2.2.2.2.1 z a2 hzw ha2 with h | rfl | h
          · exact h
          · exact exF (hna2 ⟨a, ha, hga ▸ apRl J hgf ha⟩)
          · obtain ⟨u, hu, _, heu⟩ := hf_down ha (hga ▸ hgspec a ha) ha2 h
            exact exF (hna2 ⟨u, hu, (rMk J w₁ w2 _ u a2).mpr ⟨hu, ha2, sG J a2, mUp J a2 a2, heu ▸
              apRl J hf hu⟩⟩)
        · apply byC; intro hnz
          have hnz' : ¬ ∃ a : V, E a w₁ ∧ RH E g a z := fun ⟨a, ha, hr⟩ => hnz ⟨a, ha, apEq J hgf
            ha hr⟩
          rcases hmin2 z hzw hnz' with he' | haz
          · exact hwo2.2.1 z hzw (he' ▸ hza)
          · exact wo_not_both hwo2 ha2 hzw haz hza
      have hbij : BFn E g w₁ (iSg J w2 r2 a2) := hrg ▸ bjR J hginj
      exact .inr (.inl ⟨a2, ha2, (oiI J w₁ r1 _ r2).mpr ⟨g, hbij, hgord⟩⟩)
    · refine .inl ((oiI J w₁ r1 w2 r2).mpr ⟨g, ⟨hginj, fun z hzw => ?_⟩, hgord⟩)
      exact byC fun hn => hmiss ⟨z, hzw, hn⟩
private noncomputable def om (J : ZM E) : V := sS J (Classical.choose J.infinity) (P := fun z => ∀
  i : V, IsInductiveSet E i → E z i) (fU (fI (fo_inductive z0) (fM z1 z0)))
private lemma isOmega_om (J : ZM E) : IsOmega E (om J) := fun z => by
  have hw₀ : IsInductiveSet E (Classical.choose J.infinity) := Classical.choose_spec J.infinity
  refine (mSp J (Classical.choose J.infinity) _ z).trans ?_
  exact ⟨fun h => h.2, fun h => ⟨h _ hw₀, h⟩⟩
private lemma isOmega_iff (J : ZM E) (w : V) : IsOmega E w ↔ w = om J := ⟨fun h => J.1 w (om J) fun
  z => (h z).trans (isOmega_om J z).symm, fun h => h ▸ isOmega_om J⟩
private lemma zOm (J : ZM E) : E (eM J) (om J) := by
  rw [isOmega_om J]; intro i ⟨⟨e, he, hei⟩, _⟩; rwa [(emI J e).mp he] at hei
private lemma sOm (J : ZM E) {n : V} (hn : E n (om J)) : E (sC J n) (om J) := by
  rw [isOmega_om J]; intro i hi; obtain ⟨sx, hsx, hsi⟩ := hi.2 n (((isOmega_om J n).mp hn) i hi)
  rwa [(scI J n sx).mp hsx] at hsi
private lemma isInductive_om (J : ZM E) : IsInductiveSet E (om J) := ⟨⟨eM J, not_mem_emp J, zOm J⟩,
  fun x hx => ⟨sC J x, mSc J x, sOm J hx⟩⟩
private lemma omD (J : ZM E) {P : V → Prop} (hP : FOD E 1 (fun zs => P (zs 0))) (h0 : P (eM J)) (hs
  : ∀ n : V, E n (om J) → P n → P (sC J n)) : ∀ n : V, E n (om J) → P n := by
  let s := sS J (om J) hP
  have hind : IsInductiveSet E s := ⟨⟨eM J, not_mem_emp J, (mSp J (om J) hP _).mpr ⟨zOm J, h0⟩⟩,
      fun x hx => by
        rcases (mSp J (om J) hP x).mp hx with ⟨hxo, hpx⟩
        exact ⟨sC J x, mSc J x, (mSp J (om J) hP _).mpr ⟨sOm J hxo, hs x hxo hpx⟩⟩⟩
  intro n hn; exact ((mSp J (om J) hP n).mp (((isOmega_om J n).mp hn) s hind)).2
private noncomputable def one (J : ZM E) : V := sC J (eM J)
private noncomputable def two (J : ZM E) : V := sC J (one J)
private lemma oOm (J : ZM E) : E (one J) (om J) := sOm J (zOm J)
private lemma tOm (J : ZM E) : E (two J) (om J) := sOm J (oOm J)
private lemma zero_ne_one (J : ZM E) : eM J ≠ one J := fun h =>
  not_mem_emp J (eM J) (by
    have h1 : E (eM J) (one J) := (mSc J _ _).mpr (.inr rfl); rwa [← h] at h1)
private lemma mem_one (J : ZM E) (z : V) : E z (one J) ↔ z = eM J := by
  rw [one, mSc J]
  exact ⟨fun h => h.resolve_left (not_mem_emp J z), Or.inr⟩
private lemma mem_two (J : ZM E) (z : V) : E z (two J) ↔ z = eM J ∨ z = one J := by
  rw [two, mSc J, mem_one J]
private lemma zero_mem_two (J : ZM E) : E (eM J) (two J) := (mem_two J _).mpr (.inl rfl)
private lemma one_mem_two (J : ZM E) : E (one J) (two J) := (mem_two J _).mpr (.inr rfl)
private lemma sN0 (J : ZM E) (x : V) : sC J x ≠ eM J := fun h => not_mem_emp J x (h ▸ (mSc J x
  x).mpr (.inr rfl))
private lemma om_zero_or_succ (J : ZM E) {n : V} (hn : E n (om J)) : n = eM J ∨ ∃ k : V, E k (om J)
  ∧ n = sC J k := by
  have h := omD J (P := fun x => x = eM J ∨ ∃ k : V, E k (om J) ∧ ScS E k x) (fO (fQ z0 (fc (eM
    J))) (fBX (fc (om J)) (fSc z0 z1))) (.inl rfl) (fun k hk _ => .inr ⟨k, hk, mSc J k⟩) n hn
  exact h.imp_right fun ⟨k, hk, hs⟩ => ⟨k, hk, (scI J k n).mp hs⟩
private lemma mOm (J : ZM E) {n k : V} (hn : E n (om J)) (hk : E k n) : E k (om J) := by
  refine omD J (P := fun x => ∀ k : V, E k x → E k (om J)) (fU (fI (fM z0 z1) (fM z0 (fc (om J)))))
    (fun k hk => exF (not_mem_emp J k hk))
    (fun m hm ih k hk => by
      rcases (mSc J m k).mp hk with h | rfl
      · exact ih k h
      · exact hm) n hn k hk
private lemma omT (J : ZM E) {n x y : V} (hn : E n (om J)) (hxy : E x y) (hyn : E y n) : E x n :=
  by
  refine omD J (P := fun m => ∀ x y : V, E x y → E y m → E x m) (fU (fU (fI (fM z1 z0) (fI (fM z0
    z2) (fM z1 z2))))) (fun _ y _ hy => exF (not_mem_emp J y hy))
    (fun m _ ih x y hxy hym => by
      rw [mSc J]
      rcases (mSc J m y).mp hym with hy | rfl
      · exact .inl (ih x y hxy hy)
      · exact .inl hxy) n hn x y hxy hyn
private lemma omI (J : ZM E) {n : V} (hn : E n (om J)) : ¬ E n n := by
  exact omD J (P := fun m => ¬ E m m) (fN (fM z0 z0)) (not_mem_emp J _)
    (fun m hm ih hss => by
      rcases (mSc J m (sC J m)).mp hss with h | heq
      · exact ih (omT J hm ((mSc J m m).mpr (.inr rfl)) h)
      · have : E m m := by have h1 := (mSc J m m).mpr (.inr rfl); rwa [heq] at h1
        exact ih this) n hn
private lemma succ_inj (J : ZM E) {m n : V} (hm : E m (om J)) (_ : E n (om J)) (h : sC J m = sC J
  n) : m = n := by
  have hmn : E m (sC J n) := h ▸ (mSc J m m).mpr (.inr rfl)
  rcases (mSc J n m).mp hmn with h1 | heq
  · have hnm : E n (sC J m) := h.symm ▸ (mSc J n n).mpr (.inr rfl)
    rcases (mSc J m n).mp hnm with h2 | heq
    · exact exF (omI J hm (omT J hm h1 h2))
    · exact heq.symm
  · exact heq
private lemma om0 (J : ZM E) {n : V} (hn : E n (om J)) : n = eM J ∨ E (eM J) n := omD J (P := fun m
  => m = eM J ∨ E (eM J) m) (fO (fQ z0 (fc (eM J))) (fM (fc (eM J)) z0)) (.inl rfl) (fun m _ ih =>
  .inr ((mSc J m (eM J)).mpr (ih.imp_left Eq.symm |> Or.symm))) n hn
private lemma omS (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) (h : E m n) : E (sC J m)
  n ∨ sC J m = n := by
  let _ := hm
  revert h
  exact omD J (P := fun k => E m k → E (sC J m) k ∨ sC J m = k) (fI (fM (fc m) z0) (fO (fM (fc (sC
    J m)) z0) (fQ (fc (sC J m)) z0))) (fun h0 => exF (not_mem_emp J m h0))
    (fun k _ ih hmk => by
      rcases (mSc J k m).mp hmk with hlt | rfl
      · rcases ih hlt with h1 | h1
        · exact .inl ((mSc J k _).mpr (.inl h1))
        · exact .inl ((mSc J k _).mpr (.inr h1))
      · exact .inr rfl) n hn
private lemma omC (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : E m n ∨ m = n ∨ E n m
  := by
  refine omD J (P := fun k => E m k ∨ m = k ∨ E k m) (fO (fM (fc m) z0) (fO (fQ (fc m) z0) (fM z0
    (fc m)))) ?_ ?_ n hn
  · rcases om0 J hm with rfl | h
    · exact .inr (.inl rfl)
    · exact .inr (.inr h)
  · intro k hk ih
    rcases ih with h | he | h
    · exact .inl ((mSc J k m).mpr (.inl h))
    · exact .inl ((mSc J k m).mpr (.inr he))
    · rcases omS J hk hm h with h1 | h1
      · exact .inr (.inr h1)
      · exact .inr (.inl h1.symm)
private noncomputable def omLt (J : ZM E) : V := mR J (om J) (om J) (R := fun x y => E x y) (fM z0
  z1)
private lemma rel_omLt (J : ZM E) (x y : V) : RH E (omLt J) x y ↔ E x (om J) ∧ E y (om J) ∧ E x y
  := rMk J (om J) (om J) _ x y
private lemma woO (J : ZM E) : SWO E (om J) (omLt J) := by
  refine ⟨fun p hp => ?_, fun x hx h => omI J hx ((rel_omLt J x x).mp h).2.2, fun x y z hx _ hz h1
    h2 => (rel_omLt J x z).mpr ⟨hx, hz, omT J hz ((rel_omLt J x y).mp h1).2.2 ((rel_omLt J y z).mp
    h2).2.2⟩, fun x y hx hy => ?_, fun s hs ⟨x0, hx₀⟩ => ?_⟩
  · obtain ⟨x, y, hx, hy, rfl, _⟩ := (mMk J (om J) (om J) _ p).mp hp
    exact ⟨x, y, hx, hy, opIs J x y⟩
  · rcases omC J hx hy with h | h | h
    · exact .inl ((rel_omLt J x y).mpr ⟨hx, hy, h⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr ((rel_omLt J y x).mpr ⟨hy, hx, h⟩))
  · apply byC; intro hnom
    have hnone : ∀ n, E n (om J) → ∀ k, E k n → ¬ E k s := omD J (P := fun n => ∀ k : V, E k n → ¬
      E k s) (fU (fI (fM z0 z1) (fN (fM z0 (fc s))))) (fun k hk => exF (not_mem_emp J k hk))
        (fun n hn ih k hk hks => by
          rcases (mSc J n k).mp hk with h | rfl
          · exact ih k h hks
          · exact hnom ⟨k, hks, fun x hxs => by
              rcases omC J hn (hs x hxs) with hlt | heq | hlt
              · exact .inr ((rel_omLt J k x).mpr ⟨hn, hs x hxs, hlt⟩)
              · exact .inl heq
              · exact exF (ih x hlt hxs)⟩)
    exact hnone (sC J x0) (sOm J (hs x0 hx₀)) x0 ((mSc J x0 x0).mpr (.inr rfl)) hx₀
private lemma initSeg_om (J : ZM E) {n : V} (hn : E n (om J)) : iSg J (om J) (omLt J) n = n := J.1
  _ _ fun k => (mIg J _ _ n k).trans ⟨fun ⟨_, h⟩ => ((rel_omLt J k n).mp h).2.2, fun h => ⟨mOm J hn
  h, (rel_omLt J k n).mpr ⟨mOm J hn h, hn, h⟩⟩⟩
private lemma om_min (J : ZM E) {P : V → Prop} (hP : FOD E 1 (fun zs => P (zs 0))) (hex : ∃ n : V,
  E n (om J) ∧ P n) : ∃ m : V, E m (om J) ∧ P m ∧ ∀ n : V, E n (om J) → P n → m = n ∨ E m n := by
  obtain ⟨m, hm, hpm, hmin⟩ := wo_min J (woO J) hP hex
  exact ⟨m, hm, hpm, fun n hn hpn => (hmin n hn hpn).imp_right fun h => ((rel_omLt J m n).mp h).2.2⟩
private lemma omR (J : ZM E) (b y0 : V) (hy0 : E y0 b) {H : V → V → V → Prop} (hH : FOD E 3 (fun zs
  => H (zs 0) (zs 1) (zs 2))) (hex : ∀ n prev : V, E n (om J) → E prev b → ∃ y : V, E y b ∧ H n
  prev y) (huniq : ∀ n prev y1 y2 : V, E n (om J) → E prev b → E y1 b → E y2 b → H n prev y1 → H n
  prev y2 → y1 = y2) : ∃ f : V, Fn E f (om J) b ∧ aP J f (eM J) = y0 ∧ ∀ n : V, E n (om J) → H n
  (aP J f n) (aP J f (sC J n)) := by
  let Step : V → V → V → Prop := fun a g y => (a = eM J ∧ y = y0) ∨ ∃ k prev : V, E k (om J) ∧ ScS
    E k a ∧ RH E g k prev ∧ H k prev y
  have hStep : FOD E 3 (fun zs => Step (zs 0) (zs 1) (zs 2)) := fO (fA (fQ z0 (fc (eM J))) (fQ z2
    (fc y0))) (fX (fX (fA (fM z1 (fc (om J))) (fA (fSc z1 z2) (fA (fR z3 z1 z0) (fS3 hH z1 z0
    z4))))))
  obtain ⟨f, hf, hfs⟩ := wfR J (woO J) b hStep
    (fun a g ha hg => by
      rcases om_zero_or_succ J ha with rfl | ⟨k, hk, rfl⟩
      · exact ⟨y0, hy0, .inl ⟨rfl, rfl⟩⟩
      · have hg' : Fn E g (sC J k) b := initSeg_om J ha ▸ hg
        have hkm : E k (sC J k) := (mSc J k k).mpr (.inr rfl)
        obtain ⟨y, hy, hky⟩ := hex k (aP J g k) hk (apMm J hg' hkm)
        exact ⟨y, hy, .inr ⟨k, aP J g k, hk, mSc J k, apRl J hg' hkm, hky⟩⟩)
    (fun a g y1 y2 ha hg hy1 hy2 h₁ h₂ => by
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨k₁, p1, hk1, hs₁, hr₁, hh1⟩ <;>
        rcases h₂ with ⟨he, rfl⟩ | ⟨k₂, p2, hk2, hs₂, hr₂, hh2⟩
      · rfl
      · exact exF (sN0 J k₂ ((scI J k₂ _).mp hs₂).symm)
      · exact exF (sN0 J k₁ (((scI J k₁ a).mp hs₁).symm.trans he))
      · have hke : k₁ = k₂ := succ_inj J hk1 hk2 (((scI J k₁ a).mp hs₁).symm.trans ((scI J k₂ a).mp
          hs₂))
        subst hke; have hg' : Fn E g a b := initSeg_om J ha ▸ hg
        have hka : E k₁ a := ((scI J k₁ a).mp hs₁).symm ▸ (mSc J k₁ k₁).mpr (.inr rfl)
        have hpe : p1 = p2 := (hg'.2 k₁ hka).2 p1 p2 hr₁ hr₂; subst hpe
        exact huniq k₁ p1 y1 y2 hk1 (apEq J hg' hka hr₁ ▸ apMm J hg' hka) hy1 hy2 hh1 hh2)
  refine ⟨f, hf, ?_, fun n hn => ?_⟩
  · rcases hfs (eM J) (zOm J) with ⟨_, hy⟩ | ⟨k, _, _, hs, _, _⟩
    · exact hy
    · exact exF (sN0 J k ((scI J k _).mp hs).symm)
  · rcases hfs (sC J n) (sOm J hn) with ⟨he, _⟩ | ⟨k, p, hk, hs, hr, hh⟩
    · exact exF (sN0 J n he)
    · have hke : k = n := succ_inj J hk hn ((scI J k _).mp hs).symm
      subst hke; have hpr := ((rel_resFunc J f _ k p).mp hr).2; rwa [← apEq J hf hn hpr] at hh
private lemma exists_addFunc (J : ZM E) {m : V} (hm : E m (om J)) : ∃ f : V, Fn E f (om J) (om J) ∧
  aP J f (eM J) = m ∧ ∀ n : V, E n (om J) → aP J f (sC J n) = sC J (aP J f n) := by
  obtain ⟨f, hf, h0, hs⟩ := omR J (om J) m hm (H := fun _ prev y => ScS E prev y) (fSc z1 z2) (fun
    _ prev _ hp => ⟨sC J prev, sOm J hp, mSc J prev⟩) (fun _ prev y1 y2 _ _ _ _ h₁ h₂ => ((scI J
    prev y1).mp h₁).trans ((scI J prev y2).mp h₂).symm)
  exact ⟨f, hf, h0, fun n hn => (scI J _ _).mp (hs n hn)⟩
private noncomputable def adG (J : ZM E) : V := mR J (cP J (om J) (om J)) (om J) (R := fun p z => ∃
  m n f : V, E m (om J) ∧ E n (om J) ∧ OP E m n p ∧ E f (fS J (om J) (om J)) ∧ RH E f (eM J) m ∧ (∀
  k pk sk y : V, E k (om J) → ScS E k sk → RH E f k pk → ScS E pk y → RH E f sk y) ∧ RH E f n z)
  (fX (fX (fX (fA (fM z2 (fc (om J))) (fA (fM z1 (fc (om J))) (fA (fOp z2 z1 z3) (fA (fM z0 (fc (fS
  J (om J) (om J)))) (fA (fR z0 (fc (eM J)) z2) (fA (fU (fU (fU (fU (fI (fM z3 (fc (om J))) (fI
  (fSc z3 z1) (fI (fR z4 z3 z2) (fI (fSc z2 z0) (fR z4 z1 z0))))))))) (fR z0 z1 z4))))))))))
private lemma isFunc_addGraph (J : ZM E) : Fn E (adG J) (cP J (om J) (om J)) (om J) := by
  refine fnMk J _ (fun p hp => ?_) (fun p z₁ z₂ _ _ _ h₁ h₂ => ?_)
  · obtain ⟨m, n, hm, hn, rfl⟩ := (mCp J _ _ p).mp hp
    obtain ⟨f, hf, h0, hs⟩ := exists_addFunc J hm
    refine ⟨aP J f n, apMm J hf hn, m, n, f, hm, hn, opIs J m n, (mFs J _ _ f).mpr hf, (rAp J hf
      (zOm J)).mpr h0.symm, fun k pk sk y hk hsk hpk hy => ?_, apRl J hf hn⟩
    rw [(scI J k sk).mp hsk, (scI J pk y).mp hy, ← apEq J hf hk hpk, ← hs k hk]
    exact apRl J hf (sOm J hk)
  · rcases h₁ with ⟨m₁, n1, f1, _, hn1, hp₁, hf₁, h01, hs₁, hz1⟩
    rcases h₂ with ⟨m₂, n2, f2, _, _, hp₂, hf2, h0₂, hs₂, hz2⟩
    rcases oPj J (((opIf J _ _ p).mp hp₁).symm.trans
      ((opIf J _ _ p).mp hp₂)) with ⟨rfl, rfl⟩
    have hff1 := (mFs J _ _ f1).mp hf₁; have hff2 := (mFs J _ _ f2).mp hf2
    obtain ⟨y, hr₁, hr₂⟩ := omD J (P := fun k => ∃ y : V, RH E f1 k y ∧ RH E f2 k y) (fX (fA (fR
      (fc f1) z1 z0) (fR (fc f2) z1 z0))) ⟨m₁, h01, h0₂⟩ (fun k hk ⟨y, r1, r2⟩ => ⟨sC J y, hs₁ k y
      _ _ hk (mSc J k) r1 (mSc J y), hs₂ k y _ _ hk (mSc J k) r2 (mSc J y)⟩) n1 hn1
    exact (apEq J hff1 hn1 hz1).symm.trans ((apEq J hff1 hn1 hr₁).trans ((apEq J hff2 hn1
      hr₂).symm.trans (apEq J hff2 hn1 hz2)))
private noncomputable def aN (J : ZM E) (m n : V) : V := aP J (adG J) (oP J m n)
private lemma adO (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : E (aN J m n) (om J) :=
  apMm J (isFunc_addGraph J) ((opCp J).mpr ⟨hm, hn⟩)
private lemma bAd (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) (z : V) : BH E (adG J) m
  n z ↔ z = aN J m n := by
  unfold BH aN
  refine ⟨fun ⟨xy, hxy, hr⟩ => ?_, fun hz => ⟨oP J m n, opIs J m n, hz ▸ apRl J (isFunc_addGraph J)
    ((opCp J).mpr ⟨hm, hn⟩)⟩⟩
  rw [(opIf J m n xy).mp hxy] at hr
  exact (rAp J (isFunc_addGraph J) ((opCp J).mpr ⟨hm, hn⟩)).mp hr
private lemma addN_spec (J : ZM E) {m : V} (hm : E m (om J)) : aN J m (eM J) = m ∧ ∀ n : V, E n (om
  J) → aN J m (sC J n) = sC J (aN J m n) := by
  obtain ⟨f, hf, h0, hs⟩ := exists_addFunc J hm
  have heq : ∀ n, E n (om J) → aN J m n = aP J f n := fun n hn => apEq J (isFunc_addGraph J) ((opCp
    J).mpr ⟨hm, hn⟩) ((rMk J _ _ _ _ _).mpr ⟨(opCp J).mpr ⟨hm, hn⟩, apMm J hf hn, m, n, f, hm, hn,
    opIs J m n, (mFs J _ _ f).mpr hf, (rAp J hf (zOm J)).mpr h0.symm,
        fun k pk sk y hk hsk hpk hy => by
          rw [(scI J k sk).mp hsk, (scI J pk y).mp hy, ← apEq J hf hk hpk, ← hs k hk]
          exact apRl J hf (sOm J hk),
        apRl J hf hn⟩)
  exact ⟨(heq _ (zOm J)).trans h0, fun n hn => by
    rw [heq _ (sOm J hn), hs n hn, heq n hn]⟩
private lemma ad0 (J : ZM E) {m : V} (hm : E m (om J)) : aN J m (eM J) = m := (addN_spec J hm).1
private lemma adS (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : aN J m (sC J n) = sC J
  (aN J m n) := (addN_spec J hm).2 n hn
private lemma fAd (J : ZM E) {k : ℕ} {a b c : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k b) (hc :
  FOT k c) : FOD E k (fun xs => BH E (adG J) (a xs) (b xs) (c xs)) := fBo (fc (adG J)) ha hb hc
private lemma zad (J : ZM E) {n : V} (hn : E n (om J)) : aN J (eM J) n = n := by
  have h := omD J (P := fun k => BH E (adG J) (eM J) k k) (fAd J (fc (eM J)) z0 z0) ((bAd J (zOm J)
    (zOm J) _).mpr (ad0 J (zOm J)).symm)
    (fun k hk ih => (bAd J (zOm J) (sOm J hk) _).mpr (by
      rw [adS J (zOm J) hk, ((bAd J (zOm J) hk k).mp ih).symm])) n hn
  exact ((bAd J (zOm J) hn n).mp h).symm
private lemma scA (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : aN J (sC J m) n = sC J
  (aN J m n) := by
  have h := omD J (P := fun k => ∃ z sz : V, BH E (adG J) m k z ∧ ScS E z sz ∧ BH E (adG J) (sC J
    m) k sz) (fX (fX (fA (fAd J (fc m) z2 z1) (fA (fSc z1 z0) (fAd J (fc (sC J m)) z2 z0))))) ⟨m,
    sC J m, (bAd J hm (zOm J) m).mpr (ad0 J hm).symm, mSc J m, (bAd J (sOm J hm) (zOm J) _).mpr
    (ad0 J (sOm J hm)).symm⟩
    (fun k hk ⟨z, sz, hz, hsz, hsm⟩ => by
      have hze := (bAd J hm hk z).mp hz; have hsze := (scI J z sz).mp hsz
      have hsme := (bAd J (sOm J hm) hk sz).mp hsm
      refine ⟨sC J z, sC J sz,
        (bAd J hm (sOm J hk) _).mpr (by rw [adS J hm hk, hze]),
        hsze ▸ mSc J (sC J z),
        (bAd J (sOm J hm) (sOm J hk) _).mpr
          (by rw [adS J (sOm J hm) hk, ← hsme, hsze])⟩) n hn
  rcases h with ⟨z, sz, hz, hsz, hsm⟩
  rw [← (bAd J (sOm J hm) hn sz).mp hsm, (scI J z sz).mp hsz, (bAd J hm hn z).mp hz]
private lemma adC (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : aN J m n = aN J n m :=
  by
  have h := omD J (P := fun k => ∃ z : V, BH E (adG J) m k z ∧ BH E (adG J) k m z) (fX (fA (fAd J
    (fc m) z1 z0) (fAd J z1 (fc m) z0))) ⟨m, (bAd J hm (zOm J) m).mpr (ad0 J hm).symm, (bAd J (zOm
    J) hm m).mpr (zad J hm).symm⟩ (fun k hk ⟨z, h1, h2⟩ => ⟨sC J z, (bAd J hm (sOm J hk) _).mpr
        (by rw [adS J hm hk, (bAd J hm hk z).mp h1]),
      (bAd J (sOm J hk) hm _).mpr
        (by rw [scA J hk hm, (bAd J hk hm z).mp h2])⟩) n hn
  rcases h with ⟨z, h1, h2⟩
  exact ((bAd J hm hn z).mp h1).symm.trans ((bAd J hn hm z).mp h2)
private lemma adA (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J)) : aN
  J (aN J a b) c = aN J a (aN J b c) := by
  have hab := adO J ha hb
  have h := omD J (P := fun k => ∃ bc s : V, BH E (adG J) b k bc ∧ BH E (adG J) (aN J a b) k s ∧ BH
    E (adG J) a bc s) (fX (fX (fA (fAd J (fc b) z2 z1) (fA (fAd J (fc (aN J a b)) z2 z0) (fAd J (fc
    a) z1 z0))))) ⟨b, aN J a b, (bAd J hb (zOm J) b).mpr (ad0 J hb).symm, (bAd J hab (zOm J) _).mpr
    (ad0 J hab).symm, (bAd J ha hb _).mpr rfl⟩
    (fun k hk ⟨bc, s, hbc, hs1, hs2⟩ => by
      have hbce := (bAd J hb hk bc).mp hbc; have hbcm : E bc (om J) := hbce ▸ adO J hb hk
      refine ⟨sC J bc, sC J s,
        (bAd J hb (sOm J hk) _).mpr (by rw [adS J hb hk, hbce]),
        (bAd J hab (sOm J hk) _).mpr
          (by rw [adS J hab hk, (bAd J hab hk s).mp hs1]),
        (bAd J ha (sOm J hbcm) _).mpr
          (by rw [adS J ha hbcm, (bAd J ha hbcm s).mp hs2])⟩) c hc
  rcases h with ⟨bc, s, hbc, hs1, hs2⟩
  have hbce := (bAd J hb hc bc).mp hbc; subst hbce
  exact ((bAd J hab hc s).mp hs1).symm.trans ((bAd J ha (adO J hb hc) s).mp hs2)
private lemma adL (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J)) (h :
  E b c) : E (aN J a b) (aN J a c) := by
  have h1 := omD J (P := fun k => E b k → ∀ ab ak : V, BH E (adG J) a b ab → BH E (adG J) a k ak →
    E ab ak) (fI (fM (fc b) z0) (fU (fU (fI (fAd J (fc a) (fc b) z1) (fI (fAd J (fc a) z2 z0) (fM
    z1 z0)))))) (fun h0 => exF (not_mem_emp J b h0))
    (fun k hk ih hbk ab ak hab hak => by
      rw [(bAd J ha hb ab).mp hab, (bAd J ha (sOm J hk) ak).mp hak, adS J ha hk, mSc J]
      rcases (mSc J k b).mp hbk with hlt | rfl
      · exact .inl (ih hlt _ _ ((bAd J ha hb _).mpr rfl) ((bAd J ha hk _).mpr rfl))
      · exact .inr rfl) c hc
  exact h1 h _ _ ((bAd J ha hb _).mpr rfl) ((bAd J ha hc _).mpr rfl)
private lemma addN_cancel_left (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c
  (om J)) (h : aN J a b = aN J a c) : b = c := by
  rcases omC J hb hc with hlt | heq | hlt
  · have := adL J ha hb hc hlt
    rw [h] at this; exact exF (omI J (adO J ha hc) this)
  · exact heq
  · have := adL J ha hc hb hlt
    rw [h] at this; exact exF (omI J (adO J ha hc) this)
private lemma exists_addN_of_le (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) (h : m = n
  ∨ E m n) : ∃ d : V, E d (om J) ∧ n = aN J m d := by
  have hi := omD J (P := fun k => (m = k ∨ E m k) → ∃ d : V, E d (om J) ∧ BH E (adG J) m d k) (fI
    (fO (fQ (fc m) z0) (fM (fc m) z0)) (fBX (fc (om J)) (fAd J (fc m) z0 z1)))
    (fun h0 => by
      rcases h0 with rfl | h0
      · exact ⟨eM J, zOm J, (bAd J (zOm J) (zOm J) _).mpr (ad0 J (zOm J)).symm⟩
      · exact exF (not_mem_emp J m h0))
    (fun k hk ih hmk => by
      rcases hmk with rfl | hmk
      · exact ⟨eM J, zOm J, (bAd J (sOm J hk) (zOm J) _).mpr (ad0 J (sOm J hk)).symm⟩
      · rcases (mSc J k m).mp hmk with hlt | rfl
        · obtain ⟨d, hd, hmd⟩ := ih (.inr hlt)
          exact ⟨sC J d, sOm J hd, (bAd J hm (sOm J hd) _).mpr
              (by rw [adS J hm hd, (bAd J hm hd k).mp hmd])⟩
        · exact ⟨one J, oOm J, (bAd J hm (oOm J) _).mpr
            (by rw [one, adS J hm (zOm J), ad0 J hm])⟩) n hn h
  rcases hi with ⟨d, hd, hmd⟩
  exact ⟨d, hd, (bAd J hm hd n).mp hmd⟩
private lemma le_addN_right (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : m = aN J m n
  ∨ E m (aN J m n) := by
  rcases om0 J hn with rfl | hpos
  · exact .inl (ad0 J hm).symm
  · right; have := adL J hm (zOm J) hn hpos
    rwa [ad0 J hm] at this
private lemma exists_mulFunc (J : ZM E) {m : V} (hm : E m (om J)) : ∃ f : V, Fn E f (om J) (om J) ∧
  aP J f (eM J) = eM J ∧ ∀ n : V, E n (om J) → aP J f (sC J n) = aN J (aP J f n) m := by
  obtain ⟨f, hf, h0, hs⟩ := omR J (om J) (eM J) (zOm J) (H := fun _ prev y => BH E (adG J) prev m
    y) (fAd J z1 (fc m) z2) (fun _ prev _ hp => ⟨aN J prev m, adO J hp hm, (bAd J hp hm _).mpr
    rfl⟩) (fun _ prev y1 y2 _ hp _ _ h₁ h₂ => ((bAd J hp hm y1).mp h₁).trans ((bAd J hp hm y2).mp
    h₂).symm)
  exact ⟨f, hf, h0, fun n hn => (bAd J (apMm J hf hn) hm _).mp (hs n hn)⟩
private noncomputable def mlG (J : ZM E) : V := mR J (cP J (om J) (om J)) (om J) (R := fun p z => ∃
  m n f : V, E m (om J) ∧ E n (om J) ∧ OP E m n p ∧ E f (fS J (om J) (om J)) ∧ RH E f (eM J) (eM J)
  ∧ (∀ k pk sk y : V, E k (om J) → ScS E k sk → RH E f k pk → BH E (adG J) pk m y → RH E f sk y) ∧
  RH E f n z) (fX (fX (fX (fA (fM z2 (fc (om J))) (fA (fM z1 (fc (om J))) (fA (fOp z2 z1 z3) (fA
  (fM z0 (fc (fS J (om J) (om J)))) (fA (fR z0 (fc (eM J)) (fc (eM J))) (fA (fU (fU (fU (fU (fI (fM
  z3 (fc (om J))) (fI (fSc z3 z1) (fI (fR z4 z3 z2) (fI (fAd J z2 z6 z0) (fR z4 z1 z0))))))))) (fR
  z0 z1 z4))))))))))
private lemma isFunc_mulGraph (J : ZM E) : Fn E (mlG J) (cP J (om J) (om J)) (om J) := by
  refine fnMk J _ (fun p hp => ?_) (fun p z₁ z₂ _ _ _ h₁ h₂ => ?_)
  · obtain ⟨m, n, hm, hn, rfl⟩ := (mCp J _ _ p).mp hp
    obtain ⟨f, hf, h0, hs⟩ := exists_mulFunc J hm
    refine ⟨aP J f n, apMm J hf hn, m, n, f, hm, hn, opIs J m n, (mFs J _ _ f).mpr hf, (rAp J hf
      (zOm J)).mpr h0.symm, fun k pk sk y hk hsk hpk hy => ?_, apRl J hf hn⟩
    have hpke := apEq J hf hk hpk
    rw [(scI J k sk).mp hsk, (bAd J (hpke ▸ apMm J hf hk) hm y).mp hy, ← hpke, ← hs k hk]
    exact apRl J hf (sOm J hk)
  · rcases h₁ with ⟨m₁, n1, f1, hm₁, hn1, hp₁, hf₁, h01, hs₁, hz1⟩
    rcases h₂ with ⟨m₂, n2, f2, _, _, hp₂, hf2, h0₂, hs₂, hz2⟩
    rcases oPj J (((opIf J _ _ p).mp hp₁).symm.trans
      ((opIf J _ _ p).mp hp₂)) with ⟨rfl, rfl⟩
    have hff1 := (mFs J _ _ f1).mp hf₁; have hff2 := (mFs J _ _ f2).mp hf2
    have hall := omD J (P := fun k => ∃ y : V, RH E f1 k y ∧ RH E f2 k y) (fX (fA (fR (fc f1) z1
      z0) (fR (fc f2) z1 z0))) ⟨eM J, h01, h0₂⟩
      (fun k hk ⟨y, hr₁, hr₂⟩ => by
        have hym : E y (om J) := apEq J hff1 hk hr₁ ▸ apMm J hff1 hk
        have hba := (bAd J hym hm₁ _).mpr rfl
        exact ⟨aN J y m₁, hs₁ k y _ _ hk (mSc J k) hr₁ hba, hs₂ k y _ _ hk (mSc J k) hr₂ hba⟩) n1
          hn1
    rcases hall with ⟨y, hr₁, hr₂⟩
    exact (apEq J hff1 hn1 hz1).symm.trans ((apEq J hff1 hn1 hr₁).trans ((apEq J hff2 hn1
      hr₂).symm.trans (apEq J hff2 hn1 hz2)))
private noncomputable def mN (J : ZM E) (m n : V) : V := aP J (mlG J) (oP J m n)
private lemma mlO (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : E (mN J m n) (om J) :=
  apMm J (isFunc_mulGraph J) ((opCp J).mpr ⟨hm, hn⟩)
private lemma bMl (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) (z : V) : BH E (mlG J) m
  n z ↔ z = mN J m n := by
  unfold BH mN
  refine ⟨fun ⟨xy, hxy, hr⟩ => ?_, fun hz => ⟨oP J m n, opIs J m n, hz ▸ apRl J (isFunc_mulGraph J)
    ((opCp J).mpr ⟨hm, hn⟩)⟩⟩
  rw [(opIf J m n xy).mp hxy] at hr
  exact (rAp J (isFunc_mulGraph J) ((opCp J).mpr ⟨hm, hn⟩)).mp hr
private lemma fMl (J : ZM E) {k : ℕ} {a b c : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k b) (hc :
  FOT k c) : FOD E k (fun xs => BH E (mlG J) (a xs) (b xs) (c xs)) := fBo (fc (mlG J)) ha hb hc
private lemma mulN_spec (J : ZM E) {m : V} (hm : E m (om J)) : mN J m (eM J) = eM J ∧ ∀ n : V, E n
  (om J) → mN J m (sC J n) = aN J (mN J m n) m := by
  obtain ⟨f, hf, h0, hs⟩ := exists_mulFunc J hm
  have heq : ∀ n, E n (om J) → mN J m n = aP J f n := fun n hn => apEq J (isFunc_mulGraph J) ((opCp
    J).mpr ⟨hm, hn⟩) ((rMk J _ _ _ _ _).mpr ⟨(opCp J).mpr ⟨hm, hn⟩, apMm J hf hn, m, n, f, hm, hn,
    opIs J m n, (mFs J _ _ f).mpr hf, (rAp J hf (zOm J)).mpr h0.symm,
        fun k pk sk y hk hsk hpk hy => by
          have hpke := apEq J hf hk hpk
          rw [(scI J k sk).mp hsk, (bAd J (hpke ▸ apMm J hf hk) hm y).mp hy, ← hpke, ← hs k hk]
          exact apRl J hf (sOm J hk),
        apRl J hf hn⟩)
  exact ⟨(heq _ (zOm J)).trans h0, fun n hn => by
    rw [heq _ (sOm J hn), hs n hn, heq n hn]⟩
private lemma ml0 (J : ZM E) {m : V} (hm : E m (om J)) : mN J m (eM J) = eM J := (mulN_spec J hm).1
private lemma mlS (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : mN J m (sC J n) = aN J
  (mN J m n) m := (mulN_spec J hm).2 n hn
private lemma ml1 (J : ZM E) {m : V} (hm : E m (om J)) : mN J m (one J) = m := by
  rw [one, mlS J hm (zOm J), ml0 J hm, zad J hm]
private lemma mlD (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J)) : mN
  J a (aN J b c) = aN J (mN J a b) (mN J a c) := by
  have hab := mlO J ha hb
  have hi := omD J (P := fun k => ∃ bk ak p : V, BH E (adG J) b k bk ∧ BH E (mlG J) a k ak ∧ BH E
    (mlG J) a bk p ∧ BH E (adG J) (mN J a b) ak p) (fX (fX (fX (fA (fAd J (fc b) z3 z2) (fA (fMl J
    (fc a) z3 z1) (fA (fMl J (fc a) z2 z0) (fAd J (fc (mN J a b)) z1 z0))))))) ⟨b, eM J, mN J a b,
    (bAd J hb (zOm J) b).mpr (ad0 J hb).symm, (bMl J ha (zOm J) _).mpr (ml0 J ha).symm, (bMl J ha
    hb _).mpr rfl, (bAd J hab (zOm J) _).mpr (ad0 J hab).symm⟩
    (fun k hk ⟨bk, ak, p, hbk, hak, hp1, hp2⟩ => by
      rw [(bAd J hb hk bk).mp hbk] at hp1; rw [(bMl J ha hk ak).mp hak] at hp2
      have hpe1 := (bMl J ha (adO J hb hk) p).mp hp1
      have hpe2 := (bAd J hab (mlO J ha hk) p).mp hp2; have hbk' := adO J hb hk
      have hak' := mlO J ha hk
      refine ⟨aN J b (sC J k), mN J a (sC J k), aN J p a, (bAd J hb (sOm J hk) _).mpr rfl, (bMl J
        ha (sOm J hk) _).mpr rfl, (bMl J ha (adO J hb (sOm J hk)) _).mpr
          (by rw [adS J hb hk, mlS J ha hbk', hpe1]),
        (bAd J hab (mlO J ha (sOm J hk)) _).mpr
          (by rw [mlS J ha hk, ← adA J hab hak' ha, hpe2])⟩) c hc
  rcases hi with ⟨bk, ak, p, hbk, hak, hp1, hp2⟩
  rw [(bAd J hb hc bk).mp hbk] at hp1; rw [(bMl J ha hc ak).mp hak] at hp2
  exact ((bMl J ha (adO J hb hc) p).mp hp1).symm.trans ((bAd J hab (mlO J ha hc) p).mp hp2)
private lemma zero_mulN (J : ZM E) {n : V} (hn : E n (om J)) : mN J (eM J) n = eM J := by
  have h := omD J (P := fun k => BH E (mlG J) (eM J) k (eM J)) (fMl J (fc (eM J)) z0 (fc (eM J)))
    ((bMl J (zOm J) (zOm J) _).mpr (ml0 J (zOm J)).symm)
    (fun k hk ih => (bMl J (zOm J) (sOm J hk) _).mpr (by
      rw [mlS J (zOm J) hk, ← (bMl J (zOm J) hk _).mp ih, ad0 J (zOm J)])) n hn
  exact ((bMl J (zOm J) hn _).mp h).symm
private lemma scM (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : mN J (sC J m) n = aN J
  (mN J m n) n := by
  have hi := omD J (P := fun k => ∃ mk p : V, BH E (mlG J) m k mk ∧ BH E (mlG J) (sC J m) k p ∧ BH
    E (adG J) mk k p) (fX (fX (fA (fMl J (fc m) z2 z1) (fA (fMl J (fc (sC J m)) z2 z0) (fAd J z1 z2
    z0))))) ⟨eM J, eM J, (bMl J hm (zOm J) _).mpr (ml0 J hm).symm, (bMl J (sOm J hm) (zOm J) _).mpr
    (ml0 J (sOm J hm)).symm, (bAd J (zOm J) (zOm J) _).mpr (ad0 J (zOm J)).symm⟩
    (fun k hk ⟨mk, p, hmk, hp1, hp2⟩ => by
      have hmke := (bMl J hm hk mk).mp hmk; have hsm := sOm J hm; have hmk' := mlO J hm hk
      have hpe1 := (bMl J hsm hk p).mp hp1; rw [hmke] at hp2; have hpe2 := (bAd J hmk' hk p).mp hp2
      have heq : mN J (sC J m) (sC J k) = aN J (mN J m (sC J k)) (sC J k) := by
        rw [mlS J hsm hk, ← hpe1, hpe2, adS J (adO J hmk' hk) hm, adA J hmk' hk hm, adC J hk hm, ←
          adA J hmk' hm hk, ← mlS J hm hk, ← adS J (mlO J hm (sOm J hk)) hk]
      exact ⟨mN J m (sC J k), mN J (sC J m) (sC J k), (bMl J hm (sOm J hk) _).mpr rfl, (bMl J hsm
        (sOm J hk) _).mpr rfl, (bAd J (mlO J hm (sOm J hk)) (sOm J hk) _).mpr heq⟩)
    n hn
  rcases hi with ⟨mk, p, hmk, hp1, hp2⟩
  rw [(bMl J hm hn mk).mp hmk] at hp2
  exact ((bMl J (sOm J hm) hn p).mp hp1).symm.trans ((bAd J (mlO J hm hn) hn p).mp hp2)
private lemma mlC (J : ZM E) {m n : V} (hm : E m (om J)) (hn : E n (om J)) : mN J m n = mN J n m :=
  by
  have hi := omD J (P := fun k => ∃ p : V, BH E (mlG J) m k p ∧ BH E (mlG J) k m p) (fX (fA (fMl J
    (fc m) z1 z0) (fMl J z1 (fc m) z0))) ⟨eM J, (bMl J hm (zOm J) _).mpr (ml0 J hm).symm, (bMl J
    (zOm J) hm _).mpr (zero_mulN J hm).symm⟩ (fun k hk ⟨p, h1, h2⟩ => ⟨aN J p m, (bMl J hm (sOm J
    hk) _).mpr
        (by rw [mlS J hm hk, (bMl J hm hk p).mp h1]),
      (bMl J (sOm J hk) hm _).mpr
        (by rw [scM J hk hm, (bMl J hk hm p).mp h2])⟩) n hn
  rcases hi with ⟨p, h1, h2⟩
  exact ((bMl J hm hn p).mp h1).symm.trans ((bMl J hn hm p).mp h2)
private lemma mlA (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J)) : mN
  J (mN J a b) c = mN J a (mN J b c) := by
  have hab := mlO J ha hb
  have hi := omD J (P := fun k => ∃ bk p : V, BH E (mlG J) b k bk ∧ BH E (mlG J) (mN J a b) k p ∧
    BH E (mlG J) a bk p) (fX (fX (fA (fMl J (fc b) z2 z1) (fA (fMl J (fc (mN J a b)) z2 z0) (fMl J
    (fc a) z1 z0))))) ⟨eM J, eM J, (bMl J hb (zOm J) _).mpr (ml0 J hb).symm, (bMl J hab (zOm J)
    _).mpr (ml0 J hab).symm, (bMl J ha (zOm J) _).mpr (ml0 J ha).symm⟩
    (fun k hk ⟨bk, p, hbk, hp1, hp2⟩ => by
      have hbke := (bMl J hb hk bk).mp hbk; rw [hbke] at hp2; have hbk' := mlO J hb hk
      refine ⟨mN J b (sC J k), aN J p (mN J a b), (bMl J hb (sOm J hk) _).mpr rfl, (bMl J hab (sOm
        J hk) _).mpr
          (by rw [mlS J hab hk, (bMl J hab hk p).mp hp1]),
        (bMl J ha (mlO J hb (sOm J hk)) _).mpr
          (by rw [mlS J hb hk, mlD J ha hbk' hb,
            (bMl J ha hbk' p).mp hp2])⟩) c hc
  rcases hi with ⟨bk, p, hbk, hp1, hp2⟩
  rw [(bMl J hb hc bk).mp hbk] at hp2
  exact ((bMl J hab hc p).mp hp1).symm.trans ((bMl J ha (mlO J hb hc) p).mp hp2)
private lemma ml2 (J : ZM E) {n : V} (hn : E n (om J)) : mN J (two J) n = aN J n n := by
  rw [mlC J (tOm J) hn, two, mlS J hn (oOm J), ml1 J hn]
private lemma mulN_pos (J : ZM E) {a b : V} (ha : E a (om J)) (hb : E b (om J)) (ha0 : a ≠ eM J)
  (hb0 : b ≠ eM J) : mN J a b ≠ eM J := by
  obtain ⟨ka, hka, rfl⟩ := (om_zero_or_succ J ha).resolve_left ha0
  obtain ⟨kb, hkb, rfl⟩ := (om_zero_or_succ J hb).resolve_left hb0
  rw [mlS J (sOm J hka) hkb, adS J (mlO J (sOm J hka) hkb) hka]; exact sN0 J _
private lemma mulN_cancel_left (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c
  (om J)) (ha0 : a ≠ eM J) (h : mN J a b = mN J a c) : b = c := by
  have hlt_mul : ∀ {u v}, E u (om J) → E v (om J) → E u v → E (mN J a u) (mN J a v) := by
    intro u v hu hv huv
    obtain ⟨d, hd, hve⟩ := exists_addN_of_le J (sOm J hu) hv ((omS J hu hv huv).symm)
    rw [hve, scA J hu hd, ← adS J hu hd, mlD J ha hu (sOm J hd)]
    have hnz := mulN_pos J ha (sOm J hd) ha0 (sN0 J d)
    have hpos := (om0 J (mlO J ha (sOm J hd))).resolve_left hnz
    have h1 := adL J (mlO J ha hu) (zOm J) (mlO J ha (sOm J hd)) hpos
    rwa [ad0 J (mlO J ha hu)] at h1
  rcases omC J hb hc with hlt | heq | hlt
  · have := hlt_mul hb hc hlt; rw [h] at this
    exact exF (omI J (mlO J ha hc) this)
  · exact heq
  · have := hlt_mul hc hb hlt; rw [h] at this
    exact exF (omI J (mlO J ha hc) this)
private lemma exists_pow2Func (J : ZM E) : ∃ f : V, Fn E f (om J) (om J) ∧ aP J f (eM J) = one J ∧
  ∀ n : V, E n (om J) → aP J f (sC J n) = mN J (two J) (aP J f n) := by
  obtain ⟨f, hf, h0, hs⟩ := omR J (om J) (one J) (oOm J) (H := fun _ prev y => BH E (mlG J) (two J)
    prev y) (fMl J (fc (two J)) z1 z2) (fun _ p _ hp => ⟨mN J (two J) p, mlO J (tOm J) hp, (bMl J
    (tOm J) hp _).mpr rfl⟩) (fun _ p y1 y2 _ hp _ _ h₁ h₂ => ((bMl J (tOm J) hp y1).mp h₁).trans
    ((bMl J (tOm J) hp y2).mp h₂).symm)
  exact ⟨f, hf, h0, fun n hn => (bMl J (tOm J) (apMm J hf hn) _).mp (hs n hn)⟩
private noncomputable def p2G (J : ZM E) : V := Classical.choose (exists_pow2Func J)
private noncomputable def p2N (J : ZM E) (n : V) : V := aP J (p2G J) n
private lemma isFunc_pow2Graph (J : ZM E) : Fn E (p2G J) (om J) (om J) := (Classical.choose_spec
  (exists_pow2Func J)).1
private lemma pow2N_mem (J : ZM E) {n : V} (hn : E n (om J)) : E (p2N J n) (om J) := apMm J
  (isFunc_pow2Graph J) hn
private lemma pow2N_zero (J : ZM E) : p2N J (eM J) = one J := (Classical.choose_spec
  (exists_pow2Func J)).2.1
private lemma pow2N_succ (J : ZM E) {n : V} (hn : E n (om J)) : p2N J (sC J n) = mN J (two J) (p2N
  J n) := (Classical.choose_spec (exists_pow2Func J)).2.2 n hn
private lemma pow2N_ne_zero (J : ZM E) {n : V} (hn : E n (om J)) : p2N J n ≠ eM J := by
  have h := omD J (P := fun k => ¬ RH E (p2G J) k (eM J)) (fN (fR (fc (p2G J)) z0 (fc (eM J))))
    (fun hr => zero_ne_one J ((apEq J (isFunc_pow2Graph J) (zOm J) hr).symm.trans (pow2N_zero J)))
    (fun k hk ih hr => by
      have he := (apEq J (isFunc_pow2Graph J) (sOm J hk) hr).symm.trans (pow2N_succ J hk)
      exact mulN_pos J (tOm J) (pow2N_mem J hk) (sN0 J _) (fun h0 => ih (h0 ▸ apRl J
        (isFunc_pow2Graph J) hk)) he.symm) n hn
  exact fun h0 => h (h0 ▸ apRl J (isFunc_pow2Graph J) hn)
private lemma pow2N_add (J : ZM E) {a b : V} (ha : E a (om J)) (hb : E b (om J)) : p2N J (aN J a b)
  = mN J (p2N J a) (p2N J b) := by
  have hpa := pow2N_mem J ha
  have hi := omD J (P := fun k => ∃ ak pk p : V, BH E (adG J) a k ak ∧ RH E (p2G J) k pk ∧ RH E
    (p2G J) ak p ∧ BH E (mlG J) (p2N J a) pk p) (fX (fX (fX (fA (fAd J (fc a) z3 z2) (fA (fR (fc
    (p2G J)) z3 z1) (fA (fR (fc (p2G J)) z2 z0) (fMl J (fc (p2N J a)) z1 z0))))))) ⟨a, one J, p2N J
    a, (bAd J ha (zOm J) a).mpr (ad0 J ha).symm, pow2N_zero J ▸ apRl J (isFunc_pow2Graph J) (zOm
    J), apRl J (isFunc_pow2Graph J) ha, (bMl J hpa (oOm J) _).mpr (ml1 J hpa).symm⟩
    (fun k hk ⟨ak, pk, p, hak, hpk, hp1, hp2⟩ => by
      rw [(bAd J ha hk ak).mp hak] at hp1; have hpke := apEq J (isFunc_pow2Graph J) hk hpk
      rw [← hpke] at hp2
      have hpe1 : p2N J (aN J a k) = p := apEq J (isFunc_pow2Graph J) (adO J ha hk) hp1
      have hpe2 := (bMl J hpa (pow2N_mem J hk) p).mp hp2
      have heq : p2N J (aN J a (sC J k)) = mN J (p2N J a) (p2N J (sC J k)) := by
        rw [adS J ha hk, pow2N_succ J (adO J ha hk), hpe1, hpe2, pow2N_succ J hk, ← mlA J (tOm J)
          hpa (pow2N_mem J hk), mlC J (tOm J) hpa, mlA J hpa (tOm J) (pow2N_mem J hk)]
      exact ⟨aN J a (sC J k), p2N J (sC J k), p2N J (aN J a (sC J k)), (bAd J ha (sOm J hk) _).mpr
        rfl, apRl J (isFunc_pow2Graph J) (sOm J hk), apRl J (isFunc_pow2Graph J) (adO J ha (sOm J
        hk)), (bMl J hpa (pow2N_mem J (sOm J hk)) _).mpr heq⟩) b hb
  rcases hi with ⟨ak, pk, p, hak, hpk, hp1, hp2⟩
  rw [(bAd J ha hb ak).mp hak] at hp1; rw [← apEq J (isFunc_pow2Graph J) hb hpk] at hp2
  exact (apEq J (isFunc_pow2Graph J) (adO J ha hb) hp1).trans ((bMl J hpa (pow2N_mem J hb) p).mp
    hp2)
private lemma exists_parityFunc (J : ZM E) : ∃ f : V, Fn E f (om J) (two J) ∧ aP J f (eM J) = eM J
  ∧ ∀ n : V, E n (om J) → aP J f (sC J n) = (if aP J f n = eM J then one J else eM J) := by
  obtain ⟨f, hf, h0, hs⟩ := omR J (two J) (eM J) (zero_mem_two J) (H := fun _ prev y => (prev = eM
    J ∧ y = one J) ∨ (prev = one J ∧ y = eM J)) (fO (fA (fQ z1 (fc (eM J))) (fQ z2 (fc (one J))))
    (fA (fQ z1 (fc (one J))) (fQ z2 (fc (eM J)))))
    (fun _ p _ hp => by
      rcases (mem_two J p).mp hp with rfl | rfl
      · exact ⟨one J, one_mem_two J, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨eM J, zero_mem_two J, .inr ⟨rfl, rfl⟩⟩)
    (fun _ _ _ _ _ _ _ _ h₁ h₂ => by
      rcases h₁ with ⟨hp₁, rfl⟩ | ⟨hp₁, rfl⟩ <;> rcases h₂ with ⟨hp₂, rfl⟩ | ⟨hp₂, rfl⟩
      · rfl
      · exact exF (zero_ne_one J (hp₁.symm.trans hp₂))
      · exact exF (zero_ne_one J (hp₂.symm.trans hp₁))
      · rfl)
  refine ⟨f, hf, h0, fun n hn => ?_⟩
  rcases hs n hn with ⟨hp, hy⟩ | ⟨hp, hy⟩
  · rw [hp, if_pos rfl]; exact hy
  · rw [hp, if_neg (zero_ne_one J).symm]; exact hy
private noncomputable def prF (J : ZM E) : V := Classical.choose (exists_parityFunc J)
private lemma evP (J : ZM E) (n : V) : EvO E (om J) n ↔ E n (om J) ∧ aP J (prF J) n = eM J := by
  rcases Classical.choose_spec (exists_parityFunc J) with ⟨hf, h0, hs⟩
  refine ⟨fun ⟨hn, hall⟩ => ⟨hn, ?_⟩, fun ⟨hn, hpar⟩ => ?_⟩
  · let ev := sS J (om J) (P := fun k => RH E (prF J) k (eM J)) (fR (fc (prF J)) z0 (fc (eM J)))
    have hmem := hall ev
      (fun e he => by
        rw [(emI J e).mp he]
        exact (mSp J (om J) _ _).mpr ⟨zOm J, (rAp J hf (zOm J)).mpr h0.symm⟩)
      (fun k sk ssk hk hsk hssk => by
        rcases (mSp J (om J) _ k).mp hk with ⟨hko, hkr⟩
        rw [(scI J k sk).mp hsk] at hssk; rw [(scI J _ ssk).mp hssk]; have hke := apEq J hf hko hkr
        have hsse : aP J (prF J) (sC J (sC J k)) = eM J := by
          dsimp only [prF] at hke ⊢; rw [hs _ (sOm J hko), hs k hko, hke, if_pos rfl, if_neg
            (zero_ne_one J).symm]
        exact (mSp J (om J) _ _).mpr ⟨sOm J (sOm J hko), hsse ▸ apRl J hf (sOm J (sOm J hko))⟩)
    exact apEq J hf hn ((mSp J (om J) _ n).mp hmem).2
  · have hi := omD J (P := fun k => (RH E (prF J) k (eM J) → EvO E (om J) k) ∧ (RH E (prF J) k (one
      J) → ∀ sk : V, ScS E k sk → EvO E (om J) sk)) (fA (fI (fR (fc (prF J)) z0 (fc (eM J))) (fEv
      (fc
      (om J)) z0)) (fI (fR (fc (prF J)) z0 (fc (one J))) (fU (fI (fSc z1 z0) (fEv (fc (om J))
      z0)))))
      ⟨fun _ => ⟨zOm J, fun a ha0 _ => ha0 (eM J) (not_mem_emp J)⟩, fun hr => exF (zero_ne_one J
      (h0.symm.trans (apEq J hf (zOm J) hr)))⟩
      (fun k hk ⟨ih0, ih1⟩ => ⟨fun hr => ih1 (by
          have he := apEq J hf (sOm J hk) hr; rw [hs k hk] at he
          rcases (mem_two J _).mp (apMm J hf hk) with h | h
          · rw [h, if_pos rfl] at he; exact exF (zero_ne_one J he.symm)
          · exact h ▸ apRl J hf hk) (sC J k) (mSc J k),
        fun hr sk hsk => by
          rw [(scI J _ sk).mp hsk]; have he := apEq J hf (sOm J hk) hr; rw [hs k hk] at he
          have hk0 : aP J (prF J) k = eM J := by
            rcases (mem_two J _).mp (apMm J hf hk) with h | h
            · exact h
            · rw [h, if_neg (zero_ne_one J).symm] at he; exact exF (zero_ne_one J he)
          have hev := ih0 (hk0 ▸ apRl J hf hk)
          exact ⟨sOm J (sOm J hk), fun a ha0 has => has k (sC J k) (sC J (sC J k)) (hev.2 a ha0
            has) (mSc J k) (mSc J (sC J k))⟩⟩) n hn
    exact hi.1 (hpar ▸ apRl J hf hn)
private lemma even_zero (J : ZM E) : EvO E (om J) (eM J) := (evP J _).mpr ⟨zOm J,
  (Classical.choose_spec (exists_parityFunc J)).2.1⟩
private lemma even_succ_iff (J : ZM E) {n : V} (hn : E n (om J)) : EvO E (om J) (sC J n) ↔ ¬ EvO E
  (om J) n := by
  rcases Classical.choose_spec (exists_parityFunc J) with ⟨hf, _, hs⟩
  rw [evP J, evP J]; dsimp only [prF]; rw [hs n hn]
  refine ⟨fun ⟨_, h⟩ ⟨_, hn0⟩ => ?_, fun h => ⟨sOm J hn, ?_⟩⟩
  · rw [if_pos hn0] at h; exact zero_ne_one J h.symm
  · have hne : aP J (prF J) n ≠ eM J := fun h0 => h ⟨hn, h0⟩
    exact if_neg hne
private lemma not_even_one (J : ZM E) : ¬ EvO E (om J) (one J) := by
  rw [one, even_succ_iff J (zOm J)]; exact not_not.mpr (even_zero J)
private noncomputable def dbl (J : ZM E) (n : V) : V := aN J n n
private noncomputable def dbl1 (J : ZM E) (n : V) : V := sC J (dbl J n)
private lemma dbO (J : ZM E) {n : V} (hn : E n (om J)) : E (dbl J n) (om J) := adO J hn hn
private lemma d1O (J : ZM E) {n : V} (hn : E n (om J)) : E (dbl1 J n) (om J) := sOm J (dbO J hn)
private lemma dbl_zero (J : ZM E) : dbl J (eM J) = eM J := ad0 J (zOm J)
private lemma dbl_succ (J : ZM E) {n : V} (hn : E n (om J)) : dbl J (sC J n) = sC J (dbl1 J n) :=
  by
  unfold dbl dbl1; rw [adS J (sOm J hn) hn, scA J hn hn]; rfl
private lemma even_dbl (J : ZM E) {n : V} (hn : E n (om J)) : EvO E (om J) (dbl J n) := by
  have hi := omD J (P := fun k => ∀ d : V, BH E (adG J) k k d → EvO E (om J) d) (fU (fI (fAd J z1
    z1 z0) (fEv (fc (om J)) z0)))
    (fun d hd => by
      rw [(bAd J (zOm J) (zOm J) d).mp hd, ad0 J (zOm J)]
      exact even_zero J)
    (fun k hk ih d hd => by
      rw [(bAd J (sOm J hk) (sOm J hk) d).mp hd]; change EvO E (om J) (dbl J (sC J k))
      rw [dbl_succ J hk, even_succ_iff J (d1O J hk), dbl1, even_succ_iff J (dbO J hk)]
      exact fun hn => hn (ih (dbl J k) ((bAd J hk hk _).mpr rfl))) n hn
  exact hi (dbl J n) ((bAd J hn hn _).mpr rfl)
private lemma not_even_dbl1 (J : ZM E) {n : V} (hn : E n (om J)) : ¬ EvO E (om J) (dbl1 J n) := by
  rw [dbl1, even_succ_iff J (dbO J hn)]; exact fun h => h (even_dbl J hn)
private lemma dbl_ne_dbl1 (J : ZM E) {a b : V} (ha : E a (om J)) (hb : E b (om J)) : dbl J a ≠ dbl1
  J b := fun h => not_even_dbl1 J hb (h ▸ even_dbl J ha)
private lemma dbl_inj (J : ZM E) {a b : V} (ha : E a (om J)) (hb : E b (om J)) (h : dbl J a = dbl J
  b) : a = b := by
  unfold dbl at h; rw [← ml2 J ha, ← ml2 J hb] at h
  exact mulN_cancel_left J (tOm J) ha hb (sN0 J _) h
private lemma dbl_or_dbl1 (J : ZM E) {n : V} (hn : E n (om J)) : (∃ k : V, E k (om J) ∧ n = dbl J
  k) ∨ (∃ k : V, E k (om J) ∧ n = dbl1 J k) := by
  have hi := omD J (P := fun m => (∃ k : V, E k (om J) ∧ BH E (adG J) k k m) ∨ (∃ k d : V, E k (om
    J) ∧ BH E (adG J) k k d ∧ ScS E d m)) (fO (fBX (fc (om J)) (fAd J z0 z0 z1)) (fX (fX (fA (fM z1
    (fc (om J))) (fA (fAd J z1 z1 z0) (fSc z0 z2)))))) (.inl ⟨eM J, zOm J, (bAd J (zOm J) (zOm J)
    _).mpr (dbl_zero J).symm⟩)
    (fun m _ ih => by
      rcases ih with ⟨k, hk, hd⟩ | ⟨k, d, hk, hd, hs⟩
      · exact .inr ⟨k, m, hk, hd, mSc J m⟩
      · refine .inl ⟨sC J k, sOm J hk, (bAd J (sOm J hk) (sOm J hk) _).mpr ?_⟩
        rw [(scI J d m).mp hs, (bAd J hk hk d).mp hd]
        exact (dbl_succ J hk).symm) n hn
  rcases hi with ⟨k, hk, hd⟩ | ⟨k, d, hk, hd, hs⟩
  · exact .inl ⟨k, hk, (bAd J hk hk n).mp hd⟩
  · exact .inr ⟨k, hk, ((scI J d n).mp hs).trans (congrArg (sC J) ((bAd J hk hk d).mp hd))⟩
private lemma half_of_even (J : ZM E) {n : V} (hev : EvO E (om J) n) : ∃ k : V, E k (om J) ∧ n =
  dbl J k := by
  rcases dbl_or_dbl1 J hev.1 with h | ⟨k, hk, rfl⟩
  · exact h
  · exact exF (not_even_dbl1 J hk hev)
private lemma half_of_odd (J : ZM E) {n : V} (hn : E n (om J)) (hodd : ¬ EvO E (om J) n) : ∃ k : V,
  E k (om J) ∧ n = dbl1 J k := by
  rcases dbl_or_dbl1 J hn with ⟨k, hk, rfl⟩ | h
  · exact exF (hodd (even_dbl J hk))
  · exact h
private lemma lt_dbl_of_pos (J : ZM E) {k : V} (hk : E k (om J)) (hk0 : k ≠ eM J) : E k (dbl J k)
  := by
  have hpos := (om0 J hk).resolve_left hk0; have h := adL J hk (zOm J) hk hpos; rwa [ad0 J hk] at h
private lemma lt_dbl1 (J : ZM E) {k : V} (hk : E k (om J)) : E k (dbl1 J k) := by
  rcases le_addN_right J hk hk with h | h
  · exact (mSc J (dbl J k) k).mpr (.inr h)
  · exact (mSc J (dbl J k) k).mpr (.inl h)
private def IsDyadic (J : ZM E) (a b n : V) : Prop := ∃ pa d odd : V, RH E (p2G J) a pa ∧ BH E (adG
  J) b b d ∧ ScS E d odd ∧ BH E (mlG J) pa odd n
private lemma fo_isDyadic (J : ZM E) {k : ℕ} {a b n : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k
  b) (hn : FOT k n) : FOD E k (fun xs => IsDyadic J (a xs) (b xs) (n xs)) := fX (fX (fX (fA (fR (fc
  (p2G J)) ha.wk.wk.wk z2) (fA (fAd J hb.wk.wk.wk hb.wk.wk.wk z1) (fA (fSc z1 z0) (fMl J z2 z0
  hn.wk.wk.wk))))))
private lemma isDyadic_iff (J : ZM E) {a b : V} (ha : E a (om J)) (hb : E b (om J)) (n : V) :
  IsDyadic J a b n ↔ n = mN J (p2N J a) (dbl1 J b) := by
  refine ⟨fun ⟨pa, d, odd, hpa, hd, ho, hm⟩ => ?_, fun hn => ⟨p2N J a, dbl J b, dbl1 J b, apRl J
    (isFunc_pow2Graph J) ha, (bAd J hb hb _).mpr rfl, mSc J _, (bMl J (pow2N_mem J ha) (d1O J hb)
    n).mpr hn⟩⟩
  rw [← apEq J (isFunc_pow2Graph J) ha hpa] at hm
  rw [(scI J d odd).mp ho, (bAd J hb hb d).mp hd] at hm
  exact (bMl J (pow2N_mem J ha) (d1O J hb) n).mp hm
private lemma dyadic_inj (J : ZM E) {a1 b1 a2 b2 : V} (ha1 : E a1 (om J)) (hb1 : E b1 (om J)) (ha2
  : E a2 (om J)) (hb2 : E b2 (om J)) (h : mN J (p2N J a1) (dbl1 J b1) = mN J (p2N J a2) (dbl1 J
  b2)) : a1 = a2 ∧ b1 = b2 := by
  have hnot : ∀ {u1 v1 u2 v2}, E u1 (om J) → E v1 (om J) → E u2 (om J) → E v2 (om J) → E u1 u2 → mN
    J (p2N J u1) (dbl1 J v1) = mN J (p2N J u2) (dbl1 J v2) → False := by
    intro u1 v1 u2 v2 hu1 hv₁ hu2 hv2 hlt heq
    obtain ⟨d, hd, hu2e⟩ := exists_addN_of_le J (sOm J hu1) hu2 (omS J hu1 hu2 hlt).symm
    rw [hu2e, scA J hu1 hd, ← adS J hu1 hd, pow2N_add J hu1 (sOm J hd), mlA J (pow2N_mem J hu1)
      (pow2N_mem J (sOm J hd)) (d1O J hv2)] at heq
    have hc := mulN_cancel_left J (pow2N_mem J hu1) (d1O J hv₁) (mlO J (pow2N_mem J (sOm J hd))
      (d1O J hv2)) (pow2N_ne_zero J hu1) heq
    rw [pow2N_succ J hd, mlA J (tOm J) (pow2N_mem J hd) (d1O J hv2), ml2 J (mlO J (pow2N_mem J hd)
      (d1O J hv2))] at hc
    exact dbl_ne_dbl1 J (mlO J (pow2N_mem J hd) (d1O J hv2)) hv₁ hc.symm
  have hae : a1 = a2 := by
    rcases omC J ha1 ha2 with hlt | heq | hlt
    · exact exF (hnot ha1 hb1 ha2 hb2 hlt h)
    · exact heq
    · exact exF (hnot ha2 hb2 ha1 hb1 hlt h.symm)
  subst hae; refine ⟨rfl, ?_⟩
  have hc := mulN_cancel_left J (pow2N_mem J ha1) (d1O J hb1) (d1O J hb2) (pow2N_ne_zero J ha1) h
  exact dbl_inj J hb1 hb2 (succ_inj J (dbO J hb1) (dbO J hb2) hc)
private lemma dyadic_surj (J : ZM E) {n : V} (hn : E n (om J)) (hn0 : n ≠ eM J) : ∃ a b : V, E a
  (om J) ∧ E b (om J) ∧ n = mN J (p2N J a) (dbl1 J b) := by
  have hi := omD J (P := fun m => ∀ k : V, E k m → k ≠ eM J → ∃ a : V, E a (om J) ∧ ∃ b : V, E b
    (om J) ∧ IsDyadic J a b k) (fU (fI (fM z0 z1) (fI (fNe z0 (fc (eM J))) (fBX (fc (om J)) (fBX
    (fc (om J)) (fo_isDyadic J z1 z0 z2)))))) (fun k hk => exF (not_mem_emp J k hk))
    (fun m hm ih k hk hk0 => by
      have hko : E k (om J) := mOm J (sOm J hm) hk
      rcases (mSc J m k).mp hk with hlt | rfl
      · exact ih k hlt hk0
      · rcases dbl_or_dbl1 J hko with ⟨q, hq, rfl⟩ | ⟨b, hb, rfl⟩
        · have hq0 : q ≠ eM J := fun h0 => hk0 (h0 ▸ dbl_zero J)
          obtain ⟨a, ha, b, hb, hdy⟩ := ih q (lt_dbl_of_pos J hq hq0) hq0
          refine ⟨sC J a, sOm J ha, b, hb, (isDyadic_iff J (sOm J ha) hb _).mpr ?_⟩
          unfold dbl; rw [(isDyadic_iff J ha hb q).mp hdy, ← ml2 J (mlO J (pow2N_mem J ha) (d1O J
            hb)), ← mlA J (tOm J) (pow2N_mem J ha) (d1O J hb), ← pow2N_succ J ha]
        · refine ⟨eM J, zOm J, b, hb, (isDyadic_iff J (zOm J) hb _).mpr ?_⟩
          rw [pow2N_zero J, mlC J (oOm J) (d1O J hb), ml1 J (d1O J hb)])
    (sC J n) (sOm J hn) n ((mSc J n n).mpr (.inr rfl)) hn0
  rcases hi with ⟨a, ha, b, hb, hdy⟩
  exact ⟨a, b, ha, hb, (isDyadic_iff J ha hb n).mp hdy⟩
private noncomputable def nPr (J : ZM E) : V := mR J (cP J (om J) (om J)) (om J) (R := fun p m => ∃
  a b sm : V, OP E a b p ∧ ScS E m sm ∧ IsDyadic J a b sm) (fX (fX (fX (fA (fOp z2 z1 z3) (fA (fSc
  z4 z0) (fo_isDyadic J z2 z1 z0))))))
private lemma bjP (J : ZM E) : BFn E (nPr J) (cP J (om J) (om J)) (om J) := by
  have hfn : Fn E (nPr J) (cP J (om J) (om J)) (om J) := fnMk J _
      (fun p hp => by
        obtain ⟨a, b, ha, hb, rfl⟩ := (mCp J _ _ p).mp hp
        have hnz := mulN_pos J (pow2N_mem J ha) (d1O J hb) (pow2N_ne_zero J ha) (sN0 J _)
        obtain ⟨m, hm, hme⟩ := (om_zero_or_succ J (mlO J (pow2N_mem J ha) (d1O J hb))).resolve_left
          hnz
        exact ⟨m, hm, a, b, sC J m, opIs J a b, mSc J m, (isDyadic_iff J ha hb _).mpr hme.symm⟩)
      (fun p m₁ m₂ hp hm₁ hm2 ⟨a1, b1, sm1, hp₁, hs₁, hd₁⟩ ⟨a2, b2, sm2, hp₂, hs₂, hd2⟩ => by
        obtain ⟨a, b, ha, hb, rfl⟩ := (mCp J _ _ p).mp hp
        rcases oPj J ((opIf J a1 b1 _).mp hp₁) with ⟨rfl, rfl⟩
        rcases oPj J ((opIf J a2 b2 _).mp hp₂) with ⟨rfl, rfl⟩
        have h1 := ((scI J m₁ sm1).mp hs₁).symm.trans ((isDyadic_iff J ha hb sm1).mp hd₁)
        have h2 := ((scI J m₂ sm2).mp hs₂).symm.trans ((isDyadic_iff J ha hb sm2).mp hd2)
        exact succ_inj J hm₁ hm2 (h1.trans h2.symm))
  refine ⟨⟨hfn, fun p1 p2 m hp₁ hp₂ hr₁ hr₂ => ?_⟩, fun m hm => ?_⟩
  · obtain ⟨a1, b1, ha1, hb1, rfl⟩ := (mCp J _ _ p1).mp hp₁
    obtain ⟨a2, b2, ha2, hb2, rfl⟩ := (mCp J _ _ p2).mp hp₂
    rcases (rMk J _ _ _ _ m).mp hr₁ with ⟨_, _, a1', b1', sm1, hq1, hs₁, hd₁⟩
    rcases (rMk J _ _ _ _ m).mp hr₂ with ⟨_, _, a2', b2', sm2, hq2, hs₂, hd2⟩
    rcases oPj J ((opIf J a1' b1' _).mp hq1) with ⟨rfl, rfl⟩
    rcases oPj J ((opIf J a2' b2' _).mp hq2) with ⟨rfl, rfl⟩
    have h1 := ((scI J m sm1).mp hs₁).symm.trans ((isDyadic_iff J ha1 hb1 sm1).mp hd₁)
    have h2 := ((scI J m sm2).mp hs₂).symm.trans ((isDyadic_iff J ha2 hb2 sm2).mp hd2)
    rcases dyadic_inj J ha1 hb1 ha2 hb2 (h1.symm.trans h2) with ⟨rfl, rfl⟩
    rfl
  · obtain ⟨a, b, ha, hb, he⟩ := dyadic_surj J (sOm J hm) (sN0 J m)
    exact ⟨oP J a b, (opCp J).mpr ⟨ha, hb⟩, (rMk J _ _ _ _ m).mpr ⟨(opCp J).mpr ⟨ha, hb⟩, hm, a, b,
      sC J m, opIs J a b, mSc J m, (isDyadic_iff J ha hb _).mpr he⟩⟩
private lemma countable_iff (J : ZM E) (a : V) : Cnt E a ↔ a = eM J ∨ ∃ f : V, IsSurjFunc E f (om
  J) a := or_congr (emI J a) ⟨fun ⟨w, f, hw, hf⟩ => ⟨f, (isOmega_iff J w).mp hw ▸ hf⟩, fun ⟨f, hf⟩
  => ⟨om J, f, isOmega_om J, hf⟩⟩
private lemma ctI (J : ZM E) {a f : V} (hf : IFn E f a (om J)) : Cnt E a := by
  rw [countable_iff J]; by_cases ha : a = eM J
  · exact .inl ha
  · obtain ⟨a0, ha₀⟩ := nonempty_of_ne_emp J ha
    let g := mR J (om J) a (R := fun n x => (E x a ∧ RH E f x n) ∨ ((¬ ∃ y : V, E y a ∧ RH E f y n)
      ∧ x = a0)) (fO (fA (fM z1 (fc a)) (fR (fc f) z1 z0)) (fA (fN (fBX (fc a) (fR (fc f) z0 z1)))
      (fQ z1 (fc a0))))
    have hgf : Fn E g (om J) a := fnMk J _
      (fun n _ => by
        by_cases hex : ∃ y : V, E y a ∧ RH E f y n
        · rcases hex with ⟨y, hy, hr⟩; exact ⟨y, hy, .inl ⟨hy, hr⟩⟩
        · exact ⟨a0, ha₀, .inr ⟨hex, rfl⟩⟩)
      (fun n x1 x2 _ _ _ h₁ h₂ => by
        rcases h₁ with ⟨hx₁, hr₁⟩ | ⟨hn1, rfl⟩ <;> rcases h₂ with ⟨hx2, hr₂⟩ | ⟨hn2, rfl⟩
        · exact hf.2 x1 x2 n hx₁ hx2 hr₁ hr₂
        · exact exF (hn2 ⟨x1, hx₁, hr₁⟩)
        · exact exF (hn1 ⟨x2, hx2, hr₂⟩)
        · rfl)
    exact .inr ⟨g, hgf, fun x hx => ⟨aP J f x, apMm J hf.1 hx, (rMk J _ _ _ _ x).mpr ⟨apMm J hf.1
      hx, hx, .inl ⟨hx, apRl J hf.1 hx⟩⟩⟩⟩
private lemma ijC (J : ZM E) {a : V} (hc : Cnt E a) : ∃ f : V, IFn E f a (om J) := by
  rcases (countable_iff J a).mp hc with rfl | ⟨e, he, hsurj⟩
  · exact ⟨eM J, ⟨fun p hp => exF (not_mem_emp J p hp), fun x hx => exF (not_mem_emp J x hx)⟩, fun
      x _ _ hx => exF (not_mem_emp J x hx)⟩
  · let f := mR J a (om J) (R := fun x n => RH E e n x ∧ ∀ m : V, E m (om J) → RH E e m x → n = m ∨
      E n m) (fA (fR (fc e) z1 z0) (fU (fI (fM z0 (fc (om J))) (fI (fR (fc e) z0 z1) (fO (fQ z2 z0)
      (fM z2 z0))))))
    have hff : Fn E f a (om J) := fnMk J _
      (fun x hx => by
        obtain ⟨n, hn, hnx, hmin⟩ := om_min J (P := fun m => RH E e m x) (fR (fc e) z0 (fc x))
          (hsurj x hx)
        exact ⟨n, hn, hnx, hmin⟩)
      (fun _ n1 n2 _ hn1 hn2 ⟨hr₁, hm₁⟩ ⟨hr₂, hm2⟩ => by
        rcases hm₁ n2 hn2 hr₂ with h | h12
        · exact h
        · rcases hm2 n1 hn1 hr₁ with h | h21
          · exact h.symm
          · exact exF (omI J hn1 (omT J hn1 h12 h21)))
    exact ⟨f, hff, fun x1 x2 n _ _ h₁ h₂ => (he.2 n ((rMk J _ _ _ x1 n).mp h₁).2.1).2 x1 x2 ((rMk J
      _ _ _ x1 n).mp h₁).2.2.1 ((rMk J _ _ _ x2 n).mp h₂).2.2.1⟩
private lemma ctB (J : ZM E) {a b f : V} (hf : BFn E f a b) (ha : Cnt E a) : Cnt E b := by
  obtain ⟨g, hg⟩ := ijC J ha; exact ctI J (isInj_comp J (bjI J hf).1 hg)
private lemma ctS (J : ZM E) {a : V} (ha : Sub E a (om J)) : Cnt E a := by
  let f := mR J a (om J) (R := fun x y => x = y) (fQ z0 z1)
  have hff : Fn E f a (om J) := fnMk J _ (fun x hx => ⟨x, ha x hx, rfl⟩) (fun _ _ _ _ _ _ h₁ h₂ =>
    h₁.symm.trans h₂)
  refine ctI J ⟨hff, fun x1 x2 y _ _ h₁ h₂ => ?_⟩
  exact ((rMk J _ _ _ x1 y).mp h₁).2.2.trans ((rMk J _ _ _ x2 y).mp h₂).2.2.symm
private noncomputable def fSq (J : ZM E) (x : V) : V := sS J (pS J (cP J (om J) x)) (P := fun s =>
  ∃ n : V, E n (om J) ∧ Fn E s n x) (fBX (fc (om J)) (fFn z1 z0 (fc x)))
private lemma mSq (J : ZM E) (x s : V) : E s (fSq J x) ↔ ∃ n : V, E n (om J) ∧ Fn E s n x := by
  refine (mSp J (pS J (cP J (om J) x)) _ s).trans ⟨fun h => h.2, fun ⟨n, hn, hs⟩ => ⟨?_, n, hn,
    hs⟩⟩
  rw [mPs J]; intro p hp; obtain ⟨k, y, hk, hy, hop⟩ := hs.1 p hp
  exact (mCp J _ _ p).mpr ⟨k, y, mOm J hn hk, hy, (opIf J k y p).mp hop⟩
private lemma seqLen_unique (J : ZM E) {s n1 n2 x : V} (hn1 : E n1 (om J)) (hn2 : E n2 (om J)) (h₁
  : Fn E s n1 x) (h₂ : Fn E s n2 x) : n1 = n2 := by
  have hnot : ∀ {a b}, E a (om J) → E b (om J) → E a b → Fn E s a x → Fn E s b x → False := by
    intro a _ ha _ hab ha_f hb_f; obtain ⟨y, hy⟩ := (hb_f.2 a hab).1
    obtain ⟨k, _, hka, _, hop⟩ := ha_f.1 _ ((relHolds_iff J s a y).mp hy)
    rcases oPj J ((opIf J k _ _).mp hop) with ⟨rfl, _⟩
    exact omI J ha hka
  rcases omC J hn1 hn2 with h | h | h
  · exact exF (hnot hn1 hn2 h h₁ h₂)
  · exact h
  · exact exF (hnot hn2 hn1 h h₂ h₁)
private noncomputable def sLn (J : ZM E) (x s : V) : V := if h : ∃ n : V, E n (om J) ∧ Fn E s n x
  then Classical.choose h else eM J
private lemma seqLen_spec (J : ZM E) {x s : V} (hs : E s (fSq J x)) : E (sLn J x s) (om J) ∧ Fn E s
  (sLn J x s) x := by
  have hex := (mSq J x s).mp hs; unfold sLn; rw [dif_pos hex]; exact Classical.choose_spec hex
private lemma seqLen_eq (J : ZM E) {x s n : V} (hn : E n (om J)) (hs : Fn E s n x) : sLn J x s = n
  := by
  have hm : E s (fSq J x) := (mSq J x s).mpr ⟨n, hn, hs⟩
  exact seqLen_unique J (seqLen_spec J hm).1 hn (seqLen_spec J hm).2 hs
private lemma isFunc_emp (J : ZM E) (x : V) : Fn E (eM J) (eM J) x := ⟨fun p hp => exF (not_mem_emp
  J p hp), fun k hk => exF (not_mem_emp J k hk)⟩
private lemma emp_mem_finSeq (J : ZM E) (x : V) : E (eM J) (fSq J x) := (mSq J x _).mpr ⟨eM J, zOm
  J, isFunc_emp J x⟩
private lemma eq_emp_of_isFunc_zero (J : ZM E) {s x : V} (hs : Fn E s (eM J) x) : s = eM J :=
  (emI J s).mp fun p hp => by
    obtain ⟨k, _, hk, _, _⟩ := hs.1 p hp; exact not_mem_emp J k hk
private noncomputable def snoc (J : ZM E) (s n v : V) : V := bU J s (sG J (oP J n v))
private lemma isFunc_snoc (J : ZM E) {s n x v : V} (hn : E n (om J)) (hs : Fn E s n x) (hv : E v x)
  : Fn E (snoc J s n v) (sC J n) x := by
  have hrel : ∀ k y, RH E (snoc J s n v) k y ↔ (E k n ∧ y = aP J s k) ∨ (k = n ∧ y = v) := by
    intro k y; unfold snoc; rw [relHolds_iff J, mBu J, mSg J, ← relHolds_iff J]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · obtain ⟨k', _, hk', _, hop⟩ := hs.1 _ ((relHolds_iff J s k y).mp h)
        rcases oPj J ((opIf J k' _ _).mp hop) with ⟨rfl, _⟩
        exact .inl ⟨hk', (rAp J hs hk').mp h⟩
      · exact .inr (oPj J h)
    · rcases h with ⟨hk, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (apRl J hs hk)
      · exact .inr rfl
  refine ⟨fun p hp => ?_, fun k hk => ⟨?_, fun y1 y2 h₁ h₂ => ?_⟩⟩
  · rcases (mBu J _ _ p).mp hp with h | h
    · obtain ⟨k, y, hk, hy, hop⟩ := hs.1 p h
      exact ⟨k, y, (mSc J n k).mpr (.inl hk), hy, hop⟩
    · rw [mSg J] at h; subst h
      exact ⟨n, v, (mSc J n n).mpr (.inr rfl), hv, opIs J n v⟩
  · rcases (mSc J n k).mp hk with h | rfl
    · exact ⟨aP J s k, (hrel k _).mpr (.inl ⟨h, rfl⟩)⟩
    · exact ⟨v, (hrel k v).mpr (.inr ⟨rfl, rfl⟩)⟩
  · rcases (hrel k y1).mp h₁ with ⟨hk1, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (hrel k y2).mp h₂ with ⟨hk2, rfl⟩ | ⟨he, rfl⟩
    · rfl
    · subst he; exact exF (omI J hn hk1)
    · exact exF (omI J hn hk2)
    · rfl
private lemma app_snoc_lt (J : ZM E) {s n x v k : V} (hn : E n (om J)) (hs : Fn E s n x) (hv : E v
  x) (hk : E k n) : aP J (snoc J s n v) k = aP J s k := apEq J (isFunc_snoc J hn hs hv) ((mSc J n
  k).mpr (.inl hk)) ((relHolds_iff J _ k _).mpr ((mBu J _ _ _).mpr (.inl ((relHolds_iff J s k _).mp
  (apRl J hs hk)))))
private lemma app_snoc_self (J : ZM E) {s n x v : V} (hn : E n (om J)) (hs : Fn E s n x) (hv : E v
  x) : aP J (snoc J s n v) n = v := apEq J (isFunc_snoc J hn hs hv) ((mSc J n n).mpr (.inr rfl))
  ((relHolds_iff J _ n v).mpr ((mBu J _ _ _).mpr (.inr ((mSg J _ _).mpr rfl))))
private lemma resFunc_snoc (J : ZM E) {s n x v : V} (hn : E n (om J)) (hs : Fn E s n x) (hv : E v
  x) : rF J (snoc J s n v) n = s := by
  have hsub : Sub E n (sC J n) := fun k hk => (mSc J n k).mpr (.inl hk)
  refine fnX J (fnRs J (isFunc_snoc J hn hs hv) hsub) hs fun k hk => ?_
  rw [apRs J (isFunc_snoc J hn hs hv) hsub hk, app_snoc_lt J hn hs hv hk]
private lemma eq_snoc_resFunc (J : ZM E) {s n x : V} (hn : E n (om J)) (hs : Fn E s (sC J n) x) : s
  = snoc J (rF J s n) n (aP J s n) := by
  have hsub : Sub E n (sC J n) := fun k hk => (mSc J n k).mpr (.inl hk)
  have hr : Fn E (rF J s n) n x := fnRs J hs hsub
  have hv : E (aP J s n) x := apMm J hs ((mSc J n n).mpr (.inr rfl))
  refine fnX J hs (isFunc_snoc J hn hr hv) fun k hk => ?_
  rcases (mSc J n k).mp hk with h | rfl
  · rw [app_snoc_lt J hn hr hv h, apRs J hs hsub h]
  · rw [app_snoc_self J hn hr hv]
private def Snc (E : V → V → Prop) (s n v t : V) : Prop := ∀ p : V, E p t ↔ E p s ∨ OP E n v p
private lemma fo_isSnoc {k : ℕ} {s n v t : (Fin k → V) → V} (hs : FOT k s) (hn : FOT k n) (hv : FOT
  k v) (ht : FOT k t) : FOD E k (fun xs => Snc E (s xs) (n xs) (v xs) (t xs)) := fU (fE (fM z0
  ht.wk) (fO (fM z0 hs.wk) (fOp hn.wk hv.wk z0)))
private lemma snI (J : ZM E) (s n v t : V) : Snc E s n v t ↔ t = snoc J s n v :=
  ⟨fun h => J.1 t _ fun p => (h p).trans (by
      unfold snoc; rw [mBu J, mSg J, opIf J]),
    fun h p => by subst h; unfold snoc; rw [mBu J, mSg J, opIf J]⟩
private noncomputable def apS (J : ZM E) (x s m t n : V) : V := mR J (aN J m n) x (R := fun k y =>
  (E k m ∧ RH E s k y) ∨ ∃ j : V, E j n ∧ BH E (adG J) m j k ∧ RH E t j y) (fO (fA (fM z0 (fc m))
  (fR (fc s) z0 z1)) (fBX (fc n) (fA (fAd J (fc m) z0 z1) (fR (fc t) z0 z2))))
private lemma isFunc_appendSeq (J : ZM E) {x s m t n : V} (hm : E m (om J)) (hn : E n (om J)) (hs :
  Fn E s m x) (ht : Fn E t n x) : Fn E (apS J x s m t n) (aN J m n) x := by
  refine fnMk J _ (fun k hk => ?_) (fun k y1 y2 _ _ _ h₁ h₂ => ?_)
  · have hko := mOm J (adO J hm hn) hk
    rcases omC J hko hm with hlt | heq | hlt
    · exact ⟨aP J s k, apMm J hs hlt, .inl ⟨hlt, apRl J hs hlt⟩⟩
    · obtain ⟨j, hj, hke⟩ := exists_addN_of_le J hm hko (.inl heq.symm)
      have hjn : E j n := by
        rcases omC J hj hn with h | rfl | h
        · exact h
        · rw [hke] at hk; exact exF (omI J (adO J hm hn) hk)
        · have := adL J hm hn hj h; rw [← hke] at this
          exact exF (omI J hko (omT J hko hk this))
      exact ⟨aP J t j, apMm J ht hjn, .inr ⟨j, hjn, (bAd J hm hj k).mpr hke, apRl J ht hjn⟩⟩
    · obtain ⟨j, hj, hke⟩ := exists_addN_of_le J hm hko (.inr hlt)
      have hjn : E j n := by
        rcases omC J hj hn with h | rfl | h
        · exact h
        · rw [hke] at hk; exact exF (omI J (adO J hm hn) hk)
        · have := adL J hm hn hj h; rw [← hke] at this
          exact exF (omI J hko (omT J hko hk this))
      exact ⟨aP J t j, apMm J ht hjn, .inr ⟨j, hjn, (bAd J hm hj k).mpr hke, apRl J ht hjn⟩⟩
  · have hnot : ∀ {j}, E j n → k = aN J m j → E k m → False := fun {j} hj hke hkm => by
      have hjo := mOm J hn hj
      rcases le_addN_right J hm hjo with he | hlt
      · rw [← hke] at he; exact omI J hm (he ▸ hkm)
      · rw [← hke] at hlt; exact omI J hm (omT J hm hlt hkm)
    rcases h₁ with ⟨hk1, hr₁⟩ | ⟨j₁, hj1, ha1, hr₁⟩ <;>
      rcases h₂ with ⟨hk2, hr₂⟩ | ⟨j2, hj2, ha2, hr₂⟩
    · exact (hs.2 k hk1).2 y1 y2 hr₁ hr₂
    · exact exF (hnot hj2 ((bAd J hm (mOm J hn hj2) k).mp ha2) hk1)
    · exact exF (hnot hj1 ((bAd J hm (mOm J hn hj1) k).mp ha1) hk2)
    · have hj1o := mOm J hn hj1
      have hj2o := mOm J hn hj2
      have hje : j₁ = j2 := addN_cancel_left J hm hj1o hj2o (((bAd J hm hj1o k).mp ha1).symm.trans
        ((bAd J hm hj2o k).mp ha2))
      subst hje; exact (ht.2 j₁ hj1).2 y1 y2 hr₁ hr₂
private lemma app_appendSeq_left (J : ZM E) {x s m t n k : V} (hm : E m (om J)) (hn : E n (om J))
  (hs : Fn E s m x) (ht : Fn E t n x) (hk : E k m) : aP J (apS J x s m t n) k = aP J s k := by
  have hk' : E k (aN J m n) := by
    rcases le_addN_right J hm hn with he | hlt
    · exact he ▸ hk
    · exact omT J (adO J hm hn) hk hlt
  exact apEq J (isFunc_appendSeq J hm hn hs ht) hk' ((rMk J _ _ _ k _).mpr ⟨hk', apMm J hs hk, .inl
    ⟨hk, apRl J hs hk⟩⟩)
private lemma app_appendSeq_right (J : ZM E) {x s m t n j : V} (hm : E m (om J)) (hn : E n (om J))
  (hs : Fn E s m x) (ht : Fn E t n x) (hj : E j n) : aP J (apS J x s m t n) (aN J m j) = aP J t j
  := by
  have hjo := mOm J hn hj; have hk' : E (aN J m j) (aN J m n) := adL J hm hjo hn hj
  exact apEq J (isFunc_appendSeq J hm hn hs ht) hk' ((rMk J _ _ _ _ _).mpr ⟨hk', apMm J ht hj, .inr
    ⟨j, hj, (bAd J hm hjo _).mpr rfl, apRl J ht hj⟩⟩)
private def BinStep (J : ZM E) (b prev y : V) : Prop := (b = eM J ∧ BH E (adG J) prev prev y) ∨ (b
  = one J ∧ ∃ d : V, BH E (adG J) prev prev d ∧ ScS E d y)
private lemma fo_binStep (J : ZM E) {k : ℕ} {b p y : (Fin k → V) → V} (hb : FOT k b) (hp : FOT k p)
  (hy : FOT k y) : FOD E k (fun xs => BinStep J (b xs) (p xs) (y xs)) := fO (fA (fQ hb (fc (eM J)))
  (fAd J hp hp hy)) (fA (fQ hb (fc (one J))) (fX (fA (fAd J hp.wk hp.wk z0) (fSc z0 hy.wk))))
private lemma binStep_iff (J : ZM E) {b prev : V} (hb : E b (two J)) (hp : E prev (om J)) (y : V) :
  BinStep J b prev y ↔ y = (if b = eM J then dbl J prev else dbl1 J prev) := by
  rcases (mem_two J b).mp hb with rfl | rfl
  · rw [if_pos rfl]; unfold BinStep
    refine ⟨fun h => ?_, fun hy => .inl ⟨rfl, (bAd J hp hp y).mpr hy⟩⟩
    rcases h with ⟨_, hd⟩ | ⟨he, _⟩
    · exact (bAd J hp hp y).mp hd
    · exact exF (zero_ne_one J he)
  · rw [if_neg (zero_ne_one J).symm]; unfold BinStep
    refine ⟨fun h => ?_, fun hy => .inr ⟨rfl, dbl J prev, (bAd J hp hp _).mpr rfl, hy ▸ mSc J _⟩⟩
    rcases h with ⟨he, _⟩ | ⟨_, d, hd, hs⟩
    · exact exF (zero_ne_one J he.symm)
    · rw [(scI J d y).mp hs, (bAd J hp hp d).mp hd]; rfl
private def IsPosBin (J : ZM E) (s v : V) : Prop := ∃ n g : V, E n (om J) ∧ Fn E s n (two J) ∧ E g
  (fS J (om J) (om J)) ∧ RH E g (eM J) (one J) ∧ (∀ k b pk sk y : V, E k n → ScS E k sk → RH E s k
  b → RH E g k pk → BinStep J b pk y → RH E g sk y) ∧ RH E g n v
private lemma fo_isPosBin (J : ZM E) {k : ℕ} {s v : (Fin k → V) → V} (hs : FOT k s) (hv : FOT k v)
  : FOD E k (fun xs => IsPosBin J (s xs) (v xs)) := fX (fX (fA (fM z1 (fc (om J))) (fA (fFn
  hs.wk.wk z1 (fc (two J))) (fA (fM z0 (fc (fS J (om J) (om J)))) (fA (fR z0 (fc (eM J)) (fc (one
  J))) (fA (fU (fU (fU (fU (fU (fI (fM z4 z6) (fI (fSc z4 z1) (fI (fR hs.wk.wk.wk.wk.wk.wk.wk z4
  z3) (fI (fR z5 z4 z2) (fI (fo_binStep J z3 z2 z0) (fR z5 z1 z0))))))))))) (fR z0 z1
  hv.wk.wk)))))))
private lemma posBin_exists_unique (J : ZM E) {s n : V} (hn : E n (om J)) (hs : Fn E s n (two J)) :
  (∃ v : V, E v (om J) ∧ v ≠ eM J ∧ IsPosBin J s v) ∧ ∀ v1 v2 : V, IsPosBin J s v1 → IsPosBin J s
  v2 → v1 = v2 := by
  obtain ⟨g, hg, h0, hstep⟩ := omR J (om J) (one J) (oOm J) (H := fun k prev y => (E k n ∧ ∃ b : V,
    RH E s k b ∧ BinStep J b prev y) ∨ (¬ E k n ∧ y = prev)) (fO (fA (fM z0 (fc n)) (fX (fA (fR (fc
    s) z1 z0) (fo_binStep J z0 z2 z3)))) (fA (fN (fM z0 (fc n))) (fQ z2 z1)))
    (fun k prev _ hp => by
      by_cases hk : E k n
      · have hb := apMm J hs hk
        let y := if aP J s k = eM J then dbl J prev else dbl1 J prev
        have hy : E y (om J) := by
          by_cases h : aP J s k = eM J
          · dsimp only [y]; rw [if_pos h]; exact dbO J hp
          · dsimp only [y]; rw [if_neg h]; exact d1O J hp
        exact ⟨y, hy, .inl ⟨hk, aP J s k, apRl J hs hk, (binStep_iff J hb hp y).mpr rfl⟩⟩
      · exact ⟨prev, hp, .inr ⟨hk, rfl⟩⟩)
    (fun k prev y1 y2 _ hp _ _ h₁ h₂ => by
      rcases h₁ with ⟨hk, b1, hr₁, hb1⟩ | ⟨hnk, rfl⟩ <;>
        rcases h₂ with ⟨hk2, b2, hr₂, hb2⟩ | ⟨hnk2, rfl⟩
      · have hbe : b1 = b2 := (hs.2 k hk).2 b1 b2 hr₁ hr₂
        subst hbe; have hbm : E b1 (two J) := apEq J hs hk hr₁ ▸ apMm J hs hk
        exact ((binStep_iff J hbm hp y1).mp hb1).trans ((binStep_iff J hbm hp y2).mp hb2).symm
      · exact exF (hnk2 hk)
      · exact exF (hnk hk2)
      · rfl)
  have hgnz : ∀ k, E k (om J) → aP J g k ≠ eM J := fun k hk => by
    have hi := omD J (P := fun m => ¬ RH E g m (eM J)) (fN (fR (fc g) z0 (fc (eM J)))) (fun hr =>
      zero_ne_one J ((apEq J hg (zOm J) hr).symm.trans h0))
      (fun m hm ih hr => by
        have hme := apEq J hg (sOm J hm) hr
        have hmnz : aP J g m ≠ eM J := fun he => ih (he ▸ apRl J hg hm)
        rcases hstep m hm with ⟨hmn, b, hsb, hbs⟩ | ⟨_, he⟩
        · have hbm : E b (two J) := apEq J hs hmn hsb ▸ apMm J hs hmn
          have hye := (binStep_iff J hbm (apMm J hg hm) _).mp hbs; rw [hme] at hye
          by_cases hb0 : b = eM J
          · rw [if_pos hb0] at hye
            exact mulN_pos J (tOm J) (apMm J hg hm) (sN0 J _) hmnz ((ml2 J (apMm J hg hm)).trans
              hye.symm)
          · rw [if_neg hb0] at hye; exact sN0 J _ hye.symm
        · exact hmnz (he.symm.trans hme)) k hk
    exact fun he => hi (he ▸ apRl J hg hk)
  have hpb : IsPosBin J s (aP J g n) := ⟨n, g, hn, hs, (mFs J _ _ g).mpr hg, h0 ▸ apRl J hg (zOm
    J),
      fun k b pk sk y hk hsk hsb hpk hbs => by
        rw [(scI J k sk).mp hsk]; have hko := mOm J hn hk; have hpke := apEq J hg hko hpk
        have hbm : E b (two J) := apEq J hs hk hsb ▸ apMm J hs hk
        rcases hstep k hko with ⟨_, b', hsb', hbs'⟩ | ⟨hnk, _⟩
        · have hbe : b = b' := (hs.2 k hk).2 b b' hsb hsb'
          subst hbe; rw [← hpke] at hbs
          have hye := ((binStep_iff J hbm (apMm J hg hko) y).mp hbs).trans ((binStep_iff J hbm
            (apMm J hg hko) _).mp hbs').symm
          exact hye ▸ apRl J hg (sOm J hko)
        · exact exF (hnk hk),
      apRl J hg hn⟩
  refine ⟨⟨aP J g n, apMm J hg hn, hgnz n hn, hpb⟩, fun v1 v2 h₁ h₂ => ?_⟩
  rcases h₁ with ⟨n1, g₁, hn1, hs₁, hg1, h01, hst1, hv₁⟩
  rcases h₂ with ⟨n2, g₂, hn2, hs₂, hg2, h0₂, hst2, hv2⟩
  have hne1 : n1 = n := seqLen_unique J hn1 hn hs₁ hs
  have hne2 : n2 = n := seqLen_unique J hn2 hn hs₂ hs; rw [hne1] at hv₁ hst1; rw [hne2] at hv2 hst2
  have hgf1 := (mFs J _ _ g₁).mp hg1; have hgf2 := (mFs J _ _ g₂).mp hg2
  have hall := omD J (P := fun k => (k = n ∨ E k n) → ∃ y : V, RH E g₁ k y ∧ RH E g₂ k y) (fI (fO
    (fQ z0 (fc n)) (fM z0 (fc n))) (fX (fA (fR (fc g₁) z1 z0) (fR (fc g₂) z1 z0)))) (fun _ => ⟨one
    J, h01, h0₂⟩)
    (fun k hk ih hkn => by
      have hlt : E k n := by
        rcases hkn with he | hlt
        · exact he ▸ (mSc J k k).mpr (.inr rfl)
        · exact omT J hn ((mSc J k k).mpr (.inr rfl)) hlt
      obtain ⟨pk, hr₁, hr₂⟩ := ih (.inr hlt)
      have hpkm : E pk (om J) := apEq J hgf1 hk hr₁ ▸ apMm J hgf1 hk; let b := aP J s k
      let y := if b = eM J then dbl J pk else dbl1 J pk
      have hbs : BinStep J b pk y := (binStep_iff J (apMm J hs hlt) hpkm y).mpr rfl
      exact ⟨y, hst1 k b pk _ y hlt (mSc J k) (apRl J hs hlt) hr₁ hbs, hst2 k b pk _ y hlt (mSc J
        k) (apRl J hs hlt) hr₂ hbs⟩) n hn (.inl rfl)
  rcases hall with ⟨y, hr₁, hr₂⟩
  exact (apEq J hgf1 hn hv₁).symm.trans ((apEq J hgf1 hn hr₁).trans ((apEq J hgf2 hn
    hr₂).symm.trans (apEq J hgf2 hn hv2)))
private lemma isPosBin_emp (J : ZM E) : IsPosBin J (eM J) (one J) := by
  let g := mR J (om J) (om J) (R := fun _ y => y = one J) (fQ z1 (fc (one J)))
  have hgf : Fn E g (om J) (om J) := fnMk J _ (fun _ _ => ⟨one J, oOm J, rfl⟩) (fun _ _ _ _ _ _ h₁
    h₂ => h₁.trans h₂.symm)
  have hr0 : RH E g (eM J) (one J) := (rMk J _ _ _ _ _).mpr ⟨zOm J, oOm J, rfl⟩
  exact ⟨eM J, g, zOm J, isFunc_emp J (two J), (mFs J _ _ g).mpr hgf, hr0, fun k _ _ _ _ hk => exF
    (not_mem_emp J k hk), hr0⟩
private lemma isPosBin_snoc (J : ZM E) {s n b v : V} (hn : E n (om J)) (hs : Fn E s n (two J)) (hb
  : E b (two J)) (hv : IsPosBin J s v) : IsPosBin J (snoc J s n b) (if b = eM J then dbl J v else
  dbl1 J v) := by
  rcases hv with ⟨n', g, hn', hs', hg, h0, hst, hgv⟩
  have hne : n' = n := seqLen_unique J hn' hn hs' hs; rw [hne] at hgv hst
  have hgf := (mFs J _ _ g).mp hg; have hvm : E v (om J) := apEq J hgf hn hgv ▸ apMm J hgf hn
  let w := if b = eM J then dbl J v else dbl1 J v
  have hwm : E w (om J) := by
    by_cases h : b = eM J
    · dsimp only [w]; rw [if_pos h]; exact dbO J hvm
    · dsimp only [w]; rw [if_neg h]; exact d1O J hvm
  let g' := mR J (om J) (om J) (R := fun k y => (k = sC J n ∧ y = w) ∨ (k ≠ sC J n ∧ RH E g k y))
    (fO (fA (fQ z0 (fc (sC J n))) (fQ z1 (fc w))) (fA (fNe z0 (fc (sC J n))) (fR (fc g) z0 z1)))
  have hgf' : Fn E g' (om J) (om J) := fnMk J _
    (fun k hk => by
      by_cases h : k = sC J n
      · exact ⟨w, hwm, .inl ⟨h, rfl⟩⟩
      · exact ⟨aP J g k, apMm J hgf hk, .inr ⟨h, apRl J hgf hk⟩⟩)
    (fun k y1 y2 hk _ _ h₁ h₂ => by
      rcases h₁ with ⟨_, rfl⟩ | ⟨hn1, hr₁⟩ <;> rcases h₂ with ⟨he2, rfl⟩ | ⟨hn2, hr₂⟩
      · rfl
      · exact exF (hn2 ‹_›)
      · exact exF (hn1 he2)
      · exact (hgf.2 k hk).2 y1 y2 hr₁ hr₂)
  have hsn := isFunc_snoc J hn hs hb
  refine ⟨sC J n, g', sOm J hn, hsn, (mFs J _ _ g').mpr hgf', (rMk J _ _ _ _ _).mpr ⟨zOm J, oOm J,
    .inr ⟨(sN0 J n).symm, h0⟩⟩, fun k b' pk sk y hk hsk hsb hpk hbs => ?_, (rMk J _ _ _ _ _).mpr
    ⟨sOm J hn, hwm, .inl ⟨rfl, rfl⟩⟩⟩
  rw [(scI J k sk).mp hsk]; have hko := mOm J (sOm J hn) hk
  have hkne : k ≠ sC J n := fun he => omI J (sOm J hn) (he ▸ hk)
  have hgpk : RH E g k pk := by
    rcases ((rMk J _ _ _ k pk).mp hpk).2.2 with ⟨he, _⟩ | ⟨_, hr⟩
    · exact exF (hkne he)
    · exact hr
  rcases (mSc J n k).mp hk with hlt | rfl
  · have hbe : b' = aP J s k := (apEq J hsn hk hsb).symm.trans (app_snoc_lt J hn hs hb hlt)
    have hgr := hst k b' pk (sC J k) y hlt (mSc J k) (hbe ▸ apRl J hs hlt) hgpk hbs
    have hskne : sC J k ≠ sC J n := fun he => omI J hko (succ_inj J hko hn he ▸ hlt)
    have hym : E y (om J) := apEq J hgf (sOm J hko) hgr ▸ apMm J hgf (sOm J hko)
    exact (rMk J _ _ _ _ _).mpr ⟨sOm J hko, hym, .inr ⟨hskne, hgr⟩⟩
  · have hbe : b' = b := (apEq J hsn hk hsb).symm.trans (app_snoc_self J hn hs hb)
    subst hbe; have hpke : pk = v := (hgf.2 k hko).2 pk v hgpk hgv; subst hpke
    have hye : y = w := (binStep_iff J hb hvm y).mp hbs
    exact (rMk J _ _ _ _ _).mpr ⟨sOm J hko, hye ▸ hwm, .inl ⟨rfl, hye⟩⟩
private lemma posBin_ge_two_of_succ (J : ZM E) {s n v : V} (hn : E n (om J)) (hs : Fn E s (sC J n)
  (two J)) (hv : IsPosBin J s v) : v ≠ one J := by
  have hsub : Sub E n (sC J n) := fun k hk => (mSc J n k).mpr (.inl hk)
  have hr := fnRs J hs hsub; obtain ⟨⟨u, hu, hunz, hpu⟩, _⟩ := posBin_exists_unique J hn hr
  have hb := apMm J hs ((mSc J n n).mpr (.inr rfl))
  have hps : IsPosBin J s (if aP J s n = eM J then dbl J u else dbl1 J u) := by
    have := isPosBin_snoc J hn hr hb hpu; rwa [← eq_snoc_resFunc J hn hs] at this
  have hve := (posBin_exists_unique J (sOm J hn) hs).2 v _ hv hps; intro hv1; rw [hv1] at hve
  by_cases h0 : aP J s n = eM J
  · rw [if_pos h0] at hve
    exact dbl_ne_dbl1 J hu (zOm J) (hve.symm.trans (by rw [dbl1, dbl_zero J]; rfl))
  · rw [if_neg h0] at hve
    have hd0 : dbl J u = eM J := succ_inj J (dbO J hu) (zOm J) hve.symm
    exact hunz (dbl_inj J hu (zOm J) (hd0.trans (dbl_zero J).symm))
private lemma posBin_inj (J : ZM E) {s₁ s₂ v : V} (hs₁ : E s₁ (fSq J (two J))) (hs₂ : E s₂ (fSq J
  (two J))) (h₁ : IsPosBin J s₁ v) (h₂ : IsPosBin J s₂ v) : s₁ = s₂ := by
  obtain ⟨n1, hn1, hf₁⟩ := (mSq J _ s₁).mp hs₁
  have hi := omD J (P := fun m => ∀ a b w : V, E a (fSq J (two J)) → E b (fSq J (two J)) → Fn E a m
    (two J) → IsPosBin J a w → IsPosBin J b w → a = b) (fU (fU (fU (fI (fM z2 (fc (fSq J (two J))))
    (fI (fM z1 (fc (fSq J (two J)))) (fI (fFn z2 z3 (fc (two J))) (fI (fo_isPosBin J z2 z0) (fI
    (fo_isPosBin J z1 z0) (fQ z2 z1)))))))))
    (fun a b w _ hb hfa hpa hpb => by
      have hae := eq_emp_of_isFunc_zero J hfa; subst hae
      have hwe : w = one J := (posBin_exists_unique J (zOm J) hfa).2 w (one J) hpa (isPosBin_emp J)
      subst hwe; obtain ⟨nb, hnb, hfb⟩ := (mSq J _ b).mp hb
      rcases om_zero_or_succ J hnb with rfl | ⟨kb, hkb, rfl⟩
      · exact (eq_emp_of_isFunc_zero J hfb).symm
      · exact exF (posBin_ge_two_of_succ J hkb hfb hpb rfl))
    (fun m hm ih a b w _ hb hfa hpa hpb => by
      obtain ⟨nb, hnb, hfb⟩ := (mSq J _ b).mp hb
      rcases om_zero_or_succ J hnb with rfl | ⟨kb, hkb, rfl⟩
      · have hbe := eq_emp_of_isFunc_zero J hfb; subst hbe
        have hwe : w = one J := (posBin_exists_unique J (zOm J) hfb).2 w (one J) hpb (isPosBin_emp
          J)
        exact exF (posBin_ge_two_of_succ J hm hfa hpa hwe)
      · have hsub1 : Sub E m (sC J m) := fun k hk => (mSc J m k).mpr (.inl hk)
        have hsub2 : Sub E kb (sC J kb) := fun k hk => (mSc J kb k).mpr (.inl hk)
        have hr₁ := fnRs J hfa hsub1; have hr₂ := fnRs J hfb hsub2
        obtain ⟨⟨u1, hu1, _, hpu1⟩, _⟩ := posBin_exists_unique J hm hr₁
        obtain ⟨⟨u2, hu2, _, hpu2⟩, _⟩ := posBin_exists_unique J hkb hr₂
        have hb1 := apMm J hfa ((mSc J m m).mpr (.inr rfl))
        have hb2 := apMm J hfb ((mSc J kb kb).mpr (.inr rfl))
        have hps1 : IsPosBin J a (if aP J a m = eM J then dbl J u1 else dbl1 J u1) := by
          have := isPosBin_snoc J hm hr₁ hb1 hpu1; rwa [← eq_snoc_resFunc J hm hfa] at this
        have hps2 : IsPosBin J b (if aP J b kb = eM J then dbl J u2 else dbl1 J u2) := by
          have := isPosBin_snoc J hkb hr₂ hb2 hpu2; rwa [← eq_snoc_resFunc J hkb hfb] at this
        have hw₁ := (posBin_exists_unique J (sOm J hm) hfa).2 w _ hpa hps1
        have hw2 := (posBin_exists_unique J (sOm J hkb) hfb).2 w _ hpb hps2
        have heq := hw₁.symm.trans hw2
        have hpair : aP J a m = aP J b kb ∧ u1 = u2 := by
          rcases (mem_two J _).mp hb1 with h1 | h1 <;> rcases (mem_two J _).mp hb2 with h2 | h2
          · rw [if_pos h1, if_pos h2] at heq
            exact ⟨h1.trans h2.symm, dbl_inj J hu1 hu2 heq⟩
          · rw [if_pos h1, if_neg (h2.symm ▸ (zero_ne_one J).symm)] at heq
            exact exF (dbl_ne_dbl1 J hu1 hu2 heq)
          · rw [if_neg (h1.symm ▸ (zero_ne_one J).symm), if_pos h2] at heq
            exact exF (dbl_ne_dbl1 J hu2 hu1 heq.symm)
          · rw [if_neg (h1.symm ▸ (zero_ne_one J).symm), if_neg (h2.symm ▸ (zero_ne_one J).symm)]
              at heq
            exact ⟨h1.trans h2.symm, dbl_inj J hu1 hu2 (succ_inj J (dbO J hu1) (dbO J hu2) heq)⟩
        have hre : rF J a m = rF J b kb := ih _ _ u1 ((mSq J _ _).mpr ⟨m, hm, hr₁⟩) ((mSq J _
          _).mpr ⟨kb, hkb, hr₂⟩) hr₁ hpu1 (hpair.2 ▸ hpu2)
        have hmk : m = kb := seqLen_unique J hm hkb hr₁ (hre ▸ hr₂)
        have e1 := eq_snoc_resFunc J hm hfa; have e2 := eq_snoc_resFunc J hkb hfb
        have e3 : snoc J (rF J a m) m (aP J a m) = snoc J (rF J b kb) kb (aP J b kb) := by rw [hre,
          hpair.1, hmk]
        exact e1.trans (e3.trans e2.symm))
    n1 hn1 s₁ s₂ v hs₁ hs₂ hf₁ h₁ h₂
  exact hi
private lemma posBin_surj (J : ZM E) {v : V} (hv : E v (om J)) (hv0 : v ≠ eM J) : ∃ s : V, E s (fSq
  J (two J)) ∧ IsPosBin J s v := by
  exact omD J (P := fun m => ∀ w : V, E w m → w ≠ eM J → ∃ s : V, E s (fSq J (two J)) ∧ IsPosBin J
    s w) (fU (fI (fM z0 z1) (fI (fNe z0 (fc (eM J))) (fBX (fc (fSq J (two J))) (fo_isPosBin J z0
    z1))))) (fun w hw => exF (not_mem_emp J w hw))
    (fun m hm ih w hw hw0 => by
      have hwo := mOm J (sOm J hm) hw
      rcases (mSc J m w).mp hw with hlt | rfl
      · exact ih w hlt hw0
      · rcases dbl_or_dbl1 J hwo with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · have hu0 : u ≠ eM J := fun h0 => hw0 (h0 ▸ dbl_zero J)
          obtain ⟨s, hs, hps⟩ := ih u (lt_dbl_of_pos J hu hu0) hu0
          obtain ⟨n, hn, hfs⟩ := (mSq J _ s).mp hs
          have hpb := isPosBin_snoc J hn hfs (zero_mem_two J) hps; rw [if_pos rfl] at hpb
          exact ⟨snoc J s n (eM J), (mSq J _ _).mpr ⟨sC J n, sOm J hn, isFunc_snoc J hn hfs
            (zero_mem_two J)⟩, hpb⟩
        · rcases om0 J hu with rfl | hupos
          · have h1 : dbl1 J (eM J) = one J := by rw [dbl1, dbl_zero J]; rfl
            rw [h1]; exact ⟨eM J, emp_mem_finSeq J _, isPosBin_emp J⟩
          · have hu0 : u ≠ eM J := fun h0 => omI J (zOm J) (h0 ▸ hupos)
            obtain ⟨s, hs, hps⟩ := ih u (lt_dbl1 J hu) hu0
            obtain ⟨n, hn, hfs⟩ := (mSq J _ s).mp hs
            have hpb := isPosBin_snoc J hn hfs (one_mem_two J) hps
            rw [if_neg (zero_ne_one J).symm] at hpb
            exact ⟨snoc J s n (one J), (mSq J _ _).mpr ⟨sC J n, sOm J hn, isFunc_snoc J hn hfs
              (one_mem_two J)⟩, hpb⟩)
    (sC J v) (sOm J hv) v ((mSc J v v).mpr (.inr rfl)) hv0
private noncomputable def bCd (J : ZM E) : V := mR J (fSq J (two J)) (om J) (R := fun s m => ∃ v :
  V, ScS E m v ∧ IsPosBin J s v) (fX (fA (fSc z2 z0) (fo_isPosBin J z1 z0)))
private lemma bjB (J : ZM E) : BFn E (bCd J) (fSq J (two J)) (om J) := by
  have hfn : Fn E (bCd J) (fSq J (two J)) (om J) := fnMk J _
      (fun s hs => by
        obtain ⟨n, hn, hfs⟩ := (mSq J _ s).mp hs
        obtain ⟨⟨v, hv, hvnz, hpv⟩, _⟩ := posBin_exists_unique J hn hfs
        obtain ⟨m, hm, rfl⟩ := (om_zero_or_succ J hv).resolve_left hvnz
        exact ⟨m, hm, sC J m, mSc J m, hpv⟩)
      (fun s m₁ m₂ hs hm₁ hm2 ⟨v1, hs₁, hp₁⟩ ⟨v2, hs₂, hp₂⟩ => by
        obtain ⟨n, hn, hfs⟩ := (mSq J _ s).mp hs
        have hve := (posBin_exists_unique J hn hfs).2 v1 v2 hp₁ hp₂
        rw [(scI J m₁ v1).mp hs₁, (scI J m₂ v2).mp hs₂] at hve
        exact succ_inj J hm₁ hm2 hve)
  refine ⟨⟨hfn, fun s₁ s₂ m hs₁ hs₂ hr₁ hr₂ => ?_⟩, fun m hm => ?_⟩
  · rcases (rMk J _ _ _ s₁ m).mp hr₁ with ⟨_, _, v1, hv₁, hp₁⟩
    rcases (rMk J _ _ _ s₂ m).mp hr₂ with ⟨_, _, v2, hv2, hp₂⟩
    rw [(scI J m v1).mp hv₁] at hp₁; rw [(scI J m v2).mp hv2] at hp₂
    exact posBin_inj J hs₁ hs₂ hp₁ hp₂
  · obtain ⟨s, hs, hps⟩ := posBin_surj J (sOm J hm) (sN0 J m)
    exact ⟨s, hs, (rMk J _ _ _ s m).mpr ⟨hs, hm, sC J m, mSc J m, hps⟩⟩
private def IsNatSeqCode (J : ZM E) (s c : V) : Prop := ∃ n g : V, E n (om J) ∧ Fn E s n (om J) ∧ E
  g (fS J (om J) (om J)) ∧ RH E g (eM J) (eM J) ∧ (∀ k a pk sk y : V, E k n → ScS E k sk → RH E s k
  a → RH E g k pk → IsDyadic J pk a y → RH E g sk y) ∧ RH E g n c
private lemma fo_isNatSeqCode (J : ZM E) {k : ℕ} {s c : (Fin k → V) → V} (hs : FOT k s) (hc : FOT k
  c) : FOD E k (fun xs => IsNatSeqCode J (s xs) (c xs)) := fX (fX (fA (fM z1 (fc (om J))) (fA (fFn
  hs.wk.wk z1 (fc (om J))) (fA (fM z0 (fc (fS J (om J) (om J)))) (fA (fR z0 (fc (eM J)) (fc (eM
  J))) (fA (fU (fU (fU (fU (fU (fI (fM z4 z6) (fI (fSc z4 z1) (fI (fR hs.wk.wk.wk.wk.wk.wk.wk z4
  z3) (fI (fR z5 z4 z2) (fI (fo_isDyadic J z2 z3 z0) (fR z5 z1 z0))))))))))) (fR z0 z1
  hc.wk.wk)))))))
private noncomputable def nCd (J : ZM E) : V := mR J (fSq J (om J)) (om J) (R := fun s c =>
  IsNatSeqCode J s c) (fo_isNatSeqCode J z0 z1)
private lemma ijN (J : ZM E) : IFn E (nCd J) (fSq J (om J)) (om J) := by
  have hexu : ∀ {s n}, E n (om J) → Fn E s n (om J) → (∃ c : V, E c (om J) ∧ IsNatSeqCode J s c) ∧
    ∀ c1 c2 : V, IsNatSeqCode J s c1 → IsNatSeqCode J s c2 → c1 = c2 := by
    intro s n hn hs
    obtain ⟨g, hg, h0, hst⟩ := omR J (om J) (eM J) (zOm J) (H := fun k prev y => (E k n ∧ ∃ a : V,
      RH E s k a ∧ IsDyadic J prev a y) ∨ (¬ E k n ∧ y = prev)) (fO (fA (fM z0 (fc n)) (fX (fA (fR
      (fc s) z1 z0) (fo_isDyadic J z2 z0 z3)))) (fA (fN (fM z0 (fc n))) (fQ z2 z1)))
      (fun k p _ hp => by
        by_cases hk : E k n
        · have ha := apMm J hs hk
          exact ⟨mN J (p2N J p) (dbl1 J (aP J s k)), mlO J (pow2N_mem J hp) (d1O J ha), .inl ⟨hk,
            aP J s k, apRl J hs hk, (isDyadic_iff J hp ha _).mpr rfl⟩⟩
        · exact ⟨p, hp, .inr ⟨hk, rfl⟩⟩)
      (fun k p y1 y2 _ hp _ _ h₁ h₂ => by
        rcases h₁ with ⟨hk, a1, hr₁, hd₁⟩ | ⟨hnk, rfl⟩ <;>
          rcases h₂ with ⟨hk2, a2, hr₂, hd2⟩ | ⟨hnk2, rfl⟩
        · have hae : a1 = a2 := (hs.2 k hk).2 a1 a2 hr₁ hr₂; subst hae
          have ham : E a1 (om J) := apEq J hs hk hr₁ ▸ apMm J hs hk
          exact ((isDyadic_iff J hp ham y1).mp hd₁).trans ((isDyadic_iff J hp ham y2).mp hd2).symm
        · exact exF (hnk2 hk)
        · exact exF (hnk hk2)
        · rfl)
    refine ⟨⟨aP J g n, apMm J hg hn, n, g, hn, hs, (mFs J _ _ g).mpr hg, (rAp J hg (zOm J)).mpr
      h0.symm, fun k a pk sk y hk hsk hsa hpk hdy => ?_, apRl J hg hn⟩, fun c1 c2 h₁ h₂ => ?_⟩
    · rw [(scI J k sk).mp hsk]
      have hko := mOm J hn hk
      rcases hst k hko with ⟨_, a', hsa', hdy'⟩ | ⟨hnk, _⟩
      · have hae : a = a' := (hs.2 k hk).2 a a' hsa hsa'; subst hae
        have ham : E a (om J) := apEq J hs hk hsa ▸ apMm J hs hk; rw [← apEq J hg hko hpk] at hdy
        have hye := ((isDyadic_iff J (apMm J hg hko) ham y).mp hdy).trans ((isDyadic_iff J (apMm J
          hg hko) ham _).mp hdy').symm
        exact hye ▸ apRl J hg (sOm J hko)
      · exact exF (hnk hk)
    · rcases h₁ with ⟨n1, g₁, hn1, hs₁, hg1, h01, hst1, hc1⟩
      rcases h₂ with ⟨n2, g₂, hn2, hs₂, hg2, h0₂, hst2, hc2⟩
      have he₁ := seqLen_unique J hn1 hn hs₁ hs; rw [he₁] at hc1 hst1
      have he2 := seqLen_unique J hn2 hn hs₂ hs; rw [he2] at hc2 hst2
      have hgf1 := (mFs J _ _ g₁).mp hg1; have hgf2 := (mFs J _ _ g₂).mp hg2
      obtain ⟨y, hr₁, hr₂⟩ := omD J (P := fun k => (k = n ∨ E k n) → ∃ y : V, RH E g₁ k y ∧ RH E g₂
        k y) (fI (fO (fQ z0 (fc n)) (fM z0 (fc n))) (fX (fA (fR (fc g₁) z1 z0) (fR (fc g₂) z1
        z0)))) (fun _ => ⟨eM J, h01, h0₂⟩)
        (fun k hk ih hkn => by
          have hlt : E k n := hkn.elim (fun he => he ▸ (mSc J k k).mpr (.inr rfl)) (fun h => omT J
            hn ((mSc J k k).mpr (.inr rfl)) h)
          obtain ⟨pk, hr₁, hr₂⟩ := ih (.inr hlt)
          have hpkm : E pk (om J) := apEq J hgf1 hk hr₁ ▸ apMm J hgf1 hk; have ham := apMm J hs hlt
          have hdy : IsDyadic J pk (aP J s k) (mN J (p2N J pk) (dbl1 J (aP J s k))) :=
            (isDyadic_iff J hpkm ham _).mpr rfl
          exact ⟨_, hst1 k _ pk _ _ hlt (mSc J k) (apRl J hs hlt) hr₁ hdy, hst2 k _ pk _ _ hlt (mSc
            J k) (apRl J hs hlt) hr₂ hdy⟩) n hn (.inl rfl)
      exact (apEq J hgf1 hn hc1).symm.trans ((apEq J hgf1 hn hr₁).trans ((apEq J hgf2 hn
        hr₂).symm.trans (apEq J hgf2 hn hc2)))
  have hstep_code : ∀ {s n c}, E n (om J) → Fn E s (sC J n) (om J) → IsNatSeqCode J s c → ∃ u : V,
    E u (om J) ∧ IsNatSeqCode J (rF J s n) u ∧ c = mN J (p2N J u) (dbl1 J (aP J s n)) := by
    intro s n c hn hs hsc
    rcases hsc with ⟨n', g, hn', hs', hg, h0, hst, hgc⟩
    have hne := seqLen_unique J hn' (sOm J hn) hs' hs; subst hne; have hgf := (mFs J _ _ g).mp hg
    have hsub : Sub E n (sC J n) := fun k hk => (mSc J n k).mpr (.inl hk)
    have hr := fnRs J hs hsub; have hnn : E n (sC J n) := (mSc J n n).mpr (.inr rfl)
    let u := aP J g n; have hum : E u (om J) := apMm J hgf hn
    have hru : IsNatSeqCode J (rF J s n) u := ⟨n, g, hn, hr, hg, h0, fun k a pk sk y hk hsk hsa hpk
      hdy => hst k a pk sk y (hsub k hk) hsk ((rel_resFunc J s n k a).mp hsa).2 hpk hdy, apRl J hgf
      hn⟩
    have ham := apMm J hs hnn
    have hdy : IsDyadic J u (aP J s n) (mN J (p2N J u) (dbl1 J (aP J s n))) := (isDyadic_iff J hum
      ham _).mpr rfl
    have hgsn := hst n (aP J s n) u (sC J n) _ hnn (mSc J n) (apRl J hs hnn) (apRl J hgf hn) hdy
    exact ⟨u, hum, hru, (hgf.2 (sC J n) (sOm J hn)).2 c _ hgc hgsn⟩
  have hzero_code : ∀ {s c}, Fn E s (eM J) (om J) → IsNatSeqCode J s c → c = eM J := by
    intro s c hs ⟨n', g, hn', hs', hg, h0, _, hgc⟩
    have hne := seqLen_unique J hn' (zOm J) hs' hs; subst hne
    exact ((mFs J _ _ g).mp hg |>.2 (eM J) (zOm J)).2 c (eM J) hgc h0
  have hfn : Fn E (nCd J) (fSq J (om J)) (om J) := fnMk J _
      (fun s hs => by
        obtain ⟨n, hn, hfs⟩ := (mSq J _ s).mp hs; exact (hexu hn hfs).1)
      (fun s c1 c2 hs _ _ h₁ h₂ => by
        obtain ⟨n, hn, hfs⟩ := (mSq J _ s).mp hs; exact (hexu hn hfs).2 c1 c2 h₁ h₂)
  refine ⟨hfn, fun s₁ s₂ c hs₁ hs₂ hr₁ hr₂ => ?_⟩
  have hc1 := ((rMk J _ _ _ s₁ c).mp hr₁).2.2; have hc2 := ((rMk J _ _ _ s₂ c).mp hr₂).2.2
  obtain ⟨n1, hn1, hf₁⟩ := (mSq J _ s₁).mp hs₁
  exact omD J (P := fun m => ∀ a b w : V, E a (fSq J (om J)) → E b (fSq J (om J)) → Fn E a m (om J)
    → IsNatSeqCode J a w → IsNatSeqCode J b w → a = b) (fU (fU (fU (fI (fM z2 (fc (fSq J (om J))))
    (fI (fM z1 (fc (fSq J (om J)))) (fI (fFn z2 z3 (fc (om J))) (fI (fo_isNatSeqCode J z2 z0) (fI
    (fo_isNatSeqCode J z1 z0) (fQ z2 z1)))))))))
    (fun a b w _ hb hfa hca hcb => by
      have hw0 := hzero_code hfa hca; subst hw0; obtain ⟨nb, hnb, hfb⟩ := (mSq J _ b).mp hb
      rcases om_zero_or_succ J hnb with rfl | ⟨kb, hkb, rfl⟩
      · exact (eq_emp_of_isFunc_zero J hfa).trans (eq_emp_of_isFunc_zero J hfb).symm
      · obtain ⟨u, hu, _, hwe⟩ := hstep_code hkb hfb hcb
        exact exF (mulN_pos J (pow2N_mem J hu) (d1O J (apMm J hfb ((mSc J kb kb).mpr (.inr rfl))))
          (pow2N_ne_zero J hu) (sN0 J _) hwe.symm))
    (fun m hm ih a b w _ hb hfa hca hcb => by
      obtain ⟨u1, hu1, hru1, hw₁⟩ := hstep_code hm hfa hca
      obtain ⟨nb, hnb, hfb⟩ := (mSq J _ b).mp hb
      rcases om_zero_or_succ J hnb with rfl | ⟨kb, hkb, rfl⟩
      · have hw0 := hzero_code hfb hcb
        exact exF (mulN_pos J (pow2N_mem J hu1) (d1O J (apMm J hfa ((mSc J m m).mpr (.inr rfl))))
          (pow2N_ne_zero J hu1) (sN0 J _) (hw₁.symm.trans hw0))
      · obtain ⟨u2, hu2, hru2, hw2⟩ := hstep_code hkb hfb hcb
        have hv₁ := apMm J hfa ((mSc J m m).mpr (.inr rfl))
        have hv2 := apMm J hfb ((mSc J kb kb).mpr (.inr rfl))
        rcases dyadic_inj J hu1 hv₁ hu2 hv2 (hw₁.symm.trans hw2) with ⟨hue, hve⟩
        have hsub1 : Sub E m (sC J m) := fun k hk => (mSc J m k).mpr (.inl hk)
        have hsub2 : Sub E kb (sC J kb) := fun k hk => (mSc J kb k).mpr (.inl hk)
        have hr1' := fnRs J hfa hsub1; have hr2' := fnRs J hfb hsub2
        have hre := ih _ _ u1 ((mSq J _ _).mpr ⟨m, hm, hr1'⟩) ((mSq J _ _).mpr ⟨kb, hkb, hr2'⟩)
          hr1' hru1 (hue ▸ hru2)
        have hmk := seqLen_unique J hm hkb hr1' (hre ▸ hr2'); have h1 := eq_snoc_resFunc J hm hfa
        have h2 := eq_snoc_resFunc J hkb hfb
        have h3 : snoc J (rF J a m) m (aP J a m) = snoc J (rF J b kb) kb (aP J b kb) := by rw [hre,
          hve, hmk]
        exact h1.trans (h3.trans h2.symm))
    n1 hn1 s₁ s₂ c hs₁ hs₂ hf₁ hc1 hc2
private noncomputable def evS (J : ZM E) (x : V) : V := sS J (fSq J x) (P := fun s => ∃ n : V, EvO
  E (om J) n ∧ Fn E s n x) (fX (fA (fEv (fc (om J)) z0) (fFn z1 z0 (fc x))))
private noncomputable def odS (J : ZM E) (x : V) : V := sS J (fSq J x) (P := fun s => ∃ n : V, E n
  (om J) ∧ ¬ EvO E (om J) n ∧ Fn E s n x) (fX (fA (fM z0 (fc (om J))) (fA (fN (fEv (fc (om J)) z0))
  (fFn z1 z0 (fc x)))))
private lemma mES (J : ZM E) (x s : V) : E s (evS J x) ↔ ∃ n : V, EvO E (om J) n ∧ Fn E s n x :=
  (mSp J (fSq J x) _ s).trans ⟨fun h => h.2, fun ⟨n, hn, hs⟩ => ⟨(mSq J x s).mpr ⟨n, hn.1, hs⟩, n,
  hn, hs⟩⟩
private lemma mOS (J : ZM E) (x s : V) : E s (odS J x) ↔ ∃ n : V, E n (om J) ∧ ¬ EvO E (om J) n ∧
  Fn E s n x := (mSp J (fSq J x) _ s).trans ⟨fun h => h.2, fun ⟨n, hn, ho, hs⟩ => ⟨(mSq J x s).mpr
  ⟨n, hn, hs⟩, n, hn, ho, hs⟩⟩
private lemma stratI_iff (J : ZM E) (x σ : V) : IsPlayerIStrategy E (om J) x σ ↔ Fn E σ (evS J x) x
  := ⟨fun ⟨d, hd, hσ⟩ => (J.1 d _ fun s => (hd s).trans (mES J x s).symm) ▸ hσ, fun hσ => ⟨evS J x,
  mES J x, hσ⟩⟩
private lemma stratII_iff (J : ZM E) (x τ : V) : IsPlayerIIStrategy E (om J) x τ ↔ Fn E τ (odS J x)
  x := ⟨fun ⟨d, hd, hτ⟩ => (J.1 d _ fun s => (hd s).trans (mOS J x s).symm) ▸ hτ, fun hτ => ⟨odS J
  x, mOS J x, hτ⟩⟩
private def FlI (J : ZM E) (σ f : V) : Prop := ∀ n : V, EvO E (om J) n → aP J f n = aP J σ (rF J f
  n)
private def Fl2 (J : ZM E) (τ f : V) : Prop := ∀ n : V, E n (om J) → ¬ EvO E (om J) n → aP J f n =
  aP J τ (rF J f n)
private lemma resFunc_mem_evenSeq (J : ZM E) {f x n : V} (hf : Fn E f (om J) x) (hn : EvO E (om J)
  n) : E (rF J f n) (evS J x) := (mES J x _).mpr ⟨n, hn, fnRs J hf (fun _ hk => mOm J hn.1 hk)⟩
private lemma resFunc_mem_oddSeq (J : ZM E) {f x n : V} (hf : Fn E f (om J) x) (hn : E n (om J))
  (ho : ¬ EvO E (om J) n) : E (rF J f n) (odS J x) := (mOS J x _).mpr ⟨n, hn, ho, fnRs J hf (fun _
  hk => mOm J hn hk)⟩
private lemma isPlaySet_fspace (J : ZM E) (x : V) : IsPlaySet E x (fS J (om J) x) := ⟨om J,
  isOmega_om J, mFs J (om J) x⟩
private lemma adE (J : ZM E) {x a : V} (had : HAD E x) (ha : Sub E a (fS J (om J) x)) : (∃ σ : V,
  Fn E σ (evS J x) x ∧ ∀ f : V, Fn E f (om J) x → FlI J σ f → E f a) ∨ (∃ τ : V, Fn E τ (odS J x) x
  ∧ ∀ f : V, Fn E f (om J) x → Fl2 J τ f → ¬ E f a) := by
  obtain ⟨w, hw, hwin⟩ := had (fS J (om J) x) a (isPlaySet_fspace J x) ha
  rw [(isOmega_iff J w).mp hw] at hwin
  rcases hwin with ⟨σ, hσ, hwI⟩ | ⟨τ, hτ, hwII⟩
  · have hσf := (stratI_iff J x σ).mp hσ
    refine .inl ⟨σ, hσf, fun f hf hfol => hwI f hf fun n s y hn hs hy => ?_⟩
    rw [(isRestriction_iff J f n s).mp hs] at hy; change RH E f n y; rw [rAp J hf hn.1, hfol n hn]
    exact (rAp J hσf (resFunc_mem_evenSeq J hf hn)).mp hy
  · have hτf := (stratII_iff J x τ).mp hτ
    refine .inr ⟨τ, hτf, fun f hf hfol => hwII f hf fun n s y hn ho hs hy => ?_⟩
    rw [(isRestriction_iff J f n s).mp hs] at hy; change RH E f n y; rw [rAp J hf hn, hfol n hn ho]
    exact (rAp J hτf (resFunc_mem_oddSeq J hf hn ho)).mp hy
private lemma plI (J : ZM E) {x σ g : V} (hσ : Fn E σ (evS J x) x) (hg : Fn E g (om J) x) : ∃ f :
  V, Fn E f (om J) x ∧ FlI J σ f ∧ ∀ k : V, E k (om J) → aP J f (dbl1 J k) = aP J g k := by
  let Step : V → V → V → Prop := fun n p y => (EvO E (om J) n ∧ RH E σ p y) ∨ (¬ EvO E (om J) n ∧ ∃
    k d : V, E k (om J) ∧ BH E (adG J) k k d ∧ ScS E d n ∧ RH E g k y)
  have hStep : FOD E 3 (fun zs => Step (zs 0) (zs 1) (zs 2)) := fO (fA (fEv (fc (om J)) z0) (fR (fc
    σ) z1 z2)) (fA (fN (fEv (fc (om J)) z0)) (fX (fX (fA (fM z1 (fc (om J))) (fA (fAd J z1 z1 z0)
    (fA (fSc z0 z2) (fR (fc g) z1 z4)))))))
  obtain ⟨f, hf, hfs⟩ := wfR J (woO J) x hStep
    (fun n p hn hp => by
      by_cases hev : EvO E (om J) n
      · have hpm : E p (evS J x) := (mES J x p).mpr ⟨n, hev, initSeg_om J hn ▸ hp⟩
        exact ⟨aP J σ p, apMm J hσ hpm, .inl ⟨hev, apRl J hσ hpm⟩⟩
      · obtain ⟨k, hk, rfl⟩ := half_of_odd J hn hev
        exact ⟨aP J g k, apMm J hg hk, .inr ⟨hev, k, dbl J k, hk, (bAd J hk hk _).mpr rfl, mSc J _,
          apRl J hg hk⟩⟩)
    (fun n p y1 y2 hn hp _ _ h₁ h₂ => by
      rcases h₁ with ⟨hev, hr₁⟩ | ⟨ho, k₁, d₁, hk1, hd₁, hs₁, hr₁⟩ <;>
        rcases h₂ with ⟨hev2, hr₂⟩ | ⟨ho2, k₂, d2, hk2, hd2, hs₂, hr₂⟩
      · have hpm : E p (evS J x) := (mES J x p).mpr ⟨n, hev, initSeg_om J hn ▸ hp⟩
        exact (hσ.2 p hpm).2 y1 y2 hr₁ hr₂
      · exact exF (ho2 hev)
      · exact exF (ho hev2)
      · have hn1 := ((scI J d₁ n).mp hs₁).trans (congrArg (sC J) ((bAd J hk1 hk1 d₁).mp hd₁))
        have hn2 := ((scI J d2 n).mp hs₂).trans (congrArg (sC J) ((bAd J hk2 hk2 d2).mp hd2))
        have hke : k₁ = k₂ := dbl_inj J hk1 hk2 (succ_inj J (dbO J hk1) (dbO J hk2) (hn1.symm.trans
          hn2))
        subst hke; exact (hg.2 k₁ hk1).2 y1 y2 hr₁ hr₂)
  refine ⟨f, hf, fun n hn => ?_, fun k hk => ?_⟩
  · have hs := hfs n hn.1; rw [initSeg_om J hn.1] at hs
    rcases hs with ⟨_, hr⟩ | ⟨ho, _⟩
    · exact (apEq J hσ (resFunc_mem_evenSeq J hf hn) hr).symm
    · exact exF (ho hn)
  · rcases hfs (dbl1 J k) (d1O J hk) with ⟨hev, _⟩ | ⟨_, k', d, hk', hd, hs, hr⟩
    · exact exF (not_even_dbl1 J hk hev)
    · have hne := ((scI J d _).mp hs).trans (congrArg (sC J) ((bAd J hk' hk' d).mp hd))
      have hke : k = k' := dbl_inj J hk hk' (succ_inj J (dbO J hk) (dbO J hk') hne)
      subst hke; exact (apEq J hg hk hr).symm
private lemma pl2 (J : ZM E) {x τ g : V} (hτ : Fn E τ (odS J x) x) (hg : Fn E g (om J) x) : ∃ f :
  V, Fn E f (om J) x ∧ Fl2 J τ f ∧ ∀ k : V, E k (om J) → aP J f (dbl J k) = aP J g k := by
  let Step : V → V → V → Prop := fun n p y => (¬ EvO E (om J) n ∧ RH E τ p y) ∨ (EvO E (om J) n ∧ ∃
    k : V, E k (om J) ∧ BH E (adG J) k k n ∧ RH E g k y)
  have hStep : FOD E 3 (fun zs => Step (zs 0) (zs 1) (zs 2)) := fO (fA (fN (fEv (fc (om J)) z0))
    (fR (fc τ) z1 z2)) (fA (fEv (fc (om J)) z0) (fBX (fc (om J)) (fA (fAd J z0 z0 z1) (fR (fc g) z0
    z3))))
  obtain ⟨f, hf, hfs⟩ := wfR J (woO J) x hStep
    (fun n p hn hp => by
      by_cases hev : EvO E (om J) n
      · obtain ⟨k, hk, rfl⟩ := half_of_even J hev
        exact ⟨aP J g k, apMm J hg hk, .inr ⟨hev, k, hk, (bAd J hk hk _).mpr rfl, apRl J hg hk⟩⟩
      · have hpm : E p (odS J x) := (mOS J x p).mpr ⟨n, hn, hev, initSeg_om J hn ▸ hp⟩
        exact ⟨aP J τ p, apMm J hτ hpm, .inl ⟨hev, apRl J hτ hpm⟩⟩)
    (fun n p y1 y2 hn hp _ _ h₁ h₂ => by
      rcases h₁ with ⟨ho, hr₁⟩ | ⟨hev, k₁, hk1, hd₁, hr₁⟩ <;>
        rcases h₂ with ⟨ho2, hr₂⟩ | ⟨hev2, k₂, hk2, hd2, hr₂⟩
      · have hpm : E p (odS J x) := (mOS J x p).mpr ⟨n, hn, ho, initSeg_om J hn ▸ hp⟩
        exact (hτ.2 p hpm).2 y1 y2 hr₁ hr₂
      · exact exF (ho hev2)
      · exact exF (ho2 hev)
      · have hke : k₁ = k₂ := dbl_inj J hk1 hk2 (((bAd J hk1 hk1 n).mp hd₁).symm.trans ((bAd J hk2
          hk2 n).mp hd2))
        subst hke; exact (hg.2 k₁ hk1).2 y1 y2 hr₁ hr₂)
  refine ⟨f, hf, fun n hn ho => ?_, fun k hk => ?_⟩
  · have hs := hfs n hn; rw [initSeg_om J hn] at hs
    rcases hs with ⟨_, hr⟩ | ⟨hev, _⟩
    · exact (apEq J hτ (resFunc_mem_oddSeq J hf hn ho) hr).symm
    · exact exF (ho hev)
  · rcases hfs (dbl J k) (dbO J hk) with ⟨ho, _⟩ | ⟨_, k', hk', hd, hr⟩
    · exact exF (ho (even_dbl J hk))
    · have hke : k = k' := dbl_inj J hk hk' ((bAd J hk' hk' _).mp hd)
      subst hke; exact (apEq J hg hk hr).symm
private lemma ad_of_inj (J : ZM E) {x y ι y0 : V} (hι : IFn E ι y x) (hy0 : E y0 y) (had : HAD E x)
  : HAD E y := by
  intro plays a hplays ha
  rcases hplays with ⟨w, hw, hpl⟩
  have hwe := (isOmega_iff J w).mp hw; subst hwe
  have hpe : plays = fS J (om J) y := J.1 plays _ fun g => (hpl g).trans (mFs J _ y g).symm
  subst hpe; let rg := rgS J ι y x; let hbij := bjR J hι; let inv := iF J ι y rg
  have hinv := bjI J hbij
  have hinv_app : ∀ u, E u y → aP J inv (aP J ι u) = u := fun u hu => by
    have hm : E (aP J ι u) rg := (mRg J hι.1 _).mpr ⟨u, hu, rfl⟩
    rcases (rMk J rg y _ _ _).mp (apRl J hinv.1.1 hm) with ⟨_, hu', hr⟩
    exact (ijI J hι.1).mp hι _ u hu' hu (apEq J hι.1 hu' hr)
  let a' := sS J (fS J (om J) x) (P := fun f => ((∀ n z : V, E n (om J) → RH E f n z → E z rg) ∧ ∃
    g : V, E g a ∧ ∀ n u z : V, E n (om J) → RH E g n u → RH E ι u z → RH E f n z) ∨ ∃ n z : V, E n
    (om J) ∧ RH E f n z ∧ ¬ E z rg ∧ (∀ k z' : V, E k n → RH E f k z' → E z' rg) ∧ ¬ EvO E (om J)
    n) (fO (fA (fU (fU (fI (fM z1 (fc (om J))) (fI (fR z2 z1 z0) (fM z0 (fc rg)))))) (fBX (fc a)
    (fU (fU (fU (fI (fM z2 (fc (om J))) (fI (fR z3 z2 z1) (fI (fR (fc ι) z1 z0) (fR z4 z2
    z0))))))))) (fX (fX (fA (fM z1 (fc (om J))) (fA (fR z2 z1 z0) (fA (fN (fM z0 (fc rg))) (fA (fU
    (fU (fI (fM z1 z3) (fI (fR z4 z1 z0) (fM z0 (fc rg)))))) (fN (fEv (fc (om J)) z1)))))))))
  have ha'sub : Sub E a' (fS J (om J) x) := fun f hf => ((mSp J (fS J (om J) x) _ f).mp hf).1
  refine ⟨om J, isOmega_om J, ?_⟩
  rcases adE J had ha'sub with ⟨σ, hσ, hwI⟩ | ⟨τ, hτ, hwII⟩
  · -- Pull back Player I's winning strategy `sigma` along `iota`.
    let σ' := mR J (evS J y) y (R := fun s u => ∃ n t z : V, EvO E (om J) n ∧ Fn E s n y ∧ E t (evS
      J x) ∧ Fn E t n x ∧ (∀ k v w : V, E k n → RH E s k v → RH E ι v w → RH E t k w) ∧ RH E σ t z
      ∧ ((E z rg ∧ RH E ι u z) ∨ (¬ E z rg ∧ u = y0))) (fX (fX (fX (fA (fEv (fc (om J)) z2) (fA
      (fFn z3 z2 (fc y)) (fA (fM z1 (fc (evS J x))) (fA (fFn z1 z2 (fc x)) (fA (fU (fU (fU (fI (fM
      z2 z5) (fI (fR z6 z2 z1) (fI (fR (fc ι) z1 z0) (fR z4 z2 z0))))))) (fA (fR (fc σ) z1 z0) (fO
      (fA (fM z0 (fc rg)) (fR (fc ι) z4 z0)) (fA (fN (fM z0 (fc rg))) (fQ z4 (fc y0)))))))))))))
    have hσ'f : Fn E σ' (evS J y) y := fnMk J _
      (fun s hs => by
        obtain ⟨n, hn, hfs⟩ := (mES J y s).mp hs; let t := cF J ι s n x
        have hft := isFunc_comp J hfs hι.1
        have htm : E t (evS J x) := (mES J x t).mpr ⟨n, hn, hft⟩
        have hcoh : ∀ k v w, E k n → RH E s k v → RH E ι v w → RH E t k w := by
          intro k v w hk hsv hvw; have hve := apEq J hfs hk hsv
          rw [rAp J hft hk, app_comp J hfs hι.1 hk, hve]
          exact (apEq J hι.1 (hve ▸ apMm J hfs hk) hvw).symm
        let z := aP J σ t; by_cases hz : E z rg
        · obtain ⟨u, hu, hiu⟩ := (mRg J hι.1 z).mp hz
          exact ⟨u, hu, n, t, z, hn, hfs, htm, hft, hcoh, apRl J hσ htm, .inl ⟨hz, hiu ▸ apRl J
            hι.1 hu⟩⟩
        · exact ⟨y0, hy0, n, t, z, hn, hfs, htm, hft, hcoh, apRl J hσ htm, .inr ⟨hz, rfl⟩⟩)
      (fun _ u1 u2 _ hu1 hu2 ⟨n1, t₁, z₁, hn1, hs₁, htm1, ht1, hc1, hz1, ho1⟩
          ⟨n2, t₂, z₂, hn2, hs₂, _, ht2, hc2, hz2, ho2⟩ => by
        have hne := seqLen_unique J hn1.1 hn2.1 hs₁ hs₂; subst hne
        have hte : t₁ = t₂ := fnX J ht1 ht2 fun k hk => by
          have h1 := hc1 k _ _ hk (apRl J hs₁ hk) (apRl J hι.1 (apMm J hs₁ hk))
          have h2 := hc2 k _ _ hk (apRl J hs₁ hk) (apRl J hι.1 (apMm J hs₁ hk))
          exact (apEq J ht1 hk h1).trans (apEq J ht2 hk h2).symm
        subst hte; have hze : z₁ = z₂ := (hσ.2 t₁ htm1).2 z₁ z₂ hz1 hz2; subst hze
        rcases ho1 with ⟨hrg, hi1⟩ | ⟨hnrg, rfl⟩ <;> rcases ho2 with ⟨hrg2, hi₂⟩ | ⟨hnrg2, rfl⟩
        · exact hι.2 u1 u2 z₁ hu1 hu2 hi1 hi₂
        · exact exF (hnrg2 hrg)
        · exact exF (hnrg hrg2)
        · rfl)
    refine .inl ⟨σ', (stratI_iff J y σ').mpr hσ'f, fun g hg hfol => ?_⟩
    have hfol' : ∀ n, EvO E (om J) n → aP J g n = aP J σ' (rF J g n) := fun n hn => apEq J hg hn.1
      (hfol n (rF J g n) _ hn (isRestriction_resFunc J g n) (apRl J hσ'f (resFunc_mem_evenSeq J hg
      hn)))
    let f := cF J ι g (om J) x; have hf : Fn E f (om J) x := isFunc_comp J hg hι.1
    have hres_comp : ∀ m, E m (om J) →
        rF J f m = cF J ι (rF J g m) m x := fun m hm => by
      have hsub : Sub E m (om J) := fun k hk => mOm J hm hk
      have hrgm := fnRs J hg hsub
      refine fnX J (fnRs J hf hsub) (isFunc_comp J hrgm hι.1) fun k hk => ?_
      rw [apRs J hf hsub hk, app_comp J hg hι.1 (hsub k hk), app_comp J hrgm hι.1 hk, apRs J hg
        hsub hk]
    have hstay_all : ∀ n, EvO E (om J) n → E (aP J σ (rF J f n)) rg := by
      intro n hn; apply byC; intro hnrg
      obtain ⟨m, hmo, ⟨hmev, hmnrg⟩, hmin⟩ := om_min J (P := fun m => EvO E (om J) m ∧ ∀ t z : V,
        Rst E f m t → RH E σ t z → ¬ E z rg) (fA (fEv (fc (om J)) z0) (fU (fU (fI (fRs (fc f) z2
        z1) (fI (fR (fc σ) z1 z0) (fN (fM z0 (fc rg))))))))
        ⟨n, hn.1, hn, fun t z ht hz => by
          rw [(isRestriction_iff J f n t).mp ht] at hz
          rwa [← apEq J hσ (resFunc_mem_evenSeq J hf hn) hz]⟩
      have hprev : ∀ k, E k m → EvO E (om J) k → aP J f k = aP J σ (rF J f k) := by
        intro k hkm hkev
        have hkrg : E (aP J σ (rF J f k)) rg := by
          apply byC; intro hnk
          rcases hmin k hkev.1 ⟨hkev, fun t z ht hz => by
            rw [(isRestriction_iff J f k t).mp ht] at hz
            rwa [← apEq J hσ (resFunc_mem_evenSeq J hf hkev) hz]⟩ with rfl | hmk
          · exact omI J hmo hkm
          · exact omI J hmo (omT J hmo hmk hkm)
        have hsub : Sub E k (om J) := fun j hj => mOm J hkev.1 hj
        have hgk := hfol' k hkev
        rcases (rMk J _ _ _ _ _).mp
          (apRl J hσ'f (resFunc_mem_evenSeq J hg hkev)) with
          ⟨_, _, k', t', z', hk'ev, hsk', _, hft', hcoh, hσz, ho⟩
        have hke := seqLen_unique J hk'ev.1 hkev.1 hsk' (fnRs J hg hsub)
        cases hke
        have hte : t' = rF J f k := fnX J hft' (fnRs J hf hsub)
          fun j hj => by
            have h1 := hcoh j _ _ hj (apRl J hsk' hj) (apRl J hι.1 (apMm J hsk' hj))
            rw [apEq J hft' hj h1, apRs J hf hsub hj, app_comp J hg hι.1 (hsub j hj), ← apRs J hg
              hsub hj]
        subst hte; have hze := apEq J hσ (resFunc_mem_evenSeq J hf hkev) hσz
        rcases ho with ⟨_, hiu⟩ | ⟨hnrg', _⟩
        · rw [app_comp J hg hι.1 hkev.1, hgk, apEq J hι.1 (apMm J hσ'f (resFunc_mem_evenSeq J hg
            hkev)) hiu, hze]
        · exact exF (hnrg' (hze ▸ hkrg))
      let gf := mR J (om J) x (R := fun q z => ∃ d k : V, BH E (adG J) q q d ∧ ScS E d k ∧ RH E f k
        z) (fX (fX (fA (fAd J z2 z2 z1) (fA (fSc z1 z0) (fR (fc f) z0 z3)))))
      have hgf : Fn E gf (om J) x := fnMk J _ (fun q hq => ⟨aP J f (dbl1 J q), apMm J hf (d1O J
        hq), dbl J q, dbl1 J q, (bAd J hq hq _).mpr rfl, mSc J _, apRl J hf (d1O J hq)⟩)
        (fun q z₁ z₂ hq _ _ ⟨d₁, k₁, hd₁, hs₁, hr₁⟩ ⟨d2, k₂, hd2, hs₂, hr₂⟩ => by
          rw [(scI J d₁ k₁).mp hs₁, (bAd J hq hq d₁).mp hd₁] at hr₁
          rw [(scI J d2 k₂).mp hs₂, (bAd J hq hq d2).mp hd2] at hr₂
          exact (hf.2 _ (d1O J hq)).2 z₁ z₂ hr₁ hr₂)
      obtain ⟨f2, hf2, hfol2, hodd2⟩ := plI J hσ hgf
      have hodd2' : ∀ q, E q (om J) → aP J f2 (dbl1 J q) = aP J f (dbl1 J q) := by
        intro q hq; rw [hodd2 q hq]
        rcases (rMk J _ _ _ q _).mp (apRl J hgf hq) with ⟨_, _, d, k, hd, hs, hr⟩
        rw [(scI J d k).mp hs, (bAd J hq hq d).mp hd] at hr; exact (apEq J hf (d1O J hq) hr).symm
      have hsubm : Sub E m (om J) := fun k hk => mOm J hmo hk
      have hresm : rF J f2 m = rF J f m := by
        have hall := omD J (P := fun r => ∀ k : V, E k r → E k m → ∃ z : V, RH E f2 k z ∧ RH E f k
          z) (fU (fI (fM z0 z1) (fI (fM z0 (fc m)) (fX (fA (fR (fc f2) z1 z0) (fR (fc f) z1
          z0)))))) (fun k hk => exF (not_mem_emp J k hk))
          (fun r _ ih k hkr hkm => by
            have hko := mOm J hmo hkm
            rcases (mSc J r k).mp hkr with hlt | rfl
            · exact ih k hlt hkm
            · have hsub : Sub E k (om J) := fun j hj => mOm J hko hj
              have hre : rF J f2 k = rF J f k :=
                fnX J (fnRs J hf2 hsub) (fnRs J hf hsub) fun j hj => by
                  obtain ⟨z, h1, h2⟩ := ih j hj (omT J hmo hj hkm)
                  rw [apRs J hf2 hsub hj, apRs J hf hsub hj, apEq J hf2 (hsub j hj) h1, apEq J hf
                    (hsub j hj) h2]
              have heq : aP J f2 k = aP J f k := by
                by_cases hkev : EvO E (om J) k
                · rw [hfol2 k hkev, hre, hprev k hkm hkev]
                · obtain ⟨q, hq, rfl⟩ := half_of_odd J hko hkev
                  exact hodd2' q hq
              exact ⟨aP J f k, heq ▸ apRl J hf2 hko, apRl J hf hko⟩) m hmo
        refine fnX J (fnRs J hf2 hsubm) (fnRs J hf hsubm) fun k hk => ?_
        obtain ⟨z, h1, h2⟩ := hall k hk hk
        rw [apRs J hf2 hsubm hk, apRs J hf hsubm hk, apEq J hf2 (hsubm k hk) h1, apEq J hf (hsubm k
          hk) h2]
      have hf2m_nrg : ¬ E (aP J f2 m) rg := by
        rw [hfol2 m hmev, hresm]
        exact hmnrg _ _ (isRestriction_resFunc J f m) (apRl J hσ (resFunc_mem_evenSeq J hf hmev))
      rcases ((mSp J (fS J (om J) x) _ f2).mp (hwI f2 hf2 hfol2)).2 with
        ⟨hallrg, _⟩ | ⟨k, z, hko, hfkz, hznrg, hkprev, hkodd⟩
      · exact hf2m_nrg (hallrg m _ hmo (apRl J hf2 hmo))
      · rcases omC J hko hmo with hlt | rfl | hlt
        · have heq : z = aP J f k := by
            have := congrArg (fun r => aP J r k) hresm
            rw [apRs J hf2 hsubm hlt, apRs J hf hsubm hlt] at this
            exact (apEq J hf2 hko hfkz).symm.trans this
          rw [heq, app_comp J hg hι.1 hko] at hznrg
          exact hznrg ((mRg J hι.1 _).mpr ⟨aP J g k, apMm J hg hko, rfl⟩)
        · exact hkodd hmev
        · exact hf2m_nrg (hkprev m _ hlt (apRl J hf2 hmo))
    have _ := hres_comp
    have hf_fol : FlI J σ f := fun n hn => by
      have hsub : Sub E n (om J) := fun k hk => mOm J hn.1 hk
      rcases (rMk J _ _ _ _ _).mp
        (apRl J hσ'f (resFunc_mem_evenSeq J hg hn)) with
        ⟨_, _, n', t', z', hn', hsn', _, hft', hcoh, hσz, ho⟩
      have hne := seqLen_unique J hn'.1 hn.1 hsn' (fnRs J hg hsub); cases hne
      have hte : t' = rF J f n := fnX J hft' (fnRs J hf hsub) fun j hj => by
        have h1 := hcoh j _ _ hj (apRl J hsn' hj) (apRl J hι.1 (apMm J hsn' hj))
        rw [apEq J hft' hj h1, apRs J hf hsub hj, app_comp J hg hι.1 (hsub j hj), ← apRs J hg hsub
          hj]
      subst hte; have hze := apEq J hσ (resFunc_mem_evenSeq J hf hn) hσz
      rcases ho with ⟨_, hiu⟩ | ⟨hnrg, _⟩
      · rw [app_comp J hg hι.1 hn.1, hfol' n hn, apEq J hι.1 (apMm J hσ'f (resFunc_mem_evenSeq J hg
          hn)) hiu, hze]
      · exact exF (hnrg (hze ▸ hstay_all n hn))
    rcases ((mSp J (fS J (om J) x) _ f).mp (hwI f hf hf_fol)).2 with
      ⟨_, g', hg'a, hgg'⟩ | ⟨n, z, hno, hfnz, hznrg, _, _⟩
    · have hfg' := (mFs J _ y g').mp (ha g' hg'a)
      have hge : g = g' := fnX J hg hfg' fun n hn => by
        have hr := hgg' n _ _ hn (apRl J hfg' hn) (apRl J hι.1 (apMm J hfg' hn))
        have he := (app_comp J hg hι.1 hn).symm.trans (apEq J hf hn hr)
        exact (ijI J hι.1).mp hι _ _ (apMm J hg hn) (apMm J hfg' hn) he
      exact hge ▸ hg'a
    · have hze := (apEq J hf hno hfnz).symm.trans (app_comp J hg hι.1 hno)
      exact exF (hznrg (hze ▸ (mRg J hι.1 _).mpr ⟨aP J g n, apMm J hg hno, rfl⟩))
  · -- Pull back Player II's winning strategy `tau` along `iota` (exact dual).
    let τ' := mR J (odS J y) y (R := fun s u => ∃ n t z : V, E n (om J) ∧ ¬ EvO E (om J) n ∧ Fn E s
      n y ∧ E t (odS J x) ∧ Fn E t n x ∧ (∀ k v w : V, E k n → RH E s k v → RH E ι v w → RH E t k
      w) ∧ RH E τ t z ∧ ((E z rg ∧ RH E ι u z) ∨ (¬ E z rg ∧ u = y0))) (fX (fX (fX (fA (fM z2 (fc
      (om J))) (fA (fN (fEv (fc (om J)) z2)) (fA (fFn z3 z2 (fc y)) (fA (fM z1 (fc (odS J x))) (fA
      (fFn z1 z2 (fc x)) (fA (fU (fU (fU (fI (fM z2 z5) (fI (fR z6 z2 z1) (fI (fR (fc ι) z1 z0) (fR
      z4 z2 z0))))))) (fA (fR (fc τ) z1 z0) (fO (fA (fM z0 (fc rg)) (fR (fc ι) z4 z0)) (fA (fN (fM
      z0 (fc rg))) (fQ z4 (fc y0))))))))))))))
    have hτ'f : Fn E τ' (odS J y) y := fnMk J _
      (fun s hs => by
        obtain ⟨n, hn, hno, hfs⟩ := (mOS J y s).mp hs; let t := cF J ι s n x
        have hft := isFunc_comp J hfs hι.1
        have htm : E t (odS J x) := (mOS J x t).mpr ⟨n, hn, hno, hft⟩
        have hcoh : ∀ k v w, E k n → RH E s k v → RH E ι v w → RH E t k w := by
          intro k v w hk hsv hvw; have hve := apEq J hfs hk hsv
          rw [rAp J hft hk, app_comp J hfs hι.1 hk, hve]
          exact (apEq J hι.1 (hve ▸ apMm J hfs hk) hvw).symm
        let z := aP J τ t; by_cases hz : E z rg
        · obtain ⟨u, hu, hiu⟩ := (mRg J hι.1 z).mp hz
          exact ⟨u, hu, n, t, z, hn, hno, hfs, htm, hft, hcoh, apRl J hτ htm, .inl ⟨hz, hiu ▸ apRl
            J hι.1 hu⟩⟩
        · exact ⟨y0, hy0, n, t, z, hn, hno, hfs, htm, hft, hcoh, apRl J hτ htm, .inr ⟨hz, rfl⟩⟩)
      (fun _ u1 u2 _ hu1 hu2 ⟨n1, t₁, z₁, hn1, _, hs₁, htm1, ht1, hc1, hz1, ho1⟩
          ⟨n2, t₂, z₂, hn2, _, hs₂, _, ht2, hc2, hz2, ho2⟩ => by
        have hne := seqLen_unique J hn1 hn2 hs₁ hs₂; subst hne
        have hte : t₁ = t₂ := fnX J ht1 ht2 fun k hk => by
          have h1 := hc1 k _ _ hk (apRl J hs₁ hk) (apRl J hι.1 (apMm J hs₁ hk))
          have h2 := hc2 k _ _ hk (apRl J hs₁ hk) (apRl J hι.1 (apMm J hs₁ hk))
          exact (apEq J ht1 hk h1).trans (apEq J ht2 hk h2).symm
        subst hte; have hze : z₁ = z₂ := (hτ.2 t₁ htm1).2 z₁ z₂ hz1 hz2; subst hze
        rcases ho1 with ⟨hrg, hi1⟩ | ⟨hnrg, rfl⟩ <;> rcases ho2 with ⟨hrg2, hi₂⟩ | ⟨hnrg2, rfl⟩
        · exact hι.2 u1 u2 z₁ hu1 hu2 hi1 hi₂
        · exact exF (hnrg2 hrg)
        · exact exF (hnrg hrg2)
        · rfl)
    let _ := hinv_app
    refine .inr ⟨τ', (stratII_iff J y τ').mpr hτ'f, fun g hg hfol hga => ?_⟩
    have hfol' : ∀ n, E n (om J) → ¬ EvO E (om J) n → aP J g n = aP J τ' (rF J g n) := fun n hn ho
      => apEq J hg hn (hfol n (rF J g n) _ hn ho (isRestriction_resFunc J g n) (apRl J hτ'f
      (resFunc_mem_oddSeq J hg hn ho)))
    let f := cF J ι g (om J) x; have hf : Fn E f (om J) x := isFunc_comp J hg hι.1
    have hstep_eq : ∀ {k}, E k (om J) → ¬ EvO E (om J) k → E (aP J τ (rF J f k)) rg → aP J f k = aP
      J τ (rF J f k) := by
      intro k hk hko hkrg
      have hsub : Sub E k (om J) := fun j hj => mOm J hk hj
      rcases (rMk J _ _ _ _ _).mp
        (apRl J hτ'f (resFunc_mem_oddSeq J hg hk hko)) with
        ⟨_, _, k', t', z', hk', _, hsk', _, hft', hcoh, hτz, ho⟩
      have hke := seqLen_unique J hk' hk hsk' (fnRs J hg hsub); cases hke
      have hte : t' = rF J f k := fnX J hft' (fnRs J hf hsub) fun j hj => by
        have h1 := hcoh j _ _ hj (apRl J hsk' hj) (apRl J hι.1 (apMm J hsk' hj))
        rw [apEq J hft' hj h1, apRs J hf hsub hj, app_comp J hg hι.1 (hsub j hj), ← apRs J hg hsub
          hj]
      subst hte; have hze := apEq J hτ (resFunc_mem_oddSeq J hf hk hko) hτz
      rcases ho with ⟨_, hiu⟩ | ⟨hnrg, _⟩
      · rw [app_comp J hg hι.1 hk, hfol' k hk hko, apEq J hι.1 (apMm J hτ'f (resFunc_mem_oddSeq J
          hg hk hko)) hiu, hze]
      · exact exF (hnrg (hze ▸ hkrg))
    have hstay_all : ∀ n, E n (om J) → ¬ EvO E (om J) n → E (aP J τ (rF J f n)) rg := by
      intro n hn hno; apply byC; intro hnrg
      obtain ⟨m, hmo, ⟨hmodd, hmnrg⟩, hmin⟩ := om_min J (P := fun m => ¬ EvO E (om J) m ∧ ∀ t z :
        V, Rst E f m t → RH E τ t z → ¬ E z rg) (fA (fN (fEv (fc (om J)) z0)) (fU (fU (fI (fRs (fc
        f) z2 z1) (fI (fR (fc τ) z1 z0) (fN (fM z0 (fc rg))))))))
        ⟨n, hn, hno, fun t z ht hz => by
          rw [(isRestriction_iff J f n t).mp ht] at hz
          rwa [← apEq J hτ (resFunc_mem_oddSeq J hf hn hno) hz]⟩
      let gf := mR J (om J) x (R := fun q z => ∃ k : V, BH E (adG J) q q k ∧ RH E f k z) (fX (fA
        (fAd J z1 z1 z0) (fR (fc f) z0 z2)))
      have hgf : Fn E gf (om J) x := fnMk J _ (fun q hq => ⟨aP J f (dbl J q), apMm J hf (dbO J hq),
        dbl J q, (bAd J hq hq _).mpr rfl, apRl J hf (dbO J hq)⟩)
        (fun q z₁ z₂ hq _ _ ⟨k₁, hd₁, hr₁⟩ ⟨k₂, hd2, hr₂⟩ => by
          rw [(bAd J hq hq k₁).mp hd₁] at hr₁; rw [(bAd J hq hq k₂).mp hd2] at hr₂
          exact (hf.2 _ (dbO J hq)).2 z₁ z₂ hr₁ hr₂)
      obtain ⟨f2, hf2, hfol2, hev2⟩ := pl2 J hτ hgf
      have hsubm : Sub E m (om J) := fun k hk => mOm J hmo hk
      have hresm : rF J f2 m = rF J f m := by
        have hall := omD J (P := fun r => ∀ k : V, E k r → E k m → ∃ z : V, RH E f2 k z ∧ RH E f k
          z) (fU (fI (fM z0 z1) (fI (fM z0 (fc m)) (fX (fA (fR (fc f2) z1 z0) (fR (fc f) z1
          z0)))))) (fun k hk => exF (not_mem_emp J k hk))
          (fun r _ ih k hkr hkm => by
            have hko := mOm J hmo hkm
            rcases (mSc J r k).mp hkr with hlt | rfl
            · exact ih k hlt hkm
            · have hsub : Sub E k (om J) := fun j hj => mOm J hko hj
              have hre : rF J f2 k = rF J f k :=
                fnX J (fnRs J hf2 hsub) (fnRs J hf hsub) fun j hj => by
                  obtain ⟨z, h1, h2⟩ := ih j hj (omT J hmo hj hkm)
                  rw [apRs J hf2 hsub hj, apRs J hf hsub hj, apEq J hf2 (hsub j hj) h1, apEq J hf
                    (hsub j hj) h2]
              have heq : aP J f2 k = aP J f k := by
                by_cases hkev : EvO E (om J) k
                · obtain ⟨q, hq, rfl⟩ := half_of_even J hkev
                  rw [hev2 q hq]
                  rcases (rMk J _ _ _ q _).mp (apRl J hgf hq) with ⟨_, _, k', hd, hr⟩
                  rw [(bAd J hq hq k').mp hd] at hr; exact (apEq J hf (dbO J hq) hr).symm
                · have hkrg : E (aP J τ (rF J f k)) rg :=
                    byC fun hnk => by
                      rcases hmin k hko ⟨hkev, fun t z ht hz => by
                        rw [(isRestriction_iff J f k t).mp ht] at hz
                        rwa [← apEq J hτ (resFunc_mem_oddSeq J hf hko hkev) hz]⟩
                        with rfl | hmk
                      · exact omI J hmo hkm
                      · exact omI J hmo (omT J hmo hmk hkm)
                  rw [hfol2 k hko hkev, hre, hstep_eq hko hkev hkrg]
              exact ⟨aP J f k, heq ▸ apRl J hf2 hko, apRl J hf hko⟩) m hmo
        refine fnX J (fnRs J hf2 hsubm) (fnRs J hf hsubm) fun k hk => ?_
        obtain ⟨z, h1, h2⟩ := hall k hk hk
        rw [apRs J hf2 hsubm hk, apRs J hf hsubm hk, apEq J hf2 (hsubm k hk) h1, apEq J hf (hsubm k
          hk) h2]
      have hf2m_nrg : ¬ E (aP J f2 m) rg := by
        rw [hfol2 m hmo hmodd, hresm]
        exact hmnrg _ _ (isRestriction_resFunc J f m) (apRl J hτ (resFunc_mem_oddSeq J hf hmo
          hmodd))
      have hf2a : E f2 a' := (mSp J (fS J (om J) x) _ f2).mpr ⟨(mFs J _ x f2).mpr hf2, .inr ⟨m, aP
        J f2 m, hmo, apRl J hf2 hmo,
          hf2m_nrg, fun k z hkm hfk => by
            have hko := mOm J hmo hkm
            have := congrArg (fun r => aP J r k) hresm
            rw [apRs J hf2 hsubm hkm, apRs J hf hsubm hkm] at this
            rw [← apEq J hf2 hko hfk, this, app_comp J hg hι.1 hko]
            exact (mRg J hι.1 _).mpr ⟨aP J g k, apMm J hg hko, rfl⟩,
          hmodd⟩⟩
      exact hwII f2 hf2 hfol2 hf2a
    have hf_fol : Fl2 J τ f := fun n hn hno => hstep_eq hn hno (hstay_all n hn hno)
    have hfa : E f a' := (mSp J (fS J (om J) x) _ f).mpr
      ⟨(mFs J _ x f).mpr hf, .inl ⟨fun n z hn hr => by
          rw [← apEq J hf hn hr, app_comp J hg hι.1 hn]
          exact (mRg J hι.1 _).mpr ⟨aP J g n, apMm J hg hn, rfl⟩,
        g, hga, fun n u z hn hgu hiuz => by
          have hue := apEq J hg hn hgu; rw [rAp J hf hn, app_comp J hg hι.1 hn, hue]
          exact (apEq J hι.1 (hue ▸ apMm J hg hn) hiuz).symm⟩⟩
    exact hwII f hf hf_fol hfa
private lemma not_ad_two_of_wo (J : ZM E) {rc : V} (hwo : SWO E (fS J (om J) (two J)) rc) : ¬ HAD E
  (two J) := by
  intro had; let C := fS J (om J) (two J); let eSeq := evS J (two J); let oSeq := odS J (two J)
  let sI := fS J eSeq (two J); let sII := fS J oSeq (two J)
  let S := bU J (cP J (sG J (eM J)) sI) (cP J (sG J (one J)) sII); have hbc := bjB J
  let θ := mR J S C (R := fun p x => (∃ σ : V, E σ sI ∧ OP E (eM J) σ p ∧ RH E x (eM J) (eM J) ∧ ∀
    m : V, E m (om J) → ∀ sm : V, ScS E m sm → ((∃ s b : V, E s eSeq ∧ RH E (bCd J) s m ∧ RH E σ s
    b ∧ RH E x sm b) ∨ ((¬ ∃ s : V, E s eSeq ∧ RH E (bCd J) s m) ∧ RH E x sm (eM J)))) ∨ (∃ τ : V,
    E τ sII ∧ OP E (one J) τ p ∧ RH E x (eM J) (one J) ∧ ∀ m : V, E m (om J) → ∀ sm : V, ScS E m sm
    → ((∃ s b : V, E s oSeq ∧ RH E (bCd J) s m ∧ RH E τ s b ∧ RH E x sm b) ∨ ((¬ ∃ s : V, E s oSeq
    ∧ RH E (bCd J) s m) ∧ RH E x sm (eM J))))) (fO (fBX (fc sI) (fA (fOp (fc (eM J)) z0 z1) (fA (fR
    z2 (fc (eM J)) (fc (eM J))) (fU (fI (fM z0 (fc (om J))) (fU (fI (fSc z1 z0) (fO (fX (fX (fA (fM
    z1 (fc eSeq)) (fA (fR (fc (bCd J)) z1 z3) (fA (fR z4 z1 z0) (fR z6 z2 z0)))))) (fA (fN (fBX (fc
    eSeq) (fR (fc (bCd J)) z0 z2))) (fR z4 z0 (fc (eM J)))))))))))) (fBX (fc sII) (fA (fOp (fc (one
    J)) z0 z1) (fA (fR z2 (fc (eM J)) (fc (one J))) (fU (fI (fM z0 (fc (om J))) (fU (fI (fSc z1 z0)
    (fO (fX (fX (fA (fM z1 (fc oSeq)) (fA (fR (fc (bCd J)) z1 z3) (fA (fR z4 z1 z0) (fR z6 z2
    z0)))))) (fA (fN (fBX (fc oSeq) (fR (fc (bCd J)) z0 z2))) (fR z4 z0 (fc (eM J)))))))))))))
  have hmk_code : ∀ (tag dom φ : V), E tag (two J) → Sub E dom (fSq J (two J)) → Fn E φ dom (two J)
    → ∃ x : V, Fn E x (om J) (two J) ∧ aP J x (eM J) = tag ∧ ∀ m : V, E m (om J) → ((∃ s b : V, E s
    dom ∧ RH E (bCd J) s m ∧ RH E φ s b ∧ RH E x (sC J m) b) ∨ ((¬ ∃ s : V, E s dom ∧ RH E (bCd J)
    s m) ∧ RH E x (sC J m) (eM J))) := by
    intro tag dom φ htag hdom hφ
    let x := mR J (om J) (two J) (R := fun n b => (n = eM J ∧ b = tag) ∨ ∃ m : V, E m (om J) ∧ ScS
      E m n ∧ ((∃ s : V, E s dom ∧ RH E (bCd J) s m ∧ RH E φ s b) ∨ ((¬ ∃ s : V, E s dom ∧ RH E
      (bCd J) s m) ∧ b = eM J))) (fO (fA (fQ z0 (fc (eM J))) (fQ z1 (fc tag))) (fBX (fc (om J)) (fA
      (fSc z0 z1) (fO (fBX (fc dom) (fA (fR (fc (bCd J)) z0 z1) (fR (fc φ) z0 z3))) (fA (fN (fBX
      (fc dom) (fR (fc (bCd J)) z0 z1))) (fQ z2 (fc (eM J))))))))
    have hxf : Fn E x (om J) (two J) := fnMk J _
      (fun n hn => by
        rcases om_zero_or_succ J hn with rfl | ⟨m, hm, rfl⟩
        · exact ⟨tag, htag, .inl ⟨rfl, rfl⟩⟩
        · by_cases hex : ∃ s : V, E s dom ∧ RH E (bCd J) s m
          · rcases hex with ⟨s, hs, hsm⟩
            exact ⟨aP J φ s, apMm J hφ hs, .inr ⟨m, hm, mSc J m, .inl ⟨s, hs, hsm, apRl J hφ hs⟩⟩⟩
          · exact ⟨eM J, zero_mem_two J, .inr ⟨m, hm, mSc J m, .inr ⟨hex, rfl⟩⟩⟩)
      (fun n b1 b2 _ _ _ h₁ h₂ => by
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨m₁, hm₁, hs₁, ho1⟩ <;>
          rcases h₂ with ⟨he, rfl⟩ | ⟨m₂, hm2, hs₂, ho2⟩
        · rfl
        · exact exF (sN0 J m₂ ((scI J m₂ _).mp hs₂).symm)
        · exact exF (sN0 J m₁ (((scI J m₁ n).mp hs₁).symm.trans he))
        · have hme := succ_inj J hm₁ hm2 (((scI J m₁ n).mp hs₁).symm.trans ((scI J m₂ n).mp hs₂))
          subst hme
          rcases ho1 with ⟨s₁, hsd1, hc1, hφ₁⟩ | ⟨hn1, rfl⟩ <;>
            rcases ho2 with ⟨s₂, hsd2, hc2, hφ₂⟩ | ⟨hn2, rfl⟩
          · have hse := hbc.1.2 s₁ s₂ m₁ (hdom s₁ hsd1) (hdom s₂ hsd2) hc1 hc2
            subst hse; exact (hφ.2 s₁ hsd1).2 b1 b2 hφ₁ hφ₂
          · exact exF (hn2 ⟨s₁, hsd1, hc1⟩)
          · exact exF (hn1 ⟨s₂, hsd2, hc2⟩)
          · rfl)
    refine ⟨x, hxf, apEq J hxf (zOm J) ((rMk J _ _ _ _ _).mpr ⟨zOm J, htag, .inl ⟨rfl, rfl⟩⟩), fun
      m hm => ?_⟩
    by_cases hex : ∃ s : V, E s dom ∧ RH E (bCd J) s m
    · rcases hex with ⟨s, hsd, hsm⟩
      exact .inl ⟨s, aP J φ s, hsd, hsm, apRl J hφ hsd, (rMk J _ _ _ _ _).mpr ⟨sOm J hm, apMm J hφ
        hsd, .inr ⟨m, hm, mSc J m, .inl ⟨s, hsd, hsm, apRl J hφ hsd⟩⟩⟩⟩
    · exact .inr ⟨hex, (rMk J _ _ _ _ _).mpr ⟨sOm J hm, zero_mem_two J, .inr ⟨m, hm, mSc J m, .inr
        ⟨hex, rfl⟩⟩⟩⟩
  have heSub : Sub E eSeq (fSq J (two J)) := fun s hs => ((mSp J (fSq J (two J)) _ s).mp hs).1
  have hoSub : Sub E oSeq (fSq J (two J)) := fun s hs => ((mSp J (fSq J (two J)) _ s).mp hs).1
  have hθinj : IFn E θ S C := by
    have hfn : Fn E θ S C := fnMk J _
      (fun p hp => by
        rcases (mBu J _ _ p).mp hp with h | h
        · obtain ⟨t, σ, ht, hσ, rfl⟩ := (mCp J _ _ p).mp h
          rw [(mSg J _ t).mp ht]
          obtain ⟨x, hxf, hx0, hxs⟩ := hmk_code (eM J) eSeq σ (zero_mem_two J) heSub ((mFs J _ _
            σ).mp hσ)
          exact ⟨x, (mFs J _ _ x).mpr hxf, .inl ⟨σ, hσ, opIs J _ σ, (rAp J hxf (zOm J)).mpr
            hx0.symm, fun m hm sm hsm => (scI J m sm).mp hsm ▸ hxs m hm⟩⟩
        · obtain ⟨t, τ, ht, hτ, rfl⟩ := (mCp J _ _ p).mp h
          rw [(mSg J _ t).mp ht]
          obtain ⟨x, hxf, hx0, hxs⟩ := hmk_code (one J) oSeq τ (one_mem_two J) hoSub ((mFs J _ _
            τ).mp hτ)
          exact ⟨x, (mFs J _ _ x).mpr hxf, .inr ⟨τ, hτ, opIs J _ τ, (rAp J hxf (zOm J)).mpr
            hx0.symm, fun m hm sm hsm => (scI J m sm).mp hsm ▸ hxs m hm⟩⟩)
      (fun _ x1 x2 _ hx₁ hx2 h₁ h₂ => by
        have hf₁ := (mFs J _ _ x1).mp hx₁; have hf2 := (mFs J _ _ x2).mp hx2
        have hcmp : ∀ {dom φ}, Sub E dom (fSq J (two J)) → Fn E φ dom (two J) → ∀ m, E m (om J) →
          ((∃ s b, E s dom ∧ RH E (bCd J) s m ∧ RH E φ s b ∧ RH E x1 (sC J m) b) ∨ ((¬ ∃ s, E s dom
          ∧ RH E (bCd J) s m) ∧ RH E x1 (sC J m) (eM J))) → ((∃ s b, E s dom ∧ RH E (bCd J) s m ∧
          RH E φ s b ∧ RH E x2 (sC J m) b) ∨ ((¬ ∃ s, E s dom ∧ RH E (bCd J) s m) ∧ RH E x2 (sC J
          m) (eM J))) → aP J x1 (sC J m) = aP J x2 (sC J m) := by
          intro dom φ hdom hφ m hm o1 o2; have hsm := sOm J hm
          rcases o1 with ⟨s₁, b1, hd₁, hc1, hφ₁, hr₁⟩ | ⟨hn1, hr₁⟩ <;>
            rcases o2 with ⟨s₂, b2, hd2, hc2, hφ₂, hr₂⟩ | ⟨hn2, hr₂⟩
          · have hse := hbc.1.2 s₁ s₂ m (hdom s₁ hd₁) (hdom s₂ hd2) hc1 hc2; subst hse
            have hbe := (hφ.2 s₁ hd₁).2 b1 b2 hφ₁ hφ₂; subst hbe
            exact (apEq J hf₁ hsm hr₁).trans (apEq J hf2 hsm hr₂).symm
          · exact exF (hn2 ⟨s₁, hd₁, hc1⟩)
          · exact exF (hn1 ⟨s₂, hd2, hc2⟩)
          · exact (apEq J hf₁ hsm hr₁).trans (apEq J hf2 hsm hr₂).symm
        refine fnX J hf₁ hf2 fun n hn => ?_
        rcases h₁ with ⟨σ₁, hσ₁, hp₁, h01, hs₁⟩ | ⟨τ₁, hτ₁, hp₁, h01, hs₁⟩ <;>
          rcases h₂ with ⟨σ₂, _, hp₂, h0₂, hs₂⟩ | ⟨τ₂, _, hp₂, h0₂, hs₂⟩
        · rcases oPj J (((opIf J _ _ _).mp hp₁).symm.trans
            ((opIf J _ _ _).mp hp₂)) with ⟨_, rfl⟩
          rcases om_zero_or_succ J hn with rfl | ⟨m, hm, rfl⟩
          · exact (apEq J hf₁ (zOm J) h01).trans (apEq J hf2 (zOm J) h0₂).symm
          · exact hcmp heSub ((mFs J _ _ σ₁).mp hσ₁) m hm (hs₁ m hm _ (mSc J m)) (hs₂ m hm _ (mSc J
              m))
        · rcases oPj J (((opIf J _ _ _).mp hp₁).symm.trans
            ((opIf J _ _ _).mp hp₂)) with ⟨he, _⟩
          exact exF (zero_ne_one J he)
        · rcases oPj J (((opIf J _ _ _).mp hp₁).symm.trans
            ((opIf J _ _ _).mp hp₂)) with ⟨he, _⟩
          exact exF (zero_ne_one J he.symm)
        · rcases oPj J (((opIf J _ _ _).mp hp₁).symm.trans
            ((opIf J _ _ _).mp hp₂)) with ⟨_, rfl⟩
          rcases om_zero_or_succ J hn with rfl | ⟨m, hm, rfl⟩
          · exact (apEq J hf₁ (zOm J) h01).trans (apEq J hf2 (zOm J) h0₂).symm
          · exact hcmp hoSub ((mFs J _ _ τ₁).mp hτ₁) m hm (hs₁ m hm _ (mSc J m)) (hs₂ m hm _ (mSc J
              m)))
    refine ⟨hfn, fun p1 p2 x _ _ hr₁ hr₂ => ?_⟩
    rcases (rMk J S C _ p1 x).mp hr₁ with ⟨_, hx, h₁⟩
    have h₂ := ((rMk J S C _ p2 x).mp hr₂).2.2; have hxf := (mFs J _ _ x).mp hx
    rcases h₁ with ⟨σ₁, hσ₁, hp₁, h01, hs₁⟩ | ⟨τ₁, hτ₁, hp₁, h01, hs₁⟩ <;>
      rcases h₂ with ⟨σ₂, hσ₂, hp₂, h0₂, hs₂⟩ | ⟨τ₂, hτ₂, hp₂, h0₂, hs₂⟩
    · rw [(opIf J _ _ p1).mp hp₁, (opIf J _ _ p2).mp hp₂]
      refine congrArg (oP J (eM J)) (fnX J ((mFs J _ _ σ₁).mp hσ₁) ((mFs J _ _ σ₂).mp hσ₂) fun s hs
        => ?_)
      let m := aP J (bCd J) s; have hm : E m (om J) := apMm J hbc.1.1 (heSub s hs)
      have hcr := apRl J hbc.1.1 (heSub s hs)
      rcases hs₁ m hm _ (mSc J m) with ⟨s₁, b1, hd₁, hc1, hφ₁, hxr1⟩ | ⟨hn1, _⟩
      · rcases hs₂ m hm _ (mSc J m) with ⟨s₂, b2, hd2, hc2, hφ₂, hxr2⟩ | ⟨hn2, _⟩
        · have he₁ := hbc.1.2 s₁ s m (heSub s₁ hd₁) (heSub s hs) hc1 hcr; subst he₁
          have he2 := hbc.1.2 s₂ s₁ m (heSub s₂ hd2) (heSub s₁ hs) hc2 hcr; subst he2
          have hbe := (hxf.2 _ (sOm J hm)).2 b1 b2 hxr1 hxr2; subst hbe
          exact (apEq J ((mFs J _ _ σ₁).mp hσ₁) hs hφ₁).trans (apEq J ((mFs J _ _ σ₂).mp hσ₂) hs
            hφ₂).symm
        · exact exF (hn2 ⟨s, hs, hcr⟩)
      · exact exF (hn1 ⟨s, hs, hcr⟩)
    · exact exF (zero_ne_one J ((hxf.2 _ (zOm J)).2 _ _ h01 h0₂))
    · exact exF (zero_ne_one J ((hxf.2 _ (zOm J)).2 _ _ h0₂ h01))
    · rw [(opIf J _ _ p1).mp hp₁, (opIf J _ _ p2).mp hp₂]
      refine congrArg (oP J (one J)) (fnX J ((mFs J _ _ τ₁).mp hτ₁) ((mFs J _ _ τ₂).mp hτ₂) fun s
        hs => ?_)
      let m := aP J (bCd J) s; have hm : E m (om J) := apMm J hbc.1.1 (hoSub s hs)
      have hcr := apRl J hbc.1.1 (hoSub s hs)
      rcases hs₁ m hm _ (mSc J m) with ⟨s₁, b1, hd₁, hc1, hφ₁, hxr1⟩ | ⟨hn1, _⟩
      · rcases hs₂ m hm _ (mSc J m) with ⟨s₂, b2, hd2, hc2, hφ₂, hxr2⟩ | ⟨hn2, _⟩
        · have he₁ := hbc.1.2 s₁ s m (hoSub s₁ hd₁) (hoSub s hs) hc1 hcr; subst he₁
          have he2 := hbc.1.2 s₂ s₁ m (hoSub s₂ hd2) (hoSub s₁ hs) hc2 hcr; subst he2
          have hbe := (hxf.2 _ (sOm J hm)).2 b1 b2 hxr1 hxr2; subst hbe
          exact (apEq J ((mFs J _ _ τ₁).mp hτ₁) hs hφ₁).trans (apEq J ((mFs J _ _ τ₂).mp hτ₂) hs
            hφ₂).symm
        · exact exF (hn2 ⟨s, hs, hcr⟩)
      · exact exF (hn1 ⟨s, hs, hcr⟩)
  obtain ⟨rs0, hwos0⟩ := wo_pullback J hwo hθinj
  have hsmall_wo : ∃ rs : V, SWO E S rs ∧ ∀ p h : V, E p S → ¬ IsSurjFunc E h (iSg J S rs p) C :=
    by
    let Big : V → Prop := fun p => ∃ seg : V, (∀ q : V, E q seg ↔ E q S ∧ RH E rs0 q p) ∧ ∃ h : V,
      E h (fS J (iSg J S rs0 p) C) ∧ IsSurjFunc E h seg C
    let _ := Big
    by_cases hbig : ∃ p : V, E p S ∧ ∃ seg : V, (∀ q : V, E q seg ↔ E q S ∧ RH E rs0 q p) ∧ ∃ h :
      V, Sub E h (cP J S C) ∧ IsSurjFunc E h seg C
    · obtain ⟨p0, hp0, ⟨seg0, hseg0, h₀, _, hsurj0⟩, hmin0⟩ := wo_min J hwos0 (P := fun p => ∃ seg
        : V, (∀ q : V, E q seg ↔ E q S ∧ RH E rs0 q p) ∧ ∃ h : V, Sub E h (cP J S C) ∧ IsSurjFunc E
        h
        seg C) (fX (fA (fU (fE (fM z0 z1) (fA (fM z0 (fc S)) (fR (fc rs0) z0 z2)))) (fX (fA
        (fo_isSub
        z0 (fc (cP J S C))) (fo_isSurj z0 z1 (fc C)))))) hbig
      have hsege : seg0 = iSg J S rs0 p0 := J.1 seg0 _ fun q => (hseg0 q).trans (mIg J S rs0 p0
        q).symm
      subst hsege
      let ψ := mR J S (iSg J S rs0 p0) (R := fun p q => ∃ x : V, RH E θ p x ∧ RH E h₀ q x ∧ ∀ q' :
        V, E q' (iSg J S rs0 p0) → RH E h₀ q' x → q = q' ∨ RH E rs0 q q') (fX (fA (fR (fc θ) z1 z0)
        (fA (fR (fc h₀) z2 z0) (fU (fI (fM z0 (fc (iSg J S rs0 p0))) (fI (fR (fc h₀) z0 z1) (fO (fQ
        z3 z0) (fR (fc rs0) z3 z0))))))))
      have hsub0 : Sub E (iSg J S rs0 p0) S := fun q hq => ((mIg J S rs0 p0 q).mp hq).1
      have hψf : Fn E ψ S (iSg J S rs0 p0) := fnMk J _
        (fun p hp => by
          obtain ⟨q1, hq1, hq1r⟩ := hsurj0.2 (aP J θ p) (apMm J hθinj.1 hp)
          obtain ⟨q, hqs, ⟨hqi, hqr⟩, hqmin⟩ := wo_min J hwos0 (P := fun q => E q (iSg J S rs0 p0)
            ∧ RH E h₀ q (aP J θ p)) (fA (fM z0 (fc (iSg J S rs0 p0))) (fR (fc h₀) z0 (fc (aP J θ
            p)))) ⟨q1, hsub0 q1 hq1, hq1, hq1r⟩
          let _ := hqs
          exact ⟨q, hqi, aP J θ p, apRl J hθinj.1 hp, hqr, fun q' hq' hr' => hqmin q' (hsub0 q'
            hq') ⟨hq', hr'⟩⟩)
        (fun p q1 q2 hp hq1 hq2 ⟨x1, hx₁, hr₁, hm₁⟩ ⟨x2, hx2, hr₂, hm2⟩ => by
          have hxe := (hθinj.1.2 p hp).2 x1 x2 hx₁ hx2; subst hxe
          rcases hm₁ q2 hq2 hr₂ with h | h12
          · exact h
          · rcases hm2 q1 hq1 hr₁ with h | h21
            · exact h.symm
            · exact exF (wo_not_both hwos0 (hsub0 q1 hq1) (hsub0 q2 hq2) h12 h21))
      have hψinj : IFn E ψ S S :=
        ⟨⟨fun pair hpr => by
            obtain ⟨p, q, hp, hq, hop⟩ := hψf.1 pair hpr
            exact ⟨p, q, hp, hsub0 q hq, hop⟩, hψf.2⟩,
          fun p1 p2 q hp₁ hp₂ hr₁ hr₂ => by
            rcases (rMk J _ _ _ p1 q).mp hr₁ with ⟨_, hq, x1, hx₁, hh1, _⟩
            rcases (rMk J _ _ _ p2 q).mp hr₂ with ⟨_, _, x2, hx2, hh2, _⟩
            have hxe := (hsurj0.1.2 q hq).2 x1 x2 hh1 hh2; subst hxe
            exact hθinj.2 p1 p2 x1 hp₁ hp₂ hx₁ hx2⟩
      let rs := mR J S S (R := fun p1 p2 => ∃ q1 q2 : V, RH E ψ p1 q1 ∧ RH E ψ p2 q2 ∧ RH E rs0 q1
        q2) (fX (fX (fA (fR (fc ψ) z2 z1) (fA (fR (fc ψ) z3 z0) (fR (fc rs0) z1 z0)))))
      have hrs : ∀ p1 p2, E p1 S → E p2 S → (RH E rs p1 p2 ↔ RH E rs0 (aP J ψ p1) (aP J ψ p2)) :=
        by
        intro p1 p2 hp₁ hp₂
        refine (rMk J S S _ p1 p2).trans ⟨fun ⟨_, _, q1, q2, h₁, h₂, hlt⟩ => ?_, fun hlt => ⟨hp₁,
          hp₂, _, _, apRl J hψinj.1 hp₁, apRl J hψinj.1 hp₂, hlt⟩⟩
        rwa [apEq J hψinj.1 hp₁ h₁, apEq J hψinj.1 hp₂ h₂]
      have hwors : SWO E S rs := by
        refine ⟨fun pr hpr => by
            obtain ⟨a, b, ha, hb, rfl, _⟩ := (mMk J S S _ pr).mp hpr
            exact ⟨a, b, ha, hb, opIs J a b⟩,
          fun a ha h => hwos0.2.1 _ (apMm J hψinj.1 ha) ((hrs a a ha ha).mp h),
          fun a b c ha hb hc h₁ h₂ => (hrs a c ha hc).mpr (hwos0.2.2.1 _ _ _ (apMm J hψinj.1 ha)
            (apMm J hψinj.1 hb) (apMm J hψinj.1 hc) ((hrs a b ha hb).mp h₁) ((hrs b c hb hc).mp
            h₂)),
          fun a b ha hb => ?_, fun u hu ⟨a0, ha₀⟩ => ?_⟩
        · rcases hwos0.2.2.2.1 _ _ (apMm J hψinj.1 ha) (apMm J hψinj.1 hb) with h | h | h
          · exact .inl ((hrs a b ha hb).mpr h)
          · exact .inr (.inl ((ijI J hψinj.1).mp hψinj a b ha hb h))
          · exact .inr (.inr ((hrs b a hb ha).mpr h))
        · obtain ⟨qm, _, ⟨m, hmu, hmr⟩, hmin⟩ := wo_min J hwos0 (P := fun q => ∃ a : V, E a u ∧ RH
            E ψ a q) (fBX (fc u) (fR (fc ψ) z0 z1)) ⟨aP J ψ a0, apMm J hψinj.1 (hu a0 ha₀), a0, ha₀,
            apRl J hψinj.1 (hu a0 ha₀)⟩
          have hme := apEq J hψinj.1 (hu m hmu) hmr
          refine ⟨m, hmu, fun a hau => ?_⟩
          rcases hmin (aP J ψ a) (apMm J hψinj.1 (hu a hau))
            ⟨a, hau, apRl J hψinj.1 (hu a hau)⟩ with he | hlt
          · exact .inl ((ijI J hψinj.1).mp hψinj m a (hu m hmu) (hu a hau) (hme.trans he))
          · exact .inr ((hrs m a (hu m hmu) (hu a hau)).mpr (hme.symm ▸ hlt))
      refine ⟨rs, hwors, fun p h hp hh => ?_⟩
      let q := aP J ψ p; have hqi : E q (iSg J S rs0 p0) := apMm J hψf hp
      rcases (mIg J S rs0 p0 q).mp hqi with ⟨hqS, hqp0⟩
      let x0 : V := mR J (om J) (two J) (R := fun _ b => b = eM J) (fQ z1 (fc (eM J)))
      have hx₀ : E x0 C := (mFs J _ _ x0).mpr (fnMk J _ (fun _ _ => ⟨eM J, zero_mem_two J, rfl⟩)
        (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm))
      let h' := mR J (iSg J S rs0 q) C (R := fun q' x => (∃ p' : V, E p' (iSg J S rs p) ∧ RH E ψ p'
        q' ∧ RH E h p' x) ∨ ((¬ ∃ p' : V, E p' (iSg J S rs p) ∧ RH E ψ p' q') ∧ x = x0)) (fO (fBX
        (fc (iSg J S rs p)) (fA (fR (fc ψ) z0 z1) (fR (fc h) z0 z2))) (fA (fN (fBX (fc (iSg J S rs
        p)) (fR (fc ψ) z0 z1))) (fQ z1 (fc x0))))
      have hh'f : Fn E h' (iSg J S rs0 q) C := fnMk J _
        (fun q' _ => by
          by_cases hex : ∃ p' : V, E p' (iSg J S rs p) ∧ RH E ψ p' q'
          · rcases hex with ⟨p', hp', hpr⟩
            exact ⟨aP J h p', apMm J hh.1 hp', .inl ⟨p', hp', hpr, apRl J hh.1 hp'⟩⟩
          · exact ⟨x0, hx₀, .inr ⟨hex, rfl⟩⟩)
        (fun q' x1 x2 _ _ _ o1 o2 => by
          rcases o1 with ⟨p1, hp₁, hr₁, hh1⟩ | ⟨hn1, rfl⟩ <;>
            rcases o2 with ⟨p2, hp₂, hr₂, hh2⟩ | ⟨hn2, rfl⟩
          · have hpe := hψinj.2 p1 p2 q' ((mIg J S rs p p1).mp hp₁).1 ((mIg J S rs p p2).mp hp₂).1
              hr₁ hr₂
            subst hpe; exact (hh.1.2 p1 hp₁).2 x1 x2 hh1 hh2
          · exact exF (hn2 ⟨p1, hp₁, hr₁⟩)
          · exact exF (hn1 ⟨p2, hp₂, hr₂⟩)
          · rfl)
      have hh's : IsSurjFunc E h' (iSg J S rs0 q) C := ⟨hh'f, fun x hx => by
        obtain ⟨p', hp', hpx⟩ := hh.2 x hx
        rcases (mIg J S rs p p').mp hp' with ⟨hp'S, hp'p⟩
        have hq'i : E (aP J ψ p') (iSg J S rs0 q) := (mIg J S rs0 q _).mpr ⟨apMm J hψinj.1 hp'S,
          (hrs p' p hp'S hp).mp hp'p⟩
        exact ⟨aP J ψ p', hq'i, (rMk J _ _ _ _ x).mpr ⟨hq'i, hx, .inl ⟨p', hp', apRl J hψinj.1
          hp'S, hpx⟩⟩⟩⟩
      have hh'sub : Sub E h' (cP J S C) := fun pr hpr => by
        obtain ⟨q', x, hq', hx, hop⟩ := hh'f.1 pr hpr
        exact (mCp J S C pr).mpr ⟨q', x, ((mIg J S rs0 q q').mp hq').1, hx, (opIf J q' x pr).mp
          hop⟩
      rcases hmin0 q hqS ⟨iSg J S rs0 q, mIg J S rs0 q, h', hh'sub, hh's⟩ with
        he | hp0q
      · exact hwos0.2.1 p0 hp0 (he ▸ hqp0)
      · exact wo_not_both hwos0 hp0 hqS hp0q hqp0
    · refine ⟨rs0, hwos0, fun p h hp hh => hbig ⟨p, hp, iSg J S rs0 p, mIg J S rs0 p, h, fun pr hpr
      => ?_, hh⟩⟩
      obtain ⟨q, x, hq, hx, hop⟩ := hh.1.1 pr hpr
      exact (mCp J S C pr).mpr ⟨q, x, ((mIg J S rs0 p q).mp hq).1, hx, (opIf J q x pr).mp hop⟩
  obtain ⟨rs, hwos, hnosurj⟩ := hsmall_wo
  let Consist : V → V → Prop := fun p x => E x C ∧ ((∃ σ : V, E σ sI ∧ OP E (eM J) σ p ∧ ∀ n s b :
    V, EvO E (om J) n → Rst E x n s → RH E σ s b → RH E x n b) ∨ (∃ τ : V, E τ sII ∧ OP E (one J) τ
    p ∧ ∀ n s b : V, E n (om J) → ¬ EvO E (om J) n → Rst E x n s → RH E τ s b → RH E x n b))
  have hConDef : FOD E 2 (fun zs => Consist (zs 0) (zs 1)) := fA (fM z1 (fc C)) (fO (fBX (fc sI)
    (fA (fOp (fc (eM J)) z0 z1) (fU (fU (fU (fI (fEv (fc (om J)) z2) (fI (fRs z5 z2 z1) (fI (fR z3
    z1 z0) (fR z5 z2 z0))))))))) (fBX (fc sII) (fA (fOp (fc (one J)) z0 z1) (fU (fU (fU (fI (fM z2
    (fc (om J))) (fI (fN (fEv (fc (om J)) z2)) (fI (fRs z5 z2 z1) (fI (fR z3 z1 z0) (fR z5 z2
    z0)))))))))))
  let AvC : V → V → V → Prop := fun p g x => Consist p x ∧ ∀ q : V, E q S → RH E rs q p → ¬ RH E g
    q x
  have hAvDef : FOD E 3 (fun zs => AvC (zs 0) (zs 1) (zs 2)) := fA (fS2 hConDef z0 z2) (fU (fI (fM
    z0 (fc S)) (fI (fR (fc rs) z0 z1) (fN (fR z2 z0 z3)))))
  have hAv_nonempty : ∀ p g, E p S → Fn E g (iSg J S rs p) C → ∃ x : V, E x C ∧ AvC p g x := by
    intro p g hp hg; apply byC; intro hno
    rcases (mBu J _ _ p).mp hp with h | h
    · obtain ⟨t, σ, ht, hσ, rfl⟩ := (mCp J _ _ p).mp h
      have hte := (mSg J _ t).mp ht; subst hte; have hσf := (mFs J _ _ σ).mp hσ
      let cplay := mR J (iSg J S rs (oP J (eM J) σ)) C (R := fun q y => ∃ x : V, RH E g q x ∧ ∀ k d
        m b : V, E k (om J) → BH E (adG J) k k d → ScS E d m → RH E x m b → RH E y k b) (fX (fA (fR
        (fc g) z1 z0) (fU (fU (fU (fU (fI (fM z3 (fc (om J))) (fI (fAd J z3 z3 z2) (fI (fSc z2 z1)
        (fI (fR z4 z1 z0) (fR z6 z3 z0)))))))))))
      have hcf : Fn E cplay (iSg J S rs (oP J (eM J) σ)) C := fnMk J _
        (fun q hq => by
          have hxf := (mFs J _ _ _).mp (apMm J hg hq)
          let y := mR J (om J) (two J) (R := fun k b => ∃ d m : V, BH E (adG J) k k d ∧ ScS E d m ∧
            RH E (aP J g q) m b) (fX (fX (fA (fAd J z2 z2 z1) (fA (fSc z1 z0) (fR (fc (aP J g q))
            z0 z3)))))
          have hyf : Fn E y (om J) (two J) := fnMk J _ (fun k hk => ⟨aP J (aP J g q) (dbl1 J k),
            apMm J hxf (d1O J hk), dbl J k, dbl1 J k, (bAd J hk hk _).mpr rfl, mSc J _, apRl J hxf
            (d1O J hk)⟩)
            (fun k b1 b2 hk _ _ ⟨d₁, m₁, hd₁, hs₁, hr₁⟩ ⟨d2, m₂, hd2, hs₂, hr₂⟩ => by
              rw [(scI J d₁ m₁).mp hs₁, (bAd J hk hk d₁).mp hd₁] at hr₁
              rw [(scI J d2 m₂).mp hs₂, (bAd J hk hk d2).mp hd2] at hr₂
              exact (hxf.2 _ (d1O J hk)).2 b1 b2 hr₁ hr₂)
          refine ⟨y, (mFs J _ _ y).mpr hyf, aP J g q, apRl J hg hq, fun k d m b hk hd hs hr => ?_⟩
          exact (rMk J _ _ _ k b).mpr ⟨hk, by
            rw [(scI J d m).mp hs, (bAd J hk hk d).mp hd] at hr
            exact apEq J hxf (d1O J hk) hr ▸ apMm J hxf (d1O J hk),
            d, m, hd, hs, hr⟩)
        (fun q y1 y2 hq hy1 hy2 ⟨x1, hg1, h₁⟩ ⟨x2, hg2, h₂⟩ => by
          have hxe := (hg.2 q hq).2 x1 x2 hg1 hg2; subst hxe
          have hxf := (mFs J _ _ x1).mp (apEq J hg hq hg1 ▸ apMm J hg hq)
          have hf₁ := (mFs J _ _ y1).mp hy1; have hf2 := (mFs J _ _ y2).mp hy2
          refine fnX J hf₁ hf2 fun k hk => ?_
          have hr := apRl J hxf (d1O J hk)
          have r1 := h₁ k _ _ _ hk ((bAd J hk hk _).mpr rfl) (mSc J _) hr
          have r2 := h₂ k _ _ _ hk ((bAd J hk hk _).mpr rfl) (mSc J _) hr
          exact (apEq J hf₁ hk r1).trans (apEq J hf2 hk r2).symm)
      refine hnosurj _ cplay hp ⟨hcf, fun y hy => ?_⟩
      have hyf := (mFs J _ _ y).mp hy; obtain ⟨x, hxf, hfol, hodd⟩ := plI J hσf hyf
      have hxc : E x C := (mFs J _ _ x).mpr hxf
      have hcon : Consist (oP J (eM J) σ) x :=
        ⟨hxc, .inl ⟨σ, hσ, opIs J _ σ, fun n s b hn hs hsb => by
          rw [(isRestriction_iff J x n s).mp hs] at hsb
          rw [rAp J hxf hn.1, hfol n hn, apEq J hσf (resFunc_mem_evenSeq J hxf hn) hsb]⟩⟩
      obtain ⟨q, hqS, hqp, hgx⟩ : ∃ q, E q S ∧ RH E rs q (oP J (eM J) σ) ∧ RH E g q x := byC fun hn
        => hno ⟨x, hxc, hcon, fun q hqS hqp hgx => hn ⟨q, hqS, hqp, hgx⟩⟩
      have hqi : E q (iSg J S rs (oP J (eM J) σ)) := (mIg J S rs _ q).mpr ⟨hqS, hqp⟩
      refine ⟨q, hqi, (rMk J _ C _ q y).mpr ⟨hqi, hy, x, hgx, fun k d m b hk hd hs hxr => ?_⟩⟩
      rw [(scI J d m).mp hs, (bAd J hk hk d).mp hd] at hxr
      rw [rAp J hyf hk, ← hodd k hk, apEq J hxf (d1O J hk) hxr]
    · obtain ⟨t, τ, ht, hτ, rfl⟩ := (mCp J _ _ p).mp h
      have hte := (mSg J _ t).mp ht; subst hte; have hτf := (mFs J _ _ τ).mp hτ
      let cplay := mR J (iSg J S rs (oP J (one J) τ)) C (R := fun q y => ∃ x : V, RH E g q x ∧ ∀ k
        m b : V, E k (om J) → BH E (adG J) k k m → RH E x m b → RH E y k b) (fX (fA (fR (fc g) z1
        z0) (fU (fU (fU (fI (fM z2 (fc (om J))) (fI (fAd J z2 z2 z1) (fI (fR z3 z1 z0) (fR z5 z2
        z0)))))))))
      have hcf : Fn E cplay (iSg J S rs (oP J (one J) τ)) C := fnMk J _
        (fun q hq => by
          have hxf := (mFs J _ _ _).mp (apMm J hg hq)
          let y := mR J (om J) (two J) (R := fun k b => ∃ m : V, BH E (adG J) k k m ∧ RH E (aP J g
            q) m b) (fX (fA (fAd J z1 z1 z0) (fR (fc (aP J g q)) z0 z2)))
          have hyf : Fn E y (om J) (two J) := fnMk J _ (fun k hk => ⟨aP J (aP J g q) (dbl J k),
            apMm J hxf (dbO J hk), dbl J k, (bAd J hk hk _).mpr rfl, apRl J hxf (dbO J hk)⟩)
            (fun k b1 b2 hk _ _ ⟨m₁, hd₁, hr₁⟩ ⟨m₂, hd2, hr₂⟩ => by
              rw [(bAd J hk hk m₁).mp hd₁] at hr₁; rw [(bAd J hk hk m₂).mp hd2] at hr₂
              exact (hxf.2 _ (dbO J hk)).2 b1 b2 hr₁ hr₂)
          exact ⟨y, (mFs J _ _ y).mpr hyf, aP J g q, apRl J hg hq,
            fun k m b hk hd hr => (rMk J _ _ _ k b).mpr ⟨hk, by
              rw [(bAd J hk hk m).mp hd] at hr
              exact apEq J hxf (dbO J hk) hr ▸ apMm J hxf (dbO J hk),
              m, hd, hr⟩⟩)
        (fun q y1 y2 hq hy1 hy2 ⟨x1, hg1, h₁⟩ ⟨x2, hg2, h₂⟩ => by
          have hxe := (hg.2 q hq).2 x1 x2 hg1 hg2; subst hxe
          have hxf := (mFs J _ _ x1).mp (apEq J hg hq hg1 ▸ apMm J hg hq)
          have hf₁ := (mFs J _ _ y1).mp hy1; have hf2 := (mFs J _ _ y2).mp hy2
          refine fnX J hf₁ hf2 fun k hk => ?_
          have hr := apRl J hxf (dbO J hk); have r1 := h₁ k _ _ hk ((bAd J hk hk _).mpr rfl) hr
          have r2 := h₂ k _ _ hk ((bAd J hk hk _).mpr rfl) hr
          exact (apEq J hf₁ hk r1).trans (apEq J hf2 hk r2).symm)
      refine hnosurj _ cplay hp ⟨hcf, fun y hy => ?_⟩
      have hyf := (mFs J _ _ y).mp hy; obtain ⟨x, hxf, hfol, hev⟩ := pl2 J hτf hyf
      have hxc : E x C := (mFs J _ _ x).mpr hxf
      have hcon : Consist (oP J (one J) τ) x :=
        ⟨hxc, .inr ⟨τ, hτ, opIs J _ τ, fun n s b hn ho hs hτb => by
          rw [(isRestriction_iff J x n s).mp hs] at hτb
          rw [rAp J hxf hn, hfol n hn ho, apEq J hτf (resFunc_mem_oddSeq J hxf hn ho) hτb]⟩⟩
      obtain ⟨q, hqS, hqp, hgx⟩ : ∃ q, E q S ∧ RH E rs q (oP J (one J) τ) ∧ RH E g q x := byC fun
        hn => hno ⟨x, hxc, hcon, fun q hqS hqp hgx => hn ⟨q, hqS, hqp, hgx⟩⟩
      have hqi : E q (iSg J S rs (oP J (one J) τ)) := (mIg J S rs _ q).mpr ⟨hqS, hqp⟩
      refine ⟨q, hqi, (rMk J _ C _ q y).mpr ⟨hqi, hy, x, hgx, fun k m b hk hd hxr => ?_⟩⟩
      rw [(bAd J hk hk m).mp hd] at hxr; rw [rAp J hyf hk, ← hev k hk, apEq J hxf (dbO J hk) hxr]
  obtain ⟨diag, hdiag, hds⟩ := wfR J hwos C (Step := fun p g x => AvC p g x ∧ ∀ x' : V, AvC p g x'
    → x = x' ∨ RH E rc x x') (fA hAvDef (fU (fI (fS3 hAvDef z1 z2 z0) (fO (fQ z3 z0) (fR (fc rc) z3
    z0)))))
    (fun p g hp hg => by
      obtain ⟨xm, hxm, hav, hmin⟩ := wo_min J hwo (fS3 hAvDef (fc p) (fc g) z0) (hAv_nonempty p g
        hp hg)
      exact ⟨xm, hxm, hav, fun x' hx' => hmin x' hx'.1.1 hx'⟩)
    (fun _ _ x1 x2 _ _ hx₁ hx2 ⟨ha1, hm₁⟩ ⟨ha2, hm2⟩ => by
      rcases hm₁ x2 ha2 with h | h12
      · exact h
      · rcases hm2 x1 ha1 with h | h21
        · exact h.symm
        · exact exF (wo_not_both hwo hx₁ hx2 h12 h21))
  have hdiag_inj : ∀ p1 p2, E p1 S → E p2 S → aP J diag p1 = aP J diag p2 → p1 = p2 := by
    intro p1 p2 hp₁ hp₂ heq
    rcases hwos.2.2.2.1 p1 p2 hp₁ hp₂ with h | h | h
    · have hnot := (hds p2 hp₂).1.2 p1 hp₁ h
      have hpi : E p1 (iSg J S rs p2) := (mIg J S rs p2 p1).mpr ⟨hp₁, h⟩
      exact exF (hnot ((rel_resFunc J diag _ p1 _).mpr ⟨hpi, heq ▸ apRl J hdiag hp₁⟩))
    · exact h
    · have hnot := (hds p1 hp₁).1.2 p2 hp₂ h
      have hpi : E p2 (iSg J S rs p1) := (mIg J S rs p1 p2).mpr ⟨hp₂, h⟩
      exact exF (hnot ((rel_resFunc J diag _ p2 _).mpr ⟨hpi, heq.symm ▸ apRl J hdiag hp₂⟩))
  let pay := sS J C (P := fun x => ∃ τ : V, E τ sII ∧ ∃ p : V, OP E (one J) τ p ∧ RH E diag p x)
    (fBX (fc sII) (fX (fA (fOp (fc (one J)) z1 z0) (fR (fc diag) z0 z2))))
  rcases adE J had (fun x hx => ((mSp J C _ x).mp hx).1) with
    ⟨σ, hσ, hwI⟩ | ⟨τ, hτ, hwII⟩
  · let p := oP J (eM J) σ
    have hp : E p S := (mBu J _ _ p).mpr (.inl ((opCp J).mpr ⟨(mSg J _ _).mpr rfl, (mFs J _ _
      σ).mpr hσ⟩))
    let x := aP J diag p
    rcases (hds p hp).1.1 with ⟨hxc, ⟨σ', _, hp', hfol⟩ | ⟨_, _, hp', _⟩⟩
    · rcases oPj J ((opIf J _ _ p).mp hp') with ⟨_, rfl⟩
      have hxf := (mFs J _ _ x).mp hxc
      have hxp := hwI x hxf fun n hn => apEq J hxf hn.1 (hfol n _ _ hn (isRestriction_resFunc J x
        n) (apRl J hσ (resFunc_mem_evenSeq J hxf hn)))
      have hxpay : E x pay := hxp
      rcases ((mSp J C _ x).mp hxpay).2 with ⟨τ, hτ, p2, hp₂, hdp2⟩
      rw [(opIf J _ _ p2).mp hp₂] at hdp2
      have hp2S : E (oP J (one J) τ) S := (mBu J _ _ _).mpr (.inr ((opCp J).mpr ⟨(mSg J _ _).mpr
        rfl, hτ⟩))
      have hpe := hdiag_inj p _ hp hp2S (apEq J hdiag hp2S hdp2).symm
      exact zero_ne_one J (oPj J hpe).1
    · exact zero_ne_one J (oPj J ((opIf J _ _ p).mp hp')).1
  · let p := oP J (one J) τ
    have hp : E p S := (mBu J _ _ p).mpr (.inr ((opCp J).mpr ⟨(mSg J _ _).mpr rfl, (mFs J _ _
      τ).mpr hτ⟩))
    let x := aP J diag p
    rcases (hds p hp).1.1 with ⟨hxc, ⟨_, _, hp', _⟩ | ⟨τ', _, hp', hfol⟩⟩
    · exact zero_ne_one J (oPj J ((opIf J _ _ p).mp hp')).1.symm
    · rcases oPj J ((opIf J _ _ p).mp hp') with ⟨_, rfl⟩
      have hxf := (mFs J _ _ x).mp hxc
      have hxp : E x pay := (mSp J C _ x).mpr ⟨hxc, τ, (mFs J _ _ τ).mpr hτ, p, opIs J _ τ, apRl J
        hdiag hp⟩
      exact hwII x hxf (fun n hn ho => apEq J hxf hn (hfol n _ _ hn ho (isRestriction_resFunc J x
        n) (apRl J hτ (resFunc_mem_oddSeq J hxf hn ho)))) hxp
private noncomputable def rwD (J : ZM E) (r : V) : V := sS J (om J) (P := fun i => RH E r i i) (fR
  (fc r) z0 z0)
private lemma mRD (J : ZM E) (r i : V) : E i (rwD J r) ↔ E i (om J) ∧ RH E r i i := mSp J (om J) _
  i
private noncomputable def rwL (J : ZM E) (r : V) : V := mR J (rwD J r) (rwD J r) (R := fun i j =>
  RH E r i j ∧ i ≠ j) (fA (fR (fc r) z0 z1) (fNe z0 z1))
private lemma rel_rwoLt (J : ZM E) (r i j : V) : RH E (rwL J r) i j ↔ E i (rwD J r) ∧ E j (rwD J r)
  ∧ RH E r i j ∧ i ≠ j := rMk J (rwD J r) (rwD J r) _ i j
private def IsReflWO (J : ZM E) (r : V) : Prop := Sub E r (cP J (om J) (om J)) ∧ ∃ d s : V, (∀ i :
  V, E i d ↔ E i (om J) ∧ RH E r i i) ∧ (∀ p : V, E p s ↔ ∃ i j : V, E i d ∧ E j d ∧ OP E i j p ∧
  RH E r i j ∧ i ≠ j) ∧ (∀ i j : V, RH E r i j → E i d ∧ E j d) ∧ SWO E d s
private lemma fRW (J : ZM E) {k : ℕ} {r : (Fin k → V) → V} (hr : FOT k r) : FOD E k (fun xs =>
  IsReflWO J (r xs)) := fA (fo_isSub hr (fc (cP J (om J) (om J)))) (fX (fX (fA (fU (fE (fM z0 z2)
  (fA (fM z0 (fc (om J))) (fR hr.wk.wk.wk z0 z0)))) (fA (fU (fE (fM z0 z1) (fX (fX (fA (fM z1 z4)
  (fA (fM z0 z4) (fA (fOp z1 z0 z2) (fA (fR hr.wk.wk.wk.wk.wk z1 z0) (fNe z1 z0))))))))) (fA (fU
  (fU (fI (fR hr.wk.wk.wk.wk z1 z0) (fA (fM z1 z3) (fM z0 z3))))) (fWO z1 z0))))))
private noncomputable def rwS (J : ZM E) : V := sS J (pS J (cP J (om J) (om J))) (P := fun r =>
  IsReflWO J r) (fRW J z0)
private lemma mRS (J : ZM E) (r : V) : E r (rwS J) ↔ Sub E r (cP J (om J) (om J)) ∧ (∀ i j : V, RH
  E r i j → E i (rwD J r) ∧ E j (rwD J r)) ∧ SWO E (rwD J r) (rwL J r) := by
  refine (mSp J (pS J (cP J (om J) (om J))) _ r).trans ⟨fun ⟨_, hsub, d, s, hd, hs, hdom, hwo⟩ =>
    ?_, fun ⟨hsub, hdom, hwo⟩ => ?_⟩
  · have hde : d = rwD J r := J.1 d _ fun i => (hd i).trans (mRD J r i).symm
    subst hde
    have hse : s = rwL J r := J.1 s _ fun p => (hs p).trans ((mMk J _ _ _ p).trans ⟨fun ⟨i, j, hi,
      hj, hp, hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j p).mpr hp, hr, hne⟩, fun ⟨i, j, hi, hj, hp,
      hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j p).mp hp, hr, hne⟩⟩).symm
    subst hse; exact ⟨hsub, hdom, hwo⟩
  · refine ⟨(mPs J _ r).mpr hsub, hsub, rwD J r, rwL J r, mRD J r, fun p => (mMk J _ _ _ p).trans
      ⟨fun ⟨i, j, hi, hj, hp, hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j p).mpr hp, hr, hne⟩, fun ⟨i, j,
      hi, hj, hp, hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j p).mp hp, hr, hne⟩⟩, hdom, hwo⟩
private lemma reflWO_of_countable_wo (J : ZM E) {w rw : V} (hwo : SWO E w rw) (hc : Cnt E w) : ∃ r
  : V, E r (rwS J) ∧ OIs E (rwD J r) (rwL J r) w rw := by
  obtain ⟨f, hf⟩ := ijC J hc
  let r := mR J (om J) (om J) (R := fun i j => ∃ x : V, E x w ∧ ∃ y : V, E y w ∧ RH E f x i ∧ RH E
    f y j ∧ (x = y ∨ RH E rw x y)) (fBX (fc w) (fBX (fc w) (fA (fR (fc f) z1 z2) (fA (fR (fc f) z0
    z3) (fO (fQ z1 z0) (fR (fc rw) z1 z0))))))
  have hsub : Sub E r (cP J (om J) (om J)) := fun p hp => by
    obtain ⟨i, j, hi, hj, rfl, _⟩ := (mMk J _ _ _ p).mp hp; exact (opCp J).mpr ⟨hi, hj⟩
  have hdom_eq : rwD J r = rgS J f w (om J) := by
    refine J.1 _ _ fun i => ?_
    rw [mRD J, mRg J hf.1]
    refine ⟨fun ⟨_, hr⟩ => ?_, fun ⟨x, hx, hfx⟩ => ?_⟩
    · rcases ((rMk J _ _ _ i i).mp hr).2.2 with ⟨x, hx, _, _, hfx, _, _⟩
      exact ⟨x, hx, apEq J hf.1 hx hfx⟩
    · have hi : E i (om J) := hfx ▸ apMm J hf.1 hx
      exact ⟨hi, (rMk J _ _ _ i i).mpr ⟨hi, hi, x, hx, x, hx, hfx ▸ apRl J hf.1 hx, hfx ▸ apRl J
        hf.1 hx, .inl rfl⟩⟩
  have hbij : BFn E f w (rwD J r) := hdom_eq.symm ▸ bjR J hf
  have hord : ∀ x y, E x w → E y w → (RH E rw x y ↔ RH E (rwL J r) (aP J f x) (aP J f y)) := by
    intro x y hx hy; have hfx : E (aP J f x) (rwD J r) := apMm J hbij.1.1 hx
    have hfy : E (aP J f y) (rwD J r) := apMm J hbij.1.1 hy; rw [rel_rwoLt J]
    refine ⟨fun h => ⟨hfx, hfy, (rMk J _ _ _ _ _).mpr ⟨apMm J hf.1 hx, apMm J hf.1 hy, x, hx, y,
      hy, apRl J hf.1 hx, apRl J hf.1 hy, .inr h⟩, fun heq => hwo.2.1 x hx (((ijI J hf.1).mp hf x y
      hx hy heq) ▸ h)⟩, fun ⟨_, _, hr, hne⟩ => ?_⟩
    rcases ((rMk J _ _ _ _ _).mp hr).2.2 with ⟨x', hx', y', hy', hfx', hfy', hxy⟩
    have hxe := hf.2 x' x _ hx' hx hfx' (apRl J hf.1 hx); subst hxe
    have hye := hf.2 y' y _ hy' hy hfy' (apRl J hf.1 hy); subst hye
    exact hxy.resolve_left fun he => hne (congrArg (aP J f) he)
  have hiso : OIs E (rwD J r) (rwL J r) w rw := oiS J ((oiI J w rw _ _).mpr ⟨f, hbij, hord⟩)
  obtain ⟨g, hgbij, hgord⟩ := (oiI J (rwD J r) (rwL J r) w rw).mp hiso
  have hwo_r : SWO E (rwD J r) (rwL J r) := by
    refine ⟨fun p hp => by
        obtain ⟨i, j, hi, hj, rfl, _⟩ := (mMk J _ _ _ p).mp hp
        exact ⟨i, j, hi, hj, opIs J i j⟩,
      fun i hi h => hwo.2.1 _ (apMm J hgbij.1.1 hi) ((hgord i i hi hi).mp h),
      fun i j k hi hj hk h₁ h₂ => (hgord i k hi hk).mpr (hwo.2.2.1 _ _ _ (apMm J hgbij.1.1 hi)
        (apMm J hgbij.1.1 hj) (apMm J hgbij.1.1 hk) ((hgord i j hi hj).mp h₁) ((hgord j k hj hk).mp
        h₂)),
      fun i j hi hj => ?_, fun s hs ⟨i0, hi0⟩ => ?_⟩
    · rcases hwo.2.2.2.1 _ _ (apMm J hgbij.1.1 hi) (apMm J hgbij.1.1 hj) with h | h | h
      · exact .inl ((hgord i j hi hj).mpr h)
      · exact .inr (.inl ((ijI J hgbij.1.1).mp hgbij.1 i j hi hj h))
      · exact .inr (.inr ((hgord j i hj hi).mpr h))
    · obtain ⟨ym, _, ⟨m, hms, hmr⟩, hmin⟩ := wo_min J hwo (P := fun y => ∃ i : V, E i s ∧ RH E g i
        y) (fBX (fc s) (fR (fc g) z0 z1)) ⟨aP J g i0, apMm J hgbij.1.1 (hs i0 hi0), i0, hi0, apRl J
        hgbij.1.1 (hs i0 hi0)⟩
      have hme := apEq J hgbij.1.1 (hs m hms) hmr
      refine ⟨m, hms, fun i his => ?_⟩
      rcases hmin (aP J g i) (apMm J hgbij.1.1 (hs i his))
        ⟨i, his, apRl J hgbij.1.1 (hs i his)⟩ with he | hlt
      · exact .inl ((ijI J hgbij.1.1).mp hgbij.1 m i (hs m hms) (hs i his) (hme.trans he))
      · exact .inr ((hgord m i (hs m hms) (hs i his)).mpr (hme.symm ▸ hlt))
  have hrm : E r (rwS J) := (mRS J r).mpr ⟨hsub, fun i j hr => by
    rcases ((rMk J _ _ _ i j).mp hr).2.2 with ⟨x, hx, y, hy, hfx, hfy, _⟩
    rw [hdom_eq, mRg J hf.1, mRg J hf.1]
    exact ⟨⟨x, hx, apEq J hf.1 hx hfx⟩, ⟨y, hy, apEq J hf.1 hy hfy⟩⟩, hwo_r⟩
  exact ⟨r, hrm, hiso⟩
private def RwoIso (J : ZM E) (r1 r2 : V) : Prop := ∃ d₁ s₁ d2 s₂ : V, (∀ i : V, E i d₁ ↔ E i (om
  J) ∧ RH E r1 i i) ∧ (∀ p : V, E p s₁ ↔ ∃ i j : V, E i d₁ ∧ E j d₁ ∧ OP E i j p ∧ RH E r1 i j ∧ i
  ≠ j) ∧ (∀ i : V, E i d2 ↔ E i (om J) ∧ RH E r2 i i) ∧ (∀ p : V, E p s₂ ↔ ∃ i j : V, E i d2 ∧ E j
  d2 ∧ OP E i j p ∧ RH E r2 i j ∧ i ≠ j) ∧ OIs E d₁ s₁ d2 s₂
private lemma fRD (J : ZM E) {k : ℕ} {r d : (Fin k → V) → V} (hr : FOT k r) (hd : FOT k d) : FOD E
  k (fun xs => ∀ i : V, E i (d xs) ↔ E i (om J) ∧ RH E (r xs) i i) := fU (fE (fM z0 hd.wk) (fA (fM
  z0 (fc (om J))) (fR hr.wk z0 z0)))
private lemma fRL {k : ℕ} {r d s : (Fin k → V) → V} (hr : FOT k r) (hd : FOT k d) (hs : FOT k s) :
  FOD E k (fun xs => ∀ p : V, E p (s xs) ↔ ∃ i j : V, E i (d xs) ∧ E j (d xs) ∧ OP E i j p ∧ RH E
  (r xs) i j ∧ i ≠ j) := fU (fE (fM z0 hs.wk) (fX (fX (fA (fM z1 hd.wk.wk.wk) (fA (fM z0
  hd.wk.wk.wk) (fA (fOp z1 z0 z2) (fA (fR hr.wk.wk.wk z1 z0) (fNe z1 z0))))))))
private lemma rDI (J : ZM E) (r d : V) : (∀ i : V, E i d ↔ E i (om J) ∧ RH E r i i) ↔ d = rwD J r
  := ⟨fun h => J.1 d _ fun i => (h i).trans (mRD J r i).symm, fun h => h ▸ mRD J r⟩
private lemma rWI (J : ZM E) (r s : V) : (∀ p : V, E p s ↔ ∃ i j : V, E i (rwD J r) ∧ E j (rwD J r)
  ∧ OP E i j p ∧ RH E r i j ∧ i ≠ j) ↔ s = rwL J r := ⟨fun h => J.1 s _ fun p => (h p).trans ((mMk
  J _ _ _ p).trans ⟨fun ⟨i, j, hi, hj, hp, hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j p).mpr hp, hr,
  hne⟩, fun ⟨i, j, hi, hj, hp, hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j p).mp hp, hr, hne⟩⟩).symm,
    fun h p => by
      subst h
      exact (mMk J _ _ _ p).trans ⟨fun ⟨i, j, hi, hj, hp, hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j
        p).mpr hp, hr, hne⟩, fun ⟨i, j, hi, hj, hp, hr, hne⟩ => ⟨i, j, hi, hj, (opIf J i j p).mp
        hp, hr, hne⟩⟩⟩
private lemma fRI (J : ZM E) {k : ℕ} {r1 r2 : (Fin k → V) → V} (h₁ : FOT k r1) (h₂ : FOT k r2) :
  FOD E k (fun xs => RwoIso J (r1 xs) (r2 xs)) := fX (fX (fX (fX (fA (fRD J h₁.wk.wk.wk.wk z3) (fA
  (fRL h₁.wk.wk.wk.wk z3 z2) (fA (fRD J h₂.wk.wk.wk.wk z1) (fA (fRL h₂.wk.wk.wk.wk z1 z0) (fOI z3
  z2 z1 z0))))))))
private lemma rwoIso_iff (J : ZM E) (r1 r2 : V) : RwoIso J r1 r2 ↔ OIs E (rwD J r1) (rwL J r1) (rwD
  J r2) (rwL J r2) := by
  refine ⟨fun ⟨d₁, s₁, d2, s₂, hd₁, hs₁, hd2, hs₂, hi⟩ => ?_, fun hi => ⟨_, _, _, _, mRD J r1, (rWI
    J r1 _).mpr rfl, mRD J r2, (rWI J r2 _).mpr rfl, hi⟩⟩
  rw [(rDI J r1 d₁).mp hd₁] at hs₁ hi; rw [(rWI J r1 s₁).mp hs₁] at hi
  rw [(rDI J r2 d2).mp hd2] at hs₂ hi; rw [(rWI J r2 s₂).mp hs₂] at hi; exact hi
private def RwoLtRel (J : ZM E) (r1 r2 : V) : Prop := ∃ d₁ s₁ d2 s₂ n seg : V, (∀ i : V, E i d₁ ↔ E
  i (om J) ∧ RH E r1 i i) ∧ (∀ p : V, E p s₁ ↔ ∃ i j : V, E i d₁ ∧ E j d₁ ∧ OP E i j p ∧ RH E r1 i
  j ∧ i ≠ j) ∧ (∀ i : V, E i d2 ↔ E i (om J) ∧ RH E r2 i i) ∧ (∀ p : V, E p s₂ ↔ ∃ i j : V, E i d2
  ∧ E j d2 ∧ OP E i j p ∧ RH E r2 i j ∧ i ≠ j) ∧ E n d2 ∧ (∀ i : V, E i seg ↔ E i d2 ∧ RH E s₂ i n)
  ∧ OIs E d₁ s₁ seg s₂
private lemma fRR (J : ZM E) {k : ℕ} {r1 r2 : (Fin k → V) → V} (h₁ : FOT k r1) (h₂ : FOT k r2) :
  FOD E k (fun xs => RwoLtRel J (r1 xs) (r2 xs)) := fX (fX (fX (fX (fX (fX (fA (fRD J
  h₁.wk.wk.wk.wk.wk.wk z5) (fA (fRL h₁.wk.wk.wk.wk.wk.wk z5 z4) (fA (fRD J h₂.wk.wk.wk.wk.wk.wk z3)
  (fA (fRL h₂.wk.wk.wk.wk.wk.wk z3 z2) (fA (fM z1 z3) (fA (fU (fE (fM z0 z1) (fA (fM z0 z4) (fR z3
  z0 z2)))) (fOI z5 z4 z0 z2))))))))))))
private lemma rRI (J : ZM E) (r1 r2 : V) : RwoLtRel J r1 r2 ↔ ∃ n : V, E n (rwD J r2) ∧ OIs E (rwD
  J r1) (rwL J r1) (iSg J (rwD J r2) (rwL J r2) n) (rwL J r2) := by
  refine ⟨fun ⟨d₁, s₁, d2, s₂, n, seg, hd₁, hs₁, hd2, hs₂, hn, hseg, hi⟩ => ?_, fun ⟨n, hn, hi⟩ =>
    ⟨_, _, _, _, n, _, mRD J r1, (rWI J r1 _).mpr rfl, mRD J r2, (rWI J r2 _).mpr rfl, hn, mIg J _
    _ n, hi⟩⟩
  rw [(rDI J r1 d₁).mp hd₁] at hs₁ hi; rw [(rWI J r1 s₁).mp hs₁] at hi
  rw [(rDI J r2 d2).mp hd2] at hs₂ hn hseg; rw [(rWI J r2 s₂).mp hs₂] at hseg hi
  have hse : seg = iSg J (rwD J r2) (rwL J r2) n := J.1 seg _ fun i => (hseg i).trans (mIg J _ _ n
    i).symm
  exact ⟨n, hn, hse ▸ hi⟩
private lemma exists_omegaOneWellOrder (J : ZM E) : ∃ w r : V, IsOmegaOneWellOrder E w r := by
  let RW := rwS J
  let cls : V → V := fun r => sS J RW (P := fun s => RwoIso J r s) (fRI J (fc r) z0)
  have mem_cls : ∀ r s, E s (cls r) ↔ E s RW ∧ OIs E (rwD J r) (rwL J r) (rwD J s) (rwL J s) := fun
    r s => (mSp J RW _ s).trans (and_congr_right fun _ => rwoIso_iff J r s)
  have cls_self : ∀ {r}, E r RW → E r (cls r) := fun {r} hr => (mem_cls r r).mpr ⟨hr, orderIso_refl
    J _ _⟩
  have cls_eq_iff : ∀ {r1 r2}, E r1 RW → E r2 RW → (cls r1 = cls r2 ↔ OIs E (rwD J r1) (rwL J r1)
    (rwD J r2) (rwL J r2)) := fun {r1 r2} hr₁ hr₂ => ⟨fun he => ((mem_cls r1 r2).mp (he.symm ▸
    cls_self hr₂)).2, fun hi => J.1 _ _ fun s => (mem_cls r1 s).trans ((mem_cls r2 s).trans
    (and_congr_right fun _ => ⟨oiT J hi, oiT J (oiS J hi)⟩)).symm⟩
  let W := sS J (pS J RW) (P := fun c => ∃ r : V, E r RW ∧ ∀ s : V, E s c ↔ E s RW ∧ RwoIso J r s)
    (fBX (fc RW) (fU (fE (fM z0 z2) (fA (fM z0 (fc RW)) (fRI J z1 z0)))))
  have mem_W : ∀ c, E c W ↔ ∃ r : V, E r RW ∧ c = cls r := fun c => (mSp J (pS J RW) _ c).trans
    ⟨fun ⟨_, r, hr, hc⟩ => ⟨r, hr, J.1 c (cls r) fun s => (hc s).trans ((mSp J RW _ s).symm)⟩, fun
    ⟨r, hr, hce⟩ => ⟨(mPs J RW c).mpr fun s hs => ((mem_cls r s).mp (hce ▸ hs)).1, r, hr, fun s =>
    hce ▸ mSp J RW _ s⟩⟩
  let R := mR J W W (R := fun c1 c2 => ∃ r1 r2 : V, E r1 c1 ∧ E r2 c2 ∧ RwoLtRel J r1 r2) (fX (fX
    (fA (fM z1 z2) (fA (fM z0 z3) (fRR J z1 z0)))))
  have rel_R : ∀ {r1 r2}, E r1 RW → E r2 RW → (RH E R (cls r1) (cls r2) ↔ RwoLtRel J r1 r2) := by
    intro r1 r2 hr₁ hr₂; have hc1 : E (cls r1) W := (mem_W _).mpr ⟨r1, hr₁, rfl⟩
    have hc2 : E (cls r2) W := (mem_W _).mpr ⟨r2, hr₂, rfl⟩
    refine (rMk J W W _ _ _).trans ⟨fun ⟨_, _, s₁, s₂, hs₁, hs₂, hlt⟩ => ?_, fun hlt => ⟨hc1, hc2,
      r1, r2, cls_self hr₁, cls_self hr₂, hlt⟩⟩
    rcases (mem_cls r1 s₁).mp hs₁ with ⟨hs1w, hi1⟩
    rcases (mem_cls r2 s₂).mp hs₂ with ⟨hs2w, hi₂⟩
    obtain ⟨n, hn, hiso⟩ := (rRI J s₁ s₂).mp hlt
    obtain ⟨n', hn', hseg⟩ := oiL J ((mRS J s₂).mp hs2w).2.2 ((mRS J r2).mp hr₂).2.2 (oiS J hi₂) hn
    exact (rRI J r1 r2).mpr ⟨n', hn', oiT J hi1 (oiT J hiso hseg)⟩
  have hlt_trans : ∀ {r1 r2 r3}, E r1 RW → E r2 RW → E r3 RW → RwoLtRel J r1 r2 → RwoLtRel J r2 r3
    → RwoLtRel J r1 r3 := by
    intro r1 r2 r3 _ hr₂ hr3 h₁₂ h₂₃; obtain ⟨n2, hn2, hi12⟩ := (rRI J r1 r2).mp h₁₂
    obtain ⟨n3, hn3, hi23⟩ := (rRI J r2 r3).mp h₂₃; have hwo2 := ((mRS J r2).mp hr₂).2.2
    have hwo3 := ((mRS J r3).mp hr3).2.2; obtain ⟨f, hf, hord⟩ := (oiI J _ _ _ _).mp hi23
    let m := aP J f n2; have hmi : E m (iSg J (rwD J r3) (rwL J r3) n3) := apMm J hf.1.1 hn2
    rcases (mIg J _ _ n3 m).mp hmi with ⟨hmd, hmn3⟩
    have hsub2 : Sub E (iSg J (rwD J r2) (rwL J r2) n2) (rwD J r2) := fun i hi => ((mIg J _ _ n2
      i).mp hi).1
    let g := rF J f (iSg J (rwD J r2) (rwL J r2) n2); have hgf0 := fnRs J hf.1.1 hsub2
    have hgf : Fn E g (iSg J (rwD J r2) (rwL J r2) n2) (iSg J (rwD J r3) (rwL J r3) m) :=
      ⟨fun p hp => by
          obtain ⟨i, j, hi, _, hop⟩ := hgf0.1 p hp; have hpe := (opIf J i j p).mp hop
          have hje : j = aP J f i := (apEq J hgf0 hi ((relHolds_iff J g i j).mpr (hpe ▸
            hp))).symm.trans (apRs J hf.1.1 hsub2 hi)
          rcases (mIg J _ _ n2 i).mp hi with ⟨hid, hin2⟩
          have hjd := ((mIg J _ _ n3 j).mp (hje ▸ apMm J hf.1.1 hid)).1
          exact ⟨i, j, hi, (mIg J _ _ m j).mpr ⟨hjd, hje ▸ (hord i n2 hid hn2).mp hin2⟩, hop⟩,
        hgf0.2⟩
    have _ := hwo2
    have hiso2 : OIs E (iSg J (rwD J r2) (rwL J r2) n2) (rwL J r2) (iSg J (rwD J r3) (rwL J r3) m)
      (rwL J r3) := (oiI J _ _ _ _).mpr ⟨g,
        ⟨(ijI J hgf).mpr fun i1 i₂ hi1 hi₂ heq => by
            rw [apRs J hf.1.1 hsub2 hi1, apRs J hf.1.1 hsub2 hi₂] at heq
            exact (ijI J hf.1.1).mp hf.1 i1 i₂ (hsub2 i1 hi1) (hsub2 i₂ hi₂) heq,
          fun j hj => by
            rcases (mIg J _ _ m j).mp hj with ⟨hjd, hjm⟩
            have hjn3 : E j (iSg J (rwD J r3) (rwL J r3) n3) := (mIg J _ _ n3 j).mpr ⟨hjd,
              hwo3.2.2.1 j m n3 hjd hmd hn3 hjm hmn3⟩
            obtain ⟨i, hid, hfi⟩ := hf.2 j hjn3; have hfe := apEq J hf.1.1 hid hfi
            have hii : E i (iSg J (rwD J r2) (rwL J r2) n2) := (mIg J _ _ n2 i).mpr ⟨hid, (hord i
              n2 hid hn2).mpr (hfe.symm ▸ hjm)⟩
            exact ⟨i, hii, (rAp J hgf hii).mpr ((apRs J hf.1.1 hsub2 hii).trans hfe).symm⟩⟩,
        fun i1 i₂ hi1 hi₂ => by
          rw [apRs J hf.1.1 hsub2 hi1, apRs J hf.1.1 hsub2 hi₂]
          exact hord i1 i₂ (hsub2 i1 hi1) (hsub2 i₂ hi₂)⟩
    exact (rRI J r1 r3).mpr ⟨m, hmd, oiT J hi12 hiso2⟩
  have hseg_embed : ∀ {r}, E r RW → ∃ φ : V, IFn E φ (iSg J W R (cls r)) (rwD J r) ∧ (∀ {s}, E s RW
    → E (cls s) (iSg J W R (cls r)) → OIs E (rwD J s) (rwL J s) (iSg J (rwD J r) (rwL J r) (aP J φ
    (cls s))) (rwL J r)) ∧ ∀ c1 c2, E c1 (iSg J W R (cls r)) → E c2 (iSg J W R (cls r)) → (RH E R
    c1 c2 ↔ RH E (rwL J r) (aP J φ c1) (aP J φ c2)) := by
    intro r hr; have hwor := ((mRS J r).mp hr).2.2; let seg := iSg J W R (cls r)
    have hSubIso : FOD E 4 (fun zs => OIs E (rwD J (zs 1)) (rwL J (zs 1)) (zs 0) (rwL J r)) :=
      fo_congr (fX (fX (fA (fRD J z3 z1) (fA (fRL z3 z1 z0) (fOI z1 z0 z2 (fc (rwL J r)))))))
        fun zs => by
          refine ⟨fun ⟨d₁, s₁, hd₁, hs₁, hi⟩ => ?_, fun hi => ⟨rwD J (zs 1), rwL J (zs 1), mRD J
            (zs 1), (rWI J (zs 1) _).mpr rfl, hi⟩⟩
          rw [(rDI J (zs 1) d₁).mp hd₁] at hs₁ hi; rwa [(rWI J (zs 1) s₁).mp hs₁] at hi
    let φ := mR J seg (rwD J r) (R := fun c n => ∃ s seg_n : V, E s c ∧ (∀ i : V, E i seg_n ↔ E i
      (rwD J r) ∧ RH E (rwL J r) i n) ∧ OIs E (rwD J s) (rwL J s) seg_n (rwL J r)) (fX (fX (fA (fM
      z1 z2) (fA (fU (fE (fM z0 z1) (fA (fM z0 (fc (rwD J r))) (fR (fc (rwL J r)) z0 z4))))
      hSubIso))))
    have hφf : Fn E φ seg (rwD J r) := fnMk J _
      (fun c hc => by
        rcases (mIg J W R (cls r) c).mp hc with ⟨hcw, hcr⟩
        obtain ⟨s, hs, rfl⟩ := (mem_W c).mp hcw
        obtain ⟨n, hn, hi⟩ := (rRI J s r).mp ((rel_R hs hr).mp hcr)
        exact ⟨n, hn, s, iSg J (rwD J r) (rwL J r) n, cls_self hs, mIg J _ _ n, hi⟩)
      (fun c n1 n2 hc hn1 hn2 ⟨s₁, sg1, hs₁, hsg1, hi1⟩ ⟨s₂, sg2, hs₂, hsg2, hi₂⟩ => by
        obtain ⟨s, hs, rfl⟩ := (mem_W c).mp ((mIg J W R (cls r) c).mp hc).1; have _ := hs
        have he₁ : sg1 = iSg J (rwD J r) (rwL J r) n1 := J.1 sg1 _ fun i => (hsg1 i).trans (mIg J _
          _ n1 i).symm
        have he2 : sg2 = iSg J (rwD J r) (rwL J r) n2 := J.1 sg2 _ fun i => (hsg2 i).trans (mIg J _
          _ n2 i).symm
        subst he₁; subst he2
        have hss : OIs E (rwD J s₁) (rwL J s₁) (rwD J s₂) (rwL J s₂) := oiT J (oiS J ((mem_cls s
          s₁).mp hs₁).2) ((mem_cls s s₂).mp hs₂).2
        exact oiU J hwor hn1 hn2 (oiT J (oiS J hi1) (oiT J hss hi₂)))
    have hφspec : ∀ {s}, E s RW → E (cls s) seg → OIs E (rwD J s) (rwL J s) (iSg J (rwD J r) (rwL J
      r) (aP J φ (cls s))) (rwL J r) := by
      intro s _ hcs
      rcases ((rMk J seg _ _ _ _).mp (apRl J hφf hcs)).2.2 with ⟨s', sg, hs', hsg, hi⟩
      have hse : sg = iSg J (rwD J r) (rwL J r) (aP J φ (cls s)) := J.1 sg _ fun i => (hsg i).trans
        (mIg J _ _ _ i).symm
      exact oiT J ((mem_cls s s').mp hs').2 (hse ▸ hi)
    have hφinj : IFn E φ seg (rwD J r) :=
      (ijI J hφf).mpr fun c1 c2 hc1 hc2 heq => by
        obtain ⟨s₁, hs₁, rfl⟩ := (mem_W c1).mp ((mIg J W R (cls r) c1).mp hc1).1
        obtain ⟨s₂, hs₂, rfl⟩ := (mem_W c2).mp ((mIg J W R (cls r) c2).mp hc2).1
        exact (cls_eq_iff hs₁ hs₂).mpr (oiT J (hφspec hs₁ hc1) (oiS J (heq ▸ hφspec hs₂ hc2)))
    refine ⟨φ, hφinj, fun hs hc => hφspec hs hc, fun c1 c2 hc1 hc2 => ?_⟩
    obtain ⟨s₁, hs₁, rfl⟩ := (mem_W c1).mp ((mIg J W R (cls r) c1).mp hc1).1
    obtain ⟨s₂, hs₂, rfl⟩ := (mem_W c2).mp ((mIg J W R (cls r) c2).mp hc2).1
    let n1 := aP J φ (cls s₁); let n2 := aP J φ (cls s₂)
    have hn1 : E n1 (rwD J r) := apMm J hφf hc1; have hn2 : E n2 (rwD J r) := apMm J hφf hc2
    have hi1 := hφspec hs₁ hc1; have hi₂ := hφspec hs₂ hc2
    have hlt_imp : ∀ {m₁ m₂}, E m₁ (rwD J r) → E m₂ (rwD J r) → RH E (rwL J r) m₁ m₂ → ∀ {t₁ t₂}, E
      t₁ RW → E t₂ RW → OIs E (rwD J t₁) (rwL J t₁) (iSg J (rwD J r) (rwL J r) m₁) (rwL J r) → OIs
      E (rwD J t₂) (rwL J t₂) (iSg J (rwD J r) (rwL J r) m₂) (rwL J r) → RwoLtRel J t₁ t₂ := by
      intro m₁ m₂ hm₁ hm2 h12 t₁ t₂ _ _ ht1 ht2
      obtain ⟨f, hf, hord⟩ := (oiI J _ _ _ _).mp (oiS J ht2)
      have hm1i : E m₁ (iSg J (rwD J r) (rwL J r) m₂) := (mIg J _ _ m₂ m₁).mpr ⟨hm₁, h12⟩
      let k := aP J f m₁
      have hsub : Sub E (iSg J (rwD J r) (rwL J r) m₁)
          (iSg J (rwD J r) (rwL J r) m₂) := fun i hi => by
        rcases (mIg J _ _ m₁ i).mp hi with ⟨hid, him1⟩
        exact (mIg J _ _ m₂ i).mpr ⟨hid, hwor.2.2.1 i m₁ m₂ hid hm₁ hm2 him1 h12⟩
      let g := rF J f (iSg J (rwD J r) (rwL J r) m₁); have hgf0 := fnRs J hf.1.1 hsub
      have hgf : Fn E g (iSg J (rwD J r) (rwL J r) m₁) (iSg J (rwD J t₂) (rwL J t₂) k) :=
        ⟨fun p hp => by
            obtain ⟨i, j, hi, hj, hop⟩ := hgf0.1 p hp
            have hje := (apEq J hgf0 hi ((relHolds_iff J g i j).mpr ((opIf J i j p).mp hop ▸
              hp))).symm.trans (apRs J hf.1.1 hsub hi)
            exact ⟨i, j, hi, (mIg J _ _ k j).mpr ⟨hj, hje ▸ (hord i m₁ (hsub i hi) hm1i).mp ((mIg J
              _ _ m₁ i).mp hi).2⟩, hop⟩,
          hgf0.2⟩
      have hgi : OIs E (iSg J (rwD J r) (rwL J r) m₁) (rwL J r) (iSg J (rwD J t₂) (rwL J t₂) k)
        (rwL J t₂) := (oiI J _ _ _ _).mpr ⟨g,
          ⟨(ijI J hgf).mpr fun i1 i₂ h₁' h₂' heq => by
              rw [apRs J hf.1.1 hsub h₁', apRs J hf.1.1 hsub h₂'] at heq
              exact (ijI J hf.1.1).mp hf.1 i1 i₂ (hsub i1 h₁') (hsub i₂ h₂') heq,
            fun j hj => by
              rcases (mIg J _ _ k j).mp hj with ⟨hjd, hjk⟩
              obtain ⟨i, hii, hfi⟩ := hf.2 j hjd; have hfe := apEq J hf.1.1 hii hfi
              have him1 : E i (iSg J (rwD J r) (rwL J r) m₁) := (mIg J _ _ m₁ i).mpr ⟨((mIg J _ _
                m₂ i).mp hii).1, (hord i m₁ hii hm1i).mpr (hfe.symm ▸ hjk)⟩
              exact ⟨i, him1, (rAp J hgf him1).mpr ((apRs J hf.1.1 hsub him1).trans hfe).symm⟩⟩,
          fun i1 i₂ h₁' h₂' => by
            rw [apRs J hf.1.1 hsub h₁', apRs J hf.1.1 hsub h₂']
            exact hord i1 i₂ (hsub i1 h₁') (hsub i₂ h₂')⟩
      exact (rRI J t₁ t₂).mpr ⟨k, apMm J hf.1.1 hm1i, oiT J ht1 hgi⟩
    rw [rel_R hs₁ hs₂]
    refine ⟨fun h => ?_, fun h => hlt_imp hn1 hn2 h hs₁ hs₂ hi1 hi₂⟩
    rcases hwor.2.2.2.1 n1 n2 hn1 hn2 with hlt | heq | hlt
    · exact hlt
    · have hi2' : OIs E (rwD J s₂) (rwL J s₂) (iSg J (rwD J r) (rwL J r) n1) (rwL J r) := by
        change OIs E (rwD J s₂) (rwL J s₂) (iSg J (rwD J r) (rwL J r) n2) (rwL J r) at hi₂
        rwa [← heq] at hi₂
      have he := oiT J hi1 (oiS J hi2'); obtain ⟨k, hk, h12⟩ := (rRI J s₁ s₂).mp h
      exact exF (noO J ((mRS J s₂).mp hs₂).2.2 hk (oiT J (oiS J he) h12))
    · have h21 := hlt_imp hn2 hn1 hlt hs₂ hs₁ hi₂ hi1
      obtain ⟨k, hk, h11⟩ := (rRI J s₁ s₁).mp (hlt_trans hs₁ hs₂ hs₁ h h21)
      exact exF (noO J ((mRS J s₁).mp hs₁).2.2 hk h11)
  have hwoW : SWO E W R := by
    refine ⟨fun p hp => by
        obtain ⟨x, y, hx, hy, rfl, _⟩ := (mMk J W W _ p).mp hp
        exact ⟨x, y, hx, hy, opIs J x y⟩,
      fun c hc h => by
        obtain ⟨r, hr, rfl⟩ := (mem_W c).mp hc
        obtain ⟨n, hn, hi⟩ := (rRI J r r).mp ((rel_R hr hr).mp h)
        exact noO J ((mRS J r).mp hr).2.2 hn hi,
      fun c1 c2 c3 h₁ h₂ h₃ h12 h23 => by
        obtain ⟨r1, hr₁, rfl⟩ := (mem_W c1).mp h₁; obtain ⟨r2, hr₂, rfl⟩ := (mem_W c2).mp h₂
        obtain ⟨r3, hr3, rfl⟩ := (mem_W c3).mp h₃
        exact (rel_R hr₁ hr3).mpr (hlt_trans hr₁ hr₂ hr3 ((rel_R hr₁ hr₂).mp h12) ((rel_R hr₂
          hr3).mp h23)),
      fun c1 c2 h₁ h₂ => by
        obtain ⟨r1, hr₁, rfl⟩ := (mem_W c1).mp h₁; obtain ⟨r2, hr₂, rfl⟩ := (mem_W c2).mp h₂
        rcases wo_compare J ((mRS J r1).mp hr₁).2.2
          ((mRS J r2).mp hr₂).2.2 with hi | ⟨n2, hn2, hi⟩ | ⟨n1, hn1, hi⟩
        · exact .inr (.inl ((cls_eq_iff hr₁ hr₂).mpr hi))
        · exact .inl ((rel_R hr₁ hr₂).mpr ((rRI J r1 r2).mpr ⟨n2, hn2, hi⟩))
        · exact .inr (.inr ((rel_R hr₂ hr₁).mpr ((rRI J r2 r1).mpr ⟨n1, hn1, oiS J hi⟩))),
      fun s hs ⟨c0, hc0⟩ => ?_⟩
    by_cases hlow : ∀ c : V, E c s → c0 = c ∨ RH E R c0 c
    · exact ⟨c0, hc0, hlow⟩
    · obtain ⟨c1, hc1s, hnc1⟩ : ∃ c1, E c1 s ∧ ¬ (c0 = c1 ∨ RH E R c0 c1) := byC fun h => hlow fun
        c hc => byC fun hn => h ⟨c, hc, hn⟩
      obtain ⟨r0, hr₀, rfl⟩ := (mem_W c0).mp (hs c0 hc0)
      obtain ⟨r1, hr₁, rfl⟩ := (mem_W c1).mp (hs c1 hc1s)
      have hc1lt : RH E R (cls r1) (cls r0) := by
        rcases wo_compare J ((mRS J r0).mp hr₀).2.2
          ((mRS J r1).mp hr₁).2.2 with hi | ⟨n, hn, hi⟩ | ⟨n, hn, hi⟩
        · exact exF (hnc1 (.inl ((cls_eq_iff hr₀ hr₁).mpr hi)))
        · exact exF (hnc1 (.inr ((rel_R hr₀ hr₁).mpr ((rRI J r0 r1).mpr ⟨n, hn, hi⟩))))
        · exact (rel_R hr₁ hr₀).mpr ((rRI J r1 r0).mpr ⟨n, hn, oiS J hi⟩)
      obtain ⟨φ, hφ, _, hφord⟩ := hseg_embed hr₀
      have hc1i : E (cls r1) (iSg J W R (cls r0)) := (mIg J W R _ _).mpr ⟨hs _ hc1s, hc1lt⟩
      obtain ⟨nm, _, ⟨m, hms, hmi, hmr⟩, hmin⟩ := wo_min J ((mRS J r0).mp hr₀).2.2 (P := fun n => ∃
        c : V, E c s ∧ E c (iSg J W R (cls r0)) ∧ RH E φ c n) (fBX (fc s) (fA (fM z0 (fc (iSg J W R
        (cls r0)))) (fR (fc φ) z0 z1))) ⟨aP J φ (cls r1), apMm J hφ.1 hc1i, cls r1, hc1s, hc1i,
        apRl J hφ.1 hc1i⟩
      have hme := apEq J hφ.1 hmi hmr
      refine ⟨m, hms, fun c hcs => ?_⟩
      by_cases hci : E c (iSg J W R (cls r0))
      · rcases hmin (aP J φ c) (apMm J hφ.1 hci)
          ⟨c, hcs, hci, apRl J hφ.1 hci⟩ with he | hlt
        · exact .inl ((ijI J hφ.1).mp hφ m c hmi hci (hme.trans he))
        · exact .inr ((hφord m c hmi hci).mpr (hme.symm ▸ hlt))
      · have hmr0 := ((mIg J W R _ m).mp hmi).2
        obtain ⟨rc, hrc, rfl⟩ := (mem_W c).mp (hs c hcs)
        obtain ⟨rm, hrm, rfl⟩ := (mem_W m).mp (hs m hms)
        rcases wo_compare J ((mRS J r0).mp hr₀).2.2
          ((mRS J rc).mp hrc).2.2 with hi | ⟨n, hn, hi⟩ | ⟨n, hn, hi⟩
        · exact .inr (((cls_eq_iff hr₀ hrc).mpr hi) ▸ hmr0)
        · exact .inr ((rel_R hrm hrc).mpr (hlt_trans hrm hr₀ hrc ((rel_R hrm hr₀).mp hmr0) ((rRI J
            r0 rc).mpr ⟨n, hn, hi⟩)))
        · exact exF (hci ((mIg J W R _ _).mpr ⟨hs _ hcs, (rel_R hrc hr₀).mpr ((rRI J rc r0).mpr ⟨n,
            hn, oiS J hi⟩)⟩))
  have hseg_cnt : ∀ a seg, E a W → (∀ x, E x seg ↔ E x W ∧ RH E R x a) → Cnt E seg := by
    intro a seg ha hseg
    have hse : seg = iSg J W R a := J.1 seg _ fun x => (hseg x).trans (mIg J W R a x).symm
    subst hse; obtain ⟨r, hr, rfl⟩ := (mem_W a).mp ha; obtain ⟨φ, hφ, _, _⟩ := hseg_embed hr
    have hsub : Sub E (rwD J r) (om J) := fun i hi => ((mRD J r i).mp hi).1
    refine ctI J ⟨⟨fun p hp => ?_, hφ.1.2⟩, hφ.2⟩
    obtain ⟨c, i, hc, hi, hop⟩ := hφ.1.1 p hp; exact ⟨c, i, hc, hsub i hi, hop⟩
  have huncnt : ¬ Cnt E W := by
    intro hcnt; obtain ⟨rStar, hrStar, hiso⟩ := reflWO_of_countable_wo J hwoW hcnt
    have hcStar : E (cls rStar) W := (mem_W _).mpr ⟨rStar, hrStar, rfl⟩
    obtain ⟨φ, hφ, hφsp, hφord⟩ := hseg_embed hrStar
    have hφbij : BFn E φ (iSg J W R (cls rStar)) (rwD J rStar) :=
      ⟨hφ, fun n hn => by
        let sdom := iSg J (rwD J rStar) (rwL J rStar) n
        have hsub : Sub E sdom (om J) := fun i hi => ((mRD J rStar i).mp ((mIg J _ _ n i).mp
          hi).1).1
        have hwo_s := woS J (s := sdom) ((mRS J rStar).mp hrStar).2.2 (fun i hi => ((mIg J (rwD J
          rStar) (rwL J rStar) n i).mp hi).1)
        obtain ⟨rn, hrn, hirn⟩ := reflWO_of_countable_wo J hwo_s (ctS J hsub)
        have hirn' : OIs E (rwD J rn) (rwL J rn) sdom (rwL J rStar) := by
          obtain ⟨f, hf, hord⟩ := (oiI J _ _ _ _).mp hirn
          exact (oiI J _ _ _ _).mpr ⟨f, hf, fun i j hi hj => (hord i j hi hj).trans ⟨fun h => ((rMk
            J sdom sdom _ _ _).mp h).2.2, fun h => (rMk J sdom sdom _ _ _).mpr ⟨apMm J hf.1.1 hi,
            apMm J hf.1.1 hj, h⟩⟩⟩
        have hci : E (cls rn) (iSg J W R (cls rStar)) := (mIg J W R _ _).mpr ⟨(mem_W _).mpr ⟨rn,
          hrn, rfl⟩, (rel_R hrn hrStar).mpr ((rRI J rn rStar).mpr ⟨n, hn, hirn'⟩)⟩
        have hne := oiU J ((mRS J rStar).mp hrStar).2.2 (apMm J hφ.1 hci) hn (oiT J (oiS J (hφsp
          hrn hci)) hirn')
        exact ⟨cls rn, hci, (rAp J hφ.1 hci).mpr hne.symm⟩⟩
    have hseg_iso : OIs E (iSg J W R (cls rStar)) R (rwD J rStar) (rwL J rStar) := (oiI J _ _ _
      _).mpr ⟨φ, hφbij, hφord⟩
    exact noO J hwoW hcStar (oiS J (oiT J hseg_iso hiso))
  exact ⟨W, R, hwoW, huncnt, hseg_cnt⟩
private lemma embed_om_of_uncountable_wo (J : ZM E) {w r : V} (hwo : SWO E w r) (hunc : ¬ Cnt E w)
  : ∃ ι : V, IFn E ι (om J) w := by
  let Av : V → V → V → Prop := fun n g y => E y w ∧ ∀ k : V, E k n → ¬ RH E g k y
  have hAv : FOD E 3 (fun zs => Av (zs 0) (zs 1) (zs 2)) := fA (fM z2 (fc w)) (fU (fI (fM z0 z1)
    (fN (fR z2 z0 z3))))
  obtain ⟨ι, hι, hst⟩ := wfR J (woO J) w (Step := fun n g y => Av n g y ∧ ∀ y' : V, Av n g y' → y =
    y' ∨ RH E r y y') (fA hAv (fU (fI (fS3 hAv z1 z2 z0) (fO (fQ z3 z0) (fR (fc r) z3 z0)))))
    (fun n g hn hg => by
      have hg' : Fn E g n w := initSeg_om J hn ▸ hg
      have hex : ∃ y : V, E y w ∧ Av n g y := by
        apply byC; intro hno
        have hsurj : ∀ y, E y w → ∃ k, E k n ∧ RH E g k y := fun y hy => byC fun hn' => hno ⟨y, hy,
          hy, fun k hk hr => hn' ⟨k, hk, hr⟩⟩
        rcases om0 J hn with rfl | hpos
        · exact hunc (.inl fun y hy => by
            obtain ⟨k, hk, _⟩ := hsurj y hy; exact not_mem_emp J k hk)
        · have hy0 : E (aP J g (eM J)) w := apMm J hg' hpos
          let e := mR J (om J) w (R := fun k y => (E k n ∧ RH E g k y) ∨ (¬ E k n ∧ y = aP J g (eM
            J))) (fO (fA (fM z0 (fc n)) (fR (fc g) z0 z1)) (fA (fN (fM z0 (fc n))) (fQ z1 (fc (aP J
            g (eM J))))))
          have hef : Fn E e (om J) w := fnMk J _
            (fun k _ => by
              by_cases hk : E k n
              · exact ⟨aP J g k, apMm J hg' hk, .inl ⟨hk, apRl J hg' hk⟩⟩
              · exact ⟨aP J g (eM J), hy0, .inr ⟨hk, rfl⟩⟩)
            (fun k y1 y2 _ _ _ o1 o2 => by
              rcases o1 with ⟨hk, hr₁⟩ | ⟨hnk, rfl⟩ <;> rcases o2 with ⟨hk2, hr₂⟩ | ⟨hnk2, rfl⟩
              · exact (hg'.2 k hk).2 y1 y2 hr₁ hr₂
              · exact exF (hnk2 hk)
              · exact exF (hnk hk2)
              · rfl)
          exact hunc ((countable_iff J w).mpr (.inr ⟨e, hef, fun y hy => by
            obtain ⟨k, hk, hr⟩ := hsurj y hy
            exact ⟨k, mOm J hn hk, (rMk J _ w _ k y).mpr ⟨mOm J hn hk, hy, .inl ⟨hk, hr⟩⟩⟩⟩))
      obtain ⟨ym, hym, hav, hmin⟩ := wo_min J hwo (fS3 hAv (fc n) (fc g) z0) hex
      exact ⟨ym, hym, hav, fun y' hy' => hmin y' hy'.1 hy'⟩)
    (fun _ _ y1 y2 _ _ hy1 hy2 ⟨ha1, hm₁⟩ ⟨ha2, hm2⟩ => by
      rcases hm₁ y2 ha2 with h | h12
      · exact h
      · rcases hm2 y1 ha1 with h | h21
        · exact h.symm
        · exact exF (wo_not_both hwo hy1 hy2 h12 h21))
  refine ⟨ι, (ijI J hι).mpr fun n1 n2 hn1 hn2 heq => ?_⟩
  rcases omC J hn1 hn2 with h | h | h
  · have hnot := (hst n2 hn2).1.2 n1 h
    have hni : E n1 (iSg J (om J) (omLt J) n2) := (initSeg_om J hn2).symm ▸ h
    exact exF (hnot ((rel_resFunc J ι _ n1 _).mpr ⟨hni, heq ▸ apRl J hι hn1⟩))
  · exact h
  · have hnot := (hst n1 hn1).1.2 n2 h
    have hni : E n2 (iSg J (om J) (omLt J) n1) := (initSeg_om J hn1).symm ▸ h
    exact exF (hnot ((rel_resFunc J ι _ n2 _).mpr ⟨hni, heq.symm ▸ apRl J hι hn2⟩))
private lemma mycielski_inject_cantor (J : ZM E) {w r : V} (hw1 : IsOmegaOneWellOrder E w r) (had :
  HAD E w) : ∃ code : V, IFn E code w (fS J (om J) (two J)) := by
  rcases hw1 with ⟨hwo, hunc, hseg_cnt⟩
  obtain ⟨ι, hι⟩ := embed_om_of_uncountable_wo J hwo hunc; let w0 := aP J ι (eM J)
  let w₁ := aP J ι (one J); have hw₀ : E w0 w := apMm J hι.1 (zOm J)
  have hw₁ : E w₁ w := apMm J hι.1 (oOm J)
  have hw01 : w0 ≠ w₁ := fun he => zero_ne_one J ((ijI J hι.1).mp hι _ _ (zOm J) (oOm J) he)
  have hnp := bjP J
  let Decodes : V → V → Prop := fun f q => ∀ p : V, E p q ↔ ∃ i j k d m : V, E i (om J) ∧ E j (om
    J) ∧ OP E i j p ∧ RH E (nPr J) p k ∧ BH E (adG J) k k d ∧ ScS E d m ∧ RH E f m w₁
  have hDecDef : FOD E 2 (fun zs => Decodes (zs 0) (zs 1)) := fU (fE (fM z0 z2) (fX (fX (fX (fX (fX
    (fA (fM z4 (fc (om J))) (fA (fM z3 (fc (om J))) (fA (fOp z4 z3 z5) (fA (fR (fc (nPr J)) z5 z2)
    (fA (fAd J z2 z2 z1) (fA (fSc z1 z0) (fR z6 z0 (fc w₁))))))))))))))
  let mkDec : V → V := fun f => sS J (cP J (om J) (om J)) (P := fun p => ∃ i j k d m : V, E i (om
    J) ∧ E j (om J) ∧ OP E i j p ∧ RH E (nPr J) p k ∧ BH E (adG J) k k d ∧ ScS E d m ∧ RH E f m w₁)
    (fX (fX (fX (fX (fX (fA (fM z4 (fc (om J))) (fA (fM z3 (fc (om J))) (fA (fOp z4 z3 z5) (fA (fR
    (fc (nPr J)) z5 z2) (fA (fAd J z2 z2 z1) (fA (fSc z1 z0) (fR (fc f) z0 (fc w₁)))))))))))))
  have mem_mkDec : ∀ f p, E p (mkDec f) ↔ ∃ i j k d m : V, E i (om J) ∧ E j (om J) ∧ OP E i j p ∧
    RH E (nPr J) p k ∧ BH E (adG J) k k d ∧ ScS E d m ∧ RH E f m w₁ := fun f p => (show E p (mkDec
    f) ↔ _ from mSp J (cP J (om J) (om J)) _ p).trans ⟨fun h' => h'.2, fun ⟨i, j, k, d, m, hi, hj,
    hp, hk, hd, hm, hr⟩ => ⟨(opIf J i j p).mp hp ▸ (opCp J).mpr ⟨hi, hj⟩, i, j, k, d, m, hi, hj,
    hp, hk, hd, hm, hr⟩⟩
  have dec_iff : ∀ f q, Decodes f q ↔ q = mkDec f := fun f q => ⟨fun h => J.1 q (mkDec f) fun p =>
    (h p).trans (mem_mkDec f p).symm, fun h p => h ▸ mem_mkDec f p⟩
  let IIWinsPlay : V → Prop := fun f => ∃ a q d s seg : V, RH E f (eM J) a ∧ Decodes f q ∧ E q (rwS
    J) ∧ (∀ i : V, E i d ↔ E i (om J) ∧ RH E q i i) ∧ (∀ p : V, E p s ↔ ∃ i j : V, E i d ∧ E j d ∧
    OP E i j p ∧ RH E q i j ∧ i ≠ j) ∧ (∀ z : V, E z seg ↔ E z w ∧ RH E r z a) ∧ OIs E d s seg r
  let pay := sS J (fS J (om J) w) (P := fun f => ¬ IIWinsPlay f) (fN (fX (fX (fX (fX (fX (fA (fR z5
    (fc (eM J)) z4) (fA (fS2 hDecDef z5 z3) (fA (fM z3 (fc (rwS J))) (fA (fRD J z3 z2) (fA (fRL z3
    z2 z1) (fA (fU (fE (fM z0 z1) (fA (fM z0 (fc w)) (fR (fc r) z0 z5)))) (fOI z2 z1 z0 (fc
    r))))))))))))))
  rcases adE J had (fun f hf => ((mSp J _ _ f).mp hf).1) with
    ⟨σ, hσ, hwI⟩ | ⟨τ, hτ, hwII⟩
  · -- Player I cannot win: II reads `a_0 = sigma(empty)` and plays a code of `iSg w r a_0`!
    have hemp_ev : E (eM J) (evS J w) := (mES J w _).mpr ⟨eM J, even_zero J, isFunc_emp J w⟩
    let a0 := aP J σ (eM J); have ha₀ : E a0 w := apMm J hσ hemp_ev
    have hcnt0 : Cnt E (iSg J w r a0) := hseg_cnt a0 (iSg J w r a0) ha₀ (mIg J w r a0)
    have hwo0 := woS J hwo (fun z hz => ((mIg J w r a0 z).mp hz).1)
    obtain ⟨q0, hq₀, hiso0⟩ := reflWO_of_countable_wo J hwo0 hcnt0
    have hiso0' : OIs E (rwD J q0) (rwL J q0) (iSg J w r a0) r := by
      obtain ⟨h, hh, hord⟩ := (oiI J _ _ _ _).mp hiso0
      exact (oiI J _ _ _ _).mpr ⟨h, hh, fun i j hi hj => (hord i j hi hj).trans ⟨fun hr => ((rMk J
        _ _ _ _ _).mp hr).2.2, fun hr => (rMk J _ _ _ _ _).mpr ⟨apMm J hh.1.1 hi, apMm J hh.1.1 hj,
        hr⟩⟩⟩
    let g := mR J (om J) w (R := fun k y => (∃ p : V, E p q0 ∧ RH E (nPr J) p k ∧ y = w₁) ∨ ((¬ ∃ p
      : V, E p q0 ∧ RH E (nPr J) p k) ∧ y = w0)) (fO (fBX (fc q0) (fA (fR (fc (nPr J)) z0 z1) (fQ
      z2 (fc w₁)))) (fA (fN (fBX (fc q0) (fR (fc (nPr J)) z0 z1))) (fQ z1 (fc w0))))
    have hgf : Fn E g (om J) w := fnMk J _
      (fun k _ => by
        by_cases hex : ∃ p : V, E p q0 ∧ RH E (nPr J) p k
        · rcases hex with ⟨p, hp, hpk⟩; exact ⟨w₁, hw₁, .inl ⟨p, hp, hpk, rfl⟩⟩
        · exact ⟨w0, hw₀, .inr ⟨hex, rfl⟩⟩)
      (fun _ _ _ _ _ _ o1 o2 => by
        rcases o1 with ⟨p, hp, hk, rfl⟩ | ⟨hn, rfl⟩ <;>
          rcases o2 with ⟨p', hp', hk', rfl⟩ | ⟨hn', rfl⟩
        · rfl
        · exact exF (hn' ⟨p, hp, hk⟩)
        · exact exF (hn ⟨p', hp', hk'⟩)
        · rfl)
    obtain ⟨f, hf, hfol, hodd⟩ := plI J hσ hgf
    have hf0 : aP J f (eM J) = a0 := by
      rw [hfol (eM J) (even_zero J)]
      have hre : rF J f (eM J) = eM J :=
        (emI J _).mp fun p hp => by
          rcases (isRestriction_resFunc J f (eM J) p).mp hp with ⟨_, k, _, hk, _⟩
          exact not_mem_emp J k hk
      rw [hre]
    have hqsub := ((mRS J q0).mp hq₀).1
    have hdec : mkDec f = q0 := by
      refine J.1 _ _ fun p => ?_
      refine (mSp J (cP J (om J) (om J)) _ p).trans ⟨fun ⟨hpc, i, j, k, d, m, _, _, _, hpk, hd, hm,
        hfm⟩ => ?_, fun hpq => ?_⟩
      · have hko : E k (om J) := apEq J hnp.1.1 hpc hpk ▸ apMm J hnp.1.1 hpc
        rw [(scI J d m).mp hm, (bAd J hko hko d).mp hd] at hfm
        have hgk : aP J g k = w₁ := (hodd k hko).symm.trans (apEq J hf (d1O J hko) hfm)
        rcases ((rMk J _ w _ k w₁).mp (hgk ▸ apRl J hgf hko)).2.2 with
          ⟨p', hp', hp'k, _⟩ | ⟨_, he⟩
        · exact (hnp.1.2 p' p k (hqsub p' hp') hpc hp'k hpk) ▸ hp'
        · exact exF (hw01 he.symm)
      · have hpc := hqsub p hpq
        obtain ⟨i, j, hi, hj, rfl⟩ := (mCp J _ _ p).mp hpc; let k := aP J (nPr J) (oP J i j)
        have hko : E k (om J) := apMm J hnp.1.1 hpc
        have hgk : aP J g k = w₁ := apEq J hgf hko ((rMk J _ w _ k w₁).mpr ⟨hko, hw₁, .inl ⟨oP J i
          j, hpq, apRl J hnp.1.1 hpc, rfl⟩⟩)
        have hfm : aP J f (dbl1 J k) = w₁ := (hodd k hko).trans hgk
        exact ⟨hpc, i, j, k, dbl J k, dbl1 J k, hi, hj, opIs J i j, apRl J hnp.1.1 hpc, (bAd J hko
          hko _).mpr rfl, mSc J _, hfm ▸ apRl J hf (d1O J hko)⟩
    have hwin : IIWinsPlay f := ⟨a0, q0, rwD J q0, rwL J q0, iSg J w r a0, hf0 ▸ apRl J hf (zOm J),
      (dec_iff f q0).mpr hdec.symm, hq₀, mRD J q0, (rWI J q0 _).mpr rfl, mIg J w r a0, hiso0'⟩
    exact exF (((show E f pay ↔ E f (fS J (om J) w) ∧ ¬ IIWinsPlay f from mSp J _ _ f).mp (hwI f hf
      hfol)).2 hwin)
  · -- Player II has a winning strategy `tau`: play constant `a` for I and read II's odd moves!
    let C := fS J (om J) (two J)
    let constPlay : V → V → Prop := fun a f => E f (fS J (om J) w) ∧ (∀ k m : V, E k (om J) → BH E
      (adG J) k k m → RH E f m a) ∧ (∀ n s y : V, E n (om J) → ¬ EvO E (om J) n → Rst E f n s → RH
      E τ s y → RH E f n y)
    have hCPDef : FOD E 2 (fun zs => constPlay (zs 0) (zs 1)) := fA (fM z1 (fc (fS J (om J) w)))
      (fA (fU (fU (fI (fM z1 (fc (om J))) (fI (fAd J z1 z1 z0) (fR z3 z0 z2))))) (fU (fU (fU (fI
      (fM z2 (fc (om J))) (fI (fN (fEv (fc (om J)) z2)) (fI (fRs z4 z2 z1) (fI (fR (fc τ) z1 z0)
      (fR z4 z2 z0)))))))))
    have hcp_ex : ∀ a, E a w → ∃ f, constPlay a f := fun a ha => by
      let g := mR J (om J) w (R := fun _ y => y = a) (fQ z1 (fc a))
      have hgf : Fn E g (om J) w := fnMk J _ (fun _ _ => ⟨a, ha, rfl⟩) (fun _ _ _ _ _ _ h₁ h₂ =>
        h₁.trans h₂.symm)
      obtain ⟨f, hf, hfol, hev⟩ := pl2 J hτ hgf
      refine ⟨f, (mFs J _ w f).mpr hf, fun k m hk hd => ?_, fun n s y hn ho hs hτy => ?_⟩
      · rw [(bAd J hk hk m).mp hd]; change RH E f (dbl J k) a
        rw [rAp J hf (dbO J hk), hev k hk]
        exact (apEq J hgf hk ((rMk J _ w _ k a).mpr ⟨hk, ha, rfl⟩)).symm
      · rw [(isRestriction_iff J f n s).mp hs] at hτy
        rw [rAp J hf hn, hfol n hn ho, apEq J hτ (resFunc_mem_oddSeq J hf hn ho) hτy]
    have hcp_uniq : ∀ a f1 f2, constPlay a f1 → constPlay a f2 → f1 = f2 := by
      intro a f1 f2 ⟨hf₁, he₁, ho1⟩ ⟨hf2, he2, ho2⟩; have h₁ := (mFs J _ w f1).mp hf₁
      have h₂ := (mFs J _ w f2).mp hf2
      have hall := omD J (P := fun m => ∀ k : V, E k m → ∃ y : V, RH E f1 k y ∧ RH E f2 k y) (fU
        (fI (fM z0 z1) (fX (fA (fR (fc f1) z1 z0) (fR (fc f2) z1 z0))))) (fun k hk => exF
        (not_mem_emp J k hk))
        (fun m hm ih k hkm => by
          have hko := mOm J (sOm J hm) hkm
          rcases (mSc J m k).mp hkm with hlt | rfl
          · exact ih k hlt
          · by_cases hkev : EvO E (om J) k
            · obtain ⟨q, hq, rfl⟩ := half_of_even J hkev
              have hd := (bAd J hq hq _).mpr rfl; exact ⟨a, he₁ q _ hq hd, he2 q _ hq hd⟩
            · have hsub : Sub E k (om J) := fun j hj => mOm J hko hj
              have hre : rF J f1 k = rF J f2 k :=
                fnX J (fnRs J h₁ hsub) (fnRs J h₂ hsub) fun j hj => by
                  obtain ⟨y, r1, r2⟩ := ih j hj
                  rw [apRs J h₁ hsub hj, apRs J h₂ hsub hj, apEq J h₁ (hsub j hj) r1, apEq J h₂
                    (hsub j hj) r2]
              let y := aP J τ (rF J f1 k); have hτr := apRl J hτ (resFunc_mem_oddSeq J h₁ hko hkev)
              exact ⟨y, ho1 k _ y hko hkev (isRestriction_resFunc J f1 k) hτr, ho2 k _ y hko hkev
                (isRestriction_resFunc J f2 k) (hre ▸ hτr)⟩)
      refine fnX J h₁ h₂ fun k hk => ?_
      obtain ⟨y, r1, r2⟩ := hall (sC J k) (sOm J hk) k ((mSc J k k).mpr (.inr rfl))
      exact (apEq J h₁ hk r1).trans (apEq J h₂ hk r2).symm
    let code := mR J w C (R := fun a x => ∃ f : V, constPlay a f ∧ ∀ k d m : V, E k (om J) → BH E
      (adG J) k k d → ScS E d m → ((RH E f m w₁ ∧ RH E x k (one J)) ∨ (¬ RH E f m w₁ ∧ RH E x k (eM
      J)))) (fX (fA (fS2 hCPDef z1 z0) (fU (fU (fU (fI (fM z2 (fc (om J))) (fI (fAd J z2 z2 z1) (fI
      (fSc z1 z0) (fO (fA (fR z3 z0 (fc w₁)) (fR z5 z2 (fc (one J)))) (fA (fN (fR z3 z0 (fc w₁)))
      (fR z5 z2 (fc (eM J)))))))))))))
    have hcf : Fn E code w C := fnMk J _
      (fun a ha => by
        obtain ⟨f, hcp⟩ := hcp_ex a ha
        let x := mR J (om J) (two J) (R := fun k b => ∃ d m : V, BH E (adG J) k k d ∧ ScS E d m ∧
          ((RH E f m w₁ ∧ b = one J) ∨ (¬ RH E f m w₁ ∧ b = eM J))) (fX (fX (fA (fAd J z2 z2 z1)
          (fA (fSc z1 z0) (fO (fA (fR (fc f) z0 (fc w₁)) (fQ z3 (fc (one J)))) (fA (fN (fR (fc f)
          z0 (fc w₁))) (fQ z3 (fc (eM J)))))))))
        have hxf : Fn E x (om J) (two J) := fnMk J _
          (fun k hk => by
            by_cases hr : RH E f (dbl1 J k) w₁
            · exact ⟨one J, one_mem_two J, dbl J k, dbl1 J k, (bAd J hk hk _).mpr rfl, mSc J _,
                .inl ⟨hr, rfl⟩⟩
            · exact ⟨eM J, zero_mem_two J, dbl J k, dbl1 J k, (bAd J hk hk _).mpr rfl, mSc J _,
                .inr ⟨hr, rfl⟩⟩)
          (fun k _ _ hk _ _ ⟨d₁, m₁, hd₁, hs₁, o1⟩ ⟨d2, m₂, hd2, hs₂, o2⟩ => by
            rw [(scI J d₁ m₁).mp hs₁, (bAd J hk hk d₁).mp hd₁] at o1
            rw [(scI J d2 m₂).mp hs₂, (bAd J hk hk d2).mp hd2] at o2
            rcases o1 with ⟨hr, rfl⟩ | ⟨hnr, rfl⟩ <;> rcases o2 with ⟨hr₂, rfl⟩ | ⟨hnr2, rfl⟩
            · rfl
            · exact exF (hnr2 hr)
            · exact exF (hnr hr₂)
            · rfl)
        refine ⟨x, (mFs J _ _ x).mpr hxf, f, hcp, fun k d m hk hd hs => ?_⟩
        by_cases hr : RH E f m w₁
        · exact .inl ⟨hr, (rMk J _ _ _ k _).mpr ⟨hk, one_mem_two J, d, m, hd, hs, .inl ⟨hr, rfl⟩⟩⟩
        · exact .inr ⟨hr, (rMk J _ _ _ k _).mpr ⟨hk, zero_mem_two J, d, m, hd, hs, .inr ⟨hr,
            rfl⟩⟩⟩)
      (fun a x1 x2 _ hx₁ hx2 ⟨f1, hcp1, h₁⟩ ⟨f2, hcp2, h₂⟩ => by
        have hfe := hcp_uniq a f1 f2 hcp1 hcp2; subst hfe; have hf₁ := (mFs J _ _ x1).mp hx₁
        have hf2 := (mFs J _ _ x2).mp hx2
        refine fnX J hf₁ hf2 fun k hk => ?_
        have hd := (bAd J hk hk _).mpr rfl; have hs := mSc J (dbl J k)
        rcases h₁ k _ _ hk hd hs with ⟨hr, rx1⟩ | ⟨hnr, rx1⟩ <;>
          rcases h₂ k _ _ hk hd hs with ⟨hr₂, rx2⟩ | ⟨hnr2, rx2⟩
        · exact (apEq J hf₁ hk rx1).trans (apEq J hf2 hk rx2).symm
        · exact exF (hnr2 hr)
        · exact exF (hnr hr₂)
        · exact (apEq J hf₁ hk rx1).trans (apEq J hf2 hk rx2).symm)
    have hwin_of : ∀ {a f}, constPlay a f → OIs E (rwD J (mkDec f)) (rwL J (mkDec f)) (iSg J w r a)
      r := by
      intro a f hcp; have hf := (mFs J _ w f).mp hcp.1
      have hfol : Fl2 J τ f := fun n hn ho => apEq J hf hn (hcp.2.2 n _ _ hn ho
        (isRestriction_resFunc J f n) (apRl J hτ (resFunc_mem_oddSeq J hf hn ho)))
      have hwin : IIWinsPlay f := byC fun hnw => hwII f hf hfol ((mSp J _ _ f).mpr ⟨hcp.1, hnw⟩)
      rcases hwin with ⟨a', q, d, s, seg, hfa', hdec, _, hd, hs, hseg, hiso⟩
      have hf0 := hcp.2.1 (eM J) (eM J) (zOm J) ((bAd J (zOm J) (zOm J) _).mpr (dbl_zero J).symm)
      have hae : a' = a := (hf.2 _ (zOm J)).2 a' a hfa' hf0; rw [hae] at hseg
      have hqe : q = mkDec f := (dec_iff f q).mp hdec; subst hqe; rw [(rDI J _ d).mp hd] at hs hiso
      rw [(rWI J _ s).mp hs] at hiso
      have hse : seg = iSg J w r a := J.1 seg _ fun z => (hseg z).trans (mIg J w r a z).symm
      exact hse ▸ hiso
    refine ⟨code, hcf, fun a1 a2 x ha1 ha2 hr₁ hr₂ => ?_⟩
    rcases (rMk J w C _ a1 x).mp hr₁ with ⟨_, hx, f1, hcp1, hb1⟩
    rcases ((rMk J w C _ a2 x).mp hr₂).2.2 with ⟨f2, hcp2, hb2⟩
    have hxf := (mFs J _ _ x).mp hx
    have hdeq : mkDec f1 = mkDec f2 := by
      have hiff : ∀ k, E k (om J) → (RH E f1 (dbl1 J k) w₁ ↔
          RH E f2 (dbl1 J k) w₁) := fun k hk => by
        have hd := (bAd J hk hk _).mpr rfl; have hs := mSc J (dbl J k)
        rcases hb1 k _ _ hk hd hs with ⟨r1, x1⟩ | ⟨n1, x1⟩ <;>
          rcases hb2 k _ _ hk hd hs with ⟨r2, x2⟩ | ⟨n2, x2⟩
        · exact ⟨fun _ => r2, fun _ => r1⟩
        · exact exF (zero_ne_one J ((hxf.2 k hk).2 _ _ x2 x1))
        · exact exF (zero_ne_one J ((hxf.2 k hk).2 _ _ x1 x2))
        · exact ⟨fun h => exF (n1 h), fun h => exF (n2 h)⟩
      refine J.1 _ _ fun p => ?_
      refine (mSp J _ _ p).trans ((mSp J _ _ p).trans ?_).symm
      exact and_congr_right fun hpc =>
        ⟨fun ⟨i, j, k, d, m, hi, hj, hp, hk, hd, hm, hr⟩ => by
            have hko : E k (om J) := apEq J hnp.1.1 hpc hk ▸ apMm J hnp.1.1 hpc
            have hme : m = dbl1 J k := ((scI J d m).mp hm).trans (congrArg (sC J) ((bAd J hko hko
              d).mp hd))
            exact ⟨i, j, k, d, m, hi, hj, hp, hk, hd, hm, hme.symm ▸ (hiff k hko).mpr (hme ▸ hr)⟩,
          fun ⟨i, j, k, d, m, hi, hj, hp, hk, hd, hm, hr⟩ => by
            have hko : E k (om J) := apEq J hnp.1.1 hpc hk ▸ apMm J hnp.1.1 hpc
            have hme : m = dbl1 J k := ((scI J d m).mp hm).trans (congrArg (sC J) ((bAd J hko hko
              d).mp hd))
            exact ⟨i, j, k, d, m, hi, hj, hp, hk, hd, hm, hme.symm ▸ (hiff k hko).mp (hme ▸ hr)⟩⟩
    have hi1 := hwin_of hcp1; have hi₂ := hdeq ▸ hwin_of hcp2
    exact oiU J hwo ha1 ha2 (oiT J (oiS J hi1) hi₂)
private def BPr (J : ZM E) (s x : V) : Prop := ∃ n : V, E n (om J) ∧ Fn E s n (two J) ∧ Rst E x n s
private lemma fBP (J : ZM E) {k : ℕ} {s x : (Fin k → V) → V} (hs : FOT k s) (hx : FOT k x) : FOD E
  k (fun xs => BPr J (s xs) (x xs)) := fBX (fc (om J)) (fA (fFn hs.wk z0 (fc (two J))) (fRs hx.wk
  z0 hs.wk))
private lemma isBinPrefix_iff (J : ZM E) {s n x : V} (hn : E n (om J)) (hs : Fn E s n (two J)) (hx
  : Fn E x (om J) (two J)) : BPr J s x ↔ ∀ k : V, E k n → aP J x k = aP J s k := by
  have hsub : Sub E n (om J) := fun k hk => mOm J hn hk
  refine ⟨fun ⟨n', hn', hs', hres⟩ k hk => ?_, fun hall => ⟨n, hn, hs, ?_⟩⟩
  · have hne := seqLen_unique J hn' hn hs' hs; subst hne
    have hse := (isRestriction_iff J x n' s).mp hres; rw [hse, apRs J hx hsub hk]
  · refine (isRestriction_iff J x n s).mpr (fnX J hs (fnRs J hx hsub) fun k hk => ?_)
    rw [apRs J hx hsub hk, hall k hk]
private def IsAppendBin (J : ZM E) (s t u : V) : Prop := ∃ m n len : V, E m (om J) ∧ E n (om J) ∧
  Fn E s m (two J) ∧ Fn E t n (two J) ∧ BH E (adG J) m n len ∧ Fn E u len (two J) ∧ (∀ k b : V, E k
  m → RH E s k b → RH E u k b) ∧ (∀ j k b : V, E j n → BH E (adG J) m j k → RH E t j b → RH E u k
  b)
private lemma fo_isAppendBin (J : ZM E) {k : ℕ} {s t u : (Fin k → V) → V} (hs : FOT k s) (ht : FOT
  k t) (hu : FOT k u) : FOD E k (fun xs => IsAppendBin J (s xs) (t xs) (u xs)) := fX (fX (fX (fA
  (fM z2 (fc (om J))) (fA (fM z1 (fc (om J))) (fA (fFn hs.wk.wk.wk z2 (fc (two J))) (fA (fFn
  ht.wk.wk.wk z1 (fc (two J))) (fA (fAd J z2 z1 z0) (fA (fFn hu.wk.wk.wk z0 (fc (two J))) (fA (fU
  (fU (fI (fM z1 z4) (fI (fR hs.wk.wk.wk.wk.wk z1 z0) (fR hu.wk.wk.wk.wk.wk z1 z0))))) (fU (fU (fU
  (fI (fM z2 z4) (fI (fAd J z5 z2 z1) (fI (fR ht.wk.wk.wk.wk.wk.wk z2 z0) (fR hu.wk.wk.wk.wk.wk.wk
  z1 z0))))))))))))))))
private lemma isAppendBin_iff (J : ZM E) {s m t n : V} (hm : E m (om J)) (hn : E n (om J)) (hs : Fn
  E s m (two J)) (ht : Fn E t n (two J)) (u : V) : IsAppendBin J s t u ↔ u = apS J (two J) s m t n
  := by
  have haf := isFunc_appendSeq J hm hn hs ht
  refine ⟨fun ⟨m', n', len, hm', hn', hs', ht', hlen, hu, hl, hr⟩ => ?_, fun hue => ?_⟩
  · have hme := seqLen_unique J hm' hm hs' hs; subst hme
    have hne := seqLen_unique J hn' hn ht' ht; subst hne; rw [(bAd J hm' hn' len).mp hlen] at hu
    refine fnX J hu haf fun k hk => ?_
    have hko := mOm J (adO J hm' hn') hk
    rcases omC J hko hm' with hlt | heq | hlt
    · rw [app_appendSeq_left J hm' hn' hs ht hlt]
      exact apEq J hu hk (hl k _ hlt (apRl J hs hlt))
    · obtain ⟨j, hj, hke⟩ := exists_addN_of_le J hm' hko (.inl heq.symm)
      have hjn : E j n' := by
        rcases omC J hj hn' with h | rfl | h
        · exact h
        · rw [hke] at hk; exact exF (omI J (adO J hm' hn') hk)
        · have := adL J hm' hn' hj h; rw [← hke] at this
          exact exF (omI J hko (omT J hko hk this))
      subst hke; rw [app_appendSeq_right J hm' hn' hs ht hjn]
      exact apEq J hu hk (hr j _ _ hjn ((bAd J hm' hj _).mpr rfl) (apRl J ht hjn))
    · obtain ⟨j, hj, hke⟩ := exists_addN_of_le J hm' hko (.inr hlt)
      have hjn : E j n' := by
        rcases omC J hj hn' with h | rfl | h
        · exact h
        · rw [hke] at hk; exact exF (omI J (adO J hm' hn') hk)
        · have := adL J hm' hn' hj h; rw [← hke] at this
          exact exF (omI J hko (omT J hko hk this))
      subst hke; rw [app_appendSeq_right J hm' hn' hs ht hjn]
      exact apEq J hu hk (hr j _ _ hjn ((bAd J hm' hj _).mpr rfl) (apRl J ht hjn))
  · subst hue
    refine ⟨m, n, aN J m n, hm, hn, hs, ht, (bAd J hm hn _).mpr rfl, haf, fun k b hk hsb => ?_, fun
      j k b hj hjk htb => ?_⟩
    · have hk' : E k (aN J m n) := (le_addN_right J hm hn).elim (fun h => h ▸ hk) (fun h => omT J
        (adO J hm hn) hk h)
      rw [rAp J haf hk', app_appendSeq_left J hm hn hs ht hk, apEq J hs hk hsb]
    · rw [(bAd J hm (mOm J hn hj) k).mp hjk]
      rw [rAp J haf (adL J hm (mOm J hn hj) hn hj), app_appendSeq_right J hm hn hs ht hj, apEq J ht
        hj htb]
private def DavisStep (J : ZM E) (j mv prev next : V) : Prop := (EvO E (om J) j ∧ ∃ t : V, E t (fSq
  J (two J)) ∧ RH E (bCd J) t mv ∧ IsAppendBin J prev t next) ∨ (¬ EvO E (om J) j ∧ ∃ len b : V, E
  len (om J) ∧ Fn E prev len (two J) ∧ ((mv = one J ∧ b = one J) ∨ (mv ≠ one J ∧ b = eM J)) ∧ Snc E
  prev len b next)
private lemma fo_davisStep (J : ZM E) {k : ℕ} {j mv p nx : (Fin k → V) → V} (hj : FOT k j) (hm :
  FOT k mv) (hp : FOT k p) (hn : FOT k nx) : FOD E k (fun xs => DavisStep J (j xs) (mv xs) (p xs)
  (nx xs)) := fO (fA (fEv (fc (om J)) hj) (fBX (fc (fSq J (two J))) (fA (fR (fc (bCd J)) z0 hm.wk)
  (fo_isAppendBin J hp.wk z0 hn.wk)))) (fA (fN (fEv (fc (om J)) hj)) (fX (fX (fA (fM z1 (fc (om
  J))) (fA (fFn hp.wk.wk z1 (fc (two J))) (fA (fO (fA (fQ hm.wk.wk (fc (one J))) (fQ z0 (fc (one
  J)))) (fA (fNe hm.wk.wk (fc (one J))) (fQ z0 (fc (eM J))))) (fo_isSnoc hp.wk.wk z1 z0
  hn.wk.wk)))))))
private noncomputable def dNx (J : ZM E) (j mv prev : V) : V := if EvO E (om J) j then
    let t := aP J (iF J (bCd J) (fSq J (two J)) (om J)) mv
    apS J (two J) prev (sLn J (two J) prev) t (sLn J (two J) t)
  else snoc J prev (sLn J (two J) prev) (if mv = one J then one J else eM J)
private lemma davisStep_iff (J : ZM E) {j mv prev : V} (hj : E j (om J)) (hmv : E mv (om J)) (hp :
  E prev (fSq J (two J))) (next : V) : DavisStep J j mv prev next ↔ next = dNx J j mv prev := by
  have hbc := bjB J; have hinv := bjI J hbc
  rcases seqLen_spec J hp with ⟨hlp, hfp⟩
  by_cases hev : EvO E (om J) j
  · unfold dNx; rw [if_pos hev]
    let t := aP J (iF J (bCd J) (fSq J (two J)) (om J)) mv
    have htm : E t (fSq J (two J)) := apMm J hinv.1.1 hmv
    have htr : RH E (bCd J) t mv := ((rMk J _ _ _ mv t).mp (apRl J hinv.1.1 hmv)).2.2
    rcases seqLen_spec J htm with ⟨hlt, hft⟩
    refine ⟨fun h => ?_, fun hne => .inl ⟨hev, t, htm, htr, (isAppendBin_iff J hlp hlt hfp hft
      next).mpr hne⟩⟩
    rcases h with ⟨_, t', ht'm, ht'r, hap⟩ | ⟨ho, _⟩
    · have hte := hbc.1.2 t' t mv ht'm htm ht'r htr; subst hte
      exact (isAppendBin_iff J hlp hlt hfp hft next).mp hap
    · exact exF (ho hev)
  · have _ := hj
    unfold dNx; rw [if_neg hev]; let b := if mv = one J then one J else eM J
    refine ⟨fun h => ?_, fun hne => .inr ⟨hev, sLn J (two J) prev, b, hlp, hfp, ?_, (snI J _ _ b
      next).mpr hne⟩⟩
    · rcases h with ⟨hev', _⟩ | ⟨_, len, b', hlen, hfp', hbo, hsn⟩
      · exact exF (hev hev')
      · have hle := seqLen_unique J hlen hlp hfp' hfp; subst hle
        have hbe : b' = b := by
          rcases hbo with ⟨hm1, rfl⟩ | ⟨hmn1, rfl⟩
          · dsimp only [b]; rw [if_pos hm1]
          · dsimp only [b]; rw [if_neg hmn1]
        subst hbe; exact (snI J _ _ _ next).mp hsn
    · by_cases hm1 : mv = one J
      · exact .inl ⟨hm1, if_pos hm1⟩
      · exact .inr ⟨hm1, if_neg hm1⟩
private lemma davisNext_mem (J : ZM E) {j mv prev : V} (hj : E j (om J)) (hmv : E mv (om J)) (hp :
  E prev (fSq J (two J))) : E (dNx J j mv prev) (fSq J (two J)) := by
  have _ := hj
  rcases seqLen_spec J hp with ⟨hlp, hfp⟩
  unfold dNx; by_cases hev : EvO E (om J) j
  · rw [if_pos hev]
    have htm := apMm J (bjI J (bjB J)).1.1 hmv
    rcases seqLen_spec J htm with ⟨hlt, hft⟩
    exact (mSq J _ _).mpr ⟨_, adO J hlp hlt, isFunc_appendSeq J hlp hlt hfp hft⟩
  · rw [if_neg hev]
    have hbm : E (if mv = one J then one J else eM J) (two J) := by
      by_cases h : mv = one J
      · rw [if_pos h]; exact one_mem_two J
      · rw [if_neg h]; exact zero_mem_two J
    exact (mSq J _ _).mpr ⟨_, sOm J hlp, isFunc_snoc J hlp hfp hbm⟩
private lemma davisNext_extends (J : ZM E) {j mv prev : V} (hj : E j (om J)) (hmv : E mv (om J))
  (hp : E prev (fSq J (two J))) :
    let nx := dNx J j mv prev
    (sLn J (two J) prev = sLn J (two J) nx ∨ E (sLn J (two J) prev) (sLn J (two J) nx)) ∧
    ∀ k : V, E k (sLn J (two J) prev) → aP J nx k = aP J prev k := by
  have _ := hj
  rcases seqLen_spec J hp with ⟨hlp, hfp⟩
  by_cases hev : EvO E (om J) j
  · have hnx : dNx J j mv prev = _ := if_pos hev
    have htm := apMm J (bjI J (bjB J)).1.1 hmv
    rcases seqLen_spec J htm with ⟨hlt, hft⟩
    have hlen := seqLen_eq J (adO J hlp hlt) (isFunc_appendSeq J hlp hlt hfp hft)
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hnx, hlen]; exact le_addN_right J hlp hlt
    · rw [hnx]; exact app_appendSeq_left J hlp hlt hfp hft hk
  · have hnx : dNx J j mv prev = _ := if_neg hev
    have hbm : E (if mv = one J then one J else eM J) (two J) := by
      by_cases h : mv = one J
      · rw [if_pos h]; exact one_mem_two J
      · rw [if_neg h]; exact zero_mem_two J
    have hlen := seqLen_eq J (sOm J hlp) (isFunc_snoc J hlp hfp hbm)
    refine ⟨?_, fun k hk => ?_⟩
    · rw [hnx, hlen]; exact .inr ((mSc J _ _).mpr (.inr rfl))
    · rw [hnx]; exact app_snoc_lt J hlp hfp hbm hk
private lemma davisTrace_exists (J : ZM E) {f : V} (hf : Fn E f (om J) (om J)) : ∃ tr : V, Fn E tr
  (om J) (fSq J (two J)) ∧ aP J tr (eM J) = eM J ∧ ∀ j : V, E j (om J) → aP J tr (sC J j) = dNx J j
  (aP J f j) (aP J tr j) := by
  obtain ⟨tr, htr, h0, hst⟩ := omR J (fSq J (two J)) (eM J) (emp_mem_finSeq J _) (H := fun j p nx
    => ∃ mv : V, RH E f j mv ∧ DavisStep J j mv p nx) (fX (fA (fR (fc f) z1 z0) (fo_davisStep J z1
    z0 z2 z3))) (fun j p hj hp => ⟨dNx J j (aP J f j) p, davisNext_mem J hj (apMm J hf hj) hp, aP J
    f j, apRl J hf hj, (davisStep_iff J hj (apMm J hf hj) hp _).mpr rfl⟩)
    (fun j p n1 n2 hj hp _ _ ⟨m₁, r1, d₁⟩ ⟨m₂, r2, d2⟩ => by
      have hme := (hf.2 j hj).2 m₁ m₂ r1 r2; subst hme; have hmm := apEq J hf hj r1 ▸ apMm J hf hj
      exact ((davisStep_iff J hj hmm hp n1).mp d₁).trans ((davisStep_iff J hj hmm hp n2).mp
        d2).symm)
  refine ⟨tr, htr, h0, fun j hj => ?_⟩
  rcases hst j hj with ⟨mv, hr, hd⟩
  rw [← apEq J hf hj hr] at hd; exact (davisStep_iff J hj (apMm J hf hj) (apMm J htr hj) _).mp hd
private def DSt (J : ZM E) (q n u : V) : Prop := E n (om J) ∧ Fn E q n (om J) ∧ ∃ tr : V, E tr (fS
  J (om J) (fSq J (two J))) ∧ RH E tr (eM J) (eM J) ∧ (∀ j sj mv p nx : V, E j n → ScS E j sj → RH
  E q j mv → RH E tr j p → DavisStep J j mv p nx → RH E tr sj nx) ∧ RH E tr n u
private lemma fDS (J : ZM E) {k : ℕ} {q n u : (Fin k → V) → V} (hq : FOT k q) (hn : FOT k n) (hu :
  FOT k u) : FOD E k (fun xs => DSt J (q xs) (n xs) (u xs)) := fA (fM hn (fc (om J))) (fA (fFn hq
  hn (fc (om J))) (fBX (fc (fS J (om J) (fSq J (two J)))) (fA (fR z0 (fc (eM J)) (fc (eM J))) (fA
  (fU (fU (fU (fU (fU (fI (fM z4 hn.wk.wk.wk.wk.wk.wk) (fI (fSc z4 z3) (fI (fR hq.wk.wk.wk.wk.wk.wk
  z4 z2) (fI (fR z5 z4 z1) (fI (fo_davisStep J z4 z2 z1 z0) (fR z5 z3 z0))))))))))) (fR z0 hn.wk
  hu.wk)))))
private lemma isDavisStem_trace (J : ZM E) {f tr : V} (hf : Fn E f (om J) (om J)) (htr : Fn E tr
  (om J) (fSq J (two J))) (h0 : aP J tr (eM J) = eM J) (hst : ∀ j, E j (om J) → aP J tr (sC J j) =
  dNx J j (aP J f j) (aP J tr j)) {n : V} (hn : E n (om J)) (u : V) : DSt J (rF J f n) n u ↔ u = aP
  J tr n := by
  have hsub : Sub E n (om J) := fun j hj => mOm J hn hj
  have hrf := fnRs J hf hsub
  refine ⟨fun ⟨_, _, tr', htr'm, h0', hst', hnu⟩ => ?_, fun hue => ⟨hn, hrf, tr, (mFs J _ _ tr).mpr
    htr, (rAp J htr (zOm J)).mpr h0.symm, fun j sj mv p nx hj hsj hmv hp hd => ?_, hue ▸ apRl J htr
    hn⟩⟩
  · have htr' := (mFs J _ _ tr').mp htr'm
    obtain ⟨w, r1, r2⟩ := omD J (P := fun k => (k = n ∨ E k n) → ∃ w : V, RH E tr' k w ∧ RH E tr k
      w) (fI (fO (fQ z0 (fc n)) (fM z0 (fc n))) (fX (fA (fR (fc tr') z1 z0) (fR (fc tr) z1 z0))))
      (fun _ => ⟨eM J, h0', (rAp J htr (zOm J)).mpr h0.symm⟩)
      (fun j hj ih hjn => by
        have hlt : E j n := hjn.elim (fun he => he ▸ (mSc J j j).mpr (.inr rfl)) (fun h => omT J hn
          ((mSc J j j).mpr (.inr rfl)) h)
        obtain ⟨p, rp1, rp2⟩ := ih (.inr hlt); have hpe := (apEq J htr hj rp2).symm
        let nx := aP J tr (sC J j)
        have hds : DavisStep J j (aP J f j) p nx := (davisStep_iff J hj (apMm J hf hj) (hpe ▸ apMm
          J htr hj) nx).mpr (hpe ▸ hst j hj)
        have hrmv : RH E (rF J f n) j (aP J f j) := (rel_resFunc J f n j _).mpr ⟨hlt, apRl J hf hj⟩
        exact ⟨nx, hst' j _ _ p nx hlt (mSc J j) hrmv rp1 hds, apRl J htr (sOm J hj)⟩) n hn (.inl
          rfl)
    exact (apEq J htr' hn hnu).symm.trans ((apEq J htr' hn r1).trans (apEq J htr hn r2).symm)
  · rw [(scI J j sj).mp hsj]
    have hjo := hsub j hj; have hmve := apEq J hf hjo ((rel_resFunc J f n j mv).mp hmv).2
    have hpe := apEq J htr hjo hp; rw [← hmve, ← hpe] at hd
    have hnxe := (davisStep_iff J hjo (apMm J hf hjo) (apMm J htr hjo) nx).mp hd
    rw [hnxe, ← hst j hjo]; exact apRl J htr (sOm J hjo)
private lemma davisStem_of_finSeq (J : ZM E) {q n : V} (hn : E n (om J)) (hq : Fn E q n (om J)) : ∃
  u : V, E u (fSq J (two J)) ∧ ∀ v : V, DSt J q n v ↔ v = u := by
  let f := mR J (om J) (om J) (R := fun j y => (E j n ∧ RH E q j y) ∨ (¬ E j n ∧ y = eM J)) (fO (fA
    (fM z0 (fc n)) (fR (fc q) z0 z1)) (fA (fN (fM z0 (fc n))) (fQ z1 (fc (eM J)))))
  have hf : Fn E f (om J) (om J) := fnMk J _
    (fun j _ => by
      by_cases hj : E j n
      · exact ⟨aP J q j, apMm J hq hj, .inl ⟨hj, apRl J hq hj⟩⟩
      · exact ⟨eM J, zOm J, .inr ⟨hj, rfl⟩⟩)
    (fun j y1 y2 _ _ _ o1 o2 => by
      rcases o1 with ⟨hj, r1⟩ | ⟨hnj, rfl⟩ <;> rcases o2 with ⟨hj2, r2⟩ | ⟨hnj2, rfl⟩
      · exact (hq.2 j hj).2 y1 y2 r1 r2
      · exact exF (hnj2 hj)
      · exact exF (hnj hj2)
      · rfl)
  have hsub : Sub E n (om J) := fun j hj => mOm J hn hj
  have hre : rF J f n = q := fnX J (fnRs J hf hsub) hq fun j hj => by
    rw [apRs J hf hsub hj]
    exact apEq J hf (hsub j hj) ((rMk J _ _ _ j _).mpr ⟨hsub j hj, apMm J hq hj, .inl ⟨hj, apRl J
      hq hj⟩⟩)
  obtain ⟨tr, htr, h0, hst⟩ := davisTrace_exists J hf
  exact ⟨aP J tr n, apMm J htr hn, fun v => hre ▸ isDavisStem_trace J hf htr h0 hst hn v⟩
private lemma dTr (J : ZM E) {f tr : V} (hf : Fn E f (om J) (om J)) (htr : Fn E tr (om J) (fSq J
  (two J))) (h0 : aP J tr (eM J) = eM J) (hst : ∀ j, E j (om J) → aP J tr (sC J j) = dNx J j (aP J
  f j) (aP J tr j)) : (∀ i j, E i (om J) → E j (om J) → (i = j ∨ E i j) → (sLn J (two J) (aP J tr
  i) = sLn J (two J) (aP J tr j) ∨ E (sLn J (two J) (aP J tr i)) (sLn J (two J) (aP J tr j))) ∧ ∀
  k, E k (sLn J (two J) (aP J tr i)) → aP J (aP J tr j) k = aP J (aP J tr i) k) ∧ (∀ m, E m (om J)
  → E m (sLn J (two J) (aP J tr (dbl J (sC J m))))) ∧ (∃ x : V, Fn E x (om J) (two J) ∧ ∀ j, E j
  (om J) → BPr J (aP J tr j) x) := by
  let _ := h0
  have hmono : ∀ i j, E i (om J) → E j (om J) → (i = j ∨ E i j) → (sLn J (two J) (aP J tr i) = sLn
    J (two J) (aP J tr j) ∨ E (sLn J (two J) (aP J tr i)) (sLn J (two J) (aP J tr j))) ∧ ∀ k, E k
    (sLn J (two J) (aP J tr i)) → aP J (aP J tr j) k = aP J (aP J tr i) k := by
    intro i j hi hj hij; let ui := aP J tr i; let li := sLn J (two J) ui
    have hli := (seqLen_spec J (apMm J htr hi)).1
    have hind := omD J (P := fun r => (i = r ∨ E i r) → ∀ ur lr : V, RH E tr r ur → E lr (om J) →
      Fn E ur lr (two J) → (li = lr ∨ E li lr) ∧ ∀ k b : V, E k li → RH E ui k b → RH E ur k b) (fI
      (fO (fQ (fc i) z0) (fM (fc i) z0)) (fU (fU (fI (fR (fc tr) z2 z1) (fI (fM z0 (fc (om J))) (fI
      (fFn z1 z0 (fc (two J))) (fA (fO (fQ (fc li) z0) (fM (fc li) z0)) (fU (fU (fI (fM z1 (fc li))
      (fI (fR (fc ui) z1 z0) (fR z3 z1 z0))))))))))))
      (fun h => by
        rcases h with rfl | h
        · intro ur lr hur hlr hfur
          have hue := apEq J htr hi hur; subst hue; have hle := seqLen_eq J hlr hfur
          exact ⟨.inl hle, fun _ _ _ hb => hb⟩
        · exact exF (not_mem_emp J i h))
      (fun r hr ih hir ur lr hur hlr hfur => by
        rcases hir with he | hlt
        · subst he
          have hue := apEq J htr hi hur; subst hue
          exact ⟨.inl (seqLen_eq J hlr hfur), fun _ _ _ hb => hb⟩
        · have hir' : i = r ∨ E i r := (mSc J r i).mp hlt |>.symm
          have hpr := apMm J htr hr
          rcases seqLen_spec J hpr with ⟨hlpr, hfpr⟩
          obtain ⟨hle1, hag1⟩ := ih hir' _ _ (apRl J htr hr) hlpr hfpr
          have hure : ur = dNx J r (aP J f r) (aP J tr r) := (apEq J htr (sOm J hr) hur).symm.trans
            (hst r hr)
          subst hure; have ⟨hle2, hag2⟩ := davisNext_extends J hr (apMm J hf hr) hpr
          rw [seqLen_eq J hlr hfur] at hle2
          have hle : li = lr ∨ E li lr := by
            rcases hle1 with h1 | h1 <;> rcases hle2 with h2 | h2
            · exact .inl (h1.trans h2)
            · exact .inr (h1 ▸ h2)
            · exact .inr (h2 ▸ h1)
            · exact .inr (omT J hlr h1 h2)
          refine ⟨hle, fun k b hkli huib => ?_⟩
          have hkpr : E k (sLn J (two J) (aP J tr r)) := hle1.elim (fun h => h ▸ hkli) (fun h =>
            omT J hlpr hkli h)
          have hklr : E k lr := hle.elim (fun h => h ▸ hkli) (fun h => omT J hlr hkli h)
          rw [rAp J hfur hklr, hag2 k hkpr, apEq J hfpr hkpr (hag1 k b hkli huib)]) j hj hij
    rcases seqLen_spec J (apMm J htr hj) with ⟨hlj, hfj⟩
    rcases seqLen_spec J (apMm J htr hi) with ⟨_, hfi⟩
    have _ := hli; obtain ⟨hle, hag⟩ := hind _ _ (apRl J htr hj) hlj hfj
    refine ⟨hle, fun k hk => ?_⟩
    have hkj : E k (sLn J (two J) (aP J tr j)) := hle.elim (fun h => h ▸ hk) (fun h => omT J hlj hk
      h)
    exact apEq J hfj hkj (hag k _ hk (apRl J hfi hk))
  have hgrow : ∀ m, E m (om J) → E m (sLn J (two J) (aP J tr (dbl J (sC J m)))) := by
    have hstep2 : ∀ k, E k (om J) → E (sLn J (two J) (aP J tr (dbl J k)))
          (sLn J (two J) (aP J tr (dbl J (sC J k)))) := fun k hk => by
      have h1 := (davisNext_extends J (dbO J hk) (apMm J hf (dbO J hk)) (apMm J htr (dbO J hk))).1
      rw [← hst _ (dbO J hk)] at h1; have hd1 : sC J (dbl J k) = dbl1 J k := rfl; rw [hd1] at h1
      have hpr := apMm J htr (d1O J hk)
      rcases seqLen_spec J hpr with ⟨hlp, hfp⟩
      have h2 : aP J tr (dbl J (sC J k)) = snoc J (aP J tr (dbl1 J k)) (sLn J (two J) (aP J tr
        (dbl1 J k))) (if aP J f (dbl1 J k) = one J then one J else eM J) := by
        rw [dbl_succ J hk, hst _ (d1O J hk)]; unfold dNx; rw [if_neg (not_even_dbl1 J hk)]
      have hbm : E (if aP J f (dbl1 J k) = one J then one J else eM J) (two J) := by
        by_cases h : aP J f (dbl1 J k) = one J
        · rw [if_pos h]; exact one_mem_two J
        · rw [if_neg h]; exact zero_mem_two J
      have hlen2 : sLn J (two J) (aP J tr (dbl J (sC J k))) = sC J (sLn J (two J) (aP J tr (dbl1 J
        k))) := by
        rw [h2]; exact seqLen_eq J (sOm J hlp) (isFunc_snoc J hlp hfp hbm)
      rw [hlen2, mSc J]; exact h1.symm
    have hind := omD J (P := fun m => ∀ sm d u l : V, ScS E m sm → BH E (adG J) sm sm d → RH E tr d
      u → E l (om J) → Fn E u l (two J) → E m l) (fU (fU (fU (fU (fI (fSc z4 z3) (fI (fAd J z3 z3
      z2) (fI (fR (fc tr) z2 z1) (fI (fM z0 (fc (om J))) (fI (fFn z1 z0 (fc (two J))) (fM z4
      z0))))))))))
      (fun sm d u l hsm hd hu hl hfu => by
        rw [(scI J _ sm).mp hsm] at hd; rw [(bAd J (oOm J) (oOm J) d).mp hd] at hu
        have hue := apEq J htr (dbO J (oOm J)) hu; subst hue; have hlt := hstep2 (eM J) (zOm J)
        change E _ (sLn J (two J) (aP J tr (dbl J (one J)))) at hlt; rw [seqLen_eq J hl hfu] at hlt
        rcases om0 J (seqLen_spec J (apMm J htr (dbO J (zOm J)))).1
          with he | hpos
        · rw [he] at hlt; exact hlt
        · exact omT J hl hpos hlt)
      (fun m hm ih sm d u l hsm hd hu hl hfu => by
        have hsm1 := sOm J hm; have hsm2 := sOm J hsm1; rw [(scI J _ sm).mp hsm] at hd
        rw [(bAd J hsm2 hsm2 d).mp hd] at hu; have hue := apEq J htr (dbO J hsm2) hu; subst hue
        rcases seqLen_spec J (apMm J htr (dbO J hsm1)) with ⟨hl1, hf₁⟩
        have hml1 : E m (sLn J (two J) (aP J tr (dbl J (sC J m)))) := ih _ _ _ _ (mSc J m) ((bAd J
          hsm1 hsm1 _).mpr rfl) (apRl J htr (dbO J hsm1)) hl1 hf₁
        have hl1l : E (sLn J (two J) (aP J tr (dbl J (sC J m)))) l := by
          have := hstep2 (sC J m) hsm1; rwa [seqLen_eq J hl hfu] at this
        rcases omS J hm hl1 hml1 with h | h
        · exact omT J hl h hl1l
        · rw [← h] at hl1l; exact hl1l)
    intro m hm
    rcases seqLen_spec J (apMm J htr (dbO J (sOm J hm))) with ⟨hl, hfu⟩
    exact hind m hm _ _ _ _ (mSc J m) ((bAd J (sOm J hm) (sOm J hm) _).mpr rfl) (apRl J htr (dbO J
      (sOm J hm))) hl hfu
  refine ⟨hmono, hgrow, ?_⟩
  let x := mR J (om J) (two J) (R := fun m b => ∃ sm d u : V, ScS E m sm ∧ BH E (adG J) sm sm d ∧
    RH E tr d u ∧ RH E u m b) (fX (fX (fX (fA (fSc z3 z2) (fA (fAd J z2 z2 z1) (fA (fR (fc tr) z1
    z0) (fR z0 z3 z4)))))))
  have hxf : Fn E x (om J) (two J) := fnMk J _
    (fun m hm => by
      let d := dbl J (sC J m); have hd := dbO J (sOm J hm)
      rcases seqLen_spec J (apMm J htr hd) with ⟨_, hfu⟩
      have hmm := hgrow m hm
      exact ⟨aP J (aP J tr d) m, apMm J hfu hmm, sC J m, d, aP J tr d, mSc J m, (bAd J (sOm J hm)
        (sOm J hm) d).mpr rfl, apRl J htr hd, apRl J hfu hmm⟩)
    (fun m b1 b2 hm _ _ ⟨sm1, d₁, u1, hs₁, hd₁, hu1, hb1⟩ ⟨sm2, d2, u2, hs₂, hd2, hu2, hb2⟩ => by
      have hsm := sOm J hm; rw [(scI J m sm1).mp hs₁] at hd₁; rw [(scI J m sm2).mp hs₂] at hd2
      rw [(bAd J hsm hsm d₁).mp hd₁] at hu1; rw [(bAd J hsm hsm d2).mp hd2] at hu2
      have hd := dbO J hsm; have hue := (htr.2 _ hd).2 u1 u2 hu1 hu2; subst hue
      have hfu := (seqLen_spec J (apEq J htr hd hu1 ▸ apMm J htr hd)).2
      exact (hfu.2 m (apEq J htr hd hu1 ▸ hgrow m hm)).2 b1 b2 hb1 hb2)
  refine ⟨x, hxf, fun j hj => ?_⟩
  rcases seqLen_spec J (apMm J htr hj) with ⟨hlj, hfj⟩
  refine (isBinPrefix_iff J hlj hfj hxf).mpr fun m hm => ?_
  have hmo := mOm J hlj hm; let d := dbl J (sC J m); have hd := dbO J (sOm J hmo)
  rcases seqLen_spec J (apMm J htr hd) with ⟨_, hfd⟩
  have hxm : aP J x m = aP J (aP J tr d) m := apEq J hxf hmo ((rMk J _ _ _ m _).mpr ⟨hmo, apMm J
    hfd (hgrow m hmo), sC J m, d, aP J tr d, mSc J m, (bAd J (sOm J hmo) (sOm J hmo) d).mpr rfl,
    apRl J htr hd, apRl J hfd (hgrow m hmo)⟩)
  rw [hxm]
  rcases omC J hj hd with hlt | rfl | hlt
  · exact (hmono j d hj hd (.inr hlt)).2 m hm
  · rfl
  · exact ((hmono d j hd hj (.inr hlt)).2 m (hgrow m hmo)).symm
private def DOu (J : ZM E) (f x : V) : Prop := E x (fS J (om J) (two J)) ∧ ∀ j q u : V, E j (om J)
  → Rst E f j q → DSt J q j u → BPr J u x
private lemma fDO (J : ZM E) {k : ℕ} {f x : (Fin k → V) → V} (hf : FOT k f) (hx : FOT k x) : FOD E
  k (fun xs => DOu J (f xs) (x xs)) := fA (fM hx (fc (fS J (om J) (two J)))) (fU (fU (fU (fI (fM z2
  (fc (om J))) (fI (fRs hf.wk.wk.wk z2 z1) (fI (fDS J z1 z2 z0) (fBP J z0 hx.wk.wk.wk)))))))
private lemma davisOut_exists_unique (J : ZM E) {f : V} (hf : Fn E f (om J) (om J)) : (∃ x : V, DOu
  J f x) ∧ ∀ x1 x2 : V, DOu J f x1 → DOu J f x2 → x1 = x2 := by
  obtain ⟨tr, htr, h0, hst⟩ := davisTrace_exists J hf
  obtain ⟨_, hgrow, x, hxf, hpref⟩ := dTr J hf htr h0 hst
  have hxout : DOu J f x :=
    ⟨(mFs J _ _ x).mpr hxf, fun j q u hj hq hu => by
      rw [(isRestriction_iff J f j q).mp hq] at hu
      rw [(isDavisStem_trace J hf htr h0 hst hj u).mp hu]
      exact hpref j hj⟩
  refine ⟨⟨x, hxout⟩, fun x1 x2 ⟨hx₁, hp₁⟩ ⟨hx2, hp₂⟩ => ?_⟩
  have hf₁ := (mFs J _ _ x1).mp hx₁; have hf2 := (mFs J _ _ x2).mp hx2
  refine fnX J hf₁ hf2 fun m hm => ?_
  let d := dbl J (sC J m); have hd := dbO J (sOm J hm)
  have hds := (isDavisStem_trace J hf htr h0 hst hd _).mpr rfl
  rcases seqLen_spec J (apMm J htr hd) with ⟨hld, hfd⟩
  have h1 := (isBinPrefix_iff J hld hfd hf₁).mp (hp₁ d _ _ hd (isRestriction_resFunc J f d) hds) m
    (hgrow m hm)
  have h2 := (isBinPrefix_iff J hld hfd hf2).mp (hp₂ d _ _ hd (isRestriction_resFunc J f d) hds) m
    (hgrow m hm)
  exact h1.trans h2.symm
private lemma davis_perfect_set (J : ZM E) {a : V} (had : HAD E (om J)) (ha : Sub E a (fS J (om J)
  (two J))) (hunc : ¬ Cnt E a) : ∃ emb : V, IFn E emb (fS J (om J) (two J)) a := by
  let C := fS J (om J) (two J)
  let pay := sS J (fS J (om J) (om J)) (P := fun f => ∃ x : V, E x a ∧ DOu J f x) (fBX (fc a) (fDO
    J z1 z0))
  have two_sub_om : Sub E (two J) (om J) := fun b hb => ((mem_two J b).mp hb).elim (fun h => h ▸
    zOm J) (fun h => h ▸ oOm J)
  rcases adE J had (fun f hf => ((mSp J _ _ f).mp hf).1) with
    ⟨σ, hσ, hwI⟩ | ⟨τ, hτ, hwII⟩
  · -- Player I wins: map `y in 2^omega` to `davisOut (plI sigma y) in A`!
    let IPlay : V → V → Prop := fun y f => E f (fS J (om J) (om J)) ∧ (∀ n s z : V, EvO E (om J) n
      → Rst E f n s → RH E σ s z → RH E f n z) ∧ (∀ k d m b : V, E k (om J) → BH E (adG J) k k d →
      ScS E d m → RH E y k b → RH E f m b)
    have hIPDef : FOD E 2 (fun zs => IPlay (zs 0) (zs 1)) := fA (fM z1 (fc (fS J (om J) (om J))))
      (fA (fU (fU (fU (fI (fEv (fc (om J)) z2) (fI (fRs z4 z2 z1) (fI (fR (fc σ) z1 z0) (fR z4 z2
      z0))))))) (fU (fU (fU (fU (fI (fM z3 (fc (om J))) (fI (fAd J z3 z3 z2) (fI (fSc z2 z1) (fI
      (fR z4 z3 z0) (fR z5 z1 z0))))))))))
    have hip_ex : ∀ y, E y C → ∃ f, IPlay y f := fun y hy => by
      have hyf := (mFs J _ _ y).mp hy
      have hyo : Fn E y (om J) (om J) :=
        ⟨fun p hp => by
            obtain ⟨k, b, hk, hb, hop⟩ := hyf.1 p hp
            exact ⟨k, b, hk, two_sub_om b hb, hop⟩,
          hyf.2⟩
      obtain ⟨f, hf, hfol, hodd⟩ := plI J hσ hyo
      refine ⟨f, (mFs J _ _ f).mpr hf, fun n s z hn hs hσz => ?_, fun k d m b hk hd hsm hyb => ?_⟩
      · rw [(isRestriction_iff J f n s).mp hs] at hσz
        rw [rAp J hf hn.1, hfol n hn, apEq J hσ (resFunc_mem_evenSeq J hf hn) hσz]
      · rw [(scI J d m).mp hsm, (bAd J hk hk d).mp hd]
        exact (rAp J hf (d1O J hk)).mpr ((hodd k hk).trans (apEq J hyo hk hyb)).symm
    have hip_agree : ∀ {y1 y2 f1 f2 i}, E y1 C → E y2 C → IPlay y1 f1 → IPlay y2 f2 → E i (om J) →
      (∀ q, E q i → aP J y1 q = aP J y2 q) → rF J f1 (dbl1 J i) = rF J f2 (dbl1 J i) := by
      intro y1 y2 f1 f2 i hy1 hy2 hp₁ hp₂ hi hyag; have hf₁ := (mFs J _ _ f1).mp hp₁.1
      have hf2 := (mFs J _ _ f2).mp hp₂.1; have hyf1 := (mFs J _ _ y1).mp hy1
      have hyf2 := (mFs J _ _ y2).mp hy2; have hbd := d1O J hi
      have hall := omD J (P := fun r => ∀ k : V, E k r → E k (dbl1 J i) → ∃ z : V, RH E f1 k z ∧ RH
        E f2 k z) (fU (fI (fM z0 z1) (fI (fM z0 (fc (dbl1 J i))) (fX (fA (fR (fc f1) z1 z0) (fR (fc
        f2) z1 z0)))))) (fun k hk => exF (not_mem_emp J k hk))
        (fun r _ ih k hkr hkbd => by
          have hko := mOm J hbd hkbd
          rcases (mSc J r k).mp hkr with hlt | rfl
          · exact ih k hlt hkbd
          · by_cases hkev : EvO E (om J) k
            · have hsub : Sub E k (om J) := fun j hj => mOm J hko hj
              have hre : rF J f1 k = rF J f2 k :=
                fnX J (fnRs J hf₁ hsub) (fnRs J hf2 hsub) fun j hj => by
                  obtain ⟨z, r1, r2⟩ := ih j hj (omT J hbd hj hkbd)
                  rw [apRs J hf₁ hsub hj, apRs J hf2 hsub hj, apEq J hf₁ (hsub j hj) r1, apEq J hf2
                    (hsub j hj) r2]
              have hσr := apRl J hσ (resFunc_mem_evenSeq J hf₁ hkev)
              exact ⟨_, hp₁.2.1 k _ _ hkev (isRestriction_resFunc J f1 k) hσr, hp₂.2.1 k _ _ hkev
                (isRestriction_resFunc J f2 k) (hre ▸ hσr)⟩
            · obtain ⟨q, hq, rfl⟩ := half_of_odd J hko hkev
              have hqi : E q i := by
                rcases omC J hq hi with h | rfl | h
                · exact h
                · exact exF (omI J hbd hkbd)
                · have h1 := adL J hq hi hq h
                  have h2 := adL J hi hi hq h; rw [adC J hi hq] at h2
                  have h3 : E (dbl J i) (dbl J q) := omT J (dbO J hq) h2 h1
                  have h4 : E (dbl1 J q) (dbl J i) := ((mSc J (dbl J i) (dbl1 J q)).mp
                    hkbd).resolve_right (dbl_ne_dbl1 J hi hq).symm
                  have h5 : E (dbl J q) (dbl1 J q) := (mSc J _ _).mpr (.inr rfl)
                  exact exF (omI J (dbO J hi) (omT J (dbO J hi) h3 (omT J (dbO J hi) h5 h4)))
              let b := aP J y1 q; have hd := (bAd J hq hq _).mpr rfl; have hsm := mSc J (dbl J q)
              exact ⟨b, hp₁.2.2 q _ _ b hq hd hsm (apRl J hyf1 hq), hp₂.2.2 q _ _ b hq hd hsm ((rAp
                J hyf2 hq).mpr (hyag q hqi))⟩)
        (dbl1 J i) hbd
      have hsub : Sub E (dbl1 J i) (om J) := fun k hk => mOm J hbd hk
      refine fnX J (fnRs J hf₁ hsub) (fnRs J hf2 hsub) fun k hk => ?_
      obtain ⟨z, r1, r2⟩ := hall k hk hk
      rw [apRs J hf₁ hsub hk, apRs J hf2 hsub hk, apEq J hf₁ (hsub k hk) r1, apEq J hf2 (hsub k hk)
        r2]
    let emb := mR J C a (R := fun y x => ∃ f : V, IPlay y f ∧ DOu J f x) (fX (fA (fS2 hIPDef z1 z0)
      (fDO J z0 z2)))
    have hef : Fn E emb C a := fnMk J _
      (fun y hy => by
        obtain ⟨f, hip⟩ := hip_ex y hy; have hf := (mFs J _ _ f).mp hip.1
        have hfol : FlI J σ f := fun n hn => apEq J hf hn.1 (hip.2.1 n _ _ hn
          (isRestriction_resFunc J f n) (apRl J hσ (resFunc_mem_evenSeq J hf hn)))
        have hfp : E f pay := hwI f hf hfol
        obtain ⟨x, hxa, hxout⟩ := ((mSp J (fS J (om J) (om J)) _ f).mp hfp).2
        exact ⟨x, hxa, f, hip, hxout⟩)
      (fun y x1 x2 hy _ _ ⟨f1, hp₁, ho1⟩ ⟨f2, hp₂, ho2⟩ => by
        have hf₁ := (mFs J _ _ f1).mp hp₁.1; have hf2 := (mFs J _ _ f2).mp hp₂.1
        have hfe : f1 = f2 := fnX J hf₁ hf2 fun k hk => by
          have hsub : Sub E (dbl1 J k) (om J) := fun j hj => mOm J (d1O J hk) hj
          have hlt := lt_dbl1 J hk
          have := congrArg (fun r => aP J r k) (hip_agree hy hy hp₁ hp₂ hk fun _ _ => rfl)
          rwa [apRs J hf₁ hsub hlt, apRs J hf2 hsub hlt] at this
        subst hfe; exact (davisOut_exists_unique J hf₁).2 x1 x2 ho1 ho2)
    refine ⟨emb, hef, fun y1 y2 x hy1 hy2 hr₁ hr₂ => ?_⟩
    apply byC; intro hne
    have hyf1 := (mFs J _ _ y1).mp hy1; have hyf2 := (mFs J _ _ y2).mp hy2
    have hex : ∃ k : V, E k (om J) ∧ ∃ b1 b2 : V, RH E y1 k b1 ∧ RH E y2 k b2 ∧ b1 ≠ b2 := byC fun
      hn => hne (fnX J hyf1 hyf2 fun k hk => byC fun hbk => hn ⟨k, hk, aP J y1 k, aP J y2 k, apRl J
      hyf1 hk, apRl J hyf2 hk, hbk⟩)
    obtain ⟨i, hi, ⟨b1, b2, hb1, hb2, hbne⟩, hmin⟩ := om_min J (P := fun k => ∃ b1 b2 : V, RH E y1
      k b1 ∧ RH E y2 k b2 ∧ b1 ≠ b2) (fX (fX (fA (fR (fc y1) z2 z1) (fA (fR (fc y2) z2 z0) (fNe z1
      z0))))) hex
    have hyag : ∀ q, E q i → aP J y1 q = aP J y2 q := fun q hqi => by
      have hqo := mOm J hi hqi; apply byC; intro hqne
      rcases hmin q hqo ⟨_, _, apRl J hyf1 hqo, apRl J hyf2 hqo, hqne⟩ with rfl | hiq
      · exact omI J hi hqi
      · exact omI J hi (omT J hi hiq hqi)
    rcases ((rMk J C a _ y1 x).mp hr₁).2.2 with ⟨f1, hp₁, ho1⟩
    rcases ((rMk J C a _ y2 x).mp hr₂).2.2 with ⟨f2, hp₂, ho2⟩
    have hf₁ := (mFs J _ _ f1).mp hp₁.1; have hf2 := (mFs J _ _ f2).mp hp₂.1
    have hxf := (mFs J _ _ x).mp ho1.1; obtain ⟨tr1, htr₁, h01, hst1⟩ := davisTrace_exists J hf₁
    obtain ⟨tr2, htr₂, h0₂, hst2⟩ := davisTrace_exists J hf2; have hdi := d1O J hi
    have hre := hip_agree hy1 hy2 hp₁ hp₂ hi hyag
    have hstem_eq : aP J tr1 (dbl1 J i) = aP J tr2 (dbl1 J i) := (isDavisStem_trace J hf2 htr₂ h0₂
      hst2 hdi _).mp (hre ▸ (isDavisStem_trace J hf₁ htr₁ h01 hst1 hdi _).mpr rfl)
    let u := aP J tr1 (dbl1 J i)
    rcases seqLen_spec J (apMm J htr₁ hdi) with ⟨hlu, hfu⟩
    have hbit : ∀ {y f tr b}, Fn E y (om J) (two J) → Fn E f (om J) (om J) → IPlay y f → DOu J f x
      → Fn E tr (om J) (fSq J (two J)) → aP J tr (eM J) = eM J → (∀ j, E j (om J) → aP J tr (sC J
      j) = dNx J j (aP J f j) (aP J tr j)) → aP J tr (dbl1 J i) = u → RH E y i b → aP J x (sLn J
      (two J) u) = b := by
      intro y f tr b hyf hf hip ho htr h0 hst htru hyb
      have hbm : E b (two J) := apEq J hyf hi hyb ▸ apMm J hyf hi
      have hfm : aP J f (dbl1 J i) = b := apEq J hf hdi (hip.2.2 i _ _ b hi ((bAd J hi hi _).mpr
        rfl) (mSc J _) hyb)
      have hibe : (if b = one J then one J else eM J) = b := by
        rcases (mem_two J b).mp hbm with rfl | rfl
        · exact if_neg (zero_ne_one J)
        · exact if_pos rfl
      have hnx : aP J tr (sC J (dbl1 J i)) = snoc J u (sLn J (two J) u) b := by
        rw [hst _ hdi, htru, hfm]; unfold dNx; rw [if_neg (not_even_dbl1 J hi), hibe]
      have hbp := ho.2 (sC J (dbl1 J i)) _ _ (sOm J hdi) (isRestriction_resFunc J f _)
        ((isDavisStem_trace J hf htr h0 hst (sOm J hdi) _).mpr hnx.symm)
      rw [(isBinPrefix_iff J (sOm J hlu) (isFunc_snoc J hlu hfu hbm) hxf).mp hbp (sLn J (two J) u)
        ((mSc J _ _).mpr (.inr rfl)), app_snoc_self J hlu hfu hbm]
    have h1 := hbit hyf1 hf₁ hp₁ ho1 htr₁ h01 hst1 rfl hb1
    have h2 := hbit hyf2 hf2 hp₂ ho2 htr₂ h0₂ hst2 hstem_eq.symm hb2; exact hbne (h1.symm.trans h2)
  · -- Player II wins: prove `A` is countable via `tau`-isolated finite sequences `p in fSq om`!
    let TauRun : V → V → V → Prop := fun p k q => E k (om J) ∧ Fn E p k (om J) ∧ ∃ dk : V, BH E
      (adG J) k k dk ∧ Fn E q dk (om J) ∧ (∀ i di z : V, E i k → BH E (adG J) i i di → RH E p i z →
      RH E q di z) ∧ (∀ j s z : V, E j dk → ¬ EvO E (om J) j → Rst E q j s → RH E τ s z → RH E q j
      z)
    have hTRDef : FOD E 3 (fun zs => TauRun (zs 0) (zs 1) (zs 2)) := fA (fM z1 (fc (om J))) (fA
      (fFn z0 z1 (fc (om J))) (fX (fA (fAd J z2 z2 z0) (fA (fFn z3 z0 (fc (om J))) (fA (fU (fU (fU
      (fI (fM z2 z5) (fI (fAd J z2 z2 z1) (fI (fR z4 z2 z0) (fR z6 z1 z0))))))) (fU (fU (fU (fI (fM
      z2 z3) (fI (fN (fEv (fc (om J)) z2)) (fI (fRs z6 z2 z1) (fI (fR (fc τ) z1 z0) (fR z6 z2
      z0)))))))))))))
    have htr_play : ∀ {p k}, E k (om J) → Fn E p k (om J) → ∃ q : V, Fn E q (dbl J k) (om J) ∧
      TauRun p k q := by
      intro p k hk hp
      let g := mR J (om J) (om J) (R := fun i z => (E i k ∧ RH E p i z) ∨ (¬ E i k ∧ z = eM J)) (fO
        (fA (fM z0 (fc k)) (fR (fc p) z0 z1)) (fA (fN (fM z0 (fc k))) (fQ z1 (fc (eM J)))))
      have hgf : Fn E g (om J) (om J) := fnMk J _
        (fun i _ => by
          by_cases hi : E i k
          · exact ⟨aP J p i, apMm J hp hi, .inl ⟨hi, apRl J hp hi⟩⟩
          · exact ⟨eM J, zOm J, .inr ⟨hi, rfl⟩⟩)
        (fun i z₁ z₂ _ _ _ o1 o2 => by
          rcases o1 with ⟨hi, r1⟩ | ⟨hni, rfl⟩ <;> rcases o2 with ⟨hi₂, r2⟩ | ⟨hni2, rfl⟩
          · exact (hp.2 i hi).2 z₁ z₂ r1 r2
          · exact exF (hni2 hi)
          · exact exF (hni hi₂)
          · rfl)
      obtain ⟨f, hf, hfol, hev⟩ := pl2 J hτ hgf; have hdk := dbO J hk
      have hsub : Sub E (dbl J k) (om J) := fun j hj => mOm J hdk hj
      let q := rF J f (dbl J k); have hqf := fnRs J hf hsub
      refine ⟨q, hqf, hk, hp, dbl J k, (bAd J hk hk _).mpr rfl, hqf, fun i di z hi hdi hpz => ?_,
        fun j s z hj hjo hs hτz => ?_⟩
      · have hio := mOm J hk hi
        rw [(bAd J hio hio di).mp hdi]
        have hlt : E (dbl J i) (dbl J k) := by
          have h1 := adL J hio hio hk hi; have h2 := adL J hk hio hk hi; rw [adC J hk hio] at h2
          exact omT J hdk h1 h2
        change RH E q (dbl J i) z; rw [rAp J hqf hlt]; rw [apRs J hf hsub hlt, hev i hio]
        exact (apEq J hgf hio ((rMk J _ _ _ i z).mpr ⟨hio, apEq J hp hi hpz ▸ apMm J hp hi, .inl
          ⟨hi, hpz⟩⟩)).symm
      · have hjo' := hsub j hj
        have hse : s = rF J f j := by
          rw [(isRestriction_iff J q j s).mp hs]
          refine J.1 _ _ fun pr => ?_
          rw [isRestriction_resFunc J, isRestriction_resFunc J, isRestriction_resFunc J]
          refine ⟨fun ⟨⟨hpf, _⟩, h⟩ => ⟨hpf, h⟩, fun ⟨hpf, l, y, hlj, hop⟩ => ⟨⟨hpf, l, y, omT J
            hdk hlj hj, hop⟩, l, y, hlj, hop⟩⟩
        rw [hse] at hτz
        rw [rAp J hqf hj, apRs J hf hsub hj, hfol j hjo' hjo, apEq J hτ (resFunc_mem_oddSeq J hf
          hjo' hjo) hτz]
    have htr_coh : ∀ {p1 k₁ q1 p2 k₂ q2}, TauRun p1 k₁ q1 → TauRun p2 k₂ q2 → (k₁ = k₂ ∨ E k₁ k₂) →
      (∀ i, E i k₁ → aP J p1 i = aP J p2 i) → rF J q2 (dbl J k₁) = q1 := by
      intro p1 k₁ q1 p2 k₂ q2 ⟨hk1, hp₁, dk1, hdk1, hq1, he₁, ho1⟩ ⟨hk2, hp₂, dk2, hdk2, hq2, he2,
        ho2⟩ hle hpag
      rw [(bAd J hk1 hk1 dk1).mp hdk1] at hq1 ho1; rw [(bAd J hk2 hk2 dk2).mp hdk2] at hq2 ho2
      have hd₁ := dbO J hk1; have hd2 := dbO J hk2
      have hsub : Sub E (dbl J k₁) (dbl J k₂) := fun j hj => by
        rcases hle with rfl | hlt
        · exact hj
        · have h1 := adL J hk1 hk1 hk2 hlt
          have h2 := adL J hk2 hk1 hk2 hlt; rw [adC J hk2 hk1] at h2
          exact omT J hd2 hj (omT J hd2 h1 h2)
      have hall := omD J (P := fun r => ∀ j : V, E j r → E j (dbl J k₁) → ∃ z : V, RH E q2 j z ∧ RH
        E q1 j z) (fU (fI (fM z0 z1) (fI (fM z0 (fc (dbl J k₁))) (fX (fA (fR (fc q2) z1 z0) (fR (fc
        q1) z1 z0)))))) (fun j hj => exF (not_mem_emp J j hj))
        (fun r _ ih j hjr hjd1 => by
          have hjo := mOm J hd₁ hjd1
          rcases (mSc J r j).mp hjr with hlt | rfl
          · exact ih j hlt hjd1
          · by_cases hjev : EvO E (om J) j
            · obtain ⟨i, hi, rfl⟩ := half_of_even J hjev
              have hik1 : E i k₁ := by
                rcases omC J hi hk1 with h | rfl | h
                · exact h
                · exact exF (omI J hd₁ hjd1)
                · have h1 := adL J hk1 hk1 hi h
                  have h2 := adL J hi hk1 hi h; rw [adC J hi hk1] at h2
                  exact exF (omI J hd₁ (omT J hd₁ (omT J (dbO J hi) h1 h2) hjd1))
              have hik2 : E i k₂ := hle.elim (fun h => h ▸ hik1) (fun h => omT J hk2 hik1 h)
              have hdi := (bAd J hi hi _).mpr rfl
              exact ⟨aP J p1 i, he2 i _ _ hik2 hdi (hpag i hik1 ▸ apRl J hp₂ hik2), he₁ i _ _ hik1
                hdi (apRl J hp₁ hik1)⟩
            · have hs₁ : Sub E j (dbl J k₁) := fun l hl => omT J hd₁ hl hjd1
              have hs₂ : Sub E j (dbl J k₂) := fun l hl => hsub l (hs₁ l hl)
              have hre : rF J q2 j = rF J q1 j :=
                fnX J (fnRs J hq2 hs₂) (fnRs J hq1 hs₁) fun l hl => by
                  obtain ⟨z, r2, r1⟩ := ih l hl (hs₁ l hl)
                  rw [apRs J hq2 hs₂ hl, apRs J hq1 hs₁ hl, apEq J hq2 (hs₂ l hl) r2, apEq J hq1
                    (hs₁ l hl) r1]
              have hso : E (rF J q1 j) (odS J (om J)) := (mOS J _ _).mpr ⟨j, hjo, hjev, fnRs J hq1
                hs₁⟩
              have hτr := apRl J hτ hso
              exact ⟨_, ho2 j _ _ (hsub j hjd1) hjev (isRestriction_resFunc J q2 j) (hre.symm ▸
                hτr), ho1 j _ _ hjd1 hjev (isRestriction_resFunc J q1 j) hτr⟩)
        (dbl J k₁) hd₁
      refine fnX J (fnRs J hq2 hsub) hq1 fun j hj => ?_
      obtain ⟨z, r2, r1⟩ := hall j hj hj
      rw [apRs J hq2 hsub hj, apEq J hq2 (hsub j hj) r2, apEq J hq1 hj r1]
    let TauStem : V → V → Prop := fun p u => ∃ k dk q : V, TauRun p k q ∧ BH E (adG J) k k dk ∧ DSt
      J q dk u
    have hTSDef : FOD E 2 (fun zs => TauStem (zs 0) (zs 1)) := fX (fX (fX (fA (fS3 hTRDef z3 z2 z0)
      (fA (fAd J z2 z2 z1) (fDS J z0 z1 z4)))))
    have hts_exu : ∀ {p k}, E k (om J) → Fn E p k (om J) → ∃ u : V, E u (fSq J (two J)) ∧ ∀ v : V,
      TauStem p v ↔ v = u := by
      intro p k hk hp; obtain ⟨q, hqf, htr⟩ := htr_play hk hp
      obtain ⟨u, hum, hus⟩ := davisStem_of_finSeq J (dbO J hk) hqf
      refine ⟨u, hum, fun v => ⟨fun ⟨k', dk', q', htr', hdk', hds'⟩ => ?_, fun hve => ⟨k, dbl J k,
        q, htr, (bAd J hk hk _).mpr rfl, (hus v).mpr hve⟩⟩⟩
      have hke : k' = k := seqLen_unique J htr'.1 hk htr'.2.1 hp; cases hke
      rw [(bAd J hk hk dk').mp hdk'] at hds'
      have hqe : q' = q := by
        have h1 := htr_coh htr htr' (.inl rfl) fun _ _ => rfl
        rcases htr' with ⟨_, _, dk2, hdk2, hq', _, _⟩
        rw [(bAd J hk hk dk2).mp hdk2] at hq'
        have h2 : rF J q' (dbl J k) = q' := fnX J (fnRs J hq' fun _ h => h) hq' fun j hj => apRs J
          hq' (fun _ h => h) hj
        exact h2.symm.trans h1
      subst hqe; exact (hus v).mp hds'
    have hts_snoc : ∀ {p k m u}, E k (om J) → Fn E p k (om J) → E m (om J) → TauStem p u → ∃ b : V,
      E b (two J) ∧
          let t := aP J (iF J (bCd J) (fSq J (two J)) (om J)) m
          let w := apS J (two J) u (sLn J (two J) u) t (sLn J (two J) t)
          TauStem (snoc J p k m) (snoc J w (sLn J (two J) w) b) := by
      intro p k m u hk hp hm hpu; have hp' := isFunc_snoc J hk hp hm
      obtain ⟨q', hq'f, htr'⟩ := htr_play (sOm J hk) hp'; have hsk := sOm J hk
      have hdsk := dbO J hsk
      let f := mR J (om J) (om J) (R := fun j z => (E j (dbl J (sC J k)) ∧ RH E q' j z) ∨ (¬ E j
        (dbl J (sC J k)) ∧ z = eM J)) (fO (fA (fM z0 (fc (dbl J (sC J k)))) (fR (fc q') z0 z1)) (fA
        (fN (fM z0 (fc (dbl J (sC J k))))) (fQ z1 (fc (eM J)))))
      have hf : Fn E f (om J) (om J) := fnMk J _
        (fun j _ => by
          by_cases hj : E j (dbl J (sC J k))
          · exact ⟨aP J q' j, apMm J hq'f hj, .inl ⟨hj, apRl J hq'f hj⟩⟩
          · exact ⟨eM J, zOm J, .inr ⟨hj, rfl⟩⟩)
        (fun j z₁ z₂ _ _ _ o1 o2 => by
          rcases o1 with ⟨hj, r1⟩ | ⟨hnj, rfl⟩ <;> rcases o2 with ⟨hj2, r2⟩ | ⟨hnj2, rfl⟩
          · exact (hq'f.2 j hj).2 z₁ z₂ r1 r2
          · exact exF (hnj2 hj)
          · exact exF (hnj hj2)
          · rfl)
      have hf_eq : ∀ j, E j (dbl J (sC J k)) → aP J f j = aP J q' j := fun j hj => apEq J hf (mOm J
        hdsk hj) ((rMk J _ _ _ j _).mpr ⟨mOm J hdsk hj, apMm J hq'f hj, .inl ⟨hj, apRl J hq'f hj⟩⟩)
      obtain ⟨tr, htr_f, h0, hst⟩ := davisTrace_exists J hf; obtain ⟨q, _, htrq⟩ := htr_play hk hp
      have hres_dk : rF J f (dbl J k) = q := by
        have h1 := htr_coh htrq htr' (.inr ((mSc J k k).mpr (.inr rfl))) fun i hi => (app_snoc_lt J
          hk hp hm hi).symm
        rw [← h1]
        have hs1 : Sub E (dbl J k) (dbl J (sC J k)) := fun j hj => by
          rw [dbl_succ J hk, mSc J, dbl1, mSc J]; exact .inl (.inl hj)
        have hs2 : Sub E (dbl J k) (om J) := fun j hj => mOm J (dbO J hk) hj
        refine fnX J (fnRs J hf hs2) (fnRs J hq'f hs1) fun j hj => ?_
        rw [apRs J hf hs2 hj, apRs J hq'f hs1 hj, hf_eq j (hs1 j hj)]
      have hds_u : DSt J (rF J f (dbl J k)) (dbl J k) (aP J tr (dbl J k)) := (isDavisStem_trace J
        hf htr_f h0 hst (dbO J hk) _).mpr rfl
      rw [hres_dk] at hds_u; obtain ⟨u0, _, hu₀⟩ := hts_exu hk hp
      have hue : u = aP J tr (dbl J k) := ((hu₀ u).mp hpu).trans ((hu₀ _).mp ⟨k, dbl J k, q, htrq,
        (bAd J hk hk _).mpr rfl, hds_u⟩).symm
      have hf_dk : aP J f (dbl J k) = m := by
        have hlt : E (dbl J k) (dbl J (sC J k)) := by
          rw [dbl_succ J hk, mSc J, dbl1, mSc J]; exact .inl (.inr rfl)
        rw [hf_eq _ hlt]
        rcases htr' with ⟨_, _, dk', hdk', _, he', _⟩
        have hr := he' k (dbl J k) m ((mSc J k k).mpr (.inr rfl)) ((bAd J hk hk _).mpr rfl) ((rAp J
          hp' ((mSc J k k).mpr (.inr rfl))).mpr (app_snoc_self J hk hp hm).symm)
        exact apEq J hq'f hlt hr
      have htr1 : aP J tr (dbl1 J k) =
          let t := aP J (iF J (bCd J) (fSq J (two J)) (om J)) m
          apS J (two J) u (sLn J (two J) u) t (sLn J (two J) t) := by
        change aP J tr (sC J (dbl J k)) = _; rw [hst _ (dbO J hk), hf_dk, ← hue]
        unfold dNx; rw [if_pos (even_dbl J hk)]
      let b := if aP J f (dbl1 J k) = one J then one J else eM J
      have hbm : E b (two J) := by
        by_cases h : aP J f (dbl1 J k) = one J
        · dsimp only [b]; rw [if_pos h]; exact one_mem_two J
        · dsimp only [b]; rw [if_neg h]; exact zero_mem_two J
      have htr2 : aP J tr (dbl J (sC J k)) = snoc J (aP J tr (dbl1 J k)) (sLn J (two J) (aP J tr
        (dbl1 J k))) b := by
        rw [dbl_succ J hk, hst _ (d1O J hk)]; unfold dNx; rw [if_neg (not_even_dbl1 J hk)]
      have hres2 : rF J f (dbl J (sC J k)) = q' :=
        fnX J (fnRs J hf fun j hj => mOm J hdsk hj) hq'f fun j hj => by
          rw [apRs J hf (fun j hj => mOm J hdsk hj) hj, hf_eq j hj]
      refine ⟨b, hbm, ?_⟩
      dsimp only; rw [← htr1, ← htr2]
      refine ⟨sC J k, dbl J (sC J k), q', htr', (bAd J hsk hsk _).mpr rfl, ?_⟩
      rw [← hres2]; exact (isDavisStem_trace J hf htr_f h0 hst hdsk _).mpr rfl
    let Iso : V → V → Prop := fun p x => E p (fSq J (om J)) ∧ (∃ u : V, TauStem p u ∧ BPr J u x) ∧
      ∀ k m pm v : V, E k (om J) → Fn E p k (om J) → E m (om J) → Snc E p k m pm → TauStem pm v → ¬
      BPr J v x
    have hIsoDef : FOD E 2 (fun zs => Iso (zs 0) (zs 1)) := fA (fM z0 (fc (fSq J (om J)))) (fA (fX
      (fA (fS2 hTSDef z1 z0) (fBP J z0 z2))) (fU (fU (fU (fU (fI (fM z3 (fc (om J))) (fI (fFn z4 z3
      (fc (om J))) (fI (fM z2 (fc (om J))) (fI (fo_isSnoc z4 z3 z2 z1) (fI (fS2 hTSDef z1 z0) (fN
      (fBP J z0 z5))))))))))))
    have hiso_uniq : ∀ {p x1 x2}, E x1 C → E x2 C → Iso p x1 → Iso p x2 → x1 = x2 := by
      intro p x1 x2 hx₁ hx2 ⟨hpm, ⟨u1, hu1, hpx1⟩, hno1⟩ ⟨_, ⟨u2, hu2, hpx2⟩, hno2⟩
      obtain ⟨k, hk, hpf⟩ := (mSq J _ p).mp hpm; obtain ⟨u, hum, hus⟩ := hts_exu hk hpf
      rw [(hus u1).mp hu1] at hpx1 hu1; rw [(hus u2).mp hu2] at hpx2
      rcases seqLen_spec J hum with ⟨hlu, hfu⟩
      have hf₁ := (mFs J _ _ x1).mp hx₁; have hf2 := (mFs J _ _ x2).mp hx2; apply byC; intro hne
      have hex : ∃ l : V, E l (om J) ∧ ∃ b1 b2 : V, RH E x1 l b1 ∧ RH E x2 l b2 ∧ b1 ≠ b2 := byC
        fun hn => hne (fnX J hf₁ hf2 fun l hl => byC fun hbl => hn ⟨l, hl, _, _, apRl J hf₁ hl,
        apRl J hf2 hl, hbl⟩)
      obtain ⟨l, hl, ⟨b1, b2, hb1, hb2, hbne⟩, hmin⟩ := om_min J (P := fun l => ∃ b1 b2 : V, RH E
        x1 l b1 ∧ RH E x2 l b2 ∧ b1 ≠ b2) (fX (fX (fA (fR (fc x1) z2 z1) (fA (fR (fc x2) z2 z0)
        (fNe z1 z0))))) hex
      have hag1 := (isBinPrefix_iff J hlu hfu hf₁).mp hpx1
      have hag2 := (isBinPrefix_iff J hlu hfu hf2).mp hpx2
      have hlle : sLn J (two J) u = l ∨ E (sLn J (two J) u) l := by
        rcases omC J hlu hl with h | h | h
        · exact .inr h
        · exact .inl h
        · exact exF (hbne (((apEq J hf₁ hl hb1).symm.trans (hag1 l h)).trans ((hag2 l h).symm.trans
            (apEq J hf2 hl hb2))))
      obtain ⟨d, hd, hle⟩ := exists_addN_of_le J hlu hl hlle
      let t := mR J d (two J) (R := fun j b => ∃ idx : V, BH E (adG J) (sLn J (two J) u) j idx ∧ RH
        E x1 idx b) (fX (fA (fAd J (fc (sLn J (two J) u)) z1 z0) (fR (fc x1) z0 z2)))
      have htf : Fn E t d (two J) := fnMk J _
        (fun j hj => by
          have hjo := mOm J hd hj; have hio := adO J hlu hjo
          exact ⟨aP J x1 (aN J (sLn J (two J) u) j), apMm J hf₁ hio, _, (bAd J hlu hjo _).mpr rfl,
            apRl J hf₁ hio⟩)
        (fun j _ _ hj _ _ ⟨i1, ha1, r1⟩ ⟨i₂, ha2, r2⟩ => by
          have hjo := mOm J hd hj; rw [(bAd J hlu hjo i1).mp ha1] at r1
          rw [(bAd J hlu hjo i₂).mp ha2] at r2
          exact (hf₁.2 _ (adO J hlu hjo)).2 _ _ r1 r2)
      have htapp : ∀ j, E j d → aP J t j = aP J x1 (aN J (sLn J (two J) u) j) :=
        fun j hj => by
          have hjo := mOm J hd hj
          exact apEq J htf hj ((rMk J d _ _ j _).mpr ⟨hj, apMm J hf₁ (adO J hlu hjo), _, (bAd J hlu
            hjo _).mpr rfl, apRl J hf₁ (adO J hlu hjo)⟩)
      have htm : E t (fSq J (two J)) := (mSq J _ t).mpr ⟨d, hd, htf⟩; have hbc := bjB J
      let m := aP J (bCd J) t; have hm : E m (om J) := apMm J hbc.1.1 htm
      have hinv_m : aP J (iF J (bCd J) (fSq J (two J)) (om J)) m = t := by
        have hr := ((rMk J _ _ _ m _).mp (apRl J (bjI J hbc).1.1 hm)).2.2
        exact hbc.1.2 _ t m (apMm J (bjI J hbc).1.1 hm) htm hr (apRl J hbc.1.1 htm)
      obtain ⟨b, hbm, hts_pm⟩ := hts_snoc hk hpf hm hu1; dsimp only at hts_pm
      rw [hinv_m, seqLen_eq J hd htf] at hts_pm; let w := apS J (two J) u (sLn J (two J) u) t d
      have hwf : Fn E w l (two J) := hle.symm ▸ isFunc_appendSeq J hlu hd hfu htf
      have hlw : sLn J (two J) w = l := seqLen_eq J hl hwf; rw [hlw] at hts_pm
      have hw_ag : ∀ q, E q l → aP J x1 q = aP J w q ∧ aP J x2 q = aP J w q := by
        intro q hql; have hqo := mOm J hl hql
        have hx12 : aP J x1 q = aP J x2 q := by
          apply byC; intro hqne
          rcases hmin q hqo ⟨_, _, apRl J hf₁ hqo, apRl J hf2 hqo, hqne⟩ with rfl | hlq
          · exact omI J hl hql
          · exact omI J hl (omT J hl hlq hql)
        have hx1w : aP J x1 q = aP J w q := by
          rcases omC J hqo hlu with hlt | heq | hlt
          · rw [hag1 q hlt, app_appendSeq_left J hlu hd hfu htf hlt]
          · obtain ⟨j, hj, hqe⟩ := exists_addN_of_le J hlu hqo (.inl heq.symm)
            have hjd : E j d := by
              rcases omC J hj hd with h | rfl | h
              · exact h
              · rw [hqe, ← hle] at hql; exact exF (omI J hl hql)
              · have := adL J hlu hd hj h; rw [← hqe, ← hle] at this
                exact exF (omI J hl (omT J hl this hql))
            subst hqe; rw [app_appendSeq_right J hlu hd hfu htf hjd, htapp j hjd]
          · obtain ⟨j, hj, hqe⟩ := exists_addN_of_le J hlu hqo (.inr hlt)
            have hjd : E j d := by
              rcases omC J hj hd with h | rfl | h
              · exact h
              · rw [hqe, ← hle] at hql; exact exF (omI J hl hql)
              · have := adL J hlu hd hj h; rw [← hqe, ← hle] at this
                exact exF (omI J hl (omT J hl this hql))
            subst hqe; rw [app_appendSeq_right J hlu hd hfu htf hjd, htapp j hjd]
        exact ⟨hx1w, hx12.symm.trans hx1w⟩
      have hsnf := isFunc_snoc J hl hwf hbm; have h1e := apEq J hf₁ hl hb1
      have h2e := apEq J hf2 hl hb2
      have hhit : aP J x1 l = b ∨ aP J x2 l = b := by
        rcases (mem_two J _).mp (apMm J hf₁ hl) with e1 | e1 <;>
          rcases (mem_two J _).mp (apMm J hf2 hl) with e2 | e2 <;>
          rcases (mem_two J b).mp hbm with eb | eb
        · exact .inl (e1.trans eb.symm)
        · exact exF (hbne (h1e.symm.trans (e1.trans (e2.symm.trans h2e))))
        · exact .inl (e1.trans eb.symm)
        · exact .inr (e2.trans eb.symm)
        · exact .inr (e2.trans eb.symm)
        · exact .inl (e1.trans eb.symm)
        · exact exF (hbne (h1e.symm.trans (e1.trans (e2.symm.trans h2e))))
        · exact .inl (e1.trans eb.symm)
      rcases hhit with hb' | hb'
      · refine hno1 k m _ _ hk hpf hm ((snI J p k m _).mpr rfl) hts_pm ((isBinPrefix_iff J (sOm J
          hl) hsnf hf₁).mpr fun q hq => ?_)
        rcases (mSc J l q).mp hq with hlt | rfl
        · rw [app_snoc_lt J hl hwf hbm hlt, (hw_ag q hlt).1]
        · rw [app_snoc_self J hl hwf hbm, hb']
      · refine hno2 k m _ _ hk hpf hm ((snI J p k m _).mpr rfl) hts_pm ((isBinPrefix_iff J (sOm J
          hl) hsnf hf2).mpr fun q hq => ?_)
        rcases (mSc J l q).mp hq with hlt | rfl
        · rw [app_snoc_lt J hl hwf hbm hlt, (hw_ag q hlt).2]
        · rw [app_snoc_self J hl hwf hbm, hb']
    have hiso_cov : ∀ x, E x a → ∃ p : V, E p (fSq J (om J)) ∧ Iso p x := by
      intro x hxa; have hxf := (mFs J _ _ x).mp (ha x hxa); apply byC; intro hno
      let Good : V → V → Prop := fun k p => E k (om J) ∧ Fn E p k (om J) ∧ ∃ u : V, TauStem p u ∧
        BPr J u x
      have hGoodDef : FOD E 2 (fun zs => Good (zs 0) (zs 1)) := fA (fM z0 (fc (om J))) (fA (fFn z1
        z0 (fc (om J))) (fX (fA (fS2 hTSDef z2 z0) (fBP J z0 (fc x)))))
      let Ext : V → V → V → Prop := fun k p m => E m (om J) ∧ ∃ pm : V, Snc E p k m pm ∧ ∃ v : V,
        TauStem pm v ∧ BPr J v x
      have hExtDef : FOD E 3 (fun zs => Ext (zs 0) (zs 1) (zs 2)) := fA (fM z2 (fc (om J))) (fX (fA
        (fo_isSnoc z2 z1 z3 z0) (fX (fA (fS2 hTSDef z1 z0) (fBP J z0 (fc x))))))
      have hext_of_good : ∀ {k p}, Good k p → ∃ m, E m (om J) ∧ Ext k p m := by
        intro k p ⟨hk, hpf, hu⟩; have hpm : E p (fSq J (om J)) := (mSq J _ p).mpr ⟨k, hk, hpf⟩
        apply byC; intro hne
        refine hno ⟨p, hpm, hpm, hu, fun k' m pm v hk' hpf' hm hsn hts hbp => ?_⟩
        have hke := seqLen_unique J hk' hk hpf' hpf; subst hke
        exact hne ⟨m, hm, hm, pm, hsn, v, hts, hbp⟩
      obtain ⟨ch, hch, hch0, hchs⟩ := omR J (fSq J (om J)) (eM J) (emp_mem_finSeq J _) (H := fun k
        p nx => (Good k p ∧ ∃ m : V, Ext k p m ∧ (∀ m' : V, Ext k p m' → m = m' ∨ E m m') ∧ Snc E p
        k m nx) ∨ (¬ Good k p ∧ nx = p)) (fO (fA (fS2 hGoodDef z0 z1) (fX (fA (fS3 hExtDef z1 z2
        z0) (fA (fU (fI (fS3 hExtDef z2 z3 z0) (fO (fQ z1 z0) (fM z1 z0)))) (fo_isSnoc z2 z1 z0
        z3))))) (fA (fN (fS2 hGoodDef z0 z1)) (fQ z2 z1)))
        (fun k p hk hp => by
          by_cases hg : Good k p
          · obtain ⟨m, hm, hexm, hmin⟩ := om_min J (fS3 hExtDef (fc k) (fc p) z0) (hext_of_good hg)
            exact ⟨snoc J p k m, (mSq J _ _).mpr ⟨sC J k, sOm J hk, isFunc_snoc J hk hg.2.1 hm⟩,
              .inl ⟨hg, m, hexm, fun m' hm' => hmin m' hm'.1 hm', (snI J p k m _).mpr rfl⟩⟩
          · exact ⟨p, hp, .inr ⟨hg, rfl⟩⟩)
        (fun _ p n1 n2 _ _ _ _ o1 o2 => by
          rcases o1 with ⟨hg, m₁, he₁, hm₁, hs₁⟩ | ⟨hng, rfl⟩ <;>
            rcases o2 with ⟨hg2, m₂, he2, hm2, hs₂⟩ | ⟨hng2, rfl⟩
          · have hme : m₁ = m₂ := by
              rcases hm₁ m₂ he2 with h | h12
              · exact h
              · rcases hm2 m₁ he₁ with h | h21
                · exact h.symm
                · exact exF (omI J he₁.1 (omT J he₁.1 h12 h21))
            subst hme; exact ((snI J p _ m₁ n1).mp hs₁).trans ((snI J p _ m₁ n2).mp hs₂).symm
          · exact exF (hng2 hg)
          · exact exF (hng hg2)
          · rfl)
      have hgood0 : Good (eM J) (eM J) := by
        refine ⟨zOm J, isFunc_emp J _, eM J, ?_, (isBinPrefix_iff J (zOm J) (isFunc_emp J _)
          hxf).mpr fun k hk => exF (not_mem_emp J k hk)⟩
        have htr0 : TauRun (eM J) (eM J) (eM J) := ⟨zOm J, isFunc_emp J _, eM J, (bAd J (zOm J)
          (zOm J) _).mpr (dbl_zero J).symm, isFunc_emp J _, fun i _ _ hi => exF (not_mem_emp J i
          hi), fun j _ _ hj => exF (not_mem_emp J j hj)⟩
        let fz := mR J (om J) (om J) (R := fun _ y => y = eM J) (fQ z1 (fc (eM J)))
        have hfz : Fn E fz (om J) (om J) := fnMk J _ (fun _ _ => ⟨eM J, zOm J, rfl⟩) (fun _ _ _ _ _
          _ h₁ h₂ => h₁.trans h₂.symm)
        obtain ⟨tr, htr, h0, hst⟩ := davisTrace_exists J hfz
        have hre : rF J fz (eM J) = eM J := (emI J _).mp fun pr hpr => by
          rcases (isRestriction_resFunc J fz (eM J) pr).mp hpr with ⟨_, j, _, hj, _⟩
          exact not_mem_emp J j hj
        have hds := (isDavisStem_trace J hfz htr h0 hst (zOm J) (eM J)).mpr h0.symm
        rw [hre] at hds
        exact ⟨eM J, eM J, eM J, htr0, (bAd J (zOm J) (zOm J) _).mpr (dbl_zero J).symm, hds⟩
      have hall_good : ∀ k, E k (om J) → Good k (aP J ch k) := fun k hk => by
        have hi := omD J (P := fun r => ∃ p : V, RH E ch r p ∧ Good r p) (fX (fA (fR (fc ch) z1 z0)
          (fS2 hGoodDef z1 z0))) ⟨eM J, (rAp J hch (zOm J)).mpr hch0.symm, hgood0⟩
          (fun r hr ⟨p, hpr, hgp⟩ => by
            have hpe := apEq J hch hr hpr; subst hpe
            rcases hchs r hr with ⟨_, m, ⟨hm, pm, hpm, hv⟩, _, hsn⟩ | ⟨hng, _⟩
            · have he₁ := (snI J _ r m pm).mp hpm
              have he2 := (snI J _ r m _).mp hsn; rw [he₁, ← he2] at hv
              exact ⟨aP J ch (sC J r), apRl J hch (sOm J hr), sOm J hr, he2 ▸ isFunc_snoc J hr
                hgp.2.1 hm, hv⟩
            · exact exF (hng hgp)) k hk
        rcases hi with ⟨p, hr, hg⟩
        rwa [apEq J hch hk hr]
      have hstep_snoc : ∀ k, E k (om J) → ∃ m, E m (om J) ∧
          aP J ch (sC J k) = snoc J (aP J ch k) k m := fun k hk => by
        rcases hchs k hk with ⟨_, m, hexm, _, hsn⟩ | ⟨hng, _⟩
        · exact ⟨m, hexm.1, (snI J _ k m _).mp hsn⟩
        · exact exF (hng (hall_good k hk))
      let g := mR J (om J) (om J) (R := fun k m => ∃ sk p : V, ScS E k sk ∧ RH E ch sk p ∧ RH E p k
        m) (fX (fX (fA (fSc z2 z1) (fA (fR (fc ch) z1 z0) (fR z0 z2 z3)))))
      have hgf : Fn E g (om J) (om J) := fnMk J _
        (fun k hk => by
          have hpf := (hall_good _ (sOm J hk)).2.1
          have hkk : E k (sC J k) := (mSc J k k).mpr (.inr rfl)
          exact ⟨aP J (aP J ch (sC J k)) k, apMm J hpf hkk, sC J k, _, mSc J k, apRl J hch (sOm J
            hk), apRl J hpf hkk⟩)
        (fun k _ _ hk _ _ ⟨s₁, p1, hs₁, hc1, hr₁⟩ ⟨s₂, p2, hs₂, hc2, hr₂⟩ => by
          rw [(scI J k s₁).mp hs₁] at hc1; rw [(scI J k s₂).mp hs₂] at hc2
          have hpe := (hch.2 _ (sOm J hk)).2 p1 p2 hc1 hc2; subst hpe
          have hpf := (apEq J hch (sOm J hk) hc1 ▸ (hall_good _ (sOm J hk)).2.1)
          exact (hpf.2 k ((mSc J k k).mpr (.inr rfl))).2 _ _ hr₁ hr₂)
      have hch_eq : ∀ k, E k (om J) → rF J g k = aP J ch k := fun k hk => by
        have hsub : Sub E k (om J) := fun i hi => mOm J hk hi
        have hind := omD J (P := fun r => ∀ p : V, RH E ch r p → Rst E g r p) (fU (fI (fR (fc ch)
          z1 z0) (fRs (fc g) z1 z0)))
          (fun p hp => by
            rw [← apEq J hch (zOm J) hp, hch0]
            exact (isRestriction_iff J g (eM J) (eM J)).mpr ((emI J _).mp fun pr hpr => by
              rcases (isRestriction_resFunc J g (eM J) pr).mp hpr with ⟨_, i, _, hi, _⟩
              exact not_mem_emp J i hi).symm)
          (fun r hr ih p hpr => by
            have hpe := apEq J hch (sOm J hr) hpr; subst hpe
            have hprev := (isRestriction_iff J g r _).mp (ih _ (apRl J hch hr))
            obtain ⟨m, hm, hsn⟩ := hstep_snoc r hr; have hpf := (hall_good r hr).2.1
            have hgr : aP J g r = m := apEq J hgf hr ((rMk J _ _ _ r m).mpr ⟨hr, hm, sC J r, aP J
              ch (sC J r), mSc J r, apRl J hch (sOm J hr), hsn.symm ▸ (rAp J (isFunc_snoc J hr hpf
              hm) ((mSc J r r).mpr (.inr rfl))).mpr (app_snoc_self J hr hpf hm).symm⟩)
            have hsr : Sub E (sC J r) (om J) := fun i hi => mOm J (sOm J hr) hi
            have hsrr : Sub E r (om J) := fun i hi => mOm J hr hi
            refine (isRestriction_iff J g _ _).mpr ?_
            rw [hsn]
            refine fnX J (isFunc_snoc J hr hpf hm) (fnRs J hgf hsr) fun i hi => ?_
            rw [apRs J hgf hsr hi]
            rcases (mSc J r i).mp hi with hlt | rfl
            · rw [app_snoc_lt J hr hpf hm hlt, hprev, apRs J hgf hsrr hlt]
            · rw [app_snoc_self J hr hpf hm, hgr]) k hk
        have _ := hsub; exact ((isRestriction_iff J g k _).mp (hind _ (apRl J hch hk))).symm
      obtain ⟨f, hf, hfol, hev⟩ := pl2 J hτ hgf
      obtain ⟨tr, htr, h0, hst⟩ := davisTrace_exists J hf
      obtain ⟨_, hgrow, _⟩ := dTr J hf htr h0 hst
      have hxout : DOu J f x := by
        obtain ⟨x', hx'⟩ := (davisOut_exists_unique J hf).1; have hx'f := (mFs J _ _ x').mp hx'.1
        have hxe : x' = x := fnX J hx'f hxf fun l hl => by
          let k := sC J l; have hk := sOm J hl; have hdk := dbO J hk
          have hsub_dk : Sub E (dbl J k) (om J) := fun j hj => mOm J hdk hj
          have htrun : TauRun (aP J ch k) k (rF J f (dbl J k)) := by
            refine ⟨hk, (hall_good k hk).2.1, dbl J k, (bAd J hk hk _).mpr rfl, fnRs J hf hsub_dk,
              fun i di z hi hdi hpz => ?_, fun j s z hj hjo hs hτz => ?_⟩
            · have hio := mOm J hk hi
              rw [(bAd J hio hio di).mp hdi]
              have hlt : E (dbl J i) (dbl J k) := omT J hdk (adL J hio hio hk hi) (adC J hio hk ▸
                adL J hk hio hk hi)
              have hsubk : Sub E k (om J) := fun j hj => mOm J hk hj
              change RH E (rF J f (dbl J k)) (dbl J i) z
              rw [rAp J (fnRs J hf hsub_dk) hlt, apRs J hf hsub_dk hlt, hev i hio, ← apRs J hgf
                hsubk hi]; rw [hch_eq k hk]
              exact (apEq J (hall_good k hk).2.1 hi hpz).symm
            · have hjo' := hsub_dk j hj
              have hse : s = rF J f j := by
                rw [(isRestriction_iff J _ j s).mp hs]
                refine J.1 _ _ fun pr => ?_
                rw [isRestriction_resFunc J, isRestriction_resFunc J, isRestriction_resFunc J]
                exact ⟨fun ⟨⟨hpf, _⟩, h⟩ => ⟨hpf, h⟩, fun ⟨hpf, r, y, hrj, hop⟩ => ⟨⟨hpf, r, y, omT
                  J hdk hrj hj, hop⟩, r, y, hrj, hop⟩⟩
              rw [hse] at hτz
              rw [rAp J (fnRs J hf hsub_dk) hj, apRs J hf hsub_dk hj, hfol j hjo' hjo, apEq J hτ
                (resFunc_mem_oddSeq J hf hjo' hjo) hτz]
          have hds := (isDavisStem_trace J hf htr h0 hst hdk _).mpr rfl
          have hts : TauStem (aP J ch k) (aP J tr (dbl J k)) := ⟨k, dbl J k, _, htrun, (bAd J hk hk
            _).mpr rfl, hds⟩
          rcases (hall_good k hk).2.2 with ⟨u, hu, hux⟩
          obtain ⟨u0, _, hu₀⟩ := hts_exu hk (hall_good k hk).2.1
          have hue : u = aP J tr (dbl J k) := ((hu₀ u).mp hu).trans ((hu₀ _).mp hts).symm
          subst hue
          rcases seqLen_spec J (apMm J htr hdk) with ⟨hlu, hfu⟩
          have hll := hgrow l hl
          have h1 := (isBinPrefix_iff J hlu hfu hx'f).mp (hx'.2 _ _ _ hdk (isRestriction_resFunc J
            f _) hds) l hll
          have h2 := (isBinPrefix_iff J hlu hfu hxf).mp hux l hll; exact h1.trans h2.symm
        exact hxe ▸ hx'
      exact hwII f hf hfol ((mSp J _ _ f).mpr ⟨(mFs J _ _ f).mpr hf, x, hxa, hxout⟩)
    have hnsc := ijN J
    let fcnt := mR J a (om J) (R := fun x c => (∃ p : V, E p (fSq J (om J)) ∧ RH E (nCd J) p c ∧
      Iso p x) ∧ ∀ c' : V, E c' (om J) → (∃ p : V, E p (fSq J (om J)) ∧ RH E (nCd J) p c' ∧ Iso p
      x) → c = c' ∨ E c c') (fA (fBX (fc (fSq J (om J))) (fA (fR (fc (nCd J)) z0 z2) (fS2 hIsoDef
      z0 z1))) (fU (fI (fM z0 (fc (om J))) (fI (fBX (fc (fSq J (om J))) (fA (fR (fc (nCd J)) z0 z1)
      (fS2 hIsoDef z0 z2))) (fO (fQ z2 z0) (fM z2 z0))))))
    have hff : Fn E fcnt a (om J) := fnMk J _
      (fun x hx => by
        obtain ⟨p, hp, hpx⟩ := hiso_cov x hx
        obtain ⟨c, hc, hpc, hmin⟩ := om_min J (P := fun c' => ∃ p : V, E p (fSq J (om J)) ∧ RH E
          (nCd J) p c' ∧ Iso p x) (fBX (fc (fSq J (om J))) (fA (fR (fc (nCd J)) z0 z1) (fS2 hIsoDef
          z0 (fc x)))) ⟨aP J (nCd J) p, apMm J hnsc.1 hp, p, hp, apRl J hnsc.1 hp, hpx⟩
        exact ⟨c, hc, hpc, hmin⟩)
      (fun _ c1 c2 _ hc1 hc2 ⟨h₁, hm₁⟩ ⟨h₂, hm2⟩ => by
        rcases hm₁ c2 hc2 h₂ with h | h12
        · exact h
        · rcases hm2 c1 hc1 h₁ with h | h21
          · exact h.symm
          · exact exF (omI J hc1 (omT J hc1 h12 h21)))
    have hfinj : IFn E fcnt a (om J) :=
      ⟨hff, fun x1 x2 c hx₁ hx2 r1 r2 => by
        rcases ((rMk J a _ _ x1 c).mp r1).2.2.1 with ⟨p1, hp₁, hc1, hi1⟩
        rcases ((rMk J a _ _ x2 c).mp r2).2.2.1 with ⟨p2, hp₂, hc2, hi₂⟩
        have hpe := hnsc.2 p1 p2 c hp₁ hp₂ hc1 hc2; subst hpe
        exact hiso_uniq (ha x1 hx₁) (ha x2 hx2) hi1 hi₂⟩
    exact exF (hunc (ctI J hfinj))
private lemma not_ad_of_omegaOneWellOrder (J : ZM E) {w r : V} (hw1 : IsOmegaOneWellOrder E w r) :
  ¬ HAD E w := by
  intro had; obtain ⟨ι, hι⟩ := embed_om_of_uncountable_wo J hw1.1 hw1.2.1
  have had_om : HAD E (om J) := ad_of_inj J hι (zOm J) had
  let i2 := mR J (two J) (om J) (R := fun b y => b = y) (fQ z0 z1)
  have hi2 : IFn E i2 (two J) (om J) := ⟨fnMk J _ (fun b hb => ⟨b, ((mem_two J b).mp hb).elim (fun
    h => h ▸ zOm J) (fun h => h ▸ oOm J), rfl⟩) (fun _ _ _ _ _ _ h₁ h₂ => h₁.symm.trans h₂), fun b1
    b2 y _ _ r1 r2 => ((rMk J _ _ _ b1 y).mp r1).2.2.trans ((rMk J _ _ _ b2 y).mp r2).2.2.symm⟩
  have had_two : HAD E (two J) := ad_of_inj J hi2 (zero_mem_two J) had_om
  obtain ⟨code, hcode⟩ := mycielski_inject_cantor J hw1 had; let C := fS J (om J) (two J)
  let a := rgS J code w C
  have hasub : Sub E a C := fun x hx => ((mSp J C _ x).mp hx).1
  have hbij := bjR J hcode
  have ha_unc : ¬ Cnt E a := fun hc => hw1.2.1 (ctB J (bjI J hbij) hc)
  obtain ⟨emb, hemb⟩ := davis_perfect_set J had_om hasub ha_unc
  have hcw : IFn E (cF J (iF J code w a) emb C w) C w := isInj_comp J hemb (bjI J hbij).1
  obtain ⟨rc, hworc⟩ := wo_pullback J hw1.1 hcw; exact not_ad_two_of_wo J hworc had_two
private lemma not_ad_of_firstUncountableOrdinal (J : ZM E) {w1 : V} (hw1 :
  IsFirstUncountableOrdinal E w1) : ¬ HAD E w1 := by
  rcases hw1 with ⟨⟨htrans, hirr, helt, htri, hwf⟩, hunc, hcnt⟩
  let r := mR J w1 w1 (R := fun x y => E x y) (fM z0 z1)
  have hwo : SWO E w1 r :=
    ⟨fun p hp => by
        obtain ⟨x, y, hx, hy, rfl, _⟩ := (mMk J w1 w1 _ p).mp hp
        exact ⟨x, y, hx, hy, opIs J x y⟩,
      fun x hx h => hirr x hx ((rMk J w1 w1 _ x x).mp h).2.2,
      fun x y z hx hy hz h₁ h₂ => (rMk J w1 w1 _ x z).mpr ⟨hx, hz, helt x y z hx hy hz ((rMk J w1
        w1 _ x y).mp h₁).2.2 ((rMk J w1 w1 _ y z).mp h₂).2.2⟩,
      fun x y hx hy => (htri x y hx hy).elim (fun h => .inl ((rMk J w1 w1 _ x y).mpr ⟨hx, hy, h⟩))
        (fun h => .inr (h.imp_right fun h' => (rMk J w1 w1 _ y x).mpr ⟨hy, hx, h'⟩)),
      fun s hs hne => by
        obtain ⟨m, hms, hmin⟩ := hwf s hs hne
        exact ⟨m, hms, fun x hxs => (hmin x hxs).imp_right fun h => (rMk J w1 w1 _ m x).mpr ⟨hs m
          hms, hs x hxs, h⟩⟩⟩
  refine not_ad_of_omegaOneWellOrder J ⟨hwo, hunc, fun a seg ha hseg => ?_⟩
  have hse : seg = a := J.1 seg a fun x => (hseg x).trans ⟨fun ⟨_, hr⟩ => ((rMk J w1 w1 _ x a).mp
    hr).2.2, fun hxa => ⟨htrans a x ha hxa, (rMk J w1 w1 _ x a).mpr ⟨htrans a x ha hxa, ha, hxa⟩⟩⟩
  exact hse ▸ hcnt a ha
private lemma choice_of_ad_pset (J : ZM E) {x : V} (had : HAD E (pS J x)) : ∃ c : V, Fn E c (pS J
  x) (pS J x) ∧ ∀ s : V, E s (pS J x) → s ≠ eM J → ∃ z : V, E z s ∧ aP J c s = sG J z := by
  let px := pS J x
  let pay := sS J (fS J (om J) px) (P := fun f => ∃ s t : V, RH E f (eM J) s ∧ ¬ ESt E s ∧ RH E f
    (one J) t ∧ ¬ ∃ z : V, E z s ∧ UPr E z z t) (fX (fX (fA (fR z2 (fc (eM J)) z1) (fA (fN
    (fo_isEmpty z1)) (fA (fR z2 (fc (one J)) z0) (fN (fBX z1 (fUp z0 z0 z1))))))))
  rcases adE J had (fun f hf => ((mSp J _ _ f).mp hf).1) with
    ⟨σ, hσ, hwI⟩ | ⟨τ, hτ, hwII⟩
  · have hemp_ev : E (eM J) (evS J px) := (mES J px _).mpr ⟨eM J, even_zero J, isFunc_emp J px⟩
    let s0 := aP J σ (eM J); have hs₀ : E s0 px := apMm J hσ hemp_ev
    have ⟨t0, ht0, hok⟩ : ∃ t0 : V, E t0 px ∧ (s0 ≠ eM J → ∃ z : V, E z s0 ∧ UPr E z z t0) := by
      by_cases he : s0 = eM J
      · exact ⟨eM J, (mPs J x _).mpr fun z hz => exF (not_mem_emp J z hz), fun h => exF (h he)⟩
      · obtain ⟨z, hz⟩ := nonempty_of_ne_emp J he
        refine ⟨sG J z, (mPs J x _).mpr fun w hw => ?_, fun _ => ⟨z, hz, mUp J z z⟩⟩
        rw [mSg J] at hw; exact hw ▸ (mPs J x s0).mp hs₀ z hz
    let g := mR J (om J) px (R := fun _ y => y = t0) (fQ z1 (fc t0))
    have hgf : Fn E g (om J) px := fnMk J _ (fun _ _ => ⟨t0, ht0, rfl⟩) (fun _ _ _ _ _ _ h₁ h₂ =>
      h₁.trans h₂.symm)
    obtain ⟨f, hf, hfol, hodd⟩ := plI J hσ hgf
    have hf0 : aP J f (eM J) = s0 := by
      rw [hfol (eM J) (even_zero J)]
      have hre : rF J f (eM J) = eM J := (emI J _).mp fun p hp => by
        rcases (isRestriction_resFunc J f (eM J) p).mp hp with ⟨_, k, _, hk, _⟩
        exact not_mem_emp J k hk
      rw [hre]
    have hd10 : dbl1 J (eM J) = one J := by rw [dbl1, dbl_zero J]; rfl
    have hf1 : aP J f (one J) = t0 := by
      rw [← hd10, hodd (eM J) (zOm J)]
      exact apEq J hgf (zOm J) ((rMk J _ px _ _ t0).mpr ⟨zOm J, ht0, rfl⟩)
    have hfp : E f pay := hwI f hf hfol
    rcases ((mSp J (fS J (om J) px) _ f).mp hfp).2 with ⟨s, t, hs, hne, ht, hnz⟩
    have hse := (apEq J hf (zOm J) hs).symm.trans hf0; subst hse
    have hte := (apEq J hf (oOm J) ht).symm.trans hf1; subst hte
    exact exF (hnz (hok fun h => hne ((emI J _).mpr h)))
  · let c := mR J px px (R := fun s t => ∃ q : V, UPr E (oP J (eM J) s) (oP J (eM J) s) q ∧ RH E τ
      q t) (fX (fA (fX (fA (fOp (fc (eM J)) z2 z0) (fUp z0 z0 z1))) (fR (fc τ) z0 z2)) |> fun d =>
      fo_congr d fun zs => ⟨fun ⟨q, ⟨pr, hpr, hq⟩, hr⟩ => ⟨q, (opIf J _ _ pr).mp hpr ▸ hq, hr⟩, fun
      ⟨q, hq, hr⟩ => ⟨q, ⟨_, opIs J _ _, hq⟩, hr⟩⟩)
    have hq_odd : ∀ {s}, E s px → E (sG J (oP J (eM J) s)) (odS J px) := by
      intro s hs
      have hsn : snoc J (eM J) (eM J) s = sG J (oP J (eM J) s) := J.1 _ _ fun p => (mBu J _ _
        p).trans ⟨fun h => h.resolve_left (not_mem_emp J p), Or.inr⟩
      exact (mOS J px _).mpr ⟨one J, oOm J, not_even_one J, hsn ▸ isFunc_snoc J (zOm J) (isFunc_emp
        J px) hs⟩
    have hcf : Fn E c px px := fnMk J _ (fun s hs => ⟨aP J τ (sG J (oP J (eM J) s)), apMm J hτ
      (hq_odd hs), _, mUp J _ _, apRl J hτ (hq_odd hs)⟩)
      (fun s _ _ hs _ _ ⟨q1, hq1, r1⟩ ⟨q2, hq2, r2⟩ => by
        rw [(upI J _ _ q1).mp hq1] at r1; rw [(upI J _ _ q2).mp hq2] at r2
        exact (hτ.2 _ (hq_odd hs)).2 _ _ r1 r2)
    refine ⟨c, hcf, fun s hs hsne => ?_⟩
    let g := mR J (om J) px (R := fun _ y => y = s) (fQ z1 (fc s))
    have hgf : Fn E g (om J) px := fnMk J _ (fun _ _ => ⟨s, hs, rfl⟩) (fun _ _ _ _ _ _ h₁ h₂ =>
      h₁.trans h₂.symm)
    obtain ⟨f, hf, hfol, hev⟩ := pl2 J hτ hgf
    have hf0 : aP J f (eM J) = s := by
      rw [← dbl_zero J, hev (eM J) (zOm J)]
      exact apEq J hgf (zOm J) ((rMk J _ px _ _ s).mpr ⟨zOm J, hs, rfl⟩)
    have hres1 : rF J f (one J) = sG J (oP J (eM J) s) := by
      refine J.1 _ _ fun p => ?_
      rw [isRestriction_resFunc J, mSg J]
      refine ⟨fun ⟨hpf, k, y, hk, hop⟩ => ?_, fun hpe => ?_⟩
      · rw [(mem_one J k).mp hk] at hop
        have hpe := (opIf J _ y p).mp hop; subst hpe
        have hye := (apEq J hf (zOm J) ((relHolds_iff J f _ y).mpr hpf)).symm.trans hf0; rw [hye]
      · subst hpe
        exact ⟨(relHolds_iff J f _ s).mp (hf0 ▸ apRl J hf (zOm J)), eM J, s, (mem_one J _).mpr rfl,
          opIs J _ s⟩
    have hf1 : aP J f (one J) = aP J c s := by
      rw [hfol (one J) (oOm J) (not_even_one J), hres1]
      exact (apEq J hcf hs ((rMk J px px _ s _).mpr ⟨hs, apMm J hτ (hq_odd hs), _, mUp J _ _, apRl
        J hτ (hq_odd hs)⟩)).symm
    obtain ⟨z, hz, hup⟩ : ∃ z : V, E z s ∧ UPr E z z (aP J c s) := byC fun hnz => hwII f hf hfol
      (show E f pay from (mSp J (fS J (om J) px) _ f).mpr ⟨(mFs J _ px f).mpr hf, s, aP J c s, (rAp
      J hf (zOm J)).mpr hf0.symm, fun he => hsne ((emI J s).mp he), (rAp J hf (oOm J)).mpr
      hf1.symm, hnz⟩)
    exact ⟨z, hz, (upI J z z _).mp hup⟩
private lemma zermelo_well_ordering (J : ZM E) {x c : V} (hc : Fn E c (pS J x) (pS J x)) (hcs : ∀ s
  : V, E s (pS J x) → s ≠ eM J → ∃ z : V, E z s ∧ aP J c s = sG J z) : ∃ r : V, SWO E x r := by
  let px := pS J x
  let gSet : V → V := fun a =>
    let diff := sS J x (P := fun z => ¬ E z a) (fN (fM z0 (fc a)))
    bU J a (aP J c diff)
  have gSet_spec : ∀ {a}, E a px → a ≠ x → ∃ z : V, E z x ∧ ¬ E z a ∧ gSet a = bU J a (sG J z) ∧ E
    (gSet a) px := by
    intro a ha hne; have hasub := (mPs J x a).mp ha
    let diff := sS J x (P := fun z => ¬ E z a) (fN (fM z0 (fc a)))
    have hdp : E diff px := (mPs J x diff).mpr fun z hz => ((mSp J x _ z).mp hz).1
    have hdne : diff ≠ eM J := fun he => hne (J.1 a x fun z => ⟨hasub z, fun hzx => byC fun hza =>
      not_mem_emp J z (he ▸ (mSp J x _ z).mpr ⟨hzx, hza⟩)⟩)
    obtain ⟨z, hzd, hcd⟩ := hcs diff hdp hdne
    rcases (mSp J x _ z).mp hzd with ⟨hzx, hza⟩
    have hge : gSet a = bU J a (sG J z) := congrArg (bU J a) hcd
    refine ⟨z, hzx, hza, hge, (mPs J x _).mpr fun w hw => ?_⟩
    rw [hge, mBu J, mSg J] at hw
    exact hw.elim (hasub w) fun h => h ▸ hzx
  let IsGStep : V → V → Prop := fun a b => ∃ diff t : V, (∀ z : V, E z diff ↔ E z x ∧ ¬ E z a) ∧ RH
    E c diff t ∧ ∀ z : V, E z b ↔ E z a ∨ E z t
  have hGSDef : FOD E 2 (fun zs => IsGStep (zs 0) (zs 1)) := fX (fX (fA (fU (fE (fM z0 z2) (fA (fM
    z0 (fc x)) (fN (fM z0 z3))))) (fA (fR (fc c) z1 z0) (fU (fE (fM z0 z4) (fO (fM z0 z3) (fM z0
    z1)))))))
  have gs_iff : ∀ {a}, E a px → ∀ b, IsGStep a b ↔ b = gSet a := fun {a} _ b => by
    let diff := sS J x (P := fun z => ¬ E z a) (fN (fM z0 (fc a)))
    have hdp : E diff px := (mPs J x diff).mpr fun z hz => ((mSp J x _ z).mp hz).1
    refine ⟨fun ⟨d, t, hd, hct, hb⟩ => ?_, fun hbe => ?_⟩
    · have hde : d = diff := J.1 d diff fun z => (hd z).trans (show E z diff ↔ E z x ∧ ¬ E z a from
        mSp J x _ z).symm
      have hte := apEq J hc hdp (hde ▸ hct)
      exact J.1 b (gSet a) fun z => by
        have hm : E z (gSet a) ↔ E z a ∨ E z t := by
          have := mBu J a (aP J c diff) z; dsimp only [gSet]
          change E z (bU J a (aP J c diff)) ↔ _; rwa [← hte]
        exact (hb z).trans hm.symm
    · subst hbe
      exact ⟨diff, aP J c diff, mSp J x _, apRl J hc hdp, mBu J a _⟩
  let IsTower : V → Prop := fun t => Sub E t px ∧ (∀ a b : V, E a t → a ≠ x → IsGStep a b → E b t)
    ∧ (∀ d u : V, Sub E d t → (∀ z : V, E z u ↔ ∃ a : V, E a d ∧ E z a) → E u t)
  have hTowDef : FOD E 1 (fun zs => IsTower (zs 0)) := fA (fo_isSub z0 (fc px)) (fA (fU (fU (fI (fM
    z1 z2) (fI (fNe z1 (fc x)) (fI (fS2 hGSDef z1 z0) (fM z0 z2)))))) (fU (fU (fI (fo_isSub z1 z2)
    (fI (fU (fE (fM z0 z1) (fBX z2 (fM z1 z0)))) (fM z0 z2))))))
  have tow_iff : ∀ t, IsTower t ↔ Sub E t px ∧ (∀ a, E a t → a ≠ x → E (gSet a) t) ∧ (∀ d, Sub E d
    t → E (sU J d) t) := fun t => and_congr_right fun hsub => and_congr ⟨fun h a ha hne => h a
    (gSet a) ha hne ((gs_iff (hsub a ha) _).mpr rfl), fun h a b ha hne hgs => (gs_iff (hsub a ha)
    b).mp hgs ▸ h a ha hne⟩ ⟨fun h d hd => h d (sU J d) hd (mSU J d), fun h d u hd hu => (J.1 u (sU
    J d) fun z => (hu z).trans (mSU J d z).symm) ▸ h d hd⟩
  let M := sS J px (P := fun a => ∀ t : V, IsTower t → E a t) (fU (fI (fS1 hTowDef z0) (fM z1 z0)))
  have hMsub : Sub E M px := fun a ha => ((mSp J px _ a).mp ha).1
  have hMg : ∀ {a}, E a M → a ≠ x → E (gSet a) M := fun {a} ha hne => (mSp J px _ _).mpr
    ⟨(gSet_spec (hMsub a ha) hne).choose_spec.2.2.2, fun t ht => ((tow_iff t).mp ht).2.1 a (((mSp J
    px _ a).mp ha).2 t ht) hne⟩
  have hMu : ∀ {d}, Sub E d M → E (sU J d) M := fun {d} hd =>
    (mSp J px _ _).mpr ⟨(mPs J x _).mpr fun z hz => by
        obtain ⟨a, had, hza⟩ := (mSU J d z).mp hz
        exact (mPs J x a).mp (hMsub a (hd a had)) z hza,
      fun t ht => ((tow_iff t).mp ht).2.2 d fun a had => ((mSp J px _ a).mp (hd a had)).2 t ht⟩
  have hMmin : ∀ {t}, IsTower t → Sub E M t := fun ht a ha => ((mSp J px _ a).mp ha).2 _ ht
  let Extreme : V → Prop := fun a => E a M ∧ ∀ b : V, E b M → Sub E b a → b ≠ a → Sub E (gSet b) a
  have hExt : ∀ a, E a M → Extreme a := by
    let T := sS J M (P := fun a => ∀ b gb : V, E b M → Sub E b a → b ≠ a → IsGStep b gb → Sub E gb
      a) (fU (fU (fI (fM z1 (fc M)) (fI (fo_isSub z1 z2) (fI (fNe z1 z2) (fI (fS2 hGSDef z1 z0)
      (fo_isSub z0 z2)))))))
    have mem_T : ∀ a, E a T ↔ Extreme a := fun a => (mSp J M _ a).trans (and_congr_right fun _ =>
      ⟨fun h b hb hba hne => h b (gSet b) hb hba hne ((gs_iff (hMsub b hb) _).mpr rfl), fun h b gb
      hb hba hne hgs => (gs_iff (hMsub b hb) gb).mp hgs ▸ h b hb hba hne⟩)
    have hcomp : ∀ {a}, Extreme a → a ≠ x → ∀ b, E b M → Sub E b a ∨ Sub E (gSet a) b := by
      intro a ⟨haM, haex⟩ hax; let ga := gSet a
      let U := sS J M (P := fun b => Sub E b a ∨ Sub E ga b) (fO (fo_isSub z0 (fc a)) (fo_isSub (fc
        ga) z0))
      have hUtow : IsTower U := (tow_iff U).mpr ⟨fun b hb => hMsub b ((mSp J M _ b).mp hb).1,
          fun b hb hbx => by
            rcases (mSp J M _ b).mp hb with ⟨hbM, hba | hgab⟩
            · refine (mSp J M _ _).mpr ⟨hMg hbM hbx, ?_⟩
              by_cases he : b = a
              · subst he; exact .inr fun _ h => h
              · exact .inl (haex b hbM hba he)
            · exact (mSp J M _ _).mpr ⟨hMg hbM hbx, .inr fun z hz => (mBu J b _ z).mpr (.inl (hgab
                z hz))⟩,
          fun d hd => (mSp J M _ _).mpr
            ⟨hMu fun b hb => ((mSp J M _ b).mp (hd b hb)).1, by
              by_cases hex : ∃ b, E b d ∧ Sub E ga b
              · rcases hex with ⟨b, hbd, hgab⟩
                exact .inr fun z hz => (mSU J d z).mpr ⟨b, hbd, hgab z hz⟩
              · refine .inl fun z hz => ?_
                obtain ⟨b, hbd, hzb⟩ := (mSU J d z).mp hz
                rcases ((mSp J M _ b).mp (hd b hbd)).2 with hba | hgab
                · exact hba z hzb
                · exact exF (hex ⟨b, hbd, hgab⟩)⟩⟩
      intro b hbM; exact ((mSp J M _ b).mp (hMmin hUtow b hbM)).2
    have hTtow : IsTower T := (tow_iff T).mpr ⟨fun a ha => hMsub a ((mem_T a).mp ha).1, fun a ha
      hax => (mem_T (gSet a)).mpr ⟨hMg ((mem_T a).mp ha).1 hax,
          fun b hbM hbga hbne => by
            have hae := (mem_T a).mp ha
            rcases hcomp hae hax b hbM with hba | hgab
            · by_cases he : b = a
              · subst he; exact fun _ h => h
              · exact fun z hz => (mBu J a _ z).mpr (.inl (hae.2 b hbM hba he z hz))
            · exact exF (hbne (J.1 b _ fun z => ⟨hbga z, hgab z⟩))⟩,
        fun d hd => (mem_T (sU J d)).mpr ⟨hMu fun a had => ((mem_T a).mp (hd a had)).1,
            fun b hbM hbu hbne => by
              obtain ⟨w, hwu, hwb⟩ : ∃ w, E w (sU J d) ∧ ¬ E w b := byC fun h => hbne (J.1 b _ fun
                z => ⟨hbu z, fun hzu => byC fun hzb => h ⟨z, hzu, hzb⟩⟩)
              obtain ⟨a, had, hwa⟩ := (mSU J d w).mp hwu; have hae := (mem_T a).mp (hd a had)
              by_cases hax' : a = x
              · subst hax'
                intro z hz
                have hbx : b ≠ a := fun hbe => hwb (hbe ▸ hwa)
                exact (mSU J d z).mpr ⟨a, had, (mPs J a _).mp (gSet_spec (hMsub b hbM)
                  hbx).choose_spec.2.2.2 z hz⟩
              · rcases hcomp hae hax' b hbM with hba | hgab
                · have hne' : b ≠ a := fun hbe => hwb (hbe ▸ hwa)
                  exact fun z hz => (mSU J d z).mpr ⟨a, had, hae.2 b hbM hba hne' z hz⟩
                · exact exF (hwb (hgab w ((mBu J a _ w).mpr (.inl hwa))))⟩⟩
    exact fun a haM => (mem_T a).mp (hMmin hTtow a haM)
  have hMlin : ∀ {a b}, E a M → E b M → Sub E a b ∨ Sub E b a := by
    intro a b ha hb; by_cases hax : a = x
    · subst hax; exact .inr ((mPs J a b).mp (hMsub b hb))
    · have hU : Sub E b a ∨ Sub E (gSet a) b := by
        let ga := gSet a
        let U := sS J M (P := fun d => Sub E d a ∨ Sub E ga d) (fO (fo_isSub z0 (fc a)) (fo_isSub
          (fc ga) z0))
        have hUt : IsTower U := (tow_iff U).mpr ⟨fun d hd => hMsub d ((mSp J M _ d).mp hd).1,
            fun d hd hdx => by
              rcases (mSp J M _ d).mp hd with ⟨hdM, hda | hgad⟩
              · refine (mSp J M _ _).mpr ⟨hMg hdM hdx, ?_⟩
                by_cases he : d = a
                · subst he; exact .inr fun _ h => h
                · exact .inl ((hExt a ha).2 d hdM hda he)
              · exact (mSp J M _ _).mpr ⟨hMg hdM hdx, .inr fun z hz => (mBu J d _ z).mpr (.inl
                  (hgad z hz))⟩,
            fun d hd => (mSp J M _ _).mpr
              ⟨hMu fun e he => ((mSp J M _ e).mp (hd e he)).1, by
                by_cases hex : ∃ e, E e d ∧ Sub E ga e
                · rcases hex with ⟨e, hed, hgae⟩
                  exact .inr fun z hz => (mSU J d z).mpr ⟨e, hed, hgae z hz⟩
                · exact .inl fun z hz => by
                    obtain ⟨e, hed, hze⟩ := (mSU J d z).mp hz
                    exact (((mSp J M _ e).mp (hd e hed)).2.resolve_right fun hgae => hex ⟨e, hed,
                      hgae⟩) z hze⟩⟩
        exact ((mSp J M _ b).mp (hMmin hUt b hb)).2
      exact hU.elim .inr fun hgab => .inl fun z hza => hgab z ((mBu J a _ z).mpr (.inl hza))
  let predSet : V → V := fun z => sU J (sS J M (P := fun a => ¬ E z a) (fN (fM (fc z) z0)))
  have pred_spec : ∀ {z}, E z x → E (predSet z) M ∧ ¬ E z (predSet z) ∧ gSet (predSet z) = bU J
    (predSet z) (sG J z) := by
    intro z hzx
    let D := sS J M (P := fun a => ¬ E z a) (fN (fM (fc z) z0))
    have hDM : Sub E D M := fun a ha => ((mSp J M _ a).mp ha).1
    have hpM : E (predSet z) M := hMu hDM
    have hnz : ¬ E z (predSet z) := fun hz => by
      obtain ⟨a, had, hza⟩ := (mSU J D z).mp hz; exact ((mSp J M _ a).mp had).2 hza
    have hpx : predSet z ≠ x := fun he => hnz (he.symm ▸ hzx)
    obtain ⟨w, _, hwnp, hge, _⟩ := gSet_spec (hMsub _ hpM) hpx
    have hzw : z = w := byC fun hne => by
      have hgpM : E (gSet (predSet z)) M := hMg hpM hpx
      have hnzg : ¬ E z (gSet (predSet z)) := by
        rw [hge, mBu J, mSg J]; exact fun h => h.elim hnz hne
      have hgd : E (gSet (predSet z)) D := (mSp J M _ _).mpr ⟨hgpM, hnzg⟩
      exact hwnp ((mSU J D w).mpr ⟨gSet (predSet z), hgd, hge.symm ▸ (mBu J _ _ w).mpr (.inr ((mSg
        J w w).mpr rfl))⟩)
    subst hzw; exact ⟨hpM, hnz, hge⟩
  have pred_lt_iff : ∀ {y z}, E y x → E z x → (E y (predSet z) ↔ Sub E (predSet y) (predSet z) ∧
    predSet y ≠ predSet z) := by
    intro y z hyx hzx
    rcases pred_spec hyx with ⟨hyM, hny, _⟩
    rcases pred_spec hzx with ⟨hzM, hnz, hgz⟩
    refine ⟨fun hyz => ⟨?_, fun he => hny (he ▸ hyz)⟩, fun ⟨hsub, hne⟩ => ?_⟩
    · rcases hMlin hyM hzM with h | h
      · exact h
      · exact exF (hny (h y hyz))
    · have hsub' := (hExt _ hzM).2 _ hyM hsub hne
      have hgy := (pred_spec hyx).2.2
      have hym : E y (gSet (predSet y)) := hgy.symm ▸ (mBu J _ _ y).mpr (.inr ((mSg J y y).mpr
        rfl))
      let _ := hnz; let _ := hgz; exact hsub' y hym
  let r := mR J x x (R := fun y z => ∃ a : V, E a M ∧ ¬ E z a ∧ E y a) (fBX (fc M) (fA (fN (fM z2
    z0)) (fM z1 z0)))
  have hr_iff : ∀ {y z}, E y x → E z x → (RH E r y z ↔ E y (predSet z)) := by
    intro y z hyx hzx
    refine (rMk J x x _ y z).trans ⟨fun ⟨_, _, a, haM, hza, hya⟩ => (mSU J _ y).mpr ⟨a, (mSp J M _
      a).mpr ⟨haM, hza⟩, hya⟩, fun h => ?_⟩
    obtain ⟨a, had, hya⟩ := (mSU J _ y).mp h
    rcases (mSp J M _ a).mp had with ⟨haM, hza⟩
    exact ⟨hyx, hzx, a, haM, hza, hya⟩
  refine ⟨r, fun p hp => by
      obtain ⟨y, z, hy, hz, rfl, _⟩ := (mMk J x x _ p).mp hp
      exact ⟨y, z, hy, hz, opIs J y z⟩,
    fun y hy h => (pred_spec hy).2.1 ((hr_iff hy hy).mp h),
    fun y z w hy hz hw h1 h2 => (hr_iff hy hw).mpr (((pred_lt_iff hz hw).mp ((hr_iff hz hw).mp
      h2)).1 y ((hr_iff hy hz).mp h1)),
    fun y z hy hz => ?_, fun s hs ⟨y0, hy0⟩ => ?_⟩
  · rcases hMlin (pred_spec hy).1 (pred_spec hz).1 with h | h
    · by_cases he : predSet y = predSet z
      · right; left
        have hgy : gSet (predSet y) = gSet (predSet z) := congrArg gSet he
        rw [(pred_spec hy).2.2, (pred_spec hz).2.2, he] at hgy
        have hym : E y (bU J (predSet z) (sG J z)) := hgy ▸ (mBu J _ _ y).mpr (.inr ((mSg J y
          y).mpr rfl))
        rcases (mBu J _ _ y).mp hym with h1 | h1
        · exact exF ((pred_spec hy).2.1 (he ▸ h1))
        · exact (mSg J z y).mp h1
      · exact .inl ((hr_iff hy hz).mpr ((pred_lt_iff hy hz).mpr ⟨h, he⟩))
    · by_cases he : predSet z = predSet y
      · right; left
        have hgy : gSet (predSet z) = gSet (predSet y) := congrArg gSet he
        rw [(pred_spec hz).2.2, (pred_spec hy).2.2, he] at hgy
        have hzm : E z (bU J (predSet y) (sG J y)) := hgy ▸ (mBu J _ _ z).mpr (.inr ((mSg J z
          z).mpr rfl))
        rcases (mBu J _ _ z).mp hzm with h1 | h1
        · exact exF ((pred_spec hz).2.1 (he ▸ h1))
        · exact ((mSg J y z).mp h1).symm
      · exact .inr (.inr ((hr_iff hz hy).mpr ((pred_lt_iff hz hy).mpr ⟨h, he⟩)))
  · -- Least element of nonempty `s subseteq x`: `b0 = Union {a in M : a cap s = empty} in M`,
    let D := sS J M (P := fun a => ∀ z : V, E z s → ¬ E z a) (fU (fI (fM z0 (fc s)) (fN (fM z0
      z1))))
    let b₀ := sU J D
    have hb0M : E b₀ M := hMu fun a ha => ((mSp J M _ a).mp ha).1
    have hb0_disj : ∀ z, E z s → ¬ E z b₀ := fun z hzs hzb => by
      obtain ⟨a, had, hza⟩ := (mSU J D z).mp hzb; exact ((mSp J M _ a).mp had).2 z hzs hza
    have hb0x : b₀ ≠ x := fun he => hb0_disj y0 hy0 (he.symm ▸ hs y0 hy0)
    obtain ⟨m, hmx, hmb0, hge, _⟩ := gSet_spec (hMsub b₀ hb0M) hb0x
    have hms : E m s := byC fun hnm => by
      have hgd : E (gSet b₀) D := (mSp J M _ _).mpr ⟨hMg hb0M hb0x, fun z hzs hzg => by
        rw [hge, mBu J, mSg J] at hzg
        exact hzg.elim (hb0_disj z hzs) fun h => hnm (h ▸ hzs)⟩
      exact hmb0 ((mSU J D m).mpr ⟨gSet b₀, hgd, hge.symm ▸ (mBu J _ _ m).mpr (.inr ((mSg J m
        m).mpr rfl))⟩)
    refine ⟨m, hms, fun z hzs => ?_⟩
    by_cases hmz : m = z
    · exact .inl hmz
    · right; refine (hr_iff hmx (hs z hzs)).mpr ?_
      have hsub' : Sub E b₀ (predSet z) := by
        rcases hMlin hb0M (pred_spec (hs z hzs)).1 with h | h
        · exact h
        · by_cases he : predSet z = b₀
          · exact he ▸ fun _ hw => hw
          · exact exF (hb0_disj z hzs ((hExt b₀ hb0M).2 _ (pred_spec (hs z hzs)).1 h he z
              ((pred_spec (hs z hzs)).2.2.symm ▸ (mBu J _ _ z).mpr (.inr ((mSg J z z).mpr rfl)))))
      have hne : b₀ ≠ predSet z := fun he => by
        have hg := congrArg gSet he; rw [hge, (pred_spec (hs z hzs)).2.2, ← he] at hg
        have hm' : E m (bU J b₀ (sG J z)) := hg ▸ (mBu J _ _ m).mpr (.inr ((mSg J m m).mpr rfl))
        exact hmz (((mBu J _ _ m).mp hm').resolve_left hmb0 |> (mSg J z m).mp)
      exact (hExt _ (pred_spec (hs z hzs)).1).2 b₀ hb0M hsub' hne m (hge.symm ▸ (mBu J _ _ m).mpr
        (.inr ((mSg J m m).mpr rfl)))
private lemma not_ad_pset_cantor (J : ZM E) : ¬ HAD E (pS J (fS J (om J) (two J))) := by
  intro had; let C := fS J (om J) (two J)
  let x0 := mR J (om J) (two J) (R := fun _ b => b = eM J) (fQ z1 (fc (eM J)))
  have hx₀ : E x0 C := (mFs J _ _ x0).mpr (fnMk J _ (fun _ _ => ⟨eM J, zero_mem_two J, rfl⟩) (fun _
    _ _ _ _ _ h₁ h₂ => h₁.trans h₂.symm))
  have hsx0 : E (sG J x0) (pS J C) := (mPs J C _).mpr fun z hz => (mSg J x0 z).mp hz ▸ hx₀
  have hemp_p : E (eM J) (pS J C) := (mPs J C _).mpr fun z hz => exF (not_mem_emp J z hz)
  have hne : eM J ≠ sG J x0 := fun h => not_mem_emp J x0 (h.symm ▸ (mSg J x0 x0).mpr rfl)
  let ι := mR J (two J) (pS J C) (R := fun b s => (b = eM J ∧ s = eM J) ∨ (b = one J ∧ s = sG J
    x0)) (fO (fA (fQ z0 (fc (eM J))) (fQ z1 (fc (eM J)))) (fA (fQ z0 (fc (one J))) (fQ z1 (fc (sG J
    x0)))))
  have hι : IFn E ι (two J) (pS J C) := ⟨fnMk J _ (fun b hb => ((mem_two J b).mp hb).elim (fun h =>
    ⟨eM J, hemp_p, .inl ⟨h, rfl⟩⟩) (fun h => ⟨sG J x0, hsx0, .inr ⟨h, rfl⟩⟩))
        (fun _ _ _ _ _ _ o1 o2 => by
          rcases o1 with ⟨b1, rfl⟩ | ⟨b1, rfl⟩ <;> rcases o2 with ⟨b2, rfl⟩ | ⟨b2, rfl⟩
          · rfl
          · exact exF (zero_ne_one J (b1.symm.trans b2))
          · exact exF (zero_ne_one J (b2.symm.trans b1))
          · rfl),
      fun b1 b2 s _ _ r1 r2 => by
        rcases ((rMk J _ _ _ b1 s).mp r1).2.2 with ⟨e₁, s₁⟩ | ⟨e₁, s₁⟩ <;>
          rcases ((rMk J _ _ _ b2 s).mp r2).2.2 with ⟨e₂, s₂⟩ | ⟨e₂, s₂⟩
        · exact e₁.trans e₂.symm
        · exact exF (hne (s₁.symm.trans s₂))
        · exact exF (hne (s₂.symm.trans s₁))
        · exact e₁.trans e₂.symm⟩
  have had2 : HAD E (two J) := ad_of_inj J hι (zero_mem_two J) had
  obtain ⟨c, hc, hcs⟩ := choice_of_ad_pset J had
  obtain ⟨rc, hworc⟩ := zermelo_well_ordering J hc hcs; exact not_ad_two_of_wo J hworc had2
private lemma not_ad_of_powerSetOfReals (J : ZM E) {pr : V} (hpr : IsPowerSetOfReals E pr) : ¬ HAD
  E pr := by
  rcases hpr with ⟨r, add, mul, lt, hF, hpr_eq⟩
  rw [(psI J r pr).mp hpr_eq]
  rcases hF with ⟨⟨rr, hrr, haddF, hmulF, _⟩, haddC, haddA, hmulC, hmulA, hdist,
    hltIrr, hltTr, hltTri, haddLt,
    ⟨zR, oR, hzR, hoR, hzno, hadd0, hneg, hmul1, hinv, hmulPos⟩, hlub⟩
  have hrre : rr = cP J r r := J.1 rr _ fun p => (hrr p).trans (isCartesianProd_cprod J r r p).symm
  subst hrre
  let fadd : V → V → V := fun a b => aP J add (oP J a b)
  let fmul : V → V → V := fun a b => aP J mul (oP J a b)
  let flt : V → V → Prop := fun a b => RH E lt a b
  let fle : V → V → Prop := fun a b => a = b ∨ RH E lt a b
  have addM : ∀ {a b}, E a r → E b r → E (fadd a b) r := fun ha hb => apMm J haddF ((opCp J).mpr
    ⟨ha, hb⟩)
  have mulM : ∀ {a b}, E a r → E b r → E (fmul a b) r := fun ha hb => apMm J hmulF ((opCp J).mpr
    ⟨ha, hb⟩)
  have addB : ∀ {a b}, E a r → E b r → ∀ c, BH E add a b c ↔ c = fadd a b := fun {a b} ha hb c =>
    ⟨fun ⟨xy, hxy, hr⟩ => (rAp J haddF ((opCp J).mpr ⟨ha, hb⟩)).mp ((opIf J a b xy).mp hxy ▸ hr),
    fun hc => ⟨_, opIs J a b, (rAp J haddF ((opCp J).mpr ⟨ha, hb⟩)).mpr hc⟩⟩
  have mulB : ∀ {a b}, E a r → E b r → ∀ c, BH E mul a b c ↔ c = fmul a b := fun {a b} ha hb c =>
    ⟨fun ⟨xy, hxy, hr⟩ => (rAp J hmulF ((opCp J).mpr ⟨ha, hb⟩)).mp ((opIf J a b xy).mp hxy ▸ hr),
    fun hc => ⟨_, opIs J a b, (rAp J hmulF ((opCp J).mpr ⟨ha, hb⟩)).mpr hc⟩⟩
  have addC : ∀ {a b}, E a r → E b r → fadd a b = fadd b a := fun ha hb => (addB hb ha _).mp (haddC
    _ _ _ ha hb ((addB ha hb _).mpr rfl))
  have addA : ∀ {a b c}, E a r → E b r → E c r → fadd (fadd a b) c = fadd a (fadd b c) := fun ha hb
    hc => (addB ha (addM hb hc) _).mp (haddA _ _ _ _ _ _ ha hb hc ((addB ha hb _).mpr rfl) ((addB
    hb hc _).mpr rfl) ((addB (addM ha hb) hc _).mpr rfl))
  have mulC : ∀ {a b}, E a r → E b r → fmul a b = fmul b a := fun ha hb => (mulB hb ha _).mp (hmulC
    _ _ _ ha hb ((mulB ha hb _).mpr rfl))
  have mulA : ∀ {a b c}, E a r → E b r → E c r → fmul (fmul a b) c = fmul a (fmul b c) := fun ha hb
    hc => (mulB ha (mulM hb hc) _).mp (hmulA _ _ _ _ _ _ ha hb hc ((mulB ha hb _).mpr rfl) ((mulB
    hb hc _).mpr rfl) ((mulB (mulM ha hb) hc _).mpr rfl))
  have distL : ∀ {a b c}, E a r → E b r → E c r → fmul a (fadd b c) = fadd (fmul a b) (fmul a c) :=
    fun ha hb hc => ((mulB ha (addM hb hc) _).mp (hdist _ _ _ _ _ _ _ ha hb hc ((addB hb hc _).mpr
    rfl) ((mulB ha hb _).mpr rfl) ((mulB ha hc _).mpr rfl) ((addB (mulM ha hb) (mulM ha hc) _).mpr
    rfl))).symm
  have add0 : ∀ {a}, E a r → fadd a zR = a := fun {a} ha => ((addB ha hzR a).mp (hadd0 _ ha)).symm
  have zadd : ∀ {a}, E a r → fadd zR a = a := fun ha => (addC hzR ha).trans (add0 ha)
  have mul1 : ∀ {a}, E a r → fmul a oR = a := fun {a} ha => ((mulB ha hoR a).mp (hmul1 _ ha)).symm
  have mul0 : ∀ {a}, E a r → fmul a zR = zR := fun {a} ha => by
    have haz := mulM ha hzR; obtain ⟨n, hn, hnn⟩ := hneg _ haz
    have hne := ((addB haz hn zR).mp hnn).symm
    have h1 : fadd (fmul a zR) (fmul a zR) = fmul a zR := (distL ha hzR hzR).symm.trans (congrArg
      (fmul a) (add0 hzR))
    calc fmul a zR = fadd (fmul a zR) zR := (add0 haz).symm
      _ = fadd (fmul a zR) (fadd (fmul a zR) n) := by rw [hne]
      _ = fadd (fadd (fmul a zR) (fmul a zR)) n := (addA haz haz hn).symm
      _ = fadd (fmul a zR) n := by rw [h1]
      _ = zR := hne
  have addLtL : ∀ {a b c}, E a r → E b r → E c r → flt a b → flt (fadd c a) (fadd c b) := fun ha hb
    hc h => haddLt _ _ _ _ _ ha hb hc h ((addB hc ha _).mpr rfl) ((addB hc hb _).mpr rfl)
  have addLtR : ∀ {a b c}, E a r → E b r → E c r → flt a b → flt (fadd a c) (fadd b c) := fun ha hb
    hc h => addC hc ha ▸ addC hc hb ▸ addLtL ha hb hc h
  have mulPos : ∀ {a b}, E a r → E b r → flt zR a → flt zR b → flt zR (fmul a b) := fun ha hb h1 h2
    => hmulPos _ _ _ ha hb h1 h2 ((mulB ha hb _).mpr rfl)
  have ltNot : ∀ {a b}, E a r → E b r → flt a b → flt b a → False := fun ha hb h1 h2 => hltIrr _ ha
    (hltTr _ _ _ ha hb ha h1 h2)
  have leTr : ∀ {a b c}, E a r → E b r → E c r → fle a b → fle b c → fle a c := by
    intro a b c ha hb hc h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · exact .inl rfl
    · exact .inr h2
    · exact .inr h1
    · exact .inr (hltTr _ _ _ ha hb hc h1 h2)
  have leLtTr : ∀ {a b c}, E a r → E b r → E c r → fle a b → flt b c → flt a c := by
    intro a b c ha hb hc h1 h2
    rcases h1 with rfl | h1
    · exact h2
    · exact hltTr _ _ _ ha hb hc h1 h2
  have ltLeTr : ∀ {a b c}, E a r → E b r → E c r → flt a b → fle b c → flt a c := by
    intro a b c ha hb hc h1 h2
    rcases h2 with rfl | h2
    · exact h1
    · exact hltTr _ _ _ ha hb hc h1 h2
  have lt01 : flt zR oR := by
    rcases hltTri zR oR hzR hoR with h | he | h
    · exact h
    · exact exF (hzno he)
    · obtain ⟨no, hno, hno0⟩ := hneg oR hoR
      have he0 := ((addB hoR hno zR).mp hno0).symm
      have hpos : flt zR no := by
        have := addLtR hoR hzR hno h; rwa [he0, zadd hno] at this
      have hsq : fmul no no = oR := by
        have h1 : fadd (fmul no oR) (fmul no no) = zR := (distL hno hoR hno).symm.trans ((congrArg
          (fmul no) he0).trans (mul0 hno))
        rw [mul1 hno] at h1
        calc fmul no no = fadd zR (fmul no no) := (zadd (mulM hno hno)).symm
          _ = fadd (fadd oR no) (fmul no no) := by rw [he0]
          _ = fadd oR (fadd no (fmul no no)) := addA hoR hno (mulM hno hno)
          _ = fadd oR zR := by rw [h1]
          _ = oR := add0 hoR
      exact exF (ltNot hzR hoR (hsq ▸ mulPos hno hno hpos hpos) h)
  let twoR := fadd oR oR; have h2R : E twoR r := addM hoR hoR
  have lt12 : flt oR twoR := by have := addLtL hzR hoR hoR lt01; rwa [add0 hoR] at this
  have lt02 : flt zR twoR := hltTr _ _ _ hzR hoR h2R lt01 lt12; let threeR := fadd twoR oR
  have h3R : E threeR r := addM h2R hoR
  have lt23 : flt twoR threeR := by have := addLtL hzR hoR h2R lt01; rwa [add0 h2R] at this
  have lt03 : flt zR threeR := hltTr _ _ _ hzR h2R h3R lt02 lt23
  have inv_pos : ∀ {a ia}, E a r → E ia r → flt zR a → fmul a ia = oR → flt zR ia := by
    intro a ia ha hia hpa heq
    rcases hltTri zR ia hzR hia with h | rfl | h
    · exact h
    · rw [mul0 ha] at heq; exact exF (hzno heq)
    · obtain ⟨ni, hni, hni0⟩ := hneg ia hia
      have he0 := ((addB hia hni zR).mp hni0).symm
      have hpni : flt zR ni := by
        have := addLtR hia hzR hni h; rwa [he0, zadd hni] at this
      have hsum : fadd oR (fmul a ni) = zR := by
        rw [← heq, ← distL ha hia hni, he0, mul0 ha]
      have := addLtL hzR (mulM ha hni) hoR (mulPos ha hni hpa hpni); rw [add0 hoR, hsum] at this
      exact exF (ltNot hzR hoR lt01 this)
  obtain ⟨half, hhalf, hhalf1⟩ := hinv twoR h2R (fun he => hltIrr zR hzR (he ▸ lt02))
  have h2half : fmul twoR half = oR := ((mulB h2R hhalf oR).mp hhalf1).symm
  have lt0half : flt zR half := inv_pos h2R hhalf lt02 h2half
  have lthalf1 : flt half oR := by
    have hsum : fadd half half = oR := by
      calc fadd half half = fadd (fmul half oR) (fmul half oR) := by rw [mul1 hhalf]
        _ = fmul half twoR := (distL hhalf hoR hoR).symm
        _ = oR := (mulC hhalf h2R).trans h2half
    have := addLtL hzR hhalf hhalf lt0half; rwa [add0 hhalf, hsum] at this
  obtain ⟨inv3, hinv3, hinv31⟩ := hinv threeR h3R (fun he => hltIrr zR hzR (he ▸ lt03))
  have h3inv3 : fmul threeR inv3 = oR := ((mulB h3R hinv3 oR).mp hinv31).symm
  have lt0inv3 : flt zR inv3 := inv_pos h3R hinv3 lt03 h3inv3
  have hinv3_id : fadd inv3 (fmul half inv3) = half := by
    have h3h : fmul threeR half = fadd oR half := by
      calc fmul threeR half = fmul half (fadd twoR oR) := mulC h3R hhalf
        _ = fadd (fmul half twoR) (fmul half oR) := distL hhalf h2R hoR
        _ = fadd oR half := by rw [(mulC hhalf h2R).trans h2half, mul1 hhalf]
    calc fadd inv3 (fmul half inv3)
        = fadd (fmul inv3 oR) (fmul inv3 half) := by rw [mul1 hinv3, mulC hhalf hinv3]
      _ = fmul inv3 (fadd oR half) := (distL hinv3 hoR hhalf).symm
      _ = fmul inv3 (fmul threeR half) := by rw [← h3h]
      _ = fmul (fmul inv3 threeR) half := (mulA hinv3 h3R hhalf).symm
      _ = fmul oR half := by rw [(mulC hinv3 h3R).trans h3inv3]
      _ = half := (mulC hoR hhalf).trans (mul1 hhalf)
  obtain ⟨p3, hp3, hp30, hp3s⟩ := omR J r inv3 hinv3 (H := fun _ prev y => BH E mul prev inv3 y)
    (fBo (fc mul) z1 (fc inv3) z2) (fun _ p _ hp => ⟨fmul p inv3, mulM hp hinv3, (mulB hp hinv3
    _).mpr rfl⟩) (fun _ p y1 y2 _ hp _ _ h₁ h₂ => ((mulB hp hinv3 y1).mp h₁).trans ((mulB hp hinv3
    y2).mp h₂).symm)
  have hp3s' : ∀ n, E n (om J) → aP J p3 (sC J n) = fmul (aP J p3 n) inv3 := fun n hn => (mulB
    (apMm J hp3 hn) hinv3 _).mp (hp3s n hn)
  have hp3_pos : ∀ n, E n (om J) → flt zR (aP J p3 n) := fun n hn => by
    have hi := omD J (P := fun k => ∀ v : V, RH E p3 k v → RH E lt zR v) (fU (fI (fR (fc p3) z1 z0)
      (fR (fc lt) (fc zR) z0)))
      (fun v hv => by rw [← apEq J hp3 (zOm J) hv, hp30]; exact lt0inv3)
      (fun k hk ih v hv => by
        rw [← apEq J hp3 (sOm J hk) hv, hp3s' k hk]
        exact mulPos (apMm J hp3 hk) hinv3 (ih _ (apRl J hp3 hk)) lt0inv3) n hn
    exact hi _ (apRl J hp3 hn)
  let C := fS J (om J) (two J)
  let PSum : V → V → Prop := fun x s => E s (fS J (om J) r) ∧ RH E s (eM J) zR ∧ ∀ n sn v p : V, E
    n (om J) → ScS E n sn → RH E s n v → RH E p3 n p → ((RH E x n (eM J) ∧ RH E s sn v) ∨ (RH E x n
    (one J) ∧ ∃ w : V, BH E add v p w ∧ RH E s sn w))
  have hPSDef : FOD E 2 (fun zs => PSum (zs 0) (zs 1)) := fA (fM z1 (fc (fS J (om J) r))) (fA (fR
    z1 (fc (eM J)) (fc zR)) (fU (fU (fU (fU (fI (fM z3 (fc (om J))) (fI (fSc z3 z2) (fI (fR z5 z3
    z1) (fI (fR (fc p3) z3 z0) (fO (fA (fR z4 z3 (fc (eM J))) (fR z5 z2 z1)) (fA (fR z4 z3 (fc (one
    J))) (fX (fA (fBo (fc add) z2 z1 z0) (fR z6 z3 z0))))))))))))))
  have hps_ex : ∀ {x}, Fn E x (om J) (two J) → ∃ s : V, Fn E s (om J) r ∧ PSum x s ∧ aP J s (eM J)
    = zR ∧ ∀ n, E n (om J) → aP J s (sC J n) = (if aP J x n = eM J then aP J s n else fadd (aP J s
    n) (aP J p3 n)) := by
    intro x hxf
    obtain ⟨s, hs, h0, hst⟩ := omR J r zR hzR (H := fun n v y => (RH E x n (eM J) ∧ y = v) ∨ (RH E
      x n (one J) ∧ ∃ p : V, RH E p3 n p ∧ BH E add v p y)) (fO (fA (fR (fc x) z0 (fc (eM J))) (fQ
      z2 z1)) (fA (fR (fc x) z0 (fc (one J))) (fX (fA (fR (fc p3) z1 z0) (fBo (fc add) z2 z0
      z3)))))
      (fun n v hn hv => by
        rcases (mem_two J _).mp (apMm J hxf hn) with h | h
        · exact ⟨v, hv, .inl ⟨h ▸ apRl J hxf hn, rfl⟩⟩
        · exact ⟨fadd v (aP J p3 n), addM hv (apMm J hp3 hn), .inr ⟨h ▸ apRl J hxf hn, aP J p3 n,
            apRl J hp3 hn, (addB hv (apMm J hp3 hn) _).mpr rfl⟩⟩)
      (fun n v y1 y2 hn hv _ _ o1 o2 => by
        rcases o1 with ⟨r1, rfl⟩ | ⟨r1, q1, hq1, ha1⟩ <;>
          rcases o2 with ⟨r2, rfl⟩ | ⟨r2, q2, hq2, ha2⟩
        · rfl
        · exact exF (zero_ne_one J ((hxf.2 n hn).2 _ _ r1 r2))
        · exact exF (zero_ne_one J ((hxf.2 n hn).2 _ _ r2 r1))
        · rw [← apEq J hp3 hn hq1] at ha1
          rw [← apEq J hp3 hn hq2] at ha2
          exact ((addB hv (apMm J hp3 hn) y1).mp ha1).trans ((addB hv (apMm J hp3 hn) y2).mp
            ha2).symm)
    have hspec : ∀ n, E n (om J) → aP J s (sC J n) = (if aP J x n = eM J then aP J s n else fadd
      (aP J s n) (aP J p3 n)) := by
      intro n hn
      rcases hst n hn with ⟨r0, he⟩ | ⟨r1, q, hq, ha⟩
      · rw [if_pos (apEq J hxf hn r0)]; exact he
      · rw [if_neg (apEq J hxf hn r1 ▸ (zero_ne_one J).symm)]
        rw [← apEq J hp3 hn hq] at ha; exact (addB (apMm J hs hn) (apMm J hp3 hn) _).mp ha
    refine ⟨s, hs, ⟨(mFs J _ r s).mpr hs, h0 ▸ apRl J hs (zOm J), fun n sn v p hn hsn hv hp' =>
      ?_⟩, h0, hspec⟩
    rw [(scI J n sn).mp hsn]; have hve := apEq J hs hn hv; have hpe := apEq J hp3 hn hp'
    have hss := hspec n hn
    rcases (mem_two J _).mp (apMm J hxf hn) with h | h
    · rw [if_pos h] at hss
      exact .inl ⟨h ▸ apRl J hxf hn, (hss.trans hve) ▸ apRl J hs (sOm J hn)⟩
    · rw [if_neg (h.symm ▸ (zero_ne_one J).symm)] at hss
      exact .inr ⟨h ▸ apRl J hxf hn, aP J s (sC J n), hve ▸ hpe ▸ (addB (apMm J hs hn) (apMm J hp3
        hn) _).mpr hss, apRl J hs (sOm J hn)⟩
  have htail_step : ∀ n, E n (om J) → fadd (aP J p3 (sC J n)) (fmul half (aP J p3 (sC J n))) =
        fmul half (aP J p3 n) := fun n hn => by
    have hpn := apMm J hp3 hn; rw [hp3s' n hn]
    calc fadd (fmul (aP J p3 n) inv3) (fmul half (fmul (aP J p3 n) inv3))
        = fadd (fmul (aP J p3 n) inv3) (fmul (aP J p3 n) (fmul half inv3)) := by
          rw [← mulA hhalf hpn hinv3, mulC hhalf hpn, mulA hpn hhalf hinv3]
      _ = fmul (aP J p3 n) (fadd inv3 (fmul half inv3)) := (distL hpn hinv3 (mulM hhalf
        hinv3)).symm
      _ = fmul half (aP J p3 n) := by rw [hinv3_id, mulC hpn hhalf]
  have htail_bound : ∀ {x s}, Fn E x (om J) (two J) → Fn E s (om J) r → (∀ n, E n (om J) → aP J s
    (sC J n) = (if aP J x n = eM J then aP J s n else fadd (aP J s n) (aP J p3 n))) → ∀ k d, E k
    (om J) → E d (om J) → fle (aP J s (sC J (aN J k d))) (fadd (aP J s (sC J k)) (fmul half (aP J
    p3 k))) := by
    intro x s _ hs hspec k d hk hd; have _ := hspec
    let ub := fadd (aP J s (sC J k)) (fmul half (aP J p3 k))
    have hub : E ub r := addM (apMm J hs (sOm J hk)) (mulM hhalf (apMm J hp3 hk))
    have hind := omD J (P := fun j => ∀ n sn v p hp t : V, BH E (adG J) k j n → ScS E n sn → RH E s
      sn v → RH E p3 n p → BH E mul half p hp → BH E add v hp t → (t = ub ∨ RH E lt t ub)) (fU (fU
      (fU (fU (fU (fU (fI (fAd J (fc k) z6 z5) (fI (fSc z5 z4) (fI (fR (fc s) z4 z3) (fI (fR (fc
      p3) z5 z2) (fI (fBo (fc mul) (fc half) z2 z1) (fI (fBo (fc add) z3 z1 z0) (fO (fQ z0 (fc ub))
      (fR (fc lt) z0 (fc ub)))))))))))))))
      (fun n sn v p hp t hn hsn hv hpr hhp ht => by
        have hne := ((bAd J hk (zOm J) n).mp hn).trans (ad0 J hk)
        cases hne; rw [(scI J _ sn).mp hsn] at hv
        rw [← apEq J hs (sOm J hk) hv] at ht; rw [← apEq J hp3 hk hpr] at hhp
        rw [(mulB hhalf (apMm J hp3 hk) hp).mp hhp] at ht
        rw [(addB (apMm J hs (sOm J hk)) (mulM hhalf (apMm J hp3 hk)) t).mp ht]
        exact .inl rfl)
      (fun j hj ih n sn v p hp t hn hsn hv hpr hhp ht => by
        let m := aN J k j; have hm := adO J hk hj; have hsm := sOm J hm; have hssm := sOm J hsm
        have hne : n = sC J m := ((bAd J hk (sOm J hj) n).mp hn).trans (adS J hk hj)
        subst hne; rw [(scI J _ sn).mp hsn] at hv; have hve := (apEq J hs hssm hv).symm
        have hpe := (apEq J hp3 hsm hpr).symm; have hpm := apMm J hp3 hm
        have hpsm := apMm J hp3 hsm; have hvm := apMm J hs hsm; have hvsm := apMm J hs hssm
        have hhpe : hp = fmul half (aP J p3 (sC J m)) := (mulB hhalf hpsm hp).mp (hpe ▸ hhp)
        have hte : t = fadd (aP J s (sC J (sC J m))) (fmul half (aP J p3 (sC J m))) := (addB hvsm
          (mulM hhalf hpsm) t).mp (hve ▸ hhpe ▸ ht)
        have hprev : fle (fadd (aP J s (sC J m)) (fmul half (aP J p3 m))) ub := ih m (sC J m) _ _ _
          _ ((bAd J hk hj m).mpr rfl) (mSc J m) (apRl J hs hsm) (apRl J hp3 hm) ((mulB hhalf hpm
          _).mpr rfl) ((addB hvm (mulM hhalf hpm) _).mpr rfl)
        have hstep_le : fle t (fadd (aP J s (sC J m)) (fmul half (aP J p3 m))) := by
          rw [hte, hspec (sC J m) hsm]; by_cases hb0 : aP J x (sC J m) = eM J
          · rw [if_pos hb0, ← htail_step m hm]
            have h1 := addLtR hzR hpsm (mulM hhalf hpsm) (hp3_pos _ hsm)
            rw [zadd (mulM hhalf hpsm)] at h1
            exact .inr (addLtL (mulM hhalf hpsm) (addM hpsm (mulM hhalf hpsm)) hvm h1)
          · rw [if_neg hb0, addA hvm hpsm (mulM hhalf hpsm), htail_step m hm]
            exact .inl rfl
        exact leTr (hte ▸ addM hvsm (mulM hhalf hpsm)) (addM hvm (mulM hhalf hpm)) hub hstep_le
          hprev) d hd
    let n := aN J k d; have hn := adO J hk hd; have hsn := sOm J hn; have hvn := apMm J hs hsn
    have hpn := apMm J hp3 hn
    have h1 := hind n (sC J n) _ _ _ _ ((bAd J hk hd n).mpr rfl) (mSc J n) (apRl J hs hsn) (apRl J
      hp3 hn) ((mulB hhalf hpn _).mpr rfl) ((addB hvn (mulM hhalf hpn) _).mpr rfl)
    have h2 : flt (aP J s (sC J n)) (fadd (aP J s (sC J n)) (fmul half (aP J p3 n))) := by
      have := addLtL hzR (mulM hhalf hpn) hvn (mulPos hhalf hpn lt0half (hp3_pos n hn)); rwa [add0
        hvn] at this
    exact .inr (ltLeTr hvn (addM hvn (mulM hhalf hpn)) hub h2 h1)
  let IsSum : V → V → Prop := fun x u => E u r ∧ ∃ s : V, PSum x s ∧ (∀ n v : V, E n (om J) → RH E
    s n v → (v = u ∨ RH E lt v u)) ∧ (∀ b : V, E b r → (∀ n v : V, E n (om J) → RH E s n v → (v = b
    ∨ RH E lt v b)) → (u = b ∨ RH E lt u b))
  have hSumDef : FOD E 2 (fun zs => IsSum (zs 0) (zs 1)) := fA (fM z1 (fc r)) (fX (fA (fS2 hPSDef
    z1 z0) (fA (fU (fU (fI (fM z1 (fc (om J))) (fI (fR z2 z1 z0) (fO (fQ z0 z4) (fR (fc lt) z0
    z4)))))) (fU (fI (fM z0 (fc r)) (fI (fU (fU (fI (fM z1 (fc (om J))) (fI (fR z3 z1 z0) (fO (fQ
    z0 z2) (fR (fc lt) z0 z2)))))) (fO (fQ z3 z0) (fR (fc lt) z3 z0))))))))
  have hps_uniq : ∀ {x s₁ s₂}, Fn E x (om J) (two J) → PSum x s₁ → PSum x s₂ → s₁ = s₂ := by
    intro x s₁ s₂ _ ⟨hs₁, h01, hst1⟩ ⟨hs₂, h0₂, hst2⟩; have hf₁ := (mFs J _ r s₁).mp hs₁
    have hf2 := (mFs J _ r s₂).mp hs₂
    refine fnX J hf₁ hf2 fun n hn => ?_
    obtain ⟨v, r1, r2⟩ := omD J (P := fun k => ∃ v : V, RH E s₁ k v ∧ RH E s₂ k v) (fX (fA (fR (fc
      s₁) z1 z0) (fR (fc s₂) z1 z0))) ⟨zR, h01, h0₂⟩
      (fun k hk ⟨v, r1, r2⟩ => by
        have hp := apRl J hp3 hk; have hvm : E v r := apEq J hf₁ hk r1 ▸ apMm J hf₁ hk
        rcases hst1 k _ v _ hk (mSc J k) r1 hp with ⟨hx0, n1⟩ | ⟨hx1, w₁, hw₁, n1⟩ <;>
          rcases hst2 k _ v _ hk (mSc J k) r2 hp with ⟨hx0', n2⟩ | ⟨hx1', w2, hw2, n2⟩
        · exact ⟨v, n1, n2⟩
        · exact exF (zero_ne_one J ((‹Fn E x _ _›.2 k hk).2 _ _ hx0 hx1'))
        · exact exF (zero_ne_one J ((‹Fn E x _ _›.2 k hk).2 _ _ hx0' hx1))
        · have hwe := ((addB hvm (apMm J hp3 hk) w₁).mp hw₁).trans ((addB hvm (apMm J hp3 hk)
            w2).mp hw2).symm
          exact ⟨w₁, n1, hwe ▸ n2⟩) n hn
    exact (apEq J hf₁ hn r1).trans (apEq J hf2 hn r2).symm
  let tern := mR J C r (R := fun x u => IsSum x u) (fS2 hSumDef z0 z1)
  have htf : Fn E tern C r := fnMk J _
    (fun x hx => by
      have hxf := (mFs J _ _ x).mp hx; obtain ⟨s, hsf, hps, hs0, hspec⟩ := hps_ex hxf
      let rg := rgS J s (om J) r
      have hbd : ∀ n, E n (om J) → fle (aP J s n) half := fun n hn => by
        rcases om_zero_or_succ J hn with rfl | ⟨d, hd, rfl⟩
        · rw [hs0]; exact .inr lt0half
        · have h1 := htail_bound hxf hsf hspec (eM J) d (zOm J) hd
          rw [zad J hd] at h1
          have hub_le : fle (fadd (aP J s (one J)) (fmul half (aP J p3 (eM J)))) half := by
            change fle (fadd (aP J s (sC J (eM J))) _) half; rw [hspec _ (zOm J), hs0, hp30]
            by_cases hb0 : aP J x (eM J) = eM J
            · rw [if_pos hb0, zadd (mulM hhalf hinv3)]
              exact .inr (by
                have s := addLtL hzR hinv3 (mulM hhalf hinv3) lt0inv3
                rwa [add0 (mulM hhalf hinv3), addC (mulM hhalf hinv3) hinv3, hinv3_id] at s)
            · rw [if_neg hb0, zadd hinv3, hinv3_id]; exact .inl rfl
          exact leTr (apMm J hsf (sOm J hd)) (addM (apMm J hsf (oOm J)) (mulM hhalf (apMm J hp3
            (zOm J)))) hhalf h1 hub_le
      obtain ⟨u, hur, hub, hlub_u⟩ := hlub rg (fun v hv => ((mSp J r _ v).mp hv).1) ⟨aP J s (eM J),
        (mRg J hsf _).mpr ⟨eM J, zOm J, rfl⟩⟩
        ⟨half, hhalf, fun v hv => by
          obtain ⟨n, hn, rfl⟩ := (mRg J hsf v).mp hv; exact hbd n hn⟩
      exact ⟨u, hur, hur, s, hps, fun n v hn hr => apEq J hsf hn hr ▸ hub _ ((mRg J hsf _).mpr ⟨n,
        hn, rfl⟩),
        fun b hbr hall => hlub_u b hbr fun v hv => by
          obtain ⟨n, hn, rfl⟩ := (mRg J hsf v).mp hv
          exact hall n _ hn (apRl J hsf hn)⟩)
    (fun x u1 u2 hx _ _ ⟨hu1, s₁, hp₁, ub1, lb1⟩ ⟨hu2, s₂, hp₂, ub2, lb2⟩ => by
      have hse := hps_uniq ((mFs J _ _ x).mp hx) hp₁ hp₂; subst hse
      rcases lb1 u2 hu2 ub2 with h | h12
      · exact h
      · rcases lb2 u1 hu1 ub1 with h | h21
        · exact h.symm
        · exact exF (ltNot hu1 hu2 h12 h21))
  have htinj : IFn E tern C r := ⟨htf, fun x1 x2 u hx₁ hx2 r1 r2 => by
    apply byC; intro hne
    have hf₁ := (mFs J _ _ x1).mp hx₁; have hf2 := (mFs J _ _ x2).mp hx2
    have hex : ∃ k : V, E k (om J) ∧ ∃ b1 b2 : V, RH E x1 k b1 ∧ RH E x2 k b2 ∧ b1 ≠ b2 := byC fun
      hn => hne (fnX J hf₁ hf2 fun k hk => byC fun hb => hn ⟨k, hk, _, _, apRl J hf₁ hk, apRl J hf2
      hk, hb⟩)
    obtain ⟨k, hk, ⟨b1, b2, hb1, hb2, hbne⟩, hmin⟩ := om_min J (P := fun k => ∃ b1 b2 : V, RH E x1
      k b1 ∧ RH E x2 k b2 ∧ b1 ≠ b2) (fX (fX (fA (fR (fc x1) z2 z1) (fA (fR (fc x2) z2 z0) (fNe z1
      z0))))) hex
    have hlt_of : ∀ {y1 y2 u1 u2}, Fn E y1 (om J) (two J) → Fn E y2 (om J) (two J) → IsSum y1 u1 →
      IsSum y2 u2 → (∀ j, E j k → aP J y1 j = aP J y2 j) → aP J y1 k = eM J → aP J y2 k = one J →
      flt u1 u2 := by
      intro y1 y2 u1 u2 hy1 hy2 ⟨hu1, s1', hp1', _, lb1⟩ ⟨hu2, s2', hp2', ub2, _⟩ hag hy1k hy2k
      obtain ⟨s₁, hsf1, hp₁, h01, hsp1⟩ := hps_ex hy1
      obtain ⟨s₂, hsf2, hp₂, h0₂, hsp2⟩ := hps_ex hy2; rw [hps_uniq hy1 hp1' hp₁] at lb1
      rw [hps_uniq hy2 hp2' hp₂] at ub2
      have hsk_eq : aP J s₁ k = aP J s₂ k := by
        obtain ⟨v, q1, q2⟩ := omD J (P := fun m => (m = k ∨ E m k) → ∃ v : V, RH E s₁ m v ∧ RH E s₂
          m v) (fI (fO (fQ z0 (fc k)) (fM z0 (fc k))) (fX (fA (fR (fc s₁) z1 z0) (fR (fc s₂) z1
          z0)))) (fun _ => ⟨zR, h01 ▸ apRl J hsf1 (zOm J), h0₂ ▸ apRl J hsf2 (zOm J)⟩)
          (fun j hj ih hjk => by
            have hlt : E j k := hjk.elim (fun he => he ▸ (mSc J j j).mpr (.inr rfl)) (fun h => omT
              J hk ((mSc J j j).mpr (.inr rfl)) h)
            obtain ⟨v, q1, q2⟩ := ih (.inr hlt); have he₁ := (apEq J hsf1 hj q1).symm
            have he2 := (apEq J hsf2 hj q2).symm
            have hss : aP J s₁ (sC J j) = aP J s₂ (sC J j) := by
              rw [hsp1 j hj, hsp2 j hj, hag j hlt, ← he₁, ← he2]
            exact ⟨_, apRl J hsf1 (sOm J hj), hss.symm ▸ apRl J hsf2 (sOm J hj)⟩) k hk (.inl rfl)
        exact (apEq J hsf1 hk q1).trans (apEq J hsf2 hk q2).symm
      have hs1_mon : ∀ i j, E i (om J) → E j (om J) → E i j →
          fle (aP J s₁ i) (aP J s₁ j) := fun i j hi hj hij => by
        have hind := omD J (P := fun m => (i = m ∨ E i m) → ∀ v : V, RH E s₁ m v → (aP J s₁ i = v ∨
          RH E lt (aP J s₁ i) v)) (fI (fO (fQ (fc i) z0) (fM (fc i) z0)) (fU (fI (fR (fc s₁) z1 z0)
          (fO (fQ (fc (aP J s₁ i)) z0) (fR (fc lt) (fc (aP J s₁ i)) z0)))))
          (fun h v hv => by
            rcases h with rfl | h
            · exact .inl (apEq J hsf1 hi hv)
            · exact exF (not_mem_emp J i h))
          (fun m hm ih him v hv => by
            rcases him with rfl | hlt
            · exact .inl (apEq J hsf1 hi hv)
            · have hprev := ih ((mSc J m i).mp hlt).symm _ (apRl J hsf1 hm)
              have hve := (apEq J hsf1 (sOm J hm) hv).symm
              have hstep : fle (aP J s₁ m) v := by
                rw [hve, hsp1 m hm]; by_cases h0 : aP J y1 m = eM J
                · rw [if_pos h0]; exact .inl rfl
                · rw [if_neg h0]
                  right; have := addLtL hzR (apMm J hp3 hm) (apMm J hsf1 hm) (hp3_pos m hm)
                  rwa [add0 (apMm J hsf1 hm)] at this
              exact leTr (apMm J hsf1 hi) (apMm J hsf1 hm) (hve ▸ apMm J hsf1 (sOm J hm)) hprev
                hstep) j hj (.inr hij)
        exact hind _ (apRl J hsf1 hj)
      have hsk1 : aP J s₁ (sC J k) = aP J s₁ k := by rw [hsp1 k hk, if_pos hy1k]
      let bnd := fadd (aP J s₁ k) (fmul half (aP J p3 k)); have hvk := apMm J hsf1 hk
      have hpk := apMm J hp3 hk; have hbnd : E bnd r := addM hvk (mulM hhalf hpk)
      have hu1_le : fle u1 bnd := lb1 bnd hbnd fun n v hn hv => by
        rw [← apEq J hsf1 hn hv]
        rcases omC J hn (sOm J hk) with hlt | rfl | hlt
        · have h1 : fle (aP J s₁ n) (aP J s₁ (sC J k)) := hs1_mon n _ hn (sOm J hk) hlt
          rw [hsk1] at h1
          exact .inr (leLtTr (apMm J hsf1 hn) hvk hbnd h1 (by
            have := addLtL hzR (mulM hhalf hpk) hvk (mulPos hhalf hpk lt0half (hp3_pos k hk)); rwa
              [add0 hvk] at this))
        · rw [hsk1]; right
          have := addLtL hzR (mulM hhalf hpk) hvk (mulPos hhalf hpk lt0half (hp3_pos k hk)); rwa
            [add0 hvk] at this
        · obtain ⟨d, hd, hne'⟩ := exists_addN_of_le J (sOm J hk) hn (.inr hlt)
          rw [hne', scA J hk hd]; have := htail_bound hy1 hsf1 hsp1 k d hk hd; rwa [hsk1] at this
      have hs2k1 : aP J s₂ (sC J k) = fadd (aP J s₁ k) (aP J p3 k) := by
        rw [hsp2 k hk, if_neg (hy2k.symm ▸ (zero_ne_one J).symm), hsk_eq]
      have hhalf_lt : flt (fmul half (aP J p3 k)) (aP J p3 k) := by
        have hhp := mulPos hhalf hpk lt0half (hp3_pos k hk)
        have hsum : fadd (fmul half (aP J p3 k)) (fmul half (aP J p3 k)) = aP J p3 k := by
          rw [mulC hhalf hpk, ← distL hpk hhalf hhalf]
          have hhh : fadd half half = oR := by
            calc fadd half half = fadd (fmul half oR) (fmul half oR) := by rw [mul1 hhalf]
              _ = fmul half twoR := (distL hhalf hoR hoR).symm
              _ = oR := (mulC hhalf h2R).trans h2half
          rw [hhh, mul1 hpk]
        have := addLtL hzR (mulM hhalf hpk) (mulM hhalf hpk) hhp
        rwa [add0 (mulM hhalf hpk), hsum] at this
      have hbnd_lt : flt bnd (aP J s₂ (sC J k)) := by
        rw [hs2k1]; exact addLtL (mulM hhalf hpk) hpk hvk hhalf_lt
      have hs2_le : fle (aP J s₂ (sC J k)) u2 := ub2 (sC J k) _ (sOm J hk) (apRl J hsf2 (sOm J hk))
      exact ltLeTr hu1 (apMm J hsf2 (sOm J hk)) hu2 (leLtTr hu1 hbnd (apMm J hsf2 (sOm J hk))
        hu1_le hbnd_lt) hs2_le
    have hag : ∀ j, E j k → aP J x1 j = aP J x2 j := fun j hjk => by
      have hjo := mOm J hk hjk; apply byC; intro hjne
      rcases hmin j hjo ⟨_, _, apRl J hf₁ hjo, apRl J hf2 hjo, hjne⟩ with rfl | hkj
      · exact omI J hk hjk
      · exact omI J hk (omT J hk hkj hjk)
    have hsum1 := ((rMk J C r _ x1 u).mp r1).2.2; have hsum2 := ((rMk J C r _ x2 u).mp r2).2.2
    have he₁ := apEq J hf₁ hk hb1; have he2 := apEq J hf2 hk hb2
    rcases (mem_two J _).mp (apMm J hf₁ hk) with c1 | c1 <;>
      rcases (mem_two J _).mp (apMm J hf2 hk) with c2 | c2
    · exact hbne (he₁.symm.trans (c1.trans (c2.symm.trans he2)))
    · exact hltIrr u hsum1.1 (hlt_of hf₁ hf2 hsum1 hsum2 hag c1 c2)
    · exact hltIrr u hsum1.1 (hlt_of hf2 hf₁ hsum2 hsum1 (fun j hj => (hag j hj).symm) c2 c1)
    · exact hbne (he₁.symm.trans (c1.trans (c2.symm.trans he2)))⟩
  let pimg := mR J (pS J C) (pS J r) (R := fun s t => ∀ u : V, E u t ↔ ∃ x : V, E x s ∧ RH E tern x
    u) (fU (fE (fM z0 z2) (fBX z1 (fR (fc tern) z0 z1))))
  have hpimg : IFn E pimg (pS J C) (pS J r) := ⟨fnMk J _
        (fun s hs => by
          let t := sS J r (P := fun u => ∃ x : V, E x s ∧ RH E tern x u) (fBX (fc s) (fR (fc tern)
            z0 z1))
          exact ⟨t, (mPs J r t).mpr fun u hu => ((mSp J r _ u).mp hu).1, fun u => (mSp J r _
            u).trans ⟨fun h => h.2, fun ⟨x, hxs, hxu⟩ => ⟨apEq J htf ((mPs J C s).mp hs x hxs) hxu
            ▸ apMm J htf ((mPs J C s).mp hs x hxs), x, hxs, hxu⟩⟩⟩)
        (fun _ t₁ t₂ _ _ _ h₁ h₂ => J.1 t₁ t₂ fun u => (h₁ u).trans (h₂ u).symm),
      fun s₁ s₂ t hs₁ hs₂ r1 r2 => by
        have h₁ := ((rMk J _ _ _ s₁ t).mp r1).2.2; have h₂ := ((rMk J _ _ _ s₂ t).mp r2).2.2
        refine J.1 s₁ s₂ fun x => ⟨fun hxs1 => ?_, fun hxs2 => ?_⟩
        · have hxc := (mPs J C s₁).mp hs₁ x hxs1
          obtain ⟨x', hxs2, hr'⟩ := (h₂ (aP J tern x)).mp ((h₁ _).mpr ⟨x, hxs1, apRl J htf hxc⟩)
          exact (htinj.2 x x' _ hxc ((mPs J C s₂).mp hs₂ x' hxs2) (apRl J htf hxc) hr') ▸ hxs2
        · have hxc := (mPs J C s₂).mp hs₂ x hxs2
          obtain ⟨x', hxs1, hr'⟩ := (h₁ (aP J tern x)).mp ((h₂ _).mpr ⟨x, hxs2, apRl J htf hxc⟩)
          exact (htinj.2 x x' _ hxc ((mPs J C s₁).mp hs₁ x' hxs1) (apRl J htf hxc) hr') ▸ hxs1⟩
  have hemp_pc : E (eM J) (pS J C) := (mPs J C _).mpr fun z hz => exF (not_mem_emp J z hz)
  exact fun had => not_ad_pset_cantor J (ad_of_inj J hpimg hemp_pc had)
section ConstructReals
variable {V : Type u} {E : V → V → Prop}
private lemma mlL (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J)) (ha0
  : a ≠ eM J) (hbc : E b c) : E (mN J a b) (mN J a c) := by
  obtain ⟨d, hd, hce⟩ := exists_addN_of_le J (sOm J hb) hc (omS J hb hc hbc).symm
  rw [hce, scA J hb hd, ← adS J hb hd, mlD J ha hb (sOm J hd)]
  have hpos := (om0 J (mlO J ha (sOm J hd))).resolve_left (mulN_pos J ha (sOm J hd) ha0 (sN0 J d))
  have h1 := adL J (mlO J ha hb) (zOm J) (mlO J ha (sOm J hd)) hpos
  rwa [ad0 J (mlO J ha hb)] at h1
private lemma leI (J : ZM E) {a b : V} (ha : E a (om J)) (hb : E b (om J)) : (a = b ∨ E a b) ↔ ¬ E
  b a := ⟨fun h hba => h.elim (fun he => omI J ha (he ▸ hba)) (fun hab => omI J ha (omT J ha hab
  hba)), fun h => (omC J ha hb).elim .inr fun h' => h'.imp_right fun hba => exF (h hba)⟩
private lemma leT (J : ZM E) {a b c : V} (hc : E c (om J)) (h1 : a = b ∨ E a b) (h2 : b = c ∨ E b
  c) : a = c ∨ E a c := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact .inl rfl
  · exact .inr h2
  · exact .inr h1
  · exact .inr (omT J hc h1 h2)
private lemma mlE (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J)) (ha0
  : a ≠ eM J) (hbc : b = c ∨ E b c) : mN J a b = mN J a c ∨ E (mN J a b) (mN J a c) := hbc.imp
  (congrArg (mN J a)) (mlL J ha hb hc ha0)
private lemma mulN_le_cancel_left (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc :
  E c (om J)) (ha0 : a ≠ eM J) (h : mN J a b = mN J a c ∨ E (mN J a b) (mN J a c)) : b = c ∨ E b c
  := (leI J hb hc).mpr fun hcb => ((leI J (mlO J ha hb) (mlO J ha hc)).mp h) (mlL J ha hc hb ha0
  hcb)
private lemma mlK (J : ZM E) {a b c : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J)) (ha0
  : a ≠ eM J) (h : E (mN J a b) (mN J a c)) : E b c := (omC J hb hc).resolve_right fun h' =>
  h'.elim (fun he => omI J (mlO J ha hb) (he ▸ h)) (fun hcb => omI J (mlO J ha hb) (omT J (mlO J ha
  hb) h (mlL J ha hc hb ha0 hcb)))
private noncomputable def omP (J : ZM E) : V := sS J (om J) (P := fun n => n ≠ eM J) (fNe z0 (fc
  (eM J)))
private lemma mPo (J : ZM E) (n : V) : E n (omP J) ↔ E n (om J) ∧ n ≠ eM J := mSp J (om J) _ n
private lemma oPo (J : ZM E) : E (one J) (omP J) := (mPo J _).mpr ⟨oOm J, (zero_ne_one J).symm⟩
private lemma adP (J : ZM E) {a b : V} (ha : E a (omP J)) (hb : E b (omP J)) : E (aN J a b) (omP J)
  := by
  rcases (mPo J a).mp ha with ⟨hao, _⟩
  rcases (mPo J b).mp hb with ⟨hbo, hb0⟩
  obtain ⟨k, hk, rfl⟩ := (om_zero_or_succ J hbo).resolve_left hb0
  exact (mPo J _).mpr ⟨adO J hao hbo, adS J hao hk ▸ sN0 J (aN J a k)⟩
private lemma mlP (J : ZM E) {a b : V} (ha : E a (omP J)) (hb : E b (omP J)) : E (mN J a b) (omP J)
  := by
  rcases (mPo J a).mp ha with ⟨hao, ha0⟩
  rcases (mPo J b).mp hb with ⟨hbo, hb0⟩
  exact (mPo J _).mpr ⟨mlO J hao hbo, mulN_pos J hao hbo ha0 hb0⟩
private def RatLt (J : ZM E) (a b c d : V) : Prop := ∃ ad cb : V, BH E (mlG J) a d ad ∧ BH E (mlG
  J) c b cb ∧ E ad cb
private def RatLe (J : ZM E) (a b c d : V) : Prop := ∃ ad cb : V, BH E (mlG J) a d ad ∧ BH E (mlG
  J) c b cb ∧ (ad = cb ∨ E ad cb)
private lemma fRLt (J : ZM E) {k : ℕ} {a b c d : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k b) (hc
  : FOT k c) (hd : FOT k d) : FOD E k (fun xs => RatLt J (a xs) (b xs) (c xs) (d xs)) := fX (fX (fA
  (fMl J ha.wk.wk hd.wk.wk z1) (fA (fMl J hc.wk.wk hb.wk.wk z0) (fM z1 z0))))
private lemma fRLe (J : ZM E) {k : ℕ} {a b c d : (Fin k → V) → V} (ha : FOT k a) (hb : FOT k b) (hc
  : FOT k c) (hd : FOT k d) : FOD E k (fun xs => RatLe J (a xs) (b xs) (c xs) (d xs)) := fX (fX (fA
  (fMl J ha.wk.wk hd.wk.wk z1) (fA (fMl J hc.wk.wk hb.wk.wk z0) (fO (fQ z1 z0) (fM z1 z0)))))
private lemma rTI (J : ZM E) {a b c d : V} (ha : E a (omP J)) (hb : E b (omP J)) (hc : E c (omP J))
  (hd : E d (omP J)) : RatLt J a b c d ↔ E (mN J a d) (mN J c b) := by
  have hao := ((mPo J a).mp ha).1; have hbo := ((mPo J b).mp hb).1
  have hco := ((mPo J c).mp hc).1; have hdo := ((mPo J d).mp hd).1
  refine ⟨fun ⟨ad, cb, h1, h2, hlt⟩ => ?_, fun hlt => ⟨_, _, (bMl J hao hdo _).mpr rfl, (bMl J hco
    hbo _).mpr rfl, hlt⟩⟩
  rwa [(bMl J hao hdo ad).mp h1, (bMl J hco hbo cb).mp h2] at hlt
private lemma rLI (J : ZM E) {a b c d : V} (ha : E a (omP J)) (hb : E b (omP J)) (hc : E c (omP J))
  (hd : E d (omP J)) : RatLe J a b c d ↔ mN J a d = mN J c b ∨ E (mN J a d) (mN J c b) := by
  have hao := ((mPo J a).mp ha).1; have hbo := ((mPo J b).mp hb).1
  have hco := ((mPo J c).mp hc).1; have hdo := ((mPo J d).mp hd).1
  refine ⟨fun ⟨ad, cb, h1, h2, hle⟩ => ?_, fun hle => ⟨_, _, (bMl J hao hdo _).mpr rfl, (bMl J hco
    hbo _).mpr rfl, hle⟩⟩
  rwa [(bMl J hao hdo ad).mp h1, (bMl J hco hbo cb).mp h2] at hle
private noncomputable def rpos (J : ZM E) : V :=
  let P := omP J; let Q := cP J P P
  sS J (pS J Q) (P := fun α => (∃ p : V, E p α) ∧ (∃ p : V, E p Q ∧ ¬ E p α) ∧ (∀ a b c d p q : V,
    E a P → E b P → E c P → E d P → OP E a b p → E p α → OP E c d q → RatLe J c d a b → E q α) ∧ (∀
    a b p : V, E a P → E b P → OP E a b p → E p α → ∃ c : V, E c P ∧ ∃ d : V, E d P ∧ ∃ q : V, OP E
    c d q ∧ E q α ∧ RatLt J a b c d)) (fA (fX (fM z0 z1)) (fA (fBX (fc Q) (fN (fM z0 z1))) (fA (fU
    (fU (fU (fU (fU (fU (fI (fM z5 (fc P)) (fI (fM z4 (fc P)) (fI (fM z3 (fc P)) (fI (fM z2 (fc P))
    (fI (fOp z5 z4 z1) (fI (fM z1 z6) (fI (fOp z3 z2 z0) (fI (fRLe J z3 z2 z5 z4) (fM z0
    z6))))))))))))))) (fU (fU (fU (fI (fM z2 (fc P)) (fI (fM z1 (fc P)) (fI (fOp z2 z1 z0) (fI (fM
    z0 z3) (fBX (fc P) (fBX (fc P) (fX (fA (fOp z2 z1 z0) (fA (fM z0 z6) (fRLt J z5 z4 z2
    z1))))))))))))))))
private lemma mRp (J : ZM E) (α : V) : E α (rpos J) ↔ Sub E α (cP J (omP J) (omP J)) ∧ (∃ a b : V,
  E a (omP J) ∧ E b (omP J) ∧ E (oP J a b) α) ∧ (∃ u v : V, E u (omP J) ∧ E v (omP J) ∧ ¬ E (oP J u
  v) α) ∧ (∀ a b c d : V, E a (omP J) → E b (omP J) → E c (omP J) → E d (omP J) → E (oP J a b) α →
  (mN J c b = mN J a d ∨ E (mN J c b) (mN J a d)) → E (oP J c d) α) ∧ (∀ a b : V, E a (omP J) → E b
  (omP J) → E (oP J a b) α → ∃ c d : V, E c (omP J) ∧ E d (omP J) ∧ E (oP J c d) α ∧ E (mN J a d)
  (mN J c b)) := by
  unfold rpos; dsimp only
  refine (mSp J (pS J (cP J (omP J) (omP J))) _ α).trans ⟨fun ⟨hsub, ⟨p, hp⟩, ⟨q, hq, hnq⟩, hdn,
    hop⟩ => ?_, fun ⟨hsub, ⟨a, b, ha, hb, hp⟩, ⟨u, v, hu, hv, hnq⟩, hdn, hop⟩ => ?_⟩
  · have hs := (mPs J _ α).mp hsub
    obtain ⟨a0, b₀, ha₀, hb₀, rfl⟩ := (mCp J _ _ p).mp (hs p hp)
    obtain ⟨u0, v0, hu₀, hv₀, rfl⟩ := (mCp J _ _ q).mp hq
    refine ⟨hs, ⟨a0, b₀, ha₀, hb₀, hp⟩, ⟨u0, v0, hu₀, hv₀, hnq⟩, fun a b c d ha hb hc hd hab hle =>
      hdn a b c d _ _ ha hb hc hd (opIs J a b) hab (opIs J c d) ((rLI J hc hd ha hb).mpr hle), fun
      a b ha hb hab => ?_⟩
    obtain ⟨c, hc, d, hd, q', hq', hq'α, hlt⟩ := hop a b _ ha hb (opIs J a b) hab
    exact ⟨c, d, hc, hd, (opIf J c d q').mp hq' ▸ hq'α, (rTI J ha hb hc hd).mp hlt⟩
  · refine ⟨(mPs J _ α).mpr hsub, ⟨_, hp⟩, ⟨_, (opCp J).mpr ⟨hu, hv⟩, hnq⟩, fun a' b' c' d' p' q'
      ha' hb' hc' hd' hp' hp'α hq' hle => ?_, fun a' b' p' ha' hb' hp' hp'α => ?_⟩
    · rw [(opIf J a' b' p').mp hp'] at hp'α
      rw [(opIf J c' d' q').mp hq']
      exact hdn a' b' c' d' ha' hb' hc' hd' hp'α ((rLI J hc' hd' ha' hb').mp hle)
    · rw [(opIf J a' b' p').mp hp'] at hp'α
      obtain ⟨c, d, hc, hd, hcd, hlt⟩ := hop a' b' ha' hb' hp'α
      exact ⟨c, hc, d, hd, _, opIs J c d, hcd, (rTI J ha' hb' hc hd).mpr hlt⟩
private lemma ml4 (J : ZM E) {a b c d : V} (ha : E a (om J)) (hb : E b (om J)) (hc : E c (om J))
  (hd : E d (om J)) : mN J (mN J a b) (mN J c d) = mN J (mN J a c) (mN J b d) := by
  rw [mlA J ha hb (mlO J hc hd), ← mlA J hb hc hd, mlC J hb hc, mlA J hc hb hd, ← mlA J ha hc (mlO
    J hb hd)]
private lemma rtTr (J : ZM E) {a b c d e f : V} (ha : E a (omP J)) (hb : E b (omP J)) (hc : E c
  (omP J)) (hd : E d (omP J)) (he : E e (omP J)) (hf : E f (omP J)) (h1 : mN J a d = mN J c b ∨ E
  (mN J a d) (mN J c b)) (h2 : mN J c f = mN J e d ∨ E (mN J c f) (mN J e d)) : mN J a f = mN J e b
  ∨ E (mN J a f) (mN J e b) := by
  rcases (mPo J a).mp ha with ⟨ao, _⟩; rcases (mPo J b).mp hb with ⟨bo, b0⟩
  rcases (mPo J c).mp hc with ⟨co, _⟩; rcases (mPo J d).mp hd with ⟨do', d0⟩
  rcases (mPo J e).mp he with ⟨eo, _⟩; rcases (mPo J f).mp hf with ⟨fo, f0⟩
  have h1' := mlE J fo (mlO J ao do') (mlO J co bo) f0 h1
  have h2' := mlE J bo (mlO J co fo) (mlO J eo do') b0 h2
  have heq : mN J f (mN J c b) = mN J b (mN J c f) := by
    rw [← mlA J fo co bo, mlC J fo co, mlA J co fo bo, mlC J fo bo, ← mlA J co bo fo, mlC J co bo,
      mlA J bo co fo]
  rw [heq] at h1'
  have h3 := leT J (mlO J bo (mlO J eo do')) h1' h2'
  have hl : mN J f (mN J a d) = mN J d (mN J a f) := by
    rw [mlC J ao do', ← mlA J fo do' ao, mlC J fo do',
      mlA J do' fo ao, mlC J fo ao]
  have hr : mN J b (mN J e d) = mN J d (mN J e b) := by
    rw [mlC J eo do', ← mlA J bo do' eo, mlC J bo do',
      mlA J do' bo eo, mlC J bo eo]
  rw [hl, hr] at h3
  exact mulN_le_cancel_left J do' (mlO J ao fo) (mlO J eo bo) d0 h3
private lemma rtNt (J : ZM E) {α a b u v : V} (hα : E α (rpos J)) (ha : E a (omP J)) (hb : E b (omP
  J)) (hu : E u (omP J)) (hv : E v (omP J)) (hin : E (oP J a b) α) (hout : ¬ E (oP J u v) α) : E
  (mN J a v) (mN J u b) := by
  have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1
  have uo := ((mPo J u).mp hu).1; have vo := ((mPo J v).mp hv).1
  rcases omC J (mlO J ao vo) (mlO J uo bo) with h | h | h
  · exact h
  · exact exF (hout (((mRp J α).mp hα).2.2.2.1 a b u v ha hb hu hv hin (.inl h.symm)))
  · exact exF (hout (((mRp J α).mp hα).2.2.2.1 a b u v ha hb hu hv hin (.inr h)))
private lemma rpS (J : ZM E) {α a b k : V} (hα : E α (rpos J)) (ha : E a (omP J)) (hb : E b (omP
  J)) (hk : E k (omP J)) : E (oP J (mN J k a) (mN J k b)) α ↔ E (oP J a b) α := by
  have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1; have ko := ((mPo J k).mp hk).1
  have hka := mlP J hk ha; have hkb := mlP J hk hb
  have heq : mN J (mN J k a) b = mN J a (mN J k b) := by
    rw [mlA J ko ao bo, mlC J ko (mlO J ao bo), mlA J ao bo ko, mlC J bo ko]
  exact ⟨fun h => ((mRp J α).mp hα).2.2.2.1 _ _ a b hka hkb ha hb h (.inl heq.symm), fun h => ((mRp
    J α).mp hα).2.2.2.1 a b _ _ ha hb hka hkb h (.inl heq)⟩
private lemma rpos_lin (J : ZM E) {α β : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) : Sub E α β ∨
  Sub E β α := by
  by_cases h : Sub E α β
  · exact .inl h
  · right; intro q hq
    obtain ⟨p, hpα, hpβ⟩ : ∃ p, E p α ∧ ¬ E p β := byC fun hn => h fun p hp => byC fun hnb => hn
      ⟨p, hp, hnb⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := (mCp J _ _ p).mp (((mRp J α).mp hα).1 p hpα)
    obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ q).mp (((mRp J β).mp hβ).1 q hq)
    exact ((mRp J α).mp hα).2.2.2.1 a b c d ha hb hc hd hpα (.inr (rtNt J hβ hc hd ha hb hq hpβ))
private def RpL (E : V → V → Prop) (α β : V) : Prop := Sub E α β ∧ α ≠ β
private lemma rpos_trich (J : ZM E) {α β : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) : RpL E α β ∨
  α = β ∨ RpL E β α := by
  by_cases he : α = β
  · exact .inr (.inl he)
  · exact (rpos_lin J hα hβ).elim (fun h => .inl ⟨h, he⟩) (fun h => .inr (.inr ⟨h, Ne.symm he⟩))
private lemma rpos_lt_irrefl (α : V) : ¬ RpL E α α := fun h => h.2 rfl
private lemma rpos_lt_trans' (J : ZM E) {α β γ : V} (h1 : RpL E α β) (h2 : RpL E β γ) : RpL E α γ
  := ⟨fun p hp => h2.1 p (h1.1 p hp), fun he => h1.2 (J.1 α β fun p => ⟨h1.1 p, fun hp => he.symm ▸
  h2.1 p hp⟩)⟩
private lemma rpL (J : ZM E) {s b : V} (hs : Sub E s (rpos J)) (hne : ∃ α : V, E α s) (hb : E b
  (rpos J)) (hub : ∀ α : V, E α s → Sub E α b) : E (sU J s) (rpos J) ∧ (∀ α : V, E α s → Sub E α
  (sU J s)) ∧ ∀ c : V, (∀ α : V, E α s → Sub E α c) → Sub E (sU J s) c := by
  rcases hne with ⟨α₀, hα₀⟩
  rcases (mRp J α₀).mp (hs α₀ hα₀) with ⟨_, ⟨a, b', ha, hb', hab⟩, _, _, _⟩
  rcases (mRp J b).mp hb with ⟨_, _, ⟨u, v, hu, hv, huv⟩, _, _⟩
  refine ⟨(mRp J _).mpr ⟨fun p hp => ?_, ⟨a, b', ha, hb', (mSU J s _).mpr ⟨α₀, hα₀, hab⟩⟩,
      ⟨u, v, hu, hv, fun h => by
        obtain ⟨α, hα, hp⟩ := (mSU J s _).mp h; exact huv (hub α hα _ hp)⟩,
      fun a1 b1 c1 d₁ h1 h2 h3 h4 hp hle => ?_,
      fun a1 b1 h1 h2 hp => ?_⟩,
    fun α hα p hp => (mSU J s p).mpr ⟨α, hα, hp⟩,
    fun c hc p hp => by obtain ⟨α, hα, hp'⟩ := (mSU J s p).mp hp; exact hc α hα p hp'⟩
  · obtain ⟨α, hα, hp'⟩ := (mSU J s p).mp hp
    exact ((mRp J α).mp (hs α hα)).1 p hp'
  · obtain ⟨α, hα, hp'⟩ := (mSU J s _).mp hp
    exact (mSU J s _).mpr ⟨α, hα, ((mRp J α).mp (hs α hα)).2.2.2.1 a1 b1 c1 d₁ h1 h2 h3 h4 hp' hle⟩
  · obtain ⟨α, hα, hp'⟩ := (mSU J s _).mp hp
    obtain ⟨c1, d₁, hc1, hd₁, hcd, hlt⟩ := ((mRp J α).mp (hs α hα)).2.2.2.2 a1 b1 h1 h2 hp'
    exact ⟨c1, d₁, hc1, hd₁, (mSU J s _).mpr ⟨α, hα, hcd⟩, hlt⟩
private lemma rpA (J : ZM E) {α : V} (hα : E α (rpos J)) : (∃ d : V, E d (omP J) ∧ E (oP J (one J)
  d) α) ∧ (∀ d : V, E d (omP J) → E (oP J (one J) d) α → ∃ k : V, E k (omP J) ∧ E (oP J k d) α ∧ ¬
  E (oP J (sC J k) d) α) := by
  rcases (mRp J α).mp hα with ⟨_, ⟨a, b, ha, hb, hab⟩, ⟨u, v, hu, hv, huv⟩, hdn, _⟩
  refine ⟨⟨b, hb, hdn a b (one J) b ha hb (oPo J) hb hab ?_⟩, fun d hd h1d => ?_⟩
  · have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1
    have h1a : one J = a ∨ E (one J) a := (omS J (zOm J) ao ((om0 J ao).resolve_left ((mPo J a).mp
      ha).2)).symm
    rw [mlC J (oOm J) bo, mlC J ao bo]; exact mlE J bo (oOm J) ao ((mPo J b).mp hb).2 h1a
  · -- `(d * u, d)` is NOT in `alpha` since `(d*u)/d = u >= u/v`!
    have uo := ((mPo J u).mp hu).1; have vo := ((mPo J v).mp hv).1
    have do' := ((mPo J d).mp hd).1
    have hdu := mlP J hd hu
    have hnot_du : ¬ E (oP J (mN J d u) d) α := fun hin => huv (hdn _ d u v hdu hd hu hv hin (by
      have h1v : one J = v ∨ E (one J) v := (omS J (zOm J) vo ((om0 J vo).resolve_left ((mPo J
        v).mp hv).2)).symm
      have h1 := mlE J (mlO J do' uo) (oOm J) vo
        ((mPo J _).mp hdu).2 h1v
      rw [ml1 J (mlO J do' uo)] at h1
      exact h1.imp (fun e => (mlC J uo do').trans e)
        (fun l => by rwa [mlC J uo do'])))
    obtain ⟨m, hmo, ⟨hm0, hnm⟩, hmin⟩ := om_min J (P := fun m => m ≠ eM J ∧ ∀ p : V, OP E m d p → ¬
      E p α) (fA (fNe z0 (fc (eM J))) (fU (fI (fOp z1 (fc d) z0) (fN (fM z0 (fc α)))))) ⟨mN J d u,
      ((mPo J _).mp hdu).1, ((mPo J _).mp hdu).2, fun p hp => (opIf J _ d p).mp hp ▸ hnot_du⟩
    obtain ⟨k, hko, rfl⟩ := (om_zero_or_succ J hmo).resolve_left hm0
    have hk0 : k ≠ eM J := fun he => hnm _ (opIs J _ d) (he ▸ h1d)
    have hkin : E (oP J k d) α := byC fun hnk => by
      rcases hmin k hko ⟨hk0, fun p hp => (opIf J k d p).mp hp ▸ hnk⟩ with he | hlt
      · exact omI J hko (by have s := (mSc J k k).mpr (.inr rfl); rwa [he] at s)
      · exact omI J hko (omT J hko ((mSc J k k).mpr (.inr rfl)) hlt)
    exact ⟨k, (mPo J k).mpr ⟨hko, hk0⟩, hkin, hnm _ (opIs J _ d)⟩
private noncomputable def rCt (J : ZM E) (m n : V) : V := sS J (cP J (omP J) (omP J)) (P := fun p
  => ∃ a : V, E a (omP J) ∧ ∃ b : V, E b (omP J) ∧ OP E a b p ∧ RatLt J a b m n) (fBX (fc (omP J))
  (fBX (fc (omP J)) (fA (fOp z1 z0 z2) (fRLt J z1 z0 (fc m) (fc n)))))
private lemma mRC (J : ZM E) {m n a b : V} (hm : E m (omP J)) (hn : E n (omP J)) (ha : E a (omP J))
  (hb : E b (omP J)) : E (oP J a b) (rCt J m n) ↔ E (mN J a n) (mN J m b) := by
  refine (mSp J _ _ _).trans ⟨fun ⟨_, a', _, b', _, hp, hlt⟩ => ?_, fun hlt => ⟨(opCp J).mpr ⟨ha,
    hb⟩, a, ha, b, hb, opIs J a b, (rTI J ha hb hm hn).mpr hlt⟩⟩
  rcases oPj J ((opIf J a' b' _).mp hp) with ⟨rfl, rfl⟩
  exact (rTI J ha hb hm hn).mp hlt
private lemma rCM (J : ZM E) {m n : V} (hm : E m (omP J)) (hn : E n (omP J)) : E (rCt J m n) (rpos
  J) := by
  have mo := ((mPo J m).mp hm).1; have no := ((mPo J n).mp hn).1
  have twoP : E (two J) (omP J) := (mPo J _).mpr ⟨tOm J, sN0 J _⟩
  refine (mRp J _).mpr ⟨fun p hp => ((mSp J _ _ p).mp hp).1, ⟨m, mN J (two J) n, hm, mlP J twoP hn,
    (mRC J hm hn hm (mlP J twoP hn)).mpr ?_⟩, ⟨m, n, hm, hn, fun h => omI J (mlO J mo no) ((mRC J
    hm hn hm hn).mp h)⟩, fun a b c d ha hb hc hd hab hle => (mRC J hm hn hc hd).mpr ?_, fun a b ha
    hb hab => ?_⟩
  · have hmn := mlP J hm hn
    have hmno := ((mPo J _).mp hmn).1
    have : mN J m (mN J (two J) n) = dbl J (mN J m n) := by
      rw [← mlA J mo (tOm J) no, mlC J mo (tOm J), mlA J (tOm J) mo no, ml2 J hmno]; rfl
    rw [this]; exact lt_dbl_of_pos J hmno ((mPo J _).mp hmn).2
  · have hlt := (mRC J hm hn ha hb).mp hab
    have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1
    have co := ((mPo J c).mp hc).1; have do' := ((mPo J d).mp hd).1
    have h1 := mlE J no (mlO J co bo) (mlO J ao do')
      ((mPo J n).mp hn).2 hle
    have h2 := mlL J do' (mlO J ao no) (mlO J mo bo)
      ((mPo J d).mp hd).2 hlt
    have he1 : mN J n (mN J a d) = mN J d (mN J a n) := by
      rw [← mlA J no ao do', mlC J no ao,
        mlC J (mlO J ao no) do']
    rw [he1] at h1
    have h3 : E (mN J n (mN J c b)) (mN J d (mN J m b)) :=
      h1.elim (fun he => he.symm ▸ h2) (fun hl => omT J (mlO J do' (mlO J mo bo)) hl h2)
    have hl : mN J n (mN J c b) = mN J b (mN J c n) := by
      rw [← mlA J no co bo, mlC J no co, mlC J (mlO J co no) bo]
    have hr : mN J d (mN J m b) = mN J b (mN J m d) := by
      rw [← mlA J do' mo bo, mlC J do' mo,
        mlC J (mlO J mo do') bo]
    rw [hl, hr] at h3
    exact mlK J bo (mlO J co no) (mlO J mo do')
      ((mPo J b).mp hb).2 h3
  · -- Midpoint `(2*a*n + 1, 2*b*n)` strictly between `a/b` and `m/n`!
    have hlt := (mRC J hm hn ha hb).mp hab
    have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1
    have han := mlO J ao no; have hmb := mlO J mo bo; let c := dbl1 J (mN J a n)
    let d := mN J (two J) (mN J b n); have hc : E c (omP J) := (mPo J c).mpr ⟨d1O J han, sN0 J _⟩
    have hd : E d (omP J) := mlP J twoP (mlP J hb hn)
    refine ⟨c, d, hc, hd, (mRC J hm hn hc hd).mpr ?_, ?_⟩
    · have hle := omS J han hmb hlt
      have h2lt : E (dbl1 J (mN J a n)) (mN J (two J) (mN J m b)) := by
        rw [ml2 J hmb]
        have h1 : E (dbl1 J (mN J a n)) (dbl J (sC J (mN J a n))) := by
          rw [dbl_succ J han]; exact (mSc J _ _).mpr (.inr rfl)
        rcases hle with hl | he
        · have h2 := adL J (sOm J han) (sOm J han) hmb hl
          have h3 := adL J hmb (sOm J han) hmb hl; rw [adC J hmb (sOm J han)] at h3
          exact omT J (dbO J hmb) h1 (omT J (dbO J hmb) h2 h3)
        · rwa [he] at h1
      have h3 := mlL J no (d1O J han) (mlO J (tOm J) hmb) ((mPo J n).mp hn).2 h2lt
      rw [mlC J no (d1O J han)] at h3
      have hr : mN J n (mN J (two J) (mN J m b)) = mN J m d := by
        dsimp only [d]
        rw [mlC J no (mlO J (tOm J) hmb), mlA J (tOm J) hmb no, mlA J mo bo no, ← mlA J (tOm J) mo
          (mlO J bo no), mlC J (tOm J) mo, mlA J mo (tOm J) (mlO J bo no)]
      rwa [hr] at h3
    · have hl : mN J a d = mN J b (dbl J (mN J a n)) := by
        dsimp only [d, dbl]
        rw [← ml2 J (mlO J ao no), ← mlA J (tOm J) bo no, mlC J (tOm J) bo, mlA J bo (tOm J) no, ←
          mlA J ao bo (mlO J (tOm J) no), mlC J ao bo, mlA J bo ao (mlO J (tOm J) no), ← mlA J ao
          (tOm J) no, mlC J ao (tOm J), mlA J (tOm J) ao no]
      rw [hl, mlC J (d1O J han) bo]
      exact mlL J bo (dbO J han) (d1O J han) ((mPo J b).mp hb).2 ((mSc J _ _).mpr (.inr rfl))
private noncomputable def rone (J : ZM E) : V := rCt J (one J) (one J)
private lemma r1M (J : ZM E) : E (rone J) (rpos J) := rCM J (oPo J) (oPo J)
private lemma opair_mem_rone (J : ZM E) {a b : V} (ha : E a (omP J)) (hb : E b (omP J)) : E (oP J a
  b) (rone J) ↔ E a b := by
  rw [rone, mRC J (oPo J) (oPo J) ha hb, ml1 J ((mPo J a).mp ha).1, mlC J (oOm J) ((mPo J b).mp
    hb).1, ml1 J ((mPo J b).mp hb).1]
private noncomputable def radd (J : ZM E) (α β : V) : V := sS J (cP J (omP J) (omP J)) (P := fun p
  => ∃ c : V, E c (omP J) ∧ ∃ d : V, E d (omP J) ∧ ∃ a1 : V, E a1 (omP J) ∧ ∃ a2 : V, E a2 (omP J)
  ∧ ∃ b : V, E b (omP J) ∧ OP E c d p ∧ (∃ p1 : V, OP E a1 b p1 ∧ E p1 α) ∧ (∃ p2 : V, OP E a2 b p2
  ∧ E p2 β) ∧ (∃ s : V, BH E (adG J) a1 a2 s ∧ RatLe J c d s b)) (fBX (fc (omP J)) (fBX (fc (omP
  J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fA (fOp z4 z3 z5) (fA (fX (fA (fOp z3
  z1 z0) (fM z0 (fc α)))) (fA (fX (fA (fOp z2 z1 z0) (fM z0 (fc β)))) (fX (fA (fAd J z3 z2 z0)
  (fRLe J z5 z4 z0 z1)))))))))))
private lemma mRd (J : ZM E) {α β c d : V} (hc : E c (omP J)) (hd : E d (omP J)) : E (oP J c d)
  (radd J α β) ↔ ∃ a1 a2 b : V, E a1 (omP J) ∧ E a2 (omP J) ∧ E b (omP J) ∧ E (oP J a1 b) α ∧ E (oP
  J a2 b) β ∧ (mN J c b = mN J (aN J a1 a2) d ∨ E (mN J c b) (mN J (aN J a1 a2) d)) := by
  refine (mSp J _ _ _).trans ⟨fun ⟨_, c', _, d', _, a1, h1, a2, h2, b, hb, hp, ⟨p1, hp₁, hα⟩, ⟨p2,
    hp₂, hβ⟩, ⟨s, hs, hle⟩⟩ => ?_, fun ⟨a1, a2, b, h1, h2, hb, hα, hβ, hle⟩ => ?_⟩
  · rcases oPj J ((opIf J c' d' _).mp hp) with ⟨rfl, rfl⟩
    rw [(opIf J a1 b p1).mp hp₁] at hα; rw [(opIf J a2 b p2).mp hp₂] at hβ
    rw [(bAd J ((mPo J a1).mp h1).1 ((mPo J a2).mp h2).1 s).mp hs] at hle
    exact ⟨a1, a2, b, h1, h2, hb, hα, hβ, (rLI J hc hd (adP J h1 h2) hb).mp hle⟩
  · exact ⟨(opCp J).mpr ⟨hc, hd⟩, c, hc, d, hd, a1, h1, a2, h2, b, hb, opIs J c d, ⟨_, opIs J a1 b,
      hα⟩, ⟨_, opIs J a2 b, hβ⟩, ⟨_, (bAd J ((mPo J a1).mp h1).1 ((mPo J a2).mp h2).1 _).mpr rfl,
      (rLI J hc hd (adP J h1 h2) hb).mpr hle⟩⟩
private lemma rpos_common_denom (J : ZM E) {α β a1 b1 a2 b2 : V} (hα : E α (rpos J)) (hβ : E β
  (rpos J)) (ha1 : E a1 (omP J)) (hb1 : E b1 (omP J)) (ha2 : E a2 (omP J)) (hb2 : E b2 (omP J)) (h₁
  : E (oP J a1 b1) α) (h₂ : E (oP J a2 b2) β) : E (oP J (mN J b2 a1) (mN J b1 b2)) α ∧ E (oP J (mN
  J b1 a2) (mN J b1 b2)) β := by
  rw [mlC J ((mPo J b1).mp hb1).1 ((mPo J b2).mp hb2).1, rpS J hα ha1 hb1 hb2, mlC J ((mPo J b2).mp
    hb2).1 ((mPo J b1).mp hb1).1, rpS J hβ ha2 hb2 hb1]
  exact ⟨h₁, h₂⟩
private lemma rdM (J : ZM E) {α β : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) : E (radd J α β)
  (rpos J) := by
  rcases (mRp J α).mp hα with ⟨_, ⟨a1, b1, ha1, hb1, h₁⟩, ⟨u1, v1, hu1, hv₁, hnu1⟩, _, hop1⟩
  rcases (mRp J β).mp hβ with ⟨_, ⟨a2, b2, ha2, hb2, h₂⟩, ⟨u2, v2, hu2, hv2, hnu2⟩, _, _⟩
  have ⟨hc1, hc2⟩ := rpos_common_denom J hα hβ ha1 hb1 ha2 hb2 h₁ h₂; have hbb := mlP J hb1 hb2
  have hsum := adP J (mlP J hb2 ha1) (mlP J hb1 ha2); have hvv := mlP J hv₁ hv2
  have huu := adP J (mlP J hv2 hu1) (mlP J hv₁ hu2)
  refine (mRp J _).mpr ⟨fun p hp => ((mSp J _ _ p).mp hp).1, ⟨_, _, hsum, hbb, (mRd J hsum hbb).mpr
    ⟨_, _, _, mlP J hb2 ha1, mlP J hb1 ha2, hbb, hc1, hc2, .inl rfl⟩⟩, ⟨_, _, huu, hvv, fun h =>
    ?_⟩, fun a b c d ha hb hc hd hab hle => ?_, fun a b ha hb hab => ?_⟩
  · obtain ⟨x1, x2, w, hx₁, hx2, hw, hxα, hxβ, hle⟩ := (mRd J huu hvv).mp h
    have hv1o := ((mPo J v1).mp hv₁).1; have hv2o := ((mPo J v2).mp hv2).1
    have hu1o := ((mPo J u1).mp hu1).1; have hu2o := ((mPo J u2).mp hu2).1
    have hx1o := ((mPo J x1).mp hx₁).1; have hx2o := ((mPo J x2).mp hx2).1
    have hwo := ((mPo J w).mp hw).1
    have hl1 := mlL J hv2o (mlO J hx1o hv1o) (mlO J hu1o hwo) ((mPo J v2).mp hv2).2 (rtNt J hα hx₁
      hw hu1 hv₁ hxα hnu1)
    have hl2 := mlL J hv1o (mlO J hx2o hv2o) (mlO J hu2o hwo) ((mPo J v1).mp hv₁).2 (rtNt J hβ hx2
      hw hu2 hv2 hxβ hnu2)
    have hlt_sum : E (mN J (aN J x1 x2) (mN J v1 v2)) (mN J (aN J (mN J v2 u1) (mN J v1 u2)) w) :=
      by
      rw [mlC J (adO J hx1o hx2o) (mlO J hv1o hv2o), mlD J (mlO J hv1o hv2o) hx1o hx2o, mlC J (adO
        J (mlO J hv2o hu1o) (mlO J hv1o hu2o)) hwo, mlD J hwo (mlO J hv2o hu1o) (mlO J hv1o hu2o)]
      have e1 : mN J (mN J v1 v2) x1 = mN J v2 (mN J x1 v1) := by
        rw [mlC J hv1o hv2o, mlA J hv2o hv1o hx1o, mlC J hv1o hx1o]
      have e2 : mN J (mN J v1 v2) x2 = mN J v1 (mN J x2 v2) := by
        rw [mlA J hv1o hv2o hx2o, mlC J hv2o hx2o]
      have e3 : mN J w (mN J v2 u1) = mN J v2 (mN J u1 w) := by
        rw [← mlA J hwo hv2o hu1o, mlC J hwo hv2o, mlA J hv2o hwo hu1o, mlC J hwo hu1o]
      have e4 : mN J w (mN J v1 u2) = mN J v1 (mN J u2 w) := by
        rw [← mlA J hwo hv1o hu2o, mlC J hwo hv1o, mlA J hv1o hwo hu2o, mlC J hwo hu2o]
      rw [e1, e2, e3, e4]
      have s1 := adL J (mlO J hv1o (mlO J hx2o hv2o)) (mlO J hv2o (mlO J hx1o hv1o)) (mlO J hv2o
        (mlO J hu1o hwo)) hl1
      rw [adC J (mlO J hv1o (mlO J hx2o hv2o)) (mlO J hv2o (mlO J hx1o hv1o)), adC J (mlO J hv1o
        (mlO J hx2o hv2o)) (mlO J hv2o (mlO J hu1o hwo))] at s1
      exact omT J (adO J (mlO J hv2o (mlO J hu1o hwo)) (mlO J hv1o (mlO J hu2o hwo))) s1 (adL J
        (mlO J hv2o (mlO J hu1o hwo)) (mlO J hv1o (mlO J hx2o hv2o)) (mlO J hv1o (mlO J hu2o hwo))
        hl2)
    exact ((leI J (mlO J ((mPo J _).mp huu).1 hwo) (mlO J (adO J hx1o hx2o) (mlO J hv1o hv2o))).mp
      hle) hlt_sum
  · obtain ⟨x1, x2, w, hx₁, hx2, hw, hxα, hxβ, hle2⟩ := (mRd J ha hb).mp hab
    exact (mRd J hc hd).mpr ⟨x1, x2, w, hx₁, hx2, hw, hxα, hxβ, rtTr J hc hd ha hb (adP J hx₁ hx2)
      hw hle hle2⟩
  · obtain ⟨x1, x2, w, hx₁, hx2, hw, hxα, hxβ, hle⟩ := (mRd J ha hb).mp hab
    obtain ⟨y1, z, hy1, hz, hyα, hlt1⟩ := hop1 x1 w hx₁ hw hxα
    have hzx1 := mlP J hz hx₁; have hzx2 := mlP J hz hx2
    have hwy1 := mlP J hw hy1; have hzw := mlP J hz hw
    have hyα' : E (oP J (mN J w y1) (mN J z w)) α := by
      rw [mlC J ((mPo J z).mp hz).1 ((mPo J w).mp hw).1, rpS J hα hy1 hz hw]; exact hyα
    have hxβ' : E (oP J (mN J z x2) (mN J z w)) β := (rpS J hβ hx2 hw hz).mpr hxβ
    have hc' := adP J hwy1 hzx2
    have hx1o := ((mPo J x1).mp hx₁).1; have hx2o := ((mPo J x2).mp hx2).1
    have hwo := ((mPo J w).mp hw).1; have hzo := ((mPo J z).mp hz).1
    have hy1o := ((mPo J y1).mp hy1).1; have hbo := ((mPo J b).mp hb).1
    have hao := ((mPo J a).mp ha).1
    refine ⟨_, _, hc', hzw, (mRd J hc' hzw).mpr ⟨_, _, _, hwy1, hzx2, hzw, hyα', hxβ', .inl rfl⟩,
      ?_⟩
    have h1 := mlE J hzo (mlO J hao hwo) (mlO J (adO J hx1o hx2o) hbo) ((mPo J z).mp hz).2 hle
    have hl : mN J z (mN J a w) = mN J a (mN J z w) := by
      rw [← mlA J hzo hao hwo, mlC J hzo hao, mlA J hao hzo hwo]
    have hr : mN J z (mN J (aN J x1 x2) b) = mN J (aN J (mN J z x1) (mN J z x2)) b := by
      rw [← mlA J hzo (adO J hx1o hx2o) hbo, mlD J hzo hx1o hx2o]
    rw [hl, hr] at h1
    have hlt' : E (aN J (mN J z x1) (mN J z x2)) (aN J (mN J w y1) (mN J z x2)) := by
      rw [adC J (mlO J hzo hx1o) (mlO J hzo hx2o), adC J (mlO J hwo hy1o) (mlO J hzo hx2o), mlC J
        hzo hx1o, mlC J hwo hy1o]
      exact adL J (mlO J hzo hx2o) (mlO J hx1o hzo) (mlO J hy1o hwo) hlt1
    have h2 : E (mN J (aN J (mN J z x1) (mN J z x2)) b) (mN J (aN J (mN J w y1) (mN J z x2)) b) :=
      by
      have hzz := adO J (mlO J hzo hx1o) (mlO J hzo hx2o)
      have hwz := adO J (mlO J hwo hy1o) (mlO J hzo hx2o); rw [mlC J hzz hbo, mlC J hwz hbo]
      exact mlL J hbo hzz hwz ((mPo J b).mp hb).2 hlt'
    exact h1.elim (fun he => he.symm ▸ h2) (fun h' => omT J (mlO J (adO J (mlO J hwo hy1o) (mlO J
      hzo hx2o)) hbo) h' h2)
private lemma rdC (J : ZM E) (α β : V) : radd J α β = radd J β α := by
  refine J.1 _ _ fun p => ?_
  by_cases hp : E p (cP J (omP J) (omP J))
  · obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp hp
    rw [mRd J hc hd, mRd J hc hd]
    exact ⟨fun ⟨a1, a2, b, h1, h2, hb, hα, hβ, hle⟩ => ⟨a2, a1, b, h2, h1, hb, hβ, hα, adC J ((mPo
      J a1).mp h1).1 ((mPo J a2).mp h2).1 ▸ hle⟩, fun ⟨a2, a1, b, h2, h1, hb, hβ, hα, hle⟩ => ⟨a1,
      a2, b, h1, h2, hb, hα, hβ, adC J ((mPo J a2).mp h2).1 ((mPo J a1).mp h1).1 ▸ hle⟩⟩
  · exact ⟨fun h => exF (hp ((mSp J _ _ p).mp h).1), fun h => exF (hp ((mSp J _ _ p).mp h).1)⟩
private lemma rdA (J : ZM E) {α β γ : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) (hγ : E γ (rpos
  J)) : radd J (radd J α β) γ = radd J α (radd J β γ) := by
  have hsym : ∀ {x y z}, E x (rpos J) → E y (rpos J) → E z (rpos J) → Sub E (radd J (radd J x y) z)
    (radd J x (radd J y z)) := by
    intro x y z hx hy hz p hp
    obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨a12, a3, b, ha12, ha3, hb, h₁₂, h₃, hle⟩ := (mRd J hc hd).mp hp
    obtain ⟨u1, u2, w, hu1, hu2, hw, h₁, h₂, hle12⟩ := (mRd J ha12 hb).mp h₁₂
    have bw := mlP J hb hw; have u1o := ((mPo J u1).mp hu1).1; have u2o := ((mPo J u2).mp hu2).1
    have wo := ((mPo J w).mp hw).1; have bo := ((mPo J b).mp hb).1
    have a12o := ((mPo J a12).mp ha12).1; have a3o := ((mPo J a3).mp ha3).1
    have bu1 := mlP J hb hu1; have bu2 := mlP J hb hu2; have wa3 := mlP J hw ha3
    have hyz : E (oP J (aN J (mN J b u2) (mN J w a3)) (mN J b w)) (radd J y z) := (mRd J (adP J bu2
      wa3) bw).mpr ⟨_, _, _, bu2, wa3, bw, (rpS J hy hu2 hw hb).mpr h₂,
        by rw [mlC J bo wo]; exact (rpS J hz ha3 hb hw).mpr h₃, .inl rfl⟩
    refine (mRd J hc hd).mpr ⟨_, _, _, bu1, adP J bu2 wa3, bw, (rpS J hx hu1 hw hb).mpr h₁, hyz,
      rtTr J hc hd (adP J ha12 ha3) hb (adP J bu1 (adP J bu2 wa3)) bw hle ?_⟩
    rw [← adA J (mlO J bo u1o) (mlO J bo u2o) (mlO J wo a3o), ← mlD J bo u1o u2o]
    have hl : mN J (aN J a12 a3) (mN J b w) = aN J (mN J b (mN J a12 w)) (mN J b (mN J w a3)) := by
      rw [mlC J (adO J a12o a3o) (mlO J bo wo), mlD J (mlO J bo wo) a12o a3o, mlA J bo wo a12o, mlC
        J wo a12o, mlA J bo wo a3o]
    have hr : mN J (aN J (mN J b (aN J u1 u2)) (mN J w a3)) b = aN J (mN J b (mN J (aN J u1 u2) b))
      (mN J b (mN J w a3)) := by
      rw [mlC J (adO J (mlO J bo (adO J u1o u2o)) (mlO J wo a3o)) bo, mlD J bo (mlO J bo (adO J u1o
        u2o)) (mlO J wo a3o), mlC J bo (adO J u1o u2o)]
    rw [hl, hr]
    rcases mlE J bo (mlO J a12o wo) (mlO J (adO J u1o u2o) bo)
      ((mPo J b).mp hb).2 hle12 with he | hlt
    · exact .inl (by rw [he])
    · right
      rw [adC J (mlO J bo (mlO J a12o wo)) (mlO J bo (mlO J wo a3o)), adC J (mlO J bo (mlO J (adO J
        u1o u2o) bo)) (mlO J bo (mlO J wo a3o))]
      exact adL J (mlO J bo (mlO J wo a3o)) (mlO J bo (mlO J a12o wo)) (mlO J bo (mlO J (adO J u1o
        u2o) bo)) hlt
  refine J.1 _ _ fun p => ⟨hsym hα hβ hγ p, fun hp => ?_⟩
  rw [rdC J α (radd J β γ), rdC J β γ] at hp; have h := hsym hγ hβ hα p hp
  rwa [rdC J γ (radd J β α), rdC J β α] at h
private lemma ltRd (J : ZM E) {α δ : V} (hα : E α (rpos J)) (hδ : E δ (rpos J)) : RpL E α (radd J α
  δ) := by
  obtain ⟨d₀, hd₀, h1d0⟩ := (rpA J hδ).1; obtain ⟨d₁, hd₁, h1d1⟩ := (rpA J hα).1
  let d := mN J d₀ d₁; have hd : E d (omP J) := mlP J hd₀ hd₁
  have h1dδ : E (oP J (one J) d) δ := ((mRp J δ).mp hδ).2.2.2.1 _ _ _ _
    (oPo J) hd₀ (oPo J) hd h1d0 (by
      have d0o := ((mPo J d₀).mp hd₀).1; have d1o := ((mPo J d₁).mp hd₁).1
      rw [mlC J (oOm J) d0o, ml1 J d0o, mlC J (oOm J) (mlO J d0o d1o), ml1 J (mlO J d0o d1o)]
      have h1 : one J = d₁ ∨ E (one J) d₁ := (omS J (zOm J) d1o ((om0 J d1o).resolve_left ((mPo J
        d₁).mp hd₁).2)).symm
      have s := mlE J d0o (oOm J) d1o ((mPo J d₀).mp hd₀).2 h1
      rwa [ml1 J d0o] at s)
  have h1dα : E (oP J (one J) d) α := ((mRp J α).mp hα).2.2.2.1 _ _ _ _
    (oPo J) hd₁ (oPo J) hd h1d1 (by
      have d0o := ((mPo J d₀).mp hd₀).1; have d1o := ((mPo J d₁).mp hd₁).1
      rw [mlC J (oOm J) d1o, ml1 J d1o, mlC J (oOm J) (mlO J d0o d1o), ml1 J (mlO J d0o d1o), mlC J
        d0o d1o]
      have h1 : one J = d₀ ∨ E (one J) d₀ := (omS J (zOm J) d0o ((om0 J d0o).resolve_left ((mPo J
        d₀).mp hd₀).2)).symm
      have s := mlE J d1o (oOm J) d0o ((mPo J d₁).mp hd₁).2 h1
      rwa [ml1 J d1o] at s)
  refine ⟨fun p hp => ?_, fun he => ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := (mCp J _ _ p).mp (((mRp J α).mp hα).1 p hp)
    have ⟨hc1, hc2⟩ := rpos_common_denom J hα hδ ha hb (oPo J) hd hp h1dδ
    have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1
    have do' := ((mPo J d).mp hd).1
    refine (mRd J ha hb).mpr ⟨_, _, _, mlP J hd ha, mlP J hb (oPo J), mlP J hb hd, hc1, hc2, .inr
      ?_⟩
    rw [ml1 J bo, mlC J (adO J (mlO J do' ao) bo) bo,
      mlD J bo (mlO J do' ao) bo]
    have el : mN J a (mN J b d) = mN J b (mN J d a) := by
      rw [mlC J bo do', ← mlA J ao do' bo, mlC J (mlO J ao do') bo, mlC J ao do']
    rw [el]; have hbb := mlP J hb hb
    have s := adL J (mlO J bo (mlO J do' ao)) (zOm J)
      ((mPo J _).mp hbb).1
      ((om0 J ((mPo J _).mp hbb).1).resolve_left ((mPo J _).mp hbb).2)
    rwa [ad0 J (mlO J bo (mlO J do' ao))] at s
  · obtain ⟨k, hk, hkin, hkout⟩ := (rpA J hα).2 d hd h1dα
    have hko := ((mPo J k).mp hk).1
    have hsk : E (sC J k) (omP J) := (mPo J _).mpr ⟨sOm J hko, sN0 J k⟩
    have hadd1 : aN J k (one J) = sC J k := by
      rw [one, adS J hko (zOm J), ad0 J hko]
    have hin : E (oP J (sC J k) d) (radd J α δ) := (mRd J hsk hd).mpr ⟨k, one J, d, hk, oPo J, hd,
      hkin, h1dδ,
        .inl (by rw [hadd1])⟩
    exact hkout (he.symm ▸ hin)
private lemma rdL (J : ZM E) {α β γ : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) (hγ : E γ (rpos
  J)) (h : RpL E α β) : RpL E (radd J γ α) (radd J γ β) := by
  have hsub : Sub E (radd J γ α) (radd J γ β) := fun p hp => by
    obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨a1, a2, b, h1, h2, hb, hγ₁, hα₂, hle⟩ := (mRd J hc hd).mp hp
    exact (mRd J hc hd).mpr ⟨a1, a2, b, h1, h2, hb, hγ₁, h.1 _ hα₂, hle⟩
  refine ⟨hsub, fun he => ?_⟩
  obtain ⟨p, hpβ, hpα⟩ : ∃ p, E p β ∧ ¬ E p α := byC fun hn => h.2 (J.1 α β fun p => ⟨h.1 p, fun
    hpb => byC fun hpa => hn ⟨p, hpb, hpa⟩⟩)
  obtain ⟨u, v, hu, hv, rfl⟩ := (mCp J _ _ p).mp (((mRp J β).mp hβ).1 p hpβ)
  obtain ⟨u', v', hu', hv', hu'β, hlt⟩ := ((mRp J β).mp hβ).2.2.2.2 u v hu hv hpβ
  obtain ⟨d₀, hd₀, h1d0⟩ := (rpA J hγ).1; let d := mN J d₀ (mN J v v'); have hvv := mlP J hv hv'
  have hd := mlP J hd₀ hvv; have d0o := ((mPo J d₀).mp hd₀).1; have vo := ((mPo J v).mp hv).1
  have v'o := ((mPo J v').mp hv').1; have uo := ((mPo J u).mp hu).1
  have u'o := ((mPo J u').mp hu').1
  have hvvo := ((mPo J _).mp hvv).1; have do' := ((mPo J d).mp hd).1
  have h1dγ : E (oP J (one J) d) γ := ((mRp J γ).mp hγ).2.2.2.1 _ _ _ _
    (oPo J) hd₀ (oPo J) hd h1d0 (by
      rw [mlC J (oOm J) d0o, ml1 J d0o,
        mlC J (oOm J) do', ml1 J do']
      have s := mlE J d0o (oOm J) hvvo ((mPo J d₀).mp hd₀).2 ((omS J (zOm J) hvvo ((om0 J
        hvvo).resolve_left ((mPo J _).mp hvv).2)).symm)
      rwa [ml1 J d0o] at s)
  obtain ⟨k, hk, hkin, hkout⟩ := (rpA J hγ).2 d hd h1dγ; have hko := ((mPo J k).mp hk).1
  have hdu'v := mlP J hd₀ (mlP J hu' hv); have hduv' := mlP J hd₀ (mlP J hu hv')
  have hu'β' : E (oP J (mN J d₀ (mN J u' v)) d) β := by
    have e1 : d = mN J (mN J d₀ v) v' := by
      dsimp only [d]; rw [← mlA J d0o vo v'o]
    have e2 : mN J d₀ (mN J u' v) = mN J (mN J d₀ v) u' := by
      rw [mlC J u'o vo, ← mlA J d0o vo u'o]
    rw [e1, e2, rpS J hβ hu' hv' (mlP J hd₀ hv)]; exact hu'β
  have hupα : ¬ E (oP J (mN J d₀ (mN J u v')) d) α := by
    have e1 : d = mN J (mN J d₀ v') v := by
      dsimp only [d]; rw [mlC J vo v'o, ← mlA J d0o v'o vo]
    have e2 : mN J d₀ (mN J u v') = mN J (mN J d₀ v') u := by
      rw [mlC J uo v'o, ← mlA J d0o v'o uo]
    rw [e1, e2, rpS J hα hu hv (mlP J hd₀ hv')]; exact hpα
  let num := aN J k (mN J d₀ (mN J u' v)); have hnum := adP J hk hdu'v
  have hin : E (oP J num d) (radd J γ α) := he.symm ▸ (mRd J hnum hd).mpr ⟨k, mN J d₀ (mN J u' v),
    d, hk, hdu'v, hd, hkin, hu'β', .inl rfl⟩
  obtain ⟨x1, x2, w, hx₁, hx2, hw, hxγ, hxα, hle⟩ := (mRd J hnum hd).mp hin
  have hx1o := ((mPo J x1).mp hx₁).1; have hx2o := ((mPo J x2).mp hx2).1
  have hwo := ((mPo J w).mp hw).1
  have hl1 := rtNt J hγ hx₁ hw (sOm J hko |> fun h => (mPo J _).mpr ⟨h, sN0 J k⟩) hd hxγ hkout
  have hl2 := rtNt J hα hx2 hw hduv' hd hxα hupα
  have hsum_lt : E (mN J (aN J x1 x2) d) (mN J (aN J (sC J k) (mN J d₀ (mN J u v'))) w) := by
    rw [mlC J (adO J hx1o hx2o) do', mlD J do' hx1o hx2o,
      mlC J do' hx1o, mlC J do' hx2o,
      mlC J (adO J (sOm J hko) ((mPo J _).mp hduv').1) hwo,
      mlD J hwo (sOm J hko) ((mPo J _).mp hduv').1,
      mlC J hwo (sOm J hko), mlC J hwo ((mPo J _).mp hduv').1]
    have skw := mlO J (sOm J hko) hwo; have dvw := mlO J ((mPo J _).mp hduv').1 hwo
    have s1 := adL J (mlO J hx2o do') (mlO J hx1o do') skw hl1
    rw [adC J (mlO J hx2o do') (mlO J hx1o do'), adC J (mlO J hx2o do') skw] at s1
    exact omT J (adO J skw dvw) s1 (adL J skw (mlO J hx2o do') dvw hl2)
  have hnum_ge : aN J (sC J k) (mN J d₀ (mN J u v')) = num ∨ E (aN J (sC J k) (mN J d₀ (mN J u
    v'))) num := by
    have hgap := mlL J d0o (mlO J uo v'o) (mlO J u'o vo) ((mPo J d₀).mp hd₀).2 hlt; have _ := hgap
    have hgap' := mlL J d0o (mlO J uo v'o) (mlO J u'o vo) ((mPo J d₀).mp hd₀).2 hlt
    have hsg := (omS J ((mPo J _).mp hduv').1 ((mPo J _).mp hdu'v).1 hgap').symm
    rw [scA J hko ((mPo J _).mp hduv').1, ← adS J hko ((mPo J _).mp hduv').1]
    exact hsg.imp (congrArg (aN J k)) (adL J hko (sOm J ((mPo J _).mp hduv').1) ((mPo J _).mp
      hdu'v).1)
  have hge2 : mN J (aN J (sC J k) (mN J d₀ (mN J u v'))) w = mN J num w ∨ E (mN J (aN J (sC J k)
    (mN J d₀ (mN J u v'))) w) (mN J num w) := by
    have hskd := adO J (sOm J hko) ((mPo J _).mp hduv').1
    rw [mlC J hskd hwo, mlC J ((mPo J _).mp hnum).1 hwo]
    exact mlE J hwo hskd ((mPo J _).mp hnum).1 ((mPo J w).mp hw).2 hnum_ge
  have hfin : E (mN J (aN J x1 x2) d) (mN J num w) := hge2.elim (fun e => e ▸ hsum_lt) (fun l =>
    omT J (mlO J ((mPo J _).mp hnum).1 hwo) hsum_lt l)
  exact ((leI J (mlO J ((mPo J _).mp hnum).1 hwo)
    (mlO J (adO J hx1o hx2o) do')).mp hle) hfin
private lemma rdK (J : ZM E) {α β γ : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) (hγ : E γ (rpos
  J)) (h : radd J γ α = radd J γ β) : α = β := by
  rcases rpos_trich J hα hβ with hl | he | hl
  · exact exF ((rdL J hα hβ hγ hl).2 h)
  · exact he
  · exact exF ((rdL J hβ hα hγ hl).2 h.symm)
private lemma rpB (J : ZM E) {α β : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) (hlt : RpL E α β) :
  ∃ δ : V, E δ (rpos J) ∧ radd J α δ = β := by
  let S := sS J (rpos J) (P := fun δ => ∀ p : V, E p (cP J (omP J) (omP J)) → (∃ c : V, E c (omP J)
    ∧ ∃ d : V, E d (omP J) ∧ ∃ a1 : V, E a1 (omP J) ∧ ∃ a2 : V, E a2 (omP J) ∧ ∃ b : V, E b (omP J)
    ∧ OP E c d p ∧ (∃ p1 : V, OP E a1 b p1 ∧ E p1 α) ∧ (∃ p2 : V, OP E a2 b p2 ∧ E p2 δ) ∧ (∃ s :
    V, BH E (adG J) a1 a2 s ∧ RatLe J c d s b)) → E p β) (fBU (fc (cP J (omP J) (omP J))) (fI (fBX
    (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fA (fOp
    z4 z3 z5) (fA (fX (fA (fOp z3 z1 z0) (fM z0 (fc α)))) (fA (fX (fA (fOp z2 z1 z0) (fM z0 z7)))
    (fX (fA (fAd J z3 z2 z0) (fRLe J z5 z4 z0 z1))))))))))) (fM z0 (fc β))))
  have mem_S : ∀ δ, E δ S ↔ E δ (rpos J) ∧ Sub E (radd J α δ) β := fun δ => (mSp J (rpos J) _
    δ).trans (and_congr_right fun _ =>
      ⟨fun h p hp => by
          rcases (mSp J _ _ p).mp hp with ⟨hpc, hex⟩; exact h p hpc hex,
        fun h p hpc hex => h p ((mSp J _ _ p).mpr ⟨hpc, hex⟩)⟩)
  have hsmall : ∀ {γ₁ γ₂}, E γ₁ (rpos J) → E γ₂ (rpos J) → RpL E γ₁ γ₂ → ∃ d : V, E d (omP J) ∧ Sub
    E (radd J γ₁ (rCt J (one J) d)) γ₂ := by
    intro γ₁ γ₂ hγ₁ hγ₂ h12
    obtain ⟨p, hp₂, hp₁⟩ : ∃ p, E p γ₂ ∧ ¬ E p γ₁ := byC fun hn => h12.2 (J.1 γ₁ γ₂ fun p => ⟨h12.1
      p, fun h2 => byC fun h1 => hn ⟨p, h2, h1⟩⟩)
    obtain ⟨u, v, hu, hv, rfl⟩ := (mCp J _ _ p).mp (((mRp J γ₂).mp hγ₂).1 p hp₂)
    obtain ⟨u', v', hu', hv', hu'2, hlt'⟩ := ((mRp J γ₂).mp hγ₂).2.2.2.2 u v hu hv hp₂
    let d := mN J v v'; have hd := mlP J hv hv'
    refine ⟨d, hd, fun q hq => ?_⟩
    obtain ⟨c, e, hc, he, rfl⟩ := (mCp J _ _ q).mp ((mSp J _ _ q).mp hq).1
    obtain ⟨x1, x2, w, hx₁, hx2, hw, hxγ₁, hxrc, hle⟩ := (mRd J hc he).mp hq
    have hl1 := rtNt J hγ₁ hx₁ hw hu hv hxγ₁ hp₁; have hl2 := (mRC J (oPo J) hd hx2 hw).mp hxrc
    have vo := ((mPo J v).mp hv).1; have v'o := ((mPo J v').mp hv').1
    have uo := ((mPo J u).mp hu).1; have u'o := ((mPo J u').mp hu').1
    have hx1o := ((mPo J x1).mp hx₁).1; have hx2o := ((mPo J x2).mp hx2).1
    have hwo := ((mPo J w).mp hw).1; have do' := ((mPo J d).mp hd).1
    rw [mlC J (oOm J) hwo, ml1 J hwo] at hl2
    have hsum_le : mN J (aN J x1 x2) v' = mN J u' w ∨ E (mN J (aN J x1 x2) v') (mN J u' w) := by
      have s1 := mlL J v'o (mlO J hx1o vo) (mlO J uo hwo) ((mPo J v').mp hv').2 hl1
      have s2 := adL J (mlO J hx2o do') (mlO J v'o (mlO J hx1o vo)) (mlO J v'o (mlO J uo hwo)) s1
      rw [adC J (mlO J hx2o do') (mlO J v'o (mlO J hx1o vo)),
        adC J (mlO J hx2o do') (mlO J v'o (mlO J uo hwo))] at s2
      have s3 := omT J (adO J (mlO J v'o (mlO J uo hwo)) hwo) s2
        (adL J (mlO J v'o (mlO J uo hwo)) (mlO J hx2o do') hwo hl2)
      have hl : aN J (mN J v' (mN J x1 v)) (mN J x2 d) = mN J v (mN J (aN J x1 x2) v') := by
        dsimp only [d]
        rw [mlC J (adO J hx1o hx2o) v'o, mlD J v'o hx1o hx2o, mlD J vo (mlO J v'o hx1o) (mlO J v'o
          hx2o), ← mlA J vo v'o hx1o, mlC J vo v'o, mlA J v'o vo hx1o, mlC J vo hx1o, ← mlA J vo
          v'o hx2o, mlC J (mlO J vo v'o) hx2o, mlC J v'o vo]
      have hgap := (omS J (mlO J uo v'o) (mlO J u'o vo) hlt').symm
      have hr1 : aN J (mN J v' (mN J u w)) w = mN J (sC J (mN J u v')) w := by
        rw [scM J (mlO J uo v'o) hwo, mlC J uo v'o, mlA J v'o uo hwo]
      rw [hl, hr1] at s3
      have hr2 : mN J (sC J (mN J u v')) w = mN J v (mN J u' w) ∨ E (mN J (sC J (mN J u v')) w) (mN
        J v (mN J u' w)) := by
        have := mlE J hwo (sOm J (mlO J uo v'o)) (mlO J u'o vo) ((mPo J w).mp hw).2 hgap
        rw [mlC J hwo (sOm J (mlO J uo v'o)), mlC J hwo (mlO J u'o vo), mlC J u'o vo, mlA J vo u'o
          hwo] at this
        exact this
      exact .inr (mlK J vo (mlO J (adO J hx1o hx2o) v'o) (mlO J u'o hwo) ((mPo J v).mp hv).2
        (hr2.elim (fun e => e ▸ s3) (fun l => omT J (mlO J vo (mlO J u'o hwo)) s3 l)))
    exact ((mRp J γ₂).mp hγ₂).2.2.2.1 u' v' c e hu' hv' hc he hu'2 (rtTr J hc he (adP J hx₁ hx2) hw
      hu' hv' hle hsum_le)
  obtain ⟨d₀, hd₀, hsd0⟩ := hsmall hα hβ hlt
  have hS_sub : Sub E S (rpos J) := fun γ hγ => ((mem_S γ).mp hγ).1
  have hS_ub : ∀ γ, E γ S → Sub E γ β := fun γ hγ => fun p hp => ((mem_S γ).mp hγ).2 p ((rdC J α
    γ).symm ▸ (ltRd J ((mem_S γ).mp hγ).1 hα).1 p hp)
  have ⟨hδ, hub, _⟩ := rpL J hS_sub ⟨rCt J (one J) d₀, (mem_S _).mpr ⟨rCM J (oPo J) hd₀, hsd0⟩⟩ hβ
    hS_ub
  let δ := sU J S
  have hle_β : Sub E (radd J α δ) β := fun p hp => by
    obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨a1, a2, b, h1, h2, hb, hα₁, hδ₂, hle⟩ := (mRd J hc hd).mp hp
    obtain ⟨γ, hγS, hγ₂⟩ := (mSU J S _).mp hδ₂
    exact ((mem_S γ).mp hγS).2 _ ((mRd J hc hd).mpr ⟨a1, a2, b, h1, h2, hb, hα₁, hγ₂, hle⟩)
  refine ⟨δ, hδ, ?_⟩
  apply byC; intro hne
  obtain ⟨d₁, hd₁, hsd1⟩ := hsmall (rdM J hα hδ) hβ ⟨hle_β, hne⟩; let ε := rCt J (one J) d₁
  have hε := rCM J (oPo J) hd₁; rw [rdA J hα hδ hε] at hsd1
  have hδεS : E (radd J δ ε) S := (mem_S _).mpr ⟨rdM J hδ hε, hsd1⟩; have h1 := hub _ hδεS
  have h2 := ltRd J hδ hε
  exact h2.2 (J.1 δ _ fun p => ⟨h2.1 p, h1 p⟩)
private noncomputable def rmul (J : ZM E) (α β : V) : V := sS J (cP J (omP J) (omP J)) (P := fun p
  => ∃ c : V, E c (omP J) ∧ ∃ d : V, E d (omP J) ∧ ∃ a1 : V, E a1 (omP J) ∧ ∃ b1 : V, E b1 (omP J)
  ∧ ∃ a2 : V, E a2 (omP J) ∧ ∃ b2 : V, E b2 (omP J) ∧ OP E c d p ∧ (∃ p1 : V, OP E a1 b1 p1 ∧ E p1
  α) ∧ (∃ p2 : V, OP E a2 b2 p2 ∧ E p2 β) ∧ (∃ aa bb : V, BH E (mlG J) a1 a2 aa ∧ BH E (mlG J) b1
  b2 bb ∧ RatLe J c d aa bb)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP
  J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fA (fOp z5 z4 z6) (fA (fX (fA (fOp z4 z3 z0) (fM z0 (fc
  α)))) (fA (fX (fA (fOp z2 z1 z0) (fM z0 (fc β)))) (fX (fX (fA (fMl J z5 z3 z1) (fA (fMl J z4 z2
  z0) (fRLe J z7 z6 z1 z0))))))))))))))
private lemma mRm (J : ZM E) {α β c d : V} (hc : E c (omP J)) (hd : E d (omP J)) : E (oP J c d)
  (rmul J α β) ↔ ∃ a1 b1 a2 b2 : V, E a1 (omP J) ∧ E b1 (omP J) ∧ E a2 (omP J) ∧ E b2 (omP J) ∧ E
  (oP J a1 b1) α ∧ E (oP J a2 b2) β ∧ (mN J c (mN J b1 b2) = mN J (mN J a1 a2) d ∨ E (mN J c (mN J
  b1 b2)) (mN J (mN J a1 a2) d)) := by
  refine (mSp J _ _ _).trans ⟨fun ⟨_, c', _, d', _, a1, h1, b1, k1, a2, h2, b2, k2, hp, ⟨p1, hp₁,
    hα⟩, ⟨p2, hp₂, hβ⟩, ⟨aa, bb, haa, hbb, hle⟩⟩ => ?_, fun ⟨a1, b1, a2, b2, h1, k1, h2, k2, hα,
    hβ, hle⟩ => ?_⟩
  · rcases oPj J ((opIf J c' d' _).mp hp) with ⟨rfl, rfl⟩
    rw [(opIf J a1 b1 p1).mp hp₁] at hα; rw [(opIf J a2 b2 p2).mp hp₂] at hβ
    rw [(bMl J ((mPo J a1).mp h1).1 ((mPo J a2).mp h2).1 aa).mp haa, (bMl J ((mPo J b1).mp k1).1
      ((mPo J b2).mp k2).1 bb).mp hbb] at hle
    exact ⟨a1, b1, a2, b2, h1, k1, h2, k2, hα, hβ, (rLI J hc hd (mlP J h1 h2) (mlP J k1 k2)).mp
      hle⟩
  · exact ⟨(opCp J).mpr ⟨hc, hd⟩, c, hc, d, hd, a1, h1, b1, k1, a2, h2, b2, k2, opIs J c d, ⟨_,
      opIs J a1 b1, hα⟩, ⟨_, opIs J a2 b2, hβ⟩, ⟨_, _, (bMl J ((mPo J a1).mp h1).1 ((mPo J a2).mp
      h2).1 _).mpr rfl, (bMl J ((mPo J b1).mp k1).1 ((mPo J b2).mp k2).1 _).mpr rfl, (rLI J hc hd
      (mlP J h1 h2) (mlP J k1 k2)).mpr hle⟩⟩
private lemma rmM (J : ZM E) {α β : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) : E (rmul J α β)
  (rpos J) := by
  rcases (mRp J α).mp hα with ⟨_, ⟨a1, b1, ha1, hb1, h₁⟩, ⟨u1, v1, hu1, hv₁, hnu1⟩, _, hop1⟩
  rcases (mRp J β).mp hβ with ⟨_, ⟨a2, b2, ha2, hb2, h₂⟩, ⟨u2, v2, hu2, hv2, hnu2⟩, _, _⟩
  have haa := mlP J ha1 ha2; have hbb := mlP J hb1 hb2
  have huu := mlP J hu1 hu2; have hvv := mlP J hv₁ hv2
  refine (mRp J _).mpr ⟨fun p hp => ((mSp J _ _ p).mp hp).1, ⟨_, _, haa, hbb, (mRm J haa hbb).mpr
    ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, h₁, h₂, .inl rfl⟩⟩, ⟨_, _, huu, hvv, fun h => ?_⟩, fun a b
    c d ha hb hc hd hab hle => ?_, fun a b ha hb hab => ?_⟩
  · obtain ⟨x1, y1, x2, y2, hx₁, hy1, hx2, hy2, hxα, hxβ, hle⟩ := (mRm J huu hvv).mp h
    have hl1 := rtNt J hα hx₁ hy1 hu1 hv₁ hxα hnu1; have hl2 := rtNt J hβ hx2 hy2 hu2 hv2 hxβ hnu2
    have x1o := ((mPo J x1).mp hx₁).1; have y1o := ((mPo J y1).mp hy1).1
    have x2o := ((mPo J x2).mp hx2).1; have y2o := ((mPo J y2).mp hy2).1
    have u1o := ((mPo J u1).mp hu1).1; have v1o := ((mPo J v1).mp hv₁).1
    have u2o := ((mPo J u2).mp hu2).1; have v2o := ((mPo J v2).mp hv2).1
    have s1 := mlL J (mlO J x2o v2o) (mlO J x1o v1o) (mlO J u1o y1o) ((mPo J _).mp (mlP J hx2
      hv2)).2 hl1
    rw [mlC J (mlO J x2o v2o) (mlO J x1o v1o), mlC J (mlO J x2o v2o) (mlO J u1o y1o)] at s1
    have s2 := omT J (mlO J (mlO J u1o y1o) (mlO J u2o y2o)) s1 (mlL J (mlO J u1o y1o) (mlO J x2o
      v2o) (mlO J u2o y2o) ((mPo J _).mp (mlP J hu1 hy1)).2 hl2)
    rw [ml4 J x1o v1o x2o v2o, ml4 J u1o y1o u2o y2o] at s2
    exact ((leI J (mlO J (mlO J u1o u2o) (mlO J y1o y2o)) (mlO J (mlO J x1o x2o) (mlO J v1o
      v2o))).mp hle) s2
  · obtain ⟨x1, y1, x2, y2, hx₁, hy1, hx2, hy2, hxα, hxβ, hle2⟩ := (mRm J ha hb).mp hab
    exact (mRm J hc hd).mpr ⟨x1, y1, x2, y2, hx₁, hy1, hx2, hy2, hxα, hxβ, rtTr J hc hd ha hb (mlP
      J hx₁ hx2) (mlP J hy1 hy2) hle hle2⟩
  · obtain ⟨x1, y1, x2, y2, hx₁, hy1, hx2, hy2, hxα, hxβ, hle⟩ := (mRm J ha hb).mp hab
    obtain ⟨w₁, z₁, hw₁, hz1, hwα, hlt1⟩ := hop1 x1 y1 hx₁ hy1 hxα
    have hc' := mlP J hw₁ hx2; have hd' := mlP J hz1 hy2
    refine ⟨_, _, hc', hd', (mRm J hc' hd').mpr ⟨w₁, z₁, x2, y2, hw₁, hz1, hx2, hy2, hwα, hxβ, .inl
      rfl⟩, ?_⟩
    have x1o := ((mPo J x1).mp hx₁).1; have y1o := ((mPo J y1).mp hy1).1
    have x2o := ((mPo J x2).mp hx2).1; have y2o := ((mPo J y2).mp hy2).1
    have w1o := ((mPo J w₁).mp hw₁).1; have z1o := ((mPo J z₁).mp hz1).1
    have hlt' : E (mN J (mN J x1 x2) (mN J z₁ y2)) (mN J (mN J w₁ x2) (mN J y1 y2)) := by
      rw [ml4 J x1o x2o z1o y2o, ml4 J w1o x2o y1o y2o, mlC J (mlO J x1o z1o) (mlO J x2o y2o), mlC
        J (mlO J w1o y1o) (mlO J x2o y2o)]
      exact mlL J (mlO J x2o y2o) (mlO J x1o z1o) (mlO J w1o y1o) ((mPo J _).mp (mlP J hx2 hy2)).2
        hlt1
    have hle' := rtTr J ha hb (mlP J hx₁ hx2) (mlP J hy1 hy2) hc' hd' hle (.inr hlt')
    refine hle'.resolve_left fun he => ?_
    have hbad := rtTr J hc' hd' ha hb (mlP J hx₁ hx2) (mlP J hy1 hy2) (.inl he.symm) hle
    exact ((leI J (mlO J ((mPo J _).mp hc').1 ((mPo J _).mp (mlP J hy1 hy2)).1) (mlO J ((mPo J
      _).mp (mlP J hx₁ hx2)).1 ((mPo J _).mp hd').1)).mp hbad) hlt'
private lemma rmC (J : ZM E) (α β : V) : rmul J α β = rmul J β α := by
  refine J.1 _ _ fun p => ?_
  by_cases hp : E p (cP J (omP J) (omP J))
  · obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp hp
    rw [mRm J hc hd, mRm J hc hd]
    exact ⟨fun ⟨a1, b1, a2, b2, h1, k1, h2, k2, hα, hβ, hle⟩ =>
        ⟨a2, b2, a1, b1, h2, k2, h1, k1, hβ, hα, by
          rwa [mlC J ((mPo J b2).mp k2).1 ((mPo J b1).mp k1).1, mlC J ((mPo J a2).mp h2).1 ((mPo J
            a1).mp h1).1]⟩,
      fun ⟨a2, b2, a1, b1, h2, k2, h1, k1, hβ, hα, hle⟩ =>
        ⟨a1, b1, a2, b2, h1, k1, h2, k2, hα, hβ, by
          rwa [mlC J ((mPo J b1).mp k1).1 ((mPo J b2).mp k2).1, mlC J ((mPo J a1).mp h1).1 ((mPo J
            a2).mp h2).1]⟩⟩
  · exact ⟨fun h => exF (hp ((mSp J _ _ p).mp h).1), fun h => exF (hp ((mSp J _ _ p).mp h).1)⟩
private lemma rmA (J : ZM E) (α β γ : V) : rmul J (rmul J α β) γ = rmul J α (rmul J β γ) := by
  have hsym : ∀ x y z p, E p (rmul J (rmul J x y) z) → E p (rmul J x (rmul J y z)) := by
    intro x y z p hp; obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨a12, b12, a3, b3, ha12, hb12, ha3, hb3, h₁₂, h₃, hle⟩ := (mRm J hc hd).mp hp
    obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, h₁, h₂, hle12⟩ := (mRm J ha12 hb12).mp h₁₂
    have ha23 := mlP J ha2 ha3; have hb23 := mlP J hb2 hb3
    have hyz := (mRm J ha23 hb23).mpr ⟨a2, b2, a3, b3, ha2, hb2, ha3, hb3, h₂, h₃, .inl rfl⟩
    refine (mRm J hc hd).mpr ⟨a1, b1, _, _, ha1, hb1, ha23, hb23, h₁, hyz, rtTr J hc hd (mlP J ha12
      ha3) (mlP J hb12 hb3) (mlP J ha1 ha23) (mlP J hb1 hb23) hle ?_⟩
    have a1o := ((mPo J a1).mp ha1).1; have b1o := ((mPo J b1).mp hb1).1
    have a2o := ((mPo J a2).mp ha2).1; have b2o := ((mPo J b2).mp hb2).1
    have a3o := ((mPo J a3).mp ha3).1; have b3o := ((mPo J b3).mp hb3).1
    have a12o := ((mPo J a12).mp ha12).1; have b12o := ((mPo J b12).mp hb12).1
    rw [← mlA J b1o b2o b3o, ← mlA J a1o a2o a3o, ml4 J a12o a3o (mlO J b1o b2o) b3o, ml4 J (mlO J
      a1o a2o) a3o b12o b3o, mlC J (mlO J a12o (mlO J b1o b2o)) (mlO J a3o b3o), mlC J (mlO J (mlO
      J a1o a2o) b12o) (mlO J a3o b3o)]
    exact mlE J (mlO J a3o b3o) (mlO J a12o (mlO J b1o b2o)) (mlO J (mlO J a1o a2o) b12o) ((mPo J
      _).mp (mlP J ha3 hb3)).2 hle12
  refine J.1 _ _ fun p => ⟨hsym α β γ p, fun hp => ?_⟩
  rw [rmC J α (rmul J β γ), rmC J β γ] at hp; have h := hsym γ β α p hp
  rwa [rmC J γ (rmul J β α), rmC J β α] at h
private lemma rm1 (J : ZM E) {α : V} (hα : E α (rpos J)) : rmul J α (rone J) = α := by
  refine J.1 _ _ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, h₁, h₂, hle⟩ := (mRm J hc hd).mp hp
    have hlt := (opair_mem_rone J ha2 hb2).mp h₂
    have a1o := ((mPo J a1).mp ha1).1; have b1o := ((mPo J b1).mp hb1).1
    have a2o := ((mPo J a2).mp ha2).1; have b2o := ((mPo J b2).mp hb2).1
    have h2 : E (mN J (mN J a1 a2) b1) (mN J a1 (mN J b1 b2)) := by
      have := mlL J (mlO J a1o b1o) a2o b2o ((mPo J _).mp (mlP J ha1 hb1)).2 hlt
      rwa [mlA J a1o b1o a2o, mlC J b1o a2o, ← mlA J a1o a2o b1o, mlA J a1o b1o b2o] at this
    exact ((mRp J α).mp hα).2.2.2.1 a1 b1 c d ha1 hb1 hc hd h₁ (rtTr J hc hd (mlP J ha1 ha2) (mlP J
      hb1 hb2) ha1 hb1 hle (.inr h2))
  · obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp (((mRp J α).mp hα).1 p hp)
    obtain ⟨a, b, ha, hb, hab, hlt⟩ := ((mRp J α).mp hα).2.2.2.2 c d hc hd hp
    have hcb := mlP J hc hb; have had := mlP J ha hd
    have h1 : E (oP J (mN J c b) (mN J a d)) (rone J) := (opair_mem_rone J hcb had).mpr hlt
    refine (mRm J hc hd).mpr ⟨a, b, _, _, ha, hb, hcb, had, hab, h1, .inl ?_⟩
    have co := ((mPo J c).mp hc).1; have do' := ((mPo J d).mp hd).1
    have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1
    rw [← mlA J co bo (mlO J ao do'), mlC J (mlO J co bo) (mlO J ao do'),
      ml4 J ao do' co bo, mlC J do' bo, ← mlA J (mlO J ao co) bo do', mlA J ao co bo]
private lemma rmD (J : ZM E) {α β γ : V} (hα : E α (rpos J)) (hβ : E β (rpos J)) (hγ : E γ (rpos
  J)) : rmul J α (radd J β γ) = radd J (rmul J α β) (rmul J α γ) := by
  refine J.1 _ _ fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨a1, b1, s, b2, ha1, hb1, hs, hb2, h₁, hsβγ, hle⟩ := (mRm J hc hd).mp hp
    obtain ⟨x2, x3, w, hx2, hx3, hw, h₂, h₃, hles⟩ := (mRd J hs hb2).mp hsβγ
    have a1w := mlP J ha1 hw; have b1w := mlP J hb1 hw
    have a1x2 := mlP J ha1 hx2; have a1x3 := mlP J ha1 hx3
    have hm2 := (mRm J a1x2 b1w).mpr ⟨a1, b1, x2, w, ha1, hb1, hx2, hw, h₁, h₂, .inl rfl⟩
    have hm3 := (mRm J a1x3 b1w).mpr ⟨a1, b1, x3, w, ha1, hb1, hx3, hw, h₁, h₃, .inl rfl⟩
    refine (mRd J hc hd).mpr ⟨_, _, _, a1x2, a1x3, b1w, hm2, hm3, rtTr J hc hd (mlP J ha1 hs) (mlP
      J hb1 hb2) (adP J a1x2 a1x3) b1w hle ?_⟩
    have a1o := ((mPo J a1).mp ha1).1; have b1o := ((mPo J b1).mp hb1).1
    have so := ((mPo J s).mp hs).1; have b2o := ((mPo J b2).mp hb2).1
    have x2o := ((mPo J x2).mp hx2).1; have x3o := ((mPo J x3).mp hx3).1
    have wo := ((mPo J w).mp hw).1
    rw [← mlD J a1o x2o x3o, ml4 J a1o so b1o wo, ml4 J a1o (adO J x2o x3o) b1o b2o]
    exact mlE J (mlO J a1o b1o) (mlO J so wo) (mlO J (adO J x2o x3o) b2o) ((mPo J _).mp (mlP J ha1
      hb1)).2 hles
  · obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨u1, u2, w, hu1, hu2, hw, hm₁, hm2, hle⟩ := (mRd J hc hd).mp hp
    obtain ⟨a1, b1, x1, y1, ha1, hb1, hx₁, hy1, hα₁, hβ₁, hle1⟩ := (mRm J hu1 hw).mp hm₁
    obtain ⟨a2, b2, x2, y2, ha2, hb2, hx2, hy2, hα₂, hγ₂, hle2⟩ := (mRm J hu2 hw).mp hm2
    have a1o := ((mPo J a1).mp ha1).1; have b1o := ((mPo J b1).mp hb1).1
    have a2o := ((mPo J a2).mp ha2).1; have b2o := ((mPo J b2).mp hb2).1
    obtain ⟨a, b, ha, hb, hαab, hr₁, hr₂⟩ : ∃ a b, E a (omP J) ∧ E b (omP J) ∧ E (oP J a b) α ∧ (mN
      J a1 b = mN J a b1 ∨ E (mN J a1 b) (mN J a b1)) ∧ (mN J a2 b = mN J a b2 ∨ E (mN J a2 b) (mN
      J a b2)) := by
      rcases omC J (mlO J a1o b2o) (mlO J a2o b1o) with h | h | h
      · exact ⟨a2, b2, ha2, hb2, hα₂, .inr h, .inl rfl⟩
      · exact ⟨a2, b2, ha2, hb2, hα₂, .inl h, .inl rfl⟩
      · exact ⟨a1, b1, ha1, hb1, hα₁, .inl rfl, .inr h⟩
    have ao := ((mPo J a).mp ha).1; have bo := ((mPo J b).mp hb).1
    have x1o := ((mPo J x1).mp hx₁).1; have y1o := ((mPo J y1).mp hy1).1
    have x2o := ((mPo J x2).mp hx2).1; have y2o := ((mPo J y2).mp hy2).1
    have s1 := rtTr J hu1 hw (mlP J ha1 hx₁) (mlP J hb1 hy1)
      (mlP J ha hx₁) (mlP J hb hy1) hle1 (by
        rw [ml4 J a1o x1o bo y1o, ml4 J ao x1o b1o y1o, mlC J (mlO J a1o bo) (mlO J x1o y1o), mlC J
          (mlO J ao b1o) (mlO J x1o y1o)]
        exact mlE J (mlO J x1o y1o) (mlO J a1o bo) (mlO J ao b1o) ((mPo J _).mp (mlP J hx₁ hy1)).2
          hr₁)
    have s2 := rtTr J hu2 hw (mlP J ha2 hx2) (mlP J hb2 hy2)
      (mlP J ha hx2) (mlP J hb hy2) hle2 (by
        rw [ml4 J a2o x2o bo y2o, ml4 J ao x2o b2o y2o, mlC J (mlO J a2o bo) (mlO J x2o y2o), mlC J
          (mlO J ao b2o) (mlO J x2o y2o)]
        exact mlE J (mlO J x2o y2o) (mlO J a2o bo) (mlO J ao b2o) ((mPo J _).mp (mlP J hx2 hy2)).2
          hr₂)
    have ⟨hcβ, hcγ⟩ := rpos_common_denom J hβ hγ hx₁ hy1 hx2 hy2 hβ₁ hγ₂; have hyy := mlP J hy1 hy2
    have hss := adP J (mlP J hy2 hx₁) (mlP J hy1 hx2)
    have hsβγ : E (oP J _ _) (radd J β γ) := (mRd J hss hyy).mpr ⟨_, _, _, mlP J hy2 hx₁, mlP J hy1
      hx2, hyy, hcβ, hcγ, .inl rfl⟩
    have _ := hα
    refine (mRm J hc hd).mpr ⟨a, b, _, _, ha, hb, hss, hyy, hαab, hsβγ, rtTr J hc hd (adP J hu1
      hu2) hw (mlP J ha hss) (mlP J hb hyy) hle ?_⟩
    have u1o := ((mPo J u1).mp hu1).1; have u2o := ((mPo J u2).mp hu2).1
    have wo := ((mPo J w).mp hw).1
    have t1 := mlE J y2o (mlO J u1o (mlO J bo y1o)) (mlO J (mlO J ao x1o) wo) ((mPo J y2).mp hy2).2
      s1
    have t2 := mlE J y1o (mlO J u2o (mlO J bo y2o)) (mlO J (mlO J ao x2o) wo) ((mPo J y1).mp hy1).2
      s2
    have e1 : mN J y2 (mN J u1 (mN J b y1)) = mN J u1 (mN J b (mN J y1 y2)) := by
      rw [← mlA J y2o u1o (mlO J bo y1o), mlC J y2o u1o, mlA J u1o y2o (mlO J bo y1o), ← mlA J y2o
        bo y1o, mlC J y2o bo, mlA J bo y2o y1o, mlC J y2o y1o]
    have e2 : mN J y1 (mN J u2 (mN J b y2)) = mN J u2 (mN J b (mN J y1 y2)) := by
      rw [← mlA J y1o u2o (mlO J bo y2o), mlC J y1o u2o, mlA J u2o y1o (mlO J bo y2o), ← mlA J y1o
        bo y2o, mlC J y1o bo, mlA J bo y1o y2o]
    have e3 : mN J y2 (mN J (mN J a x1) w) = mN J (mN J a (mN J y2 x1)) w := by
      rw [← mlA J y2o (mlO J ao x1o) wo, ← mlA J y2o ao x1o, mlC J y2o ao, mlA J ao y2o x1o]
    have e4 : mN J y1 (mN J (mN J a x2) w) = mN J (mN J a (mN J y1 x2)) w := by
      rw [← mlA J y1o (mlO J ao x2o) wo, ← mlA J y1o ao x2o, mlC J y1o ao, mlA J ao y1o x2o]
    rw [e1, e3] at t1; rw [e2, e4] at t2; have hbyy := mlO J bo (mlO J y1o y2o)
    rw [mlC J (adO J u1o u2o) hbyy, mlD J hbyy u1o u2o, mlC J hbyy u1o, mlC J hbyy u2o, mlD J ao
      (mlO J y2o x1o) (mlO J y1o x2o), mlC J (adO J (mlO J ao (mlO J y2o x1o)) (mlO J ao (mlO J y1o
      x2o))) wo, mlD J wo (mlO J ao (mlO J y2o x1o)) (mlO J ao (mlO J y1o x2o)), mlC J wo (mlO J ao
      (mlO J y2o x1o)), mlC J wo (mlO J ao (mlO J y1o x2o))]
    have add_le : ∀ {p1 q1 p2 q2}, E p1 (om J) → E q1 (om J) → E p2 (om J) → E q2 (om J) → (p1 = q1
      ∨ E p1 q1) → (p2 = q2 ∨ E p2 q2) → aN J p1 p2 = aN J q1 q2 ∨ E (aN J p1 p2) (aN J q1 q2) :=
      by
      intro p1 q1 p2 q2 hp₁ hq1 hp₂ hq2 g1 g2
      have m1 : aN J p1 p2 = aN J q1 p2 ∨ E (aN J p1 p2) (aN J q1 p2) := by
        rw [adC J hp₁ hp₂, adC J hq1 hp₂]; exact g1.imp (congrArg (aN J p2)) (adL J hp₂ hp₁ hq1)
      have m2 : aN J q1 p2 = aN J q1 q2 ∨ E (aN J q1 p2) (aN J q1 q2) := g2.imp (congrArg (aN J
        q1)) (adL J hq1 hp₂ hq2)
      exact leT J (adO J hq1 hq2) m1 m2
    exact add_le (mlO J u1o hbyy) (mlO J (mlO J ao (mlO J y2o x1o)) wo) (mlO J u2o hbyy) (mlO J
      (mlO J ao (mlO J y1o x2o)) wo) t1 t2
private lemma rpI (J : ZM E) {α : V} (hα : E α (rpos J)) : ∃ β : V, E β (rpos J) ∧ rmul J α β =
  rone J := by
  let P := omP J
  let β := sS J (cP J P P) (P := fun p => ∃ c : V, E c P ∧ ∃ d : V, E d P ∧ ∃ u : V, E u P ∧ ∃ v :
    V, E v P ∧ ∃ q : V, OP E c d p ∧ OP E u v q ∧ ¬ E q α ∧ RatLt J c d v u) (fBX (fc P) (fBX (fc
    P) (fBX (fc P) (fBX (fc P) (fX (fA (fOp z4 z3 z5) (fA (fOp z2 z1 z0) (fA (fN (fM z0 (fc α)))
    (fRLt J z4 z3 z1 z2)))))))))
  have mem_β : ∀ {c d}, E c P → E d P → (E (oP J c d) β ↔ ∃ u v, E u P ∧ E v P ∧ ¬ E (oP J u v) α ∧
    E (mN J c u) (mN J v d)) := fun {c d} hc hd => (mSp J _ _ _).trans
      ⟨fun ⟨_, c', _, d', _, u, hu, v, hv, q, hp, hq, hnq, hlt⟩ => by
          rcases oPj J ((opIf J c' d' _).mp hp) with ⟨rfl, rfl⟩
          exact ⟨u, v, hu, hv, (opIf J u v q).mp hq ▸ hnq, (rTI J hc hd hv hu).mp hlt⟩,
        fun ⟨u, v, hu, hv, hnq, hlt⟩ => ⟨(opCp J).mpr ⟨hc, hd⟩, c, hc, d, hd, u, hu, v, hv, _, opIs
          J c d, opIs J u v, hnq, (rTI J hc hd hv hu).mpr hlt⟩⟩
  rcases (mRp J α).mp hα with ⟨_, ⟨a0, b₀, ha₀, hb₀, h₀⟩, ⟨u0, v0, hu₀, hv₀, hnu0⟩, _, _⟩
  have twoP : E (two J) P := (mPo J _).mpr ⟨tOm J, sN0 J _⟩
  have hβ : E β (rpos J) := (mRp J β).mpr ⟨fun p hp => ((mSp J _ _ p).mp hp).1, ⟨v0, mN J (two J)
    u0, hv₀, mlP J twoP hu₀,
        (mem_β hv₀ (mlP J twoP hu₀)).mpr ⟨u0, v0, hu₀, hv₀, hnu0, by
          have hvu := mlP J hv₀ hu₀; have hvuo := ((mPo J _).mp hvu).1
          have e : mN J v0 (mN J (two J) u0) = dbl J (mN J v0 u0) := by
            rw [← mlA J ((mPo J v0).mp hv₀).1 (tOm J) ((mPo J u0).mp hu₀).1, mlC J ((mPo J v0).mp
              hv₀).1 (tOm J), mlA J (tOm J) ((mPo J v0).mp hv₀).1 ((mPo J u0).mp hu₀).1, ml2 J
              hvuo]; rfl
          rw [e]; exact lt_dbl_of_pos J hvuo ((mPo J _).mp hvu).2⟩⟩,
      ⟨b₀, a0, hb₀, ha₀, fun h => by
        obtain ⟨u, v, hu, hv, hnu, hlt⟩ := (mem_β hb₀ ha₀).mp h
        have h2 := rtNt J hα ha₀ hb₀ hu hv h₀ hnu
        rw [mlC J ((mPo J b₀).mp hb₀).1 ((mPo J u).mp hu).1, mlC J ((mPo J v).mp hv).1 ((mPo J
          a0).mp ha₀).1] at hlt
        exact omI J (mlO J ((mPo J u).mp hu).1 ((mPo J b₀).mp hb₀).1) (omT J (mlO J ((mPo J u).mp
          hu).1 ((mPo J b₀).mp hb₀).1) hlt h2)⟩,
      fun a b c d ha hb hc hd hab hle => by
        obtain ⟨u, v, hu, hv, hnu, hlt⟩ := (mem_β ha hb).mp hab
        have hrc := ((mRp J _).mp (rCM J hv hu)).2.2.2.1 a b c d ha hb hc hd ((mRC J hv hu ha
          hb).mpr hlt) hle
        have hlt' := (mRC J hv hu hc hd).mp hrc
        exact (mem_β hc hd).mpr ⟨u, v, hu, hv, hnu, hlt'⟩,
      fun a b ha hb hab => by
        obtain ⟨u, v, hu, hv, hnu, hlt⟩ := (mem_β ha hb).mp hab
        obtain ⟨c, d, hc, hd, hrc, hlt'⟩ := ((mRp J _).mp (rCM J hv hu)).2.2.2.2 a b ha hb ((mRC J
          hv hu ha hb).mpr hlt)
        exact ⟨c, d, hc, hd, (mem_β hc hd).mpr ⟨u, v, hu, hv, hnu, (mRC J hv hu hc hd).mp hrc⟩,
          hlt'⟩⟩
  refine ⟨β, hβ, J.1 _ _ fun p => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp ((mSp J _ _ p).mp hp).1
    obtain ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, h₁, h₂, hle⟩ := (mRm J hc hd).mp hp
    obtain ⟨u, v, hu, hv, hnu, hlt2⟩ := (mem_β ha2 hb2).mp h₂
    have hlt1 := rtNt J hα ha1 hb1 hu hv h₁ hnu
    have a1o := ((mPo J a1).mp ha1).1; have b1o := ((mPo J b1).mp hb1).1
    have a2o := ((mPo J a2).mp ha2).1; have b2o := ((mPo J b2).mp hb2).1
    have uo := ((mPo J u).mp hu).1; have vo := ((mPo J v).mp hv).1
    have hprod : E (mN J a1 a2) (mN J b1 b2) := by
      have s1 := mlL J (mlO J a2o uo) (mlO J a1o vo) (mlO J uo b1o) ((mPo J _).mp (mlP J ha2 hu)).2
        hlt1
      rw [mlC J (mlO J a2o uo) (mlO J a1o vo), mlC J (mlO J a2o uo) (mlO J uo b1o)] at s1
      have s2 := omT J (mlO J (mlO J uo b1o) (mlO J vo b2o)) s1 (mlL J (mlO J uo b1o) (mlO J a2o
        uo) (mlO J vo b2o) ((mPo J _).mp (mlP J hu hb1)).2 hlt2)
      rw [ml4 J a1o vo a2o uo, mlC J vo uo, mlC J (mlO J a1o a2o) (mlO J uo vo), ml4 J uo b1o vo
        b2o] at s2
      exact mlK J (mlO J uo vo) (mlO J a1o a2o) (mlO J b1o b2o) ((mPo J _).mp (mlP J hu hv)).2 s2
    exact ((mRp J _).mp (r1M J)).2.2.2.1 _ _ c d (mlP J ha1 ha2) (mlP J hb1 hb2) hc hd
      ((opair_mem_rone J (mlP J ha1 ha2) (mlP J hb1 hb2)).mpr hprod) hle
  · -- For `(c, d) in rone` (`c < d`), pick `d_0` with `(1, d_0) in alpha` and set `m = d_0 * c`,
    obtain ⟨c, d, hc, hd, rfl⟩ := (mCp J _ _ p).mp (((mRp J _).mp (r1M J)).1 p hp)
    have hcd := (opair_mem_rone J hc hd).mp hp; obtain ⟨d₀, hd₀, h1d0⟩ := (rpA J hα).1
    let tc := mN J (two J) c; have htc := mlP J twoP hc; let m := mN J d₀ tc
    have hm := mlP J hd₀ htc
    have co := ((mPo J c).mp hc).1; have do' := ((mPo J d).mp hd).1
    have d0o := ((mPo J d₀).mp hd₀).1; have tco := ((mPo J tc).mp htc).1
    have mo := ((mPo J m).mp hm).1
    have htcm : E (oP J tc m) α := by
      have : tc = mN J tc (one J) := (ml1 J tco).symm
      rw [this]; dsimp only [m]; rw [mlC J d0o tco, ml1 J tco]
      have := (rpS J hα (oPo J) hd₀ htc).mpr h1d0; rwa [ml1 J tco] at this
    have h1m : E (oP J (one J) m) α := ((mRp J α).mp hα).2.2.2.1 tc m (one J) m
      htc hm (oPo J) hm htcm (by
        rw [mlC J (oOm J) mo, mlC J tco mo]
        exact mlE J mo (oOm J) tco ((mPo J m).mp hm).2 ((omS J (zOm J) tco ((om0 J
          tco).resolve_left ((mPo J tc).mp htc).2)).symm))
    obtain ⟨k, hk, hkin, hkout⟩ := (rpA J hα).2 m hm h1m; have ko := ((mPo J k).mp hk).1
    have hsk : E (sC J k) P := (mPo J _).mpr ⟨sOm J ko, sN0 J k⟩
    have hssk : E (sC J (sC J k)) P := (mPo J _).mpr ⟨sOm J (sOm J ko), sN0 J _⟩
    have hβin : E (oP J m (sC J (sC J k))) β := (mem_β hm hssk).mpr ⟨sC J k, m, hsk, hm, hkout, mlL
      J mo (sOm J ko) (sOm J (sOm J ko)) ((mPo J m).mp hm).2 ((mSc J _ _).mpr (.inr rfl))⟩
    have htck : tc = k ∨ E tc k := by
      have hlt := mlK J mo tco (sOm J ko) ((mPo J m).mp hm).2
        (by have := rtNt J hα htc hm hsk hm htcm hkout
            rwa [mlC J tco mo, mlC J (sOm J ko) mo] at this)
      exact ((mSc J k tc).mp hlt).symm
    have hscd : sC J c = d ∨ E (sC J c) d := (omS J co do' hcd).symm
    refine (mRm J hc hd).mpr ⟨k, m, m, sC J (sC J k), hk, hm, hm, hssk, hkin, hβin, ?_⟩
    have hck : mN J c (sC J (sC J k)) = mN J k d ∨ E (mN J c (sC J (sC J k))) (mN J k d) := by
      have s1 : mN J c (sC J (sC J k)) = mN J k (sC J c) ∨ E (mN J c (sC J (sC J k))) (mN J k (sC J
        c)) := by
        rw [mlS J co (sOm J ko), mlS J co ko, mlC J co ko, adA J (mlO J ko co) co co, ← ml2 J co,
          mlS J ko co]
        exact htck.imp (congrArg (aN J (mN J k c))) (adL J (mlO J ko co) tco ko)
      exact leT J (mlO J ko do') s1
        (mlE J ko (sOm J co) do' ((mPo J k).mp hk).2 hscd)
    have e1 : mN J c (mN J m (sC J (sC J k))) = mN J m (mN J c (sC J (sC J k))) := by
      rw [← mlA J co mo (sOm J (sOm J ko)), mlC J co mo, mlA J mo co (sOm J (sOm J ko))]
    have e2 : mN J (mN J k m) d = mN J m (mN J k d) := by
      rw [mlC J ko mo, mlA J mo ko do']
    rw [e1, e2]
    exact mlE J mo (mlO J co (sOm J (sOm J ko))) (mlO J ko do') ((mPo J m).mp hm).2 hck
private lemma exists_powerSetOfReals (J : ZM E) : ∃ pr : V, IsPowerSetOfReals E pr := by
  let RP := rpos J; let zR := oP J (eM J) (eM J)
  let pTag : V → V := fun x => oP J (one J) x
  let nTag : V → V := fun x => oP J (two J) x
  let oR := pTag (rone J)
  let R := bU J (sG J zR) (bU J (cP J (sG J (one J)) RP) (cP J (sG J (two J)) RP))
  have h02 : eM J ≠ two J := (sN0 J _).symm
  have h12 : one J ≠ two J := fun h => omI J (oOm J) (by
    have s : E (one J) (two J) := (mSc J (one J) (one J)).mpr (.inr rfl); rwa [← h] at s)
  have mem_R : ∀ u, E u R ↔ u = zR ∨ (∃ x, E x RP ∧ u = pTag x) ∨ (∃ x, E x RP ∧ u = nTag x) := by
    intro u; dsimp only [R]; rw [mBu J, mSg J, mBu J, mCp J, mCp J]
    exact or_congr_right (or_congr
      ⟨fun ⟨t, x, ht, hx, he⟩ => ⟨x, hx, by rw [(mSg J _ t).mp ht] at he; exact he⟩,
        fun ⟨x, hx, he⟩ => ⟨one J, x, (mSg J _ _).mpr rfl, hx, he⟩⟩
      ⟨fun ⟨t, x, ht, hx, he⟩ => ⟨x, hx, by rw [(mSg J _ t).mp ht] at he; exact he⟩,
        fun ⟨x, hx, he⟩ => ⟨two J, x, (mSg J _ _).mpr rfl, hx, he⟩⟩)
  have hzR : E zR R := (mem_R zR).mpr (.inl rfl)
  have hpR : ∀ {x}, E x RP → E (pTag x) R := fun hx => (mem_R _).mpr (.inr (.inl ⟨_, hx, rfl⟩))
  have hnR : ∀ {x}, E x RP → E (nTag x) R := fun hx => (mem_R _).mpr (.inr (.inr ⟨_, hx, rfl⟩))
  let raddG := mR J (cP J RP RP) RP (R := fun pr s => ∃ α : V, E α RP ∧ ∃ β : V, E β RP ∧ OP E α β
    pr ∧ ∀ q : V, E q s ↔ E q (cP J (omP J) (omP J)) ∧ ∃ c : V, E c (omP J) ∧ ∃ d : V, E d (omP J)
    ∧ ∃ a1 : V, E a1 (omP J) ∧ ∃ a2 : V, E a2 (omP J) ∧ ∃ b : V, E b (omP J) ∧ OP E c d q ∧ (∃ p1 :
    V, OP E a1 b p1 ∧ E p1 α) ∧ (∃ p2 : V, OP E a2 b p2 ∧ E p2 β) ∧ (∃ t : V, BH E (adG J) a1 a2 t
    ∧ RatLe J c d t b)) (fBX (fc RP) (fBX (fc RP) (fA (fOp z1 z0 z2) (fU (fE (fM z0 z4) (fA (fM z0
    (fc (cP J (omP J) (omP J)))) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc
    (omP J)) (fBX (fc (omP J)) (fA (fOp z4 z3 z5) (fA (fX (fA (fOp z3 z1 z0) (fM z0 z8))) (fA (fX
    (fA (fOp z2 z1 z0) (fM z0 z7))) (fX (fA (fAd J z3 z2 z0) (fRLe J z5 z4 z0 z1)))))))))))))))))
  have hraddB : ∀ {α β}, E α RP → E β RP → ∀ s, BH E raddG α β s ↔ s = radd J α β := by
    intro α β hα hβ s
    refine ⟨fun ⟨xy, hxy, hr⟩ => ?_, fun hse => ⟨_, opIs J α β, (rMk J _ RP _ _ s).mpr ⟨(opCp
      J).mpr ⟨hα, hβ⟩, hse ▸ rdM J hα hβ, α, hα, β, hβ, opIs J α β, fun q => hse ▸ mSp J _ _ q⟩⟩⟩
    rw [(opIf J α β xy).mp hxy] at hr
    rcases ((rMk J _ RP _ _ s).mp hr).2.2 with ⟨α', _, β', _, hp, hq⟩
    rcases oPj J ((opIf J α' β' _).mp hp) with ⟨rfl, rfl⟩
    refine J.1 s (radd J α β) fun q => ⟨fun h => ?_, fun h => ?_⟩
    · rcases (hq q).mp h with ⟨_, c, hc, d, hd, a1, h₁, a2, h₂, b, hb, hcd, ⟨p1, hp₁, hm₁⟩, ⟨p2,
        hp₂, hm2⟩, t, ht, hle⟩
      rw [(opIf J c d q).mp hcd]; rw [(opIf J a1 b p1).mp hp₁] at hm₁; rw [(opIf J a2 b p2).mp hp₂]
        at hm2
      rw [(bAd J ((mPo J a1).mp h₁).1 ((mPo J a2).mp h₂).1 t).mp ht] at hle
      exact (mRd J hc hd).mpr ⟨a1, a2, b, h₁, h₂, hb, hm₁, hm2, (rLI J hc hd (adP J h₁ h₂) hb).mp
        hle⟩
    · rcases (mCp J _ _ q).mp ((mSp J _ _ q).mp h).1 with ⟨c, d, hc, hd, rfl⟩
      rcases (mRd J hc hd).mp h with ⟨a1, a2, b, h₁, h₂, hb, hm₁, hm2, hle⟩
      exact (hq _).mpr ⟨(opCp J).mpr ⟨hc, hd⟩, c, hc, d, hd, a1, h₁, a2, h₂, b, hb, opIs J c d, ⟨_,
        opIs J a1 b, hm₁⟩, ⟨_, opIs J a2 b, hm2⟩, _, (bAd J ((mPo J a1).mp h₁).1 ((mPo J a2).mp
        h₂).1 _).mpr rfl, (rLI J hc hd (adP J h₁ h₂) hb).mpr hle⟩
  let rmulG := mR J (cP J RP RP) RP (R := fun pr s => ∃ α : V, E α RP ∧ ∃ β : V, E β RP ∧ OP E α β
    pr ∧ ∀ q : V, E q s ↔ E q (cP J (omP J) (omP J)) ∧ ∃ c : V, E c (omP J) ∧ ∃ d : V, E d (omP J)
    ∧ ∃ a1 : V, E a1 (omP J) ∧ ∃ b1 : V, E b1 (omP J) ∧ ∃ a2 : V, E a2 (omP J) ∧ ∃ b2 : V, E b2
    (omP J) ∧ OP E c d q ∧ (∃ p1 : V, OP E a1 b1 p1 ∧ E p1 α) ∧ (∃ p2 : V, OP E a2 b2 p2 ∧ E p2 β)
    ∧ (∃ aa bb : V, BH E (mlG J) a1 a2 aa ∧ BH E (mlG J) b1 b2 bb ∧ RatLe J c d aa bb)) (fBX (fc
    RP) (fBX (fc RP) (fA (fOp z1 z0 z2) (fU (fE (fM z0 z4) (fA (fM z0 (fc (cP J (omP J) (omP J))))
    (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX (fc (omP J)) (fBX
    (fc (omP J)) (fA (fOp z5 z4 z6) (fA (fX (fA (fOp z4 z3 z0) (fM z0 z9))) (fA (fX (fA (fOp z2 z1
    z0) (fM z0 z8))) (fX (fX (fA (fMl J z5 z3 z1) (fA (fMl J z4 z2 z0) (fRLe J z7 z6 z1
    z0))))))))))))))))))))
  have hrmulB : ∀ {α β}, E α RP → E β RP → ∀ s, BH E rmulG α β s ↔ s = rmul J α β := by
    intro α β hα hβ s
    refine ⟨fun ⟨xy, hxy, hr⟩ => ?_, fun hse => ⟨_, opIs J α β, (rMk J _ RP _ _ s).mpr ⟨(opCp
      J).mpr ⟨hα, hβ⟩, hse ▸ rmM J hα hβ, α, hα, β, hβ, opIs J α β, fun q => hse ▸ mSp J _ _ q⟩⟩⟩
    rw [(opIf J α β xy).mp hxy] at hr
    rcases ((rMk J _ RP _ _ s).mp hr).2.2 with ⟨α', _, β', _, hp, hq⟩
    rcases oPj J ((opIf J α' β' _).mp hp) with ⟨rfl, rfl⟩
    refine J.1 s (rmul J α β) fun q => ⟨fun h => ?_, fun h => ?_⟩
    · rcases (hq q).mp h with ⟨_, c, hc, d, hd, a1, h₁, b1, k₁, a2, h₂, b2, k₂, hcd, ⟨p1, hp₁, hm₁⟩,
        ⟨p2, hp₂, hm2⟩, aa, bb, haa, hbb, hle⟩
      rw [(opIf J c d q).mp hcd]; rw [(opIf J a1 b1 p1).mp hp₁] at hm₁; rw [(opIf J a2 b2 p2).mp
        hp₂] at hm2
      rw [(bMl J ((mPo J a1).mp h₁).1 ((mPo J a2).mp h₂).1 aa).mp haa, (bMl J ((mPo J b1).mp k₁).1
        ((mPo J b2).mp k₂).1 bb).mp hbb] at hle
      exact (mRm J hc hd).mpr ⟨a1, b1, a2, b2, h₁, k₁, h₂, k₂, hm₁, hm2, (rLI J hc hd (mlP J h₁ h₂)
        (mlP J k₁ k₂)).mp hle⟩
    · rcases (mCp J _ _ q).mp ((mSp J _ _ q).mp h).1 with ⟨c, d, hc, hd, rfl⟩
      rcases (mRm J hc hd).mp h with ⟨a1, b1, a2, b2, h₁, k₁, h₂, k₂, hm₁, hm2, hle⟩
      exact (hq _).mpr ⟨(opCp J).mpr ⟨hc, hd⟩, c, hc, d, hd, a1, h₁, b1, k₁, a2, h₂, b2, k₂, opIs J
        c d, ⟨_, opIs J a1 b1, hm₁⟩, ⟨_, opIs J a2 b2, hm2⟩, _, _, (bMl J ((mPo J a1).mp h₁).1
        ((mPo J a2).mp h₂).1 _).mpr rfl, (bMl J ((mPo J b1).mp k₁).1 ((mPo J b2).mp k₂).1 _).mpr
        rfl, (rLI J hc hd (mlP J h₁ h₂) (mlP J k₁ k₂)).mpr hle⟩
  let IsDiff : V → V → V → Prop := fun p q u => E p RP ∧ E q RP ∧ ((p = q ∧ u = zR) ∨ (∃ x : V, E x
    RP ∧ OP E (one J) x u ∧ BH E raddG q x p) ∨ (∃ x : V, E x RP ∧ OP E (two J) x u ∧ BH E raddG p
    x q))
  have hDiffDef : FOD E 3 (fun zs => IsDiff (zs 0) (zs 1) (zs 2)) := fA (fM z0 (fc RP)) (fA (fM z1
    (fc RP)) (fO (fA (fQ z0 z1) (fQ z2 (fc zR))) (fO (fBX (fc RP) (fA (fOp (fc (one J)) z0 z3) (fBo
    (fc raddG) z2 z0 z1))) (fBX (fc RP) (fA (fOp (fc (two J)) z0 z3) (fBo (fc raddG) z1 z0 z2))))))
  have diff_of_R : ∀ {u}, E u R → ∃ p q, IsDiff p q u := fun {u} hu => by
    have h1 := r1M J
    rcases (mem_R u).mp hu with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨rone J, rone J, h1, h1, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨radd J (rone J) x, rone J, rdM J h1 hx, h1, .inr (.inl ⟨x, hx, opIs J _ x, (hraddB h1
        hx _).mpr rfl⟩)⟩
    · exact ⟨rone J, radd J (rone J) x, h1, rdM J h1 hx, .inr (.inr ⟨x, hx, opIs J _ x, (hraddB h1
        hx _).mpr rfl⟩)⟩
  have diff_ex : ∀ {p q}, E p RP → E q RP → ∃ u, E u R ∧ IsDiff p q u := fun {p q} hp hq => by
    rcases rpos_trich J hp hq with hlt | rfl | hlt
    · obtain ⟨x, hx, hpx⟩ := rpB J hp hq hlt
      exact ⟨nTag x, hnR hx, hp, hq, .inr (.inr ⟨x, hx, opIs J _ x, (hraddB hp hx q).mpr
        hpx.symm⟩)⟩
    · exact ⟨zR, hzR, hp, hp, .inl ⟨rfl, rfl⟩⟩
    · obtain ⟨x, hx, hqx⟩ := rpB J hq hp hlt
      exact ⟨pTag x, hpR hx, hp, hq, .inr (.inl ⟨x, hx, opIs J _ x, (hraddB hq hx p).mpr
        hqx.symm⟩)⟩
  have diff_eq : ∀ {p1 q1 u1 p2 q2 u2}, IsDiff p1 q1 u1 → IsDiff p2 q2 u2 → (u1 = u2 ↔ radd J p1 q2
    = radd J p2 q1) := by
    intro p1 q1 u1 p2 q2 u2 ⟨hp₁, hq1, o1⟩ ⟨hp₂, hq2, o2⟩
    have radd4 : ∀ {a b c d}, E a RP → E b RP → E c RP → E d RP → radd J (radd J a b) (radd J c d)
      = radd J (radd J a c) (radd J b d) := by
      intro a b c d ha hb hc hd
      rw [rdA J ha hb (rdM J hc hd), ← rdA J hb hc hd, rdC J b c, rdA J hc hb hd, ← rdA J ha hc
        (rdM J hb hd)]
    rcases o1 with ⟨rfl, rfl⟩ | ⟨x1, hx₁, hu1, he₁⟩ | ⟨x1, hx₁, hu1, he₁⟩ <;>
      rcases o2 with ⟨rfl, rfl⟩ | ⟨x2, hx2, hu2, he2⟩ | ⟨x2, hx2, hu2, he2⟩
    · exact ⟨fun _ => rdC J p1 p2, fun _ => rfl⟩
    · rw [(opIf J _ x2 u2).mp hu2, (hraddB hq2 hx2 p2).mp he2]
      refine ⟨fun h => exF (zero_ne_one J (oPj J h).1), fun h => exF ?_⟩
      rw [rdC J (radd J q2 x2) p1, ← rdA J hp₁ hq2 hx2] at h
      exact (ltRd J (rdM J hp₁ hq2) hx2).2 h
    · rw [(opIf J _ x2 u2).mp hu2, (hraddB hp₂ hx2 q2).mp he2]
      refine ⟨fun h => exF (h02 (oPj J h).1), fun h => exF ?_⟩
      rw [← rdA J hp₁ hp₂ hx2, rdC J p2 p1] at h; exact (ltRd J (rdM J hp₁ hp₂) hx2).2 h.symm
    · rw [(opIf J _ x1 u1).mp hu1, (hraddB hq1 hx₁ p1).mp he₁]
      refine ⟨fun h => exF (zero_ne_one J (oPj J h).1.symm), fun h => exF ?_⟩
      rw [rdC J q1 x1, rdA J hx₁ hq1 hp₂, rdC J p2 q1, rdC J x1 (radd J q1 p2)] at h
      exact (ltRd J (rdM J hq1 hp₂) hx₁).2 h.symm
    · rw [(opIf J _ x1 u1).mp hu1, (opIf J _ x2 u2).mp hu2, (hraddB hq1 hx₁ p1).mp he₁, (hraddB hq2
        hx2 p2).mp he2]
      refine ⟨fun h => by
          rw [(oPj J h).2, rdA J hq1 hx2 hq2, rdC J x2 q2, ← rdA J hq1 hq2 hx2, rdC J q1 q2, rdA J
            hq2 hq1 hx2, rdC J q1 x2, ← rdA J hq2 hx2 hq1],
        fun h => congrArg pTag ?_⟩
      have h' : radd J (radd J q1 q2) x1 = radd J (radd J q1 q2) x2 := by
        rw [rdA J hq1 hq2 hx₁, rdC J q2 x1, ← rdA J hq1 hx₁ hq2, h, rdA J hq2 hx2 hq1, rdC J x2 q1,
          ← rdA J hq2 hq1 hx2, rdC J q2 q1]
      exact rdK J hx₁ hx2 (rdM J hq1 hq2) h'
    · rw [(opIf J _ x1 u1).mp hu1, (opIf J _ x2 u2).mp hu2, (hraddB hq1 hx₁ p1).mp he₁, (hraddB hp₂
        hx2 q2).mp he2]
      refine ⟨fun h => exF (h12 (oPj J h).1), fun h => exF ?_⟩
      rw [radd4 hq1 hx₁ hp₂ hx2, rdC J p2 q1] at h
      exact (ltRd J (rdM J hq1 hp₂) (rdM J hx₁ hx2)).2 h.symm
    · rw [(opIf J _ x1 u1).mp hu1, (hraddB hp₁ hx₁ q1).mp he₁]
      refine ⟨fun h => exF (h02 (oPj J h).1.symm), fun h => exF ?_⟩
      rw [← rdA J hp₂ hp₁ hx₁, rdC J p2 p1] at h; exact (ltRd J (rdM J hp₁ hp₂) hx₁).2 h
    · rw [(opIf J _ x1 u1).mp hu1, (opIf J _ x2 u2).mp hu2, (hraddB hp₁ hx₁ q1).mp he₁, (hraddB hq2
        hx2 p2).mp he2]
      refine ⟨fun h => exF (h12 (oPj J h).1.symm), fun h => exF ?_⟩
      rw [radd4 hq2 hx2 hp₁ hx₁, rdC J p1 q2] at h
      exact (ltRd J (rdM J hq2 hp₁) (rdM J hx2 hx₁)).2 h
    · rw [(opIf J _ x1 u1).mp hu1, (opIf J _ x2 u2).mp hu2, (hraddB hp₁ hx₁ q1).mp he₁, (hraddB hp₂
        hx2 q2).mp he2]
      refine ⟨fun h => by
          rw [(oPj J h).2, ← rdA J hp₁ hp₂ hx2, rdC J p1 p2, rdA J hp₂ hp₁ hx2],
        fun h => congrArg nTag ?_⟩
      rw [← rdA J hp₁ hp₂ hx2, ← rdA J hp₂ hp₁ hx₁, rdC J p2 p1] at h
      exact rdK J hx₁ hx2 (rdM J hp₁ hp₂) h.symm
  have radd4 : ∀ {a b c d}, E a RP → E b RP → E c RP → E d RP → radd J (radd J a b) (radd J c d) =
    radd J (radd J a c) (radd J b d) := by
    intro a b c d ha hb hc hd
    rw [rdA J ha hb (rdM J hc hd), ← rdA J hb hc hd, rdC J b c, rdA J hc hb hd, ← rdA J ha hc (rdM
      J hb hd)]
  let RR := cP J R R
  let addR := mR J RR R (R := fun pr w => ∃ u : V, E u R ∧ ∃ v : V, E v R ∧ ∃ p1 q1 p2 q2 p q : V,
    OP E u v pr ∧ IsDiff p1 q1 u ∧ IsDiff p2 q2 v ∧ BH E raddG p1 p2 p ∧ BH E raddG q1 q2 q ∧
    IsDiff p q w) (fBX (fc R) (fBX (fc R) (fX (fX (fX (fX (fX (fX (fA (fOp z7 z6 z8) (fA (fS3
    hDiffDef z5 z4 z7) (fA (fS3 hDiffDef z3 z2 z6) (fA (fBo (fc raddG) z5 z3 z1) (fA (fBo (fc
    raddG) z4 z2 z0) (fS3 hDiffDef z1 z0 z9))))))))))))))
  have addR_iff : ∀ {u v w p1 q1 p2 q2}, E u R → E v R → IsDiff p1 q1 u → IsDiff p2 q2 v → (BH E
    addR u v w ↔ E w R ∧ IsDiff (radd J p1 p2) (radd J q1 q2) w) := by
    intro u v w p1 q1 p2 q2 hu hv d₁ d2
    refine ⟨fun ⟨xy, hxy, hr⟩ => ?_, fun ⟨hw, dw⟩ => ⟨_, opIs J u v, (rMk J RR R _ _ w).mpr ⟨(opCp
      J).mpr ⟨hu, hv⟩, hw, u, hu, v, hv, p1, q1, p2, q2, _, _, opIs J u v, d₁, d2, (hraddB d₁.1
      d2.1 _).mpr rfl, (hraddB d₁.2.1 d2.2.1 _).mpr rfl, dw⟩⟩⟩
    rw [(opIf J u v xy).mp hxy] at hr
    rcases (rMk J RR R _ _ w).mp hr with
      ⟨_, hw, u', _, v', _, a1, b1, a2, b2, a, b, hp, d1', d2', ha, hb, dw'⟩
    rcases oPj J ((opIf J u' v' _).mp hp) with ⟨rfl, rfl⟩
    rw [(hraddB d1'.1 d2'.1 a).mp ha, (hraddB d1'.2.1 d2'.2.1 b).mp hb] at dw'
    obtain ⟨w0, _, dw0⟩ := diff_ex (rdM J d₁.1 d2.1) (rdM J d₁.2.1 d2.2.1)
    have e₁ := (diff_eq d1' d₁).mp rfl; have e₂ := (diff_eq d2' d2).mp rfl
    have hwe : w = w0 := (diff_eq dw' dw0).mpr (by
      rw [radd4 d1'.1 d2'.1 d₁.2.1 d2.2.1, e₁, e₂, ← radd4 d₁.1 d2.1 d1'.2.1 d2'.2.1])
    exact ⟨hw, hwe ▸ dw0⟩
  have haddF : Fn E addR RR R := fnMk J _
    (fun pr hpr => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (mCp J R R pr).mp hpr
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      obtain ⟨w, hw, dw⟩ := diff_ex (rdM J d₁.1 d2.1) (rdM J d₁.2.1 d2.2.1)
      exact ⟨w, hw, u, hu, v, hv, p1, q1, p2, q2, _, _, opIs J u v, d₁, d2, (hraddB d₁.1 d2.1
        _).mpr rfl, (hraddB d₁.2.1 d2.2.1 _).mpr rfl, dw⟩)
    (fun pr w₁ w2 hpr hw₁ hw2 r1 r2 => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (mCp J R R pr).mp hpr
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      have g₁ := ((addR_iff hu hv d₁ d2).mp ⟨_, opIs J u v, (rMk J RR R _ _ w₁).mpr ⟨hpr, hw₁,
        r1⟩⟩).2
      have g₂ := ((addR_iff hu hv d₁ d2).mp ⟨_, opIs J u v, (rMk J RR R _ _ w2).mpr ⟨hpr, hw2,
        r2⟩⟩).2
      exact (diff_eq g₁ g₂).mpr rfl)
  let mulR := mR J RR R (R := fun pr w => ∃ u : V, E u R ∧ ∃ v : V, E v R ∧ ∃ p1 q1 p2 q2 pp qq pq
    qp p q : V, OP E u v pr ∧ IsDiff p1 q1 u ∧ IsDiff p2 q2 v ∧ BH E rmulG p1 p2 pp ∧ BH E rmulG q1
    q2 qq ∧ BH E rmulG p1 q2 pq ∧ BH E rmulG q1 p2 qp ∧ BH E raddG pp qq p ∧ BH E raddG pq qp q ∧
    IsDiff p q w) (fBX (fc R) (fBX (fc R) (fX (fX (fX (fX (fX (fX (fX (fX (fX (fX (fA (fOp z11 z10
    (fv 12)) (fA (fS3 hDiffDef z9 z8 z11) (fA (fS3 hDiffDef z7 z6 z10) (fA (fBo (fc rmulG) z9 z7
    z5) (fA (fBo (fc rmulG) z8 z6 z4) (fA (fBo (fc rmulG) z9 z6 z3) (fA (fBo (fc rmulG) z8 z7 z2)
    (fA (fBo (fc raddG) z5 z4 z1) (fA (fBo (fc raddG) z3 z2 z0) (fS3 hDiffDef z1 z0 (fv
    13)))))))))))))))))))))))
  have mul_wd_l : ∀ {a1 b1 p1 q1 p q}, E a1 RP → E b1 RP → E p1 RP → E q1 RP → E p RP → E q RP →
    radd J a1 q1 = radd J p1 b1 → radd J (radd J (rmul J a1 p) (rmul J b1 q)) (radd J (rmul J p1 q)
    (rmul J q1 p)) = radd J (radd J (rmul J p1 p) (rmul J q1 q)) (radd J (rmul J a1 q) (rmul J b1
    p)) := by
    intro a1 b1 p1 q1 p q ha1 hb1 hp₁ hq1 hp hq he
    have h1 : rmul J (radd J a1 q1) p = rmul J (radd J p1 b1) p := congrArg (fun z => rmul J z p) he
    have h2 : rmul J (radd J p1 b1) q = rmul J (radd J a1 q1) q := congrArg (fun z => rmul J z q)
      he.symm
    have dR : ∀ {x y z}, E x RP → E y RP → E z RP →
        rmul J (radd J x y) z = radd J (rmul J x z) (rmul J y z) := fun {x y z} hx hy hz => by
      rw [rmC J _ z, rmD J hz hx hy, rmC J z x, rmC J z y]
    rw [dR ha1 hq1 hp, dR hp₁ hb1 hp] at h1; rw [dR hp₁ hb1 hq, dR ha1 hq1 hq] at h2
    calc radd J (radd J (rmul J a1 p) (rmul J b1 q)) (radd J (rmul J p1 q) (rmul J q1 p))
        = radd J (radd J (rmul J a1 p) (rmul J q1 p)) (radd J (rmul J p1 q) (rmul J b1 q)) := by
          rw [rdC J (rmul J p1 q) (rmul J q1 p), radd4 (rmM J ha1 hp) (rmM J hb1 hq) (rmM J hq1 hp)
            (rmM J hp₁ hq), rdC J (rmul J b1 q) (rmul J p1 q)]
      _ = radd J (radd J (rmul J p1 p) (rmul J b1 p)) (radd J (rmul J a1 q) (rmul J q1 q)) := by
          rw [h1, h2]
      _ = radd J (radd J (rmul J p1 p) (rmul J q1 q)) (radd J (rmul J a1 q) (rmul J b1 p)) := by
          rw [rdC J (rmul J a1 q) (rmul J q1 q), radd4 (rmM J hp₁ hp) (rmM J hb1 hp) (rmM J hq1 hq)
            (rmM J ha1 hq), rdC J (rmul J b1 p) (rmul J a1 q)]
  have mulR_iff : ∀ {u v w p1 q1 p2 q2}, E u R → E v R → IsDiff p1 q1 u → IsDiff p2 q2 v → (BH E
    mulR u v w ↔ E w R ∧ IsDiff (radd J (rmul J p1 p2) (rmul J q1 q2)) (radd J (rmul J p1 q2) (rmul
    J q1 p2)) w) := by
    intro u v w p1 q1 p2 q2 hu hv d₁ d2; let P0 := radd J (rmul J p1 p2) (rmul J q1 q2)
    let Q0 := radd J (rmul J p1 q2) (rmul J q1 p2)
    have hP0 := rdM J (rmM J d₁.1 d2.1) (rmM J d₁.2.1 d2.2.1)
    have hQ0 := rdM J (rmM J d₁.1 d2.2.1) (rmM J d₁.2.1 d2.1)
    refine ⟨fun ⟨xy, hxy, hr⟩ => ?_, fun ⟨hw, dw⟩ => ⟨_, opIs J u v, (rMk J RR R _ _ w).mpr ⟨(opCp
      J).mpr ⟨hu, hv⟩, hw, u, hu, v, hv, p1, q1, p2, q2, _, _, _, _, P0, Q0, opIs J u v, d₁, d2,
      (hrmulB d₁.1 d2.1 _).mpr rfl, (hrmulB d₁.2.1 d2.2.1 _).mpr rfl, (hrmulB d₁.1 d2.2.1 _).mpr
      rfl, (hrmulB d₁.2.1 d2.1 _).mpr rfl, (hraddB (rmM J d₁.1 d2.1) (rmM J d₁.2.1 d2.2.1) _).mpr
      rfl, (hraddB (rmM J d₁.1 d2.2.1) (rmM J d₁.2.1 d2.1) _).mpr rfl, dw⟩⟩⟩
    rw [(opIf J u v xy).mp hxy] at hr
    rcases (rMk J RR R _ _ w).mp hr with
      ⟨_, hw, u', _, v', _, a1, b1, a2, b2, pp, qq, pq, qp, p, q, hp, d1', d2', hpp, hqq, hpq, hqp,
        hpa, hqa, dw'⟩
    rcases oPj J ((opIf J u' v' _).mp hp) with ⟨rfl, rfl⟩
    rw [(hrmulB d1'.1 d2'.1 pp).mp hpp, (hrmulB d1'.2.1 d2'.2.1 qq).mp hqq] at hpa
    rw [(hrmulB d1'.1 d2'.2.1 pq).mp hpq, (hrmulB d1'.2.1 d2'.1 qp).mp hqp] at hqa
    rw [(hraddB (rmM J d1'.1 d2'.1) (rmM J d1'.2.1 d2'.2.1) p).mp hpa, (hraddB (rmM J d1'.1
      d2'.2.1) (rmM J d1'.2.1 d2'.1) q).mp hqa] at dw'
    obtain ⟨w₁, _, dw1⟩ := diff_ex (rdM J (rmM J d₁.1 d2'.1) (rmM J d₁.2.1 d2'.2.1)) (rdM J (rmM J
      d₁.1 d2'.2.1) (rmM J d₁.2.1 d2'.1))
    obtain ⟨w0, _, dw0⟩ := diff_ex hP0 hQ0
    have e1 : w = w₁ := (diff_eq dw' dw1).mpr (mul_wd_l d1'.1 d1'.2.1 d₁.1 d₁.2.1 d2'.1 d2'.2.1
      ((diff_eq d1' d₁).mp rfl))
    have e2 : w₁ = w0 := (diff_eq dw1 dw0).mpr (by
      have := mul_wd_l d2'.1 d2'.2.1 d2.1 d2.2.1 d₁.1 d₁.2.1 ((diff_eq d2' d2).mp rfl)
      simp only [rmC J a2, rmC J b2, rmC J p2, rmC J q2] at this
      rwa [rdC J (rmul J q1 p2) (rmul J p1 q2), rdC J (rmul J q1 a2) (rmul J p1 b2)] at this)
    exact ⟨hw, (e1.trans e2) ▸ dw0⟩
  have hmulF : Fn E mulR RR R := fnMk J _
    (fun pr hpr => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (mCp J R R pr).mp hpr
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      obtain ⟨w, hw, dw⟩ := diff_ex (rdM J (rmM J d₁.1 d2.1) (rmM J d₁.2.1 d2.2.1)) (rdM J (rmM J
        d₁.1 d2.2.1) (rmM J d₁.2.1 d2.1))
      have hb := (mulR_iff hu hv d₁ d2).mpr ⟨hw, dw⟩
      rcases hb with ⟨xy, hxy, hr⟩; rw [(opIf J u v xy).mp hxy] at hr
      exact ⟨w, hw, ((rMk J RR R _ _ w).mp hr).2.2⟩)
    (fun pr w₁ w2 hpr hw₁ hw2 r1 r2 => by
      obtain ⟨u, v, hu, hv, rfl⟩ := (mCp J R R pr).mp hpr
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      have g₁ := ((mulR_iff hu hv d₁ d2).mp ⟨_, opIs J u v, (rMk J RR R _ _ w₁).mpr ⟨hpr, hw₁,
        r1⟩⟩).2
      have g₂ := ((mulR_iff hu hv d₁ d2).mp ⟨_, opIs J u v, (rMk J RR R _ _ w2).mpr ⟨hpr, hw2,
        r2⟩⟩).2
      exact (diff_eq g₁ g₂).mpr rfl)
  let ltR := mR J R R (R := fun u v => ∃ p1 q1 p2 q2 s₁ s₂ : V, IsDiff p1 q1 u ∧ IsDiff p2 q2 v ∧
    BH E raddG p1 q2 s₁ ∧ BH E raddG p2 q1 s₂ ∧ Sub E s₁ s₂ ∧ s₁ ≠ s₂) (fX (fX (fX (fX (fX (fX (fA
    (fS3 hDiffDef z5 z4 z6) (fA (fS3 hDiffDef z3 z2 z7) (fA (fBo (fc raddG) z5 z2 z1) (fA (fBo (fc
    raddG) z3 z4 z0) (fA (fo_isSub z1 z0) (fNe z1 z0))))))))))))
  have ltR_iff : ∀ {u v p1 q1 p2 q2}, E u R → E v R → IsDiff p1 q1 u → IsDiff p2 q2 v → (RH E ltR u
    v ↔ RpL E (radd J p1 q2) (radd J p2 q1)) := by
    intro u v p1 q1 p2 q2 hu hv d₁ d2
    refine (rMk J R R _ u v).trans ⟨fun ⟨_, _, a1, b1, a2, b2, s₁, s₂, d1', d2', hs₁, hs₂, hsub,
      hne⟩ => ?_, fun ⟨hsub, hne⟩ => ⟨hu, hv, p1, q1, p2, q2, _, _, d₁, d2, (hraddB d₁.1 d2.2.1
      _).mpr rfl, (hraddB d2.1 d₁.2.1 _).mpr rfl, hsub, hne⟩⟩
    rw [(hraddB d1'.1 d2'.2.1 s₁).mp hs₁, (hraddB d2'.1 d1'.2.1 s₂).mp hs₂] at hsub hne
    have e₁ := (diff_eq d1' d₁).mp rfl; have e₂ := (diff_eq d2' d2).mp rfl
    have hlt' := rdL J (rdM J d1'.1 d2'.2.1) (rdM J d2'.1 d1'.2.1) (rdM J d₁.2.1 d2.1) ⟨hsub, hne⟩
    have l1 : radd J (radd J q1 p2) (radd J a1 b2) = radd J (radd J b1 a2) (radd J p1 q2) := by
      rw [radd4 d₁.2.1 d2.1 d1'.1 d2'.2.1, rdC J q1 a1, e₁, ← e₂, radd4 d₁.1 d1'.2.1 d2'.1 d2.2.1,
        rdC J (radd J p1 a2) (radd J b1 q2), radd4 d1'.2.1 d2.2.1 d₁.1 d2'.1, rdC J q2 a2, radd4
        d1'.2.1 d₁.1 d2'.1 d2.2.1]
    have l2 : radd J (radd J q1 p2) (radd J a2 b1) = radd J (radd J b1 a2) (radd J p2 q1) := by
      rw [rdC J a2 b1, rdC J (radd J q1 p2) _, rdC J q1 p2]
    rw [l1, l2] at hlt'
    rcases rpos_trich J (rdM J d₁.1 d2.2.1) (rdM J d2.1 d₁.2.1) with h | he | h
    · exact h
    · rw [he] at hlt'; exact exF (hlt'.2 rfl)
    · have bad := rdL J (rdM J d2.1 d₁.2.1) (rdM J d₁.1 d2.2.1) (rdM J d1'.2.1 d2'.1) h
      exact exF ((rpos_lt_trans' J hlt' bad).2 rfl)
  have pos_iff : ∀ {u}, E u R → (RH E ltR zR u ↔ ∃ x, E x RP ∧ u = pTag x) := fun {u} hu => by
    have h1 := r1M J; have d0 : IsDiff (rone J) (rone J) zR := ⟨h1, h1, .inl ⟨rfl, rfl⟩⟩
    rcases (mem_R u).mp hu with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [ltR_iff hzR hzR d0 d0]
      exact ⟨fun h => exF (h.2 rfl), fun ⟨_, _, h⟩ => exF (zero_ne_one J (oPj J h).1)⟩
    · have dx : IsDiff (radd J (rone J) x) (rone J) (pTag x) := ⟨rdM J h1 hx, h1, .inr (.inl ⟨x,
        hx, opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
      rw [ltR_iff hzR (hpR hx) d0 dx, rdA J h1 hx h1, rdC J x (rone J), ← rdA J h1 h1 hx]
      exact ⟨fun _ => ⟨x, hx, rfl⟩, fun _ => ltRd J (rdM J h1 h1) hx⟩
    · have dx : IsDiff (rone J) (radd J (rone J) x) (nTag x) := ⟨h1, rdM J h1 hx, .inr (.inr ⟨x,
        hx, opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
      rw [ltR_iff hzR (hnR hx) d0 dx, ← rdA J h1 h1 hx]
      exact ⟨fun h => exF ((rpos_lt_trans' J (ltRd J (rdM J h1 h1) hx) h).2 rfl), fun ⟨_, _, h⟩ =>
        exF (h12 (oPj J h).1.symm)⟩
  have pTag_lt : ∀ {x y}, E x RP → E y RP → (RH E ltR (pTag x) (pTag y) ↔ RpL E x y) := by
    intro x y hx hy; have h1 := r1M J
    have dx : IsDiff (radd J (rone J) x) (rone J) (pTag x) := ⟨rdM J h1 hx, h1, .inr (.inl ⟨x, hx,
      opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
    have dy : IsDiff (radd J (rone J) y) (rone J) (pTag y) := ⟨rdM J h1 hy, h1, .inr (.inl ⟨y, hy,
      opIs J _ y, (hraddB h1 hy _).mpr rfl⟩)⟩
    rw [ltR_iff (hpR hx) (hpR hy) dx dy, rdA J h1 hx h1, rdC J x (rone J), ← rdA J h1 h1 hx, rdA J
      h1 hy h1, rdC J y (rone J), ← rdA J h1 h1 hy]
    refine ⟨fun h => ?_, rdL J hx hy (rdM J h1 h1)⟩
    rcases rpos_trich J hx hy with hl | rfl | hl
    · exact hl
    · exact exF (h.2 rfl)
    · exact exF ((rpos_lt_trans' J h (rdL J hy hx (rdM J h1 h1) hl)).2 rfl)
  have nTag_lt : ∀ {x y}, E x RP → E y RP → (RH E ltR (nTag x) (nTag y) ↔ RpL E y x) := by
    intro x y hx hy; have h1 := r1M J
    have dx : IsDiff (rone J) (radd J (rone J) x) (nTag x) := ⟨h1, rdM J h1 hx, .inr (.inr ⟨x, hx,
      opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
    have dy : IsDiff (rone J) (radd J (rone J) y) (nTag y) := ⟨h1, rdM J h1 hy, .inr (.inr ⟨y, hy,
      opIs J _ y, (hraddB h1 hy _).mpr rfl⟩)⟩
    rw [ltR_iff (hnR hx) (hnR hy) dx dy, ← rdA J h1 h1 hy, ← rdA J h1 h1 hx]
    refine ⟨fun h => ?_, rdL J hy hx (rdM J h1 h1)⟩
    rcases rpos_trich J hy hx with hl | rfl | hl
    · exact hl
    · exact exF (h.2 rfl)
    · exact exF ((rpos_lt_trans' J h (rdL J hx hy (rdM J h1 h1) hl)).2 rfl)
  have neg_lt_z : ∀ {x}, E x RP → RH E ltR (nTag x) zR := fun {x} hx => by
    have h1 := r1M J; have d0 : IsDiff (rone J) (rone J) zR := ⟨h1, h1, .inl ⟨rfl, rfl⟩⟩
    have dx : IsDiff (rone J) (radd J (rone J) x) (nTag x) := ⟨h1, rdM J h1 hx, .inr (.inr ⟨x, hx,
      opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
    rw [ltR_iff (hnR hx) hzR dx d0, ← rdA J h1 h1 hx]; exact ltRd J (rdM J h1 h1) hx
  have hltTr : ∀ u v w, E u R → E v R → E w R → RH E ltR u v → RH E ltR v w → RH E ltR u w := by
    intro u v w hu hv hw h1 h2
    obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
    obtain ⟨p₃, q3, d3⟩ := diff_of_R hw
    have l1 := (ltR_iff hu hv d₁ d2).mp h1; have l2 := (ltR_iff hv hw d2 d3).mp h2
    rw [ltR_iff hu hw d₁ d3]
    have s1 := rdL J (rdM J d₁.1 d2.2.1) (rdM J d2.1 d₁.2.1) (rdM J d2.1 d3.2.1) l1
    rw [rdC J (radd J p2 q3) (radd J p2 q1)] at s1
    have s2 := rpos_lt_trans' J s1 (rdL J (rdM J d2.1 d3.2.1) (rdM J d3.1 d2.2.1) (rdM J d2.1
      d₁.2.1) l2)
    have e1 : radd J (radd J p2 q3) (radd J p1 q2) = radd J (radd J p2 q2) (radd J p1 q3) := by
      rw [radd4 d2.1 d3.2.1 d₁.1 d2.2.1, rdC J q3 q2, ← radd4 d2.1 d2.2.1 d₁.1 d3.2.1]
    have e2 : radd J (radd J p2 q1) (radd J p₃ q2) = radd J (radd J p2 q2) (radd J p₃ q1) := by
      rw [radd4 d2.1 d₁.2.1 d3.1 d2.2.1, rdC J q1 q2, ← radd4 d2.1 d2.2.1 d3.1 d₁.2.1]
    rw [e1, e2] at s2
    rcases rpos_trich J (rdM J d₁.1 d3.2.1) (rdM J d3.1 d₁.2.1) with h | he | h
    · exact h
    · rw [he] at s2; exact exF (s2.2 rfl)
    · exact exF ((rpos_lt_trans' J s2 (rdL J (rdM J d3.1 d₁.2.1) (rdM J d₁.1 d3.2.1) (rdM J d2.1
        d2.2.1) h)).2 rfl)
  have hField : COF E R addR mulR ltR := by
    refine ⟨⟨RR, isCartesianProd_cprod J R R, haddF, hmulF, fun p hp => by
        obtain ⟨u, v, hu, hv, rfl, _⟩ := (mMk J R R _ p).mp hp
        exact (opCp J).mpr ⟨hu, hv⟩⟩,
      fun u v w hu hv h => ?_, fun u v w uv vw s hu hv hw huv hvw hs => ?_,
      fun u v w hu hv h => ?_, fun u v w uv vw s hu hv hw huv hvw hs => ?_,
      fun u v w vw uv uw s hu hv hw hvw huv huw hs => ?_,
      fun u hu h => ?_, hltTr, fun u v hu hv => ?_,
      fun u v w wu wv hu hv hw hlt hwu hwv => ?_,
      ⟨zR, oR, hzR, hpR (r1M J), fun h => zero_ne_one J (oPj J h).1, fun u hu => ?_, fun u hu =>
        ?_, fun u hu => ?_, fun u hu hne => ?_, fun u v uv hu hv hpu hpv huv => ?_⟩,
      fun s hs hne hbdd => ?_⟩
    · -- add_comm
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      rcases (addR_iff hu hv d₁ d2).mp h with ⟨hw, dw⟩
      rw [rdC J p1 p2, rdC J q1 q2] at dw; exact (addR_iff hv hu d2 d₁).mpr ⟨hw, dw⟩
    · -- add_assoc
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      obtain ⟨p₃, q3, d3⟩ := diff_of_R hw
      rcases (addR_iff hu hv d₁ d2).mp huv with ⟨huvR, duv⟩
      rcases (addR_iff hv hw d2 d3).mp hvw with ⟨hvwR, dvw⟩
      rcases (addR_iff huvR hw duv d3).mp hs with ⟨hsR, ds⟩
      rw [rdA J d₁.1 d2.1 d3.1, rdA J d₁.2.1 d2.2.1 d3.2.1] at ds
      exact (addR_iff hu hvwR d₁ dvw).mpr ⟨hsR, ds⟩
    · -- mul_comm
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      rcases (mulR_iff hu hv d₁ d2).mp h with ⟨hw, dw⟩
      rw [rmC J p1 p2, rmC J q1 q2, rmC J p1 q2, rmC J q1 p2, rdC J (rmul J q2 p1) (rmul J p2 q1)]
        at dw
      exact (mulR_iff hv hu d2 d₁).mpr ⟨hw, dw⟩
    · -- mul_assoc
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      obtain ⟨p₃, q3, d3⟩ := diff_of_R hw
      rcases (mulR_iff hu hv d₁ d2).mp huv with ⟨huvR, duv⟩
      rcases (mulR_iff hv hw d2 d3).mp hvw with ⟨hvwR, dvw⟩
      rcases (mulR_iff huvR hw duv d3).mp hs with ⟨hsR, ds⟩
      have dR : ∀ {x y z}, E x RP → E y RP → E z RP →
          rmul J (radd J x y) z = radd J (rmul J x z) (rmul J y z) := fun {x y z} hx hy hz => by
        rw [rmC J _ z, rmD J hz hx hy, rmC J z x, rmC J z y]
      have ep : radd J (rmul J (radd J (rmul J p1 p2) (rmul J q1 q2)) p₃) (rmul J (radd J (rmul J
        p1 q2) (rmul J q1 p2)) q3) = radd J (rmul J p1 (radd J (rmul J p2 p₃) (rmul J q2 q3)))
        (rmul J q1 (radd J (rmul J p2 q3) (rmul J q2 p₃))) := by
        rw [dR (rmM J d₁.1 d2.1) (rmM J d₁.2.1 d2.2.1) d3.1, dR (rmM J d₁.1 d2.2.1) (rmM J d₁.2.1
          d2.1) d3.2.1, rmD J d₁.1 (rmM J d2.1 d3.1) (rmM J d2.2.1 d3.2.1), rmD J d₁.2.1 (rmM J
          d2.1 d3.2.1) (rmM J d2.2.1 d3.1), rmA J, rmA J, rmA J, rmA J, radd4 (rmM J d₁.1 (rmM J
          d2.1 d3.1)) (rmM J d₁.2.1 (rmM J d2.2.1 d3.1)) (rmM J d₁.1 (rmM J d2.2.1 d3.2.1)) (rmM J
          d₁.2.1 (rmM J d2.1 d3.2.1)), rdC J (rmul J q1 (rmul J q2 p₃)) (rmul J q1 (rmul J p2 q3))]
      have eq' : radd J (rmul J (radd J (rmul J p1 p2) (rmul J q1 q2)) q3) (rmul J (radd J (rmul J
        p1 q2) (rmul J q1 p2)) p₃) = radd J (rmul J p1 (radd J (rmul J p2 q3) (rmul J q2 p₃)))
        (rmul J q1 (radd J (rmul J p2 p₃) (rmul J q2 q3))) := by
        rw [dR (rmM J d₁.1 d2.1) (rmM J d₁.2.1 d2.2.1) d3.2.1, dR (rmM J d₁.1 d2.2.1) (rmM J d₁.2.1
          d2.1) d3.1, rmD J d₁.1 (rmM J d2.1 d3.2.1) (rmM J d2.2.1 d3.1), rmD J d₁.2.1 (rmM J d2.1
          d3.1) (rmM J d2.2.1 d3.2.1), rmA J, rmA J, rmA J, rmA J, radd4 (rmM J d₁.1 (rmM J d2.1
          d3.2.1)) (rmM J d₁.2.1 (rmM J d2.2.1 d3.2.1)) (rmM J d₁.1 (rmM J d2.2.1 d3.1)) (rmM J
          d₁.2.1 (rmM J d2.1 d3.1)), rdC J (rmul J q1 (rmul J q2 q3)) (rmul J q1 (rmul J p2 p₃))]
      rw [ep, eq'] at ds; exact (mulR_iff hu hvwR d₁ dvw).mpr ⟨hsR, ds⟩
    · -- left_distrib
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      obtain ⟨p₃, q3, d3⟩ := diff_of_R hw
      rcases (addR_iff hv hw d2 d3).mp hvw with ⟨hvwR, dvw⟩
      rcases (mulR_iff hu hv d₁ d2).mp huv with ⟨huvR, duv⟩
      rcases (mulR_iff hu hw d₁ d3).mp huw with ⟨huwR, duw⟩
      rcases (addR_iff huvR huwR duv duw).mp hs with ⟨hsR, ds⟩
      rw [← radd4 (rmM J d₁.1 d2.1) (rmM J d₁.1 d3.1) (rmM J d₁.2.1 d2.2.1) (rmM J d₁.2.1 d3.2.1),
        ← radd4 (rmM J d₁.1 d2.2.1) (rmM J d₁.1 d3.2.1) (rmM J d₁.2.1 d2.1) (rmM J d₁.2.1 d3.1), ←
        rmD J d₁.1 d2.1 d3.1, ← rmD J d₁.2.1 d2.2.1 d3.2.1, ← rmD J d₁.1 d2.2.1 d3.2.1, ← rmD J
        d₁.2.1 d2.1 d3.1] at ds
      exact (mulR_iff hu hvwR d₁ dvw).mpr ⟨hsR, ds⟩
    · -- lt_irrefl
      obtain ⟨p, q, d⟩ := diff_of_R hu; exact ((ltR_iff hu hu d d).mp h).2 rfl
    · -- lt_trichotomy
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      rcases rpos_trich J (rdM J d₁.1 d2.2.1) (rdM J d2.1 d₁.2.1) with h | h | h
      · exact .inl ((ltR_iff hu hv d₁ d2).mpr h)
      · exact .inr (.inl ((diff_eq d₁ d2).mpr h))
      · exact .inr (.inr ((ltR_iff hv hu d2 d₁).mpr h))
    · -- add_lt_add_left
      obtain ⟨p1, q1, d₁⟩ := diff_of_R hu; obtain ⟨p2, q2, d2⟩ := diff_of_R hv
      obtain ⟨p₃, q3, d3⟩ := diff_of_R hw
      rcases (addR_iff hw hu d3 d₁).mp hwu with ⟨hwuR, dwu⟩
      rcases (addR_iff hw hv d3 d2).mp hwv with ⟨hwvR, dwv⟩
      change RH E ltR _ _; rw [ltR_iff hwuR hwvR dwu dwv, radd4 d3.1 d₁.1 d3.2.1 d2.2.1, radd4 d3.1
        d2.1 d3.2.1 d₁.2.1]
      exact rdL J (rdM J d₁.1 d2.2.1) (rdM J d2.1 d₁.2.1) (rdM J d3.1 d3.2.1) ((ltR_iff hu hv d₁
        d2).mp hlt)
    · -- add_zero
      obtain ⟨p, q, d⟩ := diff_of_R hu; have h1 := r1M J
      have d0 : IsDiff (rone J) (rone J) zR := ⟨h1, h1, .inl ⟨rfl, rfl⟩⟩
      obtain ⟨w, _, dw⟩ := diff_ex (rdM J d.1 h1) (rdM J d.2.1 h1)
      have hwe : u = w := (diff_eq d dw).mpr (by
        rw [← rdA J d.1 d.2.1 h1, rdC J (radd J p q) (rone J), ← rdA J h1 d.1 d.2.1, rdC J (rone J)
          p])
      exact (addR_iff hu hzR d d0).mpr ⟨hu, hwe.symm ▸ dw⟩
    · -- add_neg
      obtain ⟨p, q, d⟩ := diff_of_R hu; obtain ⟨nu, hnu, dnu⟩ := diff_ex d.2.1 d.1
      exact ⟨nu, hnu, (addR_iff hu hnu d dnu).mpr ⟨hzR, rdM J d.1 d.2.1, rdM J d.2.1 d.1, .inl ⟨rdC
        J p q, rfl⟩⟩⟩
    · -- mul_one
      have h1 := r1M J
      have d1 : IsDiff (radd J (rone J) (rone J)) (rone J) oR := ⟨rdM J h1 h1, h1, .inr (.inl ⟨rone
        J, h1, opIs J _ _, (hraddB h1 h1 _).mpr rfl⟩)⟩
      obtain ⟨p, q, d⟩ := diff_of_R hu
      obtain ⟨w, _, dw⟩ := diff_ex (rdM J (rmM J d.1 d1.1) (rmM J d.2.1 h1)) (rdM J (rmM J d.1 h1)
        (rmM J d.2.1 d1.1))
      have hwe : w = u := (diff_eq dw d).mpr (by
        rw [rmD J d.1 h1 h1, rmD J d.2.1 h1 h1, rm1 J d.1, rm1 J d.2.1, rdA J (rdM J d.1 d.1) d.2.1
          d.2.1, rdA J d.1 d.1 (rdM J d.2.1 d.2.1)])
      exact (mulR_iff hu (hpR h1) d d1).mpr ⟨hu, hwe ▸ dw⟩
    · -- mul_inv
      have h1 := r1M J
      have hm_pos : ∀ {x y}, E x RP → E y RP →
          BH E mulR (pTag x) (pTag y) (pTag (rmul J x y)) := fun {x y} hx hy => by
        have dx : IsDiff (radd J (rone J) x) (rone J) (pTag x) := ⟨rdM J h1 hx, h1, .inr (.inl ⟨x,
          hx, opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
        have dy : IsDiff (radd J (rone J) y) (rone J) (pTag y) := ⟨rdM J h1 hy, h1, .inr (.inl ⟨y,
          hy, opIs J _ y, (hraddB h1 hy _).mpr rfl⟩)⟩
        have dR1 : rmul J (radd J (rone J) x) (radd J (rone J) y) = radd J (radd J (rone J) y)
          (radd J x (rmul J x y)) := by
          rw [rmC J _ (radd J (rone J) y), rmD J (rdM J h1 hy) h1 hx, rm1 J (rdM J h1 hy), rmC J _
            x, rmD J hx h1 hy, rm1 J hx]
        refine (mulR_iff (hpR hx) (hpR hy) dx dy).mpr ⟨hpR (rmM J hx hy), rdM J (rmM J dx.1 dy.1)
          (rmM J h1 h1), rdM J (rmM J dx.1 h1) (rmM J h1 dy.1), .inr (.inl ⟨rmul J x y, rmM J hx
          hy, opIs J _ _, (hraddB (rdM J (rmM J dx.1 h1) (rmM J h1 dy.1)) (rmM J hx hy) _).mpr
          ?_⟩)⟩
        rw [dR1, rm1 J h1, rm1 J dx.1, rmC J (rone J) _, rm1 J dy.1, radd4 h1 hy hx (rmM J hx hy),
          rdA J (rdM J h1 hx) (rdM J hy (rmM J hx hy)) h1, rdC J (radd J y (rmul J x y)) (rone J),
          ← rdA J h1 hy (rmM J hx hy), ← rdA J (rdM J h1 hx) (rdM J h1 hy) (rmM J hx hy)]
      have hm_neg : ∀ {x y}, E x RP → E y RP →
          BH E mulR (nTag x) (nTag y) (pTag (rmul J x y)) := fun {x y} hx hy => by
        have dx : IsDiff (rone J) (radd J (rone J) x) (nTag x) := ⟨h1, rdM J h1 hx, .inr (.inr ⟨x,
          hx, opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
        have dy : IsDiff (rone J) (radd J (rone J) y) (nTag y) := ⟨h1, rdM J h1 hy, .inr (.inr ⟨y,
          hy, opIs J _ y, (hraddB h1 hy _).mpr rfl⟩)⟩
        have dx' : IsDiff (radd J (rone J) x) (rone J) (pTag x) := ⟨rdM J h1 hx, h1, .inr (.inl ⟨x,
          hx, opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
        have dy' : IsDiff (radd J (rone J) y) (rone J) (pTag y) := ⟨rdM J h1 hy, h1, .inr (.inl ⟨y,
          hy, opIs J _ y, (hraddB h1 hy _).mpr rfl⟩)⟩
        rcases (mulR_iff (hpR hx) (hpR hy) dx' dy').mp (hm_pos hx hy) with ⟨hR, dw⟩
        rw [rdC J (rmul J (radd J (rone J) x) (radd J (rone J) y)) _, rdC J (rmul J (radd J (rone J)
          x) (rone J)) _] at dw
        exact (mulR_iff (hnR hx) (hnR hy) dx dy).mpr ⟨hR, dw⟩
      rcases (mem_R u).mp hu with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact exF (hne rfl)
      · obtain ⟨ix, hix, he⟩ := rpI J hx
        exact ⟨pTag ix, hpR hix, by have s := hm_pos hx hix; rwa [he] at s⟩
      · obtain ⟨ix, hix, he⟩ := rpI J hx
        exact ⟨nTag ix, hnR hix, by have s := hm_neg hx hix; rwa [he] at s⟩
    · -- mul_pos
      have h1 := r1M J
      rcases (pos_iff hu).mp hpu with ⟨x, hx, rfl⟩
      rcases (pos_iff hv).mp hpv with ⟨y, hy, rfl⟩
      have dx : IsDiff (radd J (rone J) x) (rone J) (pTag x) := ⟨rdM J h1 hx, h1, .inr (.inl ⟨x,
        hx, opIs J _ x, (hraddB h1 hx _).mpr rfl⟩)⟩
      have dy : IsDiff (radd J (rone J) y) (rone J) (pTag y) := ⟨rdM J h1 hy, h1, .inr (.inl ⟨y,
        hy, opIs J _ y, (hraddB h1 hy _).mpr rfl⟩)⟩
      rcases (mulR_iff hu hv dx dy).mp huv with ⟨_, duv⟩
      have hm := rmM J hx hy
      have dxy : IsDiff (radd J (rone J) (rmul J x y)) (rone J) (pTag (rmul J x y)) := ⟨rdM J h1
        hm, h1, .inr (.inl ⟨_, hm, opIs J _ _, (hraddB h1 hm _).mpr rfl⟩)⟩
      have dR1 : rmul J (radd J (rone J) x) (radd J (rone J) y) = radd J (radd J (rone J) y) (radd
        J x (rmul J x y)) := by
        rw [rmC J _ (radd J (rone J) y), rmD J dy.1 h1 hx, rm1 J dy.1, rmC J _ x, rmD J hx h1 hy,
          rm1 J hx]
      have hue : uv = pTag (rmul J x y) := (diff_eq duv dxy).mpr (by
        rw [dR1, rm1 J h1, rm1 J dx.1, rmC J (rone J) _, rm1 J dy.1, rdA J (rdM J (rdM J h1 hy)
          (rdM J hx hm)) h1 h1, radd4 h1 hy hx hm, radd4 (rdM J h1 hx) (rdM J hy hm) h1 h1, rdC J
          (radd J y (rmul J x y)) (rone J), ← rdA J h1 hy hm, radd4 (rdM J h1 hx) h1 (rdM J h1 hy)
          hm, rdC J (radd J (radd J (rone J) x) (radd J (rone J) y)) (radd J (rone J) (rmul J x
          y))])
      exact hue ▸ (pos_iff (hpR hm)).mpr ⟨rmul J x y, hm, rfl⟩
    · -- Dedekind completeness!
      rcases hne with ⟨u0, hu₀⟩
      rcases hbdd with ⟨b₀, hb₀, hub0⟩
      have le_of_sub : ∀ {x y}, E x RP → E y RP → Sub E x y →
          pTag x = pTag y ∨ RH E ltR (pTag x) (pTag y) := fun {x y} hx hy h => by
        by_cases he : x = y
        · exact .inl (congrArg pTag he)
        · exact .inr ((pTag_lt hx hy).mpr ⟨h, he⟩)
      have sub_of_le : ∀ {x y}, E x RP → E y RP → (pTag x = pTag y ∨ RH E ltR (pTag x) (pTag y)) →
        Sub E x y := fun hx hy h => h.elim (fun he => (oPj J he).2 ▸ fun _ hp => hp) (fun hl =>
        ((pTag_lt hx hy).mp hl).1)
      have neg_lt_pos : ∀ {x y}, E x RP → E y RP → RH E ltR (nTag x) (pTag y) := fun {x y} hx hy =>
        hltTr _ zR _ (hnR hx) hzR (hpR hy) (neg_lt_z hx) ((pos_iff (hpR hy)).mpr ⟨y, hy, rfl⟩)
      by_cases hpos : ∃ x : V, E x RP ∧ E (pTag x) s
      · rcases hpos with ⟨x0, hx₀, hx0s⟩
        obtain ⟨bx, hbx, rfl⟩ : ∃ bx, E bx RP ∧ b₀ = pTag bx := by
          rcases hub0 _ hx0s with rfl | hlt
          · exact ⟨x0, hx₀, rfl⟩
          · exact (pos_iff hb₀).mp (hltTr _ _ _ hzR (hpR hx₀) hb₀ ((pos_iff (hpR hx₀)).mpr ⟨x0,
              hx₀, rfl⟩) hlt)
        let SP := sS J RP (P := fun x => ∃ u : V, OP E (one J) x u ∧ E u s) (fX (fA (fOp (fc (one
          J)) z1 z0) (fM z0 (fc s))))
        have mem_SP : ∀ x, E x SP ↔ E x RP ∧ E (pTag x) s := fun x => (mSp J RP _ x).trans
          (and_congr_right fun _ =>
            ⟨fun ⟨u, hu, hus⟩ => (by have e := (opIf J _ x u).mp hu; dsimp only [pTag, nTag]; rwa [←
              e]),
              fun hus => ⟨_, opIs J _ x, hus⟩⟩)
        have ⟨hsp, hsp_ub, hsp_lub⟩ := rpL J (fun x hx => ((mem_SP x).mp hx).1) ⟨x0, (mem_SP
          x0).mpr ⟨hx₀, hx0s⟩⟩ hbx (fun x hx => sub_of_le ((mem_SP x).mp hx).1 hbx (hub0 _ ((mem_SP
          x).mp hx).2))
        refine ⟨pTag (sU J SP), hpR hsp, fun u hus => ?_, fun c hc huc => ?_⟩
        · rcases (mem_R u).mp (hs u hus) with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
          · exact .inr ((pos_iff (hpR hsp)).mpr ⟨_, hsp, rfl⟩)
          · exact le_of_sub hx hsp (hsp_ub x ((mem_SP x).mpr ⟨hx, hus⟩))
          · exact .inr (neg_lt_pos hx hsp)
        · obtain ⟨cx, hcx, rfl⟩ : ∃ cx, E cx RP ∧ c = pTag cx := by
            rcases huc _ hx0s with rfl | hlt
            · exact ⟨x0, hx₀, rfl⟩
            · exact (pos_iff hc).mp (hltTr _ _ _ hzR (hpR hx₀) hc ((pos_iff (hpR hx₀)).mpr ⟨x0,
                hx₀, rfl⟩) hlt)
          exact le_of_sub hsp hcx (hsp_lub cx fun x hx => sub_of_le ((mem_SP x).mp hx).1 hcx (huc _
            ((mem_SP x).mp hx).2))
      · by_cases hzS : E zR s
        · refine ⟨zR, hzR, fun u hus => ?_, fun c _ huc => huc zR hzS⟩
          rcases (mem_R u).mp (hs u hus) with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
          · exact .inl rfl
          · exact exF (hpos ⟨x, hx, hus⟩)
          · exact .inr (neg_lt_z hx)
        · -- Every element of `s` is `nTag x` for `x in RP`!
          have hall_neg : ∀ u, E u s → ∃ x, E x RP ∧ u = nTag x := fun u hus => by
            rcases (mem_R u).mp (hs u hus) with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
            · exact exF (hzS hus)
            · exact exF (hpos ⟨x, hx, hus⟩)
            · exact ⟨x, hx, rfl⟩
          obtain ⟨y0, hy0, rfl⟩ := hall_neg u0 hu₀
          let LB := sS J RP (P := fun y => ∀ x u : V, E x RP → OP E (two J) x u → E u s → Sub E y
            x) (fU (fU (fI (fM z1 (fc RP)) (fI (fOp (fc (two J)) z1 z0) (fI (fM z0 (fc s))
            (fo_isSub z2 z1))))))
          have mem_LB : ∀ y, E y LB ↔ E y RP ∧ ∀ x, E x RP → E (nTag x) s → Sub E y x := fun y =>
            (mSp J RP _ y).trans (and_congr_right fun _ => ⟨fun h x hx hxs => h x _ hx (opIs J _ x)
            hxs,
                fun h x u hx hu hus => h x hx (by
                    have e := (opIf J _ x u).mp hu; dsimp only [pTag, nTag]; rwa [← e])⟩)
          by_cases hlb : ∃ y : V, E y LB
          · have ⟨hm, hm_ub, hm_lub⟩ := rpL J (fun y hy => ((mem_LB y).mp hy).1) hlb hy0 (fun y hy
            => ((mem_LB y).mp hy).2 y0 hy0 hu₀)
            let m := sU J LB
            have hm_in : ∀ x, E x RP → E (nTag x) s → Sub E m x := fun x hx hxs => hm_lub x fun y
              hy => ((mem_LB y).mp hy).2 x hx hxs
            refine ⟨nTag m, hnR hm, fun u hus => ?_, fun c hc huc => ?_⟩
            · obtain ⟨x, hx, rfl⟩ := hall_neg u hus
              by_cases he : m = x
              · exact .inl (congrArg nTag he.symm)
              · exact .inr ((nTag_lt hx hm).mpr ⟨hm_in x hx hus, he⟩)
            · rcases (mem_R c).mp hc with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
              · exact .inr (neg_lt_z hm)
              · exact .inr (neg_lt_pos hm hy)
              · have hyL : E y LB := (mem_LB y).mpr ⟨hy, fun x hx hxs => (huc _ hxs).elim (fun he
                => (oPj J he).2 ▸ fun _ hp => hp) (fun hl => ((nTag_lt hx hy).mp hl).1)⟩
                have hsub := hm_ub y hyL; by_cases he : y = m
                · exact .inl (congrArg nTag he.symm)
                · exact .inr ((nTag_lt hm hy).mpr ⟨hsub, he⟩)
          · refine ⟨zR, hzR, fun u hus => ?_, fun c hc huc => ?_⟩
            · obtain ⟨x, hx, rfl⟩ := hall_neg u hus; exact .inr (neg_lt_z hx)
            · rcases (mem_R c).mp hc with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
              · exact .inl rfl
              · exact .inr ((pos_iff (hpR hy)).mpr ⟨y, hy, rfl⟩)
              · exact exF (hlb ⟨y, (mem_LB y).mpr ⟨hy, fun x hx hxs => (huc _ hxs).elim (fun he =>
                  (oPj J he).2 ▸ fun _ hp => hp) (fun hl => ((nTag_lt hx hy).mp hl).1)⟩⟩)
  exact ⟨pS J R, R, addR, mulR, ltR, hField, mPs J R⟩
end ConstructReals
end BasicZermelo

end MO426275Proof

/-- Main theorem (mo-426275): Both `AD_{omega_1}` and `AD_{P(R)}` are inconsistent with first-order
Zermelo set theory `Z` alone, without Replacement and without Choice. -/
theorem OMA.solution : type_of% @OMA.S_mo_426275.main :=
  ⟨fun _ _ hM _ hw1 => MO426275Proof.not_ad_of_firstUncountableOrdinal hM hw1,
   fun _ _ hM => ⟨MO426275Proof.exists_omegaOneWellOrder hM,
     fun _ _ hw1 => MO426275Proof.not_ad_of_omegaOneWellOrder hM hw1⟩,
   fun _ _ hM => ⟨MO426275Proof.exists_powerSetOfReals hM,
     fun _ hpr => MO426275Proof.not_ad_of_powerSetOfReals hM hpr⟩⟩
