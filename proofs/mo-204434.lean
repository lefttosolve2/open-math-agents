import OMAStatements.S_mo_204434
import Mathlib.Data.Countable.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Disproof of singleton non-discernability classes for finitely generated groups

We answer Question (a) of MathOverflow 204434 in the negative: no finitely generated group `B`
has a singleton non-discernability class.

The proof constructs a continuum-sized family of 11-generator groups `LambdaGroup S` indexed by
subsets `S : Set ℕ`, each satisfying `LambdaGroup S ≃* LambdaGroup S × LambdaGroup S`:
1. A permutation model of `BS(2, 3)` on Britton-reduced words and a ping-pong embedding of the
   rank-2 free group on `t` and `⁅a, t * a * t⁻¹⁆`.
2. An amalgamated-product permutation group `MeierK` realizing the Meier base relations
   `t * a ^ 2 * t⁻¹ = a ^ 3`, `s * b ^ 2 * s⁻¹ = b ^ 3`, `t = ⁅b, s * b * s⁻¹⁆`, and
   `s = ⁅a, t * a * t⁻¹⁆` with `s ≠ 1`.
3. A family of perfect 6-generator B. H. Neumann permutation groups `HGroup S` over odd Fermat
   lengths `2 ^ (4 * 2 ^ n) + 1`, distinguished via explicit commutator test words `testWord j`
   with `testWord j (hGen S) ≠ 1 ↔ j ∈ S`.
4. An 11-generator subgroup `LambdaGroup S` of `ℕ → WreathK (HGroup S)` isomorphic to its own
   direct square via the odd/even coordinate split and containing `HGroup S` injectively.
5. Given any finitely generated group `B`, `Fin 6 → B` is countable, so Cantor diagonalization
   picks `S : Set ℕ` outside its `testWord`-signature image; setting `A` to the universe-lifted
   `LambdaGroup S` and `C = A × B` yields `A × B ≃* A × C`, whereas any isomorphism `B ≃* C`
   would embed `HGroup S` into `B` and realize signature `S`.
-/

namespace Mo204434Proof

open scoped commutatorElement

universe u

/-! ## Section 1: Concrete permutation model of BS(2, 3) and its free subgroup of rank 2 -/

private abbrev BSLetter : Type := Bool × ℤ

private def bsLetterOk (p : BSLetter) : Prop :=
  if p.1 then 0 ≤ p.2 ∧ p.2 < 3 else 0 ≤ p.2 ∧ p.2 < 2

private def bsAdjOk (p q : BSLetter) : Prop :=
  ¬ (p.1 = true ∧ p.2 = 0 ∧ q.1 = false) ∧ ¬ (p.1 = false ∧ p.2 = 0 ∧ q.1 = true)

private def BSValid : List BSLetter → Prop
  | [] => True
  | [p] => bsLetterOk p
  | p :: q :: tl => bsLetterOk p ∧ bsAdjOk p q ∧ BSValid (q :: tl)

private lemma bsValid_tail {p : BSLetter} {tl : List BSLetter} (h : BSValid (p :: tl)) :
    BSValid tl := by
  cases tl with
  | nil => trivial
  | cons q rest => exact h.2.2

private lemma bsValid_head {p : BSLetter} {tl : List BSLetter} (h : BSValid (p :: tl)) :
    bsLetterOk p := by
  cases tl with
  | nil => exact h
  | cons q rest => exact h.1

private lemma bsValid_cons {p : BSLetter} {l : List BSLetter}
    (hp : bsLetterOk p) (hl : BSValid l)
    (hadj : ∀ q tl, l = q :: tl → bsAdjOk p q) : BSValid (p :: l) := by
  cases l with
  | nil => exact hp
  | cons q tl => exact ⟨hp, hadj q tl rfl, hl⟩

private abbrev BW : Type := ℤ × {l : List BSLetter // BSValid l}

private def actA : Equiv.Perm BW where
  toFun s := (s.1 + 1, s.2)
  invFun s := (s.1 - 1, s.2)
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp

private lemma actA_zpow (m : ℤ) (s : BW) : (actA ^ m) s = (s.1 + m, s.2) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
    exact Prod.ext (by dsimp [actA]; omega) rfl
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
    exact Prod.ext (by dsimp [actA]; omega) rfl

private lemma actA_pow (m : ℕ) (s : BW) : (actA ^ m) s = (s.1 + (m : ℤ), s.2) := by
  simpa using actA_zpow (m : ℤ) s

private def bsTFun (s : BW) : BW :=
  let q := s.1 / 2
  let r := s.1 % 2
  if r = 0 then
    match hs : s.2.1 with
    | [] => (3 * q, ⟨[(false, 0)], by simp [BSValid, bsLetterOk]⟩)
    | (true, r') :: tl => (3 * q + r', ⟨tl, bsValid_tail (hs ▸ s.2.2)⟩)
    | (false, r') :: tl =>
      (3 * q, ⟨(false, 0) :: (false, r') :: tl,
        ⟨by simp [bsLetterOk], by simp [bsAdjOk], hs ▸ s.2.2⟩⟩)
  else
    (3 * q, ⟨(false, 1) :: s.2.1, bsValid_cons (by simp [bsLetterOk]) s.2.2 (by
      intro p rest _
      simp [bsAdjOk])⟩)

private def bsTInvFun (s : BW) : BW :=
  let q := s.1 / 3
  let r := s.1 % 3
  if hr : r = 0 then
    match hs : s.2.1 with
    | [] => (2 * q, ⟨[(true, 0)], by simp [BSValid, bsLetterOk]⟩)
    | (false, r') :: tl => (2 * q + r', ⟨tl, bsValid_tail (hs ▸ s.2.2)⟩)
    | (true, r') :: tl =>
      (2 * q, ⟨(true, 0) :: (true, r') :: tl,
        ⟨by simp [bsLetterOk], by simp [bsAdjOk], hs ▸ s.2.2⟩⟩)
  else
    (2 * q, ⟨(true, r) :: s.2.1, bsValid_cons
      (by
        dsimp [bsLetterOk]
        exact ⟨Int.emod_nonneg s.1 (by omega), Int.emod_lt_of_pos s.1 (by omega)⟩)
      s.2.2 (by
        intro p rest _
        simp [bsAdjOk, hr])⟩)

private lemma bsT_left_inv (s : BW) : bsTInvFun (bsTFun s) = s := by
  rcases s with ⟨k, ⟨l, hl⟩⟩
  have h1 : (3 * (k / 2)) % 3 = 0 := by omega
  have h2 : 3 * (k / 2) / 3 = k / 2 := by omega
  by_cases hr : k % 2 = 0
  · cases l with
    | nil =>
      have hf : bsTFun (k, ⟨[], hl⟩) =
          (3 * (k / 2), ⟨[(false, 0)], by simp [BSValid, bsLetterOk]⟩) := by
        simp [bsTFun, hr]
      rw [hf]
      apply Prod.ext
      · simp [bsTInvFun, h1, h2]; omega
      · apply Subtype.ext; simp [bsTInvFun, h1]
    | cons p tl =>
      rcases p with ⟨b, r'⟩
      cases b
      · have hf : bsTFun (k, ⟨(false, r') :: tl, hl⟩) =
            (3 * (k / 2), ⟨(false, 0) :: (false, r') :: tl,
              ⟨by simp [bsLetterOk], by simp [bsAdjOk], hl⟩⟩) := by
          simp [bsTFun, hr]
        rw [hf]
        apply Prod.ext
        · simp [bsTInvFun, h1, h2]; omega
        · apply Subtype.ext; simp [bsTInvFun, h1]
      · have hp : 0 ≤ r' ∧ r' < 3 := by simpa [bsLetterOk] using bsValid_head hl
        have hf : bsTFun (k, ⟨(true, r') :: tl, hl⟩) =
            (3 * (k / 2) + r', ⟨tl, bsValid_tail hl⟩) := by
          simp [bsTFun, hr]
        rw [hf]
        have hmod : (3 * (k / 2) + r') % 3 = r' := by omega
        have hdiv : (3 * (k / 2) + r') / 3 = k / 2 := by omega
        by_cases hr' : r' = 0
        · subst hr'
          cases tl with
          | nil =>
            apply Prod.ext
            · simp [bsTInvFun, h1, h2]; omega
            · apply Subtype.ext; simp [bsTInvFun, h1]
          | cons q rest =>
            rcases q with ⟨qb, qv⟩
            cases qb
            · exact absurd ⟨rfl, rfl, rfl⟩ hl.2.1.1
            · apply Prod.ext
              · simp [bsTInvFun, h1, h2]; omega
              · apply Subtype.ext; simp [bsTInvFun, h1]
        · apply Prod.ext
          · simp [bsTInvFun, hmod, hr', hdiv]; omega
          · apply Subtype.ext; simp [bsTInvFun, hmod, hr']
  · have hf : bsTFun (k, ⟨l, hl⟩) =
        (3 * (k / 2), ⟨(false, 1) :: l,
          bsValid_cons (by simp [bsLetterOk]) hl (by intro _ _ _; simp [bsAdjOk])⟩) := by
      simp [bsTFun, hr]
    rw [hf]
    apply Prod.ext
    · simp [bsTInvFun, h1, h2]; omega
    · apply Subtype.ext; simp [bsTInvFun, h1]

private lemma bsT_right_inv (s : BW) : bsTFun (bsTInvFun s) = s := by
  rcases s with ⟨k, ⟨l, hl⟩⟩
  have h1 : (2 * (k / 3)) % 2 = 0 := by omega
  have h2 : 2 * (k / 3) / 2 = k / 3 := by omega
  by_cases hr : k % 3 = 0
  · cases l with
    | nil =>
      have hf : bsTInvFun (k, ⟨[], hl⟩) =
          (2 * (k / 3), ⟨[(true, 0)], by simp [BSValid, bsLetterOk]⟩) := by
        simp [bsTInvFun, hr]
      rw [hf]
      apply Prod.ext
      · simp [bsTFun, h1, h2]; omega
      · apply Subtype.ext; simp [bsTFun, h1]
    | cons p tl =>
      rcases p with ⟨b, r'⟩
      cases b
      · have hp : 0 ≤ r' ∧ r' < 2 := by simpa [bsLetterOk] using bsValid_head hl
        have hf : bsTInvFun (k, ⟨(false, r') :: tl, hl⟩) =
            (2 * (k / 3) + r', ⟨tl, bsValid_tail hl⟩) := by
          simp [bsTInvFun, hr]
        rw [hf]
        have hmod : (2 * (k / 3) + r') % 2 = r' := by omega
        have hdiv : (2 * (k / 3) + r') / 2 = k / 3 := by omega
        by_cases hr' : r' = 0
        · subst hr'
          cases tl with
          | nil =>
            apply Prod.ext
            · simp [bsTFun, h1, h2]; omega
            · apply Subtype.ext; simp [bsTFun, h1]
          | cons q rest =>
            rcases q with ⟨qb, qv⟩
            cases qb
            · apply Prod.ext
              · simp [bsTFun, h1, h2]; omega
              · apply Subtype.ext; simp [bsTFun, h1]
            · exact absurd ⟨rfl, rfl, rfl⟩ hl.2.1.2
        · have hr1 : r' = 1 := by omega
          subst hr1
          apply Prod.ext
          · simp [bsTFun, hmod, hdiv]; omega
          · apply Subtype.ext; simp [bsTFun, hmod]
      · have hf : bsTInvFun (k, ⟨(true, r') :: tl, hl⟩) =
            (2 * (k / 3), ⟨(true, 0) :: (true, r') :: tl,
              ⟨by simp [bsLetterOk], by simp [bsAdjOk], hl⟩⟩) := by
          simp [bsTInvFun, hr]
        rw [hf]
        apply Prod.ext
        · simp [bsTFun, h1, h2]; omega
        · apply Subtype.ext; simp [bsTFun, h1]
  · have hok : bsLetterOk (true, k % 3) := by
      dsimp [bsLetterOk]; exact ⟨Int.emod_nonneg k (by omega), Int.emod_lt_of_pos k (by omega)⟩
    have hf : bsTInvFun (k, ⟨l, hl⟩) =
        (2 * (k / 3), ⟨(true, k % 3) :: l,
          bsValid_cons hok hl (by intro _ _ _; simp [bsAdjOk, hr])⟩) := by
      simp [bsTInvFun, hr]
    rw [hf]
    apply Prod.ext
    · simp [bsTFun, h1, h2]; omega
    · apply Subtype.ext; simp [bsTFun, h1]

private def actT : Equiv.Perm BW where
  toFun := bsTFun
  invFun := bsTInvFun
  left_inv := bsT_left_inv
  right_inv := bsT_right_inv

private lemma bsTFun_add_two (k : ℤ) (l : {l : List BSLetter // BSValid l}) :
    bsTFun (k + 2, l) = ((bsTFun (k, l)).1 + 3, (bsTFun (k, l)).2) := by
  rcases l with ⟨l, hl⟩
  have hm : (k + 2) % 2 = k % 2 := by omega
  have hd : (k + 2) / 2 = k / 2 + 1 := by omega
  by_cases hr : k % 2 = 0
  · cases l with
    | nil => simp [bsTFun, hm, hd, hr]; omega
    | cons p tl =>
      rcases p with ⟨b, r'⟩
      cases b <;> (simp [bsTFun, hm, hd, hr]; omega)
  · simp [bsTFun, hm, hd, hr]; omega

private lemma bs_rel : actT * actA ^ 2 * actT⁻¹ = actA ^ 3 := by
  apply Equiv.ext
  intro s
  simp only [Equiv.Perm.mul_apply, actA_pow]
  set u := actT⁻¹ s
  have hu : s = actT u := by simp [u]
  change bsTFun (u.1 + 2, u.2) = (s.1 + 3, s.2)
  rw [bsTFun_add_two, hu]
  rfl

private def actC : Equiv.Perm BW := ⁅actA, actT * actA * actT⁻¹⁆

private def bw0 : BW := (0, ⟨[], trivial⟩)

private def bsPing : Bool → Bool → BW → Prop
  | false, true, s =>
    (∃ tl, s.2.1 = (false, 0) :: tl) ∨ (∃ h tl, s.2.1 = (false, 1) :: (false, h) :: tl)
  | false, false, s =>
    ∃ h tl, s.2.1 = (true, h) :: tl
  | true, true, s =>
    s.1 % 3 = 1 ∧ ∃ tl, s.2.1 = (false, 1) :: (true, 2) :: tl
  | true, false, s =>
    s.1 % 3 = 0 ∧ ∃ tl, s.2.1 = (false, 1) :: (true, 1) :: tl

private lemma bsPing_ne_bw0 (g e : Bool) {s : BW} (hs : bsPing g e s) : s ≠ bw0 := by
  intro heq
  subst heq
  cases g <;> cases e <;> simp [bsPing, bw0] at hs

private lemma bsTInv_safe {s : BW}
    (hs : s.2.1 = [] ∨ (∃ h tl, s.2.1 = (true, h) :: tl) ∨ s.1 % 3 ≠ 0 ∨ bsPing false true s) :
    ∀ h tl, (bsTInvFun s).2.1 = (true, h) :: tl → (bsTInvFun s).1 % 2 = 0 := by
  rcases s with ⟨k, ⟨l, hl⟩⟩
  by_cases hr : k % 3 = 0
  · rcases hs with hnil | ⟨h0, tl0, htr⟩ | hne | hpt
    · dsimp at hnil; subst hnil
      simp [bsTInvFun, hr]
    · dsimp at htr; subst htr
      simp [bsTInvFun, hr]
    · exact absurd hr hne
    · rcases hpt with ⟨tl0, hf0⟩ | ⟨h0, tl0, hf1⟩
      · dsimp at hf0; subst hf0
        simp [bsTInvFun, hr]
      · dsimp at hf1; subst hf1
        simp [bsTInvFun, hr]
  · simp [bsTInvFun, hr]

private lemma bsTFun_of_noPop {s : BW}
    (hs : ∀ h tl, s.2.1 = (true, h) :: tl → s.1 % 2 = 1) :
    (bsTFun s).1 % 3 = 0 ∧ ∃ r, (bsTFun s).2.1 = (false, r) :: s.2.1 := by
  rcases s with ⟨k, ⟨l, hl⟩⟩
  by_cases hr : k % 2 = 0
  · cases l with
    | nil =>
      refine ⟨?_, 0, ?_⟩ <;> simp [bsTFun, hr]
    | cons p tl =>
      rcases p with ⟨b, v⟩
      cases b
      · refine ⟨?_, 0, ?_⟩ <;> simp [bsTFun, hr]
      · have h1 := hs v tl rfl
        dsimp at h1
        omega
  · refine ⟨?_, 1, ?_⟩ <;> simp [bsTFun, hr]

private lemma actT_ping {s : BW}
    (hs : s = bw0 ∨ bsPing false true s ∨ bsPing true true s ∨ bsPing true false s) :
    bsPing false true (actT s) := by
  have hshape : s.2.1 = [] ∨ ∃ h tl, s.2.1 = (false, h) :: tl := by
    rcases hs with rfl | h1 | h2 | h3
    · exact Or.inl rfl
    · rcases h1 with ⟨tl, h⟩ | ⟨h, tl, h'⟩
      · exact Or.inr ⟨0, tl, h⟩
      · exact Or.inr ⟨1, (false, h) :: tl, h'⟩
    · rcases h2.2 with ⟨tl, h⟩; exact Or.inr ⟨1, (true, 2) :: tl, h⟩
    · rcases h3.2 with ⟨tl, h⟩; exact Or.inr ⟨1, (true, 1) :: tl, h⟩
  rcases s with ⟨k, ⟨l, hl⟩⟩
  change bsPing false true (bsTFun (k, ⟨l, hl⟩))
  by_cases hr : k % 2 = 0
  · rcases hshape with hnil | ⟨h, tl, hcons⟩
    · dsimp at hnil; subst hnil
      exact Or.inl ⟨[], by simp [bsTFun, hr]⟩
    · dsimp at hcons; subst hcons
      exact Or.inl ⟨(false, h) :: tl, by simp [bsTFun, hr]⟩
  · rcases hshape with hnil | ⟨h, tl, hcons⟩
    · exfalso
      dsimp at hnil
      rcases hs with heq | h1 | h2 | h3
      · have hk : k = 0 := congrArg Prod.fst heq; omega
      · rcases h1 with ⟨_, h⟩ | ⟨_, _, h⟩ <;> (dsimp at h; simp [hnil] at h)
      · rcases h2.2 with ⟨_, h⟩; dsimp at h; simp [hnil] at h
      · rcases h3.2 with ⟨_, h⟩; dsimp at h; simp [hnil] at h
    · dsimp at hcons; subst hcons
      exact Or.inr ⟨h, tl, by simp [bsTFun, hr]⟩

private lemma actTInv_ping {s : BW}
    (hs : s = bw0 ∨ bsPing false false s ∨ bsPing true true s ∨ bsPing true false s) :
    bsPing false false (actT⁻¹ s) := by
  change bsPing false false (bsTInvFun s)
  rcases s with ⟨k, ⟨l, hl⟩⟩
  by_cases hr : k % 3 = 0
  · rcases hs with heq | ⟨h, tl, htr⟩ | hcc | hCC
    · have hl0 : l = [] := by simpa [bw0] using congrArg (fun x : BW => x.2.1) heq
      subst hl0
      exact ⟨0, [], by simp [bsTInvFun, hr]⟩
    · dsimp at htr; subst htr
      exact ⟨0, (true, h) :: tl, by simp [bsTInvFun, hr]⟩
    · have hk := hcc.1; dsimp at hk; omega
    · rcases hCC.2 with ⟨tl, hcons⟩
      dsimp at hcons; subst hcons
      exact ⟨1, tl, by simp [bsTInvFun, hr]⟩
  · exact ⟨k % 3, l, by simp [bsTInvFun, hr]⟩

private lemma actC_eq (s : BW) :
    actC s = actA (actT (actA (actT⁻¹ (actA⁻¹ (actT (actA⁻¹ (actT⁻¹ s))))))) := by
  simp [actC, commutatorElement_def, mul_inv_rev, Equiv.Perm.mul_apply]

private lemma actCInv_eq (s : BW) :
    actC⁻¹ s = actT (actA (actT⁻¹ (actA (actT (actA⁻¹ (actT⁻¹ (actA⁻¹ s))))))) := by
  simp [actC, commutatorElement_def, mul_inv_rev, Equiv.Perm.mul_apply]

private lemma actC_ping {s : BW}
    (hs : s = bw0 ∨ bsPing false true s ∨ bsPing false false s ∨ bsPing true true s) :
    bsPing true true (actC s) := by
  rw [actC_eq]
  have hsafe : s.2.1 = [] ∨ (∃ h tl, s.2.1 = (true, h) :: tl) ∨
      s.1 % 3 ≠ 0 ∨ bsPing false true s := by
    rcases hs with rfl | h1 | h2 | h3
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (by have := h3.1; omega)))
  have h1 := bsTInv_safe hsafe
  set s1 := bsTInvFun s
  set s2 : BW := actA⁻¹ s1
  have h2 : ∀ h tl, s2.2.1 = (true, h) :: tl → s2.1 % 2 = 1 := by
    intro h tl htl
    have := h1 h tl htl
    dsimp [s2, actA]; omega
  obtain ⟨h3mod, r3, h3list⟩ := bsTFun_of_noPop h2
  set s3 := bsTFun s2
  set s4 : BW := actA⁻¹ s3
  have h4mod : s4.1 % 3 = 2 := by dsimp [s4, actA]; omega
  have h4ne : s4.1 % 3 ≠ 0 := by omega
  set s5 := bsTInvFun s4
  have h5fst : s5.1 = 2 * (s4.1 / 3) := by simp [s5, bsTInvFun, h4ne]
  have h5snd : s5.2.1 = (true, 2) :: s4.2.1 := by
    simp only [s5, bsTInvFun, h4ne, ↓reduceDIte]; rw [h4mod]
  set s6 : BW := actA s5
  have h6odd : s6.1 % 2 ≠ 0 := by dsimp [s6, actA]; omega
  set s7 := bsTFun s6
  have h7fst : s7.1 = 3 * (s6.1 / 2) := by simp [s7, bsTFun, h6odd]
  have h7snd : s7.2.1 = (false, 1) :: (true, 2) :: s4.2.1 := by
    have h6snd : s6.2.1 = (true, 2) :: s4.2.1 := h5snd
    simp only [s7, bsTFun, h6odd, ↓reduceIte, h6snd]
  change bsPing true true (actA s7)
  refine ⟨?_, s4.2.1, h7snd⟩
  dsimp [actA]; omega

private lemma actCInv_ping {s : BW}
    (hs : s = bw0 ∨ bsPing false true s ∨ bsPing false false s ∨ bsPing true false s) :
    bsPing true false (actC⁻¹ s) := by
  rw [actCInv_eq]
  set s1 : BW := actA⁻¹ s
  have hsafe : s1.2.1 = [] ∨ (∃ h tl, s1.2.1 = (true, h) :: tl) ∨
      s1.1 % 3 ≠ 0 ∨ bsPing false true s1 := by
    rcases hs with rfl | h1 | h2 | h3
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (by have := h3.1; dsimp [s1, actA]; omega)))
  have h2 := bsTInv_safe hsafe
  set s2 := bsTInvFun s1
  set s3 : BW := actA⁻¹ s2
  have h3 : ∀ h tl, s3.2.1 = (true, h) :: tl → s3.1 % 2 = 1 := by
    intro h tl htl
    have := h2 h tl htl
    dsimp [s3, actA]; omega
  obtain ⟨h4mod, r4, h4list⟩ := bsTFun_of_noPop h3
  set s4 := bsTFun s3
  set s5 : BW := actA s4
  have h5mod : s5.1 % 3 = 1 := by dsimp [s5, actA]; omega
  have h5ne : s5.1 % 3 ≠ 0 := by omega
  set s6 := bsTInvFun s5
  have h6fst : s6.1 = 2 * (s5.1 / 3) := by simp [s6, bsTInvFun, h5ne]
  have h6snd : s6.2.1 = (true, 1) :: s5.2.1 := by
    simp only [s6, bsTInvFun, h5ne, ↓reduceDIte]; rw [h5mod]
  set s7 : BW := actA s6
  have h7odd : s7.1 % 2 ≠ 0 := by dsimp [s7, actA]; omega
  change bsPing true false (bsTFun s7)
  refine ⟨?_, s5.2.1, ?_⟩
  · simp only [bsTFun, h7odd, ↓reduceIte]; omega
  · have h7snd : s7.2.1 = (true, 1) :: s5.2.1 := h6snd
    simp only [bsTFun, h7odd, ↓reduceIte, h7snd]

private def bsStep (g e : Bool) : Equiv.Perm BW :=
  cond e (if g then actC else actT) (if g then actC else actT)⁻¹

private lemma bsPing_word :
    ∀ (w : List (Bool × Bool)), FreeGroup.IsReduced w →
      ∀ p tl, w = p :: tl →
        bsPing p.1 p.2 ((w.map (fun q => bsStep q.1 q.2)).prod bw0)
  | [], _, _, _, h => nomatch h
  | [p], _, p', tl, h => by
    injection h with hp htl
    subst hp; subst htl
    rcases p with ⟨g, e⟩
    simp only [List.map, List.prod_cons, List.prod_nil, mul_one]
    cases g <;> cases e
    · exact actTInv_ping (Or.inl rfl)
    · exact actT_ping (Or.inl rfl)
    · exact actCInv_ping (Or.inl rfl)
    · exact actC_ping (Or.inl rfl)
  | p :: q :: rest, hred, p', tl, h => by
    injection h with hp htl
    subst hp; subst htl
    have hne : ¬ (p.1 = q.1 ∧ (!p.2) = q.2) := by
      rw [FreeGroup.isReduced_cons_cons] at hred
      intro hbad
      have heq : p.2 = q.2 := hred.1 hbad.1
      rw [← hbad.2] at heq
      cases hp : p.2 <;> simp [hp] at heq
    have htail : FreeGroup.IsReduced (q :: rest) :=
      (FreeGroup.isReduced_cons_cons.mp hred).2
    have ih := bsPing_word (q :: rest) htail q rest rfl
    set u := ((q :: rest).map (fun r => bsStep r.1 r.2)).prod bw0
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    change bsPing p.1 p.2 (bsStep p.1 p.2 u)
    rcases p with ⟨pg, pe⟩
    rcases q with ⟨qg, qe⟩
    cases pg <;> cases pe <;> cases qg <;> cases qe
    · exact actTInv_ping (Or.inr (Or.inl ih))
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact actTInv_ping (Or.inr (Or.inr (Or.inr ih)))
    · exact actTInv_ping (Or.inr (Or.inr (Or.inl ih)))
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact actT_ping (Or.inr (Or.inl ih))
    · exact actT_ping (Or.inr (Or.inr (Or.inr ih)))
    · exact actT_ping (Or.inr (Or.inr (Or.inl ih)))
    · exact actCInv_ping (Or.inr (Or.inr (Or.inl ih)))
    · exact actCInv_ping (Or.inr (Or.inl ih))
    · exact actCInv_ping (Or.inr (Or.inr (Or.inr ih)))
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact actC_ping (Or.inr (Or.inr (Or.inl ih)))
    · exact actC_ping (Or.inr (Or.inl ih))
    · exact absurd ⟨rfl, rfl⟩ hne
    · exact actC_ping (Or.inr (Or.inr (Or.inr ih)))

private def bsGen (b : Bool) : Equiv.Perm BW := if b then actC else actT

private def bsEmb1 : FreeGroup Bool →* Equiv.Perm BW := FreeGroup.lift bsGen

private lemma bsEmb1_injective : Function.Injective bsEmb1 := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have hprod : (x.toWord.map (fun q => bsStep q.1 q.2)).prod = bsEmb1 x := by
    conv_rhs => rw [← FreeGroup.mk_toWord (x := x)]
    simp [bsEmb1, FreeGroup.lift_mk, bsStep, bsGen]
  cases hw : x.toWord with
  | nil => exact FreeGroup.toWord_eq_nil_iff.mp hw
  | cons p tl =>
    have hp := bsPing_word x.toWord FreeGroup.isReduced_toWord p tl hw
    rw [hprod, hx, Equiv.Perm.one_apply] at hp
    exact absurd rfl (bsPing_ne_bw0 p.1 p.2 hp)

private def bsEmb2 : FreeGroup Bool →* Equiv.Perm BW :=
  FreeGroup.lift (fun b => if b then actT else actC)

private lemma bsEmb2_injective : Function.Injective bsEmb2 := by
  let notEquiv : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
  have hcomp : bsEmb2 = bsEmb1.comp (FreeGroup.freeGroupCongr notEquiv).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro b
    cases b <;> simp [bsEmb2, bsEmb1, bsGen, FreeGroup.freeGroupCongr, notEquiv]
  rw [hcomp]
  exact bsEmb1_injective.comp (FreeGroup.freeGroupCongr notEquiv).injective

/-! ## Section 2: Amalgamated product over F_2 giving Meier's base relations with s ≠ 1 -/

private noncomputable def cosetSet {G H : Type} [Group G] [Group H] (j : H →* G) (g : G) :
    Set G :=
  {x : G | ∃ u : H, x = j u * g}

private lemma cosetSet_nonempty {G H : Type} [Group G] [Group H] (j : H →* G) (g : G) :
    (cosetSet j g).Nonempty :=
  ⟨g, 1, by simp⟩

private lemma cosetSet_mul_left {G H : Type} [Group G] [Group H] (j : H →* G) (u : H) (g : G) :
    cosetSet j (j u * g) = cosetSet j g := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v * u, by simp [mul_assoc]⟩
  · rintro ⟨v, rfl⟩; exact ⟨v * u⁻¹, by simp [mul_assoc]⟩

private noncomputable def cosetSel {G H : Type} [Group G] [Group H] (j : H →* G) (g : G) : G :=
  open Classical in
  if (1 : G) ∈ cosetSet j g then 1 else (cosetSet_nonempty j g).choose

private lemma cosetSel_mul_left {G H : Type} [Group G] [Group H] (j : H →* G) (u : H) (g : G) :
    cosetSel j (j u * g) = cosetSel j g := by
  classical
  have hcs : cosetSet j (j u * g) = cosetSet j g := cosetSet_mul_left j u g
  have h1 : ((1 : G) ∈ cosetSet j (j u * g)) ↔ ((1 : G) ∈ cosetSet j g) := by rw [hcs]
  by_cases hm : (1 : G) ∈ cosetSet j g
  · simp [cosetSel, hm, h1.mpr hm]
  · have hm' : (1 : G) ∉ cosetSet j (j u * g) := fun c => hm (h1.mp c)
    simp only [cosetSel, hm, hm', ↓reduceIte]
    have hch : ∀ (s₁ s₂ : Set G) (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty),
        s₁ = s₂ → h₁.choose = h₂.choose := by
      intro s₁ s₂ h₁ h₂ heq; subst heq; rfl
    exact hch _ _ _ _ hcs

private lemma cosetSel_mem {G H : Type} [Group G] [Group H] (j : H →* G) (g : G) :
    ∃ u : H, g = j u * cosetSel j g := by
  classical
  by_cases hm : (1 : G) ∈ cosetSet j g
  · rcases hm with ⟨u, hu⟩
    have hm' : (1 : G) ∈ cosetSet j g := ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    simp only [cosetSel, hm', ↓reduceIte, mul_one, map_inv]
    apply mul_left_cancel (a := j u)
    rw [← hu, mul_inv_cancel]
  · have hspec : (cosetSet_nonempty j g).choose ∈ cosetSet j g :=
      (cosetSet_nonempty j g).choose_spec
    rcases hspec with ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    simp only [cosetSel, hm, ↓reduceIte, map_inv]
    rw [hu, ← mul_assoc, inv_mul_cancel, one_mul]

private noncomputable def cosetCoord {G H : Type} [Group G] [Group H] (j : H →* G) (g : G) : H :=
  (cosetSel_mem j g).choose

private lemma coset_decomp {G H : Type} [Group G] [Group H] (j : H →* G) (g : G) :
    g = j (cosetCoord j g) * cosetSel j g :=
  (cosetSel_mem j g).choose_spec

private lemma cosetSel_idem {G H : Type} [Group G] [Group H] (j : H →* G) (g : G) :
    cosetSel j (cosetSel j g) = cosetSel j g := by
  conv_rhs => rw [coset_decomp j g, cosetSel_mul_left]

private lemma cosetSel_j {G H : Type} [Group G] [Group H] (j : H →* G) (u : H) :
    cosetSel j (j u) = 1 := by
  classical
  have hm : (1 : G) ∈ cosetSet j (j u) := ⟨u⁻¹, by simp⟩
  simp [cosetSel, hm]

private lemma cosetCoord_mul_left {G H : Type} [Group G] [Group H]
    {j : H →* G} (hj : Function.Injective j) (u : H) (g : G) :
    cosetCoord j (j u * g) = u * cosetCoord j g := by
  have h1 := coset_decomp j (j u * g)
  rw [cosetSel_mul_left] at h1
  have h2 : j u * g = j (u * cosetCoord j g) * cosetSel j g := by
    rw [map_mul, mul_assoc, ← coset_decomp j g]
  exact hj (mul_right_cancel (h1.symm.trans h2))

private lemma cosetCoord_j {G H : Type} [Group G] [Group H]
    {j : H →* G} (hj : Function.Injective j) (u : H) :
    cosetCoord j (j u) = u := by
  simpa using (by
    have h1 := coset_decomp j (j u)
    rw [cosetSel_j, mul_one] at h1
    exact hj h1.symm)

private abbrev CosetRep {G H : Type} [Group G] [Group H] (j : H →* G) : Type :=
  {r : G // r ≠ 1 ∧ cosetSel j r = r}

private abbrev F2 : Type := FreeGroup Bool
private abbrev BSG : Type := Equiv.Perm BW
private abbrev Rep1 : Type := CosetRep bsEmb1
private abbrev Rep2 : Type := CosetRep bsEmb2

private def isLeftTok : Rep1 ⊕ Rep2 → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private def AltList : List (Rep1 ⊕ Rep2) → Prop
  | [] => True
  | [_] => True
  | x :: y :: tl => isLeftTok x ≠ isLeftTok y ∧ AltList (y :: tl)

private lemma altList_tail {x : Rep1 ⊕ Rep2} {tl : List (Rep1 ⊕ Rep2)}
    (h : AltList (x :: tl)) : AltList tl := by
  cases tl with
  | nil => trivial
  | cons y rest => exact h.2

private abbrev AmalgW : Type := F2 × {l : List (Rep1 ⊕ Rep2) // AltList l}

private noncomputable def pushLeft (x : BSG) (tl : List (Rep1 ⊕ Rep2))
    (htl : AltList tl) (hnot : ∀ r rest, tl = Sum.inl r :: rest → False) : AmalgW :=
  open Classical in
  if hs : cosetSel bsEmb1 x = 1 then
    (cosetCoord bsEmb1 x, ⟨tl, htl⟩)
  else
    let r : Rep1 := ⟨cosetSel bsEmb1 x, hs, cosetSel_idem bsEmb1 x⟩
    (cosetCoord bsEmb1 x, ⟨Sum.inl r :: tl, by
      cases tl with
      | nil => trivial
      | cons y rest =>
        refine ⟨?_, htl⟩
        cases y with
        | inl r' => exact absurd rfl (hnot r' rest)
        | inr _ => simp [isLeftTok]⟩)

private lemma pushLeft_mul_emb1 (u : F2) (x : BSG) (tl : List (Rep1 ⊕ Rep2))
    (htl : AltList tl) (hnot : ∀ r rest, tl = Sum.inl r :: rest → False) :
    pushLeft (bsEmb1 u * x) tl htl hnot =
      (u * (pushLeft x tl htl hnot).1, (pushLeft x tl htl hnot).2) := by
  classical
  have hsel := cosetSel_mul_left bsEmb1 u x
  have hcrd := cosetCoord_mul_left bsEmb1_injective u x
  by_cases hs : cosetSel bsEmb1 x = 1
  · simp [pushLeft, hsel, hcrd, hs]
  · simp [pushLeft, hsel, hcrd, hs]

private noncomputable def amalgLeftAct (g : BSG) (w : AmalgW) : AmalgW :=
  match hw : w.2.1 with
  | [] =>
    pushLeft (g * bsEmb1 w.1) [] trivial (by intro _ _ h; exact nomatch h)
  | Sum.inl r :: tl =>
    pushLeft (g * bsEmb1 w.1 * r.1) tl (altList_tail (hw ▸ w.2.2)) (by
      intro r' rest htl
      have hv : AltList (Sum.inl r :: tl) := hw ▸ w.2.2
      rw [htl] at hv
      exact hv.1 rfl)
  | Sum.inr r :: tl =>
    pushLeft (g * bsEmb1 w.1) (Sum.inr r :: tl) (hw ▸ w.2.2) (by
      intro _ _ h; exact nomatch h)

private lemma amalgLeftAct_one (w : AmalgW) : amalgLeftAct 1 w = w := by
  classical
  rcases w with ⟨u, ⟨l, hl⟩⟩
  cases l with
  | nil =>
    simp [amalgLeftAct, pushLeft, cosetSel_j, cosetCoord_j bsEmb1_injective]
  | cons x tl =>
    cases x with
    | inl r =>
      simp only [amalgLeftAct, one_mul]
      have hsel : cosetSel bsEmb1 (bsEmb1 u * r.1) = r.1 := by
        rw [cosetSel_mul_left, r.2.2]
      have hne : cosetSel bsEmb1 (bsEmb1 u * r.1) ≠ 1 := by rw [hsel]; exact r.2.1
      have hcrd : cosetCoord bsEmb1 (bsEmb1 u * r.1) = u := by
        have h1 := coset_decomp bsEmb1 (bsEmb1 u * r.1)
        rw [hsel] at h1
        exact bsEmb1_injective (mul_right_cancel h1.symm)
      simp only [pushLeft, hne, ↓reduceDIte, hcrd]
      ext <;> simp [hsel]
    | inr r =>
      simp [amalgLeftAct, pushLeft, cosetSel_j, cosetCoord_j bsEmb1_injective]

private lemma amalgLeftAct_pushLeft (g x : BSG) (tl : List (Rep1 ⊕ Rep2))
    (htl : AltList tl) (hnot : ∀ r rest, tl = Sum.inl r :: rest → False) :
    amalgLeftAct g (pushLeft x tl htl hnot) = pushLeft (g * x) tl htl hnot := by
  classical
  by_cases hs : cosetSel bsEmb1 x = 1
  · have hx : x = bsEmb1 (cosetCoord bsEmb1 x) := by
      have h := coset_decomp bsEmb1 x; rwa [hs, mul_one] at h
    simp only [pushLeft, hs, ↓reduceDIte]
    cases tl with
    | nil =>
      simp only [amalgLeftAct, pushLeft]
      rw [← hx]
    | cons y rest =>
      cases y with
      | inl r' => exact absurd rfl (hnot r' rest)
      | inr r' =>
        simp only [amalgLeftAct, pushLeft]
        rw [← hx]
  · have hpl : amalgLeftAct g (pushLeft x tl htl hnot) =
        pushLeft (g * bsEmb1 (cosetCoord bsEmb1 x) * cosetSel bsEmb1 x) tl htl hnot := by
      simp only [pushLeft, hs, ↓reduceDIte]; rfl
    have hx : g * bsEmb1 (cosetCoord bsEmb1 x) * cosetSel bsEmb1 x = g * x := by
      rw [mul_assoc, ← coset_decomp bsEmb1 x]
    rw [hpl, hx]

private lemma amalgLeftAct_mul (g₁ g₂ : BSG) (w : AmalgW) :
    amalgLeftAct (g₁ * g₂) w = amalgLeftAct g₁ (amalgLeftAct g₂ w) := by
  rcases w with ⟨u, ⟨l, hl⟩⟩
  cases l with
  | nil =>
    have h2 : amalgLeftAct g₂ (u, ⟨[], hl⟩) =
        pushLeft (g₂ * bsEmb1 u) [] hl (by intro _ _ h; exact nomatch h) := rfl
    have h12 : amalgLeftAct (g₁ * g₂) (u, ⟨[], hl⟩) =
        pushLeft ((g₁ * g₂) * bsEmb1 u) [] hl (by intro _ _ h; exact nomatch h) := rfl
    rw [h2, h12, amalgLeftAct_pushLeft, mul_assoc]
  | cons x tl =>
    cases x with
    | inl r =>
      have hno : ∀ r' rest, tl = Sum.inl r' :: rest → False := by
        intro r' rest htl; rw [htl] at hl; exact hl.1 rfl
      have h2 : amalgLeftAct g₂ (u, ⟨Sum.inl r :: tl, hl⟩) =
          pushLeft (g₂ * bsEmb1 u * r.1) tl (altList_tail hl) hno := rfl
      have h12 : amalgLeftAct (g₁ * g₂) (u, ⟨Sum.inl r :: tl, hl⟩) =
          pushLeft ((g₁ * g₂) * bsEmb1 u * r.1) tl (altList_tail hl) hno := rfl
      rw [h2, h12, amalgLeftAct_pushLeft]
      simp only [mul_assoc]
    | inr r =>
      have hno : ∀ r' rest, Sum.inr r :: tl = Sum.inl r' :: rest → False :=
        fun _ _ h => nomatch h
      have h2 : amalgLeftAct g₂ (u, ⟨Sum.inr r :: tl, hl⟩) =
          pushLeft (g₂ * bsEmb1 u) (Sum.inr r :: tl) hl hno := rfl
      have h12 : amalgLeftAct (g₁ * g₂) (u, ⟨Sum.inr r :: tl, hl⟩) =
          pushLeft ((g₁ * g₂) * bsEmb1 u) (Sum.inr r :: tl) hl hno := rfl
      rw [h2, h12, amalgLeftAct_pushLeft, mul_assoc]

private noncomputable def homLeft : BSG →* Equiv.Perm AmalgW where
  toFun g :=
    { toFun := amalgLeftAct g
      invFun := amalgLeftAct g⁻¹
      left_inv w := by rw [← amalgLeftAct_mul, inv_mul_cancel, amalgLeftAct_one]
      right_inv w := by rw [← amalgLeftAct_mul, mul_inv_cancel, amalgLeftAct_one] }
  map_one' := by ext w <;> simp [amalgLeftAct_one]
  map_mul' g₁ g₂ := by ext w <;> simp [amalgLeftAct_mul]

private lemma homLeft_emb1 (u : F2) (w : AmalgW) :
    homLeft (bsEmb1 u) w = (u * w.1, w.2) := by
  change amalgLeftAct (bsEmb1 u) w = (u * w.1, w.2)
  have h1 : w = amalgLeftAct 1 w := (amalgLeftAct_one w).symm
  rcases w with ⟨v, ⟨l, hl⟩⟩
  cases l with
  | nil =>
    have hu : amalgLeftAct (bsEmb1 u) (v, ⟨[], hl⟩) =
        pushLeft (bsEmb1 u * bsEmb1 v) [] hl (fun _ _ h => nomatch h) := rfl
    have h1 : pushLeft (1 * bsEmb1 v) [] hl (fun _ _ h => nomatch h) = (v, ⟨[], hl⟩) :=
      amalgLeftAct_one (v, ⟨[], hl⟩)
    rw [one_mul] at h1
    rw [hu, pushLeft_mul_emb1, h1]
  | cons x tl =>
    cases x with
    | inl r =>
      simp only [amalgLeftAct]
      have hassoc : bsEmb1 u * bsEmb1 v * r.1 = bsEmb1 u * (1 * bsEmb1 v * r.1) := by
        simp [mul_assoc]
      rw [hassoc, pushLeft_mul_emb1]
      have := amalgLeftAct_one (v, ⟨Sum.inl r :: tl, hl⟩)
      simp only [amalgLeftAct] at this
      rw [this]
    | inr r =>
      simp only [amalgLeftAct]
      rw [pushLeft_mul_emb1]
      have := amalgLeftAct_one (v, ⟨Sum.inr r :: tl, hl⟩)
      simp only [amalgLeftAct, one_mul] at this
      rw [this]

private noncomputable def pushRight (x : BSG) (tl : List (Rep1 ⊕ Rep2))
    (htl : AltList tl) (hnot : ∀ r rest, tl = Sum.inr r :: rest → False) : AmalgW :=
  open Classical in
  if hs : cosetSel bsEmb2 x = 1 then
    (cosetCoord bsEmb2 x, ⟨tl, htl⟩)
  else
    let r : Rep2 := ⟨cosetSel bsEmb2 x, hs, cosetSel_idem bsEmb2 x⟩
    (cosetCoord bsEmb2 x, ⟨Sum.inr r :: tl, by
      cases tl with
      | nil => trivial
      | cons y rest =>
        refine ⟨?_, htl⟩
        cases y with
        | inl _ => simp [isLeftTok]
        | inr r' => exact absurd rfl (hnot r' rest)⟩)

private lemma pushRight_mul_emb2 (u : F2) (x : BSG) (tl : List (Rep1 ⊕ Rep2))
    (htl : AltList tl) (hnot : ∀ r rest, tl = Sum.inr r :: rest → False) :
    pushRight (bsEmb2 u * x) tl htl hnot =
      (u * (pushRight x tl htl hnot).1, (pushRight x tl htl hnot).2) := by
  classical
  have hsel := cosetSel_mul_left bsEmb2 u x
  have hcrd := cosetCoord_mul_left bsEmb2_injective u x
  by_cases hs : cosetSel bsEmb2 x = 1
  · simp [pushRight, hsel, hcrd, hs]
  · simp [pushRight, hsel, hcrd, hs]

private noncomputable def amalgRightAct (g : BSG) (w : AmalgW) : AmalgW :=
  match hw : w.2.1 with
  | [] =>
    pushRight (g * bsEmb2 w.1) [] trivial (by intro _ _ h; exact nomatch h)
  | Sum.inl r :: tl =>
    pushRight (g * bsEmb2 w.1) (Sum.inl r :: tl) (hw ▸ w.2.2) (by
      intro _ _ h; exact nomatch h)
  | Sum.inr r :: tl =>
    pushRight (g * bsEmb2 w.1 * r.1) tl (altList_tail (hw ▸ w.2.2)) (by
      intro r' rest htl
      have hv : AltList (Sum.inr r :: tl) := hw ▸ w.2.2
      rw [htl] at hv
      exact hv.1 rfl)

private lemma amalgRightAct_one (w : AmalgW) : amalgRightAct 1 w = w := by
  classical
  rcases w with ⟨u, ⟨l, hl⟩⟩
  cases l with
  | nil =>
    simp [amalgRightAct, pushRight, cosetSel_j, cosetCoord_j bsEmb2_injective]
  | cons x tl =>
    cases x with
    | inl r =>
      simp [amalgRightAct, pushRight, cosetSel_j, cosetCoord_j bsEmb2_injective]
    | inr r =>
      simp only [amalgRightAct, one_mul]
      have hsel : cosetSel bsEmb2 (bsEmb2 u * r.1) = r.1 := by
        rw [cosetSel_mul_left, r.2.2]
      have hne : cosetSel bsEmb2 (bsEmb2 u * r.1) ≠ 1 := by rw [hsel]; exact r.2.1
      have hcrd : cosetCoord bsEmb2 (bsEmb2 u * r.1) = u := by
        have h1 := coset_decomp bsEmb2 (bsEmb2 u * r.1)
        rw [hsel] at h1
        exact bsEmb2_injective (mul_right_cancel h1.symm)
      simp only [pushRight, hne, ↓reduceDIte, hcrd]
      ext <;> simp [hsel]

private lemma amalgRightAct_pushRight (g x : BSG) (tl : List (Rep1 ⊕ Rep2))
    (htl : AltList tl) (hnot : ∀ r rest, tl = Sum.inr r :: rest → False) :
    amalgRightAct g (pushRight x tl htl hnot) = pushRight (g * x) tl htl hnot := by
  classical
  by_cases hs : cosetSel bsEmb2 x = 1
  · have hx : x = bsEmb2 (cosetCoord bsEmb2 x) := by
      have h := coset_decomp bsEmb2 x; rwa [hs, mul_one] at h
    simp only [pushRight, hs, ↓reduceDIte]
    cases tl with
    | nil =>
      simp only [amalgRightAct, pushRight]
      rw [← hx]
    | cons y rest =>
      cases y with
      | inl r' =>
        simp only [amalgRightAct, pushRight]
        rw [← hx]
      | inr r' => exact absurd rfl (hnot r' rest)
  · have hpr : amalgRightAct g (pushRight x tl htl hnot) =
        pushRight (g * bsEmb2 (cosetCoord bsEmb2 x) * cosetSel bsEmb2 x) tl htl hnot := by
      simp only [pushRight, hs, ↓reduceDIte]; rfl
    have hx : g * bsEmb2 (cosetCoord bsEmb2 x) * cosetSel bsEmb2 x = g * x := by
      rw [mul_assoc, ← coset_decomp bsEmb2 x]
    rw [hpr, hx]

private lemma amalgRightAct_mul (g₁ g₂ : BSG) (w : AmalgW) :
    amalgRightAct (g₁ * g₂) w = amalgRightAct g₁ (amalgRightAct g₂ w) := by
  rcases w with ⟨u, ⟨l, hl⟩⟩
  cases l with
  | nil =>
    have h2 : amalgRightAct g₂ (u, ⟨[], hl⟩) =
        pushRight (g₂ * bsEmb2 u) [] hl (fun _ _ h => nomatch h) := rfl
    have h12 : amalgRightAct (g₁ * g₂) (u, ⟨[], hl⟩) =
        pushRight ((g₁ * g₂) * bsEmb2 u) [] hl (fun _ _ h => nomatch h) := rfl
    rw [h2, h12, amalgRightAct_pushRight, mul_assoc]
  | cons x tl =>
    cases x with
    | inl r =>
      have hno : ∀ r' rest, Sum.inl r :: tl = Sum.inr r' :: rest → False :=
        fun _ _ h => nomatch h
      have h2 : amalgRightAct g₂ (u, ⟨Sum.inl r :: tl, hl⟩) =
          pushRight (g₂ * bsEmb2 u) (Sum.inl r :: tl) hl hno := rfl
      have h12 : amalgRightAct (g₁ * g₂) (u, ⟨Sum.inl r :: tl, hl⟩) =
          pushRight ((g₁ * g₂) * bsEmb2 u) (Sum.inl r :: tl) hl hno := rfl
      rw [h2, h12, amalgRightAct_pushRight, mul_assoc]
    | inr r =>
      have hno : ∀ r' rest, tl = Sum.inr r' :: rest → False := by
        intro r' rest htl; rw [htl] at hl; exact hl.1 rfl
      have h2 : amalgRightAct g₂ (u, ⟨Sum.inr r :: tl, hl⟩) =
          pushRight (g₂ * bsEmb2 u * r.1) tl (altList_tail hl) hno := rfl
      have h12 : amalgRightAct (g₁ * g₂) (u, ⟨Sum.inr r :: tl, hl⟩) =
          pushRight ((g₁ * g₂) * bsEmb2 u * r.1) tl (altList_tail hl) hno := rfl
      rw [h2, h12, amalgRightAct_pushRight]
      simp only [mul_assoc]

private noncomputable def homRight : BSG →* Equiv.Perm AmalgW where
  toFun g :=
    { toFun := amalgRightAct g
      invFun := amalgRightAct g⁻¹
      left_inv w := by rw [← amalgRightAct_mul, inv_mul_cancel, amalgRightAct_one]
      right_inv w := by rw [← amalgRightAct_mul, mul_inv_cancel, amalgRightAct_one] }
  map_one' := by ext w <;> simp [amalgRightAct_one]
  map_mul' g₁ g₂ := by ext w <;> simp [amalgRightAct_mul]

private lemma homRight_emb2 (u : F2) (w : AmalgW) :
    homRight (bsEmb2 u) w = (u * w.1, w.2) := by
  change amalgRightAct (bsEmb2 u) w = (u * w.1, w.2)
  rcases w with ⟨v, ⟨l, hl⟩⟩
  cases l with
  | nil =>
    have hu : amalgRightAct (bsEmb2 u) (v, ⟨[], hl⟩) =
        pushRight (bsEmb2 u * bsEmb2 v) [] hl (fun _ _ h => nomatch h) := rfl
    have h1 : pushRight (1 * bsEmb2 v) [] hl (fun _ _ h => nomatch h) = (v, ⟨[], hl⟩) :=
      amalgRightAct_one (v, ⟨[], hl⟩)
    rw [one_mul] at h1
    rw [hu, pushRight_mul_emb2, h1]
  | cons x tl =>
    cases x with
    | inl r =>
      simp only [amalgRightAct]
      rw [pushRight_mul_emb2]
      have := amalgRightAct_one (v, ⟨Sum.inl r :: tl, hl⟩)
      simp only [amalgRightAct, one_mul] at this
      rw [this]
    | inr r =>
      simp only [amalgRightAct]
      have hassoc : bsEmb2 u * bsEmb2 v * r.1 = bsEmb2 u * (1 * bsEmb2 v * r.1) := by
        simp [mul_assoc]
      rw [hassoc, pushRight_mul_emb2]
      have := amalgRightAct_one (v, ⟨Sum.inr r :: tl, hl⟩)
      simp only [amalgRightAct] at this
      rw [this]

private lemma homLeft_eq_homRight (u : F2) : homLeft (bsEmb1 u) = homRight (bsEmb2 u) := by
  apply Equiv.ext
  intro w
  rw [homLeft_emb1, homRight_emb2]

private abbrev MeierK : Type := Equiv.Perm AmalgW

private noncomputable def mA : MeierK := homLeft actA
private noncomputable def mT : MeierK := homLeft actT
private noncomputable def mB : MeierK := homRight actA
private noncomputable def mS : MeierK := homRight actT

private lemma mTA_rel : mT * mA ^ 2 * mT⁻¹ = mA ^ 3 := by
  dsimp [mT, mA]
  rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, bs_rel, map_pow]

private lemma mSB_rel : mS * mB ^ 2 * mS⁻¹ = mB ^ 3 := by
  dsimp [mS, mB]
  rw [← map_pow, ← map_inv, ← map_mul, ← map_mul, bs_rel, map_pow]

private lemma mT_comm : mT = ⁅mB, mS * mB * mS⁻¹⁆ := by
  have h1 : mT = homLeft (bsEmb1 (FreeGroup.of false)) := by simp [mT, bsEmb1, bsGen]
  have h2 : bsEmb2 (FreeGroup.of false) = actC := by simp [bsEmb2]
  rw [h1, homLeft_eq_homRight, h2]
  simp [actC, commutatorElement_def, mB, mS]

private lemma mS_comm : mS = ⁅mA, mT * mA * mT⁻¹⁆ := by
  have h1 : mS = homRight (bsEmb2 (FreeGroup.of true)) := by simp [mS, bsEmb2]
  have h2 : bsEmb1 (FreeGroup.of true) = actC := by simp [bsEmb1, bsGen]
  rw [h1, ← homLeft_eq_homRight, h2]
  simp [actC, commutatorElement_def, mA, mT]

private lemma mS_ne_one : mS ≠ 1 := by
  intro h
  have h1 : mS = homRight (bsEmb2 (FreeGroup.of true)) := by simp [mS, bsEmb2]
  rw [h1] at h
  have hw := congrArg (fun f : MeierK => (f (1, ⟨[], trivial⟩)).1) h
  rw [homRight_emb2, mul_one, Equiv.Perm.one_apply] at hw
  have hne : FreeGroup.of true ≠ (1 : F2) := by
    intro hc
    have := congrArg FreeGroup.toWord hc
    simp [FreeGroup.toWord_of] at this
  exact hne hw

private lemma mT_even_npow (k : ℕ) : mT * mA ^ (2 * k) * mT⁻¹ = mA ^ (3 * k) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    have h3 : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [h2, h3, pow_add, pow_add, ← ih, ← mTA_rel]
    group

private lemma mS_conj_comm_a (k : ℕ) :
    ⁅mA, mT * mA ^ (2 * k + 1) * mT⁻¹⁆ = mA ^ (3 * k) * mS * (mA ^ (3 * k))⁻¹ := by
  have hsplit : mT * mA ^ (2 * k + 1) * mT⁻¹ = mA ^ (3 * k) * (mT * mA * mT⁻¹) := by
    rw [pow_succ, ← mT_even_npow k]
    group
  rw [hsplit, mS_comm]
  have hca : mA * mA ^ (3 * k) = mA ^ (3 * k) * mA := by rw [← pow_succ, ← pow_succ']
  have hcai : mA * (mA ^ (3 * k))⁻¹ = (mA ^ (3 * k))⁻¹ * mA := by
    apply mul_left_cancel (a := mA ^ (3 * k))
    rw [← mul_assoc, ← hca, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, mul_inv_cancel,
      one_mul]
  simp only [commutatorElement_def, mul_inv_rev, inv_inv]
  calc
    mA * (mA ^ (3 * k) * (mT * mA * mT⁻¹)) * mA⁻¹ * (mT * mA⁻¹ * mT⁻¹ * (mA ^ (3 * k))⁻¹)
        = (mA * mA ^ (3 * k)) * (mT * mA * mT⁻¹) * mA⁻¹ * (mT * mA⁻¹ * mT⁻¹) *
            (mA ^ (3 * k))⁻¹ := by group
    _ = mA ^ (3 * k) * (mA * (mT * mA * mT⁻¹) * mA⁻¹ * (mT * mA⁻¹ * mT⁻¹)) *
            (mA ^ (3 * k))⁻¹ := by rw [hca]; group

/-! ## Section 3: Uncountable family of perfect 6-generator B. H. Neumann groups -/

private def a5 : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0
  invFun
    | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def b5 : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 | 4 => 4
  invFun
    | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 | 4 => 4
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma a5_eq_comm : a5 = ⁅b5⁻¹ * a5⁻¹ * b5, b5 * a5⁻¹⁆ := by
  apply Equiv.ext; intro x; fin_cases x <;> rfl

private lemma b5_eq_comm : b5 = ⁅a5⁻¹ * a5⁻¹ * b5, a5⁻¹ * b5⁻¹ * a5⁆ := by
  apply Equiv.ext; intro x; fin_cases x <;> rfl

private def inv01 : Equiv.Perm (Fin 5) := a5 * b5⁻¹ * a5⁻¹ * b5⁻¹

private lemma inv01_vals :
    inv01 0 = 1 ∧ inv01 1 = 0 ∧ inv01 2 = 3 ∧ inv01 3 = 2 ∧ inv01 4 = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def blockEmbed {α ι : Type} (dec : α → Option (ι × Fin 5)) (enc : ι × Fin 5 → α)
    (hde : ∀ i k, dec (enc (i, k)) = some (i, k))
    (hed : ∀ x i k, dec x = some (i, k) → enc (i, k) = x) :
    Equiv.Perm (Fin 5) →* Equiv.Perm α :=
  let act (σ : Equiv.Perm (Fin 5)) (x : α) : α :=
    match dec x with
    | none => x
    | some (i, k) => enc (i, σ k)
  have hcomp : ∀ (σ τ : Equiv.Perm (Fin 5)) (x : α), act σ (act τ x) = act (σ * τ) x := by
    intro σ τ x
    dsimp only [act]
    cases hx : dec x with
    | none => simp [hx]
    | some p =>
      rcases p with ⟨i, k⟩
      simp [hde]
  have hid : ∀ x : α, act 1 x = x := by
    intro x
    dsimp only [act]
    cases hx : dec x with
    | none => rfl
    | some p => exact hed x p.1 p.2 hx
  { toFun σ :=
      { toFun := act σ
        invFun := act σ⁻¹
        left_inv x := by rw [hcomp, inv_mul_cancel, hid]
        right_inv x := by rw [hcomp, mul_inv_cancel, hid] }
    map_one' := by apply Equiv.ext; exact hid
    map_mul' σ τ := by apply Equiv.ext; intro x; exact (hcomp σ τ x).symm }

private lemma blockEmbed_apply {α ι : Type} (dec : α → Option (ι × Fin 5)) (enc : ι × Fin 5 → α)
    (hde : ∀ i k, dec (enc (i, k)) = some (i, k))
    (hed : ∀ x i k, dec x = some (i, k) → enc (i, k) = x)
    (σ : Equiv.Perm (Fin 5)) (x : α) :
    blockEmbed dec enc hde hed σ x =
      match dec x with
      | none => x
      | some (i, k) => enc (i, σ k) := rfl

private def fermatHalf (n : ℕ) : ℕ := 2 ^ (4 * 2 ^ n - 1)
private def fermatLen (n : ℕ) : ℕ := 2 ^ (4 * 2 ^ n) + 1
private def fermatShift (n : ℕ) : ℕ := 2 ^ (4 * 2 ^ n) + 3

private lemma four_mul_two_pow_pos (n : ℕ) : 4 ≤ 4 * 2 ^ n := by
  have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  omega

private lemma fermatLen_eq (n : ℕ) : fermatLen n = 2 * fermatHalf n + 1 := by
  dsimp [fermatLen, fermatHalf]
  have h := four_mul_two_pow_pos n
  have hexp : 4 * 2 ^ n = (4 * 2 ^ n - 1) + 1 := by omega
  conv_lhs => rw [hexp, pow_succ']

private lemma fermatLen_ge (n : ℕ) : 17 ≤ fermatLen n := by
  dsimp [fermatLen]
  have h := four_mul_two_pow_pos n
  have hp : 2 ^ 4 ≤ 2 ^ (4 * 2 ^ n) := Nat.pow_le_pow_right (by omega) h
  omega

private lemma nat_sq_sub_one (b : ℕ) : b ^ 2 - 1 = (b - 1) * (b + 1) := by
  cases b with
  | zero => simp
  | succ m =>
    have hsq : (m + 1) ^ 2 = m * (m + 2) + 1 := by
      simp [pow_two, add_mul, mul_add]; omega
    rw [hsq]
    simp

private lemma add_one_dvd_pow_two_pow_sub_one (a : ℕ) :
    ∀ k : ℕ, 1 ≤ k → (a + 1) ∣ (a ^ (2 ^ k) - 1)
  | 0, hk => by omega
  | 1, _ => by
    simp only [pow_one, nat_sq_sub_one]
    exact ⟨a - 1, Nat.mul_comm _ _⟩
  | k + 2, _ => by
    have ih := add_one_dvd_pow_two_pow_sub_one a (k + 1) (by omega)
    have hsq : a ^ (2 ^ (k + 2)) = (a ^ (2 ^ (k + 1))) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [hsq, nat_sq_sub_one]
    exact dvd_mul_of_dvd_left ih _

private lemma fermatShift_mod_self (n : ℕ) : fermatShift n % fermatLen n = 2 := by
  have hge := fermatLen_ge n
  have heq : fermatShift n = fermatLen n * 1 + 2 := by dsimp [fermatShift, fermatLen]; omega
  rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma fermatShift_mod_of_lt {j n : ℕ} (hjn : j < n) :
    4 ≤ fermatShift j % fermatLen n ∧ fermatShift j % fermatLen n + 2 < fermatLen n := by
  have hpow : 4 * 2 ^ j + 4 ≤ 4 * 2 ^ n := by
    have h1 : 2 ^ (j + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hjn
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    rw [pow_succ] at h1
    omega
  have hle : 2 ^ (4 * 2 ^ j) * 16 ≤ 2 ^ (4 * 2 ^ n) := by
    calc
      2 ^ (4 * 2 ^ j) * 16 = 2 ^ (4 * 2 ^ j + 4) := by rw [pow_add]; rfl
      _ ≤ 2 ^ (4 * 2 ^ n) := Nat.pow_le_pow_right (by omega) hpow
  have hpos : 1 ≤ 2 ^ (4 * 2 ^ j) := Nat.one_le_pow _ 2 (by omega)
  have hlt : fermatShift j + 2 < fermatLen n := by dsimp [fermatShift, fermatLen]; omega
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨by dsimp [fermatShift]; omega, hlt⟩

private lemma fermatShift_mod_of_gt {j n : ℕ} (hnj : n < j) :
    fermatShift j % fermatLen n = 4 := by
  have hexp : 4 * 2 ^ j = (4 * 2 ^ n) * 2 ^ (j - n) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hnj)]
  have hdvd : fermatLen n ∣ (2 ^ (4 * 2 ^ j) - 1) := by
    rw [hexp, pow_mul]
    exact add_one_dvd_pow_two_pow_sub_one (2 ^ (4 * 2 ^ n)) (j - n) (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hpos : 1 ≤ 2 ^ (4 * 2 ^ j) := Nat.one_le_pow _ 2 (by omega)
  have hsh : fermatShift j = fermatLen n * q + 4 := by dsimp [fermatShift]; omega
  have hge := fermatLen_ge n
  rw [hsh, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private abbrev NCoord (n : ℕ) : Type := Fin (fermatLen n) × Fin 6

private def locDec (n : ℕ) (p : NCoord n) : Option (Unit × Fin 5) :=
  if p.1.1 = 0 ∧ p.2.1 = 0 then some ((), 0)
  else if p.1.1 = 1 ∧ p.2.1 = 0 then some ((), 1)
  else if p.1.1 = 3 ∧ p.2.1 = 0 then some ((), 2)
  else if p.1.1 = 0 ∧ p.2.1 = 4 then some ((), 3)
  else if p.1.1 = 0 ∧ p.2.1 = 5 then some ((), 4)
  else none

private def locEnc (n : ℕ) (q : Unit × Fin 5) : NCoord n :=
  have h := fermatLen_ge n
  match q.2 with
  | 0 => (⟨0, by omega⟩, 0)
  | 1 => (⟨1, by omega⟩, 0)
  | 2 => (⟨3, by omega⟩, 0)
  | 3 => (⟨0, by omega⟩, 4)
  | 4 => (⟨0, by omega⟩, 5)

private def locEmb (n : ℕ) : Equiv.Perm (Fin 5) →* Equiv.Perm (NCoord n) :=
  blockEmbed (locDec n) (locEnc n)
    (by intro i k; cases i; fin_cases k <;> rfl)
    (by
      intro x i k hx
      rcases x with ⟨⟨xi, hxi⟩, ⟨xc, hxc⟩⟩
      cases i
      dsimp only [locDec] at hx
      split_ifs at hx with h0 h1 h2 h3 h4 <;> (
        injection hx with hp; injection hp with _ hk
        subst hk; dsimp [locEnc]; ext <;> dsimp <;> omega))

private def matchADec (n : ℕ) (p : NCoord n) : Option (Fin (fermatHalf n) × Fin 5) :=
  let m := fermatHalf n
  if h : p.1.1 < 2 * m then
    if p.2.1 = 0 then
      if p.1.1 % 2 = 0 then some (⟨p.1.1 / 2, by omega⟩, 0)
      else some (⟨p.1.1 / 2, by omega⟩, 1)
    else if p.2.1 = 1 ∧ p.1.1 % 2 = 0 then some (⟨p.1.1 / 2, by omega⟩, 2)
    else if p.2.1 = 2 ∧ p.1.1 % 2 = 0 then some (⟨p.1.1 / 2, by omega⟩, 3)
    else if p.2.1 = 3 ∧ p.1.1 % 2 = 0 then some (⟨p.1.1 / 2, by omega⟩, 4)
    else none
  else none

private def matchAEnc (n : ℕ) (q : Fin (fermatHalf n) × Fin 5) : NCoord n :=
  have hL := fermatLen_eq n
  let t := q.1.1
  have ht := q.1.2
  match q.2 with
  | 0 => (⟨2 * t, by omega⟩, 0)
  | 1 => (⟨2 * t + 1, by omega⟩, 0)
  | 2 => (⟨2 * t, by omega⟩, 1)
  | 3 => (⟨2 * t, by omega⟩, 2)
  | 4 => (⟨2 * t, by omega⟩, 3)

private def matchAEmb (n : ℕ) : Equiv.Perm (Fin 5) →* Equiv.Perm (NCoord n) :=
  blockEmbed (matchADec n) (matchAEnc n)
    (by
      intro ⟨t, ht⟩ k
      fin_cases k <;> (
        dsimp [matchADec, matchAEnc]
        have hlt : 2 * t < 2 * fermatHalf n := by omega
        have hlt1 : 2 * t + 1 < 2 * fermatHalf n := by omega
        have he0 : (2 * t) % 2 = 0 := by omega
        have he1 : (2 * t + 1) % 2 = 1 := by omega
        have hd0 : 2 * t / 2 = t := by omega
        have hd1 : (2 * t + 1) / 2 = t := by omega
        simp [hlt, hlt1, he0, he1, hd0, hd1]))
    (by
      intro ⟨⟨xi, hxi⟩, ⟨xc, hxc⟩⟩ ⟨t, ht⟩ k hx
      dsimp only [matchADec] at hx
      split_ifs at hx with hlt hc0 he0 hc1 hc2 hc3 <;> (
        injection hx with hp
        injection hp with hi hk
        have hti : xi / 2 = t := congrArg Fin.val hi
        subst hk
        dsimp [matchAEnc]
        ext <;> dsimp <;> omega))

private def matchBDec (n : ℕ) (p : NCoord n) : Option (Fin (fermatHalf n) × Fin 5) :=
  have hL := fermatLen_eq n
  if h : 1 ≤ p.1.1 then
    let u := p.1.1 - 1
    have hu : u < 2 * fermatHalf n := by have := p.1.2; omega
    if p.2.1 = 0 then
      if u % 2 = 0 then some (⟨u / 2, by omega⟩, 0)
      else some (⟨u / 2, by omega⟩, 1)
    else if p.2.1 = 1 ∧ u % 2 = 0 then some (⟨u / 2, by omega⟩, 2)
    else if p.2.1 = 2 ∧ u % 2 = 0 then some (⟨u / 2, by omega⟩, 3)
    else if p.2.1 = 3 ∧ u % 2 = 0 then some (⟨u / 2, by omega⟩, 4)
    else none
  else none

private def matchBEnc (n : ℕ) (q : Fin (fermatHalf n) × Fin 5) : NCoord n :=
  have hL := fermatLen_eq n
  let t := q.1.1
  have ht := q.1.2
  match q.2 with
  | 0 => (⟨2 * t + 1, by omega⟩, 0)
  | 1 => (⟨2 * t + 2, by omega⟩, 0)
  | 2 => (⟨2 * t + 1, by omega⟩, 1)
  | 3 => (⟨2 * t + 1, by omega⟩, 2)
  | 4 => (⟨2 * t + 1, by omega⟩, 3)

private def matchBEmb (n : ℕ) : Equiv.Perm (Fin 5) →* Equiv.Perm (NCoord n) :=
  blockEmbed (matchBDec n) (matchBEnc n)
    (by
      intro ⟨t, ht⟩ k
      fin_cases k <;> (
        dsimp [matchBDec, matchBEnc]
        have he0 : (2 * t) % 2 = 0 := by omega
        have he1 : (2 * t + 1) % 2 = 1 := by omega
        have hd0 : 2 * t / 2 = t := by omega
        have hd1 : (2 * t + 1) / 2 = t := by omega
        simp [he0, he1, hd0, hd1]))
    (by
      intro ⟨⟨xi, hxi⟩, ⟨xc, hxc⟩⟩ ⟨t, ht⟩ k hx
      dsimp only [matchBDec] at hx
      split_ifs at hx with hge hc0 he0 hc1 hc2 hc3 <;> (
        injection hx with hp
        injection hp with hi hk
        have hti : (xi - 1) / 2 = t := congrArg Fin.val hi
        subst hk
        dsimp [matchBEnc]
        ext <;> dsimp <;> omega))

private def alphaPerm (n : ℕ) : Equiv.Perm (NCoord n) := locEmb n b5
private def betaPerm (n : ℕ) : Equiv.Perm (NCoord n) := matchAEmb n inv01 * matchBEmb n inv01

private def cyclePos (n : ℕ) (k : ℕ) : NCoord n :=
  have hL := fermatLen_eq n
  let m := fermatHalf n
  have hm : 1 ≤ m := by have := fermatLen_ge n; omega
  if k = 0 then (⟨0, by omega⟩, 0)
  else if hk : k ≤ m then (⟨2 * k - 1, by omega⟩, 0)
  else if hk2 : k < fermatLen n then (⟨2 * (fermatLen n - k), by omega⟩, 0)
  else (⟨0, by omega⟩, 0)

private lemma cyclePos_val (n k : ℕ) (hk : k < fermatLen n) :
    (cyclePos n k).1.1 =
      if k = 0 then 0
      else if k ≤ fermatHalf n then 2 * k - 1
      else 2 * (fermatLen n - k) := by
  by_cases h0 : k = 0
  · simp [cyclePos, h0]
  · by_cases h1 : k ≤ fermatHalf n
    · simp [cyclePos, h0, h1]
    · simp [cyclePos, h0, h1, hk]

private lemma cyclePos_inj (n : ℕ) {a b : ℕ} (ha : a < fermatLen n) (hb : b < fermatLen n)
    (h : cyclePos n a = cyclePos n b) : a = b := by
  have hv : (cyclePos n a).1.1 = (cyclePos n b).1.1 := congrArg (fun p => p.1.1) h
  rw [cyclePos_val n a ha, cyclePos_val n b hb] at hv
  have hL := fermatLen_eq n
  split_ifs at hv <;> omega

private lemma matchA_inv01_zero (n : ℕ) (i : Fin (fermatLen n)) :
    matchAEmb n inv01 (i, 0) =
      if h : i.1 < 2 * fermatHalf n then
        (⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by
          have hL := fermatLen_eq n
          by_cases he : i.1 % 2 = 0 <;> simp [he] <;> omega⟩, 0)
      else (i, 0) := by
  have hL := fermatLen_eq n
  simp only [matchAEmb, blockEmbed_apply, matchADec]
  by_cases h : i.1 < 2 * fermatHalf n
  · have hc0 : (0 : Fin 6).1 = 0 := rfl
    by_cases he : i.1 % 2 = 0
    · simp only [h, ↓reduceDIte, hc0, he, ↓reduceIte, inv01_vals.1, matchAEnc]
      refine Prod.ext (by ext; dsimp; omega) rfl
    · simp only [h, ↓reduceDIte, hc0, he, ↓reduceIte, inv01_vals.2.1, matchAEnc]
      refine Prod.ext (by ext; dsimp; omega) rfl
  · simp [h]

private lemma matchB_inv01_zero (n : ℕ) (i : Fin (fermatLen n)) :
    matchBEmb n inv01 (i, 0) =
      if h : 1 ≤ i.1 then
        (⟨if (i.1 - 1) % 2 = 0 then i.1 + 1 else i.1 - 1, by
          have hL := fermatLen_eq n
          have _ := i.2
          by_cases he : (i.1 - 1) % 2 = 0 <;> simp [he] <;> omega⟩, 0)
      else (i, 0) := by
  have hL := fermatLen_eq n
  simp only [matchBEmb, blockEmbed_apply, matchBDec]
  by_cases h : 1 ≤ i.1
  · have hc0 : (0 : Fin 6).1 = 0 := rfl
    by_cases he : (i.1 - 1) % 2 = 0
    · simp only [h, ↓reduceDIte, hc0, he, ↓reduceIte, inv01_vals.1, matchBEnc]
      refine Prod.ext (by ext; dsimp; omega) rfl
    · simp only [h, ↓reduceDIte, hc0, he, ↓reduceIte, inv01_vals.2.1, matchBEnc]
      refine Prod.ext (by ext; dsimp; omega) rfl
  · simp [h]

private lemma betaPerm_cyclePos (n : ℕ) {k : ℕ} (hk : k < fermatLen n) :
    betaPerm n (cyclePos n k) = cyclePos n ((k + 1) % fermatLen n) := by
  have hL := fermatLen_eq n
  have hm : 8 ≤ fermatHalf n := by have := fermatLen_ge n; omega
  rw [betaPerm, Equiv.Perm.mul_apply]
  by_cases hk0 : k = 0
  · subst hk0
    have hmod : 1 % fermatLen n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simp only [cyclePos, ↓reduceIte, one_ne_zero, show 1 ≤ fermatHalf n by omega, ↓reduceDIte]
    rw [matchB_inv01_zero]
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceDIte, matchA_inv01_zero,
      show 0 < 2 * fermatHalf n by omega, show 0 % 2 = 0 by omega, ↓reduceIte]
  · by_cases hkm : k < fermatHalf n
    · have hmod : (k + 1) % fermatLen n = k + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hkle : k ≤ fermatHalf n := by omega
      have hk1le : k + 1 ≤ fermatHalf n := by omega
      simp only [cyclePos, hk0, ↓reduceIte, hkle, ↓reduceDIte, Nat.succ_ne_zero, hk1le]
      have hge1 : 1 ≤ 2 * k - 1 := by omega
      have he1 : (2 * k - 1 - 1) % 2 = 0 := by omega
      have hlt2 : 2 * k - 1 + 1 < 2 * fermatHalf n := by omega
      have he2 : (2 * k - 1 + 1) % 2 = 0 := by omega
      rw [matchB_inv01_zero]
      simp only [hge1, ↓reduceDIte, he1, ↓reduceIte, matchA_inv01_zero, hlt2, he2]
      refine Prod.ext (by ext; dsimp; omega) rfl
    · by_cases hkeq : k = fermatHalf n
      · subst hkeq
        have hmod : (fermatHalf n + 1) % fermatLen n = fermatHalf n + 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hnle : ¬ (fermatHalf n + 1 ≤ fermatHalf n) := by omega
        have hltL : fermatHalf n + 1 < fermatLen n := by omega
        simp only [cyclePos, hk0, ↓reduceIte, le_refl, ↓reduceDIte, Nat.succ_ne_zero, hnle, hltL]
        have hge1 : 1 ≤ 2 * fermatHalf n - 1 := by omega
        have he1 : (2 * fermatHalf n - 1 - 1) % 2 = 0 := by omega
        have hnlt : ¬ (2 * fermatHalf n - 1 + 1 < 2 * fermatHalf n) := by omega
        rw [matchB_inv01_zero]
        simp only [hge1, ↓reduceDIte, he1, ↓reduceIte, matchA_inv01_zero, hnlt]
        refine Prod.ext (by ext; dsimp; omega) rfl
      · by_cases hklast : k + 1 = fermatLen n
        · have hmod : (k + 1) % fermatLen n = 0 := by rw [hklast, Nat.mod_self]
          rw [hmod]
          have hnle : ¬ (k ≤ fermatHalf n) := by omega
          simp only [cyclePos, hk0, ↓reduceIte, hnle, ↓reduceDIte, hk]
          have hval : 2 * (fermatLen n - k) = 2 := by omega
          rw [matchB_inv01_zero]
          simp only [hval, show 1 ≤ 2 by omega, ↓reduceDIte, show (2 - 1) % 2 ≠ 0 by omega,
            ↓reduceIte, matchA_inv01_zero, show 2 - 1 < 2 * fermatHalf n by omega]
        · have hlt1 : k + 1 < fermatLen n := by omega
          have hmod : (k + 1) % fermatLen n = k + 1 := Nat.mod_eq_of_lt hlt1
          rw [hmod]
          have hnle : ¬ (k ≤ fermatHalf n) := by omega
          have hnle1 : ¬ (k + 1 ≤ fermatHalf n) := by omega
          simp only [cyclePos, hk0, ↓reduceIte, hnle, ↓reduceDIte, hk, Nat.succ_ne_zero, hnle1,
            hlt1]
          have hge1 : 1 ≤ 2 * (fermatLen n - k) := by omega
          have hne1 : (2 * (fermatLen n - k) - 1) % 2 ≠ 0 := by omega
          have hlt2 : 2 * (fermatLen n - k) - 1 < 2 * fermatHalf n := by omega
          rw [matchB_inv01_zero]
          simp only [hge1, ↓reduceDIte, hne1, ↓reduceIte, matchA_inv01_zero, hlt2]
          refine Prod.ext (by ext; dsimp; omega) rfl

private lemma betaPerm_pow_cyclePos (n : ℕ) (s : ℕ) {k : ℕ} (hk : k < fermatLen n) :
    (betaPerm n ^ s) (cyclePos n k) = cyclePos n ((k + s) % fermatLen n) := by
  have hpos : 0 < fermatLen n := by have := fermatLen_ge n; omega
  induction s with
  | zero => simp [Nat.mod_eq_of_lt hk]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, betaPerm_cyclePos n (Nat.mod_lt _ hpos)]
    congr 1
    rw [← Nat.add_assoc, Nat.mod_add_mod]

private lemma cyclePos_small (n : ℕ) :
    cyclePos n 0 = (⟨0, Nat.lt_of_lt_of_le (by omega) (fermatLen_ge n)⟩, 0) ∧
    cyclePos n 1 = (⟨1, Nat.lt_of_lt_of_le (by omega) (fermatLen_ge n)⟩, 0) ∧
    cyclePos n 2 = (⟨3, Nat.lt_of_lt_of_le (by omega) (fermatLen_ge n)⟩, 0) := by
  have hL := fermatLen_eq n
  have h := fermatLen_ge n
  have hm1 : 1 ≤ fermatHalf n := by omega
  have hm2 : 2 ≤ fermatHalf n := by omega
  refine ⟨by simp [cyclePos], ?_, ?_⟩
  · simp [cyclePos, hm1]
  · simp [cyclePos, hm2]

private lemma alphaPerm_spec (n : ℕ) :
    alphaPerm n (cyclePos n 0) = cyclePos n 1 ∧
    alphaPerm n (cyclePos n 1) = cyclePos n 2 ∧
    alphaPerm n (cyclePos n 2) = cyclePos n 0 ∧
    (∀ x : NCoord n, x ≠ cyclePos n 0 → x ≠ cyclePos n 1 → x ≠ cyclePos n 2 →
      alphaPerm n x = x) := by
  obtain ⟨h0, h1, h2⟩ := cyclePos_small n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, h1]; rfl
  · rw [h1, h2]; rfl
  · rw [h2, h0]; rfl
  · intro ⟨⟨xi, hxi⟩, ⟨xc, hxc⟩⟩ hn0 hn1 hn2
    rw [h0] at hn0; rw [h1] at hn1; rw [h2] at hn2
    have hne0 : ¬ (xi = 0 ∧ xc = 0) := fun ⟨a, b⟩ => hn0 (by ext <;> assumption)
    have hne1 : ¬ (xi = 1 ∧ xc = 0) := fun ⟨a, b⟩ => hn1 (by ext <;> assumption)
    have hne2 : ¬ (xi = 3 ∧ xc = 0) := fun ⟨a, b⟩ => hn2 (by ext <;> assumption)
    simp only [alphaPerm, locEmb, blockEmbed_apply, locDec, hne0, hne1, hne2, ↓reduceIte]
    split_ifs with h3 h4
    · dsimp [b5, locEnc]; ext <;> dsimp <;> omega
    · dsimp [b5, locEnc]; ext <;> dsimp <;> omega
    · rfl

private lemma alphaPerm_inv_fix (n : ℕ) {x : NCoord n}
    (h0 : x ≠ cyclePos n 0) (h1 : x ≠ cyclePos n 1) (h2 : x ≠ cyclePos n 2) :
    (alphaPerm n)⁻¹ x = x := by
  apply (alphaPerm n).injective
  simp [(alphaPerm_spec n).2.2.2 x h0 h1 h2]

private lemma conj_alpha_fix (n s : ℕ) {x : NCoord n}
    (h0 : x ≠ cyclePos n (s % fermatLen n))
    (h1 : x ≠ cyclePos n ((1 + s) % fermatLen n))
    (h2 : x ≠ cyclePos n ((2 + s) % fermatLen n)) :
    (betaPerm n ^ s * alphaPerm n * (betaPerm n ^ s)⁻¹) x = x := by
  have hge := fermatLen_ge n
  simp only [Equiv.Perm.mul_apply]
  have hf : ∀ k : ℕ, k < 3 → (betaPerm n ^ s)⁻¹ x ≠ cyclePos n k := by
    intro k hk hc
    have hx : x = (betaPerm n ^ s) (cyclePos n k) := by rw [← hc]; simp
    rw [betaPerm_pow_cyclePos n s (by omega)] at hx
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · simp only [zero_add] at hx; exact h0 hx
    · exact h1 hx
    · exact h2 hx
  rw [(alphaPerm_spec n).2.2.2 _ (hf 0 (by omega)) (hf 1 (by omega)) (hf 2 (by omega))]
  simp

private lemma coord_comm_ne_one (n : ℕ) :
    ⁅alphaPerm n,
      betaPerm n ^ fermatShift n * alphaPerm n * (betaPerm n ^ fermatShift n)⁻¹⁆ ≠ 1 := by
  set s := fermatShift n
  intro h
  have hge := fermatLen_ge n
  have hms := fermatShift_mod_self n
  have hmod : ∀ k : ℕ, (k + s) % fermatLen n = (k + 2) % fermatLen n := by
    intro k; rw [Nat.add_mod, hms, Nat.mod_add_mod]
  have hp0 : (betaPerm n ^ s) (cyclePos n 0) = cyclePos n 2 := by
    rw [betaPerm_pow_cyclePos n s (by omega), hmod 0, Nat.mod_eq_of_lt (by omega)]
  have hp2 : (betaPerm n ^ s) (cyclePos n 2) = cyclePos n 4 := by
    rw [betaPerm_pow_cyclePos n s (by omega), hmod 2, Nat.mod_eq_of_lt (by omega)]
  set γ := betaPerm n ^ s * alphaPerm n * (betaPerm n ^ s)⁻¹
  have hγ4 : γ (cyclePos n 4) = cyclePos n 2 := by
    simp only [γ, Equiv.Perm.mul_apply]
    have hi : (betaPerm n ^ s)⁻¹ (cyclePos n 4) = cyclePos n 2 := by
      apply (betaPerm n ^ s).injective; simp [hp2]
    rw [hi, (alphaPerm_spec n).2.2.1, hp0]
  have hγinv2 : γ⁻¹ (cyclePos n 2) = cyclePos n 4 := by
    apply γ.injective; simp [hγ4]
  have h4ne : ∀ k < 3, cyclePos n 4 ≠ cyclePos n k := fun k hk hc => by
    have := cyclePos_inj n (by omega) (by omega) hc; omega
  have heval : (⁅alphaPerm n, γ⁆) (cyclePos n 2) = cyclePos n 0 := by
    simp only [commutatorElement_def, Equiv.Perm.mul_apply, hγinv2]
    rw [alphaPerm_inv_fix n (h4ne 0 (by omega)) (h4ne 1 (by omega)) (h4ne 2 (by omega)),
      hγ4, (alphaPerm_spec n).2.2.1]
  rw [h, Equiv.Perm.one_apply] at heval
  have := cyclePos_inj n (by omega) (by omega) heval
  omega

private lemma coord_comm_eq_one {j n : ℕ} (hjn : j ≠ n) :
    ⁅alphaPerm n,
      betaPerm n ^ fermatShift j * alphaPerm n * (betaPerm n ^ fermatShift j)⁻¹⁆ = 1 := by
  have hge := fermatLen_ge n
  set s := fermatShift j
  set r := s % fermatLen n
  have hr : 4 ≤ r ∧ r + 2 < fermatLen n := by
    rcases lt_trichotomy j n with hlt | rfl | hgt
    · exact fermatShift_mod_of_lt hlt
    · exact absurd rfl hjn
    · have hm : r = 4 := fermatShift_mod_of_gt hgt
      exact ⟨by omega, by omega⟩
  have h1s : (1 + s) % fermatLen n = r + 1 := by
    rw [Nat.add_mod, show 1 % fermatLen n = 1 from Nat.mod_eq_of_lt (by omega),
      show 1 + r = r + 1 by omega, Nat.mod_eq_of_lt (by omega)]
  have h2s : (2 + s) % fermatLen n = r + 2 := by
    rw [Nat.add_mod, show 2 % fermatLen n = 2 from Nat.mod_eq_of_lt (by omega),
      show 2 + r = r + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  set α := alphaPerm n
  set γ := betaPerm n ^ s * α * (betaPerm n ^ s)⁻¹
  have hγ_on_A : ∀ k < 3, γ (cyclePos n k) = cyclePos n k := by
    intro k hk
    apply conj_alpha_fix n s
    · intro hc; have := cyclePos_inj n (by omega) (by omega) hc; omega
    · rw [h1s]; intro hc; have := cyclePos_inj n (by omega) (by omega) hc; omega
    · rw [h2s]; intro hc; have := cyclePos_inj n (by omega) (by omega) hc; omega
  have hγinv_on_A : ∀ k < 3, γ⁻¹ (cyclePos n k) = cyclePos n k := by
    intro k hk; apply γ.injective; simp [hγ_on_A k hk]
  have hcomm : α * γ = γ * α := by
    apply Equiv.ext
    intro x
    simp only [Equiv.Perm.mul_apply]
    by_cases hx : x = cyclePos n 0 ∨ x = cyclePos n 1 ∨ x = cyclePos n 2
    · rcases hx with rfl | rfl | rfl
      · rw [hγ_on_A 0 (by omega), (alphaPerm_spec n).1, hγ_on_A 1 (by omega)]
      · rw [hγ_on_A 1 (by omega), (alphaPerm_spec n).2.1, hγ_on_A 2 (by omega)]
      · rw [hγ_on_A 2 (by omega), (alphaPerm_spec n).2.2.1, hγ_on_A 0 (by omega)]
    · have h0 : x ≠ cyclePos n 0 := fun c => hx (Or.inl c)
      have h1 : x ≠ cyclePos n 1 := fun c => hx (Or.inr (Or.inl c))
      have h2 : x ≠ cyclePos n 2 := fun c => hx (Or.inr (Or.inr c))
      have hγ0 : γ x ≠ cyclePos n 0 := fun c => h0 (by rw [← hγinv_on_A 0 (by omega), ← c]; simp)
      have hγ1 : γ x ≠ cyclePos n 1 := fun c => h1 (by rw [← hγinv_on_A 1 (by omega), ← c]; simp)
      have hγ2 : γ x ≠ cyclePos n 2 := fun c => h2 (by rw [← hγinv_on_A 2 (by omega), ← c]; simp)
      rw [(alphaPerm_spec n).2.2.2 x h0 h1 h2, (alphaPerm_spec n).2.2.2 (γ x) hγ0 hγ1 hγ2]
  simp [commutatorElement_def, hcomm]

private def testWord {G : Type*} [Group G] (j : ℕ) (x : Fin 6 → G) : G :=
  let α := x 1
  let uA := x 2 * (x 3)⁻¹ * (x 2)⁻¹ * (x 3)⁻¹
  let uB := x 4 * (x 5)⁻¹ * (x 4)⁻¹ * (x 5)⁻¹
  let β := uA * uB
  let s := fermatShift j
  ⁅α, β ^ s * α * (β ^ s)⁻¹⁆

private lemma map_testWord {G H : Type*} [Group G] [Group H] (f : G →* H) (j : ℕ)
    (x : Fin 6 → G) : f (testWord j x) = testWord j (fun r => f (x r)) := by
  simp [testWord, commutatorElement_def]

private abbrev NAmb (S : Set ℕ) : Type := ∀ i : S, Equiv.Perm (NCoord i.1)

private def nCoordGen (n : ℕ) : Fin 6 → Equiv.Perm (NCoord n)
  | 0 => locEmb n a5
  | 1 => locEmb n b5
  | 2 => matchAEmb n a5
  | 3 => matchAEmb n b5
  | 4 => matchBEmb n a5
  | 5 => matchBEmb n b5

private def nRawGen (S : Set ℕ) (r : Fin 6) : NAmb S := fun i => nCoordGen i.1 r

private def HSub (S : Set ℕ) : Subgroup (NAmb S) := Subgroup.closure (Set.range (nRawGen S))

private abbrev HGroup (S : Set ℕ) : Type := HSub S

private def hGen (S : Set ℕ) (r : Fin 6) : HGroup S :=
  ⟨nRawGen S r, Subgroup.subset_closure ⟨r, rfl⟩⟩

private lemma pair_eq_comm {G : Type*} [Group G] (φ : Equiv.Perm (Fin 5) →* G) :
    φ a5 = ⁅(φ b5)⁻¹ * (φ a5)⁻¹ * φ b5, φ b5 * (φ a5)⁻¹⁆ ∧
    φ b5 = ⁅(φ a5)⁻¹ * (φ a5)⁻¹ * φ b5, (φ a5)⁻¹ * (φ b5)⁻¹ * φ a5⁆ := by
  constructor
  · conv_lhs => rw [a5_eq_comm]
    simp [commutatorElement_def]
  · conv_lhs => rw [b5_eq_comm]
    simp [commutatorElement_def]

private lemma hGen_is_comm (S : Set ℕ) (r : Fin 6) :
    ∃ u v : HGroup S, hGen S r = ⁅u, v⁆ := by
  fin_cases r
  · refine ⟨(hGen S 1)⁻¹ * (hGen S 0)⁻¹ * hGen S 1, hGen S 1 * (hGen S 0)⁻¹, ?_⟩
    apply Subtype.ext; funext i; exact (pair_eq_comm (locEmb i.1)).1
  · refine ⟨(hGen S 0)⁻¹ * (hGen S 0)⁻¹ * hGen S 1, (hGen S 0)⁻¹ * (hGen S 1)⁻¹ * hGen S 0, ?_⟩
    apply Subtype.ext; funext i; exact (pair_eq_comm (locEmb i.1)).2
  · refine ⟨(hGen S 3)⁻¹ * (hGen S 2)⁻¹ * hGen S 3, hGen S 3 * (hGen S 2)⁻¹, ?_⟩
    apply Subtype.ext; funext i; exact (pair_eq_comm (matchAEmb i.1)).1
  · refine ⟨(hGen S 2)⁻¹ * (hGen S 2)⁻¹ * hGen S 3, (hGen S 2)⁻¹ * (hGen S 3)⁻¹ * hGen S 2, ?_⟩
    apply Subtype.ext; funext i; exact (pair_eq_comm (matchAEmb i.1)).2
  · refine ⟨(hGen S 5)⁻¹ * (hGen S 4)⁻¹ * hGen S 5, hGen S 5 * (hGen S 4)⁻¹, ?_⟩
    apply Subtype.ext; funext i; exact (pair_eq_comm (matchBEmb i.1)).1
  · refine ⟨(hGen S 4)⁻¹ * (hGen S 4)⁻¹ * hGen S 5, (hGen S 4)⁻¹ * (hGen S 5)⁻¹ * hGen S 4, ?_⟩
    apply Subtype.ext; funext i; exact (pair_eq_comm (matchBEmb i.1)).2

private lemma testWord_nCoordGen (j n : ℕ) :
    testWord j (nCoordGen n) =
      ⁅alphaPerm n, betaPerm n ^ fermatShift j * alphaPerm n * (betaPerm n ^ fermatShift j)⁻¹⁆ := by
  have hA : matchAEmb n a5 * (matchAEmb n b5)⁻¹ * (matchAEmb n a5)⁻¹ * (matchAEmb n b5)⁻¹ =
      matchAEmb n inv01 := by simp [inv01]
  have hB : matchBEmb n a5 * (matchBEmb n b5)⁻¹ * (matchBEmb n a5)⁻¹ * (matchBEmb n b5)⁻¹ =
      matchBEmb n inv01 := by simp [inv01]
  dsimp [testWord, nCoordGen, alphaPerm, betaPerm]
  rw [hA, hB]

private lemma testWord_hGen_ne_one_iff (S : Set ℕ) (j : ℕ) :
    testWord j (hGen S) ≠ 1 ↔ j ∈ S := by
  have hcoord : ∀ i : S, (testWord j (hGen S)).1 i = testWord j (nCoordGen i.1) := by
    intro i
    let ev : HGroup S →* Equiv.Perm (NCoord i.1) :=
      (Pi.evalMonoidHom (fun t : S => Equiv.Perm (NCoord t.1)) i).comp (HSub S).subtype
    exact map_testWord ev j (hGen S)
  constructor
  · intro hne
    by_contra hj
    apply hne
    apply Subtype.ext
    funext ⟨n, hn⟩
    rw [hcoord ⟨n, hn⟩, testWord_nCoordGen]
    have hjn : j ≠ n := fun heq => hj (heq ▸ hn)
    exact coord_comm_eq_one hjn
  · intro hj h1
    have hc := congrArg (fun z : HGroup S => z.1 ⟨j, hj⟩) h1
    rw [hcoord ⟨j, hj⟩, testWord_nCoordGen] at hc
    exact coord_comm_ne_one j hc

/-! ## Section 4: Wreath-Meier finitely generated direct-square groups Λ_S ≃* Λ_S × Λ_S -/

private structure WreathK (H : Type) [Group H] : Type where
  base : MeierK → H
  top : MeierK

private lemma wreathK_ext {H : Type} [Group H] {x y : WreathK H}
    (hb : x.base = y.base) (ht : x.top = y.top) : x = y := by
  cases x; cases y; cases hb; cases ht; rfl

private noncomputable instance instGroupWreathK (H : Type) [Group H] : Group (WreathK H) where
  mul x y := ⟨fun u => x.base u * y.base (x.top⁻¹ * u), x.top * y.top⟩
  one := ⟨fun _ => 1, 1⟩
  inv x := ⟨fun u => (x.base (x.top * u))⁻¹, x.top⁻¹⟩
  mul_assoc x y z := by
    apply wreathK_ext
    · funext u
      change x.base u * y.base (x.top⁻¹ * u) * z.base ((x.top * y.top)⁻¹ * u) =
        x.base u * (y.base (x.top⁻¹ * u) * z.base (y.top⁻¹ * (x.top⁻¹ * u)))
      simp [mul_assoc]
    · exact mul_assoc x.top y.top z.top
  one_mul x := by
    apply wreathK_ext
    · funext u; change (1 : H) * x.base ((1 : MeierK)⁻¹ * u) = x.base u; simp
    · exact one_mul x.top
  mul_one x := by
    apply wreathK_ext
    · funext u; exact mul_one (x.base u)
    · exact mul_one x.top
  inv_mul_cancel x := by
    apply wreathK_ext
    · funext u
      change (x.base (x.top * u))⁻¹ * x.base ((x.top⁻¹)⁻¹ * u) = 1
      simp
    · exact inv_mul_cancel x.top

private lemma wreathK_mul_base {H : Type} [Group H] (x y : WreathK H) (u : MeierK) :
    (x * y).base u = x.base u * y.base (x.top⁻¹ * u) := rfl

private lemma wreathK_mul_top {H : Type} [Group H] (x y : WreathK H) :
    (x * y).top = x.top * y.top := rfl

private lemma wreathK_inv_base {H : Type} [Group H] (x : WreathK H) (u : MeierK) :
    x⁻¹.base u = (x.base (x.top * u))⁻¹ := rfl

private lemma wreathK_inv_top {H : Type} [Group H] (x : WreathK H) :
    x⁻¹.top = x.top⁻¹ := rfl

private noncomputable def wrInl {H : Type} [Group H] : H →* WreathK H where
  toFun x :=
    open Classical in
    ⟨fun u => if u = 1 then x else 1, 1⟩
  map_one' := by
    classical
    refine wreathK_ext ?_ rfl
    funext u
    exact ite_self 1
  map_mul' x y := by
    classical
    apply wreathK_ext
    · funext u
      rw [wreathK_mul_base]
      dsimp
      by_cases hu : u = 1 <;> simp [hu]
    · exact (one_mul 1).symm

private lemma wrInl_injective {H : Type} [Group H] : Function.Injective (@wrInl H _) := by
  classical
  intro x y h
  have := congrArg (fun w : WreathK H => w.base 1) h
  simpa [wrInl] using this

private noncomputable def wrInr {H : Type} [Group H] : MeierK →* WreathK H where
  toFun k := ⟨fun _ => 1, k⟩
  map_one' := rfl
  map_mul' k l := by
    apply wreathK_ext
    · funext u; exact (one_mul 1).symm
    · rfl

private lemma wrInl_comm_conj_mS {H : Type} [Group H] (x y : H) :
    ⁅wrInl x, wrInr mS * wrInl y * (wrInr mS)⁻¹⁆ = (1 : WreathK H) := by
  classical
  have hconj : wrInr mS * wrInl y * (wrInr mS)⁻¹ =
      (⟨fun u => if mS⁻¹ * u = 1 then y else 1, 1⟩ : WreathK H) := by
    apply wreathK_ext
    · funext u
      simp [wreathK_mul_base, wreathK_mul_top, wreathK_inv_base, wrInr, wrInl]
    · simp [wreathK_mul_top, wreathK_inv_top, wrInr, wrInl]
  have hcomm : wrInl x * (wrInr mS * wrInl y * (wrInr mS)⁻¹) =
      (wrInr mS * wrInl y * (wrInr mS)⁻¹) * wrInl x := by
    rw [hconj]
    apply wreathK_ext
    · funext u
      simp only [wreathK_mul_base, wrInl, MonoidHom.coe_mk, OneHom.coe_mk, inv_one, one_mul]
      by_cases hu : u = 1
      · subst hu
        simp [mS_ne_one]
      · simp [hu]
    · exact (one_mul 1).trans (one_mul 1).symm
  simp [commutatorElement_def, hcomm]

private abbrev SeqW (S : Set ℕ) : Type := ℕ → WreathK (HGroup S)

private noncomputable def seqDiag {S : Set ℕ} : WreathK (HGroup S) →* SeqW S where
  toFun w _ := w
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def seqH (S : Set ℕ) : SeqW S := fun n => wrInr (mA ^ (n + 1))

private noncomputable def lambdaGen (S : Set ℕ) : Fin 11 → SeqW S
  | 0 => seqDiag (wrInr mA)
  | 1 => seqDiag (wrInr mB)
  | 2 => seqDiag (wrInr mS)
  | 3 => seqDiag (wrInr mT)
  | 4 => seqH S
  | 5 => seqDiag (wrInl (hGen S 0))
  | 6 => seqDiag (wrInl (hGen S 1))
  | 7 => seqDiag (wrInl (hGen S 2))
  | 8 => seqDiag (wrInl (hGen S 3))
  | 9 => seqDiag (wrInl (hGen S 4))
  | 10 => seqDiag (wrInl (hGen S 5))

private noncomputable def LambdaSub (S : Set ℕ) : Subgroup (SeqW S) :=
  Subgroup.closure (Set.range (lambdaGen S))

private abbrev LambdaGroup (S : Set ℕ) : Type := LambdaSub S

private lemma lambdaGen_mem (S : Set ℕ) (i : Fin 11) : lambdaGen S i ∈ LambdaSub S :=
  Subgroup.subset_closure ⟨i, rfl⟩

private lemma diag_inl_hGen_mem (S : Set ℕ) (r : Fin 6) :
    seqDiag (wrInl (hGen S r)) ∈ LambdaSub S := by
  fin_cases r
  · exact lambdaGen_mem S 5
  · exact lambdaGen_mem S 6
  · exact lambdaGen_mem S 7
  · exact lambdaGen_mem S 8
  · exact lambdaGen_mem S 9
  · exact lambdaGen_mem S 10

private lemma diag_inl_mem (S : Set ℕ) (x : HGroup S) :
    seqDiag (wrInl x) ∈ LambdaSub S := by
  rcases x with ⟨g, hg⟩
  refine Subgroup.closure_induction (p := fun g hg => seqDiag (wrInl ⟨g, hg⟩) ∈ LambdaSub S)
    ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨r, rfl⟩; exact diag_inl_hGen_mem S r
  · change seqDiag (wrInl 1) ∈ LambdaSub S
    rw [map_one, map_one]
    exact (LambdaSub S).one_mem
  · intro u v hu hv ihu ihv
    have : (⟨u * v, Subgroup.mul_mem _ hu hv⟩ : HGroup S) = ⟨u, hu⟩ * ⟨v, hv⟩ := rfl
    rw [this, map_mul, map_mul]
    exact (LambdaSub S).mul_mem ihu ihv
  · intro u hu ihu
    have : (⟨u⁻¹, Subgroup.inv_mem _ hu⟩ : HGroup S) = (⟨u, hu⟩)⁻¹ := rfl
    rw [this, map_inv, map_inv]
    exact (LambdaSub S).inv_mem ihu

private noncomputable def paritySplit (S : Set ℕ) : SeqW S ≃* SeqW S × SeqW S where
  toFun f := (fun k => f (2 * k + 1), fun k => f (2 * k))
  invFun pq n := if n % 2 = 0 then pq.2 (n / 2) else pq.1 (n / 2)
  left_inv f := by
    funext n
    by_cases h : n % 2 = 0
    · simp only [h, ↓reduceIte]; congr 1; omega
    · simp only [h, ↓reduceIte]; congr 1; omega
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    apply Prod.ext
    · funext k
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [h2]
    · funext k
      have h2 : 2 * k / 2 = k := by omega
      simp [h2]
  map_mul' _ _ := rfl

private lemma paritySplit_mem_prod (S : Set ℕ) {f : SeqW S} (hf : f ∈ LambdaSub S) :
    paritySplit S f ∈ (LambdaSub S).prod (LambdaSub S) := by
  have hmem :
      LambdaSub S ≤ ((LambdaSub S).prod (LambdaSub S)).comap (paritySplit S).toMonoidHom := by
    rw [LambdaSub, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change (paritySplit S (lambdaGen S i)).1 ∈ LambdaSub S ∧
      (paritySplit S (lambdaGen S i)).2 ∈ LambdaSub S
    fin_cases i
    · exact ⟨lambdaGen_mem S 0, lambdaGen_mem S 0⟩
    · exact ⟨lambdaGen_mem S 1, lambdaGen_mem S 1⟩
    · exact ⟨lambdaGen_mem S 2, lambdaGen_mem S 2⟩
    · exact ⟨lambdaGen_mem S 3, lambdaGen_mem S 3⟩
    · have hL : (paritySplit S (seqH S)).1 = seqH S ^ 2 := by
        funext k
        dsimp [paritySplit, seqH]
        change wrInr (mA ^ (2 * k + 2)) = (wrInr (mA ^ (k + 1))) ^ 2
        rw [← map_pow, ← pow_mul]
        congr 2; omega
      have hR : (paritySplit S (seqH S)).2 = seqH S ^ 2 * (seqDiag (wrInr mA))⁻¹ := by
        funext k
        dsimp [paritySplit, seqH, seqDiag]
        rw [← map_pow, ← map_inv, ← map_mul, ← pow_mul]
        congr 1
        have : (k + 1) * 2 = (2 * k + 1) + 1 := by omega
        rw [this, pow_succ]; group
      change (paritySplit S (seqH S)).1 ∈ LambdaSub S ∧
        (paritySplit S (seqH S)).2 ∈ LambdaSub S
      rw [hL, hR]
      exact ⟨pow_mem (lambdaGen_mem S 4) 2,
        mul_mem (pow_mem (lambdaGen_mem S 4) 2) (inv_mem (lambdaGen_mem S 0))⟩
    · exact ⟨lambdaGen_mem S 5, lambdaGen_mem S 5⟩
    · exact ⟨lambdaGen_mem S 6, lambdaGen_mem S 6⟩
    · exact ⟨lambdaGen_mem S 7, lambdaGen_mem S 7⟩
    · exact ⟨lambdaGen_mem S 8, lambdaGen_mem S 8⟩
    · exact ⟨lambdaGen_mem S 9, lambdaGen_mem S 9⟩
    · exact ⟨lambdaGen_mem S 10, lambdaGen_mem S 10⟩
  exact hmem hf

private lemma prod_le_map_paritySplit (S : Set ℕ) :
    (LambdaSub S).prod (LambdaSub S) ≤ (LambdaSub S).map (paritySplit S).toMonoidHom := by
  set M := (LambdaSub S).map (paritySplit S).toMonoidHom
  have hdiag : ∀ i : Fin 11, i ≠ 4 → (lambdaGen S i, lambdaGen S i) ∈ M := by
    intro i hi
    refine ⟨lambdaGen S i, lambdaGen_mem S i, ?_⟩
    fin_cases i <;> first | exact absurd rfl hi | rfl
  have hdA : (seqDiag (wrInr mA), seqDiag (wrInr mA)) ∈ M := hdiag 0 (fun h => nomatch h)
  have hdB : (seqDiag (wrInr mB), seqDiag (wrInr mB)) ∈ M := hdiag 1 (fun h => nomatch h)
  have hdT : (seqDiag (wrInr mT), seqDiag (wrInr mT)) ∈ M := hdiag 3 (fun h => nomatch h)
  have h1S : ((1 : SeqW S), seqDiag (wrInr mS)) ∈ M := by
    let dA := lambdaGen S 0
    let dT := lambdaGen S 3
    let h := lambdaGen S 4
    let u := dT * (h * dA⁻¹) * dT⁻¹
    let w := u⁻¹ * ⁅dA, dT * h * dT⁻¹⁆ * u
    let hL := LambdaSub S
    have hu_mem : u ∈ hL :=
      hL.mul_mem (hL.mul_mem (lambdaGen_mem S 3)
        (hL.mul_mem (lambdaGen_mem S 4) (hL.inv_mem (lambdaGen_mem S 0))))
        (hL.inv_mem (lambdaGen_mem S 3))
    have hmid_mem : dT * h * dT⁻¹ ∈ hL :=
      hL.mul_mem (hL.mul_mem (lambdaGen_mem S 3) (lambdaGen_mem S 4))
        (hL.inv_mem (lambdaGen_mem S 3))
    have hdA_mem : dA ∈ hL := lambdaGen_mem S 0
    have hcm_mem : ⁅dA, dT * h * dT⁻¹⁆ ∈ hL := by
      rw [commutatorElement_def]
      exact hL.mul_mem (hL.mul_mem (hL.mul_mem hdA_mem hmid_mem) (hL.inv_mem hdA_mem))
        (hL.inv_mem hmid_mem)
    have hw : w ∈ hL := hL.mul_mem (hL.mul_mem (hL.inv_mem hu_mem) hcm_mem) hu_mem
    refine ⟨w, hw, ?_⟩
    apply Prod.ext
    · funext k
      have hk : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have hcm : ⁅dA, dT * h * dT⁻¹⁆ (2 * k + 1) =
          wrInr ⁅mA, mT * mA ^ (2 * (k + 1)) * mT⁻¹⁆ := by
        simp only [dA, dT, h, lambdaGen, seqDiag, seqH, commutatorElement_def, Pi.mul_apply,
          Pi.inv_apply, MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, ← map_mul, hk]
      rw [mT_even_npow (k + 1)] at hcm
      have hc1 : ⁅mA, mA ^ (3 * (k + 1))⁆ = 1 := by
        have : mA * mA ^ (3 * (k + 1)) = mA ^ (3 * (k + 1)) * mA := by
          rw [← pow_succ, ← pow_succ']
        simp [commutatorElement_def, this]
      rw [hc1, map_one] at hcm
      change (u (2 * k + 1))⁻¹ * (⁅dA, dT * h * dT⁻¹⁆ (2 * k + 1)) * u (2 * k + 1) = 1
      rw [hcm, mul_one, inv_mul_cancel]
    · funext k
      have hcm : ⁅dA, dT * h * dT⁻¹⁆ (2 * k) =
          wrInr ⁅mA, mT * mA ^ (2 * k + 1) * mT⁻¹⁆ := by
        simp only [dA, dT, h, lambdaGen, seqDiag, seqH, commutatorElement_def, Pi.mul_apply,
          Pi.inv_apply, MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, ← map_mul]
      have hu : u (2 * k) = wrInr (mA ^ (3 * k)) := by
        have hpow : mA ^ (2 * k + 1) * mA⁻¹ = mA ^ (2 * k) := by
          rw [pow_succ]; group
        simp only [u, dA, dT, h, lambdaGen, seqDiag, seqH, Pi.mul_apply, Pi.inv_apply,
          MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, ← map_mul, hpow, mT_even_npow k]
      change (u (2 * k))⁻¹ * (⁅dA, dT * h * dT⁻¹⁆ (2 * k)) * u (2 * k) = wrInr mS
      rw [hu, hcm, mS_conj_comm_a k, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
  have hS1 : (seqDiag (wrInr mS), (1 : SeqW S)) ∈ M := by
    let dA := lambdaGen S 0
    let dT := lambdaGen S 3
    let h := lambdaGen S 4
    let v := dT * h * dT⁻¹
    let w := v⁻¹ * ⁅dA, dT * (h * dA) * dT⁻¹⁆ * v
    let hL := LambdaSub S
    have hdA_mem : dA ∈ hL := lambdaGen_mem S 0
    have hv : v ∈ hL :=
      hL.mul_mem (hL.mul_mem (lambdaGen_mem S 3) (lambdaGen_mem S 4))
        (hL.inv_mem (lambdaGen_mem S 3))
    have hmid : dT * (h * dA) * dT⁻¹ ∈ hL :=
      hL.mul_mem (hL.mul_mem (lambdaGen_mem S 3)
        (hL.mul_mem (lambdaGen_mem S 4) hdA_mem))
        (hL.inv_mem (lambdaGen_mem S 3))
    have hcm_mem : ⁅dA, dT * (h * dA) * dT⁻¹⁆ ∈ hL := by
      rw [commutatorElement_def]
      exact hL.mul_mem (hL.mul_mem (hL.mul_mem hdA_mem hmid) (hL.inv_mem hdA_mem))
        (hL.inv_mem hmid)
    have hw : w ∈ hL := hL.mul_mem (hL.mul_mem (hL.inv_mem hv) hcm_mem) hv
    refine ⟨w, hw, ?_⟩
    apply Prod.ext
    · funext k
      have hk1 : mA ^ (2 * k + 1 + 1) * mA = mA ^ (2 * (k + 1) + 1) := by
        rw [← pow_succ]; exact congrArg (mA ^ ·) (by omega)
      have hk2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have hcm : ⁅dA, dT * (h * dA) * dT⁻¹⁆ (2 * k + 1) =
          wrInr ⁅mA, mT * mA ^ (2 * (k + 1) + 1) * mT⁻¹⁆ := by
        simp only [dA, dT, h, lambdaGen, seqDiag, seqH, commutatorElement_def, Pi.mul_apply,
          Pi.inv_apply, MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, ← map_mul, hk1]
      have hve : v (2 * k + 1) = wrInr (mA ^ (3 * (k + 1))) := by
        simp only [v, dT, h, lambdaGen, seqDiag, seqH, Pi.mul_apply, Pi.inv_apply,
          MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, ← map_mul, hk2, mT_even_npow (k + 1)]
      change (v (2 * k + 1))⁻¹ * (⁅dA, dT * (h * dA) * dT⁻¹⁆ (2 * k + 1)) * v (2 * k + 1) =
        wrInr mS
      rw [hve, hcm, mS_conj_comm_a (k + 1), ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
    · funext k
      have hk1 : mA ^ (2 * k + 1) * mA = mA ^ (2 * (k + 1)) := by
        rw [← pow_succ]; exact congrArg (mA ^ ·) (by omega)
      have hcm : ⁅dA, dT * (h * dA) * dT⁻¹⁆ (2 * k) =
          wrInr ⁅mA, mT * mA ^ (2 * (k + 1)) * mT⁻¹⁆ := by
        simp only [dA, dT, h, lambdaGen, seqDiag, seqH, commutatorElement_def, Pi.mul_apply,
          Pi.inv_apply, MonoidHom.coe_mk, OneHom.coe_mk, ← map_inv, ← map_mul, hk1]
      rw [mT_even_npow (k + 1)] at hcm
      have hc1 : ⁅mA, mA ^ (3 * (k + 1))⁆ = 1 := by
        have : mA * mA ^ (3 * (k + 1)) = mA ^ (3 * (k + 1)) * mA := by
          rw [← pow_succ, ← pow_succ']
        simp [commutatorElement_def, this]
      rw [hc1, map_one] at hcm
      change (v (2 * k))⁻¹ * (⁅dA, dT * (h * dA) * dT⁻¹⁆ (2 * k)) * v (2 * k) = 1
      rw [hcm, mul_one, inv_mul_cancel]
  have h1T : ((1 : SeqW S), seqDiag (wrInr mT)) ∈ M := by
    have hconj := M.mul_mem (M.mul_mem h1S hdB) (M.inv_mem h1S)
    have hcm := M.mul_mem (M.mul_mem hdB hconj) (M.mul_mem (M.inv_mem hdB) (M.inv_mem hconj))
    convert hcm using 1
    apply Prod.ext
    · funext k; simp
    · funext k
      change wrInr mT = wrInr ⁅mB, mS * mB * mS⁻¹⁆
      rw [← mT_comm]
  have hT1 : (seqDiag (wrInr mT), (1 : SeqW S)) ∈ M := by
    have hconj := M.mul_mem (M.mul_mem hS1 hdB) (M.inv_mem hS1)
    have hcm := M.mul_mem (M.mul_mem hdB hconj) (M.mul_mem (M.inv_mem hdB) (M.inv_mem hconj))
    convert hcm using 1
    apply Prod.ext
    · funext k
      change wrInr mT = wrInr ⁅mB, mS * mB * mS⁻¹⁆
      rw [← mT_comm]
    · funext k; simp
  have h1A : ((1 : SeqW S), seqDiag (wrInr mA)) ∈ M := by
    have hdA2 := pow_mem hdA 2
    have hm := M.mul_mem (M.mul_mem (M.mul_mem h1T hdA2) (M.inv_mem h1T)) (M.inv_mem hdA2)
    convert hm using 1
    apply Prod.ext
    · funext k; simp
    · funext k
      change wrInr mA = wrInr (mT * mA ^ 2 * mT⁻¹ * (mA ^ 2)⁻¹)
      rw [mTA_rel]; congr 1; group
  have hA1 : (seqDiag (wrInr mA), (1 : SeqW S)) ∈ M := by
    have hdA2 := pow_mem hdA 2
    have hm := M.mul_mem (M.mul_mem (M.mul_mem hT1 hdA2) (M.inv_mem hT1)) (M.inv_mem hdA2)
    convert hm using 1
    apply Prod.ext
    · funext k
      change wrInr mA = wrInr (mT * mA ^ 2 * mT⁻¹ * (mA ^ 2)⁻¹)
      rw [mTA_rel]; congr 1; group
    · funext k; simp
  have h1B : ((1 : SeqW S), seqDiag (wrInr mB)) ∈ M := by
    have hdB2 := pow_mem hdB 2
    have hm := M.mul_mem (M.mul_mem (M.mul_mem h1S hdB2) (M.inv_mem h1S)) (M.inv_mem hdB2)
    convert hm using 1
    apply Prod.ext
    · funext k; simp
    · funext k
      change wrInr mB = wrInr (mS * mB ^ 2 * mS⁻¹ * (mB ^ 2)⁻¹)
      rw [mSB_rel]; congr 1; group
  have hB1 : (seqDiag (wrInr mB), (1 : SeqW S)) ∈ M := by
    have hdB2 := pow_mem hdB 2
    have hm := M.mul_mem (M.mul_mem (M.mul_mem hS1 hdB2) (M.inv_mem hS1)) (M.inv_mem hdB2)
    convert hm using 1
    apply Prod.ext
    · funext k
      change wrInr mB = wrInr (mS * mB ^ 2 * mS⁻¹ * (mB ^ 2)⁻¹)
      rw [mSB_rel]; congr 1; group
    · funext k; simp
  have hh2 : (seqH S ^ 2, seqH S ^ 2) ∈ M := by
    have hdh : (seqH S ^ 2, seqH S ^ 2 * (seqDiag (wrInr mA))⁻¹) ∈ M := by
      refine ⟨seqH S, lambdaGen_mem S 4, ?_⟩
      apply Prod.ext
      · funext k
        change wrInr (mA ^ (2 * k + 2)) = (wrInr (mA ^ (k + 1))) ^ 2
        rw [← map_pow, ← pow_mul]; congr 2; omega
      · funext k
        change wrInr (mA ^ (2 * k + 1)) = (wrInr (mA ^ (k + 1))) ^ 2 * (wrInr mA)⁻¹
        rw [← map_pow, ← map_inv, ← map_mul, ← pow_mul]
        have : (k + 1) * 2 = (2 * k + 1) + 1 := by omega
        rw [this, pow_succ]; group
    have hm := M.mul_mem hdh h1A
    convert hm using 1
    apply Prod.ext <;> simp
  have h1h : ((1 : SeqW S), seqH S) ∈ M := by
    have hm := M.mul_mem (M.mul_mem (M.mul_mem h1T hh2) (M.inv_mem h1T)) (M.inv_mem hh2)
    convert hm using 1
    apply Prod.ext
    · funext k; simp
    · funext k
      have hk2 : (k + 1) * 2 = 2 * (k + 1) := by omega
      have heq : mA ^ (k + 1) = mT * mA ^ (2 * (k + 1)) * mT⁻¹ * (mA ^ (2 * (k + 1)))⁻¹ := by
        rw [mT_even_npow (k + 1)]
        have : 3 * (k + 1) = (k + 1) + 2 * (k + 1) := by omega
        rw [this, pow_add]; group
      change wrInr (mA ^ (k + 1)) =
        wrInr mT * (wrInr (mA ^ (k + 1))) ^ 2 * (wrInr mT)⁻¹ * ((wrInr (mA ^ (k + 1))) ^ 2)⁻¹
      rw [← map_pow, ← pow_mul, hk2, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← heq]
  have hh1 : (seqH S, (1 : SeqW S)) ∈ M := by
    have hm := M.mul_mem (M.mul_mem (M.mul_mem hT1 hh2) (M.inv_mem hT1)) (M.inv_mem hh2)
    convert hm using 1
    apply Prod.ext
    · funext k
      have hk2 : (k + 1) * 2 = 2 * (k + 1) := by omega
      have heq : mA ^ (k + 1) = mT * mA ^ (2 * (k + 1)) * mT⁻¹ * (mA ^ (2 * (k + 1)))⁻¹ := by
        rw [mT_even_npow (k + 1)]
        have : 3 * (k + 1) = (k + 1) + 2 * (k + 1) := by omega
        rw [this, pow_add]; group
      change wrInr (mA ^ (k + 1)) =
        wrInr mT * (wrInr (mA ^ (k + 1))) ^ 2 * (wrInr mT)⁻¹ * ((wrInr (mA ^ (k + 1))) ^ 2)⁻¹
      rw [← map_pow, ← pow_mul, hk2, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← heq]
    · funext k; simp
  have h1H : ∀ r : Fin 6, ((1 : SeqW S), seqDiag (wrInl (hGen S r))) ∈ M := by
    intro r
    obtain ⟨u, v, hr⟩ := hGen_is_comm S r
    have hdu : (seqDiag (wrInl u), seqDiag (wrInl u)) ∈ M :=
      ⟨seqDiag (wrInl u), diag_inl_mem S u, rfl⟩
    have hdv : (seqDiag (wrInl v), seqDiag (wrInl v)) ∈ M :=
      ⟨seqDiag (wrInl v), diag_inl_mem S v, rfl⟩
    have hcv := M.mul_mem (M.mul_mem hS1 hdv) (M.inv_mem hS1)
    have hcm := M.mul_mem (M.mul_mem hdu hcv) (M.mul_mem (M.inv_mem hdu) (M.inv_mem hcv))
    convert hcm using 1
    apply Prod.ext
    · funext k
      have h0 := (wrInl_comm_conj_mS u v).symm
      rw [commutatorElement_def] at h0
      simpa [seqDiag, mul_assoc] using h0
    · funext k
      rw [hr, commutatorElement_def]
      simp [seqDiag, mul_assoc]
  have hH1 : ∀ r : Fin 6, (seqDiag (wrInl (hGen S r)), (1 : SeqW S)) ∈ M := by
    intro r
    obtain ⟨u, v, hr⟩ := hGen_is_comm S r
    have hdu : (seqDiag (wrInl u), seqDiag (wrInl u)) ∈ M :=
      ⟨seqDiag (wrInl u), diag_inl_mem S u, rfl⟩
    have hdv : (seqDiag (wrInl v), seqDiag (wrInl v)) ∈ M :=
      ⟨seqDiag (wrInl v), diag_inl_mem S v, rfl⟩
    have hcv := M.mul_mem (M.mul_mem h1S hdv) (M.inv_mem h1S)
    have hcm := M.mul_mem (M.mul_mem hdu hcv) (M.mul_mem (M.inv_mem hdu) (M.inv_mem hcv))
    convert hcm using 1
    apply Prod.ext
    · funext k
      rw [hr, commutatorElement_def]
      simp [seqDiag, mul_assoc]
    · funext k
      have h0 := (wrInl_comm_conj_mS u v).symm
      rw [commutatorElement_def] at h0
      simpa [seqDiag, mul_assoc] using h0
  have hL : LambdaSub S ≤ M.comap (MonoidHom.inl (SeqW S) (SeqW S)) := by
    rw [LambdaSub, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change (lambdaGen S i, (1 : SeqW S)) ∈ M
    fin_cases i
    · exact hA1
    · exact hB1
    · exact hS1
    · exact hT1
    · exact hh1
    · exact hH1 0
    · exact hH1 1
    · exact hH1 2
    · exact hH1 3
    · exact hH1 4
    · exact hH1 5
  have hR : LambdaSub S ≤ M.comap (MonoidHom.inr (SeqW S) (SeqW S)) := by
    rw [LambdaSub, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change ((1 : SeqW S), lambdaGen S i) ∈ M
    fin_cases i
    · exact h1A
    · exact h1B
    · exact h1S
    · exact h1T
    · exact h1h
    · exact h1H 0
    · exact h1H 1
    · exact h1H 2
    · exact h1H 3
    · exact h1H 4
    · exact h1H 5
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hxy : (x, (1 : SeqW S)) * ((1 : SeqW S), y) = (x, y) := by simp
  rw [← hxy]
  exact M.mul_mem (hL hx) (hR hy)

private noncomputable def lambdaSquareEquiv (S : Set ℕ) :
    LambdaGroup S ≃* LambdaGroup S × LambdaGroup S where
  toFun z :=
    let h := paritySplit_mem_prod S z.2
    (⟨(paritySplit S z.1).1, h.1⟩, ⟨(paritySplit S z.1).2, h.2⟩)
  invFun pq :=
    ⟨(paritySplit S).symm (pq.1.1, pq.2.1), by
      have hpq : (pq.1.1, pq.2.1) ∈ (LambdaSub S).prod (LambdaSub S) := ⟨pq.1.2, pq.2.2⟩
      obtain ⟨w, hw, heq⟩ := prod_le_map_paritySplit S hpq
      have : (paritySplit S).symm (pq.1.1, pq.2.1) = w :=
        (paritySplit S).injective (by simpa using heq.symm)
      rwa [this]⟩
  left_inv z := by apply Subtype.ext; exact (paritySplit S).left_inv z.1
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    have hr := (paritySplit S).right_inv (p.1, q.1)
    apply Prod.ext
    · apply Subtype.ext; exact congrArg Prod.fst hr
    · apply Subtype.ext; exact congrArg Prod.snd hr
  map_mul' _ _ := rfl

private lemma lambdaGroup_fg (S : Set ℕ) : Group.FG (LambdaGroup S) := by
  let g : Fin 11 → LambdaGroup S := fun i => ⟨lambdaGen S i, lambdaGen_mem S i⟩
  rw [Group.fg_iff]
  refine ⟨Set.range g, ?_, Set.finite_range g⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  refine Subgroup.closure_induction
    (p := fun x hx => (⟨x, hx⟩ : LambdaGroup S) ∈ Subgroup.closure (Set.range g))
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i, rfl⟩
  · exact Subgroup.one_mem _
  · intro _ _ _ _ ihu ihv; exact Subgroup.mul_mem _ ihu ihv
  · intro _ _ ihu; exact Subgroup.inv_mem _ ihu

private noncomputable def hToLambda (S : Set ℕ) : HGroup S →* LambdaGroup S where
  toFun x := ⟨seqDiag (wrInl x), diag_inl_mem S x⟩
  map_one' := by
    apply Subtype.ext
    change seqDiag (wrInl 1) = 1
    rw [map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    change seqDiag (wrInl (x * y)) = seqDiag (wrInl x) * seqDiag (wrInl y)
    rw [map_mul, map_mul]

private lemma hToLambda_injective (S : Set ℕ) : Function.Injective (hToLambda S) := by
  intro x y h
  have h0 : wrInl x = wrInl y := congrArg (fun z : LambdaGroup S => z.1 0) h
  exact wrInl_injective h0

/-! ## Section 5: Cantor diagonalization and refutation of singleton ND-classes -/

private lemma countable_of_group_fg {B : Type*} [Group B] (hB : Group.FG B) : Countable B := by
  obtain ⟨s, hs⟩ := hB
  let step : s × Bool → B := fun p => if p.2 then p.1.1 else p.1.1⁻¹
  let f : List (s × Bool) → B := fun l => (l.map step).prod
  have hinv : ∀ l : List (s × Bool), f (l.reverse.map (fun p => (p.1, !p.2))) = (f l)⁻¹ := by
    intro l
    induction l with
    | nil => simp [f]
    | cons p tl ih =>
      rcases p with ⟨a, b⟩
      have hstep : step (a, !b) = (step (a, b))⁻¹ := by cases b <;> simp [step]
      simp only [f, List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, hstep]
      exact congrArg (· * (step (a, b))⁻¹) ih
  have hsurj : Function.Surjective f := by
    intro b
    have hb : b ∈ Subgroup.closure (s : Set B) := by rw [hs]; trivial
    refine Subgroup.closure_induction (p := fun b _ => ∃ l, f l = b) ?_ ?_ ?_ ?_ hb
    · intro x hx; exact ⟨[(⟨x, hx⟩, true)], by simp [f, step]⟩
    · exact ⟨[], rfl⟩
    · rintro u v _ _ ⟨lu, rfl⟩ ⟨lv, rfl⟩
      exact ⟨lu ++ lv, by simp [f]⟩
    · rintro u _ ⟨lu, rfl⟩
      exact ⟨lu.reverse.map (fun p => (p.1, !p.2)), hinv lu⟩
  let g : (Σ n : ℕ, Fin n → s × Bool) → List (s × Bool) := fun q => List.ofFn q.2
  have hg : Function.Surjective g := fun l => ⟨⟨l.length, l.get⟩, List.ofFn_get l⟩
  have hfin : Finite s := Finset.finite_toSet s
  have hcntS : Countable s := Finite.to_countable
  exact (hsurj.comp hg).countable

private structure LiftedGroup (G : Type) : Type u where
  val : G

private instance instGroupLifted (G : Type) [Group G] : Group (LiftedGroup.{u} G) where
  mul x y := ⟨x.val * y.val⟩
  one := ⟨1⟩
  inv x := ⟨x.val⁻¹⟩
  mul_assoc x y z := congrArg LiftedGroup.mk (mul_assoc x.val y.val z.val)
  one_mul x := congrArg LiftedGroup.mk (one_mul x.val)
  mul_one x := congrArg LiftedGroup.mk (mul_one x.val)
  inv_mul_cancel x := congrArg LiftedGroup.mk (inv_mul_cancel x.val)

private def liftedMulEquiv (G : Type) [Group G] : G ≃* LiftedGroup.{u} G where
  toFun := LiftedGroup.mk
  invFun := LiftedGroup.val
  left_inv _ := rfl
  right_inv x := by cases x; rfl
  map_mul' _ _ := rfl

private lemma fg_lifted {G : Type} [Group G] (hG : Group.FG G) :
    Group.FG (LiftedGroup.{u} G) := by
  let _ : Group.FG G := hG
  exact Group.fg_of_surjective (f := (liftedMulEquiv G).toMonoidHom) (liftedMulEquiv G).surjective

private lemma fg_prod {G H : Type u} [Group G] [Group H] (hG : Group.FG G) (hH : Group.FG H) :
    Group.FG (G × H) := by
  rw [Group.fg_iff] at hG hH ⊢
  obtain ⟨s, hs, hfs⟩ := hG
  obtain ⟨t, ht, hft⟩ := hH
  let u : Set (G × H) := ((fun g => (g, (1 : H))) '' s) ∪ ((fun h => ((1 : G), h)) '' t)
  refine ⟨u, ?_, (hfs.image _).union (hft.image _)⟩
  rw [eq_top_iff]
  rintro ⟨g, h⟩ _
  have hg : (g, (1 : H)) ∈ Subgroup.closure u := by
    have hgm : g ∈ Subgroup.closure s := by rw [hs]; trivial
    refine Subgroup.closure_induction (p := fun g _ => (g, (1 : H)) ∈ Subgroup.closure u)
      ?_ ?_ ?_ ?_ hgm
    · intro a ha; exact Subgroup.subset_closure (Or.inl ⟨a, ha, rfl⟩)
    · exact Subgroup.one_mem _
    · intro a b _ _ ha hb
      have hm := Subgroup.mul_mem _ ha hb
      rwa [Prod.mk_mul_mk, mul_one] at hm
    · intro a _ ha
      have hi := Subgroup.inv_mem _ ha
      rwa [Prod.inv_mk, inv_one] at hi
  have hh : ((1 : G), h) ∈ Subgroup.closure u := by
    have hhm : h ∈ Subgroup.closure t := by rw [ht]; trivial
    refine Subgroup.closure_induction (p := fun h _ => ((1 : G), h) ∈ Subgroup.closure u)
      ?_ ?_ ?_ ?_ hhm
    · intro b hb; exact Subgroup.subset_closure (Or.inr ⟨b, hb, rfl⟩)
    · exact Subgroup.one_mem _
    · intro a b _ _ ha hb
      have hm := Subgroup.mul_mem _ ha hb
      rwa [Prod.mk_mul_mk, mul_one] at hm
    · intro a _ ha
      have hi := Subgroup.inv_mem _ ha
      rwa [Prod.inv_mk, inv_one] at hi
  have hgh := Subgroup.mul_mem _ hg hh
  rwa [Prod.mk_mul_mk, mul_one, one_mul] at hgh

private noncomputable def liftedSquareEquiv (S : Set ℕ) :
    LiftedGroup.{u} (LambdaGroup S) ≃*
      LiftedGroup.{u} (LambdaGroup S) × LiftedGroup.{u} (LambdaGroup S) :=
  (liftedMulEquiv (LambdaGroup S)).symm.trans
    ((lambdaSquareEquiv S).trans
      ((liftedMulEquiv (LambdaGroup S)).prodCongr (liftedMulEquiv (LambdaGroup S))))

private theorem no_singleton_nd_class :
    ¬ ∃ (B : Type u) (_ : Group B), Group.FG B ∧ OMA.S_mo_204434.HasSingletonNDClass B := by
  rintro ⟨B, instB, hB, hSing⟩
  have hcntB : Countable B := countable_of_group_fg hB
  have hcnt6 : Countable (Fin 6 → B) := inferInstance
  have hne6 : Nonempty (Fin 6 → B) := ⟨fun _ => 1⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (Fin 6 → B)
  let sig : (Fin 6 → B) → Set ℕ := fun x => {j : ℕ | testWord j x ≠ 1}
  have hnotSurj : ¬ Function.Surjective sig := fun hs =>
    Function.cantor_surjective (sig ∘ enum) (hs.comp henum)
  have hexS : ∃ S : Set ℕ, ∀ x : Fin 6 → B, sig x ≠ S := by
    by_contra hall
    apply hnotSurj
    intro S
    by_contra hno
    exact hall ⟨S, fun x hx => hno ⟨x, hx⟩⟩
  obtain ⟨S, hS⟩ := hexS
  let A : Type u := LiftedGroup.{u} (LambdaGroup S)
  have hfgA : Group.FG A := fg_lifted (lambdaGroup_fg S)
  let C : Type u := A × B
  have hfgC : Group.FG C := fg_prod hfgA hB
  have hND : OMA.S_mo_204434.NonDiscernable B C := by
    refine ⟨A, inferInstance, hfgA, ⟨?_⟩⟩
    exact ((liftedSquareEquiv S).prodCongr (MulEquiv.refl B)).trans MulEquiv.prodAssoc
  obtain ⟨φ⟩ := hSing C hfgC hND
  let emb : HGroup S →* B :=
    φ.symm.toMonoidHom.comp
      ((MonoidHom.inl A B).comp
        ((liftedMulEquiv (LambdaGroup S)).toMonoidHom.comp (hToLambda S)))
  have hemb : Function.Injective emb := by
    intro x y hxy
    apply hToLambda_injective S
    apply (liftedMulEquiv (LambdaGroup S)).injective
    have hp : (liftedMulEquiv (LambdaGroup S) (hToLambda S x), (1 : B)) =
        (liftedMulEquiv (LambdaGroup S) (hToLambda S y), (1 : B)) :=
      φ.symm.injective hxy
    exact congrArg Prod.fst hp
  let x0 : Fin 6 → B := fun r => emb (hGen S r)
  have hsig : sig x0 = S := by
    ext j
    change testWord j x0 ≠ 1 ↔ j ∈ S
    have hmw : testWord j x0 = emb (testWord j (hGen S)) := (map_testWord emb j (hGen S)).symm
    rw [hmw, ← testWord_hGen_ne_one_iff S j]
    constructor
    · intro h hc; apply h; rw [hc, map_one]
    · intro h hc; exact h (hemb (hc.trans (map_one emb).symm))
  exact hS x0 hsig

end Mo204434Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204434.main) :=
  Mo204434Proof.no_singleton_nd_class
