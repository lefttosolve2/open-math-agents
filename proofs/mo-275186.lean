import OMAStatements.S_mo_275186
import Mathlib

open scoped BigOperators

namespace OMA_mo_275186

open OMA.S_mo_275186

private lemma card_independent_eq (w : ℕ) :
    ∀ (h : ℕ) (a : Mask w),
      Nat.card {f : Rows w h // independent h a f} = (transfer w ^ h) a ∅ := by
  intro h
  induction h with
  | zero =>
    intro a
    rw [pow_zero, Matrix.one_apply]
    by_cases ha : a = ∅
    · subst ha
      rw [if_pos rfl]
      have huniq : Unique {f : Rows w 0 // independent 0 ∅ f} :=
        { default := ⟨Fin.elim0, rfl⟩
          uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => i.elim0) }
      exact Nat.card_unique
    · rw [if_neg ha]
      have : IsEmpty {f : Rows w 0 // independent 0 a f} :=
        ⟨fun ⟨_, hf⟩ => ha hf⟩
      exact Nat.card_of_isEmpty
  | succ h ih =>
    intro a
    rw [pow_succ', Matrix.mul_apply]
    let e : {f : Rows w (h + 1) // independent (h + 1) a f} ≃
        Σ b : Mask w, {s : Mask w // rowOK a s b} × {g : Rows w h // independent h b g} :=
      { toFun := fun ⟨f, hf⟩ => ⟨(f 0).2, ⟨(f 0).1, hf.1⟩, ⟨Fin.tail f, hf.2⟩⟩
        invFun := fun ⟨b, ⟨s, hs⟩, ⟨g, hg⟩⟩ =>
          ⟨Fin.cons (α := fun _ => Mask w × Mask w) (s, b) g, by
            dsimp only [independent]
            rw [Fin.cons_zero, Fin.tail_cons]
            exact ⟨hs, hg⟩⟩
        left_inv := fun ⟨f, _⟩ => Subtype.ext (funext fun i =>
          Fin.cases (by simp) (fun j => by simp [Fin.tail]) i)
        right_inv := fun ⟨b, ⟨s, hs⟩, ⟨g, hg⟩⟩ => by
          refine Sigma.ext (by simp) ?_
          have htail : Fin.tail (Fin.cons (α := fun _ => Mask w × Mask w) (s, b) g) = g := by simp
          exact heq_of_eq (Prod.ext (Subtype.ext rfl) (Subtype.ext htail)) }
    rw [Nat.card_congr e, Nat.card_sigma]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.card_prod, ih b]
    rfl

private def bitMask (m : Fin 16) : Mask 4 :=
  Finset.univ.filter fun i : Fin 4 => (m.val >>> i.val) % 2 = 1

private def toBits (s : Mask 4) : Fin 16 :=
  ⟨∑ i ∈ s, 2 ^ i.val, by
    have h1 : ∑ i ∈ s, 2 ^ i.val ≤ ∑ i : Fin 4, 2 ^ i.val :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h2 : ∑ i : Fin 4, 2 ^ i.val = 15 := by decide
    omega⟩

private lemma bitMask_toBits (s : Mask 4) : bitMask (toBits s) = s := by
  revert s; decide

private lemma toBits_bitMask (m : Fin 16) : toBits (bitMask m) = m := by
  revert m; decide

private def maskEquiv : Fin 16 ≃ Mask 4 where
  toFun := bitMask
  invFun := toBits
  left_inv := toBits_bitMask
  right_inv := bitMask_toBits

private lemma maskEquiv_zero : maskEquiv 0 = ∅ := by decide

private instance {w : ℕ} (a s b : Mask w) : Decidable (rowOK a s b) := by
  unfold rowOK
  infer_instance

private def rowOKBits (a s b : Fin 16) : Bool :=
  (a.val &&& b.val == 0) &&
  (s.val &&& a.val == 0) &&
  (s.val &&& b.val == 0) &&
  (s.val &&& 8 == 0) &&
  ((s.val <<< 1) &&& (a.val ||| b.val ||| s.val) == 0)

private lemma rowOKBits_iff (a s b : Fin 16) :
    rowOKBits a s b = true ↔ rowOK (bitMask a) (bitMask s) (bitMask b) := by
  revert a s b
  decide

private def T4 : Matrix (Fin 16) (Fin 16) ℕ :=
  fun a b => (Finset.univ.filter fun s : Fin 16 => rowOKBits a s b = true).card

private lemma transfer4_eq (a b : Fin 16) :
    transfer 4 (maskEquiv a) (maskEquiv b) = T4 a b := by
  unfold transfer T4
  have he : {s : Mask 4 // rowOK (maskEquiv a) s (maskEquiv b)} ≃
      {s : Fin 16 // rowOKBits a s b = true} :=
    { toFun := fun ⟨s, hs⟩ =>
        ⟨maskEquiv.symm s, (rowOKBits_iff a (maskEquiv.symm s) b).mpr (by
          change rowOK (bitMask a) (bitMask (toBits s)) (bitMask b)
          rw [bitMask_toBits]
          exact hs)⟩
      invFun := fun ⟨s, hs⟩ =>
        ⟨maskEquiv s, (rowOKBits_iff a s b).mp hs⟩
      left_inv := fun ⟨s, _⟩ => by simp
      right_inv := fun ⟨s, _⟩ => by simp }
  rw [Nat.card_congr he, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma transfer4_pow_eq : ∀ k (a b : Fin 16),
    (transfer 4 ^ k) (maskEquiv a) (maskEquiv b) = (T4 ^ k) a b := by
  intro k
  induction k with
  | zero =>
    intro a b
    simp [Matrix.one_apply, maskEquiv.injective.eq_iff]
  | succ k ih =>
    intro a b
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    rw [← Fintype.sum_equiv maskEquiv (fun c => T4 a c * (T4 ^ k) c b)
      (fun m => transfer 4 (maskEquiv a) m * (transfer 4 ^ k) m (maskEquiv b))]
    intro c
    rw [transfer4_eq, ih]

private def stepVec (v : Fin 16 → ℕ) : Fin 16 → ℕ :=
  fun i => ∑ j : Fin 16, T4 i j * v j

private lemma pow_mulVec_eq (k : ℕ) (v : Fin 16 → ℕ) :
    (T4 ^ k).mulVec v = stepVec^[k] v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
    ext i
    rfl

private lemma T4_pow6_zero_zero : (T4 ^ 6) 0 0 = 1453535 := by
  have h1 : (T4 ^ 6) 0 0 = (T4 ^ 6).mulVec (fun j => if j = 0 then 1 else 0) 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [h1, pow_mulVec_eq]
  decide

end OMA_mo_275186

theorem OMA.solution : type_of% @OMA.S_mo_275186.main := by
  refine ⟨fun w h => OMA_mo_275186.card_independent_eq w h ∅, ?_⟩
  rw [OMA_mo_275186.card_independent_eq 4 6 ∅, ← OMA_mo_275186.maskEquiv_zero,
    OMA_mo_275186.transfer4_pow_eq, OMA_mo_275186.T4_pow6_zero_zero]
