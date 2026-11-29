import OMAStatements.S_oeis_a327551
import Mathlib

namespace OMA.A327551Proof

open Equiv Perm OMA.S_oeis_a327551


lemma semi {α β : Type*} [Finite α] [Finite β] (p : Perm α) (q : Perm β) (φ : α → β)
    (h : ∀ x, φ (p x) = q (φ x)) (x y : α) (hxy : SameCycle p x y) :
    SameCycle q (φ x) (φ y) := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  have : ∀ k : ℕ, φ ((p ^ k) x) = (q ^ k) (φ x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, h, ih, pow_succ', Perm.mul_apply]
  rw [this]
  exact sameCycle_pow_right.2 (SameCycle.refl _ _)

lemma semi_iff {α β : Type*} [Finite α] [Finite β] (p : Perm α) (q : Perm β) (φ : α ≃ β)
    (h : ∀ x, φ (p x) = q (φ x)) (x y : α) : SameCycle p x y ↔ SameCycle q (φ x) (φ y) := by
  refine ⟨semi p q φ h x y, fun hq => ?_⟩
  have h' : ∀ z, φ.symm (q z) = p (φ.symm z) := by
    intro z
    apply φ.injective
    rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simpa using semi q p φ.symm h' _ _ hq

lemma oc_pow {γ : Type*} (h : Perm γ) (k : ℕ) (o : Option γ) :
    ((optionCongr h) ^ k) o = Option.map (h ^ k) o := by
  induction k generalizing o with
  | zero => cases o <;> simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    cases o <;> simp [pow_succ', Perm.mul_apply]

lemma oc_some {γ : Type*} [Finite γ] (h : Perm γ) (x y : γ) :
    SameCycle (optionCongr h) (some x) (some y) ↔ SameCycle h x y := by
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    rw [oc_pow] at hk
    simp at hk
    rw [← hk]
    exact sameCycle_pow_right.2 (SameCycle.refl _ _)
  · intro hs
    exact semi h (optionCongr h) some (fun z => by simp) x y hs

lemma oc_none {γ : Type*} [Finite γ] (h : Perm γ) (o : Option γ)
    (hs : SameCycle (optionCongr h) none o) : o = none := by
  obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
  rw [oc_pow] at hk
  simpa using hk.symm

lemma card_oc {γ : Type*} [Fintype γ] [DecidableEq γ] (h : Perm γ)
    [DecidableRel (SameCycle.setoid h).r] [DecidableRel (SameCycle.setoid (optionCongr h)).r] :
    Fintype.card (Quotient (SameCycle.setoid (optionCongr h))) =
      Fintype.card (Quotient (SameCycle.setoid h)) + 1 := by
  let g : Option (Quotient (SameCycle.setoid h)) → Quotient (SameCycle.setoid (optionCongr h)) :=
    fun o => match o with
      | none => Quotient.mk _ none
      | some q => Quotient.map' some (fun x y hxy => (oc_some h x y).2 hxy) q
  have hg : Function.Bijective g := by
    constructor
    · rintro (_ | q₁) (_ | q₂) he
      · rfl
      · induction q₂ using Quotient.inductionOn with
        | h y =>
          have := oc_none h (some y) (Quotient.exact he)
          simp at this
      · induction q₁ using Quotient.inductionOn with
        | h y =>
          have := oc_none h (some y) (SameCycle.symm (Quotient.exact he))
          simp at this
      · induction q₁ using Quotient.inductionOn with
        | h x =>
        induction q₂ using Quotient.inductionOn with
        | h y =>
          have := Quotient.exact he
          exact congrArg some (Quotient.sound ((oc_some h x y).1 this))
    · intro q
      induction q using Quotient.inductionOn with
      | h o =>
        cases o with
        | none => exact ⟨none, rfl⟩
        | some x => exact ⟨some (Quotient.mk _ x), rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective g hg), Fintype.card_option]

/-- positions `0..2m` of `Fin (2(m+1))` are residues mod `2m+1`; position `2m+1` is `none`. -/
def φ (m : ℕ) : Fin (2 * (m + 1)) ≃ Option (ZMod (2 * m + 1)) where
  toFun x := if x.val < 2 * m + 1 then some (x.val : ZMod (2 * m + 1)) else none
  invFun o := match o with
    | none => ⟨2 * m + 1, by omega⟩
    | some z => ⟨z.val, by have := ZMod.val_lt z; omega⟩
  left_inv x := by
    by_cases hx : x.val < 2 * m + 1
    · simp only [if_pos hx]
      ext
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
    · simp only [if_neg hx]
      ext
      simp only
      omega
  right_inv o := by
    cases o with
    | none => simp
    | some z => simp [ZMod.val_lt z]

lemma double_apply (m : ℕ) (z : ZMod (2 * m + 1)) : double m z = 2 * z := by
  simp [double, Units.smul_def, ZMod.coe_unitOfCoprime]

lemma shuffle_semi (m : ℕ) (x : Fin (2 * (m + 1))) :
    φ m (shuffle (m + 1) x) = optionCongr (double m)⁻¹ (φ m x) := by
  by_cases hx : x.val < 2 * m + 1
  · have hp : (shuffle (m + 1) x).val < 2 * m + 1 := by
      simp only [shuffle, Equiv.coe_fn_mk]; split_ifs <;> omega
    simp only [φ, Equiv.coe_fn_mk, if_pos hx, if_pos hp, optionCongr_apply, Option.map_some]
    congr 1
    rw [Perm.eq_inv_iff_eq, double_apply]
    have h2 : 2 * (shuffle (m + 1) x).val = x.val ∨ 2 * (shuffle (m + 1) x).val = x.val + (2 * m + 1) := by
      simp only [shuffle, Equiv.coe_fn_mk]
      split_ifs <;> omega
    have key : ((2 * (shuffle (m + 1) x).val : ℕ) : ZMod (2 * m + 1)) = (x.val : ZMod (2 * m + 1)) := by
      rcases h2 with h2 | h2
      · rw [h2]
      · rw [h2, Nat.cast_add, ZMod.natCast_self, add_zero]
    push_cast at key
    exact key
  · have hp : ¬ (shuffle (m + 1) x).val < 2 * m + 1 := by
      simp only [shuffle, Equiv.coe_fn_mk]; split_ifs <;> omega
    simp only [φ, Equiv.coe_fn_mk]
    rw [if_neg hx, if_neg hp]
    rfl

instance instDecSC {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) :
    DecidableRel (SameCycle.setoid f).r :=
  fun x y => inferInstanceAs (Decidable (SameCycle f x y))

lemma a_eq (m : ℕ) : a (m + 1) = A081844 m + 1 := by
  calc a (m + 1) = Fintype.card (Quotient (SameCycle.setoid (optionCongr (double m)⁻¹))) :=
        Fintype.card_congr (Quotient.congr (rb := SameCycle.setoid (optionCongr (double m)⁻¹))
          (φ m) (fun x y => semi_iff _ _ (φ m) (shuffle_semi m) x y))
    _ = Fintype.card (Quotient (SameCycle.setoid (double m)⁻¹)) + 1 := card_oc _
    _ = A081844 m + 1 := by
        congr 1
        exact Fintype.card_congr (Quotient.congr (Equiv.refl _) (fun x y => sameCycle_inv))

lemma double_fix (m : ℕ) (x : ZMod (2 * m + 1)) (h : SameCycle (double m) x 0) : x = 0 := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have h0 : ((double m) ^ k) 0 = 0 :=
    Perm.pow_apply_eq_self_of_apply_eq_self (by simp [double_apply]) k
  exact ((double m) ^ k).injective (hk.trans h0.symm)

lemma A081844_eq (m : ℕ) : A081844 m = A006694 m + 1 := by
  unfold A081844 A006694
  rw [← Finset.card_univ, ← Finset.image_univ_of_surjective (Quotient.mk_surjective (s := _))]
  have hu : (Finset.univ : Finset (ZMod (2 * m + 1))) =
      insert 0 (Finset.univ.filter (fun x : ZMod (2 * m + 1) => x ≠ 0)) := by
    ext x; by_cases hx : x = 0 <;> simp [hx]
  rw [hu, Finset.image_insert, Finset.card_insert_of_notMem]
  · congr 3
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  rw [Finset.mem_image]
  rintro ⟨x, hx, he⟩
  simp only [Finset.mem_filter] at hx
  exact hx.2 (double_fix m x (Quotient.exact he))


theorem main' : ∀ n : ℕ, 1 ≤ n → a n = A006694 (n - 1) + 2 ∧ a n = A081844 (n - 1) + 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [a_eq, A081844_eq]
  omega

end OMA.A327551Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a327551.main := OMA.A327551Proof.main'
