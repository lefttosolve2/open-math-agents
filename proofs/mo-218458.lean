import OMAStatements.S_mo_218458
import Mathlib

open FirstOrder
open scoped FirstOrder Cardinal

namespace OMA.Mo218458

lemma evalAt_empty_iff [Language.empty.Structure ℕ] {A : Set ℕ} (hA : A = ∅)
    (ψ : Language.empty.Formula (Option A)) (x y : ℕ) :
    OMA.S_mo_218458.evalAt ψ x ↔ OMA.S_mo_218458.evalAt ψ y := by
  unfold OMA.S_mo_218458.evalAt
  have hcomp : (fun a : Option A => a.elim y Subtype.val) =
      (Equiv.swap x y) ∘ (fun a : Option A => a.elim x Subtype.val) := by
    ext a
    rcases a with _ | ⟨val, hval⟩
    · simp [Equiv.swap_apply_left]
    · rw [hA] at hval
      exact False.elim hval
  rw [hcomp]
  exact (Language.StrongHomClass.realize_formula (L := Language.empty) (Equiv.swap x y) ψ).symm

lemma realized_bot_eq_empty (M : Type) [Language.empty.Structure M] :
    OMA.S_mo_218458.realized (L := Language.empty) (⊥ : Language.empty.Formula Unit) M = ∅ := by
  ext x
  simp [OMA.S_mo_218458.realized, Language.Formula.Realize]

lemma chainCondition_nat [Language.empty.Structure ℕ] :
    OMA.S_mo_218458.ChainCondition (L := Language.empty)
      (⊥ : Language.empty.Formula Unit) (∅ : Finset ℕ) := by
  intro n chain hdef h0 hlast
  have h0_empty : chain 0 = ∅ := by
    rw [h0, realized_bot_eq_empty]
  have hset_dich : ∀ i : Fin (n + 1), chain i = ∅ ∨ chain i = Set.univ := by
    intro i
    obtain ⟨ψ, hψ⟩ := hdef i
    by_cases hne : ∃ x : ℕ, OMA.S_mo_218458.evalAt ψ x
    · right
      obtain ⟨x₀, hx₀⟩ := hne
      rw [hψ]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (evalAt_empty_iff (by simp) ψ x₀ y).mp hx₀
    · left
      push Not at hne
      rw [hψ]
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact hne y
  have hex : ∃ k : ℕ, ∃ hk : k < n + 1, chain ⟨k, hk⟩ = Set.univ :=
    ⟨n, Nat.lt_succ_self n, by simpa [Fin.last] using hlast⟩
  classical
  let k₀ := Nat.find hex
  have hk₀_spec : ∃ hk : k₀ < n + 1, chain ⟨k₀, hk⟩ = Set.univ := Nat.find_spec hex
  obtain ⟨hk₀_lt, hk₀_eq⟩ := hk₀_spec
  have hk₀_ne0 : k₀ ≠ 0 := by
    intro hzero
    have heq : (⟨k₀, hk₀_lt⟩ : Fin (n + 1)) = 0 := Fin.ext hzero
    rw [heq, h0_empty] at hk₀_eq
    have : (0 : ℕ) ∈ (∅ : Set ℕ) := by rw [hk₀_eq]; trivial
    exact this
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_ne0
  have hi_lt : i < n := by omega
  let fi : Fin n := ⟨i, hi_lt⟩
  have hsucc : chain fi.succ = Set.univ := by
    have hfin : fi.succ = ⟨k₀, hk₀_lt⟩ := Fin.ext (by simp [fi, hi])
    rw [hfin, hk₀_eq]
  have hcast_ne : chain fi.castSucc ≠ Set.univ := by
    intro heq
    have hmin := Nat.find_min hex (show i < k₀ by omega)
    exact hmin ⟨by omega, by simpa [fi] using heq⟩
  have hcast_empty : chain fi.castSucc = ∅ := by
    rcases hset_dich fi.castSucc with h | h
    · exact h
    · exact False.elim (hcast_ne h)
  refine ⟨fi, Set.univ, Set.infinite_univ, ?_, ?_⟩
  · rw [hsucc]
  · intro x _ y _ φ
    have hA : chain fi.castSucc ∪ ((∅ : Finset ℕ) : Set ℕ) = ∅ := by
      rw [hcast_empty]; simp
    exact evalAt_empty_iff hA φ x y

end OMA.Mo218458

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218458.main) := by
  intro hmain
  have hex : ∃ (M : Type) (str : Language.empty.Structure M),
      letI := str
      (M ⊨ (∅ : Language.empty.Theory)) ∧
        OMA.S_mo_218458.ChainCondition (⊥ : Language.empty.Formula Unit) (∅ : Finset M) := by
    refine ⟨ℕ, Language.emptyStructure, ?_⟩
    letI : Language.empty.Structure ℕ := Language.emptyStructure
    exact ⟨⟨fun _ h => False.elim h⟩, OMA.Mo218458.chainCondition_nat⟩
  rcases hmain Language.empty (∅ : Language.empty.Theory)
      (⊥ : Language.empty.Formula Unit) hex ℵ₀ ℵ₀ le_rfl le_rfl with
    ⟨M', str', _, _, hcard⟩
  let _ := str'
  have hbot := @OMA.Mo218458.realized_bot_eq_empty M' str'
  rw [hbot, Cardinal.mk_eq_zero] at hcard
  exact Cardinal.aleph0_ne_zero hcard.symm
