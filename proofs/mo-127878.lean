import OMAStatements.S_mo_127878
import Mathlib

namespace OMA.P127878

open FreeGroup

abbrev Al (k : ℕ) := Fin k × Bool

def T (k n : ℕ) := {L : List (Al k) // FreeGroup.IsReduced L ∧ L.length = n}

instance (k n : ℕ) : Finite (T k n) :=
  haveI := (List.finite_length_eq (Al k) n).to_subtype
  Finite.of_injective (fun L : T k n => (⟨L.1, L.2.2⟩ : {l : List (Al k) | l.length = n})) (by
    intro a b h
    apply Subtype.ext
    simpa using congrArg Subtype.val h)

noncomputable def stepEquiv (k n : ℕ) : (Σ M : T k n, {b : Al k // FreeGroup.IsReduced (b :: M.1)}) ≃ T k (n + 1) :=
  Equiv.ofBijective (fun p => ⟨p.2.1 :: p.1.1, p.2.2, by simp [p.1.2.2]⟩) (by
    constructor
    · rintro ⟨M, b⟩ ⟨M', b'⟩ h
      have h' := congrArg Subtype.val h
      simp only [List.cons.injEq] at h'
      obtain ⟨h1, h2⟩ := h'
      have hM : M = M' := Subtype.ext h2
      subst hM
      have : b = b' := Subtype.ext h1
      subst this
      rfl
    · rintro ⟨L, hL, hlen⟩
      cases L with
      | nil => simp at hlen
      | cons b M =>
        have hM : FreeGroup.IsReduced M := List.IsChain.tail hL
        have hl : M.length = n := by simpa using hlen
        exact ⟨⟨⟨M, hM, hl⟩, ⟨b, hL⟩⟩, rfl⟩)

lemma fib_zero (k : ℕ) (M : T k 0) : Nat.card {b : Al k // FreeGroup.IsReduced (b :: M.1)} = 2 * k := by
  obtain ⟨L, hL, hlen⟩ := M
  have : L = [] := List.length_eq_zero_iff.1 hlen
  subst this
  have : Nat.card {b : Al k // FreeGroup.IsReduced (b :: ([] : List (Al k)))} = Nat.card (Al k) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun b => FreeGroup.IsReduced.singleton))
  rw [this, Nat.card_prod]
  simp [mul_comm]

lemma fib_succ (k n : ℕ) (M : T k (n + 1)) :
    Nat.card {b : Al k // FreeGroup.IsReduced (b :: M.1)} = 2 * k - 1 := by
  obtain ⟨L, hL, hlen⟩ := M
  cases L with
  | nil => simp at hlen
  | cons m M' =>
    have e : {b : Al k // FreeGroup.IsReduced (b :: m :: M')} ≃ {b : Al k // b ≠ (m.1, !m.2)} :=
      Equiv.subtypeEquivRight (fun b => by
        rw [FreeGroup.isReduced_cons_cons]
        simp only [hL, and_true]
        obtain ⟨b1, b2⟩ := b
        obtain ⟨m1, m2⟩ := m
        simp only [ne_eq, Prod.mk.injEq, not_and]
        cases b2 <;> cases m2 <;> simp)
    rw [Nat.card_congr e]
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    have h : Fintype.card (Al k) = 2 * k := by simp [mul_comm]
    have h1 : Fintype.card {b : Al k // b = (m.1, !m.2)} = 1 := by simp
    omega

lemma card_T_succ (k n : ℕ) : Nat.card (T k (n + 1)) =
    (if n = 0 then 2 * k else 2 * k - 1) * Nat.card (T k n) := by
  rw [← Nat.card_congr (stepEquiv k n)]
  haveI : Fintype (T k n) := Fintype.ofFinite _
  rw [Nat.card_sigma]
  rcases n with _ | n
  · simp only [if_true]
    rw [Finset.sum_congr rfl (fun M _ => fib_zero k M)]
    simp [Nat.card_eq_fintype_card, mul_comm]
  · simp only [Nat.succ_ne_zero, if_false]
    rw [Finset.sum_congr rfl (fun M _ => fib_succ k n M)]
    simp [Nat.card_eq_fintype_card, mul_comm]

lemma card_T_zero (k : ℕ) : Nat.card (T k 0) = 1 := by
  have : Unique (T k 0) :=
    { default := ⟨[], FreeGroup.IsReduced.nil, rfl⟩
      uniq := fun ⟨L, hL, hlen⟩ => by
        apply Subtype.ext
        exact List.length_eq_zero_iff.1 hlen }
  exact Nat.card_unique

lemma card_T (k n : ℕ) : Nat.card (T k (n + 1)) = 2 * k * (2 * k - 1) ^ n := by
  induction n with
  | zero => rw [card_T_succ]; simp [card_T_zero]
  | succ n ih => rw [card_T_succ, ih]; simp [pow_succ]; ring

lemma ncard_eq (k n : ℕ) : Set.ncard {g : FreeGroup (Fin k) | g.norm = n} = Nat.card (T k n) := by
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun g => ⟨g.1.toWord, FreeGroup.isReduced_toWord, g.2⟩) ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    exact FreeGroup.toWord_injective (congrArg Subtype.val h)
  · rintro ⟨L, hL, hlen⟩
    refine ⟨⟨FreeGroup.mk L, ?_⟩, ?_⟩
    · show (FreeGroup.mk L).toWord.length = n
      rw [FreeGroup.toWord_mk, hL.reduce_eq, hlen]
    · apply Subtype.ext
      show (FreeGroup.mk L).toWord = L
      rw [FreeGroup.toWord_mk, hL.reduce_eq]

end OMA.P127878

open OMA.P127878 in
theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  intro k n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [ncard_eq, card_T]
  simp
