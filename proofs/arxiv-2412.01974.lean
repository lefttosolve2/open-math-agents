import OMAStatements.S_arxiv_2412_01974
import Mathlib

open OMA.S_arxiv_2412_01974
open Filter

lemma iter_idem {α : Type} [Fintype α] (f : α → α) (a : α) :
    f^[(Fintype.card α).factorial] (f^[(Fintype.card α).factorial] a) = f^[(Fintype.card α).factorial] a := by
  set n := Fintype.card α
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => f^[k.val] a)
    (by simp [n])
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  set p := j.val - i.val with hp
  have hp0 : 0 < p := by omega
  have hpn : p ≤ n := by omega
  have hin : i.val ≤ n := by omega
  -- periodicity from i on
  have per : ∀ m, i.val ≤ m → f^[m + p] a = f^[m] a := by
    intro m hm
    have : m + p = (m - i.val) + j.val := by omega
    rw [this, Function.iterate_add_apply, ← heq, ← Function.iterate_add_apply]
    congr 1; omega
  have per' : ∀ t m, i.val ≤ m → f^[m + t * p] a = f^[m] a := by
    intro t; induction t with
    | zero => intro m _; simp
    | succ t ih =>
      intro m hm
      rw [show m + (t + 1) * p = (m + t * p) + p by ring, per _ (by omega), ih m hm]
  have hdvd : p ∣ n.factorial := Nat.dvd_factorial hp0 hpn
  obtain ⟨t, ht⟩ := hdvd
  rw [← Function.iterate_add_apply]
  have hle : i.val ≤ n.factorial := le_trans hin (Nat.self_le_factorial n)
  rw [show n.factorial + n.factorial = n.factorial + t * p by rw [ht]; ring]
  exact per' t _ hle

lemma nonempty_of_growing {α : Type} (φ : α → List α) (h : IsGrowing φ) (a : α) : φ a ≠ [] := by
  intro h0
  have hz : ∀ n, 1 ≤ n → substPow φ n a = [] := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [substPow, substWord, h0]
      · rw [substPow, Function.iterate_succ_apply'] at *
        rw [ih hpos]; simp [substWord]
  have := (h a).eventually (eventually_ge_atTop 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp this
  have := hN (N + 1) (by omega)
  rw [hz (N + 1) (by omega)] at this
  simp at this

lemma head_word {α : Type} (φ : α → List α) (hne : ∀ a, φ a ≠ []) (b : α) (w : List α) :
    (substWord φ (b :: w)).head? = (φ b).head? := by
  simp only [substWord, List.flatMap_cons]
  obtain ⟨c, l, hc⟩ := List.exists_cons_of_ne_nil (hne b)
  rw [hc]; simp

lemma head_pow {α : Type} (φ : α → List α) (hne : ∀ a, φ a ≠ []) (n : ℕ) (a : α) :
    ∃ w, substPow φ n a = (Nat.iterate (fun c => (φ c).headD c) n a) :: w := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    simp only [substPow] at hw ⊢
    rw [Function.iterate_succ_apply', hw, Function.iterate_succ_apply']
    set b := (fun c => (φ c).headD c)^[n] a
    obtain ⟨c, l, hc⟩ := List.exists_cons_of_ne_nil (hne b)
    refine ⟨l ++ w.flatMap φ, ?_⟩
    simp only [substWord, List.flatMap_cons, hc]
    simp

lemma rev_pow {α : Type} (φ : α → List α) (n : ℕ) (a : α) :
    (substPow φ n a).reverse = substPow (fun c => (φ c).reverse) n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [substPow] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [substWord, List.reverse_flatMap]
    rfl

theorem X_main :
    ∀ (α : Type) [Fintype α] (φ : α → List α), IsGrowing φ →
      IsAmbiIdempotent (substPow φ (Fintype.card α).factorial) := by
  intro α _ φ hg
  have hne := nonempty_of_growing φ hg
  have hne' : ∀ c, (φ c).reverse ≠ [] := fun c => by simpa using hne c
  have key : ∀ (ψ : α → List α) (hψ : ∀ c, ψ c ≠ []) (a b : α),
      (substPow ψ (Fintype.card α).factorial a).head? = some b →
      (substPow ψ (Fintype.card α).factorial b).head? = some b := by
    intro ψ hψ a b hab
    obtain ⟨w, hw⟩ := head_pow ψ hψ (Fintype.card α).factorial a
    obtain ⟨w', hw'⟩ := head_pow ψ hψ (Fintype.card α).factorial b
    rw [hw] at hab
    simp only [List.head?_cons, Option.some.injEq] at hab
    rw [hw', ← hab, iter_idem]
    simp
  intro a
  refine ⟨fun b hb => key φ hne a b hb, fun c hc => ?_⟩
  rw [← List.head?_reverse, rev_pow] at hc ⊢
  exact key _ hne' a c hc


theorem OMA.solution : type_of% @OMA.S_arxiv_2412_01974.main := X_main
