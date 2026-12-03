import OMAStatements.S_arxiv_2412_01974
import Mathlib

open OMA.S_arxiv_2412_01974

namespace OMA.P_arxiv_2412_01974

theorem iter_idem {X : Type*} [Fintype X] (f : X → X) (x : X) :
    f^[(Fintype.card X).factorial] (f^[(Fintype.card X).factorial] x) =
      f^[(Fintype.card X).factorial] x := by
  set r := (Fintype.card X).factorial with hr
  have hpig : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card X ∧ f^[i] x = f^[j] x := by
    obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card X + 1) => f^[k.val] x) (by simp)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, by omega, he⟩
    · exact ⟨b, a, h, by omega, he.symm⟩
  obtain ⟨i, j, hij, hj, he⟩ := hpig
  set p := j - i with hp
  have step : ∀ m, i ≤ m → f^[m + p] x = f^[m] x := by
    intro m hm
    have h1 : m + p = (m - i) + j := by omega
    have h2 : m = (m - i) + i := by omega
    rw [h1, Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, ← h2]
  have steps : ∀ q m, i ≤ m → f^[m + q * p] x = f^[m] x := by
    intro q
    induction q with
    | zero => intro m _; simp
    | succ q ih =>
      intro m hm
      rw [show m + (q + 1) * p = (m + q * p) + p by ring, step _ (by omega), ih m hm]
  have hpd : p ∣ r := Nat.dvd_factorial (by omega) (by omega)
  have hir : i ≤ r := le_trans (by omega) (Nat.self_le_factorial _)
  obtain ⟨q, hq⟩ := hpd
  rw [← Function.iterate_add_apply]
  calc f^[r + r] x = f^[r + q * p] x := by rw [mul_comm q p, ← hq]
    _ = f^[r] x := steps q r hir

theorem nonempty_of_growing {α : Type*} (φ : α → List α) (hg : IsGrowing φ) (a : α) :
    φ a ≠ [] := by
  intro h
  have hz : ∀ n, (substWord φ)^[n] [] = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply]; simpa [substWord] using ih
  have h0 : ∀ n, (substPow φ (n + 1) a).length = 0 := by
    intro n
    unfold substPow
    rw [Function.iterate_succ_apply]
    have : substWord φ [a] = [] := by simp [substWord, h]
    rw [this, hz]; rfl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((hg a).eventually_ge_atTop 1)
  have := hN (N + 1) (by omega)
  rw [h0] at this
  omega

theorem head_pow {α : Type*} (φ : α → List α) (hne : ∀ a, φ a ≠ []) :
    ∀ n a, (substPow φ n a).head? = some ((fun b => (φ b).head (hne b))^[n] a) := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    have e : substPow φ (n + 1) a = substWord φ (substPow φ n a) := by
      unfold substPow; rw [Function.iterate_succ_apply']
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 (ih a)
    rw [e, ht, Function.iterate_succ_apply']
    simp only [substWord, List.flatMap_cons]
    rw [List.head?_append_of_ne_nil _ (hne _), List.head?_eq_some_head (hne _)]

theorem last_pow {α : Type*} (φ : α → List α) (hne : ∀ a, φ a ≠ []) :
    ∀ n a, (substPow φ n a).getLast? = some ((fun b => (φ b).getLast (hne b))^[n] a) := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    have e : substPow φ (n + 1) a = substWord φ (substPow φ n a) := by
      unfold substPow; rw [Function.iterate_succ_apply']
    obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.1 (ih a)
    rw [e, ht, Function.iterate_succ_apply']
    simp only [substWord, List.flatMap_append, List.flatMap_singleton]
    rw [List.getLast?_append_of_ne_nil _ (hne _), List.getLast?_eq_some_getLast (hne _)]

end OMA.P_arxiv_2412_01974

open OMA.P_arxiv_2412_01974 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_01974.main := by
  intro α _ φ hg
  have hne := nonempty_of_growing φ hg
  intro a
  constructor
  · intro b hb
    rw [head_pow φ hne] at hb ⊢
    rw [← Option.some_inj.1 hb, iter_idem]
  · intro c hc
    rw [last_pow φ hne] at hc ⊢
    rw [← Option.some_inj.1 hc, iter_idem]
