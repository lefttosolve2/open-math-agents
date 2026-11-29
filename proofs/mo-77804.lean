import OMAStatements.S_mo_77804
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation

/-!
# Maximal number of edges in a DAG with bounded out-degree

We prove `OMA.S_mo_77804.main`: for `k ≤ N`, the maximum number of edges in a directed acyclic
graph on `N` vertices with every out-degree at most `k` is `k * (N - k) + k * (k - 1) / 2`.

- Lower bound: orient edges from `i` to `j` whenever `j < i` and `i - j ≤ k`. This graph is
  acyclic because every edge strictly decreases vertex index, and vertex `i` has out-degree
  `min k i`.
- Upper bound: every finite DAG admits a topological ordering `σ : Equiv.Perm (Fin N)` such that
  `(σ i, σ j) ∈ E` implies `j < i`. Hence vertex `σ i` has out-degree at most `min k i`.
- Summing `min k i` over `i : Fin N` yields `k * (N - k) + k * (k - 1) / 2`.
-/

namespace OMA.S_mo_77804

private lemma sum_min_fin (N k : ℕ) (hk : k ≤ N) :
    ∑ i : Fin N, min k i.val = k * (N - k) + k * (k - 1) / 2 := by
  induction N with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ n ih =>
    by_cases hkn : k ≤ n
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, min_eq_left hkn]
      rw [ih hkn]
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, mul_add, mul_one]
      omega
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hmin : ∀ i : Fin (n + 1), min (n + 1) i.val = i.val := fun i =>
        min_eq_right (le_of_lt i.isLt)
      simp_rw [hmin]
      rw [Fin.sum_univ_eq_sum_range (fun x => x) (n + 1), Finset.sum_range_id]
      simp

private lemma card_eq_sum_outdeg (N : ℕ) (E : Finset (Fin N × Fin N)) :
    E.card = ∑ v : Fin N, (E.filter (fun e => e.1 = v)).card := by
  simpa using Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)

private lemma exists_sink {m : ℕ} (E : Finset (Fin (m + 1) × Fin (m + 1)))
    (hacyc : IsAcyclic (m + 1) E) :
    ∃ v₀ : Fin (m + 1), ∀ w : Fin (m + 1), (v₀, w) ∉ E := by
  by_contra hno
  push Not at hno
  choose f hf using hno
  have hiter : ∀ (d : ℕ) (x : Fin (m + 1)),
      Relation.TransGen (fun a b => (a, b) ∈ E) x (f^[d + 1] x) := by
    intro d
    induction d with
    | zero =>
      intro x
      exact Relation.TransGen.single (hf x)
    | succ d ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact Relation.TransGen.tail (ih x) (hf _)
  let x₀ : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  let g : Fin (m + 2) → Fin (m + 1) := fun i => f^[i.val] x₀
  have hcard : Fintype.card (Fin (m + 1)) < Fintype.card (Fin (m + 2)) := by simp
  obtain ⟨i, j, hij, hge⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hlt : ∃ a b : Fin (m + 2), a.val < b.val ∧ g a = g b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact ⟨i, j, h, hge⟩
    · exact ⟨j, i, h, hge.symm⟩
  obtain ⟨a, b, hab, hgab⟩ := hlt
  have hstep := hiter (b.val - a.val - 1) (f^[a.val] x₀)
  have hadd : b.val - a.val - 1 + 1 + a.val = b.val := by omega
  rw [← Function.iterate_add_apply, hadd] at hstep
  have hga : f^[b.val] x₀ = f^[a.val] x₀ := hgab.symm
  rw [hga] at hstep
  exact hacyc (f^[a.val] x₀) hstep

private def liftPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · rfl
    · intro i
      simp
  right_inv x := by
    refine Fin.cases ?_ ?_ x
    · rfl
    · intro i
      simp

private lemma exists_topo_order :
    ∀ (N : ℕ) (E : Finset (Fin N × Fin N)), IsAcyclic N E →
      ∃ σ : Equiv.Perm (Fin N), ∀ i j : Fin N, (σ i, σ j) ∈ E → j.val < i.val := by
  intro N
  induction N with
  | zero =>
    intro E _
    exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro E hacyc
    obtain ⟨v₀, hv₀⟩ := exists_sink E hacyc
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 v₀
    let E' : Finset (Fin m × Fin m) :=
      Finset.univ.filter (fun p => (τ p.1.succ, τ p.2.succ) ∈ E)
    have hacyc' : IsAcyclic m E' := by
      have hlift : ∀ a b : Fin m,
          Relation.TransGen (fun x y => (x, y) ∈ E') a b →
          Relation.TransGen (fun x y => (x, y) ∈ E) (τ a.succ) (τ b.succ) := by
        intro a b h
        induction h with
        | single hab =>
          simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at hab
          exact Relation.TransGen.single hab
        | tail _ hbc ih' =>
          simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at hbc
          exact Relation.TransGen.tail ih' hbc
      intro v hv
      exact hacyc (τ v.succ) (hlift v v hv)
    obtain ⟨σ', hσ'⟩ := ih E' hacyc'
    refine ⟨(liftPerm σ').trans τ, ?_⟩
    intro i j hij
    refine Fin.cases ?_ ?_ i hij
    · intro h0
      have h0' : ((liftPerm σ').trans τ) 0 = v₀ := by
        simp [liftPerm, τ]
      rw [h0'] at h0
      exact False.elim (hv₀ _ h0)
    · intro i' hi'
      refine Fin.cases ?_ ?_ j hi'
      · intro _
        exact Nat.zero_lt_succ i'.val
      · intro j' hj'
        have hmem : (σ' i', σ' j') ∈ E' := by
          simp only [E', Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [liftPerm] using hj'
        exact Nat.succ_lt_succ (hσ' i' j' hmem)

private lemma lower_bound (N k : ℕ) (hk : k ≤ N) :
    k * (N - k) + k * (k - 1) / 2 ∈
      {m : ℕ | ∃ E : Finset (Fin N × Fin N), IsAcyclic N E ∧ OutDegLe N k E ∧ E.card = m} := by
  let E₀ : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun e => e.2.val < e.1.val ∧ e.1.val - e.2.val ≤ k)
  have hdeg : ∀ v : Fin N, (E₀.filter (fun e => e.1 = v)).card = min k v.val := by
    intro v
    have hbij : (E₀.filter (fun e => e.1 = v)).card = (Finset.Ico (v.val - k) v.val).card := by
      refine Finset.card_bij (fun e _ => e.2.val) ?_ ?_ ?_
      · intro e he
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he
        rw [Finset.mem_Ico]
        omega
      · intro e₁ he₁ e₂ he₂ heq
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact Prod.ext (he₁.2.trans he₂.2.symm) (Fin.ext heq)
      · intro x hx
        rw [Finset.mem_Ico] at hx
        refine ⟨(v, ⟨x, lt_trans hx.2 v.isLt⟩), ?_, rfl⟩
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨hx.2, by omega⟩, trivial⟩
    rw [hbij, Nat.card_Ico]
    omega
  refine ⟨E₀, ?_, ?_, ?_⟩
  · have hdec : ∀ a b : Fin N,
        Relation.TransGen (fun x y => (x, y) ∈ E₀) a b → b.val < a.val := by
      intro a b h
      induction h with
      | single hab =>
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact hab.1
      | tail _ hbc ih =>
        simp only [E₀, Finset.mem_filter, Finset.mem_univ, true_and] at hbc
        omega
    intro v hv
    exact Nat.lt_irrefl v.val (hdec v v hv)
  · intro v
    rw [hdeg v]
    exact min_le_left k v.val
  · rw [card_eq_sum_outdeg N E₀]
    simp_rw [hdeg]
    exact sum_min_fin N k hk

private lemma upper_bound (N k : ℕ) (hk : k ≤ N) :
    ∀ m ∈ {m : ℕ | ∃ E : Finset (Fin N × Fin N), IsAcyclic N E ∧ OutDegLe N k E ∧ E.card = m},
      m ≤ k * (N - k) + k * (k - 1) / 2 := by
  rintro m ⟨E, hacyc, hout, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_topo_order N E hacyc
  have hbound : ∀ i : Fin N, (E.filter (fun e => e.1 = σ i)).card ≤ min k i.val := by
    intro i
    refine le_min (hout (σ i)) ?_
    calc (E.filter (fun e => e.1 = σ i)).card
        ≤ (Finset.range i.val).card := by
          refine Finset.card_le_card_of_injOn (fun e => (σ.symm e.2).val) ?_ ?_
          · intro e he
            simp only [Finset.mem_coe, Finset.mem_filter] at he
            rw [Finset.mem_coe, Finset.mem_range]
            have hmem : (σ i, σ (σ.symm e.2)) ∈ E := by
              rw [Equiv.apply_symm_apply, ← he.2]
              exact he.1
            exact hσ i (σ.symm e.2) hmem
          · intro e₁ he₁ e₂ he₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
            have h2 : e₁.2 = e₂.2 := σ.symm.injective (Fin.ext heq)
            exact Prod.ext (he₁.2.trans he₂.2.symm) h2
      _ = i.val := Finset.card_range i.val
  calc E.card
      = ∑ v : Fin N, (E.filter (fun e => e.1 = v)).card := card_eq_sum_outdeg N E
    _ = ∑ i : Fin N, (E.filter (fun e => e.1 = σ i)).card := (Equiv.sum_comp σ _).symm
    _ ≤ ∑ i : Fin N, min k i.val := Finset.sum_le_sum (fun i _ => hbound i)
    _ = k * (N - k) + k * (k - 1) / 2 := sum_min_fin N k hk

end OMA.S_mo_77804

theorem OMA.solution : type_of% @OMA.S_mo_77804.main := by
  intro N k hk
  exact ⟨OMA.S_mo_77804.lower_bound N k hk, OMA.S_mo_77804.upper_bound N k hk⟩
