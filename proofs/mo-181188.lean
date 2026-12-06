import OMAStatements.S_mo_181188
import Mathlib

/-!
# Disproof of MathOverflow 181188 (Commutation of simplicial π₀ with countable products)

We refute `OMA.S_mo_181188.main` using a bipartite zig-zag simplicial set `zigSSet n` on
`Fin (n + 1)`: a 1-simplex connects `i` to `j` iff `i = j` or `Even i ∧ |j - i| = 1`.
1. Every `k ≤ n` is connected to `0` by an edge-zigzag in `zigSSet n`, so `0` and `n` lie in
   the same component `ConnectedByEdges (zigSSet n) 0 n` for every `n : ℕ`.
2. Every single edge (or reverse edge) in `degreewiseProduct zigSSet` moves each coordinate by
   at most `1`. Inducting on `Relation.EqvGen`, any two vertices connected by a finite zigzag in
   `degreewiseProduct zigSSet` differ in coordinate `n` by a uniform bound `L` independent of
   `n`, contradicting `(a n, b n) = (0, n)` at `n = L + 1`.
-/

namespace OMA.P_mo_181188

open CategoryTheory
open OMA.S_mo_181188

private def zigPoset (n : ℕ) (a b : Fin (n + 1)) : Prop :=
  a = b ∨ (Even a.1 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1))

private def zigSSet (n : ℕ) : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → Fin (n + 1) //
    ∀ i j : Fin (k.unop.len + 1), i ≤ j → zigPoset n (f i) (f j)}
  map {k l} g := TypeCat.ofHom (fun f =>
    ⟨fun i => f.1 (g.unop.toOrderHom i), fun i j hij => f.2 _ _ (g.unop.toOrderHom.monotone hij)⟩)
  map_id k := by ext f i; rfl
  map_comp g h := by ext f i; rfl

private def pt (n k : ℕ) (hk : k ≤ n) :
    (zigSSet n).obj (Opposite.op (SimplexCategory.mk 0)) :=
  ⟨fun _ => ⟨k, Nat.lt_succ_of_le hk⟩, fun _ _ _ => Or.inl rfl⟩

private lemma edge_step {n : ℕ}
    {u v : (zigSSet n).obj (Opposite.op (SimplexCategory.mk 0))}
    (h : Edge (zigSSet n) u v) :
    ((u.1 0).1 : ℤ) - ((v.1 0).1 : ℤ) = 0 ∨
    ((u.1 0).1 : ℤ) - ((v.1 0).1 : ℤ) = 1 ∨
    ((u.1 0).1 : ℤ) - ((v.1 0).1 : ℤ) = -1 := by
  rcases h with ⟨e, hu, hv⟩
  have he01 : zigPoset n (e.1 0) (e.1 1) := e.2 0 1 (by decide)
  have hu0 : u.1 0 = e.1 0 := by
    have := congrArg (fun x => x.1 0) hu
    exact this.symm
  have hv0 : v.1 0 = e.1 1 := by
    have := congrArg (fun x => x.1 0) hv
    exact this.symm
  rw [hu0, hv0]
  rcases he01 with heq | ⟨_, h1 | h2⟩ <;> omega

private lemma connected_zero_to (n k : ℕ) (hk : k ≤ n) :
    ConnectedByEdges (zigSSet n) (pt n 0 (Nat.zero_le n)) (pt n k hk) := by
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      refine Relation.EqvGen.trans _ (pt n k hk') _ (ih hk') ?_
      by_cases heven : Even k
      · have hzig : ∀ i j : Fin 2, i ≤ j →
            zigPoset n
              (if i = 0 then (⟨k, Nat.lt_succ_of_le hk'⟩ : Fin (n + 1)) else ⟨k + 1, Nat.lt_succ_of_le hk⟩)
              (if j = 0 then ⟨k, Nat.lt_succ_of_le hk'⟩ else ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · left; rfl
          · right; exact ⟨heven, Or.inl rfl⟩
          · exact absurd hij (by decide)
          · left; rfl
        let e : (zigSSet n).obj (Opposite.op (SimplexCategory.mk 1)) :=
          ⟨fun i => if i = 0 then ⟨k, Nat.lt_succ_of_le hk'⟩ else ⟨k + 1, Nat.lt_succ_of_le hk⟩, hzig⟩
        refine Relation.EqvGen.rel _ _ ⟨e, ?_, ?_⟩
        · refine Subtype.ext (funext fun i => by fin_cases i; rfl)
        · refine Subtype.ext (funext fun i => by fin_cases i; rfl)
      · have hk1_even : Even (k + 1) := by
          obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
          exact ⟨m + 1, by omega⟩
        have hzig : ∀ i j : Fin 2, i ≤ j →
            zigPoset n
              (if i = 0 then (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) else ⟨k, Nat.lt_succ_of_le hk'⟩)
              (if j = 0 then ⟨k + 1, Nat.lt_succ_of_le hk⟩ else ⟨k, Nat.lt_succ_of_le hk'⟩) := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · left; rfl
          · right; exact ⟨hk1_even, Or.inr rfl⟩
          · exact absurd hij (by decide)
          · left; rfl
        let e : (zigSSet n).obj (Opposite.op (SimplexCategory.mk 1)) :=
          ⟨fun i => if i = 0 then ⟨k + 1, Nat.lt_succ_of_le hk⟩ else ⟨k, Nat.lt_succ_of_le hk'⟩, hzig⟩
        exact (Relation.EqvGen.rel _ _ ⟨e,
          Subtype.ext (funext fun i => by fin_cases i; rfl),
          Subtype.ext (funext fun i => by fin_cases i; rfl)⟩).symm

theorem proof_main :
    (∀ (X : ℕ → SSet.{0})
      (a b : (degreewiseProduct X).obj (Opposite.op (SimplexCategory.mk 0))),
      (∀ n, ConnectedByEdges (X n) (a n) (b n)) →
      ConnectedByEdges (degreewiseProduct X) a b) → False := by
  intro hmain
  let a : (degreewiseProduct zigSSet).obj (Opposite.op (SimplexCategory.mk 0)) :=
    fun n => pt n 0 (Nat.zero_le n)
  let b : (degreewiseProduct zigSSet).obj (Opposite.op (SimplexCategory.mk 0)) :=
    fun n => pt n n le_rfl
  have hconn : ConnectedByEdges (degreewiseProduct zigSSet) a b :=
    hmain zigSSet a b (fun n => connected_zero_to n n le_rfl)
  have hbound : ∀ u v : (degreewiseProduct zigSSet).obj (Opposite.op (SimplexCategory.mk 0)),
      ConnectedByEdges (degreewiseProduct zigSSet) u v →
      ∃ L : ℤ, ∀ n : ℕ, |(((u n).1 0).1 : ℤ) - (((v n).1 0).1 : ℤ)| ≤ L := by
    intro u v huv
    induction huv with
    | rel u v huv =>
        refine ⟨1, fun n => ?_⟩
        rcases huv with ⟨e, hu, hv⟩
        have he : Edge (zigSSet n) (u n) (v n) := ⟨e n, congrFun hu n, congrFun hv n⟩
        rcases edge_step he with h | h | h <;> rw [h] <;> norm_num
    | refl u =>
        exact ⟨0, fun n => by simp⟩
    | symm u v _ ih =>
        rcases ih with ⟨L, hL⟩
        exact ⟨L, fun n => by rw [abs_sub_comm]; exact hL n⟩
    | trans u v w _ _ ih1 ih2 =>
        rcases ih1 with ⟨L₁, hL₁⟩
        rcases ih2 with ⟨L₂, hL₂⟩
        refine ⟨L₁ + L₂, fun n => ?_⟩
        exact (abs_sub_le (((u n).1 0).1 : ℤ) (((v n).1 0).1 : ℤ) (((w n).1 0).1 : ℤ)).trans
          (add_le_add (hL₁ n) (hL₂ n))
  rcases hbound a b hconn with ⟨L, hL⟩
  let N : ℕ := L.toNat + 1
  have hN := hL N
  have haN : ((a N).1 0).1 = 0 := rfl
  have hbN : ((b N).1 0).1 = N := rfl
  rw [haN, hbN, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] at hN
  omega

end OMA.P_mo_181188

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := @OMA.P_mo_181188.proof_main
