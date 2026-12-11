import FormalConjectures.ErdosProblems.«552»
import Mathlib

/-!
# Erdős Problem 552, part i: the value of `R(C₄, K_{1,n})`

`OMA.answer n` searches `N ≤ 2n + 2` for the least order where every graph on
`Fin N` (given by a finite edge set) contains a `C₄` or has a vertex with at least
`n` non-neighbours. Every graph on `2n + 2` vertices qualifies because two vertices
with fewer than `n` non-neighbours share at least two common neighbours.
-/

namespace OMA.E552

open Finset SimpleGraph

/-- Non-neighbours of `v` other than `v` itself. -/
def D {N : ℕ} (R : Fin N → Fin N → Prop) [DecidableRel R] (v : Fin N) : Finset (Fin N) :=
  univ.filter fun w => v ≠ w ∧ ¬ R v w

def okRel {N : ℕ} (n : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] : Prop :=
  (∃ x u y v : Fin N, x ≠ y ∧ u ≠ v ∧ R x u ∧ R y u ∧ R y v ∧ R x v) ∨ ∃ v, n ≤ (D R v).card

instance {N : ℕ} (n : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] : Decidable (okRel n R) := by
  unfold okRel; infer_instance

def good (n N : ℕ) : Prop :=
  ∀ E : Finset (Sym2 (Fin N)), okRel n (fromEdgeSet E : SimpleGraph (Fin N)).Adj

instance (n N : ℕ) : Decidable (good n N) := by unfold good; infer_instance

def search (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if good n (search n m) then search n m else m + 1

end OMA.E552

def OMA.answer (n : ℕ) : ℕ := OMA.E552.search n (2 * n + 2)

namespace OMA.E552

open Finset SimpleGraph

lemma search_spec (n N : ℕ) (hN : good n N) : ∀ m, search n m ≤ N ∧ (N ≤ m → good n (search n m))
  | 0 => ⟨Nat.zero_le _, fun h => by obtain rfl := Nat.le_zero.1 h; exact hN⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := search_spec n N hN m
    simp only [search]; split_ifs with h
    · exact ⟨h1, fun _ => h⟩
    · have := Nat.lt_of_not_le fun h' => h (h2 h')
      exact ⟨this, fun h' => by rwa [show m + 1 = N by omega]⟩

lemma graph_iff {N n : ℕ} (C : SimpleGraph (Fin N)) [DecidableRel C.Adj] :
    ((cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ) ↔
      okRel n C.Adj := by
  refine or_congr ⟨fun ⟨f⟩ => ?_, fun ⟨x, u, y, v, hxy, huv, h1, h2, h3, h4⟩ => ?_⟩
    ⟨fun ⟨f⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩
  · exact ⟨f 0, f 1, f 2, f 3, fun h => by simpa using f.injective h, fun h => by simpa using f.injective h,
      f.toHom.map_adj (by decide), f.toHom.map_adj (by decide),
      f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩
  · have := C.ne_of_adj h1; have := C.ne_of_adj h2; have := C.ne_of_adj h3; have := C.ne_of_adj h4
    refine ⟨⟨⟨![x, u, y, v], fun {i j} h => ?_⟩, fun i j h => ?_⟩⟩ <;> fin_cases i <;> fin_cases j <;>
      first | exact absurd h (by decide) | simp_all [eq_comm, adj_comm]
  · exact ⟨f (.inl 0), (card_fin n).symm.trans_le (card_le_card_of_injOn (fun i => f (.inr i))
      (fun i _ => by simpa [D] using f.toHom.map_adj (v := .inl 0) (w := .inr i) (by simp [completeBipartiteGraph]))
      fun i _ j _ h => by simpa using f.injective h)⟩
  · obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hv
    have hmem (i) : Cᶜ.Adj v (T.orderEmbOfFin hcard i) := (mem_filter.1 (hT (orderEmbOfFin_mem T hcard i))).2
    refine ⟨⟨⟨Sum.elim (fun _ => v) (T.orderEmbOfFin hcard), ?_⟩,
      (Function.injective_of_subsingleton _).sumElim (T.orderEmbOfFin hcard).injective fun _ b => (hmem b).ne⟩⟩
    rintro (a | a) (b | b) (⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩)
    exacts [hmem b, (hmem a).symm]

lemma mem_S_iff (n N : ℕ) : (∀ C : SimpleGraph (Fin N),
    (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ) ↔ good n N := by
  classical
  exact ⟨fun hS E => (graph_iff _).1 (hS _), fun hg C => by simpa using (graph_iff _).2 (hg C.edgeFinset)⟩

lemma good_bound {n : ℕ} (C : SimpleGraph (Fin (2 * n + 2))) [DecidableRel C.Adj] : okRel n C.Adj := by
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  let x : Fin (2 * n + 2) := ⟨0, by omega⟩
  let y : Fin (2 * n + 2) := ⟨1, by omega⟩
  have := h x; have := h y; have := card_le_two (a := x) (b := y)
  have := card_union_le (D C.Adj x ∪ D C.Adj y) {x, y}; have := card_union_le (D C.Adj x) (D C.Adj y)
  obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.1
    (show 1 < (D C.Adj x ∪ D C.Adj y ∪ {x, y})ᶜ.card by rw [card_compl, Fintype.card_fin]; omega)
  simp [D, eq_comm] at hu hw
  exact ⟨x, u, y, w, by simp [x, y], huw, by tauto⟩

end OMA.E552

open OMA.E552 in
theorem OMA.solution : Erdos552.erdos_552.parts.i.answer = OMA.answer →
    type_of% @Erdos552.erdos_552.parts.i := by
  intro hans n
  rw [hans]
  exact IsLeast.csInf_eq ⟨(mem_S_iff n _).2 ((search_spec n _ (fun _ => good_bound _) _).2 le_rfl),
    fun N hN => (search_spec n N ((mem_S_iff n N).1 hN) _).1⟩
