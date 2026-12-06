import FormalConjectures.ErdosProblems.«552»
import Mathlib

namespace OMA.E552

open Finset SimpleGraph

def adjE {N : ℕ} (E : Finset (Fin N × Fin N)) (i j : Fin N) : Prop := (i, j) ∈ E ∨ (j, i) ∈ E

instance {N : ℕ} (E : Finset (Fin N × Fin N)) : DecidableRel (adjE E) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def pairs (N : ℕ) : Finset (Fin N × Fin N) := univ.filter fun p => p.1 < p.2

def okRel {N : ℕ} (n : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] : Prop :=
  (∃ x u y v : Fin N, x ≠ y ∧ u ≠ v ∧ R x u ∧ R u y ∧ R y v ∧ R v x) ∨
    ∃ v : Fin N, n ≤ (univ.filter fun w => w ≠ v ∧ ¬ R v w).card

instance {N : ℕ} (n : ℕ) (R : Fin N → Fin N → Prop) [DecidableRel R] : Decidable (okRel n R) := by
  unfold okRel; infer_instance

def good (n N : ℕ) : Prop := ∀ E ∈ (pairs N).powerset, okRel n (adjE E)

instance (n N : ℕ) : Decidable (good n N) := by unfold good; infer_instance

def search (n : ℕ) : ℕ → ℕ → ℕ
  | k, 0 => k
  | k, f + 1 => if good n k then k else search n (k + 1) f

end OMA.E552

def OMA.answer (n : ℕ) : ℕ := OMA.E552.search n 0 (2 * n + 2)

namespace OMA.E552

open Finset SimpleGraph

private lemma search_spec (n : ℕ) : ∀ f k : ℕ,
    (∀ N, k ≤ N → N < search n k f → ¬ good n N) ∧ (good n (k + f) → good n (search n k f))
  | 0, k => ⟨fun _ _ h2 => by simp [search] at h2; omega, fun h => by simpa [search] using h⟩
  | f + 1, k => by
    by_cases hk : good n k
    · simp only [search, if_pos hk]; exact ⟨fun _ _ _ => by omega, fun _ => hk⟩
    · simp only [search, if_neg hk]
      obtain ⟨h1, h2⟩ := search_spec n f (k + 1)
      exact ⟨fun N hN hlt => (Nat.eq_or_lt_of_le hN).elim (· ▸ hk) fun h => h1 N h hlt,
        fun h => h2 (by rwa [show k + 1 + f = k + (f + 1) by omega])⟩

private lemma graph_iff {N n : ℕ} (C : SimpleGraph (Fin N)) [DecidableRel C.Adj] :
    ((cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ) ↔
      okRel n C.Adj := by
  refine or_congr ⟨fun ⟨f⟩ => ⟨f 0, f 1, f 2, f 3, fun h => by simpa using f.injective h,
    fun h => by simpa using f.injective h, f.toHom.map_adj (by decide), f.toHom.map_adj (by decide),
    f.toHom.map_adj (by decide), f.toHom.map_adj (by decide)⟩,
    fun ⟨x, u, y, v, hxy, huv, h1, h2, h3, h4⟩ => by
      have := C.ne_of_adj h1; have := C.ne_of_adj h2; have := C.ne_of_adj h3; have := C.ne_of_adj h4
      refine ⟨⟨⟨![x, u, y, v], fun {i j} h => ?_⟩, fun i j h => ?_⟩⟩
      · fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) |
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val];
           first | exact h1 | exact h2 | exact h3 | exact h4 | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm)
      · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
    ⟨fun ⟨f⟩ => ⟨f (.inl 0), by
      have hg : Function.Injective (fun i : Fin n => f (.inr i)) := fun _ _ h => by simpa using f.injective h
      simpa [card_image_of_injective _ hg] using card_le_card (show univ.image (fun i : Fin n => f (.inr i)) ⊆
        univ.filter fun w => w ≠ f (.inl 0) ∧ ¬ C.Adj (f (.inl 0)) w from fun _ hw => by
          obtain ⟨i, _, rfl⟩ := mem_image.1 hw
          have h := (compl_adj C _ _).1 (f.toHom.map_adj (by simp [completeBipartiteGraph] : (completeBipartiteGraph (Fin 1) (Fin n)).Adj (.inl 0) (.inr i)))
          exact mem_filter.2 ⟨mem_univ _, h.1.symm, h.2⟩)⟩,
    fun ⟨v, hv⟩ => by
      obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hv
      let e (i : Fin n) := T.equivFin.symm (Fin.cast hc.symm i)
      have hm i := (mem_filter.1 (hT (e i).2)).2
      refine ⟨⟨⟨Sum.elim (fun _ => v) (fun i => (e i).1), ?_⟩, ?_⟩⟩
      · rintro (a | a) (b | b) h <;> dsimp
        · simp [completeBipartiteGraph] at h
        · exact ⟨fun h' => (hm b).1 h'.symm, (hm b).2⟩
        · exact ⟨(hm a).1, fun h' => (hm a).2 h'.symm⟩
        · simp [completeBipartiteGraph] at h
      · rintro (a | a) (b | b) h
        · simp [Subsingleton.elim a b]
        · exact absurd h.symm (hm b).1
        · exact absurd h (hm a).1
        · simpa [Fin.cast_inj] using T.equivFin.symm.injective (Subtype.ext h)⟩

private lemma okRel_congr {N n : ℕ} {R S : Fin N → Fin N → Prop} [DecidableRel R] [DecidableRel S]
    (h : ∀ i j, R i j ↔ S i j) : okRel n R ↔ okRel n S := by
  have : R = S := funext fun i => funext fun j => propext (h i j); subst this; congr!

private def S (n : ℕ) : Set ℕ := {N : ℕ | ∀ C : SimpleGraph (Fin N),
  (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Cᶜ}

private lemma mem_S_iff (n N : ℕ) : N ∈ S n ↔ good n N := by
  classical
  refine ⟨fun hS E hE => ?_, fun hg C => ?_⟩
  · let C := SimpleGraph.fromRel (adjE E)
    have hC i j : C.Adj i j ↔ adjE E i j := by
      simp only [C, fromRel_adj]
      refine ⟨fun ⟨_, h⟩ => h.elim id Or.symm, fun h => ⟨?_, .inl h⟩⟩
      rcases h with h | h <;> have := (mem_filter.1 (mem_powerset.1 hE h)).2 <;> [exact ne_of_lt this; exact (ne_of_lt this).symm]
    exact (okRel_congr hC).1 ((graph_iff C).1 (hS C))
  · let E := (pairs N).filter fun p => C.Adj p.1 p.2
    have hC i j : adjE E i j ↔ C.Adj i j := by
      simp only [adjE, E, pairs, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.elim And.right fun x => x.2.symm,
        fun h => (lt_or_gt_of_ne (C.ne_of_adj h)).elim (fun hl => .inl ⟨hl, h⟩) fun hl => .inr ⟨hl, h.symm⟩⟩
    exact (graph_iff C).2 ((okRel_congr hC).1 (hg E (mem_powerset.2 (filter_subset _ _))))

private lemma good_bound (n : ℕ) : good n (2 * n + 2) := by
  classical
  rw [← mem_S_iff]; intro C; rw [graph_iff]
  by_cases h : ∃ v : Fin (2 * n + 2), n ≤ (univ.filter fun w => w ≠ v ∧ ¬ C.Adj v w).card
  · exact .inr h
  · push Not at h; left
    have deg (v : Fin (2 * n + 2)) : (univ.filter (C.Adj v)).card +
        (univ.filter fun w => w ≠ v ∧ ¬ C.Adj v w).card + 1 = 2 * n + 2 := by
      have h1 : univ.filter (C.Adj v) = (univ.erase v).filter (C.Adj v) := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_erase, and_true]; exact ⟨fun hw => ⟨(C.ne_of_adj hw).symm, hw⟩, And.right⟩
      have h2 : (univ.filter fun w => w ≠ v ∧ ¬ C.Adj v w) = (univ.erase v).filter (¬ C.Adj v ·) := by ext w; simp [mem_erase]
      rw [h1, h2, card_filter_add_card_filter_not, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]; omega
    let x : Fin (2 * n + 2) := ⟨0, by omega⟩; let y : Fin (2 * n + 2) := ⟨1, by omega⟩
    have := deg x; have := deg y; have := h x; have := h y
    have := card_union_add_card_inter (univ.filter (C.Adj x)) (univ.filter (C.Adj y))
    have : (univ.filter (C.Adj x) ∪ univ.filter (C.Adj y)).card ≤ 2 * n + 2 := by simpa using card_le_univ (univ.filter (C.Adj x) ∪ univ.filter (C.Adj y))
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 (show 1 < (univ.filter (C.Adj x) ∩ univ.filter (C.Adj y)).card by omega)
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hu hv
    exact ⟨x, u, y, v, by simp [x, y], huv, hu.1, hu.2.symm, hv.2, hv.1.symm⟩

end OMA.E552

open OMA.E552 in
theorem OMA.solution : Erdos552.erdos_552.parts.i.answer = OMA.answer →
    type_of% @Erdos552.erdos_552.parts.i := by
  intro hans n; rw [hans]; show sInf (S n) = OMA.answer n
  obtain ⟨h1, h2⟩ := search_spec n (2 * n + 2) 0
  have hmem : OMA.answer n ∈ S n := (mem_S_iff n _).2 (h2 (by simpa using good_bound n))
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun N hN => by_contra fun hlt => h1 N (Nat.zero_le _) (not_le.1 hlt) ((mem_S_iff n N).1 hN))
