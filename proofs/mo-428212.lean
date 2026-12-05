import OMAStatements.S_mo_428212
import Mathlib

namespace OMA.P428212

/-- Hall step: in a d-regular graph (d > 0) every vertex class admits an injective
choice of neighbours. -/
theorem hall_step {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Fin 2)
    (d : ℕ) (hd : 0 < d) (hreg : ∀ v, (G.neighborSet v).ncard = d) (x : Fin 2) :
    ∃ f : {v : V // c v = x} → V, Function.Injective f ∧ ∀ a, G.Adj a.1 (f a) := by
  classical
  have hcard : ∀ v : V, (Finset.univ.filter (fun b => G.Adj v b)).card = d := by
    intro v
    rw [← hreg v, ← Set.ncard_coe_finset]
    congr 1
    ext b
    simp
  have key := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun a : {v : V // c v = x} => Finset.univ.filter (fun b => G.Adj a.1 b))).mp ?_
  · obtain ⟨f, hf, hmem⟩ := key
    refine ⟨f, hf, fun a => ?_⟩
    have := hmem a
    simpa using this
  · intro S
    have h := Finset.card_mul_le_card_mul (s := S)
      (t := S.biUnion (fun a : {v : V // c v = x} => Finset.univ.filter (fun b => G.Adj a.1 b)))
      (fun (a : {v : V // c v = x}) (b : V) => G.Adj a.1 b) (m := d) (n := d) ?_ ?_
    · exact Nat.le_of_mul_le_mul_right h hd
    · intro a ha
      rw [← hcard a.1]
      apply Finset.card_le_card
      intro b hb
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hb ⊢
      exact ⟨⟨a, ha, hb⟩, hb⟩
    · intro b hb
      rw [← hcard b]
      apply Finset.card_le_card_of_injOn (fun a => a.1)
      · intro a ha
        simp only [Finset.bipartiteBelow, Finset.coe_filter, Set.mem_ofPred_eq] at ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ha.2.symm
      · intro a _ a' _ h
        exact Subtype.ext h

/-- Lemma A: a regular bipartite graph of positive degree has a perfect matching,
given as an involution. -/
theorem lemmaA {V : Type} [Fintype V] (G : SimpleGraph V) (c : V → Fin 2)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v)
    (d : ℕ) (hd : 0 < d) (hreg : ∀ v, (G.neighborSet v).ncard = d) :
    ∃ m : V → V, (∀ v, G.Adj v (m v)) ∧ (∀ v, m (m v) = v) := by
  classical
  obtain ⟨f0, hf0, hadj0⟩ := hall_step G c d hd hreg 0
  obtain ⟨f1, hf1, hadj1⟩ := hall_step G c d hd hreg 1
  have hne1 : ∀ v, ¬ c v = 0 → c v = 1 := fun v h => Fin.eq_one_of_ne_zero _ h
  have h01 : ∀ a : {v : V // c v = 0}, c (f0 a) = 1 := by
    intro a
    have := hc _ _ (hadj0 a)
    rw [a.2] at this
    exact hne1 _ (Ne.symm this)
  have h10 : ∀ a : {v : V // c v = 1}, c (f1 a) = 0 := by
    intro a
    have := hc _ _ (hadj1 a)
    rw [a.2] at this
    by_contra hcon
    exact this (hne1 _ hcon).symm
  let φ : {v : V // c v = 0} → {v : V // c v = 1} := fun a => ⟨f0 a, h01 a⟩
  let ψ : {v : V // c v = 1} → {v : V // c v = 0} := fun a => ⟨f1 a, h10 a⟩
  have hφ : Function.Injective φ := fun a b h => hf0 (congrArg Subtype.val h)
  have hψ : Function.Injective ψ := fun a b h => hf1 (congrArg Subtype.val h)
  have hcard : Fintype.card {v : V // c v = 0} = Fintype.card {v : V // c v = 1} :=
    le_antisymm (Fintype.card_le_of_injective φ hφ) (Fintype.card_le_of_injective ψ hψ)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ, hcard⟩
  let e := Equiv.ofBijective φ hbij
  have he : ∀ a, (e a).1 = f0 a := fun a => rfl
  refine ⟨fun v => if h : c v = 0 then (e ⟨v, h⟩).1 else (e.symm ⟨v, hne1 v h⟩).1, ?_, ?_⟩
  · intro v
    by_cases h : c v = 0
    · simp only [dif_pos h]
      exact hadj0 ⟨v, h⟩
    · simp only [dif_neg h]
      have := hadj0 (e.symm ⟨v, hne1 v h⟩)
      rw [← he, Equiv.apply_symm_apply] at this
      exact this.symm
  · intro v
    by_cases h : c v = 0
    · have h' : ¬ c (e ⟨v, h⟩).1 = 0 := by
        rw [(e ⟨v, h⟩).2]; decide
      simp only [dif_pos h, dif_neg h']
      simp
    · have h' : c (e.symm ⟨v, hne1 v h⟩).1 = 0 := (e.symm ⟨v, hne1 v h⟩).2
      simp only [dif_neg h, dif_pos h']
      simp

/-- Lemma B: remove a perfect matching (given as an involution) from a graph. -/
def peel {V : Type} (G : SimpleGraph V) (m : V → V) (hm : ∀ v, m (m v) = v) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ m u ≠ v
  symm := ⟨fun u v h => ⟨h.1.symm, fun h' => h.2 (by rw [← h', hm])⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

theorem peel_ncard {V : Type} [Fintype V] (G : SimpleGraph V) (m : V → V)
    (hm : ∀ v, m (m v) = v) (hadj : ∀ v, G.Adj v (m v)) (v : V) :
    ((peel G m hm).neighborSet v).ncard = (G.neighborSet v).ncard - 1 := by
  have : (peel G m hm).neighborSet v = G.neighborSet v \ {m v} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, peel, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, hne⟩; exact ⟨h, fun h' => hne h'.symm⟩
    · rintro ⟨h, hne⟩; exact ⟨h, fun h' => hne h'.symm⟩
  rw [this]
  exact Set.ncard_sdiff_singleton_of_mem (hadj v)

/-- Lemma C: a d-regular bipartite graph is the edge-disjoint union of d perfect matchings,
given as involutions. -/
theorem lemmaC {V : Type} [Fintype V] : ∀ (d : ℕ) (G : SimpleGraph V),
    (∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ v, (G.neighborSet v).ncard = d) →
    ∃ ms : Fin d → V → V, (∀ i v, G.Adj v (ms i v)) ∧ (∀ i v, ms i (ms i v) = v) ∧
      ∀ u v, G.Adj u v → ∃! i, ms i u = v := by
  intro d
  induction d with
  | zero =>
    intro G _ hreg
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    intro u v huv
    exfalso
    have h0 := hreg u
    rw [Set.ncard_eq_zero] at h0
    have hv : v ∈ G.neighborSet u := huv
    rw [h0] at hv
    exact hv
  | succ d ih =>
    intro G hcol hreg
    obtain ⟨c, hc⟩ := hcol
    obtain ⟨m, hmadj, hminv⟩ := lemmaA G c hc (d + 1) (Nat.succ_pos d) hreg
    have hreg' : ∀ v, ((peel G m hminv).neighborSet v).ncard = d := by
      intro v
      rw [peel_ncard G m hminv hmadj v, hreg v]
      rfl
    obtain ⟨ms', h1, h2, h3⟩ := ih (peel G m hminv) ⟨c, fun u v h => hc u v h.1⟩ hreg'
    refine ⟨(Fin.cons m ms' : Fin (d + 1) → V → V), ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro v
        simpa using hmadj v
      · intro j v
        simpa using (h1 j v).1
    · intro i
      refine Fin.cases ?_ ?_ i
      · intro v
        simpa using hminv v
      · intro j v
        simpa using h2 j v
    · intro u v huv
      by_cases hmu : m u = v
      · refine ⟨0, by simpa using hmu, ?_⟩
        intro i
        refine Fin.cases ?_ ?_ i
        · intro _
          rfl
        · intro j hj
          exfalso
          simp only [Fin.cons_succ] at hj
          have hne := (h1 j u).2
          rw [hj] at hne
          exact hne hmu
      · obtain ⟨j, hj, hjuniq⟩ := h3 u v ⟨huv, hmu⟩
        refine ⟨j.succ, by simpa using hj, ?_⟩
        intro i
        refine Fin.cases ?_ ?_ i
        · intro h0
          simp only [Fin.cons_zero] at h0
          exact absurd h0 hmu
        · intro j' hj'
          simp only [Fin.cons_succ] at hj'
          rw [hjuniq j' hj']

end OMA.P428212

theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro V _ _ G _ hcol
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨C⟩ := hcol
    have hreg : ∀ v, (G.neighborSet v).ncard = d := by
      intro v
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree, hd v]
    obtain ⟨ms, h1, h2, h3⟩ := OMA.P428212.lemmaC d G ⟨C, fun u v h => C.valid h⟩ hreg
    refine ⟨d, fun i =>
      { verts := Set.univ
        Adj := fun u v => ms i u = v
        adj_sub := ?_
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨?_⟩ }, ?_, ?_⟩
    · intro u v h
      subst h
      exact h1 i u
    · intro u v h
      subst h
      exact h2 i u
    · intro i
      refine ⟨?_, fun v => Set.mem_univ v⟩
      intro v _
      exact ⟨ms i v, rfl, fun w hw => (show ms i v = w from hw).symm⟩
    · intro u v huv
      exact h3 u v huv
  · rintro ⟨k, M, hM, huniq⟩
    refine ⟨k, fun u => ?_⟩
    have hex : ∀ i, ∃ w, (M i).Adj u w ∧ ∀ y, (M i).Adj u y → y = w :=
      fun i => (hM i).1 ((hM i).2 u)
    choose w hw hwuniq using hex
    have hbij : Function.Bijective
        (fun i : Fin k => (⟨w i, (M i).adj_sub (hw i)⟩ : G.neighborSet u)) := by
      constructor
      · intro i j hij
        have hij' : w i = w j := congrArg Subtype.val hij
        obtain ⟨i0, _, hi0⟩ := huniq u (w i) ((M i).adj_sub (hw i))
        rw [hi0 i (hw i), hi0 j (hij' ▸ hw j)]
      · rintro ⟨v, hv⟩
        obtain ⟨i, hi, _⟩ := huniq u v hv
        exact ⟨i, Subtype.ext (hwuniq i v hi).symm⟩
    rw [← G.card_neighborSet_eq_degree, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
